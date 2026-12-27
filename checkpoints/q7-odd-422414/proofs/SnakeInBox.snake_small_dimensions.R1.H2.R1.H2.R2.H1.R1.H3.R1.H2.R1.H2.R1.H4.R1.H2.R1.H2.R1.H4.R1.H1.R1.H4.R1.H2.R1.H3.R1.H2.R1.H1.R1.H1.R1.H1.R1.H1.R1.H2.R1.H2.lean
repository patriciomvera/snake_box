import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2542921 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 136349106503696) (lf 141838208024582) (lf 141838208024582)) (lf 96768768655502) (lf 132505178546321) (lf 64329148424243)) (node (node (lf 927820697673220230) (lf 123158187999296) (lf 927820697673220230) (lf 927820697673220230)) (lf 1515701) (lf 66526426882133) (lf 1711438235534524524)) (node (lf 120407060603027) (lf 864793395117523100) (lf 123709890863261) (lf 3424567)) (node (lf 3825606697) (lf 129207314800843) (lf 132506789404873) (lf 3211625))) (node (node (node (lf 10134610055) (lf 1490998) (lf 10134610055) (lf 10134610055)) (lf 106114751783085) (lf 133605361361107) (lf 66528306159669)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 3825655861) (lf 136903762043081) (lf 8658034753)) (node (lf 14832378013) (lf 1745097) (lf 53332555800657) (lf 3522881)) (node (lf 32438747488267) (lf 14832738507) (lf 1630361895557480490) (lf 3457393))) (node (node (node (lf 1812062219) (lf 126455514972206) (lf 1812062219) (lf 1812062219)) (lf 8855301943827497320592) (lf 14564368595) (lf 1135043461982617780)) (node (node (lf 5704491029) (lf 136354475212896) (lf 5704491029) (lf 5704491029)) (lf 136902151184565) (lf 120960977617050) (lf 3383707)) (node (lf 123708011454621) (lf 1035941177416278150) (lf 123709555343520) (lf 3490127)) (node (lf 1053937981860438154) (lf 114363102478534) (lf 139104396091627) (lf 3473785))) (node (node (node (lf 918828892453707914) (lf 136351656640566) (lf 918828892453707914) (lf 918828892453707914)) (lf 133602810945683) (lf 52232641470535) (lf 70926621024345)) (node (node (lf 3825475607) (lf 138555109113976) (lf 3825475607) (lf 3825475607)) (lf 12953542837) (lf 68725987057693) (lf 3326245)) (node (lf 56628540137479) (lf 15638143177) (lf 128108608643239) (lf 3318163)) (node (lf 1433647) (lf 53331750363153) (lf 13577380161132188991536) (lf 3506559)))) (node (node (node (node (lf 9799024774) (lf 105563585773596) (lf 9799024774) (lf 9799024774)) (lf 26941189365777) (lf 8855378520966094717072) (lf 1666395641519685682)) (node (node (lf 44533509398537) (lf 133053792796736) (lf 44533509398537) (lf 44533509398537)) (lf 1499191) (lf 66526426882121) (lf 16980549869)) (node (lf 120409073868947) (lf 35737953509409) (lf 9298154428528259072156) (lf 3359035)) (node (lf 12416524455) (lf 981897982156300426) (lf 132506789159081) (lf 3391851))) (node (node (node (lf 13355901063) (lf 1753174) (lf 13355901063) (lf 13355901063)) (lf 97318524493969) (lf 133605361344659) (lf 68727597867061)) (node (node (lf 3422773267) (lf 136353804124246) (lf 3422773267) (lf 3422773267)) (lf 66524816023607) (lf 1117012018962530504) (lf 3162371)) (node (lf 2214830097) (lf 56630687899719) (lf 106390194929471084095537184) (lf 3227973)) (node (lf 10994520702001000833034) (lf 15906611405) (lf 129758144315562) (lf 3359091))) (node (node (node (lf 5033517067) (lf 136351119769646) (lf 5033517067) (lf 5033517067)) (lf 32439284441139) (lf 14832836821) (lf 2039991)) (node (node (lf 3691175955) (lf 133056342933606) (lf 3691175955) (lf 3691175955)) (lf 1116998273120780456) (lf 1810525) (lf 3457297)) (node (lf 123158188531868) (lf 5973286983) (lf 15705358563) (lf 3359063)) (node (lf 3288702989) (lf 113813011087502) (lf 139104127639725) (lf 3375485))) (node (node (node (lf 43433863553039) (lf 117660227125306) (lf 43433863553039) (lf 43433863553039)) (lf 837769598330101906) (lf 12617996333166656897046) (lf 13872528070710125068344)) (node (lf 5973155863) (lf 12550840477) (lf 123709890978005) (lf 3309867)) (node (lf 96218610196615) (lf 1663051) (lf 15503777959) (lf 3490145)) (node (lf 1360113478899417126) (lf 114912858316945) (lf 132507057856689) (lf 95667175669776)))) (node (node (node (node (lf 4764852231) (lf 123155772080156) (lf 4764852231) (lf 4764852231)) (lf 35737416622097) (lf 63227623530515) (lf 16309313747)) (node (node (lf 97317584773263) (lf 119860592590926) (lf 97317584773263) (lf 97317584773263)) (lf 1396146674501828646) (lf 8120901717) (lf 1056863)) (node (lf 981886983818403986) (lf 1441222253865205792) (lf 6510338127) (lf 3506491)) (node (lf 11879653513) (lf 5436448843) (lf 1117020816129196200) (lf 3539307))) (node (node (node (lf 1140924423) (lf 1917034) (lf 1140924423) (lf 1140924423)) (lf 132503030849681) (lf 1089990970819895442) (lf 139104664576213)) (node (node (lf 10403111059) (lf 128657491050586) (lf 10403111059) (lf 10403111059)) (lf 66524816023605) (lf 12765570287955624935450) (lf 3293443)) (node (lf 53328528777233) (lf 12027664488512367419398) (lf 123709890961617) (lf 3162439)) (node (lf 129204361732267) (lf 43435743043599) (lf 62129722712141) (lf 3539315))) (node (node (node (lf 11476787339) (lf 113261912113206) (lf 11476787339) (lf 11476787339)) (lf 32439284424723) (lf 9003002018649834406036) (lf 1892567)) (node (node (lf 47832446984211) (lf 133056611369066) (lf 47832446984211) (lf 47832446984211)) (lf 172627285393434) (lf 53332555816989) (lf 3522841)) (node (lf 1482921) (lf 7047159881) (lf 57731273482279) (lf 3490135)) (node (lf 11611234445) (lf 53331750412361) (lf 1080994218401956012) (lf 3473789))) (node (node (node (lf 96216999387275) (lf 128655343566906) (lf 96216999387275) (lf 96216999387275)) (lf 1482805) (lf 14564384979) (lf 16712016089)) (node (lf 10330573028833030750216) (lf 16980074653) (lf 139103053766869) (lf 3457327)) (node (lf 127005875364007) (lf 50033081278475) (lf 62129454243913) (lf 3342691)) (node (lf 97318524510375) (lf 132506252353743) (lf 132506990739632) (lf 113259361976336)))) (node (node (node (node (lf 9597689991) (lf 133051376877596) (lf 9597689991) (lf 9597689991)) (lf 62125695672337) (lf 12470404365078758055954) (lf 1099011914909499570)) (node (node (lf 7674638247921714299016) (lf 131955220676686) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12416639143) (lf 123709622509781) (lf 8658067553)) (node (lf 10478164982626875818004) (lf 106115288670369) (lf 1843297) (lf 3408193)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 59930564976683) (lf 3285391))) (node (node (node (lf 92368641532038) (lf 2064508) (lf 92368641532038) (lf 92368641532038)) (lf 132504104607913) (lf 7852433491) (lf 136905641074869)) (node (node (lf 14161240211) (lf 126458870415456) (lf 14161240211) (lf 14161240211)) (lf 8120639529) (lf 121510733373595) (lf 3449251)) (node (lf 6510092321) (lf 127008023109831) (lf 123709823844560) (lf 3359055)) (node (lf 129204361715851) (lf 12322848423038629232654) (lf 68727060930637) (lf 3375481))) (node (node (node (lf 13624500363) (lf 126456051843126) (lf 13624500363) (lf 13624500363)) (lf 11289668611578937106450) (lf 48934106587159) (lf 2039929)) (node (node (lf 117657878806662) (lf 136355548954736) (lf 117657878806662) (lf 117657878806662)) (lf 12550824091) (lf 68725987057749) (lf 3195173)) (node (lf 56628003282983) (lf 13490512009) (lf 1612345848116297766) (lf 3440987)) (node (lf 15906250925) (lf 62127843434513) (lf 62129722695729) (lf 3383707))) (node (node (node (lf 113811198713999) (lf 138550948364346) (lf 113811198713999) (lf 113811198713999)) (lf 7852204085) (lf 14430036119) (lf 1121530463204868280)) (node (lf 32437539397643) (lf 16980123821) (lf 139103053766813) (lf 3309875)) (node (lf 1035923583082487942) (lf 12175328519691929477130) (lf 66528037642313) (lf 3457383)) (node (lf 792729753094504590) (lf 123709085556881) (lf 1085497268139327664) (lf 126453501706256))))) (node (node (node (node (node (lf 1138823) (lf 138548129792016) (lf 1138823) (lf 1138823)) (lf 96218677297294) (lf 132506252353681) (lf 63228563054643)) (node (node (lf 1187857) (lf 126456722931776) (lf 1187857) (lf 1187857)) (lf 12416622741) (lf 53332287348809) (lf 1711438235534524508)) (node (lf 102814874558603) (lf 1135009372759752860) (lf 139103322218653) (lf 3473719)) (node (lf 7046832169) (lf 120410416439435) (lf 132506789404841) (lf 3309929))) (node (node (node (lf 11208351879) (lf 1523770) (lf 11208351879) (lf 11208351879)) (lf 97318524526737) (lf 120410819158163) (lf 68727329415253)) (node (node (lf 1812127763) (lf 128657222615126) (lf 1812127763) (lf 1812127763)) (lf 66524279136309) (lf 136904298930389) (lf 8657969249)) (node (lf 14832345229) (lf 1745101) (lf 53332555735073) (lf 3547567)) (node (lf 58827831894059) (lf 15906480331) (lf 130307900137643) (lf 3482023))) (node (node (node (lf 2885804043) (lf 128654538260526) (lf 2885804043) (lf 2885804043)) (lf 8855301943827497287824) (lf 14832804051) (lf 2040051)) (node (node (lf 98966516703378) (lf 138553498501216) (lf 98966516703378) (lf 98966516703378)) (lf 136902151184553) (lf 120960977551514) (lf 3522823)) (node (lf 123708011454609) (lf 1035945575462789254) (lf 1859683) (lf 3539279)) (node (lf 1053944578930204810) (lf 936862535504150670) (lf 132507057873101) (lf 3539321))) (node (node (node (lf 1171471) (lf 138550679928886) (lf 1171471) (lf 1171471)) (lf 102816619585683) (lf 52232641470487) (lf 66527500640313)) (node (lf 5972959255) (lf 12953542829) (lf 68725718556701) (lf 3211559)) (node (lf 10846928735012546469894) (lf 14564270217) (lf 15638257831) (lf 3375457)) (node (lf 26941189349415) (lf 62128917192721) (lf 13577380161132188794928) (lf 3539327)))) (node (node (node (node (lf 1105927) (lf 113260167282716) (lf 1105927) (lf 1105927)) (lf 62125695688749) (lf 1728595) (lf 1666395090623021106)) (node (node (lf 82208726765350394861289480) (lf 136352327729216) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 31339772796967) (lf 8120901719) (lf 16980549853)) (node (lf 120409073868939) (lf 1441187618644951072) (lf 9298167940976408625308) (lf 3391803)) (node (lf 11342766217) (lf 1053955576194228362) (lf 1117024664621465800) (lf 3441003))) (node (node (node (lf 13356032135) (lf 1785946) (lf 13356032135) (lf 13356032135)) (lf 132503030849705) (lf 1089990970954121427) (lf 13724936101522781667380)) (node (node (lf 5570256915) (lf 138552827412566) (lf 5570256915) (lf 5570256915)) (lf 3825655849) (lf 1794139) (lf 3187075)) (node (lf 4362346525) (lf 56630687948871) (lf 106390194929471084095471648) (lf 3260741)) (node (lf 10994736874783114616842) (lf 15906480269) (lf 129207784521898) (lf 3391859))) (node (node (node (lf 9597722763) (lf 138550143057966) (lf 9597722763) (lf 9597722763)) (lf 63225610018867) (lf 16443449557) (lf 1990887)) (node (node (lf 5838659603) (lf 136354877866086) (lf 5838659603) (lf 5838659603)) (lf 1116998273120764072) (lf 53332555817045) (lf 3490065)) (node (lf 368681) (lf 7047028807) (lf 16242229475) (lf 3408215)) (node (lf 7315267629) (lf 1712209) (lf 139104396091597) (lf 3391869))) (node (node (node (lf 43433863536651) (lf 119859250413626) (lf 43433863536651) (lf 43433863536651)) (lf 1089973376620331187) (lf 12617996333166656798742) (lf 13872528070709319761976)) (node (lf 3825377289) (lf 16980074677) (lf 123709890977997) (lf 3359023)) (node (lf 127005338443943) (lf 58829174317131) (lf 1044962122311188646) (lf 3514795)) (node (lf 1360113478899417102) (lf 123709085573321) (lf 132507057660081) (lf 100065222246416)))) (node (node (node (node (lf 4764917767) (lf 126454307012636) (lf 4764917767) (lf 4764917767)) (lf 62126769446959) (lf 63228026216531) (lf 16309313715)) (node (node (lf 114909770817679) (lf 123159127523406) (lf 114909770817679) (lf 114909770817679)) (lf 1396146674501828630) (lf 66526963769417) (lf 25636634718)) (node (lf 981886983818403978) (lf 11806492703664302850080) (lf 6376087639) (lf 3522875)) (node (lf 15637815465) (lf 6241755211) (lf 1117024664621220008) (lf 3178861))) (node (node (node (lf 2751602697) (lf 1966192) (lf 2751602697) (lf 2751602697)) (lf 132504104607917) (lf 1744981) (lf 134706483601589)) (node (node (lf 12013723795) (lf 131956025983066) (lf 12013723795) (lf 12013723795)) (lf 8120639541) (lf 12765570287405265141786) (lf 3326211)) (node (lf 53330676293661) (lf 118211393167559) (lf 123709890961569) (lf 3211591)) (node (lf 129205167038635) (lf 12322848423588720623686) (lf 62129722712109) (lf 3277173))) (node (node (node (lf 13624270987) (lf 117659958689846) (lf 13624270987) (lf 13624270987)) (lf 63225878470707) (lf 1761367) (lf 1892535)) (node (node (lf 47832446984199) (lf 136355146301546) (lf 47832446984199) (lf 47832446984199)) (lf 172627285327898) (lf 68725718605909) (lf 3490077)) (node (lf 1482925) (lf 14027399367) (lf 57731273252903) (lf 3539287)) (node (lf 15906218155) (lf 62127843434569) (lf 1135037413930401964) (lf 3506557))) (node (node (node (lf 113809185431691) (lf 131953878499386) (lf 113809185431691) (lf 113809185431691)) (lf 3825639475) (lf 14564384967) (lf 16712016057)) (node (lf 1269787) (lf 12953493661) (lf 121510733455517) (lf 3506479)) (node (lf 127005338427527) (lf 58829174300683) (lf 62129454243881) (lf 3359079)) (node (lf 97318524510351) (lf 123709085573265) (lf 1085497268139327664) (lf 117657408552976)))) (node (node (node (node (lf 10134560903) (lf 136349911810076) (lf 10134560903) (lf 10134560903)) (lf 62126769446953) (lf 12470512451469814947858) (lf 2007157)) (node (node (lf 7674638256168252850316) (lf 136353267253326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 828762948696850582) (lf 136903762043093) (lf 8658067521)) (node (lf 10478164982626875817996) (lf 106115221553312) (lf 53332690051161) (lf 3440961)) (node (lf 1400875) (lf 5436448781) (lf 1630362445917470794) (lf 3375473))) (node (node (node (lf 109960827576454) (lf 100067235512366) (lf 109960827576454) (lf 109960827576454)) (lf 132503030800529) (lf 6241853525) (lf 139104664330421)) (node (node (lf 14161436819) (lf 128657893703776) (lf 14161436819) (lf 14161436819)) (lf 106115288719541) (lf 120410684874907) (lf 3482023)) (node (lf 53330676293649) (lf 118211393151111) (lf 1013430876934635680) (lf 3408207)) (node (lf 129205167022219) (lf 114912858300615) (lf 68727060930605) (lf 3408249))) (node (node (node (lf 15944059559947) (lf 128655075131446) (lf 15944059559947) (lf 15944059559947)) (lf 11289920815357093109778) (lf 52232775721031) (lf 70926621122665)) (node (node (lf 117659959222418) (lf 138554572243056) (lf 117659959222418) (lf 117659959222418)) (lf 12550758555) (lf 53332555767837) (lf 3227941)) (node (lf 56628540153895) (lf 14564335817) (lf 1612345848116068390) (lf 3490139)) (node (lf 1417357) (lf 62128917192781) (lf 62129722499121) (lf 3408255))) (node (node (node (lf 113811198697611) (lf 113262583201856) (lf 113811198697611) (lf 113811198697611)) (lf 11363716797751741530132) (lf 972895731106496662) (lf 2072701)) (node (lf 50029725442059) (lf 16980123805) (lf 139103322218709) (lf 3522869)) (node (lf 1035927981128999046) (lf 120410416455883) (lf 66528037642281) (lf 3506535)) (node (lf 96768768688294) (lf 132505178579089) (lf 1990771) (lf 128652524994576))))) (node (node (node (node (node (lf 1204359) (lf 1277980) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 8855446076609906966728) (lf 1666395641519816786)) (node (node (lf 26940249612303) (lf 128655746220096) (lf 26940249612303) (lf 26940249612303)) (lf 1482901) (lf 66526963769431) (lf 1711438235534458972)) (node (lf 120407060603019) (lf 1135012671294636188) (lf 139103053717661) (lf 3506487)) (node (lf 7046897705) (lf 129206509461643) (lf 136905372803273) (lf 3342697))) (node (node (node (lf 13355835527) (lf 1572928) (lf 13355835527) (lf 13355835527)) (lf 132503030849709) (lf 133605361377491) (lf 68727329415221)) (node (node (lf 3422740499) (lf 131955757547606) (lf 3422740499) (lf 3422740499)) (lf 35737953558569) (lf 136904298930377) (lf 8657969217)) (node (lf 8117288054694580748428) (lf 14228750536) (lf 106390194929471084095537232) (lf 3178821)) (node (lf 58827026554891) (lf 14832771277) (lf 129758144512202) (lf 3506545))) (node (node (node (lf 5033287691) (lf 131953073193006) (lf 5033287691) (lf 5033287691)) (lf 8855301943827363070096) (lf 16443416787) (lf 2040039)) (node (node (lf 116560313417877) (lf 128658296356966) (lf 116560313417877) (lf 116560313417877)) (lf 1116998273120780468) (lf 990912328639266970) (lf 3211535)) (node (lf 105563922071696) (lf 1646665) (lf 63229100089443) (lf 3162451)) (node (lf 3288703019) (lf 114363102478478) (lf 132507057873069) (lf 3187075))) (node (node (node (lf 25839664226315) (lf 105565599039546) (lf 25839664226315) (lf 25839664226315)) (lf 133603213631667) (lf 47834326425623) (lf 13872528070710125199448)) (node (lf 3825393673) (lf 12953542813) (lf 68725718491165) (lf 3162411)) (node (lf 10847144907794660253702) (lf 15638012041) (lf 128108608413863) (lf 3408225)) (node (lf 26941189349391) (lf 123709085573325) (lf 13577380161131920359472) (lf 85771570872336)))) (node (node (node (node (lf 1543626759) (lf 117658213859356) (lf 1543626759) (lf 1543626759)) (lf 35737416622121) (lf 63227757764691) (lf 16443662563)) (node (node (lf 82209907356971112272592904) (lf 138551351017536) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 31339772796951) (lf 66526963769429) (lf 16980484317)) (node (lf 837755303000948874) (lf 1441222253865271344) (lf 6510338139) (lf 3440955)) (node (lf 15637749927) (lf 1053962173263995018) (lf 1117024664621465768) (lf 3457387))) (node (node (node (lf 7305658333200028598407) (lf 1835104) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783057) (lf 981902380739747986) (lf 13724936103172250435636)) (node (node (lf 10403094675) (lf 123159932829786) (lf 10403094675) (lf 10403094675)) (lf 66524279136297) (lf 12765570287955625001034) (lf 3195139)) (node (lf 6509830173) (lf 56630151012359) (lf 106390194929471083827036192) (lf 3293509)) (node (lf 102816082665643) (lf 1695823) (lf 1941613) (lf 3424627))) (node (node (node (lf 13624254603) (lf 102266795671606) (lf 13624254603) (lf 13624254603)) (lf 63225878454323) (lf 16443482325) (lf 1990871)) (node (node (lf 5838659591) (lf 138553901154406) (lf 5838659591) (lf 5838659591)) (lf 1531963) (lf 53332555817037) (lf 3375385)) (node (lf 160532187676712) (lf 5973352521) (lf 16242262243) (lf 3424599)) (node (lf 11879686315) (lf 53331750412365) (lf 139104396091565) (lf 3416479))) (node (node (node (lf 43433863536647) (lf 123157785346106) (lf 43433863536647) (lf 43433863536647)) (lf 1089971177462849682) (lf 12617996332616565440534) (lf 16712114409)) (node (lf 5973155861) (lf 12550774941) (lf 139103322218715) (lf 3408175)) (node (lf 100616656707719) (lf 58829040082955) (lf 1908841) (lf 3539297)) (node (lf 1360113478899384334) (lf 132505178595529) (lf 132506789224625) (lf 102264245534736)))) (node (node (node (node (lf 4765048839) (lf 128653330300956) (lf 4765048839) (lf 4765048839)) (lf 62125695688721) (lf 63227757748243) (lf 16309182643)) (node (node (lf 114910844690577) (lf 126457662455886) (lf 114910844690577) (lf 114910844690577)) (lf 1396146674501730326) (lf 8120967257) (lf 8658067577)) (node (lf 1286173) (lf 12953526433) (lf 6376087631) (lf 3350935)) (node (lf 15637881001) (lf 7315497035) (lf 1925227) (lf 3244397))) (node (node (node (lf 4899086345) (lf 1982578) (lf 4899086345) (lf 4899086345)) (lf 132503030833297) (lf 5973385299) (lf 139104933028053)) (node (node (lf 14161207443) (lf 136354072559706) (lf 14161207443) (lf 14161207443)) (lf 66524816023593) (lf 121510733439179) (lf 3350935)) (node (lf 4362346513) (lf 127007486189767) (lf 123709890896033) (lf 3162443)) (node (lf 102816082649227) (lf 12322848423588720623630) (lf 68726792478797) (lf 3309941))) (node (node (node (lf 11476885643) (lf 119858981978166) (lf 11476885643) (lf 11476885643)) (lf 63225610002451) (lf 52232775721043) (lf 1761463)) (node (node (lf 118209782145159) (lf 138554169589866) (lf 118209782145159) (lf 118209782145159)) (lf 1414162721943142426) (lf 68725718605901) (lf 3522845)) (node (lf 12081004712) (lf 14564270279) (lf 56631493189671) (lf 3359067)) (node (lf 1450157) (lf 62128917192783) (lf 1135039063399170220) (lf 3539325))) (node (node (node (lf 96216999387271) (lf 133053390143546) (lf 96216999387271) (lf 96216999387271)) (lf 7852171315) (lf 14430134471) (lf 16711884985)) (node (lf 32437539397651) (lf 16980123829) (lf 139103053766861) (lf 3522863)) (node (lf 819750800968704134) (lf 12175256455500821782538) (lf 66527500755017) (lf 3408231)) (node (lf 97318524477583) (lf 132505178595473) (lf 132506990543024) (lf 119856431841296)))) (node (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (lf 62125695639569) (lf 12470512453668838203410) (lf 68727597867123)) (node (node (lf 7674638256168252850312) (lf 138552290541646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1515577) (lf 123709622509769) (lf 8658034801)) (node (lf 10805813403) (lf 178126521466952) (lf 53332690051153) (lf 3473729)) (node (lf 58827026571307) (lf 7315628109) (lf 1630362445917470762) (lf 3408241))) (node (node (node (lf 109962438189190) (lf 105564793733166) (lf 109962438189190) (lf 109962438189190)) (lf 132504104607889) (lf 5973385237) (lf 1117027414004367540)) (node (node (lf 7748434236364146507923) (lf 131956428636256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115288719529) (lf 120960977617098) (lf 3514795)) (node (lf 106113677893777) (lf 127007486173319) (lf 123709823844512) (lf 3440975)) (node (lf 837765199746654346) (lf 114912858300559) (lf 13429788191944845393964) (lf 3424633))) (node (node (node (lf 24740957921293) (lf 131953610063926) (lf 24740957921293) (lf 24740957921293)) (lf 102816619602099) (lf 52232775720983) (lf 70926621122649)) (node (node (lf 117659959222406) (lf 136355683172466) (lf 117659959222406) (lf 117659959222406)) (lf 102816351084699) (lf 68725987057741) (lf 3260709)) (node (lf 56628540203047) (lf 15638077641) (lf 1612345298024710182) (lf 3539291)) (node (lf 1941677) (lf 53331750395921) (lf 62129454063665) (lf 3441023))) (node (node (node (lf 113811198697607) (lf 117660629778496) (lf 113811198697607) (lf 113811198697607)) (lf 1482931) (lf 1777753) (lf 68727329366109)) (node (lf 50031738724379) (lf 16980025501) (lf 123709890928797) (lf 3359031)) (node (lf 1384489) (lf 129206509478091) (lf 13282196226605859799080) (lf 3539303)) (node (lf 792729753094504590) (lf 132506252353737) (lf 64329148555347) (lf 131951059927056))))) (node (node (node (node (node (lf 1204363) (lf 100066027552796) (lf 1204363) (lf 1204363)) (lf 35737416622125) (lf 8265082710607389065360) (lf 1666395641519816754)) (node (node (lf 44533509398543) (lf 131954281152576) (lf 44533509398543) (lf 44533509398543)) (lf 2007221) (lf 6510288983) (lf 139104664527069)) (node (lf 120409073885339) (lf 1581121) (lf 139103053652125) (lf 3522871)) (node (lf 11879653543) (lf 129207314768011) (lf 136905372803241) (lf 3359083))) (node (node (node (lf 11208417415) (lf 1687630) (lf 11208417415) (lf 11208417415)) (lf 106114751783081) (lf 120410953375891) (lf 68727597867093)) (node (node (lf 5570224147) (lf 133055269191766) (lf 5570224147) (lf 5570224147)) (lf 4362543159) (lf 1008925627905638600) (lf 8657838145)) (node (lf 1318945) (lf 1630279) (lf 106389051217826615441096736) (lf 3195205)) (node (lf 58827831861259) (lf 15906513101) (lf 129758144512170) (lf 3539313))) (node (node (node (lf 2885902347) (lf 133052584837166) (lf 2885902347) (lf 2885902347)) (lf 1466419) (lf 14295916693) (lf 2040023)) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 1116994424628740264) (lf 120410617757850) (lf 3375377)) (node (lf 123156108116112) (lf 5436416071) (lf 194621209362531) (lf 3342675)) (node (lf 7315234859) (lf 114363102445710) (lf 139104127639757) (lf 3219847))) (node (node (node (lf 25839664226311) (lf 113262180548666) (lf 25839664226311) (lf 25839664226311)) (lf 133603213598867) (lf 12617996333166656897094) (lf 13872528070710125199416)) (node (lf 5972877321) (lf 16980123835) (lf 105180088500219139439820828) (lf 3244331)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 15504007335) (lf 3440993)) (node (lf 26941189316623) (lf 132505178595533) (lf 132507057856721) (lf 1179664)))) (node (node (node (node (lf 2617368583) (lf 119857237147676) (lf 2617368583) (lf 2617368583)) (lf 26941189333009) (lf 63228026200147) (lf 16443662547)) (node (node (lf 88520417992841) (lf 117661569302606) (lf 88520417992841) (lf 88520417992841)) (lf 30239992635415) (lf 6510288981) (lf 139104597410012)) (node (lf 981870491076804746) (lf 1441222253865271328) (lf 6510338135) (lf 3473723)) (node (lf 12416589993) (lf 1679437) (lf 1080992019110232232) (lf 3506539))) (node (node (node (lf 1122313) (lf 1884262) (lf 1122313) (lf 1122313)) (lf 132504104607919) (lf 1089988771796639890) (lf 139104933028083)) (node (node (lf 14161191059) (lf 126458467762266) (lf 14161191059) (lf 14161191059)) (lf 8120639543) (lf 12765570287955625000986) (lf 3219847)) (node (lf 35736342732817) (lf 56630687883271) (lf 106390194929469984315408416) (lf 3342661)) (node (lf 96218878664843) (lf 44535523106831) (lf 68727060930667) (lf 3473779))) (node (node (node (lf 10403045515) (lf 105565330604086) (lf 10403045515) (lf 10403045515)) (lf 63225475784723) (lf 16443416725) (lf 1990839)) (node (node (lf 5838921751) (lf 131957099724906) (lf 5838921751) (lf 5838921751)) (lf 172627285393450) (lf 68725987057755) (lf 3490073)) (node (lf 1417385) (lf 7047094345) (lf 1892455) (lf 3473751)) (node (lf 1417387) (lf 62127843434573) (lf 1135039063399416012) (lf 3441021))) (node (node (node (lf 9961593089371192508422) (lf 126456320278586) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1089973376486105234) (lf 119311441748167) (lf 16712114393)) (node (lf 10330573028833030750228) (lf 16980074669) (lf 123709890977949) (lf 3440943)) (node (lf 100617059360903) (lf 58829979639883) (lf 66528037642343) (lf 3162467)) (node (lf 1360112928808026126) (lf 114912858284177) (lf 132506990739664) (lf 105562780467216)))) (node (node (node (node (lf 79187223900077411688054791) (lf 131951865233436) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 62126769446957) (lf 63228026183699) (lf 133605898215603)) (node (node (lf 7674566190327676371080) (lf 128656685744206) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1396146124410372118) (lf 8120901705) (lf 8658067569)) (node (lf 10477894764999764770828) (lf 12953460897) (lf 6376054863) (lf 3375425)) (node (lf 15637749897) (lf 6241787981) (lf 59930565173291) (lf 3342701))) (node (node (node (lf 92918464454791) (lf 2031736) (lf 92918464454791) (lf 92918464454791)) (lf 106114751733905) (lf 6241820755) (lf 139104933028021)) (node (node (lf 12013756563) (lf 138553095848026) (lf 12013756563) (lf 12013756563)) (lf 8120705081) (lf 121510733439131) (lf 3416479)) (node (lf 6509830161) (lf 113812943986823) (lf 123709622460577) (lf 3342667)) (node (lf 129205167055019) (lf 12322848423588720590862) (lf 68726792478765) (lf 3252619))) (node (node (node (lf 13624369291) (lf 123157516910646) (lf 13624369291) (lf 13624369291)) (lf 63225878437907) (lf 48934106587207) (lf 1117025763931635894)) (node (node (lf 100065692762246) (lf 133057014022256) (lf 100065692762246) (lf 100065692762246)) (lf 12550824107) (lf 68725718605853) (lf 3178789)) (node (lf 1368103) (lf 15638012103) (lf 1612345848116297798) (lf 3391835)) (node (lf 11879686285) (lf 53331750412305) (lf 1974385) (lf 3359103))) (node (node (node (lf 113809185431687) (lf 136351925076026) (lf 113809185431687) (lf 113809185431687)) (lf 3825639445) (lf 14430134423) (lf 136905641238745)) (node (lf 50029725442067) (lf 12953428125) (lf 121510733389981) (lf 3162419)) (node (lf 1035927981531660455) (lf 12175328513094859710474) (lf 66527500754985) (lf 3424615)) (node (lf 96218744414351) (lf 132506252353741) (lf 132506722107568) (lf 123154966773776)))) (node (node (node (node (lf 13355786375) (lf 1425454) (lf 13355786375) (lf 13355786375)) (lf 62126769446929) (lf 120410953392339) (lf 66528306159701)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737953558581) (lf 136904298930391) (lf 8658034785)) (node (lf 121506840682651) (lf 1679561) (lf 53332690051105) (lf 3506497)) (node (lf 58827831877675) (lf 14027432139) (lf 1630362445917274154) (lf 3441009))) (node (node (node (lf 1138699) (lf 117659421818926) (lf 1138699) (lf 1138699)) (lf 7084346957107568115856) (lf 7852499029) (lf 1135041812513849524)) (node (node (lf 3557007381) (lf 133055940280416) (lf 3557007381) (lf 3557007381)) (lf 136902151184567) (lf 990912328639266970) (lf 3547567)) (node (lf 123705863938193) (lf 963883583378350214) (lf 123709823778976) (lf 3457359)) (node (lf 1053944579064430763) (lf 113813078204559) (lf 13429788193594314162220) (lf 3449251))) (node (node (node (lf 918828891648401546) (lf 133053121708086) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213615283) (lf 48934106488855) (lf 66528306077753)) (node (node (lf 5972877333) (lf 138554706460786) (lf 5972877333) (lf 5972877333)) (lf 102816283967642) (lf 53332555702301) (lf 3309861)) (node (lf 56628003266567) (lf 14027399305) (lf 15638257891) (lf 3244381)) (node (lf 15906218125) (lf 62128917192777) (lf 13577380161132188991568) (lf 3473791))) (node (node (node (lf 783705509597364358) (lf 119859653066816) (lf 783705509597364358) (lf 783705509597364358)) (lf 12148170901) (lf 53332287348821) (lf 14020102025498824900700)) (node (lf 102814874558611) (lf 16979959965) (lf 139103322218701) (lf 3408183)) (node (lf 7046766631) (lf 129207314784459) (lf 136905372803303) (lf 3178857)) (node (lf 96768768688270) (lf 123709085524113) (lf 64329148555315) (lf 133050571571216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20f610a821f1079 0x20f43f482130fdd 0x20f61ad83248fd3 0x238e1e483530789) (w 0x1792472c3270aad 0x1f643b948e78fd2 0x23a63df86ee8ee7 0x15bc46048eb8eee)) (q (w 0x1f6438b48ed9172 0x23c6028807e91df 0xc4c390c6bf0e41 0x23d63df87bc91e7) (w 0x1efc3cf48f78e36 0x87c18948f98f7a 0x23f63df876691f7 0x240629688ff8f7a))) (q (q (w 0x1f9c2b7821f0bc9 0x1992481c79f105e 0x1f5c34949058ade 0x1f643dc49078d82) (w 0x242e3ec87d69213 0x14b4486c6930ec6 0x155c3b987b8921f 0x1c22488c56f120a)) (q (w 0xf8c3fc49138fb2 0xf8c3f34915918e 0x1aec3bc49179066 0x1ee248dc55d1233) (w 0x2476349890b9216 0x23bc375491f920a 0x242648486fc9243 0x20f2491c3810979)))) (q (q (q (w 0x249e1e38925873e 0xc92494c7d90f35 0x19a2495c3e907de 0xd7c016492d91fe) (w 0x1edc3ca492f877a 0x16f618e85bd0e52 0x80a365c76b0d95 0x5740f44931836e)) (q (w 0x24d610983129267 0x208a49bc7e10d25 0xf2249cc81f036e 0x15bc4734927924e) (w 0x20b4286882a91cf 0x24f60d181ea9277 0x179249fc81f1046 0x1e6c189852d0cc6))) (q (q (w 0x224a0c7170ec6 0xfcc1e3494384ce 0x1bde3e286f6928b 0x1a024a3c2a90521) (w 0x17824a4c6950c52 0x15bc4a5c66b11f2 0xc924a6c6950b5e 0x253e1a9834107ce)) (q (w 0x25460ff80530b51 0x17ba4a9c9130e2d 0x110449249558b82 0x130c260853d0a7e) (w 0x1d7c3db872892af 0x21e2273c4e7063a 0x21923afc88d05ca 0x1d7e3af82fb05e2))))) (q (q (q (q (w 0x1f224acc3f10a81 0xbec41c495b8d82 0x1dac3b4495d904a 0x1cfa4b0c71f12bf) (w 0x8e418d49638f46 0x259e1fe854092cb 0x25a641686a71049 0x1bcc4b5c76b0e81)) (q (w 0x25be35c870092db 0x1c663e587cd0e31 0x224b8c5131055 0x1d524b9c101020a) (w 0x25d63b187558fb2 0x1c2a4bbc6bd0e21 0x25dc3ad49798f9a 0x2194353886c92ef))) (q (q (w 0x25f634d88c292f7 0x25fe45686a710fd 0x260607f81030011 0x1b8418e86b50e5d) (w 0x26161f583249307 0x14f42a084ff09f6 0x262619c83c0930f 0x1a4a4c5c4eb1309)) (q (w 0x13ec19247dd8fba 0xdec261498d89fe 0x5c40fd498f89ea 0x264e4b083109323) (w 0x7b44cac6bb0de1 0xa7414a49978e3a 0x2204287887c9333 0x44c00381109337)))) (q (q (q (w 0x44e1f283248223 0x267641385171051 0x19a24cfc7d90df9 0x267c38b49a191ee) (w 0x1d324d2c2951347 0x1f643a449a78f7e 0x18f41d3868e8e93 0x1e8c3ef49a9864a)) (q (w 0x7b4378c6930de2 0x1bd635f86f49357 0x269c39e49ad83da 0x6be0d781fe935f) (w 0x1d8a4d8c4f50649 0x1f343e547498e92 0x220415488c09367 0x89c0aa49b590ae))) (q (q (w 0x26e61108154936f 0x89c42549bb9096 0x1c9418e49bb9376 0x53435a86e0937b) (w 0xc7413b872f0d6b 0x1b861c184c284ef 0x26e24dfc50f1059 0x6dc0fd49b9844e)) (q (w 0x270e0db85a89383 0xb444e2c9790dfd 0x14ba4e4c297138f 0x1f6439c492d925a) (w 0x272e1fe898c8e73 0x1d2c3abc7cd0ead 0x273e34a8838939b 0x274641c89cb1065)))))) (q (q (q (q (q (w 0x274e41286a1106d 0x222a4eac6a11151 0x209a4ebc69d0d4a 0x1a5446049d9876e) (w 0x1a7c41b49db8d32 0x1a8c46049dd905a 0x1a7c44549df8d3a 0x1a8446049e19102)) (q (w 0x1c024f0c9e10d4e 0x1d044ec48e991d2 0x1fa35ec6f30d7a 0x1d061e383c100a6) (w 0x14fc1e083a10649 0x20a24f1c3e513b3 0xe0c25e49e592e2 0x27a60b8820293cf))) (q (q (w 0x1a4c18888ef0fad 0x17d40e981fa8faf 0x156a4f5c3f1044a 0x27be41989ed8ade) (w 0x20c24f8c9bf1051 0x27d641a89f38a8a 0x14ba4fbc5451175 0x20b4402883909c2)) (q (w 0x1ec0da81fe93f3 0x253e4a785f693f7 0x17d42f8835d0b21 0x59c113820093fb) (w 0x1f863b587e093ff 0x277c45e869f11b1 0xd6c1b085f693bf 0x280e35d87a09403)))) (q (q (q (w 0x204446184d71159 0x73c0ee85a8940b 0x28261d385d4940f 0x1ee4505c7d90f0d) (w 0x177c47c866a941b 0x284619e83c6941f 0xb1616481510589 0xb260a78153058d)) (q (w 0xc4a509c2110625 0x265e3488211132e 0x1eb250ac40b08f5 0x28663868a178f7e) (w 0xf1c1e4839f0719 0x24a649487869437 0x287e2ce8a1d8bc2 0x1c5c3ecc7d90f51))) (q (q (w 0x17c41d385d29443 0x28960ca8a238bee 0x1e1a513c33b078d 0xe2a477c30f11de) (w 0x28a626084c70742 0x209c26384750791 0x8fa515c5111276 0x1c641874a2d831e)) (q (w 0x5744cb4a2f8d06 0x1dc40f87e71463 0x177a519c06300fa 0x1f9a51ac5af0ade) (w 0x209c03b8a330276 0x41c16f4a338a22 0x66c12382531046 0x1e1c3d485a10c0e))))) (q (q (q (q (w 0x125433487b90d82 0x1a4419d83c906d2 0x19544108511104e 0x28de32688350c3a) (w 0x166c51cca0b0f91 0x20cc2d7867f1477 0xc9419983c707da 0x109c26084c909e6)) (q (w 0xda41c1837b0012 0x1a4451b89731456 0x187428888271276 0x28ae4f8864d106a) (w 0x91c12982df1045 0x1ea42d086070336 0x19a43dc86c10f0e 0x20843488369092a))) (q (q (w 0x28de32688350caa 0xc941f68a351065 0x28d634883a50796 0x1e6c51a84750e81) (w 0x1ea4039807b0d82 0x109c20f86050012 0x28dc26384c30816 0x1874288882712e6)) (q (w 0x1e6a51ec64d106a 0x28d43028a3f8fb2 0x130c1e0840b083e 0x193441a861d098e) (w 0x16b42fa8832946b 0x7b42cd8205042a 0xc92520c6eb0f0e 0x15b423d8367083e)))) (q (q (q (w 0x1ee4334866708fa 0xdec1de8a410d82 0x2906031869106d2 0xa443d587cd0dfd) (w 0x41c41182530c0e 0x1f9c0ae8a41146a 0x1dc00c8021103e 0x28ac51e833b00fa)) (q (w 0x208428888271276 0x1874328882f0caa 0x28ae4f8864d106a 0x1ea436087c90d05) (w 0x142a520c691147b 0x11ec25e8449074a 0xf0452086050816 0x13c03f833b0042))) (q (q (w 0x131a285c9f11276 0x1ea251aca3508ea 0x28f4303495b92b6 0x29063488253147b) (w 0x2403e80770a15 0x29044118109009e 0x1954410864d106a 0x142e49d883913e2)) (q (w 0x42c004833b0791 0x24ec51a81090a16 0x29044118651105e 0x208432688350c3a) (w 0x142e41c89f10caa 0xf2c24a812d1259 0x209c348833b078e 0x193441a861d0a22))))))) (q (q (q (q (q (q (w 0x17bc419492d89c2 0x42451b4a358b5a 0x291614083029487 0x1fca523c7b90cd5) (w 0x283a524c7ff0c9a 0x283e34885af0ade 0xb42525c9b30f75 0x94c4a9c30f12a6)) (q (w 0x265e09d8996949b 0x68c0f788e90521 0x73c0e04a4f84a6 0x2942529c2df14a3) (w 0x1aa2528c2df00a2 0x436b8a558f8a 0x6740d28a57829a 0x296e30f866894b3))) (q (q (w 0x29760a685b30af9 0x16fc26c86230d05 0x296c52e814b0ae6 0x16841b6831d091e) (w 0x1ab400081a50b3a 0x1b5c392877f0f26 0x1cc439986ab0d5e 0x15741a580130662)) (q (w 0x1c043bb82950ab2 0x1ae43dc87c90f12 0x1bb437786c10d6e 0x143c28886910dd6) (w 0x191c4cd414b8a8a 0x1dc004436d9116 0x24ec41387e70212 0x144441182df009e)))) (q (q (q (w 0x1fc0058a58891f 0x91c16f804f03c2 0x20c10788230336 0x7bc0f6819b091e) (w 0x293c12a824b0296 0x20b441a824700c6 0x1254334448f9062 0x1abe32689f08c47)) (q (w 0x187441b448f891e 0x20d432386070e63 0x1abc4f8883913ea 0xa4437f86b70f56) (w 0x290c411448f891e 0x20142708a410a16 0x1ec515861d0012 0x207c41b883500fa))) (q (q (w 0x144441388391062 0x27c432686471276 0x1abe3e687aa8a17 0x19344fa850b1059) (w 0x123e247850b93e2 0x123e247815d0a15 0x1bfc334845d0525 0x1eac36086b70f72)) (q (w 0x19a222ec6910f52 0x118c22a82931212 0x1176348845d0c12 0x27c4231c651105d) (w 0x1954410448f891e 0x7ba247c48f0a17 0x123c4f8477f8346 0x1eac3e68774891f))))) (q (q (q (q (w 0x123e157848e9337 0x296e46586511151 0x296c32286471141 0x2976323883694b7) (w 0x2212247c48f13e2 0x20e252fc8d30552 0x191c45347318e62 0x19344544a618c86)) (q (w 0x229a530ca6111ba 0x217a429c8530c9e 0x214e42986550c9a 0x24860f589210621) (w 0x123e247850b13e1 0x142e35586a90001 0x2982354c3530685 0xa5414b82af04a6))) (q (q (w 0x298e3c3859e8d57 0x298a532c9b30f39 0xa41e34a638d82 0x29a630e860894cf) (w 0x94c16789c5052d 0xf2435483c494d7 0x29b60e681c28d53 0x1c2c537c7cd0dd9)) (q (w 0x80c536820094e3 0x53c0a8830294db 0x21dc0d1884894e7 0x1a0c51c85a094eb) (w 0x29de34882df0336 0xda453b82471479 0x1a4426084c70992 0x4b43b3852e947b)))) (q (q (q (w 0x1ef440286b909c2 0xf2c15786691456 0x1a4423e8473078e 0x19544108511104e) (w 0x20d432388370c3a 0x138434147bd8c9a 0x208c51e8107100a 0x207a515c69104a6)) (q (w 0x55c0ae8a778406 0x31c193847a94f3 0x1bfc3ba82970aba 0x181c3d586b714f2) (w 0x187432a88211456 0x193441a8647106e 0x12f426486829457 0x28ac0cd85a106d2))) (q (q (w 0x24ec348878b0f9e 0x20dc30e8651105e 0x1ef432688350c8e 0x2014157892c8f7b) (w 0x424083810b0012 0x181c1298823147a 0x24ec3de86b90f5a 0x20dc30e86551042)) (q (w 0x1ef632688350c8e 0xfb42cd85af1065 0xdec35c83250f16 0xf241e387ad06d2) (w 0x102c23a841f0c0a 0x20dc41a861d0f7a 0x144441388391062 0x24ec41789f5105a)))))) (q (q (q (q (q (w 0x27c432386510c9a 0x1f40de448f891e 0x130c4fc810712e6 0x132428f851d0a36) (w 0x1a443b187c90cfe 0x20e432388370c3a 0x16940e985ad106a 0x24ec1c085ab00a2)) (q (w 0x19342a58511104e 0x146e24789f10ca2 0x175428ec3ed0649 0x11d420f83a90782) (w 0xb5228fc4c70986 0x5740f747bd84a6 0x1c243de8939125b 0x18c28d86c10dd6))) (q (q (w 0x20d441786551042 0x74c28f80f30336 0x19342a585a50b56 0x209c24783810ca2) (w 0x146e4f8893b0a22 0x1ef435fc6bf0e25 0x42433f88230faa 0xcec25e80090992)) (q (w 0x146c02a83c908ea 0x74c0cd851f01e6 0x16942d5861d0b5a 0x152c4108837106a) (w 0x191c328864d0702 0x24ec41388390caa 0x1444247869113e2 0x146e30e8682891f)))) (q (q (q (w 0x1572311c2af0c45 0x244c3e446eb82ba 0x1c4e270867e8e13 0x244e02a80570b55) (w 0xf224fcc5ad0d01 0x123c4164a2b8702 0x16940e9851e891f 0x19342a583810b56)) (q (w 0xd74203451f8ca2 0x16aa51ec5f10bea 0x117253dc05100a6 0x291a53ec2530c3a) (w 0xaa44cb4a478ade 0x29fe2b7866a932f 0x1c72540c5c10b4d 0x1444413471d8d76))) (q (q (w 0x24ec1c08a83905a 0x2a1e30d868e950b 0x254a544c02b0401 0x6dc0ff49538d22) (w 0x1c7638e87a09517 0xf8c2f24a8d8626 0x2a464e28290951f 0x2092549c5c10d1d)) (q (w 0x2a5e41b8a958552 0x230254cc9f10c8e 0x152a54dc8570c92 0x152a54ec6450c86) (w 0x26c254fc64f0ca6 0x2a8625e89b189e2 0x2a8e0848427098d 0x171c25e84f10649))))) (q (q (q (q (w 0xf242d284750666 0x2a0c328864d0a96 0x24ec542848f13e2 0x20845198824954b) (w 0x24ec34684c29467 0x1944326854b0b4a 0x2a9e2478a8513e2 0x2a0c03e82db0379)) (q (w 0x172455285ab00a2 0x1944326854b0b4a 0x2a9c2478a8513e2 0x2aae1ad847a9553) (w 0x2ab619283330782 0x109c05884bd09e2 0x171c5538aa90012 0x152c2d585a500a2))) (q (q (w 0x27c454186510c9a 0x123c542893b154a 0x4240e781c2950b 0x23ba553c4c7154b) (w 0x20942d08a990266 0x1a444188821100a 0x194441789f50caa 0x20b44f8864d150a)) (q (w 0x24ec24784f905ce 0x1304554c1cf0386 0x66c5538369154a 0x27c449d8427150a) (w 0x7b4310814a954b 0x207c54c815d1486 0x20c44108837106a 0x1fc04f8205105a)))) (q (q (q (w 0x20bc4fa86470caa 0x18c3268a850ca2 0x11ec1b183bd0142 0xc941df82df0166) (w 0xdec177806109e2 0x123c27c82e70292 0x4242608aa51506 0x24ec4f88009084e)) (q (w 0x19ac47a89028297 0x209454c856f07c6 0x208441b88330fce 0x20bc32386550d22) (w 0x1e441689f10ca2 0x11f41b085ef0296 0xb9c346832508f6 0x130416f84f10166))) (q (q (w 0x27c4213848f0212 0x24ec1bd8009154a 0x52e54183bf077a 0x240e27c89730981) (w 0x19ac017856d06cd 0x1b0436687b901e2 0x4c412982930dfa 0x1f9c41182af092a)) (q (w 0x208441b8835100a 0x13042788325105a 0x1a4423d80c70162 0x19343238655091e) (w 0xbe4f8893b084e 0x14bc2cd83e31469 0x1b0435b87630f12 0x1ade34886fd0dfe)))))))) (q (q (q (q (q (q (q (w 0x20941f1822f1065 0x1c5c3b183130a5e 0x1b5a297c2050d22 0x10640a687450f8a) (w 0x1ea42d0860b033e 0x7ec29786c10f0e 0x1adc148815702b6 0x188430f832506c2)) (q (w 0x130451b84c909e2 0x20dc23e83690956 0x240c40281310c8e 0x20d432a882104a6) (w 0xbd44dc44198c9a 0xa44412815703f6 0x106407989c712a6 0x208c157813104a6))) (q (q (w 0x20dc41a88050fce 0x19544df88311042 0x194441789f50c8e 0x240c4f8864d150a) (w 0xef449d837b091e 0x10664168a8300f2 0xba297c15d149d 0x14bc40f80790832)) (q (w 0x20dc41a8823055e 0xefc0a588311042 0x2a0c542837b077a 0x20bc32686470caa) (w 0x2a9405080630ca2 0x244f884271206 0x2ab2017c48f1276 0x12f405884f109ea)))) (q (q (q (w 0x24213802f098e 0x2a0c49d89f1091e 0x13c427a883c805f 0x14ba0a5c4bd0782) (w 0x20d4411881f055e 0x10664188821106e 0x294c297c27d04d9 0x24ec54284b90832)) (q (w 0x20bc32686470caa 0x28ca20cc9f10ca2 0x20b44108837055e 0x191c32a82e70d6f) (w 0xbc2478651105e 0xbec35b46cd93e2 0x106426086cd021a 0x24ec24784710296))) (q (q (w 0x194441786470caa 0x27c419d800500c6 0x52e541802f00fa 0x182c4968a6f0f55) (w 0x208c40f82530346 0x27d44188821106a 0x18142d68a868833 0x265c17388248d6f)) (q (w 0x20dc3f3881f02ba 0x102c20c882d1042 0x1f4010814b08f6 0x123c017833b00ee) (w 0x191c32a8a83150a 0x27c4328882f0c9a 0xbac136402f80c6 0x102c20c8a510297))))) (q (q (q (q (w 0x13c03d8053098e 0x123c031802f000e 0x1954541893b150a 0x27c4328882f0c9a) (w 0x12ec0a58a52805f 0x11d421383c90706 0xf1a0a5c64d0caa 0x2cc19283331556)) (q (w 0xb7c260826d09e2 0x10663268655131e 0xc9434783ed0ba1 0x4dc47746cd8c7a) (w 0x20c43f388250b36 0x17441fa882d0d22 0x20bc4fa868f0b5a 0xf241bd83690ca2))) (q (q (w 0xbc19d83c71276 0x123c5428a830c9a 0x27c432a88211532 0xc34311836c8f0f) (w 0x15b40cc8205105a 0x1c5c3dc87790ab2 0x1bf438186c10d76 0x9c00d8295058a)) (q (w 0x186c225847b018e 0x12e43668a990f0e 0xcec1e483c706f6 0x70420c81090012) (w 0xb9c17582ef02aa 0x19344fa86470d22 0x207c32a882102ba 0xbc0a58651105e)))) (q (q (q (w 0x2a144f8893b1506 0x424260401b891e 0xc9400484f1058b 0xf1c1bd83330676) (w 0x24ec4f8848f078a 0x131a1b6c02f1506 0x52c00d810b0706 0x24ec4f88a85091e)) (q (w 0x279a00dc02f1506 0xf2423a83331362 0xccc4d8414b8706 0xb3a20cc3c9097a) (w 0x94c0d186ab138a 0x11ec06388351046 0xc9419983c7124a 0x20c432689bf09e2))) (q (q (w 0x1954410815d150a 0x6c328882f103e 0x27c4017841906f6 0x1aae541893b091e) (w 0x1c3c3c3c7a30f19 0x68c3de85a10f1b 0x130407988351046 0x123c20c83690d56)) (q (w 0x20bc4fa8a831276 0x2084017864d0ca2 0x2a1441889f10caa 0x1b3200dc01b103e) (w 0x24bc0bb814f02a2 0x241bd84b5064a 0x109c20f83c9078e 0x2a1400d847708ea)))))) (q (q (q (q (q (w 0x193432886470caa 0x24ec541802f0296 0x1a3a00dc48f13e2 0x1b342e88177850e) (w 0x1a3a355c32507da 0x73c31e81ff03b2 0x1aae1e386ab02a6 0x191c23a841f096a)) (q (w 0x1aaa366c37b0c9a 0x193432383250666 0x73c0ea81fe8d57 0x29b416d82028f57) (w 0x11ec0588009004e 0x52c542868f0896 0x123c4f88a83005e 0x23be49d84c10036))) (q (q (w 0x17ac0ff82db0385 0x52c1dd88ef0ba2 0xdec35586cd0982 0x2a144f88a831276) (w 0x123c017801b0f56 0x23be0c381fe8d57 0xcec53681c302f6 0x1eac35583c706da)) (q (w 0x1b340a586510caa 0x24ec541802f0036 0xdb62478a8513e2 0x80c0c3802702f5) (w 0x66c55446ab83fe 0xf1c492847b0d56 0xdb427883250666 0x2a141b4837b0d9a)))) (q (q (q (w 0xbc0a586510caa 0x123c4f8893b1506 0x11d420c401b8036 0x2a0c017801b0792) (w 0x6e24789f11276 0xb42017c0550405 0x68c2cf414b84a6 0x167c3c682d286db)) (q (w 0x16b434744198346 0x1aae3e68788891f 0x111421746cd8dfe 0x240e1f683c68f1b) (w 0x2982497c5eb0ba1 0x1e2a49dca5b0a8a 0x18142cd87ad0f7e 0x254e35f82ce8f5b))) (q (q (w 0x7ac3c4ca6f0f11 0x1f143a249738b42 0x1f1439a47458e4a 0x262e274898a8e6b) (w 0x14e24cbc53d0a82 0xe0426349bf87e2 0x23ee34888fa938b 0xd661ac83570331)) (q (w 0x271e42282110ff9 0x271a4f8c48b0cd5 0x271a519c1e10426 0x1a4453f49c78fd2) (w 0x28de2d78684946b 0x178a521c425098d 0x1efc3bb4a4f8b5e 0x1efe19c83c88eef))))) (q (q (q (q (w 0x12f2528c4eb0649 0x11241924a5b89d6 0x29be19983c094c3 0x17820a9c1530489) (w 0x165e0f485590b2e 0x17bc2fa81930b21 0x2a0e24e832494ff 0xfc42fa4a858932)) (q (w 0x2a9625283249533 0x1812553c3550649 0x1ea62a286c10f52 0x1f0a554c4e914a1) (w 0x122c3344aab935a 0x53c1204aad8c3a 0x151444242418486 0x1f3439d42439106))) (q (q (w 0x1adc2cd473b8e16 0x1bbc3bc85968d6f 0x1b0435c86bb0f36 0xa5437e87010e06) (w 0x57434882af0ade 0x28ec3424597842a 0x1e1c2cf46b98d22 0x44a380c7d10d77)) (q (w 0x774504477987d6 0x28261f883c08fa3 0x28ee0ae8aab1469 0x1c92555c2810635) (w 0x1c9618e800114aa 0x2956124825114ad 0x190634582870c81 0x14f2557c3fd0649)))) (q (q (q (w 0x12a4558c541074a 0xb7a559c31f0646 0x260c0a6426584ca 0x2ad60ea831a9307) (w 0x2ade29f835b0a79 0x1a3a55cc44b0d1d 0x1afc1684abb8c5e 0x23240ae8846957b)) (q (w 0x1bf4149829504a6 0x1a4418987170d82 0xd661ac83428d83 0x1bf634c86a71119) (w 0x1e9255fc3e30a59 0xe041e047a58ed6 0xa4c4d183129583 0x2dc16c810c9347))) (q (q (w 0x50c1fc853e9587 0x1a4c4858668958b 0x14a2563c61d1217 0x1d5c3ed4ac9921a) (w 0x2b3634984ad1597 0x2b3e01982b901e1 0x2b4632686510a95 0x130425e80570715)) (q (w 0x2b5634d830e95a7 0x268635089a1061d 0x14e429e813f0811 0x174a56bc3230642) (w 0x8e42f84ad98752 0x2b762d7859a95b7 0x14b256fc57f0bed 0x1a4a570c46b0e92))))))) (q (q (q (q (q (q (w 0x2b8e3d187df8fbe 0x814572c56d0bed 0xadc189866b15cf 0x2a962518aa495d3) (w 0x2b62557c3f7155d 0x2bae2fb85ef03b2 0x15bc24a89010cd5 0x26c00c803c9203)) (q (w 0x133c2584019813e 0x23be477820295db 0x2bbe1e380230e81 0x2bc602b804f0789) (w 0xddc35987150e6d 0x171c2d24af38002 0x1e963d2876895eb 0x1d363a688fd0a51))) (q (q (w 0x14b247ec3d50bbd 0x61c0bc43d187a2 0x2be63ed869295ef 0x2bf63e58afb8f9a) (w 0x1f8634987e10ea1 0x6f257fc4e11591 0x133c5644b0183a6 0x1f2c3e687da9607)) (q (w 0x1f3657e867e8f97 0x1a12397c72f0639 0x74c2d547198e32 0x4e457047db8baa) (w 0x1dac3a84ae1819e 0x1a4c3e586848ea3 0x2c1601d81988f97 0x1a4c16a86bf0fc5)))) (q (q (q (w 0x1c1e3918706960f 0x2c2634982930fc6 0x2b22585c0cf055e 0x941e04b0d8272) (w 0xa7418d4b0f878a 0x1e8657187a09623 0xfc45874b138bbe 0x1dac3e98684962b)) (q (w 0x2c3c1a147698ed2 0x127c29c47d38782 0x2c6623e8538962f 0x2c6e1d483a70a71) (w 0x155a48ec91d0cd5 0x269c2344b1d8ade 0x1ca418e47678ece 0x177c532867e8e53))) (q (q (w 0x1c2e57d870a963f 0x8c1e34afb85a6 0x2c8e06784689643 0x1de4592c37d0fa5) (w 0xdfc52d4b27864a 0x1cb6396831c94b7 0x1992594c1cb0b79 0x5fc2be48ff91fe)) (q (w 0x14aa0bfc5570aba 0x1d1418e490d921a 0x1d6e3b5875a8e8b 0xe22595c10b098d) (w 0x2cb62d385a500b2 0x1a3a385c70b05a1 0x2cc63188b2f89f6 0x1692599c23302a9))))) (q (q (q (q (w 0x2b8c39f4b3586d2 0x1a4c56584ae8e7f 0x1502571c0fd1597 0x248a59bc53f0892) (w 0x26343474b3989d2 0x2cf619583b29677 0x2cfe16b81cf0379 0x271a5a0c57f0bdd)) (q (w 0x113432049c7860e 0x241634e89048c83 0x2bb2311c69f0c45 0x1a744884aed8a1a) (w 0x2afe3518abe9223 0x2c0a56bc4fd15ad 0xc7c4f14b038a1a 0x2d0e34d87d693c7))) (q (q (w 0x2b82480c69f1201 0x1a844a04ae1890e 0x1ac635880009283 0x2359c6b30001) (w 0x1b0c00b40018d5a 0x1ab636b814c802f 0x532361c6d90299 0x1b740a646d78db6)) (q (w 0x53636f814c8db3 0xc7213dc6fb04f5 0x1cac18e46db8e4e 0x1a4e3f18692863b) (w 0x1b3a364c7a30d91 0x1dac36946cf8ed6 0x1b4639186d08da7 0x5a36ac7230da9)))) (q (q (q (w 0x1c8c13d40178e46 0x1b763e2876e84f7 0x236fc7c50dc9 0x1f1c36140018f8e) (w 0x1b6e3e386da8d87 0x1ca236bc7b70dad 0x1e6436c46e58f6e 0xc763cc831c8db3)) (q (w 0x1cb2358c7610d61 0x1c5435946fb8ec2 0x1c561d3892e8d67 0x239a391c69b0619) (w 0x1a6458147278d3a 0x122424086fa8e53 0x1cb619383c08e57 0x17da3b0c36f1679))) (q (q (w 0x174c0ec814f0b22 0xb423b7ca7f0ed7 0x1d5c57c479981fa 0x1ede1b78acc8f47) (w 0x260a3e2c3a90be9 0x294a3e3c5750aee 0x1c5a3f1c0070172 0x1e842f148e7920e)) (q (w 0x24be38e85e28f43 0x1f4a37cc6b10df1 0x26bc1dc4acd86f6 0x2cf62e58a7e9607) (w 0xe324e6c9cd0965 0xf1c1e08b4580a6 0x17dc0ec85d2968f 0x7742e84b498bde)))))) (q (q (q (q (q (w 0xc4a5a6cb2f1697 0xc8c2544b4f91ce 0x1cfe39f83b496a3 0xfe45a9c13f0a7d) (w 0x23dc3354b558a02 0x16bc3d04b578626 0x2d465a885388f43 0x1a0a5acc39f0979)) (q (w 0xb0c0aa4b5b95fa 0x239c1874b5d8582 0x1a142d685f496bf 0x2c425b0c9b3040a) (w 0xd0c1e34b11840a 0xe345b1c0530006 0x12ba5b3c7d316cb 0x2da634187990c02))) (q (q (w 0x17525b5c5ad0b49 0x1f6c2d24b6d83a6 0x2dbe01180088fb7 0x18125b8c6fb0f05) (w 0x17045964b738d5e 0x166c3c3874e96eb 0xdbc195854508ce 0x283456e4b778826)) (q (w 0x283630e8545120a 0x2bc45bccb0f0011 0x4740a24b7b8976 0x2dfe1e5853e96fb) (w 0x260a579c39515e5 0x17922ddc5bb0b72 0xa7432f831b040a 0x19943cd87b90cd6)))) (q (q (q (w 0x16bc2ef4b818f72 0x2e165a5868e9707 0x3cc2604b878c6a 0x2e2e31a868e9713) (w 0x102c5c6c3690979 0x1f6e1c087da971f 0x2da626b80fd16d1 0x1c76189871d0bc9)) (q (w 0x2e4634782870c79 0x106a5c9c3a10b49 0x141c192441b8e8a 0x1ad43cb45058a0a) (w 0x1d162248ab88a0f 0x1e5e11d823502a9 0x19fa55cc7451721 0x194453f4b958b5e))) (q (q (w 0xd5c1a985ee972f 0x17d41ae85f09733 0x2e7611e85f69737 0x199433582790c55) (w 0xe5c1c983b284f3 0x11400686b28c57 0x1d1c5cfc3b70766 0x119c23580a7083a)) (q (w 0x1d1e1d1838a883b 0xc6a12cc28d04b1 0x2e8609e828d847a 0xedc1d9804506f1) (w 0x17941ce8b2886f3 0x166a594c56f0bbe 0x1e125d1c39d0726 0x25842944ba58d6a))))) (q (q (q (q (w 0x18745ca4ba7861e 0x42c1c384c2972b 0x1d9e3b385289753 0x25525d5c52f05bd) (w 0xc4a5d6c35b06c2 0x2e42174baf8e2e 0x2abc29f4bb18986 0x2ed61b08b489767)) (q (w 0x2ede10d82b50e45 0x1f8a5dcc32b08cd 0x86c18647e38176 0x18a431385bb056a) (w 0x14f25ddc6850d06 0x2d225decbb30932 0x259a5dfc31f0b02 0x172c5c84bc1975a))) (q (q (w 0x2f161c584c29787 0x2b4c21780070172 0x13dc2798324978f 0x16ac1d48b6c89ef) (w 0x1b9c0d54b6d8b4a 0x1cd44de41ab8dae 0x1da4295437986f2 0x8f42fa46d789c2)) (q (w 0x2f2e2e5868e9793 0x130c20583690d6d 0x102c25e46b78982 0x2f3e2e185a4979b) (w 0x126e250849b0649 0x128622483a51079 0x12f241ec5c30bdd 0x4042604bb19762)))) (q (q (q (w 0x2bd61bf8af497a3 0x1ab635686df0351 0x2f4e3ee8a170c09 0x156a5b5c36916d5) (w 0xa1c31f4bd58ada 0x2f5e0e6823e8c7f 0x17da5eccaaf12a9 0x104c5dc4bdb8796)) (q (w 0x20f6557883c9773 0x1f723f0c7e11771 0xf2c2fa4bdd942e 0xea41d184bc97bf) (w 0x129e19184a697c3 0x2e0a5f1c3a50649 0x172c55d4b8387aa 0x2aee21089b1064a))) (q (q (w 0x2ec2396c3690e59 0x2f963ed8b6d0646 0x2f9e49184411761 0x2fa61e083550fa5) (w 0x2ec25f5c4411245 0x1cc0044bed86f6 0x1cd41bb4bef80ee 0x9d43164377937a)) (q (w 0xc9213ac6050c16 0x111449147358c6a 0x121c5914bf1889a 0x2e1e5c383249647) (w 0xc925f9c32317d9 0x2f925c5c9b11716 0x13dc2614be58702 0x1894125860697eb))))))))) (q (q (q (q (q (q (q (q (w 0xc942e38b9097ef 0x2fee02883c497f3 0x2faa5fec3850b56 0xcd41e04beb8892) (w 0x2f3e1be8bce97ff 0x248c26180b916f5 0x1b6c3994b7b8702 0x300e17a81549803)) (q (w 0x86c35a4c0585f2 0x56c2ac4c07842e 0xa2c3334c098aee 0x303630082929817) (w 0x2982607c3690789 0xe141e24a618742 0x10a408484c69823 0x30561d185ee9827))) (q (q (w 0x2d2228ec3e70a39 0x305e19283ed0b0a 0x2c9260cc3ed14dd 0x1d141924b25863e) (w 0xf1a60dc5c1175a 0x2d1619c8989168a 0x1daa60ec333168d 0x9f4134476b8746)) (q (w 0x305660a8b4884d3 0x2b6a3b5c76b14fd 0x99c16f4c1f8b06 0x308e37d87b49843) (w 0x155a612c4850a59 0x69c2d0434f869e 0x2f462148bd0834f 0x2f0a47fc8ff0a59)))) (q (q (q (w 0x61c0ba4bc38646 0x309e1d3832482eb 0x30a634783a71695 0xc4a615c3a30781) (w 0x1c5c296866b0bba 0x1f74483895f11ea 0xcdc1e34c2d926e 0x30c62098468985f)) (q (w 0x2682619c41308cd 0x241c5234c358c3a 0x84218847a948f 0x282261bc741000a) (w 0xb4a61cc369064e 0xc7c2544c3b92ee 0x2fb62758bec987b 0x2a9424f84eb1761))) (q (q (w 0x2fe64c68bf8987f 0x2d1a620c355168d 0x2eb618f8355175a 0x150429f84a51319) (w 0x3116337868e9887 0x1a3a623ca9d0b49 0x25ac3c74c498bce 0x2dce5b9874a8f1f)) (q (w 0x17ba625c7070529 0x1a3a626c3250752 0x19de2e585ef0cee 0x1ec4627c2531579) (w 0x314e1f28aa498a3 0x26fa3dac6b10f69 0x1da42944c5589da 0x18a431385ba8ed3))))) (q (q (q (q (w 0x316607e84ae98af 0x1b5418780ed0231 0x9da076c76d0e42 0x6040e4839b087a) (w 0x218208dc11b0232 0x6dc16f41c9856e 0xe6e24a872884ef 0x16ea21ec5af143d)) (q (w 0x2e9a36ac5790af6 0xc9250fc495056e 0x5325d3c50109fa 0xb7a106c207041a) (w 0x23cc3ea4c5b84fa 0x8c0fa817491e7 0x7d611781fa82eb 0x8022b1c56303f5))) (q (q (w 0x8c40ff4c5d80ea 0x270c2f581fe98bf 0x1ec1e44c61836e 0x3196220842c98c7) (w 0x319e477817b0405 0x2f9a634c02b0405 0x11245284c6b8702 0x130c05c84bc94a3)) (q (w 0x128c41e8aa498db 0x30d615b8c3498df 0x13025efc5ad17bd 0x195a638c4490882) (w 0x12a2639c5490c32 0x25d42564c75956e 0x2c0c5dc49758a52 0x27345dc4b038656)))) (q (q (q (w 0x112c25449cd8826 0x169c1d1838898ef 0x308c13c4c798b56 0x308e1f9853e84f3) (w 0xf141e383a1154d 0x31ee03c8200954f 0xbdc63ec2f302a9 0x84c2b78b5698ff)) (q (w 0x32062b4817a96af 0x27c0cb83650031 0x320e0c6817a8033 0x552642c16b03f5) (w 0x32261718c8785c2 0x2b22645c1d50be9 0x76c02f4c8d8d32 0xcd4192405f824a))) (q (q (w 0x183c222863c991f 0x324611785f48c7b 0x1302098c1311009 0x1abc35b4c939362) (w 0x2ed43b546b78d56 0x325e1298606992b 0xf0251fca3f0bbd 0x266c3024c9987da)) (q (w 0x168449485e49337 0x53c11289fc9937 0xa0e14180c2993b 0x17842ac81e30b39) (w 0x1a4450189190f0e 0x328637a81ea993f 0xc12651c39f080d 0xa9c4d14ca584fa)))))) (q (q (q (q (q (w 0x329e4d283129347 0x131c261844317c5 0x199a654c35317c7 0x6d45d54cab91ea) (w 0x268e34889a2995b 0xb4a657c2a7194d 0x68c45d4cb194e2 0x32d615388569967)) (q (w 0x84445e83f50fed 0x32cc4364cb78426 0x2a4654882d09967 0x32e616f82e104d9) (w 0x1692538ca71059d 0x167a580c5ab1602 0x23a414b47898f12 0x1572474c15d125a))) (q (q (w 0x32a41e24cbb864e 0xe042d54ca98792 0x32fe48288c0997b 0x5660af815914ad) (w 0x1fb20afc5450c09 0x94c3044cc1842a 0x33162d685a89987 0x7a2600cc010661)) (q (w 0x94c1484cc78dea 0x332e52586669993 0x333e30e8ccd8a36 0x209231fc68b0c7d) (w 0x7742ea468b861e 0x29c653881ee99a3 0x3312669c6af0c15 0x110c2614cc58336)))) (q (q (q (w 0x1a0266acb2b085e 0x110c2174a4b9496 0x240e19b890299af 0x336619284211925) (w 0xfb45a48357078d 0x2b961e58ae499b7 0x1de266ec249059d 0x310a66fc54109fa)) (q (w 0xcd44c64ce198a6 0x1284620898c99c7 0x339e629853e99cb 0x27c2674c01b0a7a) (w 0xd5c1a149f18d22 0x33b62d7868099d7 0xd0a677c27d04dd 0x23dc51a4cf186aa))) (q (q (w 0x1a4415b848b0626 0x16c02e8a5699e7 0x1762a2860680b7 0x16aa67ac5850bdd) (w 0x1f9a67bc5a70746 0x33ee4138cf980d2 0x33f600d849f1339 0x179267fc32b076d)) (q (w 0x1bc40f74d0187b2 0x26ae0ae89aa8de3 0x340e46d8aff102d 0x169a682c4e10a51) (w 0x1a5c2ef4d078b8a 0x20e456a88249a13 0x23f635188fc9a17 0x334667b8cd10b4d))))) (q (q (q (q (w 0x1ba24a9c9530d25 0x2dba374c1a90d62 0x2dbe0ff81fb009e 0x10c625b84430861) (w 0x32aa686c1ad02a9 0x21f2655c7cf0ade 0xcac43e4d0f890a 0x6240fd4d119106)) (q (w 0x110c2164d13831e 0x34560ee868e885b 0x345e10181b114d9 0x169a68cc5cd1939) (w 0x226268dc1b10b92 0x207268ec3d707c6 0x27f268fc4cf09a2 0x125440d4d218b8a))) (q (q (w 0x349655785f69a47 0x240609b83e31201 0x151a693c5c10be1 0xeca3b8c6b50ee2) (w 0x7dc16f4d2986de 0x203c27088b69a57 0x18743ff480f9a3e 0x9b416f47ff9006)) (q (w 0x1d363a68c30916f 0x321a68fc54510b1 0x31e2643c221044e 0x6dc2d54d2d836e) (w 0x34c63258c729a5f 0x34ce325854d0ad5 0xb8469acd1302a9 0xc842844d3785c6)))) (q (q (q (w 0x203c5024d39863e 0x281669c8ab6901f 0x20a269dc2c30635 0x16bc4184d3d8916) (w 0x7ec0db8a229a7f 0x193425b842c9a83 0x5a462e442d8c32 0x1d40388008896f)) (q (w 0x5a403a81f898bb 0xffc19241f98452 0x9c1004d4387f2 0x8940aa4d458042) (w 0x1a5c3404d478456 0x352e24388289a93 0x70a6a6c3d50a55 0x344c6a7c20100a2))) (q (q (w 0x35460c78189029e 0x84c6a9c56f0bc1 0x119c4d783b29aab 0x9cc05282589aaf) (w 0xc845578bbe814b 0x2efe1438a9284b3 0x2e6a2bfc57f0be1 0x20c26acc5cd03aa)) (q (w 0x1a9c49081a3140e 0xbbc411882d1946 0x33ec17f8805025e 0xbe441287e70422) (w 0x157c2f84a079ab2 0x68c4188d071a42 0x1a3c31a89d31242 0x844503898d155e))))))) (q (q (q (q (q (q (w 0x7540e7814f19f6 0x1f9c09782ef1046 0xbe441282ff100a 0x7ea2afc5cd1ab2) (w 0x17c40e78d070ac2 0x2abc31a8c9d03aa 0x207c6ac898d0d1e 0x1cfa490c5cd0abe)) (q (w 0x7fa39fc51506de 0x2b4c415873f00c6 0x18d44e989211062 0x2abc1fb868f088a) (w 0xbe40e783cb131a 0x7542af881f104e 0x2dba490c5cd1ab2 0x134441584c318da))) (q (q (w 0xe9449b895f0a56 0x20b42038ca30d4e 0x157c40f89210036 0x4bc0ea81cf0796) (w 0x209417f88050fce 0x23fa203cd5905f2 0x186c3288829090a 0x2e2c347883713fa)) (q (w 0x14741f383cb09e2 0x15b41f8882d0036 0x3b4564455f8be2 0x3b626880fd0a56) (w 0x20b4353855f1056 0x4bc20383f10036 0x7541e5814f0fce 0x208c41282ff100a)))) (q (q (q (w 0x17346ac82f905de 0x1a9c09980ec825f 0x101e02b810c81db 0x17c42b6849511fd) (w 0x13c4347861b106e 0x1a9c076882b1716 0x6c41683250266 0x2094097840307f6)) (q (w 0x75417c8823100a 0xf2c6ac82ef05fe 0x1a9c58640ed8b9a 0x19e2097c5190036) (w 0x17bc2fb8687031e 0x274425282ff8b0e 0x157e2eb867b131a 0x17dc11c812f1049))) (q (q (w 0x13242c3847d0942 0x26b247fc55f105a 0x14ac28e876d19f6 0x4ec0ae86a70c6a) (w 0x1f9c40f88250cf2 0x1e5c6a38239031e 0xf2c4108587040a 0x2094243812e9243)) (q (w 0x17c434386790586 0x20bc47f82ff1242 0x192432386451052 0x13242af801b105a) (w 0x115c0bf412f8b0e 0x1bec3d9878304ea 0xe4c21d8483063a 0x166c09c852b121e))))) (q (q (q (q (w 0x24643c386af0ec6 0x1a9c3ef8af9120e 0x19642eb867b104a 0x17dc2f885ad0796) (w 0x20c4321883513ea 0x191441785871a4e 0xbfe32388290a1e 0x100c29e82f10289)) (q (w 0x17dc17382ff105a 0x2abc29c42ff8b0e 0xd9c48c8cba863b 0x27d42e583250fbe) (w 0x2b823c1c9550bde 0xf2c28e88270656 0x6c41686a70f06 0x19e40ae8635063a))) (q (q (w 0x63c0c8881f104a 0x161c17f8d470472 0x19244108643025e 0x191441786471052) (w 0xa9c3538b5e8323 0x209400d882d0266 0xbc41738aa5100a 0x644337868f0b96)) (q (w 0x4be09786491042 0x181a0c8cb771055 0x55217fc9f517ba 0x20d2097c2eb025e) (w 0x351c0de42ff85fe 0x169c2d28d2700b2 0x20bc12982ff0b82 0x192454e86451042)))) (q (q (q (w 0x20d430d858702a2 0xbfe09788230c5e 0x1a9c412868915b5 0x146400d858705fe) (w 0x1a9c0678b0885ff 0x20a441a882504a6 0x191c321829d0586 0x208441182ff0cf2)) (q (w 0x6c09785870c92 0x1af40f642ff8a32 0x33ec195815d0422 0x20a44ce881f0fce) (w 0x20bc6a883cb0806 0x191454985f70c8e 0x63c412831d0c6a 0x161c32488210586))) (q (q (w 0x18be2af89bf104e 0x18bc33c86350639 0x161c17f882d0abe 0xa0433c42ff825e) (w 0x2af43ae455f8c6e 0x201420980fd18b2 0x13244d885051056 0x102c669462f906a)) (q (w 0xc94353845115f2 0xa1417a85cb104a 0x18bc549868f13ea 0x14e2317c8350a1e) (w 0x18bc416898d1892 0x2084414883504a6 0x161432486470c86 0x18dc322882f0abe)))))) (q (q (q (q (q (w 0x4bc41182ff02aa 0x17ba2afc67105ff 0x157c17f84a10d1a 0x5743538cae8c5f) (w 0x1f9c40f88250276 0x1e5c6a38239019e 0x20bc2fb8821040a 0x20a441686450c92)) (q (w 0x1a3c2e5849b154a 0x264c29647838cde 0x33f4416813b0d4e 0x11f43a2851d155e) (w 0x17ac3f388250796 0x1e0c10287970472 0x2486324882091ff 0x1db4390830f054e))) (q (q (w 0x264e35381390a5a 0xfd44138ad30321 0x20bc69d8835028e 0x20944ae86450c86) (w 0x6c41684411326 0x126c55283251052 0x349c2d685cb1062 0x11f433d88ff0be2)) (q (w 0x5543c1835b0796 0x646317855f05fe 0x2c222afc6370d1d 0x20d40678253054e) (w 0x192432186a71042 0x20b400d82f5104a 0x172c24d8aa51052 0xbfc31781910abe)))) (q (q (q (w 0x51a097c12f1046 0x1bd43a9419187ea 0x157e1b7882a85ff 0x12c2317c1450a81) (w 0x1004192478386de 0x6461f8819091ff 0x41c26049938bea 0x266e4cd8556935b)) (q (w 0x281e34b85af1625 0x20aa55ec1a30b39 0x4b44024adb899e 0x25b64b681ec95c3) (w 0x260a076c0ed0be9 0xf12019c0350066 0x31b400440358702 0x1ec03e84e9161b))) (q (q (w 0xe0456083c90ef2 0x2f7603c83c49627 0x276c461869f11c1 0x1bf44be888093b7) (w 0x1a9c1538b4e8dfb 0x246c3ef497d8272 0x122c41f491b8a8a 0x20ec32486551092)) (q (w 0x20fe32a88289077 0x27f2624c48b106d 0x121c4604c9d83ba 0x125444f4ca38916) (w 0x334e15e831a995f 0xc8c2044cfd844e 0xe7c5e34d218642 0x328c65788a89ab3))))) (q (q (q (q (w 0x356e02881fa995f 0x192432a8d0f1115 0x20dc24288289a1f 0x25426aec6490caa) (w 0x356c10049518372 0x2cce11c8b329ab7 0x357e1f8840319f5 0x8026b0c64b1069)) (q (w 0x336a6b1c193031a 0xe344714cdb863e 0x161c5114d65863e 0x1324260880e9acf) (w 0x1f9c09d882c901f 0x255e27789568277 0x35a629f84990ef1 0x1c526b5ca850a81))) (q (q (w 0x113431f471583b2 0x10c605c84308c7f 0x32026b6c13b1049 0x1a6c1884c818056) (w 0x293e34b8a4e9adf 0x146a6b8c3ed19e9 0x1a5c51b451b8d2a 0x30c62898c309ae7)) (q (w 0x2ee23b0c5150ec1 0xd6c5d64bb98a2a 0x35363518d4c975b 0x278a6aac69d1aa9) (w 0x191c5cb49e38646 0x2e0e3518b82972f 0x2a9a3f0c5150fc1 0x53c6b34aa78892)))) (q (q (q (w 0x247e34e891e9acf 0x2c7a563c695158d 0xc7c5664b1f8d2e 0x28be34d8a2e959b) (w 0x287a4e6c5151399 0x145c6ab4a1f8d3e 0x30fe2518c3e9aaf 0x2ba25c0c69d1701)) (q (w 0x1406e4ae98d42 0x143c59140db81b6 0x144e2898c3281bb 0x2e52591c5111a99) (w 0x12845534b958d3a 0x32b60038cac9867 0x1b5a3dbc5150f6d 0x4e450f46d78d32))) (q (q (w 0x2c0e28b8b02943f 0x2dda6a6c69b12a5 0x1a945ab4b778a2e 0x2ca634e8b2896af) (w 0xe326bac1d30ba1 0x4326bbc0570972 0x13026bcc003000a 0x15142ac4d7b8992)) (q (w 0x16cc2d889829afb 0xac2b28c829aff 0x22741eb88028acb 0x1f941eb880a9b03) (w 0x356c0e981c29b07 0x34e418e4d8583f6 0xc7c2e94d879582 0x2c0e1b78b029b13)))))))) (q (q (q (q (q (q (q (w 0x362e44e832b1199 0x5c60b8816713f9 0x8414d864f19dd 0x36242c84cef800a) (w 0x1d944d98d729b13 0x36366b283428ecb 0x2dba6c7c0590d51 0xaf40aa4d9180aa)) (q (w 0x20b40a187e69b27 0x365e1ea83d91b2b 0x3666466856f11c1 0x6f26cdc61f0e5d) (w 0x36762d385a500b2 0x2c720b1c6e302c5 0xf644494d9f8ee6 0x1ec0044da18fee))) (q (q (w 0x299a6d2c07d1b47 0x33dc2ea4a6780fa 0x15bc46e45d58b4e 0x15bc4694da79192) (w 0xe143544da9918a 0xe0c6544dab8006 0x22b4618889e9b5b 0x18744554daf917e)) (q (w 0xdbc2d04db1914e 0x36d619083409b67 0x43a076c5cd01d9 0x6c40fd4db78162) (w 0x36ee1cf876a9b73 0x2621d5c3ab00c1 0x13c0404dbd80f2 0x179c1f68b049b7f)))) (q (q (q (w 0x1692582c5a30782 0x2c146e0c5f5077a 0x5e414d4b0586b2 0x9ea6e1c0050162) (w 0x1404542427b817e 0x371e12e81549b8b 0x372646d861d11ad 0x372e40d84d71169)) (q (w 0xf226e6c56d0cf1 0x2182544c07d1512 0x20d26e7c85f0c3a 0x151458e4dd18e62) (w 0x375629b8be89ba7 0xf1a6ebc56f0ccd 0x41c2614dd98056 0x193c3248dd09bb7))) (q (q (w 0x377e1c38b2a9bbb 0x29966b98a65149d 0x293a6f0c0750405 0x13c00447a58f4a) (w 0x30c26f1c0210162 0x8414d4de58916 0x37a610a87e69bcf 0x288a0b1c6c302c5)) (q (w 0x102c6bd4d899b12 0x1a5457e851a9af7 0x27d42b785589bd7 0x37be1f885f69bdb) (w 0x32126f8c2391531 0xb945704df3844e 0x37de0848b6e9beb 0x10726fcc32b104d))))) (q (q (q (q (w 0x191c6a5441d8656 0x2b22646cc8d1bf7 0x20d43268829090a 0x37d464688371bd6) (w 0x20b427086990036 0xb9440282e71072 0x37f662b8682991b 0x37fe31f85330cf1)) (q (w 0x202700c2530525 0xa0469a4e038126 0x329e3488ca69a6b 0x381644a815d10a1) (w 0x1e260d187891279 0x21bc4358b0310d1 0x4ba434c87110ea 0x17340aa487585f2))) (q (q (w 0x2af436682909607 0x1b36129854502ba 0x15f41ca843916e1 0x182c303834b0306) (w 0x7a42ac855d0b42 0x26542a281a30d9a 0x1abc38187871232 0x57412982910dfe)) (q (w 0x30c43a485268d9b 0x216a293c0cf090e 0x24325b8c84d0346 0x4a44084e078d3e) (w 0x1a7c4874e098fee 0x8c0e181fe9c17 0x3f44024e0d8006 0x384628a88269c1f)))) (q (q (q (w 0x232a663ccc70d25 0x17da709c86102ba 0x1a5c3ef4e1587ea 0x84c5468d549c2f) (w 0x35561098310951b 0x2782128c251052d 0x36ba31bc6fd0c6e 0x104c66146fd8ea2)) (q (w 0x28cc3f488869987 0x216c0ae88c49467 0x1c6270cc1ed127a 0x236238cc7230d36) (w 0x2af270dc6a50d42 0xaa45a74e1d8b5e 0x1a5c1ec87a0969f 0x2f262e08bc89c3f))) (q (q (w 0x15aa61dcc3b0961 0x5a41004e2182e6 0x389626c86fa9c47 0x389e26e84d90e5d) (w 0xf42714c3870b55 0x137471243d18926 0x187431487709c4b 0x178432f86808ee3)) (q (w 0x38b617581549c57 0x10a41624e2f85de 0x38ce03b8a109c63 0x26722dec39d0b79) (w 0x1e1c2ce4e3580f2 0x38e6267852a9c6f 0x53271dc38118d9 0xe0458749499292)))))) (q (q (q (q (q (w 0x1cc1c183c49c7b 0x39061c08b149c7f 0x17d2721c2451511 0x28e43404e458806) (w 0x16a2723c59d1473 0x2792724c5c306fa 0x1502725c99d0702 0x16642584e4d87e6)) (q (w 0xf9456645998d0a 0x2fb61918bec9c9f 0x38e634b83e31c71 0x227c1f184e11219) (w 0x26c2728c6970036 0x8c6414e539736 0x395e3bc85389cab 0x18b272cc4d118b1))) (q (q (w 0x55c148462d8872 0x6c27689e49cb7 0x397e2c28d249cbb 0x39865d984a30a79) (w 0x3542385c2530e15 0x2432731c1951a4e 0xd2c2be4e6589a2 0xc92733c5590aba)) (q (w 0x39a62fa8a010752 0x385200cc0190bf1 0xabc14a4e6b847a 0x39be26786829cdb) (w 0x2912738c1a312a5 0x2a944b34a458592 0x39d655285409ce7 0x39de27e85010ef2)))) (q (q (q (w 0x14fc2a085011549 0x39ee31a851c9cf3 0x18b6303862d0c15 0x2d4a73ec5c10be9) (w 0x50c6114b538806 0x39a62248e689cff 0x10b630c80b90859 0x32a2740c98d0a79)) (q (w 0x3a0e2d58a7b00aa 0x16a2742c58702a9 0x23fa743c1cd03b2 0x68c16743fb87f6) (w 0x398e1158e6291ff 0x182a0b8c17103f5 0x8145ed4e898a8a 0x239e473893497b7))) (q (q (w 0x1f5a283c5070b7d 0x1aac2d04e8b8426 0x399a746c54515f2 0xc92747c6b50f0a) (w 0xdbc1b64e918b12 0x3a4e5d68b6486db 0x1e2c39088f515d1 0x14f274ac59b0f22)) (q (w 0xffc4c64e97954a 0x13f45578e789d33 0x68c658893c89fb 0x206430e881c9963) (w 0x3a762098a689d37 0x226a12dc6f904b5 0x14a4295848507ae 0x3a7e03e82008df3))))) (q (q (q (q (w 0x79c750c201103d 0x3a8e102806302ae 0x23ba054c0a904b5 0xcac375425b80f6) (w 0x37860db8de09d4b 0x15fe0ee81d50afd 0x2002753c07d0405 0x1be637c8529090a)) (q (w 0x3aa640d8d831849 0x13844708d811849 0x1ff237cc6f91d52 0x1fc668e87f107aa) (w 0x14a41f1848511b1 0x1a5c45e4c258a56 0x2d6e2678b5a9a3b 0xfd42c3823b0bed))) (q (q (w 0x3aae11181fe9d53 0xa9c0e44ead835a 0x3abe0d98d068393 0x3ac611481670401) (w 0x3ace0ae832b1235 0x1d1e02c85a30e8d 0x1fd275ac2131049 0x20e275bc803099e)) (q (w 0x136c3974adb95b6 0x1a9c43e44db89be 0x25b467f44df913e 0xaa45af496d82ba) (w 0x12c275cc8371042 0x2be448687570722 0x140874ebb899a 0x29d4469410f8006)))) (q (q (q (w 0x3a2e3528e8a94eb 0x19aa75ec15d105d 0x3afe35382a9090a 0x3b0617682e902a9) (w 0x3b0e42882a91135 0x3b162f881dd1445 0x1312763c0630785 0x103439244c58816)) (q (w 0x182c50c82d49d93 0x3b362d78b1e9d97 0x17c2767c5cb1681 0x7340aa4ed183ba) (w 0x35f276ac1931da7 0x8e40aa4ed782ba 0x225c5dc88c49db3 0x233c43a88d29db7))) (q (q (w 0x375c4694edd91aa 0x20ca76fc8c5119e 0x1bd40f68de99bd2 0x1a8c34c88da9dc3) (w 0x219c49e88969dc7 0x21cc0d188ce9dcb 0x4c609887e69dcf 0x21ca538c1a314e1)) (q (w 0xe1c0044cc19982 0x3bae2e08c1e9dd3 0x243a776c4951135 0x12544004eef87aa) (w 0x14a42958eed07ae 0x3bc624a88e09ddb 0x205a779c4e11035 0x22aa77ac8db09c2))))))) (q (q (q (q (q (q (w 0x3bcc4704ef7890e 0xe6e1cd88369de7 0x3be611b813d1a75 0x1f9a77dc13d0635) (w 0xaf44b24efd826e 0x22a46d8868292cb 0xe045804eff9156 0x15b44fc85ee9e03)) (q (w 0x10fc13c4f038cca 0x247c1ef839711ea 0x382c56487dd0ade 0x3c162e08d9c84f3) (w 0x3c1e32982f90a96 0x2db2784ca7b1b55 0x3c2e26184c70c2e 0x3bee11b8efb14e5))) (q (q (w 0x22944508db1123d 0x235a786c8a9195e 0x204a787c8db158e 0x2352788ce9b120a) (w 0x2362789c8790346 0x1ffc4824f0f9e1e 0x1ffe40089150ffa 0x206427087650a51)) (q (w 0x16aa3b2c8df11a2 0x3bbc44748198376 0xaf463f488f914a 0x31fa5d0cba11e2b) (w 0x194c4174efb9df6 0x8e42c18a229e2f 0x1cc47814f19829e 0x1ee43e4864f106a)))) (q (q (q (w 0x20e470589070796 0x3c0e3248837092a 0x2b8409b8ba10fcd 0x16ec3404ba19e06) (w 0xacc1ef84d90f92 0x382c56489070572 0x125441c8731158e 0x82c0a64f03906e)) (q (w 0x1e6c15c8d531c4a 0x2474314867d07be 0x247c7058ac9120e 0x20d4325882f0ade) (w 0x20dc24a88391e06 0x3c5477d4f039066 0x3c0c57081370fce 0xb425d0c6491742))) (q (q (w 0xbec5704efb9c1e 0x301411c85f49e07 0x20c44fa8abd0b5a 0x20bc41181e11e0e) (w 0x82c2478d529e2b 0x188415c86fb029a 0xf7c48e861b0c3e 0x3c54419856f123e)) (q (w 0x2b241e584c9072e 0x1e6c24a8ba11c16 0x20d457c86ab120e 0x20dc329882f0c9e) (w 0x82e5d08f030c92 0xaf415cc2f902a9 0x146464646fb8576 0xac0bc420b8416))))) (q (q (q (q (w 0x1ff42d78d529743 0x172781c8030ff6 0x3c5646b88cf1b92 0x2324462861d19d9) (w 0x293a676c8c7119a 0x36ac5804f1b87c6 0x3c7632983810caa 0x243c3ff83e31de9)) (q (w 0x1ffe48387b91592 0x22944068e511155 0x14643ff84850fe6 0x13846c147ff8cb2) (w 0x121c4524d819b02 0x3946243880c9b07 0x3b4277ac61d123d 0xe846bb4ed18466))) (q (q (w 0x77e0ef83aa9aef 0x33fa1d5c1e11465 0x14546944a338a2e 0x34a62868e5899ff) (w 0x24d2677c02319dd 0x14441e849358d4a 0x144634c871287a3 0x38e2389c69d1aa5)) (q (w 0x2dc6e14d538a1a 0x38e61908e5e9b87 0x149a546c6a51519 0x1a645ad45278a1e) (w 0x30962878c2496b7 0x3aca3a6c50d0e99 0x143c37c4e598a2e 0x1be63528bba8a1f)))) (q (q (q (w 0x39ba1e8c69f07a1 0x14543c14bbb8d32 0x1e0e3188b4c8a2b 0x1e825a6c6a1169d) (w 0x14345ad47a18d2e 0x107628b841c8a1b 0x145e46c8f15118d 0x10bc22183231789)) (q (w 0x74c0aa4b4f9452 0x2f160ab829a96b7 0x22ea669c23719a5 0x1b543404e5f8b5e) (w 0x23d44d984e30cca 0x1f7457c8deb0566 0x17e236ac61d158e 0x155c10283cb0ada))) (q (q (w 0x1a4195893d1466 0x36be0638dae9cdf 0x16dc206824d0f8d 0x2af45e986070b6a) (w 0x1f7c3c3861d0a8a 0x20b2206c7dd142e 0x15bc78b47c78416 0x1cc43dc86651066)) (q (w 0x34f441a8837120e 0x2ccc5114eb3906e 0x103441182e305c2 0x103641c856d1062) (w 0x20ac41383f11581 0x11ac61883270656 0x22c5ed808c9e2b 0x20ac26b87cc8117)))))) (q (q (q (q (q (w 0x33ec2f780350b5a 0x16c04580631abe 0x3c5406580cd01ca 0xacc329882f081a) (w 0x1b1c41c88050fce 0x6142b687dd134e 0x242c48387b90cca 0x122c41a8eb30e62)) (q (w 0x50c41b80e59052 0x193c09387c70282 0x1b1e6fc882e881b 0x68c58386030b41) (w 0x3cc1b482e71046 0x102c27684c1097a 0x20b461884691056 0x1e1c49b87510416))) (q (q (w 0x1f1e41a88310fbe 0x37a44c98e6f104d 0x366a5edc7e7040a 0x104c2898bd30652) (w 0x194359873706ea 0xe545ed81eb00d2 0x27d47468abd0b5a 0x25ac414848b0fce)) (q (w 0x1a4c37a89370ea2 0x20d43ef87871232 0x208c78b88310346 0x32c0a1814105ce) (w 0x20dc24587c7019a 0x20a4105882d081a 0x13b44918826819b 0x11a4415832b0816)))) (q (q (q (w 0x3672194cc3108d6 0x2a7c41787130b5a 0x20cc483879b0ca6 0xbe41738f071bd2) (w 0x50c20681e1019a 0x193c41b820b105a 0x258c51940cd8c92 0x3b9c10a87fa881b)) (q (w 0x2cdc25447c78346 0x2acc2048bdb8a82 0x21dc2098ae29b37 0x206c47088b51b96) (w 0x17e41b08bda95c7 0x2b1c6cc4df98a82 0x24945d84d99923a 0x2a7c6ce4e6f8a7e))) (q (q (w 0x4a40724f07829e 0x25943f38c7f100a 0x8f4072ceb3019a 0x82c41688371d66) (w 0x100c07288369e2b 0xc6c6c981dd1bf2 0x82c4168f151556 0x3963248eb3019a)) (q (w 0x95c126806502b1 0x39c449e85b3198e 0x16b478388bb0346 0x22e43cd89950e26) (w 0x194c48387df0fee 0x22f4436815519a6 0x82c0f088c1117e 0x2ae2032c31b040a))))) (q (q (q (q (w 0x22ba0acc5d119ca 0x82e2358c310656 0x16b43468b7f0bc5 0x5660ac8986849b) (w 0x21a449e8edb1161 0x7ac7728a750916 0x3c1c0ac81e119f6 0x26544148833049a)) (q (w 0x1f743ef879b134e 0x2acc0f08653120e 0x366c5f5871482b3 0x14f455b8e6f1572) (w 0x20d2126c4ed0a7e 0x194102824d02b2 0xbd418d8cd305f2 0x19607280cd05ce))) (q (q (w 0x5662768ab90a79 0x19607280651809 0x26344c387791881 0x192126c4fb09da) (w 0xae2032c0e50df6 0x1bee17a825792ca 0x39417a825700c9 0x2f6a032c649019a)) (q (w 0x28ca066c5411882 0x2acc06640e587b2 0x95e276853e819b 0x2412032c64f00c9) (w 0x20ec38ac71311f2 0x210c420861d0b5e 0x26ec42388451092 0x21a60a88205044e)))) (q (q (q (w 0x356c0fd8c8d0385 0x21a40a7881f02ce 0x23e614480650ca6 0x18742d78a4b1209) (w 0x210c42588411076 0x20ee42388451092 0x22842d785451c8d 0x22ac45388a51146)) (q (w 0x379441a48419b62 0x210e3ee89a71056 0x23442d787011ae5 0x20c2380c8df11ae) (w 0xda4380882f1d1a 0x210c16284c70992 0x13046e548419082 0x282c3e48d730992))) (q (q (w 0x232c2d785450b3a 0x237447088d911a6 0x351406c80b51082 0xb5c16d829b018e) (w 0x20ec0b381fb0336 0x21a447c81410606 0x54403282890ca6 0x207a41dc2bd029e)) (q (w 0x210e0328841844e 0x20b441c84cf0e99 0x254a3a6c8351056 0x31c411829b048e) (w 0x2f946578f0d0e9a 0xc0c677813d0102 0x7ec6ad819b036e 0x49c40f81670402)))))))))) (q (q (q (q (w 0x152c15e814f02a2 0x21160b389c08e9b 0x1d340a08303103e 0x20ec0a7815100ca) (w 0x223a6c6531086 0xf8c3d2483b84c6 0x23644698801184a 0x1e9646088a911c2)) (q (w 0x22e42d7861d0e29 0x230c45f88bd1176 0x22f477a88b89003 0x2292421c8c3117e) (w 0x36646d348478916 0x122c4504849923a 0x20e430e88349097 0x20cc417891f10d3))) (q (q (w 0x23e62458efe9147 0x17941e585390992 0x15bc483879b0f92 0x228c425884708fa) (w 0x22f436a8810908f 0x32bc3ff88c3117e 0x1cc43b288be9147 0x340c45e4765923e)) (q (w 0x1f246768caf0eca 0x1d9663f8127120e 0x23844608ef30f95 0x236446985af18fe) (w 0x17523b2c76511c2 0x22fa3e5c2e3036e 0x3c4441c8aff0daa 0x32bc41989070f72)))) (q (q (q (w 0x226a49ecc7f024e 0x3bcc5718b2317ca 0x1d8c46c88a911ba 0x230463f8953920e) (w 0x152c3b287cb127a 0x19440f8653024e 0x374448f474d8e9a 0x233436a88c88ecb)) (q (w 0x241c3dc8f110eca 0x124424b85ba8dab 0x1a04333821d0566 0x122c6d888ab0fe6) (w 0x1f2436a884b0ade 0x211c41989070f72 0x50c32982b3906e 0x27f236ac74d0282))) (q (q (w 0x3bcc3b4474d9b12 0x1a023b2c8c111c2 0x241c57f87c91d36 0x20e409385ad105a) (w 0x49c4fe85ad0eca 0x32345398caf062e 0x2c140e147658daa 0x7ec6ad8cef0102)) (w 0xbdc0aa816713fe 0xc5c3b2813d05e6 0x323440f86530a96 0xbce36a831500ca)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(11,130868802688602808906743815),(12,72846488431829688939323532),(13,1835103),(23,788221204657979531),(25,3099395306545140080649),(26,1058466322915647630),(45,15717511525130361974661126),(46,13651113095330943262770),(47,544755278406032920444406988938),(50,7896075758889675243567),(69,673512227711312025688995889160),(82,1378133375638200343),(84,34456525915544701768908806),(102,614088989948012807706455433376),(109,14362787991),(110,1540284404713799735),(114,100949475365900790123339790),(118,139104395591853),(135,119857237680263),(136,119859250954395),(137,1013426478418354376),(141,47189460052425859838996917693020610586),(151,139104932995244),(152,85771571437601),(157,123154966519841),(165,1414193508872806426),(166,222104838832168),(169,8855301946026721869968),(172,76473708765686722534793376),(175,13651113095330943262802),(177,16322417233370934451429382),(184,74962293209700666021634218),(186,100067437764751),(187,139104060407989),(191,891425031574052344718489616454),(200,1085482423054246044),(211,13355924648406880313355),(213,32038452888361113923944458),(215,792729753295634571),(228,136351656190009),(239,130302598029450),(250,1085473624813813926),(252,788223404620783751),(261,6937153602757642903437406078885910),(262,1819489987075645487),(288,1080969475564880016),(289,8634112159971199967296),(294,76473192180283217456758944),(296,11437247068317056942099),(299,1139534415481405600),(300,9298244509318174744777),(301,932341341543014539),(306,1094477526070542490),(308,102266796662930),(314,921139219441970303187357958226),(315,1058448728716075162),(316,21270163250965454835942610633312895008),(317,15975402816179129434141),(321,101715295772818),(326,1085473625417711761),(345,343045836833112708387239473967716111482974),(348,139101174399144),(354,990912328639144083),(356,136351858475181),(377,41875712504037242366833292493999571038),(383,2810159),(398,1085491220020134100),(404,56829628851334702223952121972994531350),(423,13208332681419164295238),(428,569517102945257209550647640198),(438,109411771653779054783848495),(443,32039633624114613744893962),(444,55497418992198156086805039802011418694),(461,1116961433574924320),(469,1080969473349263407),(488,12987052816778052313120),(509,132505379938449),(515,914332989407846546),(518,15680196381248863199246),(524,3984978645767281827866),(525,34457559077345613054541842),(526,56831271426894235342291427456484769871),(534,9003105606939358675099),(536,133055739748507),(542,316950433158366410535554383914),(558,299616552599009877521965965362),(561,1761382),(583,139104597278829),(589,136903762043084),(592,14832836817),(595,1008925627905581256),(603,792729753027223687),(610,990912328102002771),(621,1837521980522823709),(623,1008923977161121878),(627,29017651170518961222123548),(635,121510733349021),(638,9187564039927443488925),(642,139103053611165),(643,37480832969660159670714408),(645,213856219643910),(646,68727262158939),(647,58491143595836943550005854831098126368),(648,14020088509751603503133),(649,12618090910408166268998),(650,12765628834750780792858),(651,7505115550093248009750285254524978),(653,1711436585998639196),(654,132505379938511),(655,9298217479472999424154),(659,284755528881373902947058376736),(663,133053122240658),(687,119853948723275),(689,1049465718582927530),(690,128106460790951),(703,136905372786861),(715,2454451368833296749082463522963473),(716,63145347830456800377844449370605707290),(733,37783101318056363772248104),(734,37480722275694266527842348),(746,9298240006267967209642),(785,1693419988130209847),(789,12322848430735546228806),(790,921139219441970303187357696050),(791,8302007725050905723024),(795,1103505066894467201),(798,136355885244596),(799,16443654365),(800,16645005533),(827,76473745654662473696542925),(837,1441257442465218592),(841,28992077918),(852,8486466158039661658246),(853,3416427),(854,17531343052985563827470346),(855,3416435),(856,222652312666118),(857,224851335921670),(858,224853617901608),(859,1032518465439651539981880352866),(860,37782916841616125547216970),(861,1914089222441615402),(862,11179654701873642389518),(863,3547451),(864,329431550013721748253969017236227986030614),(865,216057524879400),(867,126457662332999),(868,3481873),(869,3514641),(870,2434173912501107104681488659439663),(871,3514649),(872,3547417),(873,3514653),(874,41875712504042078070111751010698395742),(875,37782916796577929243131933),(876,220455571390504),(877,216059672625224),(878,3187043),(879,3186987),(880,990912328437547147),(882,218258695880776),(884,17531121683048928624328710),(885,13208332681418425950255),(888,4722789847075960176654),(890,3547439),(891,3186995),(892,940931148534689195368192213057),(893,1139543209829392544),(894,1062225701984066208323351543830),(896,623994928667409403985955209258),(899,3547447),(900,3121467),(901,4722884448507799199770),(905,13577348635934797389872),(906,36574286196933771584536624),(908,4612172457769041330224),(910,316946806048744554688024018976),(912,3547457),(913,1441220604597829680),(914,3099395317538511470598),(915,911181903773496907051444265040),(916,563003285842886688),(917,1824024375511933004),(918,114363101438023),(919,224306009833544),(920,138555109056627),(922,1139547611365736648),(924,3383631),(925,2744635),(927,4722848418062922276878),(928,7674777888649368436870),(930,139104060383445),(931,130305953980587),(932,2892119),(934,623996742093032377854448730280),(936,3514711),(938,3383643),(939,3416411),(941,3514715),(943,86319984803898),(944,100949254004974105169363023),(947,2596388618048186536256528225402902),(949,623996742093032377856596467912),(951,623996742093032377856596476104),(952,37783396502000237560561704),(953,3383655),(955,3449191),(956,123709286916303),(959,11142315338119445266446),(961,76473524289237686672859340),(963,3481963),(964,32644945066125572801159182),(966,1103514963975757970),(967,2974031),(971,132503232192657),(972,1414180314733232157),(976,4612194984015461744688),(977,23287824478),(978,2810231495004430598845807292396247102211358752),(980,15237533085669964701778),(981,11745468558),(982,35063092006408789468790858),(986,205060126621702),(987,4722848418613416312911),(990,11585073224686030372890),(991,1040449725315760270),(994,1085489020191482032),(995,594281947880267333963476230187),(998,4722929496601989464156),(1000,138554573168849),(1001,8486466158589753508040),(1003,576512433712398368),(1004,3383667),(1005,76171182131347190535807180),(1006,28186771550),(1007,28455207006),(1008,38689869442725882091987023),(1009,1053958323832209555),(1012,864786795631353905),(1016,1080977169931051089),(1023,2810223328227543341907939354631955879845150752),(1024,41875590804630883204653652141763395632),(1031,9298167934925336166493),(1036,1058470170803527819),(1053,842273747645841542),(1054,8892389116998885998797),(1055,1499222),(1056,106114751733806),(1057,5111766455643270758912258804007000),(1058,8670811988390934077609),(1060,41875712504039052582398436099144482872),(1065,7651115062),(1076,138554706436213),(1082,139104932995265),(1095,4868308205477617558042116084121632),(1105,23021416409799551443828437313852430155571754942496),(1115,73146911988722732079726738),(1137,113813011112078),(1138,1612398074985767010),(1139,38689795615202894808473632),(1140,31131869222130632009891854),(1141,2941231),(1142,9150621011627119288416),(1143,96218677321870),(1144,783720353071489158),(1145,14056995480656868147232),(1146,3449209),(1147,3088705),(1148,7707939646129764596837886024450137),(1149,96718234961208694821617681),(1150,13577312604388730871887),(1151,1414189110826254383),(1152,36574175471427285135327249),(1153,1085481323139809415),(1154,13872496542763753201752),(1155,27717009502),(1156,3088695),(1157,4722911482202540408888),(1158,4722803383716721328160),(1159,4722803383716452892704),(1160,36574286196931022469922886),(1161,129207784136843),(1162,8855473062466563088465),(1163,131951059804241),(1164,3481959),(1165,38689869460746878073749542),(1166,4722911475605470642232),(1167,4464634545523806421080),(1168,2039862),(1169,1058466873409683663),(1170,119311240405195),(1171,977397681265098894),(1172,3023211),(1173,116562259992721),(1174,11142297321521912561678),(1175,11843386218203490943024),(1176,1058448728514674830),(1177,11142297321521979711530),(1178,11806425149669892284448),(1179,28723642462),(1180,129204092354606),(1181,65977879126102),(1183,11142671185715952746510),(1184,8356652372349728772538716756770848),(1185,1094477525801844870),(1186,1013423728900579470),(1187,11437526296992653131814),(1188,122115527869590047027462184),(1189,316949224232551299505336025136),(1190,309521583996834513706558095408),(1191,72846340956976084891861126),(1192,1062978716488294539),(1193,188591443229077926258650620668926218109138061952270368),(1194,1139543212648366288),(1195,1013430323420307610),(1196,1085491219751624864),(1197,3121523),(1198,10537107520),(1199,3514721),(1200,2892097),(1201,3481935),(1202,1085473625350676640),(1203,1085491219751575712),(1204,15033958529),(1205,3514703),(1206,2089320948200596116642836349575182),(1207,3449143),(1208,14630510679),(1209,32342381569822541354450958),(1210,2596388618048186549767876863672352),(1211,2842939),(1212,3416379),(1213,1008911882130563130),(1214,436900845263970352),(1215,1008926176184377434),(1216,102814874558598),(1217,3099395317540793450536),(1218,1013426478418354380),(1219,1139534415280070816),(1220,1040449725382910154),(1221,1013431426891784399),(1222,139103322218696),(1223,1139531116141191322),(1224,1040432131049119914),(1225,8892393606851329269916),(1226,3481903),(1227,1013430327178813600),(1228,1396217593001721878),(1229,35063091988392191936053318),(1230,14362984543),(1231,3383607),(1232,4464634531777360625696),(1233,28714386540302495658541078),(1234,1445686270402805782),(1235,3449175),(1236,626472622208433566263493066932),(1237,38689426680315922522431502),(1238,990912328639144093),(1239,2810191),(1240,139103053766856),(1241,3416445),(1242,9150593972441799458873),(1243,869293696008708268),(1244,106114953126063),(1246,213310893555784),(1247,1085491220020134095),(1249,1062978718233223343),(1250,1058466323049865370),(1251,1080959577744744497),(1252,2176963526167573512214),(1253,1139543211977187537),(1254,284757342233196325944452268058),(1255,16912490617),(1256,1013431426219999344),(1257,16644571265),(1258,1117010363989803073),(1259,136352327802993),(1260,68009899709672679297040544),(1261,138555109933185),(1262,16644833409),(1263,136355549806721),(1264,136354475802753),(1265,1013423729370775712),(1266,14631485535),(1267,990912328639307915),(1268,1040432130981970062),(1269,8892344067255361183910),(1270,13208413754460270542886),(1271,13208949687213974143014),(1272,13872496536165475344440),(1273,128650578813027),(1274,133056611278947),(1275,8634085096041432768608),(1276,1711498159119638644),(1277,932347939015483531),(1278,9150670557827942449320),(1279,869295345141883022),(1280,132505715417264),(1281,3481969),(1282,9298172442926029996188),(1283,4612194984016132948048),(1284,1085491219147604166),(1285,3383659),(1286,309521584070648513799190675530),(1287,2535600816102068336287974356025400),(1288,1040445877024571527),(1289,96718788228417968880746513),(1290,972895730300797011),(1291,3449203),(1292,3039547),(1293,8634058125027579117706),(1294,13392912720395093475376),(1295,544988887534764097),(1296,3039553),(1297,9298244509318241452204),(1298,76171219020309195453202601),(1299,968388282986643591),(1300,8634062630277010899082),(1301,1058466322848465038),(1302,7084382987553988771984),(1303,4612208486566060294176),(1304,2089323417430697127716597451071502),(1305,12322888959833724805134),(1306,113643491664804369251631160),(1307,14020102025498623565916),(1308,1634877041869226092),(1309,20106865603576428544311360690059599886),(1310,72846488503903778604712080),(1311,13688060625574446301264),(1312,309520072913306434920503533623),(1313,1094495120404332698),(1314,9298276008124199911580),(1315,38690090848697360352739384),(1316,79172488314896),(1318,316947409072713743713222000666),(1319,13577366650333239574576),(1320,1013431426891849928),(1321,8633918497494601515146),(1322,17833685210871661313736710),(1323,1918659564040838266886),(1324,32340684347767820887670790),(1325,1058469622188753101),(1326,1761400),(1327,9150639008432972570679),(1328,121510599155912),(1329,1860046026913169450),(1330,4612194984015327526960),(1331,936862533691826311),(1332,13651153631026661179442),(1333,4243016879570600378390),(1334,8633913992245169733770),(1335,968388282987135177),(1336,3947868971642804027406),(1337,138550948733084),(1338,9150639005139001606187),(1339,93469629595694),(1340,765690008891220007),(1341,129207784038539),(1342,309521584070567438007828676663),(1343,9150670557827942711496),(1344,1139543212648317098),(1345,1013429227600117964),(1346,123709622509772),(1347,139104060407925),(1348,932356185352691847),(1349,1058448728581857422),(1350,299615645646426766220542205984),(1351,111225898279992692725645329),(1352,2176968032516785356826),(1353,1139544862318485724),(1354,105561236906039),(1355,136352327213111),(1356,1085497267669557424),(1357,123153356161078),(1358,2040035),(1359,1859767),(1360,1139531116342493384),(1361,986406529451647123),(1362,136904298930380),(1363,995414828620832910),(1364,123709890977992),(1365,106115020226720),(1366,113643749973274493660618808),(1367,132506252378321),(1368,123709555318944),(1370,106115221528736),(1371,123709823721632),(1372,9335169527061367455961),(1373,76473745663681217957617864),(1374,13355929156955920621615),(1375,106389641527148872540094481),(1376,1058466322915647686),(1377,98416760938634),(1378,1013430876196315281),(1379,4612231017210527285304),(1380,4722803383716721393696),(1381,4722789871818260496410),(1382,8486488679886492393677),(1383,84629271881429189285560337),(1384,1859799),(1385,8634067138824709456076),(1386,1441220604597829664),(1387,8855450584058294812829),(1388,1135037413930541228),(1389,138553095626845),(1390,13356005721448725102666),(1391,1121528813870252208),(1392,10469777441),(1394,132502963167313),(1395,132505110650929),(1396,931027632500442595834974445600),(1397,9298244509318241820880),(1398,12765709902292852490266),(1399,7674777888649368625296),(1400,114363102093451),(1401,32947139645564275264667654),(1402,1139539913509396685),(1403,1035925232752582790),(1404,27918336094),(1405,576512433309696026),(1406,25569525854),(1407,38690238350587407785787421),(1408,8670987639222433071242),(1409,1139543212782157992),(1411,4722789853673566847002),(1412,4722789852024635015190),(1413,4722911470107442470962),(1414,990912328101871750),(1415,114363102478471),(1416,106113609965617),(1417,8670983144970064019631),(1418,1085491219147604103),(1419,1121520017039089872),(1420,123709823778905),(1421,130307229155533),(1422,13208413754460270772294),(1423,37783212016548400826384464),(1424,936862535235461255),(1425,12987016787981905813536),(1426,8671005660219488985293),(1427,71032878418060948539039944),(1428,61147003124512628533347499552801423432),(1429,986403780672577675),(1430,8707921672962785788108),(1431,1139544861982859477),(1432,1139544312227045589),(1433,132504104632497),(1434,129758144512075),(1435,123709354016928),(1436,8670983144970466771151),(1437,1139544861982859464),(1438,76473708761179823231574216),(1439,98417969029258),(1440,1121528814205984976),(1441,563001634830286880),(1442,70730683825120790760251596),(1443,8634058125577939419334),(1444,9298244509318241714380),(1445,131957302051020),(1446,4464535439940503601184),(1447,599233709255209296722970951818),(1448,74961702841849757856014536),(1449,1085491220019650705),(1450,123708816728209),(1451,299615645461891771489036132384),(1452,990912328639324365),(1453,130304208887976),(1454,136902151184556),(1455,576512433712463904),(1456,126039408962287719093600305),(1457,69521130771167260804972683),(1458,4746653365566915466453483746058440),(1459,579425459663930110651060027592),(1460,63145348290971402350547985950191345693),(1461,129207783759947),(1462,9298240006267967611082),(1463,792729753094414482),(1464,8633913996085943459883),(1465,1544798451580813394),(1466,76473450479738995181469900),(1467,284758853980834210783664201807),(1468,936862535503724682),(1469,1058466873409667279),(1470,105563922063504),(1472,1020120928945452853645913292880),(1473,111225787599529900205940815),(1474,9335151511563212128460),(1475,76473745650166570851860680),(1476,120960977616923),(1477,9335174027361318961352),(1478,120960977616971),(1479,120960976576587),(1480,9335169527061367455956),(1481,1062978719844114637),(1482,114852565094406983399596124),(1483,1085497266998477000),(1484,132506990485703),(1485,132506990485680),(1486,1085495067505336465),(1487,1012735900909727103666564030482),(1488,1035937327380496551),(1489,1630361895557636173),(1490,198465338834984),(1491,123709890822301),(1492,1058466873409495179),(1493,8929066404872709161106),(1494,9335137988668561154249),(1495,15200693613226860347424),(1496,8929215044004330766538),(1497,1085491220020101280),(1498,76171219020326789786992841),(1499,11806479223655571660841),(1500,103367400792108542938767439),(1501,1711436585662947419),(1502,1085491220020125856),(1503,1139543212648267957),(1504,9335137998014946812064),(1505,9335169527061703000269),(1506,828762948696719399),(1507,599233709292125307270466224332),(1508,9335137998013805895825),(1509,1139544862318362829),(1510,120960977551443),(1511,1085496717980852429),(1512,1094495670428213395),(1513,4722888963654916227154),(1514,1612416766616059942),(1515,7084346957107501006992),(1516,9335137998015416770772),(1517,9150598488137800417440),(1518,936862535503962257),(1519,132502963200081),(1520,130306826453197),(1521,986403230916870298),(1522,623994928667413969166757707983),(1523,599234011523580212577161568458),(1524,8486479672687237652682),(1525,1058466323519676623),(1526,8929237562002467578061),(1527,113809252556943),(1528,1103511116020621519),(1529,8929215044004330725581),(1530,986399382491603098),(1531,13651153627726985224245),(1532,76473708765686172778922184),(1533,936862535503929483),(1534,1058470171206344843),(1535,1040445877025063113),(1536,25995004526041467670028294),(1537,139101174333608),(1538,16980123816),(1539,1842034374364004401),(1540,13208413748962376736809),(1541,930969599633468175430514532391),(1542,93696068076206599713513494),(1543,114363101986891),(1544,1058460275534053515),(1545,1094495119531794579),(1546,9298244509318241714379),(1547,76171514199766512648708300),(1548,1085485721589465289),(1549,1139543212648243404),(1550,70730204196260227071967433),(1551,1085497268072095913),(1552,1094477525197996179),(1553,1013430876330262673),(1555,130306356682952),(1556,9335151511563212128465),(1557,1067467474789310662),(1558,2596448044912654372142095438118944),(1559,936862535436583047),(1560,12618090910408166268950),(1561,121510599188622),(1562,4612231017210124443680),(1563,329429557023886424276479991291152797139087),(1564,1085491219146563655),(1565,28413151371721600143802394),(1566,1117012018962530509),(1567,9187568543526937108682),(1569,1139547610023592096),(1570,1139547610761887961),(1571,136905037275338),(1572,16643727447),(1573,1950089428668301334),(1574,8892375600151817486536),(1575,1950121864529895450),(1576,1670898687632924698),(1577,1121520016837714127),(1578,9335137992516986142927),(1579,37783396502006285545832488),(1580,104575551798932480008347677),(1581,102816485294234),(1582,96217066512527),(1583,1085463728873414798),(1584,72846451542859436610936974),(1585,932356186829086859),(1586,981904030141407378),(1587,8486322025257252274310),(1588,896312544523829383),(1589,73148683047312037668110543),(1590,120960977551507),(1591,9187564045425740357849),(1592,120411087610010),(1593,614092012594657280801826586802),(1594,74961702841851407526166688),(1595,1117027412326662344),(1596,8670987648019868237962),(1597,932341891634348177),(1598,106114416181405),(1599,12953387165),(1600,109413622153383),(1601,1049465169229701254),(1602,1040428282691272873),(1603,106115422888111),(1604,12953542824),(1605,132506990543021),(1606,15033966779),(1607,1040448076048335047),(1608,1085497266528592047),(1609,1139531116342476954),(1610,5111781311226121239406186403037387),(1611,13651113095330338922551),(1612,1085481323207401670),(1613,2596428236058895349062786290679850),(1614,9150670554525783662760),(1615,8620303888645783627377463232553007),(1616,1950085030084952078),(1617,136354474958935),(1618,1135012671227527324),(1619,235228254575074050580727201814),(1620,986402131404865678),(1621,115154907229775632706363448),(1622,8929066404873044705419),(1623,136354475982937),(1624,3947868970543292301326),(1625,8634085135073625366571),(1626,1008906378532102201),(1627,67707557569739948162424879),(1628,73147133372170714242826386),(1629,1612398074918617126),(1630,1058470171944542378),(1631,931005871208085898440947269720),(1632,8855274904080005603375),(1633,111829918476942290041921591),(1634,129206173147179),(1635,4722789847626051567654),(1636,11437499272096421175334),(1637,14056995511447220715576),(1638,316950433453554854159270510648),(1639,38690238458685344789004344),(1640,1135039063265132714),(1641,869295344739156113),(1642,599229175598864247485581377675),(1643,1089992620221554834),(1644,9335146996416699236506),(1645,9298244509316563935374),(1646,1414162722278776874),(1647,8302030247448095752349),(1648,9335174021313870815392),(1649,9335092956520846581959),(1651,9187491979584358441120),(1652,1121517267387154527),(1653,1049465171377447046),(1655,837770698042761351),(1656,1035947225669755014),(1657,299615645461923308781659619360),(1658,1121528814205796553),(1659,129207784546474),(1660,79170139185167),(1661,113259361722383),(1662,869295345141883040),(1663,12322906976431257542726),(1664,111225898279992691517685777),(1666,871548477895258300936769241117),(1667,1085496717980573866),(1668,13577366650333306880080),(1669,1441290432109019168),(1670,842272098110234792),(1671,864791740279365696),(1672,8486466149785069477952),(1673,101716571013289),(1674,139104597278893),(1675,6862977020473640075402),(1676,9335169526511208620205),(1677,1139539913509036205),(1678,1080987064529297504),(1679,8486321992267675230262),(1680,1080981022584717456),(1681,1116978476005138460),(1682,1085495068646342832),(1683,1139543212648366256),(1684,12765583798204147130397),(1685,6899884020519520125071),(1686,71032730812578761746538634),(1687,1058470170803527855),(1688,614092012926716688527107997874),(1689,1053969871657287846),(1690,101716571029674),(1691,869297544836276394),(1692,1135028616763613340),(1693,1121502421899878560),(1694,14362288217),(1695,128651249983597),(1696,623994626140594960057253593254),(1697,123709286916241),(1698,96768768532615),(1699,132503232192687),(1700,1711436585663078508),(1701,14362091609),(1702,4612109392530448465962),(1703,70729023428980979902275750),(1704,1053944579802652841),(1705,106390084321065885076029457),(1706,11806492730053185888288),(1707,26599578134329822517215302),(1708,4908922546521090517159659511070923),(1709,96768768655499),(1710,12281716825),(1711,1085491219280551951),(1712,1892466),(1713,128104850071694),(1714,8634058125027780444298),(1715,9298280541963685331113),(1716,8302025744398761451680),(1717,1013428127618662560),(1718,123158188392481),(1719,1441220604597764128),(1720,1121528814205788361),(1721,1711436585461702748),(1722,1080994218401956011),(1723,128657693171867),(1724,102265051635847),(1725,120406858768467),(1726,13208386729564038815782),(1727,34156176276252687316975656),(1728,76169927396920719559073873),(1729,1080981565830078553),(1730,8744810635517526139046),(1731,343044673616602386927390417769985681703068),(1733,9298194954321929101383),(1734,4746653365566915461945481910894726),(1735,69521130766643865874161798),(1736,792729752087707787),(1737,869296445190471852),(1738,106113677393936),(1739,869283246352506959),(1742,8707921672960638042284),(1743,15237555602568321450054),(1744,8265069165717538734161),(1745,932341339932188806),(1746,113811198722191),(1747,9150675058121249792105),(1748,9150639029324163661929),(1749,8671005660219421343883),(1750,986402128183541899),(1751,846824135148410040494594981976),(1752,9298249001915302977622),(1753,13355924648408021327914),(1754,1035945026109628550),(1755,981870491076845706),(1756,1058442681200779430),(1757,623996742093032377856395141320),(1758,62871780364736984255660168),(1759,927826745054322822),(1760,72846488553454369823391887),(1761,69520023853914703256576147),(1762,1013431426757615773),(1763,842273747646120104),(1764,9298249016208954138736),(1766,1121530462130864233),(1767,9150675031733708955702),(1769,108203325485551235583762502),(1770,69521536640073127620591777),(1771,113643749955257346237980728),(1772,936862533154881671),(1773,990912328102273181),(1774,16912932981),(1775,1058466323049701515),(1776,8670811983992216232071),(1777,10403111055),(1778,12618117945200271351830),(1779,6789226075724599910535),(1780,131951059410991),(1781,563016481593081948),(1782,108207790133549827401506854),(1783,1085495068646301872),(1784,8892393616749014556841),(1785,1040437628540108969),(1786,106115422232609),(1787,8080516174183870578843),(1789,16710901849),(1790,7707632599821088302440016536731688),(1791,75264561540101164989087905),(1792,11437499272096421175318),(1793,7711666852854114631814),(1794,8486430115490425069607),(1795,4464548966684787605536),(1796,1008892088102420513),(1797,4464548966684519170080),(1798,70729023428980979902242951),(1799,85768014356507),(1800,13825204315),(1801,9150620988537844391975),(1802,1085495067438088337),(1803,233104854622302),(1804,747786514375139103323181146126),(1805,136355549028417),(1806,109412398870107956040917039),(1807,37783101309054662545375249),(1808,8560329705973257461895),(1809,792729753027199111),(1810,1824026575072108616),(1811,1837537373954220104),(1812,1058470171944239243),(1813,7708226811946787259666526789640240),(1814,139100771680424),(1815,16980074664),(1816,1094495670428459155),(1817,1040445877024596103),(1818,963866537256673375),(1819,1914089222441812010),(1820,1121528813467541680),(1821,1058466873409659027),(1822,1058466322915647623),(1823,986402681496150155),(1824,8892389113150192607367),(1825,4868290873110503277668730401849479),(1826,1085497267669303441),(1828,1085496716705767594),(1829,129206979223647),(1830,1013428677307007121),(1831,8486515704233438339277),(1832,963856088674541596),(1833,9335137998564434337968),(1834,1049465169229701263),(1835,1013430876934668495),(1836,316947410622438421332469669935),(1837,1396207697464320050),(1838,139103053725791),(1839,8634085101539662078048),(1840,1121528813467697312),(1841,9335137971074227364009),(1842,38689205319406831364472861),(1843,891425031574052344718489354278),(1844,1085489020795486384),(1845,1085495067438227601),(1846,1396182408629633046),(1847,599230989209031176004224843936),(1848,4722848419710780194863),(1849,9187564039926302974112),(1850,1121520016233693344),(1851,9187491980133442781341),(1852,1121520016233332893),(1853,9335174032310597722319),(1854,1139543212648169648),(1855,1013430876330533009),(1856,1139534415280013472),(1857,8670987648569691422859),(1858,1121528814004240556),(1859,129206173704365),(1860,13651108587333000773682),(1861,508958439301832736),(1862,38689869460746878073782314),(1863,7261399777570449922909246547361830),(1864,1085495617529675945),(1865,344405803064016111182632503848714100113611),(1866,40047212413832284670911623153322565664),(1867,1121520017038999712),(1868,1139534415615631505),(1870,111830250545370408986271794),(1871,932341891634348167),(1872,96768164479022),(1873,3288653839),(1874,108202661326189092844003375),(1875,932341341542989959),(1876,1121528812259319953),(1877,788225053955334286),(1878,842269349196734606),(1879,1085496717980688557),(1880,824254950418817166),(1882,105560699969583),(1883,9298140877039728304144),(1884,9150404786067171975200),(1885,38689205319406831163146266),(1886,126447528566823),(1887,113643491624268673533354039),(1888,12550733981),(1889,9150512902143969075257),(1890,1135039612953886896),(1891,936862535504150543),(1892,284752506234715910802440798214),(1893,34760233245086644238106650),(1894,37783212016547851070570576),(1895,9335174030110903369933),(1896,132506721984685),(1897,98967926169768),(1898,128105185681579),(1899,108203104088588605979025455),(1900,1085473625149415596),(1902,8633945489401927565418),(1903,7626800101776696917023053826572344),(1904,15975961310911032246286),(1905,138554572284001),(1907,8855491099955487432747),(1908,1058466322579603590),(1909,9335137998015349399721),(1910,7140022261009866486806498192883744),(1911,38689795628729638756933664),(1912,1135043453861503065),(1913,9298275991627162722397),(1914,37783396492999085888618584),(1915,1135024762163830873),(1916,1121502421430018193),(1917,1414216051008692274),(1918,9664471073),(1919,940910601334199779887437021270),(1920,71032730817082911062605962),(1921,61149599567608196705190767746540240912),(1922,76473450479738993033724076),(1924,8671005666816961405067),(1925,623995230898868868974619549850),(1927,623996742129952822722942402616),(1929,9298212957725321977899),(1932,9298244509318174482601),(1933,111225787599529899735777297),(1934,581900130853543207425472315534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2542921,get4 s2542921 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2542921 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20450481910ed5 0xb5c14d8d4506b2 0x288c0fd8d5b0b12 0x194c422816713fe) (w 0x50418a82e31912 0x1a020c8c22f0286 0x20e448387c910d2 0x29cc4fe85ad106e)) (q (w 0x207c11781910ca6 0x19436a82f30282 0xc6c1718d9285e7 0xbcc40f8c871556) (w 0x4c440046d580ca 0x1e923b2ccaf1146 0x2304779881b025a 0x4c43ff412d8eca))) (q (q (w 0x4c44a947659086 0x152c09687651182 0x4b6657822d040a 0x4b23b2c1311c11) (w 0x3bcc51b412d8ca6 0x212446088e111a6 0x169c4838f0f0f92 0x32bc0e781dd0a96)) (q (w 0xc0c14e81cf1322 0x4b60968aab0636 0x1da6110822718fa 0x2aac18d82f71b25) (w 0x207c36a812d0ed2 0x207a096c2f300ca 0x8b415946d580ca 0x4b4032881f0ca6)))) (q (q (q (w 0x19440f822718fe 0x1da64248f0e8567 0x14f42648afd11f1 0x4b441b876908fa) (w 0xbcc159831b053a 0x2aac0aa412d8ca6 0xace4b2881f045e 0x207c0ee81cf02e1)) (q (w 0xbcc09682b30466 0x177a032c64f00ca 0x32743a640898112 0x5c61178a73025b) (w 0xbce2ac80151801 0x1e964198ded105d 0x19fa3e5c3e31d6d 0x2042271c62709c6))) (q (q (w 0x7cc1e246279a46 0x35223ffc5a90fe7 0x135c28d48018b76 0x19632a80649087) (w 0x19236ac6550da9 0x24fc418484785ce 0x201409487e69093 0x228e0cd82ce9097)) (q (w 0x59c47ccd4f03f5 0x301449fc227127b 0x1b5403282f912a7 0x291c4174991908e) (w 0x28ca4ddc833106e 0x227a4e0c8271b2e 0x18c41789c1111e 0x59c4ff896b18f6))))) (q (q (q (q (w 0x32bc0938155126e 0xbd44198147045a 0xbec03286d505f2 0x121445e488f80ca) (w 0x20d24e0c8d9114a 0x91c14d80c70652 0x7ec0cd8823059e 0xa7418b8c0502ce)) (q (w 0x1d4435f89bb105e 0x211c41489370d26 0x223c03289910daa 0x223e69e88368653) (w 0x552194c64f0652 0x33f40aa4991927e 0xca417a86d505f2 0x383c415432980ca))) (q (q (w 0xca632a83289377 0x170473e8dc11c05 0x27fc49f8d5b19de 0xacc2a582bd02ce) (w 0x346417a864f02aa 0xca436a81e1045e 0x1963298065108e 0xace2b78a8f1e05)) (q (w 0x2d5a194c3d51465 0x4e441246d5856e 0x223477a8888908f 0x28de75a81e8927f) (w 0xadc441893f110d 0x146465780650ed2 0x31b23b4c6550c9e 0x209249fc38116da)))) (q (q (q (w 0xadc4734a4b80ca 0xc92473ca4b103e 0x239a525c333131e 0x239e4198065108e) (w 0x130c20584c90ecd 0x1cc6084767898e 0x2ace242883e951f 0x10fc3978c070fad)) (q (w 0x2b8e523891f0562 0x2b8a57ec1b91c51 0x382c56483db07be 0x119c41f43db9566) (w 0xf1c1938b1d0bfa 0xf2c43d87ef00f2 0x9e47058eef157e 0x1d444838763123e))) (q (q (w 0x343c3ee8777126e 0x19ec032882f07b6 0xb7a1edc8e70ed2 0x20122fec1b704c6) (w 0x239e41287698266 0xf6c559c065108d 0x1aa21edc8371066 0xdbc6ab4abf8702)) (q (w 0x2c1602c8bfa95c7 0x3a22038c07118bd 0x17f40044b7f8826 0x241c38b8ae88bfb) (w 0x23d44128e0b0796 0x19441484850fba 0xc925fdc65507b6 0x73c5404b3d967a)))))) (q (q (q (q (q (w 0xe8c53f4c019e0a 0x30465a383c1063e 0x309619183e71679 0x3106115816703f5) (w 0x1daa63ec68d1ca5 0x344443d4c9d8642 0x33b628e83c099cb 0x33f644684e11011)) (q (w 0x17da681c1090011 0x370c14d818d15ee 0x1aa2687c0b1016e 0xe22688c057009e) (w 0x14544134d19877a 0x2acc5fd4d239062 0x2fee08080089567 0x21ec69ec5451b65))) (q (q (w 0x353e03c8c5e9a8b 0x3b225e2c29d1789 0xfd471f4415882a 0x1ec52186a89aaf) (w 0x10843bc4d898706 0x36664cb801a9b27 0x1a4470e85af1439 0x366e708882a943b)) (q (w 0xa6a6e1c18f0489 0x49c6794dcb8502 0x37461c08ca899e7 0x252a6f6ca1d1071) (w 0x56423e85ad056e 0x380e220842e9bf3 0x1c4a6f6cde91bd9 0x37a417a863d091e)))) (q (q (q (w 0x39743cd8e7f0982 0x28342d088391416 0x267400d8ca906d2 0x151440f8649106e) (w 0x193c41a8653105e 0x39fc6f6448f9066 0x123c6bc84ef05f6 0x208c0d188330ade)) (q (w 0x194c4178545103e 0x2a7c78e8831106a 0x267400d864f0916 0x31c2247c649106e) (w 0x39740a089bf1af2 0x240c3b58b3d17b6 0x267400d8b1507e2 0x39fc6198e4c9bdb))) (q (q (w 0x37b424788289867 0x2a7c78e86530c92 0x2d2c0ac448f933a 0x15bc50e883919e6) (w 0x2fb441b88330426 0x1514411899d0036 0x2ba26f6c831106a 0x49c39088f508fa)) (q (w 0x2cdc3c8878b137e 0x1dac59e85a11cba 0x2c541f8890306d2 0x20bc0d185451bda) (w 0x20944148823106a 0x20dc78e8831091e 0x193c3298a9f0c92 0x123e40f899d0036))))) (q (q (q (q (w 0x3974261895d1af1 0x28744b9883906d2 0x68c4198de90ade 0xa746774e099046) (w 0x23d42fb856d13e2 0x16844b9878b040a 0x382458a83f106d2 0x20d441781a30a8a)) (q (w 0x194c32488371046 0x123c03b8063103e 0x267400d864f060e 0x13bc0a0853e9c13) (w 0x20c470488289c23 0x2c541b489729c13 0x68c2a28ded0422 0x208c41a882f0fce))) (q (q (w 0x20c470488251052 0x123c03180771e02 0x1924001801b103e 0x194c3278a9f133a) (w 0x2fac08e8996891f 0xd46e887791af2 0x123c0b7807d14da 0x123e4ce80030036)) (q (w 0x115622a845b1335 0x16bc64f87c10cca 0x27d417388390e62 0x207c4188691106a) (w 0x20dc329882f0ade 0x115438a445b9066 0x20924b9c5af0e2b 0xbbc2e84cf399e6)))) (q (q (q (w 0x6c67981591bdb 0x207c4198213106e 0x25cc41c4159904a 0x15bc4fa81591bba) (w 0x20bc41a88250426 0x192441b845b1066 0x393c3278831091e 0x207c00d899d0ca6)) (q (w 0x16b474a445b9052 0x209423e8ab9024e 0x397417389bf0a7e 0xda41f88649106e) (w 0x25ce00d899d162a 0x1f642ab84610c09 0x115433287b90ee6 0x25cc6ee8c150ada))) (q (q (w 0x1a44417883513ea 0x193c4188649106e 0x6c1f88b150ca6 0xb8c0aa4e09933a) (w 0x13bc64481449c3b 0xd8403b8997063a 0x305464e89030b12 0x22842a289730ede)) (q (w 0x2c541f88e0910a6 0x123c324828908b6 0x194c727864f1062 0x324a22dc01b133a) (w 0xb6c175863d0642 0x25ce72e868f1722 0x16bc2b789f50e29 0x20cc41788351bba))))))) (q (q (q (q (q (q (w 0x10f238ac6530c9e 0x228445285450ade 0x25cc41c871510a6 0x20dc14486911aea) (w 0x393c32788310c92 0x3a9c0cd801b0ca6 0x123c0b78201040a 0x10f64ce845b00fa)) (q (w 0x240c1158e2d0edd 0x8040d6843d07e2 0x116c0b7807d1d4e 0x192400d86531c9e) (w 0x16aa21ec48f133a 0x2a7c22dc38105b6 0xe0458783eb17c6 0x6c4ce848f087a))) (q (q (w 0x123e08e8d78887b 0x804101818f1a19 0x6c3bc8b0e8e2b 0x279432a843c90a7) (w 0x34446c4443d8caa 0x15bc15b871c9143 0x26e40d781548e3b 0x1c76348871c835f)) (q (w 0x20bc41a8a0d1065 0x25ce50688a6914b 0x20dc414848b1149 0xda427688390c92) (w 0x2c405a84c70982 0x244f2864f0036 0x1ea264ec831087a 0x241448887b908c2)))) (q (q (q (w 0x27d4398846188aa 0x1ea641b856f106a 0x20e46798df91b31 0x1a4441b856f143a) (w 0x84c4f2801b133a 0x199250ec81f104a 0xbe447a85d1150e 0x68c24585a10f16)) (q (w 0x15bc34889f51046 0x26745f682e71052 0x20c441989e50036 0x397440f8649106e) (w 0x27d450e8822950f 0x6c4ce8bed02b2 0x20a4418883313ca 0x39746368369150e))) (q (q (w 0x192421e800913ca 0x11543e0890482b3 0x20d44fa8ddd193e 0x20e42d788290ade) (w 0x20c4327881f02b2 0x20bc4198649106e 0x27c45e287a482b3 0x13043dd87750176)) (q (w 0x115632788350d6e 0x264235bc2f90ba1 0x1a3c5c8863b05f2 0x115408486490d6e) (w 0x279400d899d17da 0x192441b856f1062 0x20bc4fa8e5d1066 0x4ac18746b78c9e))))) (q (q (q (q (w 0x4043e188050e42 0x1a4415b845513e2 0x192441b856f1062 0x27d44f28e5d1066) (w 0x1adc412864f105e 0x10f40048c9d02b2 0x377423041019052 0x5662b7883513ea)) (q (w 0x2b7450587c91a91 0x367a22ac5450b5e 0x2e541e087c9064e 0x6c63684c91316) (w 0xda422a44618a8a 0x5644538db108c2 0x192441b81011072 0x2794327899d1062))) (q (q (w 0x10f40048833105e 0x2f9472e8c6c8203 0x10f400481010702 0x26744f2864f0a96) (w 0x279c3c68b848203 0x6c4ce8bed1cba 0x33520acc00713ca 0x20c2230c0070216)) (q (w 0x13a421746b78f52 0x1dd600d84c70986 0x279400383831a22 0x267421e81010c9e) (w 0x107c5a58b908203 0x1e9600d84ed15a6 0xe62c6803906cd 0x1e6c50589f515b9)))) (q (q (q (w 0x1ea634885af0bbe 0x12f43ec840b02bd 0x1ea42ef83690f36 0x16bc348856f0c3a) (w 0x57a3d4c8351062 0x2416348867f12b6 0x2442080c6550201 0x24a42ef472d8e5a)) (q (w 0x57a488c6910b36 0x24a634885af147e 0x256e27681dd1571 0x2ae44ad8c6b0ba1) (w 0x174600d8bed09da 0x264619183a31761 0xe0c578864f0ee9 0x6c1f8843d0012))) (q (q (w 0x343a3bac9e50202 0x2cf42c88c71032a 0x1d040488e151402 0xb9c4a94a1d878e) (w 0x28fe17e815492a7 0x51417881c31882 0xf1c50e8e3512a6 0x306c327895b19e2)) (q (w 0x13b44df853f154a 0x6c1f88acd087a 0x1dd400389e50202 0x37547258c9492a7) (w 0x6c1f88acd154a 0x392c5da4a1d93ca 0x256429f8be914a2 0x279400d83f1159a)))))) (q (q (q (q (q (w 0x2a1e0ee874c94a3 0x162403f80911326 0xc942778b4919b6 0x294450e89bf09d2) (w 0x279400d83f1159a 0x33ac0488d24976b 0x2ed455f8ac100fe 0x1c1f8843d0c92)) (q (w 0x28744df84e90eea 0x2794080895314a2 0x6440b847758036 0x294450e89bf09de) (w 0x40432489e512a6 0x38d40a287750036 0x13a419284ef19b6 0x254c5288a1d137e))) (q (q (w 0x27943ba83f1159a 0x34920c8c1010036 0x2b042d58ceb03e6 0x2a7c0c88e4b157e) (w 0x28744df84e90eea 0xfc421e895314a2 0x4064f281010036 0x127c24c849d1679)) (q (w 0xea43b7419187e2 0x10f6608833314fe 0x3052080c6550201 0x2fa41c0876b06c2) (w 0x254e0db823e8eeb 0x40632a81011339 0x5044128c351069 0x4063298100957f)))) (q (q (q (w 0x2ed61c18af10985 0x12f25e2c4270589 0x2ae261acad3070e 0x31ae24f8a85074e) (w 0x209264ac1011041 0x1dac25e4c9d8286 0x1ee43ec815f0816 0x2f0c41c861d0cd2)) (q (w 0x2a1424e847d0d22 0x2c5c41b8539055e 0x20c464a899d0036 0x207a0afc82f106a) (w 0x2d645694c9f836e 0x2e4458d87a496b3 0xabc64a47a58036 0x268e10f89a299ab))) (q (q (w 0x11c44198b8d1419 0x6c29c815f08fa 0x20bc3238837106a 0x57e418899d0ca2) (w 0x1ea420f8aaf1065 0x6c0af83cb16b2 0x19444178647106e 0x11c45f0415f933a)) (q (w 0x191c00d8a851572 0x107c55787a48f53 0x20e43d4853916b2 0x2674323801b02be) (w 0x2a142388a5a82bf 0x24058847a8f4b 0x20923d4c99d0682 0xb346bc8141149a))))) (q (q (q (q (w 0x3cc093801b0d22 0x29360cc8154941b 0xac00f82e1062a 0x2e364d9868096b3) (w 0x11ec06382950dfe 0x574518882516b2 0x168c6fb881f1abe 0x16b42f385eb0b8a)) (q (w 0x49c64a899d0d22 0x6c20187e719aa 0x22c02d880496b3 0x15b42bb80c90496) (w 0x199c14a829101ce 0x23d44b786cb0cd2 0x57449686ef0de6 0x66c0db881f1abe))) (q (q (w 0x208c4d68b590b4e 0x1f9c3d4800b141a 0x325434883fd0806 0x33540938539105e) (w 0x12f4260861d0a7a 0x22e00d8a5b186a 0x5743f38143146d 0x208c0db881f042a)) (q (w 0x16b42d3819b0f7a 0x1afc50185df0bca 0x199c3e187c10dea 0x3cc04588330ade) (w 0x20bc64a86910982 0x14f466a85390796 0x169a045c61d0036 0x85441180c9993e)))) (q (q (q (w 0x177c2f282530b5a 0x1f043ec8a0314d2 0x1f9c2b786670f72 0x107c5578d431066) (w 0x1a4430e808b0816 0xf2c4178c95133a 0x22e00d8cd50a72 0x2a043d482db091d)) (q (w 0x1e9a073c01b07fa 0x50c180448f989e 0x348456b863b039e 0x16b45c885a70d1e) (w 0x1a44166848f0bbe 0x6c29c83cb0a7a 0x1c84173868a891f 0x169a2bbc6910f4e))) (q (q (w 0x15dc2ef85ad05b6 0x20cc2b7848f1046 0x130461a80f301ce 0xf2c4178c950d22) (w 0x14f466a81270a72 0x1e94045883915ea 0x194432388370036 0x57c4ce8ad1106a)) (q (w 0xc5418b8a4c81cf 0x3324412815705ea 0x1c84383882311f6 0x15bc2ef87a70aee) (w 0xd741af85ad0b92 0x2fe45c888330fce 0x39c20f8aaf1a86 0x49c66a808b1072)))))))) (q (q (q (q (q (q (q (w 0x1e9429c853d0796 0x194441b882f02be 0x20d464a8ad10c8e 0x22e00d8691133a) (w 0x29f2073c37b1509 0x57e0808821055e 0xd7e154815d194d 0xf02247c0e70035)) (q (w 0x22c24784bd08de 0x35e2237c01b0a72 0x18ee093801b157e 0x1a2e30e86910d01) (w 0x1a2c2d683170be9 0x187433287bb1366 0x15b40a288350d22 0x11f450e8b491c66))) (q (q (w 0x252a345c0091072 0x15ac6f4856d055e 0xcf403e8023103e 0x32543488a111c66) (w 0x20c441985af0a9a 0x20bc35b89728d97 0x26b434588330d96 0x20dc23e80090c76)) (q (w 0x20c441c8bed154a 0x279c00d853f08de 0x12f41b484c10116 0x208c0af88348c77) (w 0xb1431d415f9052 0x2a9441b883902be 0x11bc00d808b17da 0xf1c69587e28c77)))) (q (q (q (w 0xd8405c80bb0ad6 0x1dd4452468b86aa 0x2ec425483690d16 0x57c31d8441085e) (w 0x2fb4552883708fa 0x153441c801b0116 0x2f9a31dc46f1062 0x35e2345c08b1c96)) (q (w 0x160c0aa82fd05d6 0x284419e80230ad6 0x256c2a681010cae 0x2a94345863b0ba2) (w 0x22c237801b17da 0x25e40a546cb8982 0xabc14986ff0de7 0x208c067883504a6))) (q (q (w 0x1b2c00482c51052 0x20dc64a84c101e6 0x6c5f68aa5176a 0x195a365c08b08de) (w 0x28041e381750ad6 0x1104254836106aa 0x153431d85d10d96 0x2fb40808aa50d16)) (q (w 0x14e400d808b08de 0x2a1400d41758036 0x217438e885888df 0x1b04437463b8202) (w 0x271c31d8a9706be 0x35c0138a6d103e 0x6c0868141104a 0x2c406381270202))))) (q (q (q (q (w 0x373c22a885886bf 0x217442d886310be 0x151448844558202 0x15bc418863b8b5e) (w 0xfc41e58833105e 0x81464d468b8036 0x207c10182010336 0x200c2a2856f0b2e)) (q (w 0x1a2c46a88cd11b6 0xfcc1f883cb0d22 0x66c531468b8036 0x207c2ef82030f36) (w 0x234446f85970b5e 0x235c4648a491b4e 0x35c01384550d16 0xfc41e581010d22))) (q (q (w 0x20dc063801b07e6 0xef41dd847b0162 0x114c26084bd06d2 0x5d432883e508de) (w 0x1de2013c08b0036 0x5d401380b1883e 0x248a013c08b0036 0x191c01340d78162)) (q (w 0x6c045817501ae 0x35e1738144804f 0xfcc1e5835f135a 0x2e1c4f386510a7a) (w 0xf941f883eb1672 0x12f41dd847b077a 0x1de420f84c118d6 0x22c00d8175004e)))) (q (q (q (w 0x107c59c8b87106e 0xfac1f880270ef2 0x6c045817507ca 0xd7e5c6879c804f) (w 0x37a42b68e21103d 0x16bc3488a4f0bbe 0xd7e004835f1066 0x279c25e82c50776)) (q (w 0x15341f983cb0d22 0xfc441988310b5e 0x11be045801b02ea 0xcf41dd84610011) (w 0x11861c184608b2f 0x11bc211859706bd 0x1de41f983cb0d22 0x20cc41885af0a9a))) (q (q (w 0x118400d817507e2 0x24a21afc08b004e 0x15bc453863b171e 0xfc441983cb0d6e) (w 0x20e4045801b02ea 0x9c418883710d2 0x20bc1af815e88df 0x20dc434883908de)) (q (w 0x33142f1435f804e 0x1ebc37a8a0303d6 0x20d2237c6910f62 0x207c6f4846f0c0a) (w 0x24515806300fa 0xf2c0af8ba90b2e 0x5d41f8883307e6 0x9c7258c6d0036)))))) (q (q (q (q (q (w 0x150c04589230816 0x21a41af8be50a96 0x6c0ba83f1106e 0xd7e01388390116) (w 0x313c3c8446f8c8a 0x208c41a89f515ba 0x2b722cbc831192a 0x16bc34885451472)) (q (w 0x19e414184508d17 0x18ec345856d0c36 0x165c08382c5106a 0x130425e80f306d2) (w 0x1de41f888330796 0x22c0ba8c531072 0x20bc418801b06be 0xa746e6428388de))) (q (q (w 0x1c1c50182930bbe 0x182c3d887af019e 0x1a44414882304a6 0x207a2cbc5af192a) (w 0x18ee1028de91512 0x1cdc5328ba306e9 0x182c02482550d66 0x282c3ec8add0b3a)) (q (w 0xdd62d78a4f0f36 0x388c5ae858f0cf1 0x207c41283bd0f56 0x8146f4821f0c76) (w 0x1184004800b06ea 0x1e3441a85450b2e 0x20bc141840b0846 0xeb4255883108de)))) (q (q (q (w 0x20cc64a83eb0796 0xfcc3f3877907e2 0x22c0ba8c531072 0xa0e00d835f004e) (w 0xa0c5f286450a95 0x5d401383f106be 0x268a141c08b0036 0x6c0a08825019e)) (q (w 0xabc22e435f824e 0x43405684510c36 0x208c41a825306be 0x1de44198c951052) (w 0x261c41b83f30fce 0xa0c0ba83f10ba2 0x1304045801b004e 0x35e17880d686bf))) (q (q (w 0x17444c383f306be 0xfc4141802702b2 0x1114045801b02ea 0xfc43bc83e5170a) (w 0x22c00d828302ea 0x52c50c860a82b3 0x244c41a854304a6 0x3cc64a8823021a)) (q (w 0xaa449788fa86bf 0xb9c00488250c76 0x16b408e835f1752 0x31b4261840b0d1e) (w 0x564725892317e2 0x20dc2e88987024e 0x20cc64a83cb0d22 0x9c3f3877907e2))))) (q (q (q (q (w 0xa0c045817507e6 0x2a7422d41598036 0x130c205811d06be 0x2e1c725892318da) (w 0x9c141815919d2 0x5d41f883eb07ca 0x29fa013c01b0116 0x1eec4d9865113f2)) (q (w 0x11f424e82af0cd2 0x279400d8691137e 0x20dc30e8c951b36 0x2292045c027106a) (w 0x20cc30e8d9b0e5a 0x2c6441a882f0a8a 0x279400d808b0ca2 0x22e0138831106e))) (q (q (w 0x23d42ac8c0b00b9 0x1e6c3cf87730fb2 0x20bc2b785450bbe 0xfc441986510b5e) (w 0x1a44418808b0796 0x32546cd89e50036 0x9c41a88370c3a 0x5661be8a848117)) (q (w 0x262453f85c31509 0x5d64df849d02b2 0x6c0ac84730781 0x6c29c8d9b13ca) (w 0xa0e01388390116 0xd7e013865113c9 0x55c1baccc91045 0xef42d381b70402)))) (q (q (q (w 0x8146f4881f0b4a 0x280c2ef85e50b5a 0x199c3e187c10e0e 0x152c64a869119aa) (w 0xfcc1af882f0ade 0x20e430e808b0796 0xfc44198837106a 0x9c6cd801b0506)) (q (w 0x22e01389e50c8e 0x1b0a141c1910035 0x89c399815504e2 0xd1c41283310442) (w 0x7ec10285e50626 0x166c2d085b30336 0xc9c40f83c106d2 0x30240ab815d02c2))) (q (q (w 0x282c5018559163a 0x1ee43e087210ee6 0x20cc51a856f0f86 0x194441785450506) (w 0x14fc23e812719aa 0x27944b886910a72 0x32546cd83ad106a 0x20dc418801b0116)) (q (w 0x279400d8b17004e 0x35c4114271804e 0x1ee43ec805d04a6 0x1a445c2861b0cce) (w 0x261c66a83f3192a 0x20c404583e5150a 0x1944417856f106a 0xfc4419883713ca))))))) (q (q (q (q (q (q (w 0x9c6cd801b04e2 0x17601389e50c8e 0x14e424c849d17f1 0xb3a06bc01b162e) (w 0x15dc35f882304a6 0x16b40cd85df0f4e 0x20d434885a50b56 0x335409383cb192a)) (q (w 0x15bc2a58c6b130e 0x20cc41b835f105e 0x22c02e80d707e2 0x9c6cd801b13ca) (w 0x208c53c8cc884e3 0x177c3d385770e0e 0x1a4434785ad0b46 0xef40938c95106a))) (q (q (w 0xd7c417856f04e2 0x20cc4c3883719aa 0xf2c00d8c6b07e2 0x366c045805d01ae) (w 0x207a141c02713ca 0x57410283319516 0x380414a85e51046 0x1f0406387071406)) (q (w 0x1114333847b0f86 0xef41dd82830c36 0xd7c417856f04e2 0x20d4348883719aa) (w 0x20cc3bc83cb192a 0x17406b8c6b07e2 0x366c00d808b13ca 0x9c4f28647004e)))) (q (q (q (w 0x327202ec64d004f 0x49c00d8de9151a 0x2de2045c83319aa 0x35e4ce8bb518da) (w 0xa54138c0cf1051 0x66c0fd81570507 0x207c3838a0b0b3e 0x81404587c30f72)) (q (w 0x20cc2d7894d146a 0x20bc3ba8cd506d2 0x6c325853f01ae 0x20c464a899d004e) (w 0x11f402e8839106e 0x20bc1578a0e868f 0xf2c1f888330c96 0x9c00d847d068e))) (q (q (w 0x20dc4188c95133a 0x30a1a3c05d1072 0x114463980ad04fe 0x199c412861b0282) (w 0x1e7c39088f511f6 0x20bc2b785df0f4e 0x1f9c21084c10c96 0xfcc3bc812719aa)) (q (w 0x1a4429c853d0796 0x16bc41b80270202 0x26741a389bf1066 0x17441888390036) (w 0x30e18b8824815b 0x49c64a881f1462 0x2f44004427f8fce 0x9fc117807d028a))))) (q (q (q (q (w 0x2804493809100c6 0x14fc66a8b3d06aa 0x192c4178bb5106e 0x14e4013805d133a) (w 0x2b0a13fc01b015a 0x18c46388c73023a 0x28ea1a3c64b0842 0xd7e4198c951bd2)) (q (w 0x35fc34880891295 0x3c407782490182 0x33c4028acf0526 0x2471888291046) (w 0x5041af881f00fa 0x6c3f388fb104a 0x49c64a899d004e 0x1c1c368872100c6))) (q (q (w 0x28d43e08a030f86 0x226419856f19aa 0x1e44128b57103d 0x20cc49380890286) (w 0xc9413f834506aa 0x2ed44178e4f068e 0x11f40938cd50c96 0x9c08085390a7e)) (q (w 0x20c44ce801b015a 0x1de2044c05d106e 0x2241f883e50f06 0x6c056805d133a) (w 0x2260138643004e 0x392c4918d9301ad 0x6c044805d133a 0x19344f2405d804e)))) (q (q (q (w 0x2972013c02700ba 0x50c67d405d99aa 0x2092044c1ed104a 0x17d4102822f0626) (w 0x19fc0ae85ad103e 0x1c843b989b30ab2 0x199c3e187b90f76 0x13243488aeb0ada)) (q (w 0x2b641c8c95004e 0x2b44198cab1729 0x1874328882f0a8a 0x13b441c84c90d22) (w 0x2a142a081271062 0x297400d802709d6 0x2092056c05d106a 0x222060c67f11e6))) (q (q (w 0x1f5439086f50626 0x17bc10285ad0cfe 0x132400d86910bee 0x312a044c127004e) (w 0x199c23d87c3018e 0x574044856d06ae 0x6c2a08c950d22 0x8bc2d680c081af)) (q (w 0x1a442fb85ef040a 0x1eec4d986828183 0x3042b682498cce 0x132434880d7103e) (w 0x6c2a08127004e 0x30440f40d78c3a 0x199c2a8856d0112 0x1f3c3ec88f50c0a)))))) (q (q (q (q (q (w 0x16942d6867f0f92 0x1a4406b840b096a 0x49c27483250992 0x18742758a850a82) (w 0x9c00d84ed1072 0x20cc2b782488113 0x2b44328882f0112 0x20d426486910c3a)) (q (w 0x17405684ed1072 0x17652e801b004e 0x14cc24e847313b1 0x32240b840898036) (w 0x2092056c14300fe 0x162401080ad056e 0x12d41c18c1508f6 0xccc60c8ac1078e))) (q (q (w 0x196401384ef09da 0x13ac192801b0a82 0x30600d802709d2 0xda4157865908a9) (w 0x13a419283330782 0x13ac27687db0ca2 0x2240608ad10036 0x6c01384e90ca2)) (q (w 0x1624056408980ba 0x2b627784ed15d6 0x2364060c5af0d71 0x11ec0108a97015a) (w 0xda425a83831276 0x2b041e083c711a6 0x218447083250666 0x2a0c2a086470ca2)))) (q (q (q (w 0x13b426481010112 0x6c01384e909d6 0xf02044c05d08a6 0x35e02e8473091e) (w 0x2b601380ad0035 0x5140488a870be9 0xc9427784ed015a 0x6c01384e909d6)) (q (w 0x162432886470a82 0x842768ac1182a 0xccc25a847b078e 0xc9460c838301ae) (w 0x6c01384e909d6 0x16bc46340ad80ba 0x3b7c2d0859f0a8a 0x1f243e78a0b11ea))) (q (q (w 0x66c380851b0c3a 0x89c348818b03f6 0x66c667870082e3 0xd9c2b6818d03f6) (w 0x20e4113869102e2 0x13240a1807f0072 0x6c2a0802709da 0x5440a783048073)) (q (w 0x51404783670b1a 0xc942a084ef0072 0x6c27484eb09da 0xf1c010802706d2) (w 0x12d423d83c10706 0x13a419283330782 0x13b40448ad10fb6 0x1743238651015a))))) (q (q (q (q (w 0x9c00d84eb01ae 0x234c2a280c08073 0x237447088cb11b2 0xccc1e083690072) (w 0x194405687db064a 0x132402e8ad10c8e 0x6c27484eb09da 0x333201cc64d004e)) (q (w 0x20bc30e856f055e 0x20cc3238651106e 0x20d464a8839155e 0x13a427684c90d22) (w 0x1934013801b0072 0x15ac1238e5a8073 0x199c0af856d05be 0x23d42cf819b19aa))) (q (q (w 0x1f243e787071416 0x20cc2d7867f0faa 0x20c412c83690972 0xcd456083c10a9a) (w 0x1a4441b865710d2 0x20e464a84c90202 0xc944ce898b09da 0x6c01384e909d6)) (q (w 0x7cc03f405d8072 0x2ff42d580910113 0x38e41c0803510a6 0xc944c584ed182e) (w 0x2a944cb8a9d09d2 0x267401384eb00ba 0xf02047c01b0072 0x181c1b4828b1976)))) (q (q (q (w 0x1dcc50587d915ba 0x1514348867f0f92 0xda435c40ad8b5e 0x19e41ab80c18782) (w 0x151414e80ad0c36 0x340c26340d78b5e 0x282c56e8369161e 0x208c3e4840b08c2)) (q (w 0x1a44520867f120a 0x15144c58c950992 0x16bc322882f106a 0x2a744ce8be51062) (w 0x20e4047883300ba 0x9c00d84ed0072 0x57e0fd881e8203 0x55c0ae819b0632))) (q (q (w 0x2b542ae859d104a 0x1f2439087731416 0x15144cb81270faa 0x2f9441880d70b5e) (w 0x20bc0478833153a 0x20e44c588350c8a 0x13244ce8c9509da 0xc941ab8679064e)) (q (w 0x9c2758aa509d2 0x40430d80390036 0x2f944188d7300ba 0x1740478833153a) (w 0x267400d84ed1072 0x35e01384c90072 0x40612382710525 0x15142d780d70181))))))))) (q (q (q (q (q (q (q (q (w 0x23c4198be51062 0x20d454e8645105e 0x13b441c84c900ba 0x6c013899d1316) (w 0x22c389405d8072 0x27b43b9879b0a82 0x24450881f02ba 0x262c64a8327066e)) (q (w 0x13a42758325133a 0x20bc02e801b004e 0x1a12045c0391066 0x13b441c84c90d22) (w 0x1862047c01b004e 0x23d4333861b0202 0x1a443ea87cf0e0e 0x20dc66a805d192a))) (q (q (w 0x68c41140c18072 0x207c12f88e901af 0x8cc117827102aa 0x18c418882f192a) (w 0x186c30c824719b6 0x23c2d685f50d06 0x30441c84c90b12 0x282425a86910ada)) (q (w 0x262c2768aeb06ae 0x6c27484eb064a 0x15240138039133a 0x552080c05d0c96) (w 0x1f4112800904c2 0x4044128a31103e 0x1f9c341861b0c32 0x23c2d685f50122)))) (q (q (q (w 0x282425a83830182 0x15b41ab858900c6 0x29445758cdb024e 0x20e464a84c90d22) (w 0xc944ce898b09da 0x6c01384e909d6 0xe4417883719aa 0x23e02e864b0a92)) (q (w 0x10a4060c0c11ae5 0xc9426483550116 0x15bc2a484e909d6 0x20dc02e864b105e) (w 0x20c404788330b5e 0x9c00d84ed1072 0xf0425a80c08117 0x23c419856f0116))) (q (q (w 0x20e426488310a92 0x2674013898b09da 0x192c41788370036 0x16aa045c03900ba) (w 0x2092044cbfd0112 0x2bc403f822f0e32 0x2440448611098e 0x2e644a785ad040a)) (q (w 0x335427688390992 0xd5c4298035106e 0x13a427583251582 0x22c1c08be9132e) (w 0x9c4c5805d0c96 0x22600d8039133a 0x1dcc3dc89f11051 0x1f6c2b785430aae))))) (q (q (q (q (w 0x2b0419380891066 0x3354325882f0116 0x262c27684eb106e 0x6c01c899d004e) (w 0x12d41e1403980ba 0x17432180388113 0x26241d08b448073 0x9c00d83f1087a)) (q (w 0x17601c8d9b13ca 0x2632045c9091c01 0x174608808f8666 0x366c013801b07e2) (w 0x17601c89e50ca2 0x18745ca80ad1995 0x366c01384c90d22 0x2b62b78039192a))) (q (q (w 0x20e44c684ff1839 0x2794013801b015a 0x2b601c88311b36 0x93441c861d1d99) (w 0x2b41e583e50a6a 0x20c402e88330ade 0x366c01384c90036 0x19444178835106e)) (q (w 0x30a02ec03913ca 0x15b42fb82050626 0x1f3c39088f50cce 0x16b430e867f0faa) (w 0x1a444c68b971072 0x49c1f880270992 0x2f3c542895919aa 0x6c6cd89e515a2)))) (q (q (q (w 0x48469c40ad8072 0x6c5428959004e 0x30601c8d9b13ca 0x2a040f98091186d) (w 0xccc1e380c11cfa 0x2a144ac80ad0642 0x366c00d83f1179e 0xe44f28ad1106a)) (q (w 0x187466a8ccc815b 0x6c348898d1072 0x20cc2b780270992 0x50451788248183) (w 0x132441c8d390c3a 0x150466a8127004e 0xe400d89e5093a 0x40617388228187))) (q (q (w 0x57449a8cc9104a 0x5c63838721192a 0x380430480c71429 0xe464a89e504a6) (w 0x93634685a68493 0x9244118259836e 0x1c1c3ec8171103e 0x1a4433387c30f72)) (q (w 0x926013856f106a 0x7b449a8c9d1bd1 0x1c0c4cf89950e2e 0x2014707811884c3) (w 0x25bc70080df1056 0xb3c388870d0da6 0x140c264824d0336 0x94c09380c3004e)))))) (q (q (q (q (q (w 0x20cc3e18a35192a 0x30424e854119aa 0x20d4568805d015a 0x194441788370036) (w 0xb5206fc03913ca 0x934415819b1c1e 0x208c12980df0d7e 0x3040618503192a)) (q (w 0x1740568651105e 0x20dc41a89e515a2 0x37e013801b0072 0x15642ff82610521) (w 0x6c0ae81710efa 0x4660938833192a 0x37c08c8259103d 0x335403180c30492))) (q (q (w 0xccc2a083c7024e 0x9c00d80c1093a 0x15bc56888351b36 0x20bc02e80ad1066) (w 0xe441b89e50ca2 0x208c0ae8c9e8183 0x1f0c3838e01052a 0x169c06382af0cce)) (q (w 0x2c7c1dd85ad08f6 0x110c41c8b6d0c3a 0x14d42988779130e 0x20cc2b780c10796) (w 0x1944417805d015a 0x6c348883515a2 0x366c4f280270992 0x193401c8837192a)))) (q (q (q (w 0x2794323803913ca 0x109452d401b8072 0x9e24c8bf9150a 0xe6191842115a5) (w 0x17609581350fc9 0x182056c1350ff9 0x25e04b809d03ae 0x3bc07880bf0065)) (q (w 0x2fe2d7859e8067 0x17bc0c981cd12a5 0x319a060c5f50b4e 0xe7c1c540c3836a) (w 0x3be522831a81bf 0x241a078c3a70b49 0x2a5c42741198036 0x1a7434a88da82e3))) (q (q (w 0x9266c285f483af 0x2362126c01b1d71 0x20c212cc6950d2e 0x98641588270f6e) (w 0x257c13fc01b126d 0xd1e77e882c8527 0x1e8a1afc01b1685 0x3f461d43bb8036)) (q (w 0x10f61b784258036 0x34ea221c01b1591 0x57437844558472 0x17140aa445d8036) (w 0x17dc2fa858708c3 0x123e1d287c488df 0xe961d283a914fd 0x20ca25ac3ff0a81))))) (q (q (q (q (w 0x50473c45779a7e 0x75e0eb88e08b2f 0x22f22e8c01b1219 0x89c69d45ff9cbe) (w 0x18c61b78adc8c13 0x18ee43d86a11135 0x1a0e45a86a110fd 0x1a2e4eb8e1b110d)) (q (w 0x239c440812b1021 0x1ade423882c8d23 0x20ca35cc5c11735 0xc32360c82707aa) (w 0x1a9c44346c38426 0x68c16a46cb8d46 0x224c34f889a85ab 0x20dc34e88328da3))) (q (q (w 0x29d434f88ba8de3 0x1bfe166881f0346 0xc4a25ac1430969 0x8dc69d47018392) (w 0x209409588048e33 0x75e12c81d68e3b 0x9663fc815d0fd5 0x1cb644986991139)) (q (w 0x20e441886311065 0x17fe2ff88c28e67 0x270a39bc1b50011 0x21723b9c3a90742) (w 0x230a3bac8c702ba 0x1f723c8cee31a3a 0x6c5a6479d8036 0x1e8e24689828f3f)))) (q (q (q (w 0x20c23d2c01b1595 0x1c243cc455f8abe 0x6c23347099086 0x14b600d852c88cf) (w 0x12c2294c01b0a51 0x6c25744b18036 0x12b600d84ac895f 0x1492295c01b0a55)) (q (w 0x6c23545258036 0x11b600d846c88d7 0x12ca234c01b08d1 0x6c4a044b38036) (w 0xed600d83b48f33 0xeca1dbc01b076d 0x6c1dc43b38036 0x1af600d86bc8773))) (q (q (w 0x2c223d3c01b158d 0x6c58547a98036 0x1eee00d890a8f63 0x2be2349c01b0d25) (w 0x6c3ef47bd8036 0x1f0e00d8b9e8f83 0x2da23e2c01b160d 0x6c31547cf8036)) (q (w 0x1b5e00d86d68c57 0x287a1bcc01b06f1 0x6c48747d98036 0x1f7e00d8d4c8fbb) (w 0x281a421c01b18b1 0x6c48d48478036 0x217e00d8bd290a7 0x25f2434c01b1201))))))) (q (q (q (q (q (q (w 0x6c3eb48a18036 0x229600d891e8faf 0x37aa3e6c01b0f99 0x6c70f48a78036) (w 0x234600d8e0a9193 0x385a46ec01b1c0d 0x6c2cc48e78036 0x23a600d8e708b33)) (q (w 0x39923d0c01b0f41 0x6c74648f38036 0x240600d8cc691f7 0x25b2482c01b1355) (w 0x6c75d49078036 0x242e00d8afa9213 0x3a2a486c01b1dd9 0x6c385490f8036))) (q (q (w 0x9e600d82788e17 0x82a488c01b148d 0x6c682420b8036 0x247600d891c9237) (w 0x19248fc01b15fd 0x6c55940658036 0xf6e00d83da9253 0x30b2496c01b1ddd)) (q (w 0x6c3b3492f8036 0x24de00d8b5e8ecf 0x237a00dc01b12e9 0x1a8c34c88d710ea) (w 0x1f4c1d18b649277 0x31124a0c3f10bea 0xf943e985390746 0x1a5c46f898d170e)))) (q (q (q (w 0x26fa4a5c64711ae 0x30541c686710742 0x21d41f887d316c6 0x191c49d88bf1296) (w 0x252e33b8aa49277 0x237c1f8898d137e 0x1a9434d88bf11ae 0x235e49d88890d4e)) (q (w 0x207a46fcb410fa5 0x18c034893b83fe 0x254e0fa881e929b 0x11aa4adc45502a9) (w 0x9c4410496d8ea2 0x171474385f492e3 0x20e434d882492e7 0x25f67518a3292eb))) (q (q (w 0x18c6af81571d41 0x258c48c8a330ab6 0x20d22adc32b0796 0x2b642fc499d8c86) (w 0x1d4a4cfc14f031e 0x2084236815d1896 0x209a4d1c82f0d8e 0x11ac3a789630772)) (q (w 0x275e5548e609357 0x276623686031d49 0x279618b8e391551 0xa5c41486c713b1) (w 0x1cf438389a70eee 0x209c0ae83b50e86 0x25c4322882119f6 0xda441786490c8e))))) (q (q (q (q (w 0x161c33c8445097a 0x276617181550c8a 0x156c195874f08d9 0x102c413882f13cf) (w 0x17c456989f18ada 0xc0c0e781dd1a0e 0x2a7443a89d91052 0x191c4b883170c8a)) (q (w 0x14e41e583230c92 0x5040a189e5063a 0x27c441449d9933a 0x18e4142867908a2) (w 0x25c418b864513b2 0x14e418e86490c8e 0x2e240a549d993ca 0x11b441088230816))) (q (q (w 0x1d0c39e86bf134e 0x279a39ec32b1466 0x19e4228856d0816 0x1eac0aa8639050a) (w 0x20a4539873d00c6 0xf2c18e814110ea 0x14e44ec881f105e 0xc5c323897113ca)) (q (w 0x18e64ce86490c8a 0x2a2c5d481690101 0x32242c38d671a82 0x209a39ec87505c6) (w 0x276440f873d0c72 0x26fc4f283170286 0x17b433c463993ca 0xc6c73085410c7e)))) (q (q (q (w 0x18e64ce85fb0c72 0x2a9239ec4a513ad 0x14dc29985ef1322 0x17ec31c86710e7a) (w 0x268a31cc647133a 0x2d742e28ad30816 0x17c44b8829d0c8a 0x17dc29a83f71bde)) (q (w 0x192441486730632 0x8c0bd473d8c8e 0x7d60fa874383fe 0x2d6c0fa873d103d) (w 0x191432483190be2 0x18e433982c10586 0x39844b38aa883eb 0x7d631c867503ea))) (q (q (w 0x5ec6ad80810401 0x73c6448e0c8c73 0x19140bd802303fe 0x70a339c8751ace) (w 0x356c0fd81cf1912 0x19ce43a8d670ce6 0x1cf61fb85e71659 0x268e16989771085)) (q (w 0x20ac4028e0f0826 0x1cf429c84c91046 0x267432386711052 0x168c3e949d78336) (w 0x19e24c9c3f11326 0x264c4eb89d998de 0x50418182870c8e 0x152c71c88750636)))))) (q (q (q (q (q (w 0x7d433981b70c8a 0x34b24c9c99d0bf6 0x320c5398def14f6 0x7ec0ff802302f6) (w 0x2d7418d89930282 0x19cc322854b10ea 0x264e4ce85fb03ea 0x275e0fd8e5503fd)) (q (w 0x264c2e281b10be2 0x2482339c6450ce6 0x210c3ae86bf0296 0x208c2098e0f09ae) (w 0x21d441588051072 0x24860fa8141133a 0x20a24c9c64912e1 0x20a2490c6471242))) (q (q (w 0x1af40f749e58c8e 0x208441786c702ba 0x244c00388b68d7b 0xf2c35e819b18f2) (w 0x359c6f785f719f6 0xc5c17081550b0e 0x19240fa88750286 0x2a744ce85fb1242)) (q (w 0x20a449082e30c8a 0x19ca35ec81f0c8e 0x19ce32486bd045e 0x1af641c86971065) (w 0xc4e18989610a59 0xf1a45bc3f71d9d 0x39a42a0496180e6 0x35ca4f8cbbd13cf)))) (q (q (q (w 0x2ac39249f98992 0x173464540ab886e 0x12141498524886f 0x1f2437c42938d3e) (w 0x1a6c34981190e42 0x1be64d987bc8a4b 0x23ba392c0071b21 0x282e40f8a07836e)) (q (w 0x1f1201ec3630079 0x1a8449b43638346 0x283e1cf8d18941b 0x2b0250cc4950a51) (w 0x24c250ec35b06aa 0x30c443f4a1f82de 0xb2e14082ca9463 0x368a51ac16f1d4d))) (q (q (w 0x2d45144a379d4e 0x371c16f4a398212 0x10ac06280bc9477 0x10ae20987a4818b) (w 0xfdc41e85831679 0x2f62520c31f0646 0xf2c1d94a459d22 0x292620984b2948f)) (q (w 0x20da526cc511985 0x8ac40f4a51825e 0x29760f98bd694b7 0x11b2531c3a10711) (w 0x7b440f42ff85fe 0x26402681de94cb 0x8c46de404d878a 0x29b604881448133))))) (q (q (q (q (w 0x220253cc1d502a9 0x1b2e36588bd0d4a 0x221444486cd109d 0x1b3442b4a7d9106) (w 0x1b3645c88bb117e 0x1b3636686a714f9 0x169a53ece2f12e9 0x170452286b914ba)) (q (w 0x263419983c71822 0x26fc27684fb09fe 0x278434583f10322 0x25d456886510c8e) (w 0x256428181448d73 0x25d434589e1137e 0x21dc350886494bb 0xe343f981c09507))) (q (q (w 0x26143f9c1cd160a 0x26164ba84fb09fe 0x63c543c28102a9 0x17b428e86350cf2) (w 0xe8446f4a89839a 0x2a243f9831f0b96 0x237e4ba89850d96 0x172c2f7866d1795)) (q (w 0x25d429c87f30d96 0x261654489748cdb 0x358c0c787350cf1 0x9141f583e503e6) (w 0x19b44c286cb0482 0x1ae44ba81cd11be 0x13ec5c341cd94ba 0x1b2c1f583e5064a)))) (q (q (q (w 0x3f44d1424192ea 0x1a9c45f88110826 0xc03d8d8e87cb 0x29f20dfc1bf0386) (w 0x25d2336c5f10b0e 0x90432c81cf14a2 0x1a9c441424194ba 0xe343e947359172)) (q (w 0x17dc58285cb0b0a 0x18ba46fcadf0bea 0x25d436585390a06 0x29740e6824111be) (w 0x2d1a0e6c9750d72 0x1a94419424199c6 0x390a46fc8250c5f 0x269c06e49a382a2))) (q (q (w 0xda420984ad0eb2 0x190c42785a51112 0x26344408649153a 0x25d42e08a930992) (w 0xc945a08b248eb3 0x1d6431a8a7d8a3a 0x17046b8887d10fe 0x35c453e475992ea)) (q (w 0x3044c2866c94fb 0x16941b4842512f6 0x2634408897f153a 0x18d454984c90a0a) (w 0x1a9c6b8819b14fa 0x170435c8a5d0eb2 0x3060e6897511be 0x19e40c7828114f1)))))))) (q (q (q (q (q (w 0x1a9c44241cd8bda 0x3f476547599176 0xf94427880904a6 0x15144eb881f0346) (w 0x192432188d70826 0x13243ac873512fe 0x137c34789750a0a 0x19b44bd85f10d72)) (q (w 0x191406089750c6a 0xf9c1928635039a 0xfc452e83ed12ea 0x4c42688526839b) (w 0xf964408809109e 0xc2c0ae80cf1349 0x1a9c09d8cb71536 0x1b344bd82f107ca))) (q (q (w 0xa040aa8d13103e 0x19e432488d7053a 0x7342e685e70c86 0xf2c2eb80c10cb2) (w 0x18d44bf86b909be 0xf9c19286450e6a 0xfc44ba8a5d07da 0xc2e3a181fa839b)) (q (w 0x25d40e68a9d1501 0x17da0e6c0c114ba 0x2d9a1f2c587031e 0x2b7c2fb85cb0b0a) (w 0x2a1a282ce7d0bea 0x319a293c975086e 0x191419b864914da 0x17342e0823f168e)))) (q (q (q (w 0x140c27f898d1ae2 0xf944b489bf12b2 0x29740e685050182 0x19e2336c9750d72) (w 0x1b364ba85e90d12 0x25d40bb843702a9 0x2a041c683a10e87 0x1f4c2a5858716c6)) (q (w 0x1b346b88b410bde 0x734282866d0c86 0x30452e86b912ea 0xc02060c8250c5e) (w 0x47400481bd1346 0x130c63685ab08b6 0x2e2c78483810b92 0x14f472783eb170e))) (q (q (w 0x25d436584ed0a72 0x1ae40608a9d0c8a 0x31544b441cd94ba 0x3064ba80c1039a) (w 0x73645f86a71111 0x172634584a50d95 0xd6c317c1450a7d 0x19b6060897509da)) (q (w 0x1b3646986a11109 0x207c3c482f11505 0x1e26031820512ea 0x1b343c4822b147d) (w 0x249c50084a50cda 0xd5456085ad0642 0xd842f785cd06d2 0x3042e4897506b6))))) (q (q (q (w 0xf94293435b92d2 0xd6c5d643e593c2 0xc841aa85c919da 0x25a21adc0c112ea) (w 0xd6c1bd83250946 0x2df429f45278182 0x149c4f083f10b93 0xc942208c931362)) (q (w 0x25d41ad80c106f6 0x1a2c55286ca8a4f 0x149e060837b0a4e 0x128c26187790b91) (w 0x30434586cb09da 0x10ba2e4c52712ea 0x2a8463684411576 0xd6c06086b91362))) (q (q (w 0x19b62e4852712ea 0x13b458a8bb51619 0x172433689e107e2 0xc92293c9750a4e) (w 0xfc425187d3116e 0x19b600987b48b93 0xd6c4e985c912d1 0x17264ba86b90182)) (q (w 0x128c5f481130d95 0x30436586b906b6 0x1a2c32285c90d16 0x128c36545c98b92) (w 0xdf460d83250d16 0x17241ad80c112ea 0xf13 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,216055242899462),(11,130868802688602808906743815),(12,72846488431829688939323532),(13,316941969902793790644325793824),(19,626472621950201671078523887816),(23,788221204657979531),(25,46524764912514075155380630838503981073),(26,1058466322915647630),(28,8966171583096624423118),(30,119308287025286),(38,586846450401634976841080094856),(45,15717511525130361974661126),(46,85771571175457),(47,544755278406032920444406988938),(50,136352395354240),(56,1085463728873414795),(68,66801232157986431163744398),(69,13909362977973501091862),(71,9335065932723656450247),(75,515044717463179285298995609736),(76,72845455409657410814574728),(82,1378133375638200343),(84,34456525915544701768908806),(85,28110587807869520008265734),(86,1080943082922844193),(88,8302021239699354034383),(95,13356005721448724906026),(96,972891331851583617),(97,69520134529876093897367686),(98,40213568967689717743704510118698860691),(100,1062978719843835950),(102,614088989948012807706455433376),(107,102261762416683),(109,14362787991),(110,1540284404713799735),(111,1053957225595887754),(114,100949475365900790123339790),(115,8302021240799134081227),(118,139104395591853),(119,623996740321928747607938826396),(120,1058470171273437386),(128,16980123706),(135,119857237680263),(136,119859250954395),(137,1013426478418354376),(140,3383424),(141,47189460052425859838996917693020610586),(150,76171477306278366437310632),(151,139104932995244),(152,85771571437601),(157,123154966519841),(165,1414193508872806426),(166,222104838832168),(169,8855301946026721869968),(172,8670983143871089336523),(175,96768433111086),(177,16322417233370934451429382),(184,1116998272918487097),(186,614091105937163543278098448591),(187,139104060407989),(191,891425031574052344718489616454),(200,76473450457220447221768399),(211,13355924648406880313355),(213,32038452888361113923944458),(215,7121253956603356496011),(223,70730646913613845308473515),(228,136351656190009),(230,1089994268011929714),(235,138555110064257),(239,130302598029450),(250,1121528813467689153),(252,788223404620783751),(261,846820508149126327687409426454),(262,1819489987075645487),(288,5132029055486026288220689879654604),(289,8634112159971199967296),(292,72846414644858892733243558),(294,1116992771736477728),(296,11437247068317056942099),(299,1139534415481405600),(300,8486322008206566809616),(301,932341341543014539),(304,8634058124473125273682),(306,1094477526070542490),(308,102266796662930),(312,14361747479),(314,921139219441970303187357958226),(315,1058448728716075162),(316,2596455474971368998528150712025120),(317,15975402816179129434141),(319,3506304),(321,1396233535987572774),(326,1085473625417711761),(329,544988887400505424),(345,500937519657846347408922769385158903341104),(348,139101174399144),(354,990912328639144083),(356,136351858475181),(357,136352328261800),(362,11585037195888675905562),(377,59485062437019035034756677438475403335),(383,1364638521352568854),(389,8486322025807343861928),(393,316941969755170285812619542560),(398,1085491220020134100),(404,100949475365906288218857486),(408,1058448728581586990),(419,15033565217),(423,13208332681419164295238),(428,569517102945257209550647640198),(429,932355636670365825),(431,68723839205408),(433,4722848400468722704410),(438,109411771653779054783848495),(442,11437819058456290058278),(443,32039633624114613744893962),(444,6774587278111916776881606179225670),(461,1116961433574924320),(466,9150670554528803823816),(469,1080969473349263407),(473,1504246261309063238),(474,1504246261309063182),(475,1504246261309030414),(476,1504245711217672206),(477,2842752),(488,12987052816778052313120),(493,9150666050926625685601),(498,8892339564206630576257),(509,132505379938449),(515,914332989407846546),(518,15680196381248863199246),(522,34759827421229969580310534),(524,3984978645767281827866),(525,34457559077345613054541842),(526,56831271426894235342291427456484769871),(530,3394610777814538207261),(533,4722884447410435317786),(534,9003105606939358675099),(536,133055739748507),(539,139104395853997),(542,32342160285471893740666909),(545,576514084792107040),(554,1121528811319795872),(557,8670987648569691299995),(558,4722830383870988599310),(560,1085497818096238760),(561,1761382),(563,1540279456911474758),(564,1540279456911474710),(565,1540279456911376406),(566,1540278906820018198),(567,9187564045424129376432),(583,132505983885488),(589,136903762043084),(592,14832836817),(595,1008925627905581256),(598,1558296054712647754),(599,1558296054712647706),(600,1558296054712582170),(601,1558295504352788506),(602,1013428676904624273),(603,792729753027223687),(610,990912328102002771),(621,1837521980522823709),(623,1008923977161121878),(625,114852675792889122365546525),(627,29017651170518961222123548),(635,121510733349021),(638,9187564039927443488925),(642,626472924402985975673557475504),(643,37480832969660159670714408),(645,213856219643910),(646,68727262158939),(647,58491143595836943550005854831098126368),(648,14020088509751603503133),(649,12618090910408166268998),(650,12765628834750780792858),(651,7505115550093248009750285254524978),(653,1711436585998639196),(654,132505379938511),(655,9298217479472999424154),(658,4612231016110881308737),(659,986402130733695105),(660,12987084341976316444704),(661,12987084341976316379168),(662,12987084341976047943712),(663,133053122240658),(685,8620620836660684368506500779008079),(687,128657490829387),(689,1049465718582927530),(690,128106460790951),(699,131957099831405),(703,136905372786861),(715,1121520016233603229),(716,7708172342585058639872490431930394),(733,37783101318056363772248104),(734,37480722275694266527842348),(740,932356186426179713),(744,576514084792041504),(746,9298240006267967209642),(766,71031291808897980798419078),(767,9298240005718076661856),(772,1121502421832769696),(785,1693419988130209847),(787,1117015863359905820),(789,1504253408134668358),(790,921139219441970303187357696050),(791,8302025739449415205008),(792,109412398870107956041179215),(795,1103505066894467201),(796,569514684466392652439331405958),(797,1117005970171502670),(798,136355885244596),(799,16443654365),(800,16645005533),(822,1679881695215632394),(825,1121528813467476129),(827,76473745654662473696542925),(833,1117012567241269338),(837,136355549544577),(840,123158188490785),(841,3539072),(852,8486466158039661658246),(853,3416427),(854,17531343052985563827470346),(855,3416435),(856,222652312666118),(857,224851335921670),(858,224853617901608),(859,15033958433),(860,968387732224213121),(861,1914089222441615402),(862,16913399937),(863,3547451),(864,131955220553809),(865,11806492730053185962031),(867,126457662332999),(868,3481873),(869,131956429291649),(870,1117021363334291562),(871,3514649),(872,1117015866715676750),(873,3514653),(874,36574175471422335386771488),(875,4612172460518826835997),(876,220455571390504),(877,216059672625224),(878,3187043),(879,3186987),(880,990912328437547147),(882,218258695880776),(884,17531121683048928624328710),(885,13208332681418425950255),(888,16644964481),(889,1878064270491967514),(890,3547439),(891,3186995),(892,3121280),(893,1139543209829392544),(894,1062225701984066208323351543830),(895,74962034901235487602073643),(896,96723215973956399202172960),(899,3547447),(900,37783396492986988307562525),(901,576523978181894170),(905,13577348635934797389872),(906,6899915548466227757198),(908,1121502421430042769),(910,12886179873),(912,3547457),(913,1441220604597829680),(914,96768768565387),(915,911181903773496907051444265040),(916,563003285842886688),(917,1824024375511933004),(918,1135030265225158734),(919,224306009833544),(920,138555109056627),(921,109417084915129649931706447),(922,1035951072483483750),(923,842269349062525062),(924,3383631),(925,2744635),(926,596758131924656327539518218446),(927,4722848418062922276878),(928,7674777888649368436870),(929,72846488485890478801485953),(930,139104060383445),(931,130305953980587),(932,2892119),(934,623996742093032377854448730280),(936,3514711),(938,3383643),(939,3416411),(940,1053965470992965738),(941,3514715),(943,86319984803898),(944,100949254004974105169363023),(946,123155772473377),(947,4442347877523953975019148354519062),(948,85768417058849),(949,623996742093032377856596467912),(951,623996742093032377856596476104),(952,37783396502000237560561704),(953,1058467422225785007),(954,8855473083357954695207),(955,3449191),(956,123709286916303),(959,11142315338119445266446),(961,76473524289237686672859340),(963,3481963),(964,1058459724771623041),(966,1103514963975757970),(967,2974031),(968,138554573062273),(971,132503232192657),(972,1020099166546597742856454406176),(974,3440768),(975,544971292731113504),(976,563012083009585200),(977,299610809242050439560963653672),(978,576511335945879578),(979,563016481593032760),(980,576491542320398358),(981,11745468558),(982,35063092006408789468790858),(984,576527278595825714),(987,4722848418613416312911),(989,576527280542253112),(990,3408000),(991,1040449725315760270),(992,3473536),(993,123624987840968476690931730),(994,576493191252230170),(995,594281947880267333963476230187),(997,76170370064718250629636177),(998,576529479565672540),(999,7708172398800220013494626989596701),(1000,138554573168849),(1001,8486466158589753508040),(1003,70373106647072),(1004,66526963793985),(1005,76171182131347190535807180),(1006,576514084523606048),(1007,562985691509047338),(1008,38689869442725882091987023),(1009,1053958323832209555),(1012,864786795631353905),(1016,1080977169931051089),(1017,70730204164734479723012267),(1023,71335294263840300300902575),(1024,940872213068905544127873450024),(1031,9298167934925336166493),(1036,1058470170803527819),(1053,842273747645841542),(1054,8892389116998885998797),(1055,1499222),(1056,106114751733806),(1057,12765561280206010277917),(1058,8670811988390934077609),(1059,563012083009781840),(1060,11142887365099632590862),(1061,10470162465),(1065,4722884455657577693222),(1071,576524531696156754),(1076,4464621029226963206161),(1082,139104932995265),(1095,16644751449),(1104,53330676473904),(1105,172634801659954),(1106,544999334170386520),(1107,68727597850716),(1115,9335174030110903509197),(1124,4612194984014454849553),(1128,544988887132012576),(1134,544988887400448032),(1135,16107700353),(1137,113813011112078),(1138,1612398074985767010),(1139,28455182449),(1140,576519580135342127),(1141,2941231),(1142,9150621011627119288416),(1143,96218677321870),(1144,783720353071489158),(1145,4722803382066648186909),(1146,3449209),(1147,3088705),(1148,8633913992795529773222),(1149,4722884455657577725994),(1150,13577312604388730871887),(1151,1414189110826254383),(1152,576487143736950822),(1153,1085481323139809415),(1154,4722830383871055749134),(1155,255041945181199821217651351566),(1156,4722803382066446860314),(1157,70372703944730),(1158,871584748658430967627746344992),(1159,62126769430560),(1160,4722911480553876947000),(1161,129207784136843),(1162,8855473062466563088465),(1163,131951059804241),(1164,3481959),(1165,106390195055573522660458525),(1166,576527279736946744),(1167,4722929486155286315037),(1168,9187564039925564653729),(1169,1058466873409683663),(1170,119311240405195),(1171,977397681265098894),(1172,9150620989088137683041),(1173,116562259992721),(1174,4722875442959758254112),(1175,316949224232501751111798423584),(1176,1058448728514674830),(1177,11142297321521979711530),(1178,11806425149669892284448),(1179,70373106712608),(1180,129204092354606),(1181,96768432914478),(1182,70729023460506727251017897),(1183,76171182131347190535807123),(1184,4888640139939974774716667598012592),(1185,1094477525801844870),(1186,1013423728900579470),(1187,11437526296992653131814),(1188,122115527869590047027462184),(1189,76473745654665222677012688),(1190,792726998207307791),(1191,72846340956976084891861126),(1192,1062978716488294539),(1193,1085473624478236718),(1194,1139543212648366288),(1195,1013430323420307610),(1196,1085491219751624864),(1197,9187564022332506079392),(1198,10537107520),(1199,3514721),(1200,936862535235281035),(1201,3481935),(1202,1085473625350676640),(1203,1085491219751575712),(1204,15033958529),(1205,3514703),(1206,1932092624492609558),(1207,3449143),(1208,14362787863),(1209,1085496716772851885),(1210,16913006721),(1211,2842939),(1212,3416379),(1213,1008911882130563130),(1214,100949106358957873603944487),(1215,1008926176184377434),(1216,102814874558598),(1217,3099395317540793450536),(1219,1139534415280070816),(1220,1040449725382910154),(1221,1013431426891784399),(1222,139103322218696),(1223,1139531116141191322),(1224,8929291605748087439565),(1225,16711860247),(1226,3481903),(1227,1013430327178813600),(1228,1396217593001721878),(1229,35063091988392191936053318),(1230,2039922),(1231,623994626214584623076549796009),(1232,4464634531777360625696),(1235,3449175),(1236,626472622208433566263493066932),(1237,62262926728964229587714062),(1238,990912328639144093),(1239,2810191),(1240,139103053766856),(1241,3416445),(1242,9150593972441799458873),(1243,869293696008708268),(1244,106114953126063),(1245,119857236893723),(1246,213310893555784),(1247,1085491220020134095),(1248,9150666047630171045977),(1249,1062978718233223343),(1250,1058466323049865370),(1251,1080959577744744497),(1252,2176963526167573512214),(1253,1139543211977187537),(1254,284757342233196325944452268058),(1255,16912490617),(1256,1013431426219999344),(1257,16644571265),(1258,1117010363989803073),(1259,8597218666330316988586),(1260,75264635367615354770301112),(1261,138555109933185),(1262,16644833409),(1263,136355549806721),(1264,136354475802753),(1265,1013423729370775712),(1266,2039894),(1267,8892344074954157195424),(1268,1040432130981970062),(1269,8892344067255361183910),(1270,13208413754460270542886),(1271,13208949687213974143014),(1272,8892344071655622312096),(1273,128650578813027),(1274,133056611278947),(1275,8634085096041432768608),(1276,1711489362825191531),(1277,932347939015483531),(1278,9150670557827942449320),(1279,869295345141883022),(1280,132505715417264),(1281,3481969),(1282,9298172442926029996188),(1283,1058448728514699406),(1284,1085491219147604166),(1285,1058448728111824942),(1286,66524816015392),(1287,981899631356141706),(1288,1040445877024571527),(1289,96718788228417968880746513),(1290,972895730300797011),(1291,3449203),(1292,12987084355170791555104),(1293,8634058125027579117706),(1294,1058466323519627465),(1295,8670811988390866698375),(1296,3039553),(1297,9298244509318241452204),(1298,76171219020309195453202601),(1299,968388282986643591),(1300,8634062630277010899082),(1301,1058466322848465038),(1302,7084382987553988771984),(1303,4612208486566060294176),(1304,846816880412436791966988501014),(1305,12322888959833724805134),(1306,932345739925078151),(1307,7637740269920173834383),(1308,70730241049204429214081162),(1309,6899906536868590977178),(1310,72846488503903778604712080),(1311,139099765014685),(1312,76473708761182573151494313),(1313,1094495120404332698),(1314,76473450479738445022986409),(1315,1504317179809054790),(1316,12765664862997775466522),(1317,76472638732920062094139546),(1318,35063091929836598069747738),(1319,13577366650333239574576),(1320,139104395559032),(1321,8633918497494601515146),(1322,17833685210871661313736710),(1323,1918659564040838266886),(1324,32340684347767820887670790),(1325,132503030800430),(1327,9150639008432972570679),(1328,121510599155912),(1329,995415378242396298),(1330,1360182748199043086),(1331,936862533691826311),(1332,13651153631026661179442),(1333,4243016879570600378390),(1335,968388282987135177),(1336,3947868971642804027406),(1337,138550948733084),(1338,9150639005139001606187),(1339,93469629595694),(1341,129207784038539),(1343,9150670557827942711496),(1344,1139543212648317098),(1345,1116998273187455034),(1346,123709622509772),(1347,12416549032),(1349,1058448728581857422),(1351,1058460275534078091),(1352,2176968032516785356826),(1353,1139544862318485724),(1354,105561236906039),(1356,1085497267669557424),(1358,2040035),(1359,1859767),(1360,1139531116342493384),(1361,986406529451647123),(1362,136904298930380),(1363,995414828620832910),(1364,123709890977992),(1365,106115020226720),(1366,113643749973274493660618808),(1367,132506252378321),(1368,123709555318944),(1370,106115221528736),(1371,123709823721632),(1372,9335169527061367455961),(1374,13355929156955920621615),(1376,1058466322915647686),(1378,1013430876196315281),(1382,8486488679886492393677),(1384,1859799),(1385,8634067138824709456076),(1386,1441220604597829664),(1387,8855450584058294812829),(1388,1135037413930541228),(1389,138553095626845),(1390,13356005721448725102666),(1392,10469777441),(1393,264946674716486426867945562182),(1394,132502963167313),(1395,132505110650929),(1396,931027632500442595834974445600),(1397,9298244509318241820880),(1398,12765709902292852490266),(1399,7674777888649368625296),(1401,32947139645564275264667654),(1403,1035925232752582790),(1406,1058470171944280203),(1408,8670987639222433071242),(1409,1139543212782157992),(1415,114363102478471),(1416,106113609965617),(1417,8670983144970064019631),(1418,1085491219147604103),(1421,130307229155533),(1422,13208413754460270772294),(1424,936862535235461255),(1425,12987016787981905813536),(1426,8671005660219488985293),(1427,71032878418060948539039944),(1428,61147003124512628533347499552801423432),(1429,986403780672577675),(1430,8707921672962785788108),(1431,1139544861982859477),(1432,1139544312227045589),(1433,132504104632497),(1434,129758144512075),(1435,123709354016928),(1436,8670983144970466771151),(1437,1139544861982859464),(1439,98417969029258),(1443,8634058125577939419334),(1444,9298244509318241714380),(1445,131957302051020),(1447,599233709255209296722970951818),(1448,74961702841849757856014536),(1449,1085491220019650705),(1450,123708816728209),(1454,136902151184556),(1456,126039408962287719093600305),(1457,69521130771167260804972683),(1458,4746653365566915466453483746058440),(1461,129207783759947),(1462,9298240006267967611082),(1463,792729753094414482),(1464,8633913996085943459883),(1465,1544798451580813394),(1466,76473450479738995181469900),(1467,284758853980834210783664201807),(1469,1058466873409667279),(1471,111829881547431942942285874),(1472,1020120928945452853645913292880),(1473,111225787599529900205940815),(1474,9335151511563212128460),(1475,76473745650166570851860680),(1476,120960977616923),(1480,9335169527061367455956),(1481,1062978719844114637),(1482,114852565094406983399596124),(1484,132506990485703),(1485,132506990485680),(1486,1085495067505336465),(1488,1035937327380496551),(1489,1630361895557636173),(1490,198465338834984),(1491,123709890822301),(1493,8929066404872709161106),(1494,9335137988668561154249),(1495,15200693613226860347424),(1496,8929215044004330766538),(1497,1085491220020101280),(1499,11806479223655571660841),(1500,103367400792108542938767439),(1501,1711436585662947419),(1502,1085491220020125856),(1503,1139543212648267957),(1504,9335137998014946812064),(1505,9335169527061703000269),(1506,990912328974688403),(1507,599233709292125307270466224332),(1508,9335137998013805895825),(1509,1139544862318362829),(1510,120960977551443),(1511,1085496717980852429),(1514,1612416766616059942),(1517,9150598488137800417440),(1518,936862535503962257),(1519,132502963200081),(1520,130306826453197),(1521,986403230916870298),(1522,623994928667413969166757707983),(1524,8486479672687237652682),(1525,1058466323519676623),(1526,8929237562002467578061),(1527,113809252556943),(1529,8929215044004330725581),(1530,986399382491603098),(1531,13651153627726985224245),(1533,986374640459923590),(1535,1040445877025063113),(1536,9335137998015013798062),(1537,139101174333608),(1538,16980123816),(1539,1842034374364004401),(1540,13208413748962376736809),(1542,93696068076206599713513494),(1543,114363101986891),(1544,614091105900292572028834799814),(1545,1094495119531794579),(1546,9298244509318241714379),(1547,76171514199766512648708300),(1549,1139543212648243404),(1551,1085497268072095913),(1552,1094477525197996179),(1553,1013430876330262673),(1554,76473708761179823164465352),(1555,130306356682952),(1556,9335151511563212128465),(1557,1067467474789310662),(1559,936862535436583047),(1560,12618090910408166268950),(1561,8301967184405774606478),(1564,1085491219146563655),(1566,1117012018962530509),(1567,9187568543526937108682),(1568,1085468127255675049),(1569,1139547610023592096),(1571,136905037275338),(1572,16643727447),(1574,8892375600151817486536),(1577,1121520016837714127),(1578,9335137992516986142927),(1579,37783396502006285545832488),(1581,102816485294234),(1582,96217066512527),(1583,1085463728873414798),(1584,72846451542859436610936974),(1585,932356186829086859),(1586,981904030141407378),(1587,8486322025257252274310),(1588,896312544523829383),(1589,76473487328187847724949713),(1590,120960977551507),(1591,9187564045425740357849),(1592,120411087610010),(1593,614092012594657280801826586802),(1594,74961702841851407526166688),(1595,1117027412326662344),(1597,932341891634348177),(1598,1139543211708735664),(1599,12953387165),(1600,109413622153383),(1601,1049465169229701254),(1602,1040428282691272873),(1603,106115422888111),(1604,12953542824),(1606,15033966779),(1607,1040448076048335047),(1608,1085497266528592047),(1609,1139531116342476954),(1611,13651113095330338922551),(1612,1085481323207401670),(1615,129205167022126),(1616,1950085030084952078),(1617,136354474958935),(1618,1135012671227527324),(1620,986402131404865678),(1622,8929066404873044705419),(1623,136354475982937),(1624,3947868970543292301326),(1625,8634085135073625366571),(1626,1008906378532102201),(1627,67707557569739948162424879),(1628,73147133372170714242826386),(1630,1058470171944542378),(1631,931005871208085898440947269720),(1632,8855274904080005603375),(1633,111829918476942290041921591),(1634,129206173147179),(1636,11437499272096421175334),(1640,1135039063265132714),(1641,869295344739156113),(1643,1089992620221554834),(1644,9335146996416699236506),(1645,9298244509316563935374),(1646,1414162722278776874),(1647,8302030247448095752349),(1648,9335174021313870815392),(1650,8486466157489234174016),(1651,9187491979584358441120),(1653,1049465171377447046),(1654,1085484072322023622),(1655,837770698042761351),(1658,1121528814205796553),(1659,129207784546474),(1660,79170139185167),(1661,113259361722383),(1662,9298023790046486437952),(1663,12322906976431257542726),(1664,111225898279992691517685777),(1665,986391133134340230),(1668,13577366650333306880080),(1669,1441290432109019168),(1672,8486466158036507517062),(1673,101716571013289),(1674,139104597278893),(1675,6862977020473640075402),(1677,1139539913509036205),(1679,8486321992267675230262),(1680,1080981022584717456),(1681,12766200854575686836250),(1682,1085495068646342832),(1683,1139543212648366256),(1684,12765583798204147130397),(1686,71032730812578761746538634),(1687,1058470170803527855),(1688,614092012926716688527107997874),(1689,1053969871657287846),(1690,101716571029674),(1691,869297544836276394),(1693,1121502421899878560),(1694,109412029908202684592807978),(1696,623994626140594960057253593254),(1697,123709286916241),(1698,7342742365850772844723108072390698),(1699,132503232192687),(1701,14362091609),(1703,1085481321395208337),(1704,1053944579802652841),(1705,106390084321065885076029457),(1706,11806492730053185888288),(1707,1085487920612253835),(1708,4908922546521090517159659511070923),(1709,96768768655499),(1710,12281716825),(1711,1085491219280551951),(1712,1892466),(1713,128104850071694),(1714,8634058125027780444298),(1715,9298280541963685331113),(1716,8302025744398761451680),(1717,1013428127618662560),(1718,123158188392481),(1719,1441220604597764128),(1720,1121528814205788361),(1721,1711436585461702748),(1722,1080994218401956011),(1723,128657693171867),(1724,102265051635847),(1725,120406858768467),(1726,13208386729564038815782),(1728,76169927396920719559073873),(1729,1080981565830078553),(1730,8744810635517526139046),(1731,343044673616602386927390417769985681703068),(1733,9298194954321929101383),(1734,4746653365566915461945481910894726),(1738,106113677393936),(1739,869283246352506959),(1742,8707921672960638042284),(1744,8265069165717538734161),(1746,113811198722191),(1748,9150639029324163661929),(1749,8671005660219421343883),(1750,986402128183541899),(1751,846824135148410040494594981976),(1753,13355924648408021327914),(1754,1035945026109628550),(1755,981870491076845706),(1756,1058442681200779430),(1757,623996742093032377856395141320),(1759,927826745054322822),(1760,72846488553454369823391887),(1761,8855301948225745158288),(1762,1013431426757615773),(1763,842273747646120104),(1764,9298249016208954138736),(1765,824258249557852310),(1768,1058466322848104590),(1769,108203325485551235583762502),(1770,69521536640073127620591777),(1771,113643749955257346237980728),(1772,936862533154881671),(1773,990912328102273181),(1775,1058466323049701515),(1776,8670811983992216232071),(1777,10403111055),(1778,12618117945200271351830),(1779,6789226075724599910535),(1780,131951059410991),(1782,9335133495515435073723),(1783,1085495068646301872),(1784,8892393616749014556841),(1785,1040437628540108969),(1786,106115422232609),(1787,8080516174183870578843),(1789,16710901849),(1790,7707632599821088302440016536731688),(1791,75264561540101164989087905),(1792,11437499272096421175318),(1793,1089990421198299282),(1794,8486430115490425069607),(1798,70729023428980979902242951),(1799,85768014356507),(1800,1013430326641827997),(1801,9150620988537844391975),(1802,1085495067438088337),(1804,747786514375139103323181146126),(1806,106115422912680),(1809,792729753027199111),(1810,1824026575072108616),(1811,1837537373954220104),(1813,7708226811946787259666526789640240),(1815,16980074664),(1819,1914089222441812010),(1820,1121528813467541680),(1821,1058466873409659027),(1822,1058466322915647623),(1824,8892389113150192607367),(1826,1085497267669303441),(1828,1085496716705767594),(1830,1013428677307007121),(1831,8486515704233438339277),(1832,963856088674541596),(1835,1013430876934668495),(1836,316947410622438421332469669935),(1840,1121528813467697312),(1841,9335137971074227364009),(1843,891425031574052344718489354278),(1844,1085489020795486384),(1845,1085495067438227601),(1846,1396182408629633046),(1847,599230989209031176004224843936),(1849,9187564039926302974112),(1850,1121520016233693344),(1851,9187491980133442781341),(1852,1121520016233332893),(1853,9335174032310597722319),(1854,1139543212648169648),(1855,1013430876330533009),(1856,1139534415280013472),(1857,8670987648569691422859),(1858,1121528814004240556),(1863,7261399777570449922909246547361830),(1864,1085495617529675945),(1865,344405803064016111182632503848714100113611),(1867,1121520017038999712),(1868,1139534415615631505),(1870,111830250545370408986271794),(1871,932341891634348167),(1872,96768164479022),(1874,108202661326189092844003375),(1875,932341341542989959),(1876,1121528812259319953),(1877,788225053955334286),(1878,842269349196734606),(1879,1085496717980688557),(1880,824254950418817166),(1886,126447528566823),(1887,113643491624268673533354039),(1888,12550733981),(1889,9150512902143969075257),(1890,1135039612953886896),(1891,936862535504150543),(1896,132506721984685),(1897,98967926169768),(1898,128105185681579),(1899,108203104088588605979025455),(1900,1085473625149415596),(1902,8633945489401927565418),(1904,15975961310911032246286),(1907,8855491099955487432747),(1908,1058466322579603590),(1909,9335137998015349399721),(1912,1135043453861503065),(1913,9298275991627162722397),(1915,1135024762163830873),(1916,1121502421430018193),(1917,1414216051008692274),(1918,9664471073),(1919,940910601334199779887437021270),(1920,71032730817082911062605962),(1922,76473450479738993033724076),(1924,8671005666816961405067),(1925,623995230898868868974619549850),(1929,9298212957725321977899),(1932,9298244509318174482601),(1933,111225787599529899735777297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2542921 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc43c48c2516c9 0x1ae44ba89e10d16 0x1ed62e4852706b6 0x25d41ad8a610ced) (w 0x17243da80c1154a 0x44c41286a51066 0x1ed41ad80c10946 0x9d4065866c8227)) (q (w 0x269c50b8c310a26 0x16b43a240cb8826 0x1514065878b0b36 0xe3401f8643039a) (w 0x19ec49283e70866 0x1a841b4847d12ea 0x1ae426f86cb0f6a 0x172439a852712fe))) (q (q (w 0x1a9c3c488bb0182 0xe3201fc113104a 0x1e2401f8b63094e 0xd6c06086b90226) (w 0x278201fc5c90a4e 0x274a065c03f0c8a 0x32c06081138946 0x30435c84a88197)) (q (w 0xfc32280cb06b6 0x2a9445b88de807f 0x249a060c53912ea 0x26440f40cb8122) (w 0x12f40ef83690832 0x274a04cc5ad1aae 0x54401e40c18182 0x2a0c1808d790132)))) (q (q (q (w 0x1d142e6803f027e 0xe3464980f30d9a 0x14fc0c88dd516c6 0xc841918c1b0182) (w 0x1a2c4ba85390882 0xdc11d804c84eb 0xbac004815500ee 0x17341c68275058a)) (q (w 0x11043a28b631836 0xfc09f83210646 0x1a2c4ba81911baa 0xde060853f0a72) (w 0x12a41aa80cb1401 0x25d43458191006e 0x30401f853f0a72 0xdc4a588de806f))) (q (q (w 0x7f201bc9750a72 0xf400e80790462 0x3cc20c8099103e 0x11a201ec5ad0982) (w 0x26623e840b1326 0x269c04c803d1d25 0x6fc1b4859b0f16 0x16b424d84df17d2)) (q (w 0xbf4175897b0b96 0x1d6432181cd0a8a 0x55432287350b82 0x3aa44ba87430b9a) (w 0xdc4f0803f0d96 0x26600f83c6807b 0x108c0048077009a 0x1f4c282845116c6))))) (q (q (q (q (w 0x16142f48647064a 0xa14322803d0cf2 0x55431b83e505fa 0x3aa43a185cd0b96) (w 0xfc01b89e10d96 0xfcc365403792ea 0x35c201ec03f07ea 0x27844ba89b10d1a)) (q (w 0x1a344ba40c18d96 0xe340de8a808197 0x190c5b183a10a96 0x32c6b882eb0fa6) (w 0x8d411881550c8a 0xdc4ba80c10a0a 0xfc3658ea9007a 0x3064f0864713c2))) (q (q (w 0x17d45cc8091078d 0x32e4ea887c8123 0x2eb44b3868d0121 0x304276803f131a) (w 0x237c4ba803d006e 0xf63ad8514806f 0x220c3508aa51195 0xfdc552403f92d2)) (q (w 0x34c2048c9d312d2 0x213a060c619153e 0x33c43041cd819e 0x25a20e6c1cd0d42) (w 0x71c16941138226 0x5c60e4817083fb 0x12b20e4c4ed178d 0x16b43ab8ab90992)))) (q (q (q (w 0x2ee45bb84130e96 0x32c0e4868306de 0x11f44ba8a85007e 0x1b3401b863b12d2) (w 0x8d627f8bc2807f 0xa5443086a1109d 0x73461887530e0e 0x1a0c329815702e2)) (q (w 0xd5406581c90ad6 0xc94542854d06c2 0x25d411a8c1b007e 0x20d4089847d006e) (w 0x25a4552803792d2 0xfc27f8676807f 0x25a401b809112ea 0x17ec4ce89d2806f))) (q (q (w 0x119a01bc8df006e 0x94c14b403f96e6 0x32e498881e8123 0x2b4a089c9671d01) (w 0x2cba0e6c5cb0b82 0x25343fa42758c6a 0x1dec4b587611466 0xa162a2832b0aae)) (q (w 0x1b6c48c878102fd 0x19841a8836b0f5e 0x266c01f87ad0c0a 0x33d201fc5450656) (w 0x14d4528898d0b9a 0x274c32c88df12ea 0xc942e6827482ff 0xff41fb865914a2)))))) (q (q (q (q (q (w 0xdc4ba817f0a72 0x14f20bfc8df13a6 0x19ec0bf854113a2 0x237c2eb803712ea) (w 0x4645d7403792d2 0x21bc482884c82ff 0x104c25742759c32 0xc0621b812e85fb)) (q (w 0x217a1aac41308d9 0xf2c2e8435b8826 0xdc1f883f51ada 0xf9618083f1105a) (w 0x4ba20cc64712e1 0xf942648e7b1a2a 0x121c3ee43018602 0x16941cf8b2c87cb))) (q (q (w 0xc061808826886f 0x11462f281190f35 0x21ea24dc1930b19 0x1a5c44e44a79d86) (w 0x14160d88eaa89bf 0x1a0228ac75108d9 0xdc13f45278df2 0x59c6ad80808b93)) (q (w 0x258c3e0460593fe 0x18ee1fa85f48c6f 0x6dc1178d370635 0x19b60ca81548cc3) (w 0x14a233bc6bb0f81 0x160c2fb4683899e 0xcfe012833e8d17 0x149a350c7870f81)))) (q (q (q (w 0x5fa293c5af0d2e 0x24643e046b9854e 0x1c1c34946bb8ab2 0xf1c1bd8c8e8d97) (w 0x9b2366c92b078a 0xf8c29546db8176 0x1b2e36582908e6b 0x1b2a141c7070505)) (q (w 0xdfc4e146cb848e 0x1344258437f8b8e 0x1d160b98ea68e87 0x2b1401c8ab70649) (w 0x3c6a3a5ce7f0286 0x28dc1014759843e 0x1dee0db8a808407 0x263427d85811a49))) (q (q (w 0x15ac1a9833e8b03 0x160c0b5868b0402 0xa2e1458e66867f 0x24da3c0c2af0f75) (w 0x115464447898552 0x19de1b786768f17 0x2023d6c4cf0ba1 0x20da392c1ff0e4a)) (q (w 0xdbc25947af939e 0x20ac41888350826 0x1be434247b5904e 0x19442398c108feb) (w 0x1f4c1d08b64909b 0x22de1d083c0909f 0x7b40f787c71981 0x235e58e88828f8f))))) (q (q (q (q (w 0x237e23f84830e5d 0x2ba23b0c6370ec1 0x1cba493c7170f72 0x26fa1e7c3d3079e) (w 0x1d2461843d3950a 0x17423a4c4870a5a 0x1d0a495c69909c2 0x14cc1b3474381fa)) (q (w 0x9fa1b3c535131a 0x252e195853392da 0x270a4a6c61d0f99 0xf844de49698b82) (w 0x2ad401b43dd87ba 0x9e24e802687c3 0x101e25e84070981 0x5fa25ec75b1491))) (q (q (w 0xdc3de4975840a 0x1a8635085a092f7 0x2092289c5131055 0x13024bfc03702fe) (w 0x183e321860f0c82 0x19060ee868d15b1 0x1924c2c225103d 0x17344fe49938c92)) (q (w 0x94c3e245cd829e 0x266e34b827e8f8b 0x16aa4d1c22b1909 0x30020dcc3850372) (w 0x52404d43858a96 0x26961c08e828137 0x2552202cad70809 0x238a4e1ce7d0326)))) (q (q (q (w 0x28435949cf8702 0x274e54e85a693a3 0x39a24eac053141d 0x1a8c41649e18942) (w 0xd6c4154a0f9066 0x34043f3435b906a 0x27dc45c4a379066 0x20cc5c1883893ef)) (q (w 0x11a252ec831104e 0x1e744d384431af6 0x293e1098a4e94db 0x2e9c5aa813f1d2d) (w 0x20e42bb85e094f3 0x33844c34a7d9066 0x28c6518887c9507 0x1722544cd831179))) (q (q (w 0x82c448496d92da 0x224618888868417 0x22f2546cadb1059 0x17423f8c7f11b42) (w 0xbc438e4a97951a 0x2ace0db85a69537 0x21b255ac447085d 0x1bfe53a86ff0d3e)) (q (w 0x1b4636888750e59 0x20ca396c6991071 0xc6a49ac721126a 0x2ae60a18a75845a) (w 0x121c55dc0cf08d5 0x2b0e0158a1a957f 0x2c54563c6490ed5 0x2b2e0018d109593))))))) (q (q (q (q (q (q (w 0x27a602a89e91a21 0xf1a49ec93d02a9 0x3012567c3c9073e 0x277c0eb814319a6) (w 0x137e26f889895af 0x2b7e4c986490de1 0x2c82574c6f11325 0x264a0bcc1791742)) (q (w 0x2bd63248af18f5e 0x2be632489db1325 0x19257dca9f1801 0x2bd443a8aff93ba) (w 0x2c0c2fa4b0595be 0x2c0e15e82bb07e2 0x2cdc4268bad0951 0x2c0c18c898704ae))) (q (q (w 0x263218cc3f110ea 0x261c12b853f175a 0xd643a04b0387e2 0x2504638818d1af2) (w 0x194c54283250b22 0xc5c6f785f50b96 0x21d417d898d137e 0x50c57d831907e2)) (q (w 0xc5c50045cb9606 0x212637a8848960f 0x2124707875d095d 0x20d441188290826) (w 0x20c2257c0631056 0x12c43ae86bf05aa 0xda4411882b1c1e 0xa6c12384af078a)))) (q (q (q (w 0x3661f8881f01b2 0x364003807f1ac9 0xccc2fb8af7040a 0x2d1c1ab8335066e) (w 0x2c1c4df8c550992 0x2c0c0a185cb063e 0x2c141f882fb0632 0x2b7c57a864f15f6)) (q (w 0x1a5444d40d9904e 0x1b444c942d580ca 0x33bc302431995be 0xbe417a815513fe) (w 0x2ae449082d5113a 0x2b7c06c822f0636 0x194c2e643198632 0xaf416a8155113a))) (q (q (w 0x8bc18c82bb057e 0x27aa16acadf01b2 0xaec15e81550532 0xa6417c89da8533) (w 0xafc15e806502aa 0x1e41e342998576 0xaf66028af88577 0x1944ed85c11b81)) (q (w 0x24f432786490a96 0xaf40a8814f13fe 0x24f215ec22f0ca6 0x8bc0a88a730b82) (w 0x28041ab8d86857f 0x37bc32485910642 0x19243a6431987e2 0x77415f8c050632))))) (q (q (q (q (w 0xaf41f881410bea 0xb5414c831b0ca6 0x36656f80d9045e 0x19414cc2e70f5d) (w 0x36606c8649057b 0x21fa15fc727106d 0x220c43e888916fe 0x13d45f942d5910a)) (q (w 0x2b4c2228bc68633 0xb6c6fb44459786 0x172e7488d24895f 0x17361928a010639) (w 0x1b462768a850639 0x324a393c4850a51 0x39ba3aec321083e 0x14f412b844b18d6))) (q (q (w 0x21f603b89029093 0x20923a0c9610e81 0xc8c41e488980ba 0xc0643a8300907b) (w 0xda339c673006d 0xc8c3c1489d95ae 0x246e34c891a8f07 0x355227ac4f51785)) (q (w 0x2d7401b46a58d4a 0x7d60fa80369243 0x1a0a39ac6a30e69 0x1bec01b46838d32) (w 0x138e34a84e28df7 0x2642494c69f1251 0x135c21e493d8752 0x258634a8aac887b)))) (q (q (q (w 0x2aca4c8c0071471 0x2d8c3e9499383ba 0x5d61f8817493d7 0x267a1d2c31f0749) (w 0x191c426499f832a 0x27a602789e8909b 0x1d022e7cded0b9d 0x1a6448f47418006)) (q (w 0xcfe115833e923f 0x2242202c3210809 0x1a9c4974891806e 0xace34f82b28d4f) (w 0xc42019c1290065 0x75a094c307006e 0x196449443119242 0x24be64480369253))) (q (q (w 0x2532488c69d1221 0x1a6c3fa494d8d2a 0x1fd600189e88d37 0x9a496c6a31259) (w 0xfc439e4027893e 0x101619184048e7b 0x18124f4c22f103d 0x7742e94605844e)) (q (w 0x183e307861893ff 0x2082500c07d1c45 0x309c1e24a39952a 0x50429e4a9591c6) (w 0x20a401f882e955b 0x16b432980d90bae 0x2f1c205868f0866 0x13d41d68ad3088a)))))) (q (q (q (q (q (w 0x2e6a01fc0d900ca 0x1a3437d89b1062e 0x20c441a8065007e 0x1d3c233403f8cb2) (w 0x20a4417832b0ab6 0xc5c01f865b0cba 0x1940e484410a72 0x13b4569840b0ca6)) (q (w 0x3641d6865909ea 0x111620f86d0807f 0x724220803f0225 0xeb42768ad3088a) (w 0xfe32c84f501b2 0x7265498bbf0c79 0xb3a222c369148d 0x74c4fe455b8e76))) (q (q (w 0x196e2c485f883a7 0x2bfc03284ed0f5d 0x27f400286048cbb 0x2bec0e4822f080e) (w 0x197406c83ad0b82 0x7265788653057a 0xfdc2208c1b15a5 0x26a215ec2571766)) (q (w 0xaf444e8d210c9e 0x95c29e82f5156e 0x2bc403280d9075a 0xfa302c65d15fe) (w 0x20dc37881c90c9e 0x2bc430281410286 0x273201fcaff00ca 0x20d432a88290916)))) (q (q (q (w 0x20dc07e80d90c9e 0xfc415836f105e 0x1ebc080865301b2 0x2a7c21b410180ca) (w 0xb9c57d8d470bea 0x4044188bbf0b82 0x3641d680650f5e 0x2bfc0a08805007e)) (q (w 0xc5c29a85f4807f 0x1ebc3468aff007e 0xfe574803f00ca 0x20cc41786c713d9) (w 0x6206cc829106e 0x21e200cc1db03ba 0x27f2080c8770d2a 0x259411981dd0ca6))) (q (q (w 0x300c57841c9807e 0xfe01f81c912ca 0x7264158e9d106d 0x1924032803f0de1) (w 0x1960b3881e807f 0x362c07289af08d5 0x200c45588cd00d2 0x39420edc3ad0d2e)) (q (w 0x18163ee8ef71256 0xa3232ec63701c9 0xf943fb428d8286 0xf9609d87d70422) (w 0x22e445f89f70d75 0x1f746c084428d77 0x1bee243852c8da3 0x20b44ee8a19106d))))) (q (q (q (q (w 0x34b453d8a0690f3 0x17d476a85ee913b 0x22ae67b85c3086e 0xe6e416839b1071) (w 0x6c418549659056 0x1400380808363 0x1cb6396882c9353 0xa5c14a82730151)) (q (w 0x9ce3eb88248153 0x217444382a911b1 0x20bc6eb8836935f 0x2866707890a939b) (w 0x21a2455c8ab16e9 0x20dc41987e7055e 0x21a6416882f1042 0x1f9a3c7c78f0769))) (q (q (w 0x2094523c833043e 0x2a5e54b882c953f 0x2ace41b84951259 0xcac2334ad39066) (w 0x130c66b84c695af 0x2ba61ab8a7e95bf 0x14e21ddc3bb0959 0x1f72578ca7f093a)) (q (w 0x12846264137826e 0xf5443d44498892 0xe4c1bc4af5910e 0x1b1c23343798766) (w 0x11c0e281aa8727 0x20da0d5c2d1059e 0xd3408d4467856e 0x2bde11481548237)))) (q (q (q (w 0xb9c54d42238446 0x2be608389569537 0x2bee4168df50d6d 0x132426b874b1055) (w 0x1cc44d988351ae6 0x20e441885270f7a 0x344a3a5c8330f5e 0x6546a0874b1272)) (q (w 0x20140aa82c30312 0xb94171822d1572 0x1d2e16681e105c2 0x55c15386cb04ed) (w 0x1d40fd88211302 0x7845458939108a 0x15dc2ce46cb859a 0x193404e89f50806))) (q (q (w 0x260416f819b03ee 0x5a411188311072 0x20bc3de86ab0316 0xdc1748ec102d6) (w 0xa5412389710e96 0xa9c3ce896f0522 0x1b2c0ab81671042 0x209476082e90446)) (q (w 0x35820b3c74b006e 0x4643dc882912c2 0x20dc15b8651106e 0x139a422c8390c8a) (w 0x36cc24b8491073a 0x27d43d3851b0b3a 0x252a248c831106a 0x125e41489710916)))))))) (q (q (q (q (q (q (q (w 0xadc248864d0c9e 0x19dc41544918336 0x20dc6b38af90aee 0x26cc422882f0922) (w 0x1e441387bd0d56 0x59c0fd82010336 0x3b0411186cb1062 0x209438e812b05d2)) (q (w 0x2bec28c874b006e 0x4ae0938a9b1072 0x59e73c83ff14f1 0xfcc6a184030809) (w 0x88e5aa8d6b150a 0x10164118e0f0e15 0x1eba248ca470fad 0x25dc0a544e7933a))) (q (q (w 0x1c220a5ce0f1086 0x194441446cb84a6 0x20dc15788208e13 0x1e9c24587088e97) (w 0x20d4322874b106e 0x263441c86530c96 0x132445388368e97 0x20d44c688439072)) (q (w 0x1f845f48826908b 0x127c2508a611052 0x20bc554882b08fa 0x252e42288350e96) (w 0x12b24b0c6491089 0x191c4148413166a 0x35cc34288310b5a 0x4643e4899b0eb6)))) (q (q (q (w 0x20ac26488330d2e 0x20d44c688391552 0x25de422874b0a96 0x11b42568c3904c1) (w 0x20ac41489710826 0x9fc3ab87510c8e 0x20d455484c90f7a 0x29e64bb8961108a)) (q (w 0x207c0cd8cfb08b9 0x20bc69785ab0fa6 0x2bec1b483ba95f7 0x20ac41484130992) (w 0x1cf422689d88777 0xa3432383bb155e 0x20d45548eaf16ba 0x2084422874b0a96))) (q (q (w 0x10144bb8a7912c2 0x20d45d38aa91056 0x208a1ddc9611042 0x20a4209814b0f16) (w 0x13241dd86730c8e 0x2e9c4028aa91056 0x25844108845106a 0x2dac256414b92ee)) (q (w 0x9843e487570d0a 0x20a420981190f7a 0x20ac264864712b2 0x1d2c2a588351552) (w 0x25dc01b894b108a 0x9864c688390296 0x14d43de8b6106bd 0xdc4128261024e))))) (q (q (q (q (w 0x20e426489770296 0x986321814b931a 0x208c50c8cc50d09 0x1a41b4881f18c2) (w 0xecc3f3883100c6 0xf2c20187611466 0xe9459b83248777 0x258c36383bb080b)) (q (w 0x20a408c87c90f82 0x139c13088270c9a 0x1d2c417814b0bf6 0x2aa4415898d1072) (w 0x10121ddc4c9174e 0x9843a583bb07e2 0x20e426486848777 0x16b40a585fb09ce))) (q (q (w 0x26343a5826114fe 0x17ec27386f90a6a 0x9861dd814b131a 0x80a1ddc64d0295) (w 0x30844a18da51bb2 0x208c40f893904ee 0x27b432188368407 0xcbc23280a8880b)) (q (w 0x2084101815d080a 0x3cc70780fb0c9e 0x27ac1b484ad0962 0x2aa441584c90fa6) (w 0x1d6c2fd8ba7100a 0x1c1c3a5882f1336 0x1a5c3e089190d26 0x9844c688391066)))) (q (q (q (w 0x2a61dd88290296 0x2082101c15d0809 0x1d2c41782030c9e 0x20cc34b87c11232) (w 0x52c130898d1072 0xdc44e88c5c8407 0xedc1dc87e7079e 0xc9403184330cba)) (q (w 0x29521b8c7731262 0x1a140fe84b10092 0x208c7078a191df6 0x55c0ad816106e2) (w 0x207c3278821080a 0x2a441386c70406 0x20ac26483bb1052 0x1d6c4b58ba71552))) (q (q (w 0x1f243a5882f1336 0x246434986bf0232 0x20e441986970f82 0x2a60a58261131a) (w 0x13240548d731061 0x20cc34b81190f92 0x2a6130898d1072 0x20945c084891bf9)) (q (w 0x1f243f38a47043a 0x4643cd85e50bbe 0x3620fec8330d2e 0x7f4726882712fa) (w 0x24644cd896b1052 0x20dc2b785e50f82 0x1a5c08c879b105e 0x1284321864d1066)))))) (q (q (q (q (q (w 0x98405483cb0a6a 0x263441c874b0296 0x85448340a98992 0x17b42c740d980d2) (w 0xdbc1da41fd86ba 0x8761958dd28407 0x298a130c5af1a11 0x68c485437180a6)) (q (w 0xf3e642881e876f 0x11b2202c2390d15 0x2cc452244338d8e 0x358c40f444d8b82) (w 0x20d436383548943 0x124441243559056 0x84c2f14491806e 0x163e41e8a8489cf))) (q (q (w 0x2022179c2f30aad 0xabc15b8807007e 0xcbc0b0855c8cbb 0x94606882508df3) (w 0x128c2528645164d 0xe441cc859a8e7b 0x21c42a2886e8723 0x1d2e68f885a8733)) (q (w 0x20dc3b9c4850fb9 0x20f60d189328fa7 0x21165f58a1d0649 0xee2483cad10b55) (w 0x270c11f43b992d6 0x250c13b490b9cfa 0x17045c98b749273 0x2b605688869297)))) (q (q (q (w 0x4da4b0c4cf0525 0xfc412413787ae 0x25f601f86b692ef 0x10846bc84f71245) (w 0x2392491c3211ba2 0x1f450f48e58ada 0x1c56140871493a3 0x22e4189c2b70625)) (q (w 0xc4c45d49d99196 0x328c4ec88fb11a6 0xf2c1f883690276 0xa6c0148a670792) (w 0xdc0a8825d048a 0x3a9c0d6819b007e 0x194c03e8201040a 0xc4e0b7864913a2))) (q (q (w 0xf2416e80290535 0x3a9c03e864f15be 0xb5c14d49d982de 0x36a447d882e93d7) (w 0x27ac53383cb0bca 0x8ac41981190f36 0xfc01b831302aa 0x81475381ad0336)) (q (w 0x2744329807d0402 0xda441a816f0c92 0x1f40b7871513b2 0x1f5a189c8290c9e) (w 0x1f5a38ac10700ba 0x17a4ecc03f006e 0x222427784c1156a 0xdec4ec81271ada))))) (q (q (q (q (w 0x25dc01b871515be 0x1f9a38ac64f007e 0xc4c40f87150422 0x152c22d431392ee) (w 0x193c1c08adf0ca6 0x22f44e088d088b7 0xfa45c2471591b2 0x32fc45c49c187ea)) (q (w 0x32bc08c87b90fba 0x1e344d686910e2a 0xfcc1e589c10c36 0xfc01b864f0ca6) (w 0xfd41f489b1170e 0x32ba1f4c3ef08b6 0x9fc4af852d0c92 0xf2c1f9803f006e))) (q (q (w 0x207c0cd8a3487df 0x22ec4fb84e70b3a 0xdc2ff88bf117a 0xfba2cec653007e) (w 0x1f043c3859d12fa 0xfc01b81190f36 0x193c1e583f507e6 0x13021f4c45b07d2)) (q (w 0x25f4277853b1c06 0x1c743278127020e 0x25dc18983e9007e 0x26603b809887df) (w 0x207c29dc90f1065 0xa746e3829a8b3b 0x8a4102878d82fe 0x5bc1008ead14ce)))) (q (q (q (w 0x1dc01f80370b3a 0x167443e8ac88b3b 0xc4c1f4845b0ca6 0x207a2cec3ef12ee) (w 0x3ab457b48bf921e 0x97428b88bf0402 0x1abc03b8977048e 0xfc01b86530f7a)) (q (w 0x80411482ca917f 0xa445f8a530536 0xfc32483c70056 0x2b1a165c64f00ee) (w 0x41c56f82cb10fa 0xfa4327845b0ca6 0xb2e1f789770626 0xfc5668149012d))) (q (q (w 0x26604c865300ee 0x116c1f7876f117d 0xcdc1bd8a110c9e 0x1dc4bb83e9161e) (w 0x192400180050626 0xa414e802b0536 0x29fc3cb804c8293 0x207c16b8ea687df)) (q (w 0x25c09383ef0a76 0xa6c12e814905e2 0xac00f80290c92 0x2c3c1bd8a11066e) (w 0x1dc4bb83e9053a 0xf1c00180050626 0xc4c03b897707d2 0x2620a4c003000a))))))) (q (q (q (q (q (q (w 0x25dc1f4859d0596 0x207a04cc0050006 0x1840e88ea7126a 0x1a440bf82050136) (w 0x25dc1f4814900ee 0x1a4c04c83190006 0x193c002803f006e 0x26a030c09905e2)) (q (w 0xbc40ef869112ea 0x18443e864914fe 0x52403b803f006e 0xc4bb865307d2) (w 0x24da030c099000a 0xdc0308257024e 0x25dc1f48149007e 0xc3a030c099000a))) (q (q (w 0x1a4c04b8721024e 0xc64030801d05e2 0x1dc0a483e90132 0x144bb803f006e) (w 0xc189864f0006 0xd844ac401d800a 0x2a1a030c58d0b22 0xcdc64c838d1d5e)) (q (w 0x164204bc003063e 0x152c00e80970c92 0x25e32981950c9e 0x65404b86490b19) (w 0x178441940978ca6 0x7ac0cd85a70b5a 0x46403186f50f36 0x271c1e38b470d26)))) (q (q (q (w 0xc7c19b835d103e 0x16342c5849b1402 0x152c01f80370c92 0xf7204cc56d0c9e) (w 0x2dfc30f80a50dee 0xd6c50987d31862 0x20b441b8d5d1056 0x20d4418882f13ea)) (q (w 0x1d4409d87e71052 0x1abc349872104fe 0x26e01f80370f7a 0x64c6b18941103e) (w 0x193c1668d650b22 0x25dc32980990c92 0x26a052c01d0006 0x9440f8c1107e2))) (q (q (w 0x193c16680a500fa 0x25dc32980990c92 0x72441c409b803a 0x2963de86af106a) (w 0xa6c12381499052 0x242c1e380210046 0x192401f803707e2 0x7404b80991d5e)) (q (w 0x193c329854b12ee 0xf920e8c09b13a2 0xfc01b890b0796 0x1bec6d741df903e) (w 0x6340cb802d195e 0xd742f68dc10b22 0xfc01b83cb0bce 0x379a0cbc54b003a))))) (q (q (q (q (w 0x91c0cb83c715de 0x1d444af81df014a 0x192401f803704fe 0x7404b80991d5e) (w 0x274432786530a96 0x7444bb813b0136 0x2cfc54040a59052 0xa6c12381490006)) (q (w 0x2744052802b0052 0xdc04c86490136 0x152c00e8977007e 0xae04b864f0ca6) (w 0x273204bc03f1ad9 0x314c29e40998e62 0x1c84186409b9cee 0xfc01b83ab0d26))) (q (q (w 0x370a052c29d12ee 0x5bc7538201035a 0xfc052881f00fa 0x286c01489ea814b) (w 0x1f40b78ea713a2 0x4ee052801d0006 0x20bc4158b7f1061 0x1ef43578829032f)) (q (w 0x74329803f006e 0x286a0e8c64f106a 0x77e00180210052 0x77c14d80231585) (w 0x7400181d1048e 0x139c05641d1814a 0x1f5c0cd85a70b5a 0x5b40bc89010796)))) (q (q (q (w 0x193c2a5829b02ae 0x4643cd89c7103e 0x3342056c03f006e 0xdc59f87d71536) (w 0x7444e38003007e 0x193c329854b0276 0xafc417416d92ee 0xa41e383cb1066)) (q (w 0x19240b680ad0042 0x4ec08c879b03a2 0x25dc01f8037014a 0x1f7437e40a58ca6) (w 0x25c3248caf04fe 0xa41e383cb07e2 0xfc01b80c70042 0x2b6052864f003a))) (q (q (w 0x25c1e587dd1059 0xfc01b80a507e2 0xdc65b87d68277 0x121441b416d807e) (w 0x25dc09d816d02f3 0x20a405283f1012e 0xdc0a4413b8c92 0x1f9a0a4c64f007e)) (q (w 0x91c0a44135826a 0x19240c389c30536 0xe8c516823f071a 0x2c3c2fb85ef03b2) (w 0xfc40f80ad0276 0x294015801d0006 0xfc45818c14815b 0x25e0938097162a)))))) (q (q (q (q (q (w 0x4ee01f80370f19 0x81475381ad12ee 0xa40b782010456 0x1f400e80031436) (w 0x29405689d1012e 0x271c0bf402b8056 0x22e436a88c0812f 0x25f465787dd0e2a)) (q (w 0xdc1e583f507e6 0x207c0158977007e 0xadc4888832814b 0x20a441788370916) (w 0x46449340ad92ee 0xfc01b897d195e 0x8ec51d414992ee 0x43c0268eaf0b46))) (q (q (w 0x7c1d1813f071a 0x240c1e38a7f17b6 0x1dc00e8003162a 0x52441b404d8056) (w 0x152c05280ad009a 0x4ea026c6530c9e 0x814756897712fa 0x286c0148eb10402)) (q (w 0x5bc6f0801d0006 0x2960158077009a 0xfcc3f9884f16a1 0x3a9c0018d65014a) (w 0x5bc6f086530402 0x740158077009a 0x1d44234401d8c92 0xa6c327826e8057)))) (q (q (q (w 0x1a7c34c8edc809b 0x1ec0614077806e 0xfc38e40a58006 0x17442ed869a815b) (w 0x329413b40c386be 0x5260a881528277 0x54e18685d90d01 0x5b615882b51001)) (q (w 0x1ee46eb86511025 0x203430e869d0232 0x206c32e87a70916 0x7464c985d4830f) (w 0x77e41c88471065 0x25cc2fa87ff0379 0xf9c724837d0b86 0x7ae6438a8a837b))) (q (q (w 0x8ee0e7857f13ad 0x288a11fc57f0615 0x19ec1cd425d85c6 0x359c644426f824e) (w 0x19b2137c67b04de 0xafe18d8aab05c6 0x97633d825d04de 0x275a137c6990f59)) (q (w 0x4fc11141d383a6 0x7460db81d08447 0x2a92165c4851235 0x2aa2189c53d158a) (w 0xd6e73084eb1ce6 0x376a1bec9a51e01 0x279c29f439b89f2 0x24dc369811a87cb))))) (q (q (q (q (w 0x138413f891f1256 0x976117825c8237 0x2aea1f3c3d51255 0x2a9c2a043e98916) (w 0x53c0c688f887df 0x4ce09988f288b7 0x1661e480591435 0x126e1008565078d)) (q (w 0x5cc6f044e78bee 0x17c42b085a689f3 0xc1c01b86b88a77 0x11f415789108ac3) (w 0x162e2f489d68aff 0x25b215bc2b71419 0x27e4261458d8916 0x182a2cecadd06d2))) (q (q (w 0x142c372824f0822 0x16fc28387930f2a 0x440e581830bb2 0x7bc480834b008a) (w 0x246434986f51afa 0xe543de86af0f82 0x149a0e5c5450d42 0x193441a424f8c3a)) (q (w 0x104631b8cfe872b 0x1c74283c5030a79 0x1514318450b824e 0x132c26689bc8b7f) (w 0x33240f182ce8997 0x16b434d41e384a6 0x20dc468882c899b 0x217435188568b87)))) (q (q (q (w 0x22cc35188ac8bb3 0x179e1578a508bc3 0x14b22f4c03f1041 0x13b412045ed8d3e) (w 0x104c24588b48483 0x32ca2f7c46b08da 0x1bfc43a8ee70d46 0x1a8c03b461f903e)) (q (w 0x191c13889c880ef 0x398427e881501fa 0x22c432288c502ba 0x2674339825306b6) (w 0x22ec01b803f10b6 0x44a03bc8cf00ee 0x44e2768b03057a 0x187c43686991e25))) (q (q (w 0x20c40d181e1006e 0xb9c06b883084e3 0x8e449740d7806e 0x2abc5de83a90bea) (w 0x127c24c81d7150a 0xda15ec0d7006e 0x267c18d43a985c2 0xb8c1d481550472)) (q (w 0x187e298803703ae 0x1af4318cb33006d 0x19d406b80370636 0xdc17080d70c3e) (w 0x55411c8a248c3f 0x18de01b81d705c6 0x218a32ecce709bd 0x20a434b81db019e))))))))) (q (q (q (q (q (q (q (q (w 0x76e4198037007e 0xea431b82c31c39 0x76a336c0d7006e 0x55411b865d0c8a) (w 0xea4599803708fa 0xf8406b82bd0c3e 0x76e01b866d0636 0xf840ed8ed903ad)) (q (w 0xdc1d4866d0636 0x289418d41db81ae 0x150211bc0370472 0xc6c31f867903fa) (w 0x8dc49741fd806e 0x8de01b82e301ae 0x7f431f81930cf1 0x191417183110636))) (q (q (w 0x1ff20c9c1d7006e 0x217215ec8030d2e 0xdc01f88630d2e 0x190c0c9853c8623) (w 0x35c0ed823703ae 0x219c23e89588327 0x24643a88ea51862 0x1df20ebc7030e0a)) (q (w 0xc437c832f002e 0xa3452c87ed00ce 0xa7415082ab04aa 0x33c0eb8295052e) (w 0x21ac0ae81a3006e 0x21bc080899d06b6 0x19141cc89e50346 0x40434b8873133a)))) (q (q (q (w 0x35c0c98b711e26 0x20c40d18037007e 0xc63c58036802f 0x276a033c18f02a9) (w 0xc601b803105ce 0x9c401882e70f21 0xda00bc037002e 0x208c35e803185ce)) (q (w 0xda06bc8310346 0xa64411418f8bd2 0x5c06b80370ce6 0x277400bc8310346) (w 0x21d400b872c8327 0x5e01b80d70326 0x35e49988eb1dad 0x157432384651051))) (q (q (w 0x1bb435785450c16 0x1bbc4b782970eee 0x27720c9c15d1266 0xf1c67d41d790ea) (w 0x19cc3d741db80c6 0x9ac32186f0846f 0x9f401b803f05ce 0x1a5c46342718d7a)) (q (w 0x190c135428d919a 0x17ec3c5826a8533 0xdc01f8673133a 0xaae3d7827104fa) (w 0x20ba1d4c4ed0981 0x26546af89330d16 0xb3c707870f1962 0x20c441181551056))))) (q (q (q (q (w 0xbe431882471042 0xea400b827105f6 0x9a405b80bb04fa 0xaac01b803f05ce) (w 0x79c157829087c3 0x79e01b803f1042 0xf2c1f88203104d 0x29c40ae882f080a)) (q (w 0x1c344b1896f03ce 0x55441582cf0e1e 0x20844188a511046 0x5c13882f9048e) (w 0x2dc05d827d0752 0xdc01f82e704d2 0x1cb205bc3e10556 0x79e05b803703ae))) (q (q (w 0x277c3c882e70531 0x79c13e8037007e 0x2c4466440b7816e 0x1c344ca896f1266) (w 0xdc12982cf0e1e 0xb2451241e782ba 0x9a601b803f058e 0x215421e8a9910a1)) (q (w 0x31fc1ad81dd100e 0x1dc0f3815510c6 0xfc134899d0586 0xc5439685d7002e) (w 0x219a0f3c281006e 0x20a44a083cb050a 0x38e432385f50ada 0x2674438854f1d8a)))) (q (q (q (w 0x5540e781dd0202 0x79c08082c306b6 0x1cb401b83150502 0x1cb411b80370636) (w 0x9a64f08e608203 0x40418d82c31911 0x1ebc01b872d046e 0x233434a88ca8203)) (q (w 0x9c601b892f1e32 0xb84138867312b5 0xda138c03705c6 0x2562142c6731556) (w 0x3a142fc426984d2 0x204c2d683cb05ee 0x1a421e836d0406 0x1e1c1428269112a))) (q (q (w 0x22bc167870f12c6 0x2164462835b04a6 0x191446687f910de 0xdc01f8673133a) (w 0x1cb40808271002e 0xfc07741018f5e 0x3c640f388cc81df 0xc1c17b875f02aa)) (q (w 0x4040a1831b1556 0xc0a134c0370e5a 0xb1c138c14f0c6e 0x552142c037007e) (w 0xa1422a80198032 0x50c555831b04d2 0x1cb40808403006e 0xdc0a18aaa84d3)))))) (q (q (q (q (q (w 0xdc0a18018850b 0x1cb408082850806 0xc6c22a82708033 0x40414280370286) (w 0x21da138c0190e5a 0xc6c22a88cb03ce 0x1a5439681010286 0xb9400c8f1904d2)) (q (w 0xf1200cc03704e2 0x1914417410187e2 0x79c0ae882083cf 0x2142134c037007e) (w 0xda41b783271412 0xd6c2d0855d10aa 0xfc42d88590e96 0x21c2138c99d006e))) (q (q (w 0xdc0aa807705c2 0x12942248e6080ef 0xdc16082870cf2 0x267406b856d02aa) (w 0x1ddc138807703ce 0x7a437686ef0d56 0x8e42eb864504d2 0x1cb410282370466)) (q (w 0x6600b80370032 0x1de41a864d1051 0xbfa00cc0190f5d 0x208463989330816) (w 0x1a1c4a78205105e 0xcdc1ab89711052 0x90419383331732 0x2dc00b803f168e)))) (q (q (q (w 0x263427d84ed10ea 0x209c00c84ff006e 0x37ba06bc0191396 0x6401b8b03062e) (w 0x19440c841e7904e 0x160c0aa4191937e 0x30468a82f50cae 0x6442548c770882)) (q (w 0x79c41389bf06c2 0x21d405b803f01ae 0x6205bc0370032 0x2dc06bc03703ae) (w 0xd5c1f68c10816f 0x301401b41918b22 0x79e3c7859e83af 0x7a64158e0f1a45))) (q (q (w 0x8ce01b8c050031 0x19044c68aaf0cb5 0x8cc11c80d709f6 0x26aa11bc0370032) (w 0x20a44b8855f0d8e 0x101429c847d0932 0x9061d68037007e 0xf2c418855f03cd)) (q (w 0x365429f41e78482 0x146401b80691abe 0x9040f385cc8483 0x8e406b80b7002e) (w 0x16b45e580370466 0x79e00c82370d1e 0x25e441189bb05a5 0x3af441042698dda))))) (q (q (q (q (w 0x307c120826903de 0x5c01f81e70d12 0xb9c11980d7016e 0x8dc01b801905f6) (w 0x34cc00f803a83cf 0x160c345819907fa 0xee0ab815d105e 0x20d414a864d12e1)) (q (w 0x29c4377825312de 0x20dc157803b03de 0xfc41088311046 0xb9c11c8875002e) (w 0x44c12083150286 0x8dc01b823303ce 0x6605b80d70032 0x21b201dc2531ac1))) (q (q (w 0x204205bc8730d46 0x267206bc8170d46 0x33c18841998c06 0x64e129819283cf) (w 0x7be45c86a3118d 0x8ce44986a31131 0x5c4178de90325 0xc4a00bc6450032)) (q (w 0x64e0a18c431d32 0x20c441180171069 0x63c01b82e70c86 0x63e00c8a0e802f) (w 0x63c00b8193006d 0x6435e80190de2 0x2a94346853c802f 0x310c54184370b8e)))) (q (q (q (w 0x5c32286430a96 0x249461f40198d7a 0x64c541853d1a42 0xdc32184ed04ae) (w 0x1a4206874e831f 0xf2c19582bd08d6 0x14fc32e831308fa 0x20ca11bc0370a7a)) (q (w 0xf2c3bc84df01b2 0x129425a8e75057a 0x8dc55484eb09d2 0xa34323882903ce) (w 0x64322818f0622 0xb042304019806e 0x256455881fd165a 0x152c01b81f508aa))) (q (q (w 0x3664ce85fb0c8a 0x398406c867118dd 0x102200cc0170032 0x2a9429c867906ba) (w 0x36742e3868d0d12 0x2a740f082f9062a 0x19cc35e8031002e 0x36601b80190286)) (q (w 0xa5c41584bd0e09 0xda44dd882f02ba 0x364784837d1602 0x25c454e883504a6) (w 0xfc32386431052 0x208c00b814103c2 0x19cc32286bd0062 0xfc4108019006e))))))) (q (q (q (q (q (q (w 0xc63d78019806e 0x36601882f5006d 0x63e01b823d1c89 0x79e11e840307c9) (w 0xda0fac0190de1 0x643d780d90572 0xc477586f081b3 0x6401b801701b2)) (q (w 0x1134173838483fb 0xc40fe81f51482 0x78401b801901b2 0x21d43968017802e) (w 0x5c5074019806e 0x5e00b89dd0032 0x283a00cce630de1 0x311c4ef403190ea))) (q (q (w 0x1a3427f848f0742 0x13ec52286f081b3 0xbe40aa8a9d13ba 0xdc06c85a505ea) (w 0x13b44ef41f58d1a 0x39f437841fd98fa 0x277a120c9d5046f 0x9042768381147a)) (q (w 0x156c51942418d1a 0x8cc0f7882904a6 0x191c2ec80b70fe2 0xfc27683810c8a) (w 0x9a601b887505ce 0x283c27d80db0189 0x1f432381110012 0x20d4135826906e2)))) (q (q (q (w 0x7d412088750c86 0xbd417d803f00c6 0x1a3401b895105ce 0x66c06c8017103e) (w 0x14d424d8dfe818b 0xc5400b881f007e 0x109406b4111806e 0x190c08885e1016e)) (q (w 0xb9c17d83690712 0x207c34689510992 0x21d40cd80d9002e 0x1a3462340d7806e) (w 0xb3c39d83b281b3 0x7bc41482530656 0x176405b87f10466 0xe0441a86450c8e))) (q (q (w 0xda406b864309da 0xb9c01f887501b2 0x2de062819b006e 0x5544ef8d631a4d) (w 0x207c01b82f505f2 0x14d411b40d7802e 0x2de06280b701ae 0xdc44ef83bf06cd)) (q (w 0x6340c581fd0be2 0x16a42d38155153a 0xbd417c81fb03fe 0xdc00b881f0d1a) (w 0x207c55c89dc818b 0xc5406280b7002e 0x2dc55c8031006e 0x207c01b8315018a))))) (q (q (q (q (w 0xbe449040b7802e 0x31601b80b70636 0x16044fe40d78de2 0xb9c00b881f1cc6) (w 0xc6c06b868d006e 0x35e0628037016e 0x35c0aa8e6313bd 0x207c05b831b018a)) (q (w 0xb9c17a82f9002e 0x183441a40b7806e 0x2dd44d48406818b 0x63c31e8d630a96) (w 0x349c7758df1089a 0xbec5208a930b82 0xbe405b815505ce 0x5c40f89dd05ea))) (q (q (w 0x45a06bc6f1006e 0xf2c4dd808d01d6 0x28429c8b1300b6 0x3a7c6d2873d06b2) (w 0xa5c41382a102c2 0x20cc4b880e51c02 0xbec28c8d95105e 0x19145ae887502fa)) (q (w 0x1b4c38789630d92 0xb3c388870d12de 0x20d412981fb0336 0x55469d81270c86) (w 0x5c40f82f9016e 0x191c414806305ea 0x283c01b803f01ae 0x16e06b803710ea)))) (q (q (q (w 0x1a2433c8aa5028d 0x7dc0c689d319ee 0x55469d82fb00b6 0x207c17c8b5d05ea) (w 0x35c01b8a9d002e 0x208401b82e71046 0xbec4028037007e 0x2ae4507405b806e)) (q (w 0x23601b8017103e 0x28601b803f0831 0x66c0508a6b1045 0x16c100815703fe) (w 0x190c41a808d05ce 0x5c40f82f916ba 0x208401b80d710ea 0x75a02dc037007e))) (q (q (w 0x5c40f805b044e 0x26dc40f405b806e 0xbd417c8017011b 0x26ec4e440b7806e) (w 0x1a3c6c2893d02ae 0xbec00b881f170a 0x2dc02d803705ce 0x20aa06bc83504a6)) (q (w 0xdc17d89bb149a 0x2ec472b8d5881b3 0x18d4337853901b2 0x28441480d70c36) (w 0x116c41a8dff0c8e 0x21d402d82e70c86 0x2dc0eb8d3b0586 0x28601b8017103e)))))) (q (q (q (q (q (w 0x5c40f89a903fd 0x116c6f786f081af 0xbe400381c301ae 0x2ae4050805b05ce) (w 0xdc05b8017103e 0x96c706800881af 0x5c40f81bf03f6 0x16c01b82e705f2)) (q (w 0x1b1c2458ae281b3 0x20c441b882b104e 0x34941e585350072 0x1bc402d89d70bee) (w 0x2dc18d803f1052 0x28401b864b0816 0x10ca072c017103e 0x26ec16987110ea2))) (q (q (w 0x17dc69285350072 0x1bc4072845b0336 0xfc414897101b2 0x28402d82e705f6) (w 0x207c18d840b0c96 0x35c01b80b7002e 0x16c1738d510c9a 0xdc00b881f03ae)) (q (w 0x207c1738d508073 0x35e02d8037002e 0x272206cc0a10de1 0x18640ab89bb048e) (w 0x14d43448d85039a 0x37bc2fb85f112e2 0xc6c06c845b0c9a 0x192c2a4803901ae)))) (q (q (q (w 0x16c17382fb007e 0xdc00b881f03ae 0x31c23d4039816e 0x26ec4e483410cae) (w 0x7340ab8e0d02d6 0xff429b85351b0a 0x116c6f785f70be2 0xbe400b881f007e)) (q (w 0x75c02d82e705f6 0x20d412980b70142 0x28437880370072 0x35c00c831a81af) (w 0x207c05081d705ce 0x6605b8037002e 0x107c4dd85e71521 0x36140ab816b0cae))) (q (q (w 0x1bc422d85f11a4a 0xe441a82530032 0x207c01f80a103ae 0xb9c17d82f9002e) (w 0x6605b805b006e 0x64018403993ba 0xfc41080370072 0xdc1738823006e)) (q (w 0xc615f8ec48033 0x1eba01cc84d1635 0x8bc35e405b8032 0x6401b8017103e) (w 0x2de00c86bc8143 0xc6c22a823f16b9 0x28402d8037007e 0x28600b881f016e))))) (q (q (q (q (w 0x2dc05086730e59 0x2d72050c05b0032 0x28402d831b039e 0x5c40f8037045e) (w 0x19cc00c872c802f 0x5e02d80b7002e 0xde38380198d26 0x166c3db867d10bd)) (q (w 0x5c1b787c10f0e 0x1b941a7841080b7 0x6a437486e7065a 0x1e743bb836f0d42) (w 0x1eac0aa40a1802e 0x2de0db8c5b140e 0x221a06bcc211069 0x3664468885049e))) (q (q (w 0x5c44128a4712fd 0xad42dd8e2a81cb 0x301c00b830d0562 0x3b4451140eb8e5e) (w 0x209439188388223 0x5f600b86c2822f 0x9fa0c7c01708a1 0x18e440f41b7802e)) (q (w 0x73e6d488ce839b 0x5c209861d10bd 0x13542dc87cc83af 0x235c44341ef802e) (w 0x94c14f81aa83eb 0x8946dc41818302 0x9640348e0483fb 0x8ce24a883680d3)))) (q (q (q (w 0x20d211bc64f1069 0x18cc41a423f84be 0x97e30c88348483 0x1532134c9431069) (w 0x185c41a426b8bf6 0x9fe308883484e3 0xc32142c6131069 0x17ec136428d802e)) (q (w 0xa6600b852c84db 0x19a2155c0170a51 0x5c33542b5802e 0xaf600b86648573) (w 0x20d215fc0170ccd 0x17ec21742c18842 0xb2621488348587 0x178a17ac6151069))) (q (q (w 0x5c2ef42f7802e 0xc0e00b867e85ff 0x1a02186c0170d09 0x5c2954311802e) (w 0xd062fd8656866f 0xc3a133c2671069 0x5c2f2430f802e 0xd665218834869f)) (q (w 0x110a1b3c5fb0a95 0x5c3d4436d802e 0xdc600b87b086df 0x2e421c2c7831069) (w 0x5c08c43898bf6 0xe8600b87ba8233 0x1ef21f0c0170f39 0x5c3e04407802e)))))))) (q (q (q (q (q (q (q (w 0x106600b87ce881b 0x2ec2210c5fb178d 0x304c41a44258bf6 0x10be00b87e08853) (w 0x1f72219c5fb17c9 0x336441a4437802e 0x110e2fd8cb8887b 0x10c2228c5fb1959)) (q (w 0x10b441a44318bf6 0x118600b873e885b 0x217a232c01710a5 0x5c3eb4499802e) (w 0x135600b85d08937 0x37fa26fc5fb1b91 0x5c2cc44fb8bf6 0x14ae00b88e88a53))) (q (q (w 0x23ca296c5fb17d9 0x5c47d4535802e 0x152e00b89008a6f 0x2412126c0170499) (w 0x5c484454d802e 0x143e00b850e8ab7 0x24322aec0171cb1 0x5c77f4581802e)) (q (w 0x5c38545838bf6 0x9e600b82788b23 0x145a2cccf0b1069 0x5c48e45178bf6) (w 0xf6e00b83da8b3f 0x24f22dcc0170ecd 0x17ec27a45bb8bf6 0x6e00b801a89eb)))) (q (q (q (w 0x1c0222ec01708b9 0x17ec29745c7802e 0x173600b87a48a5f 0x10aa11ac5fb0469) (w 0x99441a442b802e 0x17462fd8b4e84cb 0x9d20bfc01702fd 0x30441a4275802e)) (q (w 0x176600b87c48183 0x1a822efc0170e91 0x5c33b45e1802e 0x17962fd87b48bc7) (w 0x1d822f3c5fb17e5 0x5c39345e9802e 0x180e00b8a6c8bf3 0x1bea299c0170a65))) (q (q (w 0x17ec16a460d802e 0x181600b860485ab 0x29f2308c017146d 0x17ec18c4613802e) (w 0x18562fd8baa8633 0x1aea30bc5fb1091 0x1b4230cc0170bf6 0x183c41a461f802e)) (q (w 0x18c62fd8ade8c1f 0x24da226c44d1069 0x5c24b4633802e 0xd8e00b8362892f) (w 0x1e0231ac0171399 0x5c1394637802e 0x52e2fd814a84e7 0xd5231cc017152d))))) (q (q (q (q (w 0x5c1db43558bf6 0x25e00b8096876f 0x262061c0170185 0x5c0a94099802e) (w 0x18fe49c883482a7 0x4da2fdc5fb0db5 0x5c08d4137802e 0x190649188348237)) (q (w 0x1e22099c0170265 0x5c3b94643802e 0x72e00b81ca8c97 0x299200bc0170821) (w 0x351443f44118fd2 0x8bc018464d9106 0x193e0a78a248063 0x6da32bc1190f91))) (q (q (w 0x101a01ec4d7007a 0x187415f465b8eae 0x199615386328cbb 0x3f426b852905a5) (w 0x21ec1eb84d485a7 0x199e129836e8a53 0x19a620685451c6d 0x2af2335c1190e2d)) (q (w 0x19b6417883113e6 0xdb2337c56f1af9 0x1ecc31646718992 0xd8e12983628ce7) (w 0xc4207ec0fd0855 0x269c1f043118b5a 0x2ab233bcc310ceb 0x35aa33fc1411ad2)))) (q (q (q (w 0x19fc5d3850107d6 0x5c418743eb8282 0x1a061ca89708cff 0x165a342ccdf0a79) (w 0x135204dc1410136 0xe8c1e145978cfa 0x385431d85650ba6 0x159603c820107ea)) (q (w 0x1642343c48506d9 0x754076468981e6 0x14a629487ee81db 0x1ecc3c2828b0c59) (w 0xa7c15286d90d6a 0x53c0d6830a8517 0xc061d683008c5b 0xbec345cae11059))) (q (q (w 0x244234ac6b70d27 0x38414b4697890a 0x104c06e40e19992 0x1a6615787a681bb) (w 0x1fda34dca1707c1 0xaa4187469d890e 0x145628a81b68d3f 0x222a146c66b0519)) (q (w 0x135c17e466b81b2 0x195e32b8d7285fb 0x19a2350c3690765 0x13bc4d646a38b5e) (w 0x1aee20584988d73 0x312235ec645106d 0x19d423446c38c92 0x20a420580c70d86)))))) (q (q (q (q (q (w 0x22429c46c388ee 0x2204325888a8113 0x36e36180da8d93 0x1532361c4c909a9) (w 0x1ec5f7881f1bd2 0x266418d46d180c6 0x107c3bc80888da7 0x36e23b80da8113)) (q (w 0x20f22c6c58d1115 0x22e443688bd042a 0x1bd442b88bb0fee 0x209210ac01909aa) (w 0xf8c3ba46d5849a 0x208c0ae80908db7 0xf844b7882f1042 0x640348ca08123))) (q (q (w 0x94c29540698a96 0x1b9e0678e6c8dcb 0x2aac18d8d5102a9 0x7fc3d581c28dd3) (w 0xc617380308387 0x20ba0ffc64f0e99 0x37942cf85531ac2 0x25c415786e707d2)) (q (w 0x1d4400c87070512 0x1d942fc43e9836e 0x351c73e4553905a 0xf2c48b84c9177e) (w 0xb2c14c82ab1072 0x25c42ef42ab890a 0x267441b45df9052 0x20a441689170c96)))) (q (q (q (w 0x20a462483e88c9f 0x323441143e98cb2 0x176095805c8ddb 0x35ba2f2c65b0bc9) (w 0x13020c0cad50302 0x2e1a32dc4ed05ea 0x340c2fe44f189e2 0x1782377c16f15fa)) (q (w 0x17d2378c5950486 0x12f40db46f787f6 0x182c1938a14897b 0x3c471e46f98aae) (w 0x432078c7db0702 0x5ea086c4c318da 0x6c20bdc931140e 0x4d4412414f829e))) (q (q (w 0xdb43e588da8363 0x4643b182990e52 0x2a241f1869c8533 0x4643b182990c1a) (w 0x155c1a482bc8533 0x252c5df45758aea 0x1bee3a383888d3b 0x5a2f6c4850bd9)) (q (w 0x5e29084cb0692 0x17da1a4c69d1155 0xa3c236422b8456 0x1514467428f88ca) (w 0x7ee45181fa8997 0x1b9a290ca75103d 0x13fc29f469d82ba 0xc9c4f144ff9ad6))))) (q (q (q (q (w 0x110e01f84428dcf 0xaca27ec4fd1cc1 0xcd43a042b38bae 0x114c5658630866b) (w 0x20fc11b8383000e 0xf2c3d044538ca6 0x18c03987c68dfb 0xc02a8c668dff)) (q (w 0x114c03d83830f7e 0x1c0603d83831952 0x318c2b4802f1951 0xc03d87010d52) (w 0x32d404b402f8706 0x6dc4af88250e6a 0xc34461407b9066 0x229c46940978bfe))) (q (q (w 0x36b403983468ad3 0x26c2238c748e03 0x6c425f8125155a 0x12c039838309de) (w 0x212c38081271b5a 0xcd2025cdad00e6 0x4960178aa91316 0x14fa19ac4ef1095)) (q (w 0x1c0419a84bf0162 0x1cc1c181270096 0x1b44417404b9b5a 0xe0c0038a091042) (w 0x36b4370812508a6 0x37a42a6882e8163 0x18c09280731042 0x114c017881f1b5a)))) (q (q (q (w 0x9fc4d241258dc2 0x2c41ab81251692 0x13a44c58aa90586 0x1c37084ed09d6) (w 0x262c5378383098e 0x2c61c186e11552 0xf041e586150429 0x144039800719da)) (q (w 0x19441b389a5083e 0xe0c1ac84c30992 0x207c6d6804b0162 0x1042092c453005e) (w 0xeac03d889104b2 0x207c00c86f50e42 0x25c36d87e680f7 0x1ec22182150dfe))) (q (q (w 0x1440398063000e 0x1bd4058804b1b5a 0x269408c87c90032 0xd64017881f06ce) (w 0x123a039c4530706 0x6437a8275040a 0xccc19280730c2a 0xd9c4d281251496)) (q (w 0x1c26184c90ca2 0x18c017881f08a6 0xe0c1ac8dad00a2 0x1461c184c7083e) (w 0x25c465185b91059 0x20a4058804b133a 0x144003863108a6 0x241c6d5404b8706))))))) (q (q (q (q (w 0x12c02780550706 0x2014495883880a3 0xedc4114073905a 0x207c028807b9062) (w 0x12c08580f3005e 0x12c082868a80a3 0x25c1f9884a812f 0x12c02783c5020a)) (q (w 0x1b5c41640978706 0x102c5508b391072 0x16b454a869b0c16 0x20c44d285a90a86) (w 0xbc40f836304a6 0xf2c471805501e6 0x114c4108097078a 0x414402804f0706))) (q (q (w 0x3584025810b1046 0x38ec004402f80a2 0x18ac46f404b805e 0x13e068845f0f86) (w 0xdbc0db86010055 0xae15780cf0c6e 0x1461548c0d0569 0x1c8a02ac3ef0a7d)) (q (w 0x3124233859f15ce 0x25e41b81190e2e 0x20da058c3551051 0x20940d88105856e) (w 0x49601f80750c92 0x13210acdcb02a9 0xa04026c20100ce 0x5bc00280031a2e)))) (q (w 0x19c13e829a80cf 0x24c40018d17009a 0x1360b78125000a 0x20e2033c4ed177d) (w 0x804102897706be 0x45a12cc16f024a 0x46438b803f08ce 0x4eb))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,216055242899462),(11,117269752542751101043810383),(12,432),(13,29319845736440270149992480),(14,963884132261617799),(19,9335110970919221928151),(21,544998782736719927),(23,14698537099),(24,8892384591956231446688),(25,5679292591859628314865799461519377),(26,1058466322915647630),(27,311),(28,4888647568789136306613495990444237),(29,126997552881715),(30,4612167953620597448730),(31,1581239),(37,1058466873409659014),(38,1058446529491288199),(39,6774564996098088503714114320130071),(40,7626953570371634206016490975977494),(42,1013424279260496014),(44,8634058125027579355278),(45,37783175096033157212422223),(46,842269348055228449),(47,544755278406032920444406988938),(48,74961998034796980729086112),(50,100616656707630),(51,9335137998014946959541),(52,69520835506133846121111594),(56,1085463728873414795),(57,1135030261869314080),(59,933974),(61,128655343083546),(68,557139214337006854426701906062),(69,13909362977973501091862),(70,869293696008683566),(71,9335065932723656450247),(72,8486340043500360687638),(75,9150670542427732500545),(76,113648325319807451179917368),(77,1121520016166494365),(80,1193230080741448620356065272052773300587347978),(82,8486434621845811880075),(84,15101305032),(85,28110587807869520008265734),(86,12282200097),(88,103371644061227081167429654),(91,1058448728514576526),(95,13356005721448724906026),(96,74962403881174953736159346),(97,4612194978517769265184),(98,16443531378),(100,1062978719843835950),(101,1058448727910498350),(102,614088989948012807706455433376),(107,842266599142613106),(108,76171182126824892633342016),(109,1728663),(110,12618090913706902478903),(111,1053957225595887754),(112,93695994037013332176977953),(114,9150666030035837780000),(115,8302021240799134081227),(117,517290348698313165347014245000251636719668),(118,16980517037),(119,76171477090079192420450460),(120,76171182131347190535807111),(126,4243165518152532975645),(128,1085491219147604110),(130,16643530784),(134,8117553791813754781834),(135,119857237680263),(136,9298244509318241591472),(137,1139543211977171104),(139,1441290432109019184),(140,413),(141,37782510824068377324265498),(146,100617059164295),(148,175926222913568),(149,102816082436129),(150,76171477306278366437310632),(151,139104932995244),(152,85771571437601),(153,436899197003243549),(154,9664208929),(155,53332220174353),(157,623992811276126011666770133146),(164,1080969475833340048),(165,123709890822259),(166,222104838832168),(167,8671005642625155195053),(169,940931148534666677370927718456),(172,8670983143871089336523),(175,96768433111086),(177,16322417233370934451429382),(179,1121520013012082833),(182,7707625170971742303089255634182201),(184,136352328237113),(186,74962293205220159091564751),(187,139104060407989),(188,136345952133207),(189,71032878246906568029356166),(190,1441214007528063023),(191,35737886392352),(192,53175488817531951890326901203159859232),(195,9150287690829002579996),(199,62129386946608),(200,614091105900306089425457766568),(201,1139547610023469201),(203,111834272426527463511351346),(204,136895842115635),(211,13355924648406880313355),(213,777458383382388615679209488424),(215,7121253956603356496011),(216,12886081569),(219,428),(220,1058470171138973835),(222,8892389103253648261258),(223,70730646913613845308473515),(225,8633913992795529527434),(228,111834788881267204559659058),(229,2515303550009019421672902249234470),(230,569514684466392648589430013998),(231,9150666053128802877545),(232,9298240006267967332527),(233,5030634339232965133009376467329192),(235,4612231017210795745367),(237,936857583808274447),(239,1135039054674198608),(241,777520040665255826518918438959),(243,1085491218207735953),(244,104580717454789898616406075),(245,1058452027854938254),(247,563013732679770189),(250,886437612163876186140134916160),(252,788223404620783751),(253,11585348008042423607346),(254,1085496714558021798),(255,623996742093032377855052742828),(257,12322906976431257542670),(261,6937153602761000305435512970862614),(262,1819489987075645487),(266,6752310066280643477654),(270,886401642377635721902182555727),(273,123709487816849),(277,1085495067505189033),(281,16643792985),(282,9335169526510873321587),(283,1499250),(285,75264524651092974677385389),(287,102816485367922),(288,134704470073458),(289,8634112159971199967296),(292,72846414644858892733243558),(294,136351656189984),(295,563016481593237611),(296,11437373171306787553299),(299,1139534415481405600),(300,1135007723156463648),(301,932341341543014539),(302,596757829361011390874142089307),(303,1099002567986659442),(304,13577366650333239771216),(306,842273747041992818),(307,102816350888050),(308,842271545871089778),(309,15705333875),(310,819754100241612915),(311,563003285842821152),(312,124808731189362),(313,12885295136),(314,1135043457820663856),(315,1058448728716075162),(316,307045703955184262902547415072),(317,15975402816179129434141),(319,15235440754),(321,1950176290154143782),(322,15235178610),(325,4126125166683064173642484422395012804478689324),(326,4362534960),(327,6936868843000473018281953585455155),(329,544988887400505424),(332,41875550200192758350246065410419646496),(341,7139990065199669933380776849834013),(345,7464550726651088202417856934846512),(347,8120705056),(348,1693419987324829752),(349,936862535235526801),(350,1693419988130267224),(351,1693419988130267192),(352,120410819158130),(354,990912328639144083),(356,120410684416114),(357,106390084357094681826557981),(361,940939013525403961419945697309),(362,7505070978810781986962331767668786),(377,7261360160768925175141195976376392),(378,14161436786),(379,1657386792527724592),(382,104576695600647841765367834),(383,1657386792527921232),(384,139104932995279),(385,1711436585663037532),(389,8486322025807343861928),(390,208915598770268),(391,175926222979104),(392,208923115102324),(393,9187491979582747443345),(396,9335038907277064642675),(398,1085491220020134100),(404,100949475365906288218857486),(408,1058448728581586990),(411,1585320401323032608),(415,72846304045474638944657577),(416,1117019165787865203),(419,15033565217),(420,9335137998015014060238),(423,1657386792259289136),(429,1121528813467689120),(431,68723839205408),(433,4243233054552609906714),(435,15436898419),(438,53332488683552),(439,30790016974870),(440,66526292402226),(442,11437819058456290058278),(443,32039633624114613744893962),(444,6774587279018832520536411041497158),(446,8670987648569691291822),(447,9335110967619747274927),(450,9335133493865563725938),(452,9335169523761758765171),(456,1630361895557537869),(457,12618608887587232473170),(458,1761394),(460,8634112156672665083962),(461,1139531115805499549),(464,66528238829624),(466,1117025214175879373),(468,1139534415481421978),(473,1504246261309063238),(474,1504246261309063182),(476,1932087675817869326),(477,123709890945224),(487,1040428282355720238),(488,12987052816778052313120),(489,8892344074404871397580),(493,1117024664419754081),(494,1747449987371507729),(496,420),(498,1085491219214500000),(499,4612194978516896579613),(500,117655865090103),(501,1013428127551463581),(503,8302030243050049241230),(509,132505379938449),(514,1085494517749522601),(515,416),(518,424),(522,34759827421229969580310534),(524,940939013525403965817992208413),(525,34457559077345613054541842),(526,56831271426894235342291427456484769871),(528,579422437386274564424498511987),(530,8117553798412569755763),(532,986399381619105906),(533,517964540790104090),(534,9003029042994028437618),(535,4243215057748501389391),(536,121510196109427),(537,623994324019996184869802205299),(539,53332220182560),(542,9335038901779036323954),(546,1504317188130594886),(548,1085495068377948360),(550,76473450479738444485828722),(552,6899902034917157068915),(554,1121528811319795872),(557,8634125667475641458857),(558,463901001343385614),(560,481935193277063182),(561,1761382),(562,517972787932479526),(563,16643530809),(564,1540279456911474710),(565,1540279456911376406),(566,1540278906820018198),(567,9187564045424129376432),(584,131954281414688),(587,963870383936430159),(588,63779392733266),(589,4362469408),(592,128104447197230),(595,9150512907648506642489),(598,1558296054712647754),(599,986391134543929499),(600,1558296054712582170),(601,1558295504352788506),(602,1013428676904624273),(603,792729753027223687),(606,517963990765748250),(610,990912328102002771),(613,8855491060922825105507),(614,130300517253185),(618,53332488618016),(621,1837521980522823709),(623,9298239943588489093232),(625,14020088512500382474269),(627,72845455409661261185933454),(632,626472924366164547869290889416),(634,9335169526510470668403),(635,121510733349021),(636,8671010148973494280327),(637,75264192573692291899990131),(638,1121528813467205789),(639,1139534415212970144),(642,1058442131310518414),(643,1139534415279685789),(645,1139534415279947809),(646,68727262158939),(647,7140032177226189398194071995605024),(648,14020088509751603503133),(649,12618554794363924963398),(650,47834259308566),(651,7505115550093174195750185911320626),(653,1711436585998639196),(654,132505379938511),(655,9298217479472999424154),(656,869295893890867246),(658,4612231016110881308737),(659,68727262290027),(660,62266763908449385795026976),(661,58827831918639),(662,8302021239149329752179),(663,100067571810419),(665,48384350666774),(666,436899197002973213),(667,517972787932512298),(669,72846488553457116522037415),(677,26391433527334),(678,463901001410535438),(681,106393736970073104081190999),(685,436899196801646618),(686,34760565381070958293868591),(687,128657490829387),(688,35737819283488),(689,1049465718582927530),(690,5111763977948954719381432126767249),(692,9150638971599937421404),(698,113652235457531251960594505),(699,131957099831405),(703,977347647177023543),(704,106394622638968621897580576),(705,114857251139413284261429334),(709,72846525437937515333279914),(710,9150449799521846689814),(711,8892389116998886039767),(712,63225878470682),(715,4612212999513684181024),(716,623994324019964650324212531314),(718,940943845723931660218104897634),(719,66527433523256),(733,1067473522573025395),(734,37480722275694266527842348),(735,896306371617738378730550288463),(737,1117015858796429344),(739,11807033199941621514272),(740,3506368),(741,8892344070006086434985),(742,50583642456090),(743,1080994218401956027),(744,579422134970316159343226077299),(746,9298240006267967209642),(748,517946396431958042),(751,64684246482192780692684832),(752,58830449360938),(753,486447589735653418),(754,8634058124472252817434),(755,8117553798412234236019),(756,3948067152569081397327),(758,12987052816778589241376),(759,103372308143959300899389462),(764,12987052816778924843040),(765,950359589014364275),(766,71031291808897980798419078),(767,9298240005718076661856),(769,66194370657973198062354454),(770,9298122869238288482336),(772,1121502421832769696),(774,1585320400987488288),(775,8338914725095779025010),(776,13577884581332616077360),(777,13577938677313427013680),(778,6899902032168378056819),(779,76473598008652290116026483),(780,70730646958599258543751206),(783,76169927396920719559032864),(785,1693419988130209847),(787,1117015863359905820),(790,8486344547104082747565),(791,8302025739449415205008),(792,8080637785666051260531),(793,4362534944),(794,13873068562588793446456),(795,66528238829623),(796,1135030266030063648),(797,1085497266461343889),(798,136355885244596),(799,71031291772857637833588850),(800,581898015011997952937150177394),(801,66524816007200),(805,544988887064903712),(806,7342801794834034060705374474338346),(807,8855446079354524549152),(811,68727060914268),(813,9335065931621728469106),(814,13872514559911175979064),(816,8892389095555858817184),(818,4362526752),(819,517946396499173398),(820,517973337956999210),(821,76171477301774764259303488),(822,109416420787241579843117103),(823,108203325485551235583762470),(824,121502545149984),(825,990463861641951598581708652594),(826,343),(827,517963990832963606),(831,11807033205447031529504),(832,12214747159),(833,12987070831177367224352),(834,1013428677307007133),(835,544988887400505376),(836,85219869155383),(837,15033663521),(840,123158188490785),(841,139103254880289),(842,16980377633),(843,4464621029226963460152),(844,563016481593032759),(846,11437526317885521584175),(847,1441218405574565920),(848,1504313881341321286),(849,4612203994514123972650),(850,1441214007527989280),(851,36574175444400737622622240),(852,8486466158039661658246),(853,3416427),(854,17531343052985563827470346),(855,3416435),(856,222652312666118),(857,224851335921670),(858,224853617901608),(859,15033958433),(860,1013430326775996573),(861,116006262300770),(862,1892472),(863,3547451),(864,131955220553809),(865,121502545084448),(867,126457662332999),(868,74961665822190993291083808),(869,37783396492986988307603485),(870,8523382166934332252302),(871,3514649),(873,93698872256067711965380630),(874,136352328237088),(876,220455571390504),(878,3187043),(879,3186987),(882,517972784979566639),(883,1013423729370464327),(884,70729281728434558066852000),(885,13208332681418425950255),(886,15033966650),(887,71032730817071915745009831),(888,69520318695538267999698986),(889,1878064270491967514),(890,3547439),(891,1085497266796888209),(892,61484056442545548688442607980019204146),(893,626472621396740794924316057715),(894,941321049181347888),(899,3547447),(900,1892438),(905,13577348635934797389872),(908,1121502421430042769),(910,12886179873),(912,3547457),(913,1441220604597829680),(914,62266173752290751940788358),(916,563003285842886688),(917,1824024375511933004),(919,224306009833544),(920,138555109056627),(921,109417084915129649931706447),(922,12987016787981905428497),(923,842269349062525062),(924,3383631),(929,12765583798203610259485),(930,1040445325121503367),(934,623996742093032377854448730280),(936,3514711),(938,3383643),(940,111225787599529899735916561),(941,3514715),(942,1139531116678127770),(946,123155772473377),(948,85768417058849),(949,623996742093032377856596467912),(951,623996742093032377856596476104),(952,37783396502000237560561704),(955,3449191),(956,123709286916303),(957,9335137998015013806255),(959,11142315338119445266446),(963,3481963),(971,132503232192657),(972,1020099166546597742856454406176),(975,544971292731113504),(976,563012083009585200),(977,299610809242050439560963653672),(979,563016481593032760),(981,11745468558),(995,747788327911460538984306098190),(1000,138554573168849),(1004,66526963793985),(1005,76171182131347190535807180),(1007,562985691509047338),(1009,1053958323832209555),(1016,1080987069696835665),(1018,7896138809287613046923),(1031,9298167934925336166493),(1036,1058470170803527819),(1053,842273747645841542),(1054,91277847448039477437923375),(1056,106114751733806),(1057,138555109908595),(1058,1058466323519627468),(1061,10470162465),(1076,9150666050929377591440),(1082,139104932995265),(1084,1585403423309398048),(1092,105563586428961),(1095,16644751449),(1102,71032730812578761746538665),(1104,53330676473904),(1105,172634801659954),(1106,544999334170386520),(1107,68727597850716),(1115,995409880751382726),(1124,4612194984014454849553),(1134,544988887400448032),(1137,113813011112078),(1138,1612416773058781282),(1139,28455182449),(1142,9150621011627119288416),(1143,96218677321870),(1144,783720353071489158),(1146,3449209),(1147,3088705),(1148,8633913992795529773222),(1150,13577312604388730871887),(1151,1414189110826254383),(1153,1085481323139809415),(1155,129207046324394),(1159,62126769430560),(1160,544997684231733304),(1161,129207784136843),(1162,8855473062466563088465),(1163,131951059804241),(1164,3481959),(1165,12987070831177165439005),(1167,563003285641101341),(1172,126456119107681),(1173,563003285104230429),(1174,508960090113040416),(1176,1058448728514674830),(1177,11142297321521979711530),(1181,96768432914478),(1183,76171182131347190535807123),(1184,4888640139939974774716667598012592),(1186,1013423728900579470),(1187,11437526296992653131814),(1188,122115527869590047027462184),(1190,563016481593196636),(1193,1085473624478236718),(1194,1139543212648366288),(1195,1013430323420307610),(1196,1085491219751624864),(1198,10537107520),(1199,3514721),(1200,4612231007314721300560),(1201,3481935),(1202,1135043460573380640),(1203,1085491219751575712),(1204,9335137998013403193519),(1205,3514703),(1207,3449143),(1208,14362787863),(1211,1499200),(1212,3416379),(1213,3408064),(1216,102814874558598),(1217,3099395317540793450536),(1218,132503030833198),(1219,1139534415280070816),(1220,1040449725382910154),(1221,1013431426891784399),(1222,139103322218696),(1223,1139531116141191322),(1224,8634062628076712550547),(1227,1013430327178813600),(1229,28723617905),(1230,2039922),(1232,4464634531777360625696),(1233,1085494515534741673),(1235,3449175),(1236,113259563843727),(1238,990912328639144093),(1239,9150666030035837517881),(1240,139103053766856),(1241,3416445),(1242,9150593972441799458873),(1244,106114953126063),(1245,119857236893723),(1247,1085491220020134095),(1249,1139543212648169641),(1250,1058466323049865370),(1255,1058466322848489614),(1257,136905037275306),(1258,119860794843279),(1259,8597218666330316988586),(1266,2039894),(1268,132504104607790),(1271,13208949687213974143014),(1272,8892344071655622312096),(1273,128650578813027),(1275,8634112177563386011744),(1277,932347939015483531),(1279,138554371817676),(1280,932341891634372743),(1281,3481969),(1282,9298172442926029996188),(1285,1058448728111824942),(1291,3449203),(1293,8634058125027579117706),(1296,3039553),(1297,9298244509318241452204),(1299,968388282986643591),(1300,8634062630277010899082),(1301,1058466322848465038),(1303,4612208486566060294176),(1304,846816881224440323224990384150),(1305,12322888959833724805134),(1308,105565331071033),(1311,139099765014685),(1312,76473708761182573151494313),(1316,12765664862997775466522),(1317,76472638732920062094139546),(1319,111225787599529898595065903),(1320,139104395559032),(1321,8633918497494601515146),(1323,1918659564040838266886),(1324,32340684347767820887670790),(1325,132503030800430),(1326,111230473644551600941629537),(1327,9150639008432972570679),(1328,121510599155912),(1332,13651153631026661179442),(1337,138550948733084),(1339,93469629595694),(1341,129207784038539),(1343,9150670557827942711496),(1345,1139547610023583904),(1346,123709622509772),(1350,138553499271261),(1351,1058460275534078091),(1353,1139544862318485724),(1357,16980074529),(1358,2040035),(1359,131954281414705),(1361,986406529451647123),(1362,136904298930380),(1364,123709890977992),(1365,106115020226720),(1366,1013430876934512797),(1367,132506252378321),(1369,1116954836505059360),(1371,123709823721632),(1374,13355929156955920621615),(1375,1540284404713701431),(1376,1058466322915647686),(1377,70730204160208885702017159),(1378,1013430876196315281),(1382,8486488679886492393677),(1383,113813212414094),(1384,1859799),(1385,1117024655493423136),(1387,12618036865563303231567),(1388,1135037413930541228),(1389,138553095626845),(1390,13356005721448725102666),(1392,10469777441),(1394,132502963167313),(1396,74962293209728157436477639),(1397,9298244509318241820880),(1398,12765709902292852490266),(1400,614091105974079552172769075408),(1401,32947139645564275264667654),(1402,8855365002463449587776),(1404,1013430325232271517),(1406,1058470171944280203),(1408,8670987639222433071242),(1409,1139543211977072800),(1421,130307229155533),(1422,13208413754460270772294),(1425,12987016787981905813536),(1426,8671005660219488985293),(1428,61147003124512628533347499552801423432),(1429,986403780672577675),(1430,8707921672962785788108),(1433,132504104632497),(1435,123709354016928),(1437,1139544861982859464),(1443,8634058125577939419334),(1444,9298244509318241714380),(1445,131957302051020),(1449,1085491220019650705),(1450,123708816728209),(1454,136902151184556),(1462,9298240006267967611082),(1463,792729753094414482),(1469,1058466873409667279),(1474,9335151511563212128460),(1475,76473745650166570851860680),(1476,120960977616923),(1482,114852565094406983399596124),(1485,132506990485680),(1486,1085495067505336465),(1489,1630361895557636173),(1490,198465338834984),(1491,123709890822301),(1499,11806479223655571660841),(1501,1711436585662947419),(1502,1085491220020125856),(1503,1139543212648267957),(1504,9335137998014946812064),(1506,990912328974688403),(1508,9335137998013805895825),(1510,120960977551443),(1511,1085496717980852429),(1514,1612416766616059942),(1517,9150598488137800417440),(1518,936862535503962257),(1519,132502963200081),(1520,130306826453197),(1521,986403230916870298),(1524,8486479672687237652682),(1525,1058466323519676623),(1527,113809252556943),(1530,986399382491603098),(1531,13651153627726985224245),(1533,986374640459923590),(1535,1040445877025063113),(1536,9335137998015013798062),(1537,139101174333608),(1538,16980123816),(1539,1842034374364004401),(1540,13208413748962376736809),(1543,114363101986891),(1544,614091105900292572028834799814),(1546,9298244509318241714379),(1547,76171514199766512648708300),(1549,1139543212648243404),(1553,1013430876330262673),(1556,9335151511563212128465),(1557,1067467474789310662),(1559,936862535436583047),(1560,12618090910408166268950),(1561,8301967184405774606478),(1566,1117012018962530509),(1568,1085468127255675049),(1572,16643727447),(1579,37783396502006285545832488),(1581,102816485294234),(1583,1085463728873414798),(1586,981904030141407378),(1587,8486322025257252274310),(1588,896312544523829383),(1590,120960977551507),(1597,932341891634348177),(1598,1139543211708735664),(1599,12953387165),(1600,109413622153383),(1601,1049465169229701254),(1603,106115422888111),(1604,12953542824),(1608,1085497266528592047),(1611,13651113095330338922551),(1615,129205167022126),(1620,986402131404865678),(1630,1058470171944542378),(1633,111829918476942290041921591),(1636,11437499272096421175334),(1640,1135039063265132714),(1645,9298244509316563935374),(1646,1414162722278776874),(1650,8486466157489234174016),(1651,9187491979584358441120),(1653,1049465171377447046),(1659,129207784546474),(1660,79170139185167),(1661,113259361722383),(1662,9298023790046486437952),(1669,1441290432109019168),(1673,101716571013289),(1675,6862977020473640075402),(1677,1139539913509036205),(1681,12766200854575686836250),(1684,12765583798204147130397),(1686,71032730812578761746538634),(1687,1058470170803527855),(1689,1053969871657287846),(1690,101716571029674),(1693,1121502421899878560),(1694,109412029908202684592807978),(1696,623994626140594960057253593254),(1697,123709286916241),(1699,132503232192687),(1701,14362091609),(1703,1085481321395208337),(1704,1053944579802652841),(1705,106390084321065885076029457),(1711,1085491219280551951),(1712,1892466),(1714,8634058125027780444298),(1715,9298280541963685331113),(1717,1013428127618662560),(1718,123158188392481),(1721,1711436585461702748),(1722,1080994218401956011),(1723,128657693171867),(1726,13208386729564038815782),(1733,9298194954321929101383),(1734,4746653365566915461945481910894726),(1738,106113677393936),(1739,869283246352506959),(1754,1035945026109628550),(1755,981870491076845706),(1757,623996742093032377856395141320),(1759,927826745054322822),(1762,1013431426757615773),(1763,842273747646120104),(1768,1058466322848104590),(1775,1058466323049701515),(1777,10403111055),(1778,12618117945200271351830),(1780,131951059410991),(1783,1085495068646301872),(1784,8892393616749014556841),(1785,1040437628540108969),(1787,8080516174183870578843),(1789,16710901849),(1792,11437499272096421175318),(1799,85768014356507),(1800,1013430326641827997),(1801,9150620988537844391975),(1809,792729753027199111),(1810,1824026575072108616),(1811,1837537373954220104),(1815,16980074664),(1820,1121528813467541680),(1821,1058466873409659027),(1822,1058466322915647623),(1824,8892389113150192607367),(1831,8486515704233438339277),(1835,1013430876934668495),(1840,1121528813467697312),(1841,9335137971074227364009),(1845,1085495067438227601),(1851,9187491980133442781341),(1854,1139543212648169648),(1855,1013430876330533009),(1856,1139534415280013472),(1863,7261399777570449922909246547361830),(1864,1085495617529675945),(1872,96768164479022),(1874,108202661326189092844003375),(1875,932341341542989959),(1876,1121528812259319953),(1879,1085496717980688557),(1880,824254950418817166),(1887,113643491624268673533354039),(1888,12550733981),(1890,1135039612953886896),(1891,936862535504150543),(1897,98967926169768),(1899,108203104088588605979025455),(1904,15975961310911032246286),(1908,1058466322579603590),(1909,9335137998015349399721),(1912,1135043453861503065),(1913,9298275991627162722397),(1916,1121502421430018193),(1918,9664471073),(1922,76473450479738993033724076),(1932,9298244509318174482601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2542921 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d43298ce50b19 0x6c438e8167128a 0x81401f8259024e 0x20a401480c70402) (w 0x5bc092804d01aa 0x1c747588a3e8053 0x5fa026c03f0362 0x345c026897708ce)) (q (w 0x81401486490006 0x5bc09289310402 0x1361b981a68053 0x11e167804705a1) (w 0x2aac2fb8195058d 0x107206ac22f0636 0x25ac3a881710f4e 0x4962428961036e))) (q (q (w 0x126a0b7c1cb0cd1 0xee40db411b8236 0x15b42cf41958656 0x9661198436834f) (w 0x253213ac5510c0d 0x1e9c4ae427d899e 0x20841578ae1060e 0x20dc1198395007e)) (q (w 0xb0e157859e856b 0x24442b68e6b1065 0x94c07042c78b3e 0xb4677c8c7e81c3) (w 0x146415a834715c2 0x8e44c48060856b 0x127424f844914c2 0xfc44ac8bbd07ca)))) (q (q (q (w 0x8b432380ee80c3 0x3be093812b0446 0xfe41ff8a851d01 0x3be09380ef09fe) (w 0xe543d380e30ccd 0x34ec18d8837053a 0x257463f8823044e 0x49c077884b05ca)) (q (w 0x20b401f8821060e 0xad441640e3856a 0x2a456240ef8446 0xeea11cc49d150a) (w 0x8e611c853d096a 0x3be077868b024e 0xb943e388a71c25 0x191c37a87d1165a))) (q (q (w 0x35ac4b388390032 0x194428184ef06ce 0xe545d385011b8a 0x33ec01f81270992) (w 0x3bc1a3884b07d6 0x118a071c0e3103e 0x20dc15788331222 0x14f45de847d093e)) (q (w 0x49c077834701c6 0x205a071c03f1042 0xd9a077c81d030e 0x25320c3cf051dd6) (w 0x88c0d842b589c2 0x38e07186b70e3a 0x164204cc0991065 0x353c40f43339376))))) (q (q (q (q (w 0xd5603c881e866b 0xd66031854d103d 0x207a038c071103d 0x54c15f43738462) (w 0x208c1b1883082a7 0x12ec1c64363903e 0x148c186438380ae 0xbfa1d5cc5705fe)) (q (w 0xeac1ef82930cfa 0x1e6c3dc82ad057a 0x101c08c859f1366 0x97440f4293890a) (w 0x10dc572859e84bb 0x116c0e981be855b 0xabc15641bf93ae 0x3c008846483a7))) (q (q (w 0x6b60d6881e801f 0xa5a15ec7ab103d 0x6660ae8ea50332 0x22d21d5c56d0c21) (w 0x2dc40f43b79862 0xee61f4882a816f 0x14423443bb9042 0x14647a896f134e)) (q (w 0x20bc413842f1055 0x19dc10543eb9052 0xfe61d88adc8417 0x53e01f8221029d) (w 0xeda110cd2f103d 0x269c51889a700a2 0xab610282ac80a3 0x20dc0b886a71065)))) (q (q (q (w 0x89431643b7904a 0x10461ef8436844b 0x20e4418841300b5 0x16e41489f31056) (w 0x25e408c87170301 0x121413c4181880e 0xa4e2b7829284f3 0x1bda20ec91709a9)) (q (w 0x1b0403942318462 0x110e45b8b46885f 0x1e62223c64b0e11 0x1c2210fc21f07c6) (w 0x4fc61143e3890a 0x137419b44498a06 0x1a1c41443cd879a 0x47408644538ca2))) (q (q (w 0xe0427689870986 0x262c5ff411d805e 0x67c167445b9552 0x185c6148256833f) (w 0x1b3212bc4ed0226 0x308c0d8446980f2 0x124c594448f824e 0x2ca224ec79b091a)) (q (w 0x24b459183d1091a 0x1a7c42c44bf87aa 0xe442d882fe899f 0x1136520844c8723) (w 0x4fc6a18ab717b5 0xf1a111c5030446 0x23dc15c44dd8a3a 0x2ba44aa44ff861e)))))) (q (q (q (q (q (w 0x8c440f45018b82 0x13241e58b7a8463 0x207a28cc5f90bda 0x1dac080407580ea) (w 0x23722a8c3f119b6 0x127608c892d093a 0x5b6244848102d9 0x54a17fc39705fd)) (q (w 0xd3a0a9c2b10c52 0x11f41e589110612 0x49c28185070a7e 0x255c38e434f8ade) (w 0x141e12181f4872f 0x1a3a0c0c18111a9 0x186c2058b8517c2 0x2aa22c6c6070c16))) (q (q (w 0x16c60a1853d096a 0x1874157808b0c45 0x265c5548ce68117 0xc6c11683468b73) (w 0x1e46194601824e 0xc4c2528aa88c2f 0x2adc20445b18b62 0x55c0fd46298a7e)) (q (w 0x1afc1f0896f052e 0x30ac5a341fb8032 0x319a315c3f50c76 0xbca316c3c918d2) (w 0x124c2084667891a 0x38c14988288823 0xc9432083428927 0x139a1a1c9cf1456)))) (q (q (q (w 0x1f6a273c3f500f2 0xe042d2811d1636 0x1fc1178dee823b 0x2aa442284b506ae) (w 0xd45608b7b09d6 0xd61f8802f1c82 0x354102835907dd 0x50404d83e50a7e)) (q (w 0x211206ac3f1007e 0xe4a1abc9971c9e 0x18a423e839f179a 0x2baa1cfc53d0a7e) (w 0x44c29f8bdb06c2 0xfc4030899706b6 0xfbc1df8be886c3 0x1844ac853f0886))) (q (q (w 0xd9c58043ef87e2 0x37445f780790592 0x110e0178381138a 0x12d616882fb12c9) (w 0x3403780010d89 0x1be25a89ba801b 0x12d607988230886 0x1e4305854306f9)) (q (w 0x1bc4e28dd10816 0x285c25a8d6104a6 0x12d6079882307c2 0x70e03c822d0385) (w 0x1b4c02080a30019 0x57441e845d040a 0xbc0e1881f0346 0x20c41d680831046))))) (q (q (q (q (w 0x1c1c37a806f105e 0x3625a88230032 0x1302020c6bf11fd 0xec02040a38582) (w 0x6401781c3103e 0x3403788311046 0x3202006c823096a 0x31ec2908a2b0312)) (q (w 0xfc0f08079045a 0xf2c3618e3a8077 0x1065158ac117de 0x20bc19c8abf1051) (w 0x207c1be85430dd6 0xf843bb81b70ea2 0x10401d806f864e 0x6240aa403b905a))) (q (q (w 0x80428285211556 0x6260f08079045a 0x2a3c4148ad11601 0xda41b683cb08b2) (w 0x1d0c69484d10a6a 0x6dc3ad82fb100a 0x1762100c1891046 0x29c1bb841b0342)) (q (w 0x17341a68459086a 0x2a3431c8aed0d06 0x1d6c1d682011072 0x208c2ca81b712be) (w 0xec415882d0ab6 0x29e0c4881f001a 0x2f2419389ef106d 0xda41e583c1133a)))) (q (q (q (w 0xbec40287430a6a 0xf843bb81b70eb6 0x18c0d0845c8403 0xda421a83c506ee) (w 0x1a0c2e683cb069a 0x20e4546863915da 0x29c14b82530402 0x1d6c1d6882f02ba)) (q (w 0x6438381b712be 0x20b42ad88230b2a 0x207c006803b1056 0x16446b0403b8312) (w 0xee00688230076 0x70c6a88281035d 0x29e40f852100f2 0x3601d800d00f6))) (q (q (w 0x94c41480cf03f5 0x1fc1648427045e 0xf2c48b8e3d0012 0x374426184c909aa) (w 0xe04411802f138a 0x20a428c86bc8077 0x66c2d583670ca2 0x208c0db895f0bb2)) (q (w 0x146441b407b8702 0xe544ce807f9052 0x257c01d80f300f6 0x324448b403b836e) (w 0x166c26a85ad0796 0x131c26083690992 0xf8450b860b0816 0x20a20d7c4070d56))))))) (q (q (q (q (q (q (w 0x194441b81c386e2 0x6bc4f9882f0c8a 0x23fc4118253103e 0x94c07980190d7e) (w 0x1cc431141af9046 0x4643dc81fb906e 0x20c40d7882c8403 0x3d406986b2835f)) (q (w 0x201426d860301f2 0x20dc17d85f9090a 0x257c1ca899d1052 0x3d60798823036e) (w 0x20a4076864b14a1 0x11741ca8de9010e 0x68c3f3882f107a 0x8b66b080f99046))) (q (q (w 0x263c21e834501e9 0x6fc5a440f581e6 0xf2c48b8acd045e 0x267441488370c96) (w 0xfc40f8d61072a 0x10dc2418e268673 0x21c41486b509aa 0x11741ca8209041e)) (q (w 0x337437a882f107a 0x6435f88230346 0x20e419c8d610413 0x1f9c0d780f5041f) (w 0x34416803b1062 0x8bc0df85f681eb 0x192c41981af8796 0x20bc414883704f2)))) (q (q (q (w 0x207c6b08395133a 0x1bd433d822d007e 0x3d42c8820f0032 0x20b43f3803b1062) (w 0xcca01dc00d1046 0x11ba07ac82305f6 0x20cc1e5822f1556 0x20e40fd8d5304de)) (q (w 0x6dc4af881f01ea 0x1f9c41581190f72 0x6fe17d880481eb 0x3012107c9170a6a) (w 0x20b410782f9030e 0x33220c3c1e11056 0x20bc048815d01d2 0x1af2048c823007e))) (q (q (w 0x1a0c04880e988a6 0x3d40c38839151a 0x6438381b712be 0x3401d882b105a) (w 0x26741f488368123 0xec048882b072a 0x7ec6fd86828123 0x20ac41682fb1072)) (q (w 0x5740e586ea81eb 0x1ddc417866d0a8a 0x68c20386ab07c2 0x164407a89ba830f) (w 0x4643dc81b712be 0x6bc32540f59046 0x2674414864f106e 0x20b401f83951ac2))))) (q (q (q (q (w 0x21c32541af903e 0xe5441e845d1052 0x20dc41181a3105e 0x114c26881be8397) (w 0x83c43a88370396 0x1f9c41580190dea 0x20f4043845c837f 0x3a441740878346)) (q (w 0x20e4546826f010e 0x20c407a81af037e 0x20b441587e70122 0x3400c86f51046) (w 0x354c41c400d8076 0xee41587e71066 0xc6c5558e6302a9 0x2082043cc01045e))) (q (q (w 0x16f2006c03f001a 0x63c17b81c706a2 0x2d7418d8205059e 0x19ec17c849d106e) (w 0x135421d80190d7e 0x37ec0fd4091925a 0x1e6c04881190f72 0x94c08c86c1125a)) (q (w 0x20b4413882f1066 0xde2048c5951046 0x11fc1ea8b230656 0x3404840e98906) (w 0x21e07680868123 0x20a407ac6c7157d 0x6dc3a882010c8e 0x21e1b38087105a)))) (q (q (q (w 0x53c1178b5d0635 0x340438090831f 0x20dc3608446810f 0x24600680870c8a) (w 0x23040dfc6510385 0x24443682530c8a 0x3bac6024091810e 0x20e44b8808a8387)) (q (w 0x191401f8823106e 0x21c04881c30ca2 0x230412983708117 0x1944414808b10da) (w 0x1352043c0870c8a 0x1ad2045c6c1151a 0x23f439786210b66 0x30245d186070876))) (q (q (w 0x24b4591856f0822 0x20cc41b825313e6 0x257c4118827105e 0x1ddc08c879b036e) (w 0x101c35583e1142e 0x246043800d1062 0xca4241800f0829 0x2e8c30586471052)) (q (w 0x24b459189f3009a 0x209c417883304a6 0x6dc4af896b1046 0x101c35583e1142e) (w 0x21c00688310122 0x2b4c4134091905a 0x20b40488645001a 0x70e11786e88123)))))) (q (q (q (q (q (w 0x3b40c381cb903e 0x208c41682010cf6 0x8ec5ae420f9062 0xfc117831b1d8a) (w 0x23fc40f422d90ea 0x208c129822d0477 0x20c400c86bf041e 0x1afc0e1823a841f)) (q (w 0x804129801901da 0x19144188823105a 0x21e0488087041e 0xe5441b803f092d) (w 0x209c6b0882f133a 0x2aca006c087001a 0x21e4138833133a 0x209c41b8497105d))) (q (q (w 0x20b2048c875007e 0x344104087810e 0x3cc03d400d807e 0x1ba03dc3810986) (w 0x273c3f3804100f2 0x1ec26489b10e6a 0x10641681b712be 0xdb41b386511a95)) (q (w 0xe0403d84c916da 0x106419882d0082 0xdb441486470465 0xbec40284d101fa) (w 0x103c1bb406f9046 0x17642ad83df0092 0x383c29a87431a52 0x1e60db875b100a)))) (q (q (q (w 0x1e409e806f0075 0xeb400681b712be 0x20cc41688230b2a 0x20a2020c0411056) (w 0xabc1b8891108c6 0x94c41988370466 0xaec1b1406f9046 0xc9c1e5891701e6)) (q (w 0x121c55f860d0c06 0xfc323882912e2 0x1bc0db895f0ea2 0x2f7203cc041105a) (w 0x1d0c1b183cb06d2 0x4f440289bb0a6a 0x20ac0db875b1046 0x245c32385de81fb))) (q (q (w 0xfc03c882b01fa 0x34020882d00de 0x1be270830c8083 0x20cc4968dfb0465) (w 0x106020882d104e 0x21a403cc2af058d 0x358441b8233105e 0x1044ce8041007e)) (q (w 0x1064168041010e 0x962043c60d00ed 0x3f643a8bc90796 0x94c1b388a30b4d) (w 0x31454941c38b82 0x154c15584c91802 0xbec1ca88051052 0x3f44af86bf0386))))) (q (q (q (q (w 0x294441181b70032 0x2efa062c04101da 0x20a40aa84850ce2 0x294406286511dd6) (w 0x1ba062c04101da 0x4f4402807317be 0x4643e48839047a 0x20dc119869881fb)) (q (w 0x132403d88268387 0x1ca41b681371056 0x1f9c41c81c31bf6 0x3402080c501fa) (w 0xf2c5bd882680f7 0x21e42e181370992 0x6dc4af823312ca 0x31407e87e7133a))) (q (q (w 0x1ee03d800d0082 0x55c6be865f1991 0x207c303822f11f2 0x208c0c389f304a6) (w 0x1ddc00c8707105e 0x294433d83e1142e 0x3e40d740c581da 0x20c406280190dea)) (q (w 0x1e207cc04100f6 0x21d452880f90466 0x1e6417804101da 0x7ec6b388a30615) (w 0x1b94129881f045e 0x1ee400c86bf007e 0x82419c40f98232 0x259207ec7e71072)))) (q (q (q (w 0x208c07c80fd133a 0x1ec03c80411062 0x20142d6806e81fb 0x3f411e813d0c76) (w 0x4643e480791072 0x2e72037c041001a 0x167c1e587e70ada 0x8cc15785c3026e)) (q (w 0x104076887514a2 0x1da03cc06f104e 0x4f4402891f090e 0x3e404383d70fce) (w 0x6dc4af80791072 0x1040068823104e 0x3603d806f1062 0x1f9431381371015))) (q (q (w 0x3bc4270858080df 0xc2a037c61f00de 0x207c117803f14e6 0x300a03cc19b0346) (w 0xf8c2e183cb080a 0x74a043ca5110ea 0x3207cc23d0466 0x21e02080ed010e)) (q (w 0x18dc19c867d1579 0xf7436e81c30a8e 0x1f9c54684d90b86 0x20dc07c845307c6) (w 0x21c41c854f1062 0x1ec00684070d56 0x3432280411046 0x8cc09b87e680f7)))))))) (q (q (q (q (q (q (q (w 0x209c322883701f2 0x36020800d00f6 0x1060db895f00dd 0x18746648275057d) (w 0x34416407b84a6 0x261c23e82c2801b 0x5740ad81aa810f 0x18d466486110c42)) (q (w 0x1afc24b82af0472 0x643cd87b90e0e 0x208c01f82530232 0x15bc04388270b2a) (w 0x3e641b8833105e 0xfc07ec395092d 0x15bc043882701f2 0x21e41b8833105e))) (q (q (w 0x14e40868445104d 0xccc276811d15fa 0x1be40ae8555103e 0x11f441480c71992) (w 0x25ac3838777142e 0xf84488837106de 0xd9c12981b70032 0x20cc417856f1046)) (q (w 0x167a07cc837055e 0x15bc1ca88290916 0x3e408ec2af105e 0x20dc41980870282) (w 0x380406386f8810f 0x6438389f304a6 0x31e1f08a170eee 0x11f46248829072a)))) (q (q (q (w 0x15bc04382af1222 0x208c419882f106e 0x13b4013853c810f 0xae245802a81f3) (w 0x20a209bc0870019 0x64c54180f9073e 0xbc08640f989da 0x33ec2a6413d8702)) (q (w 0x1a84086415b9bd2 0x2a744148afd0d8e 0x365c0ad881f0c8e 0x3e40a0813d104e) (w 0x1d444b5819309da 0x3e6419882f036e 0x267432389710161 0x2672058c03f1506))) (q (q (w 0x504086c9bb0de6 0x101c3a880f90162 0x1632058c823036e 0x13b44ce89f304a6) (w 0x26c08640f99046 0x20bc07c8823080e 0x43605883e1142e 0x209c1ec85e913c9)) (q (w 0x1f9c07c882b021a 0x20cc41788310326 0x2c605883e1142e 0x26207cc00d026e) (w 0x4643dc8837055e 0x4364198837023a 0x476415839507d1 0x43207ec0fd104d))))) (q (q (q (q (w 0x1cc464b413781f2 0x61e411882f13e6 0xca0c9c3e1142e 0x25c46248219055e) (w 0x13242728e7f0fce 0x3844402830d09c6 0x15bc13087130796 0x20e441b88310aee)) (q (w 0x6dc3678833105e 0x20a408c87c90f36 0x68e01f8193072a 0x20140a0857f0d09) (w 0x20dc418882b05a6 0x208c419882f1072 0x6435f81b70eb6 0x68e0d181190f92))) (q (q (w 0xf643f38239092d 0x209c2b781df1b2e 0x20cc41788371062 0x68e0d181ab807e) (w 0x6be1ab849f132d 0x6bc0e9c3331339 0x228c2ea41af8136 0x53c4ce8a9d04a6)) (q (w 0x16c40fdc15b103e 0x89c63f4201905e 0x207c0a78b5d0636 0x1064402816702b6) (w 0x8044158839105e 0x1d6c41181af133a 0x6435f88391336 0x80641981190f92)))) (q (q (q (w 0xe0409e8a9d16d9 0x50c0e981fb0282 0x6435f82010282 0x16e20fdc823105e) (w 0xc3441584c9156e 0x80604d880505a6 0x127c21f89710065 0x149c402838f08fa)) (q (w 0xa7463f86290a7a 0x35cc18d8d3b0992 0x1f9c46482050432 0xce4138833007e) (w 0xc4c2d884c903d1 0x20c4100803302ce 0x13120f4c8390aee 0x2b7430580f306d2))) (q (q (w 0x285c4f982530b22 0x20c420386ab07c2 0x20ac264899d0403 0x50440282d3061a) (w 0x20e4418857703d2 0x1b3c4118833105e 0x6435f81b70eb6 0x7a60fd81190f92)) (q (w 0x7ee4cb84a50b71 0x3407c81e9026d 0x814117835881f3 0xfc42808e7d078e) (w 0x1a241d44137905e 0x2a4c0aa863d089a 0x19e07684ed00ce 0xd241b3844d1809)))))) (q (q (q (q (q (w 0x19e411813700ce 0x2f0460d83f714fd 0x207c4f48248826f 0xabc14a815702ba) (w 0x20bc1f880c50d02 0x643838831106e 0x20c2104c03f00ce 0x209c24b8395018a)) (q (w 0xfc41788370412 0x31600680f900ce 0x14fc59280d50a11 0x1861f88061166e) (w 0x50440286cb0239 0x3401a882b00c2 0x20e4417882301f2 0x125a06ac0c5106e))) (q (q (w 0xf941fe80a9177a 0x476417803f045e 0x28cc0548bbd1051 0x8141f283cb07fa) (w 0x47440f8cfb0a9a 0x25ac413882f03ce 0x1ec1ca411d836e 0x1ee450b8497055e)) (q (w 0x6408c83e10e0e 0x20e441b80d5104e 0x31401f8823105e 0x3561b083ee80f7) (w 0x20a45a48c49034d 0xb4c4158395159a 0x3540a08805055e 0x1d6c41b882307e2)))) (q (q (q (w 0x1afc4188839036e 0x61c08c87c90032 0x61c07e83e1142e 0x20bc41b83e1142e) (w 0x3403d81a7807e 0x2a203dc0c501f2 0x13f4730835b140a 0x208c01a81d2818b)) (q (w 0xd643a80c50282 0x38e42c880a91711 0x66440f822f133a 0x25c436385150816) (w 0x1c1c3bb86471052 0x209c00c83e103a6 0x20bc0628141006a 0xd643a803f1046))) (q (q (w 0x20c41298079059d 0x267441180190d7e 0xd443a80c50282 0x3407c807b006b) (w 0x358412981be80f3 0x2a641b882300f7 0x1f440f40f980f2 0x5ce0b9881e80fb)) (q (w 0x23c20b4c169103d 0x7840e041bf83c2 0x6d60da881e8383 0x207a0e9c1f7103d) (w 0x5ac40f41e783e6 0x7ce114881e82d7 0x207a0f8c1f1103d 0x23bc40f41f793f6))))) (q (q (q (q (w 0x83e0f087e28413 0x207a10cc563103d 0x114440f422798ce 0x8b64dc881e8453) (w 0x207a117cd41103d 0x7e440f423b9a8e 0x8f65b7881e83f3 0x207a124cd13103d)) (q (w 0x321c40f42599a5a 0x9d662f881e84df 0x207a13cce23103d 0x37dc40f42ab9a6a) (w 0x96e12d881e855f 0xdf215fcea7103d 0x310440f42c383c2 0xb3e57e881e858f))) (q (q (w 0x294a169c5fd103d 0x275c40f41e183c2 0x9de13b881e85f7 0x207a194c661103d) (w 0x346c40f432b8e4a 0xce63bd881e8667 0x207a19fc33f103d 0xc2c40f41b98372)) (q (w 0xd164b4881e8617 0x207a1a4c9a3103d 0xdfc40f434d8e8a 0xd663fa881e86a3) (w 0x207a1adc4af103d 0x4ac40f43619402 0xd8e44e881e8257 0x207a1bbc4b7103d)))) (q (q (q (w 0x29440f43798c7e 0x7460e8881e814b 0x207a0f5c1eb103d 0x162c40f413b8276) (w 0xdfe27c881e86fb 0x207a0fec1fd103d 0x89440f438f8e6e 0xe7e2b2881e844b)) (q (w 0x207a018c031103d 0x1bbc40f405d80ba 0x5ee0bd881e87ab 0x207a115c22b103d) (w 0xa440f43d79be6 0x53e0a7881e8053 0x207a1ecc4e7103d 0x18b440f42bb8576))) (q (q (w 0x63e0c7881e87bb 0x207a1efc601103d 0x62440f43e38c2e 0xfa6234881e8313) (w 0x20a21f7c609103d 0xfc1a043f781c6 0x1016349800c87fb 0x101420ac4931071)) (q (w 0x20b441b882f1066 0x1ac44a4441b801a 0x30242d4832f0b5a 0x66c0e281a10dd6) (w 0x11742a682510a86 0x4643e4815d0586 0xf843bb80190e0e 0x6241a341a18702))))))) (q (q (q (q (q (q (w 0x6f41a180630342 0x20bc4118127005e 0x10141fe8839106e 0x3407183f70836) (w 0x68624b88268313 0x20dc417803f0312 0x330a0c4c00d01c6 0x6241dc41bd8e62)) (q (w 0x62600680e3106e 0x94617c8b5d07bd 0x574070c0e11045 0x1c1c128899d105e) (w 0x9460c4800d0032 0x38c1b3843301e9 0xfdc41683e1134e 0x6240068251133a))) (q (q (w 0x267406e83f684a3 0xf844d382511056 0x3760c4800d105a 0x57400c870701c1) (w 0x49c0c480dd031e 0x6244ce882f001a 0x49c34e81ca81bb 0xfdc00c8707105e)) (q (w 0x37420d883701da 0x29c77e40e1801a 0x1dba053c82d024e 0x336c3f383f5159a) (w 0x20f43bf8063010a 0x20bc07180a702ba 0x37400c86f51062 0x38420d800d1046)))) (q (q (q (w 0x20bc071803f0342 0x33aa070c00d106e 0x18ac735809d003e 0x18c04287e707ea) (w 0x57441e877f040a 0x20bc0718127014e 0x37400c86f51062 0x38420d800d1046)) (q (w 0x38c01f88370342 0x267200fc00d105e 0x37441880a70dca 0x3d400f800d1046) (w 0xfdc1f089a7105a 0xdc41fb401f801a 0x35844118253001a 0x7c3228837003e))) (q (q (w 0x3e2006c03f1042 0x4f200fc0790c8a 0x2dec3bc8beb155a 0x216006838108b6) (w 0x21a04ec6450151 0x345418b030152 0x37600f8127014f 0xd5c41780610219)) (q (w 0x38c093800d035e 0x18606e8823003e 0x10640de809b1009 0x1840428d611056) (w 0x1f243ad86bf142e 0x4640db801907c2 0x3441180dd1072 0x68a030c01f07ee))))) (q (q (q (q (w 0x29c00680d503d2 0x7c0308127013a 0x340338086803f 0x49c08e40618152) (w 0x20dc0068079021a 0x7c41b806100f6 0x191405840619046 0x184006887500cf)) (q (w 0x191401a81e880f7 0x186006807b00c2 0x7c04880870019 0x68a00fc07901c6) (w 0x7c0068061034e 0x19c006401f8152 0x19140f44061803e 0x18600f800d00c2))) (q (q (w 0x3403086450069 0x3601f8821003e 0x5c441982331221 0x20b441b882f0512) (w 0x1a5434f401f801a 0x209441b81190e2e 0x10543194035801a 0x1b52030c00d104a)) (q (w 0x38f45fd4067801a 0x1da46b683f50886 0x2094416802f00ce 0x2a343ec4079801a) (w 0x209441b882d00f2 0x17ca03cc00d1066 0x4941e58523099a 0x2b5c2b683a10872)))) (q (q (q (w 0xfdc1028ebf090a 0x18cc14687b90ea2 0x1e44138119036e 0xd441c80611066) (w 0x20dc417882502e2 0xd60068289105a 0x19a030c6331049 0x170409b40678512)) (q (w 0x142c23e89111066 0x3aa03cc127105e 0x18d40a98c5705fe 0x1c5c3dc821b0a4a) (w 0x12042448a031366 0x239c4bd8119051a 0x2094417856f1222 0xf94201813480f7))) (q (q (w 0x216093828d040a 0x1e441c807b1066 0xfdc1448171104a 0xd6006803500ce) (w 0x29da03cc2830031 0x2114284408782ae 0x256429f8b37074a 0xd441b409187e2)) (q (w 0x29e0068824806b 0x1c1c41180cf1c01 0x13c4f240a98032 0x29c15380a8809f) (w 0x2c601a86471052 0x2a940d88b550e39 0x2c44ce40d58a16 0x2db40254035806a)))))) (q (q (q (q (q (w 0x59a025c38101e2 0x59c0d840b1827e 0x386093871d01bb 0x3ae0938e77091d) (w 0x1c72078c00d0d6d 0xdcc1ec40eb81d6 0x3e667e852881eb 0xeda086c15d052d)) (q (w 0x47641b882d090a 0xd2092c3b71059 0x28e405441358ca2 0x4d4414800d106e) (w 0x11c00040a98512 0x15ec1ba81650dc6 0x25e438380d301a2 0x25ec00c836f0b3e))) (q (q (w 0x20e2000c253001a 0x11f422c8a690a16 0x25ec1b780010d5e 0x341448a3907ee) (w 0x1c8a000c82304a6 0x1c8438386bf03c6 0xd40548d60808f 0x2a432280348153)) (q (w 0x11f42b780c6806b 0x47409288331052 0x20dc417882302e2 0x2a601a8289001a) (w 0x155a063c32109e1 0xdb422b849b0bba 0x1ddc2c684c909aa 0x285c4f9860b1066)))) (q (q (q (w 0x132410040d387c2 0x20cc06988390186 0x208c129882f105a 0x191c4148035014e) (w 0x65c4f240c38152 0x94c06180a901a7 0xd41f08a171046 0x2312054c00d0d6e)) (q (w 0x233c4698897097e 0x4643cd87631176 0x49626588c68187 0x20da09ac665014d) (w 0x4de08c87170d3e 0x21ec43f85bf1109 0x4f6441888d110e 0xfdc4118253032d))) (q (q (w 0xf8450b812704ae 0x4fe09a80a9006a 0xd400680eb030d 0x5842b880aa82cb) (w 0x155c2c88d7306d6 0x1b1c0268add08ca 0x151430588271072 0x1aac3bb81190f92)) (q (w 0x285c12983f7080e 0x20c4417883307c2 0xf8450b80a902ca 0xd409a813f1046) (w 0x1b6412a8672809b 0x26c45c340a994b2 0x3c409a40ab8632 0x20cc0008836827f))))) (q (q (q (q (w 0x3409f80d50003 0x58609a804d0a9e 0x4d4026854f0001 0x350c0d84001827e) (w 0x132429e853f0946 0x20c441988391ae6 0x584006813f0002 0x4643e48135024e)) (q (w 0x1b944424001806a 0x94c2958830809b 0x60008823006a 0x5c434b413f933a) (w 0xfdc416882f106e 0x358400f41619066 0x7e000899d0002 0x18a430d83a71675))) (q (q (w 0xe842478ab70a7e 0x20dc23e85030446 0x49c285871d02e2 0xd40008385026a) (w 0x3409f801f0512 0x1cbc2bc859e8003 0x10fc3b88ba30e56 0x85c2938c07029a)) (q (w 0x2edc0a98d730a9e 0x20c441c807b022e 0x5c441b88251066 0x25ec4d986ab0512) (w 0x4643dc8717001a 0x1ee01a813507ee 0x1ec06ec12701b9 0x4d400f800d0e3a)))) (q (q (q (w 0x125415640018002 0x405381391142 0x20dc1448171105a 0x44c1dc401f801a) (w 0x20dc033812701c6 0x15f200fc01f0002 0x81c4994067974a 0x3b4097407b833a)) (q (w 0x7e000801f01db 0x1afc2a2819f0515 0x285c12987770032 0x7c0c9411387c2) (w 0x19944324117806a 0x44c4664139801a 0x66c6b3830a8227 0x44c1af87df040a))) (q (q (w 0xa2441281810c66 0x4e412986590bae 0xd4000801f022e 0xa947474113801a) (w 0x57403d8633053e 0x21c4432839910de 0x1bd400085d7001a 0xd41f087770032)) (q (w 0x2354153804680f7 0x44c03d804d0dca 0x3400c81170cb2 0x11e0788035003e) (w 0x31401a801f030d 0xf8450b80470002 0x7e09a8127003e 0xf141938bd51829))))))))) (q (q (q (q (q (q (q (q (w 0x267201ac51d09ba 0x7e0538137003e 0x11e28e8acd182d 0x212026c0f1003d) (w 0x4144800d02e2 0x13f4026801f014e 0x7c093800d0e3a 0xf92000c001009a)) (q (w 0x200fc40306e6 0x24a44164001813a 0x4410404d906e 0x1ee19180c68003) (w 0x20a42338c490571 0x20dc2b788250caa 0x4643dc882f1066 0x43248001001a))) (q (q (w 0x2766c68a1a810b 0x222454f834f0c25 0x29e419856f104a 0x21604286530001) (w 0x152000c6490001 0x25c41c405587e2 0x6c4224871c812f 0x3c660a83c4818f)) (q (w 0x2442089c5b71305 0x45e41b84671892 0x2094233800d00c1 0x7c0d84061801a) (w 0x100c2818096803f 0x1adc0d8871d16a6 0x34412806107ee 0x21fa000c001010a)))) (q (q (q (w 0x1d44105400d9bca 0x362c2324061836e 0x2042c8cd11aa 0xb9c43d4097859a) (w 0x327c2d5838103a2 0x1a345e241358002 0x18c0ca88290012 0xda416780c902f6)) (q (w 0x464f83670b56 0x221c389888a826f 0x1854157820505ce 0x327c0e88137000a) (w 0xd9c09a80c90b5a 0x4643cd882f0002 0x4de1738000826b 0xe1c2cc4139904a))) (q (q (w 0xabc0b4837904ee 0xb840aa884102be 0x20940008c9f05c6 0x220209ac1350272) (w 0x4d609a803f07b6 0x74417886910499 0x409a830706ce 0x1fe1ca807e827f)) (q (w 0xe5425f80e91151 0x26d403f84a7125a 0xbc4348830f135e 0xc1c2ca84ab0cf6) (w 0x4643cd87630e2e 0x1fe000840d12c6 0x41c10286910935 0xc1c64f82df06b6))))) (q (q (q (q (w 0x1a7c46540e98002 0x1fc348815390b2 0x4fc09a830705e2 0x1fe00081190e2e) (w 0x3a403f828503a1 0x1fe000813f026a 0x10a409fc07d0011 0x327c052838107ba)) (q (w 0x7cc3f841658002 0x3a43cd8dc705ee 0x410288330232 0xccc2d6815f0702) (w 0x3241ea81d10b56 0x1fc09a8c9f06ce 0x1fe03f82370002 0x8841b3823702c9))) (q (q (w 0xb12074c0010702 0x429780bb0d1a 0x240fc8154826b 0x464f83b30fe2) (w 0x1c5c39c88270d8e 0xd6c08482050252 0x209409a82df05d6 0x4dc34886471052)) (q (w 0x16ac19982f106d2 0xd9c06481d1059e 0x4074807f193e 0x1fc324807f133a) (w 0x1b24333843680ff 0xc9c1c883c10796 0x7d4208856f06d2 0x220444182430de2)))) (q (q (q (w 0x1e6c442888b110e 0x10343c389190232 0xbc40004135875a 0x245429b87fa82cb) (w 0xf2c1e082bb06d2 0xe2426484d50e6a 0x263c3ae85cf1496 0x41a081190ec6)) (q (w 0x60616d800082cf 0x61e42e869f11b1 0x20b20c4c1190e2e 0x4d40c0818902ce) (w 0x59e03f81370336 0x2c8c0c7c4a70c65 0x19a42d683890992 0x1d740a981190ec6))) (q (q (w 0x62416d81190e2e 0x23020a9c0010336 0x62638b88570d3e 0x54c08ec11d1051) (w 0x30c08c88250312 0x1fc09b81670cf6 0x54c0b2869082a7 0xd540434153826e)) (q (w 0x216442d87eb0cde 0x6244d782a9043e 0x46438b8825061e 0x4dc348840d1232) (w 0xac40b14087906e 0x126c319869f0436 0x58e08c87170b66 0x540b188fd031d)))))) (q (q (q (q (q (w 0x1e6c2b7866f163a 0x151420689190232 0x46438b8837099e 0x46438b8189030e) (w 0x1a4433d80c3104a 0xbc4043800105e2 0x403f813702a6 0x21e1728000802b)) (q (w 0xc9c1e48aa3027d 0x15142f08b1d06d2 0x6d40cd840d1232 0x16bc15a40c38002) (w 0x23820a9c0c3119a 0x20e20b1c8cb0d46 0x58c0a988290596 0x54e0cd81190ec6))) (q (q (w 0x16d42db85750f45 0x137c48d8c090496 0x236c09285170cd2 0x54c42e88c711b2) (w 0x20c4416808701de 0x246408c87b90ec6 0x66c1f08a17081a 0x73c52f865c82a7)) (q (w 0x1ee442d88d311aa 0x30c26741678232 0x66c08c871702c6 0x4d41a08167030e) (w 0x66c08c871702a6 0x54e07183408187 0x1a8c41c40c38186 0x23341f38894830f)))) (q (q (q (w 0x63e41981870313 0x4c20b1c16311b1 0x3bc0c781318256 0x66c418882d010e) (w 0x20e20c9c0010186 0x137c24c419f849e 0x28a4205819f024a 0x58c0c780ef020e)) (q (w 0x19a20d0c00102ce 0x20ca0d1c8b90bfe 0xfdc413882f043a 0x59c0b181a30342) (w 0x66c0da80c30326 0x30e000840d1232 0x57c1aa82050565 0x64e337815714ee))) (q (q (w 0x20dc0c9824f1199 0x217426f86228343 0x1ee43cd88370342 0x68620689190232) (w 0x4643cd856f14b9 0x4c400041898312 0x144424681128263 0xf4448d8c090496)) (q (w 0x49428b84df079a 0x217444c88c711b6 0x4643e487630312 0xf8450b840d1232) (w 0x23647798b228227 0x3bc09881131136 0x20c441681a1010e 0x5406181190ec6))))) (q (q (q (q (w 0x1a7c43140c380fe 0x1c5c092c24f01b2 0x1fc41b81670232 0x54061834101c6) (w 0x221c4d7830e802b 0x1c5c1a080e3002a 0x28a200ac0c30232 0x316c16f82290bf6)) (q (w 0x25c37640c38002 0xd54264841c8313 0x14dc1b488e3084a 0x1ec0cd8831105e) (w 0x62417886910156 0x400a807f0c8e 0x61c4174015905a 0x1fc03dc8311066))) (q (q (w 0x22ea00ac0150336 0x8fc00040ab8346 0x6861708000830f 0x20d1c2eb0001) (w 0x6cc00041a785d2 0x6ce0dd8000835f 0x20ddcc9f0001 0x42c00041bd84d2)) (q (w 0x42608480008217 0x2083c1070001 0xb6400041cb85ba 0x40e0818000839f) (w 0x207fc0ff0001 0x25c0d441e385be 0x6b60d680008353 0x20dac1b50001)))) (q (q (q (w 0x99c00041e985c6 0x806131800083eb 0x2103c2d70001 0xbb4000420b85de) (w 0x7de0fb8000842f 0x2107c20f0001 0x35c000421b858a 0x87e595800081af)) (q (w 0x2110c2290001 0x9640004223845e 0x32e06580008453 0x2117c9ad0001) (w 0x371c000423384de 0x90e6ef8000847f 0x2126c0970d59 0xabc00042519912))) (q (q (w 0x95e4c0800084a7 0x212ccec10001 0x784000426385a6 0x99e40c800083c3) (w 0x2132c2650001 0x2644000426984ee 0x9de194800084df 0x2064c0c90001)) (q (w 0xd1400042838672 0xa2e50580008513 0x2146c3510001 0x38bc00042a5978a) (w 0xabe1ad8000855b 0x2158c3310001 0x3abc00042b38c2a 0x4ae0958000856b))))))) (q (q (q (q (q (q (w 0x215cc3630001 0x2a6c00042bb95f2 0x97612e80008587 0x2162c3790001) (w 0x74400040a5814a 0x7ae0f5800083a3 0x209dc13b0001 0xdfc000401d803a)) (q (w 0xb4e62d8000859b 0x204bc0970141 0x89400040a1871e 0xb5e35c8000844b) (w 0x2018c0310001 0x20ec000405d80ba 0x5ee0bd800085b3 0x216dc39b0001))) (q (q (w 0x1fc4184001816e 0xda40c084c2816f 0x2c8c2a284c90bc2 0x4643b18827105e) (w 0x20b405b80150336 0xb6c41c40159066 0x20bc29b86a306d2 0x5441988310d22)) (q (w 0x560c4807f0336 0x124205bc20902a9 0x68c05b82db86aa 0x126c57a42dd8416) (w 0x1e6c2d981c505ee 0x7e424842df8232 0x42400481a302aa 0x1a4416e80c30216)))) (q (q (q (w 0x2da0fcc1650416 0xb7616982bd857a 0x2b741aa836907b9 0x20c43ac85450fce) (w 0x2094417882d1072 0x1e1c08c879b1066 0x62400a81f9081a 0x10bc41642e180fe)) (q (w 0x7e417080c3020e 0xb8603f8189002a 0x20e408385450b39 0x20cc4188691105e) (w 0x62400a81f905c2 0x46420687c90f0e 0x4dc36a401580fe 0x6f4164860e83f3))) (q (q (w 0xb2c40241bd8142 0xe5441488371072 0x2382165c82d010e 0x47205fc8d3017e) (w 0x1d8c16582e1872a 0x26740fc80150232 0x7cc1bb4015802a 0xb8e09b811c8597)) (q (w 0x20e2172c1650e39 0x20dc41788330526 0x4c2149c82107ee 0x4ac6b64115822a) (w 0xb9e0c486b68263 0x195400e4015802a 0xa7406d829a803b 0x55c1b48633098e))))) (q (q (q (q (w 0x23b44fb86190bc2 0xf6c16c81091176 0x8dc09a801d0142 0x6d40cd8833007e) (w 0x87432a889e81b7 0x246445d88b9043b 0x23044498237081a 0x20cc03f80db07b6)) (q (w 0x4240f140db802a 0xbc00e82d90012 0x224c10e88ba85d3 0x24641ed88c11172) (w 0xba411b8833081a 0x192403f801501b6 0x5401f86b7002a 0x21c1cf8146802b))) (q (q (w 0x8944f48031026e 0xa9452d8c7c80ff 0x8940d1834102aa 0xfb42c4822a81b7) (w 0x3a420a3c2a509ee 0x86c2f3822b0846 0x17e432584c90796 0x5540a38829106e)) (q (w 0x1d8c0508225034e 0x125444541478232 0x203c1b681710c66 0x36c0a38341084e) (w 0x6ec00a807f0142 0x13041e586c280ff 0x36e19d841f078e 0xd020a3ca5b06c1)))) (q (q (q (w 0x32a41bd832501b6 0x5403f807d1206 0x20a40bc839280ff 0x296c63e84c281b7) (w 0x68c27a81550716 0xc920bcc1b50376 0x3b142c48bf51b76 0x107c0d3815514b6)) (q (w 0x5e40da81bb1452 0x126c07c421d844a 0x1d3407cc20506e6 0xba60dd81550342) (w 0x87417482cb00dd 0x36c213800902f2 0x4640db87630ea2 0x20b403f8a290816))) (q (q (w 0x6ec0da8015044a 0xf1c1e5807280df 0x209203fc07d0676 0x1fc1a0411b8236) (w 0x1be0c0806e80ff 0x14744818acd0649 0x19d406d417980fa 0xb04416800902f2)) (q (w 0x54307840b0592 0x15240378395036a 0x90412f406f8376 0x51c0bc81550582) (w 0x60403740db872a 0x3e4440406f840e 0x8144f4849b028f 0x3a40f18107055e)))))) (q (q (q (q (q (w 0x27a0bcc3670506 0x2e7418281230242 0x13cc13b813a813f 0x62c04f83fb0126) (w 0x8ec0aa821b02be 0xacc16989a90176 0x104416409f8002 0x27c083825306e6)) (q (w 0x324141837d02f2 0x1bc00a822506ce 0x4a4412404181d2 0x143c41641218e42) (w 0xe5441481210eda 0x27a41b98a5b055a 0x78c08382af040a 0x90c13f82668247))) (q (q (w 0x8f40b482c51dd2 0x7d411d815502be 0x3a40208123030e 0x1060378015044a) (w 0x131c17d83bd0455 0x2ec11d8155016e 0xacc06182d303c6 0x1fc0044123844a)) (q (w 0x42c083823b0346 0x1bc09182530212 0x55203fc041002a 0x1fc07c81798346) (w 0x27a40838225105a 0x104091825314b6 0x9ca020c01500de 0xabc03fc20513d2)))) (q (q (q (w 0xbd410f40f983c6 0x24ec0b4800900a6 0x7d411d815502be 0x1bc02080f9030e) (w 0x1ada020c015044a 0x1be093801504ee 0x1bc0b4c0310d6d 0x10600a8041024e)) (q (w 0x62e0dd809f04d1 0x11f44b886c708d5 0xa1c14087530cf2 0x27a441483050242) (w 0x62c0838253040a 0x274c037828306fa 0x191c11281bb01d2 0x10400a899d153a))) (q (q (w 0x69c302861880df 0x15b41de8ea102ae 0x17c40aa83cb17c6 0x191c1128d670bea) (w 0x1bc4442418b933a 0x79c65483690936 0x174c0c5820513d2 0xc0402383210646)) (q (w 0x191c11281230336 0x54020899d00de 0x20e408d8804808f 0x62e0c080468237) (w 0x94a0fac225025d 0x54023818b00fe 0x11e00a80f5068e 0x17c463683a30841))))) (q (q (q (q (w 0x55452d858718fa 0x1fe4ce86470346 0x161411885bb0649 0x146b38ec5039a) (w 0x1744514842300fe 0x8944ce86470442 0x126c0d381468317 0x8144f48a5b1da6)) (q (w 0x1744211807f0316 0x89411081231452 0x10400a899d0c8e 0x46a03fc06f008e) (w 0x41c0c4882d025e 0x54112807f01e6 0xdcc0c5407f8082 0x6243488d6d020e))) (q (q (w 0x104037804700fe 0x19240264015802a 0x19414d4015802a 0x22020c74d03fe) (w 0x34f44154047803a 0x1be4188827105e 0x4dc0b286910da9 0x49434f885c80ff)) (q (w 0x59c09a81630237 0x66c00c87210312 0x48e1b3807f03a2 0x22bc46685af04f9) (w 0xd540438d6c824b 0x121428983271436 0x20c408a816301de 0x6dc3a8812307ee)))) (q (q (q (w 0x66c05581b5002a 0x48e1b3807f03a2 0x63c09ac08701dd 0xfdc24283ea828f) (w 0x58c0a3818b81c6 0xd9c0e880ab1062 0x64390811a8157 0x10343c3813d028f)) (q (w 0x2ac0b0816702c6 0x1fc0e8819b0246 0x492055c01506ce 0x2eec46d41238326) (w 0x20b409188b309be 0x20dc1b381d11062 0x1e6c3e4840d1232 0x44c09a41238232))) (q (q (w 0x62c41b836703a2 0xd9c0e88831105a 0x20da089c123106e 0x10343c3813d028e) (w 0x5841b381d102ce 0x1fc05581230226 0x62417040ab802a 0x1fe03f82930156)) (q (w 0xb4c004807d0579 0x1fc41640ab81ae 0x44e489822880ff 0x48e410879f1049) (w 0x20ac40289170265 0x40b28355104a 0x3cc25e882a824b 0x6ec2d58369024a)))))))) (q (q (q (q (q (q (w 0x49609b882906ce 0x78c19382db00b1 0x65c2098247051e 0x4dc41088311056) (w 0x6dc3a88829105e 0x49609283e1142e 0x10ac26881651009 0x20a409280f31056)) (q (w 0x8a2092c99d0c8e 0x2a74099c1130442 0xb7c0d44147933a 0x34f436f82030086) (w 0x267400b896b0f0e 0x10dc26a81b7081a 0x20bc36088311056 0x51c09b8833104e))) (q (q (w 0x5e00a807f024a 0xf2c2cd8355181d 0x20c42bb803b13e6 0x1d8c41788390c72) (w 0x74420687870232 0x267400b801506ce 0x5400b808b00fe 0x74200bc82d05ce)) (q (w 0xee4ce813706ce 0x55405b89d51385 0x1fe0dd82890346 0x27a40f589d50bed) (w 0x2094390830e8117 0xc0c04587d502e2 0x1cc42d585ad06fa 0x20e40dd83670b4e)))) (q (q (q (w 0x20a2092c22500fe 0x2bb42fc8369120e 0x1c5c38f875512be 0x6240b88825061e) (w 0x20e409280ab01e6 0x6ec41b882b15b6 0x5c112807f014a 0x121c00d4125802a)) (q (w 0xda44158adb0826 0x2a7432385ab1052 0x1fc0dd8125133a 0x20b400a8017044a) (w 0x9dc19a8d6c8037 0x6ec00b801b024e 0x4961b381328037 0x24c142832b04d1))) (q (q (w 0xc2c2fb80230572 0x254c0f5827705f6 0x4ce09281bb13d2 0x5400b801b0daa) (w 0x5400d8125133a 0x1d412b82c4828f 0x1a446b6807104ea 0x6c0928133028e)) (q (w 0x6e00b80150376 0x5c112812f03f1 0x89417d8a2280e3 0x97432188248267) (w 0x5c41b882b1072 0x208400a801b00e2 0x27a46b38250802b 0x51e332882480e3))))) (q (q (q (q (w 0x7d403881619042 0x5600d8017002a 0x6c00a812702d1 0x5e0268015802e) (w 0x5a00dc0ff0011 0xf1a00ac0150c92 0x5e2a280f111ca 0x210a026c20b02a9)) (q (w 0x5421382a50752 0x5a651c809881e3 0x3c605080f10681 0x1f24264851b1071) (w 0x17ec08c84c10752 0x3c441b82d303c6 0x262c26040f1802a 0x39c19d83c70112))) (q (q (w 0x3c403e83411952 0x1bec2614089802a 0x8b413c40e789da 0x6ac00a418b82aa) (w 0x58c08d866a831f 0x1c5c0cd818f02ce 0x5420f80e70232 0xacc0dd85d11452)) (q (w 0x3c400280890442 0x79c0f8802c8237 0x2b645758b9b06ca 0x46c557831d1552) (w 0x6b423b847108ea 0x1744514841f01ce 0x1415982210376 0xb600a808901e2)))) (q (q (q (w 0x2263bc8c2f0649 0x222051c4e90145 0xe540de8e4f00fa 0xbc07480ab0a92) (w 0xb3a051c0150146 0xb5a073c24304fe 0x8ec09d81d104e2 0x8c0af822d03aa)) (q (w 0xb4c32d80e7058a 0x540dd800104d2 0x39e0da81bc8047 0x152407382f503c5) (w 0xb72078c02d0046 0x3c4263805380a6 0x152407380d70012 0x14e206bc02d0046))) (q (q (w 0xe4a06fc4c301be 0x28a42058675111e 0x20a401180d70006 0xe01680a3072a) (w 0x1a3429c81590681 0x35e17d8dee805b 0x275401681d10476 0x42d580c905a6)) (q (w 0x3c61b381bb024a 0x2e1422782070179 0x11e42398e570646 0x359402c898d08ea) (w 0xd5407240bd836a 0x2f409dc1370237 0xc00a80f10682 0xf4c0478b46817b)))))) (q (q (q (q (w 0x162047c3f1046a 0x2f4050807d0676 0xc0788341011e 0x193444240bd802a) (w 0x46438b81370cfe 0x3c40cd840d0f0e 0x36d42e54159802a 0x2f40ac416388f6)) (q (w 0x66c03d40bd8006 0x5407880bd02b3 0x25c42f741678006 0xe42e9418f9052) (w 0x79c11185f519d6 0x1544608807d03a6 0xc078816707e2 0xe605e81ad002a))) (q (q (w 0x288c3a6818d1d41 0x10343c3806e817b 0x3c40cd803902cf 0x20c201cc0150006) (w 0x55c419882f0cde 0x8cc206891902be 0x64e56182be831b 0x3c401c818d106d)) (q (w 0x63636a8003002a 0x65e09b89e90265 0x13411d808f02c5 0x2a1400280bb0166) (w 0xacc16981e30682 0x2ce00a80f1046a 0x5c43d3879f1119 0x2bac4df847d1042)))) (q (q (q (w 0x48a05dc3f10322 0x65c0598133040a 0x3c401c8837031a 0x20da01cc003002a) (w 0xc059c3950776 0x3f441b40038072 0x48c41b4039905e 0x20ac2bb85e281fb)) (q (w 0x58e4188839104e 0x6366f785891281 0x20bc413855f0329 0x1d3405e818d00c6) (w 0x2aa05ec829002a 0x60400140ab814a 0x6a603e8a26831b 0xa2c774802108f5))) (q (q (w 0x254204824506a6 0xd0401385390a7a 0x3a400a8283026e 0x3240ec8cf70b56) (w 0x163c29c402186ce 0x7441be85eb0682 0x94c25c84bb0042 0xd9c00a85ab0192)) (w 0x15bc30940218212 0x4643cd882f1066 0x4f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,129202952192046),(1,9150620988540126085152),(6,846816880412463828408159698966),(7,517972787932028935),(10,15436873774),(11,59488064575352934304170806822050816103),(12,432),(13,86322065784966),(14,13893034119),(15,8892344059008016302113),(16,5030619483045393515362184309137454),(17,8671005662964643414062),(19,9298240005718479413296),(20,1058469619772219438),(21,66528171712567),(22,344406966199372034822441739481401678807155),(23,14698537099),(24,1085496166010060846),(25,517275725750593207057682235802172733235307),(26,7261726632733512506316498951528486),(27,311),(28,1117019165250994290),(29,9187559541825978507310),(30,4612167953620597448730),(31,1581239),(32,343045836812815443501566690359688878538798),(35,113811735593098),(37,9298240006267967594703),(38,16980017320),(39,6774941331079104661892101759754263),(40,69955653855569445169670854628402978838),(41,914324193180475438),(42,1085491219147260046),(44,8634058125027579355278),(45,76170960693850508305948751),(46,85766269419553),(47,544755278406032920444406988938),(48,69521278336062065973321750),(50,100616656707630),(51,36271907132028932963270696),(52,69520835506133846121111594),(55,109416420787298211269074986),(56,9298280541963685470254),(57,1135030261869314080),(58,79724190687278),(59,933974),(60,117651502719014),(61,9298240005718479364138),(62,113809051148334),(63,9335137998014476812334),(66,623992510446709197962950139942),(67,1581213),(68,8301989710103445618823),(69,72846451646451025207369774),(70,869293696008683566),(71,5132063720829772887312685743071347),(72,5111781311226158132898731801182364),(75,145657968840508864789558749023282349096970),(76,113648325319812956455591992),(77,1121520016166494365),(78,579425459663930110096941596806),(79,23021338347662120861714298893850554152079328174126),(80,94018043166766),(81,8486488676034577055790),(82,1035941725963640878),(83,7464521016093134045603817484771361),(84,33798608172834084827045338062267115496124772057094),(85,69520872399636294305464366),(86,12282200097),(88,136904298438801),(89,136354073067634),(91,810742502336348206),(93,1544941102841195610536275449526089064380376990117720883232),(94,41875712501564385193219985909965226030),(95,896344759919890009515996299306),(96,74962403881174953736159346),(97,579422134675060176569446064174),(98,1135044011470102688),(99,1139534414675968033),(100,129758144512046),(101,129203757498414),(102,614088989948012807706455433376),(105,111834825846870677289590834),(106,1139547610023460897),(107,596756620472148312038458081326),(108,76171182126824892633342016),(109,40047658886844524638794262576947413038),(110,1121520015159566369),(111,579423948580465091055545696394),(112,136904298725409),(113,1761313),(114,9150666030035837780000),(115,68312389252331040823722030),(116,1058472370967797806),(117,1121520016166486049),(118,16980582641),(119,9298276037809067155484),(120,5030619483045615038427252411752494),(122,1085481321864765486),(124,8892317029714341773344),(126,1116998272918356000),(127,10537361555),(128,1085491219147604110),(129,10537361547),(130,16643530784),(131,14698127515),(132,14698111123),(133,14698111115),(134,11437445226701466755094),(135,119857237680263),(136,9298244509318241591472),(137,8670987648019868114990),(138,53329401225245),(139,1116954836907778113),(140,413),(141,614090802672542331809812561952),(142,74962256262186366578114592),(144,238057152708640),(145,864791192133828640),(146,71032878386531351086915630),(148,175926222913568),(149,9731162145),(150,76171477306278366437310632),(151,139104932995244),(152,123158187589665),(153,623994626214575594434670706734),(154,9298276037811550183452),(155,2072769),(156,2072640),(157,626472622134588026676394180640),(158,60152678570769512973758263831053623360),(159,932325396812218414),(163,12885352480),(164,1080969475833340048),(165,123709890822259),(166,222104838832168),(167,1058472369222688814),(169,1117019163639832609),(172,9298240005718479822963),(173,8855364976075572961327),(175,96768433111086),(176,12886392864),(177,9298240005717674803242),(178,2072733),(179,8634112174270958166058),(180,7626810007715084200258584684994675),(181,127004935774254),(182,7707625170971742303092005419884601),(183,307043890308155370335036063782),(184,136352328237113),(185,127004801294382),(186,74962293205220159091564751),(187,139104060407989),(188,16979951784),(189,8671005642622873157678),(190,1441214007528063023),(191,35737886392352),(192,1400987),(195,12148170866),(196,1835201),(197,7121253954952344166446),(198,9150620988541266935840),(199,103372308144013733100675142),(200,614091105900306089425457766568),(201,579421832480444702469806678062),(202,463918595677175822),(203,72846414743941933228703790),(204,59489240974877389944358554225391034390),(207,1134973634269290603),(208,1581237),(209,2072757),(211,1482909),(212,968388282986586158),(213,623996742056138889710318239937),(214,11611234350),(215,15772000427),(216,12886081569),(217,15771984011),(218,11476754478),(219,428),(220,1058470171138678830),(221,15771983918),(223,770194710715220015),(224,1053936882281431087),(225,1116961434782933047),(228,111834788881267204559659058),(229,12013887643),(231,1466523),(232,1135039063265132590),(235,4612231017210795745367),(237,936857583808274447),(239,1135039054674198608),(240,1053940179675463727),(241,11946770586),(243,97318255845422),(244,1581229),(247,563013732679770189),(248,97318256042030),(249,97318121644078),(251,113811265773614),(252,139104865402912),(253,1121520016971915424),(254,1085496714423746606),(256,12282388627),(259,1466539),(260,93469830922286),(261,2072749),(262,1819489987075645487),(263,128657021624367),(266,6752310066280643477654),(267,1417373),(268,1049465718582886446),(269,120960977617043),(272,819739803905843246),(274,1085493966248714286),(275,8486322022506594091054),(276,8670987648019867975726),(279,120960977617053),(281,12953460782),(283,1499250),(284,1013428126611669137),(285,132503232192558),(286,792727003308638254),(287,100617327837352),(288,134704470073458),(292,101716235460654),(294,1918668573440794230794),(295,563016481593237611),(296,1581224),(297,986385086827159598),(299,10537361542),(300,1376413),(301,932338592696590382),(303,1099002567986659442),(304,13577366650333239771216),(305,8670793958046955520046),(306,100616723710066),(308,129204562903086),(309,15705333875),(310,819754100241612915),(311,1053962723153600659),(313,12885295136),(317,15975402816179129434141),(322,15235178610),(325,129203958825006),(326,1139539913039519790),(332,41875550200192758350246065410419646496),(341,101716369686574),(342,2072744),(344,129204428587054),(345,819748601005752435),(346,132506923581613),(347,8120705056),(349,123709756276893),(352,120410819158130),(353,2072609),(355,1085468126920122414),(358,1058472915756965934),(360,136902150955153),(361,12148097178),(362,7505070978810781986962331767668786),(363,123709756686493),(364,100617327558790),(365,8855369506066163679264),(366,93468824289326),(369,76473708756672925471784992),(370,16980115489),(377,7261360160768925175141195976376392),(382,104576695600647841765367834),(389,8486322025807008301102),(390,208915598770268),(391,175926222979104),(392,208923115102324),(393,9187491979582747443345),(405,62266173729764506728448046),(410,1085481321059459118),(411,1585320401323032608),(415,72846304045474638944608302),(416,1117019165787865203),(419,15033565217),(420,1085494515199189038),(422,1040445324785672238),(426,113809185431598),(428,7896138809286270738478),(435,15436898419),(441,132503030603822),(446,72846525437937515333238830),(449,1053958324973297819),(452,9335169523761758765171),(458,1761394),(459,8302021227051547312161),(468,1139534415481421978),(469,13577884630263567867952),(474,1504246261309063182),(487,1040428282355720238),(489,8892344074404871397580),(491,1040437628204556334),(496,420),(497,8301967184405774606382),(500,8523382166934332252206),(503,1121502421430042670),(507,704545),(508,896306371543924375888534757391),(518,424),(528,579422437386274564424498511987),(533,517964540790104090),(534,9003029042994028437618),(536,121510196109427),(539,53332220182560),(548,1139534414675681425),(554,1121528811319795872),(558,463901001343385614),(560,481935193277063182),(562,517972787932479526),(563,16643530809),(566,1540278906820018198),(567,9187564045424129376432),(583,1013430876330524705),(589,4362469408),(592,128104447197230),(598,1558296054712647754),(600,1558296054712582170),(601,1558295504352788506),(618,53332488618016),(637,75264192573692291899990131),(638,1121528813467205789),(639,4464580488581832179744),(643,7261696920056801808792437280784448),(646,68727262158939),(651,7505115550093174195750185911320626),(653,1711436585998639196),(655,9298217479472999424154),(662,8302021239149329752179),(665,48384350666774),(669,72846488553457116522037415),(677,26391433527334),(678,463901001410535438),(680,623996742093032377857737351310),(686,34760565381070958293868591),(687,128657490829387),(688,35737819283488),(692,9150638971599937421404),(698,113652235457531251960594505),(705,114857251139413284261429334),(711,8892389116998886039767),(715,4612212999513684181024),(728,9187491979032991629457),(737,1117015858796429344),(739,11807033199941621514272),(740,3506368),(741,8892344070006086434985),(744,579422134970316159343226077299),(752,58830449360938),(754,8634058124472252817434),(758,12987052816778589241376),(765,950359589014364275),(777,13577938677313427013680),(788,72543851202616101191286928),(791,8302025739449415205008),(792,8080637785666051260531),(793,4362534944),(795,66528238829623),(796,1135030266030063648),(797,1085497266461343889),(811,68727060914268),(818,4362526752),(820,517973337956999210),(821,76171477301774764259303488),(834,1013428677307007133),(840,123158188490785),(846,11437526317885521584175),(847,1441218405574565920),(850,1441214007527989280),(852,8486466158039661658246),(856,222652312666118),(859,15033958433),(861,116006262300770),(867,126457662332999),(871,3514649),(874,136352328237088),(883,1013423729370464327),(885,13208332681418425950255),(890,3547439),(894,941321049181347888),(899,3547447),(908,1121502421430042769),(910,12886179873),(912,3547457),(920,138555109056627),(921,109417084915129649931706447),(936,3514711),(941,3514715),(946,123155772473377),(955,3449191),(963,3481963),(971,132503232192657),(975,544971292731113504),(976,563012083009585200),(979,563016481593032760),(1016,1080987069696835665),(1056,106114751733806),(1061,10470162465),(1082,139104932995265),(1092,105563586428961),(1106,544999334170386520),(1159,62126769430560),(1164,3481959),(1173,563003285104230429),(1181,96768432914478),(1183,76171182131347190535807123),(1187,11437526296992653131814),(1199,3514721),(1205,3514703),(1207,3449143),(1208,14362787863),(1218,132503030833198),(1219,1139534415280070816),(1230,2039922),(1232,4464634531777360625696),(1236,113259563843727),(1247,1085491220020134095),(1250,1058466323049865370),(1258,119860794843279),(1266,2039894),(1268,132504104607790),(1272,8892344071655622312096),(1273,128650578813027),(1279,138554371817676),(1282,9298172442926029996188),(1291,3449203),(1293,8634058125027579117706),(1296,3039553),(1300,8634062630277010899082),(1303,4612208486566060294176),(1308,105565331071033),(1316,12765664862997775466522),(1319,111225787599529898595065903),(1320,139104395559032),(1323,1918659564040838266886),(1324,32340684347767820887670790),(1325,132503030800430),(1339,93469629595694),(1341,129207784038539),(1350,138553499271261),(1362,136904298930380),(1364,123709890977992),(1378,1013430876196315281),(1383,113813212414094),(1390,13356005721448725102666),(1400,614091105974079552172769075408),(1401,32947139645564275264667654),(1409,1139543211977072800),(1433,132504104632497),(1445,131957302051020),(1482,114852565094406983399596124),(1486,1085495067505336465),(1511,1085496717980852429),(1530,986399382491603098),(1531,13651153627726985224245),(1540,13208413748962376736809),(1544,614091105900292572028834799814),(1566,1117012018962530509),(1572,16643727447),(1586,981904030141407378),(1601,1049465169229701254),(1620,986402131404865678),(1630,1058470171944542378),(1640,1135039063265132714),(1650,8486466157489234174016),(1653,1049465171377447046),(1659,129207784546474),(1660,79170139185167),(1661,113259361722383),(1669,1441290432109019168),(1681,12766200854575686836250),(1689,1053969871657287846),(1711,1085491219280551951),(1712,1892466),(1717,1013428127618662560),(1718,123158188392481),(1721,1711436585461702748),(1722,1080994218401956011),(1723,128657693171867),(1738,106113677393936),(1739,869283246352506959),(1755,981870491076845706),(1759,927826745054322822),(1777,10403111055),(1780,131951059410991),(1783,1085495068646301872),(1784,8892393616749014556841),(1810,1824026575072108616),(1831,8486515704233438339277),(1845,1085495067438227601),(1876,1121528812259319953),(1890,1135039612953886896),(1891,936862535504150543),(1899,108203104088588605979025455),(1904,15975961310911032246286),(1932,9298244509318174482601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2542921 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x814013813f0aa1 0x42c00a883704a6 0xc0c680210212 0x93c42e402783f2) (w 0x256430885b10c6 0x540d58169106d 0x4fe08c87b903f2 0xc0c68021004e)) (q (w 0x8144f481228043 0x841298027906e 0x912010c18d0006 0x824158810f0892) (w 0x2754016412382f6 0x74409b820b0246 0xb61b380c90b56 0x47c1df8db708f5))) (q (q (w 0x163c0ba82270862 0xdf41a08d6b0352 0x33dc064802d07e2 0x2941b380150b56) (w 0x89c19d8a1a805b 0x47e1a0813b014a 0x2960528193044d 0x15d40eb84d305e5)) (q (w 0x27cc2b78b9503de 0x20e439888331056 0x246408f882f1062 0x46420687b90f92) (w 0xd0208fc837075a 0x2ea047c015011e 0x4cc10289e914b6 0x20dc016811f011e)))) (q (q (q (w 0x840c68003002a 0x23c092813e811f 0x8ec19540bb8042 0x2bc40bb810f0806) (w 0x132400a834102ca 0x6dc3ad882b1a46 0x157c2cd85ad01e6 0x1e1c41789f3104e)) (q (w 0x47e0928831081a 0x16c57883cb08c1 0x71c04b8043023e 0xe7420784170b5a) (w 0x27cc259859b0992 0x20ac2af806f1a46 0x2ec4178831104e 0x6dc206875b0f0e))) (q (q (w 0x634010808f024a 0x8600180f3002a 0x20942b78c4909fd 0x20cc414882f1472) (w 0x20dc0108137072a 0x23e0a483048087 0x53c0d0808d02bd 0x1a7c2ac882502ae)) (q (w 0x6420687211232 0x20bc41088330ade 0x20dc02181d10a86 0x51404840438376) (w 0x27a411d81a7011b 0x89403f80f501ae 0x540dd80e90086 0x62c1f980e48087))))) (q (q (q (q (w 0x97c22582410a72 0x1f404484e90582 0x4241ca8e4f0142 0x10c0e581ad0a92) (w 0x2cc00a80030042 0x36c05040898042 0x2460e581ad0212 0x4dc58181650289)) (q (w 0x79c05e4097802a 0xe5404880970aa2 0x540d6808901ea 0x10c2a480210006) (w 0x81411982728113 0x246044800304a6 0x20142ed84d70619 0x21c0ef86131072))) (q (q (w 0x20ac072856f026e 0x1f24419882f1062 0x29408c83550f36 0x22441b80430122) (w 0x2e463289be8123 0xa1c07c80c1085a 0x35c1ca823b030e 0x10c2a480890122)) (q (w 0xe0108003002a 0x32425c85eb0c5d 0xdcc4f481070b56 0x342a021c1bb04a6) (w 0xe2044c8371472 0x1c72001c0210006 0x8c08382530466 0x6ec00180e30682)))) (q (q (q (w 0x49401680f08043 0x8e01081bb002a 0x2ac1428a7b0451 0x840dd800104d2) (w 0x4dc06340218046 0x554420831a8047 0x6ec0a781a10556 0xe60f981b0805b)) (q (w 0x8f40d3821702aa 0xb4048c71d01fe 0xc09381bb0042 0xb60a980028043) (w 0x21c04bc3e31095 0x332055c127014b 0x49c24786850a62 0x2e638e80b381c6))) (q (q (w 0xc01080a30156 0x52016c02d002a 0x2ca051c127014a 0xb4051871d020e) (w 0xb60108003002a 0x141a00fc127003d 0x41c38e40a399ca 0xc409b81aa814b)) (q (w 0x29a05dc127002a 0x29e41788370256 0x2ec00f81190f36 0x840168003002a) (w 0x35c04f808a8007 0x32409b89e906fa 0xec0a782690b56 0xd9c00180150376)))))) (q (q (q (q (q (w 0x4dc038807a8043 0x22e001819b005b 0x320c27d409f8042 0xc5c18a84c102be) (w 0x78c0fd80050bf6 0x27c06182b305a6 0x27e0108003002a 0x209a05dc2330615)) (q (w 0x2ea02dc82f00b6 0x135c32b40bb87de 0x20ac41c8833100a 0x5040cb81371062) (w 0x27cc39940bb8176 0x2f641788271056 0x8404f808b0175 0xc4ce80150006))) (q (q (w 0x66c0dd802c8043 0x10c01d402d8006 0x94a021c003002a 0x5400181fb062e) (w 0x20e2045c021005a 0x542d888310066 0x6dc3678003026e 0x10c04581190f92)) (q (w 0x9ea019c02106ce 0x93412582a10c4a 0x2b740c181c50092 0x20144f982610f42) (w 0x1ec41c88331b2e 0x20bc4108831104e 0x1e6c3c3808b0066 0x4dc00c8119081a)))) (q (q (q (w 0x841b38043020e 0x12643a80708067 0x8400180430066 0x27a406b403386ce) (w 0xee00a803b0226 0x20e440282fd1051 0x5404d86471056 0x6dc3ad813701e6)) (q (w 0x2f401980030042 0xec09b840d0f0e 0x841b3802d0066 0xcc01d80490006) (w 0x840018367005a 0xc3a010c003133a 0x844108825054e 0x212a010c0190e42))) (q (q (w 0x150429e8aa907fe 0x212a016c1270576 0x2a94554871d158a 0x49c15d802d094a) (w 0x3ac04d8096805b 0x540018021024e 0xee0f481548067 0x20e2021c1a107de)) (q (w 0x35441988310cae 0x49c29e84c90086 0x10c024801e8087 0x840168033024a) (w 0x14ca019c0150006 0x2a944b880610dce 0xc019802d08fa 0x38c1fb8127002a))))) (q (q (q (q (w 0x16c442540218042 0xc010899c805b 0x202401e888c8007 0x86442887b10fe) (w 0x55403282490535 0x6ec0b281a31b6e 0xcd412c808c8067 0x77401981d1058e)) (q (w 0x3240dc82d904c6 0x3a411b83670c92 0xc00a8029007e 0xd9c53d40338376) (w 0x4134826505b2 0x6ec00180150052 0x4240858008807b 0xc00a80290087))) (q (q (w 0xd9c11b4029807a 0xcc00180290226 0x108c1c44029807a 0x1ec019c4ed0752) (w 0x547278d750336 0xb640f180a10caa 0xc11b801d005e 0xf600186490052)) (q (w 0xfc0da82db0139 0x96c16c4049803a 0x55432a804903c6 0xf4014820b0346) (w 0x78a024c003003a 0x8140fb82d902b2 0xfc024866b0936 0xc11b8029003a)))) (q (q (q (w 0x2b2024c0030c92 0xf402480eb0166 0xc014803f002a 0x108c52d85ca807b) (w 0x1261d481a3009a 0x15444ff81e70be9 0x78c72780a10092 0x7401782d90caa)) (q (w 0x12600a83f10006 0x17da030c6550005 0x18404e8ceb03ce 0x3044001801d036a) (w 0x78a038c01507e2 0x17dc4c2808b847e 0x12403882c70322 0x12600a83f10006))) (q (q (w 0x124038c6490005 0x30f201ec029007a 0x130c06f838b0882 0x28a4030801509da) (w 0x12a406f4049836a 0x35cc2b4408d9552 0x10842648583010a 0xa6c0ab808d063e)) (q (w 0x20cc00a8633053a 0xb6403081190f92 0x28a4050842304de 0xc01f866b036a) (w 0x2162a480e70092 0x21409382bb0e39 0xf4001803f002a 0x174411b40858052))))))) (q (q (q (q (q (q (w 0xc0da8085000a 0x216014803d00c2 0x80431880530ba1 0x184042826503c6) (w 0x14e0018029007a 0xf40018167046d 0x2160cd80530052 0xb0c24d820502bd)) (q (w 0x8fc032865505aa 0xfc10581e3048e 0x9941f08a1700a6 0x2360148003010a) (w 0x4f441b80e3056d 0xfc132840d0f0e 0x214132808d00b6 0xc014803d00a6))) (q (q (w 0x16e105808a80a7 0x14e001864900a5 0x10343c3804900dd 0xa401e8003046e) (w 0x296c10a40498336 0x2d4100804103e2 0x8dc0308a290ba2 0x1bc0da81ad0006)) (q (w 0x10343c3819b0092 0xf40018053046e 0x814096403d8052 0x16c020c8250936) (w 0x7c014803d058e 0xc00a8053007e 0x60401ec0030c92 0x14e051888a8093)))) (q (q (q (w 0x14c24d820504a5 0x2464024803f0caa 0xf40148003081a 0x9246f1829a80a7) (w 0x68c0aa8065016e 0x82c024803d039e 0x294029405b8006 0xfc084810b008e)) (q (w 0x24ea023c003007a 0x19ac24d820505b6 0xc014805b007e 0x6c05640538092) (w 0x7402980e306b2 0x4f200dc003007a 0x16c023801b020a 0xfc014840d0f0e))) (q (q (w 0xfc00a80a70006 0xa400181190f36 0x10200dc003046e 0xb1c15682c7007e) (w 0x12401f801b003e 0x1c400a80030052 0x164193818e8007 0x624328811c802b)) (q (w 0x20b408a81348037 0xc00d8131026e 0x20dc0cf88308037 0x4dc4198269003b) (w 0xaa41b480be8053 0x46c31987871952 0x9a43358095081a 0x19442968b4b0066))))) (q (q (q (q (w 0xce41982690006 0xc328811b0029 0xcc13481b70ea2 0x560cd801b0052) (w 0x108c05783e900bd 0x17400184ef05ae 0xc328852d0cd6 0x2e4011812704d2)) (q (w 0x6d400d80150156 0x12842c9401584d2 0x1f41e3856b06ba 0x540508173067a) (w 0x3584134800304d6 0xa436a40158006 0x58c09383968037 0x1adc17282690336))) (q (q (w 0x358400a80290036 0x81c00ac1e30006 0xf5c169803a8037 0x1a7a014c01b0006) (w 0x208402888250e36 0x5144b8898708fa 0x27143288829023a 0x1341e781f31352)) (q (w 0x20dc014800302ca 0xacc16985fb0002 0x722019c0150036 0x209441c869f1442) (w 0x271432888291042 0xb4c2fd8837048e 0x1062b3815e807b 0x744169815503aa)))) (q (q (q (w 0x11e001801b0066 0x20402381f3079d 0xacc0028033007a 0x5400180010442) (w 0xb72000c0290036 0xce014801b0236 0xf610582d302a9 0x20dc06c869f0129)) (q (w 0x1c8400d8029007a 0x26a2000c0010032 0xf3c1368a7703e6 0xcc000815102d6) (w 0x600d80150006 0x5541aa82171111 0x401482d305ba 0x4ac4d440158036))) (q (q (w 0x6c00a82dd0566 0xe41e740158002 0xc0148001002a 0x60018d610036) (w 0xc09b8f1904a1 0x5636a81bb0002 0xcfc00dc1a702a9 0x7c3488d6d01ea)) (q (w 0x5409380e30062 0xc0dd81ad04d6 0x171429d40158002 0xb4c0aa823b03fa) (w 0x5400180010692 0x201426b8a2e803f 0x5c441588390e62 0x8647624029904a)))))) (q (q (q (q (q (w 0xd2401e82d30476 0x7c00a80030002 0x10aa000c0031ac2 0x3bc415883909ae) (w 0x7e0c08000802b 0xce32885e51051 0x1c6c23e80511041 0x51400685c7130e)) (q (w 0xb8c090875312e2 0xf3c10286511052 0x68c05b815506aa 0x95c41b81370416) (w 0x4001834d0086 0x6840aa400d803e 0xd540ea808f07ae 0x33442b38a7702be))) (q (q (w 0xc1a68257001a 0x2006c01f0002 0x17b441640398086 0x514314403d8fe2) (w 0x4843b6803d09da 0x4dc14686511052 0x41298205020e 0xc00f8837059a)) (q (w 0x18da01cc00d0072 0x20a441087311892 0xc41b80390ca2 0x7cc6df828a8073) (w 0x159c065403d879e 0x3401e82ac808f 0x1260018001003e 0xe4014c2510051)))) (q (q (q (w 0x7c006803d04ae 0x3602480030002 0xb34087808701c9 0x40018039001a) (w 0xe61a68008801b 0x1d469983ab104d 0x240b98a77004a 0x81401c81190f36)) (q (w 0xc084810b04a6 0x96006801f0002 0x82c0d1811b016d 0x40c01c403d826e) (w 0xf400a403981fe 0x9401c86511052 0xc00080f3003e 0xc00680250066))) (q (q (w 0x1fa006c00101e6 0xe400140158416 0xd3402180150052 0x7c00683490002) (w 0x31244d040158006 0x20a4398882502e2 0x26140bc88370ca2 0xd24000825313d2)) (q (w 0x96001801f001a 0x5401280410225 0xce0018001003e 0xcc1b98dbf008d) (w 0x400a80250226 0x6a00ac00d0006 0x540b9810f03fa 0x341a48001004a))))) (q (q (q (q (w 0x10a00ac003003e 0xab200dc003069a 0xe600180338692 0xe400d83490051) (w 0x7c1a68257001a 0x3200dc0010006 0xa6001801f0066 0x86401880931739)) (q (w 0x199401040319276 0x3fc4d488210062 0x3cc001893b047a 0x54006801f0002) (w 0x9c01480250036 0xf5c128400d801a 0x7c00080910006 0x194c0018d61001a))) (q (q (w 0x600186450006 0x20aa001cde900d1 0x20e441b851b09ae 0x3bc08c87c9001b) (w 0xd9c0258015810e 0xbc006401b826e 0x1f2404381e101de 0x4136801b0232)) (q (w 0x24fc00a400d826e 0x7a40e0401586ce 0x40068007002a 0x8e41a04007826e) (w 0x1c00181890286 0x622003c0010336 0x2bca006c7190286 0x12b418680fb01ee)))) (q (q (q (w 0x20ac20984d705fa 0x21c0058839100a 0xeb40d985950012 0x1f240db875b1052) (w 0x4dc02586470232 0x20b2004c00706ce 0x26c1a3882b0532 0x135c256400b9052)) (q (w 0x20e4402882b0826 0x6fc35483690016 0x1d6c0068009000a 0x12c3238829036e) (w 0x1c09b800106ce 0xa002c1af02aa 0x6bc0aa8005001a 0x1ec003819b0002))) (q (q (w 0x3342001c19b026e 0xc002c13706ce 0x91c00e8516800f 0x1c1f08a17026e) (w 0x432003c00303c6 0x191c43188cd12e2 0x132441888331ae6 0x25bc08c87c90436)) (q (w 0x34a004c00107c2 0x91c00483e1142e 0x4dc15981e3041e 0x40018007000a) (w 0x1676388268007 0x1e125829f0521 0x208441282a702f9 0x408c87171066)))))))) (q (q (q (q (q (q (w 0x3b40fc40038006 0xc442d340098006 0x37c42d181008017 0x147c415850d105a) (w 0x357c4f8400d9072 0x20c0e1882d1b2a 0x1174031800d19f6 0x4643e4800b0336)) (q (w 0x1cc441c8b3302aa 0x41a0882f1042 0xc1b382b50012 0xa8c148400d8daa) (w 0x11452b40158496 0x19a42f0800f0b6e 0xf2c2e1401b88ba 0x8146f786630bee))) (q (q (w 0x4c2a68827052a 0x6c52c8011065a 0x181c00a856d04aa 0x57476b8c090dd6) (w 0x20dc418883913e6 0x103448c882f0e62 0x41f08a1712de 0x24001800d1042)) (q (w 0x37bc65e8638801b 0xf2c1b483b5104e 0x8140cd846f0b56 0x161c417854d08ba) (w 0x622008c2b502aa 0x4a200dcb331bde 0x7608c87170422 0x1f9c00e801b1049)))) (q (q (q (w 0x10da00dc5871d52 0x357c41684d5009e 0x209c3cb846f0796 0xad40aa801b19f6) (w 0x340db896b0022 0x41b380030012 0x78c2d18bf4803b 0x357c20080730c72)) (q (w 0x1e5c23785f10796 0xa5c123801b19f6 0x25ac4b78011003a 0x5742c381b707c2) (w 0x415a882f02aa 0xc006800906ce 0x60c0ce80668037 0x130200ec54d08ba))) (q (q (w 0x166c27985970d76 0xda431c882d00e6 0x5c1e483cb1abe 0x10343c38919006a) (w 0x27cc41c88310002 0x279200bc063105e 0x2fdc00e80170d8e 0x3b5c37583270696)) (q (w 0x20c441c89f302ba 0xf8448c8a17105e 0x175c000801b081a 0xc00686590012) (w 0x1a7441b40099042 0xf844b7882107ee 0x1ada006c001105e 0x3409780c508aa))))) (q (q (q (q (w 0x49c1b382b502aa 0x4dc5998110801b 0x29643d3816e802f 0x28e414a80d108be) (w 0x103448c80151812 0x119419783e112de 0xfd46b6401582ba 0x740318055078e)) (q (w 0x5c4128015000e 0x15b41a58827064e 0x27cc76b855d08ca 0x24644b7800d1062) (w 0x20bc0ae840d07c2 0x2409383f71042 0xe00185d70002 0x66c16940098342))) (q (q (w 0x560ae854a801b 0x18ec1fa85a30789 0x20840048146802f 0x20bc00680148013) (w 0x3600188210002 0x20940ae830900f1 0xc00081a1105e 0x34004882101c6)) (q (w 0x11bc6af81888007 0x2659988210022 0x2439881810015 0x4644b587c91072) (w 0x6840018001036e 0x604668400986ce 0x2600183670012 0x20a426483d31519)))) (q (q (q (w 0xda44158a490962 0xc07985ab197a 0x1f9a005c367179e 0x8141088063002e) (w 0x2c0cd801508ba 0x222005c82f0002 0xda40ca88290c8e 0xd9c22e819b0b56)) (q (w 0x2c41381190e2e 0x441785c90eb6 0x11b2006c009104a 0x33c14a81710332) (w 0x209c417815d0d8e 0xa4412a86b08023 0x191c07e8171041a 0x1ac03680111052))) (q (q (w 0x1c0058827001a 0x1d443ad891912de 0x5742e4840d07c2 0x24000882f104a) (w 0x1a94419400b9042 0x46438b8009104a 0x8e2004c0010016 0x2e041882d1b2a)) (q (w 0x2942006c1370011 0x243c41982b50d3e 0x3441281190e2e 0x208400483670002) (w 0x3612a8a588013 0x7430e8c090c0e 0xf8450b8bf708ba 0x3b5c0ae84650696)))))) (q (q (q (q (q (w 0x442008c40d1232 0x3b5c2b6854d040a 0x1ca00ac40d1232 0x35dc1c1838d045e) (w 0x5e1e583f100ae 0x18c0ed83c9159e 0x3b5c2b68e6b002a 0x1194193840d1232)) (q (w 0xa5a00ac15d1062 0x20a44b8832f001a 0xcda006c15d08ca 0x1774006800b1c4a) (w 0x257c00c854d1dc2 0x11941a5896f036e 0x1ec0ce814d02ba 0x285c41c89f317ee))) (q (q (w 0x3b5c419857307c2 0x2420689191062 0xf0a006c001105e 0x3403181e50dfa) (w 0x20cc03d8add06d2 0x10343c38003002a 0x1194193883913e6 0x20bc0ae80091062)) (q (w 0x24ac40240158002 0x33e41d7800b010e 0x119419685d70022 0x32005c00102ba) (w 0x20a4005883307f2 0x1e1c00a88270d8e 0x119441c89f3081a 0x20bc0ae80091062)))) (q (q (q (w 0x4c14a400b8002 0x25bc00e80111472 0xd2c1f08a1717ee 0x246476b815d08ca) (w 0x5c1e3400d881a 0x1582008c3c9159e 0x209c1d885a103ca 0x175c00680630022)) (q (w 0x103441c89f30f0e 0x5744188465064e 0x12006c825105e 0x15341b483b10796) (w 0x20cc1098add149e 0xc9c0058825001a 0x27cc41c815d08ca 0x1e6c001882f1062))) (q (q (w 0x2420687870232 0x5bc23240038002 0x5fc0c280a8800b 0x285c00781e50f3e) (w 0x6741f087771dae 0x1c1c0ae8007000a 0x4c358400b8032 0xaa44a3829504aa)) (q (w 0x7b4109820d003a 0x1c1c37a80070016 0xd2c00281a50032 0x11941f087771dae) (w 0x20c44f9813902ba 0x4001867b105e 0x20a2001c8210012 0x191441b86510056))))) (q (q (q (q (w 0x70c41640038006 0xe0018820800b 0xadc41240078c92 0xc0038837007e) (w 0x1e093802c8007 0xa004c03f01b9 0x59441c400b8d6e 0xac410400d8f4e)) (q (w 0x194c00183f7106e 0x56c410400f8c8a 0x438e80b10012 0x20cc412800b022e) (w 0x3c417800307ee 0x20dc0b688a48013 0x3ac41c87310132 0x3c41780090046))) (q (q (w 0x20cc08c87b90f92 0x2c412800307ee 0x119c624800c8013 0x2438e84fd106e) (w 0xfdc09388250016 0x1c6401d40098006 0x2e09381a10eca 0x2e00582d1068d)) (q (w 0x20e401f80051041 0xc4a002c00b026e 0x1c4258a050296 0x49c0048005026e) (w 0x1600480870006 0xfc410802b07ed 0x1441b80090006 0x3582002c99d0007)))) (q (q (w 0x8dc0b040078006 0xdc34e40098006 0x20dc6b0882f0017 0xfdc35b882101c2) (w 0xc11b80010012 0x20dc00580768013 0x140018001105e 0x2401f8821000e)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h31 h55 h59 h61 h76 h79 h94 h95 h97 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2542921 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3916,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R Z1180 u95 95) u119 119),Z2056,Z2922⟩,⟨⟨(R Z348 u79 79),Z4070,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u94 (R u82 Z1325 82) 94),Z2226,(R (R Z3199 u30 30) u61 61)⟩,⟨Z651,(R u94 Z1547 94),Z2370,Z3575⟩,⟨(R u18 Z981 18),Z1892,Z2679,Z3794⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3964 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1210,Z2096,Z2969⟩,⟨⟨Z406,Z4118,Z406,Z406⟩,(R u12 Z1397 12),Z2257,(R u63 Z3271 63)⟩,⟨(R u94 Z713 94),(R u98 Z1736 98),Z2446,Z3619⟩,⟨Z1037,(R u98 Z1936 98),(R (R Z2726 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4028,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1232,(R u98 Z2145 98),(R Z3017 u114 114)⟩,⟨⟨(R u12 Z472 12),Z4139,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1433,(R (R Z2325 u111 111) u125 125),Z3341⟩,⟨Z819,(R Z1795 u97 97),(R (R Z2486 u111 111) u128 128),Z3686⟩,⟨(R Z1072 u81 81),(R (R Z2005 u111 111) u119 119),Z2781,Z3862⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4048,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1271,Z2181,Z3088⟩,⟨⟨(R u12 Z571 12),Z4167,(R u12 Z571 12),(R u12 Z571 12)⟩,(R u94 Z1527 94),Z2345,Z3496⟩,⟨Z937,(R u98 Z1839 98),Z2624,Z3756⟩,⟨Z1129,Z2029,(R Z2881 u55 55),Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3946,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1185,Z2060,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z372,Z4076,Z372,Z372⟩,Z1341,Z2231,(R u94 Z3221 94)⟩,⟨Z663,Z1623,Z2380,Z3589⟩,⟨(R u82 Z998 82),(R Z1900 u97 97),Z2692,Z3803⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3970 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1214,Z2109,Z2978⟩,⟨⟨(R u1 Z423 1),Z4122,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1401,(R Z2273 u76 76),Z3317⟩,⟨(R u12 Z788 12),Z1754,Z2458,Z3635⟩,⟨(R Z1044 u17 17),(R u98 Z1948 98),(R (R Z2750 u119 119) u125 125),Z3833⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4032,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1236,(R u98 Z2154 98),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u12 Z515 12),Z4155,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1445 u76 76),Z2329,Z3395⟩,⟨(R (R Z826 u76 76) u79 79),(R u34 Z1801 34),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3716⟩,⟨(R u18 Z1088 18),(R (R Z2010 u111 111) u119 119),Z2788,Z3873⟩⟩,⟨⟨⟨Z310,Z4054,Z310,Z310⟩,(R Z1282 u81 81),(R Z2193 u59 59),(R Z3094 u59 59)⟩,⟨(R u12 Z575 12),(R u94 Z1532 94),Z2356,Z3524⟩,⟨Z949,Z1852,(R u123 Z2640 123),Z3762⟩,⟨(R (R Z1151 u31 31) u55 55),Z2041,Z2898,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3952,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1190,Z2074,(R u123 Z2952 123)⟩,⟨⟨Z387,Z4104,Z387,Z387⟩,(R (R Z1363 u31 31) u59 59),(R u12 Z2239 12),(R u63 Z3235 63)⟩,⟨(R Z667 u79 79),(R (R Z1630 u30 30) u31 31),(R u63 Z2390 63),Z3595⟩,⟨(R u82 Z1008 82),(R u34 Z1906 34),(R Z2697 u114 114),Z3809⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z3976 u15 15) u79 79),(R u12 Z146 12),(R u12 Z146 12)⟩,Z1218,(R Z2115 u97 97),Z2997⟩,⟨⟨(R u65 Z443 65),Z4128,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1407,(R Z2300 u61 61),Z3325⟩,⟨Z792,(R Z1768 u33 33),Z2472,Z3642⟩,⟨Z1053,Z1971,Z2756,Z3841⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4038,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1247,Z2166,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z528,Z4159,Z528,Z528⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2333,Z3439⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2598,Z3722⟩,⟨(R u82 Z1108 82),Z2016,(R Z2802 u114 114),Z3877⟩⟩,⟨⟨⟨Z329,Z4060,Z329,Z329⟩,Z1288,(R u123 Z2199 123),(R u123 Z3105 123)⟩,⟨(R u12 Z590 12),(R u94 Z1536 94),Z2361,Z3540⟩,⟨Z961,Z1867,Z2653,Z3774⟩,⟨Z1156,Z2045,(R (R Z2907 u119 119) u128 128),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3958,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1198,(R Z2086 u33 33),(R Z2963 u125 125)⟩,⟨⟨Z402,Z4110,Z402,Z402⟩,(R u123 Z1376 123),Z2250,(R u63 Z3267 63)⟩,⟨(R Z694 u30 30),Z1649,Z2435,Z3615⟩,⟨Z1021,(R u34 Z1917 34),Z2710,Z3823⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R (R Z3980 u15 15) u79 79),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1226,(R u34 Z2125 34),Z3007⟩,⟨⟨(R u65 Z450 65),Z4135,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u12 Z1414 12),Z2311,Z3333⟩,⟨(R u12 Z796 12),Z1789,(R (R Z2482 u111 111) u128 128),Z3680⟩,⟨Z1065,(R Z1984 u55 55),Z2767,Z3858⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4044,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1256 u17 17),Z2174,Z3071⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4163,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,(R u94 Z1479 94),Z2341,Z3489⟩,⟨Z924,(R u98 Z1829 98),(R (R Z2616 u55 55) u59 59),Z3737⟩,⟨(R u82 Z1115 82),Z2021,Z2872,Z3881⟩⟩,⟨⟨⟨Z336,Z4064,Z336,Z336⟩,(R u18 Z1303 18),(R u123 Z2216 123),(R Z3123 u128 128)⟩,⟨Z626,(R u94 Z1541 94),Z2365,Z3560⟩,⟨(R Z966 u81 81),(R Z1877 u33 33),Z2664,Z3789⟩,⟨(R Z1176 u95 95),Z2052,(R Z2911 u128 128),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3917,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1181 u95 95) u119 119),Z2057,Z2932⟩,⟨⟨Z353,Z4073,Z353,Z353⟩,(R u82 Z1328 82),Z2228,(R (R Z3200 u30 30) u61 61)⟩,⟨Z652,(R u94 Z1551 94),Z2371,Z3577⟩,⟨(R u18 Z983 18),Z1893,Z2680,Z3799⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3965 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1211,Z2097,Z2971⟩,⟨⟨(R u1 Z417 1),Z4119,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1398,Z2261,(R u63 Z3272 63)⟩,⟨(R u94 Z717 94),(R u98 Z1739 98),Z2450,Z3620⟩,⟨Z1038,(R u98 Z1937 98),Z2736,Z3830⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4029,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1233,(R u98 Z2148 98),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z4140,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,Z1438,(R (R Z2326 u111 111) u125 125),Z3349⟩,⟨Z823,(R Z1796 u97 97),Z2488,Z3688⟩,⟨(R Z1074 u81 81),(R Z2006 u111 111),Z2782,Z3864⟩⟩,⟨⟨⟨Z300,Z4049,Z300,Z300⟩,Z1273,Z2183,Z3091⟩,⟨(R u12 Z572 12),(R u94 Z1528 94),Z2348,Z3500⟩,⟨(R Z938 u17 17),(R u98 Z1840 98),(R u123 Z2629 123),Z3758⟩,⟨Z1130,Z2031,(R Z2883 u55 55),Z3886⟩⟩⟩,⟨⟨⟨⟨Z88,Z3949,Z88,Z88⟩,Z1186,Z2064,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z374,Z4077,Z374,Z374⟩,Z1343,(R u12 Z2233 12),(R u94 Z3222 94)⟩,⟨Z664,(R (R Z1627 u30 30) u31 31),Z2381,Z3591⟩,⟨(R u82 Z999 82),(R Z1901 u97 97),(R Z2694 u114 114),Z3805⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3971 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1215,(R Z2111 u97 97),(R Z2990 u50 50)⟩,⟨⟨(R u1 Z424 1),Z4123,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u12 Z1402 12),Z2276,Z3318⟩,⟨(R u12 Z789 12),Z1763,Z2459,Z3637⟩,⟨(R Z1046 u17 17),(R u98 Z1950 98),(R (R Z2752 u119 119) u125 125),Z3835⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4033,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1239,(R u98 Z2157 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u12 Z516 12),Z4156,(R u12 Z516 12),(R u12 Z516 12)⟩,(R Z1446 u76 76),Z2330,Z3397⟩,⟨(R u18 Z890 18),(R u34 Z1802 34),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3718⟩,⟨(R u18 Z1089 18),Z2011,Z2793,Z3874⟩⟩,⟨⟨⟨Z316,Z4055,Z316,Z316⟩,(R Z1283 u81 81),(R Z2195 u59 59),(R Z3096 u59 59)⟩,⟨(R u12 Z579 12),(R u94 Z1533 94),Z2357,Z3536⟩,⟨Z950,Z1855,(R Z2643 u119 119),Z3763⟩,⟨(R (R Z1153 u31 31) u55 55),Z2042,Z2901,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3955,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1191,Z2076,(R u123 Z2953 123)⟩,⟨⟨Z388,Z4105,Z388,Z388⟩,(R (R Z1364 u31 31) u59 59),Z2240,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z668 u79 79),(R Z1631 u31 31),(R u63 Z2394 63),Z3596⟩,⟨(R u82 Z1009 82),(R u34 Z1910 34),(R Z2699 u114 114),Z3810⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z3977 u15 15) u79 79),(R u12 Z158 12),(R u12 Z158 12)⟩,Z1223,Z2117,Z3001⟩,⟨⟨(R u65 Z446 65),Z4129,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u12 Z1410 12),(R Z2302 u61 61),Z3327⟩,⟨Z793,Z1777,Z2474,Z3644⟩,⟨Z1058,(R Z1979 u55 55),Z2757,Z3847⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4039,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1248,Z2170,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z532,Z4160,Z532,Z532⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2335,Z3456⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),Z2604,Z3724⟩,⟨(R u82 Z1109 82),Z2017,(R Z2804 u114 114),Z3878⟩⟩,⟨⟨⟨Z330,Z4061,Z330,Z330⟩,(R u18 Z1290 18),(R u123 Z2204 123),(R u123 Z3106 123)⟩,⟨Z618,(R u94 Z1538 94),Z2362,Z3542⟩,⟨Z962,Z1868,Z2654,Z3784⟩,⟨Z1158,Z2046,(R Z2908 u119 119),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3959,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1200,(R Z2088 u33 33),Z2965⟩,⟨⟨Z403,Z4112,Z403,Z403⟩,(R Z1388 u95 95),Z2252,(R u63 Z3268 63)⟩,⟨(R Z695 u30 30),(R (R Z1657 u95 95) u128 128),Z2436,Z3616⟩,⟨Z1023,(R u34 Z1918 34),(R (R Z2721 u55 55) u61 61),Z3826⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4017,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1227,(R u34 Z2128 34),Z3010⟩,⟨⟨(R u65 Z452 65),Z4136,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1421,Z2320,Z3335⟩,⟨Z797,Z1790,(R Z2483 u111 111),Z3682⟩,⟨Z1069,Z1985,Z2768,Z3859⟩⟩,⟨⟨⟨Z249,Z4045,Z249,Z249⟩,(R Z1260 u17 17),Z2175,Z3082⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4164,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,(R u94 Z1481 94),Z2342,Z3491⟩,⟨Z926,(R u98 Z1836 98),(R (R Z2619 u55 55) u59 59),Z3739⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2025,Z2875,Z3882⟩⟩,⟨⟨⟨Z342,Z4067,Z342,Z342⟩,(R Z1311 u30 30),(R Z2218 u111 111),Z3177⟩,⟨Z627,(R u94 Z1542 94),Z2367,Z3570⟩,⟨(R Z967 u81 81),Z1880,Z2665,Z3791⟩,⟨(R (R Z1177 u95 95) u119 119),Z2053,Z2912,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3940 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,Z2058,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z361,Z4074,Z361,Z361⟩,(R u94 (R u82 Z1331 82) 94),Z2229,(R (R Z3201 u30 30) u61 61)⟩,⟨Z653,(R u94 Z1552 94),Z2374,Z3578⟩,⟨(R u18 Z985 18),Z1894,Z2690,Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3966 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1212,Z2102,Z2972⟩,⟨⟨(R u1 Z420 1),Z4120,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1399,Z2266,(R u63 Z3273 63)⟩,⟨Z719,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2456,Z3632⟩,⟨Z1039,(R u98 Z1942 98),(R (R Z2747 u119 119) u125 125),Z3831⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4030,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1234,(R u98 Z2151 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z4153,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,(R Z1443 u76 76),(R Z2327 u125 125),Z3384⟩,⟨(R (R Z824 u76 76) u79 79),Z1799,Z2499,Z3697⟩,⟨(R u18 Z1077 18),(R (R Z2008 u111 111) u119 119),Z2783,Z3866⟩⟩,⟨⟨⟨Z303,Z4050,Z303,Z303⟩,Z1274,Z2185,(R Z3092 u59 59)⟩,⟨(R u12 Z573 12),(R u94 Z1529 94),Z2349,Z3517⟩,⟨(R Z940 u17 17),(R u98 Z1841 98),Z2630,Z3759⟩,⟨Z1132,Z2039,(R Z2884 u55 55),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3950,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1187,Z2067,(R u123 Z2940 123)⟩,⟨⟨Z375,Z4078,Z375,Z375⟩,Z1344,Z2235,(R u94 Z3223 94)⟩,⟨(R Z665 u79 79),(R (R Z1628 u30 30) u31 31),(R u63 Z2385 63),Z3593⟩,⟨(R u82 Z1000 82),(R Z1903 u97 97),(R Z2695 u114 114),Z3806⟩⟩,⟨⟨⟨Z139,(R (R Z3972 u15 15) u79 79),Z139,Z139⟩,Z1216,(R Z2112 u97 97),(R Z2991 u50 50)⟩,⟨⟨(R u65 Z437 65),Z4124,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1403,(R Z2297 u61 61),Z3319⟩,⟨(R u12 Z790 12),Z1765,Z2460,Z3639⟩,⟨Z1051,Z1958,Z2753,Z3837⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4034,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1242,(R u98 Z2160 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u12 Z521 12),Z4157,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1447,Z2331,Z3432⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1810 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3719⟩,⟨(R u82 Z1103 82),Z2013,Z2794,Z3875⟩⟩,⟨⟨⟨Z319,Z4056,Z319,Z319⟩,(R Z1285 u81 81),(R Z2196 u59 59),(R u123 Z3099 123)⟩,⟨(R u12 Z581 12),(R u94 Z1534 94),Z2358,Z3538⟩,⟨Z951,Z1862,Z2647,Z3764⟩,⟨(R (R Z1154 u31 31) u55 55),Z2043,Z2904,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3956,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1192,Z2080,(R u123 Z2954 123)⟩,⟨⟨Z399,Z4108,Z399,Z399⟩,(R (R Z1366 u31 31) u59 59),(R u12 Z2242 12),(R u63 Z3265 63)⟩,⟨Z671,(R u94 Z1644 94),(R u63 Z2396 63),Z3613⟩,⟨(R u82 Z1011 82),(R u34 Z1911 34),Z2700,Z3813⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z3978 u15 15) u79 79),(R u12 Z159 12),(R u12 Z159 12)⟩,Z1224,(R u34 Z2119 34),Z3003⟩,⟨⟨(R u65 Z447 65),Z4131,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1412,Z2307,Z3328⟩,⟨(R u12 Z794 12),Z1778,Z2476,Z3661⟩,⟨Z1063,(R Z1982 u55 55),Z2761,Z3848⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4040,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1251,Z2171,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z558,Z4161,Z558,Z558⟩,(R (R Z1473 u31 31) u61 61),Z2337,Z3458⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1827 98),Z2610,Z3733⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2019,(R Z2805 u114 114),Z3879⟩⟩,⟨⟨⟨Z332,Z4062,Z332,Z332⟩,(R u18 Z1297 18),(R u123 Z2210 123),(R u123 Z3107 123)⟩,⟨Z624,(R u94 Z1539 94),Z2363,Z3543⟩,⟨(R Z964 u81 81),(R Z1874 u33 33),Z2655,Z3786⟩,⟨Z1161,Z2047,(R (R Z2909 u119 119) u128 128),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3960,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1201,(R Z2089 u33 33),Z2966⟩,⟨⟨Z404,Z4113,Z404,Z404⟩,Z1394,Z2254,(R u63 Z3269 63)⟩,⟨(R u94 Z700 94),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2437,Z3617⟩,⟨Z1027,(R u34 Z1922 34),(R (R Z2722 u55 55) u61 61),Z3827⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4019,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1228,(R u34 Z2132 34),(R Z3015 u114 114)⟩,⟨⟨Z455,Z4137,Z455,Z455⟩,Z1425,(R (R Z2323 u111 111) u125 125),Z3337⟩,⟨Z817,Z1791,(R (R Z2484 u111 111) u128 128),Z3683⟩,⟨(R Z1070 u81 81),Z1988,(R Z2778 u50 50),Z3860⟩⟩,⟨⟨⟨Z261,Z4046,Z261,Z261⟩,Z1262,Z2177,Z3083⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4165,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,Z1490,Z2343,Z3493⟩,⟨Z935,(R u98 Z1837 98),(R (R Z2620 u55 55) u59 59),Z3741⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2026,Z2878,Z3883⟩⟩,⟨⟨⟨Z345,Z4068,Z345,Z345⟩,(R u94 (R u82 Z1319 82) 94),Z2223,Z3194⟩,⟨Z628,(R u94 Z1545 94),Z2368,Z3572⟩,⟨Z970,Z1881,(R Z2673 u50 50),Z3792⟩,⟨(R Z1178 u119 119),Z2054,Z2920,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3944,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1184,Z2059,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z363,Z4075,Z363,Z363⟩,(R u94 (R u82 Z1332 82) 94),(R u12 Z2230 12),Z3220⟩,⟨Z654,Z1606,Z2375,Z3579⟩,⟨(R u82 Z997 82),Z1898,Z2691,Z3801⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3969 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1213,Z2103,Z2977⟩,⟨⟨(R u1 Z421 1),Z4121,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u12 Z1400 12),(R Z2271 u76 76),(R u63 Z3274 63)⟩,⟨Z777,Z1746,Z2457,Z3633⟩,⟨Z1043,(R u98 Z1943 98),(R (R Z2748 u119 119) u125 125),Z3832⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4031,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1235,(R u98 Z2152 98),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,(R Z1444 u76 76),(R (R Z2328 u111 111) u125 125),Z3392⟩,⟨(R (R Z825 u76 76) u79 79),(R u34 Z1800 34),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3706⟩,⟨(R u18 Z1083 18),(R (R Z2009 u111 111) u119 119),Z2787,Z3868⟩⟩,⟨⟨⟨Z306,Z4053,Z306,Z306⟩,Z1280,(R Z2191 u59 59),(R Z3093 u59 59)⟩,⟨(R u12 Z574 12),(R u94 Z1530 94),Z2351,Z3521⟩,⟨Z948,Z1850,(R u123 Z2635 123),Z3760⟩,⟨Z1135,Z2040,Z2897,(R (R Z3897 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3951,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1188,Z2070,(R u123 Z2941 123)⟩,⟨⟨Z384,Z4103,Z384,Z384⟩,Z1355,(R u12 Z2236 12),(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z666 u79 79),(R (R Z1629 u30 30) u31 31),(R u63 Z2388 63),Z3594⟩,⟨(R u82 Z1007 82),Z1905,(R Z2696 u114 114),Z3808⟩⟩,⟨⟨⟨Z141,(R (R Z3975 u15 15) u79 79),Z141,Z141⟩,Z1217,(R Z2114 u97 97),Z2992⟩,⟨⟨(R u65 Z441 65),Z4127,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u12 Z1404 12),(R Z2299 u61 61),Z3320⟩,⟨Z791,Z1766,Z2461,Z3641⟩,⟨Z1052,Z1965,Z2755,Z3839⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4035,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1245,(R u98 Z2163 98),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u12 Z522 12),Z4158,(R u12 Z522 12),(R u12 Z522 12)⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2332,Z3437⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),Z2594,Z3721⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2014,(R Z2800 u114 114),Z3876⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4059,(R Z322 u15 15),(R Z322 u15 15)⟩,(R Z1286 u81 81),Z2198,(R u123 Z3100 123)⟩,⟨(R u12 Z588 12),(R u94 Z1535 94),Z2359,Z3539⟩,⟨Z960,Z1866,Z2652,Z3765⟩,⟨(R (R Z1155 u31 31) u55 55),Z2044,(R (R Z2906 u119 119) u128 128),Z3903⟩⟩⟩,⟨⟨⟨⟨Z113,Z3957,Z113,Z113⟩,Z1197,Z2083,Z2958⟩,⟨⟨Z401,Z4109,Z401,Z401⟩,(R (R Z1367 u31 31) u59 59),(R u12 Z2243 12),(R u63 Z3266 63)⟩,⟨(R Z692 u30 30),(R u94 Z1646 94),(R u63 Z2399 63),Z3614⟩,⟨(R u82 Z1012 82),(R u34 Z1916 34),Z2707,Z3817⟩⟩,⟨⟨⟨Z173,(R (R Z3979 u15 15) u79 79),Z173,Z173⟩,Z1225,(R u34 Z2122 34),Z3004⟩,⟨⟨(R u65 Z449 65),Z4132,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u12 Z1413 12),Z2309,Z3331⟩,⟨(R u12 Z795 12),Z1779,Z2479,Z3670⟩,⟨Z1064,(R Z1983 u55 55),Z2762,Z3854⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4041,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1254,Z2172,(R u123 Z3068 123)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4162,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,(R u94 Z1478 94),Z2339,Z3488⟩,⟨Z917,(R u98 Z1828 98),(R (R Z2615 u55 55) u59 59),Z3735⟩,⟨(R u82 Z1114 82),Z2020,Z2859,Z3880⟩⟩,⟨⟨⟨Z333,Z4063,Z333,Z333⟩,(R u18 Z1302 18),(R u123 Z2212 123),Z3111⟩,⟨Z625,(R u94 Z1540 94),Z2364,Z3553⟩,⟨(R Z965 u81 81),(R Z1875 u33 33),Z2656,Z3787⟩,⟨Z1167,Z2051,(R (R Z2910 u119 119) u128 128),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z3963 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1202,Z2091,Z2968⟩,⟨⟨Z405,Z4115,Z405,Z405⟩,Z1395,Z2255,(R u63 Z3270 63)⟩,⟨Z701,(R u98 Z1735 98),Z2439,Z3618⟩,⟨Z1032,(R u98 Z1932 98),(R (R Z2724 u55 55) u61 61),Z3828⟩⟩,⟨⟨⟨Z194,Z4023,Z194,Z194⟩,Z1229,(R u34 Z2134 34),(R Z3016 u114 114)⟩,⟨⟨(R u12 Z471 12),Z4138,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1427,(R Z2324 u111 111),Z3339⟩,⟨Z818,(R Z1794 u97 97),(R (R Z2485 u111 111) u128 128),Z3684⟩,⟨(R Z1071 u81 81),Z1997,(R Z2779 u50 50),Z3861⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4047,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1268,Z2179,Z3086⟩,⟨⟨(R u12 Z569 12),Z4166,(R u12 Z569 12),(R u12 Z569 12)⟩,(R (R Z1499 u95 95) u125 125),Z2344,Z3495⟩,⟨Z936,(R u98 Z1838 98),(R u123 Z2622 123),Z3745⟩,⟨(R u82 Z1121 82),Z2028,(R Z2880 u55 55),Z3884⟩⟩,⟨⟨⟨(R Z347 u79 79),Z4069,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u82 Z1322 82),Z2224,(R Z3198 u61 61)⟩,⟨Z650,(R u94 Z1546 94),Z2369,Z3574⟩,⟨(R u18 Z974 18),Z1886,Z2678,Z3793⟩,⟨(R (R Z1179 u95 95) u119 119),Z2055,Z2921,Z3915⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
