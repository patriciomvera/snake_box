import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 15704342629) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 3288719377) (lf 51133398278219) (lf 3522881)) (node (lf 5570224147) (lf 139100906021037) (lf 6510321753) (lf 3178861)) (node (lf 8117414157133615890572) (lf 50033081278475) (lf 68726792478765) (lf 14630977626)) (node (lf 127005875364007) (lf 102157552558725185994768402) (lf 2064608) (lf 12483739706))) (node (node (lf 92919001391241) (lf 102816619602099) (lf 53332555817037) (lf 3342667)) (node (lf 118209782161559) (lf 499745) (lf 133056612303075) (lf 3252619)) (node (lf 720663361889681550) (lf 7315497035) (lf 1990771) (lf 119857237147676)) (node (lf 90067113590792198824411146) (lf 7852499029) (lf 3383707) (lf 123157785346106))) (node (node (lf 25840603766799) (lf 100617260679318) (lf 123709890978005) (lf 3391835)) (node (lf 32437673615379) (lf 1630279) (lf 1612345298024710182) (lf 3408255)) (node (lf 88521357631633) (lf 6375989319) (lf 2007157) (lf 123155906297886)) (node (lf 7315267629) (lf 47834326425623) (lf 3195173) (lf 117661569302606))) (node (node (lf 13892968591) (lf 103366643826858) (lf 9298167940976811344076) (lf 3162467)) (node (lf 119859250970779) (lf 15503909063) (lf 1630362445917470762) (lf 123154966773776)) (node (lf 1482921) (lf 647241) (lf 2072701) (lf 15704342563)) (node (lf 26941189349391) (lf 5973401673) (lf 3522863) (lf 138552827412566)))) (node (node (node (node (lf 1237135) (lf 16912449637) (lf 1237135) (lf 1237135)) (lf 401453) (lf 12765570287955625000986) (lf 3227973)) (node (lf 99516339658901) (lf 1135011022429913260) (lf 15101305049) (lf 3375473)) (node (lf 52229017165851) (lf 99740291179273090748661770) (lf 139104127639757) (lf 15436284006)) (node (lf 15637749927) (lf 133605092925651) (lf 3219847) (lf 14631223386))) (node (node (lf 5033287691) (lf 102266796671155) (lf 68725718605901) (lf 3244369)) (node (lf 14429905047) (lf 581699) (lf 893029) (lf 3473785)) (node (lf 87421510402190) (lf 7315628109) (lf 1666395641519816754) (lf 126454307012636)) (node (lf 129204361732267) (lf 16443416787) (lf 3211543) (lf 128655343566906))) (node (node (lf 43432789794827) (lf 33539064487979) (lf 139103053766869) (lf 3539291)) (node (lf 50031738740763) (lf 56630687948871) (lf 127558852591782) (lf 3539327)) (node (lf 123705863954577) (lf 52232104534031) (lf 8389566549) (lf 128653464518686)) (node (lf 12684992683) (lf 12617996332616565440534) (lf 3326245) (lf 15369617486))) (node (node (lf 3288473615) (lf 1548349) (lf 9298154428528259072156) (lf 3342691)) (node (lf 85837127663781805736280084) (lf 7047028807) (lf 130307900137643) (lf 128652524994576)) (node (lf 1876149) (lf 794701) (lf 1711436585662906428) (lf 102266258800686)) (node (lf 11142112670088899674126) (lf 119311441764505) (lf 3359035) (lf 126458467762266)))) (node (node (node (node (lf 1630359) (lf 138553901154406) (lf 1630359) (lf 1630359)) (lf 97318457409704) (lf 120410684874907) (lf 3162439)) (node (lf 1237015) (lf 516127) (lf 1859683) (lf 3482023)) (node (lf 86441664369572614550798358) (lf 129207314800843) (lf 1135037413930598572) (lf 86871887822876)) (node (lf 1400875) (lf 133055269994707) (lf 3318163) (lf 15436529766))) (node (node (lf 15944059559947) (lf 12148170901) (lf 68725987057741) (lf 3277139)) (node (lf 972865490711134356) (lf 11953940565911115726914) (lf 1941733) (lf 3391869)) (node (lf 2214846481) (lf 13758980237) (lf 134706483716275) (lf 10603487262)) (node (lf 128654538801323) (lf 16443482325) (lf 3391773) (lf 14362001475))) (node (node (lf 10671497359) (lf 11584834534455804051498) (lf 139103053766813) (lf 3293533)) (node (lf 85232590957988797898440714) (lf 127007486189767) (lf 7047274569) (lf 9663963152)) (node (lf 123705863905425) (lf 13893189830) (lf 134706483601589) (lf 1490979)) (node (lf 11879686285) (lf 118761685926038) (lf 3162411) (lf 138552290541646))) (node (node (lf 720655664502898824) (lf 68723570860077) (lf 6510338079) (lf 3457383)) (node (lf 103914386186389) (lf 15638012103) (lf 129758144315562) (lf 10604445726)) (node (lf 161635054706722) (lf 1728595) (lf 16980549821) (lf 119858445107246)) (node (lf 97318524510351) (lf 123709622493337) (lf 3506491) (lf 15033213024)))) (node (node (node (lf 11342585993) (lf 1466419) (lf 120960977551514) (lf 3162443)) (node (lf 100615985504407) (lf 516157) (lf 106994141370980030466244642) (lf 3424627)) (node (lf 88521357615247) (lf 128657491869899) (lf 7315726385) (lf 102265050841116)) (node (lf 32438747488267) (lf 6241820755) (lf 3449251) (lf 12482797626))) (node (node (lf 112161729937549) (lf 16443154581) (lf 68725718491165) (lf 3424599)) (node (lf 1269787) (lf 1745101) (lf 56631493189671) (lf 3506557)) (node (lf 6509830173) (lf 1062970472097464460) (lf 134156727894194) (lf 10603749406)) (node (lf 4094009387) (lf 1761367) (lf 3490079) (lf 15435874371))) (node (node (lf 113810124972175) (lf 11584834533905444192282) (lf 123709890863261) (lf 3408225)) (node (lf 120409073901723) (lf 15503794375) (lf 59930565173323) (lf 9664225296)) (node (lf 417827) (lf 113813011087502) (lf 958569) (lf 14630469667)) (node (lf 15906218125) (lf 53332287348821) (lf 3359023) (lf 15369683030))) (node (node (lf 792721505079361672) (lf 8389107741) (lf 6376054863) (lf 3391851)) (node (lf 8117288054694580748428) (lf 1663051) (lf 8389501035) (lf 12483493946)) (node (lf 12282306727) (lf 63228026216531) (lf 1139544861982818492) (lf 126455514972206)) (node (lf 96768768655502) (lf 1008925627905540248) (lf 3408193) (lf 133055940280416))))) (node (node (node (node (node (lf 1171593) (lf 15705350250) (lf 1171593) (lf 1171593)) (lf 401455) (lf 52232909905995) (lf 3547567)) (node (lf 3422773267) (lf 139100906021021) (lf 6510321697) (lf 3244397)) (node (lf 1302559) (lf 58829174300683) (lf 8389501005) (lf 15033630816)) (node (lf 15503581351) (lf 102158438002440724053245970) (lf 3162371) (lf 1491011))) (node (node (lf 110511187435657) (lf 133602945179827) (lf 68725987057755) (lf 3408207)) (node (lf 12282224791) (lf 4094042145) (lf 1876069) (lf 3375481)) (node (lf 87971601793174) (lf 761933) (lf 64329148424243) (lf 123155772080156)) (node (lf 90068884478223274941366282) (lf 7852433429) (lf 3211535) (lf 12483076154))) (node (node (lf 43432789811215) (lf 12282282134) (lf 123709890977997) (lf 3440987)) (node (lf 50029859659795) (lf 47834058006599) (lf 127008828350631) (lf 3441023)) (node (lf 123705863954589) (lf 5302181903) (lf 8389566579) (lf 10604027934)) (node (lf 7315365933) (lf 12617996333166656897094) (lf 3227941) (lf 119860592590926))) (node (node (lf 113811198828687) (lf 103366643826842) (lf 8265136760400524181660) (lf 3195235)) (node (lf 1286173) (lf 1646665) (lf 1630362445917274154) (lf 9664503824)) (node (lf 1876137) (lf 794703) (lf 68727329366109) (lf 16241279011)) (node (lf 26941189316623) (lf 6510288981) (lf 3162419) (lf 123159932829786)))) (node (node (node (node (lf 1368207) (lf 16913309820) (lf 1368207) (lf 1368207)) (lf 401425) (lf 12765570287955624935450) (lf 3260741)) (node (lf 117108525703317) (lf 1135011022027194524) (lf 15101304993) (lf 3408241)) (node (lf 18144022421519) (lf 120410416455883) (lf 139104127639725) (lf 15704719466)) (node (lf 11879653513) (lf 133605361361107) (lf 3227907) (lf 15033876576))) (node (node (lf 2885902347) (lf 133053122248883) (lf 68725718605853) (lf 3293521)) (node (lf 119307280490633) (lf 614467) (lf 958565) (lf 3187075)) (node (lf 1318945) (lf 7315496973) (lf 1666395641519685682) (lf 128653330300956)) (node (lf 129205167038635) (lf 14295916693) (lf 3244315) (lf 133053390143546))) (node (node (lf 43433863667727) (lf 33539064487963) (lf 121510733455517) (lf 3178845)) (node (lf 50031738707987) (lf 12027664488512367419458) (lf 127008761233574) (lf 10201726992)) (node (lf 88521223381137) (lf 52232104501263) (lf 13724936101522781798484) (lf 133051511095326)) (node (lf 11611234445) (lf 119311441748167) (lf 3162407) (lf 126457662455886))) (node (node (lf 97316511015053) (lf 4094124077) (lf 6510338139) (lf 3359079)) (node (lf 85837127663781805736280076) (lf 729161) (lf 129207851638955) (lf 133050571571216)) (node (lf 125356406571176) (lf 794697) (lf 1711436585126035516) (lf 11677491246)) (node (lf 11142112670088899641358) (lf 123709622509769) (lf 3391803) (lf 128657491050586)))) (node (node (node (node (lf 1630375) (lf 133056611369066) (lf 1630375) (lf 1630375)) (lf 97318457409680) (lf 120960977617098) (lf 3211591)) (node (lf 47830836371475) (lf 4228341807) (lf 63229100089443) (lf 3539313)) (node (lf 86441664369572614550798350) (lf 119860593524939) (lf 1067481769849749676) (lf 10469269532)) (node (lf 32438747504683) (lf 133055538430163) (lf 3326211) (lf 15704965226))) (node (node (lf 24740957921293) (lf 16443154611) (lf 53332555702301) (lf 3342675)) (node (lf 972861642219094152) (lf 1679561) (lf 2007269) (lf 3416479)) (node (lf 53328528793617) (lf 15906611405) (lf 134706483585203) (lf 95668115193886)) (node (lf 128655344107691) (lf 14832803989) (lf 3490077) (lf 14630469699))) (node (node (lf 11745239183) (lf 11584834534455804051482) (lf 139103322218709) (lf 3342685)) (node (lf 102815008792731) (lf 13893181639) (lf 860233) (lf 95667175669776)) (node (lf 1008894837687255184) (lf 113813011087502) (lf 1103514964915290292) (lf 12482723875)) (node (lf 15906250925) (lf 118761685827734) (lf 3244331) (lf 119861129461846))) (node (node (lf 792713258540826760) (lf 68723570860061) (lf 6376087639) (lf 3506535)) (node (lf 121506572230805) (lf 15638143177) (lf 1062978719843958954) (lf 1245219)) (node (lf 100617059377319) (lf 50033618231379) (lf 16980484317) (lf 123156980039726)) (node (lf 792729753094504590) (lf 123709622395033) (lf 3522875) (lf 15369764960)))) (node (node (node (lf 13490069641) (lf 63225878437907) (lf 120410617757850) (lf 3195211)) (node (lf 118208171548823) (lf 4228358193) (lf 133606435250403) (lf 3228021)) (node (lf 88521357582479) (lf 1679437) (lf 892977) (lf 10469531676)) (node (lf 58827831894059) (lf 6241853525) (lf 3482023) (lf 113262180548666))) (node (node (lf 112161730035853) (lf 100617260679318) (lf 105180088500219139439820828) (lf 3473751)) (node (lf 32437673631771) (lf 1876173) (lf 1612345848116297798) (lf 3539325)) (node (lf 6509830161) (lf 1695823) (lf 134156727763122) (lf 113260301500446)) (node (lf 7315234859) (lf 52232775721043) (lf 3522847) (lf 15704342595))) (node (node (lf 113811198713999) (lf 103916399648939) (lf 139103322218653) (lf 3440993)) (node (lf 102265185861787) (lf 127008023109831) (lf 59930565173291) (lf 113259361976336)) (node (lf 811043) (lf 6510207053) (lf 958553) (lf 15033172003)) (node (lf 8707709976289488486540) (lf 5973401685) (lf 3408175) (lf 126458199326806))) (node (node (lf 5570207763) (lf 103916399665309) (lf 6376054815) (lf 3441003)) (node (lf 8117414157133615939732) (lf 50033081294923) (lf 7315742797) (lf 1245251)) (node (lf 127005875314855) (lf 50033618214931) (lf 778303) (lf 128654538260526)) (node (lf 96218677297294) (lf 1008925627771322520) (lf 3440961) (lf 138553498501216))))) (node (node (node (node (node (lf 1368201) (lf 16241279077) (lf 1368201) (lf 1368201)) (lf 3288719377) (lf 50033349713947) (lf 3178821)) (node (lf 5570256915) (lf 139100905971869) (lf 6510288929) (lf 3342701)) (node (lf 18144022454295) (lf 58829979607051) (lf 8389500973) (lf 1245285)) (node (lf 15503646887) (lf 102158438020455122562727954) (lf 3187075) (lf 13825917006))) (node (node (lf 1812062219) (lf 133603213615283) (lf 53332555816989) (lf 3457359)) (node (lf 14429708439) (lf 401441) (lf 827491) (lf 3424633)) (node (lf 87971601793166) (lf 893005) (lf 63228563054643) (lf 10469810204)) (node (lf 90068884532266470469812234) (lf 14564368595) (lf 3244303) (lf 15369453626))) (node (node (lf 43433863553039) (lf 100617260679318) (lf 139103322218715) (lf 3473755)) (node (lf 32437673615371) (lf 56630151028807) (lf 127558852821190) (lf 3473791)) (node (lf 88521357598865) (lf 52232104534087) (lf 7852679253) (lf 15369224222)) (node (lf 7315234829) (lf 12617996333166656897046) (lf 3260709) (lf 123159127523406))) (node (node (lf 1187857) (lf 103366643761306) (lf 9298167940976811344028) (lf 3260771)) (node (lf 33537319477275) (lf 598087) (lf 1630361895557480490) (lf 15369109520)) (node (lf 1482925) (lf 6510206993) (lf 1711436585663037532) (lf 16912449571)) (node (lf 25841409253391) (lf 6510288969) (lf 3277107) (lf 14630559834)))) (node (node (node (node (lf 1630351) (lf 128658296356966) (lf 1630351) (lf 1630351)) (lf 97318524526737) (lf 12765570287405265141786) (lf 3293509)) (node (lf 116560313385109) (lf 516155) (lf 15101272225) (lf 3441009)) (node (lf 52229017165839) (lf 129206509478091) (lf 130307900154029) (lf 16241590386)) (node (lf 15637815465) (lf 133605361377491) (lf 3260675) (lf 1491045))) (node (node (lf 5033385995) (lf 133053390684339) (lf 68725987057749) (lf 3342673)) (node (lf 720660063086346376) (lf 680003) (lf 1876195) (lf 3219847)) (node (lf 2214846493) (lf 14832738507) (lf 1666395090623021106) (lf 133051376877596)) (node (lf 129205167055019) (lf 14832836821) (lf 3277083) (lf 138550948364346))) (node (node (lf 9961593097067841052682) (lf 33539064422427) (lf 139103053766861) (lf 3244381)) (node (lf 50031738707979) (lf 12027736546106405347394) (lf 1908841) (lf 85771570872336)) (node (lf 123705863938201) (lf 12322848423038629232654) (lf 139104664576213) (lf 138549069316126)) (node (lf 15906218155) (lf 119311441748119) (lf 3211559) (lf 128656685744206))) (node (node (lf 97316510998665) (lf 4094124061) (lf 6510338135) (lf 3408231)) (node (lf 121506840682651) (lf 860233) (lf 129758144512202) (lf 138548129792016)) (node (lf 1368103) (lf 794641) (lf 16980549869) (lf 113261375242286)) (node (lf 11142112669538808283150) (lf 123709622509721) (lf 3440955) (lf 133055537627226)))) (node (node (node (node (lf 891803995751956616) (lf 138554169589866) (lf 891803995751956616) (lf 891803995751956616)) (lf 97318457376912) (lf 990912328639266970) (lf 3293511)) (node (lf 152837887811602) (lf 4228341791) (lf 106993846205060452603936802) (lf 3359091)) (node (lf 86441664369572614550765582) (lf 128656686547147) (lf 1135037413527748780) (lf 95667980976156)) (node (lf 58827026571307) (lf 1744981) (lf 3350935) (lf 16241836146))) (node (node (lf 95118293082253) (lf 12685058197) (lf 68725987057693) (lf 3359063)) (node (lf 972865490711134344) (lf 1745097) (lf 1892455) (lf 3441021)) (node (lf 6509830175) (lf 14832738445) (lf 133605898215603) (lf 12215107614)) (node (lf 1417261) (lf 16443416725) (lf 3522845) (lf 15033172035))) (node (node (lf 13892722831) (lf 11584834534455803985946) (lf 123709890928797) (lf 3318163)) (node (lf 120407194837147) (lf 127008023060679) (lf 128108407095464) (lf 12214992912)) (node (lf 319523) (lf 13893189774) (lf 1135041811574325428) (lf 13825064995)) (node (lf 12684992653) (lf 118211594469526) (lf 3309867) (lf 123159664394326))) (node (node (lf 792721505079378060) (lf 4094009373) (lf 6376087631) (lf 3539303)) (node (lf 121508719730843) (lf 15638012041) (lf 129207784521898) (lf 11678187566)) (node (lf 11745435815) (lf 63227757764691) (lf 16980484285) (lf 11677769774)) (node (lf 96768768688294) (lf 1008925627905638600) (lf 3350935) (lf 126458870415456)))) (node (node (node (lf 11342651529) (lf 1378133375235407890) (lf 1810525) (lf 3244363)) (node (lf 12282175639) (lf 516145) (lf 128658297356515) (lf 3277173)) (node (lf 87421577519247) (lf 630859) (lf 860209) (lf 113260167282716)) (node (lf 58827026554891) (lf 7852466261) (lf 3514795) (lf 117660227125306))) (node (node (lf 1171471) (lf 12282380454) (lf 105181121517887267174711324) (lf 3490135)) (node (lf 50029859676187) (lf 1876181) (lf 1612345848116297766) (lf 3359103)) (node (lf 10625756950164884652048) (lf 5302214727) (lf 1099011914909499570) (lf 117658348077086)) (node (lf 4094042157) (lf 48934106587159) (lf 3293473) (lf 16241279043))) (node (node (lf 11745353871) (lf 103916399583387) (lf 139103053717661) (lf 3490145)) (node (lf 119857371906203) (lf 14430101703) (lf 58830516477995) (lf 117657408552976)) (node (lf 160535408902178) (lf 647245) (lf 860249) (lf 1876003)) (node (lf 1433647) (lf 53332287348809) (lf 3440943) (lf 128657222615126))) (node (node (lf 1812127763) (lf 139100906021045) (lf 6375989279) (lf 3457387)) (node (lf 8117414157133615939724) (lf 58829979623499) (lf 7315742765) (lf 13825671246)) (node (lf 15503532199) (lf 63227757748243) (lf 25636356158) (lf 133052584837166)) (node (lf 1450033) (lf 1794139) (lf 3473729) (lf 15435874405))))) (node (node (node (node (node (lf 1630345) (lf 16242221170) (lf 1630345) (lf 1630345)) (lf 3288702993) (lf 12765570287955625001034) (lf 3195205)) (node (lf 5570453523) (lf 139100905906333) (lf 12986944728738600517664) (lf 3285391)) (node (lf 18144022454287) (lf 99739700883462732043010058) (lf 110016824868412175078228012) (lf 1876120)) (node (lf 11879653543) (lf 120410953392339) (lf 3195139) (lf 14362787926))) (node (node (lf 2885804043) (lf 133603213631667) (lf 68725718605909) (lf 3490127)) (node (lf 118209782210711) (lf 1441185969645944864) (lf 860261) (lf 3449251)) (node (lf 87971601760398) (lf 630797) (lf 1666395641519816786) (lf 15369207836)) (node (lf 102816082665643) (lf 14832804051) (lf 3293455) (lf 126456320278586))) (node (node (lf 25840603750411) (lf 1531963) (lf 123709890977949) (lf 3490139)) (node (lf 50029859659787) (lf 56630687899719) (lf 127558852821158) (lf 3506559)) (node (lf 123705863954585) (lf 43435743043599) (lf 68727329415253) (lf 126454441230366)) (node (lf 11879686315) (lf 12617996333166656798742) (lf 3309861) (lf 13825253454))) (node (node (lf 2214731791) (lf 102816283967642) (lf 9298167940976811278492) (lf 3309923)) (node (lf 51129505521691) (lf 5973286983) (lf 130307900334283) (lf 126453501706256)) (node (lf 1876141) (lf 647185) (lf 1711436585663037500) (lf 12215238702)) (node (lf 11142112670088899674150) (lf 123709622509781) (lf 3309875) (lf 15369715802)))) (node (node (node (node (lf 1368215) (lf 133056342933606) (lf 1368215) (lf 1368215)) (lf 97318524493969) (lf 121510733439179) (lf 3342661)) (node (lf 116560313417877) (lf 516143) (lf 123709823844512) (lf 3457393)) (node (lf 17044242358287) (lf 129207314784459) (lf 1135037413930598604) (lf 16912679036)) (node (lf 15637749897) (lf 119861130461395) (lf 3293443) (lf 1876150))) (node (node (lf 5033517067) (lf 12685058227) (lf 53332555767837) (lf 3162451)) (node (lf 7969714099905612644488) (lf 811075) (lf 1908965) (lf 3375485)) (node (lf 53328528793629) (lf 15906480331) (lf 134706483716307) (lf 138548935098396)) (node (lf 102266259734699) (lf 16443449557) (lf 3375389) (lf 13825065027))) (node (node (lf 9961593105863934074890) (lf 32439015923739) (lf 121510733389981) (lf 3277149)) (node (lf 85232590831888008332066826) (lf 118211393167559) (lf 860263) (lf 86871082516496)) (node (lf 123705863938193) (lf 113813078204559) (lf 139104664576181) (lf 11677319203)) (node (lf 12685025453) (lf 118761685926086) (lf 3309863) (lf 133054732320846))) (node (node (lf 6493974569610265067656) (lf 8389107771) (lf 6510338127) (lf 3424615)) (node (lf 86322065875085) (lf 14564270279) (lf 129758144512170) (lf 10470227996)) (node (lf 161631296610338) (lf 12396644405983100600336) (lf 16980549853) (lf 117659421818926)) (node (lf 97318524510375) (lf 119311441666201) (lf 3473723) (lf 138553095848026)))) (node (node (node (node (lf 10268844169) (lf 138554706460786) (lf 10268844169) (lf 10268844169)) (lf 97318323159184) (lf 120960977617050) (lf 3342663)) (node (lf 10671562903) (lf 4228243487) (lf 106994141352965631956762658) (lf 3391859)) (node (lf 86441664369572064459407374) (lf 128657491853515) (lf 893033) (lf 12215091228)) (node (lf 58827831877675) (lf 5973385299) (lf 3416479) (lf 16912924796))) (node (node (lf 112710479126669) (lf 16443220149) (lf 68725718556701) (lf 3408215)) (node (lf 972865490711117960) (lf 1876169) (lf 57731273482311) (lf 3473789)) (node (lf 2214830097) (lf 15906480269) (lf 134156727894226) (lf 102265185058846)) (node (lf 3288703019) (lf 9003002018649834406036) (lf 3408159) (lf 1876035))) (node (node (lf 96217938927759) (lf 11584825526706189451290) (lf 139103322218701) (lf 3375457)) (node (lf 120409073885339) (lf 14430052551) (lf 1925227) (lf 102264245534736)) (node (lf 352291) (lf 13893157006) (lf 7852597337) (lf 14362001443)) (node (lf 15906349229) (lf 1777753) (lf 3326251) (lf 14362124374))) (node (node (lf 792721505079378056) (lf 8389107757) (lf 6376087583) (lf 3359083)) (node (lf 121506572181645) (lf 1044953874296258696) (lf 1941613) (lf 1491096)) (node (lf 127005338443943) (lf 63228026200147) (lf 139104664395965) (lf 15369355310)) (node (lf 96768768688270) (lf 1008925627905638552) (lf 3375425) (lf 128657893703776)))) (node (node (node (lf 13490135177) (lf 1378164161560985618) (lf 53332555817045) (lf 3293515)) (node (lf 14429659287) (lf 499761) (lf 133056343867619) (lf 3309941)) (node (lf 720663361889681550) (lf 6241755211) (lf 202317388120112) (lf 117658213859356)) (node (lf 58827831861259) (lf 5973385237) (lf 3547567) (lf 119859250413626))) (node (node (lf 17043571204107) (lf 12282380438) (lf 105181121531399715324264476) (lf 3359067)) (node (lf 50031738724379) (lf 125358554317000) (lf 1612345848116068390) (lf 3383707)) (node (lf 88521357631641) (lf 6375989323) (lf 133605831098546) (lf 119857371365406)) (node (lf 3288702989) (lf 52232775721031) (lf 3178789) (lf 16912449603))) (node (node (lf 13892837519) (lf 102816351084699) (lf 139103053652125) (lf 3514795)) (node (lf 119859250954395) (lf 15503843527) (lf 1630362445917470794) (lf 119856431841296)) (node (lf 1417385) (lf 6510207049) (lf 206715971502168) (lf 15435874339)) (node (lf 26941189349415) (lf 6510288983) (lf 3457327) (lf 133055269191766))) (node (node (lf 3422740499) (lf 103916399599773) (lf 1843297) (lf 3506539)) (node (lf 8117414155484147122316) (lf 58829979639883) (lf 68726792478797) (lf 14362542166)) (node (lf 12282355879) (lf 63228026183699) (lf 2072801) (lf 138550143057966)) (node (lf 3288719405) (lf 52233044189267) (lf 3506497) (lf 15436914790))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141a40cc38d079d 0x80c369481b8952 0xabc25d481d8416 0x14cc1e8481f8552) (w 0x56c25e4821847e 0x27c1e9482382aa 0xc3415f82cf104b 0x20a602081e8904f)) (q (w 0x1fd2415c6bf0cd5 0x1afc2fb482d899e 0xa440648110905f 0x20ce02d83549063) (w 0x98a300c59f0c01 0x1a9c35248358172 0x1a94353868c906f 0x20e600483568d1b))) (q (q (w 0x20f616e883b87a6 0x3243d0483f87ae 0x210e24d84c49083 0x20ea422c00907a5) (w 0x20e41ea483b85e6 0xf52423c52f1073 0xfbc15f4849813e 0x13b418688271097)) (q (w 0x15b425988490a5e 0x1afc2ec48278a9a 0x157c0f486a30bb3 0x1bc437a84cf0522) (w 0xa3c3b348498e12 0x17c40e8848909b 0xd5c01e806100aa 0x133c2af48498a82)))) (q (q (q (w 0x1fa406487a6909f 0x131441f884890a3 0x153418682bf1076 0x64441383510966) (w 0x15f2413c56d09de 0x21262ce883b8d8e 0x215608a88538b72 0x168442bc6bd0af9)) (q (w 0x209a42dc6a310b3 0x1afc35e4827908e 0x1a8a423c57d0cae 0x133c42784bb1056) (w 0x17a635f85e890bb 0xdb4367485f8cae 0x183432a85c690c3 0x19c2431c2b102ba))) (q (q (w 0xb7441348658b36 0x5bc147857c904f 0x198c2c485cd10cf 0x148442e84bf0932) (w 0x133c3eb87b10eae 0x1a8c2d086bd0cd6 0x219c25e4869909e 0x164433185cf0932)) (q (w 0xb2c30986150b12 0x168433586bd10d2 0x1484267884f0d46 0x16263eb87b10eae) (w 0x132c2c8c00b06ad 0x1f6c433c2d10cc7 0x11ac19d85410b12 0x209c3ea83110fa6))))) (q (q (q (q (w 0xc3415f82e30afe 0x12cc2a6856d09da 0x21a642d884e8b13 0x13b4188854d071d) (w 0x1cf2435c56d104e 0x32405a871f027e 0x17ac128825904da 0xa342be86c10b2e)) (q (w 0x1e1c113809d0f3a 0x21ac29f8219003e 0x11ac2c483d70dfe 0xc340c887d3057e) (w 0x12cc27684ef0622 0x209c2bf87d50a9a 0x27411f456d8ada 0x241ac45898dfe))) (q (q (w 0x21b6188841290d7 0x15b429885890f0d 0xb041a8456d904e 0x209e16d83508b13) (w 0x104a437c18909a9 0xb7441c4871871a 0x1541b686e890e7 0x1afc344487586ae)) (q (w 0x1fdc16e887490ef 0x15b62b687dd0afe 0x21e61a8800d06a9 0x213c43dc2df1019) (w 0x21ea43ec5410d46 0x1614330849910ba 0xdac1b482b10c0a 0x1eec3b085210a82)))) (q (q (q (w 0xf0c1b982c11002 0xf7c43e85a10c6a 0x15b42bf87f708da 0xb4c15f487b8582) (w 0x21ec3f5487d8616 0x21e42a684b310fa 0x21d62bf87f710ea 0x215e2d0828d10ad)) (q (w 0x3415f830d06a9 0x21ee2a684b305a6 0x13ba2ddc59f0b75 0x1541ab487d8322) (w 0x170c350868290ff 0x6b40fd45078a0e 0x8fa441c17f1103 0x5fc1214885844e))) (q (q (w 0x220a444c09d110f 0x1764344488380c2 0x2742c882429117 0x15fc1b687030f16) (w 0x89c130488d90f6 0x1b5c36a81ad111f 0x15f4147828d0da6 0x157c35185a10d7a)) (q (w 0x1b9c23683df099e 0x15fc2a0888d0dc2 0x15b443d887f0ae2 0x219c26a456d90ea) (w 0x126c26284cb0312 0x21d4259887b0ada 0x219e16083568adb 0x1cda43ac2c10785)))))) (q (q (q (q (q (w 0xd5a43dc733035a 0xf4433488d80b2 0x224e048823e9123 0x1e0244ac16d0489) (w 0x11b43e94897851a 0x11cc3f1489988d6 0x44a44cc8990faa 0x5ec11e489b8192)) (q (w 0x11ac238873e913b 0x1f8c23b8740913f 0x66c0f4489f913e 0x228e39987371143) (w 0x229609a81310dc1 0x229e147828d0ed1 0x178a454c149024d 0x57410f85bf0d56))) (q (q (w 0x22ae05381288bc7 0xe241e883af0a6d 0x20d61348834915b 0x1822457c5e90bed) (w 0xac432688b18d42 0x60426348b38876 0x22de04d8126916b 0x48c04c809b0f0d)) (q (w 0x22ee14682a69173 0x17fc45ec65f0cb9 0x189634886248bff 0x17e2313c65f0c4d) (w 0xa9c45fc6b10d66 0x230e239873e9183 0x195c462c6bf0c7d 0x17c62ce85f0918f)))) (q (q (q (w 0x16dc464c6b30bd5 0x17c62f886469197 0x15f2466c8c50d5d 0x114c15f48cf8d86) (w 0xc2c20c445788ae 0xfa442548d1889a 0x11d423c87d29097 0x177e2cd85de91a7)) (q (w 0x235623784790fa9 0x235e3b7846d0ee5 0x23663a6847b0fc1 0x236e39d847b0f81) (w 0x236c23e84790e79 0x1e1c239878891b7 0x237e10c825291bb 0x238625284a909bd))) (q (q (w 0x18d2471c6a70c71 0x1a4436248e58d7e 0x17862cf85e091cf 0xafa474c1810489) (w 0xf7c3c348eb889a 0x1acc35848ed8f16 0x16762ce85b891df 0x5aa2dcc57f0f2d)) (q (w 0x181415848f18fb2 0x23d6405816a91e7 0x16560ae85950b91 0x172623d846d0e81) (w 0x23de25684b30a71 0x1e722ffc5ff054d 0x13c247cc7a108da 0x141c0ae48fb835a))))) (q (q (q (q (w 0x23f624d84ee8a0f 0x18dc47fc6b30c81 0x240616d83568c6f 0x1dba481c2cf06ad) (w 0x1f62482c73308f6 0x1da2483c74508f6 0x1cda484c733052a 0x242648482970526)) (q (w 0x242e3b6847d0e65 0x1f4a461c8c30e79 0x230e461847b08ee 0x1fa2486c18103f5) (w 0x9b4397490f86f2 0x20bc35e491184de 0x9e4417c57d054e 0x1e9c13687289227))) (q (q (w 0x1c5413c877e922b 0xa441478732922f 0x246e26784be9233 0x17243ea84710e79) (w 0x247624987488b93 0x124c3fb491f8e96 0x23e118808e9243 0x248e3a284710fe5)) (q (w 0x14da492c44f01f1 0x1ca2493c4ad0966 0x24a63d387470176 0x1a3a495c65f0d8d) (w 0xf7c3b7459b8b36 0x24b635f86768d1f 0xb7c1ab492f8d46 0x9cc0cd82549263)))) (q (q (q (w 0x222e445851e9267 0x19da34cc6a70d31 0x1a5233bc51f10ee 0xb741ab46958d7e) (w 0x24d6030835690ef 0xb7400a493785ba 0x137c49686ae9273 0x24f600883569277)) (q (w 0x1f8a49fc8af04a5 0x160a4a0c7c508ea 0x42df89438d56 0x6540ce894582ba) (w 0x36402886de928f 0x252e35986969293 0x19b24a6c19b03d9 0x1d3234bc6970d66))) (q (q (w 0x86411d494f8a86 0x24a9c16d12a3 0x1a2a2c1c5850b06 0x4c1ab458591de) (w 0x255e2a1852a92ab 0x6ca4acc93d0251 0x1acc2ed495b838e 0x25540fd495d8bd6)) (q (w 0x22be457825492bf 0x25863fc846f0f9d 0x258e3c5846f0f09 0x1f0a4b2c0d9082d) (w 0x25064a0846b08de 0x127a2cfc59f0be5 0x17a4357449f895a 0x25a602f812692cf))))))) (q (q (q (q (q (q (w 0xd524b5c31106b1 0x11b43e0496d8622 0x2264188896f8f8a 0xdb436d497191aa) (w 0x11bc238873a92e7 0x1f1423e874092eb 0x6440fd497592ea 0x25e600981f892ef)) (q (w 0x1f024bdc1ad03ed 0x11c4381497d86aa 0x1124475497f8de2 0x25be46a896e91d7) (w 0x19f2445c88b03d1 0x17be2f7867d8d22 0x26060e481cf03ed 0x9524c1c18703ed))) (q (q (w 0x19e22f7c4e30bde 0x167c12849858d66 0x262602f8940930f 0x262e3fa846f0f95) (w 0x1814317c6ab0c5d 0x18663558618931b 0x263e15883070c0a 0x106a4c8c5430fa1)) (q (w 0x13e42b549938622 0x17c0078128932b 0x266616783d2932f 0xd14260499b87d6) (w 0x166433c866f09ca 0x7b42ed85dd0b2e 0xd162bd84930336 0x19ba2cbc48d024d)))) (q (q (q (w 0x110c20c45998d4e 0x19e622182be8bbb 0xf524cec4430825 0x2686007899f8026) (w 0xf4a4d1c3ad057d 0x59410b49a58026 0xf9c1f582be842f 0x26a616e83d4934f)) (q (w 0x84a4d5c4410cf1 0x15aa109c21502be 0x19f427142159276 0x26b603183589277) (w 0x16862d086af0ad5 0xac400089430c09 0x15dc11b85549287 0x1e2423a87848aef))) (q (q (w 0x1bf423a8700935f 0x26ce11382449363 0x234c3e184730f81 0x26d6113826691a7) (w 0x1b6a4dbc5e90d11 0x1dba4dcc6dd08f2 0x1dc24ddc76d08f2 0x12724dec76f08e6)) (q (w 0x11bc3fb449d895a 0x11bc3b949bf8f9a 0x17fc24349c18eda 0x119415c84668bff) (w 0x1134187841888cb 0x20964258824889b 0x105c4e1c3b10a6d 0x24fc45d49c58716))))) (q (q (q (q (w 0x271e1888350927f 0x126c3bc82c90eda 0x7dc40e49c98582 0x71443149cb83fa) (w 0x15a42b583a30656 0x16bc35780e901d6 0x106c1968416838b 0xe8e113853e8657)) (q (w 0x44a2d7c6b30b6d 0x9bc09882531196 0x211c24348cb852a 0x273647f86c0908f) (w 0x108c4e7c57d080e 0xc044a149d188d6 0x2f40e249d385f6 0x104a0e2c12d04f2))) (q (q (w 0x14cc2a949d5862a 0x21342be45338466 0x1394127852c8aa7 0x101c2d0863e849f) (w 0x13342a0855e8b43 0x137a4ebc4c50a6e 0x16bc32049d989f2 0xac445886288b5f)) (q (w 0xdcc4a1464186de 0xfc415f48b186f6 0x2f420549db87e6 0xa6c2be49dd85fe) (w 0x197c34486c70a3e 0x168431f86470d7e 0x8dc130463f880e 0x2ec08846c78466)))) (q (q (q (w 0xc03a49df852a 0xb6c1ea49e180f2 0x2796211840a93c7 0x121a4c1c98303f5) (w 0x1882463c409118e 0x418485930bea 0x27a628484ec93cf 0x49a446c2c11119)) (q (w 0x27b602c89eb828a 0x27b24f7c36d0da5 0xc2c1aa49f1812e 0x171e2e3815c93e7) (w 0xe744fac27710c5 0xe7635785650ad6 0x1dca4fbc2270a71 0x86429d49f986c6))) (q (q (w 0xd9436949fb8a82 0x15f4495863c93fb 0x27fe42988309257 0x15f232cc659090d) (w 0x10d44234a018d82 0x281614187149407 0x281e21184250efe 0x211a504c1790485)) (q (w 0x1acc3604a0b8846 0x1b062be86b18d62 0x183c1584a0d8aca 0x283e35785668c1f) (w 0x1314508c013098d 0x28560af84d51427 0x126c29b854d0a2a 0x21243234a178572)))))) (q (q (q (q (q (w 0x15f447386709093 0x1bd2473c4cf0976 0x4d45054a198142 0x2876362857c9437) (w 0x1dfa473c8e70ef1 0xa642be4a1f8afe 0x15042a6877f0ace 0x288632f863c8533)) (q (w 0x288e2be86b10ad5 0x1b1428f829d0af9 0x19c435f86910d12 0x1de426784bb0cd6) (w 0x1abc3628298853b 0x19ac33886bf0d22 0x73427a84910976 0x13dc3bb8515099e))) (q (q (w 0x1dfa14cc54d0572 0x123c20e8453073a 0xd9c1ae86d302a2 0x133c25d866b0d7e) (w 0xf5c3ba874f0ed6 0x9642cf86c8873b 0x51c48c466b8afa 0x289e1b1876c944b)) (q (w 0xf42514c1230e65 0x1bd2515c3cf0022 0xa62516ca2b07d2 0xa62517c7790b12) (w 0x1de4517876d0592 0x1ccc06488ca8533 0xf402a805f0da6 0x232e14e82c106b2)))) (q (q (q (w 0x232c14e82c90ed9 0x124410c82270ed2 0x13dc14c85370a76 0x1dc4516876f137a) (w 0x21e451342998ef2 0xa6614c8766853b 0x21aa465c151091d 0x1db2435c9a905ba)) (q (w 0xa743b949f993f2 0xa643bf857f145f 0x15f435885668533 0x1da4453826f0d63) (w 0x26f4518c767044e 0xebc2a68a2b0efe 0x139c29b853f0a82 0x15aa14cc4f70532))) (q (q (w 0x121c32e865f0d72 0x1c5427b89170272 0x1a3c3b9846d0efe 0xeb43b98a2b0ede) (w 0x107422584410892 0x28c2224c2990826 0x1534515877f1376 0x14dc29f8541075e)) (q (w 0xa6422484e70622 0x97c0d7429989ee 0x1ddc50b82988893 0xafc197829c8533) (w 0x19761198554853b 0x1c54399814101f9 0x207421580b90192 0x17cc28f856b04a6))))) (q (q (q (q (w 0x1afc30186890d5e 0x9bc2be86bd0d92 0x89c3b48289051a 0x86426787670446) (w 0x11d43bf8779066e 0xccc28688790eda 0x1ddc15f832f0a12 0x8fa35cc4f70532)) (q (w 0x1d9c50bc23d001e 0x104c3b846b98d72 0xccc19786b91463 0x1ae63bb8299057e) (w 0x197629b865d0a7d 0x142435c8a338936 0xa663bb8299057e 0x2e407280fb0e29))) (q (q (w 0x229a35cc12b04d2 0x108c31f4a35844e 0x13dc3bc846b099e 0x12642a5885c946f) (w 0xd5c333869f0582 0x1b4c30680550caa 0xdac1b683690562 0x1de43ba874f0ed6)) (q (w 0x1a3c1b1876d146e 0xbe41b884d70a42 0xcbc15f8389072a 0x1cca51bc2990eee) (w 0x15402f86d30266 0x1dcc51b8a2e8267 0x1dc41c5829c946f 0x1dcc3bb8299146e)))) (q (q (q (w 0x28de1b386d2853b 0x1440934a3982a2 0x28f61f686f49477 0x28fe40e81510de9) (w 0x912520c6890a3e 0x89c0538a43934a 0x15f42a988a71232 0x1af435f8a408aa7)) (q (w 0x11d451e848f0aa6 0xe343b888790eda 0x18122a9c779099e 0x181615886610d56) (w 0x12ec1b085490932 0x197c3518673109e 0xf0c31a863d0d7e 0x1bd231ac2c9099e))) (q (q (w 0xf5c31ec48f1472 0x21e43b689bb0c6a 0xccc3bf85530ede 0x1dac18d832f0a12) (w 0x135c29087750e9e 0xa7414c837109ee 0x53437a45538ef2 0x10ac35ec7150c6b)) (q (w 0x133c43c82f90c7e 0xdc43bc8389137a 0x1dc43bf848f09ee 0xe941d3857f0716) (w 0x154c14e8299057e 0x2394520463f8eee 0xbe42d046bf8786 0x1c5448b84f50856)))))))) (q (q (q (q (q (q (q (w 0x1bd41ce814d0922 0x1db416486bf07c2 0x1dfc28a81cd0c7e 0x1dbc267848f0afe) (w 0xe2c3b88389137a 0x1ddc15f83a5074e 0xdc43bc829d0aa6 0x12ea14ec4f70532)) (q (w 0x544369439d899e 0x13d422484188aa7 0xafc19783330a1a 0xac2224c49b0716) (w 0xb7c26246098c12 0x1334509463f89aa 0x239616f84ca8d7f 0x289c31fc63f02fa))) (q (q (w 0x28e63bb829d0936 0x21be262886f0995 0x17ae2f586b31401 0xe3c14c4a4584aa) (w 0x126c43782e107fa 0x1452523c29d0eee 0x291c15c8a150afe 0x1ddc24d8a390ee6)) (q (w 0x13545084a39853a 0x142429c855502c2 0x1dc41c582bf0892 0xa643bb886f1472) (w 0x21e214cc29d0936 0xc34435429d85f2 0x284618688788893 0x5c0384a39944e)))) (q (q (q (w 0x292650882be948f 0x12ea4cec30f1339 0x3242054a4b8922 0xf5405083fa949b) (w 0x112415f4a4f879e 0x183415844498eee 0x1dcc2248a268c1b 0x150424885368893)) (q (w 0x112451e8a2a94a3 0x89c051823e8893 0x246442688a714a7 0x19c434886c50afa) (w 0x29243b682c90976 0x12443bc84cf08e6 0x1dbc3bb85610cba 0x110c51744498892))) (q (q (w 0x11243b8830f0826 0x1dca224c777057e 0x1dfc51c86c58afe 0x11263bb82bf0892) (w 0x28ea517c12f090d 0x1ccc3698a39814a 0x295609581350276 0x32405e8a050ed1)) (q (w 0x26364c682b0940b 0x197c3234a57870a 0x28d651a884c8c8f 0x296612f866b0ed1) (w 0x28aa52dc8690ef1 0x27044dd8a5d87ce 0x298651a88e694bf 0x298e3b787790592))))) (q (q (q (q (w 0x50c532c0a30245 0x32438a873314cf 0x9bc12980b9017e 0x17cc3b382270ed2) (w 0x28d42be86c90c06 0x27b437a45f38432 0xf1c1b680910da6 0x12ec33886910c76)) (q (w 0x94a31dc779099e 0x4d4064848710be 0x1a4604b89688ce3 0x17c09380ed0251) (w 0x9bc338485f8146 0x8643b382270ed2 0x1d9a338ca350846 0x1db42b0846710be))) (q (q (w 0x1c5409c8a0a88cf 0x22c37a485f946a 0x119c1db885f12d3 0x1dcc34786710e66) (w 0x112415c8a630be6 0x14dc248853b07fa 0x1dcc09a884688cf 0x223431d485f8afe)) (q (w 0x27bc3b7885f0e66 0x1c5231dc57f0ee6 0x107421283b712d2 0x28d41b1876d0c76) (w 0x1dfc2bf87730d1e 0x14dc29d849108ce 0xc4c27643b78892 0x217e005812688cf)))) (q (q (q (w 0x21345128099048a 0x5b411e488d9232 0x1a9c33784bd0ece 0x223437a49698d86) (w 0x12444b4857d111b 0x1de426785f30a7e 0x25a6224854d0efe 0x121c4f286b90ad1)) (q (w 0x108c32d86430d6a 0x4a409f80de8cb7 0x1bd402f80a30162 0x1d9c33883a30e66) (w 0x286a298c3fd0a62 0x1bd404c87331232 0x289c2988767047e 0x1dfc4b487730d1e))) (q (q (w 0x11241db854d076a 0x1b4c09d8a0a876f 0x28d4338873313e2 0x1db42f9877307f2) (w 0x94a298c3d714c6 0x1da450285eb8bd6 0x18ec4f88a070e66 0x27bc1b18a350eda)) (q (w 0x15e43b983f904d2 0x864298877f0afe 0xeb429b853b0922 0xa641db83d7075e) (w 0x124453043b78892 0x2132298c5370a76 0x112231dc919014e 0x1d9a1dbc3b7145a)))))) (q (q (q (q (q (w 0xb2429846719432 0x1de4220886d0eda 0x1ad618888788a63 0xd6c52b46b98eda) (w 0xf0c25d808109a2 0x1a9c31c866f078e 0x1dac2be82c90d86 0x18e61ca85210eea)) (q (w 0x1dcc3478a350d72 0x14dc29d84910a62 0xedc3b887790892 0x154c24746b98ede) (w 0x364453455386ce 0x18e422449699232 0xedc3b889690ef2 0x8640c88a5893cb))) (q (q (w 0x2794248853f09de 0x18f43b9868f12d2 0x105c43680b90eda 0x112414c86b90762) (w 0x1ae63b783b70ee2 0x1dcc3b689690c71 0x14c420b886d0922 0xf5c1d783ad0a6e)) (q (w 0x11243bc876f0d72 0x27e2298c3b70ee2 0x18e6224853114ba 0x18e435cc31110d5) (w 0xede29883b70ee2 0x1dca298c3ad1455 0x26f4236886d0882 0x297c52e86398ede)))) (q (q (q (w 0x11ac35c877090d7 0x297c31c886b0ee6 0x10221dbc449076e 0x273420444498172) (w 0x28540d746398afa 0xb7c189841704be 0x14dc15c83b110de 0x7240d746b98a7e)) (q (w 0x1ddc35c425b84b6 0x1ae42bf865c8d73 0x23f424d84ed0eee 0x157a35cc299076e) (w 0x284c347886b899a 0x17b41378256939b 0x28ac4e686a50d4e 0x271405c825f0ed2))) (q (q (w 0x14fc10c85410322 0x14dc2a6877f075e 0x95e3b982b90626 0x1a9c35282df13ad) (w 0x14dc2a0868f0cb6 0xb6c1e745ed88d6 0xc443b885ed0cb7 0xed41d8877f04ae)) (q (w 0x14dc47e83af0a9a 0xa6424d84ed05f2 0x95e35c8773076e 0x95c15f830d144d) (w 0x13b43bb86b90ee6 0x95e14c83b70936 0x44a1dac16d0979 0x28d444643b78086))))) (q (q (q (q (w 0x15e42f9877e8bdb 0xa6429a84ef04b6 0xafc1d383a90ee2 0x239a2f9c2570eee) (w 0x1d9a352c7790592 0x5b41ab8009048a 0x1a9c160866f097a 0x15f436184cf11ce)) (q (w 0x1de43b786a50eda 0x17cc29c8491137a 0x1ddc15f83a90bda 0x15522f6c9bd04ae) (w 0x12c428945558966 0x135625784d48a27 0x143a28ac4b10a29 0x12c4288450f8962))) (q (q (w 0x17ce4c4889e8a23 0x15da299c4b30a65 0x55c0d145778762 0x152e255854a8347) (w 0xc1a184c2ab0611 0x55c0d243078556 0x87e0ac821e834b 0x5ba10ec1590439)) (q (w 0xab41c2416f82aa 0xe061568380870b 0x6821c1c2ad0705 0x5540b841a182ae) (w 0xb3615482cc82e3 0x125a165c2a90595 0x56c24a449782b6 0x12660ad8498892b)))) (q (q (q (w 0x2822337c4771061 0x5642f146a7813a 0x1ae615589e68bc7 0x251a361c9091145) (w 0xaac4e9483182ae 0x228e2358a0a911b 0x231a458c2ad1161 0x163c00048c788d6)) (q (w 0x164e2c980008b1f 0x22c3c5870001 0x1634000458b8b16 0x16362df815c8003) (w 0x5722dfc5c102b9 0x17140ae45c18b86 0x170e30382b082bb 0x15f2158c60b0561))) (q (q (w 0x1acc2d8457d8d92 0x16ce32f85b28b63 0x19822dac6030b69 0x1aac30845c58d56) (w 0x172e35585ca8c07 0x186a2e8c6ab0ba1 0x1ab42c346078d5a 0x16fe35685be8b0f)) (q (w 0x1a6a2e1c6ad0b85 0x1a842c5460b8d42 0x170635085c08b17 0x1992304c6a10c11) (w 0x1a1c00046118d0e 0x576343815c8003 0x169a158c6870561 0x19542de45a78caa))))))) (q (q (q (q (q (q (w 0x185632a86148b7b 0x18aa30dc6550c3d 0x1954328461f8caa 0x163e32a858e8c57) (w 0x175a306c6550c19 0x17d42c945d78bea 0x125e15784968b27 0x126224ac2af0929)) (q (w 0x129424b4499855e 0x12562528494892f 0x128224cc4a50931 0xea429944a1895a) (w 0x15de25985768a67 0x17b22fac2931265 0x95c15f83890716 0x165c1e945ed8eee))) (q (q (w 0x18ec12280130016 0x246451a884d071e 0xc3c4b484188ca3 0x195615c86510886) (w 0x197e1f083db0c19 0x126447186670786 0x1dac3ba88e7119e 0xc6c1b884d70a42)) (q (w 0xb2412b85ed0caa 0x26f43b78a490eda 0x17b415c87790eee 0x199602f83548cc3) (w 0x11dc3b68733061a 0x8c4046468788ea 0x2e438a814d01fe 0x103412d848f0856)))) (q (q (q (w 0xbe4198832d080e 0xdc429a84ed09de 0xf4a07fc6870572 0x124447382c10ce2) (w 0x280447f80ff0a72 0x3fe51e86870caa 0x3fc33888210ecd 0xa642bf877f147a)) (q (w 0x1dc433085ed04ae 0xf24087834c81ff 0x23fc4718625081a 0x96e50088cf143a) (w 0xc3c276849111cd 0x292427689c91376 0x3fc1c6830f0ede 0x95c14c87770caa))) (q (q (w 0xc4a07fc5ed0572 0x17b615f838b0c7e 0xe3a32ac1850451 0xc3c437866185c2) (w 0x95c3bb85ed0572 0x3fc14c849b09da 0x17b651286f481ff 0x23bc28f829f0acd)) (q (w 0x1a1e50e8a010b36 0x1a1c4de86711159 0x150451a84cf09f2 0x15fc29f85370efe) (w 0x1ddc15f8779093a 0x123a34dc0ff0ef6 0x13e426788591482 0x15fc29c877f146a))))) (q (q (q (q (w 0xe241d283a9137a 0x1de424e869b074e 0x1ddc15f80ff0ef6 0x94c4b385668d37) (w 0x36406a87691222 0x133c51a8687120a 0x15343bf84f91456 0x2e410c8541075e)) (q (w 0xe2c4e2853f0a6e 0x12743bb82bf0d36 0x1a6e07f877b0ef2 0x218a350c00b0489) (w 0x134443146ab85d6 0x9840b281b08d5b 0x15de22b85770aaa 0x99c13181c90361))) (q (q (w 0x1ace42c85f68393 0x23fc2b488350811 0x1b2642c8a010d5e 0x90a410c24d09c5) (w 0x1d9c33888ad82da 0xe3c30782e5097e 0x152428f82090b2a 0x2874343868910ca)) (q (w 0x1d3c3b5877510b2 0x17c43b44bf899e 0x26f423b876d0e66 0x13e432884bf08ea) (w 0x1dc42bf877f0cba 0x1dec3bc849d0eee 0x1a6c18d82b901fe 0x28d40e488a6897f)))) (q (q (q (w 0x216452041c992d2 0x242618588788ca3 0x288424783d70785 0x26ec164883b0ca2) (w 0x1dbc0e489090eda 0x13e41b8838d099e 0x110c2bf877f0cba 0x1ddc34d82b9097e)) (q (w 0x3fc3bd8779093a 0x1a6e1d389c2897f 0xea629c83a90a7d 0x2872499c1130e65) (w 0x251e3bd89d90cfa 0x11d41c489d50ee1 0x26f24b3c76d1376 0x8524c4c38b0712))) (q (q (w 0x1dc448b849105fe 0x107422084550d36 0x98a10ac77f09f2 0x159c134891701a6) (w 0x229c35b853b0a82 0x251c33e8a351232 0x1dec3bf84f913b2 0x150426686869387)) (q (w 0xea429b8a13146a 0x1dfc27c89c30922 0x27543b882ff0ef6 0xafc2bf876d042a) (w 0x3fc3bd84bf0eee 0x1c5413f81b0939b 0x2e4215826304ce 0x229c323840d080e)))))) (q (q (q (q (q (w 0x14d44ec89470cfe 0x19fe1b8877b0922 0x6c428f88a91395 0x96c0af86890e66) (w 0x4426684d510b2 0x284c51a82c1001a 0xbfc33f83a910de 0xe2c1c487710ede)) (q (w 0x1dfc27c877706e2 0x1dec25f857f0eda 0x1ddc15f89cd01fe 0x15ac51a86c09397) (w 0x11541d889170a76 0x9121d8c77f083a 0xd441aa84c30236 0x12444e182f9091e))) (q (q (w 0x28d448c884d0a7e 0x273604985928987 0x17c39949d3822a 0xf4269860f13a6) (w 0xbf418283550ca2 0x1d3c3b5877505f2 0x13e441d859d072a 0x1946095857f0efe)) (q (w 0x159c4ebc2770b29 0x125c29b86690a82 0x14843a787750922 0x28c24f2c8590d5e) (w 0x27944e182f90ca2 0x196c3b784c3091e 0x1dfc27c83b1096a 0x1bd21d8c57f0ef6)))) (q (q (q (w 0xec61d8865187e2 0x19fc4e1c2f906a9 0x28d448c83a900be 0xe2c3b8857f0efe) (w 0x15642b3467f8762 0x207448b82a693cb 0x4ac37a8151029a 0x17dc4f6c48f13cf)) (q (w 0xe9433f89f190b2 0x12fc4e583b1074e 0x3fc2bf8777057e 0x1db410a89668763) (w 0x17c49842158ef6 0x259e25f89050cff 0x8544b383e70cb5 0x3fc2bf83b11312))) (q (q (w 0x8563bb82bf097e 0x27721d8c2c31285 0x52451b465b8856 0x14ec1b885a092cf) (w 0x107422c8577122e 0x85415c80ff0eee 0x259c24745778ac2 0x246451a82ff0aee)) (q (w 0x3fc3bd84f9114e 0x259e19686648aef 0xe3c4c4c05f1201 0x15dc3b689670986) (w 0xae425f80ff1232 0x130e2b083fd042a 0x107422c89171445 0x10ac51145778ac2))))) (q (q (q (q (w 0x18d42b08715122e 0x130c27c8577091e 0x130e07f877b042a 0x9122bbc4910d7d) (w 0x21341c7863b030a 0x5940d886c68c77 0x28d431d853b0aaa 0xae425f80ff114e)) (q (w 0x18ee2b083fd042a 0x1db22c2c5850acd 0x1b1e17c82ff10f2 0x1974437837110e9) (w 0x1b1c4ec89678922 0x280441d89851442 0x28f42b087770ede 0xf5c10a82b9097e))) (q (q (w 0x18ec07f877b0986 0x18ee2c986328987 0x482363c3710a75 0x9d44a249cb8122) (w 0x444153803f0126 0x21642ce85f70226 0x287a4fcc81d1076 0x13e451144c38986)) (q (w 0x3fc0e44a058ef6 0x281e28b84de8393 0x137c270802f060d 0x1884307849706c2) (w 0x10dc10485950cd2 0x1c5448b856b054e 0x13e43a7876b0eea 0xcf426f4a098efe)))) (q (q (q (w 0xd44437876d0922 0x104c1b883c30582 0x251a19ec4f90eee 0x1ddc19e82f912ce) (w 0x288450089850ede 0xcf63bd877f1076 0x1bd4095814d1411 0x17dc19e83d7091e)) (q (w 0x280442c898511de 0xae425f84b50a42 0x1dc40e484430636 0x1dec2bf82150986) (w 0x12444a3433d81fe 0xe34209865d05f2 0x1ddc2bf877f067a 0x72422182b901fe))) (q (q (w 0x3fe10a84c30ee2 0x1cca0e4c371082d 0x11d423b876d1312 0x199219ec771137a) (w 0x130e48289bb0616 0x294332c2e107a9 0xe34209830b1216 0x3fc19e84430986)) (q (w 0x44207fc4bf042a 0x223210ac83b0b3a 0x264058433d86fe 0x216448c884d0dea) (w 0x122c48b85690d5e 0xecc1d6877f083a 0x1dfc3be854308aa 0x3fc3bb82bf08a6))))))))) (q (q (q (q (q (q (q (q (w 0xdfc51589bc86ff 0xafc22083a7075a 0x2334204437f8eee 0x13e417f85a088a7) (w 0x130e3238672897f 0x9cc05f84530ad1 0x252c10c852a88a7 0x13b22d0ca010d92)) (q (w 0xdfc247467389ee 0x9e446085688d93 0x4dc460c5430856 0x259e0e68514919b) (w 0x2826276898989ea 0x23060958a3f1181 0x1dfc36485ed0d7a 0x1af607f877d0afe))) (q (q (w 0x224a505ca130ef1 0x194435e4a158432 0x223235ec777057e 0x15dc2af4a198586) (w 0x25a453245778a4e 0x17b62f68919109a 0x124c427892f13b1 0x17b43b8492f8a86)) (q (w 0x27e438a45ed8d7a 0x1dd40a3814d0e66 0x1b4c095874f0ed6 0x27e61c38a2a92d3) (w 0x2e437a815112d1 0x104443c4969882e 0x1dec27c86b09437 0x286c20c83110d63)))) (q (q (q (w 0x1db44b48635122e 0x27e43b786c90c7a 0xafc2bf877f0a86 0x3fc3be837f0eee) (w 0x19442f686bd0ee2 0x22da2f6c777057e 0x294093463d828e 0x1c5235ec05f0ca3)) (q (w 0x1dfc35e81431182 0x11dc3b687330afe 0x15ec3b889bd08ea 0x1bd40a3848e8d7b) (w 0x1df435e89f9120a 0x1b2605181268d7b 0x123445bc93d024d 0xf9c48289bb00be))) (q (q (w 0xafc07f85ed0d7a 0x114a1bfc37f0eee 0x140c43144538856 0x185c16645ed8a0a) (w 0xc4450446178b26 0x23061b883d08d7b 0x25a605c821904c5 0xf524ddc08d0201)) (q (w 0x20dc2bb49bd801a 0x15de52d88cf0d32 0x17fa4fcc77702d5 0x26341c145ff8272) (w 0x273e17f89ce931b 0xf42504c16d098d 0x117c15f4a1f8136 0xdc42034a2388ba))))) (q (q (q (q (w 0x289e27c8564944b 0x14a2516c393079d 0x26c1e94a318922 0x28de52a8846946b) (w 0x14da51fc49b09d9 0x157a520c54d0712 0x2841e9454b8a96 0x29662a7853894af)) (q (w 0xe12297c52f149d 0x297e1e183c70102 0x28c2530c32f0629 0x1440924a318432) (w 0x1824326843c94c7 0x299611f8766887b 0x1992534c33100e1 0xc7c26f46658152))) (q (q (w 0xe345154a6b8652 0x29be16a83ce94db 0x1ddc51982b504ad 0x29c62a18a2684af) (w 0xa640e682b30a29 0xa6624d8a3f09ea 0x98a539c2d90995 0x9b42ff4a7581ae)) (q (w 0x29de11b85548bff 0x1c543998435145d 0x119a517c0d701b2 0x29e624d8a3f065a) (w 0x8aa53dc2e107a5 0x29f61338265045e 0x267253fc2d7057d 0x154a540c2b90722)))) (q (q (q (w 0x1dcc3bb86f513b6 0x1b042b44a8386c6 0x111c38a8273150b 0xd8c3b98543083a) (w 0xd8c3b98a811506 0x123a541c77f0efa 0x1dcc31a857707ae 0x1dc41bc854306c6)) (q (w 0x15de38a877f0ede 0xde43bf854308a6 0x15a2229c76f0ee2 0x23bc29584090496) (w 0x233c500869911fe 0xde4229841d150f 0x150c3b78a830ee2 0x159a229c77f0efa))) (q (q (w 0x1df42a184f904de 0x114c3bd8a0111de 0x1312229c7690efe 0xf0c24d84cd0582) (w 0xf6c1cc8a5b0abe 0x159c2b485031166 0x3fc171876b0eea 0xd744594a838ee6)) (q (w 0x3fc171876b0eea 0x218a544c3fd0ee6 0x2a0c2828503086e 0x1dac3ba85670ad2) (w 0x1dcc07f82e30e9e 0x2a2e2ac851e9507 0x10e430785950412 0x15242f6856b1512)))))) (q (q (q (q (q (w 0x23bc2cd826f1506 0x280450e88e3106e 0x1d3c3b58775119e 0xff407f82e30ede) (w 0x22ea21cc3630ee6 0x65c104825501ce 0xd74459860f0b2a 0x9bc50285670742)) (q (w 0x18042cf88ef09f2 0x10e43bd857d1402 0xb8c3a7876b0eea 0xd8c3b983fd01fe) (w 0x10e63b4877f08a6 0x9bc359c6b31175 0x2a261b8865c9507 0x95c512c2f91449))) (q (q (w 0x6d42ca42578532 0x126433484670a2a 0x135c12b86a50922 0x1dbc19d874f0eea) (w 0x114c07f82b30a42 0x10e43b883630ee6 0x102a546ca0111fe 0x281417f84f91042)) (q (w 0x1da43bf8a8d0ef6 0x261447f84390ee2 0xc4c14c48219402 0xcec26b84990d4a) (w 0x199c15985210ede 0x1dac3ba84270c1a 0x1dc43bf88210852 0x114c07f82e30872)))) (q (q (q (w 0x171a546c3630ee6 0xbfc27c84e3032e 0x1da43a78a8d0ef6 0x109c3068a01130a) (w 0x2084214876b0eea 0xb8c21c87710efe 0xd8c3b9845301fe 0x114e2488a888873)) (q (w 0xf0a410c2c90785 0x156c2b44a8986e2 0x71621581c4951b 0x1a1c26684cf1415) (w 0x150c3bd84a109f2 0x10ac2bb4a0b8efa 0x1dc41bc85a1083a 0x1dbc1bf8a0b1502))) (q (q (w 0x1dfc3be85430872 0x1bd22bbc3630ee6 0x20744894a0b87e6 0x4ac0a681510e2a) (w 0x2a46505848e951f 0xd8c3b986f5151e 0x111c48b8568951f 0x28044778a8f083a)) (q (w 0x1dcc3bf877d0a86 0x154a547c57706c6 0x1dc41bc85a1083a 0x15dc50586f5151e) (w 0xd8c3b9877d0a86 0x154e21c876f0efe 0x3fa2bbca0b01fd 0x2a3e1b187731522))))) (q (q (q (q (w 0x15a4548c5490bd9 0x114c4ec4a938ad6 0x28044c282ff139e 0x119c0d5851488a7) (w 0x1a94189849109ea 0x1dc4229877b04ae 0x10745498917088e 0x1d3c3b587750eee)) (q (w 0x23fc3b7877f0676 0xacc21c8a0111de 0x154c07f82e3056a 0x2a3a12bc3630ee6) (w 0x1dcc2a9825713ce 0x95e2be860106c6 0x10e62a183790b41 0x1ddc14c840f1465))) (q (q (w 0x103e1f6848e8533 0x15f43008a3d13d9 0x114e1b1877304ae 0x107422389171509) (w 0x150c1b1877308a6 0x27b22a9c77f0efa 0xb5451645a18c02 0x127c23346a5856a)) (q (w 0x13dc22c837f0d4a 0x15a42b2877b122e 0x280451e88ef14e2 0x150c2a98453083a) (w 0x95c3bf833b0efa 0xf4a229c3630ee6 0xfac338855385ae 0x1dcc12b845301fe)))) (q (q (q (w 0x244460425786c6 0x19c617c841888a7 0x10624f3c4950a4d 0xe444ea49ed862a) (w 0x2a56113823c951f 0xd8c3b9857f04ad 0x113c22582be84af 0x13d419989668897)) (q (w 0x174c0d1496789da 0x2941e94a978b82 0x86c2954a9985ae 0x2a760c282429537) (w 0x24c1e44a9f8146 0x14340d74aa186fa 0x29ea551c4ed09ea 0xe442094aa58152))) (q (q (w 0x2aa613788ba954f 0x9824f4c30f13d1 0x17440d04aab8456 0x1a6429345d18b1a) (w 0xdc450f4aad919e 0x19ce17c8672955f 0xdfa558c0210169 0x27e2559c2b50572)) (q (w 0xcf24fcc285050e 0xde4410433d86ee 0x2ad605c81229043 0x8fa410c92b1041) (w 0x181424b4ab7879a 0x124443284ba9573 0x1be01a806e9577 0x285a55ec38f0a6d))))))) (q (q (q (q (q (q (w 0x17142c64abf844e 0xc341a84ac18932 0x2b1617c85889587 0x1af44b382b9154d) (w 0x41405c8a28958f 0x191c1e284090122 0x1312514c12b1442 0xbc4c74ac985b6)) (q (w 0x2b2e1d2886c931f 0x28a641d8a29108d 0x24ce01e805f1265 0x6ba514c3791451) (w 0x18641844acd839a 0x4cc4984acf91e6 0x2b1e1888ac68267 0x2b4600880070165))) (q (q (w 0xf0a569c44b0831 0xb3c5164ad5859a 0xeb45654a2d856a 0x2b5e16883509597) (w 0x121a56cc5330af1 0x95c3b68a55107e 0x20fe3b9883b117a 0xc444368a1b0831)) (q (w 0x28a435a87709437 0x1db441f876f0d1e 0x20fe3be877304ae 0x15a2514c2db0b21) (w 0xb6c3314a558a86 0x1db409988468cc7 0x1db4331868f04ae 0x20fc250877304ae)))) (q (q (q (w 0x170c30982ca8267 0xdac1b4854515b7 0x1dac3ba88e714b6 0xda42e14add84ae) (w 0x6dc27045c38c26 0x18342e384fd0a3e 0x133c1b583690a8a 0x1d3c3b5877514b6)) (q (w 0x261442c86890926 0xb2a56fc7791402 0x1dac3ba88e70b86 0x2b741f183e504ae) (w 0x1a3c56f45c38772 0x4cc3bc84930b86 0x1df43b9883f0ef6 0x170e15a84628267))) (q (q (w 0xd5a41fc2090b29 0x17c0944add85a6 0x2b8e4d9876895c3 0x268a572c03d06ad) (w 0xbcc41e4ae7865a 0x1ddc24d884310de 0xad431f4ae985b6 0x2af231fc49b0eee)) (q (w 0x135c24d863f0ada 0x18fe02a89308adb 0x95c3b6836d0da6 0x29444734aeb8ee6) (w 0x1543694a5194b6 0xf0c160836d06ae 0x29445108a8895db 0x1541ab82c11076))))) (q (q (q (q (w 0x95c3b6836d0da6 0x1dcc5758a370ede 0x20f43b741338266 0x4cc1eb82570eda) (w 0x4ce3b9813307be 0x209a51bc3cb06a1 0x26411f4a51862e 0x10e454387689513)) (q (w 0x2a1e2f2821c8873 0x1a7a577c2190a59 0x86429c4af18c1a 0x28a651484ca95e7) (w 0x2614270836b131d 0x1dd42498a01128e 0x1dec27c82570ed6 0x238c16683c6931f))) (q (q (w 0xa40894af5919e 0x2bde0cf80c509c6 0x23cc30189cd15e9 0x10b4240836b0c1e) (w 0x107450d49cd8862 0x4cc211877115eb 0x2be612b876d0ee6 0x12844c786630ef1)) (q (w 0x10b412b876d15f2 0x1dcc09984230862 0x72257cc77f0efa 0xb343b483c3145e) (w 0x27344798af70c06 0x1d3c3b5877506d6 0x1dc4218842d083a 0x95c3b981330846)))) (q (q (q (w 0x167442c865709f2 0x28044c2883b1442 0x286c3bd898f0902 0x95c3b68af90ede) (w 0x1dc4218842d083a 0x1df43b981330846 0x2bd409941c98efe 0x13924c7c2570eda)) (q (w 0x17c48149cd833e 0x105c3bb8387057e 0x1ccc06a84190616 0x107421a87150392) (w 0x108c3b882570eda 0x240e3b981330efe 0x1640a089cb0789 0xdb441d86d31442))) (q (q (w 0x1dc406a82570eda 0x105c1b889030ede 0x1ccc3b8841d01aa 0x108c21a87150392) (w 0x12043b9877f0266 0x21ca02cc7730266 0x16412b876d071a 0x4cc3bf84230ee2)) (q (w 0x61447241c98ee6 0x21e417c894690e7 0x95c3b684b5092e 0x1dac3ba836b0c0a) (w 0x10b42188521131e 0x1dfc211877100b2 0x2b8a302c1330ee6 0x1ccc4e98767018a)))))) (q (q (q (q (q (w 0xf402f89330016 0xb0416383570c1e 0x1dd41e283c30122 0x19aa481c74f0ed6) (w 0xea40008219004e 0x20452f82bf0c62 0x44408982c105a6 0x24cc3b4873306ae)) (q (w 0x105c05c80d701aa 0x21e4185890306e2 0x127441d859d1442 0x1ddc3028779131e) (w 0x10c4216874f0ed6 0x1640e4876f0a42 0x10d438a82570eda 0x1dcc3bf84230ee2))) (q (q (w 0x1dcc2408133083a 0xe941c940598266 0x72602a88768223 0x1dbc3b9836d0da6) (w 0x1dca21ac2570eda 0xbcc43746058902 0x180c56a46d3898a 0x2bb2399c36b11e6)) (q (w 0x95c3b6883b1442 0x1df421a83790ee6 0x288439944358ee2 0x95c3b587751076) (w 0x1dcc24084348e67 0x128451444358266 0x1db421a82db131e 0x263c21a490384ae)))) (q (q (q (w 0x24c405c8932928f 0xdc420b883b0b3a 0x1db421a8133083a 0x1514435493384ae) (w 0xc8c1608733098a 0x20ec3518a210786 0x4cc3b9893310b2 0x1284481876f096a)) (q (w 0x240c347877d128e 0x2b7c3bd486b8ee6 0x1dcc12b876d1436 0x21ac21a8133083a) (w 0x10d609986050efa 0x27e42bc832f104d 0x21bc5278535113a 0xb6c3bb82b30572))) (q (q (w 0x109438a841d14a2 0x2ba43b981330ee2 0x16412b876d086a 0x14be297886e8c0b) (w 0x153429782b314a1 0x2ba416d87770c0a 0x95c3b68059086a 0x281c2a5452f8ece)) (q (w 0x18342e2869f092e 0x20dc4c2836b11e6 0x1ccc4678a010802 0x1dbc347856d0ef6) (w 0x1dac3ba84b50a5e 0x14842b082570eda 0x1dc420f8421086a 0x14be02c87730266))))) (q (q (q (q (w 0x183434f885b0a95 0x15843b5877506d6 0x107c21084350a42 0x133c3b981330ee2) (w 0x120402c852f0ef2 0xafa240c1330ee6 0x154297c9f315ba 0x2b722b6c7770716)) (q (w 0x153415f860580aa 0x15b420985370616 0x1ddc4c7849d13de 0x10d4099841d0ee6) (w 0x95c3b6848100b2 0x1dcc099848315d6 0x4ce1bc83c480b3 0xf0a21ac84b1469))) (q (q (w 0x1abc549448186f2 0x1622b6c8590907 0xc34250469f947a 0x1cce159886f06a2) (w 0x1ccc160892b0901 0x276c37a47338a42 0x296c34f876f0e66 0x1ddc12b876d07ae)) (q (w 0x10e2399c0590a86 0x28b43b783790a86 0x123c20e845906fe 0x95c3b685210e66) (w 0x16221cc77100b2 0x26cc3b347338aee 0x9bc3b485910012 0xd5c42c86af1526)))) (q (q (q (w 0xb8c3a7876b0eea 0x3fc399848f083a 0x1db43bf84390efa 0x3fc169805904ae) (w 0x95c3b684390efa 0x16431a877f00b2 0xe6443a876e8873 0x22cc34f84c507ae)) (q (w 0x29c43bc848f0646 0x133426784d30c6a 0x20ec34386af1442 0x14842a184a110b2) (w 0x38c23f876b0eea 0x164602c877b09f2 0x123a34fca0b00b1 0x1df407f869f0c6a))) (q (q (w 0xff42238a1b0b22 0x95c3b680590872 0x10ac54244398efe 0x10e448b87150ee2) (w 0x127a2c8c77f0a86 0xd444b3837f05a2 0x1ac450d83110886 0x148448b85430b22)) (q (w 0x1dfc12b876d00b2 0x272447344438872 0xa6614c86bd0922 0x16422185770ef9) (w 0x2acc23489f08aef 0x110c3be80ff0566 0x16462bb843900b2 0x286a31ac2cf1031)))))))) (q (q (q (q (q (q (q (w 0x1dbc1598ab30532 0x3fc2bb85910c6a 0x1db4221877d00b2 0x10742d0425784ae) (w 0x15dc12b8a050afa 0x10e402c89170efe 0xa6610c823c84af 0x16602c857f04ad)) (q (w 0x138212bc21b0b05 0x63426a44398322 0xcc401c444385e6 0x16461b4860e8aef) (w 0x21ba2d0c0bf0811 0x294094469f8936 0x1cce16e83d28d63 0x51436a836d0f15))) (q (q (w 0xa0c38b474f828e 0x1dd621184250f2e 0x1e123bbc36d0da9 0x2abc204485b86c6) (w 0xc9c1cf886290d7 0x6fe07580e9037e 0x1e4a193c097024d 0xe7e27b84f909e2)) (q (w 0xf4a43ac19103d1 0xd9c36a489d87da 0x144481c78511cf 0x9b4359492b80be) (w 0x24ce1b1878a8d67 0x1e124a3c1ad0f25 0x6b4133498f86ce 0x272e00781f89393)))) (q (q (q (w 0x1bda4f7c49b09e9 0x16e43c549f1812e 0x27e6212842b13e7 0xe7a502c41106b1) (w 0x251e3b384f9128e 0x49c36a81450ded 0xdb4503c92b13e2 0x286e26985ec9417)) (q (w 0x281c4958877131d 0x49c3a786f69453 0x17d43c9474f9256 0x7ec1ac87670622) (w 0x1e143a7800f0022 0x24ac514878708f2 0x17dc2f482550322 0x225c503820b1552))) (q (q (w 0x3643c0826d0172 0x15fc3cb80d50e2e 0x18042be8a0b0f16 0x3643c088971552) (w 0x281c105857f0f2e 0x14ea2faca0b0f16 0xdc42a0839f04be 0x10242b4856b05f2)) (q (w 0x1e5446288ef0816 0xa9c46685f70bf2 0x9e44fc820b0172 0xcc03d89448e9f) (w 0x3ac07484090062 0x1aec35785b5118a 0x102c26184bc8063 0xbe40b687910922))))) (q (q (q (q (w 0xe7c0fd88fd09de 0x1e5450d8793035a 0x15242a184f709f2 0x213401885690ad6) (w 0x27e413c80df0e9e 0x1e343a8878301c6 0x15fc3cb80b91256 0x1e24505878b140e)) (q (w 0x225c54140318bea 0xc438b80d30f02 0x281c105857f0f2e 0x2372018ca0b0f16) (w 0x17d401889af10ee 0x27c409340319256 0xc649580310256 0x52436a8357131d))) (q (q (w 0x4a40088a0b0f16 0xc64958031024a 0xce06080c50b25 0x163a075c1ff0b19) (w 0xafa1cfc0c3018e 0x171a2dac45908aa 0x8bc13345f583fe 0x1094463474f84ca)) (q (w 0xebc1d28536912f 0x231e02981f8875f 0xeba466c1ad04c9 0xe941c748dd8936) (w 0x263e01486b89257 0x19e24d7c01303f5 0x256c0fd4679875a 0x50c092495b83f2)))) (q (q (q (w 0x27e6031835693e3 0x18de20686370785 0x281e277832f0625 0xad41fc4a0b89ea) (w 0x2bc42a543f787ee 0x28a63c7816a87f3 0x1c2517c2911075 0x16c0fc4a35800e)) (q (w 0x28fc24d8988947b 0x284c17982be9313 0xf4a527c49b11ba 0x7d2528c127001a) (w 0x75401c4a5b82ee 0xafa01cc0f901f6 0x1541a941d585a2 0x23ac20b4aaf85ba))) (q (q (w 0xafc1d6841691d7 0x2b7e0b681ea9567 0xb744ba88390b91 0x1d0241cc9750b92) (w 0x149a571c6cf06da 0x8cc11546978d2e 0x17062e0861c95d3 0x138230ec00f07a5)) (q (w 0x19f428f84bd03be 0x7a2575c59b10ca 0x212c4bf4aed8bc2 0x25d449183510616) (w 0x172444f88390796 0x172441e89749073 0x20e602e85c99072 0x9b444fc8af1175)))))) (q (q (q (q (q (w 0x7e40fd81fd0322 0x258a457c12b0af6 0x29409388af02fe 0x36406a87a10e46) (w 0x20e44a0896f0172 0x20e44b786b10b92 0x8bc14546b18b92 0x2562491c1cf0517)) (q (w 0x20e435887a101b2 0x21dc44c49758b92 0x25d6358883912ea 0x25fe358883910ed) (w 0x256a578c11107a5 0x4400789ad12e2 0x6ca57ac5c9014a 0x91c57a41b382be))) (q (q (w 0x1ac641c86b112ea 0x14fc29b82330451 0x22bc0bf878a95ef 0x49c05c80d50e46) (w 0x20e42e486b10252 0x25fc44c46b192ea 0x14042b346b18d62 0x25bc32885c88a03)) (q (w 0x20e62e4805d0ca3 0x14fa4bac3670dc1 0x8cc29f497f871a 0x2512119c38d0a6e) (w 0xcac5594af98372 0x1c740bf88ae9567 0x36406a81190f36 0x1ac423785c90172)))) (q (q (q (w 0x4664b188391282 0x258c08c805d1155 0x11b423787c10b92 0x60412141198d62) (w 0x9bc131879c9073 0x18c4ac4afb84d2 0x1e1a4acc1190b92 0x23e438f88af02fe)) (q (w 0x35405c86b108da 0x256406c8af5024e 0x22be2e4811900c6 0xb744d484111359) (w 0x256406c8af5115e 0x22be2e4811900c6 0x11b43e9806310ed 0x11ac45785c90232))) (q (q (w 0x17cc09341198d62 0x17ce44c85c9014a 0x22ea358c19b03cd 0xf4a457c26d026e) (w 0x256616e89a9074a 0x22da4d6c05f0d91 0x258a45bc5c900be 0x17a41298219048a)) (q (w 0x1b8410088af0bee 0x1c8c028800b04da 0x36406a811d0f42 0x1dcc2e4857b0172) (w 0x294091411d8232 0x22dc4b78651023a 0x94208ec5f30b92 0x13b22f9c1e912ba))))) (q (q (q (q (w 0x1244328c4f5159a 0x17240288972915f 0x172402f811d08de 0x22dc09385c8916f) (w 0x17240518786916f 0x29445b811d08da 0x1dca08ec5c9116e 0x149a45bc1190406)) (q (w 0x13dc278495d8926 0xaa456d497385f2 0x14ae4a5852a959b 0xd5a56dc5e103cd) (w 0x12944a24af58796 0x26143364afd855e 0xd2c1a484c109ca 0xe344b083450926))) (q (q (w 0x27044a0816d1342 0x46432843458232 0x6144d0838d093e 0xd121a5c9410486) (w 0x10441a589bf0336 0x90c0c289a11316 0x27043d087c512c6 0x172409480d90232)) (q (w 0x227a1a2c8771282 0x26fc0cd826d0406 0x270408e812b0af6 0x127c08c86510232) (w 0x90c0c289a1071a 0x10444a0846f0f36 0x36405c82431342 0x3541a2846f0e3a)))) (q (q (q (w 0x172443b89410252 0x1724052887712c6 0xd2e0eb8514868b 0x258a237c00b0485) (w 0x172408d800b0486 0x132a08dc345023a 0x17ca44fc00b001a 0x17c08d45f38af6)) (q (w 0x235a08dc5c9068a 0x132a08cc11b0232 0x51437f43458022 0x4742e4836d0dba) (w 0x21e2236c46d0236 0x38c0a948d792e2 0x16b402680cf00ca 0x161c00080990b46))) (q (q (w 0x1c8c09f8702819f 0x11b408e85c904da 0x16b6236878a82a7 0x2e404180cf0251) (w 0x94412a803d004a 0x2354081857b03d2 0x46408d889907fa 0x17242d6875b0f6a)) (q (w 0x22ec2fb85e90bb2 0x474095846d116e 0x235c3fb40cf82a6 0x46c4b780cf0336) (w 0xa62067c46d0232 0x79c128811982da 0x90a08ec5e10b3e 0x16b64cb81538146))))))) (q (q (q (q (q (w 0x23e42e480d912de 0x33e08d8899019e 0x1e2a08dc3a70721 0x49a067c46d019e) (w 0x15fc067446d807a 0x54c02f89548b93 0x11cc46988c30f12 0x7ec12f82449133)) (q (w 0x13bc19784f4916f 0x1e6c1b386d6865f 0x222e101888a9177 0x116022804b0d9d) (w 0x11439d80410db5 0x234e0258854808b 0x235639d83630e81 0x1f222eec30f0bb9))) (q (q (w 0x34c09148d786c6 0x2506499878491f3 0x9924b0c3630e75 0xd2e19784ef0696) (w 0x9bc4b1c9870af9 0x6842c785d492df 0x25c606c82668343 0x261e04b805d024d)) (q (w 0x262e0fb800b03e9 0x1cd24cbc3630f35 0x1d140b549bf8522 0x2bfe1b386ce9383) (w 0x2c060bf809d0489 0x132a581c2df0029 0x126c2634b058936 0x2c260a28a3a960f)))) (q (q (q (w 0x2ba555c2811555 0x142c2774b0b803e 0x992587c1a9161b 0x1b324c0c1a71302) (w 0x51c0934b1186da 0x2c561b686d69627 0x1f0a58bc3630e39 0x19a424b4b1986c6)) (q (w 0x4c5784b1b8b2a 0xcac18a4b1d9342 0x5fc1224b1f8836 0x3457889bc9643) (w 0x2c8e4c887ce95e3 0x1e12592c5431025 0x124c3c84b278592 0xc0417d88b09653))) (q (q (w 0x2cb61b386fc9657 0x26fa597c02100ed 0x6b45054b318062 0x1b1e2a086c69417) (w 0x1b6a4bac9750f89 0x25d4599c36d06c6 0x1b941b387c892eb 0xacc15a8468966b)) (q (w 0x2ce627c8748966f 0x7ca59dc175118d 0x7ce107817500a6 0x1aaa4e5c0091395) (w 0x159c2b281bd0646 0x133c28f41bd8a3e 0x218a59ec2030d57 0x26142704b3f8646))))) (q (q (q (q (w 0xbfc2054b419402 0x2d1606b84169687 0x138234bc6970975 0x108c39f4b478336) (w 0xbcc17788429693 0x2d3612182289697 0x198432e8abd0a9e 0x4c3a283130572)) (q (w 0x126c16f82e10022 0x14dc2a88b4c969f 0x2d3c18782bf0716 0x1d1416c80130022) (w 0x271415f45518936 0x2d3624d8745061e 0x2b8e039857f15c5 0xae419886610cba))) (q (q (w 0x284c0c68b4d0626 0xb6444f80071382 0x1544112825f0356 0x154616f849b0e8a) (w 0xb6415f830f071d 0x154429f83a905c2 0x13522a8c49b0e8a 0x153428a8a1302be)) (q (w 0xafc277838b0a6e 0x1d142a8832f05b2 0x154419783130936 0x19722a8c2df0936) (w 0x126c15f838f0a12 0x2d3615c89888a13 0xeac059c0b30de1 0x23745a6854d0a6e)))) (q (q (q (w 0xb8400380110a12 0x154451f849b0e8a 0x14dc2a685148a13 0x2bfa46ec2b90716) (w 0xcdc26a818d00e6 0x227c00388dd057e 0xb7c39d87451426 0x154427a8a3f039a)) (q (w 0xb6616c85090936 0x14e41128183035d 0x1436980b28a13 0x14243a2800f0472) (w 0x126c16c84cb02ca 0x14e41d485548167 0x15840d586550473 0x132c0c480b31382))) (q (q (w 0x142616c88430936 0x1d022a8c6550995 0x227c57146558afe 0x14243a684d505ea) (w 0x2cc4e081c70396 0x210c24d84cb0312 0x88c39a40b385b2 0x142c4e0854f0a72)) (q (w 0xb6442184cb0312 0x71e24d80b309de 0x72e24d82d90aa1 0x14e40e582270e69) (w 0x62426a82b50aaa 0x59416c88430996 0x13bc0e3832f0a2a 0x59c49b0166)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(24,1491103),(25,15089733922307694649371),(28,66498447071048940483936400),(34,927828394320977935),(44,95663820357678),(55,53199119357155448965939336),(71,116560246309013),(89,1094503917570736158),(103,1835103),(117,1747451634289860642),(127,1094498417932353582),(136,133055538471123),(140,12281339943),(141,133055739773139),(142,1072111384665053200903825645610),(153,103367400751576146292432918),(169,12282282143),(174,220458792615970),(183,19730382887),(184,19730841639),(208,163425616307353245216382533642),(209,10994736874783114616842),(210,10994736881380184383498),(217,128655344099497),(222,517290344743221005784890492409459530809378),(223,3166841946426044125748030028568937427311501338),(226,8356662271940812681817596153290781),(228,14430101649),(234,8523422699330979070151),(249,96218677321873),(265,11879694480),(266,3468267126628559306774),(267,99517681959056),(270,168229171781650),(271,168232929878034),(281,1094498968963571893),(284,1135040711928217778),(295,7505387856700126030729720984199195),(299,117572279005929654859350026),(301,1906771834127569157532403368443935),(325,1135011021960085660),(332,12282282035),(334,1695819),(344,14794739153262386675778),(357,1468220762757857351),(358,1468229558850879559),(387,12175256455500821782538),(388,12175328513094859710474),(403,87971601784974),(405,120410617782426),(407,129207784546474),(414,284756435538809092576119423010),(418,127008760971415),(421,9298217483319410770074),(447,1013422079767593006),(448,12470404365078758055954),(449,12470512451469814947858),(450,12470512453668838203410),(462,196819494387782),(463,14942272563556993196059),(465,1094498968359362743),(468,133605831123122),(471,133605831155925),(472,16617114724944771795730637837180223498),(474,1612380482799722594),(475,708130115142863265445177409553),(507,123159866687640),(508,62476231102963663551733362021586501698),(519,1013430876867133593),(538,8412683683694915084441),(540,1630397080600928354),(542,2515266406971510306941989988876316),(545,15638143153),(548,12765845008632473411666),(549,1026942225773822109),(550,1139539913039519898),(553,118761684885527),(555,1139536065151606984),(562,1135030266232520860),(563,8707921672962785788108),(566,87971601760271),(567,12282151055),(576,103367400751576146292432966),(577,1020100374992779489173064613922),(586,194620672491619),(587,194621209362531),(588,194621209395299),(590,15705358563),(591,16242229475),(592,16242262243),(607,309517352055422027111600873532),(609,2941275),(618,15638003880),(640,14020088509751536091181),(643,37480722275698114281439266),(647,138554371817676),(648,138554371817644),(649,130307833036972),(650,138554371571884),(661,1878064824006098994),(663,1026941125792489614),(664,121510465020114),(665,16443400371),(677,113652751979875015265550420),(681,118761685852310),(682,138554908508340),(694,2535548816877467165197195614322722),(699,111611974123661),(702,28991799358),(705,1751936541212688394),(706,1661896989761962044),(707,1769950939722170378),(708,13893189703),(709,1787965338231652362),(710,213311967035426),(711,1823994135250616330),(712,15052993577441682849858),(713,1842008533760098314),(714,224856839127074),(715,1013429223841513614),(716,3449191),(717,3481969),(718,3514655),(719,3547451),(720,104575551798932480008347677),(723,3318031),(726,113811735699610),(727,2842911),(728,3416349),(729,3514653),(730,1026944424931295389),(732,15100985468),(733,3547423),(734,3318049),(735,216060746104866),(736,181975885643810),(737,8265136760399987286172),(738,3187043),(739,222108060057634),(740,2072671),(741,3186983),(744,30225285519868054676455434),(747,3350827),(748,3383599),(750,1058469622188712090),(751,3481903),(752,3547439),(753,513465336524537874),(756,3383611),(757,3468267142023601340442),(758,37782953703571377449615394),(759,267427389981714209783853432858),(760,2842939),(761,235226743528457478738983337998),(762,1819509228327788578),(767,240188780772721977534622072861),(768,3547457),(769,3187015),(770,13893181585),(771,3219787),(772,14647165200672710262850),(773,3252597),(774,14942313105852063088706),(775,15052993570294320398402),(776,3285347),(778,3318087),(779,252563344724350999822212415498),(780,3187019),(781,3318091),(782,118761685827751),(783,3318097),(786,3481935),(787,3514703),(789,3318109),(791,3187027),(794,8966104026902922125513),(795,232760233695066539720165605402),(796,3468402267056396288026),(797,1526756559844163594),(798,1013428124329910414),(799,15503843473),(800,247617025176151133020431597584),(803,3514715),(808,1058470170803519662),(810,139098824900638),(812,15348127970173423124512),(813,856692290065372727563801321501),(814,9298253513218558951634),(815,14942313108601580388418),(816,1040451374918820039),(817,127008761372879),(818,127008023134391),(821,3468267141473241481242),(823,10551947470165694996502),(824,120960977158219),(825,129207783759947),(827,199568609050672),(828,8412728729038447386824),(830,3481963),(831,15503843487),(835,4612208495364770873406),(838,3088753),(839,963865984279191598),(840,113810192195737),(842,3383667),(843,35063091988392191936053318),(844,3449203),(845,133605831188693),(847,8966176092744169619654),(848,100617260548239),(850,8929264583050610270409),(851,12282306713),(853,202317388111920),(854,259998541779512093326545616930),(856,91277847263391892245962790),(857,3468267141473107181597),(858,15772377295),(860,32039412254177977467813898),(862,9298217483321558556876),(863,15503999081),(864,25569247294),(865,747772005199160331514836926478),(866,139099898642478),(867,133602609111123),(868,100616052662414),(873,1040456873416532166),(921,118761685901462),(935,102816485294234),(954,6973711533054597242971),(955,12214992993),(1036,1094495120471548102),(1037,13429788191944845393964),(1038,11678122033),(1039,196819561537603),(1040,284757342343890301735884415038),(1041,196819561537571),(1042,1026938926232289433),(1043,127008023109834),(1044,91276186993368266130579473),(1045,3383655),(1046,126458870440032),(1047,423372453860212768),(1048,3948053628023619280914),(1049,113813010899089),(1050,102816283074587),(1051,3449209),(1052,127005875363990),(1053,28723363902),(1054,14497276111),(1055,224856839168034),(1056,8264979067335235330075),(1058,118761685827727),(1059,3579091739248066805792),(1060,23287545918),(1061,1026940026482163865),(1062,12215238719),(1063,206715971493976),(1064,8486484160886587252763),(1065,19261014078),(1066,3468267126628559273998),(1067,27716730939),(1068,27716730942),(1069,13825917025),(1070,522474188201197638),(1071,91819959640214),(1072,86871083065374),(1073,30226244885683271100629026),(1074,3481959),(1075,13892698183),(1076,522474187932762174),(1077,7018248577946078808968689353449498),(1078,1058466873409683663),(1079,1040456873416392902),(1080,1094495670428688586),(1081,127008761307319),(1082,11142603570144931602446),(1083,14430101646),(1084,1695946),(1085,8670739917045080899614),(1086,129758144512043),(1087,13893157009),(1088,1058448728514674830),(1089,1058459724436398255),(1090,133603213631638),(1091,12282355862),(1092,12282355865),(1093,3984965128370524602382),(1094,247615514018881117783834509330),(1095,1094478076094898346),(1096,13892116495),(1097,12282380311),(1098,100617260548135),(1099,29319808829438021958082586),(1100,119861129502807),(1101,708130115585585138057680773134),(1102,1013428126947156118),(1103,15503999119),(1104,91277847263391892245962766),(1105,4612122917624927993888),(1106,123154966257695),(1107,12483674175),(1108,1013397337400287374),(1109,968374535870169230),(1110,12282150951),(1111,1058456975590146147),(1112,247615514129579597174357114890),(1113,2028478672963555933725056765018140),(1114,1044962122311065775),(1115,56524034363536096271450254),(1116,720663361889706070),(1117,113262181089338),(1118,3514721),(1119,3121473),(1120,118761685434451),(1121,119861130018911),(1122,3383643),(1123,96768768655505),(1124,3416379),(1125,1013430876934185105),(1126,1058449279075868826),(1127,28186492990),(1128,1139531116141191322),(1129,28412671625756449282711574),(1130,123159128031262),(1131,15369617505),(1132,1135024764445753439),(1133,117661569892447),(1135,11585361456711785209882),(1136,199018786103370),(1137,3449175),(1138,127008761307302),(1139,12214992975),(1140,1040432131183337622),(1141,9335079442422691332250),(1142,123159665098841),(1143,3416445),(1144,963869287847886934),(1145,14315123807345938333762),(1146,1135006073687965820),(1147,16309330098),(1148,842261101920100502),(1149,1062978718233223343),(1150,1094504467595583658),(1151,3416411),(1152,127008023109774),(1153,13825917072),(1154,963865988372881454),(1155,125908443971679),(1156,14698537165),(1157,927837191353917486),(1158,1040432130981970062),(1159,8486484121853924925523),(1160,138548934582331),(1161,4612109390880442679325),(1162,1035930179346415677),(1163,1135002774078464046),(1164,11678236735),(1165,196819494158374),(1166,8633787858466026315806),(1167,8929278060856559296542),(1168,8634085096041432768608),(1169,1135011021960126620),(1170,66196252509633430609363084),(1171,16309330130),(1172,8486340030308973068315),(1173,119861331804371),(1174,3383659),(1175,4612203991215320531018),(1176,15503843470),(1177,15033876559),(1178,13893157039),(1179,14430101679),(1180,7933032288087505485960),(1181,1914089222441615402),(1182,13892771982),(1183,18740564079055466381180954),(1184,15034073270),(1185,247613398103517356855681761290),(1186,3689646076508854435850),(1187,7453326878972924764206),(1188,6899798441129872670736),(1189,3416435),(1190,91277847263391892178780174),(1191,1134993975368638494),(1192,100616455241779),(1193,100615380688935),(1194,13892903054),(1195,1666400589322010674),(1196,118211795869846),(1197,1053944579131490446),(1198,13651113095330943262802),(1199,113811198918798),(1200,113260301656094),(1201,3468267142023601340458),(1202,990912328639144095),(1203,1135036313882042570),(1204,103366642786331),(1205,1058466322848465038),(1206,129207314800782),(1207,4612109390881181024298),(1208,986391134678106271),(1209,129204025663563),(1210,15034073232),(1211,96218408665131),(1212,109413219557518),(1213,1058448728581857422),(1214,963881380461854798),(1215,1094498968963571890),(1216,842269349196808334),(1217,96218677321870),(1218,3416427),(1219,96218006151321),(1220,9298253517067185127626),(1221,11812593834),(1222,2312442308819152052944432278290450),(1223,32039412254177977467813903),(1224,1135020363647705166),(1225,1058466323049865370),(1226,1711436585058926652),(1227,113262180704314),(1228,972895730905194646),(1229,1013428127551529110),(1230,1058469622188753101),(1231,118211594215574),(1232,14430126247),(1233,1026942225639637192),(1234,118761685573782),(1235,1026944424662982860),(1236,118211594543254),(1237,1026944424931451080),(1238,113811735707807),(1239,109413152407694),(1240,119860593098847),(1241,1094477526070509718),(1242,1094477526070542490),(1243,3023163),(1244,963883579619401744),(1245,544757697290793403921059741836),(1246,118211594076303),(1247,12215107647),(1248,810742502202261534),(1249,13892698187),(1250,1094498968963555482),(1251,129207314800838),(1252,1058448728716075162),(1253,11812593815),(1254,13355924648406880313355),(1255,32342234076958386819817534),(1256,4612122917624525439038),(1257,556749474090266561228193417926154848944138),(1258,8634067138824709456076),(1259,1842040973782655010),(1260,1630371791766306890),(1261,1026944424662892697),(1262,856686849419560108616812060701),(1263,86441664356061815668711446),(1264,96767761850508),(1265,1040449725517127830),(1266,1711436585126142012),(1267,111838699131638170830815314),(1268,1139539913509396685),(1269,716156463458951310),(1270,8634067138824441004186),(1271,1094503917571096746),(1272,1013397337870123150),(1273,12214829152),(1274,309515236066230751995881824290),(1275,1099011914909311159),(1276,113812742463647),(1277,133604756594739),(1278,783705506509873198),(1279,28413114347620815381717014),(1280,27918057534),(1281,37782510954694209008042013),(1282,8080624277618901082254),(1283,8670987648019868508330),(1284,127558852821031),(1285,8670987648019868377263),(1286,4612208495364099768382),(1287,1855551773738893372),(1288,15772278989),(1290,12281339927),(1291,1499314),(1292,2028466291749552967052931537059858),(1293,37782953726098172484796450),(1294,28454928446),(1295,972895731106177177),(1296,3514711),(1297,1139536064882999453),(1298,12766097270135124099163),(1299,1711436585663029340),(1300,100067639132328),(1301,14497276114),(1302,8929206035155875651785),(1303,28723363871),(1304,1666456668710273139),(1305,76171292811814382176207058),(1306,896304296508899468),(1307,977399330801049802),(1308,118208238706833),(1309,87971601760401),(1310,932341891634348177),(1312,1139544311555875029),(1313,972895729294393494),(1314,3468267142023601274906),(1315,720660062750752908),(1316,1058471270986408136),(1317,1612413468148555846),(1318,104575551798932479471476767),(1319,8966176092744169758924),(1320,972895727750733974),(1321,133603213631647),(1322,1711436585595797564),(1323,972895730301067417),(1324,1139544311555596466),(1325,1040428282691272873),(1326,123709488275666),(1327,6937420966373282454330931436748870),(1328,130307833053387),(1329,87971601793169),(1330,97868213043246),(1331,1013410532143898778),(1332,7564079388915934544008),(1333,1630361895557636173),(1334,133605361385687),(1335,1040450275608510665),(1336,1711436585595920476),(1337,127008761258150),(1338,986391685037965469),(1339,138554908508349),(1340,73450951463264434129682638),(1341,127008090284182),(1342,1089973926376063130),(1343,1026938926769209543),(1344,8929282601297611768013),(1345,4612109390881181007904),(1346,4612208487667383910460),(1347,219906218287122),(1348,100617260621977),(1349,202317992132656),(1350,1711436584052269116),(1351,599233709292125307270466224332),(1352,37783248892017749541797922),(1353,940872212478515151579520663586),(1354,133603213631654),(1355,32040223775792190040850442),(1356,118761685852319),(1357,13651113095329265180691),(1358,15503646870),(1359,15503646879),(1360,103367400751573946060759059),(1361,8670987640872774353070),(1362,127008090284215),(1363,8929215044004330766538),(1364,1441220604195110944),(1365,76473487157030168680571050),(1366,4280162592940142247998),(1367,118211393175697),(1368,7969754636150751019153),(1369,8412701705241055789210),(1370,87971601760283),(1371,977399330800853170),(1372,282281160255261593010564563010),(1373,1914154643182379078),(1374,9003105606939157643476),(1375,16308986039),(1376,4206335085348504567842),(1377,129206509478086),(1378,13892149319),(1379,76171255918323485374070991),(1380,1044962122311327951),(1381,1058466323519676623),(1382,30226318708691662164000839),(1383,2150183031385254387290908018622474),(1384,118760611717268),(1385,8412701696994047139994),(1386,6937391252185562137352696987500616),(1387,127007486197961),(1388,9335115471769533120691),(1389,15975159617400802197542),(1390,13893181582),(1391,11142585555746422120462),(1392,113810125045910),(1394,13893156879),(1395,1026942225639629000),(1396,134706416238771),(1397,128452353312716612721983535),(1398,15975159617400802197518),(1399,1666430276136091730),(1400,1089990971020722319),(1401,134156727894067),(1402,977399330801049742),(1403,1094498968359354550),(1404,30225580735326678079913994),(1405,7896008188952144691261),(1406,445880554647339018),(1407,86871082917918),(1408,100617260753049),(1409,8523328098446211137672),(1410,1094503917571063974),(1411,1094503917638443174),(1412,87421443293329),(1413,7969898751338826875028),(1414,1139539913509019818),(1415,1139539913509036205),(1416,85771571437596),(1417,1013397337601654926),(1418,102264245854266),(1419,113260167438364),(1420,119860592648282),(1421,4206317070949995085858),(1422,1089990971020861590),(1423,1053962723422486682),(1424,100617260753046),(1425,1135040160829710414),(1426,1089999761073676394),(1427,927841585709375559),(1428,1035927977571737699),(1429,247615514129579598823826194466),(1430,13825671185),(1431,6494015110253986848910),(1432,1491007),(1433,13825605729),(1434,15369617552),(1435,1135028616763613340),(1436,1053929182612791326),(1437,96768768680081),(1438,202317388111919),(1439,30226576963105394891522082),(1440,3984978658963770294314),(1441,104576031423286146071388186),(1442,990912328639144093),(1443,13355929156955920621615),(1444,8043492053604476100638),(1445,1094503917571219657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0a0e3c68f0ee5 0x20520e5c6ff07be 0x170418442d985fe 0x153e116823c8a13) (w 0x1d2a2a8c0a10e79 0x6240fc468f8166 0xc5c1aa4189831a 0xa342ff48438566)) (q (w 0x49400481228bff 0x1b3c09d874091bb 0x12c3c248a5914a 0x19e61f586789427) (w 0x24aa44cc3b91131 0x11dc5264a3f879a 0x4ce2398132949b 0x2c82571c0971611))) (q (q (w 0x11d44ee4b098152 0xede23e83b693bb 0x226a32dc4750cb5 0x11ec550489b88ee) (w 0x11c62388a2e9543 0x1972517c15b15f9 0xab44c6465d924e 0x2b3e1558ace931b)) (q (w 0x682410c4751041 0xa3c44541a182ae 0x26f600489bc9117 0x18da2f6c4a90bd9) (w 0x129c50d463788e6 0x2a462548a909437 0x25ba541c28d1505 0x5544a2496f851a)))) (q (q (q (w 0x1ab625386ac95fb 0x96a4e9c47b13a5 0xa4c08e425b88fa 0xa4e14a889a823b) (w 0x273a14ac4730901 0x734289447388ea 0x162c2d2804e839b 0x169618888328903)) (q (w 0x105a44bc379112d 0x70c431489b883a 0x2c8624984bc939f 0x119a5a6c6690931) (w 0xb244084b4f8962 0x241214b518fa2 0x131c53984d496a7 0x2d5e267881096ab))) (q (q (w 0x48a5acc05b06ad 0x6bc2774b5b8132 0x2d7e2e6816e96bb 0x22a25b0c17f02a5) (w 0x18449e48a980ae 0x13bc197851496c7 0x2d9e267880e96cb 0x1f825b4c0a30475)) (q (w 0x13925b5c7df0a86 0x16c0394b6d85fe 0x2dbe050823e80e7 0x149a2a8c5510de1) (w 0x11644d34b7186f2 0x2dd62a1880a96e7 0x2de60b58b77900e 0x2dee37583670f9d))))) (q (q (q (q (w 0x5aa5bec3670fa1 0x8840b54b7f895a 0x2df65be86ec9703 0x127a5c1c1ad1315) (w 0x1844af4b858306 0x2e1e1c6853692bf 0x2e025c4c0d70831 0x2e2e133826504fe)) (q (w 0x8f25c6c05303f5 0x2e0450b4b8f830a 0x2e4e00882429723 0x3c0bc8b81047d) (w 0x2e5e41f860e972b 0x268a5ccc06103f5 0x268e1e883d505de 0x2d4a5cdc35d0c1d))) (q (q (w 0xb4c1a94b538016 0x2e7e05086f0973b 0x13ba5d0c94b0a51 0x2d7a5d1cb6503a6) (w 0x22243784b5f8b7e 0x106a5d2c919137e 0x60411e4ba785f2 0x226e1b8889a9753)) (q (w 0x8fc121817b1701 0x2eb63608a549757 0x1b1e20486c70ad1 0x20ec42c86470d5e) (w 0x2ec60548242975f 0x1d225d9c2c90e75 0x157a5dac74b0166 0x2ede2f68a1b07c2)))) (q (q (q (w 0x1abc41583410739 0x20e25dcc5430ace 0x445d54bbb814e 0xd325dec17b0996) (w 0x15aa5dfc83b0c4e 0x1c3a5e0c4f904f2 0x200c0b54bc38afe 0x2f1e3e4816a978b)) (q (w 0x1c82453c8a700b1 0x66c2f74bc98176 0xbfc3f145ef851a 0x3245e44bcb8f8a) (w 0x1e040cd87929793 0x2fc0648710979b 0x11d423b873a979f 0x2f4e3f9816a97a3))) (q (q (w 0x138a5eac7ff02d5 0x2b6c2be4bd785f2 0xcac4d1841695b7 0xc8c4a149a3871a) (w 0xbc4179881897b3 0xbce1468a1c85e3 0x2f6e164804b0699 0x7ac0f3802715f1)) (q (w 0x17ae14685ea97bb 0x2c325efc22514b1 0x80c1534b0d8356 0x2f8e5ca824297c3) (w 0x944129802b0345 0xcdc28a4be5851a 0x2f9e25585c6866f 0x147a5f4c04b0f89)))))) (q (q (q (q (q (w 0xa445d24beb8a0a 0x2fbe14b8ba497db 0x2d1a5f8c8a10f25 0x62c1084bf389f2) (w 0x14ea0c5c07500e2 0x74c03a4bf5844e 0x1d436e41d383b2 0x7e25fbc12b00ce)) (q (w 0x10439e417582ea 0x21641a4897c97f3 0x133c445828f007a 0x33c42c434985f2) (w 0xd243448b3c9117 0x13b43ee434989ba 0xbe424884f709b2 0x25f650886bc89b3))) (q (q (w 0x49a5fdcabf0f39 0x2b02031c09900c6 0x10b43064ac18a86 0x123c20e856c97fb) (w 0x180415382eb0256 0x17b22b6c3d70afa 0x15a42b3839b05d6 0x236a5ffc5f911de)) (q (w 0x261c4bec8c312fa 0x2ffc153812b1803 0x1ec42b6855b0dfe 0x1f7424887570fae) (w 0x2b02601c5610b02 0x166c427851f0a0a 0x133c2fd85fd106e 0x2b042cd8bea980b)))) (q (q (q (w 0x2fae2678869143a 0x3014153812b1802 0x1d5c3eb8c030dfe 0x30062b087dd0922) (w 0x300e0d68ba31315 0x301e2b0826f0f3a 0x30063ee84911802 0x1bfc3e080630e79)) (q (w 0xd8c3c3812b026a 0x15f430082a700c7 0x15fc3ea80cf1813 0x1262605cc010fc2) (w 0x182420f840706ee 0x1a0434187d30b8a 0x1f04276881b0622 0xd8c27b84d90386))) (q (q (w 0x191c28f836b06d2 0x1ec450e883b0b36 0x33c3ee84910fae 0x13663f0857f0faa) (w 0x1a0e28f8369139d 0x133c60084d91815 0x30145608bfe939f 0x2cf42bf87e10a0a)) (q (w 0x17f442c859b019e 0x1d5c3eb87b10bee 0x2c4a4e7c9cf0ede 0x2ffe4be809916a6) (w 0x1ec42b085810ada 0x1f522b6c7570fae 0x15b43f0857f090a 0x2fac5ff8580890b))))) (q (q (q (q (w 0x12143ab87d70ac2 0x273c15387870dfe 0x1b722b6c4910fba 0x4d409d873d15c6) (w 0x1f842bf87d517d7 0x273c15386ff0ada 0x273e04e82428adb 0x276a5ffc0d311b9)) (q (w 0x140d580b5065e 0x53404e824317c6 0x1e7438f87870dfe 0x158413782790b02) (w 0x12443ec856d09b2 0x90a26cc4cf0fba 0x217e04c856d90be 0x6ac5c8c6a71721))) (q (q (w 0x236a600c7d909de 0x1a1a602c8c3158e 0x2b045b08c050a36 0x1e1c3ee84910ac2) (w 0x20fc33484990a42 0x133c10482030ede 0x2b0626c87d70eae 0x302e1f183e50b21)) (q (w 0x213c2a2836b0b21 0x1f5446788371816 0x2b043f0857f019e 0x1ec441f86690932) (w 0x136626c87570fae 0x2b062a089f716d5 0xa3c5f68b610edd 0x136626c8c0b8f0e)))) (q (q (q (w 0x2e408488b90e79 0x14e410c82531173 0x2aa42b3812b0a82 0x1bfc5fd8c0d84de) (w 0x167c42c88ef0f0e 0x1a4c344868b0c02 0xd5a607c7e10a3e 0x1f024bcc05512f2)) (q (w 0x276c49583611212 0x1074191848f0c1a 0x15042a4856b0a6e 0x1ec4500868711de) (w 0x236a495c7d90fae 0x5445b0892b12f2 0xa7c3c386ff0b8e 0x7f410582090dba))) (q (q (w 0x133c3ab87d7181e 0x24ae2c087e109f2 0x138c3c3819b17f5 0x2cf41a48689125a) (w 0x1f7c248892b0ede 0x13643f084f90926 0xd540c88bd68693 0x211a4bcc05b03ee)) (q (w 0x1a0c1f1884f0742 0x1f5c3d880631812 0xdac46788370eae 0x18e50e859b099e) (w 0xf43c38b9306ad 0x1dbc0f381e902da 0x136c1b187c100c6 0x166c3ea84cf0a3e))))))) (q (q (q (q (q (q (w 0x15fc0678a1d0bbe 0x1f0226dc4d90692 0x1b7428d836312f2 0x7f4101820b0ede) (w 0x136450e867d09b6 0xd242bf87d5019e 0x1cf45ff871e8693 0x136e09581350272)) (q (w 0x1bfa5ebcabf0f0d 0x3641c74beb97d6 0x8dc11c4bfb84c6 0xe8c1d48bfb0ae2) (w 0x2fb43c389f7044e 0x1f7c1a4828d0f3a 0xd2624884d90926 0x1abc26cc51b0acd))) (q (q (w 0x10c4216860e97f7 0x1abc49689789813 0x15045794c118f82 0x304e04e86fe95e7) (w 0xd243ed87871072 0x6d40d78b64982b 0x1d5c3eb8c150b2a 0x19a43ee85610922)) (q (w 0x2eaa60bc349092a 0x1bfc2ca81b5013a 0x1d5c3ec87d70f0e 0xd2424a86690fb6) (w 0x10c45fe4c17982e 0x273e0c289ce8863 0x14842a74bfd8dfe 0xe842a18ab89833)))) (q (q (q (w 0x159c28f82ed0646 0x1ec455cc4f9132a 0x17e447783490fae 0x306e60b85fd0b36) (w 0x159c58dc5431635 0x1f5c60d84f90412 0x17e447783490eae 0x1afc28f4c1b982e)) (q (w 0x307624884f90d7f 0x3072472c18311c9 0x17f42cd8c1b053e 0x306e60b83490fb6) (w 0x1a242cf8c0d10b1 0x159c55c8b6b0d26 0xd2424887d70f62 0x1bfc27c826f0ac2))) (q (q (w 0x1dba349cc1b182e 0x131c45a816d0d62 0x17842cd851f099a 0x1e1c34986bb0d6e) (w 0x13e41a487db0922 0x6cc0fa4693982e 0x6043c341b396aa 0x7f4101876f0366)) (q (w 0xd243ed84910d26 0x6ce3ce8c1709ae 0x1334349c185098d 0x1adc2cd851f0d63) (w 0x12443c38ac10ace 0x6cc2b083490fb6 0x2ef255ccc1709f2 0x2ef60c08b5502be))))) (q (q (q (q (w 0x80c3b78c1b8f0e 0x1f6c24887d91572 0x20e255cc1b30692 0x1f5c58d4c1f9396) (w 0xe42610c3490eae 0x2d1429080fb0116 0x19a4461849701ae 0x1bfc2ca814d10be)) (q (w 0x1f5c2b2841d0f0e 0x13e42b085810eae 0x9e438f8c2110b2 0x9dc1a48c1704d2) (w 0x1afa0d9c1b31572 0x12440d986b70b36 0x305c27c83490fb6 0x6cc3448c1c8367))) (q (q (w 0x6ce1a48c170fb6 0x123a35fc17103cd 0xa7c0d94c17883a 0x63460f41b39572) (w 0x2ae645a818116aa 0x1f84445c57f1115 0xa9a610c1b3183b 0x1f5461085f717d6)) (q (w 0x30543b782030afe 0x1652611c1b30fc2 0x19a46118c2584d6 0xd243ab87d7092a) (w 0xb7c3e04c238f3a 0x79c0b684cb06c6 0x308c0cd857d0bc2 0x1e7460a876f0406)))) (q (q (q (w 0x33c1a487db0922 0x6cc3f0857f0faa 0xf8c2a2855e982b 0x1f7c35886838d06) (w 0xa9c1b58bd70f0e 0x30842fb86890d46 0x12443ab87d70f62 0x305426d83490fb6)) (q (w 0x6cc3f0857f0faa 0xd2460d87da8367 0x1dbc60a87d90922 0xa9a0d9c1b30406) (w 0x1ac610184db984a 0x626263818916a9 0x1dba60acb930995 0x1f643c3828f177a))) (q (q (w 0x1e741a487db0922 0x13820d9c1b3051a 0xbc2e8434992ee 0x94408c84bc92ef) (w 0x6440d985e91056 0x25f44b74bbd89de 0x2dac29c8b610432 0x1bfc242884f0a82)) (q (w 0x2ef42fb86a31552 0x1f6c26784ef0322 0x300c3ce8c071572 0x2dac2c244858ac2) (w 0x121427b8c0f0a3e 0x2ae43ed84cf180e 0x104c3e944858ac2 0x100c17c841d0b0b)))))) (q (q (q (q (q (w 0x25744ec8a7106e2 0x1a1c496869511de 0x1f7c5b586890d16 0x1f7427c892b0a3e) (w 0x133c0d98561090a 0x1f52201cab90fb6 0x1f842bf80cf00c6 0x18e55c87db0806)) (q (w 0x99406980d71185 0x24b442c84e10322 0x27644bb84e08807 0x18c3c3448589f2) (w 0x5b4609824280c7 0x13dc277819103ce 0x61460a468b8bb2 0x17f42cd8b3d0fb6))) (q (q (w 0xf45fb495d8ede 0x1f6c60a816d03d6 0x30345b54977967a 0x29c637f85610ace) (w 0x13bc5b281d912ed 0x4742cd81911746 0x216453886bb0d6e 0x1a2c2f485d90ac2)) (q (w 0x2a246024977854e 0x1f7c29488590432 0x25dc3ce8ac1157e 0x1a54345895d0dfe) (w 0x1a2e2b0876f0366 0x79c4be816d02a5 0x54e27781910ede 0x176c46488b904a9)))) (q (q (q (w 0x1e7408e857d02a6 0x1dbc2778c010322 0x147a08ec12b0ac2 0x47427b815393ca) (w 0x1a2435782a70dfe 0x1bfa08ec68b0bee 0x474137879d1802 0x34c0a188dc8bb7)) (q (w 0xe642698b3e8d17 0x30145068687155a 0x1f7c2ed84f70d16 0x1e7438f8ac1157e) (w 0x474137827904ee 0x6cc3ab87d70f62 0x158403185810ac2 0x2b7a08ec7dd0f0e))) (q (q (w 0x1f6c1b784c700ce 0xc7419f84cd09a6 0x187c153851f167a 0x1adc2e386010b36) (w 0x1d5c3eb85670d76 0x1c7a033c47f09f2 0x19c13482790806 0x13843ce81951582)) (q (w 0x24b442c89d917e6 0x13e42b081b30bb2 0x65627c89e480cf 0x2cf426686930fb5) (w 0x160403386890a3e 0x13e42b080630ede 0x25b2033c787023a 0x19c60e411d807a))))) (q (q (q (q (w 0xf8c20f8846867f 0x1ac4188860f0fa6 0x1f5c3d8879d0ca2 0x2e42201c76f0eae) (w 0x1bfc2018c010a16 0xda41b583630f82 0x1f5406787d917d6 0xcfc3c385f70afe)) (q (w 0x1f7403387e100c6 0x16342e586be8807 0x1afc1d0884e8bb7 0x17841f185cb108e) (w 0x9ac2be860f0b1a 0x187e153819b0d62 0xdc420082f90b09 0x211c29384df083a))) (q (q (w 0x156428b867d1296 0x1a0c50e8a010aba 0x187c3ce8bd70fbe 0x6cc3ab87d70f62) (w 0xda45f582a7019e 0x17dc2bf87d506d6 0x100c19f86a30d12 0x18c3b780670fc2)) (q (w 0x2dac14c852880c7 0x6cc24d81810fbe 0x27e44e388c280cf 0xcfe16083410f82) (w 0x26412981090e79 0x8f412186ff0432 0x1f6c19f839c8213 0x20ac0d9885900ce)))) (q (q (q (w 0x1dbc3ee888b0d2a 0xcfe06b871e80cf 0x19e03180670f0d 0x18c43e083610561) (w 0xe643e9838110da 0x15a4281841d07fe 0x1ec42fc88ef0ace 0x1cf21c0c3710fae)) (q (w 0x5b404c81eb021a 0x2aa411e823f0dfe 0x14a404382190702 0x6cc3ef8b6b0a4e) (w 0x9bc42c86950bb2 0xe6c2b4410d8fc2 0xd045488acd0abe 0x166c59e850305ca))) (q (q (w 0x17ec2fe88ef106e 0x1d5c3eb87b10bf2 0x4245544341899e 0xe7425e816d0682) (w 0x43424d87db099e 0x20ac2f481b304de 0x2e3a084c8590fc2 0x127c5b585290432)) (q (w 0x2a52086c1b30fbe 0x1f6c26784bd02da 0x4243ce810d0936 0x42634a882b0366) (w 0x43613c833f15f5 0x222c03181090f0d 0x912033c7dd00ce 0x2ff43c341098122)))))))) (q (q (q (q (q (q (q (w 0x19c26b849d067f 0x16c4ad406780c6 0xd8c3e083418302 0x2c21c0c36d0dba) (w 0xb8c52483b3013a 0x276c247841d1526 0x1f643eb87b11422 0xe6c42743b38eae)) (q (w 0xd845498a910bda 0x133c28f83b30f82 0x1e1c37f89cf0fb6 0x1a243ab87d70f62) (w 0x4ac13786af0d46 0x1f8403385f71552 0xecc5f587d48767 0x1f8403385f71552))) (q (q (w 0xcfc5eb849e8767 0x18c1d9833f8f3a 0xe6442343b38fba 0x15642ae860d155a) (w 0xdac13586830b8e 0x1ec45f582a706d2 0x17dc0d987570fae 0x141a1ffc6a30d12)) (q (w 0x2fac153840384d6 0x1f6c267851f06d2 0x1f5c1ff87df0936 0x1a242fb80630eae) (w 0x1f54067856100ce 0xcfc3ee83b30afe 0x230c5a0433f80c6 0x89c447810d0322)))) (q (q (q (w 0x9bc3ce82690366 0x1e7438f868b0f0e 0x147c0ca826f04f2 0x1a243f0858109f2) (w 0x135c25080670d5e 0x1dba086c33f00c6 0xdac3c3861f0702 0x1ec43ce8beb06d2)) (q (w 0x1a8c2fb87570fae 0x18c26b849d00ce 0x15fc3ea80cf067e 0x135c2508bd7021a) (w 0x492031c063067e 0x5bc25e406780ae 0x5b4463410d899e 0x6560c088c6824b))) (q (q (w 0x287446d85a51185 0x172c5b0810d10ca 0x1f5c0ca87db0b1a 0x8240fe81b30eae) (w 0x82c36e82030ede 0x1f020cac7dd00c6 0x12f4162816d147a 0xcfe26781b3073a)) (q (w 0x12f20cac1950f0d 0x6cc50e8865024a 0x1dbc10586dd03fa 0x49626780630406) (w 0x1dbc0fe8c1f0f0d 0xb2a1c0c0630406 0x2ee460842cb86c6 0x1f7c5b586870ace))))) (q (q (q (q (w 0x158427c826f1256 0x80c3b781fd0366 0x133c031820b0dba 0x185416543b3832a) (w 0xe7419f810d0b9e 0x33c3ea8a1d10ca 0x6cc1d987e10afe 0x1f6c10586dd03fa)) (q (w 0x18c101876f1572 0x1abc4968484821b 0x2b0414f84f90ace 0x6cc3ab87d70ac2) (w 0x6ce3ce82030412 0x1f842bf80cf0249 0x2ae43ed810d0366 0x65403182030ede))) (q (q (w 0x43641f859080c7 0x1272031c0630f0d 0x65426b80630702 0x49633e84e080c7) (w 0xa620cac06112b5 0x5fc0fc41b38302 0xb2a19fc0610597 0x2c4d942cb96a6)) (q (w 0x18e60580628703 0xbca1d9c0c50b05 0xe3a1ffc4f9024a 0x1b1a242c53f0752) (w 0x16822c2c8ef11fe 0x214c1db4591884a 0x17661888650876f 0x16341d9c0c10765)))) (q (q (q (w 0xa340cd89628bd3 0x17ee023858e8bf3 0x237c21180c90b09 0x178a30ac28d0192) (w 0xa3412a82510106 0x187e249852c8107 0x18c624d822314b1 0x1784146846d1141)) (q (w 0x28044c284e488db 0x8bc11e46838926 0x1a561018a828d27 0x17d2358c04b0525) (w 0x26458946b78bf6 0x1b1e14f86aa8d7f 0x1bfe39685430e5d 0x3462c585ab01a1))) (q (q (w 0xf222d5c06103f1 0x1623abc2a9055a 0xf40b681e303f2 0x2bb42be41e383fa) (w 0x143628684f08fb3 0x1f323edc2790e39 0x6b45c647e186c6 0x214e0d5850c9057)) (q (w 0x7da445c4231509 0x230e0d388b9841a 0x1cd246fc3630fa1 0xa3c37a492b9426) (w 0x258e025811492bb 0x25de107817303f1 0x10224bec203105d 0x1ae21dec647077a)))))) (q (q (q (q (q (w 0x9d42ca49e5863e 0x20ec1de82149427 0x80436a43bd908e 0x13a45304a3d854e) (w 0x1dce14787729493 0x71e1dc828f038d 0x296637684230dbd 0x183a530cb490e99)) (q (w 0x1eea219c433085e 0x29c615687b308e6 0x17aa1dec0c90779 0x2fc38e4a858432) (w 0x5ec2a74a898f86 0x16740f082929583 0x9bc41d8a83148a 0x129c2af4adf8192))) (q (q (w 0x22b40f54aed8956 0x2cfe061894295f7 0x280447f831d0815 0xe7c0894b418842) (w 0x2dae01a80709693 0x27402a81851605 0xd407e4b03802e 0x2e3e4eb8c08971b)) (q (w 0x3e25c8c0c90f01 0xa1c5c64bb9806e 0x2e3604480ac850f 0xa16044828501f5) (w 0x302204ac5a90129 0x172c0b845a986be 0xa4456f45cb81d6 0x4e409d86cc95bf)))) (q (q (q (w 0x102c19e8408977b 0x130616484c0867b 0x25c08fc051023d 0x9fc13d89c097af) (w 0x2fde27c87cc97d7 0x1c7238fc3df0e3d 0x4e43594bfd8272 0x1d643d988629803)) (q (w 0xf403a48638fca 0x32c066858e980b 0x302e1ba8942980f 0x303606383050819) (w 0x303e3cd88a10f99 0x30463d682930e99 0x304e3cd804b0e6d 0x1bf260dc1350de1))) (q (q (w 0x1f9c0b54c1d86c6 0x1b96372816a9843 0x153a611cbf70fa1 0x2fdc2b5454f8d26) (w 0xdb452c4c278fa2 0x30a61b187ca94b3 0x26ca615c3a107f1 0x267c1214c2d8012)) (q (w 0x30be1d7865c933f 0x1fba608cc110fdd 0xfea618c7ad0192 0x213c3944c338572) (w 0x66c40a46ff8dfe 0x4c1214c358f5a 0x2b060b08ac0986f 0xf4a61cc4af0989))))) (q (q (q (q (w 0xdac6154c3b85b6 0x211c43486a306d2 0x23a615c4cf10b2 0x2dbc1e880b10756) (w 0x13e45924c3d8142 0x277c3378720964b 0x5ec0c684c6987f 0x3106393816a831b)) (q (w 0x28ea0e9c1d30a21 0x29c09345118146 0xe344de4a3b80a2 0x7660ec83369887) (w 0x94a19bc15517cd 0xa3412a4253851a 0x966146825884ab 0x2282128c28d04a1))) (q (q (w 0x11ac2c848a1851a 0x2f9e23b8c0c8b23 0x17425edc47917b5 0x56c58d45d182ae) (w 0x19ae146866a9637 0x234a5f8c28d17e1 0xa3452248d388fa 0x1ace14686b2948b)) (q (w 0xeda5dfc475177d 0x2bb41fc43b788fa 0x1856235861487f3 0x2d0a606c49b0a6d) (w 0x12ac58d4b4388ea 0x11ae235888a9637 0xcf2445c29711a5 0xae44f6433d88ea)))) (q (q (q (w 0x11d658f8391074e 0x234e05380d91639 0x1d1a4f6c0a70ad9 0x2d4c4984b1d9766) (w 0x311605f872e9767 0xf1c09982c90fd1 0x312659686ca988f 0x2d923abc7570f61)) (q (w 0x1a3442741d783ae 0x6045aa468d8d56 0x1e741ef87a09897 0x2a1e0008a868f3b) (w 0x183a626c5430e1d 0xd9c3744c4f8a92 0x314e249881498a3 0xe344ce89a71455))) (q (q (w 0x6f62f681bc98ab 0x9cc62bc0bb04a5 0x316e2f088a098b3 0x2302537ca6f057d) (w 0x1b0c3a44c5d87ae 0x317e05f8b428d87 0x79a630c1a702d5 0x34c5ad41e78406)) (q (w 0x15e02b89ea98c7 0x27ae16788d1057d 0x154604882150aa1 0xd5417c88670c6d) (w 0x4e409a87108c6f 0x319609a873a90cf 0x1d1a633c451082d 0x1fc2c14c69826a))))))) (q (q (q (q (q (q (w 0xdac1cb8b9698d7 0x2fc2c888471682 0x20ec32384251802 0x31742044b97851a) (w 0x24441d8647108e 0x56c2964c5d842a 0xde430f4c6d82b2 0x31be5b08bec8c3f)) (q (w 0x22820cfc19f04a9 0x6dc2f14c718096 0x31d609d86ca98e7 0x118263bc49316d9) (w 0x4d43a24c798d36 0x302e1be8c0a98f7 0x1856464826f0c29 0x14422bdc57b127d))) (q (q (w 0x31f6067893f8292 0x49a44cc89900c5 0x37c0708c7f8286 0x11ec3ee4c81819e) (w 0x13e433b47dd8e92 0x11f43e1467797e6 0x2c4a5e8cbd10e7e 0x15ec37e82190d42)) (q (w 0x1c743cd826d026e 0x33c03184790416 0x35463e89b90146 0x2d4c09444798172) (w 0x11e605184790d43 0x28c23c80d90d41 0x17c4aa824288f3 0x95223cc0a308f2)))) (q (q (q (w 0x13e413786ab136e 0x33c101857f11b2 0x271429746a18336 0x1f7424e86a10172) (w 0x1cdc483874712da 0x2414031847b11b6 0x19dc46c452f88f2 0x124426687dd0afe)) (q (w 0xb7c26584c90166 0x33c101852f030a 0x11ec39b890511b6 0x127a297c47900c6) (w 0xc444b5865105be 0x241e2bf874c8d43 0x124c10184cf0cee 0x11ec3a580cf0e8e))) (q (q (w 0x128443984790fba 0x11ec39b852f0d42 0x11e448288db00c6 0x19de13789068a5f) (w 0x1f740cd80cf0be6 0x80c23d8737138e 0x34122821900c6 0x14bc01e800b0012)) (q (w 0x14be23c88db120a 0x1844ad8b9312d5 0x11e446d852f02fe 0xeec1df86968a5f) (w 0x247c4a783bb8d1a 0x13e42678abf0e96 0x236423d87470406 0x1f74067857f00c6))))) (q (q (q (q (w 0xefe23c89050a5e 0x253c27c84cf0775 0x11ec3a587470926 0x18c0fe88d9157e) (w 0xefc0bf81f90afe 0x14bc3ee80cf1262 0x1ad45a9847911b6 0x15521ddc47911b6)) (q (w 0x8cc5c383e70afe 0x8ce1dd80cf14da 0x124c27c8aeb0d51 0x202c5bb84cf109e) (w 0xdfc3ff8803100e 0xdfe1eb80cf134e 0x1f220cac17f0329 0x29fa1dfc74508fa))) (q (q (w 0x269c51583d3070e 0x80c3464479819e 0x1f3459187d109f2 0x1f2a297c6f108fa) (w 0x14ba2aac74708fa 0x4c44e83d307ae 0x2a4067890b0486 0xd4a297c8870aaa)) (q (w 0x8cc1bf830b16a6 0x33c4cd85c9093a 0xeec05482dd07a6 0xd4e1dd82dd126a) (w 0x14ba1bfc12b091d 0xeec05485c906a6 0x22aa119c49d0466 0xb744d4805f140a)))) (q (q (q (w 0x221a1a9c3bb0152 0x11bc2cb452f8152 0x26941dd80a9019e 0xeec05482330486) (w 0xe3425084ca8467 0x8cc0c2866505c2 0x249c23c42338776 0x1556067838d133a)) (q (w 0xefc0d7831109e5 0x2a8a0d7c1670962 0x6bc23c84f3861e 0x2a41198555093e) (w 0x15fc35e41af8776 0xefe0678479077e 0x8fc5ca825f0a19 0x2d92286c2bb0152))) (q (q (w 0x1434429824504be 0xefc2ee830f0afe 0x155424f80cf035e 0x221c1dd80a90466) (w 0x2cd20d7c3bb0152 0xd4e0d78c7d06a6 0xefe37c89110af5 0x4ac1df8219047d)) (q (w 0x30dc237889d024e 0x15fc05c80d901aa 0x20741a984790bba 0x33c0d78c7d0a5e) (w 0x6be1dd80a90466 0x57c1208bab0459 0xfac25784d502c2 0x61455282e10992)))))) (q (q (q (q (q (w 0x2a41198555035e 0x22640d7c0cf0776 0x2bd21a9cbb10467 0xf4c4d483530016) (w 0x2f4411980a905ba 0x2afc6404353835e 0x6bc02f83bb9156 0x26c21dfc2330152)) (q (w 0xeec067800d113a 0x6bc1a982330152 0x26a21ddc353077e 0x26c21dfc9590726) (w 0x2a41df80cf1626 0x2bc41a981af0466 0x8cc05481af0776 0x8ce29a8240835f))) (q (q (w 0x124c4978ac510b9 0xd4e403880316ee 0x21ba1ddcc390da5 0x147a237c3cb0942) (w 0x11f43c244798406 0x29ca23ec1af0e6a 0x155616a850d8c3a 0x202a2bdc30b134d)) (q (w 0xf5c2bd87ff06a6 0xd4e2508663019e 0x11f41a98a370825 0x21b21a9c0cf0afe) (w 0x11f41a989c70796 0x1e1a1a9c47d107a 0x11ee0d7873508f6 0x11dc3c4435386a6)))) (q (q (q (w 0xd4c23bc1af0e6a 0x11f42bd8a6c86a7 0xe342098927019e 0xd4e23b847b06a6) (w 0x11f406784891079 0x1b2a067c47b06a6 0x6bc0184353826e 0x35446e40cf819e)) (q (w 0xd4e1a986ee835f 0x5a40b181671451 0x1ea45e087ac88ef 0x294528447b8e32) (w 0x1f445a187ee88fb 0x31143f7457b902a 0x17264ca87ea8b2f 0x21122f9c3670d95))) (q (q (w 0x4b4366468d801a 0x11cc3a446978262 0x1022350c73f0e76 0x22aa354c0cf0192) (w 0x32462e46bd8d1a 0x1e1e63287c48da7 0x1b7a3eec1350fed 0x4ec37448458276)) (q (w 0x21be09a873e90bb 0x1e1a3eec7dd0e91 0x237c3fd489986c6 0x1cfc096872091b3) (w 0x2d0c126899491b7 0x19f432386af09c6 0xa34179883b10b2 0x172246fc0cf09f2))))) (q (q (q (q (w 0x2b8c36b490584de 0x242e1b187a0920f 0x33c1468a85175d 0xccc34d8468925f) (w 0x2d3a4acca790936 0x33c541496b895a 0xacc15a84609337 0x217642e87f6934b)) (q (w 0x1c0a4d8c37108e5 0x4ac46e49b798ea 0x211c4778a8c91bb 0x26324dcc0cf1402) (w 0x1f8a27fc35f09fe 0xccc63c4a0590de 0x24ba514ca790936 0x13fc2b54a378192))) (q (q (w 0x11ac47780cb0a92 0x148450086a1125e 0x33c3a48743051a 0x1aa42f8825489ff) (w 0xd7c44645f18192 0x11ac4e880cb0a92 0x1d0c398873b125e 0xa3413785f10e82)) (q (w 0x2746424857a8be3 0x24ba53fc26f184d 0xbfc46f4a8584de 0x20745dd890291bf) (w 0x29ea541c0cf1506 0x52451d86f70136 0x237c3954a7b9506 0x2e446e8a7a9507)))) (q (q (q (w 0x1d2253dc41d150a 0x23bc53f8a7b11be 0x33c146841d1402 0x29be4938a6e91bf) (w 0x2a1225fc0cf097d 0x107446f8a7b8192 0x16d41718a9291bf 0x1d84400826f151b)) (q (w 0x2a0c15582ff1006 0x23bc05f840714fe 0x10745008a8511fe 0x15a2541c0cf051a) (w 0x2a0a552c25315e6 0x127434d865d06e2 0x1b0448248df91be 0x33c146841d11be))) (q (q (w 0x1d841af8a9291bf 0x13e42b584a90fee 0x29fc538826f0ad6 0x33c1468a0111de) (w 0x3b60768a50920b 0x1f8a482c41d1209 0x237c4824a519632 0x9cc05f892e91bf)) (q (w 0x29c635486a0920b 0x1f8a53fc3630fed 0x2a3438e4a8386c6 0x1074500890511de) (w 0x1d543d787c7051a 0x2a36067826f0f92 0x14141628a2f0975 0x2a4c26780cd0196))))))))) (q (q (q (q (q (q (q (q (w 0x9bc394892f0ad6 0x256439287130e36 0x107448288df151a 0x233c2cc8a0111de) (w 0x17b2562c0cf051a 0x1ee43af85b505c6 0x12641ce4aeb8ffe 0x2a4c2ca82c50cd2)) (q (w 0x2bac2678823103e 0x29e428284a9083a 0x15ac2b484f70a92 0x23bc26b8521083a) (w 0xa3446785991402 0x28944c4481f819e 0x207a512c0cf1466 0x2b1446f8a8d04de))) (q (q (w 0xb04248839c903f 0x14263aa8508951b 0x1fd43af835f1521 0x208c60385c6958b) (w 0xaac2848ac5099e 0x3345158371080e 0x33c28185050952 0x23fc497856b0ad2)) (q (w 0x233c2cc8a0111de 0x28a413780cf051a 0x237c26b841d103e 0x5a42568238819b) (w 0x23bc1b08a928473 0x1ecc146841d1402 0x9bc3e187590fca 0x1cea066c0cd019e)))) (q (q (q (w 0x3b435e450994f6 0x165c4e840ed814e 0x334146841d12b2 0x289440a4597819e) (w 0x202c500847311fe 0x29bc1b886bd819e 0x10742cb845508b2 0x3343f787d1051a)) (q (w 0x207e1b187fa8b2f 0x165e06687d10b2e 0xdc4424c8490b41 0xa3420e872f1456) (w 0x237e06780cd0fde 0xbe44b38a8d079d 0x1aa4526857b06e2 0x166454c874d0192))) (q (q (w 0x107450088cf11fe 0x33c40887ef051a 0x165c40588df0b6a 0x3343e8881f019a) (w 0x15ee09686ee819b 0x13fa2cbc4890199 0x2a1227fc74104de 0x4fc04d81230172)) (q (w 0x207c3c389b8903f 0x237e13787c5051a 0x26f444f800b0465 0x2a1406484fe8467) (w 0x237c1dc881f09ff 0xfec5148465083a 0x3342cb89a5075a 0x49c1198788903f))))) (q (q (q (q (w 0x26e2119c13f0136 0x1f8c137823310de 0xa3420e83fb103e 0x3341d689a508ca) (w 0x4fc55a42338b2e 0x1f0c284881f950a 0x13fe40f84fe8a13 0x211455280b9023d)) (q (w 0x2324477812b10de 0x1f8c1378a01108e 0x197451f850909fe 0xf5c14683b9093a) (w 0x24ba08fc0cf07f6 0x26c137841d156a 0x185432c44ff827e 0x1f1427f873b0f0e))) (q (q (w 0x2b2284c0cf083a 0x48c09380f30006 0xfea079c09b027e 0x1d0227fc3ad09fe) (w 0x26342f84615946e 0x32c255854906be 0x148430a892f08d6 0x6441dc826f051a)) (q (w 0x107428484ff09e2 0xcb4199831b07ae 0x211a065c3ad07f6 0x32c3f180f310de) (w 0xa3420e83fb023e 0x11844d2846507ae 0x8cc2cb80cd075a 0xbfc4ec40cb819e)))) (q (q (q (w 0x1f8c3588740819b 0x32c2cb88d881e7 0x11cc2d0872a8197 0x2bda08fc0cf051a) (w 0x47a119c3d1014e 0x33c1468a0111fe 0xf440488c3e823f 0x47c5a183710e92)) (q (w 0x167450088ff179e 0x11ae067828d1076 0x13fe39d81310db5 0x32a284c2d71049) (w 0x11cc38545978afe 0x288a2f8c701083a 0x1074239880305ae 0x1c7409c8b968c2b))) (q (q (w 0x1f1c3d787550f86 0x1c8a32cc0cf0f8a 0x30743fb86b198be 0x33c1468a0111fe) (w 0x287c1b8811e903f 0x19645418659103e 0x1f0c2c8871c823f 0x107408f45918f8a)) (q (w 0x10d437e411f8b2e 0x117c3e48a2305aa 0x10742398a7e8cb3 0x117c22e8a6f06e2) (w 0x1c0232cc28d0cb2 0x1f9c51182d5086a 0x47c22f85970cb2 0xb5c21a46598196)))))) (q (q (q (q (q (w 0x117c3e48a230dfa 0x26c30a83d2886b 0x32c14684350be2 0x12741198371023e) (w 0x165c52882470cb2 0x1c8c4ee8740823f 0x280443388ff0fee 0x8ce067828d08d6)) (q (w 0x1d5438e8787172d 0x33c3e287c70f5e 0x1c8c0968740886b 0x8cc21a446b90ce) (w 0x47c2cb841d14a2 0x2f2c52687408467 0xa3453844358fee 0x28424e8af68be3))) (q (q (w 0x17c41b883d114de 0x280447f8435183a 0x10740678247051a 0x165c065845d08be) (w 0x165c5288233023e 0x8ce2b98a78823f 0x33c544886b0df9 0x168403d85e2886b)) (q (w 0x16c447f81b701d2 0x28042f58a45105e 0x1fc439180bf04da 0xa34290841d0b2e) (w 0x154439a407b819e 0xdc41e8809113fe 0xee450088ff0812 0x3a60678bcf051a)))) (q (q (q (w 0x29c381813f0ad9 0x1176065845b0f16 0x23fc04888c10d51 0x1d040648a01042a) (w 0x107403d845b08ba 0x1ee06780cb051a 0x126c1998a4108c5 0x15fc3f1445d94f2)) (q (w 0x1ee065807b08c7 0x280447f83630869 0x10d6067828d083a 0x2c622a8c2b30b85) (w 0x2c6221ac07b086a 0x1ec20e843501d2 0x12cc114853881d3 0x3b45118169095a))) (q (q (w 0x8a601180b481db 0x3074599813f0136 0x3a403d824701da 0xa3436940e98196) (w 0x107458c8961019e 0x154a03dc07b01d2 0x212439140e98152 0x15fc21ac0cf051a)) (q (w 0x32c20e8a2b06e2 0x8ce11980ca8aa7 0x2bda2b6ca3b0f15 0xf3c05082c11496) (w 0x1aa41b8870307a2 0xd9c370856d0e82 0x233c3238599105a 0x1f1411987f51076))))) (q (q (q (q (w 0xa3420e855308b6 0x4ac08f80cb048e 0x1b7a08fc0cf00f6 0x47c2314233826e) (w 0xd8c2c8411f8196 0x11fc146883b0c8e 0x47c5158371019e 0x288c0768c7a88c7)) (q (w 0x47c23182471532 0x11fc44c80cb00f6 0x5203dc07b023e 0xe743a340ed82da) (w 0x118e1f58456823f 0x1f2449389b11005 0x1fdc35887c48aa7 0x154c500846311fe))) (q (q (w 0x1ec067828d083a 0xd8c5fe44638196 0x118c2a9c0cf108e 0x1ec1eb828d083a) (w 0x21a44fd85ea88c7 0x1fd405f826d06e2 0x33c1468723086a 0x1074231845d0aa6)) (q (w 0x32c24483d7051a 0x284443443580f6 0x17fc10188a70f12 0xfec21a87e30e42) (w 0x91c20e84890aa2 0x33c03d83ad07ae 0x1fcc4258702875b 0xeb422f845b00f6)))) (q (q (q (w 0x235c42543fb8196 0x117c03d83fb183a 0x33203dc0cb075a 0x32e496865d0922) (w 0x11ec25f86af06e2 0x1ea43d6871904f2 0x15ec37843ad8f36 0x1c74239872a87f7)) (q (w 0x280447f8409017a 0x10d606789bf0d42 0x1bda22ec7db0fa1 0x107403d83ad157e) (w 0xfb4346863c875b 0x118e245846488bf 0x11ee06786c1184d 0x28ac1b88c3d0869))) (q (q (w 0xeb422f83ed08c6 0x290a1d6c41d08ca 0xe9c52e44358142 0xeb623283ad08bf) (w 0x154605380df0245 0x7f436b8c050225 0x15f441783b70b76 0x154439b8bed017a)) (q (w 0x1c6413c879b0f02 0x241c39b4551819e 0x154437c812d026e 0x1c643d68469066a) (w 0x119422f846300f6 0x29c1c081268aa3 0x119423e83ed0dee 0x11410187d88703))))))) (q (q (q (q (q (q (w 0x214c0c8868d0316 0x118c07f833509e2 0xcb42a888fb1232 0x119422f84690666) (w 0x122406783ad166e 0x118c23285510702 0xe06096872e866b 0x48a1d6c28f17c1)) (q (w 0x1c0431e809b1292 0x26e09681370e7e 0x280423ecc6f1661 0x118c04d83ad01fe) (w 0x172435d88ef0c02 0x1e7c2328b37083a 0x1fbc390827900f6 0x25f2231c0cf066a))) (q (q (w 0x1546067828f0256 0xa3c2a8809b12f9 0xccc19688fb01fe 0x9e4231845f08d2) (w 0xcd43f7879f0e42 0x33c2328b3700f6 0x98c1128c608137 0x89c58440ff84ca)) (q (w 0x117e0c188c6866b 0x118e0c280a91365 0x1abc0668b1b0ac9 0x9dc32288c50cfa) (w 0x13e417f84bf080e 0x2dcc5374465819e 0x242c234c45508b2 0x1ea43d6846506e2)))) (q (q (q (w 0x12d420e87a50f36 0x98c47f84488aa3 0x33c23d82691402 0x102441a8a928893) (w 0x200450088ff11de 0x1af423987bb0ec2 0x14d42da82e30892 0x116422a841d095a)) (q (w 0x16d2224c0cf06e2 0x200a23dc4890aaa 0x1e1435e847b08ca 0x29bc1b8844908cb) (w 0x107419a84891662 0xcd622c8455096a 0x11a4231884d0891 0x1192224c335095a))) (q (q (w 0x116425a841d109a 0x112432e8371066a 0x15442c0846308aa 0x1e6a19ac07b0136) (w 0x2fdc27044499216 0x1e22231c7d10f9a 0x1f9c5b985b501d2 0x26c19a87c31506)) (q (w 0x166c14d86aa866b 0x12fc23984070c8a 0x1eb43d382ff09f2 0x33c20e879b0f52) (w 0x26fc23987928537 0x107455f87850d16 0x1a6c32e83710536 0x1ec04d8335093a))))) (q (q (q (q (w 0x2afc3c4429b8b02 0xa6e03d829b0f3e 0x2dcc2da80e90f01 0x242c03d87a50136) (w 0x14c219ac07b0f36 0x14d450543a7874e 0x11960d682611456 0xd2c13385351455)) (q (w 0x25ac4d3846501ea 0xa6c0d6809b08b2 0xccc19688fa81eb 0xccc1d384608667) (w 0x3d619a829b01ea 0x12c1508b490b8d 0x1e3439a8a9304ee 0x1e143cb87830ea2))) (q (q (w 0x1642da82e3083a 0x20ec2ce8a0111de 0x2ffc067809b01ea 0x213404d83350916) (w 0x116414d896b01ea 0x3a42da40f58136 0x89c11c80e996e6 0x160419a809b01ea)) (q (w 0x1ee03d844881eb 0x3a211cc0f50f11 0x8e404d8a510fce 0x1ec04dc57f01ea) (w 0x26e04d894080f7 0x3a638881370d9d 0x3d63c581350e69 0x1ea11cc0cf0c71)))) (q (q (q (w 0x3a203dc09b157e 0x2dcc352409b8d2e 0x33c08a40e98b6a 0xa6e06783c2822b) (w 0x44a199c0cf090d 0x33c08b4113819e 0xcd6067840a822f 0x101a1a5c0cf0811)) (q (w 0x33c1e343a7819e 0xf1e06783c88787 0x10321e2c0cf0789 0x33c1a643c9819e) (w 0x101e0678854869b 0x211a204c0cf1225 0x33c4ef440b819e 0x11860678858881b))) (q (q (w 0x15f2232c0cf0d0d 0x33c4674469819e 0x121e0678a0088f7 0x2872245c0cf1075) (w 0x33c3354531819e 0x154e0678a5e8aa3 0x215a10ac0cf0429 0x33c02c4555819e)) (q (w 0x15960678ad480b3 0x2ab22b6c0cf12dd 0x33c3594573819e 0x15f606788688af7) (w 0x229a2c8c0cf1419 0x33c5d64597819e 0x16c606785ea8b43 0xbca2e1c0cf175d)))))) (q (q (q (q (q (w 0x33c1ff42f3819e 0x172606785f887ff 0x20ba2f5c0cf0d29 0x33c2c245f1819e) (w 0x17e606786828b0b 0xef22ffc0cf15b5 0x33c0f143bd819e 0x18560678b4083c7)) (q (w 0x300231cc0cf1489 0x33c56f463d819e 0x19ae067897c8cb3 0x311a341c0cf1855) (w 0x33c5014687819e 0x1a5e06787568d2b 0x258a34dc0cf13fd 0x2e41e440cf819e))) (q (q (w 0x1a96323848a8d43 0xf0a354c1f700b1 0x4c5c946b19442 0x2d4c35dc3570d67) (w 0x7e60fc80588d7b 0x1b72360c2f9074d 0x2457846d397f2 0x3a622380e88eaf)) (q (w 0xeb40fe8c1f00b1 0x80c3be47d9854e 0x1cce05487328fb7 0x44a40fca230201) (w 0x35c5c5482d8176 0xe640428942905f 0x1f40158af8906b 0x178408a811303d2)))) (q (q (q (w 0x2aa440d483b8b76 0x20ec15348458336 0x178457d483b8c02 0x4ec57186ea908f) (w 0x4ee09a874b0e1a 0x171a424c59d0915 0x15fc3fc45bd8b7a 0x118424148538276)) (q (w 0x2dea241c28d04de 0x1bac098874b0d22 0x215e571812b10ab 0x118435782a11525) (w 0x4b439685b505c6 0x201c42b874b17da 0x1fe43b187bd100a 0x214c40b841d0276))) (q (q (w 0x215e4e7879490a7 0x2a4418683610f9d 0x1184344851f164a 0x205c3b187bd0afa) (w 0x15fc40389db07ae 0x2b8c5f64859899e 0x216442b880e90cf 0x123c4ed833910ce)) (q (w 0x1fe440388530256 0xc9c3a5480f8276 0xdc035872d025a 0x214c24789db101e) (w 0x4ec3fc88070256 0x4b4571874a80d7 0x201c4ed80370e5a 0x1ac4f0813b0ff2))))) (q (q (q (q (w 0x1fe4429812b091e 0x2d9c28f406b8276 0x110c23084c90d12 0x5c005800d00f2) (w 0x2fb452381d909ee 0x123c035857f03b2 0x4ec3fc812b10a6 0x4ee477848680d7)) (q (w 0x1ae1528ae300d5 0xdc07c80ab00f1 0x4ac035885481f3 0xa3c335406b8e1a) (w 0xc9e0cd855083b3 0x271a335c2790759 0x814414480f85de 0x23e2102c10317de))) (q (q (w 0x23fc1e448298286 0x132e0c084ca90a7 0x90a42ac9551365 0x215e0528abf11a6) (w 0x8e242cc9ed1661 0x288414a486786f2 0x21ae1bc83c890d3 0xc4a2d7c5af0791)) (q (w 0x43c1e34313865a 0x10e64c2843890df 0x16be06485af0525 0x1e02453c0410225) (w 0xde41a548c197e2 0x233e1bc83c6918f 0x11ea426c84d00b1 0x10ac48248d38d32)))) (q (q (q (w 0x6a60d488b891af 0xd3245cca21078d 0x237e31381170782 0xde4295c52b090d) (w 0xf245f38b3e91f3 0xb0c47f8429084e 0xbfc12d848708e6 0x12ac25285728587)) (q (w 0x55c0ad84e491f7 0x23ec15482c2920b 0x2614482837904b6 0x45a12dc2ff090e) (w 0xd1c1e342c38096 0x2e121a3c3c9022e 0x1da47dc82b044a 0x244e0298907802e))) (q (q (w 0x2ee248cc93b0a61 0x274056445988b2 0x108c199401d803a 0x5840b28210924f) (w 0x24be33e8530925b 0x24ee27c8461141d 0xd541ab830b03a9 0x246617f891883ab)) (q (w 0xf224a1c1b104c1 0x4ec2b5494985fe 0xc7618e830692b3 0x95401381971289) (w 0x2324245859d0226 0x183a4a2c28d090e 0x2e6a1ecc3d907ba 0x1ac4245496386c2)))))))) (q (q (q (q (q (q (q (w 0x207a4b3c2c90d63 0x2562036c02300da 0x150c2c8481f84de 0xa9c103858c8b23) (w 0xd5c1778ae6840f 0x2fb424342ef86aa 0x25ae096840892b3 0xa6c4b7ca210915)) (q (w 0x139649784e492fb 0x1e224c6c9db091d 0x28d41ab49a5852a 0x26c64ed833100aa) (w 0xb4c0e885b50075 0x15400b835700e2 0x21e44d8848f065a 0x26c60c8856c865b))) (q (q (w 0xf0c1e383970709 0x27762288b8893a3 0x6b40fb81871101 0x7de025834c830f) (w 0x7e60fe820303f1 0x1f343e5861f0f81 0x1c0a4efc7c30f9e 0x24843fa49fb9836)) (q (w 0x102c44d83c49243 0x147a44dc47b11c6 0x233a4ffc74d1672 0xa3c24548cf8592) (w 0x280e53087409403 0x2652506cc7b0fe5 0xb6c0314a0f8276 0x247c5d08958943b)))) (q (q (q (w 0x13ba48fc74b0e8e 0xeac1c84a1f835a 0xa4e4248292944b 0x1c52514c2f913b1) (w 0x1da405c80d3112e 0x215c3b781c7051a 0x34c3b887150272 0x11fc146876901b2)) (q (w 0x1b143b6877d0b5a 0x71e146876914a6 0x13bc27b89170ad5 0x97c29684930ef6) (w 0x1a643578a650432 0xde41a58643118a 0x1dfc21583bf0ede 0x215424f87790efa))) (q (q (w 0x28c02f80d30e2a 0x1d9c05c80d90ee2 0x19fc5d2828d0ed2 0x28c3b3434b974a) (w 0x1db40e3834b15c2 0x71e1478ba50ece 0x2e945b080311749 0x40c5f641c7838e)) (q (w 0x28542d841c7838e 0xdc414d434b842a 0x4c00889b28c87 0x1da60058c2c8d8b) (w 0x2aaa12ec25d1315 0x7360e6851302ca 0x23aa289c3df0665 0x190a1c3c2b5070e))))) (q (q (q (q (w 0x319c235476d8592 0x1dc61418a748edf 0x1162067c297019d 0xa344164297829e) (w 0x1426159850888b3 0x79a196c1510659 0xaf41c341e7851e 0x18f6146863c870f)) (q (w 0x1a6a3bcc1c7181d 0x55c54b469b851a 0x1dfe148896a8ef7 0x143a40fc28d103d) (w 0xa341de41cd839a 0x143e1568834877b 0x28f207cc14b01f1 0xab4605482d851e))) (q (q (w 0x21160dd8844906b 0x211a41dc2911075 0xadc2844847851e 0xa4614889b88a13) (w 0xa06140827d16fd 0x1e2a42ac2df1269 0x15fc3f948978afe 0x245e01e8876918b)) (q (w 0x140249ac03d1201 0xde44ab427184e2 0x84e03882128a03 0x1cec3e180c90f35) (w 0x2526064894892d7 0x1fba4dcc36312d5 0x82c36742d985b2 0x28ee0b98a94946f)))) (q (q (q (w 0x1eb251ecbe90e81 0x2446488871904f2 0xa6a51fc0e101f5 0x5042884a438592) (w 0x106408d841a948b 0x123c18984ec8237 0x14b410c88e88627 0x106e2908491093e)) (q (w 0x2ef439181370dc1 0x292e01e834c948f 0x1e42529c96d0f35 0x17c252ec29b164e) (w 0x16a4199481d903a 0x15ac0e0858c8667 0x6dc3bd45a9854e 0xae12982510056))) (q (q (w 0x8fc5b780a70de1 0x297e0538b9e84a3 0x18a0dfc2eb037d 0xbae1eb83df14da) (w 0x2986106820f1381 0x2984010805300ed 0x14c4bd4a658256 0x29be19488b292f7)) (q (w 0x1bc2538c00500ed 0x2992489c12b1226 0x121a532c6f102c2 0x14e413084910872) (w 0x15044a7874b044a 0x1d345d2813b0ace 0x1d3413c87491672 0x252c4a785288873)))))) (q (q (q (q (q (w 0x864112874b090e 0x21ec5b282610922 0x91c5d281dd0872 0x10e6530820d0afe) (w 0x7be0f786930e69 0x14c24e818303f5 0x159c4a7874b0a72 0x7bc3a68ba50276)) (q (w 0x2ce411b822f04d2 0x7be530827d0e9a 0x20ac00b800f0159 0x298421c823503de) (w 0x1bc4388846b1226 0x23ec5d141ef8256 0x21ec5c18a6104c2 0x1cd2117c24703ba))) (q (q (w 0xbe441942218442 0x261439d823789c6 0x1d245d284871232 0x2fac117874d1672) (w 0x35c39f81ef14ca 0x88413082630322 0x8860f78a6517d6 0xd40ed805303a5)) (q (w 0x88453089c1034e 0x29945f5822f0256 0x27439a403583de 0x1d140368089015a) (w 0x2b2036c08917d6 0x1b404480171396 0x14c00b806e80db 0xd40368a611382)))) (q (q (q (w 0x4ac3788a6503de 0x1b63528b42806b 0x1be16484930739 0x76e05e8bcf0e31) (w 0x7be22d872708ad 0x76e5e481db0f3d 0x1f32110c26d0e39 0x167446f422f8336)) (q (w 0x115e0cd86388873 0x16c222dc323074d 0x4c436a46938432 0x21ee09886de9057) (w 0x1f3a46fcb910f11 0x23ee3e087c311f2 0x1cd208fcb1d023d 0x214a489c717025a))) (q (q (w 0xbfc4ac8a010872 0x1fa2429c04b17da 0x1f4e3f587d300de 0xde443389690a55) (w 0x84e0e8821292d3 0x1c624e5cacd0975 0xf42530c28d157e 0x14321c4c38907d2)) (q (w 0xb5624d82d51696 0xfa637781390e05 0x14363d484930f4d 0xe72532cb290f25) (w 0x203c15f4a7585ca 0x189c1a6480f9596 0x29ee4b78a4294f3 0x29ea53fc8490225))))) (q (q (q (q (w 0x20ac39a4a7b86e2 0x2a0e1f9848e9057 0x27ea11ac23501f9 0xf22542c12b135a) (w 0x2a361bc8a898192 0x8ea469c8d30a59 0x46c1ac825f0022 0x5fc5cc8061157e)) (q (w 0x2a4627c88108023 0x2e640d38b6317c5 0xbe40084a9782fe 0x201c3ff88030bf2) (w 0x5fc5cc8191038e 0x2afc44184a110e6 0xc1a008ca970676 0x12a419081c30b82))) (q (q (w 0x176c13a8728860f 0xc1c27084a50926 0x7a42ff802902aa 0x14c433e84690bc2) (w 0x188418e4321838e 0x864296837d0b26 0x64426e819d04c2 0x121c4a5832102ae)) (q (w 0xaac0e385f104d2 0xc76020883a833b 0x1d8c190c74b0dd6 0x11a4155819d100a) (w 0xc820cec09b038e 0xdf457743218f7a 0x17e40c8883104c2 0x1376243894b0926)))) (q (q (q (w 0x11a426e831d0e8d 0x19f448285f104d2 0x229c39c45c18a62 0x137437345c18b82) (w 0x11a419085c10db2 0x24142f8826900c6 0x67447085310cfa 0x35c06c80630136)) (q (w 0x14c433e83fd0172 0x1374190419d838e 0x1b4c25482af0bb6 0x7a427184e5036a) (w 0x9a413281910362 0x11a42f080590be2 0x6c6298867d120a 0x111c20b8a250071))) (q (q (w 0x6c409588a50136 0x46c2d682f90616 0x21cc500859d033a 0x71c00880590942) (w 0x164101833b157e 0xe619d81c70022 0x16b20cec2010639 0x4c40ce41b181b2)) (q (w 0x20043b086e90e92 0x6c423480390f76 0xcec0e3801100b2 0xe9405740118d6a) (w 0x4402a86ba8073 0x20145b887d68023 0x6c625584a50fca 0xc7636f85010dd9))))))) (q (q (q (q (q (q (w 0x129609589ad1149 0x24f226ec87b0e7d 0x58c10845018012 0x54403b832d0426) (w 0x6760ce84688427 0x16b63d085eb0ff5 0xb744128a69155d 0x1444506801700aa)) (q (w 0xb4c1fa45c18256 0x2ac400a808b07eb 0x2dac0b58179003a 0x26b42358a0d171a) (w 0x129402a80170b82 0xe2252c09d0256 0x7c17b40398756 0x2a44d4401f85a6))) (q (q (w 0x12962528a848b83 0x1c9a310c2270909 0x1da35dc745025a 0x1b4e02a8017065a) (w 0x2c0236ccbb70acd 0x146c40f47d78432 0x2b8c1f4451b9336 0x209623583e9948e)) (q (w 0x20c64e4828b1199 0x1c7243dc357162d 0x220e1b18b110392 0x1aa60fe82030d51) (w 0x244210bc161042d 0x28aa453c26904ca 0x298438b48e1985e 0x12f443282f2920b)))) (q (q (q (w 0x6d42c685c50932 0x88c02c8c410b92 0x5fc14684cf0432 0x1c64394823f02da) (w 0x273c04e86a70486 0x1c943778717157e 0xd12353c5210e26 0x60c0c44345801e)) (q (w 0x2afc38b4189913e 0x1c7a353c6a71222 0x209434187199106 0x1a9c2b0857f0e46) (w 0x2414290871b0e4a 0xd1454e87168d4f 0x13521a2c6a70e52 0x1c5a0c7c2f5031e))) (q (q (w 0x273c38b42f58486 0xd1426b849d0dde 0x1c5c04e82f489ab 0x166425e816d0dde) (w 0x126c39484cf08f6 0xd1424884d50e56 0x2d8438a42f5920a 0xd165f68717051e)) (q (w 0x54426ac0170169 0x1af438e83670d9a 0xf5c3778717013a 0x159a353c7190e46) (w 0x15740de47158a32 0x5fc45b8128837b 0x1c66051855d80ba 0x1c7e38b86b310f5))))) (q (q (q (q (w 0x1a8c391857f0dfd 0x1c5c4e784610e3e 0xd1435382f50dde 0xbd45a9871685eb) (w 0xd1650e835685eb 0x25120ebc1d709dd 0x55c03f878d0f06 0xa3431c85b1042a)) (q (w 0x74c19c46a784de 0x151c24a857283a7 0xbfc2c7888d0cce 0x52403343398602) (w 0x151e0a38b5a80cf 0x2fb237fc363038d 0x11f4147884d10be 0x5144fe87728e3f))) (q (q (w 0x2fb40e3871f028e 0xa3c37a847d051e 0x2db43b0447d88fa 0x1f1237ac15702b6) (w 0x2c6a036c7f700da 0x52451c471f832e 0x109c1b984728e53 0x4c41db472b88fa)) (q (w 0x1df438c8794876f 0xa343d58bed051e 0x3b616080ec8e33 0x20ec02586d30f9d) (w 0x534631874b0642 0x2aa413c87ab0e5a 0x1f6c2f8857f102e 0x20143de87630f2a)))) (q (q (q (w 0x11a4386877d100e 0x1ac38c84610bee 0x1dce07b80b68643 0x1f3c3ca81c90021) (w 0x1c64234883b0096 0x1d8c03582030f7a 0xc9a008c77d100a 0x16341d9821518d6)) (q (w 0x1eac135896d1026 0x11c01e81d90022 0x11a441d804b0f9e 0x1ac10187bd0e32) (w 0x463be88050ec6 0x1eae10a80810791 0x24404983bf0fbd 0x1ac38c80c3042a))) (q (q (w 0xf5c00f47db8fda 0xe5420f82bf0816 0x13340c5860f006e 0x1cb428f814b06d6) (w 0x1ef40da82750386 0x7643868807100a 0x80c1b485310b36 0x1ac38c877d0ff2)) (q (w 0x164c3f685c70642 0x443ed85fb008e 0x20ec01e804b0f9e 0x80c3de871908d2) (w 0x1d8c3be880500d6 0x191c06187aa8023 0x1d8c0ce401f8916 0x1df438c88050f7a)))))) (q (w 0x4600886eb00d6 0x443a58ae30e19 0x1ae04b81228023 0x1bac190836d0ff1) (w 0x118022 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(8,16241770610),(14,824251651280019604),(15,3357640721874572009491),(21,777458384895057663468281143342),(24,1491103),(25,15089733922307694649371),(26,6899870500373311791134),(28,7859263322892843270280),(34,927828394320977935),(43,788217356233130129),(44,11677450286),(49,1753174),(51,1013406134097363089),(53,87971601793177),(54,579423645831947342402778808346),(55,13208386729563971575887),(57,7637744776267170939016),(61,1094496220117393614),(65,94904883147790148037869610),(71,116560246309013),(74,215510050594834),(77,86871888756769),(89,1094503917570736158),(101,8377259161538005623649387558953039),(102,13356005718149586182223),(103,10551893420373096783894),(104,222849156487367541195838472202),(116,73148535509391543813988509),(117,1747451634289860642),(118,675618018558533671),(121,5801323809674264364125649811922976),(122,123157517418529),(124,544759209075239204665674637457),(127,73450656103665879947215002),(132,100617260679191),(134,30226724537057984567975970),(136,133055538471123),(137,10551816850933027127310),(138,10551816850933027094542),(139,10551816850382935736334),(140,12281339943),(141,1089991520709853338),(142,129207314800655),(143,108207347285611608764243998),(146,1914089222441812010),(153,12618090910408166268950),(157,3121214),(169,14021182889408856555568),(174,220458792615970),(183,19730382887),(184,19730841639),(186,96768768680078),(195,1058448728514699406),(196,15503999151),(197,6420241644757493858444),(198,1040455771018895529),(199,1908873),(202,1053956124741918895),(206,247607957420707649377523720209),(207,11585037196439035527179),(208,19949416053143706691321866),(209,10994736874783114616842),(210,10994736881380184383498),(212,1058442131310518414),(215,120407261962397),(216,1666464917665529957),(217,127005875363891),(222,63145794036037720137510422215704199202),(223,386577386038335462755241181948123470340122),(226,8356662271940812681817596153290781),(227,639039),(228,14430101649),(229,123159664853081),(230,8929291613443661979830),(233,5111746642557090658493281030226060),(234,8523422703179605336206),(235,1135036313881780394),(236,4026916896),(237,8043618172539943247899),(241,34088149114895),(243,166029410254886),(247,1139534415615557660),(249,96218677321873),(251,12322780866295170981919),(252,91268995072049),(258,1360112928807968785),(259,960738188240652334562134982673),(265,68009715089079864365531272),(266,279240771163602966),(267,12148154512),(270,168229171781650),(271,168232929878034),(272,927827290380279867),(276,7969898751338826875025),(279,8634004010904221769771),(281,981863889644036125),(282,66497598520821549844570252),(283,109415424415380112696762410),(284,414381199000584218),(295,7505387856700126030729720984199195),(296,118209782366238),(297,1414163272303001626),(298,1414163272302936090),(299,117572279005929654859350026),(300,1414162721943142426),(301,309519770386672096487546535967),(302,851283145722814619),(312,14020088509751536082989),(320,1139535512979595432),(322,76472675473257231524511897),(323,76472675437228434505547921),(325,1135011021960085660),(328,4612122918172804513823),(329,3357586677029776121870),(330,12618090910408166268998),(331,8301958157414907936913),(332,12282282035),(333,1540279456911474758),(334,1695819),(344,14794739153262386675778),(353,86441110967258649601458198),(357,12282364079),(358,1468229558850879559),(362,1094503917571203273),(364,9298212975317508284491),(373,133605360410713),(375,1026942225639661710),(376,1094502817254269129),(377,3473467),(378,1277980),(387,32946549349753919444893706),(388,12175328513094859710474),(393,584378731273543600310540943520),(398,916151799441246122774821748752),(403,481917599077490714),(405,120410617782426),(406,8412728721339046895761),(407,129207784546474),(409,8276094665860160089353458796740640),(410,1558296054712582170),(411,222109200908327),(412,11419263973348417458889450578661860031990673457170),(414,7017998479299053705295269300813850),(415,113811735838895),(416,70730683775565250262589585),(418,127007485706326),(419,471007626116393116615566973361070117437462),(420,109414243783225349371682914),(421,55310643913882840110194714),(422,1504245711217672206),(425,85772108693537),(447,123709823844385),(448,1134992876326101023),(449,12470512451469814947858),(450,12470512453668838203410),(451,1139531116678127770),(452,1094492921246458006),(462,196819494387782),(463,14942272563556993196059),(465,1094498968359362743),(467,1558296054712647754),(468,133605831123122),(470,175925887361056),(471,133605831155925),(472,16617114724944771795730637837180223498),(473,14351864159359312584731),(474,1612380482799722594),(475,355818457503318033),(477,127008761389254),(478,29319845736439718850330655),(479,1089990971021189270),(481,1540279456911376406),(482,1540279456911474710),(483,1540278906820018198),(484,1558295504352788506),(492,123314123386405015691821122),(500,123155973898273),(506,8265118743802991468743),(507,123159866687640),(508,7626493054560994031859556330045506),(509,86871888822305),(511,563008783870550058),(513,307042076882518952194691522594),(515,279240771163570190),(516,562984041503260701),(517,436899747295903776),(518,10551803340134145040406),(519,1013430876867133593),(525,111834013960417611940257874),(536,122408351372412926619615298),(537,123314123386407213708361757),(538,972895729294393497),(540,8701369146621527943908864100089870),(542,2515266406971510306941989988876316),(545,15638143153),(548,123159128260666),(549,1026942225773822109),(550,1139539913039519898),(553,118761684885527),(555,481918149437284378),(556,10551803340134145040398),(557,1558295504352813130),(558,1135020366264647741),(559,127005405601937),(560,3383358),(561,109417084888092659004588074),(562,563013732344332350),(563,8707921672962785788108),(564,3539006),(565,123155906789409),(566,1072104436920664117441204715567),(567,599233709697994210938191503560),(568,28723388447),(569,3948017612972844769342),(570,8929278094399113904282),(571,1876150),(572,202317388120111),(573,3440702),(574,63),(576,193138595101796551330933891082),(577,37782621626142656186245154),(578,1094498968896454834),(579,3407934),(581,3506238),(586,194620672491619),(587,194621209362531),(588,194621209395299),(590,15705358563),(591,16242229475),(592,16242262243),(594,123159195344929),(607,37782879880570134554337340),(608,13208332681419566997542),(609,2941275),(613,1040455772025577647),(618,972865490711134353),(620,1711436585662644273),(621,1012731669890638305559081926688),(622,981871589849776161),(626,481939041164967978),(633,8670987648569557074094),(639,927828394321231905),(640,1695895),(643,37480722275698114281439266),(644,14430052505),(646,8634112156672665083962),(647,247616118444883924500303011850),(648,100616052662417),(649,1585320401323089952),(650,138554371571884),(653,68725651234848),(661,522480784197009458),(663,14429905071),(664,3473470),(665,16443400371),(675,1013410532143874201),(677,113652751979875015265550420),(679,1089975026156232870),(680,32438948806682),(681,846853145309220565352855535686),(682,3383355),(686,842273747377578134),(690,846849518089030855946956030024),(694,68723436568618),(697,522480785270915134),(699,111611974123661),(701,32438814507037),(702,63778587344958),(705,1751936541212688394),(706,1032515441575152628765896966170),(707,1769950939722170378),(708,13893189703),(709,1787965338231652362),(710,213311967035426),(711,1823994135250616330),(712,563013182588420158),(713,1842008533760098314),(714,224856839127074),(715,12483674158),(716,3449191),(717,3481969),(718,3514655),(719,3547451),(720,563013181514432572),(722,1058466322848276625),(723,3318031),(724,64475265903537215234865255472750149664),(725,113811266068646),(726,9298167921727169224736),(727,27506087995559712257204238),(728,32989308665882),(729,3514653),(730,1026944424931295389),(732,15100985468),(733,3547423),(734,158886141460514),(735,216060746104866),(736,118211594543287),(737,601692660903768064224295092250),(738,3187043),(739,222108060057634),(740,481918149437308975),(741,3763586177940674895906),(744,3689610048812018393098),(747,3350827),(748,8670987648569691291822),(749,6125540270296251788437642251943970),(750,1058469622188712090),(751,3481903),(752,3547439),(753,513465336524537874),(756,30225580726320028581093403),(757,68723436544032),(758,4612176956971092033570),(759,32644945066126123295170586),(760,34088887386144),(761,10201727055),(762,1819509228327788578),(764,4243233078743140909098),(765,122406174417886809864421391),(767,279249568330498086),(768,3547457),(769,3187015),(770,13893181585),(771,3219787),(772,14647165200672710262850),(773,3252597),(774,14942313105852063088706),(775,15052993570294320398402),(776,3285347),(778,436899196801892378),(779,252563344724350999822212415498),(780,3187019),(781,3318091),(782,118761685827751),(783,111829881547431942942285874),(784,8966135553199758074039),(786,3481935),(787,3514703),(789,3318109),(791,3187027),(792,9335147005214604058805),(794,8966104026902922125513),(795,62567150450249943745183770),(796,32989308600346),(797,1526756559844163594),(798,53330273763357),(799,15503843473),(800,247617025176151133020431597584),(801,1540347076943732806),(803,3514715),(808,1058470170803519662),(810,139098824900638),(812,4612095878432226017311),(813,104576695564619044209549341),(814,1135040711928479954),(815,14942313108601580388418),(816,1040451374918820039),(817,127008761372879),(818,127008023134391),(821,1441220603389673501),(823,10551947470165694996502),(824,120960977158219),(825,129207783759947),(827,1013396781671079966),(828,8412728729038447386839),(830,3481963),(831,15503843487),(833,2515301072315293840061126115049504),(835,846820508149126327687409426454),(837,123707608785053),(838,14497276047),(839,1058472916629209118),(840,113810192195737),(841,98410317701146),(842,4612122915973915475997),(843,188030850195478),(844,3449203),(845,409860003831472150),(847,8966176092744169619654),(848,1558330689328922698),(850,2842686),(851,55010736960401652706435098),(852,93468018327601),(853,202317388111920),(854,31738103172507354574192674),(856,396364600662540310),(857,1630391),(858,15772377295),(859,247607956941092303461008162831),(860,32039412254177977467813898),(861,125904685858849),(862,1695927),(863,1013410532143865998),(864,1558357077675171922),(865,747786512751789650465547075598),(866,133604018970807),(867,202317388111933),(868,100616052662414),(873,8412728721337906045073),(876,7708246618080389266508293454921762),(882,810742502202146832),(890,1630431714076123171),(895,794687),(906,14020088509751401873457),(911,37783248883011651610566699),(916,123709487833233),(917,4612167953621134778447),(921,118761685901495),(935,102816485294234),(939,133055538454671),(948,133603213631631),(950,12618523262569463603279),(951,76472823218374094898806817),(952,1139531114798792861),(953,66801121247810366739685512),(954,6973711533054597242971),(955,12214992993),(956,747786513489713412628992614414),(957,3911160128880882573322),(959,68722698215453),(963,1008919576832491553),(974,1008923976758140986),(1001,886435798775263908915116195919),(1003,100617059246131),(1004,11806956639297510801440),(1006,1053965468711075873),(1008,128656685744225),(1031,8670996655769617293516),(1036,1094495120471548102),(1037,13429788191944845393964),(1038,783705504160907296),(1039,68726725247035),(1040,34760417753075723381891134),(1041,196819561537571),(1043,127008023109834),(1044,1013412731167154326),(1045,100066162507809),(1046,11806735941475158581280),(1047,68916852234211894783967389),(1048,76170997447705630625464474),(1049,113813010899089),(1050,284756435391235138336973930506),(1051,3449209),(1052,127005875363990),(1053,8782530966338077492384473463119886),(1054,14497276111),(1055,224856839168034),(1056,8264979067335235330075),(1057,1053962173465305230),(1058,7383589410300383433029353218596896),(1059,15975704609030874193934),(1060,2351166),(1061,1026940026482163865),(1063,206715971493976),(1064,8486484160886587252763),(1065,391221394537554136215129939994),(1066,15503843503),(1067,968376736504078491),(1068,118208238706751),(1069,13825917025),(1070,1053965467771551777),(1071,100616052662425),(1072,86871083065374),(1073,8043185786288417079340),(1074,3481959),(1075,4243165518152533000218),(1076,15827824379233628250182),(1077,12765664862997775466522),(1078,1058466873409683663),(1079,103366367679853274331308047),(1080,1094495670428688586),(1081,127008761307319),(1082,11142603570144931602446),(1083,14430101646),(1084,1695946),(1086,129758144512043),(1087,13893157009),(1088,1058448728514674830),(1090,133603213631638),(1091,12282355862),(1092,12282355865),(1093,355810211233259542),(1094,247615514018881117783834509330),(1095,1094478076094898346),(1096,13892116495),(1097,12282380311),(1098,100617260548135),(1099,16980033632),(1100,1008919576832647201),(1101,542264284430116438528821035030),(1102,1013428126947156118),(1104,11142315338119512449038),(1105,4612122917624927993888),(1106,123155906691105),(1107,1135000575055970365),(1108,1013406134097330321),(1109,968374535870169230),(1110,12282150951),(1111,1058456975590146147),(1112,247615514129579597174357114890),(1113,2028478672963555933725056765018140),(1114,1044962122311065775),(1116,1932092074401251350),(1117,113262181089338),(1118,3514721),(1119,3121473),(1120,91282533294900588231122958),(1121,842269349196734606),(1122,16980418656),(1123,12765664863547799822362),(1124,3416379),(1125,1013430876934185105),(1126,1058449279075868826),(1127,103367400792108542871592982),(1128,1139531116141191322),(1129,517967838720802866),(1130,123159128031262),(1131,1094443435035156509),(1132,138553499172988),(1133,981871590655082529),(1134,10671570977),(1135,981886985562218523),(1136,1135040711928504530),(1137,3449175),(1138,127008761307311),(1139,12214992975),(1140,1040432131183337622),(1141,9335079442422691332250),(1142,123159665098841),(1143,3416445),(1144,963869287847886934),(1145,14315123807345938333762),(1146,1135006073687965820),(1147,16309330098),(1148,4280162589091381624882),(1149,599228873367427319189033435186),(1150,1094504467595583658),(1151,3416411),(1152,127008023109774),(1153,13825917072),(1155,792721505616273550),(1156,14698537165),(1157,123157785206842),(1158,1040432130981970062),(1159,8486484121853924925523),(1160,138550948626493),(1161,100066162606113),(1162,1035930179346415677),(1163,14430101519),(1164,3984978655114472964138),(1165,196819494158374),(1166,8633787858466026315806),(1167,73148646198826344638726174),(1168,8634112177563386011744),(1169,1135011021960126620),(1170,66196252509633430609363084),(1171,12987070831177367224352),(1172,8486340030308973068315),(1173,927841589400035343),(1174,12148154542),(1175,2973758),(1176,15503843470),(1177,15033876559),(1178,127008023109647),(1179,14430101679),(1180,7933032288087505485960),(1181,563013732276879420),(1183,123707340349585),(1184,15034073270),(1185,8633923006042299809964),(1186,17780452848009836216964170560007520274),(1187,7453326878972924764206),(1188,104576031409769848825667615),(1189,3416435),(1190,91277847263391892178780174),(1191,1134993975368638494),(1192,100616455241779),(1193,100615380688935),(1194,13892903054),(1195,1666400589322010674),(1196,3408030),(1197,1053944579131490446),(1198,11678187583),(1199,13892968618),(1200,113260301656094),(1201,1837523629186342978),(1202,990912328639144095),(1203,3800425643785434152982),(1204,465521976333532556917394300990),(1205,8043708259925788049435),(1206,129207314800782),(1207,2809918),(1208,986391134678106271),(1209,129204025663563),(1210,15034073232),(1211,824254950418817166),(1212,109415424419900207481585771),(1213,1058448728581857425),(1214,396364601467912254),(1215,1094498968963571890),(1216,842269349196808334),(1217,96218677321870),(1218,3416427),(1219,96218006151321),(1220,9298253517067185127626),(1221,11812593834),(1222,8412728728487684472985),(1223,32039412254177977467813903),(1224,1135020363647705166),(1225,1058466323049865370),(1226,1711436585058926652),(1227,113262180704314),(1228,972895730905194646),(1229,68723436552224),(1230,1058469622188753101),(1231,118211594346646),(1232,14430126247),(1233,8966144560948835467414),(1234,103371201177185291808202822),(1235,1026944424662982860),(1237,1026944424931451080),(1238,113811735707807),(1239,109413152407694),(1240,94016633266226),(1241,1094477526070509718),(1242,1094477526070542490),(1243,123155504037921),(1244,8043708259925788205083),(1245,544757697290793403921059741836),(1246,14430126223),(1247,12215107647),(1248,810742502202261534),(1249,13892698187),(1250,1094498968963555482),(1251,129207314800838),(1252,1058448728716075162),(1253,59485062437019639940397353020015870024),(1254,13355924648406880313355),(1255,15503646873),(1256,846853145309220564801958363154),(1257,67962582269071984779177599206112215050),(1258,8634067138824709456076),(1259,1842040973782655010),(1260,1630371791766306890),(1261,1026944424662892697),(1262,1139531115805499549),(1263,7505090787060779112545627602010162),(1264,96767761850508),(1265,1040449725517127830),(1266,32039965665507388009103370),(1267,111838699131638170830815314),(1268,1139539913509396685),(1269,626466576730762747728709083290),(1270,118209782218911),(1271,1094503917571096746),(1272,1013397337870123150),(1273,12214829152),(1274,309515236066230751995881824290),(1275,1099011914909311159),(1276,113812742463647),(1277,123155906756641),(1279,111230473617488214889988126),(1280,3506223),(1281,9298167939323516395550),(1282,1008926173902356513),(1283,8670987648019868508330),(1284,127558852821031),(1285,8670987648019868377263),(1287,563008783467921468),(1288,15772278989),(1289,1842027227269840925),(1290,12281339927),(1291,1499314),(1292,2028466291749552967052931537059858),(1293,4612176968516769431586),(1295,1062978719843836079),(1296,3514711),(1297,1139536064882999453),(1299,1711436585663029340),(1300,1630414673927823458),(1301,14497276114),(1302,8929206035155875651785),(1303,54428778512394),(1304,1666456668710273139),(1305,76171292811814382176207058),(1306,896304296508899468),(1307,86871082672158),(1308,118208238706833),(1309,1094477526070583465),(1310,8265069173412978876431),(1311,544759510679549847462653173908),(1312,1139544311555875029),(1313,12618036865563303231567),(1314,100615985537169),(1316,130305953980587),(1317,1504280895925338182),(1318,12765561280205473407007),(1319,8966176092744169758924),(1320,123159933730906),(1321,8670956105225994879034),(1322,1711436585595797564),(1323,972895730301067417),(1324,1135026962529263709),(1325,1040428282691272873),(1326,103371644007166285533864018),(1327,118209782145054),(1329,87971601793169),(1330,1053968768856645731),(1331,1013410532143898778),(1332,7564079388915934544008),(1333,1630361895557636173),(1334,133605361385687),(1335,2211030263823540322784191168659484),(1336,792725354376732814),(1337,127008761258150),(1338,196819494387785),(1339,138554908508349),(1340,1932087675817869326),(1341,7784989918251400683582),(1342,1089973926376063130),(1343,279240771163602958),(1344,8929282601297611768013),(1345,1013430875927609497),(1347,2435231454547876659210),(1348,12765556771658043711519),(1349,202317992132656),(1350,104576326557677776622018591),(1351,599233709292125307270466224332),(1352,1135033557250302054),(1353,940872212478515151579520663586),(1354,133603213631654),(1357,13651113095329265180691),(1358,15503646870),(1359,15503646879),(1360,12618090908207934595091),(1361,8670987640872774353070),(1363,8929215044004330766538),(1364,1441220604195110944),(1369,8412701705241055789210),(1371,977399330800853170),(1372,127008761110703),(1373,1914154643182379078),(1374,9003105606939157643476),(1375,16308986039),(1376,1089998115900416169),(1377,129206509478086),(1379,76171255918323485374070991),(1380,1044962122311327951),(1383,262473514573395310948597170186),(1384,118760611717268),(1385,8412701696994047139994),(1387,127007486197961),(1388,9335115471769533120691),(1390,13893181582),(1392,113810125045910),(1393,10671562897),(1394,13893156879),(1396,134706416238771),(1398,25233760344),(1402,977399330801049742),(1406,3689646076509189980170),(1407,86871082917918),(1408,100617260753049),(1409,1040445325658235025),(1410,1094503917571063974),(1411,1094503917638443174),(1412,118209782366383),(1413,7969898751338826875028),(1414,1139539913509134509),(1415,1139539913509036205),(1417,1013397337601654926),(1418,102264245854266),(1419,113260167438364),(1420,119860592648282),(1422,8486430102296889712670),(1423,1053962723422486682),(1424,13208386729564038815782),(1429,247615514129579598823826194466),(1430,13825671185),(1431,6494015110253986848910),(1432,1491007),(1436,1053929182612791326),(1437,96768768680081),(1438,202317388111919),(1441,12765628834750780792858),(1442,990912328639144093),(1443,13355929156955920621615),(1446,224308023345251),(1448,9298194954321929101383),(1449,1499279),(1450,127008760987814),(1451,138553901154409),(1452,113812742463633),(1453,824246703410593945),(1454,8707921672960638042284),(1455,450385254457597986),(1456,12282355871),(1460,100617260679327),(1462,13355924648408021327914),(1463,118209782366361),(1465,8412728729038313152669),(1466,138553833988211),(1468,9298248983227028275317),(1470,138552290705532),(1471,124806650757288),(1472,8412557571359201657000),(1475,1099011914909573335),(1476,990912328102273181),(1479,309515236545922659105995464738),(1482,1026923531660001447),(1484,113811198918822),(1486,113813011112078),(1489,1135036313881682090),(1491,120410617364555),(1492,127005875388591),(1496,14429905062),(1497,15503843511),(1498,1040418382992457758),(1499,930968692754604489180243836962),(1503,3357663246472329019406),(1504,1711436585058926621),(1505,15100739708),(1506,1053941280395296874),(1507,927840490828922958),(1509,8265123242997524987979),(1510,1053944579600277547),(1513,1008905284121591904),(1514,1035926881885814886),(1515,720663361889706129),(1516,247616118481759394950677676042),(1517,100949106358957323512569887),(1518,50180385245267765155754309905356701714),(1519,1139544311555645621),(1522,777516413555760094553181634604),(1523,12765628834200420605963),(1526,1294399),(1530,1099011913835569335),(1533,1855551773738500145),(1537,1135036313881764015),(1540,123315045737123898500644930),(1542,1099011915513651410),(1544,708177872841491411418101317646),(1545,7600896314764337471503),(1546,127008761110694),(1547,123709554950237),(1548,837770148085809267),(1551,127005875372207),(1552,981883686357368922),(1553,1135035762783133774),(1554,1842027227270045730),(1556,126457662455905),(1560,9298140900131283918875),(1561,1008925627301560472),(1562,9298212957725321977899),(1565,1040450275608486038),(1568,810742502202245148),(1569,133605361377423),(1572,13825671312),(1573,1040455771018879144),(1574,138548666605683),(1575,123315045813686740292534338),(1576,128652524994639),(1577,9298212923639857995875),(1578,8966176091094701007063),(1579,11584825526706189361181),(1580,11585118260681968443421),(1581,15975362285431414972430),(1587,1139531116342124698),(1588,1035914782559707169),(1590,203417369329699),(1592,91277847339953085911261215),(1593,4206308036809350012946),(1595,109412029908202684592807978),(1599,1013397337870090382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c32091c3250a0d 0x25d2190c795013a 0x24c1a344cd8afe 0x221c3ca434786f6) (w 0xd62008c3210022 0xc8618882dd00c2 0x35c5a285dd08dd 0x18cc4e8446f87d6)) (q (w 0x177613485788a0f 0xdc420c82f9049d 0x2952127cc6708a2 0x15f2072c0e701ca) (w 0x14c2073c57f189a 0x1bae2b0865d1576 0x133c07380111786 0x209c16083cb0e12))) (q (q (w 0x269c1eb830d1586 0x1bf40e383e70e0e 0x2afc0ca805881cf 0xb9448d86f703be) (w 0x15240db85c70c1a 0x13e42be851f09c6 0x1c1437d86f3099e 0x1184344831b07ae)) (q (w 0x1c2c298867d10ca 0x269c37e82f9038e 0x15fc38787090e0e 0xf9c1e5865c83bf) (w 0x1bf42bf81df06a2 0x29d44e541df893a 0x15f4298854510ca 0xf5c1dc8705099e)))) (q (q (q (w 0x1c1c0e389a70636 0x77c00884930022 0x2f0a0efc70b0e12 0x19f41dd849113b2) (w 0xb6c38581c70a62 0x1bf40ef882705f2 0x11f42be40e781ce 0x15fc387854303bf)) (q (w 0xf345fa470d8022 0x2adc29d43cd910a 0x32413782530432 0x27b437883cd0df2) (w 0x15f42cf85410dee 0x1234387847d08d2 0x1c3462a87010afe 0xf36384870707ae))) (q (q (w 0x16341bb85c513cd 0x1c362a181c31436 0x1c342c8842713e9 0x1a6438286fb0de6) (w 0x286a386c4d308f6 0x1c342b48567084e 0x1abc2a186fb0de6 0x12441dd470d88c2)) (q (w 0x26741b883cb0a4e 0x1a642af870d0e02 0x150c230847b0d46 0x269c18d83d70022) (w 0xf3425a84d70e0e 0x1a7c1e58a328e1b 0xfac38385610e1a 0xf2e5e183cd07ce))))) (q (q (q (q (w 0xf36246885917d9 0x292c51a43cb8796 0x33424883bb0582 0x14c417f86250cfa) (w 0x42386c70f006e 0x164435783710196 0x10ac13c8bc1097e 0x1c342f940cb89f2)) (q (w 0x1c1c4d380cb0dde 0x12341e680e707ce 0xf2c385857f0e1e 0x2d141c6846e8197) (w 0x17bc4ad805888df 0x2acc05c89a11886 0x1c1c438838d05f2 0x24ea246c6f90e16))) (q (q (w 0x123400884bf8a86 0xfac23786f904de 0x12241e68707134e 0x1c2c2bf870f09f2) (w 0xfae06587010796 0x1974248892f09bd 0x44438838d05f2 0xfac17a8279097e)) (q (w 0x1c3c27c80cb0e02 0xf9c1e6857f0912 0x1aaa065c3cb0e16 0x1a242a4860f107e) (w 0x13e4230857d06c2 0xf5c38286fb0de6 0x1c2c38389a70636 0x32c38483cb01ce)))) (q (q (q (w 0x2572065c3cd1786 0x39e37b8bed16c2 0x2cb21e5c0a70ab9 0x29406583d305ba) (w 0xf3439486ca879b 0x82c098899a879b 0x7f416586f687d7 0x9bc0ec85f100b2)) (q (w 0x9bc2d0841d06fe 0x32c008857f0e1e 0x8f2165c6f901ce 0x12f41e7816d0a6a) (w 0x1c241ce84cf0582 0x19a447e84ef0932 0x1bcc04185950322 0x141438585210e0a))) (q (q (w 0xa9437b815309ee 0xbcc432859b04de 0x256447788c90596 0x32c2bf870f0df2) (w 0x305c4ca437f879a 0x4ac4ac88ef06fe 0x32c2bf870f04de 0x1b2a1bfc6f9079a)) (q (w 0x1ccc37b446f8416 0x20fc62744898196 0xd7413783611276 0x1bcc2bf870f1336) (w 0xdfc37c87050df6 0x123624486fd01ce 0x824024877b04a9 0x266c149826f1192)))))) (q (q (q (q (q (w 0x15fc38785eb12b2 0x1bf4073837f0e0a 0x29b438080c90912 0x1bc406582cb091a) (w 0x29b2165c6f9079a 0xdc4515437f8196 0x32c1bf87010472 0x16821bfc41d01ce)) (q (w 0x44387841d01ce 0x2e721bfc37f0913 0x122c34686470d82 0x1ec16783cf06e2) (w 0x1c1c22385b50e02 0xb3e20e80e70196 0x1bbc05e8a6d0e01 0xb3c06583cd0de2))) (q (q (w 0x1bba1bfc37f0912 0x1c3c1bf8279059e 0xf3e1c98a2a859f 0xcf2244c4930199) (w 0x122c32385c7073e 0xb3c0088a2d0dfa 0x111c2da870105c6 0xdfc13c82770dde)) (q (w 0x1c1437d86f30e1e 0x1bc407380cb0e0e 0xb3e2bf841d079a 0x7f4101897b00b1) (w 0xcf638782790be2 0x17f42b3859b1515 0x16209dc2a70276 0x89c09d82031612)))) (q (q (q (w 0x1c2c27c84bf0022 0x1bbc13c86f7067a 0xb2c247812b029e 0xb3c2bf870f01ce) (w 0x14bc02c413b8196 0x1c1437d86f3033a 0x4ec36581310dee 0x39e07383cd0de2)) (q (w 0x4209dc2730b61 0xa8c2ff4273960a 0x108447942a38c72 0x4ac51c42cb883e) (w 0xcf628886f6859f 0x1e121bfc97f0021 0x1c02021c6d50086 0x105a1e6c3c706f2))) (q (q (w 0x14fc0084421888a 0x1ec17889aa891b 0x11cc2b1857285e3 0x11f4298867d09be) (w 0x4b417a447385fe 0x2de0c780b6897b 0x25f20c7c5ed02a5 0xc3c43c8371163a)) (q (w 0x12f45f680b3133a 0x18c35d89db07ae 0x2ce1fd846b07da 0x14fe307883f031d) (w 0x14fc26982a513fd 0x11842a486890d5e 0xc6c05987491276 0xfec35d8bed13b6))))) (q (q (q (q (w 0x9e439887390e86 0x11ac2bf84bd0e9a 0x26ac24740b385ea 0x2a4a2aec12b05c6) (w 0x1184357855d182e 0x1cc439c87430256 0x1aec5f680b304f2 0x11ac2bf84bd0e9a)) (q (w 0x2afc48940b385ea 0x2cc46d88d70e6e 0xbd42bf84bd0e9a 0x12c53f40b388d6) (w 0x1f0c32c879a8abb 0x1b9a2c8c55d0fa2 0x73c4dd45ef8262 0x4c437841d183a2))) (q (q (w 0x30c41db45f38d96 0x15ca1dbc7d10dda 0x1b061bc85fd8a86 0x1c36064826f04a5) (w 0x1c6606383010791 0x1e9a1a3c0c3068d 0x9bc12a4729873a 0x1cb647e801084ab)) (q (w 0x8b21c6c38d0021 0x88c008422d8a42 0x89611280108447 0x4229cc5390021) (w 0x14ec00845378a6e 0x14f629e80108a77 0x128224dc49b0021 0x14d400844a18a42)))) (q (q (q (w 0x8ae290822a8a6b 0x421c9c5210725 0xe2c008454d8a9a 0xe4629083908717) (w 0x127a113c2270021 0xe8c008449f8a42 0x1d2e4e280108747 0x4232ec65d0021)) (q (w 0x28cc00847639366 0x1e5652080108efb 0x421d4c3a90021 0x148454747ab9032) (w 0x1f3e2908aa68f7b 0x423edcabd0021 0x148454047df957e 0x1a7e34f80108fdb))) (q (q (w 0x421d7c3af0021 0x148456346358c6a 0x20164c480108ff3 0x42403ca4f0021) (w 0x2e1c008481394da 0x20662908b78902f 0x42412c9f70021 0x2a540084827911e)) (q (w 0x170e2e18010909b 0x4242cc9a30021 0x18c4008487b97be 0x121624280108c63) (w 0x422c2c5850021 0x3034008488393de 0x153e290854e911f 0x1d5a44fcc550021))))))) (q (q (q (q (q (q (w 0x14841df47578a42 0x22de2908ac0877f 0x4203dc07b0021 0x3fc008487190e2) (w 0x235e4da801081ff 0x2ba223ac52108e9 0x2c1c00848fd8a42 0x73629081cc920b)) (q (w 0x42489c52113bd 0x148453e4885910a 0x4462908110925f 0x4248fc521123d) (w 0x23dc00847698ed2 0x1b16362801091ef 0x23ea08dc5210235 0xbac00848fb8a42))) (q (q (w 0x24f651d801085d7 0x6c216ac2d50021 0xe2400841b18a42 0x238647080108713) (w 0x42310c6210021 0x1484074495d9886 0x1bae375801081d3 0x421e7c521079d)) (q (w 0x2cc00842f185e2 0x2ce0a589248023 0xa0614085710a71 0xf221e5c3cb0061) (w 0x124c09245218d4a 0x1f2c3e681258a62 0x24643c24571838e 0x25ee23e8058924b)))) (q (q (q (w 0x2c82492c9250f25 0xdac086497f899e 0x26260188734821b 0xb6c43f412f825e) (w 0xd8c1b687850daa 0x21fe1598c3285b7 0x4342ca82750be1 0x1d443c6836b0866)) (q (w 0x1c5c2178b310f06 0x102a097c717025e 0x2cc409787170272 0x1dfa097c89707ae) (w 0xc439a82790e2a 0x1a8c2af86af0e2e 0x4bc3cb854308c2 0x1252097c3d71662))) (q (q (w 0x17142c183b3033e 0x4e4282858c8273 0x12fa09cc26f0ace 0x18440ae849504ee) (w 0x12dc09c821d0bca 0x1e341e089570ae6 0x1a6435787830ea2 0x157c234859f08f6)) (q (w 0xf5c2a184610d46 0x9bc49d41398126 0xdc45a287930f02 0x26fc4d2829b0fda) (w 0x275c2d0415d80c6 0xf141ba860f1166 0x57417481390266 0x276c03185b50636))))) (q (q (q (q (w 0x1d443c683ed07e6 0x4bc071878f0f06 0x122c510873508fe 0x150c23086a30abe) (w 0x159a09cc3d7137e 0x5762a18a5514de 0x4e62dc81390ded 0x4e2099c96f0265)) (q (w 0x12fc3cb41398062 0x1e4c07e82690506 0x113c569830f0662 0x2cc43c7884b07de) (w 0x67e37b812f01ae 0x2d1413ac3a50721 0x1e2c1eb840b083a 0xba60978b310272))) (q (q (w 0x67c09c878b026a 0x44c014886a833f 0xb941658583018e 0x167409980930816) (w 0x4d4198c48b0c8e 0x18c2458a21134a 0xf5c3c187510f1a 0x1e2439a81390f16)) (q (w 0x4e409a878a8783 0x154055807087e7 0x1e1436a80370202 0x10743ba836306da) (w 0xf0442583f30816 0x1e2c09783d70f1e 0x1e2439a8b310272 0x40639a819f0dee)))) (q (q (q (w 0x1594248866300c5 0x184c30783990ae6 0xa9c13585bf0b2a 0xd8c28e87910f0a) (w 0x1e0c3a8878d0afa 0x288423085f70f02 0x1e2c20583230916 0x156417683d70272)) (q (w 0x43426d860e833f 0x67c2af854506d6 0x1e043c187510f1a 0xc8c23086a30bee) (w 0xf5c09c878b0816 0x2cc409c878b026a 0x24ca080c1010e6a 0x25c09043c18272))) (q (q (w 0xc42bf80f48243 0x1c5c096898887e7 0x276c3b9848e885f 0x48609080f4889f) (w 0x4ac056809701e9 0x12dc0778120896f 0x1e3c0388037089e 0x3d2090c42f0256)) (q (w 0x10bc09580ef17ae 0x4ac00480ac81df 0x2409044b78242 0x2cc41c786ea8013) (w 0xcaa26dc3f30f2e 0xb2426784db14f6 0x276c22184c90f22 0x2cc43c780f50272)))))) (q (q (q (q (q (w 0x3ba195c06307ae 0x1e3c03c8037089e 0x3be25b842f0256 0x120c2be83a11165) (w 0xd841fe80d70f02 0x1e4416484cf09b6 0x1e34031832b0992 0x1e5c59887830ea2)) (q (w 0xf5c04580e307e6 0x110c09c8735026a 0x10bc07a89db0636 0x3bc07a83ed0f1e) (w 0x2405a800b001a 0x12dc02a80510f0a 0x123a004c12b0242 0x73c14440ef88aa))) (q (q (w 0x2600b800881eb 0x8c2da80ab091d 0x16d401b898c8157 0xc441540238046) (w 0x14da004c6f70012 0x287c3c9412186e2 0x1d9c3c084f709f2 0x1e340ce83eb08ca)) (q (w 0x1cd400487830ea2 0xcae0188bed099e 0x27c05880ab0169 0x14142e3865f00c6) (w 0x1b5437b84650a06 0x150c267884f0656 0x1e3c3c187510f1a 0x1184351849f0272)))) (q (q (q (w 0x2ae3c8803117da 0x2ac058c14d0ded 0x1e02055c57f0f2e 0x9a4137832b92d2) (w 0x3a42a185a100c6 0x15fc2478797083a 0xc45f6878f029e 0x240c3c480ab0272)) (q (w 0x123c0a788e68157 0x2ac22387850272 0x1e24134832a8157 0x107422385a10906) (w 0xb8c37b814d1506 0x2fb43c187510f1a 0x4e441e80630062 0x2ac2bf87970a86))) (q (q (w 0x16d4058848e8157 0x2ae09c878f0156 0x178a058c4470ce1 0x64435440e98412) (w 0xcae137899b0c72 0x266c19582090bd1 0x1e0c3a8878d007a 0xc45f687350012)) (q (w 0x8242c6432b8f02 0xcac08983b31336 0x243c187510f1a 0x1e040188bed0e6a) (w 0xc45f6848a8657 0xcae2dc832b0b3a 0x300a1f9c30f1711 0x21543c2442f8936))))) (q (q (q (q (w 0x1a2428f444f86ce 0x1e5c3c984f908c2 0x16641da8b98896f 0x6b4601849108f6) (w 0x133c0ce84b70ece 0x243c187510f1a 0x6743b343b58416 0x1e141da8791089e)) (q (w 0x1e0c3a8878d06ce 0xc45f687350012 0xd221dac32b0afe 0x14c0c481830922) (w 0x10bc3c984f90307 0x1e441da86d50f2e 0x15fc0188959130a 0x1d21a4c0ab0656))) (q (q (w 0x24ac19682130046 0x80c41d86f7007a 0x11a41a487670427 0x1e3c3c187510f1a) (w 0xc45f687350012 0xd261da86d5029e 0x1d443c681dd0425 0x1cd4004878f0f06)) (q (w 0x11a41da86d5029e 0x2dfa109c03117da 0x300c0c38261044a 0xa9c25b8269035a) (w 0x29c40fc442f8012 0x14c461842f03fa 0x11842fb82130ece 0xc45f68349099e)))) (q (q (q (w 0x53c055832b0afe 0x15e20fcc3b50daa 0xa4c39a41ef83de 0x3102109c7810f12) (w 0x1dba195c6e5026e 0x212c37b43498842 0x1972217c78f076b 0xebe1d7838d0afe)) (q (w 0x113e1ea809f0ded 0xebc4a044b7871a 0xebe25b881305ba 0xc3c24e82e1089d) (w 0x113e1c68871075e 0x12de24d893113a9 0x12dc24e831110b5 0xe344ae8871075e))) (q (q (w 0x1e3c22789a70f16 0x19e449943af9026 0x113e3c2878f075e 0xebc3c7895d05dd) (w 0x4ea177c813089e 0x15fc3cb899b01d2 0x1e2c0fc87170176 0x1e04004878d06c6)) (q (w 0x4ee17780630126 0xdb41d7c63f0da9 0xdd41d08572889f 0xbb416384ba896f) (w 0x1ab4138821c89b7 0x15cc294855f06fa 0x10f430685430bce 0x1e4453284b709b6)))))))) (q (q (q (q (q (q (q (w 0x38c3c187510f1a 0x242058323025e 0x20dc09c878b07ae 0x23bc23d86990b32) (w 0x12fa10ec793090e 0x150c2af82ed171e 0xf5c3c187510f1a 0x1592176c1390f16)) (q (w 0xbb43c9437d86f2 0x1e3c4518789101e 0xf5c004840b0f0a 0x11ec41b81390f16) (w 0x67c2af42ed838e 0x1e2421e82e90742 0x20dc07187830f1a 0x4bc1b5832308f6))) (q (q (w 0x71c09c878b0816 0xdf20cfc3d70012 0x18c0cf82cb0c06 0x238c20587830f1a) (w 0xf5c004836b08f6 0xb6c09c878b038e 0x4e43c584b505da 0x26920e3c3c1033f)) (q (w 0xed403142db8662 0x238c018873505b6 0xf5c3c48b3108f6 0x243c187510f1a) (w 0xb6e09c878b0f1e 0x67e0cf880f0439 0x52c36a83650f0a 0x10bc03183f70202)))) (q (q (q (w 0xb6c1fe812f0f1e 0x67a10ec1390f16 0xb6c1fe878f0676 0x1e443b68416833f) (w 0x18c0cf8785038e 0x102c20e878f1096 0x241eb81390f16 0x4bc06a847b11c6)) (q (w 0x2cc437b82db043a 0x52c018810081ab 0x35409c887f025e 0x35609c878b0eee) (w 0x98c07d82310455 0x4be04888468203 0x231a09cc8b90915 0x11fc462419f8856))) (q (q (w 0x49627c8124838f 0xde42b9857f16e9 0x23c45ea821d8926 0x287c1e588b51006) (w 0x12bc0b3816302d2 0x12cc41287e70962 0x5b42ff42db895a 0x13bc0518191048a)) (q (w 0x12fa174c4b1095a 0xba4401894304d2 0x2064101852b0432 0x20943f388f106f2) (w 0xb6c02c84ad0966 0x59c0b188f508fa 0x1a2c17a42e982d2 0x4ac4f642ed84f2))))) (q (q (q (q (w 0x80c17683658be2 0x80c1b242ed88fa 0x23d417682e886cb 0x1640b3816902c6) (w 0xb6e2bf847d05b6 0x9bc13681ef1015 0x12c425982b704d2 0x12cc25687da83df)) (q (w 0x109c36c42b7857a 0x121c2d0883711de 0x11f43db875d08f6 0xadc2bf88f51032) (w 0x1e940f787e711e2 0x59c0b4816305b6 0xd945b08058856f 0xba63d281ef08fa))) (q (q (w 0x16215bc2db056e 0x124c36042db943e 0x287c2bf880311ea 0x12c40b3816302d2) (w 0xbb625684b3104a 0x20841b2c6bd0f91 0x23c425684b3104a 0x5a40b1816717aa)) (q (w 0x11c43a84ee876b 0x6921e0c4b1095a 0x12c1b741a58376 0xf040d2820503d2) (w 0x183c30485d70c52 0x128c40186ab064a 0x874123847f0f6e 0x80c1da83db07c2)))) (q (q (q (w 0x166c2ef82ed00b2 0x12cc25688250a62 0xadc4e087e708fa 0x5a40b388f117aa) (w 0x87440141a582c6 0x64443582f909e2 0x12c4243863911fe 0x3240f78bd508fa)) (q (w 0x5a40b388f10f4a 0xe3c29e421d82c6 0x3242d8821d0432 0x12b40d287a503de) (w 0x27043f382bd0966 0x5a40b18167056e 0x16c410c8538834b 0x87606484b3095a))) (q (q (w 0x23d4176c4bf1005 0x18e40c8857f09de 0x1e940f780c9043a 0x1f9c23e84b1095a) (w 0x58c0b382b71382 0x2a44cf421d82d2 0x20940d282bd0726 0x69625684b3043a)) (q (w 0x12b40258a0903d5 0x21bc435421d895e 0xbe418b872d06f2 0x7ac0c8803d06aa) (w 0x23c40b682c10bfe 0x1f2456484c7098a 0x238c47f85df043a 0x80c23d84870a62)))))) (q (q (q (q (q (w 0x27040d288b500b2 0x12bc15d84ad056e 0x59c0b481630962 0x69623b87e708fa) (w 0x205c383822d16dd 0x5a40d284ad0966 0x16450f82ec843b 0x11f425885f10406)) (q (w 0x205c10e81c711ea 0x5a425681a50966 0x14aa116c16702c6 0x2d1413183710432) (w 0x9e4393844701ae 0x23d440c822d04d2 0x5a40b1821d038e 0x12cc40b847d02ce))) (q (q (w 0x8763c784ad034a 0x2d12116c2bd0721 0x157416d42b7888e 0x2e435e87c90f7a) (w 0xaec4b284171382 0x5a40b384b1057a 0x12cc412822d02c6 0x80c20442db895a)) (q (w 0x71c47a82ed88fa 0x1c9c0b4816702c6 0x12cc412822d056e 0x69410e878f095a) (w 0x287c5078802862f 0xb6c20e831700b2 0x8b415b872704f2 0x12b441281c711ea)))) (q (q (q (w 0x69423e84b10966 0x58c0b48167043a 0x16943e4422d8f1e 0x25fc48d88030592) (w 0x30640b6820b0dca 0x2f5423d85f10b32 0x11f425784ad116a 0x1e940f7878f034a)) (q (w 0x5a40b3821d11e2 0x16210ec22d02c6 0x7bc23e821d03b2 0x17c210ec22d0f4a) (w 0x1e940f782db88fa 0x152421d4317845a 0x283c49d86530646 0x27044018c59107e))) (q (q (w 0x23240c8806709de 0x16c4243856d0172 0x80c02c820b0dca 0x23dc47a8219062e) (w 0x1e940f7821d0afe 0x12c425184ad045a 0x59c0b481630eba 0x6941fe847f08fa)) (q (w 0x10640ca831480cf 0x16c405c82bb083a 0x1e9410c81ef103e 0x12cc256882511ee) (w 0x71c47a880309f2 0x6940b4816702c6 0x11941ed8bb6843b 0x20dc3db875d0afa))))) (q (q (q (q (w 0x8b6267847d08f6 0x1e9410c89b109dd 0x2dd441288f7043a 0x12b40e388f5045a) (w 0x59c47884b10966 0x8763c7816302d2 0x8743ff88b50f1d 0x123a10ec4af095a)) (q (w 0xf2c174422d888e 0x111c20787068577 0x87423b82bb0d76 0x8760d280670256) (w 0xe4410c83ed0869 0x12cc256882512ae 0x1a4a15dc371057a 0xe441e288f7020a))) (q (q (w 0x2d41eb83ed11e2 0x1e940f78017013a 0x4ac15e87070576 0x58c0e388f500ce) (w 0x1a64471878f02d2 0x105c1b8847d08f6 0x59c0d284190aee 0xaf42888744857b)) (q (w 0x15dc3c780670256 0xaf60b381a50832 0x1aec15d828901f9 0x19c095870716b6) (w 0x59c0b181c711ea 0x69420b82bd02d2 0x11f423d86990f1e 0x163412b8538838f)))) (q (q (q (w 0x18e410c81990326 0x35c3d281ef0b62 0x1d7425184b3095a 0xcaa0c9c0b90f6e) (w 0x64c0ccc6bb0a22 0x6940b3816902c6 0x87402c80670256 0x1660e3847d0f1e)) (q (w 0x59c0b181690331 0x162033c0670256 0x6943c78067088e 0x19e05483be80b3) (w 0x1fcc1b183650f1d 0x30d4102405980b2 0x59e100857a82c7 0x5a615c830f0f9d))) (q (q (w 0x212a0c9c059057d 0x1644d3419980b2 0x71e02c89da834b 0x5aa0f7c0590ef9) (w 0x164225416b80b2 0x81602c869e8403 0x23aa10ec0591445 0x164403425780b2)) (q (w 0xaf602c8b808577 0x216215fc0591729 0x16444f42e980b2 0xc5e02c89ea862b) (w 0x26aa07fc05901fd 0x1645b9432b80b2 0xe4e02c85b486cb 0xcb21dac059105d))))))) (q (q (q (q (q (q (w 0x1640ea432d80b2 0xefe02c86d283ab 0x8a178c05905e1 0x16433c402380b2) (w 0xf062a0853680b3 0xe5c042863b0709 0x9416489670272 0x1392042c407042a)) (q (w 0xabc15585970336 0x2a221c2c799051a 0x17f21cbc2ad0556 0x23821e5c2ad055e) (w 0xf7c4be43f7871a 0x5f60be8272885f 0x10ba21ac3630f69 0x198a217c2ad0552))) (q (q (w 0x1a941cb444b8936 0x11ec2cc839c88ef 0x1efa251c2af0552 0x1c6a256c9d90afe) (w 0x12be05c80bf13e2 0x1e0c258c38d0cc9 0x1efc13785b08967 0x61453981930a9a)) (q (w 0x105c3cc82190172 0x223c4ce83a3091a 0x64a1d1c7830936 0x9cc53986c509e6) (w 0x12363c1849b030a 0x12321d1c3a30716 0xe121d1c3a30882 0x1f7c3cc4385848e)))) (q (q (q (w 0xe8c3dd8783070a 0xab4154897c870b 0x1e6404887628747 0x19f447182f30d2e) (w 0x126c3dd89d90cf6 0x6042bf87bf1572 0xabc15584b3070a 0x261425643858f06)) (q (w 0xaac154839d0cda 0xe143dc87bb055e 0x2fb400882a6891b 0xed44b8826903fa) (w 0x89c49e88271316 0x18041798799035a 0x12341ce867510ca 0x1ee43c182af0552))) (q (q (w 0xa3c25142f3870a 0xe14179876b0f72 0xbce3ef8782851f 0xa34147842f0f69) (w 0xe163d882f30f32 0x1eba147c28f0869 0xe141c6828f0b82 0xa34217428f8f06)) (q (w 0x2ae21c2c2f30f32 0x1a842a3442f8936 0x11dc243873911fe 0xaac1c287b50df6) (w 0x1e641468783055a 0x1ec414787b305e6 0xe7448087b8870b 0x1ce41cb864510ca))))) (q (q (q (q (w 0xfb461d87b888ef 0x1ed437d839d0142 0x16bc322813510ca 0xabc15582a9072e) (w 0xa3c3d98783055a 0xe143d782f30f32 0x123402f8738891b 0xe72246c7af007a)) (q (w 0x2e43dc83c90986 0xaac15488ab1202 0x1ecc3c182ad055e 0x12341c287af051e) (w 0x1ebc1c2848d08ee 0xa3c3d982af0552 0x9521c2c2f30f32 0x15fc48687bf0322))) (q (q (w 0x1ed4324859f0192 0x18940fb876b06c6 0xa3c3d983970c8a 0xaa41c282f30f32) (w 0x1ee20fbc7830556 0x191443281f7073a 0x1ecc15782a9072e 0x7de1798799051e)) (q (w 0x1eca12ac4350709 0xbcc3cc828f095e 0x148412a81f70e72 0x1e6414682ad0556) (w 0x7de14787b305e6 0x2fc38d80b914cd 0xe5c39c82ad0792 0xf41a6862311fe)))) (q (q (q (w 0xaac154838503ee 0xbcc3cc828f0f66 0x2fe1c284350f06 0x234a0fbc6ff0745) (w 0x86405f82ad055e 0x7de1ef81f684ab 0x8fc3da86ff04a9 0x7dc3d880a704ab)) (q (w 0x315a053c7b50f06 0x2a43d841f784da 0xa3615682a90272 0xa3212ac2550f05) (w 0x29c5f682550122 0x11f41e540a78f06 0x29c05f857f0f7e 0xad41c781ee814f))) (q (q (w 0x126c1dd82050c3a 0x2d5205fc57f04e6 0x126c28a815f0026 0x2fc197872d04ab) (w 0x64a146c57f0936 0x7ba147c2d1061a 0x7be2bf80bf0cc2 0x7bc15c82df08cd)) (q (w 0x201205fc0bf0936 0x2fc274857f0572 0x44a05fc1ef051a 0x8420f7c049018e) (w 0x1bda146c9e1039e 0x62c06b87570ed2 0xa340b0815f0512 0x15fc0a7803703ba)))))) (q (q (q (q (q (w 0x26ec49689e082c3 0xae40ee814f02c2 0x7fc2ca414f806e 0x62e0d582be82c3) (w 0x1e820d5c0510251 0x1d3c0b541ff8afe 0x61e0d681871302 0x102a144c50f0789)) (q (w 0xd0c1e1428d94b2 0x436053810c8553 0x81617082d50409 0xaae20584251631) (w 0x7ac0aa878d1075 0x14c42ef84690096 0x80c4c482ad814e 0x30c30b42af8f0a))) (q (q (w 0x85409c83dd004a 0x29c1bc8133080e 0x12ec173855e856b 0x945ec42b989a2) (w 0x22345df83a70792 0x29c1bc83e107b6 0xc6c0c942bf88fa 0x56c260875e85a3)) (q (w 0x11f4424415b82aa 0xb8605383b085ab 0x256a041c59f0105 0xbce2658181069e) (w 0x177c4a686b70bfd 0xc3623e80a70a62 0x11821a6c47d090d 0x11f4205434f88fa)))) (q (q (q (w 0xe3e23e8866870b 0xcb403b802300e9 0x1de23e81ea8047 0x7b20f4c47d03d1) (w 0x11f415341eb88fa 0x45623e811483db 0x45a089c47d0225 0x11f4203411788fa)) (q (w 0xcb623e8408854f 0x228a0e2c0a70389 0x11f4232439788fa 0xec623e84688747) (w 0x122a1ddc47d08f5 0x11f429843cb88fa 0x101e053865e87bb 0x2204c0a70b15))) (q (q (w 0x29c2c74001814e 0x109605385928817 0x10d623e80a713a5 0x182221ec0a70879) (w 0x29c1584461814e 0x1196053860c8563 0x183a234c0a711e5 0x29c2c14477814e)) (q (w 0x121e053858688f7 0x2a4a10ac47d0429 0x29c459448b814e 0x128e05385ec891b) (w 0xe7a256c47d1041 0x29c019439f814e 0x68605381a08067 0x2bf21fcc0a707f1))))) (q (q (q (q (w 0x11f42b944af814e 0x13060538bb68967 0x2f72218c0a70861 0x1682261c47d014e) (w 0x11f42e144c588fa 0x13460538c08898f 0xeca274c0a70bf5 0x11f42fc43b3814e)) (q (w 0x145623e85fe89e3 0x342219c0a70865 0x11f40f140d1814e 0x147623e861483c7) (w 0x1486053847d0d05 0x1a52298c47d0bb5 0x11f411c453d88fa 0x151e053883a8473))) (q (q (w 0x120a2b2c47d0fb1 0x29c4a24483814e 0x81e23e82068ae7 0x19022bbc47d12cd) (w 0x11f412d457d814e 0x160e23e893a84b7 0x258a1ecc0a707b1 0x11f42724587814e)) (q (w 0x162e23e891889cb 0x1ac22c7c47d1135 0x29c240459388fa 0xd2e23e834a8903) (w 0x2072295c47d0a55 0x29c0df459788fa 0xa4e23e8292837f 0xcca2d0c47d11f5)))) (q (q (q (w 0x11f421c4333814e 0x16a623e85a88873 0x67623e80a70339 0x6f2036c47d00d9) (w 0x11f435441bd814e 0x29c23e83388b5f 0x16d60538a868673 0x164200fc47d003d)) (q (w 0x11f4151459188fa 0xede23e83b68547 0x2e3a2aec47d0ab9 0x29c16545c3814e) (w 0x14fe053853e8597 0x1b020c7c0a7031d 0x11f41a345d788fa 0x12fe23e84be868f))) (q (q (w 0x84a092c47d0249 0x29c0ae421388fa 0x4e623e813882bb 0xb0a099c47d0265) (w 0x11f450742c388fa 0x17a623e89248bb7 0xcc6053847d0661 0x21225bc47d096d)) (q (w 0x7ba042c0a708fa 0x11f414640a788fa 0xa3623e82aa83df 0xaba155c47d0559) (w 0x11f447c42ad88fa 0xad623e82b4855f 0x16620b80591025 0x25ea23ec34f0bed))))))))) (q (q (q (q (q (q (q (q (w 0x40c0ed45ed926e 0x5960b281d083b7 0x6720e8c2d508b1 0xb5636687250e26) (w 0x1b5c3d187530339 0x1c420e8c2d503a2 0x744367873702ce 0x7a20b3c97b0022)) (q (w 0x44c0e8c1ed049a 0xec42ce86010bc2 0x2ec31c42d59402 0xb6c10586d48be3) (w 0x17ee1c684168bf3 0x123a2fec01714d1 0x1c3c1f683810726 0xace159874d0256))) (q (q (w 0x1d3415981350ff5 0x22c16b81928567 0x17fc00380ae8bff 0xe0409a87fb113a) (w 0x1c3c0cc874d0256 0x4c437640078566 0x4ac0778380815f 0x1d32077c1c70e9a)) (q (w 0x4ac0c98229015e 0x2be38780ef038e 0x2db426f81bb0341 0x256c4bd40ef85fe) (w 0x2c8443283dc8377 0xace2a383b08453 0x143e17283230a1d 0x17fe16d82770b19)))) (q (q (q (w 0x94a304c1c7091d 0xa642b6425392a2 0x7ec0c886f90e1e 0x2d4c4408887013a) (w 0xefa14cc57f02fe 0x440ec460d82a2 0x37a307c29912f6 0x183c051812912da)) (q (w 0x17c02a81668c1f 0x59e14c860f007a 0x213c52185410241 0x183e18189cc8243) (w 0x1cda309c47b0b19 0x4d43a64615826a 0x161610c85848c2f 0xf2a30ec41d071d))) (q (q (w 0x25ea311c2c914f2 0x16cc0df46259072 0x6fe238838505b6 0x16d22d9c0290901) (w 0xf2c2ce80a70d36 0x25624380948b6b 0x1352314c16d00ed 0x22c0c9463b813e)) (q (w 0x190642a897a8117 0xbd2322c0e70e05 0x171a215c4c50856 0x27c585464989d2) (w 0x316c1d8465387de 0x25d232fc7f70f42 0x3402880a5113a 0x4441ea405180be))))) (q (q (q (q (w 0x144093411187a6 0x26da028c0a50256 0x14602882cf01ce 0xc542f9814f0375) (w 0x257440983ed034a 0x445a285fb1342 0x662052c38d00a2 0x2944fd88a50bfa)) (q (w 0x204c028812b10e2 0xfbc4fd40a592ba 0x204c05283650402 0x802052c0510022) (w 0x1444fd846b0a12 0xb5c04f889c859f 0xb3c223832b07f6 0x8d414b42cf80a2))) (q (q (w 0xfb40654235806e 0x32e167812b091e 0x1044460849f1545 0xf44de82430992) (w 0x27c4bd800d0016 0x35c05283b10bc2 0x1e403881fd00a6 0x4ac2358199006e)) (q (w 0x32c45289fb002e 0xdc03c844300a2 0x5c095846b0332 0x14406588a513f6) (w 0x1f7425f8006801b 0x27c23583f30506 0x1e134805113f6 0x3d422683630cbd)))) (q (q (q (w 0x2cc07e8089000e 0x7f44bd8787001a 0x1e401e805300aa 0x4ac0cc803700e2) (w 0x5c23582cf014a 0x14406589fb114a 0x363468070800f 0x27c00b80070169)) (q (w 0x4ac06589fb114a 0x5c006400780a2 0x14241c940898256 0x4ac04488a5091e) (w 0x6c006408980a2 0x27ec2f9848f0726 0x36028812b0112 0xbdc41e83cf05e1))) (q (q (w 0x11541c982d70036 0x4ac4fd85f3091e 0x194a00dc00700a2 0x226247839301ee) (w 0x27c04484d51149 0x144095800d0036 0xfec31d809a801b 0x36028812b001a)) (q (w 0x2200dcc690fe9 0x1c4005809f0486 0x66401b812b002e 0x341f688a508d6) (w 0x18543d0408980a2 0x53c0468296813f 0x1e4029897b125a 0xdc1b283e700e2)))))) (q (q (q (q (q (w 0x27ec00681a50be6 0x14404483fb0256 0x220418c81d280e3 0x8440b5823501c2) (w 0x1400189e102ca 0xdc0e480710032 0x15fc1f381a506ca 0x2244fd83fb0be6)) (q (w 0x1440958007001a 0x3630b87fa800f 0x665da81310dd1 0x1312028c59508ed) (w 0x13dc2334071883a 0x22610182b280f3 0x2361e98af507a9 0x1f743858ae310b9))) (q (q (w 0x8542298238814b 0x11a430182cc8167 0x38605c858e8197 0x25ea07ac1a712f5) (w 0x9ac29840f79302 0x53e0c4897a81fb 0xaa20b2c4510e45 0x6961e582a71442)) (q (w 0x136a0c3c18712f5 0x69e5958425169a 0x74e238833110d1 0xb9401283230511) (w 0x85415383851442 0x1f943f183cb0b26 0x143a108c1330eb2 0x6941c287c70eaa)))) (q (q (q (w 0xf1410a82a7004a 0x1f141e183cb1442 0x961e585771442 0x9601281a50f95) (w 0xb941be86030595 0xf2c1c28a21052a 0x8d642087e2834b 0x1474435898f0225)) (q (w 0xa261e586470b3a 0x74a14bc8b71895 0xaa61ef89270eca 0x14741ec80930849) (w 0x2f9a159c1a5056a 0x3241e582b30c8e 0x1fa4487880d0f4e 0x18a166c7470ebe))) (q (q (w 0x1d840e942cf87be 0xcdc4bf42d78fd6 0x12dc26d846503be 0xeec2cc82d70926) (w 0x1fa2178c3850646 0xfac3cf41a5834a 0xbde39f87ef0dbe 0x11ca18ac40b0be9)) (q (w 0x1cfc3a6874906f2 0x123a195c73d123a 0x4e41eb81050c3a 0xf2c510812b052a) (w 0x5540f5429586f2 0x3940cf41eb82ae 0x67e1ef852081cb 0xcc63c8878d0a41))))) (q (q (q (q (w 0xcde3a68a030a35 0x9209dc13b0f09 0x101c333402587be 0xd7424884990242) (w 0xdf6212866886cb 0x20e21c9c20300ed 0xf4e10a83cf8122 0x12121eac01f08f5)) (q (w 0x6cc38643d98432 0xf3c33785b71192 0x21ac63689e487cf 0x18c1bc838f0126) (w 0x252c01e80471202 0x256434d82930c8e 0xfb606481030796 0xfbe031879d03a5))) (q (q (w 0x240403189c310d5 0x256414988ff007a 0xa4a1f9c0c90206 0x9ac2e343fb926a) (w 0x81e23d840b040e 0xf9e32c83e712f5 0x249a1a2c03d0689 0x3aa208c7a10f3a)) (q (w 0x24447444438766 0x114e0548838889b 0x25ea22ac0c907a5 0x119606484550aba) (w 0x119e0cd8309003d 0x163429880950c32 0x11c13585e10566 0x76434d83b10a3a)))) (q (q (q (w 0x11544bd82030112 0x12d423287c70eaa 0xf4c4bd44558192 0x11543e284738aba) (w 0x11562248a510192 0x115622a878b10b6 0x25ec2948491052d 0x11cc061888b0b6a)) (q (w 0xa5c51888e88993 0x244087808912f6 0x15fc3d685430992 0x1e6c4ac894b08e6) (w 0x115408187a30ea6 0x13562bf87d08993 0x132423283e787ce 0x9bc3cb44c988aa))) (q (q (w 0x2ac215879689b7 0x13243c0857f09b6 0x15fc3f7442b88aa 0x1e7c264c56504de) (w 0x1e2426dc3b10c02 0xd12215c4550856 0xcec25a82a7056a 0x22431242b58ea6)) (q (w 0x1e8c15a8091021e 0xacc03142b58ea6 0x25ec01e80471202 0x167415a83d30226) (w 0x1e8c19d84b50796 0x20f43ce42b38ea6 0xacc3d042b587ae 0x307c10b8c188567))))))) (q (q (q (q (q (q (w 0x1b5c0ce897b0302 0x243210bc7530f46 0x16c250834589d6 0x244222ac833052e) (w 0x13ae2bf81510046 0x25ec044803d0df2 0x18042b2821708aa 0xacc3a987a30762)) (q (w 0x14c210bc42b0f3e 0x6c4193819b02b2 0x240410183ed04d6 0x252c01e897b075a) (w 0xa4c1e986010bc2 0x12d408183b112b2 0x85c21580c90676 0x18c2ad821082b3))) (q (q (w 0x20e422985290122 0xa5c1e984910496 0xa3e1ca828e8423 0xd5c1aa88630fd6) (w 0x14c41b4836b0336 0x25ec0448203007a 0x252c2b2826b0422 0xec44ac86010bc2)) (q (w 0x85c21584b50206 0x5643f187e50eb2 0xec430084c88423 0x85c10881590567) (w 0x10ac1f9878102b3 0x1e20acc1590f12 0x12440c88567065e 0xd3c2eb86390d5e)))) (q (q (q (w 0x1dc048889480f3 0x2ea44bd8a3d0586 0xa8415285b10432 0x16ec2f081350206) (w 0x8d400482118762 0x4d40818787013e 0xdf424a421782b2 0x96c2eb83470e32)) (q (w 0x1eb42dd8a210c8e 0x1e6c2bf83b10796 0x10fa197c3790ea6 0x19a424a85d7096e) (w 0xdf623d84250c96 0x45c325802908f5 0x14b4048843f0436 0x124420d85d7096e))) (q (q (w 0x31b41d885bb052e 0xf2c32383c9063e 0xfb6064838f06f2 0x4cc17383db0195) (w 0xec42dd82c30272 0xf2c32383c9063e 0xdf2065c38f06f2 0x24c0f488a1005e)) (q (w 0x25ec10180cb0216 0x6c4636831f07da 0x1784323894b0792 0xec41e58959071e) (w 0xde409681350206 0x18c10b832f0192 0xcbe25a8159000e 0xa5c24881b30a51))))) (q (q (q (q (w 0x153c1188a3e8367 0x18a21bec23d1832 0x25ec101837d0096 0x150c262841d0366) (w 0x17844a587ef04de 0x236c1d889590afe 0x40c19787c30f3e 0x2410b81590256)) (q (w 0xbc35c41b382b2 0x42c04988a103d2 0xc7c4bd82030196 0x191c4a583c907da) (w 0xf2c4ac838f0bc2 0x4d425a81030762 0x1c0318379025a 0x1d6c081809f0676))) (q (q (w 0x8d400481350fe2 0x56409a8103140a 0x2c0c37c402f8366 0x162414a42178dae) (w 0x191c1e4832f85f2 0x1c03183790796 0x6cc01782170192 0x56400481590262)) (q (w 0x13741df870086fb 0x4ac0d9802f06fa 0x179a017c10302b2 0x242a0acc21f0816) (w 0x119c27441b388ca 0x9ac2e385310c36 0x17840ec8203008e 0xf4c1d8851d12f6)))) (q (q (q (w 0x1e6c4b587c50526 0x40c0d987c70eaa 0x24cc0d9ca51096a 0x13520d9c1b30f0a) (w 0x20fc2ff437d84de 0x276424b86690b8a 0x1ea417f857f0f5a 0x11cc37a80c90f46)) (q (w 0x1e6a1f6c0bf096a 0x25644c283ed07ce 0x136c01781b30206 0x3342dc43e78366) (w 0x7c2128669092e 0x29c37a879305fe 0x25644c283b10b76 0xf9c3c443ed8206))) (q (q (w 0xfcc1f6878487e7 0x12d40d980bf07ce 0x2b3c1ea41b3805e 0xda41b5841f0596) (w 0x25ec0448385008e 0x1d4c3d082b5085e 0xb2e26b833b0f46 0x178c458815704b1)) (q (w 0xf7c1b58aed0c6e 0x1a8c1d8859f0a3a 0x1fc43094259869e 0x18c04982590eb6) (w 0xf4023820507ab 0x764149869b04d6 0xb2c064842f12f6 0x125c0dc84e08597)))))) (q (q (q (q (q (w 0x15942e285950a2e 0x2614234847707f2 0xdac20f86010d46 0xd3c4ac839706d2) (w 0xad43d483850762 0x12d43d187530f42 0xf448083d4856b 0xb54023869b04d6)) (q (w 0xf4c4bd81d90406 0x40c16582b50192 0x1b5a15ac1b3005e 0x10437c803d09d6) (w 0x6544bd82030a8e 0x1d4c1d886010aca 0x6cc15a80bf0f46 0x1d843244041805e))) (q (q (w 0x147a165c5e3064e 0xb2c1eac4a70952 0x1a2448080630126 0xd3c34d826b007a) (w 0x25ec0ec820305aa 0x2fc02080c907a6 0x1060d9802f056a 0xd5c1aa828f10c5)) (q (w 0x9ac01e836906d6 0x25ec0ec820305aa 0x66c298428f885e 0xf9e4bd8203056b) (w 0x17842b2826b032a 0xa3c3f583b10c02 0x1d640d9802f096a 0xa3e020879f0fca)))) (q (q (q (w 0x1e7c14782b30fc5 0xa3e3c080418082 0xbc24d88e50365 0xf404982588567) (w 0xb54023869b04d6 0xacc4bd81d90406 0x32433180630f16 0xbc05f849b051e)) (q (w 0x15ca12cc0410366 0xdac0498477184a 0xef434d851d083e 0x1e2c3c687510f26) (w 0x6cc1fd80630192 0xace14782590082 0x1a6c13680930ae5 0x1d440fc87930e2e))) (q (q (w 0xfec03180c90f1a 0x6cc12c828f0566 0x10602087890082 0x199c4bd839f10a5) (w 0x137c24884971572 0x256417f84f9130a 0x2fc2bf87a90f5a 0x12d43a9879b013e)) (q (w 0xbc081800700c6 0x281c44141b38082 0xec42f081e90322 0x1e1c4bd82030096) (w 0x40c05f849b085e 0x60401e895a84b3 0x214c4a4897b0872 0x40c3c387dd05fe))))) (q (q (q (q (w 0x191c064800700c6 0x1f5c386428f8796 0xec42cf870b102a 0x1c7c2c142b38afe) (w 0xedc13780cd0c72 0x25644c280c909fe 0x6044ad40cd8206 0x3341dec053076f)) (q (w 0xa3c25a857f0566 0x10401781b304b2 0x1dc04888ac819b 0x1f3402582c30567) (w 0x214c1be845687db 0x3344bd820307da 0xec42f085bb051e 0x18c0d980c904b2))) (q (q (w 0x1040178103000e 0x25ec1018c70819b 0x13e42f089850306 0x1fac3f783b112b2) (w 0x281426e80bf0afe 0x40c06687c30f3e 0x1040048041005e 0xa841ec85b0819b)) (q (w 0x22c05b4183800e 0xaec24d890514e6 0x644285872c8117 0x5b40bd81e702d6) (w 0x8d40c140b78c62 0x40c05f849b013e 0xbe0208135005e 0x2fe1f083db0af9)))) (q (q (q (w 0xd044bd82a108ad 0x27c45282350fba 0x33402081350206 0x1404474417b805e) (w 0x115c2d8897b0432 0x15fc06486ed04de 0x4c408184dd0dd2 0xbc0bd82170c7e)) (q (w 0x2406680410262 0x16c011402f8082 0x1e5a020c6d70df2 0x102c2ea40cd9336) (w 0xd1414b417b8346 0x60e01e804b12f6 0x2a6a0d1c8890df9 0x11dc10a80810a8a))) (q (q (w 0x16342ca83b308f6 0xdac023826b1296 0x2240ec895906d2 0x68c3c241b38206) (w 0x1f1c3aa81b312f6 0x966224821786c6 0x224147c29712f5 0x106429681830922)) (q (w 0x1c8c633845106e2 0x9b405c824b0ff6 0x1d6c2b2847304de 0x1e2c2aa85f70fe2) (w 0x9643e289591296 0x96601781030892 0xb521a0c0b908e5 0xd16025855d0886)))))))) (q (q (q (q (q (q (w 0x25ec1bec04b0111 0x1e2c3f8875b085e 0x154a1ecc25906c6 0x17d4317843105ca) (w 0xa44510842d01d6 0xf7c13784711336 0x52c05b808a81d7 0x8842f089e90dfa)) (q (w 0x3ac16d83b10fa2 0x1f1c24d83fd12ea 0x25ec10187c50eaa 0xbc1028063085e) (w 0x1e1412c83d90f36 0x1ad401740b787b2 0x13143d640b7816e 0x107422384451222))) (q (q (w 0x8141a08418840b 0x2ec23942058f36 0x22fc2b4425985ea 0x9644c887d10aca) (w 0x107422384451222 0x17ac26a4259805e 0xa644bd855d0523 0x81412c84190172)) (q (w 0x25ea102c02f016e 0x60c04482a7079e 0x8143d187530f36 0xd0610182d484b3) (w 0x2dc0c1829912f6 0x25ea102c259040a 0x96410282990522 0x9663c08205816e)))) (q (q (q (w 0x16743bd804908b1 0x3341e586390412 0x244405d855d0f1a 0x2dc26b80ab05ea) (w 0x2dc12c857f0f0a 0x57c5ae40ab840a 0x6141398b5504aa 0x10bc24d8651061e)) (q (w 0x2ac01780b70afe 0x1c5c05d821482bf 0x57c09d878103f2 0x1ad405b802f0156) (w 0xf6c17040ab805e 0x105c1b88139078a 0xb0c05c80c50182 0x2de1e58a210b3a))) (q (q (w 0x114417184830019 0x4ee235841d0402 0x84205bc35d016d 0x22244bd80b7020a) (w 0x27ec031802f0276 0x1fc43ad8007013e 0x2ac0818787026a 0xe204fc0ab0012)) (q (w 0x1f3c2808039802e 0xc4456b820110da 0x1c095802f013e 0x2ac452846b13f6) (w 0x3c05a409f8206 0x126c4f482bb0116 0x4ac01780170b02 0x40c452846b13f6))))) (q (q (q (q (w 0x15fc007c09f0156 0x111c30486f88117 0x150c25b84c0813f 0x7a209dc5550d46) (w 0x25ec0c181910406 0x124414b84ed09de 0x17842b384f70276 0x13142aa83b10d5e)) (q (w 0x1c3c379826f0a86 0x4ee055800700c6 0x1bf20afc4470c11 0x22c04f815f0276) (w 0x1fb409682f50256 0x3c01780ab000e 0xbc35a80ab0012 0xaec0c484f28117))) (q (q (w 0xbd4223812b091e 0xbc055812d001e 0x1e82007c08b0936 0x12c1a0408b8a26) (w 0x1f1c3aa81b2813f 0x22204fc09f0157 0x1d6c3f8813b947a 0xa5c4bd8449013e)) (q (w 0x250400784a10206 0x60e101865e82bf 0x2414b897b0096 0x40c0af8787026a) (w 0xcca0afc00f0942 0xd6c1af847707c6 0x6262508872830b 0x13a426185cf02e1)))) (q (q (q (w 0x10520b8c2d505b6 0xbcc16080b90c86 0xf2c51084cb07a6 0x5c42e5830c8367) (w 0x6240af42018336 0xdd414d4189801e 0x2bb41ab843d0582 0x144c1ef836906d6)) (q (w 0x28841a786a30cae 0x2aa431e82058796 0xff40ea8395021a 0x1a8c1ef8aed0bee) (w 0x2244bd41d5869e 0x1b540ea803d00b6 0xf7c576875106da 0x1e043c5834f0d46))) (q (q (w 0xbc33180630312 0x6260af800f0942 0x40c0af863f1149 0x2a44f1415f8312) (w 0x14d42264189871a 0x107405c84170b1e 0xf7c0eac38507a6 0x84655c84b100c6)) (q (w 0x66c10180fd03b1 0x1f1c3aa87cd0bc2 0x8444bd83630762 0x57c007802f096a) (w 0x19c427242118892 0x1594391824d08a2 0xf4c2fb80b90176 0x1fdc55c8491069e)))))) (q (q (q (q (q (w 0x1d6c081813a849b 0x9342c0413b8fe2 0x1124108813b12f6 0x60a108c00f005e) (w 0x4d41de897b147a 0x3c0818211114a 0x38410a41839282 0xdb431f86d681c3)) (q (w 0x10740ea81b28423 0x80c0b841b3870a 0x5c61d885e10ec2 0x7561d885e10401) (w 0x754100c15503cd 0x6cc4bd81710336 0x17840498aed0422 0xd3c1d880e10d46))) (q (q (w 0x12d40c4806307be 0x57c0c1802f001e 0x1fec12683e682bf 0x17842b2826b04de) (w 0x1fc41a783b10bee 0x57c3fb87a10eb6 0x1294017800f096a 0x60c227815f8306)) (q (w 0x3861ef80e08307 0x57e0af81830f15 0x222019c0330429 0x40c3d187531826) (w 0x7440f584428307 0x15fc0af41898226 0x12c2f587d08367 0x44c10181d083ab)))) (q (q (q (w 0x25ec0c181b303aa 0x17dc2ce85e1052e 0x12841a783cb0762 0x24442b241d1801e) (w 0x8461a785f7088e 0xf44748091054d 0x2e420b895b0a6a 0x9360c083d31572)) (q (w 0x25ec0c181d50681 0x3c0d98211049a 0x74601781d102be 0xa8a0eacc130725) (w 0xe4c083804b045e 0xec42f0810303aa 0x5b445b8b5483ab 0x128414b897b03aa))) (q (q (w 0x171a108c1d1001e 0xe8421d81970c56 0x160c2ed83ff14d6 0x1b44371849104de) (w 0x2ae437680190dae 0x4407183fd077a 0x54a00cc959130a 0x1eb427c82030542)) (q (w 0xd3c35786890f52 0xfb408280b6832f 0x18c45087791002 0x17841e5859d000e) (w 0x111c0ea81550762 0x2de10181030022 0x2dc02581e508c5 0x7540cb8959130a))))) (q (q (q (w 0x4c423f801912f6 0xbc10881030afe 0x2de00781d102be 0x5b405b84911829) (w 0x4c400c897b03aa 0x744108857f08fe 0x3c081802f02be 0xd3c2fb85648033)) (q (w 0x2ecc00c402f9222 0x2de25f87968033 0x1e020aac14d081d 0x1fc2b941978032) (w 0x7dc206878d0ea2 0x167448887170176 0x7e41d8859f0796 0x3c0d98793032e))) (w 0x7c01902be 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220454363217930),(3,1761313),(4,1490977),(6,1135030262003892257),(7,127006075519007),(8,86871888511009),(12,127006076755999),(13,1035951070201561121),(14,824251651280019604),(15,409868250168680467),(17,68009715026031669142495374),(18,569520125517668801050474438678),(21,777458384895057663468281143342),(23,9298199446930400182304),(24,1491103),(25,15089702383366273490966),(26,6899870500373311791134),(28,7859263322892843270289),(32,557135586452563194090606772240),(33,927841588460380175),(34,927828394320977935),(40,3689727158896883499042),(43,788217356233130129),(44,8302021239699286474866),(49,1753174),(51,981902930159788147),(53,87971601793177),(54,70730425516595134570651674),(55,13208386729563971575887),(56,121504424419388),(57,7637744776267170939016),(59,1360113478899384334),(60,319901650547053193038266141966711441023002),(61,995415378846400626),(65,130870426281325365985378346),(66,2312449737668424247267662166745110),(68,3689560502618242146318),(69,106393737105152503318003744),(70,968387732626915470),(71,116560246309013),(74,387328261195186186),(77,86871888756769),(79,62263922898171958296576031),(82,128657893703713),(83,10551947481160811274251),(85,510066056381910257356547293215),(87,76170628589376002774237217),(88,1013430323218956363),(89,65289926773522866186215450),(91,1135007169373888572),(95,30226687666096082428461072),(101,2332729674414459505956166010355734),(102,1135007165615308832),(103,10551893420373096783894),(104,27202970916779489044348938),(106,14564114547),(112,8080110801279542091798),(114,940939006552489656765099810845),(115,15101255832),(116,513465336524578834),(117,170160126987890314719705529670749372284959),(118,675618018558533671),(119,7342497225312352008643822783447050),(121,5801323809674264364125649811922976),(122,102815948431406),(123,842268248410013742),(124,544759209075239204665674637457),(126,6125540270296214944489640691056674),(127,6936818041063652671602),(128,544750443698991235197847158899),(132,100617260679191),(134,450413294688542754),(136,981902929555538035),(137,1288047087694594062),(138,1288047087694561294),(139,1288046537603203086),(140,12281339943),(141,986405979695562867),(142,129207314800655),(143,108207347285611608764243998),(144,931034281038624805823571484751),(145,4575283480920179703842),(146,563013182521401386),(151,15975704552955713871886),(153,517963990832963606),(156,47834259308566),(157,8265069139324829958175),(167,15503999022),(169,14021182889408856555568),(170,1013430876867109017),(172,513438397348593674),(173,1612415116274950179),(174,63140865385740396145041890028911296540),(176,1842027226464641058),(177,747791954688919371876713881617),(178,9335061429124296605724),(179,581899828179271868755894747196),(180,8670960626972396986483),(181,12081004712),(183,19730382887),(184,4746346321374117394547939966443538),(186,96768768680078),(189,32038231518424479794610186),(190,1058472919314014322),(193,7600896259788017762335),(194,123323420671525002857275424),(195,1058448727105191982),(196,6491118875394148622348106070220814),(197,1058448729051586727),(198,1040455771018895529),(199,940945655644357915189939929122),(201,14228750536),(202,1053956124741918895),(204,119311441690777),(206,3689560502618242146321),(207,37480906729628053904482336),(208,2140029502325308669962),(209,113261980016718),(210,38219726728866967743960222044709830688),(211,32702370422052108453716446717818917153159797424138),(212,1058442131310518414),(213,87421510402193),(215,120407261962397),(216,1666451723256750181),(221,1053944578527313966),(222,7708226811039760758973440211877922),(223,2028481148540296019733353320390682),(226,1020100374992774985571289522205),(227,123709622419609),(228,14430101649),(229,123159664853081),(230,8744810645413869043827),(233,2332724721747608004249684594130975),(235,1135036313881780394),(236,4026916896),(237,981886983817388059),(239,7785472088),(241,3288653839),(243,166029410254886),(244,1360113478899417102),(245,166029410197518),(246,175925887369248),(247,9298140877039728263200),(249,96218677321873),(251,1414162721943052317),(252,15100985501),(255,139100703948858),(256,166029410254883),(258,4198810400407996421844257697169436),(259,792311850465002682343258988554),(265,8043618185734217007118),(266,17594266632214),(267,7600576525655756505119),(270,139103053611165),(271,168232929878034),(272,927827290380279867),(273,100617462112370),(274,102816485367922),(275,102816619585650),(276,517972787999858726),(277,100067639189619),(278,1013430327178428573),(281,981863889644036125),(282,8265123232001669980187),(283,109415424415380112696762410),(284,50583642456090),(295,503678055741790088286143465109240276279323),(296,118209782366238),(297,94907429095759373452927002),(299,1139531116342476954),(301,37783175096029308653264927),(302,851283145722814619),(312,14020088509751536082989),(314,119311374639219),(320,9334903784442890092658),(322,76472675473257231524511897),(323,76472675437228434505547921),(324,156547503022194906266844687028741944328210),(325,1135011021960085660),(326,8043708210992822616093),(327,8523413677836461826094),(329,409860003831472142),(330,68006320514335243818508319),(332,129207717257391),(333,1540279456911474758),(334,1695819),(339,17594266599438),(340,7140032137025494920522509767147551),(341,6714970653592272502815),(342,113261911859232),(343,522480784801194034),(344,1805998431794724936),(345,11142657605643811348494),(346,6125552650302509554137453614694434),(347,1013430326775996573),(348,13873563895874768879689),(350,842273747646120104),(351,57491443542417545648572998807860822034),(357,38882231319009446819972175616475807759),(358,2609500284230885975495114884946583892867530784),(359,14362091609),(360,14228717645),(362,2176931999320511864846),(363,38884340726760634606231740204024332319),(364,9298212975317508284491),(365,4026925088),(368,2028456387322359838346022978994186),(372,986406526230118514),(373,120404174446681),(374,68722631114781),(375,120410953138290),(376,318540519233615691054014703469718740926495),(378,1277980),(379,9298140900133566546010),(387,32946549349753919444893706),(388,12175328513094859710474),(390,2170465433431975833848122089660434),(393,584378731273543600310540943520),(394,3689569516964456579082),(395,76472638732920062094139546),(398,916151799441246122774821748752),(400,1058466323385409711),(403,481917599077490714),(405,5111746641952959591896167779786782),(406,68722698223645),(407,557135583832747193117473775647),(408,69519949801193040289398816),(410,1558296054712582170),(411,76170591758938244030660638),(412,170160293181962034983775773326484263157778),(414,87971601776785),(415,113811735838895),(418,30226060341667594296885279),(419,856757880895007686586643243027),(420,9335038905074752634913),(421,6751778579393078878234),(422,416),(423,413),(425,85772108693537),(434,7627032796418196312198499233620047),(446,3689704624953277808671),(447,1017933926738837618),(448,1134992876326101023),(449,12470512451469814947858),(450,53332488683552),(451,1139531116678127770),(452,968391028141899890),(453,120410819158130),(454,120410953375858),(455,517964540790104090),(456,117661972979827),(459,563003285842886688),(462,196819494387782),(463,1824007879146070043),(465,68727262249064),(467,1558296054712647754),(468,124259109585010),(470,175925887361056),(471,127007486033936),(472,432),(473,1751932692922097691),(474,8080516178031825715357),(475,8634116660276856479886),(477,420),(479,1013423726350508177),(480,124258907758706),(481,1540279456911376406),(482,1540279456911474710),(483,1540278906820018198),(484,1558295504352788506),(485,428),(486,103371201042077302919839766),(490,24696889392),(494,424),(500,123155973898273),(501,68723436412945),(503,304928561382861052477754729990625585004575),(506,8265118743802991468743),(507,1135031365609906290),(513,307042076882518952194691522594),(515,1824012830639841356),(516,218255339962378),(520,871577495398850334566730121248),(528,1139534415481421978),(530,224852409729034),(536,14942425704640249831496),(537,15052993577442286829597),(538,1012721393541430119660534218762),(542,307039356319764441765379637276),(548,123159128260666),(549,1058472920455176306),(555,481918149437284378),(556,10551803340134145040398),(557,1558295504352813130),(558,1135020366264647741),(559,127005405601937),(560,1787984033285242952),(564,1747451636638908488),(565,123155906789409),(566,1072104436920664117441204715567),(567,10201727025),(570,8634062632476034154611),(571,1837523629186318408),(572,202317388120111),(573,213857293451274),(574,321),(576,23575750736072334194630666),(577,4612136428972492152866),(578,1017933376915914866),(579,216056316706826),(580,109412398879115155631464527),(581,114852564999818744089247778),(582,247617025508246573941046968348),(586,194620672491619),(587,194621209362531),(588,194621209395299),(589,129208120270962),(590,15705358563),(591,15436898419),(592,15705333875),(593,563009882442760226),(594,123159195344929),(598,4243215057748501389391),(599,450384154610253834),(601,63779392733266),(603,517967839459205205),(606,10469253151),(607,68727195131964),(608,113643639252271055808135202),(610,68727195009084),(611,53801811172330366824841242),(614,16980230288),(616,15053106169082507141192),(620,1711436585662644273),(622,981871589849776161),(626,58830449360938),(628,14942074387581001416719),(632,517972787932512298),(640,1695895),(643,1010262439420710375717817466898),(644,14430052505),(646,8634112156672665083962),(648,100616052662417),(649,1585320401323089952),(650,26391433527334),(653,68725651234848),(654,53332421484570),(656,37480906729628053904490528),(661,63779392602162),(663,14429905071),(664,747746615026334872448526532642),(665,16443400371),(666,124808731189362),(667,134155586912370),(668,134155586650226),(669,134154512908402),(670,563003285641101341),(671,7708226811039170391098339837313058),(675,1072086298937728802744458010638),(677,113652751979875015265550420),(678,139104664330354),(680,32438948806682),(682,3383355),(686,355810211233259546),(690,1441278886632980512),(694,68723436568618),(696,70730646877534465519370282),(699,463919145969901590),(701,32438814507037),(702,30226687643573136355033104),(705,68727262240828),(706,1032479775902142136430881038362),(707,224307083640911),(709,486447589735653418),(710,213311967035426),(711,66194370657973198062354454),(712,623987673857896909578877263898),(714,224856839127074),(715,95667175784480),(716,3449191),(717,3481969),(718,3514655),(719,3547451),(720,65894353303266140340469810),(722,1058466322848276625),(723,3318031),(724,7870515857365382719099762496520224),(725,113811266068646),(726,9298167921727169224736),(727,11409670193),(728,32989308665882),(729,23576820701280601104318479),(733,3547423),(734,158886141460514),(735,216060746104866),(736,118211594543287),(737,37782621648672199597858850),(739,222108060057634),(740,481918149437308975),(744,3689610048812018393098),(747,563013181917323351),(748,8670987648569691291822),(749,68726658138172),(750,1139544861982818365),(751,3481903),(752,3547439),(753,513465336524537874),(756,8634004068082115108906),(757,68723436544032),(758,14430101550),(759,1035907085977788447),(760,270248416054075421),(761,86871620321313),(762,1819509228327788578),(764,100065222295584),(765,990912328974418034),(767,14315236406130836258848),(768,3547457),(770,13893181585),(771,3219787),(773,3252597),(774,123708950913169),(775,13355924648407215857675),(776,3285347),(783,111829881547431942942285874),(784,8338910223695779127410),(785,463918595677175822),(786,127005875159086),(787,3514703),(794,8080646800015688802418),(796,32989308600346),(798,53330273763357),(800,15503843374),(802,14429651040),(803,3514715),(804,30224879682485735448002575),(808,1058470170803519662),(810,139098824900638),(813,104576695564619044209549341),(814,1135031365140103282),(821,1441220603389673501),(825,129207783759947),(827,1013396781671079966),(830,3481963),(831,15503843487),(835,846820508149126327687409426454),(839,1058472916629209118),(840,113810192195737),(844,3449203),(845,409860003831472150),(851,55010736960401652706435098),(853,202317388111920),(857,1630391),(858,15772377295),(862,1695927),(863,1013410532143865998),(865,747786512751789650465547075598),(867,202317388111933),(868,100616052662414),(890,1630431714076123171),(902,11585118278274758623263),(908,12765556771658379026443),(916,13208904686951492796474),(917,4612167953621134778447),(921,118761685901495),(933,1017933926604423282),(935,102816485294234),(950,12618523262569463603279),(952,1139531114798792861),(954,6973711533054597242971),(955,12214992993),(963,1008919576832491553),(970,1139534964968824946),(974,1008923976758140986),(981,986407080079966322),(999,8117553798412569755763),(1001,886435798775263908915116195919),(1006,1053965468711075873),(1007,12550856818),(1008,128656685744225),(1020,76170997623370208167714931),(1035,1099002568590942322),(1037,13429788191944845393964),(1041,196819561537571),(1043,846779546565165170),(1044,1013412731167154326),(1046,11806735941475158581280),(1048,76170997447705630625464474),(1050,284756435391235138336973930506),(1054,14497276111),(1055,224856839168034),(1057,1053962173465305230),(1058,7383589410300383433029353218596896),(1059,15975704609030874193934),(1062,102816619479154),(1063,206715971493976),(1064,8486484160886587252763),(1067,968376736504078491),(1069,13825917025),(1071,100616052662425),(1072,86871083065374),(1074,3481959),(1077,12765664862997775466522),(1083,14430101646),(1084,1695946),(1085,1139534963089514610),(1086,129758144512043),(1090,102816619348082),(1091,12282355862),(1093,355810211233259542),(1094,247615514018881117783834509330),(1096,13892116495),(1097,12282380311),(1098,100617260548135),(1099,16980033632),(1100,1008919576832647201),(1104,11142315338119512449038),(1106,123155906691105),(1107,1135000575055970365),(1108,1013406134097330321),(1110,12282150951),(1111,1058456975590146147),(1112,247615514129579597174357114890),(1117,113262181089338),(1118,3514721),(1125,1013430876934185105),(1126,1058449279075868826),(1127,103367400792108542871592982),(1128,1139531116141191322),(1130,123159128031262),(1131,842273747041992818),(1132,138553499172988),(1134,10671570977),(1135,981886985562218523),(1142,123159665098841),(1143,3416445),(1146,1135006073687965820),(1150,134702389682291),(1153,13825917072),(1155,792721505616273550),(1156,14698537165),(1159,8486484121853924925523),(1160,138550948626493),(1161,7505070978810781986970028349177906),(1162,1035930179346415677),(1163,14430101519),(1165,196819494158374),(1167,70730646661362233630933022),(1168,8634112177563386011744),(1169,1135011021960126620),(1172,8486340030308973068315),(1173,927841589400035343),(1175,842273197286178931),(1180,7933032288087505485960),(1182,842273747377660018),(1183,123707340349585),(1184,15034073270),(1187,7453326878972924764206),(1188,104576031409769848825667615),(1191,1134993975368638494),(1193,100615380688935),(1194,13892903054),(1195,1666400589322010674),(1196,3408030),(1199,13892968618),(1200,113260301656094),(1205,8043708259925788049435),(1206,129207314800782),(1209,129204025663563),(1210,15034073232),(1211,824254950418817166),(1212,109415424419900207481585771),(1213,1425454),(1215,1612351895698726950),(1217,96218677321870),(1218,3416427),(1219,96218006151321),(1220,1490974),(1221,11812593834),(1223,32039412254177977467813903),(1224,1135020363647705166),(1225,1058466323049865370),(1226,1711436585058926652),(1227,113262180704314),(1228,972895730905194646),(1229,68723436552224),(1231,118211594346646),(1234,103371201177185291808202822),(1238,113811735707807),(1239,109413152407694),(1244,8043708259925788205083),(1251,129207314800838),(1252,1058448728716075162),(1253,59485062437019639940397353020015870024),(1255,15503646873),(1258,8634067138824709456076),(1259,1842040973782655010),(1262,1139531115805499549),(1273,12214829152),(1276,113812742463647),(1277,123155906756641),(1279,111230473617488214889988126),(1280,3506223),(1282,1008926173902356513),(1285,8670987648019868377263),(1288,15772278989),(1289,1842027227269840925),(1290,12281339927),(1291,1499314),(1292,2028466291749552967052931537059858),(1295,1062978719843836079),(1296,3514711),(1299,1711436585663029340),(1300,1630414673927823458),(1303,54428778512394),(1307,86871082672158),(1310,8265069173412978876431),(1313,12618036865563303231567),(1314,100615985537169),(1316,130305953980587),(1318,12765561280205473407007),(1321,8670956105225994879034),(1323,972895730301067417),(1325,1040428282691272873),(1326,103371644007166285533864018),(1327,118209782145054),(1329,87971601793169),(1330,1053968768856645731),(1332,7564079388915934544008),(1333,1630361895557636173),(1339,138554908508349),(1345,1013430875927609497),(1350,104576326557677776622018591),(1352,1135033557250302054),(1358,15503646870),(1359,15503646879),(1360,12618090908207934595091),(1372,127008761110703),(1384,118760611717268),(1388,9335115471769533120691),(1390,13893181582),(1392,113810125045910),(1393,10671562897),(1394,13893156879),(1398,25233760344),(1407,86871082917918),(1408,100617260753049),(1412,118209782366383),(1414,1139539913509134509),(1415,1139539913509036205),(1417,1013397337601654926),(1418,102264245854266),(1419,113260167438364),(1420,119860592648282),(1423,1053962723422486682),(1431,6494015110253986848910),(1436,1053929182612791326),(1437,96768768680081),(1438,202317388111919),(1441,12765628834750780792858),(1442,990912328639144093),(1443,13355929156955920621615),(1448,9298194954321929101383),(1450,127008760987814),(1451,138553901154409),(1452,113812742463633),(1455,450385254457597986),(1456,12282355871),(1460,100617260679327),(1463,118209782366361),(1470,138552290705532),(1484,113811198918822),(1489,1135036313881682090),(1491,120410617364555),(1492,127005875388591),(1496,14429905062),(1498,1040418382992457758),(1506,1053941280395296874),(1507,927840490828922958),(1509,8265123242997524987979),(1510,1053944579600277547),(1513,1008905284121591904),(1514,1035926881885814886),(1517,100949106358957323512569887),(1522,777516413555760094553181634604),(1523,12765628834200420605963),(1533,1855551773738500145),(1537,1135036313881764015),(1544,708177872841491411418101317646),(1545,7600896314764337471503),(1552,981883686357368922),(1553,1135035762783133774),(1556,126457662455905),(1560,9298140900131283918875),(1572,13825671312),(1576,128652524994639),(1577,9298212923639857995875),(1587,1139531116342124698),(1593,4206308036809350012946),(1595,109412029908202684592807978),(1599,1013397337870090382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a420c84971451 0xce10a80330172 0x3e00c8009001d 0x21aa00cc06d0fc5) (w 0x25ea036c7e31796 0x9b42f8415f910e 0x6ce0fe82da832f 0x2e405d824f0e45)) (q (w 0x1d4c3d183ee83a3 0x11240e481d58f42 0x1e843cf836d0dae 0x84608189b88393) (w 0x2ae108855d0155 0x2c641b1875503a5 0x1a6403181b107be 0x14bc4a042118776))) (q (q (w 0x8be055897b0422 0xde452182c9057d 0x14bc3c5424d8126 0x1a6c4bd824d00c6) (w 0x1fc43fa87c501e6 0x40c11787e30eb6 0xf2c3238a210b3a 0x24c14440f3801e)) (q (w 0x93643b8062845f 0x434546863d0879 0x133c2a282f91046 0x694427887906d6) (w 0x6c41ef85130646 0x1a8c32b806700c6 0x16641e58647069e 0x43619d83bb0d32)))) (q (q (q (w 0x149429182b91395 0x29341e48551083e 0xd3c3518029004e 0xeec2cc83cb0c8e) (w 0x168c3038308834b 0x13e240804f003e 0x13c0ec84031679 0x14741b6822f034a)) (q (w 0x237c26782930d36 0x1e443c687510f12 0x13e007834f0d12 0x3241d987e50b19) (w 0x3c086804e834b 0x22b448d404f8676 0xeec2cc808d0582 0xc7c4c7408d807a))) (q (q (w 0x4361c78a8d0126 0x434031808d0f15 0x1fd4149869b0122 0x13c3f182350eb6) (w 0xf2c32380f30676 0x72426b8561001e 0xdb42d286d6809f 0x13c24f89970bb2)) (q (w 0x13c35a8217001e 0x4e4087862281e7 0x319c20c837105f2 0x2e405d872308a2) (w 0xd7440d410d8592 0x11ec355826b0d02 0x24402481e304a6 0x5b408682150226))))) (q (q (q (q (w 0x18c1648aa11236 0x1d6c26b85610a5e 0x1e842aa86890fea 0x16641e58a210b3a) (w 0x1f141d8859f0776 0x13c09d897b0f16 0x13c35a800f01e6 0x25ec0558448809f)) (q (w 0x2ae42d82110a5e 0xbc2079c1d50f3d 0x124c0798b4709fa 0x6c416682cf05ae) (w 0x654033897b00c6 0x25644c283bb0d32 0xcec007804f0206 0x22441ce40678156))) (q (q (w 0x1e44532821301e7 0x19c1dd85990206 0x19e007804f0156 0x7c23d837708d1) (w 0x183c4a482c514d6 0x191c3e280191796 0x1d6c3fb87e30796 0xa4c1608ae50fe2)) (q (w 0x8d43d087f5073a 0x166403389210fc6 0x40c4ac89850776 0x25ea00cc00f009e) (w 0x151421e40678a5e 0x30a4576884f01c6 0xf7c06d832306d6 0x14bc03184750a26)))) (q (q (q (w 0x40c224809f12f6 0xd3c35186570ac2 0x641fe800f009e 0xc1c272409f90b6) (w 0x25fc0ec804703ca 0x1e9c2868089167a 0x1a243d187530f52 0x3c1dd8599069e)) (q (w 0x1ff43af82b48157 0x86c2a840db901a 0x1a141d9847b108a 0x208c25485950b1a) (w 0x11c06d84cf167a 0x80c13582d506d2 0x6544bd80ab03b2 0x16641a786890bee))) (q (q (w 0x3c1d885e10776 0x932055c33b07fa 0x11c18341c9807a 0x22459e81d589ca) (w 0x2d644bd8bcd03b2 0x1b54532839d0582 0xcec34487930f1a 0x133c411834f06da)) (q (w 0x3c1dd85990f22 0xff4027809f0156 0xd0c3e2409f8032 0x66c0ea81d88157) (w 0x6ec1a78689167a 0x5b401e80ab0676 0x7441ce897f0226 0x1fdc3d0875b0fea)))))) (q (q (q (q (q (w 0x641fe809f1242 0x16742cc8699130a 0x13c1e583bb12b2 0x72200cc00f0206) (w 0x1fbc4048c110552 0x16741a786570206 0xf940de404f8796 0x77c34486af07c6)) (q (w 0x1eb43d38543069e 0x176204fc7a30ea6 0x1f4402787f90642 0x266a027c49f06c6) (w 0x150c137834f17f6 0x64007809f009e 0x2ae5b78062809f 0xac26087030432))) (q (q (w 0x1e2c351859f0736 0xd3c1d8899b098a 0x77c267826f0746 0x1fd43fd85ad0a86) (w 0x13c3d0875b0fe2 0x13e00c800f09ae 0x25ea0ddc4af0619 0x27400a41c9832a)) (q (w 0x1f443878055002e 0x5b4160879706c6 0xdb44bf839d0dda 0x166440888150926) (w 0x150c26c41d18776 0x1abc0e8826f1336 0x64007809f069e 0xe64028409f809e)))) (q (q (q (w 0x131415c827114d6 0x1a8c3578599130a 0xeec4ac826f0966 0x1fd43fd85430aaa) (w 0x1fdc3d0875b0fe2 0x64027809f1242 0x48a00cc00f0206 0x13e14f86ab0386)) (q (w 0x1c2204fc57f0031 0x48e38286f3009e 0x6dc013821b02f5 0x11640fb815703c2) (w 0x167c1e5859d032e 0x1a24027417b8762 0x20244088197869e 0x25ea0e8c4d70eca))) (q (q (w 0x7643cb81d58532 0x27c007801903a2 0x15740b1836e83a3 0xecc27d82e502de) (w 0x1634355862d0b9a 0x1a2414f85950b7e 0x20241d885e1069e 0x1eb413588150eca)) (q (w 0x2054249839d12fe 0x58e1dd85991022 0xb6c0ec820916bd 0x74440a897f02c6) (w 0x27c40888090eca 0x11fc00783bb0b32 0x254c4ab409f8032 0xf4416083711236))))) (q (q (q (q (w 0x101c03180a114ae 0x1be428185050b8e 0x166434c83a30f02 0x77c1dd84cf07ae) (w 0x150c3d187530f4e 0x171c203806282c7 0x1bcc38480e7109e 0x86420380aa81cf)) (q (w 0x14642e3802b0abe 0x12a4137875f0bd6 0x130405541d18382 0xac411839b0432) (w 0x7442f584cf109e 0x1a8c0bd82f503f2 0xec42cf83bb0b32 0x159c26283290952))) (q (q (w 0x150c137834f0d5e 0x70407384f91336 0x1abc2b384a90652 0xd3c4cd84c50d46) (w 0x640b1826f0a86 0x105a00cc09f001e 0x14a41b8824b00e2 0xeec34c85430966)) (q (w 0xe640ae40718172 0x32405d824b098a 0x1e6c3998780813f 0x14841eb879d06c6) (w 0x643d387a308fe 0x2ae61881ff001e 0x11a41c4850905a1 0xf943808063013a)))) (q (q (q (w 0xecc29083df07c6 0x1fa446f87e50eb2 0x13c0ec40e78192 0x8d20bdc97b02c7) (w 0x30c405580e70afe 0x265a055c019001e 0x1e743d58387062e 0x1e8c23f852107ae)) (q (w 0x1eb43d381ff0f5a 0x1c8a073c019001e 0x5920e0c42118ce 0x18d438e4165888a) (w 0x10741c2836307ae 0xe342fd8c6704ae 0x25ec443833083a3 0x163c048810f0312))) (q (q (w 0x74403183df15da 0xd3c35185f70176 0xec42f083cb0b3a 0x6405580b901ce) (w 0x1af43e241d1801e 0x3c2bf87f5021a 0x70400c838d00c6 0x1e2a0e0c0b90176)) (q (w 0x7440e0871703f2 0x2ac05c80e70176 0x204417585208383 0x43c04241d19012) (w 0x2a0c0c941e18c46 0x5340f087d10616 0xe2c17c80630e1e 0x111c20b84190bf6))))))) (q (q (q (q (q (q (w 0x1d9439781d10ff6 0x39c05d81c11022 0x6400780ab07fa 0xd8c0ff40ab8172) (w 0x70605482e881cf 0x39e3d680e70f35 0x7fc29083d70e65 0x1eb43d387a301ce)) (q (w 0x18c0cf81fe81cf 0x1e9c3d180e703a3 0x3c00c87810f5a 0x9ac03f81ba81cf) (w 0x66c22b8327008e 0x1f343e387550226 0xf2c10a855d0b3a 0x78e2bf87f48377))) (q (q (w 0x13a01fc03f040d 0xeb43e587c70eaa 0xd3c34485f70aba 0x85404884d702be) (w 0xb240b7891a83cb 0x7940dd815e82df 0x39c00782150122 0x216c44b41bb8156)) (q (w 0x16c20ddc1bb03ef 0x14dc10c84e70bba 0x64c1b8854d0a76 0xd5c16082d30536) (w 0x144c20e8a1110f2 0x195c43b806307be 0x7fe1e58a21069e 0xf2c2ce89170225)))) (q (q (q (w 0xc9c2908170840f 0x24c1ef821915da 0x25ec1038063090a 0x8540ff849d032a) (w 0x44c01e834f0d46 0x39c0dd83cb0b3a 0x5c6055800f0032 0x15fc048808d0fe9)) (q (w 0x846111823e83ff 0x5ec0d4897702d5 0x1fc401f86e10422 0x1a242fb87f50eb6) (w 0x15fc26b803d069e 0x7fc03180930122 0x8541e5859d0226 0xc9c13585e282f7))) (q (q (w 0x1fc40ca897b03b2 0x85403180930fee 0xb2c2548b3c8353 0x764101826b01b6) (w 0x5ec2bf81a881b7 0x1674089817103fe 0x6400783cb042a 0x5c60dd80ab01ce)) (q (w 0x5ee05582070375 0x6a603183df0661 0x3c0b8801902f6 0x18ca0b8c17113e6) (w 0x19a0bdc383084a 0x1fbc149808d0b22 0x39c40882150122 0x6ee0b8800f0156))))) (q (q (q (q (w 0x12424385cd02dd 0x20443b285910fa2 0x18e40c885ae82df 0x5bc011891105b6) (w 0xfc3fd86ed02a2 0x18c3878093033e 0x1d9440480190376 0x39c3f78293007a)) (q (w 0xeec2cc834f0bee 0x3c0b88811042a 0xfe0b887970156 0x2440818c1302bd) (w 0x5be1c685c081cf 0x167408980e703a2 0x1eb43d383cb042a 0xfc055800f0f46))) (q (q (w 0xe344cf40e78032 0x161a0b8c2150122 0x6ee090842507b6 0xbac6148aed0a41) (w 0x6ea0e8c34f0d46 0x1f143fa875b0092 0x12740e8857f0fe2 0x28841a786a303ca)) (q (w 0x24c1e5859d0226 0x6ee10a817100c6 0x4740ca80db12f5 0x5c403180930376) (w 0x1a242ce85e10226 0xd3c1e583b1042a 0x864009824081b7 0x25b41ab8815064e)))) (q (q (q (w 0x221c4bd804b0fa2 0x16740488113007a 0x39c06d83cb042a 0xfc0558019001e) (w 0x1e340cf88968027 0xfc17780630f22 0x1e5c00780130032 0x10940c240138026)) (q (w 0x8d40c181d4807f 0x31c0618657007e 0x1e8c3a9879f069e 0x55411a40ab8676) (w 0xd3c32b803f0e02 0x31406087590fca 0xcec03d80ab0192 0xf5c1cb407b83b6))) (q (q (w 0x2240ea40ab8e66 0x1e7c0558235122e 0x1ec4b587a30ea6 0x25408a40ab8206) (w 0x16741dc8877007a 0x31406087590796 0x1ec4b580ab0192 0x2440af407b8206)) (q (w 0x25ea055c2150aba 0x9bc1a5405380a6 0x4c03d80aa81b7 0x81c3cd40ab8032) (w 0x1ec05580db00f6 0x25203dc0190026 0x18e43a8807f004e 0x44c3c0826f0b62)))))) (q (q (q (q (q (w 0xf2c2ce88df042a 0x1ee00983b900f6 0x1e9c16483650e51 0x28841a786a30f46) (w 0x18c1dd85990796 0xd140ac802a8157 0x314060899b0fca 0x56c055826f0192)) (q (w 0x1664031801909ae 0x1ec1d8859f0776 0x25ea055c013001e 0x1d4c3d182990c92) (w 0x1e8c1cf85c681cf 0x9dc16d41158ea6 0x1e7c08a811d8412 0x55619f897a822b))) (q (q (w 0x5664cd81fd01d6 0x53417b80550045 0x1f943808159046a 0x25ac08a80c90eb2) (w 0x18c08181db0156 0x4c2b0801900f6 0x2ae2ae81d48047 0x1e7c208811d01cd)) (q (w 0x1674089834f0cae 0x18c10a80930796 0x4c03d802301b6 0x18e40498c728047) (w 0x237c3c682150b62 0x8c3c0826f019a 0x158400c807b00c6 0x8242e840238026)))) (q (q (q (w 0x60c27c86ab0b16 0x1ea43d387a30676 0x1e7c063834f0d12 0x25ec4bc86d680f7) (w 0x1aac59e81fd0416 0x40c03d896b09f2 0xd3c34487a90f4e 0xf24213817a80f7)) (q (w 0x12417f8b43003e 0xf2c2ce81130c8e 0x334046879a819b 0x1ec10a81130122) (w 0xf2c4ac859d130a 0x1d4c3d3879f0f52 0x8c009800f0206 0x25ea03dc3b90032))) (q (q (w 0x1c040508887062a 0x3043ac87e51336 0x9bc1a580c9018a 0x161a03dc01300f6) (w 0x1e8c046c72b084a 0x33606180c70ea6 0x82c2e882370dad 0x2cf4355897b0412)) (q (w 0x31c066896b09f2 0x1e7c3d186890206 0x29c04640cd869e 0x722046c7530f46) (w 0x2343cd84f9167a 0x1ea406682150126 0x1a2403187a70f3e 0x2361e5859d069e))))) (q (q (q (q (w 0x1d644cd82090349 0x234137834b0192 0x40c03d8959130a 0x1ee0118013001e) (w 0x108c1cb83d70165 0x2ce03d8780811b 0x1e4c05988df0d4d 0x8e03d80230026)) (q (w 0x6544bd85f50a8d 0xb1c3cd89c70862 0xdc414d8a430582 0x163c20e810f082e) (w 0x1e8c3d0879d0116 0x195c1d887a70ea6 0x2e41a783cb1442 0x9e42d4407b80c6))) (q (q (w 0x106423d80d1083a 0x21417c802d00fa 0x1abc2fb83fd03c2 0x59a016c0b9069e) (w 0x1064223808b9222 0x183436b40b38622 0x6544bd819d0df2 0x1ec016879b0166)) (q (w 0x158405c81c100c6 0x1e8c00c80230026 0xb600787a70ea6 0x1ee0b78c1300cd) (w 0x1ad43cd8049007d 0x294a01fc7530f46 0x195c01f87a10156 0x18c049803d069e)))) (q (q (q (w 0xf2c2ce811300f6 0x17fa01fc2150206 0x11c274847b0bea 0x1b5c4bc879a808f) (w 0x7f441f80690b0e 0x133c1d186ab0a92 0x1ea4023897b09f2 0x1ec0318093007e)) (q (w 0x261401682150226 0xf2c4ac86890b3a 0x8c00c8013069e 0x1e9c3a987a30206) (w 0x2e40e0402d801e 0x21401287f4807f 0x961dd859902b6 0x15b40db85eb17c9))) (q (q (w 0x42e985e5043e 0x16644cd815b0812 0x9bc1d8859f0776 0x3ac0d1897a80d3) (w 0x1ee3e287c70eaa 0x17240af406980d2 0x24400085e5043e 0xeec2cc815b004a)) (q (w 0x1af403d806904de 0x18c06080c507fa 0x3a40154001807e 0x167404280cf0ffa) (w 0x56c1d8859f0796 0x159a012c3bb0b32 0xaa034c4ab0952 0xec42cf8025142a)))))))) (q (q (q (q (q (q (q (w 0x24a42238032804b 0x56c1fe8103010a 0x5aa015c3bb0b32 0x5cc111858d036a) (w 0x244121823f0766 0xd144bd80250056 0x266c06083fd02b6 0x25644c283bb0b32)) (q (w 0xd3c35780690206 0x3e40e3402584de 0x5341f586db091e 0xae38e86fd088e) (w 0x159c2b483290919 0xf1417383db0ab6 0x1d2c32e83710272 0xa9c01e896d093a))) (q (q (w 0xf2c51083fd0ac2 0xce1a786af00d2 0xcc087818902a9 0x11fc03480250056) (w 0x1abc2ce85e10002 0xf2c1d881fd0bee 0xfc031899b069e 0x6400780b90176)) (q (w 0x4c016826f0046 0x6dc03485e28003 0x16c431c86af00fe 0x9bc4cd834f042a) (w 0x4c00c802d0002 0xa6a012c7810003 0x10d41b884d105ca 0x163c20e810f082e)))) (q (q (q (w 0x7e43c588ed0a26 0x2ec06287170ea2 0x28842ce86570172 0xd3c35780690796) (w 0x9413782ef00c6 0x6400980230002 0x85403f8c728003 0x1a400085b10c72)) (q (w 0x9bc4cd834f0d5e 0x600c8013004a 0x4e0cc89990325 0x12b41648347057d) (w 0xf2c3238a210b3a 0xd5402d86508033 0x11ec3254023914a 0x175c25b821b087e))) (q (q (w 0x1fdc490861f17ce 0xc7c00c87870046 0x191c34c886b05f2 0x4b41e583bb071e) (w 0x1e84007801b093e 0x4d43f8875b0206 0x4003806306f2 0x4d40818a05046a)) (q (w 0x9bc0ae40238002 0xf6c42888cf0f3e 0x1a1c2bf8c3107c2 0x18c081810512d6) (w 0xd3c3578135025a 0x1a640d883cb1442 0x1e2012c0070776 0x2044406826f0a86))))) (q (q (q (q (w 0x1fa448781e31292 0x191c09a80630f4e 0x8c01280070796 0x6f2015c00f0002) (w 0x77c1f0802d87b6 0x15fc3f785430067 0x18c0ad802b0032 0x16641a786af0d12)) (q (w 0x1c1dd86990362 0xae00780010046 0x109c26784c10745 0x15fc1c789910fa2) (w 0xac3e187cb0eaa 0x1a8c0118063004a 0x3c0008007069e 0x1dc25c85d6804b))) (q (q (w 0x15fc1018c31052a 0x4ac020879f12f6 0x41c098800700c6 0x140c05f402b83b6) (w 0x9bc2a1856703be 0xac2bf8c31007f 0x4d4098806310a2 0x17841a786af0046)) (q (w 0xeec34c81b10762 0xcec0008007001e 0xa74435402b804a 0x1fa4197886a80f3) (w 0x18a03dc00700c6 0xf2c323800700f2 0x15fc01f87ee80f3 0xac03d80790f3e)))) (q (q (q (w 0x1a640d880250676 0xf2c1dd86af0c8e 0x3c0038063069e 0x8c00081350262) (w 0xcd44b9856a8047 0xae1f088b0804b 0x188c08580490aee 0xfe00380630792)) (q (w 0x100452183e11119 0xd1c2148427007e 0xf2c323859d1442 0x152a03cc00700c6) (w 0xcd41b982fb080e 0x191c1a786a30472 0x184434e86670796 0x101c2008a4280f7))) (q (q (w 0x199c03d8323007e 0x18c1e586471442 0xc8c01f407b800e 0x122a01fcb4305fe) (w 0x1ec137807906c2 0x133c1ce803f0932 0x1c03187c50592 0x1fc43ad8103140a)) (q (w 0x191c1a786af026a 0x2161dd85990796 0x182c23083e10a95 0xe64191843f0c9a) (w 0x133c055c3c9066a 0xe7402d88ae8167 0xbe41a883550582 0x4b400380630166)))))) (q (q (q (q (q (w 0x191c1a786a3026a 0x16e1dd85990796 0x2ce21f82b10c9d 0x191c1a786a30155) (w 0xf0442740ab8796 0x1fc43ad83710056 0xf841ed80b28057 0xe8416380b28177)) (q (w 0x8e405d884f0536 0x2ac17e83050056 0x18c02d849d0fee 0x4d43f888a5025a) (w 0xf2c510834f0d46 0x3c00d84cf000e 0x1aaa015c1030002 0x16e4278563054a))) (q (q (w 0x2ae02d83e10af9 0x962ed80250fb9 0x2ae21484270155 0x9bc31c8191004a) (w 0x191c042833b0056 0xf2c34486a30d5e 0x4c40038063069e 0x3c00d8a050046)) (q (w 0x8d43f881030f42 0x147a012c001026a 0x134c2af82a50ac6 0x10a4213853f07c2) (w 0x9bc3868219098e 0x1a2435186af0b3e 0x21441a783b11022 0x1ff43af87e903c6)))) (q (q (q (w 0x3c00380630f4e 0xae0008023026a 0xb243118405078d 0x1dc28284ae810b) (w 0x1044bd8203167a 0x15fc618808512d6 0x32406380c30f46 0x18c0958105020e)) (q (w 0x40c01180110262 0xd3c344802b004a 0xec42f083cb1442 0x69a020c001000e) (w 0x191c0ad803f0602 0xdec1dd85990796 0x1262042c00700c6 0xf2c323803f00f6))) (q (q (w 0x20241dd85991046 0x15fc3e88b51073a 0x16640038063099e 0x1614386403f8776) (w 0x21411c407b84de 0x2161e58647066a 0x2564042807b0f35 0xfc1d8859f0206)) (q (w 0x8c012802b0082 0x14fa03dc00f0002 0x16c3cd83e104de 0x1ec214842700f2) (w 0x1abc351868900c6 0x94020803f069e 0xac26788230046 0x400383bb0b32))))) (q (q (q (q (w 0x1b1c0344079801e 0xfc03c807b8952 0x1041a786af0d12 0x401180250056) (w 0xefc3874023801e 0x4c4095857f0dda 0xfe0118001004a 0xf2c323829d0669)) (q (w 0x4d409880630156 0x1c1a786a30d12 0x8c01f807b0676 0x1abc344802b0082) (w 0x16a011c001069e 0xd74241848d0736 0xd3c351868906c2 0xfc1df87c2807f))) (q (q (w 0x1374380857f0fde 0x8c3cf87590fca 0x40c09a812d0256 0x8e01580250002) (w 0x8428083d70169 0xdc45e98787078a 0xd241428287021a 0x1c031812b02ca)) (q (w 0x11ac4fd83cb1442 0x41405c8103114a 0x14a415c809e804b 0x150c35a89210966) (w 0x16641a786af0d46 0xfc3c383bb0d32 0x1d6c3f88025001a 0x4b409a83fd0036)))) (q (q (q (w 0x127429b402b8206 0x18140c940419326 0x10203cc8a50716 0xd3c35785690a82) (w 0x1e420b841d04de 0x1e1c05c89090056 0x1fc4012800d007e 0x4d41fe801b0eb6)) (q (w 0x20d2012c103025a 0x45c1e3804906ba 0x28842ce800700c6 0x104a015c3610796) (w 0x188c17c87cf0072 0x4ac01580910216 0x1fc43ad88a513f6 0xb2409a812d02ca))) (q (q (w 0x1c03181030036 0x199c26b84988073 0xd74534840713aa 0xf41b88413002e) (w 0x4ac08b8577078e 0x27ec1e58a210b3a 0xeec2cc839d114a 0x40c00380630592)) (q (w 0x109418184988083 0xf6c20385870cce 0x24c311835d0242 0x124401c80410216) (w 0x18c3e282c9073a 0xf2c510834f0d46 0x6c00383bb0b32 0x943f8875b0206))))))) (q (q (q (q (q (q (w 0x4b40b2800f0f42 0x960118001026a 0x9401cc4a50f15 0x409a8103001a) (w 0x21c2128506801b 0x167408b83c70092 0x4b401f40259442 0x1fc43ad81030036)) (q (w 0xe43c34041826a 0x40c3d0800d0082 0x401183fd026a 0x2c4311400d801e) (w 0x15fc40887d10702 0x18c00780b9020e 0xe60118001000e 0xac0b48091015d))) (q (q (w 0x2d44223806f102a 0x20243b287d10702 0x18c081857f1022 0x1c1dd85990046) (w 0x3401c800f0002 0xe61eb822c8057 0x2d441ce84910242 0x442bf88110fa2)) (q (w 0x18c09581030056 0x28841a786a30046 0x1c1dd85990796 0xae006800f0002) (w 0x159c0388505145d 0x1e9c13780c50182 0x3c1a786af0046 0x15da020c02b0a86)))) (q (q (q (w 0x1c031812b0072 0xf841ed815c8093 0x1f1c3cd81df04de 0x18c08280410092) (w 0xd3c35783fd026a 0x3409682f5000e 0xac2a180230002 0x13dc43e880c8083)) (q (w 0x9bc2b384bf0c72 0x127c1a786af0f4e 0x1040158543001e 0xb601681de8083) (w 0x1abc34487a306c2 0xeec2cc815b069e 0xfa024c00700c6 0x56c024826f00d2))) (q (q (w 0x1abc1fe813500c6 0x1c1dd8599069e 0x3c0118001025a 0x126020802b0a86) (w 0xe8c1f083db0945 0x1243aa84cf03be 0x1c03185430082 0xf12020c02b0002)) (q (w 0x41420b83710072 0x1c031812b0172 0xd0c0124049888e 0x16c41e5859d022e) (w 0x8fc3c8402584de 0x16c410c80250122 0x1d7c3e5826f0092 0x28841fe80630f4e))))) (q (q (q (q (w 0xbd400780070796 0x1040158001025a 0xf0a012c00d0046 0xf5c3b640398072) (w 0x188c17c822d0826 0x4ac16480390216 0xf2c510800700c6 0x285c3c24039888e)) (q (w 0x1e6c13785b10432 0xac01280490072 0x4b417a83cb1442 0x960118001001a) (w 0x1c244658909038d 0x4b417a84470bde 0x9bc02d89948057 0x71c37c870b0e1e))) (q (q (w 0x242411686b507ae 0xbd4012802b0afe 0x1a2435186af001a 0x4b4007812b069e) (w 0x151a000c0230002 0xd62006c5e103d6 0x23b4198400f935e 0x4e28080128047)) (q (w 0x25d2012c3df03dd 0x2e9c272402b95c6 0xeec34c852d06e2 0x1060d6897a8073) (w 0x25ea024c17f12f5 0x1744bd405b80c2 0x1860fa897a80bb 0x25ea034c1fb12f5)))) (q (q (q (w 0x7c44bd40718302 0x1ee0bb897a80f3 0x25ea042c20f12f5 0x260c4bd4087841a) (w 0x2ae4fc897a813f 0x25ea057ca5b12f5 0x262c4bd40b1930e 0x2fe0f9897a8177)) (q (w 0x25ea060ca0b12f5 0x2c244bd40c59602 0x3365b0897a8193 0x25ea039c07312f5) (w 0x5d44bd40cf9152 0x36e55c897a81a3 0x1b0a073cb9912f5 0x7742ec40e983ba))) (q (q (w 0x3e607f897a81d7 0x25ea07fc45f12f5 0x27244bd4103919a 0x43e50f897a821b) (w 0x25ea08acb0f12f5 0x15c4bd411784ba 0xd601a897a80af 0x25ea08ec1dd0b2d)) (q (w 0x24f44bd41219676 0x566601897a8263 0x25ea0adc83112f5 0x2ea44bd415d8b56) (w 0x59e4af897a82cb 0x25ea007c00f12f5 0x1c0314169876e 0x5c61c4801282df)))))) (q (q (q (q (q (w 0x2c20b9c13f0161 0x17ac3a640b1828e 0x5de00088d482eb 0x1bb20bdc143035d) (w 0x1c8209bc72f026e 0xd8c3e3417f8466 0x60e3f087f68303 0x253a0c4c4931851)) (q (w 0x82c16d41958002 0x1d6463b87548333 0x55c10041a382ae 0x3ec1d5839082af) (w 0x17e207dc45118ce 0x2aa07fc1fd01fe 0xbe427240ab8582 0x13c16d41a586aa))) (q (q (w 0x15540aa868903fa 0x1d1c39887430e6e 0xc20aac0010e6a 0x15840aa81a7819a) (w 0xcdc39b415589ae 0x1e24211851a835b 0x3343c0878b0f2e 0x40aa86b5035a)) (q (w 0x40e4873482ab 0x133c05584ba835b 0xeec2cc879114ca 0x5540e48155035a) (w 0x18c2b0819e8157 0x1d0c3a085ed0b02 0x69c05580010e8e 0x1bc404e86248157)))) (q (q (q (w 0x55605580010e6a 0x55401880a30c49 0x64404140ab8156 0x55602e86c88107) (w 0x2ae05584a50011 0x7540d6c0011311 0x6b2055c0ab035f 0x27fa055c0ab0392)) (q (w 0x133c51b81b58afe 0x65e0cb81d8836f 0x1cc43a187470bd6 0x58a0ddc0010e6e) (w 0x1fc43fa81bd8bd6 0x55c1a786890f42 0x48a0e0c3b10bc2 0x4fc012811d0ac2))) (q (q (w 0x21dc03181270282 0x7040518ae101be 0x127c075834f0d12 0x6b405584d70376) (w 0x2ac26b81bb00be 0x2b8463f80de804b 0x6b426b81bb0146 0x94055849f01d6)) (q (w 0x2ac26b81bb00be 0x4fc091811c804b 0x15844b680df148a 0x1a2457081270b02) (w 0x135c0dd80a3069e 0x22a06fc1ad0156 0x28c06f857f18fe 0x6b405584d70376))))) (q (q (q (q (w 0x2ac0dd805f004a 0x14121402589ae 0x1bc40e3809d016a 0x4ac00084a51422) (w 0x4ac4d681ad004a 0xcc2002c1ad004a 0x1341f1802909e2 0x1e2c1b5836d08ee)) (q (w 0x15fc45084fb0b4e 0x178423c85950b8e 0x133c13587970d12 0x17ac101834f0762) (w 0x2f343c8879303b2 0x1e043a8878d0012 0x1405580010676 0x2d41ca83f4804b))) (q (q (w 0x24e40a58477002a 0x21841b58017013a 0x13ec2bf803d0e82 0x1c442ca816d1142) (w 0x145434485e108f2 0x133c2bd826b0de2 0x5d40cd834f0762 0x1d243a3820303b2)) (q (w 0x439b87310e86 0x5601280050156 0x20043d481bd1019 0x17840ab834f0d12) (w 0x15ec37740298762 0x31fc58986f90406 0x1be45718b14809b 0x86444a81e68117)))) (q (q (q (w 0x1be206fc19b064e 0x22c3d0804d0132 0xa41d885e101be 0x17c57080b90146) (w 0x1405580150146 0x133c0da4015804a 0x1a243a38203094a 0x5409589ad069e)) (q (w 0x40558005004a 0x11e41928844800b 0x1a1424a85290ab2 0x14c42ca82490cd2) (w 0x17dc34485e10d32 0xd3c1d883bb04d6 0x1a3c00ac20303b2 0x12d4398874309ae))) (q (q (w 0x400287370156 0x7642f080fc804b 0x12d4014c2030762 0x1d240cd87430e62) (w 0x1cdc00280ab004a 0x1cd425280258002 0x109c260404d8002 0x6541378567098a)) (q (w 0x1ad439f857f0e9a 0xd3c35186af009a 0x940b787310e6e 0x13600080050d1e) (w 0x17e5aa818d165d 0x229402f84910349 0xf40b6812b13f6 0xec42f0819b03ce))))))))) (q (q (q (q (q (q (q (q (w 0x9bc2ac858280bf 0x17c2bf874d13fe 0x1cdc002820301d2 0xec42f0834f0d12) (w 0x94055804d0e92 0x1433f80010e6a 0x1e042f58796800b 0x1360028176804b)) (q (w 0x144ba8ae30df9 0x15a02fc363009a 0xd9c37087030132 0x1402687c50f16) (w 0x514236405780be 0x7041d8870312ea 0x80c00287a1009a 0x1c0a02bc05f00ae))) (q (q (w 0x1e2c02680570132 0x2a743c5405780be 0x17c3c580570146 0x6b40ea8057809a) (w 0x1d24456822880bf 0x43a384cf00be 0x297c031408b835a 0x1cec02f874900de)) (q (w 0xf7443280010e8e 0x17e0458005035a 0xb6a045c0051175 0x15c058891108de) (w 0x17c02b817b0afe 0x2c605180ce8157 0x17c0d680570156 0x37e03381ac8157)))) (q (q (q (w 0x1aac16d81c316bd 0x1b6c3e6820b12fe 0x133c411859b000a 0x3142074c3dd10ca) (w 0x21940ea80e900de 0x1c22074c0cf07ba 0x82c16d891502e6 0x33e06780e90dce)) (q (w 0xf3437e82c90e11 0x6c406780910132 0x288434c80df00c6 0x15c05583cb0776) (w 0x17e02f81ad000a 0x1436d82210331 0x82404185ae8157 0x15fc3a6826f1336))) (q (q (w 0xec43a1873700a6 0x439d83670d9e 0x17e02f800500ae 0x17c01880b10115) (w 0x1afc365408380ae 0x20c055836700ba 0xc402f40838162 0x2c60a181548157)) (q (w 0x15c02f80ab0106 0x962bf802480bf 0x5d2041c05700be 0x15c00087370afe) (w 0x15c041893f00be 0x142bf8b7c8107 0x22c02b805f0bd6 0x19dc2b2405f8106))))) (q (q (q (q (w 0x1cdc02b85550bee 0x20e02f80010e6a 0x17c058857f005d 0xbe02b80830062) (w 0x96017802500ad 0xa40cd80151769 0x1cdc3a18731096a 0x9402f8a9f0002)) (q (w 0x6bc0264015805e 0xa6213818e804b 0x120c2cd88ef054a 0xf741a6836104de) (w 0x15fc071874d007e 0x1d0c39887370022 0x43a380050e76 0xf74432806f08fe))) (q (q (w 0x540b780250e92 0x43a380050e76 0xb43a64025809a 0x1a24357857f032a) (w 0x540b7855506c2 0x1cec3a187310e6e 0x1340008747000a 0xbe2bf804c805b)) (q (w 0x120c2cd88ef0051 0xd341b0803f04de 0x38c017874d07ba 0x1cdc00a802d0022) (w 0x1439d87430e62 0x80c026847f0e8e 0x63a008c001004a 0x1d34293826f06ea)))) (q (q (q (w 0x1244152857f032a 0x24398816f051e 0x1abc344873b06c2 0xeec34c87370aaa) (w 0x400280110d1e 0x14142de4025802a 0x63c0a98437027a 0x15fc3a6826f0906)) (q (w 0x1a2435780250406 0x1cdc00a855506c2 0x439d87430e62 0x13423f8065000a) (w 0x240298168804b 0x9bc0a94029802a 0x80c2bf874d1672 0xd342cd88ef0052))) (q (q (w 0x1cdc026802507ba 0x1cec57f80110002 0x1442000c001000a 0x5400480010256) (w 0x24095885e8023 0x4400a80051892 0x2740af40018002 0x23b41cb8796800b)) (q (w 0x5612380008023 0x96000804102cd 0xb6a014c78b10b6 0x45c06b81fd08d6) (w 0x104130826704d2 0x16c007402d8002 0x3e00080410622 0xb415e808512e9)))))) (q (q (q (q (q (w 0x45403083110002 0x127c024815909ea 0xb600080290082 0x4c411382810b01) (w 0x104014802d104e 0x14c4ba40298002 0xbe19688d8805b 0x234429981cd0af1)) (q (w 0xa0c3b8845118ce 0x1bda01fc00101ae 0x13646883870026 0x7f437b802100e5) (w 0x9f416d85f902d6 0x8600080f504d2 0x23f42bc841d0a25 0x84000826300c6))) (q (q (w 0x23440e6803b009a 0xfc07a834f0cae 0x16cc27840218002 0x1e443c9809306da) (w 0x1cd408982150ea2 0x8405c85ed00c6 0xec42dd81910676 0x2b62010c78b0052)) (q (w 0x1dc42288c671492 0x406b828313ba 0x8601089408077 0x84235803f0075) (w 0x59c4a040218052 0x2010c5810042 0x4943a6403b925e 0x1362498810807f)))) (q (q (q (w 0x202bc2250001 0x104000405f84f6 0x19606b80008083 0x2039c0d90001) (w 0x34c000408384be 0x2ae13080008117 0x2058c2650001 0xa0c00040cf84c6)) (q (w 0x35e133800081a7 0x206cc2270001 0x9fc00040df81ea 0x3a63ef800081c7) (w 0x682075c7750001 0x30400040f5802a 0x3de07b80008183 0x207ecb450001))) (q (q (w 0x251c0004115857a 0x49e42680008247 0x2098c87b0001 0x235c00040f981f2) (w 0x40e0818000827b 0x2086c10d0001 0x215c000413f876a 0x43e08780008283)) (q (w 0x20a1c7710001 0x45c0004145961a 0x54e4428000822f 0x201ac0350001) (w 0x56c000415582b2 0x56e310800082b3 0x20afc74f0001 0xadc00041018202))))) (q (q (q (q (w 0x5b6414800082d3 0x20b9c18b0001 0x540774001830e 0x27e04f816a802b) (w 0x1fc0408a650a59 0x57c07b809e80ff 0x205c2b785fa8103 0x8a04fc5610046)) (q (w 0x127404f808306fe 0xa4010878b0ac2 0x21409040218b02 0x8601081668047) (w 0x250204fc05b0101 0x14b2010c0090042 0x3241b882190312 0xeec34c8475163e))) (q (q (w 0x24410a896081df 0x3bc05c8083048a 0x3be07480490306 0x32410c80830071) (w 0x644490806f0faa 0xf7443287f70fea 0x364062870281ef 0x1af407787c501ee)) (q (w 0x1a2062c0210052 0x3140b38049005a 0x50c2c0402d8042 0x6440b340c588d6) (w 0x124c03780390f0e 0x294062821901b2 0xf74432846b00ca 0x84016801b02de)))) (q (q (q (w 0x24240c940218052 0x2042014c05b15ba 0x45a016c54318a6 0x2ac06b82690366) (w 0x3be0248060818b 0x127c0818575021d 0x16c4aa815c81ef 0x26941eb8ad0821f)) (q (w 0xb7411580630462 0x1bdc16d8269019e 0xb040fe83cb1442 0x84087807906ae) (w 0x34c10e8100822f 0x210c08b812b08d6 0x8407b810f00f2 0x1e62c0894102ce))) (q (q (w 0x3de3c881250f2d 0x1c5c07580bd037d 0x1cd43a8878d0f12 0x6a205ec26901a6) (w 0x158402d835705ba 0x34c01180f881d7 0x1e2a080c46b114a 0x40603c810101d6)) (q (w 0x3e41b680230da9 0x226403c8021017a 0x1e62c0878b0202 0x1e4453280f30225) (w 0x21941d885bb0e6a 0x1e402080b907ba 0x59c004858101d6 0x1f4c3e1407990b6))))))) (q (q (q (q (q (q (w 0x127c1bc80c1017b 0x1e603c878a81d7 0x15c2079c28d162d 0x1af403c40f99846) (w 0x8424f80c10203 0x442060c07901d2 0xf7c0e940a98152 0x2a41b187c10223)) (q (w 0x124c0d1839d0582 0x6041ee867d10ca 0x25843f08b191852 0x6c0378786822f) (w 0x219408b816f014a 0x30403c802107ba 0x29c00a406f8202 0x1f1400c816f003e))) (q (q (w 0x1f8c3fb89211796 0x1d043fa87f10eb6 0xf742dd867d00de 0x8406081010762) (w 0x364064815a802b 0x84060849d002a 0x7e018801580f2 0x5600f80cd0029)) (q (w 0x2a4200fc1cf0175 0x19f43c984e309e2 0x64417c857f07ba 0x3c02d803b06aa) (w 0x255c026400f802a 0x9a406782190072 0xeec34c8793016e 0x10458f83710afe)))) (q (q (q (w 0x54007803b0322 0x8656e8192801f 0xe6220838b082d 0x162014c0150052) (w 0x5a2026c015071a 0x73c0ac81550a6a 0x40c2bf800b00c2 0x540208001021a)) (q (w 0x1be53b853880b3 0x15fc24e8039019e 0xe6007801500b2 0x289a03cc4f90f2d) (w 0x2d5c20c841d0aae 0x1e4271851f05f2 0x288433e879314ba 0xf2c1ee86890d5e))) (q (q (w 0x5ac06881fd069e 0x2c7c1b8803900ae 0x1642bf80df0322 0x3c014804d00c6) (w 0x14c4814039802a 0x3c014803900b3 0xe402c80808073 0x52007c00f0052)) (q (w 0xfc3a440298afe 0x4943f540398e8e 0x39a01fc7e90fde 0x48c2f4405992aa) (w 0x1e5c13c81ec80f3 0x7f4040c1f90e2e 0x17dc00a810f014b 0x1e5a053c029069e))))) (q (q (q (q (w 0xc640c8878900f2 0x3c0208029014e 0x1cfc59c858a80f3 0x29e3a4874d0e76) (w 0x1e4000800b00c1 0x40fc89228003 0x2c406b80150afe 0x196c3c2400180f2)) (q (w 0x7e43c987170f2e 0x27c00a80c18f12 0x15fc39a83cb0c8e 0x1e400780150002) (w 0x3e07b87928003 0x1e601481910082 0x2e8a007c57f001d 0x27e24f80bb0052))) (q (q (w 0x3d40dc80b70f25 0x85403f800f004e 0x167405c80150226 0x27c1dd86990796) (w 0x1cd4000802900f2 0x9e0fc80dc801f 0x242402d83a90041 0x3c0128083093a)) (q (w 0x9c00a400f8002 0x1cd2007c001001e 0xf2c01e859d0226 0x3c00080b900b2) (w 0x860218112801f 0x241a012c47d0101 0x8402986f702a2 0x15fc010c735014a)))) (q (q (q (w 0xf2c1d8859d0c02 0x400780b9002a 0x191c2bf80c08003 0x1bc055400f8796) (w 0x60048000804f 0xd2021c25b1021 0x19417a809b025a 0x1d1c01a81b680a7)) (q (w 0x37c011816a806b 0x1d1c195873a80b3 0x233c021880c80b7 0x2021c03f01f2) (w 0x122447a40018062 0x30845ea8bc5178e 0x40ea80148063 0x1e635e800080df))) (q (q (w 0x864296802d0a55 0x15fc58f80c906e2 0x1341dd8699002a 0x14322402d8002) (w 0x423a80e8800b 0xb60378079005a 0xce2026c0670001 0xf241b082d90032)) (q (w 0x5bc0218379020a 0x1bd41e586471442 0xfc07c83dd0cfa 0x10e1dd86990362) (w 0x19e00080490479 0x10a03fc31d0db9 0x3e401f816f068e 0xf2c3238a210b3a)))))) (q (q (q (q (q (w 0x454011807e807f 0x1a641b380670432 0x1340ad80f90776 0x12740c880df0052) (w 0xb4000806f00f2 0x21404381148047 0xd9c03f80ef0087 0x1406b82191226)) (q (w 0x4f41dd86990052 0x5423f802d0046 0x16000806f00f2 0x12402981090429) (w 0xe400280830172 0x1bc00081910052 0x20c06480008047 0x124122402d800a))) (q (q (w 0x1e401f82150122 0x2e401c8023005a 0x400280830322 0x4074802900de) (w 0x1402980c50047 0xe6128805a805b 0x2e401c88930429 0xa40168079000a)) (q (w 0x17ca01cc00100de 0x38c01880bf003a 0x1bc00080f100be 0xbd405580050256) (w 0x1e401c8035025a 0xa40118015005a 0xf7433e834f0d12 0xf4034401580de)))) (q (q (q (w 0x761e5859d0226 0x72016c94f123d 0x1401180b90092 0xa400a8219005a) (w 0xb6200ec00100de 0x244c075886b12ae 0x1c0b78053017a 0x5410c8079003a)) (q (w 0xeec32388650d32 0x1405c83cb07ba 0x9a00ac02900de 0xa400a80d90752) (w 0x8c037849d0002 0x1240418b68802b 0x160008015000a 0x124002805d00d1))) (q (q (w 0x1904000c0150002 0x12840a78000800b 0x9a407f82da802b 0x760048001019e) (w 0x29a00ac0410029 0x2c7c4ba857f001e 0x19040a780590a6a 0x644020801500ae)) (q (w 0xec007c01d0002 0x3c00f80b0802b 0x39c04284cc803f 0x7c0b580af00f6) (w 0x400a801d00ae 0x7e41454015801e 0x7400f80150b02 0x7da007c00f0162))))) (q (q (q (q (w 0x842c04015800a 0xf2c2ce80b9002a 0x3c00283b10c02 0x7544ba40058012) (w 0x1840b2804301ce 0x36c03884a10082 0x1c40938001000a 0x60d38001000a)) (q (w 0x65c3c84005855a 0x1a24101815707aa 0x3e1ee85df069e 0x200ac0d301f5) (w 0x7a2007c4d7001e 0x22200ec3dd0bbe 0x7e000878d0ea2 0x284c21940218e6a))) (q (q (w 0x144c1b58111040a 0x1d442b0857f0f16 0x22f400081d90f1a 0x18c010803d0796) (w 0x35439a81f7107a 0x8e0b082aa8043 0x1cd4000892b003d 0x7e43358716803f)) (q (w 0xdac2e18512804f 0x1e2c1e588bd03b2 0x20f4031878d0ea2 0x1804013879701aa) (w 0x843cb80010762 0x273c37e401f803e 0xec4097888a8043 0x80c01080278096)))) (q (q (q (w 0xa600f80010043 0x7c01489cf0de1 0xf5402787ca805b 0x1784344802702ae) (w 0xec41a781d90406 0xb400f84d70002 0x31c04a40318ac2 0x5e409f403580fa)) (q (w 0x2ec422e80a902e6 0x76410180270d66 0x9e00f80310002 0x1a2410183d506f9) (w 0x101c2e34039869e 0x2cf442785030a0a 0x1f1c3e887c11322 0x1a8c0ab80390f96))) (q (q (w 0xec41a785e10d12 0xb400080270062 0x1954018c961004f 0x8b4189403b804e) (w 0x213c0a684f707ae 0x1a8c4a786f1167a 0xcb41a787110d12 0xc43a0803b0e9a)) (q (w 0x127c01387470406 0x12ea013c001005a 0x133c04e801701da 0xf4022849312fe) (w 0xdf404487cb0dfa 0x17842cc818102ae 0x60c1d883bb0276 0x9c000801f0042)))))))) (q (q (q (q (q (w 0x2cf42bf8c22802f 0x1a240ab80390f96 0xa41d8834f0bc2 0x5e00b80270002) (w 0x1cf41a180a1108d 0x1664378811f073a 0x1d1c24983b10776 0x1cec3a48203005a)) (q (w 0x7c0008027002e 0x129c2548478802f 0x1a240b187f48043 0x1af400b4027869e) (w 0x19400a4017803e 0xf6c1ae82e0802b 0x4cc1a381390e32 0x1fbc3e8876506f2))) (q (q (w 0xf2c3238a210b3a 0xa606587c2803f 0x4ac2bf801508d5 0x5a00ac017000e) (w 0x286422d402d8012 0x9d4247403185c2 0x5a422380070256 0x54096858105ea)) (q (w 0xe840594015802e 0xf2411c82af05f6 0x2c405580b90432 0xf2c323856101a6) (w 0x6441b0858106f2 0x281451e8203003a 0x1a640d8846b0f0e 0x4d4003816f0776)))) (q (q (q (w 0x12f400b4039825a 0x1c0412d870a8077 0x75c055403f82de 0x7424882190322) (w 0x80c2eb803f055e 0x5bc38787010a86 0x80c159801e807f 0x1a640d883b10bc2)) (q (w 0x7e003816f0776 0xc419c839b074d 0x191c099813905ce 0xfa018c3790796) (w 0x5401c857f139e 0xfe00b802d0002 0x264403b81190b41 0x1784003803f0406))) (q (q (w 0x5401c857f0762 0xe600b802d0002 0x12c08581070051 0xeec34c81b10072) (w 0x5bc0038001002a 0x46a00ac4b5002e 0x194025862305f2 0x1c00d846b0f0e)) (q (w 0xe94116402982de 0xa401d81690722 0x5400b80070256 0x6450240298002) (w 0x1a640d8801b0f0e 0x6e003816f0776 0x1f4c5ed86731679 0x127c0b780070fd2))))) (q (q (w 0x41419c83c88073 0x7c00c803106c2 0xe41bc83470e32 0x189c2ce804b0afe) (w 0x1a241e586471442 0x1a640d88599069e 0x55c00d80070776 0xa40b783b10bc2)) (q (w 0x400b802d002a 0x264401987d08033 0x6c00c87cb0afe 0x1abc34c81570362) (w 0xd3c1dd85e10d12 0x5bc00380290762 0x1e0008015002e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(2,13825916960),(3,113260301803551),(4,1490977),(6,130869909538296972857040910),(7,1058472368484089888),(8,76170591740937042211332128),(9,968390482010407065),(11,10604142624),(14,26391433527310),(16,24696889391),(17,1012689961949938155448210554911),(18,1135030813369696288),(19,4665508843458095616080895893848096),(21,123159128039577),(22,12215107699),(23,9298167932719064154141),(25,940945655644502047423130689570),(26,3357694749676870524951),(35,309515234700982517364443725839),(40,3689727158896883499042),(49,1753174),(53,87971601793177),(54,7018268385895135562577349572223002),(57,14698143899),(69,10671595675),(70,64984374927203939310100506),(71,116560246309013),(112,8080110801279542091798),(114,940939006552489656765099810845),(116,1499250),(121,8043708243429020074016),(126,120960977617053),(137,1288047087694594062),(142,79168864116768),(152,139103388999794),(155,1134992877669023777),(160,118209782210715),(162,139103993348269),(169,12282151026),(171,20267261987),(181,12081004712),(182,123705729720470),(183,704545),(184,7933032308978427805810),(190,1058472919314014322),(191,981870490338148385),(194,123323420671525002857275424),(206,3689560502618242146321),(207,37480906729628053904482336),(213,87421510402193),(226,1020100374992774985571289522205),(229,123159664853081),(236,4026916896),(252,15100985501),(333,1540279456911474758),(339,17594266599438),(374,68722631114781),(375,120410953138290),(378,1277980),(406,68722698223645),(408,69519949801193040289398816),(414,87971601776785),(423,413),(425,85772108693537),(450,53332488683552),(459,563003285842886688),(471,127007486033936),(472,432),(485,428),(500,123155973898273),(507,1135031365609906290),(536,14942425704640249831496),(549,1058472920455176306),(571,1837523629186318408),(589,129208120270962),(590,15705358563),(594,123159195344929),(656,37480906729628053904490528),(670,563003285641101341),(718,3514655),(752,3547439),(762,1819509228327788578),(768,3547457),(803,3514715),(840,113810192195737),(858,15772377295),(862,1695927),(955,12214992993),(970,1139534964968824946),(1046,11806735941475158581280),(1069,13825917025),(1107,1135000575055970365),(1118,3514721),(1130,123159128031262),(1134,10671570977),(1142,123159665098841),(1173,927841589400035343),(1184,15034073270),(1191,1134993975368638494),(1210,15034073232),(1255,15503646873),(1259,1842040973782655010),(1280,3506223),(1296,3514711),(1329,87971601793169),(1359,15503646879),(1392,113810125045910),(1393,10671562897),(1417,1013397337601654926),(1438,202317388111919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1e00386bd0059 0x1294016401591aa 0x1cd200ac017002a 0x6600386f1139e) (w 0x15fc3a6894f0065 0x1a2435780190e8e 0x1cc400b816f069e 0x1e00a80070e86)) (q (w 0x5617a8203005d 0x1a00bc1ab12e9 0x22c1f4401991ba 0x1e2c57187768037) (w 0xa6003801f8dee 0x1c0518ae1002d 0xac0e540178052 0x1b4013402b81e6))) (q (q (w 0x8454f802b0faa 0x1784344856102ae 0xec41a780150c8e 0x2e400081410796) (w 0x5c039808b0052 0x5601486bd000e 0x1c00a801b0031 0x298a00bc57f002b)) (q (w 0x64445340198292 0x15fc101811d003a 0x4a401e816d0032 0x1c00a86f70146) (w 0x51c03540198002 0x237400c8007002a 0x52419e4019800e 0x1c3a00dc007002a)))) (q (q (q (w 0xd4c10182f5065a 0x400d80170116 0x9200dc0070032 0xec4300882d053e) (w 0x5fc07282f4803b 0x191c357816f026e 0x76500834f003a 0x2b411d83f1011d)) (q (w 0xc005801d016a 0x5c04b8ae31626 0x64039808b0002 0x54003801b028e) (w 0x1bdc003c0e90007 0x5ac16f817c8017 0xc24d8131028a 0x1c35a8940802b))) (q (q (w 0x5600a8940802f 0x66001844b1281 0x643c580110f11 0x15840078017002a) (w 0xda44eb8476801f 0xe5c1f283e303b2 0x1e343c587890f2e 0x5c00780010ea2)) (q (w 0x612007c00301d2 0x1e5c5008023117a 0x1d443c6878b0f0a 0x15fc17687968023) (w 0x3c00081f90e2e 0x22007c00301d2 0xeba007c00f000e 0x1d44000885b033a))))) (q (q (q (q (w 0x148200ac78b0f1a 0x1e2c177879111da 0x5400185610f1a 0xa6c1638430802f) (w 0x3f400683710bea 0x24c20e8717008e 0xec41c2853d1442 0x1e4447683cb01c2)) (q (w 0x1d443c6878b0f2e 0xc00b83f700c6 0x540078001093a 0x44c01a82a6802f) (w 0x14200cc7511256 0xcc459e83e309fa 0x64009831b06d6 0x2c00183b90f2a))) (q (q (w 0x1e343a88561093a 0x1a243c887890f26 0x18a009c001069e 0x28042ce8013033e) (w 0x15843c6878b0f22 0x5400780010006 0xdc0b8400f802e 0xa9c0fe809100ea)) (q (w 0x30c0a58047001a 0x71402a808d0e2e 0xe5c36a88ed07ca 0x1e5c3c48011033a) (w 0xec43a8878d0f16 0x400b800f069e 0x1c39a800b0006 0x3600180e90012)))) (q (w 0x80c012400f8afe 0x24006800f0002 0x1e00f8001800e 0x1c0a386910009) (w 0x16004800b0002 0x4002809902a5 0xb0006 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h32 h40 h55 h56 h59 h60 h61 h67 h95 h96 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4143,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u32 Z1190 32),Z2281,Z3619⟩,⟨(R u1 Z421 1),Z1535,(R u40 Z2446 40),Z3810⟩,⟨Z723,Z1867,Z2762,(R Z3930 u12 12)⟩,⟨Z961,Z2086,(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128),(R Z4034 u27 27)⟩⟩,⟨⟨Z184,Z1262,Z2331,Z3670⟩,⟨Z548,(R u32 (R u28 Z1618 28) 32),(R (R Z2539 u81 81) u97 97),Z3854⟩,⟨(R Z772 u111 111),(R u34 Z1911 34),Z2912,Z3951⟩,⟨Z1044,(R u34 Z2134 34),Z3341,Z4056⟩⟩,⟨⟨Z308,(R (R Z1391 u92 92) u123 123),Z2356,Z3735⟩,⟨Z630,Z1746,(R (R Z2620 u55 55) u59 59),Z3882⟩,⟨Z805,(R u40 Z1963 40),Z2965,Z3972⟩,⟨(R u18 Z1089 18),Z2185,Z3489,Z4103⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z1495 u95 95) u125 125),Z2376,Z3765⟩,⟨(R (R Z670 u69 69) u73 73),(R u67 Z1792 67),(R (R Z2722 u55 55) u61 61),Z3909⟩,⟨(R u82 Z907 82),(R u56 (R u40 Z2017 40) 56),Z3177,Z4007⟩,⟨Z1132,(R u60 Z2231 60),Z3543,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4151,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u56 (R u32 Z1197 32) 56),(R Z2299 u61 61),Z3635⟩,⟨Z497,(R Z1548 u96 96),(R u128 Z2473 128),Z3826⟩,⟨Z728,Z1875,Z2787,(R Z3934 u12 12)⟩,⟨(R u82 Z1000 82),Z2093,Z3320,(R Z4040 u27 27)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1282 u73 73) u81 81),Z2337,Z3691⟩,⟨(R u67 Z558 67),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3862⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),Z3955⟩,⟨Z1053,(R u98 Z2151 98),Z3424,Z4060⟩⟩,⟨⟨Z315,Z1452,Z2361,Z3741⟩,⟨Z634,Z1763,(R (R Z2645 u119 119) u123 123),Z3886⟩,⟨Z812,Z1973,(R u60 Z2977 60),Z3976⟩,⟨(R u82 Z1107 82),(R Z2196 u59 59),Z3496,Z4107⟩⟩,⟨⟨(R u40 Z363 40),Z1500,Z2380,Z3774⟩,⟨Z694,(R u34 Z1802 34),Z2736,Z3913⟩,⟨(R u82 Z914 82),(R u56 (R u40 Z2025 40) 56),(R (R Z3200 u61 61) u64 64),Z4018⟩,⟨(R Z1153 u55 55),Z2253,Z3589,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4157,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R (R Z1230 u96 96) u120 120),Z2320,Z3642⟩,⟨Z512,(R u63 (R u32 Z1563 32) 63),Z2488,Z3830⟩,⟨Z747,Z1892,(R Z2801 u120 120),Z3940⟩,⟨Z1023,(R (R Z2114 u73 73) u97 97),Z3326,(R Z4044 u27 27)⟩⟩,⟨⟨Z249,(R u82 Z1322 82),Z2343,Z3703⟩,⟨(R Z614 u92 92),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3874⟩,⟨(R u32 Z785 32),(R u98 Z1938 98),Z2947,Z3961⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2160 98),Z3452,Z4081⟩⟩,⟨⟨(R u67 Z331 67),(R Z1469 u61 61),Z2365,Z3747⟩,⟨Z643,Z1778,(R u60 Z2655 60),Z3898⟩,⟨Z821,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3001,(R Z3983 u27 27)⟩,⟨(R u82 Z1114 82),(R (R Z2219 u111 111) u123 123),Z3517,Z4113⟩⟩,⟨⟨(R Z401 u104 104),Z1509,(R u63 Z2392 63),Z3789⟩,⟨Z703,(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),(R Z3919 u12 12)⟩,⟨(R (R (R Z941 u3 3) u20 20) u27 27),Z2064,(R u128 Z3216 128),Z4024⟩,⟨Z1158,Z2262,Z3595,Z4133⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z1235,(R (R Z2326 u111 111) u125 125),Z3661⟩,⟨Z544,(R u32 (R u28 Z1607 28) 32),Z2513,Z3837⟩,⟨Z752,(R (R Z1904 u69 69) u97 97),(R u56 Z2872 56),Z3945⟩,⟨Z1037,(R u34 Z2122 34),Z3333,Z4051⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u82 Z1334 82),Z2349,Z3719⟩,⟨Z618,(R u98 Z1739 98),Z2610,Z3878⟩,⟨(R u32 Z793 32),(R Z1955 u104 104),(R (R Z2960 u123 123) u125 125),Z3967⟩,⟨(R u18 Z1081 18),Z2170,Z3465,Z4091⟩⟩,⟨⟨Z335,(R Z1473 u61 61),Z2370,Z3759⟩,⟨Z660,(R u67 Z1782 67),Z2706,Z3904⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2010 u111 111) u119 119),(R u60 (R u28 Z3086 28) 60),Z3997⟩,⟨(R u82 Z1121 82),Z2224,Z3536,Z4117⟩⟩,⟨⟨(R Z405 u104 104),(R u32 Z1516 32),(R u63 Z2399 63),Z3803⟩,⟨Z719,Z1852,(R u56 Z2755 56),(R Z3924 u12 12)⟩,⟨(R u67 Z951 67),Z2076,(R Z3228 u125 125),Z4028⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2274 u124 124),Z3615,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4144,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u56 (R u32 Z1191 32) 56),Z2287,Z3620⟩,⟨(R u1 Z423 1),Z1536,(R u40 Z2450 40),Z3813⟩,⟨Z724,Z1868,(R u56 Z2767 56),(R Z3931 u12 12)⟩,⟨(R u67 Z962 67),Z2088,Z3317,(R Z4036 u27 27)⟩⟩,⟨⟨Z185,Z1265,Z2332,Z3682⟩,⟨(R u67 Z555 67),(R u32 Z1620 32),Z2541,Z3858⟩,⟨(R (R Z773 u95 95) u111 111),(R u40 (R u34 Z1916 34) 40),Z2922,Z3952⟩,⟨Z1046,(R u34 Z2137 34),Z3384,Z4057⟩⟩,⟨⟨Z309,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2357,Z3737⟩,⟨Z631,Z1751,Z2636,Z3883⟩,⟨Z807,(R u40 Z1965 40),(R u60 Z2966 60),Z3973⟩,⟨(R u18 Z1094 18),(R Z2191 u59 59),Z3491,Z4104⟩⟩,⟨⟨Z346,(R (R Z1496 u95 95) u125 125),Z2377,Z3767⟩,⟨Z671,Z1799,(R (R Z2724 u55 55) u61 61),Z3910⟩,⟨(R u82 Z909 82),(R u56 (R u40 Z2019 40) 56),Z3194,Z4011⟩,⟨Z1135,(R u60 Z2235 60),Z3553,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4152,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u56 (R u32 Z1202 32) 56),(R Z2300 u61 61),Z3637⟩,⟨Z498,(R Z1552 u96 96),(R u128 Z2477 128),Z3827⟩,⟨Z729,Z1880,Z2788,(R Z3935 u12 12)⟩,⟨(R u82 Z1008 82),Z2096,Z3321,(R Z4041 u27 27)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1285 u73 73) u81 81),Z2339,Z3694⟩,⟨Z606,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3866⟩,⟨Z777,(R u34 Z1924 34),(R (R Z2935 u59 59) u61 61),Z3956⟩,⟨Z1058,(R u98 Z2152 98),Z3445,Z4062⟩⟩,⟨⟨Z320,Z1453,Z2362,Z3742⟩,⟨Z637,(R Z1768 u3 3),(R (R Z2646 u119 119) u123 123),(R Z3895 u12 12)⟩,⟨Z814,Z1976,(R Z2990 u26 26),Z3978⟩,⟨(R u82 Z1108 82),Z2198,Z3498,Z4108⟩⟩,⟨⟨Z382,(R u32 Z1502 32),(R u63 Z2385 63),Z3784⟩,⟨Z695,(R u40 (R u34 Z1810 34) 40),Z2745,Z3915⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u56 (R u40 Z2028 40) 56),(R (R Z3201 u61 61) u64 64),Z4020⟩,⟨(R Z1154 u55 55),Z2254,Z3591,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4159,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R (R Z1232 u96 96) u120 120),(R (R Z2323 u111 111) u125 125),Z3644⟩,⟨Z525,(R u63 Z1568 63),Z2499,Z3832⟩,⟨Z748,(R (R Z1900 u69 69) u97 97),(R Z2802 u120 120),Z3941⟩,⟨Z1025,(R (R Z2115 u73 73) u97 97),Z3327,(R Z4045 u27 27)⟩⟩,⟨⟨Z261,(R u82 Z1323 82),Z2344,Z3706⟩,⟨(R Z615 u92 92),(R u98 Z1735 98),(R u98 (R u82 Z2587 82) 98),Z3875⟩,⟨Z786,(R u98 Z1948 98),Z2948,Z3963⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2161 98),Z3456,Z4083⟩⟩,⟨⟨(R u67 Z332 67),(R Z1470 u61 61),Z2367,Z3749⟩,⟨Z647,(R u67 Z1779 67),(R u60 (R u56 Z2664 56) 60),Z3900⟩,⟨(R Z829 u96 96),(R (R Z2006 u104 104) u111 111),(R Z3015 u124 124),Z3985⟩,⟨(R u82 Z1115 82),(R (R Z2221 u111 111) u123 123),Z3521,Z4114⟩⟩,⟨⟨(R Z402 u104 104),Z1510,(R u63 Z2394 63),Z3791⟩,⟨Z704,(R u98 Z1839 98),(R Z2751 u125 125),(R Z3920 u12 12)⟩,⟨Z948,Z2065,(R u128 Z3217 128),Z4025⟩,⟨(R Z1176 u95 95),Z2267,Z3596,Z4134⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z1254,(R (R Z2328 u111 111) u125 125),Z3663⟩,⟨Z545,(R u32 Z1608 32),Z2525,Z3845⟩,⟨Z755,Z1905,(R u56 (R u40 Z2875 40) 56),Z3947⟩,⟨Z1038,(R u34 Z2128 34),Z3335,Z4053⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1388 u92 92) u95 95),Z2351,Z3721⟩,⟨Z621,(R u98 Z1740 98),(R (R Z2615 u55 55) u59 59),Z3879⟩,⟨(R u32 Z797 32),Z1958,(R (R Z2961 u123 123) u125 125),Z3969⟩,⟨(R u18 Z1083 18),Z2171,Z3467,Z4093⟩⟩,⟨⟨Z336,Z1478,Z2371,Z3760⟩,⟨(R (R Z665 u69 69) u73 73),Z1789,Z2707,Z3906⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 Z2013 40),(R u60 (R u28 Z3087 28) 60),Z3999⟩,⟨Z1126,(R u60 Z2226 60),Z3538,Z4118⟩⟩,⟨⟨(R u1 Z415 1),Z1532,(R u63 Z2401 63),Z3805⟩,⟨Z720,Z1854,(R u56 Z2756 56),(R Z3926 u12 12)⟩,⟨Z952,Z2077,(R u63 Z3246 63),Z4029⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2275 u124 124),Z3616,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4147,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u56 Z1192 56),Z2294,Z3632⟩,⟨(R u1 Z424 1),Z1545,(R u40 Z2453 40),Z3817⟩,⟨Z725,Z1872,(R u56 Z2768 56),(R Z3932 u12 12)⟩,⟨(R u67 Z963 67),Z2089,Z3318,(R Z4038 u27 27)⟩⟩,⟨⟨(R u1 Z205 1),Z1268,Z2333,Z3684⟩,⟨(R u67 Z556 67),(R u32 (R u28 Z1623 28) 32),(R u34 (R u18 Z2551 18) 34),Z3860⟩,⟨(R (R Z774 u95 95) u111 111),(R u40 (R u34 Z1917 34) 40),Z2932,Z3953⟩,⟨Z1048,(R u98 Z2145 98),Z3385,Z4058⟩⟩,⟨⟨Z310,(R (R Z1393 u95 95) u123 123),Z2358,Z3738⟩,⟨Z632,Z1752,(R (R Z2641 u119 119) u123 123),Z3884⟩,⟨Z808,Z1969,(R u60 Z2968 60),Z3974⟩,⟨(R u18 Z1095 18),(R Z2193 u59 59),Z3493,Z4105⟩⟩,⟨⟨Z353,(R (R Z1497 u95 95) u125 125),Z2378,Z3771⟩,⟨Z674,(R u40 (R u34 Z1800 34) 40),(R (R Z2726 u55 55) u61 61),Z3911⟩,⟨(R u82 Z910 82),(R u40 Z2020 40),(R (R Z3198 u61 61) u64 64),Z4015⟩,⟨Z1141,(R u60 Z2240 60),Z3559,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4153,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1211,(R Z2302 u61 61),Z3639⟩,⟨(R (R Z509 u66 66) u73 73),(R u63 (R u32 Z1557 32) 63),(R u128 Z2480 128),Z3828⟩,⟨Z733,Z1881,Z2789,(R Z3937 u12 12)⟩,⟨(R u82 Z1009 82),Z2102,Z3323,(R Z4042 u27 27)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1286 u73 73) u81 81),Z2341,Z3696⟩,⟨(R Z612 u92 92),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3868⟩,⟨(R u32 Z780 32),(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61),Z3958⟩,⟨Z1064,(R u98 Z2154 98),Z3446,Z4064⟩⟩,⟨⟨(R Z322 u3 3),Z1455,Z2363,Z3745⟩,⟨Z638,(R Z1769 u3 3),Z2647,Z3896⟩,⟨Z816,(R Z1984 u55 55),Z2997,Z3980⟩,⟨(R u82 Z1109 82),Z2200,Z3500,Z4109⟩⟩,⟨⟨Z391,(R u32 Z1503 32),(R u63 Z2388 63),Z3786⟩,⟨Z701,(R u40 (R u34 Z1811 34) 40),(R (R Z2747 u119 119) u125 125),Z3917⟩,⟨Z917,(R u56 (R u40 Z2031 40) 56),(R u128 Z3214 128),Z4022⟩,⟨(R Z1155 u55 55),Z2256,Z3593,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4161,(R u67 Z139 67),(R u67 Z139 67)⟩,(R (R Z1233 u96 96) u120 120),(R Z2324 u111 111),Z3649⟩,⟨(R (R (R Z536 u3 3) u12 12) u27 27),(R u63 Z1569 63),Z2511,Z3833⟩,⟨Z749,(R (R Z1901 u69 69) u97 97),(R Z2805 u120 120),Z3943⟩,⟨Z1027,Z2117,Z3328,(R Z4047 u27 27)⟩⟩,⟨⟨Z287,(R u82 Z1331 82),Z2345,Z3716⟩,⟨(R Z616 u92 92),(R u98 Z1736 98),Z2594,Z3876⟩,⟨(R u32 Z787 32),(R u98 Z1949 98),Z2958,(R Z3964 u27 27)⟩,⟨Z1076,(R u98 Z2163 98),Z3458,Z4085⟩⟩,⟨⟨(R u67 Z333 67),(R Z1471 u61 61),Z2368,Z3756⟩,⟨Z648,Z1780,(R (R Z2699 u120 120) u124 124),(R Z3901 u27 27)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z3017 u124 124),Z3993⟩,⟨(R u82 Z1119 82),(R (R Z2222 u111 111) u123 123),Z3524,Z4115⟩⟩,⟨⟨(R Z403 u104 104),(R u32 Z1514 32),(R u63 Z2396 63),Z3792⟩,⟨Z707,(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),(R Z3922 u12 12)⟩,⟨(R u67 Z949 67),Z2067,(R u128 Z3218 128),Z4026⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2270 u124 124),Z3613,Z4135⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R Z1256 u26 26) u27 27),Z2329,Z3665⟩,⟨(R u67 Z546 67),(R u32 (R u28 Z1611 28) 32),(R (R Z2537 u81 81) u97 97),Z3847⟩,⟨Z761,(R u40 (R u34 Z1906 34) 40),(R u56 (R u40 Z2878 40) 56),Z3949⟩,⟨Z1039,(R u34 Z2131 34),Z3337,Z4054⟩⟩,⟨⟨Z300,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2354,Z3722⟩,⟨Z622,(R u98 Z1742 98),(R (R Z2616 u55 55) u59 59),Z3880⟩,⟨(R Z799 u12 12),(R u40 Z1959 40),(R Z2963 u125 125),Z3970⟩,⟨(R u18 Z1087 18),Z2174,Z3473,Z4097⟩⟩,⟨⟨(R u67 Z343 67),Z1481,Z2374,Z3762⟩,⟨(R (R Z666 u69 69) u73 73),(R u67 Z1790 67),Z2719,Z3907⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u26 26),(R u56 (R u40 Z2014 40) 56),(R u60 (R u28 Z3091 28) 60),Z4002⟩,⟨Z1129,Z2228,Z3539,Z4119⟩⟩,⟨⟨(R u1 Z417 1),Z1533,(R u63 Z2402 63),Z3806⟩,⟨Z721,Z1860,(R u56 Z2757 56),(R Z3928 u12 12)⟩,⟨(R u67 Z953 67),Z2080,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4031⟩,⟨Z1182,Z2276,Z3617,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4148,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u32 Z1196 32),(R Z2297 u61 61),Z3633⟩,⟨(R u1 Z426 1),Z1546,(R Z2458 u64 64),Z3823⟩,⟨Z726,Z1874,Z2778,(R Z3933 u12 12)⟩,⟨(R u82 Z997 82),Z2091,Z3319,(R Z4039 u27 27)⟩⟩,⟨⟨(R u1 Z206 1),Z1274,Z2335,Z3686⟩,⟨Z557,(R (R u32 Z1630 32) u64 64),(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨(R (R Z775 u95 95) u111 111),(R u40 (R u34 Z1918 34) 40),(R (R Z2933 u59 59) u61 61),Z3954⟩,⟨Z1051,(R u98 Z2148 98),Z3388,Z4059⟩⟩,⟨⟨Z314,Z1447,Z2359,Z3739⟩,⟨Z633,Z1754,(R (R Z2642 u119 119) u123 123),Z3885⟩,⟨Z810,Z1971,Z2971,Z3975⟩,⟨(R u82 Z1103 82),(R Z2195 u59 59),Z3495,Z4106⟩⟩,⟨⟨(R u40 Z362 40),(R (R Z1499 u95 95) u125 125),Z2379,Z3773⟩,⟨Z675,(R u34 Z1801 34),Z2732,Z3912⟩,⟨(R u82 Z912 82),(R u56 (R u40 Z2021 40) 56),(R (R Z3199 u61 61) u64 64),(R Z4017 u27 27)⟩,⟨(R Z1151 u55 55),Z2250,Z3560,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4155,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1214,Z2307,Z3641⟩,⟨(R (R Z510 u66 66) u73 73),(R u63 (R u32 Z1562 32) 63),(R (R Z2483 u104 104) u111 111),Z3829⟩,⟨Z735,Z1886,(R Z2800 u120 120),(R Z3939 u12 12)⟩,⟨(R u82 Z1012 82),(R (R Z2112 u73 73) u97 97),Z3325,(R Z4043 u27 27)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1319 82),Z2342,Z3697⟩,⟨Z613,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3873⟩,⟨Z781,(R u98 Z1937 98),Z2946,Z3960⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2157 98),Z3451,Z4079⟩⟩,⟨⟨(R Z323 u3 3),Z1464,Z2364,Z3746⟩,⟨Z640,Z1777,(R u60 (R u56 Z2652 56) 60),Z3897⟩,⟨Z818,Z1997,Z2998,Z3981⟩,⟨(R u82 Z1113 82),(R (R Z2217 u111 111) u123 123),Z3505,Z4111⟩⟩,⟨⟨Z400,(R u32 Z1504 32),(R u63 Z2390 63),Z3787⟩,⟨Z702,(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),(R Z3918 u12 12)⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),(R u40 Z2033 40),(R u128 Z3215 128),Z4023⟩,⟨Z1156,Z2258,Z3594,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4166,(R u67 Z172 67),(R u67 Z172 67)⟩,(R (R Z1234 u96 96) u120 120),(R (R Z2325 u111 111) u125 125),Z3651⟩,⟨(R u67 Z543 67),(R u63 Z1573 63),Z2512,Z3835⟩,⟨Z750,(R (R Z1903 u69 69) u97 97),(R u56 (R u40 Z2871 40) 56),(R Z3944 u27 27)⟩,⟨Z1032,(R u34 Z2119 34),Z3331,(R Z4049 u27 27)⟩⟩,⟨⟨Z288,(R u82 Z1332 82),Z2348,Z3718⟩,⟨(R Z617 u92 92),(R u98 Z1737 98),Z2597,Z3877⟩,⟨(R u32 Z791 32),(R u98 Z1950 98),(R (R Z2959 u123 123) u125 125),Z3965⟩,⟨(R u18 Z1077 18),Z2166,Z3462,Z4088⟩⟩,⟨⟨Z334,(R Z1472 u61 61),Z2369,Z3758⟩,⟨Z654,(R u67 Z1781 67),Z2700,Z3902⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u60 Z3085 60),Z3995⟩,⟨(R u82 Z1120 82),Z2223,Z3525,Z4116⟩⟩,⟨⟨(R Z404 u104 104),(R u32 Z1515 32),(R u63 Z2398 63),Z3801⟩,⟨Z715,(R Z1850 u104 104),Z2753,(R (R Z3923 u12 12) u27 27)⟩,⟨Z950,Z2070,Z3222,Z4027⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2272 u124 124),Z3614,Z4136⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),(R (R Z1259 u26 26) u27 27),Z2330,Z3668⟩,⟨(R u67 Z547 67),(R u32 (R u28 Z1617 28) 32),(R (R Z2538 u81 81) u97 97),Z3848⟩,⟨(R Z771 u95 95),(R u34 Z1910 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3950⟩,⟨Z1043,(R u34 Z2132 34),Z3339,Z4055⟩⟩,⟨⟨Z302,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2355,Z3733⟩,⟨Z628,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2619 u55 55) u59 59),Z3881⟩,⟨Z804,(R u40 Z1960 40),(R (R Z2964 u123 123) u125 125),Z3971⟩,⟨(R u18 Z1088 18),Z2175,Z3488,Z4101⟩⟩,⟨⟨(R u67 Z344 67),Z1490,Z2375,Z3763⟩,⟨(R (R Z669 u69 69) u73 73),(R u67 Z1791 67),(R (R Z2721 u55 55) u61 61),Z3908⟩,⟨(R u82 Z906 82),(R u40 Z2016 40),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4005⟩,⟨Z1130,(R u60 Z2229 60),Z3540,Z4121⟩⟩,⟨⟨(R u1 Z420 1),Z1534,Z2435,Z3808⟩,⟨Z722,Z1866,Z2761,(R Z3929 u12 12)⟩,⟨(R u67 Z960 67),Z2083,(R u128 (R u127 Z3293 127) 128),Z4033⟩,⟨(R u32 Z1184 32),Z2277,Z3618,Z4142⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
