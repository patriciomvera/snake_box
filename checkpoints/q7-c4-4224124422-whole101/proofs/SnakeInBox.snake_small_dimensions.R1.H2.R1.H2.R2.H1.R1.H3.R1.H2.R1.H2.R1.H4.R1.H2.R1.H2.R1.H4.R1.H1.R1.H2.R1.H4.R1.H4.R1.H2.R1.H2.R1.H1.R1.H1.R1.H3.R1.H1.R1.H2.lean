import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14362869846) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524510375) (lf 102158438020455122562727954) (lf 3547567)) (node (lf 3422773267) (lf 1396146124410372118) (lf 16980336797) (lf 3490135)) (node (lf 50031738707987) (lf 1499311) (lf 1925227) (lf 83572547584016)) (node (lf 88858040197222780681601030) (lf 113813212455051) (lf 2007157) (lf 10604027934))) (node (node (node (lf 13355901063) (lf 16912449603) (lf 13355901063) (lf 13355901063)) (lf 106114751733905) (lf 7852466261) (lf 3326245)) (node (lf 30238650343447) (lf 11511308765289616048152) (lf 63229100089443) (lf 3359079)) (node (lf 1302559) (lf 11953940565911115726914) (lf 62129722712141) (lf 131951059927056)) (node (lf 7046897705) (lf 1679563) (lf 139104933028053) (lf 14362632278))) (node (node (node (lf 13624369291) (lf 136353804124246) (lf 13624369291) (lf 13624369291)) (lf 133602945179827) (lf 12617996333166656798742) (lf 3424567)) (node (lf 118208171532435) (lf 33539064422427) (lf 1612345848116297766) (lf 3375473)) (node (lf 12953329823) (lf 127008023109831) (lf 1080994218401956012) (lf 128653061865496)) (node (lf 58827831894059) (lf 13893189830) (lf 136905574121656) (lf 11677769774))) (node (node (node (lf 3154370567) (lf 131957099724906) (lf 3154370567) (lf 3154370567)) (lf 12416622771) (lf 50033349713947) (lf 3342661)) (node (lf 720660063086346376) (lf 68723570810909) (lf 66527500754985) (lf 3539321)) (node (lf 1859747) (lf 15638077641) (lf 132506722107568) (lf 126454307012636)) (node (lf 7315234859) (lf 132505178579089) (lf 1056863) (lf 133053121708086)))) (node (node (node (node (lf 1204363) (lf 15705047146) (lf 1204363) (lf 1204363)) (lf 96768768688294) (lf 133605361361107) (lf 3522845)) (node (lf 10403111059) (lf 12416639143) (lf 1679517) (lf 3391835)) (node (lf 120407194820755) (lf 12953559225) (lf 1630362445917274154) (lf 10939924496)) (node (lf 127004935774343) (lf 129206509461643) (lf 68727329415253) (lf 133051511095326))) (node (node (node (lf 110512261177481) (lf 126457662455886) (lf 110512261177481) (lf 110512261177481)) (lf 7084346957107568115856) (lf 14295916693) (lf 3162411)) (node (lf 47830836371475) (lf 136901614297241) (lf 133606435250403) (lf 3539303)) (node (lf 10551960966121102983190) (lf 14228750536) (lf 68727060930605) (lf 85772107743256)) (node (lf 15637749927) (lf 1941709) (lf 1135041812513849524) (lf 16107044899))) (node (node (node (lf 95117487743115) (lf 128657491050586) (lf 95117487743115) (lf 95117487743115)) (lf 133602945163411) (lf 118211594469526) (lf 3211577)) (node (lf 118209782145159) (lf 1414163272302936090) (lf 128108608413863) (lf 3359091)) (node (lf 12953329821) (lf 963883583378350214) (lf 62129722695761) (lf 138548666662936)) (node (lf 90068884532266470469812234) (lf 62127843434513) (lf 136905574121656) (lf 133052584837166))) (node (node (node (lf 5435957261) (lf 133057014022256) (lf 5435957261) (lf 5435957261)) (lf 12416622741) (lf 12765570287405265141786) (lf 3244363)) (node (lf 828750302635262088) (lf 139100906021037) (lf 136905372803303) (lf 3391869)) (node (lf 1417385) (lf 1663051) (lf 64329148555315) (lf 136349911810076)) (node (lf 11879686315) (lf 16174948497) (lf 8658034801) (lf 12482797626)))) (node (node (node (node (lf 188423) (lf 16913006716) (lf 188423) (lf 188423)) (lf 62125695688721) (lf 133605092909203) (lf 3473695)) (node (lf 14161240211) (lf 12282388631) (lf 6376087631) (lf 3539291)) (node (lf 6862900449933387776138) (lf 12953460897) (lf 129758144512202) (lf 12886081552)) (node (lf 6715398561535624495238) (lf 1053955576194228362) (lf 112434676543674628493180980) (lf 11678277678))) (node (node (node (lf 221195) (lf 136353267253326) (lf 221195) (lf 221195)) (lf 63225610018867) (lf 52232775721043) (lf 3359023)) (node (lf 47832447049751) (lf 106115288604825) (lf 827491) (lf 3342697)) (node (lf 18144022470681) (lf 56630687883271) (lf 132507057873101) (lf 100065759117336)) (node (lf 12416524425) (lf 5302214727) (lf 66528306077753) (lf 16912769148))) (node (node (node (lf 3154255879) (lf 138553095848026) (lf 3154255879) (lf 3154255879)) (lf 1482805) (lf 118211594469526) (lf 3506491)) (node (lf 7896026205551422750854) (lf 12550824107) (lf 1044962122311188646) (lf 3539315)) (node (lf 7084274890716363292816) (lf 5973286983) (lf 13577380161132188991536) (lf 100066027552796)) (node (lf 129205167055019) (lf 14027448521) (lf 1711438235534524524) (lf 12886392886))) (node (node (node (lf 5436219409) (lf 138554706460786) (lf 5436219409) (lf 5436219409)) (lf 16443154581) (lf 120410617757850) (lf 3440975)) (node (lf 32437539397651) (lf 9298010295745849426076) (lf 136904835915945) (lf 3539325)) (node (lf 1368103) (lf 50033081278475) (lf 1666395641519816754) (lf 95668115193886)) (node (lf 15906250925) (lf 63227757764691) (lf 3227907) (lf 126456320278586)))) (node (node (node (node (lf 10134560903) (lf 15435874371) (lf 10134560903) (lf 10134560903)) (lf 132503030849681) (lf 1089990970819895442) (lf 3178789)) (node (lf 954862087519248530) (lf 66524279136309) (lf 6375989279) (lf 3228003)) (node (lf 10478020867438799962132) (lf 581699) (lf 1062978719843958954) (lf 119856431841296)) (node (lf 3825541159) (lf 7315497035) (lf 136905641320629) (lf 12483584058))) (node (node (node (lf 5033517067) (lf 126458199326806) (lf 5033517067) (lf 5033517067)) (lf 63225878470707) (lf 52232641470487) (lf 3522863)) (node (lf 118208171548823) (lf 7084382990303170461848) (lf 1892455) (lf 3178861)) (node (lf 1297054836638023696) (lf 113812943986823) (lf 130307900154029) (lf 113259898847256)) (node (lf 32438747504683) (lf 114363102478534) (lf 13872528070710125068344) (lf 11677491246))) (node (node (node (lf 5301985297) (lf 16643981413) (lf 5301985297) (lf 5301985297)) (lf 7852171315) (lf 66526426865689) (lf 3547567)) (node (lf 48929945346057) (lf 68723570860085) (lf 66528037642343) (lf 3375481)) (node (lf 811043) (lf 7047159881) (lf 132507057660081) (lf 113260167282716)) (node (lf 8633913990596238000266) (lf 14027448465) (lf 1711436585663037500) (lf 119858981978166))) (node (node (lf 3422724115) (lf 30239992635415) (lf 1794205) (lf 3342675)) (node (lf 32437673615379) (lf 1581215) (lf 136904835670185) (lf 3441023)) (node (lf 30239724199943) (lf 99740291179273090748661770) (lf 134156727894226) (lf 10603749406)) (node (lf 3288719403) (lf 50033618214931) (lf 3416479) (lf 136351925076026))))) (node (node (node (node (node (lf 1138823) (lf 14631305306) (lf 1138823) (lf 1138823)) (lf 11879702699) (lf 120410953392339) (lf 3383707)) (node (lf 5570256915) (lf 12416639155) (lf 2072789) (lf 3539287)) (node (lf 50031738707979) (lf 1499295) (lf 59930564976683) (lf 85771570872336)) (node (lf 88859811084653856798556166) (lf 129207314784459) (lf 68727597867123) (lf 126454441230366))) (node (node (node (lf 13356032135) (lf 117661569302606) (lf 13356032135) (lf 13356032135)) (lf 132504104607913) (lf 5973385237) (lf 3227943)) (node (lf 47830836387863) (lf 136901614297269) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 2214846491) (lf 1679561) (lf 62129722712109) (lf 133050571571216)) (node (lf 89464347826477860678582280) (lf 15906480331) (lf 139104933028021) (lf 14630469667))) (node (node (node (lf 13624500363) (lf 138552827412566) (lf 13624500363) (lf 13624500363)) (lf 133603213615283) (lf 12617996332616565440534) (lf 3473719)) (node (lf 118209782145171) (lf 32439015923739) (lf 1612345848116068390) (lf 3457393)) (node (lf 88521223381137) (lf 118211393151111) (lf 1135037413930401964) (lf 131951596797976)) (node (lf 58827026554891) (lf 1712209) (lf 16712106168) (lf 126455514972206))) (node (node (node (lf 5301854215) (lf 133056611369066) (lf 5301854215) (lf 5301854215)) (lf 12685058227) (lf 1558297154224275530) (lf 3211591)) (node (lf 828750302635278484) (lf 68723570745373) (lf 66528037642313) (lf 3187075)) (node (lf 10773348927599370633250) (lf 14027399305) (lf 1085497268139327664) (lf 128653330300956)) (node (lf 7315267629) (lf 16174948553) (lf 25636634718) (lf 136351656640566)))) (node (node (node (node (lf 1335435) (lf 16107700336) (lf 1335435) (lf 1335435)) (lf 1450033) (lf 133604958691475) (lf 3359007)) (node (lf 12013723795) (lf 12416639127) (lf 2072733) (lf 3440987)) (node (lf 120407194820747) (lf 12953559217) (lf 1630361895557480490) (lf 95667175669776)) (node (lf 127005875364007) (lf 129207314768011) (lf 68727329415221) (lf 136350046027806))) (node (node (node (lf 756688309946753158) (lf 128656685744206) (lf 756688309946753158) (lf 756688309946753158)) (lf 8855234388183685070992) (lf 2007253) (lf 3309867)) (node (lf 47832446984211) (lf 106115288703129) (lf 128658297348258) (lf 3178857)) (node (lf 10805829783) (lf 1630279) (lf 110016824868412175078228012) (lf 86871619387416)) (node (lf 12416589993) (lf 15906480269) (lf 1135043461982617780) (lf 16107462768))) (node (node (node (lf 112711552966797) (lf 131956025983066) (lf 112711552966797) (lf 112711552966797)) (lf 133603213598867) (lf 14430126230) (lf 3309881)) (node (lf 6715326495144419672198) (lf 1414162721943142426) (lf 127558852821190) (lf 3391859)) (node (lf 10805780625) (lf 1035941177416278150) (lf 62129722695729) (lf 86871887822876)) (node (lf 129204361732267) (lf 14027448525) (lf 2072701) (lf 136351119769646))) (node (node (node (lf 3288473609) (lf 136355548954736) (lf 3288473609) (lf 3288473609)) (lf 16443187381) (lf 14698569931) (lf 3342667)) (node (lf 1269787) (lf 139101174472885) (lf 132506789404873) (lf 3416479)) (node (lf 1482921) (lf 50033081294923) (lf 64329148424243) (lf 138548935098396)) (node (lf 12684992683) (lf 8855378520966094717072) (lf 3162371) (lf 113262180548666)))) (node (node (node (node (lf 319495) (lf 13825065027) (lf 319495) (lf 319495)) (lf 62125695639569) (lf 133605361344659) (lf 3490079)) (node (lf 14161436819) (lf 12282290327) (lf 6376087583) (lf 3318163)) (node (lf 8043618172539944263826) (lf 106115557171377) (lf 129758144512170) (lf 9664225296)) (node (lf 8486322021408760414342) (lf 1053962173263995018) (lf 112434676557187076642734132) (lf 12214255651))) (node (node (node (lf 352267) (lf 138552290541646) (lf 352267) (lf 352267)) (lf 63225878454323) (lf 48934106587207) (lf 3408175)) (node (lf 47832446984199) (lf 136902151184553) (lf 860261) (lf 3359083)) (node (lf 18144022470673) (lf 98530627489893313900199942) (lf 132507057873069) (lf 102264782405656)) (node (lf 15637881001) (lf 12322848423588720623686) (lf 70926621024345) (lf 100067235512366))) (node (node (node (lf 5301739527) (lf 15435874405) (lf 5301739527) (lf 5301739527)) (lf 3825639475) (lf 66526426882133) (lf 3522875)) (node (lf 1253401) (lf 846779546229620890) (lf 127558852591782) (lf 3277173)) (node (lf 319523) (lf 7047028807) (lf 13577380161132188794928) (lf 102265050841116)) (node (lf 129204361715851) (lf 132505178595529) (lf 14020102025498824900668) (lf 12214362166))) (node (node (node (lf 114910844559497) (lf 138555109113976) (lf 114910844559497) (lf 114910844559497)) (lf 9002857885867424759956) (lf 1794261) (lf 3457359)) (node (lf 32437539397643) (lf 1581243) (lf 136905372803273) (lf 3359103)) (node (lf 30239724216359) (lf 58829174300683) (lf 1666395641519685682) (lf 100066161770526)) (node (lf 15906349229) (lf 63228026200147) (lf 3293443) (lf 128655343566906)))) (node (node (node (node (lf 11208302727) (lf 15704342595) (lf 11208302727) (lf 11208302727)) (lf 106114751766673) (lf 1744981) (lf 3195173)) (node (lf 1237015) (lf 66524279136297) (lf 1712289) (lf 3260771)) (node (lf 10478020867438799962124) (lf 614467) (lf 129207784521898) (lf 9664503824)) (node (lf 7046766631) (lf 5167996941) (lf 139104664576213) (lf 1572899))) (node (node (node (lf 11476770955) (lf 128657222615126) (lf 11476770955) (lf 11476770955)) (lf 63225610002451) (lf 47834326425623) (lf 3309875)) (node (lf 100615582834823) (lf 9150418326558640242840) (lf 57731273482279) (lf 3244397)) (node (lf 10805829789) (lf 127008023060679) (lf 139104396091597) (lf 117657945423896)) (node (lf 58827026571307) (lf 114363102478534) (lf 13872528070709319761976) (lf 113261375242286))) (node (node (node (lf 3154370571) (lf 131956831289446) (lf 3154370571) (lf 3154370571)) (lf 4094107701) (lf 66526426767385) (lf 3178821)) (node (lf 48932092846103) (lf 33539064438813) (lf 62129454243913) (lf 3408249)) (node (lf 1368227) (lf 14027399367) (lf 132506990739664) (lf 117658213859356)) (node (lf 1417261) (lf 132505178595473) (lf 16980549869) (lf 126456051843126))) (node (node (lf 1812127763) (lf 1396146674501828646) (lf 16980336853) (lf 3359063)) (node (lf 50029859659795) (lf 1532087) (lf 1080992019110232232) (lf 3473791)) (node (lf 56628540203047) (lf 99740291233316286277107722) (lf 134156727894194) (lf 113260301500446)) (node (lf 3288719399) (lf 63227757748243) (lf 3449251) (lf 138550948364346))))) (node (node (node (node (node (lf 1204359) (lf 1572965) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 133605092925651) (lf 3375385)) (node (lf 10134659219) (lf 101717107957927) (lf 1745053) (lf 3178841)) (node (lf 120407060603027) (lf 1433759) (lf 1630362445917470794) (lf 86871082516496)) (node (lf 127005338443943) (lf 129207314800843) (lf 66528306159701) (lf 128653464518686))) (node (node (node (lf 84122371432583) (lf 119860592590926) (lf 84122371432583) (lf 84122371432583)) (lf 132503030800529) (lf 1745107) (lf 3309863)) (node (lf 47832447000599) (lf 136902151184567) (lf 106994141352965631956762658) (lf 3457383)) (node (lf 2214846487) (lf 1745097) (lf 68726792478765) (lf 136349106503696)) (node (lf 11879653543) (lf 1712333) (lf 139104664330421) (lf 15436374118))) (node (node (node (lf 909820593553113227) (lf 14630559834) (lf 909820593553113227) (lf 909820593553113227)) (lf 133602810945683) (lf 118211661586583) (lf 3506487)) (node (lf 118208171532423) (lf 1414163272303001642) (lf 1612345298024710182) (lf 3482023)) (node (lf 10805813401) (lf 127007486173319) (lf 1135039063399170220) (lf 133051108442136)) (node (lf 58827831861259) (lf 62127843434573) (lf 136905574121656) (lf 128654538260526))) (node (node (node (lf 5301985287) (lf 136355146301546) (lf 5301985287) (lf 5301985287)) (lf 12148170901) (lf 1558297154224275482) (lf 3342663)) (node (lf 828746454143238280) (lf 11658617006051033448476) (lf 66528037642281) (lf 3219847)) (node (lf 1417379) (lf 15638012041) (lf 1990771) (lf 131951865233436)) (node (lf 7315365933) (lf 14027399313) (lf 8658067577) (lf 138550679928886)))) (node (node (node (node (lf 1335443) (lf 16241918066) (lf 1335443) (lf 1335443)) (lf 62125695688749) (lf 133605361377491) (lf 3408159)) (node (lf 14161207443) (lf 101717107859607) (lf 1135026967093543068) (lf 3473755)) (node (lf 120409073868947) (lf 12953526449) (lf 130307900334283) (lf 100065222246416)) (node (lf 127005338427527) (lf 1053962173398221003) (lf 68727597867093) (lf 138549069316126))) (node (node (node (lf 900812294115631238) (lf 131955220676686) (lf 900812294115631238) (lf 900812294115631238)) (lf 1466419) (lf 1745045) (lf 3326251)) (node (lf 30238650327047) (lf 136902151184565) (lf 133056343859362) (lf 3228009)) (node (lf 87971601793174) (lf 56630151028807) (lf 110016824881924623227781164) (lf 10200834072)) (node (lf 11879653513) (lf 1695823) (lf 2039929) (lf 16644333688))) (node (node (node (lf 918828892453707914) (lf 133055537627226) (lf 918828892453707914) (lf 918828892453707914)) (lf 6863008549520194945170) (lf 118211594469526) (lf 3359035)) (node (lf 7895918115861830975622) (lf 12685107371) (lf 127558852821158) (lf 3424627)) (node (lf 12953329817) (lf 1035945575462789254) (lf 62129722499121) (lf 10469269532)) (node (lf 129205167038635) (lf 132505178595533) (lf 70926889558125) (lf 138550143057966))) (node (node (node (lf 3288604689) (lf 138554572243056) (lf 3288604689) (lf 3288604689)) (lf 12685058197) (lf 14698504347) (lf 3359055)) (node (lf 32437673631771) (lf 106115557073053) (lf 132506789404841) (lf 3441021)) (node (lf 1482925) (lf 58829174317131) (lf 63228563054643) (lf 10603487262)) (node (lf 11611234445) (lf 1728595) (lf 3187075) (lf 117660227125306)))) (node (node (node (node (lf 581639) (lf 14362001475) (lf 581639) (lf 581639)) (lf 132503030849709) (lf 981902380739747986) (lf 3522847)) (node (lf 117108525703317) (lf 828762948696850582) (lf 6376054863) (lf 3514795)) (node (lf 8043618172539944263818) (lf 106115288670369) (lf 1062978719843958954) (lf 113259361976336)) (node (lf 1384489) (lf 1679437) (lf 139104933028083) (lf 12215148598))) (node (node (node (lf 614411) (lf 119861129461846) (lf 614411) (lf 614411)) (lf 63225475784723) (lf 52232775720983) (lf 3440943)) (node (lf 87421443301523) (lf 136902151184537) (lf 893029) (lf 3391851)) (node (lf 18144022437905) (lf 118211393167559) (lf 139104127639757) (lf 12886147096)) (node (lf 15637749897) (lf 114912858300615) (lf 13872528070710125199448) (lf 102266258800686))) (node (node (node (lf 3154370577) (lf 16107044965) (lf 3154370577) (lf 3154370577)) (lf 4094074931) (lf 66526426882121) (lf 3326269)) (node (lf 48929945346069) (lf 1548349) (lf 127008761233574) (lf 3342709)) (node (lf 352291) (lf 5973352521) (lf 13577380161131920359472) (lf 12886179868)) (node (lf 129205167022219) (lf 114912858284177) (lf 1711438235534524476) (lf 113261912113206))) (node (node (lf 936845489248239752) (lf 1499191) (lf 1794253) (lf 3490127)) (node (lf 50029725442059) (lf 1581239) (lf 136905372803241) (lf 3383707)) (node (lf 56628003282983) (lf 58829979607051) (lf 1666395090623021106) (lf 102265185058846)) (node (lf 15906218125) (lf 63227623530515) (lf 3326211) (lf 131953878499386)))) (node (node (node (node (lf 13355786375) (lf 16107044931) (lf 13355786375) (lf 13355786375)) (lf 132504104607917) (lf 5973385299) (lf 3227941)) (node (lf 17044108140563) (lf 66524279136281) (lf 1704096) (lf 3309923)) (node (lf 12684861589) (lf 680003) (lf 1941613) (lf 126453501706256)) (node (lf 3825606697) (lf 7315529805) (lf 139104664576181) (lf 1573027))) (node (node (node (lf 13624254603) (lf 131955757547606) (lf 13624254603) (lf 13624254603)) (lf 92487031301390908245950482) (lf 12617996333166656897094) (lf 3359031)) (node (lf 118207768879239) (lf 1531963) (lf 57731273252903) (lf 3342701)) (node (lf 10805829785) (lf 118210990497927) (lf 139104396091565) (lf 119856968712216)) (node (lf 58827831877675) (lf 13960339658) (lf 136905641238713) (lf 117659421818926))) (node (node (node (lf 5301854219) (lf 136354877866086) (lf 5301854219) (lf 5301854219)) (lf 7852204085) (lf 12691900403601361141784) (lf 3227973)) (node (lf 84628054252200188107210760) (lf 68723570860077) (lf 62129454243881) (lf 3424633)) (node (lf 1400995) (lf 15638012103) (lf 132506990739632) (lf 119857237147676)) (node (lf 4094009387) (lf 16174948557) (lf 16980484285) (lf 128655075131446))) (node (node (lf 3422740499) (lf 1396146674501828630) (lf 14698586269) (lf 3408215)) (node (lf 32437673615371) (lf 1532079) (lf 1117020816129196200) (lf 3506559)) (node (lf 56628003266567) (lf 120410416455883) (lf 134156727763122) (lf 117658348077086)) (node (lf 3154468903) (lf 63228026183699) (lf 3482023) (lf 1572931))))) (node (node (node (node (node (lf 1335431) (lf 15436611686) (lf 1335431) (lf 1335431)) (lf 11745452199) (lf 118211795902611) (lf 3490077)) (node (lf 14161191059) (lf 101717107957911) (lf 2072781) (lf 3359067)) (node (lf 120407060603019) (lf 864793395251757214) (lf 1630362445917470762) (lf 9663963152)) (node (lf 127005875314855) (lf 120410416439435) (lf 66528306159669) (lf 131951999451166))) (node (node (node (lf 110511187435657) (lf 13825253454) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607889) (lf 16443416787) (lf 3375401)) (node (lf 30238650327059) (lf 136901614297257) (lf 106994141370980030466244642) (lf 3506535)) (node (lf 2080595991) (lf 1745101) (lf 68727060930637) (lf 138548129792016)) (node (lf 12416524455) (lf 15906513101) (lf 1117027414004367540) (lf 15704342563))) (node (node (node (lf 42333143965709) (lf 126458467762266) (lf 42333143965709) (lf 42333143965709)) (lf 133603213631667) (lf 14430126278) (lf 3522871)) (node (lf 118209782210711) (lf 1414163272303001626) (lf 128108608643271) (lf 3539313)) (node (lf 10805813393) (lf 127008023044231) (lf 1974385) (lf 136349643374616)) (node (lf 90068884478223274941366282) (lf 62127843434569) (lf 16712007864) (lf 131953073193006))) (node (node (node (lf 5301985311) (lf 138554169589866) (lf 5301985311) (lf 5301985311)) (lf 16443154611) (lf 1558297154224209946) (lf 3162443)) (node (lf 828750302635278472) (lf 139100906021045) (lf 108807751488355205353373736) (lf 3375485)) (node (lf 1482915) (lf 1044949476249747592) (lf 64329148555347) (lf 133051376877596)) (node (lf 90673421238059478307651596) (lf 132505178546321) (lf 8658067569) (lf 12886425658)))) (node (node (node (node (lf 89070240874630) (lf 16644571256) (lf 89070240874630) (lf 89070240874630)) (lf 62125695688745) (lf 120410953375891) (lf 3440927)) (node (lf 12013756563) (lf 12282388647) (lf 6376087639) (lf 3490139)) (node (lf 120409073868939) (lf 12953526433) (lf 130307900137643) (lf 102264245534736)) (node (lf 127005875298439) (lf 981897982156300426) (lf 68727597867061) (lf 11677319203))) (node (node (node (lf 900812294652502150) (lf 133054732320846) (lf 900812294652502150) (lf 900812294652502150)) (lf 32439284441139) (lf 1761367) (lf 3457325)) (node (lf 47830836371463) (lf 136901614280857) (lf 133056612294818) (lf 3309929)) (node (lf 1318945) (lf 56630687948871) (lf 139104396091627) (lf 95667712540696)) (node (lf 15637815465) (lf 5436465223) (lf 66528306077785) (lf 16912449571))) (node (node (node (lf 918828892453732493) (lf 136354072559706) (lf 918828892453732493) (lf 918828892453732493)) (lf 8929043885775664726162) (lf 14430027926) (lf 3391803)) (node (lf 7896026202252887867526) (lf 103916399583387) (lf 1044962122311188646) (lf 3506547)) (node (lf 12953329809) (lf 1646665) (lf 13577380161132188991568) (lf 95667980976156)) (node (lf 129204227498123) (lf 114912858316945) (lf 68727329366077) (lf 102266795671606))) (node (node (node (lf 5436088337) (lf 136355683172466) (lf 5436088337) (lf 5436088337)) (lf 16443220149) (lf 120410684874907) (lf 3408207)) (node (lf 50029859676187) (lf 139101174472877) (lf 136904835915977) (lf 3473789)) (node (lf 98967590600866) (lf 58829979639883) (lf 1666395641519816786) (lf 10940039198)) (node (lf 15906218155) (lf 50033618231379) (lf 3195139) (lf 119859250413626)))) (node (node (node (node (lf 2617434119) (lf 14630469699) (lf 2617434119) (lf 2617434119)) (lf 132503030849705) (lf 1089988771796639890) (lf 3211553)) (node (lf 954862087250813074) (lf 1515577) (lf 6376054815) (lf 3162467)) (node (lf 8043618172539877081226) (lf 869298094524989600) (lf 129758144315562) (lf 117657408552976)) (node (lf 3288670247) (lf 5436448843) (lf 136905641320661) (lf 12482723875))) (node (node (node (lf 2885902347) (lf 14362124374) (lf 2885902347) (lf 2885902347)) (lf 32439284424723) (lf 48934106488855) (lf 3457327)) (node (lf 118207768879251) (lf 136901614182553) (lf 958565) (lf 3457387)) (node (lf 18143888220177) (lf 127007486189767) (lf 139104127639725) (lf 10201096216)) (node (lf 1400875) (lf 114363102478534) (lf 13872528070710125199416) (lf 12886327342))) (node (node (node (lf 5301854225) (lf 16241279077) (lf 5301854225) (lf 5301854225)) (lf 3557187605) (lf 66526426882073) (lf 3350935)) (node (lf 31338296188951) (lf 33539064504349) (lf 1908841) (lf 3252619)) (node (lf 417827) (lf 7047094345) (lf 132507057856721) (lf 10469531676)) (node (lf 6862972516324592599178) (lf 16174948559) (lf 1711438235534458940) (lf 117659958689846))) (node (node (lf 936845490254913672) (lf 31339772698647) (lf 2072795) (lf 3293523)) (node (lf 50031738724379) (lf 1581231) (lf 132506789159081) (lf 3408255)) (node (lf 56628540153895) (lf 99739700883462732043010058) (lf 134706483716307) (lf 12886196254)) (node (lf 1433647) (lf 63228026216531) (lf 3350935) (lf 133053390143546)))) (node (node (node (node (lf 11208417415) (lf 16643981379) (lf 11208417415) (lf 11208417415)) (lf 132503030833297) (lf 7852433491) (lf 3309861)) (node (lf 17044108140551) (lf 11511025036863824265240) (lf 1859683) (lf 3342691)) (node (lf 6936696433977169445004) (lf 811075) (lf 68727060930667) (lf 128652524994576)) (node (lf 7046832169) (lf 14027432139) (lf 134706483601589) (lf 13825064995))) (node (node (node (lf 11476885643) (lf 133055269191766) (lf 11476885643) (lf 11476885643)) (lf 92487031319405306755432466) (lf 12617996333166656897046) (lf 3408183)) (node (lf 118209782161559) (lf 33539064487963) (lf 1612345848116297798) (lf 3285391)) (node (lf 10805829777) (lf 127007083520135) (lf 132507057627309) (lf 126454038577176)) (node (lf 32438747488267) (lf 13960339654) (lf 16712106216) (lf 119858445107246))) (node (node (node (lf 5301985291) (lf 138553901154406) (lf 5301985291) (lf 5301985291)) (lf 7852236853) (lf 1794139) (lf 3293509)) (node (lf 101715631349911) (lf 68723570860061) (lf 66527500755017) (lf 3449251)) (node (lf 1466531) (lf 13490512009) (lf 132506990543024) (lf 10469810204)) (node (lf 3020251149) (lf 14027432081) (lf 139104597409980) (lf 131953610063926))) (node (node (lf 5570224147) (lf 1396146674501730326) (lf 16980336845) (lf 3424599)) (node (lf 50031738740763) (lf 1532063) (lf 1117024664621220008) (lf 3539327)) (node (lf 56628540137479) (lf 129206509478091) (lf 133605831098546) (lf 119857371365406)) (node (lf 1360113478899417126) (lf 102157552558725185994768402) (lf 3514795) (lf 13825998926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14aa43ac40d088d 0x8443db452b896a 0x130243cc71110ef 0xef243dc15302b2) (w 0x111a43ec3c106b6 0x21e42aa487f8656 0x220e37a86a09103 0x1a8c442c6df0c69)) (q (w 0x222607f8128910f 0x1b72445c3cf0779 0x12a4265488d8dbe 0x18c637a8630911f) (w 0x1fc2448c4d90b69 0x178a449c84701fe 0x1b6244ac6030de6 0x1bd437948978dea))) (q (q (w 0x193637a864c9133 0x58c32f86930c3d 0x17f4352489b8642 0x1b6244fc4c5113b) (w 0x22862f188999132 0x225c31e48a39122 0x229619583c0912f 0x3a453c1a909fd)) (q (w 0xcd41a183290702 0x22ae1cf83be9153 0xca2456c6f50d81 0x18521eac3cf07aa) (w 0x5ec0ff48af8c02 0x22ce1e183be9163 0x1bfa45ac6fd0bc5 0x185630a85e30c02)))) (q (q (q (w 0x113a45bc32b077d 0xe1c1e048b9817a 0x220626c88809177 0x22f60af824b001d) (w 0x16aa45fc3d9077d 0xb642e948c184d6 0x1542461c5e50b1e 0x113a462c20f09ca)) (q (w 0x22b435048c786b6 0xca2464c54f115b 0x232e1ad834b079a 0x177a466c2610499) (w 0x2042467c1eb03de 0x156a468c80308ee 0xe143b148d38a5e 0x15f246ac75d0eb2))) (q (q (w 0x14bc28848d78b2a 0x236e1eb849c91b3 0x237617c82f70ee1 0x1b9a3d0c7a1001d) (w 0x2e407048df8c06 0x238e362867291c3 0x19d2472c3e30939 0x17ec32046758d2a)) (q (w 0x182e46f860a91cf 0x3a474c48f0efd 0x1a1a475c105020e 0x17fc32846878dea) (w 0x193e375864e91db 0x23b434748ef8c1a 0x23c634386e691db 0x3a479c7b1001d))))) (q (q (q (q (w 0x1e6400748f58f3a 0x23de1e883288f33 0x127447cc4870906 0x23f61a083b691f7) (w 0x178a47fc47511ed 0x120c19449018df2 0x17f431b4903890e 0x45400481128c6f)) (q (w 0x4561e583288227 0x125c42149058ffe 0x125c41149078f1a 0x125c40049098ef6) (w 0x12543be490b8eee 0x3a484c9090932 0x18f2486c1090216 0x17fc322490f8dea))) (q (q (w 0x19fa322c61304fe 0x1bd433d49118dbe 0x183a489c6d90cf7 0x1e54007491591ce) (w 0x18e630086388f2b 0x1ba248bc47f0651 0x17fc30949198dd6 0x1924372861a8bff)) (q (w 0x23ec3f2461382c6 0x196c190491b8faa 0x1ec63d8816e923b 0x17de0b185f70c41) (w 0x112a310c5950b85 0x74428b491f881e 0x248e2ca857a9243 0x1192492c4a90a25)))) (q (q (q (w 0x19b2493c5f90d12 0xf8c481466d8dea 0x24ae37586889253 0x24be232892d8cfa) (w 0x1e1a498c5e50f19 0x203a499c78d1252 0x13cc48149358bca 0xefa49cc5c7126f)) (q (w 0xcd41df493b8682 0x130a49fc903127b 0xf5c43649418d46 0x16542df49439066) (w 0x251e2f4880e928b 0x19022fdc5fb1281 0x179c3a14885910a 0x47404c49418e92))) (q (q (w 0x1dc208ec26d085a 0x1df2136c7bb0932 0x124c41a48e991d2 0xef2474c8e9092e) (w 0xe061c089498796 0x252e3c58493109d 0x20c24a6c4d90985 0x21024a7c78b0932)) (q (w 0x3a420c78b092e 0x12843c249518f22 0x15824aac78912a7 0x14e428a48cb9196) (w 0x112a28ac37f0396 0x6a42b04407880e 0xd8427e4539834a 0x1bf24abc55f0aba)))))) (q (q (q (q (q (w 0x17f436146fd8d2a 0x7ac0f9851692b3 0x1ace37a86b292b7 0xb224aec345077d) (w 0x1b324afc2df0382 0x1bd436446cd8dbe 0x258e1a183be92c3 0x25963ec817b108d)) (q (w 0x259e28286b30dcd 0x1b2c4b4c6eb0c7d 0x237e46f86c892d7 0x246436d496d8baa) (w 0x1b9a4b7c5b70ba2 0xda44524971921e 0x25ce37185ea914b 0x25d60b180010c32))) (q (q (w 0x1e2a0ddc1bb0386 0x1bac36549778b06 0x16e421a827c92f3 0x180c2fc86d90c7e) (w 0x10d62f086c90d96 0x10c413e88970b71 0x178421a85730872 0x10d64bb878c8863)) (q (w 0x10e62f685eb0001 0xefa2f5c35b0699 0x160c2b945ed8042 0x181403580dc8bf3) (w 0x115c13f863d0c06 0xef2035c0a5053a 0x18ca06ec3c10bd6 0x7043e545eb8dd6)))) (q (q (q (w 0xf4c19446058ff2 0x180630086528c7b 0x12b231fc17b0989 0x193437344ad82c2) (w 0x17f62fe8642912f 0x25de01f80410a35 0x16ea218c5830861 0x14bc289497b89b2)) (q (w 0x25fe11c857492fb 0x1b2a48bc47b122d 0x1b1435b45eb8bd6 0x17f62fe86a48d97) (w 0xb1a4c0c4c504f6 0x70428449838472 0x1ad637586b4930b 0x156a4c3c6010589))) (q (q (w 0x5c4267498989d6 0x199e3718666899f 0x127447fc47311fd 0x26361c284709317) (w 0x175a4bdc5e112f5 0x21f4194498f8a3e 0x1ffa4c8c47308ea 0x264e40084950782)) (q (w 0xefa4cac29d101d 0x26661e88997866e 0xca24cdc335089d 0x266c225899d884a) (w 0x268602c8710933f 0x154a4d1c40d08e1 0x1b7c35149a58a3e 0x1ffc1e88904934f))))) (q (q (q (q (w 0x26a619a8328920b 0x1d524d5c4750651 0x266c3ff49ad85be 0x160c2df880e935f) (w 0x103c22449b18b02 0x1c4402c87b69367 0x4b409f8305136b 0x26e602c87fe936f)) (q (w 0x156c2af81af09f9 0x26f622888009377 0xe84020846d0725 0x1ffc2488802937f) (w 0x20024e0c37f0706 0x125423789c38896 0x11be02087ff071e 0x200c247899f1001))) (q (q (w 0x26fc4e0846f070a 0x27061a1845088df 0x11bc24c89b70eed 0x103c454844e936f) (w 0x1ffc225879d0806 0x22140ff48a9936e 0x29414e806b04fe 0x9fc4b885d480d7)) (q (w 0x171c2df82970b02 0x201c0bd806b101e 0xb7c1df833706ba 0x11cc468849b0652) (w 0x294097845f0bc2 0x1d5438887350382 0x4f43f387b70fa2 0xc14181813b027e)))) (q (q (q (w 0x2004485812d05fe 0xe141be88091152 0x1ae4db87ff08de 0x123c40083a1133d) (w 0x26dc3ff806b1006 0x11be4b4868880d7 0x264a442c1c10fcd 0x2672454c06b089e)) (q (w 0x9ac2d44969918e 0x26ba4b8c5bf0b8e 0x264e3bb890b0932 0x26aa4d7c06b0779) (w 0x243419e89ab88e6 0x126424a87771002 0x22a43ce89af0ffe 0xc0c3e8479d9006))) (q (q (w 0x1b242b98239121b 0xb7c2ea86e70c06 0xbfc3f346038bc2 0xfb44d886030d93) (w 0x1ac4d1844b101a 0x22a41ae84790eaa 0x11cc23a83291326 0x12541de87fe8c07)) (q (w 0x1ac46886031002 0x1ffa035c79d1006 0x1ae0358491135e 0x11cc401848f1385) (w 0xd6c1d28329084a 0xee2035c8a900d6 0x180e19a844708d6 0x11d4239832907a2))))))) (q (q (q (q (q (q (w 0x201c25088088f3b 0xb7c4b685729153 0x26c24b6c5e10472 0x1f9c24e896d06c2) (w 0x103440682ff0256 0x1d5422f88d107da 0x11d4239832908f2 0x12643bb80c70fa2)) (q (w 0x264e035879d0ffe 0x1ac4d7c12b0939 0x264c223835b136f 0x1e743ff84990eee) (w 0x1e7623984750652 0x264e26185fd04fd 0x200c24989b70eed 0x135c2e349b78f3a))) (q (q (w 0x271613082b89387 0x16fc2e181b309f5 0x24142128446938f 0x1e744018491136e) (w 0x155445684c29393 0xc143db48ad8bc2 0x273621585be9397 0x22b426b84d9101e)) (q (w 0xc143db887902f6 0x27241958341100e 0x24141ec83d71016 0x31c3e889b70786) (w 0x124424987ff0eee 0x1e76035879d1006 0x22b62f089670bad 0x1e74485812b00d5)))) (q (q (q (w 0x242e365850880d7 0x11cc482806b0939 0x20042478803092a 0xf4408a406b8f3a) (w 0x1e761eb83b6822b 0xc8400089730cb5 0x8bc11b89748cb7 0x25ce212844a92cf)) (q (w 0xca24dbc3e30651 0x124439e49c986c2 0xe9424e49cf8e72 0x1eec24a87bc93a3) (w 0x1ef424787be93a7 0xa6014832893ab 0x15e24ebc40d0895 0x276e20489d98856))) (q (q (w 0x170a4eec385076d 0x1c324efc5bf0366 0x278e3d989e180aa 0x4a24f2c3a108e1) (w 0x18324f3c4970146 0x4d409449e98dd6 0x16e24f5c5e101fe 0x1bda44cc5e31132)) (q (w 0x178c23189ed9256 0x1194237827c93df 0x196a237c3f70472 0x15e24f8c36b06e2) (w 0xea42a149f38952 0x27de111855c93eb 0xba4fcc51f0a09 0x6c44fdc01d06be))))) (q (q (q (q (w 0x27fe274856093fb 0x22244f4c9e90d11 0x196a500c0ff08ce 0x178a32dc3f907de) (w 0x28163628a038df6 0xf744db46a58d4a 0xdbc0778466936f 0x156c0f889f4940f)) (q (w 0x1a5445a4a098ac2 0x1b143464a0b8d1e 0xdbc28584630d6e 0x283607681288d6f) (w 0x283e38081330e51 0x1b3a508c3690779 0x1b3e347856f0d2a 0x19aa509c1b10059))) (q (q (w 0x41bc85f50cae 0xdfc29a8510942b 0x2866116857c942f 0x286250dc0570e15) (w 0x245413e4a198b02 0x287e29787cc943b 0x984510c53302dd 0x288e2e189df138e)) (q (w 0x17a42f28a1f0f8d 0x289627684cc943f 0x1bf43404a27830e 0x28a622086fd8bc6) (w 0x178a515c6151111 0x1d43854a2d8dee 0x1ba437586f6945f 0x1744518c5e30dd3)))) (q (q (q (w 0x198633083209467 0x289251ac6e70ba5 0x6260b785450312 0x4a2512c2910895) (w 0x1a9425f46158c2a 0x28de3e384d90d4b 0x28962158a250af9 0x90c4ef8a21138d)) (q (w 0x28e646685c29443 0x112c0458a219442 0x23ea51dc5970afa 0xf5c1de4a3d829a) (w 0x232646484be947f 0xf0c1eb87c709b2 0x127c223832b077a 0x28ec3e5842b0af2))) (q (q (w 0x1f0c28e8791144a 0x28ee2ab85be944b 0x2896512834d0781 0x1e442cb8a230af9) (w 0x1a0634a86809483 0x1eda514c0b11451 0x1ba42eb4a4391ba 0x75445e46e98bc6)) (q (w 0x1ecc5148a42948b 0x1f0c3dd832f0922 0x292617a87b6948f 0x291a51bca370f85) (w 0xd2c22387bd1492 0x1272525c7bf144a 0xf243858a4d8296 0x1bd4360854f0786)))))) (q (q (q (q (q (w 0x1a8626c84bf0d42 0x1a8c25f85af0ba1 0x1be437a86df0dce 0x1f342d7c5e30de6) (w 0x127c35087c70a5e 0x115c397842b0af2 0xcbc248851d1496 0x111c3de8a410f96)) (q (w 0x1efc51287bb0696 0x15c3b846a18f86 0x1bfa520c70b144b 0x178c1658a4b8c02) (w 0xb1c44b85d6949f 0x3c08787b505be 0x1d3c075822d011e 0x1f342be879111d6))) (q (q (w 0x1a84238847b0856 0xe2400746a18a3a 0x111c225834b0116 0x294617f877091d7) (w 0x1a86350850d13b1 0x1bfc323c6590c8d 0xa74529c5e304fa 0xb7c3a74a55814a)) (q (w 0x29661eb83be94af 0x112a52dc2df0dd1 0x1eda52ec4470042 0x29861268a5f85e6) (w 0xef41eb854502da 0x291c531c0050f22 0xc9c524842b0afa 0x1efc52e87bd0b96)))) (q (q (q (w 0xaa42e14a478d42 0x28842d787ca94cb 0x127c53187bb065e 0x1e4421585790afa) (w 0x172c00283270a3a 0x1f0c3508a5d0f7a 0x29744ea8a471492 0x240c3e645af8d42)) (q (w 0x29822d7c5af1443 0x15fc2cf8a490f22 0x142d7850d0af2 0xb7c16345af8d42) (w 0x291e1de87ba8d43 0x1a2a2d7c4730b5d 0xa0236ec6dd0dbe 0x12a44ec4a618c8e))) (q (q (w 0x12a451145af8b5e 0x1f2c2cb85790afa 0x16be3c885af143e 0x287e52e834b088d) (w 0x1ef2511c2a70b8d 0xea41944a638896 0x293a2d7c5af14cf 0x28143614a6981fe)) (q (w 0x4a2502c54f0d87 0xea44ce4a6b8162 0x136425f45af8b5e 0x29be488843e94db) (w 0x171a538c2830b85 0x29ce27884cd034e 0x133253ac2830af5 0x1eda53bc4f1030e))))) (q (q (q (q (w 0x109420a4a79861e 0x197632e832094f7 0x132c26680230691 0x29fe1a284d494fb) (w 0x229e26588a709a9 0xef2540c4e90b7d 0x3fc5214a838712 0xda428b4a858596)) (q (w 0xdfc1de4a87836e 0xca450f8a89822a 0x2a3607f82ca9517 0xca2547c5e71441) (w 0x5043db4a899512 0xe94549c49d1523 0x17442c089c6952b 0x144424f84bf0a92))) (q (q (w 0x1bd4373832f0742 0x1be436f86a30de6 0x1f1c54787c30bc6 0xbfc3da46f38b5e) (w 0x2c413c8771150a 0x136c0bf865b0886 0x127c0db84bf098a 0xda41b885110a2e)) (q (w 0x1a8c33986f30766 0x1b7c36286530cfe 0x1bfc37c86fb0cb2 0x1f043c787b90bc6) (w 0x274c3d98329072a 0x1ef454487bb065e 0x16bc3e38a8f1516 0x11d43df42798f86)))) (q (q (q (w 0x9e619482790ce7 0xca413c84870f99 0x19fe09d8a4084f3 0xeea13cca4904f1) (w 0x127c25f43bb8656 0x1bce07f84668d47 0x2522190c65f0641 0x99c2d5465f86fe)) (q (w 0x16ea37ac5790afe 0x5044e846f99142 0x1eec19786a48df7 0x17a42478a890d4b) (w 0x1f0c3e387cb09b2 0x9e42e586f5093e 0xca43398a8b0f7a 0xf341de42799442))) (q (q (w 0x66c273467386fe 0x1272450c4bf098a 0x157c3db89498622 0xca42d78a4987ba) (w 0xf744dd427984f2 0x7541488a389517 0x22c475800f0a2e 0x23ae3c8844b14ba)) (q (w 0x6dc1688a850f69 0x1a543474a39845a 0x157c18687b68d1f 0x27aa352c6a507ae) (w 0x190438586df0c1e 0x157c397827d07d2 0xc3415a80b10f6a 0x1a943db88dd05e6)))))))) (q (q (q (q (q (q (q (w 0x135c14b82830f66 0x27542df89c70b86 0x16bc22f88eb0f7a 0x8b42bc849f0f86) (w 0x190613c85970afa 0x1ed2352c10f08e1 0x292c2f146df94a2 0x27ae23987be91d7)) (q (w 0x9f2320c2790c82 0x53c3db4a4b8162 0x2a5e2158278950b 0x1b7e07780f70dbd) (w 0x119c36f84850e9d 0x1a2451c851706d2 0x1bdc32c86eb0ca6 0x9e42be85e30dfe))) (q (q (w 0xb1a329c5af152e 0x5b4126468991d6 0x23c08881d70606 0x145c23882d1007e) (w 0x27aa047c38508fa 0x274a23ec2790ca6 0x124c5214653943e 0x11f4329808f0f7e)) (q (w 0x16bc3c88a970afa 0x10c1c7408f84f2 0x1f3223ec5130a22 0x1f2c04785e50906) (w 0x1192047c2790c82 0xeca13cc5e313da 0xe841944641865e 0x12a428889d90ca7)))) (q (q (q (w 0x111a047c5af011e 0x13a42ad46eb8682 0x1edc0a7870a8def 0x23ae15285c28f23) (w 0x274e23286df0e9d 0x642255c1610955 0x584257419182b6 0x93e0af824e895f)) (q (w 0x7620ebc15d03ad 0x56c0c941d982ba 0x9360af824c8327 0x71a466c15f1199) (w 0x17a444841c782aa 0x164625b85909123 0xde21bdc31b06f5 0xc6c1bb43798636))) (q (q (w 0x7260aa81c886ef 0x164a273c4b309cd 0x55c11f4593896e 0x8f60ab823c847f) (w 0x14b20c0c1530301 0xc74200452d896a 0xffe18e83fe8803 0xcca0c1c1530305)) (q (w 0x56425243338632 0x128e0ac84a2894b 0x101a253c159094d 0x124c44449eb816e) (w 0x23162f488c49113 0x6ea4f6c31b1429 0xc6c4f841bb82aa 0x196e18e865a93e3))))) (q (q (q (q (w 0x20c4c0070311 0x17d400045f38be6 0x17be2f780008beb 0x58a000c5f10001) (w 0x186c0b145f18c32 0x186e30e81628c33 0x68a0b1c61f02c5 0x18bc0f341a38c4e)) (q (w 0x178e37f85e283cf 0x181a0f3c6c503cd 0x196430446078d2a 0x187637186968c13) (w 0x17ba30fc6e30c51 0x1b9430c45ef8dca 0x189e36b86988c33 0x1ab2311c6d70c45))) (q (q (w 0x1b5c00046298dae 0x186e36b861a8003 0x1a6a317c6d70cb9 0x1a4c33b46598d7e) (w 0x17ce34985f28cbb 0x18b2190c6930641 0x195c32a462d8cae 0x17d632b85f48cab)) (q (w 0x3a0adc15b001d 0x584007416782ce 0x5760ae800e82c3 0x3a0afc15f001d) (w 0x1dbc007416582ca 0x19de3d2800e8caf 0x3a349c7ab001d 0x1c2400746958f5a)))) (q (q (q (w 0x1e003816e801f 0x5ba005c00b02dd 0xc7c252400d801a 0x128e18f84a282df) (w 0x5ba252c31f094d 0x12c4251416f8962 0x129625884a48947 0x2802253c49714d5)) (q (w 0x17a444046978926 0x1a6e24b8a288d33 0x23a237c48f08dd 0x114c19046ad933a) (w 0x1b7c13c46bf88aa 0x1b5e244874f0d8b 0x1b8e04786ad07da 0x1b8c248865f0f75))) (q (q (w 0x29243e3465f8d5a 0x1ab42d7865f151e 0x197e35684750f7e 0x2672356c18f0499) (w 0xdbc32046e38742 0x19be495866e8c83 0xf0c1eb86410f75 0x5a427e85608dcb)) (q (w 0x26ec37fc54303e2 0x1a8607b86a08e13 0x15e23b7c2871199 0x10ac3d2c65f0956) (w 0x1eae19484250652 0x1eb6005800702bd 0x287c045838112a1 0xef21c0c44b14ba)))))) (q (q (q (q (q (w 0x1eec1e588818742 0xfb436b84911403 0x1e963d287bf0f56 0x122423280f70e9d) (w 0x28a62488a46942b 0x28e620a80930af5 0xc54523c3a90abd 0xc561ee89d10b86)) (q (w 0x1eda510c5e51441 0x271c51087cb062a 0x1eac3d28a210f96 0xc9c24386f4862b) (w 0x6741aa889a8f4b 0x16dc2da842303be 0x46c164854f0aa2 0x18044ac888d0232))) (q (q (w 0x1bc437786ed0c12 0x3dc26c851f0baa 0x28243a787c705be 0x1ee43e08489074a) (w 0x1f343e283950f1e 0x1eac25587a483bf 0x14ec4dd44238cbe 0x137c270889a8ddf)) (q (w 0x22541c089d489bf 0x1eac255857f0dce 0xbcc3da43818cbe 0x288616f87b70f4b) (w 0x12243a783810baa 0x108c2ca87cd0b02 0x17521c0c7ab062a 0x1ed2211c48914ae)))) (q (q (q (w 0x94427e8a5f03be 0xc9c48185ab02d6 0x1f2c2c0865f0f7e 0x15c46e41df8f86) (w 0x4bc0ef831489fb 0x1efa0efc7ab13a2 0x294236bc3ed0dae 0x1b5e3df86d70926)) (q (w 0x1b9c3438a291429 0xe9436b87b50846 0x1f341f687bf0742 0x1b5e36185528847) (w 0x108a514c2c10a11 0x16043d581df0b2a 0x2a2a0efc3150702 0x17a43e687c70a76))) (q (q (w 0x1eac1c0c7cb0bca 0x279c04d8a628847 0x176229dc5e1141a 0x246416484670a06) (w 0x1cba524c64f1256 0x4bc0a687710a76 0x292430689d10df6 0x12243a780f705be)) (q (w 0x1edc2f085810f8a 0x1edc17987b50f9a 0x1eac32f84230b2a 0x14ee0a78a408847) (w 0x8f4520c5f30c75 0x1e412b80a1013e 0x1dc408c872f0d2e 0x274437d812f029a))))) (q (q (q (q (w 0x140c07b878f0f72 0x1a8416485d9038a 0xb7c30486010dce 0x1d3c348868701ee) (w 0x1f143df8489142a 0x1ed43e683ed0b02 0xe042ca87b705e6 0xc540ef85e10846)) (q (w 0x1efc3d5865f0aca 0x16e4489843e80f3 0x95e07682c683bf 0x1e218ac37d0779) (w 0x1f1a03cc7ab08ea 0x9f21c0c3dd151e 0x3bc25344238c8e 0x1eae21289d88bb3))) (q (q (w 0x244e2bd84270afd 0x22d434786df08cd 0xbd43d949d986de 0x154c2538877142b) (w 0x290c36085ff0266 0x1b7c28f8895116a 0xf5c1ec87c70e16 0x1f141e189d90f76)) (q (w 0x294650884669493 0x1eec36f88b50d1e 0x1efc3e68a4913b2 0x27643dd4a498f8a) (w 0x29243de84470682 0x1eea524c7bf0f8a 0x295e24889d50dd6 0x10943df874f1492)))) (q (q (q (w 0x29262398483090a 0x156c2b081f10a85 0x27e43658a0294c7 0x2922535c7c50f8e) (w 0x292619480790cbe 0x3dc2eb88f108cd 0x165c5404a8b85be 0x2a6620286ea952f)) (q (w 0x2a543b880570f21 0x280452489d1152b 0x4cc30a4a019492 0x2a6e2fa86789493) (w 0x2c006800712a1 0x2a7e1f6857c953b 0x5c42694aa1845a 0xa7444c4aa389ae))) (q (q (w 0x2a9e07789e6954b 0x5340a4872f0e9e 0x147c3744aa9825e 0x2822374c7c50f8e) (w 0x115c5374aab89d2 0x147c36b4a6f8c1e 0x2ab618885608daf 0x17943e38a970f95)) (q (w 0xca424187cd0bce 0x1f2a557c0791402 0x1f343e385e51556 0x1e432f8903151e) (w 0x1e65008aaf0702 0x29221c0c3f70d89 0x26c46e870b0dbe 0x1ef450f844b07b2))))))) (q (q (q (q (q (q (w 0x12143a784250702 0x1f2419484730f7e 0x124c46e465f80f2 0xca423987bf0cbe) (w 0x13f4385465f8f6e 0x28061fe89f08d8b 0xfdc372866f08c5 0xf5c3dd836f0922)) (q (w 0x1b9619583b28cdf 0x2242524ca310ba9 0xfdc22b84650dba 0x112c04d86148dbb) (w 0x1cbc07786dd0f7a 0x10940a0814d0ee2 0x11cc3df84850e9e 0x1f3403c87c90b06))) (q (q (w 0x1f1c3e183290906 0x1b7624e87b7025e 0x22462498a930ee1 0xca423987bf0dba) (w 0x2a3e47884648dbb 0x28c232892d087d 0x1742549c3f708ae 0x26ec28e81290c16)) (q (w 0x2a4c3de844b0136 0x5343b8872f01de 0x1f242c184250282 0x1d3c24e812f00f2) (w 0x1efc24187cd090a 0xca43e586dd08e6 0x197c44887b70cbe 0x182e19484730f7e)))) (q (q (q (w 0x1ed416f86e70ba9 0x1f343db82f3112a 0x160c242865f8e9e 0x1f3403c87c90f96) (w 0x1efa36ec3290906 0x2940ef489194ae 0x290c55487b683bf 0x182c44886dc94af)) (q (w 0x182e1948473084a 0x249a36ec3810e9d 0x294c32f8a2d0ad6 0x26c36f828b0f66) (w 0x1d3c36e87bd0896 0x109424185c3052e 0x11cc3df84850856 0x182c03c87c90652))) (q (q (w 0xa2c44889c68517 0xca4215842508e6 0x19bc3e2465f8c16 0x19be50f847d0f7a) (w 0x10943e483d71476 0x12b43e184730f7e 0xca421580791502 0x118c34786a68dbb)) (q (w 0x1a9e1b7832f097e 0x3bc4f389e908c9 0x5040a687710e5e 0x1b744d74891825e) (w 0x2754249844b0ee2 0x1094305865f0516 0xa2e19484730f7e 0xefa305ca8f0ba9))))) (q (q (q (q (w 0x15ac232465f869a 0x175236ec5d50d42 0x5243db456b8ad6 0x26be28e8510924f) (w 0x1512372c6e5088d 0x2a3e28d89d583de 0x2aa43b84a938a22 0x17fc52b4ab18282)) (q (w 0x28c5374ab3916a 0x5043b883f71552 0x77a537c14d0e5e 0x16042b741df853a) (w 0x50429d4aa9893e 0x2ad6297847c8a77 0x1edc512c1411449 0x2244a84ab78e16))) (q (q (w 0x28524a8c44b14ba 0x19fa50ac583154a 0x14ec3db467f828e 0x14a4293889a954b) (w 0x29e653c85c29573 0x112a55dc3851525 0x23bc3504abd87da 0x3bc05082390252)) (q (w 0x1b7607b86dc957f 0xa2a560c0ef08c9 0x2a541454ac393a2 0x118a54acac30f76) (w 0x135c2ad46cf8d9e 0x2b161f684469587 0xe842884ac78656 0x2b2e1b789ee9593)))) (q (q (q (w 0x118a566c0b90895 0xda42314acf87da 0x17dc35e4ad18a22 0x2b4e48c85d08d7b) (w 0x13942aa819d0b6d 0x2b5e28f85d095ab 0x113c223808d0831 0x132a56dc33b15b3)) (q (w 0x2b7e19d8add89d6 0x1e9256dc32515b5 0x127c2b84ae18472 0x2b96095844a95c7) (w 0x16da573c33b0995 0x12a456f4ae98532 0xd741ad855a95bf 0x157c1b0855c95d7))) (q (q (w 0x2bbe05c844e95db 0x1582578c4050895 0x12a437a4af3844e 0x2bde018843895eb) (w 0x1442096c0b90259 0x9742c84af98952 0x10142bc4afb8b76 0x2bec2da4afd8b36)) (q (w 0x9042ce857a95f7 0x2c0634e84a295ff 0x2c0e29883830a21 0xdee1d9803506f5) (w 0x1aea582c32b089d 0x7c0c846298c52 0x2c2619d8446960f 0x23e57a8325011d)))))) (q (q (q (q (q (w 0x268a56bc58315ad 0xc8c2a24107820e 0x2be428d85af03de 0xd7426645af8952) (w 0x2b0c25f4b0b89aa 0x2be41d0847c961b 0xd1c2274b0f8952 0x2c4e2bb847c9623)) (q (w 0x11e43a782df1491 0x1f343e487cb0b06 0x2a561d68a949493 0x15cc23282bf0ba9) (w 0x28b4366892b1232 0x29243df83f71202 0x1f343e485830f7a 0x1272524c7b50f96))) (q (q (w 0xc944db8aa5954a 0x71a58aca4900f2 0x237407682c900ba 0x1f0c1978a36838f) (w 0x18b40e387b6946f 0x14a4293858d0cc2 0x180448c85d70baa 0x1ba428085e3145a)) (q (w 0x1d3c16f8b150f8e 0x1f2c3dc87c108f2 0x1e41a787b50f9a 0x19fc24e41c79492) (w 0xdc4031865a8c5b 0xda4567467f86d6 0x23e2d7808f159f 0x15440ed81970bed)))) (q (q (q (w 0x11f428e85451186 0x127c25284c30d3e 0x1f0c51b832f09b2 0x1e3c3e08501011e) (w 0x1ef43e687cb075a 0x1e419185650f6a 0x269c0e387bf1492 0x28b448c892b1202)) (q (w 0x2c543e38a0312b2 0x147c5148466811f 0x23c3e286e906de 0x71c3df87b50f9a) (w 0x1f1c51686b51256 0x2420a408f962a 0x297c0474197871e 0x71e316848c811f))) (q (q (w 0x1e2316c32f0879 0x115c50a4a2991ca 0x12743db814d0e5e 0x29bc3db4a158f9a) (w 0x223c3e14a498f96 0x286e1f28a1a94bf 0xf161e285270a9d 0x29be192835b15b1)) (q (w 0x2c5619184eb14c5 0x15ca58bc09b1579 0xb7c3d24b1987da 0x17543db84790e9e) (w 0x1f2c2c18a2d1232 0x127258dc7cd0f92 0x12344938b1d94de 0x2a5419183251636))))) (q (q (q (q (w 0x3fc46e4a95811e 0x28b449584650f4a 0xfb420687a58f7e 0x1edc24e835b088e) (w 0x14ec0478a9500f2 0x2c743de408f8f6e 0x11dc3a787bf0702 0x1f2404789030916)) (q (w 0x11f427584ac8703 0x1d3a54ac52f11a6 0x11dc3df848b13b2 0x27c4f84b1b811e) (w 0x119c09483f307fa 0x1dc439780ef08ca 0x1e3c3e0813f0296 0x21dc2aa43fd825e))) (q (q (w 0xff438583c9144a 0x1ef456d87c309b2 0x17fc34789591492 0x2a543e388b51406) (w 0x1d3c3df8b1b0f8a 0x122c23b849b069e 0xeb41c08903090e 0xe063e587c9011e)) (q (w 0x1ae429548779452 0x12941d9861d06d6 0x172c3e58a37065e 0x1f0c1c08565011e) (w 0x1ef456287a48a57 0x153c2aa81e30a56 0x223c3e184d90d32 0xf941ad89d90f8a)))) (q (q (q (w 0x1f2c24e83c306c2 0x11dc3df848b0e9e 0x238c047838100f2 0x21dc3e38a0312b2) (w 0x14ae50d80788703 0x39c07480850131 0x11dc55987be810b 0xe0234cc381011e)) (q (w 0x2c5c23247a59522 0x1dc4077861510ef 0x4bc516892b0f4a 0x11dc3df848b0e9e) (w 0x1a643de808f0702 0xe062778970811f 0x144428d83a913a9 0x1e962c085c08d33))) (q (q (w 0x6424eac0c51621 0x276626684cb0046 0x276250dc2970b85 0x133453985c70512) (w 0xfec05484428513 0x28a62988510944b 0x132a51bc4f30651 0x13bc5734a4989de)) (q (w 0xa9457087b29523 0x2b1621589709567 0x25c2570c4e91502 0x287a573c32509e6) (w 0x14c42ad4b11933a 0xda423586e49637 0x2a760d58a9c8dcb 0x171a58ec5350651))))))))) (q (q (q (q (q (q (q (q (w 0xa340c84b1f856a 0x113c268801f034e 0x168c15185c0851b 0x2c86026807489a3) (w 0x135c279854f0f8d 0x15c0268a2e9647 0x146410581cd03aa 0x2c8c3e3851d0aaa)) (q (w 0x135c279836506c2 0xd844b84a2f811e 0xf243c84b25864a 0x18c2fa866a8f23) (w 0xcbc512837b00ba 0x28bc50687b4964f 0x1ef422786e50136 0x4bc1e28791164e))) (q (q (w 0x127426b835d0f8e 0x1ee4592897115ce 0x11e43a787cd0f1e 0x17fc44a86c1095a) (w 0x1f2445a86810cea 0x11d414583810f86 0x140404787bf08e6 0x147c5914a2f9486)) (q (w 0x2b9c24e87c70f22 0x1f343e28b2512e2 0x11d414588950d82 0x28bc04787bf08e6) (w 0x2404366856e8f23 0x1efc23b8790945f 0x21de43b81288f23 0x16fc591c4d70985)))) (q (q (q (w 0x2ca615185c2964f 0x171a137c26f0b51 0x14bc27a855d0356 0x8a60f482289657) (w 0x12b445a868f15a1 0xc9c298897109d2 0xfdc0478ae70516 0xa2a568c7910f92)) (q (w 0x1eda596c325064e 0x15d42c085c31566 0xda4288849f0ade 0xa2c1d483f708c6) (w 0x2404366868f0702 0x1e440478b2d116a 0xf1c4f84ab38f92 0x26bc2e8854f0b12))) (q (q (w 0x110c261807b002e 0x2acc3e184ad065e 0x269c232846306d2 0x1b0437386810d1e) (w 0x135c44a88b51202 0x1f0456889710f8e 0x1f34596808f0f1e 0x5e3c887c907ee)) (q (w 0x14c41d084ad0a21 0x1ee1ae828b09d2 0xea41d084c70a21 0x117c56c835d0516) (w 0x1ef459689710f22 0x16a21e3c08f002e 0xf1c4e384fb02d6 0x25c456c835d00f6))))) (q (q (q (q (w 0x1e4422f80170f7a 0x274a00bcb2d011e 0x22d434783f70916 0x1ee00b87c90f22) (w 0x234a1e3c35d1205 0xff455b48d3936e 0x29bc24e848b0e9e 0x17fc3478903069e)) (q (w 0x1f243c8845f116a 0x5e00b807b0f7a 0x1b9c56585670ba1 0xdbc3e4889514d6) (w 0x1f143e3851f0f22 0x23c4b884e9002e 0x1ef203dc7cd165a 0xff6195832f15b2))) (q (q (w 0x26dc282851d161a 0x28b453589a70d6a 0x1ec3e184a11202 0xdbc3e4845f0f9a) (w 0x2cb43c880170f8a 0x23c277890300f7 0x23c00b84af0512 0x2284314852c8acf)) (q (w 0xd5c1ce854903c2 0xecc25f85050a16 0x28b433a89a70d6a 0x12841fe88b51202) (w 0x1ec2e585670f86 0x5c3e2836f165a 0x117c04785ad0f82 0x280200bc7c90f22)))) (q (q (q (w 0xfdc316407b87e6 0xff64db8b1a86af 0x2ca21abc6fd06ad 0x29cc4ec45498b32) (w 0x18a6209857e8acf 0x4a2144c4a90511 0x90c2be462d8142 0xfb450f46fd8b32)) (q (w 0xcac1978a5e8f23 0x15842998a9c935f 0x14f42ef49d38ab6 0x28e651c85789403) (w 0x5c03c83611549 0x1c2c542849c94bf 0x2c4c223470b8792 0x2a42542c323075a))) (q (q (w 0xd6c0e34a9d8952 0x14745428078838f 0x160444a86e70ba2 0xc8c59681c7002e) (w 0x1b9c2e8851f0f8a 0x297c2df8581112a 0x1f34047801700f2 0x12742958a42838f)) (q (w 0x17fc0e387bd14ae 0x71e00b87bf116a 0x43c3a782df0f69 0x1b94238847912a2) (w 0x2ac529452b881a 0x186c0c085f504aa 0x12fc26284dd0026 0x189c31187c3094a)))))) (q (q (q (q (q (w 0xd4334866b0b5e 0x26bc1d9837b06d2 0x147c3e2852b0f7a 0x17442ea85270a52) (w 0x24043738675134e 0x71c22f8895116a 0x15943c787b90f82 0x16fc2c085470f9a)) (q (w 0x5c52f85c7052e 0xf0c3854181811e 0x274c53141818302 0x13cc2df85c70b32) (w 0x2cb40c087c7136e 0x23c00b80790646 0xd8453c849c8303 0x5c03c85950b7e))) (q (q (w 0xeea00bc181011e 0xb7c36e408f86d2 0x71e1c283bc8303 0xca21ddc3410995) (w 0x7bc0eb452b86fe 0xc942d089c68b5f 0x188e1b483c08c37 0x1bac1a0842515b1)) (q (w 0x247433383788c4f 0x199e29b85de86f3 0x12fa335c3610b7d 0x1a6236ec4d7116e) (w 0x7407246e5870a 0x2b62010c34d0042 0xeda385c325066a 0xdfc514478f866e)))) (q (q (q (w 0x25462c185d48f83 0x26be27081770981 0x134a514c35d077d 0x1a3c2334a4389ae) (w 0x2af42324a57916a 0x29e61ae83b694bf 0x222a542c5970af1 0xe8c2ad488b86fe)) (q (w 0xf361e6863c954b 0xca41e984f314c5 0x2ace208844a8c7b 0x274a55bc4e90511) (w 0x274e2df85c70b32 0x1582568c08b1199 0x12ac3d54b0d8356 0x2c6e05888889627))) (q (q (w 0x1bfa594c3d31279 0x2a9453146ff8746 0x1bfe37f89ba954b 0x298a4fbc4ed13ed) (w 0xefa597c3bf06ba 0x135c5314b3187b6 0x22ce19588b29667 0x29aa0e2c1c50a15)) (q (w 0x1baa535c3bd06d2 0x2cd61a0844f011a 0x2cde27882b70b8d 0x1502524c3371491) (w 0xce41df4b39864e 0x2cf61fb843e9677 0x127259fc3f70879 0x5c3dd8b2d022a))))) (q (q (q (q (w 0xcd420884469683 0x118c49684429687 0x249e4938b40925b 0x12325a0c115077d) (w 0x23b41644b459102 0x2cb408a8b44968f 0x2d1649380170f76 0x24f250aca150f95)) (q (w 0x5c3dd8b2d022a 0x29aa5a4c4750516 0x12b437287c50942 0x2cb408a85650f86) (w 0x1f345a280170f76 0x29ac1c08a1494d7 0xa2c2b28b490f7a 0x1eec596811508ea))) (q (q (w 0x18f21c0cb45002e 0x4540e34a15838e 0x16d25a5cb2d14d7 0x223425f856f0866) (w 0x128448089a70d9a 0x2c5450487c309ae 0x1f2c2c18b4b0f8a 0xe045a487bd142a)) (q (w 0x4545a284750516 0x1f3400b87bb165a 0x1eec5a58b448517 0x28843744381802e) (w 0x249c3a787cd0702 0x13cc4e9863c8703 0x4541de46e98646 0x28a450447c5965a)))) (q (q (q (w 0x1e41c087c5070a 0x45414587c9168a 0xa2e00b87bb165a 0x10341c0c335088d) (w 0x249e2ed85be8f8b 0x29424e9ca290b7d 0x454245874f0dbe 0xa2c00b87bb165a)) (q (w 0x11dc3df88b50d1e 0x168c2e140178516 0x1b7e21583288517 0x224229dc53b0939) (w 0x14ec3dd489187ee 0x1094337453b8f6e 0x155c27487c3095a 0x17943e589b70f7e))) (q (q (w 0xf8c1ee8aaf0f92 0x1f342f387c70a76 0x27343e5466f802e 0x26dc33780170bca) (w 0x1f342f387c70a76 0xc3c2e3466f802e 0x240c1f286c48f87 0x19bc3dd87b70a76)) (q (w 0x1b162ce85de8cdf 0xca23ddc6010591 0x2942374a219102 0x524448874e88df) (w 0x1ed455f87b29123 0x4bc3df82f305ea 0x5043b8814d0e5e 0xf5c24e81490e9e))))))) (q (q (q (q (q (q (w 0x1edc33785e70f8e 0x1ba23dac0170f9a 0x1ed43e48079064a 0x17943e387cb07ae) (w 0x19bc00b87cd0bce 0x1c2c44887bc8dd3 0x19bc47d87bf0f92 0x170a3dac6e91206)) (q (w 0x1ed42ca8891861e 0x1edc374866f11f6 0x119c04784408f6b 0x1834307892b1222) (w 0x1ef422b8ab10146 0x1cbc3b880ef127a 0x1f2c3db814d0282 0x240c245874f0f6a))) (q (q (w 0x19bc37488fb0f7e 0x189e313861a811f 0x244423488a50885 0xfdc306860f1256) (w 0x189c3de8ab10146 0xf441e58aaf0f92 0x1cbc08a85e90f96 0x5043b880ef029a)) (q (w 0x1edc0a4874f0f7e 0x5c04783d70f8e 0x23e33786e911f6 0x1f1c313c473136d) (w 0x23c00b87cd0bce 0xacc2e3453b8a76 0x23c23b853a8cdf 0x179c50a87c68a77)))) (q (q (q (w 0x11dc23984750f9a 0x11dc3e646e991fe 0x14ec37487cb0bca 0x2ae200bc017011e) (w 0x1192047c58f0b1a 0x12a4453453b81ee 0x7c046815a8dd3 0x1ed61a1844e8e9f)) (q (w 0xe4a3e3c4a90a35 0x175a1e7c3c1079e 0x139455c47cb85be 0x19c3ea47cd89c6) (w 0x12242428328914b 0x294602b870c942b 0x1c006800b0f29 0x2ac602b87d4955f))) (q (q (w 0x2ae63b982f90fa1 0x24be59f83f7125d 0x1dca55fc3930779 0xe8c1c74b2d85f2) (w 0x64a59fc51b0a26 0x12a454741938352 0x22f43144a8f95f2 0x16642bd4b458f2a)) (q (w 0x3dc4af4b498486 0x2d3619b83289697 0x263a5a7c17b11b9 0x2d4616f895f112e) (w 0x15c2562cac50b7d 0x25ac13f4b538472 0x1d3c227496b8ade 0x17f42624b55888e))))) (q (q (q (q (w 0x8544ab45fd84fe 0x160c4b64b5782d2 0x2d66045815e92db 0x15e45adc2670499) (w 0x14942e94b5d8afe 0x2d86206857e96bf 0x10342bc82670afd 0x2d960ee897496c7)) (q (w 0x10345b1824d0afd 0x2c860b68b2096c7 0x132c26a81a90321 0x14425b4c33b16cf) (w 0x13522d7c51b0b5e 0xcac2624b6b8682 0x2dbe17c806a96db 0x2d9a5b8c33b0651))) (q (q (w 0xe1428d4b738682 0x5f40ba897496eb 0x5f6250856e82eb 0x145a5bbc2390ae5) (w 0x2dee1b48b798a3a 0x130230fc61f0be1 0x25e42b94b7d89ae 0x2dfe31c81fe8ae7)) (q (w 0x113a5c0c23904f5 0x12c44ba4b838682 0xd742274975863e 0x2de60db8b78970b) (w 0x10c220bc425082d 0xf4c59744318472 0x2e1e27484cc965f 0x2e2611782d90589)))) (q (q (q (w 0x2e2e24e84850229 0x3725c6c3d90939 0xef25c7c0030712 0x13cc2ad4b9187b2) (w 0x14dc17485de9727 0x277c46682610f5a 0x15ec2bc80930b86 0xe8c28d4b958b2a)) (q (w 0x15c3c343a38a26 0x19c3824b978e42 0x15438a4b9980b2 0x2e6e5cc87158ef6) (w 0x9b400b4b9d80ea 0x2e7e1e4855484db 0x1fac3bd80ed0eb1 0x1e1c07687649743))) (q (q (w 0x14cc2894ba38fea 0x2e9e3d58328974b 0x1eb446681cd0746 0x24c4ef85c304c2) (w 0x9b25d4c57b0af2 0x2aec17f82fd173a 0x15e404988cd1472 0x37c24e4abb8af6)) (q (w 0xd841798b850572 0xc941b283611576 0x144c0fa81f11752 0x7345d28b950746) (w 0x170c13087ad119a 0x15e404985bf13be 0x2e6c1364abb8af6 0x261e4c385e29753)))))) (q (q (q (q (q (w 0x1ffc5d5c0670eed 0x2c0038798975b 0x2c32b4799801a 0x12925d7c00d000e) (w 0x3447a4bb18c3a 0x23025d9c0070016 0x150a5dac57b1226 0x150e2ae8561074e)) (q (w 0x13525dbc02d01c1 0xcbc4004bb98952 0x12a42664bbb900e 0x2efe21585a6977b) (w 0x144a5abc53d16ad 0x15825e0c1cb0a6e 0x1a7c0b74bc3936e 0xeca5e3c5f7178b))) (q (q (w 0x27941c84bc986de 0x277c15c439188e2 0xab415980069797 0x2f3e02c8700979b) (w 0x177a5e8c9d10919 0x12843ed4bd38b2a 0x15061d4854097ab 0x2a7a0e8c1d1167d)) (q (w 0xc942464a9f8b02 0x147c3c24b3f8646 0x15062a085de97af 0x2f662258a5d0195) (w 0xf7e1ef83e50651 0x2e925edc1ef175d 0x2e6c3b84bdd8396 0x2f8626c855097bf)))) (q (q (q (w 0x1334265835b0a71 0x8945d744f789ee 0x26dc58a4be3843e 0x13a42ae4b15864a) (w 0xf4c10a8bde97cb 0x2f7e29e8aed07ce 0x240a5f3c4c7088d 0x6ac2e44bdf97be)) (q (w 0x13d42ad85610bb6 0x17262a385cb1266 0x1dda499c4f51619 0x168c2df4b0d85e6) (w 0x2fae29785de97d3 0x17245d7893717d1 0x2fa61b784668b93 0xd2a1f3c3e70651))) (q (q (w 0x2fb620c8ad9000a 0x28162f3851f1409 0x143455d8a710af5 0x12a453a8aba97df) (w 0x2fc60e0850694eb 0x16ba5f9c2f50eed 0x61c0c2824d0012 0x16645228baf17eb)) (q (w 0x2fde25485790afe 0x13325fcca73175d 0xea457c4bfb89e2 0x12a43d54bfd86fe) (w 0x13b45fa84cc97ff 0x2a3c0f78a45175e 0x2fd62548af90a36 0x12a419b8bfd174d))))) (q (q (q (q (w 0x3006225834897fb 0x2ebc0eb81851616 0x300e0218bfd0952 0x72c4ec835d1801) (w 0x9240458c0302d2 0x12a40028093048a 0x143c5874c0197fa 0xe0c5d34c0397fa)) (q (w 0x300432b833f1806 0x300616880430952 0x300e1a480050829 0x30161a384110cad) (w 0x301e19483831805 0xcfc23e84130cad 0x244c6028c070646 0x143c0218c010afe))) (q (q (w 0x195a600cbfd0952 0x65c604c4130716 0x302e03a8b98832f 0x30362bc85db0de9) (w 0xc9419d833f032e 0x30041d1851317fa 0x30041d18ba70952 0x167c5fa4c018952)) (q (w 0x244c2028afd0af2 0x299c5fac4a9064e 0x2be45fe80030692 0x2c7437a4c0f9802) (w 0x12a41a38c0517ea 0x1bd258ecc0115f2 0x12a41948c030a6a 0x2ff46078b1d17fe)))) (q (q (q (w 0x6225facc0115f2 0x10242bc859f0b36 0x1154317459b864e 0xdec21e866908a6) (w 0x153c360866d0cf6 0xfb403a87050792 0x13fc37a85e9035e 0xeac1d385350f0e)) (q (w 0x166c19483951606 0x29f41a484d7003a 0x1e043bc877d1212 0x2ff43bd832b0a02) (w 0x2be40f7851d0f16 0x117c2548c010a36 0xfc58e401d97ea 0x146c5fa801d1346))) (q (q (w 0x1d200ec4a91802 0xdee0ff8b9b0416 0x16743c685e51405 0x2ebc4ec82410af6) (w 0xdec31b8c0b034a 0x1dec0e9803b0ee2 0x6dc57c81ef0f16 0xd741ad8c010a36)) (q (w 0xcec5fe890906be 0x12a400e8b0b02e2 0xdee2098c0c8077 0x1cac1cac45703bd) (w 0xfb43a7808701ca 0x1dcc2d7824b0afe 0x17a40d38187030a 0x14bc2ce8787175e)))))))) (q (q (q (q (q (q (q (w 0x12a428d8af903de 0xbec2d741a78b02 0x115c0ef87730316 0x1d3c04380e50e56) (w 0x1bd446085e507da 0x28e42c081a70f1a 0x242401d865706f6 0xcfc1af8b0b0efa)) (q (w 0x2be400e83250676 0x2ff4254878b1802 0x146c0f78bf8803b 0xc8c19f819715f2) (w 0x16642cb8bfd0952 0x13c45ed403b803a 0x301c53e83a315f2 0x12a4602803b0652))) (q (q (w 0x742cc859717fa 0x13340118bf68077 0x2be40f78baf09e2 0x195a0d3c01d0952) (w 0x13344ec80230492 0xe8c1d081a683bf 0x742cc85970652 0x1b9c2e841a78952)) (q (w 0x144c2f388950a3a 0x77c5ee81cb0f0e 0x24245fc84a902d2 0x15fc0d384ef0676) (w 0x12a42c085990076 0xee3c6801d17fa 0x69e2bd82411575 0x29c412641df8952)))) (q (q (q (w 0x12a42bc857b0126 0xcfc1238aba867f 0x12a401d857b03be 0x233c492403b803a) (w 0x90453b8baf0a6e 0x12a42ca8b950af6 0x144c5f7851a83bf 0x740ef803b039e)) (q (w 0xa142e3433f8952 0x165c19484ef1616 0x2ebc0e783a3067e 0x77c01d824114ee) (w 0x159a19fc4a9003a 0xca4277837b85fa 0x16641268a450746 0x2400184a90b2e))) (q (q (w 0xcfc00e81df0076 0x74254833f1576 0xca419d8196867f 0xc5fe851b0746) (w 0x15fc00e81df0076 0x65e254833f1226 0x16640cb81cf17f1 0x77c01d833f0af6)) (q (w 0xca200ec4a9003a 0x2a3a01dc53109d6 0x167401d84ff0646 0x15ec4898599032f) (w 0x2be45b38baf0482 0xc02181d3039e 0x223c25484d50352 0x63432b41cf803a))))) (q (q (q (q (w 0x15e42bd81d70126 0x75a19fc5991692 0x24c1218657031a 0x65a1d3c5790af6) (w 0x2ebc19f83a70b3e 0x13540d481ef0a1e 0x73c00e888f0952 0x62c17d81d6832f)) (q (w 0x5b458681d68757 0x5343bb4535839e 0x23a41ca872b01c6 0x195c60484110efa) (w 0xeac3b98535031a 0x1e341f6874f0bca 0x9ac138859d0dea 0xe9c3c585810b3e))) (q (q (w 0x12a426a816d067e 0x65c57c81cf003a 0x145f98b6684e3 0x2ebc0e58427082a) (w 0x135444781a904e2 0x195a19fc4a9003a 0xe9e04983958d5a 0xca41c18b55067d)) (q (w 0x15ec48985ab09de 0x65c57c81cf074e 0x9c45d785cb039a 0x223c25484d50352) (w 0x9245b3433f803a 0xe5626a8395000a 0xda43c385e913dd 0x1e2c1f6819715f2)))) (q (q (q (w 0x1e342ca841111d2 0x104c3bf857b067e 0x73c0e583950afe 0x6a41388baf039a) (w 0x7444784a909aa 0x14d65ef855e874f 0x1dec3958a3d0eed 0x1b042db8b9f053a)) (q (w 0x7fc31a8631111a 0x1d43b987050422 0xd841b28657031e 0x1e1c27f83a70bd2) (w 0x1e342ca878b0a6a 0x15ec2bf8581067e 0x72c0e68771072a 0x9c45d781e903da))) (q (q (w 0x135c0db81cf032e 0x12a426a81a902e2 0x16420cbc01d111e 0x8342fb84590daa) (w 0x154446285bb0b6e 0x190c48789590db2 0x394395829d04f6 0x1db40fb8b67003e)) (q (w 0x17a426a81710f02 0x1d438240e58ee6 0x15442a7820b0792 0x1dec24888950d82) (w 0x30241c4803d0efe 0x3943b8818d0cae 0x8b4120826104ca 0x9442ce85790af6)))))) (q (q (q (q (q (w 0x2ebc2f4836106ca 0x14dc3c5878709fe 0x15942e581df0a5e 0x223c26a81a909ae) (w 0x144c28e851b003a 0x93201ec4a9032e 0x3960b6818b05fa 0x741ca83891739)) (q (w 0x1dc425481970a36 0xa6414d861e8397 0x7fc13d80330392 0x154436386390c8e) (w 0x1dcc03a87050422 0x1dc40e582bd048e 0x16ac2bd822d01ca 0x13fc192836106ca))) (q (q (w 0x14043c0876d0f16 0x13540d4817109ae 0x179c28e801d111e 0x76c0b6878d0f0e) (w 0xe8c2a281f503e2 0x12a40cb8513007a 0xf42778ba6807b 0x65c1d1801d111e)) (q (w 0x1eac01d403d8952 0x74447803d01cb 0xf625481970a26 0xec5d782451225) (w 0x223c26a81a9174a 0x12a40cb8513003a 0x165c37441cb807a 0x13bc19441cf864a)))) (q (q (q (w 0x14dc0e786f503bf 0x24c1228579175e 0x7444784d50352 0x12a40cb83a30a26) (w 0x16aa01ec1cb007a 0x15120e7cbaf0a6e 0x13bc0e7816d0b3a 0xf42bd89130652)) (q (w 0x65c28983a30396 0x7444784d50352 0xa4c227401d8952 0x128444f8a02807b) (w 0x72e1fb892c832f 0x1cca0e7c0f714ad 0x13fa122c7f908ae 0xc9c1f5426586c2))) (q (q (w 0xd7450f4271864a 0xd8c016433f888e 0xf5c1f48b9a872b 0x22c1488b5a874f) (w 0x244c202844b0af2 0x135600e87888523 0x21f229ac323165d 0x150a2b3c3230726)) (q (w 0x4c4316459189ea 0x111c1ae85c68b37 0xbec18187748b3b 0x86c1108aae8b3f) (w 0x187e4f187728b77 0x16ec316c2f705f2 0x1f544c587d88b77 0xb2318c4990926))))) (q (q (q (q (w 0x3a407180730032 0xe9459f848d085a 0x26dc1ef822a805b 0x21dc55387d680e7) (w 0x194409885ff0d1e 0xb407682c70e62 0x1d4411682df0fb2 0x121413987e508e6)) (q (w 0x1cc215842d0906 0xc2c18682f71292 0x5b40b582f30f9e 0xbe43b986310b76) (w 0x1b8c1de402d8622 0xc2e558870c84e7 0xb22ddc42b0b85 0x124c379402d85ea))) (q (q (w 0x190e2f389a48c63 0x2e4a336c00d0f59 0x17944a843d387a6 0x1ab62f3898e8cf7) (w 0x281a363c48f1679 0x124432046f38922 0x1eb62498ac08c83 0x2a9a43bc4971449)) (q (w 0x5644ba489f8262 0xde618d83789183 0x2d421abc49106ad 0x5a42c848cf8bce) (w 0x228e2f488a28b23 0x2b5235bc4910d6d 0x12cc3e6490f8bd2 0x23e25a808e8f9b)))) (q (q (q (w 0x137a0bac15302e9 0xeac14a44df8966 0xeae24a86a6852b 0x2b5a1e2c5e70789) (w 0x124456546a78bd2 0x25261918a94925b 0x72a497c48f125d 0x16ac2bd41cb891e)) (q (w 0x14088448f9226 0x8645e141118006 0x254625084c08b57 0x64a4acc3851321) (w 0x2a2a011c0230992 0xcbc261419386de 0x133458584fe8993 0x1864324829e92eb))) (q (q (w 0x217c26c8872853f 0x144402181d68c33 0xb7c33d46498a26 0x21f61c2887c931f) (w 0x269628983a30a89 0x1c005800d0d29 0x20fc2c188428d2b 0x27be1b7850a9087)) (q (w 0x15ba017c365005d 0x2efc500436587ee 0x281e26c8b9e9403 0x1c005800d02c1) (w 0x2916006815a944b 0x29e22d4c4270b51 0x16da52bc4fb06c2 0x103452e4a7189b2))))))) (q (q (q (q (q (q (w 0x1a961c586a494ef 0x190a53ccbbf0bbd 0x115c36343c98792 0x29e459c85a68d8f) (w 0x16842e145a78a82 0x2a561b085c69517 0x19ea553c2110e09 0x1752558c5e51462)) (q (w 0x1a3c3738465153e 0x1dea54fc8b5112a 0x743c24ac1865e 0x13c42e34acb8f12) (w 0x8e413e42b38566 0xfc02189a289e3 0x2b560a08734807f 0x1cec24b872b093a))) (q (q (w 0x11d42398329127a 0x124c56a872a95af 0x2b5656b873d093a 0x1cd256bc93f0e91) (w 0x1cf4249872b05f2 0x1d1a56acad511fe 0x1cc439983ed12da 0xc0c17f8447158a)) (q (w 0xd6c1b088750e8a 0x11e439484990e56 0x1cec23a84730652 0x11dc3a48739092a) (w 0x2f3a24acad5139e 0xc1424e872f027e 0x2b5439c84990e56 0x1c0ae4495892a)))) (q (q (q (w 0x5ec3ea496d801a 0x2a2c19449cf9052 0x2c76076875c95ab 0x7fa597c4e913b1) (w 0x1e922f5c5710bd6 0x1b3430747a589ae 0x2cf602c870e9673 0x157258ec0ff1639)) (q (w 0xc4e49c8313126e 0x15725a4c5bd0bbd 0x24e41898b49061a 0x1a5a189c937124e) (w 0x267452e455d86de 0x2c4050873a933b 0x264e0bd89929693 0x2d463e781c10fb9))) (q (q (w 0x1d2a5adc09b0895 0x1dea5cec0f701fe 0x1d4a5cfc4910926 0x28c3eb4ba781de) (w 0x1bca5dfcb490e62 0x1c33b4bcf9256 0x1dd233bc00b001a 0x1e125edc70f00aa)) (q (w 0x1dfa5eec71f00aa 0x2dfc2f14bdf80aa 0x2f7e5ef871896ff 0x21d25f7c3db0ac1) (w 0xd6c43a4bf586ba 0x57c1c3833e97ef 0x21d42be84c70116 0xca421587ab14ee))))) (q (q (q (q (w 0x27944eb89a317ea 0x179c5014bf9881a 0x3006058827e97fb 0x2d960ff803316c9) (w 0x166a601c297062d 0x8dc1404c0581da 0x66412e8162980f 0xa8c065425d896e)) (q (w 0x30260048003055e 0x2dda605c9e90f59 0x21e44054b7787ee 0x303628f8bf090f3) (w 0x15f2607c0090499 0x4f424e4c11848e 0x2d1e5a384669827 0x305638b80550ef9))) (q (q (w 0x146a0edc1db1349 0x1a740b74c178716 0x160c2c78bc69833 0x29fe0c68a7e9837) (w 0x307614d82990bed 0xef260fc17b0981 0x1b2c2834c218a1a 0x1d3e1c3874e9847)) (q (w 0x28fa612c0fd0871 0x6145fd4c27870a 0xabc2e141858952 0x147c6118bfc97f7) (w 0x30ae1f4855e9853 0xefa3ddc7bb0bc5 0x12141ef4c2d95d6 0x4bc24e4c2f893a)))) (q (q (q (w 0xc54239863c9863 0xf5c609463d87ae 0x15fc48984149867 0x26c0b88280986b) (w 0x175c2818466986f 0xfb42c0860a9873 0x30ee54b89b68c17 0x30f62cc82ad0b85)) (q (w 0x10e261fc3df0939 0x6dc1044c41815a 0x311615f8a529887 0x164a623c59513bd) (w 0x160458c4593883e 0x31262798bc29633 0x29c216dc2db0be1 0xbdc4004c4b8bd2))) (q (q (w 0x313e1958b22989b 0x1304262835309cd 0x31461f4849c89cf 0x49c1404c53827e) (w 0x309607c8c2498ab 0xb740bc81730be2 0x293c1628b8918aa 0x315e2f186010c8e)) (q (w 0x2e3214dc29b1181 0x208c38b8c59829e 0x310238bc06700aa 0x1c5c3de4c41814e) (w 0x1c5e62688010efa 0x1c5a3dec1c1130d 0x15d238bc80105f2 0x1b5425185710b26)))))) (q (q (q (q (q (w 0x164e2f885f70c3a 0x15c236ac4a91729 0x1a740b184a30b0e 0x18402d85f2930f) (w 0x316e049824c989b 0x127262ec52f0abd 0x2efc3be4c5f827e 0x318e626816298c3)) (q (w 0x240a632c3d70ac1 0x31a609e8c6791ca 0x240a635c2b50b85 0x145a636c49d152a) (w 0x28da637c1e903e2 0x14fe2af85610a7e 0x14fc1f0c3e107cd 0x28de0e082c487cf))) (q (q (w 0x2bfa638c4a10ae9 0x1af42964aff8952 0x15062d185408d7b 0x128451686b50a15) (w 0xf640a3849c98e7 0x31de09d8b8a98eb 0x2612314c2490c51 0x2844284498586de)) (q (w 0x31ee1f2890298f3 0x31f624289b70939 0x1ffa11fca41047d 0x19c3ac4a4180ae) (w 0xc6418e844298ff 0x55c040823e9903 0x2c450e84a6847f 0x3216033882a9907)))) (q (q (q (w 0x1d2a643c32f0c7d 0x1543904c8980ce 0x323602a87269917 0x1c8a647c0550e05) (w 0xfdc3d64c9180ae 0x325602a87249927 0xf6c27a82250ac1 0x32664528772992f)) (q (w 0x1caa4cac9950e69 0x326e2178bbf014a 0x2e921d7c3af0ffd 0x26e43884ba5839a) (w 0x327603387889373 0x1c8a4b6c00b12d9 0x168c5fd4c9f80aa 0x328602a871097f7))) (q (q (w 0x1b0c2aa4ca38eee 0x329602c87188d87 0x1132653c0670f0d 0x4845cd434b8696) (w 0x1fac03387749953 0x32b602a870e9957 0x1d62657c22d0d11 0x171a658c82501ee)) (q (w 0x2c43ec4cb389d2 0x99c3364835906a 0xc0028116996b 0x32de07f87ce822f) (w 0x1a22302c60510c9 0x1ec2324cb98472 0x16642e14cbb88ce 0x5ec2644cbd855e))))) (q (q (q (q (w 0x32fe21680e08993 0x3306415851f1059 0x2c003800d0d25 0x8e41fb85749987) (w 0x1e8c40b889a998b 0x24c46647a3908a 0x17ca049c5790af6 0xa8244dc1010206)) (q (w 0xadc5d946138c26 0x1ede5d687b6998f 0x29a22e0c5990b81 0x8b412387e70382) (w 0x29a60e08a8c848f 0x17421afc35f01cd 0x7a44b648f191e2 0x25420d7c1af151b))) (q (q (w 0x19c3c24cc982f6 0x3336033877e9997 0x333e336800d1869 0x20b2668cccd1049) (w 0x2a9c3c34ca7994e 0x334e3368c34954f 0x8aa66ac0ed12bd 0x1c0a115c16b02da)) (q (w 0x1e1a66bc70f01da 0x28946694cd99916 0x14bc4fb400d801a 0x19c5d0861493ef) (w 0x20cc66085d699a7 0x337603387fe99b7 0x25e08f842d012d 0x20a208fc66d1245)))) (q (q (q (w 0x14bc3244cdf80ce 0x32ac4448cd099c3 0x7d41c7851899a3 0x2142025c1ed0096) (w 0x1d20f6c7fb01fe 0x3fc38740498092 0x146609480550e32 0x2e6a467c8cf0eb1)) (q (w 0x7044334ce3877e 0x1d3c47e4ce58ff6 0x229c13286eb15b6 0x1d3e4ba83410776) (w 0x2912453c1d50a35 0x199a003c00b000e 0x136437c466785de 0x88c2768542948b))) (q (q (w 0x8340b1454382d2 0xbc6178831699cf 0x1d72361c4d90d85 0x28ca674ca0d1112) (w 0x1ab44254ceb8a3e 0x10602080dc99db 0x33be39280591061 0x21e2017c1b5005d)) (q (w 0x54c12e41b583ee 0x21e613a8c9a84bb 0x2f825e4c4911791 0x5b45004be18bd2) (w 0x306e0ac8c1a9403 0x312264dc1431719 0x50c6174c49864a 0x1af625a86bc8287)))))))))) (q (q (q (q (w 0x2fa24b3c15712cd 0x12dc60d4be98922 0x1b5e2f386d69837 0x32ea1f3c21f07cd) (w 0x124c12344918922 0x32ee0f7896c848f 0x1e0a678c4d70ac5 0x115c3804ac19582)) (q (w 0x3b46564cf38e4a 0x33d602b8738995b 0x1e0a67bc0a31419 0x4d439e4cf980aa) (w 0x1c0a67dc77f0e32 0x283c3954703826a 0x1e1c0988764941f 0x283c098870299fb))) (q (q (w 0x230c2588bc68e07 0x230e28f8c0d118a 0x2692462cc811029 0xe540744bc783e6) (w 0xc0400b4395893a 0x33f667e87429903 0x33fe0a0814f1735 0x1a1c1638aa10a75)) (q (w 0x2fdc24e464d8c9a 0x103450f4687967e 0x5040a78b969543 0x340611686a0972f) (w 0x2dac5c181a90e9d 0xb7c12b43bb8776 0x1d14098876684af 0x25ce4b983de8e9f)))) (q (q (q (w 0x2dc2584cb090651 0x218a681c44f13a2 0x218e3b387f719aa 0x127252cc34114b1) (w 0x4dc3824cd5874e 0x1c0e3818a0f0e96 0x283e39580570e01 0x34165ce8b1d0efd)) (q (w 0x15f2683c15d1349 0x10c1de4d098856 0x1fac51588248087 0x34360e98c169a17) (w 0x2022638c3f718e1 0x343e403880d032e 0x34463f38a2b0eed 0x2802689c6ef0651))) (w 0x7ae670897d03d6 0x68ac3cd077d 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600871),(5,98967590600843),(6,8966099522201434030248),(7,657604719695413264),(11,11677712430),(14,1094503917570736158),(16,69521130735134064464044180),(17,128106460790951),(20,954875282531164297),(22,12953460790),(23,128103306305670),(29,8892398125847945208020),(30,118210789040295),(31,1094495120404078731),(32,8486466158036507517062),(33,114363102224523),(36,7674638263315078406280),(37,581900130816645208529855160458),(53,1572959),(57,7822360836893427728552),(60,133604085973038),(61,2332724719933924086383570313297926),(66,64079857652130375701569672),(71,2535600817311215543840439949131810),(73,9003105606937009922230),(75,465519862336850895076083253388),(110,1035945575932575878),(114,73451135939714570308608226),(131,8966104026352293486731),(136,837756402579759239),(137,981886983952629915),(138,14228791503),(139,981886983952621703),(142,12684796050),(143,76473745663672969002844328),(150,968361891486449817),(161,10537345169),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(177,14905419600110310195234),(178,95117554827398),(179,99515601338502),(183,194621209362531),(186,2089335797133173826439968242941962),(190,13651113095330943262802),(192,63145348290971402350547985950191345693),(193,10847144907794660253702),(194,9187573052624927580329),(196,623993417178057513059625566343),(200,819750800968704134),(201,2596457946922180315549132560752669),(203,38689869460746878073749542),(209,124523196595302106745061384),(211,9187577560622870315189),(215,128105185681579),(218,1080969473349263407),(221,2170465435547780508135207559380998),(226,13355924648406880313355),(227,129207314809039),(228,10994736881380184383498),(229,4243161012353010024470),(231,4722789871267363643421),(232,71032730812578761746538634),(235,837765199746654346),(236,1053944578930204810),(237,9298240006267967193133),(239,1121524415823773900),(243,128452353101016640017219596),(245,626472622208528154501192302766),(246,9298140900131283918875),(276,7084346957107501006992),(277,1080963428250927248),(286,11289920813158069854226),(287,282270278373146871828672757766),(290,9150422813659485626426),(291,4929100957977402257311998371291167),(294,837769598330101906),(295,1089971177462849682),(299,11585118260681968443421),(302,1819518574713471015),(306,1117024664621293736),(310,113261375897646),(311,1135041812513849533),(312,1080981022584717456),(313,116012437070024),(316,576512435457507354),(324,9187573052624995147950),(325,139104932528309),(326,70126220951342272520593582),(328,1094498968695120058),(330,571983915489858026226276548746),(333,2454416691398852932159992309563398),(335,247605237042488134778759692312),(345,136904701386921),(365,960671695881713977011655163933),(376,5111645121197224928264901618827420),(389,927841588460568607),(393,139104932995265),(394,120410483581133),(400,14942313105852063088706),(409,12027664488512367419398),(415,1049465171444646094),(421,69521167673662057521266822),(427,38689869442725882091987023),(431,7416487435122894905494),(434,13651113095330339184727),(443,12175256455500821782538),(444,262473514573395310948597170186),(445,9187523510829667803318),(448,118211594543305),(456,8634062630277010899082),(458,55616786528941771397922950),(465,129207784546474),(467,132505178193967),(469,264950604278852041168223092815),(471,113262583226439),(477,74962330121229603585056975),(482,13577366650333038239821),(483,16980451527),(484,111225787599529898527817745),(486,132505379938511),(487,70730204169238078947467402),(489,1121528814205788361),(490,116562259992721),(495,14228791441),(496,132505379938449),(499,1121528812594897041),(510,1085496718383546573),(511,12470404365078758055954),(512,12470512453668838203410),(515,118211795402899),(523,133055269986450),(529,1950089428668399638),(536,309521584070567438007828676663),(538,9298275992726473170974),(540,14351864145614343323654),(567,284753715308032908034016755737),(574,8707921672962785788108),(583,9298276039463032750258),(584,7017998479299016757760075512365062),(586,10201325592),(593,194620672491619),(594,194621209395299),(595,10551929453568162258970),(597,15705358563),(598,16242229475),(599,16242262243),(612,108202698242195238399959087),(615,1044962122311188519),(616,1139547610493149365),(618,1058472916629209118),(623,2454431560583041301546289728946210),(627,891425031574052344718489354278),(632,11437499272096421175318),(635,1085494518957547689),(638,106108174057489),(650,8670987641972487217325),(652,5801308944721869864786460504481814),(661,1058462474557808840),(662,13429788193594314162220),(666,1135039612953682121),(668,132505111175335),(669,12765570287405265018909),(671,9187564032779745624237),(672,76473745650166568704188588),(673,9298244509318174482601),(676,136905506611381),(686,32342123337929553864810518),(691,1053962173465305226),(693,114852675792885822152736819),(697,1878064824006098994),(712,9298280541963685331113),(713,4125806661722910743014263376384913609589063714),(717,86441664338046867269173273),(718,1121514518809747640),(719,12281397278),(723,626472622208523650349258932396),(724,1135041812513841332),(725,1085495067773624465),(727,8670987639222433071242),(733,16711852216),(736,1121529913448792245),(740,9335174030106943537182),(748,86441553801710807428620317),(753,28992077918),(757,287236849347309189185243791398),(758,114363102060679),(759,14499438098204019736582),(760,14315123789751604543522),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,13651153631026661179442),(765,1896072624640409638),(766,31133455732197912253612054),(767,3514655),(768,3547451),(769,986406529854464201),(770,9150639005139001606187),(771,3514653),(772,3547421),(773,606654394809750490895757049882),(777,297135834677144667480610062360),(778,4722789838828884672534),(780,9298276032309361516649),(781,1139547611030405333),(782,3187043),(783,819750800297426998),(784,139104933011640),(785,13893156939),(787,16175030481),(788,1094498968963309715),(790,106115087073334),(791,14647165200672710262850),(792,1558295503815794719),(795,3481903),(796,3547439),(798,9298280541963685683407),(799,13208332681418425950255),(800,100949254004974105169363023),(801,13577366650333239574576),(802,1292563883072208918),(803,3547447),(804,8707921672960638042284),(806,8377239354493023089999500712058906),(807,3416379),(809,14228742344),(810,3350845),(811,711649014735487006),(812,3285347),(813,2028466291749516060052333485178886),(814,3318099),(815,8486466158589753491590),(816,15052993570294320398402),(819,1139544861915488429),(821,136905573933257),(822,98968060395688),(823,136904768495785),(825,132506923425997),(826,3514703),(827,1035926881885814886),(829,1711436585998639164),(831,2028466291749516073564784185065503),(832,3514711),(835,9298253506070055223452),(836,4722789854223926706202),(839,3514715),(841,1080944184179867760),(842,1116991675178483832),(843,3357640720225304567830),(844,1135039063265132746),(845,4722762847470307696671),(848,11585118278274758623261),(849,1612413468148555846),(850,1058466323049701515),(851,14020088512500852465771),(854,1711436585461702716),(857,3383659),(858,3416427),(859,3948044634570608992298),(862,307042983687456028022492430370),(863,122408203798455938494070850),(865,38690090848697360352673840),(866,1139544312226742453),(867,103367622207080622914215958),(868,12886204474),(869,3481963),(870,3449203),(871,35063091961365645899743306),(874,9335174031210683621558),(875,4612194984015461744688),(878,13208918209852317950050),(879,16443343048),(881,14161633480),(882,9298240006267967594703),(884,74962367014719950362837190),(885,127008023134415),(887,76473708761179823231574216),(889,12765628834200219279389),(890,9298276039463033012434),(891,1121528814205984976),(892,4722911475605470642232),(893,13758898335),(894,1121529911972421813),(895,623996742093032377856596467912),(897,711654513233231905),(900,623996742093032377856596476104),(901,1089990971021189321),(906,927828394321231919),(907,1753174),(935,8928926776787827171359),(951,837771247530205330),(967,1040445877025063113),(968,1035946125621264467),(970,819735405792378934),(972,837768498281513018),(974,132505044336838),(976,963850593868234838),(977,539769061058762446553242501160),(978,136901546647657),(981,16309305557),(982,1558295504352436253),(984,1135006073687965820),(986,118211392749703),(987,113262583988382),(989,4722789854223926640666),(990,38689574254271261716135983),(992,1085496717980852429),(993,136904768495777),(994,1094495120404373705),(995,1094503917571096746),(997,14020102025498287628317),(998,2535600816102142132265419658395682),(1050,8043744286519219970071),(1056,1117010365936238687),(1057,9298249001915302977622),(1073,6369275849254661976053983750774815),(1082,133605361377478),(1083,12618090908207934595091),(1084,711652309847171095),(1085,196819561537571),(1086,129207314800841),(1087,14430126151),(1088,13960339661),(1089,3383655),(1090,864793390217551915),(1091,2941231),(1092,10551947470165694996502),(1093,129206509478033),(1094,3449209),(1095,1094503917638443206),(1096,136905573802145),(1097,8486484160886587252763),(1098,27717009502),(1099,3121467),(1100,4722911482202540408888),(1101,122407096840672632358789126),(1102,3481959),(1103,10551947485558790660121),(1104,7302553858654636807934968194465862),(1105,4464634545523806421080),(1106,927841582420713503),(1107,1058470170803527819),(1108,1053968769527734371),(1109,113813212455110),(1110,37782916841616125547069500),(1111,3547423),(1112,11142297321521979711530),(1113,13892198471),(1114,28723642462),(1115,13960339527),(1116,118210788794503),(1117,120410416398475),(1118,1094477525801844870),(1119,13893157009),(1120,29922832695026112912244742),(1121,34714767716475112885402438281566097306805923577890),(1122,1540348726613663766),(1123,118211527385238),(1124,316946806196426614562297086022),(1125,72846340956976084891861126),(1126,837771247731761298),(1127,4178562653427602455024767401844762),(1128,12885917786),(1129,1139543212648366292),(1130,7490080713748104462364),(1131,1139547611231568050),(1132,1139543212648317130),(1133,16174932128),(1134,12952387614),(1135,3121523),(1136,7932820615056929751176),(1137,3481935),(1138,16174882976),(1139,3449143),(1140,119861130018911),(1141,136905573802167),(1142,2842939),(1143,2580767),(1144,1562819447831298156),(1145,1134987379708313724),(1146,105562915291270),(1147,116562259992780),(1148,16980254927),(1149,16980238496),(1150,1040449725382910154),(1151,14698553551),(1152,28186771550),(1153,2072776),(1154,116562259869774),(1155,1135024764445753439),(1156,117661569892447),(1157,1914089222441615402),(1158,12886204470),(1159,113652604392412726822567977),(1160,3449175),(1161,133605831123122),(1162,2547999),(1163,16980336840),(1164,3416445),(1165,819743101433790518),(1166,14315123807345938333762),(1167,120410952876179),(1168,1062978718233223343),(1169,1139547611231699122),(1170,1094504467595583658),(1171,139104932962536),(1172,16980517073),(1173,3416411),(1174,576519582283087951),(1175,4243161012903638253594),(1176,1134993976173994014),(1177,1121528812326559913),(1178,136352327803005),(1179,139104932995305),(1180,139104932995256),(1181,127008023118031),(1182,118211460325577),(1183,139102651023567),(1184,1135039057694302232),(1185,1135022013384884302),(1186,139104933011688),(1187,136352327802993),(1188,626470808782878213465190285513),(1189,1117012564959494239),(1190,13208413754460270542886),(1191,1117005967889727583),(1192,13208386729564038815782),(1193,8633787858466026315806),(1194,8929278060856559296542),(1195,9150670557827942449320),(1196,15772377295),(1197,129206173802669),(1198,127007553347719),(1199,94905289007684416478355482),(1200,3383667),(1201,118211460325511),(1202,8486484158686758821927),(1203,2028404386284037923462673126735878),(1204,968389932388810902),(1205,287236849347453308771902996502),(1206,98967590625448),(1207,38690238458685894813351992),(1208,1135044011537268948),(1209,118211526967441),(1210,9150666051479267508390),(1211,129207784136843),(1212,3416435),(1213,113643491664804369251631160),(1214,1139543212648317098),(1215,13651108582383788974135),(1216,31133455732197912253710374),(1217,11585073225236054728730),(1218,109411771653779054783848495),(1219,549957784193497929607120731413282958934050),(1220,1085497268072218825),(1221,14698537120),(1222,1058466323049865370),(1223,14020088512500852023325),(1224,14698537162),(1225,31435871654542306642878486),(1226,1116998270905163831),(1227,127007553347785),(1228,15503843529),(1229,118211393167510),(1230,118211191832711),(1231,118211393192086),(1232,105562780590127),(1233,1094495120404332698),(1234,9298240006267967209642),(1235,3449191),(1236,968390482010407111),(1237,1794248),(1238,864776898751209531),(1239,13208413748962376736809),(1240,1044940675055788147),(1241,986406529182908563),(1242,105564794388559),(1243,16174973137),(1244,113262583742511),(1245,9150670557827942711496),(1246,945864786285084758),(1247,15705137307),(1248,968389382498336903),(1249,16711614569),(1250,7084382990303103352984),(1251,1121530463741853896),(1252,128107333427404),(1253,12886204462),(1254,16712007893),(1255,8486430115490425069607),(1256,1679520),(1257,1121530461594181833),(1258,127008022716551),(1259,133605361377430),(1260,8560329705972183711912),(1261,133605831172309),(1262,1058466322915647686),(1263,16712106153),(1264,819734300642893855),(1265,819750799357165599),(1266,120410617782426),(1267,10551929440923711389721),(1268,2842911),(1269,118211795427475),(1270,262466865186225991416331452422),(1271,13355924648408021327914),(1272,2028466290842674116885172300431366),(1273,1099011915513651410),(1274,138554371817644),(1275,9335137998015349399721),(1276,13356005721448725102666),(1277,109412682498185),(1278,109413823348873),(1279,1121528813870252208),(1280,9335169527061702738093),(1281,28455207006),(1282,4612194984016132948048),(1283,911162559004888579685101207569),(1284,1135039612953886928),(1285,23287824478),(1286,86441664356061815668711446),(1287,711652313672572952),(1288,13960339531),(1289,900821639964467334),(1290,1638557),(1291,1139539913509298381),(1292,133604756594739),(1293,16712106041),(1294,1292563883072307222),(1295,1035946125889749192),(1296,116562192883912),(1297,136904768413865),(1298,124806650757288),(1299,1085494518957400233),(1300,128107064975561),(1301,38689094625413994817773590),(1302,27918336094),(1303,4722888963654916227154),(1304,25569525854),(1305,576529479565672542),(1306,15200693646216236204092),(1307,11585037196439035723823),(1308,9003105606939157643476),(1309,1121530463809020113),(1310,139102114029721),(1311,16174932170),(1312,113262582816785),(1313,127006881923177),(1314,38690090848697360352739384),(1315,132505111470256),(1316,1121523315976560841),(1317,11437373169657520209951),(1318,13959897233),(1319,4722789853673566847002),(1320,819734302320672799),(1321,4722789852024635015190),(1322,38690090763120168722120729),(1323,8855486620551492485288),(1324,132506655056079),(1325,4722929492203003142173),(1326,14430126215),(1327,12766115255396575436826),(1328,1950088878576943126),(1329,9298244509318241714380),(1330,136905573720217),(1331,15906537672),(1332,94904624852840169098043423),(1333,129207314841807),(1334,13208413754460270772294),(1335,1089990971021205705),(1336,113643749955257346237980728),(1337,136904701657257),(1338,9187577560622870356153),(1339,133605361377415),(1340,9335169527061367193780),(1341,119861130453138),(1342,8560329705974331457736),(1343,1040455772629491847),(1344,136905574195431),(1345,129206576603275),(1346,1121529913046376658),(1347,129758143275051),(1348,129206845038792),(1349,139104932765880),(1350,98967926169768),(1351,76171292834334579537576138),(1352,1121523315976626377),(1353,9298240006267967471818),(1354,136903225057464),(1355,1121529914053157077),(1356,1094501717474189519),(1357,12507189738243388162054),(1358,9187573052624927908041),(1359,601692661014597149105469227034),(1360,8966153568148090634440),(1361,127006881423399),(1362,9298244509318241714379),(1363,8855148803289835233310),(1364,1666466567536140370),(1365,9298280541963685781712),(1366,1085495067505336481),(1367,819754099772031030),(1368,563016481593081916),(1369,133605092409491),(1370,76473450479738995181469900),(1371,9187573055923731357870),(1372,12214255646),(1373,9187577560622870315190),(1374,14429634643),(1375,8634058125577939419274),(1376,8486430102296889712670),(1377,132506990542953),(1378,138555177189608),(1379,14429085767),(1380,129758144512205),(1381,1040418382992457758),(1382,118211594150041),(1383,1558361483170791515),(1384,837771247731761303),(1385,1878071421747232876),(1386,1139547608614240440),(1387,7933036814227255296024),(1388,1089990971021230278),(1389,1089998118048161993),(1390,1085494518957547718),(1391,8966203116541158547657),(1392,1135044011537342695),(1393,1666456664482406450),(1394,118211594166431),(1395,1135044011537342665),(1396,113643749955257345633607733),(1397,132506990485703),(1398,132506990485680),(1399,118210788843673),(1400,133605092925590),(1401,1085495067505336465),(1402,76171477315286115515269330),(1403,14351864145614947368966),(1404,1094504467595583690),(1405,7627107077052457967525339046019156),(1406,1139544311555875029),(1407,9335147005214604058805),(1408,222108463186019),(1409,1085496717980950733),(1410,14429634631),(1411,819750800968704151),(1412,1040449725651370188),(1413,127008761258150),(1414,12550651934),(1415,8966180598543021719758),(1416,1035946125621297352),(1417,133606368133333),(1418,1135039612953878729),(1419,14429085719),(1420,1666466566462398514),(1421,86441553801713007995387935),(1422,981870484633411611),(1423,136904768495769),(1424,515044718238032614434859466888),(1425,1612416766616059942),(1426,1135044011537080521),(1427,13208990287230585585702),(1428,132505581248713),(1429,1139547611097555113),(1430,106115086336030),(1431,75264524642109965081100456),(1432,132505044304017),(1433,9298244509316631068777),(1434,127008023109779),(1435,136904701190297),(1436,3039519),(1437,114363102470279),(1438,837748700830187567),(1439,138553096478876),(1440,14228775110),(1441,1094492920844198035),(1442,601707171482019217629267410998),(1443,28413114401664562478006298),(1444,963853886832238615),(1445,94905289007702009469853725),(1446,1040448076048335047),(1447,869251356622643230),(1448,8633913996085943459883),(1449,13651113095330338922551),(1450,118210788909194),(1451,9335169526511208620205),(1452,98416425255046),(1453,14430126103),(1454,8966135548799832473746),(1455,114852675792886373519163437),(1456,1094498968963571890),(1457,73450582456316567458594962),(1458,3367548648892260790728930442054176270729756678),(1459,8523413684433464967302),(1460,69823804979450584575099014),(1461,1040455773166624934),(1462,1612398074918617126),(1463,1302623),(1464,1040449725651321031),(1465,69823804979453883109982342),(1466,1058470171944542378),(1467,111829918476942290041921591),(1468,129206173147179),(1469,129204025663563),(1470,1612416766616289318),(1471,4722789847626051567654),(1472,11437499272096421175334),(1473,127008023109782),(1474,128107534688406),(1475,1121528813870399654),(1476,11585118260682304167978),(1477,13892845725),(1478,13892845713),(1479,1058472370632253579),(1480,13893189777),(1481,1121528814205796553),(1482,9335174031210683580598),(1483,1080970024246444111),(1484,86871082917935),(1485,113260302041135),(1486,711654509138894875),(1487,113260301639771),(1488,7600896314770914394139),(1489,8855274911783164182555),(1490,1085496717980688557),(1491,6862891406993494630427),(1492,113261375897744),(1493,105563720114223),(1494,113262583857199),(1495,810742502202261534),(1496,213862662881379),(1497,105565197271208),(1498,9298276039463032791218),(1499,495226796502223161188336926854),(1500,1094503917571063974),(1501,1035945574924935239),(1502,1094503917638443174),(1503,963870386016215063),(1504,1139539913509036205),(1505,132506722140336),(1506,224308023312483),(1507,76171182140359338062487722),(1508,12322906976431257542726),(1509,75264635146911481882640536),(1510,1121502422503882887),(1511,15385066492666975608861),(1512,1135026967093182620),(1513,1139547611231781052),(1514,8486321992267675230262),(1515,8633787863964255625246),(1516,7933045807683017572498),(1517,837756401773658159),(1518,1053929183887835183),(1519,981871589849776175),(1520,13577348635934797389872),(1521,8892141388778314014750),(1522,1121528814205984944),(1523,1049465722005807314),(1524,1558304301049831450),(1525,1139544862318485692),(1526,599232500292500700848365093064),(1527,1085495067438088337),(1528,13355929156955920621615),(1529,12282216478),(1530,1094502817254269129),(1531,1094495120404390089),(1532,1094502817254269082),(1533,139104932503705),(1534,233104854622302),(1535,133606435250389),(1536,11437373169657520111647),(1537,869298093987987513),(1538,86441664356074460052430873),(1539,11437247068317056942099),(1540,9187311814154826997899),(1541,1292583126337576989),(1542,109412398870107956040917039),(1543,837769598330101899),(1544,1099011913835569335),(1545,13959946393),(1546,963857191340261423),(1547,1058470171944239243),(1548,222109000056931),(1549,37783396502000237560561704),(1550,123617129618052973334986786),(1551,13208337187768711438383),(1552,1067482319538487503),(1553,1914089222441812010),(1554,117570471193471488694116358),(1555,132506923524303),(1556,4612194984015730294826),(1557,132506990280849),(1558,1085497266528706761),(1559,10738704529),(1560,1703969),(1561,132505043984537),(1562,8966135553199758000274),(1563,1396207703839662130),(1564,63145347830456800377844448818769518618),(1565,1121529914053157073),(1566,136905506693301),(1567,14228390033),(1568,117570471175457090184601610),(1569,96768768655403),(1570,316941062064586814320378339350),(1571,139104933011625),(1572,136905372541104),(1573,13872496542763753201720),(1574,14942159963120948469778),(1575,1612416773058781222),(1576,16174547089),(1577,16174538897),(1578,11437229051169768464411),(1579,1427417850506677007530128195947216313386287135),(1580,13893116049),(1581,950361788171845811),(1582,1139543212648169648),(1583,13959946385),(1584,7896026205551489368087),(1585,2028404384168122559704495900844050),(1586,132506722099376),(1587,16980517024),(1588,139104395452569),(1589,136905573802137),(1590,139104932528288),(1591,129206173704365),(1592,111829881547431942942285874),(1593,38689869460746878073782314),(1594,13892821137),(1595,13892837533),(1596,13356379571894910541866),(1597,16980254865),(1598,16174547101),(1599,927827288299659292),(1600,12281692206),(1601,26296202859679909463449626),(1602,1053955569616281631),(1603,108202661326189092844003375),(1604,711654508333490204),(1605,1080943082922696735),(1606,1134986279256449055),(1607,702640709861367836),(1608,1089950282311917599),(1609,12765664862997775114269),(1610,1116971880478531615),(1611,1121528812259319953),(1612,927841589400092719),(1613,113809990819985),(1614,1089957978893312047),(1615,1089950282311655455),(1616,105562780327967),(1617,105563720646703),(1618,981863889644412975),(1619,1080977170870698031),(1620,113259361722399),(1621,927843788423381039),(1622,6862837339606898417691),(1623,6604510890821396422682),(1624,8043708243427744768027),(1625,136905372786872),(1626,134702188298408),(1627,6863008500583537827867),(1628,38689869402176441069002778),(1629,130304208887976),(1630,136905506594969),(1631,959354691829022856),(1632,8855491110951476633678),(1633,1080962878159519856),(1634,111829881506892948957519927),(1635,9187343341552718413977),(1636,108203104088588605979025455),(1637,1053929181337477167),(1638,981871586225807407),(1639,73450582451812417672675496),(1640,5801308950768048777592174132060182),(1641,34231393810884068181906870472183898134),(1642,132501889859631),(1643,6862891436128740794384),(1644,1080950781652107311),(1645,940910601039015841513018605628),(1646,113262582947871),(1647,1035941170838364191),(1648,76473450479738993033724076),(1649,936857584748593199),(1650,9298212957725321977899),(1651,1000289707586574404256400736290),(1652,708167594684214036332414230550),(1653,4722929496602325114974),(1654,114856808282398597606752316),(1655,1117005966950203439),(1656,1085497266528452713),(1657,9150269686874108518416),(1658,927825088202604561),(1659,708130115437997659825648148505),(1660,1035914782559297553),(1661,8043492068451037167649),(1662,8855148809893817745441),(1663,113262650990639),(1664,11585361491348481859613),(1665,1040449725650960534),(1666,981871590654828571),(1667,623994324019996159026714984582),(1668,133604958683314),(1669,4422075381112023131038133562630166),(1670,1058470171944280203),(1671,599233709660938544267798298662),(1672,475425195965945745545562947606),(1673,76473708761179823500034248),(1674,132505379922118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dea5ddcbbb0ffd 0x2a0a68bc78517d2 0xcac5984d1987b6 0xe1c4d180dc9a37) (w 0x1e1424b883a81bb 0x1dfc24c88249077 0xbd40354b9f973e 0x347e06487b49a3b)) (q (w 0x34863c184991051 0x348e3c384991059 0x349639584990e71 0x349e42384930f05) (w 0x34a642884930f19 0x20ca020c04101b9 0x1e1a06ec78d0932 0x1dc2695c84b0926))) (q (q (w 0x2d023b8c7bf0926 0x1caa3dfc405088a 0x271a696c73d0926 0x2bc408a4d2f8b2e) (w 0x1e8424b86569a63 0x20e424b87828caf 0x20f424b87868f43 0x105e20b84709073)) (q (w 0x25845368ac702f9 0x11c625086e71106 0x2b1e42484930f09 0x1a9a699c4930e31) (w 0x1264417447188e2 0x1e1424c882a9a6b 0x34d669a87889a6f 0x5f2238c58308e1)))) (q (q (q (w 0x237e2f085d111be 0x1e22214c42901c1 0x2a9a69cc84d0926 0x2a9e69582111a66) (w 0x111a699cb2507d5 0xea438447bf8f7e 0x1c261df83351376 0x12237fc6ff0779)) (q (w 0x112a024c00b043e 0x1f2c3f54d3b84e6 0x5845b54d3d8eb2 0x2cd61a08b3516aa) (w 0x34fe3f584990ee9 0x1dd269eccc11a79 0x262a3f6c7ed092e 0x12643ea4d41825e))) (q (q (w 0x133a24ccd1d0ee6 0xbdc13644cf89ae 0xbcc0354d439736 0x1aa6a3cd3f1a8b) (w 0xa746928d49829a 0x35243954d258932 0x125c3b98431053a 0x125c3eb44319a3a)) (q (w 0x1e223ebcd1d0ee6 0x10c43c44d4b892e 0x10c638b87ed092e 0x241c42185831a95) (w 0x170c187806a9087 0x1dcc24987d89a97 0x258c59a4d4d9a3a 0x1dd259ac8fd0712))))) (q (q (q (q (w 0x34b2249c7ef0926 0x34b66a6829d1a92 0x1dc46a4c2f700d5 0x124e17e84929a9f) (w 0x29b26a8c17b0ee2 0x125c39d4d53916e 0xa74035814d0e56 0x21e4630473b8fae)) (q (w 0x147c46f8d208faf 0x348c1f6858109de 0x2b9c2ce85c30b8e 0x34d424e8d25129e) (w 0x16da43cc29701ba 0x191c446827f099e 0x1a9c04d86f10dda 0x2c5419d8d23089e))) (q (q (w 0x160c69b84990bc2 0xcfc53144cf81ba 0x16da353c47508ee 0x5f44b086d91666) (w 0x11c469186a707da 0x3742c184750bc2 0x133c69b8d2108ee 0x11d4239832908ee)) (q (w 0x237c2c08d4a82fb 0xcfc28f8d2107da 0x2b9c4b88d2309de 0x34d424e817d129e) (w 0x34dc43c84af01ba 0x11dc23a84730652 0x1a9e256869882fb 0x16742e3846b09de)))) (q (q (q (w 0x1274692894f15ce 0x11cc23a832908ee 0x642376c29702fa 0xd9c29c82050036) (w 0x6e275856109a6 0x1b6413f8aa30b6d 0x15bc36889610c8e 0x26c00d8699093e)) (q (w 0x111c22783ed08d6 0x11dc68e85e10676 0x15be188806a8323 0x111c52e833f1196) (w 0x17e411c8d468da3 0x14742e886e712c2 0x1b441f6846b0a22 0x160c0c8849d0bc2))) (q (q (w 0x11cc194847701ba 0x9b2368c49908ea 0x13c44c98d3f05fa 0x112c223809b0656) (w 0x126423b869908d6 0x13642db86e10c8e 0x348425686d11a46 0xca424c85e10322)) (q (w 0x1bb40be847308ea 0x34d423b80dd0b06 0x12b423586988323 0x2b9c4b884ef067e) (w 0xca423b8191129e 0x5f60be847308ea 0x11cc23a86030651 0x37c5ec417d82fa)))))) (q (q (q (q (q (w 0x2d8437a808b0b3a 0x11dc343844b1a3a 0x103423984750652 0x15bc2b0419188f2) (w 0x11e423b868717ea 0x5f423984750652 0x9f450c85b68adf 0x1aa444186470db2)) (q (w 0x178469284d914da 0x352413646038932 0x167414b85fd02f6 0x15bc6918603129e) (w 0x11e43438191093e 0x11dc24c844b0136 0x21d419d8d210656 0x103423984750652))) (q (q (w 0x1f14194419182fa 0x11cc23a817d0322 0x474039831682fb 0x3a417b816b02da) (w 0xa7424a806b010a 0xd8c24d8479052e 0x1ce23984750652 0x21669a84af099d)) (q (w 0x1a640b8849f12d5 0xfb424c808509a6 0x34d406e8583088e 0x11c434c8d36810b) (w 0x1cc0428d21095a 0x26c4a7840f08d6 0x34d44638b25088e 0x348c23b80dd0932)))) (q (q (q (w 0xca41ad8361136e 0x23fc0be847308ea 0x2fdc194407382fa 0x11cc23a817d00e6) (w 0x1d6c24b874a80e7 0x10c2042c07308f2 0x241c48488db1a8a 0x127206ec07308ee)) (q (w 0x1cc48488ff0e76 0x1b6c28f8ad2823b 0x136437285b71076 0x24242f087a1095a) (w 0x20e423b8843120e 0x135c4b7417d80e6 0x12bc41d84cb0a3e 0x4740be833713ba))) (q (q (w 0x178442180dd1072 0x242447f8477120e 0x1cc23984750652 0x255424b871681bb) (w 0x241c52b836913f2 0x1e84573883909f2 0xd744ee883b09de 0x374420847712e2)) (q (w 0x23fc23984750652 0x1fb208ec0731212 0x1acc6a286e70f96 0x147c04285e1023a) (w 0x25c41ae89dd1076 0x2b9c41c890911fe 0x11d419480dd1082 0x11dc039890708e6))))) (q (q (q (q (w 0x1bd4235879c81bb 0x2c5453184ab06ba 0x71c239847508ee 0x11d4194890911fe) (w 0x47603980dd08e6 0x22b416f8d450fd9 0xda423586f5093e 0x242447f8337076e)) (q (w 0x21423984750652 0x47441c851f01ba 0x21623b8073120e 0x242419c80410cad) (w 0x37423984750652 0x11ac20983b900e6 0x20ec04284ab0dea 0x242447f847708e6))) (q (q (w 0x11cc535807301ba 0x1aa020c0731212 0x23fc020849d0f86 0xefa020c0731212) (w 0x1041ae808591fe 0x11cc23a83291212 0x24ec384404180e6 0x1045cf88e907ae)) (q (w 0xeec2388d2680e7 0x2b1c25780731a56 0x240c6948d391296 0x1044748b9f0e16) (w 0xea447e89ba81bb 0x13c46a8411d8742 0x1744378864704fe 0x349c4dd809b0a3a)))) (q (q (q (w 0x127459a844b1a5a 0xf5c08e8329084a 0x160c6a688e90bc2 0x2e7c4a589031a52) (w 0xe8434c417d8082 0x13c424941919206 0x264c37087710c8e 0x178424e8d2d0b6e)) (q (w 0x26c19580411a9a 0xca4212844b088e 0x349c25684d90322 0x240c6948583166a) (w 0x3740be8d2b1296 0x34e44748b9f0e16 0xed435341918082 0x45421284470dd6))) (q (q (w 0x240c06e817d0322 0x34e45cf88e90e16 0xcd448140dd8082 0x23a449f807282fb) (w 0x25ba039c041173e 0x9cc2bc41918bc2 0x147c69681910b02 0x12ac56389031a52)) (q (w 0x37449d8d2709b2 0x1cc69588e9173e 0x24f424e80411296 0x1ce0208b9f11d2) (w 0x45420286eb1625 0x23a406e8b9f00e6 0x5ec3b840738082 0xca461087aa8323))))))) (q (q (q (q (q (q (w 0x1cc59a811d1376 0x1044748b9f01ba 0x1bd43718698823b 0x68c04743b78f56) (w 0x28406c85510ef2 0x53c24a8aa708b6 0x16dc0358157029a 0x1b6413f827b12f6)) (q (w 0x1aa444186470d82 0x35342f0817b0982 0x10469584d91a5a 0x4741db849f1a9e) (w 0x3744a58b351a4e 0x34a45cf807311d2 0x1ae24e80411206 0x1ac19a87bf1335))) (q (q (w 0x1045cf88e901ba 0xa040e9819080d7 0x1aa428e86470a2e 0x2d6426c8a6d1192) (w 0x349c19583b5045a 0x127c25484470afa 0xedc202842b0136 0x34c44ce88fb1a56)) (q (w 0x126c1eb83d1022a 0x1cc03583c30796 0x23a42f0894b01ba 0x1ae0208d4d173e) (w 0x170c039c42b1441 0x1040358b9f052e 0x9fc04d8d3a81b3 0x5ec26086a90c8e)))) (q (q (q (w 0x1044748d4d173e 0x34e425080d91a9e 0x2b1426b8ac71a4e 0x2e7c035893b1206) (w 0x288206cc04111d2 0x24ec25580d90f56 0x36602088e9173e 0xe8406ec3a90a21)) (q (w 0x264a08ec42b0652 0x112c223809b0656 0xa5c4408329084a 0x35343b8811d0b86) (w 0x36459a84ad1a4e 0x1ac56284d7173e 0x646020890311d2 0x54415c82191641))) (q (q (w 0x32c0178009061e 0x10ac22585c301be 0x6444408329084a 0x127468e8ac509ea) (w 0x2e7c4b18a151206 0x64602088e900d6 0xcac14b822d1301 0x111c2e1857d093e)) (q (w 0xca4202842b0f56 0x35343b8817b1102 0x2e7c0358b351a4e 0x3640c8804111d2) (w 0x170c568857c8347 0xca4202842b0896 0x6440d1888105fa 0x23a45cf806b1a3a))))) (q (q (q (q (w 0x1cc4e341918082 0x2e7c06c8b350322 0x1ce035804111d2 0x51406f8621167d) (w 0x3644b180ca81b3 0x1cc3858b431336 0x1ac5cf8d1d093a 0x271a039c04111d2)) (q (w 0x646212842b0dd6 0xf5c0d1c3d1022a 0x2e7c03580730773 0x2aca020c04111d2) (w 0x594683406b8182 0x5960958b8480e7 0x1ca1ddc33d0891 0x6b4015407382c2))) (q (q (w 0x21d2015c56106ce 0x27142bd41ad96e2 0x1642218c5c313be 0x2cbc27484cd034a) (w 0x1065b7804088e3 0x124e54b8405143d 0x111a24ac4250229 0x9a404c449786b6)) (q (w 0x1f4204cc0e101ce 0x17944364269932a 0xe841c644998bd2 0x3dc5058be8871b) (w 0x20243ff88110bca 0x203c3f388030eaa 0x33b442444cd8082 0x147c2f38192899f)))) (q (q (q (w 0x20243ff88110327 0x10440587551006 0x1d745f4876289f3 0x24ac16482df0eb2) (w 0x2c74674860d0c9e 0x64c3c3456f8082 0x1dfc3bd87850e96 0x179c43541938082)) (q (w 0x179c41645918bca 0x1042c88a311a7a 0x178602b87188ba3 0x1e122fec0411456) (w 0x180e3bf877b125a 0x17f602085fd1a15 0x195e02080ff08c9 0xfb4353c88913d2))) (q (q (w 0x17843bf46b38136 0x1b46033826c8bc3 0x15c00b82190e21 0x1043aa87771696) (w 0x1cd409887768db7 0xb7c5a346e18eaa 0xdbc376c04101ee 0x1d7428f8a5a8de3)) (q (w 0x1c2602085911096 0x14245f482c10d59 0x2254365868f0dce 0x147c2f38bfd116a) (w 0x4ec472473b8082 0x32bc54f4771942a 0x1eac24647a18082 0x1efe58784a90752)))))) (q (q (q (q (q (w 0x1e823f6c2f90ffd 0xaf4266483981ee 0x1d540e086f09077 0x2f4409f8ca51012) (w 0x5c3f6883b0926 0x20440208b3f060a 0x8a2378c2f90ee2 0x26ec28b855f09ea)) (q (w 0x4fc1d483a107fa 0x10945e8848d0936 0xc1459f87bf143e 0x8a6378877105f2) (w 0x26c2b7812f19a9 0x1a3c29d83ed0896 0x9b44af81c10ca2 0x32c441587ff05ee))) (q (q (w 0x20cc412877b0eb2 0x1b6c2af456f8082 0x124c4db848d0752 0x2fa43488601099a) (w 0x15bc15e8b9d1012 0x13364018229167e 0xdbc0e086ed1911 0xb7c2f287a08db7)) (q (w 0x2e7436d876310ca 0x19c4af874a8db7 0x1194348860117ba 0x2aac0a78a1f07da) (w 0x1b6c24989b717a2 0x9b459f856f173a 0x10411484cd05ee 0x133417b826d199a)))) (q (q (q (w 0x1b42136c2290ade 0x9b43c6881105ee 0xc1a136c2290ade 0x80c2e18a250546) (w 0x13d42bb81e90622 0x26ec28885170abe 0x126c1d483a107fa 0x287c2128bd1091a)) (q (w 0xaf459f826d0f7e 0x15c388426d8452 0x51c2b7c777099b 0x8a43ff8a1511ca) (w 0x2854472814904da 0x1664540422984da 0x1b46505865684db 0x291a36dc56f0ffd))) (q (q (w 0xbdc00b46ed874a 0xe941d489ba8de3 0x1fb603386f08f43 0x31bc376483b8082) (w 0x22c1a548418742 0x13d4511434b800a 0x170c1a588cc9087 0x1094215857d11d6)) (q (w 0x1cee1b7873a8697 0x1d8a432c80b1012 0x1ffa39dc7650e76 0x3202432c22910ca) (w 0x200a43cc04100ce 0xafc232488190ca 0x111c2d88a5307da 0x231c1ad8a050136))))) (q (q (q (q (w 0x28cc0a4849d0786 0x336c2e887d5142a 0x3304416882b1062 0x28b448c892b05ea) (w 0xafe02082bd0b22 0x180a2d8c2df1071 0xd6c22383ed0cae 0x52424e83df07d6)) (q (w 0x1cec24282f90912 0x28b449582bf0b62 0x10444082290b22 0x306c1b689f8857f) (w 0x1b5c10984d90f46 0xf0c38c82dd140a 0x12741a783e5099e 0x1ad448c858f0b1a))) (q (q (w 0x28b46758149142a 0x213c42585910e12 0xafc41280411092 0x202a15fc2291102) (w 0x16c43aa436d8452 0x26ba267c2290b22 0x23c48e858f9762 0x1f444038a15069e)) (q (w 0x1634587879b0ffa 0x175428e84b50a4e 0x246428085650bae 0x10448089a7145a) (w 0x2bd45678a8e811f 0xd7c57745d18082 0xd7e14b82690172 0x198448e858f0bed)))) (q (q (q (w 0xd7c52285b70842 0x174440384d9078a 0x1ff43e88a15069e 0xb6416e88050f36) (w 0x1ffc2808565011e 0x1b04516892b057e 0x24044d388950db2 0x12141b682290b22)) (q (w 0x104267813b0912 0x127c536408f8606 0xfb422386f50656 0x1ddc2e88657100e) (w 0x133c2428489011e 0x28b449582bf06da 0x8a42c88901134e 0xf9424e408f8082))) (q (q (w 0x23e047880e85b3 0x24ac37d86570e95 0x109451685b1091a 0x2cfc3df8a1f07da) (w 0x23c15f82290b22 0x5a4583435f8082 0xedc58582f71a06 0x121458784a90a8a)) (q (w 0x22621b6c1490912 0x1d0c2c6829d08b2 0x1e1c08080b913e2 0xfb432b846508c6) (w 0xd6c390844700a6 0xca41ef834f118e 0x20b43d488550fbe 0x133e0208a2d1256)))))))) (q (q (q (q (q (q (q (w 0x58a2c7c4110499 0x14a4109858d15d2 0x153c2aa85f313e2 0x40c08084d900a6) (w 0x1de43b687730e0a 0x118c3c087830ef6 0x111c1f6865708ca 0x28541a783e506b6)) (q (w 0x1b0436c84cf05f2 0xdb451688951256 0x12240a4849d0786 0xbd415f835f090a) (w 0x1041148591011e 0x4061b687be80a7 0xfb432b82f90f15 0x285424e835b088e))) (q (q (w 0xd7c029892b0292 0x23c1148591145a 0xbd408040538082 0x1cf40a68bd0811f) (w 0x1d7450f8c05084a 0x1bc2080c041167e 0xf0c38c85550422 0x52450a849d07ca)) (q (w 0x1f6417c877f0202 0x23c42384d905ea 0x1b042f188af109e 0x104114884b112a) (w 0x8a42c882bf1006 0x77c2df405380a6 0x1efa047c4850912 0x14c4328a9d142a)))) (q (q (q (w 0x4ec335849c8203 0x31142324103938e 0x26c06383ed0fa2 0x231c2ea8297088e) (w 0x12742c08a9506b6 0x2464495813b0206 0x3442081c041145a 0x111c04d835b1862)) (q (w 0x1ddc32b83ed0896 0x16c43aa8a150206 0x10415e8a2d1256 0x40611480530202) (w 0x40e41688cf1055 0x15fc0efc08b0edd 0x271a109c44b0b3a 0x2cfc5ce8a1f0c16))) (q (q (w 0x23c45f442bf8082 0x179c405435f8a3e 0x406114810106db 0xcec54a85770519) (w 0xd2c5e8428d89de 0xbe4080434b967e 0x5c0338102899f 0x1040c98b9d05ee)) (q (w 0x40426782290f7e 0x2c24146849c8207 0x12240a48a15011e 0x40417b8103090a) (w 0x131c2bc408f80a6 0x2f5c3c341038b7e 0xa3603380168327 0x15e42bd82ad0b1d))))) (q (q (q (q (w 0x1d8a244c8eb0b86 0xb7c3ac876506be 0x180a1afcb9d057e 0x285410983ed0da2) (w 0x12ac244858106be 0x133c0298101057a 0x84e0208229011e 0xd841afc1490939)) (q (w 0x12264e385bf167e 0x1ca417a80a10ea1 0x5341f6874b0d4e 0xd2c50f82df025e) (w 0x133c15e8b3f057e 0x8a40298101011e 0x12c1768096857f 0x32c0018117179a))) (q (q (w 0xad422384110aee 0x2a541ad88c7054a 0xafc0a48a15093a 0xaf410984890b32) (w 0x133c02981010452 0x2e5c1a5404b811e 0x25e114882d057a 0xbe43c381350d4d)) (q (w 0x111c04d874307da 0xd6c46382b50e42 0x285424e8a9507be 0x122421580970292) (w 0x40402585e7011e 0x111a025c0530452 0x1094029c42b0206 0x25e0258802811f)))) (q (q (q (w 0xbdc00b82f91999 0x12c41280970082 0x1e3204bc8110097 0x12c41982f90fda) (w 0x21ca025c041012e 0x147c4c240978932 0x40e1b789f88203 0x104496853b0ec5)) (q (w 0x112c0638b5c822f 0x24ac08b406b80d6 0x200c08bc041145a 0x1ac114c3ed0427) (w 0x8a4584406b8956 0x1ae15e87ff00d6 0x111c1f682130ffd 0x1aa109c49d06b6))) (q (q (w 0x12c2458483090e 0x134c01e801a80d7 0x297a00dc4eb0676 0x17f4516809b1256) (w 0xaf44128cb10ef6 0x26c67442298082 0x2fa41f687850896 0x28b44958b9d022e)) (q (w 0x45e02088b50bfe 0x1c0a152c7ff1006 0xbb609782bf85b2 0x45c2f042a5854a) (w 0xf9452641178452 0x45c09782128453 0x240c03582a50452 0x26d2035c04b0916)))))) (q (q (q (q (q (w 0x240c18288e5027e 0x84e4a3880a822f 0xa965c286b3067d 0x22e2146c0410519) (w 0x10440af834b867a 0x80c2bc857b008a 0x2f0c02781510bb6 0xa345ab85ab0ab6)) (q (w 0x44c3bb84ab054a 0x239408b801b025e 0x1ffc4018213136e 0x120c245890300d6) (w 0xe3415e804b090e 0x11602088948037 0x13e02086450251 0xc14194830316d1))) (q (q (w 0x12a44ea83a915fa 0x594469406b961e 0x21fc4a6411391ca 0x1f4429d817b07da) (w 0x201c40787551016 0x269c516892b0082 0xc0c02081179202 0xc1419480170226)) (q (w 0x6c03584870906 0x240a035c0410096 0x1ac10984830226 0x3442035c01b0096) (w 0x11941f6844b0136 0x2e7415e8a2d1256 0xa92089c06b0082 0x120c469890309d6)))) (q (q (q (w 0x1ac08982130eee 0x2bb2035c01b0096 0x122c03541138a5e 0x223a035c8030096) (w 0x1274481836106b6 0x31c08b801682cb 0x4bc24e88c7060a 0x2e7413c40c78082)) (q (w 0xd6c22383ed018e 0x319c0b28903093a 0x1ac097801b0096 0x6e025848b0082) (w 0x200a063cc670425 0x1ac09780c70036 0xa1c218401b8096 0x12ac24e80d90af6))) (q (q (w 0x240c2778361170a 0x6c2ca85bf0c42 0x165453a406b8096 0x200c3538776818f) (w 0x127404d812f0256 0x16fc4818361170a 0x31c19f83ed0b2a 0x16542df862100d6)) (q (w 0x20b200dc04b0036 0x212a035c8310bd2 0x6a063c84f0bd2 0x17a43c340d985f2) (w 0x53c16c41178f16 0x21742f4885a82cb 0x3640b28b9a850f 0x6c17b80171206))))) (q (q (q (q (w 0xb1a00dc0410096 0x3dc326404b973a 0xa9617a87d881b3 0x204206cc04101b1) (w 0xbf43db42d9926a 0x6c3f382ff071b 0x1ddc5e78a2c8823 0x1043ff88090eaa)) (q (w 0x12265cd80788863 0x1f9c16c82ff0861 0x1e8458844318036 0x133e00d87e68933) (w 0x201a2bbc425143d 0x203c4058711140e 0x10444a86c10ffe 0x1eda2c6c13f036a))) (q (q (w 0x16341d483a11242 0xe84490807905b2 0x126459f848d0752 0x10c43df8577099e) (w 0x1efc2bb8bd1167e 0x10c64018431167e 0x24ac37982f90ee9 0x1fcc3f587ef145a)) (q (w 0x1794020801b0ea6 0x10c400d87fb0ff2 0x25e2c880968b1b 0x163e3ac81310e71) (w 0x163621882f30b19 0x28b4495879108c9 0x1d4c37d877501de 0x12641798041012e)))) (q (q (q (w 0x15dc246801b0862 0x10c659f858d0f7e 0x248403c82ff1999 0xe8421888250fde) (w 0x1efc2bb848d0752 0x10c659f801b0b1a 0x2eb424cc13f1371 0x6c3f382fd00f2)) (q (w 0x10c459f849317a2 0x1d643d6877a8b1b 0xbe40a784888b3b 0x124c5e8858d05ee) (w 0x1f9a2c6c431167e 0x1b245d645d185fa 0x2cfc00d85d100f2 0x23e0478d2e80f3))) (q (q (w 0x1bec0a782f70911 0x23c2468bd100f2 0x1e62188b3f0b1a 0x23e38e817b0e19) (w 0x3422218cb3d002d 0xdb44084489884a 0x163617b84ce86db 0x1e450a81651679)) (q (w 0x10400b801b0fd6 0x248203cc58d099e 0x1e2267c3a90742 0xbfc5d6458d85fa) (w 0x163400b80790bc3 0x1e603c82f30082 0x1636212842b1821 0x180e42d817b0fbd))))))) (q (q (q (q (q (q (w 0x59417b80410861 0x1e43f589030fce 0xf9462f401b8036 0x182e1ef89a08863) (w 0x1dca13cc04104f1 0xbcc208464594a2 0x289408f401b8036 0x10460a08b9a823f)) (q (w 0x6c50f857717d9 0x263c44b86a08c9b 0x4a602081288cd7 0x119a21ec0410879) (w 0x10423244678082 0x118e020846288cb 0x110a220c0410881 0x10421f44438082))) (q (q (w 0x11a60208468887f 0x28321d9c0410765 0x10452946b38082 0x1b460208a548d93) (w 0x178a378c0411131 0x10448045e38082 0x1c260208a2c8de7 0x280a39dc0411169)) (q (w 0x10436747598082 0x1dbe0208a4e8d9f 0x60230ac0410c29 0x10400b41818082) (w 0x73e02081ce802f 0x281229dc0410a75 0x1040cb47918082 0x1e860208a2e832f)))) (q (q (q (w 0x166a3d1c0411145 0x104519459b8082 0x1fb60208ab08f7f 0x3012344c0410d11) (w 0x1045fe48398082 0x21260208c28908f 0x1ef2432c0411871 0x10436b47bd8082)) (q (w 0x21fe0208c568daf 0x2dfa440c04118e5 0x1043dd48838082 0x22560208cb88f77) (w 0x33a244bc04119d5 0x10428c48998082 0x228e0208cf68a33 0x334a37cc0410df1))) (q (q (w 0x10446248ad8082 0x23160208d0e916b 0x28aa361c0410d85 0xc0400b40418082) (w 0xda44f484669193 0x3bc41f83bd113e 0x1a444578128907f 0xe844cf84670136)) (q (w 0x20fc1de88cf86d2 0x5043a2878901de 0xf5c46d812f029a 0x26ac4268a150ece) (w 0x249c573483f901a 0xf5c41f8b9309e6 0x237e2798926907f 0x20fc417814f1921))))) (q (q (q (q (w 0x23a640681410f12 0x1272475c9ab0c99 0x13d433748e991d2 0x203402c84fc8cdf) (w 0x20bc47483e90e46 0x1a0422044fd907e 0x2efc3eb8772907f 0x23a614188cc8faf)) (q (w 0x14fa478caa50779 0x1664667453f843a 0x6ac00648fd9472 0x7c42df85c70b32) (w 0x24066248b9309e6 0x28c3e882a90e69 0xc1400b49078162 0x247609a87109213))) (q (q (w 0x854490c9b9002d 0x249e25588fd07ce 0x16fc2ad859714cd 0x1aa421187d0925b) (w 0xa5c483822d0506 0x127c2e1857d097e 0x108e3d58597084a 0x249c28b82030f6d)) (q (w 0xca41d483a10dda 0x20043ff832f0846 0x1aa63bb880709fa 0xe8424688b70845) (w 0x20043bb86a9077a 0x201c27a84d7142a 0x1aa627e892d09d2 0x10942e189c50af9)))) (q (q (q (w 0xef44dc48b78b2e 0x5c45b83290742 0x4fc09e8303060a 0x13f449684f50d52) (w 0xb7c51b46a9893a 0x204440487550fce 0x13f448086a8924f 0x13cc19a802a8d53)) (q (w 0xae50a8147028a 0x24063ce86e3088d 0x4ac3bb80ef119d 0x1d541de83a1133e) (w 0x12744b1812f0056 0x200c27e86a900f2 0x1eac4d386a28057 0x1e61b483b30ce2))) (q (q (w 0x233400280b5176d 0xa0c1688777116e 0x109428b857d0846 0x201c2e189df085a) (w 0x2c4c2cb85bf09ae 0x201c26b832f00f2 0x2a5c40085bf1476 0x26dc24987ff0b2e)) (q (w 0xf8c1f483d70936 0xae27e802b0786 0x2e4c0d581f11765 0x158a03cc3e31892) (w 0x2d60b481ab13ea 0x16fc2e3859900f1 0x13f401589ab09e6 0x165449b85be8057)))))) (q (q (q (q (q (w 0x13cc3e188e480f3 0x6ae27e80790056 0x236c18886ed0651 0x34512801b0f56) (w 0xbdc1d380168847 0x12ac17c85330abe 0x108c10e8a970f56 0xac33781ab187a)) (q (w 0x1bb419484fd00f2 0x6ac3378423043a 0x13f403c802b187a 0x170a0d5c1ab1356) (w 0x2b9c4d5426f84de 0x6ac2b283130847 0xf742ab847c8927 0x20941fb859c89fb))) (q (q (w 0xbd43b9459d9046 0x14ec34886011306 0x1dd41fb8b9d05be 0xc4c3bf874b0f1a) (w 0x193c4c182a48cdf 0x1cf445182df0c1a 0x2c74189875d10a2 0x5240a681ab0cde)) (q (w 0xa96249812f0282 0x19c60948889174d 0xcac5408aa90995 0x183c4bc89110886) (w 0xbd43eb86710c1a 0x124c337842f09d2 0x4bc0a08149029a 0x1d82351c1ab07ee)))) (q (q (q (w 0x10bc2ce832f0f5a 0xda4231459d87ee 0x110c195859d0f3a 0x1834307892b1222) (w 0x19bc1fb86a30ce2 0x5040a481ab0926 0xa943f7459d825e 0xbd43eb42a58926)) (q (w 0x50421782a50b3a 0x167638b82a5829a 0x109c4db82730c99 0x2b9c2e385c309d2) (w 0x1674225830f0626 0x9ce0d585650926 0x23420c84271121 0x9cc0d585650926))) (q (q (w 0x167617b8016884f 0x474448464d99fe 0x241de83a10726 0x50452e82f50196) (w 0x2cfc2138273029a 0x2b8425684930292 0x1594189864d07ae 0xbcc15287170356)) (q (w 0xa9617e801684e7 0xae2213c47714dd 0x164484464d84d6 0x30e06184068cdf) (w 0x7fa203cb8509f5 0x168454044fb8332 0x1bdc0f889fe8d47 0x1aa617c878883e3))))) (q (q (q (q (w 0x1aa2376c1651429 0x1d143768723026a 0x1eb43a786a88f5b 0x1d9c09986a88e9f) (w 0x30c41f48723142a 0x73a354c12f11ca 0x21343dd851d150e 0x26ac07682df0f96)) (q (w 0x50c0b2876710c6 0x1b9c3d6cc9f0fee 0x179c2f180450c02 0x1e24179874f10e2) (w 0x21a417b87c905f2 0x4cc39146a98d52 0x122c481876702ca 0x1aa617c87890d52))) (q (q (w 0x20323a7c9190e11 0x7043b746a98d52 0x208e4cb89028f93 0x2042431c1350e69) (w 0xfdc13c48918b06 0x44e0898902916f 0x11a2467c059002d 0x17243c5492d87ee)) (q (w 0x24de4f48468926b 0x2b121d5c4a10755 0xdb401589478aca 0x28c0e5494b85b2) (w 0x1ddc1df87350656 0x236c015813f0296 0x13cc4d5880307ae 0x253e1b682d91296)))) (q (q (q (w 0x1ddc0a889070041 0xca42168a1511b6 0x200c19581cb0742 0x13cc1de83691356) (w 0x2b841eb88011296 0xdb416c802b0aca 0x1cd4052890c920f 0xcac0e589071866)) (q (w 0xef44d583691006 0x252c27983d70056 0xefc1b682d91002 0xf5c1de8369129e) (w 0xe3a483c36d1002 0x4f43bb490d8742 0x252e05280b10e6a 0x159457084ad01b9))) (q (q (w 0x37616c836d0056 0x3543e88a650e69 0x244408c89830886 0x1a4434586090c02) (w 0x3dc29d82df125e 0xac1fb88110eaa 0x35640182d906da 0x4bc2ec84990eed)) (q (w 0x1d544008907093a 0x252c2218683115e 0x74400b82fb0fa2 0xca421580d50fce) (w 0x1274097890d01ba 0x2b84403832f095a 0x2cfc48387ff0aca 0xac400880307ee))))))))) (q (q (q (q (q (q (q (q (w 0x2dda06ec2d906da 0x229c3f380d50b02 0x110c1b4867d12f2 0xfdc097894b0396) (w 0xb641b6802b1006 0x1f9c08e80d48233 0x37408c87d105f6 0x12b424e812f167e)) (q (w 0x15945708807065e 0x1ffc16c836d0056 0x15942118801120e 0x35616c836d0056) (w 0x159406a8ae71429 0x35616c836d0056 0x200c1fb83ab1011 0x282426b84f31356))) (q (q (w 0x201c48387ff1002 0xdb4015856515c2 0x290206ac0d505b2 0x3541f48711120e) (w 0xc1449040dd86da 0x241c06e87770233 0x3561b680d507d2 0xdb41eb83e90231)) (q (w 0xfa438880570eee 0x3761b683d70ffe 0x37424e842515c9 0x258c47a411d81aa) (w 0x15945738ae111d6 0x35416c836d0056 0x30c151804901ba 0x24044fe8ac509ea)))) (q (q (q (w 0x4740a88ae111d6 0x1274212844b01be 0x37450a842b0b86 0xac2b280d515ce) (w 0x1d2024c36d05b2 0x302400b804d0432 0x1f4415c899302da 0x27f408e81510092)) (q (w 0x170c04d80df052e 0xc9c212842b0896 0x135c4038a15093a 0x24041958ac509ea) (w 0x3545738ae111d6 0xdb416c802b0aca 0x2b844758a2101ba 0x159406a8ae701ba))) (q (q (w 0xae1b682d90056 0x12601583d7127d 0x136015817d1681 0x12419281910425) (w 0x30b44814049809a 0x136015821307ae 0x128406aca391019 0x244421e85b3097e)) (q (w 0x14ec346868b113a 0x202440788070eaa 0xcac40184830916 0x11dc1df83370956) (w 0x84c1eb802b1206 0xfdc06a40dd9002 0x37440184ab1002 0x11dc1df83370906))))) (q (q (q (q (w 0x84c1eb802b1206 0x5c02a877681ab 0x1c4417e82ff01bb 0x176c02480d50fce) (w 0x84c015804d0a5e 0x23dc0218abe809b 0x4760158483090e 0x20040c8c3f711a1)) (q (w 0xb6601585cb03a3 0xdb648188df07a5 0x1342e383c7077d 0x28440e543ab8056) (w 0x2514052832b101a 0x6c40d9873506ce 0x20041d5804d056e 0xac48188030092))) (q (q (w 0x240c4e9804c856f 0xadc5d985a30056 0xade015804d0fa2 0xadc15182a71765) (w 0x542151c3ab009a 0x127402682a90606 0xa9e015848b0756 0xfb40e888d71019)) (q (w 0x320c495822d08ca 0x1ddc2ec80ef0c1a 0xa9c3e882b9027a 0x172c40088030eaa) (w 0xac245804d0092 0xeac14b849d025e 0x136151816902da 0x17620e8c3691259)))) (q (q (q (w 0xaa151c0ef126e 0xf2c1e883290906 0x171a026c04d054f 0x11dc01542a99266) (w 0x3543f3404d809a 0x14bc1df83350bb6 0xac1538903185a 0x2efc0e5880281ab)) (q (w 0x3540d585c909a2 0xcac21882291002 0x2c1de8369066a 0xd7463282250ace) (w 0x30b429e852f077e 0x134153890308ee 0x72c40040d58056 0x90c3eb8803101a))) (q (q (w 0x2c06a82d305f6 0xef42b38369137e 0xd74632811d044a 0x17741df832b066a) (w 0x10c4616853d0a5e 0x11dc02689030452 0x2f2a005c02b054e 0x165431086fd1822)) (q (w 0x11941f682d9101a 0x20044f3860d1256 0x1cd440182130056 0x277c2778a5681ab) (w 0xda44068595128a 0x1f9c353869705b2 0x12440080d50146 0x4bc39a877701de)))))) (q (q (q (q (q (w 0x200c24e82290862 0x2c10983290eaa 0x11dc24184870916 0x2e153804d0056) (w 0x17aa024c68f17d1 0x1f42026c17b0472 0xb2208ec735014a 0x1ffa0e5c1e503c2)) (q (w 0x19fc32b41e58016 0x18343f3892b0c62 0x1cd4370889f01aa 0x2014481834f0452) (w 0x10bc22f81210f36 0xac245875501de 0x23243e840d5899a 0x1a44457859b00ce))) (q (q (w 0x1242109c0ef08ca 0x4a4306892b00c6 0x84c1f6844b0136 0x15c38882290e6a) (w 0x203424e80ef025e 0x6c1a78a6f0eaa 0x2c01589030916 0x200422f879b100a)) (q (w 0xf7c26640d581aa 0x172c06a88d08427 0x8e414040d58056 0x10c400581188487) (w 0x3543bb802b1206 0x466218890281ab 0x16fa153c17b002d 0x26dc2ad42b7867e)))) (q (q (q (w 0xb664db86f68573 0xc1401581191369 0x319c0a5856f06cf 0xa321d5c02b01aa) (w 0x54456c835d0b56 0x120c24589030036 0xd9c3bb800b08ee 0xeac01580d518ce)) (q (w 0x200c2ae85d08017 0x317423b80a31012 0xfa40a582190e6a 0x19c02b80170e22) (w 0x319c097800b1002 0xd9c06a802b0eee 0x29cc59584ae8017 0xb62015c4f5128a))) (q (q (w 0x2c0f240d58d46 0x35629e80d48017 0x110a0f2c3f708c9 0x19c43f742d987ee) (w 0xe7c23e43679132 0x1b34379439f8a22 0xdb43ff43ab8ae2 0x29f41ad84ca878f)) (q (w 0x10be2f388328847 0x1c2221ec6810885 0x56428544658ae6 0xec4221449182aa) (w 0x3bc2cd444388d2 0x132e1ed855e8933 0x1cea268c90b0eb1 0x19c152455d8016))))) (q (q (q (q (w 0x59e04881668acf 0x1702263c4c70b7d 0x19342e34573855a 0x1b2c3ac45b38b7e) (w 0x179c0228a348b83 0x4f447d45d18a3e 0x19361ec8a4c8bd7 0xef41df837d1699)) (q (w 0x8a4481465787aa 0x19f607786148ce3 0x2f0a2a0c16d0a81 0x19fe481848309d6) (w 0x1cea341c14518f9 0xbcc00546758cea 0x13461b784d08d23 0x191234bc9310f15))) (q (q (w 0x201a322c14f0282 0x19d432046a394da 0xcbc41f873a8c83 0x1bde3f687e28d4f) (w 0x17c237ec5830f7d 0x1c22170c2e105c6 0x170428542e38016 0x212c07f87f48b83)) (q (w 0x7cc2ee89f48f7f 0x20fe53085e28bbb 0x22660b4853d12ad 0x126244fc2390edd) (w 0x23bc12b44999816 0x237e11c8839114f 0x76247bc5e70e75 0x82402181ef0a1e)))) (q (q (q (w 0x76617c880c8087 0xef41df80230085 0xc0410c8bef0996 0x74c28d402387b6) (w 0x6ac43740438712 0x74e2f385e510d2 0xbdc00b81d91939 0x3fc23c884c8413)) (q (w 0x1d1210cc1d90f12 0x15405087231936 0x1e2435482190252 0x1eb43a2421983b2) (w 0x1fdc0ec87891072 0xbdc00b82f50fc2 0x22bc02286e7101a 0x1d9a1c4c5e30c02))) (q (q (w 0x178c45783890432 0xbdc00b82f50fc2 0x1fdc4068209105e 0x28407686148433) (w 0x28f424587450ece 0x1e24354821910e2 0x20bc17a87e103b2 0x8663fb880d0412)) (q (w 0x5c24e814f193d 0x23e40ec878905ee 0x20bc10c81d310e2 0x1020e9c80d0412) (w 0x12841d541d98142 0x86619782d88413 0x7c216cc61b0229 0x29422043899876))))))) (q (q (q (q (q (q (w 0x110645583c08757 0x1a52265c8a70d65 0x20b2354ccc30bd2 0x15408b442f885e) (w 0x1d162f28c948e47 0x1d123b3c697191a 0x32340a08697029e 0x1d160a781410d2e)) (q (w 0x1a5634a85e50f61 0x1eb602a8cf31829 0x322a3f0c5e51061 0x1c423fbcc950bd2) (w 0x31c4401482f87b2 0x20244038801101a 0x201c104880c9063 0x2c2a104c00b1012))) (q (q (w 0x13d42b0484d831a 0x1ddc09987108ac3 0xbcc0e948698eaa 0xff619383fc83a7) (w 0xf1a437c5950af1 0x9cc00548718626 0x228e09888a284e7 0x3342249c4930015)) (q (w 0xc942bb48a78242 0x2d60d980b48aef 0x225a0d9c1210f59 0x17a436147ad8bce) (w 0x225e00588c48d87 0x13f237ec5e50df9 0x2c12344fd87ae 0x22ae16e8b5e848f)))) (q (q (q (w 0x17a43b480ed0ff1 0x1c82462c1211746 0x1c92480c7250bd2 0x1fea483c7270bca) (w 0x1d72485c7f90bca 0x17a43b249218266 0x17a43fc492f8ed2 0x179c3b249318fea)) (q (w 0x1d3c2ea49338ed6 0x77e0ef857c927f 0x156a23ec54508f9 0x14c41cf855f035e) (w 0x2843ec41af8746 0xa74378455b8e7a 0x209407f87ea9297 0x303c0eb48258ef6))) (q (q (w 0x2556129823e929f 0x1eea4abc28104fe 0x32ec28d4961973a 0x42447a45118a22) (w 0x23b416549638216 0x25ae1fb823908d2 0xff454089990dbd 0xfb421f43fd89d2)) (q (w 0x41e1c581068dbf 0x256e29b895b17a5 0x69a10bc2170ac1 0x158628881a78b32) (w 0x1a9a4b7c3351a29 0x1cac3be87d708ae 0x25ee2128b4092e3 0x26a24c0c3410dd6))))) (q (q (q (q (w 0x4541de83bf0742 0x264e0d58696930b 0xbcc4cbc5b10ee9 0x1e344d5877f1326) (w 0x159450a874b1206 0xbcc3ba499d8eee 0x11437387cb1343 0x26743c381930bce)) (q (w 0x240c3c6801d0eee 0x1dd200eca150e96 0x26a60c0899d961a 0x1c2437386011256) (w 0x26ac3bf80450bc6 0x743c48a150e96 0x240c3c687870bce 0x14ec4768982936b))) (q (q (w 0x19aa476c2df173a 0x26fe4ce866b8472 0x1e244da8ae10f16 0x1dfc5f98773003a) (w 0x1d2c481878d1356 0x26fc3b9401d942a 0x1d2c3c689ab0efe 0x1e24481878b142a)) (q (w 0x18044d449b597e6 0x1142f1868f0dce 0x1dfc3c385e711ee 0x1d2c481878d1356) (w 0x22524d4c789142a 0xbcc3ba82df173a 0x240c3c689ab0efe 0x1dcc3c48a150e96)))) (q (q (q (w 0x236c47549bf97e6 0xfdc47689a0938b 0x26fc13989c50efa 0x240c3c689ab0efe) (w 0x1e2400e8a150e96 0x26a45f98773136a 0xc3c3bb47898eee 0xca44208bae91db)) (q (w 0x171c2cb859909ea 0x21063c488ed0b86 0x13d45d7853f0eed 0x1eac2e185c70b32) (w 0x21043c4801d0956 0x8743bb453f8936 0x16f42cc8563175e 0x28e44c2801a8b33))) (q (q (w 0xea429f80b50b32 0x210425587ab0652 0x7448189ab0936 0xea624e80b58f12) (w 0x24fc29fc2df1339 0x127c1cf45998b02 0x135c3c2889d097e 0x2b042df86410eb2)) (q (w 0xf0c1eb8a3b0ef6 0x27143be85990752 0x1e344d5877f016a 0x743c18a150e96) (w 0x1e242b289031326 0x25845bc87ca816b 0x5c17e877505be 0x1c143c2805906d2)))))) (q (q (q (q (q (w 0xf0c1f486410766 0x14fc2eb439f8e96 0x1d2c4dd851d0753 0x1d644718ac1073e) (w 0x6c3be80450dce 0x15944c980b50ef6 0x1e3400e87830f12 0x28544d5877f1206)) (q (w 0xea43c6439f91b6 0x15944c98a150e96 0x2d44dd851d0f12 0x1d3c24d8903003a) (w 0x1e2448185651326 0x187417040b5873e 0x321c26484a509ba 0x1db43bd801b0efa))) (q (q (w 0xbd43b985650f02 0x133c00b8a890eee 0xca43c282df0eea 0x160421587ad0baa) (w 0x1e0c50a874b1356 0x227402286e7003a 0x1e343c385e70eb2 0xb863c480b51206)) (q (w 0x1e2c1db849f1aa5 0x1e0c4d5801b138e 0x179c3ac889d003a 0x2d4481878d0f0e) (w 0x1dd21cfc78905c2 0x127c55d43b7854a 0x14fe4a684c50f16 0x14fc198843b12ad)))) (q (q (q (w 0x16343b983b702f6 0x119c5ce80f50eea 0x2a241de836908c6 0x1d2c4d5877f0ef2) (w 0x23dc3478565142a 0x178c323801d0f06 0x1e1c2f38759113a 0x1e2405a89030f1a)) (q (w 0x3d61cf877d05c2 0xede13a817b0a7d 0x1dcc4cb82bd0b3d 0x1d2c4d5877f076e) (w 0x227400e8783142a 0x1e343c385e70eb2 0x1e2417080b51206 0x133c2c68328876f))) (q (q (w 0x259a267c5b10eea 0x1f2c0e584670072 0xb7c5ce89610096 0x5dc0bf82fd0eea) (w 0x5c26787730a7e 0x1df407a8ac1076e 0x1dfc3c08779073e 0x1a3c50a874b1356)) (q (w 0x1b9c00e878311ee 0x22742f18601008a 0x1e343c385e70eb2 0xb843c480b51206) (w 0x12c0c983a88097 0x1143738a150e96 0x240c3c687870bce 0xa9c260404b816a))))) (q (q (q (q (w 0x167c24f82fd0ee6 0x13642d887ab0eea 0x126c5e889c70f16 0x1d6444e82e10096) (w 0x1e2405a87870bce 0x1e343a5801d0f06 0x26ac4818a150efe 0xda424f8698803b)) (q (w 0x238c44e83b3097e 0xbdc33886e08097 0xbdc43440f58916 0x2ea207ac48b01ea) (w 0x45a07ac0f511f6 0x2e743a941778fee 0x2c743f781cb81de 0x1c7c0998762854f))) (q (q (w 0x884014807685c3 0x88629e89888053 0x1eea1cfc4ef1205 0x32dc3ec43a98382) (w 0x47e623811e876f 0x1d943b487a30ec1 0xcac3748bba8937 0x1d643658504899f)) (q (w 0x2c401880906de 0x1e2c22b872a8a7f 0x1c440da83c88b1b 0x159457343c99016) (w 0x167e0558c068b33 0xe5e1cb839d0a09 0xe760d081990981 0x12a419d8b551615)))) (q (q (q (w 0x1d3e49d801a8b7b 0x170a0d7cb03035d 0x2f543ee40938126 0x1d8e0e088b08ec3) (w 0x26aa420c00b0bc5 0x2b2455a42298452 0x10dc13f48ed8a5e 0x129434f8c1d0df2)) (q (w 0x191c3ac889d0982 0x136466444378bc6 0x1c4434188629277 0x24fe1ec895c90c7) (w 0x12ac40182471869 0xca41bf837d1012 0xf5459d895d077a 0x5c17a83030eee))) (q (q (w 0x276c401437d8602 0x24fc2558913048e 0xbd418187771012 0x1cd2123c301002e) (w 0xda445183c10042 0xa0c39d81cf0bfe 0x109421584a90afa 0x200400587ab085a)) (q (w 0xbec3f383030eee 0x31d43aa832505ea 0xdf412389591006 0x22dc401402185ea) (w 0x1ddc3aa80ed0016 0x201a141c2f5048f 0xda449f81c11102 0xa0c4ac84171012)))))))) (q (q (q (q (q (q (w 0xc0c400800b0222 0x203418080170fce 0x31d417a82fb0042 0x11a2010c2f511ea) (w 0x372088c3f701fe 0x8438883030602 0x6d4321402185ea 0xd9441b40dd9016)) (q (w 0x12dc258884510ae 0x6dc10588828507 0xdf61bf85ae86cb 0x105e00180050041) (w 0x30ba321c369147d 0x347c20b4837828e 0x210617a8840882f 0x245a064c0c91381))) (q (q (w 0x25cc24e485790fa 0x1b8432688689103 0x2e324abc2f51147 0x30743a84961825e) (w 0x1d4c16e875505ea 0x261a4c2c74d0ebe 0x29c427287cd04aa 0x14a42c185e90b6e)) (q (w 0x261415e82e489cb 0xc8432a84e504b6 0x1b3429485270cc2 0x1d7c37987ed0dfa) (w 0x1eb42f487570e9a 0x11d458442e58b06 0xfcc1f8875d0eb6 0x1a7c25187a107da)))) (q (q (q (w 0x14a43e685f70836 0x1d7c3f686fd04b6 0x1eb42f487570e9a 0x16e42da81a10b06) (w 0xfc62c187a30bd2 0x126c1f880450db1 0x1da42c185e90a8e 0x1d540a6831687e3)) (q (w 0x16dc2aa82970416 0x116c27183550e52 0x1d521aac2d50bd2 0x155414b820b062e) (w 0x187425184d914e2 0x12741e1890f0be2 0x116e2f4874d0ebe 0x95422d814d0ea9))) (q (q (w 0x107439484650f42 0x14a41aa82e508b2 0x1bf436086d905aa 0x1eb41f880450fda) (w 0xb963b485830bd2 0x30621aacbc70a25 0xfc60e088b1189a 0xfc4106820f18c5)) (q (w 0x11145ae43f1981a 0x28945c3445996ce 0x7c3da445b800e 0xf3224dcb6b16e6) (w 0x138e00d874f1532 0x165c22581df0b85 0x139619481df880a 0x287a154c4f50551))))) (q (q (q (q (w 0x2844444497892e 0x131e263844689eb 0x118a029c0530651 0x27345e845278d1e) (w 0x16d6313849c8a53 0x2842cd829d1439 0x1d643658c788b73 0x195603089668c3b)) (q (w 0x11a20e9c1d31019 0x1a3c07d861500fe 0xa7413f46fd8e76 0xeae22b83aa8e9b) (w 0x110e1fc80a90885 0x1d3e24e898107d5 0x1bba3abc14d0939 0x173c2b846ef8646))) (q (q (w 0x1d7607b87548eb7 0x18bc11a83f50ae9 0x1af435c86bb0872 0x78c0cf854b0a5a) (w 0x220c1a98035002a 0x25e43ac889d12a2 0x12842e083990e12 0x1cd4179873283c7)) (q (w 0x1caa11ac7ed05be 0x19c39743f580ae 0x18be0a08a0e8a5b 0x174235cc2df0fd9) (w 0xbcc39a46bb8b06 0x1cbe0a48c7c8d7b 0x1cd42ea82df0e52 0x1d242f280450dce)))) (q (q (q (w 0x1d7e35e87330e8e 0x15f4045812b0195 0x10344eb8a770b6a 0x1f2c06c86e68197) (w 0x285428e872905be 0x1af439985e51376 0x32c00d83d70e7a 0x1d7c2c181d30b02)) (q (w 0x6c59487470e92 0x16042c181d30196 0x32e3a387490ebe 0x32e06582f50e69) (w 0x14b206cc12b0e55 0x1ce467a87010b56 0x239400d89d701b2 0x23ac2bb84f315ce))) (q (q (w 0xc3c39a40d98196 0x288446d842b0b86 0x32c06c83d71652 0x3660a7862e8197) (w 0x296439c849d0e6a 0x19d45e4452d8196 0x121411a87288aef 0x74c29689b70e8e)) (q (w 0x8d60658ae10e92 0x1d044d585770e79 0xcac5ff85e50e72 0x2a5c2028747088e) (w 0xf0c4db83e3046a 0x1d240658a590a5a 0x8d623b84e28197 0x11dc241896f0035)))))) (q (q (q (q (q (w 0x19f21f1c0cb1206 0x4ac188872b0016 0x319c04d812f1196 0xcf424587290e7a) (w 0xf8c4818ad906ba 0x137a095c0cb08ee 0xe5c0f082590b0a 0x12fc28285750e8e)) (q (w 0x1b2c36685bf1792 0x1a2c2c088e3113a 0x118c36786b70d1a 0xdbc095844b07da) (w 0x1ce44a487410942 0x2b64385832b06ba 0x1cfc0e987370e5a 0x11dc39e8903136e))) (q (q (w 0x32c24183e30196 0x78623b80ca8257 0x4ac0658adb1205 0x2512065c3e303c2) (w 0x2fdc4d5412b873e 0x1cf404d89d683c3 0xf8e2508102872f 0xfaa26fc1e10035)) (q (w 0xe961d28d33084e 0x179c16f80f71129 0x240c394873d0e92 0xe940b288371356) (w 0xbd439884df03a6 0x1d0c35e87330e6a 0x36424e44278196 0x36639a8739084e)))) (q (q (q (w 0x109e2f382df0d11 0x1d2448184770e15 0x1d0c0e98239084e 0x36417a87310196) (w 0x12740a0872b01da 0x1ccc39a835f0e52 0x199c25544e38d7a 0x4ac2ca811f0126)) (q (w 0x1852049cc3d05ea 0x179c07685b1072e 0x1cac27180930e92 0xd7c09781410e52) (w 0x1cd40658743093a 0x3640d186bd0e66 0x10439540d98196 0x100c09781410e7a))) (q (q (w 0x2e0c375874f0136 0xf4408a83cb07b2 0x1d0c2f486bd0e66 0x1cd406c87470196) (w 0x1cf43358748823f 0x121439489ab1206 0x1cd417a8731064a 0x3643a386bd0e66)) (q (w 0x231c61b84d28347 0xfd21cbc35b06c2 0x1c041cb83eb0df6 0x178c32381a307be) (w 0x1af439981d30472 0x1cc406c87470bd2 0x47c39c873505ea 0x47c26f80cb0e86))))) (w 0x23f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600871),(5,1572993),(6,8966099522201434030248),(7,657604719695413264),(11,1425454),(13,133605294268622),(14,13423067166),(16,963884131992879242),(17,1085481322133446801),(20,64080743203950447631270033),(21,1139547611097522345),(22,12953460790),(23,128103306305670),(29,8892398125847945208020),(30,118210789040295),(31,1094495120404078731),(32,4722776342873476685846),(33,1058470171138973835),(34,3383424),(36,1932103070121582618),(37,8620648075875979376859516391514182),(38,2353044271366085089298874074783786),(39,16926990787607296603275286),(41,75264598429080214484648136),(53,1117024662808698958),(57,9298240006262598221958),(60,139104933011697),(61,2332724719933924086383570313297926),(66,14698537158),(71,8486322008206566809616),(73,1139547611231428794),(75,138555110064257),(76,64078972100324597892792456),(90,132504574214174),(97,118211795673235),(99,1117024663614005338),(100,968389382498607239),(101,132505580797976),(106,1139547611097522349),(108,136903627309080),(110,911196411547415071453705011247),(114,73451135939714570308608226),(122,1139498677259337761),(128,896306371543924372040243961903),(129,109412398870107956041179215),(131,8966176086146227085451),(136,104576326557677776622018591),(137,139104396075184),(138,14228791503),(139,1117024659587473438),(140,16979845265),(142,864791194214522903),(143,1040449725449568280),(148,1288047087694594070),(149,139104933011687),(150,968361891486449817),(161,10537345169),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(177,14905419600110310195234),(178,13490462865),(179,950359037580492934),(183,194621209362531),(186,2089335797133173826439968242941962),(187,9150666011341589848111),(190,139102651015367),(192,7708172398800220013494626989596701),(193,10847144907794660253702),(194,9187573052624927580329),(196,623993417178057513059625566343),(200,864759305894289491),(201,8855491084563197567006),(203,4722884455657577693222),(211,1121529913650462901),(213,16712081522),(214,8966158071747718054092),(215,8892389113699075989684),(217,74961296707196870690463775),(218,1080969473349263407),(221,2170465435547780508135207559380998),(226,13355924648406880313355),(227,129207314809039),(228,10994736881380184383498),(229,6862900449929091866651),(231,576510785049026589),(232,12766061192959392145434),(233,1982578),(235,837765199746654346),(236,38688983800832165461352473),(237,9298240006267967193133),(239,1121529912308179130),(240,133605361377489),(241,11693395901397533929811390012770551132068507861026),(242,1558308699096408090),(243,128452353101016640017219596),(245,626472622208528154501192302766),(246,9298140900131283918875),(248,1121528813870252205),(260,8929278100444950724658),(265,954878032853196831),(267,1121528812326477993),(268,103367400792108542871592982),(272,9335137995814782705837),(276,14698094737),(277,1080963428250927248),(282,1139544312562639063),(286,11289920813158069854226),(287,282270278373146871828672757766),(289,11437499272096353927190),(290,9150422813659485626426),(291,65893541430376105239044155),(294,837769598330101906),(295,1089971177462849682),(299,11585118260681968443421),(302,1819518574713471015),(306,1117024664621293736),(308,1116998272919207993),(310,1121529914053157045),(311,9298280542511964856504),(312,1080981022584717456),(313,136905372213377),(316,70374851756058),(321,1666464917665529957),(323,1117024664419311718),(324,9187573052624995147950),(325,139104932528309),(326,11677589535),(328,1094498968695120058),(330,571983915489858026226276548746),(333,2454416691398852932159992309563398),(335,247605237042488134778759692312),(337,225331384312115152915699851293),(338,1531950),(339,8043618172539943247899),(340,136905372598441),(345,136904701386921),(347,9187577553474702426318),(348,132506990739668),(351,7416311780443507851297),(364,9335174029561080455375),(365,960671695881713977011655163933),(368,8633778867209890963487),(369,3408064),(370,9150287690829002579996),(374,905310396990292001),(376,5111645121197224928264901618827420),(389,927841588460568607),(393,139104932995265),(394,120410483581133),(400,14942313105852063088706),(409,12027664488512367419398),(415,1049465171444646094),(421,118210990121095),(426,9298240006267967348906),(427,38689869442725882091987023),(431,13960224925),(434,797231150879072294),(435,86446239720617418101612566),(438,139104932995279),(443,12175256455500821782538),(444,262473514573395310948597170186),(445,9187523510829667803318),(446,71032730763038616022532234),(448,118211594543305),(452,1121529914053157037),(454,113262584094878),(456,8634062630277010899082),(458,55616786528941771397922950),(462,1612345298024603689),(463,139104932929767),(465,129207784546474),(466,75264561576124463644786832),(467,132505178193967),(468,4722848401019082498074),(469,12618117929805699014681),(471,113262583226439),(473,1504246261309063238),(475,8043618185727237677083),(476,136903627776207),(477,968389382095683719),(482,13577366650333038239821),(483,1139547611097202766),(484,911196411547415071453705003055),(486,132505379938511),(487,70730204169238078947467402),(489,1121528814205788361),(490,116562259992721),(495,14228791441),(496,132505379938449),(497,896306371617738378730550288463),(499,1121528812594897041),(504,2219279537822230558385116416974771931246406522015295201298),(510,1121528814138876111),(511,12470404365078758055954),(512,12470512453668838203410),(515,8855486620552029077654),(520,927847636916109359),(523,13893034119),(529,8560329705974331482318),(531,4612194957624229470234),(532,7859263322892843270280),(535,1135039061318180942),(536,13490184337),(538,9298275992726473170974),(539,11693362448918108144847275701522611863064840290338),(540,14351864145614343323654),(542,1932092074401251350),(543,1540279456911474710),(544,13893214406),(545,856757873700759479040140853267),(556,40379986168199147558125788063388024966),(557,9187564043223227007144),(561,190221619183690),(562,576524531696025650),(563,190221619118106),(564,1558295504352788506),(567,284753715308032908034016755737),(568,623997044324487282064853745838),(574,623994324019996184319509495980),(580,16309199026),(583,9298276039463032750258),(584,199018785882147),(585,136905372688513),(586,14161682639),(587,1035946125889773774),(588,3357676746823233151001),(589,8523413693780991590574),(593,194620672491619),(594,194621209395299),(595,10551929453568162258970),(597,15705358563),(598,16242229475),(599,16242262243),(611,9187577554025263587538),(612,108202698242195238399959087),(613,37781108803955435071840278),(614,105562780590111),(615,5030639293108927070428496643227719),(616,4722852930459380867114),(618,1058472916629209118),(623,133605092892878),(626,9187573041627999568058),(627,891425031574052344718489354278),(632,11437499272096421175318),(634,86441553675610017862246425),(635,1085494518957547689),(636,623994323983066660777061744699),(637,11142090152090762821673),(638,8892389117548708970705),(648,1058470170803470504),(650,8670987641972487217325),(652,708167595791243854139286085654),(659,235851351736394),(660,9298280537014809133212),(661,1058462474557808840),(666,1135039612953682121),(668,132505111175335),(669,1558295504352665629),(671,8634058116775201751119),(672,9335174029561348718773),(673,9298244509318174482601),(676,136905506611381),(685,8043600154838469697559),(686,3506368),(688,9187573052624592257192),(691,12550004767),(693,114852675792885822152736819),(695,105563720646735),(697,1121529913448865973),(710,9150296712869919252510),(711,7600761203478323535903),(712,136355549028477),(713,4125806661722910743014263376384913609589063714),(716,1135044011469906035),(717,10551785325185745502233),(718,1581102),(719,11437373171306787553299),(723,626472622208523650349258932396),(724,1135041812513841332),(727,8670987639222433071242),(728,8965694149300729634845),(729,9187523489386238115992),(730,16175030432),(732,36572035410387666330664985),(733,16711852216),(734,8966176092743297212554),(736,576519582752784426),(740,9335174030106943537182),(744,563013732679901244),(748,86441553801710807428620317),(750,15906717885),(752,113262584094767),(753,3539072),(757,139102113751193),(758,114363102060679),(759,14499438098204019736582),(760,14315123789751604543522),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,13651153631026661179442),(765,1896072624640409638),(766,4422075381112613579960434238414870),(767,3514655),(768,3547451),(769,8855473083357954695207),(770,9150639005139001606187),(771,3514653),(772,3547421),(773,954878032853196847),(777,297135834677144667480610062360),(778,576478346570055702),(780,9298276032309361516649),(781,1139547611030405333),(782,7674777850162031976490),(783,819750800297426998),(784,139104933011640),(785,13893156939),(787,16175030481),(788,1094498968963309715),(790,106115087073334),(792,1558295503815794719),(795,3481903),(796,3547439),(798,9298280541963685683407),(799,13208332681418425950255),(800,38689574294820702671994959),(801,16174932043),(802,869294794445807670),(803,3547447),(804,8707921672960638042284),(806,13892788369),(807,3416379),(809,14228742344),(810,16616688732438838669019731254139150346),(811,1040451924674601105),(812,3285347),(813,2028466291749516060052333485178886),(814,3318099),(815,8486466158589753491590),(816,15052993570294320398402),(821,37783396492986988307603485),(822,98968060395688),(823,10670956561),(824,16979796113),(825,132506923425997),(827,1035926881885814886),(829,1711436585998639164),(831,139104396042416),(832,3514711),(833,16174522521),(835,9298253506070055223452),(836,576493741612089370),(839,3514715),(840,1532033),(841,1080944184179867760),(842,9298276004824792498305),(843,1135043456143466526),(844,1135039063265132746),(845,4722762847470307696671),(848,11585118278274758623261),(849,108207347222540874022666310),(850,1058466323049701515),(851,4722830402015615115286),(852,9150666023438097121409),(854,1711436585461702716),(857,10551803340134145040406),(858,3416427),(860,563016481592795165),(861,4612231017211802509372),(862,12550602776),(863,122408203798455938494070850),(865,544997684231667760),(866,1139544312226742453),(867,103367622207080622914215958),(868,576491542320398358),(869,3481963),(870,3449203),(872,4722911466257004249113),(874,9335174031210683621558),(875,563012083009585200),(877,113262583857296),(878,13208918209852317950050),(879,1540347076943732758),(880,864778000343957537),(881,14161633480),(882,9298240006267967594703),(884,74962367014719950362837190),(886,12953297041),(887,9335169526511208890573),(888,576527280542253112),(889,3440768),(890,9298276039463033012434),(891,9150404784419313778742),(892,576527279736946744),(894,4722776351119813894163),(895,623996742093032377856596500680),(897,711654513233231905),(900,3408000),(901,1089990971021189321),(906,927828394321231919),(907,1753174),(913,9150666011340582543377),(919,16174817437),(925,3506304),(930,9298276011970879561775),(934,11437526291493953937430),(939,13960224921),(940,3473536),(941,111830250518345513156714546),(942,864776896469491739),(944,8634112154473641828406),(945,91277847448039477437923375),(947,9298275992728285225007),(951,576493191252230170),(952,16174538909),(964,133054330028062),(967,1040445877025063113),(968,563012083009781840),(970,819735405792378934),(972,837768498281513018),(974,132505044336838),(976,576524531696156754),(977,544999334170386520),(978,136901546647657),(981,16309305557),(984,1135006073687965820),(986,118211392749703),(987,113262583988382),(989,576493741612023834),(990,4722848401019082522671),(991,8855419042361449373723),(992,1085496717980852429),(993,136904768495777),(994,1094495120404373705),(995,1094503917571096746),(996,4722848400468722704410),(997,14020102025498287628317),(1003,963870386419859479),(1008,1117005965943611470),(1014,68727597850684),(1019,9150666003644001148959),(1041,139103724765391),(1042,8043708259925788049435),(1047,114912858210320),(1048,916148777717380262761917317170),(1050,8043744286519219970071),(1051,1286289),(1052,10551803352778528759833),(1053,12952657951),(1055,576490992228941846),(1056,3539127),(1057,136905372393641),(1059,28455182449),(1060,563012083009732650),(1062,1040455772226838663),(1067,139103993290959),(1073,8892195420977785741343),(1074,7708172342585058639871938595741722),(1076,864778000343892001),(1079,1139547611231699154),(1080,139104932995150),(1082,133605361377478),(1083,12618090908207934595091),(1084,12281569311),(1085,196819561537571),(1086,129207314800841),(1087,174245343079359018887799839951105105870879),(1088,118208238633105),(1089,576487143736950822),(1090,864793390217551915),(1091,2941231),(1093,129206509478033),(1094,3449209),(1095,1094503917638443206),(1096,1135012667334762611),(1097,8486484160886587252763),(1098,4722884429816101527578),(1099,8929278100444950347814),(1100,9335169526511208628397),(1101,122407096840672632358789126),(1102,3481959),(1103,4722884429266077171738),(1104,7302553858654636807934968194465862),(1105,932350686586437665),(1106,927841582420713503),(1107,708167596529302768272017711126),(1108,1053968769527734371),(1109,114852675792886373519155245),(1110,4178636939805184104210838994542614),(1111,3547423),(1112,11142297321521979711530),(1113,13892198471),(1114,188030850195478),(1115,576523980329639962),(1116,118210788794503),(1117,120410416398475),(1118,1094477525801844870),(1119,13893157009),(1120,29922832695026112912244742),(1121,34714767716475112885402438281566097306805923577890),(1122,74962256091017690671734811),(1124,1499182),(1125,72846340956976084891861126),(1126,837771247731761298),(1127,11677589521),(1128,12885917786),(1129,1139543212648366292),(1130,7490080713748104462364),(1131,1139547611231568050),(1132,1139543212648317130),(1133,16174932128),(1134,12952387614),(1135,37783174879836731571675161),(1136,7932820615056929751176),(1137,3481935),(1138,16174882976),(1139,3449143),(1140,102266997989522),(1141,126458267287752),(1142,9335137998015014060238),(1143,2580767),(1144,9298244509318241714383),(1145,1134987379708313724),(1146,105562915291270),(1147,28723617905),(1148,16980254927),(1149,16980238496),(1150,616567590146571189319584022696),(1151,14698553551),(1152,1117024658647949328),(1153,2072776),(1154,116562259869774),(1155,1135043455203942416),(1156,1302574),(1157,1135043458022514746),(1158,119860593516682),(1160,3449175),(1161,133605831123122),(1162,2547999),(1163,16980336840),(1164,3416445),(1165,819743101433790518),(1166,864770295507181593),(1167,120410952876179),(1168,8043483027159472398353),(1169,1139547611231699122),(1170,1094504467595583658),(1171,777502515631795554164232568879),(1172,16980517073),(1173,3416411),(1174,12765664862997775466522),(1175,1117024659453255708),(1176,1117024661466521658),(1177,1135039057962737692),(1178,9335137963375833579550),(1179,1292583126337929242),(1180,139104932995256),(1181,886401642377635721902182293551),(1182,118211460325577),(1183,127007485730951),(1184,1135039057694302232),(1185,1135022013384884302),(1186,139104933011688),(1187,138555177107571),(1188,626470808782878213465190285513),(1189,4722911482202137485337),(1190,13208413754460270542886),(1191,56221766037669437796352171),(1193,8633787858466026315806),(1194,282270278373169389826809610246),(1195,932345738784112673),(1196,15772377295),(1197,9335174031210683383981),(1198,127007553347719),(1199,94905289007684416478355482),(1200,13892722721),(1201,986393882181984390),(1202,8486484158686758821927),(1203,2028404386284037923462673126735878),(1204,968389932388810902),(1205,284753715308100463677694885914),(1206,98967590625448),(1207,1085485721925050569),(1208,4340886313113935610648314830774302),(1209,118211526967441),(1210,9150666051479267508390),(1211,129207784136843),(1212,3416435),(1213,14161666246),(1214,1139543212648317098),(1215,13651108582383788974135),(1216,15503909071),(1217,11585073225236054728730),(1220,1085497268072218825),(1221,14698537120),(1222,1058466323049865370),(1223,14020088512500852023325),(1224,14698537162),(1226,1116998270905163831),(1228,15503843529),(1229,118211393167510),(1231,118211393192086),(1232,106113475756062),(1233,1094495120404332698),(1234,9298240006267967209642),(1235,3449191),(1237,1794248),(1238,864776898751209531),(1239,13208413748962376736809),(1240,1044940675055788147),(1241,986406529182908563),(1243,16174973137),(1244,113262583742511),(1246,945864786285084758),(1249,16711614569),(1250,1085493968463528096),(1251,1121530463741853896),(1252,128107333427404),(1253,12886204462),(1255,8486430115490425069607),(1256,1679520),(1258,127008022716551),(1259,133605361377430),(1260,8560329705972183711912),(1261,133605831172309),(1264,819734300642893855),(1265,819750799357165599),(1266,120410617782426),(1267,10551929440923711389721),(1269,118211795427475),(1270,262466865186225991416331452422),(1271,13355924648408021327914),(1272,2028466290842674116885172300431366),(1273,1099011915513651410),(1275,9335137998015349399721),(1277,109412682498185),(1279,1121528813870252208),(1280,9335169527061702738093),(1289,900821639964467334),(1290,1638557),(1291,1139539913509298381),(1293,16712106041),(1295,1035946125889749192),(1298,124806650757288),(1299,1085494518957400233),(1300,128107064975561),(1307,11585037196439035723823),(1308,9003105606939157643476),(1310,139102114029721),(1311,16174932170),(1313,127006881923177),(1316,1121523315976560841),(1317,11437373169657520209951),(1320,819734302320672799),(1329,9298244509318241714380),(1331,15906537672),(1332,94904624852840169098043423),(1334,13208413754460270772294),(1335,1089990971021205705),(1337,136904701657257),(1339,133605361377415),(1340,9335169527061367193780),(1341,119861130453138),(1343,1040455772629491847),(1344,136905574195431),(1345,129206576603275),(1346,1121529913046376658),(1349,139104932765880),(1350,98967926169768),(1351,76171292834334579537576138),(1352,1121523315976626377),(1353,9298240006267967471818),(1354,136903225057464),(1355,1121529914053157077),(1357,12507189738243388162054),(1360,8966153568148090634440),(1362,9298244509318241714379),(1366,1085495067505336481),(1367,819754099772031030),(1371,9187573055923731357870),(1372,12214255646),(1373,9187577560622870315190),(1374,14429634643),(1376,8486430102296889712670),(1377,132506990542953),(1381,1040418382992457758),(1382,118211594150041),(1386,1139547608614240440),(1387,7933036814227255296024),(1389,1089998118048161993),(1390,1085494518957547718),(1391,8966203116541158547657),(1392,1135044011537342695),(1393,1666456664482406450),(1397,132506990485703),(1398,132506990485680),(1399,118210788843673),(1400,133605092925590),(1401,1085495067505336465),(1402,76171477315286115515269330),(1403,14351864145614947368966),(1404,1094504467595583690),(1405,7627107077052457967525339046019156),(1406,1139544311555875029),(1407,9335147005214604058805),(1408,222108463186019),(1409,1085496717980950733),(1410,14429634631),(1413,127008761258150),(1415,8966180598543021719758),(1418,1135039612953878729),(1419,14429085719),(1420,1666466566462398514),(1421,86441553801713007995387935),(1423,136904768495769),(1425,1612416766616059942),(1426,1135044011537080521),(1427,13208990287230585585702),(1430,106115086336030),(1431,75264524642109965081100456),(1432,132505044304017),(1435,136904701190297),(1436,3039519),(1439,138553096478876),(1440,14228775110),(1441,1094492920844198035),(1442,601707171482019217629267410998),(1444,963853886832238615),(1447,869251356622643230),(1448,8633913996085943459883),(1449,13651113095330338922551),(1451,9335169526511208620205),(1452,98416425255046),(1453,14430126103),(1454,8966135548799832473746),(1456,1094498968963571890),(1457,73450582456316567458594962),(1458,3367548648892260790728930442054176270729756678),(1459,8523413684433464967302),(1462,1612398074918617126),(1465,69823804979453883109982342),(1466,1058470171944542378),(1469,129204025663563),(1470,1612416766616289318),(1472,11437499272096421175334),(1473,127008023109782),(1476,11585118260682304167978),(1477,13892845725),(1478,13892845713),(1479,1058472370632253579),(1480,13893189777),(1482,9335174031210683580598),(1484,86871082917935),(1485,113260302041135),(1486,711654509138894875),(1488,7600896314770914394139),(1489,8855274911783164182555),(1490,1085496717980688557),(1492,113261375897744),(1493,105563720114223),(1494,113262583857199),(1497,105565197271208),(1498,9298276039463032791218),(1500,1094503917571063974),(1501,1035945575865385031),(1502,1094503917638443174),(1504,1139539913509036205),(1505,132506722140336),(1506,224308023312483),(1512,1135026967093182620),(1513,1139547611231781052),(1516,7933045807683017572498),(1517,837756401773658159),(1519,981871589849776175),(1520,13577348635934797389872),(1521,8892141388778314014750),(1522,1121528814205984944),(1523,1049465722005807314),(1524,1558304301049831450),(1525,1139544862318485692),(1527,1085495067438088337),(1528,13355929156955920621615),(1529,12282216478),(1530,1094502817254269129),(1531,1094495120404390089),(1532,1094502817254269082),(1533,139104932503705),(1536,11437373169657520111647),(1537,869298093987987513),(1542,109412398870107956040917039),(1545,13959946393),(1547,1058470171944239243),(1550,123617129618052973334986786),(1551,13208337187768711438383),(1553,1914089222441812010),(1554,117570471193471488694116358),(1555,132506923524303),(1557,132506990280849),(1558,1085497266528706761),(1559,10738704529),(1560,1703969),(1562,8966135553199758000274),(1567,14228390033),(1568,117570471175457090184601610),(1569,96768768655403),(1571,139104933011625),(1573,13872496542763753201720),(1574,14942159963120948469778),(1575,1612416773058781222),(1576,16174547089),(1577,16174538897),(1578,11437229051169768464411),(1580,13893116049),(1581,950361788171845811),(1582,1139543212648169648),(1586,132506722099376),(1587,16980517024),(1588,139104395452569),(1589,136905573802137),(1590,139104932528288),(1592,111829881547431942942285874),(1594,13892821137),(1595,13892837533),(1597,16980254865),(1598,16174547101),(1599,927827288299659292),(1602,1053955569616281631),(1603,108202661326189092844003375),(1607,702640709861367836),(1609,12765664862997775114269),(1611,1121528812259319953),(1612,927841589400092719),(1616,105562780327967),(1617,105563720646703),(1619,1080977170870698031),(1620,113259361722399),(1621,927843788423381039),(1622,6862837339606898417691),(1625,136905372786872),(1626,134702188298408),(1629,130304208887976),(1630,136905506594969),(1631,959354691829022856),(1634,111829881506892948957519927),(1635,9187343341552718413977),(1636,108203104088588605979025455),(1637,1053929181337477167),(1642,132501889859631),(1643,6862891436128740794384),(1644,1080950781652107311),(1646,113262582947871),(1647,1035941170838364191),(1648,76473450479738993033724076),(1649,936857584748593199),(1650,9298212957725321977899),(1651,1000289707586574404256400736290),(1655,1117005966950203439),(1656,1085497266528452713),(1658,927825088202604561),(1660,1035914782559297553),(1661,8043492068451037167649),(1662,8855148809893817745441),(1664,11585361491348481859613),(1666,981871590654828571),(1670,1058470171944280203),(1673,76473708761179823500034248),(1674,132505379922118),(1675,104580717400720310446309402),(1676,1085496716705276043),(1677,132505043869767),(1679,118211393020039),(1688,1094492920978464918),(1696,14698536993),(1697,113262650966160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1acc67a809b1a61 0x50439487010e56 0x1ccc0978149029e 0x1cd435e85e3115e) (w 0x1d0c06c87470bd2 0x340439441a38196 0x1cf450a84890e92 0x23fc1e8811511f6)) (q (w 0x178c30081a309be 0x1d1c2f486bd0e66 0x68e065874301b2 0x1d2439e866b0e51) (w 0xf4447d88ff142a 0x1af439982f50e62 0x68c0e980d90e8e 0x17e43a443978e6a))) (q (q (w 0x125c53783ed08ee 0x1ccc0e9823911d6 0x1af40d186f30d9a 0x1d1c2f482f50e62) (w 0x32c3a1811f01b2 0x16720d1c3970e6a 0x68c0a787010422 0x136402286c10aaa)) (q (w 0x17a41e1811f0e7e 0x3643a380cb0e86 0x109c56b411f8e6a 0x3b417a87310472) (w 0x52439481410e56 0x1af43998735093a 0x68e0658743023e 0x112c39e83ed0a75)))) (q (q (q (w 0x1854347809b13ae 0x17a40d181d30e76 0x3643a380cb0e86 0x50439580ed025e) (w 0x47c24e81490e52 0x33d435e87330e6a 0x53c0a087010e56 0x32e39a811f093a)) (q (w 0xca206ccbb903a5 0x74a08fc3d5127a 0x70443f41a3972a 0x8bc11b83f08423) (w 0x84431c86cb0472 0x74a1cbc5e30eb2 0x32b430a43cb96c2 0x53c47d43f1991e))) (q (q (w 0x19c02a882b0e3e 0x121617c800a87eb 0x9cc46d882b1996 0xfd4005449790c2) (w 0x14b617c878489c7 0x1794672800b09c6 0xbcc0fb84970c0a 0xfd443344e38016)) (q (w 0x14b400584e30bce 0xad463643f58016 0x319c49844e38016 0x138e00582f309c6) (w 0x27442da86830919 0x179c15a87f50b76 0xbcc2718ce51216 0x138e1fa81c10016))))) (q (q (q (q (w 0x271424c83f70e2d 0x2cfc2b2875315c2 0x16d40d587ef18fa 0x339448585e70fea) (w 0xbe43ba82f516a2 0xfd40e084e30e66 0x32aa24cc00b05e6 0xfd40e082f911f6)) (q (w 0x126624c800b05e6 0x164271c7e11065 0x155602c89068a5b 0x15de47584df15c1) (w 0x161639385e70e41 0xbd43f285e70fbd 0x179c3c345ab8016 0x161402a86058f1a))) (q (q (w 0x1f7c2f487e28c5f 0x2f6a333c00b05ea 0x2c348814f0282 0xfd624c83f50382) (w 0x12663a485e50e8d 0x19d645888871991 0x19f63f285e50fc5 0x2c0a082730ecd)) (q (w 0x2c17c862e8d17 0x1ade05080ca8d1b 0x1af60a0814f0c5d 0x1272367c35d19c5) (w 0x14d437f46eb84e6 0x1a5c03384e30df7 0x27ea375c3a70dd6 0xc5c1df81b1056a)))) (q (q (q (w 0x16140a783d900ee 0x18140338055085e 0x236a03bc00b012e 0x1542718907029e) (w 0x1bac4ff869700ce 0x1de0058077074e 0x121c01441b185f2 0x19f2014c00b07be)) (q (w 0x1a5a33ec00b05ea 0x159413746eb85f2 0xc243b381ab0b76 0x2172137c00b05f2) (w 0x1baa184c85f0bca 0x30aa375c00b00aa 0x1a2a137c26f0bba 0x9bc0d845dd829e))) (q (q (w 0xbe467c41b18016 0x6ac2b284af08e2 0x9be0fb800b05ea 0x15942578471011e) (w 0x89c0fb82f50356 0xb237fc00b0362 0x2c0d886ff02f6 0xcac3ce87d48dff)) (q (w 0x13143ec836906de 0x1f6c3b085b50a16 0x6ac00582f50fba 0xab42dd82b88a17) (w 0x173402642ad8016 0x1a4415687b10f32 0x19d428384d70a3a 0x18cc35a81ab0942)))))) (q (q (q (q (q (w 0x9bc38e404d83fe 0x269c2858497009a 0x7fc31986350d6a 0x159425784710dfe) (w 0x151c0fb82f50356 0x82c345821d0446 0xfd400581b1044e 0x9be2bf81d2809b)) (q (w 0x2c0d882270aa9 0x236c27142ad809a 0x89c345804d055a 0x232a026c00b0362) (w 0x208c19c835d0622 0x240c24188fb077e 0x10420d8c04d0016 0x2c4818c6702ca))) (q (q (w 0x13602689290362 0x30aa0d8caed1205 0x345a113c00b044e 0x2182156c77f173a) (w 0x9ba15cc8670bce 0xce61f6849f0ada 0x1046480805900d5 0x161224bc8fb0c09)) (q (w 0x2e6c24b805511f6 0x5941b086ce892f 0x1f0c24b43618016 0x59417c804d06c2) (w 0x12721b0c9030016 0xaea271c14f18f6 0xbd410d83170ce2 0x2e34035421b85de)))) (q (q (q (w 0x154480814f00ce 0x1ae02683610016 0xd840358485022d 0x1af4005406b809a) (w 0x166a15dc04d00d6 0x1fd43a1895f11de 0xbbe090886d1746 0xc341b0c5bb187d)) (q (w 0x13403580970016 0xb5403b430d8576 0x20e4306864f0592 0xbbc2f387fb01da) (w 0xae42d583f51282 0x2c17c860505e6 0x13415d8c2f1266 0xd8203bc30d00d6))) (q (q (w 0x25c0058077056a 0x1de15d804d00d6 0x274424e85bb1391 0xae600582b5163e) (w 0x1ac17c80770c5d 0x10ba026c00b009a 0x18143468067171a 0x125a035c00b05f2)) (q (w 0x2c03584e305f2 0x127427e852880d7 0x31f42b28ae1095a 0x1ac18981ab0926) (w 0x2bca035c00b009a 0x2ce441c407787d2 0x12dc25887810ae2 0xe7c3e141ab8472))))) (q (q (q (q (w 0x53c317800b00d6 0x1ac139800b0282 0x6dc4b58bde8577 0x1c2c2ed87170a26) (w 0xdf41b483290b86 0x25645418d050b5e 0x2a2c5ed814905b2 0x24c25681d3061e)) (q (w 0x18bc026869103ee 0x1ac0a7814104e6 0x53c5cd82bb0016 0x187c005806b0282) (w 0x5040a781f705ea 0x3352035c06b0016 0x1ac04b800b05f2 0x6c5fa89aa84e7))) (q (q (w 0x2c3a282728577 0x44c3fb427380d6 0x1340058317029e 0x24bc098804e85df) (w 0x31c24580a101fe 0x9ac5f584770cce 0xbac02682ef052e 0x44c49840c78016)) (q (w 0x2c02680c705e6 0x12140898116818f 0xc362f4874285df 0xbbc06387470226) (w 0x2622063c06b009a 0x120c48184ad136e 0x1d0c670852f0d8a 0x7dc3a385e905e6)))) (q (q (q (w 0xbac026816d00d6 0x30b44a442ef8016 0x120c23b8903136e 0xbac026852f0d8a) (w 0xc3e13982eb8016 0x7dc18784e30455 0x31e0058273018e 0x1272115cb0f03a5)) (q (w 0x3144483430f9286 0x151c035830f00b2 0xc3c2ee800a861f 0xd862ab849c861f) (w 0xfd600582f513b1 0xc3e17585e5061d 0x143451f807719dd 0x1340fb800b07ea))) (q (q (w 0x31c33e817b0612 0x1de18782eb00d6 0x1a5c46f82f31215 0xd840a481410ed2) (w 0x126433e800b00ee 0x1ac175830f10e6 0x2ef425480e480ef 0x5c4026807703a6)) (q (w 0x31c33e817b0612 0x1baa03bc2eb00d6 0x396113890700d6 0x1de175807700d6) (w 0x6e40d585b90b25 0x183432789790596 0x24bc46281310d66 0x2840e982390916))))))) (q (q (q (q (q (q (w 0xbe44ba81170952 0x5ec14386911262 0x164433382ef02e6 0x5c40a98077012e) (w 0x14040058251018e 0x86a03bc04d00d6 0x1aa417c8177029e 0x31e035800b00ee)) (q (w 0x2c51282f319c1 0x44a0bbc04d03ee 0x2c0638177043a 0x14b2063c077009a) (w 0x89c2af890707ae 0x25c34a821d0a66 0x1340058077018e 0xc343a3407780d6))) (q (q (w 0x53c2418028818f 0x240417c87228053 0x1dc13989f700d6 0x2c014800b009a) (w 0x1952014c27300ee 0x259a0bbc1bf0372 0x22c4030805b041a 0x21ac40f885902ee)) (q (w 0x239c31b829d0502 0x3b43078611009e 0x24c40bd88390262 0xbe408b80a105e6) (w 0x24ba027c6670016 0x1dc0ca804f0916 0xa4035828704e6 0x13e11181128053)))) (q (q (q (w 0x9cc0278029018d 0x134005806b00ee 0x2c51e84108053 0x13e01480970ce2) (w 0x2c014814d18cd 0x394027406b809e 0x641ca407780d6 0x1a5415580e301d2)) (q (w 0xbc200cc00b029a 0x10b400c816b0562 0x1d5c19483e90ab2 0x14c417988e50d06) (w 0x53403580770a66 0x13c026800b0052 0x2c014814d0572 0xa646b81d28033))) (q (q (w 0x1672026c6b71691 0x202a005c00b0032 0x6640888090d76 0x13e5c682290035) (w 0x1ae370822910d1 0x204403585b11005 0x1d5437088690ce2 0x1b9c2b540778016)) (q (w 0x2c022868904f2 0x6041148802812f 0x1c24373864f1256 0x19c440881d3008a) (w 0x2c3aa86e110d2 0x9b422d407780ee 0xe343f340c783e2 0x4bc4348b8d00ee))))) (q (q (q (q (w 0x3a610b801681cb 0x1f9a03bc0770fcd 0x3ec221411789f2 0x6ae351880a82ef) (w 0x227c11c81fd107d 0x24940e941f18016 0x69e25481a6842f 0x74a10dc40d03a5)) (q (w 0x15ec0e942238482 0x9062bc81d2844f 0x74a136c57d03a5 0x22f40e942738952) (w 0xaae2b284ae850f 0x1062127c565049d 0x16540e942b18aca 0xbae00585b68573))) (q (q (w 0x74a177c40503a5 0x102c0e942f18812 0xc3620981d28613 0x153a187c00b0aa5) (w 0x2c2eb43618016 0xfd60058550871b 0x1752202c00b0ba5 0x165c0e944098016)) (q (w 0x92e12581d28817 0x74a124c24903a5 0x1594256440d9346 0x104e4ed81d28823) (w 0x1b2220cc6f503a5 0x2c368442f8016 0x1216005869a8887 0x74a249caf503a5)))) (q (q (q (w 0x2bf40e94497952e 0x12a656f81d28933 0x112256c88f03a5 0x2c37840458016) (w 0x13e600585e2895f 0x1c22285c00b0de5 0x2c39d450d8016 0x14b600587588a53)) (q (w 0x1dba2a7c00b15f5 0x1eac0e945518016 0x155648981d28aa7 0x6022abc00b0c29) (w 0x159457041818016 0x15ae55b81d28ab3 0x2b6a2b6caf903a5 0x21d40e945798aca))) (q (q (w 0xa2614481d28af7 0x29ba2bec5651649 0x28e40e9457f8aca 0x15262a481d28b0b) (w 0x74a1abc00b06ad 0x2d0c0e945918dd2 0x16563e281d28b27 0x74a2cbc5650e15)) (q (w 0x2aec0e9459b96c6 0x16de54781d28b57 0x73a2dccb4503a5 0x2c0cb41cf8016) (w 0x173600587a0832f 0x74a2e9cbb503a5 0x123c0e945d59246 0x175e53b81d2891f)))))) (q (q (q (q (q (w 0x74a2eec5651401 0xa440e945e397a6 0x17962b28a788523 0x74a2d3c5650b4d) (w 0xfc0e945e796ba 0x17a60058688807f 0x74a302cbf903a5 0x275c0e9460f97ee)) (q (w 0x185600588648c23 0x74a30fc00b0f79 0x2bfc0e946218c42 0x18ce61a81d28c5f) (w 0x74a31ac6d503a5 0x6140e9464f8f8e 0x19560058882830b 0x2252333c00b0f75))) (q (q (w 0x27cc0e946758016 0x1a2655081d28cfb 0x1be2343c68703a5 0x2c3e5468b8016) (w 0x1a4600588ac8d1b 0x74a34ac565112d 0x15940f546298c52 0x106005804083d7)) (q (w 0x74a34bcd3103a5 0x6b40e9401b8036 0x9e60058278835b 0x16c60e9800b0b61) (w 0x22da2fec00b0bf9 0x340e9469b8016 0x1a8e47e81d2801b 0x74a354c86f03a5)))) (q (q (q (w 0x1e40e946b7928a 0x16a62b285a880f3 0x76235dc00b113d 0x2ef40e941d98016) (w 0x1a9e00586a68d7b 0x17022b9c57303a5 0x2c26845c18016 0x1906005864089a3)) (q (w 0x822362c5651061 0xe240e942098aca 0x119600584648713 0x74a364c00b1155) (w 0x256c0e946cf950a 0x1b5600589708da3 0x252a374c00b0f91 0x311c0e946eb8016))) (q (q (w 0x1bce2b287888de3 0x74a083c10703a5 0x15840e944cf899e 0x16f62de81d28ac3) (w 0x74a1d4c00b0751 0x1594141405380a6 0x116622c81d28507 0x74a1b2c00b06c9)) (q (w 0x2bc40e941df83be 0x1876005861c8deb 0x10da37cc00b0df9 0x2c0f144378016) (w 0x122624481d283c7 0x74a11ac23503a5 0x4ac0e941e183c2 0x137e26f81d28257))))) (q (q (q (q (w 0x74a1d2c5650749 0x13940e940938126 0x846005821089cb 0xfc21cbc00b072d) (w 0xaec0e9400b8016 0x13e02781d28577 0x74a063c0c703a5 0x69c0e943f1997a)) (q (w 0x1f9c5348808834f 0x27ba0e9c8030eee 0x201c40187ff0942 0x12602485288acb) (w 0x3dc16f86150591 0x14b42508c228593 0x15a62b484048c2b 0x1e0c3c2895317e1))) (q (q (w 0x28dc12f84648dfb 0x97e27c86010466 0x82237fc14d0099 0x1f42380c7d10472) (w 0x1c2640388091992 0x1a6a385c2390dd1 0xbdc4f1472381ee 0x1cb6338870c8e53)) (q (w 0x1c32016c02d062d 0x21c04c43178cde 0xd6c1b188e10892 0x2e424589030906) (w 0x1d440988ab8810f 0x1cb2224c7310916 0x11243e88b2d0266 0x112424587508893)))) (q (q (q (w 0x16ec16a86f68893 0x11243f2812f005a 0xbcc35c87ce805b 0xf7c01682b50fc6) (w 0x1f94097804f093a 0x1364025402d8892 0x1f6c4e3832f0fc6 0x14b434d87dd0cfa)) (q (w 0x1f7c3ec80ef0092 0x8a4212842b0faa 0xf941ef83d907d2 0xb438b84490786) (w 0x4c439881330e1a 0x1dcc3a8812f093a 0x38a016c7d105f2 0x50c016404b885a))) (q (q (w 0x9e0138a148893 0x11263e884490c59 0x2ae22ddc22d04d9 0x28541f2870d026a) (w 0x1cc4016812f093a 0x5245c5402d8892 0x1f5a316c7d10893 0xc5a337c09b1706)) (q (w 0x28541e887d5106e 0xc2a18bc13b093a 0xc5c3b988371716 0xc5c0a487d0862f) (w 0xf4623c801a862f 0x233a33ec1451715 0x4bc63346f7842a 0x5b417485e48e5b)))))))) (q (q (q (q (q (q (q (w 0x14f410e81b08e63 0x2f9410a8b2e8363 0x2bac56e421d82d2 0x1cee3b188068e73) (w 0x14b23a0cc1f100d 0xeb42f04743913a 0x1f9c17e801710e2 0x1cc43f345e18362)) (q (w 0x17860d885e10a7a 0x25f42ef85810e01 0x1aec33a81b705aa 0x14f413a880301ee) (w 0x178420884770362 0x3de0d8848b0eaa 0x17742c08ae30439 0x200a10ec53d0bbe))) (q (q (w 0xb544c185dd8eba 0x122c13a8239043a 0x1b3427c860101ee 0x1f9c0d884770a16) (w 0x14f407b80d50e62 0x19fc44c40d58362 0x27b207bc0d500f2 0x6fc023823700a2)) (q (w 0x46c16384670dee 0x201c388873b1162 0x1e6c40187550bba 0x18e430486011256) (w 0x1cb423b84f90a1a 0x5c10f820b0916 0x11e0d880f7042a 0x26dc02382211205)))) (q (q (q (w 0x2b0c17540478906 0x1604285888d00a3 0x11c3f382e90bbe 0x6c429e8483136e) (w 0x19c46098ca2808f 0x5c02380f7932a 0x26dc481898916ae 0x6c406a80790906)) (q (w 0x35403c880f0a7a 0x14440740478362 0x26dc2c0850b111a 0xb542f185df0856) (w 0x6c406a853d008e 0x26245ab801701ee 0x178c0d88903136e 0xb542ef842b01aa))) (q (q (w 0x32fa023c53d008e 0x14621680e31426 0x122c481812105d9 0x4dc218871081ab) (w 0x1b843aa87351206 0x1bca071c2f90916 0x35409780e3057e 0x1c8c46840d58916)) (q (w 0x1c5c2e587e70eaa 0x35417c8c13010e 0x3d2043c2ff025e 0x352043c087025e) (w 0x7c2043c0870ce2 0xa0206ac1250246 0x22c30840e382f2 0x1f4207ac59b0796))))) (q (q (q (q (w 0x127406f8bd90282 0x183c23b84190b8e 0x181420989e50652 0x3d41e5824b0436) (w 0x6b43ca86a50956 0x86c30889e50bae 0x37e07a83cb0496 0x3d408785d70b71)) (q (w 0x3dc2a980de81ef 0x3de044861081bf 0x26aa087c5810b75 0x11dc3f241418b2a) (w 0x147430689190d1a 0x1dcc3a885170d66 0x42c083803f0f9e 0x11b404487950d4a))) (q (q (w 0x184404d85d7005a 0x2464204403f8436 0x1f3c35982df0c1a 0x1f9403387b305fa) (w 0x160418b84770ea2 0x2d64060826d0ee6 0xfc206838b02c2 0x175c06f821b005a)) (q (w 0x5043ea86110136 0x41e19d89aa807f 0xfc2bd80df0956 0x1f5c1148a50807f) (w 0x142a06fc03f0242 0xac2d9410b8d9a 0x50621e85288057 0x203a0d8c3f708c9)))) (q (q (q (w 0x26b440840198032 0x1ab448c850c843b 0x8de28f86148443 0x24da125c3c3061d) (w 0x1c64387851901fe 0xda4007838705f6 0x32a15fc3ed00aa 0xf0417a82bf123a)) (q (w 0x2345f98d1f017e 0x2fe45f88c90136 0x2fc04684170199 0x15445f800e819b) (w 0x33405d8301002e 0x29ea007cbf3011a 0x3c45d808d017e 0xfb40a08716801f))) (q (q (w 0x3c222832b0136 0x34447f85ec801f 0x1f9a007c00f011a 0x23453d40bb843a) (w 0xae44e3400f801e 0x1c7c1cb8726817f 0x1c3c389871b0e0e 0x346222897a819b)) (q (w 0x125424e400f801e 0x304c067421d829a 0x3c06885ed011a 0x3e0078303092a) (w 0x502046c46b14f5 0x3c1c040cf8656 0xafe007844681a3 0x6ba158c2b10035)))))) (q (q (q (q (q (w 0xb5c16d41af8f82 0x3cc078861f0872 0x5cc0bc870b0472 0x5e6052874c81e7) (w 0x10740418a9b0801 0x18c19786a70282 0x1e0a16bc5570062 0xcac25e84d709a6)) (q (w 0x5e41d5868b02e2 0x13e4323872b053a 0x1df42c685290d02 0x2c445a42db8b5a) (w 0x7042e042ed902a 0x1fa418f831b002e 0xe0617982f7061f 0x1ff2200c2ff0ef1))) (q (q (w 0x260440a43818702 0x106617b87fc881b 0x107618e831f12fd 0x1072218c0671025) (w 0x2c40a0410b8216 0x10c4206831d0632 0x1004206c4190f72 0x6bc0b686488803)) (q (w 0xc1414883290a62 0x9cc20687790952 0x107620083811036 0x5b40d785530651) (w 0x100413987390c92 0x1de41c0881b060a 0xed429c4431881a 0x13b427b83490d7a)))) (q (q (q (w 0x253c3368b670c9e 0x14bc139848f0312 0xea0c4c5330a62 0x6240b589d90aa6) (w 0x9d418284310ad6 0x206c139840d0ef2 0x42c20e84010702 0x62417f87e88313)) (q (w 0x13120c4c40d0ef2 0x10643dc817b0e86 0x62440c831f0632 0xc7c18c863e8313) (w 0xc144c08818860b 0x24444d3881305da 0x1ee43bc850b00ce 0xeb400d42ed85fe))) (q (q (w 0x211c23b8820863f 0x9cc40c8305113a 0x1ee413a831f01ea 0xc3c40d8189103a) (w 0xbb43f4810b05da 0x1cdc1e18c128217 0x238c05287790766 0xc64296814100ce)) (q (w 0x20543dc831d0636 0x118c40b410b8216 0x206c294868f12b2 0xbb418e831b061e) (w 0x42e20c810b1026 0x42c3e982f50ff9 0x62617886ce8217 0x18bc4be8a8d18b9))))) (q (q (q (q (w 0xa52176c273144e 0x88e0b682230ba6 0x257408a840b04c9 0x85c1d18533071e) (w 0x99c168866d0a22 0x6a4120826f0bce 0x9cc0028003095a 0x154a120c0d9031e)) (q (w 0xd942af426784e6 0x16441d183dd0076 0x99c20a85bd0652 0x9cc25681710482) (w 0x63400b8003000a 0x102c329403b81b2 0xec2d584ef0ac2 0x63c25681a904e6))) (q (q (w 0x260400d403b81b2 0x63e18486ce831b 0xefc08a84fd04ca 0x9060d4815b071e) (w 0x242f382670829 0x81c32783a30482 0x2d9c25680d905fa 0x6360c6803b04e6)) (q (w 0x364139828f04dd 0x9cc1478554840f 0x1052132c18d01b2 0x3641038265007a) (w 0x16ba01ec009031a 0x13fc19182fb0482 0xec25681a904e6 0xf406c818d0316)))) (q (q (q (w 0xa3c371826e8317 0x6a413984ef0ac2 0xbb4111848e8353 0x62c27e8293051e) (w 0x12b406c82730352 0x56a0c5c03d031a 0xe3a0adc5550492 0x62c32783a31682)) (q (w 0xec0c6803d02b6 0x124a01dc27301b2 0xa1465a85c70a6e 0xca45858217030e) (w 0x124a01ec2730746 0xf42f385db06f6 0x16140048633082a 0xcdc1ae833b071e))) (q (q (w 0xe8c32782170652 0x9cc2a9803b04e6 0x176c00d8584807b 0xcdc481415b8aa6) (w 0x56e01d827302b6 0x61e11583370a55 0xec0ad84830ada 0x15b40c3803a82b7)) (q (w 0x299c0c3c2730aa6 0x240eb418b84ce 0x32d44ec863305f6 0x2f0c2c281a50402) (w 0x2c2c1ae833b0b6e 0x56c01d82730646 0xf40c381ef0a1e 0x170201dc18b04ce))))))) (q (q (q (q (q (q (w 0x2eaa01ec5011152 0x73c3aa415b8606 0xa441f0855e830f 0x6360cf88c08317) (w 0x190426483c319e1 0x1c5a0c5c18b1002 0x1534320819f8036 0x117c15e818b1016)) (q (w 0xeb44dc85010956 0x134428e850b134e 0x1f440bd86550416 0x70401e880702b6) (w 0xdbc0c3415b86de 0x30040188954830f 0x22bc32384a70502 0x4d43bb418b8216))) (q (q (w 0x1c5a0d2c7350e22 0x6a61958341090a 0xea0ebc273091d 0x8061a384510436) (w 0x2e0a103c6110075 0x202a10bc7170136 0x7544be422385ea 0x8b42c0822683ab)) (q (w 0x114c4f884628457 0x1a12120c3f708aa 0x27c422e846915ee 0x245409442658216) (w 0xbfc653426784fa 0xd1c06c427d802e 0x1a2a00fc201003e 0xe6c4f640d99486)))) (q (q (q (w 0x4cc33887208403 0xa163b2878719fa 0x20f2147c2f71015 0x21b414284a70896) (w 0x14a42f485ff05be 0x24404480eb0472 0x4343fa81090f0e 0x88c3ef81050eca)) (q (w 0x20f405885568113 0x4243c380eb01ee 0x22604482230fbe 0x33f409982290e41) (w 0x22407bc7650f0e 0x5a044c1050212 0x1e1c082c067051e 0x3de23c80f68213))) (q (q (w 0xca42c981091059 0x304045826d0856 0xc3404489e50c22 0x9b42c084088117) (w 0x132c306822d1232 0x42616f80b10d66 0x1e1c142c2f91015 0x11dc3b2886d0212)) (q (w 0x20f43fa830d08f2 0x3da045c7df0116 0x21b2045c08b050a 0x88c04540f78902) (w 0xbf44c6827c8117 0x426044830d0116 0xbf400b865719b1 0xe44136842b0956))))) (q (q (q (q (w 0xa1c186826f0212 0x22400280090116 0x212045c08b05fe 0x212084c9ab066e) (w 0x11ac4c840858656 0x2e8c10880f684fb 0x1fd442a87a90f0e 0x8e438582850216)) (q (w 0x22c00b82230fbe 0x22413e898d10c2 0xbf407bc28f0fea 0x180c04281968423) (w 0xbec430810910b6 0x2634108801701ee 0x216045808904fa 0x20b2044c4a110c1))) (q (q (w 0x2163c38085020a 0xbe4042408b8606 0x30410340859016 0x4160bd817881ef) (w 0x102c1ef811507d5 0x31ac24e89d1152a 0x112a108c14d056a 0x42c0dd4223816e)) (q (w 0x9f608586be8377 0x17ca000c10b0001 0x42c2fa42858216 0xa3e0858320850f) (w 0x10e2148c10b0cc1 0x42c2f742938216 0x5d60858174852b 0x3132168c10b16c9)))) (q (q (q (w 0x42c62042ed8216 0xc260858966860b 0x8fa187c10b1849 0x42c44d423f8216) (w 0xc6e08583968633 0x3ca0f1c10b03c5 0x42c16b40f38216 0x12bc087842e8217)) (q (w 0x8e17e8022821f 0x72a153c121054d 0xbd41e341cb8242 0xbf6090895685af) (w 0x1912158c2b114f5 0xf5c16c431d85ea 0xc7e090869085b3 0x2642190c2bd0bf9))) (q (q (w 0x218c4344337870e 0xd0607686668677 0xd1e3f386750fa1 0x33639080cd0e09) (w 0x23fc43487570e05 0x1c2c387435d88f2 0x5c02a89e30e3e 0xdbe11d828086cb)) (q (w 0x16d21bdcb051299 0x2eb44644381827a 0x7161b981c4870f 0xde1628037058d) (w 0x17c21b9c8851011 0x9cc2f342938526 0xe5e51285108723 0x5021cdc1e30c29)))))) (q (q (q (q (q (w 0x30448f43a388c2 0xece25d85708183 0x1f9a04ec09d0509 0xa021dac80301fe) (w 0x35e11c8b8101ae 0x35617a80d50059 0x986135826104d9 0xc2206ac0d50b39)) (q (w 0xb1c33381b9037e 0x1daa0dfc4f90c02 0x1c92135c727026e 0xe92136c769026e) (w 0x2762163c57d0aee 0x59400e43c784e6 0x5c5c68c7e87bb 0x4bc1ee813105ee))) (q (q (w 0x4c617c80cb106e 0x4c438184491735 0x4c617c82f7002e 0xf421f0c2950cc5) (w 0x1124200ca150afe 0x1d92204c479093a 0x1c3a172c76b05ca 0x1c9c335840d85e6)) (q (w 0xb9409987250e32 0x2cfc00e83eb0772 0x1024043849d13a2 0x106609782f5005a) (w 0x1c9439386b90819 0x1ae44d0440d8266 0xb94206878b0f1a 0x127420c835d058e)))) (q (q (q (w 0xb1e0978409010e 0x4bc16388db1a85 0x9340b58394858f 0x122417a82f311d2) (w 0x45405b80bd085a 0x2de24e84df0d2e 0xb1e0978131058e 0xa9c172c1f11955)) (q (w 0x26c17b82f3002e 0x12745c683dd12e6 0xb1c027c229009e 0xbd4016812f0262) (w 0x4c609882c70286 0xb1e04c84290895 0x9fa1aecb5b09e1 0xe560bd837b0136))) (q (q (w 0x23aa098c2f90261 0x3143da834b13aa 0x285419e844e8697 0x4dc3aa433d818a) (w 0x32c19e83dd8e22 0x4bc440834b0262 0x20dc0d240c5818a 0x2854434433d8dc2)) (q (w 0x30c41b180c50262 0x9441b86e08697 0x9606281310696 0x31606281310679) (w 0x11e450a82b10775 0x30c40028095022a 0x4bc06280bd01c2 0x31405e82c7004a))))) (q (q (q (q (w 0x960128005025e 0x1ae23c813100d5 0xe9413587ed04d9 0x16d447f81e107be) (w 0x32c097849d08e6 0x112c05c847908ee 0x4c423b84790176 0x940988962812b)) (q (w 0x4dc61f8710804b 0x4c43aa812d0196 0x100c0128479025e 0xef2012c06b012a) (w 0x8b430f406b87aa 0x2f609789d0812b 0x2b32062cb8b0801 0x32a05cc0b912d2))) (q (q (w 0x4c406280b907ba 0x4bc05e849d025e 0x1ae440840b9804a 0x1f9c3aa880f017b) (w 0xbbc01d8a1e8197 0x45c3f385dd068e 0xf7c1f283e9004a 0x4bc1818c2f0176)) (q (w 0xf6405c81190262 0x19d205cc0b91862 0x4c407240e19a0a 0x4bc61741158172) (w 0x4bc0624115822a 0x2e408a8869004a 0x3444cd40258262 0x960128c308173)))) (q (q (q (w 0xa42011c023002d 0x93c16940d18bee 0x12e02583de822b 0x30c41ec85670ffd) (w 0x45e0988777004a 0x21a45c581310db6 0x45e098812f022e 0x45a062c0c50939)) (q (w 0x142a012c02505fe 0xf3a08bc4370bf6 0xe001895d068a 0x4662ab8b1704f1) (w 0x6b2096c0b10081 0x155a029c053064a 0x540cb40fb81f6 0x67427d41318026))) (q (q (w 0x6765cc8016826f 0x321c140822d0671 0xa1431241ad82f6 0xfdc3f741838306) (w 0x2c412141e18472 0x22e04586928487 0x1d42127c28f04b9 0x9ae18b87d91926)) (q (w 0x157a136c3170ea1 0xc8c1a44215842a 0x2c406f87d4851f 0x1294143869e81bf) (w 0xac62798a148523 0x132163c1b70ccd 0xc043e886db0ce2 0x4840208067002e))))))))) (q (q (q (q (q (q (q (q (w 0x1272177c7e7075a 0x1341f480bb028a 0xc043e886db068e 0xbbc0208067002e) (w 0xeb409087e701fe 0x4bc628833a85df 0xbbe09082ef0647 0x3fc192cbe91011)) (q (w 0xec171892b0fce 0x1c5a177c80305de 0xce604d80b1040e 0x1c5a1a2c2ef0ffd) (w 0xbb431d43499302 0x95403e823d847a 0xe964c083448697 0x10432680a30e69))) (q (q (w 0xc0400b80550e22 0xd143f383a50e2e 0x1f9c09687d0868b 0x200c1a283a50e2e) (w 0x1ffc1ed849c825b 0x4b4097833b068b 0x5a096c12105de 0xc142f842ef9952)) (q (w 0xeee41b8b9a874b 0x26041de81d10e2d 0x74607f85290d1e 0x2ea1e7c67d0349) (w 0x1c5c3388579142a 0xd1c27a80b10e6a 0x21e436d88af0fa2 0x4843ff84f90082)))) (q (q (q (w 0xf563f383b51006 0x23240e88055105d 0x2c41a441d18fce 0xf7e3e8804107bb) (w 0x1f9c40183d503a2 0x1c5c1da869a87ab 0xf5640183d5004a 0xf9625984b507e9)) (q (w 0xc92200c3d50075 0x14a4020868f0672 0xf543ff88790fa2 0xc963f383b51006) (w 0x19c44048c0d1021 0xbb434e816f0076 0x28c05487110e6a 0xb8c02086b500aa))) (q (q (w 0x12e446489810e2e 0x1f9c401879b07aa 0xf7c192812d1016 0xc9640187e7064a) (w 0x1a7c408816f0205 0x18c02e82870916 0x1ad40bb803b1012 0x14a417186810d1e)) (q (w 0x48407284b90ffe 0x202c401879b07aa 0xc940128717025a 0x10fc1fc823c80bb) (w 0x1ba41d4812504aa 0x9438b82751192 0x1cd2031c5290d02 0x15422b87110c9a))))) (q (q (q (q (w 0x1c5c3cd88c900c6 0x1b5c4084063804a 0x1c4447d806f00da 0xeac39a406d825e) (w 0x1b445f864d0656 0x14a43408063005a 0x202c02e84011012 0x200c1da87e7101e)) (q (w 0xf5419280250e2e 0xa14315405d825a 0x1b6090838680c7 0x11cc34c808d0925) (w 0x8145e1406f84e6 0x26ac23984eb1616 0x40e1398412811b 0x236139808d060d))) (q (q (w 0xe144d588ff0f1d 0x234405d867a825b 0x5be22f847908ee 0x1cd4102c6710e21) (w 0x114373816e847b 0x23d212ac80f00ba 0x1edc2678d0d109a 0x124c1f6830d0282)) (q (w 0x23419c871708ee 0x1b43e880f50206 0x48402e825504e6 0x1c5a036c05d025a) (w 0x127c113408d8c22 0x1b2429285810a0e 0xeec18f4255837a 0x11e418f43258242)))) (q (q (q (w 0xe161148b9a863f 0x2321c3cb151355 0x1c421d5c09b0162 0x20e402b87350296) (w 0xf540a2875487ab 0x26c225871687ab 0xfe62788a4b07bf 0x147c3f3868d0ea9)) (q (w 0x1b9c23c84019022 0x11dc1c3880b008a 0x176036805d1012 0x5a201c47901c9) (w 0xc3c2f8440d9886 0x6f42928506861f 0x104e02684f0837b 0x44a1bfc37f133d))) (q (q (w 0x10440f5897d0406 0xe9414f41eb80ba 0xe416081dd0aae 0x269c1ce85050c2a) (w 0x272101c25b0a16 0x7742ab8163013e 0x185410180390582 0x142c4d3839d0a0a)) (q (w 0x11dc1da403984b6 0x11dc29f87fe813b 0x1ad42828369147e 0x27e40488a905c6) (w 0xda42818a3f0ac9 0x27c468845f0c62 0x1ad4294868f0fce 0x7ac404805d05c6)))))) (q (q (q (q (q (w 0x25641da409f9022 0xcac1df83ae83d7 0x1343e842038786 0x1c44338825b8602) (w 0x155c0fd8071002e 0xb0623c8754853f 0x80c4a6809d053d 0x202c26c8be106c2)) (q (w 0x1143608807101e 0x17404f850b134e 0x1ec1bc42039022 0xd3c1f980350732) (w 0x234448182790c62 0x1a3c40888050f36 0x2742ab80110a52 0x20443f385010406))) (q (q (w 0x80e311803c80f7 0x2fc430a820b0819 0x2fa43ff429f97c2 0x274294868f069f) (w 0x1c5a1bcc8031012 0x44422083a5933e 0x200c1bc82030a06 0x155c04d832b0d1e)) (q (w 0x5c4294809d053e 0x142c4d384d90982 0x1b0417186b51152 0x20243f38807008a) (w 0x1ec45481ab08ee 0x27c405850b134e 0x1ee02e880f1022 0x203c04fc16f0769)))) (q (q (q (w 0x2852088c0450dce 0x1c5c41b86db1336 0x1d54341873513ce 0x1f9c09088030302) (w 0x180434780450dce 0x17fc2ab809b09f2 0x4440b782038a52 0x114373880f00f6)) (q (w 0x114373809e8223 0x9c5c586da813f 0x6043aa814501ce 0x1b9c3f381211006) (w 0x13e4300868f008a 0x9e2ab809b0a52 0x39e02b82290e21 0x1cd401386e50ffe))) (q (q (w 0xa5c04f855701b6 0x44440587a31896 0x160c2e588070822 0x11436c880f00f6) (w 0x147c01c402780ba 0x44440580191896 0x1ad401388a91012 0x1e6c02282e30db2)) (q (w 0x17440387e7100a 0x203c03d85830b96 0x9e0a38c3e8033 0x344a01cc28d1049) (w 0x12641e68d15066a 0x19c438e407b8956 0x1bd4194409f8e7e 0x5f422740db866a))))) (q (q (q (q (w 0x3240af83ca8223 0x32631483370436 0x5f634b837f0779 0xf5c37d428d8136) (w 0x36e06d844e853f 0x1321bcc99b0651 0xc043e8849d07aa 0x14a41f480170bfe)) (q (w 0x1ffc36d80670082 0xdfe40187e70242 0x2eb4338825b002d 0x200c02081210db6) (w 0x279c1d2425b8fce 0x1c44338888b0e6a 0xe96180801700aa 0x1f4405881110e2d))) (q (q (w 0x26c1da825b074a 0x17fc3f388030082 0x2c40cf425b8a52 0x5c18087d1074b) (w 0x200c0208121175a 0x1cd21d7c0190fce 0x5f438b80a30cfa 0x200c3f385b10eaa)) (q (w 0x96c40883af0136 0x200c3f380190082 0x20241da834e84b7 0xd3e294868f1006) (w 0x28fc1d7c36908cd 0x44604d81108797 0xc043388ca1002d 0x2c405187d10e6a)))) (q (q (q (w 0x1c42088c1110e2e 0x1d545f08071106e 0x2044164851f0f22 0xf2c40584d90222) (w 0x1b9c3478601069e 0x11429484f90d82 0xed412d88090082 0x201c40787e71006)) (q (w 0x3b4160407180ba 0x13212dc7e70223 0xc0438887d10452 0x155c033801700ae) (w 0x37a180c7ff04b6 0x184438b80671192 0x1ffc12d85570136 0x1c44ac80710032))) (q (q (w 0x32606480f48797 0x863e886290041 0xf563ff887901e9 0x42c05180e70e69) (w 0x1e6c3ff83d50e2e 0x82051c45f100e 0x32438b8111094e 0x14a42ff80a3066e)) (q (w 0x1f9c03883cb0956 0x90200cc05d0032 0xd5c0bb8219015e 0x86294868f0d02) (w 0x1c6090864d0675 0x28e2338b7b0719 0xfbc1b5827d0a9d 0x11436c827908ce))))))) (q (q (q (q (q (q (w 0x1b4c34e85290d1e 0x2be01287170cb2 0x10cc32d80131299 0x49435340c988aa) (w 0xc8a073c0250e2e 0x2bc25241258242 0x2be294868f17d2 0xf141b880c901cd)) (q (w 0x11436080250e2e 0x142c4d384d910f6 0x14a4347846704f2 0x202c0d584d9015e) (w 0x842858125134e 0x1e6c38b8803076a 0x1ffc403880f100a 0x17400c80251776))) (q (q (w 0x48400c807708f2 0x4841e780768043 0xef2057c0190042 0x8405783d9075e) (w 0x200c1da85290d1e 0x48400c807708f2 0x8615480c68033 0x25f467081e90225)) (q (w 0x1e9c42487ae815f 0x240a063c15502b2 0x109424640c98af2 0x1bfc22589d1018a) (w 0x52406240e78136 0x17fc092c0e706ce 0x1672064c0c90a52 0x1c5c0588177914e)))) (q (q (q (w 0x14a42ff80c90357 0x7a627187e48193 0x1f3c3a8898f0616 0x1b9c06487e3062e) (w 0x90600d82f5008a 0x2c429485ff02ed 0x1f520bbc2410e2e 0xbd40bb82419076)) (q (w 0x26c083844e82ef 0x6640a98182820f 0x41c192859c8307 0x26aa0ccc177020f) (w 0x9f6185816582ca 0x66438b80b1063d 0x22940bb82f7002e 0x5de17a82f7002e))) (q (q (w 0x666185818103d1 0x13e4373868f0c02 0x1d443ec80450a52 0xbd43e782f5062e) (w 0x24c09240c98192 0x5dc29485ff0356 0x32617a82410192 0x14e10d847500a5)) (q (w 0x1672083c1070191 0x1c5c0588125863e 0x32413e80c9020e 0x20ec3f540c985ea) (w 0x3e40c18280820f 0x3220bbc23909e2 0x1124153418387ba 0x7a619588be8357))))) (q (q (q (q (w 0x32410dc1ab0aad 0x260406441838306 0x262c0a681b28553 0x11dc06641b382ca) (w 0x6a41df88bf07ae 0x48402a89590366 0x60c15481b38192 0xd9a18fc2f7002e)) (q (w 0x29244d543238892 0xc7c0c189590556 0x1a3c13541838192 0xc7e17a87170a52) (w 0xc7c192c14d1315 0x3244c081210cde 0x9b218fc18305ea 0x17fc3e7831f0d66))) (q (q (w 0x60e17a81830a52 0x1d443f282c90fb9 0x1f643168a3d0076 0x1b9c3478601064a) (w 0x324022852909f2 0x1f5c17a87cf0306 0x26c5c1812105ea 0x3b4136431f8192)) (q (w 0xdae3e7826d8aae 0xdaa1b8c0410fb1 0x84218fc2f5063e 0xc7a108c2b51966) (w 0xaa417b80170366 0x6a40b880d88367 0x1cf422b8179053a 0x155c47382a70cfa)))) (q (q (q (w 0x324020884f0a16 0xc7c38b80b10366 0x964009823e81b3 0x91422186eb02f2) (w 0xc40e5867d0e66 0x1fbc285855711ce 0x1c5c05880d90ff2 0x6cc18f81830192)) (q (w 0x2f1206cc0c91302 0x70424885c1050e 0x23520b8c50d0d6a 0x3e407681710892) (w 0x1b3a0b8c369075a 0x195c2e082f1093e 0x62c38787f303fa 0x26444ac836902e2))) (q (q (w 0x13e4018806100aa 0x32425c80b10aae 0xbdc00b845f063e 0x3241a4818301b2) (w 0x1c5c058821a81b3 0x260406c831f0192 0x5342da40c98192 0x3c5ac826e81b3)) (q (w 0xaac17b847082e3 0x3504064417985ea 0x7c40f287ee8307 0xa9c05885290d1e) (w 0x1c5c00b81830892 0xbd4064802d004a 0x1ccc33e87528307 0x4ce38781350266)))))) (q (q (q (q (q (w 0xb9209ac2f70305 0xb405881210246 0x324012871705ea 0x236a09ac59d026a) (w 0xc6c4194183825e 0x329c03380c7104e 0x2c0c194418b8242 0x3320d4c2730206)) (q (w 0x4bc0908055171a 0x208a066c017005a 0x32406681b391f2 0x19c2c740cd85ea) (w 0x62e0c58c848397 0x79609086711751 0x62c0f2848b0395 0x3240168017019a))) (q (q (w 0x1ba066c2f705ea 0x844037c493061a 0x79601d810308ee 0x1c0a0f8c4790075) (w 0xec0f281f102ca 0x3240128121019a 0x48466a40cd826a 0x3340648017025e)) (q (w 0x2e3409940cd85ee 0x3240668135825e 0x33409080171956 0x5ec12140c985ee) (w 0x7964b28c54819b 0x7c6429831b10bd 0x846107820d0611 0x9fa0f8c1f110b5)))) (q (q (q (w 0x1d8c0bd820b1806 0xea40ab82d503e2 0x142c47381230dd2 0xb409784f90c72) (w 0x107c1ff412385ea 0x25320f8c5750ae2 0x142c4d3817f002a 0x19c4e782808437)) (q (w 0xbd407f81e4848b 0x32428588e7002e 0x84445841e58472 0x209c41682598586) (w 0x1844ac82451052 0x239c07e83ab00ce 0x91627c86390a16 0x49c140806104b1))) (q (q (w 0x224c3df8965108a 0x239c17a80ff01fa 0x32427c86390a16 0x5660ac829084b3) (w 0x962137c17b16d9 0x91606482f5048a 0x13041ce84d90541 0x8bc17681590c96)) (q (w 0x273c140827f0b3e 0xbd465388290f3e 0x142c4d388e70242 0x2c402d806100ce) (w 0xea41a58556845f 0xf8419942598dd2 0xa4605880ad014e 0xa8611d82310375))))) (q (q (q (q (w 0x142c473828100c2 0x9fc129823e8553 0xc40bd80610502 0xcd415f83788063) (w 0xc4094423f8652 0x142018c8af0c8e 0x8742268b3f0686 0x19f4027898b17a2)) (q (w 0x13437f8717147a 0x146090809b0162 0xc8a094c2f50f9e 0x14a42ff812912b2) (w 0x1b0c38e4107820e 0xf0c1dc87210e4a 0x12745c6805503f2 0x1bfc0f285510e2e))) (q (q (w 0x5c08382390162 0x4a606482f712b2 0x87617a8c5913c5 0x8740f281290aad) (w 0x4a608382f712b2 0x1f5a0f2c3250099 0xbd40f2803f064a 0x9142ab403f8242)) (q (w 0xbdc00b8129020e 0xbd401f826d043b 0x2da01fc129020e 0x13437f8717171a) (w 0x16c10040b78162 0x181c03e811b0022 0x23dc21382df039e 0x1e4c1d6814d1236)))) (q (q (q (w 0xbd418b87510fbe 0x46c0be87d68237 0x26c05b87d9076e 0x41c280812105ea) (w 0xfc17b80170252 0x2dc10e8370816f 0xfe08382f5007e 0xd8c1ad89b30131)) (q (w 0x12744e8827107d6 0x1bfc38b82290812 0x9f404d80b1009a 0x50c027409985ea) (w 0xbdc00b80670e2a 0x2c402686ff0e2e 0x1d4205bc03f0242 0x2dc18b87d90332))) (q (q (w 0x1b9c34786010132 0xbd4022852909f2 0x23204cc03f020e 0x902046c09b01be) (w 0xbd404c808d074a 0x42c38b4099807e 0xc8441b82a6816f 0x26409280df8aae)) (q (w 0x1f5201fc107007e 0xbd402685b5063a 0xfc613812501b2 0x156c0d581188133) (w 0xbd404c81210fae 0x155c01f83d70eae 0xd7a085c0990356 0x36c3eb411987ae)))))))) (q (q (q (q (q (q (q (w 0x39c06f40db8136 0x264064841111da 0x37e083803f0216 0x2c417b80390aad) (w 0x26409080df0e2e 0xb7c04b40398216 0x1f641db87510fca 0xbd40838039062e)) (q (w 0x264064841111da 0xd9a01cc03f0216 0x14a41d285ff0e5e 0xe40858099007e) (w 0xe408582408073 0x2ab4343403985ea 0x11dc31383d10576 0x35401c403f8d12))) (q (q (w 0x1c3a04bc039026a 0x3543f5805702ca 0x1faa04cc039012e 0x37e3f887ef0432) (w 0x14a4340809901aa 0x1c5c05880c9012e 0xbd401c802d004a 0x26609a8038812f)) (q (w 0x33ec38c867d1241 0xb440df40d58242 0x5641298211073a 0x23c2cf827f0502) (w 0x336438e871b0e0e 0x3fc02d806100aa 0xbdc00b896101aa 0x142c31c8647134e)))) (q (q (q (w 0x2c4280812109f2 0x262c17a802d0e2e 0x25c04c812f004a 0x4bc46d80c90072) (w 0x5945cd408f8072 0x31445cd40998242 0x32aa06ac2f7002e 0x4840e580d3045e)) (q (w 0x25c01687170a02 0xbd401c8025011e 0x30bc5cd40978192 0x23c0978121012e) (w 0x23c06a859d0072 0xe601c812f0242 0x2782047c0f5016d 0x262c0a7800b03ca))) (q (q (w 0xbdc00b82f50892 0xbdc00b80991a82 0x2e8402b8cd68017 0x155a02bc1210aae) (w 0xa9c17a872900a2 0x11240058b8d00a3 0x25c0a78050812f 0x1672028c00b0892)) (q (w 0xb840998a3d0246 0xb405889610e06 0x112402880250e2e 0xe406482f50242) (w 0x1bb417b82ee80a3 0x13c38b409780a2 0x4842ab804d0162 0x1360058097054e))))) (q (q (q (q (w 0x1f743ec80490fa9 0x14401c82f5009a 0x1360058097054e 0x155c1d282f706c9) (w 0xa9c028803905ea 0xc2c026800b012e 0x13602882f5009a 0xc2c027c6ff0aad)) (q (w 0x14417a804d029e 0x1360058097054e 0xbdc00b818b1955 0xe417a802d0242) (w 0x19c40e5859c8073 0x13404b80510072 0xe609080511a86 0x350a026c14918a1))) (q (q (w 0xe4090804d0232 0x48446d80d4809b 0x13c4f040398072 0xa9c17a82f7002e) (w 0x53c097800b009a 0x12843ad400b8072 0x18fa01cc7830dfa 0x12840bd804d83c6)) (q (w 0x142c4d387830dfa 0x1db43c0850d0d6a 0xc64580404f8382 0x79a028c69b198a) (w 0x1a646182dd00d2 0x8cc12f84610595 0xd7204bc4f90c02 0x1c5c251869f183a)))) (q (q (q (w 0x6c42b882dd07da 0x12e42c187ed0bf2 0x1b3427c86470472 0x103c11140998a16) (w 0x1360268bf0816f 0x8e430f8039009d 0x143435a850b0d9a 0x2cc0d681408073)) (q (w 0x321c02f859f02b2 0x191c280817b065e 0x32628589a709f2 0x147448b860f1311) (w 0x3d424f84ab17e2 0x672069c50d0d6a 0x316c35440e785ee 0x16446e40ff8baa))) (q (q (w 0x42e1888112820f 0x172c3ba804f11b9 0xe446e404f8016 0x2e041d982ea8073) (w 0x1c1208dc2390b06 0x2c3388107820e 0x269c1ca88dc8247 0x13e428586d50c8e)) (q (w 0x1dec091872b053a 0x1e1c3c182f511f6 0x1dfa091c00b0f16 0xe52092c74b0a76) (w 0x13e42858647134e 0x1a2a094c00b11ba 0x1364094871708ae 0x1cac14e800b0f06)))))) (q (q (q (q (q (w 0x1e2c3c38123029a 0x2372091c2f90016 0x138c47d81299736 0x2e605c801c8267) (w 0x24e38b869b0125 0x341404980b91a85 0x11dc3bf81330292 0xbe4005877509c6)) (q (w 0x16c43a540938246 0x2e63bf878d0892 0x16c400b83bb0e95 0x10d45a9412385ee) (w 0x4ce3ba878312a6 0x1d2a09ac68d0e95 0x16720a1c2c90892 0x3842d841598202))) (q (q (w 0xb7c4c5817d8efe 0x4a20c5c4490e96 0x30bc094419982ca 0x1dfc3c681810e96) (w 0x6643bf81230332 0x23dc34787750316 0x1b9c27c86010f1a 0x48e0058787008a)) (q (w 0x62e005887d0039 0x5f63a582df02f9 0x53c0be818b0251 0x48e3c681230292) (w 0x62e17c800b0eea 0x1d2c164898b0efd 0x594156419d8892 0x1e140ce8129185e)))) (q (q (q (w 0x52409a419d8f1a 0x1dd43c68193033a 0x1804294868f0016 0x62c02286e709f2) (w 0x24e04982f9026b 0x9fa085c10b18cd 0x1bbc06d829d169e 0x28f41eb804f0e56)) (q (w 0x191c3c2878b0f06 0xbd4085800b09f2 0x2c027878481b7 0x13c07a801a809f) (w 0x1dec633814d0daa 0x2c3c1878b01b6 0x24c08584ab05ea 0x19ac05c404f85f2))) (q (q (w 0x1dfc46d81490e96 0x1e343ba8093184e 0x2e6005804f0f16 0x46c01f85b10efd) (w 0x1cac36a874b053a 0x1b3406a814d0292 0x11428586470db2 0x1e2c05c877b09f2)) (q (w 0xbd43ba87830f1a 0xbe402780930016 0x163426b868a8173 0x3d418a871714c6) (w 0x1d2c14e82c90efe 0x236c0a681490e56 0x1e2c3ba84ab07ae 0x1e143c685290d1e))))) (q (q (q (q (w 0x11437384f90c02 0xbd428586cd0266 0x3d436a40d58016 0x36600582f501b2) (w 0x1d2c341801b0da9 0x1dec06c877f0592 0x1b9c366813301aa 0x114285868f0c02)) (q (w 0x1e2c3c2852909f2 0x2c3ba87830f1a 0x2e417c84ab05ea 0x72027c04f0126) (w 0x2e663e85b5167e 0x1e343ba8c2702f9 0x2c18980b90292 0x3662cc88ea81ab))) (q (q (w 0x237201fc313007e 0x1f5c5608141035a 0x269c01f80db8e2e 0x13e4285817d0c8e) (w 0x5340a480d50ef6 0x1dd43c1878d0172 0xbe4189800b05ea 0x1dd401c8784807f)) (q (w 0x3d406d40398016 0x1dfc31e877b0072 0x1b9c4d3874b0592 0x52434786470c02) (w 0x13e4022850b029a 0x1e343c280b90a52 0x2c17a87750f06 0xbe401f84ab0626)))) (q (q (q (w 0xfe049804f0073 0x135424e857f1205 0x1a6c2458d04809f 0x11dc3bf804f0e2e) (w 0x13e00584d50eea 0x135423c86b90e95 0x1dfa049c00b0eea 0x13c3c680930132)) (q (w 0x1e2c3ba876d0f02 0x13e00584d50a02 0x135423b86b90f19 0x13c0a4874b0eea) (w 0x1c5a049c00b0f16 0x1cac14e877508de 0x4a206ac00b0f16 0x1dfc68280d51302))) (q (q (w 0x5340a4814f0126 0x1dd401f84d5009e 0x1b7c087404f8016 0x2c4c581988127) (w 0x23ec0a1878c81ab 0x36c24582ac81b7 0x11437380d50efe 0x14a434784f90c02)) (q (w 0x42e00587750f0a 0x1dec08581590f19 0x1dd406a877f01b6 0x14a434787850f0e) (w 0x11437384f90c02 0x356005850d0d6a 0x350c3c5898105b5 0x13c06a814d029e))))))) (q (q (q (w 0xc1a06ac00b007e 0x145400b40db83ee 0x43e0fb82888217 0x16ba094c1f713b1) (w 0x7dc5b3413383ee 0x53e0fb8b728287 0x19220acc1f7165d 0x61400b418b83ee)) (q (w 0x2be0fb80ae830b 0x5a0cccbc1002d 0x7dc24d40438086 0x6ae0fb8458833b) (w 0x5a0d6c1f706f9 0x85400b41bf94fe 0x72e0fb83c6802f 0x2b520e7c0250e2d))) (q (w 0x25412a41e389de 0x796461809585ba 0x4cc0a1828f071d 0x7de084803e83cf) (w 0x14a4347848b0249 0x24b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1787947744971800582),(1,8634116677870652891271),(3,98967590600871),(5,12953534495),(6,8043744285425212391538),(7,14161666199),(11,1085497266528428078),(12,136352328269855),(13,119861197521010),(14,13423067166),(15,1058472920454586482),(16,1121528813870252146),(17,132505043869742),(18,1761313),(19,14228365457),(20,1139547609016713330),(21,626472924403049035413115551896),(22,12214255649),(23,128103306305670),(24,8782565639842110285384908540207126),(27,1414163272303001611),(28,9187564042674343723063),(29,129208120197234),(30,8486367028263948730410),(31,126456790728759),(32,409860003831472150),(33,1058470171138678830),(34,413),(35,139104395567159),(36,58829979639834),(37,7711567773113227853969),(38,270913261951396899402534614981561110813514900795867170),(39,9150643512587725291575),(40,61479127544630898358499888816437084166),(41,1121523315506864242),(43,62266542601589531305304086),(46,1117019714067316767),(49,1346594981489491974),(52,1432403508107329909734410540976131387450571635674786411257593751420945),(53,116562125734033),(54,9150643533478849101855),(55,5111781310923926682495376070180978),(56,8892262994214253764639),(57,9298240006262598221958),(59,864793393640996897),(60,139104932995186),(61,626472622171603138406864511090),(66,131956093378672),(67,139098690838561),(68,8855491060922825105507),(69,8855423544313554976880),(70,8080601745871230722071),(71,2520282325695625739916150847687563340757065750),(73,846787561083497463969036558358),(74,940943842255763620476385353773),(75,284758551158957378383563317290),(76,38383993979106152324436523007267495970),(78,1139516271323504667),(79,1139537156407230480),(81,940939010611021069652672872474),(87,9335137998015013797935),(90,132504574214174),(91,120410952900755),(92,1135039607987224606),(93,1135012671697158205),(94,9298023770806240632861),(95,9335174029561080381554),(96,120410952949907),(97,118211795673235),(98,119861197144221),(99,138554169499683),(100,581866276650408881920485548079),(101,9298276011422801690739),(102,767557584774670815817263079455),(103,109407246106646),(104,247613398103517349159771635746),(105,344405803063988875593930018472252611715119),(106,9150666030585862144055),(107,93695994037013331371630617),(108,76171514199764313826771059),(109,864793395251626031),(110,911196411547415071453705011247),(111,6937153602761000625204830342168598),(112,65892287042749350055206967),(113,11437229051170372370439),(114,105563720744993),(115,106113476460623),(116,1121528812326428718),(121,2332742053813671624023010051375133),(122,8338914727845095194738),(123,8671010164365583343730),(125,409845160357314579),(127,76473745587089785239273586),(128,896306371543924372040243961903),(129,1058472920723660914),(130,93696215596118192817561625),(131,869281599165423646),(132,15503941839),(133,8670987641972487200814),(135,9187537022178640674863),(136,986393875470082075),(137,139104396075184),(138,465521978768795551508016021619),(139,164715609238867092016240209018022726516770),(140,132505044263069),(141,62481221061005004897964556338986418231),(142,864791194214522903),(143,968390482010407057),(145,5111761502370591112694970873995294),(146,9335034372882721890334),(148,8560329705972183662639),(149,139104932913266),(150,129208120205519),(152,63229100089351),(153,8670987639222432776239),(154,9298239983175538556983),(155,1360118426701742121),(160,47834259308566),(161,8523413684433464639535),(167,69823804979453883109654575),(172,75264524642109965081051183),(173,69520318659500675223216175),(174,94018043199622),(175,98416089710726),(176,124804368777350),(177,14905419600110310195234),(178,14698422417),(179,950359037580492934),(183,14020511889903252873331),(184,8338860649461973041266),(186,255045873156951779398740230154),(187,421969244703354975981790823339307602886662),(188,76171514199766513923661939),(190,65892287042754847546204190),(192,940939013525403965817992208413),(193,16174932001),(194,9187537021624724111406),(195,7084252344676317257787),(196,1121520566727778418),(197,8707921672960638025775),(198,259997331082647404038888439814),(199,1121520566324584562),(200,864759305894289491),(201,8855491084563197567006),(203,517972787932479526),(204,1139539913509019694),(206,8523413693780991590447),(207,119860592787542),(209,9335174026812032729202),(210,864778000075456545),(211,1121525515335147634),(212,8892389116448727433330),(213,38386042735230309766233806054984925231),(214,71032730763038616022237231),(215,1085496717980836020),(216,522480784801194034),(217,16980435151),(218,1080969473349263407),(221,264949393471234821048244518918),(222,13356005718149585920045),(223,1040455772629164078),(226,13355924648407215857675),(227,129207314809039),(228,10994736881380184383498),(229,71032952232041246001872943),(231,704545),(232,571990867145398238511377375263),(233,777497074875311477974374957103),(234,9335137998015013806219),(235,76171477279255116050219122),(236,3357573164031870754841),(237,9298240006267967193133),(239,1121514519010951282),(240,65893319875754501448589363),(241,9335174025712856826040),(242,4237642543515028428393852329292736487647207458),(243,319903810948424822068940415737287215726639),(244,13892722759),(245,8670902065331953721371),(246,9298140900131283918875),(248,916177787546131378791088799762),(251,986402130801147959),(257,4888600514372483091281941404835866),(258,139101107068944),(259,1058472920454709362),(260,8634112159971267207218),(265,954878032853196831),(267,127007485247511),(269,544997684231462919),(272,68727060914236),(275,134155586650226),(276,14698094737),(277,124252666609715),(282,1139543212379791474),(283,4612203994514123972650),(286,139101106012176),(287,118211728761036),(289,93695994163116321102151711),(291,65893541430376105239044155),(292,100617327632498),(293,1657439569421631536),(294,837769598330101906),(295,289708195437664667596891717671),(299,11585118260681968443421),(300,2312459631818345799072432349503514),(301,986393883992907803),(302,1819518574713471015),(304,115461137539186),(306,31606311088120755985713068891482926538666960633862),(307,16926990841650492131721238),(308,1116998272919207993),(309,104580126996799920915529759),(311,13208765029733311635503),(312,1080981022584717456),(313,129208120270962),(316,6107578394),(321,1666451723256750181),(322,1823976541990764550),(323,1841990940500246534),(325,139104932528309),(326,1058464123824521239),(328,193140409412957761349448032266),(329,247603725516224686323537100806),(330,1769933346462318598),(333,2454416691398852932159992309563398),(335,9298276038364058403023),(336,2332742053813524032056022133964806),(337,225331384312115152915699851293),(338,1531950),(339,981886983817388059),(340,19109822904840388723010964683852341270),(341,15705333875),(344,136905372803229),(345,136904701386921),(347,9187577553474702426318),(348,139104933027954),(352,14698414108),(355,94012271190042),(356,940939013525403961419945697309),(363,1139547611097129038),(364,1139547610359144655),(365,7895918115859816964126),(369,3408064),(374,1823983689890258962),(382,932345738648887327),(384,8080601751373620707359),(386,14351814606019314769930),(390,120410684416114),(391,2028387053007461865898507810070534),(393,139104932995265),(397,2535581007247792588184223685558303),(409,12027664488512367419398),(411,14698537099),(412,8671010108833265868823),(413,8892195421527541555231),(414,105563720712225),(415,1049465171444646094),(416,270248416054075421),(418,1085473074051162190),(419,7084387493898434871322),(423,8634058124477421010975),(426,9298240006267967348906),(427,4243215057748501389391),(432,1657386792527921232),(435,86446239720617418101612566),(438,139104932995279),(439,11437499269896189689875),(441,1053947878403596331),(443,12175256455500821782538),(445,108206793631067478386597926),(447,72845824340044633977651231),(448,132505849290905),(450,986401578696253487),(451,1135039612953878747),(452,1121528813869965426),(454,208915598770236),(456,71032915243979706371031154),(459,1058456975187476648),(461,20605366676720917908702815054700265506),(462,1612345298024603689),(463,139104932929767),(465,3357699275819103510550),(467,132505178193967),(468,481918149437284378),(469,986350994248163351),(471,190229135450138),(474,981890284365537307),(484,911196411547415071453705003055),(486,132505379938511),(489,1121528814205788361),(494,1040445317067300887),(495,14093565975),(497,896306371617738378730550288463),(498,202317723639856),(499,1121528812594897041),(504,136901345615986),(506,1657386792527921200),(508,767586297205482418590357798943),(510,1121528814138876111),(511,12470404365078758055954),(512,114857250887196314717528171),(513,120409409437729),(514,1711436585663037500),(515,8855486620552029077654),(517,136905641074802),(520,15436898419),(521,93697359348278565242593311),(523,13893034119),(529,8560329705974331482318),(535,30790016974870),(538,9298275992726473170974),(543,1540279456911474710),(548,13893116061),(557,9187564043223227007144),(561,190221619183690),(562,63779392602162),(563,190221619118106),(574,623994324019996184319509495980),(580,14295646322),(585,76171477279255118197964914),(587,1121528813870293106),(593,194620672491619),(595,10551929453568162258970),(597,15705358563),(598,1058473471284658290),(611,9187577554025263587538),(612,108202698242195238399959087),(614,105562780590111),(618,1058472916629209118),(625,16980123793),(626,9187446934790850691186),(627,891425031574052344718489354278),(632,11437499272096421175318),(636,432),(645,420),(646,416),(659,235851351736394),(660,428),(662,424),(666,1135039612953682121),(671,8634058116775201751119),(672,9335174029561348718773),(673,9298244509318174482601),(676,136901480063090),(683,17594266632214),(684,1135044011470151795),(686,3506368),(688,9187537018878160076914),(692,114852565067381536404766771),(695,105563720646735),(697,1121523863517569138),(700,1040451375120064627),(701,120410953269362),(706,9003029041347177382002),(715,981902930159935603),(716,1135044011469906035),(718,1581102),(719,11437373171306787553299),(723,626472622134709627167352127603),(724,1135041810433212531),(725,9187577556224219463794),(728,563012631691485213),(729,9187523489386238115992),(730,16175030432),(736,58830449360938),(740,9335174030106943537182),(742,63779392733266),(744,563013732679901244),(746,1139547610090455154),(748,86441553801710807428620317),(750,981890282352500763),(754,9335169523759611019379),(757,139102113751193),(764,13651153631026661179442),(767,3514655),(768,3547451),(773,954878032853196847),(776,120410952876146),(777,297135834677144667480610062360),(778,517973337956999210),(780,9298276032309361516649),(781,1139547611030405333),(782,936862529195171882),(783,481918149437308975),(784,139104932528242),(793,8338910223695174844530),(794,9335174026812368273522),(795,3481903),(796,3547439),(798,9298280541963685683407),(799,13208332681418425950255),(801,16174932043),(803,3547447),(806,13892788369),(810,26391433527334),(814,3318099),(815,8486466158589753491590),(824,16979796113),(825,132506923425997),(826,517946946456313882),(827,1035926881885814886),(830,13892821145),(832,3514711),(833,16174522521),(838,1711436585125765149),(839,3514715),(841,1080944184179867760),(842,8634112159971199729702),(844,1135039063265132746),(845,63228026216474),(848,11585118278274758623261),(849,616562451916671906465533198450),(852,1139547610090717298),(858,3416427),(859,139104932921458),(866,916146359718113035517862764594),(867,103367622207080622914215958),(869,3481963),(870,3449203),(872,9335174026810422042738),(878,13208918209852317950050),(882,9298240006267967594703),(888,139104932405362),(892,409868250168680467),(896,70730646814520904912887867),(900,886435798775146797732618633263),(901,4243233054552609906714),(907,1753174),(913,517963990765625373),(928,108207347222531527166844975),(944,8634112154473641828406),(945,91277847448039477437923375),(952,16174538909),(968,563012083009781840),(977,544999334170386520),(978,136901546647657),(986,118211392749703),(992,1085496717980852429),(1041,139103724765391),(1050,8043744286519219970071),(1051,1286289),(1056,3539127),(1057,136905372393641),(1067,139103993290959),(1080,139104932995150),(1083,12618090908207934595091),(1086,129207314800841),(1093,129206509478033),(1096,1135012667334762611),(1102,3481959),(1104,7302553858654636807934968194465862),(1105,932350686586437665),(1108,1053968769527734371),(1111,3547423),(1112,11142297321521979711530),(1113,13892198471),(1116,118210788794503),(1120,29922832695026112912244742),(1124,1499182),(1126,837771247731761298),(1128,12885917786),(1129,1139543212648366292),(1132,1139543212648317130),(1133,16174932128),(1139,3449143),(1142,9335137998015014060238),(1144,9298244509318241714383),(1145,1134987379708313724),(1146,105562915291270),(1148,16980254927),(1153,2072776),(1154,116562259869774),(1156,1302574),(1158,119860593516682),(1163,16980336840),(1171,777502515631795554164232568879),(1173,3416411),(1174,12765664862997775466522),(1178,9335137963375833579550),(1180,139104932995256),(1181,886401642377635721902182293551),(1183,127007485730951),(1187,138555177107571),(1190,13208413754460270542886),(1193,8633787858466026315806),(1196,15772377295),(1198,127007553347719),(1206,98967590625448),(1207,1085485721925050569),(1211,129207784136843),(1212,3416435),(1214,1139543212648317098),(1216,15503909071),(1217,11585073225236054728730),(1224,14698537162),(1228,15503843529),(1234,9298240006267967209642),(1235,3449191),(1237,1794248),(1239,13208413748962376736809),(1240,1044940675055788147),(1243,16174973137),(1244,113262583742511),(1246,945864786285084758),(1249,16711614569),(1251,1121530463741853896),(1253,12886204462),(1258,127008022716551),(1264,819734300642893855),(1269,118211795427475),(1290,1638557),(1291,1139539913509298381),(1293,16712106041),(1300,128107064975561),(1311,16174932170),(1316,1121523315976560841),(1317,11437373169657520209951),(1334,13208413754460270772294),(1337,136904701657257),(1344,136905574195431),(1352,1121523315976626377),(1353,9298240006267967471818),(1362,9298244509318241714379),(1367,819754099772031030),(1374,14429634643),(1381,1040418382992457758),(1393,1666456664482406450),(1397,132506990485703),(1399,118210788843673),(1413,127008761258150),(1418,1135039612953878729),(1420,1666466566462398514),(1421,86441553801713007995387935),(1425,1612416766616059942),(1427,13208990287230585585702),(1430,106115086336030),(1432,132505044304017),(1435,136904701190297),(1439,138553096478876),(1453,14430126103),(1466,1058470171944542378),(1470,1612416766616289318),(1472,11437499272096421175334),(1473,127008023109782),(1476,11585118260682304167978),(1477,13892845725),(1478,13892845713),(1479,1058472370632253579),(1480,13893189777),(1485,113260302041135),(1490,1085496717980688557),(1494,113262583857199),(1497,105565197271208),(1501,1035945575865385031),(1512,1135026967093182620),(1520,13577348635934797389872),(1521,8892141388778314014750),(1523,1049465722005807314),(1527,1085495067438088337),(1528,13355929156955920621615),(1533,139104932503705),(1536,11437373169657520111647),(1542,109412398870107956040917039),(1547,1058470171944239243),(1555,132506923524303),(1559,10738704529),(1573,13872496542763753201720),(1575,1612416773058781222),(1576,16174547089),(1577,16174538897),(1578,11437229051169768464411),(1586,132506722099376),(1587,16980517024),(1588,139104395452569),(1592,111829881547431942942285874),(1594,13892821137),(1595,13892837533),(1598,16174547101),(1603,108202661326189092844003375),(1611,1121528812259319953),(1612,927841589400092719),(1616,105562780327967),(1625,136905372786872),(1629,130304208887976),(1635,9187343341552718413977),(1636,108203104088588605979025455),(1644,1080950781652107311),(1646,113262582947871),(1647,1035941170838364191),(1651,1000289707586574404256400736290),(1666,981871590654828571),(1674,132505379922118),(1676,1085496716705276043),(1677,132505043869767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4943c6844902f9 0x1dfc4c0871707ee 0xfc01d800b0eea 0x1a32092c2f903ee) (w 0x11243a580450dce 0x1dd40d9878d0326 0x5f6005803f024a 0x1b9c34786010591)) (q (w 0x11429484f90e96 0x6cc3c6817d0232 0x2c3ba87850efe 0xbe401f812503ee) (w 0x1dec27181068233 0x4d2083c00b0232 0x41c09141258072 0x562091c00b0eea))) (q (q (w 0x2a042ce858115c6 0x135411c82b30246 0x142c3668107024a 0x2c17a8775009e) (w 0xbe406a404f85f2 0x35462880e681ab 0x39e08c800b0ef6 0xb6c11a870b0b39)) (q (w 0x5240a684771a0a 0x1dd43c2878b01ce 0x35401f804f0016 0xbe400e40e785f2) (w 0x39c06a8b150016 0x2e6a00ec03f009e 0x138c17c859d0232 0x116a01fc2f9026a)))) (q (q (q (w 0x5e427483890ae6 0xfc01c83130a86 0x2c596801d009e 0x8340ff400b85ea) (w 0x13e408b86390372 0x1dda00ec17b09b2 0x39201cc00b0032 0x2c3f3403f8916)) (q (w 0x3564848038809f 0x312c5c0822b04f5 0x13e432380450db2 0x13640bd84c1093e) (w 0x26e2073c50b134e 0x39c13485eb0ce2 0x41e13a88071016 0x2df446941178016))) (q (q (w 0x127c403848302f6 0x269c0278117015e 0x35401c800b0a16 0x177416380a2822f) (w 0x1a3c02286e71006 0x10ec4de40a38a52 0x17e414083ed0136 0x1b3427c86470472)) (q (w 0x142c4d3894d0656 0x7457788008233 0xcac07382690232 0x201c408817b129a) (w 0x2c3f3879b100a 0x45c01c850104ea 0x7606a850b134e 0xe0408e86111001))))) (q (q (q (q (w 0x26c3b880bb0146 0x1b6413a811b04fe 0x1b3427c8647008a 0x204440387e70a16) (w 0x2ec05141198016 0x46413486830702 0x1f9c403881102f6 0x202c01c82750016)) (q (w 0x45c00580d5003a 0x2c08387e6803b 0x74005880e820f 0x2c0f584a6803b) (w 0x170c58c833e822f 0x21f42cb41198b8e 0x104450b861b0652 0x2c08b87768237))) (q (q (w 0x48e00580da822f 0x186c194412584ea 0xfdc23141358b2e 0x14a4347800b1006) (w 0x1c5c5c7813306d2 0x10444ac8a17026a 0x12c42b84149803a 0x3243ff414d896e)) (q (w 0x32600587e7100e 0x7740e4807d00c5 0x9fc019801102aa 0x5ec4588b8104f6) (w 0x22bc48481168023 0x7408d871709f2 0x104c5fd8cc68067 0x242408c8777052e)))) (q (q (q (w 0x18e11c84110332 0x22bc25381110769 0x44600587e709f2 0x44408dc9090eed) (w 0x1f9c03181118e2e 0x1b3427c86470016 0xce019801d0a16 0x129c0098153061d)) (q (w 0x242401f41538486 0xce005803302b3 0xda413086d1072d 0x341413c846707da) (w 0x14a43478803009e 0x1884378848b08ee 0x7400580331212 0x164102811c8067))) (q (q (w 0xa0414b81190e2e 0x201c3ff817b1702 0x1b3427c864704ea 0x52402782390a16) (w 0x52600e80330016 0x127c35b84d70e81 0x142c4d381490346 0x7413a800b0066)) (q (w 0x130c3d284648067 0x113c225832b07da 0x13e432382810136 0x271a0a4c50b134e) (w 0x16040bcc44f066a 0x1c5c22583ed08ca 0x191c278809b1496 0x5f611c801d09f2)))))) (q (q (q (q (q (w 0x10602089591005 0x1c5c02082770291 0x13e44578239022e 0x2c3bb8807003a) (w 0x5ec5c04117852e 0x191c0058807022e 0x2eb20c9c04f09f2 0x52438b41a38016)) (q (w 0x1f9c08b817c8373 0x133208bc00b0eee 0x20dc2b7417d906e 0x95c3aa81170ffe) (w 0x20443f382390eee 0x2c27c86010066 0x15bc33e87fe822f 0x1dc61781a503d7))) (q (q (w 0x2c4848117025e 0x7de0978b8a834b 0x4bc0058b8b1145 0x1a8463b87548403) (w 0x2c4ac88111006 0x1c44025849c840b 0x1c5c08e8059027a 0x26c10287ff0232)) (q (w 0x5ec5c08281052e 0x13c11c8117100e 0x191c01982750016 0x142c36684f90c02) (w 0x1dda025c01d034a 0x13c066c807019a 0x69427c86470016 0x185a08bc04b039e)))) (q (q (q (w 0x1640598139052a 0x35c2cf828100be 0x201c102817b0ffe 0x1804323800b0f36) (w 0x8e409081cf09f2 0x6940258117009e 0x2c12d404b8066 0x9d44ac808d0aae)) (q (w 0x23600587770096 0x1d5438b81450189 0x7642d88b1b0e6a 0x31600588111006) (w 0x13e4457804b0066 0x2c3bb808d009e 0x15ec24f826e811b 0x32438b80d781ea))) (q (q (w 0x269c13a800b100e 0x23448489590a16 0x28c40841178096 0x31dc090c0bb0147) (w 0x3240cf41398016 0x242402781170272 0x236019804b011a 0x28a08bc1f701c9)) (q (w 0x31dc05d87e712b2 0x2c019808d022e 0x15bc61780e48067 0x2c06487ff1212) (w 0x2340e7812f0096 0x25bc27240338066 0x77c11f404b83be 0x28e1a188b8811b))))) (q (q (q (q (w 0xd9a00bc533002d 0x2d432880b10bfe 0x4e66828b3f1306 0x8e409c83df04cd) (w 0x10942e18297009e 0xca405d82a70856 0x21c42cc80b5142a 0xeb4339849d025e)) (q (w 0x740198c2707ae 0x16ca05ac9090016 0x3209cc1510562 0x256409c83f1002e) (w 0x2d4484808d0046 0x2c33980e9093a 0xcc1eb801d04ea 0xfdc2938528802f))) (q (q (w 0x64c00b40238fde 0x13c2ee8674816b 0x256405a8c770176 0xcc0c1800b06da) (w 0x23342e140b5803a 0xd342058489000a 0x31dc59f83bf091a 0x23443880db038e)) (q (w 0xf5c00b80b50ce6 0xcc13a800b075a 0x269c06b4017803a 0x362046c2750a16) (w 0x191c3f3803300c6 0x5c28586cd09f2 0x2c088801d0016 0x1dc41c0812080c7)))) (q (q (q (w 0x46438b80cd023a 0x5ec5c08281052e 0x2bc13a800b100e 0x13e432384110066) (w 0x7400b850b0d9a 0x18e031804f0472 0xdfa00dc08d0035 0x5c00587770602)) (q (w 0x201a046c0331212 0x1c5a00dc00b0036 0x18c046801b0192 0x177434d401b802e) (w 0x16d463e80639006 0x2ec48480e0811b 0x10442da88ed009e 0xcc00d812f002e))) (q (q (w 0x6c0978c7d0016 0x106c13240af8066 0x2cc055835917a2 0x13241ab83f7014a) (w 0x1fac3f780df18fa 0x1a042d687970fe2 0x142c4d385290d1e 0x2bc3668283011a)) (q (w 0x2c20888ed0a16 0x16d40e78025002e 0x74019801b025e 0x3940648908803b) (w 0x4bc0e7801d18fa 0x2c01980170036 0x6e0058776802f 0x26400ec4791005))))))) (q (q (q (q (q (q (w 0x1e6c280848b1022 0x5c027880f100a 0x5bc2bc40338016 0x32c005880f1206) (w 0xcc00b80450dce 0x1c8c401408d8016 0x23438b80bd08ee 0x2c40780330eaa)) (q (w 0x2cc0714033809e 0x81c07b81aa811b 0xea00fc273003e 0x266019801708ee) (w 0x4a40b5824d03ad 0x6a424984eb061a 0x135448482730206 0x40c037800b00da))) (q (q (w 0x264484801f0076 0x5c005806d09aa 0x131a00fc03304ea 0x15e419485a1084a) (w 0x1b60f185c68067 0x1b342b881e10b99 0x2c2c481406f8a16 0xe7c2df4007800e)) (q (w 0x1e53980070b46 0x5a40cc839f0251 0x16040374007800e 0x1c5c48184ef0b7e) (w 0x7c003849f0066 0x121c23b8275002e 0xfb45f385c4800f 0x15c42ba82970b02)))) (q (q (q (w 0x191c24f823909e2 0x2d6c28586cd09f2 0x8e424f857507da 0x102019c50b0d9a) (w 0x5c005877707ba 0x1e6c02888028083 0x142c32386cd011a 0x14611c81cf09f2)) (q (w 0x32cc59b82af08b5 0x106020804e80df 0x13c0208c7700c5 0x4b44c087170016) (w 0x1444844041802e 0x2c020804f0402 0x5c09684b90a02 0x95c0be87548083))) (q (q (w 0x1ddc11c84f90c02 0x2c3f388110ffe 0x1ca028c041000e 0x30401989d5182e) (w 0x26c427789aa8067 0xa1434e84a30ae2 0x6dc0198717011a 0xd1c162803701e2)) (q (w 0x9d423c80bb0eaa 0x1e6c00b84b90a02 0x1f9c11c80071022 0x1b3427c86010c8e) (w 0xce00f800b0a16 0x1d5409d8c2f1371 0x242401988030d42 0x204411c84f90c02))))) (q (q (q (q (w 0x104003800b0fce 0x1c4a3403380a2 0xcc00f801709d2 0x1a8c0858328800f) (w 0x1cc0b88207031e 0x1b940c281bf0086 0x15a019c2731492 0x8a456581450672)) (q (w 0x108c2d98909093a 0xe0c19484ef021e 0x14c3728a730ac2 0x1404005803b0206) (w 0x5c00f82730c6a 0xca201bc00704ea 0x106004818f035a 0xc9c021c5450315))) (q (q (w 0x18cc126841502da 0x292401980410722 0xce13986350dca 0x2c01d89090805) (w 0x10600b8007006e 0x10a028c38b0d31 0xca427781cb02d2 0x40c02881330706)) (q (w 0x11f2021c2730c6a 0x1054126832702da 0x14613983910c66 0x144002800903cd) (w 0xcc020804304e6 0x7c31a8037004a 0xce0038275002e 0x102c194835b0041)))) (q (q (q (w 0x69c2d584ad035e 0x1c139803309d2 0x1e13a8017003e 0x2c3bb809d094d) (w 0x216a00bc4f9115e 0x95c160401f8112 0x180400588110236 0x11dc027823909f2)) (q (w 0x1c5c2cb89c68067 0x642b88c710b02 0x1ddc40188091152 0x142c366800b100e) (w 0x8e40198909000e 0xcb40684037809e 0x203c53689af0b0e 0x14841f6841f056e))) (q (q (w 0x1b142ba85810a46 0x202445487010a7e 0x1e6c403880b0ffe 0x8e40a689a704ea) (w 0x1c005850b0d9a 0xce01b804f0066 0xa4a01bc9090401 0x12fc1fd819b02fe)) (q (w 0x7142ba858b032e 0x22a43808bbb037a 0x201c40887ff1012 0x1ad44d382750f36) (w 0x1b3411c814d0a1a 0x152c5f840418a16 0x202445487090ec6 0x1f9c13a88071016)))))) (q (q (q (q (q (w 0x269c27c86390016 0x1c28686b50a16 0x17408d40338066 0x5da021c00b0066) (w 0x2c425380fd0026 0x1c5c08d80138486 0x144548890280a3 0xcc25c82ab0086)) (q (w 0x13e432388af0fce 0x2c0ac80070016 0x26040be87fe8087 0x95c00987550e2e) (w 0x12e400588110eee 0x191c45780430066 0x13c11c84f90c02 0x135c3c840139212))) (q (q (w 0x7dc24e83c30846 0x2044405880900ee 0xaac012812f0016 0x1c00980430066) (w 0x12043aa40139212 0x1c2c07681d31022 0x20243bb82390636 0x1f9c3cd88051016)) (q (w 0x4c27c86010016 0x122c2ee4025800e 0x2c404870b08ee 0xce02780070026) (w 0x31dc61783c90ffd 0x202440889270276 0x180402286c10016 0x94003801309f2)))) (q (q (q (w 0x4e019804f0472 0x175407f82630a81 0x96009800704ea 0x96012812b0955) (w 0xce009800701aa 0x1b9c40484011015 0x10e0058007008a 0x2424021883703d5)) (q (w 0x72028c00b0066 0x13c3bb804303b2 0x1444e5800b0e6a 0x49400ec00b0066) (w 0x9c0c388d08067 0x6cc3ff80590e22 0x2c404880f020e 0x172c019801d009e))) (q (q (w 0x1a2013c0070906 0x6d438880dd17c2 0x792021c51f0382 0x200c114826901ce) (w 0x10c5c887ff0202 0x204428f850906d2 0x1b042968013101e 0x31c28686b50dce)) (q (w 0x11440481c11016 0x9d400380270016 0x92013c01d009e 0x9600380270026) (w 0xcc63b80bb0719 0x204428f80450dce 0x2c4058809004a 0x8ac2e84027800e))))) (q (q (q (q (w 0x4fc61780bb124e 0x127c01387ff0792 0x202c4048811181a 0x4c019804f0016) (w 0x13e430080450d82 0x1c00e850d0d6a 0x9c41094013804a 0x1ddc3ff849d185e)) (q (w 0x2c0728117025e 0x241200ec9090026 0x4bc241849d0c16 0x9600e80130016) (w 0x2c40880bb0441 0x30bc1e180dc804f 0x944088027093a 0x202c40480450d82))) (q (q (w 0x74009812f0016 0x1ec3ff4013800e 0x76401880902b6 0x2e043b880f30ea9) (w 0x13e432388050f36 0x1c5c069801c804b 0x191c4078807020a 0x9a4012873509f2)) (q (w 0x1ddc06a827518d2 0x1f9c00388090032 0x4a00ec00b0026 0x115c0494027846a) (w 0x740138717023a 0x31a41348735004a 0x1ddc06a855d0d02 0x9d43f38809101e)))) (q (q (q (w 0x4c0058019000e 0x7040bd804c803b 0x1e6c40488071152 0x53428686b5134e) (w 0x9628586cd0472 0x5c2ba8abd0e2d 0x1c00588a91212 0x26c11c850b0d9a)) (q (w 0x13c27c864709e2 0x172c003800b004a 0x24e40094017809e 0x1e400e8017052e) (w 0xaa00bc01d0026 0x2c00b84e900de 0x74009804704ea 0x4bc6338012802f))) (q (q (w 0x22441044017802e 0x8e41fc401d901e 0x155c07c83fe804f 0x58c05081d90cba) (w 0x9c1ce861302a6 0x162c0de857507da 0x22a440887770b12 0x1e6c4048209100e)) (q (w 0x269c27c8647115e 0x5342d6850d0d6a 0x9e28586cd0472 0x9430f85cf17e1) (w 0x1ad440482091152 0x1c5a012c2390a1a 0x1c042c082b70082 0x272c013402b84ea)))))))) (q (q (q (q (q (q (q (w 0x741f6802b006e 0x1f9c45482390aea 0x5c28586cd0016 0x94027401d800e) (w 0x7600e80070016 0xef41958b231549 0x312012c3cd1a2a 0x13c27c88af0c7a)) (q (w 0x6400b80070026 0x23a00cc01d0016 0x1ffc1a7845f0756 0x1e6c40387770032) (w 0x1c25582750016 0x9e4848019803a 0x132464380650319 0x62401287ff00be))) (q (q (w 0x3d404a87170b3e 0x11437384ab04ea 0x1ad428589a70c8e 0x5ec31c87630a1a) (w 0x204427c86011712 0x201c02788090382 0x9c00380170016 0x26e200ec01d0026)) (q (w 0x17741d4402598a6 0x31dc00e802b8176 0x2c4048025053e 0x13c00380170026) (w 0x39200cc019004e 0x4c005890918fa 0xaa00ec019025e 0x1f9c4048c7d0b6a)))) (q (q (q (w 0x1c00b80130016 0x6600c812f003a 0x2ec1d489ab0bb9 0x2c5400587e7142a) (w 0x4c00380170032 0x354003800b1012 0x5c00c8559000f 0x26dc01040178026)) (q (w 0x640038017092e 0x2c3e840078026 0x165c4814013800e 0x664648012802f) (w 0x762cc80c30651 0x9600983030071 0x4a013c00b06e5 0x48c00c402b8606))) (q (q (w 0x122c12380228067 0x1c5c5c7813306d2 0x10444ac800b002e 0x31d43aa40238032) (w 0x24ac0c080378e22 0xb8c373860100aa 0x204440180451082 0x64019800b0eee)) (q (w 0x8e4ac8023009e 0xb6435b8a29017d 0xda01cc023004a 0x1f9c00c85b100aa) (w 0x1ddc40888030016 0x256401c80230016 0x1ddc0e888028047 0x4b401bc0330016))))) (q (q (q (q (w 0x8c096803b0046 0x11ec03587108047 0x1704408836900aa 0x202401388a9046e) (w 0x8c00588070eee 0xcc20b808b0032 0xed412c4039866e 0x2c3f3879b1012)) (q (w 0x58a003c019000e 0x5d40ff82ed041e 0x92418680288083 0x5840af82268053) (w 0xae420b83370052 0x148c05480408053 0x1c5c2ab80970c72 0x200c1ba88410c2a))) (q (q (w 0xf44038017076a 0x1e6c3f380330072 0x9c0058809100a 0xda00bc0190046) (w 0x5e00b8999122e 0x1d5201bc00b1015 0x1c4463a80bb0682 0x2c3f3802700aa)) (q (w 0xdc00b80398032 0x3c0bc40178046 0x120c25586a90b0a 0xa447c88230572) (w 0xcc01180170072 0x3e0058777004a 0x3c01981f705f9 0x23ca007c00b0eee)))) (q (q (q (w 0x34644458717003a 0x214402a87270d36 0x2564019841703da 0x94007836d0032) (w 0x3c1b68024802f 0x94025800e803b 0x26ac16b85988047 0xdb44784029875a)) (q (w 0x80a01bc4e907fa 0x2c2cc8a15054e 0x3c014801706da 0xf200bc0250066) (w 0x2c40480270c86 0xdc00b800f0032 0x2e00783d7004a 0x3429983d30cbd))) (q (q (w 0x256401188430a92 0x9401984170ce6 0x1a006c00f07ae 0x9400e800d0c7a) (w 0x2c010800b001e 0x6c00783d7004a 0x640d1802b0402 0x1cd2003c0130606)) (q (w 0x1a005c8030d8e 0x2f84407400d857a 0xb9c003400f9016 0x5e0e680068027) (w 0x1a00cc10d000d 0x340e4401b85a6 0x8617d8006803b 0x1a011c2a5000d)))))) (q (q (q (q (q (w 0xbcc003402585fe 0xa61668006804f 0x1a015c2e9000d 0x2e940034033859e) (w 0xe60ea8006806f 0xc2003c115000d 0x1d842ba400d801a 0xc6053807d00fe)) (q (w 0x155c347892d1069 0x228201ec7170a52 0x10618282910d56 0x10e25086dd11e1) (w 0x20243ff80491005 0x1f442ec88028093 0x12407788028097 0x3322024c7770eaa))) (q (q (w 0x1f9442f88670c32 0x8c4ac8bac809b 0xf0428785e4809f 0x2eb40bd894d0656) (w 0x2274403880f0fa2 0x8c01380290a5a 0x169a028c0271016 0x14401485e503de)) (q (w 0x10443728bac80a3 0x3ec46040538046 0x312c1a882990522 0x13044a6820d0f46) (w 0x22c42c1821b00b6 0x204440184d902f6 0x201c40787d10f36 0x227431b80450db2)))) (q (q (q (w 0x2eb41d6880b0a5a 0x193438840578eee 0x2c402a800b00b3 0x15743408777101e) (w 0x2eb401681cf0046 0x65402980570046 0x9c011801712da 0x8dc403400b836e)) (q (w 0x2274404880b009a 0x9c011800b0a5a 0xd82005c051036e 0x13640bd84c31166) (w 0x1b04403880f0fa2 0x202c296889d008a 0x2eb428980178a3a 0x144c28e800e809b))) (q (q (w 0x114360880703f2 0x136208804c801f 0x8a028cbad0045 0x2e0058027009a) (w 0x203c3e8893b1011 0x202c296889d100e 0x2e01380230016 0x203c02a81050479)) (q (w 0x142c4738777100e 0xb40e7804d8046 0x1761aa801a80a7 0x176402fc8370ea9) (w 0x222c09a88030e2e 0x17fc0058bad12b2 0x9c3e887770aba 0x113c38b40638046))))) (q (q (q (q (w 0xe6c154809b0162 0x1c2434a84dd0656 0x5ec38880631012 0x1f443cd880500aa) (w 0x172c0138777100e 0x202c011852d113a 0x52401e4063804e 0x8c413d8c55052e)) (q (w 0x1954107820d02c6 0x20143cd850b11ce 0x76c00e403d82f6 0xbb4315803d036e) (w 0x200c54983690df2 0x2eb402d86e51116 0x201c3cd80550e22 0x1f4400ec5010822))) (q (q (w 0x19e40f8403d8eee 0x6ec14383e30462 0xc405680b10522 0x136c26e81c30552) (w 0x22a40bd8237032e 0x201440888090e12 0x14b444e88070f36 0x25e435a87d100cb)) (q (w 0x202c01e877705c6 0x2c013802300c6 0x4dc1768ce68017 0x5ec29686370caa) (w 0xf40db805c807b 0xa04116823b0462 0x1e6c402817b1802 0x142c4738411100e)))) (q (q (q (w 0x8c01681cf0162 0xa8201ec80b0eee 0x65c26e82810662 0x2024384817b046e) (w 0x2c440388051022 0x227401681cf0046 0x17628588e70a5a 0x202c01f803d0eee)) (q (w 0x1792005c0270016 0x10444be852f0052 0x161c10440298016 0xc405681bb0462) (w 0x13840cb839b0552 0x2014404870902f6 0x201c40787d10f36 0x1b34296889d0eee))) (q (q (w 0x172c01480318a16 0x21c2014c023004e 0x1a62e4806380ce 0x15438e8c9719bd) (w 0x24d2037c67700d7 0x16b40318773008e 0xa600580230052 0xcac26184d718c9)) (q (w 0x14b444e809b089e 0x346447a404782f6 0x1c44051823f13d6 0x894388406384d2) (w 0x18c13f8047808e 0x239c0bd80550f82 0x9a2031c0230a16 0x18c38b8c0100b2))))))) (q (q (q (q (q (q (w 0x2c01b8bb3175a 0x5ec28588e70822 0x201c0118055004e 0x1f440138777004e) (w 0xa6413d4059804e 0x346c34a40638462 0x5ec02a8bad0e22 0x8c013880700ef)) (q (w 0x149401a829280f3 0xd630a85c10262 0x8ec01a80150375 0x26bc31f857100c6) (w 0x1e143c6895302f6 0x1e043c184350f16 0x14b444e80790eda 0x8c28586cd11ce))) (q (q (w 0x5414f8c98802b 0xa4005802300b2 0xa5c05881b8802b 0x239c0bd827b0502) (w 0x300202cc0230a16 0x139c1a983330342 0x18e0bd863f0982 0x113c2d4832b164d)) (q (w 0x26c05887170896 0x130a03cc02302f6 0x1ee296889d1386 0x1f601183a7077d) (w 0x9c03d832b175a 0x227403c827f052e 0x5ec28588e70a5a 0xa4011806f0046)))) (q (q (q (w 0x10440058015006e 0x1fe013877680df 0x346c03d406f80de 0x199403184a10e3e) (w 0xa5c17682870d5e 0x16413f81570476 0x22742d6854700f2 0x5ec28588e70a5a)) (q (w 0x15402d806700c2 0x6ec01a40798046 0xa040408253073a 0xd4c020855704fe) (w 0x1e7c2508cc9032e 0x1e44158833104e 0x5ec030806700b6 0x14b444e85ad0a8e))) (q (q (w 0xd6011850b11ce 0xbc1a680b70725 0x1c03a80050012 0xc9c0f98cbb03ea) (w 0xef41df88f10abe 0x14d41ed821f07ce 0x1ac414871d0cee 0x8c01a806700aa)) (q (w 0x22741d38042800b 0x1e0c3c280230a5a 0x14741d38562800f 0x1dec5f183b10a0a) (w 0x18fc26b80071736 0x1e0c3c289531992 0x14b444e86cb000a 0x54014802300de))))) (q (q (q (q (w 0x325c64c40058016 0xdc55780550e1a 0xf6c02140078ee6 0x1f7464c89e10013) (w 0x1dcc296889d000e 0xa400a80050fb6 0x1600584110046 0x9a403380710ffd)) (q (w 0x142c473827f004e 0x8c0bd81cf0162 0x2cc43ff4007805a 0x1ec19580270676) (w 0x9fc14b800700ce 0x8c0bd850b11ce 0x140e7802d0162 0x9c40340058016))) (q (q (w 0x1603f8005000f 0x47c2d280170bbd 0x8c0da8bad142e 0x6dc007400b8026) (w 0x9c208800b0caa 0x2e011817b000a 0x9c005804d0e2d 0x101a005c027100e)) (q (w 0xa5c2df827f0136 0x3e2d1816b0516 0x3c38b8a1b1801 0x8c28588e702f6) (w 0x1400588070b46 0x5b44d2400b804e 0x1954107880a801f 0x13c02b401582e6)))) (q (q (q (w 0x1400781b70046 0x7440540178822 0x3c0db8015002e 0x8c00284110016) (w 0x2e0138777004e 0x2c007c0270fa1 0x5e1a982908017 0x172c00985410061)) (q (w 0x14b43658064803b 0x74405850b0d9a 0x2c007807f004e 0x1952005c0050046) (w 0x15a4408401d82f6 0xb5433286b100c6 0x8b411d801b050e 0x6dc289851d00b2))) (q (q (w 0x1b9c208801d02aa 0x239c296889d008a 0x16c03380610a16 0x1f2014c5ad0046) (w 0x2eb43888bef189e 0xa4105802d8046 0x5ec013800b0a8e 0x1c02a852d113a)) (q (w 0x1be414d40298046 0x200c0ee80110c7e 0x1f44ac84050656 0x1b9c4078bad0b06) (w 0x14b444e8637008a 0x16c030850b11ce 0x8c00e85011022 0x144c28d851d06d2)))))) (q (q (q (q (q (w 0x46011801d036e 0x14b444e817b0059 0xa4008820b00aa 0x14128800b004e) (w 0x4601180070822 0x1dda014c0a706dd 0x72008c0270022 0x25f408981b70416)) (q (w 0x104401180070022 0x3452008c00f0016 0x24388401d95d6 0x227402a8bad1012) (w 0x2c01387770a5a 0x2601180070022 0xc40b680690045 0x1400485cb004e))) (q (q (w 0x2601180110016 0xd12005c12f0171 0x9c097833b00ce 0x2e004800b0046) (w 0x24005848b010d 0x24013803c8017 0x9c01f40118016 0x172008c0090022)) (q (w 0x1ddc0088009004e 0xb600580271016 0x4c013854100a5 0x240058011005a) (w 0x59c2254005800a 0x155c04d89770f6a 0x260118bad01d6 0xdc02a80471765)))) (q (q (q (w 0x8c2ab80b10e2e 0x2c438b8009175a 0x3ac01180070aae 0x1ddc2088027000a) (w 0xebc3ec4007804e 0x1a3c1ed81c7077a 0x1542ae87d50e1a 0x8c003877300ce)) (q (w 0x1e013800501d6 0x1ed403980910895 0x1c5c2ab809b12ee 0x3ac2ae85ff094e) (w 0x9c0028411175a 0x9c3bb8023000e 0xca2003c0270fa2 0xe84486842b003a))) (q (q (w 0x236401985df08da 0x10444be852f0072 0x2dd43da815c8013 0x25dc50b81350032) (w 0xdec407400b8822 0x201c0bd800b1016 0x26c296889d004e 0x242ab80b10e2e)) (q (w 0x140758023000e 0x260138bac800f 0x3c03f8023000e 0x65c26d8290800f) (w 0x5c260400b9992 0x22743d4801f0c7e 0x65a008c17b0a5a 0x20ac3cf8cc9002e))))) (q (q (q (q (w 0x1c74326873e802f 0x8c02a80671052 0x6607585570142 0x8c003802700ee) (w 0x194008401d800a 0x16c0138019003a 0x1407580670aae 0x142c366852d0d96)) (q (w 0x6603f8023000e 0xefc14883db0e0d 0x33240cb832b06a6 0x5ec296889d1012) (w 0x5e0bd8016803b 0x1e6c404817b0015 0x9c00b801d0022 0x19c050805b013e))) (q (q (w 0x269c075855700aa 0x6403f80230a16 0x9c3e88007000a 0x1c5c5c187fe800b) (w 0x19c2ab84a70136 0x2eca003c4f9115e 0x6c0ca80130056 0xa0411681b70552)) (q (w 0x2e40284f90c8e 0x2c00a8ce703fd 0x9fc1768253100a 0x1e6c32380290502) (w 0xe8a005c4f90c72 0xe641e083770656 0x1ad42e0850706d2 0x92c30e40118a1a)))) (q (q (q (w 0x200a009c0450d82 0x203c0d8806d08fe 0x10bc14b829904ba 0x19a400888c10462) (w 0x18402d82ed0002 0x5cc0fe812700ce 0xd4412740018046 0x10bc21f84650842)) (q (w 0x4040808310ee 0xf9400985230a42 0x1b0400581fb03fa 0x1e6c2948681008a) (w 0x202c09380eb0046 0x1400389810e2e 0x8c66e88090046 0x1c5c0c881408003))) (q (q (w 0x25741df814f0656 0x1542e5871107b6 0x2e09382ab0046 0x22bc2ab84a7042d) (w 0x466e800b09f2 0x1fc01380050046 0x240114001801e 0xfdc0f481408013)) (q (w 0x15442b87111006 0x1c5c05880270046 0x1fc00280011302 0x260400240018012) (w 0x3264011400b8012 0x9c00087d0801f 0x4601388108003 0x154388804b00bd))))))))) (q (q (q (q (w 0x8c29485ff0027 0x25640058717002b 0x6841fa400b8012 0x7f40fc82a904fe) (w 0x20141b4851f0a12 0x191c00a89911012 0x1ad402286c109f2 0x1a4a00ac0230a1a)) (q (w 0x5e19b8085127e 0x212c0a183f7019d 0x5466c80170006 0x26040038717024e) (w 0x44011800b0556 0x9c00280010012 0xa8c0a387548007 0x1e401871107ee))) (q (q (w 0x1a005c0270015 0xe1c51f88db06d2 0x1c5c000800300aa 0x2400582ab033a) (w 0x1ddc0138023000a 0xe0078001804e 0x9ac3e8816513c1 0x1dcc01185290d1e)) (q (w 0x1400189810e2e 0x22000c0210002 0x9c0008003822e 0x3427c4001804a) (w 0x142003c0a1000b 0x2e4c08009804a 0x1cd43e88007100d 0x401080230eee)))) (q (q (q (w 0x260848008800f 0x8401180130eed 0x1c5c00484f9115e 0x9419e80070016) (w 0x40028022800f 0x1e0138006800b 0x1f4440380b10009 0x8c1c280068013)) (q (w 0xa34002400b92b2 0x201c02880090e2e 0x4005803b0fa2 0x600180210eee) (w 0x1c01182291941 0x20dc5c680488007 0x328400380010296 0x943bb80030046))) (w 0x4e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h7 h32 h55 h59 h61 h95 h97 h108 h110 h112 h114
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4068 u32 32),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1156,Z2089,Z3339⟩,⟨(R u1 Z423 1),(R (R Z1367 u31 31) u59 59),(R u110 Z2365 110),Z3722⟩,⟨Z637,(R u127 (R u95 Z1597 95) 127),Z2700,Z3895⟩,⟨Z938,Z1882,Z2965,Z3973⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4101,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1225,(R u34 Z2131 34),Z3496⟩,⟨Z518,(R Z1420 u32 32),Z2499,Z3784⟩,⟨Z724,(R u34 (R Z1729 u2 2) 34),Z2756,Z3914⟩,⟨(R u18 Z985 18),(R u110 (R u98 Z1936 98) 110),Z3003,Z3996⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4122,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1265,(R Z2195 u59 59),Z3575⟩,⟨Z551,Z1455,(R (R Z2616 u55 55) u59 59),Z3826⟩,⟨(R u112 Z813 112),Z1789,(R Z2802 u114 114),Z3935⟩,⟨Z1038,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z3119 u123 123) u128 128),Z4026⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4158,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u82 Z1316 82),Z2294,Z3641⟩,⟨(R Z613 u108 108),Z1519,Z2656,Z3864⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),(R (R Z2910 u119 119) u128 128),Z3955⟩,⟨(R u18 Z1083 18),Z2053,(R u63 Z3235 63),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4074 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1178 u71 71) u119 119),Z2096,Z3458⟩,⟨(R u65 Z443 65),(R u95 Z1372 95),(R u112 (R u110 Z2370 110) 112),Z3735⟩,⟨Z657,(R u95 Z1633 95),(R (R Z2724 u55 55) u61 61),Z3899⟩,⟨Z953,Z1894,Z2971,Z3978⟩⟩,⟨⟨⟨Z186,Z4108,Z186,Z186⟩,Z1229,(R u98 Z2152 98),Z3517⟩,⟨Z525,Z1430,Z2525,Z3792⟩,⟨(R Z747 u31 31),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2768,Z3918⟩,⟨(R u82 Z1000 82),(R u110 (R u98 Z1948 98) 110),(R Z3016 u114 114),Z4009⟩⟩,⟨⟨⟨Z276,Z4128,Z276,Z276⟩,Z1277,(R (R Z2218 u108 108) u111 111),Z3582⟩,⟨Z558,(R (R Z1471 u31 31) u61 61),Z2630,Z3833⟩,⟨(R u112 Z819 112),(R Z1794 u97 97),Z2871,Z3939⟩,⟨Z1048,Z2021,(R (R Z3123 u108 108) u128 128),Z4031⟩⟩,⟨⟨⟨(R u7 Z357 7),Z4162,(R u7 Z357 7),(R u7 Z357 7)⟩,(R u82 Z1328 82),(R Z2302 u61 61),Z3665⟩,⟨(R Z617 u108 108),Z1535,Z2678,Z3874⟩,⟨(R u82 Z906 82),Z1852,Z2921,Z3959⟩,⟨(R u82 Z1103 82),(R u112 Z2057 112),(R u63 Z3269 63),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4078 u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1192,Z2106,Z3464⟩,⟨(R u65 Z450 65),(R u95 Z1379 95),(R u63 Z2396 63),Z3741⟩,⟨Z665,(R u95 Z1640 95),(R (R Z2747 u119 119) u125 125),(R Z3903 u32 32)⟩,⟨Z964,(R Z1901 u97 97),Z2990,Z3982⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4112,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1239,Z2171,Z3536⟩,⟨Z531,Z1437,(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨Z778,Z1766,Z2782,Z3923⟩,⟨(R u82 Z1010 82),(R u7 Z1971 7),Z3086,Z4016⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4132,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1288,(R (R Z2222 u111 111) u123 123),Z3595⟩,⟨Z564,(R u95 Z1484 95),(R Z2644 u123 123),Z3841⟩,⟨Z824,(R u34 Z1801 34),(R Z2881 u55 55),Z3944⟩,⟨Z1064,(R u112 Z2042 112),(R (R Z3198 u46 46) u61 61),(R Z4035 u32 32)⟩⟩,⟨⟨⟨(R u7 Z363 7),Z4166,(R u7 Z363 7),(R u7 Z363 7)⟩,(R u82 Z1334 82),(R (R Z2328 u111 111) u125 125),Z3683⟩,⟨Z624,Z1551,Z2682,Z3879⟩,⟨Z917,Z1867,(R (R Z2934 u59 59) u61 61),Z3963⟩,⟨(R u82 Z1115 82),Z2067,Z3321,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4091,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1218,(R Z2115 u97 97),Z3488⟩,⟨(R Z510 u66 66),Z1398,(R u63 Z2402 63),Z3769⟩,⟨(R Z694 u46 46),(R u34 (R u1 Z1663 1) 34),(R Z2751 u125 125),Z3908⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),Z2995,Z3986⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4118,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1248,Z2183,Z3543⟩,⟨Z545,Z1441,Z2594,Z3810⟩,⟨(R (R Z802 u32 32) u48 48),Z1779,Z2789,Z3928⟩,⟨Z1025,(R (R Z2006 u71 71) u111 111),(R Z3094 u59 59),Z4020⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4149,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u18 Z1297 18),Z2239,Z3620⟩,⟨Z574,Z1507,Z2652,Z3858⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1813 34),Z2901,Z3949⟩,⟨Z1074,(R u112 Z2046 112),(R (R Z3202 u46 46) u61 61),Z4040⟩⟩,⟨⟨(R u1 Z414 1),Z1355,(R u112 (R u110 Z2359 110) 112),Z3706⟩,⟨Z630,(R u127 (R u95 Z1589 95) 127),Z2693,Z3883⟩,⟨Z934,Z1875,(R (R Z2959 u123 123) u125 125),Z3967⟩,⟨(R u7 Z1132 7),Z2077,Z3331,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4069 u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u95 Z1157 95),Z2091,Z3341⟩,⟨(R u1 Z424 1),(R u95 Z1368 95),(R u112 (R u110 Z2367 110) 112),Z3724⟩,⟨Z638,(R u127 (R u95 Z1598 95) 127),Z2710,Z3896⟩,⟨Z940,Z1886,Z2966,Z3975⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4103,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1226,(R u34 Z2132 34),Z3501⟩,⟨Z519,Z1424,Z2511,Z3787⟩,⟨(R u7 Z726 7),(R u98 Z1735 98),Z2757,Z3915⟩,⟨Z995,(R u98 Z1937 98),Z3004,Z3997⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4123,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1268,(R Z2196 u59 59),Z3577⟩,⟨Z554,Z1464,(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨Z814,Z1790,(R Z2804 u114 114),Z3936⟩,⟨Z1039,Z2011,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4028⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4159,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u82 Z1319 82),(R (R Z2297 u46 46) u61 61),Z3644⟩,⟨(R Z614 u108 108),Z1520,Z2664,Z3866⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1838 98),(R Z2911 u128 128),Z3956⟩,⟨(R u18 Z1089 18),(R u112 Z2054 112),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4075 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1182,Z2100,Z3460⟩,⟨(R u65 Z446 65),(R u95 Z1373 95),(R u112 (R u110 Z2371 110) 112),Z3737⟩,⟨Z659,(R u95 Z1634 95),(R (R Z2726 u55 55) u61 61),Z3900⟩,⟨Z961,Z1898,Z2972,Z3979⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4109,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1231,(R u110 (R u98 Z2160 98) 110),Z3524⟩,⟨Z528,Z1432,(R (R Z2537 u97 97) u114 114),Z3793⟩,⟨(R u95 Z756 95),Z1746,Z2778,Z3919⟩,⟨(R u82 Z1007 82),(R u98 Z1950 98),(R Z3017 u114 114),Z4010⟩⟩,⟨⟨⟨Z293,Z4129,Z293,Z293⟩,Z1280,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3586⟩,⟨Z559,(R (R Z1473 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3835⟩,⟨(R u112 Z821 112),(R Z1795 u97 97),Z2872,Z3940⟩,⟨Z1053,(R u112 Z2039 112),Z3177,Z4032⟩⟩,⟨⟨⟨(R u7 Z359 7),Z4163,(R u7 Z359 7),(R u7 Z359 7)⟩,(R u82 Z1329 82),(R u110 Z2307 110),Z3670⟩,⟨Z618,Z1539,Z2679,Z3875⟩,⟨(R u82 Z907 82),Z1854,Z2922,Z3960⟩,⟨(R u82 Z1107 82),Z2060,Z3317,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4079,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1201,Z2109,Z3465⟩,⟨(R u65 Z452 65),(R u95 Z1384 95),(R u63 Z2398 63),Z3756⟩,⟨Z667,Z1643,(R (R Z2748 u119 119) u125 125),Z3904⟩,⟨Z967,(R Z1903 u97 97),Z2991,Z3983⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4113,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1242,Z2172,Z3538⟩,⟨Z532,Z1438,(R u34 (R u18 Z2557 18) 34),Z3801⟩,⟨Z779,Z1768,Z2783,Z3924⟩,⟨(R u82 Z1011 82),(R Z1979 u55 55),Z3088,Z4017⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4141,(R u7 Z307 7),(R u7 Z307 7)⟩,(R u18 Z1290 18),Z2226,Z3596⟩,⟨Z565,(R Z1498 u125 125),(R (R Z2645 u119 119) u123 123),Z3847⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),(R Z2883 u55 55),Z3945⟩,⟨Z1065,Z2043,(R Z3199 u61 61),Z4036⟩⟩,⟨⟨⟨Z398,Z4167,Z398,Z398⟩,Z1337,(R u112 (R u110 Z2356 110) 112),Z3684⟩,⟨Z626,(R u127 (R u95 Z1583 95) 127),Z2690,Z3880⟩,⟨Z922,Z1868,(R (R Z2935 u59 59) u61 61),Z3964⟩,⟨(R u82 Z1120 82),Z2070,Z3325,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4093,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1222,Z2117,Z3489⟩,⟨Z512,Z1403,(R u112 (R u110 Z2476 110) 112),Z3771⟩,⟨(R Z695 u46 46),(R u34 (R u1 Z1666 1) 34),(R (R Z2752 u119 119) u125 125),Z3910⟩,⟨(R u18 Z974 18),(R u34 Z1912 34),Z2997,(R Z3987 u32 32)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4119,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1251,Z2185,Z3560⟩,⟨Z546,Z1444,Z2598,Z3813⟩,⟨(R u112 Z807 112),Z1780,Z2793,Z3929⟩,⟨Z1027,(R (R Z2007 u71 71) u119 119),(R Z3096 u59 59),Z4022⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4154,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u18 Z1299 18),Z2243,Z3632⟩,⟨Z575,Z1508,Z2653,Z3859⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128),Z3950⟩,⟨Z1076,Z2047,(R u110 Z3220 110),Z4044⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1363 u31 31) u59 59),(R u110 Z2361 110),Z3716⟩,⟨Z631,(R u127 (R u95 Z1592 95) 127),(R Z2696 u114 114),Z3884⟩,⟨Z935,Z1877,(R (R Z2960 u123 123) u125 125),Z3969⟩,⟨(R u7 Z1135 7),Z2080,Z3333,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4071 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u95 Z1160 95),Z2093,Z3432⟩,⟨(R u65 Z434 65),Z1369,(R u112 (R u110 Z2368 110) 112),Z3725⟩,⟨Z651,(R u127 (R u95 Z1599 95) 127),(R (R Z2721 u55 55) u61 61),Z3897⟩,⟨Z950,Z1892,Z2968,Z3976⟩⟩,⟨⟨⟨Z172,Z4104,Z172,Z172⟩,Z1227,(R u110 (R u98 Z2148 98) 110),Z3505⟩,⟨Z522,Z1427,Z2512,Z3789⟩,⟨(R u7 Z729 7),(R u98 Z1736 98),Z2762,Z3916⟩,⟨(R u82 Z997 82),(R u110 (R u98 Z1942 98) 110),Z3010,Z4006⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4125,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1271,Z2211,Z3578⟩,⟨Z556,(R (R Z1469 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨(R u112 Z816 112),Z1791,(R Z2805 u114 114),Z3937⟩,⟨Z1043,Z2014,(R (R Z3121 u108 108) u123 123),Z4029⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4160,(R u7 Z319 7),(R u7 Z319 7)⟩,(R u82 Z1322 82),(R (R Z2299 u46 46) u61 61),Z3651⟩,⟨(R Z615 u108 108),(R Z1521 u32 32),Z2665,Z3868⟩,⟨(R u82 Z902 82),(R u98 Z1841 98),Z2912,Z3957⟩,⟨(R u18 Z1094 18),(R u112 Z2055 112),(R u63 Z3265 63),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4076 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1186,Z2102,Z3462⟩,⟨(R u65 Z447 65),Z1375,(R u110 Z2380 110),Z3738⟩,⟨Z663,(R u95 Z1637 95),Z2732,Z3901⟩,⟨Z962,(R Z1899 u97 97),Z2977,Z3980⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4110,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1235,(R u110 (R u98 Z2161 98) 110),Z3525⟩,⟨Z529,Z1433,(R (R Z2538 u97 97) u114 114),Z3795⟩,⟨(R (R Z772 u71 71) u111 111),Z1752,Z2779,Z3920⟩,⟨(R u82 Z1008 82),Z1958,Z3071,Z4014⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4130,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1282,(R (R Z2220 u108 108) u123 123),Z3589⟩,⟨Z560,(R u95 Z1475 95),(R (R Z2642 u119 119) u123 123),Z3837⟩,⟨(R u112 Z822 112),(R Z1796 u97 97),Z2875,Z3941⟩,⟨Z1058,Z2040,Z3188,Z4033⟩⟩,⟨⟨⟨(R u7 Z361 7),Z4164,(R u7 Z361 7),(R u7 Z361 7)⟩,(R u82 Z1331 82),(R u110 Z2311 110),Z3680⟩,⟨Z621,Z1540,Z2680,Z3876⟩,⟨(R u82 Z910 82),Z1855,Z2932,Z3961⟩,⟨(R u82 Z1108 82),Z2064,Z3318,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4081,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1212,(R Z2112 u97 97),Z3467⟩,⟨Z498,(R Z1391 u123 123),(R u63 Z2399 63),Z3763⟩,⟨Z668,Z1649,(R Z2749 u119 119),Z3906⟩,⟨Z970,Z1905,Z2992,Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4114,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1245,Z2177,Z3539⟩,⟨Z539,Z1439,(R u34 (R u18 Z2560 18) 34),Z3803⟩,⟨Z782,Z1777,Z2787,(R Z3925 u32 32)⟩,⟨(R u82 Z1012 82),Z1985,(R Z3092 u59 59),Z4018⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4145,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u18 Z1293 18),Z2231,Z3604⟩,⟨Z569,Z1500,(R (R Z2646 u119 119) u123 123),Z3849⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1810 34),(R Z2884 u55 55),(R Z3946 u32 32)⟩,⟨Z1069,Z2044,(R (R Z3200 u46 46) u61 61),Z4038⟩⟩,⟨⟨(R Z402 u71 71),Z1341,(R u112 (R u110 Z2357 110) 112),Z3686⟩,⟨Z627,(R u127 (R u95 Z1586 95) 127),Z2691,Z3881⟩,⟨Z924,Z1872,(R (R Z2938 u59 59) u61 61),Z3965⟩,⟨(R u82 Z1121 82),Z2074,Z3327,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4095,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1223,(R u34 Z2119 34),Z3491⟩,⟨Z513,Z1404,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z3773⟩,⟨(R u110 Z716 110),(R u34 (R u1 Z1668 1) 34),Z2753,Z3912⟩,⟨(R u18 Z981 18),(R u34 Z1917 34),Z2998,(R Z3988 u32 32)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4120,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1259,(R Z2191 u59 59),Z3572⟩,⟨Z547,Z1447,Z2604,Z3817⟩,⟨(R u112 Z810 112),Z1781,Z2794,Z3930⟩,⟨Z1032,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3112,Z4023⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4156,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u18 Z1303 18),(R Z2249 u48 48),Z3635⟩,⟨Z590,Z1509,Z2654,Z3860⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),(R (R Z2907 u119 119) u128 128),Z3951⟩,⟨(R u18 Z1081 18),(R u112 Z2051 112),(R u110 Z3223 110),Z4045⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1364 u31 31) u59 59),(R u110 Z2362 110),Z3718⟩,⟨Z632,(R u127 (R u95 Z1594 95) 127),(R Z2697 u114 114),Z3885⟩,⟨Z936,Z1880,(R (R Z2961 u123 123) u125 125),Z3970⟩,⟨(R u7 Z1141 7),Z2083,Z3335,(R Z4065 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4073 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u95 Z1166 95),Z2094,Z3456⟩,⟨(R u65 Z441 65),Z1370,(R u112 (R u110 Z2369 110) 112),Z3733⟩,⟨Z653,(R u95 Z1600 95),(R (R Z2722 u55 55) u61 61),Z3898⟩,⟨Z952,Z1893,Z2969,Z3977⟩⟩,⟨⟨⟨Z185,Z4106,Z185,Z185⟩,Z1228,(R u98 Z2151 98),Z3508⟩,⟨Z524,Z1429,Z2513,Z3791⟩,⟨(R u7 Z735 7),(R u98 Z1739 98),Z2767,Z3917⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),(R Z3015 u114 114),Z4007⟩⟩,⟨⟨⟨Z262,Z4127,Z262,Z262⟩,Z1274,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3579⟩,⟨Z557,(R (R Z1470 u31 31) u61 61),Z2623,Z3832⟩,⟨(R u112 Z818 112),Z1792,Z2859,Z3938⟩,⟨Z1046,Z2017,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4030⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4161,(R u7 Z320 7),(R u7 Z320 7)⟩,(R u82 Z1323 82),(R (R Z2300 u46 46) u61 61),Z3661⟩,⟨(R Z616 u108 108),Z1533,Z2673,Z3873⟩,⟨(R u82 Z903 82),(R Z1850 u108 108),Z2920,Z3958⟩,⟨Z1100,Z2056,(R u63 Z3266 63),(R Z4050 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4077 u32 32),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1189,Z2103,Z3463⟩,⟨(R u65 Z449 65),(R u95 Z1378 95),(R u63 Z2394 63),Z3739⟩,⟨Z664,(R u95 Z1638 95),Z2736,Z3902⟩,⟨Z963,(R Z1900 u97 97),Z2978,Z3981⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4111,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1236,Z2170,Z3531⟩,⟨Z530,Z1436,(R (R Z2539 u97 97) u114 114),Z3799⟩,⟨Z777,Z1763,Z2781,Z3922⟩,⟨(R u82 Z1009 82),(R u7 Z1965 7),Z3085,Z4015⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4131,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1285,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3591⟩,⟨Z562,Z1481,(R Z2643 u119 119),Z3840⟩,⟨(R u112 Z823 112),Z1799,(R Z2880 u55 55),Z3943⟩,⟨Z1059,Z2041,Z3195,Z4034⟩⟩,⟨⟨⟨(R u7 Z362 7),Z4165,(R u7 Z362 7),(R u7 Z362 7)⟩,(R u82 Z1332 82),Z2320,Z3682⟩,⟨Z622,Z1541,Z2681,Z3877⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1866,(R (R Z2933 u59 59) u61 61),Z3962⟩,⟨(R u82 Z1109 82),Z2065,Z3319,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4083,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1215,(R Z2114 u97 97),Z3470⟩,⟨(R Z509 u66 66),Z1394,(R u63 Z2401 63),Z3765⟩,⟨Z670,(R Z1658 u128 128),(R (R Z2750 u119 119) u125 125),Z3907⟩,⟨(R u18 Z971 18),(R u34 Z1906 34),Z2994,Z3985⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4116,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1247,Z2179,Z3540⟩,⟨Z542,Z1440,(R u34 (R u18 Z2561 18) 34),Z3806⟩,⟨Z788,Z1778,Z2788,Z3926⟩,⟨Z1023,(R (R Z2005 u111 111) u119 119),(R Z3093 u59 59),(R Z4019 u32 32)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4147,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u18 Z1296 18),Z2233,Z3613⟩,⟨Z571,Z1506,Z2647,Z3854⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),Z2897,Z3947⟩,⟨Z1070,(R u112 Z2045 112),(R (R Z3201 u46 46) u61 61),Z4039⟩⟩,⟨⟨(R Z404 u71 71),Z1349,(R u112 (R u110 Z2358 110) 112),Z3704⟩,⟨Z628,(R u127 (R u95 Z1588 95) 127),Z2692,Z3882⟩,⟨Z926,Z1874,Z2946,(R Z3966 u32 32)⟩,⟨Z1129,Z2076,Z3328,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4099,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1224,(R u34 Z2125 34),Z3495⟩,⟨Z517,(R Z1415 u32 32),Z2488,Z3774⟩,⟨Z718,(R u34 (R u1 Z1669 1) 34),Z2755,Z3913⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),Z3001,Z3993⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4121,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1260,(R Z2193 u59 59),Z3574⟩,⟨Z548,Z1453,(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨(R u112 Z812 112),Z1782,Z2795,Z3934⟩,⟨Z1037,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4024⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4157,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u18 Z1306 18),Z2276,Z3639⟩,⟨Z597,Z1510,Z2655,Z3861⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1829 98),(R (R Z2909 u119 119) u128 128),Z3953⟩,⟨(R u18 Z1082 18),(R u112 Z2052 112),(R (R Z3225 u125 125) u128 128),Z4046⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1366 u31 31) u59 59),(R u110 Z2363 110),Z3719⟩,⟨Z634,(R u127 (R u95 Z1595 95) 127),(R Z2699 u114 114),Z3886⟩,⟨Z937,Z1881,(R (R Z2964 u123 123) u125 125),Z3971⟩,⟨(R (R Z1151 u31 31) u55 55),Z2086,Z3337,(R Z4067 u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
