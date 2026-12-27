import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2546772 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131953878499386) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288719403) (lf 63228026216531) (lf 3162371)) (node (node (lf 10134659219) (lf 136355683172466) (lf 10134659219) (lf 10134659219)) (lf 16443187381) (lf 121510733439131) (lf 3547567)) (node (lf 1286173) (lf 106115557187765) (lf 1876195) (lf 3506557)) (node (lf 1466531) (lf 7047159881) (lf 1666395641519816786) (lf 15369224222))) (node (node (node (lf 1630343) (lf 14630469699) (lf 1630343) (lf 1630343)) (lf 62126769446929) (lf 7852466261) (lf 3424537)) (node (lf 1237015) (lf 35737953558569) (lf 68725718605901) (lf 3490135)) (node (lf 1288047087694594070) (lf 7084401006900703232156) (lf 108807456308923179341512744) (lf 9664512016)) (node (lf 56628540203047) (lf 14698520779) (lf 112434676543674628493180980) (lf 14630469667))) (node (node (node (lf 11476885643) (lf 123159932829786) (lf 11476885643) (lf 11476885643)) (lf 7084346957107568115856) (lf 1540279456911376406) (lf 3309861)) (node (lf 84628054252200188107210760) (lf 136902151184565) (lf 139103322218709) (lf 3309923)) (node (lf 35736342749201) (lf 106115288670369) (lf 16980517101) (lf 1875992)) (node (lf 12416589993) (lf 15906480331) (lf 1990871) (lf 11677491246))) (node (node (node (lf 1302667) (lf 1876070) (lf 1302667) (lf 1302667)) (lf 6863008549520194945170) (lf 123709622509781) (lf 3506487)) (node (lf 120407194837147) (lf 103366643761306) (lf 1585320401323032608) (lf 3506547)) (node (lf 106113677910161) (lf 1876173) (lf 7584194641) (lf 10469818396)) (node (lf 4094009387) (lf 15101206729) (lf 1121530463204868280) (lf 123157516910646)))) (node (node (node (node (lf 1204363) (lf 12885450816) (lf 1204363) (lf 1204363)) (lf 97318524510375) (lf 133605361361107) (lf 3293443)) (node (lf 12013723795) (lf 31339772796967) (lf 990912328639266970) (lf 3293509)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 7047274595) (lf 85771570872336)) (node (lf 1482915) (lf 14564270279) (lf 16443662563) (lf 136350046027806))) (node (node (node (lf 40134926016521) (lf 16241279043) (lf 40134926016521) (lf 40134926016521)) (lf 106114751783081) (lf 14832804051) (lf 3490077)) (node (lf 47832447000599) (lf 66524279136281) (lf 68725987057741) (lf 3440987)) (node (lf 157232310509590) (lf 9298010295745849426076) (lf 1117024664621449384) (lf 138548129792016)) (node (lf 100617059360903) (lf 14698504331) (lf 139104664576181) (lf 835619))) (node (node (node (lf 24740957921293) (lf 131956025983066) (lf 24740957921293) (lf 24740957921293)) (lf 32439284424723) (lf 14430134471) (lf 3457321)) (node (lf 50029725442067) (lf 1116998273120780456) (lf 139103322218653) (lf 3309929)) (node (lf 35736342732825) (lf 106115489988768) (lf 16980484269) (lf 16643981336)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 2039929) (lf 11677769774))) (node (node (node (lf 1433735) (lf 16242221170) (lf 1433735) (lf 1433735)) (lf 4094074931) (lf 136903762043081) (lf 3359035)) (node (lf 120407060603019) (lf 35738222026805) (lf 123709890896033) (lf 3375481)) (node (lf 123705863938193) (lf 56630687883271) (lf 7583965233) (lf 138548935098396)) (node (lf 7315267629) (lf 16174948497) (lf 1711436585663037500) (lf 131953610063926)))) (node (node (node (node (lf 1105927) (lf 12885729344) (lf 1105927) (lf 1105927)) (lf 96768768688294) (lf 133605361344659) (lf 3482023)) (node (lf 14161436819) (lf 1396146124410372118) (lf 120410617757850) (lf 3342663)) (node (lf 121508719730829) (lf 139100906021021) (lf 7047274535) (lf 100065222246416)) (node (lf 1482925) (lf 15638077641) (lf 16309313747) (lf 12214255651))) (node (node (node (lf 2885902347) (lf 123159664394326) (lf 2885902347) (lf 2885902347)) (lf 132503030849681) (lf 14564368533) (lf 3440927)) (node (lf 47830836371463) (lf 66524816023593) (lf 123709890977997) (lf 3318163)) (node (lf 1318945) (lf 11806208974138999439392) (lf 15906463915) (lf 11677319192)) (node (lf 3825606697) (lf 5167996941) (lf 139104664330421) (lf 16241279011))) (node (node (node (lf 11745239179) (lf 15033213024) (lf 11745239179) (lf 11745239179)) (lf 102816619602099) (lf 53332287348809) (lf 3211569)) (node (lf 32437673615371) (lf 1414163272303001626) (lf 8265136760400524181660) (lf 3342701)) (node (lf 53330676293661) (lf 680003) (lf 132507057627309) (lf 95667980976156)) (node (lf 11745468587) (lf 1663175) (lf 1693419988130136120) (lf 133052584837166))) (node (node (node (lf 10035389090458612408328) (lf 16913309820) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 7852204085) (lf 1117012018962530504) (lf 3522875)) (node (lf 102815008776331) (lf 33539064504349) (lf 123709823778976) (lf 3506553)) (node (lf 1008894837821505680) (lf 117661167575174) (lf 132506789224625) (lf 100066161770526)) (node (lf 11879686315) (lf 132506252353737) (lf 139104664527037) (lf 105565599039546)))) (node (node (node (node (lf 4765048839) (lf 133053792796736) (lf 4765048839) (lf 4765048839)) (lf 35737416622097) (lf 1744981) (lf 3457297)) (node (lf 10182981059645553156114) (lf 828762948696850582) (lf 68725987057755) (lf 3293523)) (node (lf 8117414157133615939724) (lf 139101174472877) (lf 1908841) (lf 117657408552976)) (node (lf 1368103) (lf 1663051) (lf 68727597867123) (lf 12885426211))) (node (node (node (lf 10403029131) (lf 131955757547606) (lf 10403029131) (lf 10403029131)) (lf 106114751733905) (lf 9003002018649834406036) (lf 3178789)) (node (lf 100615985488007) (lf 94300641436780481642561560) (lf 121510733455517) (lf 3490145)) (node (lf 53328528793629) (lf 1441187618644951072) (lf 15839346858) (lf 548888)) (node (lf 89464347826477860678582280) (lf 6241755149) (lf 9298276040562678857908) (lf 16912769148))) (node (node (node (lf 11745353873) (lf 133055940280416) (lf 11745353873) (lf 11745353873)) (lf 133602810945683) (lf 66526963769429) (lf 3309875)) (node (lf 50031738707979) (lf 102816351084699) (lf 9298167940976408625308) (lf 3482023)) (node (lf 53330676293649) (lf 1679561) (lf 843823) (lf 117658213859356)) (node (lf 11745452171) (lf 53331750363153) (lf 16712114361) (lf 105565330604086))) (node (node (node (lf 3422724115) (lf 16912449638) (lf 3422724115) (lf 3422724115)) (lf 12685058227) (lf 1558296054712647706) (lf 3440961)) (node (lf 120409073868939) (lf 68723570860061) (lf 827491) (lf 3375485)) (node (lf 417827) (lf 7047028807) (lf 132506722107568) (lf 117658348077086)) (node (lf 15906250925) (lf 8855446076609772716176) (lf 139104597409980) (lf 123157785346106))))) (node (node (node (node (node (lf 1138823) (lf 133053390143546) (lf 1138823) (lf 1138823)) (lf 3288719399) (lf 50033618214931) (lf 3187075)) (node (node (lf 10403094675) (lf 138554706460786) (lf 10403094675) (lf 10403094675)) (lf 16443220149) (lf 121510733373595) (lf 3178821)) (node (lf 33537319477275) (lf 106115557187757) (lf 1908965) (lf 3539325)) (node (lf 1859747) (lf 5973286921) (lf 1666395641519816754) (lf 10604036126))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (lf 91882494582086001678942224) (lf 5973385237) (lf 3522841)) (node (lf 17044108140551) (lf 35737953558553) (lf 51133398229021) (lf 3539287)) (node (lf 1288047087694594070) (lf 9298023808194401697964) (lf 136905372803273) (lf 131951059927056)) (node (lf 56628540137479) (lf 1794251) (lf 112434676557187076642734132) (lf 14631067738))) (node (node (node (lf 13624369291) (lf 14630559834) (lf 13624369291) (lf 13624369291)) (lf 8855234388183685070992) (lf 1540278906820018198) (lf 3326245)) (node (lf 1269787) (lf 136902151184553) (lf 123709890928797) (lf 3342691)) (node (lf 53328528793617) (lf 869298094524989600) (lf 16175177933) (lf 835608)) (node (lf 15637815465) (lf 14832771277) (lf 1990839) (lf 117659421818926))) (node (node (node (lf 1433739) (lf 16107044965) (lf 1433739) (lf 1433739)) (lf 8929043885775664726162) (lf 136903762043093) (lf 3522871)) (node (lf 102814874558611) (lf 846779546229620890) (lf 1585320401054597152) (lf 3539315)) (node (lf 123705863954577) (lf 1876181) (lf 7584194609) (lf 131951865233436)) (node (lf 3020251149) (lf 16174948553) (lf 2072701) (lf 12214640694)))) (node (node (node (node (lf 1335435) (lf 117660629778496) (lf 1335435) (lf 1335435)) (lf 11879702699) (lf 120410819158163) (lf 3326211)) (node (lf 14161207443) (lf 1396146674501828646) (lf 120960977617050) (lf 3342661)) (node (lf 103914654638235) (lf 139100906021045) (lf 57731273482311) (lf 86871082516496)) (node (lf 1417385) (lf 15638012103) (lf 16443662547) (lf 138549069316126))) (node (node (node (lf 109960827576454) (lf 16643981379) (lf 109960827576454) (lf 109960827576454)) (lf 132503030849705) (lf 16443416787) (lf 3522845)) (node (lf 30238650327059) (lf 35737953542169) (lf 68725987057693) (lf 3490139)) (node (lf 157232243359766) (lf 9298023808193998979228) (lf 1117020815994978472) (lf 10469212184)) (node (lf 783718705347707014) (lf 5436448843) (lf 134706483601589) (lf 1335398))) (node (node (node (lf 42333143965709) (lf 133055537627226) (lf 42333143965709) (lf 42333143965709)) (lf 63225878470707) (lf 972895731106496662) (lf 3244331)) (node (lf 50031738724379) (lf 1531963) (lf 139103053717661) (lf 3342697)) (node (lf 53328528777241) (lf 106115221553312) (lf 15906480301) (lf 16912449560)) (node (lf 1400875) (lf 14832738445) (lf 66528305946681) (lf 15369355310))) (node (node (node (lf 1433759) (lf 16643981413) (lf 1433759) (lf 1433759)) (lf 3557187605) (lf 136904298930389) (lf 3391803)) (node (lf 120409073885339) (lf 35738222026797) (lf 123709622460577) (lf 3408249)) (node (lf 123708011454621) (lf 12027736542807803314182) (lf 132507057856721) (lf 10603487262)) (node (lf 4094009357) (lf 132506252353741) (lf 1711436585662906428) (lf 133053121708086)))) (node (node (node (node (lf 2617319431) (lf 15369502784) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 981902380739747986) (lf 3514795)) (node (lf 1220629) (lf 101717107957911) (lf 1810525) (lf 3162443)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 57731273252903) (lf 102264245534736)) (node (lf 1876141) (lf 15638143177) (lf 16309313715) (lf 12215148598))) (node (node (node (lf 5033385995) (lf 14362124374) (lf 5033385995) (lf 5033385995)) (lf 106114751766673) (lf 16443482325) (lf 3473695)) (node (lf 47832447049751) (lf 66524816023577) (lf 139103322218715) (lf 3375457)) (node (lf 18144022470681) (lf 1441187618913452080) (lf 15235375275) (lf 12214255640)) (node (lf 7046832169) (lf 7315529805) (lf 9298276040563618513076) (lf 16241680498))) (node (node (node (lf 1187979) (lf 15369764960) (lf 1187979) (lf 1187979)) (lf 100617462112403) (lf 66526963769431) (lf 3162419)) (node (lf 50029859659787) (lf 1414163272302936090) (lf 9298167940976811344028) (lf 3211631)) (node (lf 35736342700049) (lf 811075) (lf 9298240007367613317292) (lf 100066027552796)) (node (lf 12550774955) (lf 13960298694) (lf 1693419987324829752) (lf 136351119769646))) (node (node (node (lf 11879587985) (lf 16107044966) (lf 11879587985) (lf 11879587985)) (lf 7852236853) (lf 1117015867454570696) (lf 3350935)) (node (lf 120407194820747) (lf 68723570860085) (lf 123709555343520) (lf 3539321)) (node (lf 1008911880453062800) (lf 1646665) (lf 132506990739664) (lf 102265185058846)) (node (lf 12684992683) (lf 123709085524113) (lf 139104664395965) (lf 12482797626)))) (node (node (node (node (lf 1122439) (lf 136352327729216) (lf 1122439) (lf 1122439)) (lf 62126769446959) (lf 5973385299) (lf 3178773)) (node (lf 99516339626131) (lf 1515577) (lf 53332555816989) (lf 3359063)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 66528037642343) (lf 119856431841296)) (node (lf 30239724216359) (lf 1486229663507824650) (lf 68727597867093) (lf 12886237248))) (node (node (node (lf 1269899) (lf 133055269191766) (lf 1269899) (lf 1269899)) (lf 132504104607913) (lf 1761367) (lf 3195173)) (node (lf 963870385950048390) (lf 106115288719541) (lf 139103053766861) (lf 3514795)) (node (lf 18144022437905) (lf 106115557171377) (lf 15168258218) (lf 14362001432)) (node (lf 11879653543) (lf 7315496973) (lf 2040051) (lf 100067235512366))) (node (node (node (lf 1302673) (lf 136354475212896) (lf 1302673) (lf 1302673)) (lf 102816619585683) (lf 66526426865689) (lf 3359031)) (node (lf 87421711769747) (lf 846779546229620890) (lf 1843297) (lf 3359091)) (node (lf 88521357631633) (lf 1745097) (lf 201218144911406) (lf 119857237147676)) (node (lf 12550758539) (lf 62128917192721) (lf 16712016089) (lf 12214362166))) (node (node (node (lf 1812127763) (lf 133057014022256) (lf 1812127763) (lf 1812127763)) (lf 16443154611) (lf 1558296054712582170) (lf 3473729)) (node (lf 6862900449933387776138) (lf 68723839311925) (lf 860261) (lf 3391869)) (node (lf 811043) (lf 5973352521) (lf 1085497268139327664) (lf 119857371365406)) (node (lf 12684992653) (lf 1728595) (lf 139104597278908) (lf 12483076154))))) (node (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 3154468903) (lf 102158438002440724053245970) (lf 3260675)) (node (node (lf 12013707411) (lf 138555109113976) (lf 12013707411) (lf 12013707411)) (lf 9002857885867424759956) (lf 120410684874907) (lf 3227973)) (node (lf 85837127537679366701088780) (lf 106115557187741) (lf 1941733) (lf 3383707)) (node (lf 10773348927599370633250) (lf 7047028745) (lf 1666395641519685682) (lf 131951999451166))) (node (node (node (lf 22541666230281) (lf 835651) (lf 22541666230281) (lf 22541666230281)) (lf 106114751783085) (lf 7852433429) (lf 3375389)) (node (lf 30238650343447) (lf 66524816023607) (lf 68725718605853) (lf 3359067)) (node (lf 1288047087694594070) (lf 9298023808194401697948) (lf 136905372803241) (lf 133050571571216)) (node (lf 88859811084653856798556166) (lf 14698504331) (lf 139104933028083) (lf 15033172003))) (node (node (node (lf 13624500363) (lf 15369715802) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 14564384979) (lf 3162407)) (node (lf 32437673631771) (lf 1116998273120780468) (lf 139103322218701) (lf 3178857)) (node (lf 53330676293663) (lf 106115490054320) (lf 16175177901) (lf 16107044888)) (node (lf 15637881001) (lf 15906513101) (lf 1761463) (lf 119858445107246))) (node (node (node (lf 11745353863) (lf 16108003440) (lf 11745353863) (lf 11745353863)) (lf 8929061900174174208146) (lf 123709622509769) (lf 3211577)) (node (lf 120407060603027) (lf 102816283967642) (lf 123709890961617) (lf 3309941)) (node (lf 123708011454623) (lf 125358554317000) (lf 7584161873) (lf 133051376877596)) (node (lf 7315234859) (lf 16175079633) (lf 68727329235005) (lf 15369420854)))) (node (node (node (node (lf 1335443) (lf 119859653066816) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 133605361377491) (lf 3350935)) (node (lf 12013756563) (lf 1396146674501828630) (lf 120960977551514) (lf 3162439)) (node (lf 121506840682651) (lf 103916399599773) (lf 57731273482279) (lf 10939924496)) (node (lf 1482921) (lf 13490512009) (lf 16443662515) (lf 11677319203))) (node (node (node (lf 109962438189190) (lf 16912449603) (lf 109962438189190) (lf 109962438189190)) (lf 106114751783057) (lf 14832836821) (lf 3359007)) (node (lf 47830836371475) (lf 66524816023605) (lf 105180088500219139439820828) (lf 3539291)) (node (lf 10805829787) (lf 1581121) (lf 15906660555) (lf 10603446296)) (node (lf 819747502366670982) (lf 6241755211) (lf 139104933028053) (lf 16107044899))) (node (node (node (lf 918828891648401546) (lf 136354072559706) (lf 918828891648401546) (lf 918828891648401546)) (lf 92487031301390908245950482) (lf 1777753) (lf 3326251)) (node (lf 32437673615379) (lf 33539064487963) (lf 139103053652125) (lf 3244397)) (node (lf 35736342732817) (lf 581699) (lf 139104396091597) (lf 86871887822876)) (node (lf 10994466657705893576714) (lf 14027415751) (lf 1693419988130267224) (lf 11677777966))) (node (node (node (lf 783713206245867654) (lf 16644874360) (lf 783713206245867654) (lf 783713206245867654)) (lf 7852171315) (lf 136904298930377) (lf 3440955)) (node (lf 102815008776339) (lf 35738222026781) (lf 123709823844560) (lf 3424633)) (node (lf 123708011454609) (lf 14430052551) (lf 132507057856689) (lf 10940039198)) (node (lf 7315365933) (lf 123709085556881) (lf 1711436585126035516) (lf 136351656640566)))) (node (node (node (node (lf 4764803079) (lf 12885737536) (lf 4764803079) (lf 4764803079)) (lf 35737416622125) (lf 1089988771796639890) (lf 3547567)) (node (lf 15944596496403) (lf 12416639155) (lf 53332555817045) (lf 3342667)) (node (lf 8117288054694580748428) (lf 139101174472885) (lf 6913024071) (lf 105562780467216)) (node (lf 1876149) (lf 14564270217) (lf 1099011914909499570) (lf 12482723875))) (node (node (node (lf 5033517067) (lf 15369683030) (lf 5033517067) (lf 5033517067)) (lf 132504104607917) (lf 14832803989) (lf 3490079)) (node (lf 100615985488019) (lf 66524279021593) (lf 123709890977949) (lf 3408225)) (node (lf 18144022470673) (lf 1441187618913452064) (lf 15839543498) (lf 12482723864)) (node (lf 3825541129) (lf 5436448781) (lf 9150688575524852891828) (lf 16643981347))) (node (node (node (lf 10671497351) (lf 15033221216) (lf 10671497351) (lf 10671497351)) (lf 102816485367955) (lf 53332287348761) (lf 3195187)) (node (lf 50031738740763) (lf 1414162721943142426) (lf 9298167940976811278492) (lf 3285391)) (node (lf 53328528744465) (lf 630857) (lf 925799) (lf 102265050841116)) (node (lf 102816082649227) (lf 1712209) (lf 16712114409) (lf 138550143057966))) (node (node (node (lf 7674638256168252833928) (lf 16241279078) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7852171285) (lf 1794139) (lf 3375425)) (node (lf 120409073901723) (lf 33539064438813) (lf 13060754226330580041762) (lf 3187075)) (node (lf 319523) (lf 5436416071) (lf 132506990739632) (lf 105563719991326)) (node (lf 15906218155) (lf 132505178546321) (lf 139104127525053) (lf 117660227125306)))) (node (node (node (node (lf 1237127) (lf 138551351017536) (lf 1237127) (lf 1237127)) (lf 62125695688721) (lf 5704933397) (lf 3277077)) (node (lf 117108525670547) (lf 35737953558581) (lf 68725718605909) (lf 3408215)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 66527500755017) (lf 123154966773776)) (node (lf 56628540153895) (lf 14698520779) (lf 68727597867061) (lf 14362001443))) (node (node (node (lf 1400971) (lf 136353804124246) (lf 1400971) (lf 1400971)) (lf 132503030800529) (lf 1540279456911474758) (lf 3227941)) (node (lf 48932092846103) (lf 106115288719529) (lf 121510733389981) (lf 3539297)) (node (lf 35736342749209) (lf 106115557171361) (lf 1941613) (lf 14630469656)) (node (lf 12416524455) (lf 14027432139) (lf 2040023) (lf 102266258800686))) (node (node (node (lf 1433745) (lf 138553498501216) (lf 1433745) (lf 1433745)) (lf 133603213631667) (lf 66526963769417) (lf 3408183)) (node (lf 87421711769739) (lf 103366643826858) (lf 1585320401323098192) (lf 3391859)) (node (lf 106113677910173) (lf 1876169) (lf 1974385) (lf 123155772080156)) (node (lf 6862972516324592599178) (lf 15101206733) (lf 16712016057) (lf 117659958689846))) (node (node (node (lf 3422773267) (lf 136355548954736) (lf 3422773267) (lf 3422773267)) (lf 12685090997) (lf 1558295504352788506) (lf 3506497)) (node (lf 8043492070650799079562) (lf 68723839311917) (lf 893029) (lf 3416479)) (node (lf 1368227) (lf 7047094345) (lf 1990771) (lf 123155906297886)) (node (lf 15906349229) (lf 50033618231379) (lf 139104060407996) (lf 15369453626))))) (node (node (node (node (node (lf 1335431) (lf 138550948364346) (lf 1335431) (lf 1335431)) (lf 1360113478899417126) (lf 120410953392339) (lf 3285391)) (node (lf 10403111059) (lf 1499191) (lf 120960977617098) (lf 3260741)) (node (lf 85837127663781805736280084) (lf 139101174472891) (lf 2007269) (lf 9663873040)) (node (lf 1417379) (lf 14027399367) (lf 1666395090623021106) (lf 133051511095326))) (node (node (node (lf 40133852274697) (lf 16107044931) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849709) (lf 14564368595) (lf 3391773)) (node (lf 47830836387863) (lf 66524279136297) (lf 68725987057749) (lf 3391835)) (node (lf 157232310509594) (lf 9298023808194401632412) (lf 132506789159081) (lf 136349106503696)) (node (lf 100617059377319) (lf 1663115) (lf 139104664576213) (lf 15033720928))) (node (node (node (lf 15944059559947) (lf 14630568026) (lf 15944059559947) (lf 15944059559947)) (lf 32439284441139) (lf 14564384967) (lf 3326247)) (node (lf 50029859676187) (lf 1116994424628740264) (lf 123709890863261) (lf 3211625)) (node (lf 18143888220177) (lf 106115490054304) (lf 16980484301) (lf 16241279000)) (node (lf 15637749897) (lf 14027432077) (lf 136355683942582) (lf 123156980039726))) (node (node (node (lf 1302663) (lf 16241279077) (lf 1302663) (lf 1302663)) (lf 1482805) (lf 136904298930391) (lf 3326265)) (node (lf 102814874558603) (lf 1548349) (lf 123709890961569) (lf 3252619)) (node (lf 106113677893777) (lf 1630279) (lf 7584161841) (lf 136349911810076)) (node (lf 3288702989) (lf 15101206673) (lf 1711436585663037532) (lf 12214648886)))) (node (node (node (node (lf 89070240874630) (lf 123158187999296) (lf 89070240874630) (lf 89070240874630)) (lf 11745452199) (lf 120410953375891) (lf 3449251)) (node (lf 14161240211) (lf 1396146674501730326) (lf 990912328639266970) (lf 3293511)) (node (lf 121508719763613) (lf 139100906021037) (lf 7047274567) (lf 95667175669776)) (node (lf 1876137) (lf 14564335817) (lf 134706483716307) (lf 11678277678))) (node (node (node (lf 2885787659) (lf 119861129461846) (lf 2885787659) (lf 2885787659)) (lf 132504104607919) (lf 16443449557) (lf 3408159)) (node (lf 30238650327047) (lf 35737953443865) (lf 123709890978005) (lf 3244381)) (node (lf 87971601793174) (lf 35738222010417) (lf 15906660523) (lf 1335320)) (node (lf 1384489) (lf 7315497035) (lf 139104933028021) (lf 16107462768))) (node (node (node (lf 10671497355) (lf 138553095848026) (lf 10671497355) (lf 10671497355)) (lf 92487031319405306755432466) (lf 53332287348821) (lf 3457327)) (node (lf 50029859659795) (lf 1414163272303001642) (lf 9298167940976811344076) (lf 3309933)) (node (lf 53328528777233) (lf 614467) (lf 139104396091565) (lf 10940022812)) (node (lf 102816082665643) (lf 1712331) (lf 1693419988130267192) (lf 131953073193006))) (node (node (node (lf 10035389090458612408332) (lf 16912449637) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 3825639445) (lf 1008925627905638600) (lf 3506491)) (node (lf 120407194820755) (lf 68723839311931) (lf 123709823844512) (lf 3449251)) (node (lf 864779649745649808) (lf 13490512007) (lf 132507057660081) (lf 95668115193886)) (node (lf 7315234829) (lf 132505178579089) (lf 139104664527069) (lf 138550679928886)))) (node (node (node (node (lf 4764917767) (lf 131954281152576) (lf 4764917767) (lf 4764917767)) (lf 35737416622121) (lf 1089990970819895442) (lf 3383707)) (node (lf 46731190542357) (lf 100617327796375) (lf 53332555817037) (lf 3162451)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 6912794663) (lf 9664225296)) (node (lf 1026919682631073954) (lf 15638012041) (lf 2007157) (lf 12483584058))) (node (node (node (lf 1155211) (lf 14362132566) (lf 1155211) (lf 1155211)) (lf 132503030833297) (lf 16443416725) (lf 3522847)) (node (lf 118208171532435) (lf 94300641405253634983526424) (lf 139103053766869) (lf 3440993)) (node (lf 35736342749213) (lf 1441187618913386528) (lf 15839543466) (lf 12885426200)) (node (lf 7046766601) (lf 7315628109) (lf 9298262528114529304756) (lf 16644333688))) (node (node (node (lf 1187975) (lf 131956428636256) (lf 1187975) (lf 1187975)) (lf 133603213615283) (lf 66526426882073) (lf 3277107)) (node (lf 50031738707987) (lf 103916399583387) (lf 9298154428528259072156) (lf 3309935)) (node (lf 53330676293657) (lf 11953940565911115726914) (lf 925743) (lf 105563585773596)) (node (lf 12550791339) (lf 53331750395921) (lf 16712114393) (lf 102266795671606))) (node (node (node (lf 1204243) (lf 16643981414) (lf 1204243) (lf 1204243)) (lf 12416622771) (lf 1558296054712647754) (lf 3408193)) (node (lf 120409073868947) (lf 68723570860077) (lf 133056209641634) (lf 3219847)) (node (lf 352291) (lf 5973286983) (lf 132506990543024) (lf 10603749406)) (node (lf 12685025453) (lf 132506252353681) (lf 139104597410012) (lf 119859250413626)))) (node (node (node (node (lf 1368199) (lf 14362001475) (lf 1368199) (lf 1368199)) (lf 35737416605713) (lf 6241853525) (lf 3375385)) (node (lf 116560313360530) (lf 66524279136309) (lf 51133398294557) (lf 3424599)) (node (lf 1302559) (lf 139100905906333) (lf 66527500754985) (lf 15369109520)) (node (lf 30239724199943) (lf 1679563) (lf 112434528969722038816768052) (lf 14362632278))) (node (node (node (lf 1663115) (lf 138552827412566) (lf 1663115) (lf 1663115)) (lf 132504104607889) (lf 1540279456911474710) (lf 3260709)) (node (lf 84628054252200188107210772) (lf 136902151184567) (lf 139103053766813) (lf 3195235)) (node (lf 53328528793625) (lf 106115557105825) (lf 13429734148748914294828) (lf 15033171992)) (node (lf 15637749927) (lf 14832738507) (lf 2039991) (lf 105564793733166))) (node (node (node (lf 11745353867) (lf 835685) (lf 11745353867) (lf 11745353867)) (lf 133603213598867) (lf 66526963769369) (lf 3424567)) (node (lf 102815008792731) (lf 103366643826842) (lf 1585320401323098144) (lf 3424627)) (node (lf 123705863954589) (lf 1745101) (lf 7584194665) (lf 15369207836)) (node (lf 3288703019) (lf 16174948557) (lf 136905641238745) (lf 119858981978166))) (node (node (node (lf 5570453523) (lf 138554572243056) (lf 5570453523) (lf 5570453523)) (lf 12416622741) (lf 121510733439179) (lf 3522881)) (node (lf 8043618172539877081226) (lf 68723839311901) (lf 958565) (lf 3441021)) (node (lf 1400995) (lf 5436416009) (lf 64329148424243) (lf 10604027934)) (node (lf 1433647) (lf 63228026200147) (lf 1139544861982818492) (lf 12483084346))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87610e82210f7d 0x874387821b0e29 0x1f3402e8720843b 0xd92443c5550aae) (w 0x155c3e64889871e 0x15643e7488b90e6 0x18b2445c88b0aaa 0x223e33a888d8e0a)) (q (w 0x117c3a14891824a 0x225644783369127 0x21f442b845f0e89 0x226606a8124912f) (w 0x19fa44dc03d00d9 0x224c42a467f8c2a 0x184c33e489390ee 0x1bb244ec6350672))) (q (q (w 0x228633c889f8dde 0x1fe2451c3390b9e 0x185437948a581aa 0x1ada453c6370ba2) (w 0x22ae37688a98dde 0x22be2e888ad89c6 0x1ffa458c51b0b99 0x1aca459c84701aa)) (q (w 0x1c1437448b5911a 0x19a63828668916f 0x1c8245cc2d30d66 0xce245dc87307b6) (w 0x196a45ec5d11142 0x117c39d48b7916e 0x23061d18486917f 0x18da461c3bd1111)))) (q (q (q (w 0xacc3a148c58c2a 0x232622b873e918f 0x1d8a465c0c305c1 0x2262466c8490936) (w 0x23460a288cf8166 0x1dca469c2ed0ec5 0x138a46ac76f03ae 0x49a46bc3db02aa)) (q (w 0x236e0a288d981aa 0x23760a281410e39 0x237e0c0825f001d 0x18e4329c6f50ca5) (w 0xa2a470c185049a 0xe2c29548e3854a 0x239e177833291cb 0x23a61c383df06c9))) (q (q (w 0x23ae09f80a50251 0x17e2476c27704c1 0x19d2477c1f303ea 0x18c409448f18cd2) (w 0x203c259881c91e7 0x15042b948f5901a 0x23e61f2857291ef 0x13bc27884271185)) (q (w 0x1a12461c48d0916 0x12b41ab86af0dce 0x23f62a0853491f7 0x23fe19b888f0251) (w 0x240637d86fd0d69 0x3a481c3e509e5 0x1ac3dd49058f3e 0x242630b86f8920f))))) (q (q (q (q (w 0x19f4485c6bb0d71 0xd2a487c4e1121b 0xfc427949118476 0x2456307865e9227) (w 0x24243164917851e 0x246e45a84e09233 0x1bf433b41238246 0x247e19b891d8df6)) (q (w 0x248607280e9001d 0x1acc491c7050d49 0x249e309866e924b 0x18bc335c6fd0cd5) (w 0x249e49386aa9253 0x24ae3cb89210fed 0x39c3d1c7a3001d 0x24ae49580eb01c6))) (q (q (w 0xcda496c9230df1 0x1ee4007492f921e 0x1e6e3cd800e9263 0x3a3d3c7a7001d) (w 0x183434547978f2e 0xd92499c64306ae 0x1314260893587c2 0x24d249bc4ef09e6)) (q (w 0x13041b249358962 0xe742464939898a 0x243419b493b8976 0x1846308864e927b) (w 0x3a327c3dd06c9 0x196a49fc0ef01e6 0x22842e849418e0a 0x25164a086749287)))) (q (q (q (w 0x184c3304947851e 0x17da4a4c635051e 0x1a7a4a5c5050a0e 0x253e318894d8dde) (w 0x1c1434d49518882 0x18c24aac6e912a7 0x1e4c0074957922a 0x256611283488f27)) (q (w 0xa9441e495b8632 0xd924aec80b0fba 0x114c3f644bb8976 0x1aca4afc7e10fba) (w 0x1bf437d496192a6 0x184e309863492c7 0x1f8440782a510b5 0x199437b863a8c6b))) (q (q (w 0x8a40cb4665830a 0x20d43cf87c30602 0x195a4b2c1f70fea 0x181e31f824f0c0e) (w 0x18fe41a879f032d 0x17e23cfc68306ad 0x65a4b3c5050a0e 0x190a3dcc8710f72)) (q (w 0x1a2c306c1850c1a 0x1102137c35704de 0xc1c16f46438d36 0x25ae02082dc92d3) (w 0x8424b6c0610f35 0x75c29c496f83ae 0x25ce117834492e3 0x4ba4bac66b0cb9)))))) (q (q (q (q (q (w 0x25e605a897781de 0x1a9a4bdc3f11271 0x25fe34e897d8dfa 0xf9443f498188f2) (w 0x197c37788f29307 0x23ce11a83488cbf 0xfc03649858632 0x2544094498787a6)) (q (w 0x262e3b787c31313 0x21d44c6c401108d 0xbbc1768768931f 0x1ffc17687609323) (w 0x1d4417f87d49327 0x265e44e8128932b 0xade4358665056d 0x2102332c78f001d))) (q (q (w 0x15e24ccc75d018e 0x5f40d548e991d2 0x15d41c8852a8357 0x3143b0499b8aee) (w 0xb724cec7ff0f06 0x15e24cfc30104a2 0x1f4a4d0c38f0726 0x21024d1c7c308a6)) (q (w 0x26963ae885d094a 0xb16164818d0589 0xb260c58191058d 0x1b7a4d3c2190671) (w 0x26a633686df8dde 0xcd24d5c7050db5 0x26be2f589ad923a 0xca236dc9090db5)))) (q (q (q (w 0x183c37f490984fa 0x21ea307c6ed0bd6 0x21d24d8c8390b82 0xb7a4d9c8370b82) (w 0x1baa4dac27704fa 0x26de2e785e712c6 0x18024dcc1570e75 0x61400086390dea)) (q (w 0x26f628c85ce9377 0x15e24dfc45f0ba1 0x16643c449c1879e 0x1b7637e86dc9387) (w 0x20da4e2c2b30e7d 0x1e2a4e3c8770b7a 0xa8c39d49c39386 0x16ec2de883a9393))) (q (q (w 0x22042e0883c9397 0x170c41d49cb9396 0x17043f549cd8fba 0x24e6c9cd0b8a) (w 0x272a300c6030c02 0xa3c14882a90496 0xa3c45b85d28c07 0x2746159873a939f)) (q (w 0x1d224e9c42909b1 0xb4a4eac2a3054a 0xca41a249d791e2 0x27660c5818d0476) (w 0x276e3dd82a50f7d 0xd924eec2a90e59 0xf4c2a989df87c6 0x123422484070792))))) (q (q (q (q (w 0x185433844498922 0x19c629e85ec8c2b 0x26fa4f0c5990bd5 0x140427b49bf8552) (w 0x19a437c49e38306 0x104021853a93cb 0x14d40fa844893cf 0x17044f183a30a76)) (q (w 0x27a601f853a8893 0xa9419c49eb807a 0x27be45585d293db 0x17ea4f8c5410a6d) (w 0xa2a4f9c59705ce 0x15042fb497592ea 0x27de154873a93eb 0x1f724fcc2a50ee9))) (q (q (w 0x161a4fdc5bf0b7a 0x16ec27b49fd8496 0x28062e184f693ff 0x121c25dc4b70975) (w 0x3dc20784909407 0x281e4a2828c940b 0x92c1684a09866a 0x28364fb89ca9417)) (q (w 0x12dc507c409090d 0x165413c82609423 0xd12509c5c30bf6 0x14f42b94a15857a) (w 0x286621985fc942f 0x1a0e34186f50d2d 0x4ba349c6f50d25 0x12bc49a469782ca)))) (q (q (q (w 0x286e27784f3126b 0x199250ec3e509d9 0x174a50fc06700d6 0xc1c2fd4a218a32) (w 0xe341c581c89447 0x1f3c10c8722871b 0xaa440d421d843a 0x289e2068490944b)) (q (w 0x1d5a514c4b106c9 0x10b41b24a2b85f2 0x28be1b683d2945b 0x14aa4b6c06712d9) (w 0x28c62b985770386 0xd92519c42f06c9 0x15da51ac46108ca 0x11b41b24a3787ca))) (q (q (w 0x28ee21483649473 0x1742514c4af1451 0x28fe2cc8a3d88ae 0xf4a327c3e10c9d) (w 0x1cbc0074a4187ca 0xd2c13e83488e5f 0x6340c882431487 0x185c37c85ec8487)) (q (w 0x29160e082c68c2f 0xd92523c349068e 0xf0c2774a4987e2 0xd641af847109e6) (w 0x293612e82e49497 0x13ba499c9330309 0x17da527c4f1071e 0x32c3ac4a51885e))))))) (q (q (q (q (q (q (w 0xa8c3984a53905e 0xe341b84a558f76 0x24f649e84de94af 0x134e269835f09a9) (w 0x17ea26ac3a307a5 0x251419c4a598966 0x1efc3e989db051a 0x17ec3ea49458f76)) (q (w 0x181e303818494b7 0x10941dd81ef1265 0x17ac2f682ad0562 0x1be419a81070212) (w 0x137a312c6750c4a 0x29c0924a5d916a 0x298617c82d294bf 0x49a531c6fd0c5d))) (q (q (w 0xfb42784a659252 0xad40604a6782da 0x170427b4a69804a 0xbfc063862489ef) (w 0x24a41694625826e 0x29b60fe85f694d7 0xcd232fc65f0519 0x250c19a4a6f85fe)) (q (w 0x11dc30b86a49287 0x124429982e48c2f 0x8ec2ba4a7181ea 0x11044b084e294e7) (w 0x1a9e53186a694eb 0x298e06a847b1132 0x29de10985190af1 0x29e615983390ba6)))) (q (q (q (w 0x292251cc46b1471 0xa0c16e4a4987d6 0x22d42714a7b84f6 0x49253fc12714fb) (w 0x22b42e94a81818a 0x2542456c51b08be 0x2a0e52f80a708aa 0x2a1638381350e55)) (q (w 0x6e03a801b0059 0xb603380db001d 0x137a543c49908f5 0x1a52544c479124a) (w 0x41cd860b0ce6 0x2a362a385349517 0x255c1464a8f873e 0x1f52548c12512af))) (q (q (w 0x2a43984a938a82 0x1a7c45484de952b 0x2a5e28b82909153 0x2cc35c86bb0cc2) (w 0x2a6e1f4888a9533 0x2a7621f894f0251 0x49253eca7d0249 0x2a7e059895192a2)) (q (w 0x6aa550c1db1499 0x55439841bb8376 0x1d42552c70f1547 0x46c3a84aa78272) (w 0x2aa6549888a8237 0x1c1435984df0932 0x772316c8990c5a 0x1ef2555c8df03ea))))) (q (q (q (q (w 0x1d42316c76f0c5a 0x126424d87d50622 0x2a643828642955b 0x2ab452d46438d66) (w 0x137a52dc4930932 0x1cc2321c0b30c86 0x1a2c1ab4a9988be 0x2abe54a84408d17)) (q (w 0x1efc558c1570e61 0x12e455384de9567 0xbe408d4aa78926 0x2ad622b87308237) (w 0x2ade3b7813f0c59 0x2ae62e78511051d 0x1bac55dc9bf0e61 0x12642f386fb0dfa))) (q (q (w 0x24742f64abd8a7a 0xbbc0ab8335123b 0x2b061ea84e0957f 0x1374561c9010bcd) (w 0x165c2d387d50932 0x2b1e0a18642958b 0x164c29d803d1555 0xec172862c9557)) (q (w 0x1dbc387806d0286 0x2a6e3b780b31536 0xb404e815d0225 0xbe417787510f7e) (w 0x17b417382dd0f7a 0x137435c86bb0e02 0x15143ea804d0932 0x16c00783f90a82)))) (q (q (q (w 0x16542978a9b00c2 0x2b142e187bb1556 0x14f43c784db1346 0xf4c1ea87c306be) (w 0x1cc2016c5bb06e2 0x2a6e3dd83f98552 0x222a555c2a90ba5 0xdc401687c71482)) (q (w 0x1cc2016c7c50b82 0x1aec3504ac588aa 0x2b2e25287509593 0x17b2015c02b0391) (w 0x492566c2d113ca 0x268c0598aa7116a 0x1f0c2e185bb0f76 0x1d443e381390b82))) (q (q (w 0x30c490876f095e 0xb4248893f090e 0x165c55e402d8f1e 0x222a490c5a70faa) (w 0x2a9e276893f87ca 0x170c3dd89210f8e 0x10bc3e285bb0fa6 0x19fc53749218866)) (q (w 0x17042394abd8d7a 0x5743df44738b76 0x2adc55f84d3025e 0x1cc421c80a90552) (w 0x23404280890f7a 0x12641d3800f11be 0x1eec29e878f0bc6 0x16ec3e987c30b86)))))) (q (q (q (q (q (w 0x24842ca85c10f8a 0x222a269c7c70a5a 0x134c5544ab78a82 0x198a239c02d08e6) (w 0x29e43df44d38d02 0x1c1434b86750dd2 0xa3432f865b0ede 0x13c405482a90262)) (q (w 0x2b32331c42d0e62 0x130c3a882f90196 0x1ef433184390926 0x237c04680850112) (w 0x222c1d383e5001e 0x17043e187bb0f1e 0x165412285bb0fa6 0x14f42398aa90b86))) (q (q (w 0xb429689210f8a 0x1f4c2e087c3156a 0xb601683a30b76 0xf4a21cc3d507a5) (w 0x2b143e144738042 0x2aa617c82d08cc7 0x248621988c11241 0x2b1c55fca1f0edd)) (q (w 0x1eec0028003048a 0x16ec4d187c30b86 0x2cc3164ac78b82 0xd24098815d0ede) (w 0xbbc17c87bf0ea2 0x165429782dd0f7a 0x1c042f682e7158e 0x137438786b90d76)))) (q (q (q (w 0x11cc1ea83e90ade 0x222c2a087d50932 0x170c3dd87cd0a7a 0x1f1401689210f86) (w 0x17042dd87c71346 0x296c50987d48c5b 0x284e3c784930932 0x17b454382e71195)) (q (w 0x1aec38287010d4a 0xd2a465c6b90d66 0x8ec2bc8a5b838a 0xf540988ab3158f) (w 0x65c46584dd09be 0x1f143e5878f04ae 0x232e2e085bb1346 0x1a943a880cb150d))) (q (q (w 0x1acc3b7870502ba 0xd1c09884df0c86 0x174c28888e28c87 0x1bec37e86eb0cba) (w 0x1efc4ed82ef0bda 0x98447682790c86 0x15143ea88cb0f7a 0x914509888b0a82)) (q (w 0xe6429685310b2a 0x1e3c3e389a30c5a 0x1eec00287cd0a7a 0x16ec3e987c30b86) (w 0x17043e2802d1242 0x190e1f284728c5b 0x1a96316802d1116 0x11ec37686ef0d51))))) (q (q (q (q (w 0xaa425280c70ba6 0x5ac28c87310ea2 0x1bee11d8ac70af2 0x1a842e9850f0881) (w 0x198438286bb0dd2 0x1bec4ed828d0cb6 0x65c55f87bb0166 0xc3e5878f04ae)) (q (w 0x17043e185c3000a 0xf9412285bb0fa6 0x2b2c531465b8faa 0x1a861a3813102d6) (w 0x1efc4ed8a0711cd 0x2afc3dd80b30d42 0x9e429585790426 0x1ef413088ed031a))) (q (q (w 0x15141f287d50cb6 0x1f2c3c7888b0a82 0x170c00280030f9a 0x1f142dd87d30f86) (w 0x165455a82450b82 0x18b435283990a5a 0x16ec3e985c10f86 0x772130c02d1242)) (q (w 0xb662c9853b05b2 0xb9c17c82dd0f79 0x1aec38085ec8c5b 0xf5426e865b8d72) (w 0x18b4243849308e6 0x151416c85950a5e 0x1d443e389a31116 0x284425c84af0faa)))) (q (q (q (w 0x14f43c78491090e 0x24842dd85c10006 0xd12016c261005a 0xe8c01642d98476) (w 0x16c3b7402d84c2 0xdc2316c70f04c3 0x49a350c3d308e6 0x113427646a5916a)) (q (w 0xd942a1888a8df7 0x1d42016c7cb005a 0xb9c0618103022e 0x2cc09241038262) (w 0xf241e284ec9197 0x1a2435886e491cf 0x10fa476c3570b42 0x284635b8921929a))) (q (q (w 0xd5a509c3990a75 0xa0c16f46858d0a 0x2afe54a843e956b 0xf54565c3990d41) (w 0x1acc35484dd08ee 0x1a6c34f87050dde 0x1f0c3dd869f957e 0x1f1a55fc9a30932)) (q (w 0x10a43e28abf143a 0x1f541b28409084e 0x16ec44585410a86 0xb41fd85c30b82) (w 0x16942fb402d8f96 0x2b361cf86a0957f 0x121a567c3650c9e 0x11ea568c3a10962)))))))) (q (q (q (q (q (q (q (w 0x1a241ab4ad381aa 0xacc0a483348d13 0x2b5e4ed833495ab 0xd5a56cc3df1461) (w 0x8fc38746838d06 0x2b6e0a281430f7e 0x1242355c6bb0d55 0x2cc14640f981f2)) (q (w 0x2b5e56b87be95bb 0x17da56fc3e51461 0x2af426f44b7896e 0x2a1c08185ea957b) (w 0x1adc35486ff09be 0x228419a41038932 0x17da571c5d315c3 0x65a572c5a70982))) (q (q (w 0x2b9e5398575046a 0x13ca574c2e70689 0x222a575c4f1085a 0x16ec01687cb15be) (w 0x2bb618282de95bf 0x84c577c5190ae9 0x276c0ac83390ba6 0x2a543dd4af18f7e)) (q (w 0xfe61fc85d2952b 0x1eec54a84410a1e 0x1bc435987050d36 0x126426e86b90d76) (w 0x28c43e687c307aa 0x17044d1888b0f96 0x16ec3e98adf0f8e 0xfe234dc02d0b86)))) (q (q (q (w 0x65c53987058a32 0x1bc45788319062a 0x137435c86bb0cfa 0x1f542fc85f70926) (w 0xf541f4870f0d36 0x1f2c3c7888b1462 0x1f4c2e187bb005a 0x16ec56f87c71346)) (q (w 0x29843de469b8b82 0x18dc465876f14e2 0x1af435d86810cde 0x164c061814f0d72) (w 0x1c3c26e87510396 0x12e429c85350922 0x23041d183e90926 0x28c41ea84b70faa))) (q (q (w 0x268c34d87c51116 0xb43e58adf0f8e 0x1f0c2e187bb0b76 0x24e42fb46378b82) (w 0xd9456c888a8d37 0x16ec01687cb0c6e 0x10cc08187d48c6f 0xd943e285a7086e)) (q (w 0x1bb4377839f0746 0xe642cb87cb1162 0x146457389da8d73 0x1bbc37685cd0ba2) (w 0x1f541d187c50206 0x16ac2d384370866 0x1f3c51883bd06ca 0x2b7c3e389a30d72))))) (q (q (q (q (w 0x165c2c485350732 0xb43e5878f0c6e 0x16ec3e985c30f9a 0x14642e641038b82) (w 0x10de4f285ea877b 0x9922d5ca9b0669 0x141c2da42658302 0x16de28385b68b6b)) (q (w 0x772131c18104c5 0x5f40d641dd82fe 0x18de28188e4835b 0x16e22d9c5070b65) (w 0x140c29445b98a0e 0x154e28285528a53 0x872295c5030a55 0x18450f421d865a))) (q (q (w 0x1bb60c189fe8d73 0x13da3c7c1831401 0x5dc0e644f78306 0x148627d8520839b) (w 0xe6a2d0c4ff0b41 0x13fc2d1439b869e 0x167e27f859e8b47 0x932127c179049d)) (q (w 0x13f429f424d82f2 0x10161a884048a7f 0xdaa0bac1750349 0x5ec27a41a5869a) (w 0x13d60bc88e086d7 0x2a2a15bc7b5056d 0x4ec44c47cf869e 0x1826304800091c3)))) (q (q (q (w 0x2305c60b0001 0x18e40c240018c0a 0x18e631d81848c0b 0x61231dc63d0309) (w 0x19240dc41858c82 0xd5e34383568373 0x156a31ec6d30ab5 0x1bf4313455b8dae)) (q (w 0x188637786208c4f 0x6e230cc6d90c31 0x1aec31441b98db2 0x188e34086228c53) (w 0x1a32315c6810c55 0x1bd432246418dea 0x192637b86be8c8b 0x18e232ac6f70ca9))) (q (q (w 0x1b9c31d46398dee 0x1a0637386848c77 0xd5a000c6d50001 0x1ac434743578daa) (w 0x1a1e35886988d0b 0x1a22304c6b10c11 0x19cc32346898d62 0x1936339864c8c8f)) (q (w 0x182a333c6730ccd 0x5f4007460b8ce6 0x6260c4800e82fb 0x3a0c1c183001d) (w 0x604007417f82fe 0x61e0c3800e8303 0x3a339c76d001d 0x1ecc007468d8f56)))))) (q (q (q (q (q (w 0x1a663d7800e8d1f 0x3a358c74f001d 0x1c3400746bb8f6e 0x1e0038196801f) (w 0x65a005c00b032d 0xd4c1b5400d801a 0x6fc31b419789f2 0x18de09f8a8286d7)) (q (w 0xb4235fc36707a5 0x32c55446d38cd6 0x1b5e4f285e88dab 0x1b6600580070301) (w 0xcd2373c49309e1 0xf242bb46ef85da 0x147428f89328deb 0x1bf600e80ba8def))) (q (q (w 0x49a386c67f066d 0x182432c474f8d4e 0x17444aa843e8cb3 0x1eae1ce86a08edb) (w 0x174a369c6d30c5d 0x31c46547af913e 0x1ede2a68a308f67 0x1832472c1270edd)) (q (w 0x24b423d49db85fa 0x32c500c5ed13ff 0xd2250fc2f9094a 0x24642f64a61862e) (w 0x1cc422b8a789233 0x247419b4a718f7e 0xfb40b484f09507 0x22842e943ed898e)))) (q (q (q (w 0x84c28c8a8b8672 0x199254ac5770ae6 0x2aa6005800d000e 0x297a56cc8c50251) (w 0x5ac3988751018e 0x84c3864ae78262 0x1c3629e85770d5a 0x2482579c0a71315)) (q (w 0x17f2490c63108ae 0xa6c5744af5860e 0xbbc07587bc95d3 0x2bde53783350ea2) (w 0x11e257cc53d0bcd 0x25fc21f492d925a 0x100422b80a708f2 0x2a6c0528ab895f7))) (q (q (w 0x2bec3e185c50f76 0x5943b78731018e 0x100456584769573 0x2bf656f87d10f86) (w 0x265457e85c50b55 0x248c44f8ab90f7e 0x1be437f867f09a6 0x28c429e85e70e06)) (q (w 0x10b424984f30262 0x12bc3e284c30ea2 0x1f5456f87d10b32 0x1f343e583650982) (w 0x16ae3e9893f1116 0x2aa23b6c0a90ed9 0x24fe3e582c10586 0x297c55cc6a708f1))))) (q (q (q (q (w 0x5943b78731018e 0x1c3430b4afd8262 0x2654350839908ee 0x2bac0988afd0f7e) (w 0x16f43e1840107ca 0x1d4426087d50926 0x222c25787c50986 0x1f442d587cb06ca)) (q (w 0x24b42f545ab95be 0x11e2386c2f90196 0x24b62f586d50afe 0x17aa57fc24b1521) (w 0x166425282ff123e 0x2c0618885fa923f 0x154a48fc14d123d 0x14d429d8b0383ea))) (q (q (w 0x24860538920960b 0x5943b7840115ce 0x2a421f4ae78e62 0x2c2600f817c960f) (w 0x17423b6c2a90ed9 0x4ec54e460f8c1e 0x2872585c457014e 0xf945754b0d8b56)) (q (w 0x2c3e44587cb06ca 0x1b3a588c0a7087d 0x7b4367c53f0d12 0x18e436385209627) (w 0x2c5e28a8580962b 0x26ac3e68b19887a 0x16642e886e912a6 0xacc54a8a930566)))) (q (q (q (w 0x1cc42008ae70f7e 0x113423084eb0f86 0x222c5878131161a 0x1f443e987cb06ca) (w 0xe8c2464a9395be 0x1992587c0c3161b 0x1216242803b08e6 0x2c6e146857f0ba1)) (q (w 0x297a553c5ab154d 0x19d453c4b1d8276 0x2c7e318888d113e 0x2a9c590c4271181) (w 0x1f2c1b28a930f8a 0x70c52d45ab8b56 0x1c36252870c94b7 0x2a4e07980ef0cc9))) (q (q (w 0x2c8e11a83030691 0xd942d5846b154d 0x30c24645ab8f96 0x2c161d18b04954f) (w 0x24b625280cb1259 0x2c9606384a508f1 0x16d2593c2830bf9 0x2ca62fb85fd0506)) (q (w 0x2aa2595c3bf0a69 0x1a0c2024aa98f96 0x124c55685fc8d07 0x132c2668364955b) (w 0x2cb61cc8476899b 0x2942597c1f70bf9 0x2cc65948a51885a 0x285a366c6cd0a7d))))))) (q (q (q (q (q (q (w 0x2cce2e685e70a32 0xc6c59ac23f0691 0x52c3df870f0ea2 0x2cde098815702aa) (w 0xe1e1c583870ae5 0xe462bb83910ae9 0x1cc259cc23f0af1 0x9c42d04b37966e)) (q (w 0x40a2d0c5cd0ba6 0x2cee3e583650812 0x2cf62a183a10a69 0x2cfe0b3823f0695) (w 0x137a5a0c541070d 0x2d162f58b439202 0x2d1e19a890d09bd 0x137a5a4c30705c1))) (q (q (w 0x3ac16f4a119422 0x2d3629385729697 0x2d3e170827904c5 0xe4c47b4b5185ca) (w 0xe4c2b94b53871e 0x2d5e07382e096ab 0x2d66246808f0829 0xd7c25883a115a2)) (q (w 0x2d7652484f096b7 0x2b52312c4a50c49 0x165256ac751132a 0x19fc56a4b5f8a5e) (w 0x11342e987310de6 0x2d7423084ee96c3 0x258c44f8b3296c7 0x2d960cb85809667)))) (q (q (q (w 0x2a525b3cb531225 0x12e41b24b698a82 0xf2458144b9897a 0x73225ec5350a76) (w 0x1382325c63b0c96 0x15342fb4b038cb6 0x2db62a1853496d7 0xd925b7c52306c9)) (q (w 0x772231c46908c6 0x14d429d854b0082 0x10b41e1888888d3 0x22262a185728a97) (w 0x2aa25b8c0c505a5 0x2d642434b738382 0x2dd6177833496b3 0x2a325bbc2ef066d))) (q (q (w 0xc3c2fe4a8d8742 0x2341314b798a92 0x29d25bdc2dd05c2 0x16da5bec13f014e) (w 0xc7c2fe4b7f8506 0x7c41204b818a92 0xd6c1af85aa9707 0x2e1e52488f6970b)) (q (w 0x2e2618e831f1551 0x1d425c5c2ef1279 0x2e06249849b1702 0x1372444ca491111) (w 0x8dc2bd4b8d8d6a 0x2e460528124971f 0x2a9a5c9c3c306c9 0xf5450b4b958926))))) (q (q (q (q (w 0x1acc37c84dd0bce 0x15145b94a178932 0x17e25b9c5730af2 0xc0c1a24b978a9e) (w 0x1afe1cc86be9733 0xe7c4f18b6d1115 0x24b617c892c9737 0x248c21e86bf08ed)) (q (w 0xd7c5ac46bf92a6 0x18b25cecb05097a 0x2e7e398813f02aa 0x137c5518adb0c59) (w 0x11342bc86bf0d66 0x18b41c7869e8c5b 0x1f0c22684011116 0xf4c1c486a08c5b))) (q (q (w 0x152c59083648d3f 0x2cf41d1869f071e 0x1eec31687c51116 0x16fc2de86ed0bb6) (w 0x18b63e887c70f96 0x239256dc54b0bed 0xd540d24ba18d72 0x1ec30587cf0d22)) (q (w 0x11dc23c80170066 0x239200bc43f087a 0xfec24880c31526 0xf4c2398367087a) (w 0xd560fa81dc80f7 0x19423e7c03505a9 0xe6a111c2230c72 0x14d231cc79f0d26)))) (q (q (q (w 0x9b42d1465193c6 0x17e22d1c5810b0e 0x10ac46046938a92 0x115458348e58866) (w 0x113c01986389527 0x1afc23b847908a2 0xe8c5ce40339246 0x2a0e4ca8a82960f)) (q (w 0x2aa4076827b1569 0x24fc11d806d0bc2 0x178255ac6651672 0xce42f3829b0b2e) (w 0x1ad433f8963173b 0xeac23b4ba38d7a 0x2e72019c9230066 0x138401986750df2))) (q (q (w 0x84c55a87bf1746 0x151401e88e903ba 0x11cc1ad85230a7a 0x1a8429a853b07a6) (w 0x1f0c3e087c90f96 0x1f2654987308067 0xe6423b86a9129a 0x1f2c37680330d53)) (q (w 0x222c20085bf0f76 0xce3ea85bd0f86 0xf44748ab503b9 0x11cc1ad85230a8a) (w 0x1a8429a853b07a6 0x1bb43548ab58f96 0x1f0c2df87bb0f96 0x2aa2354cab30b7a)))))) (q (q (q (q (q (w 0x23bc2fc81dd0616 0x14dc2ea8525074e 0xcc2a088f70a6a 0x1f2c376888b0d52) (w 0xce2de87c30802 0x138435989530f91 0x1f0c2df87bb1546 0x222c1f4870f0b7a)) (q (w 0x1f0c200803307aa 0x16dc2f040338b7a 0x2c1426c830916e6 0x124404882df0bea) (w 0x19945ac81dd01ee 0xd641ad838b007a 0x7d435083d308e6 0x13661d1853b0a6a))) (q (q (w 0x26542dbc4b90919 0x1af433f833515ee 0x24fc3df815909c2 0x1f5447285e10536) (w 0x15042b5870f06ca 0xf1444583e907c6 0x14ec0fa84d907aa 0x1bb42de83a30a6a)) (q (w 0x18b401987c50f96 0x2ca2019c7c70fa2 0x5a26cc3650a8e 0xef450b40178802) (w 0x1ad459986b6877b 0xef2316c4df0a8f 0x26ac58c43bd8dd2 0x10042cc83bd12a6)))) (q (q (q (w 0x26ac3248b648ccb 0x166433283bd0c7a 0x19421dec4010aba 0x10b4590463d8732) (w 0x174c2b383388ccb 0x1aa61cf8b6c8acf 0x2304246808f0909 0x23c5d044858746)) (q (w 0xe8c460848d0186 0x22ae45584de8f93 0x17143dd83f90fa5 0x1f542cc854687f3) (w 0x227c1fc851911ee 0x137a1fcc7d30d6e 0x1f1c1fc893f973e 0xe9c18381dc87f3))) (q (q (w 0x14d457885f911de 0x16643ea85410a6e 0x2be43ea4a178b2e 0x227c50b8aba9547) (w 0x1c3c35e86b70cfe 0xfe41ea83e909ba 0x1f4c44585c50f76 0x13dc3e387d10066)) (q (w 0x1f4c3e38a990f96 0x2cc09443f98066 0x2a6620086be942f 0x146447b8aa30ae5) (w 0x1be426e85cd07aa 0x194226ec6b30dd2 0x179c3e2853d0746 0x1f4435a8963077a))))) (q (q (q (q (w 0x12ec47289f4877b 0x5c28485808ca3 0xd9432887c50802 0x1f5447b83df07c6) (w 0x227c2e68519077a 0x1e343e087cb0d6e 0x13744d5892312a6 0x11da1dec93f0fa2)) (q (w 0x137649184010c7a 0x12ec1f18b9f00f5 0x254c26e87c50746 0x1f2c35e86b3118a) (w 0x137a03dc5410fa2 0x1f544fa807b166e 0x222c1de85970b32 0x268c3e187d10fa6))) (q (q (w 0xce3e3803307f2 0xd1a03dc167068d 0x1b942cf43bd857e 0xefc51643f98d12) (w 0x9cc21083f889bb 0x1242139c5ed0bce 0x1f121fcc41101ee 0xf7c4ef442188ee)) (q (w 0x18f61f18a2e8b3f 0xd9249fc3591599 0x277e2a08b5314a2 0xd22516c1c10af1) (w 0x28be11a857703fa 0x1eea551c15d0691 0x236405987bd149a 0x97c1724a4d8252)))) (q (q (q (w 0x11ec353812a84bf 0xe642104ab381aa 0x164435485351676 0x1086081802d07f6) (w 0x28c44be83d51719 0x268c3e5802d0842 0x108644585bb0b82 0x46a382c7050ae5)) (q (w 0x1ae43de804d010a 0xb9c3b782e100b6 0x14c42f68595149a 0xfc29e85450a5a) (w 0x165c38283a30f8a 0x2a1c2a383fb0186 0xe8c3e284cf08ee 0xd643dd83d30732))) (q (q (w 0x222c21083e306b6 0x170c3e187d30faa 0x1acc49186bd118a 0x1adc44f86b512c6) (w 0x16ec2e089a309be 0x2aba042c7c70066 0x1acc4a9808506ce 0x16ec4d187bb09be)) (q (w 0xcc2e185c10f86 0x8fc55240858f8e 0x46e55887bf0722 0x2163e38b9f0109) (w 0x17dc29a83bf1475 0x40c016858b0b22 0x227c382402d8f96 0xf8c08d84df0d6e))))))))) (q (q (q (q (q (q (q (q (w 0x170c3dd8541005a 0x16ec3e985c11346 0xb9c1838ad6805b 0x214016888a8237) (w 0x5a016c7c70066 0x137c35989531246 0xce34486e4802f 0x2c12042c45309c5)) (q (w 0x123407589e308d2 0x12ac3a884930746 0xb43ea84990f8a 0x23143e444218f8e) (w 0xf543e384e30d7a 0x11a60168493090a 0x14d429d854503b9 0x123407580e913c6))) (q (q (w 0x12ac3a884930746 0x1f1c01684990f8a 0x2822210c7d50842 0x1082267c2ef0496) (w 0x11a43e244218b82 0xb43e387d50932 0x1f1c21087c3158a 0x14dc1d381dc8843)) (q (w 0x2e0455685478a6a 0x278c44587058a82 0xb421087c70f8a 0xd7c2a68b288f93) (w 0xe8c55b85349347 0x1f264f184210f92 0x40c29383e311ed 0x27d42fe858f1712)))) (q (q (q (w 0x1d4424987050a82 0x10843e4888b0936 0x40e3e3802d0f8a 0xb4249840d1181) (w 0x40a016c1030f92 0x1f1c016866308d2 0x10fa016c7c7173e 0x100421e41038802)) (q (w 0x1eec2878aaa8843 0x10043e885c30f9a 0x18c44be889f08ee 0x1f4c094898b0c5e) (w 0x11a63e1876f014e 0x4f43df8b391115 0x16c1cc876f08d2 0xe2439887c507a6))) (q (q (w 0x28d424984b50726 0x13c422685ab1472 0x2e1432784f307da 0x163e01681690f96) (w 0x2a72331c5991285 0x28d2382c0a70802 0x15f438287c31736 0x1f1e22687cb005a)) (q (w 0x29c0948b1f1115 0x11b423287d30f86 0x1f143e387d115be 0x1f2c0168b850c9e) (w 0x12143e3c731089a 0x5ac0af87bf0ede 0x193c27684f10262 0x1f263e5802d170a))))) (q (q (q (q (w 0x1db2504c0b5025d 0x44a51dc5990802 0x2045638aa90626 0x1afa040c0db0d2e) (w 0x16e433a859507f6 0x1efc0c682450672 0x1340408241128a 0x15e42a2852d0426)) (q (w 0x28ec3e8888b0ae6 0x28243dd80a90552 0x163c23486b901b6 0x11343ea87c50926) (w 0x1f0c39887d30726 0x12d41d38a39146a 0x13cc1c483d30732 0x193c3e484c70b56))) (q (q (w 0x16e63e5802d170a 0x15cc2a2804d0101 0x1efc3b786b91116 0xe9c2dc81530276) (w 0xe4c1c4873107a6 0x1f2c5c2864f09e6 0x131c2d5858f0e1e 0x110a040c02d0f92)) (q (w 0x112a2dcc47712fe 0x261c002801d082e 0xd9c52046b986da 0x11dc221888b0732) (w 0x18bc318897d129a 0x1f0c05384010252 0x2e14327857d0d72 0x1dbc3e287cb005a)))) (q (q (q (w 0xcd417d824e8e1f 0x1eec52a86570cbe 0x100c06985c30002 0x44531847708f6) (w 0x1f041e989870732 0xb45c2864f0f1a 0x18bc4be87d10f96 0x29c094888d0cea)) (q (w 0x1f4a3c6c76f0e62 0x226c22b853b0dda 0xd9c1e8836f1316 0x17043e180a70f1a) (w 0x1dbc398870f0fa2 0x139c0b5815f0f7e 0x16ac3e280810262 0x1f2424984c7096a))) (q (q (w 0x163c3ea87cb005a 0x119c518888a8103 0x1f2c0168b850c9e 0xefc1e486a106df) (w 0x13cc27884d706b2 0x1f2c0168b850c9e 0x150c1b7458f8102 0xb42328a351116)) (q (w 0x1f1c130436f8f96 0x84c29e8577043a 0x1be44ca83370bda 0x2bf435f87bf0cea) (w 0x11341b787c30802 0x1f2c0168b850c9e 0x1d443ea87c5094a 0x8762c781310102)))))) (q (q (q (q (q (w 0x20426b857d1735 0x2e14327821d09da 0xb4a10ec02d0f96 0x278c59e4261924e) (w 0x1f2c0168a351116 0xe2426a436f8afa 0x28e235fc5ab0b1f 0x15f43e5802d16b6)) (q (w 0x2e141ac84708e1f 0x193c38786bf005a 0xdbc3e5802d170a 0xdb426a436f843a) (w 0x16ac3e58b850c9e 0x1efa35fc02d0962 0x14f4109870f9506 0x15cc2bc83a3156a))) (q (q (w 0x1f542be852313c6 0x19fc44f8a708f1b 0x226c38186ff02ca 0x14f429d80730bce) (w 0xe2c1c389e30af2 0x193c1d1847307a6 0x4c42be87cb170a 0x1f0c3c687d30b32)) (q (w 0x12c42d5888b0d7e 0x13cc27681310926 0x2e14327821d06de 0x1f5404087cb005a) (w 0x1444054828e843b 0x19d45b087bb1282 0x1efc56a82b30b86 0xe643e6846902ca)))) (q (q (q (w 0x1f4c3e1873107a6 0x11b423283890262 0x129427684f1089a 0x2e1432787c509ae) (w 0x2043a887d50f96 0x8743e88adf06b2 0x193c2c7436f805a 0x1f4456f87cb170a)) (q (w 0x11a61b7802d043a 0x11a427686bf06dd 0xb43e58b850c9e 0x1dbc22b8af28b57) (w 0x1f0c09881650e62 0x15e429e82130e1e 0xf4c1b3838b070e 0x1f543e58b850c9e))) (q (q (w 0x16ec3e983a30262 0x2b7c04085ab1116 0x13cc10e87d106de 0x193c23484ed0926) (w 0x20601687cb170a 0x28e423384b116b1 0x1f2c5c28ace843b 0xb42368467005a)) (q (w 0x2e1449c84d886df 0xdbc01680810f96 0xdbe040888b16a6 0x13b449c8523170d) (w 0x1f2c5c2864f06de 0x11a64458081005a 0x2b9c0b286b90f85 0x14dc03981f10482))))) (q (q (q (q (w 0x1504293857713c6 0x13cc3e887c5170e 0x193c1b784ed1272 0xb43e58081170a) (w 0xdbe23487d31116 0x76c07e808f16bd 0x165c16e82df0bf2 0xa342e7811b048a)) (q (w 0x223448a889f0cea 0x1dbc3d980b30c62 0x46e3dd87510f8a 0x1ef2234c35913bd) (w 0x1dbc08d80b314c6 0x2da208dc7bb0f8a 0x59439887bf08ae 0x4c42e18a9b0236))) (q (q (w 0x13b4264849309e6 0x11a42e087c30a32 0xe6429187d30c9e 0x2e145c3838b1482) (w 0xdbc4458adf0f96 0x121208dc081005a 0x193c040811b0966 0xb601687cb170a)) (q (w 0x13cc278846d1271 0x46e052865e8103 0xdbe1b283c90ae5 0x2872234c3dd1471) (w 0x177c2b944858966 0x16ae2558b4489b3 0x1ae6255814f1689 0x11e235fcb430bcd)))) (q (q (q (w 0x1154399470f8196 0x1e3624c8b8a8ea3 0x9ba3dec1d505c1 0x6c40f383b50846) (w 0x2af20f3c109020e 0x12ac49e426f8956 0x115c39943b585fe 0xacc3f644238fda)) (q (w 0x1f260eb82e48f8f 0x1f2e24c890f16ed 0x2dda3e6c2f90bd9 0x76c17247d5923a) (w 0x117c1598b46923b 0x334068860a928b 0xab417d83348c17 0xcd413885ea92ff))) (q (q (w 0x85c302427185f6 0x275c5bb4217842a 0x130c1b2498b85de 0x275e2768995898e) (w 0xba617482ab0669 0x28ee170827905c9 0x1f94006800b0f25 0x29562cc8580949b)) (q (w 0x1264538c4d50fbd 0x1f9a541c38f0712 0x2a963f48a9b8aaa 0x2a0e54187ef16a6) (w 0x29343a9830905c1 0x8ac06180c70fae 0x49c46c81f90416 0x1af446285790ae6))))))) (q (q (q (q (q (q (w 0x1c443ef814309be 0x1a402e83a30ee2 0xe4c22683d3120e 0x1fa4541838f0712) (w 0x1f9c2ac87bb0aaa 0x50415989969507 0x1dc438887d9014e 0x1eec483805d045e)) (q (w 0x15e410987e70ab2 0x1fb439987dd154a 0x2a0c3f08a3908ca 0x1f941ac8393071e) (w 0x2a0e1178210920f 0x18b62cc84990c59 0x27d2556c0071499 0x277c2ef89e31656))) (q (q (w 0x15ca557c8f70a82 0x16c3884ab18bb6 0x137c09f81550ee2 0x1f7424c8a990d66) (w 0x28e423187e10e66 0x2abc3f78ab10a86 0x118e3f5844d0fca 0x55c3888b390fb1)) (q (w 0x173428c873302aa 0x18b42f386ff113e 0x18b62cc844d0932 0x2abe2f38a990df1) (w 0x1d4c0af87050ee1 0x1f740988aaf094a 0x1f8451a84f10e66 0x1fbc21685990c5a)))) (q (q (q (w 0x14f42a1854106ca 0x1fac483844d0fca 0x1f9423187ed1462 0x842231ca71120e) (w 0x8ac2bc862d837e 0x14c42ca8259149a 0x16ec51885450a5a 0xd943c9842f084e)) (q (w 0xf4c1cf83a700d2 0x1eec23189070fca 0x96655287e70ab2 0x1cca217c499002d) (w 0x75c1704463814e 0x29c62ac87e6949b 0x2a92557c06b0f76 0x14ea558c25907ca))) (q (q (w 0x75c12f8ab593c6 0x49c3c987d70186 0xf3c031806911b2 0x23143f385590f76) (w 0x1c440a184e30d7a 0x1f9c2aa87e907d2 0x1dc412c83d5089a 0x2ac655887e1155e)) (q (w 0x1a455bc5570f75 0x23c1ef87930fd2 0x230424683650076 0x152c48386650746) (w 0x1f7a12cc7e504b2 0x17ea12cc2591562 0x111c12c4ab184f2 0x9640108370888f))))) (q (q (q (q (w 0x121a010c447120e 0x262212cc48d011e 0x222451c4447814e 0x4c41a4490788d6) (w 0x137c49284769313 0x2aee12b82dc924b 0x2ab2019c0330b41 0xf9c27845a18fca)) (q (w 0x29861198a60955b 0x2ade1168ab70fd1 0x1fb255ec313068d 0x2b1622f845513f6) (w 0x2b3618b83130b41 0xe2c35085bd0a55 0x86c28d8a8a95ab 0x464041811c8437))) (q (q (w 0x71c1cb801a8107 0x6fc0d6401b80ea 0xb8404682dc838f 0x2b5e0fb8576872f) (w 0x45408b81fb0099 0x2b7e063812683f7 0x10ae2c5842b0b69 0x1d322c5c2e7066d)) (q (w 0x12ec2454ae7829e 0x2bce1f183d295e3 0x60257bc27b04c5 0x2bf60448af9803a) (w 0x2c660c582271335 0xcaa58fc0a50e7d 0x2cce0fb8b2184f2 0x6024a3c9470671)))) (q (q (q (w 0x10a45c94b378112 0x25da59dc491091a 0xa8c4a34977816e 0xbb40a68336928f) (w 0x25d64ba82d0968f 0xd5629d83550a69 0x1c6205bc0b7025d 0x12fc3ac4b5f87b6)) (q (w 0x2d961d1853a96c3 0x16124d4c9a90b09 0x14f429c4b698496 0xa2a5b9c39916db) (w 0x9ec2fc4b818496 0x2e2611a8b98970b 0x154a5bfc5f316fd 0x16642f34b8b83fa))) (q (q (w 0x2db60e58b6c971b 0x3e420a84290919 0x2e4e214841481f3 0x2bc25ccc1a110a9) (w 0x183a578c3650812 0x193a307c59908be 0x2025cdc4f30986 0xe2c1b84b9d88d2)) (q (w 0x99613c826486e3 0x11e02380491375 0x1260648095020d 0x14ea04ac5230ae5) (w 0x1f82064c5370782 0x50c38a43c19732 0x4ba4ddc80f0eea 0x3143b14b9981be)))))) (q (q (q (q (q (w 0x137a5cfc8010f0a 0x151429b4ba18956 0x2e96059865e9747 0x13b4279810d09ad) (w 0x14dc5c582e0974f 0x11543964b8b8192 0x1c9411688189753 0x2c003868e9757)) (q (w 0x8940034bad90d2 0x89436c4baf8452 0x1c3cb4bb18452 0x8425d9c7fd0016) (w 0x2c003817f02fa 0x84401d8b0882fb 0x2ece0068bb29613 0x5f25dac3971611))) (q (q (w 0x2ed4170417d801a 0x105a5dbc1cf176b 0x19ca20bc4810852 0x343c080070016) (w 0x10cc2da4bb98f02 0x2ef62fe8bbb8bf2 0x1c005800d0f35 0x16643864bbf9026)) (q (w 0x22ac2e8470d8802 0x2f0e04884909783 0xa5429b81fd05b9 0xb725e2c1d30f1e) (w 0x6f41084bc784fa 0x2eec5bc4bc98382 0x2dea5bcc30f0a92 0x10a42094bbb861e)))) (q (q (q (w 0x16d650c85b48827 0x14da50cc54f1631 0x2f360e88bcb8a92 0x16ca5e3c277178d) (w 0x126c3b445b38b6a 0x3b43d345b58932 0x1cf25e7c7f901e2 0x15e25e8c84d08be)) (q (w 0xf6c4564bd39492 0x126c3aa48ad82aa 0x15042ba4bd58ff2 0x1940de81ac97af) (w 0x36c05b4bd98422 0x13c41e3811c97b7 0x3b405b4bdd898e 0x2f7e24c8a88816f))) (q (q (w 0x16d43ad84ab109d 0x1ca42cc87248b6b 0x2f862cc884a8e53 0x2f8e078803d05c1) (w 0x17e257ecafd05bd 0x22a40814be58b4a 0x2bf65f18afc9153 0xd1a5f1c1470e21)) (q (w 0x75c5e34be78602 0x45c1e5804c97d3 0x75c29d4beb8226 0xc045e4817c97db) (w 0xd6c26b4bef8606 0x16d44d24bf186b2 0x293e5f88a4e934b 0xd1a5f9c2c30695))))) (q (q (q (q (w 0x104a5f4c30117d2 0x104e2ca85c10902 0x120611582271771 0xf0c49c84bb09a1) (w 0x2e8a5fac433099a 0x117c3964bf783a2 0x2fee0e0857497f3 0x2ff602980570ce5)) (q (w 0x2ffe11b823d1771 0x27d2600c3070689 0x17f2593c541164e 0x17e25fac5f917ea) (w 0x28b2601c5af0616 0x17bc2b94a2d8a4a 0x30160ab872c8bdf 0x13b2603c52517ad))) (q (q (w 0x15042fc4c099492 0x30361f481709817 0x3032607c3f506c9 0x30462bb8c0d87ca) (w 0x1cb2609c4990ef5 0x1db260ac74d0296 0x124c2fe476d88ae 0xc940c88326982f)) (q (w 0x133418f85fe864b 0x201422b8734864f 0x232622988c89833 0x23243a4845510b5) (w 0x22fe45f88309837 0x307611482bd0695 0x307e60d88bf1079 0x2ee2610c03d0421)))) (q (q (q (w 0x2ee2611c3170626 0x2ee2612c23b046a 0x1cb2613c2c30582 0x4cc5c84c298152) (w 0x1a5632686949857 0x237438581590ef9 0x8cc11c85a091bb 0x30be25a88c2985b)) (q (w 0x118627884610c9d 0xa12618ca3509e5 0x17ac04982450b2e 0x19ac4b1810705a2) (w 0x1f72619c2f90c4e 0x1404376446388c6 0x1e3e280878e8ddb 0x2dfa27bc50109ed))) (q (q (w 0x23c20b4b7f8866 0x26ee46e89ba882f 0x2ff245fc8c9117d 0x169c25b48c980b6) (w 0x1b6600686d8896f 0x286204ac3e30129 0x64c5e24a198326 0x2de60c88b78978b)) (q (w 0x28c2341c3510d05 0x11545be4bfd8b7a 0x18e61a7863896fb 0xc9a1dac1510769) (w 0xd643d543278326 0x1bde27d86f68f57 0x2c6210ec46b0439 0x55c4a24b198326)))))))) (q (q (q (q (q (q (q (w 0x30d62c989e2928b 0x1cd25d9c7fd1765 0x30e63eb8c37814a 0x278261dc2ff135d) (w 0x36c5f54c3d894a 0x26e00483130136 0xd125f5c2c90689 0x2fc46044c3f8576)) (q (w 0x140c28285749883 0x31160c681aa9887 0x992623c1a71335 0x1400e82990b86) (w 0x312606d8a0884cb 0xa62625c14b0ead 0x5b43854c4d8142 0xcec2fc4c4f8efa))) (q (q (w 0x2af60ae8abc98a3 0x19ca373c6e71531 0x1cb254cc06900c6 0x308c1a34c5382aa) (w 0x315e17c89e098ab 0x316629b80c90aa5 0x2ebc005800d0d19 0xaec5d7c229044a)) (q (w 0x1aea62dc861102a 0x21b4003800b001a 0x2104081883098bb 0x20fa630c85918bf) (w 0x14d2631c83b0b32 0x75c5da4c658ade 0x22ae45585d298cf 0x25ca634c08701f9)))) (q (q (q (w 0xc040be4c6b85ce 0xf8c0154c6d8606 0xae29883d30ad6 0x31be2bb83cf0a69) (w 0xb7a015ca570056 0x6ac14c4a57810e 0x2bd2638c005010e 0x8ec50a4af58a82)) (q (w 0x31ce2008580942b 0x2e5a63ac4570e59 0x28d263bc54f0b66 0x129457d4c79898e) (w 0x21a42cc887095f7 0x16645d6486d90da 0x2c00686bb1262 0x60a436c86d000e))) (q (q (w 0x1404003800b001a 0x31f612886d898f7 0x31fe43f859910f5 0x32063b384a51099) (w 0x320e3b284a51095 0x3f2642c5990fd9 0x10e1cb82e10086 0x1a7a211c4230fb9)) (q (w 0x146c2e744eb89d6 0x3dc5e182de990f 0x32261ed84e09787 0xb6a12ec25d05b9) (w 0x2de2645c30501c6 0x2de618181d304ba 0x22ba646c4570205 0x120c0214c8f87b6))))) (q (q (q (q (w 0x324e24082109923 0x14da64ac25b05b9 0x278264bcc5903f2 0x24044f046db8db6) (w 0xf942bc490189be 0x326e1828c149933 0x1e1464ec5550f05 0x1dbc0eb8c92993f)) (q (w 0x1dbe0df87830ab2 0x15e429e83d51605 0x327c11d876f0aea 0xc045dc82e71936) (w 0x1e2c3be84ab0606 0x1dbe182874d060e 0x1782649c3a30d41 0x273a5bfcb7f09ce))) (q (q (w 0x273e15484570152 0x31ea64dc24b0519 0xb7a650cbc71792 0x343974ca38616) (w 0x1d0400387410016 0x29b653685fa994b 0x30c1fd89a905a9 0x24ca4d4c48d090e)) (q (w 0x1c0bf41b5836a 0x3143ad4933801a 0x32a60bf89f0994f 0x31ec006800b000e) (w 0x302c28385af1957 0xb661a2823505b2 0xc5418c8c7b1951 0x15cc272846e9953)))) (q (q (q (w 0x140c282894b0bc2 0x11be1ae850706c6 0xc6418a85bd000e 0x11bc0054cad85b2) (w 0xc6418a85bd1952 0x32654ccad05b2 0xc642de8ca908de 0x301a16cc2d9062a)) (q (w 0x18c216cc2d90476 0x354653446f8dbe 0x15046288574980f 0xb6616c85dd0bb2) (w 0x1a322ecc30705b9 0xc1c2fc45dd8ab2 0x329e621817c98a3 0x32a60cc81cb0421))) (q (q (w 0x32b639d811b0fb9 0x32be05980a50e75 0x1d0a658c559106d 0x15644234cb38ab2) (w 0x32de2ac8874996b 0x1e9a65cc55910ed 0x32ee005800d000e 0x1c743ae81470e7d)) (q (w 0x53c0a58706997b 0x45c01c804c997f 0x3545c84039823a 0x32c06a874c823b) (w 0x330606387549723 0x1cd43b980a70fe9 0x118e65784629987 0x684662c0a50e85)))))) (q (q (q (q (q (w 0x4ec09f871c998f 0x332e005800e9993 0x1a3265dc8531975 0x2c0068ccd800e) (w 0xc541a34ccf90c2 0x334e154874299a3 0x21da5d6c00d1759 0x15e266ac7ed0342)) (q (w 0x229c6154cd787d2 0x3366059828e914f 0xd2266dc0c51855 0x74c5e54cdd82c2) (w 0x337e44788ca9797 0x1cfa670c01d025d 0x4f419a4ce3827a 0x338c4074ce58546))) (q (q (w 0x33a610c899699cf 0x1e0a5b4c40116d1 0xd22675c743027a 0x8cc1a44ced845a) (w 0x986130847a99df 0x33c63ee846315fd 0x4c40b58b771015 0xe242bc84f30426)) (q (w 0x2362679ca410716 0x20bc33a8779111a 0x4c425a8cf302be 0x33ce520838909e6) (w 0x314090878f08c5 0x59444d87790a76 0x23145bb880b045e 0xbe42f687030cfe)))) (q (q (q (w 0x14f43218cf30eb2 0x30242498213070e 0xe2427980730262 0x29041b2838b0af2) (w 0x276a090c8351492 0x2bf4097489b85f6 0x2bf63bc80df13b7 0x33ce25484a70d15)) (q (w 0xb7a1d4c3a90a75 0x118c3bc4cf584aa 0x33e6243882e99ef 0x276a67dc0e31209) (w 0x1cea67ec0df02be 0x9644824cff827a 0x340e0e582d49a03 0x1382322c64502e9))) (q (q (w 0xe8c12c4d058932 0x34264a2873a9a0f 0x276a685c3a308e5 0x343618280df02ba) (w 0x10442ca85330921 0xdec0f486ce8a67 0x137c2f6841b0756 0x242c37c847909c2)) (q (w 0x98433786690d56 0x126406a898b05a6 0x14ca20dc14505de 0x339439d4d0f81ca) (w 0x344e3348d118cea 0x343c41780d505a6 0x1de440582ef0fba 0x3443004d0f8396))))) (q (q (q (q (w 0x345e2aa88369a2b 0x344a68cc5551365 0x12d45874d1b85de 0x346c16980d5105e) (w 0x190a587c1cb05de 0x1a448246438746 0xc943fa81d91a1e 0x7cc2f183230506)) (q (w 0xc8e68982ce8507 0xc963ee880b05de 0xa0c41d824b0645 0x1fd440582ef0fba) (w 0x20e2141c1cb0ef2 0x2bc09443238aaa 0x223433482d30c16 0x26bc22e867519e6))) (q (q (w 0x20f44ae8943066a 0x1f743ce8833103e 0x182e405814505de 0xc9231dc63b0d99) (w 0x1d62192c83b0496 0x1b365878d1b16e2 0x241416980c30a65 0x19d4034882f0cd2)) (q (w 0x5142aa83350836 0x202c1778833103e 0x106e4ae81d90396 0x1d6441784b51439) (w 0x2fc5408899089a 0x19e4049888d0c42 0x4f467282850cea 0x1f7439d82c508c6)))) (q (q (q (w 0x202c177895d1016 0xa1629886a08127 0xf942bc85770a4e 0x20e4049863f0456) (w 0x106c41881d10aaa 0x16ec2be89b30ef2 0xbbc36687dc8127 0x165c30588311016)) (q (w 0x1de42dd80930396 0x72c3bc87dd064a 0x8ac113863e8127 0x1fd41418092858b) (w 0x20bc06a8a868127 0x482141c3990746 0x4861f286a106b6 0xc962a1839f0a71))) (q (q (w 0x17b4249849919f1 0x14ec29c85910a7a 0x19dc49189630506 0xbbc0a283350cea) (w 0xdcc2968a308507 0x12741fd86830b2a 0x2b4c23e82490942 0x15f4334892305a2)) (q (w 0x106e06a83990b76 0x28ca299c2ef1a21 0x12743418a1d06e6 0x11f412484930942) (w 0x248c20d82d115a6 0x20bc06a85330cd2 0xf9409083990746 0x20e419282831062))))))) (q (q (q (q (q (q (w 0xbbc41a88330aaa 0x16ec4ae857d1366 0x4863bc880b0fba 0x20bc06a8d1b05a1) (w 0xbbc4f1853b0746 0x1f74405883b0496 0x106e1f384f28507 0x48609082830ef1)) (q (w 0x2872141c4630249 0x198c4d7844d0926 0x14ce41d85e318c6 0x24e3fa80930241) (w 0x1c64090c1530e75 0x52439d460b80b2 0x1ac04946cd8eb2 0x664231828e8127))) (q (q (w 0x245416981cb1506 0x236431786310cd6 0x118c44c4a3381aa 0x2c3e33786131507) (w 0x28ce3fa8a330fb9 0x258c1698b6d0bd9 0x30c093862f0cd6 0x104412c84910926)) (q (w 0xe8c0348063120a 0x155441c8a33105e 0x28ce2be87f51366 0x24a0ecc1d90a75) (w 0x2382519c7791466 0x1242470c49914ba 0x24142088b7181ca 0x20bc1d1806900c6)))) (q (q (q (w 0x1cec2318c1f11c2 0x5ac0b388310e32 0x155441c822f0692 0x23862be85bb1366) (w 0x28cc17382f90eb2 0x28ce3bc80930fea 0x230a67cc3170c7d 0x3143ac84b502d6)) (q (w 0x1eaa461c8350186 0x28343ee47ab87ba 0x49a506ca330afa 0xdec31c4a33918a) (w 0x138401a83ab07fe 0xb54543847909be 0x2234335897d0d66 0x20cc24c8a830c5e))) (q (q (w 0x2a0e06a87dd0496 0x1f741258b0f05a1 0x33c2587c7f501aa 0x1d640b583470536) (w 0x20c458782e705f2 0x2a0e3fa80d51506 0x8bc587cd171071 0xb3c65486029a1f)) (q (w 0x18bc318866b122a 0x1f7439d846311d6 0x34463ee824b0c07 0xb4433786130505) (w 0x343c68888311186 0x20bc3fa87dd0496 0x32b2141c83b1506 0x20ec12583450536))))) (q (q (q (q (w 0xb9c68787f50fba 0x33e2141c7790506 0x9fc08b4a838626 0x28341414117868e) (w 0x4fc39d40938126 0xb4c494812a941b 0x4ec02e871899f3 0x4ec39d4d118e76)) (q (w 0x346e11687191a27 0x24e0498d110ef1 0x230e06a88c3105d 0x323e4188c1f191d) (w 0x24a682c3db1a09 0x281c672409380d6 0x1f7439d84630546 0x202c1778093048a))) (q (q (w 0x1802503c7790fea 0x1ac5034d11815e 0x34763098126940f 0xbe40628a6505a1) (w 0x180e68786029a3f 0x1d6430182e711c1 0x9143bc8a0d1a3e 0xa0c50387f50126)) (q (w 0xa0e3bc8a07141a 0x180e46186d30249 0x8a411282770c7d 0x180a13bc349068e) (w 0x5ac231827705ce 0x281c04982450fea 0x1b4e14188310ef2 0x20c450384630c05)))) (q (q (q (w 0x1d6417c87790506 0x24c12287f50da6 0x1f74231828c8c07 0x230c168866d122a) (w 0x9dc1a582e70536 0x20c430181311a36 0x9143fa87790506 0x24e0358a070126)) (q (w 0x8ac13bcd191071 0xc7c31f42838afa 0x169c2cf4603863a 0x15dc1c884cd0bee) (w 0x15f413b88350a82 0x17de524857684ef 0x71a369c5a70be2 0xa0c30148c3803e))) (q (q (w 0x20f2470c83f0c07 0x17ec2cb85a5137e 0x226441784bf11c2 0x19d433c888d113e) (w 0xa8c41f88310672 0xa0c31f48e18426 0x17f42fd81f90b52 0x20fc47084c90c06)) (q (w 0x223461542838fba 0xbb406283310cea 0x1de410982830eb2 0x20fa141c7dd0546) (w 0x118c141809304ee 0x24c405873b0ef2 0x19d467242778fea 0xbb40628c2b111a)))))) (q (q (q (q (q (w 0x1fd439d82770eb2 0x9de3bc880b0fba 0x20dc2aa8bd71071 0x193c2764283837e) (w 0xec404b86828663 0x42408380490e1e 0x271a024c62712fa 0x9dc41d41078aaa)) (q (w 0x9de3ee87f50496 0x1f7439d82a31959 0x9de13b87791016 0x49a1d8c52317a5) (w 0x9da301c675111a 0x1ac405877919fe 0x2d7423584ee84ef 0x23860618d028d07))) (q (q (w 0x17ea503c59713e9 0x17240834b5d8b4a 0x32b62a08390820f 0x340e33a86691415) (w 0x323a68cc2310e31 0x9da647c5fb0b2e 0xa042fd4d0f9a1e 0x34860e28bd69a37)) (q (w 0x18fc6908c8f1071 0xa6c16487191a36 0xc6c1a4834502ce 0x283441e8093107e) (w 0xd12647c2771062 0x15da68dc3151a36 0x28cc2a086bd1582 0x2b063fa80c50936)))) (q (q (q (w 0x10ac2bb83cf090d 0x2b0441789f50be2 0x1382215c831141a 0x28cc35e805d16be) (w 0x2b0606288310936 0x30841d180691a01 0x18fc560882f0506 0x20c45068d1b0632)) (q (w 0x1d6468d842b1072 0x20fc13b8d0f191e 0x229a141c7f50126 0x17ec2cb873b183e) (w 0x1d64062883d0fba 0x1fd4049883f191e 0xa0c13b83450536 0x1ac3bc42839a1e))) (q (q (w 0x27d2141c2830857 0x20ec41b83230da6 0x1fd4062883519e2 0xaa418d87590266) (w 0x343c049883f0e76 0x1f7441e82770506 0x165c64346d38ef2 0x227c2fd88371072)) (q (w 0x30ac16386311a42 0xd14049883f1a36 0x1cec3ee883d13ee 0xd240b58759018a) (w 0xa0c13b8d0f0da6 0xa0e03587f50ef2 0x226466d8b61105d 0x307c26f86bd118a))))) (q (q (q (w 0x124c3ee873b08c6 0x20fc3fa8a0d1062 0x10ac41882830126 0x298c67880488857) (w 0x30ac23181330c5e 0x124c3ee88330ef2 0xaa403580498e76 0x20f43ee82e70e76)) (q (w 0x20d449c83730eb2 0x1fd42598a53105e 0x24c41f842b0992 0x25c20246d38506) (w 0x11c0c281050d0e 0x20dc12481a3033a 0x2454387828d051e 0x18bc318862712fa))) (q (q (w 0x118c67882f105ea 0x12439d87191856 0x4c40b2816d0ef2 0x294c369834913ee) (w 0x12cc3ac8373105e 0x124c21584c91272 0x20cc40f8d0f0506 0x1f743fa879d106a)) (q (w 0x20f413b8093107e 0xb640838838808f 0x24c41f8277008e 0x12618c863e808f) (w 0x11c049ccb10f85 0x8f 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(11,19109721485375914416294164928141738016),(13,8597119583838905966732),(16,14564114486),(21,40047577727484969844612152770513993862),(22,1425454),(25,511805285337479959051515661745160391819330),(28,544755279439118145865691332752),(33,65893947393870761792094364),(35,117660227911766),(36,76472454166387487000559702),(61,869298094524833937),(64,9335174022963675136160),(65,8117414157133615882380),(66,12987052816778589241376),(73,14362722390),(74,136905372827849),(77,477899565403894972799394144400),(91,968376734960574611),(100,15168282794),(124,599229175598864247485581377675),(129,12618090910408166268950),(139,66498041368793302982434970),(141,2066283061724913590297),(142,86441553675610017862246425),(144,963817603619627025),(145,29319845686869884500394006),(186,10847144907794660253702),(190,8412526042313250930856),(191,94018043199622),(192,98416089710726),(193,124804368777350),(194,14905419600110310195234),(195,95117554827398),(196,99515601338502),(203,23757373539),(210,1468229558448218118),(213,95668787273862),(214,100066833784966),(218,16617053857906804222971016431100248073),(220,128452205509049651562856456),(221,97318457368710),(227,128105319817350),(230,1342097980676988938),(236,124258371362955),(238,837765199746654346),(243,212523165492200682788326650029407069528578917757329434),(253,544755278406032920444406988938),(267,117269494144196338226946082),(269,299615645461891771489036132384),(270,75264561522086766345658570),(273,2271877479334687806636249575604240),(289,8855306449626147848336),(294,11289920813158069854226),(295,11289920815357093109778),(300,120960977551507),(302,1094478076094898346),(303,1094477525197996179),(304,27808651491857247890653210),(305,1089971177462849682),(306,6973707030560253460615),(311,37782510927659966457446429),(312,114859759342597481028821024),(313,517249969341432039186687935647780430217282),(322,1067470773391261867),(347,614054529363309102598229131288),(354,8892294512816187367510),(356,136351858475181),(364,139104932995265),(372,11806208973589042167833),(401,131955757473878),(402,16174915754),(403,9335151509361906786461),(408,1026944424864317652),(426,1017924578943811722),(427,14794739153262386675778),(437,136355079839911),(439,72846340947973834312122568),(440,128107467563142),(451,132506990485703),(454,7416487435123968778406),(456,132506990485680),(459,103366643761299),(461,181424519471114),(468,124259512172683),(472,75264524628598618456662192),(474,4612122915974116933661),(478,1121502422705299616),(480,1008906378531954727),(502,123708816728209),(508,1094495119531794579),(521,73753441132047226266411154),(523,133055739748507),(525,123709554950289),(528,12618090910408166268998),(529,1117010367546597430),(535,20771520163812818279267756103218511904),(539,1418702609883824188),(540,13557612625),(547,3247018808625517027353),(548,1135032465121534106),(560,8412728728488557338784),(561,117659958239255),(564,1121521666642092241),(567,3039519),(569,13960298631),(576,8892141388779454971934),(578,1139543211977171160),(603,1139544312226996437),(604,1026942225773822109),(605,1139536064883155144),(606,1135039062661112010),(614,1139536064882999453),(615,309519768837001462063827255318),(617,3547447),(618,14698545350),(620,9187582063123053093072),(622,1026942225639629000),(629,1013429227532927137),(634,282280554095039643588122443794),(635,1859799),(656,13282160193960348811304),(660,136355549880488),(661,136355079848104),(665,329433378736913490165054197695736468406304),(671,1639371844329504812),(675,1062973769357050028),(677,125359158403281),(681,1135039063399170220),(685,222108865839150),(691,931027628072796158036596424736),(709,1441255788969852960),(711,120411087569097),(719,132506453704913),(720,819754099772031030),(721,921139219441970303187357958226),(725,37783211944479808718897181),(729,9150688575525389566132),(730,1135026963334570077),(731,8412701696994047139994),(732,27808651550416138681237526),(748,1139516821147631786),(750,80273610948655),(759,9335156015712461103312),(763,8892393618399490113712),(768,14351864145614343323654),(769,176473763995674),(770,14315123789751604543522),(771,2312442300355490579888528234397714),(772,14942159955973048975366),(773,7895994680899424231457),(774,15089887040847405711394),(775,309521584070576447955929595929),(776,3481903),(777,3514655),(778,3547451),(779,37782916774058281973399612),(780,3481873),(784,3449113),(785,3547417),(786,560806112327559904653583697038207839625245),(787,3416349),(788,3514653),(789,3547421),(790,1049435481946013865),(794,9150593972441799458873),(795,3579060201952221806617),(796,3689727158897085054986),(797,277331515718200797126260490274),(798,132505581207753),(799,963869287847886934),(800,3187015),(801,132506252435591),(802,14352026281799475060742),(803,3350823),(804,3219811),(805,247603725590029681966163705866),(806,3350827),(807,125359426797777),(808,9335137994166253560008),(809,3186995),(810,3219763),(812,11326598117525976858630),(813,1589839395187032124),(815,2066283061724913590294),(817,309521584070535900715876286496),(818,14698619093),(819,3350841),(820,3383611),(821,3416379),(824,1711498158918041660),(825,711649014735487006),(831,3547457),(832,14647165200672710262850),(833,9187564041576979857568),(834,3318087),(836,14942313105852063088706),(837,15052993570294320398402),(838,80273610948710),(839,1089951383434608754),(841,139104597016749),(842,2711851),(843,1013416029702013078),(844,1080944184179867760),(845,9335151509363786260680),(847,119311374614730),(848,117661704470728),(850,194065950040090),(851,2842911),(852,16175087821),(853,3514715),(856,702641815480746012),(860,37783211944479808718872593),(861,1116972981198831736),(863,37783211994024354570240032),(870,963856087936147489),(871,277331515718236839119298248748),(874,11585118278274758623261),(875,1418702609883955260),(876,1026919683100868776),(877,13688047119174080364604),(878,3416435),(879,3449203),(883,1022606482201643603789332807767),(886,2040035),(887,11806208973589243494429),(890,1085489020191482032),(891,2454431560583041301546289728946210),(893,123709823778905),(894,117659959222418),(898,34759975017706602023346201),(902,37783396492986990186684445),(903,12765561280206010277917),(916,9298248963432396005392),(919,80273610948632),(935,190767415156762),(936,819708464468779062),(950,4464634531228745654297),(951,8265010643666361106462),(966,309514329630174497402702397472),(967,1859767),(969,819735405792378934),(971,837749804301860922),(973,864771402066083904),(975,14315123807345938333762),(977,981864992377716826),(979,1008886590141939808),(981,123709756719309),(983,1896081970556502072),(985,86441553801710807428620317),(987,76473708761178723719946440),(988,1135006073687965820),(990,846779546028163211),(995,9150404751430072582169),(996,102816284008602),(997,309514329630138468605683433504),(998,14020088505352482938909),(999,11584893080700599877643),(1002,309517654212968340240143351840),(1078,76171477310752275358351477),(1091,925712),(1092,8892375604000980631757),(1093,1966254),(1094,3383583),(1095,2629919),(1096,1445673074652561430),(1097,136354475065433),(1098,1292568831210160160),(1099,1117024664016519257),(1100,10551947470165694996502),(1101,123617277192009961460531234),(1102,1292568830941724704),(1103,3449209),(1104,3088705),(1105,36574286156377732283760672),(1106,8264979067335235330075),(1108,284755528881373903497283764246),(1109,36573843403009611417452576),(1110,36574175471427282584936465),(1111,36574286124865180886564896),(1112,13872496542763753201752),(1113,981886980193509403),(1114,2892063),(1115,3088695),(1116,1589803657770385434),(1117,1080943082252017745),(1118,36574286084320138245832736),(1119,123159664599129),(1120,14765744338),(1121,15637856423),(1122,3547423),(1123,66527299117113),(1124,9799082014),(1125,10551929453568162258970),(1126,8855419025868775497821),(1127,86441553801713007995387935),(1128,708131022280062442320593084447),(1129,8855139778499468304443),(1130,770202401591640094),(1131,12987016787981636935697),(1132,1288079525166710815),(1133,10551974509357860085791),(1134,1008893187613794337),(1135,1094477525801844870),(1136,1414224301640867890),(1137,11437526296992653131814),(1138,16443465941),(1139,130307229155533),(1140,8892375604000108110000),(1141,1288082823433150489),(1142,2515308503280075497729613917339700),(1143,139104596893867),(1144,2629947),(1145,1085473625686253728),(1146,8154325639884241059904),(1147,139104396050640),(1148,132506990739681),(1149,2028478672963555933725056765018140),(1150,139104396001482),(1151,2398346971950310744086),(1152,309521584070576447957808676896),(1153,132506252411040),(1154,963850593868234838),(1155,9187564043776204480729),(1156,9298010295746184970396),(1157,3514721),(1158,2892097),(1159,1445708812874547232),(1160,1085473625417785504),(1161,1085491219751575712),(1162,3449143),(1163,1896046233139855382),(1164,1292601819780579388),(1165,1292586425543950368),(1166,102816283836555),(1167,309521584070549411513952870417),(1168,10588976081698453446681),(1169,3383643),(1170,29319845736440270149992480),(1171,2842939),(1172,2580767),(1173,707150362641645626),(1174,940939013525403965817992208413),(1175,29319845686888028388589600),(1176,1134987379708313724),(1177,8412526040113959207050),(1178,1026944424931451089),(1179,1139536065151565984),(1180,1139536065151606984),(1181,139102919434394),(1182,29319845722916825407553568),(1183,14363001037),(1184,3383607),(1185,36574286084320138514333728),(1186,4464548965583463874585),(1187,19647073926779507122053142),(1188,1292563883072208918),(1189,16980418780),(1190,3449175),(1191,2810143),(1192,26599578080260235488083990),(1193,3383639),(1194,3088727),(1195,1292563883072307222),(1196,869298093920985248),(1197,1139516820342284448),(1198,9150548936445525671993),(1199,9150593984536427307062),(1200,2892119),(1201,3416445),(1202,64684652643872754857623598),(1203,16980418748),(1204,1139516821147631770),(1205,846779546229497995),(1206,105563787771968),(1207,102816149790886),(1208,129755929600175),(1209,1085473625686343855),(1210,18136064262251954405949466),(1211,986406526632845459),(1212,986388934446801043),(1213,9335137994166656278737),(1214,3416411),(1215,11806479223652350337056),(1216,1544785255830536218),(1217,1135030815182258288),(1218,1139543209829310624),(1219,7674737343057508827270),(1220,106115489988641),(1221,37781330205425513064038426),(1222,981847947531182163),(1223,1089990963436904531),(1224,1134992872366907451),(1225,837755299443515453),(1226,1026944424931295389),(1227,2398328957551801262102),(1228,8265123215508995563547),(1229,9150670557827808231592),(1230,837756402579324955),(1231,869297544702107818),(1232,132505715417264),(1233,9335169527061703000269),(1234,1135030266030686301),(1235,11806208971939372072977),(1236,544759813427198308464242081834),(1237,3383667),(1238,1715907196183052320),(1239,37783211921949166198521888),(1240,131949046661206),(1241,7651246166),(1242,102816753819802),(1243,37783396497499936804012088),(1244,963823652343128097),(1245,1008911880251637793),(1246,1693481561117065272),(1247,13872496542762679066649),(1248,132506722066608),(1249,9298275992726473170974),(1250,1008872843427455033),(1251,8053899350),(1252,963817603619823671),(1253,8053997654),(1254,7651115062),(1255,4464580488031405129753),(1256,963836846482661433),(1257,9298167940976341516444),(1258,136343804387383),(1259,8412728726288929980573),(1260,76171218835662161023672476),(1261,846779545021571226),(1262,711635265403674654),(1263,1139543212178481356),(1264,14020088512500852293692),(1265,1982691),(1266,3121467),(1267,15167873163),(1268,15167996043),(1269,1851531),(1270,11806461178466844147744),(1271,1589837195895308344),(1272,139104396001450),(1273,139102985822269),(1274,139104597450972),(1276,7084261359569871495198),(1277,16710811702),(1278,13651108582383788974135),(1279,1715922041670549530),(1280,37782916774058281436413978),(1281,9335079442422691348680),(1282,986406529451647123),(1283,139104395952245),(1284,824246703410593939),(1285,11585073225236054728730),(1287,1094495670428672202),(1288,29319845722928921511723030),(1289,15167995979),(1290,1085473625686335657),(1291,1288077325875019807),(1292,1139547061341249709),(1293,1026944424797208736),(1294,132506252443864),(1295,4612172457219889520669),(1296,1693481561116835896),(1297,1139544860908855483),(1298,9150449786876590481433),(1299,1094495120404332698),(1300,1026944424931451080),(1301,7084252354570109820987),(1302,1121528812326559913),(1303,1085481872359006368),(1304,9150670557827808493768),(1305,238046415151130),(1306,1026944424662982860),(1307,132506990682288),(1308,1121521666642092236),(1309,102816485294234),(1310,13872496542762007986201),(1311,113643639274792352479641625),(1312,132506252296390),(1313,106115020226720),(1314,1116994424628740273),(1315,9150454358654328406176),(1316,1085492869623087313),(1317,1117016417008984224),(1318,103366643802266),(1319,9298172442926029996188),(1320,139104060383445),(1322,13651153631026661310546),(1323,846779546229465235),(1324,1139544861244612796),(1325,128106058031264),(1326,1292586425544015904),(1327,10551929440923711389721),(1328,869289846577012881),(1329,27808651491856696322809878),(1330,173175229112346),(1331,1013430876196315281),(1332,693282995252667918627511648273),(1333,1292566082363932698),(1334,139104597278893),(1335,11806479192865420607517),(1336,12214255663),(1337,1085497268139204777),(1338,29319698144468883111936022),(1339,132505110650929),(1340,7626978365443625745080110658355225),(1341,134702725243050),(1342,29319698112917294823981078),(1343,3579064711049474465818),(1344,10551803340134145040406),(1345,7896075762190894997590),(1346,702640708921843736),(1347,12765709902292852490266),(1348,29319845736440270149648410),(1349,36573843362462369216593952),(1350,139103389311181),(1351,16980394189),(1352,16926990841650492131721238),(1353,12618009843415447429145),(1354,596758433233301074223644999712),(1355,11437445235497895346198),(1356,96217871826974),(1357,12214738998),(1358,3247018815222586794006),(1359,26599578080272879938953242),(1360,1094477526070411403),(1361,869298093987979421),(1362,16107618358),(1363,120960977551387),(1364,810743601982406702),(1365,13872496536165005320217),(1366,123709823385745),(1367,12215115830),(1368,1139544860908757171),(1369,3394610777814538117142),(1370,16242000042),(1371,8855306450176104865846),(1372,1292583676697788442),(1373,1094478076094881962),(1374,869295895300268189),(1375,1139547611231781084),(1377,1589839395724034140),(1378,819708464468508697),(1379,1085481872358973600),(1380,3514711),(1381,117661704454219),(1382,7121294492848293650486),(1383,1026944424461631688),(1384,123709756686541),(1385,12765561280205473407007),(1386,1049453075944235176),(1387,1085497266528559277),(1388,238046415151126),(1389,9335151509363786195153),(1390,11437373169657520209951),(1391,1288079523354763293),(1392,1697892797673570336),(1393,36573843362462369485094944),(1394,1139544312227045589),(1395,5829873742162616893457),(1396,106114683740217),(1397,123709354016928),(1398,869297544366366874),(1399,132506990280809),(1400,76473524235186243397812378),(1401,132504708784326),(1402,1139543211641413819),(1403,1103514961828012178),(1404,98416425320586),(1405,2535600816705940878192147867844633),(1406,64684468167415477423489054),(1407,284744042757759830836367278102),(1408,1139544860908806301),(1409,37782916796576829731733536),(1410,1135039062661095628),(1411,9298249016216001405142),(1412,792729753094414482),(1413,4464503924087350042641),(1414,14765744282),(1415,16107880534),(1416,12617969311018800898073),(1417,277331515718236839119298248765),(1418,2271889873848535090615370251567138),(1419,13651113095330674655303),(1420,1117025214578155693),(1421,7626953570371634206016490371997718),(1422,10551929440373620023313),(1423,1008859096780365847),(1424,9298023808193931870364),(1425,1085473625619144864),(1426,12765709898993713274909),(1427,139104395952309),(1428,9335169527061367455956),(1429,129757540491469),(1430,1558357077675171922),(1431,1139540462862213293),(1432,9335169527061367455961),(1433,9298023808193931911324),(1434,1085473625686147217),(1435,98416425255046),(1436,1085495067505336465),(1437,8412701700842472407194),(1438,132506319544525),(1439,1085473625417687185),(1440,139104395796679),(1441,1715924790516842528),(1442,37783211944482009621430304),(1443,11806208973588706598929),(1444,1139516821147566234),(1445,986391685037965469),(1446,1085497266528657577),(1447,73146911988722182323912850),(1448,8929066404872709161106),(1449,139104395927753),(1450,1085497267132694729),(1451,846779545692643467),(1452,8929215044004330766538),(1453,1089994819580379341),(1454,1139547611231649980),(1457,8892357587952868188320),(1458,15168397482),(1459,1139543211977023648),(1460,111829918476942290041921591),(1461,1139544862318362829),(1462,13556883499),(1463,9187564044325960188108),(1464,986403780672331923),(1465,11409399883),(1466,11806479192865622130720),(1467,11806479192865622065184),(1468,9335169500120043937965),(1469,8929070911221921120426),(1470,3579060207452397232153),(1471,616567288136508743590943850657),(1472,11437499272096421175334),(1473,7084346957107501006992),(1474,1139540460714762419),(1475,9335137996365880893652),(1476,1085473625619234989),(1477,9298240001317547622554),(1478,14020088512500852424796),(1479,8892393620597372199057),(1480,711654509138894875),(1481,1089992620221554834),(1482,120410079993883),(1483,1139544862318100653),(1484,842261101920100502),(1485,8412728729038245593245),(1486,9335174022963675209888),(1487,8855274911783164182555),(1488,12987070831177165439005),(1489,132506319167658),(1490,3209985700644520198175),(1491,623989789920938291659305222299),(1492,711622073411887134),(1493,8929021365024385925136),(1494,8929251051358054056050),(1495,8412584591307564245094),(1496,68915892971992665942253714),(1497,837768498281513018),(1498,846779546095444138),(1499,846779546095444141),(1500,810742502202261534),(1501,76473487157030168680571050),(1502,9335169527061367193780),(1503,864790096045736000),(1504,36574286124867380446691360),(1505,986399381686542483),(1506,102816753836205),(1507,102816753819818),(1508,101716571013289),(1509,139103389049005),(1510,139103388950701),(1511,8264857502583775559738),(1512,1117012560865607769),(1513,8892375604000980631728),(1514,8264979100320718872634),(1515,139104396050608),(1516,6826115059173484216479),(1517,968361891486474387),(1518,8301958174457740894356),(1519,37782510941183411468107802),(1520,8929205985121787617370),(1521,6715263390865646919705),(1522,1139547611231781052),(1523,869297544769216672),(1524,869297544567840928),(1525,9150454358654328373421),(1526,124258371461295),(1527,564558995558641345920847175850),(1528,1135028616763613340),(1529,1121502421899878560),(1530,9335115476167445512380),(1531,132506319184045),(1532,711635268088307742),(1533,1085497268139139241),(1534,8892393618398818992328),(1535,8892141388778314014750),(1536,1139516821147680944),(1537,1139547610761617589),(1538,711622071800832030),(1539,981870484633411611),(1540,8892357587952868196564),(1541,139104597450940),(1542,1085482419967213724),(1543,8892357580805304320145),(1544,8892393589807892381852),(1545,8043492053604476100638),(1546,711654509541335070),(1547,139104060145757),(1548,1116994968142667834),(1549,136354474958935),(1550,869295345141883040),(1551,136354475982937),(1553,7121294485151041167390),(1554,8892199937224012447774),(1555,9187347845151808798750),(1556,711616573571579927),(1557,10551785325185745502233),(1558,7121262966551994310710),(1559,8412728727934975844506),(1560,8412728725739174199456),(1561,69289822828910869351608530264234631194),(1562,1859763),(1563,837701420219359255),(1564,837769590141607959),(1565,37783211921949165929889821),(1566,114852565094406981922816029),(1567,869298094457921712),(1568,5111763976136230234897721209725084),(1569,16175112368),(1570,99517480624262),(1571,614091105974070521880817033383),(1572,824246703410618515),(1573,7084252339176946802713),(1574,828762948696850455),(1575,7121168378859754864656),(1576,1139544861982597307),(1577,711622069653323793),(1578,58337459954917691727519774),(1579,114852565094406981989916701),(1580,1135039062660710570),(1581,6826119563322866843712),(1582,1116991675178483832),(1583,846818694760842776950768074774),(1584,846824135148410040490903928854),(1585,9298249001915302977622),(1586,1085491769037635761),(1587,103366643810479),(1588,8043492070650799120522),(1589,1085473625417834557),(1590,68915893012529460567990440),(1591,132506990690480),(1592,55617340012340322191499411),(1593,13651113095330339184727),(1594,711635267551420446),(1595,76473708765689468830515373),(1596,8412728729038313152669),(1597,124806650757288),(1598,8412557571359201657000),(1599,9298249016208954138736),(1600,9150566931049000927325),(1601,8929206002164486258781),(1602,9150404784419448447030),(1604,12987016787981905428497),(1605,7121285483450149871763),(1606,103367622207080622914215958),(1608,547230857286301562250231775387),(1609,120410886242504),(1610,846779546565165203),(1611,1135039062660751530),(1612,132506722246832),(1613,11437499272096421175318),(1614,10604126238),(1615,16107421726),(1616,8375664084311025746090),(1617,1139513522210095258),(1618,98967590600728),(1619,8892141388229699272872),(1620,96768767647783),(1621,9335137994163635978408),(1622,139104395796656),(1623,117651435413527),(1624,14362001455),(1625,385048),(1626,14630469679),(1627,16241279023),(1628,16643981359),(1629,1008905284121591904),(1630,1008892088102420513),(1631,79171347030045),(1632,6862891406993494630427),(1633,963872585442344983),(1634,56078784258071),(1635,247723820646129687),(1636,1008885483583037465),(1637,564555065922452710034360025104),(1638,68915413320611903080317030),(1639,98967590600806),(1640,1139516820946329760),(1641,66527299051575),(1642,1116992771199459367),(1643,132506721845393),(1644,11437373169657520111647),(1646,869298093987979409),(1647,11843201538727830872090),(1648,87971601793159),(1649,1008859097451470879),(1650,11806208974138932191257),(1651,1008911876089978911),(1652,19647110815760756311769105),(1653,86868264230945),(1654,869298093920878737),(1655,869298093786661009),(1657,123315045737123898500644930),(1658,846779546430816403),(1659,963870386419318807),(1660,2213875024314985824278),(1661,64684431138816591129526358),(1662,1013413282802032797),(1663,963817603619627039),(1665,11843327642267988451354),(1666,106390084321065885076029457),(1667,14765744275),(1668,64681995898348245719982140),(1669,14698545287),(1670,106115422740637),(1672,963137299869344482792256454666),(1673,963817601472126993),(1674,963137300016918435382201303046),(1675,14362222678),(1676,8892294511166784978960),(1678,235847391895578),(1679,4611951758295341195293),(1680,1139543209292464297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546772,get4 s2546772 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546772 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x268404bc3c906c9 0x227c4de41058aee 0x92646288d8820f 0x345213bc23f19ad) (w 0xa0e30280cd819a 0x326a055c0ab1a21 0xbc615489bf116e 0x17aa17ac2c1068d)) (q (w 0x28e448944058932 0x1a1e51c84f28857 0x1b4e26184c70c9e 0x13c427984c71471) (w 0x30c0508696914f 0x26f62d6859e916f 0x1f0a024c3150091 0x169c2fd49f78aae))) (q (q (w 0x294e2a08576941b 0x2b060b183f709e1 0x104a5afc42d0209 0x1f72209c595011e) (w 0x13ba4e4c80b1392 0x170c0234b619272 0x307c0ab86629843 0x20ec41e88310e76)) (q (w 0x1fd441f82ef1842 0x14e2610c83d13a2 0x2dba643c1f103f2 0x15462bb85790aa2) (w 0x15441f7c3ef181d 0x8f411b863e8aa3 0x11c2df8c2096df 0xf3c54a4c0f9016)))) (q (q (q (w 0x308641e829b183e 0x2841738b850531 0x2c9c2498a6304c2 0x11c11582090c7e) (w 0x1fd406a81cb0a82 0x2e141e78a52970b 0xe641d1882f1842 0x28642a089f10a6a)) (q (w 0x2e163bc80470f1e 0x3482610c27d0bf1 0x311c1084c8f8456 0xa061408c20988f) (w 0x2fd25c2cb851071 0x27c2610c5770722 0x1ac5c24cdb93c6 0x11a5c2cc0f1016))) (q (q (w 0x1f0c68b8b850b7e 0x202c41889b91962 0x170c4e885329373 0x1fd417789b9008e) (w 0x20dc191883f1016 0xc8e02385bf107a 0x155441c8541146d 0x82c4f84533906e)) (q (w 0x1554299883913a3 0x26e402388370f1e 0xd92191c0930646 0x48468c45338a4e) (w 0x240c57581050126 0x20d409883e509e2 0x41640583231372 0x26e62618a49114d))))) (q (q (q (q (w 0x1de251bccff0ef1 0x20e44fb8cff0c16 0x4164058323020a 0x33ba090c1211015) (w 0xaec15e863f0092 0x122191c047020a 0xc8c1a3834b0472 0x16643b44049820a)) (q (w 0x196412743238eca 0xcd42f285d08c17 0x8644f646598dd2 0x1616200858493db) (w 0x137a0eac1d516ad 0x7cc1954b578bca 0x110a5c2c2df05ca 0x182a607c34d06a2))) (q (q (w 0x15e203ec17900fa 0x255c465460b8a4a 0x86447f49578166 0x22a624c88a899e3) (w 0xfa4292823d0af1 0x2cae1e48b2a847b 0x1f1e4ea87c70e65 0x27564ea8a250e6d)) (q (w 0x30a2455c4991155 0x2e8a512c43b08c6 0x2c4994ba383a6 0x1ecc24d8a5c9267) (w 0x3400580fc94bb 0x34062a0887c9853 0x1c425d6c8691759 0x864687c727054a)))) (q (q (q (w 0x1e2a688c337066a 0x31c4244c139826 0x30a41724d158ec6 0x231456f4c299266) (w 0x346e10282d49a33 0x19d41698201066d 0x806317888d0cd6 0x348e17780d511b2)) (q (w 0x349627f84fb0b99 0x349e41780b30fbd 0x2c4a694c5410bf9 0xece2f385eb0766) (w 0x245a589c3770349 0x33ea48bc6310406 0x1b646144cfb81ce 0x34ae44d8cf29853))) (q (q (w 0x332e003800d1995 0x1e9a696c0d50fad 0x1c22697c0e701c6 0x174a698c15102b2) (w 0x2ee2699c2a508a6 0x18fa69ac30d0612 0xa9462e4d378612 0x343584d398b42)) (q (w 0x1a6269dc00b000e 0x34f60058007001a 0x34fe12584010b0d 0x35e06b80d90c11) (w 0x31da304c1f11265 0x3140934d418632 0x346668c86ac9a87 0xc5618c831518f5)))))) (q (q (q (q (q (w 0x246c56f4d458476 0x50c3844d478936 0x23643c54d498272 0x2b9c3854d4b900e) (w 0x4e45404ae79a92 0x353628285469a93 0x297209ac1350eb9 0xc0c6774a5d8272)) (q (w 0x353e11a834499df 0x35463a28157102d 0x354e0a2813f0e6d 0x1e8a602c1451809) (w 0x3556006800b000e 0x305409f81390e55 0xd1411f8170982b 0x219469e4d57868e))) (q (q (w 0x35564228d549a7b 0x2012666c00b1999 0x24cc2ec4d5988be 0x35764b38c7d1ab7) (w 0x1c22665c71f1995 0x32fe65f872b02aa 0x357e652814b1a75 0x35863a5845f1109)) (q (w 0x1d9a6accd590e69 0x115441f4d638956 0x8fc69e4d658e96 0x358c4424d678466) (w 0x8e40b38bf29ac7 0x314e0a18c529ad3 0x314c385813f0e0d 0x244615e891098a7)))) (q (q (q (w 0x1d7a6b5c4550e85 0x357e6af8ca50296 0x20fc41e8c630bd5 0x46421a809e8bd7) (w 0x8cc1a1409f8226 0xe8c1aa411382ce 0x1e3c1a1c9eb0467 0x15643c1443583fe)) (q (w 0x35b6053812898c7 0x35526b7c55910f1 0x2cd26b8c3170626 0x126465a4d7382ce) (w 0xc6c03d4d75886a 0x35de56c86bc80f7 0x35d44418705109d 0x29c09f8d7709be))) (q (q (w 0x10d622a84350b86 0x151a6a0c1911a81 0x35044f18d758a82 0x40c4a788989af3) (w 0x222c0ff8d789af7 0x16fc2e184351afb 0x2d2c6ab443583fe 0x31f449982bb0602)) (q (w 0x14d429d85050a8a 0x10d426d878f0746 0x35fe3c78b069697 0x2d2e2e1843b1696) (w 0x1ea4412842f10e9 0x1564217c84710f2 0x2124454887a9b03 0x2d2c6c04d8390fe))))) (q (q (q (q (w 0x2d2e22a813f0b86 0x2c9c1a3810d1aad 0xb7416f89330576 0x259c16c8d4118fa) (w 0x2d2c2e1888b060e 0x2d2e26d81ff086a 0x5c459c85271925 0xd2c1a28305181a)) (q (w 0x136c6bf82bd0476 0x4fc2e18d810876 0x2ce621a8b4b08aa 0x30046a0c23b1115) (w 0x2d2c15e84351672 0xe64531443583fe 0x2d2e6a5884e9673 0x213a089c3170225))) (q (q (w 0x29826a5c80701aa 0x17146584a6182ce 0x16fc41e4435886a 0x7fc4454d578b8a) (w 0x1c8c39488b09aff 0x353a394c7271176 0xc643494d4f8632 0xc6618c85490b66)) (q (w 0x318a2a4cbd50fed 0x22e426f4435886a 0x10d621a8cb28b67 0x1a4e54088990eb5) (w 0x34ea3adc17f0a75 0x114c35c475f8ebe 0x1d8439088370b32 0x124235cc87910ea)))) (q (q (q (w 0xb5c45cc48d13a6 0x2d624e9c3a30a76 0xe861af83a1097a 0x3f42a084830a69) (w 0x24cc6388041164e 0x2e2463e85d905be 0x20ba020c30712ce 0x20ec3ac883f125a)) (q (w 0x1af430a8d810fea 0x1ad44b186b31246 0x307c26d89a509be 0x1c2ee4bd589b6) (w 0x8ec2a385050016 0x2af41a3834b062e 0x278c0ff815d1892 0x8ce03082328a8f))) (q (q (w 0x32fc4f181ff17aa 0x17142df854717ab 0x20e22a3c5c3086a 0x222a638c74508aa) (w 0x1fd22a3c1ff0a8e 0x1d6269dc73508aa 0x1a326c2c72b08aa 0x8fc4454d878aaa)) (q (w 0x7fc2a381610696 0x5745ea4547886a 0x151c15f85c3086a 0xc5c4794d898b8a) (w 0x15644308ccc91e7 0xaec21a8c4911e6 0x33362a38d89057a 0x170c6668bd50869))))))) (q (q (q (q (q (q (w 0x17144458547057e 0x151e21a805b03fe 0x2a625eacc8d1aa9 0xa1c5124a9980d6) (w 0x333611c8d66944b 0xc625d7c861175d 0xd8444443198322 0x99600f82649113)) (q (w 0x26a52bc08914ad 0x310c4cd409b8322 0x31de0c88c769337 0x18ea367c4fd0d9d) (w 0xd6c1d8463b89fa 0x33c60a08cf08763 0x23a2674c14119d1 0x4e468f48e99886))) (q (q (w 0x15460c985509acf 0xca648cc9105c1 0x57404d40339a4a 0x2d7e6218b5e8137) (w 0x9ba2a8c2370aa1 0x4e46a3426f82a2 0xe8659e83a08273 0x19c5e1818105bd)) (q (w 0x27ac1d083a313a6 0x57426d85c313c6 0x274e2a3843501ea 0x24ca6a3c03f01f1) (w 0x8ec128855910c2 0x2e241a282df05c2 0xb9c6c085ea9713 0x137c35a89631712)))) (q (q (q (w 0x4c40ae89d3134a 0x151c2e185bf183e 0x1b624e9c43509b6 0x267c29b82dd0a0a) (w 0x10d409689d2933f 0x2f1449982dc93a7 0xd0419e8c43052a 0x151c4e982bd0576)) (q (w 0xf241e1857a93a7 0x274e2e289d29713 0x8fc62e85590d71 0xb9c18283010476) (w 0x1ae659183470696 0x2f163af8d5f1741 0xa4c01b817f05b5 0x3124097809f003a))) (q (q (w 0x242c5e280df060a 0x21b460f85d10de2 0xaf415d87b918ba 0x170c2df86b90536) (w 0x274c59184db086a 0x5fa01bc5c50a8e 0x35fa04fc0b9016a 0xf6c3944037806e)) (q (w 0x20e463f8a3c8173 0xb92149c74510fa 0x351c04f82db8302 0x3d40978a09003a) (w 0x1ac40a5872e813f 0x7c46a08c7c87b7 0x259c0ff8b4905be 0x13422a3c037060e))))) (q (q (q (q (w 0x14d42fc83bf0b62 0x8ec2a08af51266 0x2de44f1888b13e2 0x136c0ff854701ea) (w 0x10d40ae830712ce 0x10d62df80371802 0xb720fac1f51265 0x2ef40fa8295852a)) (q (w 0x10d415e82bb057e 0x10d601b830712ce 0x2de42a3c6d91ab5 0xd1c1de82bd0576) (w 0xdc1838967086a 0xd641e18a30886b 0x17f42fc843309a2 0x7fc6be46b9832a))) (q (q (w 0x35fa21ac435006e 0xde01b843505b2 0xda21ac2bb19a1 0x155442a40378b86) (w 0x274e2ac88548e53 0x16025bcc03702ca 0x227c21085cd0a16 0x1be437f89531356)) (q (w 0xdc4e9450b8802 0x1d8457d8742978b 0x2bee4ce884710f2 0x111c423836709a9) (w 0x1e0c3a183e50e0a 0x334665b8d7f0ab2 0x32c466884571965 0x4c45e28cb919a3)))) (q (q (q (w 0x2de62df85c316f2 0x1e9a540c0a71501 0x2bac2384d41809e 0x1fd26afc4f31ab7) (w 0x24b44244d7d9832 0x11e4252875e9b13 0x28434b80c301be 0x1ba44a98923191a)) (q (w 0x355431f8a3d0802 0x1ee4652886d18ba 0x362e14d82bb175a 0x248c64688b708f1) (w 0x10044f086f912a6 0x31746aa863f094a 0x1d7c5d687b9194a 0xd1c17383050602))) (q (q (w 0x2444591809f1b16 0x1ba41f286e6813f 0x355431f8457147a 0x2eb4652886d18ba) (w 0xd2414d82bb046a 0x2f146bf8911068e 0x2c34646e796f2 0xf946af835d00ce)) (q (w 0x24441948c490ab2 0x2e5bc834b03ee 0x1d7e13c8c450531 0x293c45bc3e51abd) (w 0x27c373800b157a 0x2e5e28b791afe 0xf9455ec9a11ab5 0x2f146bf833b1206)))))) (q (q (q (q (q (w 0x2e00586e716f2 0x12d419dc3e509e1 0x3cc01f84908dcf 0x105657584150312) (w 0x624079803f0911 0xfe2778471084e 0xfc401f84af1491 0x1b9c1948195082a)) (q (w 0xd1c1a5826503ee 0x31ec119403f92f2 0xe4c6af40f383fe 0x7f41f284f30af6) (w 0xaec07982350692 0x244404f800b007e 0x2e5bc8bc51afe 0x1dec38d813b0e79))) (q (q (w 0x27e09d8708807f 0x1d8a079ca850e59 0x3342119c7850266 0x1c2c611874d028e) (w 0x2de4488800b0e5a 0x4cc04f44159afe 0x2c668809f81e6 0x2f5220ac4150913)) (q (w 0x1ba42788953096a 0x12240538a3d07ca 0x18fc4368c5d194a 0x8d46128cbb175a) (w 0xd2459a829b0576 0x24440058037068e 0x13ca244cd7f16f2 0x15ee1fb823f157a)))) (q (q (q (w 0xd741c48007130d 0xc4c48183e51abe 0x21da373c57b11e6 0x274c2bd86e7082a) (w 0x2c01b81ff0912 0x15646bf8b791222 0x35746bc400b8b7e 0x10d4488898503fe)) (q (w 0xdc1838d78806f 0x2de400581ff1afe 0x3162005c5c30b7e 0x32c423403783fa) (w 0x8a401644158ec2 0x1e2a2bdc00b0913 0x1b9e3bd877d1152 0x318427180b91b05))) (q (q (w 0x223444f894d0d66 0x1b9c3c340b98c62 0x211a05cc0b90252 0x17342c185850a12) (w 0x341442545858b32 0x161442c887b0e4a 0x242c44f86df1696 0xb3c337866d0c26)) (q (w 0x2846618299048a 0x307c1738b0f0172 0x16162aa88768173 0x2c1c05c866d90fa) (w 0x75c194816702ba 0xb40d382110396 0xd140c5818d0262 0x25ba05cc9e3057a))))) (q (q (q (q (w 0xca401686df834e 0x63400580b902d6 0xaf42bd83450316 0x15ee12d81808173) (w 0x267a373c72910ad 0x1554217486d83ae 0x1d8c62b880092f3 0x258c4bc887b10fe)) (q (w 0x26164d284df0d6a 0x1e143a280a71b05 0x4c44c2815d12f2 0x1b9c4cfcb0f183e) (w 0x1fd422987f8950b 0x26164c28b0e957b 0x26164c28453161d 0x21043fc870d0eb9))) (q (q (w 0x261442e883110b2 0x278c5838a848e1b 0x894436866d130b 0x267a542c9e3068a) (w 0x26124cfc9e3160e 0x2e4542834118ce 0x2616336800b005a 0x2a1641c84570e89)) (q (w 0x2c3e41b84570e85 0xb4436822518cd 0x40c58387f69647 0x166445886e912a6) (w 0x20043ff8cc308ae 0x1cd43fa88071006 0x2bea3fac9e3100a 0x21d43c18837160e)))) (q (q (q (w 0x3622458c9e30aaa 0x19ac4be8963160e 0x1e143b18b1d0c5e 0x20e43918745173e) (w 0x278c458887b10fe 0x1d1c62b874a95f7 0x2bec3fa4b798e56 0x2bee2aa8b0e8feb)) (q (w 0x2c8c3fac7f50cd9 0x5ac05c800b13c6 0x26164c2816d02ca 0x2c8e18181d718b1) (w 0x4c4386cb070e19 0x267c65d4bc593c6 0x19b45e28313062e 0x2c01689e31646))) (q (q (w 0x1d8a4cfc9850172 0x2f163a287851502 0xc041818b231551 0x5b43fac9e30fea) (w 0x26144cf816b02ca 0x5f205cc00b0172 0xaec4cd8c430a8a 0x28540168973045e)) (q (w 0x31b24c2c00b0172 0xb4621899f8dbe 0x261419f80b90016 0x2f56035802c9553) (w 0x12ac1914c238016 0x5c2612c5ed0bd2 0xb46118c4580ba 0x9940154c6d8016)))))))) (q (q (q (q (q (q (q (w 0xc5c0be81a70422 0x310c63681670626 0x2aa401689e3067e 0x2e44c2833d0016) (w 0x5f40e782948057 0x310c50a8973187e 0x8bc621899f045e 0x267e1b8857882cf)) (q (w 0x14c41328a41181a 0x26846204aa98422 0xdac29584d506b6 0x26866218c0d0af2) (w 0x17b42f484a50645 0x1a3a5f0c5e917c2 0x124c2cc8c3f84b2 0x2aa2620c5ed0bd2))) (q (q (w 0xcf44ec899b1342 0xb41178167130a 0x2e4015816b02ca 0x278c436402b8016) (w 0x278c59182250452 0x2e459183488173 0x2c015802d13c6 0x316c2aa8d3c8173)) (q (w 0x894114832d0576 0x1b9c65f870c82cf 0xcf6116866d13c6 0x2b9c38e81350ef9) (w 0x1c364f18536826b 0xd2419481f303fa 0x2eba19ec33d1486 0x26161898d3d0aaa)))) (q (q (q (w 0x8a419e8167068e 0x21840be49a1844a 0x2aa615e8d3d0aaa 0x290c1a4834b062e) (w 0xb405c833d1342 0x1e0a19ec02b0016 0x1fd24d0c7610266 0xd1c114822d1846)) (q (w 0xac005802d02ce 0x8a40b38347130a 0xac005802d044a 0x2124119870482cf) (w 0x20e43a2806b0f0a 0x278c2aa8b0710f6 0x306422b8b788feb 0x155414945eb8bd6))) (q (q (w 0x124c2f586ff113e 0xb9c3fa844d09de 0x21cc03588b08527 0x2aa418b866d0526) (w 0x2c05c802d067a 0xd2c14d83491486 0x329a05cc02b02ce 0x2444016822f1486)) (q (w 0x7f40f98c4682cf 0x64c11a8349005a 0x2c01580b902ce 0x1d8454087828057) (w 0x2e641b87ff0e86 0x59e41c8bc51001 0xa4e42e8453107d 0x256219ec49909bd))))) (q (q (q (q (w 0x170c01545eb862e 0x8ce11987448057 0xaa3fac1330eb9 0x82c29c402b8b8a) (w 0x20042aa87fe9163 0x25662aa88789223 0x1554667498590fe 0x2b9e2ab802c9553)) (q (w 0xb42591c40d090d 0x4cc3b24b79818a 0x4cc3a44baf8e8e 0x21dc2ac87d2978b) (w 0x30662528c568fa7 0x120c1df816509a1 0x17e429a80410b62 0xaec57a8541021a))) (q (q (w 0x357463e84351946 0x28544b389e318ee 0xac44585c3060e 0x21b411486de8083) (w 0x1044f183070632 0x1c2a020c5c30056 0x27c079874d028e 0x3ce035888a813f)) (q (w 0x34f22d8c1cb059d 0x35dc46b46df9552 0x1e0c42a8721014e 0x21b62aa88370e86) (w 0xfec46bc4931181 0x10fc26f8849142b 0x22344a686b3191a 0x1d140538d6d0c62)))) (q (q (q (w 0x20e443d88570f0a 0x311403d886d10fa 0xac445813101e6 0xaf436f407b983e) (w 0xac18c807b0576 0x20e4229885680f7 0x12cc46042bb90fa 0x10fc423831987f6)) (q (w 0x25343a180a7191a 0x21d43c180b90c62 0x5ac098855510ee 0xc6442440b99a2e) (w 0x29c4a68c8d087e 0x59c3c287450c62 0x2e443e883910f6 0x3cc020816b0262))) (q (q (w 0x1612020c07b0056 0x2a1443e407b95f6 0x2012020c04100f6 0x170c020407b957a) (w 0x256c60e86de8083 0xac02084351116 0x2e44603877a8083 0x1062e280408173)) (q (w 0x2e01685c50015 0x278c0b3c54118dd 0x104005822f0b86 0x142c202400b8056) (w 0xc6605387448083 0x18c421ac50f0f5d 0x1b7e0bf8c588a17 0x1ebe4498555112d)))))) (q (q (q (q (q (w 0x21b66a98c050ee9 0x205a4adc1550e29 0x1cba542c8150aaa 0x75c5c54aa982ae) (w 0x325c5844af593c6 0x2bd64f18af503ae 0x14dc62c81fd072d 0x222c4f18af503ae)) (q (w 0x2124177804095eb 0x21fc4398c7f10f6 0x24445428b0712f2 0x4144f184db183e) (w 0x1d0a020caf50016 0x2a140ab89798aaa 0x10600580411aa2 0x10257ac15b1411))) (q (q (w 0x1a62020c5c50b86 0x2d0c2024afb9b0e 0x12f412c4b078932 0x117c39b4b098746) (w 0xb7c12d817e9717 0xacc3a34c1d85c2 0xfec2498a109847 0x1cda508c491091a)) (q (w 0x3116027895b92b6 0x311e0988a0910d9 0x3743ab814b0e6d 0x316e2e2810498af) (w 0x96c1724c6d88a6 0x227c2b34c9783ae 0x159e35e86b70cfe 0x138c2b485651515)))) (q (q (q (w 0x205446385678ace 0x136c00587af0aaa 0x5440a2874c8f5f 0x328e02f886c9517) (w 0x329e40a81450f05 0x328c554caa90f35 0x33461888c1c9947 0x2c651800b188d)) (q (w 0x1caa623c7af1116 0x315c06e815102ae 0x1d82651c86d18af 0x205434681511892) (w 0x311c65181310aaa 0x19ca623c00b0f5e 0x21b2651c79b028a 0x1ebe3d7800b188e))) (q (q (w 0x1ebc34c8c971115 0x297c2858636988f 0x205c3a282b318b6 0x200442480d50016) (w 0x10042e1887a8a17 0x1e1428588729a0b 0x1a92285c7af01e6 0x124c25f84df173e)) (q (w 0x311c28583a3091a 0x1ebc079878500c6 0x136c44b80411116 0x278c4f440418f5e) (w 0x311e01d8040912f 0x20e26adc5c50575 0x2a246828d5d8b8a 0x38c07b8849119a))))) (q (q (q (q (w 0x136c6ad850b0186 0x1ebc0208c470d32 0x124c35284de8a17 0x23c6ad850b1182) (w 0x1e1426d8c470d32 0x10406187af01e6 0x19b400587af1aa2 0x142e2ac87c48083)) (q (w 0x5e60bc817b0b0d 0x2a840bdc9e313d5 0x1f16159873c8f5f 0x1d823afc9b50ebd) (w 0x10bc00b8cd10936 0x209441b887508a6 0xb42e285590f52 0x75c16d442f8f5e))) (q (q (w 0x1ebc21782db992e 0x142c423442f8b86 0x10be3d782db085e 0x1ffa285c7b706c9) (w 0x170c0bd47af8ab2 0x1ede2298d8082f7 0x35d44f881f318ed 0x16641778b06919b)) (q (w 0x316a623c8791543 0xb44f188cd0f6e 0x170c020800b085e 0x1a3c550893098b7) (w 0x1732550c79b0f2e 0x254c44f84210a1e 0x126426f86b30d6e 0x1ffc40188070b32)))) (q (q (q (w 0x270c2c04cd188a6 0x2a2435980d51356 0xe6421c4d0589be 0x25f4359847d09c6) (w 0x35446c862f111a 0xd9c28a8d051826 0x12645a544398802 0x254c46286b309be)) (q (w 0x1ac21c84210d46 0x41462d8cd108a6 0x20525a5c42f0016 0x33442298b4b188e) (w 0x2d2e217800b020a 0x1ac35e82490f0d 0x2d2c441849909be 0x316c082845319a2))) (q (q (w 0x31ba5a5c00b085e 0x2c9c5d98c478456 0x200c20089250926 0x278c2a085350732) (w 0x252c623800c9a0b 0x1e1a006c541164e 0x1004035892315a6 0x124c26f89250d66)) (q (w 0xe640bf8d05001a 0x28642a089f10a6a 0x2c08284531696 0x10462d817b085e) (w 0x25143a3417b93c6 0x5ee2e2817a9697 0x5ea62dc2ef135d 0x18c3d1417b8b86))))))) (q (q (q (q (q (q (w 0x842682ccb5005a 0x2c626a8c22b034e 0x1f143314d5b8a8a 0x1fdc406884f05de) (w 0x35b608284531096 0x94c16782e71779 0x1f1419c4253848a 0x19fc623899b0426)) (q (w 0x150424984df0d7a 0x34146ad8d6d001a 0x4142298cb5005a 0x5ec005880d0082) (w 0xb20bdc9e3085e 0x17140bd442f8ab2 0x7cc6ba417b8b86 0x2407c47c593e2))) (q (q (w 0x1ef460e4045808a 0x325c6a382da81f3 0x1ef42ac87be8f7b 0x2c40a817b0b8a) (w 0x5ce08781728f7f 0x11660e804505c1 0x15d264bc0091a8d 0xa640d581bf0376)) (q (w 0x122c246808b0a62 0x198c5a2829b0926 0x32dc12d82e50b32 0x325c6b7802d0bba) (w 0x1ef4016804505ce 0x17143df817b0082 0x17142298cb0808b 0xea2022c045005a)))) (q (q (q (w 0x278c02282db03ae 0x156440a404582f6 0x15041d185348357 0x278c0bd80410377) (w 0x6ac0164045808a 0x1144f18342837f 0x124c35f43a982f6 0xe8c29a848d0a7a)) (q (w 0x2e2c40e848b8b32 0x310235fc9e31032 0x123429e84931686 0xbbc1d180630a6a) (w 0x1afc4f1848b1006 0x167c4cf83d28917 0x24c41058429081e 0x18c248853b091a))) (q (q (w 0x278c24588710746 0x1040bd80450752 0x1140058c6d0016 0xea613d8ab0808b) (w 0x112245c53d070d 0x5ec02089e30376 0x5ee1d18490808b 0xf4a022c5c30089)) (q (w 0x2a843d141bb8b3e 0x207425587568d7f 0x1efe2008bde8f7b 0x1e8c3478931120a) (w 0x21d400b88368f47 0x15643d48825108e 0x11ec612884e90e3 0xe5c1cc853d05ce))))) (q (q (q (q (w 0xb40eb853b0a6e 0x1ad4491896310e2 0x38c2da84df0d66 0x278c4f380c30f46) (w 0x18944468ade8f47 0x20cc3ac80ed0ef2 0x33ec405879d103e 0x114c22e882f120a)) (q (w 0x2c2e287a30526 0x1144f189e709b6 0x12ac22989008c4b 0x24c43cd890505fe) (w 0x3dc35885c50d1e 0x2c4f3862501d6 0x112312c9e3008a 0x1edc08246b18076))) (q (q (w 0x6c40f484f48f47 0x25fc53786d50f9a 0x219c44187650f1a 0x19fc30a89631032) (w 0x2a2435e86b50802 0x20723dbc5b509be 0x13d23dfc8190f7e 0xb4416982b103be)) (q (w 0x1af433f8615066a 0x137c48084ff0b3a 0x1e341778499160e 0x10f412486a28f1b) (w 0x220c3c584010872 0x36c3df878d10f2 0x1dc0618cd10f6e 0x77c37b4439820a)))) (q (q (q (w 0x227c5bb82d30b9a 0x1c0c37f867f0c2a 0x83c29b853d0bd2 0xab425484a70532) (w 0xbbc4a18b450536 0x212c42787f70b32 0x203441087a1108e 0xa1c3d1802d0872)) (q (w 0x21c04689e30186 0x2c31286b10d7e 0x2c63685c5008a 0xe8c3ad44398c4a) (w 0x240235fc9e30d63 0x20743ab87bd05f2 0x16aa3c6c7f11032 0x235c5a245ab85fe))) (q (q (w 0x16ae2d587551322 0x185427a81df05a5 0x200c35e82b11ace 0x2e841da826f0f0e) (w 0xc8c2ce859905fe 0x16ca137c5ab09fe 0x230429d84930396 0x9bc40389910746)) (q (w 0x23c07780e50f1a 0x279c06186bf00ee 0x189421c8c6d13c6 0x1de022800b050e) (w 0x9be4f889e702fd 0x27c416b86b91779 0x9bc07189e30a82 0x11402084db13c6)))))) (q (q (q (q (q (w 0x3dc137432380ee 0x1dc4f180450646 0xa0414c426f8082 0x266c23d82091aaa) (w 0x137c3598c471246 0x21c00684530926 0x17140bf8105011a 0x279c29a8b190732)) (q (w 0x2c2a089f1119a 0x1dc4f180450186 0xc82104c26f0082 0x5fc59385fd01ca) (w 0x279c29a8b190906 0x8242a089f1119a 0x2c4f1807704de 0x1162e180450082))) (q (q (w 0x1de0ac81570e0d 0x28245548c45009e 0x114005886d0262 0x56402d800e8413) (w 0x1c22137cc570f36 0x6ac0a8815900b6 0x2c022826f01b6 0x2c4368209005a)) (q (w 0x394651426f808a 0x1d5c0a787148647 0x2aa406d80591a62 0x2c104886d18ae) (w 0x1f4c022c26f008a 0x11435d8063029f 0x9be035814e8413 0xada21cc61311b5)))) (q (q (q (w 0x2a240f481b108aa 0x2ddc13885ed066a 0x3540a282ef0932 0xa0462641e98f12) (w 0xe6462e825314c6 0x311c24981cb041e 0x340400689f10a6a 0x1c046ad81e9110a)) (q (w 0x201421c867d0cde 0xa1c41e840105b6 0x9bc3c481450aba 0x824004800b1036) (w 0x22044f18041029e 0x170c2e28045109a 0x1061ce8a38801b 0x5ba0a7c10b14b1))) (q (q (w 0x64c6a641e987ce 0xe8c34f42098a02 0x140c282857284a7 0x9c64d685e884df) (w 0xa0651a844515a1 0x28d215bc39f1469 0x28742328a310a86 0x10e65128cf6873b)) (q (w 0x14ea222c2351265 0x8bc0b740438086 0x16ae0a687068907 0x16ce0a481530e11) (w 0x1d122d5c5ab0e55 0x1b7a312c72302a6 0x16644d746b9830e 0x60c35c46bf85fe))))) (q (q (q (q (w 0x1b7e0b284ee8d73 0xd923c6ca35126d 0xaa43a247a390ca 0xf161e285348f6f) (w 0xb1a2d5c5b30b55 0x27543ec47bd9486 0x1f4e052874a8f7f 0x1c260a081370e11)) (q (w 0x1a9c438c0d508f1 0x33243be48d79132 0xbd246dcc530e7e 0x4cc3ba49318626) (w 0x1caa4cfc7570e6e 0x29444849ad827a 0x54c38e49d599ca 0x2fca03bc0770e7e))) (q (q (w 0x15145dc49e78476 0x28262bc85770a4a 0x1c4237ac3c30de9 0x28c2512cacd1ae6) (w 0x1bd21e4c3c30792 0x32ea52cc3bf190e 0x2a864f388f31262 0x504554c13d0e0d)) (q (w 0x2b461f984f29563 0x2d0e153819d051d 0x6a5c5c2210e41 0x229a00dc3c30796) (w 0x4dc4d643c382d6 0x26b612282ce8797 0x32e06582ed04c1 0x21b44078ce30ef9)))) (q (q (q (w 0x2f7e03b895a90db 0x256e03b895b101d 0x205a0b6c16d15a1 0x1f1c19c48d391a6) (w 0x1cb40a4874c95a3 0x30aa1e5c99f0796 0x38c0c1499f818e 0xb9c5da40e781ce)) (q (w 0x29125f9c3350426 0x90e1a483470486 0x13ca522c13f0e69 0x1c2a1f9c3f302c6) (w 0xce2612c74d029a 0x8ec2224bf397e6 0x1c263848c24888b 0x306660c89e50da9))) (q (q (w 0x279616889e513c1 0x1d1a57cc25b15f1 0x10e43b84c25814e 0x9bc020443988c6) (w 0x10623383e50d3e 0x310c231c22f0059 0x151464385769857 0x253e4a784429883)) (q (w 0x20dc3c18ba50fcd 0x1d8417c87fe988b 0x313651484ec988f 0x1c3a0d6c01f0359) (w 0x241c2f04c53924e 0xb0c160817c920f 0x230e461821098af 0x31b609288991981))))))))) (q (q (q (q (q (q (q (q (w 0x10a64bc4a51671 0x24342714ca383ae 0x23644478b74996b 0x3143018b469977) (w 0x33065af84f2968f 0x2b5a664c2af0e8d 0x32d44d34ad78a9e 0x21ec2aa8874996b)) (q (w 0x8b42ab87d099a3 0x55402d872499c7 0x4fc3a34cf78e8e 0x265267bccf70f0e) (w 0x13c2680c4ef02da 0x8fc1fb8d0596be 0x1d408883489a63 0x357c278839519c6))) (q (q (w 0x28e451a8d3110f6 0x21641f681311a02 0x21641f3886919ee 0x155c5ea407599ee) (w 0x1d4392813b0f0e 0xcec43d41118e8e 0x4c467b88590222 0xe5611d8b5e8677)) (q (w 0x26c03380610d1d 0xcec2728395175a 0x4c4088887b11e6 0x4ec3c38cf710b2) (w 0x1d63a380750e4a 0x1d4088cb9b09dd 0x33dc42c813110d2 0xcee02d878680eb)))) (q (q (q (w 0x1d940a38725175e 0x247203ac74700ea 0x4f419d48f381e2 0x20643a381530e4a) (w 0x164016407580ea 0x13bc1f989948677 0x18c448a8cd8923b 0xe3e1c7858e9737)) (q (w 0x20322c7c15f1731 0x18c0c04b998206 0x21c1724baf80d2 0x4ec39b4cd984b6) (w 0x33de022881a99c7 0x32342cc89551479 0xd7c1f5850a92ab 0x14cc5c34c8d86b2))) (q (q (w 0x3406200847c8a67 0x11f2698c22b0059 0x82c5c14d478d4e 0x35361d1853b00e6) (w 0x2542cf893f06c9 0x35b65e38b7a9acf 0x1ece0638d470f65 0x28b62928a2d0bc1)) (q (w 0x1f62039c0730aed 0xb4a6bbc7370152 0x1efa0f2c1ed03ca 0x13144d147bf8f8e) (w 0x25d612589748f8f 0xfce0b183f316c1 0x3022489c91316c1 0x16b42ea8a490bde))))) (q (q (q (q (w 0x268e29185788bdf 0x153c19385ad0aa1 0x3546a388d8864f 0x2d8620084788aa3) (w 0x24cc601820b0f89 0x15b42fc8ad713e2 0x1bb413785250baa 0x1d722eac8f714a6)) (q (w 0x300e40787f90dde 0x1a4e3498c6d0fed 0x27524dec5071379 0x203c3f0873f1332) (w 0x26f64de89f49333 0xb9c0ac8213125d 0x259c38f8c430926 0x1c7e409894b10a6))) (q (q (w 0x24be2928bfb0bc1 0x17d42b889e318dd 0x32ac13e85bb0bc2 0xf541f483e50e3e) (w 0x15c62fa85f3125e 0x15c40f985bb19b5 0x17ce2a08bf48ae3 0xf9438f83e30ae2)) (q (w 0x15c64de83d507d2 0x32fc38fc077101d 0x15c62b885d4925f 0x27522eac227176d) (w 0x75c5f949bd827a 0x2c4622b8b1093ab 0x7325dbc2a91441 0xeb41cdc39b0d2a)))) (q (q (q (w 0x21c423e81e1006a 0x185435582d505a2 0x3542c386e30dc2 0x1a5609e8a5e83c3) (w 0xd2a5fdc3e90aed 0x75c1178bb517de 0x113450e883097df 0x30ec4a184930956)) (q (w 0xf941298a1c9287 0x12ac2528831105e 0x6e2129c83f0926 0x1b3c37b819d0052) (w 0x42402581ef0c76 0x250c2cd82530bda 0x5343138963106e 0x1d6441f86770cf6))) (q (q (w 0xb9c184830b0666 0x75c3e482dd0186 0x84c2ae881f0f3a 0x8c438c822f1016) (w 0xa641e82c504ce 0x1cea0a6c4e11061 0x33fc57e41b9828e 0x33ec67a42538262)) (q (w 0xafc0154333920a 0x11c024823f0696 0x13ca015c131020a 0x1de41fb8ac1072a) (w 0x1cec0a581331062 0x290c182863f0eb2 0x4c411f8cef166a 0x330456040498056)))))) (q (q (q (q (q (w 0x4f4418877907ee 0x124405813102ae 0x94c405414b8e76 0x52c5b783090092) (w 0x12440586cd0056 0xa1c4fd800a8057 0x8b44fb4049808e 0x4c401588391486)) (q (w 0x4cc02d87788057 0x1cec1a483050eb2 0x33bc015863f0472 0x28da015c1310092) (w 0xae015880b00b6 0x2a024c0df19c1 0x1de40248047077a 0x4c40a9880b0276))) (q (q (w 0x1c6439d81470eb2 0xaf4132414b8056 0x124023814b1506 0x4ec40587590ef2) (w 0x4c439d8153028e 0x2412024c02b0e32 0x51c3ac8c4900c2 0x12401587190e76)) (q (w 0x344c3bc414b8262 0x52e01587190296 0xb82129c1b90eb1 0x4ec3ac877901be) (w 0xb0439d8609028e 0x11c0158719106a 0xd241a381c10296 0x52c52342658262)))) (q (q (q (w 0x2ea132c2650262 0x33ec3bc812f0136 0x6e439d87590276 0xac38c813104ca) (w 0x1260a580470092 0x11c024830504a5 0x48401587190296 0x34da015c02b0e32)) (q (w 0x8945da4049861a 0xcf205dc1cf0606 0xb041a241219586 0x7f40fc8c668297) (w 0x6b60d682108373 0x181a129c09104c5 0x19d44ea426384d2 0xc2c53d85f884cb))) (q (q (w 0xaf60eb89f084d3 0x11a15fc1b31629 0xc0e68b8839057a 0x75602481d50665) (w 0x230c2bc83cf0a75 0xcce0eb822f061b 0x7521cac5c90b8d 0x11341da875900d2)) (q (w 0x15b448385e11062 0x20d429b8bc714f6 0x75c11582c50426 0x20e20eac83d1072) (w 0x7540eb8d17061a 0x20fc68b80471016 0x11c19983950606 0x7564f18d171072))))) (q (q (q (q (w 0x2fd41f782411959 0x84c28c88a28607 0xc0c186c5770ae6 0x18fc2d7883d12ba) (w 0x165c40588350056 0x15042fc85fd0866 0x18fc1858d171072 0xaa45e04303808e)) (q (w 0x41e08386788667 0xd12049c1d50125 0xc1c31f823b1a42 0x75668b8839008e) (w 0xb641cac2c91a9d 0xef668b8839076b 0x7542d4854118a1 0x24c68b8839077a))) (q (q (w 0x307c45741d5808e 0x2f4c2bc883107aa 0xac2a683650a4e 0x169c2cb883d106a) (w 0xb1461085a9058a 0x257460585a90c7e 0x20e40ea8093106a 0xef604985bb1a2e)) (q (w 0x153668b89f51071 0xe441ea869b0299 0x153424985f50aee 0x257419a867d1216) (w 0x24c41a802b0b76 0xb1417381d51016 0x345c41c80470616 0x15d40838334829b)))) (q (q (q (w 0x16942f8883d12ba 0xc2c162814d0b2e 0xac02383bd05ce 0x202c0498d171072) (w 0x167c186410783aa 0x165c41a802b0be2 0x20c448789ec829b 0xf541f78a490e32)) (q (w 0xac2fe830d0926 0x5342a083bd906a 0x16942d3883d12ba 0x345c41c87dd0b2e) (w 0x1f0c0ea880b0126 0x3424418414d820e 0x1a6c1f88b4c87df 0x20d424985f507de))) (q (q (w 0x20e460589f505ce 0x272c0ea880b1a2e 0x18fc0a680930afa 0x5340c68302829b) (w 0xef2083c10703aa 0x169c3e1883d12ba 0x2e5c2ea8be50b2e 0x1f74083830f0a9e)) (q (w 0x11c0498d171072 0x26ca083c1d51016 0x536049857d0ab2 0xb2c4b281d71185) (w 0x756023814d005a 0xa64e485bb0051 0x24c3ee81ad1666 0x75468b8839020e))))))) (q (q (q (q (q (q (w 0x1240a6802d03ae 0x8ac3164107808e 0x53401681d7020e 0x41e68b8839008e) (w 0xb20eac9ef1741 0x11c0a6830398ce 0x75c16e43bd820e 0x53401682c504ae)) (q (w 0x20e40498107077a 0x1f72083c0471a2e 0x11c16282570052 0x345c41c822f0126) (w 0xa40a687c28053 0x20bc09c87588053 0x20c41fc82e501c6 0xf3c46f89050ef2))) (q (q (w 0xf54031806b1932 0x75c108801f0af2 0x345c41c8093020e 0x11c0a687c30052) (w 0x1f345b682d28053 0x14b4350404785f2 0x13dc37685011462 0x113c228868a8127)) (q (w 0x19d43748a78820f 0xd1c0e08608829b 0x82c65641c18692 0xef651a8a1c858b) (w 0x40a1f7c5590f75 0x153622a84e312c2 0x23a22cdc92308f5 0xf1c08a45af86b6)))) (q (q (q (w 0x1cca08ac1fb09e2 0x15044b843c7958a 0x212468a847a8bab 0x18bc4be84930966) (w 0x97444b86988be3 0x18260eb81a9072e 0x1824185830f1a79 0xb5c62c4609834e)) (q (w 0x219463e878f0f92 0x14da304c609034e 0x18240f981fd0f1e 0x7cc0d480f883e7) (w 0x2344f4869881f3 0x9744f181a901f2 0x73c16e81cf03e6 0x75c64a425d83e6))) (q (q (w 0x97463e896b0d32 0x3e40f981a710ca 0x7dc69e40f98352 0x6a613e82111792) (w 0x1a620f9c2950531 0x18c12d825d80d2 0xa640d481f2852b 0x3e60eb80f9052a)) (q (w 0x1a620d4c8910669 0xb9407c801d0076 0x23fa0f9c0f919b2 0x1c8c40b87850282) (w 0x1441098bb100be 0x94414b821115f2 0x28443282e703e6 0x2be2028c0f919b2))))) (q (q (q (q (w 0x14416e82e10076 0x4f43a2405181f2 0x1460eb805081f3 0x1fc20f9c4011241) (w 0x1faa128c805054a 0x200214ac787153e 0x203a14bc84901aa 0x271442d46099aa6)) (q (w 0x23cc0ed8b4e8c5b 0x2e2df800a8c7f 0x19ee0c5854f1335 0x164c628852f0bb1) (w 0x277c2b8452f8b12 0x1a2e2a18d668b27 0x167a0ecc3a703b1 0x21ea328c3e30ca2))) (q (q (w 0x21d44f1855513e2 0x294c0e188f68d33 0xa8c05289968387 0x1b3637685368d37) (w 0x1c66151813d0235 0x285a39dc1d70059 0x2d7a3acc0b3129e 0x89c36c478f8a96)) (q (w 0x215409f87428db3 0x18223e1c7830f3b 0x2e7449b47dd827a 0x20d65cc880a905f) (w 0x1df241ecc7110ad 0x33c4390483f9826 0x2182432c8150f06 0x75c29b48618aaa)))) (q (q (q (w 0x1da46a1878a9123 0x126446b4769900e 0x114c5d048978802 0x23ce41e8a109147) (w 0x1154482c0a90881 0x1aa41ef8092921f 0x434648492186b2 0xc1c2ec8b490752)) (q (w 0x176620088d68753 0x24dc2788b531271 0x10124a1c3e504de 0x258c16888710afe) (w 0x354317866b12fa 0x4e2438c49911b2 0x354c673495d87aa 0x25960c88bba92c3))) (q (q (w 0x137a187c30f1759 0x14140fa496b88a6 0x14e029898683eb 0x15c2444c35f1111) (w 0xd741d8457185b2 0x261e0998a808763 0x1a6a4e2c0db15e9 0x6e4448469b827a)) (q (w 0x1e3e621878e8373 0x2fd24e4c26f1461 0x2a341d049cb92ce 0xe761f2839c8743) (w 0x14ca1e4c3590791 0xd846464533831e 0x5de0bb864a93d3 0xafa325c137168d)))))) (q (q (q (q (q (w 0xb642c942bf89f6 0x14e001805289f7 0x2472039c3e900e5 0x2431f415b82b6) (w 0x1162e480448b27 0x49a1e4c3610791 0x104a31fc219112a 0xc1c16f8a230a5e)) (q (w 0x14be2298bc08827 0xafa44ac9f90ee1 0x24344b54215842a 0x144e28981a4857f) (w 0x151a48ec16b09dd 0x284a2a3c30712ce 0x24ac3aa49ed8396 0x11d424984ab091a))) (q (q (w 0x359424c873c93df 0x10ec27184e108aa 0x30543fa873e93ef 0x11e63a784788feb) (w 0x1d3e39e80a50fbd 0x27e639a82b31009 0x1e22509c1d10359 0x9443eb4a23912a)) (q (w 0x205c152887c84a3 0xaa44564a318fd2 0x1e2439687850e16 0x22b63be87830ee2) (w 0x2afa51bca6111b5 0x2dd253ccb5d03fa 0xbbc4de4a81854a 0x1d5417f88069507)))) (q (q (q (w 0x53443f49919322 0x8ac36c4a8d8e96 0x12345c984908db3 0x1f5617787d4957f) (w 0x1b12324c6490d8d 0x7b431d46c58c82 0x193c49a8a0e83db 0x10ba31dc4d50746)) (q (w 0x2b0e1cf8a0f97da 0x7d629a81f50a75 0x92c23e892705a9 0x145c4e74af58802) (w 0x92c44149cf8a1e 0x2be616982d505de 0xdba57ecc831105 0xa21b7c42d0a96))) (q (q (w 0x182a082c1050016 0x77c0bb442d8456 0xc616882cf0062 0x182e39682b30f11) (w 0x23ea0f3c37b03cd 0xf9c61848fb876e 0x120450443ed87da 0x1060208c4c962b)) (q (w 0x1dd43a683cb14dd 0x19fc3ba872d0566 0x1dd417f89e10e06 0x249c5054b338016) (w 0x1c3e17c8b910e1e 0x32625a3c24b1831 0x27743b84b4d845e 0x14f44db49dd8f12))))) (q (q (q (q (w 0x26de2bc85770a32 0x26dc5a7c22f085d 0x1e0c3c5849309d2 0x1e0449c89c30f12) (w 0x71464c49b78f0e 0x2d3c1a58a43058e 0x1cb41548783136e 0x30ea4dbc7710f12)) (q (w 0x2d763a687750796 0x26dc5afc5550f09 0x124c39682a916ba 0x1e243c1878b132a) (w 0x1e1c3c089391386 0x124c3c48b330ee2 0x26543a689390f16 0xd924dbc7870f02))) (q (q (w 0x1e044f184331656 0x152c26e869e9657 0x13764db878108ce 0x1e0a599c5bf136d) (w 0x328c0164a0f941e 0x10042de802896bb 0x240a387c7730e1e 0x13744814b6d88ce)) (q (w 0x15b45bf4b6f993e 0x224458a8bc7035a 0xb446a8a2d1946 0x1e044ca8a290ab2) (w 0x2ccc4db878313c6 0x13a464f84dd1656 0x1dc438782cb16de 0x124c3c389b71666)))) (q (q (q (w 0x24e43c58a290ef6 0x13763c089950e9a 0x25c4e4470f8b76 0x1c3c3c083e515d6) (w 0x10c2988a0e812f 0x17b43b982e70126 0x1e2c51484930f9a 0x272429e89950e9a)) (q (w 0x13a43c089390e1e 0xcfc4618b4c91ab 0x29bc04980430eea 0x1e2c51489dd03ae) (w 0x19fc09889950e9a 0x156401685c30e06 0x24e4387878311aa 0x10e26e84e90f02))) (q (q (w 0x287c169809313d9 0x10c3b982f91722 0x14f446a87030c2a 0x1e2c514877b1392) (w 0x1e0449c89950e9a 0x10e04b84e90e1e 0x2f42214093993e 0x2e2a04bc4010842)) (q (w 0x21843d140bd8aaa 0x137626284c11272 0x23da387c05d1115 0xf9413789390716) (w 0x1d045a0893891ab 0x1fa454f84570e8a 0x21ec2dd85c310fa 0x1e1468a84790802)))))))) (q (q (q (q (q (q (q (w 0x132424988491072 0x1ac1b683670966 0xe2449b81311116 0x2a7a4dbc4dd06ba) (w 0x170c43b87e7161e 0x31c23c898f0b76 0x211c3b088370f06 0x24dc09889b70aaa)) (q (w 0xd741b6838900d6 0x1324249888b09ba 0xdb646a83670966 0x31dc5cb858913e1) (w 0x5941208b8303ee 0xf940e18a5300d6 0x31c68c847a88f3 0x235642387610f06))) (q (q (w 0x23542ac84830059 0x250c098807308f2 0x294c2a0839909f6 0x124c1f28a4104de) (w 0xdb425984c50992 0x1e142f88ade80e7 0x23542aa87631092 0x1ac25984c90926)) (q (w 0xf841e983991116 0x27c039836d09ba 0x1cc445870f00d6 0xa9418640738992) (w 0x31c5c8875484df 0x4921b6cc070fee 0x115c0a644799572 0x326c5748a0a8907)))) (q (q (q (w 0x18c448a862f0cd6 0x282c4f98b6889bb 0x291a2f8c6dd0cd6 0x2356005870f8636) (w 0x14ce2a08ae50a65 0x26de39e82a31019 0x1d824eecd2d0fbd 0x1d8a4f6c7630aaa)) (q (w 0x1e2209bc785026e 0x190430d49f398ea 0x9ac0138099034a 0x188405f80c1083a) (w 0x4a4585863100fe 0x1884060402788ae 0x4a40138631002a 0xaa422b80a50236))) (q (q (w 0x9e4448a34802b 0xcd427081e709bd 0x189c33a86b3066e 0x1fe176862f111a) (w 0x69642d81590e4d 0x2b3a0f3c2c117cd 0x1a2a135c46b08da 0x167c4d1435f86be)) (q (w 0x132c506441d86ca 0x5260a4875c88d7 0x11cc2c88b710305 0x14e429d856f13c6) (w 0xd92236c3a300c6 0x23aa1c7c665071e 0x159440b44cb918a 0x166428c881d11ee))))) (q (q (q (q (w 0x117c37989bf0ba6 0x117c27184cb07aa 0x1af2320c4db0fba 0x206c39b86410996) (w 0x14ea265c7bf0fb2 0x82c016464189ee 0x14c42ac8c6f0ccb 0x10de21b82d28d17)) (q (w 0x90652981c30481 0x25b420880ef02f5 0x2226034802c8fbb 0x1e6a47bc8150ab2) (w 0x1f224b6c03b01ca 0x25b40bd48df91be 0x18c217496d91ee 0x25b4208879b141b))) (q (q (w 0x10440bd496d91ee 0x283647b8a0d0f36 0x206c2b880471039 0x283e26f896b089a) (w 0x18ec514848b0f99 0x2a14507880f11ea 0x223433589630d66 0x124c1e58d430c5e)) (q (w 0x3dc3f883a31182 0x30c01d879b0822 0x204c4b68757141a 0x1f743ba847511ee) (w 0x17044054475902a 0xc0455d447588ea 0x1c8c0a087848917 0x338c38a463b902e)))) (q (q (q (w 0x16645b447dd9562 0x3860708ce09017 0x23d6005806710d9 0x10044b6c0d508f9) (w 0x1a43cd4a0d8732 0x2c0df4a0f8016 0xbfc43c41bf941e 0x1c843b086510c7e)) (q (w 0x11cc01685591116 0x2afc07587090186 0xe8c4f185350a0a 0x6fc034802d18c6) (w 0xc02b80670b86 0xe4c4814003800a 0x20ca0dfc5290a56 0x13e4421886718e6))) (q (q (w 0x2c2c3a144ff89fe 0x1e0c3908877131e 0x16fc0338cb10ab2 0x1a401685c30006) (w 0x1b4c23484ee8007 0x21dc04288548a53 0x15c001452b906e 0x15e05389968007)) (q (w 0x1c265ba888f1131 0x1d2c3c58d4b14bd 0x1e0c69188469067 0x1c824c7cd6f1087) (w 0xf429c4a0f8ab2 0x21c0bd403d874e 0x2c8452640878116 0xd9c3ac408b8f92)))))) (q (q (q (q (q (w 0x254c33f8658943f 0xdc29b46598d46 0x6e60dc8c58806f 0x15a62b185691605) (w 0x1d22516c90d16e9 0x22c40ee4a6f814a 0xe7c2a18c410aee 0x21520eec3df064a)) (q (w 0x57c62443259ad6 0x2ae60ae8bda9563 0xfb2455c45f1155 0xba414143ed82d2) (w 0x6e60eb81b88507 0x342a174ccb70fa1 0xbd40e047d187aa 0x2aee1828d7285eb))) (q (q (w 0x148214ac0150529 0x67c1bc85130d8a 0x29a4487828f1156 0x188c22980a90552) (w 0x1acc4a986bd09a6 0x28a20cfc49912d6 0x10ae34184b10856 0x1b161d18d0b187d)) (q (w 0x55c159845f1969 0xe8c31e8a2894d3 0x2ba66828902959f 0x15045298b2f0481) (w 0x90456b8c769607 0x2dec1d48be88483 0x2c5600581d717da 0xa3a590c3371031)))) (q (q (q (w 0x18c61f4b2b8552 0x124c57e83a300d2 0xd0419f8bad1866 0xcdc40c8229044a) (w 0xbe409882e90426 0x2cea1a0c8830eca 0xe8c42c808f07c2 0x2bf425588c10d8a)) (q (w 0x1d9444188690926 0x1c401287468d8b 0xbc2b0856302ee 0x1b1408485ed03c6) (w 0x4c417481ff10ce 0x1b42012c7651106 0x12c0e6853f0c9a 0x4242f681e3005e))) (q (q (w 0x9429fc6c5039b 0x17403187250d1e 0x18644b1862703fe 0xd04108801f0c66) (w 0xb4c0e5888d0cea 0xbe4062862f0cd6 0x1fac12382e91a86 0x220c3b28d1f0016)) (q (w 0x14fa012c7870262 0x18c392868f0442 0x9440c833700ba 0x72c1a08211003e) (w 0x19ac4b1867505a6 0x350c317888d0c4e 0xba40ff8787018a 0x200c3b282f90262))))) (q (q (q (q (w 0x258c0e640259106 0x1ac17442478c4e 0x2c82012c0250683 0xe6a29fc213045e) (w 0x11ec0f1802f0096 0x19ac4be810905a6 0x115c482402f8c4e 0x212c25a8b0c8097)) (q (w 0x49c40180c301aa 0x2d2c42c815f0f0e 0x308c5ba8675111a 0x9444181311006) (w 0x22042df87ea83c7 0x75c53d41e383c6 0xcac0eb86988737 0xba40c6818b0642))) (q (q (w 0xc2c18745618216 0x212c57e8a00861f 0x224429e88830746 0xba44f18bed0732) (w 0xc3c08582e70186 0x155443d430f8ac2 0x26fc22f8b568ac3 0x22043a3816b10b2)) (q (w 0x25cc3f58c570692 0xbe440c87650016 0x1acc16982e705de 0x18c4446866b113e) (w 0x158e17488690c5e 0x3342313c16b0049 0x49c3c3464d87ca 0x184c347c2e900d6)))) (q (q (q (w 0x1e1a362c2d30cde 0x1ac41d8555052a 0xf842798c31089a 0x22045ee8039132a) (w 0x2eb43a382c104fe 0x8bc1148bab10f6 0xd1c6768765044a 0x1b1417382f90692)) (q (w 0xcb400587eb0c4e 0x178c16582e910d2 0x206417786c48073 0x334201cc03904ff) (w 0x284a14ac2e9045e 0x2c17486d18316 0x24142b1868e920b 0x9fc43a8561052a))) (q (q (w 0xa5629f82e884ff 0x14fe43483e30be5 0x294a2b1ccad0be5 0x158c529453f8a7e) (w 0x14fe173853e8ac7 0x17ce174820b0d31 0x9fc44186c50a7e 0x14fe159888084ff)) (q (w 0x2932347c27f19a1 0x1a6640187c904f2 0x72c0eb80391005 0x2dd4401403985d2) (w 0x1b1603a82e913aa 0xc1c6334905854a 0x7c0e389c09403 0x15e200fc96f17da))))))) (q (q (q (q (q (w 0x1a2e34583cf1186 0x11241ad841d0b8d 0x3543b2884b0b6e 0x14ec0e5868f018a) (w 0x200c63785410d16 0x1d41748869003e 0x24844f183410f0e 0x1a3e43a855510f6)) (q (w 0x16fc03480451101 0x1a3e174868f1243 0x14ea490c92105d1 0x200c13f81cb0d16) (w 0x1d41748921003e 0x21ec4f1868f0186 0x6d213fc8750aaa 0x107c1dc81eb0706))) (q (q (w 0x29fc037807109c2 0x223435986330c32 0x3324695406f824e 0x1ec42498b271106) (w 0x8ac5d688671052 0x8bc40c8339044e 0xf6403a82950426 0x9fc17482310e4a)) (q (w 0x20646648338836b 0x84c03a82e9045e 0x172c2f341eb84fe 0x9ce433882904e6) (w 0x7b413985f31105 0xf5c0da84df03d6 0xa5419c806f07b2 0x22344b186750d66)))) (q (q (q (w 0x20a43d881270c5e 0xd043c3807510ce 0x8bc40c855d0426 0x2eb413382310e4a) (w 0x9fc17482270456 0xe8c643406f99a2 0x293440180d51096 0xd043c382e903ee)) (q (w 0x6d603780c304fe 0x1e1c2aa8c251365 0x82c23641eb8682 0x192c06a87651096) (w 0x1bc1a087870426 0x8c4392822f1032 0x9fc17481eb10f6 0x21ec1158bad0d32))) (q (q (w 0x30c13f82e903d6 0x20620f5c1b500de 0x9e45d6822911fe 0x75c52682e505ce) (w 0xd043c3807505d2 0x1bc061827f0426 0x2ad20dac1eb036a 0x35442583a30416)) (q (w 0x1e1c17481b51006 0x1be037827f0682 0x29320dac9d114a5 0x30c41b841eb821a) (w 0x14c40eb83d30c4e 0x15dc03488c30a86 0x21a41178a531932 0x21641f2828705d2))))) (q (q (q (w 0x21d42aa887b00de 0xdc4224884a83db 0x82c3c38c9901aa 0x14c41e9806b08e6) (w 0x21ec1f282e910d2 0xe406188750aaa 0x220c037885900ea 0xe410585768073)) (q (w 0x1bc42c83e505d2 0x200c43a855510f6 0x9ce2b688c28073 0x1ac3c3869b0e8d) (w 0xa1c13985790426 0x1bc42c83e505d2 0x1c3443a855510f6 0xe60f688190072))) (q (q (w 0xe7433a84930b35 0x30c44085c7120a 0xe6c5e38a3b120e 0x7c425822b175a) (w 0x2e8c13983990746 0xe40eb889117da 0x278c17488691106 0x21d42aa887b050e)) (w 0x7b440c806f10b2 0x73 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(1,117660295028871),(3,1026919682631073927),(5,1581239),(6,9150566945894354174049),(7,657604719695413264),(10,20106642457449452346293632247106052113),(11,19109721485375914416294164928141738016),(13,8597178146578054250641),(15,8892348559860342063279),(16,14564114486),(18,9298248986524824862834),(19,8892375604000980672727),(20,14362787926),(21,14362001441),(22,1425454),(23,69287875487295499042946359508211023889),(24,6368924221690545833409223779008552),(25,62476231120297846563851675032787419202),(27,1135039062660849834),(28,138554706378807),(30,1933451),(31,981871589849776161),(32,75264524628598618926481608),(33,8892344074953620176926),(34,100614307520609),(35,940929337986776363627123548186),(36,7896057746692873887830),(37,12618117929805699014681),(40,1080966727188471920),(41,936857585822449803),(43,26296534905575736351121433),(55,16241279073),(57,16980386013),(58,16241279009),(59,123154966519841),(61,9150593984536695742522),(62,282270278373146871828672757766),(63,390660774542806199975480254115423709274138),(64,9335174022963675136160),(65,8117414157133615882380),(66,12987052816778589241376),(67,14698078355),(69,76169411027715291604025498),(73,1013431425616298014),(74,136905372827849),(75,103367400738063147178860569),(77,7121258451406152687760),(79,86871888756769),(85,117570471175457090184601610),(91,968376734960574611),(92,981871590654828571),(93,106115422871725),(94,79172421034033),(100,15168282794),(101,27808651491859996669722653),(102,117570471193471488694116358),(107,122407096840672632358789126),(112,986376289995956359),(115,1022419930287661190),(121,1966239),(124,1080925487582421023),(129,12618090910408166268950),(130,14362820694),(131,123314123386405015691821122),(136,1026944424595423389),(137,869295894763380881),(138,557139514502165181710097055882),(139,66498041368793302982434970),(141,2066283061724913590297),(142,86441553675610017862246425),(144,309520072655047512639608127520),(145,29319845686869884500394006),(154,1008893188419747873),(155,8855148809891133005857),(156,436899197002965021),(164,8264843959344669401113),(165,1121502422705283248),(166,1020135437826175646525613670425),(167,76473561115163589048770715),(173,8412728726285641293969),(179,139104396001456),(182,1013428676904624273),(185,8265136746105329164432),(186,10847144907794660253702),(187,30225064158939170161885194),(188,203417369329699),(189,14698561690),(190,8412526042313250930856),(191,94018043199622),(192,98416089710726),(193,124804368777350),(194,14905419600110310195234),(195,95117554827398),(196,99515601338502),(203,23757373539),(207,1393961290185014667518567250128259823287083025),(210,9150593946049359388705),(212,19647258430245742634549270),(213,12885426223),(214,819751900950118568),(218,1139543212044189871),(220,1135039062660833455),(221,1085492868750590150),(223,1117020815793389728),(224,8412584595705812050080),(225,139104395853993),(227,128105319817350),(230,4237528169261099874800303179665015762296455185),(234,309521583664748076135027572765),(236,15168037003),(238,132504909987978),(240,284755831075894770665110487071),(241,5111766439320226048020689017339958),(242,1414190210337841178),(243,1121502422638174368),(244,8301976191055340748956),(245,8154307660125650034845),(249,86744892187379471762055193),(250,124258371403944),(253,544755278406032920444406988938),(256,86742825904327641916506138),(260,15369453742),(266,2271889873847502041422045460684834),(267,117269494144196338226946082),(269,299615645461891771489036132384),(270,75264561522086766345658570),(273,2271877479334687806636249575604240),(281,1080950782457413665),(286,136905372278929),(288,626472622208528139655503528080),(289,614090802156015483349516943504),(291,567611759483417171079223152980776848670737),(292,1950108670390173727),(294,11289920813158069854226),(295,11289920815357093109778),(296,9150449853955188408377),(297,1089987120515678387),(300,120960977551507),(302,1080960127635374192),(303,1094477525197996179),(304,27808651491857247890653210),(305,2312442301262406305528384630046738),(306,15200959386078618779680),(308,1139540460647653546),(309,1121521666642092246),(311,596758433233301089616807780384),(312,37783211994006760236449824),(313,8892398124745010569386),(315,132506721984657),(320,1026944424797216983),(321,29231147873723330936595397665455919958160799113222),(322,1067470773391261867),(329,9298167937122211668057),(330,96722994878766834025725984),(331,8855419042361449373723),(347,1026944424662982859),(349,9150666047630171045977),(350,1139543212044017839),(351,11843354684208932642848),(354,1139543210366197931),(356,136351858475181),(364,139104932995265),(365,6899906538516784431238),(372,16241770610),(376,299616552599018869327990562838),(378,9187505475537887125664),(385,103366643810350),(390,596758433233301089616807788576),(391,73147096487692514253561970),(394,1139535513248047272),(396,1080925489058799639),(401,4442323119933164259420824033566753),(402,123152148144215),(403,76473745654651475627057297),(408,1026944424864317652),(409,299616551934913580619228512281),(413,10671497262),(414,12987070831177367224352),(417,124259512303790),(426,1017924578943811722),(427,14794739153262386675778),(431,1121528813668974797),(437,136355079839911),(438,8043618172539943247899),(439,8892375604000712237256),(440,128107467563142),(451,132506990485703),(454,7416487435123968778406),(455,125359024185548),(456,132506990485680),(458,9335169526508725649581),(459,103366643761299),(462,9150670553429560754391),(464,1089995369336193229),(468,626459019985033346628990541982),(472,1121528813467541680),(473,63140865388219903148654454255768895554),(474,1139543209829384365),(478,8892357587952868188364),(480,1008906378531954727),(481,9187505493131415527581),(482,124258841370826),(483,100062068416566),(484,136355616891085),(485,105563720744993),(493,5756041752418271895585),(502,1026944424528289937),(503,100067235913782),(505,9335079445721628532881),(508,1094495119531794579),(514,14020088509750865256508),(521,9335151513209727836338),(522,981870487519322139),(523,133055739748507),(525,123709554950289),(526,9187564041576107311280),(528,12618090910408166268998),(529,1117010367546597430),(533,9187564041576979849376),(534,1121528812326477993),(535,1425511),(538,15532703502249109282872),(539,37783211921946417352228890),(540,117659959279639),(546,8892357570357997478059),(547,3247018808625517027353),(548,1135032465121534106),(560,8412728728488557338784),(561,132504104607790),(564,1121521666642092241),(565,1139544310683238557),(567,3039519),(570,133605361188928),(572,27808651527870649867649046),(576,8892141388779454971934),(577,1020135437826175645975857856537),(578,1139543211977171160),(580,106114751733806),(581,1094480824873951402),(603,1139544312226996437),(604,1026942225773822109),(605,1139536064883155144),(606,1135039062661112010),(613,74960485185549673909714975),(614,1139536064882999453),(615,309519768837001462063827255318),(617,3547447),(618,14698545350),(620,9187582063123053093072),(622,710635919714376543991970873366),(629,1013429227532927137),(634,282280554095039643588122443794),(635,1859799),(637,1139547611097497804),(639,1666464917665529957),(645,76473708761178723988406472),(649,12027750053606685204486),(656,13282160193960348811304),(660,9187505493131482366109),(661,106394622720071898432667680),(663,36574286124867380379582496),(665,9335147008512736460969),(671,9150674994346286587929),(675,9334921798841533825192),(676,8265123232005697019962),(677,125359158403281),(678,284755528844462396549617623062),(680,3357676757270472687647),(681,1135039063399170220),(685,222108865839150),(688,133057014022247),(689,1139543212178243760),(691,36574175444400737622622240),(692,37783101264017565484982304),(696,139104932995288),(701,842273747645841542),(706,16643981425),(709,1441255788969852960),(711,1013412731167154326),(713,8929066404871970963595),(719,132506453704913),(720,819754099772031030),(721,921139219441970303187357958226),(725,85771571175457),(727,1085495067035623600),(728,1414224295265525810),(729,702640711069343769),(730,1135026963334570077),(731,8412701696994047139994),(732,27808651550416138681237526),(746,1139543210433405103),(748,284754017687187866718277197846),(750,80273610948655),(757,869290946961080477),(759,76473745672688417816453336),(760,8458391268877788209022059355234330),(763,8892393618399490113712),(768,14351864145614343323654),(769,176473763995674),(770,14315123789751604543522),(771,2312442300355490579888528234397714),(772,1008911873942495263),(773,1116979573369020446),(774,15089887040847405711394),(775,309521584070576447955929595929),(776,3481903),(777,3514655),(778,3547451),(779,37782916774058281973399612),(780,3481873),(784,3449113),(785,3547417),(786,1080943082922844193),(788,3514653),(789,3547421),(790,1117015859333177401),(794,9150593972441799458873),(795,3579060201952221806617),(796,3689727158897085054986),(797,8855301933380123099169),(798,132505581207753),(799,19647258389713345988214801),(800,14430060714),(801,132506252435591),(802,14352026281799475060742),(803,3350823),(804,2957667),(806,133056008167538),(807,125359426797777),(808,1139543212178497745),(809,3186995),(810,3219763),(812,849264650346164774728439889952),(813,1589839395187032124),(815,2066283061724913590294),(817,309521584070535900715876286496),(818,11879669806),(819,3350841),(820,3383611),(821,3416379),(822,16644964472),(824,1711498158918041660),(825,711649014735487006),(829,1139547061341257901),(831,3547457),(832,14647165200672710262850),(833,9187564041576979857568),(834,3318087),(835,9187505493131415617696),(836,14942313105852063088706),(838,80273610948710),(841,86446239720617418101612566),(842,10551929459065653248025),(843,1013416029702013078),(845,292764215570325529),(847,119311374614730),(848,117661704470728),(850,194065950040090),(851,2842911),(852,16175087821),(853,3514715),(856,1017933922107998342),(860,1135039057291722886),(861,1116972981198831736),(863,309521584070553915114117136413),(866,11807006147011064373304),(870,16712040618),(871,33853944717761840547381292),(872,100067370721453),(873,9187505493132287672477),(874,11585118278274758623261),(875,1418702609883955260),(876,8892357563211104788655),(877,13688047119174080364604),(878,3416435),(879,1013430876934512799),(883,16107962464),(886,2040035),(887,11806208973589243494429),(890,132505983885488),(891,2454431560583041301546289728946210),(893,123709823778905),(894,117659959222418),(898,34759975017706602023346201),(900,309512515282083774287235506198),(903,76473708544980650959306909),(908,292764215704543257),(911,1008911879311720481),(916,15033311328),(919,80273610948632),(925,12550758446),(935,981884780364947479),(936,819708464468779062),(940,3210102802481504583711),(941,1017924576259162246),(943,467997858884264306003884032134),(948,86447494099215538185011232),(950,4464634531228745654297),(951,8265010643666361106462),(966,9335079445721561792672),(967,132505983983792),(969,819735405792378934),(971,837749804301860922),(973,864771402066083904),(974,123152147685407),(975,14315123807345938333762),(977,1080980472493310064),(979,1008886590141939808),(981,123709756719309),(983,12482723887),(985,225331384312115152915699851293),(987,1080930438539059255),(988,1135006073687965820),(990,74960522092585459152912544),(991,136352328237113),(993,123155906347041),(994,9335137993064728445102),(995,9335169527061703041229),(996,102816284008602),(997,309514329630138468605683433504),(998,14020088505352482938909),(999,11584893080700599877643),(1000,14697947217),(1001,1134975279509528599),(1002,37782916774043986778521632),(1006,105562780213279),(1018,1008893188418838559),(1029,916113412467674390415538610231),(1047,1139547610225057952),(1049,708177872841491411418101768224),(1050,846816881224440323224990384150),(1054,1080987070233444441),(1055,9298167939323516395550),(1057,539789614310445999035886460960),(1072,1876081),(1074,58034269161203918065491990),(1078,123158188507169),(1080,309519770017737200168606105631),(1091,925712),(1092,1105966),(1093,1966254),(1094,3383583),(1095,2629919),(1096,129757540212911),(1097,136354475065433),(1098,7084369466306188484638),(1099,2535585955985303265378411156332566),(1100,10551947470165694996502),(1101,123617277192009961460531234),(1102,1292568830941724704),(1103,3449209),(1104,3088705),(1105,106390084357094681826557981),(1106,8264979067335235330075),(1107,9187505493131415257245),(1108,309519770017737215563647942678),(1109,309521583664748077784295014425),(1110,74962256262168772110057502),(1111,36574286124865180886564896),(1112,129755929518255),(1113,981886980193509403),(1114,2892063),(1115,9150670551779554951328),(1116,76170591763467142023053466),(1117,1080943082252017745),(1118,36574286084320138245832736),(1119,123159664599129),(1120,14765744338),(1121,1049438780548047018),(1122,3547423),(1123,66527299117113),(1124,9799082014),(1125,10551929453568162258970),(1126,76473708765689471380701358),(1127,86441553801713007995387935),(1128,708131022280062442320593084447),(1129,8855301932278463569979),(1130,9335169500119573987485),(1131,27808651527885493341773846),(1132,1288079525166710815),(1133,123155906691105),(1134,1008893187613794337),(1135,8965959889170763694214),(1136,1414224301640867890),(1137,11437526296992653131814),(1138,16443465941),(1139,130307229155533),(1140,1085495067773821104),(1141,1288082823433150489),(1142,2515308503280075497729613917339700),(1143,139104596893867),(1144,2629947),(1145,326708295070360505162246887504256472186902),(1146,123157584338977),(1147,12886007872),(1148,132506990739681),(1149,2211030263823540322784191168659484),(1150,139104396001482),(1151,2398346971950310744086),(1152,309521584070576447957808676896),(1153,132506252411040),(1156,9298010295746184970396),(1157,3514721),(1158,2892097),(1159,12618009843414642122777),(1160,16107651130),(1161,9335137994166656237728),(1162,3449143),(1163,10588683330128273858582),(1164,1292601819780579388),(1165,1292586425543950368),(1166,1013430876934512797),(1167,309521584070549411513952870417),(1169,3383643),(1170,29319845736440270149992480),(1171,2842939),(1172,2580767),(1173,707150362641645626),(1174,940939013525403965817992208413),(1175,1008911880117420065),(1176,1121502422235349149),(1177,1026919682631098536),(1178,1026944424931451089),(1179,1139536065151565984),(1180,1139536065151606984),(1181,139102919434394),(1182,29319845722916825407553568),(1183,14363001037),(1184,3383607),(1185,139104395993248),(1186,4464548965583463874585),(1187,19647073926779507122053142),(1188,1292563883072208918),(1189,16980418780),(1190,3449175),(1191,1292580927314640918),(1192,26599578080260235488083990),(1193,3383639),(1194,309521584070549423609117614102),(1195,26296202859679909463449626),(1196,16912449649),(1197,123158188392481),(1198,941305654541541405),(1199,9150593984536427307062),(1200,123158187483167),(1201,3416445),(1202,9335142475223409205418),(1203,16980418748),(1204,1139516821147631770),(1205,12987052816778924843040),(1206,12765556771658043711519),(1208,129755929600175),(1209,1085473625686343855),(1210,34758831188952601950732314),(1211,986406526632845459),(1212,925720),(1213,9335137994166656278737),(1214,3416411),(1215,11806479223652350337056),(1216,1544785255830536218),(1217,1135030815182258288),(1218,16913399932),(1219,10551929455767118389273),(1220,106115489988641),(1221,37781330205425513064038426),(1222,981847947531182163),(1223,623987672086631186031477907488),(1224,1135009371148263485),(1225,837755299443515453),(1226,1026944424931295389),(1227,2398328957551801262102),(1228,4543799551110257259723393423638559),(1229,1117025214578163880),(1230,837756402579324955),(1231,10551947467966604615705),(1232,711654509876879385),(1233,1121528812326690992),(1234,1135030266030686301),(1235,11806208971939372072977),(1236,544759813427198308464242081834),(1237,3383667),(1238,1414228693312036906),(1239,37783211921949166198521888),(1240,131949046661206),(1241,7651246166),(1242,102816753819802),(1243,981890277923299383),(1244,75264524628598619060306077),(1245,1008911880251637793),(1246,2398346975798534291481),(1247,13872496542762679066649),(1248,132506722066608),(1249,9298275992726473170974),(1250,824246153520504977),(1251,8053899350),(1252,1117025214578426056),(1253,1139540462124204220),(1254,7651115062),(1255,4464575984432851640345),(1257,15033172015),(1258,11806758476516061282336),(1259,8412728726288929980573),(1260,76171218835662161023672476),(1261,846779545021571226),(1262,8043618185727237677083),(1263,1139543212178481356),(1264,14020088512500852293692),(1265,1982691),(1266,309521584070553912365539541018),(1267,1121528811319795872),(1268,1139547061341659341),(1269,1851531),(1270,16107405340),(1271,542278794823679445675146977338),(1272,139104396001450),(1273,1116979574979878942),(1274,139104597450972),(1275,106394770266938567907999776),(1276,1116994966531817529),(1277,16710811702),(1278,13651108582383788974135),(1279,1715922041670549530),(1280,1139516821147615407),(1281,9335079442422691348680),(1282,986406529451647123),(1283,139104395952245),(1284,75264524538501884481355806),(1285,11585073225236054728730),(1286,104579573292723340455665695),(1287,9664061456),(1288,542278793642921171429886263318),(1290,14697603155),(1291,1288077325875019807),(1292,1139547061341249709),(1293,1026944424797208736),(1294,132506252443864),(1295,7342195999587650764831),(1296,1693481561116835896),(1297,9150449851754554531870),(1298,72844901894741361357668368),(1299,1094495120404332698),(1300,1026944424931451080),(1301,7084252354570109820987),(1302,13023964301730452537376),(1303,1085481872359006368),(1304,9150666030035837517881),(1305,238046415151130),(1306,1026944424662982860),(1307,8265010634868321919009),(1308,1121521666642092236),(1309,102816485294234),(1310,13872496542762007986201),(1311,113643639274792352479641625),(1312,132506252296390),(1313,106115020226720),(1314,837722860897443871),(1315,9150454358654328406176),(1316,1085492869623087313),(1317,1117016417008984224),(1318,103366643802266),(1319,9298172442926029996188),(1320,139104060383445),(1321,139104395854000),(1322,13651153631026661310546),(1323,103366643605651),(1324,132505983885485),(1325,128106058031264),(1326,29319808829440772280672285),(1327,10551929440923711389721),(1328,106114483200145),(1329,27808651491856696322809878),(1330,173175229112346),(1331,1013430876196315281),(1332,36573585072016539659739153),(1333,1292566082363932698),(1334,139104597278893),(1335,1116958681976791063),(1336,12214255663),(1337,1085497268139204777),(1338,29319698144468883111936022),(1339,132505110650929),(1340,1139547611231649965),(1342,29319698112917294823981078),(1343,3579064711049474465818),(1344,96718677800160054364004384),(1345,37781330205429360616488985),(1346,16107700288),(1347,12765709902292852490266),(1348,29319845736440270149648410),(1349,711654509541597217),(1350,8356976741353006003812947211067424),(1351,16980394189),(1352,16926990841650492131721238),(1353,12618009843415447429145),(1354,596758433233301074223644999712),(1355,11437445235497895346198),(1356,11745247262),(1357,12214738998),(1358,3247018815222586794006),(1359,26599578080272879938953242),(1360,75264524610566624271114336),(1361,869298093987979421),(1362,16107618358),(1363,120960977551387),(1364,648554082684100624),(1365,13872496536165005320217),(1366,123709823385745),(1367,12215115830),(1368,1013410532143898771),(1369,3394610777814538117142),(1371,8855306450176104865846),(1372,968380033428332691),(1373,1085473625619013777),(1374,8265105217604838694970),(1375,8929210537655118545042),(1376,1085491220019667089),(1377,124258572787815),(1378,819708464468508697),(1379,1085481872358973600),(1380,3514711),(1381,117661704454219),(1382,7121294492848293650486),(1383,8892357587952935330007),(1384,11807033199941621514272),(1385,12765561280205473407007),(1386,1049453075944235176),(1387,1139543210836074669),(1388,238046415151126),(1389,9335151509363786195153),(1390,11437373169657520209951),(1391,1288079523354763293),(1392,1697892797673570336),(1393,36573843362462369485094944),(1394,1139544312227045589),(1395,1425521),(1396,1085491219214500000),(1397,123709354016928),(1398,869297544366366874),(1399,132506990280809),(1400,76473524235186243397812378),(1401,132504708784326),(1402,284753715308100463677694885914),(1403,1103514961828012178),(1404,777502515926371432365142917146),(1405,131951194357894),(1407,284744042757759830836367278102),(1408,1139544860908806301),(1409,76473450412175103421169808),(1410,1135039062661095628),(1411,37783211944481459865616416),(1412,1135039062661095571),(1413,4464503924087350042641),(1415,117655865180249),(1416,12618117929806504124441),(1417,1468229559589068806),(1418,626470808229286723575470219422),(1419,13651113095330674655303),(1420,1117025214578155693),(1421,7626953570371634206016490371997718),(1422,10551929440373620023313),(1423,1008859096780365847),(1425,1094495670428688586),(1426,12765709898993713274909),(1427,139104395952309),(1428,9335169527061367455956),(1429,11437526291493953937430),(1430,1558357077675171922),(1432,9335169527061367455961),(1434,1085473625686147217),(1435,98416425255046),(1436,61356379956211997005307926),(1437,8412701700842472407194),(1438,132506319544525),(1439,1085473625417687185),(1441,11437526317883373985814),(1442,37783211944482009621430304),(1443,37783396492986988307603485),(1444,1139516821147566234),(1446,1085495068646187183),(1447,132504104607847),(1448,8929066404872709161106),(1449,139104395927753),(1450,1085497267132694729),(1452,8929215044004330766538),(1453,1089994819580379341),(1454,68312352435422230622732334),(1455,131951999377438),(1456,12765664863547799822362),(1457,8892357587952868188320),(1458,15168397482),(1459,1139543211977023648),(1461,1139544862318362829),(1462,1121528813467656352),(1465,11409399883),(1466,11806479192865622130720),(1467,11806479192865622065184),(1468,11584825526706189361181),(1469,8929070911221921120426),(1470,3579060207452397232153),(1471,616567288136508743590943850657),(1472,11437499272096421175334),(1473,7084346957107501006992),(1474,76169411027718040785748122),(1475,9335137996365880893652),(1476,1085495068377850032),(1478,14020088512500852424796),(1479,8892393620597372199057),(1482,120410079993883),(1485,10588822942266880737311),(1487,8855274911783164182555),(1488,12987070831177165439005),(1489,132506319282349),(1490,3209985700644520198175),(1491,623989789920938291659305222299),(1492,711622073411887134),(1494,1089970077414260850),(1495,12013920402),(1497,837768498281513018),(1499,13873000948669119651865),(1500,810742502202261534),(1502,9335169527061367193780),(1503,864790096045736000),(1504,36574286124867380446691360),(1505,986399381686542483),(1506,1116958680500396061),(1508,101716571013289),(1509,139103389049005),(1510,139103388950701),(1511,8264857502583775559738),(1512,1117012560865607769),(1514,1302574),(1515,139104396050608),(1516,6826115059173484216479),(1517,968361891486474387),(1519,1008911879311728673),(1520,7707939644315490162489976549113916),(1521,6715263390865646919705),(1522,1139547611231781052),(1524,869297544567840928),(1525,9150454358654328373421),(1526,124258371461295),(1527,8892357570358467223712),(1528,1135028616763613340),(1529,96720965439677298989531168),(1531,132506319184045),(1532,711635268088307742),(1533,132506990280849),(1534,8892393618398818992328),(1535,8892141388778314014750),(1536,1139516821147680944),(1537,792349332072929274772731658272),(1538,86867928686625),(1540,8892357587952868196564),(1541,139104597450940),(1542,1085482419967213724),(1543,188022327369750),(1544,8892393589807892381852),(1545,9298140884736309698590),(1546,86871888371745),(1547,139104060145757),(1549,136354474958935),(1550,6936818045460759527558),(1551,136354475982937),(1555,9187347845151808798750),(1556,564566551271195428713596698780),(1557,132506520657966),(1558,7121262966551994310710),(1559,8412728727934975844506),(1560,8412728725739174199456),(1562,1859763),(1563,837701420219359255),(1564,837769590141607959),(1566,114852565094406981922816029),(1569,16175112368),(1570,64684246675850311099629600),(1571,837755300987322429),(1572,824246703410618515),(1573,7084252339176946802713),(1575,7121168378859754864656),(1577,11621863147636018077725),(1578,58337459954917691727519774),(1579,75264044855604722401665196),(1580,1135039062660710570),(1581,37783211921949166131413024),(1582,1116991675178483832),(1583,846818694760842776950768074774),(1584,846824135148410040490903928854),(1585,10603585566),(1586,1085491769037635761),(1587,103366643810479),(1588,8043492070650799120522),(1589,1085473625417834557),(1595,9335169527061702738093),(1596,8412728729038313152669),(1597,124806650757288),(1599,9298249016208954138736),(1600,9150566931049000927325),(1602,9150404784419448447030),(1604,12987016787981905428497),(1605,7121285483450149871763),(1607,1139543209292456105),(1608,66800641758581733673123996),(1609,120410886242504),(1611,502641438239300500158173913110),(1612,132506722246832),(1613,11437499272096421175318),(1614,10604126238),(1615,16107421726),(1616,8375664084311025746090),(1617,68312352435422231763599516),(1618,98967590600728),(1619,864777996719628321),(1620,96768767647783),(1622,139104395796656),(1623,117651435413527),(1625,385048),(1628,16643981359),(1629,37782289463144991978422303),(1630,1008892088102420513),(1631,85771571437601),(1633,963872585442344983),(1634,56078784258071),(1635,247723820646129687),(1637,810742502202146832),(1638,869293696008462448),(1639,98967590600806),(1640,16242311282),(1641,66527299051575),(1642,1116992771199459367),(1643,132506721845393),(1646,869298093987979409),(1647,11843201538727830872090),(1650,11806208974138932191257),(1652,2398328957001978265617),(1653,86868264230945),(1657,123315045737123898500644930),(1659,9150449852302700060736),(1660,2213875024314985824278),(1662,1013413282802032797),(1664,12765664862997775466522),(1665,11843327642267988451354),(1667,14765744275),(1669,14698545287),(1670,106115422740637),(1671,9150404794861318774800),(1672,792356585258722879859044245536),(1674,8855419025868774957083),(1677,11584821018158558404634),(1678,235847391895578),(1682,206716307021912),(1683,8043744286519219970071),(1684,139104395952316),(1687,8264983604474263158880),(1688,132503030800430),(1689,113643491624268673533354039),(1690,6973711525362110013470),(1692,74960116241692341310070841),(1693,963872581348958266),(1695,111829881506892948957519927),(1696,8264857497636711743584),(1697,1288061931168718877),(1698,9335137993614752719025),(1699,1292583126337929242),(1700,10551974491763392094230),(1701,9298140900131283918875),(1702,8338914715200107380897),(1704,1085468127255675049),(1706,981883686357368922),(1707,12281905238),(1708,1116994968679555130),(1709,136355616514221),(1710,131953677172822),(1711,9150598488137800417440),(1712,1135043453861503065),(1713,9298275991627162722397),(1714,1135024762163830873),(1716,1121502421430018193),(1718,8929070911222122463402),(1719,16912449583),(1720,8043649714780571410522),(1721,1085473625686122641),(1722,9335137993064527020204),(1723,864791189852258327),(1725,284753715345052498618726211606),(1726,1117010367815032890),(1727,1966127),(1730,963856088674541596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546772 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f3459381c31759 0x21ec1f2803900e6 0x1bc42c82e90aaa 0x6d201cc9e310ea) (w 0x5343a341b593c6 0x2c40c8075089a 0x6d20f6c0390fd6 0xba4037885907ca)) (q (w 0x24fa13cc8750ac2 0x21a451c827f88ce 0x33421a0c06f10b2 0x7b61a0888103da) (w 0x1104053806b0f0d 0x19e444f85d30a1e 0x20ec3a382b30d8a 0x22040f68953073a))) (q (q (w 0xba44348cd10682 0x206443a806f10b2 0x220c01c87eb0016 0x1e1a053c44d04f2) (w 0x20ec03582b300ae 0x21a41e48a350e8e 0x1fac005881900ea 0x84c03788590072)) (q (w 0x220405382e90f1e 0x15c13f868680af 0x216405384e710d2 0x193443a856100de) (w 0x200a02bc06f10b2 0xbfc177876503d6 0x2c40c82e905ce 0x9e444180390fd6)))) (q (q (q (w 0x216402b8903143a 0x107429f40a780de 0x1b1443484c30e8e 0x1bd413c88831032) (w 0x1fac00580a7052a 0x15c50e80750072 0x319a0f5c06f10b2 0x7ac012808b061e)) (q (w 0x1d414a85770a8a 0x9e401c87eb0016 0x15c48183e505d2 0x96053806f10b2) (w 0x17b429e889103c5 0x29c012867712c6 0xba450e89030926 0x20644f1806f10b2))) (q (q (w 0x220c01c87eb0016 0x21d42b0805704f2 0xe61fd8b0a804b 0x1d1202bc3c90739) (w 0x1d0c02b806f8aaa 0x15e3a08a3508ce 0x1cdc381867f15a1 0x14f4109822f0bce)) (q (w 0x94448801f0b32 0x170427b84930262 0x15640168a1d1206 0x1d243a180570b8a) (w 0x1efc62d40758e96 0x2d1c395816b0e6e 0x2b3c24981310e7a 0x15c3a08a1d1206))))) (q (q (q (q (w 0x170401287330e92 0x1d603a87350e96 0x1664045c5c10049 0x17143a4874b00ea) (w 0x1cc60440758b7a 0x29e02b874100ea 0x1d405384c11439 0x25e43a2405780ae)) (q (w 0x11c202bc05700eb 0x29e2a08b5314a2 0x16602c8cb30e61 0x37606e80db02fd) (w 0x78e24a84970f3d 0x1dc39f80591809 0x1545ed872e80b3 0xc444ed41eb809e))) (q (q (w 0x2cd403a41ed81be 0x9e602c87370262 0x7144bc8cd70e89 0xc4c18b8ca50472) (w 0xc4c65282390696 0x1cdc0988279062e 0x184397427980b2 0x9e446d80e112ee)) (q (w 0x25dc39740e18262 0x305465f804f00aa 0x38639f813101c2 0x9e639f805b1829) (w 0x35a453089311949 0x151c0eb848a84ff 0xa565008229044a 0xc1c526812d1629)))) (q (q (q (w 0xc1c0eb82dd186a 0x8a42a38be9052a 0x2c0eb8d6c85d3 0xc1c14a82e9068a) (w 0xba40e7896485d3 0x25920e7c00b052a 0x2faa0e9c00b03a6 0x2c47781f10b4a)) (q (w 0x16342fc4295860e 0xa5416e8c0103f2 0xb1a0fcc30703a6 0x7e40c581910b76) (w 0x222a0c5c00b03a6 0x90a0c8c1cf05b2 0x73c44541d38016 0x16a412b8412839f))) (q (q (w 0x1d1405487e883f3 0x151c11d85628487 0x259c00585c703f2 0x6440e7818b060e) (w 0x73e1d18a108317 0x7e607a8bc3157d 0xa5639f80a918c1 0x236046858d15ed)) (q (w 0x10e4174c0a500ad 0xc3e1f28ae885ff 0xd0616c800b0729 0x272a1c1c4dd0249) (w 0x921c8c5770722 0x17c431743958b76 0x17c424988d68737 0x34fc237812a8773)))))) (q (q (q (q (q (w 0x2fea1ecc0b301aa 0xba46574413847e 0x119c081802885d3 0x82c5b2446d889a) (w 0x11c62c4802488df 0x21f2239c9490251 0x162c1cb44c18aaa 0x155443e822f1036)) (q (w 0x84c093888d0cea 0x320423d44dd8422 0x27c45f688850732 0x25742bc44e7909a) (w 0x170c0e38c9910b6 0x18bc4be84e713c6 0x1d9c3c4820d024e 0x137400284c1109a))) (q (q (w 0x3dc07180c30f12 0x2f143b341c781da 0x38c0768789038e 0x1a435d41c790ee) (w 0x1e22260c063041b 0x19b226ec06b0252 0x1d22273c2110456 0x198430984dd0276)) (q (w 0xb941228a6f0522 0x174393806b0f12 0x1a435d81c70332 0x139c0d387ed00c6) (w 0x31740fb81ac89bb 0xe5c1728a3b04b6 0x71e26084dd038e 0x97c012425b83ae)))) (q (q (q (w 0x13063e4802c84bf 0x1fd226ec42d0059 0x47c09886090bd6 0x14fe02c873689cf) (w 0x9fc09f8c2718a9 0x305446d8a371ad2 0x1c2a13fc4db0262 0x50439645459552)) (q (w 0xb422a2c54502a6 0x1d0a168c0d505de 0xa7401845478e32 0x1e220d8c1b10496) (w 0x1034012456197f2 0x15b62e18024881b 0x9212bc2570049 0x165401245898b52))) (q (q (w 0x16362c880248b17 0x922c8c5a70049 0x104401244098812 0x16562be85c68823) (w 0x278a2cdca270049 0x2b9401245a58afa 0x16a62be8b288b4f 0x2d6225bc4b70049)) (q (w 0xfe401245bb8afa 0x17062be8b5a87f3 0x8722e1c57d1661 0x2bc4012421d8afa) (w 0x105e2be84168b8f 0x31fa2f5c57d18ed 0x2f9401245f18afa 0x18262be8bbc8be7))))) (q (q (q (q (w 0x2dea313c57d16fd 0x15f45f0464b8afa 0xe862be83a08c9b 0x92345c57d1199) (w 0x15f43e3468f9646 0x164e2be85928d33 0x2afa362c57d16a1 0x29e401246f58afa)) (q (w 0x14ce29980248e1b 0x92392c57d15f1 0x122c012446b88d6 0x11d623a80248917) (w 0x13fa120c57d0481 0x237c01244ff8afa 0x94e2be8252804b 0x7e20dac57d0369))) (q (q (w 0x15f414a41f98afa 0x15f66878714852b 0xd92397c8d31001 0x7d41cf87a310c2) (w 0x16c06d892e8e63 0x1afa06dc131025e 0x314c36a46bf854a 0x2104229884c8e83)) (q (w 0x1b5e36b82ce8e8f 0x10e23b2c29b18d5 0x3fc08c47878016 0x55c02c40838106) (w 0x46602a8d4081ff 0x22a0f9c1f314bd 0x1cca3c7c44b082e 0x109c2dd47a397c6)))) (q (q (q (w 0x23ec2f44427890e 0x17fa243c59913c2 0x2b3466e44d989b2 0x55c3b887d91ad2) (w 0x4cc39945bb827e 0x16c3d141338ee2 0x4ce3a981330ea6 0x4cc09887e50221)) (q (w 0x9dc3f447a38042 0xd2c56681c51536 0x1c4461685bb148e 0x1f840ab81550fb2) (w 0x1ccc09981310f46 0x1dc41898aa28b77 0x4cc0ab813f0fb2 0x1c423d8c5bb0e66))) (q (q (w 0x4f40a9877102b6 0x1f840108a430fb2 0x4cc09887e50f62 0x56a3d8c5bb0e66) (w 0x1dc438887e10042 0x1f9409e815302ae 0x2ada0adc7330266 0x1f840aa8711144a)) (q (w 0x1ec40ad87d90f46 0x16ec0c687330266 0x56e0988a428267 0x24722ddc2311345) (w 0x30c2230c16b08c2 0x11844ca84c707c2 0x29341f7446182d6 0x293401643ef8fce))))))) (q (q (q (q (q (q (w 0xfbc65d87d68f47 0x13cc0af810f0ee2 0x1fbc1f08ba70fbe 0x265426384b50986) (w 0x8409987e50992 0x2a921f7c7bf0fb2 0x13ca263c021143a 0x26541f783e102d6)) (q (w 0xf863f28021098e 0x1f521f7c4c91439 0x1f5c263c2130a7a 0xf8452683b1012a) (w 0x43408785590f76 0x1fbc50e8493132a 0x1f940b587d907de 0x2a943f380210266))) (q (q (w 0x43e0108aa51206 0xf0e0b585290785 0x14ba1f0c16b0e1d 0xfbe40287f904a2) (w 0x167c294c38709a9 0x64c25d854f096e 0x17f42cf8ad68e1f 0x153c25b81930e1e)) (q (w 0xfd61fa8b8e8e1f 0x15cc2a5c54b0ae1 0x153c0c984bb0a46 0x15d42ef85708f63) (w 0x17f453681f70bbf 0x2b5a3d8c54f0f62 0x1c3c3d885eb0ca2 0x8dc5fd470f8326)))) (q (q (q (w 0x24ba3d8c54f046f 0x7dc33d4237846e 0x206a3e3c5eb0f77 0x5640d541a5834a) (w 0x89c01689d3141e 0x1ec42a78391046a 0x2d4c26283648723 0x16441c88a4909e6)) (q (w 0x153c0c985fd0bf2 0xe463dd87c70262 0x4c4341897b0101 0xe4416c82368103) (w 0x148c1fa42378a9e 0x2f7c193c54f064e 0x1c7c1c882d9046e 0xe4416c8237064e))) (q (q (w 0x2060c983910102 0x16b40c9859f09b1 0xc7c2b8854f0bfe 0x8dc04a84cc846f) (w 0x17aa11bc54f0326 0xb2193c237063e 0x9bc40a4391844e 0xb465c859f0ab2)) (q (w 0x2040c98563044e 0x17e42cb846b046e 0xd042a7831f064e 0x2af452e8772846f) (w 0xa43aa87f70ff2 0xa1c1da426f850e 0xc9e5e587fe863f 0xc9c2ac8bf70059))))) (q (q (q (q (w 0x2b6c2b843278b4a 0x2c641a0c5df0aee 0x64c2ac802d044e 0xd0443b43b58a9e) (w 0x1bbc19b82a50426 0xbb450586690cea 0xed420a8761102a 0x8dc040854f0326)) (q (w 0x206193870f063e 0x173a18fc6351805 0x17ca193c2a515c2 0x1c342a5854f15ae) (w 0xd0604081930cf6 0x17e42198a5909a1 0xd040fb85fd0e1e 0x1cc11bc2370a9e))) (q (q (w 0x17f40fb85f68683 0x153c2d381930682 0x158a040c081046e 0x35146ba41f7845e) (w 0x1df211bcbd71816 0x1e6a1a0c7f5182a 0x13e5ed804f00aa 0x203a02ac1570291)) (q (w 0x15629f80551896 0x40a0a4ccbf1979 0x1e4a0abc4011302 0x1db2074c0e501d2) (w 0x1b6c40543b58b32 0x242c26f829487eb 0x100454942959592 0x13661528334898b)))) (q (q (q (w 0x20722a5c4010769 0x2d822a7c9911456 0x23e43984571894a 0x140c1b1835d0a02) (w 0x16b60ca818f0a0a 0x30aa2efc06b0f01 0xd7428087310ab2 0x63c0c98ccf06c6)) (q (w 0x177c10445eb832a 0xe640e5826101aa 0x14040ca81f50a6e 0x141c2fc82e7031e) (w 0x1ff44a584930a0a 0x17ac19084bf108a 0x141c2fc8193032a 0x1362104c94b0a0a))) (q (q (w 0xe8c0fa4261857e 0x252c104831109a2 0x63c28081950bf2 0x14141b183610a0e) (w 0x1f2c3fe42098b5a 0xf541098891108a 0x310c01681f50746 0x140439885590ae6)) (q (w 0x1414281836306ba 0x8243dc85ad10a6 0x6540c78193199e 0x7d42f5881283eb) (w 0x5641f48cca83eb 0x17ac3988bbf0ae6 0x63c1ae8501032a 0x141428183630326)))))) (q (q (q (q (q (w 0x5660fa85ad10a6 0x2e020c7c8910059 0x114c2b341939282 0xc141a44195854a) (w 0x82606a8d4683eb 0xafe2ac83a70d19 0x205a104c2091131 0xa4c4424321828a)) (q (w 0x153c4c887f08527 0x21242aa884686bb 0xd8e265877486c3 0xfb2265ca450ee5) (w 0x5641b243ed82b2 0x13460ac893686cb 0x286a280c1591271 0x564224450382b2))) (q (q (w 0x12ee0ac84ba8893 0x28d2282c1590c9d 0x564524450782b2 0x16b60ac8a388a9f) (w 0x2ff2003c159000d 0x5644ef45df82b2 0x17ce0ac8b628bd7 0x12e22fbc159170d)) (q (w 0x5644eb44b982b2 0x8760ac821c8bff 0x1332234c15908d1 0x56459d44cd82b2) (w 0x171e0ac85c68c9f 0x302233dc1591405 0x56449a46db82b2 0x167e0ac859e8ddf)))) (q (q (q (w 0x1b4a0bec15902f9 0x56445346d382b2 0x1c3e0ac8c288e1b 0x16da38fc1591265) (w 0x56428545b782b2 0xa060ac82808a17 0xe720ddc1590375 0x56415b439d82b2)) (q (w 0x1cc60ac8a28856f 0x11123b6c15918f1 0x5643c6444582b2 0x1e360ac89948f03) (w 0xfca3c9c15918ad 0x56448943f382b2 0x17be0ac85ee8f63 0x30ba3dcc1591861))) (q (q (w 0x5645f747bb82b2 0x7060ac81c08f8f 0x13ea328c1590ca1 0x56441744fb82b2) (w 0x1060ac80408f93 0xdba20ec1590839 0x564135436f82b2 0x9e0ac802684d7)) (q (w 0xd7a36cc1590db1 0x564198435f82b2 0x10ae0ac842a8663 0xbd21c7c159071d) (w 0x56434142f582b2 0x1a1e0ac86868d07 0x26e22b1c1590ac5 0x56423047cb82b2))))) (q (q (q (q (w 0x4460ac811088c3 0x7da1e1c1590785 0x5641de41f782b2 0xef60548b2a82b3) (w 0x15323f2cc630059 0x153639687790872 0x2ec6138973193d 0x237205dc7730ede)) (q (w 0x29439c477980ba 0xd441a98a548fd7 0x179467287388ffb 0x1a7433f86dd0b02) (w 0x2cc60785b90d46 0xd441a9834f069a 0xb361668adc8b73 0x158a2f2c23115d1))) (q (q (w 0xce426c821305ce 0x281c193469d854a 0x32b428c82e7099a 0x200e2a085750ac6) (w 0xd4e1a8835313f9 0xd3e1a8834f12d9 0x12e2405c4570e71 0x10341d188c10c7a)) (q (w 0x8bc19c8808881b 0xf5428c85790426 0x1acc37484e30ba6 0x10f435189530cfe) (w 0x204e1a8834d08a6 0x20661a8834d0eb1 0x2024411822f061d 0x17438b81410286)))) (q (q (q (w 0x1ac3bb88190262 0x1dda40cc08b103e 0x1dda3f5c06b0fd6 0xd3e1a7882980d6) (w 0x1b8c26987eb1935 0x1ff23f5c81906a6 0x16f433a882b1356 0x16e40a0881f17e6)) (q (w 0x202415e882d1052 0x15e41188717045e 0x20642d2889104e6 0xa1c3f587f303ae) (w 0x5041d188208283 0x16943f587f317da 0x15bc00f41419032 0x14ea00fc5a51122))) (q (q (w 0x15be1d1864f11c2 0x1aac1f1834f1042 0xd4c37186e10c2a 0x50400f87f30496) (w 0x50614388190b4a 0x5041a7c5590f81 0x22c40f4141904a 0x1ddc46d8759003e)) (q (w 0x1ac02e85791932 0xa1c1a8834d1186 0xa8c39c401f83ae 0x7e00f822f1012) (w 0x7c0ebc34f1049 0x16f4350401f8282 0x15e40d685310a46 0xd4e216822f0aee)))))))) (q (q (q (q (q (q (q (w 0x5f4189806b02e1 0x207a0e8c1ad03a2 0x5742de877716fa 0xf9441181d113b2) (w 0x1ce41a683d507d2 0xd4c117834b12e6 0xa8c415880909f6 0xa6c14387390552)) (q (w 0x15da00fc01f0282 0xf7c2a1839f1162 0x7e412834f003e 0x7c41385551049) (w 0x5061598738803f 0x74600f856d0fb5 0xd3e00f85c50fb5 0x20942ac806b0f81))) (q (q (w 0x148e1768b7886a7 0x207c41581411025 0x1ddc0a285c50b7e 0x1f6c005880906a6) (w 0x15544138823003e 0x50641285590f82 0xf940eb81b503a1 0x5044128555104e)) (q (w 0x2b24405843c8283 0x50441687fd0dc2 0xd441a6834f103e 0x1f6c2df81d11056) (w 0x2274093401f803e 0x74602888008283 0x342a0ebc2b30e95 0xd3658283a3078a)))) (q (q (q (w 0x3ee246825901f5 0xd3e1b284070cf5 0x4921a8c3a30b35 0x4ec3ba435394d6) (w 0xf162a287370e2a 0x23b2090c4990241 0x101e00f8497092a 0x265a21eca670a0d)) (q (w 0x20da2dcc129122e 0x90c479467b864a 0x49a121c8570876 0x1cbc4de46e19232) (w 0x1fc0934717902e 0x124c039872f90ae 0x15b42d28b091182 0x1eb40058817026e))) (q (q (w 0x1e1404780c310c6 0x1d8c07b880101de 0xb5239cc01f01ca 0x1dde29d81cb14ca) (w 0x39406183a30466 0x200412580ef0f0a 0x169439c87e901ee 0xd4c123862e8f83)) (q (w 0xbe441c80b31196 0x17443f87230116 0x20043c280c30966 0x1ce43f4876301ee) (w 0x124c43985591116 0x1f04119808f1182 0xaea123c0ef01ca 0x1acc26f83950116))))) (q (q (q (q (w 0x26c23edc857111a 0x124c12387db1196 0x1fa43e082331182 0x1e1404780c30e72) (w 0x25aa047c0e501de 0x23c0bd4247916a 0x1b2c29047398822 0x141427088568d97)) (q (w 0x50c12147c187aa 0x12d442b805d0e46 0xa1c035878508fe 0x1134198883c8287) (w 0x20e43a2813b153a 0x2cc20583fb0e46 0x103c41c806b0f0a 0x1acc3e083d28487))) (q (q (w 0x285c3ac888d06ce 0x124c23f81430466 0x103c41c83fb0486 0x102c02e806b0f0a) (w 0x2e7c3974143811e 0x124c25f84b30ec6 0x169468383a3097a 0x1440e888170c76)) (q (w 0x1ce443187ad0016 0x7c02e806b0f0a 0x7440a187e883a3 0x287c26a41439116) (w 0x29409e84ce83a3 0x50c0bd42438546 0x24a4291408f811e 0x10043a041439a92)))) (q (q (q (w 0x146028888a87a7 0x285a0d0c1a10779 0x52205c4d9111e 0x20e402583bd0a2e) (w 0x1b4c3b6801590fa 0x5223fc13b0202 0x13c41ee84690a0e 0x18c448a894d08fe)) (q (w 0x1d14174813b0252 0x222c02e87230222 0x5608080f30f0a 0x5600a856d0fd1) (w 0x11fe40082971505 0x2400280e30049 0x1d141518ce9005a 0x5a4391816b102e))) (q (q (w 0x542b687e905d2 0xcc2012c0f30f0a 0x12f62cb85d1089a 0x11ac44f887d0bf6) (w 0x18c417383950992 0x11fc08e89bd10fe 0xa8c0128801052e 0x1d1440b856d0fd2)) (q (w 0x212400a813102d6 0x560798785011e 0x16fc43e81f30e89 0xa5c2e28839002a) (w 0x23c42480f30f0a 0x2c40b80f900a2 0x13c2012c0f30f0a 0x444283876d07ba)))))) (q (q (q (q (q (w 0xed4369887c80a3 0x943f484c910fe 0x14441c84010e8a 0x3e60478849002a) (w 0x1414061809d03f5 0x23142788b1d07ba 0x13bc22681030d46 0x1c8c028883901f2)) (q (w 0x5404788490012 0x3cc3c282e90e8a 0x1e12028c0250fd2 0x27622688490e0a) (w 0x7d41a389b51999 0x23c0618297060a 0x2ab207cc0f30f0a 0x205c07c81570926))) (q (q (w 0xba4226809d027a 0x1fa402880f30f0a 0x212400a8745004a 0x276028841b011e) (w 0x14404e83ed1071 0x11fc2d281b880a3 0x33a4016808f0bc6 0x3cc3c287e90546)) (q (w 0x38c1888a4c813b 0x200414b8afe81c7 0x38c04e887e81f3 0x5a43918ce9005a) (w 0x5ac40b82a301f2 0xba402881310e8a 0x1e1400a80250fd2 0x99200ac08f01e6)))) (q (q (q (w 0x14542ad4025911a 0x62c4ea881680a3 0x168c2c088010b96 0x1b40ff805107b2) (w 0x13b434486e507ce 0x127c251844d06ee 0x40c221887f0926 0x10ec200857116c2)) (q (w 0x21244318009000a 0x18bc36e897d0ec6 0x223433a8631129a 0x23c00a8d15024a) (w 0x1600f80f30f0a 0x174183816f0f01 0x3cc0478ca31586 0x3e2028c873002a))) (q (q (w 0x1e142d280510f6e 0x1441c808f01e6 0x2762de887c80a3 0x146002883900a2) (w 0x38e1cc853d12e1 0x38c2f385f10139 0x1294496847b1002 0x1d8c424805110fe)) (q (w 0x18bc4b1897d0cd6 0x23c00a8d15024a 0x1441c80f30f0a 0x3cc00a82331116) (w 0x16079878505d2 0x4dc3c2831908f1 0x146200800b102e 0x27607983190f09))))) (q (q (q (q (w 0x113427681e909dd 0x494318894d0206 0x21240288493013a 0x4dc04787851a2a) (w 0x143f4800b102e 0x1fa46ae80f3002a 0x145c1de4005800a 0x21f404ec04b00a3)) (q (w 0x22c41c8873072a 0x267c318894d122a 0x1d14424800b0fd2 0x1c5c15189d481c7) (w 0x3454445856d0fd2 0x142b6411d902e 0x223433a811c826f 0x212409b87e9133e))) (q (q (w 0x1d8c11980e30e8a 0x54002808f0f0a 0x9b4203401581e6 0x1acc2e884df067a) (w 0x18c44468375113e 0x232c54f8a7d12ae 0x28c40a280e38166 0x21f43f48863102e)) (q (w 0x4fc15480e2823b 0xe5443e82bb0e8a 0x23c42488631072 0x5442b80f30f0a) (w 0x101a09bc56d0fd2 0x137c19e826d06fa 0x227c35985d10ba6 0x29f45488631111a)))) (q (q (q (w 0x22c09b4145824a 0x600f8000826f 0xd5a0f4c01f0d01 0x7c34441f5803e) (w 0x99600f879e83f7 0x5a14bc01f0c01 0x7c0194017803e 0xc6600f86f68067)) (q (w 0x33ca1abc01f0d9d 0x7c055437d803e 0x33600f80cc8157 0x1f21d9c01f0765) (w 0x7c06b407d803e 0x41e00f810681af 0xa0a03fc01f00fd 0x7c0f14283803e))) (q (q (w 0x7e00f848683c7 0x1fd2024c0490209 0x47c1b643b5823e 0xf6626d80fe86db) (w 0x6b2135c5bd04d5 0x47c17f43dd8b7e 0x106e3e5868285ff 0x266223fc5e30c99)) (q (w 0x10ec14a43b5876a 0x121e031888a852b 0x127e059894f1195 0x27aa251c4b5013d) (w 0x16944f544cf8b1a 0x141e1d2859b0a0b 0x2437a84cf0921 0x246a004c3a50a0e))))))) (q (q (q (q (q (q (w 0x7460e88a1707aa 0x1d6a004c03b0011 0x240c180091a0e 0xa5c132425984b2) (w 0x150c01e81dc84cb 0x7761528b1a807b 0x27221d2caf30d41 0x13b4213853116aa)) (q (w 0x12466818336884f 0x1d1415180a501f1 0xbdc0f285ec81f3 0x46e09f811a899f) (w 0x2a22283c61311d5 0x93c06984970afe 0x1874329829703ea 0x1e421280990c36))) (q (q (w 0x30405f83850026 0x23aa03cc26d027e 0xa3c03c861f111a 0x1bc433089bf0ba6) (w 0x117c052811b0a0e 0x1c840aa874280f3 0x15e40e282c68133 0x96208dc34b1486)) (q (w 0x7d668581558746 0x14fa08dc22f0235 0x282408d415b82b6 0x15543c283e91486) (w 0x236c005822d0f86 0x136c098806b10da 0x15643e1426d827e 0x9b402d82c7805a)))) (q (q (q (w 0xb42ac809909b6 0x15643a1826d84da 0x136c46d806b005a 0xc5c1898cca884b) (w 0xc861908784862f 0xd6c07284b9091d 0xb4c4938b6088bf 0x976031825c891f)) (q (w 0x14342c144b9802a 0xaa40528a908a0f 0x1362291c24b0a1b 0xb5229fca0b11e2) (w 0x198433788e31952 0xa6c0cc828a8ab7 0xb9c0e583450422 0x19843378a0b05aa))) (q (q (w 0xccc39a428b8496 0x1fc22b8c8051ab2 0x5ea2cdc80d01aa 0x44a2d1c40f01ca) (w 0x2792089c00b0592 0x1d2c06a824b0932 0xb9c182831b0e6a 0x1d2404589890593)) (q (w 0x4cc070873d0e5a 0x44c65282390016 0x236c1368c1504fe 0x8b40ad411389b6) (w 0x44c46d8557005a 0x1d12089c26d09b6 0xb2446d81131ae6 0x2c0998c150e5a))))) (q (q (q (q (w 0x1cf413f87490116 0x38613684db01c2 0x44e26d8279197d 0x38408981eb0849) (w 0x1cfa070c13104da 0x2f6c08c411380ae 0x18403387a68233 0x56e070813117b6)) (q (w 0x1d740a3805b0e39 0x56e070811302b6 0x11843b081470e41 0x8ec0df41eb8ab2) (w 0x2ba4232846706de 0x6fe1f289030be6 0x56c07081eb0225 0x1c6a0adcbd500b6))) (q (q (w 0x33e406180d50f76 0x1c4c17382110396 0x8a41a581bd060a 0x118404f41bd862e) (w 0x319a0f5c15b00ba 0x19242904211860a 0x1ca428481970702 0x1ba42c185cf0ba2)) (q (w 0x326c32e89410dba 0x217404585990496 0x35a442d88d50552 0x1fe4089818d035e) (w 0x2cfa0c6c22d0422 0x1b9c0058aa10f7a 0x1df411680a5031a 0x4c40f588db0682)))) (q (q (q (w 0x384089800b0266 0x3844e9411382b6 0x3861f68113005a 0x2b9a0c6c43d09dd) (w 0x6c5c441138226 0x8cc11f83f70f72 0x3841a0818d0226 0x236a00dc15b0262)) (q (w 0x56c00d809f08c2 0x1c540a387568037 0xfb41e240e18b56 0x19c00d81138796) (w 0x51e033801b10da 0x21b20adcca710a9 0x152089c01b0226 0x4c408c40558036))) (q (q (w 0x3fc027411980aa 0x46402a801b0262 0x15a027c01b12b6 0x15a02ac01b01c2) (w 0x6c3cd800f02a6 0x1840988bdb028e 0x44c02d804f00aa 0x6e02e802c801f)) (q (w 0x1f32027c2310059 0x734169405586ae 0x11041ba84e28227 0x41e254837d020e) (w 0x191208cc88d142d 0x4c0db81e30a22 0xef44b585d306fe 0x134c35986e90182)))))) (q (q (q (q (q (w 0x29d435189530c46 0x4e15480a90096 0x285a0a3c0731439 0x782012c02d004a) (w 0x1b020c6c49f0a2a 0x40c42641cd83f6 0x8a61b1880e83d7 0x198a119c3d51529)) (q (w 0x28b419e423985de 0x1dcc080807884f3 0x1f5c3ca87fb04de 0x1594287852084df) (w 0x125c0fd80330d92 0x10fc26f833d07fa 0x227c4a686b306ea 0x18c4446863714fa))) (q (q (w 0x1f5c3b8889901aa 0xaa415a87e30fbe 0x18dc21a87e683f7 0x1dc444c80d50c62) (w 0x9fe0fd87df0fae 0x18c40a2889f1a49 0x4a15ac89901aa 0x1f943c181ff139e)) (q (w 0x7ec13782b50efe 0x101a009c02904fe 0x349451e827506fe 0x2fc06084df067a) (w 0x254c31186b30dd2 0x2a44878a750d46 0x47608e8c9e817f 0x1bcc0818a3f109d)))) (q (q (q (w 0x25543fb41fb8d46 0x9d64ea877284df 0x1082137c26f1065 0x10042cc8017162e) (w 0x1acc4d589530932 0x77421f427f867a 0x77644f8915129a 0x201a164c9d50059)) (q (w 0x1b4218bc7f71152 0xc5c3fc4227844e 0x2c11286d08683 0xd8e5f6802c844b) (w 0x6c21bec8a51081 0x7740f541b1865e 0x7764a68835129a 0x9fc58382ef0f31))) (q (q (w 0xaea0f5c4530b32 0x18ba15dc4530b0a 0x2cc6bd432f8772 0x1fbc467880686ff) (w 0x2a0413a43b9909e 0x89e113891084eb 0x38a123c247119d 0xc7460543ed854a)) (q (w 0x196c4b5431d8b12 0xcd4110857c87fb 0x2e6c50b4221866e 0x1086177853e866f) (w 0x10d63ec85230e6d 0x51221ec0790e69 0x21bc6b0874b014a 0x2f441598662828b))))) (q (q (q (q (w 0x1cd2232c84d0e7a 0x1ec19e44678906 0x6cc30345158ff2 0xbf419c8add1a66) (w 0x167433f84d3113e 0x1af435b8261019e 0x145424c80e30a5e 0x1fec08287f900f6)) (q (w 0x1fba071c8050f2a 0x21bc149885d07da 0x120c3a541b3910a 0x98644283b9111a) (w 0x14645bb88a10b99 0x16642bb85730426 0x2ddc53b85cc8527 0x1c0c37f867f113e))) (q (q (w 0xbbc149853d0bd2 0x5a455642938b32 0x12c39b43b98992 0x12ec0fa43ed86ce) (w 0x15042d444bb8ca2 0x3ec472814e8a2b 0x12cc2688331091a 0x33207dc0090746)) (q (w 0x85c09381290162 0x1fbc1258ba4819b 0x1d220a7c4530472 0xcc61768217937a) (w 0x332259c08b0209 0x24f435e859d118a 0xbbc229896b168a 0x4c455683c4819b)))) (q (q (q (w 0x1596034804489a3 0x1fe440285a50d16 0xdb42a4847a8afb 0x40421e45498fee) (w 0x1a7433a89230a92 0x1fe42be87d704a2 0x1fdc3fd8795100a 0x169447e83a30732)) (q (w 0x15462008550887b 0x154442685651081 0xe6434585c5020a 0x15462d288fd0746) (w 0x2722065c49b0195 0x150428a835b079e 0x13322bec5a511fa 0x16944f8857d058a))) (q (q (w 0x1f843ef80cb0ea6 0xe644f881cb0d16 0x15442d288fd0746 0x21340658766858b) (w 0x19a433a869d063e 0x272218fc36d05aa 0x1454225835b079a 0x11f4050849307f6)) (q (w 0x184c355812515a6 0x2bd416a81050cde 0xe644f881cb01aa 0x23f435485410bd6) (w 0x200a1e6c24b0b4a 0xc7c1e6884d0416 0x10f42a882c50496 0x23f40e583990746))))))))) (q (q (q (q (q (q (q (q (w 0xb162d2868b13e2 0x244218fc63d069d 0x84c2ad434f858a 0x35446c81410c26) (w 0x1594552824b054a 0x19b437383611116 0x9721a7c2c5069e 0x224c2b3408f811e)) (q (w 0xa94047825d8aaa 0x19b44458565154a 0xb16162834f0dce 0x21321a7c5c50209) (w 0x201444282ef10e2 0xa6430a89ac887b 0x124c2f6820f0e06 0x1a40bf8259010e))) (q (q (w 0x241778b750536 0x17b2107c1cb0746 0x19a44b182d3172a 0x96228ac6750cee) (w 0x1be42f6849300d2 0x83c3f681b10cd2 0x72c28a8b7516ee 0xe8c29a853b0a7a)) (q (w 0x1564177802d087a 0x21ac43b8805110a 0x1ec13f41b18b4a 0x173a13fc795020a) (w 0x138435b889f15de 0x15742f383b30a7a 0x12645e0845d08b2 0xc641eb8222887b)))) (q (q (q (w 0x227c27085cf0a3e 0x10f438086ff1216 0x11642ac855d0426 0x1382111c4991782) (w 0x19f44b1890b0766 0x117411183390cee 0x2f0417d82fd08b2 0x9fc2e28251135e)) (q (w 0x1e543fd855d0932 0x1e5a111c7ff0b32 0x242d1827f80d2 0x196450a843e887b) (w 0x41403d80b307de 0x1d521f7c2510fae 0x1a421e89ef0d7e 0xe8c2b287d707de))) (q (q (w 0x156401682230fee 0x6c440387ff0b32 0x7cc3a54223858a 0x352c42785c5020a) (w 0x1fbc291874a87df 0xb140d88d4b07de 0x7ac23243ef8446 0x10f617785c5020a)) (q (w 0x64a22ec2ef10e1 0x2a0419386750a22 0x166442387df054a 0xfbc21e845d05de) (w 0x64e11182c50362 0x5ec1ae80c30a7d 0x1a40bf840f0b46 0x24152814f020a))))) (q (q (q (q (w 0xff431e8104829f 0x123445c84930b6e 0x1c0c30a82d30186 0x1fbc64282ef0bd2) (w 0x14f42b281cb029e 0xd0c1d185350a76 0x6c41118193167a 0x1c0a0a7c2c50b4a)) (q (w 0x64e17789e10492 0x72c4918a0d0a75 0x6c65bb898b0cea 0xd5a111c14f0c59) (w 0x17a42e781e50a3a 0x19e43348963113e 0x88c5ba86750cee 0xdf40c984a1093a))) (q (q (w 0x216c2cc855d1082 0x1fe4162885d05de 0x18d2111c14f10aa 0x72c28a8b75041e) (w 0xe8c29a853b0a7a 0x1564177802d0446 0x53c3fc885510ba 0xd820a7c2c50b4a)) (q (w 0x2457d420f88ba 0x83c111cb09069a 0xb142d28911130a 0x53e0a786e7029e) (w 0x53c34c85eb028d 0x9263368885041f 0x4a40518283024d 0x12d42138b648147)))) (q (q (q (w 0x16942e281051066 0xba464d428387ca 0xb1414187ee858b 0x201c08f888d1282) (w 0x14c42e281ac8507 0x32642bb863d0a4e 0x41422682130bfe 0x19d42418a8d0672)) (q (w 0x15743a582b30506 0x22343b441ad87ca 0xd740eb83350cea 0x21e42ac802d035a) (w 0x53c124811f041e 0x75e1c780fa835b 0x76400a806915f5 0x2a9200ac5a51116))) (q (q (w 0x7cc29181050b8a 0x52107c91101aa 0x25e4002401592f2 0x83c00a400595f6) (w 0x47c54781d706c2 0x53c0d689850b4a 0x261c6ab40158492 0x1740b741ad911a)) (q (w 0x19d45bb8213061e 0x1d2408f8767035a 0x3540d88d56835b 0x55625a81548363) (w 0x5dc2bf803508f9 0x258c01882d30bd2 0x28a107c66b12fa 0x87c10786770c5e)))))) (q (q (q (q (q (w 0x15dc0b4853d0e4e 0x3540d88213061e 0xabc0d68155109a 0xbbc3da886b0556) (w 0x90c3f6806907ca 0x350a051c02d0e92 0x355a0b4c675111a 0x55442680d50d2a)) (q (w 0x19d444681690ece 0x1fb403480a316ea 0x542d287490486 0x1564016814f100a) (w 0xe7408240a390ee 0x227c2f38a3d0926 0x5a633b867912c6 0x7d40828cc304dd))) (q (q (w 0x258c2f38493073a 0x173c37986eb118a 0xce41098c990a32 0x1cd4186853d02d2) (w 0xf942cc85e313f2 0xdac1c68ad482d3 0x82c257873111d2 0xe8c0fa84d50a76)) (q (w 0x47c0b441ad87ca 0x5a600a80a3029e 0x1cf450e84930325 0xf9414981ad089a) (w 0xacc3a18559005a 0x7a0c9c5a50536 0xd5c08081e501aa 0x173c1fb838102de)))) (q (q (q (w 0x19a44b1889f09da 0x107c27e83b709de 0x19d433b86790926 0x2dd44d78271089a) (w 0x136c08f81930472 0x7e17785990aba 0x5a2080c6fb0525 0x540a780a3003e)) (q (w 0x1a40318004803f 0x16445866d0566 0x1abc06a80c50959 0xe041ab81e903ca) (w 0x19a444f85cf0abe 0x19d433c84fd076e 0x2dd44d78271083e 0x244417780050472))) (q (q (w 0x5400f866d0b32 0x203a002c14f09b6 0xf343ec8565028e 0x1a2c1d185eb101a) (w 0x1fc42d288fd151e 0x2a14002881d1036 0x129c18c4015800a 0xd9c3ac8104803f)) (q (w 0x33dc579863d0fb2 0x1d5c1fd88f70b6e 0x166c062817b0746 0x1454287f10186) (w 0x51e51986e28147 0x173c01a82a702ed 0x25f444f82d5150e 0x53e31786310cd6))))) (q (q (q (q (w 0x138426f837b0765 0x5de1bd835682d3 0x160c284814f024d 0x279417982f7028e) (w 0x4142e287d90496 0x1fc4408849903d6 0x51e40a85590b32 0x124c33486f90bcd)) (q (w 0x1f6412589a905aa 0x14d40e5853d0aca 0x51c40683a30a76 0x16643f885a50146) (w 0x1564016881b002a 0x1d5a051c005102a 0x166c062864302aa 0x10041a740c58fe2))) (q (q (w 0x206c2cc86dd0b02 0x51c3178126828f 0x28c40780c5002a 0xd5a0a3c005150a) (w 0x179c56984cf075e 0x1cdc249837308b6 0x1d5c2268a1d0bfe 0x258c44f892d0b9a)) (q (w 0x18bc318866b12fa 0x142409383e50b32 0x206c00a87f1028e 0x203c06288150aaa) (w 0x10d40028a850146 0x203c062881b0fe2 0x51e0028a850146 0xd740a7c1cb086d)))) (q (q (q (w 0x7d40aa853b0926 0x51c40686430746 0x28c40783e5018a 0x542f18599150a) (w 0x169400287f11036 0x564f48532800b 0x171a051c19d11c5 0x12ca062c93b195a)) (q (w 0x30dc09241478166 0x1f5c34e8675111a 0x6b61ea81f48327 0x6c64b580850926) (w 0x119a0ebc7ab03ad 0x98c14641e587ca 0x28c30241e99686 0x7a405780ab00fa))) (q (q (w 0x2eca03ec0d3019e 0x1f5c18e88030456 0x22c406240a38ada 0x30c051836d0746) (w 0x150450c856d0326 0xb44888805000a 0x1f2051c7ff0ab2 0x198419a897f05fa)) (q (w 0x285c082407d8cfa 0x1fdc03e86130116 0x15b43eb87950ff6 0x9fa03ec8050ffe) (w 0x1f4004817b0822 0x1ffc2ac802d0186 0x232c44681e480fb 0x1f5c045810501c6))))))) (q (q (q (q (q (q (w 0x24442b6825100fa 0x140518807100a 0x232c45a81b08157 0x412057c08b020a) (w 0x22c1ae80c58816 0x2bc3fc864302aa 0x94403e80ab0fee 0x28c403856d0fae)) (q (w 0x1f600288051222 0x167c266859113e9 0x28e11581c3195a 0x1fb2055c31d18ba) (w 0x2be42680d50662 0x38e03985a70db5 0x12ec25b83870375 0x2ac3b380af0746))) (q (q (w 0x1504016856d1ab6 0x21dc442866d0ab2 0xb9c60b896a8157 0x2be44682010d66) (w 0x1fe24d807f15bd 0xc74401822b1aa9 0x64e06a836d13ba 0x1f8c3c8807f0ea5)) (q (w 0x6ee002808a80ff 0x34e20f2c23117f5 0x1f7c03f831d0146 0x29fa03fc2a50c6a) (w 0x28e2298a9507aa 0x28c3f08cdf0d39 0x15b42a0819300fe 0x41450c800500fa)))) (q (q (q (w 0x354057407f8376 0x211c42a89b311a2 0xb42ac85410fce 0x1403e856d00fe) (w 0x17dc1c9850a80ff 0x15042d380e30a9e 0x1fe002807f0147 0x2be46985551325)) (q (w 0x41415d81950239 0x2ac08f86e70116 0x1f406a8aa5000a 0x17ec23584bc81c7) (w 0x18c417380af113e 0x41405988cb0352 0xa9407180730116 0x1fc1b08aa501aa))) (q (q (w 0x1403e80ab0ada 0x352c0a2885c80ff 0x15b43f782a5109e 0x98425940af8156) (w 0x21fc2b680af1306 0x1f403f88790aaa 0xe1c1d2407f800a 0x22c2a084bb0ca2)) (q (w 0x1403f80af8746 0x6542b68aa481c7 0x4140eb86e7011e 0x47c071888b0116) (w 0x1403f807d0156 0x136416688ca81c7 0x134c2b687ef054a 0x6c435e867f118a))))) (q (q (q (q (w 0xd7420587ee823b 0x217432181550ada 0x21fc0458105023a 0x1fc07188790aaa) (w 0x1fe03e80050156 0x85a055c5591085 0xbbc42687ed01aa 0x1efc21c870881c7)) (q (w 0x102c3ef411d823e 0x38c0458105023a 0x1fc17780050ada 0x104410640e380fa) (w 0x41a08ec00902f6 0x14f40ef85ed0c1a 0x19d4359853916ee 0xa740e58963129a))) (q (q (w 0x18bc318888d0542 0x2cc46581a906a6 0x15b43f6808b020a 0xe8c016811d0186) (w 0x1ed443b885b0ab2 0x2842083c2ef10d6 0xb4a0a2c1250186 0x195c0ef800101a2)) (q (w 0x2b4058824d09ea 0x18545bb8031028a 0x6c435e867f118a 0x18d43f1879112be) (w 0xbbc15882a5055a 0x285c3f040018746 0x19f4446890b0362 0x4140008b750cea)))) (q (q (q (w 0x41c0ff856d0116 0x1403e807f01c6 0x193c061863e8003 0xc61f483e30e42) (w 0x7d424980cd1365 0x217c3d488550062 0x401685590746 0x1fc071810705de)) (q (w 0x15ca000c00500fa 0xdc42498c99098e 0x190c52081f50116 0x1fc03e83a307ca) (w 0x6000800501c6 0x15b4552808b0189 0x1fc17780010cda 0x1732000c00500fa))) (q (q (w 0xdd4287896b080e 0x29f444f86b3053e 0x18c444682b5153e 0x41446784530166) (w 0x142b687d90376 0x205440d87f11022 0xc6000859b101a 0x207401880a3101d)) (q (w 0x412018c001000a 0x15b43ec808b048e 0x1f640687f10932 0x1fe1f283ed0749) (w 0x113454f80510e6d 0xe6423d8493143a 0x25f448a894d00fe 0x1f64467862f0c62)))))) (q (q (q (q (q (w 0x203c045856d020a 0x206c3f8803100fa 0x42cd880d102a 0xc60008a85000a) (w 0xc4000800508e9 0x33aa002c9610003 0xf9c2f24031823e 0xb409883c50e8a)) (q (w 0x1f601885550ab2 0x1fe23d8b730bd9 0x4f408f807d0009 0x6c3ee40058002) (w 0x400288150ab2 0x1635a84e08003 0x27c46ba81f10ac5 0x12ac3b0407d8f8a))) (q (q (w 0x2c645a8144815b 0x137a062c11f0f0d 0x2c2066ca9d142a 0x2c61d181b108a6) (w 0xbc2068c0130e69 0x213439e884f0b32 0x41e2cc857081c7 0x7ea09ec3991565)) (q (w 0x115c1548c9b09a6 0xf820c9c0b30e7a 0x5ac18d84c9022e 0x1cf429180c306da) (w 0x2c42688410326 0xeb420f81cc822f 0x235c1bb84f9032e 0xdfc24f81e10412)))) (q (q (q (w 0x2cc08b80d50802 0x250c0c941958496 0x1af43a78ad88327 0x6a653f84e301aa) (w 0x1fba0ddcd3b0681 0x7363f087df112e 0x4c42e0838f0a05 0x8b446d41df801e)) (q (w 0x4aa0f4c1310696 0x113408186a3118a 0x4cc007802b0166 0x4c408841eb81aa) (w 0x1c4c09d873483e3 0x8061e1836c83f7 0x4aa0f8c1f1013d 0x55a095c6610c26))) (q (q (w 0x8fc249803f01aa 0x240c18784f1089a 0x2cc098811f07ca 0x2c099800f0056) (w 0x83611f830e8417 0x32920fdc13103f6 0xcb416182c109ce 0x1ba0f4c11f03d2)) (q (w 0x412107c79d027e 0x1a3424985a303a2 0x5ec034848d07f6 0x267445980090746) (w 0x47c00588550fce 0x23c1b042178186 0x23e06a82170aaa 0xe8c2d2824b0eed))))) (q (q (q (q (w 0x41405980b0842f 0x85c1ca866d0116 0x25e210fc00b154a 0x2a942de866d0a46) (w 0x19b429187450016 0x8ae0058aa50b7a 0x13e41d687cf0c71 0x78410488d70cd6)) (q (w 0x1004317844f08a2 0x41405988cb06fe 0x2a940ff824b0456 0x1b9c10f83610016) (w 0x143c45d41e1811e 0xdd402e889f0066 0x18c424b84950932 0x232c1238a9f14fa))) (q (q (w 0x22c08282bb0166 0xd840f083950cda 0x23c3738aa5043e 0x1b9c107888b0016) (w 0xe8c18f84488067 0x4143a7808f967a 0x786061800b0166 0x165424684290839)) (q (w 0x2cf404783a302f6 0xcc107c22f0016 0x7da10fc5a50186 0xf540d4422b8636) (w 0x4146b88455085a 0x38c3c985bd12e6 0x2c1b6873d0456 0x16940f08225045e)))) (q (q (q (w 0x38e019821f01aa 0x111a08ec0b10239 0x21343a3873d139e 0x22c082811d1166) (w 0x3540718147072a 0x347414540e38186 0x6a60718033045e 0x1520f0c5311185)) (q (w 0x1384267876707ae 0x394442844f08a2 0x1aec05780cd0926 0x2c4034872704b2) (w 0x1741d18063023a 0x22c08283950aba 0x15e40f083a480ab 0x2be1ea83670aee))) (q (q (w 0x41460f89f712a2 0x18bc335896300aa 0x232c44686b30166 0x6a41ca808b020a) (w 0x2c019822f01c6 0x230c0e5835280ab 0x1540fb8bd705ce 0x6a404581050166)) (q (w 0xcc117800b01c6 0x336061808e80ab 0x3340828439039d 0x2b14061811f0b4a) (w 0x33600589dd0e66 0xe544e684390239 0x30c4ee80cd0116 0x154019811f0016)))))))) (q (q (q (q (q (q (w 0x321417c8436819b 0x72c3a987ef0926 0x2d9407488fd04b2 0x2c04783a300d2) (w 0x10ec4fd408f8b7a 0x24043b28bc081c7 0x126464283c701d3 0x2c07187ed0fde)) (q (w 0x4741178166823b 0x154019808f0fbe 0x23e00585a5019a 0x47600582d90b29) (w 0x72c4b982e706a5 0x7342ca8b650f26 0x23c082811d018a 0x894019822f0b4a))) (q (q (w 0x23e066800b00aa 0x3144a880af14f9 0xe5404589cd12be 0x8bc02a80cd011e) (w 0x22ca02ac0330016 0x23e01685590686 0x29465940af8b4a 0x346a066c055005a)) (q (w 0x4ac31782910cd6 0x92c05780cd024a 0x742057c055005a 0x5ec24683fb0926) (w 0x224c19e40cd8746 0x4ae057808a823b 0x59e058839510ed 0x1d8443c831b1a51)))) (q (q (q (w 0x91c249849b0932 0x59c423839510ee 0x51c2ac812b020a 0x1540168033015e) (w 0x2c02a802d14e2 0x23c2d2820e80ab 0x1542d280c306fa 0x2c7c1c1408f8066)) (q (w 0x15400587e1045e 0x2154217808f0066 0xe438e403380aa 0x216c082805d02f6) (w 0x10bc1ca808b0e7e 0x15442a80c306fa 0x14454f40398066 0x245442d8c1b0e7e))) (q (q (w 0x2c3f088cb0c62 0x21541ca808b020a 0xce019803900aa 0xb1c08f805d11b5) (w 0xce019811f0073 0x30e2028c5410825 0x23e01980558016 0x1f5a057c0331221)) (q (w 0x4ae019800b028e 0x1ec05880d10fed 0xe540458805020a 0x1fe4005811f0256) (w 0xcc3fc8a450066 0x25cc3c9880480f7 0x17b42f382e70b32 0x14f440389ef01a3))))) (q (q (q (q (w 0xe8c29a88fd00d2 0xe642a4412b845e 0x1694019822b11fa 0x3420a3c0af00f6) (w 0x13841ea85770a7a 0x1fdc0a388070932 0x25f44b186b30256 0x16943fc862f111a)) (q (w 0x89c057822f00f6 0xcc3ff8559005a 0x132c04781290016 0xce01987f9023e) (w 0x239c582407b85d2 0x23e1d1853501f6 0x23c10e82810b29 0xcc08f800b0746))) (q (q (w 0x1ec552408f8b4a 0x1434336407b8016 0xcc230836c815f 0x3442de80ae81a3) (w 0x23c125803300ae 0x2bc03740579222 0x136c0ca811701aa 0x18e2037c24b0066)) (q (w 0xeb401a841f06ee 0x235c24f82d509fe 0x100433586dd0412 0x4941b0862f06fe) (w 0x15c082806f0402 0x7fc48880330496 0x2c552807b011e 0x311c43c40359116)))) (q (q (q (w 0x30c25c8cf90aaa 0x16340e5816b02f6 0x2c1429c85030872 0x75c3d58553071e) (w 0x244408f800b0746 0xcc01a808b044a 0x155404e874480af 0x5d4323869080df)) (q (w 0x641c281b70a26 0xaa402580c10ba6 0x1bc3a18b0f077a 0x227c3108915129a) (w 0xd8433688cf0c62 0x15c0628aa5020a 0x2c0ff808b072a 0x6644580351222))) (q (q (w 0x1b201ac52d0b15 0xe3c0b6838b169a 0x13540fa84b10e62 0x15e1f280090c86) (w 0x1be00c8033023e 0x16f429e8b8d1009 0x1cc4038bf10bbe 0x124c349862f12c6)) (q (w 0xcc1f2815908c2 0x152c6a5407b80aa 0x5ac1e18943100a 0x2c3eb803306da) (w 0x11b450e408f8fee 0x18c44028493129a 0x23c09281f308f2 0x1cd403d81050802)))))) (q (q (q (q (q (w 0x64019800b0d52 0x1bc3fb80550b4a 0x32140a788c280f7 0x8bc07182f91932) (w 0x1564039802d0fde 0x5643f387530926 0x10e417480d108c2 0x1ec005806f023e)) (q (w 0x412047c0330032 0x344426816b0326 0x3541b689dd0402 0xb204ec0330016) (w 0xb9c14d820512e6 0x282c16282d50522 0x24b43f740af8496 0x11840ac80730ea6))) (q (q (w 0x124c5b040c18016 0x3040108105143a 0x258c48a80af0fbe 0x18bc318866b12fa) (w 0x2c019808f024a 0x64037807b013a 0x1ee00c85a50d52 0x5ac1e1811b085d)) (q (w 0x2eda047c3e50016 0xe5464c88051afa 0x1564016822f0116 0x23c3498631113e) (w 0x1ffc3eb80550e6a 0x2ce202ac0330016 0x13c4423869f0926 0xf940b5808f1206)))) (q (q (q (w 0xdc4520409d85d2 0x304446180690a62 0x2c117830f1932 0x35ba057c033023e) (w 0x13c42f584eb192e 0x298a060c3e5143a 0x124c0398bf11596 0x156442387610182)) (q (w 0x22c04e80af005a 0x1ec01e805505d2 0x64037803307ca 0x1be03d808a80ab) (w 0x43c03780af085d 0xcc00580550fce 0x1f242ca40198032 0x15600781310016))) (q (q (w 0xbd424982e7091d 0x31642ca84ef0396 0xd8411280d503d6 0x169409880551116) (w 0x3c01581df1222 0x15601980190016 0xcc0ef820b03f5 0xe3a02ac0550032)) (q (w 0x1d2037c5030f56 0x2cc09881bd0276 0x2c099800f0056 0x139409e869e80eb) (w 0x13403a80830926 0xac059811f1496 0x1740058133001e 0x7c404f81310066))))) (q (q (w 0x121c112805d072a 0x47c488888b06c2 0x4c4007806f00aa 0xfa026c0330032) (w 0x8fc24983991566 0xc3c0fd84f10d3e 0x1bc02683e51206 0x2cc0988033023e)) (w 0x64099800f0056 0x198016 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136352328269855),(1,117660295028871),(2,1873550777474744352),(3,98967590600839),(4,1794187),(5,1581239),(6,9150566945894354174049),(7,1761313),(9,167636615128448164002112410101709976683610310810214422),(10,9335169526510873026674),(11,2332729673507802052770283804442656),(12,12953534495),(13,1187886),(15,20771641865699894035115444214281109538),(16,14564114486),(18,463015871227637802397853810719),(19,1085495068646383831),(20,14362787926),(21,14362001441),(22,1425454),(23,69287875487295499042946359508211023889),(24,56079455363103),(26,9003078576544293470322),(27,1135039062660849834),(28,123155905781791),(30,16174915770),(31,981871589849776161),(32,9187564039927309664456),(33,8892344074953620176926),(34,100614307520609),(35,940929337986776363627123548186),(36,963874235381686358),(37,12618117929805699014681),(39,132503030603822),(40,139104395731089),(41,936857585822449803),(43,1085491219952836766),(44,123149664657432),(57,16980386013),(59,123154966519841),(60,164713282907300581937537245383196120678425),(62,1139543212044009646),(63,940939008212741659945257631770),(64,139104395567159),(66,12987052816778589241376),(67,14698078355),(69,1761394),(70,134702389682331),(71,1085491218207711335),(73,1013431425616298014),(74,136905372827849),(75,103367400738063147178860569),(76,79171683098657),(77,7121258451406152687760),(81,1139547061341659250),(83,1139547061341593814),(85,65892286903110273748820000),(86,702630268192432221),(88,66193153172863779785138198),(91,968376734960574611),(92,981871590654828571),(93,75263897281646633958195230),(94,79172421034033),(95,164715609056293214608402239853931062886425),(100,15168282794),(101,29319808766378283138105373),(102,66194370657972646159056927),(107,14942272559708702466054),(109,8265006123571576201249),(110,770202957992124550),(112,864776900026048537),(115,1022419930287661190),(116,328064272886914192097276801103970362392608),(121,1966239),(124,4868318102952823195203302232162335),(127,123151812403233),(128,40047557459937898337490874703765004320),(129,12618090910408166268950),(130,14362820694),(131,41209840707040255341293321013225250848),(135,123707273224246),(136,123709554950301),(137,34714165490186653896648644401968018193376327450641),(138,557139514502165181710097055882),(140,1860034478551072799),(142,871584749322428171594718994464),(144,37783211994024354503131168),(145,29319845686869884500394006),(149,517269245297566331555018916282241374756922),(153,12214255649),(154,1008893188419747873),(155,1080944732324888602),(156,436899197002965021),(160,2398328957551801262106),(161,29318849468124207614500886),(162,5801311425435917693062990772035606),(164,123155772473377),(165,1121502422705283248),(166,1020135437826175646525613670425),(170,123709756252294),(171,34760011924706101771321366),(172,1085491220020125900),(173,1008911880251293729),(180,63145469517484062153555043572781842464),(185,8265136746105329164432),(187,33853944740284237334806572),(188,203417369329699),(189,14698561690),(190,810744701695393960),(191,94018043199622),(192,98416089710726),(193,124804368777350),(194,14905419600110310195234),(195,95117554827398),(196,99515601338502),(197,139102583791803),(198,1282433060372415482014186588631965640765464602),(199,129757540212782),(200,139104932602043),(203,23757373539),(207,1393961290185014667518567250128259823287083025),(208,93696215596118192817561625),(210,9150593972439249518625),(213,12885426223),(214,14765744209),(216,12987494182736882229280),(217,23021416385294900060731287759221440807959687061530),(218,1139543210835959923),(220,1135039062660833455),(221,343041848662283136967695006181274136346646),(223,1085491219684401312),(224,869298094256513184),(225,139104395853993),(227,1116995523670524024),(231,66194370657973198062354454),(233,74962256122560483270328464),(234,309521583664748076135027572765),(235,9335065931624077541534),(236,15168037003),(238,69955653855569445169670854628402978838),(241,14315123814493904920648),(242,132506990272657),(243,1121502422638174368),(244,75263897281646625569366040),(246,1139513520800653469),(249,299616249482075199291347124249),(250,14765744336),(251,1139543209829433519),(252,66196584740194986375766131),(262,1085491218207735953),(264,869297544232296605),(266,2271889873847502041422045460684834),(267,66192931640780517244395546),(269,299615645461891771489036132384),(272,6490985149463174689204974150713376),(273,138554573078747),(274,12953444525),(276,74961665822243225328312384),(277,1139543209829327005),(281,596758430023418982762189094944),(283,626471413245774496235523522732),(286,136905372278929),(288,626472622171486023923079970931),(289,37783174906860529969782809),(295,11289920815357093109778),(297,950359589014364275),(299,102816485367922),(301,136351992635512),(302,614085963796068061510030000160),(303,842266599142613106),(306,247613398103517339262421909510),(308,1139540460647653546),(309,16711950553),(310,6509830169),(312,37783211994006760236449824),(313,8892398124745010569386),(314,53172669644304109768924427813529059358),(315,132506721984657),(316,309514329630174497402702463008),(322,1067470773391261867),(330,8701708382994866796750318896341024),(331,1751918947952836614),(347,123709622509771),(350,1139543212044017839),(351,111610229211183),(356,11806758416042317692960),(360,94905288935630121780789279),(364,139104932995265),(365,6899906538516784431238),(372,123698749366295),(378,1121502422705201312),(383,1013409975407730711),(385,103366643810350),(391,132506252083360),(394,1139535513248047272),(395,41875103893066900871162440650368221206),(396,299613227610234533879222730786),(398,1139543209023873138),(400,8855301933377975492641),(401,4442323119933164259420824033566753),(402,123152148144215),(407,3200501320853966764643850474150350518963355670),(409,299616551934913580619228512281),(411,3209985700643714891807),(413,10671497262),(414,12987070831177367224352),(417,124259512303790),(424,120410952908914),(426,1017924578943811722),(430,1135012671697158205),(431,136905372647629),(432,16107913306),(433,124258371461166),(434,14228750536),(438,981886983817388059),(439,1085495068377948360),(440,128107467563142),(451,132506990485703),(455,14698619084),(456,132503030833198),(458,2039922),(459,103366643761299),(461,5821678020403071053908916688052250),(462,1117025213840326871),(464,1017933926671949939),(468,626459019985033346628990541982),(472,1121528813467541680),(474,554663031141388825649828298783),(476,139103321694353),(478,11437526309087280939033),(480,1008906378531954727),(481,136904298733725),(482,105563720646689),(484,136355616891085),(485,105563720744993),(489,309519769833269774274917711901),(492,6510092321),(493,5756041752418271895585),(494,1121493075983941800),(505,1139534415279677585),(506,2535600816705977789725482202652727),(508,986399381619105906),(510,309521583812322030925807845408),(514,14020088509750865256508),(516,120410819158130),(518,1085487921149223026),(520,120410684416114),(522,981870487519322139),(523,121510196109427),(525,1121528813467205789),(526,1121528812595151024),(528,309521584070432314625576140826),(529,1117010367546597430),(530,9664471073),(533,1121528813467689120),(534,1121528812326477993),(535,1425511),(540,117659959279639),(546,1085473625149415595),(548,138553163702426),(559,8080633286467691716755),(560,123709488111773),(561,132504104607790),(564,136904298930385),(567,124259512230063),(568,16443531378),(569,2066283055127843823638),(572,27808651527870649867649046),(575,940900322070005173692329197628),(576,8892141388779454971934),(577,1020135437826175645975857856537),(578,1139543211977171160),(580,106114751733806),(581,869297544567799922),(583,284754017687187867269845041178),(584,284745856294081232413839851546),(593,8302030249094074728481),(605,139104395944136),(608,102816283836462),(610,103367400765086945107173401),(611,71635385522569407101362208),(616,1013430875323613217),(617,3547447),(618,14698545350),(620,11806461178467179749408),(622,1121528812326428718),(635,1859799),(637,139104932995276),(639,1666451723256750181),(640,139103322218696),(642,1138803),(643,111829918476949987696984103),(646,36572035410388216220696601),(650,794823701362885652542287994922),(656,13282160193960348811304),(660,1085497267266912457),(661,106394622720071898432667680),(663,36574286124867380379582496),(674,86871082803233),(675,459402899811090463),(677,37783396492986990186651673),(678,4340886313112570411958777657163806),(679,132506252378321),(688,1116979575516766238),(689,139104395690160),(691,36574175444400737622622240),(692,37783101264017565484982304),(694,1499250),(695,94909015754472937713262642),(701,842273747645841542),(710,15235440754),(711,1013412731167154326),(713,6899902026121064046707),(714,136353804632179),(719,16174973137),(720,819754099772031030),(721,120410952933523),(722,1859699),(725,85771571175457),(726,136904298930380),(727,1085495067035623600),(728,1414224295265525810),(729,702640711069343769),(730,1135026963334570077),(732,19647110851797799735123990),(733,9187564030580252598417),(737,9335169523761758806131),(746,1139543210433405103),(748,284754017687187866718277197846),(750,80273610948655),(757,139104395927756),(759,9335174032310597853400),(769,176473763995674),(772,9335169523759611019379),(773,1116979573369020446),(775,309521584070576447955929595929),(776,3481903),(777,3514655),(778,3547451),(779,37782916774058281973399612),(780,3481873),(786,1080943082922844193),(787,616564265563687257995042103411),(788,3514653),(789,3547421),(794,9150593972441799458873),(796,3689727158897085054986),(800,14430060714),(805,6936818044912748806259),(808,139104395944145),(810,3219763),(815,2066283061724913590294),(818,11879669806),(819,3350841),(820,3383611),(821,3416379),(824,1711498158918041660),(825,711649014735487006),(829,123159664443481),(831,3547457),(833,1121528813467697312),(834,3318087),(835,1121520016233693344),(837,76473708761177622731669619),(838,80273610948710),(839,990912328974811250),(841,86446239720617418101612566),(843,1013416029702013078),(845,292764215570325529),(846,96723400707105666021908512),(847,119311374614730),(848,117661704470728),(850,194065950040090),(851,2842911),(852,16175087821),(853,3514715),(856,1017933922107998342),(860,1135039057291722886),(861,1116972981198831736),(866,6899902032168378056819),(869,15053047625036465766440),(870,16712040618),(872,100067370721453),(873,1121520017105748125),(874,11585118278274758623261),(875,37783211994004011390222378),(876,1085466478256726191),(878,3416435),(879,1013430876934512799),(880,37782916774041236187373594),(883,16107962464),(886,2040035),(887,123709890978001),(890,8080637785666051260531),(894,117659959222418),(902,1121520016233332893),(903,65893357062023359596052636),(908,292764215704543257),(911,98967590625448),(914,777502511240898437642916806682),(925,12550758446),(928,37782326473739374294351901),(935,981884780364947479),(936,819708464468779062),(943,467997858884264306003884032134),(951,8265010643666361106462),(956,1008902534402154529),(966,123709890822301),(967,8154433776309922652310),(969,9187347845152077373612),(977,103366643630126),(979,1008886590141939808),(983,12482723887),(984,1139543211977146528),(985,225331384312115152915699851293),(988,1013428127618662560),(991,136352328237113),(995,1085473625619161248),(996,139104932864160),(998,14020088505352482938909),(1000,14697947217),(1001,1134975279509528599),(1002,37782916774043986778521632),(1010,11678236702),(1025,626470504152995246118808248352),(1055,9298167939323516395550),(1074,58034269161203918065491990),(1078,123158188507169),(1080,309519770017737200168606105631),(1091,925712),(1092,1105966),(1094,3383583),(1097,136354475065433),(1098,7084369466306188484638),(1099,2535585955985303265378411156332566),(1101,123617277192009961460531234),(1103,3449209),(1105,106390084357094681826557981),(1109,309521583664748077784295014425),(1110,74962256262168772110057502),(1111,36574286124865180886564896),(1112,129755929518255),(1113,981886980193509403),(1115,9150670551779554951328),(1116,76170591763467142023053466),(1118,36574286084320138245832736),(1119,123159664599129),(1120,14765744338),(1121,1049438780548047018),(1122,3547423),(1123,66527299117113),(1124,9799082014),(1125,10551929453568162258970),(1127,86441553801713007995387935),(1138,16443465941),(1146,123157584338977),(1150,139104396001482),(1151,2398346971950310744086),(1153,132506252411040),(1156,9298010295746184970396),(1157,3514721),(1158,2892097),(1159,12618009843414642122777),(1160,16107651130),(1162,3449143),(1167,309521584070549411513952870417),(1169,3383643),(1170,29319845736440270149992480),(1172,2580767),(1173,707150362641645626),(1174,940939013525403965817992208413),(1183,14363001037),(1184,3383607),(1185,139104395993248),(1186,4464548965583463874585),(1187,19647073926779507122053142),(1190,3449175),(1193,3383639),(1194,309521584070549423609117614102),(1196,16912449649),(1197,123158188392481),(1201,3416445),(1204,1139516821147631770),(1205,12987052816778924843040),(1209,1085473625686343855),(1210,34758831188952601950732314),(1214,3416411),(1218,16913399932),(1222,981847947531182163),(1223,623987672086631186031477907488),(1227,2398328957551801262102),(1229,1117025214578163880),(1232,711654509876879385),(1234,1135030266030686301),(1235,11806208971939372072977),(1237,3383667),(1239,37783211921949166198521888),(1241,7651246166),(1242,102816753819802),(1243,981890277923299383),(1245,1008911880251637793),(1247,13872496542762679066649),(1248,132506722066608),(1249,9298275992726473170974),(1250,824246153520504977),(1251,8053899350),(1252,1117025214578426056),(1257,15033172015),(1260,76171218835662161023672476),(1261,846779545021571226),(1267,1121528811319795872),(1269,1851531),(1270,16107405340),(1271,542278794823679445675146977338),(1272,139104396001450),(1273,1116979574979878942),(1274,139104597450972),(1279,1715922041670549530),(1282,986406529451647123),(1284,75264524538501884481355806),(1285,11585073225236054728730),(1288,542278793642921171429886263318),(1291,1288077325875019807),(1294,132506252443864),(1296,1693481561116835896),(1297,9150449851754554531870),(1303,1085481872359006368),(1304,9150666030035837517881),(1309,102816485294234),(1312,132506252296390),(1313,106115020226720),(1319,9298172442926029996188),(1321,139104395854000),(1323,103366643605651),(1325,128106058031264),(1326,29319808829440772280672285),(1332,36573585072016539659739153),(1336,12214255663),(1337,1085497268139204777),(1344,96718677800160054364004384),(1346,16107700288),(1347,12765709902292852490266),(1349,711654509541597217),(1351,16980394189),(1353,12618009843415447429145),(1354,596758433233301074223644999712),(1355,11437445235497895346198),(1356,11745247262),(1362,16107618358),(1363,120960977551387),(1365,13872496536165005320217),(1367,12215115830),(1368,1013410532143898771),(1372,968380033428332691),(1373,1085473625619013777),(1376,1085491220019667089),(1379,1085481872358973600),(1384,11807033199941621514272),(1386,1049453075944235176),(1388,238046415151126),(1393,36573843362462369485094944),(1396,1085491219214500000),(1397,123709354016928),(1398,869297544366366874),(1401,132504708784326),(1408,1139544860908806301),(1409,76473450412175103421169808),(1415,117655865180249),(1416,12618117929806504124441),(1417,1468229559589068806),(1423,1008859096780365847),(1426,12765709898993713274909),(1430,1558357077675171922),(1435,98416425255046),(1443,37783396492986988307603485),(1444,1139516821147566234),(1447,132504104607847),(1454,68312352435422230622732334),(1455,131951999377438),(1456,12765664863547799822362),(1458,15168397482),(1459,1139543211977023648),(1461,1139544862318362829),(1462,1121528813467656352),(1466,11806479192865622130720),(1467,11806479192865622065184),(1472,11437499272096421175334),(1473,7084346957107501006992),(1474,76169411027718040785748122),(1488,12987070831177165439005),(1489,132506319282349),(1491,623989789920938291659305222299),(1492,711622073411887134),(1495,12013920402),(1500,810742502202261534),(1503,864790096045736000),(1504,36574286124867380446691360),(1505,986399381686542483),(1508,101716571013289),(1511,8264857502583775559738),(1514,1302574),(1515,139104396050608),(1516,6826115059173484216479),(1524,869297544567840928),(1528,1135028616763613340),(1533,132506990280849),(1535,8892141388778314014750),(1541,139104597450940),(1542,1085482419967213724),(1544,8892393589807892381852),(1545,9298140884736309698590),(1550,6936818045460759527558),(1551,136354475982937),(1566,114852565094406981922816029),(1570,64684246675850311099629600),(1571,837755300987322429),(1572,824246703410618515),(1575,7121168378859754864656),(1580,1135039062660710570),(1583,846818694760842776950768074774),(1585,10603585566),(1586,1085491769037635761),(1588,8043492070650799120522),(1597,124806650757288),(1604,12987016787981905428497),(1605,7121285483450149871763),(1607,1139543209292456105),(1608,66800641758581733673123996),(1609,120410886242504),(1612,132506722246832),(1614,10604126238),(1615,16107421726),(1616,8375664084311025746090),(1618,98967590600728),(1625,385048),(1628,16643981359),(1631,85771571437601),(1634,56078784258071),(1635,247723820646129687),(1639,98967590600806),(1641,66527299051575),(1642,1116992771199459367),(1653,86868264230945),(1659,9150449852302700060736),(1662,1013413282802032797),(1664,12765664862997775466522),(1667,14765744275),(1669,14698545287),(1670,106115422740637),(1672,792356585258722879859044245536),(1683,8043744286519219970071),(1687,8264983604474263158880),(1688,132503030800430),(1690,6973711525362110013470),(1693,963872581348958266),(1701,9298140900131283918875),(1702,8338914715200107380897),(1704,1085468127255675049),(1711,9150598488137800417440),(1713,9298275991627162722397),(1714,1135024762163830873),(1719,16912449583),(1723,864791189852258327),(1727,1966127),(1730,963856088674541596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546772 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17420885a506a9 0x241d1817b1192 0x3bc043812e8067 0x1340338182809b) (w 0x245ea81ff0686 0x1be08e884680ab 0x302c11b8a5b0629 0x1d6035807d08e2)) (q (w 0x14a203dc019193d 0x20e32884bb0a82 0x27602a8019193e 0xca433985a30b29) (w 0x290c1a480690f26 0xd0c112822f0696 0x2400c800b0b4a 0x117c2cf409f80f6))) (q (q (w 0x2a641948ac70822 0x8bc521834902fa 0x1ec04f87e5044a 0x15404e80190746) (w 0x290c647817c813b 0x1a2c04fc22f0696 0x1f92057c5a505b2 0x6403d8081013e)) (q (w 0x1e24307872c813f 0xd2414d879305ce 0xb4112822f0696 0x327c3c587830ab2) (w 0x14f453940c18032 0x2ee417381c507fa 0x290c1a481050f12 0x8bc04583950696)))) (q (q (q (w 0x327c06087e5044a 0x27404f878b107e 0x1204fc0190efa 0x3cc04f400587aa) (w 0x20405780748183 0x1a3203ac09f0182 0x5da057c0611572 0x13843e683bb03de)) (q (w 0x242c37c810909be 0x19bc33483ff0c52 0x311c20a86d50e82 0x211c24c87ff0ec2) (w 0x2be03380ae8183 0x2bc082867b002d 0x1ffc3d4824b0182 0x2be42388550932))) (q (q (w 0x16c3a1819f0e41 0xb4c0e5807e818b 0x211c3ff8c47082a 0x26cc062887681a3) (w 0x215442380af072a 0x1ac016855910f2 0x27c04e80f30aba 0x1ac217407580ea)) (q (w 0x1f9c00c8771013b 0x1d603a809f8016 0xd2a057c45902d1 0x316005822f17b2) (w 0x1cf2071c06b0685 0x361422a8d6507a6 0x3cc03d40fb8b6a 0x45e0cb85868213))))) (q (q (q (q (w 0xe8c054812d1421 0x126c01780048237 0x1d3405c82e714a6 0xb411581f7045e) (w 0x1442ac877b0e16 0x1dcc08487830106 0x6b441f40058032 0xaa407488af0926)) (q (w 0x1e2c3c489c30ac2 0x11540e740518e5a 0x153408284390ef6 0x42c50483d50b7a) (w 0x1443c989730626 0x1400580750e5a 0xb41128109045e 0x5c400c87830ab2))) (q (q (w 0x1564016805d00ea 0x2a62028c0190f06 0x4141d18a1101ca 0x174009877a80bb) (w 0xb4005872d0872 0x114c00c87830ab2 0x7144ec4013820a 0xff429e85751336)) (q (w 0x4c3a684ab05f2 0x22c1ca81050f12 0x1564016822f00a2 0x1e2c3b981090f06) (w 0x1f2002c019000a 0x2aac43b401380d6 0x1ac01685590e86 0x2f5c35b8519113e)))) (q (q (q (w 0x307c249833f09be 0x11c427b89f51816 0x42416c80130b4a 0x224a009c075000a) (w 0x12ac0834051813a 0x1764038755100a 0x2d9403480ef02fd 0x1a600484490686)) (q (w 0xaa42e985111701 0x134c3a58879110a 0x1ae35b889f0d7a 0x1574035809d0181) (w 0x1694034805d0496 0x1742da84de80bb 0x1442ca85a500d2 0x57400981090016))) (q (q (w 0x243a028c075000a 0x754359850f12a6 0x20143ff82a91146 0x17640387350eaa) (w 0x44a034c09d10f1 0x22e417c85590186 0xe8c383872b0e86 0x1af430a862b0236)) (q (w 0x1ae26f86b512c6 0x258c035809d01a1 0x1acc35a86151246 0x5842ae84df0d7a) (w 0x1a401e815d00ba 0x1440458105183e 0x1d408480050026 0x2304204859e807b)))))) (q (q (q (q (q (w 0xf424989a503ea 0x1d4002815d0212 0x1cf201ec0510026 0x34ea028c72b125a) (w 0x38c07d405d8b7a 0x17412585bd020a 0x4c03a800502ba 0xf202ec5a5007a)) (q (w 0x89409540698b7a 0xc5c35a802d12c6 0x1ffc0548ba10ab2 0x169440387350eaa) (w 0x1d2c262884e80d7 0x2a454b890e80fb 0x248c03e80c100a2 0x1984337870112a6))) (q (q (w 0x16d426f82950d66 0x414035824b01c6 0x4242ae805d00d2 0x4c03a800502ba) (w 0x1601e83950b4a 0x215400c809d0ef9 0x2e0428385ce8027 0x4a01ec24b0b32)) (q (w 0x2d3c5294005800a 0x4e00c878307ca 0x2d9c2f583eb1391 0x150400981650f62) (w 0x14600281090027 0x13c449f808f09ad 0x1761f281bf15d6 0x32644f986eb1441)))) (q (q (q (w 0x15641178105005e 0x129417c87e50116 0x1d3405c82a9168e 0x1740b58c4f0e5a) (w 0x1426d80570ef6 0x1e2c3c187730212 0x1a600c80510f12 0x19c667809b0d19)) (q (w 0x24fc11d805d09ae 0x28bc0308aeb09e2 0x1541f281bf061e 0x45202ac165041a) (w 0x19436f80dd0862 0xfc42a789090f1a 0x17c574834b0692 0x83411780c5044a))) (q (q (w 0x1a202fc42f02ca 0x144084800500aa 0x10ac527809280a3 0xf72032c41b0d06) (w 0x16f460883b1050a 0x1564016822f085a 0x1940b5878307ca 0x1a1a032c01905b2)) (q (w 0x2db4034c3e506be 0x144032c06502ca 0xb2028c0050212 0x7fc036406b834e) (w 0x18e031802c80db 0xb203ac1ff06a9 0x1204016407d97d2 0x24e5e4802c811f))))) (q (q (q (q (w 0xb2060cca10059 0x7fc34540c59162 0x38e0ff834281bb 0x1d7a072cd510059) (w 0xb6c01640e983fe 0x3ee0ff8b8281df 0xb2082c8c30059 0xaf401641078f8e)) (q (w 0x4560ec802c8227 0x14a08dc5d50059 0x2ebc016405383fe 0x47e36c802c823b) (w 0x902095c1ff1605 0x6e4016413d83fe 0x53e0ff81d2828f 0xb20aec1b50059))) (q (q (w 0x96c016416184e6 0x5a60e3802c82cf 0xb20b6c46f0059 0x2ec01641718b76) (w 0x5d63bc802c8177 0xb20bbc6d10059 0x894016417d84ea 0x656108802c8327)) (q (w 0xb20cbc1e90059 0x3c015402d83ca 0x156400d84248057 0x643be80050f06) (w 0x26604c8854833f 0x16c04c809d033d 0x4ba002c19f000a 0x26600781310dfa)))) (q (q (q (w 0x2aba002c005013d 0x4c03d409f8016 0x4c402e407b800a 0x1443c1807b00ae) (w 0x14608480050032 0x424002801300a9 0x14084806500a2 0x843d8805e8027)) (q (w 0x1400c877102ca 0x42400580130fce 0x140008c9e800b 0xbac06b81848027) (w 0xb5413381a3033a 0x19a40478b81059e 0x1d3433a88031282 0x1dec4dd80cb0d3a))) (q (q (w 0x1dfc3b58083005a 0x92c2a087750efa 0x23f429b83990396 0x1e243b985a501ba) (w 0x140008a230f06 0x660098541050e 0x26ec18e8bff17f5 0x15043ba877d1516)) (q (w 0xc74047880280a3 0x126c176802e80ab 0x1c2c02a874d0172 0x1a7433b8559005a) (w 0x1dcc041877b00a2 0x150400287750efa 0x1e0c3c480130032 0x1b5a00cc0050002))))))) (q (q (q (q (q (q (w 0x14ec29a81cb0a7a 0xfd4015402d8746 0xbbc3bd883f135e 0x16944e1802d0f16) (w 0x1dcc3c582ef0496 0xa1c51180190eea 0xbe00280010f12 0x242c04581b10051)) (q (w 0x288c3c48b750cfa 0x1400087750ee6 0xcc685832280a3 0x14454589bb07d2) (w 0x43ba877d0012 0x25143964033800a 0x1e243be8033107e 0x1dd43b9878b05de))) (q (q (w 0xbc00280010f0a 0xa1c3c180190aaa 0x2a1200cc0050002 0x3cc00c402f800a) (w 0x1461ec86e68067 0xcc2d280dd17a9 0x2f5400c40558032 0x114c119808480af)) (q (w 0x17e00281aa80bb 0x1744e9406580ae 0x154143808b0052 0x242c15280570a82) (w 0xcc032869d0cfa 0x1da02ac0571972 0x19402a801900b6 0x146028802e80ab)))) (q (q (q (w 0x211a03dc09d0031 0x166401e802d080a 0x11a016c5a50496 0x1a3c3b080c30926) (w 0x1bc1d1840d06a2 0x9e442340478052 0xb402384530362 0x258c44f890b0ab2)) (q (w 0x19f44a086691356 0xbbc33a86770cf2 0x15c6b787af1502 0xa940198055050e) (w 0x1444571402d80ca 0x1cfc45f8033877a 0x227c01e808b0052 0x19d433c89411356))) (q (q (w 0x215442e8a8105de 0x194152802d0ff2 0x192016c055050e 0x1da023c02d01fe) (w 0x21542ac880f0676 0x64002802d008e 0x6403d88768033 0x1cc2e18a1c8033)) (q (w 0x1e0c5af85410146 0x1cb44f98032805b 0x227c01e808b0052 0x19d433c89411356) (w 0xb43c582ef1502 0x1dd43c187730032 0xa1c00280011446 0xc3c0278544805b))))) (q (q (q (q (w 0x1dd464e87850067 0x400c802d0262 0x43c18559000a 0xf65ea802d800a) (w 0x35fc56083e50255 0x64002803d00e6 0x19c454a4047805a 0x444278844d0926)) (q (w 0x135a02ac3e502be 0x13c457583c9071e 0x105202bc3e51206 0x1ffc2d2842101c6) (w 0x1960028559102a 0x38c2c6812d02f5 0x211c25280d080df 0x1d8402b806500de))) (q (q (w 0x19a4491896300aa 0xbbc54086750cee 0x1ffc40a8879054a 0x11c079803d0ab2) (w 0x660168019000a 0xf2023c05f0079 0x54c390403d8ab2 0xf402d80558e86)) (q (w 0x6600c802d008e 0x400c8bd50f11 0x6443b8559000a 0x85c25f8aa68033) (w 0xcbc092402d8746 0xb44598847131a 0x16f401480b30ec2 0x3e201ec2870032)))) (q (q (q (w 0xf42aa8763005a 0x244412580b30286 0xa1c00c85bd0052 0xb41ca8018805b) (w 0x21b401786e7193e 0x1dd2016cbd5000a 0xb201ec005142e 0x3541cd402d9afe)) (q (w 0x75c64f8361119e 0xa4488802d00e6 0x642de8bd5050e 0x11c09887c8808f) (w 0x641ca802d0032 0x15a4248402d9afe 0x15541b088b30932 0x25640028a8505de))) (q (q (w 0x2a1464f822301f2 0x169401680050dce 0x1446bf8bd51222 0x15541688878808f) (w 0x49431780f90cd6 0xd8406a824b005a 0xb41118c9f05d2 0x244401780470b4a)) (q (w 0x1b4c268402d97aa 0x6402380050796 0xb65ea802d0262 0x57c08884690e19) (w 0xe546bf802c805f 0x30c066402d8032 0x2a3c27d40479196 0x1960528ad880a3)))))) (q (q (q (q (q (w 0xf7c1cf80c50aed 0x16f400c406f8a86 0x138444489ee80e7 0x19942d7407787aa) (w 0x137426a8c9315aa 0x2d9444686b300ee 0x14440383a3008e 0xa1c0148019005a)) (q (w 0x169402887f90376 0x1ffc2ac8019005a 0x1cc14380290166 0x19ac39240778ee6) (w 0x11c066862f0186 0x11e40e878b10ba 0x19d414d8b750079 0x19bc33485e10c26))) (q (q (w 0x2394649856f0ad6 0xe3c143802906b6 0xe8c29a801900de 0x5b420e403d805a) (w 0x2d940e58047007a 0x92c2d28051000a 0xa400c806f00ee 0xf6016828700e6)) (q (w 0x213c6a584010319 0x11e125878b10f2 0x1ee40788971019 0xb42042c2430e79) (w 0x1ec04288cf1252 0xa1c014824b0166 0xe6429e8616810b 0x18e204ec53b0a6e)))) (q (q (q (w 0xcf427083ab08a2 0x364355890b08ee 0x72c167848f0cde 0x1dec1778401013a) (w 0x1dfc3ba877d1826 0x16940288419010a 0x21614380290496 0x1ee3ba80b300f5)) (q (w 0x1f5433a8119107d 0x84c29e807b16ee 0x2141b2841d012a 0x144002803d008e) (w 0xb403780770b4a 0xa1c03980290032 0x1ce1c88176807b 0x1564071898f1029))) (q (q (w 0x1440028077007a 0xf600c802d0b4a 0x16c4366407797aa 0x185c356853d0c2a) (w 0x263403a839908ee 0x16942e489c700c2 0x1440a82ef108e 0x211c12584990ffe)) (q (w 0x38c3ff885510f2 0x14401e80770ab2 0xe5400c802d0b4a 0x6c4ad403d8032) (w 0x9b402c881480eb 0xf400280750ab2 0x1401e807513a6 0x16602d895a807b))))) (q (q (q (q (w 0x13740208d4d0761 0x1061f2806f0d0e 0x19428b86a30885 0x1cd41d88213128e) (w 0x100423c836d0f1a 0x1fc43b987f70166 0xa424980050ffe 0x1762032c2870b7a)) (q (w 0x1de3ba880d0166 0x19bc05986130d25 0x2e45f88a0b0086 0x25426383b08087) (w 0x11c17780430f1a 0x16f4014806500ee 0x1a1c09884fb050e 0x16b450e849307ca))) (q (q (w 0xf42d2804100de 0x2f540028019005a 0x2052020c019072a 0x1ebc6b785590156) (w 0x640168051000a 0x10e02085a501c6 0x11e098800f00d1 0x1244151820312e9)) (q (w 0x156440a84150e86 0x10c017835d0f5e 0x142d2805101c6 0xb401e80470082) (w 0x6600c83950032 0xb634e890d00b9 0x4f201ec3a30de9 0x1061f2894302c6)))) (q (q (q (w 0x10e00280011385 0x1761ac836f16d5 0x13e1fb804f15d1 0x4a032c89b0d95) (w 0x64552401397aa 0x1dc2df801280ef 0x1de0b784f28027 0xa6c649856b0bc1)) (q (w 0x10745ba835b11ca 0x72c332853d0a2a 0x16f41d18b650a6a 0x1fbc17788710fbe) (w 0x1dc4000806f09f6 0x143ec87d70026 0x6401085a50fc2 0x143b88001072a))) (q (q (w 0x16b403b407b8032 0x6c03d83e5021e 0x143b8800100de 0x1be5ea80190026) (w 0x1e2403788890089 0x57203bc0050002 0x182c4d7407b87ca 0x10c17781010926)) (q (w 0x1df41f2807b0f16 0x1e243ba877300ee 0x10e00980050002 0x2f5402185bf00dd) (w 0x1df2021c06f0ada 0x1dd401988f5008a 0x4c0988bd50f12 0x400c80430266)))))))) (q (q (q (q (q (q (q (w 0x11c03a4033800a 0x10c0198013000a 0x4a019cd7f0027 0x6002800118c6) (w 0x10e009801914e1 0x26ba023c05f0025 0x16640808493118e 0x15b4020887905de)) (q (w 0x21dc022885507ca 0x4c00285590ffe 0x11c00080430066 0x1d9a023c00100ce) (w 0x5440d286bb138a 0x17e26d8cf7008a 0x19c3d380b501b5 0x15c62482be80df))) (q (q (w 0xf9448189430d3e 0x184033805f00de 0xcc00980050002 0x11c099800f0262) (w 0xee41e540018032 0xd7c27d4005878a 0x42df80428027 0x6631288168003)) (q (w 0xce2d580e10e6d 0x1e9a021c04f0789 0xb2c0004047808a 0x4045818a809f) (w 0xd8c444818280bf 0x403183a307f2 0x28c4012883880df 0xcb43f4808b0f0a)))) (q (q (q (w 0x169403740758002 0x1be00083a306c6 0x203bc13f032d 0x954000407b8322) (w 0x25612b8000810b 0x2051c3010001 0xc2400040ab8616 0x3160ed80008173)) (q (w 0x2065c73b0001 0x3ac00040d181ee 0x35e07a800081ab 0x206cc0f10001) (w 0x3b400040db81be 0x37e182800081bb 0x2070c2dd0001 0xb8c00040e385c2))) (q (q (w 0x3b616f800081d7 0x2078c3110001 0x13c12740f585ca 0x3e6183800081ef) (w 0x24aa07fc2d70001 0xfe40004101809e 0x44612f80008213 0x208cc3970001)) (q (w 0x1f4000412b9692 0x4b64ed800080fb 0x209fc04f179d 0x26d400040b7816e) (w 0x54652b80008287 0x20a9cc8b0001 0x1dbc000415d9786 0x306060800082c7))))) (q (q (q (q (w 0x20b6cd2f0001 0x324400041779a6a 0x3a60748000830b 0x2077c0ef0001) (w 0x39c000418d983a 0x64667e800081cf 0x20cbcb850001 0x1c3c000419d9a1a)) (q (w 0x68e3258000833f 0x20d2cb5d0001 0x130400041a78f46 0x6b613480008353) (w 0x20d8caed0001 0x63c0004107820e 0x44e0898000831f 0x20dac3030001))) (q (q (w 0xb24000411b8236 0x6e62c98000836f 0x20ddc6c50001 0xea400041bd9746) (w 0x71e5808000838b 0x20e6cabb0001 0x25a400041cf8916 0x51e0a3800083a3)) (q (w 0x2001c0030001 0x59c000418b8316 0x74e0f3800082cf 0x20ebca3b0001) (w 0x5a400041d983f2 0x76e0f6800082d3 0x2ea0efc58f0001 0x15ec00040bb809e)))) (q (q (q (w 0x796502800083c3 0x2027c04f00f1 0x940004079832a 0x962e280028003) (w 0x2efc2d082a50281 0x34c42318213011e 0x11e02386ba811f 0x1c641da85670e89)) (q (w 0x8411488ad0f7e 0x26ec2ca844b089a 0x9141e882530112 0x4ac00d82e701e2) (w 0x6a429d81d70376 0x16940658167034e 0x862d2814700de 0x602044c075102d))) (q (q (w 0x44608880f51112 0x840a0c0630196 0x68c0e2807c8043 0x180c0db407d81f2) (w 0x327c5528a85054a 0x30c0a3853b00fa 0x8406585a502d2 0x1acc644888680fb)) (q (w 0x16d40b18127111a 0x1ae407381b5026e 0x316463d88890912 0x1bc0e7805f0326) (w 0x97403a41378186 0x5a45528a85054a 0x18c065807d026e 0x30c09340758042)))))) (q (q (q (q (q (w 0x56c2aa832080fb 0x4dc0c58146826f 0x26ea09bc00f0b4a 0x59e02f815b8036) (w 0x222400d80e70269 0x1d409b8167028e 0x13dc0a340218042 0x8601086e680eb)) (q (w 0x23fc3d980bd0ec5 0xd8454280b30802 0x3c400d8c9f154a 0x14ec1cc80e305ce) (w 0x340205ec5a50196 0x2a941b08a170d4e 0x2f40618c9f0052 0x1694065853b0732))) (q (q (w 0xe542de818b0052 0x51a05ec06f0042 0xe5405e81358b4a 0x1dc43640bd8042) (w 0x5d405d877480ef 0x1b9c01080bd00ee 0xe5403d81348043 0x31ec1e781c280ef)) (q (w 0x27c42a0811b035a 0x118c4e0407b8196 0x173c254801e8177 0xbec4b1889f0bce) (w 0x9c433b867905fa 0x20342cc82a5036e 0x1f7c3d08847109e 0xfec1e8844a803f)))) (q (q (q (w 0x4a205ec39908ee 0x6dc33a888d0fa6 0x2f208dc81d054a 0x231449181290142) (w 0x114c38186f90052 0x126409085e7089a 0x46c3f740bd8b32 0x58405d801f017a)) (q (w 0x169429b853b0a7a 0x32c0b4807300f6 0x349c1ea8122803f 0x1e404585790b6a) (w 0x2f60658463020a 0x19d4446874f0251 0x2f440682a5036e 0x30c039807b0fbe))) (q (q (w 0x2f606580630222 0xa41ea80b30245 0x1e404585790b6a 0x46e0658463020a) (w 0x1acc19e81b31039 0xa42298a17111a 0x1cc03d811b0116 0x2f403181110186)) (q (w 0x840658169003e 0x1a944b5411b80de 0x1fbc24c808b0052 0x44406180bd0236) (w 0x1cc03d8063003e 0x32c0b4806f0042 0x1dd433f817c803f 0x179c05d87031446))))) (q (q (q (q (w 0x270c29d853d02c2 0x32c0b485a50a6e 0x1cc03d878b0ee2 0x118c0b181b4817b) (w 0xe6432080288237 0x248c4858a8712d6 0x1dd40be86750cfa 0x444061811b1446)) (q (w 0x1dec609878b017a 0x32c0b4801f0ee2 0x84039807b00c6 0x26dc000401f80de) (w 0xda414b4001901a 0x114424c81e310f2 0x110c23b80cf01a6 0x1004680810302f2))) (q (q (w 0x1b744a684ff0002 0x285c317863112fa 0x14ec1cc85bd0166 0x2492000c0cb0dda) (w 0x1fbc20084990ea2 0x16f401483950fbe 0x32c376853b0732 0x10045d48924817b)) (q (w 0x2f4000877b1826 0xa40b083990176 0x1bb42de86cd0a76 0x1ec065801f072a) (w 0x6037802100e6 0x173c250849d0631 0xbec4b1889f0bce 0x9c433b867905fa)))) (q (q (q (w 0x2ec31a880f036e 0x166429d853d02c2 0x1e9442a85a50a6e 0x2104039807b10ba) (w 0x1b8200fc0cb02d2 0x15d417389a50a7a 0x118c0da810500f2 0x2c7c09440798196)) (q (w 0x203c0db8675111a 0x44406180790c6a 0x1f840658063003e 0x7e039807b10ba) (w 0x12741bb836904c9 0x110c06780d30942 0x2534680847718be 0x1004317863112fa))) (q (q (w 0xa41cc80b3142e 0xe5437685bd0a76 0x1e94420885d003e 0x1f843be885510a2) (w 0x1cc03d80cb0002 0x56a000c06f0042 0x840008131020e 0x38408c811c8003)) (q (w 0x940228168803f 0x100441840218196 0x21744d285c5013a 0x38417386e70226) (w 0x45407781e102da 0x16940658001004a 0x4010806f1082 0x42df80010ada))))))) (q (q (q (q (q (q (w 0xa940db400197aa 0x13b415b85948043 0x41464c40258bea 0x940a3811f00f3) (w 0x14ec0c781d7079e 0x169406581a9034e 0x69204ec1410002 0xf3c01284ed0992)) (q (w 0x14ec0a38595056e 0x112a012c5a5031e 0x105c08683d118d2 0x16543dc8027073a) (w 0x63c01283e502c2 0x1694000853b0192 0x1bc065809d00c6 0x2a940108a84804b))) (q (q (w 0x1efc22b85d28043 0x88440a851b0e6e 0x17c0b482e70036 0x9404580290196) (w 0x223433a8631113e 0x23426481c6804f 0x23608c80e101fa 0x1dd428d89f315c5)) (q (w 0x9c03e8783112a 0x224014808d05ce 0x274000805f0116 0x5a40378063004a) (w 0x1d421c40278196 0x27b2031c0270252 0x8403f80df094a 0xb9c0658361130a)))) (q (q (q (w 0x22344be89630cea 0x27406180630c5e 0x9c065816900de 0x7e64f80cb003e) (w 0x2e4010c16f00ad 0x118c047809501c2 0x1cc03d801b00f2 0x40658169003e)) (q (w 0x7e012809d0186 0x12013c0250281 0xf12002c00f0316 0x7c098801b020e) (w 0x31ec244834a80c7 0x32c0c981cf0182 0xf2c44480e680eb 0x14031814700ea))) (q (q (w 0x9400f81310002 0x4c40214005804e 0x1dc2318078803f 0x9600280cb0002) (w 0x9e1e785f509d9 0x9c0464043834e 0x51c1d385ad0086 0x32c29d80c9031e)) (q (w 0x1bc2d28001000a 0x176c2eb805c804f 0xfdc0b740438b5a 0x5ba02ec4ed038e) (w 0x132428084e902e2 0x10c3d885ef00ba 0x9c0128001000a 0x1e40eb811e804b))))) (q (q (q (q (w 0x67a021c0cb0352 0x10cc2f0818504fa 0x2e9c0b08a1d0986 0x3240c7826b0086) (w 0xf9426e80cb0a76 0x1bc2d28001000a 0xe54012802700e6 0xa62002cbd5000a)) (q (w 0x31a40cf806b0126 0x32c07080f10156 0x1240f98ca4804b 0x30c05c810102ee) (w 0x7c2e2801b0042 0x7f4012814701ca 0x5a40f080ef01c2 0x16942df818f022a))) (q (q (w 0x2224005806f0ada 0x606580050002 0x16068803b0d19 0x31ea000cbd50001) (w 0x6e4f88541035a 0x1d0a00fcd7f0001 0x11142b140218d36 0x2152012c12b01f2)) (q (w 0x1e0c3b088470272 0xf542ac808307ca 0x1c7c30481c301e2 0x16940de89f10a82) (w 0x16940288001003e 0xb9c61e4027803e 0x258c0d880ed0ec2 0x4a432f862f048a)))) (q (q (q (w 0x334c43c8847198e 0x10e05284728077 0x21dc01d8cd30e86 0x29c400085590892) (w 0x318c2ca80270002 0xe04032403b8002 0x1ba426c85cf0ba2 0x4a2024c2a50cea)) (q (w 0x1664024888d198a 0x15643d4885f10f2 0x333c0d7855d0002 0x42ac8877102a) (w 0x7c2d281bd004e 0x29c40008c630076 0x1564000403b8002 0xf5401180708093))) (q (q (w 0x8e11d85790392 0xa6c01185471029 0x24543908525051a 0x4a431986190c62) (w 0x2054161802280a3 0x18640288289132e 0x80c66381290c66 0x8f439085250332)) (q (w 0x12ac2f640238002 0x14f43b082e710aa 0x29cc0d880ed1932 0x72c07540518476) (w 0x219410c82e7040e 0xa441228051102a 0x18cc4b189150c22 0x3314094862f0c62)))))) (q (q (q (q (q (w 0x149411e87210046 0x40248879199e 0x7c01d81bd004e 0x29c40008c630b4a) (w 0xc440a40238002 0x9c4f38594804f 0x16940de8049199e 0x8c0078131003e)) (q (w 0x1d0a011c00118c6 0xaa402740318a1a 0x1d8423088550e86 0x11244238031018e) (w 0x3b412288770b2a 0x25a018c85f0f52 0x1a1433382b91626 0x40c08b86c10d86))) (q (q (w 0x66c01e8847131a 0x1b7448a894d0522 0x285c059862f0c62 0x17242de89c7188a) (w 0x442ac87830062 0x21413d81811816 0x38c07680c5048a 0x99c000832d0146)) (q (w 0x1e0a008c01f0046 0x8600888150042 0x80c3a182a30085 0x20543c180210002) (w 0x4600085590022 0x29c2010c0a30295 0xd1a008c0010022 0x9a018c0a30286)))) (q (q (q (w 0x318c013c0010ab2 0x4409880310002 0x319468540118046 0x2152011c0050746) (w 0x2d843b084990786 0x8c423898d164a 0x1654317802112fa 0x30c2d2843b1196)) (q (w 0x342c6068a428043 0x8e06a80050046 0x258c24c80af0679 0xc644686b30c5e) (w 0x2fc42f3853d1391 0x5640b583e50926 0x18bc4b1803110aa 0x16f443c885f0aba))) (q (q (w 0x33140924031908e 0x224c5e040318062 0x215414d803b8932 0x211c01881bf068e) (w 0x271c2de85990046 0x21e435480210052 0x4406185a50f06 0x29c400085590146)) (q (w 0x2b42f640218002 0x42c29e885512c6 0x29cc64c862f05ce 0xb0c2928127068a) (w 0x8e11d80c313ce 0x3540028c0d1a15 0x8ec06183490062 0x1e0c43c802310ee))))) (q (q (q (q (w 0x11fc25289fe8063 0x1d8429e8399108e 0x37c29b853b16ca 0x166401882e701fe) (w 0x21e4011859510ee 0x30c3f38783199e 0x8435481bd0022 0x8600085590b4a)) (q (w 0x35fa011c0370345 0xa3a010c0010042 0x294151869b0406 0x49c31889150e86) (w 0x30c0008021102a 0x318c00085590022 0x860008a710002 0x1e3c0a8801d057d))) (q (q (w 0x17ac1b28595070e 0x17e41df843309f6 0x150447e80ff0bfa 0xc62d2800113e2) (w 0x8400880011afe 0x1aec3e884e08043 0x2600480b11ac6 0x8201ec5bf0041)) (q (w 0x3a40cb40438b8a 0x21c0aa848502ba 0x41d18005071e 0x254c58840058016) (w 0x144c687430906 0x784346885507ca 0x27ac41b86a9008a 0x2c2d28877102a)))) (q (q (q (w 0x7c0008559007a 0xe01080430006 0xc002cc630001 0x42010c0270007) (w 0x128c01f81570186 0x13c4059844d0926 0x4cc1f28903041a 0x7c010800b0072)) (q (w 0x318c001802b0262 0x5fc0dd40038002 0x4ba008c0030372 0x341c0ae805b02e6) (w 0x4f2010c0870746 0x13dc02d88fd079e 0xa942cc803a804f 0x205442a887710f2))) (q (q (w 0x8401388470fce 0x7c00180110b7a 0x1652015c0010ab2 0xc9400b40398026) (w 0xe443c84990077 0x8442387a910aa 0x156400f80030022 0xae01580290002)) (q (w 0x11c010800d10a9 0x156400185bf00c2 0xc033802b0002 0x37406c868c801b) (w 0x156400680670006 0xc02c80030002 0x2140128d7e801b 0xe8c0f2402183a2))))))))) (q (q (q (q (q (q (w 0x1d0c2cc8332804b 0x215443c88771126 0x944d28559013e 0x440ce85bd0042) (w 0x19c006800b0002 0x177400040218006 0x19c00180dd01b2 0xe82010c0030042)) (q (w 0x62c1d188b90b4a 0x1ea401d88548057 0xac4d28559108e 0x84014818b0002) (w 0xc006819d0016 0x211c3d480168057 0x215400580290cf6 0x36c0c589a50ab2))) (q (q (w 0x4010802b01ae 0x54a00bc00d0006 0x52406f809b0382 0x2cdc098800b0132) (w 0x4bc00e806100b6 0x5c098800d0006 0x3641ed813e801b 0x3403380dd01b6)) (q (w 0x3d2006c003002e 0x21e200bc1e102fe 0x1c840138219123e 0x21dc40a88470ec2) (w 0x942de85591afe 0x86001805b0002 0x13540a183710c4d 0x1bbc09781970b2a)))) (q (q (q (w 0x341c043809103b2 0x34001817b0746 0x4c09e40258022 0x9e00683e50002) (w 0x19d435089231659 0xa8c4d384a517e2 0x1c843a18879143a 0x20544238761131a)) (q (w 0xa4000826b0fce 0xae013800d07ca 0x35dc40689551035 0xe63df8737103a) (w 0x9c012802b0b29 0x4010855901e6 0x86008800300b6 0x19e4481844d03b9))) (q (q (w 0xa401c8d1101e6 0x43c05b82e70142 0x76c0ef802f02aa 0x44010815f0322) (w 0xc006805b0002 0x960208d7e8043 0x2ac405a80e9032e 0x14140f0818d002e)) (q (w 0xc00080210b7e 0x5e0018067001a 0x59400080691afd 0x3ca010c003001a) (w 0x293c0108d5f07ca 0x4b405b80f9009a 0x5940058011033a 0x340018697003a))))) (q (q (q (q (w 0x8602d80028023 0xbc3a185b31029 0x5c2ac8021001a 0x9e00080030022) (w 0x15ca00cc5570031 0xe241c98af30a62 0x641f289031abe 0x18459b80f5004e)) (q (w 0x74007800d0002 0x4400b8131025e 0x382007c0210006 0x61c0bf81890656) (w 0x37406d80d90302 0x35fa008c003001e 0x9400085bd0026 0x4e001800d0002))) (q (q (w 0x3e401887c9029d 0x4c005816500b6 0x34001800f0002 0x16fc2ac802a8027) (w 0x16c01980010b7a 0xc00780db01ae 0x3fc17a4017803e 0x2c37680228033)) (q (w 0x340b2801903a6 0x1a200cc003001e 0x5c0b28019037e 0x5e0098003001a) (w 0x4c00180670021 0x21fc2a587e88023 0x155c43e88490e8a 0x3fc01b84f70052)))) (q (q (q (w 0x59400b8001029e 0x2c06b801300b6 0x340088003001e 0x5c0df88b68033) (w 0x440098165149e 0x3c06d80d7001a 0x22c001c0190006 0x266c1f980fa801b)) (q (w 0x5405380810036 0x3e00180010a82 0x2008c0030729 0x2942dc40138356) (w 0x42ac87e70e86 0x15b400880130f7e 0x33aa002c0050006 0x4c00280010ab2))) (q (q (w 0x1c9c10c8946800b 0x684295401599aa 0x19f41ea89411216 0x5434e8a950cea) (w 0x5601485410152 0x543a4802d0e7d 0x3c2a08029183e 0x14000808b00b6)) (q (w 0xc2b680110f7e 0x3e0008d7f0026 0xf541f28a690fc1 0x16c2a08711152a) (w 0x22c211821b0fd2 0x3c39987e70fda 0x443df80050002 0x3e00980030ada)))))) (q (q (q (q (q (w 0x42403381830d61 0x200ac0030746 0x85456840179972 0x1af41bc859d0cfe) (w 0x22ac19e80bf0a5e 0x1ea443c88470932 0x6622b80030002 0x22f452085970069)) (q (w 0x80c122836707f6 0xef4146804b087e 0x2a540a6894112a6 0x156400c885507ca) (w 0x157400080a908ae 0x18400a8029003e 0x3c00b8005001a 0x15b400887bf0026))) (q (q (w 0x29c40008cb30006 0x3e001856d0002 0x402d855900a9 0x16002800f0026) (w 0x3e002800300bd 0x4e66a80b10781 0x35444686b30011 0xe8c08480cd028a)) (q (w 0xaa419b40098006 0x4c004873f10b6 0x10e4014800f0002 0x4460f80050016) (w 0xaa452e804e8013 0x1ea443b8855108e 0x242ac874310be 0x40068029183e)))) (q (q (q (w 0x26002800b0022 0x8d429881cf000d 0x32642b9806d0476 0x1464520805304ee) (w 0x1bcc22085d306ce 0x22c01480010d46 0x2b641f2800b0006 0x21dc58782a91afe)) (q (w 0xbfc00880010e86 0x2c00180090116 0x46318049000a 0x14005800114e2) (w 0x1c0308014800f 0x3dc32a86c68013 0x66c2ce83790a42 0x26fc0ea8403051a))) (q (q (w 0x2a4c48782a9077a 0x134c4a9889f0152 0x21dc3b08879108e 0x1af435986b70e86) (w 0x269426f85590aae 0xa460f89d30012 0x4008800d0316 0xc003819d0016)) (q (w 0x15c6bf4003800a 0x5940c5819d0002 0x26008800d000a 0x2001c0070006) (w 0x14005800314e2 0x1244d087428007 0x7346bf40078006 0x1e0c3a1813b0e42))))) (q (w 0xc00080070092 0x2e02d8007800a 0x40058cbf13a5 0x140018007033a) (w 0x70012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h59 h61 h71 h76 h95 h97 h103 h111 h115 h117 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546772 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4061,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u55 Z1133 55),Z2076,Z3317⟩,⟨⟨(R u65 Z434 65),Z4165,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1329 82),Z2309,Z3620⟩,⟨Z671,Z1527,(R u98 (R u82 Z2577 82) 98),Z3878⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),(R (R Z2933 u59 59) u61 61),Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4083,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1202,(R u34 Z2131 34),Z3434⟩,⟨Z512,Z1399,Z2337,Z3722⟩,⟨(R (R Z745 u7 7) u31 31),Z1547,Z2670,(R Z3912 u115 115)⟩,⟨Z935,(R u117 Z1886 117),Z2990,Z3997⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4124,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1229,(R (R Z2195 u47 47) u59 59),Z3495⟩,⟨Z590,Z1433,Z2367,Z3773⟩,⟨Z785,Z1649,(R u117 Z2781 117),(R Z3933 u76 76)⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),(R u127 (R u123 Z3056 123) 127),Z4020⟩⟩,⟨⟨⟨(R u103 (R u71 Z341 71) 103),(R Z4142 u115 115),(R u103 (R u71 Z341 71) 103),(R u103 (R u71 Z341 71) 103)⟩,Z1282,Z2250,Z3578⟩,⟨Z648,(R (R Z1497 u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3840⟩,⟨Z811,(R u98 Z1740 98),(R u55 Z2862 55),(R Z3955 u115 115)⟩,⟨(R u18 Z1081 18),(R u103 Z2042 103),(R Z3123 u128 128),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4065,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1156,Z2096,Z3325⟩,⟨(R u65 Z446 65),Z1343,(R Z2324 u111 111),Z3639⟩,⟨Z695,Z1532,(R u55 Z2595 55),Z3896⟩,⟨(R u82 Z903 82),(R u98 Z1827 98),(R u123 Z2940 123),Z3979⟩⟩,⟨⟨⟨Z160,Z4097,Z160,Z160⟩,Z1213,(R u98 Z2148 98),Z3456⟩,⟨Z522,Z1404,Z2343,Z3737⟩,⟨(R (R (R Z749 u7 7) u31 31) u47 47),Z1551,(R Z2695 u115 115),Z3917⟩,⟨Z960,(R u117 Z1898 117),Z2998,(R Z4005 u115 115)⟩⟩,⟨⟨⟨Z261,Z4129,Z261,Z261⟩,Z1247,(R u123 Z2210 123),Z3512⟩,⟨Z625,(R Z1445 u76 76),Z2371,Z3799⟩,⟨Z789,(R (R Z1656 u95 95) u128 128),(R u117 Z2788 117),(R Z3938 u76 76)⟩,⟨Z1021,(R u98 Z1948 98),Z3071,Z4026⟩⟩,⟨⟨⟨(R u103 (R u71 Z345 71) 103),Z4148,(R u103 (R u71 Z345 71) 103),(R u103 (R u71 Z345 71) 103)⟩,(R u18 Z1293 18),Z2257,Z3589⟩,⟨Z653,Z1501,Z2476,Z3858⟩,⟨Z818,Z1766,(R u55 Z2869 55),Z3960⟩,⟨(R u18 Z1089 18),(R u103 Z2047 103),(R (R Z3199 u61 61) u64 64),Z4046⟩⟩⟩,⟨⟨⟨⟨Z88,Z4071,Z88,Z88⟩,(R (R Z1177 u95 95) u119 119),Z2109,Z3335⟩,⟨(R u65 Z452 65),(R (R Z1367 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3651⟩,⟨Z717,Z1536,(R u55 Z2601 55),Z3901⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),(R u123 Z2952 123),Z3983⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4115,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1218,(R u98 Z2158 98),Z3463⟩,⟨Z530,Z1412,Z2357,Z3756⟩,⟨Z777,(R Z1627 u31 31),(R u117 Z2736 117),(R Z3922 u76 76)⟩,⟨(R u18 Z981 18),(R u34 Z1912 34),Z3010,Z4011⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4133,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1262,Z2228,Z3546⟩,⟨Z632,(R (R Z1470 u31 31) u61 61),Z2377,Z3817⟩,⟨Z793,(R u34 (R u1 Z1668 1) 34),Z2795,Z3943⟩,⟨(R u117 Z1053 117),(R u103 (R u71 Z1997 71) 103),(R (R Z3094 u59 59) u64 64),Z4031⟩⟩,⟨⟨⟨(R Z378 u7 7),Z4152,(R Z378 u7 7),(R Z378 u7 7)⟩,(R u18 Z1303 18),(R Z2273 u76 76),Z3596⟩,⟨Z658,Z1506,(R (R Z2485 u111 111) u128 128),Z3863⟩,⟨(R Z825 u76 76),(R (R Z1796 u97 97) u115 115),Z2904,Z3964⟩,⟨(R u82 Z1103 82),Z2054,Z3221,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4076,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1190,Z2117,Z3395⟩,⟨(R Z484 u2 2),(R Z1388 u95 95),Z2332,Z3704⟩,⟨Z721,Z1541,Z2647,Z3907⟩,⟨Z917,Z1852,Z2966,Z3987⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4120,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1225,Z2166,Z3488⟩,⟨Z555,Z1420,Z2362,Z3762⟩,⟨Z781,(R (R Z1631 u31 31) u64 64),(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z3926 u76 76)⟩,⟨Z995,(R u34 Z1923 34),Z3017,Z4016⟩⟩,⟨⟨⟨(R u71 Z334 71),Z4138,(R u71 Z334 71),(R u71 Z334 71)⟩,Z1271,Z2235,Z3560⟩,⟨Z638,Z1490,Z2381,Z3830⟩,⟨Z797,(R u98 Z1735 98),(R u63 (R u55 Z2824 55) 63),Z3950⟩,⟨(R u117 Z1065 117),Z2029,(R u123 Z3101 123),Z4035⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z4157 u115 115),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1319 82),(R (R Z2299 u47 47) u61 61),Z3616⟩,⟨Z664,Z1510,(R u34 (R u18 Z2551 18) 34),Z3873⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),(R (R Z2910 u119 119) u128 128),Z3970⟩,⟨(R u82 Z1115 82),Z2063,(R (R Z3225 u125 125) u128 128),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u55 Z1136 55),Z2077,Z3318⟩,⟨⟨(R u65 Z437 65),Z4166,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1332 82),Z2311,Z3632⟩,⟨Z674,Z1528,(R u98 (R u82 Z2583 82) 98),Z3879⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1814 34),(R (R Z2934 u59 59) u61 61),(R Z3975 u115 115)⟩⟩,⟨⟨⟨Z141,Z4085,Z141,Z141⟩,Z1205,(R u34 Z2132 34),Z3439⟩,⟨Z517,Z1400,Z2338,Z3724⟩,⟨(R (R Z746 u7 7) u47 47),Z1548,Z2690,Z3914⟩,⟨Z937,(R u117 (R u103 Z1892 103) 117),Z2991,Z3998⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4125,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1231,(R (R Z2196 u47 47) u59 59),Z3496⟩,⟨Z618,Z1438,Z2368,Z3774⟩,⟨Z786,(R Z1653 u95 95),(R u117 Z2782 117),(R (R Z3934 u76 76) u115 115)⟩,⟨(R u82 Z1009 82),(R u98 Z1942 98),(R u127 (R u123 Z3057 123) 127),Z4023⟩⟩,⟨⟨⟨(R u103 (R u71 Z342 71) 103),Z4145,(R u103 (R u71 Z342 71) 103),(R u103 (R u71 Z342 71) 103)⟩,Z1285,Z2252,Z3579⟩,⟨Z650,(R Z1498 u125 125),(R (R Z2460 u47 47) u64 64),Z3841⟩,⟨Z812,(R u98 Z1742 98),(R u55 Z2863 55),Z3957⟩,⟨(R u18 Z1082 18),(R u103 Z2043 103),Z3177,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4068,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u71 Z1158 71),Z2097,Z3327⟩,⟨(R u65 Z447 65),(R (R Z1363 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3641⟩,⟨Z700,Z1533,Z2597,Z3897⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),(R u123 Z2941 123),Z3980⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4099,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1215,(R u98 Z2151 98),Z3458⟩,⟨Z524,Z1406,Z2345,Z3739⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),Z1552,(R Z2697 u115 115),(R Z3918 u76 76)⟩,⟨(R Z966 u115 115),(R u34 Z1906 34),Z3001,(R Z4006 u115 115)⟩⟩,⟨⟨⟨Z262,Z4130,Z262,Z262⟩,Z1248,(R Z2218 u111 111),Z3521⟩,⟨Z628,Z1447,Z2374,Z3800⟩,⟨Z790,(R (R Z1657 u95 95) u128 128),(R u117 Z2789 117),(R Z3939 u76 76)⟩,⟨Z1023,(R u98 Z1949 98),Z3087,Z4027⟩⟩,⟨⟨⟨(R u103 (R u71 Z346 71) 103),Z4149,(R u103 (R u71 Z346 71) 103),(R u103 (R u71 Z346 71) 103)⟩,(R u18 Z1296 18),Z2261,Z3591⟩,⟨Z654,Z1502,Z2479,Z3859⟩,⟨Z819,(R Z1769 u39 39),Z2897,Z3961⟩,⟨(R u18 Z1093 18),Z2051,(R (R Z3200 u61 61) u64 64),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4072,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,(R Z2112 u97 97),Z3337⟩,⟨Z459,Z1370,Z2329,Z3661⟩,⟨Z718,Z1538,Z2604,Z3902⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),(R u123 Z2953 123),Z3984⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4116,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1222,(R u98 Z2160 98),Z3464⟩,⟨Z531,Z1413,Z2358,Z3758⟩,⟨Z778,(R (R Z1628 u31 31) u64 64),(R u117 Z2745 117),(R Z3923 u76 76)⟩,⟨(R u18 Z983 18),(R u34 Z1917 34),Z3013,Z4012⟩⟩,⟨⟨⟨(R u103 (R u71 Z330 71) 103),Z4134,(R u103 (R u71 Z330 71) 103),(R u103 (R u71 Z330 71) 103)⟩,Z1264,Z2229,Z3553⟩,⟨Z633,(R (R Z1471 u31 31) u61 61),Z2378,Z3820⟩,⟨Z794,(R u34 (R u1 Z1669 1) 34),Z2805,Z3944⟩,⟨(R u117 Z1058 117),(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R Z3096 u59 59) u64 64),Z4032⟩⟩,⟨⟨⟨(R u71 Z387 71),(R Z4154 u115 115),(R u71 Z387 71),(R u71 Z387 71)⟩,(R u18 Z1306 18),(R Z2274 u76 76),Z3613⟩,⟨Z659,Z1507,(R (R Z2486 u111 111) u128 128),Z3864⟩,⟨(R Z829 u76 76),Z1799,(R (R Z2906 u119 119) u128 128),Z3965⟩,⟨(R u82 Z1107 82),Z2055,Z3222,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4077,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1191,(R u34 Z2119 34),Z3412⟩,⟨Z491,Z1394,Z2333,Z3716⟩,⟨Z722,Z1542,Z2652,Z3908⟩,⟨Z922,(R (R Z1875 u39 39) u53 53),Z2977,Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4121,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1226,Z2170,Z3489⟩,⟨(R Z562 u76 76),Z1421,Z2363,Z3763⟩,⟨Z782,Z1643,(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z3929 u76 76)⟩,⟨(R u82 Z997 82),(R u34 Z1924 34),(R u127 (R u123 Z3045 123) 127),Z4017⟩⟩,⟨⟨⟨(R u103 (R u71 Z335 71) 103),Z4139,(R u103 (R u71 Z335 71) 103),(R u103 (R u71 Z335 71) 103)⟩,Z1273,Z2239,Z3572⟩,⟨Z645,(R Z1494 u95 95),Z2435,Z3833⟩,⟨Z805,(R u98 Z1736 98),(R u55 (R (R Z2829 u39 39) u53 53) 55),Z3951⟩,⟨(R u117 Z1069 117),Z2031,(R u123 Z3105 123),Z4036⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4162,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1323 82),(R (R Z2300 u47 47) u61 61),Z3617⟩,⟨Z665,Z1513,(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),(R Z2911 u128 128),Z3971⟩,⟨(R u82 Z1119 82),Z2064,(R (R Z3226 u125 125) u128 128),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u55 Z1142 55),Z2088,Z3323⟩,⟨⟨(R u65 Z440 65),Z4167,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1337,Z2320,Z3635⟩,⟨Z693,Z1529,(R u98 (R u82 Z2586 82) 98),Z3881⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),(R (R Z2935 u59 59) u61 61),Z3977⟩⟩,⟨⟨⟨Z158,(R Z4091 u115 115),Z158,Z158⟩,Z1210,(R u34 Z2137 34),Z3451⟩,⟨Z518,Z1401,Z2339,Z3733⟩,⟨(R (R Z747 u31 31) u47 47),Z1549,Z2691,Z3915⟩,⟨Z940,(R u103 Z1893 103),Z2992,Z3999⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4126,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,(R u123 Z2199 123),Z3498⟩,⟨Z621,(R Z1443 u76 76),Z2369,Z3793⟩,⟨Z787,(R (R Z1654 u95 95) u128 128),(R u117 Z2783 117),(R Z3936 u76 76)⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),(R u127 (R u123 Z3063 123) 127),Z4024⟩⟩,⟨⟨⟨(R u71 Z343 71),Z4146,(R u71 Z343 71),(R u71 Z343 71)⟩,Z1286,Z2254,Z3582⟩,⟨Z651,(R (R Z1499 u95 95) u125 125),Z2472,Z3848⟩,⟨Z813,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 Z2865 55),Z3958⟩,⟨(R u18 Z1083 18),(R u103 Z2045 103),Z3196,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4069,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1161 71),Z2102,Z3328⟩,⟨(R u65 Z449 65),(R (R Z1364 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3642⟩,⟨Z701,Z1534,Z2598,Z3899⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),(R u123 Z2942 123),Z3981⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4101,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1216,(R u98 Z2154 98),Z3460⟩,⟨Z525,Z1407,Z2351,Z3741⟩,⟨(R u71 Z752 71),Z1606,(R u117 Z2732 117),(R Z3919 u76 76)⟩,⟨(R Z967 u115 115),(R u34 Z1910 34),Z3003,Z4009⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4131,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1259,Z2223,Z3525⟩,⟨Z630,Z1453,Z2375,Z3813⟩,⟨Z791,(R u34 (R u1 Z1663 1) 34),Z2793,Z3940⟩,⟨(R Z1046 u53 53),(R u103 Z1985 103),(R (R Z3092 u59 59) u64 64),(R Z4028 u115 115)⟩⟩,⟨⟨⟨(R u71 Z347 71),Z4150,(R u71 Z347 71),(R u71 Z347 71)⟩,(R u18 Z1297 18),Z2266,Z3593⟩,⟨Z656,Z1503,(R (R Z2482 u111 111) u128 128),Z3860⟩,⟨Z823,(R u103 Z1777 103),Z2898,Z3962⟩,⟨(R u18 Z1094 18),Z2052,(R (R Z3201 u61 61) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4073 u115 115),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1184,(R Z2114 u97 97),Z3339⟩,⟨Z460,(R u123 Z1371 123),Z2330,Z3670⟩,⟨Z719,Z1539,(R u55 Z2606 55),Z3903⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),(R Z2963 u125 125),Z3985⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4117,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1223,(R u98 Z2161 98),Z3465⟩,⟨Z550,Z1414,Z2359,Z3759⟩,⟨Z779,(R (R Z1629 u31 31) u64 64),(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z3924 u76 76)⟩,⟨(R u18 Z984 18),(R u34 Z1918 34),Z3015,Z4013⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4135 u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1267,Z2230,Z3555⟩,⟨Z634,(R (R Z1473 u31 31) u61 61),Z2379,Z3823⟩,⟨Z795,(R u34 Z1719 34),(R u63 (R u55 Z2811 55) 63),Z3945⟩,⟨Z1063,Z2011,(R u123 Z3099 123),Z4033⟩⟩,⟨⟨⟨Z405,(R Z4155 u115 115),Z405,Z405⟩,(R u18 Z1308 18),Z2276,Z3614⟩,⟨Z660,Z1508,(R Z2511 u53 53),Z3866⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1800 34),(R (R Z2907 u119 119) u128 128),Z3966⟩,⟨(R u82 Z1109 82),Z2056,Z3223,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4078,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1192,(R u34 Z2126 34),Z3417⟩,⟨Z492,Z1395,Z2335,Z3718⟩,⟨Z723,Z1545,Z2655,Z3909⟩,⟨Z926,(R u103 Z1880 103),Z2978,Z3995⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4122,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1227,(R (R Z2191 u47 47) u59 59),Z3491⟩,⟨Z575,Z1425,Z2364,Z3764⟩,⟨Z783,Z1644,Z2753,(R Z3930 u76 76)⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),(R u127 (R u123 Z3050 123) 127),Z4018⟩⟩,⟨⟨⟨(R u103 (R u71 Z336 71) 103),Z4140,(R u103 (R u71 Z336 71) 103),(R u103 (R u71 Z336 71) 103)⟩,Z1274,Z2240,Z3574⟩,⟨Z646,(R (R Z1495 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3835⟩,⟨Z806,(R u98 Z1737 98),Z2859,Z3952⟩,⟨Z1070,(R u103 Z2039 103),(R u123 Z3106 123),Z4039⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4163,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1325 82),(R (R Z2302 u47 47) u61 61),Z3618⟩,⟨Z666,Z1515,(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),Z2912,Z3972⟩,⟨(R u82 Z1120 82),Z2065,(R (R Z3227 u125 125) u128 128),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1150 u7 7) u31 31),Z2091,Z3324⟩,⟨(R u65 Z443 65),Z1341,(R (R Z2323 u111 111) u125 125),Z3637⟩,⟨Z694,Z1530,(R u98 (R u82 Z2587 82) 98),(R Z3895 u76 76)⟩,⟨(R u82 Z902 82),(R u98 Z1826 98),(R (R Z2938 u59 59) u61 61),Z3978⟩⟩,⟨⟨⟨Z159,Z4095,Z159,Z159⟩,Z1212,(R u98 Z2145 98),Z3452⟩,⟨Z519,Z1403,Z2341,Z3735⟩,⟨(R (R (R Z748 u7 7) u31 31) u47 47),Z1550,Z2692,Z3916⟩,⟨Z948,(R u117 (R u103 Z1894 103) 117),Z2997,Z4000⟩⟩,⟨⟨⟨Z249,(R Z4127 u115 115),Z249,Z249⟩,Z1236,(R u123 Z2204 123),Z3506⟩,⟨Z622,(R Z1444 u76 76),Z2370,Z3794⟩,⟨Z788,(R (R Z1655 u95 95) u128 128),(R u117 Z2787 117),(R Z3937 u76 76)⟩,⟨(R u82 Z1012 82),(R u98 Z1944 98),(R u123 (R Z3068 u115 115) 123),Z4025⟩⟩,⟨⟨⟨(R u103 (R u71 Z344 71) 103),Z4147,(R u103 (R u71 Z344 71) 103),(R u103 (R u71 Z344 71) 103)⟩,Z1288,Z2255,Z3587⟩,⟨Z652,Z1500,Z2474,Z3854⟩,⟨Z817,Z1746,(R u55 Z2866 55),Z3959⟩,⟨(R u18 Z1088 18),(R u103 Z2046 103),(R (R Z3198 u61 61) u64 64),(R Z4044 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4070,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u71 Z1167 71),Z2103,Z3333⟩,⟨(R u65 Z450 65),(R (R Z1366 u31 31) u59 59),(R Z2327 u125 125),Z3649⟩,⟨Z713,Z1535,(R u55 Z2600 55),Z3900⟩,⟨(R u82 Z909 82),(R u98 Z1836 98),Z2946,Z3982⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4114,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1217,(R u98 Z2157 98),Z3462⟩,⟨Z529,Z1411,Z2356,Z3745⟩,⟨(R (R Z773 u95 95) u111 111),Z1617,(R u117 Z2733 117),(R Z3921 u76 76)⟩,⟨Z970,(R u34 Z1911 34),Z3004,Z4010⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4132,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1260,Z2224,Z3540⟩,⟨Z631,(R (R Z1469 u31 31) u61 61),Z2376,Z3816⟩,⟨Z792,(R u34 (R u1 Z1666 1) 34),Z2794,Z3942⟩,⟨Z1051,(R u103 (R u71 Z1988 71) 103),(R (R Z3093 u59 59) u64 64),Z4030⟩⟩,⟨⟨⟨(R Z377 u7 7),Z4151,(R Z377 u7 7),(R Z377 u7 7)⟩,(R u18 Z1302 18),(R Z2271 u76 76),Z3595⟩,⟨Z657,Z1504,(R (R Z2484 u111 111) u128 128),Z3861⟩,⟨(R Z824 u76 76),(R u103 Z1779 103),Z2901,Z3963⟩,⟨(R u18 Z1095 18),Z2053,Z3220,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4075,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1187,(R Z2115 u97 97),Z3341⟩,⟨Z472,Z1381,Z2331,Z3697⟩,⟨Z720,Z1540,(R u55 Z2613 55),Z3904⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),Z2965,Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4118 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1224,(R u98 Z2163 98),Z3467⟩,⟨Z551,Z1418,Z2361,Z3760⟩,⟨Z780,(R (R Z1630 u31 31) u64 64),(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z3925 u76 76)⟩,⟨(R u18 Z986 18),(R u34 Z1922 34),Z3016,Z4014⟩⟩,⟨⟨⟨(R u103 (R u71 Z333 71) 103),Z4137,(R u103 (R u71 Z333 71) 103),(R u103 (R u71 Z333 71) 103)⟩,Z1268,Z2233,Z3559⟩,⟨Z637,Z1481,Z2380,Z3824⟩,⟨Z796,(R u34 (R Z1729 u2 2) 34),(R u63 (R u55 Z2815 55) 63),Z3946⟩,⟨(R u117 Z1064 117),Z2026,(R u123 Z3100 123),Z4034⟩⟩,⟨⟨⟨Z406,(R Z4156 u115 115),Z406,Z406⟩,(R u82 Z1316 82),(R (R Z2297 u47 47) u61 61),Z3615⟩,⟨Z663,Z1509,(R (R Z2538 u97 97) u115 115),Z3868⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),(R (R Z2909 u119 119) u128 128),Z3967⟩,⟨(R u82 Z1113 82),Z2057,(R (R Z3224 u125 125) u128 128),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4081,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1196,(R u34 Z2128 34),Z3432⟩,⟨(R (R Z509 u66 66) u76 76),Z1398,Z2336,Z3719⟩,⟨Z724,Z1546,Z2656,Z3911⟩,⟨Z934,(R u117 (R u103 Z1881 103) 117),Z2989,Z3996⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4123,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1228,(R (R Z2193 u47 47) u59 59),Z3493⟩,⟨Z588,Z1427,Z2365,Z3767⟩,⟨Z784,Z1646,(R Z2776 u53 53),(R Z3931 u76 76)⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),(R u127 (R u123 Z3051 123) 127),Z4019⟩⟩,⟨⟨⟨(R u71 Z340 71),(R Z4141 u115 115),(R u71 Z340 71),(R u71 Z340 71)⟩,Z1280,Z2242,Z3575⟩,⟨Z647,(R (R Z1496 u95 95) u125 125),(R (R Z2458 u47 47) u64 64),Z3837⟩,⟨Z807,(R u98 Z1739 98),(R u55 Z2860 55),Z3954⟩,⟨(R u18 Z1077 18),(R u103 Z2040 103),Z3111,Z4040⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4164,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1328 82),Z2307,Z3619⟩,⟨Z670,Z1516,(R u34 (R u18 Z2561 18) 34),Z3876⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1812 34),Z2922,Z3973⟩,⟨Z1129,Z2070,(R Z3229 u128 128),(R Z4059 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
