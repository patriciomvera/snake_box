import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2456980 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1053944578930204810) (lf 7852499029) (lf 1121531563521802424)) (node (lf 14161191059) (lf 101717107957927) (lf 53332555816989) (lf 3309875)) (node (lf 32437673615379) (lf 68723839311901) (lf 135805190037703) (lf 3277173)) (node (lf 53328528793629) (lf 15772262603) (lf 132507057856721) (lf 136350046027806))) (node (node (lf 11208302727) (lf 11476983951) (lf 188022394601494) (lf 139104060407996)) (node (lf 17044108140563) (lf 35737953443865) (lf 121510733455517) (lf 3522881)) (node (lf 102815008776339) (lf 139100905906333) (lf 132506789404873) (lf 3383707)) (node (lf 123708011454621) (lf 14832738507) (lf 1108019665061036242) (lf 131953878499386))) (node (node (lf 2885902347) (lf 133602945179827) (lf 123709622493337) (lf 3514795)) (node (lf 100615985488019) (lf 136902151184537) (lf 15101321375) (lf 3490135)) (node (lf 103914654638235) (lf 1745097) (lf 130307900334251) (lf 86871619387416)) (node (lf 56628540137479) (lf 122059750981774) (lf 134706483601589) (lf 133055537627226))) (node (node (lf 10671480971) (lf 7852171285) (lf 1558295504352788506) (lf 3440927)) (node (lf 6789122479188201341064) (lf 846779546229620890) (lf 1013431976446263456) (lf 3539297)) (node (lf 1288046537603203086) (lf 5436416009) (lf 130307900154029) (lf 123155772080156)) (node (lf 15637749927) (lf 7718215763) (lf 1117028513516142774) (lf 136355146301546)))) (node (node (node (lf 9799024774) (lf 7315365933) (lf 14832804051) (lf 68727329235005)) (node (lf 12013756563) (lf 828762948696850582) (lf 68725987057749) (lf 3506487)) (node (lf 50031738740763) (lf 139101174472891) (lf 1108013067185963206) (lf 3375481)) (node (lf 35736342732825) (lf 15772246155) (lf 132506990739664) (lf 119858981978166))) (node (node (lf 13355835527) (lf 1581225) (lf 6510288981) (lf 2015454)) (node (lf 2080563219) (lf 101717107974297) (lf 139103322218709) (lf 3227973)) (node (lf 120409073901723) (lf 9298023808193998979228) (lf 136905372803241) (lf 1490998)) (node (lf 1008911880453079196) (lf 15906513101) (lf 1108019114164240562) (lf 119859653066816))) (node (node (lf 13624254603) (lf 102816619585683) (lf 136904298930329) (lf 3178773)) (node (lf 819738705199775878) (lf 9150418326558640242840) (lf 1843297) (lf 3440987)) (node (lf 103914654638221) (lf 6912794631) (lf 129758144512170) (lf 119856968712216)) (node (lf 100616656707719) (lf 62128917192781) (lf 139104664330421) (lf 128657893703776))) (node (node (lf 1171591) (lf 16443154611) (lf 121510733373595) (lf 3195173)) (node (lf 7969822190145161576584) (lf 102816283967642) (lf 15705358563) (lf 3309929)) (node (lf 88521357582479) (lf 15638012103) (lf 1080994218401956012) (lf 133051376877596)) (node (lf 15637881001) (lf 120410819158163) (lf 1693419988130267192) (lf 138554572243056)))) (node (node (node (lf 1543626759) (lf 1548461) (lf 16443449557) (lf 1711436585126035516)) (node (lf 10182981059645553156114) (lf 1107986125593821334) (lf 68725987057693) (lf 3440955)) (node (lf 87421711769739) (lf 139100906021037) (lf 1108012517094375590) (lf 3506553)) (node (lf 88521357631641) (lf 5436448843) (lf 1666395641519816754) (lf 131953610063926))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 6510288921) (lf 3227907)) (node (lf 3691241495) (lf 101717107875993) (lf 139103322218653) (lf 3211591)) (node (lf 8043492070650799079562) (lf 175926222979104) (lf 1117024664621220008) (lf 1835104)) (node (lf 434221) (lf 14027415751) (lf 13724918087124272185396) (lf 131954281152576))) (node (node (lf 11476885643) (lf 837769598330101906) (lf 1117012018828214424) (lf 3424537)) (node (lf 48932092846103) (lf 1414163272303001642) (lf 1585320401323032608) (lf 3277149)) (node (lf 8117414157133615939732) (lf 15503777927) (lf 129207784521898) (lf 131951596797976)) (node (lf 15503515783) (lf 15101206729) (lf 1135041812513849524) (lf 138553498501216))) (node (node (lf 1812111379) (lf 12685058197) (lf 999920078253867210) (lf 3211559)) (node (lf 17044376608779) (lf 35738222026781) (lf 57731273482311) (lf 3244399)) (node (lf 720663361889681550) (lf 15638143177) (lf 925799) (lf 102265185058846)) (node (lf 11611234443) (lf 119860996235410) (lf 136905775554777) (lf 11611234443)))) (node (node (node (lf 4764917767) (lf 15906218125) (lf 16443416725) (lf 139104127525053)) (node (lf 117110136316053) (lf 35737953558553) (lf 123709890977997) (lf 3375425)) (node (lf 120407060603027) (lf 106115557073053) (lf 66527500754985) (lf 3375485)) (node (lf 123705863954585) (lf 7315529805) (lf 135806129692883) (lf 119859250413626))) (node (node (lf 1006739467) (lf 11289920813158069854226) (lf 66526963769417) (lf 3326211)) (node (lf 100615582834835) (lf 136902151184565) (lf 8265136760400524181660) (lf 3342667)) (node (lf 8043618172539877081226) (lf 106115490054304) (lf 7181459531) (lf 1982578)) (node (lf 1482925) (lf 14966939791) (lf 136905641320661) (lf 123159932829786))) (node (node (lf 112161729912970) (lf 7852171315) (lf 1558296054712647754) (lf 3391773)) (node (lf 88520954929301) (lf 103916399648939) (lf 123709622460577) (lf 3440993)) (node (lf 1302559) (lf 5973286983) (lf 132507057873101) (lf 100066027552796)) (node (lf 3825541159) (lf 132506252353737) (lf 16712130743) (lf 136354877866086))) (node (node (lf 5570256915) (lf 1396146674501828646) (lf 1810525) (lf 3309867)) (node (lf 50029725442067) (lf 68723570860061) (lf 6912794663) (lf 3391859)) (node (lf 999886538786652302) (lf 1663051) (lf 7584194665) (lf 126454441230366)) (node (lf 12550758539) (lf 6241820755) (lf 136905641238713) (lf 12550758539))))) (node (node (node (node (lf 1138823) (lf 1417261) (lf 6241820693) (lf 1121531562716496056)) (node (lf 10403111059) (lf 101717107957911) (lf 68725718605909) (lf 3359031)) (node (lf 50029859659795) (lf 106115557187765) (lf 135805190037671) (lf 3309941)) (node (lf 35736342749209) (lf 129207314784459) (lf 16175177961) (lf 138549069316126))) (node (node (lf 13355786375) (lf 11409866894) (lf 188022394503190) (lf 1139544861982818492)) (node (lf 30238650343447) (lf 66524816023577) (lf 139103053766861) (lf 3547567)) (node (lf 120407194820755) (lf 7084401006900703232156) (lf 136904835915977) (lf 1245208)) (node (lf 123708011454617) (lf 15906480331) (lf 1108019665061036210) (lf 133053390143546))) (node (node (lf 5033385995) (lf 102816485367955) (lf 136903762026649) (lf 3547567)) (node (lf 100615985488007) (lf 136901614182553) (lf 1827035) (lf 3539287)) (node (lf 121506840682651) (lf 1745101) (lf 130307900137643) (lf 100065759117336)) (node (lf 1324114368224616454) (lf 122059750949006) (lf 139104933028053) (lf 136354072559706))) (node (node (lf 1171595) (lf 12416622771) (lf 122610379350227) (lf 3490079)) (node (lf 7969714099905612644488) (lf 103366643826858) (lf 1859683) (lf 3162467)) (node (lf 88521357615255) (lf 7047028745) (lf 139104396091597) (lf 126454307012636)) (node (lf 1515689) (lf 7718264915) (lf 2039929) (lf 138554169589866)))) (node (node (node (lf 1006706695) (lf 1417387) (lf 16443416787) (lf 1711436585663037532)) (node (lf 14161240211) (lf 1107986675685277862) (lf 53332555767837) (lf 3522871)) (node (lf 50031738707979) (lf 103916399665309) (lf 1108013067185963174) (lf 3408249)) (node (lf 53328528777241) (lf 129207314768011) (lf 1990771) (lf 123157516910646))) (node (node (lf 11208417415) (lf 1974441) (lf 5973385241) (lf 3162371)) (node (lf 3691175955) (lf 136901614297269) (lf 123709890928797) (lf 3260741)) (node (lf 120409073868947) (lf 1581121) (lf 136904835670185) (lf 1523770)) (node (lf 1008911880453079192) (lf 14027432077) (lf 2007157) (lf 123158187999296))) (node (node (lf 10403045515) (lf 133603213631667) (lf 136903761928345) (lf 3277077)) (node (lf 819742003801809030) (lf 9150449853405299277976) (lf 53332555800657) (lf 3490139)) (node (lf 121508719763613) (lf 1468229558448218118) (lf 1062978719843958954) (lf 123155503644696)) (node (lf 127005875314855) (lf 62128917192777) (lf 1135043461982863572) (lf 131956428636256))) (node (node (lf 1302671) (lf 12685090997) (lf 122610245066955) (lf 3227941)) (node (lf 7969822190145161560200) (lf 1548349) (lf 16242229475) (lf 3309933)) (node (lf 122606352326807) (lf 13490512009) (lf 1135037413930401964) (lf 136349911810076)) (node (lf 1400875) (lf 133604958691475) (lf 1693419988130136120) (lf 138554706460786)))) (node (node (node (lf 2617368583) (lf 1941677) (lf 14564368533) (lf 139104664527069)) (node (lf 99516071190675) (lf 1515577) (lf 105181121517887267174711324) (lf 3506491)) (node (lf 102815008792731) (lf 139100906021021) (lf 1908841) (lf 3539321)) (node (lf 106113677910173) (lf 6241755211) (lf 1666395641519685682) (lf 136351656640566))) (node (node (lf 109962438189190) (lf 63225878470707) (lf 8120901705) (lf 3260675)) (node (lf 3691175943) (lf 136901614297257) (lf 139103053717661) (lf 3293511)) (node (lf 8043618172539944263826) (lf 1441187618913452064) (lf 1925227) (lf 1884262)) (node (lf 160532187676712) (lf 14966989003) (lf 13724936101522781667380) (lf 133053792796736))) (node (node (lf 13624369291) (lf 1089971177462849682) (lf 1794139) (lf 3490073)) (node (lf 48932092911641) (lf 1414163272303001626) (lf 1585320401054597152) (lf 3318163)) (node (lf 8117414157133615939724) (lf 126457260597382) (lf 1941613) (lf 136349643374616)) (node (lf 127005875298439) (lf 16174948553) (lf 1135043461982617780) (lf 128658296356966))) (node (node (lf 3422724115) (lf 16443220149) (lf 999920078253867162) (lf 3309863)) (node (lf 32437673631771) (lf 68723839311931) (lf 7047274567) (lf 3285391)) (node (lf 999887088878043286) (lf 14564270217) (lf 876647) (lf 105563719991326)) (node (lf 15772000427) (lf 133055135768722) (lf 136905775554745) (lf 15772000427)))) (node (node (node (lf 4765048839) (lf 1400999) (lf 9003002018649834406036) (lf 139104597410012)) (node (lf 954862087250813074) (lf 66524816023607) (lf 139103322218715) (lf 3408193)) (node (lf 102814874558603) (lf 139101174472877) (lf 66528037642313) (lf 3391869)) (node (lf 123708011454623) (lf 5436448781) (lf 135806129692851) (lf 123157785346106))) (node (node (lf 1812062219) (lf 11289920815357093109778) (lf 66526963769369) (lf 3350935)) (node (lf 87421443301511) (lf 136901614280857) (lf 9298154428528259072156) (lf 3359063)) (node (lf 1286173) (lf 630857) (lf 7181459499) (lf 2031736)) (node (lf 12081004712) (lf 14966907023) (lf 136905641320629) (lf 126458467762266))) (node (node (lf 1171471) (lf 4094107701) (lf 12765561280206010400794) (lf 3490077)) (node (lf 101715631349911) (lf 103916399648923) (lf 1013431976714764496) (lf 3473761)) (node (lf 1288047087694594070) (lf 7047028807) (lf 132507057873069) (lf 102265050841116)) (node (lf 7046897705) (lf 1080987069898653896) (lf 16577880295) (lf 138553901154406))) (node (node (lf 10134659219) (lf 1396146674501828630) (lf 53332555817045) (lf 3326251)) (node (lf 32437539397643) (lf 68723839311925) (lf 128108608643239) (lf 3424627)) (node (lf 1318945) (lf 58829979607051) (lf 7584194641) (lf 128653464518686)) (node (lf 15772115115) (lf 7852433491) (lf 136905641107641) (lf 15772115115))))) (node (node (node (node (lf 1204359) (lf 4094009387) (lf 7852433429) (lf 1121530463204868280)) (node (lf 12013723795) (lf 100617327796375) (lf 68725718605901) (lf 3408183)) (node (lf 32437673615371) (lf 106115557187757) (lf 127008828350631) (lf 3342709)) (node (lf 53328528793625) (lf 15772377291) (lf 16175177937) (lf 102266795671606))) (node (node (lf 10134610055) (lf 1581229) (lf 188021991850006) (lf 1139544861982818492)) (node (lf 2080579607) (lf 66524279021593) (lf 121510733389981) (lf 3178821)) (node (lf 102815008776331) (lf 9298023808194401697964) (lf 136904835915945) (lf 1277980)) (node (lf 864779649745649816) (lf 13758980237) (lf 1108019665060905138) (lf 136351925076026))) (node (node (lf 5033517067) (lf 133603213615283) (lf 136904298930377) (lf 3383707)) (node (lf 711652314142883974) (lf 7084382990303170461848) (lf 14967070879) (lf 3359067)) (node (lf 121506572230805) (lf 14228750536) (lf 129207851638955) (lf 102264782405656)) (node (lf 12282306727) (lf 122059348295822) (lf 139104933028021) (lf 138553095848026))) (node (node (lf 10671480967) (lf 12685058227) (lf 121510733439179) (lf 3522847)) (node (lf 7969822190145161576596) (lf 103366643826842) (lf 194620672491619) (lf 3228003)) (node (lf 88521357615247) (lf 14027399367) (lf 139104396091565) (lf 128653330300956)) (node (lf 1384585) (lf 6107586579) (lf 66528305946681) (lf 133057014022256)))) (node (node (node (lf 2617319431) (lf 12684992683) (lf 14295916693) (lf 1711436585663037500)) (node (lf 14161436819) (lf 1107986675685277846) (lf 68725987057741) (lf 3359035)) (node (lf 85232590957988797898440714) (lf 139100906021045) (lf 1044962122311188646) (lf 3424633)) (node (lf 53330676293661) (lf 1053962173263995018) (lf 64329148424243) (lf 126456051843126))) (node (node (lf 13355901063) (lf 1974465) (lf 6510288969) (lf 3187075)) (node (lf 30238650327047) (lf 106115288719513) (lf 139103322218701) (lf 3293509)) (node (lf 120409073868939) (lf 1441187618913452064) (lf 1080992019110232232) (lf 1572928)) (node (lf 1008911880453062808) (lf 15906611405) (lf 68727597867123) (lf 126456722931776))) (node (node (lf 11476787339) (lf 133602945163411) (lf 1117015867454554312) (lf 3211543)) (node (lf 819742003734659206) (lf 1531963) (lf 1585320401323098192) (lf 3539291)) (node (lf 6936696433977169445004) (lf 15503794375) (lf 129758144315562) (lf 126454038577176)) (node (lf 12282290311) (lf 15101206733) (lf 1135043461982863540) (lf 133055940280416))) (node (node (lf 1204243) (lf 12416622741) (lf 122610245066907) (lf 3260709)) (node (lf 1269787) (lf 35738222026805) (lf 16242262243) (lf 3342701)) (node (lf 87421577519247) (lf 14564335817) (lf 1135039063399170220) (lf 138548935098396)) (node (lf 1342130966025822218) (lf 133605361344659) (lf 1693419987324829752) (lf 138555109113976)))) (node (node (node (lf 4764852231) (lf 12684992653) (lf 16443482325) (lf 139104664527037)) (node (lf 99516339658901) (lf 35737953558581) (lf 105181121531399715324264476) (lf 3522875)) (node (lf 120407194837147) (lf 106115557138589) (lf 66528037642343) (lf 3187075)) (node (lf 123705863954589) (lf 7315497035) (lf 1666395090623021106) (lf 138550679928886))) (node (node (lf 109962438312073) (lf 63225610002451) (lf 5973286937) (lf 3285391)) (node (lf 84022336846697872777953286) (lf 136901614297241) (lf 139103053652125) (lf 3342663)) (node (lf 8043618172539944263818) (lf 12953559225) (lf 7315742795) (lf 1917034)) (node (lf 1417385) (lf 14027415695) (lf 13724936103172250435636) (lf 136352327729216))) (node (node (lf 13624500363) (lf 1089973376486105234) (lf 51133398278171) (lf 3522841)) (node (lf 84628054252200188107210772) (lf 1414163272302936090) (lf 123709890961569) (lf 3375457)) (node (lf 8117414155484147122316) (lf 1646665) (lf 13429734148749316948012) (lf 138548666662936)) (node (lf 1035927981128999046) (lf 16175079633) (lf 16712130803) (lf 131956831289446))) (node (node (lf 1812127763) (lf 9002857885867424759956) (lf 999920078253801626) (lf 3326247)) (node (lf 50029859676187) (lf 68723570860085) (lf 7047274535) (lf 3457393)) (node (lf 999887088878043278) (lf 15638012041) (lf 201218144944230) (lf 119857371365406)) (node (lf 102815948431499) (lf 133055538421906) (lf 136905775456473) (lf 102815948431499)))) (node (node (node (lf 9597689991) (lf 1400975) (lf 5973368855) (lf 139104597409980)) (node (lf 954862087519248530) (lf 66524279136281) (lf 123709890977949) (lf 3440961)) (node (lf 120407060603019) (lf 139101174472861) (lf 13282160193960348811304) (lf 3416479)) (node (lf 106113677893785) (lf 7315628109) (lf 134706483716275) (lf 126456320278586))) (node (node (lf 2885804043) (lf 102816619602099) (lf 66526426767385) (lf 3449251)) (node (lf 100615985504407) (lf 106115288604825) (lf 15101321435) (lf 3408215)) (node (lf 85837127663781805736280084) (lf 178126521466952) (lf 7181262891) (lf 2064508)) (node (lf 1368103) (lf 122059750981830) (lf 139104664576213) (lf 128657491050586))) (node (node (lf 148435076464646) (lf 7852204085) (lf 1558296054712647706) (lf 3359007)) (node (lf 119307817394327) (lf 103916399583387) (lf 1013431976714764448) (lf 3490145)) (node (lf 1288047087694594062) (lf 5973352521) (lf 139104127639757) (lf 105563585773596)) (node (lf 1384615) (lf 1728595) (lf 16577880247) (lf 131957099724906))) (node (node (lf 10403094675) (lf 1396146674501730326) (lf 53332555817037) (lf 3162419)) (node (lf 50029725442059) (lf 35738221912093) (lf 135805324288199) (lf 3506547)) (node (lf 18144022470681) (lf 1486246156249423882) (lf 7584161873) (lf 131951999451166)) (node (lf 15771984011) (lf 6241853525) (lf 1121531563521933528) (lf 15771984011))))) (node (node (node (node (lf 1204363) (lf 7315234859) (lf 14564368595) (lf 2072701)) (node (lf 14161207443) (lf 135801968320663) (lf 68725718605853) (lf 3424567)) (node (lf 50029859659787) (lf 106115557187741) (lf 135805189808295) (lf 3252619)) (node (lf 53330676293663) (lf 14698504331) (lf 16175145169) (lf 105565330604086))) (node (node (lf 11208351879) (lf 1974445) (lf 1777753) (lf 2023647)) (node (lf 3691192343) (lf 106115288719541) (lf 139103053766813) (lf 3195205)) (node (lf 120407194820747) (lf 9298010295745849426076) (lf 136905372803273) (lf 1294366)) (node (lf 1008894837821505688) (lf 14832771277) (lf 1099011914909499570) (lf 138550948364346))) (node (node (lf 10403029131) (lf 133602810945683) (lf 123709622395033) (lf 3244303)) (node (lf 819742003801809042) (lf 9150449853405433594024) (lf 1826975) (lf 3391835)) (node (lf 121506840682645) (lf 1630279) (lf 129758144512202) (lf 105563317338136)) (node (lf 15503532199) (lf 1712209) (lf 136905641074869) (lf 126458870415456))) (node (node (lf 10671480967) (lf 12148170901) (lf 121510733439131) (lf 3178789)) (node (lf 7969822186296669536392) (lf 103366643761306) (lf 133606435250403) (lf 3342691)) (node (lf 122606352326811) (lf 14564270279) (lf 139104127393965) (lf 131951865233436)) (node (lf 1908905) (lf 133605361361107) (lf 1693419988130267224) (lf 136355548954736)))) (node (node (node (lf 4764803079) (lf 15906218155) (lf 14832836821) (lf 1711436585662906428)) (node (lf 7748434236364146507923) (lf 1107986675685179542) (lf 53332555702301) (lf 3391803)) (node (lf 87421711769747) (lf 103916399599773) (lf 1108013067185733798) (lf 3449251)) (node (lf 53330676293657) (lf 1679437) (lf 1666395641519816786) (lf 128655075131446))) (node (node (lf 13356032135) (lf 131954281644200) (lf 8120967257) (lf 3195139)) (node (lf 2080563207) (lf 136902151184567) (lf 123709890863261) (lf 3342661)) (node (lf 6862900449933387776138) (lf 175926223011872) (lf 1117020816129196200) (lf 1785946)) (node (lf 368681) (lf 15906480269) (lf 66528306159701) (lf 128655746220096))) (node (node (lf 13624270987) (lf 133603213598867) (lf 1008925627771322520) (lf 3375385)) (node (lf 1253401) (lf 33539064487963) (lf 1585320401323098144) (lf 3244381)) (node (lf 8117288054694580748428) (lf 13490512007) (lf 1062978719843958954) (lf 128653061865496)) (node (lf 15503646887) (lf 16174948557) (lf 1117027414004367540) (lf 136354475212896))) (node (node (lf 1543675923) (lf 16443187381) (lf 120410684874907) (lf 3326245)) (node (lf 17044376608787) (lf 35738222026797) (lf 1892455) (lf 3162479)) (node (lf 122606218076303) (lf 15638077641) (lf 925803) (lf 100066161770526)) (node (lf 12550774955) (lf 133055538430163) (lf 136905775554793) (lf 12550774955)))) (node (node (node (lf 2617434119) (lf 15906349229) (lf 14832803989) (lf 139104664395965)) (node (lf 117108525703317) (lf 35737953558569) (lf 123709890978005) (lf 3350935)) (node (lf 102814874558611) (lf 139101174472885) (lf 66527500755017) (lf 3219847)) (node (lf 106113677910169) (lf 6241787981) (lf 135806129692899) (lf 105565599039546))) (node (node (lf 1138699) (lf 11289668611578937106450) (lf 8120901657) (lf 3293443)) (node (lf 87421443301523) (lf 106115288703129) (lf 9298167940976811344076) (lf 3162443)) (node (lf 8043618171440365453450) (lf 12953559201) (lf 59930565173323) (lf 1966192)) (node (lf 1482921) (lf 13624729743) (lf 139104933028083) (lf 138551351017536))) (node (node (lf 7453250302387237781643) (lf 1482805) (lf 51133398212635) (lf 3244315)) (node (lf 84628054252200188107210760) (lf 1414162721943142426) (lf 123709890896033) (lf 3408225)) (node (lf 8117414157133615890572) (lf 5436416071) (lf 139104396091627) (lf 86871887822876)) (node (lf 1384489) (lf 132506252353741) (lf 16712130791) (lf 133056342933606))) (node (node (lf 3422773267) (lf 1499191) (lf 999919527894007962) (lf 3244331)) (node (lf 32437539397651) (lf 33539064438813) (lf 6913024071) (lf 3359091)) (node (lf 999887088878010510) (lf 8560262142083443769480) (lf 1974385) (lf 123155906297886)) (node (lf 129205167038635) (lf 1744981) (lf 136905775456441) (lf 129205167038635)))) (node (node (node (lf 10134560903) (lf 1368207) (lf 188022394601542) (lf 139104597278908)) (node (lf 1237015) (lf 35737953542169) (lf 139103053766869) (lf 3506497)) (node (lf 120409073885339) (lf 139100905971869) (lf 136905372803303) (lf 3539325)) (node (lf 123705863938201) (lf 14027432139) (lf 135805995344051) (lf 128655343566906))) (node (node (lf 5033287691) (lf 100617462112403) (lf 136904298930389) (lf 3482023)) (node (lf 100615582834823) (lf 136902151184553) (lf 1843423) (lf 3424599)) (node (lf 85837127663781805736280076) (lf 1679561) (lf 130307900334283) (lf 85772107743256)) (node (lf 56628540153895) (lf 114362766901390) (lf 139104664576181) (lf 131956025983066))) (node (node (lf 10671480971) (lf 7852236853) (lf 1558296054712582170) (lf 3408159)) (node (lf 119309428072601) (lf 102816351084699) (lf 1013431976714698912) (lf 3514795)) (node (lf 1288047087694561294) (lf 7047094345) (lf 139104127639725) (lf 119857237147676)) (node (lf 12416524455) (lf 6107603027) (lf 16577781943) (lf 133056611369066))) (node (node (lf 12013707411) (lf 1396146124410372118) (lf 68725987057755) (lf 3277107)) (node (lf 50031738724379) (lf 68723839311917) (lf 128108608413863) (lf 3539315)) (node (lf 35736342749213) (lf 14698520779) (lf 1657386792527921232) (lf 133051511095326)) (node (lf 129205167022219) (lf 7852466261) (lf 1121531563521933496) (lf 129205167022219))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd123f7c5710e65 0xd941e047f186da 0x1c8432e47f3878a 0x56c3fac6990cbb) (w 0x1fe639086988fef 0x1f9c3e5843b0ea1 0x1ff6084815a8ff7 0x1f0c3c087a5030e)) (q (w 0x1a8632186a08fff 0x198c19886410d3d 0x200e07682e49003 0x1a74402c70f0e19) (w 0x2026084879a900f 0x1b62405c4e70a11 0x1c36386880d8e1e 0x134a407c5eb09a6))) (q (q (w 0x940044811830e 0x205632e86d49027 0x1a3240bc7210e11 0x206636a868d8e42) (w 0x11c240bc8170d05 0xa4c146481b870a 0x207e1b78530903b 0xe32410c39f0fe1)) (q (w 0x190c3324823867e 0x20960fd82228ccb 0x209e05f81cd051d 0x20a63df84810ecd) (w 0x61c415c0b10ff9 0x20be1788766905b 0x1d7a418c3470785 0x752419c32d05e2)))) (q (q (q (w 0xa3241ac22303ba 0x2ec0bb4837813e 0x15bc2b987d49073 0x20f6084815c9077) (w 0x134a41fc1870e61 0x210e0bd8841885e 0x19f2422c24f0011 0xa6c13c467d8e2a)) (q (w 0xda427f852e908f 0x212613785d289ff 0x57a401c2eb1005 0x942425c1850146) (w 0x83c30e484d84c6 0x1a3434c484f841a 0x13040cd817690a3 0x6740cf87aa90a7))) (q (q (w 0x1eac24d87b690ab 0x155c2c448578f52 0x137c203882090b3 0x12f423a847309ba) (w 0x1b3c38386a89043 0x73c285485b867a 0x217e2db85a490bb 0x57a430c5570a8d)) (q (w 0x6ea431c32f0fea 0x111c2704865856e 0x1c6c38e86d690cf 0x21ae1ea84e090d3) (w 0x5d2436c31305c9 0x17c004486f80d6 0x1b7636f86dc90e3 0x21d626888738d3e))))) (q (q (q (q (w 0x1a1a43bc3d909c1 0x2054268463d8c7a 0x1c6c38e869a8d0f 0x2243dc32f10f3) (w 0x2243ec119023a 0x1b1243fc1170236 0x220e36a88818e42 0x1a3a442c6410d25)) (q (w 0x221e32f868f8e3a 0x1c62442c8850d95 0x129c3e848899102 0x223608880089117) (w 0xc9e19c8211064d 0xcf4447c63b0d5d 0xf441a248918cde 0x225625684a91127))) (q (q (w 0x224a44bc4dd09c2 0xf3426f48938932 0x111c2208345095a 0xd1244cc4bf112e) (w 0x219244dc4ad0952 0xdfc23a4865857a 0x1c099489d8946 0xf341a24133826a)) (q (w 0x1a0e3908682826b 0x1a6244fc8070bd5 0x228e13e88a18d06 0x1a22452c23105a5) (w 0x198c13e88a78c82 0x22ae38786be9153 0x22be21188ad8cc2 0x1c2435dc7210d75)))) (q (q (q (w 0x22ce31e86609163 0xa4245ac0830199 0x128c1a248b7839e 0x1e2c21787929173) (w 0x22f635d86d49177 0x198a38dc71d0e35 0xa6c3e746418c82 0x5d2331c78b0f56)) (q (w 0x8940dd48bf80c2 0x8ec31a867e9183 0x1a9419e46358cda 0x6cc31d866e8cdb) (w 0x7e403182228c77 0x230e2ee86288cdf 0x11ca462c04b0445 0x2dc0b948c7810e))) (q (q (w 0x232e2db86009193 0xb8a466c2291181 0xcba467c2e500a2 0x7e400448d190e6) (w 0x494090800891a7 0x235e02f817891ab 0x7ec2a648d9824a 0x1ac263817891b7)) (q (w 0x237e1c3800891bb 0x18a2470c4e70a91 0x1c7436348e3897e 0x1174473c6bd11cb) (w 0x1f6c28f87e891d3 0x23b611687e891d7 0x23be2ea85b70bf9 0xf341e083a109bd)))))) (q (q (q (q (q (w 0x99414548f180d6 0x1dea479c1cf119a 0x143a47ac77d0ade 0x73c11148f7839e) (w 0xf041a9805511f3 0x1eea47dc0630786 0xbc43b648fd87c6 0xbc43b148ff85e6)) (q (w 0x7e411149018f3a 0x1dc433780089207 0x2416400815e8cdf 0x23160fc88c505cd) (w 0x241e3b080f50f71 0x1f762b985710fb9 0x1e743bc80f30ec5 0xc0c11e82e29213))) (q (q (w 0x18fe31f86f49217 0x1d843e884870f71 0x24361d4856c8deb 0x243e1a0834307b5) (w 0xb22488c02d0011 0x9bc2f982c983c6 0x24561a883c29227 0x94a48bc3b10b11)) (q (w 0x246617182e70112 0xe3237dc70f0df5 0x1c8437b491b873e 0xb92390c6990def) (w 0x21e4196491d8492 0x1c74342491f8c1e 0x21c2491c6f91243 0x1c242f6487180ce)))) (q (q (q (w 0x249e1e383c2924b 0x24a6131826b05c9 0x6ea385c71b0e15 0x2144169492b8416) (w 0x78c0dd492d865a 0x24c611181ef125f 0x17aa499c7150c55 0x10ec2f549358b5e)) (q (w 0x24e62d68780926f 0x2237cc71d0df1 0x24f6034893b80c6 0xca49fc4130139) (w 0x1a64197494186e6 0x24e649c87829287 0x18ae316862b0001 0x22316c36506a5))) (q (q (w 0xf0a4a2c0c30182 0x231c0bc4947805a 0x164a463c6270246 0x205c2f649498b5a) (w 0x18b41e0481784fa 0x82c100462d878a 0x253611581ba9297 0x6ea4a5c94b0445)) (q (w 0xa6c3a9494f8616 0x214416a49518532 0x255614c878492a7 0x94a4abc12908e5) (w 0xf4c1a2495984ca 0x190e321869492b7 0x24da34ac5ad0c1d 0x19c0bb4937853a))))) (q (q (q (q (w 0x144029855092bb 0xa740cb874a92bf 0x25863e782770cc6 0x15424b1c3850789) (w 0xcc24b2c04d009e 0x1c342f649678536 0x25ae2ab854892d3 0x25b60de81eb0445)) (q (w 0x187a4b7c30d0375 0x186a4b8c5ab05d6 0xa6c3b949738aae 0x175c2ea84ea92eb) (w 0x17742ef84ea92ef 0x22e624f88b892f3 0x16ac30f497b88e2 0x4ac239497d88f2))) (q (q (w 0x1884139861a92ff 0x77401581d49303 0x14411149838446 0x186c13985ce930b) (w 0x8cc16949878c42 0x262e13282509313 0xf0a4c6c40b07e5 0x9a4129498f87a6)) (q (w 0x264e2c285689323 0x2ec4cac0b70011 0x26662908588932f 0x1ada4cdc4150c41) (w 0x66c0b946b78e2a 0x224e24b8892933b 0x189c4cfc4dd09c2 0x268e1ea84da9343)))) (q (q (q (w 0x189c41cc0671071 0x269e184861e934b 0x1ed24d4c5d30b45 0xd3428449ab853a) (w 0x26be2378178935b 0x1d724d8c4990689 0x103c1a249b385f2 0x26de03583c0936b)) (q (w 0x14ba4dcc1b9045d 0x26ee2c4852f83ce 0x137a4dec2110645 0x11141a249bf832a) (w 0x248649086c69383 0x17f4301826f0ba1 0x26c624b89b09387 0x14b24e2c4370bd5))) (q (q (w 0x271e2fe860103d2 0x88a4e4c1e70c05 0x85c2b449cb83fa 0x4d24e6c61b0c3e) (w 0x84c486413587a2 0x274603583c4939f 0x18424e9c3d50779 0x1a92322c6450e32)) (q (w 0x24ce19e80011266 0x213412882650671 0x185c13985d293ab 0xb26164833893af) (w 0xa421ecc3d90689 0xe9c26e49d98496 0xcfc1a1845109c2 0x277612582e893b7))))))) (q (q (q (q (q (q (w 0x1372448c8910365 0x186a4efc4df06da 0x234426749e18822 0x278e0ef81ba91a3) (w 0x232a4f2c4150b41 0xe141de48cb8baa 0x27a624d861e93cf 0x27ae2fe81e90c01)) (q (w 0x133a31ac6350365 0x27be0ad89ed902a 0x16a24f8c0a502b5 0x141427549f38496) (w 0x27de11f828c93eb 0x9ea4fcc71d0cbd 0xf8c119845d1242 0xdbc1b2850e9243))) (q (q (w 0x27f644382d493f7 0x57a4ffc2170c35 0xcb2500c27b1166 0x227c1964a038602) (w 0x28161d6856a913f 0x191622c86450d89 0x134a4e9c4bf13a5 0x28262118a07917a)) (q (w 0x1b1a505c19d0671 0x117c3fe86c793f2 0x175c2ff49f98212 0x111c2208344941b) (w 0x28461518330941f 0xf624e0c43f1381 0x84c50243d987ae 0x9cc1714a058b12)))) (q (q (q (w 0x20542694a1384d2 0x285e079815a942b 0x27c40528431115d 0x286e23f845e9433) (w 0xf0250ec1dd0445 0x133a50fc0530096 0x288e22e8a219106 0x1b2c2c786df0df9)) (q (w 0x18e434b86b8944b 0x151a513c00106fa 0x28ae1c08a298aba 0x5d2516c24b0b45) (w 0x229c3604a2f822a 0xb9a518c27b114f 0x22cc13d4a3385d6 0x1afc40684ce9167))) (q (q (w 0x2036456815e8d7f 0x28540ad4a358842 0x22be457815a942b 0x7fc4ee4a378162) (w 0x28ee18e83389473 0x28f60e482b1051d 0x39a183c3071415 0x1abc19e4a3f8132)) (q (w 0x290627a827c8d5f 0x2262521c8790c21 0x16042fe4a458346 0x15b41078550948f) (w 0x1b0636f86c09493 0x280a525c3890011 0x1a2a501c6e10d42 0xf1c1de468b8d46))))) (q (q (q (q (w 0xf0401483bc949b 0x294617c82d2949f 0x9fa529c3d5149d 0x293c1a94a558d16) (w 0x2c40ad4a57877a 0x1b8c38a86a494b3 0xacc0dd46a5867a 0x1ab4369870294b7)) (q (w 0xa3a52ec33d0b66 0x22ac2104a5f83c6 0x21c1464a618db2 0x142c0ef860294c7) (w 0x72c2854a658a4a 0x16ec12085a294cf 0x1aa6354833c94d3 0x942535c3510a21))) (q (q (w 0x147c2fe4a6d85b2 0x29c61bc8a5694df 0x14b2539c5b70c35 0xe0452b4a7583ce) (w 0x29e61a2813514ef 0x29ee1c1849908e1 0x183a53ec1e10a59 0x9042d24a7f8b56)) (q (w 0x42422f4a818b76 0x1ab6356833c9507 0x16842d482690ba5 0xcf444786748ba7) (w 0x223e38185b08ceb 0x1b2a542c5290375 0x4b423b46cb8dbe 0x1b163fc86c4950f)))) (q (q (q (w 0x5523fcc0b104f5 0x127c30d4a8980b2 0x280e50184ce893f 0x2a2e2de84a90c35) (w 0x2a3626f840f09c1 0x268a547c89b0c35 0x21400449a3897e 0x2a4e1e384d29523)) (q (w 0xba254ac51f0b11 0xac1454a9781da 0xabc3004a99851a 0x2276261889c855f) (w 0x26da47bc5df11ed 0x131c4e849b7898e 0x27ce2ee89f293a3 0x29ba4ebc41513ad))) (q (q (w 0x17744ec4a6f8bae 0x2a6e02f89ca93b3 0x28f2529c4bf14a5 0x130c40d4a3d817e) (w 0x225e25f88969037 0x23ca532c5d714c9 0x18dc0004335866a 0x18e631c80008c6f)) (q (w 0x2317c62f0001 0x18cc00046318c62 0x18ce33381b28003 0x6ca333c6690365) (w 0x1a9c19e41b38cd6 0xcf6355833c8cd3 0x15d2335c6f10ae9 0x1c7432c45758dde)))))) (q (q (q (q (q (w 0x194638786508cb3 0x196a329c6df0ca5 0x1a8c32a465b8dbe 0x1a8e38a86e28cab) (w 0x18ba2bac7150ae9 0x1c5c333462f8e2e 0x19a638b86688ccf 0x18c2353c7070dc9)) (q (w 0x1c1c0d946318e0e 0x1aa638386a88367 0xcf2000c6f30001 0x1b4c359433d8de6) (w 0x18de36986368d57 0x19ea356c6d30d59 0x1a5c31c467b8d2e 0x7860f084fe8c73))) (q (q (w 0xcd227fc3a91325 0xc47d43358bbe 0x1ace0c28a188d2f 0x22369c3470779) (w 0x84c2b546df805e 0x1b9607f8a508dc7 0x2242377c2f10659 0x1a0228bc5170a32)) (q (w 0x22c421045198c6e 0xdfc52b46f18bd6 0x1c1e40285ec8de7 0x26ea387c0f514b1) (w 0x10244f247158ac6 0x168c20585a88e2f 0xef4027838c8e3b 0x1b8c2c448f38786)))) (q (q (q (w 0x264e04383f091f7 0x17b24f2c08d07e1 0x29461988a19900e 0x169254ec5890a26) (w 0x1409b4a9f87ba 0x2076118881c9543 0x1172551c3090c41 0x29c3784aa59112)) (q (w 0x2a9e363845c8de3 0xbe407f8aa50c1d 0x163c29b860a954b 0xf0a29bc71b08b2) (w 0x13e027800306a6 0x163422e4aa9871a 0xcb2555c60f0dca 0x219419c4aad8fea))) (q (q (w 0x2ac60608870955f 0x121c180887b0c1d 0xc4c30f487b8b5a 0x2ad6107856c9567) (w 0x108255bca490a8d 0x8c441b4ab9814e 0x1bc614e86f0906f 0x1c2419689710bd5)) (q (w 0x2aee36186bb0d42 0x1baa55ec5df0c51 0x82455fc5550d5a 0x2b0e27b858e9583) (w 0x22418c05b1061 0x293c0044ac5817e 0x39a563c46f143e 0x1a645084ac98066))))) (q (q (q (q (w 0x2a92566c65d1597 0xc540dd4aa5890e 0x2b4613581ba959f 0x11d2569c5c31399) (w 0x170c30d4ad581da 0x2ade1c28ab695af 0x2aaa56cc0ed14b1 0x1172555c48701fe)) (q (w 0x188256dc0f5090e 0x289422c4add84e6 0x2b7e0c688d0944b 0xd120edc1db0a39) (w 0x2782570c4b3096a 0x63c19649e1881e 0x2b9615881ba95c7 0x2b9e1b483650b11))) (q (q (w 0x174e2ed84e70ba5 0x16ca574c4e70a8d 0x16ce2f385ed04ba 0xa3a575c5bf0b45) (w 0x76c2f54aed8396 0x21c00441db8bce 0x1aa4367849295df 0x15641c185468d53)) (q (w 0x2bc62ab8ae68d9f 0x183c579c869099d 0xcb443984ce95eb 0x2be613481ba95ef) (w 0x142a505c8651415 0xb9a57dc51106d2 0x29842674afd8612 0x2b7e1788ade94c3)))) (q (q (q (w 0x2566174895905cd 0x216257fc68702b5 0xb9a580c36d06e2 0x22c1f94b038236) (w 0xe0c53d8b0588ea 0x29ee25e83430932 0x18a2583c3d909bd 0x176c4054b098bb6)) (q (w 0x151c0fb856c9017 0x148447d4b0b8aa2 0x9ac4f14b0d867e 0x1774125828a93c7) (w 0xc3418881ba961f 0x129425083449623 0x15441d68ab48943 0x19dc0f644a58a8e))) (q (q (w 0x21a430841b38366 0x2ad62b1861a8cef 0xa44147826304a9 0x2c562eb86289627) (w 0x142258bc5590a8d 0x110c1a24b198a46 0xe9c3f84b1b8896 0x149c4e147f1881e)) (q (w 0x2c142384b1d8682 0x2c7e16181ba960b 0x11ca590c2f30659 0xbcc1974b238232) (w 0x171415585fe964b 0x28a61c18a28964f 0x2ca62af83110c41 0x2cae2e2830d0c3d)))))))) (q (q (q (q (q (q (q (w 0x2822596c12b0011 0x22597c185014a 0x924148491d923a 0x2cce15586009663) (w 0x188259ac2730ba1 0x2ce62af8b378642 0x2cee29481e30c05 0x216259ec5c50375)) (q (w 0xc840dd4b3f87b2 0x9240044b41863e 0x2d1617988d09687 0x18ca5a3c23d0375) (w 0x16ec5994b4985de 0x28c0ad4b338baa 0xc6618c8ace9697 0x1802567c3a70689))) (q (q (w 0x11e456a4b4d856a 0x2d3e12582e495ab 0x2d462dd82450b49 0x29ca5a9c5650c39) (w 0x168a5aac3450ac6 0x1b4a4f2c5a113ca 0xbe455546d386f2 0x107c36984589557)) (q (w 0x295a369c6bb1102 0x206a5abc3bd06ce 0xdfc5824b59880e 0x1ad419d834a96b7) (w 0x10c03a8639144e 0x107c22c845d0032 0x1adc1be40438842 0x9642da433b8cda)))) (q (q (q (w 0x187235bc58f0b2a 0x139435b4b5d8abe 0x1054205881a8d6f 0x2ae62188ab896bf) (w 0x291a569cad30689 0x2b5c1a24b6196be 0xf2419d4ad79172 0x2d8e13982e48793)) (q (w 0x16ac3024b6584d2 0xb401180e696cf 0x128423a4b6986a6 0x107c00c834a96d7) (w 0x15e4305434b8842 0x10a2bcc5ad0bce 0x1341e0404387c6 0x2d662078b58809b))) (q (q (w 0x15e25b6c34d0779 0x1b5c36c871b100a 0xe0458b44cd899a 0x11d40458ac68af3) (w 0x133a563c3851036 0xd0425c470d8e1a 0x182c38585e6962f 0x16b4266857b0afa)) (q (w 0x1c2e2c6827a899b 0x1b4a5b7c0b102bd 0x4b400446d387c6 0x1ab44474b718256) (w 0x2dce1d089b4911f 0x97e12f83ff111d 0x16821ffc3890781 0x97c3054b758b72))))) (q (q (q (q (w 0x4ac23b425f8c22 0xe8c2c44b7787da 0x256e1e7895a96f3 0xd141e9852711f5) (w 0x29de19f8a7696f7 0x155c58089e10689 0xf14029817496fb 0x1b8e1d186e296ff)) (q (w 0x26ea5bccb7911f5 0x14844d646e38dc6 0x2e0612782e8935b 0x108a424c8490519) (w 0x22040214b83868e 0x10e26786d50d76 0x17233fc67f046d 0x17f202ec6310c8e))) (q (q (w 0x1ab438146478a46 0x249e1a38926970b 0x11ca5c3c3510789 0xd7c3364b8987d2) (w 0x2e360e98a6a9717 0x6ea591c3ed1645 0x1b0437e4b8f84de 0xd0c2b189869723)) (q (w 0x14941618602930f 0xd3458c4b938bae 0x2e561a185689633 0x1625cbc34f0785) (w 0x8560a78151042a 0x107a5ccc3e30841 0x16b444f4b9b87c6 0x2e7e42282e4973b)))) (q (q (q (w 0x2e8622c88e70849 0x57a5d1c88505a9 0x2c044794ba5814a 0x18025d3c33f06ce) (w 0x28c5004ba98b8a 0x2eb62df861e9757 0x16225d7c5bf0c39 0x24825d8c345075a)) (q (w 0xf344e04921814e 0x2ed624d89a29767 0x2cd25dbc2130c39 0x2ee63008339082a) (w 0x17425ddc3030375 0x2efe2ff8bbd8822 0x182a5e0c49115e9 0xe9402c4bc395e6))) (q (q (w 0x2f1607f845c874b 0x2bba5e3c5d90c05 0xc4c3ac4bc98056 0x2f2e23f84810f2a) (w 0x15325e6c47f1689 0x7e41734bcf83fa 0x2f4e350832e97a3 0x2342501c4911405)) (q (w 0x1e4a5eac3010922 0x7ec1744bd78546 0x11fc43a8b2497b3 0x2f6e273855090eb) (w 0x2bda521ca431649 0x253a5eec43b0546 0x41431c4bdf861e 0x9743074be18202)))))) (q (q (q (q (q (w 0x2c925f1c2fb065a 0x18da5f2c2f312a6 0x116a5f3c103020e 0xd1222dc4d11106) (w 0x2b7a5f4c4af0956 0xa7c1964beb8902 0x994174429f85da 0xbc44a142ed85ce)) (q (w 0x2fbe2408a2297db 0x16825f8ca0f0349 0x15a5f9c411080e 0x7ec1734bf583fa) (w 0x2fe62c288da97ef 0x5e25fdc4e717e5 0xf125fec123016e 0x101c1f84bff80c6))) (q (q (w 0x300e132861e9803 0x20425fdc5db17f5 0xfc5134811917a 0x301e0178222980b) (w 0x11c2604c58b13e9 0x142a238c4750116 0x101c2394c0b838e 0xf0a606c627081e)) (q (w 0x30463138c0f80d6 0x17824c9c4071325 0x1162609c4e90b4e 0x107a441c4cf1106) (w 0xb8a60ac46111ce 0x2e142d94c17848a 0x2e1615b83388b67 0x93c1724c19862a)))) (q (q (q (w 0x30762eb88ba9837 0x75260fc3150671 0xb40644c218a0e 0x2ba42738a489847) (w 0x30961b883449493 0x309e12285bb0b45 0xb8a182c3051775 0x5725ddc2e70112)) (q (w 0xd341a24c2981ea 0x102c2e7489d913a 0xc043ab4c2b8b32 0x30be0348008985b) (w 0x9f2618c3d30779 0x16ac149858f1246 0x205a619c5fd0c06 0x14242888513037a))) (q (q (w 0x254e4a9832e986b 0xca261bc2990e95 0x228c1984c3984ca 0x11d42048ace9147) (w 0x246c1e14acf88ee 0x6ea61dc9d11237 0x1444a54c3d841e 0x31060fc8958987f)) (q (w 0x6b2621c1cf051d 0xa644514c45845a 0x2dfe0308b7e9147 0x2b3a623c3710a1d) (w 0xd961e283c106ca 0x1542624c12702e9 0xeb425c4c4b870a 0x164a626c61f0c3a))))) (q (q (q (q (w 0x154c2a64c4f8466 0xe9c1ed4c5186f2 0x3156119827898a7 0x15a59ac6171669) (w 0x15b202bc20f0432 0x23fc3954219842e 0xfcc204847498af 0x1c0644a87950e)) (q (w 0x30c5484c598006 0x263a62dc28f0516 0xda41e1498f869e 0x142a62ec3d311f6) (w 0xf4c1a94c5f8a3e 0x1384255813498c3 0x19c48a4c6389ba 0x159e2b3862098cb))) (q (q (w 0xd4a633c34d1135 0xd9c1a94c6986d2 0x31b6293858898d7 0x17fa637c5d90c51) (w 0x153a612c84d184a 0x18741d0826514da 0x18a2536c55d0c36 0x118c30f4c7188d6)) (q (w 0x31c42a882d90c52 0xdc44f285ff109a 0x16840468a6d068a 0x17545f985b70b46) (w 0x157c188861c94db 0x27ac42682630376 0x16840468a6d0c02 0x29b62ea85b70b46)))) (q (q (q (w 0x31ce2a483a30aa1 0x14b40db81fb04a1 0x168c2d0808d06e2 0x2c42104c758baa) (w 0x31e6180876098ef 0xdc41a28c7518e5 0x18a263ac5d517e6 0x153a63dc5d5097a)) (q (w 0xb0c0dd856103ee 0x98c19f8383089e 0x153c6388b0a8a9f 0x21345f98a6d18f6) (w 0x16840468c750bfe 0x2fcc4f285d50b46 0x130c4f2454f8baa 0x153c2ea8bf31612))) (q (q (w 0x29b60f185fe8a9f 0x7dc0dd83450a56 0x11ac6128551184e 0x153c31489e50d9e) (w 0x168c2d0808d17e6 0x156c2a4446b8baa 0x1b3e10985488a9f 0x98c0dd8b0b83ee)) (q (w 0x234300884d13d6 0x17542d0846b0b46 0x309641f872c88d7 0x12ea638c0b11401) (w 0x31d626d84e10286 0x31cc2a4821905cd 0x232609188c88433 0x288a63dc42f1445))))))) (q (q (q (q (q (q (w 0x131c4ae4c7d87c6 0x31fe0f781ba92bb 0x173a640c8d305cd 0x320e310861d082a) (w 0x32160e680bf0521 0x321e05b812102f1 0x2a961f185ad1549 0x5da386c70d0bd5)) (q (w 0x8341724c8980d6 0xa041634c8b85d2 0x1442140c1df04c6 0x9ac1714c8d89ce) (w 0x32461a38510991f 0x31ea61fcc3f0445 0xc4448c4c7b87c6 0x325620483f09927))) (q (q (w 0x252a4cdc99b0b9d 0x152264bc22303e6 0x326e0f98c998abe 0x32760f7821105cd) (w 0xebc02c4c9f8376 0x323e1318c8e875f 0x1db22e6c99b0b99 0x6ea4cdc47f0902)) (q (w 0x328e1588ca18552 0x32963e1843b0e91 0x329e3cd84810eb5 0x1e52654c06502f1) (w 0x11fc5114cab88fe 0x32be15c81ba995b 0x266c3af84910f89 0x32c60f1892a9337)))) (q (q (q (w 0x2e62659c5b70c39 0x24fc07046bf8d7e 0xeb42b4493f81d2 0x187c30e81fb196b) (w 0x32e61378c8f196f 0x304a65dc1fb0aa1 0x16ac54f4c138bb6 0xcfc1a084ba953f)) (q (w 0x1bd64cd86f4997b 0x13a24efccbd13bd 0x169c2d281fb0bb6 0x32fe60d808b1776) (w 0x32d630e8cb50c3d 0x32e61818cb90671 0x169c660c4671929 0x331611381ba9987))) (q (q (w 0x22e425c4cc78456 0x105457083a71136 0x15cc0e787789993 0x33360f9854e9997) (w 0x17fc300837114f9 0xd0453e8602999f 0x29f666785d10822 0x9cc509805105c9)) (q (w 0xf645864cd184d2 0x2b744b94cd38682 0x33243104add8aae 0xc3430e4cc98c3a) (w 0xf6426d4cd58b8a 0x33662ab861c99af 0x187a66dc5810c35 0x11fc3ba4cdd863e))))) (q (q (q (q (w 0xdc41b3880a99bf 0x338e292850a99c3 0x1882378c4370de1 0x14c09c4ce588f2) (w 0x33a61c283c099cf 0x2e82675c89b1345 0x10dc3a24ba187c6 0x7340184ced8f4a)) (q (w 0x1d2a677c0650186 0x1f3a678c42f086e 0x33c667887530862 0x6ec679c2690515) (w 0x1f24218874e99eb 0xa2c042825499ef 0x7140dd4cf9851e 0x176421787b499f7))) (q (q (w 0xcfc507887699fb 0x2e645c8859499ff 0xcfc62e4b9187c6 0xcfc1c687f298bb) (w 0x2d2e0be8b4a9a03 0xb9417381f91521 0x1ae633d86b89a07 0x284a41fc83f0e4d)) (q (w 0x171c1a24d0583f6 0x2082684c5271a0f 0x11c02c4d0b893a 0xd12023c15102ae) (w 0xd0c2274d0d8b92 0x84c27f4d0f867e 0x2cd620a8b3489ff 0x2c9a1d2c0490749)))) (q (q (q (w 0x175c58c4b278bb2 0x344641f872c9633 0x30820cec19d1831 0x131c6324c19805e) (w 0x30762ef8c1c9843 0x127a540c5d91501 0x13145fe449f8b7a 0x28be2628a2e97fb)) (q (w 0x31b2632c4c30c51 0x17641574d1387a6 0x232626288c8855f 0x2dfa5d3c36d174d) (w 0x130c5634b7f898e 0x2cbe2188b2e958f 0x322265cc1b91971 0x6345ea4c89898e))) (q (q (w 0x29e625f8a7897ab 0x30ea379c33f0de5 0x130c1b24c3b898e 0x31c00280ca86cb) (w 0x32e26189e6818f 0x32fa4f3c5d5184d 0x1c6204c27849e 0x1bce26186f29883)) (q (w 0x30ea5eec18f17b9 0x83c2b44c3b80d6 0x140c2cf84ea997f 0x14c234838c9a2b) (w 0x26a638e89a89a2f 0x247a68cc1cd1625 0xac0bb4d1b8602 0x347e23c84729a3b)))))) (q (q (q (q (q (w 0x348624080ff18f9 0xd92550c0031541 0x83c1004d23870a 0x27da692c54300aa) (w 0x31844e84d278182 0xaac52d4c61936e 0x17640e78cce9a53 0x30ec68083529a57)) (q (w 0x34be02a862c9a5b 0x34ae2ec8d2b051d 0xf041a383791829 0x142c57d85309a63) (w 0x2676260899c9a67 0x138269ac11102e9 0x276e4ed84df136a 0x18a269bc4810e5d))) (q (q (w 0xf1c5634d39898a 0x34f605e81729a77 0x307a51dc1931475 0x19c4c74d3f8326) (w 0x316c0e680089a83 0x350e13985fe98b7 0x310a4a3c069128d 0x31cc2b64c438bbe)) (q (w 0x30c144456d8a92 0xe243164d45839a 0x2e643dc4d478006 0x151a3e6c7cd1a93) (w 0x20c0984d4b8b0a 0x2b6c444860e9a9b 0x353e25e84749113 0xb926a8c1170011)))) (q (q (q (w 0x17345a94d538106 0x86c4854d558aca 0x355e2d687929217 0x2eec17380530261) (w 0x356e0528b989ab3 0x136625f84d916ad 0x11da5c3c069170d 0x3bc31c4d5d8986)) (q (w 0xe242a840ef81e2 0x357e2ee85a481e3 0x2d6317864d0169 0x2d1a326ca7f0c01) (w 0x29fe17482e7061e 0xb86185823d05c1 0xa3a6b0c24b05c5 0xac1464d63805a))) (q (q (w 0x2e626b2c24b161e 0x2e542e74d67886e 0x35622e7ccb51906 0x941474b9588d2) (w 0xd3c1df4027804e 0x92c11e85d09907 0x35a60e682228ba3 0xb8a170c11b05c1)) (q (w 0x1b3c2b64d6b8422 0x35b60e7828a8d9f 0x2e6268fc3dd1a3d 0x2a7c3074d6f8d76) (w 0x21a434a4a9f88ba 0xe1452b4d71899e 0x2ef43014d738986 0xafc2eb8525141a))))) (q (q (q (q (w 0x2cd426a8604857f 0x10dc0538816966b 0x8cc13d4817853a 0x35d6647892e977b) (w 0x28b26bbc30d05c9 0x27fc30f4b6396c6 0x35e60e2828e93ff 0x2eea6bdc6270562)) (q (w 0x8fc1454d7d83de 0x3606079875e9aff 0x360e3cf85730f39 0x17fa6c2c6fb0cc1) (w 0x18126c3c5d50b6e 0x4246c04d899636 0x362e18482e29b03 0x1c8a6c6c3090c39))) (q (q (w 0x4243ab4d8f8316 0x3d43ad4d9181fe 0x1d1405287709b27 0x2c405287429b2b) (w 0x36660c287309b2f 0x2baa6cdc3170671 0x7dc64c4d9d848a 0x7de0fb8d609933)) (q (w 0xcb26cfc7f514b1 0x7b26d0c2990306 0x368e16882d30082 0x172a6d2c6271ad9) (w 0xf8c62744118822 0x313e2578a0e8b97 0x6ec5a3890b0515 0x242e31382250452)))) (q (q (q (w 0x222618084871111 0x357a58fc2bb163d 0x176c4714d5f8496 0x219e0cc88669b4f) (w 0x130409a8067172d 0x2e8e5d1845e9b53 0x5d2674c4c319d1 0x5c26d5c4c10336)) (q (w 0x2b8a6d6c0650176 0x22340ba4ae38546 0x123424486ae9b5f 0x36ce05f828e9b63) (w 0x162c67c4db583a6 0x29ae0e88a6a9b6f 0x70a6dcc24305c9 0x79c6994dbb802e))) (q (q (w 0x7e46b54dbd8a16 0x370631c8db09b7f 0x293a6e1c0691295 0x2f840ae4dc5870a) (w 0x37261c383c09b8f 0x294a6e5c1050c55 0x147c5064dcd870a 0x338e0e38ce29b9f)) (q (w 0x1bcc5bd4dd189ce 0x374e1c0854c96f7 0xe0c2a64dd58ab2 0xda42c44dd78ab2) (w 0x43c0b84dd99376 0x1c741f84171816e 0x6f413f4ddb8b52 0x1c6c4728a9e9bbb))))))))) (q (q (q (q (q (q (q (q (w 0x12740d08820953f 0x377e1e686f29043 0x26860d18a0f1341 0x12f41a1849916b5) (w 0xce413681508933 0x16ec15c860096b7 0x2b421c8dc09bc3 0x378e0de88468873)) (q (w 0x24ca1e6c3cd141d 0x1014037801106ba 0x1344307839b0072 0x4f40ae815b099e) (w 0x190436e8719027e 0xb4c349868d0cb6 0xe617c80f30922 0x1be084847f15fd))) (q (q (w 0x39407080211281 0x136a09ec26b04e2 0x12045e2465b826a 0x379e29d85909bcb) (w 0x6ea1fdc3fb0b69 0x14a430245b595ba 0x2c6c3014de98586 0x37b625e84729bd7)) (q (w 0x37be583843f09b9 0x1ac0b888391b5d 0x104c0ab4171898e 0x37c62db861e9b5f) (w 0x37ce34c868d1311 0x314e3f98c530781 0x20f26fac68f1311 0x4046e54df78cca)))) (q (q (q (w 0x21ae25f886a9b97 0x183a6fcc2b90671 0x220450d4dfb88fe 0x37fe4e084e09bfb) (w 0x137c27084af1381 0x380635184e4895f 0x1652701c5c312b5 0x1c14272859107f6)) (q (w 0x18cc31d86a307f7 0x1c1604682508c67 0xfea2dec5bd0c3d 0x109c26d43fb8dce) (w 0x169c0458cc28dcf 0x381644d84dc9987 0x229423f8109153d 0x7cc2a648a58212))) (q (q (w 0x29a62ec8a689c0f 0x382610582130a99 0x1a343fe883705a5 0x42419786990cba) (w 0x9bc135861c906f 0x383605c80089c17 0x232c6c3837114e9 0x177c0f48a6694eb)) (q (w 0x994135828a83d3 0x383e50784da94cf 0x1db2708c1c519f1 0x1f4a3b4c7690b5a) (w 0x1d62709c83b0fba 0xf8c4a44e158536 0x146628c823a9c2f 0x38663f6847f0f85))))) (q (q (q (q (w 0x1c2419686090bd5 0xebe1d781548c13 0x2c0a70dc3e30b25 0x189c4134b0383f2) (w 0x189c63287be904f 0x387e03482229c3b 0xb94174820d0651 0x18c432b810c9c43)) (q (w 0x18c62b987e0821b 0xefa03bc0770a31 0x1ca228cc6bb1706 0x22cc52c46578162) (w 0x28725c1c0b11167 0x15842a64e2380c6 0x38963328a588ac3 0x31da713c08b1801))) (q (q (w 0x8f41944e298d76 0x377631e8ddc9c57 0x1cea716c56f0f7d 0x10bc2674e2f885e) (w 0x2466881ba9c63 0x27be07a89ee99a3 0x1ce2719c5250a1d 0xdc42274e35848a)) (q (w 0x38de30085ff081e 0x1d0a71cc47f0d7d 0x1d1a3a1c95117ae 0x1d024d5c9511356) (w 0x1c8a5ebcd97014e 0x71452f4e3b8862 0x189c54c4a5f8c4e 0x171415d86009533)))) (q (q (q (w 0x16dc4f24e3d8c4e 0x374e2ae8dd29c7f 0x27b2720c4c70e4d 0x18824f6c70f0902) (w 0x390e57083450ac6 0x1cea722c3b31539 0x328c1464e478536 0x12044f74ca38c4e)) (q (w 0x392614d872893df 0x18c43ec4e4b8e76 0x337e66f87828c63 0x1efa726c04b0261) (w 0x1aba727c76701ea 0x30a2245c48f0916 0x2d1c6514e518cca 0x394e0e58cf89947))) (q (q (w 0x1e2272ac51f0c05 0xe645604e578162 0x1b0a1ccc60b0c1e 0x140984a5594aa) (w 0x2d1c6bb4ac18006 0x1409c4e598376 0x4243954e5b8006 0x397e29486029cbb)) (q (w 0x12d619084b50acd 0xc862af83211965 0x2bb22b3c55719a9 0x17443004aed8562) (w 0x130c26387748ba3 0x398e0c687249cc3 0x397a732c0bf1c19 0x180272fc6270586)))))) (q (q (q (q (q (w 0x1cca733c2bb0b76 0x11fc3ed4e698ae6 0xa6c21785ec9cd7 0x385670a876a9cdb) (w 0x2a5257bc42f15ed 0x155c3be4e6f8ab2 0x1f8c23f87bc9ce3 0x39d66c387389ce7)) (q (w 0x16842d1808d1099 0x168a73bc627109b 0x1c1631385a10e0a 0x324273cc5bb0bfd) (w 0x12043ae4c91837a 0x39f62b18a949cf7 0x110c58d895b1cdd 0x41c1bd84609cdf))) (q (q (w 0x2bb63138aec86f7 0x1c92728ce510d99 0xc5c65a4e7f8302 0x9cc2d14e818372) (w 0x1c9a2d1c62704ca 0x20f43c14e7f9cfe 0xc0c5c24e838f4e 0x2e1618b8b849d0b)) (q (w 0x6ea743c181142d 0x2a647064e899d0a 0x27b2706c627051a 0x16fc65a49ed8302) (w 0x6740dd4e8b8372 0xb9446781309d1b 0x3a3e71b861e919f 0x3a463a8818f0f61)))) (q (q (q (w 0x3a4e0c381850e8d 0x3a560c3818f0e81 0x33e274bc1850e45 0x189c0e585251b0e) (w 0x6140c0873e9d33 0x1d040c587569d37 0x10ec3d24e9b9d36 0x3a7e1558ba89d3b)) (q (w 0x1c9269bcd370e49 0x83c5744d8f9b1e 0x10ec3f6420f97b6 0x3a743a24ae98eaa) (w 0x3a5e74b87269d3b 0x1d52750c47f0e79 0x10c43a64ea38862 0x3a9e5338cf89d4b))) (q (q (w 0x26a734ce690e69 0x26e0a68153082e 0x232c5f9852b089d 0x22b43fe41539b0e) (w 0x351a754cb990a57 0xde44fc496592ca 0x3a0e74187c49d57 0x3ab63d381090f89)) (q (w 0x1cba757c1090e5d 0x1daa72ec15b1cba 0xe63d287ed0072 0x3ac63f0856f0fcd) (w 0x394e0db85df1ca5 0x32d2759cae10c49 0xc6c5ae4eb5976e 0x173618d855f0b9a))))) (q (q (q (q (w 0x27da5aecca70f31 0xbe46b849f78172 0x176453e8cf89d6f 0x285c3fe875e94fb) (w 0x72c0f3850a99f3 0x10c43a84eb98bbe 0x3af608888be9d77 0x1cfa75fc4310e89)) (q (w 0x148c2274ec18862 0x2aae55587c29d87 0x350268bc3a11a2d 0x9dc5eb4d41898e) (w 0x258e261896297af 0x219a607c4c7181d 0x175c6e848678982 0x17360dc85cc9ba3))) (q (q (w 0xafa6a9c0851aa5 0x8f45b142bf836e 0x4f60db813c96c7 0x3a626aac1b91aa9) (w 0x2e541734e998566 0x36a61a08da8972b 0x1682696c4c71a59 0x28ba762c4e70bb6)) (q (w 0x17746b24a2f8326 0x28b62ee8a2c9acb 0x2d4242ec5df10b9 0x17745b14b518baa) (w 0x3a660db8e9896c7 0x280a0c0c18113dd 0x3fc5f749ef831a 0xcfc1d389ba9407)))) (q (q (q (w 0x188430e84150972 0x187c4c38d0c8973 0xa9c6cd4ec79172 0x1b3432182d29b37) (w 0x3b2e10382d09d93 0x14de47286f90a6d 0x3b3639d84370e45 0x1f82767c0a5142d)) (q (w 0x30c4ae4ed18ade 0x3b5607f876c9da7 0x36be2558daf09b9 0x3b5e391817d0e49) (w 0x110626e8441160d 0x2c1e3b180ff0f75 0x384a76cc49b09bd 0x1f6276dc6290bbe))) (q (q (w 0x3b7e3f38edd8ae2 0x3b862ef81cf1a65 0x1f2c771c5710f8d 0x3b9e217879a9dcb) (w 0x19fa552caa50ec1 0x1fbc39b40018002 0x3ba604280c48cff 0x1f6a775cabd0cfd)) (q (w 0x1dea776c7e30ae6 0x15cc3eb4ccb9996 0x8b477547df8fbe 0x183424887689dd7) (w 0x39fc3984eef8c22 0x351e0318d469de3 0x1de2779c5710e6d 0x1e743a687631d9e))))))) (q (q (q (q (q (q (w 0x3bde21787d09deb 0x133a77cc56f0e69 0x15cc3b24efb88fe 0x15cc3de4efd8ec6) (w 0x5f43b04eff8f76 0xe601c87ce9e03 0x1534781c21d0781 0x38460db8e109e0b)) (q (w 0x1fa4783c5710fb5 0x3c2e07982d29e13 0xa9c60f4f0d85f2 0x3b5e76b8726983f) (w 0x3c3e3d085710f39 0xf74788c4791035 0x1f9c21787ca9e27 0x3c5e77387a49e2b))) (q (q (w 0x1dd278cc4810f85 0x188278dcd911b02 0x12c418e84df09fe 0x1c1e27987069e3b) (w 0x3a543b94f1f8cc2 0x15c43d84e959d26 0x2d8c4d44f218f5a 0x92c2ee8a3909d2)) (q (w 0x15344e783c096c7 0x3c8e0fe838900c6 0x11c2792c5710ef1 0x2bcc6fd4f27870a) (w 0x12942384af388fe 0x185c23a44a5870a 0x13a402a8a2d1bb6 0x28b651c82e505d2)))) (q (q (q (w 0x28e617383111cb1 0x1afa794ceeb0e59 0x92c5164f2b8902 0x7d472c4a2d8bba) (w 0x1c51641f59472 0xf7423c8a60945b 0x1d1a51cc47708ea 0x5dc3ae80bd0316)) (q (w 0x62e025817b0222 0x298608880bd0e7d 0xba2078c0f11c25 0x2a4a72cc1fb0492) (w 0xd1c44083c30daa 0xde4549cc1508c2 0x1a841984c158c5a 0x2942797c6e11e5b))) (q (q (w 0x294679784d30afa 0x11ca73dce7b0f51 0x61c3bc4f31894e 0xc4c48e4f338f5a) (w 0x3944a080e09e6b 0x27c478f86b29283 0x55613381549e6f 0x16a2060c0c111b9)) (q (w 0x3ce62ee824d07da 0x6b2516ca2d16c5 0x1840ba8179017a 0x3bf25b1c4c91dd6) (w 0x64469e4f3b8902 0xb8450e8cc49a7b 0x19fc5b181f900be 0x153c71542e18e4e))))) (q (q (q (q (w 0x7fc4b582e905ce 0x1eb42b987ae83ff 0x120407a8c7a8a9f 0x3bac0ff87df1dfa) (w 0x2ffa0ffca2d09d6 0x2e6c22c834706f2 0x133c36a86bb1102 0xc4c5814b6387c6)) (q (w 0x10bc5b1847f1dda 0x7fc4b28a2d0fbe 0x28b427582e10cfe 0x7fc4b28efe83ff) (w 0x38a0ffca2d09d6 0x15402642e18352 0x259672c8008809b 0x2e6c2c784f70fa5))) (q (q (w 0x1b5c35d86f70a6e 0x16b41f184cf0daa 0x10bc77687df08fe 0xbac57180b48fa7) (w 0x3d407c8019123a 0x1aec5118b9b01fa 0x1b5435f83e30d42 0x133c3ef8efd0dc2)) (q (w 0x25942a78f3b04ee 0x1f4c79a8eeb03fe 0x230c21781ff12ca 0x34f43a740b58e5e) (w 0x34f43a640f98ef6 0x284407c85730ef2 0x1b0c35086650ffa 0x2a4a07cc42f1732)))) (q (q (q (w 0x2a40848063144e 0xdc2b9877b015e 0x4240318c14806f 0x27c46b80370ef2) (w 0x120423e8efd01f2 0x153c3ef8b6307c6 0x1ff201bc42f1b06 0x6ac0a840f9959a)) (q (w 0x2d4775803681fb 0xf042c2854a806f 0xdc0fe838900c6 0xd1201bc67f09d6) (w 0x15cc3a741518e2a 0xde461803683ff 0x2bca2a5c5571bb1 0x1f6c2d68a2d85e6))) (q (q (w 0xcfc1d189ba9527 0xd1c571c8f3077a 0x1b5426983c71736 0x20f4330865d1156) (w 0x31ee0848c1500b6 0x19fc2b980c10ef6 0xdc0048d83085e 0x1de269ec0b507c6)) (q (w 0xf8c69e80c118f6 0xdc6c187df0012 0x31ee05a842f0cfe 0x20145cd84f30bcd) (w 0x133c36a86d90d76 0x1e8c3d385ad08fe 0x163a69ec42f0f3a 0x1b5408486f71272)))))) (q (q (q (q (q (w 0x29326ecc4cf1446 0x1b5423084d306f2 0x20f432f865d11ca 0x337c0848c1500b6) (w 0xf8c1a384f71bb2 0x42402d8c14949b 0x133c23f8cdf1d06 0x1b0c35d86650daa)) (q (w 0x240608a4d1736 0xf8c01b8d3d085e 0x2a4c3d64dd9816a 0x3bac69e842f1bb2) (w 0xe546024a93816a 0x2bc41e8a830c22 0x1994440871b0ffa 0x1b8436a86d70efe))) (q (q (w 0x11fc17984cf0182 0x34f454987b30fd6 0x14cc217800900da 0x3bac05a803718f6) (w 0x301656e894c9527 0x1e8c1f1888308f2 0x13ac2ab854706f2 0x2204541877e9bb3)) (q (w 0x220c36a83e30182 0x37646028479099e 0x155c2a383790012 0x10bc63d8a93044e) (w 0x13ac33f8037016a 0xd0c1e78150806f 0x1dfe1518f36816b 0xde39788c3006d)))) (q (q (q (w 0x2a1a48ecbd11239 0xe2e72c89650716 0x8ac64e8b4705d1 0x2a4e0038a8700aa) (w 0xba4149821b0511 0x1f7c1248087173a 0xbac79484730012 0x1f7a5e8c037123a)) (q (w 0x2f4423c8af50b5a 0x2a4c776891d05d6 0xdc1c580370cfe 0x1f7c6b88eec8717) (w 0xe2e217838a9527 0x2f462ab83850a8d 0x31ee175847911a1 0x89c48e830d1299))) (q (q (w 0x2f0a1c5c67f0716 0x151c23a855308f2 0x1edc2d6854f070a 0x2f0c67e86289787) (w 0x39a5e1c4eb0f66 0x256c47d837506e2 0x21c1f48081068a 0x23ee1bf83870012)) (q (w 0x1d3267ec5730e9e 0x11cc23a8cfd11f6 0x2e7423c82930546 0x1f7c6c182f31526) (w 0x8742a848fb9dda 0x23ec1c283651527 0x298a47dcbc309d6 0xe2c47d4a63811a))))) (q (q (q (q (w 0x10bc775867f006e 0x2f0e1348c0291f7 0x2b746154c0384aa 0x371c35a4c2b92e6) (w 0x33f61e1834b00b6 0x641a3879d0ef2 0x371e1ee8421083e 0x6ec18f81a90279)) (q (w 0x1d3c30f82890456 0x2942d582310526 0x1dec2c785950bda 0xf742b984f709e6) (w 0xd5467e413d813e 0x241f4834512b6 0x237409e8779070e 0x107c04f83470032))) (q (q (w 0x1aec37b88050842 0x1b8436a86d90cca 0x360c23983dd08ea 0x57407986a88033) (w 0x1c4c02d84010cca 0x13dc09e83c30b1e 0x114c210841f068e 0x1dec6c183dd0c0e)) (q (w 0xdac073413d8ae6 0x87c1e1436b86ce 0x1d3c67ec36b0b1f 0x376614982a30512) (w 0x4f427986f71249 0xd546ec8abb083e 0xfa404080c1068a 0xe1c004808d010e)))) (q (q (q (w 0x11cc1ee84750ae6 0x10040ed413d8a9e 0x198433486e9100a 0xd2c6e386b10d56) (w 0x33f43a641db87ba 0x2aec14982a30512 0x3041a2835503b6 0x23404383e90102)) (q (w 0xe5c09e83870012 0x6426784d3078e 0x15dc264854f0fbe 0x30ac23a8473085e) (w 0xe2c7758473130e 0x19fc47d8629044e 0x2b7c77e4019806e 0x11e4253854f1b06))) (q (q (w 0x23ec217801917a2 0x19fc77584eb0716 0xef200cc8c3006e 0x1f4c77f403792b6) (w 0x1edc248875c8103 0x153c5ea8efc8183 0x2f0209ec11d1dda 0x153c77e85ad11fe)) (q (w 0x4643ef8eed1b06 0x10bc5b8813d0012 0x20600c8eeb0102 0x1f1209ec3e31959) (w 0x154c175845f1dde 0x15442a48bbb06f2 0x1b5c440871b03f6 0x45c4cd84cf0daa)))))))) (q (q (q (q (q (q (q (w 0x13ac4af80ed0012 0x2cb400c8081085e 0x204275801912be 0x13ac4af801883b7) (w 0x2f343f5438b8102 0x266c51183e30f66 0x1ecc09e87b68d57 0x16c6fb86c2827b)) (q (w 0xf8c5268c15083e 0x2f343ed87eb0f06 0x34f4355810f027a 0x1a84592413d81da) (w 0x154c306871f0d57 0xa2410d85490fa7 0x16b4179889f0526 0x1ea43e087c50f32))) (q (q (w 0x22404084eb027a 0x76c1c580090106 0x4f621780191dd6 0x1edc3ae80c11d6d) (w 0x2f021c5c7970f66 0x3c4457a47b38602 0x1ece3d9875b11fe 0x1da63d98bd50ed1)) (q (w 0x7ac267881905a9 0xe1440d855108f2 0xe2c3b487a711fe 0x3b4004808b0232) (w 0x4f421784eb12be 0x64775808103b6 0x3bf42408b628103 0x2408d8eff0fbe)))) (q (q (q (w 0x257c004413d8032 0x4f62758019027a 0x3bf40edc48118f9 0x12e21c5ceff0fbe) (w 0x13ac2ab896b05ba 0x132409e81170716 0x20400c80ed0cfe 0xa4c144413d885e)) (q (w 0x645b8813c8717 0x360c5f58efc827b 0x4f4775854f1dfe 0x18b225cc019111a) (w 0x339c09c87698096 0x10bc09e80190972 0x360c6908efc8973 0x10bc0878eff0fbe))) (q (q (w 0x1ece09e80190972 0x1a841c5c38b0661 0xd1c20f86c3043e 0x15cc3bd47c195c6) (w 0x199441e877b8ef2 0x1f041e384d30dc2 0x153c1f18c1500b6 0x3b477f87df1b06)) (q (w 0x3bac09e87b3085e 0x6425c80890106 0x6ac02344b98cfe 0x6ec70582888f67) (w 0x224041822b0436 0x25ac4af82270012 0x13ac00c84b90aae 0x1da225cc67f0102))))) (q (q (q (q (w 0xdac1a9476980a6 0xdae15482890b1e 0x1dfe2b9877f0e9d 0x1dfc3a68acd1de9) (w 0x1f4041808906d6 0x3bac2a781190376 0x4f4113822b01da 0x24091877b0cfe)) (q (w 0xdae25c80190ed2 0x256c2e484ff0c35 0x2b7c23c81bb06d6 0x2408c822b1dfa) (w 0x360c2a782270ed2 0x4f433f80191dd6 0xdae21780810972 0x2b7431081190645))) (q (q (w 0x151c11384690012 0x12e41b5855712be 0x3bac2758081027a 0x6646180190cfe) (w 0x206044808b0b51 0x2f409ec18f0e45 0x34440bd81730e5a 0xdae00c84c91dd6)) (q (w 0x5dc0c6818f14c1 0x62e0bd804b0316 0x43c25cce630e59 0xdac688818b0012) (w 0x6600c84c91dd6 0x2074169418b8e76 0xdae34f8693065a 0x27023bfc19502ed)))) (q (q (q (w 0x68478e47c186fe 0x206e0a089e89033 0xba240ec1cd1b85 0x4b4543488d83f2) (w 0x48c5c448fb800e 0xffe03083fe924b 0x26220f4c1e91ca5 0xe1c47d499b81da)) (q (w 0x29366ac855091f7 0x1c92530c9b109b5 0x31640bc4a878312 0x2cb605d895c95bf) (w 0x2d8e18085ad123d 0x20d25c4c19909b9 0x175448c4bc183f2 0x304e60985a497a3))) (q (q (w 0x38c074826d0139 0x3a61d48546813b 0x1c8a3dece2d0f79 0x26ac3c34a87950e) (w 0x305676a87c49357 0x1c92615c29d0e9d 0x42422e4cad82fe 0x33f63fe86c719cf)) (q (w 0x1dda690c2f317b9 0x34f674b874b1b32 0x36663d581830e95 0x1d7a6e3c56f0f61) (w 0x1dca6ecc77502fe 0x5f63ae874702fa 0x2e8a6fbc1830e7d 0x1fda5d1c0ff05f2)))))) (q (q (q (q (q (w 0x1cc23fbcda10146 0xa4c3264e2b827a 0xe9c1d689ba8c9b 0x38b61d08e08874f) (w 0x37da452c68f1149 0x8a40dd4df782fe 0x39660ce88cc9ca7 0x2c5a454c8a902b5)) (q (w 0x38ac3964b17867e 0xbc45568a169cc7 0x3a5e66489ba9d07 0x1ec26c8cd9105a5) (w 0x1d0c198482f905e 0x1e7c2b787a09dab 0x1d040c487568f3f 0x30b661687828313))) (q (q (w 0x5f60be8df70311 0x31fa0c4ca870e59 0x2c0c5cf4df7848a 0xb9c6fb82e4973f) (w 0x2d3c0288d509bef 0x35445cf4eef9ac2 0x71c7194b9f9606 0x38ce05187229aa3)) (q (w 0x3bd63b3818d0f95 0x29d274bc5571d2d 0xc440fb4a7583c6 0x32b665687269e23) (w 0x24b201cc0390f01 0x310c14882930462 0x94111492d839e 0x3c7612482850012)))) (q (q (q (w 0x23126b4c0251ad1 0x2f5c3b74f298422 0x1f045ab4bd79b2e 0x2e8a3e0c4bd07aa) (w 0xbc6b14b57890e 0x358e45684249747 0x76014801d06ed 0x2f12014c5d51bc1)) (q (w 0x1ff46c94377910a 0x7ec5264d9382b6 0x378613782c4949b 0x3cd6198887309a5) (w 0x18ea1ebc3d71cf9 0x33cc30042a18542 0x3cc0ae4e7d8556 0x3cee0f18e109e6f))) (q (q (w 0x33ce1558cf31b9d 0xefc288854509d9 0xc00380c49e7b 0xfe403c89329e7f) (w 0x100c038893280f3 0x3d062e18a6e8807 0x56a7a1c2131529 0x1c605080d500e2)) (q (w 0x32a050c01500f1 0x3cf27a2c36d06ce 0xa3a79ec21d0436 0x7ec0e2828b1e3a) (w 0x3d260e688249e8f 0x1ea27a5c26f1261 0xf746af4f4d9732 0x3d4670f893a9e9f))))) (q (q (q (q (w 0x3d4e124808305d1 0xf127aacd690189 0x177c288491b9236 0xa340e68b429eaf) (w 0x22c44e24f59851e 0x6ea7adcd670b5a 0x7e464e8f5d943a 0x3d8645e84229ebf)) (q (w 0x3d3a7b1c3491265 0x73c7ab4f4f8b56 0xa3410689e29ecb 0x92c4ec89dd169e) (w 0x16b44e249dd8bba 0x135e26b83c293c7 0x8662a4855b0431 0x189c5a7c2a90519))) (q (q (w 0x9fc64884249ecf 0x3246313863d1156 0x29b6313852914d9 0x8cc7b4c0f31705) (w 0x3db61198b829ed7 0x397a7b7c8a70845 0x1b045cd4f719636 0x3dd61f184609ee7)) (q (w 0x11827bbc26b0c3d 0x2a4c6744f798d8e 0x17645a64a93870a 0x1341c68f02969b) (w 0xc0318d2e9e07 0x17542fe4d2f8402 0x319e63388f29ef7 0x256c1a28a9514ed)))) (q (q (q (w 0x16046644f7d9a26 0x17e430e4f7f8c0a 0x175c3234f818b06 0x10d442d84948c8f) (w 0x12564438a58886b 0x181242dc1b7045d 0x3e162948f8383c6 0x18127c3c1a901c9)) (q (w 0x744c74f898576 0x3e2e4568420803b 0x304a7c6c36911e5 0x25e62d385a512f2) (w 0x304e3a380a70f0d 0x261a4d5c7431355 0x175471f4f8f895a 0x12c40ca84dc9c7f))) (q (q (w 0x21de43b8e049f23 0xf6466b86130b11 0x2cda702c5c30bde 0x175c59d4b378aca) (w 0x336e66d86049f27 0x3e5630282bb0349 0x17144ad8f430375 0x3d065378f411f26)) (q (w 0x17f42b281e31679 0x2a1459ec5890c06 0xf8c22e4f97844e 0x3e6e6c0872a9f33) (w 0x3e027cec8b90c3d 0x3e5c2e2860104d6 0x2e843cc4b3d967a 0x27f467c47a38f46))))))) (q (q (q (q (q (q (w 0x2f5c0be87a31b02 0x2da455088dd0e4e 0xf0c1a38c69005a 0x7ac0dd8cd5043a) (w 0xe341a2896b082e 0x11e457082eb0422 0x18741bc804f0742 0x17dc2c18a570c36)) (q (w 0x175429385290bde 0x2cf431389770bb2 0x105e1db822282fb 0x36622f7c9050a9d) (w 0x17de0bd8e95112e 0x17bc02d84170781 0x30643938bd70bee 0xaec14988f3036e))) (q (q (w 0x16242b18f030bb2 0x5f4302862710b2 0xe3220bc5c5167a 0x1ac1e08d1715be) (w 0x9ac15d861f082e 0x189c2ec85c50c0a 0x16242b18859167a 0x15944a6441782fa)) (q (w 0x5f42c484170f47 0x184c7c2417d9e82 0x3e1220bc1bb118e 0x263c0dd83450b86) (w 0xf041c384170012 0x1ac59e86f30c4e 0x249220bc17d1e82 0x20d2492c3451172)))) (q (q (q (w 0x1814494820100d6 0x2409189250a4e 0x5f437985d90c4e 0x17142ab8f41167a) (w 0x1846e44925882e 0xb44d7841a95bf 0x22e47ce83c304e2 0x35045278067068a)) (q (w 0x1bcc20b85c5124a 0x2cf4313817d15be 0x344c56b44179e82 0x9ac2c186048837) (w 0x170c7c2861f0376 0x106c1a288b90aca 0x345c04749258de6 0x16c2f749af88ca))) (q (q (w 0x35722f7c9af0782 0x241f98a1f070e 0x2f5c06385f70bde 0x9b413582bb0c3e) (w 0x1714302829304c6 0xd04293801d0f46 0x155c20b8727124a 0x5f4379841b0aca)) (q (w 0x2cf431385d50bb2 0x15cc3e4401d9e82 0x8440dd417d8f8e 0xf4c2b28cc8882f) (w 0x170c30f45ef8376 0x17de1e9895b15c2 0x17be00e84170bdd 0x14a44ad85c31f05))))) (q (q (q (q (w 0x1e62294c01d0bde 0x161c30245c39b26 0x1e8e2e285ef84d6 0x24a42e1ccf90b85) (w 0x1b843328aff01da 0x1e6a492c3c709a2 0x15cc17887c90ace 0x1e2c3a589070fee)) (q (w 0x24943d587c70ec2 0x3dfc15d82ab17ae 0x1c9c3d185f71f3a 0x34441e985290b8a) (w 0x14a600e8f4107aa 0x1e2c3a589070fed 0x78c16245678f56 0xcb42a745f784d6))) (q (q (w 0xc442e1865d0d32 0x17dc1618b410376 0xa4c175847912e6 0x159430d45f784d6) (w 0x2f5a3d1c4790376 0x34442fb87a30586 0x106a2fbc72704d6 0xf541e785f70b0a)) (q (w 0x11e4701861f19b6 0x1764523861a8837 0x14a423c8e030836 0x6ea20dc01d1e82) (w 0x84430b8f850bde 0xf4c2c28cc88a53 0x161430d45298a52 0x380c66d86290be6)))) (q (q (q (w 0x246a294c529098e 0x14a420d45ef8006 0x176474f4529803a 0x38b410686208be7) (w 0x18022fbc56512d6 0x60c3fb47a3991e 0x10dc05284208fef 0x26be1188b82924b)) (q (w 0xe4c1be86b903d9 0x339c2308205008a 0x190c36582d705a6 0x4242ca86ff0dfa) (w 0x1ae60c189f086fb 0x1a84332832d1006 0x9942d246ff8306 0x3572401c62704e6))) (q (q (w 0x2fa42204a47870a 0xaf41834ad799fe 0xc1e1358d42857b 0x180a59ec2b91cf1) (w 0xfc266dc5fd1bc2 0x16a438e808b08da 0x11b612285a305ca 0x22622d1cb1b1195)) (q (w 0x2341294cf98332 0x36060e88e1e9a87 0x88a4dcc1b71371 0x284c30e4d999ea2) (w 0x7ec4b54dc9861a 0x2b5e0cf8ad69bc3 0x33541d685831b11 0x14326c4cb2b0b8a)))))) (q (q (q (q (q (w 0x33044bc458f8b1e 0x309c0db82451bee 0x57c05680ee9983 0x14d422f40ad82ba) (w 0x7ec2744e038c22 0x17942e54e2d85c6 0x1a2c0588c77177a 0x1b2437d88ab0d9a)) (q (w 0xcfc7c646fb87c6 0xe845544e798c4e 0xef2554c62714ae 0x20cc3d443a18742) (w 0x26ec29f8a569067 0x3a7e4bb862709d2 0x3d06214842d0d5d 0x14327a8ccb10671))) (q (q (w 0x134a7bfc5db09da 0x22f45cc4f818862 0x207a45ec43109a6 0x14342c38f8383ce) (w 0x3e363138b151f0b 0x1ac41a85070445 0x3e7e56e87949f2f 0x2dca7d0c55711b5)) (q (w 0x3e8e1e083c306ce 0x117a1a4c3490c55 0x11e424d87bf1c9e 0x22da7d2c65f11ca) (w 0x13c42ca48b78bbe 0x1a0435882370696 0x4240838be70c5e 0x108405480af18ee)))) (q (q (q (w 0x8de5cd835b07c6 0xa14111804b1e39 0x13c65df8bc686b7 0x1dd2317cdd90f51) (w 0x1a065cd84231cae 0x2efe3d2829b0f2d 0x20ca5f3c0f50ec9 0x1e82317c7990c5e)) (q (w 0x1eaa419c7bf0212 0x175c72a4dd99d26 0xb944eb84729cab 0x1754313859b0b32) (w 0x129c4f481a68b33 0x3c324ebc6190c26 0xa9c48549e9910e 0x7e4711490b919a))) (q (q (w 0x3d1c47b8e129d27 0x79c7498009005a 0xa2c14782490456 0x9260f18627038a) (w 0x108c749c8a71779 0x14a27a3c0a71e3b 0x22845904fa796fa 0x131c3144fa9977a)) (q (w 0x3df62ac8f7c9f57 0x3eb61c481fd0aa1 0x256c45c8b5f12e5 0x79c42c4faf87a6) (w 0x3ece1c287f29f63 0x20927dac3970d51 0x284c48c4fb783ba 0x25dc2a44fb98c3e))))) (q (q (q (q (w 0x39360448e4c9f77 0x38407283731369 0xdce35d8ab881cb 0x26d60588d6316dd) (w 0x1742278c5d909e1 0x13c4296834106e2 0x174611e824b0bb2 0x24aa7dec23d198d)) (q (w 0x2d0c11e8d690492 0x1ddc0c18dd89f7f 0x37ea6ecce950e96 0x31ba43cc32f10f2) (w 0x2e643974e959f7e 0x29fe08d8a7e9f7f 0x240a262c4c512ad 0x3aec3e5495780c2))) (q (q (w 0x23e40f385d09f83 0x8f412584f100c6 0x3a540fc8fbd0506 0x3ef666f87768ba3) (w 0x3a5263ccc790f55 0xefa462c285118a 0x388c0fa4fc38756 0x3a5446282d905b6)) (q (w 0x7ec2a441f58ba2 0x13ac2a48e1285b7 0xa2c6d2822d0436 0x189c2df8e0b04d2) (w 0x174611488c10c3a 0x1c5c2d0846313c9 0xc5c72944638c4e 0x17462e8831b8636)))) (q (q (q (w 0x1f5c3bc82370f75 0x3c3c2b8857f05ae 0x190c35d86f70c7e 0x1b8436a86db078e) (w 0x2b842678d331906 0x33c40f585430a82 0x35a401381a713ae 0x95c1148553017e)) (q (w 0x366c147816b02f6 0x9a474082410462 0x11e448585d1045a 0xa9c313828b1786) (w 0x15fe03189ca846f 0x3a046bf82370012 0x189c145822d04d2 0x1afc3df4237854e))) (q (q (w 0x2fc78a89d70c7f 0x8dc3f2857f0012 0x5ac04f8d7f02f6 0x3a041208d9b051e) (w 0x11e42e8822d04d2 0xa9c313828b1786 0x9d430983ae846f 0xa340d3808300f6)) (q (w 0x2411f8d2713ee 0x1574709407b8c4e 0x6ec1168237039e 0x3eb21d7c5d10452) (w 0x15fe30f85bf09d6 0x9d40a380d9034d 0xa340b5857f0c26 0x13ac07840d98c4e)))))))))) (q (q (q (q (q (q (q (w 0xebc2b480d90482 0x8b410d807b039e 0x366c1538237039a 0x174418d82290376) (w 0x39fa03dc5d10426 0xc9c1328f67017a 0x363c0bd82ad0672 0x36460f88c081b3)) (q (w 0x3d9a06cc17b0452 0x3c400441478482 0x73416b84eb03d6 0x8c4116823f0482) (w 0x27c146828f1886 0xa9c31381090ffa 0x133c37086430cca 0x364729842f1c82))) (q (q (w 0x3a84485807b0e76 0x366485872b00f6 0x3c632e86d51c61 0x1efa06cc22501b1) (w 0x89c3df41a78ae2 0x1d2211bc7bb0ae2 0x8fe2618e61174a 0x272c12084ed1dc1)) (q (w 0x189c0e78da51cfa 0x15b470942ad854e 0x34ac275807b0436 0x310c11682690482) (w 0x894313828f051a 0x387203dc2a70e62 0x1cc406c87330ae2 0x11fc67e40d9845a)))) (q (q (q (w 0x1df43f2832787c6 0x1cac2b888ed0f7e 0x2a044c98b32875f 0x27c398890b075e) (w 0x5ec03d822d02d6 0x3a3a1d7c0d90986 0x189c2f985c501ba 0x15a41d787328ad3)) (q (w 0x1ec153833701b2 0x2403182ac875f 0x1ec0db882701ba 0x73c313822d1afe) (w 0x320a06ec2a7075e 0x3cf2156c531103e 0xabc291844f121e 0x23dc7ab8545055a))) (q (q (w 0x3d54013802d1296 0x6dc48580c51e7e 0x904134822d1afe 0x1ec0b580dd1b4a) (w 0xa9c1d781cf0c4e 0xcd466780d8804f 0x8b419c8a6704e6 0x233431382a7004e)) (q (w 0x3b3c4438d90804f 0x1d2c3b087770f72 0x18c548407b8f36 0x376053842281b3) (w 0x20c0bb416b8862 0x9ce03584c710de 0xf3c01b85011d3d 0xcfc1a185790702))))) (q (q (q (q (w 0x4d45cb8a78854f 0x351c0fe88f8855b 0xabe03584c7128a 0x2e5219ac0030ed1) (w 0x362c57e8bc30286 0x13fc66443af8612 0x15a63f983c10a03 0x345c55183a3197d)) (q (w 0x233413482e50ad2 0xc2411281fb196a 0xf141cf83c28ad3 0x15fe2db8eb4873f) (w 0x226a2e8c9e9142d 0x225c76c84df174e 0x16346fd46db87aa 0x12fc013471799ce))) (q (q (w 0x3be439b40279dd6 0x7d60fa828e8ed3 0x8367a9820d1aa5 0x1cf4392843117a9) (w 0x1f5e398872d0e46 0x23161e9834d1821 0xa2a476c1b91925 0x338a0fac5d903ea)) (q (w 0x30c0bc48f78bae 0x7d2485c12900ca 0x5e20e4c1c90566 0xf7471449939aa6) (w 0x27a6656872c93af 0x14a2551c5d71aa1 0x131c4374529845a 0x2bf62ef8d6c90df)))) (q (q (q (w 0x261a4fbc2a913ed 0x131c46b49878946 0x26fe25889be972f 0x39e256fc4c315bd) (w 0x131c6544ba586de 0x23ee26188fa9823 0x135a60fc5d91cf9 0x176467944d7897e)) (q (w 0x11b6313846c9907 0x1b6a5e8c5d917a1 0x13c52b46db897e 0xe9e19f83a6809f) (w 0x3e9a1adc2df06b5 0x1ac6964c93845a 0x338e0928f5e997f 0x38120a9c5d502a5))) (q (q (w 0x19744a14cf38c4e 0x34ae0168c6a9a4f 0x3e421ffc4c707fd 0x13044df4d2d8982) (w 0x2cf62ea8b3c937f 0x7200cc5e30031 0x130c252401d845a 0xa9e31382a6894b)) (q (w 0x862671c05f19c5 0xaec6c4421983f6 0xab625f82ac9a8f 0x2dba496c5df1259) (w 0x15aa6a8c10d0076 0x16642d3456b842e 0x2ec65445998b52 0x32a629284e88b53)))))) (q (q (q (q (q (w 0x217a6b6cabb0841 0x10bc386485f8baa 0x2236096888c9aff 0x38c24bac9750edd) (w 0x2bdc3bb4d8990e6 0x19d40e14af78ee6 0x362e588861e8ceb 0x20026c8c6990661)) (q (w 0x68426e4d9b8536 0x37ee07682d49b4b 0x33f2702c0ff0ec1 0xc5c5d64e1d87c6) (w 0x38a6792877c975b 0x39e63ba8e170f01 0x39f674d8f010e95 0x3bea74acbc30375))) (q (q (w 0x1b1c0ae496992d2 0x24dc3ca46c788ba 0x3a6e3e887ed0eaa 0x3a7e3a282a30f49) (w 0x302a750c313173d 0x7c41114ecf83ce 0x25d43c041f19296 0x2efe5df87849db3)) (q (w 0x1e443d8829b0fcd 0x37c410b8a729dd7 0x3c0614d8b2094e7 0x233a49fc1a9127d) (w 0x9141818f25984e 0x9bc1358f249e7b 0x16fc66e4245848a 0x3c96565875499bb)))) (q (q (q (w 0x3d4e69e819d1de1 0x3662521c2f31485 0x73c05c8a9103fa 0x15427aacc4315fa) (w 0x13261ec547187a 0x221416b404d87aa 0x3d5e1f1823308c2 0x3d7e13f88a70849)) (q (w 0xaa44fb88270011 0x48436f4f918c4e 0x8cc3f546df904a 0x1fae16a82d705e6) (w 0x3e9e2a2821b1f19 0x3e9c11185030a91 0x1ac60789d10b0a 0xec61d88d4a9f4f))) (q (q (w 0x352e3c680b10ef1 0x1fc620787f11761 0x344225cc4b90e61 0x29a42354bb18452) (w 0x22b42e14fc58b76 0xa8c3c04fc78842 0x1f045304fc98e82 0x2bf41208cc694c3)) (q (w 0x3f3644289889f97 0x271a7e7c3e30de1 0x175431449c78baa 0x2e6c06884249fa3) (w 0x15c473840d187c6 0x153a738c7790ef6 0xda442c822d1daa 0x5ec26a889b003a))))) (q (q (q (q (w 0xcc200ec3d50db6 0x230c2a787df01a2 0x1a841a3801d004e 0x12fc36488ab0d9a) (w 0x216477f86db02f6 0x126c1ea889b06d2 0x226c578874e803b 0x3463a687510ae6)) (q (w 0x3fc46e8d031b05 0x74116845f034a 0x186477f8efd1a2e 0xd3c1b48ae710b2) (w 0x11e41ea86db1136 0x33c1bc849b0962 0xb9c6c1401d8e6e 0x1b34350832f05e2))) (q (q (w 0x345c2a780f508be 0x39c47818eff1dfa 0xda457388590c32 0x5ec0d181991136) (w 0x1cdc25f83d50db6 0x12c423c801d01a2 0x1fbc1bc849b095a 0x29146cd8f20803b)) (q (w 0x1e4451b843701a2 0x1f9447788c30fce 0x393c61486c707c6 0x11e43b387bf0efa) (w 0xda41a3849b0962 0x12fc3f9806b00b6 0xd9c44b817b003a 0x360a068c7ef1136)))) (q (q (q (w 0x30a45dd865d17da 0x8b473880090a9e 0x3bfc77e89b700c6 0x2b9c42c86191e06) (w 0x5ec02d889b18d2 0xf5436d8a530782 0x126c25684b1097e 0x303a00ec0d1003a)) (q (w 0x394422f40d187aa 0x1eec3b1877901ea 0x1e5c4fc8856869f 0x117a26ac47910c6) (w 0x3fc19786c78d8a 0x1d5c3b887730d93 0xbac04f84d50eea 0x3724049861d01ce))) (q (q (w 0x13ac00485971c16 0x25ac47181bb034a 0x1a410e8227045a 0x1b6c1ba817b01a2) (w 0xe2402d889b16fa 0x21647d8855706f2 0xf5447989d30786 0x11e42648607097e)) (q (w 0x7424d84ad0962 0x1df47d28c2881a3 0xd3c2b887670f7e 0x303c24d84b108f2) (w 0xf0c02d83bd06f2 0x12fc00e889b07a2 0x226476b40d181a2 0xf4460780d102f6))))))) (q (q (q (q (q (w 0x76258801d1136 0x1ebc3c789670fc1 0xd3e659873881a3 0x233a26ac4c11711) (w 0x393417145979aa6 0x130439347e585ce 0x2bc634c86ee8fdf 0x56a456c8ad1249)) (q (w 0x16dc4f54aa7954e 0x26244b885ca9713 0x1ca24b8c6f90d1e 0xc741644bed804e) (w 0xa643d44cb3804e 0x72c0fa4d178e92 0x1456089588397 0x18842b28eda9c9b))) (q (q (w 0x159618884bf1652 0x12fc2b28abd0039 0x1e0421b87408acb 0x39462138efa9c9f) (w 0x1c8a6dac5df1b69 0xad46da4e718306 0x3dde1378f769db7 0x2f127d2c2f11a4d)) (q (w 0x239e1f18b9911ce 0x2c725e2cd7b1945 0x357c39c4b1d8b16 0x11142eb8a789fa7) (w 0x1c2c2104a79887e 0x3df27eac6bb0d06 0x2e245684f7d8686 0x2027ebcdf11196)))) (q (q (q (w 0x12cc2de4fd989ce 0x175442686008967 0x1e2c5c187768b7b 0x20d401785ee909b) (w 0xbe263806b0446 0x17be5ac8f450689 0x2e5a5acc3610805 0x176c6464b97943e)) (q (w 0x3d164228bd8991b 0x305a7ebca731fad 0x270471b4c178606 0x16dc2ea85a31196) (w 0x36ce15a8db28b47 0x1cb40c18ad70e45 0xf8c37d8ce69fb7 0x3f761c48bfe8df7))) (q (q (w 0xd127efc5ad0b95 0x1cb25fdcbfb19c2 0x38dc6014ce1804e 0x3762601c1f50516) (w 0x3766013817b1da6 0x3f861f1810908c1 0x30c6084fe386f2 0x3d260348f489fcb)) (q (w 0x1eca5c6c5df1719 0x10341228a670686 0x131c49883f10812 0x92c6af8c8511c6) (w 0x9c2ee88c31aca 0x73470f81ef00d2 0x7340348d651e96 0x1d3c2b9874c8f67))))) (q (w 0x1a6432e86b9190b 0x47c65683310ef6 0x24c449482a901da 0xa8c79a4cad8526) (w 0x1d343ec87c71abf 0x1acb 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(12,8486502173637977514081),(14,139103657795805),(19,1581239),(20,1121529912375124149),(23,8634112174269348003999),(27,1085489570215706822),(28,5111781306086415294320222111416352),(33,284758249333429941684174258208),(35,66498447197157976790245524),(38,1085491220153983115),(39,1035949974046179467),(43,8744666513181148037259),(46,9896611364870),(55,309514329630138465305336471574),(56,708186330525489717430808944659),(59,34456525915544701768908806),(60,28110587807869520008265734),(61,37222805907832693445564009224830599200),(64,1108019114163789971),(77,465519862336850895076083253388),(78,534854175943384603354314457224),(80,230281935322067132098109628426),(86,123623216840921568749264910),(90,9335169526511208865992),(96,9298023790046486437952),(99,100066162573463),(101,129207314809030),(104,96723216208178772049739808),(108,98416425296006),(110,1540279455770402841),(114,66800678634040638034854036),(116,1058470171273437386),(119,1841989291971141638),(120,1292599620019126304),(124,299608994967800718893835821078),(126,4543804502870635771214118203359380),(134,27202970889757340920266758),(153,981886983952629915),(154,15101231313),(158,83569393803297),(163,8966122023157207605398),(168,76473708761179823500034248),(169,626472924476808986261361860760),(170,66497856869826268782346380),(181,1540284403572727833),(184,87971601817753),(190,128658297323616),(192,3579078226246335963158),(196,105563586494497),(197,9150621010532305518689),(206,106115020071065),(211,131956025909338),(217,3910943954999190028298),(228,1121499123834757255),(229,9187518983037966016681),(237,34760196392146835175874586),(240,136355079839911),(244,8929264587446643253417),(248,1053944578997272718),(250,1121499123901980838),(251,8966176069101918019757),(255,128653061840920),(262,842273747243294867),(263,1094503917571096749),(266,66498447071048940483936394),(268,9298217483319410794650),(283,126458468343898),(287,10552541996447690915854),(290,73450287164279707019755676),(292,122608097353897),(303,7707625170669437038695704552898632),(313,10738720915),(320,1116998273120755879),(335,11806208973589042167833),(336,15089729417609763717145),(339,135805861191885),(342,8671005666267070840967),(343,129204898488471),(350,869297543762387097),(351,9298280542513239957673),(356,74960522106096258303393944),(365,129758144512187),(368,4543794599349214674518097890803848),(374,102816485294234),(386,106115557187752),(387,1121531562716274869),(396,106115557032093),(397,16980123837),(400,9335174031210683146397),(403,309519770017737199617038344214),(410,126458736631947),(413,3911088087781599674378),(414,220457719136328),(420,1751956884660830218),(421,12619041175976855355464),(423,1139547610761625714),(429,842273747645980823),(434,120410080493710),(437,8681480432176133911903036615426074),(441,1860039977921339417),(443,11621863147636018077725),(445,12765628834200420605963),(446,284758249185828961997027688479),(453,96720817879233314876301344),(460,7707625169460437423097580949741640),(463,122059549622414),(464,999920627271442630),(466,13624508557),(467,1117025214175879373),(471,626459019985033346628990541982),(472,1085496717980868807),(484,279806488991762427003938603018),(486,123709622460569),(491,9335174030110903509197),(492,132506252378321),(509,8276139231400080858977336694308914),(511,129206576210059),(513,28110329535413350150782982),(520,1135043461982863577),(523,12685050024),(525,9335174030109896605854),(538,307038147393940323536577200153),(540,20771641845889830796681256536807456778),(544,8892344075504718184601),(557,240188176272891670371462545434),(561,1099011914909606109),(565,9187577560622870315190),(566,1094498969231777973),(568,999920078253801619),(581,1837521980522823709),(586,1418664121339207706),(588,133056008249549),(591,1139544312226996437),(592,121510733349021),(594,9298240006267967594643),(599,9187491980683265704093),(601,1139544310683238557),(602,139101979648157),(604,123158188490785),(610,990912328639144095),(614,37783396492999085485949016),(618,1013430876934234265),(619,1013431425482104974),(620,1035951623917617313),(632,76171514204269010885206196),(639,15906717905),(640,1139539362612576444),(651,36573880323514957748928556),(652,15237947464666787282966),(660,139104932995288),(661,12654876294568583880726),(663,136355080093896),(667,1032479775976032704315389599826),(677,76473708761182573487063239),(679,128658297061440),(688,1058458625931321514),(690,1139534413333717165),(691,37222805922695227471906260298668179487),(692,76473413527685908584030350),(693,1135037413930401981),(694,9298240006267967209642),(698,213862528663654),(700,132506923581645),(703,9335174031211019190460),(711,8560329705974868345030),(715,65893393987040002270527639),(716,73450582456313818746601626),(721,9335174031209743876280),(724,999886538786676871),(729,7626493056676983223126425174900808),(730,9335137998014611030184),(734,75264635376617605148655798),(737,86446239720617418101612566),(741,13651113095329869160503),(742,9335169527061300125869),(743,626472622208523650349258932396),(744,37781108803955435071840278),(745,76171477315286115515269330),(759,129207314882764),(761,1139547609419407541),(763,9335137998015013953709),(772,8357145076113027251948350610014240),(789,213856219643910),(790,1035949973643051142),(791,792347518684199853932508037176),(792,136355147202680),(793,61479310120983581885907971940762877992),(794,34456525915544702910005266),(795,222652312666118),(796,224851335921670),(797,224853617901608),(798,3449143),(799,4868318081494279149040043334828054),(800,3514655),(801,3547451),(802,37782916774058281973399612),(803,1121530463137759433),(806,940909694565930950099722534969),(808,3449113),(809,3514649),(810,3547417),(811,12214067223),(812,3416349),(813,1013431976714764500),(814,3383583),(817,9150593972441799458873),(818,3547423),(819,216057524879400),(820,216059672625224),(821,217710819360870),(822,213310893555784),(823,6125030681486037565470),(826,30830707795490583943110662),(827,1589839395187032124),(829,3350827),(830,3186995),(831,1966310),(832,103371201177208933120147526),(833,3383607),(835,1292586425543950368),(837,3547447),(838,3383611),(839,3416379),(842,14020088512500852293692),(843,999913479908810891),(848,3547457),(849,3187043),(850,195168951697480),(851,3252579),(852,37480131907821365445066780),(853,1950127362490720288),(854,222656742391880),(855,224306009833544),(857,436887648842498073),(859,61816607172050968150277726847409750098),(860,1288065229636452377),(861,3383639),(863,34760196396652087828807702),(864,3514711),(866,2842945),(867,1445706064028319770),(868,227808473021317093269264662557),(869,3514715),(871,1135039063265132714),(873,124829782166391139915751512),(877,139104395993248),(878,3514721),(879,71031734548761352311259274),(881,623996742093032377856596467912),(882,11585118278274758623261),(883,1013431976714698841),(887,11806208973589243494429),(888,544999332089618457),(889,126458535739597),(890,1135030266030686301),(891,3383667),(892,3416435),(893,36574249208860683188756511),(895,130873119857243647092449305),(898,73753441132048326315131060),(899,15532703502249109282872),(901,93696068076206599713513494),(902,36574286124867380446691360),(903,10551947467966671740957),(906,76473708761179823231574216),(907,517286689366230118061172669833153459150879),(909,3416445),(910,1108019114164265138),(912,3039553),(929,1116992773347090489),(948,1966314),(957,128658296782878),(959,8302034719708286206094),(975,131957100331066),(977,75264709168092000109895850),(985,8966099507358228168839),(990,131957100593242),(992,9187564042676491477209),(998,103372086810108639601950742),(1001,71633467020638500919140384),(1003,1135030264285855896),(1006,16108044391),(1007,133056612319346),(1010,65893393987035604224016527),(1013,777502515926371432365142917146),(1015,15101321246),(1016,1085495068377948360),(1017,122059348320398),(1018,2629919),(1019,2398346975798534291481),(1020,1396146674501828639),(1021,9150666047626010296409),(1022,10551947470165694996502),(1023,5801383230797183359292692140400662),(1024,157784281120800),(1025,1094497319091937461),(1026,3449209),(1027,3088705),(1028,8264979067335235330075),(1029,1094503917638443206),(1030,1544752266454679566),(1031,36574286124865180886564896),(1032,12654903332112488210463),(1033,83022926962826),(1034,2892063),(1035,544992733207773209),(1036,9335106467319795687581),(1037,76473561115163589048770715),(1038,1053944579668131975),(1039,1117024664621293736),(1040,1013430325634900122),(1041,1053962173196869770),(1042,129205166981262),(1043,1004403884255551623),(1044,8855419025868775497821),(1045,10551947470167238508575),(1046,86441775180659589822996511),(1047,8855301932278463569979),(1048,122059749908495),(1049,8855419042361449373723),(1050,1035927981263011974),(1051,4989928379744481791789851662876703),(1052,999887088878035079),(1053,16108011627),(1054,10551947470165694996494),(1055,123155906043937),(1056,1585333595798110240),(1057,1585355587641417808),(1058,1094477525801844870),(1059,11437526296992653131814),(1060,623996742277549348292310483094),(1061,10551974489564368805902),(1062,554652149554246332428383944730),(1063,139104596893867),(1064,2629947),(1065,1013416029701980302),(1066,725165861937872960),(1067,8154325639884241059904),(1068,1139543212648366288),(1069,131954281717932),(1070,127558852821175),(1071,1139547611231568050),(1072,1139543212648317130),(1073,2398346963154150539278),(1074,106115288629401),(1075,1013424278857834649),(1076,3121505),(1077,132506252411040),(1078,1139513522008596634),(1079,10738720922),(1080,10671505551),(1081,2892097),(1082,37782510941179012280967200),(1083,9335137992517187469472),(1084,37783211944481458322112544),(1085,37783396492986988710068253),(1086,120407060603014),(1087,102814874558598),(1088,3383643),(1089,29319845736440270149992480),(1090,2842939),(1091,2580767),(1092,37783211917454912755327005),(1093,8265136760946588352608),(1094,120409074057355),(1095,36272091640008665385730100),(1096,3099395317540793450536),(1097,123709890978001),(1098,139103322218705),(1099,139103322177696),(1100,139103321718937),(1101,139103322218696),(1102,9335092953221707653274),(1103,36574286084320138514333728),(1104,2629943),(1105,2398324448454615703574),(1106,8458373944668930638387599567708191),(1107,2810167),(1108,16926990787607296603275286),(1109,3449175),(1110,1292599619011993625),(1111,3246942226541063651350),(1112,3088727),(1113,16926990841650492131721238),(1114,819742004003135622),(1115,127005875388566),(1116,139103053766856),(1117,1117015865104736310),(1118,34760196392142437129330710),(1119,999887088878043275),(1120,12953485480),(1121,16309272759),(1122,1112521614615453855),(1123,9113682484737734762638),(1124,986376289995923603),(1125,1139547611231617208),(1126,1581236),(1127,65893393987040002270527634),(1128,3579082729848245288992),(1129,102815814008966),(1130,102815008776326),(1131,999886538786652299),(1132,999901932284985483),(1133,129758144315579),(1134,10671571094),(1135,120410147537030),(1136,1094504467595583658),(1137,2015457),(1138,3416411),(1139,34760011924706099892297750),(1140,1544785255830536218),(1141,9298280537558256320614),(1142,9335142475223409205418),(1143,1139547611231748312),(1144,1013431975707672735),(1145,8634076145474074149062),(1146,131957100101662),(1147,136904701657257),(1148,127005875323022),(1149,133055605334155),(1150,1035947768780996691),(1151,1134992872366907451),(1152,8486340029205837258813),(1153,102815478431883),(1154,2398328948755641057294),(1155,8265123215508995563547),(1156,8486340030308973068315),(1157,8191340759862054477959),(1158,1135039063399211180),(1159,131956429463761),(1160,109411541598346),(1161,1112523810551546008),(1162,1040453573673074823),(1163,1085497268139286727),(1164,8929070911221921120426),(1165,8634076145473402552458),(1166,846779546565034118),(1167,37783211921949166198521888),(1168,284754017687061764280986845209),(1169,3039543),(1170,1540297598517370905),(1171,122055320805447),(1172,102816753819802),(1173,12080996520),(1174,571983612040409045366091284506),(1175,12416614572),(1176,842274847224807566),(1177,3099395317538511470598),(1178,13872496542212319518776),(1179,13872496542762679066649),(1180,9298275992726473170974),(1181,9799065734),(1182,1196175),(1183,37222278560237887510804367992631214216),(1184,55616786528941771532173446),(1185,226503757889568),(1186,100615985488010),(1187,122059750563975),(1188,13651153631026661179442),(1189,1053944578527314058),(1190,16174710956),(1191,851283145454321821),(1192,1116976274834137143),(1193,2398346977998295793690),(1194,6863008486290155315225),(1195,102815478571147),(1196,8929066404872709161106),(1197,16174973137),(1198,87971601760391),(1199,129207784136843),(1200,74961665682618988334882871),(1201,129207314727054),(1202,8670811988389457379462),(1203,1441218405574565920),(1204,309521583664748077786442694688),(1205,1139543212648317098),(1206,9529810983),(1207,1139514622124327080),(1208,1032518465439183130982259023898),(1209,1139544862318485724),(1210,7084369466306188484638),(1211,16712130787),(1212,9150684072475383972018),(1213,9335052420824927125704),(1214,139100838338653),(1215,8191345281055680061587),(1216,139104060407989),(1217,1035927981263085710),(1218,91269868142731),(1219,9335169527061702992077),(1220,11585073225236054728730),(1221,851282596369686674),(1222,134706416476306),(1223,1085489569477017735),(1224,1103514961828012178),(1225,67102319806644185816260750),(1226,716156463526002822),(1227,87421443301514),(1228,1085497268072218825),(1229,11585253399457786454071),(1230,1013416029702013078),(1231,1013431976647655584),(1232,9113705002738891890841),(1233,132506252443864),(1234,1112477079562297479),(1235,1139544860908855483),(1236,76171477328801312108085426),(1237,1116998272919207993),(1238,1108018014988288201),(1239,6604186610205869727770),(1240,123709890977992),(1241,7084252354570109820987),(1242,3025581310300999901198),(1243,13960298655),(1244,16107700405),(1245,9150670557827942711496),(1246,864795044787683484),(1247,1139534414742806685),(1248,136904298930380),(1249,76171514222288910174322900),(1250,1693419988129873945),(1251,75264635376625302669820104),(1252,1121531561642492073),(1253,129203757498507),(1254,9335151511563212128460),(1255,138554573168849),(1256,13557612703),(1257,132506252296390),(1258,7121280982050149761170),(1259,1860102650486775839),(1260,1094477526070509718),(1261,74961702850853658038632600),(1262,1094477526070411414),(1263,76170628670473784838586524),(1264,139104060383445),(1265,13872514559911175585817),(1266,9076897096180008960212),(1267,1121529913046163637),(1268,105563720744993),(1269,1121531563521802409),(1270,3579078226247946592285),(1271,4612122915974116999197),(1272,1288047087694594073),(1273,1094498968359362743),(1274,133056142303399),(1275,1107986125795041427),(1276,27808651491856696322809878),(1277,1108012515953549478),(1278,1292566082363932698),(1279,139104597278893),(1280,16926990841650492131688462),(1281,29319808829438023770046493),(1282,9298244509318241820880),(1283,1544788004408262688),(1284,3579064711052024610838),(1285,869298093719527577),(1286,1121530463204991160),(1287,123709622419609),(1288,1441218405574377497),(1289,134702725243050),(1290,29319698112917294823981078),(1291,10551803340134145040406),(1292,1445722007819452472),(1293,12765709902292852490266),(1294,11409891470),(1295,122059750596747),(1296,1562802403186245664),(1297,29319845736440270149648410),(1298,35063091961364546388115530),(1299,3911052058430999183366),(1300,1139539913509396685),(1301,139103993348301),(1302,309520072249192119219465445408),(1303,986394431937814670),(1304,1544765462205054998),(1305,102815746965565),(1306,3246996269736592064526),(1307,3246942239185514520602),(1308,549711573584510956456020017174),(1309,1139516820946149533),(1310,1107986124989735047),(1311,65289853400927223210492040),(1312,11437454260289403281430),(1313,4612172457769041354784),(1314,139103321989273),(1315,129207314825370),(1316,76171292834334579537576138),(1317,129206240559238),(1318,71032730812568866141749404),(1319,122059750981767),(1320,36574175444400737622622240),(1321,132506252296327),(1322,1544764912113598486),(1323,1035949974046195912),(1324,1288059732145463322),(1325,1121498024323219628),(1326,37481017459623294560436276),(1327,122607828803734),(1328,616566985831266864190581244104),(1329,1108001519159402643),(1330,1121523315976634537),(1331,1107989424464371878),(1332,1121529913046130869),(1333,135255434215559),(1334,1121530463808905385),(1335,1121530463808970968),(1336,1035949974046179403),(1337,1139547611231649965),(1338,9335174031211019157673),(1339,1058472371169132749),(1340,1121532112673710297),(1341,1090000317541212365),(1342,5111783787408652625982233968566452),(1343,6899906535768945041547),(1344,1121529911972389045),(1345,12765561280205473407007),(1346,1121528814004240556),(1347,85772108046369),(1348,544755279439118144216222564490),(1349,1139544312227045589),(1350,1013431976244936864),(1351,1139544861982859464),(1352,98416425255046),(1353,129207784661200),(1354,1121528814205984976),(1355,102816283967515),(1356,1004403884255756423),(1357,129203757637771),(1358,596758433233301074223644999712),(1359,8458373944670886119360754182750234),(1360,981886983818403975),(1361,136904701427881),(1362,554644290319046350903282720827),(1363,27808651527870649867649046),(1364,74659803473379272569782472),(1365,63145348291007673556275872826944610333),(1366,1292568831210225696),(1367,869298093719552153),(1368,100615985488015),(1369,1139544860908806301),(1370,1139544862318362829),(1371,9298240006267967594700),(1372,1540284404378034201),(1373,849303339624973870246088081440),(1374,15503966391),(1375,33853944816845430664527916),(1376,981871590655615111),(1377,13651113095330674655303),(1378,824242854582960266),(1379,129207382008016),(1380,534850550051423518200377278598),(1381,1855549571292463129),(1382,1292599617871151129),(1383,8191340771957957787802),(1384,103916265373864),(1385,76473745650166570851860680),(1386,999919527356243995),(1387,1085491220153868441),(1388,1288114709270364191),(1389,12765709898993713274909),(1390,1139543212648267957),(1391,120410483187851),(1392,139103053611165),(1393,614091105900292574228529152198),(1394,833266548458487961),(1395,132506990485703),(1396,9298275989428407902297),(1397,9335160520411197120690),(1398,8523400165387373060246),(1399,116008611299462),(1400,15200409883151800991773),(1401,37783211944481459865616416),(1402,37783211944482009621430304),(1403,4543735167950094162197590489432094),(1404,134702188298408),(1405,1108012517094400166),(1406,127005942538418),(1407,29319845686869884500394006),(1408,1139543212648243401),(1409,103366643654795),(1410,8929224051753676865738),(1411,8486484144393913065499),(1412,16309346526),(1413,129207784399021),(1414,9298244509318174605513),(1415,1094477526137757862),(1416,139100906021032),(1417,74357866968201516813566098),(1418,16711999710),(1419,1008927827197239452),(1420,136904701657289),(1421,136903761952921),(1422,76171514222288359344644211),(1423,136901614207129),(1424,11806479192865622130720),(1425,8966117539901095518355),(1426,1441220604597854240),(1427,1139547610493149365),(1428,1139539913106481325),(1429,1139547609687875765),(1430,87971601784967),(1431,436893149017923609),(1432,9076640358011872919699),(1433,1121529912375042229),(1434,616567288136508743590943850657),(1435,1139543211641249949),(1436,1139539913106366621),(1437,1121531563320475817),(1438,1121529913448865973),(1439,9335137998015416770772),(1440,139100905865373),(1441,842273747645841542),(1442,37782510945687009954848800),(1443,842273747646120104),(1444,14314966168713455632424),(1445,10551785325185745502233),(1446,1121530462130856089),(1447,9076622342514657140886),(1448,1121529911972421813),(1449,1139544862318100653),(1450,76473745663681218024734920),(1451,4612095886679368613917),(1452,230281330858954635311359008774),(1453,66498041368793302982434970),(1454,8265123232005697019962),(1455,134705946779861),(1456,5050929130655119789596785495417041),(1457,309521584070553915114117136413),(1458,134702725243034),(1459,1121523865061097589),(1460,69521204522110359302250644),(1461,8191340768109532520602),(1462,1040453573673566409),(1463,1288059732145463310),(1464,120409073868934),(1465,121510599155912),(1466,9187586567821520969938),(1467,8966117539350199099539),(1468,9298244509318241714379),(1469,623997044324487281514628415696),(1470,1139543212648243404),(1471,108862389870731),(1472,1094477525197996179),(1473,2066283061724913590298),(1474,1139516820744831129),(1475,127008492830855),(1476,9335174032860487811241),(1477,1747454385418018892),(1478,127008761110663),(1479,134702590951592),(1480,4243192539750364233750),(1481,1121523315305160857),(1482,66800641758581733673123996),(1483,999913477157077131),(1484,1540294300586934294),(1485,1540294300586934342),(1486,309521584070535900715876286496),(1487,1094478076094685318),(1488,4243165518151660650518),(1489,1107994922089635975),(1490,1112517766459113673),(1491,9335137990867651600585),(1492,9335174032858675609781),(1493,16926990841650492131713038),(1494,1139544311153041589),(1495,1139544312226742453),(1496,123156645003297),(1497,136904298930385),(1498,1139543211977171160),(1499,139104597016749),(1500,5111783788617652192057254613549216),(1501,103366643761299),(1502,11437499272096421175318),(1503,9150449853955188408377),(1504,8486344547101800751238),(1505,139102986346675),(1506,8228090130621636223126),(1507,1121523865061097655),(1508,116009685147786),(1509,57128644878783260614418486),(1510,37782510941183410327478304),(1511,129758144315531),(1512,9187591041181961060522),(1513,238048629981216),(1514,563003285641371677),(1515,100066162573335),(1516,129205167079578),(1517,1094503917571096746),(1518,4464548965583463874585),(1519,103916399558813),(1520,1842004685268148230),(1521,114859759342597481028821024),(1522,4611978784841578840090),(1523,8633778846318163386395),(1524,123709890822301),(1525,3579078226248617910301),(1526,1581110),(1527,29319808829438021958082586),(1528,68010084159090768928293020),(1529,1108019114164297941),(1530,8670879526440144044171),(1531,129205234262170),(1532,1085496716839960763),(1533,1094503917571219660),(1534,986375739837407374),(1535,122059348295819),(1536,119861331779730),(1537,344407132535435480917238480373910084976786),(1538,1139543212648267948),(1539,109412816633991),(1540,124807925784691),(1541,1108013067185963177),(1542,1112509519048122522),(1543,13960265887),(1544,87421510402183),(1545,864791194214334487),(1546,9298140883638609731611),(1547,1094480824873951402),(1548,1112498521582665895),(1549,1094478076094660755),(1550,1112516116586635318),(1551,1121515066753458342),(1552,127007552954503),(1553,896316391606640786),(1554,123158187483167),(1555,1099011912359174291),(1556,10551947455322220896270),(1557,8633760840166997958711),(1558,9297870667657008095262),(1559,9799065738),(1560,1085489569544609990),(1561,41377211416037469320923458104017076246),(1562,4990044759108075033841701747089430),(1563,8264825944946160115767),(1564,9298023808193931870364),(1565,1053962172860981386),(1566,1058470170803470504),(1567,1053944578527420558),(1568,1089973926375932043),(1569,127005942538390),(1570,1085490666304405656),(1571,9076838535089524097190),(1572,8191340745017036750987),(1573,129207784661162),(1574,76473561110659443088392348),(1575,1013431426757140633),(1576,129204025663563),(1577,8855446083757739163790),(1578,11437499272096421175334),(1579,1135009371148263485),(1580,100065759912075),(1581,9076626847212521013386),(1582,9298244509317570568334),(1583,9187586566722344992934),(1584,1085493967590776966),(1585,1013431976445870237),(1586,2015451),(1587,5132029055486026292725939445563596),(1588,128108541304966),(1589,126458401448070),(1590,1121528814205796553),(1591,16711925943),(1592,2066283061724913590286),(1593,129207784546474),(1594,5111724360241326109880550195560603),(1595,1540279456575709215),(1596,8265006121920630620221),(1597,8154312114241414897696),(1598,34760196396652087828807706),(1599,102816418193576),(1600,846779544618811526),(1601,9187564043223428407462),(1602,128658296733720),(1603,8191196629278802469006),(1604,10738720918),(1605,102816283992218),(1606,1094503917571063974),(1607,102816753819818),(1608,1042415336883305605417190965270),(1609,1139547611097555148),(1610,121510666330258),(1611,837764649587949706),(1612,1139539913509134509),(1613,139103993348269),(1614,12550774938),(1615,102816418168986),(1616,833266547921584281),(1617,67404514350052444946505878),(1618,9150566928848098377817),(1619,8264979100320718872634),(1620,1121524965713928361),(1621,9297978721614351261750),(1622,38884584373191890481816965975142154305),(1623,1121502422503882920),(1624,12416614571),(1625,76473708544979550105477272),(1626,9335151511563211866284),(1627,76473561182700542774050987),(1628,9335133471323024957600),(1629,129207784521915),(1630,1135028616763613340),(1631,8634112174267804237958),(1632,614092012926716692373922341045),(1633,9003105606939358675099),(1634,16174710952),(1635,1974452),(1636,1139540462124204220),(1637,1053942929327112222),(1638,132506923581613),(1639,75264709168105197135134887),(1640,9039746863817274048646),(1641,9298244509318174744777),(1642,1139547610761617589),(1643,8892344075504718643412),(1644,1139544862318485692),(1645,616568497062287809880083726488),(1646,1139544311152943261),(1647,9298140884736309698590),(1648,1499200),(1649,102816418095243),(1650,139104060145757),(1651,12765561280206010277919),(1652,129207314808974),(1653,1139543211977146568),(1654,1116994972370542650),(1655,891813342204723335),(1656,136354475475033),(1657,76473745681697816966865112),(1658,74357977639658760218935462),(1659,1053965468308422745),(1660,139103321710745),(1661,100617394946215),(1662,27808651527885493341773846),(1663,8892344075503443116185),(1664,8634076145473603879050),(1665,846779544618852486),(1666,134705946517685),(1667,1121531011081502901),(1668,9187582063122851659957),(1669,1013430323420307610),(1670,1139545409590984885),(1671,123159866613912),(1672,123158188507169),(1673,136905372827849),(1674,135804921208999),(1675,8043645190834743615543),(1676,74357866968201515739791495),(1677,37783211921949165929889821),(1678,8191106557836413485191),(1679,999919524135018579),(1680,37783396411922745173434393),(1681,129207314366606),(1682,130305752514731),(1683,157784281153568),(1684,136901614297260),(1685,126458401448087),(1686,1139534415279677597),(1687,8634112176468639711403),(1688,549708248927772505289469345818),(1689,74962477695182193261084838),(1690,8191075032089131860107),(1691,119857237205085),(1692,16510574751),(1693,129207382007889),(1694,123155906756641),(1695,869295895300268189),(1696,132504641331335),(1697,1089987120515678387),(1698,828762948696793223),(1699,9335174030107950358681),(1700,103371422700243763445039126),(1701,1035927980457377815),(1702,8043492070650799120522),(1703,1013430877135913114),(1704,47521726409792739574504318397923344390),(1705,103366643605651),(1706,9335169527061702738093),(1707,9150404784419448447030),(1708,65893947393870761792094364),(1709,12618090910408165810201),(1710,120410617757850),(1711,36573585108053584223928345),(1712,1094478076094898346),(1713,157785422086166),(1714,5030607101829139708098559275966496),(1715,12618117945200270843926),(1716,100616723685511),(1717,102816283992234),(1718,5131994359914411224210022936608790),(1719,1860049874130239510),(1720,309521584070576447957808676896),(1721,1058472370967806152),(1722,102816753746090),(1723,1139513522210095258),(1724,1107986675685204118),(1725,1004403333560213654),(1726,103366643785875),(1727,4464634536726974890016),(1728,15503540359),(1729,128658297012282),(1730,3039519),(1731,1139547611231748280),(1732,1445722007349723168),(1733,1139544860908806312),(1734,1139544861982597307),(1735,85772108308513),(1736,226503757856800),(1737,86445058993852977741291542),(1738,837756402310529047),(1739,100065758928919),(1740,11409866898),(1741,1292599617871339552),(1742,9335160520411197169845),(1743,1445685719103430682),(1744,11806208974138932191257),(1745,94911671576630870917136428),(1746,8302034753247350628509),(1747,16309346529),(1748,123708548309127),(1749,1013416029702013070),(1750,720663361889706119),(1751,68010268667061703579771020),(1752,1837537373954220104),(1753,9187586534832145113223),(1754,1040432681274515591),(1755,74355800923858063028699251),(1756,846779546430816403),(1757,1324114368224616471),(1758,9150693078025170075814),(1759,102816283992203),(1760,37782510950181810334679046),(1761,1053944578527281287),(1762,1058467972921294983),(1763,131954281111616),(1764,1139540460647653546),(1765,1751932692720738310),(1766,1085496717913841799),(1767,1121530463808970936),(1768,1121529913650503849),(1769,139103993176234),(1770,132506923409578),(1771,1085496717511073962),(1772,1008906932046585889),(1773,9076892583233995554962),(1774,1896107256035295254),(1775,126458938482893),(1776,1139543212648317115),(1777,11437733493362508881970),(1778,12765583798204147130397),(1779,13651113095330942828587),(1780,9187577559522083152025),(1781,9187586561772730384537),(1782,1013430877135978650),(1783,9187564039927511089312),(1784,1139547611231649980),(1785,11843327642267988451354),(1786,15385102504420222361626),(1787,1094478076094775450),(1788,1121502422705283232),(1789,1414215499172503594),(1790,15237573608169932406810),(1791,9187491980683266064544),(1792,213862125977699),(1793,940939006552453628518105317402),(1794,8264843959346414444571),(1795,129758144315565),(1796,15772237997),(1797,139104060121269),(1798,8228076619823156764810),(1799,8302034753246813847705),(1800,9076888057641853968553),(1801,16108044518),(1802,9150404801458388541468),(1803,13651153631026661253170),(1804,9298276025712023183453),(1805,1666395641519759410),(1806,34760011924690155161772054),(1807,11409866887),(1808,76169411027718040785748122),(1809,11409891467),(1810,1950088877368926234),(1811,119861331779739),(1812,131956831666206),(1813,123155503390753),(1814,1035952721482965170),(1815,16643792985),(1816,1585333595798208544),(1817,83566574952471),(1818,102816485367922),(1819,75264709168096400438132888),(1820,37783175050993312446283798),(1821,10201342041),(1822,9335174020214291865753),(1823,9335174031210079535316),(1824,1826846),(1825,9335137985368885264541),(1826,4888645089583699638254480300376096),(1827,136343804387383),(1828,100063678832697),(1829,136351656190009),(1830,599228872371195082509844185223),(1831,1116979579207753758),(1832,12987485177736650776608),(1833,12953485484),(1834,1121528813870317752),(1835,981884780364947479),(1836,12953297049),(1837,981886983952621703),(1838,10552519497137359413270),(1839,9187564038827596390553),(1840,14966013982),(1841,123158188458017),(1842,100615582834826),(1843,9187586567820849619097),(1844,1917158),(1845,9298194897145512566875),(1846,13872496536165609381943),(1847,9187564045425673183385),(1848,83567246057503),(1849,9298212975316300472413),(1850,1139547610493157490),(1851,73753441132048326315155638),(1852,916150590515489564039867416606),(1853,8043645193034236928064),(1854,8264852999535111446559),(1855,86871888371745),(1856,9335151511563211907253),(1857,19647221536757595215470614),(1858,869297544567718041),(1859,10551974491763392094230),(1860,7121285480151480795289),(1861,9335147007963584495797),(1862,869289297358069913),(1863,626472924587570515497180397720),(1864,8855301930079440609313),(1865,12654984380961251581974),(1866,1139531664017686696),(1867,76473708761182573486997692),(1868,76473745609628124609700009),(1869,931007081019835655304376189044),(1870,9150422813660022513722),(1871,9150422813657874776121),(1872,1139544308938154118),(1873,1134990677303369817),(1874,1035911484024823897),(1875,74357866981713966171349158),(1876,34759975017691208860557334),(1877,61356379956211997005307926),(1878,9298140900131283918875),(1879,119850727104539),(1880,136355549888632),(1881,9335151509361906909341),(1882,1139544862251368636),(1883,2535600816706162261670368614023197),(1884,127008761110697),(1885,1080947480969617497),(1886,999887088878067851),(1887,837753100084912186),(1888,702645111263797276),(1889,75264229494203688565768344),(1890,1099011915513651410),(1891,626472622208528145703354466485),(1892,1562782060006227994),(1893,11585046203638290464813),(1894,16644243545),(1895,135255434215593),(1896,136355146301553),(1897,100616052662407),(1898,11807033199947460124704),(1899,86871888822305),(1900,9150449851754554531870),(1901,1121523313090437255),(1902,136354877866097),(1903,136355549855864),(1904,9150666051479267631272),(1905,126458870505568),(1906,131956832206944),(1907,1008908579233275962),(1908,806231204919697542),(1909,9150666030035837517881),(1910,138554170458236),(1911,8965964399369407144070),(1912,123155906789409),(1913,1966183),(1914,8855446047466539458593),(1915,1135030259722166361),(1916,1917041),(1917,12987070831177367224352),(1918,128658296766492),(1919,128658297274458),(1920,96718677800160054364004384),(1921,8634076145474074149035),(1922,1062978719575572682),(1923,138553901154417),(1924,138554573111420),(1925,11584825526706189361181),(1926,11585118260681968443421),(1927,131956831895610),(1928,9335147005211651268781),(1929,129207313866835),(1930,1117024664016519257),(1931,1117015865373171770),(1932,9150566911255912357917),(1933,981871590654828571),(1934,34759864256161974921388054),(1935,10588976090494949449784),(1936,131956831944768),(1937,1135039063265099915),(1938,124528657263935275810693152),(1939,1058467972988493971),(1940,102815948390539),(1941,34760196392146835175874582),(1942,238048629948448),(1943,194068164837408),(1944,9335052420824926757018),(1945,8486367051903113371681),(1947,10551803340134145040398),(1948,1094498968963309715),(1949,1108018561723850921),(1950,604188189458456876555068227740),(1951,86871620378763),(1952,224306882355276),(1953,1121528813870252205),(1954,8966176068549947244678),(1955,34759864256161974921388057),(1956,129205167120519),(1958,103371201222221288081719318),(1959,1094477526070108243),(1960,869298094256513184),(1961,1008912431551070241),(1962,8671010147324763775110),(1963,34759974954640815620964378),(1964,9076640358562769584266),(1965,37783396492986988106031126),(1966,98967590617230),(1967,3025581310302207918102),(1968,194069708455958),(1969,31132939250394243316989962),(1970,127008761233591),(1971,8228072115124017766550),(1972,17833722122377505240506397),(1973,34758794281953104350142493),(1974,34758794281953104350142490),(1975,170979964272662),(1976,9187564038826791084185),(1977,1932107468168167494),(1978,1558308699096301594),(1979,139102986379445),(1980,1292583126337929242),(1981,1121530463943196888),(1982,1121528814138802381),(1983,9113745542284175786150),(1984,1585320400517333017),(1985,136355549880529),(1986,9150625516332701499558),(1987,4543794599350173914218779511013524),(1988,9187577554574280925337),(1989,157785824837654),(1990,9113732028185282396326),(1991,9335169527061703041229),(1992,1004403334365520010),(1993,1121528813870317737),(1994,5050924176174104597015996065366172),(1995,9113587888805333164166),(1996,1558308699163549722),(1997,981886983817388059),(1998,1139544860841803964),(1999,72846451592388036992663606),(2000,1139543212648120507),(2001,999920627875446926),(2002,1292568831142920221),(2003,9113777069130834821279),(2004,309519768837001462063827255318),(2005,2015391),(2006,15772434571),(2007,1139543212648259793),(2008,1139543212648169641),(2009,1058467972921237646),(2010,37480131907821365780611100),(2011,129205167005838),(2012,76473487305652255388516522),(2013,1121532112740901034),(2014,9298167939323516395550),(2015,1540350927046377494),(2016,1080987066072694873),(2017,923348987574075533),(2018,1121529913650462901),(2019,539798077934818392959355183126),(2020,9150296712868308394014),(2021,1094507216105832631),(2022,12802558334100885135386),(2023,4464634546622512422937),(2024,16712098014),(2025,1098993770350174322),(2026,124825907931286049741266966),(2027,9335174032860487844056),(2028,9076892588182670106771),(2029,72846082666519258003152927),(2030,129207516053643),(2031,111830250545370408986042423),(2032,12765664862996902928415),(2033,12766061192959391916063),(2034,100615985512583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456980,get4 s2456980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f843a78d5f0f91 0x20fc6788d650ae6 0x2fc4a383c707aa 0x6dc11e822f0512) (w 0x2e3470f81ef004e 0x7d44618f4909da 0x8ac709483f839a 0x20fc6b2c1bb1abf)) (q (w 0x13b45c68e1f03de 0x32b40e688c31e92 0x2e3403481cd1216 0x130c4618f4909da) (w 0x8f4165490b99c2 0x38e20380e2995b 0x2af46378d010a5d 0x14be034890b0006))) (q (q (w 0x1cbc39d8e170e79 0x14be7a4852e9c2f 0x9c0bd8ed31a21 0x2af47a48e129e6b) (w 0x1f6442087c69e97 0xf5436d8b789fcf 0x294e0bd8f3514a6 0x6ea527c6e3149d)) (q (w 0x1a841988293107e 0x8ac2978a530dc2 0x73470f81ef1e96 0x38c241fcf4919c2) (w 0x15cc3f087c91ce6 0xf1c1ea883f1fce 0x294c55e898f149e 0x3d2c0348f490a5e)))) (q (q (q (w 0x32846a2452f9216 0x3f9408982df035a 0x293c1ea852f1da6 0x7bc4c78abd004e) (w 0x1a40e6822b1c3e 0x3322297cf4b1e92 0x3c0a41fc4ff12de 0x2af4297883f016a)) (q (w 0x8ac70f81ef131e 0x3d24034890b039a 0x2d1a05acc6f1e96 0x7243138291044e) (w 0x24c2297c1cd016a 0x9401581f50556 0x7bc117452f8a5e 0x14bc01381cd1c3e))) (q (q (w 0x331c70941c98392 0x1a62297ca99047a 0x376c3ef8eff1ade 0x14bc14982830662) (w 0x13a43138005013e 0x32b4148428399e2 0x9c1418a5f1eb2 0xa0e0e686270006)) (q (w 0x7bc14180bf1789 0x2e343d984ec8507 0x7240e68e1f0506 0x3cd4485800519c2) (w 0x2d67a480b5097e 0x1f0c3a98d5b0f01 0x2d464b81ba8393 0xa0e03481cd0006))))) (q (q (q (q (w 0x1bd462b88d100f5 0xe947e180588523 0xc9472d87d70136 0x2e8c6c381ab12c6) (w 0x79c0f18f3b18b6 0x176400280270506 0xc05a894b192e 0x3f204dc069039a)) (q (w 0x9a453380271c6e 0x258c72d828b04ce 0x1a40e6894b1746 0x176404d82ab18b6) (w 0x3f605a8003000a 0x10c475f85d10e81 0xa4403d8ea31d82 0x376467080fd18ae))) (q (q (w 0xa3c04f800518b6 0x2e8c4b1828b0462 0x252c2ec809b0556 0x1a400181cd016a) (w 0xa2c12082691806 0x1764002809b0556 0x17640e68db3039a 0x20cc35c875080f7)) (q (w 0x1764471409b8efa 0x2c843fa87fc81fb 0xa0e2138ea884d3 0x27c2148c0051a31) (w 0x14be3aa87831d5a 0x95203dc0fd00f5 0x103407142558bba 0xa3c12a828881c7)))) (q (q (q (w 0x1ece001881c84ab 0xc8a3ebc4c31b89 0x2772191c61f13fe 0x27cc6ed808b010e) (w 0x2f3a3efc24b0bba 0x20c523481d8712 0x18c5e0483f810e 0x9c4f4490b8006)) (q (w 0x2f6461c8bf693e7 0x293e52c875693ff 0x26d61a3805b1369 0x1822529c3750a1d) (w 0x182636186bb0d42 0x1a6420e86f71291 0x2fc1484a5f9f52 0x2e36585856c9533))) (q (q (w 0xf3626f83cd09b9 0xb5a5d1c8731641 0x15647824bc183d6 0x5525e7c3cf0702) (w 0x34d20aac2511316 0x3a943e3498b8326 0x316e0fc88f89807 0x32860ca84c102e9)) (q (w 0x33b2656c2411bb5 0x305c2754cc98332 0x7ec11688cd0d9e 0x25a621d89689a33) (w 0x3bea5c6c1fb1719 0x37e47a84d358dba 0x33fc4d884409a8b 0xb44b14441897a)))))) (q (q (q (q (q (w 0x356e21d8a5099ff 0x18a41e285451f19 0xd440e88d81122a 0xebc65c4d6f80d2) (w 0x9c0fd8cbb1232 0xac0128824875f 0x36ce14e827c9b0f 0x371631382bb1bd5)) (q (w 0x7ec6478a130bfd 0x19ec3764dd98c4e 0x3720f6c1ed0aaa 0x283c07340dd886e) (w 0x12fc0d183cc8cf7 0x12fc7d184e08ddb 0x13b410d850a9bd7 0x37e63138bf705ce))) (q (q (w 0x246a751c263116d 0x3a32752c3c500aa 0x5402e4ec1844a 0x73c2ef8b309da7) (w 0x7340e780189e07 0x3d262c2890c9e77 0x27d64e889f50aa1 0x1b1659286c51435)) (q (w 0x134a7a5c34d1861 0x22ac36a8423124e 0x143a493c6610cba 0x7b27a8c1e703ba) (w 0x117c1038045072a 0x2c9434c88811486 0x66c18483ae83db 0x1c5619f8714872b)))) (q (q (q (w 0x1b226a8cd5102b5 0x1692364c2f3090e 0x2c827acc4150812 0x7d2326c2f30c9a) (w 0x27842284f8d839e 0x354a228c5571602 0x323439c4b018616 0x11ec23e866c991b)) (q (w 0x229645287389aa7 0x6ec60b85bf196d 0xc241168229044a 0x243c36f83c2996f) (w 0x11a40b28167189a 0x257c1ca8cbb075e 0x269c1848bf70286 0x238c58b83da82cb))) (q (q (w 0x345428288fb077e 0x36046cc8009043e 0x59429f84eb03f6 0x7ec0a182e31776) (w 0x269c65a855d17ee 0x32e465b83091b1a 0x59611682290376 0x15a43138d331c25)) (q (w 0x1714276821d0436 0x6ec0b28d051426 0x59665b822d0452 0x32dc0b281ef11d9) (w 0x175c2854165804e 0x1d44053879082cf 0x126c25f8c668613 0x1d2421b87c2872b))))) (q (q (q (q (w 0xebe211842507c6 0x1f32285cd37099d 0x18fa2b4c74b014e 0xc263e583091052) (w 0x226044859b1321 0x18922cdcb090e71 0x37b2312c4ad0ac6 0xf541e0463f8936)) (q (w 0x15fe2bf87388f9b 0x33f24afc5bf1d01 0x1ce24b8c97108f2 0x8743f9485f90be) (w 0x26463138c4b070a 0x1ce24d3c127117d 0xee446d4b099fa2 0xbb47db8c9e98cf))) (q (q (w 0x2e0439c4cb783f6 0x32e66e387ae9703 0x399a1cac4ad0729 0x1c6c7014d378baa) (w 0x2c445db4d8d91ca 0x38ac3a34bb78376 0x26e04d87b09b8f 0x9ac0ab83ab008d)) (q (w 0x39c4393404784da 0x24947a789c48757 0x92c37f86c30e26 0xbcc1694e038e72) (w 0x17047624e678212 0x3e444a645d38ba6 0x238647087389ce3 0x1ce2740c4e71f89)))) (q (q (q (w 0x175439c45dd8bba 0x90612087388bab 0x1ce2123c2470e71 0x170439c45bb8b76) (w 0x16fe2df87388b83 0x1ce22d0c5a10e71 0x169c39c45a58b4a 0x139e27387388b4f)) (q (w 0x13b2422c8450e71 0x167439c44ed8b16 0x167e2cf87388b3b 0x1ce2129c58b04a5) (w 0xf9c39c45b78b6e 0xfae1f5873887cf 0xfca1f7c58b07dd 0x162c1fa43f38b16))) (q (q (w 0xfb61f6873887eb 0x17822edc5db0e71 0x92c39c45e18b16 0x16e62dc87388497) (w 0x1ce2127c24f0e71 0x162c4c6424d849a 0x13ae2c584ea931b 0x1ce24e1c58b1385)) (q (w 0x276439c48c39186 0x2a06540873893b3 0x1ce2545ca8b0e71 0x1c7439c480b9016) (w 0x127e24f87388e3b 0x1ce2582c58b1609 0x2ccc39c49e593ca 0x2dde5bb87389667))))))) (q (q (q (q (q (q (w 0x1ce253dc58b14f5 0x2c8c39c4bf397e6 0x2ee62c58bb89647 0x1ce2589c58b1625) (w 0x292439c446b88d6 0x279e4f387389493 0x1ce2620c58b1881 0x306c39c4cc39986)) (q (w 0x309e61387389837 0x35524d4c9a90e71 0x358439c4d558b16 0x2c3e58787389ac3) (w 0x2cd2575caeb0e71 0x162c2e74b358b16 0xafe2c582be8b9f 0x1ce26d3cda70e71))) (q (q (w 0x7dc39c4b5196a2 0x36766ce873883ef 0x1ce26f8cdf10e71 0x29a439c48cb9196) (w 0x376e6ed873894d3 0x126254fca9f0e71 0x2f6c39c44998b16 0x37466e8873897b7)) (q (w 0x1ce248cc58b1231 0x1c1439c4e779cee 0x83e10787388e0b 0x29f2745ce8b0e71) (w 0x162c2e64a7d8b16 0x3b1676287388b9b 0x3b1a753c58b1d4d 0x54c39c4ec78b16)))) (q (q (q (w 0x38462c58e1082a7 0x261a79ccf390e71 0x162c0f449878b16 0x23ee2c588fa83d3) (w 0x1ce2040c0810e71 0x3bbc39c4b9f973e 0x37de6fb87389ddf 0x1ce2190c3210e71)) (q (w 0x29d439c4f119e22 0x3d3e2c58f8e94eb 0x1ce271fce3f0e71 0x23bc39c497992f2) (w 0x2d565aa873891df 0x1ce2014c0290e71 0x162c7dc446d88da 0x2cf659e87389f1f))) (q (q (w 0x1ce2660ccc10e71 0x118c39c48039006 0x10462c5841088c7 0x1ce2278c58b09e1) (w 0x162c4ac49dd93ba 0x16662cc873892b3 0x1ce2476c58b11d9 0x29cc39c4b7596ea)) (q (w 0x3a86750873894e7 0x1ce2726c58b1c99 0x337439c4bad975a 0x916122873899bb) (w 0x1ce23f5c58b0fd5 0x2e2439c4f3d9e7a 0x271e4e387389713 0x1ce2259c4b30e71))))) (q (q (q (q (w 0x305c39c45a38b46 0x32b66568738982f 0x1ce27d1cfd90e71 0x162c1484bfb97f6) (w 0x2a662c58a988523 0x1ce27dccfd70e71 0x162c6a14f459e8a 0x16f62de87389a87)) (q (w 0x37e23efc7df0e71 0x162c4fa4df98b16 0x3dee7bd873893eb 0x1ce27e1cfcb0e71) (w 0x162c2b44f599eb2 0x162e5d787388ad3 0x1ce24afc95f0e71 0x51c39c4baf9a6e))) (q (q (w 0x174e2e98738828f 0x1cb239cce810e71 0x12fc26e4d379c96 0x189c1378cf49c97) (w 0x12e267ac1b9036e 0x5ec0b98e81821e 0x3c643e74fc5898e 0x2ba657487d09e33)) (q (w 0x2d8a60dcc1b1901 0xddc3724b638536 0x17c0fe883486ef 0x44446b46e58006) (w 0x235e75e80088223 0x320634c86831779 0x6e41008bc305c9 0x187c2b18d0c9f97)))) (q (q (q (w 0x10bc3e14d0d8c42 0x15bc3c84fd18f72 0xf8c4564fd78f1e 0x128c58248ad93e2) (w 0x26aa1c1c3430706 0x1e52251c19b0332 0x9ac1634b0582ca 0xb1e273846284d7)) (q (w 0x18327ecc5531485 0xcba7f2c69b0e36 0x15745074fe785d6 0x369440c82c90c42) (w 0x12c425f81a1063a 0x2e34273878c8593 0x15763c88fd70ae2 0x35fa40cc4e71719))) (q (q (w 0x3fa63d2879b177e 0x1dc2256c4ad0689 0x1e643cd8ee713da 0x144c2f64feb8eb6) (w 0x17de2fb8c929fdb 0x1f0a702ce050f71 0x201c1964fef81fe 0x1daa7f8c29b0bd2)) (q (w 0x36ec13c4fef9fde 0x9cc46b427984f6 0x6347998763098e 0x1eb40bd86db0f8e) (w 0x63c596874c831b 0x63436d87c71e66 0x2baa0c6c32b02f6 0x9ec5de82310baa)))))) (q (q (q (q (q (w 0x63e3ce84e9014e 0x1e3459385830c35 0x133c23c8b2b031e 0x1a6434f86830dba) (w 0x63429484270662 0x89c11581bb0b8a 0x23420c7c22d0f5a 0x7457087c71202)) (q (w 0x149c66a861b08f2 0xa643c68b270b06 0x17140c68529084e 0x1eb4113822b0376) (w 0x3dd246bce13045a 0xde43ce831f160e 0x2cac31287bb16aa 0x1f0421f844509b2))) (q (q (w 0x220436d801d1382 0xcc40c786990f8e 0x17140c6852911ae 0x1eb4113822b0376) (w 0x3aca0c6ce13045a 0x1eec5f58763063e 0x1f1c2b186f30f3a 0x112c58d8d4712b6)) (q (w 0x6343a684430892 0x8ac11381bb0b8a 0x8b429487ad084e 0x15cc3c6418d9c26) (w 0x10fe7a98d10831f 0x3bc418e817b155d 0x11166888d3d044e 0x311a312c52311dd)))) (q (q (q (w 0x35bc00448d786ce 0x2abe3608fbe91df 0x1a245578caf19e1 0x78c149872b177a) (w 0xc740bd82250672 0x9c39480a702ca 0x398c25884a70e46 0x6260c48b558962)) (q (w 0x29c49080d311cd 0x1ca40b2872b01fe 0x1cbc0c48479004e 0x148c50640d38936) (w 0xa7419c876b0c2e 0x16ac32340ff8526 0x2e6470d876b084e 0x1a1436086f91ace))) (q (q (w 0x7407f8bbd0d12 0x594053875b0466 0x1ca40bd80d31136 0x126c3978189004e) (w 0x1cc2069c72316aa 0x34e5aa80d31b1e 0x12e40bd831b0671 0x3fc15b88cc81ff)) (q (w 0x225a07fc0d30972 0x34c0bd84ad088e 0x2e62069c0ff0952 0xfba07fc3e311d2) (w 0xc5c7474189880e 0x16b4378431b8b8a 0x8a474288c087df 0x2ef45578688888f))))) (q (q (q (q (w 0x12b60538bbc8953 0x165230bc78b0f36 0x1a8437b832d059e 0x220c37086d50a72) (w 0xf8c7188a230086 0x7ec2764647885e 0x14246ec84ec8de3 0x49462048e78c4e)) (q (w 0x18ce177863291d3 0x24863d08a030ecd 0x1ca45cc823314a9 0x7441114aaf884e) (w 0x3f346f24b5580ca 0x311e71d873097d7 0x32be35f84791ad9 0x29ba30bc68b0c2d))) (q (q (w 0x89c5c7ce55171e 0x133c2b44cd58456 0x1eaa2b4c6c10dba 0x345c14c83e31572) (w 0x36ee1f18ab89a8f 0x1f3a66dcf9319b5 0x131c55e4dd99c32 0x2eec11089929c77)) (q (w 0x23a4004896f0242 0x38ec26381c703a2 0x88403588248443 0x395614d832c92df) (w 0x4a446a83511875 0x1b0c3508ed491ab 0xf8c4698425190e 0x30ec3e1834706a2)))) (q (q (q (w 0x131c46a8179013e 0x21c31f81ac9d0b 0x6b60ba8179190e 0x3ace61083511f09) (w 0x3a140d6c3130359 0x5e40ba817b1a06 0x175c47487b511aa 0x264a46ac4c711a6)) (q (w 0x1ec20d6c121035a 0x3442b78c7f0456 0xebc36186a11caa 0x27c0d68c3b068e) (w 0x5e4175830d02f6 0x2354090899304e6 0x88c75988d3190e 0x8844b784ed00d6))) (q (q (w 0x23a47d585d70e52 0x34626381651c76 0x1d1c3db83e307dd 0x1b0c3508e550f52) (w 0x6b661d8347075e 0x1d5421b8fd51389 0x1a7438d88050d2a 0x11e419686990d36)) (q (w 0x27c0d6872d118e 0x5e44d582eb02f6 0x484643899304e6 0x5e6474872900d6) (w 0x5e400481d11d65 0x23a42eb84c709da 0x3e9c5c641798bbe 0x20945aa8f970a06)))))))) (q (q (q (q (q (q (q (w 0x6b62ef806b03f6 0x6b40bc85d70e75 0x3c0c46941799f56 0x2d447c8957128a) (w 0x29aa0d6c06b039e 0x22fa110cd810de2 0x23640928c59032e 0x3dfc2eb881e8a07)) (q (w 0x884114822d03f6 0x30846c0835103a2 0x9cc19b89928de3 0x1bc4004812100d6) (w 0x131c0d681790a06 0x148c4e140d181a2 0x26cc3db41798682 0x121c7cc41ad98ae))) (q (q (w 0x1a8438c864c866f 0x1bc66c48e548a07 0x62463c68318a9 0x10bc52848d58f66) (w 0x204a474c29b11b3 0x23ec1fa481380c2 0x22c42f648fb9186 0x3f246ad48b18842)) (q (w 0x53c4f449578f02 0x4247bc496f82f6 0x1cbc3958e5d1327 0x270e1d5872c9367) (w 0x1cd24c9c9930ff9 0x258c3d94c218ae6 0x21c06280b5004a 0x53c7e34c7f9cca)))) (q (q (q (w 0x16447181ab19e2 0x2d40128e5b192e 0xf7404f80c500f6 0x32545e48727004e) (w 0x17741f8840d0686 0x399463f808707ea 0x27ec1f3834498ff 0x258c4a3839f09da)) (q (w 0x27ee01285110986 0x338463f8ac50755 0x12741e64ac5810e 0x9c4f98d110986) (w 0x9c6884c7f82f6 0x124029814e990f 0x5ec26e8c868093 0x53c25f8d10829f))) (q (q (w 0x9c63f8c01192a 0x3ac1548cc4829f 0xc487822b0066 0xfc420683411802) (w 0x2b1425f8f3f010e 0x5240a08bf498ff 0x904656827509d2 0x8ac7e182270376)) (q (w 0x1774013890f0352 0xa142748dda8283 0x31fc06d81408293 0xfc4205840d077e) (w 0x3cfc031808707ea 0x88a0a0cac5097e 0xe2402a88f90292 0x177456280630282))))) (q (q (q (q (w 0x1e6a0a0c08707ea 0x26ca0a4c7b91326 0x53c1ee809f06f2 0x50447d87271e7e) (w 0x5045ff8087158a 0xe1c5ff4141958a 0x50656281410986 0xd94212805b1019)) (q (w 0x119c1c3834707ba 0x27cc24e8d10829f 0x56a0a7c027029e 0x3b408e89e91ac6) (w 0x9c1ee814f08ea 0x27c1c384c3068e 0x1ec208ec1410e4e 0x292477c414f830e))) (q (q (w 0x27a439b80491132 0x3972024c02702f6 0x23ec02482859ac6 0x30041ee84bf1346) (w 0x10341a183f5192a 0xf74142404987e2 0xa160138d11068e 0xa1446183bb18b5)) (q (w 0xfd41a083530092 0x1c9c04f811d07e2 0x21c01680c5068e 0x50401680090282) (w 0xf544a34049810e 0xb44b184c31c26 0xdfc707411d804a 0x3320a0c3bf08ca)))) (q (q (q (w 0xa160248087023a 0x14c20a0c4c30281 0x3dfc1e883d503ce 0xac14289fb122a) (w 0x9401689630986 0xa160248087019a 0x36c30085d70239 0x224c09a8e4b0816)) (q (w 0x31c14284490282 0x21c0668025005a 0x24c44a540db8092 0xf6c2c386051f12) (w 0x36c4b1802b0006 0xe7c0638b1b128e 0x33401684c3004a 0xfcc1a0898d0092))) (q (q (w 0x256c3b4411d810e 0x251c4b1811d07ce 0x21c0668025005a 0x1fb208ec0490986) (w 0x40402e41419dee 0x256c709405d8076 0x258c261894707ce 0x21c0668025005a)) (q (w 0x315c3cb42858092 0x178431441ad835a 0x47402484c3050a 0xa165038420823b) (w 0x161c1ed43d1885e 0x854778436f86de 0xdbc7bf421582f6 0x251c1cf811d13f6)))))) (q (q (q (q (q (w 0xb44b184c30056 0x12404380cd004a 0x12fc48740db81b6 0x170a08ec3bf078a) (w 0x78c4b780eb033e 0x82c117813900b2 0xc04f8e1f1b0e 0x1f1200fc01f0056)) (q (w 0x2a3c4b78b251326 0x197469280590d32 0xf7400f8e1f192e 0xd041bc8727081a) (w 0x3c3c09c86ed1e42 0x4741c68c8d1b0e 0x31c6008c950816 0xfc41a18025013e))) (q (q (w 0x36c1fa802b0006 0x12404380cd005a 0x1efc2b887ba803f 0x5242178f8a81d7) (w 0x55439380390b86 0x1c7430d843f0462 0x3494382813900b2 0x387c6c3820b0a8a)) (q (w 0xf6c4a38627138e 0xde41c68c8d003e 0xc1ee809f023a 0x334012802d0056) (w 0xfd464a8c010092 0xfc420583430682 0x26ea00fc08701b6 0xefc2a28d250b7a)))) (q (q (q (w 0xb40158c8d004a 0x13442178e188073 0x197445586d50842 0x1ffc3da41498cc2) (w 0x5260a483d102ab 0x1f443cd810917c9 0x3dec0a487b90f56 0x344401c83c70b0e)) (q (w 0x27c70f822d03d6 0xd041ee8d870056 0x7c4b98c011346 0xfd464a83f10816) (w 0x12404380cd01b6 0x143c274846c8293 0x370c11585871256 0xf141df86271c3e))) (q (q (w 0xb40158003071a 0xf1c43a4025804a 0x387c11680390ee6 0x361c09c8771042a) (w 0x5243bb87750f06 0x7c4d1802512e6 0x124066802b0006 0xd041fa8c951802)) (q (w 0xfc4205840d0686 0x3ee200fc08701b6 0x204421040258baa 0x1e244c987848073) (w 0x36e4ad89468093 0x26e430d82531c41 0x348c015894b09fe 0x6540b180c918b2))))) (q (q (q (q (w 0xf5472584d50336 0x4d420484070816 0x21c1fa801f00d6 0x9f427c84248273) (w 0x1a6458386830d76 0x3c3c790832d12a6 0x2c240d687290946 0x7ac0fd8c8d0646)) (q (w 0xb4111891b1372 0x6540648c590056 0x392c26a817b0336 0x27c035813907ce) (w 0xf54263808707ba 0x102400f84070816 0x26c46004139826a 0x66443384e109be))) (q (q (w 0x131c4a380870192 0x34e209cc139003e 0x102464a83f30bba 0x4e4263808709b6) (w 0x2ac41df4149803e 0xfcc6d38d2b11be 0x21c0a48c01080e 0x52600f81390186)) (q (w 0x384c4618d2307e9 0x177c4714215898e 0x5a40b182150647 0xf54203840909ba) (w 0x21c09c8149026a 0x7a09cc01f098e 0x3f9c3964149928a 0x398c623828482c7)))) (q (q (q (w 0x230a0b4c3dd078e 0x27c0b48adf07ea 0x9c09c84c7010e 0x1cc400f8149017a) (w 0x4e439840bd8272 0x10841e38a068293 0x27c0648cf1128e 0x7c263808707ba)) (q (w 0x88a10ac0bd0272 0x5a44a34285837a 0x131c043809f0192 0x52405e8139003e) (w 0xd0c1bf83f08293 0x1b0c3458a4082d3 0x1f3c210829d1162 0x33c43c5874b0f8e))) (q (q (w 0x323431485d5042a 0xf7404f838507ea 0xac00f8139098e 0x21c05e80c9005a) (w 0x5d409c8c4486df 0x21c05e80c900ce 0xf0a1e8c01f098e 0x4e426383d1121e)) (q (w 0x324016801f00ce 0x1f221e8c087017a 0x10363e584098ade 0x319210ac139042a) (w 0xfcc06d82150baa 0xe342378a2f07a2 0x31640b4806706de 0x2f426380870192))))))) (q (q (q (q (q (q (w 0x237a06dc01f0292 0xe244cb4149810e 0x20d210ac01f01b6 0x1561c6805500c2) (w 0x1541b7c4c70b35 0x5a41fa80bd0176 0x854043801f01b6 0x7c06d80bb0292)) (q (w 0x21c438836500ab 0x204c1e240db803e 0x15426383c48293 0x244406d801f02da) (w 0x7c04380db024e 0x5b60c88ebc81b7 0xd4c1fa836f003d 0x21c06d83f10682))) (q (q (w 0x21c0a440db805a 0x7c02a80db098e 0x5d423783f480ab 0x139c1c640db8bb6) (w 0x36c4fd851107ea 0x2f2402a817b010e 0x19c016839f078a 0x36e00f84c715de)) (q (w 0xf1427485450445 0x11ac6784149898e 0x7c05d80bd0272 0x118439741398816) (w 0x1af4472817501da 0xf7404f81390842 0x154033817b098e 0x21c00f83f107ea)))) (q (q (q (w 0x5d209cc379071a 0x36c0a4813908de 0x19c01683c5073e 0x7c2638bc915de) (w 0x2dfa06dc05502f6 0x166c1a9413982f6 0xfd41f883410272 0x36c00184c7010e)) (q (w 0x3122043c055003e 0x18402a817b098e 0x7e06d8087003e 0x36ca02ac0611315) (w 0x16ac2d24061814e 0x7bc185894c810f 0x1fe411882e905ca 0x4e63418d9081b7))) (q (q (w 0x2c474140db81b6 0xdbc0c6414982fe 0x1e2a10ac7c90ae6 0x34a40de80a51152) (w 0x42414988d70e96 0x2d4c22287f11636 0x14a43bb8dcf0a3e 0xeb42b782150f96)) (q (w 0x16dc2ea8df1069e 0x8563cd87c90f72 0xe5c06a8b5901ad 0x1544282822286df) (w 0xf4616787f8875b 0xfc614c8da10d72 0x2f021f9cf2d0d85 0x2b3c1fac55101da))))) (q (q (q (q (w 0x16e41a2440b870a 0x11967d9897a888b 0x3264233cecf0375 0x139c2ed88191b3a) (w 0x13762ad8e0688df 0xe5426d44e1929a 0x2fcc4f24505897e 0x156e728864c8a53)) (q (w 0x325a2dec87f0651 0x30f47d681bb076e 0x139c6e88f6514d2 0x131c75e43b7839e) (w 0x19361788f0a8c37 0x2f40ad80ed148d 0x5943d540bd813e 0x184c26d46b98fa2))) (q (q (w 0xc2c6dc4613897e 0x1ffe4a78df68e3b 0x13c629282b309e1 0x572406caad02b5) (w 0xd6c51948019002 0x1a64145828f065e 0x574400865d0526 0x33840fd882500b6)) (q (w 0x1f5a1adc5df039e 0x3a655b838501d2 0x11c623a8471025d 0x7564128fb703a9) (w 0x56a408cbc304a5 0xfac1a2481393fa 0x219e2638d3c87d7 0x189c4e44875897e)))) (q (q (q (w 0x2ec2454c8750586 0x21d44548449098e 0x5bc5c080088893 0x306a0b7c1fb00ca) (w 0x1b0c3cf86a102c6 0x28dc21180ed0212 0x109c39387290162 0x16741a3835115fa)) (q (w 0x17fc70988f71546 0x8ac11481e70c06 0xb0c224872f0c4e 0x2c450a4163898e) (w 0x15c43f448758e52 0x3c3c5e68f089153 0xb8a458c7311e42 0x18c2ce8f450b7a))) (q (q (w 0x3edc0fd8b8d00d2 0x180c2ff84271162 0x8ac11481e714ea 0x6dc31381631ba2) (w 0xb0c224872f036a 0x4244094163897e 0x54c6548e748587 0x103c5368ad282a7)) (q (w 0x2e2468788d7089e 0x54c0ef86270b6e 0x38fa0a9c163097e 0x13a20efc62717e6) (w 0x189c5c481df02a6 0x2df45fd8a7482a7 0x58c25f8d0f02a6 0x1c9a0a9c6271712)))))) (q (q (q (q (q (w 0x3c3c39484c71056 0x189c29441df8cba 0x16f677d87948a53 0x3eda46bcaa31c25) (w 0x235c5fd81df18ce 0x154c1b68c6d06ce 0x16ac2dc860b089e 0x79c2ff41df9a1e)) (q (w 0x1b5436b871b03be 0x109c313847f1df6 0x11240b184bf03c6 0x8ac3e541df8e5e) (w 0x2a8a1b6c7c70ae2 0x17fc2dc844f06ce 0x77c1b685258a4a 0x58c25f81e30c4e))) (q (q (w 0x78c313852483bf 0x1fa21b6c163097e 0xdb43ed85710456 0x1cf20efc15303be) (w 0x3146bc436d82a6 0x58c1598627049a 0xa2a292c1df00f6 0xacc3138525038a)) (q (w 0x2f1a0efc4c703be 0x14960ef82b303ce 0x15bc3ed8dd10fc5 0x1d1246fc7e90ae2) (w 0x1a845e6833112aa 0x1eba47dcefb0dc2 0x15c447d87ad1ba2 0x37443e348fb8ade)))) (q (q (q (w 0x24462b785710f92 0x21e247dc8df11f6 0x10c43a3891585e6 0x237c47d89111d7e) (w 0x1ec451687a091f7 0x237c47d8fc10f96 0x3bec434860a91bf 0x2cec46f486988fe)) (q (w 0x237e31389eb0b56 0x18d247dc4e714c9 0xa6455c827b07ca 0x3c8231ac2fb014e) (w 0xd1c46b863511f6 0x1a2c35d855d02d6 0x2bcc10486e10daa 0x75c21888691df6))) (q (q (w 0xb3431389eb0b56 0x15c440c874c83af 0x1d442b7874f0ea2 0x1c6c30541d783ae) (w 0x189c59d81d68413 0x54c0ef852511be 0x11240b184bf0452 0x12fc398872f06da)) (q (w 0x50452887b682a7 0x23a477141638fa2 0x1f2c78a8d3483af 0xcc40eb869f0fd2) (w 0x1fa20ebcf210536 0x143a0b1c29b02c6 0x1aec211834703ce 0x2c40e386270daa))))) (q (q (q (q (w 0x3bec0b187b683bf 0x3f5c263872703be 0x29720b1c153085e 0x3eda0efc47d08f6) (w 0x2c2c1b6c1bb0772 0x77a224c46d1976 0x17b406a835f04c2 0x2ba474d84cf09a6)) (q (w 0x14962f180cf0fa2 0xd7421485b10731 0x1c6c36a84d11df6 0xe6623f865f0cba) (w 0x2c522d8c1151a15 0x59468c4635898e 0xdc45b985608e9f 0x232c42785a309d2))) (q (q (w 0x16dc53984631cea 0x174c2df8ec48ac3 0x7cc10988e08b47 0x20665ef8eee8ba7) (w 0x213e2d5801f1fa5 0x6d40dc8cc51e41 0x237e2488eb691af 0x296402d80ed196d)) (q (w 0x176c7d148e196de 0x19d61cb867491f7 0x32e69189b50195 0xa6405181831f51) (w 0x3a1c443864c8307 0x5e631381789223 0xdaa498cc810ddd 0x24c24a7c4cf0dba)))) (q (q (q (w 0x1fd45b749558532 0x313c1e6496f9caa 0x10d20cfc19f18c6 0x22ac1c984210856) (w 0x2943308cfd1326 0x1df43df83e30136 0x172a04dc7510f42 0x363432f43cd8df2)) (q (w 0x8c41ee885e8857 0x109c3d082d318ee 0x37c40128ab305d6 0x20a423f87e90b6e) (w 0x197c34787bf08f2 0x1ec2012c6611156 0x232c14982c10662 0x10d652c865d0d32))) (q (q (w 0x1c0c2aa81b10731 0x97c35685350dd6 0x10d43f48a1b0722 0x109c7e0842d0852) (w 0x1b5401284cf15fe 0x197c32e88e50e36 0x2c43e587bf14b2 0x9640ef41b18bc6)) (q (w 0x1b542f584cf1df6 0x198432e8357100a 0x296451b8a151706 0x61c1ccc0b104bf) (w 0x1f9c3c887b11dd6 0xc743fb87b0830f 0x11e43f48df105d6 0x1d9c36a84cf1df6))))))))) (q (q (q (q (q (q (q (q (w 0x28c0ad81810cba 0x8c413d4435830a 0x15560ac8e7c8a6b 0x3eca375c5d718bd) (w 0x12fc02647038986 0x217e01389d4809b 0x2dd243bc4bf10ed 0x5644f948cb8baa)) (q (w 0x196e25f865a92e7 0x11a4c5c4c7172d 0x326c10c40478372 0x1b7e36f8cb68433) (w 0x159a4d9c5dd1959 0x130c53045558aaa 0x102e261840a8acf 0x74e2ef81d31625))) (q (q (w 0x26d66888fdb13d1 0x2ffc283898506c9 0xe1c00180630c5a 0x29621c3cc650986) (w 0x1e024c2c0b11ac6 0x1ca24e3ced915ee 0x2c47eb49c9946e 0x15bc3b249d591ea)) (q (w 0x27ae261847493cb 0x32c5b783c70d0d 0x130c79380088197 0xa741b74687870e) (w 0x24d411a893293e7 0x298c600423584f6 0x24ce5998a810556 0x3eb403188f909d5)))) (q (q (q (w 0x73c641493583fa 0x267e25f899e93f7 0x1c2e14d870b0bd5 0xaec30081791a0d) (w 0x295a0bcc5d71636 0x66422049fd9862 0x24be49782548883 0x325c49780271371)) (q (w 0x73403488250006 0x150c4dd4a07800a 0x88c1ea87cd131e 0x230c58985d903a6) (w 0x209400284bf140e 0x2b720e9c1cd00d2 0x1c4c4f14a078936 0x3f474f87a51e5a))) (q (q (w 0x1f0a516c7450f4e 0x12746f64a2f817a 0x2494297876d07ba 0x2f43a4452f93c6) (w 0x3b4517852f124b 0x27c3fe815b142e 0x1e044f187828a5f 0x2014637852f0e82)) (q (w 0x1a6434e865d0d76 0x2fc51684bf0662 0x1a441281d30186 0xa8c492452f839a) (w 0xb0c34c865d145e 0x27c0f582f3164a 0x1d5415187ec924b 0x14bc07e8fc9124a))))) (q (q (q (q (w 0x30c05f8223145a 0x734034882503a6 0x30c01389c319c2 0x270a07ec1d3017e) (w 0x26f4310452f804e 0xf141ea85431372 0x4243bc49258786 0xbac2b889530f76)) (q (w 0x4ec78786210136 0x258c49283d50a86 0x7467083c3078a 0x3f43038abd0a5e) (w 0x7ac25f84c9004e 0x2fc01680c30446 0x734034882503a6 0xb4a04dc4bf1186))) (q (q (w 0xcba020c2d10082 0x14f416b40c39be6 0x3f632f89930d1e 0x1b742108d1f099d) (w 0x74e34c869f0d76 0x1c4211800f1aa1 0x194c32086c101ae 0x3e05187f90d12)) (q (w 0x35c038800b0219 0x11f420140718076 0x133c26983610016 0x194c36e80d701aa) (w 0x9ec459803b0d12 0x43605181851756 0x134c005810706dd 0x35c0ad884b099e)))) (q (q (q (w 0x61432986410dba 0x1634511400b8146 0xcf411d810708fa 0x1924325867d0c56) (w 0x3403984050122 0x61406b80d506c6 0x8d403b407384b2 0x41c009847d06be)) (q (w 0x56c42584cf09a6 0x193c32a865d0dc2 0x17b413e825900e6 0x2c3888689126e) (w 0x10ec0c280a3021a 0x19429f8c5280e7 0x53466184c70012 0x137a03bc61b00b2))) (q (q (w 0x34740044185897a 0x9cc30d84c7046b 0x33c0bd8d8f00d6 0x15c46b787328477) (w 0x240898c3f0e6e 0x186c263886f045a 0x398c0bd806b04e6 0x33c264823b1b1e)) (q (w 0x33e06784c91a7a 0x1d442b88d6f0e99 0x2ec0158dc3045a 0x21bc0bb80090226) (w 0x131c30d806b04e6 0x34f205dc0cf02f6 0x2ee05d84c91cb2 0x1444e589f517b5)))))) (q (q (q (q (q (w 0x9cc437800900a6 0x1ccc39a806b165a 0x5ec39b85710ade 0x8b405d8e7f1b1e) (w 0x2405b8fc48177 0x5ec30d823b965a 0x33c6e384b91a22 0x1df212cc4c90176)) (q (w 0x9cc477414f829e 0x22147cc4363898e 0x13043bf440385aa 0x11e43108fbc880b) (w 0x12f610882130877 0x6ec0f181dd1d4d 0x11e421d89810626 0x1dd424087571f7a))) (q (q (w 0x22ca0eec4bd0eee 0x19740ad40a38146 0x28e14e80a28877 0xb5a25ecea31885) (w 0x254a297c84712da 0x8cc051464985d6 0x26244288e548147 0x11fc56e87a68c9f)) (q (w 0x604039465388f2 0xc7c5708d0c8e23 0x3a6415981ca8ea3 0x1e5a0e5c1bb09e2) (w 0x39fa278c7a90212 0x16ec2d2477f9cb2 0x98c2d2484b848e 0x3ddc659426384de)))) (q (q (q (w 0x8a418c426f9476 0x214621385ea8633 0x88a05dc0bb0e61 0x2d43d948859962) (w 0x1ac00f81769167 0x15ec10448ef898e 0x2c4415806f0cbe 0xf0c1a38f1c8413)) (q (w 0x282265c3c70996 0x3c7463b84d306ae 0x2e0c638803b0162 0x1fe434486dd0d82) (w 0xd5c269403b8466 0x12346d88f410846 0x2dbc009827e8143 0x15ee058865d0d06))) (q (q (w 0x16ac345853512f1 0x14d62678d7f0dc2 0x372492c68b04f5 0xbac72a4953868e) (w 0x16ac350896d8c3e 0x203e269880f0dc2 0x1ee24c0c23304fd 0x1d7c3d487c517aa)) (q (w 0x1b2c04f836a9397 0x42467382f319fa 0x36147ef4a2d8c4e 0x2d943004a2f9056) (w 0xdf2519c6271252 0x1e8a520c98509ee 0x1e8e31381fb1a0a 0x28ca524c4bf188d))))) (q (q (q (q (w 0x2e643e14a5781da 0x8c42d58e1a94bb 0x37643b5886d1566 0x3cac0aa80ed08f2) (w 0x19944f886f90d7e 0x1e0436186bd014a 0x1f3c3e184c70392 0x32ba530ca49004e)) (q (w 0x3cbc7c04a6387c6 0x13b41a38f6494cb 0x2a7435d85570846 0x1efc53283c71596) (w 0x33841518a5114c6 0x29b61e38a9c94d3 0x3bfc53aca650aae 0xa8c5288a630f7e))) (q (q (w 0x29a60138a690e5a 0x2e647ad86bb1e49 0x2e72540c2a31492 0x1e643e28a8f85e6) (w 0x2ab652482a31502 0x9c5248a690e5a 0x189c2ab81dc94d3 0x13b4665851083bb)) (q (w 0x2aec20f834703ba 0x189c277864708f2 0x1dd41f180270ee6 0x21842ab8e4483bb) (w 0x1dcc0ee84eb0ef6 0x2a3c3c141dd804e 0x255c151877d03ba 0x2940138d950ee6)))) (q (q (q (w 0x131c5248a6114d2 0x2a741d98bf883bb 0x1b0c1d7441f8aae 0x13b47b28f2d068e) (w 0x3bfa1d7ca49083e 0x1efc1d784eb1bc2 0x29241518a5114c6 0xebe0ee8a6119c2)) (q (w 0x195411f807113e1 0x278c4f787130cca 0xa8c54087750f8a 0x38e43db46479492) (w 0x9c1d786470f52 0x7741668a611492 0x332c598866e875f 0x19be05a82cd0c4e))) (q (q (w 0x107c49c8fbd0e19 0x255c3be82a30cde 0xebc04f80a50ee6 0x7745308a49004e) (w 0xfcc21041dd898e 0xf8c05282a3075f 0x1ee426387770f56 0x29240138a6103ba)) (q (w 0x26ac08641dd8986 0x1e9443681650462 0x376452c87fd01da 0x27b435f86650ed6) (w 0x7243c080a70d86 0x29243e18793098e 0x1a0c565410d83ba 0x1aec56541c9977a))))))) (q (q (q (q (q (q (w 0x3bfc61a83470d02 0x7243cc841f09da 0x189c53187890f7e 0xb3432341c994a2) (w 0x29243a181c9155a 0x2c143c241c997ae 0x22b435f810908fe 0xa744d5876f0f12)) (q (w 0x1cc02443f397ae 0x3cac45684570212 0xea024c3e30d7e 0x1b742b48f81072e) (w 0x1e243cc8bbd0d12 0x3a4c5cc403b8092 0x1dbc3ba87710093 0x3cac039403b8076))) (q (q (w 0x107e3b987a90f0e 0x3cac7ad80730f29 0x29640388b6e88af 0x199432a849100e3) (w 0x278c2d687130e1a 0x115e22b87890f8a 0x1dbc3ba89391f9d 0xb3420f816508ae)) (q (w 0x2f5c0e483f30076 0x131c08681dd1492 0x1a6419886b88077 0xfbc0848fd50f36) (w 0x22b47e78bd7053a 0x1ddc3e7878b07c6 0x292401d87b9098e 0x185a01dc4c303ba)))) (q (q (q (w 0x35247ad86c30d72 0x219c01d410d8f72 0x7261898eee8077 0x3520eecba31df5) (w 0xb4c04882ef0542 0xcf435782390c96 0xf7c1f283970cfa 0x108414f84cf1aa6)) (q (w 0x22ac34c86d506ae 0x1acc50a868f0ca2 0x42432f86610cba 0x1ed413b87a502aa) (w 0x1f0c0528181004e 0x213c57a40918f02 0x1fb470c89dd05d6 0x2d40e4887f1dde))) (q (q (w 0x2940c0876b0122 0x24626387c30f02 0x98a0aac0f90e4d 0x78c16584bd003e) (w 0x72601386271f86 0xa8c5248a510e6e 0xa7e1518a748473 0x1dec6c180a501f1)) (q (w 0xa8c5288737053e 0x1efc14f8efe8543 0x292452882390542 0x1a8450842398546) (w 0x3d82150cefb0dc2 0x1e9c4b48efb09e6 0x34843c142cb8f3a 0xb2c07c82d39f7a))))) (q (q (q (q (w 0xb4c6ca40f98546 0x72407c42cb814a 0xb2c1518a510e6e 0xec0488ce10472) (w 0x541b740f99492 0x1944082823f0846 0x2f744068acd0d76 0x2c8417986990d3a)) (q (w 0x1dd43cc87c514ca 0xa8c11c82cb01f2 0xec524809119c2 0x8e61518e0281f3) (w 0x9c07c872d0e4e 0x131c524803b0122 0x3fb440540918986 0x22bc3308347100a))) (q (q (w 0x3e605281090ffa 0x3e411fc4c70eed 0x9c3d587cf0546 0x3c7c45742cb8f72) (w 0x1ddc05281090ffa 0x1f2a169c7c7098e 0xb2c3e4856f0392 0xec524879b05a6)) (q (w 0x9c3d587cf0546 0x8fa0e4c0910f72 0x1f3c01d81c90472 0x130c01380910f56) (w 0x30d2048c0271cc6 0x1a7c76a41c989ce 0x1e4c26387810016 0x2443a18a490f86)))) (q (q (q (w 0x1dc409d80728473 0x61a11fc7851fd6 0x8fa165c77d1066 0x2f5c3a1823902aa) (w 0x27cc5ee41558122 0x1a7400d82cf0ca2 0xfc413e827b02d6 0x296434186bb020a)) (q (w 0x1e645328acd1596 0x2f5c0aa87750f12 0x8e404887431492 0x1b541ee837282ab) (w 0x55211cc4cf0a6a 0x13cc28e4155898e 0x1ab42d986e90afa 0x133c77d83df08fa))) (q (q (w 0x22ac36a83570842 0x19743598a15100a 0x1dbc3fe81090cc2 0xa7415287890f0a) (w 0x1acc383878c854b 0x1ff408480f90cc2 0xa943c487850ede 0xb3e084825e81f3)) (q (w 0xb4e27984f9102d 0x8fe11f82cf0e4d 0x27ca177c0f9054a 0x35c13e84cf001a) (w 0x41432a868b0daa 0x28dc59786c30d76 0x189c0e4400d82d6 0x72416987ba8393)))))) (q (q (q (q (q (w 0x1dd43cc800d068e 0x2f5c15280f905de 0xd840ef400d9492 0x133c77d89c504c2) (w 0x1b5438480d501ae 0x282436186bb0caa 0x3206ac0a702d6 0x24401d873b098e)) (q (w 0x15bc11687e6801b 0x3f5a06bc7b50fc2 0x77e3c380f9845a 0x1ef211fc2a5047e) (w 0x8fc3d48261845a 0xec5248bd701ae 0x131c00681550122 0x2c34f8330801b))) (q (q (w 0x1f0c3c987810017 0xa843ca41558e86 0x29443c48791053e 0x1b7477d8524847f) (w 0x1a7434f88050ca2 0xa9638887268543 0xf7404342d3859a 0x1b0c3898ab9126e)) (q (w 0x27bc00782310dfe 0x1dd43df829f0f8a 0x554528823f05a6 0xec524862717ae) (w 0x2443a1800d059a 0x294c721400f898e 0x1a40e883510062 0x189c1898ea10966)))) (q (q (q (w 0xc41508ed48063 0x6042b987590f1a 0x1e243b7878f1fae 0x2f5c01d87431492) (w 0x34007873b018e 0xc452740878122 0x61c3934155959a 0x35b422a8155047f)) (q (w 0x120423c8a510656 0x1ce039878282ab 0x1dec14fcacd14b1 0x1cc6b6815508aa) (w 0x11e4166847f0902 0x5407741558472 0xd5c5a5848b015a 0xc40b5875f159a))) (q (q (w 0xc623c880f1576 0x1bd406d80ed053d 0x1dd43de8eff0062 0x1cec043823902aa) (w 0xec5248bd7018e 0x3c0488743001a 0x28c40b5400f898e 0x11b44d483470462)) (q (w 0x29c31384e70392 0x19944704031853a 0x1fb43c08efb0dc2 0x1e4c3da8165098e) (w 0x2b60488728810f 0x29c1668a490549 0x21c05684c7053a 0x3c00680911492))))) (q (q (q (q (w 0x5942638072810f 0x8e423f84810e5a 0x77c05380d7053a 0x24401d8a49010e) (w 0x1ce007800d059a 0x1eec2b8822d0f7d 0x1f0c01d8a490062 0x9840b280910f12)) (q (w 0x3400780730f52 0xcc43fa88e0801b 0x360068730801f 0x1ffc018c30f1bed) (w 0x33c261800c8077 0x278c3e2400d8e62 0x1ce36187131732 0x253a006c4bf0019))) (q (q (w 0x21e313848105e2 0x16b40218ac31735 0x1bdc35d847f07c6 0x1c8a048cefb0daa) (w 0x1c2c210400d801a 0x2b6402863d1156 0x14dc36b40cf8cc2 0x203206bc47f1df6)) (q (w 0x139c10a810905d6 0x133c3dc87c70f36 0x118c1498f2d0dc2 0x16dc53984791c6e) (w 0x36e0068a490c4e 0x3d0c6e785b912b5 0x5567748afc81df 0x214062820b1ad1)))) (q (q (q (w 0x24ca0e4cc4315fa 0xc4474741df8c4e 0x85600686270b6e 0x2b7453381cf0a59) (w 0x2c9c71b8e8f06e2 0x189c0dd8ba90b8a 0x38e43d34239801a 0x55425e42618f32)) (q (w 0x1cf4193872e82ab 0x8e452480a504c2 0x8e600681bb0556 0x147c77e8f2b1dfd) (w 0x3a3c68789cd063e 0x17142f98b271c6e 0x341558a490c4e 0xa861938eec853f))) (q (q (w 0xa7c13081551dfe 0x29240dd82ab0472 0x340ac807b014a 0xa7e1598e108473) (w 0x14ac3cd42a58c4e 0x292411c8d490f72 0x12fc00682a5014a 0xa960ac81c88473)) (q (w 0x326c77f8ea91b05 0x29452482a509d6 0xa9615282388567 0x3bfc6c182a102f9) (w 0xa942758a7d199a 0x6e4052800d0566 0x16c48242a18472 0xa4c0dc81cf110a)))))))) (q (q (q (q (q (q (w 0xace05282a599c2 0x360c78785f704c1 0x33340d342d389d6 0x1e6a0d3ceff0f76) (w 0x3aa40d342d385a6 0xa8415984eb05a6 0x8e4052800d1492 0x17e42d241a7897e)) (q (w 0x2428783dd049a 0x16c03183bb146a 0x189c0e481cf110a 0x3403d81591492) (w 0x340a981df0376 0xa861138f0e8473 0x29cc3ed82271151 0x292477d84cf08f2))) (q (q (w 0x15c43e542b3801a 0xaca169c7c7044e 0x8dc05287fd102a 0x77c0dd82a105a6) (w 0x29411c800d02a6 0xcc20d3c1a7097e 0x1e5c11cc6a10532 0x2e6475486c30f0a)) (q (w 0x4e45de42b3814a 0x1ea43c487990532 0x2a09cc0a50566 0x1e143cd87970532) (w 0x7ac6cc400b9492 0x283411884fb05ae 0x98c42585a10b4a 0x1a3c455842107ba)))) (q (q (q (w 0x4243fe865f0cc2 0x189c0528a490016 0xeba005c00d0b76 0xa646e7826307ba) (w 0x2c3d487890f7a 0x1ce42dd80a50c4e 0x3452481a70272 0x98e0de827c8017)) (q (w 0x194c14c8f2f099d 0x1e6c6c187971e1e 0xa6413d42b38f0a 0xf742d282310e52) (w 0x189c31e88ab0842 0xbbe00685bb1492 0xace05287fd0565 0xacc3c48d170661))) (q (q (w 0x1cb4177869d0cc2 0x69c09c80a50016 0x1e7a005c4bf1492 0x3bec3f142b38ba6) (w 0x15bc3d787c901b6 0x42432e86d50362 0x29243de8fd70ffa 0xe0422240db801a)) (q (w 0x83c38281b19632 0x3bc15980db09ce 0x54c16281bb09de 0x89c45840db801a) (w 0x36c2b08a49046e 0x2c16281bb014a 0x29240d3813902a6 0x552005c4bf001a))))) (q (q (q (q (w 0x72c006807b0556 0x83406240db801a 0x56415281c881df 0x36e0ac80db014a) (w 0x3bf477f8f2b02f9 0x3140418b0112ca 0xaac11e828d1e7e 0x3403d8a490c4e)) (q (w 0x296c67d81f4818b 0x1afa062c00d018a 0x29406241559cd6 0x384a062c0db02b2) (w 0x3142758b0b044e 0x31625f800b01b6 0x1a647a68d470661 0x2384330865d1156))) (q (q (w 0x365c0058a490e52 0x90c04740db818a 0x240c4844f0826 0x23e0068a331882) (w 0x22ac28f8b990f79 0x27c41a3866111ce 0x2c6404780ed115e 0x3452480db09da)) (q (w 0x88406280c71b2e 0x6260ac800b0c4e 0x6ec55183bb1439 0x23dc0dd41a783f6) (w 0x340c481a709da 0x2cac77641898016 0x5f435f847908fe 0x3452480db1dfe)))) (q (q (q (w 0x36e0628d970016 0x35940e4c36d1975 0x624275800b01b6 0x7bc108891881b7) (w 0x31400580db0372 0x3bc0dd40c5897e 0x92c0ef807b116e 0x17fa06dc00d02a6)) (q (w 0x28cc49484071d86 0x1b0c33289f101da 0x16ec5a883dd0842 0x365c0068a490c4e) (w 0x3ca44228d6a81df 0x1fdc396418983de 0x322c17180ed05d6 0x62427d85ff0b3a))) (q (q (w 0x14420e5c1ef0c4e 0x27c41a386611bba 0xb8c0768231115e 0x2342106c6271bee) (w 0xc3c2aa872d0dea 0x36040e5820d05d6 0x7bc2e982151fae 0x3bc0dd82c5044e)) (q (w 0x2c52480db1b2e 0x56400680c502a6 0x1bd417588d081b7 0x7dc78888d705a6) (w 0x1ec27481bb1032 0x54c52487df03be 0x389c3d141cb801a 0x2d444f384e917b2)))))) (q (q (q (q (q (w 0xa644d741f79c6a 0x3c842ae80ed05c6 0x8541138c9d0422 0x7dc0dd82c503de) (w 0x3140a9800b0396 0x2e25f80db001a 0x31608281011da5 0x2e72084c30015)) (q (w 0x130473140db9386 0x11aa005c0db0016 0x36e273820f0362 0x3431382b90635) (w 0x1e6a0e5c8cd0363 0xd4404741f784c2 0x138c0de85230a22 0x2be45c8827f0bfe))) (q (q (w 0x1ca418182e50462 0x31c00686270572 0x29245cc86c30d16 0x7dc0dd802717ae) (w 0xafc75489f101da 0x1b0c332800d0396 0x9c5eb8a491732 0x337c35f408f8016)) (q (w 0x3b464e40c78eee 0x3aa44f8808f03ee 0x2e643618665018e 0x72c0138bd71492) (w 0x10d2047c72f0016 0x1cd4077856f1066 0x1ca428f87270e62 0x345248b3d0e72)))) (q (q (q (w 0x31e047800b004e 0x3411380db0ed1 0x2c06381bb004e 0x31e006808f02a6) (w 0x2cf439c851f0f79 0x3be2e987bc81b7 0x31c06d81bb044e 0x2c006808f02a6)) (q (w 0x1eea047c4c3098e 0x1e82063c7c702aa 0x1df43f487bf064e 0x15c43ee8b8d0f96) (w 0x29245eb80c7045a 0x131c0d884eb004e 0x2c466808f0016 0x8b429640c78986))) (q (q (w 0x54c0148b3d06e2 0x340a988c1001a 0x130c063808f0016 0x1c8c25f8867097e) (w 0x3606788e08017 0x36da014c8090f71 0x23e005862715ca 0x23c41283b909c1)) (q (w 0xa4c52840c7844e 0x189c78b87a51b6e 0xd6c5a18a96819f 0x1cdc067822103f6) (w 0x338449a8f91018e 0x31e313800b039e 0x1874067cf1703ed 0x33d4533809f1206))))) (q (q (q (q (w 0x160c49584bd1f22 0x79c1dd8d3311f2 0x31c276885d1eca 0x130c0058627039e) (w 0x2c453187a6818f 0x1e5c5df87850122 0x5563cc8f170f4a 0x10c04884791f3d)) (q (w 0x6c621785330f12 0x3d32006c0b10019 0x238400686611156 0x3e3c3ca400d8162) (w 0x10c04884791796 0x1cec217800d0f12 0x13bc299815503f6 0x7da0aac0c70986))) (q (q (w 0x2efc3c280b114c6 0x1e6478b87a50f2e 0x79e06387288397 0x297206bcd5701ad) (w 0xbb2106c8ab015a 0x3b423c8c411f96 0x198436c815b099e 0x8347a6420f861a)) (q (w 0x1c7400442159156 0x133c10786f50497 0x56c0768c410db2 0xa9664f82618cc2) (w 0x854330815b01da 0x8ac71781e70162 0x189c0aa84ed14d6 0x79e26180c70396)))) (q (q (q (w 0xaae78a842f1da1 0x36f407681c7193d 0x854330826102b6 0x79c7eb89d50556) (w 0x5542768a6b0396 0x130c2638627018e 0x55602d8884818f 0x3d541138f9115c9)) (q (w 0x1b0a0f3c00b126a 0xae621187c50d56 0x299c04f861d1d52 0x89c0dd84bd19ea) (w 0x3d940f48583068e 0x130c0f384ed10ba 0x189c1668a99039e 0xee470441e78016))) (q (q (w 0xac444281bb057f 0x2c49a8f551f22 0x7a477042c5839e 0x79c16284ed03d3) (w 0x189c6708a991c5e 0x2a9a0f3c2cd0016 0x2c41f181091aa6 0xb4e45d8fd1085a)) (w 0x259a0d8c1b10f25 0x8543e187a90d3a 0x177c0b11d52 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(5,1826968),(6,39050494416900996662984790548758659103),(7,71031291277407797182201887),(12,8486502173637977514081),(14,139103657795805),(15,1728663),(18,390685534314924242754545874463354714841114),(19,1581239),(20,8265123232001669980187),(23,8634112174269348003999),(24,6899861498672421486706),(27,1085489570215706822),(28,29319698121950884639531030),(29,842265499832369266),(32,1414163272303001611),(33,284758249333429941684174258208),(35,8117508746471296729245),(36,34759975017691210471366678),(38,132506252042379),(39,1035949974046179467),(42,999905230819926155),(43,8744666513181148037259),(46,265729422257152006),(48,1396182408629633049),(55,309514329630138465305336471574),(56,3189387694596430508562083157578873099199389718),(57,8762624936448243253829228864675862),(59,12254373960559955087875172057281805836340281250569226795761778),(60,28110587807869520008265734),(61,16711606407),(64,1108009763550158962),(67,303562280426482317781604067737259405975578),(68,1112523810350194843),(71,67404477456568695842455667),(72,309521584070616983103435636768),(77,129207717257351),(78,534854175943384603354314457224),(80,1010265470147132341388369461270),(81,299616248301339463385859964953),(86,127243907144467898371072022),(90,12550856839),(93,15033966625),(94,86446867058549563322531871),(96,9298023790046486437952),(97,34759015660898587941011482),(98,319788011216920591),(99,41210753660615377894247521006857224223),(101,39050514605199955427965191240903024654),(103,5111781306087596012019184939827222),(104,1040434329803808883),(105,1139532212229529633),(106,20106885871129542798800657654355329049),(107,337590350458061021599615365557148835037216),(108,98416425296006),(109,75264155648663553724792922),(110,1540297597712261145),(113,7859263322892843270280),(114,66800678634040638034854036),(116,9298240006267967594631),(117,131956832157786),(119,8855477606752885555290),(120,1292599620019126304),(124,128655813951542),(126,47688224791941319975341748846529298454),(127,4243165518152599814166),(134,304929225915744166334990841320878624677910),(136,999886538987978891),(142,1080981022114889870),(153,981886983952629915),(154,15101231313),(156,4422040718792915483331486751645721),(158,83569393803297),(160,1135043460572610649),(163,8228072115122340020338),(164,2398342472750273388573),(167,8855301933377975492641),(168,76473708761179823500034248),(169,1121518917392867442),(170,101716906524687),(177,1544935115891048677540745551445579264532191691880444682272),(178,16980123835),(179,1121523866068074662),(180,116012235710610),(181,1540284403572727833),(182,999886538988003467),(183,71032619992476889564397682),(184,87971601817753),(188,623997043955502846148334526579),(190,128658297323616),(192,3579078226246335963158),(193,37783174906860529969782809),(194,1013430877135962272),(195,337599988720117791765793691190697962758170),(196,842268249215254642),(197,9150621010532305518689),(198,1139547610627752038),(199,126456051884086),(206,106115020071065),(207,123709957578905),(211,75264303281179431634632876),(214,1135012671697158205),(216,337600155745850030074412844977814138961952),(217,3910943954999190028298),(228,8670987650767372320940),(229,337597330791493652193024400506438214221855),(233,794824608684570260364052398102),(234,8671005645374336647302),(235,41875712499087295967351537123170115616),(237,34760196392146835175874586),(238,309514329630174497402702463008),(239,9187482971283310157938),(240,136355079839911),(243,5030609577408130580639763321323551),(244,74962256293718160636829811),(246,20771459326486016481161409988053434394),(248,1053944578997272718),(250,1121499123901980838),(251,5111721883151140672952911658221590),(255,128653061840920),(260,20771540473457102832123529650650742815),(262,1042420474522404676951280640022),(263,4683500896330466987417080353568528046024286230),(266,1042420474522751468967538647062),(268,1058470169796780186),(272,1108012514476613747),(282,67101544921795899539177610),(283,126458468343898),(284,1950094376470577177),(285,67706930168806900073840673),(287,337599988720117805064051561485206869966874),(288,100617462112370),(290,65893357084546304864125042),(291,99517816004722),(292,122608097353897),(293,6899897521421925040262),(294,100617327632498),(295,102816350888050),(297,819754100241612915),(298,56221839838157080735432850),(300,794657),(303,164715609056293214607258474154170909933590),(304,314302689051063547519480213705199097976703714939101206),(305,1396207697464320022),(308,309512515282083774287235506198),(309,9150449855604658192552),(311,626472621396655201239675674776),(313,10738720915),(316,93702598165047054264844328),(320,1116998273120755879),(321,65588468875090589756153878),(322,11409670183),(328,9076635854411171684467),(335,9187586536482553536627),(336,126456320860218),(338,2574767628706312581279581647051189507786623051787978137622),(339,135805861191885),(341,9150666053128400150617),(342,8671005666267070840967),(343,129204898488471),(345,8855477589160699510842),(348,5111706989181427256208404657733654),(350,869297543762387097),(351,129207582957711),(353,27505276271257128777539606),(354,8671010168765240361075),(355,9003069580891253350514),(356,76473708689101886483497117),(357,2765619111915398938826919131420198707934224472),(359,164715609056293214607369159134857245483030),(361,528159444072965375772687990017689989152799),(365,129758144512187),(368,4543794599349214674518097890803848),(374,102816485294234),(375,5030577381595425179927134412734495),(386,106115557187752),(387,1121531562716274869),(388,39881383673095563170576202846341627936),(396,12953559197),(400,9335174026808475754610),(401,15503990967),(403,309519770017737199617038344214),(410,126458736631947),(411,12765709912188456771610),(413,3911088087781599674378),(414,220457719136328),(420,1751956884660830218),(421,12619041175976855355464),(423,1139547610761625714),(433,1058472916763795594),(434,120410080493710),(437,8681480432176133911903036615426074),(443,37782326473739374294351901),(445,12765628834200420605963),(446,284758249185828961997027688479),(449,9335110969269954388083),(451,1794187),(453,96720817879233314876301344),(458,9335106470618532126928),(460,20106885871129542798737606708272816154),(463,122059549622414),(464,999920627271442630),(466,13624508557),(467,1117025214175879373),(469,86871619674145),(470,8671010157221442306190),(472,1085496717980868807),(475,9187537021625865527410),(484,279806488991762427003938603018),(486,15385107038258567012407),(488,93694001788653921636704283),(491,9335174030110903509197),(492,132506252378321),(499,120410819158130),(501,950371684984184946),(502,120410684416114),(503,4612231017209721708569),(506,94909347827387610566189106),(509,8276139231400080858977336694308914),(511,129206576210059),(513,34760011924690706729615386),(514,1013397337870090382),(516,128657893761120),(517,777497377402035896648162828338),(518,131957100642400),(520,1135043461982658675),(523,12685050024),(525,9335174030109896605854),(533,86745039725303814443991066),(540,20771641845889830796681256536807456778),(541,1860004240370647062),(543,123157450309665),(544,1085491219952558233),(547,106115422748825),(548,1058470172212813938),(552,9335169526511544508568),(557,240188176272891670371462545434),(561,1099002568859426930),(562,76473229060259466683433102),(563,1108012517094228140),(566,1017936123883069554),(567,1080993118688862322),(568,549711876443371380334518304906),(586,1418664121339207706),(588,123709756645491),(591,1139540462795399282),(592,121510733349021),(593,9150598470542459920441),(594,9298240006267967594643),(596,65890700316483449778528278),(598,11437499272096421175321),(599,9187491980683265704093),(601,1139527816330846322),(602,139101979648157),(604,123158188490785),(606,127005875413142),(610,990912328639144095),(613,36888957269950662928503186135892549654),(614,37783396492999085485949016),(618,1013430876934234265),(619,1013431425482104974),(620,1035951623917617313),(622,132506923385005),(627,129208120270962),(629,15436898419),(630,15705333875),(632,8043645209524696244251),(639,15906717905),(640,1139539362612576444),(641,71952822241183772580715340377056829472),(642,9335106470618532085968),(645,12987489698378708353056),(651,36573880323514957748928556),(652,15237947464666787282966),(660,9003029044096224927858),(663,6369444181292312450041462837887002),(666,2765610943807924611147963103076800465822023702),(677,76473708761182573487063239),(679,128658297061440),(685,4237620758467613838740568924691081802153418784),(686,9298239979876734877750),(688,76473745605124524848029810),(690,1139534413333717165),(691,75264524637605818181222600),(693,1135037413930401981),(694,9298240006267967209642),(698,213862528663654),(700,132506923581645),(701,15237258330353533444103),(703,9335174029561348718706),(709,1139540460714762354),(711,8560329705974868345030),(715,65893393987040002270527639),(716,68312389427989571186147442),(717,15503966322),(718,134705409581170),(719,135804921208946),(721,9150643533480057020530),(722,1108019662846050418),(723,1099002567986659442),(724,999886538786676871),(728,1013430323420323997),(730,9335137998014611030184),(731,139104933027954),(733,136905640812658),(734,871585956698595177194806755360),(735,139104664068210),(736,134704470073458),(737,86446239720617418101612566),(741,13651113095329869160503),(742,9335169523210190692467),(743,626472622134709627167352127603),(744,37781108803955435071840278),(745,129208119828594),(746,16712130674),(749,16577781874),(750,16577388658),(752,1117028512710443123),(759,129207314882764),(761,1139547609419407541),(772,849264650346164774728439889952),(777,9335156013512968044752),(781,87971601817739),(786,9335174024612338540658),(789,213856219643910),(790,1035949973643051142),(791,792347518684199853932508037176),(792,136355147202680),(793,4125806661722910743014262085153365794906062888),(794,16711999647),(795,222652312666118),(796,224851335921670),(797,224853617901608),(798,3449143),(799,1139534415481421978),(800,3514655),(801,3547451),(802,37782916774058281973399612),(804,6973162026276401446938),(806,11584848044704326213661),(807,299616248522722925113529073690),(809,596758130190459652250454941754),(810,3547417),(811,12214067223),(812,3416349),(813,123709823844564),(814,3383583),(817,9150593972441799458873),(818,3547423),(819,216057524879400),(820,216059672625224),(821,217710819360870),(822,213310893555784),(826,252567878638941451745858215942),(827,1589839395187032124),(829,68009604453651418717520008),(831,1966310),(832,103371201177208933120147526),(833,3383607),(835,129207382007942),(837,3547447),(838,3383611),(839,3416379),(842,14020088512500852293692),(843,999913479908810891),(848,3547457),(849,3187043),(850,195168951697480),(851,3252579),(852,37480131907821365445066780),(853,1950127362490720288),(859,61816607172050968150277726847409750098),(860,1008909129190473792),(861,3383639),(863,34760196396652087828807702),(864,3514711),(866,309514329630111447007919079450),(867,1445706064028319770),(868,37782289503680687360966685),(869,3514715),(871,1135039063265132714),(873,124829782166391139915751512),(877,139104395993248),(878,3514721),(879,8670866033784344658058),(881,623996742093032377856596467912),(882,1058472368484376715),(883,1013431976714698841),(885,1121528813870399654),(886,123709823656089),(887,11806208973589243494429),(888,36573585126059736060846112),(889,126458535739597),(890,1135030266030686301),(891,3383667),(892,3416435),(893,36574249208860683188756511),(897,129207314751630),(903,10551947467966671740957),(906,9335169526511208890573),(907,517286689366230118061172669833153459150879),(909,3416445),(910,842272646657949843),(912,3039553),(924,1121525515335147634),(935,129208052883643),(936,1139543210299138205),(948,1966314),(957,128658296782878),(959,869281599769550881),(975,131957100331066),(977,9187537017229832315061),(985,128655344197767),(990,131957100593242),(992,9187564042676491477209),(998,1085491220154237070),(1001,71633467020638500919140384),(1003,129207314808967),(1010,65893393987035604224016527),(1013,777502511240898437642916806682),(1015,15101321246),(1016,1085495068377948360),(1017,122059348320398),(1020,1396146674501828639),(1021,9150666047626010296409),(1022,10551947470165694996502),(1024,2398328948755641090062),(1025,1004418178309595250),(1026,3449209),(1027,3088705),(1030,19647258430245742634549270),(1031,42041297796421577053251128640680681504),(1032,9335043393282626437235),(1033,18136064199188913963876374),(1034,2892063),(1037,76473561115163589048770715),(1038,15839617163),(1039,1117024664621293736),(1040,1013430325634900122),(1041,1053962173196869770),(1042,129205166981262),(1043,1004403884255551623),(1044,8855419025868775497821),(1045,10551947470167238508575),(1046,86441775180659589822996511),(1047,8855301932278463569979),(1048,122059749908495),(1050,1035927981263011974),(1051,4989928379744481791789851662876703),(1052,999887088878035079),(1053,16108011627),(1054,10551947470165694996494),(1055,129207314342035),(1056,1585333595798110240),(1057,1585355587641417808),(1058,842271545871089778),(1059,11437526296992653131814),(1060,623996742277549348292310483094),(1062,554652149554246332428383944730),(1064,1693472765024043064),(1065,1013416029701980302),(1066,725165861937872960),(1067,8154325639884241059904),(1068,1139543212648366288),(1069,131954281717932),(1070,127558852821175),(1071,869296994677686418),(1072,1139543212648317130),(1073,2398346963154150539278),(1074,106115288629401),(1076,37783211994024354503131168),(1077,132506252411040),(1079,10738720922),(1080,10671505551),(1081,2892097),(1082,55009703857176676923596826),(1083,1139543211977146528),(1084,37783211944481458322112544),(1085,37783396492986988710068253),(1086,120407060603014),(1087,102814874558598),(1088,3383643),(1089,29319845736440270149992480),(1090,101716906524814),(1091,2580767),(1092,37783211917454912755327005),(1093,8265136760946588352608),(1094,120409074057355),(1095,36272091640008665385730100),(1096,3099395317540793450536),(1097,123709890978001),(1098,139103322218705),(1099,139103322177696),(1100,139103321718937),(1101,139103322218696),(1102,9335092953221707653274),(1103,36574286084320138514333728),(1104,2629943),(1105,2398324448454615703574),(1106,8458373909005213131386417303740447),(1107,2810167),(1109,3449175),(1110,36574249204324646089080857),(1111,3246942226541063651350),(1113,15704973447),(1114,819742004003135622),(1115,127005875388566),(1116,139103053766856),(1117,1117015865104736310),(1118,34760196392142437129330710),(1119,999887088878043275),(1120,12953485480),(1121,14899667058),(1122,1112521614615453855),(1123,15237528551280588808230),(1124,986376289995923603),(1125,1121520566325100658),(1126,1581236),(1127,65893393987040002270527634),(1128,3579082729848245288992),(1129,102815814008966),(1130,70730646949631097253601377),(1132,4464621025926280839200),(1133,129758144315579),(1134,10671571094),(1135,309521584070576445756839034909),(1136,10552596058882324037663),(1137,2015457),(1138,3416411),(1140,4464621025926280831008),(1141,9298280537558256320614),(1142,9334894774494520754291),(1143,14161281183),(1144,1013431975707672735),(1145,8634076145474074149062),(1146,131957100101662),(1147,136904701657257),(1148,127005875323022),(1149,1058472916428152946),(1150,1035947768780996691),(1151,1134992872366907451),(1152,8486340029205837258813),(1155,8265123215508995563547),(1156,8486340030308973068315),(1157,126456388042891),(1158,1135039063399211180),(1159,131956429463761),(1160,29318849468124207614500886),(1161,1112523810551546008),(1162,37783211944481458322104352),(1163,1085497268139286727),(1164,6936818044912748806259),(1165,8634076145473402552458),(1166,846779546565034118),(1167,37783211921949166198521888),(1168,4868238865723254535751849076211744),(1169,3039543),(1170,1950089428668399638),(1171,86748618551282849632485398),(1172,102816753819802),(1173,12080996520),(1174,571983612040409045366091284506),(1175,56221802931153736387707026),(1176,284745856257174233466464870422),(1180,9298275992726473170974),(1181,9799065734),(1182,1196175),(1183,37222278560237887510804367992631214216),(1184,55616786528941771532173446),(1185,226503757889568),(1186,100615985488010),(1187,122059750563975),(1188,13651153631026661179442),(1189,1053944578527314058),(1190,16174710956),(1192,1116976274834137143),(1193,1540340482088296473),(1194,284745856257169717222252421142),(1196,6899902032168378056819),(1197,16174973137),(1198,87971601760391),(1199,9335133493863415980146),(1200,74961665682618988334882871),(1201,129207314727054),(1202,8670811988389457379462),(1203,1441218405574565920),(1204,309521583664748077784295014425),(1205,1139543212648317098),(1206,792358098703735967643838373920),(1207,36572404390318331136303118),(1208,567633027192194489313637731674605861683222),(1209,100615783194655),(1210,7084369466306188484638),(1211,16712130787),(1212,9150684067525970772082),(1213,9335052420824927125704),(1214,139100838338653),(1215,8191345281055680061587),(1216,11437499272096353927190),(1217,1035927981263085710),(1218,3025581310300999901210),(1219,9335169526510470668403),(1220,11585073225236054728730),(1221,114359880827019),(1222,134704335569011),(1223,1085489569477017735),(1224,1112518315745173705),(1225,27506087995559712257204246),(1226,716156463526002822),(1227,87421443301514),(1228,1085497268072218825),(1229,11585253399457786454071),(1230,1013416029702013078),(1231,123709756735648),(1232,9113705002738891890841),(1233,132506252443864),(1234,1112477079562297479),(1235,999919524538212491),(1236,76171477328791963172225138),(1237,1116998272919207993),(1238,1108018014988288201),(1240,123709890977992),(1241,8338910206652945940594),(1242,8892330548208999866399),(1243,13960298655),(1244,16107700405),(1245,9150670557827942711496),(1246,864795044787683484),(1247,1139534414742806685),(1248,136904298930380),(1249,105563720712225),(1251,5030592236878368783466426475479070),(1252,6715011198082540101658),(1253,76170591758956942238367832),(1255,138554573168849),(1256,13557612703),(1257,132506252296390),(1258,1080992565644476439),(1259,1860102650486775839),(1260,842273746773524594),(1261,74961702850853658038632600),(1263,76170628670473784838586524),(1264,139104060383445),(1266,128653330358300),(1268,105563720744993),(1269,120960977551514),(1270,3579078226247946592285),(1271,4612122915974116999197),(1272,1288047087694594073),(1274,8670879535237914943603),(1275,1107986125795041427),(1276,27808651491856696322809878),(1277,1121528813870047413),(1278,8892366593502050074822),(1279,76170997470230225832083610),(1280,16926990841650492131688462),(1281,29319808829438023770046493),(1282,9298244509318241820880),(1283,9335137998014946959541),(1285,869298093719527577),(1286,1121530463204991160),(1287,123709622419609),(1288,1441218405574377497),(1289,134702725243050),(1291,10551803340134145040406),(1292,1445722007819452472),(1293,12765709902292852490266),(1294,11409891470),(1295,122059750596747),(1296,1562802403186245664),(1297,29319845736440270149648410),(1298,35063091961364546388115530),(1299,3911052058430999183366),(1300,1139539913509396685),(1301,139103993348301),(1302,37055942372974816685754161670769606687),(1303,309521584070549408215887773727),(1305,9187482970184066965658),(1306,3246996269736592064526),(1307,3246942239185514520602),(1308,549711573584510956456020017174),(1309,1139516820946149533),(1310,1107986124989735047),(1311,65289853400927223210492040),(1312,156547503143889362376896553364825867280410),(1313,4612172457769041354784),(1314,139103321989273),(1315,129207314825370),(1317,129206240559238),(1318,71032730812568866141749404),(1320,36574175444400737622622240),(1322,1544764912113598486),(1323,9187482970184066965531),(1324,1288059732145463322),(1327,436943330768375441549372705586800878829600),(1331,1107989424464371878),(1333,135255434215559),(1334,596758430023418982762189094944),(1335,1121530463808970968),(1336,1035949974046179403),(1337,1139547609687761010),(1339,1058472371169132749),(1340,1121532112673710297),(1341,1058469622188712051),(1343,6899906535768945041547),(1345,12765561280205473407007),(1346,1121528814004240556),(1347,85772108046369),(1348,544755279439118144216222564490),(1349,1139540463198052466),(1350,1013431976244936864),(1351,309521584070535900715809177632),(1352,98416425255046),(1353,129207784661200),(1354,1121528814205984976),(1356,9076635854411373011059),(1357,129203757637771),(1358,596758433233301074223644999712),(1359,8458373925023886146211620980228122),(1360,981886983818403975),(1362,554644290319046350903282720827),(1363,27808651527870649867649046),(1364,74659803473379272569782472),(1365,63145348291007673556275872826944610333),(1367,65590940846900451891003414),(1369,1139544860908806301),(1370,1139544862318362829),(1371,9298240006267967594700),(1372,1540284404378034201),(1374,15503966391),(1375,33853944816845430664527916),(1376,981871590655615111),(1379,129207382008016),(1380,534850550051423518200377278598),(1381,1855549571292463129),(1382,1292599617871151129),(1384,103916265373864),(1386,999919527356243995),(1387,1085491220153868441),(1388,1288114709270364191),(1389,12765709898993713274909),(1390,1139543212648267957),(1392,139103053611165),(1393,614091105900292574228529152198),(1394,833266548458487961),(1395,132506990485703),(1397,9335160511062328361074),(1398,8523400165387373060246),(1400,15200409883151800991773),(1405,1108012517094400166),(1406,127005942538418),(1407,29319845686869884500394006),(1409,103366643654795),(1411,8486484144393913065499),(1412,16711925874),(1414,9298244509318174605513),(1415,842274297670320242),(1416,139100906021032),(1418,16711999710),(1419,1008927827197239452),(1420,136904701657289),(1421,136903761952921),(1422,76171514222288359344644211),(1423,136901614207129),(1424,11806479192865622130720),(1425,8191345281052122964082),(1426,1441220604597854240),(1427,1139547610493149365),(1428,1139539913106481325),(1429,1139547609687875765),(1430,87971601784967),(1434,616564265563687257995042103411),(1435,1139543211641249949),(1436,1139539913106366621),(1438,1121523863517569138),(1439,9335137998015416770772),(1440,139100905865373),(1441,842273747645841542),(1442,37782510945687009954848800),(1443,842273747646120104),(1444,14314966168713455632424),(1446,1121530462130856089),(1447,9076622342514657140886),(1448,1121511768487010418),(1450,127005002817671),(1451,4612095886679368613917),(1453,66498041368793302982434970),(1454,8265123232005697019962),(1455,134705946779861),(1456,5050929130655119789596785495417041),(1457,309521584070553915114050027549),(1459,1121523865061097589),(1460,69521204522110359302250644),(1461,8191340768109532520602),(1462,1040453573673566409),(1463,1288059732145463310),(1464,120409073868934),(1467,8191340768108660023410),(1468,9298244509318241714379),(1469,623997044324487281514628415696),(1470,1139543212648243404),(1471,108862389870731),(1472,842266599142613106),(1473,2066283061724913590298),(1474,1139516820744831129),(1475,127008492830855),(1477,1747454385418018892),(1478,1135039063265132731),(1479,9187564043225642926248),(1480,4243192539750364233750),(1481,1121523315305160857),(1482,66800641758581733673123996),(1484,1540294300586934294),(1486,309521584070535900715876286496),(1487,846779544820039794),(1488,4243165518151660650518),(1490,1112517766459113673),(1491,9335137990867651600585),(1494,1139531664957284466),(1495,1121515066619011186),(1497,136904298930385),(1498,1139543211977171160),(1499,1139544858694156456),(1500,5111783788616877406275515687633011),(1501,103366643761299),(1502,11437499272096421175318),(1503,9150449853955188408377),(1505,139102986346675),(1506,8228090130621636223126),(1510,37782510941183410327478304),(1511,132506923548877),(1512,9187591041181961060522),(1513,238048629981216),(1514,563003285641371677),(1515,100066162573335),(1516,129205167079578),(1519,103916399558813),(1520,1842004685268148230),(1521,114859759342597481028821024),(1522,4611978784841578840090),(1523,8633778846318163386395),(1524,123709890822301),(1525,2332717292293651395036583345496090),(1526,1581110),(1527,29319808829438021958082586),(1528,68010084159090768928293020),(1531,129205234262170),(1534,986375739837407374),(1536,119861331779730),(1537,1035951069798907993),(1538,1139543212648267948),(1539,109412816633991),(1540,124807925784691),(1541,1108013067185963177),(1542,1112509519048122522),(1543,13960265887),(1544,87421510402183),(1545,864791194214334487),(1546,9298140883638609731611),(1547,869297544567799922),(1548,1112498521582665895),(1550,1112516116586635318),(1551,1121515066753458342),(1552,1917031),(1553,896316391606640786),(1554,123158187483167),(1555,1098981675721973874),(1556,10551947455322220896270),(1557,8633760840166997958711),(1558,9297870667657008095262),(1559,9799065738),(1561,41377211416037469320923458104017076246),(1563,8264825944946160115767),(1564,9298023808193931870364),(1565,1053962172860981386),(1567,1053944578527420558),(1568,842273196212314227),(1569,127005942538390),(1570,1085490666304405656),(1573,129207784661162),(1574,76473561110659443088392348),(1576,129204025663563),(1577,8855446083757739163790),(1578,11437499272096421175334),(1579,1135009371148263485),(1580,100065759912075),(1582,9298244509317570568334),(1584,1085493967590776966),(1585,1013431976445870237),(1586,2015451),(1588,128108541304966),(1589,126458401448070),(1591,16711925943),(1592,2066283061724913590286),(1593,129207784546474),(1594,5111724360241326109880550195560603),(1595,1540279456575709215),(1596,8265006121920630620221),(1597,8154312114241414897696),(1598,34760196396652087828807706),(1602,128658296733720),(1604,10738720918),(1605,102816283992218),(1607,102816753819818),(1608,1042415336883305605417190965270),(1609,1139547611097555148),(1611,837764649587949706),(1613,139103993348269),(1614,12550774938),(1616,1013397337870123150),(1617,67404514350052444946505878),(1618,9150566928848098377817),(1619,8264979100320718872634),(1621,9297978721614351261750),(1626,9335151511563211866284),(1627,129205166882958),(1628,131957100380224),(1629,129207784521915),(1630,1135028616763613340),(1631,8634112174267804237958),(1632,614092012594616734109985579122),(1633,9003029042994028437618),(1634,16174710952),(1635,1974452),(1636,74961702688698230177996858),(1638,132506923581613),(1639,75264709168105197135134887),(1640,9039746863817274048646),(1641,9298244509318174744777),(1642,136905372786904),(1643,8892344075504718643412),(1644,1139544862318485692),(1645,5050929130654935304139999012110488),(1646,1139531664151781490),(1647,9298140884736309698590),(1648,1499200),(1649,102816418095243),(1650,139104060145757),(1651,12765561280206010277919),(1652,129207314808974),(1653,1139543211977146568),(1654,1116994972370542650),(1655,891813342204723335),(1656,136354475475033),(1657,76473745681697816966865112),(1658,1103504516534673574),(1659,1053965468308422745),(1660,139103321710745),(1661,100617394946215),(1662,27808651527885493341773846),(1663,1058466319089909895),(1664,8634076145473603879050),(1665,846779544618852486),(1666,134705946517685),(1668,9187582063122851659957),(1670,9335137989766931775669),(1672,123158188507169),(1673,136905372827849),(1674,135804921208999),(1675,8043645190834743615543),(1676,1135036314150248635),(1677,37783211921949165929889821),(1681,129207314366606),(1683,157784281153568),(1686,1139534415279677597),(1687,8634112176468639711403),(1688,549708248927772505289469345818),(1689,74962477695182193261084838),(1691,136352328237113),(1693,129207382007889),(1695,869295895300268189),(1696,132504641331335),(1697,950359589014364275),(1698,1121502422705201312),(1700,103371422700243763445039126),(1701,1035927980457377815),(1702,8043492070650799120522),(1703,1013430877135913114),(1705,1747449987975569480),(1706,9335169526508390031475),(1707,9150404784419448447030),(1708,65893947393870761792094364),(1710,120410617757850),(1711,15705358505),(1712,846779546565165170),(1714,128658296963244),(1715,12618117945200270843926),(1716,100616723685511),(1717,102816283992234),(1718,5131994359914411224210022936608790),(1719,129208120230023),(1720,309521584070576447957808676896),(1721,1058472370967806152),(1722,102816753746090),(1723,1139513522210095258),(1725,1004403333560213654),(1726,103366643785875),(1728,15503540359),(1729,128658297012282),(1731,129205166858375),(1733,1139544860908806312),(1734,126035128862779262621941786),(1736,226503757856800),(1737,86445058993852977741291542),(1740,11409866898),(1741,1292599617871339552),(1743,1445685719103430682),(1745,94911671576630870917136428),(1746,8302034753247350628509),(1748,123708548309127),(1749,1013416029702013070),(1750,720663361889706119),(1751,68010268667061703579771020),(1754,1040432681274515591),(1755,74355800923858063028699251),(1757,12618090913706902216729),(1759,102816283992203),(1760,37782510950181810334679046),(1762,9187523506430144848025),(1764,1139540460647653546),(1765,1751932692720738310),(1766,1085496717913841799),(1767,1121530463808970936),(1769,139103993176234),(1770,132506923409578),(1771,1085496717511073962),(1772,9298276029017134923869),(1773,9076816017639599128690),(1775,126458938482893),(1776,1139543212648317115),(1777,11437733493362508881970),(1778,12765583798204147130397),(1779,13651113095330942828587),(1780,9187577559522083152025),(1781,1013431426153185422),(1783,9187564039927511089312),(1786,15385102504420222361626),(1787,846779545558401138),(1788,70126220937816629493055603),(1789,1414215499172503594),(1790,15237573608169932406810),(1791,9187491980683266064544),(1792,213862125977699),(1794,8265123215508995792923),(1796,15772237997),(1797,139104060121269),(1798,8228076619823156764810),(1800,9076635854963142369395),(1801,16108044518),(1802,9150404801458388541468),(1803,13651725658005238079538),(1804,9298276025712023183453),(1806,34760011924690155161772054),(1809,11409891467),(1810,1950088877368926234),(1812,131956831666206),(1813,123155503390753),(1814,1035952721482965170),(1815,16643792985),(1816,1585333595798208544),(1817,83566574952471),(1818,102816485367922),(1822,9335174020214291865753),(1824,1826846),(1825,9335137985368885264541),(1827,136343804387383),(1828,100063678832697),(1829,123709823844512),(1830,539798381125873325408754131059),(1831,1116979579207753758),(1833,12953485484),(1834,11806461178467179749408),(1835,981884780364947479),(1836,12953297049),(1837,981886983952621703),(1839,9187564038827596390553),(1840,14966013982),(1841,123158188458017),(1843,94905288935630121780789279),(1844,1917158),(1846,13872496536165609381943),(1847,9187564045425673183385),(1848,8892335046861765419146),(1849,9298212975316300472413),(1851,73752813929218680276041842),(1852,916150590515489564039867416606),(1853,8043645193034236928064),(1856,8265006123571911745569),(1860,7121285480151480795289),(1861,9335133493863080435826),(1862,869289297358069913),(1864,8855301930079440609313),(1865,12654984380961251581974),(1866,1139531664017686696),(1867,76473708761182573486997692),(1870,9150422813660022513722),(1872,1139513520599122034),(1874,8634076145473402790030),(1876,34759975017691208860557334),(1877,61356379956211997005307926),(1878,9298140900131283918875),(1879,119850727104539),(1880,136355549888632),(1882,1139544862251368636),(1884,127008761110697),(1885,1080947480969617497),(1887,837753100084912186),(1888,106114147655833),(1891,626472622171535567917967384691),(1892,1562782060006227994),(1893,11585046203638290464813),(1894,16644243545),(1898,11807033199947460124704),(1899,86871888822305),(1900,9150449851754554531870),(1901,1121523313090437255),(1902,136354877866097),(1903,136355549855864),(1906,131956832206944),(1907,1008908579233275962),(1910,138554170458236),(1913,1966183),(1914,8855446047466539458593),(1915,1135030259722166361),(1916,1917041),(1917,12987070831177367224352),(1918,128658296766492),(1919,128658297274458),(1920,96718677800160054364004384),(1922,1062978719575572682),(1923,138553901154417),(1924,138554573111420),(1926,11585118260681968443421),(1927,131956831895610),(1929,129207313866835),(1930,1117024664016519257),(1931,1117015865373171770),(1932,9150593986731289845789),(1933,981871590654828571),(1934,34759864256161974921388054),(1936,131956831944768),(1937,1135039063265099915),(1938,124528657263935275810693152),(1941,34760196392146835175874582),(1942,238048629948448),(1943,194068164837408),(1944,9335052420824926757018),(1946,123157584338977),(1947,10551803340134145040398),(1948,1017933924591100018),(1949,999899733798363233),(1950,604180632749720056539406106738),(1953,1121528813870252205),(1954,8670811972445465002098),(1955,34759864256161974921388057),(1956,138554371612844),(1957,1085494518689120457),(1958,103371201222221288081719318),(1959,9335169526510873321587),(1960,135255433986217),(1962,8671010147324763775110),(1963,34759974954640815620964378),(1964,1108007018663657586),(1965,37783396492986988106031126),(1966,98967590617230),(1967,3025581310302207918102),(1969,31132939250394243316989962),(1970,127008761233591),(1971,8228072115124017766550),(1972,17833722122377505240506397),(1973,34758794281953104350142493),(1974,34758794281953104350142490),(1975,170979964272662),(1976,9187564038826791084185),(1977,1932107468168167494),(1978,1558308699096301594),(1979,139102986379445),(1981,1121530463204868210),(1982,1121528814138802381),(1985,136355549880529),(1987,4543794599350173914218779511013524),(1988,9187577554574280925337),(1990,1121523313359126711),(1992,1004403334365520010),(1994,5050924176174104597015996065366172),(1995,9113587888805333164166),(1996,1558308699163549722),(1997,981886983817388059),(1998,1139544860841803964),(2000,1139543212648120507),(2002,1292568831142920221),(2004,309519768837001462063827255318),(2006,15772434571),(2007,1139543212648259793),(2008,1139543212648169641),(2010,37480131907821365780611100),(2011,129205167005838),(2013,1121532112740901034),(2014,9298167939323516395550),(2017,1085494516138827890),(2023,4464634546622512422937),(2024,1117015867520663641),(2027,131957100298294),(2028,8744319691473646215200),(2030,129207516053643),(2032,12765664862996902928415),(2033,12766061192959391916063),(2034,1445724207648178236),(2036,5030592236878516465518603496013856),(2037,554663030919919810375934492727),(2039,9150566931048664883227),(2040,36574286156377732552253472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456980 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5418dcb371299 0x10c048875908f2 0x1e4c0d883e31406 0x15d416982ef0f12) (w 0x79c26184ef0a66 0x19821adc577018e 0x8cc1f1882b1922 0x22ec7e880b106c3)) (q (w 0xdbe31389ac86db 0x35c3ac87510f29 0x1e243c783e31406 0x18bc3a887c481af) (w 0x1ea434e829b1e02 0x2c475482150f86 0xdbc66282cd01ae 0xd6c276822b06da))) (q (q (w 0x31c0f384c3098e 0xf8c271837c81af 0x22ec7e8836d0466 0xdce47487be86b7) (w 0x2c475487c30f52 0x130c299835b0e52 0xebe06b80c703ce 0xaac4ea8ea90f79)) (q (w 0x31c0f380d7075e 0xb12063c4c3098e 0x35e313879b0442 0x35c1668a990589) (w 0x1f4206bc00b0c4e 0x18743cd802917ca 0x3e4467a8a6703f2 0x23e42c181eb1256)))) (q (q (q (w 0x15bc1dd8eb90f96 0x13b43e4885d1eca 0x2c31381cf01ae 0xd6c75440d78986) (w 0x1ee4299800f0f36 0x2a9a0f3c78b0162 0x1d44686890708f2 0x92a110c7b91622)) (q (w 0x22243b0887f1882 0xf8c11087d10b5a 0x33143c580b10f72 0x1e6c1b68ea88443) (w 0x1f2c115836f0442 0x13b43e48a6b0ade 0x1e2c33180b103ce 0x1f3c3dc87ab01ae))) (q (q (w 0x31e2618627018e 0x307c3de82830f3d 0x36dc7aa809f13f6 0x73c76d8c4303ea) (w 0x130c0058627056a 0x2c7378cd481af 0xcec2728a2483cf 0x2a9c33681070d46)) (q (w 0x5e42d5847f071e 0xaec71e86010f4e 0x5e6277800b0c4e 0x189c0de84fb1865) (w 0xafc11141f589c6 0x326c367422183e6 0x7cc11081f50497 0xf8c05881790376))))) (q (q (q (q (w 0x14cc26187990f0a 0x2e4c216842903ce 0x69a0bcc00b084e 0x69e3d189190422) (w 0x5e6213817903f6 0xcf435187010d6d 0x1af41e586f91aa6 0x11f423d847f0072)) (q (w 0xf8c02180b118ee 0x1e5c3cc87850f42 0xbf417f84928073 0xcf4448832f0da2) (w 0xd5c14a8297072e 0xcc426784d307c2 0x31dc3408b991e9a 0x197445586990daa))) (q (q (w 0x1ca405888e10cc2 0x131c27781790072 0x14cc06b85e30986 0x109c0d3403983ce) (w 0x238433088ab18ee 0x1e6c3c583e303f6 0x35c26180390f72 0x16ac48a4039818e)) (q (w 0xaec71e86010f2a 0x33920bcc00b0c4e 0xde42d58a250422 0x138c27d854d0bfa) (w 0x7cc3138c9b0abe 0x1aac36641a78442 0x69c3ca847f19ce 0x1e1c1f181790376)))) (q (q (q (w 0x2e4c06b84c30f12 0x138c64841798016 0xf8c415837d0cc2 0x1cbc0d3c2330162) (w 0x14cc261842702f2 0x79e06b872882f3 0x56c5b780c50d01 0x31605886410d82)) (q (w 0xa5c5928633065d 0x1a2437e8bbd052a 0x69c3d480c50d3e 0x5e40f380b10466) (w 0x178c26184c709de 0x1e2a062c53301ae 0xe406287b9034e 0x31c06b84c30a66))) (q (q (w 0x3b47398aa68073 0x3160058a331c7a 0x39cc1878be7154d 0x6ec0f788ed1232) (w 0x2a9a062c3e3018a 0x5e6076887f1052 0xc3c042807f05c1 0x6ec6be8c8b0066)) (q (w 0x5e46208a330012 0x33543cf80c50ade 0x29ac58c84c3098e 0x2c427688f70c4e) (w 0x35c1f180390e52 0x1e9a062c00b018e 0x2c6c0dd856304c2 0x13b447b8f43152a)))))) (q (q (q (q (q (w 0x1e7a0bcc4270016 0x3b41e38179054a 0x199436a815b09a6 0x1b0c35d88ab08fe) (w 0x3142138b990d7e 0x23dc3138a6b0986 0xe439480b109da 0x1a02062c0c701ae)) (q (w 0x109c13083471156 0x147c66a81bb0a12 0x3143cc87bd044e 0x189c53584c3098e) (w 0x1ca405884ed11ee 0x31606380d70072 0xc1c51b80ed1bf1 0x142421381bb068e))) (q (q (w 0x1f2c28f8cd5044e 0x3143cd87c90ade 0x23dc06b86270e52 0x316063803909da) (w 0x3f5c4ea83610f79 0x1a020bcc4ed098e 0xd1c058823314aa 0x14240de84270e52)) (q (w 0x5e428f86eb19aa 0x35c01c84ed018a 0x130c2638627018e 0x31608b871c8073) (w 0x3902063c2b51f19 0xe62638d110072 0x23e0dd81c5011d 0x260206bce710015)))) (q (q (q (w 0x342430041e78162 0x2c6c0dd82bb1b8a 0x7d600586271ee2 0x35a130c42f0121) (w 0xe42758ccd1f5a 0x27e427b877881af 0xa0e1f18a251742 0x1f0c3c4829b1539)) (q (w 0x3fa414187a91fa2 0x336407385ab013e 0x2c5c705831f012a 0x16d40dd837508f2) (w 0x324c7d888591376 0x21841bc83b316fa 0x15e426184c70aae 0x2c01c84eb199a))) (q (q (w 0x72c3b8428381ae 0xc9a0e5c4c70986 0x10bc0a087810162 0x32ac51142a59176) (w 0x1e0a15fc10905de 0xa9415f87810122 0x1e22152c53307c6 0xa943ba8fd105de)) (q (w 0x35c26384c30396 0x8cc52042838506 0xf8c3ed8795054b 0x140c3c342bf8212) (w 0x339c05886cd1102 0x189c15f847f064e 0xafe1f185330072 0x33342bc81f50505))))) (q (q (q (q (w 0xa92141c03909d6 0x1f1c3cd878b07c6 0xa0c3dc87770052 0xe426184c70a66) (w 0x3ef463e428381ae 0x1ca40068e610eee 0x1cec04a80e7084e 0x3b47268d870042)) (q (w 0xbb40ea88251b8a 0x378464783b90b06 0x7ec65d82db0392 0x15e466680d70506) (w 0x13ac00584c3098e 0xac4708400d8072 0x92a06bc00b0c4e 0x72404741f383e6))) (q (q (w 0x23e7d6800b1f22 0x92e2178edd1e29 0x1e0476c8a510ef9 0x15c43c842838ee6) (w 0x3aa46a580b1054b 0x2942162c24b0506 0x1f0c3df87890536 0x72c16287a91fa2)) (q (w 0x7cc04784c3098e 0x72e01c84eb001a 0x197a152c2a50f19 0xa9441580b112e2) (w 0xf8c0478109057e 0xe4275800d03e6 0xe400684c71c52 0xb160588ea8857f)))) (q (q (q (w 0xafc21387291c52 0x7cc04784c71e1e 0x72c01c84eb001a 0xe400684c301d6) (w 0x23e01c800d1dca 0x7cc047885b0391 0x3601c84eb001a 0x1f6a047ce951ecd)) (q (w 0x11e423f8f671d2a 0x2c7548a23013e 0x28b20e4c1090376 0x180c2f988eb08fe) (w 0x724213842f0fb2 0x23f43ce81bb0552 0x189c3bc87ad0f76 0x27c04741c98016))) (q (q (w 0x288c7548eed08f2 0x6ec005842f04c2 0x28b2047c10907c6 0x72e77f8eed1ce6) (w 0x109c3a88a030ec9 0x72c593841b0a4e 0x6ec1f1808f0fc2 0x153c3bd8d831dfe)) (q (w 0x3401c81c90ae6 0x131c26180d70aee 0x3401c817d044e 0x397c6688b4c811f) (w 0x2e4213842f0e76 0x3bf206bc00b178a 0x3cac0fc8e2314fe 0x2e406b8eff0012))))))) (q (q (q (q (q (q (w 0x22cc2618bc5013e 0x23c0be82270016 0x1e3a047c00d0072 0x1dec6a580b10ae6) (w 0x3bb420d863081af 0x3aa41938427085e 0x131c77f877b01ae 0x3401c8d830986)) (q (w 0x3401c817d011e 0x6ec52b8aa68393 0x397c20d8eed08fe 0x89c213842f0c62) (w 0x1dec0be81c90016 0x3bfc1f184c701ae 0x23c01c800d0986 0x3bb4107894c8397))) (q (q (w 0x1afc5cc847f1156 0x3bfc3bd80d70396 0x89c0be84c3098e 0x3401c808f0392) (w 0x344401c800d1c26 0x20ac3d3400d898e 0x1ca201cc7c50f2a 0x32047c2f30c9e)) (q (w 0x329c553400d897e 0x72e116800c8393 0x722107cbed0019 0x2c40d38e591f36) (w 0x341f1800b041e 0xefc486854c834f 0xc0c3f28d59075a 0x8941148e590376)))) (q (q (q (w 0x34005816503f6 0x109c71e835a8393 0x1f1436a81bb0a16 0x174432e8229044a) (w 0x1ee4005875f0b86 0x1e243cc82331cae 0x69c72c800d004e 0x564006800b0392)) (q (w 0x69e26181cb0a66 0x726114843f1181 0x12fc0ac800d034e 0x9c0bc879e834f) (w 0x5e60e581a7001a 0x1c9471789ed1fad 0x28ca107c00d004e 0x2a9c35f80ed084e))) (q (q (w 0xf8c1078bed0162 0x59437a872f001a 0x894006420f801a 0x3a3410781ba857f) (w 0xafc114800d0016 0x69c39881cb02f2 0x340e484c3001a 0x384a0bcc4bf02b2)) (q (w 0x6f411183b90aa2 0x18f416b81e703d6 0x8cc32f86610d1e 0x3e6c78782a514b2) (w 0x5e4275800d004e 0x2c0068e590396 0x2e3470941a78986 0x69c0e584eb02ca))))) (q (q (q (q (w 0x340bc81590392 0x38f43c04179897e 0x280c3c18427085e 0xf8c119848106ee) (w 0x1dd43b787710eae 0x6740bc80270eee 0x69e263800b001a 0x10bc3c08b931181)) (q (w 0x1d5c1f18a03084e 0x1ddc3ba8e590ee2 0x2c0bc800d098e 0x131c71441a7834e) (w 0x130c0d381790396 0x343bf8776834f 0x69c263800b02f2 0x72e0bc8726834f))) (q (q (w 0x69c0058197088d 0x5e43f781cb001a 0xaa4120828a801b 0x340058627039e) (w 0x9341058d9882f3 0xad40a98afd0376 0x27b42138bae834f 0x1e147f5875b0f4a)) (q (w 0x34005879b0f32 0xbc424088d08397 0xb3a105c7591176 0x2c470a876b085e) (w 0x83c178832e841f 0x82c52c865d0d32 0x373a105cf9b001a 0x3400582bb0b76)))) (q (q (q (w 0x1f0c14d8148841f 0x1d82145c7890ebe 0x82c3c586630292 0x15fc0d6420b8516) (w 0x197434c832f05d6 0x1ce4107872914b2 0x1cb40bc81cb0416 0x30a215fc00d1f36)) (q (w 0x27c3328c4302aa 0x3c5c71881810dc2 0x5563cd81cf0f4a 0xad41db8fc30f3d) (w 0x1e645ae875b02aa 0x33120aac00b001a 0x340058fc30562 0x36d47aa89e485c3))) (q (q (w 0x1dac2178a510526 0xbbe005872d0ece 0x3c54022853d0791 0x27e457f8429085a) (w 0x24b404f81811026 0x1cb417782f10902 0xafc17081551f36 0x1a6404f843a85fb)) (q (w 0x1d84178832f125a 0x2fc1498f54867b 0x3f444968a510f7a 0xbf417887bf0f86) (w 0x554170833d05de 0x2c3968f9b057e 0x3400581cf034e 0x3fac3d24155857e)))))) (q (q (q (q (q (w 0x1cb40d3c20b0f0a 0xf1c57f42ef82aa 0x2d7415980b11e86 0x3e6c006879b0f0a) (w 0xcf64f2876685fb 0x10a4216839b1121 0x12044f6813f15fe 0x1cc452c865f0cb2)) (q (w 0x5241788295052e 0x3f5c07789d5067a 0x80c2e982fd044e 0x55417781530376) (w 0x3e6c006872d057e 0x19740d6894281df 0x7c2d2815b0b7e 0x189c0a38241013e))) (q (q (w 0x4fe7cd800d0016 0x6040dd809f1af5 0x1e643ad8f170542 0x1d9a0aac00b0f36) (w 0xcea101c7630ae2 0xd741c883df008a 0x2a9c0c089f91026 0x21a022c48115fe)) (q (w 0xbc4022809f1c5e 0x3e6c101883b01d6 0x1160aa8cc71dca 0x2074031838900ad) (w 0x884667859d1c1a 0x343138e1303e6 0x6ec113800b056a 0x3409f804502a6)))) (q (q (q (w 0xe0410e83be808b 0x13a41a3895b1baa 0x17fc2948a370a5a 0x1ca422584431636) (w 0xaec5d785bb084e 0x2c0db81cb0416 0x3bc02286271f36 0x15e006872d0266)) (q (w 0x4cc0778045034d 0x1bd475540878e5a 0x384c1a7854d0162 0x26f44958213054a) (w 0x6ec11b82a1044e 0x11402b808702a6 0x4cc006872d01de 0x15e4428c42808b))) (q (q (w 0x2412680b9116d 0x8843d981f100c6 0x73c0bc800d0376 0x3ad43e840878016) (w 0x22bc5f282eb0556 0x20dc2ce83470212 0x3ae47a887bd03d6 0x2e457e8f551b32)) (q (w 0x2bb41588a3d013e 0x3384006872b010e 0x5e41708627039e 0x3640f840878016) (w 0xedc57e8c430376 0x21c15a807b02a6 0x2c00681cf02f2 0x3c5c43487a680f7))))) (q (q (q (q (w 0x502043c79b0f32 0x42441b88af05e6 0x3f4415c40d98c4e 0x10bc45740d981b2) (w 0x3643d584f10f6a 0xd1c7a483be81b3 0x16ac2df808701b2 0x18c1c485a50aa6)) (q (w 0x27c00f84e9103a 0x9044d988270012 0x6e415489f7028e 0x18e005800d0c4e) (w 0x2e4043ca4b1c11 0x384c11081cd0016 0xa34126808681b3 0x8840e6800d0c4e))) (q (q (w 0x19fa043c0d91c26 0x18e03d8063198e 0x77c0dd8227010d 0x1ec03182b502a6) (w 0x22031c00d0016 0x15e4535836f07d6 0x189c27385a31f5a 0x3cbc718407b801a)) (q (w 0x21e0068cdd08f2 0x36629a89d70da9 0x21c3d3847f1df6 0x2c43d2800d00f6) (w 0x3c5c47482cb198e 0x1e143cb87a5177e 0x3402280630f36 0xde410f83be81df)))) (q (q (q (w 0xf4c2908a830a1e 0x33743a88479069a 0x2292099c00d0c4e 0x4cc0a0813f85e6) (w 0x22ec416865f11ca 0x28820a3c00d0c4e 0x3466e813308f2 0x1fb46ec8b4482ab)) (q (w 0x199409f80388303 0x3431386e10dae 0x2c414d825e8073 0x69e77d813f8f2a) (w 0x51c0aa81810072 0x1eda0a3c109001a 0x19740aa86d51df6 0x1e1c3da882b085e))) (q (q (w 0x2bac70c4147828e 0x244728ce7048e 0x3eb432f8a6b07ba 0x10bc41684e70b46) (w 0x3431388bb0556 0x16fc1638e8a82ab 0x72e0068cdd063e 0x60401c88e90b79)) (q (w 0x4240068155030e 0x11fc078882a82ab 0x3c63db87870f6a 0x51e0a381cb02aa) (w 0x1f4447281330395 0x2c441582690cbe 0x51c3d5878b0cc6 0xbcc452865e8267)))))))) (q (q (q (q (q (q (q (w 0x189c45d8141105a 0x69c0c04147801a 0x4240068039028e 0x7cc233403981e2) (w 0x189c7eb80f189ce 0x189c0784147801a 0x23a43d740f1801a 0xaac0c3856f0fc2)) (q (w 0x34663814701e2 0x10220aac1330212 0x55466387cb01e2 0x11403180ef0266) (w 0xd5c00d807881df 0x108c63b827d09a6 0x123408286830dba 0x203434c869f0c12))) (q (q (w 0xa6c1798f010de2 0x1f140438cc68267 0x23a414d87bf0266 0x395c3cc87c31fa2) (w 0x3bc3d487b90f12 0x118a043c063008a 0x33742df8cd909d2 0x3be0db800d1682)) (q (w 0x1b8463b84551c61 0x3c5c1cc8f2d0d86 0x1e143cb87a5177e 0x8ba0aac00d0f36) (w 0x118c2c584e90aae 0x6e466e831f0b7e 0x1f620c0c00d036e 0xa94790857111d2)))) (q (q (q (w 0x604663824b030e 0x21c00680450072 0xe603181550212 0x1e2c3e78d9b1055) (w 0x18c0aa80390f56 0xd5c1fc8fb48073 0x108c63b84d31c62 0x4cc79686c30dc2)) (q (w 0x1e643e18fd10536 0x1ea43dc87891cae 0x18c022813b0072 0x21e1078cc68073) (w 0x4ee00687390f3d 0x21c09d82b30375 0x1462043c00d02a6 0x37541c086d5043a))) (q (q (w 0x1e9c1e784e91df6 0x3bc0fa84270a52 0x2c0dc8baf0b76 0x6ea077c799001a) (w 0x340a980ef0542 0x21c78787850162 0x83c66240878f36 0x26e4077c00d02a6)) (q (w 0x2b8458d86248277 0x340058a73096a 0x1fa42b787e282ab 0x223c10487b08303) (w 0x10a41c882f305ea 0x3bec50d88a506ba 0x1b540c0847f00de 0x20ac32f865d11ca))))) (q (q (q (q (w 0x343138fd70162 0x1ef4037c1090bc6 0x6ec0788155081a 0x21c0a980ef0276) (w 0x3402280630072 0xd1c75789c881e3 0xe044ad821d077e 0x17fc274852d1baa)) (q (w 0x112c2218b1b0a52 0x2ebc2dd82bb084e 0x340a986270016 0x13a473b413b810e) (w 0x342b085b70642 0x1e1c362879482ab 0x9423f8f06830f 0x61c058882b13f2))) (q (q (w 0x340378e0906f2 0x55439882370212 0x3c409d81bb044e 0x18c01c8153010e) (w 0x1c9c688800d008a 0x2eb42df82c6804b 0x34ca01cc00d12be 0x189c273856d0436)) (q (w 0xe40dc81b7001a 0x1cc415589ec8073 0xe419e8fd70f7a 0x9c005819d045a) (w 0x3bdc4f64039804a 0x1163ca876d0fda 0xcf415589ed0f79 0x2332037c14700c7)))) (q (q (q (w 0x47201cc0250072 0x91c5b48d99043e 0x150404c8f59081e 0x118c2c58c4d0a7e) (w 0x2eb418b85bf162e 0x674006862712be 0x133a043c00b056e 0x197436a8ee50496)) (q (w 0x21c37a82a514b2 0x2c0ce8f9b045a 0x940e48039004e 0x21e11680248073) (w 0x1c9c01280391199 0x1cc44f6833c8073 0x1ce406d84270e52 0x9c005800d175e))) (q (q (w 0x340a980ef1182 0x2a04cc0250072 0x112c29640db9d82 0x8940dd8baf167a) (w 0x54c06d8099010e 0x2c012800d0072 0xc7c66c40258e4e 0x131c01240398b7e)) (q (w 0x221405c893a804b 0x5e405a8b0f13b2 0x21e006800b039e 0x16fc2738cc11b15) (w 0x266006846d061a 0x1c3a05cc22b198a 0x1f8418080f50856 0x10bc0a087810ed6)))))) (q (q (q (q (q (w 0x3be37a8fd11176 0xf740228adb1c29 0xbac40189c7065a 0x116006872d13d2) (w 0x256c586844d1f0d 0x165c03e8c270b82 0x38d41158df7119e 0x9405c807b048a)) (q (w 0x1e22078c00b001a 0x1144e383dd18ee 0x220407882eb1006 0x1b8436a86a10d76) (w 0x21c03d80ef099e 0x2e437a872d13d2 0x8ac6628025001a 0x1c9c031855c808b))) (q (q (w 0x21c23781b70132 0x2502031c00d004a 0x11bc037407b8352 0x1c9c0068025010e) (w 0x116022806300df 0x117c3c08e250d99 0x2e67e888bb085e 0x201422f85e70f85)) (q (w 0x133c36a86d91102 0x37f43ca40b98172 0x179c14d87090f12 0x2e46ec842f153a) (w 0xe340b489790b56 0x144c68883bf06f2 0x74428785830b0e 0x2e7c076835100d2)))) (q (q (q (w 0x1cb4273803b1606 0x38d406280990616 0x94043862708da 0x3314006822b008a) (w 0x208c1df403b8456 0x744287881f0a62 0x2c0c5cf835100d2 0x11bc31381b70616)) (q (w 0x36045cf4099801a 0x2e60dd81ef061e 0x3d4204cc099001a 0x1e22077c62706a2) (w 0x1cec0b187a906e6 0x26468880ef1d42 0x21c022803b08de 0xee2638025001a))) (q (q (w 0x3004002809300f5 0x2d445d782bb003e 0xec0068153004a 0x16dc5db40458016) (w 0x35aa043c00d02a6 0x7bc0068f7b0b3a 0x4c403e807a8127 0x16746458dbf1a9a)) (q (w 0x1a841988293141a 0x24c21384cf0dc2 0x1cb44f4818909f6 0x54c0dd81ef1b02) (w 0x11404386f5001a 0x24e012803b0016 0x33404e80e31195 0x2e0204cc00d0016))))) (q (q (q (q (w 0x20600686270102 0x26449f85fb0a51 0x20406681a90066 0x340a981bb03de) (w 0x24c58c80250016 0x1140dd81ef1b02 0x54c0058025018e 0x116263800d0076)) (q (w 0x2d440628c01175d 0x11405c800d0016 0x3401d8153004a 0x4c4651890a8077) (w 0x2f642d2808b003e 0x11b471a84e91a0a 0x2c31381b70372 0x8446b04045801a))) (q (q (w 0x4c2040c1ef001a 0x242c64e82111afa 0x24e02281bb0102 0xca404586150b49) (w 0x247a2884511b6 0x3edc03483b90fca 0x3431384e903f6 0x92448581b5008a)) (q (w 0x11246af40458126 0x3404980450133 0x3eda022c03b004a 0x27600684e902de) (w 0x92022c4c70089 0xc2c71640938126 0x2e6006846d1c6a 0x342ae81d7046d)))) (q (q (q (w 0x167430e8025044e 0x11418782e3001a 0xec04081ef0e76 0x50c07240c7804a) (w 0x112470940cd828a 0x344411380c701c7 0x11405c81bb0426 0x31e00680250076)) (q (w 0xa4c3938b830ab9 0x89c2ce8d99199e 0x35f46888df701da 0x7bc18782e30462) (w 0x6ec04080c7010e 0x3402280b90c4e 0x89c07180250076 0xec02280b90376))) (q (q (w 0x3d12040c00d004a 0x13a47db806910fe 0x204124890b0132 0x34012803b008a) (w 0x93c75089a88103 0x3401881ba810f 0x2666d6800a8063 0x27404c80870011)) (q (w 0x44c671803102a6 0x11405c80810322 0x2c00686270076 0x18a018c731004a) (w 0x3479e822d0b76 0x1ba01dc031004a 0xec0dd81530456 0x36018800d044a))))))) (q (q (q (q (q (q (w 0xee00582bd01b5 0xc401d800d0e61 0x8a4049400d804a 0x94018803b001a) (w 0x65c1148e88801b 0x940188225001a 0x38c2005c4c30016 0x34dc196400d8cee)) (q (w 0xc62178132804b 0x15a005c4bf0015 0x193a01dc1cf097a 0x2c461404585e2) (w 0x18e005859a80af 0x1be00581591369 0x1e4c3f682f31311 0x2c55e40818f6a))) (q (q (w 0x24e179864e810f 0x1d2465282a31739 0x2c31440998f86 0x2e656b8d92813b) (w 0x83432e8f1719da 0x259c05886990d3a 0x2c3cb87a50f0a 0x11e459c8758818f)) (q (w 0x6c40218a030376 0xdf4119878b1176 0x8ac33586a709ca 0xf8c299857709de) (w 0x26645be8cea81b7 0x31c06d83d51e9e 0xcc2063c0870aae 0x1e9478b80ad0d3a)))) (q (q (q (w 0x2e43a240db8162 0x109c05681390cc2 0x2c406d83d50a0a 0x1e5c3d28785177e) (w 0x2e600580c7010e 0x20b411980b101f9 0x1f3c3da87930fc2 0x213206dc3e30212)) (q (w 0x22ec21782330536 0x2c69883c281c7 0x3be162872881cb 0x38e084815901c6) (w 0x1eac078c42f0589 0x36e06d80e30f0e 0xf54282842701dd 0x21c06380b901b6))) (q (q (w 0x1d6c56b80ce8173 0x3f3c05888890e8a 0x1e143d385ad07c6 0x21c05c87970f4a) (w 0x190441540c78016 0x4243c980810d26 0x8cc14d8b82819f 0x23e084808f0f2a)) (q (w 0x23c3c38a2f0f6d 0x2e404380c7019e 0x2c1d088f2811f 0x2c047859a8173) (w 0x50409f87d0811f 0x2c413440c78fda 0x36e56b8754819f 0x179a047c08f0e5d))))) (q (q (q (q (w 0x16242898b25100e 0x16b417987d30b5a 0x5644da808e81df 0x26e46db408f8016) (w 0x47646c873081fb 0x177c08e829301f9 0x23c39d8737039e 0x29443cd408f8646)) (q (w 0x3f678b87a5177e 0xb141be8e0105a5 0x1e4c11987cf07c6 0x34dc7b68728823b) (w 0x1cbc047872b0212 0x270a099cc25011f 0x5644b98139833e 0x4ee005808f0266))) (q (q (w 0x22645de89231c2d 0x8cc0bd89c31a6e 0x1ca4058872b0e52 0x4cc04781590276) (w 0x197c2f283cc811f 0x4ce162882b1706 0x23e031808f0e59 0x102207ec0fd0f41)) (q (w 0x21c394413b91d2 0x4140808438827f 0x24c7d48b9d123e 0x50e0058f4a8283) (w 0x3b47d784950101 0x1dac2508b6b158e 0x1f3c11980b11222 0x50c04387a50f26)))) (q (q (q (w 0x206005808f070a 0x2b451c866115b1 0xe1478b87850162 0x22e456341458016) (w 0x3b45c141479f5e 0x1e545b582330536 0x54e00582f3035a 0x10bc6b886f10f29)) (q (w 0x58e0058b8682ab 0x11e445c815302a9 0xe140a181630d0e 0x2040478087028a) (w 0x5160588fa88103 0x198c0a381538fa2 0x50c040879b0f16 0x206043808f070a))) (q (q (w 0x11dc02d83dd0195 0x1dac25081190e06 0x1a1c23c80b11222 0x1f3c11981630012) (w 0xe1c1c287a50f26 0x2c405641698016 0x22e402d8702815b 0x1e5425387591e6e)) (q (w 0x2b43c28791099a 0x38c437086d90cca 0x1a1a0b7c479085e 0xe140b7817982c6) (w 0x3ea4445876082df 0x58c34380b11ed2 0x1e6c3c586630466 0x21c040816902de)))))) (q (q (q (q (q (w 0x291a040c08f070a 0x29ac00483ed11f6 0xe1c04085db09ce 0x1db2040c72d011e) (w 0x5163ac8e15028a 0x353c2388b5f1035 0xe1424d88970cb6 0x2db20b4c00b070e)) (q (w 0x5be00589b11126 0x2040c3c38502f2 0x2b7418d4081811e 0x67661280808313) (w 0x5e624e838502f1 0x2040ce815913d2 0x38c43cd4081811e 0x14842c7419d8f4a))) (q (q (w 0xfa44ad8345113a 0x69e00581191e62 0x69c0d8cd810011 0xbac4be41cb8402) (w 0x1c4c72a819d0bd6 0x2b4796869d0db2 0x3cb4389419d9e2e 0x6743d385ad0bd6)) (q (w 0x21c78b8785177e 0x72c3ac419d8e76 0x13b417582f11aaa 0x252a0e5c987070e) (w 0x39220ebc06903a2 0xd2a0efc73b010e 0x19a432686b10b1a 0x21041af83970d52)))) (q (q (q (w 0x201436e85ed1c62 0x1a7c2d7868d0d76 0xcb444f86990d3a 0x181c22984ef0396) (w 0x132c42041cb885e 0x31c436c805b1c62 0x7c611980b1015a 0x72e005842f0396)) (q (w 0x3cc434c898d12d9 0x3b434184a7034e 0x3dac42687f90ec2 0x2c0ac878b0466) (w 0x6744c381df0396 0x13b439d808f010e 0x7c43ca41cb8102 0x7c6005842f151e))) (q (q (w 0x77c0f881530f15 0x21c39d819d0396 0x56468880810ed2 0x6764c381a682a7) (w 0x54e03181530e59 0x2c421780d91c61 0x2b434e8a1081b3 0x31c20d3c7a50e8a)) (q (w 0x69c1198f1d1062 0x109c50789ab1c66 0xf544c38bb50e52 0x2c0438153011e) (w 0x2c2cd80810ed2 0x1d1432a8070834f 0x2c456b87130cc2 0x6b418085eb015a))))) (q (q (q (q (w 0x2efc3d38b9d0b5a 0x1ca421384530f4a 0x20466989b11346 0x21c0a9808f034e) (w 0x228419640718016 0x72e4d58e3304f6 0x5141a380f3146d 0x72c507837f077a)) (q (w 0x8cc21383d5035a 0x26c44d1872900e2 0x23c0d3808119a6 0x23e005808702a6) (w 0x3ea43418f250fd9 0x2b5c4d58e3304f6 0x1ca40388233011e 0x2c04381a702a6))) (q (q (w 0x23e040879f00e3 0x23c7238fa90301 0x69c038813f0162 0x1c639680630102) (w 0x23e4f4800b0271 0x1c60a9807102b2 0xa22079c00b0315 0x194c44141399eee)) (q (w 0x8ac78b81bb07c6 0xe143cc8379199a 0x4fe3cd84eb10c2 0x86c1c5414580e2) (w 0x190c04f82d70462 0xf8c36689930d42 0x54e0f581091fc2 0x6ec74b8c7b15b9)))) (q (q (q (w 0x64034822b131e 0x54c3e187b91fa2 0xe141bc8ccd12d6 0x54e00584eb10c2) (w 0xe143c980e30f11 0x38e0a984eb10c2 0x25ac0f581091ead 0x54e275886106f2)) (q (w 0x6fc0e08dcb1691 0x211c16b82d104ae 0x8ac341868d0376 0x1f0c3dd89670d32) (w 0x514071823302a6 0x333443081eb070a 0x38e03884eb12d6 0x23540a2c0710c61))) (q (q (w 0x54e00580e300e2 0x54c0c5c18f0f1d 0x54e07180710e62 0x1c40a280f11dfd) (w 0x5f4395815301c6 0x23520a9c0e300e2 0x379c16b418f8016 0xcc20d3c68f0df2)) (q (w 0x187c2d581a70d36 0x193c1758901094e 0x69e2b9829b0466 0xf74058842f1ad9) (w 0x3b44848f31094e 0xa6c39a8573034e 0x1c40ac818f0316 0x38c3958153028a))))))))) (q (q (q (q (q (q (q (q (w 0x1c4071817d0016 0x24bc5e1813881c7 0x3aa4511809f08f2 0x3cec002842f07c6) (w 0x4e600581090032 0x516084829b1001 0x54e341868d0a5d 0xa6c0a2805b1b22)) (q (w 0x326c09c82a50466 0x3b9427580eb0212 0x38c038872b1dbe 0x51638183da8273) (w 0x28a400c87d700d2 0x1cda0d3c00b09d6 0x3b7c0d382a511d2 0x38c03881391dca))) (q (q (w 0x38e03880e31c26 0x220438d87171ccd 0xbcc34c869b0d1a 0x1fb43e18e19164a) (w 0x2b5430841398f4a 0x1a6c346871b05aa 0x7ac592800b0d32 0xe142a385510aa6)) (q (w 0x1fb41798139034f 0x4e603884eb0f4a 0x1f5a0dfcf170121 0x72e00580190b0a) (w 0x3fa43048f130841 0x2efc3c28f170162 0x1e641c285470396 0x13ac3d385ad037e)))) (q (q (q (w 0x38c09c853300e2 0x7ce071873c83bf 0xa2404a82651511 0x3cec153822704aa) (w 0x1d7c23c80bf0522 0x237c6b880990526 0x396c2178261151e 0x14cc00c8003000a)) (q (w 0x21e204ac00b05e6 0x231a04cc2f30b5a 0x3c047f8869909ea 0x16b43dd87890536) (w 0x7cc04a809905e6 0x38c09c807102b2 0xa6c0f8409583be 0x11d423c800c817f))) (q (q (w 0x1c7c32182d501da 0x1e546ab82f30c1a 0x154c0e581eb017e 0x2541c285470aa2) (w 0x1c4275813903be 0x1542006c00b01c6 0x1a640f588811fc6 0xa42758b2517ca)) (q (w 0x1e6c3e880710f72 0xbcc0d380e3001a 0x13ac006879b0fa2 0x3aa006c0e300e2) (w 0x2560388edf0132 0x129407483870011 0x13ac7878f09012a 0x3b9400680e300e2))))) (q (q (q (q (w 0x18c4006c071001a 0xa6c0a0409580e2 0x2542d6818f0316 0x346c181f305e6) (w 0x1c4006817d00e2 0x1d8c56b874c801b 0x744d140958016 0x340388f4f16fa)) (q (w 0x7fc04a40998e7a 0x3bfc1ee863e812b 0x1aec07681090842 0x2b2c56689f1014a) (w 0x2fe00e89a3084e 0x268c38a8a0f190a 0x1c46c1801d07aa 0x1cf404c873b001a))) (q (q (w 0x38e2f781688133 0x26603880990cfd 0xcb2074c49d0d0d 0xf5454941399fca) (w 0x2c37380ee8283 0x1c6c307847907aa 0xbcc2d68b250d36 0x1cec00680990e56)) (q (w 0x2660058ad6801b 0x1cb4038800d0cfd 0x3be2448516801b 0x5a6005895b0785) (w 0x2c2ee8f3b051d 0x72e50c832c834f 0x77e2ee8241169d 0x38c442084791a75)))) (q (q (q (w 0x38e6ef80e283e3 0x7ce32e86991649 0x1b8c3e641f58ffa 0x2c1ea8c5d0016) (w 0xe601c894c83ff 0x30ba100c9530785 0xe1c5238d2307da 0x1f3c7d2882c8413)) (q (w 0x335a105c7c30f26 0x836005801d1516 0x51c24f8ae7006d 0x1dac106820b070a) (w 0x89c5e78b7d0072 0x3b7c31885571186 0x3e6a01bc00b0fda 0xf1c43a40398072))) (q (q (w 0x259a105c42f153a 0x3924105878b1b3e 0x3402b85570072 0xa6c1674039844e) (w 0x3bfc0c580d7085e 0x15c0ac803902fa 0xe6038800d0e56 0xf6459f837102a1)) (q (w 0x5462ab8a8b041a 0x137c027838d09b1 0xf544d18ba70e2a 0x1c401c801d02a2) (w 0x240201cc00b001a 0x8fa027c82f0ae2 0x564772824b11d2 0x1c4152800d006e)))))) (q (q (q (q (q (w 0x196a0a8c72b0212 0x187c25985ab10a2 0x1984175804f100a 0x740588a59101a) (w 0xa94084829b02a2 0xdc02b803901d6 0x1cf4038800d0e56 0xe607681d2803b)) (q (w 0x51c7d78ae713f9 0x13e00583850aae 0x9441ee85ab12f1 0x2c8c66e8d6d0bd6) (w 0x3cb423c8efd0e26 0x35c21780d90292 0x5640c7818b0536 0x283c04a40d98016))) (q (q (w 0xa6c6ef80bf0292 0x15c0be818b176a 0x1cac01b804f01b2 0x13e006801d00e2) (w 0xa9414980bd034d 0x199439b88e914a2 0x3b940f8842f0dc2 0x5640278e1301c6)) (q (w 0x74038872b006e 0xf4452c404f801a 0x15c3ca829b1caa 0x1b8435086650d16) (w 0x25bc3ca409583e2 0x3a4461805b035a 0x2543e88dcd0f9a 0x3bb42b883850fd2)))) (q (q (q (w 0xdc00e804f0fb6 0x2c395800d00e2 0x2c40f682c2803b 0x376408480570f26) (w 0xbcc303800d0f86 0x14cc2bb872b003a 0xa6c5e68788806f 0x395c018404f885e)) (q (w 0x10bc02781dd0f12 0x1e2c33180ce8063 0xdc02b80310f72 0xc6395801d001a) (w 0x11fc0c786f10315 0xc43188eff02fa 0x1cac00e82f300e2 0x32f453886c88063))) (q (q (w 0xa6c04c89a30eb2 0xf5430389ab141e 0x195c13440378016 0x1aec1004037806e) (w 0x26434c805b0e92 0x1e241458f0112de 0x230c5e7873b006e 0x1cac00e82f3001a)) (q (w 0x2c01883d500e2 0x16c0f9883c806f 0xc401b8eff03fe 0x1c4395801d0c0e) (w 0x230c37882a48063 0x741798ee508fe 0xc476f80eb0e56 0xde005800d00e2))))) (q (q (q (q (w 0x19b428d841d0bd9 0xf4513862b08c2 0x201416a84850906 0x1a6c34e868d153e) (w 0xa4c0088b210d32 0xdac146883d0d96 0x9340fa809f03e6 0x3c8c004806d0e6e)) (q (w 0xbcc30385dd0136 0x2c70981091076 0xa9414d80ce8023 0x3ac76f80370022) (w 0x1cac00680710062 0x35a40044011803a 0x19040f5836b0106 0xc6076815b1026))) (q (q (w 0xa34147824119f5 0x77c57240378bba 0x27c0528753006e 0x13741c385dd0062) (w 0x296201bc209070a 0x3b401b879303e6 0xde17986310412 0x291a01cc0391019)) (q (w 0xe1c04f801f0062 0xf602d8d228063 0x2c0ad80ed1471 0x7c435586e0809f) (w 0x3b401e40958cc6 0x1e2c52c8b6f014b 0x1a7c32e86dd03e2 0x15c04a8b210d32)))) (q (q (q (w 0x1cac00e8011006e 0xe204ac071001a 0x3c0414d842f01ae 0x2540be818f0316) (w 0xbcc0388159006e 0x34008872b003a 0x3f642c440378016 0x274c5638c6908f2)) (q (w 0x1c41c283d51b9a 0xdc008801d0e56 0x3ce44b7818a8073 0xe1c02d80690012) (w 0xe4274863103fe 0x181c0068071006e 0x44395801d05e6 0x1a7c36e81f0806f))) (q (q (w 0x3b9446182a51e02 0x384c006801d0e56 0x4403880371dbe 0x21242d240398016) (w 0x1a1c1f6824d092e 0x177404d80310012 0x29452c4031870e 0x3c0434c865d12de)) (q (w 0x3b7c01c8031054a 0xbcc00880371c26 0x1c4395801d0c0e 0x1cda006c72d001a) (w 0x46399857100de 0x7622f8c510c21 0x42018c00b01b5 0x2c52006c00d00e2))))))) (q (q (q (q (q (q (w 0x2c63740118016 0xe658e8344806f 0x13a037c5d9053d 0x68c766404f902a) (w 0x3e2038c427133e 0xf741a54095804e 0x2dac52386b506aa 0x2bc0768be10eb2)) (q (w 0x1aec0af815d1e6e 0x7c437086d50cca 0x1e4c2778095070a 0x2c26480271176) (w 0x25ec46f8794814b 0x21f4097808b0eb2 0x258c691870306a2 0x29402d8095070a))) (q (q (w 0x56401387931176 0x25600584c9070e 0xf841ab801b0ce9 0x28d421184d3099e) (w 0x29411682aa814b 0x7c439d40bd8992 0x1b540f381d9017a 0x198432e863d1156)) (q (w 0x2c42778b6f18e2 0x1cda05ec0950466 0x1cd405fc56f045a 0x1a1c23c8afe819f) (w 0x348c1a883c701da 0x16c067896319d2 0x25604a80b1017a 0x268405f8c2b0fc1)))) (q (q (q (w 0x2f627685110932 0x285c07688210e49 0x1cc45f680b114b2 0x6f41a380bc817f) (w 0x22ac0f38bbd0846 0x2c405f86610c7a 0x1c404a873117da 0x199a038c0950e62)) (q (w 0x19c44c4876105ee 0x35740e180ed0232 0x28d421183dd0036 0x22ac32f868f0162) (w 0x198431e81e703b2 0x6e1198c7116de 0xf7427183f51ab9 0x2f61c285930b22))) (q (q (w 0x1f3c00485e50035 0x8cc638825d070e 0x58c34380bd02de 0x2dbc32f868f0df2) (w 0x6e1c2823309de 0x1f443b0868f1e19 0x5bc45c84a10cbe 0xd44076868714b2)) (q (w 0x16c4b18d230e06 0x8cc03883850036 0x6e031809517da 0x13a038c22d0f3d) (w 0x13e1c281f1085e 0x5bc2f78da508e1 0xe14027879b14f6 0x2c41c3815900e2))))) (q (q (q (q (w 0x18c00580270f0a 0x29200dc01b0f4a 0x22ac36a81e703b2 0x2804330865d0c7a) (w 0x13e11980b116de 0x4c00a8f6f04fd 0x173418e8a0a8027 0x280c5eb87950eb2)) (q (w 0x14cc1f18ea90122 0x1e4c7eb88bb0f12 0x562648159004e 0x1c63df80f10fcd) (w 0x4c493805d14b1 0x8cc058804f00b6 0x10bc08e40138016 0x1c42b780131fa2))) (q (q (w 0x13bc2648027002a 0x8b4031872b0036 0x42411981328027 0x563de879f1d62) (w 0xa745de868b00e5 0x1d7c0cf8749086e 0x2c411987c50ba2 0x2d6c164404f8016)) (q (w 0x3e6c0d0831d0962 0x29143a480a301da 0x9c3e187b9009e 0xe4c1fe86a4809f) (w 0x264c67e835909ca 0xf8c162898506fa 0x8cc058804f0212 0x2fb400a853309de)))) (q (q (q (w 0x2a9a00ac01b0026 0x1bb40cf84791f36 0x12c430f404f8016 0x3e6c2d587a7063a) (w 0x1d144568fcf07de 0x1e6c05883e3009e 0x2fb400a87a50f32 0x166c116801b0026)) (q (w 0x4e0058b150016 0x5ec53d85ef133d 0x6e2438376802b 0x1da2027c0bb0025) (w 0x176009804f002a 0x6ca038c00b033d 0x76412d82050a76 0x262416b8fe1007e))) (q (q (w 0x190c4728161177a 0x1b0c35e86650d16 0x109c5578b991722 0x42439482330162) (w 0x2c0bd8c62807f 0x11e437d873a80e7 0x1ca40bd803f1c96 0x1cac02e872f004e)) (q (w 0x2ee2048c013009e 0x1cc0698ed70582 0x175c397803f1c96 0x174027872b0122) (w 0x4c013817b02b2 0x17612c8730807f 0xf5458689b10309 0x560bd86db002a)))))) (q (q (q (q (q (w 0x11e4397810901fd 0xf5443584df084e 0x9c39480b102f6 0xfc00980150016) (w 0x4e031872b009e 0x2c1e28c071069 0x8b4009867e802b 0xf7423c80ca8027)) (q (w 0x13e0308748807f 0x1192009c0130e4d 0x2c1c288ef00d6 0x48c41f817280e7) (w 0x308c4b140918016 0x244d2895d00ce 0xe1c0138c650122 0x9cc11a8c3e812b))) (q (q (w 0x28e005886f00d6 0x162c136839f00ed 0xc74116891304de 0x20e4466802d1476) (w 0x5dc42f8009026e 0x1ac13982250dca 0x17542cd802710de 0x33fa03bc00b0c52)) (q (w 0x244004895d00ce 0x1b940044067870e 0x19c051409184e6 0x1782033c3870026) (w 0x4dc4c1831d1a8a 0x21bc035827302ee 0x2c01384eb1f5a 0x1447cb8fdc814b)))) (q (q (q (w 0x2c43783631ade 0x18a401380a500a3 0x4c03380770016 0x23345c280c880ef) (w 0xc003805f02ee 0x4c01380770146 0x11c69f40038016 0x243c1cf88cd096e)) (q (w 0x5dc09b8947005a 0x1ac13986e50122 0x1e005802710de 0x241ff89cf1039) (w 0x1c00582731ade 0xc0098067045a 0x1b5c17c8d8c800f 0x13443de879f067a))) (q (q (w 0x1bd4076822d078e 0x15445f873d143e 0x1c39887350146 0x2c00980670006) (w 0x1e00589a68007 0xe0c0358145136d 0x26da023c00b070a 0xe142a38ab70752)) (q (w 0x58c629868680ab 0x13ac005838500d6 0x4c023c04700aa 0x2d7474e804280ab) (w 0x12b2033c5330f32 0x1de3e18749053a 0xf8c55c8de50e7d 0x1a2c35d888100ee))))) (q (q (q (q (w 0x33c428586e10daa 0x64c0cb857100ce 0x1fec18440678006 0x64c0cb802700ce) (w 0x3aec49040678006 0x3ac1f187330ae2 0x64c0cb8067162a 0x4c02a800b0006)) (q (w 0x2584053810c80ab 0x3b9431a8cf10f9e 0x65c3a580270656 0xc0098055008e) (w 0x11e0eb80088007 0x19fa001c0030ed1 0xe116800300c6 0x1563aa8dbb0f89))) (q (q (w 0xf0a033c00b09b5 0x2c26f40778016 0x2ee00583c4814b 0x5da05ec00b0781) (w 0x2c0b940bf8016 0x33e00581748197 0x1a5a069c00b08e5 0x2c50f40d78016)) (q (w 0x36e00586d281b3 0x2dda071c00b14ed 0x2c47940e98016 0x3e6005897e81e3) (w 0x1fca07fc00b131d 0x2c63a41098016 0x46600589de821b 0x340208ec00b128d)))) (q (q (q (w 0x2c316412f8016 0x5160058a8c8267 0x276a0a3c00b095d 0x2c78241498016) (w 0x5660058dae82a3 0x2b8a00cc00b0031 0x2c45f41618016 0x5d60058d2e82e7)) (q (w 0xcd20bbc00b1235 0x2c2d4418f8016 0x65e0058b088327 0x35ba0cfc00b1ef9) (w 0x2c6f741a18016 0x69e0058ea48347 0x1f320d9c00b1bfd 0x2c0b641c38016))) (q (q (w 0x446005811082db 0x318a0e9c00b08e1 0x2c4da41d98016 0x7b600584ca83bf) (w 0x21ba005c00b11e1 0x74a0f9c0911542 0x220e9c385070e 0x1e4648007165a)) (q (w 0x1641a2831502b1 0x2c0f98da9119a 0x9c04882250dca 0x2aac3f6400b8336) (w 0x67c0d941598f4a 0x149c502419f87aa 0xf543e0856700ce 0xe140b781d283eb)))))))) (q (q (q (q (q (w 0x9c028809c82df 0xb405f40518336 0x80649c85ca83a7 0x9c394805d0005) (w 0x1765aa80088007 0x4c78780510f3d 0x25400542058006 0x2e001819b1c26)) (q (w 0x4c00580510005 0xd1c1f18f5e80a3 0x2dfc04f81bd0f7a 0x28c4298c3f024e) (w 0x8cc028806b10de 0x4c10280030336 0xc031800a8007 0xe5f6822d0026))) (q (q (w 0x2e001800d0e4d 0x1f52009c0030e59 0x1467728ef311d2 0x3b940488b2d0279) (w 0x2c009805102f6 0x6440b8405184ee 0x1460288ede812b 0x49e04f80ed11b9)) (q (w 0x27209ecbbd02a6 0x2cb471541538bc2 0x3a0406541718122 0x152c60740b7816e) (w 0x10bc53688408323 0x1a7c36e8731040b 0x155c009829b12ce 0x5c4396420980a2)))) (q (q (q (w 0xc104817b02e3 0x82639d82770016 0x193a105c0031e41 0x1db447f8931024e) (w 0x45469141278536 0x82439e411580d6 0x33a41d88962841b 0x13ac0df8799041f)) (q (w 0x35210fc06b0a66 0x1d143cc896909e6 0x27bc3ad8095022a 0x1443ce821f1dce) (w 0x83400580130536 0x25427a804e80a3 0x7c40ee86f50f76 0x1b7421786f11cda))) (q (q (w 0x1a7434f8683100a 0x14478082f30d32 0xa6c104800b041a 0x7ac6fd404f8026) (w 0x1461c28d23002a 0x964027c04f0e61 0x7760bd823a81ab 0x1eac13b86e51c56)) (q (w 0x2c001804f01aa 0x2641d5404f8e76 0xf540c840d593d2 0x34b404c845083e3) (w 0x27842a189d08413 0x101409a802d1306 0x2440358d2d137e 0xa14030420d832a))))) (q (q (w 0x14458382d503d6 0x395434c86830d1a 0x3bcc3a6820d1202 0xc7908cf900d6) (w 0x13c39581f104ee 0x26460940618016 0x55c20c85a6843f 0x151419282511eae)) (q (w 0x26e40f58379074a 0x88c64b80bb0956 0x3b4015802d055a 0x9cc04888ef01d6) (w 0x65408a8ca1080a 0x9dc3728f0f0006 0x15780d6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17531416866987303042629638),(1,1581242),(3,120407261962393),(5,16644522142),(6,136352328269855),(7,71031291277407797182201887),(8,2040039),(9,1523776),(10,1035938977184825486),(12,1035928528602734689),(13,4612095891077415190557),(14,7708172374925484602595248007774234),(15,1728663),(18,96723216019022082289926176),(19,1581239),(20,8265123232001669980187),(23,8634112174269348003999),(24,9298244504365405536280),(27,2039991),(28,623997044508986239752064303219),(29,127005875159182),(30,129207314366479),(31,39050555330985824511728310938165829646),(32,1414163272303001611),(33,284758249333429941684174258208),(34,299616248522718419313334919194),(35,1053969318881149066),(36,34759975017691210471366678),(38,132506252042379),(39,9150643532931240771639),(40,777497377549609834390539960379),(42,846827157241300861127171514423),(43,1499250),(46,1040424983082451082),(48,626472621950224170928275120160),(49,1892466),(51,123709823844560),(55,1121498574078943347),(56,15100780697),(57,1139539913039151263),(59,13960265870),(60,28110587807869520008265734),(61,37222278560234260733345524105107112070),(64,9150643533478849101855),(67,1892535),(68,1112523810350194843),(71,123707944321057),(72,8671005642624081322118),(73,309521584070432314625576140826),(74,10671595673),(76,132506251927705),(77,129207717257351),(78,246),(80,1010265470147132341388369461270),(81,1053944578124800138),(82,123709823778976),(86,127243907144467898371072031),(90,12550856839),(91,67706930168806900073914401),(92,1053963823471001798),(93,13557612686),(94,13960298638),(95,87971601760398),(96,9298023790046486437952),(97,34759015660898587941011482),(98,102816485187731),(99,343045836467885702436322351259951177130010),(101,87971601793174),(102,66800678634038988901654678),(103,87971601793166),(104,1040434329803808883),(105,120960977617050),(106,8892344059007882240033),(107,114362632560779),(108,13959913611),(109,15237947416834676056152),(110,1540297597712261145),(113,129208053006541),(114,7674485095843945398298),(116,986399381619105906),(117,131956832157786),(119,2535600813684069096083428248813612),(120,1053962173532438726),(121,1117019163707097185),(124,990912328639144083),(126,5030631860631401533583998761517088),(127,132504641192071),(132,13557637262),(134,623989789920938291659305222299),(136,87421711728779),(138,129207314407581),(140,9298172442926029996188),(142,13959880839),(147,41873907156626604034144044817674854432),(151,1053962173062168714),(153,126457394348166),(154,15101231313),(156,37783211994006760236449824),(157,70730425133798510280761376),(158,562197980963481745657591606652452116815922),(159,42041866001037801908814871650300805152),(160,1085496717980999899),(161,132506654949577),(162,123709354016928),(163,1121520016233332893),(164,9150598484838728335512),(167,8855301933377975492641),(168,129758144364746),(169,136354878374003),(170,5111617866868770056634002089410592),(171,5111761502371956347412210722775095),(172,63145348291008883589319002928257589277),(176,74962293200719308108988614),(177,15503802503),(178,16980123835),(179,1121523866068074662),(180,132505379848334),(181,1540284403572727833),(182,87421711753355),(183,71032915311551842991980700),(184,581901339963762706596765098017),(185,87971601793163),(186,1053968769125548203),(187,1053962172860842122),(188,1058472921126363293),(190,128658297323616),(192,138554573144188),(193,37783174906860529969782809),(194,1013430877135962272),(195,129208120254683),(196,1139543212648267933),(197,128658296979510),(198,1139547610627752038),(199,15436308619),(200,76473708761182573487063199),(201,87421510426759),(203,2039922),(206,5132063720829662211352388976140403),(207,1121528814138826912),(208,15772475527),(209,1121528813467697312),(211,1053962172861079694),(214,1135012671697158205),(216,127005002711178),(217,1121520016233693344),(223,337597330142290641263390233007294090002464),(225,132506252296334),(228,123158255616033),(229,36573843362462369485094944),(233,896304297448423559),(234,8671005645374336647302),(235,1053969318881083527),(236,123709554950301),(237,34760196392146835175874586),(238,8265006123571777454113),(239,1085473073916026911),(240,136355079839911),(243,11437499272096353927199),(244,74962256293718160636829811),(246,2880386919247455422540213112987670),(248,76473708761182573487202463),(249,581901339742374756114486255772),(250,76171514199766513856815323),(251,5111721883151140672952911658221590),(255,76171477306278366437712014),(256,7505115550090148393717322071072798),(257,131956831649820),(258,871582634144947686613256175648),(260,76473708761182573151117469),(261,131956831895616),(262,76473229096291560357879965),(263,1085496717980950670),(266,1042420474522751468967538647062),(268,1058470169796780186),(271,72846082531405771624153111),(284,1950094376470577177),(297,819754100241612915),(300,794657),(305,1396207697464320022),(309,9150449855604658192552),(316,93702598165047054264844328),(320,1116998273120755879),(321,5030631850959625915637973905571870),(338,131956831862838),(342,8671005666267070840967),(343,129204898488471),(365,129758144512187),(374,102816485294234),(386,106115557187752),(387,1121531562716274869),(396,12953559197),(403,309519770017737199617038344214),(411,12765709912188456771610),(413,3911088087781599674378),(420,1751956884660830218),(433,1058472916763795594),(434,120410080493710),(441,594277109778700493725553319968),(445,12765628834200420605963),(451,1794187),(458,9335106470618532126928),(467,1117025214175879373),(469,86871619674145),(472,1085496717980868807),(491,9335174030110903509197),(499,120410819158130),(502,120410684416114),(509,8276139231400080858977336694308914),(513,34760011924690706729615386),(517,777497377402035896648162828338),(520,1135043461982658675),(523,12685050024),(525,9335174030109896605854),(544,1085491219952558233),(557,240188176272891670371462545434),(591,1139540462795399282),(592,121510733349021),(593,9150598470542459920441),(596,65890700316483449778528278),(601,1139527816330846322),(604,123158188490785),(610,990912328639144095),(618,1013430876934234265),(619,1013431425482104974),(620,1035951623917617313),(629,15436898419),(630,15705333875),(632,8043645209524696244251),(639,15906717905),(640,1139539362612576444),(642,9335106470618532085968),(679,128658297061440),(685,4237620758467613838740568924691081802153418784),(690,1139534413333717165),(693,1135037413930401981),(701,15237258330353533444103),(716,68312389427989571186147442),(718,134705409581170),(719,135804921208946),(723,1099002567986659442),(728,1013430323420323997),(736,134704470073458),(737,86446239720617418101612566),(743,626472622134709627167352127603),(744,37781108803955435071840278),(746,16712130674),(759,129207314882764),(777,9335156013512968044752),(781,87971601817739),(789,213856219643910),(792,136355147202680),(795,222652312666118),(796,224851335921670),(797,224853617901608),(798,3449143),(799,1139534415481421978),(800,3514655),(802,37782916774058281973399612),(804,6973162026276401446938),(807,299616248522722925113529073690),(814,3383583),(817,9150593972441799458873),(818,3547423),(829,68009604453651418717520008),(831,1966310),(832,103371201177208933120147526),(833,3383607),(838,3383611),(839,3416379),(842,14020088512500852293692),(848,3547457),(853,1950127362490720288),(860,1008909129190473792),(861,3383639),(863,34760196396652087828807702),(864,3514711),(867,1445706064028319770),(868,37782289503680687360966685),(869,3514715),(877,139104395993248),(878,3514721),(879,8670866033784344658058),(882,1058472368484376715),(887,11806208973589243494429),(888,36573585126059736060846112),(889,126458535739597),(890,1135030266030686301),(891,3383667),(906,9335169526511208890573),(909,3416445),(912,3039553),(935,129208052883643),(948,1966314),(957,128658296782878),(985,128655344197767),(990,131957100593242),(992,9187564042676491477209),(1010,65893393987035604224016527),(1013,777502511240898437642916806682),(1016,1085495068377948360),(1026,3449209),(1030,19647258430245742634549270),(1031,42041297796421577053251128640680681504),(1032,9335043393282626437235),(1033,18136064199188913963876374),(1042,129205166981262),(1045,10551947470167238508575),(1050,1035927981263011974),(1056,1585333595798110240),(1057,1585355587641417808),(1059,11437526296992653131814),(1066,725165861937872960),(1067,8154325639884241059904),(1070,127558852821175),(1073,2398346963154150539278),(1074,106115288629401),(1076,37783211994024354503131168),(1077,132506252411040),(1079,10738720922),(1080,10671505551),(1081,2892097),(1083,1139543211977146528),(1085,37783396492986988710068253),(1087,102814874558598),(1088,3383643),(1089,29319845736440270149992480),(1091,2580767),(1094,120409074057355),(1097,123709890978001),(1098,139103322218705),(1099,139103322177696),(1101,139103322218696),(1103,36574286084320138514333728),(1105,2398324448454615703574),(1107,2810167),(1109,3449175),(1114,819742004003135622),(1117,1117015865104736310),(1118,34760196392142437129330710),(1120,12953485480),(1122,1112521614615453855),(1129,102815814008966),(1134,10671571094),(1136,10552596058882324037663),(1137,2015457),(1138,3416411),(1140,4464621025926280831008),(1142,9334894774494520754291),(1146,131957100101662),(1147,136904701657257),(1155,8265123215508995563547),(1157,126456388042891),(1163,1085497268139286727),(1166,846779546565034118),(1167,37783211921949166198521888),(1168,4868238865723254535751849076211744),(1170,1950089428668399638),(1172,102816753819802),(1173,12080996520),(1176,284745856257174233466464870422),(1180,9298275992726473170974),(1182,1196175),(1185,226503757889568),(1186,100615985488010),(1188,13651153631026661179442),(1189,1053944578527314058),(1190,16174710956),(1192,1116976274834137143),(1193,1540340482088296473),(1194,284745856257169717222252421142),(1196,6899902032168378056819),(1197,16174973137),(1200,74961665682618988334882871),(1202,8670811988389457379462),(1203,1441218405574565920),(1205,1139543212648317098),(1207,36572404390318331136303118),(1210,7084369466306188484638),(1211,16712130787),(1212,9150684067525970772082),(1217,1035927981263085710),(1218,3025581310300999901210),(1220,11585073225236054728730),(1221,114359880827019),(1224,1112518315745173705),(1226,716156463526002822),(1227,87421443301514),(1229,11585253399457786454071),(1230,1013416029702013078),(1233,132506252443864),(1237,1116998272919207993),(1240,123709890977992),(1243,13960298655),(1244,16107700405),(1248,136904298930380),(1249,105563720712225),(1251,5030592236878368783466426475479070),(1253,76170591758956942238367832),(1268,105563720744993),(1269,120960977551514),(1274,8670879535237914943603),(1277,1121528813870047413),(1279,76170997470230225832083610),(1281,29319808829438023770046493),(1282,9298244509318241820880),(1283,9335137998014946959541),(1287,123709622419609),(1289,134702725243050),(1293,12765709902292852490266),(1294,11409891470),(1301,139103993348301),(1307,3246942239185514520602),(1311,65289853400927223210492040),(1312,156547503143889362376896553364825867280410),(1313,4612172457769041354784),(1315,129207314825370),(1318,71032730812568866141749404),(1324,1288059732145463322),(1327,436943330768375441549372705586800878829600),(1335,1121530463808970968),(1340,1121532112673710297),(1346,1121528814004240556),(1347,85772108046369),(1351,309521584070535900715809177632),(1352,98416425255046),(1357,129203757637771),(1360,981886983818403975),(1362,554644290319046350903282720827),(1363,27808651527870649867649046),(1364,74659803473379272569782472),(1369,1139544860908806301),(1370,1139544862318362829),(1375,33853944816845430664527916),(1376,981871590655615111),(1380,534850550051423518200377278598),(1384,103916265373864),(1390,1139543212648267957),(1392,139103053611165),(1395,132506990485703),(1400,15200409883151800991773),(1405,1108012517094400166),(1416,139100906021032),(1421,136903761952921),(1422,76171514222288359344644211),(1423,136901614207129),(1424,11806479192865622130720),(1426,1441220604597854240),(1428,1139539913106481325),(1429,1139547609687875765),(1434,616564265563687257995042103411),(1441,842273747645841542),(1443,842273747646120104),(1450,127005002817671),(1451,4612095886679368613917),(1455,134705946779861),(1456,5050929130655119789596785495417041),(1457,309521584070553915114050027549),(1459,1121523865061097589),(1460,69521204522110359302250644),(1463,1288059732145463310),(1464,120409073868934),(1468,9298244509318241714379),(1469,623997044324487281514628415696),(1470,1139543212648243404),(1472,842266599142613106),(1477,1747454385418018892),(1478,1135039063265132731),(1479,9187564043225642926248),(1481,1121523315305160857),(1482,66800641758581733673123996),(1484,1540294300586934294),(1486,309521584070535900715876286496),(1490,1112517766459113673),(1497,136904298930385),(1498,1139543211977171160),(1501,103366643761299),(1502,11437499272096421175318),(1503,9150449853955188408377),(1512,9187591041181961060522),(1513,238048629981216),(1514,563003285641371677),(1515,100066162573335),(1516,129205167079578),(1519,103916399558813),(1520,1842004685268148230),(1521,114859759342597481028821024),(1522,4611978784841578840090),(1524,123709890822301),(1525,2332717292293651395036583345496090),(1527,29319808829438021958082586),(1528,68010084159090768928293020),(1531,129205234262170),(1534,986375739837407374),(1536,119861331779730),(1537,1035951069798907993),(1538,1139543212648267948),(1540,124807925784691),(1541,1108013067185963177),(1542,1112509519048122522),(1543,13960265887),(1544,87421510402183),(1545,864791194214334487),(1546,9298140883638609731611),(1547,869297544567799922),(1548,1112498521582665895),(1550,1112516116586635318),(1552,1917031),(1555,1098981675721973874),(1558,9297870667657008095262),(1559,9799065738),(1563,8264825944946160115767),(1564,9298023808193931870364),(1565,1053962172860981386),(1567,1053944578527420558),(1570,1085490666304405656),(1573,129207784661162),(1578,11437499272096421175334),(1579,1135009371148263485),(1580,100065759912075),(1584,1085493967590776966),(1588,128108541304966),(1589,126458401448070),(1592,2066283061724913590286),(1593,129207784546474),(1596,8265006121920630620221),(1604,10738720918),(1607,102816753819818),(1609,1139547611097555148),(1613,139103993348269),(1614,12550774938),(1626,9335151511563211866284),(1627,129205166882958),(1628,131957100380224),(1629,129207784521915),(1630,1135028616763613340),(1631,8634112174267804237958),(1633,9003029042994028437618),(1634,16174710952),(1635,1974452),(1636,74961702688698230177996858),(1645,5050929130654935304139999012110488),(1647,9298140884736309698590),(1648,1499200),(1649,102816418095243),(1654,1116994972370542650),(1655,891813342204723335),(1656,136354475475033),(1657,76473745681697816966865112),(1659,1053965468308422745),(1660,139103321710745),(1665,846779544618852486),(1666,134705946517685),(1670,9335137989766931775669),(1672,123158188507169),(1673,136905372827849),(1674,135804921208999),(1675,8043645190834743615543),(1676,1135036314150248635),(1677,37783211921949165929889821),(1681,129207314366606),(1683,157784281153568),(1696,132504641331335),(1697,950359589014364275),(1700,103371422700243763445039126),(1702,8043492070650799120522),(1705,1747449987975569480),(1708,65893947393870761792094364),(1714,128658296963244),(1715,12618117945200270843926),(1718,5131994359914411224210022936608790),(1720,309521584070576447957808676896),(1721,1058472370967806152),(1722,102816753746090),(1723,1139513522210095258),(1726,103366643785875),(1728,15503540359),(1731,129205166858375),(1736,226503757856800),(1740,11409866898),(1745,94911671576630870917136428),(1749,1013416029702013070),(1760,37782510950181810334679046),(1764,1139540460647653546),(1767,1121530463808970936),(1769,139103993176234),(1770,132506923409578),(1771,1085496717511073962),(1773,9076816017639599128690),(1777,11437733493362508881970),(1780,9187577559522083152025),(1781,1013431426153185422),(1786,15385102504420222361626),(1787,846779545558401138),(1794,8265123215508995792923),(1801,16108044518),(1802,9150404801458388541468),(1806,34760011924690155161772054),(1812,131956831666206),(1816,1585333595798208544),(1818,102816485367922),(1825,9335137985368885264541),(1827,136343804387383),(1831,1116979579207753758),(1833,12953485484),(1834,11806461178467179749408),(1841,123158188458017),(1843,94905288935630121780789279),(1844,1917158),(1852,916150590515489564039867416606),(1853,8043645193034236928064),(1864,8855301930079440609313),(1865,12654984380961251581974),(1867,76473708761182573486997692),(1872,1139513520599122034),(1878,9298140900131283918875),(1880,136355549888632),(1887,837753100084912186),(1891,626472622171535567917967384691),(1892,1562782060006227994),(1893,11585046203638290464813),(1898,11807033199947460124704),(1899,86871888822305),(1900,9150449851754554531870),(1910,138554170458236),(1914,8855446047466539458593),(1916,1917041),(1917,12987070831177367224352),(1918,128658296766492),(1919,128658297274458),(1920,96718677800160054364004384),(1924,138554573111420),(1930,1117024664016519257),(1932,9150593986731289845789),(1933,981871590654828571),(1936,131956831944768),(1946,123157584338977),(1954,8670811972445465002098),(1955,34759864256161974921388057),(1959,9335169526510873321587),(1965,37783396492986988106031126),(1966,98967590617230),(1969,31132939250394243316989962),(1977,1932107468168167494),(1978,1558308699096301594),(1979,139102986379445),(1985,136355549880529),(1988,9187577554574280925337),(1994,5050924176174104597015996065366172),(1996,1558308699163549722),(1997,981886983817388059),(1998,1139544860841803964),(2000,1139543212648120507),(2004,309519768837001462063827255318),(2006,15772434571),(2008,1139543212648169641),(2011,129205167005838),(2013,1121532112740901034),(2014,9298167939323516395550),(2023,4464634546622512422937),(2024,1117015867520663641),(2027,131957100298294),(2028,8744319691473646215200),(2039,9150566931048664883227)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456980 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d12110cdeb0149 0x1aec110819901ba 0x303c1a383310d32 0x8d614d83d500d6) (w 0x8861ea806b0441 0x254c6074237832a 0x1d2211dc75507aa 0x3740f5873f16ae)) (q (w 0x9dc04e8c190446 0xde4115834700d6 0x1ac0e18051181e 0x1aec346827707aa) (w 0x66411d8e550d32 0x395434c86bb0442 0x4c11a823718ae 0x13c00580610cfe))) (q (q (w 0xe9c2f784ba80a3 0xf5443580a5028a 0x1cc10681f280c3 0x2c027817b04ee) (w 0x55c0f9407380a2 0x1440bd804f04ee 0x2a1a039c00b00e6 0x1440bd8007022a)) (q (w 0x1e039820b0016 0x1c039c17b0441 0x1cec027800b00a2 0x3b401e84f0800f) (w 0xf60018a5916de 0x1dca027c1dd1cc5 0x237201ec003007a 0x1a6404f868d1336)))) (q (q (q (w 0x1461798b211f52 0x6540ec8bb3028d 0x27ac02d803e81bb 0xfe1c28d23148e) (w 0x324a0a2ca5901da 0xe040a841479456 0x2ea0a8c559079e 0x116402d834706f2)) (q (w 0x1aec440815f084a 0x55e37086d50cca 0x2c741a28b611ae5 0x51c1c285ef0a8e) (w 0x1a3476541d989d6 0x1a3c3f541dd957e 0x51401f865f01da 0xfe3db87830fa2))) (q (q (w 0x1a641498b210079 0x1a4c34686050c82 0x2d7c6b9840b0b02 0x1c0a885ef0682) (w 0xf633f83850a8e 0xfc01e89910689 0x51c0018c4b03d6 0x544395823309d6)) (q (w 0x290201ec67f000e 0x1f6c3e28ead07c6 0x1ea201fc2330f06 0x1da0a2c7ab064e) (w 0x154c1e38fbb043a 0x79a0f9c61109a2 0x2f8434881c10c7a 0x2c4119881305a2))))) (q (q (q (q (w 0x18342c18b668383 0x7040f582070a92 0x2da40f980a10c76 0x2c6c36186e10e3e) (w 0x1d7c3a486ab012e 0x54427587b90f76 0xbcc11985d10682 0xa5414b82930306)) (q (w 0x399a04bc0b11f52 0x25c050c82b110e 0x25e11980b1028a 0x1a3436e871903e5) (w 0x2c7c1688b690d26 0x154c32241c183d6 0x79e2a8854906f2 0x13441c8842d0675))) (q (q (w 0x1b2c36e84591df6 0xb4420186930216 0xbcc1f181e703d6 0x1dcc3bb8cdf0eea) (w 0x51c29983f7012e 0x51204bc23309d6 0x3702085c7730162 0x41408080290af6)) (q (w 0x290c06186991f7a 0x154c08582f3164a 0x25c1a283551a26 0x14cc001803d007e) (w 0x1cac11984eb028e 0xa6003867f02a2 0x180430185c71509 0x2c6c01c87491636)))) (q (q (q (w 0xa4c05087490073 0x8cc05881831f52 0x1a6438c855a807b 0x25e349868d0dba) (w 0x109c58d8bd70d7d 0x89c01e87268143 0xa40ec803f0216 0x51c299800302a2)) (q (w 0x1cac003867f09d6 0xf6035820e8053 0x303c1bc83c708b5 0x3b4550835318c2) (w 0x23740c989948203 0x7da080c0950202 0x1e6c3a28ebf014e 0x4242a181e6820b))) (q (q (w 0x25408081ad1a26 0x1e641f1847f020a 0x1ac001879b0f4e 0x51c014803d0dca) (w 0x9dc003867f09d6 0xa6405389248213 0x15602a87550d86 0x6b43b68c1517d5)) (q (w 0x1f141f18055012a 0x8cc00187b70fa2 0x150c68981c08217 0x4dc630883500fa) (w 0x265c37a88dd1542 0x14468b80951636 0xc3d487b905e6 0x89c0a886e500d6)))))) (q (q (q (q (q (w 0x9dc084810b0466 0x13ac0a38029007a 0x1afa09bc0070cfe 0x2543a38c130862) (w 0x1a344a141458eba 0xbcc0f381eb05a2 0xf8c00d847f028a 0x14404a8c368307)) (q (w 0x60c0e0c7ab0ec2 0x42c09b83e30036 0x9dc00181090466 0x13ac0a38029007a) (w 0x1e9a084c67f000e 0x2c74080410b8216 0x41423f83e31636 0x406085879b0f32))) (q (q (w 0xa4c14c80391a2d 0x237201cc7a900a2 0xb4407681eb1306 0x51404b82f31312) (w 0x6c035827708fe 0x6c0e0823307c6 0x404119803907c6 0x89c01e81090216)) (q (w 0x9dc00186e502a2 0x1c33f84eb028e 0xa600381970052 0xa40bd81711a21) (w 0x1092014c00304ee 0x228c11c84f90d86 0x2a9c7cd80990e8a 0x1dc43cc80b107c6)))) (q (q (q (w 0x11e4001879d0f2e 0x1ea40588e1c8073 0x19042e140978ee6 0x262439386930162) (w 0x3f6468941019e36 0xfc179810117d2 0x324c2998039012e 0x11e41ea81b302f6)) (q (w 0x5040a889c11346 0x1c33f802909d6 0x2a8460840398006 0x303c65e8353023a) (w 0x13ac0a0803901ba 0x27044d18c9307aa 0x19fc014800702a2 0x67a003c007032e))) (q (q (w 0x29c7d4402982f6 0x27c06540398532 0xc07e8796807f 0x1ddc2178282812f) (w 0x48c69140cb8f02 0x58c065806b0012 0x22f207ec387070a 0x26ac3a38c1303da)) (q (w 0x10bc0218e7b012a 0x9dc3da87ab0f52 0xdcc3e1404380d6 0x41662c81108203) (w 0x43c46e809f0951 0x26ac67881050012 0x4260d08277012a 0x30a080c1010f71))))) (q (q (q (q (w 0x10bc3b58fef05e2 0x280c474876a8187 0x4041f180c31242 0x1d8470280448187) (w 0x10c08480c30f9e 0x3f427785330196 0x9dc0038081012e 0x20439340438006)) (q (w 0x35b204bc003000e 0x12c40388e4f17ae 0x1c8478040c38f02 0xf8c06187830402) (w 0x1e0413b81790eea 0x3c6c02287568187 0x1dc43b980c302de 0x1c040878112ea))) (q (q (w 0x30e13b80430006 0x359a07ec1950b61 0x186c1b141019d26 0x29c4aa4109832a) (w 0x112085c7490ebe 0x29c46e873f01da 0x1b046b34045813e 0x2ef449886890e7e)) (q (w 0x49c67c810b008a 0x29c3a9410b80a2 0x1dac67c89310223 0x424028810b0fda) (w 0x385400d87ec80a3 0x1f0c1f1809519f2 0x61c02889510536 0x30c39582330e5a)))) (q (q (q (w 0x9dc0218003000e 0x7f44fa8a9a8087 0x21bc1b1805180a6 0x10c0bd8007012e) (w 0x259c43982048087 0x2a3c3c180538aae 0x9dc3c08975085e 0x25e68887770ee6)) (q (w 0x30e11384b11809 0xff421e839d03b9 0x2a3c09c891f0d32 0x1e0c49c8f0105e6) (w 0x14cc04c87410186 0x30e11987810aee 0x19e413c81af1b45 0x5c084c6370ce6))) (q (q (w 0x3dc341868d108e 0x24c4327869901f6 0x30c3ab82f10dde 0x8cc3c084ef0a66) (w 0x3de04c89e88187 0x1dcc04b80d50185 0x9dc3c089750ee2 0x10c00180070102)) (q (w 0x6244628ae08103 0x45402a4097813a 0x8cc2178a8f012a 0x297c54740558536) (w 0x25c02a87d11e02 0x42202ac29b0466 0x24c402080b30156 0x1d84341868d05e2))))))) (q (q (q (q (q (q (w 0x14cc4b380530d32 0x14e14d823309de 0x10400b80750211 0x1a0c3468c55177a) (w 0x5e72a864f0d32 0xa6c02a8053035a 0xc00384ef0a66 0x20439582330086)) (q (w 0x18e41fd40538026 0x2ac34686f70082 0xcb449886990166 0x1cea02ac2f10466) (w 0x186c027405380a6 0xc02984b902f6 0x3f3c3cc404f8102 0x1e9c3a280fd0b5a))) (q (q (w 0x20402182090132 0x36a029c7a5009e 0x11e444a879919da 0x21dc56e8a070332) (w 0x259c5be81bb0d32 0x10c1138f4f0456 0x1e5c3d2804f0102 0x135467640758006)) (q (w 0x2d8c5ce8479084e 0x1d6c03a81ad0f4e 0x1e943cb8bbf00a6 0x13c04082770006) (w 0x1d1c7ad87a880a7 0x26ac3da821f0f6e 0x1f14053810080eb 0x3b401f40318062)))) (q (q (q (w 0x65401880931f52 0x1fb401c87528063 0x26ac07e80750062 0xc613b82090132) (w 0x10dc56e804910ad 0x9dc3a38c130376 0x2ef201cc2270c0e 0x259c34c8683008a)) (q (w 0x21dc0cc84a30072 0x9dc7a7822b16fa 0x5a01cc0310992 0xe40d6872d0536) (w 0x8cc00384ef0a66 0x20402780530062 0x15200bc0030086 0x6ec43b82570946))) (q (q (w 0x89c7a7822b16fa 0x13bc29982770c0e 0x56422081108073 0x1a6c34688810e36) (w 0xbc419689310d32 0x1ed4018876b0072 0x2040278053002e 0xfe00380030086)) (q (w 0x11043e183e30035 0xe43f6803f12a2 0xc400b87b50ed6 0xc00380530466) (w 0x1cc02780810086 0x5e0218081009e 0x18a00dc2590f55 0x9f200bc007002e))))) (q (q (q (q (w 0x440034031914e 0x48c46e4007802e 0x2c6c5c98b8e802f 0xfe04a81048073) (w 0x5ec43880b71cc5 0x3a4404a814e8087 0x1cd42b787cb1dea 0x98c61f40459972)) (q (w 0x10c05f80cf013e 0x1260bd80070006 0x13e0ca861b0145 0x2372029c0070ed1) (w 0x11a02ac06b187e 0x11e035838717fa 0x1c4a581bd1145 0x18ac5c585ec80eb))) (q (q (w 0x100407d8805101e 0x1a740598479091e 0x24c4378864f113e 0x6743ab82f10dde) (w 0xe1c0eb800900da 0x13b42178ed900a6 0x343c08013000e 0x1b613b872b0006)) (q (w 0xd1c1e3856301e1 0x1b7434084d3040a 0xcc434c869f0d76 0x1dec2178d1100da) (w 0x9dc3bb8ed90f02 0x14c0098003001a 0x1a0c09e406d800e 0x206035829b0466)))) (q (q (q (w 0x18c4049c29b1b22 0x1b439580070026 0x1cac049806c812f 0x3b247cc40998026) (w 0x3c643e18fef05e2 0x11e04a80470ed6 0x24c403a803f0ed5 0x11c4d58753014e)) (q (w 0xc04b809900d6 0x8cc003801304ee 0x12e201fc06d0e56 0xac00480c902da) (w 0x2fc0678083187e 0x1b401f817b0086 0xae00382770006 0x13c0408af11df9))) (q (q (w 0xfe00386310536 0x4c39580930015 0xd1c2138f4680db 0x128c60785050ea6) (w 0x1b436d83d519f2 0x4c0298277007e 0x2c015872b000e 0x14c015800b00e6)) (q (w 0x5a427f849e8057 0x88c0178c19181e 0x9dc0358175143a 0x2740318227000e) (w 0xae015800b00a6 0x171462a82931b9d 0x23dc0b381bb037a 0xfe28f822709da)))))) (q (q (q (q (q (w 0xac0038c210319 0x29c018816a80db 0x1d22018c79b0e8a 0xfc7a386891ee6) (w 0xa4c15d8f9d0062 0x29bc6e7842706ce 0xd1c0dd85c5060e 0x59c2848c0b037a)) (q (w 0x175c113800709da 0x18c029802b0a3e 0xe466d403180da 0x175c28f83d71382) (w 0x9dc001803100da 0xae0158053044e 0xc619f87f11569 0x1c9a01cc0071cd1))) (q (q (w 0xac39e403f83be 0x1ce4ad8b7a80db 0x7b2024ce470091 0x21047188755014e) (w 0xa6c04080950daa 0x1fb43c1812700d6 0x10cc03c40758fa2 0x2a3c4a48139073a)) (q (w 0x10439d85ad0d2a 0x1a3437b871b1312 0x3ea434c869b0166 0x10617982331642) (w 0x3b6414d804712a1 0xac13b80750082 0xc0068039000e 0x11e39582330026)))) (q (q (q (w 0x33c34280ed1be9 0xbcc68880490086 0x5ec395801b00da 0xe200dc003008e) (w 0x31644a5404780c6 0x6c023404980aa 0x6b4664889e8037 0x1dc402785ad0442)) (q (w 0x1e5c3d387a5177e 0x34029802b04ee 0x156003801b0006 0x1fb43c1804f024d) (w 0x3401580070f6e 0x13e02a801b0006 0x4c02084a30441 0x9dc02a804f0e4e))) (q (q (w 0x14c00d8003001a 0x7840244041808e 0x70c03b819916f2 0x9dc03583d50442) (w 0x14c00d802b000e 0x1c06a8772800f 0x6c001800d00a6 0x1e01c80110082)) (q (w 0x15c394401b8e52 0xabc01d402b800e 0x19fc005806b0036 0x13b40f48fd68073) (w 0x18c33f80070072 0xe600d80370cfe 0x2201dc0370035 0x5e1c38945002e))))) (q (q (q (q (w 0x10c020c2af017d 0x63c0b940439a22 0x10a023c17b0146 0x1ac020404982f6) (w 0x5dc09783528083 0x2e01d800a809f 0x197436a84d302f9 0x3a5c32480128077)) (q (w 0x4fc1e981eb01da 0x7c40c8896b11ba 0x2c275801b055e 0x3cc0be40538072) (w 0xa1c04e40558f66 0xe34026898b0446 0x1541ea81c30e2a 0xe402987b3002e))) (q (q (w 0x5e005806b0036 0x1e9a01ec03d0071 0x1e943cd8799037e 0x1f4455287b8809b) (w 0x1b243b540538f9e 0x14c00c87ed0f86 0x4cc08783790026 0x2374028806b0012)) (q (w 0x2c01e804d055e 0x6c00b853309d6 0xec41f180e48027 0xd45f28cef0f8a) (w 0x88c04a81eb19e2 0x35041158aa119c2 0xe40268013039a 0xf4076853300d6)))) (q (q (q (w 0xabc46e84eb002e 0x432009c01b0016 0xe0463583530682 0xf5404d81c3181e) (w 0xabc46e803d0026 0x1ac275801b0072 0x152009c0170016 0xe400b801303fe)) (q (w 0xdc005806b0036 0x21c00d80570036 0x161c06b400b8036 0x3cd400c87768027) (w 0x38c50783aa802f 0x1dcc00b83d510d6 0x5e0bd80410f02 0xe400b80470e4d))) (q (q (w 0x34003800b0e52 0x10406a40178006 0x66670817b0092 0x2bec00980a30e4d) (w 0x73c00c84ed10ba 0xc00680170bbe 0x2c394817b0072 0xa4021400d800e)) (q (w 0x23c688401382f6 0xe40018013008e 0x1c0058729001a 0xc4fd8cc48007) (w 0x1ca401c800d00de 0x1cc2001c02b000e 0x2de405e400781e6 0x3604d80088017)))))))) (q (q (q (q (q (q (q (w 0x4e3d48d670e8d 0x204200bc2cd0005 0x594001401988d2 0xa62cf809c8037) (w 0xe1400a80e9185d 0x15c00181fb1216 0xc1c28cbb09d6 0xc00c89588057)) (q (w 0x23430c80f88033 0x6600180191776 0xa01ac23d0005 0x38d400140398486) (w 0x1061818002807b 0xa021c30d0005 0x7ec00140478616 0x13609680028093))) (q (q (w 0xa028c12b0005 0x4a40014053823e 0x1b6092800280ab 0xa037c2df0005) (w 0x44c00140758236 0x206090800280f3 0xa041c1170005 0xb9c001408d85c6)) (q (w 0x25617280028127 0xa04bc3130005 0x7bc001409985d2 0x29e0fc80028147) (w 0xa055c2d90005 0xb7400140b38622 0x2f65098002816f 0xa061cb290005)))) (q (q (q (w 0x2e0400140c99656 0x3565dd8002819f 0xa06bc3050005 0x209400140db984e) (w 0x39664e800281c7 0xa074c9290005 0x340c00140f1991e 0x3e65a3800281e7)) (q (w 0xa07dcd590005 0x35f400141019aee 0x4266ba8002820b 0xa085cb710005) (w 0x21fc001410f9622 0x44e5ef80028223 0xa08acb950005 0x25940014117923a))) (q (q (w 0x47e6fb80028237 0xa090ca4d0005 0x2f64001412397ee 0x49e2628002824b) (w 0xa094c2190005 0x3724001412b99c6 0x4ce16d8002825b 0xa09bcfa10005)) (q (w 0x2f44001413d9f6e 0x5064468002827f 0xa0a2c9590005 0x23b400141478b32) (w 0x5462b28002829f 0xa0acc7e50005 0x2acc00141638dbe 0x59e60b800282cb))))) (q (q (q (q (w 0xa0b4cd050005 0x242c001416b9e8a 0x600b800082db 0xa00bcb8d0005) (w 0x27fc001416f9a32 0x2d605a800282e3 0xa0b9cd870005 0x3a84001417585da)) (q (w 0x5e6469800282ef 0xa068c0d10005 0x1ae400141839686 0x3160628002830f) (w 0xa0c4c1d50005 0x1d3c001418d996e 0x6464708002831f 0x3d72001c00f0005))) (q (q (w 0x6560ba800f81ca 0x29645b780ed00b6 0x6761bc80148333 0x34420cfc02b1c25) (w 0xa6c68d41a18392 0x3bf42a785ad0922 0x8b40c586311dda 0x3b1c39881ad833e)) (q (w 0x1a411580ff0376 0x6be004819f044e 0x256c07f86f30689 0xf9c00481b380d2) (w 0x29c0cf814707da 0x6f602484e902a6 0x6ec1f385c10b4d 0x240dfc22b0366)))) (q (q (q (w 0x54c0de81c180a2 0x13a4053819f044e 0x8ac08f41bd8092 0x6f403780ab02a6) (w 0x29643b940ab833e 0x1a84332832f0f0e 0x6f60ba8cc6823f 0x14c66380430359)) (q (w 0x1cc40cf80ab037a 0x10c0dd41ad8056 0x1440d681ae8387 0x67c0de8053009a) (w 0x7020d6c02b0156 0x13a411380990282 0x50401e8cc68283 0x67c055802b035a))) (q (q (w 0x6b61168d108157 0x1da055c19f0156 0x6cc4ad821d18d6 0x274116841b181a) (w 0x33dc2b98c02835f 0x153c77e8eed17aa 0x9c4073817d0367 0x5340d941c1808e)) (q (w 0x99c0be80e70356 0xb401181c1012a 0x18142c3807718d2 0x87449580e90b8e) (w 0x303402c822d0456 0x6f40d780730686 0xe1c04e802b044e 0x349a011c19f0156)))))) (q (q (q (q (q (w 0x3bf47768a590602 0x1663bd818b0a9e 0xf1c004806900ed 0x28dc52c83470076) (w 0x1c9c20d84270e52 0x14c028822d00b2 0x67c015802301da 0x8e0d083870156)) (q (w 0xdc003c0b5000d 0x384a011c0230077 0x1a400740598092 0x3e06781750012) (w 0x167431180cd17ad 0xa040dd8c9b0abe 0x2b0404b808d007a 0x27c0718189027a))) (q (q (w 0x3b40ae815b00b6 0x5cc08840739ba6 0x16c0c6409f9a9a 0x2ae0ad815f01da) (w 0x65c00d84eb002d 0x3d741da8fb0819b 0x155c09b812d0376 0x123407741378092)) (q (w 0x1c6c402860b0bd2 0x1a6c34e82ff05f6 0x16b414d83310272 0x1e243dd87c50f52) (w 0x4e614d800281df 0x10bc434414d8f6e 0x5343ca415b8b5a 0x154c11680ef02b6)))) (q (q (q (w 0x89c09b84eb0a92 0x1ea2077c0490e76 0x4e63c4822d0272 0x1b5477d80c70f6d) (w 0x8b421781910cba 0x3c0768227026e 0x1cec077813902da 0x31e011867f0092)) (q (w 0x57450d805b0339 0x1b8436a86651102 0x31c3ca847f1c62 0x3bc00780ed0272) (w 0x19fc113813702da 0x1c9c024873b0046 0x1834175813e818f 0x2c6c30285ab017a))) (q (q (w 0x1ea400182931a2e 0x1247dd85530f8a 0x3be0c8865f0e36 0x11fc6a983490fb5) (w 0x11640818107085a 0xf8c7ba8b99084a 0x198447288ab01de 0xde405881910cbe)) (q (w 0x3be02489770aa2 0x4fc3a081691f11 0x79c44182eb0862 0x337c3c183e30142) (w 0x8b439480ef0eea 0x3eec2a8858306f2 0x31c04e819712ee 0x89c09b80491baa))))) (q (q (q (q (w 0x1eaa050c0230cfe 0x1e2c11686630006 0x120c1ac8f628007 0x10940818107090a) (w 0x22ac7ba84591a92 0xf8c32f866111ca 0x15441bc80b10322 0xc04e819712ee)) (q (w 0x1ddc3e387b90fa2 0x4dc02480a10f16 0x6b4011867f044e 0x390a001ce690cfe) (w 0x5dc259806901fe 0x1a0c6f14023812e 0x35434c82311b32 0x28614d8331011a))) (q (q (w 0xa063c42f0c61 0xe0018037000e 0x116400085390b29 0x2a40578be306f6) (w 0x1a8444086f70e36 0x1b8436a86d702ae 0x2cc082400187c6 0x74c02740a98376)) (q (w 0x2be035816d1876 0x1b940b580650319 0x51c01e8d6481df 0x13a446e80e5003e) (w 0x3fe0a9805501de 0x89c09b41038006 0x272a082c01b1e42 0x41437a816f08be)))) (q (q (q (w 0x1ac024801506f2 0x1b5435089671102 0x40c21788430dc2 0x3bc03c80ed0e52) (w 0x5cc644873b02a6 0x303c1e38049106a 0xc372806b02c6 0x43c0508186820b)) (q (w 0x1b1c19940a18c0e 0x1bd40b78c790f56 0x1ee44b080a10fa2 0xde40b98c89020a) (w 0x1cec00a8835143a 0x3b4394810300d6 0xc0a980ef00f2 0xe8c31040a18092))) (q (q (w 0x4bc4db8aa9071a 0x1ac097850100d6 0x8b45ea854e81df 0x384c77e80c71dda) (w 0x1bc6ed80ef00f2 0x237405b800509d2 0x30ec035804f005a 0x40c050816d005e)) (q (w 0x16398800302a6 0x2fc05781730121 0x140bd809180d6 0x60a002c0030206) (w 0x634092806500be 0x16003800480bf 0x52c5fe8c451c25 0x21bc1c380f30012))))))) (q (q (q (q (q (q (w 0x7c069806b0056 0x1e001805511ba 0x384c68984a11889 0x1c0c9811d09fe) (w 0x21bc46e801f01a6 0xc02a80050056 0x30ec016804e800f 0x1ac0b688dd031a)) (q (w 0x2860038003005b 0x84c2c2818f045d 0x4f402484eb0a92 0x1ac0b18c0f032e) (w 0x1b4077809c815f 0xc045e940bf8006 0x8b419b854f0d9a 0x384c77f8eed1dfa))) (q (q (w 0x31c2ea8dda818f 0xbc03780b7017e 0x1c00280af09d2 0x1b4040807901da) (w 0x242002c0030142 0xc002817b000e 0x8740ff40038076 0x253401e8100800b)) (q (w 0x140a980590146 0x1e001804900b2 0x54c003816d001d 0x3e49e8f5c800f) (w 0x8ba01dc0410375 0x259c7904041943a 0x10dc2f64059854a 0x79433d87471356)))) (q (q (q (w 0x1f401287ad0a2a 0x6ec0988d4d03c6 0xbac02180970166 0x1cec015816d000e) (w 0xc0248dd30036 0x197434c8661100a 0x2242588164804b 0x1e606a808d0262)) (q (w 0x19ec28a8e4f0395 0x1f43bc89750ee6 0x353403981e303ca 0x2cc01281bb001e) (w 0x1e41758043012e 0x6c6e988e30e6e 0x5b40a980070006 0x3e024873b0056))) (q (q (w 0x9ac1c08a0f147d 0x2f5c01082ad0376 0x54071816f0422 0x57402d8189143a) (w 0x12407680030156 0x5b4003800f013e 0x121c10140158056 0x3c2402c801d0632)) (q (w 0x76175804901d6 0x72010c9b90651 0x1974472871b0d32 0x1c07680150cbe) (w 0x56007873b0056 0x54c00a80290119 0x38a400780170092 0x268c65e8032801f))))) (q (q (q (q (w 0x35340d28a0f0cf6 0x11c1388ac100c2 0x8ac01e80f1011a 0x4dc6ea822d198e) (w 0x124015800f044e 0x5b40a980070006 0x5e200ace13001f 0x1bc0518051037e)) (q (w 0x36c3098ae6803b 0x2b040988a0f06a6 0x1b6c0118715034a 0x1400183d50036) (w 0x541ea801d02c2 0x54c0038003016e 0x7600784e902da 0x330c0458c011345))) (q (q (w 0xf405e814112f2 0x13a400e8015198e 0x54c0038003001e 0x19c5f88184800f) (w 0x154409984690b0a 0x1241168dd700a6 0x8940b38e52801f 0x1c001808f0092)) (q (w 0x3844e1401582a6 0x541168e12803b 0x1e0018007011e 0x270a00ac8651dad) (w 0x8b4066402381ee 0x9611680071c26 0x15440998019002d 0x13ac7098049024a)))) (q (q (q (w 0x7d40d781bc8053 0xa400180070056 0xce61687728053 0x3c0fa87c11769) (w 0xc0038029033e 0x1864033400f89d6 0x6340918029876a 0x1040148078808f)) (q (w 0xe244e0855f008e 0x31cc0998017013a 0xc00380490aa2 0x3c0128e1309d6) (w 0x17d42f880308053 0x37a40d240319382 0x10606481650376 0x226c2938f95198d))) (q (q (w 0x21dc67980410962 0xc003809d0062 0x960148227004a 0x2812018c0490379) (w 0x2de2020caa9174a 0x68c4d184d90bea 0x238c020c3d50082 0xc0038025001e)) (q (w 0x2b4408a40478052 0x268c25584150c0a 0x29e4018810d0b06 0x15446398133013a) (w 0xf5411580470092 0x3c2758003000e 0x65c0128029044e 0x3e07f8007800e)))))) (q (q (q (q (q (w 0x84400b8d150119 0xf5404e822f0186 0x38c09e8c0f09ae 0x66c035804902c6) (w 0x3bc0ff8e12804b 0xbc03780b71bb6 0xb4040802509d2 0xc035816d0122)) (q (w 0x3e0078153000e 0x64548899d1871 0x49409180fd00ca 0x1b940168129031a) (w 0x25dc2a88fbb032e 0x3c0038003013a 0x9404840198092 0x1c372801900aa))) (q (q (w 0x3a459a40198006 0x4741b480f30652 0x18fc44989b1181e 0x36ac00f80e5024e) (w 0x21bc01688dd032e 0x1c00180dd00d6 0x104709401f801e 0x27401780b701de)) (q (w 0x1c02a806d0006 0x1e00f800f0032 0x6ec0e281e30511 0x23404b80431a9a) (w 0x32f4564400f8092 0x6ec033807d01e2 0x1c45078d4d0262 0x694030401987aa)))) (q (q (q (w 0x5c11580190226 0x46c0468217001e 0x4cc6398fad0306 0xac02b84eb006e) (w 0x1c001809b004e 0x5e709800f8092 0x14021822b0151 0x45c0c1809902f2)) (q (w 0xc00380b5070e 0x29c10e804e800b 0x26200fc007016a 0x7c115822701f2) (w 0x1a002c007000a 0x5c0028025806e 0x2d40bc4029801e 0x7c003802900a2))) (q (q (w 0x70c046401f801e 0x21ec77e402b82a2 0x2402880831dfe 0x3bb405a81ff0096) (w 0x3c01586310a9e 0x8ac01380230052 0xc00b8057003e 0xd4663400f800e)) (q (w 0x940038017001e 0x204036800c801f 0x15405a8cbe801b 0x1433f401780da) (w 0x16007800700be 0x3c002800d002d 0xe01280070006 0x1639b81251df1))))) (q (q (q (q (w 0x1a403b8f830a19 0x1da2003c1d106a2 0x5d4460400d8092 0x218a007c00d0452) (w 0x38400bc72d17ae 0x395200fc0cb0352 0x31c410a87730d3a 0x2f5c44b84270e52)) (q (w 0x7c33d89ab034a 0x78c0f28a471ba6 0x3c11880970152 0xbac0c6805b0e76) (w 0x1fc0ba8d430246 0x140068145010a 0x9610a86608047 0x109c39481990162))) (q (q (w 0x4240f2801701ce 0xbac0658211045e 0x26ac42a80e0802f 0x39e2013cc7112de) (w 0x1dcc3c18e550e42 0x7940b88729004e 0x132420b81b503c6 0x1cec1188a47002e)) (q (w 0x48c175818d00b6 0x21403f81751a86 0x340028023028a 0x25bc65c4017801e) (w 0x8e02d87271fae 0x1cec049819505d6 0x5e00b800f001a 0x9e091811313d1)))) (q (q (q (w 0x3c013808f0089 0x21400e4027802e 0x78c0f2825300fe 0x5c0bd8027036e) (w 0x24a007c005001e 0x7600680178422 0x6ec06781c71b31 0x3c002803d003a)) (q (w 0x35a002c00d0006 0x8b4002400d8452 0x14342c38076801f 0x760e8835100d2) (w 0x1eac060842f1ae1 0x12446b840278f6e 0x1e543ac88bb0f16 0x245c28640298f26))) (q (q (w 0x27427e80768057 0xdfc2b5802b0b0e 0xc10e821b06ca 0x1402484ed0092) (w 0xa6c483880c8057 0x2c437a802702aa 0xf8c07a8984804f 0xd1c01387c30ed6)) (q (w 0xa44e3821d034e 0x8ac0dd80c50dea 0xb602482eb0146 0x8740d384fd0015) (w 0xac01683d511c6 0x740bc800f012a 0xc11581bb0202 0x28c002804909da))))))))) (q (q (q (q (q (q (w 0x6ec00e81790072 0x28c00280030456 0xfa005c04909da 0x14005800f845a) (w 0x2c0de80048017 0x2e0138028800b 0x24e43ab8487123d 0x1dcc76c87750f06)) (q (w 0x3bec23f8000804f 0x18a000c8bb0f16 0x3c52002c003000a 0x198465c80ad0276) (w 0x2962014cfd714b2 0x109c39480b1004a 0x172409a8505004b 0xa63938029196a))) (q (q (w 0x14405b80a301da 0x124276800702f2 0xae001801b000a 0x6043de88e5066d) (w 0x23d47eb8a590cbe 0x144015802d8e4a 0x3ac400381790106 0x3b402484ed0006)) (q (w 0x173c016402b800a 0x5e402880830056 0x28c0768003000e 0x1242768005016e) (w 0x28c00a83388057 0x23d40bf8cb902f6 0x1c0bc80830e4a 0x12427680b70006)))) (q (q (q (w 0x5e2003c0050056 0x140018051003a 0x56003804909da 0xf8c22e84791eed) (w 0x23946788fd100f6 0x2c432f8661042a 0x76c3c5402b94b2 0xac3c48759183a)) (q (w 0xe540a18d0c8057 0xbe7a783d5071a 0x1ddc1f1842f17dd 0xac3c087750eae) (w 0x3b400d809d005e 0x8ac0dd80b7014e 0x20c00a88b50146 0x13b400e817900fa))) (q (q (w 0x1400180070092 0x23947cc8fd08057 0x2c432f8661042a 0x43c3402f94b2) (w 0xbc3c787950f12 0x13f450240018dea 0x37c13a402f8172 0x268c0528411034a)) (q (w 0xc61ea809d005e 0x1bd40008033138d 0x1f4015822d0062 0x740dd81790106) (w 0x28c07680030456 0x13b4002806f016e 0x3c00a80070092 0x60018063000e))))) (q (q (q (q (w 0x794004807d003d 0x6ec02d804b03c6 0x44417580431eba 0x1445a814f0036) (w 0x1e00080031b02 0x3ec6cc8c090175 0x5609080d502b2 0x1a7421382150e51)) (q (w 0x6940098ed5112e 0x47c33d86c317ae 0x246a6807d000e 0x6ec02581e303ca) (w 0x53c6e980431eba 0xbac39d80ed0036 0x36040858111002a 0x1e00080050006))) (q (q (w 0x84401082290075 0x42c0888015000e 0x400280031b02 0x14402681b0800f) (w 0x400280138006 0x10c0118f5c803b 0xbac39d801b029e 0x20c03a81b0803f)) (q (w 0x7e00f802c8043 0x6c0a780290b9d 0x74010801f0e76 0x140768001000e) (w 0xc010802d0006 0x1c000800501da 0x53c09b4007803a 0x7601080028037)))) (q (q (q (w 0x640d281190291 0x8ac1ea822701b2 0xc6c0810b1baa 0x9a00cc0050002) (w 0xbac06b80190016 0x42c00d801d002a 0x8ac0028d810e76 0x660018001000e)) (q (w 0x3542c280d90011 0x36046638043025a 0x94033401b8006 0x2c1ea88e3005e) (w 0x2e07682eb004e 0x88c05d85070139 0x444005815901f6 0x1cec009801b045a))) (q (q (w 0x400380051b02 0x27a2003c0190006 0x42c0888015001a 0x43b480031b02) (w 0x1c0078005000e 0xc043800300c6 0x400880028003 0x1606880628003)) (q (w 0x1e00080030146 0x4003801701a1 0x4ac004400b8006 0x1c5aa800b019e) (w 0x12003c0010006 0x400180070372 0xc051805c800f 0x14000808100da)))))) (w 0x8003000e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h55 h59 h61 h72 h87 h88 h95 h103 h107 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u43 := (R (R (R Z3907 u8 8) u72 72) u107 107)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2456980 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1074 u81 81),(R u34 Z2134 34),(R Z3120 u128 128)⟩,⟨(R u65 Z441 65),Z1369,Z2333,Z3560⟩,⟨Z630,Z1516,Z2634,Z3847⟩,⟨Z781,(R u103 Z1881 103),Z2897,Z3979⟩⟩,⟨⟨(R u65 Z117 65),(R u87 Z1167 87),(R (R (R u43 Z2193 43) u47 47) u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨Z513,Z1411,Z2362,Z3619⟩,⟨Z656,Z1546,Z2679,Z3881⟩,⟨Z819,(R u98 Z1936 98),(R Z2959 u125 125),Z4061⟩⟩,⟨⟨(R u1 Z211 1),Z1265,Z2262,Z3337⟩,⟨Z550,Z1439,(R u127 Z2418 127),Z3722⟩,⟨Z700,(R u98 Z1736 98),Z2733,Z3919⟩,⟨Z937,(R (R u103 Z2008 103) u119 119),Z3001,Z4130⟩⟩,⟨⟨(R u103 Z341 103),(R u18 Z1308 18),(R (R Z2302 u47 47) u61 61),Z3463⟩,⟨Z612,(R Z1494 u95 95),(R Z2486 u128 128),Z3764⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1812 34),Z2789,Z3952⟩,⟨(R u82 Z1000 82),(R u43 Z2067 43),(R Z3068 u107 107),Z4160⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1094 18),(R u98 Z2148 98),Z3196⟩,⟨(R u65 Z449 65),(R Z1388 u95 95),Z2341,Z3578⟩,⟨Z634,Z1530,(R Z2641 u119 119),Z3858⟩,⟨Z789,(R u103 Z1894 103),(R (R Z2906 u119 119) u128 128),Z4040⟩⟩,⟨⟨(R u65 Z127 65),(R u88 (R u87 Z1213 87) 88),(R u43 Z2224 43),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨(R u43 Z525 43),Z1423,Z2367,Z3635⟩,⟨Z660,Z1552,Z2691,(R (R Z3901 u8 8) u72 72)⟩,⟨(R Z827 u72 72),(R u98 Z1943 98),(R Z2964 u125 125),Z4069⟩⟩,⟨⟨(R u65 Z227 65),Z1273,Z2268,Z3412⟩,⟨(R Z562 u107 107),Z1444,Z2435,Z3737⟩,⟨Z711,(R u43 Z1766 43),(R (R Z2748 u119 119) u125 125),Z3930⟩,⟨Z951,Z2025,Z3010,Z4136⟩⟩,⟨⟨(R u103 (R u87 Z345 87) 103),(R u82 Z1323 82),Z2311,Z3489⟩,⟨Z616,(R (R Z1499 u95 95) u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3799⟩,⟨Z755,(R u98 Z1828 98),(R Z2802 u114 114),Z3958⟩,⟨(R u82 Z1011 82),Z2097,(R (R Z3093 u59 59) u64 64),Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u88 (R u82 Z1113 82) 88),(R u98 Z2157 98),(R (R Z3201 u61 61) u64 64)⟩,⟨(R Z484 u2 2),(R Z1393 u95 95),Z2345,Z3593⟩,⟨Z646,Z1535,(R Z2646 u119 119),Z3863⟩,⟨Z804,(R u34 Z1906 34),(R (R Z2934 u59 59) u61 61),Z4046⟩⟩,⟨⟨Z139,Z1235,(R u43 Z2230 43),Z3321⟩,⟨(R u43 Z531 43),Z1428,Z2371,Z3644⟩,⟨Z666,(R (R (R Z1631 u24 24) u31 31) u64 64),(R Z2699 u114 114),(R (R Z3909 u8 8) u72 72)⟩,⟨(R u18 Z894 18),(R u103 Z1985 103),(R Z2989 u50 50),Z4075⟩⟩,⟨⟨(R u65 Z237 65),(R Z1282 u81 81),(R Z2273 u107 107),Z3434⟩,⟨Z575,(R (R Z1469 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3746⟩,⟨Z720,(R u103 Z1791 103),(R (R Z2752 u119 119) u125 125),Z3936⟩,⟨(R u87 Z962 87),(R u103 Z2042 103),(R Z3016 u114 114),Z4140⟩⟩,⟨⟨(R u1 Z411 1),(R u82 Z1331 82),(R Z2323 u125 125),Z3500⟩,⟨Z620,Z1503,Z2597,Z3821⟩,⟨(R Z771 u95 95),(R u98 Z1839 98),(R u63 (R u55 Z2811 55) 63),Z3965⟩,⟨(R u87 Z1052 87),(R (R Z2112 u97 97) u107 107),Z3100,(R u87 Z1052 87)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1121 82),(R u98 Z2163 98),Z3223⟩,⟨Z501,Z1400,Z2357,Z3614⟩,⟨Z651,Z1540,Z2656,Z3873⟩,⟨Z810,(R u34 Z1917 34),Z2941,Z4055⟩⟩,⟨⟨(R u1 Z195 1),(R Z1259 u17 17),Z2240,Z3327⟩,⟨Z541,Z1433,Z2377,Z3670⟩,⟨Z670,(R (R Z1655 u95 95) u128 128),(R u55 Z2712 55),(R (R Z3915 u8 8) u72 72)⟩,⟨(R u82 Z910 82),(R u103 Z1999 103),Z2994,Z4124⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u18 Z1297 18),(R (R Z2297 u47 47) u61 61),Z3452⟩,⟨Z592,Z1478,Z2479,Z3760⟩,⟨Z724,(R u34 Z1801 34),Z2782,Z3944⟩,⟨(R u18 Z972 18),Z2054,(R u127 Z3051 127),Z4156⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1363 u31 31) u59 59),Z2329,Z3524⟩,⟨Z625,Z1510,(R u55 Z2613 55),Z3835⟩,⟨(R Z776 u95 95),Z1852,(R u55 Z2860 55),Z3975⟩,⟨(R u87 Z1063 87),(R u34 Z2122 34),Z3112,(R u87 Z1063 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1076,(R u34 Z2135 34),(R Z3122 u128 128)⟩,⟨(R u65 Z443 65),Z1370,Z2335,Z3572⟩,⟨Z631,Z1527,Z2635,Z3848⟩,⟨Z783,Z1886,(R u88 Z2898 88),Z3980⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u43 Z2195 43) u47 47) u59 59),(R Z3228 u125 125)⟩,⟨Z518,Z1413,Z2363,Z3620⟩,⟨Z657,Z1547,Z2681,(R (R Z3895 u8 8) u72 72)⟩,⟨Z822,(R u98 Z1937 98),(R Z2960 u125 125),Z4062⟩⟩,⟨⟨(R u1 Z212 1),Z1267,Z2265,Z3339⟩,⟨Z555,Z1440,(R u127 (R u103 Z2422 103) 127),Z3724⟩,⟨Z701,(R u98 Z1739 98),Z2736,Z3923⟩,⟨(R (R Z940 u17 17) u23 23),(R (R u103 Z2009 103) u119 119),Z3003,Z4131⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),(R u82 Z1316 82),Z2303,Z3465⟩,⟨Z613,(R (R Z1495 u95 95) u125 125),Z2488,Z3765⟩,⟨Z751,(R u34 Z1815 34),Z2793,Z3955⟩,⟨(R u88 (R u82 Z1007 82) 88),(R u43 Z2076 43),Z3071,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u88 (R u82 Z1103 82) 88),(R u98 Z2151 98),(R (R Z3198 u61 61) u64 64)⟩,⟨(R u65 Z450 65),(R Z1389 u95 95),Z2342,Z3579⟩,⟨Z638,Z1532,(R Z2642 u119 119),Z3859⟩,⟨Z790,Z1898,Z2912,Z4041⟩⟩,⟨⟨(R u65 Z128 65),(R u88 (R u87 Z1215 87) 88),(R u43 Z2227 43),Z3317⟩,⟨(R u43 Z528 43),Z1424,Z2368,Z3637⟩,⟨Z663,Z1606,Z2693,(R (R Z3902 u8 8) u72 72)⟩,⟨(R Z828 u72 72),(R u98 Z1944 98),Z2965,Z4070⟩⟩,⟨⟨(R u65 Z231 65),Z1274,Z2269,Z3417⟩,⟨(R Z563 u107 107),Z1446,Z2446,Z3739⟩,⟨Z713,(R (R Z1769 u33 33) u39 39),(R Z2749 u119 119),Z3931⟩,⟨Z952,Z2028,(R Z3012 u114 114),Z4137⟩⟩,⟨⟨(R u103 (R u87 Z346 87) 103),(R u82 Z1325 82),Z2313,Z3491⟩,⟨Z617,Z1500,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3816⟩,⟨Z757,(R u98 Z1829 98),(R Z2804 u114 114),Z3959⟩,⟨Z1023,Z2100,(R (R Z3094 u59 59) u64 64),Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u88 (R u82 Z1115 82) 88),(R u98 Z2158 98),Z3220⟩,⟨Z488,Z1394,Z2354,Z3595⟩,⟨Z647,Z1536,Z2647,Z3864⟩,⟨Z806,(R u34 Z1910 34),(R (R Z2935 u59 59) u61 61),Z4048⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1248,(R u43 Z2231 43),Z3323⟩,⟨(R u43 Z532 43),Z1429,Z2374,Z3649⟩,⟨Z667,(R (R Z1632 u24 24) u64 64),Z2700,(R (R Z3912 u8 8) u72 72)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u103 Z1986 103),(R Z2990 u50 50),Z4076⟩⟩,⟨⟨(R u65 Z238 65),(R Z1285 u81 81),Z2276,Z3437⟩,⟨Z584,(R (R Z1470 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3756⟩,⟨Z721,(R (R Z1796 u97 97) u107 107),Z2753,Z3938⟩,⟨Z963,(R u103 Z2043 103),(R Z3017 u114 114),Z4153⟩⟩,⟨⟨(R u1 Z414 1),(R u82 Z1332 82),(R Z2325 u125 125),Z3505⟩,⟨Z621,Z1504,(R u55 Z2600 55),Z3823⟩,⟨(R Z773 u95 95),(R u98 Z1840 98),(R u63 (R u55 Z2817 55) 63),Z3966⟩,⟨(R u87 Z1053 87),(R (R Z2114 u97 97) u107 107),Z3101,(R u87 Z1053 87)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u88 (R u87 Z1156 87) 88),Z2166,(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z509 u66 66),Z1401,Z2358,Z3615⟩,⟨Z652,Z1541,Z2664,Z3874⟩,⟨Z813,(R u34 Z1918 34),Z2942,Z4056⟩⟩,⟨⟨(R u1 Z205 1),(R Z1260 u17 17),Z2242,Z3328⟩,⟨Z543,Z1436,Z2380,Z3716⟩,⟨Z671,(R u34 Z1719 34),(R u55 Z2713 55),(R (R Z3916 u8 8) u72 72)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u103 Z2002 103),Z2995,Z4127⟩⟩,⟨⟨Z300,(R u18 Z1299 18),(R Z2298 u47 47),Z3456⟩,⟨Z597,Z1479,(R Z2482 u128 128),Z3761⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1802 34),Z2783,Z3945⟩,⟨(R u18 Z985 18),(R Z2063 u72 72),(R u127 Z3055 127),Z4157⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1364 u31 31) u59 59),Z2330,Z3525⟩,⟨Z626,Z1513,Z2624,Z3837⟩,⟨Z777,Z1872,(R u55 Z2862 55),Z3976⟩,⟨(R u87 Z1064 87),(R u34 Z2125 34),Z3113,(R u87 Z1064 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1081 18),(R u34 Z2137 34),(R Z3123 u128 128)⟩,⟨(R u65 Z446 65),Z1381,Z2337,Z3574⟩,⟨Z632,Z1528,Z2636,Z3849⟩,⟨Z784,(R u103 Z1892 103),(R u88 Z2901 88),Z4034⟩⟩,⟨⟨(R u65 Z125 65),(R u88 (R u87 Z1210 87) 88),(R (R (R u43 Z2196 43) u47 47) u59 59),(R Z3229 u128 128)⟩,⟨(R u43 Z519 43),Z1414,Z2364,Z3632⟩,⟨Z658,Z1548,Z2682,(R (R Z3896 u8 8) u72 72)⟩,⟨(R Z824 u72 72),(R u98 Z1938 98),(R Z2961 u125 125),Z4063⟩⟩,⟨⟨(R u1 Z213 1),Z1268,Z2266,Z3341⟩,⟨(R Z560 u107 107),Z1441,(R u127 Z2424 127),Z3733⟩,⟨Z704,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2745,Z3924⟩,⟨(R u87 Z948 87),(R (R u103 Z2010 103) u119 119),Z3004,Z4132⟩⟩,⟨⟨(R u87 Z343 87),(R u82 Z1319 82),Z2307,Z3467⟩,⟨Z614,(R (R Z1496 u95 95) u125 125),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3769⟩,⟨Z752,(R u98 Z1826 98),Z2794,Z3956⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u43 Z2077 43),Z3087,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1107 82),(R u98 Z2152 98),(R (R Z3199 u61 61) u64 64)⟩,⟨(R u65 Z452 65),(R Z1390 u95 95),Z2343,Z3589⟩,⟨Z643,Z1533,(R Z2643 u119 119),Z3860⟩,⟨Z793,(R Z1903 u97 97),Z2922,Z4044⟩⟩,⟨⟨(R u65 Z129 65),(R u88 (R u87 Z1217 87) 88),(R u43 Z2228 43),Z3318⟩,⟨Z529,Z1426,Z2369,Z3639⟩,⟨Z664,(R (R Z1629 u31 31) u64 64),(R Z2696 u114 114),(R (R Z3903 u8 8) u72 72)⟩,⟨(R Z829 u72 72),(R u98 Z1948 98),Z2966,Z4073⟩⟩,⟨⟨(R u65 Z232 65),Z1277,(R Z2270 u107 107),Z3424⟩,⟨(R Z564 u107 107),Z1447,(R (R Z2456 u47 47) u64 64),Z3741⟩,⟨Z718,(R u103 Z1778 103),(R (R Z2750 u119 119) u125 125),Z3934⟩,⟨(R u87 Z960 87),(R u103 Z2039 103),(R Z3013 u114 114),Z4138⟩⟩,⟨⟨Z406,(R u82 Z1328 82),Z2315,Z3493⟩,⟨Z618,Z1501,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3817⟩,⟨Z761,(R u98 Z1836 98),(R Z2805 u114 114),Z3960⟩,⟨(R (R Z1046 u17 17) u23 23),Z2109,(R (R Z3096 u59 59) u64 64),Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1119 82),(R u98 Z2160 98),Z3221⟩,⟨Z497,Z1395,Z2355,Z3596⟩,⟨Z648,Z1538,Z2652,Z3866⟩,⟨Z807,(R u34 Z1911 34),(R (R Z2938 u59 59) u61 61),Z4049⟩⟩,⟨⟨(R (R Z193 u66 66) u72 72),Z1251,(R u43 Z2232 43),Z3324⟩,⟨Z533,Z1430,Z2375,Z3651⟩,⟨Z668,(R u88 Z1643 88),(R u55 Z2703 55),(R (R Z3913 u8 8) u72 72)⟩,⟨(R u82 Z906 82),(R u103 Z1988 103),(R Z2991 u50 50),Z4077⟩⟩,⟨⟨(R u65 Z239 65),(R Z1286 u81 81),Z2283,Z3439⟩,⟨Z588,(R (R Z1471 u31 31) u61 61),Z2474,Z3758⟩,⟨Z722,Z1799,(R Z2776 u50 50),Z3939⟩,⟨(R Z967 u81 81),(R u103 Z2045 103),(R u127 Z3045 127),Z4154⟩⟩,⟨⟨(R u1 Z417 1),Z1337,(R Z2326 u125 125),Z3506⟩,⟨Z622,Z1507,(R u55 Z2601 55),Z3829⟩,⟨(R Z774 u95 95),(R u98 Z1841 98),(R u55 (R (R Z2829 u23 23) u39 39) 55),Z3971⟩,⟨Z1057,(R (R Z2116 u97 97) u107 107),Z3105,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u88 (R u87 Z1158 87) 88),(R u43 Z2174 43),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z510 u66 66),Z1404,Z2359,Z3616⟩,⟨Z653,Z1542,(R Z2670 u50 50),Z3875⟩,⟨Z815,(R u34 Z1922 34),Z2947,Z4059⟩⟩,⟨⟨(R u1 Z206 1),Z1262,Z2243,Z3333⟩,⟨Z544,Z1437,(R u127 Z2411 127),Z3718⟩,⟨Z694,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u55 Z2716 55),(R (R Z3917 u8 8) u72 72)⟩,⟨Z917,(R (R u103 Z2005 103) u119 119),Z2997,Z4128⟩⟩,⟨⟨(R (R (R Z323 u8 8) u23 23) u39 39),(R u18 Z1303 18),(R (R Z2299 u47 47) u61 61),Z3460⟩,⟨Z598,Z1481,(R Z2484 u128 128),Z3762⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1810 34),Z2787,Z3946⟩,⟨(R u88 (R u82 Z997 82) 88),Z2064,(R u127 Z3057 127),Z4158⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1366 u31 31) u59 59),Z2331,Z3553⟩,⟨Z627,Z1514,Z2628,Z3840⟩,⟨Z778,(R (R Z1875 u33 33) u39 39),(R u55 Z2865 55),Z3977⟩,⟨(R u87 Z1065 87),(R u34 Z2128 34),(R Z3118 u128 128),(R u87 Z1065 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1083 18),(R u98 Z2145 98),Z3177⟩,⟨(R u65 Z447 65),Z1387,Z2339,Z3575⟩,⟨Z633,Z1529,Z2640,Z3854⟩,⟨Z787,(R u103 Z1893 103),(R u88 Z2904 88),Z4035⟩⟩,⟨⟨(R u65 Z126 65),(R u88 (R u87 Z1212 87) 88),Z2223,(R u127 Z3258 127)⟩,⟨(R u43 Z522 43),Z1421,Z2365,Z3633⟩,⟨Z659,Z1551,Z2690,(R (R Z3897 u8 8) u72 72)⟩,⟨(R Z825 u72 72),(R u98 Z1942 98),(R Z2963 u125 125),Z4064⟩⟩,⟨⟨(R u65 Z225 65),Z1271,Z2267,Z3385⟩,⟨(R Z561 u107 107),Z1442,(R u127 (R u103 Z2428 103) 127),Z3735⟩,⟨Z710,Z1746,(R (R Z2747 u119 119) u125 125),Z3925⟩,⟨(R u87 Z950 87),Z2011,Z3007,Z4135⟩⟩,⟨⟨(R u103 Z344 103),(R u82 Z1322 82),Z2309,Z3488⟩,⟨Z615,(R (R Z1497 u95 95) u125 125),Z2525,Z3774⟩,⟨Z754,(R u98 Z1827 98),Z2799,Z3957⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2096,(R (R Z3092 u59 59) u64 64),Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1109 82),(R u98 Z2154 98),(R (R Z3200 u61 61) u64 64)⟩,⟨Z455,(R Z1392 u95 95),Z2344,Z3591⟩,⟨Z645,Z1534,(R Z2645 u119 119),Z3861⟩,⟨Z796,Z1905,(R (R Z2933 u59 59) u61 61),Z4045⟩⟩,⟨⟨(R u65 Z130 65),(R u88 (R Z1234 u72 72) 88),(R u43 Z2229 43),Z3319⟩,⟨(R u43 Z530 43),Z1427,Z2370,Z3641⟩,⟨Z665,(R (R (R Z1630 u24 24) u31 31) u64 64),(R Z2697 u114 114),(R (R Z3908 u8 8) u72 72)⟩,⟨(R u18 Z890 18),(R u98 Z1950 98),Z2968,Z4074⟩⟩,⟨⟨(R u65 Z233 65),Z1280,(R Z2271 u107 107),Z3432⟩,⟨Z565,Z1453,(R (R Z2458 u47 47) u64 64),Z3745⟩,⟨Z719,(R u103 Z1779 103),(R Z2751 u125 125),Z3935⟩,⟨(R u87 Z961 87),(R u103 Z2040 103),(R Z3015 u114 114),Z4139⟩⟩,⟨⟨(R u1 Z408 1),(R u82 Z1329 82),Z2320,Z3496⟩,⟨Z619,Z1502,Z2594,Z3818⟩,⟨Z765,(R u98 Z1837 98),(R u63 (R u55 Z2808 55) 63),Z3964⟩,⟨(R u87 Z1051 87),(R (R Z2111 u97 97) u107 107),Z3099,(R u87 Z1051 87)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1120 82),(R u98 Z2161 98),Z3222⟩,⟨Z498,Z1399,Z2356,Z3613⟩,⟨Z650,Z1539,Z2655,Z3868⟩,⟨Z809,(R u34 Z1916 34),Z2940,Z4050⟩⟩,⟨⟨Z194,(R Z1256 u17 17),(R u43 Z2233 43),Z3325⟩,⟨Z539,Z1432,Z2376,Z3661⟩,⟨Z669,(R u88 Z1646 88),Z2706,(R (R Z3914 u8 8) u72 72)⟩,⟨(R u82 Z907 82),(R u103 Z1997 103),Z2992,Z4078⟩⟩,⟨⟨Z244,Z1288,Z2285,Z3445⟩,⟨Z590,(R (R Z1473 u31 31) u61 61),Z2476,Z3759⟩,⟨Z723,(R u34 Z1800 34),Z2781,Z3940⟩,⟨Z970,Z2051,(R u127 Z3049 127),Z4155⟩⟩,⟨⟨(R u1 Z423 1),Z1341,(R Z2328 u125 125),Z3521⟩,⟨Z624,Z1508,(R u55 Z2606 55),Z3833⟩,⟨(R Z775 u95 95),Z1850,Z2859,Z3972⟩,⟨Z1058,Z2117,Z3106,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u88 (R u87 Z1161 87) 88),(R (R (R u43 Z2191 43) u47 47) u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨Z512,Z1406,Z2361,Z3618⟩,⟨Z654,Z1545,Z2678,Z3879⟩,⟨Z816,(R u98 Z1932 98),Z2953,Z4060⟩⟩,⟨⟨(R u1 Z207 1),Z1264,Z2261,Z3335⟩,⟨Z546,Z1438,(R u127 (R u103 Z2416 103) 127),Z3719⟩,⟨Z695,(R u98 Z1735 98),Z2732,Z3918⟩,⟨Z926,(R (R u103 Z2007 103) u119 119),Z2998,Z4129⟩⟩,⟨⟨(R u87 Z340 87),(R u18 Z1306 18),(R (R Z2300 u47 47) u61 61),Z3462⟩,⟨Z610,Z1490,(R Z2485 u128 128),Z3763⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1811 34),Z2788,Z3951⟩,⟨(R u82 Z998 82),(R u43 Z2065 43),(R u127 Z3062 127),Z4159⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1367 u31 31) u59 59),Z2332,Z3559⟩,⟨Z628,Z1515,Z2630,Z3841⟩,⟨Z780,(R u103 Z1880 103),(R (R Z2885 u24 24) u64 64),Z3978⟩,⟨Z1069,(R u34 Z2131 34),(R Z3119 u128 128),Z1069⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
