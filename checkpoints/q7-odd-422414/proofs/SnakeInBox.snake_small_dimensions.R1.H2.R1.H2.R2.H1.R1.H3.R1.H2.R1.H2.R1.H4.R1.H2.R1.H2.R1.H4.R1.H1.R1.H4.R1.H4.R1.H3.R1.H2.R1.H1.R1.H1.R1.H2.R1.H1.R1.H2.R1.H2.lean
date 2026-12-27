import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2400066 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11879686285) (lf 1080978823225868432) (lf 139104597278908)) (node (lf 13892722831) (lf 16443154611) (lf 14161633435) (lf 15369109520)) (node (lf 119309428007049) (lf 35738221977629) (lf 1117020815994978472) (lf 105564793733166)) (node (lf 811043) (lf 7047159881) (lf 68727597867093) (lf 16241942642))) (node (node (lf 11208351879) (lf 11745452199) (lf 14832804051) (lf 8658067569)) (node (lf 7674638256168252833928) (lf 101167352135846) (lf 16980353181) (lf 113259898847256)) (node (lf 1269899) (lf 4362592311) (lf 68727060930605) (lf 13087719478)) (node (lf 1368103) (lf 15772262603) (lf 8121147507) (lf 131955757547606))) (node (node (lf 5033287691) (lf 97318524526737) (lf 119311441649815) (lf 3162407)) (node (lf 99516339658901) (lf 101717107974297) (lf 63229100089443) (lf 113260167282716)) (node (lf 10805797015) (lf 106115490054304) (lf 1974447) (lf 827450)) (node (lf 3825606697) (lf 15906611405) (lf 4722911483303528562776) (lf 16107044966))) (node (node (lf 112710479126669) (lf 63225878470707) (lf 8120901657) (lf 3178869)) (node (lf 14429642899) (lf 9150449853405433594024) (lf 531481937547378726) (lf 13825761358)) (node (lf 35736342700049) (lf 1745097) (lf 1085497268139327664) (lf 131954281152576)) (node (lf 58827831894059) (lf 1712209) (lf 8255332459) (lf 58827831894059)))) (node (node (node (lf 1597575) (lf 15906218125) (lf 133605092925651) (lf 1056891)) (node (lf 13892706439) (lf 12685058197) (lf 14765605018) (lf 133050571571216)) (node (lf 7969822186296669536392) (lf 106115557138589) (lf 549498535348551754) (lf 117659421818926)) (node (lf 1859747) (lf 13490512009) (lf 112434676557187076642734132) (lf 117661569302606))) (node (node (lf 13356032135) (lf 35737416622125) (lf 16443449557) (lf 1056889)) (node (lf 10134659219) (lf 100617260679318) (lf 778327) (lf 10201382936)) (node (lf 86322065875085) (lf 4228309039) (lf 139104127639757) (lf 15369420854)) (node (lf 56628540137479) (lf 15772246155) (lf 7986896999) (lf 835685))) (node (node (lf 11476770955) (lf 132504104607919) (lf 118761685827734) (lf 3227973)) (node (lf 47832447000599) (lf 136902151184567) (lf 1089996469384528034) (lf 128653330300956)) (node (lf 87971266216078) (lf 614467) (lf 131957100495022) (lf 16107044922)) (node (lf 11342766217) (lf 1695823) (lf 136905641238745) (lf 131957099724906))) (node (node (lf 918828892453707914) (lf 133602945179827) (lf 119311441666201) (lf 3252619)) (node (lf 14429905047) (lf 4501284810151336230954) (lf 66528037642343) (lf 835619)) (node (lf 10805813401) (lf 1876181) (lf 4501537042520552914994) (lf 13825065027)) (node (lf 783720904639398026) (lf 62127843434513) (lf 68727732019293) (lf 783720904639398026)))) (node (node (node (lf 1335443) (lf 279249568330498062) (lf 133605092909203) (lf 1007735)) (node (lf 114908697059469) (lf 4353710855362368126998) (lf 6241820701) (lf 10200834072)) (node (lf 32437539397651) (lf 139101174472861) (lf 15906726091) (lf 128654538260526)) (node (lf 1482915) (lf 15638143177) (lf 139104664576213) (lf 131955220676686))) (node (node (lf 110511187370119) (lf 35737416622097) (lf 16443416725) (lf 1056833)) (node (lf 10403111059) (lf 66524816023607) (lf 6241853473) (lf 136349643374616)) (node (lf 121506840682645) (lf 4722659250934311682080) (lf 139104396091565) (lf 133053121708086)) (node (lf 100616656707719) (lf 6241787981) (lf 7986798647) (lf 16107044965))) (node (node (lf 13624270987) (lf 106114751733905) (lf 5973401673) (lf 3162443)) (node (lf 100615582834835) (lf 106115288703129) (lf 958565) (lf 138548935098396)) (node (lf 10738647182) (lf 1663171) (lf 576522881958805552) (lf 12885450816)) (node (lf 15637815465) (lf 423381800648753166) (lf 136905574121688) (lf 133057014022256))) (node (node (lf 43433863536651) (lf 1089970077883973778) (lf 1117012018962530504) (lf 10939924496)) (node (lf 101715094462613) (lf 1548349) (lf 66528037642281) (lf 16107044899)) (node (lf 12953329817) (lf 118211393167559) (lf 134156727894226) (lf 1876163)) (node (lf 1053937981793255562) (lf 114912858316945) (lf 4722929499901061201980) (lf 1053937981793255562)))) (node (node (node (lf 9597689991) (lf 97318524477583) (lf 7852433491) (lf 974911)) (node (lf 7674566190327676371080) (lf 101717107957911) (lf 16980353237) (lf 10201022488)) (node (lf 1286299) (lf 1135012671898681500) (lf 1062978719843958954) (lf 138550143057966)) (node (lf 1482925) (lf 1663051) (lf 9298276040563618513076) (lf 14362124374))) (node (node (lf 900812294115631238) (lf 35737416572945) (lf 4353854988144777674774) (lf 3178789)) (node (lf 14161240211) (lf 66524816023593) (lf 576512435524599840) (lf 100066027552796)) (node (lf 8117288054694580748428) (lf 106115557105825) (lf 9298226494919463764140) (lf 548922)) (node (lf 783718705347707014) (lf 15906480331) (lf 66528440393785) (lf 16643981413))) (node (node (lf 7453250302387237781643) (lf 8855301943827497320616) (lf 8120901717) (lf 3342691)) (node (lf 100615582834823) (lf 136902151184553) (lf 2007269) (lf 1335354)) (node (lf 35736342732825) (lf 1646787) (lf 16175177905) (lf 12885729344)) (node (lf 8560118009301034123400) (lf 113813078204559) (lf 1121530463204868280) (lf 138554706460786))) (node (node (lf 113809185431691) (lf 7852236853) (lf 1117012018828214424) (lf 105562780467216)) (node (lf 119309428007061) (lf 68723839311931) (lf 132506789159081) (lf 16644333688)) (node (lf 106113677861009) (lf 927851487757353094) (lf 2007157) (lf 15705071722)) (node (lf 12684992683) (lf 1080978823360118984) (lf 139104664395965) (lf 12684992683))))) (node (node (node (node (lf 1138823) (lf 15906250925) (lf 1728595) (lf 139104060407996)) (node (lf 11745222795) (lf 12685090997) (lf 14765670602) (lf 9664512016)) (node (lf 6789122479188201341064) (lf 68723839311925) (lf 9150666052578913616040) (lf 11677491246)) (node (lf 1368227) (lf 14027399367) (lf 68727597867061) (lf 16643981379))) (node (node (lf 13355835527) (lf 11745419407) (lf 16443416787) (lf 1056893)) (node (lf 5570224147) (lf 101167352135830) (lf 139103053717661) (lf 117657945423896)) (node (lf 1286173) (lf 4362592303) (lf 110016824868412175078228012) (lf 113261912113206)) (node (lf 56628003282983) (lf 13758980235) (lf 8121147495) (lf 133055269191766))) (node (node (lf 5033517067) (lf 106114751783081) (lf 118211661586583) (lf 3162419)) (node (lf 954862087250813074) (lf 136901614297269) (lf 106994141352965631956762658) (lf 117658213859356)) (node (lf 10805797007) (lf 106115489988768) (lf 1925327) (lf 1876026)) (node (lf 7046897705) (lf 14832738445) (lf 4722911483303528562744) (lf 16241279078))) (node (node (lf 112711552868493) (lf 63225878437907) (lf 136903762043093) (lf 3277173)) (node (lf 118209782145171) (lf 9150418326558640242840) (lf 531481937547149350) (lf 14362001443)) (node (lf 2214797329) (lf 1876169) (lf 1990771) (lf 133053792796736)) (node (lf 96218878664843) (lf 5436465225) (lf 8255332411) (lf 96218878664843)))) (node (node (node (lf 1204363) (lf 8707709976289488486540) (lf 16309199059) (lf 1056887)) (node (lf 13892968591) (lf 16443220149) (lf 14094516378) (lf 136349106503696)) (node (lf 7969822190145161576584) (lf 139101174472885) (lf 549498535348551722) (lf 11677769774)) (node (lf 10773348927599370633250) (lf 14564335817) (lf 139104933028083) (lf 15369617486))) (node (node (lf 7305658333200028598407) (lf 62125695688749) (lf 14564368533) (lf 8658034753)) (node (lf 10403094675) (lf 1515577) (lf 778319) (lf 128653061865496)) (node (lf 103914386186389) (lf 1581121) (lf 139104127639725) (lf 12214648886)) (node (lf 88859811120682653817520134) (lf 8634004080183119200394) (lf 7986896983) (lf 1876070))) (node (node (lf 13624254603) (lf 106114751766673) (lf 118211594469526) (lf 3260741)) (node (lf 47832446984211) (lf 101717107875993) (lf 827491) (lf 131951865233436)) (node (lf 87971266216078) (lf 680003) (lf 1974385) (lf 16241279034)) (node (lf 15637749927) (lf 423382350740144198) (lf 136905641238713) (lf 133056611369066))) (node (node (lf 918828892453732493) (lf 133602945163411) (lf 136903762043033) (lf 3187075)) (node (lf 118209782145159) (lf 4501284810151336230938) (lf 62129454243913) (lf 1335398)) (node (lf 10805813393) (lf 1026937276964864194) (lf 4501537041969656250418) (lf 13826023502)) (node (lf 1053937981860438178) (lf 7583965261) (lf 68726792364093) (lf 1053937981860438178)))) (node (node (node (lf 1597587) (lf 279249568330465294) (lf 16309182611) (lf 1007711)) (node (lf 97316511015049) (lf 4353710855362368028694) (lf 8389369933) (lf 10939990040)) (node (lf 32437539397643) (lf 139100905971869) (lf 15906726059) (lf 131953073193006)) (node (lf 1417385) (lf 14564270217) (lf 139104664576181) (lf 133054732320846))) (node (node (lf 92919001391241) (lf 62126769446959) (lf 1761367) (lf 3162371)) (node (lf 12013723795) (lf 66524279136297) (lf 576512435524665424) (lf 138548666662936)) (node (lf 121508719763613) (lf 4722659250934043246624) (lf 132507057627309) (lf 136351656640566)) (node (lf 100617059360903) (lf 7315628109) (lf 7986667575) (lf 16108003440))) (node (node (lf 11476885643) (lf 132504104607913) (lf 8120901719) (lf 3277139)) (node (lf 10268893319) (lf 136902151184565) (lf 1876195) (lf 11678277678)) (node (lf 10335993998) (lf 1728707) (lf 576522881690370096) (lf 13087801408)) (node (lf 12416524425) (lf 14027448523) (lf 136905574121656) (lf 136355548954736))) (node (node (lf 43433863536647) (lf 3825639475) (lf 977398781112287384) (lf 95667175669776)) (node (lf 101715631349911) (lf 35738222026805) (lf 108807751456828358694338600) (lf 16107462768)) (node (lf 12953329809) (lf 113812943986823) (lf 134156727894194) (lf 835651)) (node (lf 4094042157) (lf 114912858284177) (lf 4722929499900524331068) (lf 4094042157)))) (node (node (node (lf 11208302727) (lf 11879702695) (lf 7852466261) (lf 778303)) (node (lf 7674638247921714299016) (lf 101717107859607) (lf 14832803997) (lf 105563317338136)) (node (lf 10537361555) (lf 1135012671898615964) (lf 1941613) (lf 12214288438)) (node (lf 1876141) (lf 12175202411205714526218) (lf 9150688575524852891828) (lf 15369683030))) (node (node (lf 900812294652502150) (lf 62126769446953) (lf 4353854987594686316566) (lf 3260709)) (node (lf 14161436819) (lf 66524816023577) (lf 576512435256164384) (lf 10469457948)) (node (lf 8117414157133615939732) (lf 106115288670369) (lf 9298240007367613317292) (lf 1597498)) (node (lf 819747502366670982) (lf 13758980237) (lf 66528306077753) (lf 16644874360))) (node (node (lf 86321394720907) (lf 8855234388183685070992) (lf 5973385241) (lf 3342697)) (node (lf 118207768879239) (lf 136902151184537) (lf 65427989127267) (lf 12885426211)) (node (lf 2214830105) (lf 1679555) (lf 16175145137) (lf 15369502784)) (node (lf 1400875) (lf 13893197967) (lf 8389615731) (lf 138555109113976))) (node (node (lf 9731956871) (lf 12416622771) (lf 14832787659) (lf 13087408144)) (node (lf 101715631349897) (lf 68723570860085) (lf 136904835670185) (lf 16912769148)) (node (lf 864779649611399312) (lf 963880284776317062) (lf 68727597867123) (lf 16107044931)) (node (lf 11611234445) (lf 941365585509941392) (lf 139104127525053) (lf 11611234445))))) (node (node (node (node (lf 1204359) (lf 12684992653) (lf 12470386349580669698066) (lf 1139544861982818492)) (node (lf 13892706443) (lf 12416622741) (lf 120960373571738) (lf 128652524994576)) (node (lf 7969714099905612644488) (lf 35738221912093) (lf 1925227) (lf 13087653934)) (node (lf 1400995) (lf 14564270279) (lf 112434528969722038816768052) (lf 16644595832))) (node (node (lf 11208417415) (lf 792729753094504590) (lf 14295916693) (lf 8658067521)) (node (lf 3422773267) (lf 828762948696850582) (lf 139103053652125) (lf 10201374744)) (node (lf 88521223397525) (lf 4228341815) (lf 139104396091627) (lf 117659958689846)) (node (lf 56628540203047) (lf 15772278987) (lf 8121147479) (lf 136353804124246))) (node (node (lf 9597722763) (lf 97318524493969) (lf 118761685926086) (lf 3277113)) (node (lf 954862087519248530) (lf 106115288719529) (lf 106994141370980030466244642) (lf 15369207836)) (node (lf 10805764239) (lf 106115221553312) (lf 1925295) (lf 835642)) (node (lf 11879653543) (lf 15906480269) (lf 4722911483303528431672) (lf 16643981414))) (node (node (lf 918820095555379338) (lf 92487031301390908245950482) (lf 119311441764505) (lf 3309941)) (node (lf 12282159239) (lf 9150449853405299277976) (lf 531481387455791142) (lf 14362632278)) (node (lf 4362346521) (lf 1745101) (lf 4501537042520553046098) (lf 136352327729216)) (node (lf 129204361732267) (lf 7583965263) (lf 8255266875) (lf 129204361732267)))) (node (node (node (lf 1335435) (lf 1433647) (lf 16309215443) (lf 1056863)) (node (lf 7600842263877932630150) (lf 1499191) (lf 1810525) (lf 138548129792016)) (node (lf 7969822190145161560200) (lf 106115557073053) (lf 549497984988561450) (lf 15369355310)) (node (lf 1384611) (lf 15638077641) (lf 136905641320661) (lf 13825261646))) (node (node (lf 84122371432583) (lf 35737416622121) (lf 16443482325) (lf 1056881)) (node (lf 12013707411) (lf 66524279136309) (lf 6376054863) (lf 131951596797976)) (node (lf 121506572230805) (lf 4722659250934311747632) (lf 130307900154029) (lf 128655075131446)) (node (lf 100617059377319) (lf 1679437) (lf 7986896951) (lf 15704342629))) (node (node (lf 10403045515) (lf 132504104607917) (lf 1777753) (lf 3293509)) (node (lf 47832446984199) (lf 136901614297257) (lf 860261) (lf 133051376877596)) (node (lf 10738679958) (lf 811075) (lf 576522881959002192) (lf 16643981370)) (node (lf 12416589993) (lf 423382350740144142) (lf 136905641107641) (lf 136355146301546))) (node (node (lf 1171471) (lf 819754100241744018) (lf 136903762026649) (lf 83572547584016)) (node (lf 7896026202252887867526) (lf 4501284810151336165402) (lf 62129454243881) (lf 15704342563)) (node (lf 12953329821) (lf 1630279) (lf 134706483716275) (lf 14362001475)) (node (lf 8633859947400709554314) (lf 7583965257) (lf 4722929499901061333084) (lf 8633859947400709554314)))) (node (node (node (lf 873787397950750854) (lf 279249018239107086) (lf 8929188018558074372242) (lf 1007679)) (node (lf 114909770817673) (lf 4353710854812276670486) (lf 6241755165) (lf 95667712540696)) (node (lf 10537361555) (lf 139100905906333) (lf 130307900334283) (lf 133052584837166)) (node (lf 1482921) (lf 15638012041) (lf 139104933028053) (lf 136353267253326))) (node (node (lf 110511187435657) (lf 62125695688721) (lf 4353854988144777773126) (lf 3187075)) (node (lf 14161207443) (lf 66524279136281) (lf 423388948413939744) (lf 10940022812)) (node (lf 121508719730837) (lf 106115557171377) (lf 139104127393965) (lf 138550679928886)) (node (lf 6715398561535624495238) (lf 14027432139) (lf 2039929) (lf 16241279077))) (node (node (lf 13624369291) (lf 132503030800529) (lf 5973401625) (lf 3318163)) (node (lf 12282175639) (lf 136901614280857) (lf 1908965) (lf 12215148598)) (node (lf 1318945) (lf 1859779) (lf 16175177961) (lf 113262583201856)) (node (lf 15637881001) (lf 114912858300559) (lf 136905573990584) (lf 138554572243056))) (node (node (lf 9731956875) (lf 4094107701) (lf 1117012018962530456) (lf 100065222246416)) (node (lf 119307817394327) (lf 35738222026797) (lf 136905372803273) (lf 16241680498)) (node (lf 106113677893785) (lf 118210990497927) (lf 134156727763122) (lf 1597542)) (node (lf 7315267629) (lf 132505178579089) (lf 139104664527069) (lf 7315267629)))) (node (node (node (lf 13355786375) (lf 11879702671) (lf 7852499029) (lf 576527830432333886)) (node (lf 7674638256168252850316) (lf 100617327796375) (lf 16980353229) (lf 10201096216)) (node (lf 10537361547) (lf 1135011022027194524) (lf 68727060930667) (lf 105565330604086)) (node (lf 1876149) (lf 12175328511995280900106) (lf 9298262528114529304756) (lf 14362132566))) (node (node (lf 900812294652559497) (lf 62126769446929) (lf 119311441748167) (lf 3309861)) (node (lf 7748434236364146507923) (lf 94298575369917379513745432) (lf 576511335744536608) (lf 105563585773596)) (node (lf 8117414157133615939724) (lf 869298094524989600) (lf 1974507) (lf 13825065018)) (node (lf 819750800901554310) (lf 14832771277) (lf 66528305946681) (lf 16913309820))) (node (node (lf 95117487743115) (lf 1466419) (lf 8120901705) (lf 3244397)) (node (lf 118209782161559) (lf 136901614182553) (lf 65427989127207) (lf 12886237248)) (node (lf 2214830097) (lf 1745091) (lf 132507057856721) (lf 12885737536)) (node (lf 32438747504683) (lf 13893165199) (lf 8389615723) (lf 32438747504683))) (node (node (lf 113809185431687) (lf 12685058227) (lf 14832787611) (lf 113259361976336)) (node (lf 119307817394313) (lf 68723570860077) (lf 1117024664621449384) (lf 100067235512366)) (node (lf 319523) (lf 963883583311200390) (lf 68727329415253) (lf 16107724912)) (node (lf 15906218155) (lf 1080978823360118928) (lf 139104597410012) (lf 15906218155))))) (node (node (node (node (lf 1335431) (lf 15906349229) (lf 14430150867) (lf 1139544861982818492)) (node (lf 11745222791) (lf 16443187381) (lf 14765670554) (lf 131951059927056)) (node (lf 7969822190145161576596) (lf 68723839311901) (lf 59930565173291) (lf 113261375242286)) (node (lf 1466531) (lf 15638012103) (lf 112434676543674628493180980) (lf 16913031292))) (node (node (lf 13355901063) (lf 1450033) (lf 14832836821) (lf 8658034801)) (node (lf 5570453523) (lf 101167352037526) (lf 1135028616360984732) (lf 15369175064)) (node (lf 103914654638235) (lf 4228341807) (lf 132507057873101) (lf 12214640694)) (node (lf 56628003266567) (lf 13893197963) (lf 8121147447) (lf 138552827412566))) (node (node (lf 10403029131) (lf 106114751783057) (lf 118761685926038) (lf 3178821)) (node (lf 1237015) (lf 106115288719513) (lf 1053967672365564066) (lf 10469818396)) (node (lf 10403111055) (lf 581699) (lf 1695919) (lf 15704342586)) (node (lf 12416524455) (lf 8707854109071898132620) (lf 4722911483302723125304) (lf 16912449638))) (node (node (lf 918828891648401546) (lf 100617462112403) (lf 136903762043081) (lf 3342709)) (node (lf 14429642887) (lf 67623924949035) (lf 1908841) (lf 1876131)) (node (lf 4362346513) (lf 1876173) (lf 4501537042520553046066) (lf 138551351017536)) (node (lf 129204227498123) (lf 5436465169) (lf 2072701) (lf 129204227498123)))) (node (node (node (lf 1597579) (lf 279249568330498086) (lf 14430134419) (lf 1056831)) (node (lf 97316511015053) (lf 4353710855362368127014) (lf 8389369941) (lf 85772107743256)) (node (lf 1269787) (lf 139101174472877) (lf 15906726115) (lf 11677777966)) (node (lf 1417379) (lf 14027399305) (lf 136905641320629) (lf 128656685744206))) (node (node (lf 92919001325703) (lf 62125695688745) (lf 14832803989) (lf 8657969217)) (node (lf 14161191059) (lf 35737953558553) (lf 6241853521) (lf 133051108442136)) (node (lf 103914386186381) (lf 4722659250934311747616) (lf 139104396091597) (lf 131953610063926)) (node (lf 96218610196615) (lf 6241755211) (lf 7986798679) (lf 15705350250))) (node (node (lf 11476787339) (lf 132503030833297) (lf 5973401685) (lf 3342661)) (node (lf 10268893331) (lf 136901614297241) (lf 893029) (lf 136349911810076)) (node (lf 10738679950) (lf 1630403) (lf 576522881959002160) (lf 16912449594)) (node (lf 11879653513) (lf 423382350740111374) (lf 136904835801273) (lf 138554169589866))) (node (node (lf 43433863553039) (lf 1089971177462849698) (lf 136903761928345) (lf 85771570872336)) (node (lf 1253401) (lf 4501284809600976371738) (lf 66528037642313) (lf 15704809578)) (node (lf 10805780625) (lf 56630687948871) (lf 134706483585203) (lf 14362894422)) (node (lf 1053936882281627786) (lf 7583965201) (lf 4722929499901061333052) (lf 1053936882281627786)))) (node (node (node (lf 2617368583) (lf 11879702699) (lf 6241820755) (lf 974943)) (node (lf 6493974569610265067656) (lf 101717107957927) (lf 8389369885) (lf 100065759117336)) (node (lf 10537361547) (lf 864795044384964764) (lf 15772442827) (lf 136351119769646)) (node (lf 1876137) (lf 8560262142083443769480) (lf 139104933028021) (lf 138552290541646))) (node (node (lf 110512261243017) (lf 62126769446957) (lf 4353854988144777773078) (lf 3350935)) (node (lf 12013756563) (lf 66524816023605) (lf 576512435524665376) (lf 95667980976156)) (node (lf 6936696433977169445004) (lf 106115557171361) (lf 8855504637150434525356) (lf 12885426234)) (node (lf 819750800968704162) (lf 14832738507) (lf 66528440393833) (lf 16242221170))) (node (node (lf 13624500363) (lf 132504104607889) (lf 66526426882073) (lf 3260771)) (node (lf 14429659287) (lf 106115288604825) (lf 1941733) (lf 475171)) (node (lf 18143888220177) (lf 11953940565911115726914) (lf 16175177937) (lf 117660629778496)) (node (lf 15637749897) (lf 13893198023) (lf 136904768684216) (lf 136355683172466))) (node (node (lf 96216999387275) (lf 7852204085) (lf 1117012018962432152) (lf 9664151568)) (node (lf 101715094446217) (lf 35738222026781) (lf 136905372803241) (lf 16643981347)) (node (lf 106113677893777) (lf 118211393151111) (lf 133605831098546) (lf 15704342595)) (node (lf 11879686315) (lf 132505178546321) (lf 139104664527037) (lf 11879686315)))) (node (node (node (lf 10134610055) (lf 96218744414351) (lf 14564368595) (lf 8658067577)) (node (lf 7674638256168252850312) (lf 828762948696850582) (lf 14832738461) (lf 13087473688)) (node (lf 1269907) (lf 4362592315) (lf 68727060930637) (lf 12214362166)) (node (lf 1026919682631073954) (lf 13893214411) (lf 9298276040562678857908) (lf 128657222615126))) (node (node (lf 1138699) (lf 106114751783085) (lf 119311441748119) (lf 3326245)) (node (lf 86321931657363) (lf 106115288719541) (lf 1859683) (lf 13087506460)) (node (lf 8117414157133615890572) (lf 106115490054320) (lf 1974479) (lf 14362001466)) (node (lf 3825541159) (lf 15906513101) (lf 66527500640313) (lf 15704342630))) (node (node (lf 95118293082253) (lf 32439284441139) (lf 5973286937) (lf 3285391)) (node (lf 12282159251) (lf 7084382990303170461848) (lf 531481937547378758) (lf 1597603)) (node (lf 4362346525) (lf 1679561) (lf 132507057660081) (lf 128655746220096)) (node (lf 58827831877675) (lf 936862535504150670) (lf 8389615675) (lf 58827831877675))) (node (node (lf 11745239183) (lf 12148170901) (lf 14832722075) (lf 117657408552976)) (node (lf 119309428072601) (lf 68723570860061) (lf 1080992018976014504) (lf 11677417518)) (node (lf 417827) (lf 5973352521) (lf 68727329415221) (lf 16241279043)) (node (lf 12685025453) (lf 1080978823360086160) (lf 139104597409980) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c023eec40d0889 0x19e23efc235047a 0x1f863ef86730466 0xf943f1c4ab0795) (w 0xd1c1a684de8fcb 0x5f40c084e08fcf 0x1fae1c5836a8fd3 0xcca3f6c5a309bd)) (q (w 0x118435447ef8462 0xcc23f9c4e90fe3 0x118435647f585ee 0x1fc43e247f78fa6) (w 0x1fe6234836a8fe3 0x1fee27485a30b81 0x1a0a3fec2b10b89 0xa8a3ffc7c107de))) (q (q (w 0x168c30e4801838e 0xc84158828e9007 0x201e0d084e0900b 0xe9424148098542) (w 0x203615582a29017 0xdaa407c3b50fd5 0x10d2408c3f107e6 0x19a432e481386da)) (q (w 0x148e1ab85230c92 0xcca324c1a5041d 0xbdc365465d8466 0x205606382a28cd3) (w 0x205e1f781630975 0x206618f83210e35 0x206e2d185a50f39 0x206c3e285af0f49)))) (q (q (q (w 0xc7c04586fe903b 0x16cc399481f8646 0x169c39248218b4a 0x1caa410c8210f4a) (w 0x1f12411c5a30b4e 0x208e41187330b62 0x1bfa412c1e10421 0x154a413c323063e)) (q (w 0x20a619984bb0b7e 0x99431c866b0c85 0x3a40a942658316 0x20ae17c832c8c87) (w 0x17ba416c2870b3d 0xbee30f858305f6 0x8be11784f10a9d 0x20be1c1838b0891))) (q (q (w 0x20c62d184e909c5 0x187c419c4e90b8d 0x9ec13648358b46 0x7e40fe85fe906f) (w 0x20ee188813c9073 0x15d241ec46b0bad 0xc4439b483f8b16 0x35c0a848418e9e)) (q (w 0x1c2406b814c9087 0x35406b8724908b 0x1b9400a4847829a 0x212e04188498ede) (w 0x213637e808b0e45 0x1c8436a80830029 0xb2c081484f8dfa 0x214e18f833090a3))))) (q (q (q (q (w 0x5242ac2530689 0x1cda42bc11b023a 0x1b6442b48598c62 0x1e1c00a48578e76) (w 0x1b7400a485b8df6 0x1b6400a485d8ea6 0x7fc18e46d98e76 0x21861a0834510bf)) (q (w 0x18fc1ab86370c9d 0x180c101834290c7 0xe9c3aa4865861e 0x12741cf848890cf) (w 0x1fe623287f890d3 0x135c26c83170bfd 0x52435c19b033a 0x1dbc3728789010a))) (q (q (w 0xa4a436c4ab0952 0x12a43ab486f8556 0x21ce254870890e3 0x21d63aa85470e01) (w 0x52373c6e70029 0x120a43bc11f0242 0xbaa43cc35106a6 0x13642fe487b84ba)) (q (w 0x1b5400a487d89ae 0x354081487f8e42 0x8fc1a14881858e 0xac43d24883861e) (w 0xdaa442c7570e4a 0x114c3994887893a 0x2140a748898e4a 0x223611f819e9117)))) (q (q (q (w 0x67a447c5db0be1 0xd5a372c79b0dca 0x13642ff48918c8e 0x1bec0cf489389ae) (w 0x18dc31f46fb8f7a 0xe9c24446378316 0x2256041814e8c7f 0x175244bc0cf0299)) (q (w 0x90c44648998b16 0x134c26c8572911b 0x22060b888809137 0x111a44ec4a90e7d) (w 0x21442e489f881e 0x228e3aa840f1143 0x229604280830e0d 0x229e0c181870551))) (q (q (w 0x1d52454c08302a5 0xd4c22548a19142 0x16843b148ab869e 0x169c3b248ad8eca) (w 0x162c2b948af8e3a 0x22ce08f814c9163 0x22d638c82490fa9 0x1d9245bc58b0ba1)) (q (w 0x1cca45cc6310c52 0x9341a148bb8c52 0x61c15048bd861e 0x4d406248bf8306) (w 0xdea09ac289085e 0x9f4150437b869e 0x223645f888d0436 0x120a09ac0a90269)))))) (q (q (q (q (q (w 0xbdc36848bf874e 0xbdc36348c185f2 0xbdc3a548c38e8a 0xc1c38c48c58d9a) (w 0x1c1400a48c78d6e 0x229c00a48c98da6 0x4b406248a79156 0x52096c0ab085e)) (q (w 0x312370c76b0dc2 0x18a43e248cb84fe 0x134c26c8570919b 0x23460c181b8919f) (w 0x234e2d785a90f45 0x235631686290fa5 0x235e26a84d90ba5 0x236638484530e2d))) (q (q (w 0xa4a46dc57b0b89 0xc1c19748dd8192 0xbfc0f082ec860f 0x238622b85c491bf) (w 0x532471c26105d5 0x66417048e582d2 0x71c0db48e78326 0x23ae1bb802a91d3)) (q (w 0x1592476c0890029 0x11842e248ef8806 0x23ce28e85ec91e3 0x159a47ac40706d5) (w 0xef425348f784c2 0x23ee113821091f3 0x23f607380e10029 0x17ca47fc2ff05d9)))) (q (q (q (w 0x76c10a490185fe 0x24160f082149207 0x186c14749078c36 0x18e433586329213) (w 0x1392485c18b0002 0x10ac062490d8342 0x243e1c980388857 0x1d54488c1710d41)) (q (w 0x18d431980009227 0x39406f80148003 0x18d615a88f08c67 0xa4a478c51d0be5) (w 0x89c1994915856a 0xabc15886b0922f 0x246e260850c9233 0xf20dbc183036d))) (q (q (w 0x24760db88eb071e 0x94c48fc31d067d 0x248e0c981951243 0x24963a681e10e2d) (w 0x1c8a493c4ab0f25 0x12ac3ca49298956 0x24b625587969257 0x1712497c1a50525)) (q (w 0x9841774931856a 0x852499c61b0c26 0xbfc2f84935834a 0x1a8a49cc497126f) (w 0x132249dc871055e 0x542264c18909a6 0x12a43c4493d8112 0x25061588332927f))))) (q (q (q (q (w 0x17f24a1c1a5051d 0xbdc19749458af2 0x23aa4a3c61b0c1a 0xa3a4a4c1c5039e) (w 0xfbc2a9494b84c2 0x24ca4a7c4e9129b 0x14942fe495183b6 0x2556130856a92a7)) (q (w 0x221a4abc2350421 0x256e24189598932 0x1daa4aec8770915 0x12ac49f495f8956) (w 0x258630d8934927f 0x47c24580b50299 0x2596214859a92c7 0xa424b3c1a50425))) (q (q (w 0x694483496984c2 0x25b6140860092d7 0x25162b2851b1289 0x25624b7c0c70525) (w 0x784499497186e2 0x180c14585fc92e7 0x17f4145859a92eb 0x12ac37049778c06)) (q (w 0x25ee201856a92f3 0x221415a81710d45 0x108c20a497d851a 0x157e2af853692ff) (w 0x12f24c0c2f105d9 0x186c4ab498387de 0x24a404288ec92af 0x1cf236ac7210daa)))) (q (q (q (w 0x10b430148ed8956 0xd441a9848a930b 0x2626255878c930f 0xac415a84ab1225) (w 0x19ac32849139256 0xd5c1cd86470ca3 0x22404588c88737 0x262e1d2848a8c8f)) (q (w 0x1a1a4c6c11f0db1 0x171a4c7c7130462 0x1f844c7499188ae 0x185c3068832931f) (w 0x26562bc85c29327 0x122405c812110b9 0x150c3aa49978906 0x266e0f0820e9333))) (q (q (w 0x1f844cd499d8e6e 0x267e2a381bc9337 0x268607183a710b9 0x54c20783d90895) (w 0xe9c4d08877002a 0x1b743a984ab0eaa 0x12040a949a190e2 0x94014844b1347)) (q (w 0x268643889a10042 0xdac1f887e11339 0x150c41787610ebe 0x1d4c30d83df0a7e) (w 0x844d081a10eb6 0x112c20f81b30e02 0x9443880290892 0x26962558754933b))))))) (q (q (q (q (q (q (w 0x1034245499d933a 0x26a628e8550934f 0x21dc0a988a30915 0x268436e875310ef) (w 0x21c407484ab133a 0x200640088d09147 0xad44cec4e90b85 0x94014844a9343)) (q (w 0x26b6213836a9357 0x1b743a989ab12b9 0xa41ef495d90e2 0x22445049af8042) (w 0xfc44cd48a18eaa 0x21d41b587610ebe 0x20bc29f85470a86 0x1d4c30d8025135e))) (q (q (w 0x101c3aa81a10eb6 0x1cdc438895d0956 0x1b742558755133e 0x47c0a9495d9146) (w 0x15ec2e887649337 0x20c43b2499f8af2 0x15040e387610bae 0x6f40dd8385070e)) (q (w 0x1d4c1eb875d06f2 0x257445181a10dba 0x111a0dec02906da 0x3842254831870a) (w 0x540de8871081e 0x219a0dec7530dba 0x25740de88678956 0x844d1895c837b)))) (q (q (q (w 0x21c40de89ab004a 0x186c30988fe837b 0x120422588709147 0x25741eb89a492bb) (w 0x25761bb844a87af 0x24521ebc3d702a5 0xf5a48ac61b0c2e 0x103c45043d787b6)) (q (w 0x26c60c982e49347 0x26921dbc3b7090d 0x3f40bd43d787ae 0xdac08c88eb07e2) (w 0x20bc244899702a2 0x103c3aa88a107be 0x112c22484ab080e 0x6f43ad875310e2))) (q (q (w 0x10841b540fd87ae 0x1d4c1de844b105e 0x112a07ec0fd0eb6 0x1d5407e83df1346) (w 0x3f643884ab07ae 0x17442eb82870b39 0x228e0f088a2837b 0x170a4d1c27d062d)) (q (w 0xddc43b49a58af6 0x1d541eb87530dba 0x3f643880fd0956 0x1d921ebc0e7132d) (w 0x1d9c0de899f0c6a 0xe341f9817b0942 0xf7c1de836b029e 0x1834221843f0842))))) (q (q (q (q (w 0x3a438e875b0c2e 0x1d8c06b869b010a 0x219c1eb8121134e 0x1d5436e875311fa) (w 0x48424580fd0956 0x1b743a988fd10ce 0x69427040fd81fa 0x142236ec4e707af)) (q (w 0x13a42a74867928a 0x24560d2891490ef 0x13fa4a2c27b05bd 0x265e2e885d503aa) (w 0x175a4cfc60d0aa5 0x89c2a949b383a2 0x3f607e8870936b 0xaa2438c61b1049))) (q (q (w 0x53405b88019002 0x1a4c00a49b781be 0xa0c1a146938d3e 0x9f41a049b9868a) (w 0x131a4ddc83704da 0x13a41eb49bd8a8a 0x17e4145859e87af 0xf5e30b83d6937f)) (q (w 0xb8a0c6c18d0029 0xb8e1a18341039a 0x27062e884d90379 0x154a4e1c075029d) (w 0x6e415049c589d2 0x62a0dcc195057e 0x7fc1a0486390c6 0xaa439249c7868a)))) (q (q (q (w 0x272e21485fc9393 0x174c4e381d104b5 0x12b438449cd868a 0x162c2fe49cf8e0e) (w 0x274e0d2829493a3 0x14fc33e82310e0d 0x186c14a49d5931e 0x131a4ebc1a50c2e)) (q (w 0x12ac3c744c789a6 0x276e255870693b3 0x277631186310ecd 0x111a4efc3ef0975) (w 0xe8424449e1881a 0x10b42b849e3893a 0x23224f2c40b090e 0x54405b804d0042))) (q (q (w 0xbdc42949e7829a 0x1854304832e93d3 0x182422a84b693d7 0x7542ea49ed8c26) (w 0x20c422549ef8ba2 0x178c20687d09063 0x184c308843693e3 0x27d624684b693e7)) (q (w 0x27e620689f78906 0x18d21dbc3b70915 0x99c15146358b4e 0x27f62d0861c93f7) (w 0xeaa4ffc6230c39 0x2806243848300aa 0x166a183c625060d 0xcba501c2810ade)))))) (q (q (q (q (q (w 0xf0429c4a058c56 0x281e317861c8a73 0x28262ee851d0a11 0x74c00e83890075) (w 0x282e0ba8340803b 0x171a506c3e70975 0x23d2507c4e908c2 0x6401d48f586a2)) (q (w 0x1c3a508c0a1013a 0x5bc0a84a139006 0x13ac1f6854c942b 0x286608c814e942f) (w 0x10e250dc3e50a99 0x5bc0a44a1d8192 0x31c21c4a1f80ea 0x288e1f383cc9443))) (q (q (w 0x28960ad81170d6d 0x12da513c3e30975 0x7144684a2988c2 0x28b618883409457) (w 0x12da517c36f0871 0x2c44004a31892e 0x6c416582a69467 0x193e3278356946b)) (q (w 0x282a51bc5df0c39 0x1fec3894a398622 0x28ee04281528ff7 0x15c251ec165065d) (w 0x13dc2e94a3f8a1e 0x290e17f82ea9483 0x111a3fdc7fb0e1d 0x28fa522c445004e)))) (q (q (q (w 0x28fe2888483085a 0xd12498c4571261 0x94c19f4a4783aa 0x29141bc84449493) (w 0x29361f285509497 0x1872527c44d0965 0x139c2a64a518b5e 0xa8c01288d094a7)) (q (w 0x294c2eb4a558542 0xee42414a5385ba 0x28fc1b58a578782 0x1a5251fc70d0e0a) (w 0x18b450d4a59859e 0x296e1b784349437 0x67a52ec4a90869 0x265c34a858f14a6))) (q (q (w 0xdbc52e844d08aa 0x1b4c2a1870707ca 0x28fc201851b0e1a 0x1c24389870f0b5e) (w 0x188c293852d081a 0x102c1b585290e32 0x14b63868705147e 0x286c529c5430e0d)) (q (w 0x1c4c296871709d2 0x1c34205836b0a4e 0x1c3c51f851b0e0a 0x14b616282a08a4f) (w 0xa8a51fc3e50965 0x9a42b94a5f816a 0x296437e4a618b1e 0x292a52cc5b308aa))))) (q (q (q (q (w 0x12ca527c3e5149e 0x1b4c47e4a63891a 0x56c25b4a658e0a 0x274424684a50d6e) (w 0x29a619286fe94cf 0x150c38389db149d 0xdac1d08483091a 0x293e389870d0e0a)) (q (w 0x12ca535c5b10c39 0x1bfa536c3e50952 0x29a4537c61d0bbe 0x1c3c38485af0952) (w 0x1c4c3168a4f0dfa 0x29ce4ac89d094e3 0x1c343828a710e32 0x72c27f4a718a4e))) (q (q (w 0x11ca53bc5d714eb 0x29d44f385d702e2 0x1c0416482a3054e 0x1b4c09088270c66) (w 0x1c34382836b076e 0x12a438785af14de 0x1c4c3168a4f0e12 0x29b4383463394e2)) (q (w 0x265c246844d0a86 0x18cc38c858b13a2 0x18b452787090e1a 0xd5a319c5270e26) (w 0x189c259464d8c9a 0xe8424149e787ca 0x11344f3848d149f 0x150c38389db1496)))) (q (q (q (w 0x1c4c386870506d6 0x167a536c6330e2e 0x29c62b885770502 0x279a3f6c36f0fd9) (w 0x150c38389cf11b2 0x29b41d08483091a 0x1c4c386870506d6 0x1702319c6330e2e)) (q (w 0x273e27485a30c4e 0x520fac1f50a45 0x23f40a8811500f6 0x211435b8673022e) (w 0x1b4c0aa815f02ce 0x18ca291c4330e0a 0x109c24146338a7a 0x14f428b89970da7))) (q (q (w 0x279e1b787e491fb 0x16342b8870d11f9 0xdbc26f48fd8c66 0x29b629e871289bf) (w 0x1c241b78a798fca 0xe641d287071496 0x10a438787050906 0x153253dc633085a)) (q (w 0x145c2414a7d8a3e 0x18cc213857114ff 0x13a43f6463394f6 0x1c1c52587130e12) (w 0x1c3c38285430a7a 0x15c425f88fd0e2e 0xcfa319c63314f6 0x188430e47ed85e2)))))))) (q (q (q (q (q (q (q (w 0x534026815091fb 0xb24413870094f7 0x1c5a540ca690dfa 0xabc19947fb8ff6) (w 0x2946528870e9507 0x1322542c2c90ba9 0x2b446544c986aa 0x131e0c484c69197)) (q (w 0x6d2138c18704e1 0x13642cd41b58306 0x167626c859c8b37 0x7a21bec34f06f9) (w 0x6140f541e9830a 0x7be0c281ee83d7 0x10520f6c18503d9 0x60c0dd441586a6))) (q (q (w 0xde61a783788377 0x9ba2ccc4d90b31 0x61c136426f830e 0x20b626c882c84db) (w 0x7c22cfc4d90b3d 0x135c29b41f1830a 0xeae1a883aa8a6f 0x13f2407c351101d)) (q (w 0x135427f44fd89aa 0x140e26a850289ff 0x140229dc4d70a75 0x61c41b450189aa) (w 0x263e195898e906f 0x23a2323c0850c8d 0xd4c4bf48e98306 0x259626c896492ff)))) (q (q (q (w 0x280a4dec1891379 0x10b44df4a0389b2 0x161e2688586937f 0xe7217dc5df05f5) (w 0x1334279439d8692 0x1626268858889e7 0x1012268c4d10b09 0x5f40d5434b8696)) (q (w 0x10160c084c28357 0x1c6a0c0c1810989 0x18a431a44c3858e 0x157e26b855e898b) (w 0x28d22c2c32b13a9 0x18b440b463581b2 0x8be313822e902f 0x1e92415c31f1055))) (q (q (w 0x61c4dd497d92fa 0x275631689de9377 0x237a0bfc17f04c9 0x6440dc42658bbe) (w 0x10e625484388373 0x12ea46fc631096d 0x18a45074a358956 0x287622a8a1c941f)) (q (w 0x20a2543c5b30c39 0x18b44c148298c56 0x18e631c818a9307 0x62a31dc63b0315) (w 0x192c1ab418b8c7a 0x18f6335864086af 0x18ea320c65f0cad 0x197c1ab463b8cbe))))) (q (q (q (q (w 0x192e32a864c86af 0x520c1c1830029 0x62400a41918322 0x6160c280148313) (w 0x520c3c1870029 0x1bac00a418f831e 0x195637a80148c9b 0x5232bc6f30029)) (q (w 0x1be400a465f8d6a 0x1ad637780148cd7 0x67a00ac6710029 0x340cf4007800e) (w 0x46008819e801b 0x10120cfc6df033d 0xd340c04405869a 0x101626584048303))) (q (q (w 0x1b9a0c0c4cb0301 0xd5426346718ee2 0x1b9e26989bc8dbf 0x26fa375c4231405) (w 0xd540c446ef89b2 0x67e3b8819e8313 0x19322afc3bf0abd 0x1e0432a464d8eea)) (q (w 0x195e3be86568cab 0x19aa32fc6bf0cbd 0x1de435a466b8f0a 0x5633d80148d6b) (w 0x201233dc6251055 0xcd444646bf8b4e 0x99619382648de7 0x287237ac5a3141d)))) (q (q (q (w 0x3a437e46f98b66 0xa6441b4771864a 0x20ae01082a8900b 0x22360068007030d) (w 0xcfa4dec37f10c5 0x2d440049bf8b96 0xbe44294a03800a 0x28760648436941f)) (q (w 0x2a262b984230aed 0x1c4a545c2bb065d 0x14da504c7111412 0x4e2546c601040e) (w 0x2a3e08b814f008a 0x2322548c30d0685 0x2a4e0068011000e 0x2a5613580df0545))) (q (q (w 0x187254bc25d1019 0x100c21b4a998bca 0x38c07588c89537 0x2a7e0e282a0953b) (w 0x271c4e6825b0ade 0x15924e6c2c9068a 0xbc41a14aa18982 0xb645494aa3844e)) (q (w 0x1532552c70d05a6 0x108c3004aa78a36 0x2aae2bc85649553 0x273a556c07b02a1) (w 0x100c21a4aaf8af6 0x2ace29f87069563 0x232255ac5e10c39 0x1542238a450162)))))) (q (q (q (q (q (w 0xcca55bc483090e 0x178c30e4ab98556 0x2af628e85ee9577 0x218a55fc0e502a1) (w 0xd1228fc5210a3e 0x16ee15585bb136a 0xd141a081ff04b5 0x17042dd85c6936b)) (q (w 0x48408f88c88b77 0x2b0e54685fc9583 0x280a562c5950bf9 0xa2c2cd4a038176) (w 0x2b261638a0a958f 0x112a565c36d0895 0x2b1c3014acd8046 0x16442b84ac78bfa))) (q (q (w 0x2a4e3868a92959f 0x12d2568c15f11bd 0x35c2234ad387ce 0x128c252836a95ab) (w 0x272e21389ca8947 0x1a5256bc1650d29 0xc441a145238a46 0x148e0b2852295b3)) (q (w 0x161a56dc0d70891 0x15c256ec5c704ee 0x170256fc5910812 0x164c2b945c195ba) (w 0x55425d4add84d2 0xec41d783ca95c3 0x17f42118ac695c7 0x1594053834a95cb)))) (q (q (q (w 0x1041ce40a78ace 0x1c3a1a5c3cf0796 0x284c38b439d8b46 0x154c1d981f48797) (w 0x14220fac4e90a9a 0x2ada1d9c3b3075e 0x18dc32d4509881a 0x269c08e84a68cb7)) (q (w 0x18cc1d4835f06c2 0x7e40f44ab7881a 0xfe01f800095cf 0x269a479c57b11e5) (w 0x3744f04ae9823a 0x2bb61d4848895d7 0x1bfa577c53d0e21 0xf2c38a8af18bc6))) (q (q (w 0x2bd61f284ba95e7 0xcba57bc5e50dfd 0xe6453c4af98556 0x1bfc2f287110906) (w 0xf2c384870f06de 0x2bbe2f28aee94f3 0x123451f87130dfe 0x2ac41e588d914f2)) (q (w 0xf2c308870f06de 0x232253cc8d90e12 0xe1422580b101ce 0x2bee2f287110c66) (w 0x1bfa536c3e514d9 0x121c241805515f6 0xf2c579840d0a12 0x35c34a4af394f2))))) (q (q (q (q (w 0x12cc2268461088e 0x1034577871307ca 0x2bbe24685e30e2a 0x1bfa57dc2b50de9) (w 0xf2c38b8af315de 0x2e420a43cb94f2 0x2dc1514a798912 0x21ee087887a95df)) (q (w 0x17c2579c51b0ac1 0x8ec1964afd8b7a 0x160c2c0851f0572 0x43257fc5f30be2) (w 0x4d61a0810b026a 0x2c05c83ab0911 0x312580ca01082a 0x436085810d0152))) (q (q (w 0xdaa581c4970971 0xd1224dc49f0936 0x16a430e449f84ae 0xf9425c4b058e1e) (w 0x1d40b18672960f 0x21140a78a650d2a 0x21160aa8709029a 0x2242582cb050e29)) (q (w 0xcfa1a5c34b0ca2 0x14bc2fe46518592 0x100c1cc88669613 0x9c2433c4870912) (w 0x2c2e15482a704f6 0x2bc638a8af11609 0x2c16233846306d5 0xdaa586c05303d1)))) (q (q (q (w 0xd12587c46f08da 0xef43f54b1185b6 0x29e424147eb884e 0x2c4e1418a9294f3) (w 0x121a58ac2db0bad 0xb0c2e94b178236 0x1be437e4b198b2e 0x2a4c16e82cd0d2a)) (q (w 0xd841c681bc9637 0x2c7e2d48aa0963b 0x180a590c28b0b39 0x175a591c52b062a) (w 0x2b5c3804b25859a 0x13fc0ca859c95af 0xc4c18a8a92964f 0x1c242d7870e9653))) (q (q (w 0x119c20686329657 0x2bc438785af0e12 0xe1c2224b2d8796 0x2be415146338c66) (w 0x18ce206863295f3 0x1c3c54e85b10df9 0x14242068ab7088e 0x2cbe2098576956f)) (q (w 0x2bc45968ab71655 0x1c142938a72956f 0x119c59545278e1a 0x17443198b2a965b) (w 0x2adc2c58527165a 0x1582319c3cb15e2 0x1802299c533049e 0x57c3804ab7840e))))))) (q (q (q (q (q (q (w 0x2ca454986b7061e 0x2a9c2ff4b2d8506 0x2a9e1f284b9165a 0x1724598c4c70ae1) (w 0x14cc5494b338e0a 0xf9c2b0867304aa 0x2cc42c784b307c2 0x11345998a3f0e26)) (q (w 0x1c341e58b0514ae 0x28fe578840d0e0a 0x2caa598c49d13a1 0x121a51fc633147e) (w 0x2cac2068b338232 0x2bc438c84970d6e 0x2c1259aca3f091a 0x2cac59bc40d14ae))) (q (q (w 0x28fc2468b3513a2 0x2bc41e5870d0e0a 0x2cd61c38a4a947f 0x2ce622283c90e0a) (w 0x1bf259dc3bd06d5 0x131c2d885770532 0x111c59c85d70e1e 0x2bc45958705081a)) (q (w 0x18ce3198a3f0796 0x1a5251fc71914de 0x2c14235852914ce 0xf2c226870d0e0a) (w 0x2c6a533caf1147e 0x2744300852b0506 0x1c3c1b784b3091a 0x149c1c88a6d0ba6)))) (q (q (q (w 0x162c2268a670e12 0x149e5788a3f0796 0x299e5828b371661 0x131c1b78ab10ae1) (w 0x149c53387090e1e 0x1c142268a3f0b16 0x18cc1e58af10e1a 0x2a9416a8ad68a4f)) (q (w 0xdbc38746339526 0x25e02f809694db 0x139c2ea89ef154d 0x2bc4293858b0ba2) (w 0x17fa553c3cb147e 0x14bc4e84ab18a62 0x2b5e205895906d6 0x13d429e84c70ae2))) (q (q (w 0x1c343828aa70e26 0x149c51f858b0ba2 0x2c4a553c3cb15e2 0x12344e88601040e) (w 0x162c4f785d5154e 0xf2c5788527147e 0x149e53586fc8797 0x53a51fc16d0d6d)) (q (w 0x294a553c08102d6 0x74427f4a538796 0x20453281509627 0x58c4228673144a) (w 0x10c1cd484582aa 0xe6e0b186948087 0x265a422c4331089 0x2322512c3610b2a))))) (q (q (q (q (w 0xdaa03cc07d00f2 0x14ac2ff4a658b2a 0x10b4211880a9637 0x287622a8a1c9657) (w 0x2b164ac8ac506d5 0x2cc61f7815d0971 0x223a59bc49b0911 0xc2c549488f8af6)) (q (w 0x8ec31b4b39861e 0x9cc0bf4237846e 0x8ee164834082ff 0x9ce325866509a1) (w 0x42c1bb803311a1 0xb3c06e8449054e 0x211434a846b02aa 0x1c1c387852709a3))) (q (q (w 0x149e38885dd0796 0x19cc2938a510e11 0x177425b84b307de 0x1c4c38c8a530e22) (w 0x82404c45278e2e 0xe5420885ff00f2 0x265c2b88633165a 0x131c2ea85d113de)) (q (w 0xfbc34a867308d6 0x12cc0aa884507c2 0x1c1c3868705096e 0x294c2c587130796) (w 0x18ce57887170a4e 0xe7c23d8a8d13a1 0x204c1ef4a518b16 0x100c05d807914a2)))) (q (q (q (w 0x131c2d785710ae6 0xf841f786730e1e 0x294c31987090966 0x1c1438b85270b16) (w 0x1c4c57883cb0e0e 0xe9c42289f880f3 0x1c1c06e8a9d0d2a 0x2dc24345278796)) (q (w 0x204e0638a9a8c67 0x150c3888af71425 0x1e61e5870700f2 0xfac13c841b04e5) (w 0x111a139c5f30bda 0x15c213cc41101c6 0x27e6204841b8b1a 0x1c0406e89cd088d))) (q (q (w 0x211429184d10d2a 0xdfc13944d182aa 0x1c4428e84d10972 0x16bc37e87090a86) (w 0x1c0c38586110b62 0x1c5c22687130ac6 0x1c1c38c8a6f0e1e 0x9ce03c8af10796)) (q (w 0x15cc37e82990891 0x265c26385b1070e 0x1c1452c87090e1e 0x162c2e885d50e1a) (w 0x1e42268af104e6 0x1872139ca530e2e 0x294c388827315ee 0xe74537871884e7)))))) (q (q (q (q (q (w 0x25c4284437f84e6 0xdfc38687050fba 0x113413985b511b2 0x2bc41e5870700f2) (w 0x9ce1e58ab280f3 0x1044223407980f2 0xd7c1b2847086ff 0x134613e826c873b)) (q (w 0x10a291c16d0685 0x1304504850b142e 0x176c1e587030e16 0x10e38887130a3a) (w 0x1c3a381c0930071 0x124c2478a530086 0x9cc38c871500f2 0x1bf42d3861c8087))) (q (q (w 0x232438b895d01d6 0xe7c08d85dd160a 0x120c45f84870e22 0x1c14284840d0a86) (w 0x125c35b848d0e1a 0x1c6402183cb0e0e 0x104c58b404380f2 0x1c3c2d78a6e84e7)) (q (w 0x10e38c80430e12 0x6d2385c5790ad1 0x19942e041b5838a 0x162c3fd45c18c96) (w 0xd9429b46658af2 0x149c26286fc8ff7 0x11e42bc83710896 0x1a542638adf0ae2)))) (q (q (q (w 0x202c38b839f0ff2 0x10342268a670906 0x123438687050a12 0x1c1c0218af100f2) (w 0x275433944c58796 0xb6c10383168a13 0x1a543008b2905aa 0x162c4e889ef0baa)) (q (w 0x1c2422688d908aa 0x1bfc2f282ea8a4f 0x97429b8869021e 0x18042b982f1040e) (w 0x1c441e587070bfa 0x294c263853f0cca 0x10c57884c50a4e 0x12341e587070e0a))) (q (q (w 0x1fe456d404380f2 0xf2e08a814a80f3 0x1872262c8f30e21 0x37c0a644c7903a) (w 0x19962fa85d08a4f 0x1752422cb390681 0xf042ff48bf8b2e 0x13dc2e4836b1672)) (q (w 0x109c38687050722 0x18042978a6491e7 0x13d427b8b390c06 0xdaa4b8c70d0e0a) (w 0x2ce41de85ff085a 0xe342ae84f712e2 0xcfa2aec70d0e0a 0x26fc2ff49cd8bee))))) (q (q (q (q (w 0x13dc2aa855b1672 0x2a4c2cb85d2937f 0x28261268253154a 0x14c455289cd0ba5) (w 0x164c30049cd9412 0x28244e685609427 0x27324b8c971139b 0x18c4380897111e6)) (q (w 0x18b438986290e2e 0x2802479c6230e32 0x14bc292836b083e 0x1c442018aa092e3) (w 0x1c542bc84830e1e 0x27442fe83b50a7a 0xe2c3f58971158a 0x1c5c389871911e6))) (q (q (w 0x1c14314862d0c46 0x10c30586090e1a 0x18b429f871291e7 0x2732479c8f30086) (w 0x1c5c3898719137e 0x18a431686230e02 0x1c624b8c0430c62 0x175a4dfc0430c46)) (q (w 0x180c59c89cd85b2 0x14c455285d69413 0x1112504c55d1412 0x23be38a838311de) (w 0x23bc38484550969 0x1c3c38887150982 0x1a5429e85790b16 0x182c3048b150ba2)))) (q (q (q (w 0x574246855d07c2 0xfdc33984a10d6e 0x18c43808a0912b2 0x1c1438689bf11e6) (w 0x10c316871312e2 0x157431487168abb 0x80c2ff40438086 0xe4458983448abb)) (q (w 0xfbc58145cf8b9e 0x23ce51886b68e0b 0x10c307897182da 0x1c642e789bf82aa) (w 0x5544b845cf889a 0x7440ea834512e3 0x1c64021860f0a06 0x140e2e78391089a))) (q (q (w 0x174c2e7c4290b39 0x5dc12d81991413 0x183c4798341067e 0xd040aa844d0e32) (w 0x9442844a518086 0xcfc226871314a2 0x2a4a528c34102aa 0x275433982510496)) (q (w 0x1c4c52885d30b1e 0xd040aa833f089a 0xa2c2e94a518a06 0x29663078ae094a7) (w 0xa8415380df04e1 0x1bfc19286fd14cb 0x26fc38c4a6f838a 0x7fc5378a92937f))))))))) (q (q (q (q (q (q (q (q (w 0x294c22689bf068a 0x125c2f849bf8086 0x183c0b686b714df 0x2a3617880430c2a) (w 0x53c21c8a6d1149 0x39438488c9022e 0x2a541538771018e 0x1adc37f83250dfa)) (q (w 0x7fc54981c514de 0x174c2bc8a8d068a 0x29441788a53137e 0x10c30c86150c1e) (w 0x2a04281844d0e32 0x5dc28445038086 0x10c30788f302aa 0x1dc6226834102aa))) (q (q (w 0x1bf4452c0d502a1 0x26fe1f289c491e7 0x183c2a187070e1e 0x27160218345044e) (w 0xe6e06a839b13a9 0x94437e82a70ce6 0x1bfc5498325038a 0x29460ff80430612)) (q (w 0x294435b84970be5 0xd144e287110a3a 0x113402186150c1e 0x183c3b8897105e2) (w 0x1c4c38b844d0086 0x186430788da8ee3 0x25c653486fc91b7 0x183c2e349c5857e)))) (q (q (q (w 0xaac22680430c32 0xc9416286fc94a3 0xa0c18686ff1526 0x29be040815094db) (w 0x1dc452884e90e1d 0x1c6438985030e2e 0x160c2c0851e8a07 0xeee1dd80668a3f)) (q (w 0x2040ad88f30d29 0xc2437f86b7064a 0x1c1c33982511526 0x12dc25983e507de) (w 0xd041a281ff0c1e 0x109424247718086 0x232454780510186 0x53429380d5003e))) (q (q (w 0xc9450c81190dfa 0x125c35b83090dfe 0xfbc25c4485891a 0x26cc54948f38ce6) (w 0xd140ff85d50516 0x24c4da4a518682 0x24e0858151039e 0x2364230869501ae)) (q (w 0x12143b88a510e2e 0x1c4c02183450682 0x236630784b68ee3 0x10c307817311e5) (w 0x1dc438988f382aa 0x28fa528c7190a06 0x1dc45288a3f892e 0x2a4a281c5030e32))))) (q (q (q (q (w 0xfbc339824b138a 0x183c1a181cd0966 0x81404e47718086 0x1c1c16b80811526) (w 0xf841f286730d2a 0x12dc259815d02b6 0xcd41418a6d0d6e 0x276021860f0ee2)) (q (w 0x4f4100808f04b5 0xd0c0e681191432 0x123424b84850d6e 0x2763898043013a) (w 0x118434a82c712e1 0x10c04e8a810e2e 0x27451f88f2813b 0x27638c87130a06))) (q (q (w 0xcd601280b50305 0x121a242c3770891 0x27d4244450393ea 0x23ce08a887e8ee3) (w 0x104c2454971809a 0xf6424549c5874a 0x20a251fc40f0896 0x35c34b4a5187ca)) (q (w 0x2a360ae86b894db 0x29b2547c1190d71 0x29b6399888908c2 0x2a3a54dc46113a9) (w 0x45c4794a8f892e 0x115425484ba91e7 0x2a962ef871a953b 0xcc2478c5dd11e1)))) (q (q (q (w 0xc0c1974ab38466 0x3443f42b7856e 0x6d2181c7290022 0xc0a0dac0210432) (w 0x107c2b84303800e 0x33c0a94adb8852 0x9f43004af1823e 0x122405c848295ef)) (q (w 0x2ca61f38a34962f 0x11d623a836108ed 0xd12181c7290605 0x2cb6128847785ae) (w 0xc2459ec2d10681 0x2a461258a90967f 0x18725a0c3090681 0xc241814b438c62))) (q (q (w 0xe545084b45861a 0xd12508c0a103ae 0xbfc4784b4782e6 0xb4416b83029693) (w 0xf641ea83969697 0x256424e848b0756 0x74c01e43d5890e 0x78428541018202)) (q (w 0xddc03e83de83a7 0xf664ac848680fb 0x265a5a6c4bf0a19 0x23c20dec1bd164e) (w 0x1742593c2ff092e 0x8f42a94aab9556 0xcd42244b4f89d2 0x109c2434335888a)))))) (q (q (q (q (q (w 0x2d4e0f0850c96a3 0x2d5630b861b0521 0xfea5abc65d01f9 0x2d441b54b59876a) (w 0x266e070899a96a3 0x186c30682af065d 0x2d76059818696b7 0x122c24484211675)) (q (w 0x15c4140826c9677 0x13042724b5f8aee 0xb3c19d817a96c3 0x39c090897896c7) (w 0x24fc4cd8151029e 0x22ce07088b296cb 0x2d94041808712f2 0xe141bc4b67927e))) (q (q (w 0x2dae225844716d3 0x5144bc8b6d881e 0x2d9c49f8083010e 0x10342bb4b6f8a8e) (w 0x15c4140857696e3 0xdd44ac4b73881a 0x100c2bc844b0c02 0x2dd6260856b0ace)) (q (w 0x10345b9826d0aed 0xdd407f847896e7 0x112c22384290b9a 0xa9c138840d0ae2) (w 0x1e5a5bbc0e70552 0x185c17882ff16ea 0x1cf44af878b0c26 0x39c0a981190d82)))) (q (q (q (w 0x12ac04384a90f12 0x2764493826105d6 0x1b9c2a28b731312 0x39c0a9810f0e7a) (w 0x184c30d8005010e 0x257c25484ab0f12 0x2c142ea4b75851a 0x244c2018579076e)) (q (w 0xa442b585670556 0x257c30986170c36 0x1b840908153018e 0x13045ba8b6f1336) (w 0x2d9c4c4854513b2 0x12ac3c584a90f12 0x249c255873d04c2 0x2d461c28b5096f3))) (q (q (w 0x2dee00586e716e5 0x3842258b51088d 0x1e2c1db8b7b12f2 0x2dd45bc840d051a) (w 0x12a4255878912be 0x48408f897896a3 0x2dee11e8a0e96f3 0x2d465ba8b7916a1)) (q (w 0x2dda5bac4611305 0x6cc15482a704f6 0x2dbc4cd815316f2 0x3a45b3895f0dce) (w 0x12ac3c48b511252 0x112a5a8c5470952 0x186c4374b6787ba 0x107c224486f8c2e))))) (q (q (q (q (w 0xa4a5b7c37712ba 0x2afa5bec6170c36 0xaa44944b7f8112 0x9c25c0c25d04c2) (w 0x2e0e15482a7057e 0x14f412d81cd0681 0xbfc49688650686 0x2e161758b5105e2)) (q (w 0x19340d289070db1 0x191c2a189078d6a 0x53400f806d010a 0x274e4e98988970f) (w 0x1c1c493873d04c2 0x269c07486d5170e 0x186c24580b510da 0x31c2558b510c2e))) (q (q (w 0x25e2436c14d003e 0xf6c028878901c2 0x12a40a6801f10da 0x186c5c2486d8956) (w 0x25cc4ec4b858c26 0x249c36a8261170a 0x112c23e840d1706 0x1b0403d80210046)) (q (w 0x1e243838b790e7a 0x43c25584a916a2 0x21b40a3811f0232 0x195c0f089568dab) (w 0x14fc00a86d90d6a 0x191c04080890a86 0x21b4090811f0daa 0x209436c46d580da)))) (q (q (q (w 0x1b430d86470d6a 0x16144b18089010a 0x2d44040854307b6 0x255e36a80fd0956) (w 0xcc24b1c0e10299 0x1ec0af82f70b0a 0x4645bc873d0d82 0x1b5407e895710da)) (q (w 0x12ac5a8861b0c1a 0x1b561b684e48b0b 0x1e72436c58502a1 0x1c2430b861b125e) (w 0x19224abc4a916a2 0x22743cf879d03c2 0x24ec1a282270a86 0x1c2449f861b0556))) (q (q (w 0x2df249dc4a916a2 0x24ec4ab4b7d834a 0x53a49dc0c701a6 0x24ec39249578242) (w 0x12a44ab884901ca 0x195249dc86d0b0a 0x1b645b981e11266 0x150c0a786b5021e)) (q (w 0x255c464887f0312 0x4f2499c0e701d2 0x24cc5b24b858942 0x16145a8886d1276) (w 0x21b408f814e90db 0x25cc35a45858b0a 0x1954453887f0a86 0x62436c88a716e6))))))) (q (q (q (q (q (q (w 0x43c090811f1582 0x69430b8b6090db 0x24ee13882a29267 0x2c2c4688195038e) (w 0x2d860b980fc9583 0x68e0d381a31215 0x21b20d3c4bf09c9 0x13962c2814116a2)) (q (w 0x78428385650e95 0x1c6a283c6130c2e 0x186c10781a505da 0x18342a885070c26) (w 0x238c3e54507846a 0x184c30d872d0e8e 0x21b655087148aa3 0x21b42838aa10d11))) (q (q (w 0x173413882a30aa2 0x25dc178828b0af2 0xfc41df86030bfa 0x184c30b887d06d6) (w 0xf2283c3e10a86 0xc6c475817102e6 0xc6e0ca8199036e 0x5c40b981931239)) (q (w 0xc6618d8319063a 0xb2407e88c1065d 0xa8c15580ff08f2 0x16140aa861b0c1a) (w 0x8cc429431b905e 0x228c36245519182 0xfc41b587af0f7a 0x554306855090db)))) (q (q (q (w 0xa042e945518b0a 0xc6c1648a7504e2 0x16140b884791616 0xb6419f431b905e) (w 0xc6c18c891d1292 0x154407e817108f2 0x150c436840106ce 0xf7c41785070a7e)) (q (w 0x464206847d0902 0xddc224895d0806 0x22ac272800516de 0x2d442c2810f0282) (w 0x26a411a86768633 0x1d3c3a3836b07e2 0x150c30683190e86 0xf7c417850707c2))) (q (q (w 0x100c206847d0902 0x2dbc1bb844912ba 0x50445584e5000a 0xc665a88585021e) (w 0x1c6437f8b270e21 0x183428383190d6e 0x14455810f16a2 0x464224840316de)) (q (w 0x20bc2a1847d081a 0xddc4ae848107be 0xc662c2814109ca 0x1f1c18dc9810c05) (w 0xdac0f083bf04ca 0x1eac3a287bf0d8e 0x184c30d83190e1e 0x2dbc455810f16a2))))) (q (q (q (q (w 0x20bc2a1847d0232 0xddc4ae848107be 0xc662c2814109ca 0xc6e309861b0635) (w 0xefc18d82650fa9 0x1b2c3a4836b03c2 0xc643d987c90e26 0x150c29f83df105e)) (q (w 0x2d4408c848108fa 0x25745b788ab021e 0x16140a084e506ee 0xd9e46b87ba8633) (w 0x11342eb84e7133d 0x2df415584bd07de 0x1c421bbc3ef0c1a 0xfbc30683771352))) (q (q (w 0x18345a443778a86 0xddc11a87110dfe 0x16140aa8b510a86 0x1f7c5414377818e) (w 0x183435b816d01fa 0x1b221f8c1550c36 0x3f40b685431352 0xddc1f882351506)) (q (w 0x2d4430d860d07de 0x19da1bbc58502aa 0x1a24260850b03c2 0xe9c34289a70a3a) (w 0xfc60b980150a86 0x3f4272c2331505 0x184c30d860d07e2 0x231c5ad450782aa)))) (q (q (q (w 0x19cc0b9816b01fa 0x5545a883770a0e 0xdde07380e10b0a 0x183455982f90d31) (w 0x139c27045518c36 0x8d44d486aa8fbf 0x3f41f8854307de 0x18341bb86950aa2)) (q (w 0x16140aa8b510c26 0xdde07380d701c2 0x183428382351505 0x3f446481550c36) (w 0xe9c349865f02da 0xddc24684970912 0x35c070858516a2 0xdde18c815301ce))) (q (q (w 0x110c20388f907bd 0x3f40b683f18916 0x141e1d3848909ca 0x183442d87190d66) (w 0x16140aa8b510c36 0x54c07380d701c2 0x141c38b486d8632 0x186c306866b0d62)) (q (w 0x3842c2815516a2 0xc640a980e701ae 0x1222283c86d06ee 0x245434943f187e2) (w 0x5b41f883a71192 0x384063858516a2 0xc640a980e701ae 0x197446448a38a0e)))))) (q (q (q (q (q (w 0x183427285509183 0x131438a45518c36 0x269c244848d0aa2 0x24642a188c1074e) (w 0xddc28388a301fa 0x38406b80e710da 0x184c30d860d02a6 0xc642c2815516a2)) (q (w 0x118415d883486ef 0xf7c58e81bc898b 0x122c21f8443080e 0x1ca42a584c50e66) (w 0x131639a83a7134e 0x131407e816d07e1 0x39c43f8697074e 0xddc2c280e101ae))) (q (q (w 0xc640a983190c86 0xfc6555873086ef 0xe341f88a6d0979 0x110c26083df07c2) (w 0x12344ac8403087e 0x269c244848b0e62 0x21fc2a183a70e5a 0x1ca40a980e101ce)) (q (w 0x184c30b860d0e42 0xc64321858502aa 0x9843a643f186ee 0x131648a87d713ae) (w 0x175a283c4c11555 0xe340d284c510de 0x139407e81730802 0x16140aa861b0c1a)))) (q (q (q (w 0xf5c35844018a96 0x2564260838d1556 0x100435386ab0d5e 0xf5e43486130c2e) (w 0x1c5c2e8857911dd 0xe341f9867316ea 0x1c5438889590982 0x185c1eb870d0d2a)) (q (w 0x31c0aa8b510c26 0x150c246858501ae 0x100c21f844307be 0xe9c4d384890916) (w 0x3c1f883770632 0x195413089d686ef 0x23240c48b730db2 0x31c07080e706ee))) (q (q (w 0xfc418c864316a2 0x2d521bbc31902a6 0x175c3e243d784c2 0x1f0a1f8c2ab056a) (w 0xa042ff43d787ae 0xfc41eb87448803 0x110c1ef8b3b071a 0xe9c4d3848b087e)) (q (w 0x19343ba872b0d52 0x266c06380d701ce 0x1eac18c864302a6 0x89c107437786ee) (w 0xfc60d284e287af 0x12f2262c4c109c1 0x2cec1c685070fee 0x10fc22183df07c2))))) (q (q (q (q (w 0x122c3e8848d0806 0x1f241d389a70912 0x14fc3d987c10cae 0x184c30b860d130e) (w 0x150c07080e701ae 0x16140aa831906ee 0x110e0f0891a86ef 0xc6618c837702a5)) (q (w 0x11221bbc4ab0f15 0x1fd225ec391070e 0x16140aa861b0c1a 0x276c0d289888a0f) (w 0x249a2a8cb510632 0x14f44ec470d96e6 0x1b4e28b86d28feb 0x1b7c07e82c908f2))) (q (q (w 0x2ddc4a3837501fe 0x9a4155844b088e 0x2c2c15482a7081a 0x24b241ac58502aa) (w 0xafc5ab486d9486 0x16140aa861b0c1a 0x21be1558b5113b6 0x24b2451cb510a91)) (q (w 0x144c0fc860311fe 0x2d44309861b03d2 0x230624b89008a27 0x2bda463c6130c1a) (w 0x2c1443782a30dd6 0x21be2958529000e 0x146428d88c70f2e 0xcd40d883770a26)))) (q (q (q (w 0x228c3c8895f0052 0x20d44d5840d0992 0x21ba289c4ab0e7a 0x24b2437c37712be) (w 0x146428d886f1182 0x1e44451851303b6 0xcd40d886130c1a 0x1034264895f0052)) (q (w 0x12ac39e88351356 0x144e309850a83b7 0x146c18d82651259 0x27640f084c10a26) (w 0x103449381db0a7a 0x26ac4c4848108fa 0x43c5a889db106a 0x1b0439e812116f2))) (q (q (w 0xc640a981190956 0x2d444b989da83b7 0x99620689270fea 0x276436f89330e19) (w 0x112c1b689890a7a 0x1cf45a889db04ca 0x264a132c9290956 0xc6e2c2892b1226)) (q (w 0x295c1d089510a31 0x249c264831b160a 0x113439e837712be 0x2dca289c3191312) (w 0x228c2a88513034e 0x112c223836d1312 0x24a413287910c2e 0x12ac0a9810f03b6)))))))) (q (q (q (q (q (q (q (w 0x14a428c41a78632 0x64c2e981e90b3a 0x23a40db8a75032a 0x14a443641b78992) (w 0xf2289c6130c36 0x7ec0c983c7012a 0xac289851903d2 0x2c142358467036e)) (q (w 0x257c2c28b51087a 0x11f4240812106ee 0x228c4938261080e 0x2de40ed892904ca) (w 0x12ac39e81190d82 0x10342648153021e 0x146201ec319034e 0x6f4289860315ce))) (q (q (w 0xf4224837506d6 0x101c23e837712be 0x1034264892704c2 0x1b045bc82651146) (w 0x69c240810f0232 0x12ac39e81db1252 0x2d4418c81530242 0x118448880fc807b)) (q (w 0x24ac489831b128e 0x1b042c28155007a 0x43c08c82650f22 0x24a40a984ab0e7a) (w 0xc644c4831903b6 0x2d345b9403d9336 0x7841cc80e90c26 0xea44ec8b5113b6)))) (q (q (q (w 0x25e42c281410916 0xc6401e80e101ce 0x69e15585d4812b 0x276c30b861b13a5) (w 0x249c13080c716a2 0xc6401e80e91252 0x6f64898290836f 0xc644768095036d)) (q (w 0x6de2fc8b20812b 0x1620edc1e105d1 0x6f2132c1fd0412 0x31c2c286170c36) (w 0x103449388ed04c2 0x25401e80e91252 0x15e40d341bd8632 0x185c30d82910ad2))) (q (q (w 0x23b413081bd0c26 0x100c21f840d124e 0x3a449480c7012a 0x1b0201ec319007a) (w 0xbfc07e816d0956 0xba204ac58505f2 0x276c0f086130c36 0x200204ac09516a2)) (q (w 0x25412e8b810042 0x161401e814516a2 0x2544b08928812b 0x276c01e806d03c2) (w 0x2da204ac98916a2 0x69e22584470046 0x24b4493809511d9 0x12241e08518812b))))) (q (q (q (q (w 0x12f44e041bd8742 0x27640de836b160a 0x50c20684c9012a 0x22ac0d3840706ee) (w 0x2562c2803d028a 0x98418cc913051d 0x161430b861b034a 0x2c2a18dcb5113b6)) (q (w 0x25221fcac10042 0x24a40d2831b1206 0x1b430d88ed087e 0x103c4c48b5113b6) (w 0x5140d3840d124e 0xc6204ac03d0b0a 0x26240d286170c36 0x10fc494826113b6))) (q (q (w 0x10344938b51081e 0xf42c28145034e 0x185c484431991da 0x9844ed8989034a) (w 0x2d44207843f1252 0x5140d3840d124e 0xc6e476803d0b0a 0xdac58284bd0bad)) (q (w 0x25ac4ec45139156 0xc6c155851313c6 0x23b421f89290632 0x2d444ed814300da) (w 0x103c203898906ee 0x16140a281a7081a 0x7c204ac095007a 0x241c43f4319809e)))) (q (q (q (w 0x150c51f88a70c8e 0x16140a2814300da 0xf404a8089010a 0x2260d286d4807b) (w 0x25601e8b5110e5 0x21c418dc5430f3d 0x162c20a848a86ef 0x4841d38603085a)) (q (w 0x7c40fc88390016 0x2d40a9451383d6 0x12a41bb4551823e 0x12842444377846a) (w 0xddc44e45698232 0xdde04a803d127e 0x185e07280df1091 0x1cfc04a82330a0d))) (q (q (w 0x5cc0b580fd0d86 0xf42c283770cfe 0x26a43d343778952 0xc00580ec8a0f) (w 0x8cc5b0867e8dab 0x2dd43d2470d846a 0x80419f82c90feb 0xf0c253806b061e)) (q (w 0x5c4351816d02aa 0x12a42c281730cfe 0x1fd2035c48d007a 0x7ac13285070a26) (w 0x1234210806b00b2 0x185c1d3848b0912 0x24fc0aa8b510c1a 0x5c435180950e1a)))))) (q (q (q (q (q (w 0x16140b9867f07de 0x1b40a9803d0952 0x1e72035c50506ee 0x78403587250c92) (w 0x1614386889d0c36 0xc6c04a803d0952 0x1ae01e84a9127e 0x83c0d081a51391)) (q (w 0x184c30d82ef04ba 0x12a43ce81e10952 0x1ac08781410636 0x12a4386889d127e) (w 0x1ae01e8585012a 0x183408c89e90d85 0x12a4386889d02aa 0x3f401e8585012a))) (q (q (w 0x185c0a941eb80d6 0x554306885284cb 0x1c92177c0fd0b0a 0x1a8c1d3826509ca) (w 0x1b0c3d381690ad2 0x7ac17782f705f2 0x1c3444e806b01fa 0x1834254837700da)) (q (w 0x24fc2c281550c36 0x2d72035c095007a 0x25615382a101ca 0x1e8207ec4210829) (w 0x1ae035803d0952 0x1ac01e853f127d 0xdac20583d8807b 0x126455483d880d7)))) (q (q (q (w 0x247a0f5c98706c2 0x654132c193038a 0xa8c15080e511a2 0xc6e12e82e885df) (w 0x321bbc38706f5 0xe141bd43c38416 0xf6608b814e86f7 0x17fa210c4c10acd)) (q (w 0x174a272c52909a2 0xd4c1b58391106e 0x15cc2b880bb09ca 0x9b2272cadb0b16) (w 0x15c405d84e5033a 0x1752272c58b0ae6 0x15c405d84e5106e 0xf3a272c58b0ae6))) (q (q (w 0xf9433e450786de 0x161601e80428a27 0xa52306c62d15e9 0x16cc50e46138192) (w 0x1fd620685708e1b 0x20d634482470ec5 0x1edc00680070ca9 0x90c11f800690db)) (q (w 0x90c11f888c90df 0x21ce0fc81ee90e3 0x1d0c00680070db1 0x228e19286d8913b) (w 0x53c0698083109e 0x542460c20d029a 0x21fa463c0d3010e 0x231c09088a39146))))) (q (q (q (q (w 0x47c44b48c99182 0x23ae1948a6891d3 0x23ac26183270df9 0x6ec11244c3858e) (w 0x23b60b888c68377 0x2302477c5471401 0x5c446448c1912e 0x230408f82c70986)) (q (w 0x130e16381710986 0x180c2ff842d0b35 0x2326008885c9183 0x23e630c860f1339) (w 0x1d6c003800d1191 0x6cc06c82a89193 0x15cc544882c91ff 0x240e2a2875e9203))) (q (q (w 0x1cda483c08710b9 0x1cda484c701064e 0xb3c485c71d064a 0x244e261890a9223) (w 0x108248ac4e91349 0x97413587630af6 0x1d943ae86190c2a 0xaa42618913059e)) (q (w 0xaa2210c91301aa 0x20c4834919816e 0x246e1f384b8920f 0x1c1433c491d892e) (w 0x5540b4816f0d7a 0x1504483876102a2 0x183c39b83270e02 0x54248fc0d50c36)))) (q (q (q (w 0x247a493cad501fe 0x108626189130842 0x5340a880b9120d 0x179c14b8900923f) (w 0x130c2bd87630b6a 0xb8413d89009253 0x179c2bd87631252 0x71c28286df0986)) (q (w 0x1c02494c5b50842 0x1cdc42e83270366 0x35457881530242 0x24b622987569257) (w 0x5a439b89390d79 0x84468890711d2 0x183c49489131256 0x10840e384c30c2a))) (q (q (w 0x108448887648843 0x2dc29344218986 0x130c48449118552 0x1d741b787569227) (w 0x130c21089029253 0x151448444219226 0x5bc55649038986 0xedc04583aa9227)) (q (w 0x26142cd49338916 0xf042a085369273 0x20e430085ff03da 0x24fe55b85fc83db) (w 0x15c24a3c6eb08fa 0x2c2c1548947132a 0x183c0a1811f1256 0x10843b382ab0c32))))))) (q (q (q (q (q (q (w 0x23243a986e701aa 0x1d8427482c10596 0xc9c380875d0a82 0xc9438e82cf0eca) (w 0x2462495c4c30e6e 0x231c0a8885d0446 0xc9c380892b14f6 0x1cdc192871d01aa)) (q (w 0x2ec1ea492b8986 0x20c48382230552 0x5340a980ff01f6 0x3542a084fd1256) (w 0x1c7438082cf0596 0x240c39b8325064e 0x1d6c3a984210ece 0x3fe41380fb8986))) (q (q (w 0x1d221eac57b11f1 0x183c1f38541169e 0x108618f87450e9a 0x19da261c81f02a5) (w 0x1cf40a9807f0842 0x3ec18f80ff0986 0x21c0a940ff859e 0xc8407f871a8843)) (q (w 0x53a07fc0fb063e 0x34c06780f3109e 0xc8419180ff01aa 0x71c11240f381f6) (w 0x206407d40ff839a 0x166649c85988987 0x207e1f383ef0f21 0x1d243a2894f0ced)))) (q (q (q (w 0x89c120884f8e9a 0x183c0d98541044a 0x130c16780fb063e 0x23e6090898c8483) (w 0x213e18f860f109d 0x3ec18f824111f1 0x47c079424181e6 0x90404380830db2)) (q (w 0x17fa120c0fb063e 0x35449349038a6a 0x3ec1208826924f 0x22743a180108483) (w 0x3ec18f82411257 0x90626182cb0582 0x55433b83e90975 0x231c489873d08a6))) (q (q (w 0x1cfc2a087490a8e 0x186c307874d104e 0x130c16780d5063e 0x904029898d01f6) (w 0x24e607d831f01e6 0x21c138840d124d 0xb06160800511fe 0x2e4154821f124d)) (q (w 0x209c16088a7016e 0x35412080531272 0x3ce07d80f30986 0x12ea07dc6f50ec1) (w 0x186c30789d50a26 0x90630d89d4843f 0x1a52261c6770e92 0x229a289c6b702b6))))) (q (q (q (q (w 0x15ca47fc0e9023e 0x209c48449398dce 0x23fe09088fe9213 0x252630d860f1419) (w 0x20c453808b16d9 0x253e47f80e90c86 0x9c24a8c40f034d 0x111c40080bb081a)) (q (w 0x2524383495f81d2 0x1c4a4b0c3270ce6 0x2ec5b3496b8dea 0xc9c4b086471002) (w 0x103421f496181d2 0x14fc04681a70016 0x3a43a286f50e92 0x205c3a449738e9a))) (q (q (w 0x25844b9869892ef 0xafc0b9895f089a 0x5544a789090592 0xaac47f8643029a) (w 0xaa24a7c0e901e6 0x242417281b304f6 0x283439e495f81e6 0x118430d860f0a7e)) (q (w 0x1bd43a486990e9a 0xaac4af81730cee 0x1d34079869901d2 0x25860aa894f0e8a) (w 0x21c112854503dd 0xb140e681c71212 0x11e20e3c0030326 0x111c225842906ea)))) (q (q (q (w 0x22ac373840d0ae2 0x2574594870692e7 0x1a543398461081a 0x5cc19389730e2e) (w 0x3cc307815512c2 0x3a40e3895f1706 0x1c3a4b9c94f000a 0x25ae38b869512d6)) (q (w 0x25e63a286f50e91 0x69a4c0c6990e9a 0x25cc49e8151081a 0x71c4af80051706) (w 0x1c624b9c0e9129e 0x14fc3008707123a 0x19cc4b5847d12ca 0xcdc193840d0d6e))) (q (q (w 0x5544b0816d02e6 0x26ac19a815302a2 0x25cc0d980290042 0x186c307895f057e) (w 0x3a445580f30556 0x24764a781c70006 0x112401584670201 0x111c2e685708057)) (q (w 0x2c2c373840d0203 0x247416489090366 0x3a4455894f000a 0x111c2e68574923b) (w 0x253e48e8837081a 0x23c240cc8191215 0x1cd435c82ff151e 0x183c192872f0e5a)))))) (q (q (q (w 0x1a644bb867691e3 0xcdc11281ed11e2 0x54408c833b02e6 0x2dac0d3800302a6) (w 0x247440c80f30c36 0x7b62a385450a82 0x242e04380831145 0x11342e6843d03d9)) (q (w 0x11f4301859c83db 0x7b42238997080e 0x15140f781fd0336 0x89419b82d30a82) (w 0xdd440c81510676 0x242c0a981211146 0x14c0c2802b123a 0x54419d8173044a))) (q (w 0x242c40c894f02a6 0xc94181402b923a 0x39c01541ed913a 0x8940f188a30012) (w 0xb6448581ed047e 0xae48e881905a6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14351864145614343323654),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,109413823348873),(21,75263565204224510704894015),(30,95),(31,14352192925980401221638),(33,95663820357678),(53,76473524235177996792119450),(60,8412683683694915371161),(62,7933036814230610911367),(68,7342335622723857211439),(73,4868313153310832181483881819742358),(74,873799495061913738),(75,53199119357155448965939336),(78,9298239983174732726318),(83,836884343148369394202361643092),(121,12416393279),(125,72542633271594239006277657),(126,1089992620221554834),(127,833262149740863630),(128,75264598406562216347639958),(134,534854176828936409132123234440),(150,121508115734677),(154,66801121396443998319747208),(191,282280554205729115229634494482),(192,194621209395299),(193,873790146729820294),(194,873792345753075846),(195,873796743799586950),(196,124804368777350),(197,14905419600110310195234),(198,873791246241448070),(199,873793445264703622),(200,873797843311214726),(207,107214464712872),(209,17115838850114959986196219847254360074),(211,968389382431228047),(213,10847144912192706764806),(218,100067437764751),(219,1103514964445528253),(220,7121267470701444841606),(221,55012618834602977764950150),(222,1058470171004715162),(227,833266547719987263),(233,4501492001575335845935),(237,36876185380734129878220847),(244,95669055742090),(245,1139536064346030234),(246,6715425585332478951487),(247,128654404575370),(248,128654538793098),(250,1427416492866818277542650877806159791527624770),(271,7600707138842989682720),(279,544997684566941737),(283,123616834470152191827386402),(285,1121502422705299616),(288,508955140632608785),(306,76169447907695388718850204),(310,100067639189650),(311,133053122248883),(312,133052988022930),(313,133605428011155),(316,1094493471136735379),(347,38690238458657854179418144),(352,7932933218243229982855),(369,74960522106096258303393944),(375,76169447907697038590328988),(381,563016481123033141),(385,819754099772031030),(387,4611978786491785805853),(396,128654538793103),(397,6604483851631446155306),(410,7969961822627082592394),(421,17614299417868618262716115117912145986),(427,14794739153262386675778),(435,15369437304),(443,128107467563142),(444,113263121064070),(445,119311374540934),(446,117661570228358),(447,1094493471136465043),(461,453138648223028085683309101073),(462,136354006221005),(469,1053955576194228362),(473,549497984988717133),(475,14094540954),(477,914325292021031050),(481,4787213223945863495938016134922379),(485,720662262109593742),(490,37783396492999085888364600),(491,797171222059499558),(492,87971467477131),(504,4353900032386247614511),(512,1139540460714762419),(514,194621209362531),(522,1089988771796639890),(525,1121529913046376658),(528,96217603424391),(533,977380085656101010),(540,531473140380385302),(543,8929048386074810925199),(545,36876480731324932969422895),(570,136354006220952),(571,869291496448458905),(578,972895730904776839),(589,1026942224498704541),(591,1085473625417711761),(593,9335079443521531822237),(606,128107534688406),(609,8855085722109666082848),(610,4353949574183454040102),(611,9150548901257127116862),(612,1982691),(616,103916064104594),(623,4353900032388126924879),(626,9335174031210683580598),(633,13282196222757367775272),(638,136355549880488),(639,131957033337000),(640,136355079848104),(641,7748326135675679866912),(643,3800452665383265624078),(644,52593586324488038295912480),(649,783712107270357025),(655,20771641895413477735266988153133924386),(657,106115489988765),(659,100616052621459),(662,869295345343209638),(665,8892375593004521857169),(667,1080994218401956012),(668,9298226494919463903404),(669,1135039063399170220),(680,14161174670),(686,1139544858761240749),(687,1067481768574460076),(692,16980197533),(706,11677450286),(707,13724936101522781667380),(708,13724936103172250435636),(716,9150688575525389566132),(717,1117027414004367540),(718,1135041812513849524),(719,1135043461982617780),(733,3914901233007434584730643936772176),(736,1427416492866919709398011996156749585058431042),(743,1135041812513890484),(774,508958440845598752),(777,35666521691353802938302489),(779,963870935705796694),(793,120960373383315),(794,100616656593031),(795,15089887040847405711394),(796,14315123789751604543522),(797,14794739135668052885538),(798,3186983),(799,120960171851915),(800,3285347),(801,118209782169742),(803,113809252540462),(804,3800308532600855978026),(805,14942313105852063088706),(806,80273610948710),(807,15052993570294320398402),(808,1121502422705299632),(810,1089951383434608754),(811,1080944184179867760),(813,13318999609771288756258),(814,38689795484596856347287584),(815,702641815480746012),(818,9335174027911947329752),(820,8855139778499468304443),(821,1116972981198831736),(824,125903880405126),(829,562985691509096496),(841,684627416971264024),(858,1053922586415644778),(863,544971292731129894),(873,1058470721566187730),(874,963870386017198219),(876,80273610948666),(878,8596714219736106721327),(879,1917155),(880,927821796849270862),(882,963869287847886934),(883,15235301551),(885,136355885244595),(887,136355885326525),(889,8412584596255769239727),(890,544997684231471129),(892,423386198426705945),(893,1135006073687965820),(897,7379494858986439647366),(898,38690238422644998065594385),(901,9039454100151123722290),(902,423386199232012313),(952,7453178230496327041056),(1006,133605160050886),(1007,1049403591276380198),(1008,864786795631353905),(1009,43985767317574),(1010,62127709175878),(1011,64878166204483),(1012,64878166204451),(1013,1026942225639678146),(1014,106115221553213),(1015,38688024583651682209234961),(1016,136349643227225),(1017,684613671397957721),(1018,134156727894231),(1019,1117024659184681049),(1020,8412692696941886718105),(1021,1080994218402029740),(1022,38690090871222504912330807),(1023,131951059845201),(1024,824256600021844102),(1025,4722915988551550877758),(1026,101716839293074),(1027,752166015937077346),(1028,55617340012309531570528354),(1029,129207381934287),(1030,100617260548153),(1031,1026940026280878283),(1032,8412670175645416308881),(1033,7785206107526658719831),(1034,101167352135703),(1035,508958440845156369),(1036,12886392895),(1037,14362288247),(1038,16644751479),(1039,131955220422673),(1040,136353804632183),(1041,16644489335),(1042,3947882487389555646478),(1043,11677474879),(1044,299615645129814349365647900704),(1045,824256598411174023),(1046,1135043461982617785),(1047,118211527385238),(1048,118211594494102),(1049,38690090871220856651710520),(1050,8929021365024385925136),(1051,101717040849042),(1052,139104596893867),(1053,76472675527300427052957836),(1054,1121523864993988761),(1055,1139547611231568050),(1056,851266649557827642),(1057,118208238657678),(1058,76471679362595747410477102),(1059,720660613042978870),(1060,963850593868234838),(1061,7895994673756424421462),(1062,819733752497750062),(1063,9150666003639706312752),(1064,55314591967526261657600136),(1065,4722659249834732945440),(1066,1085473625417785504),(1067,86322065752122),(1068,12885958714),(1069,1134987379708313724),(1070,864771402066083904),(1071,1135011022027235484),(1072,9298028309044847181980),(1073,2028448957264014187371642338213922),(1074,1139531664957218976),(1075,626464156480627902439551230050),(1076,139102114128026),(1077,139103590416540),(1078,8929034874177625145458),(1079,8412584591307564245127),(1080,564559297937638673671957897362),(1081,128655545426058),(1082,105558351282222),(1083,4722911480554212614192),(1084,1802435),(1085,6604632503404632440891),(1086,16980418780),(1087,819735405792378934),(1088,869295343665315976),(1089,1139516820342284448),(1090,9150548936445525671993),(1091,9335079443522337177794),(1092,1117010367546597430),(1093,113810192154763),(1094,68915929865480813025755282),(1095,4722929499351238279228),(1096,14315123807345938333762),(1097,16980418748),(1098,96218006110347),(1099,87971266240659),(1100,1139547611231617208),(1101,16309330098),(1103,118761685434515),(1104,864771402401169472),(1105,819735405792378943),(1106,100616052613262),(1107,7932924192900087103622),(1108,96217603424395),(1109,14430003350),(1110,1117025761380720704),(1111,1116998272918937664),(1112,1139547611231699122),(1113,14429716627),(1114,9298028305192797995054),(1115,1139547611231748312),(1116,16644571265),(1117,136351656714294),(1118,1139543209829310624),(1119,1139547609419415733),(1120,9335169527061367193780),(1121,85768752603197),(1122,1089956879381569597),(1123,96218006102151),(1124,864790096045736000),(1125,116560246309013),(1126,16644055142),(1127,16309330130),(1128,95668787273862),(1129,133055269232743),(1130,16644964481),(1131,16711983288),(1132,423388948413800480),(1133,4612231017210124427320),(1134,35666521691354353029660697),(1135,423388948413816864),(1136,38690090871222504845148185),(1137,36876480528639309231087642),(1138,86321998798998),(1139,1116998273120780461),(1140,10738671763),(1141,11677458487),(1142,106114617385095),(1143,8634067133876504379567),(1144,623994323982904503700201922619),(1145,819741454247182390),(1146,8412683687543608795336),(1147,36876591452328370553446455),(1148,10402971706),(1149,797171222059499534),(1150,4612235522460697215038),(1151,118209782177926),(1152,9298276039463032791218),(1153,1139544859902181549),(1154,3947882487389488463886),(1155,864787345521631296),(1156,12886327359),(1157,819751349247926335),(1158,752166015869927494),(1159,977373487780929670),(1160,824250002012553363),(1161,84122707042439),(1162,316950433453563861359129321528),(1163,6530723898583773806624),(1164,824250001677009043),(1165,4722789871817454780433),(1166,118209916624959),(1167,7785390786451891994688),(1168,623994624701735413707848360092),(1169,9298244486775031799964),(1170,1116988373153439787),(1171,7933045809333962743950),(1172,963875878675734592),(1173,98967590600762),(1174,963875881494454336),(1175,35667111987164711735386134),(1176,38690090871222504845139993),(1177,8634022078635421327498),(1178,3800308532600788828174),(1179,38690238463189493366611997),(1180,1099011912761753775),(1181,8929052894624253919378),(1182,113810192121991),(1183,139104597278893),(1184,38690090632502035633012768),(1185,35667111987164711735410735),(1186,7084382990303103352984),(1187,9335169510015111635099),(1188,396360202146021393),(1189,35667554709024130099240998),(1190,576522881690107921),(1192,968387179649851535),(1193,1139544862318485724),(1194,36876591447815424003498039),(1195,10738581643),(1196,1139536064882999490),(1197,9335079437474352136386),(1198,968389382498336903),(1199,614076294751009676923738579007),(1201,118208238665875),(1202,1117027414004408500),(1203,3800308532600855977998),(1204,35667554709024130099240982),(1206,1139531664621740211),(1207,5571448169104933314598),(1208,6715321993193522774070),(1210,139104060407989),(1212,1080930434915172377),(1213,7785075503138874343474),(1214,9150548919396652752951),(1215,1103514963975757970),(1216,1117024659184238648),(1217,508957341333585937),(1219,1597594),(1221,129206710821018),(1222,85221413273658),(1223,1080959577744744497),(1224,38690090871215907775381529),(1228,129205501804608),(1229,14429610126),(1232,316949224417054773988259455001),(1233,864795044317855900),(1235,133605092835482),(1236,4722929494952654798896),(1237,118211594215559),(1238,8412710712439907877058),(1239,936862535503896711),(1240,9150449853405299318936),(1241,1121515066820534441),(1242,72542670448848202592682128),(1243,824254400059039878),(1244,106115020226720),(1245,869294795654430866),(1246,16617155289764583561958767352223170594),(1247,4722911480553876873264),(1249,87971266175115),(1250,1094503915960090771),(1251,106115221528736),(1253,139104060383445),(1254,1121523865061171369),(1255,544999334170386520),(1256,1139547611231781084),(1258,508958440845213713),(1262,16913006721),(1263,4722875441310490427409),(1264,133605160050838),(1265,139103993176218),(1266,133605831123098),(1267,508963388580814922),(1269,553978492321464352),(1270,553993337540182041),(1271,136905573990569),(1272,8855405545307201470523),(1273,553991138517336086),(1274,995365892702011424),(1275,7748542308457793650720),(1276,1121529913046393045),(1277,828762948898046099),(1278,4722915988552356184126),(1279,563017031550222398),(1280,8634067133876638679234),(1281,116010759078035),(1282,4464404833902378024992),(1283,4501537040869876047934),(1284,76171514204269013099806900),(1285,869298094524833945),(1287,4722929468561154244640),(1288,70427603630808318149271692),(1289,1139544311153000629),(1290,84122707042446),(1291,576522881958993993),(1292,10738704526),(1293,62129655578703),(1295,693638465322098827),(1296,5571448186699267104838),(1297,423381800648318990),(1298,9335174029560946294997),(1299,4722789869618431860768),(1300,4722911470107777826841),(1301,97318457368710),(1302,1139516820946157725),(1303,35667112131297494145032214),(1304,4722929484506018873373),(1305,6752310067379282534534),(1306,576509136184401952),(1307,4722929497700561305659),(1308,1139516820946133145),(1309,113809789468811),(1310,4722659250934311747609),(1312,1121530463808585897),(1314,118761685926023),(1315,1049444827861950624),(1316,1085473625686343849),(1317,7969961829224957935810),(1318,576522881958797360),(1319,129207381934285),(1320,299615645129809845766020530208),(1321,1121523863249158325),(1322,828762948696916136),(1324,725131222959390783),(1325,35667112131297494145056847),(1326,531473140380483654),(1327,950360688727310483),(1328,1121529913046130869),(1329,995365892702011472),(1330,1089972277175812262),(1331,76473745663674070997852354),(1333,4722915978655341985847),(1334,1116992773280178230),(1335,113810192122001),(1336,76171477315282266889027794),(1337,76473745663678469782438082),(1338,1080992018976014503),(1339,75264487735105522429788327),(1340,1089992070465749194),(1341,10738647179),(1342,4722929494952453472333),(1343,129207851778258),(1344,1121498023718281262),(1346,1121530462130938039),(1347,4722915973707069898807),(1348,133605831123122),(1349,38690090632502035968426009),(1350,819740897712545809),(1352,869289846577012881),(1353,810743601982406702),(1354,133603012305043),(1355,100615380738099),(1356,4722897966455855759419),(1357,4464621024274798551057),(1358,576508586428203033),(1359,828762948696940713),(1360,36876591452328371157786706),(1361,106113609998385),(1362,100063947743286),(1363,113809990828177),(1366,87970997739655),(1367,4612231017211802476632),(1368,1139544862318100653),(1369,38689795484596856615723040),(1370,4722897970854774947902),(1372,6825871803763126566944),(1373,4722897970853902270523),(1374,38690238463189494776291388),(1375,100616052523143),(1376,8929048386074810925190),(1377,9335151511563212128460),(1378,76473745632148872733720770),(1379,9335169527061367455956),(1380,869298094457725081),(1381,118211594076231),(1382,968389378673074311),(1383,1139544311555858642),(1384,423388948413816861),(1385,3468402265406927274001),(1386,118761685926041),(1387,626472924476876542456607867074),(1388,1139516820409286813),(1389,133605831155925),(1390,1139544311555612853),(1391,1139544311555875029),(1392,725149915059781712),(1393,423389497565749318),(1394,9335169527061367455955),(1395,103915527168138),(1396,1094492920508293259),(1397,1094493471136735385),(1398,129207381475467),(1399,828762947153215635),(1401,1085495067505197165),(1402,4722875441310490812448),(1403,1139544860908757171),(1404,453139857112021750214811942944),(1405,544997684231462937),(1406,316950433490470847659435851833),(1407,11693407061300033432589942695273096705749320957986),(1408,599233709292102788172415074498),(1409,4722929484505482002461),(1410,9187505488733838868674),(1411,4722875441310759247904),(1412,1139544862318362829),(1413,1089971726278901906),(1414,95669055742107),(1415,9187505488733100589209),(1416,1121502421899804825),(1417,131957033337009),(1418,1121523865061171353),(1419,14765605011),(1420,1139547610493149365),(1421,1139544861915447469),(1423,4501528034771005661266),(1424,1135041812513849533),(1425,1139539913106366621),(1426,1121523865061089449),(1429,134705946730703),(1430,869287647553724561),(1431,133605830836371),(1432,4722875441310758838289),(1433,14765670557),(1434,70427898954381374384562370),(1435,8412625134700467560602),(1436,9334921799940642766894),(1437,8412656660997773738138),(1438,869298094323531929),(1439,869294244623523993),(1440,869295895300276381),(1441,549504032034005054),(1442,7121294492848293650486),(1443,106115221553297),(1445,7121276478450052571190),(1449,4501487493026295537711),(1452,941365585442832528),(1454,873796744135131270),(1455,1094498968359321746),(1457,75262458390573988053221520),(1459,968389382498336911),(1461,968389382431228038),(1462,968387179649851526),(1463,968391031765778567),(1464,133605831139506),(1465,1094498968694866066),(1469,38690238422629056958955537),(1471,113811735707783),(1474,9334899265998446346380)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400066,get4 s2400066 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400066 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e40fec54716d5 0x10f6070800502a6 0x4418183250e85 0x10f40458950913b) (w 0x2522015c02b01c2 0x103c21ec447089a 0x21340708155129f 0x55c21e4951864a)) (q (w 0x25c405c86b902af 0x213433a8951029a 0x1407081bb00fe 0x23c221ec325041a) (w 0xcdc2e68b051206 0x54c0a8844902da 0x9401485410a8a 0xac21e890b0376))) (q (q (w 0x3cc34b87210e52 0xb641928303047e 0x88448e881905a6 0x113440b48f18056) (w 0x186c2a087490892 0xa433b80f30d32 0xb640b982210376 0x247440c833b0056)) (q (w 0x8840dd802511e2 0x206419d802b05b2 0x253c39e4903923a 0x240c045890b028a) (w 0x20640aa81730cee 0x55a481c91d11e2 0xc340a686bb0172 0x1cf433b80e1113a)))) (q (q (q (w 0x22c03f890b0686 0x6ea0abc819036a 0x7b4451823f03c6 0x55c0a880e1004a) (w 0xac47886991206 0x206416982d901e6 0xc9c38d402b923a 0x247401588eb1502)) (q (w 0x55e23088168057 0x150439586f50e5d 0xac39983270dfa 0x247419280f30d2e) (w 0x196420241b58556 0x4544b144058c6e 0x23c62088b6a9147 0x1a64155854112f1))) (q (q (w 0x23ac015874d01e6 0xae48e81b50e36 0x21c03f80830029 0x122c1db83aa836b) (w 0x1086073842091d7 0xaa2481c0e9114d 0x1ec453494f8366 0x54a4a8c0e900ea)) (q (w 0x258e5ae8961811a 0x236a4b5c4971451 0x14f436f48db88c2 0x25ce2c585fe92e3) (w 0x23624bbc06f079d 0x14f429d48d98c36 0x14402781bd0a32 0x14ee3078552837b))))) (q (q (q (q (w 0xbc085842b0205 0xf0429b442b81a6 0x25e60e781028783 0x23aa4c2c243033d) (w 0x264e0a68989816a 0x264a4cac0c90871 0xb641a249938016 0x267625f850a932f)) (q (w 0x147430a860f0bdd 0x17fc1e08600933f 0x25aa4d2c2870783 0x29d24e0c61b0c1e) (w 0x27262e985d50722 0x1674214836114ed 0xec44de49d39392 0x15340f981c104ea))) (q (q (w 0x18842a785ef0bda 0xea408e84888383 0xff41af83fe8a9b 0xffe1b283fa87fb) (w 0x13224dec23310ed 0xc6c2b9456d8ada 0x14042b0431b8b16 0x275e3188a3c8a03)) (q (w 0x27b24ecc5250bfd 0xfdc1b549db82ca 0x2836246860293d3 0x1f6a50ec6211579) (w 0x181a51ec6230c52 0xa82303c4a3062a 0x14fc27f4a3f8592 0x295e07981069487)))) (q (q (q (w 0x29a63a684570d31 0xa2c0e881ff0605 0x17542eb8341068a 0x113422a87250056) (w 0x9244a6872e94ef 0x25360b98675044e 0x1cb432984c1014d 0x1cc41d6854506ae)) (q (w 0x28942c5872b06d6 0xc0c18e84f709f6 0x1c8439486190c2a 0xc9c37e87270e3e) (w 0x175414585d70af2 0x29e19287250056 0x89400180290669 0x7e421e890b0376))) (q (q (w 0x253419f80a70326 0x1c9401585d709ce 0x5b422a845f08b6 0x1c74307844d14ee) (w 0xc9c37e8721063e 0x118439940a7864a 0x29e1928697014e 0x54415382190689)) (q (w 0x19aa0ddc0e9123a 0x175a19ac69308ae 0x47c29343ad8592 0x116e0c18094887b) (w 0x21bc0cf800d0022 0xd041a2828b03fe 0x117e16488d70baa 0x1ac2329c45306cd)))))) (q (q (q (q (q (w 0x1e9238fc45308aa 0x118435147278376 0x1c7c39381bb129b 0x117e053844d08be) (w 0x90c393c2c50689 0x117e053845f14ef 0x2442541c4550ead 0x247c223491181be)) (q (w 0x117c34d8a8301d2 0x117e053831f089a 0x15bc48fc0bb04e1 0x150427f456f8502) (w 0x4840c14a8f871a 0x2a0c34d4aa9823e 0x4843214a83863e 0x2ec0d98907114e))) (q (q (w 0x247422382a3054e 0xc7c2268a8301d2 0x25343d24a83814e 0x11543c4494d8e3e) (w 0xa041504aab8d42 0x111c2b782a2956f 0x2bc64538848957b 0xa9c01582c90f49)) (q (w 0x47c0908af10366 0x2c7623084550282 0xac164871f0d45 0x48434981b3054e) (w 0x1c7e58e8141023e 0x2c760d682430449 0x2a0c22f871f014d 0x2c9e10d833e8e3f)))) (q (q (q (w 0x60a594cb350889 0x111c1538083081e 0x247445586430842 0x1154355491d81d2) (w 0x2d2622a86ae966b 0x2aac35489e70d59 0x207c5814b4d88aa 0x2d34361867f0f4e)) (q (w 0xc3c10280590732 0x37c1458183001a 0x8844c38153067e 0x151c2a082230436) (w 0x186c30781ad0366 0x2a140b9816d02aa 0x1c7c48e894d11ae 0x2a0c22f844d014e))) (q (q (w 0x162c2c684a68443 0x15bc1388487076e 0xa9c15080df0502 0x2534542816d0442) (w 0x2a0c22f871f123a 0x2534164844d014e 0x2a0c053844d123a 0x1b7c2bb42218e3e)) (q (w 0x8fc187833e88bf 0x2a140748abc8e3f 0x115438b87091502 0x884484869508c2) (w 0x29e193844d014e 0x7fc14481cf1525 0x295c0858341068a 0x242437e817101aa))))) (q (q (q (q (w 0xe2110c0f3089a 0x20c03f818306b2 0x295c0858151015a 0x1e43ab491d81e6) (w 0xe242eb876508a6 0x6cc01c835f072a 0x1d6c22682a7035a 0x1d92540c0d50ea6)) (q (w 0x10c456a85d5125a 0x2a0408488cb084a 0xa8c226816f02d2 0x6b40d9891d01aa) (w 0x206406a82a70546 0x21c2212c0f3089a 0x2b40cf86e50ca6 0x6ec52b82a304fe))) (q (q (w 0x8fc121844d01aa 0x2b60798171068a 0xa2c52b85d514d9 0x113405683030512) (w 0xd1411f82430682 0x88421280f302e2 0x29c1928327063e 0x11c1e28066814f)) (q (w 0x11e09d813f0c06 0x1a14033c9d50f91 0x6ee1b78438815b 0x88622685d71299) (w 0xda426a84730ba1 0x121a1e2c36309b2 0xf943914425891a 0x18b42a944318e5e)))) (q (q (q (w 0x92c12883028ca7 0x247608c8b849197 0x24b617b815f0661 0x295e06780d310fd) (w 0x157a373c3550dcd 0x10b40db455f8406 0xeee02583ba836f 0x29d229cc4d70a71)) (q (w 0x3a430b4a6d89aa 0x29d61638b4a8c2f 0x2cb2540c175167d 0x35452b4a8382f2) (w 0x283e3128a0e94af 0x26a2299c3f50a65 0x4444649a98c42 0x223e30f888e911b))) (q (q (w 0x253a489c0d31225 0x22740f6494f81d6 0x27601e809c83db 0x2c1a15bc61f056d) (w 0x17940e9489d8c5a 0x26f631389bc83a7 0x29c2500c8791401 0x12a437c4a71919e)) (q (w 0x28961b48a248df3 0x2dea55ec35315ad 0x261c59d4ad78c5e 0x7ae1b481ea960f) (w 0x181a4e4c8d71391 0x16cc49846078336 0x10ae0ca842a9263 0x23ba4c9c11f1325))))))) (q (q (q (q (q (q (w 0x187c4fe48ef8a8a 0x2cb6316861c93fb 0x147a545c6291515 0xc8c108451f899e) (w 0x68e0be81a29677 0x10d20dec04d0379 0x18a425d4b3f895a 0x2c0643c8b009697)) (q (w 0x16ea5a6c3230cb9 0x178443345bb8c4e 0x22360cf888c90cf 0x1c3250bc62d142d) (w 0x12ac44e470d8952 0x1836255860c913b 0x27f2215c0050855 0x12ac59649fd8bb6))) (q (q (w 0x2d3e3118b02965b 0x2d32545c1651515 0x189c0fa4b4d8c5e 0xdbc1f3897683eb) (w 0x167c2b944a98952 0x7c56649779512 0x2d460d98b0a959b 0x2966053861b14b1)) (q (w 0xc9430d85070e55 0x8741a2802b0e4a 0xc9c37e806d109a 0x213640c8a59064a) (w 0x1ae2439c8730449 0x2a325aac15b1432 0x91c1218675168a 0x1a5c07983450682)))) (q (q (q (w 0x296442684bb16aa 0x2064053861b0c1e 0x206619283270dfa 0x1cba426c02502a1) (w 0x151c391854107ca 0x206419283270dfa 0x28441f38672864b 0x1c1c10282070ac2)) (q (w 0xb142a0853f1526 0xd141a189b901e6 0x20661f08325064e 0x14fc33983e70e0d) (w 0xc2c19f4a118a82 0x5cc5084b55857e 0xcfa40cc819064e 0x4c42e4a11857e))) (q (q (w 0x37c4fd4b57801e 0x2d6e2a0890893f7 0x183c25948199032 0x24cc0a94b618c36) (w 0x1b0c5a787a69267 0xb1415f8a9296cb 0x2dd605b827096d3 0x12ea52cc81914b1)) (q (w 0x183c1a280f30a26 0x2d6c40c80a70c36 0x2da2289ca59064e 0x5b41a28343061a) (w 0xc9419385410a26 0x29c25d451396b6 0x1446848198c1e 0xdbc59f4a5984e2))))) (q (q (q (q (w 0x1e5c1b787c6967f 0x2de600f82a696ef 0x15da5bdc1150a4d 0xa045ba4b7d8172) (w 0x10e25bac1530546 0x5141534b81818e 0x2e0e19282c90446 0x2e0c38981730a11)) (q (w 0x55405383270c36 0x37c4bf84868a13 0x2dd40db80e90282 0x1a1a4bfc3250592) (w 0x183c25d821f103e 0x2e0e053821f8c36 0x162c04e8547043d 0x554053832712fe))) (q (q (w 0x11ca10fc1730a12 0x6540748a6515b6 0x1b9c4e484ff054e 0x19ca284c5d30722) (w 0x1c4c34ac695102e 0x5cc10f8a850a12 0x29c193861b02e2 0x19441a283250592)) (q (w 0x87e19285130592 0x6cc0a98b571551 0x2dc49945098446 0x25fe4e482a69267) (w 0x241c04180bb1265 0x2e161f28a349267 0xaa4499815102aa 0x1d8419280a70c1e)))) (q (q (q (w 0x151419388750a26 0x142418f821f1212 0xc7c10f8909064a 0x3a451787568a13) (w 0x21d43ae8509018e 0xc9c30d8619043e 0x87e192831f014e 0x39404a81c712bd)) (q (w 0x47c42e80090366 0x2424192831f0242 0x186c30c8a20838f 0x21d43ae836f014e) (w 0xaa2284c31f064e 0x14240a982231266 0x24242a28325038e 0x71c0a94933863e))) (q (q (w 0xac07482a70446 0x242419289330eae 0x56c35e41c7863e 0x257e10f81c69267) (w 0x19ac32b88330c99 0x55405389489443 0x29ec0438656970f 0x14c1124b8982a2)) (q (w 0x28ba5c5c083029e 0x1934517c61b0c32 0x31c07286170dc2 0x15c25c6c325014e) (w 0xd4c1ae830f105a 0x21c3388187111a 0x2e341548b0b02a2 0x26e448882c51716)))))) (q (q (q (q (q (w 0x87c19283450686 0x87e373854712be 0x5542a385131705 0x87e4af821f02e6) (w 0x1f6a4fdc9fb0021 0x149a5c1c7c709d2 0xf62577c0df15de 0xd144af4b8b8106)) (q (w 0xa6c1118150971b 0x87e192821f171a 0xfbc111c5470cf9 0x87c4af817307ca) (w 0x1a1c2a3881e971b 0x257c0b98513171a 0x55440c4b8d843e 0x87e5c6861b043e))) (q (q (w 0x46440cc0d50299 0x144c04e895e971b 0x2e3e10f83270bce 0xd141a1830f16d1) (w 0x5c40b986949723 0x186c5c787191722 0x1c4c4af8325014e 0x87e193821f0a26)) (q (w 0x13ca289c16d1459 0x29c5b044f38cb6 0x2ce45b483408cb7 0x2740b982510496) (w 0x152c1f786730d2b 0x7141cd82a692bf 0x29c30d8b6904b6 0x87c18f87010a96)))) (q (q (q (w 0xe6e1938673064a 0x7fc1018a0d0139 0x257c32d86950736 0xc7c380821f064a) (w 0x26a21cdc54b064e 0x714532465b844e 0x257e0b68b408d2b 0xe6e193839b0e25)) (q (w 0xd04506c27d05dd 0x94c549895f108a 0xc9410f824d16d2 0x2116193831f0e02) (w 0xa0415180e50371 0x2a4c5b485590bfe 0xce4192824d04a6 0xc7c3808845043e))) (q (q (w 0x28c438c41b9864e 0x29c30d860f0372 0x2a4c4af86b702ba 0xc941268b6904a6) (w 0xc7c38082570ce6 0x14ea0dcc327043e 0xe6a193c21f044e 0x6cc0c141b98372)) (q (w 0x151c3aa4339812a 0x88a1cdc31f0372 0xfbc1f2839b048e 0x1f5a111c1b9043e) (w 0x18021cdc7c309d2 0x88c193453b862e 0x34008864c864f 0x19ce121823f10de))))) (q (q (q (q (w 0x1ade3d5875d057e 0x1c00680110cd5 0xafc16487018f76 0x1d9a422c1cd047e) (w 0x15144b9875f1352 0x21740d980e51616 0x7fc1118227064a 0xc7c0dc821f0406)) (q (w 0x1d5c2848152945b 0x48418f802b0a13 0x23240dc8907145a 0xc7c0e683250586) (w 0x24640a94a2d843e 0x246606f821d0436 0xc7c4228765145a 0x28b60dc821f064a))) (q (q (w 0x86455480df02a5 0x8665ab80950306 0x86400280090671 0x48432185088433) (w 0xc7c0dc8083064a 0x87c192831f0432 0x1a0a10cca2d0372 0x1426053861b13aa)) (q (w 0x20c0908ae1029d 0x6e4053861b0c1e 0x2433540a78446 0x88e3dd89fb0672) (w 0x23ac1a08141054d 0x151c379821b0a8a 0x235c4fd833906a6 0x28b419280a70446)))) (q (q (q (w 0x6e410c8243047e 0x185c45540a7843e 0x71a10cc0091092 0x14220e3c0a70b6a) (w 0x1eac379834102aa 0x91c192831f0d6e 0x13a410f81b9038e 0xa8a053c0a7064e)) (q (w 0x2e1c1a041c78056 0x39432b800d057e 0x87410b8b1d1232 0x1ecc37985470f22) (w 0x91c343823f064a 0x29c10f831f0ec2 0xa9a10bc1b90a82 0x1d8410b8b890676))) (q (q (w 0xc7c2a0821b1232 0x29c0dc821f064a 0x6e62508600814f 0xea10bc423088d) (w 0x2564300421f872a 0xc7e06e82a28447 0xc9629885991561 0x82a193c3e91351)) (q (w 0x13a4262406580ca 0x3400881888677 0x60a262c4d3000e 0x14260cf800d0022) (w 0xcfa2cec4230b39 0x291235bc2d90486 0x125c44e46f3881a 0x27ee2bc87f49233)))))))) (q (q (q (q (q (q (q (w 0x28b630d860f1661 0x1462570c1b1053d 0x6644d24b1d8992 0x26462748990934b) (w 0x112c45583851359 0x103456649ad888e 0x23043fd859a959b 0x845bc47fb8782)) (q (w 0xe341c585d68043 0x2ce628d854e9663 0x23024cfc57b133d 0xa8a3fdc7fb0406) (w 0x100c21248c181c6 0x2d5e50483ac9683 0x23725b0c453096d 0x29c34c48dd856a))) (q (q (w 0x37c072869296f3 0x2bfe30f8afe970f 0x1a9c00680110d25 0x1ad2353c6a7000e) (w 0x1ebc008800d000e 0x4400381848f5f 0xb142628976830b 0x1c3704b898592)) (q (w 0x2e3e3c58011001a 0x2e463c681a50e45 0x1bfa5c9c0a705d9 0x2e5e0218b95814e) (w 0x74a5ccc0a71049 0x2b4c00a4b9b8982 0x440068007171e 0x5542cb844d007a)))) (q (q (q (w 0xd042e985d7091a 0x14fc2ac860306ce 0xcfc12b824d0ab6 0x1eba524c5b51492) (w 0x150429e8a9303b6 0xbc413085e3014e 0x2234458886d1256 0x16d41b38011098a)) (q (w 0x2b4e524830b061e 0x60c56982a10605 0x344468011000e 0xc3c0cf85b506ce) (w 0x174a569ca490616 0x65c5834b9d8b16 0x2e862f282ec973f 0x2e8e2d485e11541))) (q (q (w 0x1c6a5d2cba10e96 0x1d125d3c0a70652 0x100c5d08ba7174a 0x1d125d0cba70906) (w 0x2e840f0874b1746 0x238a5d0c4830806 0x1d1c39688e38bc6 0x2dd45d38ba10f96)) (q (w 0x2e7c08781410286 0x15045988b59172e 0x15e42fc85f70ac2 0x14f4178853f0ba6) (w 0x2e741298a49132e 0x50e01e8ad309ee 0x158459883f506d5 0x65c52485f70b2a))))) (q (q (q (q (w 0x2e7e56984f704a6 0x2802520ca4115a5 0x2e7c1a9835b0a7e 0x14f40a18a410bf2) (w 0x150454941439492 0xb6416985311483 0x2e6c4954a498286 0x22c432a8a490c9a)) (q (w 0x223400880070f5e 0x149429884c5001a 0xb6416984d70a36 0x6944a54a498286) (w 0x24ac549c3290b62 0x61c32688b110da 0x131416483030556 0x50c16982d9033e))) (q (q (w 0x22c4549886c95a7 0xc0c1558b9f906e 0xb4c16c84c50592 0x1c3d587430286) (w 0x50c16c82d315a6 0x1eac5cf892a95a7 0xc0c1558ad3001a 0xb4c16c84c50592)) (q (w 0x1fd43db4ad38286 0xb2418182ab1526 0xda423987ab098a 0xb6c1b184d50ba2) (w 0x2b4c00884d91256 0x29040a182d305b2 0x13560a182d905a6 0xf4520c541172d)))) (q (q (q (w 0x1960f8806495a7 0x2e7e2f185e10e8d 0x24bc3a289690f85 0x25a62d887c2925f) (w 0x24be4978ba18b5a 0x1cc439585e3163d 0x100c497871b0e5a 0x24be0a9848b018e)) (q (w 0x2c7e5d380450096 0x82c18c8057125d 0x4845d3820d163e 0x8340b9816d00ca) (w 0x9341a18561077a 0x17fc2bc85cb0a7a 0x25cc0a182c90556 0x2b4c52484d5061e))) (q (q (w 0x6942d884e28287 0x9842d682908633 0xc3c0a18602925f 0x18720a1ca4909aa) (w 0x57400a44d58c52 0x56c3364a498cbe 0x16b44a54b1f82ba 0x3400a494b814e)) (q (w 0x44003864c9747 0xd025d2c7ab001a 0x444364ba98616 0x2eae01e861c90db) (w 0x10341db89ad090d 0xe1c1c887dc975b 0xe0c1c587dc975f 0x2ece0b983429763)))))) (q (q (q (q (q (w 0xcb2175c0a705d5 0x23725dac2f10466 0x7c0a64bb7834a 0x27742cb88b89773) (w 0x1e9c0dc86c29777 0x16b42d987a28373 0x13c02283c2977b 0xf0e28e81d2809f)) (q (w 0xd541a9835d14e1 0x14642a28b0c94e3 0x2efe053873c961b 0x26c25e0c24b0685) (w 0x123c32549b18332 0x192e25885f0891f 0x2f0e0a781171091 0x153a1f5c3eb14f9))) (q (q (w 0x117451344db89b6 0x123e249848e944f 0x6aa249c0d9054d 0x5e1078211002e) (w 0x6ae15982ad0c6d 0x5a108c115112d 0xcb200bc6390c7a 0x1fc0a742ad85e2)) (q (w 0x9ac52f85768567 0x225e48988488c7b 0x270a53ecafd096d 0x29f41974afd822e) (w 0x16e62dc832e94fb 0x16e62dc86110be1 0xcba2f8c0a7146d 0xbe43128bc5814e)))) (q (q (q (w 0x2f1e2a2879e8c4b 0x1e725e4c0a70c39 0x29c5d54bcb8b62 0x1e825e7c5df179b) (w 0x33c1e54bd18a82 0x2f5618686e497a7 0x1e820c5c48f0315 0x1e742a085b111fa)) (q (w 0x23f61848bd4891f 0x2f562c782d30ba9 0x123a5ebc2ff05d5 0x177c39280a7007a) (w 0x2b5c3d0448f8e7e 0x2dc0a64bd98a82 0xc543724bdb8166 0x6c4874bdd8626))) (q (q (w 0xa0c14481070206 0x2f862f284d497bf 0x24b25e8c62f17a1 0x10642c4492d8c62) (w 0x16262f18bc88833 0x24e24d1c2071345 0x33c4254be38b16 0x2f0a425c14d029e)) (q (w 0x21225f2cbd3118e 0x2f944258083022a 0x2f32425c169118e 0x29c4714be58bc6) (w 0x2f9e2f2879e91c7 0x268e5f189a313a1 0x2a625f1c58b0c01 0x15143ce879f0b62))))) (q (q (q (q (w 0x1cfc39280a7007a 0x180254cc75717a2 0x17945e44bd1850e 0x15145f0879e97d3) (w 0xf43d28821014e 0x5c423b4be18e7e 0x2fae2f187a288ef 0x2f1a5f6c62d1799)) (q (w 0x50c3d08bed0bca 0x123c3d38be10e7e 0x123e3928bcb1532 0x25ca54cc30f0dc9) (w 0x178c3cf87a30a56 0x29c5354bc78bca 0x2f861198a0e94d7 0x8cc5f6c53d0f41))) (q (q (w 0xa3e053828e97df 0x9845f8c0a705d1 0x1e9c31185f097e7 0x1c945e5873f007a) (w 0x2ef65de861c8be3 0x1a8a5e5c18109c1 0xa4c42482b501a6 0x53c06380b10242)) (q (w 0x18c45e44bf582a2 0xcb25fcc5b117ef 0x17943cf863117de 0xf4053888517f2) (w 0x2f32442c7250eae 0x2fe639285b10c62 0x11bc587852914e5 0xaac15788990d46)))) (q (q (q (w 0x1e7c3d18bef065a 0x22145fc85e50bc6 0x1cfc053876f0f36 0x17c424787090e4a) (w 0x1cfa196c7570c62 0x15aa442c03d1792 0x1e7220cc5670832 0x20845fb432d865a)) (q (w 0x2fbe39f803d0eae 0x14943d089bd0f39 0x1e7c25086030a36 0x1c243d28bef0bca) (w 0x1b0c17885f1091e 0x1d5c39f832d05ee 0x2fbe2508be2937b 0x18c401e80a7177a))) (q (q (w 0x2ef617b86c305e2 0x178c0dc858b0f45 0xbc417b89bd177a 0x1c9439f8757065a) (w 0x2a620dcc5f10bce 0x2084442432d8616 0x2fb2442c7a50c52 0x13a45f6422b8456)) (q (w 0x19043318586937b 0x170c2e3818108b2 0x1e942f3862909c2 0x2fd20c0c25f034a) (w 0x29c10a806d12fa 0xb9c0c081a50f4a 0x17942f1879f137a 0x123c38485f11042))))))) (q (q (q (q (q (q (w 0x60639287a50e7e 0x1c940d28821051d 0x60439f848f0e12 0x19645e54181910a) (w 0x83c11581ab8356 0x1e7c05386e30f32 0x7740d5422b834a 0x6944de81810456)) (q (w 0x1c2439286e30f32 0x1e7c41087a5091e 0x1cfc44285e30bca 0x29ac39241818f3a) (w 0x1e740a187a10c5a 0x1cfc2f8803d0372 0x2f1c37241ab8302 0x77616982d9065a))) (q (q (w 0x6940ee87df1739 0x1e8c27284bf0f3a 0x18442f285e30f3e 0x1c9439f81810356) (w 0x6e42f8848f0e12 0x6ae05d826c8303 0xc1a0dcc2f111c5 0x1a8c42586c302be)) (q (w 0x1cfc17c80a71516 0x45457841dd8f4a 0x35442386c3022e 0x1a8c0aa815f1226) (w 0x8c4545832f0cfe 0x18c414680a70cf6 0x1e940c0873f05f2 0x21220eec1dd0e12)))) (q (q (q (w 0x8ae0a48a1f00f6 0x211a0eec1dd0f4d 0x125c361811902d2 0x1ec0268af084bf) (w 0x59c42381510cfe 0x29c12f8a7d02aa 0x177c318803d051a 0x60406a873f05f2)) (q (w 0xaac3d38181152a 0x1e940ee82bb0d46 0x1e8c12f888e851f 0x77415d86a3051e) (w 0xbe40c0828d0f4a 0x1b920eec73f0f4e 0x27a212fc2c3059a 0x2940bf428f87ea))) (q (q (w 0xcbc05382ed05d2 0x784507822d0452 0x150429e87090f3e 0x18c414680a70f32) (w 0x1cfc3d382f90bbe 0x225a052c1810ac6 0x35454a822b022e 0x1b0c351867f059e)) (q (w 0x5540af816502ce 0x2960c081dd014a 0xce20bfcbe10e11 0x2dec155814f022e) (w 0x1fc5b2832f02d6 0x2f643c4867f07ca 0xf4053876f0a8e 0x1cfc3d382f90c62))))) (q (q (q (q (w 0x5fc05287a10302 0x2943d0873f0f4e 0xa8c43d822a814b 0x19fc16780d5152a) (w 0x5540b281670d46 0xbe42ef80a7014a 0x6040ee873f0f4e 0x5fe4698bc8814b)) (q (w 0x77605388d31685 0x1cfc01e879d0bbe 0x2963ab80a50f4e 0x8a631888530e7d) (w 0x8ae14382830bfd 0x2122173c5a10f45 0x29c26340d181a2 0x2e741c88b1285d3))) (q (q (w 0xe4425142ed9132 0xc1e44c8b9d17c6 0x165c27f83910ba9 0x9f41e0448f9632) (w 0x180a2c3c1990b2e 0x234c55d45c393ea 0x199c20c45f18f46 0x1040d1863704c6)) (q (w 0x1434412820f037e 0x1e8c46984c10666 0x29c37187990eda 0x1b0c5f781e10bca) (w 0x214c17a82f705e6 0x8cc2da85e70f3a 0xf02020c79f0f42 0x13442441a38b2e)))) (q (q (q (w 0x2dec42381511226 0x1e92131c0d5051a 0x1c2411980a71052 0x14f43d083e50a8a) (w 0x17c2286c5430f12 0x1b0c19982ab060e 0x143411482f105ee 0x1c243d0879d0466)) (q (w 0x1dbc3cd85450a7a 0x8a6318873f014e 0x1cfc2f2863105d1 0x14361198a50860f) (w 0xf411483070f3d 0x286c28d8a72860f 0x22645ce84e70722 0xc4c16681ad14ca))) (q (q (w 0x6043b7879b17ba 0x17945fb45f18f42 0xf4114873f0f3e 0x2272320c0a50eae) (w 0x234c4d18659891a 0x1e743b785f10c82 0x29418385470f12 0x17c62a087a10eae)) (q (w 0x1e7439f85e503b9 0x77432c8be283bb 0x151c3d087890be2 0xf4114879f0a82) (w 0x7763ab80a5060e 0x5fc17880a70635 0x1794318879d0dbe 0x77438481e1060e)))))) (q (q (q (q (q (w 0x294114879f0e7e 0x2e7218dc757007a 0x25cc558855504be 0x1e74020817f0b16) (w 0x1e7c39f85e50302 0xc1c0ee87090636 0x1d5c318803d0452 0x98c33f4041814a)) (q (w 0x5940b386c30d46 0x604020815502be 0xa0c15040418eae 0x16dc2a740a584fa) (w 0x7761358b2e82ff 0x2992114c1ad14c9 0x2cea12fc2130342 0x4640a6426380de))) (q (q (w 0x6545ef829e860f 0x2f04372431b84fa 0x10415f82c511fa 0x94447e45f18302) (w 0x1042f88341068a 0xb241248a548be3 0x1b941968bc08c83 0x60402082bf058a)) (q (w 0xd14128832c8cb3 0xcb602086590682 0x19662d285ab0fad 0x1f2a331c2311281) (w 0x175a333c5dd0bb6 0x1a1a33dc36b09f6 0x1b8e40f867d07ca 0x1caa384c4971459)))) (q (q (q (w 0x11ca3b6c5b30b5e 0x17542e984270722 0x1c8c306872e8edf 0x1f7e30687548f33) (w 0x6160cf800d0309 0x175240fc4d70bfd 0x2232412c59705aa 0x1eda425c24f04aa)) (q (w 0x17843c9487b919e 0x1edc43648858f1e 0x225e1198a4c90db 0x113447ec6e30975) (w 0x8c611882629283 0x1c00681830541 0x1254248864e84c7 0x124631887568543))) (q (q (w 0xfc224ac4bf0db9 0x97417543f186de 0x25f651886ba8dbb 0x4f232ec6310cb9) (w 0x445d149a380be 0xbc410549bd800e 0x1f542ef874893d3 0x29362f18792945b)) (q (w 0x1d224d1c3151345 0x98a51bc7d5146e 0xc4c09d4263911a 0x72415340c18182) (w 0x249649287cc8393 0x1afa528c5a10f25 0xc8c30e46bf834a 0x57c0b3866e94d7))))) (q (q (q (q (w 0x196417387a494fb 0xac422985c685cf 0x1ec0a446598c62 0x2a6632b814981a6) (w 0x1db43ce85b10e49 0x1c008865e8e4b 0xc4c495476d801a 0x16ac3e14313862a)) (q (w 0x287a469c8d30f3a 0x4432b4a1f822e 0x1b02589c00d000e 0x7240854b2f82be) (w 0x19ee512867a8393 0x174a457c8af0c39 0x242430e4a258b1e 0x2d0e2f187369677))) (q (q (w 0x1caa0c2c1f70309 0x1cc25b2c5ad0b52 0x1eba4b4cb6512d2 0x1f2a5d1c92b0bca) (w 0x1f2e5cf874b0bca 0x1f3a5dec30f0649 0x50c3e645e18bc2 0x1a125e0c7cf0f92)) (q (w 0x19da5e3c7bf0952 0x17945e5c7450952 0x17943c74bc7978e 0x114c21c4bd98e7a) (w 0xc2c2624bdd86de 0xc2c5d14bdf861e 0x17943e64bed861e 0xc2c1e04bef8e9a)))) (q (q (q (w 0x2f244954bf58332 0x2fe6145857297ef 0x1d3a5fdc5df0e8d 0x1f522eec5e50bba) (w 0x1cb25fec62d0c46 0x1f225ffc71b0bca 0x2cf2600c74903c2 0x3541534b3d8616)) (q (w 0x67c00882629807 0x6540cc825a84c7 0x301e2d487be980b 0x1bea5d3cba7172d) (w 0x1f62604c92b0bbe 0x1d2a605c5e30bbe 0x302e605874f0bb6 0x1aa2606c24d067d))) (q (q (w 0x2c4a607c6970b62 0xdbc3e04b138f66 0x1a8423087949823 0x3056230874c9827) (w 0x2eca60bc2c3117d 0x58c33f4c198496 0x1a044de4c1b8d46 0x1a3c0b1866e8d03)) (q (w 0x56c3b649bd963e 0xc3c60c4b1f8d4e 0x1acc23087da983b 0x305660a8698983f) (w 0x308636084970f2d 0x308e35984550f4d 0x265a612c5a50dc9 0x1fda613c25102ee))))))))) (q (q (q (q (q (q (q (q (w 0x12dc25c8c1307ca 0x215616288549827 0x30a63d385af0f8d 0x1b02615c4550d51) (w 0x1f4a616c6a102b6 0x1b2a617c7a10b4a 0x1b12618c6ad02b6 0x2c7e58f86a702b6)) (q (w 0x30a619c0a514c9 0x30e09b813d085e 0xcf2217c3671119 0x2fea61ac1770496) (w 0x5dc24f4bfb8bba 0x30de44688b0893f 0x2e7444c83911485 0x2b6c27d84729487))) (q (q (w 0x2b6a61ccb9d1132 0xe445f1847317be 0x162c5ce88990ede 0x1f242f287489877) (w 0xec420e85c0987b 0x2ef21d8c9cf07da 0x17843ec441d8332 0x2fec3e745c18cce)) (q (w 0x178630e85dd8bba 0x199e3a285e50f7d 0xa45b54bbd86de 0x304a5fdc2a70896) (w 0x1522609c483091a 0x10a45254c3f841a 0x2802620c82d06c2 0x310e4168365085a)))) (q (q (q (w 0x20b22f8c1770be1 0x2cac2cf4c459656 0xafc4468b889657 0x30d61868c34988f) (w 0x2402624c56f0ba5 0x5dc5484c4b8dbe 0x1d142d1874c9523 0x741c98448989b)) (q (w 0xd9423c401d8076 0x2e2615f8b88989f 0x31462d085a30f85 0x1a22629c5a90fad) (w 0x1f4262ac79307ce 0x308262bc7d513fa 0x308625b84bb07ca 0x31663a781e10f9d))) (q (q (w 0x280c58580291581 0x3176223844918b7 0x314c3e24c5f889a 0x2bd45c74c5398a2) (w 0x315c3e94c619626 0x318e629861c98af 0x1f02528ca510f29 0x16a43c94c658b52)) (q (w 0xc3c6064c678f1a 0x2f9e5f3873e981b 0x31a644680071001 0x25b2635c40d17f5) (w 0x15741e0496d8616 0x15761878b1a8783 0x11e258dc9f10e91 0x11e6223844b070a))))) (q (q (q (q (w 0x11e2636c58b1391 0x9c256fcadf081a 0x16642ae496d92da 0x9c22ccc30f0a56) (w 0x72c4688a55000a 0xeb42ea859714ca 0x259410b859a98df 0x25962d18b2c842f)) (q (w 0x31c636f8a671871 0x168c5a583b1096d 0x60c51f43b189d2 0x67c44680070022) (w 0x31ce540830d001a 0x282a63ac3e50d41 0x2c42505c8d718e6 0x2d5c0ba8a0b03a2))) (q (q (w 0x274c5324a819502 0x177c4014b5791ae 0x1e5c4df87c698e7 0x31de2ef87d50fb6) (w 0x285a63ccc0b18c5 0x191431d83570a42 0x171c2c08583057a 0x168c27483eb139e)) (q (w 0x295452c8a64857b 0x1eac2d18bc886af 0x160628e88768a43 0x1d122c1cbc90ced) (w 0x2f243a6463b9792 0x285e5f5873e8c8b 0x1db252cc4c110cd 0x148421746c58d8a)))) (q (q (q (w 0x94c4958a55111a 0x257c1a08345061a 0x1e7a290c20d02da 0x31223b6c7bf0b5e) (w 0x129c1b58a0109ea 0x261c0c780590746 0x3940a2814113ca 0x241202cc8d7152a)) (q (w 0x1a0c3c689e580de 0x27943c44c7b8e8a 0x31ec2d7873f0cfe 0x68402c82a693cb) (w 0x14f436f876d13ca 0x8141a2820d05de 0x14fc126865103f2 0x27960748c6a80b3))) (q (q (w 0x14fc4f280590c39 0xbbc13485b5085e 0x83429e85dd0a42 0x14fc4f284c680b3) (w 0x16629e85dd00b2 0x2522490c1931241 0x279439e873f08aa 0x29c33b80a70a7e)) (q (w 0x248402c80a70d32 0x14844de82ef04d2 0x166106853d0bba 0x14861a883a708b5) (w 0x1d3c35d89c10e99 0xd5a490c0a70d32 0x5b44af834504a6 0xa042ad85d29293)))))) (q (q (q (q (q (w 0x248c1ab827d067e 0x248e106894905de 0x26f4491892118f1 0x16602c820d1292) (w 0x248635684550f41 0x19be33783ef0d95 0x1d22491cb350f3d 0x1d3c33b86bb0e0a)) (q (w 0x6f40a74705814e 0x11cc1ac8095022e 0x174c1d6858d0ada 0x3a40b68341061a) (w 0x14459b41bd854e 0xe5c04a8117029e 0xdf40de847514e2 0x65c0e7854307fa))) (q (q (w 0xa9c07480e50a5a 0x26d41a281d1038a 0x6f6106805902da 0x25423ac1171115) (w 0x163423983590a92 0x3a40b685d3075a 0x58c1204095854e 0x187405386990e92)) (q (w 0x177404a881d0b06 0xa9c0748221037a 0xd144da81d1038a 0x256106805902da) (w 0x6f63e085af0f41 0x88636385af0d85 0x90639f8bcb0e79 0x26f402c854311f9)))) (q (q (q (w 0x2c0c110452d812a 0x1a6422a873e8adb 0x15b62b6861c9293 0x14b461189490bbe) (w 0x279402c86e3137a 0x902296c0950a86 0x279429689c1814e 0x28c4337452d8a86)) (q (w 0x277c3ea49e58976 0x27543a449df8d1a 0x27944ef4b038cee 0x12bc49b866e93bf) (w 0x25242ea85790ada 0x26f44ef844d1846 0x99446844af8bba 0xa9c4e4856f12ba))) (q (q (w 0x16461f84af01d2 0x83404a82ef04d2 0x25344ef42658a5a 0x200c3e344af937a) (w 0x27822b6c5dd0fb6 0x3a42b689e5089a 0x26f402c8265095e 0x26f4382852d012a)) (q (w 0x26d204ac059012a 0x5b44af83450d2a 0x99604a8059041a 0xbbc602827d067d) (w 0x1641068c6316ae 0x25613280951816 0x19dc35d87090e91 0x99404a80a70e9e))))) (q (q (q (q (w 0x8422d405980b2 0x2560a68151022e 0x252132c9bd13bd 0x14b65bd80e91156) (w 0x2a5404a80e508b5 0x257c128819e812b 0x30d457e8095068a 0x9a4177456d82e6)) (q (w 0xd041a2824b063a 0x1642b68173041a 0x19be03a895685df 0x67a382c0e51559) (w 0x1c2661a8c2712be 0x19ac2bd89cf0c99 0x116c2f884550e12 0x127c32b86550a5a))) (q (q (w 0x5cc5bd870515fa 0x2dec57e885b0d26 0xbbc02c81730e0a 0x92c506831c893f) (w 0x17c60b9823b068a 0x197c3358497111d 0xbc4337865510b6 0x5cc57787050682)) (q (w 0x164177849f0be2 0x3a40a84059841a 0x71458842ef92a2 0x72401c449f9416) (w 0x127c42f40398216 0xe4238823b1622 0x9a4453835906ba 0xa8c153802108b6)))) (q (q (q (w 0x5340a8804d152a 0x41a01cc17101aa 0x9fc1ac835d08e2 0x8422d852d04e2) (w 0x5340a8804d0546 0x5c45408b7b01aa 0xd1418d885e8393 0x5c401c81c90682)) (q (w 0x129c241403981aa 0xd4c1ae835106b6 0x9fe54a856d08b6 0x216c32f825d17ad) (w 0x43c57782a30db2 0x302c0a68151009a 0xe4489827f0392 0x3540a68151009a))) (q (q (w 0x240201cc05902e2 0xb2418381890532 0x1660b68b7b0072 0x114061830d1711) (w 0x45c0a6814f0532 0x5b45bd82c7057e 0x5b407283068187 0x16601c80c300b2)) (q (w 0xe4164853d1895 0x253402c82648187 0x72601c82c9058e 0xa644a680c313bd) (w 0x1644de82c901d2 0x197a061c039058e 0x1a4c335885b12d6 0x83446882a904d6))))))) (q (q (q (q (q (q (w 0x1644de82c50592 0x9960618039058e 0x1d3a13fc53d0bc1 0x9fc053830792fa) (w 0x26f4164894d103a 0x9fe01c82c700b2 0x1fd4206853f1881 0x9fc18dc53d0dbe)) (q (w 0xe41648265001e 0x4844678bac84ff 0x30c0e48351881a 0x1872061c27f04ca) (w 0x14fc18d881d1382 0x726004853d0bba 0x1bcc23c86d315b5 0x9fe0728265881a))) (q (q (w 0x10343fa895d1885 0x724257827f0dbe 0xb2416380c301ca 0x244202cc0590072) (w 0x229a061c00511a2 0x5340a8804d159a 0x63c62341c981d2 0x19c416282c914e2)) (q (w 0x5cc382866f087a 0x27f202cc03900b2 0x19ac36c885b014e 0x236c3a6427f8caa) (w 0x29c34c874f0e96 0xb2416382ab18c6 0xe602c8c0b0072 0x3a4061843f02a1)))) (q (q (q (w 0x1a2c037879480b3 0x75e0eb821e8637 0x2e1a0e3c0e9038d 0x3c10c421f81aa) (w 0xd6e3d586728433 0x269224fc4ad0a0d 0x5a45e944ad8506 0x10760a1841c895f)) (q (w 0x2bf2283c1990b31 0x1694470452d82d6 0xfae31083ea8adb 0x1902255c4ab144d) (w 0x189c43b459989ee 0x17c619187ee8bc3 0x76a320c5a70cb1 0x133427941db8bca))) (q (q (w 0xc960cc832489e7 0x198a32cc5a711b9 0xca44b346638646 0x19ce4c38b368ce3) (w 0x171a369c6290b89 0x235c4e947098b46 0x16e630585b88fdf 0x286242fc1711085)) (q (w 0x186c5d3487782da 0x86600982188c37 0x12aa447c0a7125d 0x29c0ed44ab8c52) (w 0x225e317889683b7 0xfc2315c62b0cc5 0x29c49643f18b5e 0x236e2948b0c8cc7))))) (q (q (q (q (w 0x26fa2dcc6190b71 0xd841ff48dd8c5a 0x197c0ad869287ff 0x1fee60287fa91c3) (w 0x12dc246853f1601 0x1fec0f585c30a5e 0x25340b98155041a 0x170e01c833f02e2)) (q (w 0x7ac246859b0c01 0x14f460281eb896e 0xe4106833f0b86 0x5c44a6817302aa) (w 0x21a429b8ae48b37 0x123424384bb0dc6 0x29643ce45c3896e 0x2b0406384370f3e))) (q (q (w 0x29945018c550362 0x123424384030a7e 0xb9c10684b70976 0x166c185830f0b86) (w 0x5540b98171129a 0x130432649018072 0x219c008800d000e 0x1ebc25b848d10fa)) (q (w 0x554173890110da 0xc3c1858171129a 0x23f22cdc0390b36 0x12dc2468489074a) (w 0x29c26148678a7a 0xc96192892a8987 0x166c15f833703d5 0x5cc0aa803910ce)))) (q (q (q (w 0x6320f5c171129a 0x123443c827115c2 0x65425b8121023e 0x12344b68a548b37) (w 0x8342cd84b7023e 0x5c44a681550072 0x31820f5c1eb0282 0x13043eb49018a86)) (q (w 0x130c30e41d383a6 0x5cc0aa82e70f96 0x2402261c171129a 0xb1415f84c30a0e) (w 0x25340aa803903d6 0x47c49d44c382e2 0xcdc5e483249223 0x1f2c0f582c5057e))) (q (q (w 0xb9c01c84c30a7a 0x39443c818c83d7 0x48408f859b091a 0xd1412885c3096e) (w 0xe40f58341061e 0xc2c3e582e717ee 0xe40f58341061e 0x253406a8092864b)) (q (w 0x25b2049c345089a 0x53414f80ab025a 0x73c4de888101aa 0xd142898251038a) (w 0x2fdc261c3410616 0xc2c1878093064a 0x7ac17380390682 0x52192c20d0f96)))))) (q (q (q (q (q (w 0x44006800707de 0x1234432887d1626 0x2fda006c4b70976 0xb9c006859b983a) (w 0x1a62006c94d0f96 0xd0a2e1c67702c6 0x166c4de83110ff6 0xb1415f82c7001a)) (q (w 0xe410687cb064a 0x2402006c1eb05ce 0xd1400685070d2a 0xd04185820d0126) (w 0x21b2192c03903d6 0xc94261892b0b12 0x7ac17383410616 0xc9601c800d0a0e))) (q (q (w 0x96c382852d1441 0x2c7c1888b7b0686 0xafc163894d1202 0x141c19282ab058a) (w 0xb9c01c820d001a 0x94c5fb400d83d6 0xd0460683450616 0xafc45e8bf6864b)) (q (w 0x14f43e58325058a 0xe417381eb001a 0x121c5018520801b 0xd642a48aa90912) (w 0x165432884730bf2 0x272463781c50362 0x5c4164819514ca 0xb241ab41eb8286)))) (q (q (q (w 0x83401c800d03d6 0xc2c6028a1083d7 0x150c4a08c6e85cf 0x8340b982e703d6) (w 0xe400681430592 0x29940e2835683d7 0x8ec1a2830b064b 0x5540f544c38592)) (q (w 0xe4106800d0986 0x2fa40338582801b 0x7ae581881d00cf 0x5540b98171129a) (w 0x2b62f280ac8987 0x5cc0aa8b030986 0x2c0a261c171129a 0x3094380406780ce))) (q (q (w 0x2f9c5e3878e8a43 0x14fc12082e90bca 0x23f2120c4c302e6 0x253412085430a7a) (w 0x9060b8817302aa 0x2744261c50f0dbd 0x162c61d876f1872 0x340b882410592)) (q (w 0x2b40f542418072 0xb1c04940ad9606 0x9443934093929a 0x160e15f8ba883d7) (w 0x26d44de81c51805 0x24722c4c513068a 0xc441a1825b0402 0x162416282c7137a))))) (q (q (q (q (w 0xe41208093015a 0x2e8c5e440ad841a 0x207442a892b0403 0x9042c180ad117a) (w 0x148410040ad8072 0x2b460e81eb1256 0x2b601c82410b06 0xd0c12d8a631645)) (q (w 0xb1416389bd0622 0x150c37188fd0b12 0x904056853d0126 0x2b62100c20d0072) (w 0xb1c46e8b1f044e 0x12ec337845b0c9a 0x2c4c0618b8f07ca 0x30740f58701033e))) (q (q (w 0x14f404982010e0a 0x160c10680ad0a86 0xd12049c0390482 0x24c164814305da) (w 0x3601c800d0482 0x5cc0aa8c5300cd 0x340748c5f0f96 0x1b7c56f4067841a)) (q (w 0x34033817101d2 0xb1448840678072 0x150c0aa8c6110ce 0x834074817305ce) (w 0xe400680670a0e 0x83400680e918be 0x10341328b6a8127 0x3a403385430126)))) (q (q (q (w 0x2fea033c171001a 0x31a2049c2a3123e 0x24c1628337103e 0x156420040ad842e) (w 0xafc1858a110546 0x2b7c29f841d015a 0x19c29e81710dbe 0x83401c800d01d2)) (q (w 0x190c5b3896280cf 0x1400580b70176 0xa8c219821904e2 0x50c17380e90592) (w 0x50c1538c6d02e6 0xe410680670592 0x2bba01cc00d01d2 0x54402c843f058a))) (q (q (w 0x84453405981d2 0x5340a8804d15de 0x30c0e4406781d2 0xe403382c500b2) (w 0x1e4a006c20d001a 0xdbc39e40398a86 0x178c33b40598e8a 0x1a62061c689015b)) (q (w 0x80635781c98bc6 0x85e35585e50d31 0x1782120c3530ae1 0x2f243a4425b8a3a) (w 0xcde534873e84cb 0x2e0a19ac3351441 0x1c02200c5c713fa 0x16642e9441d8612)))))))) (q (q (q (q (q (q (q (w 0x1486164827d0516 0x8bc17d84cb0809 0x127a202c51d0786 0x115c35544cb87d2) (w 0x267c38c45598f3e 0x1c4c02187170e22 0x29c58145898e2a 0x166e229873e8b33)) (q (w 0xe6e2e384010735 0x1d3c3a4825b0e89 0x34520425b8e8e 0x1a5622989ce8803) (w 0x17721cdc39b18ad 0x151c39e47278a8a 0x1d243a7851d1436 0x1d1427480a70e8e))) (q (q (w 0x1514053874d0e92 0x1c9c30e800d172e 0x1cfe40e800d172e 0x10723fdc7270c39) (w 0xd141a08243047e 0x1cfe200873e883b 0x1c6438785810e21 0x89c00687130e2e)) (q (w 0x343f685888b03 0x29c12d45818b02 0x96c2ee8c6284b7 0x151c3ca425b844e) (w 0x1f4c3e6868b064e 0x89c123825b0fb6 0x267c3a3425b8b02 0xc9e053874b0e92)))) (q (q (q (w 0xa7405d8acb09c5 0x9f453282710342 0xbc4193861c89c7 0x2022193cc530bba) (w 0x1f1c5c184c109c6 0x314c3ec87d50f9e 0x13b4275886289c7 0x77c61981a109c2)) (q (w 0x142c2bf857d0766 0x147426085ef0be6 0x1f4c3e2874d0f9a 0x1f5c37b87830f72) (w 0xcfc17884e3064e 0x96c39f8c530bba 0x1d241ea874483bf 0x1874053874f0e96))) (q (q (w 0x314c0ef82ab0bba 0x77e2ee8c530c8a 0x17ba12dc00d172d 0xcfc178832793f6) (w 0x147411385e08767 0x77c2ee86df0766 0x29c3a787470a3a 0x18ec2ee861d0e7e)) (q (w 0xbf40c543b38bba 0x13c427785ef0bda 0x1ea43b986e90b6e 0xc9a0c5c2fb0b46) (w 0x55c34142fb85fe 0x55e0ba81770d52 0x168c3a2818b0a9d 0x168c3df82270a3a))))) (q (q (q (q (w 0xbc428e83268317 0x1efc0c582ff867e 0x1cfc1d985a30f8e 0x62e0ef85dd0dbe) (w 0x9963e085a304c9 0x992193c5470dc5 0x18720c5c5dd0316 0x62c2ee873f0056)) (q (w 0x158c17e84048767 0x5fc2f742fd8dd2 0x2e5c28e85a305fa 0x1f1c3a287bf06b6) (w 0x177411383b30b46 0x5fe0c582bf03be 0x168c17d81570d8d 0xbf617d86c682af))) (q (q (w 0x14742d181570e89 0x2e9418682fc82af 0x1efc28e81570686 0xecc2d187c70e8a) (w 0x177436f873f02fe 0x62c16282bf03be 0x1b3a0abc5dd04ca 0x1774322417f85f6)) (q (w 0x17740bf873e8317 0x1f4c3e6851d0e9a 0x196c3ed417f8fb6 0xbfc3e9868b07de) (w 0x1f4c3ed873f02ee 0x2e5c26d83c284cb 0x9941a2841d044e 0x1f6c3e9851d0e9a)))) (q (q (q (w 0xd0c422825a84cb 0xb14380830d02da 0x62c0bf8265057e 0x77c0ab87c50f9a) (w 0x96a0abc6df0bba 0x1d220abc1570a8a 0x19da0bfc7c118e6 0x8a20c5c6991536)) (q (w 0x8fc19f41df832a 0x10342414229861a 0x55e200815684cb 0x295217dc2c503bd) (w 0xc9c25d42fd953e 0x5540b98171129a 0x68419d42ff84b6 0x21b43d78b130e02))) (q (q (w 0x160c1a2835b14ca 0x1c7c40e82fb05fe 0x96c2a2825b02ae 0x53c0908338864f) (w 0xd14121821d033e 0x2a5436f8add05fe 0x55c38f83270a8a 0x26445d2419f84b6)) (q (w 0x1a9c3728b130e02 0xb1c16282ff1106 0x55c0cf82ab057e 0x1c020cfc81d04b6) (w 0x21b217fc6e508a6 0x1d12193c92b0bc6 0xd6e3e1833b8bc6 0x1f441d9c5e30e91)))))) (q (q (q (q (q (w 0x1f4c22987a08787 0x10162f1874c87ab 0x2fac2cd441d8fae 0x1cf226dc41d08a6) (w 0x6ec3c744e18376 0x1d32270c4e10bca 0x17942ac44e38b36 0xd12275c33717de)) (q (w 0xf942dd44ed8486 0x1e32277c547171e 0x5cc37144f195ea 0x96c0aa85470976) (w 0x168c27484ee8a17 0x29dc5d287011626 0x96c28585831106 0x9744bd44ef82ae))) (q (q (w 0x374163831f088e 0x1d143a386990982 0x11845e487cb0e96 0x1f2c62984ef089a) (w 0x191412d819f0a8a 0x96c2a28c530f96 0x21c40ec888c863f 0xd3c38f8baf0712)) (q (w 0x111c14c829d06f2 0x2dc437987dd119e 0x151c13c8add081a 0x67c2a286df063e) (w 0x13bc226815704b6 0xac033419f8802 0x76625f880680cf 0x96e3a6818b0e91)))) (q (q (q (w 0x1c2218fc26b1181 0x2454357440189d2 0x11843f88c1f0fee 0x11e2277cc530736) (w 0x9ac07185750852 0x2d32285c41104f2 0x195c34985598576 0xaec349457d90ba)) (q (w 0x2abc3b1457f90ba 0x58c33c45818ece 0xe9c09084888b13 0x1acc5f0869a8b37) (w 0x16043b045b78d5a 0x2abc35745818eba 0xaec35686b30d52 0xe6c2f7c5810b77))) (q (q (w 0x59c0da439b9212 0x2dec13f41b5920e 0x28c435d852d02d6 0x2534053874f04b6) (w 0x25342dd84ee84b7 0x253412d827f8b02 0x59434c425b833e 0x29c13f45818e6e)) (q (w 0x25340cf825b0b02 0x9fe15d86f484b7 0x1cdc3a487450d32 0x15222ddc19f014e) (w 0x1dc231dc3a9074e 0x16ec26385dd0752 0x140a32dc121129a 0x65446845038826))))) (q (q (q (q (w 0x30846228b2b054a 0x1b7c28180b10236 0x9ac20985750aee 0x2e5c51b865b0afa) (w 0x253412d85bb033e 0xbe4545425b903a 0x1cf43cb86a10a07 0x196e106854710ea)) (q (w 0x149a19ac57f0669 0x16ec3fd457f82d6 0x1ab212dc81d04b6 0x1d843ea87490a06) (w 0x29ec409848a8a07 0x253440e81210c76 0xcd231dc19f0082 0x55440e863b136e))) (q (q (w 0x18ee0cf825b0082 0x26f2353c08312ad 0x37c5bd815100fe 0x10431d86a7066a) (w 0x67c40e825b02aa 0x17be2f784ee84b7 0x1a94355851d0381 0x307c3fb87e70fd2)) (q (w 0x16f423084590fe2 0x170427785ef0b7e 0x5ac03341c198a6 0x16040c58a310d76) (w 0x29c3a78749182a 0xbe43254067833e 0x307c2de869b0b6e 0x2e5c2778461182a)))) (q (q (q (w 0x15146058c530736 0x19e0cf80670382 0x121c24180550af9 0x12dc246840d0a16) (w 0x2e5c12d8067033e 0x3a453d88a680cf 0x96c0338155136e 0x140c57a865a80cf)) (q (w 0x6d405c81a68317 0x3a40a8814d0116 0x67c033818b02aa 0x8da033c25b0b76) (w 0x193c2588a0f056e 0x177c17c83eb15fe 0x1a94348869d0d36 0x305460f87f70fe6))) (q (q (w 0x19c230845908ba 0x542033c19f0b76 0x22e0aa80d5036a 0x318a0c5cc53140d) (w 0x302c0dac19f1212 0x8de03f8a148383 0x8dc33b823d109d 0x1cdc3a4825b81aa)) (q (w 0x19c0e08c79014e 0x2ec58541c1833e 0x15143e442b78552 0x8dc04585988737) (w 0x242407980d5152a 0x14742a1875e87d7 0x259415e8755045e 0x1d743b387370bbe))))))) (q (q (q (q (q (w 0x8be3a887590db6 0x168c15ecbe10f8d 0x3bc1178a07189a 0x147a22ec28d033e) (w 0x273c2f0855307da 0xfb627487e70fd2 0x1a0c4db852d0c99 0x20445244b18d8e)) (q (w 0xfb43cb868d09df 0x20cc2a982b907ca 0x59c25885a309d2 0x8cc22e815502be) (w 0xa340cf80ef045e 0x17a446f42b9972e 0xfb62ef87450bc2 0x11762ee854318ed))) (q (q (w 0x1d3a258c48d11bd 0x8bc11983ed08ba 0xae45cb828d01de 0x19c0e0819f07d6) (w 0x1aec42b881887db 0x177c5c686d088bb 0xfb40aa815f08ba 0xa345cb822f0572)) (q (w 0x19c0e083eb01de 0x10340fe422f833e 0x1c9c30e881b01ba 0x19c0e083eb045e) (w 0x474339422f833e 0xfb629686568573 0xfac117817f0fa9 0x5fe0e08067033e)))) (q (q (q (w 0x102117c8030eb9 0x5fc226845315d6 0x19e0cf80670382 0x26020bfc07f02f5) (w 0x70605386990576 0x70406a82370b31 0x67c05387371212 0x29c12d8c148383)) (q (w 0x22c08a86ba84b7 0x5542c0815f1032 0x242439b825b0382 0x29c3a480a7033e) (w 0x96e03a81528383 0x2d344ea82bb0cd9 0x150c55a86aa87d7 0x2d3415d8af50d42))) (q (q (w 0xdc4434836a88bb 0x34606e80d08a07 0x18fa28fc2f113ad 0x2bd425b8755091a) (w 0x1a9434e83b08afb 0x1aba2cccb4d0576 0x11765a6845d0576 0x281c2468aed0ccd)) (q (w 0x158c2cc86c715a2 0x15f41f5852d08ba 0x67c074881d129a 0x70402180670bce) (w 0x1176286878c87d7 0x281a286c4530af9 0xe9c278845309c2 0x114c28687710752))))) (q (q (w 0xfac06e881d0082 0xfae0e0819f018e 0x1d8a270c5a3140d 0x114c0208bad1576) (w 0x1d7439b85a30afa 0xe9c3b844f18eb6 0x128456886c08a1b 0x1e3c1d48489091a)) (q (w 0xf94286873d0bca 0x168c1198a070aa6 0x293439e450d89d2 0x11242068c5a8afb) (w 0x11342298041088e 0x286c0430a1a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14351864145614343323654),(3,1026919682631073927),(6,869295341987151919),(8,1026919682631073939),(10,657604719695413264),(11,138851822311333313209921278889463568990242),(14,64986588856281901023961222),(16,101167351849095),(21,14429921343),(28,133056678477902),(30,95),(31,14352192925980401221638),(32,14362869846),(33,95663820357678),(35,626464157735231702525732356240),(39,584376614251204040031361687691),(44,113255536713786),(50,39216972464638634777536187064275566730),(51,623996742055909153346253955166),(53,76473524235177996792119450),(60,8412683683694915371161),(62,7933036814230610911367),(68,7342335622723857211439),(69,7084373979253812903969),(73,73147945114479450767392918),(74,73449401707052269158244490),(75,53199119357155448965939336),(78,1135039060446134318),(82,103916131229862),(83,516155),(86,79173092532240),(96,76472675473257231524511897),(97,133050571644944),(104,6752197464743073595478),(121,12416393279),(125,72542633271594239006277657),(126,1089992620221554834),(127,833262149740863630),(128,75264598406562216347639958),(134,534854176828936409132123234440),(150,121508115734677),(154,66801121396443998319747208),(161,139104932995265),(164,720660613043462279),(171,9298276011972355948638),(191,7084337942760413921423),(192,14362787926),(193,873790146729820294),(194,1026919682966642856),(195,873796743799586950),(196,124804368777350),(197,74962329589739967509700670),(198,873791246241448070),(199,873793445264703622),(200,873797843311214726),(207,1116998822741934174),(209,76473745650166568704188588),(211,968389382431228047),(213,116010692018355),(218,74962329864493082166116446),(219,134706416558269),(220,851243555451494426),(221,4353895520541424082966),(222,131955757604976),(224,74962256077491498090479679),(227,118209782366271),(228,83571139043352),(233,614091403925340326695868522543),(235,128103306305670),(236,1022408932553719911),(237,481918149437308975),(238,133605830877331),(239,1089972277175771305),(244,95669055742090),(245,869295344739156113),(246,819754099772031039),(247,128654404575370),(248,128654538793098),(250,168800160858396484364908356664655144878146),(254,968389380350853254),(256,133051108515864),(264,87971467567251),(267,128653062004760),(268,13087727702),(271,100615448510488),(272,117658214129692),(273,9335151504963860447420),(276,869295894897729693),(277,139104060121269),(279,58033162257490751332548670),(280,355820107844632593),(283,96217536315537),(285,1121502422705299616),(288,134156727894211),(301,84672462856331),(303,599218596354145338991917260814),(305,8412544060560386654376),(306,133605428486346),(310,100067639189650),(311,133053122248883),(312,133052988022930),(313,133605428011155),(316,1094493471136735379),(319,544997684231544857),(327,8892357580805304238225),(336,15052993575241854238749),(342,6973445756352803045424),(345,96218006110353),(347,1089987120582672534),(348,1026931779137937547),(350,76166496059285196444655648),(352,7932933218243229982855),(369,74960522106096258303393944),(371,76473413397076021429518480),(372,9150548901257127116859),(373,549472143847866394),(374,9335174031211018780849),(375,968374535937212561),(381,1089977224978096297),(382,828762948696940718),(383,9150548929847785488473),(385,819754099772031030),(387,76168082596385070642577440),(393,1139514620849135674),(396,468430990793433135),(397,9150512881256066572303),(399,1094492919300546707),(402,8929052894624254140590),(403,1089970077414260859),(406,1139528364207513686),(410,337599988720043525035802522636599702765655),(411,1117010365533331514),(412,7158165463547801387146),(413,8255332454),(421,17614299417868618262716115117912145986),(424,133605092409483),(427,8929052894624254116008),(429,16241352806),(435,15369437304),(443,128107467563142),(444,113263121064070),(445,119311374540934),(446,117661570228358),(447,1094493471136465043),(461,131953140301930),(462,136354006221005),(469,1053955576194228362),(470,1121523865061171383),(472,174245177351909006016041879818898118295584),(473,131949650665584),(475,14094540954),(477,111611974123661),(480,9335151511563211866289),(481,133057014095984),(482,136904567341208),(485,720662262109593742),(490,1117024663345430617),(491,797171222059499558),(492,87971467477131),(501,22655951717168425325834355238058940729957655756832),(502,8855144300796162654320),(504,3837386685927263756335),(510,131955422773392),(511,117112015798416),(512,4722911480553876947000),(514,136347697217651),(522,1089988771796639890),(524,7545363418564829420328417107542066),(525,1121529913046376658),(526,136355683197048),(528,118209245298823),(530,14094123101),(533,6789163015433541066887),(535,6789212565475876470904),(536,1080977172481056822),(540,531473140380385302),(542,12282232979),(543,8929048386074810925199),(545,36876480731324932969422895),(557,7158165463545855164550),(558,4178475993997669132638073548824608),(559,133606367969458),(570,113810192179339),(571,106114684625049),(572,9150553451042148909206),(578,972895730904776839),(583,76473745650139080577949864),(584,117660630130774),(585,828762947891437703),(586,8597205120342162858031),(589,1026942224498704541),(591,463918595744325646),(593,9335079443521531822237),(596,463918595676954641),(597,66525755678752),(598,1139542662825058485),(599,86321931640974),(600,995347200601497632),(606,128107534688406),(609,1941731),(610,124806650757288),(611,9150548901257127116862),(612,1982691),(613,4169428079254035374094),(616,103916064104594),(618,549505682912297022),(621,1117025762857148505),(623,4353900032388126924879),(624,36876702119275416590491710),(625,136353803870266),(626,9335174031210683580598),(629,9150639020530688024665),(630,869295894897696928),(631,932345738918305937),(632,261362448476905226139187844794428569403424),(633,297137347494716228791800496162),(638,136355549880488),(639,131957033337000),(640,74962293209714411527602344),(641,626466576583175281590834577562),(643,9335169527061300125869),(644,8412526040113757872262),(645,9150679553479170785427),(646,1551029175531101053182456445468811914860757958233759924256),(649,139101174431901),(655,851216067862134809),(656,75264524470952838343073969),(657,106115489988765),(659,100616052621459),(662,10537279627),(665,1085495067303846033),(667,1080994218401956012),(668,1135037413930541228),(669,76473561092630748780134556),(678,129207381500043),(680,14161174670),(684,4464621008332886638617),(686,1139544861915488429),(687,130307833077937),(692,16980197533),(694,4722911482202070384665),(695,16443400371),(702,133054732394574),(703,824245053807550609),(704,105563317288993),(705,1139516820879220896),(706,11677450286),(707,9335174029561348661427),(708,864770297587572761),(717,14765645963),(718,1135041812513841332),(719,1135043461982617780),(732,37783396511001936975593504),(737,83572547862561),(743,1135041812513890484),(750,16913350779),(760,4722659247634904252433),(771,76473561164692741804105885),(774,62128313196576),(777,35666521691353802938302489),(779,100615448510550),(781,12215238719),(786,562985691509096480),(789,4464404830053214715921),(793,120960373383315),(794,100616656593031),(795,15089887040847405711394),(796,14315123789751604543522),(798,1094498966614499475),(800,544992735355478071),(801,118209782169742),(802,9150161588390504349790),(803,113809252540462),(804,3800308532600855978026),(806,80273610948710),(808,1121502422705299632),(809,62129386946608),(810,1089951383434608754),(811,1080944184179867760),(812,4464503913093844484121),(814,4169256928722756689952),(815,702641815480746012),(817,35738087718941),(818,9335174027911947329752),(819,15704481894),(820,8855139778499468304443),(821,1116972981198831736),(823,10738606219),(824,463901001410535438),(829,5132066196407398601700599095820457),(832,810742502202146832),(841,684627416971264024),(842,544999334170386519),(858,1053922586415644778),(859,1121502422705234089),(863,4464575972337149952047),(866,810742502202245148),(873,545000433883217976),(874,963870386017198219),(876,80273610948666),(878,806211407535628314),(879,1917155),(880,927821796849270862),(881,131955220938833),(882,963869287847886934),(883,1859759),(885,136355885244595),(887,136355885326525),(889,133605160050823),(892,47833453879321),(893,1135006073687965820),(896,1116991675178483832),(897,7379494858986439647366),(898,100616052547719),(900,4722911475606074622008),(901,9039454100151123722290),(902,47834259185689),(911,1139516820946280621),(914,14362787959),(915,16912867451),(950,128657222721642),(951,9187577548526832779416),(952,7453178230496327041056),(972,8855364996965287247904),(983,1053941280395296874),(997,16242262139),(1006,133605160050886),(1007,7600923311625103474720),(1008,864786795631353905),(1009,43985767317574),(1010,62127709175878),(1013,1026942225639678146),(1015,76171514204273408931692711),(1016,136349643227225),(1018,134156727894231),(1019,1117024659184681049),(1020,8412692696941886718105),(1022,38690090871222504912330807),(1023,131951059845201),(1024,824256600021844102),(1025,4722915988551550877758),(1026,101716839293074),(1029,129207381934287),(1030,100617260548153),(1031,1026940026280878283),(1032,8412670175645416308881),(1034,101167352135703),(1035,508958440845156369),(1036,100616052621465),(1037,14362288247),(1038,16644751479),(1040,136353804632183),(1041,16644489335),(1042,1139547609419391129),(1043,11677474879),(1044,299615645129814349365647900704),(1045,824256598411174023),(1046,1135043461982617785),(1047,118211527385238),(1048,118211594494102),(1049,38690090871220856651710520),(1050,8929021365024385925136),(1051,101717040849042),(1052,139104596893867),(1053,76472675527300427052957836),(1054,1121523864993988761),(1055,1139547611231568050),(1056,851266649557827642),(1057,118208238657678),(1059,720660613042978870),(1060,963850593868234838),(1061,8892357563211104788625),(1062,91819959500935),(1064,55314591967526261657600136),(1065,4722659249834732945440),(1066,1085473625350676640),(1068,12885958714),(1069,1134987379708313724),(1070,864771402066083904),(1071,118210453250190),(1072,9298028309044847181980),(1074,1139531664957218976),(1077,139103590416540),(1078,1089970077414260850),(1079,8412584591307564245127),(1080,564559297937638673671957897362),(1081,70729134109445421756694666),(1083,12953297038),(1084,1802435),(1085,15369650290),(1086,16980418780),(1087,819735405792378934),(1088,869295343665315976),(1089,1139516820342284448),(1090,1089999766509543502),(1091,9335079443522337177794),(1092,1117010367546597430),(1093,113810192154763),(1094,1026919683100868776),(1095,517946396499173398),(1096,14315123807345938333762),(1097,16980418748),(1098,96218006110347),(1099,508966136822898735),(1100,1139547611231617208),(1101,16309330098),(1102,62128581632032),(1103,118761685434515),(1104,864771402401169472),(1105,118208238690451),(1106,100616052613262),(1107,7932924192900087103622),(1108,96217603424395),(1109,14430003350),(1110,1117025761380720704),(1111,614076294640081489209449775166),(1112,1139547611231699122),(1113,14429716627),(1114,9298028305192797995054),(1115,1139547611231748312),(1116,16644571265),(1117,136351656714294),(1118,1139543209829310624),(1119,1139547609419415733),(1121,85768752603197),(1122,1089956879381569597),(1123,96218006102151),(1124,864790096045736000),(1125,7121262966551994310710),(1126,16644055142),(1127,16309330130),(1129,16242098295),(1130,16644964481),(1131,16711983288),(1132,50583440973856),(1133,76473229078266168074403995),(1135,423388948413816864),(1136,5756068778414351368225),(1137,517946946456313882),(1138,86321998798998),(1139,1116998273120780461),(1140,10738671763),(1141,1053957775351300234),(1142,106114617385095),(1143,990907380434223279),(1144,8966086007002491936902),(1145,819741454247182390),(1146,8412683687543608795336),(1147,36876591452328370553446455),(1148,10402971706),(1149,797171222059499534),(1151,118209782177926),(1153,968374534997622918),(1154,3947882487389488463886),(1155,864787345521631296),(1156,12886327359),(1157,819751349247926335),(1158,752166015869927494),(1159,977373487780929670),(1161,10268844167),(1163,6530723898583773806624),(1164,563012081130143773),(1165,4722789871817454780433),(1166,1139514070556450956),(1168,1080981568514555993),(1169,1053959970750283865),(1170,1117021362126258219),(1171,7933045809333962743950),(1172,963875878675734592),(1173,98967590600762),(1176,4722911482202070376473),(1177,864776894657339417),(1178,3800308532600788828174),(1180,1099011912761753775),(1182,113810192121991),(1183,139104597278893),(1185,35667111987164711735410735),(1186,7084382990303103352984),(1187,9335169510015111635099),(1188,117657945448506),(1189,517946396499173414),(1190,136353804386393),(1191,968374537145409671),(1193,1139544862318485724),(1194,36876591447815424003498039),(1196,1139536064882999490),(1197,9335079437474352136386),(1198,968389382498336903),(1199,106115221594269),(1200,62266099870727869073277062),(1202,4501550551669362253886),(1204,16241836151),(1207,5571448169104933314598),(1208,1974499),(1209,1139547611231781052),(1210,139104060407989),(1211,9298276039463032750258),(1212,55617118610871343442477204),(1215,9187577558970179969174),(1217,508957341333585937),(1218,7195099482442733838508),(1219,1597594),(1220,8634004052691838460042),(1221,129206710821018),(1222,85221413273658),(1223,1080959577744744497),(1225,128656686186643),(1226,4353827965996116664345),(1227,1121502421899878560),(1228,129205501804608),(1229,14429610126),(1230,1022384192871030826),(1232,316949224417054773988259455001),(1233,76472675437228434505547921),(1235,133605092835482),(1236,563012083009585200),(1237,118211594215559),(1238,8412710711340798935190),(1239,936862535503896711),(1240,1116998273120706712),(1241,1121515066820534441),(1244,106115020226720),(1245,869294795654430866),(1246,85772108693537),(1249,87971266175115),(1250,1094503915960090771),(1251,106115221528736),(1252,1121530463741477031),(1253,139104060383445),(1254,1121523865061171369),(1256,1139547611231781084),(1258,508958440845213713),(1260,1139544862318485692),(1261,553993337540452377),(1262,16913006721),(1264,133605160050838),(1265,139103993176218),(1267,508963388580814922),(1268,8707655931444491026493),(1269,553978492321464352),(1270,553993337540182041),(1271,136905573990569),(1272,8855405545307201470523),(1273,553991138517336086),(1274,995365892702011424),(1275,7748542308457793650720),(1276,1121529913046393045),(1279,563017031550222398),(1280,1053963273178300620),(1281,116010759078035),(1282,4464404833902378024992),(1283,4501537040869876047934),(1284,76171514204269013099806900),(1289,1139544311153000629),(1291,133055269265494),(1292,10738704526),(1293,62129655578703),(1294,4612235521361185693756),(1295,707149264204210315),(1297,423381800648318990),(1298,1121529913448792245),(1300,4722911470107777826841),(1301,97318457368710),(1302,138554572234864),(1303,3800425643785434161174),(1304,4722929484506018873373),(1305,6752310067379282534534),(1306,576509136184401952),(1308,1139516820946133145),(1309,113809789468811),(1310,16913465473),(1311,1121502422369714342),(1313,9335174031208804188328),(1314,118761685926023),(1315,1049444827861950624),(1316,5756041755717075517473),(1317,7969961829224957935810),(1319,129207381934285),(1320,1117025762320244814),(1321,1121523863249158325),(1323,84122774093878),(1325,35667112131297494145056847),(1326,531473140380483654),(1327,950360688727310483),(1328,1121529913046130869),(1330,1089972277175812262),(1331,76473745663674070997852354),(1333,4722915986901679218735),(1334,131957033336999),(1335,113810192122001),(1337,76473745663678469782438082),(1338,869296444452053046),(1340,1089992070465749194),(1342,85771571175457),(1343,129207851778258),(1345,106114214731921),(1346,1121530462130938039),(1347,4722915973707069898807),(1348,133605831123122),(1349,544971293200973849),(1350,819740897712545809),(1351,128107131822248),(1352,106114483200145),(1353,4243215040154167599151),(1354,133603012305043),(1355,100615380738099),(1356,594259581572053422838178201712),(1358,576508586428203033),(1360,36876591452328371157786706),(1361,106113609998385),(1362,100063947743286),(1363,113809990828177),(1365,963883580156223566),(1366,87970997739655),(1368,1139544862318100653),(1369,38689795484596856615723040),(1371,1103483076057931942),(1372,6825871803763126566944),(1374,76473745663681218561597640),(1375,100616052523143),(1376,8929048386074810925190),(1377,9335151511563212128460),(1378,76473745632148872733720770),(1379,9335169527061367455956),(1380,869298094457725081),(1382,133605092352135),(1383,1139544311555858642),(1385,1974318),(1386,118761685926041),(1387,4612194960923368357905),(1388,1139516820409286813),(1389,133605831155925),(1390,1139544311555612853),(1393,423389497565749318),(1395,103915527168138),(1396,1094492920508293259),(1397,1094493471136735385),(1398,129207381475467),(1399,101167351988371),(1400,6752183951195412414550),(1401,1085495067505197165),(1403,1139544860908757171),(1404,453139857112021750214811942944),(1405,544997684231462937),(1408,73148646153821141134328012),(1410,9187505488733838868674),(1411,1026935627563204762),(1412,1139544862318362829),(1413,1089971726278901906),(1415,9187505488733100589209),(1416,1121502421899804825),(1417,1080962878159519856),(1418,1121523865061171353),(1419,14765605011),(1420,1139547610493149365),(1421,1080982122229882992),(1422,1090000867967975594),(1424,1135041812513849533),(1425,1139539913106366621),(1426,1121523865061089449),(1427,869298094524981415),(1428,8597155634079757615298),(1430,549504033309188158),(1431,927827290380312609),(1432,136903225057464),(1433,14765670557),(1436,1067423488015138864),(1437,7084333421016562712670),(1438,1139516820744831129),(1439,4353895520541424107599),(1440,10335526995),(1441,105561371598912),(1442,7121294492848293650486),(1443,106115221553297),(1444,1089954680358510679),(1445,544987237864570912),(1446,508942495779250208),(1447,563001635836788765),(1448,8929048386624566739079),(1449,4501487493026295537711),(1450,1139516820879220912),(1451,76171514204273408931717300),(1452,941365585442832528),(1453,16174809151),(1454,873796744135131270),(1455,1094498968359321746),(1456,4722911470107778277408),(1457,75262458390573988053221520),(1458,12214788211),(1460,7121276478999942758446),(1461,968389382431228038),(1462,968387179649851526),(1463,968391031765778567),(1464,133605831139506),(1465,1094498968694866066),(1466,9039994568394855858318),(1467,1135020364117237831),(1468,10201063448),(1469,100616052646035),(1470,1094498966211616915),(1471,113811735707783),(1472,680108420825276486),(1474,576522880616620064),(1477,96218006134923),(1478,100616052646041),(1479,927840490828922958),(1480,927841584031326247),(1481,549472143847800858),(1482,11677458478),(1483,11677712430),(1484,481917598943272974),(1485,4243237584543737667631),(1486,1139547611231748280),(1487,15704481907),(1488,16241319991),(1489,1053941280395296891),(1490,98967590600806),(1493,70376932425790),(1494,1094500068206264470),(1495,133606300901577),(1496,133605092892873),(1497,106115489988753),(1498,57126467852216594332057647),(1499,299617156619161784526542594073),(1500,87971266158727),(1501,134703060787329),(1502,1053909938608922695),(1503,13825065023),(1504,8633945489401927565418),(1505,64683435014631663279849558),(1506,4722659249834733010976),(1508,576527830432333883),(1510,70376932425787),(1511,70377133752379),(1512,1139531664621772981),(1514,1121529912375124149),(1516,128656685883470),(1517,12013797523),(1518,4464643547224429158422),(1519,1139535513248047272),(1520,4612194960923368480800),(1521,1139547611231649980),(1522,70376663965755),(1523,128657222754390),(1524,576525630670880827),(1526,9335106449725394845819),(1527,136355146326136),(1528,549472143847866410),(1529,4501523500931586908202),(1530,9335151511563211907253),(1532,1094498966950027442),(1533,7933045820878902190230),(1534,16913399937),(1535,128655075270710),(1536,1080992560945946667),(1537,101167352037529),(1539,128650847346794),(1540,1135006073687965819),(1541,16913416315),(1542,1139543209829400749),(1543,100065759649816),(1544,1080925489059192903),(1545,5030631856400677745807966109155360),(1546,136349643120698),(1547,1139547609419407541),(1548,106115489964177),(1549,963853892805378081),(1550,139101174341777),(1551,1135043455740772441),(1553,1135024764043100249),(1555,1121502421430018193),(1556,138552827412599),(1557,83569729544279),(1558,927827295346475041),(1559,1117024663345487984),(1560,1080949682677350433),(1561,1089975026022015142),(1562,869295894763380881),(1563,626472924476817994559859818664),(1564,626472924476808980763803721880),(1566,131957099815024),(1572,1121523864725553331),(1574,16643973178),(1575,1117012018358452376),(1576,16241336439),(1577,16644980855),(1580,1135035757279698987),(1582,8929197027404717342870),(1583,8929192506212299751513),(1585,9150675002046693490750),(1586,131949382230128),(1587,133054732361806),(1590,9335174031211018780839),(1592,42041886288398863412353415950303043736),(1594,927825093705998360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400066 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9c2ccc60d0f19 0x11722dbc4b10912 0x111c22484070a06 0x16dc22684530082) (w 0xfac278850d0f56 0x7040218067033e 0x270c33643eb801e 0x11760b381651032)) (q (w 0x270c278c5890d35 0x1174281c1551032 0xfae0cf83eb02aa 0xe641d284430ebd) (w 0x12dc1d8848d0912 0x227a1d8c7590ea2 0x10434d844381ba 0x1176226845308c2))) (q (q (w 0x178c3af89c50ec5 0x11743ef83b10bca 0x217439b80430bce 0x55429343b1833e) (w 0x67c3ae885d0762 0xec61f581c100ce 0x10430b8279114d 0x30a22ec44d08a6)) (q (w 0x1a82286c015152a 0x54c286808102de 0xaec1f2821f029a 0x2d344ea85530556) (w 0x2b52286c4e90466 0x185c5788201081e 0x114c230845d0082 0x1176270850d089a)))) (q (q (q (w 0xa960c381830549 0x11760cf845d0085 0x12c424384130315 0x1fc422180408317) (w 0x67c0c5844d08a6 0x114c13c80408317 0x104c24384b1089a 0x19340c585e30f86)) (q (w 0xfac0cf845d0e8a 0x1a4a0c5c1c10762 0x59429384439032 0xfac1d8818b02aa) (w 0x12ec1f289988317 0x104575869a8763 0xec4226845308c2 0x17942f1875f0ec6))) (q (q (w 0x1021d8c737045e 0xfae2268453088e 0x1af406a815b0d35 0x1340aa811702a2) (w 0x21721d8c3b108bb 0xec61d8850d823e 0x27da2c4c40d18a1 0x4840c545b78806)) (q (w 0x16f605b8a328b77 0x62c1d884e10c9a 0x13862dd81c1033e 0x1b845f485430ef1) (w 0x184408f86d9054a 0xaac15d83e5043e 0x8cc2748b4d0aa6 0x2e44058598854b))))) (q (q (q (q (w 0xa9432686670962 0x185c45340438086 0x34434942a5823e 0x178c32a40d18162) (w 0xfac05c840d0db2 0x114c230804101a2 0xec42dd84e10086 0x10e0cf81c10316)) (q (w 0x34608b80d50d1d 0x197a258c04d02a2 0x5942588119023e 0xec4021815502be) (w 0x10e0e0819f0316 0x269c24483d513e9 0x178c3e487d10752 0x1d240e088030bca))) (q (q (w 0x1f020c5c0430f82 0x4840c543b19006 0x15dc28b848a8317 0x1f243e8826b0826) (w 0x1d2440185e50bc6 0x203450244b18cae 0x46c36582f709c3 0x195c25880b70162)) (q (w 0x67c3b081c10316 0x62e02187c10e92 0x1b2c3438b7b07d9 0x62c0aa815f02ce) (w 0x10e0cf80430ec2 0x128435488c31515 0x10345d6848701ba 0x31442d1818b8f56)))) (q (q (q (w 0x67c117861d1036 0xea41d38bd8845f 0x12dc1f2848d0912 0x151410b43ed8976) (w 0x16662a287ca8963 0x12c406e83eb081a 0xfb422984610082 0x704033819f045e)) (q (w 0x151c3c640678086 0x162430e422f87ca 0x1fc402080dd088e 0x8bc5a5844d08a6) (w 0x10c0e0819f1006 0x12ec1f28bd8845f 0x304a1f5c5470a8a 0x1f2c20681fd01ba))) (q (q (w 0x8bc02a85470a8a 0xfaa033c0670086 0x67c033804108a6 0x2f2033c043045e) (w 0x9e418f850b01f2 0x1874628826b0822 0x200c32684c701c6 0x1ad21f5c0670382)) (q (w 0xfb636c85e50a8a 0x12c636f81dd0f95 0x12c2285c5e30e79 0x10c1f583ed0a8a) (w 0x7642bb43eb80ce 0x184427485990552 0x46c46184e083b3 0x2c405c81d90eba)))))) (q (q (q (q (q (w 0xfac11783ed016e 0x10c0e0819f00ce 0x766250848680cf 0x110a117c1551129) (w 0x8bc1f5c85d02ca 0x10c0cf852702aa 0x1a3a117c06702aa 0x117408b815f02ca)) (q (w 0xcd21f6c00b0116 0x22e0cf80430116 0x26f4083890f0205 0xa7c0a881ad00fe) (w 0x2dc05880ab16f6 0x114c41982ab0116 0x19c11783ed02aa 0x22e2d1819f0086))) (q (q (w 0x1b1a14fc2a50081 0x1d74326815f16f6 0xfb40aa829f0116 0x67c0218067045e) (w 0x22e0e083b100cf 0x22c3a485e50735 0x1c5a021c0670086 0x19e0cf876514d6)) (q (w 0x207462980e91759 0x19e02187bb00ce 0x190a045c0430c89 0x22c40e81c18106) (w 0xba43a6408b80ce 0xb9214fc043045f 0x2f40d6828501f2 0x104418f82790552)))) (q (q (q (w 0xa7c63180e304d6 0x1d34053808b0cd6 0x19e021819f00ce 0x8cc045c5450e2d) (w 0x122425086cf0cc6 0x2fbc2ef83a90fb6 0x1e5205ec7650e9a 0x122c24683a5113a)) (q (w 0x2fbc20e8413090e 0x10c3e980bd0cd6 0x2dc2033c067033e 0x1b7c5e48c530dba) (w 0x1d943a686cf05ee 0x2acc3e940bd833e 0x22c36782f7014e 0x1d34117811d017a))) (q (q (w 0x43c0cf80430eca 0x16f4335408b80ce 0x2f603380430116 0x2f2462986e70aed) (w 0x19ac05c80b7017a 0x10c3a680670116 0x67c57c87648117 0x2c408d86cf05ee)) (q (w 0x1d34090866b016e 0x1d94033808b0c2a 0x19aa033c19f0086 0x1a2c5bd808b8a5a) (w 0x5540af81670d9e 0x67c021876500ce 0x19e0b488188087 0x236205ec2f90b71))))) (q (q (q (q (w 0x10a07cc1c109c6 0x31c51741c18a7a 0x9e605d8a5e845f 0x6d602185410369) (w 0x2bda14fca031581 0x8bc39e42a58502 0x1d1436c83a71152 0x24a43aa422f814e)) (q (w 0x10411784c685d3 0x1042298b3b033e 0x1224209840d103a 0x8be0da819f090e) (w 0x168c3ae80bd0f8d 0x8bc246861d189a 0x67c48480bd833e 0x15d4216882c866b))) (q (q (w 0x1b621cdc26b152a 0x29c246839b01f2 0x103427189f481f3 0xcd405e80a701f2) (w 0x1d7205ec1b5045e 0x187440d85a30316 0x67c0da80bd1212 0x1f2a05ec0430a82)) (q (w 0x2f402180f98a7a 0x37451482168317 0x12345b08041175a 0x2f6206ec487119e) (w 0x1dc430883a714b6 0x199c201840d0082 0x6345d141b5833e 0x10422981b5031e)))) (q (q (q (w 0x67c25880dd081a 0x2f42ee8add130e 0x16205ec6df0316 0x2f202ccb770bbe) (w 0xc1a05ec0430a7a 0x263206ec11d1792 0x20020c5c61d014e 0x4840c541b58a82)) (q (w 0x8be5e486d88317 0x1f2c629818b0179 0x1cdc5cd87628317 0x62a183c75f0eba) (w 0x2df20c5c0430a7a 0x3741174335816e 0x14ea06ec4530bba 0x31c0da86eb128e))) (q (q (w 0x4742418403086e 0x12dc246822f00aa 0x2f406e8add08a6 0x1b7c0c5819f0086) (w 0x100c246848281bb 0x1542db8434836b 0x1ad42f286d8845f 0x2f641b7822f0737)) (q (w 0x10c29f80dd0cce 0x67c0208453017a 0x1b7c19a88ff103a 0x1e5a05ec0bd0316) (w 0x70405e40dd8bbe 0x59c0b2866c817b 0x140c06a89c30317 0x149c0a683eb02aa))))))) (q (q (q (q (q (q (w 0x59406841c182aa 0x13422e815102be 0x57c32f422f82aa 0xfae42e81190763) (w 0x55421e81c1045e 0x19e205ec0bd033e 0x70653e86bd02ba 0xbaa117c0e31759)) (q (w 0x2c2a175c32f152e 0x48451d43ed800a 0x10d62a186de883b 0xd3e1a9834f0889) (w 0x116c15480d505c9 0x6440c68183030e 0x11760718b6c8887 0x1eca258c0e71559))) (q (q (w 0x35c11b44c7969a 0xdfe070837e89c3 0x2bb2271c0d31279 0x25142b945038242) (w 0x223a29dc5d513de 0x4c5af45898192 0x2c722dbc35506a6 0x1aea2dcc8db03f2)) (q (w 0x1cb22ddc69902b2 0x7c22445bd8b4e 0x59c34240238046 0x12e601e84b88b83) (w 0x17863af81650d55 0x1f3225bc03d096d 0xf448d45bd8b7a 0x17be01e89fe8bd3)))) (q (q (q (w 0x1d7230ec4f71649 0x19c231dc7650b46 0x16c4391463f846a 0x16c439646458f1a) (w 0x2cc402464b8f7e 0x1f042d8872e8c9f 0xb644d989968cb7 0x1a462d187c08ce7)) (q (w 0x13b234ec06f0029 0x168c36744ed85ae 0x22ba352c8c305ee 0x2cc2bb46a7807a) (w 0x1f4a36dc44716be 0x18c43b046918d22 0x62c27846dd8c5a 0x1bae314879489e3))) (q (q (w 0x249237ac6290e01 0x2cbc3aa470f8c52 0x19a633487608e23 0x1582389c3231565) (w 0x17b2280c501148e 0x1e5a28ec51d0c42 0x14b434945ed8c46 0x1cfe1558b4c8e33)) (q (w 0x1d463e081a50e5d 0x54226ac03d09a9 0x1b2a3acc0d7034e 0x5fc0a9477382be) (w 0x734176417f829a 0x1e0e2628c368ef3 0x12ea3d9c15f1139 0xf440b44bb807a))))) (q (q (q (q (w 0x12d601e84b48f73 0x10ea259c03d0965 0xf421b443b807a 0x1efe01e8828886f) (w 0xf3a1e6c03d0799 0xf41e843cf807a 0x1f7e01e88de87a3 0x2a1a3f3c03d13a9)) (q (w 0xf457147e9807a 0x1fc601e8b4e8fdb 0x2d2a1a5c03d0695 0xf45f447f3807a) (w 0x200e01e8b968ff7 0x32402c03d140d 0xf4511400d807a 0x202601e8a30900f))) (q (q (w 0x55a0cfc03d033d 0xf405e4157807a 0x10e01e8042817b 0x1f6201ec03d0ee1) (w 0x18b431187d10286 0x282427b89cc8ee3 0x50c0ca84f705b2 0x9061aa824089ef)) (q (w 0x27442c5852f06d6 0x9a4217435590fa 0x20362018a5c9017 0x10ea409c403086d) (w 0x16344f7443b8806 0x206e2a08584902f 0xf3a40fc06d093d 0x8dc2c2482987ce)))) (q (q (q (w 0x20ce14382de905b 0x21161618ab70ba9 0x182c00682330ec5 0x2d42427cba10e62) (w 0x7242bc00501d6 0x174112809b0536 0xb0c167886d03c6 0x765d0873110ae)) (q (w 0x121242bc43311a5 0x29b42eb448581d6 0x151c3c94863854e 0x1c7c436486787ca) (w 0x1614433855290d3 0x139c30c860b001a 0x2e843988763075a 0x19443dc88348aa7))) (q (q (w 0x1d8c00685850516 0x18645d087310c16 0x1134469846b0d5e 0x1ee443485ce8f73) (w 0x234c23384ff0ba6 0x1864305800d0b0a 0x1cc43b182c90a96 0x77c43645cf9742)) (q (w 0x182c00685850e3e 0x1ee630c8ba10e62 0x1ee42ce85471651 0x182c00685850f02) (w 0xeb454282c90c32 0x154a2cecba10e62 0x16741458651044e 0x2e843988763150a)))))) (q (q (q (q (q (w 0x77c2e7455391a6 0x342c282c90aa6 0x2e84398860b0ec6 0x1f422a9cc530c32) (w 0x342c285530a82 0x1cc430c860b0ec6 0x38c32a45539742 0x1cc407488d28b3b)) (q (w 0xa044e445cf9742 0xa8c153854104e2 0x2c5d087310b9e 0x60c13c81fc8f73) (w 0x1e0446981b30f72 0x2e8439885cf054e 0x234c075859c84f3 0x1ee61f283ce8b3b))) (q (q (w 0xa6414b82b703f9 0x9e41618271000a 0x7f64698ba10e62 0x2e84398859d0551) (w 0xa5e25e84fe84e3 0x60c469854708b9 0x1e040fe82710366 0xfe20fecba10e62)) (q (w 0x82c1df829b105e 0x1dc02e801d044a 0xccc113823d0d12 0x186430585410fa2) (w 0xb3c35781650556 0x21b40fe81e30aa6 0x1cc413c82cd0586 0x147c2a388d31742)))) (q (q (q (w 0xb3c35782ab0c32 0x154c5d0873104f2 0x2e143e8401d98a6 0x6fe0df820e83fb) (w 0x234a138c6030fb1 0x1cc42e7801d18ba 0x280c5b542799742 0x43c175429b800a)) (q (w 0x1d2c17c843f02a6 0x154c30886190c16 0x173c469853f0536 0xbe65d08731003a) (w 0x1cc42e7801d1581 0x17345ba43f99742 0x54c4d5847d1612 0x741fc843f1616))) (q (q (w 0x2c145d087310b9e 0x1e0413c87b718a6 0x9e617c87d911a6 0x234c13c853f0535) (w 0x2e8439885cf003a 0x70e0e184f284f3 0xbc428d85eb04e1 0x6fc00b4271891a)) (q (w 0x2e8462f8730802f 0x6fe469801d0b9e 0x11241b8873f10c5 0x1c542a98ba10e62) (w 0x9e43e885cf003a 0x1f217cc8d318a6 0xf8434488ff073e 0x1cc430584bb0fce))))) (q (q (q (q (w 0x234c13c87d11742 0x1cc40368643037e 0x1edc17c8b051742 0xbe6629878111a6) (w 0xcc413884dd0a9d 0x154c30c860b0426 0x1c5413c87d1109e 0x6fc25b87c3003a)) (q (w 0xa9a0dfc2f90c16 0x11242eb838714da 0x1f4438a85530e7e 0x173c13c88d318a6) (w 0x765d08731003a 0xf9400e844d0975 0x9e43e881bf0f26 0x244c32a401d8c16))) (q (q (w 0x1a2450f8067022a 0x57c0b386af0d9a 0x154c2e7801d02ca 0x195200ecba10e62) (w 0x287c489814d022a 0x1ec03a8654837f 0x9e61f084b284e3 0x1b340b381bf0d11)) (q (w 0x5540b286af02be 0xbe600e8baa837f 0x302c3e583a90ad1 0x34c296865486e3) (w 0x1b3434481bf019e 0x5940af81670d5e 0x89c33887c2837f 0x7426a87d71622)))) (q (q (q (w 0x35430d873106e2 0x20c0b187150d5e 0x14b41ec868900da 0xdc60df876302aa) (w 0xfe606980cf0ca9 0x1a240aa82711431 0xdc41fc86af02c6 0x4dc0478bb2897b)) (q (w 0x139c57985f289e7 0x1f4415a85c704f2 0x309c3118b2d0fae 0x21b43ec8c0b04a2) (w 0xbc418683090622 0x1c54194801d09e6 0x1094553879300fe 0x1e8c398814f1692))) (q (q (w 0x2d405480df0162 0x58c34484bd01c2 0x5541b883f90d5e 0xfe203fc1bf0ec6) (w 0x57435786890cde 0x55403f86cd02b6 0x1fc0aa814c80ff 0x1a2408f82708153)) (q (w 0x54408c86cd02ba 0x1fe03f81550152 0xe943e8860d0f25 0x1edc4ad87cb12a6) (w 0xd84226807f0f02 0x2a620f8c0b0852 0x7f20dfcb850f25 0x1f2c1d287930a7a)))))))) (q (q (q (q (q (q (q (w 0x7f6304844d00fe 0x1f42138c5290c05 0x1fe429e86af0ab2 0x161213cc7810f6e) (w 0x150c0df430d8a8a 0xc4430185250fa2 0x302c304844d00fe 0x9e43eb41bf8f96)) (q (w 0x9e63c087b7160a 0x7a413c85291639 0x2c8c2a287cb0e2a 0x1f2c53c81bf0ec6) (w 0x1fc05481fd1816 0x2a42a687ca8153 0x6fe19188048153 0x180a01dc3930075))) (q (q (w 0x101c1b585290b72 0x1e044ac84830912 0x5c40a641fd8f6e 0x18a43b887d684f3) (w 0xfe6415880086e3 0x1cda212ca671131 0xa0c30044bd814e 0x7fc10280a089e7)) (q (w 0x182c30485648a3f 0x15462a884148a9f 0x1b722a9c6311191 0x2a4c38e45658a7e) (w 0x1676318875d0ec6 0x6740cb819b0aa5 0x173e31887528b73 0x1d7a2f5c6310eb9)))) (q (q (q (w 0x13d433245f38c62 0xc1e31883068d9b 0x1d8a38ac6310e39 0xb0c2a947718c62) (w 0x153a3d1c59d059a 0x18c43aa454f8982 0x17d458046318aca 0xb3441b45f58b16)) (q (w 0x15c413d80bb0aa6 0x1e8c45c89dd1162 0x25c445c85d30556 0x183c36e85410b0a) (w 0x14c42fa87a390b2 0x14f445c856513ba 0x7fc3d145f58dba 0xc1c2c589730fb3))) (q (q (w 0xe4423385f50ac2 0x22e44ee835f06c2 0x1b742a085850a7a 0x15543d143078c1e) (w 0x27744ac85fd127e 0x15562e785b90dba 0x15542c58b9b0ee1 0x17ac45c89dd10b2)) (q (w 0x15042c2853d0be6 0xc1e183860f0dba 0x17241c888870bf9 0x173c2dc88b90ac2) (w 0xc1c28d89cb0dba 0x1f642ff455593ba 0x156e36e855b13ba 0x1726305860911ed))))) (q (q (q (q (w 0x21642e483250e29 0x17342f587710982 0x14f42f985790b16 0x156c2cb86dd0a82) (w 0x22e4183851b0aaa 0x14f4500430793ba 0xa3c1fa841f064b 0xc1c3f586dd0aca)) (q (w 0x2a821fac5b90b9e 0x17f42f984030af2 0x182c304853d0906 0x1dc41fd83bf16b2) (w 0x1b742b283ff06aa 0x17ca1fdc8b913ba 0xbc429e8b9303c2 0xffe42c86dd0c12))) (q (q (w 0x1fac1fa83fb0bd5 0xc1c1c585b90b9e 0x12402b83c6860f 0xf1e037830c8093) (w 0x180a1facb290ba1 0x14f4500852f07fe 0x2774243810f0aca 0xffe30785410b0a)) (q (w 0x82c0a7824f16c5 0xeac02b804b00a2 0xfdc0bd404b88fe 0xa400d8151072e) (w 0x63c07283ed087e 0x12c245811f0242 0x167430e82cf0aa6 0x16142cb85f90556)))) (q (q (q (w 0x14f42a085d10bae 0x128424e85650c1e 0xffc4ac84f5116e 0x277418385cf0b72) (w 0x8ac2ec401b90b2 0xa618389dd1776 0x1b74201801b1171 0xffc4ac84f50cca)) (q (w 0x100c45c85b90b9e 0x12e36e830713ba 0x277445c83070d99 0x16e41ff89590036) (w 0x277445c86dd0b9e 0x17ac2bc854e8037 0x22dc3b885f30ba2 0x277429288b9060e))) (q (q (w 0x130426f849080af 0x2af42f584070ee2 0x15c27384f506d6 0x182c29785250be6) (w 0x16e445c804b0dba 0x15e00d89dd0b9e 0x1dc42bc8aa10be5 0x2af42f58b090a7a)) (q (w 0x182427a8ac512b2 0x173c2dc88b90c16 0xfec2b0420b93ba 0x14cc30181ff0bd6) (w 0x93e4ee835f093a 0x175c03c80e905bd 0x14f41c18b010892 0x159430181ff0ac2)))))) (q (q (q (q (q (w 0x64c0148307116e 0x27741278ac506c2 0xb7e2dc85cf1172 0xfe21f6c5f90ba1) (w 0x280c20a864301d2 0x175c2c282ab0b3a 0xc1c45b860f0a82 0x15bc1fbc9dd1172)) (q (w 0xb7c23e83ed0bfe 0x16e41278ac506c2 0x277445c83070b9e 0x11f41fb424f90b2) (w 0x187413788590932 0xc1c45b824f0aa6 0xb7e45c89dd0052 0x98416f870b0bf9))) (q (q (w 0x93c2a9861d0e2a 0xa4305860910b2 0x15c10588b70ee2 0xc1c36e804b0036) (w 0x5200dc9dd1172 0x18c2014c00f0026 0x16bc5d5401b8036 0x15e00d8baa8097)) (q (w 0x2ac41788bc50e79 0x181c35086c102b2 0x175427a82ab059e 0x2e3c298876b0ba2) (w 0x1cf20acc61d182e 0x162c633879317ca 0x14fc00d875502b2 0x1c8c1908baa82b3)))) (q (q (q (w 0x14fc0ac86450eaa 0x20940d5420b8036 0x162c29d85710ae6 0x14f436f888502b2) (w 0x14620acc53f0416 0x14ac41c893f08f6 0x139416181d5171e 0x226445b858b0ae2)) (q (w 0x25ca105cbd90afa 0x6c1198b39055a 0xaac26486150eaa 0x1b9c383424f89ce) (w 0x132444c88b7049e 0x5660ac87910416 0xb243d2861f02ad 0xcb412b87a7068a))) (q (q (w 0x55e0aa80410302 0xb24577866f1091 0x1e9c310819f0e0a 0x1e840aa8181065a) (w 0x2f0a0abc04102ae 0x5743618155095e 0x82e0ab8c1b0cfe 0x212402680670301)) (q (w 0x57436182110416 0x5540ab8c1b0cfe 0x22040958ac88417 0x9e40a880190302) (w 0x1d5c361820b01a6 0x5540b3815d1836 0x1f7a0abc1570cfe 0x364428420b891a))))) (q (q (q (q (w 0xa1c170424f805e 0x2fc09c42ad8b9a 0x1e7c2d9872c8273 0xc1e1418a5285bf) (w 0x2892196c3ef0971 0x20cc2eb43ed85a6 0x2b6c40b43f78ba2 0x2264587876e87f3)) (q (w 0xffe2bc86d287f7 0x226223fc2f113d5 0x189c4d04491961e 0x68e0cc81a28933) (w 0x1c6a257c2b11409 0x188c40444b9814e 0x14ce479814c8a33 0x67a29dc9c70035))) (q (q (w 0x63412c454f91aa 0x10344b44259831e 0x81c2fd85388aa7 0x15562d68bcc8a73) (w 0x156e33682b50d15 0x1a6222bc4571329 0x16a400e4565953a 0x16e61c884fe8b3b)) (q (w 0x180a2e4c453096d 0x11403445cd8412 0x1a6019809f0142 0x1e041b589e30f95) (w 0x18322e7cc0b0f6e 0x9c41b545d988a6 0x1edc251848684e3 0x136c30645eb8f02)))) (q (q (q (w 0x1f443c98511158a 0x1fc3e58953074a 0x173c211856906ca 0x1e043db84a30bd6) (w 0x7a62a281e88947 0x1a2226dc0310211 0x120452245cf900e 0x11222f5c4a10152)) (q (w 0x76447a837501ce 0x128405487b70bd6 0x2a63e585690742 0x195408d840f03b1) (w 0x5ac2e740a98152 0x1e4c2a8814d00da 0x128c1b08415016a 0x1f2c1d280a903b2))) (q (q (w 0x2a608c85690732 0x1d0c250887904e1 0x12842118b328237 0x12843e5811b0c02) (w 0x122208dc0a90bc6 0x4643e584a10a22 0x108e21185fc84e3 0x762251c60d0e91)) (q (w 0x128413881190846 0xe840f48b1c84e3 0xc54138836b0a52 0x128443c87cb0236) (w 0x46e05485e30e86 0x105405a80af0211 0xdc58782dd107a 0x2b1c27d836106be))))))) (q (q (q (q (q (q (w 0x1c4a01bc3610e86 0x161429e87490b02 0x1f2c30a86090a8a 0x179c420831105e2) (w 0xc4c08c81d9006e 0x21e405485e30236 0xde25086030942 0x1f2c01b85110ad1)) (q (w 0x2a62748318806f 0x282057c44d0c19 0x2a3c04d410982f2 0x59425d411b83ae) (w 0x12dc5a0843683af 0x1acc2ed86ae83d3 0xc4e42b8baa84e3 0x2eac18cc3230979))) (q (q (w 0x59463a43238036 0x1f541198766882b 0x2da4314800c8847 0x144616282bf0e02) (w 0x1f1a2a8c5dd1755 0x1aea2e7c7450bbe 0xd9c13145db9232 0x2992131c5b50592)) (q (w 0x17b22f5c1c50ef2 0x26522f9c6eb0286 0x26a43a745f588aa 0x18764a484ba8c0f) (w 0xca437f8547177d 0x183c006461f814e 0x29c5ca871b0632 0x29c39e85470c3e)))) (q (q (q (w 0xdee220837a8633 0x1e443cb8a1d0f1d 0x1c9c17885450a8e 0x10bc11f871f067e) (w 0x25fc0d685790502 0xb242da82a70546 0x5141124441833e 0x15e450e429d853a)) (q (w 0x1e3c14e8a3f1392 0x1e5c17881f90a8a 0x1c7c1a2833f0e4e 0x11040cf82c9047e) (w 0xc645d5429d8f22 0x163c393859d0c3f 0x27243c68b8f0b2e 0xa740cf82c9035a))) (q (q (w 0xa042dc85d28b1f 0x90c438859d908a 0x2cc3b582c911ae 0x7a22dcc19f147e) (w 0x10343c48aab0b5e 0x5d40938133090e 0x204a099c155063a 0x1e2422685710b5e)) (q (w 0x4cc21288990b16 0x29461985450dbe 0x16e41a2833f0f1a 0x235c3b5829d0b1e) (w 0x1104063819f0592 0x7fc28441338a8e 0xf020bac1eb068a 0x7fc217429d8b16))))) (q (q (q (q (w 0x8ec1a281eb04fa 0x16120f5c2c90b6a 0x4ce18c8133001a 0x235c2c181750475) (w 0x945fe81730592 0x4cc1648a3f0546 0x940b981ea804b 0x11ca012c13311aa)) (q (w 0x150c36f842507f2 0xe442c58241032e 0x74444c834501ea 0x18b40994175973a) (w 0xa9c0ba8a6483d7 0x116a0bac2c5032a 0xf0606f877d0b36 0xf04151825d03b5))) (q (q (w 0xcfc4e482f10bf2 0x6b40d881c50b0a 0x1d242a187c902ea 0xb1418c81eb0f22) (w 0x4cc46a813317fa 0x71646a813282eb 0xd5c18782ed0ca1 0x151c5fe82e71626)) (q (w 0x5d401281330f22 0xd5a012c1c50592 0x18b401241759486 0x165c5fa40258266) (w 0x28fc1c88a6c8267 0x7161348bd507da 0x7ae15f80a50681 0x7ac1a2824d085d)))) (q (q (q (w 0xb1629f8024857f 0x1a2a173ca3d033d 0x160c37a42ed8c52 0xf060a18855117a) (w 0x161416285f30019 0x942a080250632 0xb161788a8a804b 0x19e40b1821f1279)) (q (w 0x12ea1fcc1550006 0x15643ca442f88a6 0x142600d861e8883 0x136e1678b0f09b5) (w 0x88a203c40711dd 0x22c22acc3610b2a 0x17743e5858f8dbe 0x1cdc2f2875e8b73))) (q (q (w 0x188622980408c3f 0x15d2318c6df16e1 0x1a122c8c5910816 0x1712322c6770bca) (w 0x205415586110c12 0x2fbc2b986210af2 0x67c3e586df16e2 0x10da32ac6090b72)) (q (w 0x100c5f786110c42 0x1b7c5b88be70aee 0x18242dc819f0f96 0x16443e546558caa) (w 0x10ac0c645918bba 0xaac158861f17da 0x14da2e2c5c50bba 0x274449f83bf12e2)))))) (q (q (q (q (q (w 0x17743e588b10b16 0x85c23b8bec8ccb 0x19140b381630c3e 0x21f43008ac3051e) (w 0x157e2af83bf0bba 0x239c0b2810d042d 0x55448e88650c3e 0x155c29b82090bba)) (q (w 0xe3c2af85930bee 0x1f2c1df836b0716 0x4321dfc5dd10fa 0x24c410b410d85ae) (w 0x2fb4188810d0c12 0xe3c1c585dd02aa 0x1ff430f410d86d6 0x2ec40c08453021a))) (q (q (w 0x1f2c308860906d6 0x180c4ba887d17fe 0x4362ee85fd0af2 0x18442b481210b89) (w 0x182449882170bba 0x114c0aa8bef17fe 0x2c5c244818117de 0x15e408683b504ca)) (q (w 0x1f2c1df86030bfa 0xe6a086cbef0bba 0xe6e489838f8cde 0x195433285910219) (w 0x1aec2f286c8821b 0xe6e474839a876b 0x574322815b042e 0x21e408643bf82aa)))) (q (q (q (w 0x17741df83b50942 0x94416b833c821b 0x42407b813e867b 0x2e8c1258209186a) (w 0x180c3008593067a 0x177425087cb0622 0x16c55383aa81ef 0x1d412c406180c2)) (q (w 0x264122825500f6 0x2e8c01980610142 0x4642b489a30182 0x1f2c139815501ee) (w 0xefc1da84a110f2 0x3c40a640a18bba 0x144c4328119008e 0x19140b3861f0622))) (q (q (w 0xed425081550142 0xb8a023c5dd077e 0x144c3008be3050e 0x85c0b2861f0622) (w 0xefc1da84a1008e 0x4342ee81550f96 0x19bc35a40478caa 0x3de47489130143)) (q (w 0x15c2084c3710035 0x17cc00d410d8b16 0x82608a857e827f 0x1172068c0d1043d) (w 0x18bc3894245800a 0x8460b4821084ab 0xcb212cc3290c91 0xb24288432d8c5a))))) (q (q (q (q (w 0xdc61e0801a867b 0x24121b4c3690ab1 0x18a405e43ab814e 0xf061a78a4a817b) (w 0xc621a7c34f1651 0xe8446d445d945e 0x155e2d284d48a23 0x171a2acc5ab0871)) (q (w 0xd6426d455f8c4e 0x136e00d86a686b3 0xcc2175c0a705d5 0xdea198c32b0036) (w 0xd741b4437b804e 0x2f62da80bc86bb 0x24d21b4c6270801 0xb0c24743298652))) (q (q (w 0xa6e071829a891f 0x136a1acc0d906b1 0xb4400344db897a 0x1bbc2ba457f85ae) (w 0x17ce08c88e48b8b 0x18be30a8609122d 0x15a409e80610775 0x64c08c84a102d2)) (q (w 0x4f6315864480c3 0x64c5f7839d00d2 0x1a630a88c70b0a 0x414034838b08e1) (w 0x34c32a8bff008e 0x6bc11240698b22 0x18ac2c241af810e 0x1a40b78645035e)))) (q (q (q (w 0x18bc23f8061018a 0x11c30a819303de 0x164400280030bba 0x19545ff8bef0562) (w 0x2fbc0b7813c80c3 0x12842e6891c80d3 0x140348103018a 0x100461e406981a6)) (q (w 0x182431086670a82 0x161209ecbef0866 0x2e8c23f813d00d2 0x11c30a806105c2) (w 0x164419584330bba 0x19545ff8bef0562 0x8f42a08c3c80c3 0x191431583330b0a))) (q (q (w 0x18543048061005a 0x19545ff82b1008e 0x24e42c2406197de 0xdac5848c3d169a) (w 0x24023861512b2 0x67432a8bff0562 0x1a62ee87cb0b26 0x18843088bbd14b9)) (q (w 0x14fc5ec84330656 0x4f61af81990a6e 0x18242fe848d096d 0x1a409e87cb0b26) (w 0x1842c985750806 0x1f2c5f785910c42 0xcac21985dd008e 0x1862ee87cb0b1e))))))))) (q (q (q (q (q (q (q (q (w 0x100c5ff870d042d 0x17743e5858b0aea 0x15b2034c65500c2 0x15d209ec2af0c12) (w 0x13ac09e85791026 0x85c064806917de 0x10cc3e5861100c2 0x18e2030c65517fe)) (q (w 0x1b5c36c803f807e 0x1bb401f86b480d3 0x191201fc0690bca 0x185411c822d105a) (w 0x15a4028814a80d3 0x1b641da811d02d2 0x1d0208ec2f30602 0x27ca09ec7ad0bca))) (q (q (w 0x179439c41af88a6 0x1a401f42398eee 0x1824197833303e6 0xfe11c813d0c2a) (w 0x85c01f811d065d 0x31c06480cb019a 0x18242018413035e 0xfe15887cb0c2a)) (q (w 0x114c01f83ff0ae9 0x177402387cb0c22 0x2ffc5f782b100c2 0x17743e5858f0caa) (w 0x19543868bfe807f 0x15d415a83fe80c3 0x2ffc3e5861117de 0x20fc20184550caa)))) (q (q (q (w 0x17743e580610806 0xb5c1688ba280c3 0x94c3f38c3c80d3 0x32e1a0834517da) (w 0x22f424689831879 0x114c065806910ca 0xe6c32285b917de 0x11c030821702e2)) (q (w 0xfe01f861f0bba 0x602023c1250189 0x1f2c32a803f0c62 0x1a6037821480c3) (w 0x1d32065c629033d 0x12a43d240cd83a6 0x14e450080cd081a 0x14bc298833d067e))) (q (q (w 0x14f43e687c50a36 0x941e485410e2e 0x1fd2066c2e70d16 0xe643d282650bf2) (w 0xcf419f83cd0952 0xc6c29e86df0f8a 0xf9c1e485410e2e 0x47617380250d16)) (q (w 0x484321894d0969 0x12742508065009e 0x303430182c7091a 0x14f40aa8193061e) (w 0x67c1b887bb0a82 0x2d54012868b07ce 0xeaa027c0cd05ce 0xcf408e8a650342))))) (q (q (q (q (w 0x1f343a68b55009e 0x1c5c18d82e70a7a 0x23ec01283c90a82 0x183c01283c90636) (w 0x14f40cf870f0e2e 0x67c1b881730a82 0x13e065854f05ce 0x1961138b991169)) (q (w 0x1d32065c30b1425 0x17aa066c7490c4e 0x4760ca804f0592 0x474092c263009d) (w 0x97a0cfc3450b06 0x1c7c101858512e6 0x183c02782c90332 0x30e417d4199844e))) (q (q (w 0x6be02782c90dbe 0x67e02782c9033d 0x6b40d780e9054d 0x2c4a0d7c04f0592) (w 0x1c7c2a281af0266 0x94037858502e2 0x1a1a0d7c04f0592 0x6be30781af02e6)) (q (w 0x3d41c8842508e5 0x22645ce8adb054e 0x49417d81ad0dbe 0x16d41b3871f0a8a) (w 0x30e207ac04f0592 0x143c53941d3884a 0x2e741c8854903a6 0x941e48a651132)))) (q (q (q (w 0x13c16485b506ce 0x3a40dd87a083a7 0x11343058025018e 0x2b0414f86328377) (w 0x17e459281bb0546 0x272463681b10396 0x1df407a82c903a6 0x49408e86510f82)) (q (w 0x6ee3168171009e 0x6ec1878199067d 0x18b40d7804f0592 0xc2c1c882228333) (w 0x6642cb8b19117e 0x13c16485b506ce 0x6665fe862d0efa 0x66429d819f17f9))) (q (q (w 0x123a0ccc04f0592 0x6be027819f832a 0x3d607a858b0481 0x1d1a0ddc06f0995) (w 0x6bc09241d38a8a 0x3440141af8e3e 0x77a101c19903e7 0xc3c092820301ea)) (q (w 0xb24328834516aa 0xb240d740f5809e 0x7cc07a811d009e 0x3404e40f58332) (w 0x6be2a28202823b 0xb245ab82fb0b39 0x13c51f820301ea 0x7ce439865083bf)))))) (q (q (q (q (q (w 0xd9c01081af10de 0x77c0e282c90b6a 0x13a0d7c04f0406 0x8fc4c241f383e6) (w 0xd140a281f28447 0x6bc2a2845b0446 0xa9c05981df038a 0x80c02782c9147e)) (q (w 0x13c164863c828b 0x195c48c865e835f 0x21840aa81af10b6 0x940e281250452) (w 0x6b407a804f0592 0x80c36f81450366 0x27241458b26835f 0x51410181af0fde))) (q (q (w 0x151402782c901ea 0x15bc4e441458406 0xa8c1538b6b035f 0xb2401283c901d2) (w 0x7160a28003009e 0x77e25d85ef1845 0x77c11087f11851 0x22540b8861d014e)) (q (w 0x34371809d0e4e 0x941e480f50332 0x2760e281450242 0x1224245856f0edd) (w 0xd1444a805105fa 0x2740b6887700ce 0x13c1648121038a 0x994239409d828a)))) (q (q (q (w 0x26c1c587eb101e 0x17408d83ad0076 0xa2c5ab81250b1a 0x16d41b389c9035a) (w 0x1dc007800301ea 0xd140bc8651028a 0x27402782c9048e 0x8940f1831c8077)) (q (w 0xd140bb803b014a 0xb2412380770ca2 0x2740a280f5009e 0xee07a8199023a) (w 0x176001821b1455 0x28fc0f588710239 0xec0aa834500ba 0x13c16485b506ce))) (q (q (w 0x2c00780f50332 0x5cc346403b828a 0x14f401d405d80de 0x1dc1d587ce80ef) (w 0xec0a1874f00ba 0x13c1648345004a 0x296311800c813b 0x84a04ec1a1013a)) (q (w 0x34052860f00ba 0x94c09285210476 0x68404e8227049a 0x9401d804f0286) (w 0xcfc02e8064801b 0x16d427b8c33057e 0xb2451f80250a96 0x50c05287cf0e9e))))) (q (q (q (q (w 0x202a012c04f0076 0xb242da824d04a6 0x76a02ec03b009e 0x9402e865105e2) (w 0x2943a780770f9e 0x28fc12e803b0286 0xec569804f001a 0x9629e85dc801b)) (q (w 0xee34c82bb0e99 0x2232027c5a71755 0x22c45f189d1040e 0x1d9407d869a80bb) (w 0x10a42cf40658eba 0x1c6c2d8874480ef 0x2f8c10389d0813b 0x1e4422086a0814b))) (q (q (w 0x3ee28d889681eb 0x122a08dc16b0e09 0x217207ec48901fa 0xf245bd88a107b2) (w 0x4961d382b8823b 0x15a0a2c1210a19 0x58c25d4057897a 0x5541fc811c82ef)) (q (w 0x47633c815d0d7a 0x8020bccc110f21 0x66658784390192 0xa0c19382d9062d) (w 0x1c6c2f18730838b 0x65c0cd832683b7 0x18440cc41df833a 0x6663c0844d03be)))) (q (q (q (w 0xd941d0849d14f1 0x302c3e5819903c7 0xdbc3e141998866 0xe840fe41998332) (w 0x1e0458284670992 0x78e0f187ca83d7 0x2c3c10083e503ad 0x1cc4006876303c6)) (q (w 0x3e450b87d10332 0x1f2c304878103d6 0x66622681df1816 0x14c0fc8037062d) (w 0x278c58e860312ea 0x1f2c1d08529093a 0x160430641d79816 0x75c29e8b0f0e92))) (q (q (w 0x1cec22681df0f96 0x128a0ebc1990bc6 0xda0f1cc0b0286 0x302c3e584a10a9a) (w 0x2c742948b04806f 0x122420f805314f2 0x2c720f5c3a90906 0xe84294860315ce)) (q (w 0x8040ad81e283e7 0x1cec22681df161e 0x178c01b86bb03ae 0x7ac0f941d78332) (w 0x1f2c2a281d7093a 0x178c39d81df1816 0x150c2be41998332 0x7ca0ccc7cb0332))))))) (q (q (q (q (q (q (w 0x12744f180530a8a 0xe846058529163a 0x178c3c040538f96 0x286c1e141d78e76) (w 0x276428d85430afa 0x1744141822b09ce 0x165c0cc87cb117e 0x7142ea41e39816)) (q (w 0x2b142ca835d0a56 0x77c60587cb06d6 0xdc0eb80530332 0x11144f38a16838b) (w 0x24fc58e839908f6 0x1f2c29581991072 0x39c0c741eb9816 0x7ce1a78297081e))) (q (q (w 0xea41ab89e70302 0xf0c0eb8b1d0732 0x1514295857d06b6 0x7f660587cb064e) (w 0x1f2c0f381d703e5 0x1bc04d80c283cf 0x285c04dc49f00da 0x7f40c281fb03ce)) (q (w 0xf942c281eb0b96 0x150c193857d0a8a 0xe1c1ca84fb06b6 0x1f2c30a81c5071a) (w 0xf0c0f1819903be 0x79e30885f4838b 0x7ae35d87b30e6d 0x1fc3b188c50e25)))) (q (q (q (w 0x7cc2f181ea83e7 0x7ae24680370c12 0x2ecc06189bd0659 0xdc0cc81eb162a) (w 0x15f424681c50786 0x7942c281df030a 0x14ac0fc86030c2a 0x302c3e581e3064e)) (q (w 0x26a061c7cb0a86 0x244c0ff82050dc6 0x6640f583f70c06 0xd6c2be81c50786) (w 0xe0c30a85450b0a 0xe941be8a170712 0x14ac56280c3163a 0x302c3e581e3064e))) (q (q (w 0x26e0ef81d700a6 0x26c58a81e70401 0x76c0e28199142e 0x25bc223409b86da) (w 0x26c1ba818f081e 0x14c56281990c22 0x2c741d481df03ae 0x16140d2852b0186)) (q (w 0xc9c60587cb0a8a 0xd6c0ed861503c6 0xc3c06d83f680a7 0x11ec2078603031e) (w 0x279a04dc449088a 0x1f2c1d2857d0732 0xd6c029809b142e 0x7141e181d70332))))) (q (q (q (q (w 0x14ac0618b1d0752 0x1f2c60581e3064e 0x178c3b140538556 0x2ed4301409b8e6e) (w 0x302c30a860903d6 0x342a285850136 0x15f41e1861500a6 0x14ac0618b1d074a)) (q (w 0x1f2c60581e3064e 0x7140cc85d70556 0x166432e858480a7 0x178c2dd40c38c2a) (w 0xf0a0c2c03700fe 0x26c0c282ab0186 0x175c02982dd05b2 0x1f2c29e8199038a))) (q (q (w 0x85c4ed8be680a7 0x14f423784670c3e 0x12340298143116e 0x2a9439a409b89ea) (w 0x6162ef87668187 0x6662ee8615078d 0x60204dc09b0049 0x1fd2020c041001a)) (q (w 0x25620e2c95909a6 0x50c12084a110d6 0x14c04d80250b16 0xd9c16d83168137) (w 0x6740cd83c51126 0x16d42508959038a 0xc1a0e2c58b0482 0x14a0ebc19509fe)))) (q (q (q (w 0x9ec26241c5838a 0x137a0f1c10d107e 0x1ecc36341e58c22 0x12fc0f287c10eba) (w 0x2f54161815909ca 0x2ebc02085430f06 0x22dc44c89ef09ce 0x7961b180530b16)) (q (w 0x79e30487110079 0x10dc39580c90d51 0x11ec23e81e7167e 0xfb458c81e30806) (w 0x78e0298611032a 0x1e0c166850f09c9 0x150c020876f03c6 0x113423784670722))) (q (q (w 0x26c246852b03ca 0x7141b180530b16 0x10420689ac83c7 0xd8c246864f13da) (w 0xefc0e2835f00c2 0x14c4b981e3076a 0x2e745d7876e83cb 0x71410b81e50b16)) (q (w 0x796029897303c6 0x104c0f3c6df0219 0x79424882cf04da 0x26c0f180610346) (w 0xd8c1af858b0482 0x12840298973038a 0xb64250831683c7 0x17ec11580530f06)))))) (q (q (q (q (q (w 0x119c4f6804083cb 0x55428f89bc83d7 0x7ac197869a83e7 0x79418a830f03e6) (w 0x1824237838b0726 0x7141b1848d0c2a 0x7960f182ab05e2 0x187c2a1889d02b1)) (q (w 0x1824197848d0ec2 0x147c0e041598c2a 0xbc404d815902aa 0x22dc1ca838d0556) (w 0x27bc3c1830f062a 0x17ec115858b03ca 0x78c02981c506c6 0x78e1c8889882b3))) (q (q (w 0x14c0e28159173a 0x1acc2ef869882b3 0x5a60b48b8c838b 0x7142c081650309) (w 0x1d841f28754830b 0x10423387dc83cb 0x7ae029836d00b2 0x1cf20f9c3a915d1)) (q (w 0x1ee43ea40dd81ba 0x177c3dc874883f7 0x55450c41fb83f6 0x12343a481fd913a) (w 0x7f43ea420180da 0x26c24682010bbe 0x129c0fd806d02b2 0x7ac1b0835f0136)))) (q (q (q (w 0x17742a1815901ba 0x150c2ee41fb82b2 0x198a100c15903fb 0x2182101c7670846) (w 0x12cc0aa844d17aa 0x15142c28203113a 0x177402986150c12 0x177c3688a2d07ca)) (q (w 0x177c3c387bd0936 0x37404d81fb091a 0x28b2101c1590402 0x642102c0dd113a) (w 0x218447489130cde 0x57439b81c50cee 0x8140aa815f02b6 0x1cec3a1849b0d76))) (q (q (w 0x26c24682010406 0x1cea101c1fb02b2 0x712102c7870bbe 0x56c3b3820785b6) (w 0x150c06e889d02be 0x123424d86d10406 0x81404d8a2d0bba 0x86e0ac85df0f7a)) (q (w 0x86a111c0f10be5 0x1f7402041fb83f6 0x37210dc36d00b2 0x28b42468201113a) (w 0x1cda04dc1590136 0x8060af815b040e 0xb642e18a911811 0x80435d82d305b6))))) (q (q (q (q (w 0x1b6403a8096840f 0x4dc06980cf03fe 0xd4111805f020a 0xb7416a86771812) (w 0x1cdc0c2816708de 0x1aec24d8119040e 0x81404d81550402 0x80c0ac81fb0e86)) (q (w 0x17e1f28748806b 0x6740cb819b1811 0x17742a18058812f 0x34c00c815080b3) (w 0x16452e401982aa 0xd430884830806 0xe842358041089a 0x177404b8205161e))) (q (q (w 0x102c53f841a80b3 0x177402c843308e6 0x28b204dc053006a 0x14f451a815987ca) (w 0x1134304800d030a 0x177402c854301ba 0x61437c80c2830b 0x17742a1809b03d6)) (q (w 0x1a3202cc059038a 0x2c1204dc6770bbe 0x16402082650742 0x8142ee803500a6) (w 0x6242bb4059812e 0x111c2438b5d0162 0x9942068a450752 0xc4023810a830b)))) (q (q (q (w 0x7ee28b85dc808f 0xe643f1802502b1 0x962ee83a501ba 0xd6406c82cf008d) (w 0xdac0f58024808f 0x25c0fd841b004b 0xe941d08053040a 0x102c01241598bba)) (q (w 0x14c102809702b2 0x962ee83a50742 0x94308880d0905 0x1640c2804108aa) (w 0x14c01a85dd040a 0x150c10d4097838a 0x14c2ee8059012e 0x5660c88c08812f))) (q (q (w 0x4120ccc199093d 0xd2a082c02d02de 0x7ae3f183af0692 0x244c04d86e30331) (w 0x1640c280410a7a 0xd404b85dd040a 0x173c0fe80dd00a6 0x6340c7815880b3)) (q (w 0x9458b820500b2 0xd42448121006a 0x93c22d4025804a 0xc5c09281270256) (w 0x9b450d800d17b2 0x30f42448b1709ce 0xb741aa83b9173a 0x2f8c237846d161e)))))))) (q (q (q (q (q (q (w 0x22344f789d10a36 0x21f40528061054a 0x942c58241006a 0x31c44f7405980a6) (w 0x29403082a5111a 0x162c120803510fa 0x16602c8053004a 0xb3441b8273062d)) (q (w 0xa94446805905b2 0x14c5f180a500c2 0x166012803510fa 0xc5c27285150ad1) (w 0x2f8c05282d9059a 0x14c4e88059032a 0x30e204bc025006a 0x2c3c58280970a1e))) (q (q (w 0x162c120887d13de 0x944e880590a52 0x75a04bc03500a6 0x1e0c141830703c6) (w 0x21f402c8525012e 0x9405289d117c6 0x1f02012c053006a 0x157a01ac791093e)) (q (w 0x1bcc020405389d2 0xb8a02cc44d08a6 0x104422f4097801a 0x127c33e412584d6) (w 0x13a41f841278d06 0x5664108baa8257 0x666006831105c5 0x1a2a0ebc28709e5)))) (q (q (q (w 0x1447841e382ce 0x1b3c0b5868a83f7 0x1024232844683fb 0x1a3c0af869a8403) (w 0x29418b8be28407 0x13043a240a595ba 0x16bc59f42058e8e 0x86e2c583fa840f)) (q (w 0x120a111c2cf0925 0x10bc3b24229877a 0x6c217422b8036 0x93e23087f28477) (w 0x5da11dc23b0ead 0x2ee450c417787ce 0x16bc3ae425f8232 0x2dfa131c00d0eae))) (q (q (w 0x187c5d5428382aa 0x6c1e483190a86 0x15e434a4287801a 0x98e1318286852f) (w 0xa1e00683c90a11 0xa9a14fc4530fe5 0xf7c01382af935e 0x9c00f82ae804f)) (q (w 0x1e7421787c4804f 0xd64098810a855f 0x3641b584a7072a 0x42e0048b0f059e) (w 0xf4c598822906d5 0x9a098c8d70012 0x1fbc2c68131073e 0x27242b7828102ea))))) (q (q (q (q (w 0x6c406c82a30a7e 0x4c616785470446 0x175c023810b090d 0x16340988b0f06d6) (w 0x15bc14081750fde 0x14fc15188d71392 0x36416782230362 0x11e2a380050012)) (q (w 0x6f42d782bd0e89 0x9414340d98082 0x4c60028b508217 0x121402080471855) (w 0x3400d84bb089a 0x31220bac53f0ffe 0x2ae20d8c2a314da 0x263c00d83c90632))) (q (q (w 0xa9a111c00d0a7e 0x257423382230362 0x16bc020848501d6 0x42c0ba820d0a7e) (w 0x42c5a681bc82eb 0x27a20d8c2ab0a7e 0xee4199832f044e 0x2c14408806300fa)) (q (w 0x150c0f884c7000e 0x6c424280eb16de 0xc6415582c3059a 0x6c00480030792) (w 0x5d4106853f001a 0xa9c0d782a280c7 0x5d629f80eb12ba 0x1720d7c06311ad)))) (q (q (q (w 0x162c61c8add0ede 0x11c08588d301b2 0x150c36f81af02ea 0xc642c2853f00c6) (w 0x19e2023c5470792 0xe7c1f083ef00fa 0x14fc3b0801b0976 0x1d6c2428b05089a)) (q (w 0x11c1318009001a 0x2d3461e40478506 0xdac2408ace80c7 0x1214275406b80d6) (w 0xaec2af8047089a 0x3430f8611042e 0x30f40238bef09d2 0x199c31a807d8a7e))) (q (q (w 0x1f2c03082691746 0x1f603e86668217 0xc61b98031072d 0x3430f828300c5) (w 0xf2418c85470b0a 0x194a031c2ab0a7e 0x187c119817587c2 0xe7c03541af987a)) (q (w 0x340d78031004e 0xc642a385850012 0x64c27e86df0792 0x11c5f7866709d2) (w 0x1f4031853f187a 0x1f2c2ee810b0336 0x15c423d893e8063 0xe7c3fc8041052e)))))) (q (q (q (q (q (w 0x2fbc3338009004e 0x18c29f8c3d008e 0x1774085819b00fa 0x5d436f87cb0062) (w 0x1614119866709d2 0x187c5f78c3d0a8e 0x11c00683c90632 0x8cc32940278a7e)) (q (w 0x18e075895c8063 0x2fba013c543004d 0x150c0128027017a 0x2d4058898a804f) (w 0x18a43118bc080d7 0x594068407d8036 0x42e337865e81a3 0x17120bac4e90c81))) (q (q (w 0xa34411419389a2 0x45c03a814a835f 0x7c606b82788363 0x56c607846b15a9) (w 0xa3441185b30302 0x8a64b886da8447 0x1dd43d5849b08ce 0x10341144281881a)) (q (w 0x8a422684b68453 0x182c14086c70446 0x103424688230b62 0x7414685b30302) (w 0x2cc0fd42298b5a 0x1b7a140cb5f0aee 0x16b400e8281149e 0x1dd43d58b050a7e)))) (q (q (q (w 0x208c11485b30302 0x1b7a141c5b1051a 0x10341418281030a 0x16b400e85b30302) (w 0x8a42d88775051a 0x10241e042298a7e 0x12ca141c36108c6 0x2c141d08265091a)) (q (w 0x1dd43d5860b089a 0x196c2d8878d07ca 0x103414086df0452 0x6042d6801d1046) (w 0x1932143c28d0b66 0x22dc25381f306fe 0x6141e0834f06be 0xa0436f82870de6))) (q (q (w 0x60420687751046 0x16b400e828d0b66 0x10d436d42818b62 0x88c28c4287881a) (w 0x1f1c132849b0d8e 0x119c5828a67073e 0x208c1408287089a 0x60420687750f56)) (q (w 0x16b400e828d0b66 0x10d44fc42238b62 0x60441182230506 0x16b400e828d0b66) (w 0x6c60b581b08447 0x216c32b8be110b9 0x225404386d88503 0x21c55f4287829e))))) (q (q (w 0xa8e2938286852f 0x1d2a15cc16d1145 0x32422e42bd814e 0x42415e82f8857f) (w 0x11640fa87c28587 0x1f441f2860d113a 0x17943eb84ab01f2 0x1ed43bf85df004a)) (w 0x4245d5807f0e96 0x7601c82bd003a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14351864145614343323654),(3,1026919682631073927),(6,1581239),(8,1026919682631073939),(10,657604719695413264),(11,138851822311340741454767479436266256547874),(12,84121834545185),(13,1572993),(14,16242270322),(16,101167351849095),(17,118761685377159),(18,2039931),(19,13893034107),(20,107212048482320),(21,14429921343),(24,508963937866752047),(26,8855364958482313379854),(27,16241631355),(29,1116976274834145337),(30,909811795714834464),(31,128654806835287),(32,1753174),(33,1117024661265236096),(35,136903090692231),(36,8707854109071897878667),(37,576527829425643582),(39,576527830633398327),(41,4464643552723061112888),(43,105561304514624),(44,133599723462745),(46,626472924476817994562544238760),(47,131946831798330),(48,15704932475),(49,968389382498607239),(50,9150666030033823858744),(51,100615851294873),(52,2914864812664348262417),(53,129206509035667),(59,1135043461982658740),(60,8412683683694915371161),(62,128651518410858),(68,7342335622723857211439),(69,9150292205975515480184),(73,73147945114479450767392918),(74,73449401707052269158244490),(75,9150454358654194024600),(77,138548129783824),(78,12214788154),(80,8633796882710530146410),(82,626472924476808984062875590812),(83,516155),(84,4464621029225151258671),(86,79173092532240),(87,119304595562528),(94,12282019961),(96,76472675473257231524511897),(97,138550679920694),(101,1139544311153041589),(102,136355549028410),(104,6752206471937428561948),(108,76171182036712764152864800),(110,138552290533454),(121,12416393279),(122,614090802635468642497459511328),(123,1053930284003762282),(125,1067415239395909679),(126,1089988771125084306),(127,833262149740863630),(128,75264598406562216347639958),(130,7969682573058819367047),(133,5903660745403007025180),(134,1139547611231699154),(141,100615851221127),(142,7637816838259187646497),(146,1094503366741385363),(147,7600707124548801265678),(149,36574175471421786570547247),(150,121508115734677),(152,1089971726882881671),(153,9335174029561348759733),(154,66801121396443998319747208),(156,66496823744058005826723980),(158,15704481893),(159,132504976629838),(161,139104932995265),(162,105563519238208),(164,720660613043462279),(171,14362001441),(172,9150548930944343949374),(180,12282208409),(186,4464621029226292191287),(187,576509136116850705),(188,1080977167783485511),(191,7084337940011500634262),(192,14362787926),(193,873790146729820294),(194,8966176086696050483394),(195,873796743799586950),(196,124804368777350),(197,83572547919905),(198,873791246241448070),(199,873793445264703622),(200,873797843311214726),(201,74962366929137810728730770),(204,76473708544979550105477272),(207,1139547611030020277),(209,9335174029561348718773),(211,968389382431228047),(213,116010692018355),(215,16643973175),(216,86321730297995),(218,13556752467),(219,134706416558269),(220,851243555451494426),(221,4169428079254035619857),(222,131955757604976),(223,549504033309073455),(224,105563586428961),(225,297137347494716231541116469282),(226,138548666654744),(227,118209782366271),(228,83571139043352),(233,11744919610),(235,139102986379445),(236,139102315061402),(237,133053121781814),(238,133605830877331),(239,16242221179),(241,1116971880478679073),(242,1080977173152145472),(243,1139547611231764690),(244,46548366953119233251475478),(245,262473514905463728072425013318),(246,819754099772031039),(247,128654404575370),(248,118210453258393),(249,1094503916496986251),(253,1094492920776671379),(254,1116981226327212048),(256,1094492921246458006),(257,864776900562919448),(258,128650578780218),(259,463919145969926223),(260,100615851237521),(261,121501940981792),(264,10537345171),(267,128653062004760),(268,13087727702),(269,5132066197314092988935067343012024),(271,100615448510488),(272,117658214129692),(273,974903),(276,16174211127),(277,9150449799522517778464),(279,8966144558747664728211),(280,355820107844632593),(283,96217536315537),(284,15704481859),(285,7896071221201965940768),(288,16376553667),(290,118211325911187),(295,66525822451737),(298,508942496047685664),(300,463901001410535466),(301,84672462856331),(303,10738704519),(305,117661637206080),(306,133605428486346),(310,100067639189650),(311,133053122248883),(312,1135040157205880856),(313,133605428011155),(316,106113208098966),(319,544997684231544857),(320,5111761489372904341708802294669344),(321,1121529912308179150),(323,788217906056020026),(327,8892357580805304238225),(331,100617059303559),(333,968387181864665235),(334,76473745663680669208248497),(335,66526292607008),(336,15052993575241854238749),(337,824254949814911034),(338,139102986346675),(342,9039881982802352586920),(343,9150548901255784824864),(345,96218006110353),(347,1089987120582672534),(348,118210453282963),(351,3800425643784360353817),(352,7932933218243229982855),(353,16241344626),(354,851246854389088281),(367,1053959972763656298),(372,963883582840430656),(373,3712052378170168827653900531400730),(374,136349106577424),(375,968374535937212561),(383,9150548929847785488473),(385,819754099772031030),(390,15771090990),(393,1089941486755831870),(396,639039),(397,9150512881256066572303),(399,1094492919300546707),(401,105561304514607),(402,1085488470569894092),(403,1089970077414260859),(404,463901001343385614),(408,292768064666468384),(410,133605830647955),(411,1117010365533331514),(412,7158165463547801387146),(413,8255332454),(423,1049457474863251662),(424,133605092409483),(436,544997684231733304),(443,128107467563142),(444,113263121064070),(445,14564253847),(447,133605160050835),(455,8633796882710530146427),(469,481917598876090382),(472,5756041752418271633441),(473,131949650665584),(474,128653330440220),(475,14094540954),(485,720662262109593742),(487,43985767284750),(488,43435675926542),(490,1117024663345430617),(491,797171222059499558),(492,87971467477131),(501,7084247862520321196065),(506,75264635255014367493210306),(510,131955422773392),(514,136347697217651),(515,8117535783463767523503),(522,7600743167639538901025),(524,7545363418564829420328417107542066),(525,1121529913046376658),(526,13892763787),(528,118209245298823),(533,6789163015433541066887),(536,1080977172481056822),(538,1859791),(539,531473140380483606),(541,950324398400258070),(542,12282232979),(543,8929048386074810925199),(545,74960559017599351705911430),(555,4464643538427195088921),(557,7158165463545855164550),(558,463919145969770518),(570,113810192179339),(571,106114684625049),(572,9150553451042148909206),(586,8597205120342162858031),(588,36574359997423614083653657),(591,463918595744325646),(597,66525755678752),(598,1139542662825058485),(599,4464404833902378016800),(600,118208238592135),(601,70374918914128),(603,70374918914080),(604,12214329398),(605,70374650413088),(606,12885426239),(609,1941731),(612,1982691),(613,4169428079254035374094),(616,103916064104594),(618,67078330433598),(621,1116998272918962240),(624,118209245290641),(625,113810192146567),(626,9335174031210683580598),(630,869290946692645017),(631,932345738918305937),(632,105563317993505),(635,1121529364297031849),(639,131957033337000),(640,614091105973980459235259318432),(641,15772385419),(643,9335169527061300125869),(645,113257952993358),(648,9335110971468037849243),(649,139101174431901),(652,68725382578205),(654,4612235521361185693788),(657,106115489988765),(662,10537279627),(665,6715335505092386275382),(680,1135035757548716094),(681,118211661447287),(682,576527830230720567),(683,67078330179646),(684,517962341498273814),(685,9150269686871960772624),(686,1139544861915488429),(690,5608386706994132107296),(692,16980197533),(703,8412584594056007590023),(704,105563317288993),(706,11677450286),(707,9335174029561348661427),(708,4243142982560129671193),(711,1139547611231764658),(717,14765645963),(731,16309051574),(734,1117021362663121002),(736,1053921484755968033),(737,83572547862561),(740,576527278931632160),(743,16912441446),(748,544997683157917728),(749,5755947163078510460960),(750,16913350779),(752,1053947876122378273),(756,576511335140163601),(758,138552290582606),(759,68727664984126),(760,4722659247634904252433),(761,10537345174),(771,9297667978736748150832),(774,62128313196576),(777,35666521691353802938302489),(779,100615448510550),(781,12215238719),(783,128655746359360),(786,562985691509096480),(795,15089887040847405711394),(797,136352327721024),(799,4169428061659701846030),(800,544992735355478071),(801,118209782169742),(802,128652525133840),(803,113809252540462),(805,128655075237994),(806,80273610948710),(809,62129386946608),(811,1080944184179867760),(812,4464503913093844484121),(813,131953610121328),(814,4169256928722756689952),(815,702641815480746012),(819,15704481894),(820,8855301932278463569979),(821,1116972981198831736),(823,10738606219),(824,463901001410535438),(825,1121515067424448672),(829,5132066196407398601700599095820457),(832,810742502202146832),(840,136355548946544),(841,684627416971264024),(846,44131105699797614385815567),(850,9150287687527111827515),(858,1053922586415644778),(859,1121502422705234089),(863,4464575972337149952047),(866,810742502202245148),(874,963870386017198219),(876,80273610948666),(879,1917155),(880,927821796849270862),(881,131955220938833),(882,963869287847886934),(883,1859759),(889,133605160050823),(890,1116991675178483841),(893,1135006073687965820),(897,7379494858986439647366),(898,100616052547719),(900,4722911475606074622008),(903,1117021362126331947),(908,5792962266562240233496),(911,1139516820946280621),(914,14362787959),(915,16912867451),(927,833228057832972320),(936,1080963973643624487),(940,968389382431309977),(950,128657222721642),(951,9187577548526832779416),(953,1080949679992610849),(956,9335174031211018723497),(961,76473745663674068514472104),(972,8855364996965287247904),(983,1053941280395296874),(991,36574175367826899372212256),(997,16242262139),(1008,864786795631353905),(1010,62127709175878),(1011,62128312811537),(1012,576527828351696951),(1014,51132592922694),(1016,68724845707293),(1018,134156727894231),(1019,1117024659184681049),(1020,8412692696941886718105),(1021,70376663900219),(1023,131951059845201),(1024,824256600021844102),(1025,1425454),(1036,100616052621465),(1037,16173744174),(1038,16644751479),(1039,644071377401937999),(1040,136353804632183),(1041,16644489335),(1043,11677474879),(1044,43435407056910),(1048,118211594494102),(1051,101717040849042),(1053,76472675527300427052957836),(1055,1139547611231568050),(1057,118208238657678),(1059,720660613042978870),(1061,8892357563211104788625),(1062,91819959500935),(1065,4722659249834732945440),(1069,1134987379708313724),(1070,864771402066083904),(1071,118210453250190),(1074,1139531664957218976),(1083,12953297038),(1085,15369650290),(1087,819735405792378934),(1089,1139516820342284448),(1092,1117010367546597430),(1093,113810192154763),(1095,517946396499173398),(1096,14315123807345938333762),(1097,16980418748),(1100,1139547611231617208),(1101,16309330098),(1102,62128581632032),(1105,118208238690451),(1106,100616052613262),(1108,96217603424395),(1109,14430003350),(1110,1117025761380720704),(1112,1139547611231699122),(1113,14429716627),(1117,136351656714294),(1119,1139547609419415733),(1121,85768752603197),(1123,96218006102151),(1125,7121262966551994310710),(1126,16644055142),(1129,16242098295),(1130,16644964481),(1131,16711983288),(1136,5756068778414351368225),(1137,517946946456313882),(1140,10738671763),(1141,1053957775351300234),(1142,106114617385095),(1145,819741454247182390),(1148,10402971706),(1151,118209782177926),(1153,968374534997622918),(1155,864787345521631296),(1157,819751349247926335),(1158,752166015869927494),(1161,10268844167),(1168,1080981568514555993),(1169,1053959970750283865),(1171,7933045809333962743950),(1173,98967590600762),(1176,4722911482202070376473),(1177,864776894657339417),(1178,3800308532600788828174),(1180,1099011912761753775),(1185,35667111987164711735410735),(1188,117657945448506),(1189,517946396499173414),(1190,136353804386393),(1191,968374537145409671),(1194,36876591447815424003498039),(1196,1139536064882999490),(1197,9335079437474352136386),(1199,106115221594269),(1200,62266099870727869073277062),(1202,4501550551669362253886),(1207,5571448169104933314598),(1208,1974499),(1209,1139547611231781052),(1211,9298276039463032750258),(1212,55617118610871343442477204),(1215,9187577558970179969174),(1220,8634004052691838460042),(1225,128656686186643),(1227,1121502421899878560),(1229,14429610126),(1230,1022384192871030826),(1233,76472675437228434505547921),(1235,133605092835482),(1238,8412710711340798935190),(1240,1116998273120706712),(1244,106115020226720),(1245,869294795654430866),(1246,85772108693537),(1264,133605160050838),(1265,139103993176218),(1270,553993337540182041),(1271,136905573990569),(1272,8855405545307201470523),(1292,10738704526),(1293,62129655578703),(1302,138554572234864),(1308,1139516820946133145),(1309,113809789468811),(1310,16913465473),(1314,118761685926023),(1316,5756041755717075517473),(1319,129207381934285),(1320,1117025762320244814),(1323,84122774093878),(1326,531473140380483654),(1328,1121529913046130869),(1331,76473745663674070997852354),(1335,113810192122001),(1337,76473745663678469782438082),(1338,869296444452053046),(1345,106114214731921),(1348,133605831123122),(1349,544971293200973849),(1350,819740897712545809),(1353,4243215040154167599151),(1354,133603012305043),(1356,594259581572053422838178201712),(1358,576508586428203033),(1361,106113609998385),(1363,113809990828177),(1376,8929048386074810925190),(1382,133605092352135),(1385,1974318),(1386,118761685926041),(1387,4612194960923368357905),(1388,1139516820409286813),(1389,133605831155925),(1399,101167351988371),(1405,544997684231462937),(1410,9187505488733838868674),(1411,1026935627563204762),(1413,1089971726278901906),(1416,1121502421899804825),(1417,1080962878159519856),(1421,1080982122229882992),(1422,1090000867967975594),(1424,1135041812513849533),(1430,549504033309188158),(1438,1139516820744831129),(1439,4353895520541424107599),(1441,105561371598912),(1442,7121294492848293650486),(1443,106115221553297),(1446,508942495779250208),(1449,4501487493026295537711),(1453,16174809151),(1454,873796744135131270),(1455,1094498968359321746),(1458,12214788211),(1461,968389382431228038),(1464,133605831139506),(1465,1094498968694866066),(1467,1135020364117237831),(1468,10201063448),(1469,100616052646035),(1471,113811735707783),(1472,680108420825276486),(1477,96218006134923),(1479,927840490828922958),(1480,927841584031326247),(1481,549472143847800858),(1486,1139547611231748280),(1487,15704481907),(1490,98967590600806),(1493,70376932425790),(1494,1094500068206264470),(1497,106115489988753),(1499,299617156619161784526542594073),(1511,70377133752379),(1512,1139531664621772981),(1516,128656685883470),(1517,12013797523),(1518,4464643547224429158422),(1519,1139535513248047272),(1520,4612194960923368480800),(1527,136355146326136),(1528,549472143847866410),(1529,4501523500931586908202),(1532,1094498966950027442),(1533,7933045820878902190230),(1534,16913399937),(1535,128655075270710),(1536,1080992560945946667),(1537,101167352037529),(1539,128650847346794),(1541,16913416315),(1546,136349643120698),(1548,106115489964177),(1550,139101174341777),(1551,1135043455740772441),(1553,1135024764043100249),(1555,1121502421430018193),(1556,138552827412599),(1557,83569729544279),(1558,927827295346475041),(1559,1117024663345487984),(1560,1080949682677350433),(1564,626472924476808980763803721880),(1566,131957099815024),(1574,16643973178),(1575,1117012018358452376),(1577,16644980855),(1580,1135035757279698987),(1586,131949382230128),(1587,133054732361806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400066 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7600e87cb0585 0xeaa01cc1b30179 0x16b45d5407f834a 0x12c4451869281f3) (w 0xcac19141098a5a 0x6c636a81b083eb 0xaf63828b7b0e31 0xcac1018119154d)) (q (w 0x127c35442c38316 0xb0c35086a3082a 0x80c0aa8a1900da 0x262434942c78656) (w 0xb0c16386ad0a7a 0x62c15e81b104be 0x80c08c8155029a 0x62c10181090656))) (q (q (w 0x20ea084c1550656 0x2dc400e418b8942 0x1ac40a186ac8363 0x3e2101c6290c5a) (w 0x1acc00e82710c46 0x114028818b134e 0x22cc43b81190d26 0x345bc869704be)) (q (w 0x3e60aa81090d36 0x19bc25888b30d25 0x3e60aa80f9137a 0x62e31182030d65) (w 0x3002101c62d0e5d 0x200c38781430c5a 0x1f6316807c84e3 0x6c138862318b1)))) (q (q (q (w 0x1bc01a4271841a 0x1bea01ac3c90d0e 0x188c3e342bd8c46 0x95e12b82ec8587) (w 0x1a32163c1a50585 0x250c46642c98c46 0x62e0c5801a85ab 0x6c00686230e69)) (q (w 0x89c161825905bb 0x89c307820e85c3 0x83c0d288cc841f 0x9c417081431176) (w 0x2ff4107c01b001a 0xa740d1826e85c3 0x83c00d800d11aa 0x182c16a420f85c2))) (q (q (w 0x6c00688bb0c1e 0xcfc155825d0286 0x43214ec20f0036 0x146c41b80bb133a) (w 0x3403e860912e6 0xa74137801b11aa 0xcfc13d8271001a 0x17b214ec20f0036)) (q (w 0x2ff416ac06f0a7e 0x83c1a181730592 0x852107c29d0036 0xb7410782c70c1e) (w 0x4fa107c29d04e2 0x18a43a6413f8a7e 0xb1e311874e853b 0x134413780bb03cd))))) (q (q (q (q (w 0x6c00688d517fa 0x2fc414e41e784fa 0xbc412e86090286 0x2fc4163426f8036) (w 0x9bc178825d0c12 0x83e138820f03ce 0x2d1c2f680690591 0x183c12982d90a7e)) (q (w 0x69400d8a3d04e2 0x83c5b8426f85ba 0x1f416a807e84fb 0x5cc16482c705ba) (w 0x18245f9407f8036 0x43c4b7814c8593 0x18241a282ab1726 0x1fc0d2860f0c16))) (q (q (w 0xb7400d82f1058e 0x2fe415e407f84e2 0xb2400e807f03fe 0xbc416e820f04e2) (w 0xb0c13782c70dbe 0x89c12c82c280ff 0x1fc51e82d3067e 0x96616e82710036)) (q (w 0xcfc1558a93058d 0x13dc15e82c3049a 0x6c51e82dd0ac6 0x602163c25900fe) (w 0x6c00680c904fa 0xaac0c5829305ba 0x9341a1833f02e2 0x69413786df057a)))) (q (q (q (w 0x6c16e860f0c16 0xb1c00e825900fe 0x183c49a407f8586 0x9663148784849b) (w 0x6c187830b0de9 0x1a603482ec84df 0x7542b0827d851e 0x180c2ff842d067e)) (q (w 0x94c0cb82590c1e 0x50c45d88cd034a 0x9f20eac01b001a 0x22ec0d282590c1e) (w 0xbb212cc01b001a 0x140410a806f02e6 0x2a2412c856109f2 0x94c0cb820f0c1e))) (q (q (w 0x22ec46681a50dbe 0x50c138813f001a 0x22ea10ac01b00fe 0x96600d800d0592) (w 0xbc412c82150039 0x9c409f81d5053a 0x75600d807f0286 0x15cc2fb8bb300d1)) (q (w 0x4fc10782710c1e 0x22ec0d281d504a6 0x6c006807f0286 0x2ecc17640698dbe) (w 0x23320eac01b00de 0x6c03f814300d2 0xbc45f9829c80d3 0x340a188bb0c12)))))) (q (q (q (q (q (w 0x93446642158036 0x7410a81d5049b 0x4fc138825300d2 0x3403f81431176) (w 0x93445d40698036 0x6c0a18271001a 0x95c0ea421580fe 0x9bc10a801b00de)) (q (w 0x6c03f814300d2 0x18b43a44069827e 0x4fe31686ca80ff 0x2c4a0eac58f0039) (w 0x1a446a42158c5a 0x92c1288214849b 0x2a4c3a442518036 0x1b7c3e088b1003a))) (q (q (w 0x80c107833f0556 0x6c5fe862d001a 0x1fa12bc069049a 0x182412b82f117e6) (w 0x74006820304e2 0x2ff410786df1162 0xf5c034824d0036 0x34307862d0ea2)) (q (w 0x1a603482710036 0x1df2107c62d0f81 0x14f4034424d8c5a 0x9662c4818084af) (w 0x72137c2d30429 0xb641374271907e 0x74410a426f8036 0x2c1413ec8bf0bae)))) (q (q (q (w 0x135c295852904de 0x95c1268bfd00d2 0x9bc13e8bfc8527 0x744a5807e84fb) (w 0xaac137855d0b16 0x83c0d28bfd067e 0x3412b820300d2 0x14444f1429d8036)) (q (w 0x235c582867a857b 0xaf453984c88587 0x235c161835f0a52 0xc3c185826f042a) (w 0x95c1268bfd0036 0x266c0c742bd80d2 0x11ec1d48a45011a 0x119c13e81f7163a))) (q (q (w 0x25cc2cb895904a2 0xa7414985ff0c06 0x8342a182bd1126 0x1a412b8bfd049a) (w 0x18b401a879083ef 0x95c12580358dc6 0x6c00681f70302 0xcfc155894a8497)) (q (w 0x83c0d285430496 0x7403f800d0406 0xc3c034855d0b16 0x92e12b8bfd0036) (w 0x13945ce8495041d 0x3410180690c16 0x92c137801b17fa 0x150c01a427d84ae))))) (q (q (q (q (w 0xd041a2830b04a2 0x7dc006818100d2 0x92c137801b17fa 0x184c0c5403584ae) (w 0x182c0c0803502e2 0x9f400e82610c1e 0x83c0d281f700fe 0x6c00682570406)) (q (w 0xd429e88d4806b 0x150446a403580d2 0x1a630780350b0a 0x7de30780351035) (w 0x83a0d1c1a30429 0x18242bc85670982 0x50c10182610c16 0x5e2125c01b001a))) (q (q (w 0x60406485590c5a 0x80c2ff8535160a 0x1a40a1824d001a 0x62c226801b0336) (w 0x16142a3888302e2 0x94600d860f006a 0x15ac201844504b1 0x83c27f84c1070e)) (q (w 0x98412582510ba2 0x80c3058609003a 0x1c7c155807f00fa 0x50c44181710316) (w 0x1614034800d0d6e 0x92e00d860f006a 0x24e42b88413106d 0x34125858b0dce)))) (q (q (q (w 0x1c7c0348143049a 0x6c30780350b0a 0xd42c286b70346 0x6c03481430c1e) (w 0x183c01a85850a8a 0x6c23b818a8347 0x183c01a830c8317 0x92412182148497)) (q (w 0xc3c30780350b0a 0x92600d81a30616 0x79c2c781b90039 0x92c0d180690286) (w 0x198420c41b98036 0x18240be81a90002 0x9842da85e70c16 0x7403e820f0982))) (q (q (w 0x44c12581e70b1e 0x50c09f81b90222 0x6c0d1831100d2 0x183c130860b052a) (w 0x92c0f3858f003a 0x50c10a818b0192 0x68c185830f00d2 0x1dea088c2490036)) (q (w 0x9dc44741138c5a 0x79c2c7801d0222 0x62c06481130496 0xc3c0348143042a) (w 0x92400d81a30616 0x98430586090ace 0x7403e820f0982 0x1a40a181e70b1e))))))) (q (q (q (q (q (q (w 0x1f600d824b0346 0x122420783a30319 0xb0c210849d076e 0x6e4087807d0302) (w 0x50c137824d042a 0xd42c2800d00d2 0x68c185830f0c1e 0x50c10140698036)) (q (w 0x1a400d800d1176 0x1a40a1807e80d3 0x1504066401b8036 0xd42c280690036) (w 0x25dc00e401b8c1e 0x1a62b9801c806b 0x6e0fb801b17f9 0x6c5d5407d82b2))) (q (q (w 0x3360fd801c80ff 0x1fa2088c1090d35 0x6c02541138036 0x4fe00d85e88097) (w 0x1b820acc01b0aa9 0x6c027417d8d3a 0x62e206801c809f 0x720d1c2690039)) (q (w 0x15d400e41a98b26 0x79e00d83328373 0x12da0fbc01b0975 0x162c00e41fb8036) (w 0x83e00d85c68407 0x7210ac40b0039 0x104400e42498826 0x93600d84b28497)))) (q (q (q (w 0xcba128c26b0039 0x6c42942578036 0x9862b188ac84b3 0x24c2134ca950039) (w 0x299c00e426b8036 0x9de56d801c84df 0x72139c2730039 0x158c560427d96e6)) (q (w 0xa562b18b0a8527 0x10fa14ec5631641 0x158c0db42bd8ac6 0x406080801c836f) (w 0x1fea163c8b10039 0x1bcc00e42c98036 0xb763fa801c85ab 0x72170c9730039))) (q (q (w 0x2eb400e42e396be 0xbb644c801c85cf 0x2f3a17cca610039 0x6c2f842fb8036) (w 0xc1e2b188d285fb 0x314a186c01b0e11 0x158c04943158ac6 0xc5e2b18c668127)) (q (w 0x141a18ec56314a1 0x25400e432b8ac6 0xcb62b18c0a812b 0x72197cc390039) (w 0x6c021433386a2 0x7760ee801c8087 0xbaa193c563064d 0x6c01e42eb8036))))) (q (q (q (q (w 0xc7e18f801c807b 0x7215bc563056d 0xcd400e422f845e 0x996132801c866b) (w 0x7219ec5b70039 0x1de400e433f86fe 0x436086801c8697 0x1592120c2410039)) (q (w 0x6c54e43518036 0xd5e00d85c886ab 0xc4a0f4c01b03d1 0x1542189c5630036) (w 0x226c00e43598036 0xd7620d801c86b7 0x7207ec56301f9 0x61400e43618f06))) (q (q (w 0x32e065801c830b 0x76a02ec05d0039 0x158c01b41db8ac6 0x16602c801c806f) (w 0x720f9c1f30039 0x158c0ef4125824a 0x86e10d801c83bf 0xaba0c9c1930039)) (q (w 0x158c09842af8036 0xd8e4f0801c8263 0x72100c2010039 0x6c0bb40a5814a) (w 0x5de141801c8037 0x12f200ecacd0039 0x16b403f42838642 0xd9e5b2807e8643)))) (q (q (q (w 0x60a1b6c90310fd 0x60e21088ab1152 0x14ca1b8c4b900fd 0x56c28c437394ae) (w 0xdf61f381f686eb 0x76e25c81db06cd 0x313a1b3c53d0f31 0x2e7c03f435f86be)) (q (w 0x23a4337887e86ff 0x1a5c33a83839226 0xe1e0aa815b02ba 0x1c746138b451765) (w 0x56c35c438982ca 0xae4296887e8717 0x128435c438d8962 0xe4e34b815b0723))) (q (q (w 0x2d1c1a0830b1195 0x19d21cacc1d14ea 0xe4c0aa839502ba 0xe461c8815f0e3a) (w 0x52c04c805b14ad 0x23cc09c887e8727 0x53c048807500f6 0x24448988f28123)) (q (w 0x18040e682ac8123 0x4bc52b81050206 0xe4c02d88f30252 0x2441ca809f0132) (w 0x1d403d837280b7 0x304181405b80b6 0xb401988f31346 0xb61c8815500b6)))))) (q (q (q (q (q (w 0x1ae40af83950e39 0x1a5a016c155005a 0x232a019c02d0716 0xc442898bb317a2) (w 0x16c0b2871c80b7 0xcc01686970722 0x1a5c4328a74805b 0x19d41c8815502c6)) (q (w 0x1c72019c513005a 0x19d4019805b82ce 0xb433a8a8d005a 0xce0aa8382805b) (w 0x19d2048c3870d71 0x21fa02dc03300b6 0x26627188f31116 0x27e048821102aa))) (q (q (w 0x94c39784cb0e55 0x4dc5a284770183 0xf64423806d008a 0x27c3918155022e) (w 0xcc33a809100b6 0x16e52b85f2808b 0x242022c091008a 0x59c33a405b80b6)) (q (w 0x3045a2409f8066 0x27c38e8341068a 0x1bc0a6884701e2 0x16c5c581170dfa) (w 0xcc33a809102aa 0x2fc04c8723008a 0xce0488155008a 0x30c1c6882106e1)))) (q (q (q (w 0x58c33a88cb0712 0x1a5c0b2871d02aa 0x11601680910066 0x59438e83090a45) (w 0x11401986970122 0x21dc047813680b7 0xc244af82850232 0x58c02d871d0cea)) (q (w 0x1a5c048815502ca 0x1fa019c0450066 0x1d32022c3c90632 0x1b3a02dc7cd0592) (w 0x1d92047c76502be 0x57c35d409183c6 0x29c3a240998e6e 0x4440b28932813f))) (q (q (w 0x1fa060c4a1017f 0x1aec082c0a70bc6 0x56c006802d0b5a 0x1fa094c0c10942) (w 0x16b409481c916f2 0x306060800d005a 0x1b12094c5e302b1 0x2922097c68102ba)) (q (w 0x4b408180cf0242 0x1b8c126412d82aa 0x53c0678a49010a 0x4d4226812d04f2) (w 0x4bc21581cf04a6 0xd041a2830f0616 0x704060848d02aa 0xcac5cf8320825b))))) (q (q (q (q (w 0xb6c16880f3025e 0x34016812d05ae 0x1b1a016c0c10382 0x2172096c75d02be) (w 0x83411987e11226 0xcd405982e6826b 0x1ca4059c27d0362 0x9941d28366826f)) (q (w 0x1b7c01982d5089a 0xe7c1bc4139826e 0x6e41c2842906d6 0x2c405b844b06c6) (w 0x121c02a813910fe 0x62c394872104ca 0x2c621a813680ab 0x1c8c4b8889d0e5d))) (q (q (w 0x4dc02a848d0162 0x15ec13540558066 0x4de01987988163 0xec442e41399112) (w 0x540b3885c82b3 0xbe0178102839b 0x1a6c33c83e706a9 0x248428e8c22839f)) (q (w 0x183418c41e39246 0x1d3405886988423 0x23a414340b1814e 0x170c1be424d82e2) (w 0x94e05386770632 0x9ae03f80a70e85 0x9c3c58b3f1749 0x1b9417f840304da)))) (q (q (q (w 0xb741ad887b0492 0x1364269802503be 0x18440cd819d032e 0x3ac09841df84d6) (w 0x9e62d487aa84d7 0x2e942d782dd0f35 0x65c269819d04f2 0x65e0ef819b09b2)) (q (w 0x98c0b284550079 0x21fc1b686930c2e 0x7c036832914ae 0x7845d28647010a) (w 0x63449585430d6a 0x214323818f0322 0x7e05a8353003e 0x1b7c1768299058d))) (q (q (w 0x9c022418d8086 0x676155865c8337 0x1fa0efc94d086d 0x13044aa427980c2) (w 0x9f635a864d0db2 0x1d9a142c0e90081 0x1d72156c6bd0fe2 0x15a403f85af01b2)) (q (w 0x2c1c0aa83f302f6 0xf2418c8121029e 0x35400683d3032e 0x161414280e9004e) (w 0x3661e483190a8e 0x98c22a816503ed 0x5ee14280e9043e 0xf840bd808501b1)))))))) (q (q (q (q (q (q (q (w 0x15e40f181fa81b3 0xddc0aa818d0ba2 0xf7c0a7848d06f6 0xe9c090859b01fa) (w 0x9c07280d50086 0x150c05a80e9010a 0x67422d408581b2 0x195c0b283c90632)) (q (w 0x1614042821f04c6 0xd4c1e483190a8e 0x14fc07480e5016a 0x31c0ef8180810b) (w 0x1c9206cc0850806 0x9403f40fd810a 0xf2418c80fd01b2 0x21fc5b2827c81b3))) (q (q (w 0x100c0c583a7173e 0x3640738085016a 0x16cc13c40d98a86 0xe941d3887f16ba) (w 0x36406b80d30302 0x2d41a983c90632 0x154c39240d9810a 0xc641bf818a81fb)) (q (w 0x5ee04280fd0792 0x945f784530079 0x3f40bd8181008a 0xf606c80850a86) (w 0x1842ee82a504d9 0x150c07e804580fe 0x21405a83c90632 0x53a01ec03d08fa)))) (q (q (q (w 0x51c00f40d98902 0x53c23e8044803f 0x2d41e48319003e 0x3f42a1803d02aa) (w 0xf6c06c401f810a 0x7e01e8155003e 0xdaa01ec03700fd 0x65c3fc4045832e)) (q (w 0x3660cb8958810b 0x1a008c1970021 0x65c1374007832e 0x1e60cb807881fb) (w 0x26b20a3c19712b5 0x65c173417b832e 0x6760cb822e831b 0xa3a0efc1971095))) (q (q (w 0x65c2bf41e3832e 0x8be0cb8360843f 0x86a02ec19700b9 0x65c059421b832e) (w 0xd245a988028167 0x1ce42828239069a 0xd241a387e4832f 0x1ddc2a381968473)) (q (w 0x1dec11c87690a86 0x98e07483328473 0x14f42a081970eed 0x14b442e41978472) (w 0x22a11cc2090236 0x22e15c816d0962 0x9be0b588a305dd 0x9e6223842708f1))))) (q (q (q (q (w 0x1d343a28afb0e91 0x9f6053871b0d32 0x2582142c6df065d 0x45400580050412) (w 0x2ddc1e8400b81be 0x2d43cb848b0732 0x97c0a680ed00d6 0x21dc08c806d0bba)) (q (w 0x5543d380ef051a 0x1b42035c1650ece 0x216a035c06b02b6 0x21dc15c801d00ea) (w 0x594368868d0ece 0x1ac196815b02c6 0x2d641181f480d7 0x65c03980710001))) (q (q (w 0x1c60b583ca8003 0x94a039c0a70e91 0x150430d40ed968e 0x3430d40ef801a) (w 0x94e12181ec83eb 0x341a083450616 0x2bc3a4428f8e3e 0x55405380ef0632)) (q (w 0xa9601581f5051e 0x242c112804903dd 0x17e40e5834f081e 0xb0c12186b70bee) (w 0x7b415289ef0bae 0xff413e85450266 0x1c7c147817302e2 0x7d407783190792)))) (q (q (q (w 0xac053873b001a 0xa741b284068093 0x13fc0e880ec8267 0x119c23585d3089a) (w 0x3b601580ef0baa 0x217c0b888e91215 0x15ec24c41cb801a 0x3bc3a486190e9a)) (q (w 0x1d1434c800d0e36 0x6dc09941d1814e 0x1d3c39d81d101da 0x7d40e580a70092) (w 0x5540b685da81db 0x1d2418c80ed0682 0x1243a7802b01de 0x115415f4049814e))) (q (q (w 0x151430d40ed8d32 0x8fc1294133801a 0x27a0dbc00d0c36 0x1c6c0c0847701da) (w 0xd4204fc00d014e 0x19dc079815507d2 0xc3c60c871f1106 0x60418c809f03da)) (q (w 0x29c07787490c36 0x27e02481b7001a 0x2ecc0aa86e306a1 0x3bc18c83c91372) (w 0xc2c00680a70302 0x12b2076c049013e 0x27e077809f0266 0x27c147815506a1)))))) (q (q (q (q (q (w 0x3b4123867707d2 0x1d2430d81810632 0x29c024800d01de 0x3cc0b8828e813f) (w 0x27e04f800d0c36 0x5cc371894903ed 0x3bc18c83c902aa 0x181a076c0a70092)) (q (w 0x1d2418c83e9013e 0x19dc0e980ef014e 0x3b41a28227048e 0x3be00680a70c36) (w 0x60404f80b10e9d 0x29c006871b0092 0x23e442682248093 0x7e44c982871216))) (q (q (w 0xb640db81ed0686 0xf2402482d301da 0x34053861b0632 0x3430d854501de) (w 0x93446388f88093 0x29c30d804902e2 0x186421d4049801a 0x32418c874506de)) (q (w 0x604053871b0d32 0x3402486df0166 0x1402486df05c6 0x3430d88ed001a) (w 0x3244a4845c813f 0x27c47c824d0d32 0x12436f80b30302 0x343a2871b0c36)))) (q (q (q (w 0x3430d8545014e 0x27e19b845c8093 0x1c6c151829711f1 0x12f44138283014e) (w 0x9ec17240b18092 0x2d6a076c2a901e6 0x186448640ef8092 0x14a099c31906de)) (q (w 0x1864053874d0076 0x1ca01dc049097a 0x55418c80ef0c1a 0x4840c140538162) (w 0x24c13382a706da 0x3a40e3802b0262 0x29c38d83190792 0x12425e88270506))) (q (q (w 0x4cc15b88ea8127 0x1d141e48545040a 0x4c447c88a90632 0x12f441380930082) (w 0x12405382830e36 0x4c406a89488263 0x29c38d809300a6 0x300a029c0490506)) (q (w 0x25241084093859e 0x15043a44131814e 0x29c25e88270262 0x1c6c04981318092) (w 0x55405380490506 0xac15340938162 0x29c38d809301d2 0xdb2049c0490506))))) (q (q (q (q (w 0x14c015831f04c6 0x12414180a70e36 0x6cc47c81528267 0x1cec13483390106) (w 0xa0c053871b00a6 0x14e02484bd104e 0x55402980d50261 0x209c0d981330162)) (q (w 0xa0c053871b097a 0x3cc09840538092 0x24c0d9813300a6 0x2c40aa84bd104e) (w 0x29c02482830e36 0x12f401c882680a7 0x1d3402482830e36 0x2f2041c0a700a6))) (q (q (w 0x3b4153409381ca 0x14c3a680830126 0x12414180a70e36 0x3a404f80408107) (w 0x6b415380c701aa 0x209c141871b0106 0x1d140538049097a 0xec0394093814e)) (q (w 0xb2c015833701de 0x20c3a280530126 0x12414180a70e36 0x1fa01dc04b0057) (w 0xac08940498056 0x14e01280488097 0xa42039cc2b0f39 0x12341ab40838056)))) (q (q (q (w 0x3ac01280428127 0x14541628604813f 0x21413b84290d5a 0x3640a383a1008a) (w 0x2c6c3e983631062 0x1d843be8025145a 0xac61e809f001a 0x83440040858766)) (q (w 0xac1d9807e813f 0x196c632819c814f 0x632058c11f037a 0x1fa070c11f01c2) (w 0x1fe01580250162 0x92408f8093090d 0x1fc07087d30f42 0x1f6015807c8127))) (q (q (w 0x1f451681d91861 0xa34124811f11d2 0x1fc049815501c2 0x55421e407d8e5e) (w 0xc4a03ec07d0126 0x2c4053407f8056 0x5ac159407d80fa 0x29e63280488127)) (q (w 0x2eda058c5430249 0xac25740e18056 0x3be015821281db 0xcc2079c02b03cd) (w 0xac12b41138056 0x4c601587be824b 0x2242099c02b1659 0xac545419d832e))))))) (q (q (q (q (q (q (w 0x6de0158658835b 0xa820e3c02b09a9 0xac4b24197832e 0x5e01580168397) (w 0x17ba0e8c02b0aad 0xac1ac41d38056 0x13e015804e83cf 0xc8201ec02b0079)) (q (w 0x974041402b8056 0x7b62a388028107 0x8e20fac5a508ad 0x344dd41f9801a) (w 0x8462d18bdc840b 0x382052c00d0149 0x3422140e18b46 0x107400f848a8427))) (q (q (w 0x12200fc3a70242 0xec3ae41bd837a 0x89e03f8040844b 0xca11cc3150091) (w 0xfc024423f8056 0x2d940598724807f 0x91e0c584868487 0x3ba126c5a90091)) (q (w 0x200a129c65309ba 0xaac09242578a8a 0x99e40e804884c7 0x9a606f80b10199) (w 0x12213bc6250d19 0x33c038427b9686 0x9f6392804880e3 0x7d6356817903e9)))) (q (q (q (w 0x183413a83810385 0x3ba089c11301e6 0x118410740ef8342 0x6220d0c68b0ab6) (w 0x97c24580b300a2 0x62c006811910ee 0x12c408541c39166 0x55445981c3137a)) (q (w 0x22cc085420f82b6 0x9d64de810b8962 0x66628981d70331 0x1a2a060c1550182) (w 0x13c04541d7809e 0xcc060832d03ae 0x9d41078163001a 0xf2027c15b02aa))) (q (q (w 0xcc0e1803d8b5a 0x5540858155001a 0x16b40e1408b82b6 0x55404589bd00a6) (w 0x3e4027800d0066 0x22e0d78048809f 0x8fa060c32d0091 0x1a07cc32d001a)) (q (w 0xbe06d821f005e 0xf7400a824b0895 0x5606b884309c6 0x197a06dc01d0119) (w 0x1e4125815d094a 0x138c1ee80150896 0x22ac0f88843009a 0x1e60aa804f01ae))))) (q (q (q (q (w 0x1e406d86e70165 0x554421804d001a 0x4ba03cc04f03e2 0x554276821d15b2) (w 0x87c28980c481b7 0x195a017c005005e 0x1b7c19a864d0c7e 0x23429f8543002a)) (q (w 0x32c06d8803005e 0xcc100807910ca 0x13403680d7001a 0x13c0f881551086) (w 0x19c455188e2802b 0xbe401864d0db2 0x4423b82d712f1 0x138c01740118156))) (q (q (w 0x43c421804d00da 0x144c215402f83e2 0xbc046821f000e 0x210c02680d70022) (w 0xbe432800783e2 0x11f401684a502f5 0x7c40068033005e 0x5540278b3d01ae)) (q (w 0xc9c024402d802a 0x16b4016888309da 0x2cf40068033002a 0x6c200ac155009e) (w 0x62436c826d0252 0x542588c1d0022 0x35c0068033167a 0x7c40aa8843009a)))) (q (q (q (w 0x61c0d84015809e 0x1340088189005b 0x6240c380348023 0x7600e8842805f) (w 0x22ac0f880111085 0x554027801d01ae 0x11ac03b81b88023 0x63c12580b7067e)) (q (w 0x210c026801d0022 0x22ac00a81f102aa 0x1c0a008c04f01ae 0x41c08184690032) (w 0x210c4dc83410512 0xb440ca80d702aa 0x5407c8011009e 0x70407385f28023))) (q (q (w 0x1a0a00ac01100f6 0x12200cc75d02ce 0x540a8401d8446 0x54200ac0e702aa) (w 0x1ec278403582aa 0x39c00a8011006a 0x240c11f80b2802b 0x55445980150312)) (q (w 0x19c11f818c806b 0x7cc36f404f81ae 0xbbc019803d0166 0x4401a804f09e2) (w 0x56201ac1551166 0x70406b814b00ea 0x540088035017e 0xfaa01ac1551166)))))) (q (q (q (q (q (w 0x55445980350242 0x11201ac0150022 0x1aa01ec8ab1062 0x177c12380330942) (w 0x160408c826f006e 0x4408884f1017e 0xccc1f54045806a 0x440aa88b3031a)) (q (w 0x5602280d7002a 0x5401b85e30131 0xba008c0350022 0x2f6c10240158322) (w 0xd60308155005f 0x116474825f071d 0x1b22027c25f0141 0x17842e0815f008a))) (q (q (w 0xd60aa80350ebe 0x1160a680cf009d 0x11408b81150d69 0x17040af86c904be) (w 0x1160aa875f0bc2 0x3416f80350091 0x3da01ac0450022 0x7c35a404582e2)) (q (w 0xf9c3c784e311d2 0x1a140b8803503ee 0xa2c3d74045808a 0x13e1a085d50ce6) (w 0x1ae02680b90d69 0x2c441a081ff009d 0x1aa027c17105b6 0x210c56a81f10046)))) (q (q (q (w 0x13c3e684530f3e 0x8e022844d02e2 0x2ca022c00d0c95 0x122027c00d0dbe) (w 0x20c0304045808a 0x1d6012804480d7 0x62c36f833505c5 0x1e7c0228b9f031a)) (q (w 0x3439680c70192 0x1aa022c0230d56 0x114024806b856a 0x1aac03a87cd0b7a) (w 0x8e006872d0046 0x1fa022cb9f0055 0xbd412c4075804a 0x1e65ff804880ef))) (q (q (w 0x1e5203fc21506b9 0x55a041c89d06ae 0x8f4079408d8096 0x8f41f781308143) (w 0x2de14f80408157 0x2e61f281130ca5 0x2e200bc0171699 0xbec3b3407780ee)) (q (w 0xd5c04187d28173 0x31611980768107 0x32e26684cf1435 0xa9a067c4050091) (w 0x3ac05e40398072 0x1134155836881b7 0x3ae0c5836317f6 0x7c0c580630059))))) (q (q (q (q (w 0x2bc1b1402d83ba 0xd5c0da820680c7 0x612057c0bd00b2 0x183444e844d091a) (w 0x3e6373880281ef 0x12201cc0db0071 0x114c10340db8c76 0x76412384030082)) (q (w 0x4413341038942 0x1d342ef87da820f 0x1d603a80408217 0x33202fc05f0e79) (w 0x94c02440cd81c6 0x44e118868281c7 0xfd208ac6e70219 0x3f60c5820301fa))) (q (q (w 0x9f2094c2430091 0x44046412f80aa 0x1b7c0068128811b 0x4a636f81288263) (w 0x52e00881d102ad 0x1d1439e81bb0ced 0x43405d820482b3 0xbc03040bb858e)) (q (w 0x1b7c121402f8a86 0xbc2a1813082bf 0xdbc06581ea82c7 0x114422783e5113a) (w 0x56400380408197 0xc9c2768a831006 0xcac57d81c9167a 0x178c19d83b3080a)))) (q (q (q (w 0x3040b1802b004a 0x1e022853d0b5a 0x64c0d480d7012d 0x9940dc849d02f6) (w 0x62c4598517040a 0x2e3a04bc00d0166 0x1a8460e8a83167a 0x2e443f381b70cfa)) (q (w 0x10422985451006 0x1e443ca80dd012e 0x244c0fa40c1801a 0x7dc371866f0cae) (w 0x10422985d900fa 0x1c00e80c1012e 0x2a0c17f40d782c6 0x200c0dd868b183a))) (q (q (w 0x7dc4a68b3d0a8a 0x1f4c1f280970082 0x7406080d70f8a 0x1d6204bc163000e) (w 0x2bec0e280b70316 0x42c51685cf07ca 0x1c0b180c1012e 0xd2c4cb4097803a)) (q (w 0x2ec26182e117be 0x88c0298096816f 0x18404540978a7a 0x8140ea8993040a) (w 0x1c04b81631326 0x1042d981e68177 0x25c05d8007009e 0x13e11181e6800f))))))))) (q (q (q (q (q (q (q (w 0x25e006800703b5 0x1540fb80b71111 0x3409740b7801a 0x10c404b80b70186) (w 0x14f4006800702c6 0x340038079012f 0x1e006809702be 0x1d2433b8c150fcd)) (q (w 0x72457d833a80f3 0xac01283b3080a 0x7da015c00702e2 0x5044184097929a) (w 0xcf428b848b028e 0x3404b80b30316 0x1c0b986e302e2 0x88c029802b0a86))) (q (q (w 0x7dc0e98c1e8057 0x42c57d81c4812f 0x68204bc0970b9e 0xfbc345866d09d2) (w 0xdd204bc0970ffe 0x1ab436587d50fee 0x5c40b9816d012e 0x14c0d7802b000e)) (q (w 0x179403c402b8446 0x1c0b881730092 0x8e0d7802b0046 0xae16381ab0219) (w 0x8c03cc0250039 0x6a04bc53d0047 0x1a6433b873d182a 0x2cc06480408037)))) (q (q (q (w 0x2e7c5f7821700d6 0x8c0068143003a 0x5c404b86df0446 0x25c11181e7000e) (w 0x38427486ac8047 0x25e0d9880280d7 0xa4a043c0871005 0x83415e40b7841a)) (q (w 0x30648388028177 0x200a061c2c11005 0x253c40140c981fe 0x38619c880281af) (w 0x200a07fc7271005 0xacc401410d82fe 0x506106829a825f 0x200a0a3c4e11005))) (q (q (w 0x60c4014159846e 0x2e106800a82bf 0x200a049c0931005 0x45440140398072) (w 0x58e1358802822b 0x6620abc01102ad 0x5544de817b8942 0x19ac095865682ff)) (q (w 0x2cf44898a83171e 0x4ae60e866f11d2 0x47e08f8b810299 0x238403d8b8102a1) (w 0x5ec616836f023e 0x25340aa866f02ae 0x16cc00881550256 0x1b0203dc02302ae))))) (q (q (q (q (w 0x19f4370815d04be 0x5f41e7411f82aa 0x34c40f81508257 0x55c08f836f0256) (w 0x1b02069c15511d2 0x1b424f812702ba 0xea40908569029e 0x5fc0ab815501a6)) (q (w 0x150c011807b0dc6 0x244c326407b84ae 0x1b1a069c66f11d2 0x554354815b02f6) (w 0xc44078813a823f 0x46451c85f30942 0x34c341815d0d8e 0x8c0aa807b023e))) (q (q (w 0x3c6099878c80f7 0x1b6433585df0395 0x244c42d86e10cae 0x47e0aa866f11d2) (w 0x12c08581b70389 0x55c12b81a5023e 0x47e03d85430046 0x28b406e81bb0135)) (q (w 0x55c08f82570096 0x12e03d85430046 0x12c2e780f10f81 0x150c01181570b66) (w 0x8a025c53d00f6 0x12e0258025011a 0xfa017c02f0091 0x16cc0178993040a)))) (q (q (q (w 0x8c0ab804b02aa 0x5c412786968047 0x19d42a1872307ce 0x8c019800702e6) (w 0x8d4071402f801a 0x940a1872b0e5e 0xf9c037802f0e66 0x19d412b85430e46)) (q (w 0x1cb4019800702e6 0x4fa017c023001a 0x150c391800d0066 0x1ae40178735092e) (w 0x1c0b9867502da 0x8c006872d0066 0x1c6c2f28130800f 0x1c282800d0046))) (q (q (w 0x363208180800f 0x88c011c00704f5 0x5bc47c812e805f 0x2840e480ad1226) (w 0xdc04c8afb169a 0x1c3a28749038e 0x41401782b10446 0x14f411180cf0446)) (q (w 0x3dc0658180805f 0x1d5407b823a806f 0x1c3a9876103ca 0x12e5a68256807f) (w 0x39c22584bf0111 0x1d2414689f10166 0x1f0203dc07d0cae 0xc34371891300d6)))))) (q (q (q (q (q (w 0x16403d818103ee 0x1f415882230cae 0x3b202cc28d0f82 0x16428184a10cd2) (w 0xac4003804b0e92 0x150c017803f016a 0x2a201fc28d04ae 0x1c3ae876105d2)) (q (w 0x16600383228097 0x140c13981490c99 0x6409684a10232 0x2a6200cc155000e) (w 0x1a1c25081190a06 0x640ba807d0ee6 0x5540b381650212 0xfc00881570096))) (q (q (w 0x66017854304ae 0x141414680370c19 0x1f4c3e287950f0a 0x140c0a4866a806f) (w 0x1b403884a10232 0x23c0b2849f0212 0xdc0aa81570122 0x1e543e987c507ca)) (q (w 0x1c2a180190eca 0x1cda00cc53d005e 0xbe11180070172 0xde00c80ff0039) (w 0xdc00e8b4d1459 0xbe00c802f0562 0x1cdc3b385df0295 0x5d42e74037800e)))) (q (q (q (w 0x55c01b801d145a 0x12200ec019005e 0x64111801d0216 0x6611180530a7a) (w 0x16200ec2fd04ed 0x5bc069402f804a 0xfe00c8044806f 0xae16385870055)) (q (w 0x11601f8019051a 0x1b7c27480b30019 0x1d2439b803f0cce 0x94146801917de) (w 0xa3404e8049000e 0xbc407d82e0801b 0x1b7c022403f84aa 0x12e08c8092808b))) (q (q (w 0x1a1409282f7076a 0xac401a8b4d0142 0x187c5f78c3d0bca 0x1c00680190116) (w 0x3400c8044801b 0x136a006c019009e 0x1c00c861f051a 0x116569800c806b)) (q (w 0x11401a86bf0ccd 0x22c00c806104ba 0x34114801900b6 0x94404f400d80f2) (w 0x2ffc191401981be 0x7b4003800d1046 0x9c11c40358a86 0x1c06d4045806a))))) (q (q (q (q (w 0xd2027c035004e 0x1a9412c40598336 0x3a41b68a3b022e 0x313440e82330162) (w 0x11400680590d22 0x13e0f68035009e 0x24024802d1039 0x150c36f8045009e)) (q (w 0x41a016c035004e 0x14fc01a802d004e 0x7e445280be804f 0xb60aa811d0102) (w 0x5540e084ef017d 0x1165f08734806b 0x1c027c24d0eb9 0x9a02cc027004a))) (q (q (w 0x16a40df405b80a6 0x9c01287490e8a 0xbd400b406183da 0x1ba43d4825905e6) (w 0x301c2d4823303c2 0x150c006805b18ca 0x5e02c806103da 0x166128824904e1)) (q (w 0x1640c4818700d1 0x80c1208047003e 0x1c6c022872e80b3 0xac39a4045801a) (w 0x1c7438d872f17c2 0x9c0f6800d000e 0xae2a186df002e 0x1b6202cc059004d)))) (q (q (q (w 0xac0138047003e 0x16c00f828080b7 0x9c02381ed000e 0x6400b802b00b2) (w 0x7b400b802b008e 0x2a9a00bc53f004e 0x11d40e68a6f01a2 0xd4016812316f6)) (q (w 0x34019815516fe 0x13a00bc017000e 0x1a5a00cc0071686 0x2ac2308675028e) (w 0x1cbc3998139026e 0x6600c8017001a 0x1404b80e50529 0x14c00cc0190086))) (q (q (w 0x23fc0af401f96ca 0x2dac15b80e9048a 0x7c0748163002e 0x9e06a8158803f) (w 0x6600c801f00e9 0x8a00fc00d03b5 0x194a015c019037e 0x17c5a6860d0b7e)) (q (w 0xac20285e30a16 0x5c00c80230466 0x1d3437b80c48047 0xc742d082610b52) (w 0x5c00c80070046 0x1d72015c0530047 0xb601585a9000e 0xd63a286e900ed))))))) (q (q (q (q (q (q (w 0x8cc2d48017062e 0x642da802b005a 0xecc05340198046 0x43c17540198032) (w 0xaac06180648047 0x1c743b280430072 0x190a015c00d000e 0x5c06680c10232)) (q (w 0xb600680070e3a 0x643a980fd0559 0xac0168007002e 0x64003801703ca) (w 0x1d9401280568057 0x1042d781f708a6 0x1c0f2875d0056 0x6402a402b802e))) (q (q (w 0x3402a402d801a 0xb940f780c88073 0x3840d180c31362 0xc043825701ae) (w 0x86400382690086 0x3e408040478866 0x5c027c18b17f6 0x64016804701d2)) (q (w 0x95c5ff827c805b 0x191202ac02d001a 0x9fc10b80a1004e 0x95c024866717de) (w 0x1400480e10556 0xac021881d0006 0x432001c055005a 0xb3402e84a108fa)))) (q (q (q (w 0x16101897f059e 0xa64142876f00b9 0x1b7c034800501aa 0x95c101819f022a) (w 0x15e0298002800b 0x2b5c110804b0d05 0x1d143c683e50fe2 0x5c02b85af1852)) (q (w 0xc00280410056 0x1c00c802d00aa 0x1d7407587648007 0x160748017000e) (w 0x3a40c5873f17f5 0xc00c8039000a 0x3a40314005802e 0xe400380170eaa))) (q (q (w 0x82c527402b8032 0x40401e844d0dbe 0x3a40c5836317f6 0xac016c01702ee) (w 0x1600c8039000a 0x7dc022803f1111 0x1c38e87230862 0xc00c8017001a)) (q (w 0x794115402b800a 0xc201cc017000e 0x1e3427489130dc6 0xc6a018c79501ea) (w 0x7dc229894d1226 0xabc1f2836f079e 0x10c01c803107ca 0x1402080170006))))) (q (q (q (q (w 0x1c112402b8056 0xac01280050082 0x1e342d781be8063 0xd201cc025002e) (w 0x8cc01c80490b5e 0xac2da80250062 0xe00180050082 0x30bc12b8c3d0091)) (q (w 0xc3978019008e 0x3a40274005801a 0x64006872f037a 0xc00b8005004a) (w 0xf44000819c800b 0xe643f680a3082e 0x2bc108808314ba 0x21402083d502f2))) (q (q (w 0x1f0434880490956 0x1cbc3c887b10de2 0x5c0028019001a 0x1d82000c0030fa6) (w 0xc3978007005a 0x160008019001a 0x6f200cc12104b5 0xc0028001004a)) (q (w 0x82429682128003 0x1621e82128007 0x2fc40c88a5009a 0x5543828003000e) (w 0xe00680010066 0x1c0e0816909e1 0xc00680010066 0x2bbc026845a8007)))) (q (q (q (w 0xae1678819114a 0x44405f816503f1 0xae0aa87050056 0x229407080bb0129) (w 0x19c08b82cf01aa 0xac0e084f116f6 0x340198155000e 0xe00080030057)) (q (w 0xcc00180090085 0x1dd2016c001001a 0x1a7c452806d0996 0x55c0aa802902c2) (w 0x3ba014c76b0012 0x229409a82a700da 0x3c16780d5004e 0x59434f40278026))) (q (q (w 0x5c014802d004e 0x55400680330efa 0xc00080070ea6 0x7f2001cad30003) (w 0x21c05e879507ce 0x7a4063814d02a6 0x9e08c812303ee 0x6447480bd0cd5)) (q (w 0xa606a816f1226 0xc8a016c53d0001 0xc54003802d173e 0x64002402d8006) (w 0x20a2002c0d502de 0x19c278401980de 0x554003825f028a 0xc6006803303f2)))))) (q (q (q (q (q (w 0x46403381650221 0x1c0e78754806b 0x3a405b4039802e 0x193201ec0170016) (w 0x16ac017403b8076 0x7c016803d0082 0x4640a9402f8006 0x2c01780e50176)) (q (w 0xbe00b8003003e 0x190a01ec0530059 0x1d1446180bb0046 0x16a407481410eba) (w 0x5c003803d060e 0xb4001802f004a 0x441134003803e 0xe01680250006))) (q (q (w 0x4024853d17fd 0x199a008c00d1046 0x1245ec8bef0206 0xc00080170a7a) (w 0x3a40c6401f8232 0x9e00b80268047 0x82016c1f90071 0x6c00e80150556)) (q (w 0x5340a9816b00a2 0x7a424680c70912 0x8c020806703f6 0x5c00580030232) (w 0x25340208027005a 0x46403380030046 0x2072005c01f0022 0x4408c800b0046)))) (q (q (q (w 0xd7c192400b8006 0x2fec0d3892704f2 0x407483630316 0x5600180170022) (w 0x27b2002c9130009 0x18dc14f83e3032e 0xbdc07986d7045a 0xaec0d683050602)) (q (w 0x643228029042e 0x2fbc09e866706de 0x14f41da861f17b2 0x44000800715a6) (w 0x54020800b002e 0x98c5fd40158092 0x207435280e90316 0x2c00a863b189a))) (q (q (w 0x440018017000e 0x1c01a80308017 0x46005800d0066 0x440e08005017d) (w 0x340058033000e 0x9429e8128800b 0x12005c001000a 0x4045fd401180a6)) (q (w 0x4200ac0e90316 0x1d7400a80410b5e 0x400b800712e2 0x1e0058003000a) (w 0x44c08d852d0075 0x8ba00cc78d03ba 0x13d416685610a62 0x127406c81df0436))))) (q (q (w 0x78c17c80a5058e 0x1cc28c401b80fe 0x1a0c00d8c29006e 0x78400c82210462) (w 0x1db42d787450f1a 0x25c400a80410022 0x14f4012801715a6 0xac00080030016)) (q (w 0x102000c007000a 0x3c00989030076 0x2405e8785004a 0x800d0e42) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h48 h79 h93 h95 h109 h111 h112 h115 h123 h125 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2400066 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1114 82),(R Z2063 u112 112),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u79 Z335 79),(R u82 Z1323 82),(R u109 Z2320 109),Z3911⟩,⟨Z611,Z1512,(R Z2697 u115 115),Z4019⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1813 34),Z2977,Z4098⟩⟩,⟨⟨(R u65 Z126 65),(R u119 Z1168 119),(R u98 Z2148 98),(R u63 Z3266 63)⟩,⟨Z405,(R (R Z1389 u95 95) u123 123),(R u109 Z2365 109),Z3928⟩,⟨(R u109 (R u79 Z659 79) 109),(R u63 Z1560 63),Z2768,Z4037⟩,⟨Z917,(R u109 Z1886 109),(R u63 Z3019 63),Z4120⟩⟩,⟨⟨(R u1 Z207 1),Z1211,Z2205,Z3498⟩,⟨Z497,Z1423,Z2499,Z3949⟩,⟨(R u79 Z751 79),(R (R Z1655 u95 95) u128 128),(R u127 (R u119 Z2841 119) 127),(R Z4057 u93 93)⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),(R Z3092 u188 188),(R Z4154 u115 115)⟩⟩,⟨⟨Z288,Z1248,(R u48 Z2242 48),Z3842⟩,⟨(R u79 Z551 79),Z1442,(R (R Z2616 u55 55) u179 179),Z3994⟩,⟨Z794,(R u98 Z1736 98),(R Z2911 u128 128),Z4075⟩,⟨Z1038,Z2011,(R u63 Z3135 63),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1121 82),Z2093,(R u63 Z3232 63)⟩,⟨(R u79 Z344 79),(R u82 Z1331 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3915⟩,⟨Z615,Z1538,(R (R Z2721 u55 55) u181 181),Z4023⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),Z2991,Z4103⟩⟩,⟨⟨(R u65 Z130 65),Z1184,(R u98 Z2157 98),(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u65 Z434 65),(R (R Z1393 u95 95) u123 123),(R u63 (R u48 Z2388 48) 63),(R Z3934 u115 115)⟩,⟨Z702,(R u63 Z1571 63),Z2787,Z4043⟩,⟨Z937,(R u109 Z1898 109),(R u63 Z3029 63),(R Z4141 u115 115)⟩⟩,⟨⟨(R u65 Z226 65),Z1217,(R (R Z2221 u111 111) u123 123),Z3635⟩,⟨Z522,Z1427,(R Z2538 u115 115),Z3956⟩,⟨(R (R u79 Z771 79) u95 95),(R u34 (R u1 Z1666 1) 34),(R u119 (R Z2855 u115 115) 119),(R Z4061 u93 93)⟩,⟨(R u82 Z999 82),Z1958,Z3111,Z4158⟩⟩,⟨⟨(R Z298 u66 66),Z1265,Z2258,Z3854⟩,⟨(R u79 Z557 79),(R Z1469 u157 157),Z2652,(R Z4005 u115 115)⟩,⟨(R u79 Z804 79),(R u98 Z1742 98),(R Z2935 u185 185),Z4079⟩,⟨(R Z1070 u93 93),Z2021,Z3185,(R Z1070 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1153 u55 55) u151 151),Z2106,(R u63 Z3237 63)⟩,⟨Z383,(R Z1364 u155 155),(R u48 Z2342 48),Z3920⟩,⟨Z624,Z1542,(R u119 Z2729 119),Z4029⟩,⟨(R u82 Z903 82),(R u98 Z1839 98),Z2997,Z4110⟩⟩,⟨⟨Z176,Z1190,(R u98 Z2163 98),(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u65 Z443 65),Z1401,(R u48 Z2448 48),Z3938⟩,⟨Z710,(R Z1630 u160 160),Z2794,Z4047⟩,⟨Z951,(R u34 Z1916 34),(R u63 Z3036 63),Z4145⟩⟩,⟨⟨(R u65 Z233 65),Z1225,(R u48 Z2228 48),Z3661⟩,⟨Z541,Z1432,(R u34 (R u18 Z2561 18) 34),Z3960⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u98 (R u65 Z1692 65) 98),(R (R Z2883 u55 55) u184 184),Z4065⟩,⟨(R u82 Z1009 82),(R (R Z1984 u55 55) u167 167),(R (R Z3118 u123 123) u128 128),Z4162⟩⟩,⟨⟨Z316,(R Z1286 u93 93),(R Z2270 u112 112),Z3899⟩,⟨Z594,Z1500,Z2665,Z4009⟩,⟨(R u79 Z809 79),Z1777,(R (R Z2959 u123 123) u125 125),Z4090⟩,⟨(R Z1075 u93 93),Z2041,(R Z3200 u190 190),(R Z1075 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1161,(R u34 Z2125 34),(R u63 Z3243 63)⟩,⟨Z401,Z1370,(R u109 Z2361 109),(R Z3924 u93 93)⟩,⟨(R u109 (R u79 Z648 79) 109),(R Z1549 u93 93),(R Z2751 u125 125),Z4033⟩,⟨(R u82 Z910 82),Z1852,Z3013,Z4116⟩⟩,⟨⟨(R Z190 u66 66),Z1199,(R Z2195 u171 171),Z3488⟩,⟨(R u65 Z450 65),Z1412,(R (R u48 Z2459 48) u176 176),Z3944⟩,⟨Z719,Z1646,Z2804,(R Z4051 u93 93)⟩,⟨(R Z966 u115 115),(R u98 Z1937 98),Z3075,Z4149⟩⟩,⟨⟨Z244,Z1230,(R u48 Z2235 48),Z3774⟩,⟨Z546,Z1438,(R u98 (R u82 Z2587 82) 98),(R Z3986 u93 93)⟩,⟨Z789,(R u98 Z1730 98),(R u119 Z2889 119),Z4071⟩,⟨Z1021,Z1997,(R Z3123 u128 128),Z4166⟩⟩,⟨⟨Z330,(R u18 Z1306 18),(R Z2275 u112 112),Z3903⟩,⟨Z607,Z1504,Z2692,Z4014⟩,⟨Z820,(R Z1795 u115 115),Z2965,Z4094⟩,⟨(R u82 Z1107 82),(R Z2058 u112 112),Z3222,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1115 82),Z2064,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u79 Z340 79),(R u82 Z1325 82),(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3912 u115 115)⟩,⟨Z612,Z1513,Z2699,Z4020⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),Z2978,Z4099⟩⟩,⟨⟨(R u65 Z127 65),(R u119 Z1174 119),(R u98 Z2151 98),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u1 Z421 1),(R (R Z1390 u95 95) u123 123),Z2374,Z3929⟩,⟨Z671,(R u63 Z1562 63),Z2778,Z4038⟩,⟨Z924,(R u109 Z1887 109),(R u63 Z3023 63),Z4121⟩⟩,⟨⟨(R u1 Z213 1),Z1213,Z2211,Z3553⟩,⟨(R Z509 u66 66),Z1424,Z2512,Z3950⟩,⟨(R u79 Z752 79),(R (R Z1656 u95 95) u128 128),(R u127 (R u119 Z2846 119) 127),(R Z4058 u93 93)⟩,⟨(R u18 Z985 18),(R u98 Z1949 98),(R Z3093 u188 188),(R Z4155 u115 115)⟩⟩,⟨⟨Z289,Z1254,Z2252,Z3847⟩,⟨Z554,Z1444,(R (R Z2619 u55 55) u179 179),Z3995⟩,⟨(R u48 Z795 48),(R u98 Z1737 98),Z2912,Z4076⟩,⟨Z1052,(R u48 Z2016 48),(R u63 Z3137 63),Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1126,(R u109 Z2096 109),(R u63 Z3233 63)⟩,⟨(R u79 Z346 79),(R u82 Z1332 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3916⟩,⟨Z616,Z1539,(R (R Z2722 u55 55) u181 181),Z4026⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1836 98),Z2992,Z4107⟩⟩,⟨⟨Z139,Z1186,(R u98 Z2158 98),(R u63 Z3271 63)⟩,⟨(R u65 Z437 65),Z1394,(R u63 (R u48 Z2390 48) 63),Z3935⟩,⟨Z703,Z1606,Z2788,(R Z4044 u115 115)⟩,⟨Z941,Z1901,(R u63 Z3030 63),(R Z4142 u115 115)⟩⟩,⟨⟨(R u65 Z227 65),Z1222,(R (R Z2222 u111 111) u123 123),Z3637⟩,⟨Z528,Z1428,(R u34 (R u18 Z2551 18) 34),Z3957⟩,⟨(R (R u79 Z772 79) u111 111),(R u34 (R u1 Z1668 1) 34),Z2859,(R Z4062 u93 93)⟩,⟨(R u82 Z1000 82),(R (R Z1979 u55 55) u167 167),Z3112,Z4159⟩⟩,⟨⟨(R Z299 u66 66),Z1277,Z2259,Z3866⟩,⟨Z558,(R Z1470 u157 157),Z2653,(R Z4006 u115 115)⟩,⟨(R u79 Z805 79),(R u98 (R Z1745 u66 66) 98),(R Z2938 u185 185),Z4080⟩,⟨(R Z1071 u93 93),(R u48 Z2025 48),Z3197,(R Z1071 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1154 u55 55) u151 151),(R u109 Z2109 109),(R u63 Z3239 63)⟩,⟨Z385,(R Z1366 u155 155),(R u48 Z2343 48),Z3921⟩,⟨Z626,Z1545,(R u119 Z2730 119),Z4030⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),Z2998,Z4111⟩⟩,⟨⟨Z184,Z1191,Z2170,Z3317⟩,⟨(R u65 Z446 65),Z1403,(R (R u48 Z2456 48) u176 176),Z3939⟩,⟨Z713,(R Z1631 u160 160),Z2795,Z4048⟩,⟨Z960,(R u34 Z1922 34),(R u63 Z3037 63),Z4146⟩⟩,⟨⟨(R u65 Z237 65),Z1226,(R u48 Z2229 48),Z3703⟩,⟨(R u79 Z543 79),Z1433,(R u98 (R u82 Z2577 82) 98),Z3982⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 (R u65 Z1694 65) 98),(R (R Z2884 u55 55) u184 184),Z4066⟩,⟨(R u82 Z1010 82),(R u119 Z1987 119),(R (R Z3119 u123 123) u128 128),Z4163⟩⟩,⟨⟨Z319,(R u18 Z1290 18),(R Z2271 u112 112),Z3900⟩,⟨Z597,Z1501,Z2671,Z4010⟩,⟨(R u79 Z811 79),Z1779,(R (R Z2960 u123 123) u125 125),(R Z4091 u115 115)⟩,⟨(R u18 Z1087 18),Z2044,(R Z3201 u190 190),(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u119 Z1162 119),(R u34 Z2131 34),(R u63 Z3246 63)⟩,⟨Z402,Z1375,(R u109 Z2362 109),Z3925⟩,⟨(R u109 Z651 109),(R Z1550 u93 93),Z2753,(R Z4034 u93 93)⟩,⟨(R u82 Z912 82),(R Z1874 u45 45),Z3015,Z4117⟩⟩,⟨⟨(R Z191 u66 66),Z1200,(R Z2196 u171 171),Z3493⟩,⟨(R u65 Z452 65),Z1413,(R (R u48 Z2460 48) u176 176),(R Z3945 u93 93)⟩,⟨Z720,Z1649,Z2805,(R Z4052 u93 93)⟩,⟨(R Z967 u115 115),(R u98 Z1938 98),Z3086,Z4150⟩⟩,⟨⟨Z275,Z1231,(R u48 Z2236 48),Z3800⟩,⟨Z547,Z1439,Z2596,Z3987⟩,⟨(R u48 Z790 48),(R u98 Z1731 98),(R u119 Z2892 119),Z4072⟩,⟨Z1023,(R u119 Z2000 119),(R u63 Z3125 63),Z4167⟩⟩,⟨⟨(R u79 Z331 79),(R u82 Z1316 82),(R u109 Z2307 109),Z3905⟩,⟨Z608,Z1507,Z2693,Z4016⟩,⟨(R Z829 u112 112),(R Z1796 u115 115),Z2966,Z4095⟩,⟨(R u82 Z1108 82),(R Z2059 u112 112),Z3223,(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1119 82),(R Z2086 u45 45),(R Z3228 u125 125)⟩,⟨(R u79 Z341 79),(R u82 Z1328 82),(R (R u109 Z2324 109) u111 111),Z3913⟩,⟨Z613,Z1514,Z2700,Z4021⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),Z2989,Z4100⟩⟩,⟨⟨(R u65 Z128 65),(R Z1176 u95 95),(R u98 Z2152 98),(R u63 Z3268 63)⟩,⟨(R u1 Z423 1),(R Z1391 u123 123),Z2375,Z3932⟩,⟨Z698,(R u63 Z1566 63),Z2781,Z4039⟩,⟨Z935,(R u109 Z1892 109),(R u63 Z3024 63),Z4122⟩⟩,⟨⟨(R u65 Z221 65),Z1214,(R (R Z2217 u111 111) u123 123),Z3585⟩,⟨(R Z510 u66 66),Z1425,Z2513,Z3954⟩,⟨(R u79 Z755 79),(R (R Z1657 u95 95) u128 128),(R u127 (R u119 Z2847 119) 127),(R (R Z4059 u93 93) u115 115)⟩,⟨(R u82 Z997 82),(R u98 Z1950 98),(R Z3094 u188 188),(R Z4156 u115 115)⟩⟩,⟨⟨(R Z295 u66 66),Z1259,Z2253,Z3848⟩,⟨(R u79 Z555 79),Z1446,(R (R Z2620 u55 55) u179 179),Z3996⟩,⟨(R u48 Z796 48),(R u98 Z1739 98),(R Z2933 u185 185),Z4077⟩,⟨Z1053,(R u48 Z2019 48),(R u63 Z3139 63),Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1129,(R u109 Z2102 109),(R u63 Z3235 63)⟩,⟨Z349,Z1341,Z2329,Z3917⟩,⟨Z617,Z1540,(R (R Z2726 u55 55) u181 181),Z4027⟩,⟨(R u82 Z901 82),(R u98 Z1837 98),Z2994,(R Z4108 u115 115)⟩⟩,⟨⟨Z172,Z1187,(R u98 Z2160 98),(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u65 Z440 65),Z1398,(R u63 Z2399 63),Z3936⟩,⟨Z704,(R Z1628 u160 160),Z2789,Z4045⟩,⟨Z948,Z1905,(R u63 Z3031 63),Z4143⟩⟩,⟨⟨(R u65 Z231 65),Z1223,Z2223,Z3639⟩,⟨Z532,Z1429,(R u34 (R u18 Z2557 18) 34),Z3958⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),(R (R Z2880 u55 55) u184 184),(R Z4063 u93 93)⟩,⟨(R u82 Z1007 82),(R (R Z1982 u55 55) u167 167),Z3113,Z4160⟩⟩,⟨⟨Z300,(R Z1282 u93 93),Z2265,Z3895⟩,⟨Z562,(R Z1471 u157 157),Z2654,Z4007⟩,⟨(R u79 Z806 79),Z1746,Z2947,Z4081⟩,⟨Z1072,(R u48 Z2028 48),(R Z3198 u190 190),Z1072⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1155 u55 55) u151 151),Z2114,(R u63 Z3240 63)⟩,⟨Z397,(R Z1367 u155 155),(R u48 Z2344 48),Z3922⟩,⟨(R u79 Z645 79),Z1546,Z2732,Z4031⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),Z3003,Z4112⟩⟩,⟨⟨Z185,Z1192,(R Z2191 u171 171),Z3318⟩,⟨(R u65 Z447 65),Z1404,(R (R u48 Z2457 48) u176 176),Z3942⟩,⟨Z716,Z1643,Z2799,Z4049⟩,⟨Z964,(R u98 Z1932 98),Z3071,Z4147⟩⟩,⟨⟨(R u65 Z238 65),Z1227,(R u48 Z2230 48),Z3756⟩,⟨(R u79 Z544 79),Z1436,(R u98 (R u82 Z2583 82) 98),Z3984⟩,⟨Z777,(R u98 (R u65 Z1695 65) 98),(R u119 Z2886 119),Z4067⟩,⟨(R u82 Z1011 82),Z1988,(R (R Z3120 u123 123) u128 128),Z4164⟩⟩,⟨⟨(R u79 Z328 79),(R u18 Z1299 18),(R Z2272 u112 112),Z3901⟩,⟨Z598,Z1502,Z2690,Z4012⟩,⟨Z815,Z1781,(R (R Z2961 u123 123) u125 125),(R Z4092 u115 115)⟩,⟨(R u18 Z1089 18),Z2053,Z3220,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u119 Z1165 119),(R u34 Z2134 34),(R (R u63 (R Z3247 u55 55) 63) u191 191)⟩,⟨Z403,Z1381,(R u109 Z2363 109),Z3926⟩,⟨(R u109 Z653 109),(R Z1551 u93 93),Z2755,Z4035⟩,⟨(R u82 Z914 82),(R Z1877 u45 45),Z3016,(R Z4118 u115 115)⟩⟩,⟨⟨(R Z193 u66 66),Z1202,Z2198,Z3495⟩,⟨Z455,Z1415,(R (R u48 Z2461 48) u176 176),Z3946⟩,⟨Z721,(R Z1653 u95 95),(R u127 (R u119 Z2834 119) 127),(R Z4053 u93 93)⟩,⟨(R Z969 u115 115),(R u98 Z1942 98),Z3087,Z4152⟩⟩,⟨⟨Z276,Z1235,(R u48 Z2240 48),Z3813⟩,⟨Z548,Z1440,Z2603,Z3988⟩,⟨(R u48 Z792 48),(R u98 Z1732 98),Z2897,(R Z4073 u115 115)⟩,⟨Z1025,(R u119 Z2003 119),(R u63 Z3126 63),Z1025⟩⟩,⟨⟨Z333,(R u82 Z1319 82),(R u109 Z2309 109),Z3906⟩,⟨Z609,Z1509,(R Z2695 u115 115),Z4017⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1798 u115 115),Z2971,Z4096⟩,⟨(R u82 Z1109 82),(R Z2061 u112 112),(R (R Z3224 u125 125) u128 128),(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1120 82),(R u109 Z2091 109),(R Z3229 u128 128)⟩,⟨(R u79 Z343 79),(R u82 Z1329 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3914⟩,⟨Z614,Z1516,Z2707,Z4022⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),Z2990,Z4102⟩⟩,⟨⟨(R u65 Z129 65),Z1182,(R u98 Z2154 98),(R u63 Z3269 63)⟩,⟨(R u1 Z426 1),(R (R Z1392 u95 95) u123 123),(R Z2381 u112 112),Z3933⟩,⟨Z700,(R u63 Z1568 63),Z2782,Z4042⟩,⟨Z936,(R u109 Z1893 109),(R u63 Z3025 63),Z4123⟩⟩,⟨⟨(R u65 Z225 65),Z1216,(R (R Z2219 u111 111) u123 123),Z3632⟩,⟨Z512,Z1426,(R Z2537 u115 115),(R Z3955 u115 115)⟩,⟨(R u79 Z761 79),(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2852 119) 127),(R Z4060 u93 93)⟩,⟨(R u82 Z998 82),Z1955,(R Z3096 u188 188),(R Z4157 u115 115)⟩⟩,⟨⟨(R Z296 u66 66),Z1264,Z2257,Z3849⟩,⟨(R u79 Z556 79),Z1465,Z2647,Z4004⟩,⟨(R u48 Z797 48),(R u98 Z1740 98),(R Z2934 u185 185),Z4078⟩,⟨Z1059,(R u48 Z2020 48),Z3177,Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1151 u55 55) u151 151),(R u109 Z2103 109),(R u63 Z3236 63)⟩,⟨Z382,(R Z1363 u155 155),(R u48 Z2341 48),Z3918⟩,⟨Z618,Z1541,(R u119 Z2727 119),(R Z4028 u115 115)⟩,⟨(R u82 Z902 82),(R u98 Z1838 98),Z2995,Z4109⟩⟩,⟨⟨Z175,Z1189,(R u98 Z2161 98),(R u63 Z3273 63)⟩,⟨(R u65 Z441 65),Z1400,(R u48 Z2446 48),Z3937⟩,⟨Z705,(R Z1629 u160 160),Z2793,Z4046⟩,⟨Z949,(R u34 Z1910 34),(R u63 Z3035 63),Z4144⟩⟩,⟨⟨(R u65 Z232 65),Z1224,(R u48 Z2224 48),Z3641⟩,⟨(R u79 Z539 79),Z1430,(R u34 (R u18 Z2560 18) 34),Z3959⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 (R u65 Z1689 65) 98),(R (R Z2881 u55 55) u184 184),(R Z4064 u93 93)⟩,⟨(R u82 Z1008 82),(R (R Z1983 u55 55) u167 167),Z3117,Z4161⟩⟩,⟨⟨Z310,(R Z1283 u93 93),Z2269,Z3896⟩,⟨Z565,(R Z1473 u157 157),Z2664,Z4008⟩,⟨(R u79 Z808 79),Z1763,Z2948,Z4082⟩,⟨(R Z1074 u93 93),(R u48 Z2031 48),(R Z3199 u190 190),(R Z1074 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u119 Z1159 119),(R u34 Z2122 34),(R u63 Z3242 63)⟩,⟨Z400,Z1369,(R u48 Z2345 48),Z3923⟩,⟨(R u79 Z646 79),(R Z1547 u93 93),(R u119 Z2738 119),Z4032⟩,⟨(R u82 Z909 82),Z1850,Z3004,Z4113⟩⟩,⟨⟨Z187,Z1197,(R Z2193 u171 171),Z3328⟩,⟨(R u65 Z449 65),Z1407,(R (R u48 Z2458 48) u176 176),Z3943⟩,⟨Z718,Z1644,Z2802,(R Z4050 u93 93)⟩,⟨(R Z965 u115 115),(R u98 Z1936 98),Z3073,Z4148⟩⟩,⟨⟨(R u65 Z239 65),Z1228,Z2233,Z3771⟩,⟨(R u79 Z545 79),Z1437,(R u98 (R u82 Z2586 82) 98),(R Z3985 u93 93)⟩,⟨Z788,(R u34 (R Z1729 u2 2) 34),(R u119 Z2888 119),Z4068⟩,⟨(R u82 Z1012 82),(R u119 Z1996 119),(R (R Z3122 u123 123) u128 128),Z4165⟩⟩,⟨⟨Z329,(R u18 Z1303 18),(R Z2274 u112 112),(R Z3902 u93 93)⟩,⟨Z605,Z1503,Z2691,Z4013⟩,⟨Z817,Z1790,(R (R Z2964 u123 123) u125 125),Z4093⟩,⟨(R u82 Z1103 82),Z2056,Z3221,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1167,(R u98 Z2145 98),(R u63 Z3265 63)⟩,⟨Z404,(R Z1388 u95 95),(R u109 Z2364 109),Z3927⟩,⟨(R u109 (R u79 Z657 79) 109),(R u63 Z1557 63),Z2767,Z4036⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z1880 109),Z3017,Z4119⟩⟩,⟨⟨Z194,Z1210,Z2200,Z3496⟩,⟨Z486,Z1421,Z2488,Z3948⟩,⟨Z723,(R (R Z1654 u95 95) u128 128),(R u127 (R u119 Z2840 119) 127),(R Z4054 u93 93)⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),Z3091,(R Z4153 u115 115)⟩⟩,⟨⟨Z287,Z1236,(R u48 Z2241 48),Z3823⟩,⟨(R u79 Z550 79),Z1441,(R (R Z2615 u55 55) u179 179),Z3992⟩,⟨(R u48 Z793 48),(R u98 Z1735 98),Z2901,Z4074⟩,⟨Z1032,(R Z2006 u111 111),(R u63 Z3128 63),Z1032⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1322 82),(R u109 Z2311 109),Z3907⟩,⟨Z610,Z1510,(R Z2696 u115 115),(R Z4018 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1810 34),Z2972,Z4097⟩,⟨(R u82 Z1113 82),(R Z2062 u112 112),(R (R Z3225 u125 125) u128 128),(R u82 Z1113 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
