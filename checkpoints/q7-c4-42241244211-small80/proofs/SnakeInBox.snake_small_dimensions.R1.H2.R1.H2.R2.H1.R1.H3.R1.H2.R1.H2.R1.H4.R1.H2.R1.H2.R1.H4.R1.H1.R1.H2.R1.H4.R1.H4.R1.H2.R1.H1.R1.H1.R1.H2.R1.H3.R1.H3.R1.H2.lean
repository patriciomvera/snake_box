import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2074840 : Store4 := (node (node (node (node (node (lf 548871) (lf 1466419) (lf 105181121531399715324264476) (lf 3359091)) (node (lf 936845490254913676) (lf 1414163272302936090) (lf 1941739) (lf 100066027552796)) (node (lf 50031738740763) (lf 12027736542807803314182) (lf 2072701) (lf 12214640694)) (node (lf 127005875364007) (lf 5973385299) (lf 3211577) (lf 15704342624))) (node (node (lf 581639) (lf 7852171315) (lf 133056343859394) (lf 3219847)) (node (lf 14161240211) (lf 35738221977629) (lf 15839592656) (lf 12214255646)) (node (lf 121508719763613) (lf 15638143177) (lf 3227907) (lf 136351925076026)) (node (lf 12550791339) (lf 16443482325) (lf 3195205) (lf 136355683172466))) (node (node (lf 1138699) (lf 101167352135846) (lf 127558852821190) (lf 9664225296)) (node (lf 47830836371475) (lf 1441187618913452080) (lf 134156727763122) (lf 12482723875)) (node (lf 53328528793625) (lf 7315496973) (lf 3424537) (lf 1597530)) (node (lf 1941681) (lf 48934106505241) (lf 3490135) (lf 1941681))) (node (node (lf 112710479126669) (lf 66524816023577) (lf 59930564976683) (lf 102264782405656)) (node (lf 101715631349909) (lf 1663171) (lf 136355885498580) (lf 11677646894)) (node (lf 106113677861009) (lf 1712329) (lf 3260709) (lf 786518)) (node (lf 11812593830) (lf 12765561280206010400794) (lf 3162467) (lf 11812593830)))) (node (node (node (lf 1204359) (lf 92487031301390908245950482) (lf 121510263619740) (lf 3539315)) (node (lf 1812111379) (lf 103916399583387) (lf 16980484301) (lf 13087506460)) (node (lf 102814874558603) (lf 1646665) (lf 1711436585663037500) (lf 136351656640566)) (node (lf 126456052433063) (lf 7852466261) (lf 3473723) (lf 15435874405))) (node (node (lf 11208302727) (lf 4094074901) (lf 893029) (lf 3441021)) (node (lf 10182981059645553156114) (lf 11658900734477227950108) (lf 1990771) (lf 1597470)) (node (lf 8117414157133615939724) (lf 12175328511995280900106) (lf 3350935) (lf 12885606464)) (node (lf 15772115115) (lf 1540279456911474758) (lf 3342661) (lf 15772115115))) (node (node (lf 352267) (lf 1515577) (lf 1908841) (lf 9664462864)) (node (lf 100615582834835) (lf 106115557171361) (lf 66528306159701) (lf 737315)) (node (lf 35736342732825) (lf 15906611405) (lf 3326235) (lf 1597541)) (node (lf 1433647) (lf 66526963769417) (lf 3391835) (lf 1433647))) (node (node (lf 3154370577) (lf 136902151184567) (lf 13355929156955920744490) (lf 10201251864)) (node (lf 7969822190145161576584) (lf 630851) (lf 66528305946681) (lf 126455514972206)) (node (lf 105563922038928) (lf 14027399313) (lf 3309863) (lf 16241279062)) (node (lf 35737416622097) (lf 1810525) (lf 3457383) (lf 35737416622097)))) (node (node (node (lf 1597587) (lf 133602945163411) (lf 1585320401323098192) (lf 3252619)) (node (lf 3422773267) (lf 103366643761306) (lf 876647) (lf 10469810204)) (node (lf 33537319477275) (lf 5436416009) (lf 139104597410012) (lf 13087752250)) (node (lf 3825606697) (lf 7852433429) (lf 3350935) (lf 16912449637))) (node (node (lf 13356032135) (lf 11437233557518980268054) (lf 7047274567) (lf 83572547584016)) (node (lf 116558702747794) (lf 12685107357) (lf 1666395641519685682) (lf 827422)) (node (lf 1288047087694594070) (lf 1053954476615417994) (lf 3547567) (lf 126456722931776)) (node (lf 129204361715851) (lf 1777753) (lf 3211601) (lf 129204361715851))) (node (node (lf 11476770955) (lf 35737953558553) (lf 136904835915977) (lf 133050571571216)) (node (lf 100065692762246) (lf 106115489988768) (lf 68727597867061) (lf 16241279011)) (node (lf 53330676293661) (lf 1663175) (lf 3359007) (lf 15705071722)) (node (lf 401455) (lf 136903762026649) (lf 3244381) (lf 401455))) (node (node (lf 1187857) (lf 136352328261814) (lf 129758144512202) (lf 126454038577176)) (node (lf 17044376608779) (lf 1646787) (lf 1693419987324829752) (lf 138550143057966)) (node (lf 811043) (lf 63228026216531) (lf 3162419) (lf 827482)) (node (lf 1450159) (lf 53332555816989) (lf 3457387) (lf 1450159)))) (node (node (node (lf 2617319431) (lf 133053122240658) (lf 1859683) (lf 3449251)) (node (lf 12013707411) (lf 35738222026781) (lf 15906709713) (lf 136349911810076)) (node (lf 88521223397525) (lf 15638012103) (lf 1139544861982818492) (lf 12483076154)) (node (lf 7046766601) (lf 14295916693) (lf 3506497) (lf 138553901154406))) (node (node (lf 110511187435657) (lf 1396146124410372118) (lf 13208337187768711561254) (lf 95667175669776)) (node (lf 30238650343447) (lf 16980123837) (lf 134706483585203) (lf 16643981342)) (node (lf 35736342749213) (lf 6241787981) (lf 3178773) (lf 138551351017536)) (node (lf 1400973) (lf 53332287348809) (lf 3359063) (lf 1400973))) (node (node (lf 909820593553113227) (lf 35737953542169) (lf 7315742819) (lf 10200793112)) (node (lf 84628054252200188107210760) (lf 614467) (lf 136905641320661) (lf 102266258800686)) (node (lf 53330676293649) (lf 53331750363153) (lf 3522847) (lf 16644595832)) (node (lf 97318524510375) (lf 51133398278219) (lf 3440993) (lf 97318524510375))) (node (node (lf 114909770817673) (lf 33539064487963) (lf 1941613) (lf 138548666662936)) (node (lf 32437673615379) (lf 1745097) (lf 136905574121688) (lf 13087719478)) (node (lf 56628540203047) (lf 102158438020455122562727954) (lf 3408183) (lf 16643981402)) (node (lf 12953460881) (lf 53332555767837) (lf 3211631) (lf 12953460881))))) (node (node (node (node (lf 548875) (lf 63225878470707) (lf 139103053717661) (lf 3391859)) (node (lf 936845490254913672) (lf 1414162721943142426) (lf 139104127639757) (lf 102265050841116)) (node (lf 50031738707979) (lf 15503794375) (lf 68727329366077) (lf 126456051843126)) (node (lf 127005338427527) (lf 6241820755) (lf 3359035) (lf 16241279072))) (node (node (lf 2617434119) (lf 4094107701) (lf 133056612294850) (lf 3375485)) (node (lf 14161436819) (lf 68723839311925) (lf 15839592624) (lf 12482723870)) (node (lf 6936696433977169445004) (lf 15638012041) (lf 3260675) (lf 138550948364346)) (node (lf 11745452171) (lf 14832803989) (lf 3227973) (lf 138554706460786))) (node (node (lf 106507) (lf 101167352135830) (lf 127558852821158) (lf 13087408144)) (node (lf 30238650327047) (lf 1441187618913452064) (lf 133605831098546) (lf 12885426211)) (node (lf 35736342749201) (lf 14832738507) (lf 3490073) (lf 786499)) (node (lf 1941693) (lf 66526426882073) (lf 3539287) (lf 1941693))) (node (node (lf 13758603405) (lf 66524279021593) (lf 7181459531) (lf 105563317338136)) (node (lf 119307817394325) (lf 1728707) (lf 138554908754132) (lf 11677679662)) (node (lf 88521156264080) (lf 14027399313) (lf 3309861) (lf 827478)) (node (lf 11745444006) (lf 1558296054712647706) (lf 3195235) (lf 11745444006)))) (node (node (node (lf 1597575) (lf 92487031319405306755432466) (lf 138553297895580) (lf 3178869)) (node (lf 3422724115) (lf 102816351084699) (lf 2072813) (lf 10469687324)) (node (lf 85772310036618) (lf 5436416071) (lf 1711436585662906428) (lf 138550679928886)) (node (lf 126455515504774) (lf 5973385237) (lf 3506491) (lf 15704342629))) (node (node (lf 13355786375) (lf 7852236853) (lf 958565) (lf 3506557)) (node (lf 86321931657363) (lf 12953559227) (lf 64329148424243) (lf 704542)) (node (lf 8117414155484147122316) (lf 15772262603) (lf 3449251) (lf 12885639232)) (node (lf 15771984011) (lf 1540279456911474710) (lf 3342663) (lf 15771984011))) (node (node (lf 614411) (lf 35737953558581) (lf 13282128667113555558440) (lf 9664503824)) (node (lf 100615582834823) (lf 106115557105825) (lf 68727329415253) (lf 786467)) (node (lf 53328528777241) (lf 8707854109071898132620) (lf 3391773) (lf 15435874371)) (node (lf 3288719403) (lf 53332287234073) (lf 3440987) (lf 3288719403))) (node (node (lf 3154370571) (lf 136901614297241) (lf 130307900334283) (lf 10201284632)) (node (lf 7969822190145161560200) (lf 696387) (lf 1693419988130267224) (lf 128654538260526)) (node (lf 319523) (lf 1728595) (lf 3244331) (lf 16643981398)) (node (lf 35737416572945) (lf 53332555817045) (lf 3211625) (lf 35737416572945)))) (node (node (node (lf 106662426919046) (lf 133603213598867) (lf 1585320401323098144) (lf 3375481)) (node (lf 5570256915) (lf 102816283967642) (lf 876591) (lf 126454307012636)) (node (lf 51131384569883) (lf 7047159881) (lf 139104597409980) (lf 12482953274)) (node (lf 3288670217) (lf 14564368595) (lf 3375425) (lf 128658296356966))) (node (node (lf 891803995751907463) (lf 1396146674501828646) (lf 7047274535) (lf 85771570872336)) (node (lf 1237015) (lf 16980091067) (lf 1666395090623021106) (lf 15435874334)) (node (lf 1318945) (lf 5436448843) (lf 3244301) (lf 128655746220096)) (node (lf 129205167022219) (lf 53332287348821) (lf 3244369) (lf 129205167022219))) (node (node (lf 11476885643) (lf 66524816023607) (lf 16712016073) (lf 136349106503696)) (node (lf 1253401) (lf 106115221553312) (lf 112434528969722038816768052) (lf 16643981347)) (node (lf 35736342700049) (lf 13960298694) (lf 3408159) (lf 16241279043)) (node (lf 3154468903) (lf 136903761928345) (lf 3318163) (lf 3154468903))) (node (node (lf 5435957261) (lf 136351858475160) (lf 129758144512170) (lf 128653061865496)) (node (lf 32437673631771) (lf 1679555) (lf 136905641238745) (lf 102266795671606)) (node (lf 434217) (lf 50033618214931) (lf 3277107) (lf 15435874394)) (node (lf 106114751783057) (lf 68725718605909) (lf 3244397) (lf 106114751783057)))) (node (node (node (lf 4764803079) (lf 133053390676114) (lf 106993846205060452603936802) (lf 3506553)) (node (lf 10403111059) (lf 68723839311931) (lf 15906709681) (lf 138548935098396)) (node (lf 103914654638235) (lf 14564335817) (lf 3162371) (lf 126456320278586)) (node (lf 1400875) (lf 14832836821) (lf 3522881) (lf 133056611369066))) (node (node (lf 109960827576454) (lf 101717107957927) (lf 128108608643271) (lf 100065222246416)) (node (lf 47830836387863) (lf 139101174472861) (lf 133605898215603) (lf 16912449566)) (node (lf 53328528793629) (lf 7315529805) (lf 3277077) (lf 704579)) (node (lf 1941675) (lf 66526963769431) (lf 3408215) (lf 1941675))) (node (node (lf 1207006482650996746) (lf 66524816023605) (lf 7315742795) (lf 10200834072)) (node (lf 84628054252200188107194376) (lf 680003) (lf 139104664576213) (lf 105564793733166)) (node (lf 88521223381137) (lf 1513254010118275088) (lf 3178789) (lf 16912449603)) (node (lf 96768768688294) (lf 51133398278171) (lf 3490145) (lf 96768768688294))) (node (node (lf 792721505079361672) (lf 11584825526706189451290) (lf 1639370194860933196) (lf 10469228572)) (node (lf 50029859659795) (lf 1745101) (lf 136905574121656) (lf 12214517814)) (node (lf 88858040197222780681601030) (lf 133604958691475) (lf 3424567) (lf 16912449626)) (node (lf 1581233) (lf 68725987057741) (lf 3285391) (lf 1581233))))) (node (node (node (node (lf 9518817198302440800262) (lf 63225610002451) (lf 139103053652125) (lf 3424627)) (node (lf 7674638256168252833928) (lf 103916399648939) (lf 16980484331) (lf 105563585773596)) (node (lf 85232590957988797898440714) (lf 15503777927) (lf 68727329235005) (lf 128655075131446)) (node (lf 127005875298439) (lf 5704933397) (lf 3391803) (lf 16643981408))) (node (node (lf 4764917767) (lf 3825639445) (lf 827491) (lf 3391869)) (node (lf 7748434236364146507923) (lf 68723839311901) (lf 15839396016) (lf 12885426206)) (node (lf 8117288054694580748428) (lf 1663051) (lf 3293443) (lf 12885450816)) (node (lf 15772016811) (lf 16443416725) (lf 3260741) (lf 138555109113976))) (node (node (lf 2885787659) (lf 101167352037526) (lf 127558852591782) (lf 9664380944)) (node (lf 47830836371463) (lf 1441187618913386528) (lf 2007157) (lf 548899)) (node (lf 53328528793617) (lf 15906480331) (lf 3522841) (lf 1597536)) (node (lf 1941645) (lf 66526963769429) (lf 3293529) (lf 1941645))) (node (node (lf 2080514059) (lf 94300641436780481642561560) (lf 7181459499) (lf 10201096216)) (node (lf 7969822190145161576596) (lf 1859779) (lf 138555110105300) (lf 11677728814)) (node (lf 105563922071704) (lf 1712273) (lf 3326245) (lf 15435874390)) (node (lf 1450033) (lf 1558296054712582170) (lf 3309923) (lf 1450033)))) (node (node (node (lf 1204363) (lf 102816619585683) (lf 138553297830044) (lf 3309941)) (node (lf 1812127763) (lf 103366643826858) (lf 1941709) (lf 10469720092)) (node (lf 102264984453258) (lf 5973352521) (lf 1711436585126035516) (lf 105565599039546)) (node (lf 3288670247) (lf 7852499029) (lf 3522875) (lf 16241279077))) (node (node (lf 11208417415) (lf 7852171285) (lf 1892455) (lf 3539325)) (node (lf 117108525703317) (lf 106115557187741) (lf 1666395641519816786) (lf 737310)) (node (lf 8117414157133615890572) (lf 129206375243915) (lf 3482023) (lf 12885688384)) (node (lf 102816082649227) (lf 1540279456911376406) (lf 3162443) (lf 102816082649227))) (node (node (lf 5033385995) (lf 66524279136309) (lf 16712016103) (lf 126453501706256)) (node (lf 100065759912082) (lf 106115490054320) (lf 68727329415221) (lf 15435874339)) (node (lf 35736342732817) (lf 1712331) (lf 3490077) (lf 15436636262)) (node (lf 3288719399) (lf 66526963769369) (lf 3490139) (lf 3288719399))) (node (node (lf 3154370567) (lf 136902151184537) (lf 130307900334251) (lf 10201333784)) (node (lf 1269787) (lf 630857) (lf 1693419988130267192) (lf 133052584837166)) (node (lf 352291) (lf 50033618231379) (lf 3309867) (lf 16912449622)) (node (lf 12953460911) (lf 53332555817037) (lf 3309929) (lf 12953460911)))) (node (node (node (lf 1105927) (lf 102266796662930) (lf 1585320401323032608) (lf 3408249)) (node (lf 5570453523) (lf 1548349) (lf 843823) (lf 128653330300956)) (node (lf 85837127663781805736280084) (lf 7047028745) (lf 139104597278908) (lf 12482986042)) (node (lf 7046832169) (lf 14832804051) (lf 3408193) (lf 133056342933606))) (node (node (lf 22541666230281) (lf 1396146674501828630) (lf 6913024071) (lf 9663922192)) (node (lf 17044108140563) (lf 139100906021021) (lf 134706483716307) (lf 15704342558)) (node (lf 18144022470681) (lf 6241755211) (lf 3211535) (lf 133053792796736)) (node (lf 1450155) (lf 66526426882133) (lf 3293521) (lf 1450155))) (node (node (lf 13624369291) (lf 66524279136297) (lf 136355080093896) (lf 138548129792016)) (node (lf 48932092846103) (lf 1597507) (lf 112434676543674628493180980) (lf 16912449571)) (node (lf 53328528744465) (lf 1712209) (lf 3440927) (lf 16241942642)) (node (lf 385067) (lf 136354006204616) (lf 3375457) (lf 385067))) (node (node (lf 5436219409) (lf 136352328261784) (lf 129758144315562) (lf 133051108442136)) (node (lf 50029859676187) (lf 1745091) (lf 136905641238713) (lf 105565330604086)) (node (lf 1315106070263562274) (lf 102157552558725185994768402) (lf 3309875) (lf 15704342618)) (node (lf 12953460911) (lf 68725718605853) (lf 3309933) (lf 12953460911)))) (node (node (node (lf 188423) (lf 3825639475) (lf 133606435250403) (lf 3539321)) (node (lf 12013723795) (lf 68723570860085) (lf 15906513073) (lf 286750)) (node (lf 121506840682651) (lf 15638077641) (lf 3187075) (lf 128655343566906)) (node (lf 58827831894059) (lf 16443449557) (lf 3547567) (lf 136355146301546))) (node (node (lf 109961364447366) (lf 101717107957911) (lf 128108608643239) (lf 102264245534736)) (node (lf 47832447000599) (lf 16980091037) (lf 134156727894226) (lf 11677319203)) (node (lf 18144022437905) (lf 5436448781) (lf 3326229) (lf 1597526)) (node (lf 1548465) (lf 53332287348761) (lf 3424599) (lf 1548465))) (node (node (lf 9731940491) (lf 35737953443865) (lf 7315742763) (lf 95667712540696)) (node (lf 88520954929301) (lf 811075) (lf 139104933028053) (lf 11677491246)) (node (lf 106113677893785) (lf 1712333) (lf 3195173) (lf 16913031292)) (node (lf 96768768688294) (lf 51133398212635) (lf 3514795) (lf 96768768688294))) (node (node (lf 936836693155217544) (lf 1414163272303001642) (lf 16980484331) (lf 10469269532)) (node (lf 32437673615371) (lf 116561924391106) (lf 136905573990584) (lf 12214550582)) (node (lf 88859811084653856798556166) (lf 116562394103954) (lf 3506487) (lf 827488)) (node (lf 1450129) (lf 53332555702301) (lf 3309935) (lf 1450129))))) (node (node (node (node (lf 1138823) (lf 92484965266054652776169490) (lf 138553297895628) (lf 3506547)) (node (lf 1543675923) (lf 103916399648923) (lf 15906726093) (lf 10469531676)) (node (lf 102814874558611) (lf 1035937878814244998) (lf 1711436585663037532) (lf 133053121708086)) (node (lf 100067236438150) (lf 6241853525) (lf 3440955) (lf 16912449632))) (node (node (lf 4765048839) (lf 7852204085) (lf 860261) (lf 3416479)) (node (lf 10182981059645284720658) (lf 68723570810909) (lf 15570960560) (lf 548894)) (node (lf 8117414157133615939732) (lf 58829979607051) (lf 3326211) (lf 13087801408)) (node (lf 12550758539) (lf 48934106587159) (lf 3293509) (lf 12550758539))) (node (node (lf 221195) (lf 100617260679318) (lf 127008761233574) (lf 9664413712)) (node (lf 47832447049751) (lf 1441187618644951072) (lf 68727597867123) (lf 704547)) (node (lf 53330676293663) (lf 14832771277) (lf 3244315) (lf 827459)) (node (lf 1062952877965000844) (lf 53332287332377) (lf 3359067) (lf 1062952877965000844))) (node (node (lf 2080514055) (lf 106115288719513) (lf 7181262891) (lf 13087473688)) (node (lf 7969822186296669536392) (lf 598083) (lf 2039929) (lf 11677769774)) (node (lf 105563922071696) (lf 14027432081) (lf 3162407) (lf 15704342614)) (node (lf 35737416622121) (lf 1558295504352788506) (lf 3342691) (lf 35737416622121)))) (node (node (node (lf 1597579) (lf 133603213631667) (lf 53332555800609) (lf 3342709)) (node (lf 5570224147) (lf 103366643826842) (lf 16980484301) (lf 10469769244)) (node (lf 1286173) (lf 7047094345) (lf 139104664395965) (lf 12482797626)) (node (lf 3825541159) (lf 6241820693) (lf 3277117) (lf 16643981413))) (node (node (lf 13355901063) (lf 1499191) (lf 7047274595) (lf 3383707)) (node (lf 116558434312338) (lf 139101174472891) (lf 1666395641519816754) (lf 786462)) (node (lf 2080595991) (lf 15772246155) (lf 3514795) (lf 12885729344)) (node (lf 129205167055019) (lf 1540278906820018198) (lf 3342667) (lf 129205167055019))) (node (node (lf 5033517067) (lf 35737953558569) (lf 15638257865) (lf 128652524994576)) (node (lf 100065759912070) (lf 106115490054304) (lf 68727597867093) (lf 15704342563)) (node (lf 53328528777233) (lf 1712327) (lf 3522845) (lf 15704342595)) (node (lf 3288719399) (lf 103972048106303450790821912) (lf 3539291) (lf 3288719399))) (node (node (lf 1215997189231296518) (lf 105565532897432) (lf 129207851638955) (lf 10201374744)) (node (lf 17044376608787) (lf 11953940565911115726914) (lf 1693419988130136120) (lf 136351119769646)) (node (lf 417827) (lf 63228026200147) (lf 3326251) (lf 786522)) (node (lf 11879702673) (lf 68725987057755) (lf 3359083) (lf 11879702673)))) (node (node (node (lf 73735) (lf 133053390700723) (lf 1585320401054597152) (lf 3424633)) (node (lf 10403094675) (lf 35738222026805) (lf 201217742258222) (lf 133051376877596)) (node (lf 85837127663781805736280076) (lf 14564270279) (lf 139104060407996) (lf 12483035194)) (node (lf 7046897705) (lf 16443416787) (lf 3440961) (lf 136354877866086))) (node (node (lf 84122371432583) (lf 1396146674501730326) (lf 6912794663) (lf 9663963152)) (node (lf 17044108140551) (lf 12953559197) (lf 134706483716275) (lf 16241279006)) (node (lf 18144022470673) (lf 7315497035) (lf 3244303) (lf 136352327729216)) (node (lf 1548459) (lf 48934106603545) (lf 3342675) (lf 1548459))) (node (node (lf 13624500363) (lf 66524279136281) (lf 1925227) (lf 85772107743256)) (node (lf 84628054252200188107210772) (lf 581699) (lf 139104933028083) (lf 100067235512366)) (node (lf 53330676293657) (lf 53331750395921) (lf 3490079) (lf 16643981379)) (node (lf 385063) (lf 119311240331416) (lf 3408225) (lf 385063))) (node (node (lf 97317584773257) (lf 1531963) (lf 129207784521898) (lf 136349643374616)) (node (lf 50031738724379) (lf 1679561) (lf 136904835801273) (lf 12214362166)) (node (lf 1368103) (lf 102158438002440724053245970) (lf 3359031) (lf 16241279066)) (node (lf 11879702673) (lf 68725987057749) (lf 3162479) (lf 11879702673)))) (node (node (node (lf 319495) (lf 4094074931) (lf 128658297348290) (lf 3187075)) (node (lf 12013756563) (lf 68723570860061) (lf 15638077617) (lf 11677319198)) (node (lf 121506572230797) (lf 14027399305) (lf 3195139) (lf 133053390143546)) (node (lf 10994736874783047434250) (lf 14564368533) (lf 3178821) (lf 138554169589866))) (node (node (lf 109961364504713) (lf 100617327796375) (lf 128108608413863) (lf 105562780467216)) (node (lf 30238650327059) (lf 1581121) (lf 134156727894194) (lf 12214255651)) (node (lf 35736342749209) (lf 7315628109) (lf 3375385) (lf 737347)) (node (lf 1450125) (lf 66526426882121) (lf 3473751) (lf 1450125))) (node (node (lf 10537279629) (lf 66524816023593) (lf 59930565173323) (lf 100065759117336)) (node (lf 119307817394327) (lf 1630403) (lf 1135043461982863572) (lf 13087653934)) (node (lf 106113677893777) (lf 14027432081) (lf 3227941) (lf 737366)) (node (lf 11812593834) (lf 1558296054712647754) (lf 3539297) (lf 11812593834))) (node (node (lf 936845489248239752) (lf 1414163272303001626) (lf 15906726093) (lf 95667980976156)) (node (lf 50029859659787) (lf 1630279) (lf 136904768684216) (lf 12214599734)) (node (lf 100617059360903) (lf 1744981) (lf 3522871) (lf 15435874400)) (node (lf 12953460881) (lf 68725987057693) (lf 3482023) (lf 12953460881))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19323d3c31b05f9 0x18bc2a847a980d2 0x4c43d5c5930aa3 0x1ebe31785928f5b) (w 0x51c3d8c1010261 0x1ece3bc86b90e42 0xb1c2cdc5310b35 0x1ede076828e8f6b)) (q (w 0x165c3dcc6190c2d 0x1ef616384ed0f77 0x17623dfc41d0881 0x1f0e30b87c18c32) (w 0x17523e2c4ef082e 0x18bc30947c78aa2 0x1f2e31785d48f93 0x17542c1c62f0b05))) (q (q (w 0x169c2e985628f9b 0x1f4617787cf82ea 0x1aca296c52d0bd1 0x1f242bb45e98f52) (w 0x1f4e17284708f93 0x92412147d585c2 0xd7c1b182fc8faf 0x1f6e3e184ee8fb3)) (q (w 0x15623eec52f0c35 0x6bc0f147df8a62 0x1f8e10782428fc3 0x1f96065817f0489) (w 0x1ec23f3c4b508e1 0x1fae0a387e9818e 0x1fb634f81af0d45 0x19223f7c0b30485)))) (q (q (q (w 0x4a3f8c1470286 0x187c2b847f38426 0x5d4104855b0ae3 0x1fde12982328feb) (w 0xc6618c843f08a9 0xa76268829d0a11 0x77a3fcc35d05f9 0x1ff60d287fb83e2)) (q (w 0x144a3dbc2950f6d 0x164a3ffc1b70376 0x200e13e88018b06 0x11c2402c47d0941) (w 0x189c2eb480788fa 0xad414748098c4a 0x203639e80129017 0x1664407c5dd0bb5))) (q (q (w 0x15ea409c4151023 0x1f1c20a452b8a56 0x189431385948af7 0x41c0848012902b) (w 0x206631785c6902f 0x14bc2c5481b8baa 0x16163138584903b 0x20742e6481f8aa6)) (q (w 0x20863a08012903b 0x208e38a81070212 0xb12412c8190c45 0x1d7400948279026) (w 0x20a639380128ebb 0x4a415c7450025 0x6040ed47118e22 0x20be40882c4905b))))) (q (q (q (q (w 0x13ba418c62f0aed 0x1eec27747dd8fba 0x20d641885929067 0x15f241bc20104fd) (w 0x155c11b88398a5e 0x20f630c85bc9077 0x21061d6883f8aaa 0x184c421c62f0b71)) (q (w 0x211e2958554908b 0x1702424c6f90025 0x68c0ef47dd8fba 0x21360f682d09097) (w 0x1ca437d82530ed5 0x1bec1dd8708909f 0x210c2ea48518dfe 0x1896313862490a7))) (q (q (w 0x1e12297c52f0aad 0x155e37f872d04a6 0x5d42c086210ab9 0x21562cf82ee8b03) (w 0x159242bc4950895 0x1f3a294c1750a52 0x78a2b2c2ef044a 0x8ec0f147cf835a)) (q (w 0xeb242cc1a1051a 0x135c27e45b98b72 0xa3c029828c90b7 0x1b940d6882a90bb) (w 0x21860d7847490bf 0x15e2431c1f50599 0x135c25f45798b0a 0x219e20e847290cb)))) (q (q (q (w 0x1722434c18103c1 0x21b62dd886b8c4e 0x1e62437c41d0985 0xdc41f14871889a) (w 0x21d626b84f890e7 0xb4243bc44d0ec9 0x21ee15c887983f6 0x1dca43ec18103c5)) (q (w 0xa6434d487f86e2 0xa6434948818536 0xa6438f48838e36 0x1f3c00948858d2e) (w 0x111a443c6a90d46 0x1dba444c2df05ca 0x77a445c68f01ea 0xc7422a488d835a))) (q (q (w 0x90a447c4a50946 0x129a448c0c9041a 0x1bba449c31b0642 0x1e0244ac6e10776) (w 0x1dba44bc6e50926 0x2266347878707ea 0x226e0db81c308e9 0xb1a2f7c62f0bdd)) (q (w 0x7940f0489d83d2 0x228603486e4913f 0x186430248a38342 0x1802452c5870c0b) (w 0x205416146018c5e 0x160c30948a78a16 0x22ae0d081de9153 0x9fa456c5930585)))))) (q (q (q (q (q (w 0x22c616188af9002 0x156c459c61f0a35 0x13ba45ac175000a 0xf3427744c98992) (w 0x22e626386b8916f 0x180a45dc295051d 0x79425246038c4e 0x1e741298732917b)) (q (w 0x22e645c86ba917f 0x147628e851b0009 0x230613e85790471 0x8dc461c7c909e1) (w 0x78c0da81e0918b 0x9441298676918f 0x200640082809193 0x232e36b82530db5))) (q (q (w 0x1b92466c2510de5 0xd8417e48cf90c6 0x234e101828291a3 0x142a298c5310b19) (w 0x95c45b458d898e 0x23562c18622916f 0xb1a46bc3ff0a0d 0x11f423948d984a6)) (q (w 0x23760d781de91b7 0x237e26282950a29 0x1442470c5790465 0x94c35248e388fa) (w 0x1c9c129875891cb 0x23a641a823491cf 0x1abc475c0690c91 0xfa4262851491db)))) (q (q (q (w 0x15e62bc827c91df 0x77a2f8c5ff0be1 0x77a2ffc1bb0382 0x23ce0db88f1837a) (w 0x128247ac20304fd 0x11e425048f7889e 0x23ee26284ee91f3 0x13c22d6c61f0b59)) (q (w 0x5dc11b48fd8892 0x240612b873691ff 0xbf2481c3030881 0x115425049058736) (w 0x22f623c88bc88ab 0x13e2483c39505f9 0xf0c277490989c6 0x243633380129217))) (q (q (w 0xbbc00288b30b3d 0x143e28784e49167 0xa4a487c20f048d 0xaac1484911841e) (w 0x24561ce85109227 0x1032417c82f0825 0x12f2205c40b05f6 0x1a431d440d8742)) (q (w 0x104a48cc6d7122f 0x2476098891b8f8e 0xa0248fc0bb0261 0x83c2614921853e) (w 0x249631385529247 0xa02493c41d0979 0x70c2884929903e 0x24b615282c29257))))) (q (q (q (q (w 0x13aa419c8330585 0x110425e8449098a 0x24c622684a6925f 0x24ce1d68853082d) (w 0x172249ac15d059d 0xf943d885c9924a 0x19c1ad49258202 0x188428d85b1000a)) (q (w 0xbbc2cf85a10c3e 0x22ca28dc3330096 0x129a2cfc37306da 0x13c40f289378892) (w 0x24ee1308939858e 0x68e0c181a30025 0x4c249ec7c7082d 0xef4420493f81e6))) (q (q (w 0xf924a0c91f0176 0x206c209494387de 0x16442d7494587c6 0x251e00283290a4e) (w 0x12fa4a4c20f0db1 0x7fc169494b841e 0x20e641c85c0929b 0xa3c36c494f846a)) (q (w 0x254e100823492a3 0x4c4423c8470469 0x16f43e0841292ab 0x15f421b82388b7b) (w 0x1f0606385db0bba 0x4c249ec93d0261 0x255e06388419082 0x19fa4acc1bb08ed)))) (q (q (q (w 0x18bc2dc495b856a 0x31c20985d50f82 0x16a62d482ee8b73 0x15da3e0c2bb1269) (w 0x15de11a84130f96 0x14323e5c0b90282 0x51c2bb4815902a 0x15de36b86db1196)) (q (w 0x16e24aec49909f1 0x17742e0495f828a 0x25860d987f28b83 0x258e2ef859b1259) (w 0x13f22bfc59d0afd 0xa7c13f496584d6 0x25a6108801292cf 0x9124b5c57f0471))) (q (q (w 0xd4a4b6c031005e 0xb40c54307860e 0x10524b7c2410486 0xa4436c49719036) (w 0x444093867e92e7 0x446099829501da 0x1b6a4bac0c70261 0x25de099814705a2)) (q (w 0x13542d385d30c19 0x20f41d5497985de 0x168e2d182ee92f7 0x13e24bec305088d) (w 0x135c288497f889a 0x1b6408082829303 0x2616262850a9307 0xbba4c3c10107c9))))))) (q (q (q (q (q (q (w 0x139425e45a78b4e 0x130414285129313 0x11d40da84a49317 0x1b7c17e832b06ba) (w 0x4044b9498d8902 0x9ac3f1497381da 0x3d44ad86d8931f 0x7fc31c495b8202)) (q (w 0x26460a381450db6 0x1b622e6c5dd0b99 0x83c2ac89938f62 0x16e42ef86d70b3a) (w 0x197405d81410826 0x156610083b107a2 0x40420a87cd0505 0x25dc25286d906aa))) (q (q (w 0x66c44d81b50352 0x25cc4a147cd88ea 0xb1c2c9862f0b8e 0x26440fd81bd0db6) (w 0x11bc1a684a503ca 0x13f412487cd064a 0x12041f7869f0ab2 0x130410084bd0dd2)) (q (w 0x1b94370898d09b2 0xb0c3d785c688df 0x1b6c07b815107ca 0x226c15c86d9064a) (w 0x13f433f82490566 0xe6c20182950dca 0x1bc44c0851307d2 0x263426c848108de)))) (q (q (q (w 0x1566063823488df 0x104a237c46f0dc5 0x44428545c792c6 0x172c31484131286) (w 0xb0a088c3ef0bb2 0x83c4c146298f76 0x8041f7895f0dae 0x256c13d86d88c5f)) (q (w 0x1bc4289898b052a 0x176c2ee858b0c5e 0x18e40cd8145082e 0xd541a6836508ea) (w 0x1a7c372889508aa 0x1ba426082010dc6 0x9ee370848108de 0x13ac22481b50945))) (q (q (w 0x11d42ed85dd0c36 0x11541aa834d0822 0x1b9444a86e307de 0x9ec26284db0de2) (w 0x12044c6846f0dde 0x11be14a82cc84f7 0xbf22edc4490945 0x1124275462f8656)) (q (w 0xc144b488ca8f5f 0x186430b892f09de 0x130c36f88950222 0x7ec37784bd098a) (w 0x1bc4371834d094a 0x136c1d283a109b2 0xc9425e886700ae 0x9ec240841d08e2))))) (q (q (q (q (w 0x11c436f862f0dca 0x44613d8481083a 0x90213dc44d0941 0x108230bc243005a) (w 0x264058442185ca 0xdf6171837c8163 0x143a198c2e10661 0x5b40cf450f8742)) (q (w 0x67e213844a82db 0xca2225c42b09a9 0x10ac269432985b2 0x82e0b7820a89a7) (w 0x81a104c16f0411 0x5ac0bd420782de 0x11ee214847a82f7 0xdd21bcc2db06f1))) (q (q (w 0xb6c1bb437585b6 0x5f60b5817c86ef 0x106a180c2d70601 0x109c42b417182e2) (w 0x13560b787f48837 0x167a3e6c2d9128d 0x4f43d8459f85b6 0x149629280048feb)) (q (w 0x12293c5270009 0x1484002451f8a3e 0x1629180048a43 0x5d2291c55b02e9) (w 0x157c0ba455b8aba 0x157e2b081748abb 0xbba0bac56302e9 0x169417745618b42)))) (q (q (q (w 0x158e2fc849685df 0x125a2d0c5fd092d 0x189c2a544978bee 0x150630c85408a97) (w 0x15322a1c5dd0a85 0x16742a2454d8bba 0x153e2ce854e8a8b 0x159a2cec61f0bc1)) (q (w 0x187c24b45678c3e 0x169631085e2892f 0x156a28fc6210a3d 0x18842b0455b8c42) (w 0x148630885208ac3 0x168a2aec6110ab9 0x17ec00245a38c22 0x157e2fd855e800b))) (q (q (w 0x16d2177c5fb05dd 0x174c2e245b58ba6 0x14962e985248b8b 0x14f22d3c5d30b4d) (w 0x16442a4453d8b22 0x15be2c8856e8a93 0x5c2293c5910a4d 0x107a0b8c42505ba)) (q (w 0xb94009442585ca 0x174e16a80128b23 0x4a2eec7490025 0x1d3400945e18d52) (w 0x17de34480128bc7 0x4a2fcc7590025 0x190c00945fb8ea2 0x18460a089408bfb)))))) (q (q (q (q (q (w 0xed61df83b50b4d 0x9fa1dfc1850429 0x3dc4b346198b0a 0x188624886e88c3f) (w 0x1292313c2990585 0x14942ba46438692 0x13bc42283aa8aeb 0xed61da81748d13)) (q (w 0x13c230cc6190aa5 0x3d44ba47498f72 0x232e33f869f10af 0x130a206c3950819) (w 0x129a1cbc4bf072e 0x25fa497c4a10382 0xadc168494189b2 0x205640a82c4928f))) (q (q (w 0x14324afc0a306f9 0x7941624963852a 0xb1c3dd84f092cf 0x129425081e50892) (w 0x25a61b584c08f77 0x247a4b9c25f1169 0x8043eb498381ea 0x11e40f288148faf)) (q (w 0x205622684a1094e 0x25ea4c5c25d09a9 0x145a4bdc5550786 0x924237498d855e) (w 0x26562cd82c288df 0x1a224cbc82507c5 0x17241f14689817a 0x143423c84a49333)))) (q (q (q (w 0x265e4cb850a9337 0xf7c256845f0a0d 0x12ac1f1445f8c4a 0xb0a4cec50b0c3e) (w 0x1204252499f8f56 0x268e15a85149343 0xeaa4bdc0bb12f5 0x8043f749a5817a)) (q (w 0x1a2612b86888fdf 0x17b24d3c4c50959 0x2ec1d549a98b4e 0xb0c46f84ee9357) (w 0x170c421859b0c26 0x11ec2d385f4935b 0x156c2f5819e935f 0x17ae21a84ac8ab7))) (q (q (w 0x12ac27749b18752 0x164c49d49b3846a 0x26d62aa85510f72 0xb424dbc2950a15) (w 0x26ee0fd89b98556 0x4c24dec1c10941 0x120425149bf81da 0x270e26284fc9383)) (q (w 0x26761fa80f71339 0x271607a83f507c5 0x11c24e3c4e10a21 0xaf428b49c98686) (w 0x27360a8882e9397 0xd1c4e7c1bd0949 0x274624485110a26 0x12d422a834711c5))))) (q (q (q (q (w 0x65c0cf49d3883a 0x100c20282fc93ab 0x19fc4ecc51713af 0x276e36f80f512b6) (w 0xdac238832507bd 0x24524eec111083a 0x55c16149158736 0x11ec28349df84c2)) (q (w 0x17ce2f9847a93c3 0x13ac283844911f1 0x1b6c15b867e93c7 0x3b41b583e293cb) (w 0x27a60ff82d093cf 0x128a4f5c2bb0db5 0x1b6a18ec4a5063a 0x107423849ed858e))) (q (q (w 0x13c4113844a93df 0x97c0ba49f189d6 0x13ac4ea84ee93e7 0x27d60af82d093ab) (w 0x202628588090825 0xb0c4fbc8110825 0x169c2fa89e093f3 0x273614c89cc93c3)) (q (w 0x1f9e23e87e711c5 0x4c20bdc56702f5 0xc84402457b8af6 0x95c11a49fb8636) (w 0x27f6100820f0dae 0x6cc4ffc1090521 0x280e17f84409403 0xaac502c1a90521)))) (q (q (q (w 0x2826227892e940f 0x278e31287b913c5 0x902505c1710959 0x9243f14a0d841e) (w 0x283e26284fa8fc7 0x1894161850b0492 0x10542ef85d70b36 0x5b240ac81506aa)) (q (w 0x113440a456b8ad6 0x284613482cc902b 0x1442509c031030d 0x284c2204a158912) (w 0xec427e4a138886 0x286623f8470942f 0x110250dc45305f9 0xf4417e4a1d88a2))) (q (q (w 0xd1c3d34a1f87a6 0x9b427f47a78736 0x288e14d82c29443 0x145a512c29b0589) (w 0x862513c4850566 0x28a61468291013e 0x28ae0a080bb1265 0x272a516c20d048d)) (q (w 0x5c44d349cb890a 0x28be2248804934f 0x1462518c29b105d 0x20641ef4a33857a) (w 0xa6c40a4a35864a 0x282618d8a08946f 0x4c251cc811082d 0x83c1474a3b8172)))))))) (q (q (q (q (q (q (q (w 0x141c1aa88f8947b 0xfbc2ea86230822 0x28fe1a384a491f3 0x144a520c4810941) (w 0x257c25f4a438916 0xaac166495f897a 0x291e107896e948b 0x1ba24cec29f1339)) (q (w 0x29263758491089a 0x287a525c7a70a21 0xbb41804a4d8912 0x23429387cd0b56) (w 0xf7c1f18025009a 0x1f42176c3ab0752 0x16b41944a4f831a 0x108423845ad90aa))) (q (q (w 0x294e226818a94a3 0x27b252ac4dd05f9 0x269a4f6c24904da 0x10b42b1897f0b4a) (w 0xdc42ea8601134f 0xb1c0f5852894af 0xd6c124826d0db6 0x131426685b109fa)) (q (w 0x1b9c4f085a90ac2 0x12924f0c6bd0dba 0x296e2408a5983fa 0x10544f083570c72) (w 0xef44d249e188ae 0x13fc1358a12934b 0x232e49a88ca94bb 0x23e2176c37105d9)))) (q (q (q (w 0x278c2ec47af8f5e 0x278e20988f98bae 0x11f44fd891507a9 0x1ebe30987ae94bf) (w 0x1ebc42186011361 0x282a4d8c371098e 0x1ebc2b186010b4a 0x158e1b884c71362)) (q (w 0x1696192842d14a1 0x104a4d8c32b1431 0xbe420447c38f86 0x286625582349417) (w 0xf7a528c32514a1 0x115c1b882ed0b4a 0x19fa2d2c8191086 0x12044ee49eb93d6))) (q (q (w 0x298610e84d493bb 0x134a531c37b05f9 0x2412532c5a70c1a 0x252426049058686) (w 0x11242224a678f62 0x29ae3ef87b094d3 0x141c115838914c9 0x23fc222422b8a1a)) (q (w 0xeb427d82ff0492 0x19741eb80bd09b2 0x13144db4a6d8dc2 0x23461ae88d0936f) (w 0xbf41b08453125d 0x29c6226892e94df 0x11f44fd891505f9 0x238c1ca811094e7))))) (q (q (q (q (w 0x29d420f840c94eb 0xd744ae82fd1302 0x13e4229897f0dbe 0xbec1ea441f89ae) (w 0xa741044a7585ee 0x119c22d85730506 0x31403283e5000a 0x23c4a242098202)) (q (w 0x1fa408087b10412 0x8264a486d6811f 0xa7620e844f1205 0xbb2481c2ff0759) (w 0x104c2ea88431032 0x12cc2b9820685db 0x10d406384cd000a 0xeac23c8507004a))) (q (q (w 0x18042d286250752 0x4042ea85d71086 0x104c17680fb01fe 0x81e22b8371128a) (w 0x11c221ac44d1481 0xc94266c4770376 0x25262ea881907be 0x278253bc3330f99)) (q (w 0x146a4f0c5930c46 0x20641ef83e301f6 0x252420a89e10a37 0x197437384350842) (w 0xec41dc83b3077a 0xdc436e86bd040e 0x1b8c37886ed0dc2 0x10844a444358d3e)))) (q (q (q (w 0x10d41aa841514ae 0x1b7422b82070762 0x1bc434f86e50d7a 0x1b8437186ed06e2) (w 0x1ba450183a8886b 0x17542488a491086 0x278637583710826 0x1884501c44d14b9)) (q (w 0xec4310c3bd0cba 0x10d4375842313c2 0x1b8c37686e50dbe 0x118c25644358dc2) (w 0x158c40c860107be 0x1bbc44a84c70f5e 0xdc437886e5086a 0x10d637086e30dda))) (q (q (w 0x51c09d89e512ed 0x1b9421a85639322 0xa744ee44358d3e 0xd842298a40853b) (w 0x263c32e47af8222 0x31c05d86d90dae 0x25141d581010166 0x175442187af06d6)) (q (w 0x1074501498f8826 0xa3c19b89629323 0x40425d85ad0db2 0xf8c4a480ed01fe) (w 0x2064312836b07be 0x1b9c2ea85d70f5e 0xbf225dc4570dba 0x136425a87af9362)))))) (q (q (q (q (q (w 0x146c2c989ed09fa 0x12041b584a503ca 0xd5452084530222 0xef432e84bb082a) (w 0x263c1d883b90766 0x1af436e86e70dbe 0x299c36b44bb8de2 0xf5c53680bb09b2)) (q (w 0x141a28dc6e10cba 0x79423c89ed141e 0x29bc1ae89310942 0x1b9e37886df07a2) (w 0x1b9c1eb83930a35 0x15fc3ef859b1412 0x18942ea88430bbe 0x1ba452484130bae))) (q (q (w 0x10d425d86eb0922 0x1b94370869f0dc6 0x29c41ae8a6e8a37 0x1ba428d89410dcf) (w 0x12ec37586df0922 0x1b8434f86e3086a 0x1364373451b8dca 0x124427c86e91293)) (q (w 0xec437586df1492 0x1a7c37084bb0a36 0x12ee37284350dc6 0x31402585210ad5) (w 0x4043d883e50506 0x16e436b820f0db2 0x23e426284c10402 0xdac1b9811106c2)))) (q (q (q (w 0x14c43ef86bd0dba 0xa7437484570bbe 0x146e20985d51032 0x1b6436b87e309e1) (w 0x40405980c70862 0x146c4a283ab0752 0x2064421829d0dd2 0x104c2ec87b90baa)) (q (w 0x92415688ca853b 0x1b5c06382350aee 0x3d436c867f041e 0x130228dc2010202) (w 0x27f22b5c28f136e 0x15ac28d865d0176 0x15ae07681010db2 0x1bc107808f0db1))) (q (q (w 0x148426285370982 0x116c36b80c50a0e 0xf944ba8131064e 0x1b741b583730ad6) (w 0x15fc3ef84a90d7a 0x175440c85df0a62 0x23e20985d70c4a 0x1b5c286820f1175)) (q (w 0x404063845b0db2 0x25141d583df01da 0x189414e86eb011e 0x17542eb88431032) (w 0x12ec37788950826 0x1bc434f86e10dca 0x25da047c4350dc6 0x1b6c0a2863903f2))))) (q (q (q (q (w 0x158c047429d828e 0x1752047c69f0dca 0x2942193c4130b4a 0x206430083df134e) (w 0x13f221ac4570dda 0x10844f689b114aa 0x1294226845303ca 0x175420a8355100a)) (q (w 0x11f436f84350b26 0xec41de865d112a 0x1af436e847d064e 0xc9e37086ed06e2) (w 0xa3c23182010965 0x206430086d907be 0x1754076895b0202 0x183221ac413128a))) (q (q (w 0x188444a44bb8b4e 0x1bac21184350762 0x1b7c3768371064e 0xc9e371869f0dc2) (w 0x2454108837d0221 0x9ac27e824313f6 0x4c436b865d0166 0x144c4ad8975123e)) (q (w 0x11f437186e109ae 0x144c15e8408886b 0x112427584c511c6 0xbdc17c8361100a) (w 0x274c483456388fa 0xf8419284710fce 0x158c08889db06d6 0x20643dc84350dde)))) (q (q (q (w 0x177c2ea85d90fbe 0x1b8c34f86df0826 0x23c372832708fa 0x7942c989ec8223) (w 0x197425284fd0aa2 0xef420f84d7086a 0x11f408883b1112a 0x23c193869f0dc2)) (q (w 0x1ec410441118dca 0x82610080bb0f96 0x2ec10489690755 0x27441248a1f0cba) (w 0x1f7c42184f909f6 0x104c2ef85d51492 0x13e2104c4d70dbe 0x135c10483b11492))) (q (q (w 0x2ec4fe89928413 0x83c14186d887c3 0x25d41f286d708ce 0x8041f0865d0a36) (w 0x256c080895087c3 0x92447d441f81da 0x2cc1b582430982 0x25d409883e30dae)) (q (w 0x20643dc83e1083e 0x17643ef857f0a62 0x225420985df0baa 0x44437582090dde) (w 0x1a7c37086e5064e 0xa72088c08f0dc6 0x4440a3813b13d6 0x23e372869f011e))))))) (q (q (q (q (q (q (w 0x1112088c18512f9 0xa760c28209860a 0x1b9437883ef0dc5 0x17043034327811e) (w 0x107e26284b087c3 0x271a21ac355125d 0x145a28dc2fb0912 0x15ae15e85638916)) (q (w 0xfc433f857787d2 0x1b8c372808f064e 0xc9e1818a1c811f 0x11522d2c0650a39) (w 0x16e617e84891302 0xeaa310c4590a11 0xdc41d4465d86e2 0x1af626388328cff))) (q (q (w 0xeba36cc7f3051d 0x1432371c3df10da 0xa02374c2c5117a 0x1e9c27c46eb903a) (w 0x13cc25046ef8a22 0x1f9e4cc89748f97 0xe74271489586e2 0xffc0a78808917b)) (q (w 0x232e07b83e29013 0xfc438582b50d01 0xfbc51848f987de 0xcf41c5856491f7) (w 0xe2e08b81150322 0x1c1a2b2c3ff0b8d 0xffc41745c78982 0x9843844907854a)))) (q (q (q (w 0xfbc4098a2492a3 0x258e0f981e092b7 0x77a4bbc29f0a19 0x29a4c7c2810336) (w 0x171a053c51d0a72 0x27e22e3c4c5098e 0x149a4c9c3cd04c2 0xb0a07cc0f901fa)) (q (w 0x142a4d3c25b0546 0xa8c1618227844e 0xa6c4008a24936f 0x3ec07f85249003) (w 0x27361f889cc938f 0x96614b82590585 0x224a4e8c1e702e9 0xc6e18d8321137a))) (q (q (w 0x1134250834506a5 0x1c14248870314ea 0xcc402b87fa937b 0x1c1424986d706a6) (w 0x131c1f789e280af 0x276e1f8894493a7 0x129202bc9bd00ad 0x7fc16889bd8386)) (q (w 0x5140a3863b0dea 0x274c35089dd8266 0x1bec4ee820693a7 0x1bdc37f83ef0d42) (w 0x1c1c02b83b10d7e 0x272447149e18dfa 0x272622684f30842 0x201423e8a7314be))))) (q (q (q (q (w 0x15c37c89e10e16 0x11f44e48a7293c3 0xe4c25e49c9900a 0x7c425249e3873a) (w 0xe4c25e846b13cb 0x1be419582fd073a 0x1c0c24a86d70636 0x27ae4f0805706a6)) (q (w 0x1ebe20e89e30f5d 0xc6c37c89e113d6 0x10f40f0405780ae 0x27ae0fb81de93c3) (w 0x77a4f6c1af0521 0x12760d78861093a 0x1304100816d0505 0xdc429287070ada))) (q (q (w 0xf8c03280670182 0x127437981010f62 0x17543ef85311032 0x5141f784170bbe) (w 0xd94471863b0e16 0x1afc37b84950dae 0x278a2b6c45706aa 0x206c1f149fb883a)) (q (w 0x29cc38549fd8822 0x4044fe83ef1407 0x1c1c1b882fb06aa 0xd342b6870313f6) (w 0x1a8437f839d0726 0xec402b86f90f4e 0x1274379456d8df6 0x127602b834d0ada)))) (q (q (q (w 0x15c24e83651231 0x1be43fc449d8d42 0x1bf424e80570636 0xbf42458914893b) (w 0x15c37c831b06ba 0x1c2426384ea8adb 0x108c2208449089a 0x124438186f90e0e)) (q (w 0x119c14147f98e0a 0x7824fec101130e 0x1fea504c43d093e 0x1be450484450346) (w 0x8044fe86f30426 0x1b5c3fc89e30982 0xe7424887030926 0xc6c1ae82fd0726))) (q (q (w 0x1c2c1f785310df2 0x20642ec87b90ada 0xd5420b85df0baa 0x1bfc1b2863b028a) (w 0xec424e870500ae 0x282422240578d42 0x12762ff84a28347 0xdf202bc0570df9)) (q (w 0x2004385456d8726 0x7940fa84890dea 0xf5422689310942 0xf5618d86f905fa) (w 0x10ec2ffc9e30e0d 0xec4385892f13a6 0x106423447f980ae 0x104c38383d913c6)))))) (q (q (q (q (q (w 0x170440783a90cfe 0xa042c4858b0be2 0x245428a8479052a 0xe741e887090ff2) (w 0x184432f83d50736 0x6b438286f30202 0x27743fd819b0362 0xc1c37e82ff0762)) (q (w 0x1be4003831b069e 0x1bfc35080570df6 0x146a1eac05706a2 0xfbc3858a731392) (w 0x1be438382ed07d2 0x1c141d886bf0dee 0x1a8437f89dd0f5e 0x1c1418d86f90dfa))) (q (q (w 0x125438186fb0926 0x1a821ecc3d50dae 0x210c2ea8417028a 0xec44fd87070cfe) (w 0x1bf4381805705fe 0xd7437f863b05fa 0x1bec1ec835506ca 0x1b5c24984950e0a)) (q (w 0xf5618d86f907aa 0x1bfc1ecc3ef0821 0x10142dc441186aa 0x273440086810e16) (w 0x1bfc3f886fd0202 0x7940fa81f70dea 0x129435086f30336 0x11fc210886108ea)))) (q (q (q (w 0x125436b89b106ba 0xcac17d86f90e06 0x11fc21d84a08a37 0xc6c28d89b106ba) (w 0x81a28dc0570762 0x1bdc37f89dd07de 0x1c1c37e83b10d7e 0x210c2ea84110df6)) (q (w 0xec437e86fb0cfe 0x280c02b82ff0e0e 0x81e35086f90a36 0xf64209835513b9) (w 0x25426a441187de 0x9fc4a282c30322 0x26dc080829b144a 0x13c4384409587de))) (q (q (w 0xa54166824909ee 0x129422484790a1a 0x13561d881f5094e 0xa343f9803103c5) (w 0x1ba43798295035e 0x277426a86f5012a 0x12a402b87010df2 0x177c298859b07de)) (q (w 0x17643dc85d70c4a 0x15c1a783b10822 0x1b5c539870b07aa 0x81c4fd8703092a) (w 0x1be418d82fd0dfa 0xc637f86a10a36 0x2561f7848b0e15 0x1754421867f0bfd))))) (q (q (q (q (w 0x129c21d80950826 0x129c21f81e0812b 0xec404a420783ea 0x124438186fb05fe) (w 0x1bf402b80310e0a 0x1be418d82fd03e2 0xc438284930dae 0x124c36b86ff13ca)) (q (w 0x1bfa04ac0310e0a 0x81c37a8095028e 0x1b5c02b8a750d42 0x1c1424887030926) (w 0xd3c02b40958062 0x81e0f884a680af 0x2542488703089a 0x1c1424986d700ae))) (q (q (w 0x7dc0f040318062 0x2561f7850680af 0xf7a18dc13305a1 0x104620983d59036) (w 0x10fe1f3886d0751 0x251a25dc4bb13e1 0x84c14744d583f2 0x4a404b812c8427)) (q (w 0xa4404f828c825b 0x16260a7867a8a37 0x23122dcc203095d 0x1104223844902ee) (w 0x17fe0f8888e8be3 0x130a36bc09d0025 0x5fc46346e9842a 0x1fe60c082448f5f)))) (q (q (q (w 0x192240dc187088d 0x9fa430c1e906ca 0x80c25848e191c2 0x24be1018232922b) (w 0x8ca4e4c1fb1489 0x16a4e9c5931062 0x289202dc5210a66 0x1134221453383d2)) (q (w 0x27f6247851693bb 0x144a501c4530941 0x8542428a098566 0x135c25f84bd0146) (w 0x11cc1a28476941f 0x287606383aa868b 0x18fa518c2a50d1d 0x292639686a5028a))) (q (q (w 0x11ca528c3ff0825 0x295e0d48a558902 0x138252ec3711289 0x145c270c5130742) (w 0x12fc1cb84e494bf 0x29b63e184ee94cf 0xa3a537c8f30521 0xca53ac293036e)) (q (w 0x70c1464a79860a 0x29f620e844694f7 0xacc24284e1144d 0x289e17f844689c3) (w 0x17fa53fc2b31451 0x6845374a818916 0xfbc1f8869a9507 0x1c5c1f88682950b))))))))) (q (q (q (q (q (q (q (q (w 0x2a2623e84a2950f 0x2a1434683ff0ef5 0x195426386509517 0x2a3e26b8512951b) (w 0x11da2dec5bd0cb9 0x13144b44a91835e 0x2266545889892d3 0xb02549c18303c1)) (q (w 0xb40f049d393a6 0x1b5e12282410dae 0xe844eb83470811 0x6ec28b87ff152b) (w 0x23c41464a97836e 0x1acc24a869e91e3 0x1aca54cc18502fe 0x124c248808f0302))) (q (q (w 0x2a760d28a549537 0x108254fc2110842 0x2a5428b4aa1896e 0x11342514a958a26) (w 0x77621e81dc9547 0x1ad2552c1b703bd 0xf9419284671136 0x175429888190502)) (q (w 0xfc407b84150bbe 0x18d40a686af0d5a 0xaf433d829506aa 0xae415986a30d4a) (w 0x1aa42458361152a 0x124435a4aa786ca 0x2aae26e88d09553 0x1ad2556c47d0a25)))) (q (q (q (w 0x11343594aaf8926 0x2ace1f786ac9563 0xc5e19083170f7d 0x27bc2f0832b14c5) (w 0xc1435481bb0356 0xdec2f04a638606 0x11dc1a2832f05fa 0xc1420e86a914c6)) (q (w 0x121c4f743458606 0x12f426c82fd0656 0xc0c20e86a9068a 0x120c272895e868b) (w 0x107417d832b13de 0x19ec09981248907 0x14c42ea861f0826 0xeec1d485c31086))) (q (q (w 0x11f435d86af07de 0x258402980510d46 0x178419789ef08ee 0xdac1cc837b0d5a) (w 0x80420686ab0d52 0x27ba028c41d072e 0x13aa1bdc41d12b2 0x19ec224861f1152)) (q (w 0x6dc0dc812b1426 0x295454e86a30402 0x84404f86af0776 0xdec19785e10fe6) (w 0xe9426d86ad0d76 0xe5c02884bd098a 0x1ae424182fd081a 0xc1418186ab068a))))) (q (q (q (q (w 0x14617f841d0d52 0x17821a2c3c30d11 0xefe0518399877e 0x12fc1cb844d09c9) (w 0x14040d481ab077e 0x1443df841d088e 0x24108881a877f 0x145a1ccc4470732)) (q (w 0x2a9c252448387d2 0x130c1df86bb09cb 0x6d40d281a90732 0x14420e81ab0376) (w 0x432028c41d14aa 0x13fc35c41ab80aa 0x28ca1ccc3b10776 0xdc437143bf93ae))) (q (q (w 0xeec1e1866c8c3f 0x19dc1de87848d13 0xf3433448a98d12 0x28c10d49598ec2) (w 0x7c424e44b98972 0x22a44ac876a92c3 0x1e041de86729467 0x19d41de878294c7)) (q (w 0x90404e821a956b 0x6940ef4ab7848a 0x6c60d881de9573 0x1acc55dc0510d6d) (w 0x19741f084b2957b 0x4d451d43e186e2 0x15be2b785ae9477 0x16be13682ad059d)))) (q (q (q (w 0x1fc431a81590d5d 0x95612a84f08fe3 0x209e14c8151104d 0x2922211c2e50845) (w 0x1a244ac4a498fe2 0x241617089048d13 0x280a2d7c15d0b5d 0x4d44c1495986c2)) (q (w 0x29962158a649307 0x16b2515c3bd1455 0x54448345ad85b2 0x33400480ce920f) (w 0x33e0ab8992819b 0x14de290853700dd 0x1f7633f84c70fb9 0x104a4c9c2730599))) (q (q (w 0x5dc0f04abf901e 0x86c004818a9583 0x6dc41685fe9587 0x604447482d8386) (w 0xb42563c1e1158b 0x10344af4ac991e6 0x2b2e02f8080881b 0xb3a566c1b510cd)) (q (w 0x19743b04acf856e 0x2b4e3c18ad18ede 0x1da456ac4c70ed9 0x2b660fa88dc95af) (w 0x13c256dc1a10ff5 0x122c27247c38f86 0x2b7604d810a89cb 0x20964e288250a15)))))) (q (q (q (q (q (w 0x58a56fc3230079 0xdac0524ae186ca 0x2b8e04d828e814b 0x297a4c6c47d1319) (w 0x6ec1464ae58916 0x2ba60f68a4495cf 0x1c222c7c55f0b1d 0x1540854aeb898e)) (q (w 0x197202ac51b0522 0xb2c0ef451b8176 0x3c407785268597 0x22443f285e095db) (w 0x18944c284fc95df 0x2bce158829095e3 0x90a57ac20f0519 0x28361078a0d005a))) (q (q (w 0x78257bc1a103b5 0xa541464af982fe 0x2bf61e1865c95f7 0x138a57fc0cb01cd) (w 0x6041204b01841e 0x2c161ff86ae9607 0x25a61f189690a15 0x2c1e35b80510d69)) (q (w 0x2312584c8bd09fd 0x231612b83c3017a 0x284a585c2030469 0x24ac28a4b0d889a) (w 0x125424987929257 0x1a32588c08f161f 0x7ec1664b1381e6 0x13ea58bc2b9162b)))) (q (q (q (w 0x4045894b1989ae 0x2c6e248871a9627 0x2c5c25184f51485 0x2c7624582b903f6) (w 0x2c7e06380b90cd1 0x19c2590c4950ec9 0x12543b94b23892a 0x2c9e24a8794964b)) (q (w 0x2ca6251844d161d 0x19ea595c4950f2d 0x1a0a596c0f70202 0x2ec3894b2f81ea) (w 0x1bea598c6610d46 0x2c7e58f865f0176 0x4f609e81410c91 0x2cce31e80690d45))) (q (q (w 0x2cd632780690d69 0x1a435c4b378926 0x2cee1b284a69673 0x2cf600780110219) (w 0x192452481e90589 0x31c11b4b3f8e5a 0x2d0e0798a3a9683 0x236a5a2c17f0fc1)) (q (w 0x6a457a4b478352 0x94409f82c29693 0x4c42e489c49697 0x24d4099868f1116) (w 0x8da5a6c76f059e 0x1614295828103a6 0x101a5a7c5530aaa 0x49e093812300c2))))) (q (q (q (q (w 0x23aa5a8c4950efd 0xdc448a4b5382b6 0x233e24a88ce922b 0x20125aac863112d) (w 0x285a26fc4df11a2 0x142c2098b57898a 0x2d6e0f982d096b3 0x2d76146823b03b5)) (q (w 0xb9417182f51311 0xa941fa88249313 0x2d7e10784c0904b 0x202375c6eb07c9) (w 0x23a5b0c1c50382 0x1a43554b6383be 0xa8c2944b658c8a 0xfec1fb85a896cf))) (q (q (w 0x25f60c1897c87ef 0x16e25b4c1071019 0x3922dcc76915ae 0x159c0be40e58196) (w 0x12bc452827c8acf 0x2db60f5835a96d7 0xe04199830d135d 0xf8c20a84130a1a)) (q (w 0x160c2e6880f0c46 0x40414086eb0b16 0x2dbe0a3829b07de 0x1d8c39d8b718ebe) (w 0x1aac3b087290336 0xa04080875e96e7 0x113427d4b758b06 0x213c5ba88ac96ef)))) (q (q (q (w 0x8da456c729028e 0xa0407c80c3003e 0x164c1fb88310b06 0x20cc16188a70792) (w 0x1d8c39d876b109e 0x51c14d86fb0d8e 0x15742f943c98e52 0x66c14d88ac8be7)) (q (w 0x6ec55148ad8e52 0x22b45bdc1f116f3 0x115c21286ab0ec2 0x22b63898b73097e) (w 0x2dec5bec4910ec9 0x1d84262819b0792 0x1c4c3558b73115a 0x16e456b86208793))) (q (q (w 0x1ca414d85010ed6 0x76422146218df6 0x12443b2887716f2 0x160c30286230c42) (w 0x108c101827d0b0e 0x2dcc22b83c90ed2 0x1ca414d86fb0336 0x4044a141d98e26)) (q (w 0x1d7a1e4c3250ebe 0x1886286844387de 0x18941e4847508f2 0xb0c2c985951032) (w 0x22b63b0829b028e 0x2dce394884f0d56 0x2dee23f832b08e9 0x13f427f84d91435))))))) (q (q (q (q (q (q (w 0x9443348b7b143e 0x1aac39e88ad0492 0x1ca437d8b730ece 0x7940ef48ad8ece) (w 0x17341e4876096e7 0x1d7c080827f0b16 0x80c14d842108ee 0x3e42f34b7f8ed2)) (q (w 0x9fc2dc802302e2 0x160c30087f71616 0x1404363873b1062 0x8e3b482030536) (w 0xe1c189833f135d 0x13bc276858d0a12 0x2b5c01186130c46 0x1d8c39d876b109e))) (q (q (w 0x1da4394829b0a02 0x110c40a40238df6 0x1d8414d81470627 0x1ca45bf842d0046) (w 0x22b435586fb0ece 0xa6c22e8b74870f 0x1654312829b0c42 0x1ca414d81470586)) (q (w 0x51c3b044438ec2 0x16e614d831288bb 0xa6c16184430b25 0x2dda221c72908ba) (w 0x110c124884f1292 0x1aac39e84910eca 0x132c1ba4443870e 0x3e425784b30b6e)))) (q (q (q (w 0x2fc06184650202 0x1804585827d04fe 0xb0c2c988310b06 0x1d8207cc2030536) (w 0x117407c884f0626 0x1ca414d86c70e76 0x110c5be86fb0ed2 0x1aac38981d9070e)) (q (w 0x16dc1f9837681f3 0x119c29383e507ce 0xa0405f80c30092 0x15442c188190f62) (w 0xfbc40a41d98202 0xe5c1be4313828e 0x5dc11c43758986 0xdf65be876686ef))) (q (q (w 0xe1e286846107c9 0x2fc061804b14ed 0x14bc40787b1082a 0x66c14086eb0b16) (w 0x1d840fa83ef03be 0x40436387650922 0xdac262899687e7 0x129a221c4c3097e)) (q (w 0x10540f08355087a 0x1d9c0ec85d503ea 0x1cec1f78443083a 0x1d8408084a90d8e) (w 0x1c4c355875f07e6 0x1fd20ecc0f90df6 0x8aa1f9c3ef1236 0xf1c1ab8625135e))))) (q (q (q (q (w 0x15ec2a986890796 0x19a458f87f507e6 0xb440af815d0c8a 0x12443b081f507de) (w 0x4043b1873b0eca 0x5745bc82728797 0x7d443182d103be 0x1aac254875f0796)) (q (w 0x76414a829f0d16 0x21320ecc0f90e26 0x25a2221cb1f02ba 0x1ec2230c62510d6) (w 0x5744a344438886 0x130e298898e88cb 0x12c199845b0f99 0x105428680bf0186))) (q (q (w 0x203c31187b11286 0x162c2c1852f0b9a 0x132e1f7810104fe 0xccc1b7830d0b59) (w 0x104c20a804f08ce 0x1754141894307c6 0x154c2a8858510d6 0xa5414f868b0886)) (q (w 0x1b1c3b183ef0996 0x1d8408086fb0406 0x119e3b4875f0e26 0x1aaa232c1ed08c9) (w 0x5dc460446788ce 0x179e0ef81e10336 0x76607c81d908cd 0x50434584650cd1)))) (q (q (q (w 0x1aac3b086218276 0x1d7a07cc0f903b2 0x80437d86c70996 0x1c4c394829b01f2) (w 0x23a45a541d98ec2 0x1bec3348b1f04a2 0x76422e87288997 0x30c28e41d98d56)) (q (w 0x7418688b28dd7 0xcf40218391010e 0x4c420984150a16 0x203c3118117022a) (w 0x162c2c1854d0a5e 0xa7c07983ff04fe 0x1bec0fa85e6803b 0x743458465163e))) (q (q (w 0x1cec3b186c70c42 0x169c22d85a08bcf 0x1a2421686250456 0x15ec199830d078e) (w 0x24941f983cb0aa6 0x1d7c080844307de 0x18840e487630e76 0x1aac2328b1f0cd2)) (q (w 0x19140f989f4878f 0x1a2c2f38295078e 0x1d8c3638621003a 0xf1e25486ab0e76) (w 0xf2e08083ef0af5 0x1c4c07c8201078d 0x764310846703b2 0x263a07cc7610d56)))))) (q (q (q (q (q (w 0xc744eb41d98b06 0x1cf41e3c48b0a2e 0x1db40f882bd07e7 0x1c4037444381f2) (w 0x1cc413406f8392 0xb142ca854b022e 0xfc43af40738532 0x19143b0807308cf)) (q (w 0x12428f853500de 0x24fc14080bf0186 0xb142c985510b06 0x3cc14c86c70e76) (w 0x1a2c39486fb03ca 0x1be38986ab0886 0x164a039c4c30bbd 0x28fc47141d983b2))) (q (q (w 0x13f42128a1f08fa 0x2c6426b8865089a 0x130e39e8249109e 0x1db426181d90585) (w 0x1a2c079829901f2 0x110c03787290e26 0x1ec43af406f8d56 0x94416385930aa2)) (q (w 0x76635586fb03ca 0xfcc07c82bd0ed9 0x7641f9c0f90eda 0x1bc33486ab163e) (w 0x2d2a0ecc7130e52 0x3cc51d85510b26 0x19a40ec868b0532 0x1ca437d871300de)))) (q (q (q (w 0xe4041406f8d56 0x130e1f888ca83b3 0x1db21e3c2bd078d 0x147e28b80f90916) (w 0x13f229ac9670e51 0x168639e8511149a 0x6dc2f3c1bb0a2d 0x14d407c876d03be)) (q (w 0x80c13f85830b26 0xa6407986fb0ed2 0x14d638987290d16 0x110e03786ab0886) (w 0x92442784d70b41 0x9fc2c185930586 0xfcc345853501e6 0x3e43b6871303e2))) (q (q (w 0x110c10086ab0e52 0x2640e2812a87e7 0x12dc25c86e9013e 0x1a2c10b85150a2e) (w 0x110c1f982950532 0x1ca407c876d0e26 0x80c03787688133 0x1be37d87130402)) (q (w 0x147a1f9c4cb0d55 0x1db404c83f3052a 0x266037872901f2 0xfce1c083331165) (w 0x105405f80c30096 0x1ec44c383e30826 0x162c29785cd101e 0xc243b0810104fe))))) (q (q (q (q (w 0x1d8c39d89d70ebe 0xfa4355873d0d8e 0x12e607988ae8887 0x2fc06180430a39) (w 0x14bc08b8523127e 0x92c13f858b0a9a 0x1d8c39d82c3049e 0xfa439486fb0d8e)) (q (w 0x110c34584b901e6 0xfca221c6ab0df6 0x105405f80c30092 0xa0c4c383e30826) (w 0x160c40c880f0262 0x4042c985990aa2 0xa0c40e898687e7 0x30c28e80490096))) (q (q (w 0x1260808131017e 0xf8c209836f079d 0x154c2a8886b0baa 0x171442d87690092) (w 0x93c1e9852302ea 0x1cec124884f04a6 0x34c37d86c70ec6 0x30e39481010612)) (q (w 0x19140ad836903b1 0x1cec024852303d6 0x1260f286c70ec6 0x15840ba85b116d9) (w 0x10541c083330b4e 0x17544c383e30826 0x1242a9855110d6 0x4041f980c3058e)))) (q (q (q (w 0x275c3af83090ec2 0x110c14c82970d16 0x1cf436387630e76 0xfa435587290df6) (w 0x104c1c08a4e8093 0xb1c19983e30462 0x21ac29585d504b2 0x15542a883f30af6)) (q (w 0x4043d889250aa6 0x275c3af83090ec2 0x1cf436387630e76 0x2d0a061c25107d2) (w 0x1a2c14c80f30c32 0x1243348b1f0186 0x1bec389806f0132 0x1aac39480f90eda))) (q (q (w 0x12639486ab08ba 0x1452037c3551275 0x7d4024409989ae 0x1db415c80488187) (w 0x230c497404981f2 0x14c447a41d98892 0x2a5425242318bbe 0x122c184c31d052f)) (q (w 0x1db4024873d06df 0x2dc2024c0c301f2 0xf2420e84770336 0x20643b387650046) (w 0xb0c2c98493092a 0xa6c3b1873b109e 0x1d92011c729028e 0x51c01184950b72)))))))) (q (q (q (q (q (q (q (w 0x1db439486e10ec2 0x8e02487130d56 0x2cea061c41d1619 0xd2417e40f98892) (w 0x19121a4c4a51126 0xf3e0af838180d2 0x299a1f9c5790465 0xf242664443883a)) (q (w 0x80413e858b0b9a 0x1c4c3b6841d0886 0x12543b284930ece 0x2fc29243c98dc2) (w 0x14ac11c806b00da 0x9f40b885870bca 0x1da456b820316d6 0x1bec363873b0792))) (q (q (w 0x1b8424a84930e26 0x1d840eb876b0092 0x75435580490dc2 0x12921e4c0490dc2) (w 0x7fc22ec36516c2 0x1a2c1e780690c8a 0x1aac3b683c9053e 0x1c4c02486e10046)) (q (w 0x2b3424d8a128793 0x7fc59d43cf883a 0xf2443b83810937 0x8c02486e1092a) (w 0x21dc59d40238d56 0x2fe05f86ea8793 0x5c225cc1fb1341 0x1b820b8c5230b3a)))) (q (q (q (w 0x1292265c049092a 0x2b34238851f869a 0x1d9c29ac47d083a 0x8c02486e10926) (w 0x274c0e583f28a9b 0x1c4c2a687690406 0xfce02486e10df6 0xb022bcc54d0ec9)) (q (w 0x80c0e781d31006 0x1c4c1f985790ed2 0x1d9402486e10df6 0xb062658729109e) (w 0x11f413d8aab0ddd 0x1d9c3b2873d10ee 0x12437083f38926 0x1074507459d8046))) (q (q (w 0x132c2ce82c08b43 0x1b8424a85788583 0x113c26f44cb8092 0x145c289840313ae) (w 0x1cf4249876708fa 0x1b8424a87650996 0x1a2c14a80230092 0x1ca438982c10532)) (q (w 0x113e24987668583 0xb041f9c49507e5 0xb0601180490dc2 0x1d9c23e82b914bd) (w 0x12437084930a9a 0x12543b282c10046 0x8c58e80490dc2 0x1ac29240238582))))) (q (q (q (q (w 0x28c10a404980da 0x85621d83528147 0x1292160c4db0a29 0x2c7c355443b88fa) (w 0xd261cd83488997 0x137e1f7810108c1 0x7840f2819b1001 0x1fea2a6c18110fa)) (q (w 0x1d8c39d8b6f0336 0x15e622b87610e26 0x1d9c248854d0ec9 0x1c4c3af81010af2) (w 0x8c3b086ab028e 0x124c0ea8b708a9b 0x1b8438987630e76 0x1db43b086ab0a9a))) (q (q (w 0x40441b84de8a9b 0xe1e1c3828089bf 0x11d22bcc1a508e9 0x286a2cec1b50382) (w 0x16e625284a7091a 0x67413e45c58fb2 0xe245328221135e 0x1894286850b0676)) (q (w 0x164c2ca830d0b06 0xa6c162895b11f6 0x244530419d87de 0x1ca21c4c28104fa) (w 0x51c355454d8a9a 0x2a0420e8a9c8bcb 0x18860c088c68c33 0x1bae3b384910eca)))) (q (q (q (w 0x20b230cc0230c32 0x18640118ae503e2 0x1ec43f7827e8c33 0xb142c985510b06) (w 0x27cc16346ef8202 0x186630c854c8f9b 0x203c20a83e91255 0x1a2c14c82c30b32)) (q (w 0xc7427a8355077e 0x7c424584a3094a 0xefe389873d0492 0x90c05984670af5) (w 0x20343458a9f01e6 0x1b5c54a817f057a 0x10ec0d8831d06aa 0x1cf423e81f110d2))) (q (q (w 0x1bac1df80230e26 0x1d8430c86ab0046 0x275a0d8c54d0e52 0x216c58c80990642) (w 0x6c60d886e0877f 0x2b34233c1bd15c9 0xfa4471461988fa 0x203c2768415098a)) (q (w 0xb0c2cb85990f72 0xd542248a95052a 0x186421d8a89063a 0x1dac39e847d1642) (w 0x6c230cc7610492 0xda447b46d79642 0xc740db8a9486d3 0x1cf456688670876)))))) (q (q (q (q (q (w 0x119e23386eb88fa 0x6dc46d843d156d 0x10ec544831d152a 0x11f436b86eb08ce) (w 0x6c430c80230e7a 0x6c422787290a9a 0x6c62a681b107e6 0x13fa1b4c36913b1)) (q (w 0x1146135845107a6 0x1ca43b085e50361 0xd04022805a8363 0xa0428680b5016e) (w 0x14c4312893f022e 0x177c2eb87df0a9e 0x6c2022c0f3053e 0x131c34d405b89aa))) (q (q (w 0x1fdc38340b78d2e 0x94c16143418e6a 0x153e129868088cf 0x19c2bac5750415) (w 0x8e432e804701f6 0x2d040638975049a 0x1c94352872b0dea 0x177c2bf87df0d86)) (q (w 0x1de2126c5d51086 0x13ba30cc7a507de 0x1b5e30982c30a0a 0xa42375c02901cd) (w 0xb0c14a87d98342 0x7a446c47ef84a6 0x200e03486a08feb 0x1a941f789f70fe9)))) (q (q (q (w 0x200c406c0690d5a 0x207603486ba9007 0x2ce2413cb391006 0x22ac04788270776) (w 0xdc425848278266 0xa540da8290905b 0x1bf40f283ef105e 0x97c03288b4906f)) (q (w 0xa8c1b9859b058e 0x104c41789450bbe 0x212437e801507de 0x20dc0768109020e) (w 0x1afc37b86f50d42 0x41241bc1e50e02 0x25d450e85490126 0x1cfc35685a900ca))) (q (q (w 0xe341fd83ef06b2 0x13bc2098417084e 0x210c3dc880f09e2 0x164c2cb85990aa2) (w 0x9522a4c253058e 0x15a4222817d0892 0xbfc21b85250e62 0xeb4032806701f6)) (q (w 0x210c3dc817712ea 0x17542ec824d0fbe 0x31c1f784130bbe 0x1b0c39286a50e56) (w 0x43c13b88370a92 0x1dea0bec1c903ca 0x25d450e841307b6 0x16642a88843101e))))) (q (q (q (q (w 0x1aec12982c70b26 0x23a126c7390e16 0x794126817d1006 0x9364e3817482fb) (w 0x15264ba8255849e 0xa8c2cd87df058e 0xfbc209882f0bbe 0x1c2435c80670ef2)) (q (w 0x1e3c36987370f4a 0x5f60f2817d0eae 0xb1c4ba89b704a9 0x175c2cd87df0c4a) (w 0x3ec3f342558bbe 0xd5c2d4859f0a4e 0x1de41f78255082a 0x1e9435c806500ce))) (q (q (w 0x1d5c3c786d30e6e 0xeec1dc83b310a2 0x4cc41381e502fa 0x2234577406582ce) (w 0x1ad41768abc82fb 0x23c2b4c493092a 0x1a9c35683ef02fa 0x12442fd47e78d3a)) (q (w 0x6040d788038bc6 0x22340f081df02fe 0x22443f38069011e 0x209e0848af28fcf) (w 0x2be43ae8837835a 0x2236034808e90cb 0x22443f386bb10ca 0x21960d689fe8fcf)))) (q (q (q (w 0x2aea449c1b515e5 0xfbc2b448ad85da 0x15a6353869d0d5a 0x1f9c0f8808f111a) (w 0x1f9c0f8808f103a 0x207603486a48fcf 0x16b2457c8370bf1 0xf7c1f18493009a)) (q (w 0x129423c822b06e2 0xfbc20a835506ae 0x1d5c1d983b90ef2 0x177c2e783bb0f1e) (w 0x1f94457404d8c5a 0xeec35c888d1122 0x4cc0b380650fce 0xb0c282841280cb))) (q (q (w 0x164c2ea85ad89de 0x22be2aa85510f72 0x203c2c986130b59 0x82a2d6c57d1062) (w 0x15cc35e883309a2 0x2441478005052a 0x3b4023801f0402 0x31c4ba8b41046a)) (q (w 0x94c45785ad0c6a 0x190409982770c76 0xeec31f86550c6e 0x15ce41b85fc800b) (w 0x10741ba483395f2 0x19341768651041e 0xfbc24984950c9e 0x20de31b86410c8e))))))) (q (q (q (q (q (q (w 0x20ce41988c18c72 0x230444887e50ae5 0x15ce448813302ce 0x195432983bb000a) (w 0x2306138806580ca 0xa3a002c0050ca5 0x112421a48c38562 0x1ee440784f1082e)) (q (w 0x7a416385970b32 0x9240998adb011e 0x6841588b5c886b 0x236644688cb83e2) (w 0x4aa21ac3bb0869 0x1ae2474caf30372 0x24be0b3843511b2 0x1a924a3c2b111d1))) (q (q (w 0x23040b3892f11b2 0x232c31c492f80ca 0x59c4a38107106e 0x24bc32a86530776) (w 0x4cc03280e11182 0x104c08982c280cb 0x14bc407859312ea 0x22aa089c57d1062)) (q (w 0x164c49c463983de 0x15542a883550f72 0x1dea460c131127a 0x94c06388c101ea) (w 0x24be385869b0d76 0x19249cc8570ef1 0xcf43e846398c72 0x1f7c42b872a867b)))) (q (q (q (w 0xeec1ff84130bbe 0x1ce439b86850dea 0xd944cd49498d4a 0x7942eb862512b7) (w 0xffc15289070826 0x4124b3c3bb0d02 0x2d02082c5210a8e 0x259c12985ad03ae)) (q (w 0x94c2b245218776 0xeec29086a10cf6 0x122290c3bb125e 0x27443ef897501de) (w 0x1594209824b0bbe 0x14322a3c3ff120e 0x92c4e885a70676 0x17541628415125a))) (q (q (w 0x154c2a886250b26 0x151c1dc83b31272 0x1c2435c83ff054a 0x1e3c36987a50d32) (w 0x18e404785210eae 0x1940ad81331292 0x24be0d689ea8c73 0xa2c0ef45f78bee)) (q (w 0x3b409880b30486 0x1f7c541817d12cf 0x241c20981e50bbe 0x1f9444885f707fe) (w 0x5f4497875c82fb 0x5f63f288910776 0x17e22fbc0b3137d 0x22443f2817d125e))))) (q (q (q (q (w 0x25a61078a7482fb 0x1a524c3c58d0d2e 0x6a4257850708b2 0x8041078697016e) (w 0x261c14a8291051e 0x17542eb86010c4a 0x1a5a4c3c8990826 0x90c107868d14ba)) (q (w 0x177c3ef81310166 0xeec07688990826 0x261e1dd867b130e 0x12040d4851f08e9) (w 0x263e53a820f0f36 0x1e343a9852513a1 0x304121820f0da2 0x4c4035806d0166))) (q (q (w 0x124c4c780ed0ad2 0x175c3ef86250b1a 0x104c0f2825b0bbe 0xffc15289070aca) (w 0xeec0be808f130e 0x263e1b58b5e930f 0x265e0e181bb0521 0x6cc148832f1135)) (q (w 0x6a42108a549337 0x1d740658245030a 0x25a4249879f1336 0x261c0be808f1122) (w 0x1dec52e87a29343 0x4c40598243041e 0x274e20985df0fbe 0x1aec4d080ed1132)))) (q (q (q (w 0x1e724c3c3bb130e 0x61459549a18926 0x26824ecc0cb048a 0x22444ec85f91336) (w 0x56c4c3817d011e 0x11842a949a18266 0x90c05981310ef2 0x1e724ecc0ed041e)) (q (w 0x74416249f38922 0x27142e789f58b36 0x27643d0877906e2 0x1ae41ff82a51342) (w 0x23c4c387a50d32 0x5f60ad813302fa 0x11640cb842f02e1 0x13bc25784eb054e))) (q (q (w 0x1cd4263858d11ae 0x1b0c3978201041e 0x175c31285d50c02 0xffc20985d90f72) (w 0x90c2fb8a7482e3 0x104c2ef87df02e2 0x1ce434283ff0776 0x5f435281718e6e)) (q (w 0x1940ad81330c72 0xa440dd87ba854f 0x1af43e2829506aa 0x29d41078697016e) (w 0x12c234442f8aca 0x1a5429284190336 0x5d41078a6715ea 0x140c0ca80b71692)))))) (q (q (q (w 0x269c27884ef052a 0x17bc3dc82c3058e 0x177c2ea85d90b36 0x19f434886870492) (w 0x2de44c84128097 0x4c406280c10096 0x19ec138842f01da 0xeec1248565115e)) (q (w 0xdac4e2872a8097 0x1314263873516be 0x176440c87b909de 0x25241ff84130baa) (w 0x92402586a50d0a 0x80453a404b8776 0x116611a80ed085f 0x23c234c4930f3d))) (w 0xa44257c1a10352 0x166c1618503852a 0x149639c80b70bbe 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,41875712380232054693728072333961912336),(14,20771215915279992755492794126762762269),(17,12483739734),(24,14564114486),(34,480499473145944359174848778923432426545168),(36,14942159963120948469778),(37,343045835818860992957530180274852662534176),(38,71783342245759839090456752598058008593),(40,133606435250206),(42,914334090999971996),(43,11745411217),(45,837757502158413910),(50,41875712449558208235451331702833291351),(55,931027628072683564197621268505),(57,13024194045784655093786),(71,1425454),(74,14020088509751603503195),(76,1139547611231649980),(81,116010960470195),(82,6567734527056520831059),(83,1703885830509216127492984450138118),(88,116560246309013),(91,12987642820766038949920),(95,117570471175457090184601610),(97,9187573052624927637678),(102,12215058583),(103,4464548965583463874585),(114,65288783485255803557019783),(124,11812348009),(130,1825580289944514897476308764278790),(136,127008761110663),(137,51675705947773902220299130318660821021),(147,623985859804967667872587481233),(150,8117414157133615882380),(158,79167052046361),(182,1342130966160039946),(184,2810231487028109251840368551113271888444653599),(186,1819509228529057826),(189,14351810109017361276934),(190,343045835717441516694757799620873225429057),(206,1393959929387813417891734286796725465397977120),(207,1621353597059530792),(209,8523418194081480040614),(213,111612913737874),(216,12886425686),(236,576916632556178036795283791910),(238,8597223194668955984042),(259,15570960559),(260,127558852329607),(261,11289920815357093109778),(265,1094478076094660755),(266,1049465722005749962),(275,14020088496554242416693),(277,517249969341432039186687935647780430217282),(280,13023919262985399754778),(294,2028466285401511646792482818318342),(298,264157379021342216462800895761574168494240968395186182),(300,11806208973589042167833),(317,136905037242576),(331,9335115460773275992240),(334,127558852468871),(339,41875712449558208235554918892913303639),(352,1139544311153205436),(357,869298643676774561),(374,156547503123621811077211596800598703620128),(375,14794739153262386675778),(384,1468229558448218118),(387,8486439133692984574086),(388,1139540461117472944),(393,616563959642325039357987618847),(395,1094503917571219657),(396,136355079839911),(397,106115489988641),(398,15839338672),(403,136904701657289),(404,1486246156249423882),(408,128656552321162),(414,2028448958775171461889928538112013),(416,767595971453391901467280293926),(418,4464634531228745654297),(420,995414828620726448),(436,76473265994266265376759953),(439,139101241573552),(442,133605830836370),(443,1396207697397170198),(444,12470512453668838203410),(445,133606435250378),(446,15705358422),(448,79170608947231),(451,63145348290970494991996903881989120026),(452,6368958896100940945220406138454056),(453,212523165492200682788326650029407069528578917757329434),(459,133605831123122),(460,8560117965864955469854),(474,2454419176951518759556780883509282),(479,76473745663655377353769117),(483,139101241475229),(484,1121493073970118742),(485,309514329630138465305336471574),(487,8966176092741082423470),(490,1589821252104241226),(492,12987070831177367224400),(496,34760233285634986286137366),(505,139104931725359),(507,123315045737123898500644930),(517,16913244316),(518,134156727894237),(520,29319845736440270149992480),(525,1621353595046060072),(527,1666466560019677234),(528,16242229475),(529,16242262243),(530,15705358563),(535,12550619187),(538,463045493452285980033143021585),(541,139103993200816),(543,27506309415048039130251290),(545,9298276039463637147826),(549,13724936101522781667380),(551,15704178735),(552,1121523314298642585),(554,1117022465396703432),(556,11437823529620257071126),(558,11812470929),(559,69293514628534381390676508779802746962),(560,1032515441575152628765896966170),(562,106114617417881),(563,11806461178467179749408),(564,138554169589807),(567,106114683740217),(573,200118431989836),(577,139104060145757),(587,213862125977646),(589,15570837649),(590,15570698415),(599,138551015858300),(604,15772287169),(605,511805285337479959051515661745160391819330),(609,12765583798204147130397),(612,13872496542212319518776),(613,100065759379479),(614,15772434634),(617,13724918087124272185396),(618,106113610784913),(623,8458542304514273450104985848602655),(624,1139547061408850107),(626,16979984414),(641,1135009920770342973),(647,136355885326525),(653,103367400738063698075312153),(654,14351864145614343323654),(655,15839355056),(656,41874373652053834883035719709359464480),(657,1747451634491129890),(658,41874576552905479599044188009719595040),(659,15089733908562725388294),(660,1842027226665910306),(661,3449143),(662,3481959),(663,3514655),(664,3547451),(665,96718677547955175890878481),(666,139104530292967),(667,19948973277228446670471174),(670,3350805),(672,3449113),(673,3514649),(674,3547417),(675,11419096710951787217634185689855802423732439605277),(676,26125456928427054446523688106843030380073000886278),(677,3416349),(678,138551351525462),(679,6715317470896962609180),(680,3383583),(683,1116998272918749241),(684,11437373169657520209951),(685,31738066351074601230204962),(686,1787984031137464354),(687,1805998429646946338),(688,14499591248083033849922),(689,16980345020),(690,37782510927659966457446429),(691,14352026281799475060742),(692,37782510927672060481372190),(693,16980344989),(694,14564352146),(695,2711851),(696,3186995),(697,2141126100845352666231572266573750998072483856),(698,2312358120432819174024336059219974),(699,16979828829),(700,129758144315567),(701,29319845686869884500394006),(703,3547447),(704,1409681662438342690),(705,3383611),(706,3416379),(708,702614870398582801),(710,14020088512500852293692),(711,1427696060947824674),(712,124804368777350),(717,3547457),(718,15772238001),(719,2028466291749516060052333485178886),(720,9335174031210683621558),(721,14647165200672710262850),(722,117570471080879847869915142),(723,14942313105852063088706),(724,15052993570294320398402),(726,770036487831918451533405421600),(727,1121502422637977753),(730,3318097),(732,1121512869408030896),(734,284755528881373903497283764246),(736,3514711),(738,1121512868468359313),(739,63475320946320323218677814),(740,2842911),(742,3514715),(745,80273610948675),(749,15839133801),(750,80273610948709),(752,80273610948638),(753,1035908187906162790),(754,53332085841953),(755,139102986404011),(756,126453501706287),(757,13651113095330674655303),(760,571996609764109550677930729494),(761,32947139744644019104579618),(764,1116972981198831736),(765,1053922586415644778),(766,657604719695413264),(767,136355281420463),(768,3383667),(769,3416435),(770,3449203),(776,3579060201952221806617),(779,101167352135815),(780,1135043453593067613),(783,34760011924705551143452694),(784,15503646895),(786,3416445),(787,11806208973589243494429),(788,1697892797673570336),(791,1058462474289348802),(801,121509995192496),(814,12618090910408166268950),(831,12618090910408166268998),(836,10201538649),(862,309521584070535900715876286496),(875,8357145076113027251948350610014240),(876,73449401725068866288173190),(881,27808651550416138681237526),(883,136904701542594),(884,8966135548799832473746),(885,65288783413194361027068039),(887,3732416480631746550397719739105311),(904,837749804301860922),(932,1896081970556502072),(942,1134987379708313724),(979,121510599205058),(980,1035907085977903135),(981,2629919),(982,1445673074652561430),(983,12282355847),(984,10551947470165694996502),(985,86447346525242053827764246),(986,1950094376537817120),(987,102816283074587),(988,3449209),(989,71334297747781722267123744),(990,36574286156377732283760672),(991,1094503917638443206),(992,1139516820946133145),(993,36573843403009611417452576),(994,36574286124865180886564896),(995,2892063),(996,3088695),(997,1121531013229125840),(998,8194885798074113179570465707147296),(999,102816082608267),(1000,247613398103517356856889901090),(1001,129758144315587),(1002,15839617219),(1003,100615380738099),(1004,103366643802266),(1005,1589837196700614712),(1006,309521584070549424160954171448),(1007,3547423),(1008,129205167055014),(1009,1094477526070378553),(1010,828762948495417479),(1011,343035700293123944161880098426462161600529),(1012,86441553801713007995387935),(1013,708131022280062442320593084447),(1014,1058439924568932382),(1015,792338148881764406515131146272),(1016,9664208929),(1017,8965991420966902775942),(1018,96718529974000387191210001),(1019,11437526296992653131814),(1020,1040432681274695830),(1021,1433770),(1022,1925295),(1023,16980541611),(1024,37781330205425513064038426),(1025,1053968766440915078),(1026,139103993397456),(1027,139103993348298),(1028,37783211944479808718872593),(1029,1139513522008596634),(1030,3894532165484527174506436148592657),(1031,3514721),(1032,2892097),(1033,1445708812874547232),(1034,616563959642325039907743432736),(1035,873801142584434822),(1036,3383643),(1037,8523413684433464967302),(1038,105557411618833),(1039,2580767),(1040,80273610948698),(1041,707150362641645626),(1042,37783211917454912755327005),(1043,102815746990219),(1044,864771402066083904),(1045,80273610948704),(1046,13651113095329869389874),(1047,29319845722916825407553568),(1048,3383607),(1049,2085368792001399997786784777805659796186333200),(1050,2629943),(1051,254561619508853917268165880032996651958288),(1052,2810167),(1053,1292563883072208918),(1054,3449175),(1055,2810143),(1056,26599578080260235488083990),(1057,3383639),(1058,3088727),(1059,1292563883072307222),(1060,819735405792378934),(1061,11812593803),(1062,106115489980576),(1063,1116998272918667321),(1064,136351656386614),(1065,2892119),(1066,14315123807345938333762),(1067,86441553801710807428620317),(1068,846779546699489455),(1069,1139547611231617208),(1070,103366643826827),(1071,6899852479376994861102),(1072,941305103041044527),(1073,106115490054319),(1074,846779546028187787),(1075,1094504467595583658),(1076,127005875372207),(1077,3416411),(1078,2842967),(1079,1094503917571162290),(1080,1135044010932404326),(1081,12765664863547799822362),(1082,1139547611231748312),(1083,136904834859094),(1084,12953551008),(1085,16980123808),(1086,127005875364010),(1087,1035891143059628115),(1088,1134992872366907451),(1089,8486340029205837258813),(1090,8929061886975671803965),(1091,6457108103609828458526),(1092,15503745190),(1093,85768349671451),(1094,11677196305),(1095,136355281420464),(1096,842274297670213779),(1097,102816216752282),(1098,284754017687187864519253942298),(1099,15704899680),(1100,16912711773),(1101,15772238013),(1102,11806208971939372072977),(1103,11745411121),(1104,95663954321425),(1105,842267145005162513),(1106,3039547),(1107,37783211921949166198521888),(1108,136349643120727),(1109,12550799535),(1110,21468381178664740097135174569581210960743912177694),(1112,19647258443769736931311642),(1113,2028448957264014187361744988487686),(1114,247607957051741242705001398278),(1115,13872496542762679066649),(1116,1135043453391888414),(1117,102816283836477),(1118,138554908754137),(1119,9150639008432972570679),(1120,2454411749008239845541545320333334),(1121,102816283861146),(1122,4464580488031405129753),(1123,1433766),(1124,1116976274834137143),(1125,842274847426207901),(1126,6863008486290155315225),(1127,869298094524391520),(1128,14228791490),(1129,11585073224686030372890),(1130,3121467),(1132,6899915550114286133265),(1133,139103993348266),(1134,129205167063215),(1135,139102985822269),(1136,18136064262251954405949466),(1137,139104597401820),(1138,864757652734271518),(1139,1116999922856960055),(1140,8117414171977022914708),(1141,79171280035871),(1142,9664462895),(1143,139100838338653),(1144,102816284008618),(1145,1548463),(1146,11585073225236054728730),(1147,129757875929289),(1148,57128644878783260614418486),(1149,309514329630174497402702397472),(1150,1693481561116835896),(1151,1396207697464320022),(1152,9150449786876590481433),(1153,1540340479873966102),(1154,121510599155912),(1155,4612122915974116933661),(1156,9298280542513307254996),(1157,13872496542762007986201),(1158,684627416971264024),(1159,1094477526070509718),(1160,1094477526070542490),(1161,106115422830746),(1162,111829918476942290041921591),(1163,819734300642893855),(1164,819750799357165599),(1165,1292586425544015904),(1166,29319845722898681519357974),(1167,10551929440923711389721),(1168,11585118260681431556122),(1169,1094498968359362743),(1170,27808651491856696322809878),(1171,1099011915513651410),(1172,1292566082363932698),(1173,16980541660),(1174,11806479192865420607517),(1175,102816082436235),(1176,136904701509808),(1177,29319698144468883111936022),(1178,869298094524833945),(1179,13960085609),(1180,708176660299664045347721961501),(1181,931027631282565655659077173273),(1182,29319698112917294823981078),(1183,10551803340134145040406),(1184,1121529913381945557),(1185,12765709902292852490266),(1186,29319845736440270149648410),(1187,990894732896059540),(1189,1099011914909311159),(1190,106115221422225),(1191,1544765462205054998),(1192,9150404751430072582169),(1193,1396214294534086678),(1194,16926990841650492131721238),(1195,26599578080272879938953242),(1196,16712040649),(1197,14020318209276658810940),(1198,1121530463540412625),(1199,134156727894228),(1200,1900719),(1201,106114617491601),(1202,1121530462130856089),(1203,5801232191836410476805397959409695),(1204,133603213631642),(1205,1950088878576943126),(1206,109413756493959),(1207,1035929081647349934),(1208,1562802403186180128),(1209,20106601840634950078114440799060049926),(1210,10551929453568162258970),(1211,14020088505352482938909),(1212,2515308503280075497729613917339700),(1213,10588976081698453446681),(1214,127008761045127),(1215,136905574113496),(1216,1139547611231781084),(1217,10551947485558790660121),(1218,1711502556964552764),(1219,23021416334928125171809851287303687135701028577312),(1220,138555110088899),(1221,2312442302471295245170064052396050),(1222,1139539913106530491),(1223,1099011912292032595),(1224,75264598447103409489559705),(1225,9150454358654328373400),(1226,1950094376806318112),(1227,15906332826),(1228,1292583676697788442),(1229,129205166882955),(1230,940939013525403965817992208413),(1231,1292568831210225696),(1233,1139544860908806301),(1234,12618009843415447429145),(1235,11806479223652350337056),(1236,13318999627365622546498),(1237,12617969311018800898073),(1238,849303339624973870246088081440),(1239,32947139744648418761965634),(1240,15772434637),(1241,7626953570371634206016490371997718),(1242,86748101947868244244430873),(1243,114859759342597481028821024),(1244,106115422879904),(1245,12953542816),(1246,13960192176),(1247,1288114707726852118),(1248,15772483760),(1249,136903694680181),(1250,12765709898993713274909),(1251,122407096840658888262115334),(1252,12953542840),(1253,139103993299101),(1254,29319808829428677921341469),(1255,15839396029),(1256,122105197422654854925770786),(1257,2810148456801271268853154027532434338948046874),(1258,113652309244507546731610184),(1259,1139532215182966941),(1261,29319808829438021958082586),(1262,136904701657254),(1263,11806461196059701379097),(1264,1049465722005487791),(1265,133605831155925),(1266,15839396015),(1267,1558361479949549659),(1268,106115489857681),(1269,11745443985),(1270,1058449279075868826),(1271,1094504467595583690),(1272,931043344219167655751412547668),(1273,136355146301543),(1274,1950094376806244384),(1276,29319845722916825407619104),(1277,1094503917571219669),(1278,139102986543292),(1280,1058449279075721355),(1281,136905037054153),(1282,129205234262170),(1283,129205569806490),(1284,139104597409979),(1285,121509726724252),(1286,1094477526137757831),(1288,1121502422705299632),(1289,1044962122311057582),(1290,139104597278925),(1291,136905573728345),(1292,93696068076206599713513494),(1294,12617969311018801094687),(1295,1121515617918664857),(1296,1121523865061171353),(1297,11806479192865622130720),(1298,11806479192865622065184),(1299,127008760971335),(1300,1089974476467519658),(1301,3579060207452397232153),(1302,842273746773524627),(1303,139103993200745),(1304,702630267789516861),(1305,16644243545),(1306,1860098252708995154),(1307,616563959642325039907743424544),(1308,1445708812606111776),(1309,10551785325185745502233),(1310,1094478076094898330),(1312,15772483792),(1313,16980541628),(1314,106115422945456),(1315,8966153550553824026798),(1316,12886081569),(1317,9335151509363047932098),(1320,12987070831177165439005),(1321,1121524411998199942),(1322,15772434602),(1323,15772434619),(1324,15839395985),(1325,15772287121),(1326,284755528881373903497283764250),(1327,1139547061408858300),(1329,1053925882802675799),(1330,297140974714950986839901093940),(1331,1135043461848514738),(1332,127006881923177),(1333,15975290227836303171606),(1334,36574286124867380446691360),(1335,102816082641050),(1336,16711999696),(1337,1139539912905294018),(1338,12550815898),(1339,32039522930116279035576326),(1340,1040422783455133831),(1341,130304678707370),(1342,1094503917571063974),(1343,1139543759182545066),(1344,139104865796271),(1345,12550791322),(1346,1134992874514653275),(1347,837755298839748666),(1349,138548934877277),(1350,9298248963432396005392),(1351,1139547611231781052),(1352,1058470170803527855),(1353,127005405601927),(1354,9335115465721481019580),(1355,1139525618113200299),(1356,100616522227742),(1357,100616521998366),(1358,15772434607),(1360,134705611301043),(1361,136905037242544),(1362,12685017263),(1363,16980254750),(1364,15704317982),(1366,139104597401788),(1367,15703859230),(1368,136904834859038),(1369,68725987057694),(1370,1089954680358510679),(1371,1089973376754573478),(1372,15772025007),(1373,129208119345182),(1375,1932097572630626336),(1376,11812593703),(1377,8929260061856313491623),(1378,9150648010689123573927),(1379,1117022462242324655),(1380,106114684674208),(1381,936845490255011985),(1383,106115221422237),(1384,1540294300922478614),(1385,1540364119910842390),(1386,1134973634403524694),(1387,1135040155125456982),(1388,129205569806511),(1389,1532079),(1390,85772310077578),(1391,128103306305670),(1392,114909770907800),(1393,846779546229465235),(1394,139104865894588),(1395,130304745889970),(1396,106115422945455),(1397,9150404784419448447030),(1398,123615100178952994481725446),(1400,126039704146252481790967868),(1401,102815746990234),(1402,1094478076094898346),(1403,102816149790886),(1405,102816283967549),(1406,103367622207080622914215958),(1407,65288783485251954930679943),(1408,9298262511619103187123),(1409,1040432681274720431),(1410,68725718106141),(1411,127001244287006),(1412,9298280544163245916344),(1413,11437499272096421175318),(1414,1121523315976356014),(1415,15705358383),(1416,15705358510),(1417,85765866643483),(1418,12953551032),(1419,16980123832),(1420,1139547611231748280),(1421,126456320319546),(1422,16980582593),(1423,100065758928919),(1424,15435743279),(1425,126454038126616),(1426,15435776047),(1427,133056342933551),(1428,1121526065292247087),(1429,136354877866031),(1430,85768014356507),(1431,6862891406993494630427),(1432,102264782405655),(1433,102264245534767),(1434,128652524994607),(1435,15704653871),(1437,15570698385),(1438,13087752347),(1439,11806780977473848311855),(1440,11437373169657520111647),(1442,1058448729051619463),(1443,139103993348283),(1444,1094503914685292727),(1445,11806208974138932191257),(1446,3914970574575776663767414210813974),(1447,710595718614070529746301829142),(1448,15435825199),(1449,5940558740995055149087),(1450,1053948428294750304),(1451,136901546647641),(1452,7708187234437712904646561622360096),(1453,869298093920878737),(1455,1099011913835569335),(1456,130306087846033),(1457,11812552750),(1458,9664380975),(1459,123617277192009961460531234),(1460,6899789433930282745942),(1463,20771337617174625256993328191460687903),(1465,11745443889),(1467,136905574113464),(1468,136904701247659),(1469,15772262570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2074840,get4 s2074840 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2074840 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5d402488ab0de1 0x13c415081e5032a 0x166c3dc82c3058e 0x1e443ad85df0bb2) (w 0x230406080b70daa 0x1a6c35d852501da 0x9241dd804b0e72 0x143423c8a588097)) (q (w 0x1894407841506aa 0xa94150c5950b32 0x1e9434c892d07fe 0xa9c124804b0e6e) (w 0x196099806502b6 0x269c0f5824d0edd 0x14bc2c98975058e 0x8d42be883100ce))) (q (q (w 0x31c3a186cb0efa 0x804461424d8d5e 0x9363c28787049a 0xb1c0bb889f011d) (w 0x14ac2c98b410fea 0x3b44ba85550aa2 0x1e1437f8557049a 0x1dba126c72d0d5e)) (q (w 0xa9e30084b106e2 0x1a404787e510bd 0x2b1a292c2950522 0xb1423c808f03ca) (w 0x164c3968509167e 0x80415385250c46 0x83c3c184c7041a 0x1e1432486af1186)))) (q (q (q (w 0x17be07089468a4b 0x188c284833f0769 0x149219fc593134e 0x22821dac1330bde) (w 0x232c45045ef8fca 0x424083882b0bde 0x4cc357824d076a 0x59c03286490f0e)) (q (w 0x20c422c8974876b 0x31c49685930aa2 0x1a3c35786ff0aae 0x13aa22cc7870e5a) (w 0x79423c833f0bb6 0xb14285850904be 0x164c3098623125a 0x83c3c184c7054e))) (q (q (w 0x1df453a82a78402 0x1a3c15287430d96 0x1e0a19fc7870e5a 0x22643b7858d08c2) (w 0x2cc09885530c4a 0xa9c07687870486 0xa943a186cb0efa 0x29a153c7870d1e)) (q (w 0x45426884cf0086 0x152c15288a7022e 0x34c44c892d0b2a 0x1e1c07687430d96) (w 0x4c406280c10d1e 0x92449685930aa2 0x116419f80ed054e 0xed40ad868f0d5e))))) (q (q (q (q (w 0x19439687850f0e 0x18945ac40438266 0x1962a885d50aa6 0x29e16b82db075d) (w 0x5dc0e681e1011d 0x2442ba41cd83ca 0x1a4323409182de 0x2c3a19fc08f054f)) (q (w 0x138c25b83b5961a 0x4ac07180ad09fa 0x6840d481b9011e 0x134646182b10522) (w 0x164c421890306a5 0x134402144e3858a 0x14260d0891889a3 0x15d60f281e916c5))) (q (q (w 0x104c20b835907ed 0x6a4594808e8bdf 0xa340d081bb036a 0x73c0ed808e8bef) (w 0x141a31cc17703ca 0xfdc2d484150676 0x134c1fbc3b90766 0x14a430785ef0766)) (q (w 0x1f42269c6470ee2 0xecc53285070852 0x104c20a83330772 0x92c26983ef1286) (w 0x8d4254816b031e 0x17dc10082190472 0x1894435810709ce 0x15442ea852b0aa6)))) (q (q (q (w 0x25d42aa883d014e 0xb1a269c0c701da 0x17ba0f5c24f03d6 0x1b240f5852907ee) (w 0x26ba2f7c6470ee2 0xecc21485f788b6 0x105428383330772 0x17bc1f789430826)) (q (w 0x4cc26945ef898a 0x17da269c11b02b6 0x250c1f1850706da 0xd5c1ac886b0c4a) (w 0xfbc098857b0aa6 0xa40f189188c1f 0x142414640298516 0x183c05980e70052))) (q (q (w 0x1bf401884fd098a 0x1c0437b863b1092 0x41c08c811b09a6 0x4cc26880ed0212) (w 0x23a014c04302b6 0x1acc3fd84d1892a 0x81c04744d3889a 0xe6426c856911a2)) (q (w 0x81e35484d309f6 0x6840d48aaf011d 0xa34103821889a7 0x4cc083811b09a6) (w 0x1bc6249808e840f 0xac43e8c4d30521 0xa60148043040e 0x81e063884712e9)))))) (q (q (q (q (q (w 0x211e1f183a70825 0x154440c880f0262 0x15d416385930b32 0x81c31d86fd07de) (w 0x212607682010516 0x6a404784930e09 0x68404748af8342 0x164c5a082c7039e)) (q (w 0x25d42aa85510a56 0x3b4424828d115e 0x21264a381330236 0x206440788470469) (w 0xb1c2c985991062 0x134c14685750402 0xac407686ad07de 0x1a8415888e9108f))) (q (q (w 0x92407088490c6a 0xa60ad81330052 0xb14070c58f0551 0xa2c10385750496) (w 0x1b543c882770402 0x25d42a8859303d6 0xa320f5c70b01da 0x4cc08d81eb095e)) (q (w 0x1aec0ad8655021e 0x8e431c82c483d7 0x15542a8852b0b26 0x7ac2578af28553) (w 0x1f9419f40298052 0x183a0f5c8911042 0xee41ab878d14ca 0xb641b68371074e)))) (q (q (q (w 0x250c1f18413082a 0x19443585d50546 0xfbc27385530aa2 0x23c0f88966867f) (w 0xcfc0f5457580d2 0x15d410780ed04d6 0x1bac12241eb84d6 0x17f42b980cb0762)) (q (w 0x9ac448813303d6 0x1774262860e83d7 0x13f42fe88230ba6 0x90c05980df0196) (w 0x3b4084811903d6 0x22440ad813304ee 0x38c4a3411984d6 0x251a071c26b09fa))) (q (q (w 0x38e0718b01015a 0x10c08c81eb9186 0x2a6412241198052 0x224408485e10196) (w 0xa4135811903d6 0x12543cc41198086 0x9140478185067f 0x4243ae80cb0fca)) (q (w 0x4640f5826b1122 0x2c2014c0430052 0x46627e80e709b2 0x42a0f5c48708e9) (w 0x1dc2dc4487813e 0x13f408c84d900f2 0x1f7c4ba4077801e 0xec420985df0062))))) (q (q (q (q (w 0x226410c813300ee 0x27c243800701a2 0x10c014816701da 0x130426c85c480ef) (w 0x20945ab894480f3 0x1a0438386fd06e2 0x13f208cc06512ea 0x3c03c856d096a)) (q (w 0x3b408c810b06ea 0x440508078890f 0x3b444c8119090e 0x1e61468295037a) (w 0x136400881b50b89 0x225434644878982 0x46415286810d2e 0x226408580a1090e))) (q (q (w 0x1dc03c805301da 0xa40b380430266 0x15842d8835a80ef 0x1e443ad83e50666) (w 0x8940c8833c80f3 0x45416282c3022e 0x3b403c4117852a 0xee41d9877b00e2)) (q (w 0x31c44c857b0826 0x15442ea855310d6 0x466076870b12ea 0xa34112c1bd0b89) (w 0x4cc03b8118867b 0x271203bc02902ce 0x154440c8131074e 0x1bf42b2892d0b26)))) (q (q (q (w 0x116c2f941198d02 0x29c33e822b031a 0xee44a183331682 0x104c348868d0546) (w 0x175449682c70586 0x1894295883d0b26 0x154c2aa855110d6 0x46406389750af6)) (q (w 0x21cc34644879132 0x15444358593125a 0x46424389750aa6 0x3b427381199132) (w 0x5e45518798890f 0xa340d081bb011e 0xb1c16181e5052a 0x80429585931682))) (q (q (w 0x25d410385550aa2 0x1dc12484870e16 0xa407680430266 0x1ad43f689ea80ef) (w 0x1acc24a8491011e 0x9dc58282a5102a 0x12d635d84878cf6 0x10c099816700ee)) (q (w 0x14a41fb40778052 0x154c31285070852 0x104c1d884fd098a 0x8e40b585510baa) (w 0x20f40538a750402 0x1554127824b0a56 0x31c27389750232 0x219c34a41199132))))))) (q (q (q (q (q (q (w 0x23c24a84930d26 0x5ae14881c311e6 0x6a40d086f10d29 0x148a0b5c16b0ac3) (w 0x1314453824f0496 0x1b41d8851d09fa 0x1cfc541808f0a8e 0x3bc07a87710d92)) (q (w 0x5ac078c2a501e2 0x1a4a0b5c1191132 0x2d9a2a3c495102a 0x8d428583f7049e) (w 0x18042bf880f0c46 0x10bc25886090c0e 0x16f41d884fd098a 0x19f434b868d06e2))) (q (q (w 0x31c07886870d22 0x3c644c811902d6 0x3c208cca83011d 0x10c01480770266) (w 0x18ac1d38abe81e3 0x13f4262850b104a 0x1bf407a81310062 0x1a041ff82a500ca)) (q (w 0xa4021813301e2 0x5ae2b0829081e3 0x164c49682c3052a 0x80406382351062) (w 0xa440de895a874f 0x24b42ca8625115e 0xe9c34083ff054a 0x59c078824914ea)))) (q (q (q (w 0x3c603b80290266 0x13fc26283b11011 0x205435943a789f6 0xa9408c83f7892a) (w 0xa402181330cf6 0x19ea217c0f100ee 0x3c4217856d87fe 0xee403c40f18052)) (q (w 0x4541f18413070a 0x15442a5886b0baa 0x3d442b857b0aa6 0x2a8a03cc0c70ef6) (w 0x1e208ac1c3037a 0x4cc0b380710a06 0x1c2c44c86bb0d36 0x1de014807701e2))) (q (q (w 0x172c27e8605083d 0xdc44a283e30762 0x1a34100869700f3 0xa54152828d15ea) (w 0x19f42a3853681e3 0x2bc42ca43858d0e 0x74448382c50762 0x3044f5808f070a)) (q (w 0x3c40328131018a 0x2264085804100a6 0x9ac448807101da 0x4cc0b3848701e3) (w 0xa54152816a870b 0x4c01b8afe82d7 0x13f458082f5074a 0x20ba20fc26b1122))))) (q (q (q (q (w 0x4cc20f83b103a2 0x266c40a8792883f 0x46424a8493083e 0x29d4099889902ce) (w 0x21c20b5c38502d6 0x23c1d884ff092a 0x42c1b8892f128a 0x83c3d180ed0ef6)) (q (w 0x1d721c2c26b1122 0x90c14680cb00a6 0x22641c2441f9122 0xdfc1dc8116870b) (w 0xcf444c84150826 0x3c2a585930baa 0x4c43ae85530aa2 0x107c05980cb0512))) (q (q (w 0x9ac44881330486 0x1a6c36a87910eb6 0x5ac35d816701da 0x5ac0998167070a) (w 0x1e607a8078822f 0xa26100869b0ef6 0x9ac09986bb1132 0x45c4b487a314ea)) (q (w 0x10c014807702d6 0x12942ce87328053 0xdc4115847908b6 0xc94199835506b2) (w 0xf942bd83e30826 0xfbc43586250baa 0x4c439585530aa2 0x1c9439784e701da)))) (q (q (q (w 0x45e0d0888c80ef 0x1bc4399433d8c7e 0x1dc19e829086ff 0xac437a80c70c7e) (w 0x1caa03bc6a50e72 0x56c03b433d87de 0xe160b380778266 0xee420fc5f70455)) (q (w 0x104c1b683710666 0x18942ea89c507ca 0x15ec2a9855110d6 0x1c9439780f510ae) (w 0x4cc39580c707fe 0x1a9439c868509ce 0xa402186f500ee 0x3b44cc857480ef))) (q (q (w 0x83c39a837101c6 0x251a071c26b0266 0x37406588290212 0x37613588910486) (w 0x37439c83ef01c5 0x10c0b386a50e56 0x376014863f00ee 0x83c39a80790e55)) (q (w 0x1a9413581330402 0x1ce40ad868507fe 0x14c57d806480f3 0x32c07688290262) (w 0x1e41218a750166 0x1a9413588910266 0x1ce40ad868507fe 0xa403b80dd00f3)))))) (q (q (q (q (q (w 0xdcc2d240298086 0x29f203bc52307c6 0x225c24a877f060a 0x20b43c140dd8dca) (w 0x1dc28281e301ba 0x180c295823902ee 0x92c154801510d6 0x1dbc2a98555049e)) (q (w 0xa2c09882071056 0x1df40768109020e 0x1abc06387430d96 0x14ac1bb40158402) (w 0x192454188a080ef 0x192409980150d5e 0x60c10440158dfe 0x1e04248877f089a))) (q (q (w 0xa34034808f035e 0x424083811b1056 0x59c00a86af1186 0x19243c3872d0086) (w 0x26145bb40158052 0x125412486250efe 0x222c42b82070aa6 0x1a3c3c388990ede)) (q (w 0x38e1b8878281bb 0x154c4358461138a 0x37442b82010237 0x1e1c44c876f1116) (w 0x116c3c040dd8d1e 0x18940d783e50a1a 0x215c2a982a910d6 0xa9444c876f1116)))) (q (q (q (w 0x23c06387870d1e 0x1e1c34782a501ba 0x46c42b42098266 0x1e1c44c876f1116) (w 0x824100811b8d1e 0x1e1c34782a50266 0x540ad86af0413 0xa439680430dfe)) (q (w 0x13145bb877e802b 0x1e0c1b884b1092a 0x93e3048201041e 0x1f94415885f104d) (w 0xa43578069011e 0x54021826b1122 0xa2e014864902ce 0x1dbc15289f5049d))) (q (q (w 0x1f94497882a849f 0x22443c3824f011e 0x2264285424f84d6 0x13f42a984c50c4a) (w 0x2cc06f80ed0262 0x4cc127824314ea 0x1a3c15286af04d6 0x93e3c3872d02b6)) (q (w 0x5402180290516 0x1f3c03b8554802b 0x3b404f810b0262 0xb2c14840298402) (w 0x10c14288628087 0x10e09980c70052 0x23a03bc26d15d1 0x9b44e4428590c6))))) (q (q (q (q (w 0xeec48d88568517 0x215c03486328553 0x1f7c0fd804c8597 0x1e942a885d50826) (w 0x175420983bb0ca6 0x226415382cb0aa2 0x104a026c08f1232 0xb243ec43778776)) (q (w 0x4cc06380290086 0x22bc0ef402982ba 0x4cc026802903da 0xa6145816102ba) (w 0x22aa021c3bb0ca5 0x15a434f404d83ea 0x1aec35c83bb009a 0xa6099828b0052))) (q (q (w 0xc940048011060d 0x250c085844d08a6 0xa3c14680ed00a6 0x21ac1368065052a) (w 0x288420a83550aa6 0x15442ea84130762 0x12541d88a2110e2 0xb2c2a885d50826)) (q (w 0x226448c808f054e 0x5740b0802900ee 0x113438140658266 0x39c191803a80ef) (w 0xe64004809b012e 0xa142b4810b0762 0xaac147828d00a6 0x4cc13680650d76)))) (q (q (q (w 0x196014816102ba 0xdac1b8886f0f41 0x1e5c3d28699138a 0x124c24a83bb0f3a) (w 0x154443585d50826 0x246415382cb0aa6 0xde204bc08f1132 0xa542c6850b099e)) (q (w 0x3bc576828f0b6e 0x25d41d5806701da 0x175c3ef88430c4a 0xeec20985df0baa) (w 0x1a3432386c90e7e 0x107a033c0c70ef2 0x27141ab894306e2 0x1e3c34c865301ea))) (q (q (w 0x104c1dd83b90766 0x20f42ea80a7082a 0x15542a8886b0c4a 0x1584149409b8aa6) (w 0x26c42b897501da 0x19e09980c700ce 0x65c22d83370be5 0x13ac283850b0446)) (q (w 0xdac4a185c709de 0x251440c86250f72 0x3d42ea85d70bb2 0x1a0438486fd0826) (w 0x19c38086bf10a2 0x1dea033c8990266 0x1e9434d870b0552 0x19e099889900ce)))))))) (q (q (q (q (q (q (q (w 0x19c15584d30519 0x5840ae802900ca 0x1a4574808e8053 0xeec07a8a5c80cb) (w 0x194c31986470ca2 0x26e07a891c80cf 0x5401482671391 0x29142ce88968053)) (q (w 0x21ac1f2832515d2 0x1dbc44588570aa6 0x1abc37f868f1132 0x3d4153811881df) (w 0x3bc124820701da 0x1bfc357868f0402 0xdac437877e81df 0xa545aa8b4d119e))) (q (q (w 0x46606387870236 0x46c1b882951699 0x1e0c3c380c70ede 0x3bc35786ff0232) (w 0x540ae81610052 0x6a444b41198266 0xa340cbc1a10237 0x4cc07781190592)) (q (w 0x54014816102ba 0x3bc133806481df 0x58401486490d5e 0x12dc5bb4015802a) (w 0xed421183b5161e 0xa440d081a9011e 0x540b38121023a 0x47408b82908053)))) (q (q (q (w 0x1960b380150242 0x1cd41dd85bd0e55 0x19400240ef8e6e 0x56c20540058052) (w 0x1600a80050053 0x196090811d0fa1 0x56c25a411782ce 0x1a9400a8133022e)) (q (w 0x23a08cc005022f 0x47431a880d0fde 0x177c33d859b02b6 0xeec12984130aca) (w 0x1a9435081190d72 0xfa409980050d76 0x4741474005802a 0xa1620581198242))) (q (q (w 0x1292002c015000a 0xb1c1aa81e50376 0x20c44078593082a 0x80406382350afa) (w 0x48408e82910a12 0xfa40998167070a 0xa40028249002a 0xa600a8285002a)) (q (w 0x9c2021c0690085 0x102a002c0050052 0x1600a800500ca 0x20ca014c3a11601) (w 0x6a4047846900d2 0x13f41d881b50342 0xa4106813304d6 0x484148815b000a))))) (q (q (q (q (w 0x1f9a032c015023a 0x17f42fc82718776 0x15ca145c7e510ca 0x56c00281330fce) (w 0xa2c04780430553 0x54002812102b6 0x9c43d240438266 0x1409980430caa)) (q (w 0x2364329404382b6 0x104c54687da84e3 0x4cc13883bb086a 0x92400a815b07d2) (w 0x834032820f0086 0x6a41bf4043800a 0x48414880430342 0x1e2021c015023a))) (q (q (w 0x1960b3800502d6 0x4cc03282890f45 0x14135820f07d2 0x5c2032c0150086) (w 0x59c002813302fa 0x24b203cc0650086 0x1a640b5c2a50542 0x92402587370f4a)) (q (w 0x59c1f4813300f2 0xa1403280150086 0x19608b8043802a 0xa9412482a90cf5) (w 0x18943dc858d09de 0xeec20985d70bb2 0x1adc03286b91172 0x141f48133041e)))) (q (q (q (w 0x5402186a50d76 0x102a002c015050a 0x54002804382ba 0xa444518648800b) (w 0x1abc090815b023a 0x1cb2032c015000a 0x19400286af0412 0x23c0bf885e80cb)) (q (w 0x47403482450522 0x59c32480df0242 0xa4135824f09fa 0x1abc03286ff041a) (w 0x1922014c015000a 0x4cc22c824d02b6 0x232c08d4065800a 0x56c08e82910a4a))) (q (q (w 0x19420581330242 0x5400287870052 0x540218015050a 0xe6c19083d6800b) (w 0x16f200ac4fd09f6 0x61c444402987de 0x254432f40438016 0x240433140659192)) (q (w 0xfbc3e140799192 0x177c0e887b4822f 0x2f432c411b8826 0x12045874121963e) (w 0x5f60e882c682e3 0x2c02104c1fd1261 0x11345bb84ff073a 0x1cac0148734849b)))))) (q (q (q (q (q (w 0x135c21183b4849f 0x23c138c7ff0352 0xa260348650850b 0x864145c4d71485) (w 0x27e0028287013e 0x18fa10cc2850521 0x27c10c428580d2 0x246a04fc0050566)) (q (w 0xa3210cc85707e2 0xa32143c1190bce 0x18ba138c08f04e2 0x9c2150c47105c2) (w 0x27e002809f0566 0x113421082a1161d 0x9c6047848b12b2 0x13fc27e84dd041e))) (q (q (w 0x125455842a184d6 0x145c08e88928553 0xad4138848b0946 0x1410782a107a2) (w 0xaa427f409f813e 0xad404f8286823b 0x15423a409f800a 0x129202ac1a9090a)) (q (w 0xd940fe82718916 0x27c0b38005050f 0x275c4fe82fc813f 0x23c0ad83808543) (w 0x125418987648593 0x1db434582a50ec2 0xfcc394875f0d56 0x27c355808f0592)))) (q (q (q (w 0x44c0ad868c813f 0x94c0638235054e 0x1de437e872b0776 0x1eea164c1330d5a) (w 0x11f44f78313869a 0x194c32783bb04a6 0x125424987a900d2 0x16f423e8482866f)) (q (w 0x194c328864f0776 0x31c249833700d2 0x23c0998919056a 0x104a1bcc08f050a) (w 0x1ee440784ef11de 0x1fd41c2c5970b32 0x1ae431a83bb04a6 0xad41bc86a50d42))) (q (q (w 0xb24002813302b6 0xde6047809f0402 0x215c16382530d31 0x15f4418852f0b26) (w 0x31c0e881d70472 0xc944f787a0876b 0x102e1f183e506e2 0x27ba20fc2010769)) (q (w 0x1c0c382834108fa 0x124c0eb8371064a 0x15fc1f183e5092a 0x104c2ea88190bbe) (w 0x1c2434083f101ea 0xd06100841f10a2 0x1bd420fc3bb0431 0xd061a087370d0a))))) (q (q (q (q (w 0xb1c27881e501f1 0x177c2ec859b0f72 0xeec12983f10826 0x1a9435086b90cf6) (w 0xb241bc81670682 0x1404f808f0266 0x11f43ba40f98402 0x11f43ce42c98926)) (q (w 0x193a217c49306f3 0x124c034843588fa 0xad452f808f08b3 0x124c23e873288d3) (w 0x124c23e86b48907 0xad452f8469090b 0x1dd2234c08f02b6 0x11d2243c49309c2))) (q (q (w 0x121c04744b1865e 0xfc41764487841e 0x1a543a786cf096b 0xeec23e84b78f36) (w 0xacc52f44d386f2 0x83c24a849309a6 0x140478133090e 0x1407c820f08d2)) (q (w 0xd943dd40f9813e 0xeec243c25308d3 0x1de437e872b0592 0x154c435840a89a7) (w 0x1e7449c83f101ea 0x1ae434c83790f2e 0xfc408d440b8e12 0xeec382869504a6)))) (q (q (q (w 0x140e249847d09f7 0x206a243c4870e05 0x27bc1ba83510012 0x12d43404505883a) (w 0x141435f86f70e0e 0x13ec3dd848704a6 0x124c20583bb0a06 0x102e0478365092a)) (q (w 0x31c1f8850501dd 0x1bd424187310e66 0x134c20586a50d0a 0x3be04784950926) (w 0x121e2cd81cd058d 0xeb427882ff14d1 0x1dcc24385c30c3a 0x44c5a0817702f2))) (q (q (w 0x1a3406383bb04a6 0x1ab43bc86fd0e56 0x5e61598ae68227 0x152243c1b30961) (w 0x116424244b18566 0x56c08c82b50a2e 0xfc404d4119811e 0x11661b28a588137)) (q (w 0x145c26283e914d9 0x7f421d44b58a26 0x1ad4281c36509f7 0x5e422c45058926) (w 0x1407c811902ce 0x2d040e782c681f3 0x154429585930233 0x56c34788570aaa))))))) (q (q (q (q (q (q (w 0x1bfc2ab80690c92 0x225a0bcc72d0266 0x2d4c047450988fa 0x149425888968a4b) (w 0x3e600280f90d5e 0x19140ad816b0d15 0x1ca4099884f00d2 0x252a0b5c76d07de)) (q (w 0x14962628ad7083a 0x149428589f50c59 0x124c3b287670a17 0x56c34582a5092a) (w 0xfbc0b580690c8a 0x1dac39481330eda 0x124c281876682d7 0x1aac0b58b650a4b))) (q (q (w 0x27c07c87610ebe 0xacc502409f811e 0x5ae159856281f3 0x7a432982530c75) (w 0x13fa29bc2c50586 0xfbc32345478762 0xe9405845618caa 0x158e55986ba8163)) (q (w 0xd9e25283670811 0x290c24581fd09ba 0x16a22b9c2b302d6 0xd9a1fcc3fd07f2) (w 0x290c245816b0742 0x83c221436783fa 0x18f45b7865487fb 0xa9c0ea86410c96)))) (q (q (q (w 0x23c221c49300d2 0x27c04788eb0aeb 0x19442c288d28b1f 0x1ec408085a10aa6) (w 0x31c31e864d0c9e 0x125448c806903aa 0x74c14145a58926 0x16c606382030472)) (q (w 0x6c404785a5054d 0x27c2c781330b4b 0x158c14d83f68b1f 0x2a9c13d45b78d76) (w 0x171e24a84850d66 0x1abc35185b78b6e 0x27c04781330b1e 0x1dec51b87728b1f))) (q (q (w 0x174e04784950e2a 0x1c6c2eec2a51029 0xb122f3c7230d06 0x16142c982810396) (w 0x2dba2f9c5530aa2 0x1c0437b870b03aa 0x220408085f312ea 0x125424985d30bce)) (q (w 0xa9406e45f7811e 0x17dc3c386ff0d1e 0x3760d8808f1132 0xd942fbc47d04f5) (w 0x183e38d871d0bf3 0xb243b9836504f5 0x1684442462f892a 0xa6444185b10d2a))))) (q (q (q (q (w 0x15542f985850a56 0x124c24a87e90aa6 0x17e438245a18202 0x18bc2d086398e06) (w 0x23c24a84930c1e 0x1aea06ec1b101ba 0xa641f883f70b8e 0x1abc356867b0d46)) (q (w 0x4cc2c7815b01ba 0x139206ec09f011e 0xeec40644e583ca 0x1bcc390863d0e46) (w 0x19543fa87a48b1f 0x15442c985f30536 0x31c15387b10202 0x1aec1dd85688b43))) (q (q (w 0x168448b460f8d72 0x23b40d8858f0c1e 0x1686034863c8b1f 0x46219bc3370f41) (w 0x4042d8833704a6 0x155429585530b0a 0xa9c3f485510b26 0xcde1aa87ba8233)) (q (w 0x1664242880f082e 0x18d41dd82530fea 0x1a8208cc1190d72 0x1dba08cc119122e) (w 0x2ccc08c86af02f2 0x37404781330b1e 0x1a0a0bcc09f0362 0x3ba348c721083e)))) (q (q (q (w 0x17cc44083b50402 0x44c34881010fd2 0xa645a740ef811e 0x1a3c3b7888b0fd2) (w 0x31c07785570e2e 0x7444e640ef811e 0x1bcc42886810dfa 0x6c404780ef0dfe)) (q (w 0xeec12989f881df 0x1ab414c83f10d23 0x1ae435786a10d46 0x3be0d880ef0cf6) (w 0x4cc06e817902b6 0x207404740dd813e 0x1cd20bcc0dd0c7e 0xec439887331322))) (q (q (w 0x86424a84930b62 0x155429585530b0a 0x1bd439580f312ea 0x86439545b18d4a) (w 0x1a142d887370776 0x5e40ad86a50dea 0x4cc06e872d0e1a 0x37604f81b1011e)) (q (w 0x13741a687d311a1 0x2ddc23e8179900a 0x124c38d871d089a 0x2ccc04745b1892a) (w 0x12542f3469f813e 0x1c5454385b10bcf 0x1a7c0ad826b0266 0x1a7e06e809f011e)))))) (q (q (q (q (q (w 0x10d45bb844d02f1 0x1a40bcc64d0c9e 0x125424985750dcb 0x257a375c26b011e) (w 0x135c1df83d105ca 0x27c37543bf90b6 0x74437746eb81ba 0x226444085d30f6b)) (q (w 0x17e434a45d3811e 0x18bc3da82991106 0x23c24a84930ba6 0x4cc375815b0bf3) (w 0x1a7c06e826b013e 0x1ed609985b68dd7 0x1ed23e1cb070d65 0x1a7e047869f0dd6))) (q (q (w 0x794430893116a1 0x4cc3c3829b0dde 0x9c2375c76f04d6 0xa6437781e510c2) (w 0x1bac475815b0d1e 0x9ac04781330ede 0x27c34f871701ba 0x241a138c69f0d5e)) (q (w 0x18f40ad868303a2 0x2a1a34fc3bb00d2 0x1c7c17683e91396 0x1a7c39186eb8a6a) (w 0x1254249871b0e3a 0x1c3c360808f0266 0x6c439083bb0e2a 0x267234fc271013e)))) (q (q (q (w 0x1a642c188190c4a 0x1e3c3bc87a5033a 0xeec2c985950eae 0x2204545882f058a) (w 0x110c0ad81d1033b 0xaf452f46ef8266 0x193c32685350f6b 0x124c24a8069086a)) (q (w 0x1bbc0b387d1811e 0x23c0d882710d3e 0xb2422c4167813e 0x1f6e1dd89cc8fa7) (w 0x221428b83e905d9 0x1a5429a83bb08fa 0x220c343867d0d32 0xa0233ec2950532))) (q (q (w 0xb142c9858303aa 0x12543e981010cfa 0x74433ec08f0926 0x1bbc099816702b6) (w 0x23c0d882710d3e 0x7544004167813e 0x23a34fc10103a2 0x1e1c284845911d6)) (q (w 0x59c38b876f0d3e 0x59e04f808f0266 0x10ae215842709d5 0xbb41f887b50cf5) (w 0x1acc35a80510d6e 0x1ab424a8493090a 0x1ae41dd86a70d3a 0x23c099860f08b3))))) (q (q (q (q (w 0x59c138809f0362 0x18cc3ed864684e3 0x9c435744eb8ca6 0x294c27f416782ce) (w 0x90c120861701be 0x7439c40df84d6 0xd942268201100a 0x124c398873301be)) (q (w 0xa140ad8685092a 0x1c94361872f0266 0x1c3439680dd011e 0x1ce206ec09f02ce) (w 0x1cd429a81d51242 0xdc439887330a62 0x251424a84930bbe 0x56c34283f10826))) (q (q (w 0x4cc3958101050a 0x1cdc1dd870d011e 0x1cb404f81b101ba 0x27e0b386a502ce) (w 0x5e45bb85ef0ca9 0x2d0416282490446 0x189429585930baa 0x154c2aa855110d6)) (q (w 0x1934320814712ea 0xb1410088ba81bb 0x154429585930472 0x158440a40df8aaa) (w 0x281414a82b50caa 0x193432780dd01da 0x1a40e881d70c8a 0x124c24a81471232)))) (q (q (q (w 0x113427f40dd811e 0x13fc1d8883682cf 0x19340bc844d0caa 0x21742c841798c8a) (w 0x9c61078a0d06ea 0x9ac448806902f1 0x23c24a849301ba 0x31c37e40dd828e)) (q (w 0x10d428b42858ebe 0x46c1f48561056a 0x18ec32983bb04a6 0x124c0a380690c8a) (w 0x17be46888f68a13 0x158417683fd0ca1 0x193431b86410c8e 0xff632983bb0c9e))) (q (q (w 0xbb444882710ca1 0x145c25a83e90492 0xeec1fe82b5086a 0x191c32086370ca6) (w 0x124c284888d0c8a 0x3740a3808f092a 0xdc44c8865081bb 0x124c1f1864d0c9e)) (q (w 0x154c1d8886b092a 0xb2c07a83f10432 0x2234323863b0c66 0xe0406e8147011e) (w 0x107c3194271811e 0x1a432282cb8ca6 0x23c13882a71232 0x5e2138c0dd028e))))))))) (q (q (q (q (q (q (q (q (w 0x9ac44884950926 0x19c3f182c682f3 0x18cc1f8814703a2 0x177c059859b0c8e) (w 0x194c1dd84130136 0x191c31983f102f2 0x51c047888d0c8a 0x17d206ec0dd04e2)) (q (w 0xcec23d835b0b6a 0x5e62a986250a0e 0x9c6283833b135d 0x8e430f82a30121) (w 0x15fc1808333058a 0x18b42d585a90b36 0x1b8a153c2710a4e 0xcee16b82d905b6))) (q (q (w 0xa9c316816f12d5 0x1e22153c33b04e2 0x25d407d82a7089a 0x13140bc8077018e) (w 0x105427f84fd10e2 0x104c1d983b90762 0x8243814179828e 0xb1c2c988311682)) (q (w 0x10541aa81790492 0x124c24a8071028e 0x75c0e8806b00da 0x10a42a44179811e) (w 0x8e4283833b02de 0x21c403b84c5018e 0x9240a384ff09fa 0xdc404840778446)))) (q (q (q (w 0x31c4ba823905b6 0x1dc1d88031143a 0x189416282c70446 0x166c3ef857f1086) (w 0x5e42ef85d50bae 0x1ac0368495028e 0xc604781d703a2 0xf940b783330b3d)) (q (w 0x14ac076823907c6 0x154c2aa80df10d6 0x37e1b28a4080ef 0x5e617282df0881) (w 0x2b2a104c8351681 0xf221fec36503fa 0x1dea1e4c49503fa 0x1a343b98a8b0bba))) (q (q (w 0x107e04784950c5e 0x8642bd83b900ed 0x1e2407a83f110ae 0x10d606381470d26) (w 0x10d41b28b6104f5 0x12540e881d7083e 0x23c035806d028e 0x18e4018441f813e)) (q (w 0x1bf404784950926 0x107c37e868107e2 0x27c06e83fd04ee 0xc606e808f0792) (w 0x94c3bd85ad1681 0x23c3bc84d30776 0x249c3d0441f828e 0xc04371861f06d6))))) (q (q (q (q (w 0x131442a85ab0666 0x3ec153851d0a4e 0x95420a807712ea 0x1e3c36987970f3a) (w 0x51c1dd83b90766 0x31c1f7833b04ee 0x1b4c3ef854880ef 0x94c12585df0f1e)) (q (w 0xcec03b811b0826 0x1b4063814707de 0x824163407780d6 0xad41b44209828e) (w 0x1e5c3ce87a508fa 0x1dc104825311ce 0x124c0e881d7083e 0x4c2125c08f092a))) (q (q (w 0x177c3ef8175138e 0x46c209825f04b6 0xda20bac14707de 0x10e15a847d0086) (w 0xa8c024859b0f99 0x104c41780c10bbe 0x10c38583ef02ea 0x124c0e887030e0a)) (q (w 0x1afc3808147092a 0x23c03686fd0dee 0x37412588510e12 0xccc42a40438062) (w 0x4bc05f83c51286 0x105411b8413061a 0xfbc4188819101e 0xb1c3b685930b32)))) (q (q (q (w 0x51c0e881d70a4a 0x1ac36387630e76 0x1bec3b5884f0ebe 0x37404780430093) (w 0x102c3d240438062 0x82403b820104a6 0x124c0e881d7076a 0x44c0a3808f092a)) (q (w 0x102a03bc147011e 0x1dc38485210682 0x1240a3808f0226 0x37404780310086) (w 0x287c1af807c8063 0xdc06580e900be 0x274a021c00b04d6 0x3b407888710a8e))) (q (q (w 0x1e4a024c26b028e 0xa3c148824d0352 0x13f44c2887080ef 0x16541d8862509fe) (w 0x1dc14a82c5105e 0x124c24a814703a2 0x9ac54580491516 0x23c1e48573092a)) (q (w 0x27c06e803107fa 0x1de0d382908093 0xdc065818514f1 0x3c60848b68817f) (w 0x121a125c9970949 0x42c3ce836516c2 0x42a126c891130e 0x296a085c0070012)))))) (q (q (q (q (q (w 0x12c3ce825586ca 0x124c0a3809f049a 0xa94285404b811e 0x1a2c3b687650ece) (w 0x51c545804b0ed6 0x374018804907fa 0x23c2498495013e 0x12415983668093)) (q (w 0x12604f80dd07fa 0x124c58780bf0bf5 0x108405f85908097 0x265c0d48472849b) (w 0x147a126c04b049a 0x1741488059037a 0x8341268997034e 0xc40478a75041e))) (q (q (w 0x12da018c04901ba 0x1263ce87750776 0xac414881b90245 0x1de158807680bb) (w 0x3761478a010fe5 0x43600380090219 0x7f4252893102e1 0x15d4047817186ca)) (q (w 0x164009424d8062 0x2b420382f30686 0x6d40de81230252 0x17c03e8081006e) (w 0x1c4434f875c80b3 0x1692151c1471042 0xc4047814702e2 0x114c27f4171849a)))) (q (q (q (w 0x3aa126ca1f05fa 0x93417c80ad0076 0x4b40d5403b943e 0xd0c18340eb8696) (w 0x16e413d81bd01d6 0xbec1ae8063091a 0x2cf4135803b05ee 0xe842034063821a)) (q (w 0x27c1fe806281d7 0x392031c1710062 0x287c126803b015a 0x2dec587403b84d6) (w 0x12342dc827b036a 0x23c01d82fb06ba 0x3c00882a28077 0x23c01d80e58016))) (q (q (w 0xd8c01c80848077 0x4a405681bd05fa 0x13f4075805f024a 0x8940934039943e) (w 0xbec1af80590156 0x23c072826b0072 0xc404f80630076 0x8fc074403982e2)) (q (w 0xbf4228832312de 0x287c27f84fd09ba 0x10144fe403b84d6 0x1a42fe4059857a) (w 0x18e005800f0022 0x1641df803b156d 0x18c01dc26b057a 0xb84266804a80b3))))) (q (q (q (q (w 0xec172800f0022 0xe40478059011e 0xe60b88031013e 0x174c54581470bcd) (w 0xee1358147011e 0x23c24a84930dc9 0x17e42d8404b84d6 0x9ac0258147011e)) (q (w 0xc401c81710076 0xeec129811a8073 0x1c8c38a872107de 0x1e9201dc1470de6) (w 0x107c129804b8d3e 0x1660a3808f0412 0x1bdc3858b6f0df9 0x75c0ea80590e02))) (q (q (w 0xec0e8808f0926 0x51c047858f011e 0x11f4234403b8362 0xeec12984930e3a) (w 0x51c59986f30e42 0x10bc1b4879680b3 0x5f424a825311ce 0x15442f98593052a)) (q (w 0x18e08081470fd2 0x134c03185030e09 0x6c402c81190926 0xee0a3808f0076) (w 0x44c48c80690595 0x6c40a3808f01de 0x3044b9403b8076 0x166c0ba89a7058e)))) (q (q (q (w 0x177c036806b03a2 0x1c841f783bb0826 0x1c3c38c87230e2a 0x1de202cc1470d82) (w 0x292025c1470096 0x3b410080ab0192 0x200413e88210756 0x75419785831086)) (q (w 0x289405f84e30b26 0x1dec3b987750536 0x18e2498495028e 0x16cc18583ed06b5) (w 0x17542ae83ad0826 0x154412d825f107a 0x1b543c888c10aaa 0x40434f87b1127a))) (q (q (w 0xeec038814700c6 0x754097880080c7 0x1e7a035c1470ef6 0x18c035869f14b6) (w 0xd942498147033a 0x16422181d10096 0xeec375404b811e 0x1c54390871b0e3a)) (q (w 0x13aa02cc6c10e1e 0xb1a031c67d00d2 0xff43e8406b870a 0x27c025805900c6) (w 0xec04784950926 0x51c01881b10072 0x2dda018c08f03a2 0x225a01cc44d1612))))))) (q (q (q (q (q (q (w 0x41c415403b84aa 0x3241ba404b8212 0xec47540598486 0x71a018c031011e) (w 0x18e02f81a90902 0x172036c0310d59 0x92433d83a5108e 0xe64152897f1212)) (q (w 0x18d42b483f70762 0x1a842b186bb1492 0x124c35a8051089a 0x27c04784950d66) (w 0x7f459d405d8062 0x1acc226805d00e3 0x176018808f092a 0xbfc3098a3506a5))) (q (q (w 0xdc426387dd09de 0x1ad41b280510d6e 0xeec24a84930d66 0x1ae430782530fe2) (w 0x1a8435d856300ba 0xc404786ab0d46 0x1254359405d80da 0x12141b486b280db)) (q (w 0x1fc433d86a9092a 0xeec129806b02a2 0x1ae35585c70d72 0x2160a881590c65) (w 0x1ae018806b011d 0x144c28a846d0819 0xc403586a0814b 0x28042f0406b80ba)))) (q (q (q (w 0x241c3f8867b0086 0x1aac08e83b10ad2 0x2abc35d826b1122 0x15a412a87f08087) (w 0x1aac35c83bb0d76 0x1782021c043155e 0x297a055c0cb0192 0x2abc2e38b49090a)) (q (w 0x27c018808f0086 0x10e018806b0d46 0x13c2035c3ef0f31 0x18d204fc2530776) (w 0x10c55781e904aa 0x1a62021c031011e 0xeec4fc40ad8a9e 0xc415986a2817f))) (q (q (w 0xfda02ec05d0086 0xac433d856d02a2 0x23c02186bb052a 0xac433d40c98062) (w 0x1ae41dd86bb120e 0x9244c340e58d56 0x1aec33d81510aca 0x18d415886b90776)) (q (w 0x32435580e503d2 0x1740218031011e 0xc435180430566 0x113403887f08087) (w 0x17624a86b30b6e 0x23a038c47f04f5 0x176021803100ba 0x94046810314ed))))) (q (q (q (q (w 0x19741f183df07b2 0x210c40c880f0cfe 0x16341b886230c56 0x1ad41f780510d6e) (w 0x125424986ad0d66 0xa6c012c3bb0d3a 0x23c02e86bb0d72 0x10c13b81b10062)) (q (w 0x1760e184a280a3 0x2363cf83ef0ee9 0x171c22c85050fe1 0x3961b284a48193) (w 0x6c401880c9011d 0x10e028804304ee 0x14625e80a3097d 0x28e17282e10999))) (q (q (w 0xc601880430d5d 0xdfa021c58104c9 0x5dc51340c98062 0x1a412a863e81d7) (w 0xc406486db0d4a 0x32609d86848063 0x1c2077c3f10d09 0x13fc1e88a1f11a2)) (q (w 0x226a038c26b089a 0x4ec34141038a3e 0x46615c8ae48227 0x46e3cf8b1d0f39) (w 0x47609d81450c65 0x18d2092c1611299 0x24fa08ec11d0b12 0x5844dd41278276)))) (q (q (q (w 0x4be09b868e825b 0x23a09bc3651379 0x4de0de8137166e 0xdba0b8c35d0949) (w 0x86434a41758eb2 0x124c3ba86b50e0a 0x4cc0ae81750776 0x23c0fd8b1d05a2)) (q (w 0xc409b8023033b 0x21ec0b088ea8357 0xc404781ab0d5e 0x7a60ae88788357) (w 0x80c2c284df0f35 0x4ec093801d0aa6 0x1e7c34a80c7053e 0x1dd435a87050e3a))) (q (q (w 0x124c3a7878b0d9e 0x6ac44b802303d2 0x4de09b8031011e 0xe8446881fb0875) (w 0x11f415c85170a26 0x120408141ab8146 0x4dc104c1fb0207 0x7a401842258062)) (q (w 0x89458a41e9844a 0xa7c012424d8062 0x1a8c33d86bb0d72 0x86609d8218804b) (w 0xd344f78217012d 0x1294447813302c2 0x940fd848105a2 0x8c047824d04da)))))) (q (q (q (q (q (w 0x89401881370356 0x494475402583d2 0x2d341e780e2812f 0x1bfc063876f059a) (w 0x5860fd831a81c7 0x38c1248b4f0f62 0x31c14f84950efe 0x1dbc3c3888b0d1e)) (q (w 0x9437f87170d5e 0x23c0d5822503d2 0x9609b80230062 0x672071c15d1375) (w 0x1d9c0128031055e 0x15209bc08f0926 0x1e0202ac0e3055e 0x23c2498055026e))) (q (q (w 0x2d9202ac0250062 0x15404789bb000a 0x960188025025a 0x26ea02ac2ab13d1) (w 0xfc433d4005800a 0x1243b340e38d5a 0x941338b168093 0x12542f441378062)) (q (w 0x4cc567811c833b 0x7a615b89348357 0xe9a10bc60f0d55 0x1a8c14f82170552) (w 0x49431a81ab000a 0x19ec09b86bb0d56 0xc4012826703d2 0x7a613381e88357)))) (q (q (q (w 0x193432780a300e1 0x49424a849300d2 0x80402c407184ce 0x1934327801d083a) (w 0x192c31b80670c7a 0x1a431986550c82 0x4741c08493092a 0x19c002838080cf)) (q (w 0x6ac133812500e2 0xc401281e91132 0x99c04b4005826e 0x23c00280250d5e) (w 0x50433140058062 0x55c32c4025828e 0x28cc4564031828e 0x1ab435986b50d56))) (q (q (w 0x1a7435380e30b8e 0x23da033c493092a 0x1ccc4e589d706c2 0x125424984830e62) (w 0x2ec1de809b0d0a 0x198c3948727004a 0x724002872b0d4a 0x5040fc863080e3)) (q (w 0x26c34c4097828a 0x7e40b140a38ef2 0x195a071c2cd059e 0x19ea092c1410276) (w 0x49609286590296 0x1a5409bc53515c9 0xb2425a41638d26 0x1451980a30136))))) (q (q (q (q (w 0x4dc33940a38392 0x4dc3b341ab8ce2 0x28c0d580bb0eca 0xae4071824902c6) (w 0x140338493092a 0x9a458b40678392 0x1409280670147 0xaec58a40678392)) (q (w 0x122c25a817481c7 0x1451982bb03f6 0x19c0e480e30492 0x19c15d81610146) (w 0x57c4f4406780e2 0x28e262882c80e3 0x85a071c0710c69 0x18c209bc0710702))) (q (q (w 0x404034891f00e2 0xd5425c808c82c7 0x175420b84130926 0x1c42d041758aa2) (w 0x4dc10b817502c6 0x1e9209bc1c9000a 0x4da0b1c679079a 0x9a40e480051466)) (q (w 0x1a2c0348044826f 0x19a43b686c70e76 0x72400282170e26 0x11644c84131132) (w 0x6ae0e480051465 0x75432b89210cf1 0x1a0a0eacb2d123e 0x85c0ea86611306)))) (q (q (q (w 0x1142ef87df0a62 0x4dc44c81ab0826 0x4de13481c9000a 0x6ae03480710c8d) (w 0x7a609b8269042e 0x1c5434680bb024d 0x177c3ef86ad0cd6 0x2dc0e480050ebe)) (q (w 0x4dc51981e9016f 0x4de13481c9000a 0x52c0aa80e30cf5 0x4cc16880970cb2) (w 0x2c540e48005026e 0x19e41de876c812f 0x104c0d5889881c7 0x4de0e480051466))) (q (q (w 0x12bc1488175137d 0xfbc33c876d0176 0x85c5198413026e 0x7240028b1504d2) (w 0x84c5464137812e 0x247c485883701da 0x195431886450ca6 0x124c02441ab9466)) (q (w 0xa3c503820f092a 0x12940e2807e8093 0x42c24d836515be 0x6ac03881f90092) (w 0x924134821700d2 0x17643ef87b9162a 0x72400281370bbe 0x1292024c161012e)))))))) (q (q (q (q (q (q (w 0x6f40e182d315c2 0x1240e48005056e 0x2de15b80b6812f 0x14c40ea82090e39) (w 0x104c2ef81750926 0x2dc15b8a85008a 0x72400282171466 0x12404b82690556)) (q (w 0x11415b8124808b 0x11602481c9000a 0x1260a281550cb1 0x12431a81410c61) (w 0x25e1de86708093 0x4041f7891b123d 0x198c39c872b0a9a 0x11435280250e1a))) (q (q (w 0x2de0e4800500ce 0x198c05b83bd0e51 0x7240028067008a 0x42e19e8738816f) (w 0xac414780ed123d 0x177c342820f0fbe 0x2ec209809b049e 0x42c394872b077a)) (q (w 0x198c39c86a5004a 0x19c02281c9000a 0xe8c0574045816e 0x112033c1230252) (w 0x20fc3d840af857e 0x57c02d40b78cba 0x1c8c080877a80b7 0x48e0af84d48217)))) (q (q (q (w 0x1e3c3d2801d0d31 0x7639087570da6 0x2cd2094c1b308ed 0x7209bc44d0936) (w 0x2ada00ec6990276 0x1a320afc96f1586 0x24320b0c93f0f62 0x298c3b34175820e)) (q (w 0x19841de87128357 0x195c1de868a83ab 0x7ec02e82d083d3 0x20418f803c83f3) (w 0x8bc090407b80f6 0x1de08480768103 0x46202dc05b0361 0x2745714119963a))) (q (q (w 0x18e0fe8062813b 0x12ea090c429135d 0xac403142098856 0x84e0fe85c480c7) (w 0x159204dc13b0135 0x3dc4ed421782a2 0x21ac301845e844b 0x93e05d893e849b)) (q (w 0x99634980f70ee5 0x1c5a134c20d0025 0x1e62151c7130776 0x1ad2153c79f0922) (w 0x12443ca42a99536 0x4bc35742af8f36 0x1db2097c11d0c92 0x2132164c7870776))))) (q (q (q (q (w 0x2c6c38e42cb856e 0x1a4c2488694859f 0x1dcc248877485f3 0xc1e09a868e8603) (w 0x9fa18dc1ed1571 0x4d434b431f81e6 0x2bc35741358cea 0xcf615187208677)) (q (w 0xd065968b130d59 0x15541a5c4310e91 0x77c0dc807a86b7 0x9401886a480f7) (w 0x5560aa863e8373 0x16f21afc3ef019d 0x9a4147436387e2 0x5560aa8662851f))) (q (q (w 0x1caa064c0c90d49 0x51c33d40ef81de 0x1aca064c0c902a2 0xa3a1b3c731028e) (w 0x7940394369856a 0x1cc4248873280e7 0x1ee42c9806e86df 0x1be2aa8551127a)) (q (w 0x1aca1c0c7b10202 0x55c31843859552 0x53c31f415982b2 0x9fa042c0850d0a) (w 0x16642c582c30fae 0xe660d081e2829f 0x23d21d1c1e51581 0x20426543a5914a)))) (q (q (q (w 0xb8c00886e88103 0x1e437a43a785ca 0xed608083e280f3 0x33a1dfc7b10b92) (w 0x4f435743c58536 0x1cca024c0490cda 0x4f635a8781028e 0xf265a580b90f59)) (q (w 0x56433681530c91 0x16741a3864282a7 0x161426f41598686 0x1a3c09c86ae879f) (w 0x4c2064c0c90e5a 0x11f418e43d99076 0xfde17b8a0a863b 0x101614c899f127d))) (q (q (w 0x54e0a981550e59 0xb1a0aacb2d04fd 0x27a4024440780ca 0x107e43286d88817) (w 0x14c217c1070025 0x164221acaf5147a 0x10bc20f4443820e 0x424221441f90ca)) (q (w 0x10be0ae82728213 0x1a82221cb73058d 0x12228c6ff028e 0x14c57a445983be) (w 0x23542c64053947a 0x804458445f84fe 0x6043fc82470492 0x2c7c04086a0848f)))))) (q (w 0x11a64798a108103 0x11b609887b1165d 0x14a20e3c1a1038d 0x17c0b2447784ba) (w 0x24c459405f80fe 0x7f8706 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1425561),(10,1121530462466408600),(14,623996740063539188497021026335),(17,12483739734),(18,864774697848676383),(20,309519770017737215563647942678),(24,83569393803297),(28,1135044011537260728),(29,11678130272),(33,297135834935421606908727148568),(34,100611824025647),(36,10201727009),(37,842259452384034912),(38,12953542831),(40,1099011914909302966),(41,1094478076094898315),(42,106115422748817),(43,11745411217),(44,8966135534505979953305),(45,102265118662742),(46,15570804912),(47,62871226962407076857520264),(49,129205166907537),(50,1116992773347090489),(51,56825417187140972361957516),(53,9298194897145512566875),(54,15435423774),(55,47688508760532865180161532891729436694),(56,106115489833105),(57,13024189478963041935386),(59,12550643851),(60,9150449851754151936057),(61,6494042131851683963014),(63,16617236416925606785221221818539524102),(64,12215058455),(66,864776900026572833),(70,1135035756072149085),(71,1425454),(72,282270278373146871828672757766),(74,14020088509751603503195),(75,8486186877131357364311),(76,1139547611231649980),(77,3579078226246335963158),(78,103366643605651),(79,113643491624268673533354039),(81,13651694059681800183858),(82,9335151513212546416811),(83,188022327369750),(85,824242854582894622),(86,9150404801458388541468),(87,106115153797167),(88,134702188167317),(91,284753715345052498618726211606),(95,299610809352780439751368310816),(97,9187573052624927637678),(100,12886179873),(102,12215058583),(103,4464548965583463874585),(110,601709890642780653209114591366),(111,15772483729),(112,307039355139028688265290203164),(113,1134990677303369817),(114,15839133841),(117,127008760193063),(119,864776896872423488),(120,842259452384034902),(124,139103993028762),(129,15772131504),(130,1825580289944514897476308764278790),(132,1022419930287661190),(133,1135009369000501275),(134,12483518599),(136,127008761110663),(137,6862891410292029530143),(138,16711999677),(139,309521583664748077786442694688),(140,16980525249),(141,1053948423999258730),(142,85771571437601),(144,4021867635813772755010),(145,12953297041),(146,85772108308513),(147,10551974491763392094230),(148,1058470170803527819),(150,106115422691473),(151,10470162465),(154,8928926776787827171359),(155,9187532518026707288111),(158,128655746220065),(167,1059731987518848873676346228762),(169,105563317993505),(170,11585257889863274291250),(172,15772393677),(175,8929260061856649109678),(176,10552240204141474078742),(177,9298275989428407902297),(179,136904701575352),(181,16980345019),(182,1342130966160039946),(184,15839371440),(186,56523075042764573104979992),(188,15571148995),(189,14351810109017361276934),(190,1441187618644942880),(203,12550758496),(206,15436218415),(207,1621353597059530792),(209,8523418194081480040614),(213,128653061865561),(216,12886425686),(220,105563317608481),(227,8707709982337003806860),(230,401447),(234,837753100084912186),(236,576916632556178036795283791910),(238,8597223194668955984042),(244,702645111263797276),(245,129206375235754),(252,15570837664),(259,26296202859679909463449626),(260,62476231120297846563851675032787419202),(261,11289920815357093109778),(265,136903426326673),(266,1049465722005749962),(267,4612122915974116999197),(268,29319808829440772280672285),(274,29319808829438023770046493),(275,14020088496554242416693),(277,517249969341432039186687935647780430217282),(280,13023919262985399754778),(291,4685689757393953241241532473016346),(293,114361760088218),(294,1032479775976032704315389599826),(295,86441406101644783734988825),(298,1925265),(300,11806208973589042167833),(306,1035913683047768091),(308,7158178974346951868550),(312,63140865388218089759925032312006836290),(317,136905037242576),(322,100061598179351),(323,2072721),(324,1089950282311655455),(325,139104933011644),(327,58639839069354975732777094),(331,9335115460773275992240),(334,127558852468871),(336,9335007374382219100317),(337,102262702284858),(339,138554170458236),(340,128655142739998),(343,133056612319346),(352,1139544311153205436),(356,138546787590233),(357,106114617442461),(359,128658297012282),(374,156547503123621811077211596800598703620128),(375,14794739153262386675778),(380,128658296766492),(384,15705358426),(387,702614320642777113),(388,1139540461117472944),(393,71334113280340985171607584),(395,1094503917571219657),(396,136355079839911),(397,15772164271),(398,139103993143472),(399,11584825526706189361181),(403,136904701657289),(404,1486246156249423882),(408,128656552321162),(411,71331087865690260811218976),(413,106115153387550),(414,136351924822074),(415,138553901154351),(416,10469466139),(418,4464634531228745654297),(420,995414828620726448),(421,15532703502249109282872),(429,10588976090494949449784),(431,37783396411922195417628697),(433,284755528844466903997535723542),(435,1035933474257379361),(436,626456299680560257235109888134),(439,128658297061440),(442,133605830836370),(443,12987052816778924843040),(444,1139547061072363626),(445,133606435250378),(446,15705358422),(447,128655746777152),(448,20106541055310092706014396098122293270),(450,15705358366),(451,63145348290970494991996903881989120026),(452,6368958896100940945220406138454056),(453,212523165492200682788326650029407069528578917757329434),(459,133605831123122),(460,12550791334),(465,11744452647),(466,13688002049638943612954),(467,133603750527158),(474,12765561280206010277919),(479,27808651527885493341773846),(482,37783396411922745173434393),(483,139101241475229),(484,19647258425742143007178777),(485,309514329630138465305336471574),(487,1032515439619671655611281924127),(490,1589821252104241226),(492,16926990787607296603275286),(496,34760233285634986286137366),(505,139104931725359),(507,14832705692),(508,123314123386407213708361757),(510,10738704529),(514,19647221536757595215470614),(515,96723215973969593341706272),(517,869298092914180129),(518,134156727894237),(520,29319845736440270149992480),(525,1621353595046060072),(527,73449401725068867697614982),(528,16242229475),(529,16242262243),(530,15705358563),(533,206716307021912),(535,9150454357005060808861),(538,73449401725068868234485894),(541,139103993200816),(543,27506309415048039130251290),(545,11806704430571753766944),(549,13724936101522781667380),(551,15704178735),(552,100059920646177),(554,1117022465396703432),(556,11812552857),(558,11812470929),(559,309521584070553912365539541018),(560,1032515441575152628765896966170),(562,106114617417881),(563,11806461178467179749408),(564,1121502422369697967),(566,86445058993852977741291542),(567,106114683740217),(571,123616354697175890374443033),(578,139104126099486),(587,213862125977646),(589,15570837649),(590,15570698415),(600,139103993028764),(609,12765583798204147130397),(612,13872496542212319518776),(614,15772434634),(616,1425511),(624,1139547061408850107),(626,16978944030),(637,139103993200785),(647,136355885326525),(653,103367400738063698075312153),(654,14351864145614343323654),(657,1747451634491129890),(660,1842027226665910306),(661,3449143),(662,3481959),(663,3514655),(664,3547451),(665,96718677547955175890878481),(667,792356585258722879859044245536),(670,3350805),(672,3449113),(673,3514649),(674,3547417),(677,3416349),(680,3383583),(683,1116998272918749241),(684,11437373169657520209951),(685,31738066351074601230204962),(687,1805998429646946338),(689,138544975421470),(691,14352026281799475060742),(693,16980344989),(695,2711851),(696,3186995),(699,16979828829),(700,129758144315567),(701,29319845686869884500394006),(703,3547447),(705,3383611),(706,3416379),(712,124804368777350),(717,3547457),(718,15772238001),(719,2028466291749516060052333485178886),(721,14647165200672710262850),(723,14942313105852063088706),(724,15052993570294320398402),(727,1121502422637977753),(732,1121512869408030896),(734,284755528881373903497283764246),(736,3514711),(740,2842911),(742,3514715),(749,15839133801),(753,1035908187906162790),(754,53332085841953),(757,13651113095330674655303),(759,1062976519881171138),(760,571996609764109550677930729494),(763,1139547610694869200),(767,136355281420463),(768,3383667),(769,3416435),(770,3449203),(776,3579060201952221806617),(779,101167352135815),(780,1135043453593067613),(784,15503646895),(786,3416445),(787,11806208973589243494429),(788,1697892797673570336),(814,12618090910408166268950),(831,12618090910408166268998),(836,10201538649),(840,299610809352780439751368302624),(847,37782289463144991374442527),(862,309521584070535900715876286496),(875,8357145076113027251948350610014240),(881,27808651550416138681237526),(883,136904701542594),(888,1425515),(979,121510599205058),(980,1035907085977903135),(981,2629919),(983,12282355847),(984,10551947470165694996502),(985,86447346525242053827764246),(987,102816283074587),(988,3449209),(989,71334297747781722267123744),(990,36574286156377732283760672),(991,1094503917638443206),(992,1139516820946133145),(993,62679277158430),(994,36574286124865180886564896),(995,2892063),(996,3088695),(997,1121531013229125840),(999,102816082608267),(1002,15839617219),(1004,103366643802266),(1007,3547423),(1008,129205167055014),(1012,86441553801713007995387935),(1013,708131022280062442320593084447),(1017,8965991420966902775942),(1019,11437526296992653131814),(1020,1040432681274695830),(1021,1433770),(1022,1925295),(1023,16980541611),(1025,1053968766440915078),(1026,139103993397456),(1027,139103993348298),(1029,1139513522008596634),(1031,3514721),(1032,2892097),(1033,1445708812874547232),(1035,873801142584434822),(1036,3383643),(1037,8523413684433464967302),(1039,2580767),(1042,37783211917454912755327005),(1044,864771402066083904),(1046,13651113095329869389874),(1047,29319845722916825407553568),(1048,3383607),(1052,2810167),(1054,3449175),(1056,26599578080260235488083990),(1057,3383639),(1058,3088727),(1061,11812593803),(1063,1116998272918667321),(1064,136351656386614),(1065,2892119),(1066,14315123807345938333762),(1067,86441553801710807428620317),(1068,846779546699489455),(1069,1139547611231617208),(1073,106115490054319),(1075,1094504467595583658),(1076,127005875372207),(1077,3416411),(1078,2842967),(1082,1139547611231748312),(1083,136904834859094),(1085,16980123808),(1086,127005875364010),(1087,1035891143059628115),(1088,1134992872366907451),(1091,6457108103609828458526),(1092,15503745190),(1093,85768349671451),(1094,11677196305),(1095,136355281420464),(1099,15704899680),(1100,16912711773),(1102,11806208971939372072977),(1103,11745411121),(1108,136349643120727),(1109,12550799535),(1113,2028448957264014187361744988487686),(1114,247607957051741242705001398278),(1115,13872496542762679066649),(1116,1135043453391888414),(1118,138554908754137),(1119,9150639008432972570679),(1122,4464580488031405129753),(1123,1433766),(1126,6863008486290155315225),(1128,14228791490),(1133,139103993348266),(1134,129205167063215),(1135,139102985822269),(1136,18136064262251954405949466),(1137,139104597401820),(1138,864757652734271518),(1141,79171280035871),(1142,9664462895),(1144,102816284008618),(1145,1548463),(1146,11585073225236054728730),(1147,129757875929289),(1148,57128644878783260614418486),(1149,309514329630174497402702397472),(1150,1693481561116835896),(1151,1396207697464320022),(1154,121510599155912),(1157,13872496542762007986201),(1158,684627416971264024),(1159,1094477526070509718),(1160,1094477526070542490),(1161,106115422830746),(1162,111829918476942290041921591),(1164,819750799357165599),(1167,10551929440923711389721),(1169,1094498968359362743),(1170,27808651491856696322809878),(1171,1099011915513651410),(1172,1292566082363932698),(1173,16980541660),(1174,11806479192865420607517),(1176,136904701509808),(1177,29319698144468883111936022),(1179,13960085609),(1181,931027631282565655659077173273),(1182,29319698112917294823981078),(1184,1121529913381945557),(1185,12765709902292852490266),(1186,29319845736440270149648410),(1191,1544765462205054998),(1193,1396214294534086678),(1194,16926990841650492131721238),(1195,26599578080272879938953242),(1196,16712040649),(1198,1121530463540412625),(1199,134156727894228),(1200,1900719),(1201,106114617491601),(1202,1121530462130856089),(1204,133603213631642),(1206,109413756493959),(1207,1035929081647349934),(1208,1562802403186180128),(1210,10551929453568162258970),(1211,14020088505352482938909),(1212,2515308503280075497729613917339700),(1213,10588976081698453446681),(1214,127008761045127),(1215,136905574113496),(1216,1139547611231781084),(1220,138555110088899),(1221,2312442302471295245170064052396050),(1222,1139539913106530491),(1223,1099011912292032595),(1225,9150454358654328373400),(1226,1950094376806318112),(1228,1292583676697788442),(1231,1292568831210225696),(1233,1139544860908806301),(1234,12618009843415447429145),(1235,11806479223652350337056),(1236,13318999627365622546498),(1237,12617969311018800898073),(1238,849303339624973870246088081440),(1240,15772434637),(1241,7626953570371634206016490371997718),(1242,86748101947868244244430873),(1243,114859759342597481028821024),(1244,106115422879904),(1248,15772483760),(1249,136903694680181),(1251,122407096840658888262115334),(1252,12953542840),(1253,139103993299101),(1254,29319808829428677921341469),(1255,15839396029),(1256,122105197422654854925770786),(1258,113652309244507546731610184),(1259,1139532215182966941),(1262,136904701657254),(1263,11806461196059701379097),(1264,1049465722005487791),(1265,133605831155925),(1266,15839396015),(1267,1558361479949549659),(1269,11745443985),(1270,1058449279075868826),(1272,931043344219167655751412547668),(1273,136355146301543),(1277,1094503917571219669),(1280,1058449279075721355),(1281,136905037054153),(1284,139104597409979),(1286,1094477526137757831),(1289,1044962122311057582),(1290,139104597278925),(1291,136905573728345),(1292,93696068076206599713513494),(1294,12617969311018801094687),(1295,1121515617918664857),(1297,11806479192865622130720),(1298,11806479192865622065184),(1300,1089974476467519658),(1301,3579060207452397232153),(1302,842273746773524627),(1303,139103993200745),(1304,702630267789516861),(1305,16644243545),(1307,616563959642325039907743424544),(1308,1445708812606111776),(1309,10551785325185745502233),(1310,1094478076094898330),(1313,16980541628),(1315,8966153550553824026798),(1316,12886081569),(1317,9335151509363047932098),(1320,12987070831177165439005),(1322,15772434602),(1323,15772434619),(1325,15772287121),(1327,1139547061408858300),(1329,1053925882802675799),(1331,1135043461848514738),(1333,15975290227836303171606),(1334,36574286124867380446691360),(1335,102816082641050),(1336,16711999696),(1337,1139539912905294018),(1338,12550815898),(1341,130304678707370),(1342,1094503917571063974),(1343,1139543759182545066),(1344,139104865796271),(1345,12550791322),(1347,837755298839748666),(1349,138548934877277),(1351,1139547611231781052),(1352,1058470170803527855),(1353,127005405601927),(1354,9335115465721481019580),(1355,1139525618113200299),(1358,15772434607),(1360,134705611301043),(1361,136905037242544),(1362,12685017263),(1366,139104597401788),(1370,1089954680358510679),(1372,15772025007),(1373,129208119345182),(1378,9150648010689123573927),(1380,106114684674208),(1384,1540294300922478614),(1385,1540364119910842390),(1386,1134973634403524694),(1387,1135040155125456982),(1388,129205569806511),(1389,1532079),(1390,85772310077578),(1391,128103306305670),(1392,114909770907800),(1394,139104865894588),(1397,9150404784419448447030),(1398,123615100178952994481725446),(1402,1094478076094898346),(1403,102816149790886),(1406,103367622207080622914215958),(1409,1040432681274720431),(1411,127001244287006),(1413,11437499272096421175318),(1414,1121523315976356014),(1415,15705358383),(1416,15705358510),(1417,85765866643483),(1419,16980123832),(1420,1139547611231748280),(1422,16980582593),(1424,15435743279),(1425,126454038126616),(1426,15435776047),(1427,133056342933551),(1428,1121526065292247087),(1429,136354877866031),(1430,85768014356507),(1432,102264782405655),(1440,11437373169657520111647),(1442,1058448729051619463),(1443,139103993348283),(1444,1094503914685292727),(1445,11806208974138932191257),(1448,15435825199),(1453,869298093920878737),(1455,1099011913835569335),(1458,9664380975),(1467,136905574113464),(1468,136904701247659)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2074840 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24e1c780891165 0x20a0b2c48b139d 0x13744bf405f80be 0x11ee51c889c8107) (w 0x4c223fc4811545 0x22605a80d70112 0x2d61e189b5123d 0xf7a241c1410d6d)) (q (w 0x1974395448787de 0x90c0bf8268891b 0x211448544af848a 0xf7a25acafd098e) (w 0xeb225bc5bb10d6 0x13144c744b990a6 0x111e0c084468977 0x242a022c0450e59))) (q (q (w 0x205c06e44bd898e 0x8e407583ae81bb 0x2232075c52b107a 0xd9435786490ff6) (w 0x132e248877e897f 0xf9a1d2c3a51229 0x11340bc44d38b92 0x1e6032807889ab)) (q (w 0x1d4226fc20311c1 0x114c25344e38faa 0x11340bc86e689d7 0x7c458840838106) (w 0x2a3c21088db02f3 0x122c0b284a5036a 0x14160f08b108a07 0x138a281c0830a05)))) (q (q (q (w 0x11f440145098922 0x44284c74d0a12 0x12fa285c00b001e 0x16644078415152e) (w 0xa541b083550586 0x18fc479888c897f 0xd9452484bf0d4a 0x92454a851107d2)) (q (w 0x234426e84fd12ba 0x12443c044bf86c2 0x189c347451f8efe 0x1c52290c72d0e2e) (w 0x12fa0b0c16108da 0x20e28180830a16 0x1bfc336888b0791 0x1f5454a446d8e5a))) (q (q (w 0x6dc28b44bf88fa 0x140e24588db02b2 0x110a1e4c13f0791 0xf0c4d54525835e) (w 0x14d610082068a4f 0xcd4194856f02d9 0xa0c1da83e7009e 0x182430385310b9a)) (q (w 0x1182027c1010966 0x6944f5416d87ea 0x151e0f681e08653 0x1edc2a4c13f123d) (w 0x4fc2cd87df0586 0x77624f81dc8a9b 0x2d9224fc48101c9 0x10f44e0454f84aa))))) (q (q (q (q (w 0x10f60d781f103b6 0x10f621e854f0dc1 0x99c334814b0ec1 0x16c0ff868b05a6) (w 0x16e09981b10046 0x15602d813300a9 0x15439485e50ec1 0x1d840a286aa80ab)) (q (w 0x104a02ac0550c8a 0x141eb405b87de 0x99e13784fe828b 0x216a1ebc1c111b9) (w 0x6bc46d44ff943e 0xc641a784a68a9f 0x6560ca855a8633 0x29b22adcadb0045))) (q (q (w 0x2543af455d87de 0x1ef204ac6250ec2 0x129425081e50892 0x108c21e80228ac3) (w 0x25430a443d8842 0x1264509409589da 0x1b8424a8765087a 0x1d9c1a684710ab6)) (q (w 0x10f42ad86e10926 0x10f42ad8a1288e3 0x156c37084950eca 0x13145048ad6887b) (w 0x113a2b2c0550ac2 0x252227c6e108fa 0x113c04ac76d15ae 0x1ca4427856508f2)))) (q (q (q (w 0x1124238855b0046 0x113e21e844d0ed6 0x11343b584490129 0x92423884a508f2) (w 0x8c21e82ab059a 0x2d9437040958232 0x156c227809503fe 0x2562ad86e11642)) (q (w 0x10f6286845b07c9 0x1d943b3841d14ad 0x254227c4950926 0x2b6c04740958046) (w 0x8e011809508e3 0x245204ac1bb14f5 0x31c50e8b0b09d2 0x181441e85cf0afe))) (q (q (w 0x11d2274c3710b96 0x25dc14084790336 0x184c49d4281853e 0x6d4168455b8b26) (w 0x15a624887048acb 0xef420b88530cb9 0x5c11488b48adb 0xb1c04480d70326)) (q (w 0x167c1d4419381b2 0x64e0c982c28453 0x1ab22b7c37112f5 0x15ce33f83ad050a) (w 0x15d639082530e19 0x225a012c0250e59 0x122c447458183be 0x163641c8b0a8b13)))))) (q (q (q (q (q (w 0x29cc041458f875a 0x1e8450f81668b3f 0x92412882530cea 0x210c4d245a18eaa) (w 0xd263d383488b4b 0x200c24a87e10dbd 0x4c11f88890bc6 0x16ae3d7820d841a)) (q (w 0x19b4357813f0049 0x295c58740258372 0x23c10784210373 0x1f1c02d45ab8b56) (w 0x16b6355876d0262 0x8fc2d5844d0889 0x1aaa017c20d005e 0x83635b86590ada))) (q (q (w 0x2c42246c48d0e51 0x277411f802f0f9e 0x16ae11f820f0846 0x10841968a7302cd) (w 0x6cc46d847d08ea 0xbc007820f0b56 0x295458841b3847a 0x6cc01c81a70842)) (q (w 0xbc11e87cf041e 0x295458741b3847e 0x8fe2b186ae847b 0x1fea196ca310e59) (w 0xe40c541ad835a 0x108411e4039848a 0xd3c538418b834e 0x8ec0c5844d088a)))) (q (q (q (w 0x1c0d9820f0072 0x11ca01cc1ad011e 0x4c435c418b835e 0x77c0dd8ac4834f) (w 0x7b423441ad8a8e 0xefa0d6c1ed035a 0x2942234c37107de 0x207c0aa45478776)) (q (w 0x1a3c357876f049e 0x55638b866d0ec2 0xcec47581ad0075 0x23c05781ad011e) (w 0x2f41d6403b835a 0x9120d6c3bd015f 0xb8c49141b38366 0x27604e80130b22))) (q (q (w 0x902127c7b9013d 0x2c7404141b38366 0xb8e00585088483 0x62a029c0530139) (w 0x109c0ca409d87ae 0x65658e859e8317 0xb8a03fc2db00fd 0x7bc03d400f801e)) (q (w 0xb8e023810480f7 0x29b219dc9ad0755 0x239435043d78776 0x1a9405f86ae8a13) (w 0x16461598514817f 0x38610f818d01c1 0x2b220c6c0f70d1d 0x23cc431421f83da))))) (q (q (q (q (w 0x6dc550823c8b3f 0x8f608a896f011e 0x11d22d5c9e30289 0x6dc2d58425069a) (w 0x57c0e181bd094a 0x114c11e84fd022a 0x295c08a8b1082bf 0x4540af8a470842)) (q (w 0x79c4db855e82bf 0x6f40af84a283cf 0x19aa0afc8f30386 0x10541de80e307de) (w 0xc1c336423d882e 0x22dc3854307824a 0x114e3c387a50cf2 0xf622afc2b5083d))) (q (q (w 0x87404845ab8172 0x16c60028048843b 0x1bca284c5090d71 0x68447845758aea) (w 0x16d61aa8a708b67 0x4cc09182cb0b61 0x2640e189808b63 0x16de1298a228387)) (q (w 0x1716396829b0791 0x220434182a50e45 0x17262ad86788b8f 0x174e21884371189) (w 0xfa41f788e30e71 0x1c0c06386b28bbb 0x6c401d80228bc3 0x1cb40a686488363)))) (q (q (q (w 0x148a042c0850d1e 0xb141618191136e 0xc36186838a829b 0xd121c3c29f070d) (w 0x94c2b0438b86e2 0x3d459686828ac3 0x4c22f1cb130e2a 0xf0c2ad45e59332)) (q (w 0x2c2c23788f48bcf 0x155429585530b0a 0x23d446f891488df 0x11ca2f4c6030b0a) (w 0x77625184a503ba 0xeaa239c5650521 0x17ce42188311432 0x13ae17e88d109d5))) (q (q (w 0x1aba160c4030581 0x24a201c6ff040e 0x13fc00a45f58622 0x13a41da44ff89ae) (w 0xc5c17e44e986e2 0x12fc402431793f6 0x15e0bf80568bf3 0xf9a2fdc03b0049)) (q (w 0xec02243e78202 0xec3d788288bfb 0x18142fe808e8c0b 0x181e0bf83988c0b) (w 0x1d9c35a85490ce5 0x183e1dd83a88c13 0x141230ac03b1491 0x243c211811102f2))))))) (q (q (q (q (q (q (w 0x5fc0c28b1082f3 0x6ec594417982f2 0x2b74158828d036a 0xbc1cc8a75011e) (w 0xb60038179005a 0x44421182751419 0x2c3c017c0050076 0xb6303802d011e)) (q (w 0x5e635b893d0f05 0x11d21ccc1a90059 0x1ab224cc34d0932 0x19d2282c93d041a) (w 0xf843d086b7016a 0x2d433543e18b5a 0xf84356875f0ef2 0x185c148820101da))) (q (q (w 0x12942708275037a 0x2d60028a330076 0xf8601d82750489 0x12641a9846b0169) (w 0x23b41f080b30732 0x185400380090c0a 0xa745a28005011e 0xb40c2830514fa)) (q (w 0xa7422681110832 0xb45a2808f033a 0x28340028274805b 0xd9401640b58076) (w 0x19dc28d86b88223 0x6763b587a10ef2 0x1b61b8852700d9 0x2c9c03688430ab5)))) (q (q (q (w 0x17ec5198b251642 0x1c00486051646 0x2d404781111656 0x296c017406d800a) (w 0x15c016806d0222 0x2c427e402f805a 0x15e07480e702b6 0x15c1e983d10289)) (q (w 0x1c257802d006e 0x9ac06582430016 0xac1a94037805e 0x7f417d833100be) (w 0x10841b2821314ae 0x1c005803b041e 0xae017802d006e 0xac0fe809501c9))) (q (q (w 0x113414e402b805a 0xae017802b005b 0x22642e3882f02a9 0xde3d78004805f) (w 0x15e24a802d0e35 0x1b651187ab0f61 0x19e435d810b123d 0x136450b802e812b)) (q (w 0x7940df82fd00ce 0x296c252895902d2 0x2c587832b0902 0x24302802d0076) (w 0x17ec3d7808f000e 0x804015810d006e 0x57c145815f0c2e 0x19e34f8772805f))))) (q (q (q (q (w 0xac004802f0435 0xbe4b683530c2e 0xcfc033c0670d65 0x18140168057092a) (w 0x23c01580070012 0x2c601b85fb0f5e 0x20c24584f70941 0xbe017803b0162)) (q (w 0x2d440d883bd1645 0x65429987988163 0x15c24a8b0f0c9a 0x177c2cd836506ba) (w 0x2c0588b51082e 0xdc3d7808f0bf6 0xac00380090c0a 0x1e0178355005a))) (q (q (w 0x248c1ba80a112d1 0x25d433d4009841e 0xbe1918444805b 0x170c421859b0dad) (w 0x15e4088a22806f 0x45a04bc0970efd 0x2a9443140a1879a 0x19b408085aa8163)) (q (w 0x2d635787170dfe 0x2d410683cb059d 0x9240bb808100a2 0x109427a826d15b6) (w 0xd5455285650266 0x11340ef81bb094a 0x2c646380b10076 0x194205ac4930f35)))) (q (q (q (w 0x1adc3768069025a 0x39e15680708197 0x1e8412b80a10f05 0x1e5423e844d0f46) (w 0x4d424984950f36 0x39422486b701ce 0xec383849b03fe 0x32c14487770cea)) (q (w 0x1e6a065c6b70dda 0x1414249835514b6 0x1da40408483156a 0xec37680050cea) (w 0x1c7c35b81010f06 0x1adc14487770196 0x2ad43b440cb8dda 0x36c04380a881d3))) (q (q (w 0x62c18a84cf01b2 0x284277853b125a 0x1e844db81e704c2 0x79421d89310f46) (w 0x1ddc376878d0da2 0x177c2a2859b085a 0x17643dc85d70c4a 0x32c39a81570826)) (q (w 0x131428387a28223 0x9ec5bb880508f2 0x92413087a1089a 0x166c3128111058e) (w 0x55c20985df0bae 0x1e8a088c0cb0e6a 0x1ddc08883ef09f6 0xd9459386ed016a)))))) (q (q (q (q (q (w 0x2d633a80e90dda 0x2ddc0b388051179 0x92413087a1089a 0x124c3cd80cb0e6a) (w 0x44637684950f2a 0x13c41c689a90835 0x104c53887a109de 0x165c2cc87b9101e)) (q (w 0xd640748111113a 0x1e343a9835506ae 0x32c39a867502ae 0x12543ca80b50ca2) (w 0xf3423d41118dda 0x1dda08bc15704c2 0x4b63d1841507de 0x9245bb839d02cd))) (q (q (w 0x4b42ef859b113a 0x29c4468835d032a 0x1e5408881170f42 0x1d5424984950f36) (w 0x1cd433a81570dda 0x44605a86510196 0x183405482170895 0x13bc2d485a70a7a)) (q (w 0x36c3d0838f010e 0x3a4538841301b2 0x1d4c1aa835706b2 0x1ee401a81730f1a) (w 0x166440785970a82 0x194424a8795113a 0x2d4088825d02ae 0x32c39a86ed0cea)))) (q (q (q (w 0xec4120812c806b 0xd408b84170f42 0x97444e8599101e 0x55c05a86510222) (w 0x19d406587350dda 0x8da01ac0050f06 0xf0c057408784ae 0x2d618e84be815f)) (q (w 0x1c1a065c1f10069 0x92401a85a11606 0x1cd4232869681b7 0x5040a3813b0cea) (w 0x4043bb40e9806a 0x6d40de82910e3e 0x12040ee411181da 0x404455871e822f))) (q (q (w 0x44601a81110eee 0x10841578a9d0069 0xfb41858208825b 0x210449e805b07d6) (w 0x1e8422483bb06ee 0x3a43a98931094e 0x1e8c3e08696826b 0xfbc1f88ab50e6a)) (q (w 0xd742bd817901b6 0x8e4100813506aa 0x9243dc852b0baa 0x25d41ec85550aa2) (w 0x5dc0c08707018e 0x1ddc3b480e903c2 0x4b408880350f06 0x10ea01ac6b70196))))) (q (q (q (q (w 0x60406840b5816a 0x36549800d03c2 0x1152065c18115ed 0x1b6a068c2f70912) (w 0x1a1206dc03b0c42 0xb8c09840e981ee 0x7d402e89928223 0x6040d9405d8076)) (q (w 0xec413388a8825b 0x51653e8034826b 0x5561f583ed10a9 0xd20abc0310cd9) (w 0x134002415b879e 0x2c5c58e827282bf 0x23a0afc03b02be 0xf0c3bc41699646))) (q (q (w 0xeb41d783710cd6 0x19b405e8ad282e7 0x2c5c217887a82f3 0x4c20c5cb1d0076) (w 0xfa42f441b388de 0x7764f98796837f 0xa5415582c50e6d 0x164c11c8201051a)) (q (w 0x79e2aa85510a56 0x1e5c24887fd0f39 0x79c0d3420d90fa 0x3b4106870902ee) (w 0x78c53781df03ca 0x69c063876a834f 0x69c1068708834f 0x7bc39b86530286)))) (q (q (q (w 0x50e35c81df009a 0xeec1aa8a710e6d 0x3d406382190af6 0x36c39580ef0dea) (w 0x324399836f0926 0x1cb439486850d4a 0x1a1410c872a81df 0x198c3fe8004834f)) (q (w 0x1ca437a81a7077a 0x1ff404741a78e5a 0x1a9407781a7008a 0x21ac312843c81df) (w 0x13fc002826e834f 0x144c0e0848f1156 0x2c7417282b30b22 0x79e0ab866283c7))) (q (q (w 0x242a106c5b10249 0x170c30e85270976 0x86e01a820f0a9a 0x99e0d880090045) (w 0x9ee080829b04fd 0xd2144c8670069 0x107401a428b8982 0xabe3f98034853b)) (q (w 0xd2171c4a90845 0x136c01a42fb89ae 0x83e1078034863b 0xd2191c4d90069) (w 0x12a421042118422 0xd4e4a080348663 0xd21abc7bf0069 0x257c01a4359872e)))))))) (q (q (q (q (q (q (q (w 0xd964f1803486bb 0xd21c6c4a909c1 0x12a4572438f94ce 0xe665068034872f) (w 0xd21cecaf50069 0x262401a43af951e 0xf3e2548a5e8787 0xd21e8cb5f0069)) (q (w 0x2d2401a43d39632 0x26604c803487c3 0xd220dc85b0069 0x118401a437586ea) (w 0x30e0618034883b 0xd2210c4a91451 0x14401a405980b2 0x296052803480a3))) (q (q (w 0xd21bdc37b0069 0x12a408c4423924e 0x107e20f80348233 0xd2217c4350069) (w 0x244401a43a7874e 0x37606e8034886b 0xd221ec8750069 0x28f401a444b889e)) (q (w 0x10362068034889f 0xd20b6c16d0069 0x14c01a446192d2 0x11ae2548a7e80a7) (w 0xd20e1c1c30069 0xb0401a446f8abe 0x11ee27f80348583 0x67218bc3170069)))) (q (q (q (w 0x2401a419d8952 0x5e625481788013 0xd20f1c1e30069 0x58c3c3403584ce) (w 0x3dc1fa838682c7 0x20bc039841284cf 0x1dbc1dd877880e7 0xfd63fb8778870f)) (q (w 0xeec1bb88530cfd 0x15bc48f448387e2 0x11ae0d0846a891f 0x146224cc15f0e15) (w 0x4ec37f449b8f96 0x1bfa253c6810d42 0x12a632f86a10282 0x1bd2257c21f0009))) (q (q (w 0x4cc00284510596 0x4cc1654451894e 0x114425442cb894e 0x11ce156847288a3) (w 0x5ac0b283a711a1 0x1cca253c31d0a2e 0x214249879d0ac2 0x23dc04788db13ae)) (q (w 0x7f40fd81f1036a 0xc74262830911a2 0x1f62042c2fb0a1e 0x10240f881c7023e) (w 0xb7c17983a71036 0x143c18e80850016 0x1622005c2fb094e 0x1354007411f837a))))) (q (q (q (q (w 0x13cc120400f8022 0xaf41cb40118946 0x7f615983ce838f 0x4cc43d82871491) (w 0x1374468849a850f 0xb7e2458519001e 0xf3e55181f11619 0xb7e15e82df0481)) (q (w 0x275a007c00f0f4d 0x3c538850b12b2 0xb7e24582df0482 0x71a249ca811621) (w 0xb7c24941c785be 0xbc617885ee8927 0x144c11782e50015 0x2e24582bd038e))) (q (q (w 0xa8224dc1f1011d 0xb04249800b05e2 0x2e24582bd038e 0x234424a85610e61) (w 0x23c1448b2b0512 0x2d427181f1036a 0xb7c143800b08ae 0x71c28984c50582)) (q (w 0x2e0c5848b057a 0xa5a0c5c2f30811 0x144c1d0818b07ee 0xae40fd848b0a2e) (w 0xa8c10c86a28317 0x8c34187150e2e 0x2c0c541c7845e 0xa8e0f886f0852f)))) (q (q (q (w 0x115c28184e30329 0x2c3c23842b98916 0xb3a16fc71b168e 0x23c0f88a9d1156) (w 0xb7e19882df092a 0x442528a4b0481 0x23c0f885ff0023 0x122c248849509c6)) (q (w 0x794008879685e3 0x164c31382c504a6 0x1d3414c88f50b06 0xbc413286930e62) (w 0xa5c00582870916 0x3a4395401185be 0x17e41fb851681d3 0xf3c226811505c6))) (q (q (w 0x105438b42658916 0x13b4262851107d2 0x165c2cc87b9101e 0x1c842ba870d0586) (w 0x1dba16fc4a30892 0x203c47a8415031a 0x6362c985990b06 0x1a1420a80f70461)) (q (w 0x63416185210e56 0x94c07b8778831b 0x14c447a80e9015a 0x6342ab84150bbe) (w 0xd5416f83e9045e 0xe5c14a81bd02ca 0x44005826503fa 0x8bc2458287052e)))))) (q (q (q (q (q (w 0x63631484ec81ef 0x1de4395824f0edd 0x8c647a83a50b0e 0x9f441681d307e9) (w 0x164c41885830c02 0x3a40ef808f0a6e 0x131407280230462 0xb7c10180f71256)) (q (w 0x59425183550892 0x7f414a81bd036e 0x8bc0088265072e 0xa5c00582870916) (w 0x3de129818c8023 0x70c1d383490481 0x74e0ef86f0831b 0x74c39942318f3a))) (q (q (w 0xa5c143823101ee 0x6dc14484a30892 0x9dc11783a70612 0x74e008848b0b12) (w 0x5962458165075d 0x70c0b2800f0481 0x212007c01103a6 0x11542508343042a)) (q (w 0x441fb83af068e 0x144c1d0840905e6 0x122c00781bd0a2e 0x176c07b400f8016) (w 0x5ac28b8721037a 0x176a042c2870916 0x1c8438e80f70546 0x1bc407b879c82cb)))) (q (q (q (w 0xd1c56d84a10892 0xacc28983a10812 0x2c143848b02ca 0x47a07bc00f010a) (w 0xc741ca8aad0846 0x21407b81590812 0x21600780110016 0xe84204815906fd)) (q (w 0xacc28b8adb0a26 0x2c24580850e1a 0x632007c00f052e 0xebc042c2b3037a) (w 0x44245822f001e 0xb0c1aa8812801f 0x1c5c0428575094a 0x6f4159848b0e1a))) (q (q (w 0x9fc04f80e8810b 0x176411885310f72 0xfa404284150bbe 0x8041aa8287052e) (w 0x128c22483950516 0x162401187ff0512 0x2c25283470812 0x122c2888a43037a)) (q (w 0x8bc008800f098a 0x1ffc2c482890b02 0x1314521848b037a 0x6f40c68011001e) (w 0x3c2628a430566 0x22fa007c011045e 0x7c40ac82970de2 0xe842048347094a))))) (q (q (q (q (w 0xebc00585170a26 0x44245800f052a 0x1bc41eb879c810b 0xfa41178023112e) (w 0xd1c25281f1010a 0x13141d0840902b2 0xa5428b8513075e 0xa1c0058011001e)) (q (w 0xd9c3bf400f8916 0x21624481708023 0x13ac26e83491255 0x7c4120874d010a) (w 0x102a04fc7930de2 0x49435740e98576 0x47e263834481ef 0x1bfc38b80bd1615))) (q (q (w 0xb0c13c84b2824b 0x1754231859b0c02 0x251417684110bbe 0x5661dd837106ee) (w 0x36a0b2c9c31229 0xfa419d4045808a 0x15fc09240db8b7a 0x203c2098178824b)) (q (w 0xb8c220416b8b82 0x63630c878482e3 0x74e35d823f0789 0x8561d5884509e1) (w 0x134a118c3d50829 0x1e92127c7b10202 0x1ecc39b42658592 0x1bf412786f284fb)))) (q (q (q (w 0x21e05e808684ff 0x1e042658b790ff5 0x3c37f428783ea 0x154c3f442898076) (w 0x1dbc44c81a70046 0x1194347829f01e6 0x1e1c56d871704e6 0x1abc37f87810512)) (q (w 0xec143821f0266 0x131414540f38b3e 0x8040d08292834f 0x2a4c20f421f8ab2) (w 0xb0c163829503ca 0x87e10f88310b26 0x4e609c80c70809 0x362143c2fb1485))) (q (q (w 0xa2619c80d70bea 0x23c37884950f85 0xa5e02686a28527 0x1b72151c1c90de1) (w 0x10fa151c2a3009a 0x40412786e3081e 0x1d0c39f873b018e 0xb6c16c82d70d4e)) (q (w 0x1562151c2a30e1e 0x9445a5854904f2 0x25d407687d885bf 0x1d6c34387df056a) (w 0xfc42e186f10e1e 0x51c053824f07de 0x1d0c39d80c70dc6 0xa8c39286a70e7e))))))) (q (q (q (q (q (q (w 0xa8e16d82d905ae 0x5f6047825102f9 0x1d6c1f4898d0e49 0xef402d841302fa) (w 0x3b454180050cca 0x1d3c3f489750e1e 0x1f7c2cd873f0546 0x29c42185d50b86)) (q (w 0x12053c73b018e 0x1c94343866508ca 0x29c0a3813b0282 0x7d423f40a78e86) (w 0x79414a80b48277 0x2d612982c708ce 0x5f614e89b1062d 0xa8e16d82d907cd))) (q (q (w 0x121a053c0a70d4d 0x179a178c2db05b2 0x125436e42f39086 0xb6c16b860e8613) (w 0xc76378874e862f 0x25c21a1c4810af1 0x1d0c0a982f107de 0x9ac538821306aa)) (q (w 0xd4c21e81670eb6 0x1bdc01d82d5089a 0x8c20a9c73f014e 0x1a1a109c2db05b2) (w 0xfbc1f8875b0ad6 0x1a9a118c73f07d2 0x1c941188213028e 0x1cfc05386f70076)))) (q (q (q (w 0xc5a109c3550e86 0x1d0c1a2c2f110da 0x188418e43498eb6 0x10ea1b3c0a70dee) (w 0xdfe14e88db036a 0x84c39d83670692 0x54e39f81530eae 0x54e0a982d502f9)) (q (w 0xd9a0bec6210de1 0x188437b415382a6 0x97c0bd4213814e 0x10e44f884f10c16) (w 0x16fc421852d0c26 0xb7416b83bb062e 0xec39282eb0002 0x12da0bdc0a70dee))) (q (q (w 0x199216ec2db05b2 0x1bdc1d883bd12ca 0xb7411442eb814e 0x1d5c17d82eb0462) (w 0xba416b844902f6 0xc00086c50e8e 0x54c3a5873f05ce 0xd941ae417b8a02)) (q (w 0x10f417d8a73084a 0x54c16a817b1502 0x5ee3a181c90e76 0x1c3c17581510449) (w 0x275c15980d10d0e 0xb5450a8513068e 0x1cfc01d872505b6 0x1bdc3a1873b02a6))))) (q (q (q (q (w 0x5ec24482f7014e 0x34417d8a8081a3 0x280c17e40d182a6 0xd0c46884790656) (w 0x1d5c31183230a0e 0xbc41f783451032 0x131439f82d50e86 0x20f4175822882a3)) (q (w 0xbc41a285cb0eae 0x12443a781510e86 0xba416b80d10eb6 0xc00086c50e8e) (w 0x1d2c39d873f05ce 0x54c3a5830902a6 0x199413581668003 0xc5c1d883bd0eae))) (q (q (w 0xb6c16b873b0752 0xc7a001c0a70dee 0xcc454e40d18532 0x1b74248874f0002) (w 0xa0a8c74b092a 0xa8c001c5cb107a 0x1cfc0a887430d4e 0xd542fb41538e1e)) (q (w 0xb5c00286651456 0x7240a886a70e86 0x8a6500828e82f7 0x1a1c21f82b501da) (w 0x5ec3ab84830776 0xb6c16a82d905ae 0xec39286a7028e 0x1bdc015873f0e86)))) (q (q (q (w 0x40a9873b014e 0x1d6c00182f08003 0x5443a1873f0002 0xb1a000c1c9063a) (w 0x1b72001c59b113e 0x60a880010426 0x29e3c3815f0e59 0xd64009c2110025)) (q (w 0xbec39b415185ea 0xfb42ee87390412 0x16c185843106da 0x123449e83ab0826) (w 0x175439483bd1082 0x15542a887b9107a 0x1cac08087b106de 0x4c20a9c0010e62))) (q (q (w 0x4241ba417b933e 0x41e015820f020e 0x7f623e8aa303f9 0x9dc1a0892902c1) (w 0x40e0de810282c3 0x8e45a080470439 0x43ef857f12ea 0x2cc12280808427)) (q (w 0xb1c4668660843b 0x16c2ef859b11f6 0xfb41f589788463 0xa741c742458002) (w 0xc3c1168244851f 0x104c20b84f101ae 0x1e443c3816308a6 0x189a0b1c4e701a6)))))) (q (q (q (q (q (w 0x30c3cc41498292 0x72437884950f3e 0x20c45a080228547 0x75c0e882c70b26) (w 0xc8448281ea83a3 0x106c3ff847b084a 0xbec0e1840d07a6 0xb563fe830083d7)) (q (w 0x182216bc2b1085d 0x1f7c076894308b6 0xb662ea88190bbe 0xf4216dc17d0e39) (w 0x131416d844f13ce 0x143428382950536 0x175c31285d51032 0xb7416c846085bb))) (q (q (w 0xb661f7803b008a 0x21a41c481cb011d 0x288c51281e50322 0x10a416c82db0536) (w 0xc41f7822f05ba 0x14c42cd803b008a 0x16d451941918bbe 0xc40c88413082a)) (q (w 0xc61f7803b008a 0x6ac01a8491012d 0x12044f24035884a 0x1d920c8c495011e) (w 0xd341a14097812e 0x25c24a8191011e 0xef420b4035806a 0x72e0768a828323)))) (q (q (q (w 0x274404742d992ea 0x108216dc2c70a4a 0xdda16ec2b10352 0x1f2427742e78f8e) (w 0x49c40f80d085d3 0x49e0a3869e81a3 0x9120a3c0bb0135 0x13bc209805b0442)) (q (w 0x154418587b90baa 0x255c49e82070aaa 0x912175c0c712ea 0x104c02d8221061e) (w 0x1ee42ea84ef09e2 0x24f44aa85550aa2 0x42d142f18262 0xbbe00082ee85eb))) (q (q (w 0x215217bc0010b4d 0x42d443098002 0xc76000851c862f 0x271a115c0010455) (w 0x4176431f8002 0x826000820885db 0x482190c00115d9 0x41fc41218002)) (q (w 0x41600081048687 0x242138c00104e1 0x404940918002 0x64e00081928127) (w 0x442186c0010619 0x40aa41118002 0x566000815882ab 0x10d2000c0010511))))) (q (q (q (q (w 0x6240194107820e 0xa2613b81b08313 0x112078c0f10361 0xc1c07b40458076) (w 0xd1622581b081ef 0x1d82183c30708d9 0x2fc35c417982f2 0x95c00040bf8a12)) (q (w 0x81418e8308868f 0x90a102c2350992 0xc26107839900a6 0x4421a4c2531365) (w 0x36404483ad0036 0x15f42a1852f0b82 0x41200dc0b90ab2 0x11c06c8089002e))) (q (q (w 0x5c1f680928113 0x35c20984170622 0x15f42a1880f01b2 0x50411a8955008e) (w 0x3fc00040938172 0x4c42098417002e 0x150c297880f01b2 0x251200bc0b90282)) (q (w 0x82c07f83ed0956 0x14ec2b8831d05de 0x22c1c880a90a72 0x36406b83150032) (w 0x242045c2210282 0x7c1f6830f040a 0x4c4209841701fe 0x14fc2a285510bbe)))) (q (q (q (w 0x13c411b82210116 0x5c30d857d116e 0xf340a080b90126 0x7d413982d2803f) (w 0x34c0c1807a8117 0x1ec24f838480f7 0x9402481f312c6 0x1ee0a080d30266)) (q (w 0x12435a81ff093d 0x1ec37880d3004a 0x16c408e407b8282 0x111c37840919492) (w 0xfa428b823e8173 0xa42082c1bd0382 0x26d2088c1b5037a 0x5dc119411d86aa))) (q (q (w 0x66c16681db0492 0x162c47a8283052a 0xf1a0a0c2030afa 0x7b452441bd83e2) (w 0x4cc16881c183de 0x44e08986a283df 0x5dc089834109bd 0x92415b81b703b6)) (q (w 0x4cc14a89b905a6 0x140e0803b0596 0x80c1f7845e8227 0xaec33086790202) (w 0x1220e0c295055a 0x23a038c1c100e2 0xf403e41db83ae 0x244091813c807b))))))))) (q (q (q (q (q (q (q (q (w 0x52c257867280fb 0x4cc09e807d0d2a 0x1e74136816680fb 0x3b4239414b8776) (w 0x16c2ef87df12ea 0x57403e815f0f3e 0x31c3ba809b0d2a 0x1ad401d87050ece)) (q (w 0x1e7426289d482bb 0xaec2f680990a2a 0xfa404683ed05ee 0xc2c1d584130706) (w 0x255c3dc883d0baa 0x4042aa8551127a 0x1a540ae871d0fd2 0x31c03e878b0136))) (q (q (w 0x1ad401d87050ece 0xec40a540998eea 0x2663b3842d0132 0x154c2bd862504e1) (w 0x131434a885701ea 0x1e7413684fd0b5e 0xec41d983bb0772 0x57c0ae879f011a)) (q (w 0x1d9c063807d0f16 0x1dd435a803b0e0a 0x1e74136859e8297 0x119434a82190776) (w 0x1d9c04c8b0f011e 0x1dd435a803b0e0a 0x9243e086948133 0xefc103808d07e2)))) (q (q (q (w 0x52c38e82030202 0x1f43ba809906e2 0xec3828767018e 0x88c11340998d6a) (w 0x8e41bb818f0086 0x189429585d51616 0x80c2a985550aa2 0xc2c010807e8087)) (q (w 0x31c2c78a1d082e 0x203c2e08207008e 0x11e10185590afa 0x13142bf89530515) (w 0x52e20983d70bbe 0x7d408d80b10939 0x159a08dc79d0eea 0x640cc81550866))) (q (q (w 0x21c1bb84f10622 0x15fc2ea861301b2 0x24cc2e188430a8a 0x21e12b80bd015e) (w 0x15f4585810105d5 0x1ad410c8017003e 0x1e2c367811b04ae 0x1d9c05e877500fa)) (q (w 0xec38280990ce6 0x2c3a03ec0990356 0x1f603e808f026e 0x166c28a829508cd) (w 0x105c3e285df098a 0x106426681aa8237 0xf7c256832508c6 0x2064334866b06e2))))) (q (q (q (q (w 0x19b420a85d50c02 0xec41208a32826f 0x59e33680e302bb 0x144c0f181bb0739) (w 0x53a0c7c40d0566 0xa6c1df85cd0166 0x9a20a7c101076a 0x17c31840398072)) (q (w 0x8f40f2807506aa 0x20642cd85d5058e 0x29d407683e30b9e 0x13e427e8adf0492) (w 0x79c335866d0cd2 0x1c01c803b0cc6 0x5d453a405f8cce 0x1314412865700ee))) (q (q (w 0x53c0ea803900be 0xec00381e70cc6 0x14043338a330762 0xdc40b3866d07de) (w 0x17e32c866b0cd2 0xb7402686f114c5 0x28cc1d884fd04de 0x44412540758cd2)) (q (w 0x1d4262813706aa 0x195c1df81d501da 0x19a41b885e501ea 0x2040b3866d07de) (w 0x17e32c866b00be 0x17c03ac20d03cd 0x28dc331405f8cda 0x19ac1f7803b006a)))) (q (q (q (w 0x28cc02f81670cda 0x8ac22d81208223 0xf2c2a983330c4a 0x196404087e9124a) (w 0x19a41dc83b30cde 0x1a24088865f07de 0x17c0b3866b0cda 0xd414e80308223)) (q (w 0x125424d40358012 0x113446880970b72 0x9bc27e83231466 0x19a43338121826a) (w 0x19b408881d5006a 0x28cc1d8866b02ce 0x30c04b413580be 0x1bc424a81ab012f))) (q (q (w 0x28cc09a804d011e 0x17c08881d5006a 0x1d433681670cd6 0x1d433640358cda) (w 0x8c42c812c809b 0x3c4258405f8362 0xda203ac1b101f2 0x6c401180f100ee)) (q (w 0x48c02440778e7a 0xbec0c740f181ee 0x4460d880f98386 0x154c16180d50261) (w 0x7a4152816d0b2a 0x154355800705ae 0x3b401d87290e7a 0x6c4011820f14ea)))))) (q (q (q (q (q (w 0x1d7c519811101c6 0xa1a06ac035077a 0x17c1be40e3857a 0xfcc1598075011e) (w 0x17e01180070362 0x191203ac5b30361 0x1a43b3887701be 0x1d404786f1092a)) (q (w 0x1c355805f0072 0xef401181b10e7a 0x100202fc0351466 0x174412e8a230292) (w 0xc5c17a82590a52 0xefc2a883350b26 0x9405d824f0f62 0x1abc3be86cb0e5a))) (q (q (w 0x924301816480eb 0x1d843d884030aa6 0x1bfc10186af0202 0xec403a803b01e2) (w 0xdc41db83c11466 0xd435780bb0ede 0x1792088c05f0ec2 0x29d4076804b1132)) (q (w 0x1c012815d0072 0xdc43a28a330076 0xd435780bb0ede 0x17c08887170ec2) (w 0xac415583068073 0x1abc0cb8421052a 0x17c08887170072 0x38c12485208073)))) (q (q (q (w 0x262c13d405f8836 0xdcc02f87871446 0xec396807504b2 0x154c2c2877d045e) (w 0x2ec3d885510b26 0x1abc38b876f0ec2 0x17c2e2878680eb 0x1ec42a885930202)) (q (w 0x1c5c3b787610176 0x38e18d80f280bf 0x23c44b8495012d 0x1d437f805f01c6) (w 0x1d841e083b70d5e 0x28cc1d8803501aa 0x3c4012405f8072 0x154a02fc05f00eb))) (q (q (w 0x2264196891f083a 0x83c21a810701da 0x1e1c3b787610076 0x1d843a28120812f) (w 0xec407c8197012e 0xd406a86af00be 0x14d2071c0391466 0x272414680ed0492)) (q (w 0x1bfc07182ab1226 0x1d8401a8197012e 0x17c07c80d50d5e 0xd603a8a330072) (w 0x157201cc65d0ef1 0x1bc202fc76d15aa 0xdf43b381e50196 0x13142cd8aad058e))))) (q (q (q (q (w 0x104c53682950bbe 0x1dc34583f1019e 0x6c43af805f0056 0x1d8401d872904c2) (w 0x804051405f8ed6 0x63434c880b1346 0xd8c13e80ed07d2 0x1f7c48f86030b7a)) (q (w 0x1ae42e185bb0176 0xec3c28779033a 0x36a03ac03500be 0x15140c9407786e2) (w 0x3f404bc59b0fbe 0x28e0c8893d0bbe 0xb8c3ba82ff0171 0x1eec421847d075a))) (q (q (w 0x1c5405183550bce 0x1dc36487710d5a 0x1c3205cc04504c2 0x35635280cb82a6) (w 0xc04051847d066d 0x1b243b886ad0e2a 0x2e406a826100ee 0xd542e440b98076)) (q (w 0x19742b684b51086 0x1af206dc261006a 0x1c543bd80e38536 0x3e601a826101b6) (w 0x3e435280450195 0x2e601d80350172 0x1a74216857702b1 0x89433d803b0d4a)))) (q (q (q (w 0xc4a065c6ad06e2 0xcc41c2880708fa 0x32e01d86a50196 0x98406580e30d75) (w 0x2ec01d8b310d4a 0xd402f80750172 0xd340da84748173 0x32e0fe847d0f76)) (q (w 0xc17f85c302e5 0x1dd43788181088e 0x38e01a80cb05c6 0xc043b9854f09a1) (w 0x98403b80e30662 0xcc42a740e3806a 0x17f4022836f011e 0xd402f803b01c6))) (q (q (w 0x247a071c0b900ea 0x18743ef85450112 0x1ab43bd84bd042e 0xd413080db0d92) (w 0x1cac014873881b7 0x17c01d80e301b6 0x2e413b8075006a 0x1bc4516888681c7)) (q (w 0xac13b86b50552 0x4861a688068223 0x11f406587bb0662 0x22e411f8a6c8197) (w 0x1a9413081110196 0xec07180b30176 0x2e403a803500be 0x3fc04b85c28173))))))) (q (q (q (q (q (q (w 0x2ec24782610756 0x1dbc357872d06e2 0x1d405c86cb0efa 0x17e01a805f0076) (w 0x57c10080790125 0x1ec407687211016 0x1f7c34c818d12ea 0x2f42e182190b7a)) (q (w 0x1b4c384819d0d72 0x8c01a87790f1e 0xd542f3407580be 0x24e58580a31062) (w 0xbfc1a782f30ae5 0x32c17183010be2 0x1ab437e80930e2a 0x8c03b86c90ee2))) (q (q (w 0x3e413b80da8127 0x8c01a80650126 0x126437940938102 0x123c2de810107de) (w 0x95c03c86a10dfa 0x7a04bc0810046 0x404213827f0d82 0xd8c247821507ba)) (q (w 0x11a05cc3710b7a 0x203c0b581910672 0x1bf438a8b0b0afa 0x11e05c86c90ee2) (w 0x1ab4351858d0cb9 0x7a023c0470d42 0x1b0c37a872f06c6 0x7a05cc6a50e56)))) (q (q (q (w 0x1c2c065c6d50f22 0x25d206dc363096a 0x1f7c2a283ff0112 0x12f4263861d14da) (w 0x36c36486fd0ef6 0x1ab445c838a8113 0x2e40af80890d42 0x24c04b804704ee)) (q (w 0x17c01180350102 0x64c053404780ea 0x1c5c2c9853f0fbe 0x40407f85f30b86) (w 0x20412b8179023e 0x1bfc1b8848f0716 0x1df43b786af0f0a 0x8c01a80470d96))) (q (q (w 0x29c092404780be 0x1dbc56884b50b86 0x2ec01d845104ae 0x1abc3c28025027e) (w 0xd4023805500f6 0x15615a842e808f 0x35a02bc05700b5 0xc5c29d80a908ee)) (q (w 0xdb41b9833905de 0xc2c1d582590826 0x150441e85930baa 0x15542a88611127a) (w 0x1e3c390827d0202 0x26c01d87370da6 0x17e35c87790176 0x24015810908c1))))) (q (q (q (q (w 0x26c34c805f00eb 0x1de43b586b90176 0x1a9405d80d480bf 0x2260d8803b008a) (w 0x24e14e812106fd 0x1e2c3d8811d0145 0x98437882930d9e 0x1bc4149871d0176)) (q (w 0x25e0d880350c42 0x5f43ba40938126 0x2ec051835506fe 0x1b243b886ad0e2a) (w 0x98401a81b10126 0x177c2cd89de8127 0xd8425f8191052a 0x98423e87bb06aa))) (q (q (w 0xb3c05d8380814f 0x2a60d880a7070a 0x24c05480a70601 0x24ea049c0350362) (w 0xd5c2cd87b9069e 0x16c22485df0bb2 0x252054c2610142 0x2ec054810b00de)) (q (w 0x1be0d880351576 0x16c04ac4310971 0x2e638d87230142 0x6c405c838103a5) (w 0x74c59840b984c2 0x25a06dc1b10176 0x24c06d80b900de 0xd4023805f0112)))) (q (q (q (w 0xeb4010800080df 0x5ec421854101fa 0xa6c2c98597019e 0x1c543bd80a31446) (w 0x1bc36487710d5a 0x224130809301b6 0x11c01a805f0362 0x13141b583d08003)) (q (w 0xfc407a8a6d128a 0x1db414a835e80df 0x1bc3458055085e 0x1ca43af86ab04c2) (w 0x1be00482e50076 0x14a044c2610435 0xfc408880cf052a 0xac02a867b014e))) (q (q (w 0x10bc33d40538112 0x1aec0678217052a 0x2243568053047e 0x1bc00482e504c2) (w 0x6bc1b740538056 0x3bc022808f020e 0xec00080530bfa 0x601a804700be)) (q (w 0xbfc3dc88fd06ad 0x4043d888410aaa 0x17e35780538176 0x1cb43c282610ec2) (w 0x2102037c76f0076 0x2ec08087b106b6 0x24e3b0877f0d5e 0x24c0378621112d)))))) (q (q (q (q (q (w 0x98402380350e2e 0x1dbc01d872d0f0a 0x224357406f8002 0x1e143b0804700de) (w 0x17ec01d80010e5a 0x1be14e85f08003 0x5dc21b81450f2d 0x4044ab83d905fe)) (q (w 0x101a044c7790d72 0x4042cc83d90746 0x1e7437886b9002e 0x1c2439080bd0112) (w 0xd43bc878f0da6 0x40328023008e 0x25e087801e8113 0x1b0438c81c70d46))) (q (q (w 0x3c35d40b98de6 0x2e402b83810d42 0x20403280350112 0xd1c067400f8002) (w 0x165c01382790a82 0xb7c11b8235035a 0x25d4418884301fa 0x28c1aa89b50bce)) (q (w 0x1dc435686fd0e2a 0xd4040800f0d92 0x22400080650046 0x17541b585a4801f) (w 0x145a044c4130296 0xfa40c682bb06f2 0x154434c85d50826 0x1de422b87b10136)))) (q (q (q (w 0x1cdc39080bd0d72 0x67a051c0230e12 0xbdc10485ed0862 0x104c02d836d07da) (w 0x20f42ea830b0756 0x1544308893d0f72 0x1a843d881010aaa 0x98c38086fd0de6)) (q (w 0xd2c38140cf84ae 0x40402985550c22 0x1bf437986a10f62 0x1ee42154053819e) (w 0x1ec4080855505e2 0x38e23e888e81b7 0x1acc0e485d3010d 0x36c3588abb0526))) (q (q (w 0x8c02980cf0172 0x104c00c8346810f 0x15fc2ea80d9046e 0x170c42180fd0a8a) (w 0x660d689571456 0xbfc03785d30ee5 0x1dc435687150032 0x33c02980870d92)) (q (w 0x14e01180350102 0x242c11683110489 0x364209805b0856 0x15142ea861301ae) (w 0x6b449985c31086 0x14c0514087817a 0x3c0008047006a 0x1294245818c80a7))))) (q (q (q (q (w 0x24f42ea83550826 0x1ec408081f50aa2 0x1c843ce86b90de2 0x13c2051c7790e6e) (w 0x7d43dc8355126e 0x4043788555127a 0x1bd435087050f62 0x19ea06bc6fd0de6)) (q (w 0x36c1f8823f0ad6 0x8c06780d70172 0x278402e40b987d2 0x1bc417f81f50be2) (w 0x1c543ba83010032 0x1b243b886ad0e56 0x33c06b80890172 0x11c01a80810146))) (q (q (w 0x14c00780010046 0x8dc0e7808e801f 0x16642be84070a4a 0x1b4c38486b9002e) (w 0x6603287790f1e 0x28402d80950e05 0x1bf4053870b0152 0x16c0b140538046)) (q (w 0x16643dc8541101e 0x1b3400f405d8b2e 0xa4c24a809b0f12 0x29c02e401f811e) (w 0xbfc037801f0a4a 0x25613b8023010e 0x269445b836b034d 0x8042a685c30c3a)))) (q (q (q (w 0x29c3bd82170036 0x14c04a86c90d5a 0x11c01a80810032 0x19400782770046) (w 0x27404740198002 0x101c1d182368037 0x1bc400b85990afa 0x1b4c384879d0d72)) (q (w 0x19401a87790f1e 0xbc15040178102 0xb040c183050066 0x110a017c2b508de) (w 0x1c0c017805d0342 0x26c24886f10d02 0x1be437e86a10e0a 0x2040238065006a))) (q (q (w 0x3c00c8017019a 0xbc01640338002 0x1214047402d936a 0x26d43dd802d12ea) (w 0x46c19d835507b6 0x17c417283f107d2 0xb6011808705fe 0x25d2029c0cb0d75)) (q (w 0xd541ed8385136a 0x14c08d833b005a 0xfa413b83ef07e2 0xc82016c0230112) (w 0xc2c51d83430042 0xd540d6868d136a 0xfa408d89ad005e 0x1763a087710d92)))))))) (q (q (q (q (q (q (w 0x3b449e811d12e9 0x1bc402e8899043e 0x1d0435687750602 0x5c0198089005a) (w 0x11c01a8081019a 0x4032800f0046 0x4a415740178032 0x1bc1828351051e)) (q (w 0x126437a4019853a 0x8044a781ac805b 0xa74037838f05fe 0x84a019c257017a) (w 0x6b4047802103ae 0x17543ef884305b2 0x1e9435c805b0bbe 0x1c2439b80bd02be))) (q (q (w 0x246202ec2770046 0xab407380ed13da 0x26c3ef8681123e 0x16c04086a10bbe) (w 0x8c01a86f5005a 0xb600b800f0002 0x1cbc07780970d49 0x2b6404ac2570d86)) (q (w 0x2f413b8035003e 0x23a00fc2570046 0x1bc00f409795b2 0x2f412b808705fe) (w 0x11c01a805d005a 0x5c00780010046 0xb656d86f0803f 0xb43ce405d8e0a)))) (q (q (q (w 0x2540af8052805b 0x95c04483ef07e2 0x7c02e80bd005a 0x40118047006a) (w 0x7e00b800f04ee 0x1dcc016c495012d 0x8c02380350066 0x57c00086fd0ef2)) (q (w 0x1f6454988168067 0x1bc444c81f50556 0xcc3ba83010112 0x1cac12b80bd02be) (w 0x7c3a087790dfa 0x11c01a800f002e 0x24a007c0010046 0x8c3b7871700be))) (q (q (w 0x1e1a00bc6ff04ae 0x1a3c14a88d10582 0x4e41e489b50b8a 0x1cb435787b10202) (w 0x1c5c00b889701e6 0x95c05e876f0e8a 0x6a00bc0230dfe 0xb6200dc29d03a2)) (q (w 0x23c00fc5250f56 0x1abc00d877f092a 0x1dfa00dc6ff0046 0x1cb40af8019005a) (w 0x1e1437f87450036 0x68c2f84019806a 0xf644da82ff02ee 0x1a3c445885712ae))))) (q (q (q (q (w 0x1abc05e82570ede 0x60c0d189b48037 0x12c4ba897d060a 0x1abc00d821f01da) (w 0x225c28f80f30e5a 0x95c05e80170032 0x3c3a287850dfe 0x40118047006a)) (q (w 0x23a00bc07b001f 0xd6200cc4950116 0x15fc17e82350402 0x2bc01e85c300c2) (w 0xbfc1828303069e 0x643bf829d00de 0x4cc01280f70092 0x1e1412b80bd0e8a))) (q (q (w 0x8c0078451002e 0x601a80470002 0x444b80f30049 0x8a2000c00f002e) (w 0x3b433082b50056 0x170c3ef81310f62 0x199c03b865d00ca 0x26c32b86690cee)) (q (w 0x822007c001006a 0x104c1b683ed145e 0x175418583550756 0x210449e87b9107a) (w 0x1ec408085550aa2 0xac02a40178a02 0x8d426282e88033 0x202c1488201014a)))) (q (q (q (w 0x197c03c82f101da 0x5c33082b50032 0x19dc333866f001e 0x26c32b86630cd2) (w 0x3e00080350cd6 0xa54124830900c9 0xc7418f814d05b6 0x3fc07d80210cc2)) (q (w 0x269c09887b1075a 0x166c3ef88430c4a 0x16f42ef85d50bae 0x3c33c83ef00b6) (w 0x19dc32d866f006a 0x433586630cd2 0x195c1f489ca801f 0x19840808225128a))) (q (q (w 0x43348371006a 0x660008659071a 0x6e32d866f0a45 0x24340c2817f02d1) (w 0x84400d831d0082 0x97c12d821d0486 0x2cc33b865b0492 0x196406280c10102)) (q (w 0x265200dc0010cd2 0x105c25f85df052a 0x11f43dd835506c2 0x19dc01a80190036) (w 0x19fa00cc0010cc6 0xdc426382ed0bd6 0x1754300884307de 0x1d432b402b80b6)))))) (q (q (q (q (w 0x6c02b82170cc2 0x20400c86790056 0xd43368157001e 0x115c33b86690cb6) (w 0x433586590cc6 0x20f41a483aa801f 0x155400cc7b90a56 0x13a40df85528037)) (q (w 0x2043f48101002e 0x19a401a866b0cb2 0x19b401d865f0cee 0x4007815f0cc2) (w 0x4cc07480f6802f 0xaa00bc00f002e 0x115c33b865b00e2 0x86432b80170cf2))) (q (q (w 0x19a432c80350cda 0x3c01d865f0cd6 0x2a0c0ed402d8002 0x8407686610426) (w 0x210c09887b1075a 0x16c2ef85d50fbe 0x195c01685b10043 0x19ac32c80810432)) (q (w 0x197c00b86790cda 0x19a401a800f0076 0x15dc32b400f8002 0x19a401a809b0b7a) (w 0x19ac0ab866d0cb2 0x9d43fc40178002 0x20424886f10ce2 0x198c33980170166)))) (q (q (q (w 0x175a00bc001001e 0xb61f7805b049a 0x19a401a866b06e2 0x19dc263800f0ce6) (w 0x19e433681570002 0x5e0008663002e 0x33406d802f0cc1 0x195c310865f00f2)) (q (w 0x19dc33380350136 0x198c0ab866d002e 0x19c437886590cd6 0x400786730922) (w 0xbc3108080805f 0x19cc24886f10ce2 0x2d02017c001001e 0x197c03c8407039a))) (q (w 0x166c2bf86710062 0x196402d85df0922 0x19cc33480350cd6 0x19e400b8663001e) (w 0x43368001005e 0xbc00103ce 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644243481),(1,15975668589031089176608),(2,1425561),(3,16711606407),(4,124257364795506),(5,16979828791),(6,1040428282691117195),(7,16644923544),(8,126456722931745),(9,7158160957746667634802),(10,1121530462466408600),(11,16644571288),(12,1042382087327481035551121268758),(13,710614156798999121878155976726),(14,623996740063539188497021026335),(15,4766829299326549916224033975959583),(16,1695026795215254386986738404887281123648012310),(17,1491030),(18,12886147105),(20,309519770017737215563647942678),(21,20771641890459601515178760084308377632),(22,2535588437306138365268743164674080),(24,579425760603833660335813566555),(26,1245273),(27,849264650346164774728439889952),(28,103372307702606537484328982),(29,1581239),(33,214770315859922824072605582366658976892848930784739350),(34,15503646784),(38,10200817688),(39,2332739577330310856679650824142879),(40,1099002566376079474),(43,309514329630174497402702463008),(44,8338757084265414074482),(45,12987070831177367224352),(49,129205166907537),(51,69517846773262505013010464),(53,9298194897145512566875),(54,309512515282083774287235506198),(57,3549661868815204458824508392079386),(59,344385862230143264171385650368692571340822),(62,1121524963028582497),(63,2028471242300489109506482273075206),(64,12215058455),(65,139104932790464),(66,16980222128),(69,9150454355355323596952),(70,1135035756072149085),(71,1425454),(72,9664471073),(76,1053948425945301089),(77,3579078226246335963158),(79,1139547610627752038),(85,824242854582894622),(86,9150404801458388541468),(88,616564870321618862551986053211),(90,96723400680084068257685536),(91,284753715345052498618726211606),(95,614076294639919340379128987678),(97,9187537021625597018226),(100,12886179873),(102,12215058583),(104,29318849468124207614500886),(106,569510453373242108424310956054),(109,164715609056293214607369159134857245483030),(110,71031550085839608140054642),(111,15772483729),(112,2515266397298923009770605854867484),(113,1139547060939047088),(114,15839133841),(117,1042415336882693115867868577814),(119,12886179904),(120,12953255969),(121,128655813894240),(129,1925309),(130,11879030814),(134,12483518599),(137,7121294476901817786401),(138,16711999677),(139,1058472917837668522),(140,16980123763),(147,37782510941170765541007391),(151,10470162465),(156,26296534919090934823247901),(157,1121525515335245999),(158,128655746220065),(160,1059735010793124028277760385050),(161,1116995523670524024),(163,29319808829440770670043161),(167,3711990470286728560539865455001631),(168,8338887688651923308658),(170,14315123814493904920648),(173,1032479775902164654429017956383),(175,16980123835),(176,47150320839994852866514966),(182,1032495794575179479080858001434),(184,1053969871657287795),(189,19647258430245742634549270),(196,69520540358245166288535687),(197,16980123804),(198,138555109081181),(201,29233222134314316329594321042099601097795785900042),(202,1139547610694648002),(216,1523798),(217,3914940843157395123115444261830678),(220,126459005329455),(222,139101241467037),(224,262729393459079590550726792921093025030168),(225,139104932823154),(227,837755300718526519),(229,12550791195),(236,576916632556178036795283791910),(238,136355147202680),(243,105563317084184),(245,9335174024061106192498),(247,106115489980449),(252,15570837664),(262,106113073422369),(264,100617327632498),(268,29319808829440772280672285),(274,29319808829438023770046493),(280,30908242676918713102727459530913218592),(287,16912195614),(291,4685689757393953241241532473016346),(298,1925265),(306,138555109113945),(307,940939013525403961419945697309),(320,7708093146764150929878369727389722),(322,100061598179351),(323,139104932561010),(324,704571),(325,134154512908402),(329,11677876254),(331,106114616606750),(334,129208120270962),(337,9298280509520709828655),(339,138554170458236),(340,128655142739998),(348,139104932946146),(356,138546787590233),(359,128658297012282),(362,15436472410),(363,7158178974345475440754),(364,86445095972907320600690719),(369,15705333875),(371,10588976087196683132960),(374,19109802627395240610011181250072821792),(376,1349350269887736214376938461898709597021224982),(380,128658296766492),(381,139104933027954),(384,15705358426),(390,3166841946426044148029137236295895989476368410),(396,136352797950119),(401,136905641074802),(403,136904701657289),(404,15772016785),(408,15436898419),(414,136351924822074),(415,138553901154351),(416,10469466139),(418,7651115055),(425,1121523315305521266),(433,284755528844466903997535723542),(439,128658297061440),(445,129208120066162),(450,15705358366),(451,136345482371159),(455,1135043460707270770),(467,107214867447922),(481,138555109695602),(483,139101241475229),(496,1058449279075934322),(510,10738704529),(520,29319845736440270149992480),(528,846779546498056307),(530,15705358563),(556,11812552857),(558,11812470929),(562,106114617417881),(564,2535585955985303265378411156332566),(565,1139513522277179507),(575,136904970133680),(582,12618437700773613142038),(587,213862125977646),(609,12765583798204147130397),(616,1425511),(618,16711999683),(626,16978944030),(644,1116998272918429726),(655,15705358432),(663,3514655),(664,3547451),(673,3514649),(674,3547417),(675,106390084357094681826557981),(677,3416349),(680,3383583),(683,1116998272918749241),(689,138544975421470),(692,128655075106870),(693,16980344989),(694,284755528844462396549617623062),(698,9150449853955188408377),(701,29319845686869884500394006),(703,3547447),(717,3547457),(718,15772238001),(730,16711999569),(731,96718677800160054364004384),(734,284755528881373903497283764246),(742,3514715),(752,1035927976699158551),(753,102265050619931),(754,27808651527870649867649046),(760,571996609764109550677930729494),(766,12281446447),(784,15503646895),(786,3416445),(814,12618090910408166268950),(840,299610809352780439751368302624),(888,1425515),(980,1035907085977903135),(983,12282355847),(984,10551947470165694996502),(995,2892063),(1007,3547423),(1012,86441553801713007995387935),(1013,708131022280062442320593084447),(1022,1925295),(1025,1053968766440915078),(1031,3514721),(1036,3383643),(1048,3383607),(1054,3449175),(1061,11812593803),(1064,136351656386614),(1073,106115490054319),(1087,1035891143059628115),(1095,136355281420464),(1099,15704899680),(1100,16912711773),(1128,14228791490),(1134,129205167063215),(1148,57128644878783260614418486),(1151,1396207697464320022),(1167,10551929440923711389721),(1186,29319845736440270149648410),(1194,16926990841650492131721238),(1196,16712040649),(1200,1900719),(1210,10551929453568162258970),(1234,12618009843415447429145),(1240,15772434637),(1253,139103993299101),(1254,29319808829428677921341469),(1266,15839396015),(1294,12617969311018801094687),(1295,1121515617918664857),(1313,16980541628),(1316,12886081569),(1333,15975290227836303171606),(1336,16711999696),(1344,139104865796271),(1347,837755298839748666),(1349,138548934877277),(1352,1058470170803527855),(1358,15772434607),(1372,15772025007),(1373,129208119345182),(1389,1532079),(1392,114909770907800),(1397,9150404784419448447030),(1411,127001244287006),(1413,11437499272096421175318),(1415,15705358383),(1422,16980582593),(1453,869298093920878737),(1467,136905574113464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2074840 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x195c12481c110c5 0x19b418c82190be2 0x19c40fa81e10cd6 0x19a401a84910de2) (w 0xb8c32f86730cee 0x40408659001e 0x36a017c0170076 0xaec33082cd0492)) (q (w 0x7d4017867702be 0x86432b80810de2 0x19a432c80350cda 0x197c00786730cd6) (w 0xbe00080170076 0x2b6c2ef8a6b0cc1 0x204017867900b6 0x1bc4335866d0cb2))) (q (q (w 0x40078673006a 0x1bc2017c0170076 0x400786730116 0xbc09980170076) (w 0x3e14a817a8003 0x166c16182951485 0xa1c080800e802f 0x177c209876f0e2e)) (q (w 0xfa400a8249002e 0x401a82fb0386 0xcbc0a882fc801f 0xdec19382e10656) (w 0x234200bc007053a 0x29c45bb802f8646 0x1c5401487228067 0x1c542da856c8053)))) (q (q (q (w 0x37a01ec0b70e2e 0xf43ba8647089a 0x188404786f100d2 0x6c405d8001006a) (w 0xb3c15c8028807b 0x2a7418040418662 0x1060208716808f 0x2dc3b9804709a1)) (q (w 0xd401e83310082 0xf60d880bb0002 0x225c3ba80310f3d 0x5c00786210de2) (w 0xb3a00bc001008a 0x1ff415340458ffa 0x16c20983e90386 0x147a024c001006a))) (q (q (w 0x1f1c024404b8ffa 0x12c16a80bb0f62 0x6c405d8017008a 0x3c093833e8093) (w 0x12543bf87730e36 0x5c024808f0bfa 0x3e01e81b10176 0x94448f80ff0325)) (q (w 0x1c642cd87df0a8a 0x170c379870d0d82 0x5e05d865d016e 0x150c29785930325) (w 0x25542be883101fa 0x1c5412882031616 0x1b243b8872b0dfa 0xa00bc0bb002e))))) (q (q (q (q (w 0x354396400391fe 0x9bc1d38032807b 0x79455c40498002 0x1c8c24a8231011e) (w 0x1c5c16787150e36 0x147c02d82a68097 0x15442ea81f11572 0x14e01a82d50f62)) (q (w 0x23c24a80670545 0xf40f5804b00a6 0x9bc1d380bb0092 0xd40d8800f002e) (w 0x167423f400f8002 0xd3c1a6844105c6 0x5e0008a71089a 0x23a01ec06b0b79))) (q (q (w 0x5c1988adb0372 0x2b6c0074049801e 0x1dd40a386948097 0xa7416b8345112e) (w 0x1bc401a8009000e 0x26000808f09aa 0x24029c26f0065 0x124007804b09aa)) (q (w 0x3340c440098002 0xf8406e803f06a2 0x6a4031895908ea 0x26c34984810206) (w 0x1d343bf87730176 0x23c58784950eca 0x3c01a80090096 0x652004c0010092)))) (q (q (q (w 0xbb411f8105010a 0x1aa400086f10d6a 0x1aac35686af0d3a 0x3e2168621006a) (w 0x2c2c11a80e1046d 0x166c2bf82c3058e 0x16f41b185c307de 0x1a840408251134a)) (q (w 0x1ab43578371001e 0x1aac358869d0d4a 0x23a007c009006a 0x1acc1c28495153a) (w 0x3e004800f0662 0x177c2cd84e5058d 0xfa400a84130492 0xc435d82fb0386))) (q (q (w 0x2aec3578001006a 0x400786ad00a6 0x5600486a50d52 0x541c287fd0525) (w 0x260128009001e 0x1c5a007cb1d0001 0x158c2de40158052 0x11fc0b840258d5e)) (q (w 0x113453881fb069e 0xc600480010053 0xe7c095810d030d 0x11144b083530736) (w 0xd3c4688ae1038a 0x4540fd81f90946 0xe9c000844d14e2 0x1f43c0403f8076)))))) (q (q (q (q (q (w 0xec56d86f10186 0xc4004803f0002 0x1dfc01e87728063 0x11c05b8024807b) (w 0x7d40ef81a10082 0x2c7401e8495011e 0xcc40118001006a 0xc4004803b0102)) (q (w 0xa9c05884a2804b 0xb540ef8ab90376 0x1ea201ec1fb163a 0x2c3c24a848101ca) (w 0x7ec01e808f0526 0x9400080090062 0x940788008804b 0x40454886608013))) (q (q (w 0x962088945064a 0x26c41f781950cf1 0x12440478673004a 0x19b43338001092a) (w 0x19a433583710cb2 0x5c3388331006a 0xa2a00bc00903ce 0xc8c1a983930476)) (q (w 0x9bc1a788d1088a 0x24333803314e2 0x600b8001089a 0x124404787fd0ce5) (w 0x240008671092a 0x19840af86788003 0x19a42de80b707de 0x196410680810cd6)))) (q (q (q (w 0xec004866d006a 0x8433c40178002 0xd432c8081001e 0x401d865f0cda) (w 0x2433580170cd2 0xb62000c009009a 0x11344b040098036 0x7c40d28116801f)) (q (w 0x43108004802f 0x31c03b87228037 0x1b042ba86f30056 0x1c5419e87210e1a) (w 0x31c00440218046 0x155441e848c8013 0x2606382d90012 0x1afc17688f90841))) (q (q (w 0x50c1dd80090dfa 0x1422b8021035e 0x6c011842d0002 0x31c03b80148013) (w 0x1c8438685750de6 0x560118715067a 0x141dd81a10285 0xb2010c0230002)) (q (w 0x11ac385402595d6 0x1bf43828371004a 0x2400a80210046 0x2600d8001000a) (w 0x123441e80190071 0x72c0984019907a 0x2406380190aaa 0x400280230042))))) (q (q (q (q (w 0x1792004c01b002a 0xdc4080878f02aa 0xe1c1dd83b9018e 0x1dea00ac28910a2) (w 0x1cac2cb85b7016a 0x31c05b80190ef2 0x15ac38540198512 0xbb4015868107d2)) (q (w 0x1c2435f8371044a 0x125c00a80190dfa 0x400281c908ae 0x2400d8289085a) (w 0x1fa40758554802b 0xe1c063820306e2 0x1c2a00cc28910a2 0x7c40128681078e))) (q (q (w 0x1be43828371044a 0x782010c2890dfa 0x94c0f885f10632 0x31c05b87790e56) (w 0x5417180190042 0x6c1448001000a 0x106402740098012 0xe1c00c820306e2)) (q (w 0x400281c910a2 0x7c38b80b70512 0x1dbc000800508ae 0x563b086ff018e) (w 0x7e0008adb0009 0x7c38b8019016d 0x155c063801505c6 0x1dbc396801b0dfe)))) (q (q (q (w 0x1400780090ec2 0x272c33d40098002 0xbb41f4823f07e2 0x1ab434e842d08ae) (w 0x2435786ab0776 0x6656d86a2802b 0x110428481d90d41 0x78418c81770552)) (q (w 0x54171801903e2 0x400286b90776 0x3c00486ab0d5e 0x1172004c001000a) (w 0x240998a4903ee 0x11a2004c001000a 0xeec13286b9018e 0x2a74002401590a2))) (q (q (w 0x6600483310002 0x53a010c3ef029d 0x9618082a7011a 0x843cc809f1501) (w 0x1cc43b9887f0e36 0x2400080050d66 0x287a010c1b10032 0x945408083010a)) (q (w 0xdbc1c2875106e2 0x842488045008e 0xcc4000800503e2 0x147c0d880190012) (w 0x7e00f80190012 0xe142f080c70ad1 0xa9c04181dc8043 0x2dc23483b10776))))))) (q (q (q (q (q (q (w 0xb3c18083850042 0x7c00c80090046 0x2b6c00c80090a3e 0x24200cc001000a) (w 0x4200fc01904aa 0x2400f813d0922 0x95428f40118032 0x2400c80111492)) (q (w 0x1c2c3f487228013 0x2a2c4a240118ef6 0xdc437f88510232 0x66004803b0046) (w 0x31c0d98a870bc9 0xec01183710032 0x1c5200cc5e30012 0x6437e82850366))) (q (q (w 0x4ec0fa88dd0bc6 0x2401d800108ca 0x4232812e8033 0x2400c8329003f) (w 0x251400a833c8033 0x25d200ac02306e2 0xa1438a877b0086 0x5436487710dfa)) (q (w 0x178c01481191132 0xec01182bf01a6 0x24000846501e6 0x68421040158032) (w 0x2401d80150556 0x5408981ee802b 0x64004800101e6 0x218a00ac001000a)))) (q (q (q (w 0x6ec0db888f04da 0x400281f508b2 0x5600480150033 0x7cc5ad81b708b1) (w 0x40028133003e 0x17340f68140803f 0x19ec1b883410986 0x1ab435084650d46)) (q (w 0x2401d80230d5e 0x8e0008005002a 0x40028015052d 0x26004802304ee) (w 0x214414c83f100e5 0x178c00080050d02 0x1a641dd80da802b 0xc32011c0c7015a))) (q (q (w 0xb142bd816f0f1e 0xfc410c80d104a6 0x164c01181390532 0x25d42a985510a96) (w 0x6c40048015018e 0x94c09c40158bc6 0x8e37e868d0ef2 0x1bfc2ab81390d1d)) (q (w 0x560d88023002a 0x8e37981c70e41 0x3c00d80ef002a 0xe3a00ac001000a) (w 0x1ebc1e1884b0026 0x1ff454081f1084a 0x400280138012 0x1641088802804b))))) (q (q (q (q (w 0x1ff40f884251096 0x400280090053 0x94015c26b000e 0xa640b0402d8002) (w 0x2ae40cd802105f2 0x7c4000800508b2 0x1400a802d008a 0x5607781b10002)) (q (w 0x2010c01b0049 0x9ac00380090052 0x4002801b0042 0x177c2bf8002800f) (w 0x31c005872300b6 0x1bcc3868575067a 0x6c400080050e2e 0x56a001c015000e))) (q (q (w 0xa6c039400b8536 0x400287a5031a 0x2c00840218202 0x242ef85d70fbe) (w 0x94c178400b8362 0x16c3858791018e 0xfbc17387e88023 0x9639c86f50e6e)) (q (w 0x1fac14d815b0aa5 0xa6004885104ca 0x2c01480110041 0x9408081b10012) (w 0x400281bd0362 0x1e1a005c009074e 0x155c063806d037a 0xc005872d0dfe)))) (q (q (q (w 0xe9c0d88001000a 0xe0048015000e 0x105c185802700fd 0x203c1d68a1d046e) (w 0xdc1fd80fd1062 0x1a440bd85930b32 0x2e129829b0b6e 0xe1c00581bd0ef5)) (q (w 0x1bf414287150ef2 0x1cac36487710ede 0x5400080050006 0x1c0d88009074e) (w 0x400780048007 0x142008c0030017 0x6ec21289e5005e 0x140f884591572))) (q (q (w 0x5600483a70002 0xe00380030022 0x2924064813307f9 0x2fa001c003000f) (w 0x1abc352829907e2 0x79400680aa8023 0xa644e68011048e 0x4002867b0682)) (q (w 0x1ae41dd86ad0d4a 0x6f435d400d8d5e 0x3400d850900ae 0x1aa43528001000a) (w 0x1ae41dd86a30d5a 0x3600186af0362 0x142402b8a810d75 0x4002800d0026)))))) (q (q (q (q (w 0xeec35186ad0d4a 0xc35781b10d72 0x1e0058003800e 0x1c00a802b0001) (w 0xb2410c40038006 0x1e385869b0f4a 0x154c14f820102d9 0xeec3f48699003a)) (q (w 0x6c4003800910a2 0x25d413386808017 0x1f7c29888190c4a 0x16c2ef85d50bae) (w 0x1e0d880070016 0x1dec4ba87c70a8d 0x1c37e868d0ef2 0xec0d880010132))) (q (q (w 0x5c01180f30bc6 0x400284650316 0x7c00c80030076 0x62c35d40078006) (w 0x1ab40048b0704ce 0x4232867b0d46 0x38c14086ba8013 0xf941928009070a)) (q (w 0x14c440c862503ea 0x104c2ef85d50bae 0x19ec1a083bb07e2 0x1ab435184650d72) (w 0x400280070d5e 0x1e001801f0362 0xf40008005001e 0x1c0018001000a)))) (w 0x800515b6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h59 h61 h86 h90 h95 h103 h120 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2074840 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1235,Z2355,Z3833⟩,⟨(R Z403 u71 71),(R (R Z1471 u31 31) u61 61),(R u120 (R u86 Z2783 86) 120),Z3944⟩,⟨Z634,(R Z1769 u39 39),Z3177,Z4042⟩,⟨Z961,(R u34 Z2119 34),Z3582,(R Z4136 u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u18 Z1297 18),(R (R Z2538 u81 81) u114 114),Z3868⟩,⟨(R u65 Z450 65),Z1512,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R Z3964 u79 79)⟩,⟨Z713,(R u98 Z1839 98),Z3321,Z4063⟩,⟨(R u86 Z1051 86),(R u98 Z2160 98),Z3633,Z4165⟩⟩,⟨⟨Z194,(R (R Z1389 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3904⟩,⟨Z525,(R (R Z1628 u31 31) u64 64),(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨Z784,(R u34 Z1924 34),Z3434,(R Z4084 u109 109)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2232,Z3722,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨Z288,Z1413,Z2710,Z3924⟩,⟨Z603,(R u98 (R u65 Z1692 65) 98),(R (R Z3015 u90 90) u114 114),(R Z4023 u107 107)⟩,⟨Z820,(R u120 (R u103 Z2043 103) 120),Z3493,(R (R Z4115 u107 107) u112 112)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R Z2298 u47 47),Z3765,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1259,(R (R Z2377 u109 109) u112 112),Z3841⟩,⟨(R u1 Z411 1),Z1481,(R u120 Z2793 120),Z3948⟩,⟨Z652,Z1799,(R (R Z3199 u61 61) u64 64),Z4048⟩,⟨(R (R Z965 u81 81) u84 84),(R u34 Z2131 34),Z3594,Z4141⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1305 18),(R u34 (R u18 Z2560 18) 34),Z3876⟩,⟨(R Z484 u2 2),(R Z1525 u22 22),Z2912,(R Z3968 u79 79)⟩,⟨Z721,(R Z1875 u39 39),Z3328,(R Z4068 u107 107)⟩,⟨(R u86 Z1058 86),(R (R Z2191 u47 47) u59 59),Z3641,(R u86 Z1058 86)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1394,Z2647,(R Z3909 u112 112)⟩,⟨Z541,Z1644,Z2968,(R Z3997 u109 109)⟩,⟨Z789,(R u98 Z1948 98),Z3449,Z4089⟩,⟨Z1129,Z2240,Z3735,Z1129⟩⟩,⟨⟨(R u7 Z308 7),Z1427,(R Z2725 u61 61),(R Z3929 u107 107)⟩,⟨Z616,(R u34 Z1715 34),Z3087,Z4028⟩,⟨(R (R Z828 u79 79) u112 112),(R u120 Z2056 120),Z3505,(R Z4121 u107 107)⟩,⟨Z1190,Z2329,Z3789,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1277,(R (R Z2456 u47 47) u64 64),Z3854⟩,⟨(R u1 Z423 1),(R (R Z1497 u95 95) u125 125),(R u63 (R u55 Z2817 55) 63),Z3953⟩,⟨Z674,(R u34 Z1812 34),(R (R Z3224 u125 125) u128 128),Z4052⟩,⟨(R u18 Z981 18),(R u34 Z2137 34),Z3613,Z4151⟩⟩,⟨⟨(R u65 Z130 65),(R Z1362 u31 31),(R u55 Z2600 55),Z3895⟩,⟨(R (R Z510 u66 66) u90 90),(R u86 Z1534 86),(R (R Z2935 u59 59) u61 61),(R Z3973 u79 79)⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1903 u109 109),Z3339,Z4073⟩,⟨Z1065,Z2223,Z3690,Z1065⟩⟩,⟨⟨(R u65 Z226 65),Z1400,Z2681,Z3915⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1656 u95 95) u128 128),Z2978,Z4011⟩,⟨Z793,(R u111 (R u103 Z1995 103) 111),Z3460,Z4094⟩,⟨(R u55 (R u7 Z1139 7) 55),Z2265,Z3745,(R u55 (R u7 Z1139 7) 55)⟩⟩,⟨⟨Z353,(R (R Z1442 u84 84) u90 90),(R (R Z2747 u119 119) u125 125),Z3934⟩,⟨Z620,(R u98 Z1730 98),(R (R Z3096 u59 59) u64 64),Z4033⟩,⟨(R u18 (R u1 Z840 1) 18),Z2076,Z3553,(R Z4125 u109 109)⟩,⟨(R u120 (R u86 Z1212 86) 120),Z2333,Z3806,(R u120 (R u86 Z1212 86) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1285 u81 81) u90 90),Z2488,Z3861⟩,⟨(R u65 Z440 65),Z1503,(R u120 Z2897 120),Z3959⟩,⟨Z698,(R u98 Z1828 98),(R Z3229 u128 128),Z4057⟩,⟨(R u18 Z986 18),(R u98 Z2152 98),Z3618,Z4157⟩⟩,⟨⟨Z185,(R (R Z1367 u31 31) u59 59),(R Z2618 u59 59),Z3900⟩,⟨Z518,(R u86 Z1541 86),Z2948,(R Z3979 u79 79)⟩,⟨Z780,(R u34 Z1916 34),Z3412,Z4078⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2228,Z3716,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨(R Z244 u71 71),Z1406,(R u55 Z2701 55),(R Z3919 u79 79)⟩,⟨Z590,(R u34 (R u1 Z1666 1) 34),Z2994,Z4018⟩,⟨Z797,Z2029,Z3467,Z4100⟩,⟨Z1156,Z2281,Z3760,Z1156⟩⟩,⟨⟨Z397,Z1453,Z2753,Z3939⟩,⟨Z630,(R u98 Z1736 98),(R (R Z3118 u123 123) u128 128),Z4037⟩,⟨Z935,Z2089,Z3574,(R Z4131 u109 109)⟩,⟨(R u86 Z1222 86),Z2342,Z3820,(R u86 Z1222 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1248,Z2374,Z3835⟩,⟨(R Z404 u71 71),(R (R Z1473 u31 31) u61 61),Z2787,Z3945⟩,⟨Z638,(R u103 Z1778 103),Z3195,Z4044⟩,⟨Z962,(R u34 Z2122 34),Z3589,(R Z4138 u112 112)⟩⟩,⟨⟨(R u1 Z102 1),(R u18 Z1299 18),(R (R Z2539 u81 81) u114 114),Z3873⟩,⟨(R u65 Z452 65),Z1513,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z3965 u79 79)⟩,⟨Z718,(R u98 Z1841 98),Z3323,Z4064⟩,⟨(R u86 Z1052 86),(R u98 Z2161 98),Z3635,Z4166⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z1390 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z3905⟩,⟨Z529,(R (R Z1629 u31 31) u64 64),(R (R Z2964 u123 123) u125 125),Z3987⟩,⟨Z785,(R u98 Z1936 98),Z3437,(R Z4085 u112 112)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2233,Z3724,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R u86 Z293 86),Z1414,(R u55 Z2712 55),Z3925⟩,⟨Z604,(R u98 (R u65 Z1694 65) 98),(R (R Z3016 u90 90) u114 114),(R Z4024 u109 109)⟩,⟨(R (R Z825 u79 79) u112 112),(R u103 Z2044 103),Z3495,(R Z4116 u107 107)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3767,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1260,(R (R Z2378 u109 109) u112 112),Z3842⟩,⟨(R u1 Z414 1),Z1490,(R u120 (R u86 Z2794 86) 120),(R Z3950 u107 107)⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1800 34),(R (R Z3200 u61 61) u64 64),Z4049⟩,⟨(R (R Z966 u81 81) u84 84),(R u34 Z2132 34),Z3595,Z4143⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1306 18),(R u34 (R u18 Z2561 18) 34),Z3878⟩,⟨Z486,(R u86 Z1528 86),Z2922,(R (R Z3970 u79 79) u107 107)⟩,⟨Z722,(R u103 Z1881 103),Z3333,(R Z4069 u109 109)⟩,⟨(R u86 Z1059 86),(R (R Z2193 u47 47) u59 59),Z3651,(R u86 Z1059 86)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1395,(R Z2670 u56 56),Z3910⟩,⟨Z546,Z1646,Z2971,(R Z3999 u112 112)⟩,⟨Z790,Z1955,Z3452,Z4091⟩,⟨(R u55 Z1133 55),Z2241,Z3737,(R u55 Z1133 55)⟩⟩,⟨⟨(R u7 Z314 7),Z1430,Z2732,(R Z3930 u109 109)⟩,⟨Z617,(R u34 Z1716 34),(R (R Z3092 u59 59) u64 64),Z4029⟩,⟨(R u18 (R u1 Z833 1) 18),Z2064,Z3521,(R Z4122 u107 107)⟩,⟨Z1199,Z2330,Z3794,Z1199⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1280,(R (R Z2458 u47 47) u64 64),Z3858⟩,⟨(R u1 Z424 1),(R (R Z1499 u95 95) u125 125),(R u63 (R u55 Z2821 55) 63),Z3955⟩,⟨Z681,(R u34 Z1813 34),(R (R Z3225 u125 125) u128 128),(R Z4054 u107 107)⟩,⟨(R u18 Z982 18),(R u98 Z2145 98),Z3614,Z4153⟩⟩,⟨⟨(R Z139 u71 71),(R (R Z1363 u31 31) u59 59),(R u55 Z2601 55),Z3896⟩,⟨Z512,(R u86 Z1535 86),(R (R Z2938 u59 59) u61 61),(R Z3975 u79 79)⟩,⟨Z777,(R u34 Z1906 34),Z3375,Z4074⟩,⟨Z1069,Z2224,Z3691,Z1069⟩⟩,⟨⟨(R u65 Z237 65),Z1401,(R u120 Z2690 120),Z3916⟩,⟨Z565,(R (R Z1657 u95 95) u128 128),Z2989,Z4013⟩,⟨Z794,(R (R u103 (R Z2007 u71 71) 103) u119 119),Z3462,Z4097⟩,⟨(R u55 Z1142 55),Z2269,Z3756,(R u55 Z1142 55)⟩⟩,⟨⟨(R u7 Z357 7),(R (R Z1444 u84 84) u90 90),(R (R Z2748 u119 119) u125 125),Z3935⟩,⟨Z621,(R u98 Z1731 98),Z3111,Z4034⟩,⟨(R u18 Z891 18),Z2077,Z3559,(R Z4127 u109 109)⟩,⟨Z1216,Z2335,Z3813,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1286 u81 81) u90 90),Z2511,Z3863⟩,⟨(R u65 Z443 65),Z1504,(R u120 Z2898 120),Z3960⟩,⟨Z700,(R u98 Z1836 98),Z3317,Z4059⟩,⟨Z1023,(R u98 Z2154 98),Z3619,Z4159⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1369,Z2623,Z3901⟩,⟨Z519,Z1542,Z2958,(R Z3980 u79 79)⟩,⟨Z781,(R u34 Z1917 34),Z3417,(R Z4081 u107 107)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2229,Z3718,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),Z1407,(R u55 Z2703 55),Z3920⟩,⟨Z591,(R u34 (R u1 Z1668 1) 34),Z2997,Z4019⟩,⟨Z814,(R (R Z2034 u39 39) u56 56),Z3488,Z4101⟩,⟨(R (R Z1177 u95 95) u119 119),Z2283,Z3762,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z400 u71 71),(R Z1468 u31 31),(R (R Z2776 u22 22) u56 56),(R Z3940 u79 79)⟩,⟨Z631,(R u98 Z1739 98),(R (R Z3119 u123 123) u128 128),(R Z4039 u107 107)⟩,⟨Z938,Z2100,Z3575,(R Z4132 u109 109)⟩,⟨(R u120 (R u86 Z1223 86) 120),Z2343,Z3823,(R u120 (R u86 Z1223 86) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1251,Z2375,Z3837⟩,⟨Z405,Z1478,(R u86 Z2788 86),Z3946⟩,⟨Z643,(R u103 Z1791 103),Z3196,Z4045⟩,⟨Z963,(R u34 Z2126 34),Z3591,(R Z4139 u112 112)⟩⟩,⟨⟨(R u1 Z103 1),(R u18 Z1302 18),(R u34 (R u18 Z2551 18) 34),Z3874⟩,⟨Z455,Z1516,(R (R u120 (R Z2909 u119 119) 120) u128 128),(R Z3966 u79 79)⟩,⟨Z719,Z1852,Z3325,Z4065⟩,⟨(R u86 Z1053 86),(R u98 Z2163 98),Z3637,Z4167⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1392 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),(R Z3907 u107 107)⟩,⟨Z530,(R (R Z1630 u31 31) u64 64),Z2965,Z3989⟩,⟨Z786,(R u98 Z1937 98),Z3439,(R Z4086 u112 112)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2235,Z3730,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R u7 Z302 7),Z1420,(R u55 Z2713 55),Z3926⟩,⟨Z614,(R u98 (R u65 Z1695 65) 98),(R (R Z3017 u90 90) u114 114),(R Z4025 u112 112)⟩,⟨(R (R Z826 u79 79) u112 112),(R u120 (R u103 Z2047 103) 120),Z3496,(R Z4118 u107 107)⟩,⟨Z1182,(R (R Z2300 u47 47) u61 61),Z3773,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1273,(R (R Z2379 u109 109) u112 112),Z3848⟩,⟨(R u1 Z417 1),(R (R Z1495 u95 95) u125 125),(R u120 (R u86 Z2795 86) 120),(R Z3951 u109 109)⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1810 34),(R (R Z3201 u61 61) u64 64),Z4050⟩,⟨(R u18 Z971 18),(R u34 Z2134 34),Z3596,Z4147⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1308 18),Z2594,Z3879⟩,⟨Z498,Z1529,(R (R Z2933 u59 59) u61 61),(R (R Z3971 u79 79) u109 109)⟩,⟨Z723,Z1888,Z3335,(R Z4070 u112 112)⟩,⟨Z1063,(R (R Z2195 u47 47) u59 59),Z3661,Z1063⟩⟩,⟨⟨(R u1 Z212 1),Z1398,(R u120 Z2678 120),Z3912⟩,⟨(R (R Z561 u79 79) u107 107),(R (R Z1654 u95 95) u128 128),Z2972,Z4005⟩,⟨Z791,(R u111 (R u103 Z1986 103) 111),Z3456,Z4092⟩,⟨(R u7 Z1135 7),Z2242,Z3739,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z317 7),Z1439,Z2733,(R Z3931 u112 112)⟩,⟨Z618,(R u34 Z1719 34),(R (R Z3093 u59 59) u64 64),Z4031⟩,⟨(R u18 (R u1 Z836 1) 18),Z2065,Z3524,(R Z4123 u107 107)⟩,⟨(R u86 Z1210 86),Z2331,Z3799,(R u86 Z1210 86)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1282 u81 81) u90 90),(R (R Z2459 u47 47) u64 64),Z3859⟩,⟨(R u1 Z426 1),Z1500,(R u63 (R u55 Z2824 55) 63),Z3956⟩,⟨Z694,(R u34 Z1815 34),(R (R Z3226 u125 125) u128 128),(R Z4055 u109 109)⟩,⟨(R u18 Z983 18),(R u98 Z2148 98),Z3615,Z4155⟩⟩,⟨⟨Z158,(R (R Z1364 u31 31) u59 59),(R u55 Z2606 55),(R Z3897 u79 79)⟩,⟨Z513,Z1536,Z2946,(R Z3976 u79 79)⟩,⟨Z778,(R u34 Z1910 34),Z3384,Z4076⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2226,Z3694,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨(R u65 Z238 65),Z1403,(R (R Z2697 u84 84) u114 114),Z3917⟩,⟨Z575,Z1659,Z2990,Z4015⟩,⟨Z795,Z2011,Z3463,Z4098⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R Z2270 u107 107) u112 112),Z3758,(R u55 (R u7 Z1145 7) 55)⟩⟩,⟨⟨(R u7 Z363 7),(R (R Z1446 u84 84) u90 90),(R (R Z2750 u119 119) u125 125),Z3937⟩,⟨Z622,(R u98 Z1732 98),Z3112,Z4035⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2086,Z3560,(R Z4128 u109 109)⟩,⟨(R u120 Z1217 120),Z2339,Z3816,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u18 Z1290 18),Z2525,Z3864⟩,⟨(R u65 Z446 65),Z1507,(R u120 Z2901 120),(R Z3961 u79 79)⟩,⟨Z701,(R u98 Z1837 98),Z3318,Z4060⟩,⟨Z1038,(R u98 Z2157 98),Z3620,Z4160⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1370,Z2624,Z3902⟩,⟨Z522,(R u86 Z1546 86),(R (R Z2959 u123 123) u125 125),Z3981⟩,⟨Z782,(R u34 Z1918 34),Z3420,(R Z4082 u107 107)⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2230,Z3719,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u86 Z276 86),Z1411,(R u55 Z2704 55),Z3922⟩,⟨Z592,(R u34 (R u1 Z1669 1) 34),Z3003,Z4020⟩,⟨Z815,(R u120 (R u103 Z2040 103) 120),Z3489,Z4102⟩,⟨(R (R Z1178 u71 71) u119 119),Z2285,Z3763,(R (R Z1178 u71 71) u119 119)⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1469 u31 31) u61 61),(R u120 Z2781 120),Z3941⟩,⟨Z632,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z3120 u123 123) u128 128),(R Z4040 u109 109)⟩,⟨Z940,(R (R Z2112 u107 107) u109 109),Z3578,(R Z4133 u112 112)⟩,⟨(R u120 (R u86 Z1224 86) 120),Z2344,Z3824,(R u120 (R u86 Z1224 86) 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1256,(R (R Z2376 u109 109) u112 112),Z3840⟩,⟨(R u1 Z408 1),Z1479,(R u86 Z2789 86),Z3947⟩,⟨Z650,(R Z1796 u107 107),(R (R Z3198 u61 61) u64 64),Z4047⟩,⟨(R (R Z964 u81 81) u84 84),(R u34 Z2128 34),Z3593,(R Z4140 u112 112)⟩⟩,⟨⟨(R u1 Z104 1),(R u18 Z1303 18),(R u34 (R u18 Z2557 18) 34),Z3875⟩,⟨(R Z483 u2 2),Z1519,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z3967 u79 79)⟩,⟨Z720,Z1872,Z3327,Z4066⟩,⟨(R u86 Z1057 86),Z2174,Z3639,(R u86 Z1057 86)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z1393 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),(R Z3908 u109 109)⟩,⟨Z531,(R (R Z1631 u31 31) u64 64),Z2966,(R Z3995 u107 107)⟩,⟨Z787,(R u98 Z1942 98),Z3445,Z4087⟩,⟨(R u86 Z1126 86),Z2236,Z3733,(R u86 Z1126 86)⟩⟩,⟨⟨(R u7 Z305 7),Z1426,(R u55 Z2716 55),Z3927⟩,⟨Z615,(R u34 Z1714 34),Z3071,Z4026⟩,⟨(R (R Z827 u79 79) u112 112),(R u120 Z2053 120),Z3498,(R Z4119 u107 107)⟩,⟨Z1187,(R (R Z2302 u47 47) u61 61),Z3774,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1274,Z2448,Z3849⟩,⟨(R u1 Z421 1),(R (R Z1496 u95 95) u125 125),(R u86 Z2799 86),(R Z3952 u112 112)⟩,⟨Z671,(R u34 Z1811 34),Z3222,Z4051⟩,⟨(R u18 Z972 18),(R u34 Z2135 34),Z3602,Z4149⟩⟩,⟨⟨(R u65 Z129 65),Z1341,(R u55 Z2595 55),Z3881⟩,⟨(R (R Z509 u66 66) u90 90),Z1530,(R (R Z2934 u59 59) u61 61),(R (R Z3972 u79 79) u112 112)⟩,⟨(R u7 Z735 7),(R u103 Z1894 103),Z3337,Z4071⟩,⟨Z1064,(R (R Z2196 u47 47) u59 59),Z3670,Z1064⟩⟩,⟨⟨(R u1 Z213 1),Z1399,(R u120 Z2679 120),Z3913⟩,⟨(R (R Z563 u79 79) u107 107),(R (R Z1655 u95 95) u128 128),Z2977,Z4007⟩,⟨Z792,(R u111 (R u103 Z1989 103) 111),Z3458,Z4093⟩,⟨(R u55 Z1136 55),Z2247,Z3741,(R u55 Z1136 55)⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),(R (R Z1441 u84 84) u90 90),Z2745,Z3932⟩,⟨Z619,(R u34 (R Z1729 u2 2) 34),(R (R Z3094 u59 59) u64 64),Z4032⟩,⟨(R u18 (R u1 Z838 1) 18),Z2070,Z3525,(R (R Z4124 u109 109) u112 112)⟩,⟨(R u86 Z1211 86),Z2332,Z3801,(R u86 Z1211 86)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1283 u81 81) u90 90),(R (R Z2460 u47 47) u64 64),Z3860⟩,⟨(R u65 Z437 65),Z1501,(R (R u55 (R Z2829 u39 39) 55) u56 56),Z3958⟩,⟨Z695,(R u98 Z1827 98),(R (R Z3227 u125 125) u128 128),(R Z4056 u112 112)⟩,⟨(R u18 Z985 18),(R u98 Z2151 98),Z3616,Z4156⟩⟩,⟨⟨Z172,(R (R Z1366 u31 31) u59 59),(R u55 Z2613 55),Z3898⟩,⟨Z517,(R u86 Z1540 86),Z2947,(R Z3978 u79 79)⟩,⟨Z779,(R u34 Z1911 34),Z3385,Z4077⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2227,Z3706,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R u65 Z239 65),Z1404,Z2700,Z3918⟩,⟨Z588,(R u34 (R u1 Z1663 1) 34),Z2992,Z4017⟩,⟨Z796,Z2026,Z3465,Z4099⟩,⟨(R u55 (R u7 Z1148 7) 55),(R (R Z2271 u107 107) u112 112),Z3759,(R u55 (R u7 Z1148 7) 55)⟩⟩,⟨⟨Z396,Z1447,(R (R Z2752 u119 119) u125 125),Z3938⟩,⟨Z628,(R u98 Z1735 98),Z3117,Z4036⟩,⟨Z917,Z2088,Z3572,(R Z4130 u109 109)⟩,⟨(R u120 Z1218 120),Z2341,Z3818,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u18 Z1293 18),(R (R Z2537 u81 81) u114 114),Z3866⟩,⟨(R u65 Z449 65),Z1510,(R u120 Z2904 120),(R Z3963 u79 79)⟩,⟨Z706,(R u98 Z1838 98),Z3319,Z4062⟩,⟨(R Z1046 u22 22),(R u98 Z2158 98),Z3632,Z4161⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),Z1381,Z2630,Z3903⟩,⟨Z524,Z1606,(R (R Z2960 u123 123) u125 125),Z3983⟩,⟨Z783,(R u34 Z1922 34),Z3432,(R Z4083 u109 109)⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2231,Z3721,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨(R u86 Z287 86),Z1412,Z2706,Z3923⟩,⟨Z598,(R u98 (R u65 Z1689 65) 98),(R Z3012 u114 114),Z4021⟩,⟨Z817,(R u103 Z2041 103),Z3491,(R (R Z4114 u107 107) u109 109)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3764,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1470 u31 31) u61 61),(R u120 Z2782 120),Z3943⟩,⟨Z633,Z1746,(R (R Z3122 u123 123) u128 128),(R Z4041 u112 112)⟩,⟨Z960,Z2117,Z3579,(R Z4135 u112 112)⟩,⟨(R u120 Z1228 120),Z2345,Z3830,(R u120 Z1228 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
