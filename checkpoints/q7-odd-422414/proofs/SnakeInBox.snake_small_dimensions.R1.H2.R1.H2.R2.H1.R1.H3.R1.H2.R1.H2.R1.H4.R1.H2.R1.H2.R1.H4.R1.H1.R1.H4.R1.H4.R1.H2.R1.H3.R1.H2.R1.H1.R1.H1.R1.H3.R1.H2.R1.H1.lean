import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2401217 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133602810945683) (lf 1843297) (lf 3342691)) (node (lf 7674566190327676371080) (lf 1532063) (lf 68727060930605) (lf 102264782405656)) (node (lf 6862900449933387776138) (lf 44535523106831) (lf 1693423836756508728) (lf 12483674170)) (node (lf 1384489) (lf 1745045) (lf 3162407) (lf 128657893703776))) (node (node (lf 13355786375) (lf 31339772796967) (lf 133056612294818) (lf 3482023)) (node (lf 14161436819) (lf 1745097) (lf 13577380161132188991536) (lf 10469531676)) (node (lf 720663361889681550) (lf 62127843434573) (lf 8658067577) (lf 123157516910646)) (node (lf 129204361715851) (lf 15101239449) (lf 3506487) (lf 133056611369066))) (node (node (lf 5033517067) (lf 8120639529) (lf 1908841) (lf 3187075)) (node (lf 10268893319) (lf 7047094345) (lf 1666395641519685682) (lf 10603749406)) (node (lf 6509830169) (lf 132506252353737) (lf 3293443) (lf 133053390143546)) (node (lf 12684992653) (lf 990912328639266970) (lf 3195205) (lf 12684992653))) (node (node (lf 43432789794827) (lf 4094124077) (lf 1925227) (lf 11678122000)) (node (lf 32437673615379) (lf 99740291179273090748661770) (lf 112434676557187076642734132) (lf 12483584058)) (node (lf 1417385) (lf 16309248211) (lf 3375385) (lf 126457662455886)) (node (lf 132503030849681) (lf 123709890977949) (lf 3260753) (lf 132503030849681)))) (node (node (node (lf 1204363) (lf 6863008549520194945170) (lf 106390194929471084095471648) (lf 3211625)) (node (lf 1204243) (lf 102266796621982) (lf 132507057873069) (lf 123155503644696)) (node (lf 8117414157133615939724) (lf 12322848423588720590862) (lf 14020102025498824900668) (lf 15033811040)) (node (lf 7046832169) (lf 1630359) (lf 3309867) (lf 138553498501216))) (node (node (lf 11208417415) (lf 1396146674501828630) (lf 958565) (lf 3424627)) (node (lf 86321931657363) (lf 12027628456416746422278) (lf 132507057660081) (lf 10469810204)) (node (lf 2214846493) (lf 53331750412305) (lf 8658034801) (lf 131953610063926)) (node (lf 8633913990596238000266) (lf 16711753881) (lf 3506491) (lf 136355548954736))) (node (node (lf 11476787339) (lf 32439015923739) (lf 66527500754985) (lf 3416479)) (node (lf 10671546503) (lf 1646791) (lf 134156727894226) (lf 10604027934)) (node (lf 123705863905425) (lf 1080987069898670280) (lf 3482023) (lf 14630469699)) (node (lf 11879702671) (lf 1810525) (lf 3342661) (lf 11879702671))) (node (node (lf 87420906365063) (lf 68723570860077) (lf 1630361895557480490) (lf 119856431841296)) (node (lf 50031738740763) (lf 129206509461643) (lf 139104664576213) (lf 15033172003)) (node (lf 1368103) (lf 1089990970819895442) (lf 3359007) (lf 136353267253326)) (node (lf 1466419) (lf 139103322218709) (lf 3359067) (lf 1466419)))) (node (node (node (lf 1105927) (lf 4094107701) (lf 1859683) (lf 3457387)) (node (lf 5570224147) (lf 1441222253529661472) (lf 138554371817644) (lf 136349643374616)) (node (lf 17044242358287) (lf 113813078204559) (lf 139104597410012) (lf 16107552880)) (node (lf 11879653513) (lf 1745049) (lf 3277107) (lf 16241279077))) (node (node (lf 110510650499207) (lf 12282290327) (lf 1612345848116297766) (lf 3309941)) (node (lf 17044108140551) (lf 13490512007) (lf 132506722107568) (lf 133051376877596)) (node (lf 2214846481) (lf 53331750363153) (lf 1056881) (lf 12482797626)) (node (lf 3020251149) (lf 51133398212635) (lf 3375425) (lf 138555109113976))) (node (node (lf 13624500363) (lf 1414163272302936090) (lf 108807751488355205353373736) (lf 3408255)) (node (lf 1253401) (lf 15638077641) (lf 2007157) (lf 133051511095326)) (node (lf 352291) (lf 63228026200147) (lf 3178765) (lf 15704342595)) (node (lf 3288702993) (lf 53332555816989) (lf 3195211) (lf 3288702993))) (node (node (lf 113810124955787) (lf 8389107741) (lf 129758144512170) (lf 133050571571216)) (node (lf 102814874558611) (lf 128657491845258) (lf 1135043461982863540) (lf 16107044899)) (node (lf 10847144904496058220550) (lf 7852499029) (lf 3490079) (lf 126458467762266)) (node (lf 32439284424723) (lf 1008927827197329564) (lf 3318163) (lf 32439284424723)))) (node (node (node (lf 2617368583) (lf 12685058227) (lf 106994141370980030466244642) (lf 3285391)) (node (lf 10403111059) (lf 680003) (lf 62129722695729) (lf 10940022812)) (node (lf 10805829787) (lf 114363102445710) (lf 1139544861982818492) (lf 102266795671606)) (node (lf 58827831861259) (lf 2040009) (lf 3359031) (lf 133056342933606))) (node (node (lf 1812062219) (lf 8120639543) (lf 127558852821158) (lf 3424633)) (node (lf 10256524826167014998022) (lf 15503777927) (lf 64329148424243) (lf 10940039198)) (node (lf 53328528777241) (lf 114912858284177) (lf 3195139) (lf 12483076154)) (node (lf 12684992683) (lf 12765570287405265141786) (lf 3506497) (lf 12684992683))) (node (node (lf 1171471) (lf 12550758555) (lf 136904835915977) (lf 3539327)) (node (lf 1269787) (lf 58829979623499) (lf 68727597867093) (lf 1425571)) (node (lf 1400995) (lf 14698586323) (lf 3178773) (lf 16912449603)) (node (lf 7583703057) (lf 68725987057693) (lf 3457359) (lf 7583703057))) (node (node (lf 113811198828687) (lf 139100905971869) (lf 68727060930667) (lf 86871619387416)) (node (lf 120407194820747) (lf 7315628109) (lf 66528306077753) (lf 16643981347)) (node (lf 127005338427527) (lf 14832804051) (lf 3227941) (lf 136354072559706)) (node (lf 92484965266054652776169490) (lf 6510338079) (lf 3514795) (lf 92484965266054652776169490))))) (node (node (node (node (lf 1138823) (lf 133603213631667) (lf 53332555735073) (lf 3359079)) (node (lf 7674638256168252850316) (lf 1499311) (lf 110016382146554406048989228) (lf 10201096216)) (node (lf 1286173) (lf 43435743043599) (lf 16712114409) (lf 1425475)) (node (lf 3288670247) (lf 16443482325) (lf 3211559) (lf 131956428636256))) (node (node (lf 10134610055) (lf 31339772796951) (lf 827491) (lf 3506545)) (node (lf 7748434236364146507923) (lf 1736904) (lf 13577380161132188794928) (lf 113260167282716)) (node (lf 1318945) (lf 53331750412361) (lf 8658067569) (lf 12214640694)) (node (lf 129205167022219) (lf 16711852185) (lf 3522871) (lf 136355146301546))) (node (node (lf 9597722763) (lf 8120639513) (lf 66528037642343) (lf 3219847)) (node (lf 12282175639) (lf 5436416009) (lf 1666395090623021106) (lf 113260301500446)) (node (lf 6509830161) (lf 123709085524113) (lf 3326211) (lf 136351925076026)) (node (lf 15906349229) (lf 120960977617050) (lf 3227973) (lf 15906349229))) (node (node (lf 43432789794823) (lf 4094124061) (lf 1630362445917470794) (lf 100065222246416)) (node (lf 50029859659795) (lf 99740291233316286277107722) (lf 139104933028083) (lf 548899)) (node (lf 1482921) (lf 14698569875) (lf 3490073) (lf 128656685744206)) (node (lf 132503030833297) (lf 139103053766869) (lf 3162451) (lf 132503030833297)))) (node (node (node (lf 1335435) (lf 3825639475) (lf 12987084341976450596896) (lf 3342697)) (node (lf 1812111379) (lf 4094107697) (lf 139104127639725) (lf 126454038577176)) (node (lf 8117414155484147122316) (lf 12322848423038629232654) (lf 14020102025498824769596) (lf 1425509)) (node (lf 7046897705) (lf 14094483606) (lf 3326251) (lf 15435874405))) (node (node (lf 13355901063) (lf 1396146674501730326) (lf 1892455) (lf 3506547)) (node (lf 117108525670547) (lf 12027736542807803314182) (lf 132506990739664) (lf 126454307012636)) (node (lf 53328528793629) (lf 62127843434513) (lf 8658034785) (lf 133053121708086)) (node (lf 1417261) (lf 1117015867118911640) (lf 3522875) (lf 138554572243056))) (node (node (lf 13624270987) (lf 11584825526706189451290) (lf 66528037642313) (lf 3539325)) (node (lf 12282224791) (lf 15638012103) (lf 134156727894194) (lf 126454441230366)) (node (lf 1008894837821505688) (lf 1008921229322158224) (lf 3514795) (lf 15033172035)) (node (lf 11745419407) (lf 53332555817045) (lf 3211591) (lf 11745419407))) (node (node (lf 113809185431687) (lf 68723570860061) (lf 130307900334283) (lf 123154966773776)) (node (lf 85232590957988797898440714) (lf 129207314768011) (lf 139104664576181) (lf 15033720928)) (node (lf 56628540153895) (lf 1744981) (lf 3408159) (lf 138552290541646)) (node (lf 32439284441139) (lf 139103322218653) (lf 3391835) (lf 32439284441139)))) (node (node (node (lf 1006706695) (lf 7852204085) (lf 63229100089443) (lf 3506539)) (node (lf 3422773267) (lf 1441222253261226016) (lf 138554573168812) (lf 138548666662936)) (node (lf 10551960966121102983190) (lf 114363102478534) (lf 139104597409980) (lf 16241770610)) (node (lf 15637815465) (lf 1843401) (lf 3309875) (lf 16643981413))) (node (node (lf 110511187435657) (lf 3825655861) (lf 1612345848116068390) (lf 3342709)) (node (lf 30238650343447) (lf 15503843527) (lf 1085497268139327664) (lf 136349911810076)) (node (lf 53328528793617) (lf 62128917192721) (lf 1056865) (lf 113262180548666)) (node (lf 7315234859) (lf 12765570287955625001034) (lf 3408193) (lf 7315234859))) (node (node (lf 9887797121271134789642) (lf 1414162721943142426) (lf 136905372803303) (lf 3441023)) (node (lf 10330428900450345598996) (lf 1908937) (lf 68727597867123) (lf 136350046027806)) (node (lf 417827) (lf 63228026183699) (lf 3211535) (lf 16107044931)) (node (lf 7583703085) (lf 68725718605853) (lf 3244363) (lf 7583703085))) (node (node (lf 113811198697611) (lf 95509714816837451367415836) (lf 129758144315562) (lf 136349106503696)) (node (lf 120407060603027) (lf 5436448843) (lf 1117027414004367540) (lf 16107462768)) (node (lf 127005338443943) (lf 6241820693) (lf 3522847) (lf 128657491050586)) (node (lf 63225878470707) (lf 1135030266232471708) (lf 3375457) (lf 63225878470707)))) (node (node (node (lf 4764852231) (lf 16443154611) (lf 133606435250403) (lf 3375473)) (node (lf 12013723795) (lf 811075) (lf 62129722499121) (lf 11678220316)) (node (lf 10805829783) (lf 113813011087502) (lf 1139544861982818492) (lf 12214362166)) (node (lf 10994736873683535806474) (lf 1646745) (lf 3408183) (lf 136354877866086))) (node (node (lf 2885804043) (lf 66524279136297) (lf 1044962122311188646) (lf 3449251)) (node (lf 10256632912558071889926) (lf 1035941177416278150) (lf 63228563054643) (lf 11678236702)) (node (lf 2214830097) (lf 132506252353743) (lf 3227907) (lf 126456320278586)) (node (lf 15906218155) (lf 121510733373595) (lf 3522881) (lf 15906218155))) (node (node (lf 17043571204107) (lf 846779546229620890) (lf 136905372803273) (lf 83572547584016)) (node (lf 32437673631771) (lf 58829979639883) (lf 68727597867061) (lf 12214255651)) (node (lf 1466531) (lf 16309199059) (lf 3277077) (lf 119860592590926)) (node (lf 11216124826914660876304) (lf 105181121517887267174711324) (lf 3490127) (lf 11216124826914660876304))) (node (node (lf 6420178585566483398790) (lf 139100905906333) (lf 62129722712109) (lf 10939990040)) (node (lf 120409073901723) (lf 1695823) (lf 1693423836756607080) (lf 16644333688)) (node (lf 127005875298439) (lf 16443416787) (lf 3260709) (lf 138553095848026)) (node (lf 92487031319405306755432466) (lf 6376087631) (lf 3539297) (lf 92487031319405306755432466))))) (node (node (node (node (lf 1204359) (lf 133602945163411) (lf 12987084341976450695248) (lf 3424615)) (node (lf 7674638256168252850312) (lf 1499295) (lf 110016824881924623227781164) (lf 113259898847256)) (node (lf 8117288054694580748428) (lf 12322848423588720623686) (lf 2072701) (lf 13825851470)) (node (lf 3825541159) (lf 16443416725) (lf 3309863) (lf 133055940280416))) (node (node (lf 11208351879) (lf 30239992635415) (lf 860261) (lf 3359091)) (node (lf 46732801122323) (lf 1630279) (lf 13577380161131920359472) (lf 119857237147676)) (node (lf 18144022470681) (lf 62127843434569) (lf 8658067553) (lf 126456051843126)) (node (lf 6862972516324592599178) (lf 16711950537) (lf 3359035) (lf 138554169589866))) (node (node (lf 13624254603) (lf 33539064487979) (lf 62129454243913) (lf 3375485)) (node (lf 10671546515) (lf 7047028745) (lf 134706483716307) (lf 119857371365406)) (node (lf 88521223381137) (lf 132505178546321) (lf 3350935) (lf 138550948364346)) (node (lf 11879702699) (lf 120960977551514) (lf 3260741) (lf 11879702699))) (node (node (lf 9961593089371192508422) (lf 8389107771) (lf 1630362445917470762) (lf 102264245534736)) (node (lf 32437673615371) (lf 129207314800843) (lf 136905641320661) (lf 13825064995)) (node (lf 1482925) (lf 16309182611) (lf 3522841) (lf 131955220676686)) (node (lf 132503030800529) (lf 121510733455517) (lf 3277139) (lf 132503030800529)))) (node (node (node (lf 1335443) (lf 4094074931) (lf 12987084341976316379168) (lf 3359083)) (node (lf 3422724115) (lf 3825606689) (lf 139104396091565) (lf 131951596797976)) (node (lf 1302559) (lf 114912858300615) (lf 14020102025498287898684) (lf 15436464230)) (node (lf 11879653543) (lf 1843413) (lf 3211569) (lf 15704342629))) (node (node (lf 13356032135) (lf 1396146124410372118) (lf 57731273482311) (lf 3539315)) (node (lf 1237015) (lf 13893181639) (lf 132506990739632) (lf 128653330300956)) (node (lf 2214846489) (lf 62128917192781) (lf 1056889) (lf 136351656640566)) (node (lf 3288703019) (lf 1794139) (lf 3277117) (lf 136355683172466))) (node (node (lf 11476885643) (lf 1414163272303001642) (lf 66528037642281) (lf 3359103)) (node (lf 12282159239) (lf 13490512009) (lf 134156727763122) (lf 128653464518686)) (node (lf 1008894837821472912) (lf 1080987069898621072) (lf 3547567) (lf 827459)) (node (lf 792729753094504590) (lf 53332555817037) (lf 3293511) (lf 792729753094504590))) (node (node (lf 113810124972175) (lf 8389107765) (lf 130307900137643) (lf 126453501706256)) (node (lf 87421711769747) (lf 119860593516682) (lf 134706483601589) (lf 15435874339)) (node (lf 56628540137479) (lf 6241820755) (lf 3440927) (lf 123159932829786)) (node (lf 32439150206995) (lf 139103053717661) (lf 3490139) (lf 32439150206995)))) (node (node (node (lf 2617319431) (lf 7852236853) (lf 106993846205060452603936802) (lf 3178861)) (node (lf 5570256915) (lf 581699) (lf 1974385) (lf 86871887822876)) (node (lf 10551960966121102983182) (lf 936862535504150670) (lf 139104597278908) (lf 16644423800)) (node (lf 1400875) (lf 2040033) (lf 3326259) (lf 16912449637))) (node (node (lf 900812294652502150) (lf 3825655849) (lf 1612345298024710182) (lf 3252619)) (node (lf 30238650327059) (lf 13893165191) (lf 1990771) (lf 138548935098396)) (node (lf 6509830175) (lf 101553901283135817486237712) (lf 3162371) (lf 119859250413626)) (node (lf 4094042157) (lf 12765570287955625000986) (lf 3440961) (lf 4094042157))) (node (node (lf 94567664820362) (lf 12550824107) (lf 132506789404873) (lf 3473791)) (node (lf 10330428900450345598984) (lf 1663051) (lf 66528306159701) (lf 138549069316126)) (node (lf 811043) (lf 12470404363979179180050) (lf 3244303) (lf 16241279043)) (node (lf 3288670225) (lf 68725987057749) (lf 3342667) (lf 3288670225))) (node (node (lf 113810124955783) (lf 139100906021037) (lf 129207784521898) (lf 138548129792016)) (node (lf 120407060603019) (lf 6241755211) (lf 1135043461982617780) (lf 16241279011)) (node (lf 127005875314855) (lf 7852433429) (lf 3178789) (lf 131956025983066)) (node (lf 63225610002451) (lf 6510338139) (lf 3440993) (lf 63225610002451)))) (node (node (node (lf 2617434119) (lf 16443220149) (lf 128658297348258) (lf 3441009)) (node (lf 12013756563) (lf 598083) (lf 62129454063665) (lf 100066027552796)) (node (lf 10805829775) (lf 1712209) (lf 1056863) (lf 113261912113206)) (node (lf 129204361732267) (lf 2039961) (lf 3424567) (lf 138553901154406))) (node (node (lf 5033287691) (lf 66524279136281) (lf 127558852591782) (lf 3506553)) (node (lf 10268893331) (lf 1646665) (lf 1666395641519816786) (lf 100066161770526)) (node (lf 6509830173) (lf 123709085573265) (lf 3260675) (lf 128655343566906)) (node (lf 12685025453) (lf 120410684874907) (lf 3547567) (lf 12685025453))) (node (node (lf 17043571204103) (lf 1548349) (lf 1117020816129196200) (lf 85771570872336)) (node (lf 50029859676187) (lf 58829174300683) (lf 66528305913909) (lf 12215148598)) (node (lf 1859747) (lf 14295916691) (lf 3162391) (lf 123159127523406)) (node (lf 132503030849709) (lf 123709890978005) (lf 3539279) (lf 132503030849709))) (node (node (lf 1187857) (lf 1532087) (lf 68726792478797) (lf 11678187544)) (node (lf 120409073868947) (lf 44535523139655) (lf 13872528070710125199416) (lf 16912449571)) (node (lf 6715398561535624495238) (lf 1810645) (lf 3309861) (lf 15033213024)) (node (lf 133602945179827) (lf 6376087583) (lf 3162467) (lf 133602945179827))))) (node (node (node (node (lf 1335431) (lf 133603213598867) (lf 12987084341976450695200) (lf 3457383)) (node (lf 7674638256168252833928) (lf 1433759) (lf 139104396091627) (lf 119856968712216)) (node (lf 8117414157133615939732) (lf 12322848423588720623630) (lf 14020102025498824900700) (lf 14631157850)) (node (lf 3825606697) (lf 1728711) (lf 3244331) (lf 136354475212896))) (node (node (lf 13355835527) (lf 1396146674501828646) (lf 893029) (lf 3391859)) (node (lf 10182981059645553156114) (lf 56630151028807) (lf 132507057856721) (lf 123155772080156)) (node (lf 18144022470673) (lf 62128917192783) (lf 1056893) (lf 128655075131446)) (node (lf 8633859947400709554314) (lf 15101141145) (lf 3391803) (lf 133057014022256))) (node (node (lf 10403045515) (lf 33539064487963) (lf 66527500755017) (lf 3391869)) (node (lf 12282159251) (lf 14027399367) (lf 134706483585203) (lf 123155906297886)) (node (lf 123705863938193) (lf 132506252353681) (lf 3449251) (lf 13825065027)) (node (lf 11879702695) (lf 120410617757850) (lf 3293509) (lf 11879702695))) (node (node (lf 113809185431691) (lf 33539064504349) (lf 1630362445917274154) (lf 9664225296)) (node (lf 50029859659787) (lf 120410416439435) (lf 136905641320629) (lf 14630469667)) (node (lf 98967590600866) (lf 133605361344659) (lf 3244315) (lf 133054732320846)) (node (lf 797232803100295312) (lf 139103053766813) (lf 3342675) (lf 797232803100295312)))) (node (node (node (lf 89070240874630) (lf 7852171315) (lf 123709823778976) (lf 3391851)) (node (lf 3422740499) (lf 1441222253529727008) (lf 131957302050988) (lf 133051108442136)) (node (lf 18144022454295) (lf 114912858300559) (lf 139104127525053) (lf 15704899690)) (node (lf 15637749927) (lf 2040021) (lf 3162419) (lf 16107044965))) (node (node (lf 7305658333200028598407) (lf 12282388631) (lf 1612345848116297798) (lf 3277173)) (node (lf 17044108140563) (lf 15503794375) (lf 132506990543024) (lf 131951865233436)) (node (lf 53328528793625) (lf 62128917192777) (lf 8657969249) (lf 138550679928886)) (node (lf 4094009387) (lf 51133398278219) (lf 3350935) (lf 138554706460786))) (node (node (lf 13624369291) (lf 1414163272303001626) (lf 108807456308923179341512744) (lf 3383707)) (node (lf 6715326495144419672198) (lf 1712329) (lf 133605831098546) (lf 131951999451166)) (node (lf 319523) (lf 1728595) (lf 3383707) (lf 15435874371)) (node (lf 1450033) (lf 68725987057755) (lf 3162443) (lf 1450033))) (node (node (lf 113811198713999) (lf 8389107757) (lf 129758144512202) (lf 131951059927056)) (node (lf 120407194837147) (lf 128656686538890) (lf 139104933028053) (lf 15704342563)) (node (lf 10846928731713944436742) (lf 7852433491) (lf 3473695) (lf 14630559834)) (node (lf 63225878454323) (lf 1135030266232520916) (lf 3244381) (lf 63225878454323)))) (node (node (node (lf 1543626759) (lf 93091568025198314593337364) (lf 106994141352965631956762658) (lf 3244397)) (node (lf 5570453523) (lf 614467) (lf 62129722695761) (lf 10469269532)) (node (lf 10551960966121102950414) (lf 114363102478478) (lf 139104060407996) (lf 16912859260)) (node (lf 58827831877675) (lf 1843353) (lf 3391797) (lf 131956831289446))) (node (node (lf 1138699) (lf 3825655833) (lf 127558852821190) (lf 3375481)) (node (lf 30238650327047) (lf 127007486173319) (lf 64329148555347) (lf 10603487262)) (node (lf 2214830105) (lf 132505178595529) (lf 3187075) (lf 123157785346106)) (node (lf 7315267629) (lf 12765570287955624935450) (lf 3473729) (lf 7315267629))) (node (node (lf 94568470126730) (lf 12550824091) (lf 132506789404841) (lf 3506559)) (node (lf 10805780629) (lf 58829174317131) (lf 66528306159669) (lf 1425443)) (node (lf 1368227) (lf 12470512450370236071954) (lf 3457297) (lf 16643981379)) (node (lf 7583703081) (lf 68725987057741) (lf 3359055) (lf 7583703081))) (node (node (lf 113811198697607) (lf 139100906021021) (lf 1941613) (lf 85772107743256)) (node (lf 120407194820755) (lf 6241787981) (lf 2039929) (lf 16241680498)) (node (lf 127005875364007) (lf 1745107) (lf 3195173) (lf 133055537627226)) (node (lf 63225878437907) (lf 6510338127) (lf 3490145) (lf 63225878437907)))) (node (node (node (lf 4765048839) (lf 1499191) (lf 133056343859362) (lf 3457393)) (node (lf 14161240211) (lf 11953940565911115726914) (lf 13577380161132188991568) (lf 102265050841116)) (node (lf 10671546511) (lf 53331750412365) (lf 25636634718) (lf 119858981978166)) (node (lf 129204227498123) (lf 16711950549) (lf 3473719) (lf 131957099724906))) (node (node (lf 2885902347) (lf 8120639541) (lf 127008761233574) (lf 3539321)) (node (lf 10671562903) (lf 7047028807) (lf 1666395641519816754) (lf 102265185058846)) (node (lf 2214797329) (lf 132505178595473) (lf 3285391) (lf 131953878499386)) (node (lf 15906250925) (lf 120960977617098) (lf 3178821) (lf 15906250925))) (node (node (lf 43432789811215) (lf 4094124085) (lf 1117024664621220008) (lf 86871082516496)) (node (lf 50031738724379) (lf 99739700883462732043010058) (lf 112434676543674628493180980) (lf 12482723875)) (node (lf 10773348927599370633250) (lf 133605361361107) (lf 3211543) (lf 13825253454)) (node (lf 132503030849705) (lf 139103322218715) (lf 3211601) (lf 132503030849705))) (node (node (lf 82209907429036952849072140) (lf 1532079) (lf 68726792478765) (lf 100065759117336)) (node (lf 120409073868939) (lf 44535523139599) (lf 1693423836756607032) (lf 12215238710)) (node (lf 8486322021408760414342) (lf 2007253) (lf 3326245) (lf 126458870415456)) (node (lf 133603213615283) (lf 6375989279) (lf 3309923) (lf 133603213615283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ece19383f70609 0x1ed60a781550861 0xc5a3dbc2cf0545 0x180a3dcc31b058e) (w 0x193c2b447bb8c9e 0x44c3dec5b10ad3 0x1dfc22187868f7f 0x1f0e32785b08f83)) (q (w 0x4d43e2c0e90225 0x1de4369874307ea 0x16ee2a685ba8f8f 0x15c4149854b0b71) (w 0x1f2e31d86388f93 0x18ec30e47cd8b6a 0x3a439b461d8c72 0x1f4616783aa8f9f))) (q (q (w 0xa8a3e9c41b086d 0x15a431b47d58736 0x18e431d85f48faf 0x13fc3ecc40b0c73) (w 0x1f7622184fa8fb7 0x147a3efc5690be5 0x18da3f0c54f0c9a 0x193c2f947e38c9e)) (q (w 0x1f9e327864c8fcb 0x102c3f4c51f0be6 0x1fb63dd86368fd7 0x1fbe22187dd085e) (w 0x15f22d2c64f0b49 0xa7c0af85c70be2 0x1fce2a486068fe3 0x1f9c31b47f5886a)))) (q (q (q (w 0x16623fbc51f0fcf 0xb941df47e38fc6 0x1fee0c7845e8ff3 0xc623fec361077d) (w 0x193c30d47ff8f6e 0x200e19c82a29003 0x15ca402c09d099d 0x195c28f48078a9a)) (q (w 0x147c2a686588caf 0x98c35745738ae6 0x202e07481149013 0x20361fa83f90d89) (w 0x20343b683fd0d8d 0x203e2f9840a901b 0x20460ad8207001d 0x89a2c7c6410b1d))) (q (q (w 0x200430148138472 0x2cc08b4603893e 0x16942d84801825e 0x994147824d102b) (w 0x12aa40bc525026a 0x17e42fb4819890e 0x176631085d89037 0x16722edc5f90bb5)) (q (w 0x19242d945478a8e 0x193c2f4459d8c8e 0x19242d345e98be6 0x3a40ec56b0b4f) (w 0xacc18946e18dc2 0x194e329851e903f 0x20861d383a10545 0x1f52411c3e90545))))) (q (q (q (q (w 0x193c2cc47d58722 0x209e3f1822a904b 0x16c2414c7cd09fd 0x151c2b6482b904a) (w 0x1b7636e800e905b 0x191a417c6210ca9 0x152c2b848318c92 0x1c8411c87868a97)) (q (w 0x7ec29f85908ae3 0x16fc14f453f8af6 0x57c2a2857e9067 0x15fe20d84708a8b) (w 0x175e2f9864f0bad 0x17aa41ac3411045 0xab418c48378c92 0x15be2ec856e9073))) (q (q (w 0x20ee294852f0f0d 0x20f6299852d0f0d 0x20fe0b984570879 0xc64189804b00f5) (w 0x210e17383be9083 0x211613282630d69 0x147c14887c30c99 0x1ac41318740908f)) (q (w 0x10ce22184329093 0x3a3e4c7c9022d 0xfe4365484b8db2 0x104c366484d8efe) (w 0x104c3c0484f8da2 0x213c1fc878510a3 0x1bac1fc86b890a7 0x6340c784b08dd7)))) (q (q (q (w 0x12b4168845c90ab 0x15cc08b4857895e 0x1e0c29587a890b3 0xb4c258483b9076) (w 0x152430f485b859e 0x6e40e184728a93 0xd36150834c8c3f 0x217631b864f0c19)) (q (w 0x187624f861d0a01 0x1892314c63b0c51 0xad418c46258c9e 0xa3c3e1860c90bf) (w 0x1f0e312861a8c1b 0x166a430c3590545 0xc6a431c6270c92 0x3140074865856a))) (q (q (w 0xc7418c48678192 0x11e4221861c90d3 0x2054127486b8a3a 0x190429a486d851e) (w 0x57c000857510df 0x21ce26a84fe90e3 0x189a43ac4d30da5 0x218c11446278c92)) (q (w 0x8e43d14877897e 0x21d643a86d490f3 0x14d629b85350001 0x7a42a785990451) (w 0x1f8c28045378c6e 0x8e4348487b8456 0x8e437f487d846e 0x220619b82a290ff)))))) (q (q (q (q (q (w 0x13fa2a6c54d0b55 0x57420f45ab847a 0x12bc168834a883f 0x12c23a4883895a) (w 0x18e428048858092 0x110c280440d881a 0x22262438470910f 0x222e1fb83f90d85)) (q (w 0x222c3ae83ff0d8d 0x223640682e51117 0x21b2447c4d10a21 0x1452436c51d04c6) (w 0x1442448c4d104ba 0x7cc4364893890e 0x19e41fc868890db 0x1c841fc86bc912b))) (q (q (w 0x22660f984c2912f 0xefc44dc3e30545 0x1bae375800e913b 0x57c2f186410ae9) (w 0x12f423b888e913f 0x1c241fc86ba911f 0x228e26885149143 0x22963c083f90d99)) (q (w 0x93a308c6210c21 0x192430748a783e6 0x22a622a84aa8c1f 0x145a455c4770955) (w 0x19042f148ad8706 0x1032457c5bf0bc7 0x173a206c3330886 0xa7c16f85bf0c82)))) (q (q (q (w 0x1d403c884a85bf 0x1e617283c680eb 0x221a2e7c4410a01 0x11e428648b18a3a) (w 0xab41c682a29167 0xddc15148b58716 0x22e61b083c6916f 0xc6a302c63b0c09)) (q (w 0x11c18b463b8566 0xa4016838a9177 0x22fe1be82a2917b 0xab418948c1859e) (w 0x23161c982a29187 0xc6215dc2c90575 0x64c22e48c7859e 0xa8a0c9c4ab095e))) (q (q (w 0xe3446248c986fe 0x232e15a838a918b 0xa8c466c37d0785 0x23461d282a2919f) (w 0xa8a469c3790545 0x23041e243dd87ba 0x223e447846291ab 0x3a46bc61108cd)) (q (w 0x1914286467b8cf6 0x21bc2df454f8a9e 0x21c22dfc29f0002 0xa8a0f8c1eb03e2) (w 0x73c259486f8682 0x236e12e851691b3 0x1c2246ec37f0a21 0x102a46fc70507ee))))) (q (q (q (q (w 0x17e431148e18666 0x238e1c184c88c47 0xc4a472c35f0786 0xb241c548e785ca) (w 0x23ae28a871691d3 0x101a29fc53f02bd 0x3641e481130fbe 0x23b61b088b9077e)) (q (w 0x4522b5c6490ad5 0x994098824f103a 0x147c3f384fe903b 0x101a477c4d30fcf) (w 0x20dc32848f18fd2 0x23d628f83b311e7 0x23de16882c70879 0x144247cc41b0991))) (q (q (w 0x13c17748fb8386 0x45a47ec3c3077e 0xa3a47fc229105a 0xa3a480c52704e2) (w 0x130a414c52d1052 0x118a481c4690492 0xb3401a490588f2 0x114c25840218042)) (q (w 0xb362b585ea806b 0x14040e784410961 0x23422b5c2430526 0x3741db45eb873e) (w 0x6fc24848d185b6 0x102a483c4b10956 0xca408a87df8fbe 0x36c089490980be)))) (q (q (q (w 0xa8c1ac82ec9217 0x243e159838a921b 0x2102488c3cf076d 0x22ea420c319004a) (w 0x17a420348bb809e 0x16bc2ea45e9876a 0x244e00082e10a86 0x127a2fbc6230bed)) (q (w 0x1332222c445065e 0x175c182462383d2 0x134431149158816 0x1c4424387168c47) (w 0x44a48bc5290a42 0xc9c24f49198fbe 0x2476191840a9237 0x121c20583270e21))) (q (q (w 0xf3c32787170be6 0x247e28f88f10c9a 0x1f12490c12f0cf9 0x194428f49238ae6) (w 0x1aec4918700924b 0x9de13b869a924f 0x24a61e783d10e2e 0x23c2475c3cf11d6)) (q (w 0xf24475492b879e 0x191c324865091d7 0x194628386478a3e 0x14222e4c5c9053d) (w 0x4bc493492d8c8a 0x44a493c6bb07fa 0x17e432b492f8ae6 0x244c1dc89318bda))))))) (q (q (q (q (q (q (w 0x179c1ab85e9079a 0x2bc00085430b5e 0x19f4493812f0162 0x118436b87030722) (w 0x1aec07483f506d6 0xdc17d82850e02 0x147c41786068163 0x181e3888443085e)) (q (w 0x1c22117c22f1169 0x80c007822f0162 0x1b641bf84cd040a 0x1fb428040b1896a) (w 0x1c343888443085e 0x101c3f285988407 0x816059812f0452 0x504147859d0a19))) (q (q (w 0x1aec140870104ca 0x121c38b83cf040a 0x11dc1c582a50406 0x80e11e83f503d2) (w 0x3c06780710635 0x19f4101809b0712 0x133437f86d90722 0x1c541bf84c90822)) (q (w 0x2c638380b1071e 0x1c32067c6550a3d 0x180c21742038c0e 0x8be4628708840b) (w 0xc9c30e40b18162 0x50448f45998886 0xe44384867d07f6 0xc9c102459d918a)))) (q (q (q (w 0x9942a742058886 0xa0428f87010c9a 0x68c408454f8d76 0x180e2a686588347) (w 0x1c12303c51f04a6 0x2c638380b10b3a 0x2c42cec37d077d 0x18761bf84c88163)) (q (w 0x2c6058865588d6 0x1f962fd85bb1201 0x19642d1c5bd0b45 0x153a3f6c51f0452) (w 0x19f41e788f1025e 0x11dc46283910e12 0x153e462870907ea 0xc4a408c14111e1))) (q (q (w 0x1c1a013c317004e 0x8c18d454f8a9e 0xe2a417c8cb056a 0x8f415286ff019a) (w 0x19f438a8599040a 0xe441c787050e12 0x1324208882f118a 0x1c5c24384e90e22)) (q (w 0x2c438684770a9e 0x2c632a859d0caa 0x2c6058841b0c39 0x1c4429785eb0e11) (w 0x14941cf8708840b 0x1c5410284870e2e 0x1012058c0b1122e 0x147c326864f0be6))))) (q (q (q (q (w 0x153e3fb87dc840b 0xa8a2ccc605085d 0xd6c15140b18162 0x17c431840b18162) (w 0x195614f84df0b8e 0xa7a45ac443085d 0xc9c10245c38b86 0x240615b843e840b)) (q (w 0x1fee21b87fb087d 0x1aea489c4e30a21 0x219c05e89179242 0xeda433c6d9001e) (w 0x171c14f491f81d2 0x2486121867c8b8f 0x1324267821b09e9 0x1fde3fb8500924f))) (q (q (w 0x1c02499c63909f5 0x9de07480dd04ee 0x17b2457c8af053d 0xe3c15145ed8bf2) (w 0x3fe07f83c6926b 0x1c42301c6030a3d 0x1c1a49bc70d0a9e 0x24e60a0892b0ff2)) (q (w 0xc7419381930e21 0x193432785f30816 0x24e438281410a3e 0xe343ea87090cfa) (w 0xdf42888717126a 0x193605888c90546 0x69414281650411 0x954026809d0202)))) (q (q (q (w 0xb941f28473078e 0xf8c28842558ff2 0x237e1c688de8c9f 0x1c1c1fa838d0e11) (w 0x133432688df04aa 0xa8c05886d91192 0x19363f2840684ab 0x11c4237805105d9)) (q (w 0x180e301824e8db3 0x1f9627483e90a21 0x148429587170e12 0x24e6288871691bf) (w 0x95249dc3c9079e 0xa8c49a871511be 0x23cc1da42558162 0x187415148df8a3e))) (q (q (w 0x12aa12ac2550836 0x17c08a461d88a6 0x10760ae841c91e7 0x10820bec15702f9) (w 0x5640d2442182ba 0x6a60ac81a8834b 0x5fa0d3c159034d 0x56c104417f82ae)) (q (w 0x1c603880748413 0x1f7203ac1510335 0x1094227419b8a52 0x137e21484de889f) (w 0xb8a155c2950555 0xa5c17042e3852e 0x1146212845085c3 0x7ea270c42909c1)))))) (q (q (q (q (q (w 0x54c0fc41fb82a6 0x5be0a7816e83f3 0x120a242c4270909 0xa641aa4483884e) (w 0xd5e14c835686ab 0xaa20b8c14f02e1 0x55420b42a9852a 0x10560aa8414882f)) (q (w 0x200220cc1550831 0x14ac2d547dd87f2 0x1f161fe87c48b57 0x1fba400c3f51221) (w 0x14bc47047ef8a52 0x24461fb891491c3 0x24aa484c3ff1211 0xfe448c491587ea))) (q (q (w 0x17a61fa85e89233 0x1032407c52d101d 0x1504000440d8a5e 0x150e2a180008a83) (w 0x229cc5390001 0x14f4000453b8a76 0x14f62ba815e8003 0x57a2bac57702bd)) (q (w 0x15ec0af45778af2 0x57e2be815e8af3 0xa7a10bc597042d 0x171414f457b8b82) (w 0x147e32c851e853f 0x155a10bc649042d 0x17e42b145578c42 0x15962de85648ac7)))) (q (q (q (w 0x15722bec6410bf9 0x19042c0455d8c82 0x165e32185d08b03 0x15d229cc6430a71) (w 0x190c2bd45758c86 0x14ee31a853a8af7 0x170a2bbc6350aed 0x18642f045bd8c6a)) (q (w 0x630c80008b83 0xa7a2bcc6190af1 0x17c42e6429f8c32 0x15062f885408b87) (w 0x162a2e2c5f10b8d 0x16bc2ca458b8b5e 0x150e2d785428b2b 0x3a0abc157001d))) (q (q (w 0x564007415d82ba 0x56e0ad800e82b3 0x3a2d7c6b9001d 0x1bcc00745c78dee) (w 0x174634c800e8b9b 0x59a007c6fb001d 0x2c0b34007800e 0x3600681668017)) (q (w 0x10520b3c29b082d 0xa6c20c44158536 0x59e2118166882f 0x105a20ac4230829) (w 0x4cc48444178846 0x178629289148833 0x12c22f8c52d0e29 0x12440df816108ba))))) (q (q (q (q (w 0xa2c27e41bf8326 0x2c003815a88bb 0x17e6131828e8923 0x164a2fec7e10b61) (w 0x168c11446198a82 0x18d61bc88e28c43 0x1906265837b099d 0x15be185856f0229)) (q (w 0xbc2321c1150d75 0xc6418986498096 0x241430880ce8cb3 0x123a34cc70f0e22) (w 0x1ae628a848f8386 0x103a379c26f0a89 0x6242a246f7828e 0x238e2fe82928df7))) (q (q (w 0x2c00680071095 0x11040b4843c9213 0x31c066884a922b 0x24f625587109257) (w 0xa3a49fc6470a15 0x12e428545fd8bfa 0x1a6c1c281069283 0x36413b80dd0a2a)) (q (w 0x251608986ba9287 0x251e23a81bb0925 0x1824227494988de 0x2174482494b8aea) (w 0x217626984130336 0xef445d80271095 0x1c0413e86fe804f 0x3e407b884a9177)))) (q (q (q (w 0x1ae635c8510929b 0x2522277c4ef0a21 0x134c49c494985ca 0x87428b493989a2) (w 0x254610e84f2929f 0x254e27d84410955 0x254628889510a2d 0x24ec28a80b1091d)) (q (w 0x123e15184e90792 0x12124aac0590615 0x11a40d9c4630366 0x2566457835692af) (w 0x256e1e489290a2d 0xaaa47ac2db11e9 0xc1c3d982ab8036 0x6b4128495d864e))) (q (q (w 0x14540af870104ba 0x1c2c26884d711d6 0x12f24afc3c90dae 0xec420a895f075e) (w 0x172c2ff895d05b6 0x1134225857b0b8a 0x1c2c24f84a30886 0xc9c1e583cd0e06)) (q (w 0x194c314851f0a9a 0x1f8430d86570bb6 0x11040b4843892bb 0x1c040f985011026) (w 0xa1414086ff10fe 0x18c2df495f8d76 0xc1418583230076 0x13ec2208437054a)))))))) (q (q (q (q (q (q (q (w 0x250c1dc8353096e 0xa8c209870d12be 0x1c2c23b846308ce 0x108416d86d70e06) (w 0x1c3c4a1c4b508c2 0x62c227495f890e 0x12dc227c7e709f6 0x255c32987cb0826)) (q (w 0x15ec2de86090c2e 0x183c16d88f506a2 0x104c23144b7924a 0x11dc243870f05b6) (w 0x25861f682a292af 0xb541d949638a2e 0x95420d834f08de 0x1c44102870892cb))) (q (q (w 0x1c544ae870892cf 0x25424b4c7050e22 0x25a423b893b06fe 0x25a61e48709096a) (w 0x259c4b4848f0e25 0x123e38b87050e12 0x183c202831f1285 0x17b440d85a30f96)) (q (w 0x147c32989250bb6 0x1c3c1b5837d0cae 0x1c5438b84870546 0x1a6c13c85129287) (w 0x242427d813d09a2 0x12ac0f281e30882 0xc741948661095e 0x23c440d87cb080a)))) (q (q (q (w 0x259e38b86570ca6 0x259a4b4c37d11b9 0x250e38a87091286 0x184c40d8141080d) (w 0x1f54208867d08c6 0xb6c27483770992 0x11dc058870f0546 0x25964b281928c27)) (q (w 0xe2c09082a512a9 0x23d41db834f01b2 0x2fc4b2870f05b6 0x4d420286bb063a) (w 0x23c441b85db1036 0x242205fc9250cae 0x2fa4aac1e503c6 0x184c4b483ab0c26))) (q (q (w 0x1c1438489430e26 0x2fe383848f0e2e 0x168c3e5860f12bd 0x194c49285db0bda) (w 0x2542309c6570a3e 0x1c5425a861312d2 0x90c30684628c27 0x132433e84110282)) (q (w 0xddc28a825d0faa 0x1c3c15182db09d2 0x1c1438a84770162 0x183638b87130e0e) (w 0x18344a1c9690545 0xf241e683cb0c26 0x1c14384848f017e 0xee205fc7170e0e))))) (q (q (q (q (w 0xc7c25b448f9206 0xa3a25bc4050646 0x61c27e460d8282 0x141a309c44d094a) (w 0xf3c102495f88f2 0x100417d80be92d7 0x102a4b6c96b075a 0x11dc4ae496f8246)) (q (w 0x25b415084b512a2 0xc9c32b881b12de 0x25ac38b82050792 0x185c241495d8e2a) (w 0xabc22a84368907 0x1c5c24389668c2f 0x22ae22088aa92cf 0x259c26984fb0a0e))) (q (q (w 0x249441886530f96 0x195c40d8405063a 0x62c23f815e92cf 0x13ec283850b0422) (w 0xd4426988ef0b8a 0x259c38788f5096e 0x20c42028323063e 0x194c492881b0f96)) (q (w 0x1b5c381870b0cae 0x62e4ae87110e2a 0x19f2108c411097d 0xca433081450ad6) (w 0x2fc091840b063a 0x255c210870d0c2e 0xeb420082fb090e 0x195c40d8717096a)))) (q (q (q (w 0xa844a844b78e2a 0x10040918957817e 0x5144ab49678e2e 0x259c20583290cc2) (w 0x255e38b840105f6 0x504205831d0ad5 0xeb425b89570cfa 0x1c5432b881b096a)) (q (w 0x24942dd87cb0c1e 0x1a6c1e4851f0ca6 0x1c440c583cf07a2 0xabc21b418b92ba) (w 0xb6c38744b78836 0x255e20d86168ad7 0x12aa4aec09506ad 0x12b2165c2cb058e))) (q (q (w 0x2c24b3c4af05a2 0x25741d9496b92ae 0xaac18243b39002 0x9bc0af42ab860e) (w 0x105c17e842f0892 0x17142f285ff0766 0x136c26c831f053e 0x206c283850d080a)) (q (w 0x195c30288371062 0x1c3415e8653124a 0x121c4b580b10e2e 0x1b5c381870b08c2) (w 0xa8a1d9c4770e26 0xe6c33e441786d6 0x256420b814109b3 0x101404a8323063e)))))) (q (q (q (q (q (w 0x23c441b881b076e 0xb6c47a89250cae 0x1c0c38583b30e1e 0x101418e89648767) (w 0x249432b88371036 0x62c38987150766 0x12aa20bc2050e22 0x101418e84db85a6)) (q (w 0xecc20b86571036 0x1c540c582050e22 0x25641b78952882f 0x25418e8323063e) (w 0x20dc40d83b7080a 0x194c49286570f96 0x105c38782db11ea 0x1c54381870b0766))) (q (q (w 0x25610287110316 0x2c21d9c41b08dd 0xaac16d870f096e 0x1104225857b0b96) (w 0x1c0c3858477093e 0x106c36c40b18e1a 0x2c4155856b05f6 0xc9c1d687150e1a)) (q (w 0x1c2c2bd85cb0e22 0x84c26f40b18e06 0x110c0cd84058a02 0xaf414f862f0162) (w 0x206c2a4896f017e 0x195c06787cb0bb6 0x1c2c38883270ca6 0x100438a82fb0e06)))) (q (q (q (w 0xf3c1e583cd075a 0x2c60c58713012a 0xdfc20bc35b0991 0x104430b82a30a1b) (w 0x25ac38782db08c6 0x5d421e456b88ee 0x115c43f82af1003 0x13a448487e70546)) (q (w 0x24ec13d827909a2 0x2494307856b0a2e 0x1c5c1e8869b0792 0x62c3898715079e) (w 0x105a2b5c0950162 0x101427d487f89d2 0x137c10a828e880b 0x137e28f85bb0fce))) (q (q (w 0x137c26cc24309b1 0x101421683050806 0xa8c15e829f0c5e 0x107416d846310fe) (w 0x1c2c23b84870e1e 0xf2c1e687130e06 0x194c3e583cf0e2e 0x195c2ed89250c1e)) (q (w 0x136405f44df8e1a 0x2fe20087150246 0x102c148831d11b1 0x1f9c27d8441017e) (w 0x145c49d825d09a2 0x16ec3e5881b09be 0x15ac28f86530cae 0xeb438a82fb0162))))) (q (q (q (q (w 0x2541e787170792 0x25541a540958316 0x254415084ab095a 0x134410e84fb0882) (w 0x2c638a85170a22 0x182432987cb089d 0x6d428440bf8af6 0x82c0af84810946)) (q (w 0x17142ff8415097e 0x23bc30984fb0896 0x194c3e5862909a6 0x33c2a489251062) (w 0x87614688ee8317 0xf6e2de85ef07b5 0x12fc25e809706a9 0xd844ab8254889f))) (q (q (w 0xae445e843c8903 0xf0c17580f31096 0x212a26cc861077e 0xefc1e2836301ea) (w 0x108421b82b909bf 0xafc18282d509b2 0x13ec15e83230882 0x1c2c25a84d3017e)) (q (w 0x176c32987cb0e06 0x136621584950cae 0x23f22b5c0c10715 0x136438983610902) (w 0x1c1c1e4871505f6 0x1a6c1ea83d7012a 0x6dc148448187b2 0x8fc0af826f0a12)))) (q (q (q (w 0x136636b870b0806 0xc24182803d05c5 0x1364227842d0826 0x171441985d30bc6) (w 0x13ec22484470b7a 0x1c0c38588ef09a6 0x1f2c314851f0b76 0x176c49288310ca6)) (q (w 0xb8e1ea83d70cae 0x2bc184c7d50cf9 0x45408980610a86 0x1c2c19184030b92) (w 0xf541eb86d70e06 0x15ac33e40af8022 0x102c182812f054a 0x3cc35d884b015e))) (q (q (w 0xb5406c80ef009e 0xf241b083bf0786 0x2fa057c3d90d36 0x1c2c191832705c6) (w 0x134c1ea83d70e06 0x1204171870c817f 0x206c05787130e2a 0x147c40386570bb6)) (q (w 0x128a171c0950e0e 0x66c0c58479043a 0x2fc20582e30e22 0xf54057871309a6) (w 0x1b5c381870b07ae 0x201c04a87070e2a 0x176c32987cb0a3e 0x33c2a486571036))))))) (q (q (q (q (q (q (w 0xac4018802e815f 0x1aec4a680c900d2 0x198421a811502d2 0x102c19482fd05fe) (w 0xf141ed80d9027a 0x118c26a82d505ae 0x185c3868413097a 0xd3c1ac82a3057a)) (q (w 0x121c387842111fa 0x1c0c38580b108ee 0xf24200871505f6 0x18a4302851f100e) (w 0x249430786530f96 0x2bc38b86571036 0xbe25a80950e0e 0xbe4018c28d0945))) (q (q (w 0x13ec225813d07b6 0x1f2c381870b0fce 0x102c06785490ca6 0xaaa034c6571036) (w 0x74c0af84430b86 0x112c09e83db05ea 0x11dc24f84a3089a 0x1c2c03484d71272)) (q (w 0x176c1e486d70e06 0xc9c20580cf0a92 0xc2034c6571036 0xdac439895108ee) (w 0x1c44193840b00d2 0xf2438a84b5005e 0x195c40d86530f96 0x2bc38b80cf0a92)))) (q (q (q (w 0x206447e402f812a 0x18c420280318882 0xf24381870b0b8a 0x13ea034c7170e0e) (w 0x1c4403483710062 0xc741918327063e 0x1c5c1e4871505f6 0xc6383871306c2)) (q (w 0x219c06480c1122d 0x102c18282a50716 0xf0c16a804f0062 0xbc3898361077e) (w 0x1f2c2ed881b015e 0x1c1c1e486530cae 0xbd4231402f812a 0x504184403185f2))) (q (q (w 0xbc04ac8f100d3 0x23a4118843c805f 0x257a057c2af08aa 0x3d445c40b189a6) (w 0xb3c1698818817f 0x66e2d882928317 0x241a10ec86f081d 0x994423423185a6)) (q (w 0xaae1c6821c851b 0xf12017c02f045d 0xe4c411422f85aa 0x1f9c448828e857b) (w 0xb8e1f282a285af 0xbf62bb858700e9 0x1faa184c7e90811 0xb40be4393864e))))) (q (q (q (q (w 0xd3c16a888e805b 0x10da201c3c3078a 0x24d2016c439005a 0xbe017842d8732) (w 0xa8a225c04d0349 0x112a1d1c3a90746 0x187c28b425984b2 0x96423a43a98916)) (q (w 0xa3a12cc3c50752 0x3cc1e143a984ca 0x113613282908897 0x120632986290979) (w 0x122c26cc27b0a2d 0x9e413d89088ad7 0x6641a985428b0f 0x256c2e48701091e))) (q (q (w 0x1c0c38583cd0796 0x118c23b84690dae 0x2b4065894486a7 0xf442b5869a891f) (w 0xc74258456b8792 0x170e18e84ae8b7b 0x44a2e9c1e30965 0x123428945ef8166)) (q (w 0x184e15984368c13 0x1fe216fc04105bd 0x1c4321461f86ee 0x6ec0d2464380b2) (w 0x76c2ba858c8fd3 0x1ac033884a83b7 0x130c10784e08b1b 0x13bc1514819897a)))) (q (q (q (w 0x45c35d44ef9136 0x223e06c864290cf 0x219a448c2e30789 0x219e02c80ad023e) (w 0xc5a04ac0950e11 0xdf430f40498092 0x243c05681168c3f 0x1b4151835d0d76)) (q (w 0x223a46cc0590b1a 0xb943fc83c506c6 0x9e04f8026911f 0x242617287f9078a) (w 0xacc40f86490631 0xd64063890e8c93 0x94151884b02fa 0x207c18c82d305ce))) (q (q (w 0x142a48bc18f0566 0xc341df493589a6 0x18e631c84069273 0x15ec00f85cb0551) (w 0xcbc19684d50862 0x1c4410189370886 0x1c3401787030e16 0x1192101c6530c0a)) (q (w 0x57c23d84a1035a 0x140421885c5030a 0xcbc19684d509ae 0x1c2c38889370886) (w 0x186c20986d70e06 0x194c30287e10c6e 0x61638689250c1e 0xfc223dc57b0b95)))))) (q (q (q (q (q (w 0x75c2a245cb8542 0x5ac218493783a6 0x36408a493b8892 0x940be49458d76) (w 0x219e43387fe929b 0x254e159890f071e 0xb9c35d814111d9 0x30c49580cb0cfa)) (q (w 0x30e056802f0e0a 0xf0a476c9150a01 0xc5a48ac4cd013a 0x24ae2c6884b05d2) (w 0x25561ad84e50991 0xa8c19b845b120d 0x257619b88c292b3 0x250e243818b1285))) (q (q (w 0x1bfc11e88ed0455 0x2b43e286bb0196 0x1962476c2b3121e 0x121c4b3495f855a) (w 0x25ae2e2863092cb 0xc7424f85f70815 0x184c21f8441122e 0x111416f45f78566)) (q (w 0x1a64307854908ca 0x1c2c2098925019e 0x1c4423c802f0e06 0x114c30942df8e1e) (w 0x10bc22089068d33 0x1f62483c319054a 0x223a3ecc4fb063a 0xad42fd831b100e)))) (q (q (q (w 0xb9418e84df0816 0xf6434d83c91212 0x1c2404a83cf0e0e 0x1c3226fc02f0e0a) (w 0x108416f84790bee 0xbc38284df0e1e 0xf3c38383d707aa 0x1c443898709012a)) (q (w 0xadc18d42df8e2e 0x1fe419b8860856f 0xf3c38383c91212 0xbc3828709012a) (w 0x245c26987d889bf 0x1a6421f84410e2a 0x25622fbc2b30c26 0x45406c83c306b2))) (q (q (w 0x22ba34cc90700b2 0x134c27d844f0582 0x102c18e86990e2a 0x18dc2a586270c0a) (w 0x195c49286530be6 0x17dc38684130fc2 0xf541e487030e16 0x2541e7870707ae)) (q (w 0x1c1438787170e12 0xb7c26f8421005e 0x11a226fc7170e26 0xcdc41c45f78332) (w 0xd641b182a300e2 0x1aec07783c305be 0xf241ec869b09be 0xf3c383802f0e0a))))) (q (q (q (q (w 0xb7e38480950e2e 0x2b426fc8691231 0x212c15a88cb0046 0x36407780f30d76) (w 0xf241b088430786 0xbc38283d90d36 0x1c5c1e7870705be 0x240216fc709012a)) (q (w 0xd9c225417b82f6 0x243c1bb83688897 0xc64025884b0046 0xda2025c2b3103e) (w 0xeaa34cc953071e 0xd34085810901ae 0x163402182cf04ee 0x1c1c174831b0c86))) (q (q (w 0x1c02021c04b0566 0x11ac47685191252 0x1ffc3fd837706fe 0x168c40383c9059e) (w 0x1c542fa87cb0bf6 0x1f5433e82b30636 0x201c34c804b01af 0x1c2438380950bf6)) (q (w 0x426017870505be 0xc3c1a68369105d 0x10c42581090b1a 0x17ec40386990096) (w 0x2541e483d10d36 0x1c1416f87090e0e 0xddc3e84043805e 0x212c06487d5121e)))) (q (q (q (w 0x1aec038831b05d2 0xacc02586990086 0x17ec403802f0e0a 0x202c3ee88ba8087) (w 0x184c23589508213 0x243c1bb82a305a6 0x19f408486bb018a 0xc643ea8059085a)) (q (w 0x2541e48709103e 0xbc38282b305be 0x23641a682a2861f 0xc3c21682cf01ae) (w 0x2542fd88070086 0xb7c383802f0e0a 0x15cc08440438e12 0x16435d87d50cfa))) (q (q (w 0xc74330831900da 0x1c44021840b11c2 0x1c1c01787050566 0xc7432440438e12) (w 0x10c3f085f30816 0x10e01787050e12 0x115c256818d0879 0x63624385170b0e)) (q (w 0x129c151837f0a35 0x185c0c785870c92 0x634210843f086e 0x1a6c16f83c90086) (w 0x1c2404a870707a2 0x10e01787050566 0xc3e04f8099121d 0xbc4216818d01ad))))))))) (q (q (q (q (q (q (q (q (w 0x201c321831b009e 0x12c18e840b0bf6 0xacc02180d9061e 0xf4434d82df0792) (w 0x1c1438480950e0e 0x163442f4043805e 0x514083404b9256 0x45433e82770152)) (q (w 0x16403686bb0212 0x14043ea892081af 0xa8c1c787150886 0x12c06b8319055a) (w 0xf4434d82df0792 0x1c340178705012a 0xc7432b854b0c6e 0x17cc47086610816))) (q (q (w 0x42638487110fc2 0x125c218801f085d 0x20641d7846306a6 0x1c342828413030a) (w 0x189c30786570bda 0x18c43298605124a 0x1c2c388832f0b8a 0x1c241e683cb0e06)) (q (w 0x80c38a4185812a 0xa8c129838f0976 0xb54156803b0772 0x5c18b83190a86) (w 0x1aec08a87c500b2 0x3c407680d90e02 0x1c3c02581090112 0xcbc33085c9030a)))) (q (q (q (w 0x169c20588e1063a 0x24942f9854b0bda 0x1c2c38887e10cae 0xf3416f86d70e06) (w 0x2541e8869b0796 0x3c601787050e12 0x11bc23882e90349 0x426243856b12b6)) (q (w 0x1ec1c480ed0145 0x241ae80ab03d2 0x1f418b86430986 0xcd416a83b1075e) (w 0x11dc2ef84630546 0x110416084ab0af6 0xa9415682b5085e 0x1814205831d0cb2))) (q (q (w 0x17cc2a5860f0c4e 0x1f8432b89250ca6 0x1254084870f0826 0x10c386841f01e2) (w 0xf2c1e687030e16 0x1c1c1e8869b0e26 0x1c1404a82df0e12 0xb4c3fd4043805e)) (q (w 0x24cc205407b886e 0x1b44a280d68157 0xa42036c0590b1a 0x1f7c44740d784ba) (w 0x2424172831d0636 0xacc04a83c90e12 0x5f2076c02f0e0a 0x243c45e80d9091e))))) (q (q (q (q (w 0xb443ef88610786 0x10fc48b818f063a 0xacc07684210c26 0x10c04a83c90e12) (w 0x1aea076c02f0e0a 0x364321811501ee 0x125c49e40f180b2 0x11dc152842f0882)) (q (w 0x3c4231831d0632 0x152c30786050816 0x195c49286530be6 0xb5438784130fc2) (w 0x1c241df83c30ff2 0xbc38280950792 0x1c4c076870d0086 0x616172825881e3))) (q (q (w 0x102c201831d004d 0x24942f9860f0c4e 0x61438784130fc2 0xb7c04a83c90e12) (w 0x107c01787050086 0x3c438980ed0e1a 0xab443388e8804f 0x224a021c2550542)) (q (w 0xccc3888109098a 0x10c1b2804b0cc2 0x152c205831d0792 0x1c143f086570be6) (w 0x9c3848095005e 0x145a021c70705be 0x118c23b849b01ae 0x15f418b816705aa)))) (q (q (q (w 0xcbc330883300da 0x183c20588e1063a 0x24942a5881b0b62 0x1c2c38886570fc2) (w 0xf2401787050e06 0xf3416f8027096a 0x2541e8869b0796 0x1c02025c70f0e12)) (q (w 0x168c3e588eb11da 0x17d4274835b100e 0xa8c33e87150bf6 0xcdc3ea842d0816) (w 0xbc3828649063a 0x254021842b0096 0x1c2438382df004e 0x1b615682a28097))) (q (q (w 0x107443f895f0545 0x195c40d840b063a 0x9c01787050096 0x10e021870905be) (w 0x102c280849d0525 0x1f8440d87cb0b62 0x1aea025c6570ca6 0x212c064802309be)) (q (w 0xacc487830f015a 0x1f5c2d540d781b2 0x30c35d86ff0226 0x212c1c580c9015a) (w 0xeac268809d055a 0x107443f84c9099e 0x3643ea867d01ae 0x210c1e187f90e2a)))))) (q (q (q (q (q (w 0xf243848361085a 0x10c16f8027012a 0x1c24034802f0e0a 0xbe1c882a2804f) (w 0x20a2021c2e71095 0x2314013406989a6 0xb240c58658804f 0x30e2998708812b)) (q (w 0x35e20783a51045 0x30a076c0b311fd 0x17c401340c3872a 0x942013c0270186) (w 0x168c11540c38a9a 0x4261bb88fc81e3 0x1fea0b3c0df0769 0x15c427e41858836))) (q (q (w 0x80e1ec864c831b 0xd8c1c58311078d 0x90c396425581ee 0xad41de831a84b3) (w 0xddc3ff42779196 0xb7e46582b505a3 0xba607080e50a85 0xcde11f826d051d)) (q (w 0xd36006800b0db9 0x24521a9c1c70879 0x19641be837f06ee 0x2f41b2890e86bb) (w 0xd321b4c35d0756 0x106c286434d800e 0xe96039831a8713 0xefa10cc2190a29)))) (q (q (q (w 0x170a04fc3c5013e 0x25ac20243ab88ee 0xec62998656875f 0x20404181910041) (w 0x2060c7817e8043 0x20e1d9841b128d 0x6460ff84e70995 0x1521ecc1bd095d)) (q (w 0x15608281070382 0x21b43c288c90999 0xe2c156809d01b2 0x4a444583630132) (w 0x1cdc07986a70d8e 0x1a22082c80d01fa 0x41411b8571073a 0x4e44364105912e))) (q (q (w 0x11dc4b4410781b2 0x21d430884630ffe 0x8c11488770b3e 0x1bac15a88cb015a) (w 0x7cc083869501e6 0x8f41de82e705aa 0x1f5444a842d0da6 0x104c1fc880d1116)) (q (w 0x2282083c88d114a 0xfe408386bf04fe 0x18fc0568620820f 0x134437585ab1196) (w 0x133c26481e9013a 0x10ac20e81070da2 0x8f41de82e7111a 0x1f5444a842d0da6))))) (q (q (q (q (w 0x41e1fc880d1116 0xdfc28085370999 0x10f43ff84210882 0x1bac45e8023087e) (w 0x243c18782b3015a 0x225411e81070d96 0xef421687d50da6 0x222c28e888d05ce)) (q (w 0x2282083c3f9101a 0x11c375813980ee 0x222c18782b30636 0xad409c831a8383) (w 0x230449c41399116 0xd642ce430f8716 0x225a1dec80d0546 0x26408386eb019a))) (q (q (w 0xb9c46083c30807 0x1b1c445830f077a 0xce440682a306b2 0x264375430f9116) (w 0x21d43f743398782 0xa8a1dec6d30826 0x230c202c80d0b3a 0xc5a247c30f1116)) (q (w 0x19e187888b00ce 0xc5615a806b0629 0x123a24bc06f1141 0x1baa247c80d06c6) (w 0x222c18a848f00ce 0x1ac18c4067861e 0x52c010406b856a 0x14540c981c300ae)))) (q (q (q (w 0x3cc216837f037e 0xe4444682b30776 0x1bac18c82ad0546 0x19c173830f00d6) (w 0xf0a010c88b101a 0x8446740579136 0x1bac1b18319055a 0x19c173830f00d6)) (q (w 0x13d2010c80d1116 0x10840be84cd02c6 0x16aa0a5c437087a 0x8c446743158c6e) (w 0xc441c58099111a 0x1ac37583630042 0x203403382e7061e 0x143c12d43bb9116))) (q (q (w 0x78c2558289034e 0x15c1e1885b05a6 0x26404d80c70776 0x84188806f0716) (w 0xc3c03586eb06c6 0x203403382e7111a 0x133c36840219116 0xc3c24b831880af)) (q (w 0x33437541a79116 0xab40d34311818e 0x1ac37541a79116 0xb9c201838a8777) (w 0x2282201c88b101a 0x41c44b848f8506 0xa8c44d83590786 0x203403386c7034e))))))) (q (q (q (q (q (q (w 0x10b41de86d0834f 0x125e1b1809d099e 0x2394368838f0779 0x107437582a3092e) (w 0xacc15a82ad109a 0x222c40682e7054a 0x229401086cf034e 0x15a1dec067111a)) (q (w 0x10b404d86d310ba 0x10741dd83630716 0xb9c16a830f0856 0x2234452888b101a) (w 0x1b5401086cf00ce 0x52a02bc3bd034e 0x10841ae836905a6 0x10b4188809b00f6))) (q (q (w 0x1bac03783630716 0x2034445806b0632 0x52c02b884c8297 0xb9c01081a7077a) (w 0x222c1878067111a 0xccc4354021901a 0x19e11881be80af 0x20bc19c414b885a)) (q (w 0xf0a0d3c80d1116 0x52c46081a70806 0x225c11e80570d9e 0x197c363880d0622) (w 0x10ac45286d50042 0x225421686d30716 0x11c1e040578faa 0xb9c189831b1182)))) (q (q (q (w 0x203444580570297 0x69e46081a680af 0x222c02b82ad0809 0xc3e15688be8463) (w 0x6fa19cc88b00ae 0xf0c24b86cf085a 0x10ac20e88a50672 0x1bac156830d054a)) (q (w 0xad4406823105ce 0x127a02bc88b00ae 0x21d422184bd0f86 0x22820dfc51d0da6) (w 0x2564033423180e6 0x10ac44588811116 0x19e406805706b2 0x197c199842d037d))) (q (q (w 0x1b5423c86c70042 0x214c03386cf114a 0xd3c40683610da2 0x2574151405780ae) (w 0x11d40dd849300cf 0xd841ac841f08de 0x6fe446880d1116 0xc363fc88c111cd)) (q (w 0x15c0df87f9061e 0x15e215880d1116 0x4e4375804711a9 0xd8c44583130636) (w 0xd64445806d101a 0x1dc4634047901a 0xab41b182e70dd6 0x222c02383590546))))) (q (q (q (q (w 0x6fe4508047901a 0x20341df81070785 0x103442d86ce820f 0x1ffc369887d0392) (w 0xf8c15683990736 0x41c0a183c91136 0x6fc4508283112e 0x1b1c406888b00ae)) (q (w 0x210202bc0210cbe 0xb4c3ff843d0396 0x41c44d83e31182 0x243c0a58311112e) (w 0x1b2c15980210d8e 0x86406888b00ae 0x10b4151861700f5 0xacc44681078842))) (q (q (w 0xd8444580570d96 0x23520dfc80d06b2 0x222c0df881f0382 0x8440680570d96) (w 0x18fc11e80f08043 0x2b418884fb112e 0x243c3698875112a 0x5a40df842d0faa)) (q (w 0x108421b843f0882 0x1b2c159851d0da2 0xb9c446802100ae 0xc52010c88b101a) (w 0x8ac266882509a2 0x10f437581690136 0x1ffc11e82d30046 0x22541be88970546)))) (q (q (q (w 0xf0c05683110da6 0x243c201842d0faa 0x2034173802106c2 0x15c36582b30d8e) (w 0xd8c1e040219116 0x203401288c10dd6 0x222c159831b103e 0x15c36580210382)) (q (w 0x4e41b186ea804b 0x9421f8421061a 0x70445c888b0566 0x203401080570d96) (w 0xacc010831b0462 0x8644580570d96 0x10fc220816910f5 0x18dc2e74025886e))) (q (q (w 0x8a445e8825087a 0x13340f4809b02b6 0x1e1c11e80250842 0xe441bf838f112a) (w 0x225c056830d0a3a 0xfe4159814b0622 0x222c487880d0042 0x13fc0b48826804b)) (q (w 0xb4c3c3843d047a 0x133426882a3085a 0xc4444b80ad0a3a 0x1bac05e88950136) (w 0x52c01287ff0046 0x203401083f90566 0x94083888b121e 0x203444582b3061a)))))) (q (q (q (q (q (w 0xe2c0d38312804b 0x15e445880d0296 0x7cc450827f0e6d 0x18fc2d180f18452) (w 0x1e1c28e84410a02 0x3c2083c02107f2 0x10b43c3823d015a 0xe2c0a58311112e)) (q (w 0x203444587d5112a 0x1e2209cc02107f2 0x13fc23b84d312d2 0x2094308863708c6) (w 0x841fc851d0b3e 0x8f416a88a50272 0xc4444b842d0f0e 0x1f5444a838b0296))) (q (q (w 0xc34429878500ae 0x222c406802107f2 0x1e0a09cc025109a 0x118c45884770956) (w 0x167c41286110c6e 0x41c09c87b701e2 0x94426878510a6 0xb54056830d114a)) (q (w 0x225c2168787047a 0x22541c5814b0622 0x203444580570faa 0x56a02bc02107f2) (w 0x133c3ff809b0046 0x10740a580570a1a 0x2034445830d0716 0x187c4064023804a)))) (q (q (q (w 0x222c01182ad0546 0x15c20e850c80af 0x8c15680250546 0x123c08240579116) (w 0xfe4406837d0786 0x8c15a86eb0042 0x77442b40f19116 0x9ac353410582c2)) (q (w 0x41e1e483e50a16 0x36c1e083e50d4d 0x112444f413981b2 0x10bc227819703de) (w 0x1eec3128251049e 0x192c322826b0a9a 0x14741f281070d4e 0x1ba43be880d075a))) (q (q (w 0x134c1b5802107f2 0x4e41c787871086 0x22743c480ff0e6e 0x229442980f105ce) (w 0xa94012884d101a 0x1e144458023055a 0x187c01083f900ae 0xab4151888b101a)) (q (w 0x2284023888b0046 0x8e04d815a8043 0x961e388d30789 0x133c264821b0411) (w 0x15e1b28804808f 0xe2a078c47f0a11 0xd8426741078576 0x132410d84ce8273))))) (q (q (q (q (w 0x82426741a786c2 0x820d3c361034e 0x63c0be41bf850e 0x1c1a0e0c437087e) (w 0x50434341c9837e 0x98c09d82908397 0x7241fa87088463 0x6fc38441c9837e)) (q (w 0xad647488ce84d7 0xaee23a87e908dd 0x1c12186c2d30879 0xc3e13583f7037e) (w 0x82188c2b3087d 0x47c010407180e2 0xc4e1ce800e823f 0x72412a8071061d))) (q (q (w 0x1c608f8021061e 0x8dc11c83130cf5 0x47c09e886c823f 0x17440ae81a70b8e) (w 0x1c1208fc6dd0dc2 0xfdc0df811f04ee 0x364140828504d6 0x72409080f901de)) (q (w 0x92077c02100e2 0x9618d8317058e 0x32442582e701f2 0x95615782a2823f) (w 0x84077811f0e09 0x9ac1fb81c9037e 0x31409040ef80e2 0x8403880ef01ee)))) (q (q (q (w 0xacc0e040718392 0x1c408c802081df 0x1c408d80208233 0xa5423d82a88237) (w 0x4860f98226823f 0xad401283630085 0x1c241fa82df0e0e 0x10e08c81bf0236)) (q (w 0x46615982d1121d 0x46e1bb83870ffd 0x233a021c043061d 0x130a0dfc38b055e) (w 0x216c15141c98c4e 0x8408e804284d7 0x104c3b9402180e2 0x1c620984be8087))) (q (q (w 0x1aba08ec3610991 0x9de39f86cf01b6 0xa8a154c48908e1 0xc9c18342c792aa) (w 0xc3e297891a85a3 0x3400580070dc1 0x1c00585ae8627 0x18e427f4315801a)) (q (w 0xd7645684f28673 0x13c2082c48d0209 0x21bc258435d86ba 0x1cdc1e8869e86d3) (w 0xe6e24384ac871f 0xf1a083c365020d 0x138c28942ef85de 0xef620987248777)))))))) (q (q (q (q (q (q (q (w 0xfc21a1c3430545 0xe0c4b088231136 0xbac07a83c48783 0x100e193840887cb) (w 0x224a202c4430941 0x145a206c487129e 0x12b21e0c5130782 0x12341ec443788a6)) (q (w 0x259c0ee86ba87b3 0x2374437447b891a 0x1226246847b1046 0x8436385330fd5) (w 0x197c09d831d0912 0x11ec1e0827b0d2a 0xf444784489891a 0x125e299813d091f))) (q (q (w 0x2aa080c04f0201 0x134436984ad0882 0x1b1427783e30a22 0xa8c09e8533092e) (w 0x12241a380210d8e 0xf0413d81bd0d2a 0xd1e246831d08f6 0x20421f1c37d07e1)) (q (w 0x121c289447b8a66 0x125e16d83b68913 0x145224ec3450545 0xb4c25b44a184f2) (w 0x82400482ba894f 0x42a0b9c17502e6 0x10e2085c69504ba 0x68c18a845702e6)))) (q (q (q (w 0xecc23a80830376 0xeb417641738836 0x6fc36241758566 0x27404d805102ea) (w 0xae42d741758142 0x5d602881750347 0xae41b2c3650b5d 0x106c0288175099e)) (q (w 0x27404d81be82eb 0x1904175835f0346 0x68e20d82af0546 0x141c28483d30215) (w 0xe1429087e10c8a 0x21fc26486d509a2 0xfec022804f06b6 0x18d40d186c505da))) (q (q (w 0x11c423b82af0546 0xacc361841b02ea 0x13b40b9410b8da6 0x19041ad887f0992) (w 0x42c15c82a30836 0xa8a085c42d055e 0x13ac041817388aa 0xc540fe84cb0c82)) (q (w 0x1440d0819f0382 0x106c21f818f0006 0x16ba041c10b0fa6 0x132c0d280a102f2) (w 0x5d627381910992 0x7fc2d781790349 0x64626484cb0142 0x249c35d817906c9))))) (q (q (q (q (w 0x5d40c884ed09d6 0x42c20d843f02ca 0xd1c25740838106 0xc540ce86ba82eb) (w 0x106c21f818f0106 0x1ea041c10b0fa6 0x11c4085842d090e 0x8220c8c41b0106)) (q (w 0x1aec0b2817704fe 0x117c15084f50996 0x42c3e9843f031e 0x11c40c8849302ca) (w 0xb1a0c8c41b0106 0x42c3e9819108b2 0x13b420b41918836 0x6441548173062a))) (q (q (w 0x42c3e9843f031e 0x19020c8c41b0106 0xaa40b983150402 0x42c3e9843f031e) (w 0x6760c8841b0106 0x61615084e50309 0x61449384590545 0x80426483150916)) (q (w 0x1f4c21f818f0142 0x106c04184710216 0x13d20c2c19d0322 0x124a0c8c3150916) (w 0x11640c8816509d6 0x61426586410546 0x63c0418471033a 0x106c08587d3087e)))) (q (q (q (w 0x42e17283168107 0x504299823711c5 0x104c3fa80ce830b 0x20e04186d0831f) (w 0x17520c8c1250bdd 0x232428a419d8b16 0x820cfc2cf1182 0x13a432741a1918a)) (q (w 0x6fe293844c8347 0x12420fec3fd123d 0x148449a41ff801a 0xa8629188b28403) (w 0x23ca154c3fb11a1 0xff440542c787fe 0x256167809485db 0xec219bc521066d))) (q (q (w 0x14bc201434787f2 0xd96299860c86bf 0x23ba1c2c5290a9d 0x14bc10243b18a42) (w 0x2ae29580aa840b 0xb421d9c52f0889 0xfdc1af42d187ee 0x2c629480b086bf)) (q (w 0x23d2102c3f70409 0x149c14643d387f6 0xff61318846851b 0x100e29d855500c9) (w 0x9220bc4130861 0x1440d2443985ca 0x3a0d2c47108de 0x1116003800b001a)))))) (q (q (q (q (q (w 0x5d2226c2db08d1 0xd743044175891a 0x340ae4459891a 0x1d9a003c0070016) (w 0x16b2005c6710656 0x1dc15b400d8af2 0x3fe17580fe856f 0x22fa195c35d0a25)) (q (w 0x12fa22fc38b0592 0x191c10044718c4e 0x7cc114448b8a42 0x12de47d85148923) (w 0xb2262c0db0d49 0xb6c3b6402d88a6 0x3a426244538eba 0x1cdc29588f0898b))) (q (q (w 0x14ac3f540218042 0x37c07486948993 0x133e1b082b48997 0xd841e182d3117d) (w 0xffe1ff856e89bf 0xa3a0c8c0db0321 0x1ea2272c237025a 0x238a273c5310a5a)) (q (w 0xf542e244ed8472 0x13ce121836489e3 0x172227ac26d0de5 0x13c2283c3d707aa) (w 0x5e448044f187ae 0x143e00e817082f3 0x42a28dc08f03f5 0x16040b8451d80de)))) (q (q (q (w 0x184423241718a7a 0x14de172809e8a63 0x120a2a1c0e50a69 0x30c28f44838aee) (w 0xfe409a85fc8187 0x153e05b853487f3 0xe6a2aac1950399 0x1642aa456b88ae)) (q (w 0x15ce0cf840e8adf 0x14f2270c36f09c1 0xe7c10e45778b02 0x161e2688892873f) (w 0xd0e20783a10685 0x11421d0c4e30a29 0xafe2188435057e 0x14f421ac0e10a85))) (q (q (w 0x138e05a854e88a3 0x138625f84e10985 0x15142be8633082a 0x23dc45445438a7a) (w 0x105426b84be8a9f 0x14522bec5ff02be 0x121c257458b89d2 0x221402680248b1b)) (q (w 0xd14454459d88ea 0x11541a284b08b3f 0x16be2cf89628b5b 0x14b4221845d0809) (w 0x11761f588a2880b 0x1a720a4c1490685 0x18640fd43438472 0x1ec41e787788b87))))) (q (q (q (q (w 0x14ec2b380ea8b8b 0x54c04985c281d7 0x159e0ea82928a77 0x3413945c3846a) (w 0x14f2139c20d001b 0x18c07545cf8466 0x6f421b40eb80c2 0xf3c49f45d18386)) (q (w 0x21f412c867e8bab 0x19cc11c866284b3 0x16f622085bc8bbf 0x17f22f7c5350c29) (w 0x17c636986bd0472 0xc2441b82f3076d 0x21a179c3cd124a 0x3a438c4087863a))) (q (q (w 0x18661e4840c8c1b 0xffa05dc55f0175 0x180a1ffc295052e 0x50c32e455f83e6) (w 0xec2a04621827a 0xd0e1a186b28c63 0x18ce38e82390ed1 0xd361a682390889)) (q (w 0x1a8a222c3e70a2d 0x4f41fe4639827a 0x1d4c3f843fd8a66 0xaa231fc6f10f1e) (w 0xaa639e869f07a2 0x190e3a282ed0da9 0x19e2323c1410d19 0xaea325c1350282)))) (q (q (q (w 0xdc41d742bb85ca 0x69624381a486e3 0x1dea1d7c6430ef5 0x572321c74501d2) (w 0x1ea326c0c7019a 0x110c3fb407b8566 0xe3e1c787348c9f 0x18dc196832f06e1)) (q (w 0x1f8426488f1070a 0xbac05f432d8886 0x5660ac8474817f 0xbae32e83330d5d) (w 0x1162197c3f71239 0x109c241437182ca 0x116629587da87ef 0x7c21fcc53307f1))) (q (q (w 0x14942ea41f182a6 0x80e29282028907 0xcba247c3f5091d 0xfec24b432f8a56) (w 0x125e29684ec87f7 0x80a1fac3f50905 0x4943574203827a 0x37c3b841258d9e)) (q (w 0xf7c20744838d56 0x496092868c89db 0x47e218801f023d 0x1de2218c0db049d) (w 0x131436245d587a2 0x37c1fd465d8996 0x19ee0a086808cc3 0x9a33ec3830999))))))) (q (q (q (q (q (q (w 0x4d434a46878506 0xf9c1e14699827a 0x57c00b86308d37 0x1aee1f386b28c63) (w 0x12236bc2830e29 0x9042b3404980a2 0x22240dc837080a3 0x16c416b41a5834a)) (q (w 0x86c10c42d78fc2 0x86e12081da8433 0x159e0a181410cb5 0x1fe232dc0c7099d) (w 0x1b621c3c8e7070e 0x24c41fd46e1890e 0x17c60d085f087f7 0xed60d080e90769))) (q (q (w 0x1b12375c05f0ce9 0x4b433b46c5826a 0x1c060d088f08de7 0x1efa0b3c93102cd) (w 0x1c160d084e50166 0x19aa146c1a10519 0x4fe2b38689027e 0x1c7a2b3c6c50ed9)) (q (w 0xfec3c046c58506 0x8aa1fdc1a10eba 0x9a11dc23b02d6 0x1c260d08707850e) (w 0xfba379c1290de5 0x23c21f7c8c506fa 0x6843f0470b8c96 0x684478876c8e1b)))) (q (q (q (w 0x11ee23d86848e1f 0x1c3a330c6610d4d 0x4a436341cb8396 0x1b1a342c6990d4e) (w 0x24c43c0845303fa 0x7842d646998342 0x106c43f83f08e1f 0x1c5e11f853c8e23)) (q (w 0x59e0d081670d4d 0x1ede1f782bd07c5 0xf240d087070d31 0xfbc3db83eb107a) (w 0x1f54384870a8e0f 0x6841f5883d0792 0x1c1e3db83ef0e0e 0x72e3b687d50395))) (q (q (w 0xfac41e89430e0e 0x1c1e1f783c90f6e 0x20dc3c086610eb9 0x6841e48925057a) (w 0x4f4357466187de 0x6844788639040a 0x139c1e486610c73 0x188c30146618e0e)) (q (w 0x37c131834f070a 0x1a9c3c181670efe 0x18e40d084e70f0e 0x139c1e486610e22) (w 0x59e1f782bd0e0e 0x16ec14782390d89 0x98c20385fb004e 0x1de43b686a5027a))))) (q (q (q (q (w 0xfbc1e482bd02ce 0x59e0d0870709ce 0x32c0f487ed0e41 0x134422f84cd015a) (w 0x1a641e987e7069e 0x6843c0875d0792 0x32e3c386890486 0x32c253864f0efd)) (q (w 0x25843ea86890486 0x1c1c27387870f06 0x6841f7816707d6 0x191c102847a8197) (w 0x1f540d084e711e2 0x72c38383c90196 0x1c1c273816707d6 0xa4a065c3ef0792))) (q (q (w 0xe541f1416784b2 0xe641f789610196 0x68442340cb8196 0x8160d085fc8397) (w 0x1bcc33c81370d29 0xde433e43d3872e 0x78c0f2831286f3 0x7960d0802683c7)) (q (w 0x8639b867b0041 0x821f1c2bd07dd 0x10b41e487430faa 0x32010c0cb07c6) (w 0x684329400d842a 0x8560d084968197 0xa8a1f1c27f0dfd 0x9fc01343ef894e)))) (q (q (q (w 0x860d08021004f 0x1b4a013c1a1004d 0x237a23dc787026a 0x121c1e044978342) (w 0x17f60d0868689cf 0xce2311c1690399 0x68408943398342 0x45e0d081168227)) (q (w 0x101a205c1a10815 0x68408a44078342 0xede0d083b6822b 0xee2204c1a10811) (w 0x68440743b98342 0xc1e0d083068c73 0xc2a182c1a10609 0x68442c430b8342))) (q (q (w 0x194e0d087c88c8f 0x2072330c1a111fd 0x6841d846798342 0x19ee0d0890a8763) (w 0x1f9a33ec1a10fd9 0x68428f46878342 0x1a660d089248a3f 0x33a32bc1a10cad)) (q (w 0x68430340cf8342 0x1b160d0892e8c0f 0x63a379c1a10fd5 0x684240418f8342) (w 0x2ae0d080aa8903 0x61222cc1a108b1 0x68418441858342 0xe160d083848613)))))) (q (q (q (w 0x122a328c1a10ca1 0x684301448b8342 0x6460d081908c07 0x80a264c1a10991) (w 0x68417942038342 0x30e0d080c285e7 0x3b21fec1a107f9 0x6842af40ed8342)) (q (w 0xcb60d0832c8abf 0x1fda327c1a10c9d 0x6841c946ff8342 0x12e0d0804a8727) (w 0xb5a383c1a11245 0xa1c36841a18342 0x8c43de811485af 0xb9c2e3423181b6))) (q (q (w 0xc7c1e684088b8f 0x1c4606d81148e17 0x16fa3dbc2830e55 0x243a045c3730116) (w 0x175c204437386c6 0x1b4414387128b7f 0x201c28f45d7826a 0x15ce1f585728f77)) (w 0x1e123dfc3a71045 0x147a2ebc5d71042 0x4b416b47c38b76 0xb5e38985d70d1e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,124806650757288),(5,8929151952371149840465),(6,2515308499047396165929477815418908),(7,1116972981198831736),(16,133605495619790),(17,98416425255046),(18,986402131404865678),(19,187),(22,75264524642109965081100456),(23,1638553),(24,1630361895557636173),(26,1121528813870252208),(33,8634058074443668545626),(35,8966135548799832473746),(36,114363102224523),(37,4722911480553474031648),(40,11806492734449621663761),(42,66496823744058005491155082),(43,133605830647955),(51,132505379922122),(52,4612231017208245321760),(53,114363102011527),(54,14228775111),(56,13651113095330943262770),(58,1342130966025822218),(60,1058466323049865370),(61,1117024664487215311),(64,1049465169229701254),(65,1058472916629209118),(67,6493974569610130817105),(69,16617236399593237087901235419493253126),(74,1139543211507310793),(79,120960977551507),(85,4464634540575601328160),(87,1085494517883805879),(88,114852565094406983399596124),(93,14462490561363849658374),(95,1094503916765421707),(97,576493741612023834),(101,3440768),(103,3473536),(107,1139547610023592096),(117,14955417426364607916704153666395979791),(118,16926990841650492131713038),(119,8523413689381267292294),(120,114852675792886373519163437),(127,1058466323049701515),(128,7490215850328657715346),(130,9335169526511208620205),(131,8966153560996902494342),(132,1053963273782337742),(133,1058466322915647630),(137,1288047087694594070),(138,1288047087694594062),(139,1288047087694561294),(140,127007485771918),(141,14161666190),(142,134156727894235),(143,59485062437019639940388342522091995207),(144,11437499272096421175334),(146,8855148809893817745441),(156,133605831172274),(159,123155504037921),(164,123709823328401),(165,986403781008212107),(171,91819019944070),(172,8670987639219748421766),(173,98416089710726),(174,124804368777350),(175,14905419600110310195234),(179,96723215973969597569564704),(183,1324087979945549830),(184,252569993078367505851036745734),(185,132506789404884),(186,9335137965575863779358),(188,1040455772629491847),(189,1040455772629557383),(190,819750800968704134),(191,1035927981128999046),(194,53330005327897),(197,139104396075209),(198,7626800096939074717809861051875424),(199,4722884455657577693222),(200,10551803352778528759833),(201,9150670557827942711496),(205,1855553418979311648),(206,2711851),(207,16980254908),(208,9335043363591919435808),(209,1139544312226996437),(210,626472622208528154501192302766),(211,8966135553747634798738),(212,1053944578930204810),(217,7383693401798483610300883088785451),(223,1441220604195110944),(224,8523413684433464967302),(228,1878064273109434418),(229,70372771102752),(237,277328793864097631546246447120),(241,8892168412026620747834),(242,174),(248,2028404386284037923462673126735878),(252,11289668611578937106450),(253,11289920815357093109778),(254,12765561280205473407007),(255,98968060395688),(256,14020088512500852293692),(257,68725986754589),(258,70372771168288),(260,837769598330101906),(264,1666456664482406450),(266,66524144861216),(267,126034796609696959604080660),(268,139102986346675),(269,2454448890835900699883448677187600),(270,1085491220020101280),(279,120960977158219),(280,316930483483928229463072055310),(285,11437526317883373985814),(298,15503884487),(300,136351656902713),(309,16174973104),(313,2515266397298923009767857142906908),(315,8855274911783164182555),(326,68723436552224),(335,14794739153262386675778),(336,14020088508102268911676),(340,7018293135022669957784852675117087),(341,132506252443808),(346,120410617364630),(347,1040445326933483655),(349,71032730817082911062605962),(350,16980386013),(351,891425031574052344718489354278),(355,10551893412126692425745),(357,132506990485703),(358,2842911),(360,12322934001327489499150),(363,16241279009),(367,113809520967815),(368,12175328513094859710474),(369,121510733349021),(372,123615100291544634567647238),(373,8855139796093801996316),(374,10551947470165694996494),(375,8634062630277010899082),(377,4722803382066446860314),(382,262473513392650549699564290058),(386,1504246261309063238),(387,1504246261309063182),(388,576514084792041504),(389,1504245711217672206),(390,127007083511974),(391,13577312604388730871887),(392,127008761307302),(393,837768498281513018),(394,810742502202261534),(405,9335169527061367193780),(406,21270163250965454835942612282781483040),(407,12987052816778052313120),(411,1441220608355901472),(412,38690090862204860565487648),(417,1116992773615460380),(419,28723388447),(422,9150404814659709632569),(425,1044962120431968431),(426,1522266157712302098),(427,1522279351851835410),(430,9150688575525389566132),(431,12987016787981905813536),(434,1441205211099496473),(436,1085495068646342832),(440,9335169527061702738093),(441,1040451924338589843),(444,133605495578802),(450,66528239034471),(451,1058466873409667279),(452,133606435250389),(455,8265123232005697019962),(457,576522881220599840),(461,1139543212648366256),(463,1121528813467697312),(464,1139547611231649980),(465,2039961),(466,932356186829086859),(468,11806492736649853075488),(469,132502963200081),(471,708177872841491411418101317646),(472,68727597850680),(473,13577312604388663763017),(474,12765561280206010277919),(475,1558296054712582170),(476,1558295504352788506),(477,1139547611231781052),(478,8486321992267675230262),(480,139104060244156),(489,123705662603297),(492,1139543210836074669),(493,2515266406971510306941989988876316),(494,123709890977992),(497,12550848566),(498,1058466873409249419),(503,133606435250388),(506,563013731606028348),(507,277331515939561726010775109666),(508,53330340937759),(509,579423645832091459789945266202),(510,53330273763357),(511,2914887322415409610766),(513,193138594659002634868287946758),(514,931042135182645058132356423741),(515,1585337444088905760),(516,12987084341976316379168),(517,1585337444088807456),(518,1139543212648267957),(522,194620672491619),(523,13208386729564038815782),(524,4722803375466290036753),(526,15705358563),(527,16242229475),(528,16242262243),(534,249),(536,11584825526706189361181),(537,13208413754460270542886),(538,117570471193471488694116358),(539,1121528814205984944),(540,1058466322848104590),(546,1139540462795194525),(549,1094495670428213395),(550,13355924648408021327914),(551,111838108835827811588194388),(552,16616688732437931716369072554770653190),(553,8265123242997524987979),(556,4464634536726169583648),(558,1139534413400612981),(559,14832779414),(568,1878064824006230066),(573,1117015863494377505),(576,576524531696156754),(577,8486484144393913065499),(578,13429788193594314162220),(580,1139544862318485692),(581,563016481593065532),(583,576514084724539421),(584,11437499272096421175318),(587,576511335945879578),(590,132505379938449),(592,1139544860908757149),(595,133606435250377),(603,139104597278893),(610,981870484633411611),(612,66526963695648),(613,711654509138894875),(615,133605360877718),(620,1139540462862180509),(621,132506990543049),(623,133606300934298),(624,921139219441970303187357696050),(625,117570471175457090184601610),(626,11806492700915456532505),(627,1139543212648104124),(630,1139534415481405600),(631,1139547610761879752),(632,122408351372412926619615298),(633,1441218407722090521),(634,15089999657227509891106),(643,123315045737123898500644930),(646,16309305557),(647,1324114368224616471),(653,11289920815357093109783),(654,8670956117324985655441),(655,3539072),(664,1914089222441812010),(666,14351864145614343323654),(667,1058466873409659027),(668,14499438098204019736582),(669,282270278373146871828672757766),(670,14315123789751604543522),(671,2312442300355490579888528234397714),(672,14942159955973048975366),(673,4125806661722910743014263376384913609589063714),(674,15089887040847405711394),(675,3449143),(676,3481969),(677,3514655),(678,3547451),(679,1085497268072161446),(682,792729752825872427),(683,3481873),(686,3186967),(687,4722884429816101527578),(689,3514649),(690,3547417),(691,1008926173902356513),(692,3383583),(693,9335137998015349260457),(695,792729752825061391),(696,1117015865104793657),(697,1139534413400637597),(698,14499591230488700059682),(699,10884029392041627942946),(700,14794739135668052885538),(701,14499591248083033849922),(702,549957784193497929607120731413282958934050),(703,1094504467595583658),(704,3186983),(707,1139543212648267893),(709,1139544311153205436),(710,1139543212648169648),(711,3186995),(714,3350835),(715,3219787),(716,1896072624640639046),(718,8670987648569691422859),(719,1085497268072161425),(721,3547447),(722,3383611),(723,3416379),(725,13872496542762679066649),(726,1085494517279621265),(727,76473450484245341574242449),(733,3547457),(734,132502963167313),(735,12359895043470191624224),(736,3285329),(737,11806492698165737947153),(738,9298276025712023183453),(739,73148092692946082948235378),(740,15052993570294320398402),(741,1008927827197239452),(742,1080944184179867760),(743,117269494108169190139822114),(744,1121528813870096557),(745,8892393620597372199057),(746,9150566911255912357917),(748,3481935),(749,3514703),(751,1116992772810154000),(752,68725987041312),(753,3187027),(756,38689205310399632243949594),(757,2040033),(758,3514715),(759,13466420430076284846086),(760,74960116142588953004081182),(763,13355924648406880313355),(764,11806492700365767835677),(766,183),(769,576493741612089370),(770,3449191),(771,576493191252230170),(772,1139544862318100653),(774,6863008500583537827867),(775,3416427),(776,3481963),(777,127558852821199),(779,132506655146185),(780,1139543212647948381),(782,1121528814205984976),(783,129207314849999),(784,85771571437601),(785,792729753094307879),(786,3383667),(787,3416435),(788,3449203),(792,16616688715104353277841031299877453839),(793,1117005969499996217),(794,133605831188693),(796,1855549573440340000),(797,127007486197902),(799,594245071879327059109264850984),(800,133605831123122),(801,9298140900131283918875),(803,576478346570022926),(804,1053969321029140687),(805,86871619936289),(806,124806851911818),(807,576527280341049400),(808,576529479565672540),(809,38687692479194765440761870),(810,2515308503280075497729613917339700),(811,3506304),(812,1053962173532463302),(813,1094495118256455827),(814,981871590654828571),(816,16926990841650492131688462),(828,37781108803954884980383758),(829,10551803340134145040406),(830,576491542320398358),(834,123155906789409),(835,70376865300536),(844,3408000),(845,1139531116342124698),(860,1139544862251368668),(861,9335169515515353694236),(866,576478346570055702),(875,16644497528),(876,1062978719844090062),(878,819735405792378934),(880,9335137998015014060238),(885,9297807599670978142223),(889,70375254392864),(891,1013430876397346961),(893,123616539322239865447612450),(895,70376865202232),(896,70375254491168),(898,38687840084672552508801049),(899,4722776342873476685846),(900,159),(901,106390194929469433955590176),(902,3383424),(903,1085494517279613073),(904,10551803340134145040398),(907,117270269065076169429549090),(985,12322934001327489499206),(986,196819561537571),(987,133052651946038),(988,113813011112078),(989,2351232),(990,2629919),(991,139103322218649),(992,9150621011627119288416),(993,2629760),(994,10551947470165694996502),(995,708176663915671796788658708502),(997,3449209),(998,3088705),(999,8264979067335235330075),(1002,153),(1006,10551974489564368805902),(1009,3088695),(1010,1139544312227045589),(1017,3481959),(1020,1058466873409683663),(1022,133605428519114),(1023,116562125701262),(1024,1044962120432017577),(1025,116562259992721),(1027,3547423),(1028,1080949679992578107),(1033,1396182408629731366),(1034,2629947),(1035,37782510797050629058805791),(1037,3514721),(1039,127007553347786),(1040,1843353),(1041,139103322218696),(1042,3383607),(1045,2629943),(1046,2547999),(1048,3416445),(1049,14315123807345938333762),(1050,1139543211977187537),(1051,3416411),(1052,114363102470286),(1053,136355549806721),(1054,16644833409),(1055,1085494517078286505),(1057,990912328639307915),(1058,138548934582331),(1060,1089973374874959933),(1063,8929278060856559296542),(1064,8634085096041432768608),(1066,132505111175335),(1067,9150670557827942449320),(1069,16174882992),(1072,14698569928),(1073,3039543),(1074,113813010628743),(1079,132506252378321),(1080,2028404384168011861222355525255174),(1081,13872528070710057934904),(1084,1117021357562339383),(1086,136349642858551),(1087,139104530219221),(1088,132505379938511),(1089,8892393616199191494800),(1091,13872528070709923864632),(1092,1139543212648317098),(1096,986399382491603098),(1097,1139544862318485724),(1100,13651108582383788974135),(1101,139103053766856),(1102,1139531116342493384),(1107,11585073225236054728730),(1108,1085497268072218825),(1109,132505110683753),(1114,13208413754460270772294),(1115,1728712),(1116,133605361270938),(1118,14094229639),(1119,1810632),(1120,1810641),(1122,225),(1124,2007240),(1125,115462613680263),(1126,120410819149978),(1131,1914089222441615402),(1133,139104060407869),(1139,1058466322915647686),(1140,14094508182),(1148,1099011915513651410),(1150,1053963273782313166),(1153,7505387856700126030729720984199195),(1154,13356005721448725102666),(1158,950372784697573514),(1159,127007687565462),(1160,38689205256349839109177376),(1161,1139547611231781084),(1164,38689205256323997699883030),(1171,9298276039463033012434),(1174,15200693646216236204092),(1179,15089945614031377539106),(1181,13208413748962376736809),(1184,940873120095320660024565923891),(1185,16980517099),(1188,9298240006267967594703),(1189,2271889873848535090615370251567138),(1190,819750800968704143),(1192,9335169527061367455956),(1195,1094507216374653129),(1198,132505044336841),(1200,139103053611165),(1202,1139543212648112304),(1203,132506990485680),(1204,16980476117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2401217,get4 s2401217 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2401217 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x175e16782c911cd 0x10fa178c2f10635 0xb341dc417782ee 0x10fe2f78484859b) (w 0x12162ee88070229 0x177621688c51079 0x208a2f7c1f30e7d 0x65c21f47c9812a)) (q (w 0x121c47e443f8332 0x121624283068fa3 0x1362277c48709dd 0x1c340cd44d9891a) (w 0x1cdc2fc86a68337 0xf2420447d38bba 0x1c1609687048faf 0x1d22a4c549019d))) (q (q (w 0x10417a82e1033a 0x93c1da83b9035e 0x18ac2a685ed04a6 0x10607484c30c5a) (w 0x101a0cec8d7019d 0x184406741af879e 0x148c386892c876b 0x1efc0a4452388f2)) (q (w 0x836106853e8c57 0x101626884770809 0x208c1f4845506d1 0xfa60c4894a86d3) (w 0x672110c221057d 0x95c1e1419d85b6 0xb6c1dc4257898e 0x5c0cb8870857f)))) (q (q (q (w 0x1b1408a82510076 0x1a642d386570a96 0xe400d8540898f 0x1c92168c7b305a2) (w 0x14fe3968529110e 0xc8619283210b91 0x1c5a192c4d30ca1 0xa4414781d103aa)) (q (w 0xefc08083c28ca3 0x1c5e09485f88203 0x33606380cd0b99 0x11a23dfc5dd0d31) (w 0x8e43a143b5876a 0x1f6e2ee819a8fb3 0x1f7e3ba80e90e7d 0x215a3f0c2f907ed))) (q (q (w 0x181a3f3c161091a 0x20ac1d447e983e6 0x118c3a847eb8922 0x1bfa3f6c2970536) (w 0x1cac11c86ff8bba 0x1fbe3d684430506 0xc6419e804b0f09 0x8e43f787990566)) (q (w 0x177403782d70f5a 0xcf621682830e56 0x1240dd846d0351 0x12bc1598081039a) (w 0x1ac18b83190962 0x1e9c19f81e10093 0x1bc141827f067a 0x1bca040c1e500d7))))) (q (q (q (q (w 0xe543c2852f0666 0x6ee040867105ae 0x76438982150f6d 0x20433881bb0f5a) (w 0xe74347408185ae 0x16ec1d482370377 0xb5c142872b0a3e 0x1a3c11b83f8850b)) (q (w 0x1b441ca839d0f0a 0x994141872b050a 0xd7c3c242858e26 0x1e1416b8700867b) (w 0x212413287af07d6 0x72c1e485dd0e82 0x1e12236c5dd05ae 0xc74193800b0dee))) (q (q (w 0x212428b84770946 0x72c3d7861b04ba 0xb5c3b3828d0e1a 0x20423685dd0e82) (w 0x208416887848017 0x8dc119868f02be 0x20637a87910eaa 0x91c29e84e30cf9)) (q (w 0xb54040828f04be 0x36407280e1078a 0xb5c37a87910eaa 0x1c342d887090da2) (w 0x2062ee86570bb6 0x93c168c25f02bd 0x2dc03081f10a82 0x201c3628115016a)))) (q (q (q (w 0x11b62ee851f0a9a 0x2041f083c90679 0x3a406d87770d62 0x17cc035876708da) (w 0x1bd43c887550e1a 0x177438486d105ae 0x1c4c33882830e56 0x2c0eb81d903a6)) (q (w 0x1bc024400b8e82 0x12619f828303c2 0x792035c7bb05d9 0x12600587a70092) (w 0x984040c4510229 0x201c05b8233046a 0x147c323819b0396 0xd8c2e3433d8bba))) (q (q (w 0x36415a82df004a 0x2b417681150eee 0xb5c28f8647100e 0x11462ee87090da2) (w 0x138c127825f0a79 0x10d42e744a38222 0x7c425186c50cfa 0x7c62ee851f0a9a)) (q (w 0x7c40e882610395 0x177438685b10b86 0x1d54228805b00ba 0x1b4416b86f50f22) (w 0x10d408a44518e12 0x147c3238807016e 0xa3c0e8825f0a7a 0x1bd43c887550526)))))) (q (q (q (q (q (w 0xb5c2e187090da2 0x74404044a38bba 0x191c19e8807016e 0x1e443aa82330a3e) (w 0x1c2436882d70dea 0xb5c2e184a30bba 0x1f0c141872b0bba 0xa0c395845100b2)) (q (w 0x19c42ee874103ca 0xa143d640498092 0x121c4b440818472 0x11541a942858546) (w 0xa1424382cb12ca 0x1b62142c889083e 0x121c21b841f09de 0x226c44942cb92ca))) (q (q (w 0x13f407484d10eee 0x16d42d287cb04a2 0x1eb411c828f0b62 0x1104273825d0596) (w 0x6540e289650736 0x1c2436882d7050a 0xa16141872b0bba 0xea2165c1b70fc1)) (q (w 0x177416b85b10102 0x1cac14287af0e1a 0x7943d385dd0506 0x3a408487768103) (w 0x1bd43c8875508da 0x1d9c38486d105ae 0x8bc3bb41098e56 0x9440ce846701b2)))) (q (q (q (w 0x15340da81ad036e 0x67634c860f0a3e 0x8d4030806303e1 0xa44149833d04c2) (w 0x8be2ee870d0b62 0x140405981bb0f59 0x1ddc0c481870f8a 0xddc0ce88fd0212)) (q (w 0x1c3431b87a106fa 0x8bc2ee851f100e 0x1c2436887670e56 0x1d543c886f505ae) (w 0x89c122828e8213 0x6762ee8183030e 0x8bc0e7810904d5 0x20438982830e56))) (q (q (w 0x2c3d380490ece 0xb5c37a87910eaa 0x2e3a087090da2 0x44a024c2e50b39) (w 0x1c1a040c807015a 0x2cc32941098166 0x259427341bb846e 0x8dc09680ec848b)) (q (w 0x1a2409686c6850b 0x21443bf42d78c96 0xd4e0388772867b 0x195a038c0710d59) (w 0x11c43df439b8bba 0x114636886cb109e 0xcec27687c9081d 0x119e0378318881f))))) (q (q (q (q (w 0xea2236c1e10961 0x14940d743a98a4e 0x11c642188fc835f 0x1420ddc12d0375) (w 0x14ac19c40518a5a 0xbf60a882fc8673 0xfa2118c1290461 0x149c3f543e9884a)) (q (w 0x12e299804a8947 0x1c0221fc151087d 0x14b40d044ed8a66 0xa462ee82908343) (w 0x13be08b85690b62 0xc92292c5290c9d 0x14bc1c943258a42 0x148611c86bc8727))) (q (q (w 0x3c2294c7b90545 0x250c47e40f184d2 0x1b5210ec21d06ee 0x90c3a142698dd6) (w 0x3a439943778d02 0xafa295c6c30eb6 0xca4184452d81d2 0x1f040c641338266)) (q (w 0x63641d87830f0e 0x1c62297c5210da5 0x8e43d445338fb2 0xe4c3d4459d8e52) (w 0xe840e189128b8f 0x192e11c83a88b9f 0x76432f464f8ef2 0x2f405146538d9e)))) (q (q (q (w 0x1a7c13887448cbf 0x13ac2504271908a 0x9940f987ae8943 0x19aa128c25104a6) (w 0x4ee31086a70276 0x13ac10c88b70999 0x1c32082a28433 0x141a0ffc21903fe)) (q (w 0x866203840b0646 0xfc129c1ad05f9 0x1efa01fc24f049a 0x132c34f46219062) (w 0x376262873501ba 0x1a8a262c48d1151 0x183438f44cb84c6 0x77e0ef856a8c1b))) (q (q (w 0x4a636781290d5d 0x1e1a08fc11f085d 0x41a2e3c7690b8e 0x21f41b24107800a) (w 0xfb42c543658d22 0x190632480208b17 0xd8445e80af02f9 0x1c27585150c82)) (q (w 0x131421e8855038e 0xabc22a861710b6 0x2be0cf82a31286 0x5f633b813d0d11) (w 0x5f40a081370d4d 0x1cf4209873a826f 0xef61de872682fb 0x10f630f85d70545))))))) (q (q (q (q (q (q (w 0x22a22ac5dd0a3d 0x176c18544c58586 0xe9e1d383dc89d7 0xee21c4c38907dd) (w 0x152425243ef81d2 0x66e0e7819a8a3f 0x15261d487bd0f89 0x1a122ebc8810cb1)) (q (w 0x1c6c26343d387a6 0x54404782230e46 0x180c36281d50416 0x99414682050186) (w 0xa416f420b8a4e 0xa618880ef129a 0x8432484a7117d 0xc7445544a79182))) (q (q (w 0x55422686ee8a4f 0xa1c369415582a2 0x17421a46418e2a 0x2aa02ec1170226) (w 0x2a055c4990936 0x12415d400b84fe 0xaee2ee870c822f 0x2441dc44998b62)) (q (w 0x195c2f680e30d8a 0xf242df83068caf 0x16fe1e383c305aa 0xb542f987d7077d) (w 0x36408a84850ad2 0x2c38943bf8b7e 0x148c10982048017 0x812109c93709ea)))) (q (q (q (w 0xfa2242c4f50472 0x13c438044f58582 0x1440e8833102be 0xcc638685b1066e) (w 0x1b1410282470cf9 0x13e410245bf8bba 0xb5448146598bba 0x1a6c1f3834f078a)) (q (w 0x148e26985228ce3 0x1a3e1e583cd1065 0x1c7209cc1390015 0x1da234cc66300be) (w 0xaaa358c67300be 0xf7c10e42bd857a 0xf7c1e1421d881e 0xf064b383c0881f))) (q (q (w 0x93a361c86f095d 0x1aca133c26703de 0x2a368c64101b6 0x194c3ed4107820e) (w 0x202409481ca8ca7 0x250236cc5dd0e7e 0x1c3430184970c8a 0x177428f46eb8bba)) (q (w 0x1bd60db83f68a3f 0x61c0f98233007d 0x15fe2bf800a807f 0x2a1b0c3610015) (w 0x106c00544cd899a 0x108625a84208837 0x102a149c5dd0525 0x1774203440b8bba))))) (q (q (q (q (w 0x13a6274800a880f 0x140227fc5dd09fd 0x177427d45018bba 0x13f62ee84fc89f7) (w 0x2a1adc35b0015 0x177424f436786ce 0x14262ee8508893f 0x142a204c5dd0811)) (q (w 0x81c005450b8bba 0xa3e2ee828e840f 0x191a252c5dd0949 0x22e400546478bba) (w 0x107e25a841e8def 0x2a380c5dd10e5 0x1774488470d924e 0x10662ee84188e27))) (q (q (w 0x2a33ec5dd0cf9 0x177448c47159226 0x1d063f2800a8e57 0x25422f4c5dd0bd1) (w 0x21fc0054755896a 0x1dce4ab800a8ecf 0x32a343c5dd0d0d 0x177406740cb8bba)) (q (w 0x181e2ee8606819f 0x2a31ac6350015 0x177436241a38346 0x1436286800a8d8b) (w 0x2a225c44b0015 0x177437941a7834e 0xd7625a835c8de7 0x12020c7c5dd031d)))) (q (q (q (w 0x47400544818bba 0xc262ee8308823b 0x2a1b8c4b506e1 0x12d419543bb8776) (w 0x11e023800a8657 0x1392301c5dd0c05 0x137c00544e58bba 0x133e267800a89bf)) (q (w 0x2a0e5c5dd0395 0x17742f843a18742 0xbce2ee82f28be3 0x170a061c5dd0185) (w 0x17742af45c38bba 0xcb62ee832c8abf 0x6923bbc8f90015 0x177438341a5896a))) (q (q (w 0x196e32d800a8e0f 0x1c1202bc0570015 0x8400547058bba 0x59e2ee81668043) (w 0x125a3c2c7fd0015 0x177438544978bba 0x1c5e2ee87168e17 0x1fa2118c5dd0461)) (q (w 0x177426347918bba 0x4262ee8108898f 0x17e20ddc5dd0375 0x177432845f98bba) (w 0xed62ee83b48ca3 0x123a12bc2570015 0x12d4228448f8bba 0x3c62ee80f088a3)))))) (q (q (q (q (q (w 0x2a2e7c5cf0015 0x177410244a18942 0x94625a8250840b 0x862035c5dd00d5) (w 0x2fc00542198bba 0x7fe0ff800a817f 0x2a253c4a70015 0x17740cd40af815e)) (q (w 0x12d62c5800a8337 0xfea1c4c3890015 0x177409943fb8bba 0xefe2ee83be8267) (w 0x84a2c5c5dd0cad 0x177424242138bba 0xcc62ee8330890b 0x522005c3790015))) (q (q (w 0x6b41484149874e 0x88c29e82610496 0x15342dd82350466 0xa46404873e8497) (w 0x11321bcc5d50f0d 0xd8417743a78826 0x16c4412849085df 0x33c20985308bab)) (q (w 0x177613285088a63 0x195e39e818f0e75 0x1cca20bc443082d 0x1cfc39b87998726) (w 0x1e9e0f9867c8f43 0x1c8412c813d0409 0x98c462842d0faa 0x1eb601387190d3a)))) (q (q (q (w 0x9623d7c3930e51 0x9641d847b7872e 0x1bec3ed47bb8e5a 0x196427c85c904c2) (w 0xd2227cc4d509ae 0x23f4151838d1286 0x1c821a4c2cf06c2 0x1f5433f8141118a)) (q (w 0x7a60f484cc8cb3 0x1cbc37dc2650409 0x6823e1c7190cb2 0x1cb43e183eb0cb2) (w 0xe541cb825907c6 0xb4c16784aa87c7 0xd2a167c89b091a 0xf64440849d10de))) (q (q (w 0xb3c28b81bd12ce 0x7920d1c48d0346 0x8dc0cd42cf83ba 0xe8c20384b30d12) (w 0xf7c44d845b1182 0xaec2f9848d0792 0xd161a285d285a7 0x116c1a2813b05a5)) (q (w 0xf9c1ef848d1136 0x4ec28184b68277 0x4ec28b81bd095a 0x87439b413b891a) (w 0x14cc1028123027a 0xa1c0ba413d8d3e 0x6f41028491021e 0x4ec1b8825d0abe))))) (q (q (q (q (w 0x43e0d184550b46 0x8e41a180db0c81 0x87c2af81e5021e 0x4ec1b8827b04ba) (w 0x97410f813d0346 0x4ec1b8827b04ea 0x9d4195410f8346 0x1f5409b413b82ca)) (q (w 0x48c15e827b026f 0x220426d8192827b 0x144c01084a709d2 0x4f424683710a2e) (w 0x20d406b413d821e 0xd1206bc123073e 0x258426c412388b6 0x4fa091c48d0246))) (q (q (w 0x4f409b81230746 0xb206bc13d01ae 0xb60b0843703ba 0x48e216827b06e1) (w 0x10b4082c10503c9 0x12342538516826f 0x48c087813704f6 0x4de13182048247)) (q (w 0x138209ec6a30e66 0x1514317860b0442 0x4fe11982350af2 0x66c102825d0781) (w 0x125439c86df027e 0x35c24681ab0a0a 0x9c06586290c0a 0x123416783c082c3)))) (q (q (q (w 0x13dc0b0817d04ea 0x97410241619286 0x12341b8813b0a66 0x12340cd83c082eb) (w 0xe74345419b84ea 0x58439d819b046e 0x58606b821f02ea 0x120c35582630abd)) (q (w 0x2224021813e82eb 0x37c0a881950ede 0x17e4453824d0472 0x6ac282849504c6) (w 0x16ec0f9841f01ae 0x18a430284550a9a 0x48c0b081750196 0x104c3564043821e))) (q (q (w 0x13444a1807081bf 0x4fa038c48d0a26 0x814444823901be 0x1aa4038825d0372) (w 0x18a40ba80430d2e 0x5840f980cb0c0a 0x6ac2828495083e 0x10e087812301ae)) (q (w 0x72c1a181cf086d 0x8440164071840a 0x1234289837109a2 0x5862b887d281bf) (w 0x229c36882390409 0x7cc06f825d0ba2 0x10c09180d7043e 0x32c31484550a9a)))))))) (q (q (q (q (q (q (q (w 0x145c1a085ca81bf 0x18742e8842109ce 0x1cda016c48d005a 0x14441e483690812) (w 0x1f2c40d84fd09a2 0x14cc14785b50b72 0x5d625684410e86 0x66e27e87cd051d)) (q (w 0xf6418e80df02e9 0x4ec1b8825d037a 0x10c0878123005a 0xb610f848d01ae) (w 0x1c2021c2390335 0x87c184804306f2 0x110409180d7021e 0x1f9c257831d095a))) (q (q (w 0x10c3c34071891a 0x1234256844100e2 0xf641dd407181ae 0x173c06fc8c1091a) (w 0xfc2038c02d00e2 0x43c09dc5130706 0x123403881bd0a2e 0x129c3f340718246)) (q (w 0x1234288810f037a 0xb403884d10c12 0x123406f851082eb 0xb403884d102ea) (w 0xe541b487e680e3 0x35c0e540df80e2 0x1b0a06bc0df039e 0x1d0406b8517037a)))) (q (q (q (w 0x1c60168071091a 0x21bc41188a90209 0xeec28b85130706 0xb4246807104ba) (w 0x48c28b810f0276 0xb6246807104ba 0x1c6114850f044d 0x1c6438f806b0d79)) (q (w 0xc12a81c081af 0x416164830c81bf 0xe243ea82590a7d 0x1f2c44d818b0e52) (w 0x19641e484070bea 0x15c04d84ce8247 0xce202bc1a70272 0x2314396872104b2))) (q (q (w 0x134432c87d5085a 0xf0c1e4841d023a 0x95c08e413b86c2 0x117a08ec0570272) (w 0x1c8420385fb0102 0x196407d86bd118a 0x2061e4805706c2 0xac21d81230275)) (q (w 0x1c8426784df117a 0x18d4216870d07be 0x37c09d402b86c2 0xac36e827f01fe) (w 0x15c09c820706c2 0x364040402b8c6a 0x1ca2015c11d0056 0x1c4c18e83270326))))) (q (q (q (q (w 0x23142358721085a 0xac415c871d083a 0x19641c588cb054a 0x1e1416a802b06c2) (w 0x32436286bc8057 0x36401580ad0cb2 0x2322015c3610786 0x2741c584cd0592)) (q (w 0x13c01586dd0132 0xae1b087850786 0x13b2027c4d103d1 0x231439083c90cb2) (w 0xc74379402b8056 0xb0427c800c8103 0x1bfc3438189036a 0x19fc12c816709e6))) (q (q (w 0xf342d8872d0faa 0xaec379842d0bc2 0x1b6c391871f09da 0x1eb408186590e36) (w 0xf6a006c8c50e42 0x96438086ff0582 0x40c38d87230f76 0xbdc06587cb0f5a)) (q (w 0x231439084ed0de6 0xeb43ea872d0cb2 0x1c82006c42d001a 0x32632c871d0f5e) (w 0x115206fc6290195 0x20dc3df40fb8b46 0x4762e2878681ff 0x13f2091c239051d)))) (q (q (q (w 0x3a4166413b8892 0x9fc39841678f8a 0x6262cc80ca82eb 0xbdc06984c501a9) (w 0x1d5c1ce86828317 0xc141d587ec8327 0xe6c3df85db0c1e 0x66e2308297052a)) (q (w 0x1b041cd805f09d5 0x199c14b8295050e 0x1d1c0f2819b03c2 0x1f2c28087568337) (w 0x7442b6842d07d2 0x6ec3ee866703d6 0x1b8c02c806f050a 0x7942158495053a))) (q (q (w 0x1cc43ea8683046e 0x1a820d1c19b004e 0x53406c80db00aa 0xe0418e833f0e56) (w 0x1ffc18c814b06fa 0xacc3a581a30236 0x2cc0b38749021a 0x1a0c0968299052e)) (q (w 0x66c01387310faa 0xa1c3604055918a 0x1560f280550297 0x9fc39880db07fd) (w 0xf0a0a6c05f024e 0x134c3bb416786b2 0x1d64021835909a2 0x16343ab844102e6)))))) (q (q (q (q (q (w 0x1543a880350962 0xd41c8849c806b 0x4ac13187050d06 0x9fc39880db03c2) (w 0xf4424b40358d42 0x1cc406d80350e92 0x23143a5829904fe 0xd6350814d0cce)) (q (w 0x106c3b9850d0545 0xea401f81be829b 0x16ec2a6817384ca 0x5340f984c30c5a) (w 0x1cc414c874d0536 0x66e02a875104fe 0x7840e381050695 0x68e24384370c3a))) (q (q (w 0x48c0e7825d0489 0x10a0d3c2390526 0x110412e89610b0e 0x121c256824512ca) (w 0x71444c857e8357 0x69c2d886250356 0x1d6424381a30eae 0xa6c13f87310336)) (q (w 0xbec02a87510532 0x1d2c09a8035118a 0x187c0334035918a 0x7cc020874905ca) (w 0x1d4414c829b0712 0x5d401a874700aa 0xa6414d8898806b 0xa6414b83ee8083)))) (q (q (q (w 0xd601a870280cf 0x15602a814d0ea1 0x154020c0df0081 0x154140873080ab) (w 0xb8a01ac0350d82 0xd8417287f912ba 0xc74236866680ab 0x1d1c185830500be)) (q (w 0x1c5c3a486a100aa 0x11542f685bb00ce 0xa5406785d90736 0x1cc414386c1052e) (w 0xa540c4844104fe 0x15601a874f0536 0x15206fc0670295 0x1cc202ac1750082))) (q (q (w 0x15438140418082 0x8e411b819280ab 0x118a02ac055029b 0x184421783050a4e) (w 0x32c06786050bb2 0x1d3c14d8297052a 0x5d602a8751006a 0x16ec0a681430525)) (q (w 0x199c25681cf08aa 0x12ac19d874b067e 0x32c302842f0882 0x18442318477052a) (w 0x1543a8829b019e 0x1d1c14b80350e9e 0x18ac341403582ea 0x4d409686670e96))))) (q (q (q (q (w 0x17ac3a540558262 0x53636081350287 0x1d2407fc0ff00cd 0x62613f870282eb) (w 0x5d2033c5ed00cd 0x107413f873100ae 0xb7a0bac703043e 0x10f43a4419380ee)) (q (w 0x5d40c4873101fe 0x10207fc7030296 0x3fe07f80418312 0x22d43d981430ead) (w 0x32c06786050bb2 0x1d1c14d8297052a 0xd43a9874f01fe 0x50e02b874881ff))) (q (q (w 0x48c350825d0889 0xa1c36080550e2e 0xc2202ac7030472 0x5340e5874b0936) (w 0xa1c12e83c907be 0x1543ab83bb0e2a 0x16ec30887ed08ee 0x6243988455019e)) (q (w 0x15601a87530e06 0xe6c39880670d81 0x50a033c27f050e 0x106c1cd85ed01be) (w 0x3fc020827f0e62 0x1d2206fc21f0e06 0x24143ac805500ce 0x37c3a880cf0c22)))) (q (q (q (w 0x1d4c14d82970082 0x1c6a01ac703006a 0x1efa01ac0350506 0x98c21840418392) (w 0x2b402c811880ab 0x37e48683c280cf 0x1c0a07fc8c1103d 0xe343ff4035806a)) (q (w 0x39c08a41438566 0x1274257414b80c2 0xdfc1f68518829b 0x1b1c05986c482eb) (w 0x4c43ed41898d12 0x1ef4149413183b2 0x135c1f4419b822a 0x23320d1c50109fe))) (q (q (w 0xd6444e41b986b2 0x1d9c15141bb8546 0x70617286f6837b 0x19520e2c86108bd) (w 0x72601a83cd0796 0x1cfa063c0c706e5 0x1eac39487a90c96 0x7a61ce868c83b3)) (q (w 0x1a3a0f5c44709f5 0x152c191814b09c6 0xd41cd86f309da 0x8a44168112840f) (w 0x8761ce807a8423 0x1c42110c2910409 0x7bc0d681870c62 0x30c11086d90a96))))))) (q (q (q (q (q (q (w 0x1bc41cd86c50c06 0x1abc39f86cf0f1e 0x4a601a81290522 0x4e4083843d0839) (w 0x19ba04cc09d0132 0x4ac09387830292 0x27635786cf024a 0x1b1411082230c05)) (q (w 0x1ca4092c2910e7e 0x3f406c81e50506 0x3dc079809d0d9e 0xad2079c65b013b) (w 0x4bc19c40cd819a 0x23143d48783047a 0xe0c15183c90732 0x1b3c34684cd09a2))) (q (q (w 0x133c06280bd0136 0x1ca41b3809d0786 0x27415a409b81e6 0x28400280090046) (w 0x8e01182b48143 0x1efa062c2770251 0xb8c1e140f38b4e 0x4d42f5878281ef)) (q (w 0x151c11680190c8e 0x8cc29e84350196 0x1e3c378859d046a 0xd439f86cf043e) (w 0x1e7c0cb81f30f4e 0x93c126873f00f2 0x26c0f980ad01e6 0x1a6c3d582650e12)))) (q (q (q (w 0x3ce39f809d06c6 0x8dc059812d0945 0x3cc05180a90d1a 0x1c24367873f0136) (w 0xd8c34d87ab0142 0x22438480c5013a 0x17f439440a38136 0x3ce13f80a38146)) (q (w 0x97414084e50d9d 0x1a3415d85b10e52 0x3f6051827d0faa 0x65407e802304b5) (w 0x3bc3cb8413076a 0x9f41e382d501e6 0x1e43cf84210146 0x274004800506c6))) (q (q (w 0x2406640058136 0x3da011c363013a 0x1abc11e87a90732 0x1a3405981910cfa) (w 0x7cc1cd854b0d9e 0x2a406240798e52 0x22401180790cbe 0x26c013873f013a)) (q (w 0x8e38483630142 0x1c1203cc5d50bf1 0x7cc108408984ba 0x113204dc73f0fbe) (w 0x72204ec2db0366 0x101c0d7820f0582 0x1f2c2f984ff0a02 0x1cac108856d0ad2))))) (q (q (q (q (w 0x1f5434640a18226 0x1ea405080b30147 0x8c3ba88c50f06 0x1ca438486cf0f1e) (w 0x4d42fe859d0bfa 0x23143c187090d9e 0x1eac04483a08143 0x17cc20381af0792)) (q (w 0x4bc05981130ad2 0x17f439480a103d2 0x1c2436780230eea 0x2044c8c50f06) (w 0xd42a04001806a 0x2a601a83da8143 0x20ca062c035053d 0xd42e440cd806a))) (q (q (w 0x3ce01a857a81df 0x14e207bc0350a69 0xd417440fd806a 0x4a601a84f0824f) (w 0x138a096c0350a0d 0xd421a4149806a 0x6be01a853a8323 0xcb2075c03501d5)) (q (w 0xd421f41b3806a 0x22e01a808a8393 0x7c20f4c035098d 0xd411741f1806a) (w 0x89e01a83208443 0x862117c0350805 0xd402e4219806a 0x8d601a833080bb)))) (q (q (q (w 0x62a127c0350d1d 0x146c1154035806a 0x95603985cc8317 0x13e343804f0cf9) (w 0x123a06ec10d01b9 0x73c0e5412b8256 0x96e06d80c284af 0x1ee444e83590a51)) (q (w 0x7a213ac07305ce 0x1af439386590e46 0x157c0a981ef03ee 0x5fc32b81810c06) (w 0x606152800302d2 0x1240c082570399 0x9c406c83a5083e 0x1341e9827f04ea))) (q (q (w 0x1cc173863b0bfa 0x732024c0f501f2 0x5940bf84930952 0x11cc005820902c6) (w 0x15c1ee841d07e6 0x3d413a80490f0a 0x1ee40048003009a 0xb9c31d827f062e)) (q (w 0xb9c01285fd00e6 0x192c3d1400380e6 0x263d287270e7a 0x562001c00303c9) (w 0xc0ae80030a6e 0xd841e1400b813e 0x7d407b80cc804b 0x14f2024c2290e02)))))) (q (q (q (q (q (w 0x72c3ed826f0482 0x13615d85b1066e 0x85a039c2dd0bed 0x8fc26e80a503da) (w 0x3f4079857504be 0x1b3a04fc16f0b06 0x97c29e8149050e 0x296378878f0e7e)) (q (w 0x3ce30182230d89 0x9843f98629027d 0x33c06587db0826 0x1e7c10a828d0396) (w 0x26a067c6f10f1e 0xbf207ac2370166 0x6740f840f98076 0x1ac2d885a30332))) (q (q (w 0x56615d84550f22 0x1bc43c78797019e 0x56411040cf8f3e 0x1e3c067821d0eca) (w 0x33e210879f0de2 0x1dd406782610409 0x26c05b80f50d1a 0x22a04dc73f0fbe)) (q (w 0x102c1618013079a 0x206c06a80d3080e 0x84401c85a10ac6 0x2cc09780ed0452) (w 0x4c07380348073 0x44c3ee84070816 0x158c2a5881b01aa 0x17a2009c0b3025e)))) (q (q (q (w 0x7ec07383cd0972 0x156c2c780f7018a 0x2341ba80a70ab2 0x35406982c5002a) (w 0x6ba00ac20f025e 0x641e682c10092 0x1f74203840b01ce 0x15942b485fb0226)) (q (w 0x8ac10780150ac2 0x18f42d085ab0a02 0x4bc05980390026 0x5607b853c8027) (w 0x1ca201ac1350d7d 0x2cc10840398bde 0x48a024c1f3047a 0x93a045c8a7102a))) (q (q (w 0x206c0a5832f0292 0xf3c37e87950a96 0x29e1f484fc811b 0xc22062c3c90341) (w 0x176c18f830705ea 0x108430b40cf8736 0x2ee07e80ba81a7 0x52c17687c500c6)) (q (w 0x9840c181da81ab 0x48c10a881304be 0x3d607d812081db 0x1cda07dc0e90dd5) (w 0x231416b4035806a 0xa8a07ec7090faa 0x994245411391d2 0x5660eb853c825f))))) (q (q (q (q (w 0x3ba0b2c4d30bb9 0x188428440ef8a8a 0x46e08d838a82ff 0x1bfa0c0c2070e0d) (w 0x63a0e5c6f30b7a 0x13b200cc0190036 0x994034401b818a 0x73620d86e0818b)) (q (w 0xfa0f6c7cf0ed9 0x7d6248803f8516 0x110428087e30241 0x72e0e781ca83f7) (w 0x1b4c297804b0d9d 0xaec2d881728413 0x5320b9c7bf0b4e 0x9942f8414d83c2))) (q (q (w 0x1b4c33c8672841f 0xcc04342178e86 0x5141e482e30812 0x8762bb8070810f) (w 0x1c7a107c20f0da9 0xeda095c69d0256 0x1aca111c30905fe 0x7cc34b86a901da)) (q (w 0x16ec111838f07a2 0x22a115c4550b46 0x1cd43bc86a504c6 0xa0c0b0812b0456) (w 0x152c2dd8115058e 0xe6c22a81e5106e 0x43434284950f7e 0x4ac390422b81ba)))) (q (q (q (w 0xd5c29686ac8257 0x17941c783cb07a2 0x52c0b080010446 0x152c2dd8155022a) (w 0x2dc05a88370c1e 0x1b143df839b08aa 0x4ac06e810d0d0a 0x16ec13181228003)) (q (w 0x115439a87790d4a 0x1a1409583890002 0x62fe822b021a 0x16bc1ae816303cd) (w 0x121c1b882450912 0x1d0c0e587da8257 0x58e0f680e90a66 0x79e39c82070e31))) (q (q (w 0x8ae3c982070e59 0x1854211809d0f19 0x340a48207013b 0x152c0a5881b0e16) (w 0x81e0aa86c50736 0x1c8411bc1f301d9 0x81c3be87370f0e 0x58c163894302aa)) (q (w 0x1efc30784950a0a 0x168c2dd839b0a96 0x29a103c28308aa 0xcdc3ed832f04de) (w 0x14cc3a1812309a6 0x3a430686430dbe 0x16ec1cd881b03da 0x29e15d863708aa))))))))) (q (q (q (q (q (q (q (q (w 0x4741e7808d0e5d 0x152c08a86c50446 0x192c3c4408d8736 0x23439b87870e42) (w 0x10ac10380a7011b 0x16ec3df8837092a 0x68a053c28308aa 0x8e41978123036a)) (q (w 0x1cd43bc871f0442 0x29c373876f0eda 0x206c24a842b0506 0x18dc22a85bb0736) (w 0x29e0f280fd0576 0x3da08ec1e70e6d 0x1c9c06682db0b16 0xe6c2a5814b0e46))) (q (q (w 0x6040a4809c8347 0x8ac1e5832f0346 0x55440d870b0446 0x45403186c50296) (w 0xa8a04ec39b0a96 0x48c387825d096a 0x2743c387210cd6 0x58c36282c7023a)) (q (w 0x141400084950506 0x16ec1cd854b106e 0x1efc307815508aa 0x79417d80a7039a) (w 0x23414181628003 0x16ec3df88370506 0x3f40f2800108aa 0x85411c81ca8003)))) (q (q (q (w 0x1de42fe871f011b 0x43b6810d0ace 0x29e14187188003 0x229a000c8c50001) (w 0x55639687b104ca 0x1c5a0d1c72304a5 0x1a6434e862b04b2 0x99404541cd87c6)) (q (w 0x1c1c033806a83cf 0x60c0cc81f080cf 0x1e4409080b704c2 0x1c1c035808b042a) (w 0x1da43b1871d0c66 0x1d7c37287330a56 0x81e22a85a3021a 0x1bcc0f687d50311))) (q (q (w 0x4340068649063a 0x88e19d86488313 0x17f44a182070312 0x192c3b541898002) (w 0x8ae39987690e3a 0x1d0c29983b10e89 0x16ec1158067047b 0x40c485fd08aa)) (q (w 0x71c2a789608313 0x121c0d5812b0a2e 0x6ae3ea86808257 0x98416841c78166) (w 0x3dc050865100a2 0x13642508006848b 0x97425a80ae800f 0x17f4319813d040a))))) (q (q (q (q (w 0x2002057c0010312 0x70c4b4413d88ae 0x1924440819f03fe 0x2542538389033f) (w 0x2bc0c482b3027a 0xe2441f819e827b 0xa2415984a7012a 0x434057813d012b)) (q (w 0x18cc10240af8312 0x1ccc3b582650bfa 0x6aa09ec0af0002 0x1b7c39c82030026) (w 0x4c46287368027 0x1d0c3a287190a66 0x1cac2a487888027 0xd6c12c890f015a))) (q (q (w 0x192418e88810faa 0xe2411180e90712 0x4f405781890026 0x5dc0f240138bfa) (w 0x184c0b481fa815f 0x250c210813d8622 0x1de411c80010eb6 0x4c39a85fd0e3e)) (q (w 0x5dc062877a82ef 0x17f438f82390e6a 0x2520bbc0130ef2 0x17f4000875b021a) (w 0x1dea000c1770026 0x1c7c11c80010df6 0x4c39a87790bfa 0xc9c264400181fa)))) (q (q (q (w 0x1ccc3a187370e7e 0x2560a4853c8027 0x98412f803b03ae 0x181c110806b0e0e) (w 0x1cb43d481f30c06 0x5de07487930df2 0x1db20c4c6330095 0x51c2b9419f8726)) (q (w 0x6ae1998638828f 0x1d0c299804b0e6d 0x7ee11c804a8387 0x4c4332806f0285) (w 0x604394414383ca 0x1d943c185fd03ff 0x1dd43c786f10e7e 0x1cda101c8c50002))) (q (q (w 0x97c0ac42238726 0x8143ed814904c2 0x1ba43be85710e42 0x1ac38380610726) (w 0x56610185fd0446 0x5643b481890eb9 0x1d6a0acc2030bfa 0x23141018159033e)) (q (w 0x1cfc0a181c282b3 0x17f40ac80010a66 0x50c03381588287 0x50e03b825480cf) (w 0x4de1f181370d39 0x2b4334806f0231 0x8e42df813103ca 0x1cd43bc87750e3e)))))) (q (q (q (q (q (w 0x40ac85fd00ce 0xf5c204400181fa 0x10542274067863e 0x10341e484088233) (w 0x43c2dc83131036 0x11620acc1a703be 0x14cc3a1874509a6 0x67e39b87330652)) (q (w 0xca40cf815903c9 0x1d0c38c87370cca 0x5662fe80010e66 0x177c1a686190265) (w 0x7743ed86330ae2 0x220c0e785fd03be 0x17f40868289090e 0x15440d88052833f))) (q (q (w 0x524126807f00ce 0x3942d285571036 0x13bc2d885b70b72 0x8c413281bf042e) (w 0x1ac43d881f30652 0x43437c872d0ce6 0xa3410a872e80a7 0x1da2029c05300ff)) (q (w 0x172029c05300fe 0x14f42a5805d8292 0x74401f82330b52 0x2842c441b183aa) (w 0x205c05b807580ea 0x39407081b10946 0x1ec40f981d1042e 0x1be439686730d62)))) (q (q (q (w 0x1c20d8c10d0f26 0x1c62c2857d10c6 0x1c405080e50831 0x75433080b5016e) (w 0x19d40f9823903a2 0x10ac39786fd0f2a 0x77619486f283ab 0x1a2101c5fd0019)) (q (w 0x75413282030472 0x5640cf80530362 0x128a034c4610bfa 0x9a411c81e70222) (w 0x6c408680690d32 0x17f40ac819f00a6 0x5cc3b5405388c2 0x1184029875f0e3a))) (q (q (w 0x14e0cf81590bfa 0x1e1c3c485710189 0x5640cf805300d3 0x15ac18940538bfa) (w 0x167c44d840d03c6 0x462087c487021e 0x44606685ff0bc6 0x438c810f0479)) (q (w 0x5ca087c0530bfa 0x1cb43d8879308c2 0xf5409481108233 0x206c1008067065e) (w 0x16cc2dc86251062 0x44626987230b62 0x61c0ed81b702fd 0x44419b81bf0752))))) (q (q (q (q (w 0x1b6c397826509a6 0x11841d6842b0e46 0xf9406f88908223 0x66c2b7825081bf) (w 0x41417180df01b2 0x204c02a81690d6a 0xa4c2d888250b4a 0x3d206fc23903e6)) (q (w 0x98412f81db0306 0x1bf411c807d092a 0x28403840f58f2a 0x93400e8183035a) (w 0x20942d288130922 0x38407a81230b62 0x7cc230842b01ca 0x1c63ca86fd0472))) (q (q (w 0x454128806100e9 0x16842cd854b0b4e 0x2dc0ed81830242 0x844130825f016a) (w 0x1e5406f80710116 0x1f424a84610dfa 0x8e40f981e503c2 0x4640888239018a)) (q (w 0x14c03e810f1286 0x14e00084950bfa 0x14c31980c50ed5 0x17f408789430232) (w 0x17f4087894300d2 0x812009c01300a7 0x189c01f854304be 0x1efc0e981d70a9a)))) (q (q (q (w 0x1ea40f9822108aa 0x1a63c986f90e5a 0x49c30084150081 0xf941a785cd0022) (w 0x36413b869b07ce 0x8c3788461021a 0x4402480a28023 0x1a400080390e52)) (q (w 0xe4c21584610a0a 0x4600980530bfa 0x1da40f282830311 0x4602980110eca) (w 0x1e4c39681730f61 0x167406287aa8047 0x17f41c984610046 0x106008801300a6))) (q (q (w 0x79414181730e39 0x44020875f0ed6 0x872008c01308c2 0x106130825f03ae) (w 0x15c40f981230442 0x16c42d185fd0e42 0x1e1c3ae82bb08aa 0x443c186e90efa)) (q (w 0xe2421580530026 0x18403181f08023 0x88432381d303ae 0xadc07f800a8027) (w 0x1322005c2e503ca 0x2c0084049863a 0x121c3aa400b8002 0x3f4462800a8023))))))) (q (q (q (q (q (q (w 0x17cc20381608017 0xf242fe82bb0b62 0x18e00580d280a7 0x1a621082af015d) (w 0xd7c3c380b10f11 0x191411581d90012 0x1a415d85b10be6 0x14c1f382e300c6)) (q (w 0x14e1e4800b0002 0x4d41f3812f0f11 0x14c01a847b0d0a 0xd6000810d0792) (w 0xa8a029c3590001 0x447e80530c2e 0x7cc02a40538842 0x1563a1872d0d66))) (q (q (w 0x1cbc37e8795046d 0x2c01a805280c7 0x97c0c1821c806b 0x854091812104c2) (w 0x1e3c394859d0072 0x151c15d85b10de2 0x109c18740538196 0xe4c0294069884a)) (q (w 0x7cc02040718856 0x18cc38e83f90526 0x16c4038875f0dca 0x14c06585470576) (w 0x10409140718856 0x15c410a81f30083 0x1c4374877d0e42 0x151c2e387a100a6)))) (q (q (q (w 0x17f415d80cb0b62 0xd607e842b006a 0x1c4433d80610291 0x3a029c0a9019a) (w 0xc210817b018e 0x3a038c00b0002 0x8b40bc80ad06e6 0xc4422b81690052)) (q (w 0x151c39680030c26 0x1c439680cb03e6 0x2c21080010e86 0xc4406381568053) (w 0x1084038c17b0006 0x1f600580350002 0x1bfc0da84d709e9 0x1bcc10a81230d0e))) (q (q (w 0x1b7c39b87190a66 0x8e409e40a38856 0x16ec03e80a3001a 0x108424a802908aa) (w 0x108403d80350016 0x3607e80350016 0x19cc3588329077d 0x193448740298ed2)) (q (w 0xd6001836100e2 0x36c13180f30e2d 0x12ba038c2bb0b62 0xd841f387d10692) (w 0xbbc022808680f7 0xd9406c86f7004a 0x1ec413283a901e6 0x16c41b0802900f6))))) (q (q (q (q (w 0x8840e782bb0be6 0x1acc3b487930df2 0x11ec006800100e2 0x1cb43c38743021a) (w 0x11ec2e3800b0bfa 0x20fc0034029821a 0x92003c3e70512 0x13b436283c901b2)) (q (w 0x41b0890f015a 0x43423d87870052 0xf242034029801a 0x11615d80250be6) (w 0x11c40ad815d0271 0x1f61b083e70896 0x19942d6889b11f9 0x1ccc10a81dd039e))) (q (q (w 0x204a043c71906c2 0x8640c185950316 0x6d440d854703b6 0xd1c06581dd04da) (w 0x21c3a2821507f2 0x1ccc36f8739092a 0xa400585330e32 0x21e00680010bfa)) (q (w 0x2cc03d87d50ced 0x8542df8071039e 0xae4003407b8472 0xaa003c05700fa) (w 0xfa437f407b80f6 0x206c3b586fd065e 0xd1c0da826504be 0xac11c807f07f2)))) (q (q (q (w 0x1254215807b0147 0xa40068001010e 0x1c3c4407b8bfa 0x1c410286a704ca) (w 0x1ec39b87210ae2 0x340058001021a 0x70c39f40078bfa 0x1c043c5fd00f7)) (q (w 0x12c03e81248153 0x133c1c580d90572 0x8e41b085bf015a 0x3400080a90056) (w 0x2c00385fd0052 0x14cc025873e80fb 0xac0fd80a28097 0x4215807d0096))) (q (q (w 0x1c2fe8029001a 0x28420880728097 0x183c12f815f00ae 0x74c0eb80b7016a) (w 0x88400987bf040a 0x1d7439085710f06 0x1e0439b86e90efa 0x2c00080070096)) (q (w 0x1e07e85fd001a 0xd6000800d006a 0x8e448780ad009d 0xd4003802b06c2) (w 0x2314000800d0052 0x1ccc15487368003 0xfec3b640078e6a 0xa62fe8718801b)))))) (q (q (q (q (q (w 0x1c8438e860d0139 0x183c01485fd0e3e 0x1b841cd87bf0bda 0x12542828001083e) (w 0x107c14181a4806b 0x98c12d404b8002 0x1a6c06c80c2809f 0x224c28b837b04ba)) (q (w 0x13c34e83e70022 0x22240ca80a70096 0x420f8487034a 0xb1c10d4011806a) (w 0x1c5c133804f035a 0x16c434e83fd01b6 0x15341cd854b0576 0x1c8c38e872108aa))) (q (q (w 0x7a2025c6db0e5a 0xfe429882410492 0x1454288825d08ee 0x12f40fb81ef09a2) (w 0xf9c47e834f0986 0x1b6c39383bd0096 0x1c9439087230e5a 0x32c31480290bfa)) (q (w 0x125400080350022 0xa624c81a68023 0x54435286a90301 0x229c3c880710996) (w 0x87c06e800702c2 0xe6c2f682bb0b62 0x9ca003c4550a9a 0xe9c49d867d035a)))) (q (q (q (w 0x5f408e82150246 0x1d0c39e85330e76 0x1cd439c86df0e66 0x181415d85b1043e) (w 0x43df860f0196 0x272003c0070206 0xd61cd85ed01d2 0x17c09980cf00a5)) (q (w 0xd4c076832f09aa 0x1b9c3b787790ee2 0x17cc2d8821f006a 0x151c1cd854b0576) (w 0xd60f980cb0c52 0x3b2025c2070eb5 0x1ba43be8787058e 0x7cc025803503da))) (q (q (w 0xaec2d8821f000e 0x32c2a3839b0a96 0x1e00087bf0c1e 0x1d0c39b85330035) (w 0x2d400a4035843e 0x9840b5816d00e6 0x204c20985bf04be 0x1a5c35483430246)) (q (w 0x87c02a86ab0d5a 0x32c2a382bb0b62 0x1c40f984550a9a 0x21e4209879a802b) (w 0x145412e82050246 0xd3c26184c109a2 0x18a415d85b111fa 0x5435140538196))))) (q (q (q (q (w 0x7cc038805307ce 0x1efc3078007006a 0x141400080111286 0x72c10a4011892a) (w 0x1cdc2fe87190a66 0x25740dd40158e86 0x162c0e4403585aa 0x1ac00b83b508c6)) (q (w 0x20418b40538e0e 0x164307805305aa 0x1ac20987bf05e6 0x1de43cd87a301d2) (w 0x14a02fc4950002 0x1f623181fd05f2 0x111c0b785810199 0xdac0c7842f00a2))) (q (q (w 0xcfc44082a50cd6 0xb5416c83170636 0x5c302860f00fa 0x1efc2f685bb00b2) (w 0x115403587070196 0x1df43c3877f0736 0x125419e876d0f02 0xb54024831680fb)) (q (w 0x1efc179860f00a6 0x1c9c1de80d700b2 0x17c2fe871f0c1a 0x1414000810d00fa) (w 0x544a18011092a 0x1642aa81e48093 0x3a403580538f22 0x1414046805e80fb)))) (q (q (q (w 0x5402489430022 0x7c4028822e80bf 0x2d40cb81990b62 0x1c1c3c882bb0032) (w 0x1df43c3877f00d6 0x1db40f687810dd2 0xbec000804900be 0x12600a89430022)) (q (w 0x36406d86bb0789 0xf9c46d820480bf 0x11dc3968055027e 0xed423186d7032e) (w 0x18a42a6860f006a 0x32c22a87bf0c0a 0x1be43cd87a30826 0x125428280010f26))) (q (q (w 0x80c11c801a806b 0x250c00a8049006a 0x19c4353401b8022 0x792046c0d901b6) (w 0x4840d481cf0c46 0x1c842b8802d042a 0x23408a80590bfa 0x152c2a386290c1e)) (q (w 0x1e041cd80cb0f7e 0xc01a801b067a 0x444a180150092 0x5604380118002) (w 0x32200dc5fd0e59 0xd600881e50506 0x1263bc81770ed1 0x1f7c0c880690a79)))))))) (q (q (q (q (q (q (w 0x1e42034c10d0a56 0x60c03481150ade 0x9840b4814f003a 0x204c0e785bf04be) (w 0x12410a82390246 0xd410f81f303ca 0xaec30d85b10022 0x32c2a3839b0a96)) (q (w 0x6b40ce82fc806b 0x6343c8821509ae 0x52c0f282830e42 0x7b43be87870eba) (w 0x16c400880350eda 0xe6c2a582bb0c6e 0xd600080cb0a8e 0x2d401d826100e9))) (q (q (w 0x17f439687910abe 0x1f1c074806b002e 0x152c08686f90ef2 0x7ac08f40498736) (w 0x181c1e584bb0972 0xf401d81fd0772 0xe6c2f682bb0c6e 0xb8201ec0cb0c0a)) (q (w 0x1942c585530b2e 0x6ac00b803d045e 0x110c035870705e6 0x1b6c38f860d0e52) (w 0x415d87250e46 0x6443b7853c807b 0x14c08a406581d2 0x53c00e818300ca)))) (q (q (q (w 0x16fc12f826102d2 0x8e40918813039e 0x17f401e81f3042a 0x152c15d85b10092) (w 0xbec06585470736 0x74c0eb80f8807b 0x63410a879109ae 0x1e0c03585fd0e42)) (q (w 0x1db40f6877d0f0e 0xaec31b8035007a 0x5423080110002 0x6440308114802b) (w 0x81412f853d0292 0xfc0e981d7016e 0xa0c39682210026 0x1be43c9876903ca))) (q (q (w 0xe6c2a587a90e86 0x1cb201ac4550a9a 0x6543c8803d8506 0x45c172847500be) (w 0x118420f8743006a 0x443cc873e806b 0x199418e851c807f 0xaec30d81ab093e)) (q (w 0x45c172846f08ee 0x1cfc39d8443007e 0x4400a8035083e 0x394052403f8002) (w 0x3b4130816b058e 0x79409185bf0242 0x17f4394859d0072 0x1d94378878f0f2e))))) (q (q (q (q (w 0xe6c2a582bb0b62 0xe600080cb0a8e 0x75c05b825f02e1 0x4c091881303a6) (w 0x1bb439281f3042a 0xaec2d887610f16 0x622009c0cb0a8e 0xe40f282830726)) (q (w 0xfc0088015006a 0x21942e640398002 0xb9400180050286 0x107c14181168093) (w 0x1bc06c843880a7 0x17e392866d0f22 0xe1c03783e705d5 0x110c24f831d0216))) (q (q (w 0x1240d5805300be 0x11d423b8195009e 0xe408b82e508de 0x107c01f82bb0c36) (w 0x40088015006a 0x11dc113849e8073 0x135412e8519126e 0x48c1f384d109ae)) (q (w 0x1c840b0818d042a 0x1ba43ae81e50506 0xd43bf84430efa 0x16c40088783002a) (w 0xe415d86370c36 0xf9c1c3403f8002 0x127c027831d0d4e 0x11bc23a8477032a)))) (q (q (q (w 0x110c30d803f05ca 0x1cdc3bf87830576 0x420f80350072 0x1ca200ac0150022) (w 0x540088505000e 0x542fe804b0726 0x8bc2e181f0800f 0x2d43c881970332)) (q (w 0x1cb4074806b016e 0x1be43bc87a30f8e 0xaec2d8810d0f26 0x1ca201ac39b0a96) (w 0x8ba01cc59d0136 0xc6c01b82d50b16 0xfe02c82fb05e2 0x35c45a8019054a))) (q (q (w 0x1c9436d871f077a 0x32c302810d0e4e 0x1ec01a80390356 0xaec00382fb0bfa) (w 0x7ec0088001002a 0x17f403d80350072 0x4400a800705f6 0x3dc1a880cc800f)) (q (w 0x14b415380310b16 0x1d74006845300e6 0x1e043b6839b0bda 0x4c2006c77d0dd2) (w 0x79401f82830ae2 0x105c152801f001a 0x1dfc3c188b500d6 0x1e0439b86e90f0e)))))) (q (q (q (q (q (w 0x1c19e876d03da 0x1efc30780cb0c0a 0x1e0008011002a 0x24ec03982610149) (w 0x1ca420985bf040a 0x1d943cb879f0b3a 0x1efc30780cb0c0a 0x27a006c00103ca)) (q (w 0xc40e981d7003e 0xd7c28f88b500e6 0xef420b832f064e 0x17cc393871d0e46) (w 0x110c3da860f0576 0x4c0fd80cb0c0a 0x17f43d085c7001a 0x400880150f7e))) (q (q (w 0x12fc26886b8801b 0x15420981f307ce 0x18a43cd87a30e5a 0x4e22a854d0196) (w 0x7cc10a82390081 0x1e5c3c586ed0e4a 0x32c2a382bb0b62 0x1dc05682de8033)) (q (w 0x1ca42e681e50b7e 0xe00180050b3a 0xa94040846703c9 0x6ac33183bd116a) (w 0x32c30280190576 0x4c00181fb0002 0x5400685fd00f6 0xe00380010022)))) (q (q (q (w 0x129423481cf0aa9 0x1d74180830303ca 0x46c02c82bb0c36 0xa940b480ad00b2) (w 0x105c3e086c5022a 0x1dfc3c1808d116a 0xcf43c087370f0e 0x18a430780070006)) (q (w 0x32c3df854b0c0a 0x400880150736 0x14cc09d84848007 0x134c10c85fd0e32) (w 0x1d0c3a2873b0e66 0x18dc2f987390dbe 0x1600080030576 0xb1a003c6f50a11))) (q (q (w 0x60c0ed853d0322 0x204c12f826102da 0x1e5437e81f30246 0x1bd2006c79d0e5e) (w 0xcdc28486db0482 0x192c03382650752 0x8c03f800d09a6 0x125400285fd0456)) (q (w 0xaec32285f30b62 0x32c2a3839b0a96 0x1600084610006 0x142c28482410595) (w 0x9941d4828d066e 0x1ba43c3878909a6 0x1914002800d8e6e 0x118400182bb0b62))))) (q (w 0x171407d4005892a 0xf2008c7b10ef2 0x994008811702e6 0x11843c987430f62) (w 0x23 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136354945515551),(1,76473708684594434067922975),(2,5030634339837206789979691127406623),(3,517249969260297448406575614772508329574434),(4,792357796619918102712984354848),(5,1117021915707818015),(6,517282371951439167185660656219946834722848),(7,1116972981198831736),(8,343045836691101171887815058169612961316895),(12,594280738806770214743078035488),(13,16643981366),(16,121510666289266),(18,120960977158258),(19,187),(20,9335137998007966294048),(21,120408737988662),(22,139104395567159),(23,1638553),(24,1630361895557636173),(33,4464634540573118095392),(34,986372988440682528),(35,8338874179505261527154),(38,117270416733627991049125920),(40,1441218403963764753),(41,71032878391035500739092595),(43,1017933924792713330),(46,7890565455356656166736593024065546),(49,435612942355255766498880383385895665139728),(50,4421711386238358975924283461820422),(53,409860003831472142),(54,14228775111),(56,265742616732360733),(60,34758794281953104350126102),(62,435805068493128860833813889055),(63,9297978734806208741408),(65,1058472916629209118),(68,1080944732324888602),(69,36574249064727902658232346),(74,2028377149487147582856308617043978),(76,1035948321221533810),(78,270912167207977090402837384497282558464616821443256346),(85,36574286196934320937377824),(93,16321753051493542756696070),(95,1058466319492538482),(97,32989308600346),(98,4612231017208178212896),(101,420),(106,47521746744197034613650580761506676754),(110,981886983817388059),(117,1825612476385536330874805383479311),(119,247613398103517349159771635746),(120,14020088509751536082989),(121,18136064266755552825303066),(126,33),(128,66499000698567076326113426),(130,15503794342),(131,1035941174060408946),(132,3357573164031870754841),(137,14228799638),(138,1288047087694594062),(141,113812742258830),(142,37222156860801603929126895871936684055),(144,11437499272096421175334),(145,1441218405239021600),(148,14942425704640249831496),(149,344406966280501673537914587288527568298016),(150,15053106169082507141192),(152,62126165319697),(155,8301854520740831215648),(163,1139534413400613009),(164,14351814606019314769930),(166,1085497266796880017),(170,777502516148259315945191202842),(177,41210956484709903032618051183141183515),(178,14020088512500852424763),(179,120960977641626),(185,37783175091530654948974624),(186,1139540462392541341),(190,8634112156672665083962),(192,2028481148238765653707132259008543),(194,53330005327897),(200,14351832620417824284678),(201,113811198754951),(206,792375319070627035314632597536),(208,1139531660124422176),(209,450642212826580781818586660874),(211,96723400707168341942788128),(213,15200662114420499152913),(215,34456525915544701768908806),(217,307045703955184262902748815392),(220,14698586266),(222,139103389155442),(224,1058466322848104562),(226,121510733349014),(227,837701420219359255),(229,8891875632412988153888),(230,53174251895112627952549726246565830671),(237,277328793864097631546246447120),(239,9335137998015349252265),(242,174),(245,1693419988130259017),(246,8265123232001669980187),(248,136122750940485778154724214206602305159174),(250,6369444173131509922946491580030998),(252,11289668611578937106450),(253,544997683828809760),(255,326701314452882524697601137175171891986463),(258,4026990624),(260,74962256073004389526405150),(261,450647957179610338971116322833),(262,2312442301262406305528384630046738),(263,76171477040524195503800350),(265,8295815047059457006195102043095072),(266,66524144861216),(268,123323420671525002857275424),(270,51509653890049997393332488773183012898),(272,247611886318976968973818789919),(277,792357796619792001923417751584),(279,23575307942155871548686342),(282,2535600812172690388554471153336337),(285,11437526317883373985814),(286,9298276008123998036026),(290,53171574250564517535711672885842100230),(293,71952335094390630085134960507564015639),(296,94909974516707936260407322),(300,136351656902713),(309,16174973104),(326,68723436552224),(336,14020088508102268911676),(341,132506252443808),(349,413),(351,12765628834200420999194),(355,10551893412126692425745),(367,113809520967815),(388,53332488618016),(394,810742502202261534),(402,563016481593196636),(411,1441220608355901472),(414,8634112177563386011744),(417,1116992773615460380),(426,1522266157712302098),(432,14698569842),(443,1116994972370288697),(450,66528239034471),(457,62128917176352),(461,428),(468,1441220604195176480),(471,708177872841491411418101317646),(473,13577312604388663763017),(506,563013731606028348),(507,277331515939561726010775109666),(514,931042139757982528365619109949),(515,193520556802080),(519,1139534415481421978),(526,15705358563),(527,15436898419),(534,249),(537,13208413754460270542886),(552,70730646661362233630933022),(554,432),(558,1139534413400612981),(576,63779392733266),(581,563016481593065532),(602,1139527816330846322),(615,120406859235442),(628,139104664330354),(630,6510313504),(644,1711436585663037500),(656,819742001720664094),(657,4612231017211802509372),(658,66528037625912),(663,1116992773749678110),(665,1116994974383554617),(670,14315123789751604543522),(674,15089887040847405711394),(675,3449143),(677,3514655),(678,3547451),(686,3186967),(711,3186995),(714,3350835),(718,1117024661197946937),(721,3547447),(733,3547457),(735,2176968032515577339926),(736,3285329),(742,1080944184179867760),(747,8892384605701804777670),(752,68725987041312),(758,3514715),(760,9150404802557564420126),(764,1441184320109936669),(766,183),(769,32989308665882),(770,3449191),(771,32438948806682),(774,8043618185727237677083),(775,3416427),(788,3449203),(789,139103321661585),(799,594245071879327059109264850984),(800,16643981342),(801,9298140900131283918875),(803,17594266599438),(805,11806479223651947700256),(807,792356586586802898517040226336),(809,8855148803290304872478),(814,981871590654828571),(830,30790016974870),(844,7600878292668978028559),(845,1139531116342124698),(856,9150512881256066441231),(866,17594266632214),(899,409860003831472150),(900,159),(947,139103389261938),(986,196819561537571),(987,136354542829625),(991,416),(1002,153),(1005,3758489632),(1007,8855419042361449373723),(1025,116562259992721),(1033,1396182408629731366),(1037,3514721),(1040,1843353),(1042,3383607),(1052,114363102470286),(1088,132505379938511),(1097,1139544862318485724),(1101,139103053766856),(1102,1139531116342493384),(1114,13208413754460270772294),(1122,225),(1140,14094508182),(1181,13208413748962376736809),(1185,16980517099),(1188,9298240006267967594703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2401217 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x178439a80530479 0x67404a40138e8a 0x94412f82610076 0x17f403f872f0246) (w 0x1e5437e83af0e0e 0x16c4086877b0c86 0x151c1cd854b0576 0x5622a854d0196)) (q (w 0xf5c0db86e707ed 0x13b428483f50482 0x99414683a9066e 0x19142d8801509a6) (w 0x64429e401f8576 0x1440e8825f016e 0x18c09181f504a2 0x5943ca86fd0e5e))) (q (q (w 0x11d403f8477032a 0x7c172805308de 0x118420f80110026 0x151c15d86450b62) (w 0x422a854d0196 0xaec2d88645001a 0x1424a84610006 0x361418720800b)) (q (w 0x1d1439d84d30709 0x52008c7430e7e 0x1eac1c9876b1292 0x4e008841f0f62) (w 0x563c981730035 0x81400c83850b39 0x542fe84d304ca 0xc00080110026)))) (q (q (q (w 0x32009c00508c2 0x110c13281e50086 0x1dfc3c1878909a6 0x1400987370f0e) (w 0xcd2002c0030002 0xc94184847d046a 0x17040948219009a 0x16442c985950b1e)) (q (w 0x7e410f823c801b 0x7ac25f8097001a 0x206c31b8629066e 0xaec06584950b76) (w 0x1154269839b0902 0x1d1439d817d0022 0x1ce436f87430e7a 0x1f42f38354801b))) (q (q (w 0x5a405a836f0a8a 0x130c25f825f04c2 0x48449d81cf0cfa 0x1fc0f982390246) (w 0x181431485fd0e5e 0x104c06585bb0b46 0x1e5437e87a508aa 0x14006879d0f62)) (q (w 0x1192008c0010006 0x76a009c19708fe 0x8cc072853d00ba 0x794141872d02aa) (w 0x153430781870026 0x1efc14682050a96 0x1e8c1cd841308aa 0x12543c986f90f36))))) (q (q (q (q (w 0x14006801104ca 0x1a009c0010006 0x19141eb823f0482 0xaec14684ed040a) (w 0x3ba003c6ef04ca 0x1c9439186db03d6 0x8e411f824101e2 0x18dc32283d707aa)) (q (w 0xaec2768205000e 0x4c2fe84d304ca 0x1400684950022 0x1cba003c0010006) (w 0x1ec43d585fd03f6 0x11e41d9812c8023 0x1e8c3d482a10426 0x186c3c986f90f36))) (q (q (w 0x1e7a009c2bb0c8a 0x7ac31f40158156 0x6dc00a85230f2e 0x13b428483d707aa) (w 0x61c00984d3066e 0x44132828d0752 0xaec2d886370c8a 0xc000800d000e)) (q (w 0xdb40774007800a 0x7ac07881870062 0x183c102848b066e 0x12042d886370c8a) (w 0xaec3df8265051a 0x1e1c3bf878909a6 0x1e0439b86e90efa 0xc0028007067a)))) (q (q (q (w 0x1f7a001c8c50002 0x17f40b140058366 0x1ce400284010e6a 0x4001873b0e86) (w 0x20841bb81a0800b 0x1452003c3eb0e86 0x3612e8517080a 0x37400280070e6d)) (q (w 0x17f430640058c86 0x460b58812800f 0x97c12380b700ca 0x8e409185bf036a) (w 0x16c407486e7042a 0x1c06585470576 0x1407487790ee2 0xf2401240058002))) (q (q (w 0xc0224007880e 0x1cdc1b0840e8027 0x4e3a280030026 0x1a00ac8810631) (w 0x1e15d85f301b2 0xd84207869b0d4d 0x36c06c8003000e 0x1e241f080248033)) (q (w 0x36c00c86b5000e 0xc00280d90026 0xa0c0e38718800b 0x1e00286c503ca) (w 0x4e40188390545 0x10743b3806d0bad 0x121c0a640199286 0x1da40f286b1013a)))))) (q (q (q (q (q (w 0xe441cd85ed00d6 0x12543bc81090d22 0x17f439688c50f0e 0x1b400a401b8f62) (w 0xe4403580590036 0x1cb43bc81090d22 0x74c0f840158bfa 0x6e110806103ae)) (q (w 0x4c402d81490495 0x4a00fc6c508aa 0x19cc3b4839100b2 0x543d4801b003e) (w 0x42430780b70d22 0x1cb43df86c500d6 0x1e4c37c87790bfa 0x19b200ac007000a))) (q (q (w 0x8e3bf868b0c56 0xa2434c84e90299 0x43424381a71126 0xd611c81a08063) (w 0x1c7c39382bf0e39 0x1074023834f006a 0x16c401081070062 0x45405685ed0576)) (q (w 0x17f4362839b0a96 0x912018c0010006 0x64018403580b6 0x1dd200cc0030002) (w 0xe4c378878f03fe 0x1d843af81b28063 0x1e0a018c0310eca 0x7343904039918a)))) (q (q (q (w 0xe40068022807b 0x152c31b861b058e 0x48c36280b30736 0x1d8201cc2bb0b62) (w 0x48c01c8765001a 0x186c2d88021007a 0x152c08a82bb0c6e 0x42fe80310736)) (q (w 0x1c00a80190006 0xd4117400d800a 0x2242e680b5006e 0xbec378878f0e52) (w 0xe440094031802e 0x1c9433680b30d16 0x22d420881bc8027 0xab401881ab0026))) (q (q (w 0x16c408d82df054a 0x16406586050576 0x2b41cd854b022a 0x64c0f240138d8a) (w 0x4a018c0ad0062 0x1c00a80190006 0x1400085fd001a 0x2cc00f80228027)) (q (w 0x1b143c586ed0e4a 0x8e1cd854b022a 0xde39087b7026d 0x894117803b0c0d) (w 0x108c01b80b5003e 0x46c1528433116a 0x5c02c80ad05f6 0x45401884430f6a))))) (q (q (q (q (w 0xaec2d8839b0a96 0x8c06586050d8a 0x1b1415d85b10062 0x4c1cd854b022a) (w 0x400c800d0bfa 0x5400380050006 0x1e2415587aa801b 0x1dac01081810036)) (q (w 0x1dec03586fd0f2a 0x21401982a28027 0xe440a280131006 0x1ad401a86930cea) (w 0x1c405a80b3039e 0x16c42fe872f00fe 0xaec3628059002e 0x1e5437e877b00d6))) (q (q (w 0x140018015001a 0xd840894007800e 0x1cb405986910722 0x5d4089400d815a) (w 0x227412e810108d6 0x264091841d1136 0xac02b84cf11d2 0x1c086800d06c2)) (q (w 0x2b415d85b10006 0x1400085fd0d8a 0x2cc3ea8692800f 0x17f436280070e5e) (w 0x3cc1024005800a 0x1de407485fd0e5a 0x1e002874304ca 0x231439a85e103d9)))) (q (q (q (w 0xaec2d8860d0c96 0x1cd4462811c801b 0x9040d140138dbe 0x1fc1d4864b0186) (w 0x1184030801304ca 0x1b1415d85b1066e 0x152c003800d022a 0x1428285fd0736)) (q (w 0x2cc01786808027 0x2b408d82ad0e32 0x23c01d80ba802b 0x180c06182430db6) (w 0x5413283a90c96 0x16400b80130456 0x152c00686c5022a 0x17f415d839b0b62))) (q (q (w 0x1e00380050a0a 0x3611d820d0451 0x5240d780110a79 0x39c071800d016e) (w 0x17841cb8736801b 0x3436280b30d02 0x14cc19b812304de 0x1d0c39d87350e32)) (q (w 0x32c2a387390dbe 0x1400082bb0b62 0x193a006c0030bfa 0x1c7a008c60d01d2) (w 0xec00b822f01aa 0x4540798153011e 0x82c36286030186 0xea412c80d10022))))))) (q (q (q (q (q (w 0xe6c2a5800d04ca 0x141415d85b10012 0x1e2fe8007000a 0x19f4323809301d5) (w 0x1b7c28283f30206 0x231439980ad0e32 0x9420e81c10372 0x140008057099e)) (q (w 0x14cc0018007075a 0x71c36280d90bfa 0x3a004c5fd0e32 0x2fc26780c1017a) (w 0x3cc20e834301b2 0xac02b80710c96 0xaec2d88265040a 0x24132820504b2))) (q (q (w 0xc00280070bfa 0x792001c0fd0002 0x1494367400583be 0x87c29786cb0052) (w 0x87c00186bf041e 0x1902003c70901fa 0x1e21680070006 0x262148423097d)) (q (w 0x1b1a006c7090d7d 0x87c384800f8412 0x1a52008c0070016 0x97413186d5028e) (w 0x1b242f8865302e6 0x87c36985210d7e 0x1c24003800b08c2 0x53c10e40118022)))) (q (q (q (w 0x484130825f0306 0x11542d182050fb6 0x7cc06586290012 0x4607e80108013) (w 0x1409582790629 0x1b52002c6d3005a 0x1b4c2908005018a 0x59c1514005843e)) (q (w 0x204c0b48105038a 0x2b406c865d104a 0x17e403c808b0b62 0x1484002869504c6) (w 0x3f40f9821f0da6 0x44003800b0d7e 0x1c2404140058e12 0x10b400280070016))) (q (q (w 0x87c001800e800b 0x231438480fd085a 0x16c40918640800f 0x1c24297400b8576) (w 0x10ac004821f0002 0x26001800c8003 0x98429e855d0171 0x204c00e80030016)) (q (w 0x7cc33e84550b46 0x5ac261809101fa 0x114436584d70826 0x19f436486b70d9a) (w 0x32c314821f0a5e 0x1422a85a31026 0x240f980030da6 0x3e07e8000801b))))) (q (q (q (w 0x340a081cb0309 0x1b1c0048007001e 0xc369821f0a5e 0x117434a400d8e12) (w 0x412e826308a2 0x7cc00180050016 0x1c2407e800d0012 0x1a5425a826a8003)) (q (w 0x1f6c12e8263039e 0xc35f852f0be2 0x1c24003821f0002 0x83a000c42d01fa) (w 0x1afc000821f0006 0x10b407e87090006 0x42fe86bc8003 0x9c21687090006))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h32 h55 h59 h61 h95 h96 h97 h102 h107 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2401217 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1271,Z2435,Z3774⟩,⟨Z401,(R u127 (R u95 Z1595 95) 127),Z2768,Z3924⟩,⟨Z665,Z1965,(R (R Z3096 u44 44) u59 59),(R Z4018 u23 23)⟩,⟨Z970,(R u108 (R u98 Z2158 98) 108),Z3498,Z4136⟩⟩,⟨⟨(R u65 Z118 65),Z1343,(R (R Z2539 u97 97) u114 114),Z3830⟩,⟨(R u65 Z452 65),(R u98 Z1736 98),(R Z2881 u55 55),Z3947⟩,⟨(R Z772 u111 111),Z2014,(R u63 Z3265 63),Z4041⟩,⟨Z1065,(R u108 Z2262 108),Z3578,Z4159⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1412 32),Z2647,Z3866⟩,⟨(R u107 Z547 107),(R u34 Z1811 34),(R (R Z2935 u59 59) u61 61),Z3967⟩,⟨(R u32 Z796 32),Z2054,Z3325,Z4062⟩,⟨(R u82 Z1119 82),(R Z2324 u111 111),Z3633,(R u82 Z1119 82)⟩⟩,⟨⟨Z315,(R u32 Z1502 32),Z2700,(R Z3900 u23 23)⟩,⟨Z630,Z1875,Z2991,Z3986⟩,⟨(R u82 Z906 82),(R u107 Z2102 107),Z3432,Z4108⟩,⟨Z1218,Z2359,Z3692,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1282,Z2459,Z3794⟩,⟨Z406,(R (R u95 Z1600 95) u96 96),Z2783,Z3931⟩,⟨Z721,(R Z1983 u55 55),(R Z3199 u61 61),(R Z4025 u23 23)⟩,⟨(R u18 Z983 18),(R u108 (R u107 Z2205 107) 108),Z3524,Z4140⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3837⟩,⟨Z486,(R Z1768 u43 43),Z2901,Z3953⟩,⟨(R u32 Z780 32),Z2020,(R u63 Z3269 63),Z4046⟩,⟨Z1074,(R u108 Z2269 108),Z3595,Z4163⟩⟩,⟨⟨(R u65 Z232 65),Z1464,Z2656,Z3875⟩,⟨(R u107 Z556 107),(R u108 (R u98 Z1827 98) 108),(R (R Z2959 u123 123) u125 125),Z3973⟩,⟨Z821,(R Z2058 u102 102),Z3335,Z4083⟩,⟨(R u95 Z1163 95),Z2329,Z3641,(R u95 Z1163 95)⟩⟩,⟨⟨Z331,Z1509,(R (R Z2726 u55 55) u61 61),Z3908⟩,⟨Z634,Z1894,Z2997,Z3999⟩,⟨Z917,(R Z2115 u97 97),Z3460,Z4112⟩,⟨Z1235,Z2367,Z3733,Z1235⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1299 18),Z2488,Z3806⟩,⟨(R u1 Z421 1),(R u32 (R Z1630 u31 31) 32),(R (R Z2804 u102 102) u114 114),Z3938⟩,⟨Z735,Z1997,(R (R Z3224 u125 125) u128 128),(R Z4030 u23 23)⟩,⟨(R u82 Z1008 82),(R u108 (R u107 Z2253 107) 108),Z3559,Z4147⟩⟩,⟨⟨Z174,(R u95 Z1384 95),(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨Z517,(R u107 Z1781 107),(R (R Z2910 u119 119) u128 128),Z3958⟩,⟨(R u32 Z785 32),Z2029,(R u63 (R u32 Z3273 32) 63),Z4051⟩,⟨(R u18 Z1082 18),Z2285,Z3614,Z4167⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1471 u31 31) u61 61),Z2673,Z3882⟩,⟨Z565,(R u98 Z1837 98),Z2965,Z3978⟩,⟨(R u18 (R u1 Z836 1) 18),Z2070,Z3372,Z4093⟩,⟨(R u32 Z1196 32),Z2333,Z3663,(R u32 Z1196 32)⟩⟩,⟨⟨Z341,(R u32 Z1516 32),(R (R Z2748 u119 119) u125 125),Z3915⟩,⟨Z650,(R (R Z1903 u97 97) u102 102),(R Z3013 u114 114),Z4009⟩,⟨(R Z940 u23 23),(R u34 Z2134 34),Z3465,Z4127⟩,⟨Z1247,(R Z2377 u102 102),Z3756,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1319 82),Z2513,Z3823⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1668 1) 34),Z2872,Z3942⟩,⟨(R u95 Z753 95),(R (R Z2009 u111 111) u119 119),(R Z3228 u125 125),Z4034⟩,⟨Z1043,(R u108 (R u107 Z2257 107) 108),Z3572,Z4155⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1401 32),(R (R Z2642 u119 119) u123 123),Z3860⟩,⟨(R Z534 u43 43),(R u107 Z1792 107),Z2922,Z3962⟩,⟨Z790,Z2044,Z3319,Z4057⟩,⟨(R u82 Z1107 82),(R Z2302 u61 61),Z3618,(R u82 Z1107 82)⟩⟩,⟨⟨Z300,(R u95 Z1487 95),Z2681,Z3886⟩,⟨Z618,Z1860,Z2977,(R Z3982 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z2091 107),Z3412,Z4101⟩,⟨(R u32 Z1202 32),Z2345,Z3684,(R u32 Z1202 32)⟩⟩,⟨⟨Z346,Z1545,Z2755,Z3919⟩,⟨Z659,(R u34 Z1922 34),Z3086,Z4013⟩,⟨Z962,(R u98 Z2148 98),Z3491,Z4131⟩,⟨Z1256,(R u63 Z2392 63),Z3763,Z1256⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1274,Z2450,Z3784⟩,⟨Z403,(R u127 (R u95 Z1597 95) 127),Z2776,Z3926⟩,⟨Z671,Z1971,(R u108 Z3111 108),(R Z4020 u23 23)⟩,⟨(R u18 Z971 18),(R u98 Z2160 98),Z3500,Z4137⟩⟩,⟨⟨(R u65 Z125 65),Z1344,(R u34 (R u18 Z2551 18) 34),Z3831⟩,⟨Z455,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),(R Z2883 u55 55),Z3949⟩,⟨Z777,Z2016,(R u63 Z3266 63),Z4042⟩,⟨Z1069,(R u108 Z2265 108),Z3579,Z4160⟩⟩,⟨⟨(R u65 Z221 65),(R u32 Z1413 32),Z2652,Z3868⟩,⟨(R u107 Z548 107),(R u34 Z1812 34),(R (R Z2938 u59 59) u61 61),Z3969⟩,⟨(R u32 Z797 32),Z2055,Z3327,Z4063⟩,⟨(R u82 Z1120 82),(R (R Z2325 u111 111) u125 125),Z3635,(R u82 Z1120 82)⟩⟩,⟨⟨Z318,(R u32 Z1503 32),(R (R Z2721 u55 55) u61 61),Z3901⟩,⟨Z631,Z1877,Z2992,Z3989⟩,⟨(R u82 Z907 82),(R u107 Z2103 107),Z3437,Z4109⟩,⟨Z1224,Z2361,Z3697,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1290 18),(R Z2460 u44 44),Z3800⟩,⟨(R u1 Z411 1),(R u32 Z1617 32),Z2788,Z3934⟩,⟨Z722,(R Z1984 u55 55),(R Z3200 u61 61),(R Z4026 u23 23)⟩,⟨(R u18 Z985 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3525,Z4141⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1366 u31 31) u59 59),Z2594,Z3840⟩,⟨Z492,(R Z1770 u43 43),(R (R Z2906 u119 119) u128 128),Z3955⟩,⟨Z781,Z2021,(R u63 Z3270 63),Z4047⟩,⟨Z1076,(R u108 Z2275 108),Z3596,Z4164⟩⟩,⟨⟨(R u65 Z233 65),(R Z1468 u31 31),Z2664,Z3879⟩,⟨(R u107 Z557 107),(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),Z3975⟩,⟨(R Z826 u96 96),(R Z2059 u102 102),Z3337,Z4085⟩,⟨(R u95 Z1172 95),Z2330,Z3644,(R u95 Z1172 95)⟩⟩,⟨⟨Z333,Z1510,Z2732,Z3909⟩,⟨Z643,Z1898,Z2998,Z4000⟩,⟨Z926,Z2117,Z3462,Z4113⟩,⟨Z1236,Z2371,Z3735,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1303 18),Z2499,Z3808⟩,⟨(R u1 Z423 1),(R u32 (R Z1631 u31 31) 32),(R (R Z2805 u102 102) u114 114),Z3939⟩,⟨(R Z747 u31 31),(R (R Z2005 u111 111) u119 119),(R (R Z3225 u125 125) u128 128),(R Z4031 u23 23)⟩,⟨(R u82 Z1009 82),(R u108 (R u107 Z2254 107) 108),Z3560,Z4149⟩⟩,⟨⟨Z185,(R u32 Z1395 32),(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨Z518,(R u107 Z1789 107),(R Z2911 u128 128),Z3959⟩,⟨Z786,Z2031,(R u63 (R u32 Z3274 32) 63),Z4053⟩,⟨(R u18 Z1083 18),(R Z2297 u61 61),Z3615,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1473 u31 31) u61 61),Z2678,Z3883⟩,⟨(R Z588 u44 44),(R u108 (R u98 Z1839 98) 108),Z2966,Z3979⟩,⟨(R u18 (R u1 Z838 1) 18),Z2083,Z3384,Z4095⟩,⟨(R u32 Z1197 32),Z2339,Z3665,(R u32 Z1197 32)⟩⟩,⟨⟨Z342,Z1525,(R (R Z2750 u119 119) u125 125),Z3916⟩,⟨Z651,(R u34 Z1906 34),(R Z3015 u114 114),Z4010⟩,⟨Z950,(R u34 Z2135 34),Z3467,Z4128⟩,⟨Z1248,(R Z2381 u102 102),Z3758,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1323 82),Z2525,Z3826⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1669 1) 34),Z2875,(R Z3943 u23 23)⟩,⟨(R u95 Z756 95),(R (R Z2010 u111 111) u119 119),(R Z3229 u128 128),Z4036⟩,⟨(R Z1046 u23 23),(R u108 (R u107 Z2258 107) 108),Z3574,Z4156⟩⟩,⟨⟨(R u1 Z206 1),Z1403,(R Z2644 u123 123),Z3861⟩,⟨(R Z536 u43 43),(R Z1795 u97 97),Z2932,(R Z3963 u23 23)⟩,⟨(R u32 Z791 32),Z2045,Z3321,Z4059⟩,⟨(R u82 Z1109 82),Z2311,Z3619,(R u82 Z1109 82)⟩⟩,⟨⟨Z302,(R Z1498 u125 125),Z2690,Z3895⟩,⟨Z621,Z1866,Z2978,Z3983⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z2093 107),Z3417,Z4104⟩,⟨(R Z1205 u23 23),Z2354,Z3686,(R Z1205 u23 23)⟩⟩,⟨⟨Z347,Z1546,Z2757,Z3921⟩,⟨Z660,Z1958,(R (R Z3092 u44 44) u59 59),Z4014⟩,⟨Z963,(R u98 Z2151 98),Z3493,Z4132⟩,⟨Z1260,(R u63 Z2396 63),Z3764,Z1260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1277,(R Z2456 u44 44),Z3787⟩,⟨Z404,(R u127 (R u95 Z1598 95) 127),Z2779,Z3928⟩,⟨Z719,(R Z1979 u55 55),Z3177,(R Z4022 u23 23)⟩,⟨(R u18 Z972 18),(R u98 Z2163 98),Z3505,Z4138⟩⟩,⟨⟨(R u65 Z126 65),Z1355,(R u34 (R u18 Z2557 18) 34),Z3833⟩,⟨Z469,Z1746,(R Z2884 u55 55),Z3951⟩,⟨Z778,Z2017,(R u63 Z3267 63),Z4044⟩,⟨Z1070,(R u108 Z2266 108),Z3589,Z4161⟩⟩,⟨⟨(R u65 Z227 65),Z1452,Z2653,Z3873⟩,⟨(R u107 Z551 107),(R u34 Z1815 34),Z2946,Z3971⟩,⟨Z814,Z2056,Z3328,Z4064⟩,⟨(R u95 Z1157 95),(R (R Z2326 u111 111) u125 125),Z3637,(R u95 Z1157 95)⟩⟩,⟨⟨(R Z323 u23 23),(R u32 Z1504 32),(R (R Z2722 u55 55) u61 61),Z3902⟩,⟨Z632,Z1892,Z2994,Z3993⟩,⟨(R u82 Z910 82),(R u107 Z2106 107),Z3439,Z4110⟩,⟨Z1227,Z2362,Z3703,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1293 18),(R Z2461 u44 44),Z3801⟩,⟨(R u1 Z414 1),(R u32 Z1623 32),Z2794,Z3936⟩,⟨Z724,Z1985,(R Z3201 u61 61),(R Z4028 u23 23)⟩,⟨(R u82 Z997 82),(R u108 (R u107 Z2250 107) 108),Z3546,Z4143⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1367 u31 31) u59 59),Z2597,Z3841⟩,⟨Z512,(R u107 Z1777 107),(R (R Z2907 u119 119) u128 128),Z3956⟩,⟨(R u32 Z783 32),Z2025,(R u63 (R u32 Z3271 32) 63),Z4048⟩,⟨(R u18 Z1077 18),Z2276,Z3602,Z4165⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1469 u31 31) u61 61),Z2665,Z3880⟩,⟨(R u107 Z558 107),(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125),Z3976⟩,⟨(R Z828 u96 96),(R Z2063 u102 102),Z3339,Z4087⟩,⟨(R Z1178 u119 119),Z2331,Z3649,(R Z1178 u119 119)⟩⟩,⟨⟨Z335,(R u32 Z1513 32),Z2736,Z3912⟩,⟨Z645,(R (R Z1900 u97 97) u102 102),Z3001,Z4005⟩,⟨Z937,(R u34 Z2122 34),Z3463,Z4124⟩,⟨Z1241,Z2374,Z3739,Z1241⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1306 18),Z2511,Z3810⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1663 1) 34),Z2859,Z3940⟩,⟨(R Z748 u31 31),(R Z2006 u111 111),(R (R Z3226 u125 125) u128 128),(R Z4032 u23 23)⟩,⟨Z1023,(R u108 (R u107 Z2255 107) 108),Z3561,Z4151⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1399 32),(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨Z524,(R u107 Z1790 107),Z2912,Z3960⟩,⟨(R u32 Z787 32),Z2034,Z3317,Z4055⟩,⟨(R u18 Z1087 18),(R Z2299 u61 61),Z3616,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),(R u95 Z1484 95),Z2679,Z3884⟩,⟨(R Z590 u44 44),Z1852,Z2968,Z3980⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2086 u43 43),Z3385,Z4097⟩,⟨(R u32 Z1199 32),Z2341,Z3670,(R u32 Z1199 32)⟩⟩,⟨⟨Z344,Z1535,(R (R Z2752 u119 119) u125 125),Z3917⟩,⟨Z653,(R u34 Z1910 34),(R Z3017 u114 114),Z4011⟩,⟨Z952,(R u34 Z2137 34),Z3488,Z4129⟩,⟨Z1251,(R u63 Z2385 63),Z3760,Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1332 82),(R (R Z2537 u97 97) u114 114),Z3828⟩,⟨(R u65 Z449 65),(R u34 Z1714 34),Z2878,Z3944⟩,⟨(R u95 Z758 95),Z2011,(R u63 Z3235 63),Z4038⟩,⟨Z1053,(R u108 (R u107 Z2259 107) 108),Z3575,Z4157⟩⟩,⟨⟨(R u1 Z207 1),Z1404,(R (R Z2645 u119 119) u123 123),Z3863⟩,⟨(R u107 Z542 107),Z1799,(R (R Z2933 u59 59) u61 61),Z3964⟩,⟨(R u32 Z793 32),Z2046,Z3323,Z4060⟩,⟨(R u82 Z1113 82),Z2320,Z3620,(R u82 Z1113 82)⟩⟩,⟨⟨Z305,Z1500,(R Z2697 u114 114),Z3896⟩,⟨Z622,Z1868,Z2981,Z3984⟩,⟨(R u82 (R u65 Z866 65) 82),(R u107 Z2094 107),Z3422,Z4105⟩,⟨Z1212,Z2356,Z3688,Z1212⟩⟩,⟨⟨Z353,(R u127 (R u95 Z1592 95) 127),Z2761,(R Z3922 u23 23)⟩,⟨Z663,Z1959,(R Z3093 u59 59),Z4015⟩,⟨Z964,(R u108 (R u98 Z2154 98) 108),Z3495,Z4133⟩,⟨Z1265,(R u63 Z2398 63),Z3765,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1280,(R Z2458 u44 44),Z3789⟩,⟨Z405,(R u127 (R u95 Z1599 95) 127),Z2781,Z3930⟩,⟨Z720,(R Z1982 u55 55),(R Z3198 u61 61),(R Z4024 u23 23)⟩,⟨(R u18 Z981 18),(R u108 (R u107 Z2198 107) 108),Z3521,Z4139⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3835⟩,⟨(R Z484 u2 2),Z1752,Z2897,Z3952⟩,⟨Z779,Z2019,(R u63 (R u32 Z3268 32) 63),Z4045⟩,⟨Z1072,(R u108 Z2267 108),Z3591,Z4162⟩⟩,⟨⟨(R u65 Z231 65),Z1453,Z2655,Z3874⟩,⟨(R u107 Z554 107),(R u98 Z1826 98),Z2948,Z3972⟩,⟨Z818,Z2057,Z3333,Z4079⟩,⟨(R u95 Z1160 95),(R (R Z2328 u111 111) u125 125),Z3639,(R u95 Z1160 95)⟩⟩,⟨⟨Z330,Z1506,(R (R Z2724 u55 55) u61 61),Z3904⟩,⟨Z633,Z1893,Z2995,Z3997⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2109,Z3445,Z4111⟩,⟨(R Z1229 u96 96),Z2365,Z3706,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1297 18),(R (R Z2485 u111 111) u128 128),Z3803⟩,⟨(R u1 Z420 1),(R u32 (R Z1629 u31 31) 32),(R (R Z2802 u102 102) u114 114),Z3937⟩,⟨Z725,Z1988,Z3223,(R Z4029 u23 23)⟩,⟨(R u82 Z1000 82),(R u108 (R u107 Z2252 107) 108),Z3553,Z4145⟩⟩,⟨⟨Z139,(R u95 Z1379 95),(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨Z513,(R u107 Z1780 107),(R (R Z2909 u119 119) u128 128),Z3957⟩,⟨Z784,Z2028,(R u63 Z3272 63),Z4049⟩,⟨(R u18 Z1081 18),Z2281,Z3613,Z4166⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1470 u31 31) u61 61),Z2670,Z3881⟩,⟨Z559,(R u108 (R u98 Z1836 98) 108),(R (R Z2964 u123 123) u125 125),Z3977⟩,⟨(R u18 (R u1 Z833 1) 18),Z2064,Z3341,Z4091⟩,⟨Z1182,Z2332,Z3661,Z1182⟩⟩,⟨⟨Z336,(R u32 Z1515 32),(R (R Z2747 u119 119) u125 125),Z3914⟩,⟨Z648,(R (R Z1901 u97 97) u102 102),Z3003,Z4007⟩,⟨(R Z938 u23 23),(R u34 Z2125 34),Z3464,Z4125⟩,⟨Z1242,(R Z2376 u102 102),Z3745,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1311,Z2512,Z3813⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1666 1) 34),Z2871,Z3941⟩,⟨(R Z749 u31 31),(R (R Z2008 u111 111) u119 119),(R (R Z3227 u125 125) u128 128),(R Z4033 u23 23)⟩,⟨Z1032,(R u108 (R u107 Z2256 107) 108),Z3564,Z4154⟩⟩,⟨⟨Z194,(R u32 Z1400 32),(R (R Z2641 u119 119) u123 123),Z3858⟩,⟨Z529,Z1791,Z2920,Z3961⟩,⟨(R u32 Z789 32),Z2043,Z3318,Z4056⟩,⟨(R u18 Z1089 18),(R Z2300 u61 61),Z3617,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),(R u95 Z1485 95),Z2680,Z3885⟩,⟨(R u108 Z604 108),Z1855,Z2969,(R Z3981 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2088 u43 43),Z3395,Z4099⟩,⟨(R u32 Z1200 32),Z2343,Z3680,(R u32 Z1200 32)⟩⟩,⟨⟨Z345,Z1536,Z2753,Z3918⟩,⟨Z657,(R u34 Z1916 34),Z3071,Z4012⟩,⟨Z961,(R u108 (R u98 Z2145 98) 108),Z3489,Z4130⟩,⟨Z1254,(R u63 Z2390 63),Z3762,Z1254⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1341,(R (R Z2538 u97 97) u114 114),Z3829⟩,⟨(R u65 Z450 65),(R u34 (R Z1729 u2 2) 34),(R Z2880 u55 55),Z3945⟩,⟨(R u95 Z767 95),Z2013,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4040⟩,⟨Z1059,(R u108 Z2261 108),Z3577,Z4158⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1407 32),(R (R Z2646 u119 119) u123 123),Z3864⟩,⟨(R u107 Z545 107),(R u34 Z1802 34),(R (R Z2934 u59 59) u61 61),Z3965⟩,⟨(R u32 Z794 32),Z2047,Z3324,Z4061⟩,⟨(R u82 Z1115 82),(R (R Z2323 u111 111) u125 125),Z3632,(R u82 Z1115 82)⟩⟩,⟨⟨Z309,(R u32 Z1501 32),(R Z2699 u114 114),Z3897⟩,⟨Z628,Z1874,Z2990,Z3985⟩,⟨(R u18 (R Z900 u2 2) 18),Z2096,Z3424,Z4106⟩,⟨Z1215,Z2358,Z3690,Z1215⟩⟩,⟨⟨Z377,(R u127 (R u95 Z1594 95) 127),Z2762,Z3923⟩,⟨Z664,Z1962,(R (R Z3094 u44 44) u59 59),(R Z4017 u23 23)⟩,⟨Z967,(R u108 (R u98 Z2157 98) 108),Z3496,Z4135⟩,⟨Z1268,(R u63 Z2402 63),Z3773,Z1268⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
