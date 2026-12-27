import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2457762 : Store4 := (node (node (node (node (node (lf 155659) (lf 12953460909) (lf 14564368595) (lf 909407)) (node (lf 1187857) (lf 16711622809) (lf 68725718605909) (lf 10201096216)) (node (lf 972878684850667656) (lf 106115490054320) (lf 136905372803241) (lf 136351925076026)) (node (lf 1859747) (lf 14027432077) (lf 112434528969722038816768052) (lf 1859747))) (node (node (lf 13355901063) (lf 8855301943827363070096) (lf 3468384250458863616022) (lf 3260709)) (node (lf 10134659219) (lf 103916399648923) (lf 139103053652125) (lf 117658213859356)) (node (lf 120407194820755) (lf 56630687948871) (lf 68727060930605) (lf 15435874371)) (node (lf 15503515783) (lf 113813011087502) (lf 7986896983) (lf 15503515783))) (node (node (lf 13624270987) (lf 12685058227) (lf 66526426882073) (lf 3277139)) (node (lf 954862087250813074) (lf 68723839311901) (lf 106994141352965631956762658) (lf 126454441230366)) (node (lf 121508719730843) (lf 13490512009) (lf 4722875450107926020144) (lf 14362165334)) (node (lf 10994520700901422022666) (lf 16174948557) (lf 136905573990584) (lf 10994520700901422022666))) (node (node (lf 87420906365067) (lf 11946737814) (lf 51133398278219) (lf 105562780467216)) (node (lf 14429642899) (lf 9298023808194401697964) (lf 127558852821158) (lf 1335402)) (node (lf 18144022470681) (lf 120410416439435) (lf 16443662563) (lf 16912449637)) (node (lf 12684992653) (lf 118211795902611) (lf 16980549869) (lf 12684992653)))) (node (node (node (lf 1335431) (lf 11879653521) (lf 14832836821) (lf 8658067577)) (node (lf 114910844559503) (lf 106115288604825) (lf 14832853205) (lf 10201374744)) (node (lf 50029859676187) (lf 581699) (lf 1117024664621220008) (lf 117660629778496)) (node (lf 1482915) (lf 4058707078566841499718) (lf 134706483601589) (lf 1482915))) (node (node (lf 84122371432583) (lf 12148170899) (lf 119311441748167) (lf 3162419)) (node (lf 12013723795) (lf 12550824107) (lf 6376087583) (lf 131951865233436)) (node (lf 120409073868947) (lf 118210990497927) (lf 138554573168812) (lf 16912449603)) (node (lf 12416524455) (lf 62127843434569) (lf 66528440393785) (lf 12416524455))) (node (node (lf 7453250302387237781643) (lf 16443187381) (lf 16711885015) (lf 3285391)) (node (lf 47830836387863) (lf 103916399665309) (lf 860261) (lf 136350046027806)) (node (lf 990895282651873428) (lf 15638143177) (lf 132507057660081) (lf 138552827412566)) (node (lf 12550758539) (lf 14027399313) (lf 2072795) (lf 12550758539))) (node (node (lf 9731956871) (lf 35737953443865) (lf 423388398255423514) (lf 126453501706256)) (node (lf 14429642887) (lf 4362592315) (lf 1908841) (lf 16643981347)) (node (lf 35736342749209) (lf 1679437) (lf 134706483585203) (lf 136354877866086)) (node (lf 11879669903) (lf 133605361377491) (lf 16980484285) (lf 11879669903)))) (node (node (node (lf 89070240874630) (lf 16174686353) (lf 14832803989) (lf 8658034753)) (node (lf 936828446616682632) (lf 9150449853405299277976) (lf 121510733455517) (lf 133051108442136)) (node (lf 87421711769739) (lf 11953940565911115726914) (lf 495455339820105770) (lf 12885770304)) (node (lf 98967590600866) (lf 114912858300615) (lf 139104664330421) (lf 98967590600866))) (node (node (lf 1138699) (lf 16308920467) (lf 118761685926086) (lf 3350935)) (node (lf 14161436819) (lf 1548349) (lf 14832836817) (lf 10940039198)) (node (lf 8043618171440365453450) (lf 127008023044231) (lf 7584211047) (lf 13825294414)) (node (lf 11879653513) (lf 14027448525) (lf 4722911483303528431672) (lf 11879653513))) (node (node (lf 918820095555379338) (lf 12416606359) (lf 16711885013) (lf 3252619)) (node (lf 87421443301511) (lf 106115557138589) (lf 4353927054535982596166) (lf 12886237248)) (node (lf 1302559) (lf 50033081294923) (lf 132506990543024) (lf 133055537627226)) (node (lf 7315365933) (lf 1728595) (lf 1794235) (lf 7315365933))) (node (node (lf 10671480971) (lf 12953526453) (lf 14832853195) (lf 136349106503696)) (node (lf 3246879176145877778440) (lf 35737953509409) (lf 66527500755017) (lf 12482797626)) (node (lf 35736342732817) (lf 7315628109) (lf 133605898215603) (lf 16643981418)) (node (lf 11812552870) (lf 981902380739747986) (lf 1139544861982818492) (lf 11812552870)))) (node (node (node (lf 10134610055) (lf 106114751733905) (lf 48934106587159) (lf 3293453)) (node (lf 1204243) (lf 279256166205636634) (lf 16980353229) (lf 10940022812)) (node (lf 120407060603027) (lf 14228750536) (lf 68727060930667) (lf 138551351017536)) (node (lf 11342766215) (lf 114363102478534) (lf 8121147507) (lf 11342766215))) (node (node (lf 11476770955) (lf 7852171315) (lf 118211594469526) (lf 3342661)) (node (lf 117108525670547) (lf 68723570860085) (lf 1769680) (lf 113260301500446)) (node (lf 3394471143134332141588) (lf 1646665) (lf 7449927759) (lf 138552290541646)) (node (lf 15637749897) (lf 132505178595529) (lf 136905641107641) (lf 15637749897))) (node (node (lf 1171471) (lf 12349489318) (lf 14564270233) (lf 85771570872336)) (node (lf 118207768879239) (lf 139101174472861) (lf 128108608643239) (lf 14631067738)) (node (lf 10671571094) (lf 99740291179273090748661770) (lf 65428660183091) (lf 868453)) (node (lf 15906218155) (lf 50033618214931) (lf 576529479565672540) (lf 15906218155))) (node (node (lf 113810124955783) (lf 12953526425) (lf 14698569883) (lf 10200834072)) (node (lf 119309428007049) (lf 4722659250934043246624) (lf 132506789404841) (lf 126456320278586)) (node (lf 811043) (lf 15906480331) (lf 68727329415253) (lf 138554572243056)) (node (lf 1450033) (lf 1744981) (lf 1056831) (lf 1450033))))) (node (node (node (node (lf 9518817198302440800262) (lf 11879686289) (lf 14832804051) (lf 909375)) (node (lf 114908697059469) (lf 106115288703129) (lf 68725718605901) (lf 113259898847256)) (node (lf 972878684850651272) (lf 12953551032) (lf 136904835670185) (lf 138550948364346)) (node (lf 10773348927599370633250) (lf 15906611405) (lf 139104933028083) (lf 10773348927599370633250))) (node (node (lf 13356032135) (lf 1466419) (lf 4353854988144777773078) (lf 3309861)) (node (lf 10403094675) (lf 12685107379) (lf 9298154428528259072156) (lf 119857237147676)) (node (lf 102815008776331) (lf 118211393167559) (lf 139104396091597) (lf 868419)) (node (lf 15503515783) (lf 1712209) (lf 7986798679) (lf 15503515783))) (node (node (lf 11476885643) (lf 16443154611) (lf 14564384981) (lf 3244381)) (node (lf 954862087519248530) (lf 106115557187765) (lf 15436898466) (lf 10604068894)) (node (lf 121508719730837) (lf 14564335817) (lf 4722875450107657584688) (lf 131955757547606)) (node (lf 10994736873683535806474) (lf 14027432081) (lf 1121530463204868280) (lf 10994736873683535806474))) (node (node (lf 9731956875) (lf 1515577) (lf 423388948615282762) (lf 113259361976336)) (node (lf 10671546503) (lf 9298023808194401697948) (lf 1044962122311188646) (lf 16107462768)) (node (lf 18144022470673) (lf 113263389532298) (lf 16443662547) (lf 15435907174)) (node (lf 15906349229) (lf 133605361361107) (lf 16980549853) (lf 15906349229)))) (node (node (node (lf 1204363) (lf 16174686377) (lf 16443449557) (lf 8658067569)) (node (lf 114910844559501) (lf 136902151184553) (lf 14832853197) (lf 126454038577176)) (node (lf 50031738724379) (lf 614467) (lf 59930564976683) (lf 119859653066816)) (node (lf 1417385) (lf 4058707078566841499662) (lf 139104933028053) (lf 1417385))) (node (node (lf 110512261243017) (lf 16308936883) (lf 119311441748119) (lf 3277107)) (node (lf 14161207443) (lf 12550824091) (lf 6376054863) (lf 133051376877596)) (node (lf 8043492070650799079562) (lf 127008023109831) (lf 131957301805228) (lf 117661569302606)) (node (lf 11342766217) (lf 44535523123217) (lf 66528306077753) (lf 11342766217))) (node (node (lf 9887797121270329483274) (lf 12685058197) (lf 14564384921) (lf 3277173)) (node (lf 47830433718279) (lf 139100906021045) (lf 893029) (lf 138549069316126)) (node (lf 990895282651873420) (lf 14564270217) (lf 132506789224625) (lf 126458467762266)) (node (lf 837764100167843978) (lf 132505178546321) (lf 2072763) (lf 837764100167843978))) (node (node (lf 10671497359) (lf 66524816023593) (lf 121510733439179) (lf 9664544784)) (node (lf 7895918115861830975622) (lf 4362592287) (lf 66528037642343) (lf 16644333688)) (node (lf 35736342749201) (lf 5436448843) (lf 16309313747) (lf 138553901154406)) (node (lf 11879637135) (lf 120410953375891) (lf 16980353213) (lf 11879637135)))) (node (node (node (lf 9597689991) (lf 106114751766673) (lf 16443416725) (lf 8657969217)) (node (lf 936845489248256140) (lf 1531963) (lf 121510733389981) (lf 136349643374616)) (node (lf 102815008792731) (lf 1679561) (lf 495455339819909162) (lf 131954281152576)) (node (lf 1368103) (lf 114912858300559) (lf 1117027414004367540) (lf 1368103))) (node (node (lf 5033517067) (lf 8929061900174174208146) (lf 972895731106496662) (lf 3178821)) (node (lf 7748434236364146507923) (lf 35738222026805) (lf 14765719760) (lf 102265185058846)) (node (lf 8043618172539877081226) (lf 963883583378350214) (lf 7584211023) (lf 131955220676686)) (node (lf 15637815465) (lf 132505178595533) (lf 4722911483302723125304) (lf 15637815465))) (node (node (lf 918828891648401546) (lf 12416508055) (lf 14564368537) (lf 3187075)) (node (lf 10671562903) (lf 139101174472885) (lf 4353927054535982596134) (lf 1335363)) (node (lf 18144022454287) (lf 58829979639883) (lf 132506722107568) (lf 136354072559706)) (node (lf 7315234829) (lf 50033618231379) (lf 138554707230906) (lf 7315234829))) (node (node (lf 113810124955787) (lf 12416622745) (lf 14832853147) (lf 138548129792016)) (node (lf 119307280507029) (lf 4722659250934311747632) (lf 66527500754985) (lf 113262180548666)) (node (lf 35736342700049) (lf 7315496973) (lf 1099011914909499570) (lf 16912449642)) (node (lf 11812552846) (lf 1089988771796639890) (lf 1056887) (lf 11812552846)))) (node (node (node (lf 11208351879) (lf 132504104607913) (lf 52232775721031) (lf 3178789)) (node (lf 5570207763) (lf 279256166205571098) (lf 14832738461) (lf 102265050841116)) (node (lf 102814874558603) (lf 1630279) (lf 62129722712141) (lf 13825065027)) (node (lf 15503532199) (lf 936862535504150670) (lf 8121147495) (lf 15503532199))) (node (node (lf 13624254603) (lf 7852204085) (lf 1777753) (lf 3244363)) (node (lf 99516339658901) (lf 68723570860061) (lf 14765719760) (lf 117658348077086)) (node (lf 3394471143134332141580) (lf 14027399367) (lf 1974385) (lf 119861129461846)) (node (lf 1400875) (lf 114912858284177) (lf 136904835801273) (lf 1400875))) (node (node (lf 43431850270731) (lf 12349489302) (lf 16711884953) (lf 86871082516496)) (node (lf 14429659287) (lf 139100905971869) (lf 128108608413863) (lf 15435874339)) (node (lf 10671571086) (lf 120410416455883) (lf 531488535422451794) (lf 16107044965)) (node (lf 12685025453) (lf 102158438002440724053245970) (lf 576529479565672508) (lf 12685025453))) (node (node (lf 13892706439) (lf 16711688377) (lf 14698504347) (lf 10939990040)) (node (lf 828746454143238280) (lf 4722659249834531618848) (lf 136904835915977) (lf 12483117114)) (node (lf 1368227) (lf 13758980237) (lf 68727329415221) (lf 136355683172466)) (node (lf 62126769446957) (lf 6241820755) (lf 974959) (lf 62126769446957))))) (node (node (node (node (lf 1138823) (lf 16174686381) (lf 16443416787) (lf 778303)) (node (lf 97316511015049) (lf 136902151184565) (lf 68725718605853) (lf 117657945423896)) (node (lf 1269787) (lf 12953551024) (lf 1080992019110232232) (lf 12885450816)) (node (lf 1384611) (lf 14832738445) (lf 136905641320661) (lf 1384611))) (node (node (lf 7305658333200028598407) (lf 11289920812058490978322) (lf 4353854988144777674774) (lf 3326245)) (node (lf 14161191059) (lf 12685107371) (lf 6376087639) (lf 126454307012636)) (node (lf 120407194820747) (lf 127007486189767) (lf 139104396091565) (lf 16107044931)) (node (lf 3825606697) (lf 62127843434573) (lf 2039929) (lf 3825606697))) (node (node (lf 13624369291) (lf 12685090997) (lf 136903762043093) (lf 3318163)) (node (lf 954862087519273109) (lf 106115557187757) (lf 16242204834) (lf 131951999451166)) (node (lf 846763051944411276) (lf 15638077641) (lf 132507057856721) (lf 133055269191766)) (node (lf 12550774955) (lf 132505178579089) (lf 136904768684216) (lf 12550774955))) (node (node (lf 113809185431691) (lf 35737953542169) (lf 423388948615282714) (lf 117657408552976)) (node (lf 118208171532423) (lf 9298023808194401632412) (lf 127558852591782) (lf 16241279011)) (node (lf 35736342749213) (lf 119860459298954) (lf 16443662515) (lf 131956831289446)) (node (lf 8707709976289488486540) (lf 120410819158163) (lf 16980549821) (lf 8707709976289488486540)))) (node (node (node (lf 1335435) (lf 12953460881) (lf 14564368533) (lf 8658067521)) (node (lf 114910844559497) (lf 136902151184537) (lf 16980353243) (lf 10201415704)) (node (lf 50031738740763) (lf 680003) (lf 61030076604459) (lf 12885729344)) (node (lf 1482921) (lf 4058707078566841466894) (lf 139104933028021) (lf 1482921))) (node (node (lf 900812294115631238) (lf 12550824083) (lf 119311441649815) (lf 3326259)) (node (lf 12013756563) (lf 12550758555) (lf 6376054815) (lf 136349911810076)) (node (lf 8043618172539944263826) (lf 118211393151111) (lf 138554371571884) (lf 119860592590926)) (node (lf 15637749927) (lf 62127843434513) (lf 4722911483303528562776) (lf 15637749927))) (node (node (lf 86321394720907) (lf 16443220149) (lf 136903762043081) (lf 3309941)) (node (lf 87421443301523) (lf 103916399599773) (lf 958565) (lf 12483584058)) (node (lf 8117414155484147122316) (lf 15638012041) (lf 132506990739664) (lf 14630600794)) (node (lf 3288703019) (lf 16174948497) (lf 1990875) (lf 3288703019))) (node (node (lf 113810124972175) (lf 66524816023577) (lf 14832853203) (lf 131951059927056)) (node (lf 1253401) (lf 4228341791) (lf 62129454243913) (lf 16912769148)) (node (lf 18143888220177) (lf 6241755211) (lf 16309313715) (lf 16107044970)) (node (lf 11476983951) (lf 133605092909203) (lf 139104664527069) (lf 11476983951)))) (node (node (node (lf 11208302727) (lf 132504104607917) (lf 9003002018649834406036) (lf 3162371)) (node (lf 936845489248256136) (lf 33539064487979) (lf 16980353237) (lf 138548666662936)) (node (lf 120407194837147) (lf 1745097) (lf 495454789460115498) (lf 133053792796736)) (node (lf 1384615) (lf 114912858267791) (lf 1135041812513849524) (lf 1384615))) (node (node (lf 9597722763) (lf 1482805) (lf 118761685926038) (lf 3227973)) (node (lf 46731190542357) (lf 35738222026781) (lf 1802456) (lf 105563719991326)) (node (lf 1286173) (lf 1035941177416278150) (lf 7449960551) (lf 133054732320846)) (node (lf 12416524425) (lf 114912858316945) (lf 136905641238745) (lf 12416524425))) (node (node (lf 918828892453707914) (lf 12013854871) (lf 136903762026649) (lf 3219847)) (node (lf 118208171548823) (lf 106115557073053) (lf 4353927054535982366758) (lf 13825761358)) (node (lf 34636696870935) (lf 50033081278475) (lf 1990771) (lf 138553095848026)) (node (lf 11879686315) (lf 63228026200147) (lf 2072701) (lf 11879686315))) (node (node (lf 13892706443) (lf 16711622837) (lf 14698569931) (lf 85772107743256)) (node (lf 119309428007063) (lf 4722659250934311747616) (lf 136905372803303) (lf 117660227125306)) (node (lf 352291) (lf 14027432139) (lf 2007157) (lf 133057014022256)) (node (lf 11812520078) (lf 1089990970819895442) (lf 1056879) (lf 11812520078)))) (node (node (node (lf 13355835527) (lf 132503030800529) (lf 65426781003847) (lf 3195173)) (node (lf 5570224147) (lf 279255615845777434) (lf 16980353181) (lf 105563585773596)) (node (lf 120407060603019) (lf 47834058006599) (lf 68726792478765) (lf 14362001475)) (node (lf 1368199) (lf 114363102478478) (lf 8121147479) (lf 1368199))) (node (node (lf 10403045515) (lf 7852171285) (lf 48934106603545) (lf 3342667)) (node (lf 117108525703317) (lf 68723839311925) (lf 1859683) (lf 119857371365406)) (node (lf 103914386186389) (lf 14564270279) (lf 4722875450107926216784) (lf 14362124374)) (node (lf 58827831877675) (lf 16174948559) (lf 136905574121688) (lf 58827831877675))) (node (node (lf 43431850270727) (lf 101167016493206) (lf 9150562459341049888920) (lf 10939924496)) (node (lf 10671546515) (lf 139100905906333) (lf 127008828350631) (lf 15436374118)) (node (lf 10671538318) (lf 113813212455051) (lf 531488535422451762) (lf 16241279077)) (node (lf 11879686285) (lf 120410953392339) (lf 576529479565541436) (lf 11879686285))) (node (node (lf 13892837519) (lf 12416524441) (lf 990912328639266970) (lf 102264782405656)) (node (lf 972861642219094152) (lf 106115557171377) (lf 136904835915945) (lf 131953878499386)) (node (lf 1400995) (lf 14832771277) (lf 68727597867093) (lf 138554706460786)) (node (lf 62126769446953) (lf 7852433491) (lf 974943) (lf 62126769446953))))) (node (node (node (node (lf 1204359) (lf 12953460905) (lf 14295916693) (lf 576525630872207422)) (node (lf 114908697059465) (lf 136901614280857) (lf 12839492372788570325020) (lf 119856968712216)) (node (lf 32437673631771) (lf 12953518256) (lf 1117020816129196200) (lf 113262583201856)) (node (lf 1417379) (lf 1695823) (lf 136905641320629) (lf 1417379))) (node (node (lf 40134926082057) (lf 12550840499) (lf 4353854987594686316566) (lf 3244331)) (node (lf 10403111059) (lf 102816351084699) (lf 6376087631) (lf 10469851164)) (node (lf 120409073901723) (lf 127008023060679) (lf 132507057627309) (lf 16643981379)) (node (lf 11879653543) (lf 44535523155985) (lf 66528440393833) (lf 11879653543))) (node (node (lf 13624500363) (lf 12416622741) (lf 14564384969) (lf 3260771)) (node (lf 1237015) (lf 139101174472891) (lf 827491) (lf 133051511095326)) (node (lf 990878240020267148) (lf 14027399305) (lf 132507057856689) (lf 136353804124246)) (node (lf 11611234443) (lf 16174948553) (lf 2072819) (lf 11611234443))) (node (node (lf 87420906365063) (lf 66524816023605) (lf 423388948615217178) (lf 119856431841296)) (node (lf 14429708439) (lf 9298010295745849426076) (lf 127008761233574) (lf 16241680498)) (node (lf 18144022437905) (lf 119860593516682) (lf 134706483716275) (lf 133056342933606)) (node (lf 11879669927) (lf 133604958691475) (lf 16980484317) (lf 11879669927)))) (node (node (node (lf 1335443) (lf 16174817457) (lf 16443482325) (lf 8658034801)) (node (lf 792713258540826760) (lf 136901614182553) (lf 14832853149) (lf 131951596797976)) (node (lf 87421711769747) (lf 811075) (lf 495455339820105802) (lf 126456722931776)) (node (lf 1482925) (lf 4058707078016750108686) (lf 136905641074869) (lf 1482925))) (node (node (lf 900812294652502150) (lf 16308986035) (lf 118211661586583) (lf 3211577)) (node (lf 14161240211) (lf 846779546229620890) (lf 6375989279) (lf 138548935098396)) (node (lf 8043618172539944263818) (lf 127007486173319) (lf 7584211051) (lf 126457662455886)) (node (lf 12416589993) (lf 62127843418129) (lf 4722911483303528562744) (lf 12416589993))) (node (node (lf 112710479093899) (lf 12416606375) (lf 119311441666201) (lf 3342709)) (node (lf 10268893331) (lf 139100906021037) (lf 1892455) (lf 12885426211)) (node (lf 990895282651824268) (lf 1663051) (lf 132506990739632) (lf 131956025983066)) (node (lf 7315234859) (lf 8855378520966094717072) (lf 1990843) (lf 7315234859))) (node (node (lf 13892722831) (lf 11511308765289616048152) (lf 121510733439131) (lf 133050571571216)) (node (lf 3246879176145877778452) (lf 1581121) (lf 62129454243881) (lf 105565599039546)) (node (lf 35736342732825) (lf 7315529805) (lf 16309182643) (lf 16241279082)) (node (lf 96768433111182) (lf 1089990970954121427) (lf 139104664395965) (lf 96768433111182)))) (node (node (node (lf 13355786375) (lf 132503030833297) (lf 1761367) (lf 3350935)) (node (lf 936845489248239752) (lf 279256166205636650) (lf 14832803997) (lf 86871887822876)) (node (lf 102814874558611) (lf 1745101) (lf 1941613) (lf 136352327729216)) (node (lf 15503532199) (lf 113813078204559) (lf 1135043461982617780) (lf 15503532199))) (node (node (lf 10403029131) (lf 3825639475) (lf 118761685827734) (lf 3293509)) (node (lf 86321931657363) (lf 68723839311931) (lf 1802448) (lf 10603749406)) (node (lf 2213753419977885646860) (lf 1035945575462789254) (lf 7449960527) (lf 136353267253326)) (node (lf 15637881001) (lf 14027448521) (lf 136905641238713) (lf 15637881001))) (node (node (lf 918828892453732493) (lf 101167016493206) (lf 16711885001) (lf 83572547584016)) (node (lf 10268893319) (lf 139101174472877) (lf 4353927053985891008550) (lf 14362632278)) (node (lf 87421577519247) (lf 99739700883462732043010058) (lf 65428794531891) (lf 15435874405)) (node (lf 12684992683) (lf 63228026216531) (lf 68727329366109) (lf 12684992683))) (node (node (lf 10671480967) (lf 12953526441) (lf 120410684874907) (lf 86871619387416)) (node (lf 119309428007061) (lf 4722659250934311682080) (lf 132506789404873) (lf 119859250413626)) (node (lf 417827) (lf 14832738507) (lf 68727597867123) (lf 136355548954736)) (node (lf 11409866894) (lf 1089990970954113170) (lf 1056863) (lf 11409866894)))) (node (node (node (lf 11208417415) (lf 132504104607889) (lf 4353854988144777773126) (lf 3227941)) (node (lf 5570453523) (lf 103916399648939) (lf 139103053717661) (lf 113260167282716)) (node (lf 102815008776339) (lf 56630151028807) (lf 68727060930637) (lf 14630469699)) (node (lf 1892519) (lf 114363102445710) (lf 7986896999) (lf 1892519))) (node (node (lf 11476787339) (lf 12416622771) (lf 48934106505241) (lf 3162451)) (node (lf 117110136316053) (lf 68723839311917) (lf 63229100089443) (lf 10604027934)) (node (lf 121506572230805) (lf 15638012103) (lf 4722875450107926216752) (lf 126458199326806)) (node (lf 58827831861259) (lf 14027448465) (lf 136905574121656) (lf 58827831861259))) (node (node (lf 43432789811215) (lf 12349390998) (lf 1794139) (lf 102264245534736)) (node (lf 118208171532435) (lf 7084401006900703232156) (lf 127558852821190) (lf 868387)) (node (lf 87421510402190) (lf 120410282221707) (lf 531487984525656114) (lf 16643981413)) (node (lf 15906250925) (lf 133605092925651) (lf 576529479028670524) (lf 15906250925))) (node (node (lf 7600770206283894702214) (lf 16711622825) (lf 1810525) (lf 105563317338136)) (node (lf 972878684850667668) (lf 106115490054320) (lf 136905372803273) (lf 133053390143546)) (node (lf 1466531) (lf 15906513101) (lf 68727597867061) (lf 138555109113976)) (node (lf 62126769446929) (lf 7852433429) (lf 974911) (lf 62126769446929))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cba3c0c3e90861 0xc623c1c5310a66 0xcec1ce47858686 0x166c26847878742) (w 0x1e2e0ff82f88f13 0x1be23c6c26d05f1 0x181a3c7c74b021a 0x64c26947918a62)) (q (w 0x96a3cac2590f27 0x6b4284479784c6 0x1e6e00c839e8f33 0xe7c3cec3750f09) (w 0xc641ae80108f3f 0xc623d0c323065a 0x1aa21dac3b50776 0x98c2d843bb856a))) (q (q (w 0x135c0c982608f47 0x166c2ce873e8f4b 0x14bc29a87648f4f 0x1da42d187468f53) (w 0x1e7c1d047a78f4e 0x1eae1df839e8f3f 0x89430d86530c51 0x39c0af461b8306)) (q (w 0x1eb61ae83988c53 0x165a3d7c2b705e5 0xdfc2a745978492 0x5401747b18aa6) (w 0xcec1a184368f67 0x1ede27584d48f6b 0x18243dcc4eb0b65 0xadc17a47bb8b36)))) (q (q (q (w 0x1c2c24687188f7b 0x1f0627a854e8f7f 0x18d23e1c4010f39 0x190e18886430ca2) (w 0x13d43e2c19f09c1 0x1c5c389870f0f8f 0x1f2e17582f68f93 0x12e23e6c4590971)) (q (w 0x3540ae47cf877a 0x1f4e06a81588fa3 0x56a3eac0d302b1 0x1b5c00847d780fa) (w 0x1bb403880108fb3 0x35422780fc8fb7 0x1f7617482f6889f 0x12e23efc21b060d))) (q (q (w 0x129435e47e1878e 0x46408e80108fc7 0x1b6636c80108fcb 0x423f3c6ed0021) (w 0x1b3400847e98da2 0xc1c0ed82e68d9b 0x185c31c47eb8606 0xc623f6c6250622)) (q (w 0x126424a87ef876e 0xe623f8c4b50972 0x122c3f747f38656 0x1fd61d884b68fdf) (w 0x116422983190932 0x125418c47f78fe2 0x1f439647f98932 0x129c255873a8ff7))))) (q (q (q (q (w 0x129c3fb872a8ffb 0x2c09647ff894a 0xec418c412d825e 0x1d22400c707025f) (w 0x1caa401c6cb095a 0x1c22402c6b9095a 0x1aea403c6b5095a 0x201640284af0956)) (q (w 0x202609081250021 0x129c25586d70e76 0x1d242ce877e9017 0xba417686b4901b) (w 0x9e406980fa901f 0x204e10083049023 0x67c130481585ae 0x20660d68190902f))) (q (q (w 0x60c31786550c39 0x18be24483188c3b 0x64232ac07302b5 0x81c376881b8402) (w 0x1b5e36b8190903b 0x64240fc6330621 0xb5c18246ed8dda 0x1bd42ce87009043)) (q (w 0x1aec2ce86c89047 0x1b1429986b8904b 0x60c30b8624904f 0x72403a81f68c2f) (w 0x20a601e81f68c4b 0x562415c07102b5 0x20be08f882d819a 0x206240dc2071035)))) (q (q (q (w 0x5ec2e085c50b0e 0x20c61f584349033 0x982419c0730fd1 0x1b6241ac17b02fe) (w 0x20de0938123023e 0x48c41cc07102bd 0x20ce41987069077 0x20f6091811f0021)) (q (w 0x1c5241fc07d02bd 0x1c52420c7170b32 0xc02421c7090b42 0xf1c3fc4845841e) (w 0x212630486ca908f 0x212e30686090e2d 0x1fe418c83c10965 0x17042e2858b09fe))) (q (q (w 0x213e1eb8464909b 0x16f2428c6110e8d 0x184c38b48538b06 0x13d439f48558c1e) (w 0xf5c35e48578e86 0x13e427248598d8e 0x6cc0c8485b832e 0x76c2e085c5049a)) (q (w 0x217e10a830490bb 0x5fc12c486185ae 0x116c42e886382f6 0x217613c8303060e) (w 0x92c20881430185 0x219612082588287 0x12d40a1c0a10285 0x122433c1030202)))))) (q (q (q (q (q (w 0x21a61bb848b025a 0x218c0cf88651035 0x28c09e80c290c7 0x564206824b027b) (w 0xc0c069881110ce 0x1f8c35d481184f2 0x12b4254873a8fc7 0x14bc36147e38fc6)) (q (w 0x67c27248678d8a 0x21b60cf81f690d7 0xe7c1ce8337008e 0x14e435c486f80ea) (w 0xf5c3a548718d82 0x14dc36148738ece 0xad435748758d72 0xad43524877856e))) (q (q (w 0xad437f48798df2 0x7240fb487b8d56 0x1acc312801090fb 0x17442e788588c4b) (w 0x1c2c1eb871490b3 0x7c243fc5d10b9e 0xef4102855103b2 0x1b2425487529103)) (q (w 0x1b043db86c49107 0x1b2425787368f6f 0x1b242568746910b 0x222617582f8910f) (w 0x1b0436285310f6d 0x9be30e826e8f6f 0x1c2409084a50e15 0x4230ec80b1066)))) (q (q (q (w 0x4fc0614835906a 0x4209fc0a30822 0x12fc36146d58daa 0x166c3db488b8d8e) (w 0x7240f947b78d92 0x10d2447c075111b 0xd14283489187c2 0x1db2449c5510a9e)) (q (w 0x8ca44ac5350a62 0x1d1244bc2430aca 0x1a9244cc5a30b3e 0x226e37c86c1020e) (w 0x33c44ec22d04b5 0xd0c1a48552913f 0x228e2bb85b09143 0xbd2452c1d50441))) (q (q (w 0x11042d848a78582 0x22ae28c85109153 0x154c2a7837f0a59 0x22be1968024915b) (w 0x1762458c2c10bb9 0x91417348b38a32 0x39406f8010916b 0x22e615d85de916f)) (q (w 0x16ba30ac6530c29 0x15dc36448bb89d2 0x22fe0fc8550917b 0xb2460c19309ad) (w 0x22f436548c38696 0x231615d85dc917b 0x1772463c33b066d 0x14642ef48c98aee))))) (q (q (q (q (w 0x2336010839e9197 0x231e1d088c70739 0x7540e548cf86c2 0x234e0fb81f511a3) (w 0x235630285f70f79 0x145246bc1f905f1 0xb9c18048d9897e 0x236e0c5818d0436)) (q (w 0x4246ec3b90631 0x57246fc019014e 0xad417a48e180f2 0x164e205859291c7) (w 0x7ca472c20f0d89 0x7ca473c1d703b6 0x152429548e9834e 0x23b627b854c91d7))) (q (q (w 0x18cc31fc6530c7d 0x1fbe24487ee8ca7 0x12ca477c4b50972 0x7e40fa48f1877a) (w 0x23d627485b291e7 0x201a47bc34b012d 0x17dc3dc48f980fa 0xf9423e48fb8bfa)) (q (w 0xedc1d883190912 0xe6403c861d1066 0x12ac38388070742 0x187638484a50e16) (w 0x18741ca815b100d 0x23f638484ab0e0e 0x11f447e84010965 0x201c30e80231012)))) (q (q (q (w 0x1c24252870b0da2 0x23fe2a6871291fb 0x2ac480c8f902bd 0x1c1c23e88fd07e6) (w 0x187401188090956 0x1c2c2e686d1100e 0xe7230ec709094a 0x122c18c83b711f2)) (q (w 0x12ac383861d0912 0x187638484a50e16 0x23f603c801f02bd 0x23f400880dd1201) (w 0x1c2c30e836108f6 0x201c25584a50e0e 0xaba30ec6d10e12 0xfb412285d303da))) (q (q (w 0xd6c0d48291015e 0x38418c825b0872 0x112c2248443088e 0xe5c02084b30022) (w 0x110c18c48fd8726 0x240621c84350646 0xd841ad801107d6 0x57c35a84a90e16)) (q (w 0xd8438549038da2 0x38435a87e90952 0x20f42e9490581ce 0x130c25485730d6a) (w 0x110c2cb847b0e16 0x10e421a832b0892 0x240c0228011015e 0x241436888fd04b6))))))) (q (q (q (q (q (q (w 0xcf419a483d8c3a 0x241e21c843511fb 0x1c2c073880902b1 0x242625784a70d6a) (w 0x242e30e86d10e0e 0x243648183970871 0xd8400880ad07d6 0x2c4486490f8da2)) (q (w 0x114481490d815a 0x1ad448687e91066 0x20f4487870b0952 0x18744858387120a) (w 0x111c1918436907b 0x12cc1c884369207 0x240418c84010806 0x9242f8490f9206))) (q (q (w 0x96c0d48291048a 0x442258449121a 0xde41ae84b3107a 0x1b4448783b106ee) (w 0x20f630e890b120a 0x10043ce801b073d 0x187401184370872 0x57a482c83d003e)) (q (w 0x129c35a870b08ee 0x2414383490b895e 0x7c01184391216 0x20f630e883d0036) (w 0x2416011801b0742 0x1ad4385847902bd 0x241438384af094e 0x6c00f80230872)))) (q (q (q (w 0x14642a049058c3a 0x24462e886ee9217 0x241430e86d11211 0xe7403e87069213) (w 0x1c1c41e89010762 0x244e30e80e71212 0x244c057883302b9 0x18740738909120a)) (q (w 0x245619583a09227 0x18740738913107d 0x2002489c9090e0e 0x12ca48bc707076e) (w 0xc8c21483190916 0xf7448b839907ba 0xc8c18c49198e0e 0x247624583189237))) (q (q (w 0xe6401e832308fa 0x1224259491f873a 0x122c25b49218886 0x247c00880e11202) (w 0x122425a491f9242 0x246448f89170886 0x244c35a84a90e16 0x20f448289090e0e)) (q (w 0x1a7230ec61d0da2 0x13ac2d7483d8576 0x242622184b4920b 0x244e00f80230871) (w 0xe7248cc4090631 0xc8c1cc491f80fa 0x248e38389171243 0x20ce38380791065))))) (q (q (q (q (w 0x15d42bb85bd0e2d 0x1f0e3e18436924b 0x16cc47d84e911fd 0x15440d9850691f7) (w 0x102c25a48ff8a9a 0x11423d8364924f 0x4c405682609253 0x24ae022861d06b6)) (q (w 0x24a4495847b06cd 0x111c18c4929808a 0x76c16f492b8886 0x24be131825e925b) (w 0x201c498c32d0871 0x1b4423b81150fca 0xddc1ba84b68fcb 0x12bc383493386ca))) (q (q (w 0x24cc08a87e50d6a 0x49c35a47e5808a 0x1143838367095e 0x201c49887e886cf) (w 0x11423b81270252 0x47c3d0839e88ef 0xc5c1ba87090d6a 0x1c2c1b284a50952)) (q (w 0x1f94494836708ee 0x1ad21b3c0450da2 0xd9c257847782be 0x10dc1a588ae8fcb) (w 0xfac3d083190fd2 0xd6c1b086d107ba 0x1c1c1ad861d1202 0xef42a847a18fca)))) (q (q (q (w 0x22be22b83188fcb 0xd9c3d0815f100d 0x1c2c25484768f43 0x156a1b3c3670f42) (w 0x243413044778aee 0x1e425287090c3a 0x12a435a83871066 0x22fa3d0c70b06ce)) (q (w 0x11c43d048bf8a2e 0x236646c870e921b 0x2434259892b11f1 0xd9c1c987a106b6) (w 0x23e60c582908f43 0x129c38584750871 0x1e8438384ab0e12 0x228e4518718921b))) (q (q (w 0x17342e4892f0e2a 0x10d421d84490e2e 0x7400883eb1253 0x1b442fe85f7121a) (w 0x1c2c1b380410c3a 0x1c1c2558709094e 0x24ac21b43678f42 0x24bc2e488a28f43)) (q (w 0x1c5430e85fd0bee 0x10dc22487170876 0xe82451c43907d2 0x1e623e880900f2) (w 0xe8448b83e51065 0x1e41f2c7070732 0x1c2440384ab0e0e 0x228e1b386d11146)))))) (q (q (q (q (q (w 0xf84486c9170731 0x129438483a11066 0x1ad4253870706ce 0x10e4451870b0952) (w 0x228c38584a50e12 0x24ce20183189147 0xdf421c89358f6a 0xd9c38383991146)) (q (w 0x1c2c24587a0926f 0x24de4518937094e 0x1c1c38584891219 0x24dc38484ab094a) (w 0x1652451c3671146 0x24362de85c50492 0x249638a89250bb9 0x18742fe85f71251))) (q (q (w 0x24de244891c9253 0x11fc2fb85cd1249 0xaec451833f067a 0x122c18c85d10dde) (w 0x1efc247869d0912 0x23ea492c4b70e16 0x1c5c49785fd0bee 0x10ec49584490706)) (q (w 0x1fcc387861d0972 0x12dc253870706ce 0x23ee49284a50e12 0x984492c0ad02b1) (w 0x4402181f6925f 0x187445183950da2 0x24041f0815f11f6 0x228c1ca8917065a)))) (q (q (q (w 0x24e647d87070762 0x1b4419b800511a5 0xcbc40448d38c3a 0x1c2c0af812711a6) (w 0xe5449c8709094a 0x23ec19d86d10e0e 0x11e449448d39146 0x12ac38484a70e16)) (q (w 0x10a425a447991a6 0x1c2c384847908fa 0xd9c46984a70956 0xf7448043679146) (w 0x1c2c38389170762 0x1ad440384a9095e 0x5721b3c8fb06ce 0x12a438386b5072a))) (q (q (w 0xc64244870b094e 0x23ec19d836706fa 0x11ac49143679146 0xc641c383230862) (w 0x11ae245892b0912 0x12bc23cc0e70d69 0xd9c23587071147 0x20041ad839a88d7)) (q (w 0x10c422384431256 0x237c05387e90042 0x10c2400c7070da2 0xd6c49584b30722) (w 0x12bc383880108fa 0xd9c36888b70d6a 0x24ac25a480188d6 0x11ac23e835f116f))))) (q (q (q (q (w 0x10c41448d39002 0x200630e880111a6 0x11ac25988a3122d 0x20041ee83670856) (w 0x2006275853e88d7 0x16f42e081b70a09 0x234e0d985c49147 0x11ac38584a908f1)) (q (w 0x17dc2ef446b86ce 0x12dc1c9815a88f3 0x12ac383847108f6 0x201c38484a50e16) (w 0x146429e439388d6 0x138438984e911bf 0xe7419b83a3077a 0xf9441983150042))) (q (q (w 0x18042fb80ab07e6 0x1c1c40383670c3a 0x173426283930956 0x1c442e487190da2) (w 0x11ac38484a50e16 0x1e4010880887cb 0xcf425c407988fa 0x245c18c83990c3b)) (q (w 0xf9403c84890916 0x1294383870b0726 0x11ac38488070956 0x4ba03cc6d106ce) (w 0x1b41cd4367876e 0x1f41d04393877e 0x1b6425287d88737 0x11ae33d801087cb)))) (q (q (q (w 0x19ee18382450609 0x24c10c802f0121 0x185431946d180c2 0xc0a001c3110006) (w 0x100c25a46158482 0x42403c4350c67 0xf1c18c4185830a 0x23ee030815a9013)) (q (w 0x12d248bc22f04c1 0x1174491c4b906fa 0x1caa494c313062e 0x24e63fe872d094a) (w 0x57249dc4eb0a85 0x24fe0ad893d814e 0x250636a84ab0fb1 0x98c2fe85f70b65))) (q (q (w 0x1fb40c1494389d6 0xc1c0ed83028fdb 0x12dc1a184b4928b 0x1cec08586a0928f) (w 0x252e24285de9293 0xcf4199494d8a32 0x2546039815c929f 0x1f724a9c3e90869)) (q (w 0x6dc2e04955856a 0x8340f949578b7a 0x256e138881a92b3 0x256c4aec22904b5) (w 0xadc14c481b9036 0xf0c25b495b85da 0x25862cc860692bf 0xd461a883550005)))))))) (q (q (q (q (q (q (q (w 0xd561a2833b09c9 0x229a4b1c4490869 0x184417a48a78c1a 0x259e1c1852c92cb) (w 0x25a629785190a1d 0x5e00b8341005d 0x119a1a0c4f50aa5 0xf4c001496b821a)) (q (w 0x114c18c400387b2 0x13a42a9496d88b2 0x9b417c85b303f2 0x22be22888ae92df) (w 0x119a404c3c11011 0x259a4b8c3530212 0x25ce2a9854d03be 0x19d24bac3530a29))) (q (q (w 0xba4bbc65702c6 0x25e604b80930026 0x7da4bdc32b0871 0xf41ce48e991d2) (w 0x6d4016497d808a 0x25fe036839e836b 0x10924c0c0c70849 0x13e427049838882)) (q (w 0x13a426849858336 0x26261908424930f 0x1e2231cc6390621 0x1cc0af498b89d6) (w 0x263e2a285bc931b 0xa624c8c3210711 0x14f24c9c2bb0216 0x8421a49958746)))) (q (q (q (w 0x4344ad49978862 0xe7400e839892b7 0x266e14085c09333 0xc1a4cec0210741) (w 0x6dc183499f84c6 0x265c19a84309343 0x268e2ba85d8932f 0x26961cc8999066d)) (q (w 0x269e011802104bd 0x12ca4d4c4491145 0x43423249ab8892 0x26be20288a2935b) (w 0x12ca4d8c321083d 0x12ca4d9c38306fe 0x6bc12f49b5931e 0x26e6055825a936f))) (q (q (w 0x13f427081a90b89 0x26f60cd84e09377 0x18d418849bf89fa 0x138401183328c6b) (w 0xcbc27349c189be 0x137c3cc84e69387 0x2716086829a8f33 0x12ca4e3c4f50b79)) (q (w 0x9ec12f4995932a 0x272e0d685049393 0x261c2e249cd8b8a 0x18de31b8310939f) (w 0x13ac2cd860f0b59 0x274622489968b5b 0x181a4e9c05f0715 0x194c18849d58c1a))))) (q (q (q (q (w 0x194e4c385bc8623 0x119a4ebc32109a1 0x147c29e49d98216 0x2776221899693b7) (w 0x277e25b84090971 0x15324f0c32b0861 0x9b44b249e389ea 0x279e18d838c93cb)) (q (w 0x1eca4f4c27b0b81 0x60426147b38356 0x8ce0bf82328987 0x72a262c1810989) (w 0x5fc44b41cb82fa 0x23460be88d0912f 0xd620e1c1750385 0xc2c1ab43598616))) (q (q (w 0x1606266858086af 0xf6a112c1770449 0x5d40e043db861a 0x5e60bc84c08383) (w 0x186a260c2e90f5d 0xbf4431417782ee 0x1ebe007881a8c37 0x189240dc49b10d1)) (q (w 0xc2c1a846258d62 0xe186800286a3 0x60a3dbc7b70d81 0x18840c1461f8c3e) (w 0x60e31181828c43 0x18d230fc6510c3d 0x192432346238ca2 0x188632486208c6b)))) (q (q (q (w 0x18da30cc6450c31 0x18c431646378c8a 0x5ee0bd80108c5b 0x420c4c1890021) (w 0x5f400841818302 0x5fe0bf801082fb 0x420c3c1870021 0x1ac400846318da6)) (q (w 0x191e36e80108c8b 0x42324c6e70021 0x1a6400846518dc6 0x1ac637580108d33) (w 0x42369c6e10021 0x240c840118cba 0x3600681908013 0x5e2007c00f0321))) (q (q (w 0x23aa0bcc4c7061e 0x1834260419186fe 0x131e254896a8983 0x21ba32ec3851035) (w 0x129442746dd800a 0x14d41a989908dc3 0x62c28385528dc7 0x23fc373c52d03be)) (q (w 0x34004817e8dd7 0x213e29a86069037 0x1542431c35308c5 0x13cc3f648698706) (w 0xadc3ee44f389e2 0x23ae1a9846890df 0x23fa4b5c35b1349 0xd4c4b449918a46)))))) (q (q (q (q (q (w 0x27b629b860693d7 0xe644f7c04106c9 0x77c29649f1873e 0xbd24f9c54d0aa6) (w 0xaec4a549f584da 0x27de2c289c69297 0xfc24fcc48512e1 0xeb44e949fb8156)) (q (w 0x28412580c093a7 0x3060ac81470296 0x257a0a5c4bd13d5 0xb042ef49fd8936) (w 0x235c2a849ff890a 0x6ae0d5802c9403 0x280e11880dd04b5 0x252a502c4f512e5))) (q (q (w 0x88c3cb4a078a32 0x282622084228f2f 0x10e2505c3ed0871 0x11444fb4a0d8662) (w 0x283e085846493ef 0xe7a4ebc53513ad 0x28460208005066e 0x28564d28a1386ca)) (q (w 0x285e2bb84851161 0x156a50cc01b02f5 0xf5c4d84a1b8aea 0x2876033815c9363) (w 0x143a50fc5770b59 0x14642ed4a21897e 0x26860d989a09447 0xe2629b83530711)))) (q (q (q (w 0x1fb2462c4851189 0x259228fc5210a3e 0xc12290c26d056e 0x289610a8965858a) (w 0x2702513c263114d 0x114425a4a2989ea 0x28b613d85c49457 0x28be084848508c9)) (q (w 0x51a518c2790605 0x10e2079c15901e6 0x7421c4a338636 0xc4618883da946b) (w 0x10d2510c3531441 0x128418c4a3781aa 0x15dc2ec449f893e 0x28e616c83048943))) (q (q (w 0x10dc21880ab07e9 0xc9c27b84de9477 0x28fe10f8304947b 0x290619f833b0a99) (w 0x290e2a883450a9d 0xd8a522c0db086d 0x3a4506436386f2 0xdc41b6850e941b)) (q (w 0x291e2bb88b286e3 0x2926273833f09c1 0x10da525c26305e9 0x2b412d4a4d8662) (w 0x294640484b6949f 0xbca529c34913e5 0x15f428f826b03fa 0x147e2ef85dd0afe))))) (q (q (q (q (w 0xc0c08081430205 0xe961d289da8287 0x28ea2bfc90914a1 0x28ea484c3150676) (w 0x27ca4edc315064e 0x96252ac31309ee 0x2840614a57845e 0xe2a52cc1010206)) (q (w 0x185c3274a5b86a6 0x124c248831894bb 0x187c31381c28923 0x124e19f890c8387) (w 0x8ca52fc27b0601 0x2986130825f047e 0x279a531c0e30346 0x29960af843700b2))) (q (q (w 0xc62533c4ff0631 0x137a534c44d088a 0x3a45264a6b89f6 0x137c19e89c0949b) (w 0x29be207890c94db 0x1e12538c4f5138e 0x24323c2c40906fa 0x16fa539c31509fe)) (q (w 0x243253ac58d04ea 0x98253bc315068a 0x9d42e04a79845a 0x29f6126859494f7) (w 0x13f453fc27f0b89 0xdd41bb89aa9503 0x14140c685949507 0x26c62cf89b0950b)))) (q (q (q (w 0x29ea543c3a30aa1 0xd0c52a4a7b8b0e 0x2a2e16283009513 0x1412546c4ff13e5) (w 0xcac26f4a8f8366 0x2a4e1eb841e9523 0x2a561cc833d1349 0x170254bc4bf09a1)) (q (w 0x1e6c21b4a998b1e 0x162c451479b865a 0xc8c51d4a9b862a 0x3844bd4a9d862a) (w 0x2a861e88438953f 0x7ee0fd81fd0c2d 0xc0a0fec1f90a7d 0x19342c04aa384f6))) (q (q (w 0xddc48c46378c6e 0x246652e85808c9b 0x29761f680e10869 0x2372552c3790a99) (w 0xee454648dd8766 0xee44904a8d8632 0x1fcc4f7839e9243 0x1140ad49ef8656)) (q (w 0xde43734aa78742 0x2aa60f183048dcf 0x23fa552caa513e5 0xcfc4f946e78dce) (w 0xee418985cd13e2 0x24ce1bb89329557 0x157a556c31b0849 0xe5c23e4aaf8446))))))) (q (q (q (q (q (q (w 0xb2558c439072f 0x68c4e14ab3810a 0x2ad620083f49387 0xcac21b80ab13c1) (w 0x137c1a48798956f 0x13f414785c49573 0x29ae1928a6a9577 0x32455ec3d70845)) (q (w 0xcf44f84abf8b42 0x562561c3131583 0x16845494ac581ba 0x2b262aa8a72958f) (w 0x1702565c5ed0b79 0x16342f84acd8b1a 0x2b462078318959f 0x12e425b84570ff1))) (q (q (w 0x2b563fc84b495a7 0x118a56bc5e30969 0xe0c2a64ad987ae 0x278c54a4adb8632) (w 0x12dc1bb8add8706 0x1fe43fa4adf8892 0x137a3fac457115e 0xec44574ae189ea)) (q (w 0x2b962e6890c95c7 0x1652573c28b0b89 0x2bae2df8ae98816 0x1502576c24d0b7d) (w 0x572577c6030bf2 0x6cc2844af181a6 0x13a42a14af38692 0x7c055817a95eb)))) (q (q (q (w 0x2be6196843695ef 0x130257dc04302f9 0x14bc4854afd84da 0x2bfe03a839c9217) (w 0x2c0613382bd05e9 0xaf417a823b0bb9 0x126c24b83189607 0xacc13282f4960b)) (q (w 0x2c1e0b282f68567 0x7d2584c5c70989 0x8440f94b0b80d2 0x2c3e10281f2961b) (w 0xe72588c0750741 0x10041f84b13877a 0x2c5e04f8176962b 0x7da48ec4091239))) (q (q (w 0x294258cc1f511a2 0x72c0f84b1b862e 0x2c7e2e581ca963b 0x7d2590c523115d) (w 0x44c0ad4b238422 0x2c9e03e839e964b 0xd924fdc40113f5 0x251c22e4b2986ea)) (q (w 0x2cb60fc82fa9657 0xc0a597c3bf096d 0xc0a598c2d10506 0x6c400b4b3385a2) (w 0x7c200bc0910126 0x76c2a84b35832e 0x2ce61c188fe966f 0x14a55ec5a11579))))) (q (q (q (q (w 0x2cee0a3814903c2 0x1b2a59ec35308cd 0x29bc2de4b3f9156 0x243454288a294df) (w 0x2d060dd8514950b 0x10da5a1c1ff0a85 0x139a5a2c43115ee 0x640bf4b47898a)) (q (w 0x8144494b498152 0x10da5a6c18b1697 0x2a40bf4ab5956a 0x2ca6594839e969f) (w 0x12fc26b4b518736 0x7dc0218b1896a7 0x1f0e3e1839e96ab 0x2d5e19689310736))) (q (q (w 0x21ba1f5c3eb120d 0x67458c4b5983fe 0x2d760cf825e96b7 0x2d7e0be817b03ed) (w 0x2d5e03e80e516ad 0x2a9a5b0c1d90a9d 0x5c44aa4aa780e6 0x2d8e06f815892ab)) (q (w 0x2d9634280df08d5 0x135a5b3c32b09cd 0x4940ad4b698636 0x2db6193831896d7) (w 0x48423d899d0fb1 0x26760ad815d024a 0x134a5b7c3231509 0x1f0c4bd4b7189d2)))) (q (q (q (w 0x1e7a3e1c32b122a 0x134a4bdc4010852 0xcfc21b4b73897e 0x17bc53e4b758692) (w 0x10d400e88fc8bdf 0x742734b778872 0x2c421a4b798036 0xf84204843496f7)) (q (w 0x38c06e87d896fb 0x2d3a5c0c15f16ff 0x97c12c8b8381c6 0x27cc19f839e970b) (w 0x13d42704b878772 0x2e2e1dc83369713 0x2e3625c849706cd 0x25b41b3849b096d))) (q (q (w 0x249412d4b8f88a6 0x7c0ae492581ba 0x2e4e25f85109723 0xf923fac7f50fe1) (w 0x2e563f180e301ba 0x12da5cbc3650741 0xd925ccc4b515c6 0xcfc19b4b9b86ee)) (q (w 0x2e7e0f2800c973b 0xcda00bc0170725 0x4440ad4393867a 0x2e8e2b985d29743) (w 0x2a9c021886d066d 0x2d42553c15b000a 0x29c55386d90042 0x1f8c3fd815d02b6)))))) (q (q (q (q (q (w 0x24e41db84a50ffa 0x25f401086d8974b 0x56c0538ba5073e 0x1ff425287fb02ba) (w 0x7da3fdc9390fc6 0x17dc3c64ba5855a 0x12fc2ae478d8c0a 0x2ea627f854c974f)) (q (w 0x14cc30983ad1685 0x2eae22488049687 0x150a5d6c3210719 0x44c0ac4baf875a) (w 0x2ece0d785be9763 0xe3a5dac6130ef1 0x21743804bb78642 0x1c525dcc67d0dde))) (q (q (w 0x19225ddc66f041a 0x225dec00d0012 0x206a5dfc2070402 0x72a5e0c2070402) (w 0x7c25e1c1f103ae 0x5ec006800902fa 0x1b325e2c00d0012 0x5725e3c00d0012)) (q (w 0x2f2e0688bc980ee 0x119a5e6c1211059 0x3c5e24bcf8c0a 0x7c401e8a18978b) (w 0x3c5e34a1983e6 0x2f4e20183f497a3 0x34322446f88de 0x24143604bd58012)))) (q (q (q (w 0x2f5e2ff85f916f2 0x1ae45ecc3ad1215 0x93c0fb8bd70c4a 0x814157865b0d8a) (w 0x17e45ea81d50406 0x131436181f904c6 0x1b1c2e586cb0aee 0xaba312c6b30b9e)) (q (w 0x1894007822d03aa 0x3c5ea46258d66 0x2536160894c97ab 0x19140ce8bd703ed) (w 0x15dc4a686970236 0x1b0c26286c70d7a 0x172c2e785d10d96 0x253434b4bd78bf2))) (q (q (w 0x1b2c36186bd022e 0x1b142e585d117ae 0x7540ed82050c4a 0x1b2435982630bf2) (w 0x222c269462597aa 0x17fc5edc5cf17af 0x1b242758bdd8c06 0x7c40cf86c10326)) (q (w 0x176a5efcbd5038a 0x1b1c34b88bd0582 0xabc2e78a19022e 0x1b14449851703c6) (w 0x93c2e586cb17be 0x17e431281f1033e 0x1ad43598bd5038a 0x9f41408273101e))))) (q (q (q (q (w 0x3c3f4462584f2 0x7140e4800917bf 0x17fc2fc890497c3 0x240068bde920b) (w 0x2f8e1028a1897bf 0x203c5f2c5cb0ddd 0x2f9e13c862505d6 0x2fa60ce80d704c1)) (q (w 0x46c34e84850bb1 0x17e41558be90fd2 0x1c542bb85d10e16 0x2fae38885190b9e) (w 0x1fa25ecc5f917b1 0x2f64383807b00ea 0x7dc0fc82030cc2 0x2fac157824f03e2))) (q (q (w 0x2f7c5f082810e2e 0x2f9c38c827304fa 0x9e440786ef0e22 0xaba5f5c62505d6) (w 0x8145f181f1049e 0x1bbc5f08beb0e26 0x18941758bdf101e 0x2fae13c827304fa)) (q (w 0x176438985171695 0x67c2bb8485148e 0x1c4438a870b0d3a 0x173c2e8811704c2) (w 0x2fac067822d055e 0x2f8414087170bf2 0x9f45ef880f0dde 0x9e45f3871904e6)))) (q (q (q (w 0x1c4a2ecc62505d6 0x15dc3878893120a 0x173c0f88715033e 0x17640ed81e30e2e) (w 0x2f845ef8be70e32 0x9f431282eb0dde 0x98c40782730502 0x1dc3f445d984f2)) (q (w 0x2d2e5ec87128c4b 0x25d25f3c3530e15 0x15dc5d34beb897e 0x17fc11182310e2a) (w 0x9e414087170e1e 0x2fb62ec80d304c2 0x57c312c0710c49 0x2fb4312815c97df))) (q (q (w 0x2fb613c85d901a6 0x5640ae80af0c49 0x34c127857317e3 0x15dc38a85750bb2) (w 0x173c3774bf384f2 0x2fb42618bf297eb 0x17fc19084d697e7 0x17fc2ad4bf78c06)) (q (w 0x23f647e8a3697f3 0x2fe41e884391226 0x1c3c25f8bf70e12 0x10e2489c3870326) (w 0xb407e48fd91fa 0x28c2cb83150816 0x2fc4312806b0ae6 0x1c540ce815902ba))))))))) (q (q (q (q (q (q (q (q (w 0x34c2d281a91226 0x2fcc5f6824f0bb2 0x244e2ea82790986 0x1c1c5f6c07d02b9) (w 0x9e42ec80d31226 0x244c14087169227 0x48c3f4491384f2 0x67c4894bf3823e)) (q (w 0x98411884c49227 0xcca5fcc62509ce 0x24bc3124bfb9492 0x34c13c85d91226) (w 0x244e2ec8af10bb2 0x1c225fec1590bb1 0x1c425ffc70f0642 0x7c2489c2791226))) (q (q (w 0x139a600c1af0352 0x2d545f74c038636 0x2fec5fc4bef8c4a 0xd4c1c74c058e1e) (w 0x1762603c6050c06 0xc846034c0982ba 0x2fc447e8709180f 0x302402c807d0e0e)) (q (w 0x1c440cf819d0e1e 0x23f613c85d901a6 0x1c2c47e892f17dd 0x176406985cb0b92) (w 0x23f613c89130e32 0x2412489c40307e1 0x14945a64bef8aee 0x302e03b815e9813)))) (q (q (q (w 0x2ff62ec80d317f9 0x30360d781a903dd 0x1762607c19d03ed 0x2edc37a4c1195e2) (w 0x180c0cf86f916ee 0x1bcc02c80d30c0a 0x23f417485d900fa 0x1bdc37d835304c2)) (q (w 0x2b409080af0de6 0x3044069807d023e 0x176447e82e917fa 0x304403b8071030e) (w 0x28345bb4bb78bb2 0x304e03b88349823 0x2f1c0918bcb1069 0x23f41748bb7001e))) (q (q (w 0x34c13e827317fa 0x7b413045d98bb2 0x2ede1f4813091fb 0xa425fec0e702b9) (w 0x67c5bb4c158892 0x2bc1308bfd00fa 0x2dde0738835015a 0x39c5bb803d02b9)) (q (w 0x305e302846496ef 0x154a60ccb750a0d 0xeb41c64c1b9012 0x39c5bb8158983b) (w 0x67411f826096ef 0x2f1a60fc5d90522 0x1dc58c4bc785aa 0x2ddc002819d1843))))) (q (q (q (q (w 0x308e0eb830496ef 0x53a612c10f16c5 0x309e24d84b70702 0x2d8a614c3ed120d) (w 0x1c40084b63823e 0x302a615c07700d6 0x39c41a4c2d81ca 0x30c60ce8260985f)) (q (w 0x20ec0738c1302b9 0x2ddc609cb6301ce 0x30d660a84349867 0x39c03080671069) (w 0x30de154826080cf 0x10dc20085cf07e9 0x57400e8c398872 0x2ddc2e88b6301ca))) (q (q (w 0x12d449184a29877 0x30fe0738158987b 0x150a620c485182d 0x128a621c6030bf2) (w 0xb0c1814c458812 0x3002624cbd5188f 0xc542514c4b854a 0x31364a384a38626)) (q (w 0x176a627c28b060d 0x1b0a628c5190bf2 0x10ec25a4c538a32 0x7d262bc47f18ab) (w 0x316e5bc8c598342 0x31762e784c509c1 0x317e1e183c90631 0x318600c801f03e9)))) (q (q (q (w 0x318e105820517a9 0x16fc2e083491395 0x102c18a89cc98cb 0x9624e6cc650b2a) (w 0xa044124c6783ce 0xb3c46586ca98d3 0xfc0e54c6b8562 0x6a40c58c0103ea)) (q (w 0x202452a4c6d835e 0xdd418c4a55862a 0x31c6253896098df 0x1572639c8090965) (w 0x10c435d455d9116 0x31de2808a7e98eb 0x17c263cc58d0b79 0x9144dac7f9136a))) (q (q (w 0x31e42e084ff0b1a 0x31e663b8bd50b1a 0x31ee22887f914a1 0x31ea63ec9d70d71) (w 0x153263dcc7909fe 0x31ec63c87851642 0x154c2f08bb298ff 0x162c4044bb38a9a)) (q (w 0x2ece5d981af0b7e 0x2f545d98b210a9d 0x16fa5d9cc7b18f2 0x2c842c685f1048a) (w 0x31e463d8c7f1766 0xf2e1e583189643 0xac42f485df0d95 0x1ec5a74bb38a2e)))))) (q (q (q (q (q (w 0x7d412c825f00ea 0x232c3f286c498f3 0xaec1a986b91766 0x9ec18085f9090a) (w 0x42c3028467101e 0x103c61e4bb3890a 0x314c29e4c7b896a 0xe8c274860b0a62)) (q (w 0x320637186c298ff 0x1b2c1de8c7f0d89 0x31fe36083670b16 0x1342640c4a71901) (w 0x1c19a44d18b3e 0x1014641c3f51476 0x320435d4c8593a2 0xd1422f83a3190a))) (q (q (w 0x31fc35c86c10b6a 0x237e30588de98ff 0x6dc642c3490a11 0x1bc1ce4c878b76) (w 0x63c1724c89877e 0x182c51142e385c6 0xcdc1bb89f085cb 0xb742f84c8b934a)) (q (w 0x9ec12c42dd893e 0x323e2ec80fe991b 0x324638084410cf9 0x1d02649c3450a11) (w 0x1f43958bcf06a6 0x7ba5e7cb770e76 0xf3a64ac30704a6 0x10c64a820f041a)))) (q (q (q (w 0x56c5bf8aa7192f 0x125c4a48bcf02ba 0x2ddc23f83190912 0x2a9c5af49498526) (w 0x5042398130979f 0x3740718bcf192e 0x248c25c815d02b6 0x1ac20a0c43b096a)) (q (w 0x224a5e7c46b0882 0x98445a819f03c6 0x37456280ad021e 0xc1c13d85eb179e) (w 0x1f403583cf041e 0x12e40a0807700e2 0x50621d84b51246 0x57406e80e3179d))) (q (q (w 0x9ec1e7807d154e 0xc14181820f041a 0xa4c5bb89490282 0x10ec25a89230972) (w 0x2f540c988648283 0x83c0ed861b0f6e 0x32523dbc303060e 0x75c0f84865838e)) (q (w 0x804182843504a6 0xc6c3db827117aa 0x1b2422086bb0862 0xc64207840313d2) (w 0x248c17681410cee 0x1b1a0a0c43b096a 0x1b2c251878117de 0x110416a82d70d76))))) (q (q (q (q (w 0x9ec13886c917aa 0x10ec183830504c6 0x11b463a47b78d82 0xb4c36484a30882) (w 0x9c418185c505a2 0x1b143db820117aa 0x1ede435843b0cee 0x128c23981eb02b5)) (q (w 0x90416882d304b2 0x2f3a239c2710606 0x2efc00686d7001e 0xc0c18381db08e6) (w 0x38c0ce8024916b 0x2084626402580ee 0x3c08781210402 0x8044324821958a))) (q (q (w 0x2196038800d02ba 0x20844328bcf0fb1 0x28b445a8271004a 0xcec1a387b716ee) (w 0x12d40a083c7068a 0xbb4149843b0972 0x50613b8306804b 0x9601287b7840e)) (q (w 0x140c45ac9230631 0x1c5c2e08a7f0b0a 0x39c11987090882 0x10ec12f825901ba) (w 0x110438b4503831a 0x140c619827f0e12 0x3744974503832a 0x1fa40e381f6925f)))) (q (q (q (w 0x24bc312815d01c6 0x1645d687069293 0x94c387815d17da 0x12e41d18949033e) (w 0x110438b827517be 0x180c21d8c330e12 0xd1456849498c0a 0x2a9e25c8923096a)) (q (w 0x2b460738bf10869 0x2f3e2e08aa70b89 0x2b4438484410e2e 0x203c33f85031292) (w 0xba4149843b004a 0x15a40588232804b 0x152c0f945038486 0xf3a2b4c3450a0a))) (q (q (w 0x12cc4a4c315062e 0x2fc61cd870695a3 0x171c3888b730e29 0x2dce17486030bfe) (w 0x31d6090812502f5 0x96264ac3530ee5 0x2bc21a4c978486 0x326e07086449933)) (q (w 0x3276245835f08f9 0x327e218833f132d 0x328610082d70601 0x8ca651c03f03e1) (w 0x329612f82590152 0x224a653c3a30965 0x75c0f181f1033e 0xd1c0164ca98316))))))) (q (q (q (q (q (q (w 0x50c103820d1957 0x28c3124cad860e 0x34c0ae8c8f02b2 0x12e465684b4995f) (w 0x32b62ec8bcb195e 0x32b2657c3470971 0x32b601282e90876 0x40c06b8caf0059)) (q (w 0x8345ea824b191e 0xc0c18382070402 0x1ad4012843b0bb2 0x9665682e905da) (w 0x323e16a82d117a9 0x1f82651cca303e9 0x2f52656c31312da 0x2af2657c28b050a))) (q (q (w 0x10ec2dd825b018e 0x329415182589963 0x6cc0d681f49967 0x2e742b4839e996b) (w 0x2e1e1898b86996f 0x32e618983650f0d 0x32ee30981ff0a81 0x32f6218833f0b89)) (q (w 0x223244ec0dd1139 0x65c5e24cbf80e2 0xc845a94cc18986 0x180c2ff84d69987) (w 0x331e30288ea998b 0x3326091811f02f5 0x17fc5a94ccb82be 0x193456e4ccd8c06)))) (q (q (q (w 0x333e49584b895bb 0x334615d81070531 0x6423fdc4170ff5 0x10ac4fd419183be) (w 0x17be20785ee93f7 0x2dfa237c0af08dd 0x18344374b7f81ce 0x242e305890a90df)) (q (w 0x2ea240dc00f1035 0x18244644cd38772 0x232e30588ca9193 0x287255ec4a51579) (w 0x3a46184cd581a2 0x25c6253897099af 0x28ba371c4a70dc5 0x129c4fc4a2f8952))) (q (q (w 0xe9629983a493f3 0x26c2484c3431211 0xd0c56149b1894e 0x2c063048b009587) (w 0x2e02159c2e90565 0x14cc5d74b818c52 0x32f62268cbc975f 0x298a188c30d0621)) (q (w 0x133431b4a63800e 0x2d663098b588c6f 0x1b42608c0191821 0x18244b046d1800a) (w 0x25ae189896a99b3 0x274a50bc609142d 0x18342ee49d3895e 0x3376252846899b7))))) (q (q (q (q (w 0x2c0a66fc4a508c5 0x12a455f4b038c1a 0x33861748606957f 0x2532264c4c909e5) (w 0x14dc63844f38c26 0x31c629a8b52929b 0x2802671c4ab083d 0x18444b74a018c22)) (q (w 0xe9630583a492df 0x2a72563c4a5158d 0x174461c4ce5889a 0x291e3078a469873) (w 0x25d2572c5c915c9 0x129c4f649758a6e 0x274e29989d299cf 0x2d42549c4a51525))) (q (q (w 0x18346704b5180fa 0x31c62cf8c7099c3 0x32da252c4a515b1 0x7642954ad991d2) (w 0x28d600c8a34996f 0x336a674c19d14c1 0x14c44c54cdb8582 0x33ae26284de9317)) (q (w 0x2f12676c4851191 0x9dc677c55103c6 0xe8c18383050cf6 0x9c4169830099e3) (w 0x328c0ec81ca99e7 0x2e741cc4cf583e2 0x9dc1388bc499ef 0x33ee45789e899f3)))) (q (q (q (w 0x2dca67ec3130a59 0xba40cf870f0326 0x154467a855309d2 0x2dce67882930746) (w 0x7cc67fc04302b5 0x9d412d4d0180e2 0x2f7c18982290a0e 0x22bc25c4d038a5a)) (q (w 0x6540cf85071a0b 0x342615d88c89a0f 0x149c68383490971 0x34043f480dd1a06) (w 0x33d40cf8195033a 0x203c1d185530aa2 0x33c41748b730526 0x33c606e895c96e7))) (q (q (w 0x2dc2680cac70e15 0x153c38786030bfe 0x7d40c98711097e 0x2bc0af4d038e1e) (w 0xa442a785b70ae6 0x37450182310bb2 0x341c68187149a0f 0x72c261818f03b2)) (q (w 0x7d40f9819f032a 0x203c005829305d2 0x180c5d6870e9a07 0x1c1c02c8b730c0a) (w 0xba44078d0300fa 0x8c42628a4896e7 0x67c5fc82610666 0x105c681807d16e6)))))) (q (q (q (q (q (w 0x203c06e800705d2 0x2fe6619870896e7 0x2dce40782e916e6 0xc844c0815f101d) (w 0x1c3c01286050bfe 0x10c3148709033e 0x7cc0fa819d0fd2 0xba44078b730c4a)) (q (w 0x247c5c5839a9a07 0xe6c68187068737 0x1fa402180470c52 0x7d40f9819f033a) (w 0xba44078b730c4a 0x18142ff842496e7 0x340e129815c9717 0xc1a683c67b16e5))) (q (q (w 0x67c2838d0b84f6 0x78c0f8854f1486 0x2dcc6838bc503ae 0x1ce4190876a9a0f) (w 0x2dcc68383049a1b 0x139a5b9cb730282 0x2aa44494d07872a 0x344619a84369a1f)) (q (w 0x344e0cf81951125 0x141a68ac01904bd 0x2a43224cfd99fa 0x328c12f82591a2a) (w 0x2ecc35e4d1783ea 0x1a5c36585cd0d86 0x6546328c8f0b06 0x9ec1808d17033e)))) (q (q (q (w 0x2ece5b982ed101e 0x30cc3878bad0e11 0x19840cf83ad175b 0x1f403581f10e0e) (w 0xb8447381d700b2 0x160c1268d0b0e26 0xba414986050c06 0x3a170cbb316e6)) (q (w 0x18940eb827504fe 0x7d40f88ca3170a 0x17343854c8f833e 0x5741298c649a2f) (w 0x43c5624d1983ea 0xb8c68c86251a37 0xba41498c8f0b8e 0xb861708bb316e6))) (q (q (w 0xb82647c19f18c9 0x71c5ef42e19a16 0x67464787e90b0e 0x18940fa81f3032a) (w 0xb8452f8d031406 0x340e1748b731766 0x198460ec3211839 0x16403e806b0e0e)) (q (w 0x67c3878d031a33 0x1c2438986050c06 0x2ecc1708a5f1866 0x982681c2e916e6) (w 0x189468ec0dd0462 0x3462690c1f51a3f 0x348268cc6050c06 0xb8452f8bb31a06))))) (q (q (q (q (w 0x71c0c342e185d2 0x2ece115823117be 0x180c130819f1759 0x189406e80590c0a) (w 0x1c1c0358661075a 0x340e174880f00fa 0x203a690c8ab0e31 0x131460282e91a32)) (q (w 0x2b45624c058e12 0x18945b987131a06 0x1c42681c80f05d2 0x31d438583d7198e) (w 0x674407815f020a 0x17fc190898105d2 0xb8438a80250c0a 0x340c0fa819f0e1e))) (q (q (w 0x203c1748bf905d2 0x346665c833685c3 0x5744074d2396a2 0x1fa402388c69a4b) (w 0x1c1c69280dd01ce 0x7cc40782e905c2 0x340c0fa819d033e 0x323c12f42e19a16)) (q (w 0x39c4c487089a07 0x10c0bf4d25818e 0x18940fa81f3033a 0x1ee43874d27815a) (w 0x98412d819f04c6 0x1c5c01285ff0bf2 0xb845b987131a4e 0x2862693c2e9101e)))) (q (q (q (w 0x38c06e87e90086 0x349e174880f1a4e 0x2e2c18d832117e1 0x7cc0cf80470e1e) (w 0x1c2431287e903ea 0x31c07180e701ba 0x2fc6174880f004a 0x34a64078d2702be)) (q (w 0xa440db89e710d5 0x97c13085d9047e 0xeb402c86050c06 0x1c1c694806b0cc2) (w 0x203c6938bf1107e 0xb845b982e90e26 0x18143018bac93cf 0xba441f8707075a))) (q (q (w 0x67c4f34bad901e 0x1640358661175a 0x1c4c6938bf11a52 0x279e5b982e9101e) (w 0x2eb62708a490a11 0x1dc43588f50d91 0x1314118817d003a 0x9841318277175a)) (q (w 0xbb42ff85f904be 0x279c1708b73004a 0x2fc60fa8ca303e2 0x349e274831b10d5) (w 0x131436185c7167d 0x9dc3628bad097a 0x2d3c0be825901ba 0x328c0dd8bf10032)))))))) (q (q (q (q (q (q (q (w 0xbb430181f503e2 0x2cfe4f382e116e6 0x97c5a4cb4904b1 0x1b025f8cca303ea) (w 0x34a636286c90f72 0xbb42ff85f900ee 0x34ae1708b73004a 0x1ac432887b90c8d)) (q (w 0x942ff85f91a56 0x34ae13182e116e6 0x1b042b985751209 0x37405586c50d92) (w 0x98c695823104c2 0xb845b982ed17e2 0x2cfc2618ca303ea 0x17fc2fc8d2897e3))) (q (q (w 0xb845b9802505da 0x17e43dc4d2984c6 0x98c3dcc0250bfe 0x34ac49786469a57) (w 0x1d1c60e86709a57 0x180c69587370ed2 0x30cc02c82e10c0a 0x30744978650983b)) (q (w 0x34a4035807700fa 0x7d46518b3f16e6 0x329412082fe967f 0xa4c5f88b3f04b2) (w 0x1dc32842ff93ce 0x18142ff8988967f 0xb843dc86c897e3 0x67c3608b730d8a)))) (q (q (q (w 0x279c4cf82ed05fe 0x267e678800e8f73 0x30763b584eb0efd 0x279a694c0711741) (w 0xf40bd4d2b860e 0x3112696c15902ba 0xf3c25b84b90bd6 0x2fb418288211252)) (q (w 0x34b40ac810f0242 0x6742ec82711866 0x2dcc17089e7032a 0x34ac129815d00d6) (w 0xcda170c7b905fe 0x10c1d087870c52 0xf3c25942ff808e 0x17ae18a83170806))) (q (q (w 0x310a3dcc4851195 0x2e12410c2e103f2 0x57402280e302f6 0x6740bd49e782b6) (w 0x94c0fb4b73970a 0x203c0718c1e9887 0x3740718b5e983f 0x34ae03e815d188b)) (q (w 0x57449f80e30021 0x30ac0f5892e9a5b 0x24bc36a4d2d9a5a 0x34be03b807d03d6) (w 0x57449f80e30da9 0x1fa249fcd2f1a56 0xeb449f4d2b96b6 0x1fa249fc2e11a5a))))) (q (q (q (q (w 0x1ac0ae80dd01c6 0xb84174893f041a 0xbc1a584b8927f 0xeb433082090122) (w 0xdc069891f0e0e 0xe8c0ad815d008a 0xb841748071000a 0x1414576845c9a5b)) (q (w 0x81c13884730606 0x10c43688650812 0x12dc5bb815b01a6 0x14ec149815d0972) (w 0x34b410380710746 0x95a239c2e1127e 0xf5c66e493f84e2 0x34b6035815c96ef))) (q (q (w 0xe741b08b5b0c89 0x1ec03a864496b7 0x9c430d83029a5f 0x81c1008bd51a63) (w 0x233603d88cc9a67 0x96230ec61d066d 0x7ac03a8d35969e 0x9c4466861d073e)) (q (w 0x34cc103820117aa 0x187617682e1101e 0xe7c18d888b1989 0x96c0c981eb0456) (w 0x34cc360861d04be 0x2f5413883a3082e 0xeb435c82070402 0xb84407820d0cb6)))) (q (q (q (w 0x243a30ec2ed08e6 0x674322839d06ba 0x9c412f87af03d6 0x1ebe103820117aa) (w 0x125420782551745 0x130c18c81f70966 0x10bc191832b085a 0xe745ad835d008e)) (q (w 0x23346978645073e 0x187435d87af01c2 0x83432d83ad0d72 0xa4c1d18473101e) (w 0x962239c2e105da 0x90c12d461d8452 0x8ac26247af8b7e 0x67c270890f84b2))) (q (q (w 0x81c1008bd504e2 0x2d6e40782ed05c2 0x1b2c57782ed18a5 0x1b0427586c914ea) (w 0x2f5423981f916b6 0xbb417082070402 0x17e42a184e9101e 0xb8423981f90c06)) (q (w 0x2d6e169830295df 0x2e8e3b384eb0ef5 0x34662c00f16bd 0x34ce1008207177e) (w 0x191a410c4731041 0x8045df800d001e 0x38c12b4d37840e 0x9c469b4d39833a)))))) (q (q (q (q (q (w 0x9c40074d3b8e1e 0x3400786b09a7b 0x9c413d8d3f8012 0x34aa6a0c1af0402) (w 0x2bbc17486250526 0x2bbc621815e9a57 0x350e66387069887 0x1c2c463871107ae)) (q (w 0x310c0828125008a 0x1c244368d2b000a 0x2bbc31281d51866 0x9d45ef85c70e2a) (w 0x310e17482e1035e 0x310c38c890b0e21 0xba4170847303f2 0x2bbc03e8c049887))) (q (q (w 0x2fec2734c0585d2 0x1c6198c0497f7 0x2c6406e82610462 0x2bbc62182930016) (w 0x1c4423986e2980b 0x1c1a6a2c2e91a57 0x4843858d451a46 0x7ac0cf8d3b02be)) (q (w 0x1c00580dd180a 0x350438b87091886 0x2bbc17082e91866 0x293e06e8a4e980b) (w 0x1f45b98c45107e 0x35160738bec9887 0x2c6a289e7118d 0x1c1c03e8c43000a)))) (q (q (q (w 0x323a4f3c2e915de 0x97c0ce89070a06 0x14ec14980e704b6 0x34ac384450395de) (w 0x133c4f383870a06 0x21b2281c2e90e16 0x2e1403889e799fe 0xba4281870f033e)) (q (w 0x26fc110450395de 0x1f45b58c4299ff 0x6346524d2b8e0e 0x10c47d85cd0442) (w 0xa4c0f381d511a2 0xb8429d8aef0a06 0x4944c0815e9a8f 0x9430285ff00e2))) (q (q (w 0x57a4c0c32115de 0x7ac63a8d4981ba 0x2dca6a5cb8502f6 0x352e6a58d4d800e) (w 0x351c43689810e1d 0x49431487091a56 0xb842818d4b00e2 0xba438b82e915de)) (q (w 0x1c45b54503980a 0x2dca695caef1303 0x30146958d47933e 0x140c1008aef040e) (w 0x351c5774d2b85c2 0x140c1038201180a 0x9341814d4785c2 0x180c2fc8af50b7e))))) (q (q (q (q (w 0x804006847303f2 0x301417082071a8e 0x130c2b94af58a06 0xf441eb877b1a97) (w 0x42c3bf8485182e 0x186c126824105a6 0x301459983030d5a 0x39c3a38d2b0ea6)) (q (w 0x80457a800d15de 0xb8428182071a8e 0x2bd6038815c8a07 0x140c6a38c0595de) (w 0x67c40d82608a07 0xba441084eb1a76 0xb8410382010a06 0x7ac527815e982f))) (q (q (w 0x2bbc60b825f16e6 0x7ac0ae4a4f85c2 0x3014527827104be 0x1c3a527c2e115de) (w 0x17e45ae8c059276 0xb840fc82e90c06 0x305e2818a4f08e6 0x13ac130819f0e1d)) (q (w 0x6bc1488821047e 0xba45278c170bb2 0x293e28185a505c2 0x7dc110804311f5) (w 0x6bc1488253031e 0x140c2d2853b05c2 0x38c3f4862501a6 0xba45778a4f01ba)))) (q (q (q (w 0x34ae2628bac982f 0x2ab44354d479766 0x18142ff8d470366 0x31c29d82e1004a) (w 0x305c12c80e70e12 0x189428185a503ee 0x2bbc52780dd01c6 0x180c2fc8c0505d2)) (q (w 0x140c23982e103f2 0x67c6024c1785d2 0xba430185f9182e 0x140c23982e103f2) (w 0x17242e38872980b 0x13ac4858762982f 0x351c60b8c1c9a8f 0x150c21184eb0b4a))) (q (q (w 0x181430185ff0bf2 0x140c23981f9004a 0x293c170819f018e 0x305c49d873e982f) (w 0x7e430185f9033e 0x293c073850308e6 0x1d22239c2e115de 0x3249dc7450aee)) (q (w 0x301410382010c2a 0xba41708d3b04b2 0x374071864708e6 0x20842758aef149e) (w 0x9c448746158a06 0x18545d68181001a 0x3014100820708e6 0x169452780dd01c6))))))) (q (q (q (q (q (q (w 0xb8429d8aef0a06 0x27a4571891e88e7 0x8ac2628bad17f6 0x10c12c86290486) (w 0x340fb8271008e 0x140e0cf800500e2 0x19445b98271177d 0x34f45c24615841e)) (q (w 0x80410385030c2a 0x622281c19f041e 0x9d41308c1f01ba 0x8145ef8b85047e) (w 0xb8423987130416 0x152c48f461585d2 0x2ab2410c4e117f6 0x1c2401286050bfe))) (q (q (w 0x21aa487c2e90c52 0x17fc2fc890f11ea 0x9d438b8263004a 0x2f7c11f8261018e) (w 0x7dc021820b040a 0x1c4c0cf861500e2 0xb8423982e90a06 0x2084262822b04b2)) (q (w 0x7dc02380430c52 0x2f7c30a800500e2 0x140c38982050416 0x11cc17082e9033e) (w 0xc840128b8a8a07 0x140c38786290e12 0x31c0af48f585d2 0xe6c38388f591ea)))) (q (q (q (w 0x18a428184730e26 0xef4389439b85d2 0x293e23982e9121f 0x171c5278aab0db9) (w 0x11cc3898ccd0e2a 0x16242b94aab85d2 0xc6c1de8b26955b 0x64c47a87071556)) (q (w 0x3114023871103ee 0x1c3c314839b02be 0xba423987130a06 0x4846198d228737) (w 0x293c4be88f596be 0xe6c17485030e0e 0x280c1248d4a949f 0x17fc5494aab8452))) (q (q (w 0x2bc5554aef804a 0x1c2c1908aef0e2a 0x2d7c61981210e12 0x8145ef85030e1e) (w 0xb8423987130416 0x2aae527839b05d2 0xd4c2b983d119b9 0x92438487110986)) (q (w 0x140c115825b1866 0x1c4c105820517be 0x2efe17482e108e6 0x2bba602cc3307ed) (w 0x241c3844aef8642 0x2efc38a8c0515de 0x2aac00581250e16 0x41417485030e1e))))) (q (q (q (q (w 0x349452783870736 0x9430285ff149e 0xe6e17485030e1e 0x7ac06e822904c1) (w 0x8145ef839b0c4a 0xb8423987130416 0x67430a42e985d2 0x310a174c2e9000a)) (q (w 0xb8403e8d3304e2 0x2ff4463439b85d2 0x140c1cd8005008a 0xe6e03e815b00fa) (w 0x18560078229127d 0x1dc0f5865101ba 0x81c100882b02b6 0x11cc17082e9041e))) (q (q (w 0x55c30a8650927f 0x81c100807703d6 0xc845494615841e 0x280c3a1874f0eea) (w 0x17fc3288c330242 0x1ccc2818765004a 0x185469982710736 0xb84239820f127e)) (q (w 0x34cc1388d4d05d2 0x11cc17082e90c2a 0x1d0a30acaf5127e 0x185406380e71312) (w 0x83c3b2839b0e66 0x18142ff850305d2 0x9623982e1004a 0x11cc01288e5101d)))) (q (q (q (w 0x144a012c2ed05c2 0x29c09542e186a6 0x328c00c807e8257 0x33d42a842e983ea) (w 0x33e413d8ca885db 0xe6e1078307060a 0x2f121a6c34d005d 0x2de2239c2c50586)) (q (w 0x126c49545038ada 0x203e2208bf08c2b 0x239608484850dc1 0x14fa49fc3ad1215) (w 0x15dc5de49898a32 0x3400786b10fce 0x8044b24a4f8012 0x9dc2e78a4f12cb))) (q (q (w 0x1942549c27104f6 0x3c3588647120a 0x98c1cd8009001a 0x2a4c13b827b04e2) (w 0x3c0c0490592ca 0x2eb2549c009001a 0xe6c4828aab833e 0x9dc4b28a9304f6)) (q (w 0x89c40d490584e2 0x2bbe007817a92cb 0x1652545c2011515 0xeb439a4bbf880a) (w 0x12fc2af4c058cde 0x1de42bb8774982f 0x1ab42428752983f 0x1aac242875099bb)))))) (q (q (q (q (q (w 0x34960f3830099f3 0xc02699c5ff174d 0x109a69ec28b040e 0x2a126a3c6050bfe) (w 0xb044654d4b881e 0xb2411382ae9a9b 0x314e62986c49a9f 0x96a6a8c117055d)) (q (w 0x354e1178a57003e 0x7c0cc896504b5 0x70631381c08333 0x2f544b2827504b1) (w 0x29e405382ae8c4f 0x7dc0ed8d2f045a 0x1b2a6aac1c503e2 0x196c2e586c317b2))) (q (q (w 0x19126aacd550d72 0x242c3654d57807a 0x356e11682589ab3 0x13845bc81b7030a) (w 0x942e786b29abb 0x31c4c186ba9abf 0x189c53c80e10d92 0x139c6ae86450636)) (q (w 0x1acc30285ff16f2 0x260e2ec8677004a 0x31c35d88591411 0x18142ff8a7901c2) (w 0x9435985d90cee 0x2a842af4a098d92 0x335c0fa8223003a 0x17fc3228c61033a)))) (q (q (q (w 0x2a8601286b30392 0x16c46aec5cb1179 0x9435985ff0bf2 0x9d46b0c6c904c6) (w 0x1acc0e2819517aa 0x2da421b4d63804a 0x1b044458d630876 0x17fc0c9819f04a6)) (q (w 0x2a825b4c5550c06 0x260c360888b1412 0x7245b484c503ea 0x155401286b3038a) (w 0x2a8613f86269307 0x1acc0e28b691306 0x2a843594983804a 0x318461b4aa1804a))) (q (q (w 0x7145508a090c8a 0x282601286b30392 0x9d436484411ac1 0x714504819517aa) (w 0x176433b80250d66 0x12d24c1c9830d76 0x94c157843508de 0x1aec3608bad049e)) (q (w 0x16bc21d844109d6 0x172c26288bd0b62 0x17fc2fc85cf0d8e 0x1b142ec867704c6) (w 0xb1413d86c90736 0x94359827117aa 0xb140ea830488df 0x2f5423780250d66))))) (q (q (q (q (w 0x13a45d7446f84e2 0x1af42428c6a9413 0xb3434b85f90ba2 0x2f6a550c0250d66) (w 0x2a84362854f09d2 0x64c0cf86c10d86 0x7140ed81e303e2 0x180c2ff824517aa)) (q (w 0x142550c0250d66 0xe041578645022e 0x67412780350106 0x7c42a881f303ca) (w 0x1acc0e2818f18c6 0x46c3224051804a 0xabc2798697022e 0x2a8435a819d049e))) (q (q (w 0x1af4361846f038a 0x20e01286b30ba2 0x7c40fc82031aa9 0x71402886c50106) (w 0x14601286b31542 0x191408b89ff0d2d 0x67412782af007a 0x145c0ef81f103e6)) (q (w 0x71435a85f900a2 0x174435e8aa108de 0x2af2028c0250d66 0x22ec27040838882) (w 0x98c2ff85f9033e 0x72441482ae83cb 0x1acc12980e10c8a 0x2302237ccd7004a)))) (q (w 0x11bc21b82610636 0x16c421d84410d76 0x22f40f286c11116 0x1b242e786c7098a) (w 0x1444b28bd504ea 0x17fc2fc85d51542 0x98c01286b30c06 0x28c5d90cee))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2028466291749516060052333485178886),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(11,515045625707084013109853143180),(18,516155),(40,6826051998879740059678),(51,968361340858146959),(60,12885680192),(65,4464630029828476837910),(96,66498742214450520209424524),(121,66498926681891257304948876),(149,8043492070650799120522),(150,981886983952629915),(151,116562259992776),(158,954867036932235413),(159,121508115734677),(160,12953452713),(161,8154433764214355206280),(165,8375384821547146109007),(187,34458075442046894512341010),(188,194621209362531),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(200,15906513073),(204,842274296932130951),(213,900811744359817350),(218,900821639964467334),(224,1783457341229064202),(225,262473513392650549699564290058),(229,102266125508746),(253,123616834470152191827386402),(254,6530723924975274524776),(274,1378164161628233746),(281,1089973376486105234),(311,297135834677144667480610062360),(345,4722659249284574347289),(366,9335151509361906786461),(368,4058770143805837008938),(369,1135012671898730652),(370,563013732679901244),(372,7600851283172822016144),(374,1085481871889268902),(383,69520872350090650285334662),(392,282280555275775397087943393298),(416,1121528813870252208),(422,1049431082355728518),(424,2028466290842674116885172300431366),(426,127007620407462),(427,12175256455500821782538),(428,12175328513094859710474),(433,130305953980554),(435,14228791503),(440,495454789460271181),(452,3948026620171965292614),(457,1035947225669755014),(459,66499000698578623949652111),(461,1974465),(466,563012082808250445),(474,116562259992721),(477,8855139778499468304443),(485,1085484072456257681),(493,12470512451469814947858),(498,8043744266731232739423),(501,69521315270132641979064454),(551,7933005262641651941512),(565,684627416971264024),(569,869298644482130088),(571,4612231018861204095058),(572,563009333425307708),(584,121510733349021),(585,76171514204260216671379655),(591,139103053611165),(592,4722929499351238410332),(593,1135028616763613340),(594,517964540790104138),(608,562985691509096496),(609,1884387),(610,1982691),(611,414381198463688735),(612,2454431560583041301546289728946210),(616,4243246590093725286470),(633,4612194984015260295197),(641,1094501715057696903),(655,1427417853996285946437898680736810225338122274),(656,37783396267791064020287513),(686,599210735937952913084637397022),(692,8597218681173321253006),(703,16175038679),(704,13724918087124272185396),(713,1117027414004408500),(715,1135043461982617785),(726,544999334170386520),(748,12416393279),(757,8855410050012246818960),(759,134706416558269),(778,121510599254173),(779,15089887040847405711394),(780,3318029),(781,127006546567345),(782,101167217819795),(783,14647165183078376472610),(784,14794739135668052885538),(785,14647165200672710262850),(786,864778549428609088),(787,75262532128005739523588126),(788,118208171557006),(790,3350835),(791,121510733381832),(792,80273610948675),(793,14497259731),(794,3285347),(795,297140974714950986839901093940),(796,15052993570294320398402),(799,3187027),(801,12876277769596593307714),(802,711649014735487006),(803,1035908187906162790),(804,1089951383434608754),(806,121510599155912),(808,1080944184179867760),(809,616567892008640794358029500486),(810,113810125045899),(814,66800715536541482602315915),(829,12953493680),(844,702641815480746012),(856,1116972981198831736),(870,837749804301860922),(872,515043509754858294182025461899),(873,80273610948714),(874,927821796849270862),(875,963869287847886934),(876,981864992377716826),(878,963884683359748235),(880,517964540790104090),(881,3948067152569081397327),(883,76171477306276165937881288),(885,76171477306276165937889480),(886,1135006073687965820),(960,1094495120471548102),(961,126457662546031),(962,14832836817),(963,113813011112078),(964,4464607518978239905862),(965,38689795484596856347164689),(966,4464539943539661078553),(967,8486484160886587252763),(968,4722897969754994884670),(969,6161744005855139651682),(970,55617155274648418786271330),(971,10066796595),(972,9150666051479267770566),(973,972895730972352647),(974,119311240405195),(975,977397681265098894),(976,118211191816342),(977,6825871834553210798168),(978,53802733527558347222171718),(979,136354878636151),(980,131956831281259),(981,113812742217870),(982,936862535705477259),(983,1121523862913589398),(984,132506722082992),(985,109962371203209),(986,118211527385238),(987,1581225),(988,4612194984015260254237),(989,4612231016111619637304),(990,38690238206454625577926688),(991,995401079087382592),(992,1121528814205984944),(993,1040449725315334286),(994,15571149026),(995,136905372786914),(996,8338793078423387160640),(997,4722659249833994616863),(998,13960290457),(999,16175005903),(1000,118208171548814),(1001,118208171557017),(1002,10671571097),(1003,13892837530),(1004,963850593868234838),(1005,9297875165764312416380),(1006,4722659249834732945440),(1007,132504104665257),(1008,16175005897),(1009,119861130018911),(1010,132506990534832),(1011,1134987379708313724),(1012,864771402066083904),(1013,9298028310144627409052),(1014,2028448957264014187371642338213922),(1015,121510733422799),(1016,16980312271),(1017,1040449725382910154),(1018,16980582607),(1019,16980238489),(1020,16980353224),(1021,14630510679),(1022,119861129502799),(1023,1139528363737342043),(1024,38690090848701209583083568),(1025,1135024764445753439),(1026,117661569892447),(1027,118761685950614),(1028,16174973137),(1029,7895922621109584519247),(1030,1135043459901522039),(1031,36573806464478319221088278),(1032,106113543643272),(1033,12953551021),(1034,16980123821),(1035,15503605910),(1036,9187573042176412975271),(1037,98968060395688),(1038,1135013221050491004),(1039,14315123807345938333762),(1040,4888632711090407342372829663584390),(1041,1117010367815278650),(1042,1117010365936230430),(1043,1080977170870689822),(1045,10671571083),(1046,87421510426771),(1047,102815008759955),(1048,986407080079573139),(1049,7084265876919165763648),(1050,82473171107974),(1051,842260551895662682),(1052,87421510402187),(1053,102815008735371),(1054,7084252354570109820987),(1055,113810125045910),(1056,1117025761380720704),(1057,1089988770453708864),(1058,132504104698040),(1059,139104395960529),(1060,1134993976173994014),(1061,136352327803005),(1062,1139547611097399480),(1063,4722897966456460001342),(1064,1117010363989803073),(1065,1139547611231748312),(1066,136352327802993),(1067,9187528005075795230806),(1068,842259997576028190),(1069,132506654916777),(1070,16711688345),(1071,132504104698029),(1072,139104395731117),(1073,3948026620722459328591),(1074,869293695404597387),(1075,131951999442974),(1076,1085489020191482032),(1077,15571148998),(1078,15503540366),(1079,562985691509030944),(1080,1035941174596984862),(1081,8929260079443331440723),(1082,113260301770782),(1083,1134992872366907451),(1084,8486340029205837258813),(1085,8929061886975671803965),(1086,102815478431883),(1087,864793938631483456),(1088,132505044099238),(1089,1117012564959494239),(1090,1117005967889727583),(1091,1117010365936238687),(1092,4722659247634971361311),(1093,1089957978155278366),(1094,102816149520523),(1095,113812004274315),(1096,972895731307430035),(1097,9150670557827942449320),(1098,16107036775),(1099,134702658117778),(1100,133055269232743),(1101,8486340030308973068315),(1102,102816686530707),(1103,102816686481555),(1104,132505715417264),(1105,9187577558973267247304),(1106,8855301943827295961232),(1107,4611978786491785805853),(1108,38690090871222504845148185),(1109,4612194985665601749034),(1110,1135039612819210412),(1111,16711885004),(1112,4722929496600915484701),(1113,4722929496602325114972),(1114,14497251528),(1115,14765711564),(1116,4722929492202868924445),(1118,9298275992726473170974),(1119,132505110683697),(1121,977373487780929670),(1122,4722929496600848326685),(1123,8486466158039661658246),(1124,563016481593065532),(1125,563012083009683516),(1126,114363102060679),(1127,69521315265629591570571398),(1128,102266461053066),(1129,1121515066820534441),(1130,4612113896130075885600),(1131,6530723898583773806624),(1132,569510450753863020395029332010),(1133,76171218835662161023672476),(1134,132505379938511),(1135,4612194985665601798224),(1136,113810125013127),(1137,38688024583653332080656413),(1138,4612203982418153299997),(1139,12684992654),(1140,11409891470),(1141,3948026620172099510298),(1142,1085497268072218825),(1143,14698610895),(1144,132505916866767),(1145,11141234737),(1146,69520872296045255733624966),(1147,8006823787225169404044),(1148,9150449853405299318936),(1149,87421510361227),(1150,97868011716751),(1151,9150670557827942711496),(1152,968389382498779286),(1153,118211393167510),(1154,1135013221520318527),(1155,8486470663288824971398),(1156,1089990971021205705),(1157,563012083009585200),(1158,9298280542513307254996),(1159,941366134459727936),(1160,120409408667706),(1161,995415378779332754),(1162,1040449725315760270),(1163,133603213492374),(1164,2434178864865468816020628893401122),(1165,968390482010407111),(1166,121510733488328),(1167,114363102478495),(1168,1085485721589465289),(1169,1769677),(1170,12349333651),(1171,16443474133),(1172,136353804820632),(1173,14564384972),(1174,7084401006900703273116),(1175,11141374099),(1176,968389382498336903),(1177,121510196502728),(1178,8154429270512010625174),(1179,14832853192),(1180,119861130412127),(1181,9298249001915302977622),(1182,87421577486478),(1183,4612194984014454849553),(1184,7896134285344537362527),(1185,6825840304956765888600),(1186,12953518253),(1187,1802441),(1188,1080981022584717456),(1189,4722929492202801815581),(1190,38690090857706758429335614),(1191,977398780709625990),(1192,113810125013131),(1193,1094495120471548054),(1194,4722659249284238778385),(1195,136905573990569),(1196,106114281775246),(1197,4612095881731566354463),(1198,101167217688723),(1199,14765629585),(1200,4722911481653858385982),(1201,136903627784342),(1202,102816351092904),(1203,138554371711148),(1204,563012083009732682),(1205,8486488679886492393677),(1206,14564294809),(1207,4888575734110755161662079082168345),(1208,3948017612972643049501),(1209,1135039612819579088),(1210,481939042305957930),(1211,5756068777307792465944),(1212,62871522110316104501043340),(1213,977399330801049742),(1214,114363102093451),(1215,936862535235395729),(1216,14698143883),(1217,55919313181292950509314078),(1218,132506655146153),(1219,8596714223584733315142),(1220,38690238422653799192395824),(1221,544997684231815238),(1222,932332544376094859),(1223,9187577559523492823249),(1224,76473708761179823231574216),(1225,4612095880082298912797),(1226,66498889648767329228390504),(1227,8486475169637500305608),(1228,114363102478471),(1229,136905573990553),(1230,8080637788415165841494),(1231,828756900711751827),(1232,15637946537),(1233,1103452285839442012),(1234,8486466158589753508040),(1235,13356171399),(1236,9187577558973267239112),(1237,136903963369680),(1238,3468402267056396263455),(1239,75264487744112722557165768),(1240,4243215057748501389391),(1241,15906570445),(1242,76473745668184817383571644),(1243,97318121816214),(1244,116010826219667),(1245,1121523315976634537),(1246,127558852821161),(1247,136904701657257),(1248,8560329705974331457736),(1249,127008761307271),(1250,3357586677581343965215),(1251,1121530463808970968),(1252,136902151028886),(1253,1080992019110232231),(1254,623997044361407791257462669479),(1255,616559428347311871236395253830),(1256,9187514494833246453960),(1257,508950193568473105),(1258,4612217503662865915966),(1259,35667259750294327170621519),(1260,3468402267055859392541),(1261,8929264583050610270409),(1262,8486470664938361307336),(1263,1745104),(1264,1040450275608510671),(1265,1121528814205984976),(1266,4464404833902377828377),(1267,127004264480907),(1268,136905573990593),(1269,4612194984015730270287),(1270,4722897966455855898686),(1271,8523377664984039940300),(1272,981899081869263046),(1273,1135039612819472588),(1274,38690090632502035968426009),(1275,1121529914053157077),(1276,4612167953620597465117),(1277,119861331779735),(1278,13758603409),(1280,596758433233301061579059953696),(1281,133603012108435),(1282,9298280541963484373200),(1283,38690238422652148850843677),(1284,8596759261228663439377),(1285,1094492920239800467),(1286,127008023134343),(1287,3468402267056396263453),(1288,69521130771167260804972683),(1289,569518312424587249826945130696),(1290,69521278372141998269890760),(1291,4612231017210325770269),(1292,96768433021074),(1293,1103446787610132562),(1294,87421241925767),(1295,4612231017211802476632),(1296,34760676084064395415216207),(1297,4722929496602325114940),(1298,132504104689837),(1299,6825858292964244324381),(1300,75264524642109967228846280),(1301,16711909589),(1302,136904768684225),(1303,562999986703556637),(1304,12953551001),(1305,118211594076231),(1306,118211594018951),(1307,972895731106177177),(1308,139101174366365),(1309,8929206035155875692742),(1310,1085494518957662409),(1311,132504104698001),(1312,132506990485703),(1313,132506990485680),(1314,118761685827737),(1315,4612231017211802509404),(1316,127008761258150),(1317,6825871803763126665248),(1318,127008090284167),(1319,76171477310752275358351477),(1320,16175038676),(1321,9298244499970782232777),(1322,138554640228553),(1323,133603213639846),(1324,65289816507438526236926088),(1325,33249408066022474269712398),(1326,133605160050835),(1327,136902151209136),(1328,1089973375546343570),(1329,1089998115900219527),(1330,4381532836666137127547448691654735),(1331,1121528814004502732),(1332,136903762043084),(1333,1121523315976560841),(1334,8560329705974532849870),(1335,9298280542513307295960),(1336,76171514204273961841959128),(1337,9298280542513911234761),(1338,139104932921525),(1339,9298280542512233455817),(1340,102815478497427),(1341,136905506881717),(1342,1135041812513849533),(1343,136904768684201),(1344,136904701575337),(1345,136903627743435),(1346,623997044361407791259610415304),(1347,132506990280785),(1348,1135039612752437449),(1349,106115422945453),(1350,9298280541962209190092),(1351,1080992019110232241),(1352,1044962122311327951),(1353,124806650757288),(1354,8486479672687237652682),(1355,35667554925223303713710150),(1356,1121515068766748853),(1357,9335174029561080512725),(1358,8929206035155875651785),(1359,1040449725517127827),(1361,16711688380),(1362,1135039612819472587),(1363,16443580632),(1364,130305081344173),(1365,1117024664487215272),(1366,8966135550450710519986),(1367,806209212203679826),(1368,544759813907237043329574289551),(1369,7379494858986439647366),(1370,73148055835491134084399250),(1371,1040450275608486035),(1372,9150666051479267909830),(1373,1121523315305160857),(1374,517963990832963606),(1375,4243161012903637934105),(1376,8043757811619606397129),(1377,119861331747017),(1378,10671571091),(1379,517963990832963654),(1380,9298280541962477576307),(1381,9335174027911947329752),(1382,1139547609419415733),(1383,9335174027361385939125),(1384,8855428066060157960336),(1385,16980582608),(1386,16980312264),(1387,16980549848),(1388,70428415458710186940809350),(1389,8892375600151817486536),(1390,5050916745209359873376302155800776),(1391,9187564035528524947661),(1392,1121528813870399686),(1393,136903761993935),(1394,1121523865262686420),(1395,1121523865061171369),(1396,1135041812513890484),(1397,76171514204269013099806900),(1398,1121523863249158325),(1399,6641602578041531351174),(1400,10671562894),(1401,1117024664621359281),(1402,10671538315),(1403,116009685147786),(1404,972895730904776839),(1405,94018647244934),(1406,4612230989720387452953),(1407,114363102478475),(1408,4612230989720588820512),(1409,4612100385331395076128),(1410,14832697501),(1411,38688024583653881299591197),(1412,2072803),(1413,96768164503687),(1414,132502560841870),(1415,132502762373262),(1416,113813011087499),(1417,132505044336782),(1418,981904030141407378),(1419,34458075581659033186435112),(1420,102265722617994),(1421,16175038669),(1422,837766299258241162),(1423,139099765039242),(1424,9335174030106943537182),(1425,132502292406414),(1426,102815008792718),(1427,114363102445727),(1428,8043712772873949134986),(1429,9150575971789333758104),(1430,6530723898583639588896),(1431,14765645969),(1432,106115020071065),(1433,106115221594269),(1434,127005405561001),(1435,1085497266528559277),(1436,74962293182699961126068424),(1437,66498447057536491931697290),(1438,3948026620722459303962),(1439,8855153307995283210352),(1440,770176016601333834),(1441,508963937799643153),(1442,972895730300936330),(1443,133056410730662),(1444,828753601035886730),(1445,4868253711634366309781396288569361),(1446,1117025214578606253),(1447,98416425255046),(1448,981898531509100682),(1449,35667554925223303646330918),(1450,102265722724494),(1451,118211392823431),(1452,4612194960923368357905),(1453,139101174431925),(1454,15503655062),(1455,80273879416966),(1456,1085495065357689003),(1457,118210050646163),(1458,48060409819999336426815512),(1459,1040455773166624934),(1461,120407194714251),(1462,1040449725651321031),(1463,41875732786451682312181585703694098631),(1464,8596714223584733315110),(1465,101165741260938),(1466,128107534688406),(1467,517963990765748250),(1468,127008760782983),(1469,972895729025728659),(1470,995413729444282515),(1471,87421308977238),(1472,716157012677836886),(1473,98416962232458),(1474,101166211129482),(1475,1135039611141693582),(1476,1121528813870399654),(1477,396364600662548502),(1478,121510532079773),(1479,119310904434841),(1480,91819892392071),(1481,4243246592293017018410),(1482,981902376645509215),(1483,8043712773423704948874),(1484,16711909583),(1485,121510666264714),(1486,1049465171377447046),(1487,584364524697841970863217410187),(1488,87421711663243),(1489,9150675058121249792105),(1490,102815478538382),(1491,4353954082181329248306),(1492,1121528814205796553),(1493,1121515618052587615),(1494,9150666051479267508390),(1495,4722875446807444717585),(1496,102815008792726),(1497,73449327897551379650101312),(1498,1135039056150757441),(1499,601703846640862854327546560650),(1500,837735505684021272),(1501,1089968424253653008),(1502,8929034874177625145458),(1503,1135041812513841332),(1504,869293696142942354),(1505,851282595966926986),(1506,98967859069096),(1507,477901983772133113061960728634),(1508,10671538311),(1509,10671562887),(1510,120407194804371),(1511,16711876792),(1512,837768498281513018),(1513,1089992620489990290),(1514,810742502202261534),(1515,599210735937925885439559122974),(1516,37783101309046415134425105),(1518,56523111706542196459356190),(1519,864790096045736000),(1520,7084391996402309595200),(1521,1085462629361868946),(1522,139101106339898),(1523,8043645166094993940544),(1524,11946631303),(1525,34760676079558595959185450),(1526,13892837526),(1527,37783396492999085888364600),(1528,3800425643785434161174),(1529,7084391984856363483200),(1530,133603548201018),(1531,3800470679781707866150),(1532,105563787280448),(1533,8523413693231168536710),(1534,14429708430),(1535,8486466149785069477952),(1536,12416532649),(1537,127008760971335),(1538,8929151952371149840465),(1539,32342566113845914739662862),(1540,1139547061341700269),(1541,87421510402183),(1542,101716235460750),(1543,11409670279),(1544,968389382431170695),(1545,14429937823),(1546,65592158678838173196681368),(1547,4353949574183386759218),(1548,9150634525731381903510),(1549,132506722140336),(1550,9298276032309361516649),(1551,9298249016208954138736),(1552,837760800827457671),(1553,106114684657835),(1554,118208171581587),(1555,112712559599764),(1556,73450730012249808406995078),(1557,87420973473808),(1558,118208171556999),(1559,968361340858089606),(1560,11946606727),(1561,1761439),(1562,532377692582626275441148887190),(1563,102815814172822),(1564,968382784086392978),(1565,14429708423),(1566,1135026967362044060),(1567,14429708442),(1568,4612095891077683453978),(1569,113811802808458),(1570,87421309010058),(1571,106115422945461),(1572,58337570707446325763620894),(1573,103916399698089),(1574,138553096478876),(1575,136902151110825),(1576,4612208498113751015484),(1577,1080950780377014302),(1578,1802329),(1579,761945),(1580,127005405331591),(1581,127008761053319),(1582,127558852501670),(1583,14228791441),(1584,11812397191),(1585,1085466478122352670),(1586,9187577558973266985127),(1587,101167016583339),(1588,7896039716350438858782),(1590,12483764393),(1591,116562259960008),(1592,517972787932479526),(1593,132505916866772),(1594,986380138286637190),(1595,136905372663977),(1596,113811802947750),(1597,1135041810903269532),(1598,4178567603071918037794329058795550),(1599,5050926655077125077263803726127134),(1600,47756370313932436784406558),(1601,4908912642396202648349303235002568),(1602,1117024664621359272),(1603,131957033476281),(1604,13893189777),(1605,569519219266552935536223912070),(1606,136902151127206),(1607,1121530463741477031),(1608,9150422813659485626426),(1609,1117024664621293736),(1610,1134975281925840971),(1611,134702523916454),(1612,972895727415115923),(1613,7932811603458621751326),(1614,986403780873633931),(1615,8597218685024632193230),(1616,139101174431917),(1617,11812520075),(1618,1089973376754548902),(1619,14765719633),(1620,1117025211424047277),(1621,941344690761965702),(1622,16174882969),(1623,9187347845151808798750),(1624,616564567499800561001035423831),(1625,1089975026021990566),(1626,15637749902),(1627,131957301805227),(1628,981898531710288010),(1629,4169459615996366561297),(1630,1121514518809747640),(1631,102816149659787),(1632,1022416083272171687),(1633,292188609947429303471884066854),(1634,6641602578039853629574),(1635,3948013104425213616154),(1636,842264950210781318),(1637,6899834472126385078406),(1638,4243233078742872481830),(1639,14430109900),(1640,4611965274043233591325),(1641,1121528814205788361),(1642,87421443252359),(1643,14429864071),(1644,4612231017211601076286),(1645,563013731270271005),(1646,9150566931049000927325),(1647,414381199336292426),(1648,4612217503662865915963),(1649,4353827965996922167366),(1650,9187568539678377894089),(1651,4722897966455654572094),(1652,1089973374472568967),(1653,133056478109894),(1654,4612231017210325729309),(1655,8892267496166426804392),(1656,101167217762451),(1657,139101174407344),(1658,130304611582118),(1659,70428415458710739180142726),(1660,8929206002164486258781),(1661,136905573892289),(1662,76171477288263418171981992),(1663,616566683636709935784840757392),(1664,65893541236683935987580992),(1665,1121530463741477014),(1666,16711811276),(1667,8523413690482456576143),(1668,4612231017210392829981),(1669,16711688368),(1670,9298194954321929101383),(1671,74962293182684565815533736),(1672,69521204589668203077222534),(1673,1117025214578163879),(1674,101166210998407),(1675,133603548414016),(1676,569518312424582741825109966982),(1677,10671595667),(1678,133601804148883),(1679,8965982402221433806912),(1680,623979812408632776197363204138),(1681,569518312424582719834877411462),(1682,869298094524948647),(1683,15503007815),(1684,10671595659),(1685,9150675063626660118694),(1686,10671538321),(1687,932331994083352606),(1688,127006546501809),(1689,4280162597888548397106),(1690,828753601035845766),(1691,1035934029248340070),(1692,101167016435847),(1693,1035929630999887936),(1694,136902151209129),(1695,1116991675178483832),(1696,106115288670328),(1697,510089328572931279883032059930),(1698,14430101663),(1699,391858252256108566),(1700,87421510377614),(1701,5111783788315420822729688700616904),(1702,4612194984015327404061),(1703,842272647530389658),(1704,6936818042713054355603),(1705,133603213639815),(1707,5829869265508407230494),(1708,76168156315814517358854174),(1709,102816686588051),(1710,9150427320559527157790),(1711,133601266491422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457762,get4 s2457762 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457762 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7966af89830d8d 0x1acc02885cb0d95 0x7940f84051804a 0x14602881af0352) (w 0x1b020d4ccd71935 0x6c68a41e58aba 0xd141a185c488df 0x112422d80ea8abb)) (q (w 0x942e586b28b63 0x1ebc1178ae89053 0x116c2df80eb04b6 0x89c2ca48bb8892) (w 0x1e7c35c48c1845e 0x14441488ba8f3f 0x96245dc0250d66 0x2ba4460818f0332))) (q (q (w 0x22ec6a985bf0816 0x20a402880250d66 0x7bc6318a8e8333 0x67412c822710da) (w 0x14401286b308de 0x7c245dc1990692 0x16c412f498398c6 0x15424ffc8bb00a2)) (q (w 0x22bc22888090a4e 0x96c1178bd6951f 0x1acc30185ff1543 0x353a5b4c051004a) (w 0x16c45b44bd78236 0x27fc0c9819f0d82 0x6660cc84e91176 0x222c36e8c7d0d85)))) (q (q (q (w 0x17fc2c785871012 0x1b0427f84e90b82 0x1440cc85c509ea 0x31fc35e48bb8d76) (w 0xabc67785cf0ba2 0x27fe27a80250d66 0x2f8c4ff82551305 0x17042e28bd518c6)) (q (w 0xcd24ffc0510332 0xabc4048a3b12fa 0x163c2c388bb0ba2 0x943598227049a) (w 0x171427a84ff0b82 0x22ee32280510332 0x260c4ff81931541 0x1acc30185ff1176))) (q (q (w 0x13d436084e9004a 0x22ee02881990b8a 0x22ec4ffc46f181d 0x1444ff48bb80a2) (w 0x196c0fc8bd893ff 0x34bc0318ca30d72 0xc54282886d033e 0x9435985cf0b2a)) (q (w 0x191436288290d96 0x1b0c0c788bb13fe 0x170402881990b8a 0x17022cac0510332) (w 0x2fdc35c4aa180a2 0xcfc65e83990d76 0xfd42e280450aba 0x17441578a851116))))) (q (q (q (q (w 0x2a84126858f0b0e 0x25940c9819f0d82 0x19142ca8bd50c4e 0x9435988bb13fe) (w 0x16560cc882900a2 0x1440cc88d303e1 0x16fa0ccc595032a 0x1af430285c11962)) (q (w 0x14401286b30ba2 0x1b044458a1b0b2b 0x173c42c86c7033e 0x96412d80e10d76) (w 0x1acc2ff8199045a 0x1aea0ccc051004a 0x19dc06380e10106 0x227c12d86c70d7a))) (q (q (w 0x1b2402885cf0ba2 0x181601286b3045a 0x29c12d46278332 0x355a414c22d055e) (w 0x34cc36148bb8032 0x27fe2bb8c5091a7 0x14412c819317b9 0x1452550c0250d66)) (q (w 0x118428e86230382 0x17e446485db06e2 0xf542bb80250c06 0x1af436186bf0d6e) (w 0x1b1c2e586cb0ba2 0x9435985cf1116 0x222c55084f10ab6 0x1914018819f0d82)))) (q (q (q (w 0x1b2c363801f0aee 0x173c151825904b6 0x1acc2ff82b10b96 0x6643648051004a) (w 0x6412b41c18c4e 0x6744c181f7044e 0xf5602880250d66 0x17441608ced0d79)) (q (w 0x6643648bd70d2e 0x9435985cf0d8e 0xf54322839b0d6a 0x30e435d44618c4e) (w 0x135c19082550636 0x28640c986b9055e 0x17fc6318983111e 0x70401286b30c06))) (q (q (w 0x70631383d50c8a 0x1acc2e584610d95 0x1b2427586c5004a 0x222c0e043d58332) (w 0x1b2427586c507aa 0x9435985cf0332 0x173c46986c68383 0x2a8411180250d66)) (q (w 0x6cc5d641c18382 0x67c3e281f107ab 0x70436081990a76 0x9435985cf098a) (w 0x260c113825888c3 0x14401286b3033e 0x13c423086c489e3 0x1b1c6ae81c10d82)))))) (q (q (q (q (q (w 0x9435981990b9e 0x96465a89648333 0x286a0e0c19d08de 0x1b042ca88591116) (w 0x6a40cf86050d76 0x1914116825904b6 0x71402885ff0382 0x66401286b30392)) (q (w 0xc843cf41c18d8e 0x16fc666840b0636 0x7b430286bb0b8a 0x96412d81a90326) (w 0x1b0c0e48051045a 0x11860cc80250d66 0x19140ce82a904b1 0x7043e286c108c2))) (q (q (w 0x131436381c900a2 0x1460cc80250d66 0x96a0ccccfd1159 0x67c12c41c181c2) (w 0x1acc2e7805088c3 0x11c1ce4051804a 0x66c5fd44f1807e 0x16565758a2c8a3b)) (q (w 0x18162df8ae90b89 0x50a145c28b09fa 0x188e18384b50362 0x2082313c0e716b9) (w 0x21b40fa8b19008e 0x298c0cf8bfb00fa 0x9fc54946bf898a 0x11c41cc479f84ea)))) (q (q (q (w 0x122c410c319064a 0x112425c48598912 0x260e2bb8cda91a7 0x286620b80e516c9) (w 0x11aa28fc6090a3d 0x286e004800d001e 0x3c00680090da5 0x3c004817c9543)) (q (w 0x3400486d495d3 0x9414d4aeb801e 0x2da608386a296cb 0x275e2cf84bf13ad) (w 0x245ecc17b04b1 0xb5c006881b001e 0x1be25edc30305a6 0x17942df4bdd9362))) (q (q (w 0x17965ed83030a02 0x1be437b89b10de9 0x2f8e2f4854e97b7 0x2da25fbc4bf0e95) (w 0x16ec56a4b69821a 0x179417e854f09fe 0x13fc2dd89b49873 0x12c42a649b58b6e)) (q (w 0x2b5a628c5bd0be2 0x30e44da8c510b72 0x17b463945e58bca 0x148c45785bd0b16) (w 0x1fe425d45ed8bca 0x17b427f8545136b 0x17962f28523115e 0x12d22f6c353098d))))) (q (q (q (q (w 0x17942f882490b26 0xdc0294ad78b8e 0x12da029c14f0292 0x43434b4c398322) (w 0x12a435c4c518216 0x14dc1c64c6b894e 0x1bd263ec05f095e 0x31fe33e86b30192)) (q (w 0x2b5e56b8c390609 0x4261cc2fd17c5 0x211c2a64c9b801a 0x211e61c8ad70bce) (w 0x3400780090c8d 0x211c5f1830095af 0x2ef60078bbc908f 0x1e02423c20f108d))) (q (q (w 0xe3a5f1c33f0692 0x9414c4c39895e 0x32f620585969963 0x142666c0dd16e5) (w 0x18b43274cef85d6 0x8e611c82250b02 0xb2316c45b179d 0x2e7a043c347010e)) (q (w 0x31ea5cfc03f006a 0x1dda5e7c4b50bc6 0x25b263dc6130c22 0x33f622586a10936) (w 0x345665f889d16e5 0x2c326a9cca31709 0x84c1824d5580d6 0xc8429c838c9aaf)))) (q (q (q (w 0x23e60c788f89abb 0x1f626afc0d317d9 0x193a6b0cbcb0222 0x8ee11d858103f6) (w 0xf526b1c5551949 0x2c921eac7c5033e 0x16a42ed4d6580d6 0x138465a8bac8b53)) (q (w 0x35a6087882c9acf 0x7ca6b5c06b02b5 0x2de45fd4d6d80ea 0x35c61b08af69adf) (w 0x2e026b9c3610739 0x24ec2ed48fd91fa 0x35d603b87d89703 0x21ba4e2c0251389))) (q (q (w 0x943034d7783f2 0x35ee27a85be9af3 0x1542260c1f90981 0x22bc22b85050782) (w 0x17026bec5bf0b82 0x9417a4d7f88b6 0x360e15b860d1b03 0x22fe2ef88bf0fb9)) (q (w 0x15426c2c52f1155 0x17ec4554d87879a 0x82c10286d69b13 0x36361df84b89b17) (w 0x363e25a849718bd 0x27f44b68d918972 0x36560b58b589b27 0x1a826cbc3bf0cca))))))) (q (q (q (q (q (q (w 0x5ac0b286651b26 0x12245464d998d0a 0x366e1de88f112d6 0x365c259847f1195) (w 0x23c26cbcd9b0e86 0x5a46cc4d9b88fe 0x3676082815a9b33 0x5c43428d690d41)) (q (w 0x1c433287d902e6 0x1f626b4c06b00ee 0x2f343ec4d9f8086 0x367a5e6c07700e2) (w 0x367e05381f318c2 0x36862ef850b08cd 0x5c43428d610d41 0x5740ad80a702e6))) (q (q (w 0x27dc4044d619ad2 0x369616a86d69b47 0x1d026d3c3b112d5 0xb446d24da98a5e) (w 0x2f365e6815a9b4b 0x36ae2c382850b81 0x2f326d6c01f1631 0x1ff65e587fd1016)) (q (w 0x1ee2405c53510ad 0x317c25c47b98576 0x33460128cd0979b 0x230a6d7c5cd0fc5) (w 0x92c07f80fb002a 0x184c17c4015848a 0x36c61b384b29187 0x16fc3a0852f1015)))) (q (q (q (w 0x1f0429a873e9017 0x36a43a185e10e82 0x13fc60d480b9016 0x28ae5158a509b53) (w 0x34b46cfcd9f02b5 0x36ce6b0866500d6 0x572595cb2b0969 0x43c6ba4d9f9b3e)) (q (w 0x5226bac15902ba 0x1f646ba810f0142 0x35d66cf807700e2 0x317c045840d029d) (w 0x317a045c4b5096e 0x367e25a84b708a6 0x17c26dac84f0e81 0x15026dbc4b70322))) (q (q (w 0xa1418145418a66 0xb5e16b86d69b73 0xadc30680251495 0x36f61c183189b77) (w 0x12e4450c5511142 0xf346dfc9df14a2 0xa5e01282969b83 0x145c28c87e50e85)) (q (w 0x371645787e09b87 0x125c24d83671a09 0x12e424d88ae9a0b 0x242a6e4c4b71b8f) (w 0xb4c16b4dcb8746 0x37361e684b685af 0x1d0a450c4091141 0xef42a94dcf842a))))) (q (q (q (q (w 0x9d413f86d69ba3 0x154c2938a669ba7 0xf141e54a678aa2 0x9544fd8572878b) (w 0x87410b86d68797 0x328c6308b4e842f 0x37560cf8b5d04b2 0x375e63282431399)) (q (w 0x1d1258ecca31639 0x33c3ec4dd98b32 0x67c5848bac9bb7 0xd242e04b0998da) (w 0x377653a858d0a0a 0x1e426efc1b71379 0x91412c4791804a 0x315c2d64de18482))) (q (q (w 0x1e9c6da4c579192 0x1d2430680250e7e 0x37526dac7090dea 0x37960fc8de384c6) (w 0x944378de785ea 0x36d46f4c2b70c1a 0x36d638486f50e92 0x37ae3f18d5f1271)) (q (w 0x25b4478847f08f1 0x201223ccda71b86 0x37ac23c872b0ffa 0xbd40fc826d0d0a) (w 0xadc306802510de 0x1d1c38486f50e92 0x235223cc7411b6a 0x1bd46f5868504da)))) (q (q (q (w 0x17345c047fd8e12 0x11e43a185190ffa 0x1d2415b860d0e82 0x36d43a387090dea) (w 0x1c2437a87491bd2 0x1ff615b8b6488f3 0x115c57183791349 0x15d46be85c1115e)) (q (w 0x370c63c85db032a 0x6f411b8b1691ab 0x11a4012829b0532 0x69446a872b06a6) (w 0xbd46f481f904c6 0x9439e810d10de 0x1bd43a482b70c1a 0x15543a084790e12))) (q (q (w 0x57c2c383ca8533 0x71c02186d71032 0x2dcc0ca807103e6 0x98c2618a031aa6) (w 0x21bc17a8de903f2 0x942e982990d76 0x1bd43a482b70c1a 0xa6639d84790e12)) (q (w 0x338214dc4e90f25 0x37a439f88990a6a 0x1d0438486f50e92 0x365a14cc2990b9a) (w 0x1d2415b8da7115e 0x20143f18de90e82 0x1c2437a874902a2 0xbfa1e5c4790532)))))) (q (q (q (q (q (w 0x7d40f98c43033a 0xbd46f481f904c6 0x9449c807d10de 0x1bd43a482b70c1a) (w 0xf2c35d82990e12 0x1cf61f98c9c85ff 0x1f6240cc8af08a2 0x4840928b7f19d2)) (q (w 0x2fec03e899c91ab 0x1734262819f14c6 0x18045b885c4933b 0x2dca58bc4bf0bfa) (w 0x2a3c4e648199032 0x2c5c40c8cf1133e 0x98c6a98193032a 0x1cfc43782f503f2))) (q (q (w 0x17343a288d5133a 0x941e586bb05fe 0x1bd43a482b70c1a 0xa643a084790e12) (w 0x1cfc3d3884e8533 0x1c243a38611004a 0x90c2f842ff8dea 0x96465283d50a8e)) (q (w 0xbe415882631baa 0x1f140cf80250fba 0x15441de8bfa8797 0x7d467a8b0916f2) (w 0x1fe41e581f91baa 0xbfc262819f1492 0xa6437a87410b8e 0xbfe38487470c22)))) (q (q (q (w 0xad4350849d1ae9 0x226439f43cb8562 0x98c6ea880b0c0e 0x9417b82f503f2) (w 0x215c3e243d58dea 0x11e629785350e7e 0x1bd43a084c51af2 0x145c5678ca49017)) (q (w 0x206617c853f04c6 0x375467a85b70be1 0x13a442b881903f2 0x226439f819f0f8a) (w 0xad4350849d1016 0x1c2401283d50562 0x171c26284790dea 0xf5617f87410532))) (q (q (w 0x22bc228849914a1 0x14945218ad488f3 0x213413a8dd31b16 0xa6417f874308f2) (w 0xbfe38483d50c26 0x17c21eac1951949 0x1a8424e8b2b124e 0x9b417a82b1056a)) (q (w 0x942e48deb0d0a 0x1d1c2fb87090dea 0x1bd223cc29905fe 0x36dc1e5480b9b02) (w 0x17a42f085e71016 0x9b423c85f70dea 0xa6439d87ff0d0a 0xbfc3f187470e12))))) (q (q (q (q (w 0x24e21e5c2990b92 0xf2c17f82990fea 0x12d214cc2990b92 0x12dc1e182ff915e) (w 0xf2c1e487f88797 0x20246e443cb95a6 0x5bc3504479892e 0x367c5bf86850222)) (q (w 0x35a4332815d02b6 0x17866cc86bb1ac2 0x1c222f4cafd0d09 0x1aea2f0c2990bc2) (w 0x1ffe3848d991ac2 0x34c696480b8532 0x1c246cc86bb1033 0x202c33285e90532))) (q (q (w 0x18b22f4c7090dea 0x317c6e4462d8502 0x5bc33286a1092e 0x202e316868502e6) (w 0x1d1c2f481f91b65 0x366435d85e11016 0x17a63a482990e12 0x1994405c3c90f99)) (q (w 0x1a840b781710d0a 0x17a42f0849d0ff2 0x95a14cc2990e12 0x56120818d002a) (w 0x9dc6d28d570dad 0x36922f0c29904e2 0x178418183070432 0xb5c6ab45e18532)))) (q (q (q (w 0xa6413882770dae 0xc1c10c82d68bd3 0x17a614c85e90606 0x21363d488950ec5) (w 0x213e3b785370e69 0x215e2ce85a10ef5 0x316244ac31b09c9 0x146465d48d580f6)) (q (w 0x1d447449278a5e 0xe601c814c933b 0x1d3a521c07b03ed 0x14bc3994a8f8a5e) (w 0x13f42724acf8a6e 0x2c2620788c089fb 0x2ba22f7c5ef0b81 0xc6c5634ae9801a))) (q (q (w 0xd8e0238362962f 0x1d3a595c3531871 0x9ba5c0c6a90212 0x66c6524237846e) (w 0x310e27a85c484df 0x3166004800f1935 0x40a64dc58b0b81 0x5fc5ec4cbb805a)) (q (w 0x33c62cc873497b3 0x1a9a6a9c8c10b81 0x37643a34d6186a6 0x33c322485790ae) (w 0xa1c2c385c09ad3 0x102420880fc850f 0x1cc428c87329aeb 0x2400786989afb)))))))) (q (q (q (q (q (q (q (w 0x16843b34d97801a 0x1b0244cc8990e7e 0x19426d9c6c90b36 0x36d60068009001e) (w 0x305a6e1c5871af5 0xb3c5ef4dd38b42 0x37662c385be859f 0x1d8a6f4c1d515d1)) (q (w 0xb146ab4deb8b3e 0x3400486d89aaf 0x9d45664ded801e 0x6cc52b8594959b) (w 0x165613b818d034e 0x1d2a3efc2770fbd 0x1daa6f7c73b0b46 0x1cea6f8c7490b46))) (q (q (w 0x1a826f9c7530b3a 0x1dda6fac6ad0b3a 0x32926fbc7430b3a 0x24ec2ee4df99bc2) (w 0x245a49dc7490e8e 0x102c21a4dfb8032 0x10e401189069bfb 0x10bc2734dff84be)) (q (w 0x4343aa4e0184a6 0xde42a84e038e06 0x10da702c9ef0fe6 0x166c3804e079572) (w 0x3a40c04e098df2 0x166c3b34e0b81c2 0x167c3bd4e0d8b32 0x47608e847c9c1f)))) (q (q (q (w 0x384633785990ce1 0x384e3bc8cd90ee9 0x1fca703c32b1c0d 0x324c4f089db1ae2) (w 0xcac5488ab90f32 0x68c41a4c93975a 0x6341374d7194c2 0x3834707876884df)) (q (w 0x383e70987769c1b 0xc040c6819b1965 0x1dda709c2770436 0x385e3ba8e158b32) (w 0x1d92678ccf10e6d 0x386e3ba8e198b3e 0x3876397859f0e69 0xcac4f084051475))) (q (q (w 0x388619584369c3f 0x2bbe006800915dd 0x62c10d84f91159 0x2cc416a8db49c47) (w 0x3c0bd8c8c9c4b 0x84216894e9c4f 0x2576067895c9c53 0x2e9a715c9cd1949)) (q (w 0x2e9e3ba876d183e 0x1d9c3b185771445 0x1a32716c7650ed6 0x6cc2704e2f9196) (w 0x168435d4e318336 0x2ccc5e383029c67 0x1d8c2d18740978f 0x38de6bc8bd09c6b))))) (q (q (q (q (w 0x195271cc8cb0e9d 0x168c3a146558222 0x1845b54e3b8eca 0x2f640d18b849c7b) (w 0x28760718a1c8347 0x1dc2033c06717f9 0x15bc1304b858b36 0xfa61f48a348adf)) (q (w 0x217a71fc1211589 0xaac0af485f85aa 0x6e41a64e4184c2 0x21e00980868373) (w 0x22ea1a6c07d1a5d 0x35450c48bb82ae 0xa76012829c9433 0x35724c9c0251325))) (q (q (w 0x129c1c444ab8956 0x1ebe13a87ae8713 0xa2a454c59d1151 0xa24311428b831a) (w 0x6a607381a88c47 0x17aa400c60f1001 0x91400a45eb8802 0x34be18a8da8802b)) (q (w 0x2e9a6aec59b0b65 0x29c45d4ba78b36 0x200629888009177 0x29da253c4a71679) (w 0x3740be4a778686 0x2e9c3b24b3d81c6 0x7455a4ba78eee 0x7645744ab5946a)))) (q (q (q (w 0x19942ce86709b53 0x50610c81409c87 0x20d210cc27116b5 0x57401e892508de) (w 0x20025adc0e702b2 0x24940d14e458a32 0x391e1388c468347 0x392625c89df08b9)) (q (w 0x1bf2725c929079e 0x324437a4e4d9af2 0x57404283069c9f 0x21606982791022) (w 0x1c0a728c10b0d5d 0x121434d4e539af2 0x215c71b4e558dee 0x4c042802c9c6f))) (q (q (w 0x34c656881102ba 0x10423e40858fbe 0x62472bc12502b6 0x117625a845d0802) (w 0x39662d98cd91839 0x1af433381670d0d 0x39760b386589cb7 0x1aba4bbc9770ced)) (q (w 0x1aa272fc6cb02c2 0x34fa730c6c502c2 0x2ef2731c2c50586 0x34fa732c2c50586) (w 0x58472e4e6785a2 0x114c5284e5d92ee 0x347134e69896a 0x1654713c81b0012)))))) (q (q (q (q (q (w 0x39222cac1db0586 0x2b0649484b91582 0x17343818e551195 0x23dc4bc48cb8562) (w 0x5ec5fd48f78972 0x25e6004800d001e 0x39ae352810b0e95 0x5fa736c48d096d)) (q (w 0x14e43994e6f845a 0x1da23c1c7830eca 0x39c638087770f22 0x2e8e2d98e591745) (w 0x1c0c37e8e450df1 0xaec7164e598df6 0x324450f4e2d8ed6 0x1c0c37f86fd0df2))) (q (q (w 0x39d60128e738dea 0x1a5273bcd790e01 0x39e633a86911a12 0x293c3768a231b69) (w 0xac416182c51542 0x288c6bc8e729447 0x39da739c84d10ae 0x215c4268e731cc6)) (q (w 0x1dbc29a87669ce7 0x1dcc29a876a9cf7 0x6660cc88929cfb 0x66273fc4c516f1) (w 0x236e46d889303c6 0x131462e89a11759 0x14c46da49a1833e 0xbbc1388d3b1c6e)))) (q (q (q (w 0x2a4a71bc201040e 0x8041038aab1a62 0x1b5c22087ba9a63 0x34ec40e8a1b1b6a) (w 0xc0c13182711a82 0x288c100820705de 0x2a8250dc9a1040e 0x7e4550cd371c8a)) (q (w 0xb0c69dc2071b6a 0x398c4d08e4583b6 0xc0c161881d040e 0x288a4d0ca1b04f2) (w 0x2684182830704ee 0x38dc73983029343 0x286e4d082071a62 0x1c0c37f8a1f0df9))) (q (q (w 0x38de42686069447 0x288e5118e73804a 0x32ae25c8cab0205 0x10ec5118e730df1) (w 0x92c00a80d71956 0x804106820705ce 0x2ef200ac2790606 0x207469b8a4f18ae)) (q (w 0x215c00a82d11c4a 0x26846988201040e 0x286c13c83030562 0x1da43c88bb8802b) (w 0x286c07680150eee 0x268442b82ef1a62 0x21345d18e0e802b 0x110473c479190ae))))) (q (q (q (q (w 0x12d423f893b1922 0xac473a87910876 0x24ee13b8bc48f23 0x24ec16a87911ce1) (w 0xc1433d89a110ae 0x54183827904c6 0x24ee2628aaa8f23 0x5418382770f22)) (q (w 0x83c33d8bc4802b 0x32a418247918fbe 0x544d0c791042a 0xe7c2c48c6e802b) (w 0x130c2b98cb9118e 0x2c05586f30636 0x3ac4078b8b0b9a 0x96412d81eb033a))) (q (q (w 0x19f463f8c910456 0x9437a8bd10df2 0x1bd62b682588b13 0x15f431c480f833e) (w 0x1bec46583028afb 0x16244928bc69197 0xc1c46582070402 0x1c0c38087bb04c6)) (q (w 0x9437c8e4f0dfa 0x2f422c4c0150b9e 0xc140f8827703ae 0x34c40cf8dd50cf6) (w 0x542e780250b12 0x2a822c4c7a70c0e 0x7e4103820105a2 0x399a3ddc3070606)))) (q (q (q (w 0xc1c18182070402 0x286e16a88129197 0x67c1828ca31785 0x32ea527cd311447) (w 0x17341f88b15062a 0x92c4ae8be90ae6 0x81c181824d0456 0x257613c8307041a)) (q (w 0x36d469f87bb05cd 0x81c100895d103a 0x162413c83070606 0x173c527884d0986) (w 0x236c4224279802a 0x343c5e242e7841e 0x83c173827104ee 0x1eee0d68b1c8b13))) (q (q (w 0x162246dc8ad0332 0x162610788db10be 0x257637d85350df1 0x2a863a585350e99) (w 0x5413c85cf0b11 0x318428182608b13 0x288a281c19f03ea 0x9e42c485cf041e)) (q (w 0xb5446d4015802a 0x173c107884505ce 0xb9e730868e84f3 0xfd22c4ce5f0d29) (w 0x372c1ce48458bd6 0x20747228e629447 0xc0c18382c3040e 0x80469d4905920a))))))) (q (q (q (q (q (q (w 0x213448286069717 0x2072482c5cf1c1a 0x9472c481d9716 0x1be471686a49717) (w 0x2e2c7068e369747 0xd5a5c5c90503f2 0x187c2e9863b08be 0xebc0de81bf09de)) (q (w 0x8d46c2853f0a1e 0x12fc28c890b127e 0x1c043b88d3f0ce2 0x1d7c3bf87770ed2) (w 0x8045c5877b0dd2 0x21340fc8207041a 0x27fc37d41bf920a 0x8d601286ff0dfa))) (q (q (w 0x9540588a3309a9 0x90465282330326 0xac411a860686af 0x1e5211ace0d109a) (w 0x1dac60e84bf06ae 0x21343be87790ee6 0x13b43f643579c1a 0x37e40c984d309de)) (q (w 0x15ec2bc8371037a 0x12fc2ed85df0a22 0x1da438087710a32 0x1ba4393875f0eee) (w 0xac41ab82350ef6 0x2414706884d0602 0x1be20dfc1bf002a 0x1c0c37f86fd17de)))) (q (q (q (w 0x24144268607004a 0x39dc70681bf04c6 0x6fe482884d1c1a 0x97c0748ca3169d) (w 0x395211ac19504b2 0xb541abc5df0b9a 0xac411a8bd106e3 0x14640df881d0602)) (q (w 0x241401287030df6 0x7e44004235802a 0xb441ab43af8a32 0x8d41d783010562) (w 0x1c0c37d8519037e 0x21343038905004a 0x8d46bc86f8846b 0xc0a11ac905109a))) (q (q (w 0xd5e2d385db0562 0x22e424285cd0e95 0x14641ab853e875f 0xc1c2cd876303f2) (w 0x213411a859b0ed6 0x1d942cd8e4c846b 0x2414426823506af 0x8d4138881c846b)) (q (w 0xc14158837089a7 0x2f4428c84d3037e 0x241411a827704e2 0x1bea1b8c84d1af2) (w 0x241442683711af2 0xdc6482884d1ca6 0x1a9418282d515ad 0x1be43b18519075e))))) (q (q (q (q (w 0x134c1b8859b0ed6 0x9dc13881bf120a 0x166c6bc4235846a 0x213411a835686e3) (w 0x173466e4235920a 0x146438086ad1172 0xd5e3bf87770ee2 0x34fc16a8d410609)) (q (w 0xd5c465827104ee 0x6fe48281bf046a 0xc0211ac18d07a9 0x324a180c2d50402) (w 0x2a445b38e07035a 0x1a440b086aa86af 0x317c4958806875f 0x2edc51a43d58786))) (q (q (w 0x15ca269c03d000e 0x8c421c84dd197a 0x20d41f6892f14ba 0x5640ae803d09a6) (w 0x248c5b644d381ce 0x81c6ea44d5886e 0x13b649d84dd84ee 0x6fa277c5cf149d)) (q (w 0x6fe0df84ef09da 0xc62276c2711665 0x13be244848b14aa 0x2f4469f837115ad) (w 0x20d45498b7886e3 0x134c087803d10be 0x2d6c0ac815d04e2 0x1cba2bcce2301ce)))) (q (q (q (w 0x28943c8457b8a6e 0x9dc11a45a7837e 0x224c55487908c3f 0x6fc10785a70c3e) (w 0xf7c6fe85728b4f 0x30642a987b50632 0x149c67a8253049e 0x130c46d8277169a)) (q (w 0x542d385cf04f2 0x2a7a00ac1bf041e 0x308c5e2427987da 0x7c426e8dd504e2) (w 0x6fc1078015033e 0x196a0dfc5cb002b 0x39744bb869702da 0x149e0ce8c7489bb))) (q (q (w 0xdc22d3c10b094d 0x6fc10c88150f6e 0x2f121b8c015109a 0x302467985c70c3e) (w 0x540df8371041e 0x131430f8aaa837f 0x540df85c70b96 0x33cc4308bc486e3)) (q (w 0xdc42e38e13041e 0x7020dfc015037e 0xc6c4c54371845a 0x1ba60e28ae88c77) (w 0x375411682271781 0x56a3c8c19f04b2 0x11c0f9479598ea 0x65465147ed873a)))))) (q (q (q (q (q (w 0x201e11881c09003 0x20c240ec4eb1ab9 0x37453c483181c2 0x224e16682ae90c3) (w 0x232e44e883b0ca1 0x236e13080b114c1 0x241612d82631ab9 0x35a249dc0db1bb5)) (q (w 0x44c34c493f81a6 0x2dfc41a4977823e 0x38453c498b8242 0x2a7e3da83349467) (w 0x1c4438588eb0e0d 0x2aa62e78e0c91d7 0x20fa599c0710c51 0x171c65e4b4d81ba))) (q (q (w 0xc8439a4b8b8ae6 0xc542008d10976f 0xecc02b4bb987ea 0x1c3c29a871080af) (w 0x2c360318b0c9787 0x2f1e32385350da5 0x1c3c38a8c710e21 0x10945db876697d3)) (q (w 0x2ee44834767957a 0x2ee64c88318976f 0x23fa400c20b1001 0x27c41cc831306f2) (w 0x90c12085f097df 0x6540f84c1d8466 0x14e43794c238416 0x2c44dc4c578df2)))) (q (q (q (w 0x31be5ff87069373 0x1bba2bdc57b0ec5 0x5da63ac02519de 0x14e43984c7f839a) (w 0x1b0a2bdc57b0a6a 0x231a648c6c10a6a 0x262a649c045007a 0x7024c5c417024a)) (q (w 0x28c07e4b8b9716 0x32ae25f84769953 0xbd43cbc7971961 0x298400c8b189977) (w 0x1c00285cd0ba2 0x2f260718bc8997b 0xe8266ec19d1979 0x33ce0118b299652))) (q (q (w 0x1f8c49c8b9511c1 0x562687ccdd000a 0xd6c4574d1181c6 0x1af4257872c9a63) (w 0x17ac1f94c6b98d6 0x180420d84d08bd7 0x67403d8b188837 0x12bc3974d3b800a)) (q (w 0x5a43414d418d82 0x33a60038ce89ad3 0x361636284af0e65 0x7d40fb81af0dd1) (w 0x1d2c25486c08dd3 0x1d5425486ca9b97 0x10dc03d897a9bb7 0x343c074832d1262))))) (q (q (q (q (w 0x28d2498ccdd18d6 0x3a40ae801b0ade 0x5722b7c9311a1e 0x24c64988d0f01d2) (w 0x24c44bdc0071569 0x343c0748cdd0ade 0x24c6092898c8adf 0x1ce251ac07d16bd)) (q (w 0x56a55ac6cb095e 0x2e54687c0731926 0x2fb449c87e30ade 0x1b625cac7e31272) (w 0x1b126fcc6450952 0xe626fec74f0952 0x110c2168e0786ce 0x388e020839e9c27))) (q (q (w 0x389634384a90ced 0x388c1ef842f1c0d 0x381e1ef8367085e 0x12e421687ad1255) (w 0x31ac2b780e11bf2 0x8ac5564e2d81ce 0x38de2c289a8955b 0x1e43c681f91945)) (q (w 0x15cc12a82510fd6 0x12d424b840f09ba 0x24ac5568e371106 0xefc1db83b106ce) (w 0x171c2618e071c5a 0x31ac6fc8e250b9e 0x15bc07080e701b6 0x240203cc5cd172a)))) (q (q (q (w 0x1e361d8836707be 0x15cc22484430b2d 0x8c41f68a5d100e 0x2ab61ae8afe8b2f) (w 0x240257fc3df0632 0x165c6fc8aff155a 0x15bc3c685c70986 0x17345ca80791206)) (q (w 0x165c4a888349203 0x15bc48085c70986 0x165e2e68b9500f2 0x241c1f68af51069) (w 0x2e5403c859718d6 0x191203cc56f0b9a 0x1b022cbc7d9095a 0x1b12480c73f095a))) (q (q (w 0x16b24a8c743095a 0x222c45e841b8836 0x221c25684eb0d8e 0x1d3425486c2895b) (w 0x22f654f84369117 0x1cc254fc4af0e69 0x1b1a257c6c3095e 0xf744cb4a9f953e)) (q (w 0x134257fca85155b 0x111c54e44d189d6 0x1d4425486c6953b 0x2a6c1b389b48953) (w 0x287e21d8a1e9c0f 0x221c256874511de 0x201448089511006 0x2412256c5c900f2))))))))) (q (q (q (q (q (q (q (q (w 0x11f401e8835015a 0xe7470983990852 0x15bc2fb892b06b6 0x110c1b384eb0876) (w 0x1ac405687a49007 0xc6c214847d007a 0xd6c1ce8e130732 0x1dec1b3892b097e)) (q (w 0x17f430088030ee2 0x111c48e84430ade 0x2b43d1825a8f4b 0x10a4558803d106a) (w 0xd6c1ce83991c26 0x15bc2fe85f71256 0x307c48e83670876 0x110c2e487a50eee))) (q (q (w 0x4645d145fd888e 0x10a4558803d106a 0xd6c1ce83991c26 0x17442b785f71256) (w 0x24741b385c900f2 0x110c22385fd0ed2 0x12d42fec4ad00f2 0x11b448d84308f47)) (q (w 0x17f43d1848b0912 0x287c4ca44ad895a 0x13ac523851908fe 0x12bc54f8ab5110a) (w 0x17dc2568d411b0a 0x12b62e480790c02 0x33dc48644af9732 0x10c22fec367115e)))) (q (q (q (w 0x11c42fe844916de 0x12bc245848908da 0x12b42e480790ade 0x17f62e48afe895f) (w 0x2434259846d193d 0x2eac2fe831514ee 0x172425684af100a 0x250c12d44ad80f2)) (q (w 0x10ec4fd83f50162 0x3846fc44af8886 0x1f8c2b787ad0872 0x24ac1b3863b18d6) (w 0x12fc257844318d6 0x1f8c6e584a91116 0x12b403c8dfd096a 0x376c523888a8873))) (q (q (w 0x37f421c847f0ff2 0x1f8c6358a9d0952 0x2e6221cc4ad00f2 0x26a47038a85081e) (w 0x2a7421c88830892 0x1e425687e318d6 0x98406982908873 0x6140bd817f17b2)) (q (w 0x12fc20d44a98312 0x191c324857709d6 0x19443ec86b10da6 0x38fc21c441b8fce) (w 0x12be03988ce895b 0x10e42b784ad0836 0x56220dc0790b92 0x180607385fd9316))))) (q (q (q (q (w 0x106e21c856f0836 0x12b44a08b6b0871 0x2504038841b0ade 0x106c21c856f095a) (w 0x106e21c856f0c02 0x22e436644ad9732 0x1b4c34c85190ba2 0x11fc2fb87e70ca2)) (q (w 0x15bc25684af091e 0x10e471f85c90872 0x24c44188834895b 0x15bc25680e70892) (w 0xf3a256c41b0872 0x22bc25c84af94ee 0x49447d85eb193a 0x1e42b78e3f1282))) (q (q (w 0x12b420d85c90872 0xf7424983348bd7 0x39c2248907086e 0x172420d84ad0bd6) (w 0x106e21c80790ade 0x124e21c856f1a1d 0x1fec2498b7f17d9 0x10e46a284390836)) (q (w 0x2edc0578ac48927 0x124c49c80e7120e 0x15bc03c84390836 0x12dc529891c80f3) (w 0x1f8c1de896b0f9e 0x106e03c87e30b92 0x112422184471771 0xe0c25b4439877a)))) (q (q (q (w 0x11241de844711fe 0x1f3c20d80791256 0xd24552441b80f2 0x23c44578a950dce) (w 0x27cc5ce839908e2 0xef42b78da70b92 0x17f2249cb9500f2 0x247a256c0e70ade)) (q (w 0x112449588ff06f2 0x106c0738903077a 0x247a2f5c0790926 0x17ac47884351266) (w 0x106c24980e71206 0x24e220dc079077a 0x1baa249c41b0b92 0x12dc24589730692))) (q (q (w 0x8144cf45eb9272 0x14042dd89410aa2 0x15bc552835f06f2 0x124c40289390bd6) (w 0x154a1afc0790836 0x26e446d85bb03d6 0x374090815f08fa 0xc641af856f1282)) (q (w 0x17442f5845708a2 0x124c40289390b9a 0x1cf21afc0790836 0xc641af800b024a) (w 0x17342f5845108ae 0x106c24988051272 0x17ac22b891d00f2 0x106c49c80790926)))))) (q (q (q (q (q (w 0x395c4a0435f8972 0x20142b784011c7e 0x12d4249c9390912 0x24e41af88090912) (w 0xfaa1afc41b00f2 0x252c37943eb81c2 0x24aa2f5c72d0d3e 0x12e422484471672)) (q (w 0x17de1af8079096e 0x31ac404892b1559 0xf041e3835f0836 0x1e822fec0790bee) (w 0xf0419a85fd01ce 0x106c1af85f7078e 0x12da03cc56f00f2 0x1e440287e310b2))) (q (q (w 0x106e24684ee86bf 0x1224245882100f1 0x357c56045f7896e 0xa622fec5f706be) (w 0x68c562811f04f6 0x19341ce807307ca 0x12e425b85fd08ae 0xd7c2fb87fb0ade)) (q (w 0x179c4f941a380f2 0x253c55c435f8706 0x1e42e684c50972 0xf962b781a31272) (w 0xf9422b84fb15c9 0x12dc24584890632 0xf960d1893900f2 0x17242fbc4ef096d)))) (q (q (q (w 0x1e40d1893907ca 0x2d140c08b668347 0x282a1f2c32b156e 0x17f626281811c16) (w 0x19342fe857f0f31 0x1041f28449088e 0x15bc3f9832b073e 0x10c22fec1a300f2)) (q (w 0x18ee18c832708da 0x12dc24584891256 0x17aa375c1a300f2 0x2d6437b45eb9afa) (w 0x1e8e0cf892e8e7b 0x5640ae803d106a 0x1e9663580e70ade 0x1e40d185fd0dd6))) (q (q (w 0x122445b88048347 0x31ac1e083c70632 0x2d722fec1a3077a 0x10b43e286eb990e) (w 0x131425a84491572 0x173440285fd00f2 0x122431d47ad98d6 0x31ac3d684b10916)) (q (w 0x18ee0d18079100a 0x11244f083dd06cd 0x17f40d184c506ae 0x17023d6c63b00f2) (w 0x13144f083571c02 0x1eb44958e1f086e 0xec403c85fd0656 0x21b23d6c1a30c76))))) (q (q (q (q (w 0x201603c88038086 0x29c410c0ad102d 0xe4423e88050b2e 0x2b8c55c8401072a) (w 0x17f43f180790ade 0x12d431d81a306ce 0x2f4a1c8c7ad098a 0x1e455b89e10fde)) (q (w 0x1f8a2cbc1a30962 0x18ec0d185970fde 0xf7c4f043918722 0x1e41b3892b0b2f) (w 0xe440d1863b0762 0x12b41c8c3911b5e 0x17f63d28078895b 0xcac3d044ad895a))) (q (q (w 0x1e407384ad0762 0x11f2256c3910346 0x1e741f98941024a 0x68c2b784931c7e) (w 0x12d425689390722 0xd1419d8cea8927 0x124c24584890632 0x12b40d180791272)) (q (w 0x96464384e08927 0x11741ca82330f2a 0xc6422984510f32 0x1e41de84ad0ade) (w 0x174424983b1076e 0xe440d18e3f098a 0x9be6ef826e8467 0xedc31782330969)))) (q (q (q (w 0x8ce0d184930762 0xe4403c807313cd 0x1e8c3ec445d8926 0x1e43fd856f08ba) (w 0x8ce1c884ad0466 0x17f449c445d8b9a 0x39c3c6449388ba 0xa645cc8a4e895b)) (q (w 0x173c24983bd095a 0x11743fd82330346 0x293a2b7c0790722 0xa641b3840f13d2) (w 0x12c424983bd095a 0x11743fd85cf0ade 0x1e40d183910466 0x1fcc1bb89ee80f3))) (q (q (w 0xe0c3f988fe8347 0x352c451423386ee 0x117628c89a28723 0x100c20789e11145) (w 0x12b60b886568927 0x12da2b7c10f0181 0x5cc32c45fd926e 0x12b433a462f82de)) (q (w 0x18ee0028364895b 0x2eb23cac0d111c1 0x10ca3cec17b030a 0x77402a43298652) (w 0x4202ac091012a 0x2db43c0409582e6 0x1e962f185bc8f43 0x29b23d6ca3b067e))))))) (q (q (q (q (q (q (w 0x353438147e389ea 0x1fbe34d86fb0dfa 0x15ca3fdc44b0969 0x1942402c403081e) (w 0x12d242cc11f0246 0x11242494883960a 0x221649b857e8927 0x23ea443c33b0861)) (q (w 0x91c061488b8246 0x2df245bc0fd0202 0x233e61e813101be 0x12b2470c7b50631) (w 0xf45fe44ad8c5e 0x2ff445d88e08c5f 0xdf40a888cf092e 0x181e03c86069177))) (q (q (w 0x233e30786090ef1 0x1dcc39c84a70ea9 0x171c31788ba91c3 0x10c2317c4b90b9e) (w 0xd1419d85bd0ac6 0x22ee72887548ac7 0x23be56785330ed9 0x1c0c34d84f30df9)) (q (w 0x882480c6f70df6 0x38e43a6490583ba 0x18be3178c3e9263 0x1e447084651261) (w 0x24e64fc869a9263 0x1bdc37986fb0e06 0x69431049418d66 0x2c0c0e684cd0c82)))) (q (q (q (w 0x17741fe83db10de 0x6421b43fd85ea 0x22ec4704641803a 0x1c443dc871891c3) (w 0x250e389869d0e16 0x1a7c35184a70d4d 0x2da45b282bb129f 0x1a5c3dc86c492a3)) (q (w 0xff23dcc6bd0d86 0x24c46588175013e 0xff643b860d16ca 0x1a6a498c7b916d2) (w 0x1bdc37986fb12e2 0x183445f496b8d66 0x24c44a148bf90ee 0x1ce42f687549263))) (q (q (w 0x129a4cac6cb0ee6 0x1ae4361899f98a2 0x182c3bb49a38d7a 0x941fe49e78c12) (w 0x1e44f381be87fb 0x5ac0b2865893df 0x1ce463e867293e7 0x1644ac4a0b8ee6)) (q (w 0x256603c88ef071a 0x17ae2f5860b0e65 0xff40dd894312b2 0x26543dc8b6912a2) (w 0x1a34503868687fb 0x25663dc816105ce 0x1c2c38883890e0d 0x7c40fc820f10de))))) (q (q (q (q (w 0x268c4a881bb033e 0x25462e783a312d6 0x13744a88a0b0d95 0x13761d185c7079a) (w 0x182c5b48959129d 0xff42c482e70f72 0x25ac06d84dd079e 0x265c21884350636)) (q (w 0x248c61e83a30806 0x11fc20b84a30972 0x18bc2e785c70aaa 0x125c40484b887fb) (w 0x196c5ac86b489bb 0x1e44d645898d8a 0x253e02f86728f73 0x254639b859b0e5d))) (q (q (w 0x1c1c34181ff15f9 0x256639986630e6e 0x1dc43b682b70a3d 0xd4c36f87590e22) (w 0x943dc84c7061a 0x1d3c5ac870a898f 0x131e4ac84c70cce 0x162435a81730ced)) (q (w 0x158c32d81bf01b6 0x2c1462f860b0f6a 0x162603c84970d8a 0xf4426387b91cb5) (w 0x158c21880db13de 0xf3c19c833b0f6a 0x11fc25c858918be 0xff426e849b092e)))) (q (q (q (w 0x171c23f89950c5e 0x137c70444c78c5e 0x27bc2b58c7519ce 0xd1419d85630862) (w 0x137437e860b0972 0x1bcc37d8703160a 0x18bc1fe84c70dee 0x218a1fec5cf0b8e)) (q (w 0x190419a44c780f2 0x158e0738629086e 0x1ef2231c07908c5 0xb446dc456b804a) (w 0x18be136856a8b13 0x112c30687370d06 0x1ef639c87070892 0x151c47f84d316b5))) (q (q (w 0x111c4b988a1160a 0x173c2e384b10892 0x1c2a431c3fd09a7 0x1c424acc755117e) (w 0x25644cf8773117e 0x11fc2588447160a 0x171c1fe87bd10c6 0x37c0728698917f)) (q (w 0x41408581591056 0x2c1423f8959894e 0x21dc4fa496b888e 0x1dfc34a8b0510aa) (w 0x1a8a4cac7790e32 0x2c1442585191172 0x11fc4b587550e9e 0x18ba45cc4470892)))))) (q (q (q (q (q (w 0x1c443b8868d1096 0x112422588b90ee6 0xff43de83fd0b8e 0x24c2317c8bf0b8e) (w 0x265423f8b05004a 0x11242258447004a 0xff42e38555082e 0x1a7a317c8bf0c5e)) (q (w 0x111c582868302de 0x1a9a3dec7070896 0x5bc35148b982de 0x24c64ac88bf8d0e) (w 0x11fc498849b0631 0x24c6223844b0812 0x22e24accb051285 0x2564498868d160a))) (q (q (w 0x171c431844b088e 0x218e1fe862f0f7a 0x22e635e81650d45 0x58435a4931933e) (w 0x1a9a4acc69d0cfe 0x256449886c302ca 0x11fc2258447160a 0x5a433a47bd8f7a)) (q (w 0x18bc43187bc9263 0x1e44ec462f87fa 0x1d5445d84a68f7b 0x86c2bc850690c7) (w 0x112422389731142 0x15e62e785c70962 0x1ce245dc62f07fa 0x27bc43145eb8bd6)))) (q (q (q (w 0x25ae4f7877290c7 0x111c58285eb10c6 0x171c45d847f0892 0x218e31783fd0b9e) (w 0xff4258820f1141 0x17b436548bb8c5e 0x17ac4b589ef0eaa 0x11fc2248447160a)) (q (w 0xff42e785c71176 0x1fba2f5c8630c5e 0x11fc2238b0509a6 0x1bbc1fe85cf0b8e) (w 0x24e2269c5cf0bd6 0x1e144b98349160a 0x1bcc37d86f707fa 0x17ac35985c70e06))) (q (q (w 0x1fba269c5cf09a6 0x11fc37784d30c2a 0x173c2f585c707fa 0x1c0c22489ee89a7) (w 0x15e62e785c70af2 0x15e42238b051281 0x171c1fe85eb09a6 0x1e46bc43fd8b9e)) (q (w 0x15e66bb855089a7 0x1c422f5c21b189d 0x1cb22f6c7070a6e 0x21a2317c74d0a6e) (w 0x14e438747ef86fa 0x166c38748638e0e 0x23bc39848698e2e 0xf2425c48bb959e))))) (q (q (q (q (w 0x182c30687129273 0x25ae467877e9283 0x1d92498c1651261 0x81c62749958b36) (w 0x119603c8464933f 0x1cda4d1cb850ec5 0x1c2a4d6c7070c22 0x1c4a4ecc7530c22)) (q (w 0x24242ac85518f6 0x292c5ae49f580c2 0x26564ca8776940f 0x1fe2505c2b51b01) (w 0xeec3894a1f888e 0x1dfc30887188777 0x25c4365484b9096 0x291e39c86af0ee6))) (q (q (w 0x24c433b816f0d2d 0x3534362493192b2 0x277620189dc92b3 0x1c2a4b5c9e712d5) (w 0x1bf24f3c7550c1a 0x27e435a4a4b9a9a 0x2a760d08b0a949f 0x12e254fc1f91111)) (q (w 0x65c27e4aad8896 0xcc40d084e6832f 0x25045da871889fb 0x1a744b887109283) (w 0x2ac60ff888892e3 0x2ad634b81710cb5 0x2ad255bc9fb04b5 0x12e41e689f393e6)))) (q (q (q (w 0x265c4ee8c82956b 0x14dc3b84ac187fa 0x14dc3b94acf8e6e 0x18544ed4ae58e72) (w 0x3840be4afd960a 0x107a57fc26119ae 0x1e4233441f80f2 0x109603c842488cf)) (q (w 0x108a213c079084d 0x1e4234442380f2 0x108603c842088d3 0xe321c5c0790715) (w 0x1e41c7438d80f2 0x275603c89d4871f 0x2582585c07919b1 0x1e4532496180f2))) (q (q (w 0x2ce603c8ce094cb 0x3682507c079141d 0x1e44f64b5b80f2 0x2dae03c8e0e93db) (w 0x6fa52dc07914b5 0x1e400a41bf80f2 0x23ae03c88ea802b 0x303a03cc0790ecd)) (q (w 0x14d430347678032 0x16c02e800296db 0xd4c371838f074e 0xde450940038642) (w 0x16e1de8551134a 0x119a02ec10908cd 0x2b744574379869e 0x12dc1de87cf0892)))))))) (q (q (q (q (q (q (q (w 0x2b2c4784a13877a 0x115c5d484ff14e6 0x2b2a509c3bd1426 0x2ea425984ff08ae) (w 0x31c12d4acb88ae 0x76c5de824100f2 0x14042da85bb0be2 0x15342a889e30ea2)) (q (w 0x10ec45785230b92 0x1fe44d58745136a 0x1e650985f31596 0x174a120c9371581) (w 0x2ef42dd83030586 0xe0c10d82150a9a 0x22bc22b88a1123a 0x183438a84b9096e))) (q (q (w 0x2ef203cc0790efa 0x2b062f5885f0b12 0x2b2e1c5805903e5 0x9141a98bbd03ae) (w 0x152c2e485f10ea2 0x16f44ab85c1131e 0x17d43fc858b0ede 0xf1c1d18a130e6a)) (q (w 0x284e03c880908a2 0x1df43068d0b0e29 0x14045734add9426 0x2a661428a9895cf) (w 0x2a645de821515b9 0x1e4404845115ce 0x284c3be860d0e2a 0x284e1a9838e80f3)))) (q (q (q (w 0x1c2254cc5f30845 0x2a5256ec7490c1a 0x2dbe22483bd1a62 0x2df633f860d0d29) (w 0x2e163b5860d0e1d 0x85613d8215060d 0x15ca5cac22b1035 0x8545ca8ab7956e)) (q (w 0x173413d85bf0a02 0x1ef624287bc842b 0x18343834b9586a6 0x183435a4b998e72) (w 0x59c3304ba38d96 0x291c30689709757 0x1c1a4b8cba31732 0x1ef42d3834f134a))) (q (q (w 0x26940028b9a8b4f 0x169c37747bd9916 0x169e38c87110d3a 0x169c30688e10e05) (w 0x2c142e78a050f7a 0x279c515847f00f2 0x238627f89728b4f 0x169a523c60d0ee5)) (q (w 0x169e4698a2b11c2 0x5645cf80ad0261 0xb8c128897102ba 0x130c40285cf047e) (w 0x255c2e0898f0a96 0x2c142c289f70b7a 0xf1c1de84b11012 0x11fc03c89e70b4e))))) (q (q (q (q (w 0x183437642e39456 0x2ea40d781df17be 0x17142c383c71a5e 0x24dc22b84ff0b7a) (w 0xb8e515807905c6 0x28ac2e383c711c1 0x2f3c4f445a780f2 0x217c03c85c705c6)) (q (w 0x1bb603c85c705c6 0x206c4028b051879 0x169c57386ed1526 0x28ac2e382e31b56) (w 0x169e03c85cd00f2 0x25cc26185b50429 0x1e42e382e3140a 0x85651585a70962))) (q (q (w 0x12d22d3c9370965 0x17bc25946ed926e 0xc841eb84268bdf 0x255e24284c6900b) (w 0x25c61eb835319bd 0x19ba4c7c5cb0ef9 0x364c3554ae79562 0x2e7e2f988b09737)) (q (w 0x135625a840309a9 0x271c6218249177d 0x2ed624689089753 0x2efe25a84b90ff2) (w 0x2bf25e9c31b0711 0x2ff625a8afd891e 0x1922607c4c509f9 0x2e840ae80e501be)))) (q (q (q (w 0x37e06f815c81cb 0x13d460fc4c50f89 0x22642248bbe987b 0x27742bf4bbf987a) (w 0x2efc53983bd1012 0x12e461e88990892 0x2efe61e88990892 0xd9a61ec7f90721)) (q (w 0x12d425c83b70926 0x1e2a61fcbbf0892 0x17040b1871504c6 0x125c20786ab13d2) (w 0xefc1b384b50cde 0x1dd42ff85f315c6 0x37943e54497977e 0x33423e5c2c1114e))) (q (q (w 0x39942ee86ff0472 0x1c54551828b0562 0x28bc1e983d90f96 0x1aac48e83af0ea2) (w 0x1df423f845708b6 0x2b4c25b84b91b92 0x16942ff85f3092e 0xa2e4c7887a8473)) (q (w 0x33fa1e9cde705ed 0x226224bc1d5098a 0x1b1c61f87450472 0x1f2e2748b428473) (w 0x1f2c60f498f8b8a 0x1cd45df87750cde 0x259444b47cb8472 0x170412c80e10406)))))) (q (q (q (q (q (w 0x2a040cf8b5d1baa 0x2bfc0708b7a912f 0x2b4e65181f10c92 0x225c10182751779) (w 0x29345408ad30f96 0x17023e5c19f0892 0x2fea44bc275192e 0x80c54e8a4d898a)) (q (w 0x1446887669687 0x96422d822701d6 0x187444b8b5d1baa 0x23463e5819f04ea) (w 0x2ef413f82091ba9 0xcca5a1c19f1686 0x65c22b8b5d0042 0x29320cbca8104fe))) (q (q (w 0x2d746ea81d50ece 0x98c5584a4d833e 0x19bc0cb8bbd149a 0x17cc3e588d11686) (w 0x8e43638bbf0eea 0x225c1018bbc8f97 0xa0422d8abb1baa 0x5a40b586910cde)) (q (w 0x1f2e363819f0f96 0x2eec1218a090b7d 0x37546528c8d03f2 0x9ec2f98791033e) (w 0x76c5de47918e2a 0x9ec0a08aa3060e 0x8e43c8873491a3 0x1e463e58bbf0eea)))) (q (q (q (w 0x1574163861f0a09 0x28b413d85ef14fa 0x11b44d542c793d2 0xb1c69e8505068a) (w 0x26e41fa8a2d177e 0x11244f4840504f6 0x8e45168c9f1132 0xb1e3c888990892)) (q (w 0x272c2c685cb1949 0x17142e0855d150a 0x1df445886aa8bdf 0xcfc51d848d091e) (w 0x17bc4d5847f187a 0x17142ba8c9f080a 0x8e45df85f30b82 0x1c543c888990892))) (q (q (w 0x229c35545ef858e 0x28ec2e4848f0efa 0x5a413185ff067e 0x1b1c2f782810d22) (w 0x30f418a82c70e2a 0x2efc3c888990892 0x16f42f18a6e8c3f 0x1e4444c84490c3e)) (q (w 0x17cc1e48ae68bc7 0x317c3c5866e8c3f 0x187c4e889a9080a 0x1a440b485e31356) (w 0x1c542f782630502 0x8e43c88899058e 0x1dd42ff85f30d8e 0x49c5304239977e))))) (q (q (q (q (w 0xcd4057802307ea 0x26a420283670ac6 0x10d421b8bbf0f6a 0x2264224823901ce) (w 0xb1e44c84490972 0x39c19ac4d50869 0x135616382390892 0x1dd42ff85f30f15)) (q (w 0x98c5168715177e 0x287419945638b8a 0x5cc2b145e39272 0x135411c85e30cde) (w 0xa043488a2d0e2a 0x158e163886b0b8a 0x1a422f1cd2d0471 0x98c14082f902e6))) (q (q (w 0x2d740ff85ff0be6 0x2a9c4f445ef8cde 0x158c2f185ef0e2a 0x158e1638bbf0eea) (w 0x158c1638bbf0dd5 0x17be2628a6c8bc7 0x158c16385e309aa 0x23ec03088028ac7)) (q (w 0x38c06e8649058e 0x229443645e38472 0x67c0cb80711946 0xb1c5df82ef0bc6) (w 0x38c06e864909aa 0x1b420cbc2390ac6 0x13566268cfb0786 0x2a8c2b1c61b060d)))) (q (q (q (w 0xb1c0cb871504f6 0x3744018648832f 0xb1c0ae815b01c6 0x8e40cb807d0472) (w 0x328c24b886c832f 0x49c4bd4239833e 0xf43d186491ae2 0x39c706815d02b2)) (q (w 0x377a163c19710ae 0x98447c8965098a 0x328a24bc19f16ba 0x3a40708649153e) (w 0x1a44136819f092e 0x1c540b58e0d0ef6 0x17cc0cb8857037e 0x2c722f1c2c70d8e))) (q (q (w 0x186e6ea819f11f2 0x38342ff82f903f2 0x9b416386c702d6 0x17cc0df87150d22) (w 0xcd230fc1970ef6 0x187a19ac0db0896 0xcd40cb8e110bc6 0x178e0cb88571c1a)) (q (w 0x65c42b83351c19 0x65c0cf8e0c866b 0xbd4453828a8c3f 0x5a435585ff0be6) (w 0x1c5413682c70d8e 0x65c3bd85f3037e 0x383457e84b68517 0x1a44145819710ae))))))) (q (q (q (q (q (w 0x1904569428b866a 0xa2c62f80890886 0x187c0cb88570bc6 0x17fc47982f88113) (w 0x9b416386c702d2 0x6fc38a83350d22 0x187c0cb877b0be6 0x8a40e040898112)) (q (w 0x7060708890832f 0x299a145c0e915f1 0x10b42e242c7872a 0x178e5ba8504866b) (w 0x8d230fc22d1aa1 0x325c6bd46d1835e 0x2c075479184ea 0x172c55247a3800a))) (q (q (w 0x1f2e2928b368f6b 0xd022c5c58b138d 0x181a0efc9e303be 0x33432448038112) (w 0xa0c5de489181a2 0x1e1404b42838512 0x182c303409781fa 0x229630786068513)) (q (w 0x87c1e688a1096d 0x1cd429986069163 0x274630781be9373 0x22bc3bd88b10eea) (w 0x1bfa458c9fd1b22 0x233c0df49e989a6 0x37243bd849d0a76 0x2e8462248cf896e)))) (q (q (q (w 0x2ef253ec07d02ba 0x162650d8589133e 0x267e1a18a7d1c95 0x1dc1c0856f0c91) (w 0x394495844300e2 0x59c3638589133e 0x14ec34888b10cde 0x1dea072c8cf0f0a)) (q (w 0x1f7c5de456f914a 0x24a4206805305a2 0x2b0442f857f14a2 0x14e45880e50eea) (w 0x6fa10dc21b1141 0x12742c4c77d0c12 0x1dd4560877b00a6 0x28b40df405381ca))) (q (q (w 0x1df41a287750c16 0x12e424e8b0509ba 0x27a2029c053096a 0x22414283030586) (w 0x19bc0df88d10a66 0x14c34886ab02da 0xf2c3be40e58e6a 0xf2e307860b0ef6)) (q (w 0x22bc1bb8385002d 0xefc6c68b2f037e 0x1b1c1e580e500da 0x1aac0b6866f075e) (w 0x23da00bc69100a6 0x12e410d8bbd03c2 0xf346e68a3f0cf6 0x19bc00b8775043e))))) (q (q (q (w 0x1a4402986ab02da 0x1fe42c4877a802f 0x32b425c84b708b6 0x1c45874053802e) (w 0x58c04286c681cb 0x114c25a8b050d56 0x14c1e688090cde 0x15ba029c017195a)) (q (w 0x2240298775051a 0x26e21c2c0170bb2 0x1dec30785d90112 0x14c3ba8017051a) (w 0x19244b68ca8875f 0x21c1d787950762 0x5740ac803d002e 0x247c39a43af8316))) (w 0x12dc32683850a66 0x14c3ba84b90f9a 0x1c2c3af002e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,149742021958992351863936548954799769665553),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,138555109679232),(11,1089977222897221665),(18,516155),(28,66497856824778177679360139),(40,10603716638),(41,1090003613927751713),(42,62871669594184056575180936),(43,72845492303143909704466573),(45,72846267115957694573904048),(46,414381198463459357),(51,118208171491473),(60,1121529364296507506),(65,4464630029828476837910),(66,132504104460441),(67,114910240563337),(68,16241320050),(69,990895283994075281),(74,44131105699797613446176793),(75,547222695745580433061920735368),(96,66498742214450520209424524),(111,118208171499662),(114,1085462629361901707),(121,66498926681891257304948876),(142,8117553796212875042955),(149,8043492070650799120522),(150,981886983952629915),(151,116562259992776),(158,954867036932235413),(159,121508115734677),(160,12953395345),(161,8154433764214355206280),(165,8375384821547146109007),(187,34458075442046894512341010),(188,194621209362531),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(200,15906513073),(203,118209849499795),(204,76171477306276163790143656),(209,8523391177432659263695),(212,968371786554097694),(213,900811744359817350),(218,900821639964467334),(220,128103306305670),(223,16644579456),(224,118761685950611),(225,262473513392650549699564290058),(229,102266125508746),(239,1121528813870252205),(242,599232498078454510056362098718),(253,123616834470152191827386402),(254,6530723924975274524776),(266,136905371951218),(267,8892294512816187121750),(268,16980123829),(269,8892326058356624597161),(274,1378164161628233746),(281,614091105420609666620350636232),(282,133053390717097),(283,297135834677140163880982691864),(284,616567288431683654422122053771),(285,19940793260981850140194676532354359330),(288,8486497688185728516296),(311,1089998118584795305),(316,1094501717474140307),(321,8929093428119875035250),(323,1121529912375025817),(324,563014832191553598),(325,118761685901447),(331,32989308665898),(332,117660630597718),(333,8596934904364990783586),(334,32438948806682),(345,4722659249284574347289),(355,616566985167103000096475029647),(359,76471642491632745759178816),(363,9335016377732847435862),(366,9335151509361906786461),(368,4058770143805837008938),(369,9298280541960866373746),(370,563013732679901244),(371,8855148809893817745441),(372,7600851283172822016144),(374,1085481871889268902),(383,16711909580),(384,106115221528733),(392,282280555275775397087943393298),(404,7969961829224621981831),(410,9187523502031762817175),(416,1121528813870252208),(422,113809252540446),(424,2028466290842674116885172300431366),(426,127007620407462),(427,74962330121229603585056975),(428,12175328513094859710474),(431,1085497817895248080),(433,130305953980587),(435,14228791503),(440,118210050850963),(444,111606604980250),(450,599221316510994976338166562849),(452,481935193277063238),(453,495439944778072078),(454,495439944778039310),(455,495439394686681102),(456,623997044361407791259945992392),(457,1035947225669755014),(459,66499000698578623949652111),(461,1974465),(466,563012082808250445),(474,116562259992721),(477,8855301932278463569979),(482,132505379938449),(489,8522972258544405413920),(490,118211526967441),(493,12470512451469814947858),(498,8523368657784717525126),(500,1094495120403849351),(501,8486488680436113498246),(510,1094496220117393614),(525,132506655105243),(527,531473140380483654),(528,396364601467912214),(529,531473140380483606),(530,531473140380385302),(531,531472590289027094),(540,9335137995265630986447),(551,7933005262641651941512),(558,9039481125597044629596),(560,15503655090),(561,50583642456138),(562,50583642456090),(563,50583642390554),(564,50033282596890),(565,684627416971264024),(567,12349202567),(569,869298644482130088),(571,4612231018861204095058),(572,136905372704925),(584,121510733349021),(585,75264487703579776154984648),(587,74962330080675763844219030),(591,139103053611165),(592,4722929499351238410332),(593,1135028616763613340),(594,517964540790104138),(595,481935743771074586),(596,9150449839109366169734),(597,463918595744325646),(598,702645114417717281),(599,623997044361407779714067169424),(608,797205857883873336),(609,1884387),(610,1982691),(611,481935743771099215),(612,2454431560583041301546289728946210),(616,36574249303446723677143110),(617,70376663924795),(618,343046003027122520162299308195370717249675),(630,12953493661),(631,1135039612752470235),(632,114363102224523),(633,4612194984015260295197),(638,127008761372807),(641,133606166364295),(654,8523413693231168561286),(655,170161290326065379612711287315088955375650),(656,37783396267791064020287513),(659,120407731724443),(672,4722875449006535335984),(686,136903225057464),(689,127006546567352),(692,8597218681173321253006),(693,4722929468561154310176),(695,74962329571726120031469630),(700,72846488431801645016768544),(701,15436726383),(702,1010196855453372303454191026242),(703,16175038679),(704,13724918087124272185396),(709,9335174030110903435477),(713,1117027414004408500),(714,9298280515572386455729),(715,8966158070098450620623),(723,120411020460232),(724,38690238458687544080433209),(726,544999334170386520),(728,9187455916698049331334),(748,12416393279),(752,963872585375948886),(753,8855486620552029077654),(754,139104932995265),(756,1139528365952344150),(757,136905372475561),(758,113262583472192),(759,8929269093797130322126),(763,1135039612752453840),(766,14698545352),(768,120410952949894),(770,9298280542513306992820),(771,70376663924798),(778,121510599254173),(779,15089887040847405711394),(780,3318029),(781,9150625497639460143256),(782,101167217819795),(783,846779545692643475),(784,14794739135668052885538),(785,118760209195161),(786,864778549428609088),(787,127008022921375),(788,118208171557006),(790,2039961),(791,119860592762970),(792,80273610948675),(793,14497259731),(794,3285347),(795,297140974714950986839901093940),(796,15052993570294320398402),(797,119860459298951),(799,3187027),(800,118761685377159),(801,12876277769596593307714),(802,711649014735487006),(803,1035908187906162790),(804,1089951383434608754),(806,121510599155912),(808,1080944184179867760),(809,616567892008640794358029500486),(810,113810125070475),(814,66800715536541482602315915),(829,12953493680),(844,702641815480746012),(856,1116972981198831736),(863,8929309626193575100575),(870,837749804301860922),(872,133053390659753),(873,80273610948714),(874,927821796849270862),(875,963869287847886934),(876,981864992377716826),(878,963884683359748235),(880,517964540790104090),(881,3948067152569081397327),(883,76171477306276165937881288),(884,842274847224807566),(885,1080992019177480342),(886,14698610888),(890,133605897994406),(926,539798076791232854780308357137),(947,11409744007),(960,1094495120471548102),(961,131956832059503),(962,14832836817),(963,113813011112078),(964,4464607518978239905862),(965,38689795484596856347164689),(966,1094492920978464918),(967,8486484160886587252763),(968,1121528813870031014),(969,6161744005855139651682),(971,675572933414297626),(972,9150666051479267770566),(973,972895730972352647),(974,74962256293718157952106630),(975,136904432885932),(976,73450766923757856256327884),(977,963857191877664907),(978,1139547610493460696),(979,136354878636151),(980,131956831281259),(981,113812742217870),(982,5132066197011603266104679483474121),(983,136904768397462),(984,132506722082992),(985,109962371203209),(986,1085495067505418427),(987,1581225),(988,414381199000559647),(989,1049440979571277993),(990,69521389070624137638699208),(991,995401079087382592),(992,1121528814205984944),(993,1040449725315334286),(994,15571149026),(995,136905372786914),(996,8338793078423387160640),(997,1139543210836074669),(998,13960290457),(999,16175005903),(1000,118208171548814),(1001,118208171557017),(1002,10671571097),(1003,13892837530),(1004,963850593868234838),(1005,9297875165764312416380),(1006,4722659249834732945440),(1007,16174817449),(1008,16175005897),(1009,75264524642109967430238414),(1010,132506990534832),(1011,1134987379708313724),(1012,864771402066083904),(1013,9298028310144627409052),(1014,936862533758861451),(1015,132505983885488),(1016,16980312271),(1017,1040449725382910154),(1018,16980582607),(1019,16980238489),(1020,16980353224),(1021,14765711513),(1022,562985691508981786),(1023,963875879145185297),(1024,16174620811),(1025,1089941486219149374),(1026,35667554893689309088047126),(1027,133605092688019),(1028,16174973137),(1029,13490135185),(1030,1135043459901522039),(1031,133606166782136),(1032,106113543643272),(1033,12953551021),(1034,16980123821),(1035,15503605910),(1036,10671562897),(1037,98968060395688),(1038,4722911480553876947000),(1039,14315123807345938333762),(1040,127003996110995),(1041,1117010367815278650),(1042,1117010365936230430),(1043,1080977170870689822),(1044,846779546632274067),(1045,10671571083),(1046,87421510426771),(1047,102815008759955),(1048,120411020517523),(1049,7084265876919165763648),(1050,82473171107974),(1051,842260551895662682),(1052,87421510402187),(1053,102815008735371),(1054,7084252354570109820987),(1055,113810125045910),(1056,1117025761380720704),(1057,1089988770453708864),(1058,73148867505741176723619984),(1059,139104396050625),(1060,1134993976173994014),(1061,138555109671041),(1062,16108011631),(1063,133054732320879),(1064,1117010363989803073),(1065,1139547611231748312),(1066,136355549544577),(1067,136355683942519),(1068,8855279415932480438384),(1069,132506654916777),(1070,16711688345),(1072,102815478571155),(1073,1035941176878686272),(1074,869293695404597387),(1075,131951999442974),(1076,1117019164310954048),(1077,15571148998),(1078,15503540366),(1079,562985691509030944),(1080,1035941174596984862),(1081,8929260079443331440723),(1082,113260301770782),(1083,1134992872366907451),(1084,8486340029205837258813),(1085,8929061886975671803965),(1086,102815478431883),(1087,864793938631483456),(1088,132505044099238),(1089,14497153181),(1090,132505849749704),(1091,972895731106586825),(1092,4722659247634971361311),(1093,102815008694411),(1094,102816149520523),(1095,113812004274315),(1096,8928940288138948984946),(1097,6899884019420209848474),(1098,127558852329543),(1099,136903694655654),(1100,133056343752823),(1101,8486340030308973068315),(1102,102816686530707),(1103,102816686481555),(1104,1085489020795486384),(1105,9187577558973267247304),(1107,4611978786491785805853),(1108,4722911482202070384665),(1109,4612194985665601749034),(1110,1135039612819210412),(1111,16711885004),(1113,4722929496602325114972),(1114,14497251528),(1115,65289816381322892860866696),(1116,8043492070646436339745),(1117,16107815023),(1118,69521204589669852747317382),(1119,8043483061248158343201),(1120,1135041810500378803),(1121,4169256928722756698144),(1122,4722929496600848326685),(1123,8486466158039661658246),(1124,563016481593065532),(1125,72542449087911070532681840),(1126,114363102060679),(1129,16711868624),(1130,127007485984903),(1131,6530723898583773806624),(1132,569510450753863020395029332010),(1133,1089987120783999126),(1134,132505379938511),(1135,4612194985665601798224),(1136,9298280541962813178057),(1137,38688024583653332080656413),(1138,4612203982418153299997),(1139,12684992654),(1140,11409891470),(1141,8043708263219222544410),(1142,1085497268072218825),(1143,131955220668495),(1144,132505916866767),(1145,11141234737),(1146,69520872296045255733624966),(1148,1116998273120706712),(1149,87421510361227),(1150,53803508475481220155785302),(1151,9150670557827942711496),(1152,76171182054764002408931386),(1153,118211393167510),(1154,8855301943827094438029),(1155,8486470663288824971398),(1156,1089990971021205705),(1157,563012083009585200),(1158,9298280542513307254996),(1159,941366134459727936),(1160,120409408667706),(1161,995415378779332754),(1162,1040449725315760270),(1163,133603213492374),(1164,2434178864865468816020628893401122),(1165,968390482010407111),(1166,121510733488328),(1167,114363102478495),(1168,1085485721589465289),(1169,1769677),(1170,12349333651),(1171,4612194984014522097681),(1173,14564384972),(1174,7084401006900703273116),(1175,11141374099),(1176,864778000343957537),(1177,121510196502728),(1178,8154429270512010625174),(1179,14832853192),(1180,14497161361),(1181,689133765377704022),(1182,87421577486478),(1183,689133765377703966),(1184,138554572800129),(1185,76171182054767300943806523),(1186,12953518253),(1187,1802441),(1188,1080981022584717456),(1189,4722929492202801815581),(1190,38690090857706758429335614),(1191,9297807599670978142223),(1192,1117019165250478158),(1193,1094495120471548054),(1194,4722659249284238778385),(1195,4612167953620799184925),(1196,594258976039025263973394268189),(1197,4612095881731566354463),(1198,126456320352314),(1199,14765629585),(1200,576527280475324478),(1201,136903627784342),(1202,102816351092904),(1203,138554371711148),(1204,563012083009732682),(1205,138555110064257),(1206,14564294809),(1207,4888575734110755161662079082168345),(1208,4243233072696968011855),(1209,1135039612819579088),(1210,481939042305957930),(1211,6899798441129537486876),(1212,69823804974949733592563880),(1213,8929206034601757237383),(1214,114363102093451),(1215,936862535235395729),(1216,14698143883),(1217,4612231017210392879133),(1218,132506655146153),(1219,8596714223584733315142),(1220,38690238422653799192395824),(1221,986406526565703814),(1222,932332544376094859),(1223,75263602093174967797030929),(1224,76473708761179823231574216),(1225,562999985160208413),(1226,1117024664419229808),(1227,8486475169637500305608),(1228,114363102478471),(1229,136905573990553),(1230,113810863366283),(1232,16644972737),(1233,136354877857898),(1234,8486466158589753508040),(1235,13356171399),(1236,9187577558973267239112),(1237,136903963369680),(1238,1117005970171502670),(1239,75264487744112722557165768),(1240,4243215057748501389391),(1241,15906570445),(1242,139102718132424),(1243,97318121816214),(1244,73147612721769064545787966),(1245,1121523315976634537),(1246,127558852821161),(1247,136904701657257),(1248,8560329705974331457736),(1249,127008761307271),(1250,409860555399315487),(1251,1121530463808970968),(1252,136902151028886),(1253,1080992019110232231),(1254,623997044361407791257462669479),(1255,616559428347311871236395253830),(1256,136352394846321),(1257,508950193568473105),(1258,563014831989858366),(1259,4243233079294843084879),(1260,1117012567241269338),(1261,8929264583050610270409),(1262,8486497687635838484680),(1263,1745104),(1264,1040450275608510671),(1265,1121528814205984976),(1266,4464404833902377828377),(1267,1135026965750751322),(1269,4612194984015730270287),(1270,576525630670757950),(1271,136355549552765),(1272,981899081869263046),(1273,711654512695713825),(1274,7674561686727914774664),(1275,1121529914053157077),(1276,4612167953620597465117),(1277,119861331779735),(1278,13758603409),(1279,37783396492999086156800060),(1280,596758433233301061579059953696),(1281,133603012108435),(1282,9298280541963484373200),(1283,69821000682463438297333792),(1284,8596759261228663439377),(1285,4722659249284775673885),(1286,127008023134343),(1287,414381199000559645),(1288,69521130771167260804972683),(1289,4058765631409311236110),(1290,69521278372141998269890760),(1291,4612231017210325770269),(1292,968361341193633816),(1294,10671497351),(1295,139103053750487),(1296,34760676084064395415216207),(1297,62569364289242712597422128),(1298,132504104689837),(1299,6825858292964244324381),(1300,75264524642109967228846280),(1301,16712081628),(1303,562999986703556637),(1304,12953551001),(1305,118210050703507),(1306,932332543839125638),(1307,972895731106177177),(1308,139101174366365),(1309,8929206035155875692742),(1310,1085494518957662409),(1312,132506990485703),(1313,113810863341703),(1314,118761685827737),(1315,138547123011649),(1316,127008761258150),(1317,594267438519762566377617440797),(1318,8929264580850915672237),(1319,475416732267628757034262331421),(1320,16175038676),(1321,9298244499970782232777),(1322,138554640228553),(1323,133603213639846),(1324,65289816507438526236926088),(1325,4058765631409378418702),(1326,133605160050835),(1327,136902151209136),(1328,1089973375546343570),(1329,1089998115900219527),(1330,534855082600846817327569305679),(1331,9187564032779745624237),(1332,136903762043084),(1333,1121523315976560841),(1334,8560329705974532849870),(1335,9298280542513307295960),(1336,76171514204273961841959128),(1337,9298280542513911234761),(1338,139104932921525),(1339,1135044011537080521),(1340,102815478497427),(1341,136905506881717),(1343,136904768684201),(1344,136904701575337),(1345,136903627743435),(1346,623997044361407791259610415304),(1347,132506990280785),(1348,1135039612752437449),(1349,106115422945453),(1350,9298280541962209190092),(1351,1080983764786307162),(1352,1044962122311327951),(1353,124806650757288),(1354,8486479672687237652682),(1355,35667554925223303713710150),(1356,581012736281559062),(1357,9335174029561080512725),(1358,127005405356167),(1360,126458467835994),(1361,16711688380),(1362,1135039612819472587),(1364,136354878414967),(1365,1117024664487215272),(1366,14430109849),(1367,806209212203679826),(1368,38689795484593556201660433),(1369,7379494858986439647366),(1370,8892303507919404015649),(1371,73753441132045579616452786),(1372,9150666051479267909830),(1373,1121523315305160857),(1374,517963990832963606),(1375,4243161012903637934105),(1377,119861331747017),(1378,10671571091),(1379,517963990832963654),(1380,9298280541962477576307),(1381,6494019586360924037194),(1382,139104932790453),(1383,136353267253359),(1384,8855428066060157960336),(1386,16980312264),(1387,1035926881885814886),(1388,70428415458710186940809350),(1389,8892375600151817486536),(1390,1135024766727495766),(1391,9187564035528524947661),(1392,1121528813870399686),(1393,136903761993935),(1394,138552290541679),(1396,98967590625448),(1397,927840490828922958),(1398,1121523863249158325),(1399,98967590600871),(1400,10671562894),(1401,1117024664621359281),(1402,10671538315),(1403,116009685147786),(1405,94018647244934),(1406,1089998118249488541),(1407,968371787896504458),(1408,4612230989720588820512),(1409,4612100385331395076128),(1410,14832697501),(1411,38688024583653881299591197),(1412,1135041811104358579),(1413,563016481593212990),(1414,132502560841867),(1415,132502762373262),(1416,113813011087499),(1417,132505044336782),(1418,981904030141407378),(1419,896279553872953431),(1420,102265722617994),(1421,16175038669),(1422,102266393952422),(1423,139099765039242),(1424,9335174030106943537182),(1425,132502292406414),(1426,102815008792718),(1427,114363102445727),(1428,981898531508961418),(1429,33249408052505077646352398),(1430,6530723898583639588896),(1431,14765645969),(1432,106115020071065),(1433,118208171557003),(1434,127005405561001),(1436,563014831989858363),(1437,66498447057536491931697290),(1438,94018915721354),(1439,8855153307995283210352),(1440,770176016601333834),(1442,972895730300936330),(1443,133056410730662),(1444,828753601035886730),(1445,4868253711634366309781396288569361),(1446,113810125045907),(1447,98416425255046),(1448,981898531509100682),(1449,35667554925223303646330918),(1450,102265722724494),(1451,118211392823431),(1452,4612194960923368357905),(1453,316950432936937920507253448730),(1454,15503655062),(1455,80273879416966),(1456,1085495065357689003),(1457,118210050646163),(1458,32989308600346),(1459,1040455773166624934),(1460,981870484633411611),(1461,76171477310785256680177726),(1462,576525630670954558),(1463,9187564042676088807631),(1464,8596714223584733315110),(1465,101165741260938),(1467,517963990765748250),(1468,127008760782983),(1469,972895729025728659),(1470,1135012669415235608),(1471,87421308977238),(1472,8855419025868774957083),(1473,98416962232458),(1474,1135033562820517990),(1475,1135039611141693582),(1476,1121528813870399654),(1477,614091710067995925719780049043),(1478,121510532079773),(1479,119310904434841),(1480,91819892392071),(1481,4243246592293017018410),(1482,4612167953620597694493),(1483,8043712773423704948874),(1484,1135020368680984654),(1485,1089955232194904092),(1486,1049465171377447046),(1487,4612222010560893952029),(1488,87421711663243),(1489,1135012669817888798),(1490,102815478538382),(1491,76171477310785264599040050),(1492,76171514204273961841918163),(1493,7084198277837396107289),(1494,9150666051479267508390),(1495,4722875446807444717585),(1496,102815008792726),(1497,73449327897551379650101312),(1498,9335142493917321765065),(1499,599232500292500697545736077446),(1500,76473708761179823500034248),(1501,1089968424253653008),(1502,1089970077414260850),(1504,869293696142942354),(1505,126456723005504),(1506,98967859069096),(1507,1035908187906162799),(1508,1302663),(1509,10671562887),(1510,14497251473),(1511,134704805904540),(1512,837768498281513018),(1513,896275155826376783),(1514,810742502202261534),(1515,842272647530389643),(1516,101164868780166),(1517,569518312424488120049822457914),(1518,569508637365048019613859307578),(1519,864790096045736000),(1520,7084391996402309595200),(1521,1094502817254269129),(1522,139101106339898),(1523,8043645166094993940544),(1524,8929260065147532607526),(1525,34760676079558595959185450),(1526,13892837526),(1527,74962293182698311858643142),(1528,3800425643785434161174),(1529,7084391984856363483200),(1530,133603548201018),(1531,8486484121854260568154),(1532,105563787280448),(1533,8523413693231168536710),(1534,1089998117913944221),(1535,8486466149785069477952),(1536,12416532649),(1537,127008760971335),(1538,8929151952371149840465),(1539,32342566113845914739662862),(1540,1139547061341700269),(1541,87421510402183),(1542,101716235460750),(1543,133056410869895),(1544,968389382431170695),(1545,14429937823),(1546,65592158678838173196681368),(1547,4353949574183386759218),(1548,9150634525731381903510),(1549,132506722140336),(1550,76473487377727441545355410),(1552,837760800827457671),(1553,16174629033),(1554,118208171581587),(1555,112712559599764),(1556,73450730012249808406995078),(1557,87420973473808),(1558,118208171556999),(1559,968361340858089606),(1560,11946606727),(1561,1761439),(1562,532377692582626275441148887190),(1563,102815814172822),(1564,4058639521273291726862),(1565,14429708423),(1568,4612095891077683453978),(1569,1121528813870317752),(1570,87421309010058),(1571,106115422945461),(1572,58337570707446325763620894),(1573,103916399698089),(1574,138553096478876),(1576,711654509138894875),(1577,1080950780377014302),(1578,1802329),(1579,1035941176476033082),(1580,810742502202146832),(1581,127008761053319),(1582,127558852501670),(1583,14228791441),(1584,11812397191),(1585,1085466478122352670),(1586,9187577558973266985127),(1587,101167016583339),(1588,7896039716350438858782),(1590,12483764393),(1591,8486466157489234174016),(1592,517972787932479526),(1593,132505916866772),(1595,136905372663977),(1596,113811802947750),(1599,282280554021248162594078130194),(1600,47756370313932436784406558),(1601,4908912642396202648349303235002568),(1602,1117024664621359272),(1603,131957033476281),(1604,13893189777),(1605,569519219266552935536223912070),(1606,136902151127206),(1607,1121530463741477031),(1608,126454441304094),(1609,8486466158036507517062),(1610,1134975281925840971),(1612,972895727415115923),(1613,1139547609419653304),(1616,139101174431917),(1617,11812520075),(1619,14765719633),(1621,37783396506510984550867026),(1622,16174882969),(1623,9187347845151808798750),(1624,32989308665882),(1625,1089975026021990566),(1626,15637749902),(1627,131957301805227),(1628,981898531710288010),(1629,371420699810197736351775064090),(1630,14698201223),(1631,102816149659787),(1632,1022416083272171687),(1633,292188609947429303471884066854),(1634,6641602578039853629574),(1635,3948013104425213616154),(1636,842264950210781318),(1637,6899834472126385078406),(1638,101165741301898),(1639,14430109900),(1641,1121528814205788361),(1642,87421443252359),(1643,14429864071),(1645,563013731270271005),(1646,1794183),(1647,414381199336292426),(1649,4353827965996922167366),(1650,9187568539678377894089),(1651,4722897966455654572094),(1652,133053390438535),(1654,4612231017210325729309),(1655,10603733055),(1656,1117025762320244814),(1657,8043712753078981705863),(1658,130304611582118),(1660,8929206002164486258781),(1662,995414824928854044),(1664,65893541236683935987580992),(1665,1121530463741477014),(1666,136904030412957),(1667,8523413690482456576143),(1668,4612231017210392829981),(1670,9298194954321929101383),(1672,10671571079),(1673,1117025214578163879),(1674,102816686669983),(1675,133603548414016),(1676,569518312424582741825109966982),(1677,10671595667),(1678,133601804148883),(1679,8965982402221433806912),(1680,623979812408632776197363204138),(1681,569518312424582719834877411462),(1682,869298094524948647),(1683,15503007815),(1684,10671595659),(1685,9150675063626660118694),(1686,10671538321),(1688,1121516718302814411),(1689,4280162597888548397106),(1690,828753601035845766),(1691,1035934029248340070),(1692,101167016435847),(1693,13893058695),(1694,136902151209129),(1695,1116991675178483832),(1697,510089328572931279883032059930),(1699,391858252256108566),(1700,87421510377614),(1702,4612194984015327404061),(1703,842272647530389658),(1705,76171514087164425658630323),(1706,132502560956561),(1707,106115422855313),(1708,76168156315814517358854174),(1709,102816686588051),(1710,4722911475606074622008),(1712,702611574951075868),(1713,837770697841623155),(1714,102815008792721),(1715,9150666051479267491982),(1716,7600743148397011410975),(1717,10671571089),(1718,113811266027659),(1719,8523413693231168536719),(1721,986402681496125579),(1722,995412625906122888),(1723,797205857883873312),(1725,1121530463808970936),(1727,136905573728409),(1729,562985691509096480),(1731,132506990280849),(1732,4612222008912633413674),(1733,1085485170021507158),(1734,14497210513),(1735,118761282838673),(1736,14496800913),(1737,10537345169),(1738,4612194960923368349713),(1739,810742502202245148),(1740,963817603619627039),(1741,132505648357469),(1742,10671472667),(1743,14765203601),(1745,1121529914053157073),(1746,7896075762190894997590),(1747,1035948325181448397),(1748,130304208887976),(1750,837752553349398663),(1752,120960776306895),(1753,1117019162029252638),(1754,1080962878159519856),(1755,1139544860908814513),(1757,833234654902837280),(1758,130306960687304),(1759,16174940336),(1760,16174678161),(1761,9187573055923462537397),(1762,136905372565705),(1763,136904030421149),(1764,16711811229),(1766,16175038609),(1767,7896075755594160406614),(1768,132506722099376),(1769,4243233078744013488178),(1770,15503655088),(1771,623997044361407791257462661287),(1772,1121529913448792245),(1774,76473745650164369412497576),(1775,127008761127081),(1776,12685058214),(1777,15503589433),(1780,98967926169768),(1781,126451824091242),(1782,981883686357368922),(1783,1035947775424913498),(1784,1135033564296872055),(1785,1117012568717582426),(1786,1117010365802012700),(1787,1117024663345487984),(1789,1094477524929470599),(1791,8486470663288825249942),(1793,9298140900131283918875),(1794,72846304009446391815987376),(1796,1117019163908300858),(1797,124808999395466),(1798,136355684073591),(1802,1117024656970113136),(1803,1117025764601946224),(1804,1080990362393010288),(1805,1090003066655006832),(1806,1089997567486255182),(1808,1040450275608486038),(1809,936862535571259531),(1811,1121502422168338600),(1812,119310837670039),(1813,623997044361407791257596919988),(1815,5608373210489706479640),(1816,127008761061545),(1817,963857189662777374),(1818,126458199466090),(1819,75264598469620857803808968),(1821,1080990368768385136),(1822,120407194738827),(1823,14698143891),(1824,842264400454926478),(1825,1117010364996706320),(1827,12953542837),(1828,1117010369292337304),(1834,8043618171438351753274),(1837,8043492068451037167649),(1842,8929093430319905046642),(1844,16175038617),(1845,8486484144393913065499),(1846,16980336848),(1847,102816350814342),(1853,133056342933615),(1854,138553901154415),(1855,133056410280071)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457762 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fe25a813f01f9 0x22440c5818f10c9 0xe164a28017070a 0x50a1d7c0d3002d) (w 0x12d425c8623010e 0x3ec0098ab28287 0x3ea125cbbd0496 0x92c0c681b1027a)) (q (w 0x5640a1845908a6 0xc1c18183af02ba 0x4f600b83850506 0x2eea0a1c207060d) (w 0xb44125c6ab02c6 0xc0c0ed8143177a 0x4f436382ef060e 0x19bc0b186aa8287))) (q (q (w 0xa0c17e8213184e 0x84e00b80f712da 0x58c33780971b3d 0xc140f082d50d56) (w 0x1b1c07b80f90426 0x5c0a18283027a 0x19bc6c689b8812f 0x3de16a86ab02c6)) (q (w 0x25c40986c70112 0xa34141877b0c1e 0x1dd400b81430bb2 0xa0a04bc13d00a6) (w 0xc1207cc0170402 0x1dec30780f901ee 0x1764146828301ea 0x14c3ba80170112)))) (q (q (q (w 0x14e04b813d0d8e 0x4f436382ef0495 0x2ef204bc053060e 0x76c04b8b31040e) (w 0x5c02983070606 0x5c449c866e802f 0x12743fc86ab08b2 0x1f52029c0170e2a)) (q (w 0x22459c86ff0226 0x14c0b586c70efa 0x5c38a81710d56 0x1f341db87350a66) (w 0x1aac5828cad0eea 0x19bc00b871502e2 0x14c0308af080a7 0x25c4488d2c812f))) (q (q (w 0x5945cd409780a6 0x5c38a80970d8e 0x8442a8405380a6 0x367a04bc96d0706) (w 0xe0407940f580a6 0x5c4355816b0d8e 0x12d44b680f50cde 0x12dc00b871500a6)) (q (w 0x2f2c324405380a6 0x1aac029810f0222 0x19bc0b586c702e2 0x14e00b871501ea) (w 0x22e24e82db0115 0x35ac0538dad0c91 0x1aac0358d2d1aca 0x1b1c0b9866f02de))))) (q (q (q (q (w 0x1c54029869102d2 0x1344fa40f3802e 0x2c14258834b01e6 0x19bc0b786ab1b22) (w 0x1a440b486c702e6 0x3d600b871500a6 0x3cc0268111028d 0x3d425b8c5f081a)) (q (w 0x1b1c33786ab1b22 0x1a440b4817302de 0x5e00b871500a6 0x52029c0251005) (w 0x20ec5b940f390ba 0x3d62ec80d3113e 0x109c1c3815511d5 0xc846a340f78bfe))) (q (q (w 0x57c08288ea81f3 0x4f635a80c708be 0x4f40a1c059071d 0x117c07b83870c06) (w 0x3e607c832106a6 0x2afc09ec5d10e15 0x9437785cf0e2a 0x51e35a85d90cfe)) (q (w 0x110438b82750dd1 0x19fc01286ef028e 0xb1c2f141478bb2 0x76c4868b4500fe) (w 0xf8415785cb11ce 0x67c21a83ed015e 0x9d45f08bdf045a 0x1bbc0ce817b06e2)))) (q (q (q (w 0x350a0aac195004a 0x1a7403783d10212 0x239c21a870b0e22 0x1ad415785d1059a) (w 0x9d45f08bdf045a 0x1bbc0ce817b06e2 0x32640aa8195004a 0x1c4a0aac19d02f6)) (q (w 0x1c4445684bf09a2 0x2bc15785cb03ce 0x2d1421a8c190636 0xa4412285cf0e2a) (w 0x10ec0aa871711f2 0x67c38781950c06 0x5ec1b885d9045a 0x78601286ef033a))) (q (q (w 0x22b42bb85ad0e25 0xabc38a81e71832 0x23e414882450b9e 0x67c38781550e2e) (w 0x1c640f083710bb2 0x6740bd822d0b96 0x84e0ca80250dde 0x1c541e88cab0e21)) (q (w 0x91c38b85cf0166 0x1bbc11685ff04ea 0x84c60a824b804a 0x1c3c0ca85cb0e32) (w 0x5ec1b885d9033e 0x84e01286ef033a 0x176447c844902a9 0x5ec01286ef06e2)))))) (q (q (q (q (q (w 0x8cc5284155833a 0x111c495844306ce 0x35742758713086a 0x67c38785f9120e) (w 0x84c057826303c2 0x5545ef82750e2e 0x6740bd8371032a 0x2ffa0aac0250dde)) (q (w 0x19fa0f0c31b10d6 0x1104212421382ce 0x6cc6ea42338192 0x1ad407b8bff03c2) (w 0x1c5438483d708be 0x94377819514ae 0x1ec6ad87e881ef 0x3dc38381c91652))) (q (q (w 0x94377819508be 0x1fa4659882883c3 0x295c0c68a43133a 0xa0e01286ef032a) (w 0xc6c07b870703c2 0xa36063842683c3 0x1ec3f4822d04ae 0x295c38a83d70bfe)) (q (w 0xb1e01286ef0392 0x8425f8aaf04ad 0x2ca43e283370e1e 0x7841638cb51972) (w 0xa0c0e48711098a 0x117c1eb80f70e0e 0x65452b87150bfe 0x3de38480250dde)))) (q (q (q (w 0x4f20f0c0251221 0x3de01286ef01ee 0xe320f0c1e10e15 0xd4c09e4283875a) (w 0x16433083ad0716 0x180c0f881f70412 0x1c4c4ce8707032a 0x9437781c91846)) (q (w 0x97c07487e90e22 0x1bbc0ca80f706e2 0xb2c16740f7804a 0x943778a4f0e32) (w 0xb2e4fc869c858f 0x9437786b50236 0x2f5c163869c859f 0x95415788e717be))) (q (q (w 0x9437781c903ee 0x7e41028b4a858f 0xabc12a81f105a3 0x1a745eb8bdf059a) (w 0xb1c031866113f2 0x174438c870b059e 0x72407b86b50b96 0x2f7a163c0250dde)) (q (w 0x1bbc5eb811b1126 0x945f242cf804a 0xb1e163871085ab 0xf441eb8dff0e11) (w 0x1c2c38887091ba6 0x96c11185d1176e 0x1c541638b5d0e1e 0x1bbc0058005070e))))) (q (q (q (q (w 0x9437785cf004a 0xe161eb80f8858f 0xdc438483af8e22 0x6740cf87e90e1e) (w 0x1c5416380250dde 0xdc407487e88797 0x1c3a1b8c0250dde 0x1c44262838509ce)) (q (w 0x1c2469a87150042 0x1bbc2e783cb06e2 0x96c163c2c7004a 0xe161c28708881b) (w 0x103411783cb04bd 0x4f401286ef058e 0x236209ec0250dde 0x6ec1d084e7069e))) (q (q (w 0x674521807b0042 0x1c5409e87070c06 0x1bbc2e784c50e22 0x79c30e42c7804a) (w 0x3dc01286ef17c2 0x17440f68b2883cf 0x1c1c4568259173a 0x9437781c5027a)) (q (w 0x22ac38943cb9baa 0x375438784bf0796 0x1c5430181bb03ce 0x172c38c87e90e22) (w 0x27320f3c0250dde 0x1c5c1e5cc65049a 0x1c6438a871313fe 0x424620440d8562)))) (q (q (q (w 0x943778d4f0d3a 0x78c3f244d18d6a 0x10342688bdf03b6 0x21fc12c870b033e) (w 0x1c640f388290ba2 0x1fa45a780a70b96 0x1c1c07b8711058e 0x9437785cf027a)) (q (w 0xaba0f3c3710e12 0x1c4c2068a23008a 0xb1e38c80250dde 0x173c16383bd12f9) (w 0x21b412a82d50e22 0x1d444781f903ee 0x79c01286ef0392 0x1221b8c13d0e0e))) (q (q (w 0xde402bc39d00ae 0xb1c586820506e2 0x17443858109090a 0x1c6434e87110b9e) (w 0x21b412a82d5059e 0x223c03a81f903ee 0x9437781e70392 0x4f438380f70d6a)) (q (w 0x1c5c2bb8d3283cf 0x172c38887191bae 0x96c1118965161e 0x1c3c07b85cf0e2a) (w 0x1d40fb81e716ba 0x9437781c90e0e 0x8b40bd40f7827a 0x4f612f825b033a))))))) (q (q (q (q (q (q (w 0x9437781e701ee 0xab4125871881ef 0x943778be10b96 0x67c387819501ee) (w 0x1c2c472869c83cf 0x173c2e8861f0e2a 0x1bbc2d28291048a 0x3dc2ec86b5004a)) (q (w 0x1c2c43f8a2e8497 0xab601286ef0ba2 0x1a72163c2cd0c3d 0x9d45ef82c7055a) (w 0xb5438c824b0e2e 0x5540bd870903ce 0x1bbc130819d032a 0x55607b86b5004a))) (q (q (w 0x21fc38580f90e21 0x3e601286ef0ba2 0x1c2a0f3c3af0e0d 0x51c03d81e7197a) (w 0x5fc07b824f0e1e 0x1bbc1178715045a 0x39fc3744147804a 0x93c116817f028e)) (q (w 0x3dc0aa822f044e 0x1ba20a3c0250dde 0x3dc0aa8227049e 0x25ea125c0250dde) (w 0x51c384824b0ba2 0x554117822d02fe 0xe120a3c0250dde 0x1c3c2e8870b176e)))) (q (q (q (w 0x1401286ef092e 0x51c03a87070016 0x1c4438a80f70bb2 0x2edc07c870882ab) (w 0xb44651819f0e1e 0x172c38c85d10e22 0x55413a827f17be 0x18c38386610b9e)) (q (w 0x2c00280f700ea 0x55601286ef028e 0x1144fc8a230e0d 0x2c3c4738713055e) (w 0x1a740f981f90d6a 0x93c16a8719059e 0x3dc0aa8c0d03ee 0x9437781470392))) (q (q (w 0x288c487897c8497 0x1144728709176e 0x9142e782af0e2a 0x1ad4385824b001a) (w 0x7e4436800b000a 0x1c64167869d03e6 0x30340fb824f05aa 0x51c0e480f702aa)) (q (w 0x1bbc2e880250dde 0x2f7a0a3c711004a 0x27e4383415583b6 0x1ad416780750d3a) (w 0x51c12882d50e32 0x9140aa424b81ee 0x92c3f480a7055e 0x7dc0f885d10e16))))) (q (q (q (q (w 0x9437787671802 0x3dc0a3825104a6 0x15dc45441558e22 0x1c642e787170e2a) (w 0x17e45f085cb04ea 0x1c242ec867f04c6 0x3dc128825315fe 0x51c01286ef0392)) (q (w 0x17fc43f84228497 0xab606380250dde 0x176433f8441028e 0x92c13f871701ee) (w 0x9441298aff0e12 0x5540e480f7028e 0x109a07bc0250dde 0x37407b41478636))) (q (q (w 0xb3c5e785c082ab 0x110412982550e2e 0xab428e8bfb0876 0x13142e880f90e1e) (w 0x173c0398833007e 0x1bbc5f9841702b6 0x55407187e9004a 0x3e607b80d30cfe)) (q (w 0x1c3a0aac19f09cd 0x332a0f3c1e103ce 0x5620d0ce410342 0x1bbc0d08625023e) (w 0x68607c80f7004a 0x1f45f98cf31749 0x20ec0d081e7107e 0x117c07c80250dde)))) (q (q (q (w 0x77a07cc0f703c2 0x31405941a1877a 0x173c38a40c587de 0x3e601286ef01f2) (w 0x2fe20f0c4c70e21 0x118a07bc0f701f2 0xd4c23440f988fe 0x92e02f866c83cf)) (q (w 0x212c45783c115bd 0x343456342ad9282 0x24741c189e713c6 0x2b7422b843b05c6) (w 0x212c45783c10892 0xf0425b82ad1282 0xab64a0884b115e 0x31ba163c3c1164d))) (q (q (w 0x107c18d82c70fc6 0x1834457843b0be6 0xf5c2aa84c5055a 0x2504171844915ba) (w 0x2afc5d142ad9096 0x2b7421d82e3055a 0x212c22d8b7d0892 0x17f44f342ad9282)) (q (w 0x22bc22b83c1055a 0x23c2156c84b1282 0x212c171855514de 0x1292163c941055a) (w 0x24dc4d289e7069e 0x11fc53882c709fe 0xb8c2aa83bd11e2 0x2b74156884b1282)))))) (q (q (q (q (q (w 0xb3e5238710858f 0x2b744b984e913ae 0x29c45c282c71732 0xab417185550966) (w 0x3312168c84b1282 0x2e12004c00d0012 0x250418d832115c2 0xb1c5cc8add1096)) (q (w 0x8145b08b0e85ab 0x31b41c680590012 0xe8c5cc85f50ba2 0xb8c2aa84c505aa) (w 0xab42de858f058e 0x250416888091096 0xdc41c489e686e3 0x131416a83a31732))) (q (q (w 0xb3c16382d10aaa 0x261c425894105c6 0x12fc16a85f50be6 0x15542628a29170a) (w 0xb3c16382d1078e 0x273c425894105c6 0xb545148b85097e 0xb1c15685f50be6)) (q (w 0x155426282d1078e 0xb3c425894105c6 0x15fc53889dc858f 0xb1c53983bd1012) (w 0x212c15682e30aaa 0xab615684b91282 0x171c5a342c78fe2 0x18443bd42cf83d6)))) (q (q (q (w 0x13c458f42d18e2a 0x1dd4309871485ab 0x148c27f8a1485c7 0xd062a883410aa6) (w 0xdc621f8643090d 0xde63b886110e21 0x2b0c1c1c5c90559 0x171c1564385858e)) (q (w 0xf1e082883e875f 0x277a206c5c705a1 0xb1c2288855077a 0x1c2c309874e890f) (w 0x121c1c2812e892f 0x1c243098742825f 0x121e4288708870b 0x29a41c9863b1529))) (q (q (w 0x4bc25b44c793e2 0x17241638ac30ff2 0x17d4565412f855a 0x13462fa8bea858f) (w 0x26b21bcc8af06f1 0xb1a26ec12f115e 0xb1e1a984d10376 0x1da203cc07905a1)) (q (w 0xb463878611115e 0x1e416388af13b1 0xab42e485c706f2 0xb1e1e084dd0746) (w 0x338c18d8d1309cd 0x2764495829907ae 0x131403c82d109ea 0x172c2e485c7058e))))) (q (q (q (q (w 0xab42f9854f09ba 0xb42163c3c10876 0xf5c5368ce30642 0xa644ec8079098a) (w 0x24ac2e585c90b8e 0x4bc15685f3135a 0x20221bcc3c10876 0x152c1bc84d188a2)) (q (w 0x15542f742c7858e 0x24ac2a2840d025e 0xf0416382ad09a2 0xde64d88486858f) (w 0xb1c16883af00f2 0x134449585c913b2 0xf0421d82ad09ba 0x2d921e0c9df058f))) (q (q (w 0x29b20e7c1d1039e 0x74618c892b0692 0x744206c499096d 0xab416383c1025e) (w 0x111c1bc82d083a3 0x27640e88bb90626 0x10ec15685c9098a 0x26b403c83c1058e)) (q (w 0xb4645781d1825e 0xd4c16d8e6b08d1 0x1d2c3b186f910e6 0x4bc156872f15ae) (w 0x26c454b874c85b7 0xde62fa85f30642 0x1cc425f87931bc1 0x4bc2fa85f306f2)))) (q (q (q (w 0x2bac4d88dec86f3 0x17c43e582db06f2 0x153427481b30b6a 0x1f8c24c85230aa2) (w 0x172414c84c505a2 0x1e40e884490b96 0xb1c21d812f055a 0x1d9203cc2ad0b8e)) (q (w 0x10ec54c41d18c26 0xe141d782e307ae 0xb1e03c88550892 0x29b20e8c1d10e1d) (w 0x31c4d881d10dd6 0xebc17184c5058e 0x11241c2843b025e 0x12da0e8c07910aa))) (q (q (w 0x172424b42c798be 0x746156807903a2 0x4bc38386130e65 0x1e603c81d105a3) (w 0x1eb20e8c49d0969 0x1fe424a82db87fa 0xde603c812f055a 0x12d21e0c05f0715)) (q (w 0xe0c1bc448780f2 0x7821bcc48710aa 0xe0c38583d708fe 0xde41c28079096a) (w 0x179c25941e185c6 0xab42e381e086f3 0xe0e49c8ad483c3 0x1db2268c0c301f9)))))))) (q (q (q (q (q (q (q (w 0x11fc1d782e312e2 0x121c1c2848d092e 0xb6c0f08613055a 0x121c3fc848d092a) (w 0x1e409782ad10aa 0x7863f08ad4825f 0x278a16dcc8307dd 0x78409742e39012)) (q (w 0xab2097c2ad00f2 0x26ea03cc07903c2 0xab62808853098a 0xe1625983a30715) (w 0xb8a1d7c10d08d1 0x11fc1c242e38b16 0xb421c2c353094e 0xb8a03cc12f00f2))) (q (q (w 0x16341568aeb0a4a 0x29ac18c412f938e 0x77c4f18a930a46 0xab42c6812f11ba) (w 0x1bda097c9c70b16 0x35ca156c6ff094a 0x33bc07b42d180e6 0xfbe03c860685c7)) (q (w 0x5bc2e58a0b0de5 0xa0416e86830d3e 0x16f42e084ff04c6 0x31dc5668aeb0a4a) (w 0x1bcc2bd84d285bb 0xb742c18e1d0b96 0x4bc3f8870700f2 0x270419d84de825f)))) (q (q (q (w 0x121e0b2869e85bb 0x181a232c47f08c9 0x137603c849785c6 0x9ec3a386090029) (w 0x17a410f8749060e 0x86c25c44ff8532 0x19ec36b83cd1b9a 0x86e27f821f1aae)) (q (w 0x1f6210fcd990d75 0x1aec4178cd51116 0x1c2427f81650a3b 0x294c72444ff8436) (w 0x12e46e489fd0116 0x370410b83cd1b26 0x5bc27f86848117 0x86c384808b0d42))) (q (q (w 0x58407986848117 0x1d0c3a4860b0d42 0xdc71e84d482c3 0x1fac3ec824d11f6) (w 0x2874551827b124a 0x58435d81bf01e6 0x17842f487490c16 0x1b5a045c08b0e86)) (q (w 0x22c6ab81411c8e 0x59428e86848117 0x22c384829902de 0x23ec5bf8bb08283) (w 0x504350808b0532 0x5860458709043e 0xa640b08113043d 0x504350808b0e12))))) (q (q (q (q (w 0x44c40882988117 0x3440ae81590026 0x29444e887428283 0x116c2298cfd0e8e) (w 0x36945184161826a 0x5ac38481610c46 0x22c33281410d76 0x57400988108283)) (q (w 0x58c38486bb01a2 0x19940a086a102e2 0x183c6e740138116 0x5063a381bf0dae) (w 0xc141818aa304ee 0x1a840b9870909da 0x1994009868502da 0x9dc23742178116))) (q (q (w 0x2dfc0ae82171b4a 0x59c38486a10d76 0x4c342817302da 0x4e0458665000a) (w 0x12c410bc9490181 0x1cc0df8dc90b8a 0x182c5d0803d006a 0xb6468d87490fb2)) (q (w 0x2044342816d0d42 0x1d0c009808b0cca 0xc1c0d981b10fbe 0x584311401384ee) (w 0x58c0b386a10d0a 0x22c33280130d76 0x21744b580f28027 0x5b435d8685010a)))) (q (q (q (w 0x369416b86a102c6 0x4e04586650026 0x2a8c13b82710281 0x4e00983050606) (w 0x2166568b051cd1 0x22c33280130ffd 0x22e27c85528027 0x1342061c4110185)) (q (w 0x2bb2079c3150686 0xa146ec4141848a 0x86e00e833282c3 0x1fe210fc52f0c0d) (w 0xc166cf82d79016 0xa22199c5310c0d 0x13dc60d42898a5e 0xb821a1c7f9092a))) (q (q (w 0x18d431544b18a6e 0x7d41aa821a89a3 0x86e5e28cc110b6 0x2f1226ac8490d91) (w 0x181a276c2cd0592 0x26c07744f78c12 0x37a204dc3db013a 0x7fc4aa409d835e)) (q (w 0xf6e17783ee81df 0x193227fc5390c0d 0x14761ce839f067a 0x12343a78b8108cd) (w 0xc6c595452588fe 0x26ac22482408a8b 0x33bc0b288e28b13 0x213430345ad82a2)))))) (q (q (q (q (q (w 0x36d4122825a8b6b 0x96a2f0c19512ca 0x1b141718165144e 0x1de40ce82a110b2) (w 0x1aa416287130b96 0x16d2150c5e1059a 0x301c3a742cd9c36 0x1d0c02c85d10e66)) (q (w 0xb8c619815f107e 0xa842e7876d059a 0x1d942f082c500f2 0x2a2c17142a1833e) (w 0x714157824f1196 0xb8a166c2a1033a 0xabc13881ed02be 0xb344b28db504b6))) (q (q (w 0x2daa166c2a1032a 0x25946da825b04ea 0x93c6eb8ba68bc3 0x17840e282af0446) (w 0x6542e7884d059a 0xb36150819f0b96 0x178603c827b12d5 0x45e08b811b0ca1)) (q (w 0x20a408dc5e10b69 0x7142e7819f1c36 0x2752150c5cb0542 0x7cc1008713109a) (w 0x67c0e285cf1c36 0x1de41508651007a 0xa860ce82cd0b96 0x173c70d811b04b5)))) (q (q (q (w 0x6540cf82a112ca 0x3494414411b8b96 0x178e13d89ee8543 0x178c0df8dd704b5) (w 0x46c2fc82e30b9e 0x172c3bc82cd10b2 0x97c08dc19f033a 0x30040ed8db4859b)) (q (w 0x6fa2f1c24503e2 0x5ac17c45e984f6 0x7e45e0866d0e26 0x2c0fb81f100c6) (w 0x89c41d86c504c6 0x46c0e482cd04c2 0x17bc2e585e08bdf 0x17a417145e1859a))) (q (q (w 0xb342f085f91076 0x9dc1628db48bc3 0x29e459f42c5848a 0x36d40ed81d703de) (w 0x312c12285e10236 0x178409e82c505c6 0x1d9460b876c83af 0x8b4328807710da)) (q (w 0xf5c2ff85e10446 0x30cc3a185d10e9e 0x98408d89170eea 0x302c32842c58236) (w 0x9842f0822d054e 0xb1608d82e3058a 0x89c5e08a5f037d 0x75c1628261045a))))) (q (q (q (q (w 0x25aa0ebc11b0bf2 0x46c4e481bf0b96 0x1ec45d8606858b 0x194411381d70dd2) (w 0xb1403c85e1045a 0x46c48b8e17059a 0x17be5bc886c8bd3 0x22ec2f78e1b0c0d)) (q (w 0x1e40eb8917098a 0x36d40e28a43058a 0x89c16685e904fe 0x46c2f0822d0ca2) (w 0x9cc13e8db483af 0x46c0eb8260858b 0x75e13b84dc8237 0x3740718cbf0ca1))) (q (q (w 0x6bc65142778236 0x173c70b81d6859b 0x1d0a0ebc1af04ee 0x139457f831b0466) (w 0x75c2fd884d1802 0x6dc13b86c5059a 0x9441298db5035e 0x1ddc162868f0236)) (q (w 0x173c695884c83af 0x7dc031822084ef 0x9da162c1c91946 0x75c0c6811b04a6) (w 0x3746fb849684ef 0xb3608d80791466 0x6240e4803d055d 0x9441298019059a)))) (q (q (q (w 0xb3613882450236 0x1372162c18d0589 0x7dc57f8b3d1bee 0x9c413b82cd058a) (w 0x46c128825303ae 0x9d413f8db483af 0xf409541d783ae 0x1d9c1578157022e)) (q (w 0x94c2e886e90bc6 0x7140c7811b04a2 0x2f0426e411783ae 0xabc42c84dc8257) (w 0x7dc4368255109a 0x27b20abc11b0ece 0x1d4038873305c6 0x45c414865102ae))) (q (q (w 0x55e3b6811b0ece 0x75e08b8d1509b9 0x36d41648ced0d51 0x65442681d703b6) (w 0xac41518259033e 0x1dd470b874f02ae 0x17443bc896b002a 0x1ddc08b85cb0b9e)) (q (w 0x2d220ebc2a5002b 0x46c0e4811703da 0x38c442684dc84ef 0x8b411389651782) (w 0x2cf40e281f504b2 0x173c2628e170392 0x5413b811b022e 0x194415084dc84ef))))))) (q (q (q (q (q (q (w 0x9dc0cf819d109a 0x385c0e48b3d03ae 0x5408d81170b9e 0x3840748650802b) (w 0x9641978b4e83af 0x22ec426819f09ce 0x173c08b84c50c0e 0x168403c82e30236)) (q (w 0x1dd408d81d70e86 0x9346da42778b9e 0x9640ca8c8f0542 0x2a2c08d8b4f0ca2) (w 0x7ba150c117002a 0x25945e08d3d053e 0x7c00c8259044e 0x46c54582a1000e))) (q (q (w 0x9da14fc015022e 0x45c08d829f199a 0xa7e1268c8e84ef 0x95415785cb0795) (w 0x173c00a81170236 0x1c4436800510b2 0x1c40fb82770392 0x7c2150c2770392)) (q (w 0x2c70d884d0256 0x22ec509412b8392 0x1d418d874f0e66 0x21b427385d100b2) (w 0x7243b684c50256 0x89c52b82a104ee 0x1db2095c11704b2 0x173c3998e1b13da)))) (q (q (q (w 0x4ac0cf827700ea 0xa9615082e300f2 0xa96152888d04ed 0x36d45eb8b070d51) (w 0xac415281f903b6 0x65436282770392 0xb8c38980790256 0x386c0ab42a58542)) (q (w 0x72403c82a50b9e 0x55e095819f04ee 0x135c399831b1621 0x1143a784bf13f2) (w 0x1744354876d109a 0x2f5c15787751c36 0x1de46da82c30b0e 0x55c2e58a8b191e))) (q (q (w 0x9540cf81950eca 0xa84362812b0326 0x45c00a82770392 0x22e438540158236) (w 0x1bc28e8d8c822f 0x46e1df84b7077e 0x4ae3b984850d4d 0x55e38b81650d59)) (q (w 0x1bf213bc59d0c0d 0xc1a150c74f021a 0xa9613d8aa30b2a 0xd92161c60b0665) (w 0x143c39142c58b92 0x222164c30b061e 0x213c30342cd8b3e 0x1dd410a877a8667))))) (q (q (q (q (w 0x24ea1e5c60b0c12 0x9cc6f6449781ae 0x1e1445044d784fa 0x16562e68ab68a3b) (w 0x17862248d7f01d5 0x8bc30281b31945 0x178e12a8251044e 0x141418a83491aa5)) (q (w 0x17a6113822f0c0a 0x7c42fac2051035 0x2302302c2271846 0x11242e08b0915a2) (w 0x8bc40d85e9149a 0x7241288605044e 0x18c03a85e304aa 0x17a615481f68bc7))) (q (q (w 0xbfa305c5a10111 0x14fa17fcb0513fa 0x183636286cb18a6 0x17a2308c60b0c0d) (w 0x944237861f84aa 0x2b8c54d46239cde 0x724302462586ce 0x17862f085c08c57)) (q (w 0x7da31ac07310f9 0x178a31dc1c900e2 0x178e311861f0b96 0x326a30fc40507e9) (w 0x172c152462388a2 0x7960f286c6854b 0xf4a321c57b0c0d 0xffc48c464d8582)))) (q (q (q (w 0x2e7c58185df03a6 0x1d5c084813b0272 0x69432686db0d82 0x168416088a705ee) (w 0x1936242859d0b46 0x19fc064802701e1 0x271c13182810876 0x1c4428c87131af6)) (q (w 0x160431b864b0c42 0xdcc1ff823d0aea 0x4e42ef85dd03a6 0x1c5c24280790276) (w 0x42438687050d9e 0x9c15d8bf4804f 0x1e432686b50e1e 0x168c2d0860b05c6))) (q (q (w 0x368c4f140278b3a 0x1c4428b85190e26 0x1c3c2ce87170c16 0x17ec28940f18b46) (w 0xef454082208277 0x32243c386dd15c6 0x11c09d83530e0e 0x2c640fa81bb038e)) (q (w 0x1c5c388841710da 0x168c387819f0b3a 0x5e426882248277 0x2d9414e8d890572) (w 0x371a0bcc5a30b42 0x774485814d0746 0x6ec0f881f903b6 0x3c0d0871302f2)))))) (q (q (q (q (q (w 0x284053827f04ea 0x264118881704b2 0x182c03d80750fd2 0x1c3c0cf859d0e2e) (w 0x10741c740a18b46 0x28438388eb06a6 0xa4c086813b00b2 0x2fd4388845f0bf6)) (q (w 0x182c34e86b501e2 0x368c0ef40a1804e 0x4ee2e7860a81e3 0x66c26c8dd91525) (w 0x5e63cf86f50f3e 0x17ec27481fd1ba9 0x1bf42df85a30df2 0x1be42ce87011af6))) (q (q (w 0x35ec37e85190b46 0x167438082590ace 0x168c37c860b0df6 0xbfc3c5865e8337) (w 0x98c27d84f50dfa 0xbfc558865e8343 0x27ac37984e5064a 0x98c0d080f10dfa)) (q (w 0x28417180790336 0x5e437d84bd0d66 0x9c34d859d0e02 0x182c09d85a30df2) (w 0x4ec2d186f9033e 0x66e13a8dc282f3 0x1f142ce81a10e01 0x21b20d0c5a30df2)))) (q (q (q (w 0x9640ea8b4f00ea 0xcbc0d08dd516ba 0x168c37c819f09ce 0x161c2ca8a7a8343) (w 0x6845e882750456 0x167438089bf0c16 0x29ea0d0c5a30df2 0x9d41158587156e)) (q (w 0x145bc8b1883a7 0x5e40d0819f17f6 0x1e409d86f90d36 0x9c2d1841705c6) (w 0x14140b040278142 0xc1c3db820f1a6e 0x168c305845704f6 0xc1a0b0c4170f4e))) (q (q (w 0x182c0b08a7b1a6e 0x105c3d3827b0b46 0x108418e835882c3 0x18e42ed843f0a16) (w 0x11a424084830b02 0x193c00083d90f72 0x73430b81770c7a 0x15ac43782b3034a)) (q (w 0x16742d085f30192 0x8da000c2b7021a 0x15ac43781cf034a 0x1b6c2ce85f30bb6) (w 0x15d415b85a30eae 0x434582811afe 0x1b6c20b87a716ca 0xadc08687570e42))))) (q (q (q (q (w 0x32c42d181610e1e 0x58438782b7021a 0x62d186c10b46 0x7d44478c6102f5) (w 0x24f43eb416180fa 0x239c110417780fa 0xcf42594179855e 0x311436e81a18946)) (q (w 0x117c593807d01ce 0x20fc0828466834b 0xd3c09a85d5034a 0xa9c13041a5923e) (w 0x20fc41b819d1486 0x2c6429386f6839f 0x9441f897d039e 0xb440d041cf80fa))) (q (q (w 0x73c0738c450dba 0x4d42ea807d034a 0x23d441f41a1964e 0x34e20d2c07d188a) (w 0x7141538221035e 0x67452181f51632 0x77603e8c45107e 0x7745af88210349)) (q (w 0x69603e8c45107e 0x5e20eeca4b0df5 0x72431a88e904aa 0x58641d81610246) (w 0xef40d2800b03ba 0x14403e80250342 0x1f40b0417981ee 0x249c37e41618016)))) (q (q (q (w 0xef40b0865f0df6 0x3dc02880250746 0xe4c47881608343 0xb44073886d0dee) (w 0x68459381cf09e2 0x14403e8025000a 0xef40e741a188fe 0x1f40d08c45034a)) (q (w 0x5e60bc848500a2 0x38c62285631925 0x574619827b1546 0x1f42fc815b037e) (w 0x48c34d41a180a2 0x1f401287d71742 0x5e4028807d188a 0x6745d241798342))) (q (q (w 0x1f40bc815c834b 0x8e45d6417980a2 0x17120e7c19f04de 0x20c38081dd915e) (w 0x7dc56c86f704a6 0x231c023836106ba 0x311407180c7039e 0xa64069867d00fa)) (q (w 0x131401286ff01ce 0x2b0c6cd82ac8107 0x247c16886dd069e 0xa642e38083077a) (w 0x311407380250e06 0x15a041c07d17da 0x21b456c83bd0f6a 0x32fc0e48161040a))))))))) (q (q (q (q (q (q (q (q (w 0x31140418b250246 0x5e45f680e301ce 0x15e028807d0342 0x324a041c0051925) (w 0x311447d804310da 0x34b403e80e301ce 0x2d7a02bc05100ae 0x94379811f034a)) (q (w 0x1440af805700a2 0x1ccc5b8854e82c3 0x1ce439681e309e6 0x12fc34f80f715d6) (w 0x11cc12285cb0ba2 0x173c157873509da 0x64c0ca81eb03da 0x1bcc39886030bfe))) (q (q (w 0x1cbc1308057004a 0x47c116889d102e 0x1bcc0b080770daa 0x20ec028802500ae) (w 0x9402b86f300a2 0x9443e86f282c3 0x38c06e86d500e2 0x5e602b805102c2)) (q (w 0x10ec22085c10e6d 0x1cb4575824d157a 0x94c15785d111ce 0x1cd40bc819504aa) (w 0x1c409181c90b9e 0x37406986d50d06 0x1cac0b080c701c6 0x14402b86f31866)))) (q (q (q (w 0x94c6234057804a 0x67c4e6416185c6 0x5842e585cf037e 0x544171839b0bf2) (w 0x6fa0b0c25300ae 0x54417185f9191a 0x178c0df417980ae 0x15c0a882e30bf2)) (q (w 0x6840b081788343 0x16c457188cc82c3 0x31e40548bc1112e 0x58401286f302f2) (w 0xb8c2fc81bf04f6 0x2a8a0bcc05702a2 0xe6c13d8c8f049a 0x6862fc82e3037e))) (q (q (w 0x22ca0d2c42d0725 0x38ac2e686fb1caa 0x2f4465083010e06 0x65464785750342) (w 0x6fc13d8179033e 0x584012839b0dfa 0x15c0a885f905c6 0xb8c2fc81be82c3)) (q (w 0xb8c152805702a2 0x38aa0bcc05702a2 0x6542b28bd11942 0x2d7412f825b0486) (w 0x5e40df827b1a06 0x544171839b02c2 0x15e01285f900ae 0x65458e41618c0e))))) (q (q (q (q (w 0x43b54179978a 0xe7a000c5a31bde 0x34fa0d0c3a106ea 0xc0a0e7cdb50c1e) (w 0x1df20f1c2711bc2 0x2b0c3fc41fd8796 0xef43f88e6d096e 0x8de26d89ca844b)) (q (w 0x245a11cc5e304bd 0x37ea011c0230042 0x35a435c401b8036 0x8e611c8258847b) (w 0x57a126c5010aa5 0x49c688427181c6 0xa9653487f0853b 0x1a7435a81630cc1))) (q (q (w 0xe1c47742ad93e6 0xae606b893e8567 0x4ba168c12312ed 0x1c1f5412f8bca) (w 0x3960e380e48603 0x124a141c5330505 0x28444d2431d862a 0xcbe66482e2864b)) (q (w 0x2ac21acc3151c6d 0x168430343738c26 0x5d60ba81c286eb 0x3ca0e1c5a309fd) (w 0x331c02b40f3868e 0xf6603e8d228797 0x18321e9c61307a5 0x14e400143eb90ce)))) (q (q (q (w 0x10860128cba8007 0xe1221fc025140d 0x1b41ce43858a6e 0x1e417b4473877e) (w 0xbae175849385de 0x20720d2c0210349 0x5ac1b944a38c1e 0x128630484a086e7)) (q (w 0xbaa268c2751bb9 0x20540e744d983f2 0x6fc4b582190f6e 0x73e71381bf9342) (w 0x1b2a10cc33f046d 0xa7c0f14237929e 0x9ec18381db039e 0xe6c3db81bf1546))) (q (q (w 0x1b042d186ba837f 0x168c00086f8839f 0x3a4070818683c7 0xa7e0df82e284f7) (w 0x4cc0968037029d 0x19f41368700825b 0x26f40d98b34829f 0x79e08681e6860f)) (q (w 0x4ca0d3c1a7136d 0x2c03f4133807a 0x32543aa439b800e 0x54e0a9838a89e7) (w 0x181c4a88b2b1345 0x1b140ff865a8717 0x25d437d44ff8d6a 0x1a6c16087028a03)))))) (q (q (q (q (q (w 0x4cc0a6450b90ee 0x4b40a44133806a 0x52610585f4825b 0x144e39b85390ed1) (w 0x1c3a293c3bd09e1 0x1df22b1c7130a62 0x1e1456d456599f2 0x6fc14c44098812)) (q (w 0x936105824c8533 0x159e33b826d0d91 0xc8c46e8e231241 0x16066a686968ad7) (w 0x161e6e483c905fd 0x1bb22cac1bb12e9 0x202c2fe43c98792 0x317c22983c88bc7))) (q (q (w 0x11fc6cf43c98bc6 0x333c4958d8e8bc7 0x2dbc2d345e593fa 0x12dc22487bc8b4f) (w 0x35dc36545f58f9e 0x17d62d385f48bfb 0x334c22b83791519 0x12da1bcc313062a)) (q (w 0x77c590860b92ce 0xde42fa860d93c6 0x275c10a864286f3 0x102435d81cf09d2) (w 0x1b0c02884570892 0x12dc25c86c10d72 0x15321bcc3790c1a 0x16e42b9435f86be)))) (q (q (q (w 0x2e2c52e8231100e 0x8c41f682790986 0xddc48d43ed94ba 0x17d61b3839d073e) (w 0xd3210ac21509a9 0xc742fa44d587da 0x1e1449989e0863b 0xcac48a839f076e)) (q (w 0xc7626a831d1b66 0x15d40df8cdb0d69 0x1e8434b8db30b7a 0x123c365844717c6) (w 0x123449b848b0912 0xc7623f831d07fa 0x214c2de845d0d95 0x1b0c2f9847f09f6))) (q (q (w 0x2c142c086ca88bb 0x6fc35a847f0ff2 0x122422b845c8913 0xc740e788250d86) (w 0x11fc4ac431d8d8a 0x2c1434b87f90d96 0x29fc5ea445d8d6a 0x66c27a80f10812)) (q (w 0x12260df86c308ba 0x102627a840914e1 0x14422d893107a5 0x1a5c0df86b50582) (w 0x102436286cb160a 0x24c226ac7f90912 0x17741e985751336 0x1ad4160807900a2))))) (q (q (q (q (w 0x1b1426a8697037e 0x2c1423f84890812 0x1ad2204c7f90d96 0x1a5c244c1bf1306) (w 0x318a26ac6c90d96 0x98c6ea84610456 0x135436386c308ba 0x11fc3fc8b050812)) (q (w 0x361c4f94409837e 0xbcc17a851703f2 0xb0402880790bbe 0x117436586970d6a) (w 0x11fc3fc8b050d86 0x1b22204c409037e 0x1fe4365847f0912 0x11763638b050d2e))) (q (q (w 0x1b12244c2811afd 0x1fe436580510586 0x135620486c1059a 0x9022c0cc910c0d) (w 0x31222dec4490f9e 0x1acc2f58a25195e 0x16f435d83d7141e 0x1a5c49b86bd08fe)) (q (w 0x11743638409160a 0x1e42c0445d89aa 0x1b0402882cd08ba 0x320435c445d8812) (w 0x1aec1bc83a3077a 0x1b0449b86bd0b7a 0x21c430343798812 0x15543fc821500a2)))) (q (q (q (w 0x10241bc8db308ba 0x277c6de88fe842b 0xde42048215077a 0x102416186c0842b) (w 0x1443fc86cb0d8a 0x14622e8215063a 0x1b043a5805d0d49 0x14c429286c480bb)) (q (w 0x179c520405d80ba 0x1a0a1bcc84d0ff2 0xef44f844098a72 0xde424684990af6) (w 0x127423f805c88bb 0xe641a78b27091a 0x1e0c1bc87f9076e 0x6fc156405d88ba))) (q (q (w 0xd142a5850486f3 0xe664d9852a868b 0x172c11082ff05bd 0x16dc2f882fd048a) (w 0x188c45a42df8366 0x13ec27a87f905be 0x1bf429786fa85bf 0xbfe706860685fb)) (q (w 0x126424a84fb0631 0xd1425c43b7896a 0xb8a1a2c18b076e 0xd143d243b79866) (w 0xcec25c4345896a 0x23e406d84370ff2 0xc0c1a284b5037e 0x17417f445d83b6))))))) (q (q (q (q (q (q (w 0x1e43fc848d13b6 0x171c25a834508ba 0x40412380fc85ff 0x424628869a8203) (w 0x310a084cb690dee 0xad41e9445d88b6 0x82c10d855289ab 0x6342bd84f9137a)) (q (w 0x6fc1f7421b8316 0x86e10d88ba89f3 0x149636281650d51 0x1fcc1cf804107c9) (w 0x8f438343e58f36 0x1a4c1828670847b 0xff2295c16f02e2 0x30a43d345818b9a))) (q (q (w 0x1c61445b79c1a 0xdac1b7850e8b7b 0x8c4053881686d7 0x1bec25f86f886df) (w 0x17ce4be898c8bd7 0x35545e580cd15f5 0x181a2facd2d1ad6 0x3dc03c860d8bda)) (q (w 0x188603b86468c27 0x20ec0ac815d023e 0x188e01286f905c6 0x1c4c336816b0d89) (w 0x198404282128c6b 0x5ac04286568427 0x582109c21302d2 0x14d43454637870e)))) (q (q (q (w 0x17a4130463d8d1a 0x1ec0ce8b290042 0x25922f4c5d1000a 0x192e12f8261036e) (w 0x193634981690d91 0x2662327c5cf0989 0x34ea332c37d06ee 0x78c14c45e98bd2)) (q (w 0x1ae646e8bee83c7 0x12e235ec263134d 0x112c15683d587aa 0x6fc49880db1262) (w 0x1b5e08d82ac8d9f 0x119a374c80b0dd9 0x11fc34b8d6102a6 0x1a7c1d186a90a66))) (q (q (w 0x24c46c68d9f0972 0xbbc55a811713e6 0x119e6bb8ca282a7 0x1aba375c0db16b9) (w 0x6dc5d646af9192 0x38c34c46ed89c2 0x14bc35346f581ba 0x1cae1d189aa8e1b)) (q (w 0x1d9e5778a931711 0xff23c5c1a10631 0x1e142cb41a38346 0x165e1fe81a311ba) (w 0x195a3c9c887132d 0xcac3c5479596b2 0x199c5ca86588f17 0x8461b8a608cb3))))) (q (q (q (q (w 0x13145a38bfb000e 0x847208a628f37 0x67c0aa8bfb003a 0x6ec0e485008f43) (w 0x38c0c0807110da 0x347425e8057004a 0x140614f819f098a 0x1314280856d102d)) (q (w 0x205c11f8de88a03 0x740108ddf03ea 0xedc5fd89a70bde 0xe1c280819f02aa) (w 0xedc3d0450180ae 0x1e962628057070e 0x1b323d6cc210301 0x1ed60ad882b00ee))) (q (q (w 0x940888bc90d99 0x1b323dbc29f021e 0x9414f8d4904e2 0x346c36642718f6e) (w 0x9414f827100ee 0x9c614f87b71056 0x19223dbc0711649 0x3740718b7f100a)) (q (w 0xa7c02b85ff018e 0xa7c08985cf02b2 0x1ef614f82710f6e 0x1ef45928d1b0c41) (w 0x140414f82710f6e 0x1d8c439895684e3 0x15c22f873f0d4a 0xa7c61982710a02)))) (q (q (q (w 0x50c0af45018b9e 0xa7c02b86218c06 0x1b8c1d580028f6f 0x38c32488fb0cde) (w 0x1d7437287b701ba 0xa7c1a98cdf07ae 0x140419084850b9e 0x17fc146400380ae)) (q (w 0x12aa337c0570642 0x351c06583510756 0xabc12280c507f2 0x2641168a7903da) (w 0x16403b866b0da6 0x20ec0af8d2d027a 0x1dbc1eb8cdf0cde 0xc8400186df0eb2))) (q (q (w 0x30cc138805708be 0x121428085cf053e 0xa6c2a7400381da 0x2cb430185ff03e2) (w 0x180c2fc850f0a2e 0xa7c6198745097e 0xaa459e88fc818b 0x173c06240cb8392)) (q (w 0x32c1a982c10a02 0x3dc2428d4d002a 0x15c14f8c330e82 0xabc5b88140818b) (w 0x362c11c82270326 0x98c1368d150e8e 0x17fc6a68015018a 0x3dc0b784850c06)))))) (q (q (q (q (q (w 0x1d142808741097e 0xa7c61980cb0b9e 0xa7c61980f50d0a 0x1a444b8868c818b) (w 0x121433a40cb80ae 0xc8431040cb8196 0xa3414f805706a6 0xc35386ab07ae)) (q (w 0x15c2ff83210196 0x1f5428085cf04e2 0x3143504003853e 0xa7c61982710006) (w 0xb4437a8c308007 0x67419740c58246 0x12945bf40cb84c2 0x38c369864906a6))) (q (q (w 0xaac06284850196 0x173c001811f0246 0xe138829f00ae 0x1ed2062c4a700ad) (w 0x31437d40f5958a 0x117c72a80f5020a 0x94001829f04e2 0x22541c64003837e)) (q (w 0x134a062c05903d6 0x67c3b441418a5e 0x32c2113c53503e2 0x120c2408311013e) (w 0xe2c25383af063e 0x14d420b838706a6 0x1d4358409f821a 0xadc04f427187da)))) (q (q (q (w 0x1734380877f0ea6 0x1b2417185cf0b8e 0x6fc38b80790ebe 0x1cdc02c87710ed2) (w 0x1ac204fc77b04e2 0x27c03880e70b7a 0x1d4a04fc77b04e2 0x1c0439b83d103ce)) (q (w 0x1ec60883e90d92 0x1dec04f80770036 0x6ec0fc81f30ee2 0x1c5c03c8b6505ee) (w 0x27e0df82e3037e 0xfba138c0890665 0x164a146c5370112 0x36dc18182490b72))) (q (q (w 0xa3425a82d91472 0xc673428d893a 0x1d44001877c8537 0x9437f85d10b96) (w 0x7f4168c8030557 0x7f217bc5cb05b3 0x24dc73443118b96 0x371449b431f995a)) (q (w 0x9c2190ca2b0916 0x21b473d42718556 0x138c2a58774865f 0x213c73d852f119a) (w 0x7c010876f098a 0x1d4197401f98c2 0xcbe17b81c9109e 0x247c0fb84db1549))))) (q (q (q (q (w 0x177a199c07d16a2 0x154427685170aca 0xccc36382eb03f2 0x1dd473283bd0e2a) (w 0x213c73d852f060e 0xac43be81fd05ee 0x5c15785cb0ba2 0x29c5a7876f098a)) (q (w 0x154217bc32f0c92 0xcce1de81e90c16 0xd9418b837714a1 0x1dd41de8333073a) (w 0xcbc3b7884f0a5e 0x17442e582f7038a 0xaac2e581fd0c0e 0xc44168801f0112))) (q (q (w 0xbde1368d82803f 0xb4639a853305a1 0xc463ba852f0edd 0x1c52138c1fd04e1) (w 0x213a197c1bf0ffa 0x136c4f84333877a 0x17244278e7b0a46 0xccc2a8855305da)) (q (w 0x127c2c885f08667 0x152442783b911ba 0xd461058205177a 0x39ec124824308c1) (w 0x23b473d42438be2 0x8145de8243093e 0x1f1473d42438416 0xd441218547098a)))) (q (q (q (w 0xccc107871510f6 0x1df41498b650562 0x1eea121c053065e 0x19ec5de43338316) (w 0x211c1998815041e 0xa4c1218079041e 0x14a121c32f0efa 0x1dd43b7852f00f2)) (q (w 0x183c26940538486 0xa142b743518ef6 0xb4c15580890606 0x14c1038201177a) (w 0x1dbc297832f0efa 0x96a029c2430eea 0x8fc40b42438502 0xe840238b28865f))) (q (q (w 0xe2e0cf8a7886ef 0x98c13686eb0d21 0x1dec2248c428773 0x1c5417c82630772) (w 0x5c155820f00f2 0x30121dcc1f90e8a 0x1c54274820d1522 0x242c28c886f0a7e)) (q (w 0x1bfc262876f0a5e 0x1dd40fc8745002e 0x8360fe877d0772 0xee40fe82d10ee9) (w 0x112457984e485a3 0xcac3e18e2103d6 0x1d14106801f05a2 0x64416f420d8772)))))))) (q (q (q (q (q (q (w 0xb3c224839f068a 0x13141958a9106ae 0xe6416f85088323 0xb3e2e482ff13b6) (w 0xb3e167844915e5 0x224168c44906a1 0x137c19387f9096a 0x14c0dd8307059e)) (q (w 0x1cd414686ab0216 0x1bfc29787510322 0x172c262876f0b92 0xaac1dc8775041a) (w 0x329c1c440538e8a 0xc6c19387f905a2 0x22454884df0e6a 0x1d442e586ff098a))) (q (q (w 0x1dd429787450b92 0x112464241918ede 0x17244ed8ad4841b 0x14c2e58333041a) (w 0x15fa0c8c7450322 0x14c3a281910686 0x13a46f185b28323 0x24ac22487b10ef6)) (q (w 0x7f402980890876 0x9c2106c7450322 0x8360c8820d11e2 0x100c21a801f0ba5) (w 0x1fbc28e89db0632 0x14c3a2820d0836 0xb62029c3110322 0xbaa029c0530322)))) (q (q (q (w 0xadc1e9419183fe 0x22042978774841b 0x328c5fd81cb0c0e 0x2240cf8c5b03e2) (w 0x131402984170556 0xa4c17780790ede 0x223c1c5864884e3 0x9c437f801f11aa)) (q (w 0xaac04483da84e3 0x1c52138c271109e 0x181a138c271037e 0xaac04482d303fa) (w 0x1dec307861083fb 0xaac0fe8303050a 0x81c1008bbd00a6 0x9c410787750a5e))) (q (q (w 0x2e2472441fd8ede 0x26243be4201877a 0x1dd45d6852f0fea 0x1dbc02984170402) (w 0x38c40fe807903f2 0x13a40cf8a4904e2 0xbe2100c4c50f8a 0x5c1558bfb0d7a)) (q (w 0x9c40fc8053082e 0x139c0fe871500f2 0x2d72029c4c5033e 0x21bc13186ff003e) (w 0x7e400b82ab05f2 0x7f438a807904e2 0x14c10087f70efa 0xaac04484f8802f))))) (q (q (q (q (w 0x264200bc0171cf6 0x13a4062401f8626 0x2eca029c3ad175e 0x37540f88c5b036e) (w 0x1542044c19f037e 0x67c3768155072a 0x2a1c1c640c59baa 0x1bb406285ed0e0e)) (q (w 0x1640aa831b033e 0x3160df8dd5098a 0x2fec1c7883117cd 0xc6c388819f0e0e) (w 0x1f220fec1bf02aa 0x1e406285a5043e 0x131438884cf01ee 0x2d9c0fe40c5837e))) (q (q (w 0x17ec42088430b76 0x33d40e58187018a 0x7a401f8b791baa 0x13143e2819f00b2) (w 0x38a444b40c5837e 0x1c220fec155033e 0x81e5b382018c22 0x16943e4852f03fa)) (q (w 0x1c4426780f700f2 0x7f60df819f098a 0x152c138c39d0c19 0x29840fe8bad1082) (w 0x2c646f4800b008e 0x1e413780c503ea 0x13143e2819f01ee 0x3402062c2a9037e)))) (q (q (q (w 0x1c5c33f85d10882 0x2bfc13a82730e12 0x7f60df81c917c2 0x72c0c380cf11f1) (w 0xfc1384285837e 0xa1465180470a96 0x3dc03c86ed1082 0x846ef81fd0f8a)) (q (w 0xc6c062881708c2 0x67c00b84c502aa 0x2bfc10041fd837e 0x1f246f4852f1946) (w 0x3dc03c85a504ea 0x377c388819f099e 0x6fc26280c508c2 0x27b438340c583fa))) (q (q (w 0x1c4407b807900ea 0x6fc062884110da 0x19fc11986b483fb 0x38406780dd0e12) (w 0x8145ef81fd0312 0xc6c38b8bad1082 0xc1c0cf81f102aa 0x6fc06284c50bde)) (q (w 0x1e4070820083fb 0x1982100c1bf01ee 0x1d403187070506 0x1f2429782010fd2) (w 0x1c4426781fd0b4a 0x13142f781550636 0x6fc062886d00b2 0xa0c103870683fb)))))) (q (q (w 0x80c38986610a5e 0x205c11f8bdf0292 0xc1c02c81fd16ba 0xc6c062886d03e2) (w 0x3dc03c84c502aa 0x3160df8711033e 0x171c38c80a11a2d 0x1c4403c852f0c0e)) (w 0x19fc0b383ed0e12 0x1fa41188817019e 0x1ad4062807b00ea 0x2860df80f700fa)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5111736738432645308856166536142880),(1,8389353535),(4,98967590600846),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,14362001441),(10,16107659376),(11,1982578),(13,133603213303943),(15,9335169526511208890573),(17,133604018970759),(18,516155),(19,475416732267682800230327599136),(28,66497856824778177679360139),(40,121509457936414),(41,4685674892441263819222228312391697),(42,62871669594184056575180936),(43,639039),(45,72846267115957694573904048),(46,139103657762927),(51,118208171491473),(60,1572993),(65,1035945575932190859),(66,16174522521),(67,114910240563337),(68,73450840764782841764905024),(69,1085494517749383337),(74,44131105699797613446176793),(75,8892326058356624269457),(77,6855736722962762919847370011443225),(78,101716906614955),(79,41210733355903205834535843832631918618),(80,8523328085799343751185),(96,66498742214450520209424524),(97,995394484165582994),(98,16242237504),(101,7084391995301724078143),(111,118208171499662),(114,132502762283147),(119,4722875425365625643025),(120,1121529914053157037),(121,63173790476715710720688274),(122,102265252954170),(123,12885426239),(124,121502142447690),(128,972877035583225992),(132,8043618172539943247899),(139,8043645194137707954209),(141,1695889),(142,8117553796212875042955),(149,1134992875118633051),(150,544759510679549846363074363538),(151,1139547611097399374),(153,36558191914900458220800452084559372427),(157,12550332503),(158,102816686456970),(159,7969804172997873025160),(160,576525631073640507),(161,644075225155715142),(163,896281202871910422),(164,132503232209073),(165,8375384821547146109007),(167,9150422813657874776121),(169,65894426874091639941636124),(170,15503999174),(171,9150449837458353037343),(176,70376663924814),(186,32040223802813787805122570),(187,13892837523),(188,102266662420652),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(200,4169256927621634318353),(203,118209849499795),(204,76171477306276163790143656),(205,1121529914053157045),(208,113813212414094),(209,8966158072847431033040),(210,126458401448087),(211,11879653526),(212,968371786554097694),(213,900811744359817350),(218,900821639964467334),(220,128103306305670),(223,193),(224,118761685950611),(225,576517382991372350),(229,102266125508746),(231,1035945572643561502),(232,16980312221),(233,1121529913046417589),(235,1080982118203474032),(238,136904768585912),(239,1121528813870252205),(240,16980517080),(241,623991301078203788449511563296),(242,73148498300592591559082014),(243,3948013104425213583391),(253,123616834470152191827386402),(262,69820078277705758409187360),(265,8892195420977785741343),(266,1085489019654225950),(267,39881302521181481522378353767756202124),(268,131957033328807),(269,117661569982575),(271,576525631073640510),(274,16980517071),(275,9150377787560897142891),(282,133053390717097),(283,9297870661063897899023),(284,136901748523174),(285,19940793260981850140194676532354359330),(286,7600923336368410181665),(288,8486497688185728516296),(289,136901144289430),(293,8855085735304879136783),(294,136905372598441),(311,1089998118584795305),(315,576527280139591742),(316,1094501717474140307),(317,118209111056522),(321,508950193299922958),(322,74960263838162378227269766),(323,1121529912375025817),(324,563014832191529022),(325,118761685901447),(331,32989308665898),(332,14362820694),(333,4722929497701433958479),(334,120409073901703),(335,1294399),(336,8855419042361449373723),(338,1139547609352495308),(342,864778000343892001),(345,16107036751),(348,84122774093854),(353,563014832191496254),(354,139101912785034),(355,14765686929),(356,7382859843),(357,475416127804718949719674978335),(358,16241320039),(362,1139525068826968235),(363,139103053226129),(365,599232500292505204447992463560),(366,8560329705974331482318),(368,4058770143805837008938),(369,12886196287),(370,563013732679901244),(371,8855148809893817745441),(372,7600851283172822016144),(374,1085481871889268902),(379,4612230989720387321881),(382,131953878491194),(384,1035948325248549011),(386,16979796113),(398,8966198605240050049054),(399,16175030425),(400,16712081627),(402,8486466158589753491595),(404,7969961829224621981831),(407,127006009630870),(410,9187523502031762817175),(416,626472924402985975673557475504),(418,1139547609419358381),(422,113809252540446),(426,127007620407462),(427,74962330121229603585056975),(428,9187573055373639868629),(431,132506722214096),(433,130305953980587),(435,14228791503),(437,495454789460172877),(439,133606166192275),(440,20605062405910310313730373769880633369),(441,508942495779119121),(442,576523981604708414),(443,981898531509198990),(444,86871888756769),(449,16980312209),(450,7969475375035735818254),(452,481935193277063238),(456,623997044361407791259945992392),(457,1035947225669755014),(459,66499000698578623949652111),(461,927828394523099279),(466,563012082808250445),(471,409872651033993247),(474,116562259992721),(475,14429978687),(477,8855301932278463569979),(480,4058644027621966602257),(482,132505379938449),(483,113810125013019),(484,14698094737),(485,481935193411149850),(489,8522904704549994856480),(490,118761685434513),(492,69521278372141445292310662),(498,8523368657784785199302),(501,76171181784516135439695902),(502,133605092876435),(510,1094496220117393614),(516,927825093571960856),(518,16980246733),(525,132506655105243),(527,531473140380483654),(528,45339440894798428784295962),(529,531473140380483606),(530,531473140380385302),(531,531472590289027094),(540,9335137995265630986447),(543,69821000682463438163107872),(551,7933005262641651941512),(558,1121528813870055577),(560,15503655090),(561,50583642456138),(562,121502142447642),(563,6124945101543614930976),(564,50033282596890),(565,684627416971264024),(567,12349202567),(569,113813010768017),(571,4612231018861204095058),(572,136905372704925),(579,7600761162795520892959),(580,16712106137),(584,121510733349021),(585,292768064666468384),(587,84122774093910),(592,563016481593196636),(593,544997684231733304),(595,481935743771074586),(596,9150449839109366169734),(598,702645114417717281),(599,623997044361407779714067169424),(600,486447589735653418),(608,797205857883873336),(609,1884387),(610,1982691),(611,75264118755188602257924300),(612,2454431560583041301546289728946210),(616,9335174029561080225960),(617,70376663924795),(618,69819635339673557797175325),(619,981886435136315482),(620,797172872199274527),(622,105563720433774),(631,1135039612752470235),(632,114363102224523),(633,1135026961186938955),(635,563016481794539582),(636,7919747134),(638,127008761372807),(639,8855301933380122583070),(641,133606166364295),(645,1135009371148263485),(649,1117019165250486383),(655,170161290326065379612711287315088955375650),(656,37783396267791064020287513),(658,8855148809891133005857),(659,132505044082827),(661,9335169459979681013789),(672,4722875449006535335984),(674,60148118291459210752548878),(686,136903225057464),(689,1080990367291924544),(691,9150296712868308394014),(692,8597218681173321253006),(693,8892299034010014261387),(700,72846488431801645016768544),(701,15436726383),(702,1010196855453372303454191026242),(703,16175038679),(704,133605495595214),(707,16711393425),(708,9187514494833112236232),(709,9335174030110903435477),(714,770174366729855055),(715,8966203114341464228055),(723,75264524637602518908133576),(724,38690238458687544080433209),(726,4722659249284775665693),(728,9187455916698049331334),(730,1080990362997014590),(731,74961887246204911702032503),(734,8966153565948462940307),(748,12416393279),(752,75264635110867839376048262),(753,10268844125),(754,14429692049),(756,1695879),(757,1035930176594927674),(758,113262583472192),(761,936862532618076299),(762,132501822709905),(763,1135039612752453840),(766,76168857494728210399887390),(768,120410952949894),(770,1085470326547366054),(771,70376663924798),(774,7600923319873453948990),(777,113262583529536),(778,121510599254173),(779,15089887040847405711394),(780,3318029),(781,9150625497639460143256),(782,101167217819795),(783,1103514964244193426),(785,1035933477478645823),(786,9335174029561080455375),(787,127008022921375),(788,118208171557006),(789,1085470326547333259),(790,2039961),(791,119860592762970),(792,80273610948675),(793,14497259731),(794,8855301933380123099169),(795,113808044376174),(796,15052993570294320398402),(797,102815478571147),(798,126454038650904),(799,3187027),(800,118761685377159),(801,1035941172583776318),(802,711649014735487006),(803,1035908187906162790),(805,1049441529058607254),(806,9150296712871999447073),(807,1859771),(808,1080944184179867760),(809,616567892008640794358029500486),(810,113810125070475),(812,539789010548616072404778049552),(814,66800715536541482602315915),(818,121509928083591),(844,702641815480746012),(855,76168082564871418391527452),(856,1116972981198831736),(860,74962293182698312127078598),(863,8929309626193575100575),(870,837749804301860922),(871,118208104464417),(872,133053390659753),(873,80273610948714),(874,927821796849270862),(875,932350686586437665),(876,981864992377716826),(878,963884683359748235),(880,517964540790104090),(881,3948067152569081397327),(883,76171477306276165937881288),(884,120411020009617),(885,127008022921369),(886,9150666051479267647654),(902,85769491177500),(917,136903963369553),(926,539798076791232854780308357137),(947,9187564043223227007144),(960,1094495120471548102),(961,131956832059503),(962,14832836817),(963,113813011112078),(964,4464607518978239905862),(965,8523364152535823220878),(966,1094492920978464918),(967,8486484160886587252763),(968,1121528813870031014),(969,8486475169637500330190),(970,376377297884456691142991544344),(971,675572933414297626),(972,9150666051479267770566),(973,8929264580850915565734),(974,74962256293718157952106630),(975,136904432885932),(976,8929264587448522490015),(977,963857191877664907),(978,1089998116302872639),(979,136354878636151),(980,131956831281259),(981,113812742217870),(982,8375659570264963956874),(983,136904768397462),(985,109962371203209),(988,414381199000559647),(991,995401079087382592),(992,1121528814205984944),(994,15571149026),(995,136905372786914),(998,13960290457),(999,16175005903),(1000,118208171548814),(1001,118208171557017),(1002,10671571097),(1003,13892837530),(1004,963850593868234838),(1005,9297875165764312416380),(1006,4722659249834732945440),(1009,75264524642109967430238414),(1011,1134987379708313724),(1012,864771402066083904),(1014,936862533758861451),(1016,16980312271),(1017,1040449725382910154),(1019,16980238489),(1020,16980353224),(1021,14765711513),(1024,16174620811),(1028,16174973137),(1030,1135043459901522039),(1031,133606166782136),(1035,15503605910),(1036,10671562897),(1039,14315123807345938333762),(1041,1117010367815278650),(1042,1117010365936230430),(1043,1080977170870689822),(1044,846779546632274067),(1045,10671571083),(1046,87421510426771),(1047,102815008759955),(1048,120411020517523),(1050,82473171107974),(1051,842260551895662682),(1052,87421510402187),(1053,102815008735371),(1054,7084252354570109820987),(1055,113810125045910),(1056,1117025761380720704),(1058,73148867505741176723619984),(1062,16108011631),(1067,136355683942519),(1068,8855279415932480438384),(1072,102815478571155),(1073,1035941176878686272),(1075,131951999442974),(1076,1117019164310954048),(1077,15571148998),(1078,15503540366),(1079,562985691509030944),(1080,1035941174596984862),(1082,113260301770782),(1084,8486340029205837258813),(1089,14497153181),(1090,132505849749704),(1092,4722659247634971361311),(1099,136903694655654),(1100,133056343752823),(1101,8486340030308973068315),(1105,9187577558973267247304),(1107,4611978786491785805853),(1110,1135039612819210412),(1111,16711885004),(1114,14497251528),(1115,65289816381322892860866696),(1117,16107815023),(1118,69521204589669852747317382),(1119,8043483061248158343201),(1121,4169256928722756698144),(1122,4722929496600848326685),(1123,8486466158039661658246),(1126,114363102060679),(1129,16711868624),(1131,6530723898583773806624),(1133,1089987120783999126),(1134,132505379938511),(1135,4612194985665601798224),(1136,9298280541962813178057),(1139,12684992654),(1140,11409891470),(1144,132505916866767),(1145,11141234737),(1148,1116998273120706712),(1149,87421510361227),(1151,9150670557827942711496),(1152,76171182054764002408931386),(1153,118211393167510),(1154,8855301943827094438029),(1156,1089990971021205705),(1161,995415378779332754),(1162,1040449725315760270),(1163,133603213492374),(1169,1769677),(1170,12349333651),(1173,14564384972),(1174,7084401006900703273116),(1175,11141374099),(1176,864778000343957537),(1178,8154429270512010625174),(1179,14832853192),(1180,14497161361),(1185,76171182054767300943806523),(1187,1802441),(1188,1080981022584717456),(1189,4722929492202801815581),(1190,38690090857706758429335614),(1192,1117019165250478158),(1193,1094495120471548054),(1197,4612095881731566354463),(1198,126456320352314),(1199,14765629585),(1200,576527280475324478),(1201,136903627784342),(1202,102816351092904),(1203,138554371711148),(1204,563012083009732682),(1206,14564294809),(1207,4888575734110755161662079082168345),(1208,4243233072696968011855),(1210,481939042305957930),(1212,69823804974949733592563880),(1215,936862535235395729),(1216,14698143883),(1218,132506655146153),(1221,986406526565703814),(1223,75263602093174967797030929),(1225,562999985160208413),(1226,1117024664419229808),(1227,8486475169637500305608),(1230,113810863366283),(1233,136354877857898),(1234,8486466158589753508040),(1236,9187577558973267239112),(1237,136903963369680),(1239,75264487744112722557165768),(1240,4243215057748501389391),(1241,15906570445),(1242,139102718132424),(1247,136904701657257),(1249,127008761307271),(1250,409860555399315487),(1253,1080992019110232231),(1257,508950193568473105),(1264,1040450275608510671),(1266,4464404833902377828377),(1275,1121529914053157077),(1277,119861331779735),(1278,13758603409),(1280,596758433233301061579059953696),(1281,133603012108435),(1282,9298280541963484373200),(1284,8596759261228663439377),(1285,4722659249284775673885),(1286,127008023134343),(1291,4612231017210325770269),(1292,968361341193633816),(1294,10671497351),(1295,139103053750487),(1296,34760676084064395415216207),(1300,75264524642109967228846280),(1301,16712081628),(1305,118210050703507),(1306,932332543839125638),(1307,972895731106177177),(1309,8929206035155875692742),(1310,1085494518957662409),(1312,132506990485703),(1313,113810863341703),(1314,118761685827737),(1316,127008761258150),(1320,16175038676),(1322,138554640228553),(1324,65289816507438526236926088),(1325,4058765631409378418702),(1326,133605160050835),(1328,1089973375546343570),(1330,534855082600846817327569305679),(1331,9187564032779745624237),(1335,9298280542513307295960),(1336,76171514204273961841959128),(1337,9298280542513911234761),(1338,139104932921525),(1339,1135044011537080521),(1340,102815478497427),(1345,136903627743435),(1346,623997044361407791259610415304),(1348,1135039612752437449),(1351,1080983764786307162),(1354,8486479672687237652682),(1358,127005405356167),(1360,126458467835994),(1362,1135039612819472587),(1364,136354878414967),(1365,1117024664487215272),(1366,14430109849),(1370,8892303507919404015649),(1372,9150666051479267909830),(1373,1121523315305160857),(1374,517963990832963606),(1377,119861331747017),(1380,9298280541962477576307),(1382,139104932790453),(1383,136353267253359),(1388,70428415458710186940809350),(1394,138552290541679),(1396,98967590625448),(1399,98967590600871),(1400,10671562894),(1402,10671538315),(1403,116009685147786),(1406,1089998118249488541),(1407,968371787896504458),(1408,4612230989720588820512),(1410,14832697501),(1413,563016481593212990),(1415,132502762373262),(1416,113813011087499),(1417,132505044336782),(1418,981904030141407378),(1419,896279553872953431),(1420,102265722617994),(1421,16175038669),(1422,102266393952422),(1425,132502292406414),(1427,114363102445727),(1428,981898531508961418),(1431,14765645969),(1433,118208171557003),(1436,563014831989858363),(1437,66498447057536491931697290),(1440,770176016601333834),(1446,113810125045907),(1447,98416425255046),(1449,35667554925223303646330918),(1450,102265722724494),(1451,118211392823431),(1452,4612194960923368357905),(1453,316950432936937920507253448730),(1454,15503655062),(1455,80273879416966),(1457,118210050646163),(1458,32989308600346),(1459,1040455773166624934),(1462,576525630670954558),(1463,9187564042676088807631),(1465,101165741260938),(1467,517963990765748250),(1469,972895729025728659),(1471,87421308977238),(1472,8855419025868774957083),(1473,98416962232458),(1475,1135039611141693582),(1476,1121528813870399654),(1478,121510532079773),(1479,119310904434841),(1480,91819892392071),(1481,4243246592293017018410),(1482,4612167953620597694493),(1483,8043712773423704948874),(1486,1049465171377447046),(1488,87421711663243),(1492,76171514204273961841918163),(1493,7084198277837396107289),(1498,9335142493917321765065),(1499,599232500292500697545736077446),(1505,126456723005504),(1507,1035908187906162799),(1508,1302663),(1509,10671562887),(1510,14497251473),(1511,134704805904540),(1513,896275155826376783),(1516,101164868780166),(1517,569518312424488120049822457914),(1518,569508637365048019613859307578),(1519,864790096045736000),(1521,1094502817254269129),(1523,8043645166094993940544),(1524,8929260065147532607526),(1527,74962293182698311858643142),(1528,3800425643785434161174),(1530,133603548201018),(1531,8486484121854260568154),(1533,8523413693231168536710),(1534,1089998117913944221),(1537,127008760971335),(1540,1139547061341700269),(1543,133056410869895),(1545,14429937823),(1550,76473487377727441545355410),(1553,16174629033),(1554,118208171581587),(1557,87420973473808),(1558,118208171556999),(1559,968361340858089606),(1561,1761439),(1562,532377692582626275441148887190),(1564,4058639521273291726862),(1565,14429708423),(1569,1121528813870317752),(1570,87421309010058),(1573,103916399698089),(1574,138553096478876),(1578,1802329),(1579,1035941176476033082),(1580,810742502202146832),(1581,127008761053319),(1582,127558852501670),(1583,14228791441),(1584,11812397191),(1585,1085466478122352670),(1587,101167016583339),(1588,7896039716350438858782),(1590,12483764393),(1592,517972787932479526),(1593,132505916866772),(1599,282280554021248162594078130194),(1603,131957033476281),(1604,13893189777),(1605,569519219266552935536223912070),(1608,126454441304094),(1612,972895727415115923),(1617,11812520075),(1622,16174882969),(1624,32989308665882),(1627,131957301805227),(1633,292188609947429303471884066854),(1639,14430109900),(1643,14429864071),(1646,1794183),(1650,9187568539678377894089),(1651,4722897966455654572094),(1652,133053390438535),(1656,1117025762320244814),(1657,8043712753078981705863),(1658,130304611582118),(1666,136904030412957),(1667,8523413690482456576143),(1668,4612231017210392829981),(1670,9298194954321929101383),(1672,10671571079),(1676,569518312424582741825109966982),(1677,10671595667),(1678,133601804148883),(1679,8965982402221433806912),(1680,623979812408632776197363204138),(1683,15503007815),(1684,10671595659),(1686,10671538321),(1688,1121516718302814411),(1693,13893058695),(1695,1116991675178483832),(1702,4612194984015327404061),(1708,76168156315814517358854174),(1713,837770697841623155),(1715,9150666051479267491982),(1717,10671571089),(1718,113811266027659),(1719,8523413693231168536719),(1722,995412625906122888),(1729,562985691509096480),(1734,14497210513),(1736,14496800913),(1737,10537345169),(1738,4612194960923368349713),(1739,810742502202245148),(1742,10671472667),(1743,14765203601),(1747,1035948325181448397),(1748,130304208887976),(1752,120960776306895),(1753,1117019162029252638),(1757,833234654902837280),(1759,16174940336),(1764,16711811229),(1766,16175038609),(1768,132506722099376),(1770,15503655088),(1776,12685058214),(1780,98967926169768),(1781,126451824091242),(1782,981883686357368922),(1784,1135033564296872055),(1785,1117012568717582426),(1786,1117010365802012700),(1787,1117024663345487984),(1793,9298140900131283918875),(1794,72846304009446391815987376),(1796,1117019163908300858),(1797,124808999395466),(1798,136355684073591),(1802,1117024656970113136),(1804,1080990362393010288),(1806,1089997567486255182),(1808,1040450275608486038),(1812,119310837670039),(1815,5608373210489706479640),(1816,127008761061545),(1817,963857189662777374),(1818,126458199466090),(1821,1080990368768385136),(1823,14698143891),(1825,1117010364996706320),(1837,8043492068451037167649),(1845,8486484144393913065499),(1847,102816350814342),(1854,138553901154415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457762 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9c0ef839510d5 0x7f60cd84f504fe 0x11042d98d270849 0x1c4c0fe87170b3a) (w 0x33c131867f0142 0x205c2308709018e 0x1d43f4823107da 0x3140df807900f6)) (q (w 0x1c2c09982ca8143 0x171c2e685810e32 0x378412382730f46 0x328c10285cf001a) (w 0x1c1c35a839b00fe 0x347a099c1bf0032 0x15b404441fd837e 0x4cc40b823f0292))) (q (q (w 0x19840508711036e 0x6fc0cf80c503fa 0x160420a8c728113 0x205c3d18e29085e) (w 0x8ac124824704e6 0x20046518205001a 0x224435801d00fe 0x2840cf80c503fa)) (q (w 0x52200ec1bf0cc2 0x2262308dd50456 0x1fa200ec0c5003a 0x3140cf8ca30a06) (w 0x1e45044133837e 0xa0a0a4c6610e26 0x7e40a4886b0636 0x284383801d0e26)))) (q (q (q (w 0xe6c09981bf0cc2 0x2840cf80c503fa 0x203a00ec1bf0cc2 0x884050ce31035e) (w 0x7d443681d5018a 0x4ce0df819f003a 0x14520a4c5810afd 0x2fec25e85cd17ce)) (q (w 0x149c2f687070292 0x4cc0dd8711000a 0x3140cf801d10da 0x173c58c4133837e) (w 0x67c00e81330293 0x17c383401d818a 0x52602c81488267 0x1e4044821f0e25))) (q (q (w 0x6fc062871101ee 0x884293860c836f 0x3dc03c81b7035e 0x3140a481f503aa) (w 0x7402c886d033e 0x5260df87090b3a 0x6fc5ef819b0441 0x3140a487170142)) (q (w 0x1640fa886d03aa 0x2860df819f003a 0x21ac35a832b0265 0x6fc0d381b301ce) (w 0x4ce0cf805903ea 0x39c383805f0d69 0x8ac40b8aff0a4e 0x2840998bdf0442))))) (q (q (q (q (w 0x16443681f503aa 0x6fc0cf8661003a 0x25d4383401d818a 0x11c2e689150e16) (w 0x382c031886d0376 0x1bb425e88170e22 0x8ac2308275033e 0x80c1048bdf018a)) (q (w 0x28600e81bf0422 0x1c5c05082770e11 0x14bc115846104ea 0x80c104871317be) (w 0x1c4407b80790422 0x28600e80c5037e 0x1c4a099c5cf0509 0x36a43e085c71a42))) (q (q (w 0x3754388813304ea 0x12f440b85ed0376 0x1fa41188aff17f6 0x1bc0f88ca3018a) (w 0x28454e819f03ea 0x1c5a099c1bf003a 0x1c24099827f04ee 0x1fa42f6823115fe)) (q (w 0x7d46518a9d00de 0x740508dd503e2 0x3dc03c819f018a 0x296c385401d837e) (w 0x14ec00e85628143 0x13140f58b668267 0x14d40b041498f16 0x1a3c307859b0d1a)))) (q (q (q (w 0x112434986830872 0x13dc34a41618d16 0x14d402b8161034f 0x1a4c345859b0d1a) (w 0x2c2c34a41618892 0xd5c0a48e04835f 0x11242238555098a 0xd9c0b087f306b6)) (q (w 0x52649586830886 0x173c13c8d3b08d5 0x15fc34741b78d06 0x5240db801683ab) (w 0x24ac0b087f306ba 0x526221868306ce 0x174434a80030d0d 0x586012867d0b96))) (q (q (w 0x5a0dbc961002d 0x1a4c2e785cb035e 0x52434685370892 0x58430341af82c2) (w 0x52434681fd8a6e 0x81e2e680168403 0x112434982010b32 0x18242e486948403)) (q (w 0x80622486930402 0x14ec1d68bd30f31 0x171c26281d50467 0x1124495895f0cae) (w 0x80434381490d1a 0x17c20eac4470ff2 0x195a11fc2b10aea 0x342400b42498bca)))))) (q (q (q (q (q (w 0x11fc58281a30cea 0x110c22388090afe 0x6bc33e84490d26 0x9c60ea86950402) (w 0x179432b814b0465 0x1a3c28c894b0cea 0x75434a860904e2 0x6bc33e82010d0e)) (q (w 0x1a342248693088e 0x7f40a4414b8292 0x1a4c347860f0b36 0x1a340a5868b0892) (w 0x1a2c2cd81a6835f 0x52c33e80250d26 0x112434681490a6e 0x11240a5892b003e))) (q (q (w 0x69e22181af1012 0x5c34385171441 0x14dc2e785d111fe 0x524223868d0d16) (w 0x110c0d788090296 0x1a320a4c449034e 0x1824345859b16da 0x52e0b086950d26)) (q (w 0x12cc63983df0f25 0xc542b541a791e2 0x7560a484b4835f 0x754120858114e5) (w 0x5243e7814b0292 0x75619583e48297 0x1e042cb41fd877a 0x80420d8a3a8403)))) (q (q (q (w 0x80625984310806 0x19fa119c5170941 0x1542107ca17041e 0x29c4349820f0466) (w 0x19d434381a3002e 0x8041938b05126e 0x52c34a84b308fe 0x88c23041a38292)) (q (w 0x1a0c4a6868c8403 0xc0a4814b03fa 0x5c34986950c12 0xc6c1c4868c841f) (w 0x1a0c1078ba90862 0xe8c0a4814b03fa 0x94c5c4420f8346 0x6da119c4351886))) (q (q (w 0x1a4c341868d0a6e 0xf7426281fd0466 0x68c404820f0d0e 0x1a4c30481490296) (w 0xf7434a84c50466 0x68c404820f0d0e 0x5860b0814b0292 0x1a342e683890d0d)) (q (w 0xf7c218831b0d06 0x68c1d1880902c2 0x7840a4814b03fa 0x6fc1db414b8292) (w 0xa74011884482c3 0x10dc0a5846b16ae 0x34b441d8149086a 0x19d2011cb6301ce))))) (q (q (q (q (w 0x1a32077c65701de 0x44407741a38a5e 0x19fc03c862900ce 0x1a3c00580230cfa) (w 0x39c53240238296 0xf432b8683075a 0x68c011806100e6 0x8e0a5868f0292)) (q (w 0x1ce0118a1902b1 0x572077cc9908d5 0x3ba0dbc0231432 0x286403981b70c82) (w 0x181a011c1490046 0x24c2039c07902c2 0x3be011814917fa 0x52c34781a300e5))) (q (q (w 0x6de106869480e7 0x19fc0b0814b0d1e 0x1cc2cf868b01de 0x13a43e241fd802e) (w 0x1a3c0ff80790a86 0xe8c262867f0296 0x179424e86570966 0x135433a420d8292)) (q (w 0x1a2c07781fd041a 0x1a3c03985fb0b3e 0x5c33f81610296 0x5ac12440738cfa) (w 0x8c33b867f1262 0x7f62e3807281df 0x3bc33e867f036e 0x6de0a5868f02c2)))) (q (q (q (w 0xefc03787ed08d5 0x7e432b8a5d0516 0x7f434a886f1b2a 0x19f401186770cfe) (w 0x52c347807301de 0x317c3ca420d8292 0xd642e389ab0d2a 0x19f433f814b0d1e)) (q (w 0x83e0db80ef00e6 0xea417281fb0af9 0x237c1d282b71602 0x7f4275869510de) (w 0x1a0433c820f0d26 0x3bc33e867f0d12 0x52c34781610346 0x83434181b70d16))) (q (q (w 0xffc11d41a38d1a 0x177408381390a3e 0x19d4285886f1b06 0xce4246848f0d2a) (w 0x68c23f824107fa 0x155407781b7041a 0x1a0433c867d00e6 0x52c34781490d12)) (q (w 0x19dc33f807902c2 0x38bc34740238046 0x8a039c47f0296 0x1cc34a40ef8b9e) (w 0x1a2c16682c280e7 0xb0433a80ef15fa 0x52c347869500e6 0x8c2e5867f02c2))))))) (q (q (q (q (q (q (w 0x6fc011c149096a 0x12bc5da83ce80e7 0x171c00b40ef86fa 0x4e6204868a820f) (w 0x1cda0a5c5351725 0x3ca0d1c67100be 0x6fc03c40d181a2 0x78450f857e80f3)) (q (w 0x7862aa85d2836f 0x1ae20fdc5cf002d 0x7f62838315067e 0x24da106c47f0f71) (w 0x1dc2107c3fd17c6 0x1dc210fc777043e 0x15c30382338a6a 0x2aa411dc079070e))) (q (q (w 0x205c3b44249899e 0x92605380ad0492 0x290a119c2330ed1 0x16d2138c07b19e6) (w 0x82c1c3805718ba 0x6ce03c81f10366 0x6b42e588ad043d 0x62c47481b303d6)) (q (w 0x62e03c838700ae 0x11820d6c0790c6d 0x20a411d87690546 0x76c11381ac8367) (w 0x8b415782451a7e 0x1dc4124818b0366 0x6ce13886b08317 0xef41a789690eed)))) (q (q (q (w 0x31c418d8b11073e 0x67c03a8769097e 0x6cc03a81f70326 0x173c3bf80170ee2) (w 0x62e0c585cb0ba2 0x6ce2e7886d1c19 0x1ac20edc18b00ea 0x383403d819f1466)) (q (w 0x76c2e781b310ae 0xf4436418b8316 0x3842db41db9552 0x1e9c1178cd70d62) (w 0x6c358421f9c1a 0x5ac461422786de 0x98c30286710eee 0x11bc66b80690d92))) (q (q (w 0x215c51986b100ee 0x740f881f9044e 0x87c2ff886d033e 0x1ac20edc18b03b6) (w 0x67c42b8a33181e 0x87e0c5821f0b9e 0x67c31580530eed 0x1e4031867103f2)) (q (w 0x312c06d829080a7 0xabc23088171bc2 0x67c42b81f100a6 0x1cdc0df85cf0366) (w 0x87c0ed85fb0316 0xc3a940539552 0x6ce2e585d10efe 0x144c0d9805309f1))))) (q (q (q (q (w 0x1e414d41b38316 0x6cc0f68a7883b7 0x1ac411680dd102e 0xa7c0d9c07700e2) (w 0x1a403186b0843f 0x5f40f48c5a80d3 0x13140298e0d0392 0x72400d817c844f)) (q (w 0x2041cd822700a6 0x2b3c10f84f90366 0x173c51988568037 0x1a4029822783da) (w 0x87c303801b0ce2 0x5a00dc079159e 0x89c0c540538b7a 0x6c03a807b0d62))) (q (q (w 0x89e5b6876880d3 0x95c13e827315d1 0x31c0648693045a 0x1d1c5b38226845b) (w 0x1b2410f8771045a 0x62c0f681c50366 0x6c03a807b0d62 0x1e42e784c500d2)) (q (w 0xf5c60184268367 0x17445b387470ea6 0x1a429a8769002e 0x7b42e784c50ee2) (w 0x181c00d81b30316 0x6e03c821f00d2 0x116c24486e9179d 0x1b3c14c859d02ae)))) (q (q (q (w 0x24c415686b50526 0x1ba41fe8d9e80d3 0x1c1a0c5c44b1b1a 0x1c4c30385330dae) (w 0x87e03c84d28367 0x17b2113c45b0dd1 0x1a4156821f0236 0x8b6367882480d3)) (q (w 0x31a462f85850b81 0x8b422d818b0976 0x5940a9422d863a 0x62c6fa845b044e) (w 0x24c4156822d02ca 0x24c422d84b882a7 0x55a113c2ad079a 0x62c41280130b3a))) (q (q (w 0x55e49882ad044e 0x54c034c06917e9 0x3534361415382ae 0x1b1418286cb0bc6) (w 0xab449886970d6a 0x62e243870682af 0x181a113c0511b3d 0x1e40b285250e1a)) (q (w 0x54c17181570366 0x32b4113415380f2 0x367c04b8ab482af 0xab40a983cd1262) (w 0xc381406980d2 0x54e4a186ee812f 0x396c333873d0e9d 0x1bf20d9c70b0eaa)))))) (q (q (q (q (q (w 0x5a432b42279b06 0x5ac33b422d8cb6 0x472116c22d02e6 0x322208ec3610922) (w 0x1e40a0423b86c2 0x8ae11580168283 0x1312124c573002d 0x15c400b42578aaa)) (q (w 0x9de2b6801684e3 0xbe213ec561002d 0x1e417d428380f2 0xa6e03c82f2851b) (w 0x5a14ec55507e9 0x1e42d7429f8b06 0xaae1ef80168547 0x5a161c3e3002d))) (q (q (w 0x15541f942cb87ce 0xb3e2aa83f6859b 0x177a168c0790a79 0x1e42ed42d380f2) (w 0x8be117801685b3 0x5a16fc585002d 0x1e417a42318462 0xbae03c854285cb)) (q (w 0x2102177c0790fb9 0x1e444442f38aaa 0xbe648b801685eb 0x5a17dc5551475) (w 0x1e446242ff93ee 0xc1603c8ce68607 0x2582183ca03002d 0x155453b431180f2)))) (q (q (q (w 0xcce2aa8908864f 0x29821a1c55519c9 0x155454243518aaa 0xd6e2aa8a6e86af) (w 0x1afa1bec0791299 0x1e45ad438b8aaa 0xe3e2aa8856871b 0x38321ccc5551131)) (q (w 0x155470e43a58aaa 0xeb62aa8cf08753 0x2fa211ac5550469 0xd6400b43b78aaa) (w 0xee603c842086b3 0x5a1edc55511b5 0x15545db43df8f1a 0xf962aa8c1c87c7))) (q (q (w 0x10fa137c55504dd 0xff400b43e780f2 0xe462aa839087d3 0x1b421bac07906e9) (w 0x155416d43ef8aaa 0xfce03c85ac85b7 0x70a1fac0791415 0x1e42a041c380f2)) (q (w 0x66e0cd801687ef 0xfaa078c0f1002d 0x1e432143eb80f2 0x7962aa81e487f3) (w 0x5a1fec5550c3d 0x9e400b41d383a6 0xc7618e801684f3 0x235a1f6c3ed002d))))) (q (q (q (q (w 0x15543d243ff80f2 0x10562aa8ce88813 0x5a20bc5550f41 0xdbc00b442192a6) (w 0x10962aa879a86df 0x31221ccd1d002d 0x22400b40c58aaa 0x1e603c85a88113)) (q (w 0x3ba0d3c1a7002d 0x83c00b40ef8aaa 0xa1e1438016841f 0x124a00bc069002d) (w 0xeec37e4069839a 0x1b042cf81e4839b 0xeee3c184f883cb 0x10fe3a680030ee5))) (q (q (w 0x2d92237c5cb0fcd 0x42c24282bb071a 0x824101800c8577 0x30b441c817a8407) (w 0x1bcc29b86fa8413 0xe60218038871b 0x1cc2212c19f0849 0x120e2bd872f1726)) (q (w 0x145c2588bf70a21 0x2ce438744878376 0x12fc2f5876b037e 0x121c2e885c90a22) (w 0xa5a243c1bb0a2e 0x1dac15b85110ab2 0x1c3c2e885c90df2 0x1d2a14bc59f037e)))) (q (q (q (w 0x121c2cf829705c2 0x145c0dd84830af6 0xb8616d8996852f 0x1324039826d0545) (w 0x120415f82bd010a 0x15dc25082d90256 0x6fc38885890ee2 0x1d8c36f87230a2e)) (q (w 0x17442e5874d0ee6 0xc4c14b85291bd6 0x172c296837f06d2 0x10ec4d942bd83b2) (w 0x1d3415e87411362 0x7642e585d10a5a 0x1d8c28b81bb0906 0xc5c16642bd852e))) (q (q (w 0x17244b3852d08fa 0xafe021800b03b2 0x37ac15e821f0df5 0x2aaa14bc57b052e) (w 0x10b46d48547112e 0x55413781f506a2 0x2c12b819f0f8a 0x2bfc21242bd807e)) (q (w 0xaf415f4369833e 0xaf614b836303c2 0xafe37984b10ded 0xd8e67a854709c1) (w 0x109614b8257033e 0x2fea23ec19f052d 0xa5c12b847d1356 0x32dc1bf85e7000a)))))))) (q (q (q (q (q (q (q (w 0x359a15ec2bd084a 0x95c21282bd033e 0xfe0e4803f052e 0xfc0e582a906d1) (w 0x1bda01fc1d9052e 0x1bea04bc025012e 0x130467a4297857e 0x1a72154c19f003a)) (q (w 0xaf63888707172a 0x121409584b10d3d 0xa5c15e850b05a6 0x9144b382470072) (w 0x72c0838c6d1b52 0xfc0fd820703b2 0x4ae0df85170376 0x4ac3b984b10e71))) (q (q (w 0xfc08381bb0a2e 0x6640b783fe8257 0x135c154870b0d0e 0x1d5404b8529037e) (w 0xe409586a30dee 0x72c0838967048e 0x7646368da9048a 0xe601f820703f6)) (q (w 0x36a40cc822b18cd 0x7ec0e588010112 0x4ae0ec81070a52 0x4aa01cc03f0072) (w 0xe601f803904c6 0x4ae0cd84c303a5 0xdfc01c824d1b52 0x81c083852d0a52)))) (q (q (q (w 0x14b201cc1d9007e 0xfe0ec89671636 0x172c0e585270071 0x1be201fc1d9007e) (w 0xb520ccc6fb18e2 0xfc65b852906fe 0x1d3201cc1d90072 0xa140f8403f951e)) (q (w 0x31842e582531946 0x41c18887528337 0x172c37b8025007e 0x161c33341d98b92) (w 0x1c2c0b781730d46 0x167c27c422b8d0e 0x9401f8107048b 0x91e2e485cb0dee))) (q (q (w 0x1bda142c18d09a1 0xa5e2e485cb043e 0x2bfc36c827b16f5 0x230a154c1f11946) (w 0x1bdc01282a903f2 0x168414c8331190e 0xa0411584e1052e 0x9bc0ec82751bda)) (q (w 0xfc0df870b04c6 0x95c27385cb0e9e 0x1724123874b020e 0x1724123874b033e) (w 0x91c0cf874a8457 0xdd414c42978b92 0x97c6b18897085a 0x1d2c115829709ce))))) (q (q (q (q (w 0xfc01281d9048e 0x95c2e485cb0dee 0x2c5c27341d9820e 0x172c14c843b04ae) (w 0x358a115c10703b2 0x91e08385cb0b1a 0x168412fc84d09f1 0x358a14bc5cb0532)) (q (w 0x16fc1a48505031a 0x41c2e5822b048e 0x321c2708296831b 0x8ae0838257031a) (w 0x8ac0128bdd00ad 0xa640c68c8709c2 0x76408382570b96 0xb620c6c4490876))) (q (q (w 0xe04060422b8a2e 0x29445b42478632 0xcec1a3844f0866 0x1e140e887f9092a) (w 0x7e414d40a581aa 0xa6e28c83f6852f 0x12d2143c45b050d 0x14e427c42a9971a)) (q (w 0xafe24783e8857b 0xb4e38b852b0d59 0xb8216ac4990631 0x71c6b642e18666) (w 0x3fc0da8d748663 0x14d427c41b58822 0x3dc18287108693 0xc144bf8706860b)))) (q (q (q (w 0x22bc19e892b071e 0x5b4330893918be 0x1a7433f87f90f7e 0x126424a89310baa) (w 0xdc0ad4305893a 0x317c03580550122 0x12b449883830696 0x125424c83050ff2)) (q (w 0x365a02ac1bf093a 0x56e5ef8c5902e2 0x56210dc21b0621 0xb4a182c0cd027e) (w 0x29414785d90436 0x1f340158a590fe2 0x1540ad82d508b2 0x402015c1bf092a))) (q (q (w 0x11643e6834701a6 0x154015849505aa 0x63c18281868057 0x34600380d0814b) (w 0x29400580d301e5 0x11643e6834701a2 0x154015818f05aa 0x152015c379092a)) (q (w 0xaf2015c02b05ae 0xa9c4364055804a 0x1e7c4bc40a5902e 0x13e2068c27f04ea) (w 0xd4c36a40f38a5e 0x47c41b8b770da6 0x5dc5af418f820a 0xa3e091882a8437)))))) (q (q (q (q (q (w 0xa3c10d82571385 0x95c5fd421b80fa 0xa3e0cf80770436 0xa9e51487e31591) (w 0x86e10d8257082d 0xaf609081250d99 0xb4e285883d0e31 0x105216ac44b146d)) (q (w 0x2ac1a642d781d2 0xcf62f48644860b 0x41c36284ff1ab1 0xd841d183bd059e) (w 0xd2e3618b11073e 0xb3e0fd85d1059d 0x109c18d81bf0695 0x73c06383d10d76))) (q (q (w 0x108c21d8d8d0156 0x31c1e886bb0572 0xcf2182c305039e 0xc1605583050f46) (w 0xcf605585e901d5 0x21b402381470741 0xc1419e82b9069a 0x31c1e880ab0d76)) (q (w 0xc7416f8db0828f 0x31a422e85b10912 0x35c0a38e33104a 0x51e0558305067a) (w 0x26ac02881af0639 0x219c27c42b99b66 0xc766c186ca860b 0x6be0d7821518e5)))) (q (q (q (w 0xe1c02b82b90609 0x19140d7836703aa 0x51c21580ab0516 0x6bc3628531048a) (w 0x15c1b381d50d82 0x10ac1458645070e 0x159a0d7c0ab028e 0xa0a0eac2630bc2)) (q (w 0x6fc35a838700ae 0xefc11684ff03aa 0x101420188f10966 0x36c0df86b5035e) (w 0x2ac0a3842b0516 0x6be03783a0828f 0x98c0eac1f905e9 0x8b4122cbd903e2))) (q (q (w 0x2c4457b817d0fd2 0x10ac14581bf0156 0x6be0a381af01b6 0xae61168bab00e5) (w 0x11fc0a6840706cd 0xf4423484630212 0x237408381b28213 0x13e42cf81fb0556)) (q (w 0x36c1c380570e96 0x74c577414d837e 0x1be42cf8e0911ce 0x6fc1d784dd0212) (w 0x23c4110410987a2 0xabc17d88e70806 0xec0a6810903f6 0x954261839f133a))))) (q (q (q (q (w 0x11443681f303ee 0xa2c5af8361008e 0xd3c0df80ab0856 0x213201dc147035e) (w 0x11c436803b077a 0xa2c0d7839f16be 0x1fa201dc0ab0856 0x10457b817d048a)) (q (w 0x6fc05582b90076 0x36c215828b028e 0xa2c5af403b835e 0xec03780ab0856) (w 0xec03287aa808b 0x11619e803b808a 0xe1c02b8bc709f1 0x35c24b86470b46))) (q (q (w 0x2e5a022c0ab008a 0xc62032c3f1062e 0x68412b83550586 0x19400c84e7119a) (w 0x11427381810032 0x11657b803b0156 0x170c3d388f104bd 0x7dc4ce856904a6)) (q (w 0xe1c02b86dd10da 0x101418a8913162a 0x11c055803b07e2 0x11458880450082) (w 0xec1b08b108077 0x1684213403b808a 0x31c1678299040e 0x10bc055831b07a2)))) (q (q (q (w 0x244c6cf40418076 0x390c144866a808b 0x5ac00e40658ce6 0x15c31a87f700ca) (w 0x13e2032c1bf070e 0x1c4c38b81330b3a 0x4b46fa40d7837e 0x109c1e982b1056a)) (q (w 0x109c6fb88230532 0xb3c14c806501ae 0xe1c02b88f10912 0x101c4898b1507a2) (w 0xcdc02283f1080a 0x31c02083f1062a 0x84075831b028e 0xee01d842f0156))) (q (q (w 0x106169850b0ddd 0x18ca022c37703ed 0x244a032c3670802 0x39c05584b308da) (w 0xb3410340d78076 0x2ac06b8b150802 0xee032803b01ce 0x27ec1f88315135d)) (q (w 0x98c12c40658156 0x3ae01d843081af 0xfa2084c4c30491 0x2ec0a2412d853a) (w 0x4ce21483928177 0x516186830f08ed 0x38820a3c5cb0e52 0xeba0a6c9e10076))))))) (q (q (q (q (q (q (w 0x1adc0bec30d0616 0x6ce0be871e835f 0x5f423483c70d6d 0x23fa122c30d0616) (w 0xc2c4b442499482 0x11240a64255861e 0x1c942978722829b 0xa266ce86b684bf)) (q (w 0xc34185817d08d2 0xa764b487248517 0x81c38f83090711 0xbb413182968557) (w 0x1bc415b819f0112 0xc0df870503f6 0xa5e103871f0e52 0x1c8c15583bd0e35))) (q (q (w 0xa5e08382970746 0x1c8c00185a30691 0x81c38f81070e52 0xaae14b87210e3a) (w 0xc2c22480f9034d 0xa5c103871f061a 0xd2439140f98556 0x1ca4103871f0006)) (q (w 0x3e4393859b020e 0x97c07cc2970e42 0x10e41d786b684bf 0x2d0443642978c62) (w 0x1c84187830b00ea 0x1c8c14b81ad0b46 0x1c7c186830b033e 0x17a40fd86f1040e)))) (q (q (q (w 0x97c0d685a30e42 0x9120d6c71b0e3a 0x1c7c0fd86f101ce 0x6bc0d6871b040e) (w 0x81c38f81fb0de2 0x1bc410381b2835b 0xc2c234828903f6 0x50c103871f061a)) (q (w 0x3e439281ad0a66 0x157a07cc30b0612 0x50e07c830d061e 0x1c8a0d6c31101f1) (w 0x18c20d7c7210a6a 0x34c4178bcb1076 0x6fc17180250de2 0x1a04220841e8367))) (q (q (w 0xb8c619871d0366 0xc3418481af035a 0x3e43938599037e 0x6fc20482e2835b) (w 0x51a0d9c0f9035f 0x51e07c87270b32 0x51607c85990289 0x66c14880851259)) (q (w 0x17c440b84611bc2 0x156c2af85750446 0x9bc3fc8aab06c6 0x51439482571492) (w 0x16640d6819f028e 0x6fc186830f0e4e 0x63425a414581f2 0x95c5248b890ff2))))) (q (q (q (q (w 0xa720a3c19f01f2 0xc2c39182571712 0x66e0cf80f9061e 0x5f4145807d0d6d) (w 0x66c394417d8e36 0x51e0a281470337 0x5f407c859f00a9 0x1560a387210de2)) (q (w 0x9640f882630981 0x50c0c981bb0446 0x1ca429a8c710a2a 0xc2c18485c90e46) (w 0x1bc40df8705061e 0x3e40a387210b3e 0x66a02ac0550e3e 0x3e42cf87210b96))) (q (q (w 0x1c8a0a1c055028a 0xc3c2ad41478a6e 0x194a0bec0f9061a 0x5f42ba841f0876) (w 0x6cc61987210e3a 0xc3c18484f905c6 0x5140a381bf061a 0x2d9a0a1c71b0286)) (q (w 0x1684390871d033e 0x1c8a0a3c0f90b3e 0x1542e5872904aa 0x118c2eb82c882fb) (w 0xc34187830b0ab6 0x172c39485d10e3e 0x3e402a8257028e 0x1f1c39040558286)))) (q (q (q (w 0x5f439280550a6a 0x3e40a2872304ae 0x3e6083871880ab 0x1bf20a1cc5f1355) (w 0x17941164145802a 0x59c35a41479262 0x59e116867f0cc2 0xfd20bec5e50ce5)) (q (w 0x41c3bc419b82de 0x30cc5f88298835b 0x6ce02b81bf05c6 0x1bec08389710ded) (w 0x10ec25a847f091a 0x30cc14c80570366 0x6ce0df802505c6 0x2f6c37b84190795))) (q (q (w 0x1bec03b8107057a 0x133c07a815d020a 0xb8c0128c330532 0x6cc0638057037e) (w 0xb8c20481068367 0xf5c1e54223837e 0x88c0d986f8848b 0x2f2415e41b3804a)) (q (w 0x6fc01282e301ea 0x940d98096804b 0x7ea04bc1fb004b 0x9207ac025035e) (w 0x172c01241af8ba2 0x9441d813c8367 0x1daa09ec1bf05c6 0xc3a48d0d16a6)))))) (q (q (q (q (q (w 0x15c1c386030bfe 0x1d2c661873a8447 0x17440fd843f0446 0x15c30185ff0b96) (w 0x64c0b080f5004a 0xb8c5c1813c81eb 0x18ec07a8259037e 0x6fc171802501ea)) (q (w 0x20dc001846e81eb 0x9408f812301c6 0x63a09ec1bf05c6 0xb8c0128123070e) (w 0x10fa0b0c057037e 0x41412280250b96 0x940df82e3024e 0xb8c03b88f2831f))) (q (q (w 0x1d52111c19d037e 0x88c14682c10366 0x6fc07a826301ee 0x5840c786a3117e) (w 0x49c07a85d901ee 0x6fc17180250226 0x3dc11780ca81ef 0x32e01281bf027a)) (q (w 0x12fc02b859503ed 0x29417c87410e7e 0x2dfc39d8077033a 0x49c08f80cb0fb2) (w 0xb8c61980250246 0x344417140a5837e 0x1d22065c0a5037e 0x174439d85cb0006)))) (q (q (q (w 0x6fc1718c33004a 0x17444ba86d881ef 0x15c3698647097e 0xa3c43081bb004a) (w 0x32c0df82e31866 0x25e04b80250392 0x1f9c001c0030db1 0x57c2e585d101ba)) (q (w 0x29401281bf05c6 0x9406581c9012e 0xb8c00187da812f 0x7dc0388861037e) (w 0x25c06581af0b96 0xe01281bf05c6 0x172c21f8cc30c45 0x180c2ff819f0ba2))) (q (q (w 0x64c07b81bf00ae 0x3d4001825303f6 0x960e18003804a 0x358a02bc00309f1) (w 0x98c17240978c3a 0x32e1958ab8814b 0xfca07acd930c69 0x6fc389825b04c6)) (q (w 0x1bf436280ad014e 0x46409086a90252 0x58c1e4866c814f 0x3de35486c505ce) (w 0x1d0c089c4491061 0x46610385a11c2a 0xeea08fc00306e9 0xacc02b41238006))))) (q (q (q (q (w 0xe5a093c1190e66 0x2aac27d8b190922 0x9bc3e2819f02aa 0x1d92094c2570016) (w 0x1ea427c413d8692 0x46440b876d0006 0x15a055c0ab0162 0x29412c415f909a)) (q (w 0x21341f3819f0152 0x2d3408c80f700ae 0x7643bc82b7014e 0x1bf40df871308be) (w 0x4f43b640a58006 0x2ac08c80a50252 0x17440018207014e 0x29e40b8782814b))) (q (q (w 0x296a052c0a5024d 0x2a6399876d1176 0x73438983b90df9 0x1c42c810f037e) (w 0x29c10f40ab820a 0x2ac0b8866d00da 0x1aa437e82d51bee 0x90c0ae81bf0e26)) (q (w 0x2bc42c810f015a 0x29e0668007105a 0x10e2055c8bb00ad 0x5dc45d40ad833e) (w 0x3de70c8056819b 0x73408587970335 0x6fc38982930d52 0xc06684f8820b)))) (q (q (q (w 0x1de415d876c819b 0x374082410b820e 0x1d3c68d80a70d1e 0x4ec3a140a7814a) (w 0x1bf45b180a70dfa 0x10d2053c0cd014e 0xdbc08440cd8896 0xb2c05c840b1676)) (q (w 0x2c25b83b106ce 0x14843bb40b98462 0x2e424e8d050ef2 0x1bf40df871302d2) (w 0xc05386c503f6 0xb9415b87788173 0x1ddc25b826d093a 0xaa405c8587077e))) (q (q (w 0x1b140b481fb0dfa 0xc0df8713014e 0x161c6fb821e8173 0xe8c05441058bca) (w 0x1d3c6fb8dc90153 0xafc05484b6821f 0x19b402f84f9021e 0x22ec0fd86fd020a)) (q (w 0x2943a780b90e66 0x1a3c00180a70d8a 0x2e65c782a88153 0x6fc38981fb044d) (w 0x11640d541058ef2 0x3fc07d825d1b26 0x33c05b8231000e 0x3fe05380f4816f))))))))) (q (q (q (q (q (q (q (q (w 0x6fc07f81070209 0x2a605480b704c6 0x38643a181d707cd 0x1c4c054800b0b42) (w 0x75c1dc40b7837e 0xa840df87130016 0x1bf405280a70d8a 0x1b1415083b881ff)) (q (w 0x1bf415b80a5014e 0x5d2082c1bf0e26 0x1434134826500d2 0xb941d7868f0066) (w 0x41406784f9138a 0x1d6c07f874307ae 0x1b1415b80b70152 0x6fc38986fd014e))) (q (q (w 0x5400180a50e9e 0x8a46368c348067 0x75c0df88170162 0x2c0eb8b5d0016) (w 0x3864426821e80d3 0x172c37e80a900d2 0xdc2034c0330ef2 0xebc1b68423087a)) (q (w 0x16841eb80c90f72 0x1bf4362874f0eb6 0x1d0a058c0550d1e 0x29c05280b100d2) (w 0x1de42e580a9026a 0xdf43bb40698066 0x12d4399845b0eda 0x1de424e80690fee)))) (q (q (q (w 0x2a4052874f0066 0x3d434740338006 0x29c362803302d2 0x782019c1bf0e26) (w 0x213200ac015014a 0x1bf40e6805707ce 0x16840df87130a4a 0x172c05380c70066)) (q (w 0x315455e4015802a 0x1d3c370847f002a 0xcc05286c51702 0x10346674015814e) (w 0x22ec065884c80d3 0x112470a825700ae 0x1d3a054c0150e86 0x1b140198b8108ca))) (q (q (w 0x10d41e880a5014e 0x543a1800b03ae 0x1bf200ac0a9096a 0x1aa43a781fb0216) (w 0x560528033002a 0x124a019c0030505 0xc17240a78006 0x2c600188a68153)) (q (w 0x207a05bc0031401 0x15431c40c780aa 0x326001831080ab 0xf4a065c00312dd) (w 0xc1fc40cf8006 0x3fe00189e481eb 0xa62001c00301e5 0x54436740f38526))))) (q (q (q (q (w 0x42e0968912820b 0x12a2087c4791455 0x40794119837e 0x3ce1de86248003) (w 0x15a093c5a300ad 0x84c1564129839e 0x1d41b08b12825b 0x19a45ac876a826b)) (q (w 0x66402b8e190b3e 0xc6c4268193076e 0xd84588886d03ee 0x10c0df8135040e) (w 0x49436b823b007a 0x8846514125837e 0x67c6b389bf038e 0x88209dc1bf10da))) (q (q (w 0xcd209ec1bf07de 0x87a0aec7af04ea 0x272c0cc815d074a 0x4f465181790326) (w 0x576426831b038e 0x12447489051ad9 0x1e1c09d88c702ba 0x6fc1b080051622)) (q (w 0x1d409a820704ae 0x144634049824a 0x8ec024412586c2 0x4cc1ee8db08093) (w 0xec1ed819f024a 0x2c443c3811d0922 0x81c1b0800500ea 0xe6402b403b8092)))) (q (q (q (w 0xee2e8803a8093 0xea08ec3a500ad 0x167c02b403b8b92 0x130c1388a0c824b) (w 0x4d60cf87908267 0x2a209dc59b00ad 0x49c3a4415d84c6 0x39f402b416181ce)) (q (w 0x39f40b08af482c7 0x10c038886d0ed6 0x67c10882ec82c3 0x1a520bac1fb079a) (w 0x112c131863f0136 0x2243a480c70876 0xe9c20e83fb070a 0x87c61c83af0756))) (q (q (w 0x8dc0b583c1094e 0x2b9427981750ce6 0x6fc38c87610ee6 0x7ec70187550e06) (w 0x15a04dc7390d96 0xfb402940c78f4e 0x7e4019417581ba 0x64e0f18056831f)) (q (w 0x2d720cccb911469 0xeb402b419b865e 0x22e10e808a833b 0x6ae22186150181) (w 0x15a057c0af05a9 0x5b434e41af9c12 0x59a0b6c4ad0cc2 0x6ee49881b38bca)))))) (q (q (q (q (q (w 0x70e61d81bf155a 0x59c156844b1105 0x70c1a38c3b037e 0x73e2f28930839b) (w 0x30ec0df81cd0052 0x30ec0df81ba8053 0x7d404e81f6839b 0x2c140858328813b)) (q (w 0x2f41b384b5091e 0x36407e81c3000e 0x2f601481cd0896 0x3f405e80c30969) (w 0x73406c844b0202 0x1fea003c029000e 0xa60df81b3091e 0x6fc49883c90559))) (q (q (w 0x1c30040298052 0x6c401740298052 0x2c12017c0910126 0xaa425a83e90666) (w 0xb5205ec92b0127 0x1ca061c0d5126a 0x2f406180d982da 0x30e49584b5037e)) (q (w 0x112c088804f0355 0x13c04a87e8809f 0x309425d844b0292 0x13e00381bf0936) (w 0x6fc225816d0291 0x3660df80d8812b 0x333a04ac0950971 0x4fa027c095009e)))) (q (q (q (w 0x112c3e987d1010e 0x6140b980231432 0x6fc3f480110312 0x85a043cc25000e) (w 0x30a04ac7d30afe 0x2e8401a80950936 0x13c04381110caa 0xf40578130806b)) (q (w 0x36406a87d102b2 0xf5201ac029006a 0x12da027c0d50896 0x342438c408787d2) (w 0x256377869d0e2e 0x2540b786af0d59 0x12dc23f86150082 0x21c22481bf00d2))) (q (q (w 0x1a602780730972 0x111c495837b005d 0x1b423984b9000e 0x365a034c04f00d2) (w 0x61c0c2816f1b22 0x1c0df87e90312 0x24ac039806b01be 0xa402780690786)) (q (w 0x2c0334007806a 0x1b3a003c035000e 0x24a005c0070bca 0x59c156844b0052) (w 0x2e0df80070016 0x422014c53100ad 0xc8c075403585be 0x2ab40b3404f9206))))) (q (q (q (q (w 0x2c25c4067837e 0x6fc03381cf0896 0x1c5a003c00b000e 0x8641a8400b8c9a) (w 0x36c52282810b8a 0x1a6136801c80cf 0x1b60df80ed0375 0x6fc2f281050d69)) (q (w 0x24e2e880bc810f 0xab422584b91246 0x1c0368023010e 0x24c367406d837e) (w 0x51c22584b91246 0x304c0368007037e 0x9c02b4007800e 0x1b643a8056804f))) (q (q (w 0x2aaa043c2b7019d 0x294328409384de 0x1b0401486c4812b 0x29610f81448053) (w 0x15a01fc03f00ad 0x2745ae40af85fa 0x1de42978772817b 0x35627f886e8187)) (q (w 0x2f206cc82500ad 0x22205ec19f0336 0x2c8c0d140df82ba 0x15140aa40eb80b2) (w 0x37a07ec2570ee2 0x1d5437b8101856e 0x42e0648700820b 0xe1c0cf80eb01f9)))) (q (q (q (w 0x3ae085821f0b32 0x23e407ec1d51639 0x98c0cf86ef010a 0x42c058869a8217) (w 0x1c0c377808904c6 0x26a058c0eb020e 0x54400e80891b76 0x3ac0588387020e)) (q (w 0x12745448b048137 0x5c1e684b70972 0x3ac04d80b1825a 0x8fc151409b82a2) (w 0x5a4042868681d7 0x4043858151022e 0x1d4c06481070eaa 0x26e04d870b0dee))) (q (q (w 0x802080c39b06a1 0x42e6c1895b04c6 0xf92075c0eb0151 0x67c2308d630c3a) (w 0x45c13180ea822f 0x29241b184e90ff2 0x17ec12b8acf0f8a 0x3140f080eb833e)) (q (w 0x2a2062c09b070e 0x8446df41178082 0x516096813f879a 0x2b92062c151018a) (w 0x74083838d0216 0x2c4062809b070e 0x26c3178151018a 0x8940ce809b870e))))))) (q (q (q (q (q (q (w 0x3ac38340b183c2 0x78411280b10136 0x1ce2062c1070163 0x26c37987070216) (w 0xddc43640eb818a 0x754176414780ea 0x6020a4c263077a 0x51e69d8155028e)) (q (w 0x67c04481490039 0x8aa058c0b101d6 0x3ae15b85790aee 0x1bdc3a98149877a) (w 0x9e40a341598eaa 0x56408241478656 0x1c2c04d80c50e5a 0x2140c540b18162))) (q (q (w 0x46c062c151047a 0x54404d80b1025a 0x2c612b80928137 0x46c31a41058136) (w 0x1d3c08581ac82b3 0x5be082809b0dfa 0x33c15b81070e71 0x98c375814e830b)) (q (w 0x197c2f28116829f 0x5bc083814f06e6 0x334148414f820a 0x205c3768c6d04e2) (w 0x3360cf8b5d0336 0x1020a7c14f1045 0x203406789d302fa 0x5bc085810709e6)))) (q (q (q (w 0x1bca0a7c14f020a 0x4140b7814f030a 0x53e04d88bb00ae 0x3a43aa84670db1) (w 0x67c066810701c2 0x53c02b8df30dee 0x53e082809b1176 0x208a0b7c1471bed)) (q (w 0x41c3bf417d828e 0x62606782b7030b 0x6242ce81470531 0x41404d816f02fa) (w 0x41c0614147829e 0x26c057810b00ae 0xfa061c147020a 0x7404d80c3028e))) (q (q (w 0x390c6c9800a807f 0x5c00380130b3a 0x2ea005c16b02a2 0x10c02687a31bc2) (w 0x2c6443680bd0406 0x15a026c19f03ea 0x41404d88bb0016 0x1bc026400b807e)) (q (w 0x1c08d8e42809b 0x2ee01f800b02d6 0x1340b581410cd5 0x26c0ac80bb015e) (w 0x4140a88017000e 0x1c42005c00b007e 0x1c5c389859d0006 0xfc00380130016))))) (q (q (q (q (w 0x40405e400b8136 0x3734096403f833e 0x1724005404d82a2 0x2be21783da8137) (w 0x2ee43680471631 0x2f62061c2f30c25 0x4060cf8097812e 0xe3c12b8a3d1109)) (q (w 0x2022082c2570126 0x36c259843507ba 0x41402b41418896 0x1a405441058016) (w 0x24dc15b81410046 0x33745248ae517f6 0x2b3c1c6819f0b92 0x95c00581051176))) (q (q (w 0x1a600582070186 0x172405584ef0099 0x1a4003800b071e 0x17da026c00b040e) (w 0x26c026800b077a 0x2c10382570126 0x2e459781668017 0x1a61d280f4809b)) (q (w 0x24e380895d0191 0x2c1d2823300ad 0x2e6005811c8137 0x1a2a061c3a502bd) (w 0x32a082c6a5010a 0x15ec478843b077a 0x7c4b6863d00ba 0x15ec02e83bd11e2)))) (q (q (q (w 0x26c00583a50172 0x17600583a502c6 0x32e1b5851b05a1 0x1740a0c84d0171) (w 0x5242bd405d8016 0x2c04d80930172 0x176005814100ba 0x2c02e8bc30171)) (q (w 0x24e00581ae80bb 0x4343a9813b0e95 0x2e602e81848137 0x87a09dc05d020d) (w 0x2e409d876b0b36 0x81a05cc0930016 0x1b9c589414180ba 0xadc0a8809e828f))) (q (q (w 0x112c17b8072813f 0x1e46c14073834e 0x1cc4ca8519056e 0x191a039c38707d2) (w 0xc8c196814700ea 0x2d7a03cc3bd17de 0x34ec64481f3008e 0x7e40ff866900de)) (q (w 0xfb403c8995014e 0x27c2cd807312a2 0x26c15b85d51346 0x2e4005809300ae) (w 0x2e1c0a3407380ba 0x1cc0634079877a 0xb62039c1410016 0x2572049c4cd0996)))))) (q (q (q (q (q (w 0x39f204dc0730016 0x27e00580730276 0x15ea05cc5390d3d 0x21ba09dc0730016) (w 0x256c5b2809318fe 0x2f1c13582670132 0x43403a807b1b06 0x4ec1198aa100f2)) (q (w 0x27c15b85d500ba 0x213400580730136 0x17410380730016 0x1bbc5e1821e80bb) (w 0x176005805d10d2 0x1740058007018d 0x31429c810480e7 0x1ee0b481650f06))) (q (q (w 0x544049c11b0259 0x2c039807b109a 0xbc4175407b80ba 0x12dc21d83a30946) (w 0x266275849d03a2 0x1cc2b1809310c5 0x544005805d00f6 0x22c53a87668017)) (q (w 0x162a02ec4f503be 0x1741e282dd088a 0x2746b1405d89ea 0x2b340cf82571ade) (w 0x10d413d80fc80e7 0x139c057826300c6 0x67c12b8d63013a 0x22e09286f880f7)))) (q (q (q (w 0x14a049c275032d 0x2bc273405381c2 0x27e2268ac88137 0xa62057c27f0469) (w 0x95c02e40c5824e 0x12d449c893680bb 0xc0c2ab8992818f 0x4361f484b481fb)) (q (w 0x1ce439882bb0d3d 0xfa42bf41278e5a 0x12dc4a383ce8277 0x5dc0cc8b548283) (w 0x15a0a3c7d700fa 0x49c379414990e2 0x2e605c86a4824f 0x1420a7cc9100ad))) (q (q (w 0x43c5158321189a 0x169c47084b280a3 0x1e720a8c3bd16de 0x1c00941598302) (w 0x12d401580168027 0x145c124402b83a2 0x4140b8866882c7 0x24c2076c0ed0bea)) (q (w 0x116c457816713fa 0x47c009402b8056 0x136682804c820b 0x1b5a090c121107d) (w 0x354365404d809a 0x219c026800a81ab 0xf020b2c1bf1176 0x1b2c39c867309e6))))) (q (q (q (q (w 0x5ae1028a6682d3 0x2d7a0b7c0850559 0x1f401d8c450242 0x5e20bbc1e10243) (w 0x115408141798662 0xed414080bf011a 0x13c43d18de9027a 0x21b458c81f5038e)) (q (w 0x95c5b380af017a 0x9c37b408d833e 0x9e0df82fd0e06 0x1c0a380831055) (w 0x40e5aa87d6817f 0x11241a181c106ad 0x2c6d9802882fb 0x2c6401d80448053))) (q (q (w 0xb141a28178808b 0x2a0c19b4181915e 0xe7c1ce81810626 0x34ec14280f30012) (w 0x93c12980b28303 0x141445181dd0826 0x11c42598db1064e 0x369c698847b08ea)) (q (w 0x2c645af8113118e 0x34ec0c081e10076 0x3cc4da403b815e 0x87a059c4490686) (w 0x172404580b30732 0x42045c0c3109a 0x1b343f387e91b2a 0x1d403781bf069a)))) (q (q (q (w 0x4408980488023 0x1d404581e1012a 0x34ec42680c30076 0xa60df80288023) (w 0xd9c18c84f10cb9 0xd640278b5f1b62 0x4469d844907da 0x3464594403b8052)) (q (w 0x213401d8192809f 0xee0088207020e 0x5fc0bd80d71b05 0xfb436687e70fd2) (w 0x1d40838d3b037e 0x81c01d81930117 0xee0088107109a 0x39c51a83df0be5))) (q (q (w 0x7743d3409587da 0x7dc56c825300ae 0x20c023835d107e 0x48404a88c707b2) (w 0x34ec008803b00fa 0x2641f54011909a 0x13ac35a82ad09fe 0x1b24360811b0d8a)) (q (w 0x4405f804d0016 0x7d2008c1bf109a 0x29c0fc84ff00de 0x2c408386cb056e) (w 0x67c0df800b0d66 0x12e201dc011003a 0x1d41ca81010b76 0x95c04681550f8a)))))))) (q (q (q (q (q (q (w 0x20e008803b1a76 0xa1c22d8abb0011 0x21b458c87a3038e 0x1182046c19f017a) (w 0x7fc118803304c6 0x743bc86730fce 0x1d3c0c88666812b 0x7404a810b056e)) (q (w 0x234037807501aa 0x20c1038107004e 0x6fc01d814d0532 0x9e69d8011003a) (w 0x31b401dc27708c1 0x322409e82211c62 0x2c640fa80bb038e 0x67c013807d03ee))) (q (q (w 0x362013c011037e 0x6fc02681650016 0x40a013c027000e 0x67c013806f80fa) (w 0x281452840118022 0x1b2a013c2ff020e 0x58c287408381d6 0xef4589839f069e)) (q (w 0xa542d581e4812b 0x145c17780330296 0x37442a6878903f2 0x17245f781fd0636) (w 0x1b2460481cb1846 0x1d435983bd0d6a 0x324436084bf012a 0x6fc00580110d86)))) (q (q (q (w 0x1ad435983bd0106 0x440df800b0d92 0x2b6453a8aee8107 0xe4c0238045161e) (w 0x172469d88c7009e 0x24c41a40458022 0xe740d2800906ba 0x11141d981a102d6)) (q (w 0x34ec0088045054a 0x7ac2dd80968013 0xd0419285230a9a 0xef405984c70012) (w 0x34ec3f885c91586 0x11604180af0022 0x20c022815103c1 0x179c47840458022))) (q (q (w 0x17cc0fe81a50a9a 0x2c9c00f83651002 0x34ec09083bd1626 0x7e022807d0022) (w 0x11400f8d3b02ed 0x784004812e803f 0x7c2f480af0242 0x441c3804500fa)) (q (w 0x2c6d9814e8013 0x8140bc401f837e 0x1160088801001a 0x11e02783ed16bd) (w 0x3a01ac2cb0069 0xd446e816b049a 0xd6103812b0462 0x2f1c10f808b0001))))) (q (q (q (q (w 0x11402380350d9a 0x7c2f482070256 0x11e0088009020e 0x1f4008810700f1) (w 0x28d409580448107 0x20c2f48035040e 0x260088009008e 0x740088363016d)) (q (w 0x6fc00586c9033e 0x98c0048155072a 0x95c69d8b190202 0x1b7201ac009033e) (w 0xd2023cca30a96 0x29240238b1900fa 0x4412b87c516ce 0x2e2201ac009033e))) (q (q (w 0x4401a808384ae 0x1aca01ac009033e 0x224131801d063a 0xd40df800b020e) (w 0x7d2045c0090022 0x74045807d031e 0xd40448263033e 0x77a03ec0110012)) (q (w 0x1e7c435809d072a 0x1f427a81351712 0x240cf80350112 0x116410a40098022) (w 0x4fc3e784b7045a 0x4405f86b5077a 0xd60df800b0012 0xe5403ec215096d)))) (q (q (q (w 0x29240238b19028e 0x67c12b81550f8a 0x440df800b006a 0x132023c009000e) (w 0x2402381bf017e 0x20e0cf80828113 0x11e00880470112 0x41c1de8a5500f9)) (q (w 0xd402381bf0016 0xd40cf806f0022 0x1140a3804c806b 0x11c01a82070256) (w 0x260df80110012 0x2dbc2d3812f1591 0x1c1a008c3bd070e 0xd60df80090142))) (q (q (w 0x26c21a8b4f0351 0x1712022c19f05ae 0x262c10440479b76 0x67c1f180e70602) (w 0x2416b80e706a2 0x1be0048122809b 0x2f440b82771add 0x1c40bf407d833e)) (q (w 0x1de05e881700ee 0x21b40e3879f0075 0xee5fd87ad00e2 0x1ba044c0e700ed) (w 0xc04026408b874a 0x1e0c09240958012 0x2d409b40978012 0x32c19c80550096)))))) (q (q (q (q (q (w 0x186427485050ab2 0x60c30b85c51962 0x6f4131826504d2 0x21e43528b650152) (w 0x112404085e51136 0x1b6c37c81bf0e1e 0x243c180570eae 0xdcc131898e8097)) (q (w 0x1d8c018804b0cd2 0x1b04387872f0c8e 0x20c40338023012e 0xb5c22480af037e) (w 0x26aa02ac0090116 0xf8416d833b041a 0x258c1f1843707a2 0x1d2c37c84490012))) (q (q (w 0x12c4e9866880cf 0x8c018876306a6 0x19c07080db0c8e 0x25c360872f0e96) (w 0x2bc0df82d700aa 0x1e0c024808b0012 0x243c180f70012 0x91a018c0950047)) (q (w 0x251c25b87d5062e 0x12e24781150282 0x243c180310091 0x39ac43c83b88063) (w 0xe6402680e71a36 0x25c38786f900ae 0x243c181bf0062 0xc610380238046)))) (q (q (q (w 0x1561ac83e90285 0x1984388805f0069 0x240df86b50e0e 0x1bec0ff829a806b) (w 0x19e00486f30cbe 0x19aa040cb590cc5 0x2d6432d866703ce 0xf4401a80670102)) (q (w 0x26ac39581690f26 0x11241f48055020e 0xc401180090f06 0x243c180c5006b) (w 0x92c1c240818052 0x1d3c399844900aa 0x15471d80a480ab 0x204362876d0542))) (q (q (w 0x8c00487830052 0x400140298062 0x2c01a8763020e 0xa436087650df2) (w 0x601181bf0062 0x346c6948bc90231 0x4640988c2c8007 0xd65ac86588053)) (q (w 0x2ccc01a810702c1 0x34b400189a30052 0x265470480e702ea 0x1bc4a887a710d2) (w 0x40118009037e 0x1ecc0f740298062 0xdc0218c4d011e 0x10e0388d6b1032))))) (q (q (q (w 0x1b5432386e30531 0x2f243698c2f0db2 0x346c6948dc90746 0x5745b940558012) (w 0x15408381530082 0x8c0df80010062 0x24040a940818052 0x80c021408b837e)) (q (w 0x39c45e89aa8087 0x38ea047c44907d2 0x37c42d1872f006a 0x10c04782991c6a) (w 0x54c26181d3000a 0x24083808b037e 0xa4037800100aa 0x1cba002c0230062))) (q (q (w 0x37c469685a3006a 0x37400a82991c6a 0x22c002808100a6 0x6fc02a810702a6) (w 0x8c01880010012 0x432000c06f0052 0xa6422480e70842 0x16004859f0b46)) (q (w 0x67c6b5806b16a9 0x2014c0010047 0x2405540318162 0x114031809c806b) (w 0x225c0398d6300f6 0x104083818d04ae 0x67c00481bf0b0e 0x21c001003a))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,131956831895584),(1,16644300957),(2,1121498572467920999),(3,1761313),(4,1695930),(5,136352328269855),(6,98967590600843),(7,98967590600851),(8,9187564042676088725619),(9,704545),(10,16107331696),(11,864778000343646241),(13,136351992373368),(14,1892416),(15,136354878406814),(17,127006076559505),(18,6912925775),(19,1121528813870252146),(20,1080966175821799456),(21,1139547607808589857),(23,62871522002217068389302406),(24,1117024661466406944),(25,35737886392352),(26,16107651190),(28,1941675),(29,41376907135324553436788318004665434226),(31,69823066979059605351563379),(32,1135012671697158205),(33,9187559514882238292000),(35,75264192533107110708731936),(36,126458199433326),(37,8855423556959348170896),(38,968376185137545331),(39,69521278372141444151459974),(40,1135044011469553694),(42,9187514496480902897821),(43,966766),(45,72846267115957694573904048),(46,76473745654668520271782003),(50,75264487744113822135902359),(51,56220363837385566172225594),(52,136354878570611),(54,113260301828126),(55,131956831895670),(59,127004264546450),(60,9298276038363789779086),(62,1040449175492411506),(65,136905372786803),(66,16174522521),(67,8522958774134003687456),(68,127008022716562),(70,75264155630645305381339250),(73,136903627546771),(78,101716906524814),(79,9298280541962410467443),(86,127004264521842),(87,136901681291379),(91,72846488431799445993488416),(92,1035941174462767132),(94,15503376526),(96,66498742214450520209424524),(99,14698610833),(100,8121114734),(102,614090803558089635639745233010),(103,1040393640692121632),(104,9187518997882849403052),(108,1117010365936156702),(111,8892371037718451814432),(114,132502762283147),(118,72846266850211774406860833),(119,616566683267725524062543413363),(120,1121528813869965426),(122,15436726390),(124,105561438699584),(126,4612222010011070980125),(127,544971293066526745),(130,7718420513),(131,2072690),(132,1099004767009914994),(133,69820078178626566405488671),(135,16712081565),(139,76169411023201239434723360),(142,136354877825134),(143,7718420567),(147,9298140911130561970254),(148,1035945572643487774),(149,1121528812997615730),(150,8892195421527541555231),(153,1022435324926681202),(156,1035941174194331672),(157,1085487371393810546),(159,1974417),(162,1085473073916026911),(164,1035941174597042206),(170,15503999174),(171,1085454381883727902),(172,9150666051473898553478),(173,58035080944080241179099169),(175,16108011638),(179,864778000075456545),(180,623987673857770862121799499856),(181,1121528812595183789),(182,7084252369418885275673),(183,8892195421528146444321),(190,5111783786803820727266194123546739),(191,98416089710726),(195,95117554827398),(198,1139547611030298790),(199,97311141593120),(205,15503630486),(210,126458401448087),(211,8892366592403075424370),(218,547234787217611050929297162374),(219,16980517079),(220,128103306305670),(223,193),(224,118761685950611),(237,563014831788744783),(240,138553096355955),(241,623991301078203788449511563296),(253,1532018),(254,74962293196215708481609896),(259,1794162),(263,1049460223642288242),(269,1040449174217416819),(278,711652313672458273),(284,136901748523174),(288,8486497688185728516296),(299,1859699),(318,16443531378),(332,14362820694),(335,139104933027954),(336,8855419042361449373723),(339,623997044324473768516387455091),(342,864778000343892001),(355,14765686929),(367,136905641074802),(368,569518312498405754068289568883),(372,7600851283172822016144),(381,8043753311868605218931),(383,1121528813870293106),(387,101165741269106),(399,16175030425),(400,16712081627),(409,981902930294153331),(417,9187460451637516640371),(427,623997044287575771271648575603),(429,9298280537015010918515),(431,132506722214096),(443,981898531509198990),(450,7969475375035735818254),(453,8892371092702154186867),(455,136353804116083),(456,623997044287575774020696080499),(460,126458199466099),(461,927828394523099279),(466,136354877857907),(468,1035941171979771982),(490,118761685434513),(499,8523071337736073338912),(500,995415378846400626),(506,292766415130460189),(510,1103501769634365555),(525,132506655105243),(560,15503655090),(565,684627416971264024),(580,16712106137),(598,702645114417717281),(620,797172872199274527),(638,127008761372807),(686,136903225057464),(691,9150296712868308394014),(701,15436726383),(703,16175038679),(707,16711393425),(708,9187514494833112236232),(756,1695879),(758,113262583472192),(766,76168857494728210399887390),(770,1085470326547366054),(781,9150625497639460143256),(787,127008022921375),(790,2039961),(805,1049441529058607254),(807,1859771),(808,1080944184179867760),(818,121509928083591),(844,702641815480746012),(878,963884683359748235),(886,9150666051479267647654),(917,136903963369553),(947,9187564043223227007144),(961,131956832059503),(967,8486484160886587252763),(969,8486475169637500330190),(977,963857191877664907),(979,136354878636151),(1002,10671571097),(1012,864771402066083904),(1024,16174620811),(1028,16174973137),(1030,1135043459901522039),(1035,15503605910),(1041,1117010367815278650),(1042,1117010365936230430),(1043,1080977170870689822),(1062,16108011631),(1078,15503540366),(1080,1035941174596984862),(1099,136903694655654),(1110,1135039612819210412),(1114,14497251528),(1129,16711868624),(1144,132505916866767),(1149,87421510361227),(1170,12349333651),(1175,11141374099),(1176,864778000343957537),(1179,14832853192),(1188,1080981022584717456),(1201,136903627784342),(1202,102816351092904),(1216,14698143883),(1218,132506655146153),(1234,8486466158589753508040),(1236,9187577558973267239112),(1237,136903963369680),(1294,10671497351),(1301,16712081628),(1354,8486479672687237652682),(1362,1135039612819472587),(1365,1117024664487215272),(1380,9298280541962477576307),(1383,136353267253359),(1396,98967590625448),(1400,10671562894),(1407,968371787896504458),(1410,14832697501),(1452,4612194960923368357905),(1455,80273879416966),(1465,101165741260938),(1475,1135039611141693582),(1486,1049465171377447046),(1508,1302663),(1510,14497251473),(1516,101164868780166),(1527,74962293182698311858643142),(1533,8523413693231168536710),(1553,16174629033),(1557,87420973473808),(1561,1761439),(1574,138553096478876),(1579,1035941176476033082),(1583,14228791441),(1585,1085466478122352670),(1590,12483764393),(1605,569519219266552935536223912070),(1617,11812520075),(1622,16174882969),(1646,1794183),(1667,8523413690482456576143),(1677,10671595667),(1684,10671595659),(1686,10671538321),(1713,837770697841623155),(1719,8523413693231168536719),(1729,562985691509096480),(1743,14765203601),(1759,16174940336),(1764,16711811229),(1770,15503655088),(1787,1117024663345487984),(1816,127008761061545),(1823,14698143891),(1825,1117010364996706320),(1847,102816350814342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457762 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x41c0ac85fd1945 0x33407080e9033e 0x209435986b50b32 0x6fc00580350d92) (w 0x2d6440640458002 0x1dc07388231c86 0xa401880ad020e 0x1140008035003a)) (q (w 0x540448df68053 0xd400080450052 0x7402180ce8053 0xba2018c0290002) (w 0x24018803f031e 0x225c6b18263003a 0xd42d082990892 0x10e000819f0052))) (q (q (w 0x1cac0b4808700cd 0xd42fd800907d2 0x41c0148207003a 0x11601880010086) (w 0x1fc13e84890f45 0x1f404680191ade 0x67c0218031008a 0x6601480010012)) (q (w 0x112446980ef0969 0x358c02c809c8063 0x328c15b84d88087 0x33742e486510ef2) (w 0x5437e81bf0e26 0x400c819f0d8a 0x225c0218384802b 0x1de4083818d0eda)))) (q (q (q (w 0x543a782a10216 0x1c4c0148001033e 0x2439986fd037e 0xf5200ac0190d8a) (w 0xa64224801501ce 0xc401480350b42 0xd400485a10532 0x24dc16340198052)) (q (w 0xc6063845108ae 0x1dc07180e70075 0x64004819f015a 0x600a80290002) (w 0x209c000800701b1 0x5600481bf0016 0x400387a700dd 0x6401180148033))) (q (q (w 0x12b406980768053 0x67c00e8003125e 0x5400c8029006b 0x103c5e640158002) (w 0x24c422d84891b3e 0x157445a40198b0e 0x372422d82811292 0x240df82ad02ce)) (q (w 0x6fc00c8001002a 0x2f6200cc001002a 0x1f545788925007a 0x1e0c08240298502) (w 0x24201dc0010012 0x17040dc845118be 0x3134017403d8b7e 0xf416f829f18be))))) (q (q (q (q (w 0x2f6403088fb006e 0xa42c38031124a 0x16e45e64029943a 0x944084402f85be) (w 0xa40178d2d00ca 0x6401880070076 0x640118001002a 0x3040888b728047)) (q (w 0x15741e78b050702 0x37244a48d1b0c5a 0x2402580548053 0xbe01180150032) (w 0x2f24694818701a1 0x2468d8029005e 0x8c00a8019000e 0x5b433f40198002))) (q (q (w 0x8c3168019095a 0x600081bf002a 0x240a44015810a 0x6fc108861a8033) (w 0x8e00a801f0002 0x328c0bf813309f9 0x205c01f8c630736 0x2406d819b017a)) (q (w 0x41a014c19f0002 0x7e436582e9007e 0x1acc00480331b06 0x159c0cf81bf0d6a) (w 0x7c01186b5002a 0x1b200ac1bf0016 0x240ab8029104a 0x6fc005801f0002)))) (q (q (q (w 0x7c2b383f4803f 0x5434b86b50d66 0x59a005c1bf0016 0x7c00081bf027e) (w 0xfa40d3400b8016 0x81c0f14015840e 0x2c1908000803f 0xa600480f48047)) (q (w 0x19a402f83850ec5 0x1daa017c4490b0e 0xbc35280fd036e 0x1be4011874b0f1e) (w 0x2c00483a90b3e 0x112400a80010052 0x5600580010012 0x541cc8107003d))) (q (q (w 0x167c00c40158052 0x83c02340198d82 0x6408381a70d96 0x1acc00080090892) (w 0x2c00a81bf0d6a 0x2443881288033 0x200ac0150032 0x2c00a80198106)) (q (w 0x8e12b82a6803f 0x417f8809004d 0x5600a801f0016 0x7e00081bf028a) (w 0x4c00f8871023d 0x14200fc009002a 0x17401140278056 0x2c00a80070012)))))) (q (q (q (q (q (w 0x9a00fc001003e 0x8e00081bf025a 0x8c00f810f002d 0x40df800b002a) (w 0x66c63682908017 0xe941c780e70c4e 0x418f81bf00ae 0x6fc2f640158016)) (q (w 0xad407f40178012 0x2462b80b90272 0x2c0018001063e 0xe2a00fc015002e) (w 0x400f841b0afe 0x540048acf0016 0x114c0da84b4802b 0x34c6568dbf1012))) (q (q (w 0xf9c073838e803f 0xc35682b500ae 0x3243808717023a 0x15ea011c00b037e) (w 0x6dc1c540278012 0x54000802703c2 0x11aa00ac0230016 0x1fa4615808502e6)) (q (w 0x6fc68d8d2916be 0x8e0058bc90002 0x1c1c7801700ad 0x5c46154017802a) (w 0x260471f869916be 0x9cc07d40279792 0x4c40ad802d0146 0x7c03882050416)))) (q (q (q (w 0x34c3ea8cad15e2 0x5c013813f095a 0x40df8bc90046 0x5aa00ac0150016) (w 0x24c0e0800f1012 0x2bc000804d0892 0x15ec02480150016 0x3e00a80190012)) (q (w 0x76c07c4015840e 0x6fc383870b0e22 0x5409d40178012 0x400480290f4e) (w 0x7e00e8019801e 0x7a001c0030015 0x41c001804101be 0x6fc0008019001e))) (q (q (w 0x49c01280ec8033 0xd43d38017095a 0x1c004813f020e 0x6400580150026) (w 0xe0018001001e 0x1e07288010019 0x1c3a004c30716e5 0x3c0df8017000a)) (q (w 0x45a002c0030016 0x2413181bf021e 0x14083812b000e 0x4001800f040e) (w 0x4fc256400d8016 0xa040878005001a 0x81c09580070012 0xc005800f0002))))) (q (q (q (q (w 0x140788766800b 0x4ac003800904fe 0x3c001800b040e 0xe2e580018002) (w 0x2002c5d10001 0x714000400783f6 0x2e0e480008013 0x2006c9650001)) (q (w 0x8e4000400f8c9e 0x5630280008027 0x200bc64b0001 0x86c00040198036) (w 0x673780008037 0x7e13f81950025 0x7b457482750025 0x59a011c01f0012))) (q (q (w 0x26a2012c13f02de 0xccc3c982e1080a 0xcfc17d40278892 0x16244d5831506b6) (w 0x234a013c449004e 0x19941b24029877a 0x2b244788c8b134a 0xe640af402b877a)) (q (w 0x213408e8006805b 0x94c1ca809c805f 0x17142c789630862 0x14141ab83fd1356) (w 0x5f41a189a90722 0xc00f80070892 0x7c0168006803f 0x1e200fc02f000a)))) (q (q (q (w 0x457f800303da 0x154a000c5e90016 0x40278b9d03d2 0xef45f785e90016) (w 0x7ac0d282608003 0xc1af807911e2 0x7f42a98205001a 0x145f780011846)) (q (w 0x16ec0094001877a 0x2a5402d8aa503d6 0x17a4027802b08ae 0x1c0088003077a) (w 0x1d45c386dc8023 0x400180290022 0x1a4000c01f077a 0x9c0244011800e))) (q (q (w 0x4400380050006 0x28aa00fc0010af6 0x4224809f0482 0x7c0088003000e) (w 0x1c000857b0092 0x7d426d83768003 0x440f68d068023 0x4600488ad0aa2)) (q (w 0x2aac3768e311ba9 0x7e000800f033e 0xe4012818f0021 0x2bfc5fd8263000a) (w 0x3400b802108c2 0x95c4c284e102aa 0x740df80090016 0x400f8003033e))))))) (q (q (q (w 0x152c2a380b68007 0x94131800f09c2 0x7c400a801908c2 0x740df800310da) (w 0x1c000801f033e 0x1649880328007 0x7401985870459 0x7c40fc828104c6)) (q (w 0x4c13a809d0046 0x14000819f0006 0xa04131801d037e 0x27401181f103f2) (w 0x67c001801304ea 0x30cc00d40038002 0x380010006 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h80 h87 h91 h95 h97 h112 h114 h117 h125 h128 h143
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2457762 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u87 Z1210 87),(R u98 Z2145 98),(R u63 Z3244 63)⟩,⟨Z353,(R u91 Z1430 91),Z2335,Z3926⟩,⟨(R Z616 u80 80),(R (R Z1654 u95 95) u128 128),Z2691,Z4063⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1944 98),Z2989,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1234,(R Z2192 u171 171),Z3493⟩,⟨(R u65 Z434 65),Z1479,Z2375,Z3950⟩,⟨Z657,Z1763,Z2768,Z4091⟩,⟨(R u87 Z962 87),(R (R Z2010 u111 111) u119 119),(R u63 Z3030 63),(R u87 Z962 87)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1319 82),Z2233,Z3703⟩,⟨(R Z509 u66 66),Z1516,Z2512,Z3975⟩,⟨Z707,(R u98 Z1829 98),(R Z2883 u184 184),(R Z4119 u117 117)⟩,⟨(R Z1044 u23 23),(R u112 Z2051 112),(R (R Z3120 u123 123) u128 128),(R Z1044 u23 23)⟩⟩,⟨⟨Z328,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2281,Z3903⟩,⟨(R u91 Z554 91),Z1548,(R (R Z2642 u119 119) u123 123),(R Z4008 u117 117)⟩,⟨Z778,Z1893,(R u125 Z2943 125),Z4151⟩,⟨(R u82 Z1119 82),Z2094,(R u125 Z3208 125),(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u87 Z1214 87),(R u98 Z2154 98),(R u63 Z3265 63)⟩,⟨Z389,Z1437,(R u112 Z2356 112),Z3932⟩,⟨Z622,(R u34 (R u1 Z1663 1) 34),(R Z2699 u114 114),Z4068⟩,⟨(R u82 Z903 82),(R Z1979 u167 167),Z3001,(R u82 Z903 82)⟩⟩,⟨⟨Z172,(R u91 Z1264 91),Z2198,Z3553⟩,⟨(R u65 Z446 65),(R u125 Z1491 125),(R u63 Z2398 63),Z3957⟩,⟨Z663,Z1781,(R (R Z2801 u114 114) u117 117),Z4101⟩,⟨(R u82 Z998 82),Z2017,Z3075,(R u82 Z998 82)⟩⟩,⟨⟨Z244,(R u82 Z1329 82),(R u112 Z2255 112),Z3823⟩,⟨Z519,Z1532,(R u34 (R u18 Z2557 18) 34),Z3979⟩,⟨(R Z720 u80 80),(R u98 Z1839 98),Z2901,Z4123⟩,⟨(R u87 Z1063 87),(R u112 Z2055 112),(R u127 (R u125 Z3153 125) 127),(R u87 Z1063 87)⟩⟩,⟨⟨(R u87 Z332 87),Z1411,(R (R Z2302 u61 61) u173 173),Z3912⟩,⟨(R u91 Z558 91),(R u63 Z1557 63),Z2647,Z4013⟩,⟨Z783,Z1905,Z2948,Z4156⟩,⟨(R u87 Z1158 87),Z2102,(R u125 Z3212 125),(R u87 Z1158 87)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u87 Z1218 87),(R u98 Z2161 98),(R u63 Z3271 63)⟩,⟨(R Z401 u80 80),Z1446,Z2362,Z3937⟩,⟨Z646,(R u34 (R Z1729 u2 2) 34),(R (R Z2722 u61 61) u181 181),(R Z4074 u117 117)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1985,Z3010,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨Z194,(R u91 Z1277 91),(R (R Z2217 u111 111) u123 123),Z3613⟩,⟨(R u65 Z452 65),Z1500,(R u112 Z2472 112),Z3962⟩,⟨Z669,Z1792,(R u63 Z2811 63),(R Z4109 u117 117)⟩,⟨(R u82 Z1008 82),(R u112 Z2039 112),(R Z3094 u188 188),(R u82 Z1008 82)⟩⟩,⟨⟨(R Z295 u66 66),(R u91 Z1370 91),(R u112 Z2261 112),Z3854⟩,⟨Z543,Z1538,(R Z2615 u179 179),Z3988⟩,⟨Z724,Z1854,(R (R Z2909 u119 119) u128 128),Z4130⟩,⟨(R u18 Z1094 18),Z2064,(R u127 (R u125 Z3166 125) 127),(R u18 Z1094 18)⟩⟩,⟨⟨(R u87 Z340 87),(R u91 Z1421 91),(R u125 Z2310 125),Z3916⟩,⟨(R Z590 u140 140),Z1623,Z2655,Z4051⟩,⟨Z791,(R u34 Z1922 34),Z2958,(R Z4160 u117 117)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R Z2112 u97 97),(R Z3229 u128 128),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1225,Z2174,Z3378⟩,⟨Z406,(R (R Z1470 u61 61) u157 157),(R u112 Z2369 112),Z3942⟩,⟨Z651,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2755,Z4078⟩,⟨(R u91 Z951 91),(R (R Z2005 u111 111) u119 119),(R u63 Z3019 63),(R u91 Z951 91)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1297 18),(R (R Z2222 u111 111) u123 123),Z3641⟩,⟨Z492,Z1507,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3969⟩,⟨(R Z694 u142 142),Z1799,(R u63 Z2823 63),Z4113⟩,⟨(R u82 Z1012 82),Z2043,Z3113,(R u82 Z1012 82)⟩⟩,⟨⟨Z300,(R (R (R u91 Z1389 91) u95 95) u123 123),(R u112 Z2267 112),Z3896⟩,⟨Z547,Z1542,Z2624,Z3998⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1875,Z2927,(R Z4143 u117 117)⟩,⟨(R u82 Z1109 82),Z2077,(R (R Z3198 u61 61) u190 190),(R u82 Z1109 82)⟩⟩,⟨⟨Z344,(R u91 Z1426 91),(R u125 Z2321 125),Z3920⟩,⟨Z611,(R Z1631 u160 160),Z2680,Z4059⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1937 98),Z2971,Z4164⟩,⟨Z1182,Z2117,(R u63 Z3236 63),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u87 Z1211 87),(R u98 Z2148 98),(R u63 Z3245 63)⟩,⟨Z383,Z1432,Z2337,Z3928⟩,⟨(R Z617 u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2693,Z4064⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1948 98),Z2992,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1235,(R Z2193 u171 171),Z3495⟩,⟨(R u65 Z437 65),(R u125 Z1480 125),Z2380,Z3951⟩,⟨Z658,Z1777,Z2793,(R Z4093 u117 117)⟩,⟨(R u91 Z963 91),Z2011,(R u63 Z3035 63),(R u91 Z963 91)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1323 82),(R u112 Z2250 112),Z3745⟩,⟨(R Z510 u66 66),Z1527,(R (R (R Z2537 u97 97) u114 114) u117 117),(R Z3976 u117 117)⟩,⟨Z716,(R u98 Z1836 98),(R Z2884 u184 184),Z4120⟩,⟨(R Z1046 u23 23),(R u112 Z2052 112),(R Z3121 u123 123),(R Z1046 u23 23)⟩⟩,⟨⟨(R u87 Z329 87),Z1394,(R (R Z2297 u61 61) u173 173),Z3906⟩,⟨(R u91 Z555 91),Z1549,(R Z2643 u119 119),Z4010⟩,⟨Z779,(R (R Z1901 u97 97) u117 117),(R u125 Z2944 125),(R Z4153 u117 117)⟩,⟨(R u82 Z1120 82),Z2096,(R u125 Z3209 125),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u87 Z1215 87),(R u98 Z2157 98),(R u63 Z3266 63)⟩,⟨Z395,Z1438,(R u112 Z2357 112),Z3934⟩,⟨Z628,(R u34 (R u1 Z1666 1) 34),Z2710,Z4069⟩,⟨(R u82 Z906 82),(R Z1982 u167 167),Z3003,(R u82 Z906 82)⟩⟩,⟨⟨Z187,(R u91 Z1265 91),Z2200,Z3559⟩,⟨(R u65 Z447 65),(R u125 Z1492 125),(R u63 Z2399 63),Z3958⟩,⟨Z666,Z1789,(R (R Z2802 u114 114) u117 117),Z4103⟩,⟨(R u82 Z999 82),Z2018,Z3086,(R u82 Z999 82)⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1331 82),(R u112 Z2256 112),Z3847⟩,⟨Z521,Z1533,(R u34 (R u18 Z2560 18) 34),Z3980⟩,⟨(R Z721 u80 80),(R u98 Z1840 98),Z2904,Z4127⟩,⟨(R Z1074 u117 117),Z2056,(R u127 (R u125 Z3154 125) 127),(R Z1074 u117 117)⟩⟩,⟨⟨(R u87 Z334 87),Z1412,Z2307,(R Z3913 u117 117)⟩,⟨Z560,(R u63 Z1563 63),Z2652,Z4014⟩,⟨Z785,(R u34 Z1906 34),(R u125 Z2955 125),Z4157⟩,⟨(R u87 Z1161 87),Z2103,(R u125 Z3213 125),(R u87 Z1161 87)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1222,(R u98 Z2163 98),(R u63 Z3273 63)⟩,⟨(R Z403 u80 80),Z1447,Z2364,Z3938⟩,⟨Z647,(R u98 Z1735 98),(R (R Z2724 u61 61) u181 181),Z4075⟩,⟨Z917,Z1988,(R Z3015 u114 114),Z917⟩⟩,⟨⟨(R u1 Z213 1),Z1286,(R Z2218 u111 111),Z3632⟩,⟨Z455,Z1501,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3965⟩,⟨Z670,(R Z1794 u97 97),(R u63 Z2814 63),Z4110⟩,⟨(R u82 Z1009 82),Z2040,(R Z3096 u188 188),(R u82 Z1009 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u91 Z1375 91),(R u112 Z2262 112),Z3866⟩,⟨(R u91 Z544 91),Z1539,(R Z2616 u179 179),Z3991⟩,⟨Z726,Z1866,(R (R Z2910 u119 119) u128 128),Z4131⟩,⟨(R u18 Z1095 18),Z2065,(R u125 (R Z3175 u117 117) 125),(R u18 Z1095 18)⟩⟩,⟨⟨Z341,(R u91 Z1423 91),(R u125 Z2312 125),Z3917⟩,⟨Z595,(R Z1628 u160 160),Z2656,Z4053⟩,⟨Z794,(R u34 Z1924 34),(R Z2962 u123 123),(R Z4161 u117 117)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R Z2114 u97 97),(R u63 Z3233 63),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1226,Z2175,Z3488⟩,⟨(R u1 Z415 1),(R (R Z1471 u61 61) u157 157),(R u112 Z2370 112),Z3945⟩,⟨Z652,Z1746,Z2756,Z4079⟩,⟨(R u91 Z952 91),(R Z2006 u111 111),(R u63 Z3023 63),(R u91 Z952 91)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1303 18),Z2223,Z3665⟩,⟨Z497,Z1510,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3970⟩,⟨(R Z695 u142 142),(R u98 Z1826 98),Z2859,Z4114⟩,⟨Z1023,Z2044,Z3117,Z1023⟩⟩,⟨⟨Z304,(R (R (R u91 Z1390 91) u95 95) u123 123),(R u112 Z2268 112),Z3897⟩,⟨(R u91 Z548 91),Z1545,Z2630,Z4005⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1880,(R (R Z2933 u61 61) u185 185),Z4145⟩,⟨(R u82 Z1113 82),Z2088,(R (R Z3199 u61 61) u190 190),(R u82 Z1113 82)⟩⟩,⟨⟨(R u87 Z345 87),(R u91 Z1427 91),(R u125 Z2322 125),Z3921⟩,⟨(R Z612 u80 80),(R Z1632 u160 160),Z2681,(R Z4060 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1938 98),Z2972,Z4165⟩,⟨Z1197,(R u34 Z2122 34),(R u63 Z3241 63),Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u87 Z1212 87),(R u98 Z2151 98),(R u63 Z3246 63)⟩,⟨Z385,Z1433,Z2339,Z3929⟩,⟨Z618,(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2696 u114 114),Z4065⟩,⟨(R u82 Z901 82),(R u98 Z1949 98),Z2994,(R u82 Z901 82)⟩⟩,⟨⟨Z139,(R Z1259 u27 27),(R Z2195 u171 171),Z3496⟩,⟨(R u65 Z441 65),(R u125 Z1482 125),(R u63 Z2394 63),Z3955⟩,⟨Z659,Z1778,Z2794,Z4095⟩,⟨(R u18 Z981 18),Z2014,Z3071,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1325 82),Z2252,Z3756⟩,⟨(R Z511 u66 66),Z1528,(R (R (R Z2539 u97 97) u114 114) u117 117),Z3977⟩,⟨(R Z718 u80 80),(R u98 Z1837 98),Z2897,Z4121⟩,⟨(R u87 Z1051 87),Z2053,(R (R Z3122 u123 123) u128 128),(R u87 Z1051 87)⟩⟩,⟨⟨Z330,Z1406,(R (R Z2299 u61 61) u173 173),Z3907⟩,⟨Z556,Z1550,(R (R Z2645 u119 119) u123 123),Z4011⟩,⟨Z780,(R (R Z1903 u97 97) u117 117),(R u125 Z2945 125),Z4154⟩,⟨Z1126,Z2097,(R u125 Z3210 125),Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u87 Z1216 87),(R u98 Z2158 98),(R u63 Z3268 63)⟩,⟨Z398,Z1439,(R u112 Z2358 112),(R Z3935 u117 117)⟩,⟨Z634,(R u34 (R u1 Z1668 1) 34),Z2716,Z4071⟩,⟨(R u82 Z907 82),(R Z1983 u167 167),Z3004,(R u82 Z907 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u91 Z1273 91),Z2205,Z3561⟩,⟨(R u65 Z449 65),(R u125 Z1493 125),(R u63 Z2401 63),Z3959⟩,⟨Z667,Z1790,(R (R Z2804 u114 114) u117 117),Z4104⟩,⟨(R u82 Z1000 82),Z2021,(R Z3092 u188 188),(R u82 Z1000 82)⟩⟩,⟨⟨Z275,(R u82 Z1332 82),Z2257,Z3848⟩,⟨Z539,Z1534,(R u34 (R u18 Z2561 18) 34),Z3986⟩,⟨Z722,(R u98 Z1841 98),(R (R Z2906 u119 119) u128 128),(R Z4128 u117 117)⟩,⟨(R u18 Z1077 18),(R u112 Z2057 112),(R u127 (R u125 Z3162 125) 127),(R u18 Z1077 18)⟩⟩,⟨⟨Z335,Z1413,(R u125 Z2308 125),Z3914⟩,⟨Z565,(R u63 Z1569 63),Z2653,Z4016⟩,⟨Z788,(R u34 Z1910 34),(R u125 Z2956 125),(R Z4158 u117 117)⟩,⟨(R u87 Z1167 87),Z2106,Z3220,(R u87 Z1167 87)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1223,Z2166,Z3317⟩,⟨(R Z404 u80 80),Z1452,(R u112 Z2367 112),Z3939⟩,⟨Z648,(R u98 Z1736 98),(R (R Z2726 u61 61) u181 181),Z4076⟩,⟨(R u91 (R u87 Z948 87) 91),Z1991,(R Z3016 u114 114),(R u91 (R u87 Z948 87) 91)⟩⟩,⟨⟨(R u65 Z221 65),Z1288,(R (R Z2219 u111 111) u123 123),Z3635⟩,⟨Z472,Z1503,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3966⟩,⟨Z671,(R Z1795 u97 97),(R u63 Z2817 63),Z4111⟩,⟨(R u82 Z1010 82),Z2041,Z3111,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u91 Z1381 91),Z2265,Z3868⟩,⟨Z545,Z1540,(R Z2619 u179 179),Z3994⟩,⟨Z736,Z1867,Z2912,Z4132⟩,⟨(R u82 Z1103 82),Z2070,Z3177,(R u82 Z1103 82)⟩⟩,⟨⟨(R u87 Z342 87),(R u91 Z1424 91),(R u125 Z2319 125),Z3918⟩,⟨Z601,(R Z1629 u160 160),Z2678,Z4054⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1932 98),Z2965,Z4162⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R Z2115 u97 97),(R u63 Z3234 63),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1227,Z2184,Z3489⟩,⟨(R u1 Z421 1),(R (R Z1473 u61 61) u157 157),(R u112 Z2371 112),Z3946⟩,⟨Z653,Z1751,Z2762,Z4081⟩,⟨(R u91 (R u87 Z960 87) 91),(R (R Z2008 u111 111) u119 119),(R u63 Z3024 63),(R u91 (R u87 Z960 87) 91)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1308 18),Z2227,Z3670⟩,⟨Z498,Z1513,Z2488,Z3971⟩,⟨Z703,(R u98 Z1827 98),(R Z2880 u184 184),Z4116⟩,⟨Z1032,(R u112 Z2045 112),(R (R Z3118 u123 123) u128 128),Z1032⟩⟩,⟨⟨Z307,(R (R u91 Z1391 91) u123 123),Z2273,Z3899⟩,⟨(R u91 Z550 91),Z1546,Z2636,Z4006⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1882,(R (R Z2934 u61 61) u185 185),Z4147⟩,⟨(R u82 Z1114 82),Z2091,(R (R Z3200 u61 61) u190 190),(R u82 Z1114 82)⟩⟩,⟨⟨(R u87 Z346 87),(R u91 Z1428 91),(R Z2324 u111 111),Z3924⟩,⟨(R Z613 u80 80),Z1643,Z2682,Z4061⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1942 98),Z2977,Z4166⟩,⟨Z1200,(R u34 Z2125 34),(R u63 Z3242 63),Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u87 Z1213 87),(R u98 Z2152 98),(R (R u63 (R Z3247 u61 61) 63) u191 191)⟩,⟨Z386,Z1436,(R Z2355 u48 48),Z3930⟩,⟨Z621,(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2697 u114 114),Z4067⟩,⟨(R u82 Z902 82),Z1958,Z2995,(R u82 Z902 82)⟩⟩,⟨⟨Z161,(R u91 Z1262 91),(R Z2196 u171 171),Z3521⟩,⟨(R u65 Z443 65),Z1490,(R u63 Z2396 63),(R Z3956 u117 117)⟩,⟨Z660,Z1780,Z2795,Z4099⟩,⟨(R u82 Z997 82),Z2015,Z3073,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1328 82),(R u112 Z2254 112),Z3771⟩,⟨Z512,Z1530,(R u34 (R u18 Z2551 18) 34),Z3978⟩,⟨(R Z719 u80 80),(R u98 Z1838 98),Z2898,Z4122⟩,⟨(R u87 Z1052 87),(R u112 Z2054 112),(R u127 (R u125 Z3151 125) 127),(R u87 Z1052 87)⟩⟩,⟨⟨Z331,Z1407,(R (R Z2300 u61 61) u173 173),Z3908⟩,⟨(R u91 Z557 91),Z1551,(R (R Z2646 u119 119) u123 123),Z4012⟩,⟨Z782,(R (R Z1904 u97 97) u117 117),Z2947,Z4155⟩,⟨(R u87 Z1156 87),Z2100,(R u125 Z3211 125),(R u87 Z1156 87)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u87 Z1217 87),(R u98 Z2160 98),(R u63 Z3269 63)⟩,⟨(R Z400 u80 80),Z1440,(R u112 Z2359 112),Z3936⟩,⟨Z645,(R u34 (R u1 Z1669 1) 34),(R (R Z2721 u61 61) u181 181),Z4073⟩,⟨(R u82 Z910 82),(R Z1984 u167 167),Z3007,(R u82 Z910 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u91 Z1274 91),Z2211,Z3582⟩,⟨(R u65 Z450 65),(R Z1494 u95 95),(R u63 Z2402 63),Z3960⟩,⟨Z668,Z1791,(R u63 Z2808 63),Z4108⟩,⟨(R u82 Z1007 82),Z2027,(R Z3093 u188 188),(R u82 Z1007 82)⟩⟩,⟨⟨Z282,(R u91 Z1369 91),Z2258,Z3849⟩,⟨(R u91 Z541 91),Z1535,Z2594,Z3987⟩,⟨(R Z723 u80 80),Z1852,(R (R Z2907 u119 119) u128 128),Z4129⟩,⟨(R u18 Z1083 18),Z2060,(R u127 (R u125 Z3163 125) 127),(R u18 Z1083 18)⟩⟩,⟨⟨(R u87 Z336 87),(R Z1418 u27 27),Z2309,Z3915⟩,⟨(R Z588 u140 140),Z1606,Z2654,Z4050⟩,⟨Z789,(R u34 Z1917 34),(R u125 Z2957 125),(R Z4159 u117 117)⟩,⟨(R (R u87 Z1176 87) u95 95),(R Z2111 u97 97),Z3222,(R (R u87 Z1176 87) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1224,Z2170,Z3328⟩,⟨(R Z405 u80 80),(R (R Z1469 u61 61) u157 157),(R u112 Z2368 112),Z3940⟩,⟨Z650,(R u98 Z1739 98),Z2753,Z4077⟩,⟨(R u87 Z950 87),Z1997,(R Z3017 u114 114),(R u87 Z950 87)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3639⟩,⟨Z486,Z1504,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3967⟩,⟨(R Z692 u142 142),(R Z1796 u97 97),(R u63 Z2820 63),Z4112⟩,⟨(R u82 Z1011 82),(R u112 Z2042 112),Z3112,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z299 u66 66),(R (R u91 Z1388 91) u95 95),(R u112 Z2266 112),Z3895⟩,⟨(R u91 Z546 91),Z1541,(R Z2620 u179 179),Z3996⟩,⟨Z761,Z1874,Z2916,Z4141⟩,⟨(R u82 Z1107 82),Z2076,Z3194,(R u82 Z1107 82)⟩⟩,⟨⟨(R u87 Z343 87),(R u91 Z1425 91),Z2320,Z3919⟩,⟨Z607,(R Z1630 u160 160),Z2679,Z4055⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1936 98),Z2966,Z4163⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R Z2116 u97 97),(R u63 Z3235 63),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1228,(R Z2191 u171 171),Z3491⟩,⟨(R u1 Z426 1),Z1478,Z2374,Z3949⟩,⟨Z656,Z1752,Z2767,Z4083⟩,⟨(R u91 (R u87 Z961 87) 91),(R (R Z2009 u111 111) u119 119),(R u63 Z3029 63),(R u91 (R u87 Z961 87) 91)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1316 82),Z2232,Z3697⟩,⟨Z501,Z1515,Z2499,Z3973⟩,⟨Z704,(R u98 Z1828 98),(R Z2881 u184 184),Z4118⟩,⟨Z1043,(R u112 Z2046 112),(R (R Z3119 u123 123) u128 128),Z1043⟩⟩,⟨⟨Z309,(R (R (R u91 Z1392 91) u95 95) u123 123),Z2276,Z3902⟩,⟨Z551,Z1547,(R (R Z2641 u119 119) u123 123),(R Z4007 u117 117)⟩,⟨(R (R Z776 u95 95) u111 111),Z1887,(R (R Z2938 u61 61) u185 185),Z4149⟩,⟨(R u82 Z1115 82),Z2093,(R (R Z3201 u61 61) u190 190),(R u82 Z1115 82)⟩⟩,⟨⟨Z348,(R u91 Z1429 91),Z2329,Z3925⟩,⟨(R Z614 u80 80),(R (R Z1653 u80 80) u95 95),Z2690,Z4062⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1943 98),Z2978,Z4167⟩,⟨Z1202,(R u34 Z2137 34),(R u63 Z3243 63),Z1202⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
