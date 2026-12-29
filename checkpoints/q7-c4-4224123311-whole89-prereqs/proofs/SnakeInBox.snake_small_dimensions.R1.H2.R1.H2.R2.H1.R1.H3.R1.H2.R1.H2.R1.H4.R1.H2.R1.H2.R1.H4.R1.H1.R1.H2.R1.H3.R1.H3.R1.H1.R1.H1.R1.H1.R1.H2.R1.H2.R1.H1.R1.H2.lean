import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2075367 : Store4 := (node (node (node (node (node (lf 548871) (lf 12550815914) (lf 62129722695761) (lf 1278038)) (node (lf 417811) (lf 13490512009) (lf 1056831) (lf 12483076154)) (node (lf 1297089471455625232) (lf 7852466261) (lf 3195205) (lf 15704342618)) (node (lf 106114751783057) (lf 106994141352965631956762658) (lf 3277173) (lf 106114751783057))) (node (node (lf 4765048839) (lf 4362543137) (lf 64329148424243) (lf 639011)) (node (lf 954848893111279762) (lf 7315497035) (lf 3350935) (lf 131954281152576)) (node (lf 30239724199943) (lf 1540279456911474710) (lf 3424599) (lf 2064485)) (node (lf 16308953267) (lf 1612345298024710182) (lf 3506559) (lf 16308953267))) (node (node (lf 109960827576454) (lf 1728707) (lf 1675405039932047444) (lf 11677646894)) (node (lf 1253401) (lf 1504245711217672206) (lf 3195173) (lf 15704342595)) (node (lf 1342104577880973346) (lf 53332287234073) (lf 3514795) (lf 1342104577880973346)) (node (lf 31339772698647) (lf 132506789404873) (lf 128652524994576) (lf 31339772698647))) (node (node (lf 11745222795) (lf 47834057990151) (lf 13872528070710125199416) (lf 12214550582)) (node (lf 18925174802) (lf 131955422757064) (lf 3359031) (lf 16107044942)) (node (lf 11142112670088899674126) (lf 1567303803656110156) (lf 3457387) (lf 11142112670088899674126)) (node (lf 66524816023577) (lf 129758144512170) (lf 10201333784) (lf 66524816023577)))) (node (node (node (lf 1597575) (lf 2588730) (lf 13577380161132188794928) (lf 15436316774)) (node (lf 12013723795) (lf 15638143177) (lf 8658034753) (lf 133053390143546)) (node (lf 10805780625) (lf 16443416787) (lf 3342661) (lf 2064474)) (node (lf 105564995960976) (lf 133056343859394) (lf 3375481) (lf 105564995960976))) (node (node (lf 13355786375) (lf 12953518256) (lf 1666395090623021106) (lf 15435874339)) (node (lf 47832447000599) (lf 14027432139) (lf 3547567) (lf 639043)) (node (lf 10846928735012479320070) (lf 53332287348821) (lf 3359067) (lf 136354877866086)) (node (lf 102816619585683) (lf 127558852821158) (lf 95667175669776) (lf 102816619585683))) (node (node (lf 13624500363) (lf 696387) (lf 139104664576213) (lf 126455514972206)) (node (lf 48932092846103) (lf 53331750412361) (lf 3326245) (lf 16241279043)) (node (lf 129205167022219) (lf 136354006204616) (lf 3342691) (lf 129205167022219)) (node (lf 11437260579116744491030) (lf 136355080093896) (lf 16912613392) (lf 11437260579116744491030))) (node (node (lf 44532435656719) (lf 109964519030918) (lf 136905641238713) (lf 128655075131446)) (node (lf 14765260957) (lf 63227757764691) (lf 3506487) (lf 737366)) (node (lf 97318524510351) (lf 121510263619740) (lf 3342701) (lf 97318524510351)) (node (lf 106115288719513) (lf 62129722712141) (lf 131951596797976) (lf 106115288719513)))) (node (node (node (lf 106662426919046) (lf 4362592303) (lf 132507057660081) (lf 16644276344)) (node (lf 86321931657363) (lf 50033081294923) (lf 3162371) (lf 13087801408)) (node (lf 106113677893785) (lf 16443482325) (lf 3490121) (lf 16107044960)) (node (lf 131954281685136) (lf 893029) (lf 3187075) (lf 131954281685136))) (node (node (lf 11208417415) (lf 106115221553312) (lf 134156727894226) (lf 16643981347)) (node (lf 10268893331) (lf 15906513101) (lf 3244301) (lf 737347)) (node (lf 127005875364007) (lf 66526963769431) (lf 3490139) (lf 136355146301546)) (node (lf 1515699) (lf 66528037642343) (lf 9664225296) (lf 1515699))) (node (node (lf 43431850270727) (lf 1745091) (lf 16980582645) (lf 136351119769646)) (node (lf 101715094462601) (lf 62127843434513) (lf 3162411) (lf 2064451)) (node (lf 128655344099466) (lf 51133398278219) (lf 3457383) (lf 128655344099466)) (node (lf 101167352135846) (lf 59930565173291) (lf 100065759117336) (lf 101167352135846))) (node (node (lf 792721505079378056) (lf 7047028807) (lf 136904768684216) (lf 16912924726)) (node (lf 1319055) (lf 63227757748243) (lf 3309887) (lf 15704342614)) (node (lf 96768768688270) (lf 53332287299617) (lf 3457393) (lf 96768768688270)) (node (lf 16711688377) (lf 132507057873101) (lf 1277987) (lf 16711688377)))) (node (node (node (lf 2617368583) (lf 11732417495893935570990) (lf 132506990543024) (lf 12482723875)) (node (lf 10537345173) (lf 112163810721930) (lf 3252619) (lf 12885688384)) (node (lf 417827) (lf 48934106587159) (lf 3457359) (lf 15435874405)) (node (lf 63225610002451) (lf 1612345848116297798) (lf 3383707) (lf 63225610002451))) (node (node (lf 1188989885655097350) (lf 680003) (lf 133605831098546) (lf 105564793733166)) (node (lf 100615582834823) (lf 44535523106831) (lf 3277083) (lf 827459)) (node (lf 126455515504774) (lf 66526426882073) (lf 3375457) (lf 16913399920)) (node (lf 2007225) (lf 13282160193960349040712) (lf 9664413712) (lf 2007225))) (node (node (lf 96216999387275) (lf 116561924391106) (lf 66528306077785) (lf 12214362166)) (node (lf 7969822186296669536392) (lf 53331750363153) (lf 3457327) (lf 786510)) (node (lf 26941189349391) (lf 1558296054712647754) (lf 3309929) (lf 26941189349391)) (node (lf 1515577) (lf 1630361895557480490) (lf 13087473688) (lf 1515577))) (node (node (lf 7674638256168252850312) (lf 99135754527527676485877768) (lf 16980541676) (lf 12482887738)) (node (lf 35736342700049) (lf 1744981) (lf 3506497) (lf 2064470)) (node (lf 35737416622097) (lf 12987084341976047943712) (lf 3424627) (lf 35737416622097)) (node (lf 3959840811) (lf 138554371817676) (lf 12886179904) (lf 3959840811))))) (node (node (node (node (lf 1161964990027153414) (lf 1532082) (lf 62129454063665) (lf 1278042)) (node (lf 679955) (lf 14564335817) (lf 25636634686) (lf 126456320278586)) (node (lf 10805813401) (lf 7852499029) (lf 3227973) (lf 16107044954)) (node (lf 132504104607919) (lf 106994141370980030466244642) (lf 3309941) (lf 132504104607919))) (node (node (lf 79187223900077411688054791) (lf 4362477601) (lf 1666395641519816786) (lf 704547)) (node (lf 1237015) (lf 6241787981) (lf 3449251) (lf 133053792796736)) (node (lf 56628540203047) (lf 1540279456911376406) (lf 3473751) (lf 128658296356966)) (node (lf 12550824083) (lf 128108608643239) (lf 3539327) (lf 12550824083))) (node (node (lf 109961364447366) (lf 1859779) (lf 139104933028083) (lf 11677679662)) (node (lf 31338296188951) (lf 1712209) (lf 3227941) (lf 15705071722)) (node (lf 102816082649227) (lf 66526963769369) (lf 3539297) (lf 102816082649227)) (node (lf 11437260579666835947558) (lf 136904835915977) (lf 131951059927056) (lf 11437260579666835947558))) (node (node (lf 11745222791) (lf 56630151012359) (lf 13872528070710125068344) (lf 12214599734)) (node (lf 10738704532) (lf 114912656949392) (lf 3408183) (lf 16241279054)) (node (lf 11142112670088899641358) (lf 139103053717661) (lf 3506539) (lf 11142112670088899641358)) (node (lf 12953526455) (lf 129758144315562) (lf 10201374744) (lf 12953526455)))) (node (node (node (lf 1204363) (lf 2588736) (lf 13577380161131920359472) (lf 15704752234)) (node (lf 14161207443) (lf 14564270217) (lf 8657969249) (lf 136351925076026)) (node (lf 12953329817) (lf 14832836821) (lf 3162439) (lf 827488)) (node (lf 131954281685166) (lf 133056612294850) (lf 3424633) (lf 131954281685166))) (node (node (lf 10134610055) (lf 12953518240) (lf 134706483716275) (lf 15704342563)) (node (lf 47832446984211) (lf 14832738507) (lf 3383707) (lf 1597518)) (node (lf 10847144907794593103878) (lf 66526426882133) (lf 3391835) (lf 16913317990)) (node (lf 133603213631667) (lf 127558852591782) (lf 100065222246416) (lf 133603213631667))) (node (node (lf 111062084075659) (lf 11953940565911115726914) (lf 16980549875) (lf 128654538260526)) (node (lf 48932092846089) (lf 62127843434569) (lf 3162407) (lf 16241942642)) (node (lf 102266259726474) (lf 119311240331416) (lf 3359079) (lf 102266259726474)) (node (lf 101717107859607) (lf 136355549880520) (lf 10470227992) (lf 101717107859607))) (node (node (lf 44533509398543) (lf 1646665) (lf 136905574121688) (lf 131953610063926)) (node (lf 120957017759892) (lf 63228026200147) (lf 3522871) (lf 786518)) (node (lf 97318524477583) (lf 53332555800657) (lf 3285391) (lf 97318524477583)) (node (lf 136902151184567) (lf 1639370194860933196) (lf 133051108442136) (lf 136902151184567)))) (node (node (node (lf 1105927) (lf 4228341815) (lf 132506789224625) (lf 2064540)) (node (lf 10268876947) (lf 58829174317131) (lf 3187075) (lf 12885540928)) (node (lf 864779649611399312) (lf 14832803989) (lf 3359055) (lf 16241279072)) (node (lf 1466419) (lf 958565) (lf 3219847) (lf 1466419))) (node (node (lf 13355901063) (lf 1597507) (lf 134156727894194) (lf 2064419)) (node (lf 100615582834835) (lf 15906611405) (lf 3490065) (lf 1597530)) (node (lf 127005338427527) (lf 53332287348761) (lf 3539291) (lf 16913350762)) (node (lf 1466517) (lf 62129454243913) (lf 13087408144) (lf 1466517))) (node (node (lf 43433863553039) (lf 1679561) (lf 16712114389) (lf 16912859182)) (node (lf 6789122479188201341064) (lf 62128917192781) (lf 3309867) (lf 2064579)) (node (lf 1053944579064422538) (lf 6241869907) (lf 3506535) (lf 1053944579064422538)) (node (lf 101167352135830) (lf 1630362445917470794) (lf 102264782405656) (lf 101167352135830))) (node (node (lf 936836693155233928) (lf 7047094345) (lf 1121530463204868280) (lf 105565599039546)) (node (lf 1237135) (lf 63228026183699) (lf 3350935) (lf 16107044950)) (node (lf 96768768655502) (lf 12987084341976316444752) (lf 3482023) (lf 96768768655502)) (node (lf 16711622809) (lf 139104127639757) (lf 11678220334) (lf 16711622809)))) (node (node (node (lf 4764852231) (lf 1581121) (lf 132506722107568) (lf 12885426211)) (node (lf 117108525703317) (lf 1679437) (lf 3260675) (lf 12885729344)) (node (lf 811043) (lf 48934106488855) (lf 3490127) (lf 16107044965)) (node (lf 11289920815357025861650) (lf 1612345848116297766) (lf 3408255) (lf 11289920815357025861650))) (node (node (lf 84122371432583) (lf 811075) (lf 2007157) (lf 11677491246)) (node (lf 12282159251) (lf 1504246261309063238) (lf 3326235) (lf 1597541)) (node (lf 126456052375686) (lf 66526963769429) (lf 3440993) (lf 136355683172466)) (node (lf 2007189) (lf 13282196222757368004680) (lf 9664462864) (lf 2007189))) (node (node (lf 9731956871) (lf 1630279) (lf 66528306077753) (lf 13087719478)) (node (lf 7969822190145161576584) (lf 62128917192721) (lf 3506479) (lf 827470)) (node (lf 26941189316623) (lf 1810525) (lf 3342697) (lf 26941189316623)) (node (lf 35737953558553) (lf 130307900334283) (lf 10201186328) (lf 35737953558553))) (node (node (lf 1204243) (lf 14027399367) (lf 16980541660) (lf 12482953274)) (node (lf 53328528744465) (lf 6241820755) (lf 3522881) (lf 786522)) (node (lf 62126769446959) (lf 1859683) (lf 3506547) (lf 62126769446959)) (node (lf 483379) (lf 138554573168844) (lf 1278019) (lf 483379))))) (node (node (node (node (lf 1138823) (lf 1532074) (lf 13577380161132188991568) (lf 1278048)) (node (lf 12013707411) (lf 15638077641) (lf 8658034801) (lf 128655343566906)) (node (lf 10805813393) (lf 14564368595) (lf 3260741) (lf 16241279066)) (node (lf 132503030849681) (lf 133606435250403) (lf 3342709) (lf 132503030849681))) (node (node (lf 9597689991) (lf 35737953509409) (lf 1666395641519816754) (lf 737315)) (node (lf 47830433718291) (lf 7315529805) (lf 3482023) (lf 136352327729216)) (node (lf 56628003266567) (lf 1540278906820018198) (lf 3490135) (lf 131956831289446)) (node (lf 16308986035) (lf 128108608413863) (lf 83572547584016) (lf 16308986035))) (node (node (lf 11476787339) (lf 598083) (lf 136905641320661) (lf 11677728814)) (node (lf 48930482233367) (lf 53331750412365) (lf 3260709) (lf 16107044931)) (node (lf 129205167055019) (lf 136903762026649) (lf 3162467) (lf 129205167055019)) (node (lf 11437260579666835947542) (lf 136905372803273) (lf 133050571571216) (lf 11437260579666835947542))) (node (node (lf 1187857) (lf 98531217785703672605851654) (lf 13872528070709319761976) (lf 12214640694)) (node (lf 120957017759892) (lf 1728595) (lf 3424567) (lf 16643981390)) (node (lf 11142112669538808283150) (lf 139103053652125) (lf 3539307) (lf 11142112669538808283150)) (node (lf 12416639129) (lf 129207784521898) (lf 126454038577176) (lf 12416639129)))) (node (node (node (lf 1597579) (lf 4362592315) (lf 132507057856721) (lf 16107405424)) (node (lf 14161436819) (lf 15638012041) (lf 8657969217) (lf 16912957498)) (node (lf 12953329809) (lf 16443449557) (lf 3211591) (lf 15435874400)) (node (lf 131953275027600) (lf 827491) (lf 3449251) (lf 131953275027600))) (node (node (lf 11208351879) (lf 12953452704) (lf 134706483585203) (lf 16107044899)) (node (lf 47832446984199) (lf 15906480331) (lf 3424519) (lf 704579)) (node (lf 10847144912192639614982) (lf 48934106603545) (lf 3440987) (lf 131957099724906)) (node (lf 133602945163411) (lf 127008761233574) (lf 102264245534736) (lf 133602945163411))) (node (node (lf 2195472) (lf 1646787) (lf 16443662549) (lf 131953073193006)) (node (lf 84628054252200188107210760) (lf 62128917192783) (lf 3211559) (lf 16643981379)) (node (lf 128655344124075) (lf 136354006204568) (lf 3408231) (lf 128655344124075)) (node (lf 100617327796375) (lf 1925227) (lf 10200834072) (lf 100617327796375))) (node (node (lf 82209907429036952849072136) (lf 5436416071) (lf 136905574121656) (lf 133053121708086)) (node (lf 10805764239) (lf 63228026216531) (lf 3244349) (lf 827478)) (node (lf 96218744414351) (lf 53332555800609) (lf 3375473) (lf 96218744414351)) (node (lf 136901614297241) (lf 1639371844329701452) (lf 136349643374616) (lf 136901614297241)))) (node (node (node (lf 4764803079) (lf 4228341807) (lf 132506990739664) (lf 11677319203)) (node (lf 117108257235091) (lf 58829979639883) (lf 3195139) (lf 12885606464)) (node (lf 319523) (lf 16443416725) (lf 3408207) (lf 16643981408)) (node (lf 32439284424723) (lf 1892455) (lf 3416479) (lf 32439284424723))) (node (node (lf 13356032135) (lf 581699) (lf 134156727763122) (lf 100067235512366)) (node (lf 10268893319) (lf 44535523139655) (lf 3326231) (lf 786499)) (node (lf 127005875298439) (lf 66526426882121) (lf 3244381) (lf 133057014022256)) (node (lf 2007219) (lf 66527500755017) (lf 9664315408) (lf 2007219))) (node (node (lf 43433863536647) (lf 1745097) (lf 16980549845) (lf 102266795671606)) (node (lf 7969714099905612644488) (lf 53331750395921) (lf 3408175) (lf 704590)) (node (lf 1433647) (lf 6241869899) (lf 3539303) (lf 1433647)) (node (lf 101167352037526) (lf 1630362445917470762) (lf 105563317338136) (lf 101167352037526))) (node (node (lf 936845489248256136) (lf 7047159881) (lf 139104664527069) (lf 12482797626)) (node (lf 10738647182) (lf 133055135768770) (lf 3375425) (lf 16241279062)) (node (lf 96218677297294) (lf 12987084341976316444704) (lf 3506545) (lf 96218677297294)) (node (lf 136902151184537) (lf 139104396091597) (lf 12215091254) (lf 136902151184537)))) (node (node (node (lf 2617434119) (lf 35738356162593) (lf 1990771) (lf 548899)) (node (lf 14295441557) (lf 5436448843) (lf 3293443) (lf 126456722931776)) (node (lf 19596607522) (lf 1540279456911474758) (lf 3359063) (lf 16241279077)) (node (lf 12550856883) (lf 13208337187768711561254) (lf 3441023) (lf 12550856883))) (node (node (lf 110511187435657) (lf 1630403) (lf 66528306159701) (lf 13087653934)) (node (lf 12282159239) (lf 1504246261309063182) (lf 3293473) (lf 15435874371)) (node (lf 1400875) (lf 53332287332377) (lf 3473761) (lf 16913416306)) (node (lf 134152768077972) (lf 13282196226605860028488) (lf 9664503824) (lf 134152768077972))) (node (node (lf 96216999387271) (lf 47834058006599) (lf 66527500640313) (lf 12214452278)) (node (lf 7969822190145161560200) (lf 132505178579089) (lf 3522863) (lf 15435874382)) (node (lf 25841409253391) (lf 53332555817045) (lf 3359083) (lf 25841409253391)) (node (lf 66524816023607) (lf 130307900334251) (lf 10201251864) (lf 66524816023607))) (node (node (lf 188435) (lf 14564270279) (lf 16980476124) (lf 12482986042)) (node (lf 53330676293657) (lf 7852433491) (lf 3547567) (lf 827482)) (node (lf 62125695688721) (lf 63229100089443) (lf 3539315) (lf 62125695688721)) (node (lf 483371) (lf 1974385) (lf 1597596) (lf 483371))))) (node (node (node (node (lf 1204359) (lf 12550815914) (lf 13577380161132188991536) (lf 1278053)) (node (lf 14161191059) (lf 14027399305) (lf 8658034785) (lf 131953878499386)) (node (lf 12953329821) (lf 14832804051) (lf 3293509) (lf 16643981402)) (node (lf 132504104607889) (lf 128658297348290) (lf 3252619) (lf 132504104607889))) (node (node (lf 11208302727) (lf 96718788228421268019740704) (lf 1666395641519685682) (lf 786467)) (node (lf 47830433718279) (lf 7315628109) (lf 3514795) (lf 16913006656)) (node (lf 56628540137479) (lf 1777753) (lf 3539287) (lf 133056342933606)) (node (lf 16308920467) (lf 127558852821190) (lf 10470162448) (lf 16308920467))) (node (node (lf 13624270987) (lf 630851) (lf 16712114419) (lf 11677769774)) (node (lf 31337759301641) (lf 62127843434573) (lf 3309861) (lf 16107724912)) (node (lf 129204361715851) (lf 136903761928345) (lf 3309923) (lf 129204361715851)) (node (lf 11437260579666835849238) (lf 131957033582792) (lf 136349106503696) (lf 11437260579666835849238))) (node (node (lf 18143082831881) (lf 98531217821732469624815622) (lf 136905641238745) (lf 126456051843126)) (node (lf 120957017759892) (lf 50033618231379) (lf 3473719) (lf 2064462)) (node (lf 97318524510375) (lf 138553297895628) (lf 3244397) (lf 97318524510375)) (node (lf 16711622839) (lf 1941613) (lf 128653061865496) (lf 16711622839)))) (node (node (node (lf 1597587) (lf 4362592311) (lf 132507057856689) (lf 16241623154)) (node (lf 945853788350218387) (lf 1663051) (lf 8657838145) (lf 12885450816)) (node (lf 88521223381137) (lf 14564368533) (lf 3375433) (lf 15704342624)) (node (lf 1080969475564880016) (lf 860261) (lf 3506553) (lf 1080969475564880016))) (node (node (lf 13355835527) (lf 106115221553312) (lf 133605898215603) (lf 16241279011)) (node (lf 10256632912558071889926) (lf 14832771277) (lf 3293449) (lf 1597526)) (node (lf 100617059360903) (lf 53332287348809) (lf 3473755) (lf 133056611369066)) (node (lf 133603213598867) (lf 1908841) (lf 105562780467216) (lf 133603213598867))) (node (node (lf 1171471) (lf 1679555) (lf 139104933028053) (lf 133052584837166)) (node (lf 119307280507029) (lf 53331750412305) (lf 3326247) (lf 16644595832)) (node (lf 128654538793098) (lf 136354006106264) (lf 3424615) (lf 128654538793098)) (node (lf 828762948696850582) (lf 59930565173323) (lf 95667712540696) (lf 828762948696850582))) (node (node (lf 114910844690577) (lf 5973286983) (lf 136905573990584) (lf 136351656640566)) (node (lf 1319063) (lf 50033618214931) (lf 3277117) (lf 15435874390)) (node (lf 96768768688294) (lf 53332555735073) (lf 3441009) (lf 96768768688294)) (node (lf 12953526425) (lf 139104396091627) (lf 16912678936) (lf 12953526425)))) (node (node (node (lf 1543626759) (lf 4228309039) (lf 132506990739632) (lf 12214255651)) (node (lf 10537312403) (lf 129206375243915) (lf 3219847) (lf 12885639232)) (node (lf 352291) (lf 48934106587207) (lf 3440975) (lf 2064480)) (node (lf 63225878470707) (lf 57731273482279) (lf 3359103) (lf 63225878470707))) (node (node (lf 1122313) (lf 614467) (lf 1099011914909499570) (lf 102266258800686)) (node (lf 12282175639) (lf 44535523139599) (lf 3375385) (lf 1597536)) (node (lf 100067236438150) (lf 48934106505241) (lf 3318163) (lf 136355548954736)) (node (lf 1515669) (lf 66528037642313) (lf 9664380944) (lf 1515669))) (node (node (lf 9731956875) (lf 1745101) (lf 2039929) (lf 105565330604086)) (node (lf 7969822190145161576596) (lf 62128917192777) (lf 3440943) (lf 737358)) (node (lf 26941189349415) (lf 6107586635) (lf 3211625) (lf 26941189349415)) (node (lf 100617260679318) (lf 1630362445917274154) (lf 10201096216) (lf 100617260679318))) (node (node (lf 936845490254913678) (lf 5973286921) (lf 139104597410012) (lf 13087752250)) (node (lf 1318945) (lf 116562394103954) (lf 3440961) (lf 16643981398)) (node (lf 1450033) (lf 12987084341976316379168) (lf 3391859) (lf 1450033)) (node (lf 1531963) (lf 131957302051020) (lf 12483526714) (lf 1531963)))) (node (node (node (lf 4764917767) (lf 4362543153) (lf 64329148555347) (lf 1597475)) (node (lf 14295474325) (lf 6241755211) (lf 3326211) (lf 128655746220096)) (node (lf 1368103) (lf 12617969311018801217558) (lf 3408215) (lf 16643981413)) (node (lf 12282388627) (lf 1612345848116068390) (lf 3473791) (lf 12282388627))) (node (node (lf 900803498022609030) (lf 1663171) (lf 1675403390463279188) (lf 11677581358)) (node (lf 819738705199775878) (lf 1504246261309030414) (lf 3178789) (lf 15436636262)) (node (lf 58827831894059) (lf 66526963769417) (lf 3490145) (lf 16913465464)) (node (lf 1499191) (lf 136905372803303) (lf 126453501706256) (lf 1499191))) (node (node (lf 11745239183) (lf 56630687948871) (lf 13872528070710125199448) (lf 12214517814)) (node (lf 6107389971) (lf 132505178546321) (lf 3162419) (lf 15704342606)) (node (lf 11142112670088899674150) (lf 53332555817037) (lf 3391851) (lf 11142112670088899674150)) (node (lf 66524279136281) (lf 129758144512202) (lf 10201284632) (lf 66524279136281))) (node (node (lf 3422740499) (lf 15638012103) (lf 139104597410012) (lf 12483035194)) (node (lf 53330676293649) (lf 6241853525) (lf 3178821) (lf 15435874394)) (node (lf 62126769446929) (lf 106993846205060452603936802) (lf 3178869) (lf 62126769446929)) (node (lf 3959840811) (lf 70926084186217) (lf 1278030) (lf 3959840811))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f60be817f0c71 0x5f42d4817b0b5d 0x1d0616682ba82fb 0x1d0e39b87150dca) (w 0x152a3a2c28304b1 0x163426b47478b32 0xec438a47498a9e 0x166427a474b8e1a)) (q (w 0x13ee25484fa8e9b 0x13dc3a7c58d0b15 0x162c2c6856e8ea3 0xe9a3a9c40b0adf) (w 0x83c31a4755870a 0x163429d47578422 0x162e1bc858b0eb3 0xec422f475b88c6))) (q (q (w 0x12ac2cb84828ebb 0x1d7e2cc85388957 0x14e43b0c5990b2d 0x1d961bc87638906) (w 0x131a3b3c7470b11 0x92c08e85070a6e 0x15423b5c35d0ed3 0x1dbe1d0876d894a)) (q (w 0x120c3b0c7610b11 0x51410047718eba 0x1dd62cc856c8ee7 0x120c20587778b2e) (w 0x131e263811c8ef3 0x130c3bdc5870acd 0x140a3bec11d07d6 0xfae12583eb0ef6)))) (q (q (q (w 0x822259c5410965 0x474261849909da 0x12660a281748413 0x812276c12302bd) (w 0x1dfe0b0877b827a 0x8023a9c7530eb9 0x6ac10047818856 0x1e160bd82268f07)) (q (w 0x74a3c3c5a10905 0x47c0eb47898146 0x3ec1bc478b8742 0x85431c478d85b6) (w 0x83410786548f1f 0x1e4e09f81608f23 0x1e56108820d0c6d 0x17743cbc1030c01))) (q (q (w 0x3dc1bc83310686 0xde422e840a8f33 0x13d429c856d044e 0x6be0d780108f37) (w 0x70a26fc59109bd 0x9c021479d83ba 0x1e863ba854a8f3f 0x10d23d1c3ef0829)) (q (w 0xfbc1ef47a58886 0x1ea635780108f4f 0x18d432d80610021 0x1eb62a0853e8f57) (w 0x14623d7c37709f2 0x150428d47b18ae6 0x13923d9c4db0a37 0x166429444e58946))))) (q (q (q (q (w 0x1acc00845298a72 0x1ede36980108f6b 0x423dcc6910021 0x19dc00847bb8d6e) (w 0x1efe2ce84828f7b 0x13823e0c4a509b1 0x13a2270c4f50b32 0x163429047c3894e)) (q (w 0x1f1e2cc851c8f8b 0x196c00847c98b12 0x13642b9859e8f97 0x12a426e44d98906) (w 0x13763e285168953 0x1a5432f81dd0ded 0x1f3e09881d68f9b 0x198c32f83310cdd))) (q (q (w 0x1f4e3e385388fa3 0x1c523a6c74d0a39 0x1f56331869903ba 0x129e253853f06ed) (w 0x13223ebc4ff0495 0xc8a250c11d0942 0x110c23744c98a3a 0xe3c230871e8fb3)) (q (w 0x1f7610b86388fb7 0x1f7e349820f0cb9 0x1f8634c820f0cc5 0x144a3f1c1830451) (w 0x1f9e29c87e58b32 0x165429547e9857e 0x1ce23f5c51f0a57 0xe7a3f6c72b077e)))) (q (q (q (w 0x110c23547ef8a9e 0x128e25187ee8fe3 0x1fbe242848b0e29 0x1a923f9c3f50831) (w 0x1c523fac699090e 0x1fd63fa848f0912 0x1fde33184870cdd 0xe7c3fcc76d0a45)) (q (w 0x163428b47fb8646 0x1ffe09883aa8ffb 0x1bfa400c13102e9 0xeb2401c72705da) (w 0xe7a402c23d0486 0x50c10248078762 0x202e31e80109013 0x1ca2406c6ab0021))) (q (q (w 0x5c2407c70d090e 0xa141e448118286 0x1682409c419082e 0x121c39b45a18a82) (w 0x74a40ac7ef0e22 0x206605988178352 0x206e14182890835 0x19422b8c4a50ae1)) (q (w 0xfea40ec6410662 0x16642ae481f8562 0x15be2b784648abb 0x20860cb82030cfd) (w 0x15e2411c179044d 0xf9c20b45798b1a 0x209e0d48202904b 0x20a609e81930401)))))) (q (q (q (q (q (w 0x80a415c58908c9 0x64c101482d8362 0x20c62c88490905f 0x20ce08e8003097e) (w 0xa41ac43d08c5 0x12562868497092a 0x15da24bc34308c5 0x47c1d048378b2a)) (q (w 0x15dc2ca854c9073 0x10241dc4290742 0x20f606980d70516 0x124624984910005) (w 0x2f4249c0bb0021 0x21062ca84d4907f 0x17b2421c0890405 0x1942422c1db03ba))) (q (q (w 0x18e2423c68b027e 0x125a424c63503ba 0x48c1d0449783be 0x129625284e69097) (w 0x64c0cb82070cfd 0x77c08585e0909b 0x213e38a81bf0faa 0x11e022804707c9)) (q (w 0x11e2428c3ef07c1 0x1dd428948538876 0x215621d847a8eeb 0x11da2b7c56f0815) (w 0x13c0b0485787de 0x216e081860490b3 0x217634881dd0d9d 0x11ea42fc1970851)))) (q (q (q (w 0x21042bb4861836a 0x218e1ad88548aef 0x1542432c5730ac1 0x4fc1eb44a5894a) (w 0x21a61f3847690cf 0x157a435c3e708f1 0x21b627185958b2a 0x11f2437c1070c01)) (q (w 0xf0420a487187ce 0x157e420855e90e7 0x1192420c3e70829 0x113c23d4875875e) (w 0x19340bc85c290ef 0x21ee0aa817b10f3 0x71a43cc17d10f1 0x77c352487d823e))) (q (q (w 0x22062c6854e90ff 0x1052441c30b04b1 0x6e423848858792 0x80c339488788d6) (w 0x222e19c84629113 0x12961cf84a5038d 0xf5a446c14702e9 0x4e40eb488f90ca)) (q (w 0x224e2ec80109123 0x92c001883109fd 0x6560ca883289ff 0x8aa418c3af08d9) (w 0xc3423b489583d6 0x226624786a6912f 0xde244dc27d04d1 0x15042ba489d85b6))))) (q (q (q (q (w 0x22860d58202913f 0x812451c3110861 0x138411348a58292 0x18e43288849038a) (w 0x11ec32944e18c6a 0x22a60d58438914f 0x118a455c19f03a5 0xdd23b0c4830ec2)) (q (w 0x14ac2cd48ad8ec6 0x13fa457c48306b2 0x9ec1d548b18522 0xbb432f48b3850a) (w 0xa0402148b58cc2 0xefc20d48b78052 0xc8c3e983789173 0xbbc17384fe9177))) (q (q (w 0x22f61d7841a89ff 0x784113846502ee 0x15842b9852e917f 0xa542b0c3d906b2) (w 0x230e0da82009183 0xec41a1858b08c9 0x227e44f853e8b17 0x23161d982d70809)) (q (w 0x231e21881b50871 0x194a464c1a10865 0x113421848cb8892 0x64c21a48cd870a) (w 0x5dc0c3844d09c2 0xb0c166864d0836 0xf74025444d88ae 0x332467c43909c3)))) (q (q (q (w 0x147407b8599096e 0x2a402b832301ea 0x173c05f803f03be 0x190401b86350016) (w 0x33608480f4807f 0x1f9c15d44b780ae 0x1132469c37911a3 0x8ac05186390eae)) (q (w 0x16a408484b70792 0x115c40e88d3059e 0x1136324864104be 0x1f0e0e287c30a49) (w 0x21240c983230eae 0x8ac46780a30c72 0x190431a8057096e 0x113407b80411093))) (q (q (w 0x190440e825f007e 0x18fc46686490c8a 0x6c421a403f88ae 0x10c201fc03f0372) (w 0xb0421d804f09c2 0x16342c48517092e 0xc8c28e85210b32 0x191412f83390152)) (q (w 0x233432485cf0c82 0x1044170444d8c6a 0x34a24bc07100e6 0x18e42f981ef0136) (w 0xb3c46980f701fe 0x26e32284b70b52 0xaec16784970b51 0xc8c290858d0a2e))))))) (q (q (q (q (q (q (w 0x26c05180ef01e6 0x1904322825f103a 0x192412b803f089a 0xfe22b863f119a) (w 0x26e32683ef0ca5 0x1624232844d8762 0x2a4191851d0b32 0x77c320825f0672)) (q (w 0x18d446686490b9e 0x12dc068884889c3 0x97c27080410212 0x2334324863f0c82) (w 0x34622b8645103a 0x42428ec057092d 0xde403382be9093 0x143c29c851704f2))) (q (q (w 0x152c2a785990b1a 0x14dc2a383830732 0xc458849d076a 0xb3c12f80ab015a) (w 0x143e0f7822a80cf 0x22ec07b80ff0c72 0x21242d482cf00ce 0x97c322881d01a2)) (q (w 0x115c01f84e10c82 0x107432386150c76 0x18d417c8257079a 0x190c466863f0c92) (w 0x19e0d8846e807f 0xe641d781b108d9 0xc8c29285410aa6 0xd1405485ce81a3)))) (q (q (q (w 0xc9c320825f01a2 0x10c421a837b00ce 0x3463248635088a 0xdd2270c4850135) (w 0xfa3acc5210eb2 0x18fc068865109c2 0x122c04d403f919a 0x1386166840481a3)) (q (w 0x11362a9844d0731 0xde2424c1490f05 0xd0c1ba48cf8592 0xde4166864c91ab) (w 0x1664329853907de 0x13fa46bc4830b2e 0xc741af82c9014e 0x148c1ba83790646))) (q (q (w 0x15442cc85730a72 0x11b41d783990a96 0x235c3ca863903d6 0x97c32386150c76) (w 0x3ec28e85a88aa3 0x10c321855101ee 0xc9c1a286450b9e 0x10c421a837b00ce)) (q (w 0x19043248257088a 0xfc466863f1092 0x15c08680f48a3b 0x22c41da83988aa3) (w 0x127429b85470706 0x97c05380a50006 0x13c08580f491b3 0x144c46c82bf0b9e))))) (q (q (q (q (w 0x14e42a085990aa6 0xb3c1bc88d30a7e 0x18ec05185510b52 0x144e12f86470c2a) (w 0x144c45d82cd0135 0xf3446b87950c72 0x190c320863f04be 0x191432882f9103a)) (q (w 0xb3c2d4409b883a 0x3d40278057057e 0x148428c83230146 0x16742cf858d0ae6) (w 0x7a409c81d48a27 0x15442d480fb0b9e 0x16a4021849683d3 0x2dc07985cf01f6))) (q (q (w 0x120c3ca863903d2 0x190431f825f0a26 0x95c40e80f70c92 0x212428e809b0c8a) (w 0xfe01f88cd0c92 0xfc04dc0d10c89 0xf6c4658430807f 0x149201fc03f01a3)) (q (w 0xc8c0f4c4830b42 0x18fc24bc25f07b7 0xd1410985cf0152 0x19c3248637064e) (w 0x10d43208385035e 0x18f401f84450862 0x10e41ee82068a27 0xb24458451d835e)))) (q (q (q (w 0x3d402782bf0582 0x146419180a3015a 0x167c2c685730a42 0x190c10984830b3a) (w 0x18ec40e88d701ee 0x190417c86470c2a 0x97c322863f0426 0x1ec28e86370c7e)) (q (w 0x1904324863d0022 0x14762cd84828a33 0x144e289803f0a31 0x10e41f281af0295) (w 0x6b446584348a33 0xe1404d85130c6a 0x18f401f80110a32 0x1664264403f81a2))) (q (q (w 0x19c18588a681a3 0x229a264c445086a 0x227c202451386b6 0x144c1d882cd06ea) (w 0x194c1f784490c9a 0x1424125451387ce 0x10d228cc2c50a13 0xec06945218342)) (q (w 0x3f405185a90b9e 0x149431c832301fe 0x113407b85410456 0xdec0d881b30a26) (w 0x97c4658431086a 0x194440e863f0c82 0x192401f84c90c8a 0x113601a83a8807f)))))) (q (q (q (q (q (w 0xfe466809b007d 0x26e2cb875f06e5 0x13aa264c5410a49 0x7142d184eb89fa) (w 0x3f445644fd8906 0x149627581c88a27 0x4e229fc2cd0811 0x15460e881d30062)) (q (w 0x9642b9c3f30ca5 0x120a01fc63d007e 0xc1c45345978eee 0x18f42b982590612) (w 0x14dc2c1403f807e 0x15ce125843f0a0e 0xc822ccc3b10731 0x74a2cdc53b0f8a))) (q (q (w 0xcc0eb459d8116 0x111c46445a1875a 0x140e281824a8eef 0x9a2424c53906e5) (w 0x229e1d383a9006a 0x11aa464c3cb074d 0x11e432948cd877e 0x2366221847891af)) (q (w 0x17ca46dc44308ed 0x111c29048dd86ca 0xc8c3e983728a43 0x141e283824a91bf) (w 0x11e2470c37b0861 0x237423e47818f02 0xfc31e82590ca6 0x238e16e841891bb)))) (q (q (q (w 0xdda04dc09b0905 0xde23f3c2bd0fce 0x150429847e98fd2 0x235e01f88d68a63) (w 0x239632487710c99 0x232e46b88cb11b9 0xf841ef80490531 0x153e3fe854e91af)) (q (w 0xf7a2a5c75f0a95 0x1ff61bd875f851e 0xaea46ec3af082d 0x97c3a048e784be) (w 0x20741d7845e91d3 0x23ae328863d114e 0x89a476c3bf0829 0xc40e848ef83b6))) (q (q (w 0x7ac23748f183a6 0xe26121838891e7 0x9a217bc24105ed 0x8fc14c4269847a) (w 0xbd612082f48533 0x226a43cc21b10f1 0x12143ae489b847a 0xee61c783b88ebb)) (q (w 0x99a21fc393087d 0xe3c1dd4267846a 0xef61c783bc8777 0x66a220c3930881) (w 0x454094419b8232 0xe461c883ec8253 0x4b20a0c1170281 0x454095412d822a))))) (q (q (q (q (w 0x99611a82648257 0xdfa1c0c11b0701 0x46c1c1437f8236 0xfb6030888c8707) (w 0x1e723c6c48b0f19 0x122c44e479d841e 0x227608b8832911b 0x13fa458c2371161)) (q (w 0x121c2c544ff8472 0x1e6e244879a8b17 0xa24ec49d0005 0x126c001449f893e) (w 0x8e25680228007 0x47224dc4bf0239 0x130c08e44ad8982 0x476262811c897f))) (q (q (w 0x92a10cc4f10431 0x141412544c18a02 0x9e628882788497 0x120a261c5a30905) (w 0x163401144838b3e 0x9e62a082788047 0x142a262c5910a89 0x164426544f18b22)) (q (w 0x13462c884d08997 0x1302256c5930959 0x161c25f44c18b26 0x14062c38502897f) (w 0x472001c56b0005 0x15ac125411d8ad6 0x12be29b84ae8497 0x127225ec5370979)))) (q (q (q (w 0x14dc283449d8a6e 0x12d627984b48a07 0x133a25dc4f30975 0x13cc24f44cf89e6) (w 0xe0611d8380893f 0xe0a1bfc23b06fd 0xe341c043838476 0xdfe1c6837e8703)) (q (w 0xe1a1c1c38d0705 0x90c00844f38486 0x141e30f80108a0b 0x42285c6bb0021) (w 0x1b2c00845118d7e 0x150636380108a6f 0x422a2c5fd0021 0x1b0c008456b8d9e))) (q (q (w 0x16362d980108b0f 0xe622c8c4870f31 0xcac28145938ff2 0xa54473459f866a) (w 0x16ce29585148b47 0x10ca2fec3f91109 0x187e21882f7011a 0x1da235dc3f508f9)) (q (w 0x12ac27a46c7876a 0x239e2cb84088f33 0x1f2623187c90641 0x10e2451c3071145) (w 0x502184c4330612 0x1f5c269849101be 0x98412e82a70a06 0xaec1e983d906b2)))))))) (q (q (q (q (q (q (q (w 0x1e1c3d888650a62 0x185431d86470906 0x111446648f5852a 0x2f405d8504888b) (w 0x23e617288e091ef 0xbda47dc37b07a5 0x1e6411348fd8116 0x89c3a8846491ff)) (q (w 0x106420a8177075e 0x240608f83aa8ea3 0x11ea481c25d09fd 0x2ec0e949058886) (w 0x98c15f4907835a 0x16cc1ac426380a2 0x1f2605487c88b67 0x1e22484c0a90641))) (q (q (w 0x77c3e447898326 0x242e12e88b08f93 0x1562486c43b0845 0x215423145598a06) (w 0xee2487c7c70b12 0x244e25689118aae 0xc741e988650a45 0xbb414a825f06fa)) (q (w 0x245e21d846e922b 0x11ea48cc25f0731 0x964224891b86b6 0xb34327809b0c7a) (w 0x98427f491d8c9a 0x191c14a88f50e82 0x1e1c28d82cd0c2a 0x192c1c288ea91eb)))) (q (q (q (w 0x140c2a3838111ea 0x117c1b983b706ba 0x1efc3c3874f0f5a 0x194431d86470c82) (w 0xe5431f82cd0c9e 0x247e465864a876f 0x193432883b711c9 0x18fc321891d0536)) (q (w 0x1eb448d8372876f 0x239632682cd0f0e 0x239248ec2ab07bd 0xede31f83b70876) (w 0xfd4490c35b08f9 0x249616184149247 0x1eb41fa892306e6 0xe541dc49238f0e))) (q (q (w 0x13042188557070e 0xd6413982c505ca 0xbe4224891b06e6 0x117c1d7892304b2) (w 0x1e1c3a7852b0f5a 0x192c14a87bf0a3a 0x18fc31d86470c7a 0x232c1fe864f0c86)) (q (w 0xf4a491c64f0ca2 0xdec2b389278722 0xb2416284310a02 0xd641b982e505ce) (w 0x14ac2ca87ad10c6 0x191c14a851d0f0e 0x10ec1fe86530c76 0x1904491891f1253))))) (q (q (q (q (w 0x193c32986430c7e 0x23ee1f388fa923f 0x11f2491c3f508f1 0xeda495c3df0556) (w 0x127a1dbc653123e 0x24b6284891f80fa 0x974130835f06ba 0x1eb418e832106e6)) (q (w 0xb343df87870f8a 0x185431d86470c9a 0x24be32082ed0c7e 0x974130835f1259) (w 0x14ac18e832106b2 0xa543df851d0f8a 0xfbc12c864b05f2 0x18ec323863d07ea))) (q (q (w 0x18fc17689210c2a 0xa54457492d8c8a 0xd6415a83729263 0x1f1429587ad063a) (w 0x24ce3df851d0f0e 0x1904176892f125a 0x99a496c63f0c8a 0xaf43a082678036)) (q (w 0xfbc23e492f859a 0x24de166809a926b 0xdf420f83b908bd 0x159c49387bf0e9e) (w 0xbac26085010aae 0x14742ca82951262 0xee6429842285d7 0xf4a2abc92d0ca5)))) (q (q (q (w 0xfbc325829506fa 0xbb4499456787ce 0x19142ab83b6924f 0x6c24a43b78c86) (w 0x1d0415e892f05e6 0x96200dc2cd06b2 0xeda179c36306ca 0x15a21dbc645103a)) (q (w 0xa5446944958942 0x15a612b83488aaf 0x10541d7885308bd 0x1eb43a783730586) (w 0x214e32987870f7e 0xf4a44bc30b112d 0xa5428e859511c2 0xaec286826691c3))) (q (q (w 0xcfc1b584c1057a 0xb2416282ea925b 0x207449b42eb86e6 0x1dae1af876a925f) (w 0x191c1db826b125e 0x214a1dbc6150c76 0x2102429c65307de 0xbac325492f875e)) (q (w 0x1e1c3d6881d10a6 0x1934328863b0c8e 0x6d410142eb876e 0x24e60c3822c90a7) (w 0x159c32582951259 0xd7c31d864707de 0x159e198865306ba 0x16542b389210ca5)))))) (q (q (q (q (q (w 0x19443c3851d0a36 0xede1db864d05d6 0x142430a863b123d 0xc8418e826104ba) (w 0x1e1c264864105da 0xd741af863b0c8e 0x105a175c3b705d6 0xaea1dbc419050a)) (q (w 0x231a133c2bd04ce 0x742484567870a 0x151c1c183230742 0xdcc16285030fae) (w 0x1e1c3e288810f5a 0x24cc17382ef0f7e 0x24b6324891f84be 0xf3401f826b0ace))) (q (q (w 0x193c30a863b0c8e 0x190449982e505d6 0x5c160403f903a 0x13fc49dc2610646) (w 0xdcc49ec2c9058a 0x1e1c3e2851b0f5a 0xfc32582950f7e 0x190449986150c8e)) (q (w 0xe14324403f903a 0x94c13588d7123e 0x191c31e83cd1196 0x247e32786150c76) (w 0xb143eb893b0921 0x146c3d683730592 0xa543df87870f8a 0xb9c01f891f0c96)))) (q (q (q (w 0x191c320893305de 0x207417586150c76 0x247e3aa864a807f 0x3a2499c38507bd) (w 0x10fc22f493f86b6 0xc741a887409283 0xe0447a891e9287 0x140c2a3864f0c92)) (q (w 0xebc12f863b0c8e 0x97412585811282 0x1d3c28d894304b6 0x191c3df87870f8a) (w 0x23d61ae835f0c76 0x140c135892911d5 0xf4c1bd83810a8e 0xf9c1f7864b052a))) (q (q (w 0xd741af863b0c8e 0x1934324864f0ca6 0xfc40e864111ea 0x1efc3a7865105d6) (w 0xd6c23e851d0b2a 0xc72175c03f0ca6 0x97c3df87c506a6 0x207401f864105d6)) (q (w 0xbae2258432807f 0xaea40ec1070455 0x127a14fc2a3053e 0xd8224fc2bf002e) (w 0x10c21b0c5010a6a 0xa9c1f5450185ca 0xfae1d882a7880a 0x156a01fc03f0c85))))) (q (q (q (q (w 0xfbc23c45358942 0x23ae0ce82028ab7 0x9fe1d6827f0751 0x235a2cdc59b06e9) (w 0x23d61c289330556 0x1e8a48fc4cb0251 0x10ca494c2830512 0xc72499c44b034a)) (q (w 0xb9418e494584be 0x252613088b0928f 0x1e8c46b83c10711 0xfc32248d787de) (w 0x252e42a8760807f 0x1e1a4a6c4a10b09 0x7d411544a7894e 0x1dd63ba8408929f))) (q (q (w 0x4da4a8c1eb0451 0x254e1d483a7006a 0x25560eb81b103a9 0x7644abc32708dd) (w 0x256e0ec846c92b3 0x25761d3827d114d 0x257e1a3834504b1 0x1d124b0c1f5045d)) (q (w 0x11aa3a2c30b055e 0xa9c1d7896388a2 0xddc1bc82ff065e 0x11c217fc63b0c8e) (w 0x79c23641f583ea 0x114423d496588a2 0x25a61ee820492cf 0x25ae3df85790845)))) (q (q (q (w 0xc924b6c1a903ad 0x193413082cd093e 0x10ec04088cd1162 0xe541bf84230852) (w 0x151c28482ed0c2a 0x18ec32382910a06 0x25c60f3846e92df 0x24324b9c4511199)) (q (w 0xebc2a3846b06fe 0x250c12e82a70a06 0xd7c1ae82ff06da 0xe541e6863b0c8e) (w 0x25cc32682cd05da 0xcbc194896e854f 0x15e4153892706b2 0x15b428d84c90a62))) (q (q (w 0x12ac3c387bf0a72 0x193c321803f05da 0xa9e3298645079a 0x190217fc3f308f9) (w 0xd6c4b342a7854e 0x25be329803f121b 0x19344b9c3af0f45 0x7416182cd073e)) (q (w 0xa4428488b1093e 0xc94197832900fa 0xbb412f892706b2 0x146c30a863b0c8e) (w 0x22043c385310992 0x190432786430f7e 0x194c153864912de 0x9bc00d42a78c8a))))))) (q (q (q (q (q (q (w 0x2484498893705da 0xb343a0840507ce 0x18ec1ca83bf0c9a 0x191414a803f0c2a) (w 0x12ac2b683af0ca6 0x192c3c385310a36 0x6e3278643054e 0x1902137c3e71241)) (q (w 0x19241be839904be 0x193c3df88810036 0x6e1d782a70c96 0x6c01f89630ca5) (w 0xa9e07b80e88037 0x24dc202835b10d1 0x12ac326856d059a 0xc9c1d78467077e))) (q (q (w 0x21a601f86530036 0xb0c16687a30c99 0x25be161841a92c7 0xfc329886912c9) (w 0x25de1c5895c92eb 0x13c4bcc0a301e9 0xaf419080f712f7 0x14e428d84c906f2)) (q (w 0x24d24bec4ab0f0e 0x2ac458497f86b6 0xc84130825d1303 0x25f428d84c91286) (w 0xd744bf864d0f0e 0x258c32082ed124e 0x193c32186150c8e 0x21a4329801b064e)))) (q (q (q (w 0x21a44bb89750c6a 0x21a6322801b0c7a 0x1904493c2ed1289 0x21a432487870992) (w 0x6c3278643064e 0x7a60f489268037 0x193e3aa827d1195 0x25c2434c2c30831)) (q (w 0xa244654963888e 0x25de44f837692eb 0x11ba4bec86b0809 0x9ac496497f83da) (w 0x191c1e688cb0c9e 0x6c20e86150c76 0x10c2135c3270c8a 0x19241c3825f128e))) (q (q (w 0x146c26489428c8f 0xc9c322878704d6 0x25d4327864904be 0x1932327c6410036) (w 0x9ac327835b10ae 0x194c01f844312ea 0x9ae32186410036 0xc9c32283bf11c9)) (q (w 0x6c329803f0886 0x193442088e08c9f 0xdcc49b82e50586 0x110c19386451262) (w 0x14e400d8653007e 0x193c135864b0956 0x194c01f84431236 0x132432086470036))))) (q (q (q (q (w 0x110c193863d0f0e 0x9ac00d8653007e 0x15b44be426b8c86 0xebc32282cd0956) (w 0x6c135844308d6 0x24c2323c03f0ca6 0x18f432583870a02 0x11ac323864d077e)) (q (w 0x194c00d826b0886 0x19342ad8643007e 0x6c32984430c8e 0x194c221891b007e) (w 0x187a00dc03f0036 0x1f424e403f86f6 0xe1e05584fc84d7 0x962280c1b10401))) (q (q (w 0xd8c43b464787e2 0xefc09c464f84b2 0xdfc22084229083 0x232e08780e290ef) (w 0x2422470c45108f1 0x7b44a948e58666 0x49c419490988e2 0x24b644f84089237)) (q (w 0xc8418e801f04c9 0x996260850c803f 0x1da2260c25506d1 0x42c115450d85a6) (w 0x251e15588829287 0x9624bac0810921 0x225e1f78929112e 0xd222b4c2530ad1)))) (q (q (q (w 0x41c11649298512 0x24261df890892fb 0xde24c1c3ef11b1 0x13242bd49858662) (w 0x26261618764930f 0xde42328403044d 0x12ac3d6874f09ea 0x102a201c7870f7e)) (q (w 0x227e16d888d113e 0xc724c5c2ed0641 0x1fac192498d85da 0x119c23f498f86b2) (w 0x66a4c8c3f5082a 0x6c31f419b89be 0x137e228846e8037 0x119c12c82b308f1))) (q (q (w 0x18f6185863d0512 0x105423a81f108d9 0x123c31c89670c7a 0x122c32684870ca2) (w 0x1144239463d8ca6 0x7c4114447383e2 0x11cc470840f1327 0x194424786390c7a)) (q (w 0x194c245864d090e 0x2384208899288e7 0x1944247863908e6 0x194c245864d090e) (w 0x1d1423544118c8a 0x16cc2d1447388ee 0x112c23d45b3852a 0x264e22584788c7b)))))) (q (q (q (q (q (w 0x10524cac51b0ac5 0x6a4cbc2590566 0x6e423c401b8822 0xb6c496888c8823) (w 0x1d4e1d887529333 0x23224cdc3330c81 0x22c008499d870a 0x984419408b8062)) (q (w 0x26860f0866e933f 0x1fca4d1c149040d 0x51410247f385ba 0xc341828430934b) (w 0x26a602e8172934f 0x26ae1d1841302e5 0x5d24d6c30505ed 0x60c11649af82a2))) (q (q (w 0x26ce0c281729363 0x234a4dac30511f9 0x14a41ac49b7859e 0x253421f452986ea) (w 0xf841568298929b 0x9541a749b987ca 0x22dc039434d869a 0x11943b3839e869f)) (q (w 0x1fae3f583588ecf 0x101245bc583087d 0x146c16382bb0542 0x10163a3856d0aa6) (w 0x424ddc8710811 0x41c2ff49bd8112 0x270609881d4937f 0xeb2089c1830225)))) (q (q (q (w 0x3f42ef49c3826e 0x271e09f815e938b 0x272633f813f0e1d 0xf924e5c37b07b1) (w 0xa241d549cd8296 0x27460918510939f 0x11ec23c82b306d1 0x27560cb842693a7)) (q (w 0x57a4ebc837084d 0x65c0e149d98952 0x2776083860893b7 0x23ba4efc1b508f1) (w 0x16542a648ef82f6 0x8124f0c3a107b2 0xbc1d649e3808a 0x2ec3d4402f805a))) (q (q (w 0x2c05f49e5817a 0x21c41eb49e7800a 0x216609e885890e3 0x7540e880bd1379) (w 0x27ae21a871293d3 0x1ed245ec2c31179 0x191a4f6c0b1016a 0x110c30f46479036)) (q (w 0x110c2198067134e 0xf8415683e493df 0x27c64d3861e855b 0x16d24f9c25f057d) (w 0xb4420549f5859a 0x1d5c3ee865693ef 0x19e03384328eaf 0xb3415e47dd93e2))))) (q (q (q (q (w 0x138624584e093e3 0x97c47484a30a2d 0xf9c3ba87408947 0x122c1f283e1051e) (w 0x12742694775859a 0x60435144d38282 0x84c33049f98b8a 0x18c3dc49fb8cfa)) (q (w 0x106c15883f893fb 0xa5434b49ff882e 0x280e19380d49403 0x281603080630021) (w 0x1a624fec06113f9 0x17e2503c6950662 0x6c44444a098206 0x1f9a505c6570426))) (q (q (w 0x1f9e24082cf052a 0xe2a3c7c78f0ce5 0x27f41d681d7035a 0x84c10a86570c72) (w 0x9fc1344a0d8d22 0x28461c283ac941f 0x284e34e825f0d29 0x1a4a50ac3850751)) (q (w 0x286634a8a1784be 0x282e0f281ef1415 0xeb250dc9a50ce5 0x13c07a4a1d84b6) (w 0x13c3f387de943f 0x288618382f68fbf 0x1fa2511c47b086a 0xcc412f82cf01fe)))) (q (q (q (w 0x834240867b0cfe 0x83c4168654944b 0x282e0f28a0b041a 0x289e16782db0dc1) (w 0x120444689f506f1 0x1e3e3ca878e911b 0x1fa624082cf0fd1 0xe00184b901c1)) (q (w 0x75a25cc76d073d 0x1e3c09789f58362 0x28ae08385f69453 0x1e4433982130cad) (w 0x28b608385f48f23 0x4ea517c3ef082d 0x28c60b8816f00c6 0xaf2519c2950575))) (q (q (w 0x6dc0714a35852a 0x17c030858c946f 0x83c334458d80c6 0x83c3384a398d3e) (w 0x1d1c1d04a3b8d4e 0x83c3d54a3d8a72 0x1eae0aa806313fa 0x28fe32982170ce1)) (q (w 0x290632282170cc5 0x262a521c1070c25 0xdf433347598eb2 0x166e240859a948b) (w 0x291e416822b0ead 0x3d2524c29109fd 0x29360318a4b816a 0x8aa527c2b307ed))))))))) (q (q (q (q (q (q (q (q (w 0x294e2ea8a51905a 0x18c10780f5016a 0x292c2e84a55948e 0x2956523806314aa) (w 0x3d252bc809148d 0x295c2a24a598162 0x1842a24a5b94b2 0x21441e4a5d948e)) (q (w 0x17e252fc169040e 0x29740588a5f045e 0x291c5058a5b00be 0x29542fa820f0b96) (w 0x296e42180f494ab 0x294e2e8820f14a5 0x282c05880911079 0x17c0318a5514a6))) (q (q (w 0x8ac3d54a55948e 0x294c5058a4714aa 0x29760b4820494ab 0x1a4252fc09901c5) (w 0x1f2c008822b041e 0x296407a8a57016a 0x294e5298a0b14aa 0x262c3f5c2ed0fd5)) (q (w 0x69407386a306b6 0xccc14a82030366 0x295634a86970d26 0x19b41ad88b50b35) (w 0x80c0d981a501ce 0x3f432f8a530666 0x51451c8a55041e 0x28c05f803102ea)))) (q (q (q (w 0x291c3d580f50fc2 0x8b22cdca530182 0x29442cd47ab94ba 0x29560a289b88b37) (w 0x295e34e820f0ccd 0x29762fa820f0bf1 0xf922cdc59b14a2 0x83c34b4a61828a)) (q (w 0x83c2d74a638cc2 0x296c2cd4a658b56 0x299e21a86a294b7 0x1f7c1ad80e714b9) (w 0x298c07d89a51472 0x299410180850fc2 0x296c02f859b14a6 0x1eac523459b948e))) (q (q (w 0x11ea2cdc59b14b6 0x5ca3d5c479149e 0xb823efc02f0266 0xb861588285081a) (w 0x1036015803102e5 0x7540e88a47937a 0xbcc1578368949f 0xa241e34a538622)) (q (w 0xb8a52dc46d08de 0x1140a842e384ae 0xec42034a5d82e6 0xe22535c17b14d3) (w 0x137415d4a6d8856 0x5401c44dd863a 0x1b41bc82bf04ee 0x294c23e4015859e))))) (q (q (q (q (w 0xefc20b403988f2 0x294e0d2820284ef 0xf52537c2df04b1 0xce43e44a71827e) (w 0x1c5c243873e8f93 0x226644c871694e7 0x3f424781db11fd 0xdf43b7848294eb)) (q (w 0x29de50580d68edf 0x84c33183330cbd 0x8aa53cc2130ba2 0xce42f04a7b83c6) (w 0xccc38a4a7d8662 0x177253eca7d0bda 0x29f437b86eb0686 0x2a0653c889514ff))) (q (q (w 0x175434a83330d31 0x2a061068a811507 0xa141e3841302e1 0x2a0e1068a82950b) (w 0x1b520f5c1eb14fd 0x742543c5db0666 0xccc2f34a89836a 0xccc2e54a8b8e1e)) (q (w 0xccc3894a8d8c0a 0x2a343004a8f8bd6 0x2a460da81d2951b 0x29fc4798a9381de) (w 0x2a0453c832703d6 0x1140b741eb9506 0x282c4a1878e808b 0x11c450386a491e7)))) (q (q (q (w 0x7540978041051a 0x36253cc0b7064e 0xc9c0848a790366 0x1ee2540c0b703a6) (w 0x36c0428a79096e 0x74c0978a8114ee 0xc9c3c880b703aa 0x7dc47989431416)) (q (w 0x2160f58a0b041a 0x5ca0f5ca0b0455 0xc343234045808a 0x191e23889ff08da) (w 0xbb44c589870851 0x205e05d881691e7 0x80a4c3c0611021 0x59c1024a778346))) (q (q (w 0x97c45d4a798452 0xc9c2388a7e9503 0x29e64168a789507 0x1f2c54ac19d03a5) (w 0x2a5e0078691041e 0x2a6610181a30021 0x20b44048a79152e 0x8140a189bc94f3)) (q (w 0xd6c4dd4a978406 0xb3425589370ada 0x114e22982589377 0x3aa06ec09901b9) (w 0x115412c4a9b8132 0x37254ec47b08ab 0x1f2a54fc95f03e6 0xe2a550c0b1016a)))))) (q (q (q (q (q (w 0x904045438b8486 0x446088850e8117 0x2a824a3c23f128d 0x12145354aa1816e) (w 0x134e08b84d294d7 0x1dc2477c20f11dd 0x40c52f4771890a 0x24de24589369547)) (q (w 0x266246bc24d11ad 0xe3c36349998916 0x29d61078a748d8f 0x1d42289c48f0a25) (w 0x122448747518912 0x22fe24488be921f 0xf7c1f080490531 0x231624588c4954b))) (q (q (w 0x235a477c48d11dd 0x12141f548d784a6 0x26ee24589ba87d7 0x8b2553c12f12a9) (w 0x7ac3c84aa98302 0x11e433841eb83ee 0x26641f3822b0372 0x19ac0f585d101f6)) (q (w 0x5dc0c081830b56 0x85431a8791010a 0x1e44116821303ee 0x7ae109866303ee) (w 0xafa04bc09701c5 0x146028863584c2 0x9a24ccc3ef0cd5 0x11363aa8385089a)))) (q (q (q (w 0x7aa3aac37d0735 0x84c0fb8791145a 0xd41d2813a83d7 0x2aae167863e874b) (w 0x17ca556c7ad06e9 0x2abe11685f3820e 0x1722558c1e30451 0x17fa559c6e7059e)) (q (w 0x7aa55ac5a7059e 0x29740b74ab79562 0x2ae612983f894bb 0x2aee006800f0f71) (w 0x1dc14681090f3d 0xb3c2d7805f00ea 0x106c52e86930d32 0x2adc3c782c3041a))) (q (q (w 0x97c1cf407583ee 0x10641f786a6957b 0x83455b80750586 0x2afe05d88aa80eb) (w 0x5c409781470f71 0x27a2560c9fd02e6 0x2ec005800f13ea 0xe0a562c1eb1587)) (q (w 0x127c49383a10a92 0x14e43f287c70e8e 0x237e240837311be 0x215c51784691025) (w 0x237c1ad86a707de 0x286434c86930d2e 0x1a3c30d8075010a 0x4c434e811f079a))))) (q (q (q (q (w 0x1a540fb878f03d6 0xaa414c48df841a 0x2b1446f88aa958f 0x237e0f580bb00f6) (w 0x7dc3c7815102e1 0x2972562c8df0016 0xdf41d08ac9823e 0x145c44088df0d3e)) (q (w 0x97c03a804f057e 0x7dc3c78ac50d26 0x6b421c4acb841a 0xc741728acb0d46) (w 0x97c15f85170f8a 0x7ac042869d09e6 0x1a4c02788df00ea 0x9fa565c20d158a))) (q (q (w 0x75c13481ad0716 0x2b145658131141a 0x1c0fb878f041a 0x1a5446f81eb0176) (w 0x155c34b48df841a 0x120407a80f70d32 0x1a5a2abc20d010a 0xc8c29187b10b46)) (q (w 0x21412f85570146 0x1a74560869f00ea 0x7ac0b986950262 0x7dc3c788df13fa) (w 0x2adc1068693041a 0x1b9c12f872a80eb 0xf2655c83c891bf 0x283618e835106e5)))) (q (q (q (w 0x111c55bc13114b5 0x2ae648389fd02e6 0x6b605d81ad03ad 0x79c55c4ac193fa) (w 0x25440fb878f00ea 0x1a5a55cc20d03d6 0xafc28b87c5124e 0x4c434e869504be)) (q (w 0x2ec027808503ae 0x16bc16881eb13fa 0x7dc3c7869300be 0x2ae4351819f041a) (w 0x1e3c4fe80750d42 0x2b1610681eb03ee 0xe7c1d789650d4d 0x1a5c4c685230eda))) (q (q (w 0x4c434e8a190d2a 0x1a8c5628173023e 0x83404281f70f1e 0x7ac4a88ab903d6) (w 0x2ae655b81d492a3 0x1a741d88a170ff5 0x27f40b9811f0262 0x21405180bb0d2a)) (q (w 0x1a940fb878f03d6 0x254403a820d0d42 0xde42a5839e942f 0x1a7416683b104be) (w 0x3dc08f81310d32 0x120407a81730d2a 0x1a8435281eb010a 0x285c349895100ea))))))) (q (q (q (q (q (q (w 0x152e10681f70f1e 0x97c1cf854f057d 0x47c098869d0762 0x7dc3c781eb041a) (w 0x153c4fa8a4e8a9f 0x254435281eb0d2a 0x27f40078061009e 0x152c02f85af05a2)) (q (w 0x7dc3c78a170d26 0x152e03a820d0d42 0x153e1d4827f0795 0x7ac2a581e303a9) (w 0x27d4015849293eb 0x7ac4028173008a 0x754076823093eb 0xafc12f86ea81db))) (q (q (w 0x22342dd86d905a2 0x13c042822d01ee 0x163c3f287ad0a96 0x12041d884650b12) (w 0x8b22c7c1d9010a 0x163e2a5858f13ba 0x1f9429c878d0e29 0x171c168825f057e)) (q (w 0x17b437287290dee 0x13c4a880850b1e 0x3dc3f442bf9416 0x1c9412f822d0e22) (w 0xafc2e186e10de6 0x152c03a808500be 0x3b40b9804f13ea 0x3b60b9854b03d6)))) (q (q (q (w 0x152c11681070c19 0x8b42a542bf80ea 0xb342408a808b1f 0x1fa603080f48f1b) (w 0x1b62446c4810ecd 0x4344eec5bb05a2 0x169a4fac58f0a96 0x43408389f505b6)) (q (w 0x1d4306858f0a96 0x1d62c7854b020e 0xc7422f82fd0fad 0x13242c4849104f2) (w 0x101405280a7018e 0x1fec44685530e8e 0x178436c825f100e 0x189c35a870b0e1a))) (q (q (w 0x187a063c4810e96 0x97c30042799146 0xde429c8747100e 0x184430485ff0c0a) (w 0x12040838075057e 0x47c2a58951010a 0x3dc0f580ed0262 0x2abc2a540758b1e)) (q (w 0x52a03ac21500ea 0xf84076c3df0092 0xeee29a83ba857f 0x7aa202c10701d1) (w 0x854106863914f6 0x85410686390be6 0x67e0cf81ce8a6b 0x73e4f4812f0021))))) (q (q (q (q (w 0x28a22a5c1050bf1 0x163e0f581f7017a 0x16d22f9c20d0d25 0x17cc29a80750302) (w 0x27743fdc2db059a 0x22340c08698911b 0x1fec29a8075041a 0x2236548846c8ff7)) (q (w 0x7424a8c1a103a1 0x27d60d08447156e 0xab61f082ad07f5 0x5dc04284810ea5) (w 0x18223a9c7fb00ea 0x20743084a17903a 0x214240856e9453 0x15be3fd807502ee))) (q (q (w 0xeb2527c1e30d39 0x38c2fc4a0f941e 0x78c0f386a49503 0x2ae2557c1eb041a) (w 0xc8c05186a70886 0x145c17687c50d46 0x21412f85a309ba 0xff429a81eb041a)) (q (w 0x2aea28bc2950ff6 0x51c0ea89e9017a 0x27d41c44ac582ce 0x97c1fe81770eea) (w 0x1a5428b869f158a 0x7ac03a8535072a 0x1a5c2f98699041a 0x6841c54517841a)))) (q (q (q (w 0x7ac09885f3941e 0x27a405e83ed0a6a 0x4c440289c103a2 0x7ac10685170d3a) (w 0x2abc10686a50a6a 0x1bec4c586ea8a2f 0x22524fac7130eeb 0x145c0f5889581de)) (q (w 0x145c557822a958b 0x2b3608386109597 0x2b1628b8ac51596 0x145c1158acd0a2d) (w 0x6d455b4517955e 0x2b140ea81d30a2e 0xff429a81eb155e 0x102c1d886088a2f))) (q (q (w 0x12042c8853d0ae2 0x145c3fd807502ee 0x14f406386ea8a7b 0x145c22b87fb010a) (w 0x75408f822b0216 0x7ac0f1881d1382 0x286440340c78a6a 0xec4205856d0e8e)) (q (w 0x27040ea869d023e 0x5dc0f5820d0902 0x31c3fd853500ea 0x4c434e453d8a2e) (w 0x15bc0d883b103ae 0x834063853d03b2 0x31e28b853503d6 0x96c45d80f71501)))))) (q (q (q (q (q (w 0xec434e87ff0d32 0x7642b781b7075e 0x28c3fd80850902 0x31c34a85350a2e) (w 0x153a29ec20d03d6 0x7441fe81a10716 0xfb428b84570a7a 0x31c05d80bd0f72)) (q (w 0x14f6106853503d6 0x102c12f80d10ad9 0x14f434e83b10d26 0x1d40bb80850902) (w 0x1a5428b80a30ff6 0x1a8a068c20d018e 0xb9420f837b086e 0x1f1c3a383210736))) (q (q (w 0xec421d840b0ada 0x4c40e6869d0ea6 0x120434a80d1023e 0x1d40bb820d010a) (w 0x28c28b87fb0a6a 0x8aa068c1eb018e 0x72c068841f81de 0x31a29ec0c703d6)) (q (w 0x15bc0ec80d1083e 0x285c068456f8a2e 0xec40f5820d149e 0xe2a2b7c5170ade) (w 0x14141f681e312a2 0x34429e856f0a9e 0x115c06380bb017a 0x14d40f583fd0a2e)))) (q (q (q (w 0x3461c58a0e818f 0xfb40f185f303a1 0x27a228bc131000a 0x4c4402851703c6) (w 0x75c2c784928a2f 0x124e0f589e90362 0x104c45982690ffd 0xf9c43944138262)) (q (w 0xc8c291886507aa 0x1a84042825b04d2 0x14f61068695018e 0x15742b7c29507b1) (w 0xebc23285890d2e 0x214240853d0ffe 0xdec09e83ed0d3e 0x79c35281d9141e))) (q (q (w 0x75c20986930146 0x1403081750362 0x1a8409888050926 0x14d4063820d0a2e) (w 0x6840e881eb00ea 0x141f68a0f0716 0x4c440285170926 0x12a209c53503d6)) (q (w 0x6843dc81d102ce 0x7ac29a8075120e 0x20fc0cf4517841a 0xf940b381470022) (w 0x14d40f58abb00ea 0x104c28b8389041a 0x4a425684cc833f 0x10541618051099b))))) (q (q (q (q (w 0x5d409e83d507ce 0xe841cc811f075e 0x148c3d8876d10ca 0x84c04282150646) (w 0x6142d7869b0c36 0x1d429a80c70d42 0x1a741be869504be 0x1a62028c20d0826)) (q (w 0x8562ab8213859e 0x67c34f80510146 0x6142d785170d46 0x14d4349825f00ea) (w 0x104c34e80c70d42 0x16ba0cfc20d0d2a 0x31c3508185042a 0x85610680750a6a))) (q (q (w 0x95c2d182c30bf9 0xbac17b869704aa 0x148c35187b1086e 0x28c05d832300a2) (w 0x21434f84f3042a 0x104c34e869304be 0x79c0dc81b10d2a 0x31c35081eb033e)) (q (w 0x72c1f64051841a 0xdec51e4215907e 0x59c16783e50b22 0x3d40eb8699023e) (w 0x79c3528051042a 0x1a4c12f819f0362 0x6142d784130d3a 0x1d429a80c70d42)))) (q (q (q (w 0x8340f586951576 0x3dc4db869880a3 0x120407a86931432 0x1a840c285af010a) (w 0x83403a8535018e 0x1ec410982ba833f 0x1a4c12f83230a46 0x1a840c285af010a)) (q (w 0x1a5403a8535018e 0x1a74147819f0146 0x146028820d0826 0x1444fe816b1585) (w 0x83403a853503d6 0x24097849280a3 0x14d40f58051000a 0x78c40e860c80a3))) (q (q (w 0x14d4028818303d6 0x362028c0c700ea 0x1d604a808f060a 0x105a042c28d0085) (w 0xbb4211409587ba 0x67e0c28170818f 0x75202ec05d02e9 0xc454a41eb8066)) (q (w 0x85624088d4841b 0x104e227830b08dd 0xae016802b03a9 0xb6142828308e1) (w 0xe6c2cc80210999 0xa0e1e489fe8043 0x7121e4c13103a1 0x166c2e94415832e)))))))) (q (q (q (q (q (q (q (w 0x2f4449444f80a2 0x103c23644938176 0x14431b44cd88f2 0x133411445178036) (w 0x14d61df8952899b 0x14f6212857702bd 0x11b2266c4510999 0x15641de45578886)) (q (w 0x1b6414a86fa8abb 0x14410b86548aef 0x29c443681c28b1f 0x65c10b837d0246) (w 0x13360f884cc8be7 0xef415082fd0ab1 0xf64214842504e2 0x4fc2f9839b0742))) (q (q (w 0x139c432876d06fa 0x65c0e184e3106e 0x1292138c2170246 0x121c25343bd8246) (w 0x138e2438764894b 0xaf2273c05113b5 0x18122acc1610f66 0x276426145f3903a)) (q (w 0x18de086822c8bfb 0x1d1e44c84510fe9 0x1d4e02888530cfd 0x1d4e3a987470f0d) (w 0x1d4a3d9c4510e2d 0x6e40da81d3083e 0x1d4e2258716883f 0x1d4c05b8a7f13e9)))) (q (q (q (w 0x6e40da81d30146 0x107e20f84c90f66 0x1efc2bc8821084d 0x1fee0dc85f28f67) (w 0x1eca403c4c913e9 0x1d4c38986eb05da 0x29043fd87470df6 0x6d421d841f0cc6)) (q (w 0x1d4e17689d4883f 0x13ac230839709cd 0x14425584c30b12 0x1ece21d8956872f) (w 0x5f643d817d0d41 0x23fa3fdc18b00ed 0x904463482183ba 0x166c33c486d8486))) (q (q (w 0x205c0e7487b80a2 0x17c0cf48d5930e 0x1436286840a92a3 0x142416983eb06ed) (w 0x1194250833b067e 0x1efc2b887ad0e9e 0x25324abc4830f0e 0x253623284610676)) (q (w 0x153a467c33f119d 0x6409649b78262 0x802096c15f02c2 0x132c09649d58286) (w 0xc0c3ae49d98936 0xcec26588ad025a 0x130c284849b0952 0x82096c13f0942))))) (q (q (q (q (w 0x67410040218762 0x1df6169877c8ebb 0x7424d84cb0255 0x285e0a3817093b7) (w 0x16244a64a19808e 0x204602c8810929b 0x283a51ec86507a9 0xefc2364a4f805e)) (q (w 0x20961d788249503 0xbda557c17f13ed 0x3aa55bc4390612 0x7c423740eb836e) (w 0x47c1f64abb888e 0x257c22282589587 0x111645c82dd05be 0x89a562c1b10fc5))) (q (q (w 0xa1c20d47af8f5e 0xbf42204acb851a 0x2b361af837685fb 0x1443ce89db0829) (w 0x13c0b849db832e 0x1f341cb89da959f 0x1a5431186ed0dee 0x20dc21284c309d6)) (q (w 0x1bd40cb80510a3a 0x257c23843978cbe 0x2b4624786ea93b7 0x2b32569c0ff0dd5) (w 0x12842848acd858a 0x1d843d6833f0676 0x241437b87cd0f0e 0x14431186ed0d5a)))) (q (q (q (w 0x1ba433d869515a2 0x1b5423d843b0dd6 0x11441cb4ad58df2 0x55423d843b15aa) (w 0x1a5433d8ad10df2 0x177407e86ea872f 0x1a541cb80f71536 0xb3c3d743978c02)) (q (w 0x10423d7c48f15a6 0xf420480dd07ce 0x12ac1938a7f0ada 0x6143798937059a) (w 0x5dc3d785b7020a 0xf5a06ec6eb091e 0x1394432879d03fe 0x47c14a87bf0906))) (q (q (w 0xf9c1f78a5d0de2 0x2b4633d8051076e 0x2b5602f803d00e1 0x12940818ad30b6e) (w 0x1bcc49b82cd14fe 0x1abc17980dd15a2 0x123c33d835b00a2 0x1f3430086f70dd6)) (q (w 0xe5c34a86f90cbe 0x1eba06ec6e90daa 0x6142db845112b6 0x239a3d7c177078a) (w 0x114423c88e787ce 0x1bcc16686f302ee 0xd6c35782f30f5e 0x1ebe0288601091e)))))) (q (q (q (q (q (w 0x206c1db847508d5 0x1442534475878a 0x17724adc2cd091e 0x2b4c07e85b715aa) (w 0x11d4379895b01ee 0x18041ad86af05e6 0x1b5437580dd0f5e 0x1be433d8695072e)) (q (w 0xe5e202860081bb 0x4442ee80fb0949 0xd6c2db82db00a2 0x60437583970c02) (w 0x19ec37b81830de6 0x6e423d439781ba 0x374437822c880b 0x1be44b38397872e))) (q (q (w 0x21ae43584088f5f 0x8ac43580f712ed 0x16dc16d845103e2 0x1bcc24581770302) (w 0xb6c253486b899a 0x8b431b80f70b6e 0x144375848b10d6 0x1ebc1ad84cd0de6)) (q (w 0x19ec37c80dd072e 0xb6e19f837281bb 0x7221cbc1f10455 0x9da3d7c16312f6) (w 0xedc01c486b87ce 0x10a24adc41910df 0x16141bf842505fa 0xbf624d84a1098a)))) (q (q (q (w 0x6524bbc38513dd 0x71c0fc8165002e 0x188c37686ad0f3a 0x1ab40ca4ad180a2) (w 0x13f20cac6230dda 0x484263819504d6 0x130c25484eb15a2 0x1bdc3e6848f00a2)) (q (w 0x37432086eb0d2a 0x1bb4311867b0cbe 0x29d42ee41958d5a 0x1bcc235817b12be) (w 0x13cc1cd83ef075e 0xd8c1b2861f06f6 0x1abc22188d9120a 0x9ae09183950dd6))) (q (q (w 0x139c10f81fd02bd 0x13ac440826b0dea 0x48c26187bf0952 0x1804375848f00a2) (w 0x3f4556856284d7 0x257c37885dd14e2 0x11ac1bd8385064e 0xbcc1b283c30c3e)) (q (w 0x24141f3835b06c6 0x123c357844311b2 0xbf23e6c6ef0dd6 0x1440e1821f138e) (w 0x37c37442fd832e 0xbf409084c7093a 0x130c41b84a909d6 0x9ac3e686f50a3a))))) (q (q (q (q (w 0x14431186ed0d5a 0x115c30086eb091e 0x197c33d8695032a 0x37637c80dd0c82) (w 0x20720cac8b310e5 0x13bc105426b83b2 0x188c376820b823a 0x37606e82fd8436)) (q (w 0x283a277c3ef0831 0xb7453747cd870a 0x7440228a46938f 0x3d2523c1311382) (w 0x2ab605b8a6f80be 0x177453f8989117d 0x12ac2c484f50dee 0x7944c4c6eb091e))) (q (q (w 0x2b4606e867b00a2 0x10d40e9830711f9 0x13ca47ec1a10896 0x2b4e0d082eb0792) (w 0x214256ac37d0851 0xfb40a381310712 0x2afc49a81cf11fa 0x5dc4b74ad78d5e)) (q (w 0x116c22c82270eca 0xdf41cd8425075e 0x27040c9811f0dde 0x220405b81d303aa) (w 0x1efc4c484f5106e 0x2b4c37a84ab0a3a 0x19ec0288ad70de2 0x1bdc06e86eb091e)))) (q (q (q (w 0x1bcc37c869515a2 0x116e0f380dc88b3 0xf144b7c2f30c01 0x3743578965126a) (w 0x21be43784ee95a3 0xc9c456835b08fd 0x2594228840f08de 0x374379848f00a2)) (q (w 0x2b241cd447f8cf6 0x1bd41be87bf1102 0x1444b28777075e 0x291c37784f30cf6) (w 0x11fc37886af01ba 0x1bcc22d848f15a2 0x1be434a86eb08b2 0x7640bb88fe8737))) (q (q (w 0x1bac247867b00a2 0x11fe247894c88b3 0xd742b6833f07d5 0x1bbc25284ab09c6) (w 0xcfe37b86ed0d5a 0x16dc0bf84ab0f35 0xcfc098817300be 0x14436a86e9059a)) (q (w 0x374375848f0cf6 0xcfe37b8459079a 0x29721f5c3b112ad 0x824a6c0dd0262) (w 0x1efc23f888106fa 0x1bb437783b10956 0x3740df80510c46 0x8633d86f7091e))))))) (q (q (q (q (q (q (w 0x1bc401084591299 0x1bac34a81d9067e 0x29a219fc6410736 0x12ac2b6879b0efa) (w 0x1bb422cc48f00a2 0x11fe1e6867b0c46 0x87c247805107d5 0xf3431186ed0d5a)) (q (w 0x1bbc23f86ef0dee 0x1b521f5c6f70cf6 0x144255879b059a 0x291c0bb86eb091e) (w 0x1bac33d86af07d6 0xfae37b80dd0c82 0x1dc223fc35b1159 0x143423c833b0876))) (q (q (w 0x1e6c53482d707ce 0x123c255856d0762 0x1ab43778021043e 0x1bac02886230dda) (w 0xfda010c67b0dee 0x180423d847906ca 0x7444db838b0856 0x8406e813107fa)) (q (w 0x1a5419f83eb0de2 0x86320839b0df2 0x155c482828905e5 0x114452d433f8fb2) (w 0xda21f5c45b07fa 0xfcc209836985e6 0x11441e1847908f6 0x1abc22d83eb12ca)))) (q (q (q (w 0xd6c25343eb81ba 0x116e22887aa8857 0xe6c1fe802107d6 0x1e12010c6f90c82) (w 0x3b4428439b8f32 0x5544c980ed8712 0xfae01086f907de 0xe14286c1a105d5)) (q (w 0x1df6357896e8ee3 0x6243be82df10e5 0x1abc49a886f07de 0x1be41f7802102aa) (w 0x1f6645980388efb 0x1bba1f5c77d07d5 0x19ec31186ed08b2 0x5ec1e686f70dd6))) (q (q (w 0x8434a83eb0de6 0x1df63b880dc88b3 0xcec4b582fb06e9 0x1524284837f087a) (w 0x1e6c25082d305ae 0x1df437a84ab0a72 0x1bcc0bd8459072a 0x1bb435683cd07d6)) (q (w 0x123c33d80510c46 0x8437c86950dd6 0xc0421f42fb8dee 0x372180c46108ca) (w 0x12541c8433b8a1a 0xa8653883d90542 0xff419d86f506fa 0x1bbc09f86230dda))))) (q (q (q (q (w 0x19ec028851d0b2a 0x4b219dc6eb091e 0x4b63cd82d305ae 0x162419d86f302f6) (w 0x1bb435684f30956 0x3740df80510c46 0x19ec37b86eb091e 0x12a44ec433b8de2)) (q (w 0x14431186ed0986 0x1bac24780dd037e 0xe461ca867b027e 0xfae1e082df0835) (w 0x43c35782f31535 0x16dc1f589890c02 0x1441c8817702f2 0x43e19d867b0de2))) (q (q (w 0x14425585890259 0x43c379817b091e 0x1ab437b82fb0de2 0x6fc33d86230dda) (w 0x1be4375869501ba 0x260c076410f8042 0xcfa076c15507de 0xa82096c6af03ce)) (q (w 0x1bd41be851d0b2a 0x188c3768601025a 0x4fc1fe80dd00a2 0x1bbc07686f10cf6) (w 0xefc4b240ed891e 0x3b606e86eb01da 0x1424456835d0dd1 0xb4c23884a1064e)))) (q (q (q (w 0x101c4628409075e 0x12ac2b682bf07ce 0x79c300833f0712 0x1abc31186ed0d5a) (w 0x1bac247867b00a2 0x5ec0aa86ef01ba 0x193a096c0ed0de6 0x23841f989650786)) (q (w 0x4b406e86af0c02 0x8434a86f9021e 0x4b4076845a825b 0x1be434a8021021e) (w 0xb7c22588d68043 0xfbc23c847d05e6 0x26450140ed8d5e 0xd6c1798937007a))) (q (q (w 0x1b5402886af08fa 0x239c33d80ed0de6 0x3b437982cd00a2 0x1bcc0bd867b0daa) (w 0x190405b848f01da 0x1e4a076c0dd155a 0x88c087c051143e 0x123c02884830f82)) (q (w 0x3f42ee80b701ee 0x190433d86eb01ba 0x43e254810e825b 0x2ab4076812d0de1) (w 0x3f42ee80ff0b6e 0x1bac06e80f70c02 0xf0c1a3847081db 0xbcc4b3412d83da)))))) (q (q (q (w 0xbee2ca83d88543 0xe461be833b8a3a 0x1be434a80ed0041 0x3b602884aa8043) (w 0x105a1fec29510cd 0x7742fa44598c8e 0x15260818612892b 0x191e11a82390649)) (q (w 0x47c0ad81730035 0x212a327c177009e 0x51402e477d84be 0x10b421787dc80bb) (w 0xcbc16488ba885f 0x1ecc21347c184ba 0x76426485790642 0x1ece27e87870f7e))) (q (w 0x212e3088ab51309 0x170a146c28d0081 0x170e51385b5059a 0x11b418582890695) (w 0x26842e8428988de 0x867908a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,297269463525507078),(10,3925385817382702776461946627167761744936443918),(13,11677450286),(15,846849518089030855946956030024),(16,12886425686),(17,127242025229758921382625287),(21,101167351849095),(22,136903225057464),(23,127008760782983),(28,1139540462124204226),(31,134156727779427),(34,96768768655499),(35,129207784038539),(40,516155),(46,8670811983992216232071),(51,1121530463943147736),(58,64382089098022985047105672),(66,128103306305670),(69,116009685147786),(74,8892389116999019921579),(75,10738704531),(77,4722803382616941264958),(99,13651113095330339184727),(102,84122707042446),(104,1089999768187617414),(110,12483739734),(117,120958695506077),(118,27717009467),(135,130872123606985967155937327),(136,12953297049),(137,72844311567401956903420048),(142,26911473698),(148,1324087980348203014),(149,1324114368627269638),(150,1121523314298642585),(160,163831125229611),(190,8855301942176215605295),(202,1085497268072161446),(205,1751962931102638098),(207,1085463728873414798),(214,133602945056915),(215,8965991420966902775942),(231,7158165463547801387146),(244,316947410474810426097557692478),(245,896317493198766215),(250,1121523865061171353),(260,6711361570),(261,6711410722),(262,842274297670328455),(265,864735663978184721),(266,106389936675052950703570969),(268,14905257476571978448942),(293,14794739153262386675778),(305,12322888955985366491143),(306,12064621030353373036610),(307,827042477460455760500823244872),(308,13423403142),(309,12953296953),(311,16979435613),(312,163354646046384696539016463816118745096239),(315,1121528814205984944),(316,134156727894237),(319,127008761258150),(321,76171477306280015973630128),(324,1121530462466408600),(326,128102769434758),(332,13691871370),(335,1504253408134668358),(336,1139547608345755805),(339,14765236257),(342,1135039063265132714),(351,1062978719843827886),(365,106390195037559124419805257),(368,15906709713),(369,117112015749264),(373,139104530219186),(377,1139532215182966941),(378,16242082003),(379,14228807826),(381,1878059875062857770),(382,1581142),(383,139103993299149),(384,113652751997893262736949304),(388,133605831123122),(413,4722848421910810181674),(415,9335174031207931773085),(422,16644776088),(423,7674741838960152158350),(432,30226576990133590396829762),(436,9335047913376606388418),(447,194620672491619),(448,194621209362531),(449,194621209395299),(451,38688836240390925966524435),(452,16242229475),(453,16242262243),(456,38689869460746876731506730),(459,16711688352),(461,38689795484596856347287584),(466,128106460790951),(475,132506990485680),(476,13651730155000883331154),(477,4427691511732970782754),(478,257522660594037598166517669910),(484,1040432681274720431),(493,4722762847470307754006),(501,1085494517279621265),(502,129204361674891),(510,109411771653779054783848495),(513,2596448044912654345107853088849952),(514,16980345017),(518,96768768532615),(520,16980476089),(521,1139547609755197624),(522,93695994050526330485137430),(527,16443097184),(533,8154037394663608401952),(535,136905506840755),(543,204517015437396),(544,204517216788564),(546,616567590700032047328494035089),(550,1094503917638443208),(551,819743103312715800),(553,1121531011081502914),(554,1139545409590984898),(556,76171514199765411928932528),(557,139104932987114),(569,76473745668182069678317762),(570,9335174030110232223920),(575,8154037394664145272864),(577,28455206974),(584,1751936541212688390),(585,824242304827080728),(586,819740902209101881),(587,38689426653311919024750614),(588,1058448728514674830),(589,26039058466),(590,1823994135250616326),(591,8296332496021207130562548075782162),(592,27448344610),(593,279805884750272098667825020966),(594,4464548965584470523936),(595,4722803382616404246560),(596,3547439),(597,27717009470),(598,26374602786),(599,3318025),(601,3514641),(602,3350807),(603,84122707042443),(604,1914087023149891622),(605,3350811),(606,3318049),(607,26643038242),(608,121509726724252),(609,28992077886),(610,3187043),(611,27112800290),(612,3514711),(613,3186983),(614,139104932995265),(615,3350823),(616,3186987),(617,2435231451799701569542),(620,20335034430),(622,26599578134329822517215302),(623,139104932790456),(624,13577312604388730871887),(625,4464548963385447268384),(626,3449143),(627,11437499272096421175334),(629,3547447),(630,91277699689437103546294314),(631,1139543212648169648),(632,3187015),(633,15705358563),(637,3547457),(638,4722645736836559159318),(639,247615514129579597174357114886),(640,12550873258),(641,14942313105852063088706),(642,124804368777350),(643,80273610948643),(644,15052993570294320398402),(645,80273610948709),(646,139104530219191),(647,12953321625),(648,1035908187906162790),(649,3579082729848245305369),(651,12483674158),(652,1010189298781407367250928271426),(653,3514703),(654,27918336062),(656,136905506832567),(658,15975159621249294188566),(660,316941969902793790644325793824),(661,3416411),(664,3514715),(666,9187564043226314096814),(667,1089951383434608754),(670,2353044269853599608671035514503206),(671,111225898279994891749154864),(672,1080944184179867760),(674,85771705991302),(676,16912752793),(677,105563921981504),(679,1117024664487215270),(680,1035929081647349934),(683,1139547611231748280),(684,198094285300995605387404460046),(685,139104597450987),(686,297139463225707137219013705794),(687,2973999),(688,32342381650910976496189482),(691,133606435250386),(692,16644776141),(693,1116972981198831736),(695,13355924648408021327914),(696,3481969),(697,35365286531782856464203842),(699,7181434955),(700,3449203),(707,1053922586415644778),(709,299615645461932312132019552281),(710,96217066496016),(711,102266795712559),(712,1585355587641417808),(713,1544791853705740358),(714,3416427),(715,24764219454),(716,13208413754460270772294),(717,102816552321087),(718,950360688727310483),(719,122408203798455938494070850),(720,8523413676186859257991),(721,100949254004974105169363023),(729,264950301641537240492568870991),(737,131951059804241),(761,12953518176),(766,4722645732437975711782),(783,134156727894228),(794,12322816898391328538631),(795,12953452689),(798,16980533468),(803,188022327369750),(807,34088149114895),(861,139104395952333),(867,36573880323514957749043234),(928,12322934001327489499206),(929,12323542065895017365574),(930,121510599205058),(931,16443244673),(932,2941231),(933,1117019159009239136),(934,2810177),(935,3449209),(936,4888645085047202400040100240490528),(937,111829918476942290041921591),(938,13208386729564038815782),(939,105565331505215),(940,2596433184796295188168745448374294),(941,316949224343182215555062366240),(942,12550856874),(943,129758144512075),(944,4722911482202137542712),(945,23690477630),(946,4722803380417380991008),(947,316949223900487379383126261798),(948,3689727158896883679266),(949,30226724577600826977566754),(950,3481959),(951,38689869460746876463071270),(952,1139544312159985847),(953,129205167079599),(954,1540294300922478614),(955,136905506963639),(956,4722875446807511941168),(957,1531947),(958,108202661326189092844003375),(959,11142675627738969530382),(960,9335147005764091469994),(961,133603213631658),(962,792320314938127972791786790944),(963,28723642430),(964,101167351095319),(965,108205613165563492789141574),(966,2292167330180429690711001501270038),(967,105565599940671),(968,105565600006207),(969,91277847263391892245962766),(970,102266258858047),(971,10805780566),(972,21542993982),(973,8356652372349728709480075435048992),(974,11437526296992653131814),(975,109962371203209),(976,3023207),(977,1139543212648366288),(978,1139547611231568050),(979,1139543212648317130),(980,80273610948694),(981,139104597442794),(982,3514721),(983,6288294741275066629685464460025894),(984,3481935),(985,5050636938719150409631911977041942),(986,80273610948698),(987,138548264124550),(988,864771402066083904),(989,80273610948704),(990,837749804301860922),(991,28186771518),(992,38689205287875036433350678),(993,12654745688531666354198),(994,3449175),(995,3383639),(996,38690090862199362336251929),(997,819735405792378934),(998,1094503917570801798),(999,1040432131183337622),(1000,136351656386614),(1001,2892119),(1002,1116998272918749241),(1003,14315123807345938333762),(1004,9335115477816712904870),(1005,13873068506513700331576),(1006,136905574211810),(1007,1040455770549117063),(1008,105565330866239),(1009,132504104665263),(1010,3383631),(1011,2170458015767001613512579800506382),(1012,96218006077579),(1013,12654984399105542512714),(1014,1135044010932306022),(1015,16644055153),(1016,1139547611231748312),(1017,1139543210634641553),(1018,16644571265),(1019,136351656714294),(1020,2941271),(1021,72543223887199210361200782),(1022,129758143471691),(1023,1044962120432017583),(1024,1040432130981970062),(1025,1089997560506671187),(1026,15503745190),(1027,1932177287492075542),(1028,12550791307),(1029,783706608773414958),(1030,80273610948686),(1031,136354877939814),(1032,842269899086766219),(1033,1117025214578606256),(1034,16644964481),(1035,102816686727315),(1036,842274297670213779),(1037,132505715417264),(1038,12953518237),(1039,138554573168849),(1040,38690090632502035633012768),(1041,792320313167227027617648738321),(1042,132502963200105),(1043,12550856851),(1044,12549775403),(1045,15200693644016407478328),(1046,1532089),(1047,1531955),(1048,136905573728361),(1049,450396248902615046),(1050,113643749955256794804297784),(1051,3416435),(1052,1612380482732572742),(1053,34760417784597621097512998),(1054,55616491349509745386061958),(1055,106664910053514),(1056,9187564044322335940742),(1057,12550594707),(1058,1116976274834137143),(1059,9150422825756194070571),(1060,15200693630821462638672),(1061,871584746813756560256791142432),(1062,765675165014482995),(1063,1116981224716836919),(1064,1139543212648317098),(1065,2007227),(1066,16980344949),(1067,1139544862318485724),(1068,11142603614676092059695),(1069,10805780576),(1070,1116999922856960055),(1071,13651108582383788974135),(1072,16980345011),(1073,16979501149),(1074,3481963),(1075,1116992773347090489),(1076,132506990280785),(1077,1121528813869989997),(1078,1990851),(1079,9335137998565373657264),(1080,13356582241024900415530),(1081,1085497268072218825),(1082,13873000952519625211960),(1083,7545972555181855351556413193879634),(1084,1080959577744744497),(1085,100066296184895),(1086,11437733460926311882774),(1087,9150449786876590481433),(1088,3449191),(1089,995414828352340162),(1090,9150670557827942711496),(1091,16712007896),(1092,105565062168634),(1093,113643749955257344492765209),(1094,1121523862913605782),(1095,1914089222441615402),(1096,8486326530506415587462),(1097,684627416971264024),(1098,136902151168151),(1099,9335137998014409965762),(1100,16913006721),(1101,14564253830),(1102,450396249506594822),(1103,316946806048821128525536034833),(1104,16308986039),(1105,133605831188693),(1106,15772115083),(1107,1044962122311205058),(1108,1094498968359362743),(1109,101167351906451),(1110,4722803382616941117472),(1111,4722780864068645896254),(1112,2028466290842674116885172300431366),(1114,100063276326966),(1115,222109201481812),(1116,1121528813870252208),(1118,132502963167313),(1119,62480206769714182103696266515259326489),(1120,32342381650910976496230442),(1121,16443203754),(1123,16309305554),(1124,9150666051479267770566),(1125,86321931649169),(1126,1121530463808970968),(1127,106390195037559123547332640),(1128,1589814654229102662),(1129,316941969755170293510409076768),(1130,7158178974896976429231),(1131,9335142504913780211913),(1132,139104933011692),(1133,1139547611231781084),(1134,132506990280809),(1135,138553900851271),(1136,16980582636),(1137,1085497266327126161),(1138,12618009843415447429145),(1140,100949475365906288218857546),(1141,1532087),(1142,1121528814205984976),(1143,96718234826095207838384153),(1144,101167352135815),(1145,34760233285634986286137366),(1146,8966180598543021744322),(1147,124806851911818),(1148,134156726853715),(1149,1630433372470599754),(1150,1139544311220076727),(1151,4722659250934043246624),(1152,127558852591655),(1153,2028466291749516073565333873770502),(1154,139104933011676),(1155,133603012305043),(1156,75264524642109967362801817),(1157,16617195862012337906097615151594356742),(1158,16980582493),(1159,103674724075314193145274424),(1160,1765472633627656264),(1161,4132543606553617956898),(1162,284758853980834210783664201807),(1163,136903694680181),(1164,13208337187768711700559),(1165,31133529501159257752748050),(1166,1062978719844114637),(1167,1751929944948400134),(1168,16980475997),(1169,139104597450957),(1170,132506990739537),(1171,103367400792108542938767439),(1172,136355079987412),(1173,1139540463869247693),(1174,13023977838920902246448),(1175,132505110683753),(1176,38689574245281106435366974),(1177,139104530219195),(1178,139104396075228),(1179,4169401060405654708286),(1180,132504104468625),(1181,103375480398456633684475911),(1182,3813882062808260497364484244505153800273215522),(1183,10738704477),(1184,931043344366741608341088960596),(1185,12953518233),(1186,12618036865563303231567),(1187,121510599155912),(1188,16617195862012337906097615703833329682),(1189,76472675234545006165868600),(1191,136902150979737),(1192,132502896590993),(1193,1044962122311057582),(1194,12282282134),(1196,136905572950073),(1197,1139543212715163824),(1198,1044962122311344322),(1199,1121515617918664857),(1200,1121502421899804825),(1201,136905506881719),(1202,139104932921527),(1203,16980582620),(1204,130307900334267),(1205,4722888963654916128830),(1206,842273746773524627),(1208,136905573990583),(1209,1139543212648169577),(1210,1751936542353670150),(1211,1139547611231772903),(1212,10738581527),(1213,10737606671),(1214,12953452701),(1215,1121530462130856089),(1216,136128068501605072126751667837006543773702),(1219,102816149790859),(1221,12618090910408166268950),(1222,12618090910408166268998),(1223,27808651550416138681237526),(1224,76473745654662473696542925),(1225,16980533484),(1226,2974031),(1227,72846340916443688849703106),(1228,9335119983613550919734),(1229,783679667449479193),(1230,74962367014719950362837190),(1231,30226355579657962484154386),(1233,129205167079563),(1234,15772115119),(1235,133605831155925),(1236,792729752825897095),(1237,72846377854976078946623630),(1238,14564352146),(1239,8633913992245169733770),(1240,132504104591520),(1241,1085463728604979342),(1242,14564352151),(1244,129207784259722),(1245,76468727491683501327499312),(1246,873796744135131270),(1247,12953329742),(1248,1040432681274695830),(1249,8523413684433464967302),(1250,684600475714592801),(1251,1085484072456175761),(1252,1053944573828915243),(1253,1630427866859126826),(1254,8670987639222433071242),(1255,1040450824424702118),(1256,69518621698681120282239015),(1257,139104597213340),(1258,102816284008587),(1259,1878064824006098994),(1261,9187523495984113320089),(1262,79172421288017),(1263,16980476083),(1264,32342566145363964701524006),(1265,12550529163),(1266,100615448510550),(1267,100065759912075),(1268,873799495061913738),(1269,1098993769745629280),(1270,84122774093914),(1271,139104933011682),(1272,12322934001327489499150),(1273,12322888959833724805134),(1274,1540364119910842390),(1275,111225898279992691517685777),(1276,8929021365024385925136),(1277,102266795933759),(1278,864787345521631296),(1279,1135039612953886896),(1280,864749957629435968),(1282,106664373141647),(1283,105561237168192),(1284,105563922047040),(1285,12416393279),(1286,58492968715562717144939291760409534534),(1287,127008760971398),(1288,1094503917571063974),(1289,1035933472713662528),(1290,1094503917638443174),(1291,1058442681200525451),(1292,1058470169058599051),(1293,1058451477292908602),(1294,127008760971335),(1295,10738647055),(1296,14832787602),(1297,1139544862452236434),(1298,460550268420589904088094875662),(1299,131947905556497),(1300,136352395362424),(1301,106115355648058),(1302,106115087212598),(1303,1139543212648366256),(1304,1035927981665935530),(1305,12322906976431257542726),(1306,12322906976431257542670),(1307,12416450717),(1308,1053947878135644223),(1309,138551351492671),(1310,1914089222441812010),(1311,138550680338495),(1312,100067235856447),(1313,16913014945),(1314,8486321992267675230262),(1315,8523269561548874842287),(1316,2028466291749516073564784185065478),(1317,87971199041671),(1318,96218006102151),(1319,127008760971407),(1320,12953542816),(1321,1990843),(1322,1058470169796796554),(1323,1035933479626129471),(1324,87971199082638),(1325,1121530463741853880),(1326,1053944579198673062),(1327,10738704537),(1328,1058470170803527855),(1329,105565330817087),(1330,864791193677455376),(1331,9002956969457071571008),(1332,111225898316026438285582384),(1333,111225640025577860217970735),(1334,134705611301043),(1335,96218006077585),(1337,16913465473),(1338,436884901674221593),(1339,1532051),(1340,6899870505321450487871),(1341,12953510048),(1342,136349643120727),(1343,16644243545),(1344,1121530463808970936),(1345,127555698098265),(1346,8597218681173656813710),(1347,83569393999950),(1348,134702523932838),(1349,1053925882802675799),(1350,10470228057),(1351,1089954680358510679),(1352,134702523932822),(1353,134702523932833),(1354,102816686727318),(1355,873801143792361606),(1356,106665178382470),(1357,120957017759897),(1358,1139531665695637698),(1359,75263159416379038799962248),(1360,84122774093878),(1361,1286297),(1362,129758144512204),(1363,100617059221639),(1364,106114617442449),(1365,783679666912608273),(1366,824254949814902929),(1367,111225898279992691517825041),(1368,12953510064),(1369,138548129570897),(1370,85771571437649),(1371,133605830836370),(1372,75264635363083714307678358),(1373,136905506881729),(1374,13208337187767973437478),(1375,12349530259),(1376,73449327915567977048694848),(1377,129204361453607),(1378,132504104624303),(1379,14027415690),(1381,132504641470601),(1382,106390194929469433955590176),(1383,96768768688143),(1386,13651108587333000773682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2075367,get4 s2075367 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2075367 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2116422887f0ba9 0x173a43fc2cf0b71 0x11ba459c5d50422 0x17e245dc45103e6) (w 0x218c1ba48c5891e 0x13e43a787ad08c6 0xfbc39844f789ee 0x7940e948e78e6e)) (q (w 0x255e12f876e929b 0xfcc4af496f8246 0x26164af88ba9307 0x116c0a783f5001a) (w 0x1024306414f840a 0xfbc2e1817d0b2e 0x5f600d83e7029e 0x23822cbc5c3094d))) (q (q (w 0x424081854902fa 0x89c0e0816282fb 0x1ecc26184fb0952 0x64c0d2871305da) (w 0x14c0bc86630df6 0x1a6436c85bb0406 0x6c07b810902fa 0x7061f7814e82fb)) (q (w 0x2382016c02d0071 0x1a6424687110382 0x5f42a48103118a 0x7060bc882082fb) (w 0x1d8e3fa87631095 0x1c5433181c10b75 0x40c08487630d32 0x5f43fa801b01ee)))) (q (q (q (w 0x1d8443188ac82fb 0x14fe0bd853e8383 0x1d8e34980530b5d 0x2a523d9c0ef1529) (w 0x5f407788c583ca 0x14444ab858682fb 0x84432249578a6e 0x8443dc49898d32)) (q (w 0x1ecc3ab480b9016 0x5f63cb817d1416 0xadc1ac80830921 0x12bc00a408380aa) (w 0x17c42ff84c700a6 0x12cc28d87ad0c0e 0x145c2d381790f0e 0x1e3c07b80c10206))) (q (q (w 0x216a00ac85b02fa 0x146200ac015091e 0x42400a417d8652 0xe3c22f40159412) (w 0x7640ea42b78726 0x12be0b18227023e 0xe9a28cc3bf08e1 0x17f23cbc243047a)) (q (w 0x149429347b38ef6 0x1bb431182088a4b 0x9c0d980d28c47 0x216e05c88f103aa) (w 0x257c01e845308dd 0xd9423d4453953e 0x114e0f9845108a6 0x257c12c83c508e1))))) (q (q (q (q (w 0x1f2c4e8895691e3 0x8fc4e688c71386 0x90411e800d001e 0x3600d82430012) (w 0x89a4abc21f0381 0x1cc227bc48f09ee 0x12a43bf4847908e 0xebc492477f8986)) (q (w 0x26861218aa4924b 0x28724dbc09901ad 0xfbc43749d186f6 0xac4f1880a90df) (w 0x1d5c05b881901ea 0xae00d85171416 0x3d240cc0ab1139 0x242244ec8a513da))) (q (q (w 0x2b440c490992ba 0x4f410081930392 0x84426184eb0bfa 0x1ece09187b29033) (w 0x1ebc282811f141d 0x80c07a8193016a 0x1fb23d7ca59114a 0xeb41d4825b0e82)) (q (w 0x48c1ec872b06f6 0xa5440c811f02ba 0x1e1c28d86d10e42 0x123c108848310ca) (w 0x1ecc3d7872a82bb 0x12a4275815d0e66 0x123c37c86e70986 0x3d20aec04f0422)))) (q (q (q (w 0x19c23d7c8a51542 0x54015868d02ba 0x28c27e415d8e12 0x77410180f50326) (w 0x844247873f0ce2 0xac0ae868d009e 0x13640b0415d802a 0x844247877e89b3)) (q (w 0x57400a802b0eff 0x694511415d8d1a 0xb3420549d98886 0xea41d783bf0e06) (w 0x48c37f89d90716 0x12ac40c856d023e 0x1bf43748211091e 0x13c52c889d0d62))) (q (q (w 0xc8c15c83729033 0x13243d6889d86b6 0x28c0e284e901d2 0x180c10180f50326) (w 0x2064383833103ba 0xac108848f0dd2 0x206602786d7002a 0x27bc1ee81a50401)) (q (w 0x260c45d420191b2 0x1dfa4ecc8e11307 0x5401586611032 0x169e07f85a68eff) (w 0x24c41ad814f08f9 0x2382401c7231006 0x2014288414f829e 0x47c07a80b513b2)))))) (q (q (q (q (q (w 0x296409e85fd0f66 0xbcc17f47b38292 0x136217fc34712be 0x53c3d98819809e) (w 0x81409e8211091e 0x283a0a7c0150056 0x1cc439482951396 0x47c09181dd0dca)) (q (w 0x120c2fe84fd10ca 0x3d405180b50422 0x136409e848f009e 0x80c1028193027a) (w 0x13f226cc211091e 0x28c05a801110ba 0x296410180f50326 0x8140a48211091e))) (q (q (w 0x81409e881909b2 0xac108848f029e 0x24c20a7c77f002a 0x123c33484d9921a) (w 0x1ece33688b50cba 0x1ecc0a48a4b0f95 0x12a40b0804f14b2 0x294c102813d0986)) (q (w 0x53c3bf8211091e 0x22723d9c0150056 0xf9c07a847d0146 0x4f40b083d7009e) (w 0x1eb42548865040a 0x1e1c26184830992 0x1eba40cc65d052a 0x4f42548161009e)))) (q (q (q (w 0x206433482050986 0x53c32f87b30fa2 0xac108848f0efe 0x23e4498414f802a) (w 0x24141f3835b07a6 0x197e14a844311b2 0x24c41ad80e90bed 0x219432f868905da)) (q (w 0x1dfe33e86850906 0x1a1a3d7c98311b1 0x123c1f383ef0a7e 0x108c3fe83588f67) (w 0x11e423e843b06b6 0x14c42b685790f66 0xbb43c384ab0f7e 0x123c3bf87af0d12))) (q (q (w 0xa3fec67d0422 0x11ec1ad893105de 0x146c264843b1276 0x1a143c38761052a) (w 0x19e433e86750c32 0x10ec3d984789033 0x123c25587610ada 0xcc440c889d8422)) (q (w 0x343fe868b03ba 0x53c01086550cf2 0xac108848f02ba 0x216407a414f802a) (w 0x123c26184a9040a 0x5401580b70422 0x20660a7868d02bb 0xb141b784ff1261))))) (q (q (q (q (w 0x12bc16082bd04ba 0x12a449d80f5009e 0xcc428d84c909f6 0x1dfc34587870986) (w 0x123c34282951032 0x1a0430c80210422 0x57433c867d016e 0x206600a802b029e)) (q (w 0x11f41f18347128d 0x15b409e87b31176 0x84424784ab0bfa 0x1ece0f681d5023e) (w 0x75408f8a1f02c5 0x227426181d90952 0x19e405b8211091e 0x1ecc34583310d16))) (q (q (w 0x20643468679016e 0xac0a7815d0042 0xdb44a5414f802a 0x20a42fe415d86b6) (w 0x84426184eb0f3a 0xb6e16482da8f67 0x135240cc07d0005 0x22f41b942fb85f6)) (q (w 0x1eb42c4815d08ca 0x20a63c384ab0382 0x21660f9844708dd 0x1ce244ec3f111c5) (w 0x48c55e48e382f6 0x1114121853491f3 0x23e445e85a2888b 0x251c222872a928f)))) (q (q (q (w 0x146c38485c90e66 0x1e1c37384830eda 0x8440bb8179091e 0xebc47c872a888b) (w 0x11141c5853513fe 0x123c37384830eda 0x1be4338821102ee 0xd6c438444591c6)) (q (w 0xbb4241893110ca 0x1b843818735052a 0x23c2438c72d0de6 0x1fcc4b381f30826) (w 0x260e35585b50827 0x1c144b785350dfd 0x17024b7c38b0e02 0x200a4e5c6c30826))) (q (q (w 0xa544a383d710d6 0x1db43c3851b12de 0x1bba401c48310ca 0x1bd414a85350722) (w 0x9bc49843918dd2 0x19b414a88b507ae 0x120c43288030cc2 0x21c44c189cb0722)) (q (w 0x294c102838b027a 0x5dc108848f088a 0x54015817902f6 0x19e43fe868c8723) (w 0x53c1c880210cee 0x11921c8c0150056 0x111624781dd0662 0x27fc3fec3af0e7e))))))) (q (q (q (q (q (q (w 0x123c255858902ee 0x19c437c821111c6 0x118c21d87aa9007 0x1cdc37981dd0662) (w 0x123c25585890cd6 0x21c6198882890d7 0x3524b7c48f03ba 0xf5a189c30b0626)) (q (w 0x80c4ef83e70ef6 0x1b943838731052a 0x123c241886512de 0x233c3b549838422) (w 0x20a4112c225115a 0x198432e87d10cde 0x5dc33286170cb2 0x84424787870f5a))) (q (q (w 0xb044e886ee8ed7 0x55c0ad812307b2 0x80c0c9879d023e 0x1b5437886f7052a) (w 0x21ac3b589830dd2 0x120c28d84eb10ca 0x84424787870986 0xac401817b02ee)) (q (w 0x25bc3464157802a 0x8432a86870d16 0x5dc108839102ae 0x54015814f02f6) (w 0x56e12f83a082af 0x1eda1c8c1f308b1 0xf940a483910012 0xaec027828f14b2)))) (q (q (q (w 0xebc20d82c313e6 0xe5412f88f90712 0x1db43c3851b02ee 0x1b9c24782110906) (w 0x11660bd87ec8293 0x116439587970721 0x238c0bb8a530292 0xc220a4c6f90ce2)) (q (w 0x1ca20d2c385034a 0x2832184c8f9088a 0x1cfc46f82bb0662 0xc241d7841b0586) (w 0x1eb4264851b02ee 0x1db425585890f0e 0xc2624782110906 0x171c44e81a504b1))) (q (q (w 0x6961d783c1088a 0x69445383eb0b91 0x16240bb886d070a 0x1da20d2c48f0956) (w 0x26341af839184ba 0x774198883506e6 0x1c84368873f0e7a 0x1ff420d82c30c66)) (q (w 0x5e40bb8309034a 0x16243c387ad0992 0x1be4108848f0956 0x238c38486e70ce2) (w 0x54015814f0292 0xc9c45d414982ae 0x270a184c927034b 0x11e44ec83dd0012))))) (q (q (q (q (w 0xee222cc8bb08ce 0x11641d3837b07ba 0x22ec193898d04b6 0x13242bc83090e4a) (w 0x1cd417687870f7e 0x80437986e10e06 0xc241f788e08613 0xea43924309840a)) (q (w 0xf743ce811f0246 0xebc10182050326 0x162421d844508f2 0x130c255876109d6) (w 0xcc40ee8211091e 0xc2433587370de6 0xc26247821102f6 0x11f401c82af1341))) (q (q (w 0x28bc27783ef050a 0xac0a48309050b 0x55c0a78177002a 0x1a1c437868c8293) (w 0x5dc0ab81490cee 0x54015814f02f6 0x55e02781648293 0x35a184c0b71189)) (q (w 0x257c478846f062a 0xc24346431583da 0x16c2a043b98292 0x80c07a84b70352) (w 0x2dc0bd868710f2 0x20a43d6822488b3 0x1dfc34587870662 0x19d434086790cfa)))) (q (q (q (w 0x84418480210c32 0x5241dc845902ee 0x54247802b029e 0x5241dc8459050a) (w 0x53c0bb80150056 0x53e24a86108293 0x89633081dd0e0d 0xc2632e81dd0dc9)) (q (w 0x13c428482e7003d 0xb4c1d8849b0942 0x16241b9844505ae 0x12ac0ae84c90f5a) (w 0x13dc24786d70f0e 0x24c2169c1dd0662 0x297a16bca33062e 0xb243b243b9802a))) (q (q (w 0xee43094459865e 0x12b409189108773 0x65c176842888cf 0x12b61ad8a9a892b) (w 0x160419484410ea5 0xcfc08e88ad0dc6 0x15e422b81d90442 0x1b6c310848f0f7e)) (q (w 0x1d4c371411d8d56 0x11ac46c833f8876 0x102c20483af07ce 0x20ca220c32706e2) (w 0x58c406812100f6 0x1aa4027805700b6 0xb0c3fd86db0c42 0x3fc2da844106e6)))))) (q (q (q (q (q (w 0x1e1c3d6811d0f0a 0x15b426184a909f6 0x123c3df85790956 0x47637086d70422) (w 0x11ea0b1c43b0ea5 0x23c219fc905067e 0xd8c1ad811d03e6 0x15e436b833f06ca)) (q (w 0x1aac108848f0f7e 0x5f208ec65d0bfe 0x128445684a708b2 0x16e20bec48f0442) (w 0x5f411380ff08a6 0x7dc00684c309f6 0x189437e8211091e 0x70a220c90d0d62))) (q (q (w 0x130c27585fd03f2 0x12fc258804c89ef 0x6960d288ac809b 0x12c6108848f0442) (w 0x45402684530b79 0x12c411384f701fe 0x7dc00684c309f6 0x1cba25fc211091e)) (q (w 0x14fc39a85bd87de 0x10ec1f3875307fa 0xd6c482847b08fa 0x12ac2b68441097e) (w 0x1efc2bc848310ca 0x132220c211091e 0x13ec0be822701fe 0x12fe108848f0986)))) (q (q (q (w 0x241423d81630c1d 0x58c1ad84be82c7 0x180c30385f10bf6 0x123c3df85790882) (w 0x114c2d541638422 0x13ec258822701fe 0x1106108848f0986 0xff429f89990cd1)) (q (w 0x1102229c48f07ce 0x17d4229847d06b6 0x47400681630cc2 0x12ac2b6814903ee) (w 0xac108848310ca 0x17fa08ec48f002a 0x1b8419f847505e6 0x15e436b86ab0cba))) (q (q (w 0x1da20b1c48f0f7e 0xcfe316871b0d8a 0x84424782230349 0x16e42098702834b) (w 0x1ebc32f872c8883 0x1d4c1fe85bd0e6a 0x11ec23e843b07ce 0x21940d2835b120a)) (q (w 0x11043df85790906 0x5e40b181f7001a 0x123c108817702f6 0x114c4ad866a834b) (w 0x58c0068441034a 0x4740bb817b02f2 0x12ac241856d10ca 0x540158211091e))))) (q (q (q (q (w 0x7dc010814903ee 0x119a08ec3b90292 0xdcc13984f705a6 0x1eb419881c102ba) (w 0x12ac2c484450f0e 0x1b820b1c48f0422 0x58c0bb817b12de 0x1b6c32e86e50612)) (q (w 0x58e10886a90c42 0x23d41bd877d0e51 0x1d4c398873b154a 0x10ec1ad82d706ca) (w 0x11e423e87070c22 0x14fc4dd83e70662 0x15b43c3851b059a 0x15e4241876d0956))) (q (q (w 0x696108848f0f7e 0x57409182db1225 0x894222882109ee 0x1eb437e86250e0e) (w 0x84425585890f0e 0x18c40be415d891e 0x5f60ee86cd0e3e 0x45402683930fb5)) (q (w 0x5f411384f701fe 0x12ac2c484c309f6 0x118a026c211091e 0xff447381dd0662) (w 0x11ec23e843b07ce 0xd6c026417d891e 0x16240d2815d02fa 0x123c24188650956)))) (q (q (q (w 0xdca026c21102c6 0x10ec1ad845f124a 0x26ec23c847d0cd6 0x19843e8866f08a6) (w 0x15b43c387ad009a 0x120c43284ab0b12 0x1360b1848f0422 0x576383896f0e05)) (q (w 0x1b3438f86310ed1 0x11641988329058a 0x123c11188ad094e 0x5f41ad81a58422) (w 0x2194255858902ba 0x5dc24782110906 0x1dac335415d82f6 0x34026817b02ba))) (q (q (w 0x7dc108848f02c6 0x5401583b9023a 0x360a481f70042 0x136476812d0071) (w 0x8440fe815701e9 0x12a40f681d5023e 0x47605b82110986 0x13bc23e82c30855)) (q (w 0x123c08e412d87de 0x47c0fe85fc823b 0x123c0f280b703aa 0x87c41441578422) (w 0x84437286e10662 0x5760bd8177091e 0xcc4247822312ad 0x58e0bd82110e6e)))))))) (q (q (q (q (q (q (q (w 0x21c438383fd0e61 0x4b41ad847d07ce 0x2194111821f034a 0x5dc24782110906) (w 0x4740ab815d02c6 0x54015800d0772 0x360a481f70042 0xda2015c1b10865)) (q (w 0x11e423e83b70622 0x4b635b8984823b 0x16ec0bd87110fe6 0x5260bb864502f2) (w 0x131c09080ab0939 0x28ba0abc4e7082a 0x251c47c870f075e 0xdec451847682bb))) (q (q (w 0x4fc1fe83d907ce 0x112437d86d90aee 0xfbc1c28aa482c7 0xfac12c81630e1e) (w 0x55c389815d0e1a 0x146c275876d10ca 0x1f543c384c30906 0x1c2c33181490fea)) (q (w 0x262435b86b50c4e 0x1fcc37d86d90dd6 0x5e42dd817b0e22 0x5260bb800d0c8a) (w 0xf9c1f783fd0e1d 0x120c432811d02af 0x52405b83150fea 0x5e438885bb0fe6)))) (q (q (q (w 0x1adc00a817702f6 0x1bec32286d91312 0x257c2354149801a 0x1c3c20383f3075e) (w 0xf9c0ab83fd0e22 0x1adc3a9843b08f2 0xac2ab415d8c8a 0x1df447c837b075e)) (q (w 0xfc1ec417d8886 0x1c3c2bb813f02c6 0x110c0be870d12ee 0x21942bc815d0e26) (w 0x120c3df856d0eda 0x191436c86eb0956 0x57a01fc6630df6 0x15dc09f837d05f6))) (q (q (w 0xfbc4958aa482bb 0x48c0ae870f02c7 0x1c4c322870d0712 0x7061df8908834b) (w 0x764273811f0fb1 0x1e8c2be84eb005a 0xdec1c5849507de 0x1c4c0d283bf0382)) (q (w 0xb637d86eb0d6e 0x1c3c1f182ab1309 0x55c09e813f11b6 0x1534254859502be) (w 0x1adc091817d0aaa 0x5f633186d90df6 0x257c1fa847311d9 0x5f438683bf119a))))) (q (q (q (q (w 0x1234388802d0886 0x1bac32286b7007e 0xe1c24e402d8cc6 0x404029816103f2) (w 0x13dc09084c7097a 0x1f5426188210952 0x198c01687f50e2a 0x1ad4313870b0182)) (q (w 0x191436c86eb1312 0x22ea016c149001a 0x11e201fc6b705fe 0x10f42114101883e) (w 0xb1c262850306fe 0x1024263849b0596 0xf9c0ab871114d6 0x1c2c38982ed0202))) (q (q (w 0x1c5432286b50c4e 0xdec536878a82fb 0xd943868aa504be 0x1adc23c847d11ea) (w 0x1dc438641a58db2 0xf9c0ab871114d6 0xfc38a817d034a 0x21942bc870f0c0a)) (q (w 0x1efc087856d0eda 0x1bac26184ab0906 0x2dc37d86450db2 0x5740e0870c807f) (w 0x191435b870f0716 0xe24495410f8e26 0x2102087c3f5021e 0x134087855710b6)))) (q (q (q (w 0x75418a811f07ea 0x1fd424681ed0e22 0x52401680b7007e 0x344c486b7002a) (w 0x16ea016c00d0e2e 0x5ec0bc87110826 0x1c3a01fc6b702ee 0x1bec38982ed09b2)) (q (w 0x1adc4ec86eb0db2 0x120c432865e809b 0x43c100870e821f 0x1c5c36c86fb009a) (w 0x10a409e884c809b 0x1534254883702be 0xbb41be877d0aaa 0x24cc389410f8246))) (q (q (w 0x1bac38684f3021e 0x155a087c70f0df6 0x7041df838b03e6 0x1b6432286b7021e) (w 0x123401f871113b2 0x262435b804d1132 0x198c016867f0c8a 0x2154230403f801a)) (q (w 0x229c49883af06b6 0x1adc389838b05da 0x13638786d90dd6 0x5641f388690579) (w 0x24cc1bd83d907a6 0x16243c3851b009a 0x1c3c24188650956 0x1c5c0bb83eb0db2)))))) (q (q (q (q (q (w 0x146c3b689470e1a 0x1c3c2bb87870906 0x5dc37586d90df6 0x5e42dd817b0e22) (w 0x1adc1f7811c809b 0x16ec0268717113a 0x5dc0bd81790e22 0xf9c3c0404d8e2a)) (q (w 0xe2c1ec83d3027a 0x293c525410f86f6 0x1c3c2bb810f141e 0x47c091870d0e2e) (w 0x1c5424188650f66 0x198c3fa87d5009a 0x94c1548884821f 0x57a0a4caa507be))) (q (q (w 0x5220abc4a90ef6 0xdec3a5871107de 0x55c2aa877d11f2 0x1b6438681230e2e) (w 0xea20a4c04d0dd6 0x1c4420383af12d2 0x47c08083e707de 0x1c54255856d0f66)) (q (w 0x19143318149009a 0x1f5408787170cfe 0x262400a803f0fea 0x34016867f0c8a) (w 0x97c1be883a802b 0x2dc462867e807f 0x36006802d002a 0x82a00ac0df0939)))) (q (q (q (w 0x13fa016c61b0d36 0x34016404d858a 0xb6223846c801b 0x2672080c26d0ed1) (w 0x47c50e410f84a6 0x55e05b80f48293 0x10a20aec9730731 0x1f142bc898b0f12)) (q (w 0x250c006415f85da 0x696091875482fb 0x3600681ef02f9 0x1cc20bec10b0a1d) (w 0x706399872d099a 0x24020fcc10b129d 0x122c39c4201877e 0x1a1c09f872c8417))) (q (q (w 0x112c47e847a843f 0x8962c785168447 0xb1e085826d8b36 0x1842165ca0b1285) (w 0x112c3d542d38662 0xb6e144847a85af 0x3f435042fb88a2 0xb7c0c442ff8bd2)) (q (w 0xbcc225811d11ae 0xfbc49a847906ca 0x176c1a186e4823b 0xc561a1868a8613) (w 0xb3c2e383430b49 0xc261ba83770612 0x11fa1b4c1e709bd 0x6d4266847b14fe))))) (q (q (q (q (w 0x3bc08681d3031a 0x340f18ab10456 0x1442fb438782aa 0x74c0ce85f6876f) (w 0x78c40e822b01de 0x16da1c3c38700a2 0x29ea1dcc5dd01f6 0x1a7a1c3c38701ee)) (q (w 0x219435083fd023a 0xf9c1ad8483126e 0x6e4208867308f6 0x1a5c3488693105a) (w 0x17542fc86950666 0x4761c38155001a 0xff623d80a31521 0x22b43e2835b1316))) (q (q (w 0x1a5c11186a30f7e 0x104e34a85d50666 0x96c0618875074d 0x57c4c6898b06f6) (w 0x162434e87bf0992 0x12ac35281e90f0e 0x104c11182fb0d46 0x175419986970d26)) (q (w 0x554006811d0d2a 0x23ac3c740c3870e 0x30e0aa83870186 0x4762f783430e7d) (w 0xde20afc3150ba5 0xe142a842239566 0x1be218ac7770342 0x88a1c3c5ef0666)))) (q (q (q (w 0x78c40e411d823a 0xccc2f242238c26 0x10ae09f87328827 0x1a9a220c0510d19) (w 0x1d92061c0c30446 0x10ac3464449859a 0x114e16686e68857 0xec422cc4ab1055)) (q (w 0x119e16685da88bf 0x1bca059c0b31155 0x1bc2239c5e90666 0xccc33d44759516) (w 0x24dc2ff44778ba6 0x86c061449b8c1a 0x1dc1438042893b 0x2dc249428780e2))) (q (q (w 0xb1e16387568927 0x1e4a10cc0510431 0x123455744b180a2 0x12fe0818a58897b) (w 0x1e1226cc1e71119 0x121453444f7891a 0x153610888228a7f 0x1d6a1ddc38f0775)) (q (w 0x85c1de4551890e 0x1556245889e877b 0x2ab22bec20f1041 0x14420a458f8212) (w 0x13de10884f6882b 0x15f22dec487119d 0xb3c15e457d8912 0xb8e12a82e28bfb))))))) (q (q (q (q (q (q (w 0x8d4364898d0d59 0x186e1d885548c0f 0x115623d86bb08a9 0x18862d680fb0ba5) (w 0x10c2312c18d1561 0x97c37f462d8482 0x27ca32fc3231316 0x191c35646bb85a2)) (q (w 0x1b6e19886f88c8f 0x1a0c2d6861b0cfd 0x19fa30dc0510d0e 0x291a33dc67b0662) (w 0x204a378c131100a 0x2b2c02042838506 0x1b6e36d87168eb7 0x1cdc37983310e21))) (q (q (w 0x19ee33d868a8ed7 0x186e0bb81810c35 0x184a3bbc059142d 0x3ec2d7477b81c6) (w 0x27f407f858c8eff 0x19cc07e85d28b1b 0x1e161668a328f03 0x4209cc13912d9)) (q (w 0x1e2610181a98352 0x1b8a3c5c77f0ba9 0x1e642a6478f84be 0x46c21447938422) (w 0xbb456a47998232 0xc8c3c787268f3b 0x4044c6478f9316 0x1ebe0f0888a8203)))) (q (q (q (w 0x7523d9c8090f11 0x2342ce47d99072 0x9f414080d8811b 0x1676509869281b3) (w 0x1f6e07f80fd0b49 0x1a4c3f9c37d0add 0x1fee35186970d3e 0x19aa2d3c5a70bf1)) (q (w 0x1ff632e85ab097a 0x17ba401c3bf12b9 0xfbc552482183b6 0x20a642286569047) (w 0x1b6434980ff0b69 0x16e407f86969057 0x20ee07f85c09073 0x179a420c9c50d2d))) (q (q (w 0x2072422c69f01fa 0x20ec387484d83e2 0x216e22388cc9077 0x1f6c2f080f90b75) (w 0x1b5c166870281f3 0x2116422870e8fb7 0x1302434c18507d5 0x123c35044c184a6)) (q (w 0x1e2c34c486b8916 0x4fc460478b81f2 0x1b6424386e490df 0x211c243870e90e3) (w 0x21d60fb8517027e 0x222e38384870df5 0x42446c1331351 0x82c38b489d8286))))) (q (q (q (q (w 0x67428081d28417 0x1cd4266873c913f 0x90c31648a38916 0x12043e183208c5b) (w 0xd601a81ea8f87 0x14220f5c3bb0815 0x183a1ddc33d0682 0x2a2423748ab820e)) (q (w 0x2a2454048c183ce 0x6ec14448c583ce 0x233e07480e303ce 0x12be27d84a9095d) (w 0x26e24383310135 0x236e05a80b10a6d 0x1a22118c1ef0461 0x10a46fc0510b36))) (q (q (w 0x22ec39d40438516 0x1c4c1938a8f0662 0x121c451873a91c7 0x239e11686a29147) (w 0x219402881410ff5 0x1a5c35189270a46 0x163c2cd41418d26 0xccc2ea800d0212)) (q (w 0x14433984dd0d32 0x163e349829504be 0x166c0d580c30281 0x17e426881050406) (w 0x12041b5835d0fae 0x144339868f0d36 0x1a6416482c5079a 0x23542cd41418b1e)))) (q (q (q (w 0x345058109030a 0x1f1418e83330baa 0x1a840a083590a5a 0x19cc3488699059a) (w 0x163c14a825f00a2 0x50410985ae8283 0x4f448287fa8427 0x145410286a50b2a)) (q (w 0x1a9c26e85a30662 0x1443398699059e 0xd6c12f83cd052a 0x13440a085ae89a3) (w 0x50410985b28283 0x18e40a2889e8283 0x262c34b42138186 0x163e176814089a3))) (q (q (w 0x7540e9812f0351 0x50452a869e825f 0x1a4c028867305da 0x6a602888888283) (w 0x3bc2cd45b38112 0x1d723fdc0510ce6 0x1a6406186390286 0x1ee402886730902)) (q (w 0x16ce3fd85b3017a 0x140c0df80c30431 0x16441ae835f0b36 0x974295853906b2) (w 0x17f426e85150fca 0x1a6c5038699059e 0x14433984810d1e 0x86634b82ed0d2e)))))) (q (q (q (q (q (w 0x14433984810425 0x26943ab42138d32 0xa5434f85b30426 0x14433986970432) (w 0x86609883ac8427 0x1a640618a6f0c71 0x152c2cd85b30902 0xfb228ac0510ce6)) (q (w 0x504002869f14f2 0x19cc34e83890b1e 0x107434b85b300a2 0x152e0998a788283) (w 0x281c34c82cf09b9 0xe2c14a83ad04b6 0x5042a584990d3e 0x84c02787630c72))) (q (q (w 0x14433985150b5e 0x1a5c176841d0b66 0x50434942138d26 0x13760b682048283) (w 0x84c35289670d4d 0x14452986728427 0x84e10986a30b1f 0x19ca061c0c30d31)) (q (w 0x6a60d48051033a 0x1a7c34c82950a51 0x18c0998499140e 0x3dc109835b0902) (w 0x1a4c02886730b36 0x1d5c0a0869705da 0x126406845918352 0x504028867314f2)))) (q (q (q (w 0x6a43ab85b30d46 0xd6c3f3869881a3 0x19cc2cd80f70426 0x14542d7869700a2) (w 0x1a7a28ac1a90d26 0x3440278515134a 0x1a8c02886730b22 0x286a28ac1a90eae)) (q (w 0x16460d4875700a2 0xefc34c87410d41 0x4cc1d683a904b6 0x3c406845b38d26) (w 0xd6429787b10b66 0x164434f838b052a 0xbb40a085150d4a 0x84c1ad86970d46))) (q (q (w 0x1a4c02886730b36 0x1a542c781a90eae 0x4d609a85a081a3 0x1f140e481490649) (w 0x23843fa414189ca 0xbb44f541499132 0xeac38641a985ca 0x1c32109c25b04be)) (q (w 0x8040e34515922a 0x96c12f84eb0e1a 0x2a41ac898f0a66 0x11ec0d4866306b6) (w 0x12040ec81b103ce 0x1c44060845105b6 0x15dc37d86eb091a 0xbcc30242018e1e))))) (q (q (q (q (w 0x17841f782008a67 0x123438883f5025a 0x1fd444c81490d32 0xbac351412d8db2) (w 0x1f141e9898b06f6 0x806297852d10ca 0xd6417282ed14cd 0xccc05482950402)) (q (w 0xd6c34a86970d26 0x79c2ea847b0cae 0xf9c3fa81f30362 0x52443583ef0d3e) (w 0x1d1c096848f1132 0x11bc4af82da8403 0xfd43fa87470402 0x22640a4886b0d22))) (q (q (w 0x11ba096c12d091e 0x1da0a4c4510822 0xaac14c4201830a 0x123620784708557) (w 0x120409181970a79 0x163e1df87968a7b 0x16462ea80a90cad 0x1f0a2d0c8671051)) (q (w 0x65c0e445b3832e 0x1d1e3cb88a68d37 0x6a3aec2ed0649 0xaa455247638eae) (w 0x9ec1d347b987be 0x11ec373427b914e 0x132419247c38876 0x1f9e4eb851c8fcb)))) (q (q (q (w 0x28dc30047f585da 0x120a3fdc0f70456 0x2d454b4829911e 0x1774006805f01ea) (w 0x8434a86eb01fa 0x1fee07b86af0ff6 0xee434a81110c01 0x1fec2db86eb01fe)) (q (w 0x3740fb86228773 0x18060f8802c81bb 0x2142311c2cd06f1 0x152c0b947fb828a) (w 0x219e28d878690a3 0x1f8a414c2951051 0x1ff432b486b83de 0x1442cd86548ffb))) (q (q (w 0x7ee0fd84289113 0x223e194832f0a11 0x22fa2d1c8670b45 0x262a27ac4f50b12) (w 0x226619983790fa6 0x1d9244fc13b02e9 0x13fc18e48bf80a2 0xe0c09283a091ab)) (q (w 0x5d402c8190824b 0x1fac4c64059808a 0x8ec1e986c08fd7 0xaa403948f1846e) (w 0x23d60bd840a8553 0x27e247ec82d1039 0x1bea480c0fd01f6 0xa2c44149099082))))))))) (q (q (q (q (q (q (q (q (w 0xdda145c0d301ae 0xb342c54883925a 0x244607b80f48b17 0xfbc27782dd1549) (w 0x1ee640f87b885bb 0x1b7c36e879d0da9 0x1bea40fc6d70dc6 0x1692492c6eb11e6)) (q (w 0x97c3ae492b8666 0x134626886948ebb 0x266c496c21101a1 0x1e1a4a3c8b31312) (w 0x1c424a7c12d125a 0x3f4233495788e6 0xa5e14b83e288cf 0x256e2e189dd0e21))) (q (q (w 0x25a6539849d0e2d 0x23ac1e4867b0c35 0x3dc3f181b500a2 0x11e453d84111562) (w 0x6042e184a48793 0x104455880f70fc6 0xf2423e835b14f6 0x12962e188828793)) (q (w 0x170e29f80ed0ad9 0x129230dc0ef03a5 0x121c30d886106b6 0x6043f1817701ee) (w 0xf9c53d81e31562 0xd6c2cb43c98792 0x14407b861b10c2 0x1f8c0c083c90d0e)))) (q (q (q (w 0x121c53d81e31562 0x78c51443c991d6 0x6844a643c98792 0x145c1e48222894b) (w 0x42c11743c991d6 0x255c1668a86845f 0x1c5c54984788b2f 0x170a30dc1e30456)) (q (w 0x2ac438a87ef02ee 0x6d438687111572 0x3bc0e989c1158a 0x186c1f381e314f6) (w 0xf222e1c8eb0cfe 0x74c56281b51572 0x3bc0f185c302aa 0x145a1e4c1e30456))) (q (q (w 0x170e47583c912d2 0x1cc437b82ed007d 0x228c438880f0e0e 0x1c4a30dc49d090e) (w 0x1c3c37586d90a2a 0x944453861b0df6 0xe2c26083e7081e 0x684430847913a6)) (q (w 0x29fc08f8193036a 0x3bc08381d503a6 0x88c53d8ab1099a 0xf2400688eb0a2e) (w 0x2a4c2ad422383c6 0x2ac2128c1e314f6 0x11b41c482bf081e 0xafe0f183151502))))) (q (q (q (q (w 0xafc0da889503a5 0x23ac11182510b86 0x19fa111c1e30792 0x9464238875090e) (w 0xafe43884cd0dcd 0x3440a82fb0415 0x78e11181e30792 0x1464186881b0695)) (q (w 0x2a4191430d9502 0x21ea28ac333062b 0x83c06881bf137e 0x186e2a584988b87) (w 0x24b4240849d0db1 0x12745168888893b 0x12762e1863f125a 0x1a1a2e1c5c30cb9))) (q (q (w 0x20b4097463f87de 0x19e435585c3093a 0x19e424e880900a2 0x1aac3d947ef80a2) (w 0x1fbc05e80510cf2 0x1eaa24ec49d0b86 0x121c2e345c38886 0x64c0d447b38b76)) (q (w 0x141412088a88fdf 0x4cc13f48478022 0x21d60c2841a90e3 0x6a43dc19d03a1) (w 0x228c09644f789ee 0x78e0f1812c9107 0x4b244ac4430861 0x79405942bf857e)))) (q (q (q (w 0x228e08280e48167 0x30a276c21709d9 0x122c31140c383c6 0x4e6003813883c7) (w 0x1272311c79712b9 0x1e5c13d478d8f1a 0x229e1c7891284f7 0x100a489ca250939)) (q (w 0x3044844403891e 0x84610884ae92bb 0x5c2244c4891295 0x121422f44af828a) (w 0x1126245844888bf 0xc82242c58f1005 0x157c0b24803921e 0x1124306416587ae))) (q (q (w 0x434312455f8c0a 0x1aea1e4c3c914f6 0x88c1e4462590ce 0xf261c383788447) (w 0x295235dc7810cfd 0xfec5524781914a 0x174c0f0868a87f7 0x252e0ef8760921f)) (q (w 0xaf239bc4490e6d 0x4fc2b74969932a 0x162e0ef858a92db 0x25be223844b0e7d) (w 0x96013802502e5 0x25ce2f784f50e71 0x265a229c4530815 0x82185c30b0e8a)))))) (q (q (q (q (q (w 0x1fe4192402185fa 0x199c05485e485fb 0x18124c1c9450642 0x3f435345a78b4e) (w 0x4142d649858bde 0x265622387dc931f 0x265e01d810901a9 0x26660f187d31289)) (q (w 0x166202cc14700b1 0x15ba3d0c53f0f42 0xbb43e4499b827a 0x263406483248f93) (w 0x1ec416040c985da 0x6dc06a499d8906 0x269427b49a181b6 0x1a5a27bc5d50bd2))) (q (q (w 0x17124d4c5df03b6 0x26ee3518735097a 0x1b5436b87f50dc5 0x1c1c3d785de8feb) (w 0x1ebe09686e90d2e 0x7842fa82230bf1 0x1cdc38a49bf83be 0x2ad43b247378dca)) (q (w 0xa7415283d29387 0x9dc15888b8853b 0x181407e85f88563 0xdf434149c58b96) (w 0x291433449cb8d0a 0x275e198876493a3 0xb020a5c1690295 0x247441149d98a36)))) (q (q (q (w 0xd6c04d482387de 0xb3c07d8764923b 0x1c7406386ec93bb 0x31e1c9838d0dfa) (w 0x201a1c9c3310639 0x38a403c7870eca 0x1324190406f80de 0x4b424381c093c7)) (q (w 0x27ae099854e8383 0x16ca05cc0b9154d 0x104c38645b385da 0xcc0d087ce8827) (w 0x27e610c8131141e 0x283c09a81b10069 0x5d201ac1310432 0x51407880ef0a96))) (q (q (w 0x27fe0198a0e826b 0xe2c01a4a03875a 0x27e61c289f8806b 0x1d6405280a70005) (w 0x1444c489470007 0x173c30a863b0902 0x29e230ac92d0c82 0x141038175039a)) (q (w 0xa0a1c14300c2 0xb0c49740038666 0x46c2b7862a925f 0x23ac3364117822e) (w 0x1a2411186a3041e 0x22ac351462b80a2 0x18ac33688df041e 0x1a2654789dc8c57))))) (q (q (q (q (w 0xaf2455c8830e25 0x29243c3851b009a 0x13fc1af8372809b 0x974130804d0572) (w 0x17ac547851511ca 0x19b438e862f001a 0x1e1c3d684c90446 0x1c4c37186f50c56)) (q (w 0x1282026c7051156 0xb2428442bd8c5e 0xeec456876506ba 0xeee3c387ad159a) (w 0x18ac364871d057a 0x3f43718705025a 0x13602686a30bd6 0x1e1c06584b300d9))) (q (q (w 0x5e407e89dd0f26 0x1c4a036c053059e 0xcc4191404d809a 0x111433640cb84be) (w 0x11742ae41798e76 0x34026427584ea 0x5cc4d98112809b 0xaf60f989da8227)) (q (w 0x51428088c308d9 0xc5619c831488bb 0xaea259c1ed03a5 0x21840e9450186a2) (w 0x76447f86a28abb 0x7d6315847103ea 0xea2317c35b0911 0x2694102838b02ce)))) (q (q (q (w 0x1bd4471873c8cdb 0x230e0d887ce9157 0x8ba46fc0b71381 0x22ac3b2422f8306) (w 0x1b8c16788830c56 0x60c11848ab8e26 0x3fc07d86a30bd6 0x1c4c02688ab01ee)) (q (w 0x1cec19381f48463 0x3fc3cd83af0892 0x5f435189bb02fe 0x12ac2b682cf00ca) (w 0x220c37182310e6a 0x17aa032c62b0e26 0x1b8c31580650d12 0x19638988830dea))) (q (q (w 0x3dc07e890111cd 0x1b8c026862b0892 0x1bd454785eb0e26 0x8c60c2863683eb) (w 0x1a2602680650b8a 0x13bc1f388290e5d 0x1d94161873d0832 0x220c38286e30c56)) (q (w 0x4f40c286f5151e 0x1942e2804d12a2 0x1cd434486a301fa 0x7d62f5871303ea) (w 0x1ddc277c8db01e9 0x17ae0fa810900be 0x1c9c098827702f1 0x105c16183af0b46))))))) (q (q (q (q (q (q (w 0x1efc1f3874f0832 0x1b8c315872f1052 0x1c4c44186f50e0a 0x4f402f89b3030a) (w 0x1942e2804d12a2 0x1cf20bcc6890d46 0x14dc099838905ba 0x183c25f81790eee)) (q (w 0x13402f81851366 0x5e603285c503ea 0x1942e285eb0099 0xe243af88e885bb) (w 0x120c3d886f50e4e 0xb740bb840907ce 0x220c255856d059a 0x5e439a862b0e26))) (q (q (w 0x26c39d44178dc6 0x228c14b835b057a 0x1b2c25f80990a6e 0x17140fa805f0dea) (w 0xf9c20583af00ca 0x15b416681770812 0x18ac38988830956 0x59c37181790e6a)) (q (w 0x105c026813305ba 0xa5c02c84ee852f 0x17c16e81810c1e 0x17140fa8109009a) (w 0x24da02cc17900ca 0x151c281832906ba 0x5c409e856f0702 0x138420583e902ee)))) (q (q (q (w 0x96c12e83a7075e 0x1cbc2d18a330e4e 0x1ec443280590716 0xb3425584830ada) (w 0x171402f81790e6a 0x1bd4389888300ca 0x1c7436486e30e0a 0x27c2026c04d0c56)) (q (w 0xb0c45c405986aa 0x176099805c80cb 0x5e60f083390911 0x2ec11189fd1001) (w 0x51c41f41f58f9e 0x1f3c111869103ea 0xfb40d889e883eb 0x88c0fa81310d22))) (q (q (w 0x283a0fac2230c72 0xbc11186390262 0x283a017c1f50716 0x4c401789af000a) (w 0x88c31c81f50716 0x27fc3e7402f833a 0x7d41c58219005e 0xbe11186390262)) (q (w 0x4c401782231581 0xcea0cec2230c72 0x1a4c507837b1402 0x1a7c068812d000a) (w 0x67440081f5027a 0x20fc11186390262 0x18e434881a10f9e 0x30a017c223005e))))) (q (q (q (q (w 0xccc0f1419d8446 0xa5e4338a3283eb 0xaf617089ab1549 0x25615e80950e8d) (w 0x26cc16f879f00e1 0x3e407b818500be 0x1e4013808480e3 0x6144d980710836)) (q (w 0x1c607c805f01ee 0x3e402f80f700ed 0x17b41d884a280ef 0x20040e584710bca) (w 0x12c07a828f13ce 0x10c04280971126 0x176c2ee85e1004e 0x9e0b3811f00be))) (q (q (w 0x16841d7802d0099 0x71c205819703b2 0x12ac275856d0392 0x1aec2e8844f0986) (w 0x3d410280a30176 0x3dc10d848f1126 0x1c42f4846700be 0x47c07c81770bc2)) (q (w 0x9c039402d82ce 0x3e402f80f70b96 0x9e03b80710bd2 0x23a41d98a490649) (w 0xebc1d585e504be 0x15b428d84c90816 0x178c2e684ab0f0e 0x124c019844f0087)))) (q (q (q (w 0x1400980f50146 0x86c42080f7091e 0x3e402f85db0bba 0x178403885e908ce) (w 0x1e6013807702ee 0x216193888714f9 0x179412d8a110099 0x21424b83231316)) (q (w 0x15b4264840b075e 0x210c0a884ab0f0e 0x123c05189e7017e 0x119c2ed821b1082) (w 0x177407b844f02ee 0x24742f640978bc2 0x1aec46780e900a2 0x1e407a809711d6))) (q (q (w 0x172c03b802702ea 0x17c2ee80f70436 0x1c42f4846701f2 0x1eac1b340278bc2) (w 0x3a404f81bb055e 0x125a037c3ed00de 0x72c54285e51506 0x14403781670262)) (q (w 0x2fc54b82870d76 0x172c24785d91126 0x1c42ed85dd0436 0x3e402f80f7004e) (w 0xa1a013c5e10146 0x9c005802d01ee 0x5ca016c0f900be 0x2ec0168175012e)))))) (q (q (q (q (q (w 0x17c03885e9004e 0x17c07b80f501f2 0x17c488402781f2 0x5dc021402d81f2) (w 0x10340188033089e 0x4c01680a3017a 0x1c42f48467004e 0x86c42080f7091e)) (q (w 0x9e2f085db0bba 0xcbc1b88a490575 0x146c12f8497064a 0x23d2016c7870992) (w 0x17b41df85e908ce 0x17941d583af088a 0x12ac016856d0b12 0x2f401880330ba2))) (q (q (w 0x123c2f185cd0146 0x17842ed85dd1082 0x86c01388b30b9e 0x3e402d80f50026) (w 0x15c07a401381ee 0x1e0c0d789e70063 0x266c2f34033840e 0x176c2ec87cd0066)) (q (w 0x219409b8a0f06f6 0x86c45988a10906 0x2062019c5e1091e 0x10e4c6898b04c2) (w 0x3841bf80810851 0x223c3eb84bb098a 0xdb449883590522 0xbb4247832f0652)))) (q (q (q (w 0x132429885790086 0xcc02687870f7e 0x178c2eb85cd03ee 0x210407b80f9091e) (w 0x9c45985db0bba 0x179410d85e10026 0x22c402a86348067 0xdc4194836d06b2)) (q (w 0x267c4c64043865e 0x146c26485310086 0x173402682ed0f0e 0x177424785e30bae) (w 0x1f5a037c0df0bb6 0x17b2038c35d06be 0x22bc15a89950136 0x177443785e7070a))) (q (q (w 0x1de45985cf0bb6 0x13fc25582c51091 0x151c1c0807100ee 0x97413080150922) (w 0x17742f185d70b9a 0x37c2f288b30bb6 0x23441b94077883a 0x13fc02a899c80f3)) (q (w 0xd4c03c82c9058a 0x123c2f185cd06ae 0x176c2ee821b1082 0xb044bd831e80f3) (w 0x14bc29687b10f8a 0x7344f3409786b2 0x2c02b8ab701ea 0x179c3e68385139a))))) (q (q (q (q (w 0x2e2ed828f052a 0x1dc03c893f012d 0x2c2ed85dd091e 0x17942e788b300de) (w 0x1de07b821b1082 0x219c15d8317115d 0x2c03b837106da 0x179401986bb00de)) (q (w 0x3dc07c85cb091e 0x173c2ed85dd1082 0x178400980271166 0x1f4192400b8436) (w 0x4e12f89450086 0xc644f980550059 0x1324298801306e2 0xdca019c7870a36))) (q (q (w 0x49452440438a02 0x131404182c1052a 0xb24162836f0fae 0xbb417380330086) (w 0x1324298876d0026 0x1e1c24185390a36 0x22cc005825f0956 0x17742ed80270b9e)) (q (w 0x178c2eb85cd1082 0x2e2f0821b091e 0x4e1af82c506e5 0x122c2f684cd0bd1) (w 0xce2f78027890e 0x10e121823f14c1 0x214c0c189a50f55 0x154416822880ab)))) (q (q (q (w 0x19ac245866280ab 0xce01985e080df 0x63203bc1f10379 0x6c4114822b021a) (w 0x1e602a84cd0406 0x20e2f480a90cd5 0x25e11188fd0be9 0x27e275882f0389)) (q (w 0x149a070c48706f1 0x11fc430409f813e 0x1f24431875881d3 0x23f43088603090e) (w 0x27d2092c8fd0b96 0x494520884f013e 0x25c111805501ba 0x13403c8a7f01ee))) (q (q (w 0x3a4101409f94a6 0x17842e78027042e 0x37453f809f0152 0x25c111807900aa) (w 0x2a44fa402781ee 0x9c52840558bc2 0x122c4e4409782fa 0x145c12884cd043e)) (q (w 0x1c3c24581c0813f 0x4b404f842a81d3 0x88c338409f82aa 0x81404f4125825a) (w 0xcc096409f827a 0x13b43a481a48067 0xca0d2c831031b 0x49409680a91286)))))))) (q (q (q (q (q (q (w 0x135c27281c901ba 0x1cac09284ed0246 0x29cc0f881b51502 0x5dc0c982230902) (w 0x6c451441af825a 0x17ca0dec12d099a 0x6bc0d881bd090e 0x82c0d7c12d013e)) (q (w 0x6bc22d8814837b 0xe420c41af837a 0x8a201cc25307ea 0x6be0d7812d0362) (w 0x6f633f84870d15 0xefc29a86010715 0x80c34641c18446 0x6bc236843b0a7a))) (q (q (w 0x3a4300804d06fa 0x5dc0aa81c10e56 0x4b453981f10452 0x2820e2c09f024a) (w 0x1dc21b8305010e 0x63402684471576 0x13cc39581c5075e 0x8ac0bb810b0382)) (q (w 0x5540f8881d0452 0x29cc07481af013e 0x13203bc12d024a 0xfd454e40878872) (w 0x4960dc82288143 0x70635b84870d9d 0x1320e2c2030379 0x5f409641cb92de)))) (q (q (q (w 0x2a40ef85b2840f 0x3743fb803314fe 0x184210dc12d0446 0x29fc10d85b304d6) (w 0x1fdc01980dd0152 0x1eca10dc12d0446 0x87e09680530c6e 0x594121c2951115)) (q (w 0x90c4b483d684a3 0x3a415f809f0586 0x90e03b812d099a 0x1204407812304a1) (w 0x1fdc07482bf013e 0x1dc09684cd0446 0xf541bd895284a3 0x5dc0b084d50b2a))) (q (q (w 0x55424083c10836 0x4b411180e9013e 0xb02157c2510486 0x158c08f851b143a) (w 0x120414a83d702ca 0x27c20e838b1116 0x1dc26680e9057e 0x10d20b2c251025a)) (q (w 0x28412c8311060e 0x5840bb84190072 0xdec1ea85650952 0xabc0b2804d05d6) (w 0x6bc04f84810486 0x4b426681c101d2 0x61c3d9403980ee 0x2860968053043e))))) (q (q (q (q (w 0x13340e0853308f9 0x222c14a85fd025a 0x61c3d980e910e6 0x6f20b2c12d099a) (w 0x11e421d82030a7a 0x6bc0b2880f06fa 0x146c11187f701d2 0x12040bb816109b6)) (q (w 0xf9c4c9804d013e 0x133415f80a10072 0x7120b2c077025a 0x11e421d8425032e) (w 0x5941618559079e 0x135441b8993009a 0x27c240817702c2 0x88c3fb80e9035e))) (q (q (w 0xafc050803907ce 0x5860968077099a 0x496096812508f1 0x4920b2c9930099) (w 0x28401c83e702c2 0xafc0968077099a 0x1de24586048073 0x286343848b0cfd)) (q (w 0x207403bc0770c19 0x5860838076824b 0x14f40ec843b0349 0xf5411b83ff04e2) (w 0x13541c7859507b2 0x115c276837d031a 0x1c342458724831b 0x4b4234881c834b)))) (q (q (q (w 0x254c01c80770f56 0x88c050818d034a 0xe2c0268177013e 0x6bc10180390b86) (w 0x4b204fc12d02aa 0x4b404f822d02c2 0x1e5c35f409f8072 0x27e04f80e88143)) (q (w 0x4b4111803900dd 0x1be01c8815013e 0xe603780390415 0x132037c2e513c5) (w 0x2134309409f8f4a 0x58609684cd01d3 0x58409281f10259 0x86c0de4125825a))) (q (q (w 0x1344458207012e 0x20541f781619326 0x494539812d0072 0x4960b0812c8073) (w 0x2a40de85b30099 0x37404b8a7f086a 0xcc09682230fee 0x70412c83071116)) (q (w 0x6e456283f503b2 0x6c096886b0fc6 0x49440a84810072 0x60c4be84c08067) (w 0x120401c801b025a 0x6e423d8033102a 0xe400d812d0fc6 0x116a019c8150902)))))) (q (q (q (q (q (w 0x21340964125899a 0x4b401984cd00ee 0x4b203bc20b0067 0x120401c801b1362) (w 0xcc09680771486 0x95c2078aa48067 0x285421782f713d6 0x1f7c0998ab7118e)) (q (w 0x5c2003c385000e 0x11c4648aa5081e 0x4412a8257028e 0xe140da81a70c3e) (w 0xfea01cc7cd074a 0x164203bc385021e 0x1752087c0a90016 0x3a44c2412d8016))) (q (q (w 0x3d20c6c00d02c3 0x7b405b89070b1a 0x5840c680f70446 0x69e07f85c8834b) (w 0x69e0d380e90d4d 0x71a0d7c18112c1 0x47c3df84e50442 0x1e440b986a70066)) (q (w 0x294c07b8161035e 0x6340d3805f034a 0x111c4188452837b 0x15b4019873903e6) (w 0x1e440bb81850956 0x6340b081a7035e 0xcc0d28a5301ee 0x5840de867082c3)))) (q (q (q (w 0x69c02f8979034a 0x1de20b0c0f7031a 0x228406e418d8066 0x25e427e41a58042) (w 0x69e0198051032e 0x3436a80a90bb5 0x6f61c28994835f 0x1320d0c1a10099)) (q (w 0x112c02641c1888e 0x7b6219804c838b 0x132103c4310099 0xe14026420b886a) (w 0x87e20e838a8437 0xde2113c033044d 0xcc1ba42438066 0x9c6221804c84a3))) (q (q (w 0x1192157c03308c5 0xcc23042b58066 0xafe20e82f4857b 0x102216ec42d0099) (w 0xcc20342df8066 0xbae019837685c3 0x102a0d5c1ab0099 0x10741c442f58066)) (q (w 0xc460198834860b 0x13218fc0331159 0xcc46943399152 0xd5601984fc86a7) (w 0x12aa1b3c5210099 0xcc3b0436f8066 0xdd601984c286e7 0x14721bbc0330f7d))))) (q (q (q (q (w 0xcc3c343798066 0xe16019848286ff 0x25021c4c0331261 0x2364026438b8066) (w 0xf3e30f804c874b 0x235a1eac9630099 0xcc0f443d7883a 0x3b601980ec83d3)) (q (w 0x1321ecc9a70099 0xcc3b243e98fba 0xffe019876e87eb 0x27da203c03312d5) (w 0x113402644098066 0x103601984a68817 0x13220bc86d0099 0x231c02644258aae))) (q (q (w 0x10b6499804c8857 0x132217c9050099 0x143402644318ee2 0x10d655b804c8867) (w 0xc0221bc9770099 0xcc15b43018066 0x10e6019854c856f 0x1f02221c0330eb1)) (q (w 0xcc42544458066 0xc260198308888f 0x132225c0330ecd 0xb5c026402b8056) (w 0x476019811c85af 0x1162226c41d0c0d 0xcc3c944538066 0x118620e878e88b3)))) (q (q (q (w 0x132231c0330a51 0x294c02644659142 0x11a60198acc88cf 0x23fa0f5c03303d5) (w 0xcc108447f8066 0x120644a804c8423 0x132241c62d0099 0x2aec02644878fe2)) (q (w 0x123e01988988917 0xcea249c033092d 0xcc414433b8066 0x128e01988be892f) (w 0xf6a253c0330b45 0xcc1e443db8066 0x9e613c804c8793 0x132255c41d103d))) (q (q (w 0xcc3f344bb908e 0x135601986248987 0x13226bc0331385 0x265402644db8c7a) (w 0x13b6019894a89c3 0x13be019841d0fe9 0xd227ec9f90099 0xcc1cd4035883a)) (w 0x1b6019806c8737 0x63c41d018d 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,174243681483581441486633759296124379987993),(3,1094503917570875527),(5,83567246057496),(6,1425561),(9,106390194929469434559586381),(10,14942272563558670942214),(13,11677450286),(15,846849518089030855946956030024),(16,1523798),(17,127242025229758921382625287),(18,96768768417927),(19,1139516821147492504),(21,134155586707570),(22,1427387905658448874079619704497101894873956358),(23,127005874454574),(24,87970997739659),(25,129),(26,1053969318680060019),(28,41210997076768326332321879851862974598),(31,284758551601733291994249576486),(33,129205704024239),(34,96768768655499),(35,129207784038539),(38,1982578),(40,516155),(42,103372086485782395685101623),(44,100949475338882491699814414),(46,8671010148973494280327),(50,1121528813869989969),(51,1121530463943147736),(54,29319366003986467389644817),(55,1932160244524965910),(56,117269494288334069109948482),(58,64382089098022985047105672),(59,76171477315288864562929862),(60,139104932602043),(65,8855256894083166822423),(66,127553550098519),(67,124258908258418),(69,116009685147786),(70,116010826260627),(74,40047760311268920864869765440511238286),(75,16980123835),(77,4464548965584940433470),(79,1139547609016713330),(80,15570853990),(89,12282175635),(92,100617059246215),(97,105565397712943),(99,24831221861),(100,103367400738063147178860569),(101,103367622153040725921095702),(102,84122707042446),(104,12885426239),(108,7416487435122425118868),(110,1491030),(112,12987052816778656350240),(116,16913473729),(117,120958695506077),(118,3383355),(124,83572547919905),(128,465525387628749518235464580135478538813474),(135,58035154640940006470066199),(136,12953297049),(137,72844237739893265418879118),(139,1630431714076123171),(142,106394770402076797124223008),(146,139104932937921),(148,1324087980348203014),(149,1324114368627269638),(150,105563317084184),(151,58639802162356030840946826),(154,8671010148973494411327),(156,8486344547653704138899),(160,8539466439743022005193428015923222),(161,842273747377414207),(164,139104932954328),(165,837766848946757770),(167,1116992773615525945),(171,100616052613262),(173,13208332681419566997542),(174,886441541578812005919631360070),(175,9150422813660022513722),(176,1135044011603271713),(177,139104396075234),(178,16980476018),(188,76472675203001115533099033),(190,1581209),(198,508963937866727472),(202,1085497268072161446),(205,1751962931102638098),(206,12281446447),(207,1085463728873414798),(208,12282388594),(210,1990742),(211,5903597677960021606455),(212,9002812801486598889555),(213,102816619585650),(214,133602945056915),(215,95662746558487),(222,136905507037415),(224,16712114290),(226,16980549746),(229,16442654834),(231,7158165463547801387146),(241,12987016787981637378080),(244,34760417753075723381891134),(245,911160140858051893006644412450),(246,134155586650226),(250,106389641527145023645417497),(252,16711688345),(253,1666395090623021115),(256,8892267488468502978702),(259,134155586912370),(260,6711361570),(261,134154512908402),(262,842274297670328455),(264,1072111387911702669827462397966),(265,8560036900521772703815),(266,106389936675052950703570969),(268,1040455772025577647),(269,129208120270962),(271,15705333875),(273,1581239),(274,102266796621887),(275,11806208975238511067168),(279,1085473625417834649),(280,132504104591505),(289,1585320401054597152),(293,14794739153262386675778),(296,1585320401323098144),(305,12322888955985366491143),(306,12064621030353373036610),(307,827042477460455760500823244872),(308,13423403142),(309,12953296953),(310,100067236380735),(311,16979435613),(312,139104933027954),(314,277330306792439746886575341625),(315,1121528814205984944),(316,134155587002482),(317,127558852821201),(319,127008761258150),(321,9298276038364058402992),(322,139104396075184),(323,6493974573458757107846),(324,1121530462466408600),(325,547231159739103878495264227476),(326,128102769434758),(331,38689574240771459292643390),(332,13691871370),(334,1630361895557537869),(335,1504253408134668358),(336,1139547608345755805),(339,14765236257),(340,7564079388915934544008),(341,14832722058),(342,1135039063265132714),(343,1693419988130136120),(344,1121528813870227632),(346,1693419987324829752),(347,206716307021912),(350,1693419988130267192),(351,14228807795),(355,100067236323391),(357,12953264191),(361,1116978476005138519),(363,139104328958066),(365,1139547611298463896),(366,134704335839346),(367,1657386792527724592),(368,1657386792527921200),(369,14295900304),(373,1585320401323032608),(377,1139532215182966941),(378,1657386792259289136),(379,14228807826),(381,139104932528280),(382,1616840100485316630),(383,8855301930079440609313),(384,13873626949019069382712),(386,15436898419),(388,106394622395774242019573792),(389,8892375600152152965314),(390,9187564043223495475352),(392,13872496542212319518776),(393,8154420235271450837128),(394,12618117929805699014681),(399,436899747295903776),(412,1017928977057505394),(413,481939041164967978),(415,1080925488857841736),(422,16644776088),(423,7674741838960152158350),(425,29319698112943136233275424),(426,279253966913945622),(432,30226576990133590396829762),(435,136903292018802),(436,139104932790455),(439,3383358),(441,544999332492329016),(442,3539006),(443,3440702),(444,3407934),(447,3506238),(448,194621209362531),(449,194621209395299),(450,3473470),(451,138548666441817),(452,3948017612972844769342),(453,113652751966364216383438932),(456,247614305093061503704348770338),(457,12618117935304398225478),(459,16711688352),(461,4169256928722756689952),(466,139104932954226),(475,12483526719),(476,704545),(477,67793224181077304597773377133519044633),(478,31435871654542306642878486),(484,12987642818567015628832),(487,134155586928754),(490,136903694671986),(491,9335137998013805961331),(492,124259378307186),(493,396364600662540310),(500,136905574072434),(501,1085494517279621265),(502,129204361674891),(506,436897547735777312),(509,1135039063265132748),(510,1139531664353320983),(511,4243233078742872473638),(513,299615645240530842604924239904),(514,16980345017),(515,522480785270915134),(516,13577312602188029493265),(517,1058473471284674674),(518,436899746759032864),(520,16980476089),(521,1035911484024758359),(522,11437499272096421175318),(523,1597554),(527,16443097184),(530,1139547610493157490),(533,15168323698),(534,139103389048946),(535,139104932823154),(536,1139539913844646002),(537,139103389016178),(538,124256760512626),(539,1139547610694869106),(540,11806208971939372072977),(543,204517015437396),(544,16912957503),(545,284755528881373903497283764246),(546,3579060206902842753046),(547,106394622413788640529014816),(548,4169401058206027333664),(549,36573843430029008950460454),(550,1540294300586934339),(551,819743103312715800),(553,544992735422562360),(554,1139543211641471170),(556,292764765259038737),(557,139104932987114),(558,1121525515402305711),(559,4464621029226359275576),(560,103371643597288691664085014),(561,29319845736440270149992480),(562,12550856818),(563,1532018),(564,12986944727088460570656),(569,1080947480969617497),(570,128653061865561),(571,837753100084912186),(575,292768064398032928),(576,1139547610090717298),(577,16376160370),(578,1121528813870399705),(579,1139547610493419634),(580,76472675203001665288912952),(581,136903694753906),(582,9187564046524177907889),(583,284755528844462396549617623062),(584,1751936541212688390),(585,3800425643785434152982),(586,111829881506892948957519927),(587,3984978655114472964138),(588,1058448728514674830),(589,8855139770254943256638),(590,639039),(591,8296332496021207130562548075782162),(592,27448344610),(593,436897547735752736),(594,133602944950422),(595,32342566113845914806902846),(596,3547439),(597,13651644583309428244530),(598,87971467567197),(599,1058448728581857422),(600,11142315338119512449038),(601,1121496924475826326),(602,3350807),(603,84122707042443),(604,1914087023149891622),(605,6899906522572792053874),(606,13577312602188029632529),(607,86321931640974),(608,14832705692),(609,522480784197009458),(610,3187043),(611,27112800290),(612,3514711),(613,3186983),(614,139104932995265),(615,3350823),(616,12618437700773613142038),(617,2435231451799701569542),(618,34155954825249060804501518),(619,5756032722675941490720),(620,136904768413846),(621,16980344946),(622,102816082616463),(623,139104932790456),(624,16711958642),(625,4464548963385447268384),(626,3449143),(627,11437499272096421175334),(629,3547447),(630,4464634531777159290905),(631,522480783928574002),(632,3187015),(633,15705358563),(634,8356949506672030896337829201444889),(635,53173988191591365120291125953848147992),(637,3547457),(638,1058472918307430514),(639,247615514129579597174357114886),(641,14942313105852063088706),(642,124804368777350),(643,80273610948643),(644,15052993570294320398402),(645,80273610948709),(647,12953321625),(648,1035908187906162790),(649,3579082729848245305369),(650,12618009843414642122777),(651,12483674158),(652,1121528813870317752),(653,3514703),(658,12654745687981574897686),(661,3416411),(664,3514715),(665,1139532215182966880),(671,13577348635934797389872),(672,1080944184179867760),(674,85771705991302),(676,16912752793),(677,8523238031402606968895),(679,1117024664487215270),(680,36574286124865180886564896),(682,34155991763778151360233489),(685,139104597450987),(686,1139531664353321110),(687,8855139765306268303392),(688,32342381650910976496189482),(691,133606435250386),(692,16644776141),(693,1116972981198831736),(695,13355924648408021327914),(696,3481969),(697,35365286531782856464203842),(699,7181434955),(700,3449203),(702,544971292731113504),(707,1053922586415644778),(709,299615645461932311582196629529),(710,7084337934513203847201),(711,136905372786883),(712,7084369463005371957271),(713,1544791853705740358),(714,3416427),(715,1080947479962918993),(716,13208413754460270772294),(717,102816552321087),(718,126456722677824),(719,122408203798455938494070850),(720,1116998272919207993),(723,105563586428961),(734,12987052816778052313120),(778,475421568967067424878857019424),(781,71032915140390865480040511),(784,6862873421734660751393),(785,127558852821209),(791,76469022621574281231319096),(799,9335119983613819355194),(803,22951780374),(807,34088149114895),(815,103371643597287042329468950),(822,8929269093795116753071),(829,136351924822074),(845,93695994050526330417889302),(861,864793393237540897),(867,36573880323514957749043234),(877,16912425049),(888,1040432681274704047),(923,9150665990447110275104),(928,12322934001327489499206),(929,12323542065895017365574),(930,121510599205058),(931,127558852821192),(933,1117019159009239136),(934,2810177),(935,3449209),(936,4888645085047202400040100240490528),(937,111829918476942290041921591),(938,13208386729564038815782),(939,105565331505215),(941,1085464276884332678),(942,103367400792108542871592982),(945,105565331505198),(948,3689727158896883679266),(949,136355548889177),(950,3481959),(953,129205167079599),(954,1540294300922478614),(957,16912744596),(958,108202661326189092844003375),(959,7084198295981418356761),(960,129207784399023),(962,100949475383920686996774982),(964,873801144329126022),(965,105563317993505),(966,279805582297415733728296304662),(968,105565600006207),(970,102266258858047),(972,203417369329699),(974,111829881547431942942285874),(976,36574175493948582075613232),(977,1139543212648366288),(979,1139543212648317130),(980,80273610948694),(981,139104597442794),(982,3514721),(983,13873068541700488462426),(984,3481935),(986,80273610948698),(987,138548264124550),(988,1135039063265132753),(989,80273610948704),(990,837749804301860922),(993,14764908622),(994,3449175),(995,3383639),(997,819735405792378934),(998,1094503917570801798),(999,1040432131183337622),(1000,136351656386614),(1001,2892119),(1002,1116998272918749241),(1003,14315123807345938333762),(1004,108205650081569638345097286),(1005,131947905630289),(1007,1040455770549117063),(1008,105565330866239),(1009,132504104665263),(1010,1932092074401251350),(1012,96218006077579),(1013,34760011924706101771714630),(1014,1135044010932306022),(1015,9002443503568106971187),(1017,109412029908202684592807978),(1020,2941271),(1021,9335137998015013806255),(1022,111230030706492458335535158),(1023,1044962120432017583),(1024,1040432130981970062),(1025,5131994359914411246737367526473750),(1026,15503745190),(1027,73144734849528686549663766),(1028,12550791307),(1029,7084333430913241235519),(1030,80273610948686),(1032,842269899086766219),(1033,1117025214578606256),(1035,102816686727315),(1037,132505715417264),(1038,12953518237),(1040,1134990673343619127),(1041,1139543212648317149),(1042,132502963200105),(1043,12550856851),(1045,105562780581921),(1046,1532089),(1047,1531955),(1049,450396248902615046),(1051,3416435),(1052,864770299802632225),(1053,1053921484755968033),(1054,55616491349509745386061958),(1055,106664910053514),(1056,864774697849143329),(1058,1053947876122378273),(1062,16711688349),(1064,69822365957758153963716671),(1065,2007227),(1066,16980344949),(1067,1139544862318485724),(1068,136905506881689),(1069,1121529914053157080),(1070,1116999922856960055),(1071,13651108582383788974135),(1072,16980345011),(1073,16979501149),(1074,3481963),(1076,1085494517279613073),(1080,1040455772226838663),(1082,1085495067505189009),(1083,7545972555181855351556413193879634),(1084,1080959577744744497),(1085,102816686727334),(1086,11437733460926311882774),(1087,648571678695759951),(1088,3449191),(1090,9150670557827942711496),(1091,16712007896),(1092,100066296062006),(1094,1040428282691068039),(1095,123314123386405015691821122),(1096,8486326530506415587462),(1097,684627416971264024),(1099,9335137998014409965762),(1101,14564253830),(1102,7158178969948368552070),(1103,8486322025257252274310),(1105,120956816359569),(1106,15772115083),(1107,504460889471647778),(1112,2028466290842674116885172300431366),(1113,864786796167815192),(1114,100063276326966),(1115,222109201481812),(1116,1121528813870252208),(1117,139104932790425),(1118,132502963167313),(1120,136903694672038),(1121,1040433231030509718),(1122,1121528813870047398),(1125,86321931649169),(1126,1121530463808970968),(1130,56826525286097205461726660409856114694),(1134,132506990280809),(1135,1040432681274695833),(1136,16980582636),(1138,12618009843415447429145),(1140,100949475365906288218857546),(1141,1532087),(1142,1121528814205984976),(1143,96718234826095207838384153),(1144,199027308986435),(1145,34760233285634986286137366),(1147,124806851911818),(1148,108202698242195238399959087),(1149,1630433372470599754),(1150,12953542813),(1153,2028466291749516073565333873770502),(1156,105563317551137),(1157,16617195862012337906097615151594356742),(1158,16980582493),(1159,9150422813657874776121),(1161,56219515188052594310389774),(1162,284758853980834210783664201807),(1163,136903694680181),(1164,13208337187768711700559),(1165,31133529501159257752748050),(1167,1751929944948400134),(1168,16980475997),(1169,139104597450957),(1170,4243192542499143303190),(1171,103367400792108542938767439),(1172,136355079987412),(1173,5608458770086332391440),(1174,12885418031),(1175,132498466873425),(1178,139104396075228),(1179,4169401060405654708286),(1180,132504104468625),(1181,103375480398456633684475911),(1182,3813882062808260497364484244505153800273215522),(1186,12618036865563303231567),(1187,864786796168028223),(1188,16617195862012337906097615703833329682),(1190,100617260572822),(1191,28724166703),(1192,132502896590993),(1194,12282282134),(1195,131951596798041),(1196,136905572950073),(1197,16107307089),(1198,105559156334617),(1199,1121515617918664857),(1202,139104932921527),(1203,16980582620),(1206,109411734719758510718410799),(1208,136905573990583),(1209,68460353465172287663972965957287526432),(1210,1751936542353670150),(1212,10738581527),(1215,1121530462130856089),(1216,136128068501605072126751667837006543773702),(1217,846820506821127387566534443087),(1219,102816149790859),(1220,105564793995327),(1221,12618090910408166268950),(1222,12618090910408166268998),(1223,837758051913515024),(1224,76473745654662473696542925),(1227,7969682573058819367047),(1228,279805582297415733729571758112),(1229,13356212883732445225039),(1232,972865490711134344),(1233,129205167079563),(1234,15772115119),(1236,864774697379110967),(1238,14564352146),(1239,8633913992245169733770),(1241,1085463728604979342),(1242,14564352151),(1243,7969822190145430036630),(1244,129207784259722),(1246,873796744135131270),(1247,85770027606041),(1248,1040432681274695830),(1250,105563586494497),(1251,1085484072456175761),(1253,8634112156672665083962),(1254,8670987639222433071242),(1255,1040450824424702118),(1256,8634112154473641828406),(1257,139104597213340),(1258,102816284008587),(1259,38690090776630969282052128),(1260,1932087675817869326),(1262,38689205292378635322466321),(1263,16980476083),(1264,32342566145363964701524006),(1265,1932092624492707862),(1266,100615448510550),(1267,100065759912075),(1268,873799495061913738),(1269,9150666051479267565703),(1270,84122774093914),(1271,139104933011682),(1273,12322888959833724805134),(1277,102266795933759),(1281,127008760971415),(1282,106664373141647),(1285,12416393279),(1287,127008760971398),(1291,1058442681200525451),(1292,1058470169058599051),(1295,10738647055),(1296,14832787602),(1299,131947905556497),(1301,106115355648058),(1303,1139543212648366256),(1304,1035927981665935530),(1306,12322906976431257542670),(1308,1053947878135644223),(1309,138551351492671),(1310,1914089222441812010),(1311,138550680338495),(1313,16913014945),(1316,2028466291749516073564784185065478),(1317,87971199041671),(1318,96218006102151),(1319,127008760971407),(1322,1058470169796796554),(1323,1035933479626129471),(1324,87971199082638),(1325,1121530463741853880),(1326,1053944579198673062),(1327,10738704537),(1329,105565330817087),(1330,864791193677455376),(1338,436884901674221593),(1339,1532051),(1343,16644243545),(1344,1121530463808970936),(1345,127555698098265),(1347,83569393999950),(1348,134702523932838),(1350,10470228057),(1354,102816686727318),(1356,106665178382470),(1361,1286297),(1362,129758144512204),(1364,106114617442449),(1365,783679666912608273),(1369,138548129570897),(1370,85771571437649),(1375,12349530259),(1377,129204361453607),(1378,132504104624303),(1379,14027415690),(1383,96768768688143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2075367 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeea001c0330005 0x19c02643bb8066 0x140601989dc80cf 0x1436019841d100d) (w 0x19b20d6c1ad0099 0xcc4eb451d883a 0x149e3e6804c8a43 0xb214bc033052d)) (q (w 0xcc009402d8066 0xce20e80548027 0x13202ac85b0099 0x1294026441d90b2) (w 0x1e003804c894b 0x13201cc0390099 0x27bc026407780ee 0x5860b0804c8a53))) (q (q (w 0x1320d2c1a50099 0x6f4026452d8ace 0x6f60dc8a88809b 0x38a297c0fd0efd) (w 0x2afc30281b701e2 0x14d603180610f76 0x1bac12f84b90709 0x13941bb44b98db2)) (q (w 0x83e10780d08a6f 0xeb229ec1db06a9 0xb3c206454d90fa 0x1840a3889e8aaf) (w 0x87c5074559800a 0x20040988563828e 0xe222b2c061000a 0x4f432e849704de)))) (q (q (q (w 0x19a42b3c0dd05da 0x65417985f48b47 0xfbc49a8823060a 0x14744e841958cb6) (w 0x11e41ad840f0ac2 0x80c0b981b510c2 0x222432a829501e2 0x19a42d18051093a)) (q (w 0x374176813d032a 0x199c12f89e0832b 0x65408f854b13a2 0x3740778669052a) (w 0x12744448655028a 0x159c0cac13d00a2 0xdf451e451d8cd2 0x103c1d44561870a))) (q (q (w 0x15ec26489268acf 0x272c2038423093a 0xc7a211c2ed0d06 0x3f400545a386b6) (w 0x170e16683528b67 0x1a1c33f84490cf1 0x173e0cb83548b8b 0x19a433587850cb9)) (q (w 0x17ce224866a8bd7 0x262c2fec7c506ed 0x181e24880708c03 0x1972307c85506e5) (w 0x21343378343126e 0x16ac2fa89390cd6 0x222407e80fb0cae 0x1744331835b01ee))))) (q (q (q (q (w 0x3fc08886568c3f 0x18962fa86630c3e 0x222404d88bb0cdd 0x17c03982c30e8a) (w 0x198c1ad80dd001a 0x16ac32d82f3007a 0x3dc30f85f50c4a 0x19c401ec5f5054e)) (q (w 0xa9e0c9820a80e7 0x187e1d783bf0ff9 0x19fa312c5210c21 0x60c142462b85d6) (w 0x14404b86828c5b 0x18de198845e8c6b 0x174a13ec27d139d 0x52a31cc5df092a))) (q (q (w 0xdec3d583e5008e 0xd6431c80f5051e 0x14c42bc80a30876 0xdfc1bb83550986) (w 0x113c11685df05da 0x7642e981970446 0x12a403484b08297 0x156c2f383750136)) (q (w 0x17b42d2801b0372 0x52c26681870306 0x174c01e844f02ee 0x23f4111881d045a) (w 0x52e07b812d0bc2 0xd5430081970cf9 0xf96310867e830f 0x3dc028826d1552)))) (q (q (q (w 0xccc33f444f8446 0x13ac1358187082a 0xf4054844f06ea 0xee40a58223012e) (w 0x3f43ba426b86b6 0x252436c44a989a2 0x14c4192835901be 0xdfc38586270992)) (q (w 0xcdc19686fb05da 0xee40a580510666 0x17f4254432586b6 0xee40a58051064a) (w 0xf5a192c26b06b6 0xe2417f869f138e 0x1a444208693126e 0x1a44176825905ff))) (q (q (w 0xf5e07e852f1082 0xdec1bb857903f5 0xaac07a805f139a 0xe24422803100a2) (w 0x1a6417680f90db2 0x28c06283d70df6 0x3dc35d8051064a 0xd8c1b283b90296)) (q (w 0x14f2018c26b06b6 0x1e24136803d021e 0x3dc02d805700be 0x15e07c82030326) (w 0x262445283890e1d 0x22435b889d137a 0xa2453f84a880b7 0x166c41681b50bfa)))))) (q (q (q (q (q (w 0x3d4051805b017a 0x16cc35b86d900ae 0xbb4102820301ee 0x52c018826b12ba) (w 0x14ba018c3b906b6 0x1a6412c833305fe 0xbb401880d10d22 0xee40a5826b12ba)) (q (w 0xc61b2836306b6 0x2a40c34057938a 0x8ac0ec835480b7 0x65c111803d01ee) (w 0x25c05485f700a2 0xc4111803d0772 0xc601885cb00ae 0x4409b8a05142d))) (q (q (w 0x15e3d88384807b 0x102a044c43b054d 0xb0c1fa40c584aa 0x7e176801e81f3) (w 0x17d444481030699 0x6541fb8920826f 0x1d5c1028003134a 0x257c03c80dd0ba2)) (q (w 0x1443388655026e 0x196c03986590c2e 0x372001c6610cc6 0x196430b86650202) (w 0x1f141af835d07ea 0x198c001831f06ee 0xe3308073064e 0x17d444481030695)))) (q (q (q (w 0x1e6001825704a6 0x19c2080c1850561 0x19ac1ad82c31322 0x1974224831f07ea) (w 0x198c00180790ad2 0x802001c32700e6 0x4de2e4807980be 0x64c0cb82030cf1)) (q (w 0x2074505844e8297 0x61e07b820f0b36 0x39e10181b301cd 0x184031858d0f75) (w 0x7ee26f8612832b 0x42c0f882fb1485 0x1f14019866284af 0x88c06e837709ae))) (q (q (w 0x29fc083810d01ee 0x25c12b83b70216 0x44c2a74033820e 0x3c430d854b043e) (w 0xcc521411381de 0x95e2cd84408067 0x1802135c2ed0711 0x1784054884d14fe)) (q (w 0x88c06e86fb0cc6 0xe1c0548600854f 0xa9c33887090bde 0x44412b822301ba) (w 0x95e01986130446 0x1cc32e85f30cc5 0x2a43008708854f 0x29fc2f786710557))))) (q (q (q (q (w 0xcc1cb42ff81ba 0xede28785ca864b 0x29fc1ad803104a1 0x207408884050bc2) (w 0xdbc29c8325076e 0xa9a088c2570066 0x2a420a405b80b6 0xc7a192c6630cfe)) (q (w 0xc9453f835b0062 0x8ac0ec81f1080a 0x444060837709ca 0x25c019822301ba) (w 0xd6c184411184ae 0x8b42028181089e 0x14433f822304da 0x23943e385390182))) (q (q (w 0x27ec17680331112 0x14433f822301ba 0x7c412b80970222 0x1441158a0b0ba6) (w 0xcc12b80970222 0x1a142ad86868067 0x19ec1ad8389126e 0x19fc0f984050372)) (q (w 0x19f417686791416 0x4462e9868d0042 0xd6212bc57906ed 0x2b421e898d1216) (w 0x130c3e2852b01be 0x1441bb837906aa 0xcc4184c19705da 0x18cc0ec81f30e7e)))) (q (q (q (w 0x79433843258e42 0x40c1ad80ea876f 0xedc38b83250c26 0x17bc37387090042) (w 0x87c13d40eb8222 0x9ee1df82851172 0x17a422484a1111d 0x14e40bb846904f6)) (q (w 0x17342f1836f08fe 0x17542f085df0bae 0x14401081d9025a 0x3ac088803303e6) (w 0x139427387d084f7 0x28c028837707b6 0x130414081031342 0x1d1c311811f04b6))) (q (q (w 0x103c10f83a9074e 0x10140dc84110ab6 0xa9a140c1d903ca 0x42402f81a70fa2) (w 0x1440ec81e50322 0x69e0198281001a 0x5be0b783dd0a9d 0x282140c307057d)) (q (w 0x23a126c24d0796 0x93401e83078162 0xe543d5816f0266 0x9ac305403d801a) (w 0x3d4081816f8c06 0x34028802102da 0xc4c49480a0864b 0x1d6c0788a051342))))))) (q (q (q (q (q (q (w 0xe54192895102e2 0x3410f87df06b6 0x3bc071816e8627 0xa1452e83070626) (w 0x6dc1ad8281007a 0x10140dc81b10822 0x8400681a703ca 0x168c244403d80a2)) (q (w 0x17542f08a7f0bda 0xcc13d803d025a 0x3ac088805103b2 0xcc4028831e807b) (w 0x17fc0db88ca81c7 0x1b641ad80e31056 0x8437284050066 0x3ac01e85db03e6))) (q (q (w 0x137a01ec82d0222 0x83c27b40eb864e 0x179c2e885a107de 0x150c14a8a9509f6) (w 0x110c12884630146 0xd6c430411185da 0x29fc10189df0222 0x17742ef85e105f6)) (q (w 0xcc09685db0bde 0xc26f4111807a 0x14e41b78a3b041e 0x259c51d416f84a2) (w 0x1ce20d3c35b06de 0xb0c55987ed10ea 0x14e40f1824312ce 0xe540b7835b034e)))) (q (q (q (w 0x5be00688df0066 0xefc242845d043d 0x5bc38841a78a32 0x3320dbc00d034e) (w 0xa06006827b80be 0x256c2dd817f03d5 0x28c4c6825d0502 0xdbc30087c50ada)) (q (w 0x189c3f0869906ee 0x374019839502de 0x340d3845711be 0x112437d416f836e) (w 0xcc0db816f14c6 0x7ea0b7c00d11be 0x6320dbc10914be 0x1a5c38185b902fe))) (q (q (w 0x20bc26141fb94c6 0xc1e2288a3a85f7 0x7ec176843b05f5 0xc1c06e83af12b6) (w 0xc9c2378471036e 0x69c46f803302de 0x1144373416f801a 0x11bc19383f485f7)) (q (w 0xbee24e8a2705f6 0x1b9c47083f308b5 0xbec2da81b712be 0x69c0b786ab0db2) (w 0x168c23d416f801a 0x1b9c42981a7893a 0x37436c86e50662 0x261c3ef856a85f7))))) (q (q (q (q (w 0xc1e1d7840f056a 0x96c06c80a30645 0x1d3c18383a70e8e 0x94429c853b0f8e) (w 0x36600688df01ba 0x1c1c398820f04d5 0xcc06c83310fa2 0x237c0b782fb01ba)) (q (w 0x1c3a06cc21f001a 0x36437d87e104d6 0xd6c10181a30366 0xcc429847b08f2) (w 0x237c0b782fb01ba 0x2741a440d9801a 0xa42a480d301b6 0x2d40998871075a))) (q (q (w 0x1d2014c00d043e 0x5b415f80cd0eb6 0x68c102808f02ce 0x283c3db80b10126) (w 0x340b788090052 0x21743e54029843e 0x159c3ef40758022 0x80c0d180750266)) (q (w 0xa442980d908f2 0x5bc46f88090066 0x344d2821f001a 0x4cc24c821e8053) (w 0x3203ac06313d6 0x93454c408f934a 0xe540b7802900ea 0x1b4a014c00d1012)))) (q (q (q (w 0x93c12683f711c2 0x344048a590022 0xe5409984dd01ee 0x280c07a4075801a) (w 0x3dc10f8075149e 0x297a03ac08f0052 0x1f7c2a2408f81ee 0x169c02f818514b2)) (q (w 0x1d44d2821f011e 0x34404802901ee 0xa601e80330222 0x232a03ac5370391) (w 0xebc0fd408f8132 0x1c1c19384710a32 0xb3c41c852107ea 0x25e40e440938b72))) (q (q (w 0x17c0cb89b3023e 0x1c1a04ec37709ca 0x11242908327036e 0x105206cc6fb0dae) (w 0x36406680a30442 0x139404e87030fb6 0x1e44084805f06ee 0xcc34b86fb0042)) (q (w 0x237c33080290cfa 0x24c060803d001a 0x237c3c886d70df6 0x84019803d001a) (w 0x1d4a049c0c10052 0x17dc2fa8611122e 0x135c2bc83270662 0x237c3c8860506ee)))))) (q (q (q (q (q (w 0x24c019803d001a 0x3dc06080290042 0x146430640d98206 0x15b4193832f03d6) (w 0xdbc26b857d0c4a 0x17c42fa8ab5072a 0x5dc01087910bf2 0x6442ad870e82df)) (q (w 0x68e23c83e7092e 0x68c0f5c43b0985 0x95c24a41a38db2 0xbb40fe81a283f7) (w 0x198c3c88717032e 0x24c33f803d11be 0x3406080290042 0x28c03a41a38066))) (q (q (w 0x5ac2828a0e83fb 0x7f2101c06300c2 0x7f60ba80f5023e 0xf400688df02dd) (w 0x169c0d180c10052 0x9f4020416f8066 0x80c04880d701a6 0x3403180f302d6)) (q (w 0x65c0b781fd0083 0xf400688df0f22 0x36406080290066 0x262c3e980e082d7) (w 0x5be039866f0fa2 0x11c41b7856d0c3d 0x10407a80a302de 0xa401080330f22)))) (q (q (q (w 0xb3c00180d90126 0x3446f85ab0cba 0x17d40d180c1007a 0xf400688df02d6) (w 0x155c33c40418182 0x12b433985ad01fe 0x1e440d180410bee 0xcc01e800d11be)) (q (w 0x10606c80c10052 0x5ae40285630021 0x68e006816901e9 0x68c05880b502d5) (w 0x364006804102ce 0x68e06c8a5e8083 0xc4c581970a49 0x65c03a41fd864e))) (q (q (w 0x80e3c885f500eb 0x5bc15382c30401 0x6dc03a86630fa2 0x1e440fe82030346) (w 0x28c04980210066 0xf446f802901de 0x2d40b5811f0182 0x1d600680b101e6)) (q (w 0xc9c33d88bb0d19 0x1e4405180750c02 0xcc01e800d11be 0x30401480210126) (w 0x36c012828c80eb 0x6dc23880d90082 0x96060803d001a 0x4404882d30c09))))) (q (q (q (q (w 0x36c14680a10fd2 0x341ca80d901ae 0x3040148021007a 0x36a0b5c075004a) (w 0x5cc02081090076 0xf400680630266 0x135c302416f8182 0x4404881a38b4e)) (q (w 0x36c3f4828d0142 0xe5406c816b01ae 0xf400688df0f22 0x5bc06080290066) (w 0x1d4006827b00ea 0x34c14683aa8143 0x12fc048805f02da 0x68a069c00d0206))) (q (q (w 0x284193827b0f22 0x304014803d11be 0x35e00680750066 0x35c3f480d30a09) (w 0x36407a816d149e 0x28403a889b04f6 0x1d6060803d001a 0x5cc02081091499)) (q (w 0x3403a80630266 0x18c099817480eb 0x17d40a785ce8143 0x17dc0fe81b70bf2) (w 0x1802069c0210f22 0x14ac1bc40d7864e 0x394147835b06b2 0x6dc12680110096)))) (q (q (q (w 0x42401082ed01ae 0x2640068171030a 0x33405180b101a6 0x5d40b8811f0082) (w 0xf446f8791072a 0x30401480930066 0x12e00680750142 0x17fa049c0f114bd)) (q (w 0x962058c7910abe 0x3361a4858f0562 0xc9c18780b11036 0x181419880b081a7) (w 0x9406d875b0c22 0x20f404985a701a6 0x17c07880f30082 0x8403a80a10096))) (q (q (w 0x3401e802911be 0x2c2012c0330182 0x11dc2e24041951a 0xefc042404b8cfe) (w 0x221a049c0dd14fe 0x2a1c36c40a1877e 0xebc0ec8a828163 0x15b40bf84bd08fe)) (q (w 0x30c01740d386de 0x30e49585ba805f 0x34c4a381311181 0x2844ab80b10186) (w 0x35e017878b14fe 0x1140d8883f03ad 0x4c440281310de2 0x3664758020808b)))))))) (q (q (q (q (q (q (q (w 0x16ec38a81e108b1 0x14c10840db8bc2 0x143436c85bb0146 0x256c43c837507ea) (w 0x180435940e582aa 0xf040e984550146 0x47420d8861080a 0xc7c29c82c306b6)) (q (w 0x28406d836f07ea 0xbc3c5892d01ca 0x2aac2d440db81ae 0x218c2a8411d808a) (w 0x190c328861503c2 0x9402288b30ca6 0x6a0b5c033005e 0x1e2c08e816b008a))) (q (q (w 0x5ca08ec033004a 0x47432281310a6a 0x1141b48652823b 0x36406b80db023a) (w 0x214206bc033004a 0x1e442cd80f101de 0xefc4ad83f481b7 0x36c012878b110e)) (q (w 0x175208ec03301ae 0x30c199847301a6 0x3743c580930162 0x169416783f48187) (w 0x5be1ad880282d7 0xbb405485c90886 0x16e42e385ab0b5e 0x168406e816b0a02)))) (q (q (q (w 0x38c0b786e682d7 0x1b9433c82ed0152 0x1a4c2ed865d05f6 0x4742d0816b0dae) (w 0x374012878b0186 0x38e01980d701b6 0x198c05486010df5 0x255a08ec5e101ba)) (q (w 0x16ec08e809301a6 0x36c07186990db2 0x35c01980250f16 0x16ec0ed84588127) (w 0x1e2c34c85e10cc6 0x171c0bc85ae81a7 0xd6c2e488b90b4a 0xc7c161895b059e))) (q (q (w 0x10e2071c78b07ea 0x6bc0ed898b0e9a 0x1a4c2ed865d0b6a 0x34c06180e30dae) (w 0x37404987630eae 0xcc012878b01ae 0xb0c45c895a8127 0x34e10783f48187)) (q (w 0x1e2c001820f023a 0xd3406183270066 0x332061c0250126 0x33640d88b905c6) (w 0x259206bc0e50035 0x16a43268555075e 0x21e406b892d0ca6 0x30c01780cd008a))))) (q (q (q (q (w 0xd3419380330f16 0x39206bc0250126 0x11406b86451312 0xd34061802f019a) (w 0x943c58093064e 0x28c10840458066 0x47402983750c02 0x1bec34c86d90b76)) (q (w 0x99400f40538f16 0xb541ae844d018e 0x13242bc82cf05b2 0x253c1bb83f5063e) (w 0x263415c8210803f 0x7c26480a30b6a 0x253c1ba83f50c02 0x16e2049c02f072a))) (q (q (w 0x24c36b85df00da 0x24e029878b005e 0x198434b8a750bbd 0x169447285aa8187) (w 0xbb44a7801f0992 0xe5402980930186 0x1b436a401f8f16 0x1a5437585dd0b6e)) (q (w 0x29fa029c033004a 0x14c00f83270142 0xcc0128155031e 0x64200fc04502ee) (w 0xcc1938a7f0142 0x1bca029c045004a 0x1e2c37586d50892 0x1b60198053004a)))) (q (q (q (w 0x4c43e282130191 0x4741bb83af08fe 0x63437d86990bc2 0x89a049c78b0892) (w 0x28627d89c103b2 0x123c2a180a30106 0x1c0c2f486a10486 0x28432e40c98e22)) (q (w 0x123c06985430146 0x1b6434985db0486 0x1b406480930dae 0xcc012878b12b6) (w 0x7c00d804502ee 0x69c373406d80a6 0x24e36c8131037a 0x76c472874d044d))) (q (q (w 0x176c17680930cba 0x1e2c36b86d90d26 0x14c0bb8033004a 0x24e022801f0036) (w 0x2a0400184511041 0x11fc0ec85a10a32 0x1644167848e8143 0x28434b85d50b5e)) (q (w 0x27a2050c78b023a 0x32609888050aca 0xbc06481d908fd 0x943c580930142) (w 0x1b402981770066 0x7e022801f0036 0x7e00f80d901b9 0x230c05e88f7141d)))))) (q (q (q (q (q (w 0x4c41f6880513d2 0x1140c48035806a 0x14740c840538066 0x3bc09a854b02ea) (w 0x28ec531888901e2 0x24b402987630f22 0xcc022801f041e 0x61422d8112803f)) (q (w 0x222406d861b020a 0xcc10787911476 0x11600f805f004a 0x14e02e850514a9) (w 0x27ac02ec24d0021 0x29dc029821f08b6 0x7c0c283951012 0x139427385d280a7))) (q (q (w 0x153c1bb805b023e 0x37453f82a7043e 0x3dc082804080b7 0x1064e2804080db) (w 0xcc029806d01e9 0x7c0c2805f004a 0x59c1a783ac80a7 0x1b60c282ad0f72)) (q (w 0x3d2025c6bb0095 0x7c049c05f020a 0x172029c0530c26 0x12bc3098a7708b6) (w 0x17602f80411022 0x16842fb853709cd 0x101418588868143 0xc341df809507f2)))) (q (q (q (w 0x5c408088b904ee 0x2842fa409590d2 0x24c02f8173023e 0x9400f804500a6) (w 0x163c04a40458066 0x204453b8544812b 0x24c02e8095008a 0xcc1ca8053111a)) (q (w 0x11600f805f004a 0x280a029c88d050d 0x59c0a2805d843e 0x14c0c28041040a) (w 0x3bc00f805f0066 0x172020c025008a 0x1124381405d934a 0x249447986d71082))) (q (q (w 0x3741938003032e 0x21043ed82428127 0x13a449288f30f5a 0x16841538415032e) (w 0x1e4402580dd14fe 0x2860fd8708812b 0x3262e88333054d 0x2540a487170142)) (q (w 0x3741bd83dd0126 0xa82050c7910096 0x2842a7806d04fe 0x20140ba805d02a2) (w 0x279c07780a30066 0x17c0208025008a 0x221a02ec01f030a 0x26e41e1837b0126))))) (q (q (q (q (w 0x114423d845b05e6 0x139434d867080db 0x279c051806d06ee 0x3c0b3811f030a) (w 0x26e2007c133017e 0x168404a805b06f6 0x8143c8804b001e 0xcc0c2805d02ce)) (q (w 0x1144f380a3003e 0x3bc0298041004a 0x7c012805f008a 0x1060648662801f) (w 0x20c38b83270891 0xb6c237810f035e 0x1d4c1bd843b0282 0x7644d482ed092a))) (q (q (w 0x1040cb83770af2 0x3c3ab804b01ba 0x20a022c033004a 0xd5408785910736) (w 0x1d8c0258197008a 0xcc00787570082 0x1a62022c02501ba 0x76c025c2ed11ca)) (q (w 0x12c34b40539352 0x27141ad80e68097 0x22c4477835901ee 0x2c419b832d12ae) (w 0x253c29882ed0c02 0x66408c837509f6 0x2a40e3812106aa 0x374020837709ca)))) (q (q (q (w 0x21040fa870280b7 0x12c02d86d70df6 0x104022811100a6 0x13243d68579018e) (w 0x374012894f06ee 0xcc00787570ec6 0x5dc032850c8083 0x1bec42080c30666)) (q (w 0x214300404581ba 0x374054804501ba 0x7aa022c3bf0eae 0x174c54082ed032e) (w 0x11401e80290bbe 0x3c3ab80dd004a 0x221a022c0410066 0x1041df80450006))) (q (q (w 0x1062d181788007 0x195c03986630cde 0x1ebc21088e4808b 0xd54264874f0df6) (w 0x29fc4a783770c02 0x1d8c06e80450152 0x1162d08a7f0eae 0x174c2f6862f0611)) (q (w 0x177c2e685e30ba2 0x37401485d50bb6 0xc17f85a114fe 0x94019800f0eae) (w 0x1d5c00182ff008a 0xe0128033001e 0x1b6437280fd0081 0x1b3c1f58454801f))))))) (q (q (q (q (q (q (w 0x10623f817902ee 0xebc42b821f074d 0x1c541b984530876 0x242a022c04101fa) (w 0xd6431387150622 0x1141ad8031063e 0x263405380a504b6 0xddc3a782ed0c02)) (q (w 0x144c1ad8040808b 0x10602286fb1082 0x1c52022c1790e6d 0x11602280fd0c1e) (w 0xc418f839b0e21 0x1324020804506b6 0x106007894f0a62 0x144c009835d0721))) (q (q (w 0x1c5431886cd131a 0x3c02081e10e0e 0x13243d68579018e 0x10653f894f06ee) (w 0xdbc1cd80f912e5 0x1cfc0f0871701fa 0x13d2020ca7f0082 0x1bcc1b783f50586)) (q (w 0xee436a86f70892 0x10653f80410dd6 0xc7c1ad89670df1 0x79c28c40458772) (w 0x21da025c3270b2e 0x10341338351052a 0x160426284f10096 0xd0419e824b0fae)))) (q (q (q (w 0x1eb42bc8469008a 0xe544a783770a36 0x1bac37686ad08ae 0x10437486d50772) (w 0x9400f8003005e 0x6ec3bd40458066 0x259426c8a8101de 0x5540c583bf03ce)) (q (w 0x7c001802f0082 0xc32029c033004a 0x107c237405b83ce 0x1f6a02ec3270666) (w 0x1dd425483f50c02 0xb6c451861280cb 0x74c0da81b30512 0x55402e80650146))) (q (q (w 0x14c02d894f0992 0xbc02081e7008a 0xc0198025003e 0xd601a8002803f) (w 0x18041ad83fd0bdd 0x3ac1e4404184a2 0x14e40208a7f0096 0x177c2ee85d301da)) (q (w 0xf4014812d0bc2 0x94019801b003e 0x1e5200fc0350006 0x7c001802f11d6) (w 0x130a001c0350066 0xb3c121401f85da 0x16b424e867f07ca 0xcc4201402580a2))))) (q (q (q (q (w 0x1f941bf402983ba 0xf636d873e806b 0x7fc0cd404188f6 0xd640e4808100e2) (w 0xdd419d853109d6 0xb9404f404586fe 0xd5426481930642 0x198a025c0a906fe)) (q (w 0x1bac2f0804b03ce 0x11ac0ec832712be 0x14413886b7084a 0x14e21783a50566) (w 0x1adc02983c30a65 0x1b42029c42f0cfe 0x4fc19d405b812e 0x14411d82370a2e))) (q (q (w 0xb04354405d8cea 0x146c09e8171009e 0x8dc11a837f0676 0x1740c180510476) (w 0xb02032c05b0cea 0xcec28d813d159e 0x8ec11b823506fe 0x15f447686cc80db)) (q (w 0x23c4161806907ce 0x146c2ca82c10576 0x8dc11a837f06f2 0x194107868f079a) (w 0x1b40bb81850b62 0x175a041c065041e 0x56400686b514ea 0x253c19d851b0582)))) (q (q (q (w 0x1a3c11d8237046a 0x20c0df8763041e 0xa12032c6a900ca 0x20e0ee822702ee) (w 0x21611c823b10bd 0xd641ad84db0da1 0xcc418e851f0a56 0x8dc11a84e10d9a)) (q (w 0x1ab435a86b10472 0x19603286c10436 0x192042c2570109 0x1e8c36840658006) (w 0xaec1cc82c3075e 0x24e29187b10eda 0x8ec11b82350c8e 0x24a04ac0650d7a))) (q (q (w 0x24e11d8237046a 0x1ad4198841d0d99 0x8e4049831d064e 0x25405485d7046a) (w 0x19435e86ad0d52 0x1b42042c0850127 0xc1404286750ff6 0xe12042c0650126)) (q (w 0x2561d080938eda 0x18ec09182350476 0x21603286bd010a 0x18ea04ac1230129) (w 0x14410b8675134a 0x1440364085810a 0x1b040c1805b0cea 0x24bc1e9406d810a)))))) (q (q (q (q (q (w 0x1ec443283990576 0x8d41bb83851102 0x1b4107823b046e 0x21436080650d7a) (w 0x85c04a406d8d52 0x19435e806d0c76 0x1ad2032c23b046a 0x8d41c9406d8e82)) (q (w 0x121c36840858472 0x8d428d806c812b 0x1aa403286c5046e 0x19d402d820e80cb) (w 0x10a202dc37f00a2 0x16a036c19304ae 0x119432c405b80ca 0xefc04a406580b6))) (q (q (w 0x1f1404286b4812b 0x1b34356805106ee 0x25404fc0650cea 0x1f3c232814c812b) (w 0x209c02e40a18342 0x11ec4da8a210f9e 0x2540d081c50416 0x16c32c84310d82)) (q (w 0x247c2bf405d8da2 0x1db42c4839d0716 0xcc404285230f8e 0x924000823b046a) (w 0x8d42c9409580b6 0x25fc2eb40bf8476 0x16c32c83270666 0x30c05f88d48187)))) (q (q (q (w 0xebc04a86cd04e2 0x187435c8247046a 0x1af435882450002 0xf641e7409580ba) (w 0x9c444b84f3017f 0x8cc04a809f090e 0x1ad40aa86ad00ba 0x17636881c51246)) (q (w 0x21436682710185 0x1ad44a784c911aa 0x1ab402e863b0da2 0x187435c8247046a) (w 0x196411182450002 0xd4a000c6b100b6 0x1ad416685b30666 0x88c3478237046a))) (q (q (w 0x4362805b0cb2 0x40c0ab40018bae 0x1aa42fd86ad0002 0x15a000c05b0cb2) (w 0x402782c100a2 0x19d411b82350d52 0x17f418e400180ca 0x15e3568239046a)) (q (w 0x175c05b806d0965 0x15c19883330d9a 0x16c32c82390476 0x19d2000c0010d5a) (w 0x1ad4000805111d6 0x12ca000c05b0cb2 0x10ec4ac4057836a 0x16e26183550c02))))) (q (q (q (q (w 0xad202ec9c70831 0x29fc2894065914e 0x21615585ee80db 0x88c096806d0d4d) (w 0xc41dc808500e6 0xc61ad8a7f063e 0x1a1a036c343063d 0x174c34586830b16)) (q (w 0x14424e867f0caa 0xd7c1ae8572810b 0x12841dd40958002 0x1c9204fc00101fa) (w 0x1b84381800303d2 0x326505822e8187 0x27ea066c25f0a29 0x174c06e80a91316))) (q (q (w 0x1334064815f0caa 0xb9410540d380a2 0x3744728ac5038a 0x195406485d301a6) (w 0x1f4c01240d380a2 0x32433f815f01a6 0x88c0288231099a 0xc23340258882)) (q (w 0x1f8c0f889a50506 0x960c18025012e 0x9b41638027147d 0x961118025044a) (w 0x5dc0c084090b59 0x940288687093a 0x21607b8084804f 0x11ec07b835b0c55)))) (q (q (q (w 0x3260288451072e 0x1a2c18a817d0ba5 0x15d43e387ad0192 0x16b416886550ada) (w 0x37431a825f0302 0x1443438003093a 0x88c04b8225004a 0xf9c470868a8193)) (q (w 0x32401382df0762 0x5dc0c085ad05a2 0x940288687093a 0x25c11280030c6a) (w 0x7c404240278446 0x9c114822d1416 0x88c04b80250006 0x180a042c441004f))) (q (q (w 0x17bc38b80a9091e 0x42c083895b0ce2 0x2142cd80f7021a 0x9411180dd004e) (w 0x166c04b8a42804f 0x32622080858446 0x34e02880851455 0xae10d81c50055)) (q (w 0x2a43c681870bed 0x1a1c2e9865501ba 0x14433f8477004a 0x21604282230596) (w 0x21431a802b05ad 0x34c1158027004a 0x1aec3c640258192 0x9e01280510cfe))))))))) (q (q (q (q (q (q (q (q (w 0xe641cf8ac31395 0x251412f85230eda 0xd9c00182ed0d06 0xc9c0e7867d135a) (w 0xda40f38abf075e 0x3443ca849d12ca 0x14432a80210cee 0xa1a015c025041e)) (q (w 0x2dc0138687030a 0x17c07a80a3017a 0x3443ca89130b5a 0x1104015867b0d16) (w 0x83c02886550042 0x2541574027804a 0x111429c8589042a 0x174c48786bb0f8e))) (q (q (w 0x34405180b70646 0x19fc345867d0d02 0x97c220802b0cf6 0x14432a80210d06) (w 0x3d424e8025041e 0x1443418027009e 0x11ec510820a804f 0x4c40d681c50342)) (q (w 0x19540688795004e 0x1104012820f00a2 0xe6421e86c6804f 0x97c30c89cb0846) (w 0xbb44a285230eda 0x40288683093a 0xbd410e8998810b 0x9406882cd0762)))) (q (q (q (w 0x12744a285230ae2 0x1a1c0b18084812b 0x1f1c29c8013012a 0xbb41828683128a) (w 0x19fc33d80270006 0x19f4220802b0d16 0x9e028849d0042 0x90c167898f0bed)) (q (w 0x249c3e385390cfe 0x1a0c01380f7093a 0xae028867d00a2 0x1102042c0510cf5) (w 0xac193808506d2 0x9410786550042 0x6840e9402b80a2 0x14432a802b010b))) (q (q (w 0x9c0778025041e 0x94107865503ce 0x18fc279409580a2 0x112c21984110762) (w 0x94107865503b2 0x144345802b0d06 0x19ec220825f010a 0x127408f80ef0042)) (q (w 0x19540158683004e 0x14404a8025041e 0xac07789548057 0x83c0288655004e) (w 0x284400402b804a 0x195427e80f101de 0xac013820f00a2 0xc01280d10f2a))))) (q (q (q (q (w 0xae23280278056 0x146013800308c9 0xfc32588a5004d 0x1924320864305da) (w 0x64c012849d125a 0x1600280511122 0x154c26489470645 0x268c325837d0742)) (q (w 0x1405180b7039a 0x1924320825f004e 0x12740288025125a 0x8344054005823e) (w 0x21ec0128027000a 0x4e2002c02b004e 0x14401380050176 0xfc17686b2800b))) (q (q (w 0x47c0c981ab0b0e 0x2435786bf0086 0x50c09781d503a6 0x1440b8051093a) (w 0x1fe43ae4009804e 0x97c1be86b30742 0x14440e785870672 0x205c24e808b13ca)) (q (w 0x13cc08f80bd0146 0x73401380050ee6 0x9c4ea80510012 0x1600481cd000a) (w 0x16002887b004d 0x16002882d004d 0x1f42004c467004d 0xae0128005041e)))) (q (q (q (w 0x29944a8851d0859 0x170c1a9866b059e 0x1cc52b84f304be 0xa543f0802b01ba) (w 0x19c43ab89a51472 0x83c330849d004e 0x22015c005004a 0x1faa015c02b0006)) (q (w 0xa5448a825f04de 0x26940018a3914ae 0x1d5c06e849d0012 0x83c00286710cc2) (w 0x1742004c027004a 0xc9c3f083331176 0x374338802b0012 0x16012820f000a))) (q (q (w 0x1ca402d897500e1 0xc6c33387190c52 0xdac14b84a704c2 0xbb419783310712) (w 0x1da2004c0050002 0x3fc2bd87ad08d2 0x6dc21d85bf084e 0x1a0c0f9819708de)) (q (w 0x1c8c394855914aa 0x1a742f287190c52 0x374001830505da 0xdac15d40258002) (w 0x1e64458402786b2 0x20dc3d880c7004e 0xe1405580ad0a56 0x9412f803506f2)))))) (q (q (q (q (q (w 0xccc1978331064e 0xc00482ed0652 0x2ba012c00501ba 0x7c167826300fe) (w 0x142421d85ab096a 0x7cc234846f036e 0xe141b787b10a72 0x1744333825f006a)) (q (w 0x9433280730fa2 0xcbc19382ed0006 0x1406e83290666 0x2604094401f8002) (w 0xe0c1d08115003a 0x142428184cf0a8e 0x4148829504be 0xe3c1c68398804b))) (q (q (w 0x22043d88027004a 0xddc1c280350a56 0x97c194832f06f2 0x7c06e8155000a) (w 0xae1d78886804b 0x37412f837b0732 0xfa40da8086807f 0x141bb8881007e)) (q (w 0x64c48d81c8807f 0x41bb84e5010e 0x193c23f4043800a 0x1d04160846904ea) (w 0xe8409388b1005a 0x18c4021837b0732 0xfc33786a50e3e 0xdbc44087b10a72)))) (q (q (q (w 0xbbc18c8377070a 0xc9c12f802505ca 0x374194832f0662 0x960008005003e) (w 0x7b41e780390189 0x1b3c10d80070396 0x112016c0dd0662 0x131426583810256)) (q (w 0x9c03882610636 0xa5438f832f0712 0x1ec41bc852b0e62 0x140008331070a) (w 0x25441c0899a8073 0xb3c28185c70a8e 0xc5c14b8743058a 0xe142ca87b10072))) (q (q (w 0xb4398829506f2 0x55433787290e3e 0x374194832f0662 0x140008025003e) (w 0x76400c81c6805b 0x256c23981b709fe 0xaec16082c500aa 0xc6419783270e82)) (q (w 0x3741bb84e5062e 0x1543964019800a 0xf0c1794039859a 0x182c01fc487085e) (w 0x1b0c01c840d02c2 0x10e002829506a2 0x15438d80190bd5 0x165408b80430e82))))) (q (q (q (q (w 0x37418b832706f2 0x141c287b1000a 0x10bc20e83c88033 0xe241ad836d06d6) (w 0x141b78539064e 0xd6c21787328087 0xbac01f8160808b 0x1b0c01c860b008a)) (q (w 0x641b785390086 0x7c0168005064e 0xe620e85e48033 0x37419983270032) (w 0x6600f802d004a 0xb400c804d0071 0xc9c199801f004a 0xe9438b401981ba))) (q (q (w 0xe640d482fc803f 0x11bc1d780a90362 0x70444385e106f6 0x374331841d09c2) (w 0x374026870d04be 0xb61388716804b 0xe627981c100cd 0x12f40ba805f0b75)) (q (w 0x23341d783a30e22 0x15bc09e802d08d6 0x1c5a016c70f06f6 0x15c401c802d0a52) (w 0x941bc83850b2a 0x256a012c0050d32 0x28c18d829704f6 0x29fc2a7811f038e)))) (q (q (q (w 0x10ec0f6402d800a 0xebc0e182bd0326 0x21a44d98747023e 0x14272874f00be) (w 0x1a403582268073 0x1ec414a82970582 0x141ba84fb070a 0x96c18d854c807f)) (q (w 0xb401c85bb007e 0xddc272870f0e2a 0x7fc269402d800a 0x98418d83550102) (w 0xc0201cc0050002 0x25442c1876b0802 0xfc14e85bb0b3e 0x15bc09e8039052e))) (q (q (w 0x1c54385815507a6 0xde42ca870f052a 0x1400083770e9e 0x5dc29f876a8073) (w 0x4f41e8817112a2 0x125c15287688087 0xfc02785bb0086 0x1c3412f84a70582)) (q (w 0x1ec401c837b005a 0x1c3c1c282950ae2 0xcac19a870b0c4e 0xb600080050e2a) (w 0x2a942a3829b0b3d 0x41e6837b0706 0x1eec25f86048073 0x2a9402482a90076))))))) (q (q (q (q (q (q (w 0x17c08483df07c2 0x1c5404985988077 0x1daa01fc0050e1a 0xe842cc811f1366) (w 0x1c3412f83771102 0x1c2c01c803b0436 0x17c53f871501ba 0x1e843b54039800a)) (q (w 0x5c44a8825f02ee 0xdec10d83dd0e1a 0xee1f3805f0e2a 0x10ac16e8a210081) (w 0x29fc30284bf086a 0x17c01c803b0083 0xe606e8663005a 0x49c05680370045))) (q (q (w 0xb0404888b101aa 0xe1412f87b10c0a 0x1ec293870d06ee 0x3c44dc87bb02da) (w 0x13c031806101e6 0x104002870b0c4e 0xcac19a8a7f064e 0x374331802d0e2a)) (q (w 0x26dc208803c8047 0x40c25f8011016a 0x29fc35b83270c0a 0xfc442876a806f) (w 0xee563829904a6 0x22043b588dd0731 0x13c0b4837709aa 0x16ec01d83e3006e)))) (q (q (q (w 0xde002870d04be 0xfbc3b5817f0f41 0x97c01b83e7007a 0xdec10d85590e1a) (w 0xb401c85bb0046 0xc9c01287150faa 0x37400c86630d32 0x1c2c31388328047)) (q (w 0x97c01a80ad0156 0x400282ed0e1a 0x6433180230006 0xac1de401981ba) (w 0x1a640ed870d04be 0x37433185e10152 0x141b7856c8047 0xb841f3801e8057))) (q (q (w 0xefc388817b0056 0x8c0018887075e 0x29fc3b183270d32 0x63200fc019001a) (w 0x8e002817b059a 0xefc209809311f1 0x29fc1d7802308e6 0x1406e83330ba2)) (q (w 0x7c19985d5110e 0x643b1800d14fe 0x1b7a00cc0dd064e 0x65c1be86790f02) (w 0xc1436e84ef080e 0x37432e82ed0006 0x1074372401f800a 0x1b940f980b08047))))) (q (q (q (q (w 0xae06e86d90662 0xac237843b003d 0x3419886e50046 0xc9c00c80b10db2) (w 0x22ec384401981ba 0xcc419987070bbe 0xc9c06e80190df6 0x46c0ad86288033)) (q (w 0x104c377401f822a 0xae00283f48047 0xe2438c86290c0d 0xa5428d893b05da) (w 0x132437f898d04ba 0x14377872306fe 0xc6c013402d8002 0x146c176807d005a))) (q (q (w 0x1c3414a837f0a62 0x1439186ff0dde 0x40c50f8a34805b 0x24011836b016e) (w 0x1c34304802d0cbe 0xdfc1c4851b0992 0x1b7437f86ef05da 0x42004c0050e46)) (q (w 0x156408184bf1496 0x23942f2800d0c12 0x1afc1bf80090992 0x1bfc37782ed0cce) (w 0x1caa016c04f000a 0x72201bc30502c6 0x1418f4039800a 0xf600283548077)))) (q (q (q (w 0xdca01fc00506dd 0x1449b4041800a 0x11600283768087 0xdfa024c00506f1) (w 0x141c24051800a 0x16e002838880ab 0xd82031c0050ea1 0x428140678002)) (q (w 0x1c600087d680d7 0x124203dc0010a11 0x424f407d8002 0x20600281e880ff) (w 0xffa00dc0050035 0x142064085800a 0x22e00284e2810f 0x117a000c0010029))) (q (q (w 0x142294015800a 0x24e002849a8123 0x100a04ac0050891 0x1424440a1800a) (w 0x26e002809a8157 0x124a057c00508fd 0x1424b40b1800a 0x2f600284d68177)) (q (w 0x13b2062c0050e6d 0x1427740c9800a 0x34e002817881a3 0x189206ac005052d) (w 0x1401440d7800a 0x36e00286368053 0xd2071c0050971 0x142e24035800a)))))) (q (q (q (q (q (w 0x39e002856081cb 0x3a04ec0050139 0x14153400f800a 0x3b600282aa81d7) (w 0x20a025c0050095 0x140184083800a 0x1b6002806c8063 0x27a077c0050c01)) (q (w 0x14061409f800a 0x104044803c800b 0xbe111802e8113 0x1c2061c03f0a71) (w 0x2344d6407180fa 0x1f61ea836703ce 0x5c2046c1311189 0x11c1f08327091a))) (q (q (w 0x1c240a386e70102 0x1f404683050e56 0x1b4c37c8abf039e 0x1db402a404783ce) (w 0x278a078c755011b 0x32401e80510842 0x142064c1df0152 0x141421540f38992)) (q (w 0x176207cc0110482 0xe401080a900ea 0x1ef40cb804509ca 0x4411e83ad023e) (w 0x27340a940398a0a 0xe432d821900eb 0x4411f823d0a0a 0x141c104403981f2)))) (q (q (q (w 0xe601c81f70a16 0x1ea444983330101 0x203400687b50f76 0x224a080c0390a22) (w 0x343d487bb019a 0x12ec3e580510992 0x1414008823f00ea 0x1aac01c85110202)) (q (w 0x5c46a40758022 0x1b3c06583310b7a 0x1eb423486d30902 0x1ea412f80510992) (w 0x904282850b0a0e 0x1ed401c8511101a 0x32e00886b70022 0xca401380df1161))) (q (q (w 0x1d7400b87bb065e 0x1ea412f808105da 0x132428d850b0a0e 0x5143de80510a62) (w 0x15443287f30d86 0x1444406813d0196 0x4403a87b50072 0xaec1b887ba802f)) (q (w 0x14401a851b06ae 0x20343d4825f0162 0x5c3da80390a22 0x5c07b804f12f2) (w 0x97c4ec8050802f 0xb344f987a8804f 0x8fc28287a70a82 0x1fcc36187b70a22))))) (q (q (q (q (w 0x15428d886501f2 0x1444406813d00a2 0x443da80170072 0x2aa00bc0110d6e) (w 0xb14033403586b6 0x1b404585bd0622 0x3043838a7f03c2 0x1bf401f85890a72)) (q (w 0x6e40d8820a8073 0x156202881c809f 0x1a9c2e480ff0e2d 0x16fc07f870c80cf) (w 0x23c305406d8d3a 0x1d6422869f1076 0x7c4398408b903a 0x19a40ec80330112))) (q (q (w 0x2a423a808b0446 0x14426488e505ca 0x1d411186690772 0x22a019c08f0bce) (w 0x170407d85e703de 0xce30580750066 0x22e01588bd0121 0x29fa035c06b116d)) (q (w 0x23e2f0838708a2 0x97c1cf801d0eb9 0xc2ed80231162 0xca42e685e301be) (w 0x762ee85e1065e 0xd6400e882d08ed 0x11426485311102 0xebc23785e100a2)))) (q (q (q (w 0xc9c53f808f08d6 0xd6c2ee85df05da 0x17841c3808f08f6 0x29fc0478970803b) (w 0x13342cb40c1864e 0x11ec1ad80870032 0x29fc2f08387011e 0x122c09640878182)) (q (w 0x29fc193801d010e 0xc9c1b48386803b 0x7419980dd14fe 0xd6414f8070810f) (w 0x1d7405280a71162 0x1b64001802304be 0xcb419b870b0c4e 0x146c37d82ed003a))) (q (q (w 0x1bac02885310992 0xc9c1ea401d810e 0x62011ca7f003a 0x7419380230916) (w 0x284032401d94fe 0x1674386872903c2 0x8e4c6808104ba 0x8c37d80390d2d)) (q (w 0xfc2c480510992 0x1144408003003e 0x22d44c140398042 0x197c05480390446) (w 0x144264801d0006 0x3c37340398042 0x741118693001f 0x1972032c0390042)))))))) (q (q (q (q (q (w 0xe403286e50192 0x1c3201cc021003a 0x3f4032c6d90102 0x2424001898d0b3a) (w 0x262c3834087803a 0x88c03980a90192 0x740108039010e 0x1be201cc0510992)) (q (w 0x1a5401d81e1006a 0x1b5a01ac6f70dd6 0x74047c98b0cbe 0x132400f80228183) (w 0x220401f858900a2 0x26342ce800f008a 0xd400180510992 0x1c22007c01d0446))) (q (q (w 0x1c1c34b803101a6 0x88c01a800f0df6 0x204333400f803a 0x302011c65d0cc2) (w 0x37400180230152 0x144264801d001e 0x25c0768072801f 0x3c1dc80870446)) (q (w 0x7402884c90072 0xc61ad84da801f 0xea01ac03b0e7e 0x7400780318062) (w 0xb24045833e8073 0x1040bb82a30606 0x2bc050803b0056 0xe435386e703c2)))) (q (q (q (w 0x88c007801d006a 0x1c4410d874a8073 0x1c5c0558a2f04f2 0x2bc1d7843b02ee) (w 0x22e38a80910082 0xb9c19080a70001 0x119433f4001887e 0x128426385850002)) (q (w 0x1bec02880410992 0x1c2c313800f003a 0x1a6438a81e10dd6 0x2c2000c2230072) (w 0xee407b801d12f2 0x17c017869d0d26 0x88c3c5819d0036 0x102c12a83ce8073))) (q (q (w 0x6840d440978436 0x144264870d128a 0x6c1bd896c8143 0x13fa055c7ff074e) (w 0x9cc103837b053a 0x96c18e80d505ca 0x1c3c2bb893b0156 0xebc21d80a1012e)) (q (w 0x10428d84c90b2a 0x189c02880490122 0x19fc36c87150e16 0x78448483b9003a) (w 0x88c01c80fd0e2a 0x3c232800f0002 0x3c00e80348003 0x168440e89be806b))))) (q (q (w 0xc0c035403983b2 0xe4048804104e6 0xfc1518589056e 0x3c00e803b0056) (w 0x58a01ac0350002 0x1bc04440398436 0x77c054804180a2 0x7401a87150cc6)) (q (w 0xd600080dd001e 0x1ca447282e50a59 0x1b9402880b10992 0x1cc054800f003a) (w 0x1ae01a800101ba 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136351724011545),(1,1892467),(2,1080927140004429911),(3,1058472917770231922),(4,128658296430694),(5,83567246057496),(6,1425561),(7,136349643333657),(9,12986944727089064566861),(10,544997684231733304),(11,94018043199622),(12,12886392921),(13,1425454),(14,1245273),(15,1612415116274950179),(16,1523798),(17,8486321992266400063542),(18,5050854839441391964379266050383951),(19,463918595677175822),(20,36574175444400187866800160),(21,53332220182560),(22,8486321992267339669519),(23,15503646784),(24,1139473384397799456),(25,128649974784033),(26,136349642653721),(27,1085496718248534118),(28,1139543212648358002),(29,53332488683552),(30,30790016974870),(31,413),(32,36574212297355938035589142),(33,508960090381549647),(34,420),(35,9298280541963752497327),(36,416),(37,626472919716927443170583044121),(38,136904970133618),(39,14094377074),(40,428),(41,9335174024610324562016),(42,139102986444957),(43,1121531009671831702),(44,100949475338882491699814414),(45,481935743771099215),(46,8892393609601316421777),(49,596758433233301074223644999712),(50,8486020240646207111255),(51,138551351181345),(53,9150643490043307237401),(54,1035933477075992609),(56,30226244885683268952932358),(57,12214255649),(58,128655746220065),(59,76171477301775316633043058),(60,1085481871150940305),(61,1837523629186318408),(62,16711606386),(63,1012735900393213761052850970642),(64,4243215057748501389391),(65,792358098593123057195991621664),(66,517972787932479526),(67,103370241811385470022852633),(69,614089288083741018566859096096),(70,359),(71,12618608837559453409302),(72,66527433523256),(73,1080949678986199128),(74,508960090113040416),(77,544988887400505424),(78,72844237712862868809408567),(79,30226724568587030183034905),(88,463919145969901590),(89,12282175635),(92,100617059246215),(93,486447589735653418),(94,702640713217277984),(95,134155586969714),(97,353),(98,1117024657037000736),(99,24831221861),(104,63779392569394),(107,9150287675433960472608),(108,1499222),(109,4464621029226963460152),(110,1491030),(112,12987052816778656350240),(113,57181517643814),(114,1080966171056357408),(115,517973337956999210),(116,16913473729),(117,131953609867318),(119,517963990832963606),(120,517972787999858726),(121,343),(139,1630431714076123171),(146,139104932937921),(150,105563317084184),(155,9298244495020764954640),(165,63227153539123),(167,1116992773615525945),(174,886441541578812005919631360070),(176,1135044002946228257),(177,139104396075234),(178,16980476018),(190,1581209),(202,864787345521631265),(207,1085463728873414798),(208,12282388594),(210,933974),(224,16712114290),(226,16980549746),(241,12987016787981637378080),(252,16711688345),(256,8892267488468502978702),(269,129208120270962),(273,1581239),(308,13423403142),(312,139104933027954),(316,134155587002482),(320,10268885137),(321,9298276038364058402992),(324,1121530462466408600),(325,547231159739103878495264227476),(336,1139547608345755805),(363,139104328958066),(379,14228807826),(386,15436898419),(459,16711688352),(476,704545),(492,124259378307186),(509,1135039063265132748),(523,1597554),(526,136903694426226),(535,139104932823154),(539,1139547610694869106),(547,106394622413788640529014816),(557,139104932987114),(560,103371643597288691664085014),(562,12550856818),(563,1532018),(577,16376160370),(593,436897547735752736),(594,100615582826610),(597,13651644583309428244530),(603,84122707042443),(607,86321931640974),(612,3514711),(620,136904768413846),(621,16980344946),(633,15705358563),(650,12618009843414642122777),(653,3514703),(684,1058472368484507787),(685,139104597450987),(686,1139531664353321110),(714,3416427),(720,1116998272919207993),(723,105563586428961),(790,1139543212648046767),(815,103371643597287042329468950),(957,16912744596),(958,108202661326189092844003375),(960,129207784399023),(974,111829881547431942942285874),(982,3514721),(987,138548264124550),(993,14764908622),(994,3449175),(1002,1116998272918749241),(1004,108205650081569638345097286),(1015,9002443503568106971187),(1033,1117025214578606256),(1042,132502963200105),(1045,105562780581921),(1046,1532089),(1051,3416435),(1052,864770299802632225),(1072,16980345011),(1087,648571678695759951),(1088,3449191),(1103,8486322025257252274310),(1116,1121528813870252208),(1125,86321931649169),(1138,12618009843415447429145),(1140,100949475365906288218857546),(1141,1532087),(1149,1630433372470599754),(1153,2028466291749516073565333873770502),(1156,105563317551137),(1158,16980582493),(1164,13208337187768711700559),(1181,103375480398456633684475911),(1182,3813882062808260497364484244505153800273215522),(1186,12618036865563303231567),(1190,100617260572822),(1192,132502896590993),(1194,12282282134),(1199,1121515617918664857),(1215,1121530462130856089),(1227,7969682573058819367047),(1234,15772115119),(1239,8633913992245169733770),(1241,1085463728604979342),(1244,129207784259722),(1251,1085484072456175761),(1257,139104597213340),(1270,84122774093914),(1292,1058470169058599051),(1304,1035927981665935530),(1316,2028466291749516073564784185065478),(1318,96218006102151),(1325,1121530463741853880),(1326,1053944579198673062),(1338,436884901674221593),(1344,1121530463808970936),(1361,1286297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2075367 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1ac037c1df0081 0x1cc054800f003a 0x1ae01a800101ba 0x2394009893b1205) (w 0x13243d682950a2a 0x18c402886e50a36 0x1cc00e87070e3e 0x1ac019800101ba)) (q (w 0x3c00e806f006a 0x37401a80730152 0x7402040138002 0x77c06e80a9001e) (w 0xd403980130e2a 0xc2f240018002 0x176c2ee801d0102 0x22040ae400f8bbe))) (q (q (w 0x97c25180450586 0x58c1bd821b0bca 0x11942e980950bd2 0x2c2f085dd003a) (w 0x400785db0baa 0x382009c0010bde 0x18c27c82c30f5a 0x2542f483ef0106)) (q (w 0x2c2f085ed003a 0x42e885db0baa 0x42f780130b42 0x1794046877c8027) (w 0x18b41bd821b0036 0x172a00dc5e902c6 0x6a019c35b00aa 0x7400780330086)))) (q (q (q (w 0x4c11185d10bba 0x42ed80010bc2 0x3a009c0010bde 0x74018401b8002) (w 0x2c2f0801b0063 0x42f780010baa 0x146c264893c8017 0xcc028805b0136)) (q (w 0x176c2ef85ef052a 0x4c2f3800b0bc2 0x178c2e685dd0bda 0x1f4000c01d0002) (w 0xb1416480708017 0x38c38640138056 0xf141a582f90026 0xebc0da8a5b08de))) (q (q (w 0x255426c81d3023e 0x7c05180a5014e 0x220402884c90cbe 0x12441b80c7008a) (w 0x7406c800103ce 0x1b9c1ad855c8027 0x1b64077803b0146 0x79c06c80130dae)) (q (w 0x4e00e80030002 0x37401180a9011d 0x7402884c90026 0x76c02540138006) (w 0xc434c86630037 0xce0008013003a 0xd63538721013d 0x76c19087ef0079))))) (q (q (q (q (w 0x132434c86630152 0xcc01a403d80a2 0xf40248595022e 0x40e0800b009a) (w 0xce00e8013034a 0x1a4c32e801b0dcd 0x2c0d2801d0066 0x22e200dc0010026)) (q (w 0x29d438182c302ee 0x1bec33080950056 0x2c00d86d70d2e 0x6e0098001003a) (w 0x10bc144882d00a5 0xce38b800104e2 0xea005c0130015 0xd6000801d121a))) (q (q (w 0x1b9c029c0a90161 0x15606e872b0ce2 0x6c005801d006a 0x6c01e86fa8037) (w 0x4c06e801d0382 0xca005c00b0002 0x4e005802f01fa 0x136c02581d90511)) (q (w 0x70401e81610037 0x1cc4848001003a 0x2c1dc80030026 0xee407980868027) (w 0x403e802f8016 0x70400e801a8067 0xbc00e80550002 0xee401980730026)))) (q (q (q (w 0x10dc092400b8016 0x2009c0010006 0x4e005801301d2 0x11405487c5011d) (w 0x10bc02a401b8046 0x4c00d803b06b6 0x74005822301ba 0x14c36c401b8002)) (q (w 0x7400d86630e1a 0x4c005822301ba 0x3dc1cb800a8027 0x3c005c0010026) (w 0x178401885ee801f 0x3e005800f025a 0x2c2f080350bdd 0x2c07b83968017))) (q (q (w 0x1f0a000c00f0002 0x30c223400b86b6 0x18425b80f50206 0x1c5c0108001001a) (w 0x58c05b80b30f6e 0x3405c8003060a 0x204384400f8002 0x58c3738013806e)) (q (w 0xc1400780210032 0x19437d400f8006 0x4023800c8037 0x8200ec30502c6) (w 0xc140b186e70026 0x3c001801d0032 0x3e000800d134a 0x2dc50c84b70321)))))) (q (q (q (q (q (w 0x5c4dc40138002 0x2e400080b30026 0x40068003060a 0xec00580d08027) (w 0x6c01f853903c6 0x3940118005032e 0xc00780130032 0x400689a50042)) (q (w 0x25340c9879c8017 0x401083310e62 0x1b9c430894c801f 0x401d808106b6) (w 0x3c02b897e8027 0x20dc0108013064e 0x3e00080b70092 0x79412f837d0fb1))) (q (q (w 0x8400786d70e02 0x405b80451102 0x3e001800b0012 0x47c00080b712a9) (w 0x1c3c386825f010a 0x2c001800f0db2 0x21fa007c8eb0042 0x52c25540138102)) (q (w 0x12441b8013002f 0x42403c40138056 0xac16180130037 0x3400480190046) (w 0x37400580030002 0x20437d4013801e 0x37436c801d8032 0x4c386800f005f)))) (q (q (q (w 0x25400b40138006 0x20dc00c8023000a 0x2c00180130092 0x372005c00f01ba) (w 0x2c001870d003a 0x2e00586d9001e 0x3dc059819501e9 0x400680b70016)) (q (w 0x20ac0408838801f 0x19e4040867c8027 0x3dc01b8013013a 0x6400580730772) (w 0x3400183050f02 0x10a00bc00f0002 0x1b7437f802d00b2 0xa0200ec0510a36))) (q (q (w 0x2c1dc84610146 0x6400180510992 0xa02011c001001e 0x74009802313da) (w 0x642ac8017000a 0xee40018001001a 0x3c200bc00b001e 0x4f408f80e7104a)) (q (w 0x17c4a881851366 0x1fc1d9807a803b 0xe6417882e90526 0x251432f88e9059a) (w 0x132428d801f04be 0xdf4022888100a2 0x7c01186d6803f 0x31c009801d000a))))) (q (q (q (q (w 0x12441b80190012 0xee40018001001a 0x2c00b8075001e 0x1c34007802e800b) (w 0x40be8003000a 0x7940d081d08007 0x1600180010262 0x40f981c11501)) (q (w 0xb0c00d40098006 0x400680d7017a 0xc01c400b8042 0x1400c800a801f) (w 0x4e3028001001a 0x1d405d83e702c9 0x180c3098003001e 0x169c02f819f027a))) (q (q (w 0x400680130bfe 0x1b9c1678136801f 0xac1ad82c309b6 0x408180030076) (w 0x5e55180008027 0x232c033400f801e 0x17e4014860c8037 0x11ea00ec0eb018a)) (q (w 0x7e00181c504f2 0x1dc1fd825304d1 0xc10d8007003e 0x7c14a88fa800f) (w 0x17fc03a860308fa 0x24c00e835b0c26 0x8402485950032 0xa439c401d8c0a)))) (q (q (q (w 0x8e07586a7018a 0x1400380170039 0x160078001001a 0xc00080b70949) (w 0x3e0e2855a800f 0x4ec4d940178006 0x3dc2d38a4d00be 0x760038001001a)) (q (w 0x4a00bc0170c25 0x271a014c0070032 0xf7405a899707b2 0x12fc40980110402) (w 0xc02f819f030a 0xa2008c0010206 0xa6000800d00ce 0x5c04c800f0022))) (q (q (w 0x142ac8003082e 0x3e0038001001a 0x16ec01380690575 0x2644a280111492) (w 0xed4056851b0992 0x10412f8051003a 0x1c3438a808b0122 0x198c3ea86d90df6)) (q (w 0x3c34c86270e16 0x84000800d0ab2 0x640018417000a 0x2c302400f800e) (w 0x140038019003a 0x2c01487168017 0x13cc00f8283030a 0x14000800d001e))))))) (q (q (q (q (w 0x53c06d86108017 0x18142fc860d0c12 0x1c00580050042 0x2d4027828a801f) (w 0x17c25f889f05ee 0xb5c1ee8a310322 0x7c23c836506c6 0x1c00181c509b6)) (q (w 0x4600080990206 0x264010801b0045 0xc20b800f0022 0x2c0028001001a) (w 0x52007c0070032 0x1c3438a87110faa 0x140038019001e 0x16000817d0016))) (q (q (w 0x12dc067845b0ef5 0x644084805f135e 0x11b405f83a314ba 0x7040f9804d0012) (w 0x40068003083a 0xa844e94007800a 0x420e8347068a 0xc00282710906)) (q (w 0x246441540098c26 0x61402e400b80da 0x4c440800a801f 0xdec00c8021008a) (w 0xfc40078009075e 0xf1c4af80bf09e6 0xd1c0e081f308da 0x105c20e8345000e)))) (q (q (w 0x34001800500fa 0x2630280078002 0x2e001807d0009 0xd1c00482a10e2d) (w 0x1b6437d800b004a 0x3400180070d6e 0x140fc80050002 0xc23340018002)) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h55 h59 h61 h62 h79 h84 h90 h95 h111 h123 h125 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2075367 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2871,(R (R Z3950 u14 14) u107 107)⟩,⟨(R u13 (R u1 Z423 1) 13),(R u98 Z1829 98),(R u63 Z3236 63),Z4057⟩,⟨(R (R Z799 u14 14) u15 15),(R u34 Z2131 34),Z3633,(R Z4128 u109 109)⟩,⟨Z1216,Z2512,Z3847,Z1216⟩⟩,⟨⟨(R u1 Z104 1),(R u30 Z1618 30),Z2922,(R Z3993 u103 103)⟩,⟨(R Z507 u66 66),(R u34 Z1911 34),Z3328,Z4075⟩,⟨Z934,(R (R Z2193 u47 47) u59 59),Z3719,(R Z4151 u62 62)⟩,⟨(R u90 Z1265 90),(R (R Z2620 u55 55) u59 59),Z3885,(R u90 Z1265 90)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u98 (R u65 Z1694 65) 98),(R (R Z2991 u26 26) u62 62),(R Z4023 u107 107)⟩,⟨Z565,(R (R Z1984 u47 47) u55 55),Z3489,Z4093⟩,⟨(R (R Z1044 u5 5) u22 22),Z2241,Z3763,(R (R Z1044 u5 5) u22 22)⟩,⟨Z1349,Z2679,Z3913,Z1349⟩⟩,⟨⟨(R u79 Z340 79),Z1764,(R Z3093 u59 59),(R Z4040 u109 109)⟩,⟨(R (R (R u13 (R Z639 u5 5) 13) u14 14) u15 15),(R (R Z2058 u103 103) u112 112),Z3572,(R Z4110 u103 103)⟩,⟨(R Z1153 u55 55),(R (R Z2354 u14 14) u62 62),Z3806,(R Z1153 u55 55)⟩,⟨Z1413,(R (R Z2748 u119 119) u125 125),(R Z3931 u112 112),Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R Z2883 u55 55),(R Z3955 u14 14)⟩,⟨(R u65 Z446 65),(R u98 Z1839 98),(R u63 Z3271 63),Z4062⟩,⟨(R u79 Z808 79),(R u98 Z2151 98),Z3641,(R (R Z4132 u62 62) u109 109)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z2538 u81 81) u114 114),Z3858,(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2938 u59 59) u61 61),Z4005⟩,⟨Z522,(R u98 Z1932 98),Z3339,(R Z4079 u103 103)⟩,⟨(R Z938 u20 20),Z2224,Z3733,Z4156⟩,⟨Z1273,(R (R Z2642 u119 119) u123 123),Z3900,Z1273⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1716 34),Z2997,Z4028⟩,⟨Z575,Z2016,Z3496,Z4097⟩,⟨Z1069,(R (R Z2270 u107 107) u112 112),Z3774,Z1069⟩,⟨(R Z1367 u59 59),(R (R Z2697 u84 84) u114 114),(R Z3917 u62 62),(R Z1367 u59 59)⟩⟩,⟨⟨Z362,(R (R Z1794 u103 103) u107 107),Z3112,Z4045⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),Z2067,Z3578,(R (R Z4114 u107 107) u109 109)⟩,⟨Z1158,(R (R Z2377 u109 109) u112 112),Z3817,Z1158⟩,⟨Z1426,Z2756,Z3936,Z1426⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u63 Z1562 63),Z2901,(R Z3959 u14 14)⟩,⟨Z486,Z1854,Z3317,Z4066⟩,⟨Z815,(R u98 Z2160 98),Z3658,(R Z4137 u112 112)⟩,⟨(R (R Z1234 u84 84) u86 86),(R u34 (R u18 Z2560 18) 34),Z3866,(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1658 u94 94) u128 128),(R (R Z2959 u123 123) u125 125),Z4013⟩,⟨(R u79 Z539 79),(R u98 Z1943 98),Z3375,(R Z4083 u109 109)⟩,⟨Z961,Z2229,Z3739,Z4160⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2652,Z3904,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨Z307,(R u98 Z1732 98),(R u90 Z3004 90),Z4032⟩,⟨Z599,Z2021,Z3517,(R Z4101 u62 62)⟩,⟨(R (R Z1074 u81 81) u86 86),Z2281,Z3789,(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2707,Z3923,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z400 u70 70),(R u34 Z1802 34),(R (R Z3122 u123 123) u128 128),(R Z4049 u62 62)⟩,⟨(R u111 (R u79 Z759 79) 111),Z2080,Z3611,(R Z4119 u107 107)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2453,Z3829,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u90 Z1433 90),Z2782,(R Z3941 u14 14),(R u90 Z1433 90)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1574 u15 15),(R (R Z2909 u119 119) u128 128),Z3985⟩,⟨(R u90 Z497 90),(R (R Z1900 u103 103) u109 109),Z3322,(R Z4070 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2174,Z3684,Z4141⟩,⟨Z1251,(R (R Z2615 u55 55) u59 59),Z3881,Z1251⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R u34 (R u1 Z1668 1) 34),(R (R Z2964 u123 123) u125 125),Z4019⟩,⟨Z546,Z1965,Z3446,Z4087⟩,⟨(R (R Z966 u81 81) u84 84),Z2233,Z3758,(R Z4164 u62 62)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z2670 u20 20),(R Z3908 u109 109),(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z329,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3085,Z4036⟩,⟨Z615,Z2029,Z3540,(R (R Z4105 u103 103) u112 112)⟩,⟨Z1132,(R (R Z2297 u47 47) u61 61),Z3799,Z1132⟩,⟨Z1394,(R (R Z2726 u55 55) u61 61),Z3927,Z1394⟩⟩,⟨⟨Z404,Z1824,(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z4053 u103 103)⟩,⟨Z794,Z2117,Z3618,(R (R Z4123 u62 62) u107 107)⟩,⟨Z1190,(R Z2460 u47 47),Z3837,Z1190⟩,⟨(R u30 Z1452 30),(R (R Z2804 u86 86) u114 114),(R Z3946 u14 14),(R u30 Z1452 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),Z2878,(R (R Z3951 u14 14) u109 109)⟩,⟨(R u13 (R u1 Z424 1) 13),(R u98 Z1836 98),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),Z4059⟩,⟨(R u79 Z804 79),(R u34 Z2134 34),Z3635,(R Z4129 u109 109)⟩,⟨Z1217,Z2513,Z3848,Z1217⟩⟩,⟨⟨Z113,(R u30 Z1620 30),(R (R Z2933 u59 59) u61 61),(R Z3995 u107 107)⟩,⟨Z512,(R u34 Z1916 34),Z3333,Z4076⟩,⟨Z935,(R (R Z2195 u47 47) u59 59),Z3721,Z4153⟩,⟨(R u90 Z1267 90),Z2624,Z3886,(R u90 Z1267 90)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u98 (R u65 Z1695 65) 98),Z2992,(R Z4024 u109 109)⟩,⟨Z571,Z2011,Z3491,Z4094⟩,⟨Z1063,Z2242,Z3764,Z1063⟩,⟨(R Z1363 u59 59),Z2681,Z3914,(R Z1363 u59 59)⟩⟩,⟨⟨(R u79 Z343 79),Z1765,(R Z3094 u59 59),(R Z4041 u112 112)⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R (R Z2059 u103 103) u112 112),Z3574,(R Z4111 u103 103)⟩,⟨(R Z1154 u55 55),Z2374,Z3808,(R Z1154 u55 55)⟩,⟨(R u90 Z1421 90),(R (R Z2750 u119 119) u125 125),Z3932,(R u90 Z1421 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),(R Z2884 u55 55),(R Z3956 u14 14)⟩,⟨(R u65 Z447 65),(R u98 Z1840 98),(R u63 Z3272 63),Z4063⟩,⟨(R u79 Z809 79),(R u98 Z2154 98),Z3642,(R Z4133 u112 112)⟩,⟨(R (R Z1230 u84 84) u86 86),(R (R Z2539 u81 81) u114 114),Z3860,(R (R Z1230 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2947,Z4007⟩,⟨Z528,(R u98 Z1936 98),Z3341,(R Z4080 u103 103)⟩,⟨(R Z940 u20 20),Z2226,Z3735,(R Z4157 u62 62)⟩,⟨Z1274,(R (R Z2645 u119 119) u123 123),Z3901,Z1274⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(R u34 (R Z1729 u2 2) 34),(R u90 Z2998 90),Z4029⟩,⟨Z585,Z2017,Z3498,Z4098⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2271 u107 107) u112 112),Z3784,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1375,(R (R Z2699 u84 84) u114 114),(R Z3918 u14 14),Z1375⟩⟩,⟨⟨Z363,Z1799,(R (R Z3118 u123 123) u128 128),Z4046⟩,⟨(R (R Z723 u70 70) u94 94),Z2070,Z3579,(R (R Z4115 u107 107) u112 112)⟩,⟨Z1161,Z2446,Z3823,Z1161⟩,⟨Z1427,(R (R Z2778 u22 22) u62 62),Z3937,Z1427⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z1566 63),Z2904,(R (R Z3960 u14 14) u62 62)⟩,⟨(R u90 Z488 90),Z1855,Z3318,(R Z4067 u103 103)⟩,⟨(R Z829 u112 112),(R u98 Z2161 98),Z3680,(R Z4138 u112 112)⟩,⟨Z1235,(R u34 (R u18 Z2561 18) 34),Z3868,Z1235⟩⟩,⟨⟨(R u65 Z129 65),Z1659,(R (R Z2960 u123 123) u125 125),(R Z4015 u62 62)⟩,⟨Z541,(R u98 Z1948 98),Z3397,(R Z4084 u109 109)⟩,⟨Z962,Z2230,Z3741,(R Z4161 u62 62)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2653,Z3905,(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨Z310,(R u98 Z1735 98),(R u90 Z3007 90),(R Z4033 u62 62)⟩,⟨Z612,Z2025,Z3524,(R Z4102 u62 62)⟩,⟨(R Z1075 u81 81),(R u13 Z2283 13),Z3791,(R Z1075 u81 81)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2721 u55 55) u61 61),Z3924,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R Z401 u70 70),(R u34 Z1811 34),(R Z3123 u128 128),Z4050⟩,⟨(R u111 (R u79 Z768 79) 111),Z2083,Z3613,(R Z4120 u107 107)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2456 u47 47),Z3830,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u90 Z1436 90),Z2787,(R Z3943 u14 14),(R u90 Z1436 90)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1606,(R (R Z2910 u119 119) u128 128),Z3987⟩,⟨Z498,Z1905,Z3323,Z4071⟩,⟨(R u18 (R u1 Z840 1) 18),Z2179,Z3686,Z4145⟩,⟨(R Z1260 u26 26),(R (R Z2616 u55 55) u59 59),Z3882,(R Z1260 u26 26)⟩⟩,⟨⟨Z172,(R u34 (R u1 Z1669 1) 34),Z2965,Z4020⟩,⟨(R u79 Z550 79),(R (R Z1979 u47 47) u55 55),Z3449,Z4089⟩,⟨(R (R Z967 u81 81) u84 84),Z2235,Z3760,Z4165⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z2671 u20 20),(R Z3909 u112 112),(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨(R u79 Z331 79),Z1746,Z3086,Z4037⟩,⟨Z616,Z2031,Z3542,(R Z4106 u103 103)⟩,⟨Z1135,Z2329,Z3800,Z1135⟩,⟨Z1400,Z2732,(R Z3928 u103 103),Z1400⟩⟩,⟨⟨Z406,(R u98 Z1826 98),(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z4054 u107 107)⟩,⟨Z795,(R u34 Z2122 34),Z3619,(R (R Z4124 u109 109) u112 112)⟩,⟨Z1191,Z2488,Z3840,Z1191⟩,⟨(R u30 (R u13 Z1453 13) 30),(R (R Z2805 u86 86) u114 114),(R Z3947 u14 14),(R u30 (R u13 Z1453 13) 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R Z2880 u55 55),(R (R Z3952 u14 14) u112 112)⟩,⟨(R u65 Z440 65),(R u98 Z1837 98),(R u63 Z3269 63),Z4060⟩,⟨(R u79 Z805 79),(R u98 Z2145 98),Z3637,(R Z4130 u109 109)⟩,⟨Z1218,Z2525,Z3849,Z1218⟩⟩,⟨⟨(R u65 Z115 65),Z1623,(R (R Z2934 u59 59) u61 61),(R Z3997 u109 109)⟩,⟨Z516,(R u34 Z1917 34),Z3335,Z4077⟩,⟨Z936,(R (R Z2196 u47 47) u59 59),Z3722,Z4154⟩,⟨(R u90 Z1268 90),Z2630,Z3895,(R u90 Z1268 90)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1714 34),Z2994,(R Z4025 u112 112)⟩,⟨Z572,Z2013,Z3493,Z4095⟩,⟨Z1064,Z2265,Z3765,Z1064⟩,⟨(R Z1364 u59 59),Z2690,Z3915,(R Z1364 u59 59)⟩⟩,⟨⟨Z353,Z1769,(R Z3096 u59 59),Z4042⟩,⟨(R (R Z719 u70 70) u77 77),Z2064,Z3575,(R Z4112 u103 103)⟩,⟨(R Z1155 u55 55),Z2375,Z3809,(R Z1155 u55 55)⟩,⟨(R u90 Z1423 90),(R (R Z2752 u119 119) u125 125),Z3934,(R u90 Z1423 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z1557 63),Z2897,(R Z3957 u14 14)⟩,⟨(R u65 Z452 65),(R u98 Z1841 98),(R u63 Z3273 63),(R Z4064 u62 62)⟩,⟨(R u79 Z811 79),(R u98 Z2157 98),Z3644,(R Z4135 u112 112)⟩,⟨(R (R Z1231 u84 84) u86 86),(R u34 (R u18 Z2551 18) 34),Z3861,(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2948,Z4009⟩,⟨Z532,(R u98 Z1937 98),Z3343,(R Z4081 u107 107)⟩,⟨(R Z941 u20 20),Z2227,Z3737,Z4158⟩,⟨Z1277,(R (R Z2646 u119 119) u123 123),Z3902,Z1277⟩⟩,⟨⟨(R (R (R u6 (R (R Z268 u2 2) u5 5) 6) u14 14) u22 22),(R u98 Z1730 98),(R u90 Z3001 90),Z4030⟩,⟨Z590,Z2019,Z3500,Z4099⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z2272 u107 107) u112 112),Z3786,(R (R Z1071 u81 81) u86 86)⟩,⟨Z1381,Z2700,Z3920,Z1381⟩⟩,⟨⟨Z378,(R u34 Z1800 34),(R (R Z3119 u123 123) u128 128),Z4047⟩,⟨(R u79 Z755 79),Z2076,Z3601,(R Z4116 u107 107)⟩,⟨Z1167,Z2448,Z3826,Z1167⟩,⟨Z1430,(R (R Z2779 u22 22) u62 62),Z3938,Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z1568 63),(R (R Z2906 u119 119) u128 128),Z3981⟩,⟨Z489,Z1866,Z3319,(R Z4068 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2163 98),Z3682,(R Z4139 u112 112)⟩,⟨Z1247,Z2594,Z3875,Z1247⟩⟩,⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2961 u123 123) u125 125),Z4017⟩,⟨(R u79 Z543 79),Z1959,Z3430,(R Z4085 u112 112)⟩,⟨Z963,Z2231,Z3745,Z4162⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2655,(R Z3906 u103 103),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨Z319,(R u98 Z1736 98),(R u90 Z3010 90),Z4034⟩,⟨Z613,Z2026,Z3538,(R (R Z4103 u103 103) u107 107)⟩,⟨Z1129,(R u13 Z2285 13),Z3792,Z1129⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2722 u55 55) u61 61),Z3925,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z402 u70 70),(R u34 Z1813 34),Z3220,Z4051⟩,⟨(R (R u79 (R Z771 u77 77) 79) u95 95),(R (R Z2111 u107 107) u109 109),Z3614,(R Z4121 u107 107)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2458 u47 47),Z3831,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1439,Z2793,(R Z3944 u14 14),Z1439⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1614,Z2912,Z3989⟩,⟨(R u90 Z501 90),(R u34 Z1906 34),Z3325,Z4073⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R (R Z2191 u47 47) u59 59),Z3716,Z4147⟩,⟨(R u90 Z1262 90),(R Z2618 u59 59),Z3883,(R u90 Z1262 90)⟩⟩,⟨⟨Z185,(R u98 (R u65 Z1689 65) 98),Z2968,Z4021⟩,⟨(R u79 Z555 79),(R (R Z1982 u47 47) u55 55),Z3473,Z4091⟩,⟨Z1023,Z2236,Z3761,(R Z4166 u62 62)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z2673 u20 20),Z3910,(R (R u90 Z1337 90) u94 94)⟩⟩,⟨⟨Z332,Z1751,Z3091,(R Z4038 u103 103)⟩,⟨Z617,Z2053,Z3543,(R Z4108 u103 103)⟩,⟨Z1141,Z2330,Z3801,Z1141⟩,⟨Z1401,Z2733,(R Z3929 u107 107),Z1401⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R u98 Z1827 98),(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z4055 u109 109)⟩,⟨Z796,(R u34 Z2125 34),Z3620,(R Z4125 u109 109)⟩,⟨Z1192,Z2499,Z3841,Z1192⟩,⟨(R u30 (R u13 Z1455 13) 30),Z2859,(R Z3948 u14 14),(R u30 (R u13 Z1455 13) 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1499 u77 77) u95 95) u125 125),(R Z2881 u55 55),(R Z3953 u14 14)⟩,⟨(R u65 Z441 65),(R u98 Z1838 98),(R u63 Z3270 63),Z4061⟩,⟨(R u79 Z806 79),(R u98 Z2148 98),Z3639,(R Z4131 u109 109)⟩,⟨Z1228,(R (R Z2537 u81 81) u114 114),Z3854,Z1228⟩⟩,⟨⟨(R u65 Z117 65),Z1631,(R (R Z2935 u59 59) u61 61),(R Z3999 u112 112)⟩,⟨Z521,(R u34 Z1922 34),Z3337,(R Z4078 u62 62)⟩,⟨Z937,Z2223,Z3724,Z4155⟩,⟨(R u90 Z1271 90),(R (R Z2641 u119 119) u123 123),(R Z3896 u14 14),(R u90 Z1271 90)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1715 34),(R u90 Z2995 90),Z4026⟩,⟨Z573,Z2014,Z3495,Z4096⟩,⟨Z1065,Z2269,Z3773,Z1065⟩,⟨(R Z1366 u59 59),(R (R Z2696 u84 84) u114 114),Z3916,(R Z1366 u59 59)⟩⟩,⟨⟨Z358,Z1770,Z3111,Z4044⟩,⟨(R (R Z720 u77 77) u94 94),Z2065,Z3577,(R (R Z4113 u62 62) u103 103)⟩,⟨Z1156,(R (R Z2376 u109 109) u112 112),Z3813,Z1156⟩,⟨(R u90 Z1424 90),Z2753,Z3935,(R u90 Z1424 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z1560 63),Z2898,(R Z3958 u14 14)⟩,⟨(R Z455 u77 77),Z1852,(R u63 Z3274 63),Z4065⟩,⟨Z814,(R u98 Z2158 98),Z3652,(R Z4136 u112 112)⟩,⟨(R Z1233 u84 84),(R u34 (R u18 Z2557 18) 34),Z3863,(R Z1233 u84 84)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1657 u95 95) u128 128),Z2958,Z4011⟩,⟨(R Z533 u15 15),(R u98 Z1942 98),Z3357,(R Z4082 u107 107)⟩,⟨Z960,Z2228,Z3738,Z4159⟩,⟨Z1280,Z2647,Z3903,Z1280⟩⟩,⟨⟨Z300,(R u98 Z1731 98),Z3003,Z4031⟩,⟨Z595,Z2020,Z3506,Z4100⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z2274 u107 107) u112 112),Z3787,(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z1388 u95 95),Z2706,Z3922,(R Z1388 u95 95)⟩⟩,⟨⟨Z399,(R u34 Z1801 34),(R (R Z3120 u123 123) u128 128),Z4048⟩,⟨(R u111 (R u79 Z757 79) 111),Z2077,Z3602,(R Z4118 u107 107)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2450,Z3828,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u90 Z1432 90),Z2781,(R Z3939 u62 62),(R u90 Z1432 90)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u63 Z1571 63),(R (R Z2907 u119 119) u128 128),Z3983⟩,⟨(R u90 Z491 90),Z1888,Z3320,(R Z4069 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2172,Z3683,(R (R Z4140 u62 62) u112 112)⟩,⟨Z1248,Z2598,Z3880,Z1248⟩⟩,⟨⟨Z141,(R u34 (R u1 Z1666 1) 34),(R Z2962 u123 123),Z4018⟩,⟨(R u79 Z544 79),Z1962,Z3432,(R Z4086 u112 112)⟩,⟨(R (R Z964 u81 81) u84 84),Z2232,Z3756,Z4163⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2664,(R Z3907 u107 107),(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1739 98),Z3071,Z4035⟩,⟨Z614,Z2028,Z3539,(R (R Z4104 u103 103) u109 109)⟩,⟨Z1130,(R u13 Z2294 13),Z3794,Z1130⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2724 u55 55) u61 61),Z3926,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z403 u70 70),(R u34 Z1814 34),(R (R Z3224 u125 125) u128 128),Z4052⟩,⟨Z777,(R (R Z2112 u107 107) u109 109),Z3616,(R Z4122 u107 107)⟩,⟨Z1182,(R Z2459 u47 47),Z3835,Z1182⟩,⟨Z1447,(R (R Z2802 u86 86) u114 114),(R Z3945 u14 14),Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u30 Z1617 30),Z2920,Z3990⟩,⟨(R u90 Z504 90),(R u34 Z1910 34),Z3327,Z4074⟩,⟨Z917,(R Z2192 u47 47),Z3718,Z4149⟩,⟨(R u90 Z1264 90),(R (R Z2619 u55 55) u59 59),Z3884,(R u90 Z1264 90)⟩⟩,⟨⟨(R Z189 u66 66),(R u98 (R u65 Z1692 65) 98),(R (R Z2990 u26 26) u62 62),(R Z4022 u103 103)⟩,⟨(R Z562 u107 107),(R (R Z1983 u47 47) u55 55),Z3488,Z4092⟩,⟨Z1038,Z2240,Z3762,(R Z4167 u62 62)⟩,⟨Z1341,Z2678,Z3912,Z1341⟩⟩,⟨⟨(R u79 Z334 79),Z1763,(R Z3092 u59 59),(R Z4039 u107 107)⟩,⟨(R u13 Z637 13),Z2056,Z3553,(R Z4109 u103 103)⟩,⟨(R Z1151 u55 55),Z2331,Z3803,(R Z1151 u55 55)⟩,⟨Z1404,(R (R Z2747 u119 119) u125 125),(R Z3930 u109 109),Z1404⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1828 98),(R (R Z3229 u94 94) u128 128),(R Z4056 u112 112)⟩,⟨Z797,(R u34 Z2128 34),Z3632,(R Z4127 u109 109)⟩,⟨Z1202,Z2511,Z3842,Z1202⟩,⟨(R u13 Z1464 13),Z2870,(R (R Z3949 u14 14) u103 103),(R u13 Z1464 13)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
