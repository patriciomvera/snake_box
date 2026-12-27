import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1319549 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 123709890961569) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 417827) (lf 136905573990584) (lf 417827) (lf 417827)) (node (lf 66524279021593) (lf 11677319198) (lf 66524279021593) (lf 66524279021593)) (lf 14832738507)) (node (node (lf 5033385995) (lf 1612345848116068390) (lf 5033385995) (lf 5033385995)) (node (lf 8486285992611741450374) (lf 3178821) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 532539) (lf 16643981342) (lf 532539) (lf 532539)) (lf 132506252353737)) (node (node (lf 29139004497941) (lf 16175177933) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745444006) (lf 3359079) (lf 11745444006) (lf 11745444006)) (node (lf 614467) (lf 15369420854) (lf 614467) (lf 614467)) (lf 1540279456911376406)) (node (node (lf 7969822190145161576596) (lf 1666395090623021106) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7852171315) (lf 3187075) (lf 7852171315) (lf 7852171315)) (node (lf 7896134315035445444742) (lf 14362894422) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 136904298930329))) (node (node (node (lf 1335435) (lf 123709823844512) (lf 1335435) (lf 1335435)) (node (lf 1859747) (lf 16443613405) (lf 1859747) (lf 1859747)) (node (lf 106115288719513) (lf 548894) (lf 106115288719513) (lf 106115288719513)) (lf 1695823)) (node (node (lf 918828891648401546) (lf 127008761233574) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 15637749927) (lf 3408215) (lf 15637749927) (lf 15637749927)) (node (lf 483359) (lf 1335354) (lf 483359) (lf 483359)) (lf 63228026183699)) (node (node (lf 47830836387863) (lf 1974385) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783081) (lf 3391851) (lf 106114751783081) (lf 106114751783081)) (node (lf 1859779) (lf 13825065018) (lf 1859779) (lf 1859779)) (lf 118761685827734)) (node (node (lf 8117414157133615890572) (lf 16712114357) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16443154611) (lf 9663922192) (lf 16443154611) (lf 16443154611)) (node (lf 13490512009) (lf 1597546) (lf 13490512009) (lf 13490512009)) (lf 1558295504352788506))) (node (node (node (lf 873787397950750854) (lf 125359560868002) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1482925) (lf 3293443) (lf 1482925) (lf 1482925)) (node (lf 136902151184553) (lf 737310) (lf 136902151184553) (lf 136902151184553)) (lf 13960339654)) (node (node (lf 5301985297) (lf 136905372803273) (lf 5301985297) (lf 5301985297)) (node (lf 15906218155) (lf 3391835) (lf 15906218155) (lf 15906218155)) (node (lf 106115557171377) (lf 1335386) (lf 106115557171377) (lf 106115557171377)) (lf 16443416787)) (node (node (lf 118209782161559) (lf 132507057856689) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607917) (lf 3506545) (lf 132504104607917) (lf 132504104607917)) (node (lf 1026937276964864194) (lf 827450) (lf 1026937276964864194) (lf 1026937276964864194)) (lf 53332287348761)) (node (node (lf 106113677893785) (lf 2039929) (lf 106113677893785) (lf 106113677893785)) (node (lf 9002857885867424759956) (lf 10201022488) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15638143177) (lf 136354475212896) (lf 15638143177) (lf 15638143177)) (lf 15101305045))) (node (node (node (lf 13355901063) (lf 2007269) (lf 13355901063) (lf 13355901063)) (node (lf 88858040197222780681601030) (lf 3211559) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559221) (lf 15435874334) (lf 12953559221) (lf 12953559221)) (lf 123709085573325)) (node (node (lf 12013707411) (lf 9150666052578913616040) (lf 12013707411) (lf 12013707411)) (node (lf 97318524510375) (lf 3440993) (lf 97318524510375) (lf 97318524510375)) (node (lf 106115490054320) (lf 13087653934) (lf 106115490054320) (lf 106115490054320)) (lf 16443416725)) (node (node (lf 84628054252200188107210772) (lf 132506990739632) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 92484965266054652776169490) (lf 3375481) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 118211393167559) (lf 16107044922) (lf 118211393167559) (lf 118211393167559)) (lf 123709622509769)) (node (node (lf 123708011454617) (lf 136905641107641) (lf 123708011454617) (lf 123708011454617)) (node (lf 101167352135830) (lf 10469228572) (lf 101167352135830) (lf 101167352135830)) (lf 58829979639883) (lf 12986944727638820388896)))) (node (node (node (node (lf 1204359) (lf 123709890896033) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 1121530463204868280) (lf 1368227) (lf 1368227)) (node (lf 106115288719541) (lf 12214255646) (lf 106115288719541) (lf 106115288719541)) (lf 13758980237)) (node (node (lf 13624254603) (lf 1612345298024710182) (lf 13624254603) (lf 13624254603)) (node (lf 8486322021408760414342) (lf 3195205) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 532511) (lf 11678277678) (lf 532511) (lf 532511)) (lf 1728595)) (node (node (lf 99516339658901) (lf 16175177901) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 3408231) (lf 1450033) (lf 1450033)) (node (lf 1630403) (lf 12885426234) (lf 1630403) (lf 1630403)) (lf 119311441649815)) (node (node (lf 7969822186296669536392) (lf 2007157) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416622771) (lf 3219847) (lf 12416622771) (lf 12416622771)) (node (lf 8486466154191170060422) (lf 1597530) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8265118743802991411352))) (node (node (node (lf 1597579) (lf 123709555343520) (lf 1597579) (lf 1597579)) (node (lf 10773348927599370633250) (lf 16443613373) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 136902151184567) (lf 1597470) (lf 136902151184567) (lf 136902151184567)) (lf 114912858300615)) (node (node (lf 5301739527) (lf 1908841) (lf 5301739527) (lf 5301739527)) (node (lf 96218878664843) (lf 3473751) (lf 96218878664843) (lf 96218878664843)) (node (lf 450607) (lf 1597603) (lf 450607) (lf 450607)) (lf 116562394103954)) (node (node (lf 47830433718279) (lf 1657386792527921232) (lf 47830433718279) (lf 47830433718279)) (node (lf 106114751783057) (lf 3375473) (lf 106114751783057) (lf 106114751783057)) (node (lf 11953940565911115726914) (lf 14362001466) (lf 11953940565911115726914) (lf 11953940565911115726914)) (lf 118211594469526)) (node (node (lf 1318945) (lf 136905641074869) (lf 1318945) (lf 1318945)) (node (lf 12685090997) (lf 9664151568) (lf 12685090997) (lf 12685090997)) (node (lf 14564335817) (lf 1597554) (lf 14564335817) (lf 14564335817)) (lf 1810525))) (node (node (node (lf 4764803079) (lf 1876195) (lf 4764803079) (lf 4764803079)) (node (lf 1876141) (lf 3482023) (lf 1876141) (lf 1876141)) (node (lf 136902151184537) (lf 15033171998) (lf 136902151184537) (lf 136902151184537)) (lf 1712209)) (node (node (lf 5301985311) (lf 136905372803241) (lf 5301985311) (lf 5301985311)) (node (lf 12685025453) (lf 3490139) (lf 12685025453) (lf 12685025453)) (node (lf 106115557171361) (lf 15436374118) (lf 106115557171361) (lf 106115557171361)) (lf 14295916693)) (node (node (lf 118209782145171) (lf 132507057660081) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607913) (lf 3359091) (lf 132504104607913) (lf 132504104607913)) (node (lf 1630279) (lf 1876026) (lf 1630279) (lf 1630279)) (lf 66526426882073)) (node (node (lf 106113677893777) (lf 1693419988130267224) (lf 106113677893777) (lf 106113677893777)) (node (lf 1499191) (lf 117657945423896) (lf 1499191) (lf 1499191)) (node (lf 15638012041) (lf 16644874360) (lf 15638012041) (lf 15638012041)) (lf 15101305037))) (node (node (node (lf 22541666230281) (lf 1892455) (lf 22541666230281) (lf 22541666230281)) (node (lf 100617059377319) (lf 3309863) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115557073053) (lf 868382) (lf 106115557073053) (lf 106115557073053)) (lf 123709085573321)) (node (node (lf 12013723795) (lf 1630361895557480490) (lf 12013723795) (lf 12013723795)) (node (lf 96768768688294) (lf 3473761) (lf 96768768688294) (lf 96768768688294)) (node (lf 106115490054304) (lf 15369355310) (lf 106115490054304) (lf 106115490054304)) (lf 1761367)) (node (node (lf 84628054252200188107210760) (lf 132506990543024) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 100617462112403) (lf 3424633) (lf 100617462112403) (lf 100617462112403)) (node (lf 127008023060679) (lf 933946) (lf 127008023060679) (lf 127008023060679)) (lf 136904298930391)) (node (node (lf 123708011454609) (lf 136904835801273) (lf 123708011454609) (lf 123708011454609)) (node (lf 101167352037526) (lf 10469457948) (lf 101167352037526) (lf 101167352037526)) (lf 50033081278475) (lf 1585320401323098144)))) (node (node (node (node (lf 1335431) (lf 123709622460577) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 136904768684216) (lf 1400995) (lf 1400995)) (node (lf 136901614297269) (lf 475166) (lf 136901614297269) (lf 136901614297269)) (lf 14832771277)) (node (node (lf 13624500363) (lf 127558852821158) (lf 13624500363) (lf 13624500363)) (node (lf 3825541159) (lf 3490125) (lf 3825541159) (lf 3825541159)) (node (lf 483383) (lf 12215148598) (lf 483383) (lf 483383)) (lf 63228026200147)) (node (node (lf 954862087519248530) (lf 15906480301) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106114751783085) (lf 3457383) (lf 106114751783085) (lf 106114751783085)) (node (lf 1663171) (lf 548922) (lf 1663171) (lf 1663171)) (lf 118761685926086)) (node (node (lf 7969822190145161560200) (lf 66528306159701) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685058227) (lf 3416479) (lf 12685058227) (lf 12685058227)) (node (lf 14564270279) (lf 1876163) (lf 14564270279) (lf 14564270279)) (lf 1558296054712647754))) (node (node (node (lf 1335443) (lf 1013430876934635680) (lf 1335443) (lf 1335443)) (node (lf 1417385) (lf 134156258083004) (lf 1417385) (lf 1417385)) (node (lf 136901614297257) (lf 13825064990) (lf 136901614297257) (lf 136901614297257)) (lf 114363102478534)) (node (node (lf 3154370577) (lf 66528037642343) (lf 3154370577) (lf 3154370577)) (node (lf 1417261) (lf 3490135) (lf 1417261) (lf 1417261)) (node (lf 450591) (lf 13825761358) (lf 450591) (lf 450591)) (lf 14564368595)) (node (node (lf 47832447000599) (lf 1657386792259289136) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607919) (lf 3441009) (lf 132504104607919) (lf 132504104607919)) (node (lf 1745097) (lf 737338) (lf 1745097) (lf 1745097)) (lf 1777753)) (node (node (lf 53328528777233) (lf 16443416757) (lf 53328528777233) (lf 53328528777233)) (node (lf 12685058197) (lf 113259361976336) (lf 12685058197) (lf 12685058197)) (node (lf 15638077641) (lf 123159664394326) (lf 15638077641) (lf 15638077641)) (lf 53332555816989))) (node (node (node (lf 4765048839) (lf 1908965) (lf 4765048839) (lf 4765048839)) (node (lf 1026919682631073954) (lf 3522841) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 3959775259) (lf 827422) (lf 3959775259) (lf 3959775259)) (lf 62127843434513)) (node (node (lf 1812127763) (lf 8855486620552901755048) (lf 1812127763) (lf 1812127763)) (node (lf 15906349229) (lf 3318163) (lf 15906349229) (lf 15906349229)) (node (lf 106115557105825) (lf 1335410) (lf 106115557105825) (lf 106115557105825)) (lf 14832836821)) (node (node (lf 118209782145159) (lf 132506789224625) (lf 118209782145159) (lf 118209782145159)) (node (lf 132504104607889) (lf 3473779) (lf 132504104607889) (lf 132504104607889)) (node (lf 56630151028807) (lf 15435874362) (lf 56630151028807) (lf 56630151028807)) (lf 66526963769369)) (node (node (lf 123708011454621) (lf 1693419987324829752) (lf 123708011454621) (lf 123708011454621)) (node (lf 101717107859607) (lf 123155503644696) (lf 101717107859607) (lf 101717107859607)) (lf 1663051) (lf 1843297))) (node (node (node (lf 900812294115631238) (lf 1612345848116297798) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 100617059360903) (lf 3309875) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559213) (lf 16107044894) (lf 12953559213) (lf 12953559213)) (lf 132506252353743)) (node (node (lf 14161207443) (lf 1941613) (lf 14161207443) (lf 14161207443)) (node (lf 11812593834) (lf 3490145) (lf 11812593834) (lf 11812593834)) (node (lf 106115489988768) (lf 12214288438) (lf 106115489988768) (lf 106115489988768)) (lf 1540279456911474758)) (node (node (lf 88520954929289) (lf 64329148555347) (lf 88520954929289) (lf 88520954929289)) (node (lf 98968060313746) (lf 3449251) (lf 98968060313746) (lf 98968060313746)) (node (lf 127008023109831) (lf 16643981370) (lf 127008023109831) (lf 127008023109831)) (lf 136904298930389)) (node (node (lf 1008894837687255184) (lf 136905574121688) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 100617260679318) (lf 286750) (lf 100617260679318) (lf 100617260679318)) (lf 113813212455051) (lf 1585320401054597152)))) (node (node (node (node (lf 1597575) (lf 123709823844560) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 2007261) (lf 1466531) (lf 1466531)) (node (lf 106115288719529) (lf 12885426206) (lf 106115288719529) (lf 106115288719529)) (lf 15906513101)) (node (node (lf 42334217707533) (lf 127558852591782) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879653543) (lf 3359063) (lf 11879653543) (lf 11879653543)) (node (lf 483375) (lf 475171) (lf 483375) (lf 483375)) (lf 63228026216531)) (node (node (lf 1237015) (lf 1080994217999302828) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 3506535) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728707) (lf 1597498) (lf 1728707) (lf 1728707)) (lf 118761685926038)) (node (node (lf 50031738724379) (lf 16712114389) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170901) (lf 3383707) (lf 12148170901) (lf 12148170901)) (node (lf 15638012103) (lf 15436636262) (lf 15638012103) (lf 15638012103)) (lf 1558296054712647706))) (node (node (node (lf 1597587) (lf 63229100089443) (lf 1597587) (lf 1597587)) (node (lf 1482921) (lf 3162371) (lf 1482921) (lf 1482921)) (node (lf 136902151184565) (lf 14362001438) (lf 136902151184565) (lf 136902151184565)) (lf 13960339658)) (node (node (lf 5301854225) (lf 136905372803303) (lf 5301854225) (lf 5301854225)) (node (lf 12684992683) (lf 3359067) (lf 12684992683) (lf 12684992683)) (node (lf 385055) (lf 14362632278) (lf 385055) (lf 385055)) (lf 14832804051)) (node (node (lf 100615582834823) (lf 132507057856721) (lf 100615582834823) (lf 100615582834823)) (node (lf 106114751766673) (lf 3457393) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745101) (lf 15033172026) (lf 1745101) (lf 1745101)) (lf 66526963769431)) (node (node (lf 53328528744465) (lf 1117027413064843444) (lf 53328528744465) (lf 53328528744465)) (node (lf 16443220149) (lf 10200793112) (lf 16443220149) (lf 16443220149)) (node (lf 14027399305) (lf 136353804124246) (lf 14027399305) (lf 14027399305)) (lf 51133398229021))) (node (node (node (lf 11208417415) (lf 1941733) (lf 11208417415) (lf 11208417415)) (node (lf 1368103) (lf 3195173) (lf 1368103) (lf 1368103)) (node (lf 106115557138589) (lf 1875998) (lf 106115557138589) (lf 106115557138589)) (lf 62128917192721)) (node (node (lf 10134659219) (lf 9150634525732254580904) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 3375457) (lf 1433647) (lf 1433647)) (node (lf 106115288670369) (lf 11677417518) (lf 106115288670369) (lf 106115288670369)) (lf 16443449557)) (node (node (lf 963853893275631750) (lf 132506990739664) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1466419) (lf 3506547) (lf 1466419) (lf 1466419)) (node (lf 56630687948871) (lf 868410) (lf 56630687948871) (lf 56630687948871)) (lf 123709622509781)) (node (node (lf 106113677861009) (lf 136905641238713) (lf 106113677861009) (lf 106113677861009)) (node (lf 101167352135846) (lf 136349643374616) (lf 101167352135846) (lf 101167352135846)) (lf 50033081294923) (lf 1585320401323098192))) (node (node (node (lf 1138699) (lf 1612345848116297766) (lf 1138699) (lf 1138699)) (node (lf 127005875364007) (lf 3547567) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559197) (lf 933918) (lf 12953559197) (lf 12953559197)) (lf 132506252353741)) (node (node (lf 15944596496403) (lf 62129722466349) (lf 15944596496403) (lf 15944596496403)) (node (lf 11812593830) (lf 3514795) (lf 11812593830) (lf 11812593830)) (node (lf 106115221553312) (lf 13087719478) (lf 106115221553312) (lf 106115221553312)) (lf 1540279456911474710)) (node (node (lf 119307817394327) (lf 1666395641519816786) (lf 119307817394327) (lf 119307817394327)) (node (lf 1482805) (lf 3539321) (lf 1482805) (lf 1482805)) (node (lf 127007486173319) (lf 13826023502) (lf 127007486173319) (lf 127007486173319)) (lf 136904298930377)) (node (node (lf 319523) (lf 136905574121656) (lf 319523) (lf 319523)) (node (lf 1515577) (lf 1335326) (lf 1515577) (lf 1515577)) (lf 100344827939109294114947084) (lf 123709890961617)))))
set_option maxRecDepth 65536 in
private def p1319549 : Prog := (q (q (q (q (q (q (q (q (w 0xb6a1bac2e70581 0xb7415c437785ba 0xb6e0fe82b985b6 0xb1216ec22d04e5) (w 0xb9c16542c58526 0x65c03781fc86f3 0xdf60be818c86f7 0x92c160c3790581)) (q (w 0xd8419780108497 0xd860928304865f 0x42157c2e7055d 0x42198c3630662) (w 0x542194c3470652 0x2ea0f9c1f303e2 0x6640a84363813e 0xa9e17382a686f3))) (q (q (w 0xdfe0908129060d 0xc9619f83250021 0xcfe08e80c50279 0x2521c0c2a7056d) (w 0x4ac1814383818a 0x3241c14385825e 0x20c04380fc8707 0x50c0a381ca870f)) (q (w 0xe2e06681388713 0xac21c6c09f017d 0x3da154c2a905ca 0x58a158c083010e) (w 0x39407b41638286 0xc040948336871f 0x4bc09383048603 0xe3c1c1412f8602)))) (q (q (q (w 0x89a158c2b1013e 0x8b41104227813e 0x932110c319063a 0xc7411682210582) (w 0xce400842218632 0xe1c00843238646 0xcb400843378712 0x83c18d432d86be)) (q (w 0x39c0224339863e 0x39e1108320808b 0x8da050c0830141 0x88612d825902da) (w 0x2fa11bc0e901b9 0x9fa1afc09b0192 0xb3a1c3c2150432 0xb9c16942938526))) (q (q (w 0xa3e170828e859f 0x9ba169c0190321 0x33418e41b7836e 0x2bc05980bc85c3) (w 0xb2617282c88167 0x542129c253048d 0x72c0e3815903ae 0x7640ac81c88397)) (q (w 0x81c0c581c885cb 0x72c0a881ad035e 0x6d40a8418b85ca 0x75c0ec8150835b) (w 0x72e0ef8150836b 0x5420ebc0d701f9 0x66c1bc41af835e 0x6360ce818c8337))))) (q (q (q (q (w 0x52c000828f0541 0x6860d08150833b 0x7f20b0c16502c1 0xafc16841d9832e) (w 0xa3e081838283bf 0xe0c14780db01f1 0x6c080805a851f 0x5dc0bd819c8037)) (q (w 0x5de06982588203 0x5ee0e0838103f9 0x6820cec1dd0395 0xb6c13a419f833e) (w 0xaf20d0c22d03aa 0x7540fd41cb83be 0x77e0c9820683bb 0x9f2125c24b0439))) (q (q (w 0xb0410e42a1849e 0xab615f82ac857b 0xb060e28019038d 0xa12069c0d30271) (w 0x5c050410d821a 0x81a00bc0f701f2 0x8b410e42a18542 0xb9603581fc85b7)) (q (w 0x7da054c0a90469 0xaca173c1c10702 0x25c10f42b3857e 0xe0e085828086f3) (w 0x37201cc0390089 0x8641374045810e 0x226044821081bb 0x28a0d5c1470355)))) (q (q (q (w 0x85c12340a38106 0x8d610a82348423 0x8da11cc2150471 0x8640db4237810e) (w 0x5860a18160836f 0x262040c08101b1 0x85c129407f80fe 0x36609882b08133)) (q (w 0x402123c00d051d 0xe240c541018282 0x614880008283 0x52a045c2970115) (w 0xa940bf414b8546 0xa7c14a417f857e 0x22e171808a8317 0x20a5c2e30295))) (q (q (w 0x20c0084001856a 0x21604280108107 0x42043c0870021 0xccc008425385fe) (w 0x4619a801084df 0x252002c0050129 0x3404a40098012 0x2561958094801b)) (q (w 0x252044c2130111 0x61c04c409586ca 0x61e18582528133 0x42109c36704dd) (w 0x14043401186d6 0x5f40c742538012 0xa3e000829c84df 0xc8a148c11b0279)))))) (q (q (q (q (q (w 0xa56004800d000a 0xb1a080c1a90201 0x55c10e81e50566 0x42c142417982f2) (w 0xa5619d82948353 0x7240e2803d0355 0x9620d5c167007b 0x89214bc25b02da)) (q (w 0xf20b3c22902ce 0x4e214ec14d02b6 0x38c022429f8216 0x9fa071c0fd01f6) (w 0xa6a07ec269020a 0x69408040018002 0x5340ac803c8203 0x69615c81fa829b))) (q (q (w 0x6b20fdc10b0275 0x57c0c841818302 0x6b615682d682bf 0x65c0ec81cb0499) (w 0xa6e0d381be83b3 0x672151c2690501 0x60c01441998332 0x19e03381e68053)) (q (w 0xd0400680090649 0xaa40de4183800a 0xd040c141bd83d2 0x33e06782908307) (w 0x3020f4c1b101b9 0x31c11040c1812e 0x95405e408d811a 0xa4604f80fa818f)))) (q (q (q (w 0xb0a152c38706e5 0x8ee111823b0592 0xc120ebc09703ad 0xcc17442a9805e) (w 0xb417640318062 0x932016c031061a 0x5b41414031832a 0x314129403382d6)) (q (w 0xc5c00642838192 0x240028328855b 0x140c342b186a6 0xab615683170012) (w 0x2ea15ac3610605 0x2400280850106 0x4a419e4085812a 0x42405dc2b5025a))) (q (q (w 0xafe00682b08573 0xc12042c00d0109 0xd0a161c2b906fe 0xae41bf82c30246) (w 0xb0e121808c8573 0x68603781970341 0xac615881250305 0xb261a781ed05f5)) (q (w 0x340c1812506a5 0xa040b880a885af 0x67c10342e384fe 0x8cc08682b4833f) (w 0x7cc150828c821b 0xa04087837e8543 0xc1408682ad04d2 0xdfc08c838a821b))))) (q (q (q (q (w 0x9ec15682ed825e 0x43608683050466 0xc1415a810305d9 0xc0e08580f685ff) (w 0xbc2030c2b900c1 0xab2191c35d03a6 0x4fc09e8103023a 0x40c08c813a864b)) (q (w 0xc9406282ad0657 0xbd2192c0bb0252 0xdc217ac1cf03a6 0xbd617a82f703a2) (w 0xbce1b681d505e5 0xbde0648107027d 0xc961bf80bb064a 0x31e0b680c70469))) (q (q (w 0x5b617a82f306dd 0x3da179c0cb05d1 0x14c0c342f581d2 0x87a199c1c70582) (w 0x4e216ac2d5058a 0xab219ac0c5023a 0xab219dc11d06be 0xcec09c80c9018a)) (q (w 0xe0c085833b84d2 0x73418981d50642 0x4741c5434185de 0xec022410d821a) (w 0xe0a1b0c0fb01ee 0x2ec0e6833b8676 0xab21b2c12906fe 0x77a1b3c3610136)))) (q (q (q (w 0x25c04f80e7050e 0xf407b80c302a6 0x3bc13680e90272 0xcd4094836705da) (w 0xcd4094836683bf 0x7c4108828c86d7 0x264146414f829e 0xaf40184099840e)) (q (w 0xc64186822d0672 0x2640f9815b02b2 0xc2c0a7803d02a6 0x4e4061831d062e) (w 0x77c1b582ed0232 0xc3c0948321066a 0xd94177832103a6 0xd040e6807b05d2))) (q (q (w 0x4a41bf83250176 0xf61c682c28063 0xb1c0d182b300cd 0x25c07a821f038e) (w 0xccc0f4828c80cf 0x2ae05e80ab0162 0x2ac0f58067017d 0xc4418c822d0672)) (q (w 0x892033c1290642 0x19c04f829d0472 0xc74156830b0112 0x74c187803d0252) (w 0x40c0838321055a 0xc408581370266 0xbbc1a0807505f2 0x734192837f062e))))))) (q (q (q (q (q (q (w 0xc609780bb0252 0x13c00e816f0415 0xab4076806100ca 0x4fc06480c50196) (w 0xf615c80790276 0x5cc0e781a90641 0x13c028801d061e 0xab4076806100ca)) (q (w 0x4fc06480c50196 0xf418982b90276 0x724187404f839a 0x5a40d48321039e) (w 0x73401e831302e6 0xc1c097804f00ba 0xc409482b50242 0x26c04e801c80c3))) (q (q (w 0xae402e806101f6 0xc1c097804f00ee 0x4a415a80310242 0x73c0e3830e803b) (w 0x6cc0dc83830642 0x73407c80630072 0x73c19d83208073 0x7401c8051061e)) (q (w 0xf4189804f00e2 0xad401882b9039a 0x4bc0908129060e 0x46c08b82ac803b) (w 0xa6c0d682608063 0x5240444039834e 0x8e0118028809f 0x602014c2150151)))) (q (q (q (w 0x34129405d828a 0x18e16b82b080c3 0x182032c38705c5 0x24c0464061812a) (w 0x204010828e80cf 0x79401a804b01c2 0xa6c130825f03ce 0xafa010c20f034e)) (q (w 0x274071403586a6 0x3bc042404b8176 0x40c08c813880e3 0x41c08180848103) (w 0x2fc04d80848113 0x96c121808d85fe 0x2ec094812f062e 0x2ae1bf81930153))) (q (q (w 0x21409c80e501f1 0xa7c11040e18112 0x2f404980b10166 0x2c605f809f06be) (w 0xd8402280030141 0x85410b8258808b 0x2ec05880888143 0x4a4097831706fe)) (q (w 0x2bc1b180668113 0x22409c808d016a 0x4a418b837f0176 0x4341424067825e) (w 0x4fc0978129040a 0xdfc05d80670216 0x4bc05883668113 0x2ec033810b0252))))) (q (q (q (q (w 0xce410f408d86fe 0x8bc04b8319015f 0x39413f80f70456 0xadc1ba808d01de) (w 0x74044831303fa 0x1ac09c81290156 0x2ec033810b027e 0x2a41bf406786fe)) (q (w 0x27c014406780ce 0x39413f803301ee 0x27c032402981de 0xd7c05980708067) (w 0x19c09780bf0066 0xdfc08582a5053e 0x3ea038c2710176 0x59c11c40898066))) (q (q (w 0x464156408d844a 0x2a607f83350272 0x2ae04f83390631 0x2fc04d80a906fd) (w 0x87a054c1290176 0x9d416c83750156 0xc8418c822d0152 0x2fc04b809f063a)) (q (w 0x19c05d801d0252 0xa6403f406780e2 0x19e033812e80e3 0xdfa053c0a706c1) (w 0x19c094819705e6 0x69c0de40a9825e 0x1e40af80568157 0x3dc07d813b01b6)))) (q (q (q (w 0x40c18b809f01b2 0x2ce06480c5055a 0x36c01b828701e1 0x82c1038057026a) (w 0x40c0b18165007a 0x4bc06480c5055a 0xdfc05d812900ce 0xdfc05982d30322)) (q (w 0x4a405d8067025e 0xce408a823a806f 0x54c0ba80ab0636 0x25c0c8818f063e) (w 0x2cc18c803701f6 0x64c00e81bb0622 0x32406282ad0206 0xba40ca830d0176))) (q (q (w 0x4bc033837f0196 0xf609480a90626 0x61c0c7817d0281 0xc5c07d8247013a) (w 0x32406282ad0206 0x5440f88206813b 0x2c0be81590386 0xb4c0c38191031e)) (q (w 0xf4187809d00a6 0x32c1748195061a 0x2a41bf83170626 0x19c05d81290326) (w 0x304073403d825e 0x61c11a81a9004a 0x14c0ac815d0386 0x92406180bb0252)))))) (q (q (q (q (q (w 0x19c1bf80c9007a 0xdc012c153025e 0xde1698191031e 0xbbc018804300d1) (w 0x1b403781eb05f2 0xc3c0bd82e700d6 0x63c0a98023004a 0xb4c01b83130322)) (q (w 0xba401e801d008e 0x32406282ad0196 0x4bc094806706fe 0x3a403280e68047) (w 0x30c07d80f9012e 0x40c148803d0492 0x19c06480c5055a 0x2ec097837f0252))) (q (q (w 0x8c0c88153004b 0xbe4018813a8047 0x7dc0fe81ed00d6 0x3141568103003a) (w 0x4a4033812f0192 0xc62018c37f0176 0xde0a98157044e 0x960e080470049)) (q (w 0xa4c126822b006e 0xc415b82bb054e 0x30c05d801d0252 0xc601e812f00ce) (w 0xc4201bc2e50275 0xc82018c1290062 0x10e18c822d01fa 0xa4c126822b044e)))) (q (q (q (w 0x144177837b0576 0xba401e80c3003a 0x32406282ad0196 0xdfc0948067025e) (w 0x9fc19040658176 0x2ba034c22b045a 0x1b612682cb06ea 0xc64074809700d2)) (q (w 0x30c14880f901f6 0x3141568103007a 0x4a4033812f0192 0x892034c0bb06fe) (w 0xc64037c09f009e 0x8ac0d48321045a 0xdec15d8293049a 0x14403282ef0386))) (q (q (w 0x74018830f00d2 0x32c174803d0186 0x2ec0948067025e 0x1bc097403186fe) (w 0x31415680430176 0x2ec033812f0192 0x10e115837f0252 0x1a609483390439)) (q (w 0x9c0f7823f02fd 0x984045814b0202 0x1d406b829905f2 0x4ec18880f700fe) (w 0x87c08c8097014a 0x55418f833904ca 0xc8416e827500d2 0xc24092801d024e))))) (q (q (q (q (w 0x40c06f831505fa 0x2ec06480c5055a 0xdd416880310626 0xac1668377059e) (w 0x30c021824d0596 0x19c1bf80cb05d2 0x4a4011830d025e 0x9ac0d54027807a)) (q (w 0x76c0d48383046a 0xc3c0ab80248057 0x7410d80270056 0x31415682490176) (w 0xc4c097837f0192 0x4a4011830d0062 0x10c12682cb054e 0x9601e80670186))) (q (q (w 0x76c187829b0621 0x232013c0470706 0xc7c013802b809e 0x27c14880f701d2) (w 0xb2c15380250632 0xc41898043049a 0x30c00e8023061a 0xab4081803d0492)) (q (w 0x19c09780c9018a 0x8e1bf80bb0252 0x92405d809f0055 0xdfc033812f0192) (w 0x8141018098804b 0x98c013c1190276 0x934166837704e6 0x740128319045a)))) (q (q (q (w 0xab4081803d0186 0x19c09780c9018a 0xc84011837f0176 0x97413940258252) (w 0xdd41bb81bf043e 0xc3c16582cd054e 0x54c1168065049a 0x25c04f80e70632)) (q (w 0x19c06180bb003a 0xc8401e8249025e 0xda018c0470252 0xab4081803d003a) (w 0xc4c05d80c9018a 0x4bc033837f0252 0x8b40158318803b 0x7415d8293049a))) (q (q (w 0x30c01880f701ca 0x3141568103007a 0xc4c06483210176 0x924033837f004a) (w 0x96094831f025e 0xc6404b822d00d9 0x30c012829101f6 0x3141568103007a)) (q (w 0x4a419080bb0192 0x96097806706fe 0xc4c0f181c300c9 0x6a4102816b00be) (w 0x2e401980c704d6 0x4ec07c80f7013e 0x92401280230052 0x32406282ad0206)))))))) (q (q (q (q (q (q (w 0x2ec0948067025e 0x72c00e402b86fe 0xe0c1158205049a 0x4ec01580e904fe) (w 0x92406180250052 0x3141568103007a 0x4a4033812f0192 0x76011837f0176)) (q (w 0x4bc00e82e106fd 0x9d200ec12900ce 0x741824023834a 0xa60d881c6804b) (w 0x334015c0f5017d 0xde06680b08063 0x2fc04d81190069 0xc41c580cd003a))) (q (q (w 0x382018c0bb006e 0x26c01880cd0142 0x2ec06680b10176 0x3e2018c0cd017e) (w 0xc4097403780a2 0xf604f808c8063 0xa6a021c0c90271 0x78402b405f83a6)) (q (w 0x22c038405783b6 0x19e0d3817880cb 0xb2034c25104fd 0x17412a80d5031e) (w 0x9c4152827f0462 0x4e414682810602 0xb609c80690716 0x24002801d0651)))) (q (q (q (w 0x864134805d801a 0x4e406880d3005a 0x1a600e8034805b 0x1b60168119023a) (w 0x8cc13f828b02ed 0x822016c06d005a 0x854118827b03e6 0x4c4099809504b2)) (q (w 0xb4088810f023a 0xcbc033832c80db 0x6341098331041e 0x5141b48011038a) (w 0x51c0a1800b001e 0xa3415081eb000e 0x9dc118822f04f6 0x95a005c22b042a))) (q (q (w 0x3e13e828d03fe 0xa1c12c81370411 0x1b4005800f04f2 0xa240cf400b805a) (w 0x9040ce827d04ce 0x2c1218095042e 0x3e016810f0222 0xa840f981330419)) (q (w 0x3c13b8231049e 0x90c1208095033a 0x444087800b042e 0x42c031400b805a) (w 0xb408781110486 0x42c0958182801f 0x46016810f0222 0xa5406680a10109))))) (q (q (q (q (w 0xb4088810f0022 0x18e05180be8023 0x74414d838103f1 0x6bc160404d809a) (w 0x1341a58063000e 0xd3c178833d069a 0x4f4035801d06b6 0xa3418081eb030a)) (q (w 0x9dc117827b0326 0x42c12c829704b6 0x2c01681110226 0x4408e80d10126) (w 0x42c1c24007801e 0xd72003c007005a 0x741a7400b803a 0xc14024834a801f))) (q (q (w 0x48c012401185e2 0x8d40b88280805b 0x3da024c0fd04d2 0xd82026c0e501d6) (w 0x20c07b40638136 0x184002800900cf 0x260438066800b 0x1604a800d0009)) (q (w 0xbaa006c073019d 0xd741aa83590342 0x19e164834c80c3 0xa60db802901b9) (w 0x6600c81c302c1 0xbc200bc045002d 0xc025404580c2 0x9e04880268007)))) (q (q (q (w 0x4ba010c01d0041 0x8b40ec40038006 0xabc16780208097 0x19c0ee82b7054e) (w 0xc9c1ae82f1069a 0xd2c1a2835506b6 0x7d40b6801d06ae 0x18601783488043)) (q (w 0xd3a036c3230695 0xd3a010c01d0042 0xd641aa82eb0096 0x73c1a7404b803a) (w 0x1be00e804b0696 0x8e1ae8023069d 0x18a038c37901ed 0x3401a4063811e))) (q (q (w 0x1bc1ae400d808a 0x30c040406f803a 0x1be00e806f006a 0x1f4037811f0085) (w 0x11407f833500d6 0x82021c01d069e 0x1ac079804300e6 0xcd4031806e8043)) (q (w 0x1ac010810900ee 0x35c16280708043 0xd3402f80390556 0x8b41ab835b041e) (w 0x4c032403986b2 0x16c0e0821f0082 0xa9c1ba801b00b2 0xb7c16c80ad0316)))))) (q (q (q (q (q (w 0x40c083827500ba 0x1b4175803901fe 0x1ec17d82f10022 0x8b4010807500f2) (w 0xc9c1aa8357041e 0xd2c1ad835906a2 0x3cc00e835d06a6 0x46035812f016e)) (q (w 0xcac19f82f700d1 0x4609780110027 0x8606180cb0095 0x3fc00680670045) (w 0x8b41a78035066a 0xcd2006c35d06aa 0x20401a800d0212 0xd7c00e835d0042))) (q (q (w 0xd62006c06b025e 0x4c0068021803a 0xb54130400d825e 0x3ec06b81a3012e) (w 0x1440848037038e 0xd5c178820f045a 0x75400e835b06aa 0x3c008800d039a)) (q (w 0x9840eb8222801b 0x71c0e481a302a6 0x84006800a801f 0xfc00f8000801b) (w 0x6c02c832900fe 0x54023805500a6 0xb3c16d821f001e 0xb7c16c818b06ea)))) (q (q (q (w 0xd1411680f304ea 0x9b40cd4001864e 0x5340f98207004e 0xd40408061001f) (w 0x2dc00080ff066a 0x83c1a3835306be 0xa32000c35706b6 0xd40db811d048a)) (q (w 0x70c1be8008802b 0xcda004c05500a6 0x24001824704de 0x40c040802f0692) (w 0x81410081b5002a 0xc1417d82eb0002 0x1ac1a9834705e2 0xd7c03d807900ea))) (q (q (w 0x741aa4001803a 0x4400680010007 0x92a000c00b025e 0x7241468153047a) (w 0xcd4062802b0052 0x83c1af8035023a 0x202004c35706b6 0x64c0048103001e)) (q (w 0xd4c0a681f3040e 0xaa41a44009868e 0x4400081cd0012 0x3403d82eb025e) (w 0xc005822d003a 0xc4010812f0026 0x13c1af803c8003 0x60188001025e))))) (q (q (q (q (w 0xe00e802d0685 0xa02004c04f0451 0x12005c10505ea 0x16138810b054a) (w 0x3600183030001 0xd3c02b819905a5 0x734115806b03b2 0x2c13f82eb03f6)) (q (w 0x8dc06180cb009a 0x3405f803b0506 0xc41ac8353068e 0x42c097801d0692) (w 0xca005c0030002 0x4bc000810b04d2 0xd2006c0030062 0x26c006800f866a))) (q (q (w 0x74000810b0016 0x7419e8003025e 0x3a005c025025a 0x3ec07c80e90136) (w 0x4bc000810b0112 0xc018800b0176 0x414024400b803a 0x408580a6801b)) (q (w 0x14000400f811e 0x2600c8008800b 0x42c19a835f0009 0x2400640118002) (w 0x2c0c4808f0546 0x26000810b01f6 0x340028335002d 0x2e000810b001e)))) (q (w 0xcd404f80090009 0x204008812e800b 0x408580048013 0x4bc004800b001e) (w 0xc05d8001000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1319549 : (runProg 5 (evenMask 217) (s1319549,get4 s1319549 0) p1319549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  intro h7 h31 h55 h59 h61 h62 h79 h95 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s1319549 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2474,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z3120 u123 123) u128 128),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1414,(R Z3963 u79 79),Z1414,Z1414⟩,(R u98 Z1936 98)⟩,⟨⟨(R u1 Z212 1),(R (R Z2619 u55 55) u59 59),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z966,Z3632,Z966,Z966⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z3979 u79 79),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,Z2054⟩,⟨⟨Z471,(R u126 Z2793 126),Z471,Z471⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z3784,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z4043,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,(R (R Z2195 u47 47) u59 59)⟩,⟨⟨Z614,(R (R Z2938 u59 59) u61 61),Z614,Z614⟩,⟨(R u18 Z1297 18),Z3866,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1794,Z4082,Z1794,Z1794⟩,Z2268⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z2484 u111 111) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u126 Z3220 126),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1426,(R Z3967 u79 79),Z1426,Z1426⟩,Z1958⟩,⟨⟨(R Z296 u66 66),(R (R Z2646 u119 119) u123 123),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u82 Z1000 82),Z3718,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z3986 u93 93),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,Z2083⟩,⟨⟨Z519,Z2859,Z519,Z519⟩,⟨Z1213,Z3803,Z1213,Z1213⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z4053 u93 93),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R (R Z2221 u111 111) u123 123)⟩,⟨⟨Z723,(R u126 Z3004 126),Z723,Z723⟩,⟨(R u82 Z1323 82),(R Z3897 u79 79),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1829 98),(R Z4094 u117 117),(R u98 Z1829 98),(R u98 Z1829 98)⟩,(R (R Z2302 u47 47) u61 61)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z2539 u117 117) u121 121),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u82 Z910 82),Z3325,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1438,(R (R Z3971 u79 79) u109 109),Z1438,Z1438⟩,(R (R (R Z2009 u71 71) u111 111) u119 119)⟩,⟨⟨(R u7 Z310 7),Z2690,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u82 Z1109 82),Z3735,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1643,(R Z3998 u109 109),Z1643,Z1643⟩,(R u98 Z2151 98)⟩,⟨⟨Z548,Z2898,Z548,Z548⟩,⟨Z1223,Z3831,Z1223,Z1223⟩,⟨(R u98 (R Z1745 u66 66) 98),(R Z4057 u93 93),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩,Z2230⟩,⟨⟨Z815,Z3071,Z815,Z815⟩,⟨Z1337,(R Z3924 u93 93),Z1337,Z1337⟩,⟨(R u98 Z1839 98),Z4139,(R u98 Z1839 98),(R u98 Z1839 98)⟩,(R u126 Z2367 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 (R u82 Z2587 82) 98),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z938,Z3500,Z938,Z938⟩,⟨(R u126 Z1539 126),(R Z3975 u79 79),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2039⟩,⟨⟨(R u65 Z440 65),Z2699,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1156,Z3760,Z1156,Z1156⟩,⟨(R (R Z1654 u95 95) u128 128),Z4021,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,(R u98 Z2163 98)⟩,⟨⟨Z588,(R (R Z2907 u119 119) u128 128),Z588,Z588⟩,⟨Z1256,Z3858,Z1256,Z1256⟩,⟨Z1777,(R Z4061 u93 93),Z1777,Z1777⟩,Z2254⟩,⟨⟨Z822,Z3113,Z822,Z822⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z3940 u79 79),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,Z1866,(R Z2457 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2476,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z3121 u123 123),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1421,(R Z3964 u79 79),Z1421,Z1421⟩,(R u98 Z1938 98)⟩,⟨⟨(R u65 Z227 65),(R (R Z2620 u55 55) u59 59),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z967,Z3633,Z967,Z967⟩,⟨(R u63 (R u31 Z1563 31) 63),Z3982,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,Z2064⟩,⟨⟨Z497,(R u126 Z2794 126),Z497,Z497⟩,⟨Z1182,Z3786,Z1182,Z1182⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z4050 u93 93),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2205⟩,⟨⟨Z615,Z2965,Z615,Z615⟩,⟨(R u82 Z1316 82),Z3868,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1796,(R Z4084 u109 109),Z1796,Z1796⟩,Z2271⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z2486 u111 111) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u126 Z3221 126),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1427,(R Z3968 u79 79),Z1427,Z1427⟩,Z1985⟩,⟨⟨(R u7 Z307 7),Z2647,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1052,Z3721,Z1052,Z1052⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3992,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,(R (R Z2115 u109 109) u121 121)⟩,⟨⟨Z521,(R (R Z2880 u55 55) u64 64),Z521,Z521⟩,⟨Z1216,Z3826,Z1216,Z1216⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z4054 u93 93),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,(R (R Z2222 u111 111) u123 123)⟩,⟨⟨Z777,Z3007,Z777,Z777⟩,⟨(R u82 Z1325 82),(R Z3902 u93 93),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1836 98),(R Z4098 u121 121),(R u98 Z1836 98),(R u98 Z1836 98)⟩,Z2329⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u98 (R u82 Z2577 82) 98),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z912 82),Z3335,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1439,(R Z3972 u79 79),Z1439,Z1439⟩,Z2011⟩,⟨⟨(R u7 Z320 7),Z2691,(R u7 Z320 7),(R u7 Z320 7)⟩,⟨(R u82 Z1113 82),Z3739,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1644,Z4006,Z1644,Z1644⟩,(R u98 Z2152 98)⟩,⟨⟨Z554,Z2901,Z554,Z554⟩,⟨Z1226,Z3833,Z1226,Z1226⟩,⟨Z1746,(R Z4058 u93 93),Z1746,Z1746⟩,Z2233⟩,⟨⟨Z817,(R (R Z3092 u59 59) u64 64),Z817,Z817⟩,⟨Z1341,Z3929,Z1341,Z1341⟩,⟨(R u98 Z1841 98),Z4150,(R u98 Z1841 98),(R u98 Z1841 98)⟩,(R u126 Z2369 126)⟩⟩,⟨⟨⟨Z158,Z2594,Z158,Z158⟩,⟨Z948,Z3505,Z948,Z948⟩,⟨Z1540,(R (R Z3976 u79 79) u117 117),Z1540,Z1540⟩,Z2042⟩,⟨⟨(R u65 Z446 65),(R (R Z2726 u55 55) u61 61),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3761,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1655 u95 95) u128 128),Z4027,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,Z2170⟩,⟨⟨Z590,(R (R Z2909 u119 119) u128 128),Z590,Z590⟩,⟨Z1264,Z3860,Z1264,Z1264⟩,⟨Z1780,(R (R Z4062 u93 93) u121 121),Z1780,Z1780⟩,Z2255⟩,⟨⟨Z823,Z3117,Z823,Z823⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z3945 u93 93),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,Z1867,(R (R Z2458 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2479,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z3122 u123 123) u128 128),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1424,(R (R Z3965 u79 79) u93 93),Z1424,Z1424⟩,(R u98 Z1942 98)⟩,⟨⟨(R u65 Z239 65),(R (R Z2642 u119 119) u123 123),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u18 Z972 18),Z3677,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3984,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,Z2070⟩,⟨⟨(R Z510 u66 66),(R u126 Z2799 126),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1210,Z3789,Z1210,Z1210⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z4051 u93 93),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R (R Z2217 u111 111) u123 123)⟩,⟨⟨Z617,Z2968,Z617,Z617⟩,⟨(R u82 Z1319 82),Z3875,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1827 98),Z4090,(R u98 Z1827 98),(R u98 Z1827 98)⟩,(R (R Z2297 u47 47) u61 61)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2487 u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z906 82),(R (R u126 Z3229 126) u128 128),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1429,(R Z3969 u79 79),Z1429,Z1429⟩,(R (R Z2005 u111 111) u119 119)⟩,⟨⟨(R u7 Z308 7),Z2652,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1076,Z3722,Z1076,Z1076⟩,⟨(R u63 (R u31 Z1572 31) 63),Z3994,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,(R u98 Z2145 98)⟩,⟨⟨Z522,(R (R Z2884 u55 55) u64 64),Z522,Z522⟩,⟨Z1217,Z3828,Z1217,Z1217⟩,⟨(R u98 Z1736 98),(R (R Z4055 u93 93) u109 109),(R u98 Z1736 98),(R u98 Z1736 98)⟩,Z2223⟩,⟨⟨Z792,(R u126 Z3010 126),Z792,Z792⟩,⟨(R u82 Z1331 82),Z3906,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u98 Z1837 98),Z4115,(R u98 Z1837 98),(R u98 Z1837 98)⟩,Z2333⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u98 (R u82 Z2583 82) 98),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 (R Z916 u66 66) 82),Z3439,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u31 Z1461 31),(R Z3973 u79 79),(R u31 Z1461 31),(R u31 Z1461 31)⟩,Z2021⟩,⟨⟨(R u1 Z417 1),Z2696,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u82 Z1120 82),Z3756,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1646,(R Z4012 u121 121),Z1646,Z1646⟩,(R u98 Z2154 98)⟩,⟨⟨Z558,Z2904,Z558,Z558⟩,⟨Z1228,Z3839,Z1228,Z1228⟩,⟨Z1752,(R Z4059 u93 93),Z1752,Z1752⟩,Z2242⟩,⟨⟨Z819,(R (R Z3096 u59 59) u64 64),Z819,Z819⟩,⟨Z1375,Z3931,Z1375,Z1375⟩,Z1852,Z2435⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z2615 u55 55) u59 59),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z960,Z3560,Z960,Z960⟩,⟨(R u126 Z1541 126),(R Z3977 u79 79),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2045⟩,⟨⟨(R u65 Z447 65),Z2753,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z3762,(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z4034 u93 93),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,(R (R Z2191 u47 47) u59 59)⟩,⟨⟨Z596,Z2920,Z596,Z596⟩,⟨(R (R Z1286 u93 93) u121 121),Z3861,(R (R Z1286 u93 93) u121 121),(R (R Z1286 u93 93) u121 121)⟩,⟨Z1789,(R Z4063 u93 93),Z1789,Z1789⟩,Z2261⟩,⟨⟨(R Z825 u79 79),(R (R Z3118 u123 123) u128 128),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z3961 u79 79),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,Z1882,(R (R Z2460 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2482 u111 111) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u126 (R u125 Z3209 125) 126),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1425,(R Z3966 u79 79),Z1425,Z1425⟩,(R u98 Z1943 98)⟩,⟨⟨Z263,(R (R Z2645 u119 119) u123 123),Z263,Z263⟩,⟨(R u82 Z997 82),Z3716,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z3985 u93 93),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,Z2076⟩,⟨⟨Z512,(R Z2802 u117 117),Z512,Z512⟩,⟨Z1212,Z3791,Z1212,Z1212⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z4052 u93 93),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R (R Z2219 u111 111) u123 123)⟩,⟨⟨Z628,(R u126 Z3003 126),Z628,Z628⟩,⟨(R u82 Z1322 82),Z3881,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u98 Z1828 98),Z4092,(R u98 Z1828 98),(R u98 Z1828 98)⟩,(R (R Z2299 u47 47) u61 61)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2499,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z907 82),Z3317,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1433,(R Z3970 u79 79),Z1433,Z1433⟩,(R (R (R Z2008 u71 71) u111 111) u119 119)⟩,⟨⟨(R u7 Z309 7),Z2678,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u82 Z1107 82),Z3733,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u63 (R u31 Z1573 31) 63),Z3996,(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩,(R u98 Z2148 98)⟩,⟨⟨Z546,Z2897,Z546,Z546⟩,⟨Z1222,Z3829,Z1222,Z1222⟩,⟨(R u98 Z1739 98),(R Z4056 u93 93),(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2229⟩,⟨⟨Z795,(R Z3015 u121 121),Z795,Z795⟩,⟨(R u82 Z1332 82),(R Z3919 u79 79),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1838 98),Z4122,(R u98 Z1838 98),(R u98 Z1838 98)⟩,Z2338⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 (R u82 Z2586 82) 98),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z917,Z3489,Z917,Z917⟩,⟨Z1538,(R Z3974 u79 79),Z1538,Z1538⟩,Z2031⟩,⟨⟨(R u65 Z434 65),Z2697,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1129,Z3758,Z1129,Z1129⟩,⟨Z1649,(R Z4018 u93 93),Z1649,Z1649⟩,(R u98 Z2157 98)⟩,⟨⟨(R Z560 u79 79),(R (R Z2906 u119 119) u128 128),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1235,Z3840,Z1235,Z1235⟩,⟨Z1763,(R (R Z4060 u93 93) u117 117),Z1763,Z1763⟩,Z2250⟩,⟨⟨Z820,Z3112,Z820,Z820⟩,⟨(R (R Z1389 u95 95) u123 123),Z3938,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,Z1854,(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨⟨Z194,(R (R Z2616 u55 55) u59 59),Z194,Z194⟩,⟨Z961,Z3620,Z961,Z961⟩,⟨(R u126 Z1542 126),(R (R Z3978 u79 79) u121 121),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2051⟩,⟨⟨Z460,Z2769,Z460,Z460⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z3763,(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1657 u95 95) u128 128),Z4037,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,(R (R Z2193 u47 47) u59 59)⟩,⟨⟨Z598,(R (R Z2933 u59 59) u61 61),Z598,Z598⟩,⟨Z1288,Z3864,Z1288,Z1288⟩,⟨Z1791,Z4080,Z1791,Z1791⟩,Z2266⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R (R Z3119 u123 123) u128 128),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1394,(R Z3962 u79 79),Z1394,Z1394⟩,Z1929,Z2472⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1319549 ok1319549)
