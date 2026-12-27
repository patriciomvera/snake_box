import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (lf 155655) (lf 11142112670088899674126) (lf 120410953375891) (lf 3408135)) (node (lf 927837190414786694) (lf 31339772796967) (lf 6241869909) (lf 3162451)) (node (lf 10268893333) (lf 1745101) (lf 66527500754985) (lf 3473789)) (node (lf 100616656707719) (lf 14832771277) (lf 16443662515) (lf 126456320278586))) (node (node (lf 13355901063) (lf 62125695688745) (lf 52232641470487) (lf 3195173)) (node (lf 114910844690577) (lf 66524279136297) (lf 1008927827197329564) (lf 3408225)) (node (lf 120407060603019) (lf 118211393151111) (lf 1117024664621220008) (lf 123154966773776)) (node (lf 7046897705) (lf 114912858267791) (lf 134706416484532) (lf 123159932829786))) (node (node (lf 13624254603) (lf 16174686377) (lf 16711868617) (lf 3244337)) (node (lf 14161436819) (lf 12550824107) (lf 15101304993) (lf 3391851)) (node (lf 8117414157133615890572) (lf 1646729) (lf 7584194667) (lf 119857237147676)) (node (lf 102816082665643) (lf 123709085573325) (lf 7852630109) (lf 133056611369066))) (node (node (lf 25839664226311) (lf 102816485367955) (lf 51133398212635) (lf 3547567)) (node (lf 47832446984199) (lf 12685058205) (lf 1612345848116297798) (lf 3506547)) (node (lf 1008894837687255184) (lf 129207314800843) (lf 13577380161131920359472) (lf 1966192)) (node (lf 11879686315) (lf 8855446076609906966672) (lf 8658034785) (lf 11879686315)))) (node (node (node (lf 1204363) (lf 97318524510351) (lf 1089990970819895442) (lf 3522833)) (node (lf 44531361898509) (lf 11437260579666835947558) (lf 6510321741) (lf 3424599)) (node (lf 50029725442067) (lf 56630151028807) (lf 13282196226605859799080) (lf 3383707)) (node (lf 127005338427527) (lf 15906480269) (lf 16309182643) (lf 136351925076026))) (node (node (lf 40133852274697) (lf 11215841098488869093392) (lf 1540282755446259734) (lf 3457321)) (node (lf 1812127763) (lf 11511308765289616048152) (lf 6510338135) (lf 3514795)) (node (lf 981886983818403986) (lf 1035941177416278150) (lf 1630362445917470794) (lf 133050571571216)) (node (lf 15637815465) (lf 114363102478478) (lf 1693423836756607032) (lf 133055537627226))) (node (node (lf 11476885643) (lf 1466419) (lf 15101239449) (lf 3424567)) (node (lf 29139004497941) (lf 33539064504349) (lf 1859683) (lf 3285391)) (node (lf 53328528777233) (lf 58829979623499) (lf 7584194605) (lf 131951865233436)) (node (lf 102816082649227) (lf 132505178595529) (lf 1711438234930479196) (lf 136355683172466))) (node (node (lf 43433863536647) (lf 1089971177462849682) (lf 12765570287955624935450) (lf 3260741)) (node (lf 118209782145171) (lf 4228341807) (lf 128108608643239) (lf 3408249)) (node (lf 1482925) (lf 1053962173263995018) (lf 132506990739632) (lf 136351119769646)) (node (lf 12685025453) (lf 50033618231379) (lf 3195139) (lf 12685025453)))) (node (node (node (lf 4764852231) (lf 96768768688294) (lf 7852499029) (lf 3277083)) (node (lf 44533509398541) (lf 100617327796375) (lf 123709890978005) (lf 3359067)) (node (lf 50031738707987) (lf 56630151012359) (lf 136904835915977) (lf 3506559)) (node (lf 1035927981128999046) (lf 44535523106831) (lf 7852679253) (lf 128656685744206))) (node (node (lf 2885804043) (lf 11879702697) (lf 14430036119) (lf 3326251)) (node (lf 5570256915) (lf 11584834534455804051498) (lf 6376054863) (lf 3359079)) (node (lf 15944730714125) (lf 12101532530700077023240) (lf 15906726115) (lf 102264782405656)) (node (lf 32438747504683) (lf 62128917192783) (lf 1990891) (lf 131956428636256))) (node (node (lf 1155085) (lf 32439284424723) (lf 16711950489) (lf 3359035)) (node (lf 99516339658901) (lf 4094124061) (lf 194621209395299) (lf 3457393)) (node (lf 123705863938201) (lf 58829979607051) (lf 132507057627309) (lf 1490998)) (node (lf 1053937981860438154) (lf 132505178595473) (lf 1056863) (lf 1053937981860438154))) (node (node (lf 113809185431691) (lf 7852204085) (lf 14832853147) (lf 3424585)) (node (lf 1253401) (lf 1540272) (lf 1044962122311188646) (lf 3506553)) (node (lf 56628003282983) (lf 6241755211) (lf 1990771) (lf 126456051843126)) (node (lf 15906349229) (lf 50033618214931) (lf 3326211) (lf 15906349229)))) (node (node (node (lf 10134610055) (lf 1450033) (lf 2007253) (lf 3522845)) (node (lf 88520417992845) (lf 12282282134) (lf 121510733389981) (lf 3490139)) (node (lf 10404369013426299748362) (lf 127007486189767) (lf 132506789159081) (lf 1179664)) (node (lf 3825541159) (lf 12322848423588720623630) (lf 136905641320661) (lf 123159664394326))) (node (node (lf 5033517067) (lf 11879686289) (lf 14430150809) (lf 3457327)) (node (lf 12013723795) (lf 103916399648939) (lf 106390194929471084095471648) (lf 3506535)) (node (lf 88521223397517) (lf 13490512009) (lf 15772442827) (lf 100066027552796)) (node (lf 58827831894059) (lf 62128917192777) (lf 1925307) (lf 131956831289446))) (node (node (lf 774704907479523466) (lf 11289920813158069854226) (lf 1117015867118911640) (lf 3522875)) (node (lf 30238247673863) (lf 12685107381) (lf 1892455) (lf 3359091)) (node (lf 10805780625) (lf 129206509478091) (lf 62129454063665) (lf 1785946)) (node (lf 4094009387) (lf 132506252353737) (lf 1056889) (lf 4094009387))) (node (node (lf 113811198697607) (lf 16443154611) (lf 1810525) (lf 3359055)) (node (lf 10330320810210796666888) (lf 12617908384) (lf 66528037642343) (lf 3375485)) (node (lf 56628540203047) (lf 14027432139) (lf 1666395641519816754) (lf 113262180548666)) (node (lf 34637770743847) (lf 12470512451469814947858) (lf 3482023) (lf 34637770743847))))) (node (node (node (node (lf 141838208024582) (lf 11142112670088899641358) (lf 133605092909203) (lf 3211535)) (node (lf 927837190347636870) (lf 34638441930791) (lf 6241869901) (lf 3277139)) (node (lf 10805780631) (lf 14228750536) (lf 66528037642313) (lf 3506557)) (node (lf 127005875314855) (lf 15906513101) (lf 134706483716275) (lf 128655343566906))) (node (node (lf 13356032135) (lf 62125695688721) (lf 1540282755446358086) (lf 3227941)) (node (lf 7674566190327676371080) (lf 66524279136281) (lf 1008927827197264028) (lf 3440993)) (node (lf 120409073868947) (lf 127007486173319) (lf 1925227) (lf 126453501706256)) (node (lf 89464347826477860678582280) (lf 113813078204559) (lf 2039929) (lf 126458467762266))) (node (node (lf 10403045515) (lf 132503030800529) (lf 14430052505) (lf 3162419)) (node (lf 7748434236364146507923) (lf 12550758555) (lf 123709890896033) (lf 3441003)) (node (lf 1318945) (lf 15638012041) (lf 7315742797) (lf 123155772080156)) (node (lf 96218878664843) (lf 132505178595533) (lf 7852630077) (lf 136355146301546))) (node (node (lf 43431850270727) (lf 102816619585683) (lf 50033349713947) (lf 3178821)) (node (lf 100615582834835) (lf 12684992669) (lf 1612345848116297766) (lf 3539315)) (node (lf 160532187676712) (lf 120410416439435) (lf 132507057856689) (lf 1982578)) (node (lf 12684992683) (lf 8855446076609906933904) (lf 8657969249) (lf 12684992683)))) (node (node (node (lf 9799024774) (lf 97318524477583) (lf 1744981) (lf 3490073)) (node (lf 44532435656719) (lf 11437260579666835947542) (lf 6510321693) (lf 3473751)) (node (lf 32437539397643) (lf 56630687899719) (lf 136905372803303) (lf 3408255)) (node (lf 127005875298439) (lf 8707854109071898132620) (lf 1099011914909499570) (lf 119860592590926))) (node (node (lf 92918464454791) (lf 11216124826914660876304) (lf 12617996332616565440534) (lf 3162411)) (node (lf 3422740499) (lf 1531963) (lf 6510338127) (lf 3539297)) (node (lf 981886983818403978) (lf 1035945575462789254) (lf 1630362445917470762) (lf 136349106503696)) (node (lf 15637749897) (lf 114363102445710) (lf 1693423836756508728) (lf 136354072559706))) (node (node (lf 13624369291) (lf 32439284441139) (lf 16711852185) (lf 3506487)) (node (lf 46731190542357) (lf 4094124085) (lf 63229100089443) (lf 3375473)) (node (lf 53328528744465) (lf 58829979639883) (lf 132507057873101) (lf 133051376877596)) (node (lf 129205167055019) (lf 114912858284177) (lf 1711438234930479164) (lf 129205167055019))) (node (node (lf 9961593089371192508422) (lf 1089973376486105234) (lf 12765570287405265141786) (lf 3293509)) (node (lf 118209782145159) (lf 4228309039) (lf 128108608413863) (lf 3424633)) (node (lf 12081004712) (lf 1053962173398212746) (lf 132506990543024) (lf 102266795671606)) (node (lf 11879686285) (lf 63227757764691) (lf 3227907) (lf 11879686285)))) (node (node (node (lf 4764917767) (lf 96768768688270) (lf 1745107) (lf 3293467)) (node (lf 44533509529617) (lf 100617260679318) (lf 123709890977997) (lf 3391835)) (node (lf 50031738707979) (lf 56630687883271) (lf 136904835915945) (lf 3539327)) (node (lf 1035927981531652230) (lf 52232104534087) (lf 7852679221) (lf 131955220676686))) (node (node (lf 5033287691) (lf 132503030849705) (lf 118211594469526) (lf 3359023)) (node (lf 12013707411) (lf 11584834534455804051482) (lf 1843297) (lf 3408231)) (node (lf 85837127663781805736280084) (lf 14027399367) (lf 15906726091) (lf 119856968712216)) (node (lf 58827026571307) (lf 53331750412305) (lf 1990875) (lf 133055940280416))) (node (node (lf 15944059559947) (lf 63225878470707) (lf 16711753881) (lf 3391803)) (node (lf 954848893111279762) (lf 4094074909) (lf 15705358563) (lf 3482023)) (node (lf 10805813393) (lf 12175256455500821782538) (lf 131957302050988) (lf 1523770)) (node (lf 1053944578930204810) (lf 132506252353741) (lf 1056831) (lf 1053944578930204810))) (node (node (lf 113809185431687) (lf 7852236853) (lf 14698569931) (lf 3162443)) (node (lf 13745439023113) (lf 1540256) (lf 127558852591782) (lf 3539321)) (node (lf 30239321546759) (lf 7315497035) (lf 64329148555347) (lf 128655075131446)) (node (lf 1433647) (lf 63227757748243) (lf 3350935) (lf 1433647)))) (node (node (node (lf 11208351879) (lf 26941189365777) (lf 1745045) (lf 3178785)) (node (lf 97317584773263) (lf 100617260679318) (lf 123709890928797) (lf 3539291)) (node (lf 102814874558611) (lf 113812943986823) (lf 1117024664621465768) (lf 102264245534736)) (node (lf 7046766631) (lf 12322848423588720590862) (lf 136905641320629) (lf 128657222615126))) (node (node (lf 9597722763) (lf 16174686381) (lf 15101255881) (lf 3506479)) (node (lf 14161207443) (lf 12685107379) (lf 12987084341976450596896) (lf 3539303)) (node (lf 121506840682645) (lf 1712329) (lf 15772442795) (lf 102265050841116)) (node (lf 58827026554891) (lf 53331750363153) (lf 1794235) (lf 133056342933606))) (node (node (lf 918828891648401546) (lf 102816619602099) (lf 1794139) (lf 3244349)) (node (lf 47830433718279) (lf 12685107373) (lf 57731273482311) (lf 3391859)) (node (lf 123705863905425) (lf 113813212455051) (lf 13577380161132188991568) (lf 1835104)) (node (lf 3020251149) (lf 123709085524113) (lf 1056881) (lf 3020251149))) (node (node (lf 783705509597364358) (lf 16443220149) (lf 53332555817037) (lf 3440975)) (node (lf 10330428900450345598996) (lf 178126521466952) (lf 62129454243913) (lf 3391869)) (node (lf 56628003266567) (lf 14832738507) (lf 1666395641519685682) (lf 117660227125306)) (node (lf 25841409253391) (lf 120410953392339) (lf 3514795) (lf 25841409253391))))) (node (node (node (node (lf 1138823) (lf 11142112669538808283150) (lf 981902380739747986) (lf 3244303)) (node (lf 1187857) (lf 34638441930775) (lf 6241869853) (lf 3359063)) (node (lf 1269787) (lf 1630279) (lf 66528037642281) (lf 3539325)) (node (lf 100617059360903) (lf 15906611405) (lf 16309313747) (lf 131953878499386))) (node (node (lf 13745036271623) (lf 62125695672337) (lf 1540282755446358038) (lf 3309861)) (node (lf 7674638247921714299016) (lf 66524279119897) (lf 995415378645057692) (lf 3473761)) (node (lf 120409073868939) (lf 127008023044231) (lf 59930565173323) (lf 128652524994576)) (node (lf 11879653543) (lf 114363102478534) (lf 1693423836756607080) (lf 128657491050586))) (node (node (lf 11476787339) (lf 16174686353) (lf 16711868569) (lf 3359031)) (node (lf 1220629) (lf 846779546229620890) (lf 15101206689) (lf 3457387)) (node (lf 18143888220177) (lf 1663051) (lf 7315742765) (lf 126454307012636)) (node (lf 129204361732267) (lf 114912858316945) (lf 7852499005) (lf 133057014022256))) (node (node (lf 43433863553039) (lf 133603213631667) (lf 12765570287955625001034) (lf 3195205)) (node (lf 100615582834823) (lf 851282596235411612) (lf 1612345848116068390) (lf 3252619)) (node (lf 1417385) (lf 129206509461643) (lf 132506789224625) (lf 2031736)) (node (lf 11611234445) (lf 8855446076609772716176) (lf 3162371) (lf 11611234445)))) (node (node (node (lf 1543626759) (lf 96218744414351) (lf 6241820755) (lf 3522841)) (node (lf 26939175837705) (lf 11437260579666835849238) (lf 6241820701) (lf 3490135)) (node (lf 50029725442059) (lf 56630687948871) (lf 132506789404873) (lf 3441023)) (node (lf 819750800968704134) (lf 1695823) (lf 2007157) (lf 123159127523406))) (node (node (lf 900812294652502150) (lf 11879702701) (lf 14430134471) (lf 3244331)) (node (lf 5570224147) (lf 33539064422427) (lf 6376087639) (lf 3162467)) (node (lf 1286173) (lf 7047028807) (lf 1630362445917274154) (lf 85772107743256)) (node (lf 1044931881915957384) (lf 113813011087502) (lf 16712114409) (lf 126458870415456))) (node (node (lf 13624500363) (lf 63225610018867) (lf 16711950537) (lf 3522871)) (node (lf 46732801187861) (lf 33539064438813) (lf 194620672491619) (lf 3408241)) (node (lf 1297054836503805968) (lf 50033081278475) (lf 132507057873069) (lf 136349911810076)) (node (lf 129204361715851) (lf 132506252353743) (lf 1711438234930348092) (lf 129204361715851))) (node (node (lf 9961593105863866925062) (lf 1482805) (lf 14832853203) (lf 3342661)) (node (lf 819738705199775878) (lf 1432179320012849198) (lf 127558852821190) (lf 3449251)) (node (lf 1368103) (lf 1679437) (lf 132506722107568) (lf 113261912113206)) (node (lf 15906250925) (lf 63228026200147) (lf 3260675) (lf 15906250925)))) (node (node (node (lf 4765048839) (lf 96768768655502) (lf 14832804051) (lf 3391773)) (node (lf 82208726765350394861289480) (lf 12282380454) (lf 123709890977949) (lf 3440987)) (node (lf 10404224881745549475850) (lf 12027664488512367419398) (lf 136905372803273) (lf 83572547584016)) (node (lf 1384489) (lf 43435743043599) (lf 8121131093) (lf 136353267253326))) (node (node (lf 2885902347) (lf 11879702673) (lf 15101255893) (lf 3408175)) (node (lf 14161191059) (lf 11584834534455803985946) (lf 12987084341976450695248) (lf 3424615)) (node (lf 85837127663781805736280076) (lf 1646791) (lf 15906726059) (lf 131951596797976)) (node (lf 58827831877675) (lf 62127843434513) (lf 1990843) (lf 136354475212896))) (node (node (lf 24740957921293) (lf 63225610002451) (lf 1008923978503880856) (lf 3473723)) (node (lf 1237015) (lf 4094009373) (lf 16242229475) (lf 3506545)) (node (lf 123705863938193) (lf 12175328513094859710474) (lf 130307833036972) (lf 1687630)) (node (lf 1417261) (lf 123709085556881) (lf 778303) (lf 1417261))) (node (node (lf 113811198713999) (lf 12685058227) (lf 14698569883) (lf 3244363)) (node (lf 31337759301653) (lf 12617908384) (lf 127008761233574) (lf 3187075)) (node (lf 56628540153895) (lf 6241787981) (lf 64329148424243) (lf 131953610063926)) (node (lf 26941189349415) (lf 63228026183699) (lf 3416479) (lf 26941189349415)))) (node (node (node (lf 13355835527) (lf 62125695688749) (lf 1761367) (lf 3244321)) (node (lf 114909770817679) (lf 66524279136309) (lf 123709890863261) (lf 3318163)) (node (lf 120407060603027) (lf 127008023060679) (lf 1080992019110232232) (lf 113259361976336)) (node (lf 3825606697) (lf 12322848423038629232654) (lf 136905641074869) (lf 131955757547606))) (node (node (lf 10403029131) (lf 132503030833297) (lf 16711950551) (lf 3522863)) (node (lf 12013756563) (lf 12685107371) (lf 12987084341976316379168) (lf 3342697)) (node (lf 8117414157133615939732) (lf 15638077641) (lf 1062978719843958954) (lf 113260167282716)) (node (lf 58827831861259) (lf 62127843385361) (lf 133056612221114) (lf 136354877866086))) (node (node (lf 1171471) (lf 100617462112403) (lf 52233044189267) (lf 3244351)) (node (lf 47832447000599) (lf 12685107357) (lf 57731273482279) (lf 3424627)) (node (lf 15100813465) (lf 120410282221707) (lf 13577380161132188991536) (lf 1884262)) (node (lf 7315234859) (lf 132506252353681) (lf 1056865) (lf 7315234859))) (node (node (lf 927820697673220230) (lf 1098981675319574676) (lf 6510321755) (lf 3457359)) (node (lf 10330428900450345598984) (lf 1679561) (lf 62129454243881) (lf 3416479)) (node (lf 100617059377319) (lf 15906480331) (lf 1666395090623021106) (lf 119859250413626)) (node (lf 11142112670088899674150) (lf 133605092925651) (lf 3547567) (lf 11142112670088899674150))))) (node (node (node (node (lf 1204359) (lf 97318524510375) (lf 1089988771796639890) (lf 3490065)) (node (lf 26939175854093) (lf 30239992635415) (lf 6510321749) (lf 3408215)) (node (lf 32437539397651) (lf 47834058006599) (lf 62129453998121) (lf 3359103)) (node (lf 127005875364007) (lf 14832738445) (lf 16309313715) (lf 133053390143546))) (node (node (lf 22541666230281) (lf 62125695639569) (lf 1540278906820018198) (lf 3326245)) (node (lf 1204243) (lf 66524279021593) (lf 6510338139) (lf 3490145)) (node (lf 981870491076804746) (lf 963883583378350214) (lf 59930564976683) (lf 131951059927056)) (node (lf 15637749927) (lf 936862535504150670) (lf 13872528070710125199416) (lf 131956025983066))) (node (node (lf 13624270987) (lf 8855234388183685070992) (lf 16711950549) (lf 3408183)) (node (lf 15944596496403) (lf 1548349) (lf 123709823778976) (lf 3539307)) (node (lf 53328528777241) (lf 50033081294923) (lf 7584194637) (lf 128653330300956)) (node (lf 102815948431499) (lf 123709085573321) (lf 7315628093) (lf 136355548954736))) (node (node (lf 43433863536651) (lf 133602945163411) (lf 12765570287955625000986) (lf 3227973)) (node (lf 118209782161559) (lf 4228341815) (lf 1612345298024710182) (lf 3375481)) (node (lf 1482921) (lf 1053955576194228362) (lf 132506990739664) (lf 123156980039726)) (node (lf 15906218155) (lf 1728595) (lf 3187075) (lf 15906218155)))) (node (node (node (lf 2617368583) (lf 792729753094504590) (lf 5704933397) (lf 3244315)) (node (lf 44531361882121) (lf 11437260579116744491030) (lf 6241755165) (lf 3539287)) (node (lf 50031738724379) (lf 47834057990151) (lf 132506789404841) (lf 3473791)) (node (lf 1035923583082487942) (lf 44535523139599) (lf 8121131123) (lf 126457662455886))) (node (node (lf 1812062219) (lf 132503030849709) (lf 14430134423) (lf 3309867)) (node (lf 3422773267) (lf 34638576050203) (lf 6376087631) (lf 3342691)) (node (lf 33537319477275) (lf 7047094345) (lf 1630361895557480490) (lf 1245208)) (node (lf 1400875) (lf 1712209) (lf 16712106216) (lf 128657893703776))) (node (node (lf 7453250302387237781643) (lf 63225878454323) (lf 15101141145) (lf 3309881)) (node (lf 99516339626131) (lf 4094124077) (lf 194621209362531) (lf 3441009)) (node (lf 10805813401) (lf 58829174300683) (lf 130307900154029) (lf 1425454)) (node (lf 1053944579064430763) (lf 123709085573265) (lf 1711438234393477180) (lf 1053944579064430763))) (node (node (lf 96216999387275) (lf 3825639475) (lf 14832853195) (lf 3211591)) (node (lf 963853893275631750) (lf 12685025441) (lf 127558852821158) (lf 3473785)) (node (lf 30239724216359) (lf 5436448843) (lf 1085497268139327664) (lf 119858981978166)) (node (lf 12684992653) (lf 63228026216531) (lf 3293443) (lf 12684992653)))) (node (node (node (lf 79187223900077411688054791) (lf 96218677297294) (lf 1810645) (lf 3490077)) (node (lf 82209907356971112272592904) (lf 12282380438) (lf 121510733455517) (lf 3473755)) (node (lf 10404368996933625331722) (lf 118211393167559) (lf 136905372803241) (lf 85771570872336)) (node (lf 3288670247) (lf 12322848423588720623686) (lf 8121131061) (lf 119861129461846))) (node (node (lf 5033385995) (lf 16174686383) (lf 16711868629) (lf 3440943)) (node (lf 10403111059) (lf 11584834533905444192282) (lf 12987084341976450695200) (lf 3457383)) (node (lf 85837127663781805736230924) (lf 15638012103) (lf 130307900137643) (lf 1277980)) (node (lf 32438747488267) (lf 62127843418129) (lf 1925339) (lf 128658296356966))) (node (node (lf 42333143965709) (lf 63225878437907) (lf 1117010369560772760) (lf 3506491)) (node (lf 47830433718291) (lf 11658617006051033448476) (lf 16242262243) (lf 3539313)) (node (lf 15100813469) (lf 120410416455883) (lf 1974385) (lf 1753174)) (node (lf 3288703019) (lf 132505178579089) (lf 210015311609918) (lf 3288703019))) (node (node (lf 113811198697611) (lf 12148170901) (lf 990912328639266970) (lf 3342667)) (node (lf 31338296188951) (lf 1441952) (lf 1908841) (lf 3219847)) (node (lf 30239724199943) (lf 7315628109) (lf 1666395641519816786) (lf 136351656640566)) (node (lf 26941189349391) (lf 12470404365078758055954) (lf 3449251) (lf 26941189349391)))) (node (node (node (lf 11208417415) (lf 26941189333009) (lf 52232641470535) (lf 3178789)) (node (lf 114910844559503) (lf 31339772715033) (lf 1008927827197329612) (lf 3375457)) (node (lf 102814874558603) (lf 127008023109831) (lf 1117020816129196200) (lf 119856431841296)) (node (lf 7046832169) (lf 114912858300615) (lf 136355885498548) (lf 136353804124246))) (node (node (lf 11476770955) (lf 11879653521) (lf 15101255833) (lf 3211569)) (node (lf 14161240211) (lf 12685107355) (lf 15101305041) (lf 3359083)) (node (lf 8117414155484147122316) (lf 1908937) (lf 1941613) (lf 117658213859356)) (node (lf 10994520702001000833034) (lf 62128917192721) (lf 8657936445) (lf 131957099724906))) (node (node (lf 25839664226315) (lf 133602945179827) (lf 51133398278171) (lf 3350935)) (node (lf 47832446984211) (lf 103916399665309) (lf 57731273252903) (lf 3473779)) (node (lf 15100813457) (lf 129206375243915) (lf 13577380161132188794928) (lf 1917034)) (node (lf 4094042157) (lf 8265082710607389065360) (lf 8658034801) (lf 4094042157))) (node (node (lf 927837190414786698) (lf 1499191) (lf 53332555816989) (lf 3490127)) (node (lf 10330428900450345582600) (lf 1745097) (lf 66527500755017) (lf 3441021)) (node (lf 127005338443943) (lf 13758980237) (lf 16443662563) (lf 123157785346106)) (node (lf 11142049619144025096206) (lf 133605361377491) (lf 3383707) (lf 11142049619144025096206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9e39082230ecd 0xea23e5c33b0605 0x1ac23e6c3ad0666 0x1bb431b47cf8e12) (w 0x1ea3e9c6b50fa3 0xf141d447d5808a 0x1bb437547d780ea 0x1bac37686ce8fb3)) (q (w 0xc0a3eec5610fb7 0x1c2431944438886 0x1bac37686a28c67 0x1f8627c85a48fbf) (w 0x1f8e2ff87070bad 0x1c1a3f2c7090dcd 0x175c34f87e78e12 0x1b9a3f5c4bb0fd3))) (q (q (w 0x1f8427087ed8f9e 0x1c2432847ef89f2 0x1ee41df87228ca3 0x1fc61df87188e47) (w 0x1a7431247f38ec2 0x1fd617d81630cd6 0x139c35bc5f90d6d 0x1f9e3f386e68fef)) (q (w 0x169a3fcc7e10bae 0x1f9432247fb8dce 0x1f9619e85208c8b 0x1f2a3fec1a70a41) (w 0x1ffe1d587cb86f2 0x1c1c400c7090d95 0xf141e583028e0f 0x181e35486069007)))) (q (q (q (w 0x1f82402c17903f9 0x18cc36547dd8fba 0x175a404c1fd100f 0xc141d5480b8e22) (w 0xefc0a584ba901b 0x1ffe3ff83ac901f 0x20463ad84a70eb1 0x1d4c409c1b90401)) (q (w 0x1bd432148158e9e 0x9660b182590c3e 0xf0c321c35b0749 0x165c16585ca902f) (w 0xe0c2b448198bb2 0x14142ae481b8ada 0x200435842218442 0x20763ed855c8d63))) (q (q (w 0x17642a084f90b56 0x20860c384ee903f 0x208e37d86fd0d41 0x1a9a412c5ff0df1) (w 0x1b4c33e48278d52 0x20a612082f68cfb 0x192233fc6a90cfd 0x12b43ac482b8bee)) (q (w 0x20be1738752905b 0x474418c1210015 0x46c08f800a9067 0x1a463848690906b) (w 0x17ec32b48378d3e 0x20ee37e86529073 0x1be241cc8390d31 0x7a4172483d8d22))))) (q (q (q (q (w 0x1d6a41fc2f305ee 0xf1c18148418972 0x211618f83a49087 0x175a421c4931085) (w 0x6e43af470d8e1a 0x10e621c8442908f 0x4a2221c5f90c71 0xc0a094c12b0012)) (q (w 0x12c43ab412b8782 0x1bb434448498eaa 0x1a1638486849097 0x1b4c387484d8dce) (w 0x80c31cc5d70c72 0x18f62fe863c909f 0x84a428c84b0cf5 0x8b417a48538386))) (q (q (w 0x215e342869e90ab 0x16ba42cc6fd0df5 0x1a9c25c485b8352 0x8c40b545fb8bf6) (w 0x217e116816a90bb 0x1d42430c66305f5 0x21963a7886385d6 0x17ce0b185f30c4d)) (q (w 0x217a313c4a90eb5 0x72c108485f8462 0x21a611b82f090cf 0xa3c159883b0c8d) (w 0x21b641184bc90d7 0x1a4a33cc7090cf1 0x21be34386938dfa 0xc7c1d5487188ce)))) (q (q (q (w 0x17dc35a84e490e7 0x17742ec87b490eb 0x1d8c1f7875890ef 0x139435b868a90f3) (w 0x1f44324487b8852 0x1f460d4816a8c93 0xeac1d2804700f5 0xe941bd830290fb)) (q (w 0x10a43ab487f898e 0x1a2631b85f70d12 0x21fa440c2750529 0xba43a948838782) (w 0x220442f48858e9e 0x20b43ab4887830e 0x22260c384f2905b 0x134445c187042d))) (q (q (w 0x1dc1d583a90656 0x1eec1f787a2911b 0x16ec2da8878911f 0x15ac0f3821090f3) (w 0x1392448c3cd045e 0x1d743b0889389f2 0x22543588560912b 0x1ac63ae876109f2)) (q (w 0x1d7a313c6270ead 0x225e3b188958996 0x1d9244cc4cb0f5d 0x72410946b18d62) (w 0x153c29e489b80ee 0x159a0e2c359038a 0xcf428f454f8aa2 0x9aa44ec56b0ad2)))))) (q (q (q (q (q (w 0x85244fc2790b02 0x1c42450c17d0462 0xcfc2b647118d52 0xde41f248a38676) (w 0x22961d583ad0676 0x1e822fcc5f90da1 0x1afa368c743090a 0x22a637388a78e12)) (q (w 0x22ae2ad87db0b55 0xad2456c3230755 0x1b72457c2d10372 0x200435f46dd8dda) (w 0x1b62400c55d0d7f 0xe0c2aa47098e12 0x15b2458c56d0ad2 0xbf41c188b38a3e))) (q (q (w 0x1be245ac89d0aaa 0x22e629488b7914e 0x191a45dc7090d95 0x1b62323c6db0dfa) (w 0x15e42e68825904a 0x22f62e8825305a2 0x14b245fc6e70b55 0x1bfa35fc55f0d7e)) (q (w 0x1bae37585cd0bee 0x17442a084f91155 0x230642c86e89157 0x6e410286490511) (w 0x1792324c5d504a6 0xc30f88c38dea 0x6cc0dd88c582c6 0x231e2c787648377)))) (q (q (q (w 0x1b9a36dc6fd0db5 0x191c14548c98e12 0x16a2323c5d50af2 0x174436c85ff0dce) (w 0xa2c32285a88bff 0x17442ff857b0842 0x8642b544218baa 0x19160dc82048bff)) (q (w 0x14a236cc16d09cd 0x179400148cb868a 0x216436645e58bce 0x1b3601083aa8bcf) (w 0x74a466c58f0af5 0x1bf431a48cf83c2 0x852329c65311a3 0xbc2467c217119e))) (q (q (w 0x59c12088d385ca 0x6e43b448d582ca 0x85c3a747698f12 0x23662a0876091af) (w 0x2a46dc3c90605 0x94c15b48dd816e 0x5e410248df8baa 0x17f62fe865891c3)) (q (w 0x174424582d10b99 0x238e15185a88cb3 0x1be2472c17909cd 0x122c2e448e78ca2) (w 0x23ae29f85ca91d3 0x1582476c58f0841 0x1744477c3bf0446 0x23ce27c85aa91e3))))) (q (q (q (q (w 0x23d63ad84ab0ea9 0x238247bc81106c2 0x8dc3b048e18baa 0x1b1636986c491f3) (w 0x7a410948fb8caa 0x69410948fd83c6 0x240612982b291ff 0x1b02481c1b90a59)) (q (w 0x23ec29549058dfa 0xf241d548fb856a 0x24262fe82b0920f 0x1b02403c8070401) (w 0x1754297820111a2 0x198c37a868091a3 0x19ca1fbc2fb07ee 0x124442146738dea))) (q (q (w 0xce419b81ac8d03 0x210e2e888f28673 0xc0a479c5410b9d 0x242e2198317086a) (w 0x10ec48584130605 0x14bc1c984e6921b 0x17d42fb86c10d6a 0x6e410286350c6e)) (q (w 0x157a2fac5d50996 0x1bb435a45f78a82 0x1b0618f83ac8d6b 0xc0a487c4930605) (w 0xe0419d8911882e 0x245618b83a49227 0x159c2b581a90a3d 0x10d421d8302922f)))) (q (q (q (w 0x246e19084329233 0x17fa48ec44d0605 0x124448745ff8a7e 0x23ee2ea88fa921f) (w 0x22e62e888b90b9d 0x4aa48fc6c50a59 0xf341d2412b878e 0xc46186629243)) (q (w 0xa401288c385f6 0x3ec07e80cb018e 0x9444624029828a 0xf6418140fb8496) (w 0x248e0dc88fa81fb 0x249617e830108ad 0x249e17b81e905e5 0xcaa494c33b098d))) (q (q (w 0xcd419343398672 0x128418084a29257 0x128e1df84ba8943 0x1b52496c04b0759) (w 0xd841d2492f8d52 0x3a4075800a9263 0x24d612e82969267 0x61c14a493790be)) (q (w 0x57c1ea84c69273 0x175c3f385a89277 0x12da49ec58f0fcf 0x1a4c38547e98fd2) (w 0x25062eb8465127f 0xd1e1a3834d1185 0x15521a6c1f102d5 0x15042944943870a))))))) (q (q (q (q (q (q (w 0x251e285856c928b 0x252621488570975 0x230a4a5c14f05e5 0xc0a1f4c3f107d2) (w 0x15b24a6c44f0892 0x24724a7c21909ee 0xf4c07e491d888e 0x159c0f6894281fb)) (q (w 0xc7c21949518ada 0x23fe47f821692a7 0x25561d5801b10f9 0x255e02580430751) (w 0xd542f8865f0ced 0x24bc35349598006 0x24be2a6816a8d4f 0x256e0c1850f09dd))) (q (q (w 0x63a4aec23f05ed 0x1c44346495f834a 0x1c2c2eb47118bae 0x258e24587e892c3) (w 0x252a4b2c47d0fd1 0x1bf4385496785ba 0x172437dc5d70df6 0x19b633682fa8e17)) (q (w 0x1a324b4c6f90b95 0x17f4389468d8d52 0x25b62eb82b712d7 0x156a4b7c3650015) (w 0x25c627c87e10fb6 0x1c4c326c6610c99 0xe924b9c5d70516 0xe924bac305075e)))) (q (q (q (w 0xeb24bbc3a9003a 0x25e648d83210032 0x25da4bdc2d10565 0x574179497d879a) (w 0xe944bb832a92ff 0xa5c00f818e9303 0x20dc25c4983852a 0x1c1e38385d6930b)) (q (w 0xbec35686f50cc5 0x1a8c42584248cc7 0x262605d8296930f 0xbea4c5c18309dd) (w 0x8c19346678cce 0x13d24c6c4ed09de 0x50c25d43238646 0x13b43fe84f4931f))) (q (q (w 0x26461ac89808ffb 0x12d24c9c1a70a39 0xbea4cac42910ae 0x1f7c2d2466b8cd6) (w 0x1a6635486988fbf 0x25ae159896b0bad 0x119a4cbc23b02d5 0x131a49fc5d7127e)) (q (w 0xc341cb4999882e 0x267605c800a9337 0x138a4cfc50b0acd 0x177c3f049a182da) (w 0x238e2f088e28fc3 0x882407c5e3101d 0x177c3f742218bbe 0x128e2f184a28fdf))))) (q (q (q (q (w 0x21aa40ac8851029 0x12a44a4486b85ce 0x259625389649293 0x220a4cac4a91329) (w 0x17bc001488385fa 0x17c62f880028bdf 0xa2f4c5e90005 0x17b400145eb8bd6)) (q (w 0x5e30080168007 0x58a2f6c61f02c5 0x188c0b146018c42 0x58e31281628c3f) (w 0xbb20d1c6290345 0x199417d42ed8cba 0xbee33482fa8c43 0x175a198c6710661))) (q (q (w 0x1c3c2eb46238e26 0x185637e86148baf 0x68a198c6ed0661 0x1aa430541a38da6) (w 0x185e35486168c17 0x1832304c6610c11 0x198430c460d8cc2 0x189637a86ac8c33)) (q (w 0x17a2314c6f50c55 0x1bdc30045e98dee 0x188637b86208c03 0x187a2f5c6e50bd5) (w 0x1b94333461f8dca 0xe36480028c57 0x184a17dc6c905f5 0x1a742f746138d3a)))) (q (q (q (w 0x197634e866a8bdf 0x17c2318c65f0c61 0xba445745f18cbe 0x1986002888c8cbf) (w 0x5aa332c5dd12c9 0xc141d2466784fa 0x19ae011800a8cd3 0x22ca338c34b1335)) (q (w 0x1a762aa81ed02ca 0x43c4bd46a9922e 0x1b260f4816a8d5b 0x1b4e27f85010fe9) (w 0x14b2372c7070abd 0x9040b542ad855a 0x16a442684248ddb 0x1bde11d86ec8deb))) (q (q (w 0xda237ec3571301 0xeac1d2870f808e 0x15b40f685548e27 0x20f4234484d8ace) (w 0x121408785cf111b 0x1a4c4b048af85a2 0x259605d84049167 0x131a4bdc5f10d5d)) (q (w 0x55624e83d502aa 0x266e2af85e70b95 0x13dc4d1c16d09e5 0x269e289816a934b) (w 0x1b924d4c50b12a1 0x69414a46e58a82 0x26b620184329357 0xbd24d7c3250865)))))) (q (q (q (q (q (w 0x156a4d8c219058e 0x1b7433d45e78bce 0x18c188839a9367 0x26d61fa834680c7) (w 0x119a4dbc8590d65 0x37437a483d907a 0x119434c86b88deb 0x26e61a5830d09c2)) (q (w 0xb44087883d0b99 0x15dc29285c8907b 0xe72292c85908ca 0xcac1d5439d8cfa) (w 0xda402380051377 0x1ab42ba8466937b 0x37421249bf8b9a 0x270e00d800a9383))) (q (q (w 0x16a237ac2a30de9 0x25ec26646eb8dd6 0x14a4362868a92f7 0xd2c18684cb0846) (w 0x22a44a249c587de 0x22a62c784cb0fc2 0x25624e3c3af098d 0x121441e437386e6)) (q (w 0x2566170816a907b 0x27262a485470fe9 0xbdc17981e9048d 0x8ec16d82f49397) (w 0x273e2b282f6939b 0x26fa383c7070ab5 0x26224dfc485021e 0xc1421949898182)))) (q (q (q (w 0x274e00e843293a3 0x25024eac4f70acd 0x5b427749418696 0x8f40b549d789ee) (w 0x15042e4423d8486 0xc7428684ec8487 0x276612282f4863b 0x13b24edc4cd0af1)) (q (w 0x1a0c1fc49dd89ae 0xd9e1be836687f3 0x26ba341c25f02d5 0x256417949af81d6) (w 0xbdc120823b13bf 0xddc1b8852893c3 0x1af62f986bc86e3 0x17344f1c823096d))) (q (q (w 0x279e2c7824293cb 0x13ba4f4c0d50849 0x12da4f5c4f5066e 0x27542704987930e) (w 0x27b613a826893ab 0x21324f7c0fd098d 0xc3421149f1867e 0x27d621a89ee93e7)) (q (w 0x143617e850d1099 0x12e24fbc2650529 0x125c18149f98916 0x91417b44978932) (w 0x27ee2c685ae8933 0x202a4fec67310c1 0x208c2e745fb8bf6 0x122c16884b91047))))) (q (q (q (q (w 0x13b4011818c93ff 0x14541814a0189de 0x110421b83029407 0x281e28884ec940b) (w 0x263627683351319 0x2826229844b0605 0x6fa505c54b0acd 0x15da314c5ed0c52)) (q (w 0x1682506c70d0dba 0xfb44da4a0f84f6 0x284612d816a936b 0x284e14c82970306) (w 0x285625b883708d1 0x27ca50bc3af0ad9 0x3f450549f387de 0x1c4638889f29417))) (q (q (w 0x14324f9c3af0ad5 0x3542194a198676 0x198e33184ce9437 0xbc250ec2e312b1) (w 0x9944c14a1f85b6 0x134431285ec9443 0x17b61a2866889a3 0x11924dfc2d1137d)) (q (w 0x1a1434884230bda 0x28962a583029447 0x2602513c31f09d9 0xd52514c3a5066a) (w 0x63a1aac8610ce6 0x12e2515c5170a16 0x157a516c3bf0292 0x9342bc4a2f8d4e)))) (q (q (q (w 0x163c2e64a318b26 0x5433783149467 0x138a00ac4e30c42 0x169a0bac50102ea) (w 0xfbc51142818502 0x140618284e0862b 0x1572310c01b0319 0x16bc17884f70432)) (q (w 0x288e0a982f28cdf 0x16aa51ac37b1221 0x1a6423449a5934a 0xdf42b34a379016) (w 0xf0c28588451473 0x28f621683a49477 0x236a51fc3590749 0xf2448a48db8786))) (q (q (w 0x264617e89909483 0xc7c422870f0755 0x26964d2828c8e1f 0x290e17e83170e25) (w 0x213234ec37d0d39 0x1a7448b4a399472 0x1c4c19b884c8d3b 0xf2417e85b30b62)) (q (w 0x156c35384ba948b 0x10cc1d18476948f 0x292e19784e09493 0x1022191c18b0645) (w 0x2dc4a94a4d8826 0xcfc3fe40bf817e 0x1f7c25d4a4f89da 0x1b8634686e08fbf)))))))) (q (q (q (q (q (q (q (w 0x632503c319140d 0x1a9c2b04a51834a 0x29561df84a314a7 0x108a52bc3ef0849) (w 0xfbc37a4a5987de 0x20e415a46f58b1e 0x297619a871294b7 0xad252fc2490529)) (q (w 0x19341464a618bfa 0xc0c1c2856694c7 0x299e28584ec94cb 0xbc2534c3c11239) (w 0x208c25b4a6b8432 0xb640b548238916 0x29be20c85a094db 0x28bc2514a718b5e))) (q (q (w 0x122c4f24a73877e 0x122c0a489e494eb 0x266e2e9899a93cb 0x1f7253bc2d50fe9) (w 0x16544e447dd89f2 0xdfc02d4a798b2e 0x189413789da80b7 0x140c2a088611392)) (q (w 0x1f842e584870912 0x163c2e685a90b4a 0x216434f87090ba6 0x9be35187d90d42) (w 0x174c28282a70b55 0x1896087846686ff 0x1ffa4edc2d10b9d 0x29ee48d83210826)))) (q (q (q (w 0x141628185051391 0xc0a12cc0af04b1 0x1f5a53ec49d0936 0x82c5284a7f86b2) (w 0x16cc3894a518036 0x8bc1094a818602 0x2a1603b83ac9507 0x85a543c4130809)) (q (w 0x21c247fc8ff0322 0x2472438ca5907de 0xbd2505c4471416 0x5fc2774a898286) (w 0x2a3629a856a9517 0x25924f9c53f13e5 0xde41b449658826 0x11ac4378422951f))) (q (q (w 0x2a461e784c690df 0x1392549c2e105e5 0x6423f6c5ab0fda 0x5fc1084a95834e) (w 0x29b616d8a6c82ff 0x25e254bc10f0cbd 0xeb4021800b08ea 0x23d431380bf063e)) (q (w 0x52439b4a999022 0x2a7614d87509537 0x1d943fe88a90eb9 0x23d41a2839f140a) (w 0x1d8c3af86270ec2 0x20442db85b309ae 0x2a644b8875c953f 0x281423b8765118e))))) (q (q (q (q (w 0x204431385d11226 0x1d8c2a08a9f075e 0xfec2db85b30ebe 0xf2c1e883030ec2) (w 0x204447a8627078a 0xf2e46e8476878b 0x1d9426588c70fdd 0x25c62d9876291bb)) (q (w 0x16dc3af4a9f91ba 0x1d7c3348a9e9543 0x21143ae8a050b6e 0x1d8431383c511ea) (w 0xb4439b46699022 0x2c47d811d153f 0x1d4c44b85410372 0x1d7c082897712ae))) (q (q (w 0x16dc23b85bb0b66 0x23d4422875d1022 0x22dc2954aa38c4e 0xb442a081b911e6) (w 0x16cc3a9875f112e 0x20442e885bb0b6e 0x248e1688922954b 0xb4432f88e711e5)) (q (w 0x125c5528736954f 0x1f5c3a78aa308f2 0x21143ae88110cd2 0x189c47a83c50ec2) (w 0xf1447a8627122a 0x23d403883a88cd3 0x1cc1d347d7878a 0x17fc29549158642)))) (q (q (q (w 0x1acc31e89050402 0x13dc0dc84e10d76 0x25443a9875f112e 0x16cc23b85bb0b6e) (w 0xc14422875d0baa 0x23d41d283a900ba 0x27522ffc8110c4e 0x248c32a853f0d6e)) (q (w 0x16cc3af88970cbe 0x1d4c39b88110b6e 0x17fc0828123023a 0xea418280750e9e) (w 0x20442008669074a 0xf1447a88450eba 0x1f5c00546698c4e 0x23d431389150cd2))) (q (q (w 0x1cc1d54669878a 0x10dc34e40738642 0xc7c18b87d78606 0xf1447b83570756) (w 0x189c40888f50cd2 0x19240b684f4922b 0x135c2dd87530d3a 0xd5c1818a810ec6)) (q (w 0x17447b875f13e2 0x1d9415180750e9e 0xd5c21c872f140a 0xe8c21980e90ea2) (w 0x1cc0058401122a 0x19a41b18627078a 0x80a039c8f51022 0x24cc31343c582da)))))) (q (q (q (q (q (w 0x1d8c21b88dc8c93 0xc5c3ae83030b66 0xd5c3138305063e 0x1cc3b088f51022) (w 0x245633488f70ebe 0x28143b288a912e1 0x20441ab83450c4e 0x19a447b875f11ea)) (q (w 0x135a491c0730ec2 0x189c5028a4f0b66 0x248c3ae49d59022 0xd5c039891513aa) (w 0x204447a866911ee 0x19a64f8869c80e7 0x23d431389790795 0x94c32343cb9022))) (q (q (w 0x1d8c44b8753118e 0x1d4415185b30b76 0x10cc06a88110c92 0x10e43978a050eca) (w 0x10c23b46478c4e 0xd8c1d283ad1226 0x204447a8647122b 0x245448983ca8c8f)) (q (w 0x10cc3238357074a 0xf2e40888f50c4e 0x1d84350885911e5 0x191e1d783c3097a) (w 0x21b61df886d11e5 0x173c028853f0715 0x1a8430c8859026a 0x162028c5d10d56)))) (q (q (q (w 0x248e2b5838b03d6 0x18ac066819b0c3d 0x19d409984e709c2 0x1be41a986190f9e) (w 0x173c0de81b50e0a 0x248c29f88b911f6 0x191c02884bd0776 0x21b43b0838d06da)) (q (w 0x1cdc16881490916 0x1b62028c5d10e32 0x1d4437c829b0f9e 0x281446388bd0cb2) (w 0x225c39b848b00a2 0x2f408e87530ec6 0x11dc2dd85b3020a 0x1cc3ad881108b6))) (q (q (w 0xc8400583050ebe 0x189c1e5843111ea 0x1d8411b856a80a3 0x16ec3a982d110da) (w 0x1cdc03d83850292 0x105c24b83a90606 0x174402884791226 0x1cc38c875b1022)) (q (w 0xf2c19083170ebe 0x1d3a028c8f50c4e 0x21b403b87610bfe 0x1d4c16889130752) (w 0x1443af85d10b76 0x125c39b814908f2 0x189c47a83cb062e 0x1cc38c875b1022))))) (q (q (q (q (w 0x1962066c81108e2 0x1a845028859118e 0x52424584bd0c8e 0x1d8c39b83af05a2) (w 0x16cc09089570ea6 0x14406684770b76 0x204447a86270ba2 0x1d7c03987190eb6)) (q (w 0x13643eb862680a3 0x33640888f506ae 0x3343b08a0511b9 0xd5c1cf85b30ec6) (w 0xf2c182831700a2 0x1d7c40888f50c4e 0x15dc45d855a80a3 0x17443b288c709f2))) (q (q (w 0x9241298a9c819b 0x1c24271857d02da 0x17442ad86cb0f9e 0x164c2c887f48337) (w 0x1c242958577036a 0x1e400543cb914e 0x12f63a7847180ee 0xf2c36585f70446)) (q (w 0x1ffc0cd84fd09f6 0xc0c1b6842d085e 0xfec20088f50ba2 0x1d7c2a085bb0ea6) (w 0x1d6c0398719077e 0xffc3b188970ec2 0x1441f386271022 0xefc2a080cd0882)))) (q (q (q (w 0x1cc38c875b0ec2 0x225c3b183e70ebe 0x144408862707fe 0x66e1e483a4819b) (w 0x1ad440a894f09c1 0xf2e36386c30c7a 0x6e41e5853f0a55 0x1dc01d874f0716)) (q (w 0x25dc182805d0016 0xc0c1e183a50752 0x11cc3a980cd1482 0x1d7c47a85bb08da) (w 0xffc44b83fb0802 0x146313881100a2 0x142066c1790ea1 0x9a2028c8110b6e))) (q (q (w 0xc7452743cb84f2 0xd5c26b8a050606 0x1443ae831f11ee 0x189c1fd83ff11ea) (w 0xa8c531431d9022 0x19242d287510de6 0x1d94463872f01aa 0xc74502843912a6)) (q (w 0x13b427a84f702da 0x17542e8876309ae 0x189c028875d063e 0x20441b1835711ee) (w 0xc7640885b311ea 0x244c005840108ed 0xeb442288110036 0x2a6447a8627063e))))))) (q (q (q (q (q (q (w 0x10e6028875d063a 0x110627a85b709ad 0x16cc47a831f0872 0x189c40880510eba) (w 0x20442d984408873 0x1443ae8627063e 0x23c43b0444191ea 0x18cc18186cb102e)) (q (w 0x13b410284f7067a 0x1d4c3af84d70372 0x1c642ea85bb0b6e 0x16cc02e884500e6) (w 0x1dc3a788110eb6 0xc7c18e83ad0872 0x23d4028875d0c4e 0x2452039c44102da))) (q (q (w 0xc7c21c807307f6 0x23d431380510eba 0x23242bb40519022 0x7d429540738fc2) (w 0x1adc362855d09c6 0x201a18ec5d10bf2 0x1c0219ec5f70372 0x2a3c1d5431d863a)) (q (w 0x11062a285ca8873 0xca621983350651 0x8940b1446d8802 0x189e0c382988bff) (w 0xea418f804d11fd 0x69c0c646478756 0x246a324c4ed09ea 0xcfc27946598826)))) (q (q (q (w 0x1f5e18f84f48db3 0xa5a403c31f0c91 0xa640c7816704d6 0x5ec0b888c49023) (w 0x5ee265857682e3 0x15ea40bc2230e35 0xe041f2486d84a6 0x22e636d857a87cb)) (q (w 0xa2245ec63d03f9 0x9c0d148c984a6 0x104c21687fe804f 0x237611d8a1e8347) (w 0x1aca478c31f09e5 0x1ace273852f120a 0x23d6408801b0531 0x7600d801d09e9))) (q (q (w 0x297a476c25311d9 0x17f40fe82b102da 0x23042e548f78c7a 0xc6e18d89069183) (w 0xf2442683370755 0x213628584ee8793 0xb9c12582cb0561 0xb9e18c86d88497)) (q (w 0x131a36cc8a31449 0xdec1b4490794d2 0x248e19b832a922b 0xcaa4a7c5410b95) (w 0x1544624979866a 0x31c09949d580a6 0x132c2bc4a258212 0x298e03287189483))))) (q (q (q (q (w 0x10f44244a818eaa 0xec43ad4a8f80a2 0x2a761da85609533 0x291e2f183b1148d) (w 0x12da551c47d0eb1 0xec41cc4aa58916 0x19ee43a867a9553 0x85a43ac9090c45)) (q (w 0x26142344aab839a 0x26162ea85d308fe 0x18be0df85ef0c5d 0x844556c1e303a5) (w 0x20be4178750955f 0x84c10880431385 0x2ac61a589849387 0x2ace16285b504d1))) (q (q (w 0x174c1a5888d11e5 0x23042d3488d8baa 0x23062a084f90ba6 0xc9a55ac2bd0421) (w 0x1f3c271432793d6 0xecc1df8792956f 0x2ae619f851e8f27 0x17fa55dc0fd0ad9)) (q (w 0x1abc26745ff8cba 0xd2c1cb44cf8be6 0x2ac61d88ab0957b 0xa6a1cec39d0d2d) (w 0x122c3a04697830a 0x163c3e04abf88fa 0x1ca62c787288f83 0x742560c58f0f51)))) (q (q (q (w 0x174c37a4ac38b72 0x2e455946f58baa 0x132c3b84ac5858a 0x17541ce8468958f) (w 0x17542e98986873b 0x2b2616c82f2930f 0x9841624acb82d6 0x8b4118816b05b2)) (q (w 0xed435f4acd8412 0x129235fc5d30696 0x1b42567c2fd05fe 0x2b3c49446d1957e) (w 0x2b462dc875e957f 0x1d6a569c5410ebd 0x122c39b4ad5877e 0x8c45654ad78eb6))) (q (q (w 0x2b6617b8865045a 0x2b6e2ed85f715a1 0xc0a56ec21905ed 0x8521eac3d507b6) (w 0x5aa1edc019003e 0x8bc0b54adf83ce 0x16c426a4ae18466 0xcfc4c94ae38a7a)) (q (w 0x29bc573c5af15cb 0xf8417e83e295d3 0xf8e103829487c3 0x2a22575c3b10971) (w 0x209c2af8aeb0432 0xec438087030bf2 0x2bb627c855c9513 0x1432577c4331091)))))) (q (q (q (q (q (w 0x15a2286c2ff01fa 0x19fc1cc4af18a16 0x2bce257834b1016 0x219257ac8690e9d) (w 0x1d6257bc25b10d2 0x225c3ae4af98696 0x2bf61a5846895f7 0x2bfe29f82c70b9d)) (q (w 0xa6403b80791339 0x28a2580c215052a 0x3a40b085990256 0x99c06180e30b16) (w 0x30e03b80750016 0xebc195843d1081 0x30c1d683a90f9a 0x4cc31280c507ce))) (q (q (w 0x1c0c30c8691104e 0x4a408787050df2 0x50c09682ab08b6 0x28240b040c3830a) (w 0x15ac1e183cd07a2 0x2bfc47987610253 0xd2c3aa8b010186 0x1214168812d068a)) (q (w 0x148c269845b0b7a 0xaac44285d50ba6 0x1d6a061c2f705e2 0x15ac1d78985098a) (w 0x22bc29f85410ec2 0x175417b81430186 0x2b42061c10f0ba6 0x216434348418a82)))) (q (q (q (w 0x176c2a08706930b 0x2bfe0dc852a8e0f 0x2a52581c2970ea1 0x2c1600380bb052e) (w 0x2c1e22686fd1239 0x1d62584c0750751 0x2c2e2a08aa19542 0x1c4a3e8c2390fa1)) (q (w 0x2c364c0832b06f6 0x1fde26587f70bad 0x28de174810f146d 0x2272587c2ab105d) (w 0x8c417b4b1183e2 0x2c5611a87189627 0x2a58bc2790529 0x13e43b04b1981d2))) (q (q (w 0x209641285ca9637 0x2c76249835d08ed 0x138c2db85b3112d 0x26de4db84e2963f) (w 0x8421a6c34d0ad5 0x2e41354b21808a 0x5aa591c299052a 0x2c9e5918b2582fa)) (q (w 0xbec51283f90c49 0x1be41a486190d22 0x150447988af0e0a 0x174c3b185b10ebe) (w 0xbee16884850baa 0x7c410881871139 0x1d521fcc16503c6 0x27e2594c00b00ee))))) (q (q (q (q (w 0x53c38c8737077e 0x191a4fcc14302b2 0x2c8410a464780ee 0x2cae17e894c9643) (w 0x2cb61e683dd1501 0x1b62597c5b10ec5 0x1b6645885af0832 0xf9c087834b10dd)) (q (w 0x2cc62d9858b0eb2 0x10a406a80dd1605 0x225c27086b90d1a 0x26043aa830d1662) (w 0x1cdc27b85ad06fa 0x8dc0ab881b0ad6 0x1cbc48e83d3089a 0x134c21e875708a2))) (q (q (w 0xa52581c75d0ebe 0x20ba598cb230576 0x2ad65988865156a 0xfbc52b86e10af9) (w 0x6a40d382148dc3 0xf2617e83c89667 0x252259ac5171161 0xb741794b37861a)) (q (w 0x2cee21a812a9673 0x163413e4b3d898e 0x17340628b3f8492 0x20ec42c81330566) (w 0x2592062c2d10c2a 0x10402d4615885e 0x16e0a78a928083 0x17da4b2c15912b9)))) (q (q (q (w 0x176451945f78bb6 0x23ce2ed88f29467 0x1a5a52bc4ad14ad 0x12bc338469781d6) (w 0x291e2558a468ce3 0x220a575c5e315d5 0x12bc38848838602 0x191e00286468e23)) (q (w 0x1baa553c5db154d 0x59459a46eb8ba6 0x1fe62ef87f8966b 0x1bf249ec5d91279) (w 0x12b443746fd85fa 0x29ce2f18a7290df 0x1f7a4f2c5dd13c9 0x178c4fc47df8bc2))) (q (q (w 0x26e625889b893f3 0x202174c2e911ed 0x270203fc07f000a 0x12b452c40818952) (w 0x23de2558aa88953 0x279a255c4ab15d5 0x9d457b49c18bbe 0x2506257894093cf)) (q (w 0x21c24ffc5dd13fd 0x12c44e24871895a 0xcf62ed833c938b 0x274a18ac4ad0629) (w 0x61414c49d38032 0x2aa624689c894b3 0x138a556caad041d 0x13ac54a4aeb8996))))))))) (q (q (q (q (q (q (q (q (w 0x209c25b4af78046 0x174c4114b418916 0xecc39e48238baa 0xb444114b438e2e) (w 0x2d1e0f381d2968b 0x1d625a4c2111642 0x28741784b4b8b66 0x2c3c5a4817d169b)) (q (w 0x2d1439b82ab110a 0x14d41084b4f8a7e 0x1cdc5a78b4d02fa 0xbdc0a18b0f168a) (w 0xaac442856b0a7e 0x22041724b4f875e 0x14d41094b5185e2 0x2d56077829696a7))) (q (q (w 0x2d440c3891d1571 0x152c17882e502ce 0x15ac2b68b0f0a9a 0x15522a6c2ab110a) (w 0x2c0c28f4b5185fa 0xb9413a855505fa 0xbc4581c2ab03e2 0x61c0be81570baa)) (q (w 0x2c3c15588851692 0x2d661a588ae96af 0x1d6c0ab854d16ad 0x15ac2b682f7169e) (w 0xc342724b4f875e 0xbc413a829696af 0x23f41784b5b82d6 0x9ac003818e96bb)))) (q (q (q (w 0x2d8613a8b3116bf 0x2d8e0c3817d1139 0x2c8410a8b0100f9 0x2d9600c82989603) (w 0x2d8c10a809d1602 0x14d45a44b018ad6 0x221417b8b010422 0x15da5b1c2ab161e)) (q (w 0x16dc26d8759136a 0x1d541cc839b00c6 0x13fc2b688b1079a 0x1c243ec85a509ee) (w 0x172c37c86ff0cf2 0x1d942e98763118e 0x1c640c3875d058e 0x17544ff875b02be))) (q (q (w 0x1cdc580853f0286 0xfe45b1817d169a 0x2c3c155888505e2 0x18e02e82f7169e) (w 0x136e1c185b10aa9 0x15b42a68b510a3d 0x17544ff875b030e 0x1cdc580853f0286)) (q (w 0xfe45b1817d169a 0x2c3c155888505e2 0x2d4a2bbc2f7169e 0xe0c2aa84db00c6) (w 0xbc41fc8b010aee 0xaac4428b0f05ee 0xfe626282f680c7 0x112c44b87cb0a79))))) (q (q (q (q (w 0x1d7426a84f709c6 0x61c04e81610ad2 0xb8c0f881e302da 0x22145938b2316ba) (w 0x1a7c3e782f10556 0x174c1fc875b0976 0xbdc0a185d5169e 0x1d5a225cb0f00c6)) (q (w 0x734186800b01d2 0x138c1098755112e 0x1d7404e83d109ca 0x13dc285816d02c2) (w 0x16bc14a801f0206 0x9ec13a82e116b6 0x1f3c225816702d2 0xfe43ad84bb0d3e))) (q (q (w 0x22145a785d50ba6 0xbdc0a182f10556 0x2c0a225cb0f00c6 0x1cdc5a2875b0a9a) (w 0x145c285853f169a 0x22142ea856d0ad6 0xbdc0a182f10556 0xc3459444db80c6)) (q (w 0x139414b875704ce 0x5b40c28103088a 0x78c04e821102c2 0x28740b5875d16ba) (w 0x1f3c27b85170a16 0x13143ad84bb0d3e 0x221417884db0896 0x17545a785d30556)))) (q (q (q (w 0x2c3c03182f70286 0x14fc2c685ca8a9b 0x15de2e985690b5e 0x1f2e2c585b30c29) (w 0xa540b684e30992 0x5a413d827516b6 0x145c285854d0eba 0x1f3c42c857709ee)) (q (w 0x1d6c25d869f0d42 0xb1c26d844b098a 0x18c17b82f10286 0x2c3c2ea85d3169e) (w 0xa540c3899280c7 0x9ec13a85af0676 0xa545b2899c8897 0x85459084db8532))) (q (q (w 0x17542e98a748a9b 0x1d7c06187588aef 0x287439b85b10b66 0xbc42a6818702fa) (w 0x30e58782ab110a 0x2b9a4c9c85911e5 0x13242c549b5830e 0xaac4424a7587ce)) (q (w 0x61c13d8ae89603 0xbc4580854d136a 0x30e58780630186 0x270a2a6c9b50531) (w 0x175443d49c38092 0x13bc4f5852090f7 0x85426d8b0e8a43 0x57c38c44db9642)))))) (q (q (q (q (q (w 0xed4593c75b1607 0x11e44e34b298762 0x9bc13884d0938f 0x9be35187d90fc2) (w 0x29e2268c5d30fd9 0x15842d58309033a 0x1f3c2fc87d91126 0x291c34f86a50d46)) (q (w 0x17542e984bb0fbe 0x1d9427c814302da 0x136c0c3875d0186 0x1d8417b8b29161e) (w 0x162413546a380c6 0x2414b82f104ea 0x6141948b0f0556 0x291e58784db030e))) (q (q (w 0x162a5a7c8c70ec5 0x1f2c5a74b518c2a 0x138c3f084c90b1a 0x1b2c36787cf0fb2) (w 0x30c3b284f902da 0x18c3b081870eba 0x1f2e26d8b0f0522 0x73457180470425)) (q (w 0x156c29f85410ebe 0x13e42e98a470f96 0x61c3ae80c30eca 0xbdc5948b0f09b6) (w 0x7363aa80630ec2 0x3a419480c1052d 0x61c0c281cd0016 0x17ba0e6cb0f09b6)))) (q (q (q (w 0x58c1cb839b0066 0x35c06d82a50cfe 0x134411282270d72 0xc34358889310f6) (w 0x1cbc38c81cd0eae 0x1a8c3ad815d02be 0x17542e987551652 0x1d9427c82f702da)) (q (w 0x136c0c3875d0186 0x7360318761161e 0x1214351cb4b0ec5 0x27543f08137118e) (w 0x36c07a86190dce 0x21ec35d87cf01ae 0xa9415384f91126 0xedc2ff40f58eca))) (q (q (w 0x165453c855b0aba 0x174c36586e70fc2 0xfa431245ff89f2 0x1214457834906a2) (w 0x2c7c2d887590ebe 0x174c4638a790ec6 0xd463b284f90baa 0x21642e58aa90b99)) (q (w 0x1f3c1a887e10dd2 0xc4c18585ff0d22 0xa9417882c701ea 0x50c0b685d3054e) (w 0x30c3b280630ec2 0x2c3c26d81870eba 0x57c38c815d0e5e 0x3d617b81570e6e))))) (q (q (q (q (w 0x12141f4c5b70eb1 0x2304375875f0bff 0xc2c189835105a2 0x1b9c3e7869109a2) (w 0x1d9427c85d30b56 0xd44113802686a3 0x1cdc07a85ab0dde 0x57c0ab872f0e32)) (q (w 0xbdc0b685d302ba 0x1d74061876509f2 0x1d8458784db030e 0x1d41d5402780c6) (w 0xd461d7871901eb 0xc1441384bb0946 0x174c2d584d10de2 0x134627c81430baa))) (q (q (w 0x12ec251830506a1 0x1bc43e788271126 0xd462ea85d30dce 0x152434f826f156d) (w 0x122c5a284b70a82 0x13e42ea85d305a2 0x5643f885608d73 0x674352872f0bf2)) (q (w 0x122c35c84b706fe 0x50c2ea85d306a2 0x29e21a8c4d109f2 0x17e4449855b0616) (w 0x1f7c34f86a50f9e 0x1cbc1df880f054e 0x1cdc0a9814f0e32 0x9c3ad84d106a2)))) (q (q (q (w 0x50c0b685d50ba6 0x30c3b284f905ee 0x2c3c26d81870eba 0x9e0e680630ec2) (w 0x8942a085c304dd 0x17e427185610ab6 0x1f7c34f86a50f9e 0x1cbc1df880f054e)) (q (w 0x1cdc0a9814f0e32 0x50c2ea85d306a2 0xef42f3426f89f2 0x150424282fb0b9e) (w 0x16c42d9875f0eb2 0x174c4638595169e 0x1cbc01384f90286 0x1cdc0af871902ba))) (q (q (w 0x1d6c17882c702ae 0x61c3ae81cd04de 0x1d840618765161e 0x136c0b682f700c6) (w 0x172c2428b0a804f 0x1f8437488590b9a 0x121447942fb8ba6 0xb1c01382fa86a3)) (q (w 0x1d6c0ab82f10e6e 0x1d9417b816d04de 0x136c0c3875d0186 0x73458780630ec2) (w 0x1d7c1a88758804f 0xbec5a785b10b66 0x21640ab873705a2 0x16ac26886e90eb6))))))) (q (q (q (q (q (q (w 0x1d7427c81cd004e 0x61c17b87610eca 0x2c3c2e984db02da 0x4da013c0c300c6) (w 0x2212031c0ff011a 0x2cc2013c2ab004e 0x694591408d834a 0x73612e82928187)) (q (w 0x2c52137c47f1429 0xbee5808027077e 0x1e321a8c27b0b5d 0x21ba268c721076a) (w 0x1dc00544db87de 0x13e440e87e08bcf 0x8642e98765118e 0x82c4dd46b9804e))) (q (q (w 0x113414b8295003e 0x247235dc5af04f2 0x1ae435d851d05fa 0xebc2ab8b0f09b2) (w 0x1d8c118822d02d6 0x16dc3af85410b66 0xed43aa82fb0eb6 0x2c0401382350e32)) (q (w 0x1984010899c8d73 0x24e44f584f50532 0x135c35c875d030e 0x2c3c1d785b70b66) (w 0x8d438c83b50eaa 0x22b2330cb01004e 0x9740ae80ef08e2 0x221c14a829905e6)))) (q (q (q (w 0x8c4116816b030e 0x1aee03c86cc8d73 0x82c03b899d0529 0x1ae435d89790756) (w 0x1aee58780271602 0x1d7c44b82af0d65 0xd94182834509b6 0x2c1d583a90ec6)) (q (w 0x5b4105818504be 0x1aec14c8297126e 0x19843ac86b90eba 0x8b40b583af083a) (w 0xed43aa8b0f0462 0x2c0401382350e32 0x243226dc2fb0eb6 0x61400583a906b6))) (q (q (w 0x198614c89370416 0x3a423884310755 0x1d5426d87570cc2 0x1d6c11a8719076a) (w 0x9c58783af05f6 0x10c435d42fb9602 0x97414a44db8756 0x1ace10584710cc3)) (q (w 0x8c4116816b09b6 0x136e58780271602 0x8c411686b302d5 0x1ace58780271602) (w 0x1cbc50e80d10281 0x5240a584790e6e 0x1d5c4a489950286 0xea418280410862))))) (q (q (q (q (w 0x136c3ad86b30756 0x1c6417d85d301aa 0x8c4116816b046a 0xa5a020cb01004e) (w 0x1ac20a0c5af04f2 0xa5c0b6827915ce 0x155c10c85d30532 0x8b40b5862705f6)) (q (w 0x2c3c58080270462 0x1ae6254875889b7 0x1041d5830509b5 0x82c0e684708d77) (w 0x8b40b580410d76 0x2c3c0138b010462 0x73650e82f28083 0x12ec23f81430e6e))) (q (q (w 0x8c42ea85d3096a 0x1d7235dc0271602 0x1b36182830d1112 0x1bae21480d509b5) (w 0x158427b86f18d9a 0x1a7c35286850bf2 0x2c3c2ea85d30d76 0xbec58080270432)) (q (w 0x1fc64c782f28f97 0xc3426d481d904e 0x2c3c58086270eba 0x38c072883089b7) (w 0x1cbc50e80d1027a 0x5240a584790e6e 0x174c4a489950286 0x5ac11a8719161e)))) (q (q (q (w 0x9c5808231045a 0x207436a40d181aa 0x1d7427b88870ac2 0x136c068830d0d9a) (w 0x17542e987cb0eb2 0x9c58082fb0432 0xd7c29e40d1961e 0x135414a875f040e)) (q (w 0x166c13c8a050a82 0x1d7427c87650b5e 0x14fc2b084f71112 0x52c3528a730bf2) (w 0x39c005872f101e 0x17542e980eb01d2 0x8d438c82fb0432 0x2c04118822d02d6))) (q (q (w 0x1d9209ecb0f004e 0x136e27b84f90b5e 0x138c35d83e9112d 0x1b2c36a87cf104e) (w 0x5b426d86bb8ac2 0xa643ae825f04f2 0x8642e98627052e 0x8c4116816b05f6)) (q (w 0x1b3658780271602 0x1b343e5c4310279 0x28ca068c0d10eae 0x10c407746cd85a2) (w 0x8412e815d101f 0x189c444829505e6 0x8b40b58187110e 0x2c3c0138b010462)))))) (q (q (q (q (q (w 0x16dc41e8758903b 0x15044e4875f07d6 0x5ac13685d50ba6 0x9c5808231045a) (w 0x1d5c39b82d11336 0x1d8c179843d02ae 0x1d942c6859b04f6 0x13e427e84fb09b6)) (q (w 0xbec10c881d0eba 0x2c04118822d02d6 0x1d54068875b004e 0x1bc240ec4f70082) (w 0x1d545808b0f0baa 0x158436586850082 0xbec0138219103a 0x97c14a46f18ba6))) (q (q (w 0x5ac272816d169e 0x9c5808231045a 0xabc2354831961e 0x29e41f3834b0d7e) (w 0x16c42c587590ebe 0x138c1bf84c90b66 0xa54073816d0e5e 0x1c642ea825f052e)) (q (w 0x2c3c116816b046a 0x20c4184858d0d22 0x155c28d86f10eae 0x1f8426c8b010462) (w 0x1f3c36787d90eca 0x9c10c85610d96 0x1d5440e85d305f6 0x1d943f08b4f0082)))) (q (q (q (w 0x20742b086cf0fb2 0xbec01385d30432 0x1d5c18686ea855f 0x1d6c2ea82af087a) (w 0x1a14020875501a2 0x86440e85610d96 0xabe2e982fb004e 0x643ac85b7119d)) (q (w 0x1d5c0778a57000a 0x1692184c0d5087a 0x1d8c1848765118e 0xbcc12f825d02ba) (w 0x61c4438627052a 0x1a143ec82af0eba 0x20742b086cb0d9e 0x1043aa80d10eb6))) (q (q (w 0xbec10c82ab0ba6 0x2c04118822d02d6 0xe6a020cb0f004e 0x1d5402e85791366) (w 0x135c18f8aab118e 0x574077899d0ec6 0x84124825f04ba 0xa5417984c9060a)) (q (w 0x221c31385211112 0x5ac17d85d5030e 0x155c3f28b0f045a 0x9c58082310082) (w 0x16cc30a829681a3 0x138c26482af8b16 0x1d8c12f829502da 0x1f642d2858d118e))))) (q (q (q (q (w 0x158436586cf0f9e 0x174c068875d09f2 0x8b40b582fb0432 0x2c3c0138b010462) (w 0x29d427140d18eca 0x1b2c34287cf084a 0x13e409e85610eae 0x61c358875d060a)) (q (w 0xa5c14a80d502da 0x8642ea85d304be 0x8b40b582fb0aae 0x2c3c0138b010462) (w 0xc26068875b0eca 0x109427185730b49 0x1b3c34287cf0fb2 0x4f42b087570d96))) (q (q (w 0x1ac43ae830509f2 0x17542e9816d030e 0x2c040138219161e 0x3543b282fb0aae) (w 0x17542e987f0827b 0x2a1bfc75b05f6 0x222426b80211556 0x158427c875d0a42)) (q (w 0x9741bf86a50bf2 0x1acc09e829504ea 0x5ac17d82190ba6 0x1f943b28b0f045a) (w 0x3441f0875b0462 0x1042ab8027046a 0x1aea09ec7631602 0xa643ae816d09f2)))) (q (q (q (w 0x8642e9813d0c4e 0x1d6c3b28b0f05f6 0x346580802701a2 0x16340c387dd0eb9) (w 0x34412f8309052a 0xbec10c85d30eca 0x2c04118822d02d6 0x1152068cb0f004e)) (q (w 0xcec081875b0f96 0xa544da859d098a 0x10422582f3052e 0x8b40b5855701a2) (w 0x2c3c0138b010462 0x1584353837e827b 0x9e42d784f7098a 0x34422582f3027a))) (q (q (w 0xbec2ab82190ba6 0x2c04118822d02d6 0x1060208b0f004e 0x29ca068c32709e9) (w 0xd2c297413d8a82 0x17542e9826e85f7 0x2c0402088f884df 0x16e44584027804e)) (q (w 0x5ac15e8211034e 0x21a411b8a1f05b2 0x21a2020c0270ea6 0xd0c0164309858e) (w 0xf441e68160864f 0x16bc20c8a0e8677 0xd0e120851705e2 0x23744f3826502d6)))))))) (q (q (q (q (q (q (q (w 0xdfe020888510ca 0xf4620c85b50b41 0x112e17882d90b5e 0xa5400f8a2b0dee) (w 0x2214432837f052e 0x2b0c162451b8082 0x1a9e00480b70c2b 0x13b4358c5b909ad)) (q (w 0x40c35380ef0862 0x146c16c859b05e6 0x16bc2258241031e 0xa5c14a801f1456) (w 0x219444288dd06fe 0x16e4442437f8082 0x146e27b85a48897 0xe6429f83af0ace))) (q (q (w 0x24143ec867f0a5a 0x7fc31a86370c76 0x1d6454088c70696 0x1d8c3aa875f0eca) (w 0x1f5402686c10e9e 0x5b42ea85d3035e 0x22140b486a701de 0xa5414b801f031e)) (q (w 0x146a0ffc16710ca 0xc1434a84ed0fb2 0xd2c242839d08d2 0x1d6439b8a81118e) (w 0x1d8c3aa875f0eca 0x135c2ea85d30e9e 0x10c025811f0d82 0x63c0ff82c5020a)))) (q (q (q (w 0x5a435380ef02ce 0xa5c14a801f110a 0x112c2da85bb10ca 0xbc4122821906fe) (w 0x1a9c14a801f0016 0x279c16c8865052e 0x7fe020888502d2 0x1d6c3ab83ef130d)) (q (w 0x16ec36887630eb2 0x574073814f0b6a 0x279c14b80d503fe 0x221416c82f30286) (w 0xbc20ffc04110ca 0x39c14b437f8482 0xe760ff86f681cf 0x1d6c3b188c70aed))) (q (q (w 0x104225451b8e6e 0x221450f816a8897 0x1ace1ce81ff0082 0x16d445881a71569) (w 0x112c35982f102ca 0xe740ff8041110a 0x7fe2e985a88083 0x150426589b70b95)) (q (w 0xef44e4439d8ba6 0x28840d289f68897 0x1aee1168a1e8d67 0x1eaa35fc58f0f89) (w 0x29b2375c74d090a 0x186438246f182fa 0xb5402a88f3026a 0x1f2e10382f080ab))))) (q (q (q (q (w 0x1cbc3b186f50ec9 0x22ec2ae46f58eb2 0x174c26584f90af2 0x7660ec86288fab) (w 0xb5e30f865b05ad 0x11f4314c5bb0eb1 0x1b5441384b90cb7 0x174c38c83bf0abe)) (q (w 0x1043b081430baa 0x2b640ab875b02a6 0xb5439b86d5905e 0x1043b081df0a92) (w 0x89c13982d68a93 0x174c2a085f70b92 0x17e442c8ad1004e 0x174c25c86a50d42))) (q (q (w 0xefc2a481430baa 0x55c3ad81530e32 0x1d844178ad90e6e 0x55c3ad865b0082) (w 0x9ce4178ad90e6e 0x20bc16bc4850c51 0x1dda3eec2730a93 0x8c417847778b1e)) (q (w 0x1fc621e87568fcb 0x175423288790ead 0x1d5c06e8a56903b 0x212c39787510ec6) (w 0x1d642da881d0d2a 0x7fa40ec82f0b76 0x1cbc3a887650546 0x172437f87d903ff)))) (q (q (q (w 0x174c40e843d169e 0x16d41a2815d0fba 0x2b642dc875f0a82 0x20c60208761105e) (w 0x7fa37ac6f50ead 0x1f644178ad902ba 0x174c5a785c90dfe 0x1d7c2a085b50fba)) (q (w 0x1043b0882f0b72 0x20f626283a883ff 0x119c0828acd05e1 0x175421586870d26) (w 0xe92437c0dd058e 0x11c44378305098a 0x20c43ee8879107a 0x1cbc43285bb0eb2))) (q (q (w 0x20bc3a88ad902ba 0x2072418c1ff0fe2 0x10f44178ad902ba 0x7fc41887550696) (w 0x16e42dd875f0eb2 0x2b620ffc82f0fba 0x1043b0882f1652 0x20762628a288fbb)) (q (w 0x20ba418c4f90b4d 0x20f602087611082 0x28ba437c2c705e1 0x58438c89f9077e) (w 0x174c4378219046a 0x20bc56c88650baa 0x9cc09680410ec2 0x20bc42081ff0eb6)))))) (q (q (q (q (q (w 0x1d6a0ffc0410ec2 0x1f741cc427382be 0x16e4417486f8baa 0x6fc318866c90f7) (w 0x4cc23381db081e 0xe401385d5026a 0x1f3c26d84e283b7 0x167c24285c90df2)) (q (w 0x2ba444b8759169e 0x5fc3ae85b50b76 0xb6416e816b0e6e 0x1d8441785d305b6) (w 0x5b443d883d0082 0x103e17888650422 0x136e10c883d0da9 0x103c26d85490e6d))) (q (q (w 0x85c33583aa8b3f 0x19ae01183aa8c63 0x11c643284710c61 0x1d5c4228afb0a55) (w 0x11a443c834503b6 0x50c43185d508ce 0x1d642da875f15b2 0x1bd20edc82f0b76)) (q (w 0x9e423885af0c8e 0x76c08282c504c2 0x1d6c0ae85b50b76 0xcbc1df83b709ee) (w 0x17e42af855d075e 0x1c0430c8691114e 0x167c47987050df2 0x136c39b87510e32)))) (q (q (q (w 0x8b411882ef02d6 0x174c2078219046a 0x1d844178ad910ca 0x1d7c41e81ff0082) (w 0x75c317432f90f6 0xe5c296855f0022 0x19e445385f910de 0x1be4380810d0212)) (q (w 0x174c24288f3111a 0x1d8443180270baa 0x1f7441e81ff0082 0x1d7c19787550696) (w 0xb74544410990f6 0x55c3ad847d11e6 0x16ec3ac81090e6e 0x20bc56c85d50ba6))) (q (q (w 0x20f40ff80410ec2 0xcbc3aa887b0ebe 0x31c06489d48213 0x1842063c1350266) (w 0x31a086c1190006 0x57439b872f01b2 0x174c25c875b02ae 0x20bc56c81430baa)) (q (w 0xcbe32d875a83af 0x152439b839782ae 0x209c2af822703ae 0x1c0438186190bf2) (w 0x1d8456c85d30e0a 0x20bc41e81ff0082 0xe5c56c41d78ea2 0xb5c39b4397905e))))) (q (q (q (q (w 0x1d844798397081f 0x72c3af81ff0082 0xe5e432882f0212 0x55c39b854903b5) (w 0xef41db87550eb6 0x229c1d78b29077e 0x1be40eb86190d22 0x1d8456c83970e0a)) (q (w 0x72c41e81ff0082 0x75e432882f0212 0x54c3ad88230e6d 0x75c38c81db82be) (w 0x20f40ff8ad90286 0x50c0ed41d7905e 0x20bc41e81ff15b2 0x3fc04785f683b7))) (q (q (w 0x25a031c063026e 0x32c079866d077a 0xd2403680630262 0x17a408686030696) (w 0x218c01380d90be2 0x1043b08ad90286 0x1c64054828503fe 0x186430686090ea2)) (q (w 0xdc38085f90e0a 0xe5c37c88a70a5a 0x1d7c41e81af03b6 0x219441781090396) (w 0x27e43ad406383ae 0x2b642ea806d82ba 0x23e0208761105e 0x184423080630229)))) (q (q (q (w 0x1cbc06c8003021a 0x209c2968037011e 0xe5c37c8703114e 0x20f401381d70152) (w 0x4240e5875f035e 0xe3a88865105e 0xa8c031c43d0ec9 0x175421280290eae)) (q (w 0x1c64346860b0006 0x4b407881610ea2 0xd24231882f15b2 0x23cc37c88a70a5a) (w 0x6bc020876103fe 0x4240e5875f107a 0x157206cc865105e 0x32c113866d0a0e))) (q (q (w 0xd2406c8133018e 0x185c56c81430ba6 0x229c29687010bf2 0x1d840ff88f30df2) (w 0x1d7c41e81af0082 0x219441781090396 0x17da06cc5f10e32 0x15c11383530fba)) (q (w 0x3640868135018e 0x50c01385f10cee 0x1c042fc861715b2 0x23cc37c88a70a5a) (w 0x6bc020876103fe 0x4240e5875f107a 0x31e38c8865105e 0x50c0638a250c51))))))) (q (q (q (q (q (w 0x20bc56c81ff0c2e 0xdc0298134818f 0x5c141802880a7 0x58c2ad865d065a) (w 0x174c1138091010e 0x9438085f910b2 0x5cc00b402980ae 0x19b41d285f3060a)) (q (w 0x2ca41de80890eaa 0x32401485f7075e 0x4cc02a80570196 0x21643058003026a) (w 0x941a287010bf2 0x229c2968053018e 0x1043b088f30df2 0x72c3af883d035e))) (q (q (w 0x7fc30b88650212 0x1c644178ad90286 0x4c407c40178ea2 0x20bc56c81430c16) (w 0x1b043ab4029804a 0xcb402e84290eba 0xef42ad809709f6 0xd2c1a487550cba)) (q (w 0x187c0b1860f0232 0x17542e98227044a 0x20bc56c8143004e 0x1a3430380410ec2) (w 0xea43aa4055868a 0x2541d78b2900ba 0x32c06480550bee 0x9400b8029026e)))) (q (q (q (w 0x1c6402980c70002 0x181c0018ad90286 0xd1438085f90c2e 0x23cc37c88a70a5a) (w 0x6bc020876103fe 0x4240e5875f107a 0x1d52000c865105e 0x12e425583af1612)) (q (w 0x17542e9815f0eb6 0x20bc56c814310ca 0x12e2001c0410ec2 0x1cdc0ab875b077e) (w 0xd1400187190002 0x23cc37c88a70a5a 0x2b640a185d50ba6 0x20f40ff80410ec2))) (q (q (w 0x4240e5875f035e 0xbc2000c865105e 0xe41782dd09b6 0x1cdc41782d70001) (w 0xb5c47940018006 0xc39b80010e06 0x1d7c0ff80410ec2 0x219441781090396)) (q (w 0x2b640ab840e8003 0x4350885911e6 0x20bc08481cb0ebe 0x1043b081ff10ca) (w 0x1a8442c88f3065e 0x7fc02087610002 0x20bc08481cb0ebe 0x122c4c9400190ca))))) (q (q (q (w 0x23c3ad87370d42 0x4397815d029e 0x7fc08481cb0ebe 0x219456c80410ec2) (w 0x187c1764001905e 0x156c2af819f0446 0xe01385d3077e 0xc38c815905e5)) (q (w 0x23cc16382d305aa 0x1a9435085f910b2 0xe2a0800104fe 0x5e2ea85d31459) (w 0xbdc11f82391595 0x1d4c2ea89f90053 0xc00b8719004e 0x14e2dc87528007))) (w 0x17e42b04055804e 0x21e014871880af 0x17542bb89e50286 0x44c0270ea6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491007),(1,46245582046358716908298269),(10,59485062437019035034756677438475403335),(11,106389641527147771350720529),(14,127008760782983),(19,516155),(20,12550668433),(32,1974335),(40,1835103),(41,1925178),(42,1925183),(43,15680308985534809243696),(45,12147990681),(49,15101255800),(54,1585355589789032542),(57,36574286205943719618429010),(63,113261375783055),(64,12618009843415447429145),(67,12550668304),(68,522470887317274653),(70,8929075412622390993065),(95,1040449725315375251),(97,8929061901823508881577),(98,69289822821467209631166137924623507482),(102,100062470725671),(104,8523413693231168536710),(115,118209782366361),(122,936862535235526801),(125,17833685210871661313736710),(126,132506252378321),(148,75264524664617517454729372),(149,123709286916303),(158,34156102444245892152426513),(160,1121523862846480534),(170,123708816728209),(177,222104838832168),(184,31131758528153741401669642),(186,13208413748962376736809),(189,13651113095330943262802),(191,1040428282691272873),(205,1085481323207401670),(209,118211661652110),(221,32340684347767820887670790),(226,8670987641972487217325),(230,11275600029),(236,18438258805648117498970122),(272,13577348635934796931113),(286,132503232192657),(289,14020102020550821240924),(293,1414162722278776874),(300,34456378341592113233592347),(311,29319808766377181814431770),(313,10805715040),(320,930969599633468175430514532391),(342,109411771653769707727052827),(343,1099011914909278386),(371,127007486189734),(372,130872971751863002314694698),(381,13355924648408021327914),(388,16174669885),(394,124829265653053476420935767),(397,1085481323139809415),(398,7727877866085110128723784175968303),(401,1040455772629557383),(403,1049431082355728518),(404,8486470663288824971398),(408,15532626928410053623816),(412,69521130730617819446427782),(413,8892272009660383592600),(414,279806790595928940866865324046),(417,136905439977641),(419,27506161805062804009533446),(422,8892267496166426804392),(424,136904768463029),(426,32039633624114613744893962),(435,1067481768373346442),(440,1630361895557636173),(441,32947139645564275264667654),(447,16174776489),(462,2353044274388731882417146300956710),(482,11142585555746422120462),(484,1085496166949920910),(485,1103514961828012178),(488,16443203764),(490,123709286916241),(493,96768768532615),(496,1080987069898670224),(497,824256600223375531),(498,8855446083207178027152),(500,1925210),(507,27204004159657838006304786),(508,15101206704),(528,299616552599009877521965965362),(540,70730204160228680669446282),(544,14020102020550418202669),(545,3481903),(549,34156176172668245277736977),(566,69521315270132641979064454),(587,121510733349021),(588,16174547089),(592,123160135155868),(593,12987016787982039646225),(596,1540294300586926150),(597,12987016787981905813536),(606,113809252540462),(615,4206317070397085155368),(616,8265069165717538734161),(640,1612398074985767010),(642,4464621032526035189812),(646,1085496168560730313),(653,74962330049130766921072672),(656,9150666051479267508390),(658,567652471836961079992657672206893076668498),(678,9187577558970112794774),(679,1085495067505434797),(747,233105055793214),(754,213856219643910),(755,932341339932188806),(757,218254266155014),(758,114363101438023),(759,222652312666118),(761,224853617901608),(762,2332742054721694262400277683683342),(763,1657386792460615728),(764,3481969),(765,38689205319407381120532512),(766,3547451),(767,15771344925),(768,216057524879400),(777,3318043),(778,56826413405907541311045770),(783,218256548134952),(784,819750800968704143),(785,237503102304318),(786,104575551798932480008347677),(787,127005875363990),(788,1531994),(789,218258695880776),(791,17531121683048928624328710),(793,3383599),(796,166584602312766),(798,3547439),(801,936862535705477259),(802,91277847263391892178780174),(803,7933036814229268979851),(804,8523413684433464967302),(806,3547447),(808,3383611),(809,2580783),(812,968391031765778567),(813,12550152285),(814,222656742391880),(815,11585037195888474431514),(816,100617462005907),(817,4206317070399232901192),(818,53332421361696),(819,9002857882568285814932),(820,74962293200719307437867211),(821,936862533154881671),(823,111230362982076263191945324),(824,100949254004974105169363023),(825,3187019),(828,3383631),(829,1508763056686546982),(830,3481935),(831,3514703),(832,1013431426891784399),(833,1094475326778867880),(834,3383639),(836,1364708341146238998),(838,3514711),(840,3383643),(841,3416411),(843,968374537145409671),(844,3514715),(846,74962293200719307437859016),(849,933978),(851,56826413405907541311021203),(852,74962293200719307437867208),(854,11584965139944509423645),(856,16242204859),(857,8966153550553756868782),(858,3449191),(859,3481959),(860,1540350927046369350),(861,12550791341),(862,198465338834984),(863,1090003059340124272),(864,1040449725315760270),(866,3481963),(868,103915929870504),(870,14020070494802264154141),(872,123159933321309),(873,36573880323514957748928556),(876,9187564046525251584172),(877,3416435),(878,3449203),(880,34760233299147434435690518),(882,38689795673765634493628464),(885,1117012564825276509),(886,132503232192684),(888,851283146192576679),(891,16174710961),(893,209465555796030),(894,8486488679886492393677),(899,4169446102999400841278),(900,3383667),(901,4722888959806357078078),(902,230906032537662),(903,70730683825120790760251596),(904,38689869442725882024812606),(905,8634058125577939419334),(913,8855473062466563088465),(916,1089950282781990928),(947,8264925050529462878257),(948,9150422825756194070571),(955,1116992770998689846),(969,1080977166776803345),(992,1089999760805240938),(997,103365838463143),(998,113813011112078),(999,3383655),(1000,128105185681553),(1001,2941231),(1002,20106926480521241346459497879342301232),(1003,1040455773166624934),(1004,3449209),(1005,3088753),(1007,36574286156395327020204064),(1008,1693419988130340967),(1009,227057741840446),(1010,12617900201),(1011,4722911482202540195896),(1012,4722803383716721180704),(1013,4722803383715915874336),(1014,38690090808164962095530022),(1015,4464634545523806453830),(1016,16711950422),(1017,131951059804241),(1018,3099395317540793450536),(1019,316947410622438425180156444710),(1020,4464634545523806421054),(1021,15200693644017212915768),(1022,9150666051479267770566),(1023,116562125701262),(1024,13392912720395093475376),(1025,116562259992721),(1026,91277699689437103546294314),(1027,69823804979453883109982342),(1028,13613976375965979590694),(1029,235304079048766),(1030,114363101986887),(1031,896299898865074310),(1032,599232499111764944048062873734),(1033,91277847263391892245962766),(1034,11142671185715952746510),(1035,6862837375892594237487),(1036,1711434386102509621),(1037,132506722082992),(1038,8486515701484189466785),(1039,4464621031426389114928),(1040,1044962122311065775),(1041,3984933603723761156125),(1042,1670905838284144700),(1043,3514721),(1044,16174620832),(1045,3449143),(1046,14631485535),(1048,113643749955257346237980728),(1049,120407060603014),(1050,102814874558598),(1051,2892123),(1052,2842939),(1053,3416379),(1055,102266662289564),(1056,12550283373),(1057,13872496541113814605880),(1058,1040449725382910154),(1059,128646820257835),(1060,14362984543),(1061,3449175),(1062,1121528813870399654),(1063,38689094494803559316766734),(1064,2810191),(1065,792729753295634571),(1066,103365838479520),(1067,2892119),(1068,3416445),(1069,136905573671081),(1070,98967926202540),(1071,12081045679),(1072,213310893555784),(1074,12215238719),(1075,1058448728581857446),(1076,16174776495),(1077,18136064257745605194104854),(1078,13651113095329265180727),(1080,4243165518152533065754),(1081,1040449725382910094),(1082,38689094494810157191938090),(1083,16644833409),(1084,12550070355),(1086,7674777888649368436870),(1087,68009899709672679297040544),(1088,103916131229862),(1089,1013423729370775712),(1090,12483674175),(1091,1040435430053781679),(1093,1040432130981970062),(1095,8929260079443331440723),(1096,8892344067255361183910),(1097,13208413754460270542886),(1098,128650578813027),(1099,133056611278947),(1100,8634085096041432768608),(1101,932347939015483531),(1102,9150670557827942449320),(1103,134702658117778),(1104,100617059377294),(1105,16174882992),(1106,8855446075509857976462),(1107,3383659),(1108,4464630041924447559754),(1109,36574175489444982246998072),(1111,38689611147776452572176413),(1112,1085496168627437740),(1113,190773858123838),(1114,74962293200719305290121384),(1115,3121515),(1116,1878064824006098994),(1118,15975159617400802197542),(1119,1855553423341846584),(1121,3099395317538511470598),(1122,1918659564040838266886),(1123,16643956851),(1124,93695994050526330485137446),(1125,1630414672786972770),(1126,1666398390298755122),(1127,8633913992245169733770),(1128,264948790594866604011866636302),(1129,837768498549981340),(1130,132503634780316),(1131,93469629595694),(1132,16107020395),(1133,132505379938511),(1134,16174768301),(1135,94904920018759747295854618),(1136,91277699838055891182370830),(1137,13872496542762679066649),(1138,13208332681418425950255),(1139,3121467),(1140,14020102020550485614621),(1141,1711498159119564860),(1142,36574249222369283047620663),(1143,111225898279992692725637137),(1144,1044962121573064870),(1145,1711429987989159996),(1146,599232499111764944048062873743),(1147,12322934001327489499150),(1149,267427390867306544109615136794),(1150,103915594293390),(1151,8486322025257252274310),(1152,94904919870141509616984090),(1153,13355929156954310008879),(1154,3416427),(1155,1121520017039024288),(1156,15975159623998677336106),(1157,8302003222551797006486),(1159,123709890977992),(1160,14832730312),(1161,1810641),(1162,1053963823470960778),(1163,9150670557827942711496),(1164,15101255884),(1165,968389382498336903),(1166,16711950540),(1167,1914089222441615402),(1168,1085491219147604166),(1169,1049465171377447046),(1170,136353804820632),(1171,1417376),(1172,123709823721632),(1173,117661570228358),(1174,932353984919879819),(1175,1085497818096238760),(1176,1058466322915647686),(1177,118209782145162),(1178,100617461874835),(1180,127005875388591),(1181,123709823754385),(1182,544998783139168312),(1183,38689094629935189986885658),(1184,38689574245281106435366974),(1185,130307833176236),(1186,1630365194696540234),(1187,1121528813870252208),(1189,12617752729),(1190,15101165721),(1191,14020102020550821240892),(1192,1085496168627806416),(1193,1040449725517127830),(1194,7674777888649368625296),(1195,114363102093451),(1196,103915392925853),(1197,1085494518957400233),(1198,11342708881),(1199,1035925232752582790),(1200,228707009282110),(1201,4722803383714707669021),(1202,11342651537),(1203,12550643865),(1204,1855553423006335036),(1205,38689094494810157191938074),(1206,38689094494809606832078874),(1207,1058459725509836934),(1208,1794162),(1209,38689094494807957900247062),(1210,113813010128967),(1211,114363102478471),(1212,126458200121478),(1213,3911169165215450349574),(1214,1085491219147604103),(1215,15101034649),(1216,8486466158589753508040),(1217,1035928531555958952),(1218,3121495),(1219,29319845718422571830214678),(1220,14161469587),(1221,1044962122311065769),(1222,1044962122311319758),(1224,8671005660219488985293),(1227,132503232192680),(1228,123709354016928),(1230,98416425255046),(1231,1121528814205984976),(1232,1612380482799722594),(1233,127558852591655),(1234,62480003920856322745138419141794258966),(1235,1121524415823511724),(1236,9187564044875917402320),(1237,100617260769449),(1238,1094492920239800467),(1239,1040449725516931207),(1240,10737918001),(1242,9187577558970112794791),(1244,2170475350252355925755882562535503),(1246,4746653365566915466453483746058440),(1247,63145348290971401981518527232611934237),(1248,14020070494803673833564),(1249,792729752087707787),(1250,34760602292582301121044559),(1251,123705796304977),(1252,4169455099202062680104),(1253,1080959579356135568),(1254,132503701921952),(1255,132506789224608),(1256,118211594076231),(1257,118211594018951),(1259,127008760471591),(1260,132503768924305),(1261,14020102016151365050397),(1262,1089999768255258822),(1263,94569275588765),(1264,16174547101),(1265,14056995498251604688928),(1268,1540314091997552722),(1270,1089975025887764626),(1271,1085491220020101280),(1272,1085496167017054409),(1273,132502963200081),(1274,1085491220020125856),(1275,133603213631654),(1277,16712007797),(1278,181974812164168),(1279,32644576221327636767703069),(1280,8560329705972183711912),(1281,1121528814004502732),(1282,16711868620),(1283,1121523315976560841),(1284,16711778457),(1285,1121528814138884321),(1286,38689906390261073732845630),(1288,842273747646120104),(1289,1040434330542112918),(1291,132506721845329),(1292,132506856513737),(1293,118211594469399),(1294,12684951709),(1295,12550799533),(1297,12617752721),(1299,1044962122311327951),(1300,1035945575999725770),(1301,9187564044322335940742),(1304,1666395090622799925),(1305,1711434386572542012),(1306,14832722120),(1307,316941063208429071974319644701),(1308,1085496168627699915),(1309,9187564043225576104141),(1310,968389932321726666),(1311,1058460275534569670),(1312,13651113095330943262770),(1313,8634058129426297249993),(1314,133606837706953),(1316,544759813907237043329574289551),(1317,13208332681419164295238),(1318,133055538421906),(1319,1117024664487215302),(1320,100067437764751),(1321,13023977838920633810992),(1322,316946806048821131824070918161),(1323,1540294300586926102),(1324,100617059221639),(1325,12802319643320634392602),(1326,8634058125577939419337),(1327,12282282035),(1328,15975159623998677270554),(1329,79170139185167),(1330,8892375600151817486536),(1331,1121528813870399686),(1332,136904298864847),(1333,1540145),(1334,12685107368),(1335,16443654324),(1336,136905439903924),(1337,34156139337734039571529745),(1339,25390246441299128285986845),(1341,968387729405624455),(1342,123709890822301),(1343,1058459725644292241),(1344,113259361722383),(1345,1085463729074946190),(1346,932356186829086859),(1347,119861130453138),(1349,1044962122311000233),(1350,1085496716772638891),(1351,16711794783),(1352,1013430876330262673),(1353,12148015261),(1354,1049465169229701254),(1355,11585037213481465929757),(1356,123152886276175),(1357,85768416796689),(1358,111225898279992691517685777),(1359,10469482555),(1360,868442),(1361,14630527069),(1362,12987084341976450203677),(1363,34156102421708652494954522),(1365,1058442130840731787),(1366,579413066993516285054074077322),(1367,70729134154481968390389898),(1368,2292177233700854618180047759187994),(1369,56826413423925238221193362),(1372,136355080093864),(1373,1085495068646342832),(1374,100949253964441708053258310),(1375,1013429776415981724),(1376,1089990964712218714),(1378,56826413423925238221193367),(1379,8486321992267675230262),(1380,12550840480),(1381,102815881298080),(1382,6899879516919020281999),(1383,121510666248348),(1384,1532010),(1385,15704399981),(1386,123152886276113),(1387,15033663581),(1389,1657427474793496624),(1390,1310769),(1391,130304208887976),(1392,132503232192687),(1393,1062978720112394410),(1394,131957033582759),(1395,1121530463741853863),(1396,9187568551774012211367),(1397,13208386729564038815782),(1398,111225898316026438285582384),(1399,945869184734249055),(1400,1121528814205984944),(1401,38689574240771459292577806),(1402,16174776366),(1403,128106460790951),(1404,119853948723275),(1406,104576031423286146071388186),(1407,13355929156955920621615),(1409,15100813328),(1410,8597218682273369743507),(1411,75264118786714899563806927),(1414,4746653366473757432139193024839814),(1416,74962293182682366792278184),(1417,11745435808),(1419,134702456807590),(1420,968374535333167238),(1421,131949516365927),(1422,8302021236950171861131),(1424,96768768655499),(1425,1089973376687440038),(1426,824257699600760999),(1427,10805313552),(1428,88518270001231),(1429,15101141145),(1430,1085491219280551951),(1431,1925234),(1432,1089975025954881702),(1433,128104850071694),(1434,1121528814071316649),(1435,316943783475972634528425705494),(1436,12550668445),(1437,123709488242895),(1438,1013430876867518624),(1439,846776245681037363),(1440,15827882929327721152541),(1441,7600761199081552486428),(1443,1067481767030907018),(1444,8744810635517526139046),(1445,1990746),(1446,11812536477),(1448,9003105606939157348503),(1450,7896030720146233507974),(1451,13208337187767973437478),(1452,316945295002213565533790887965),(1454,96768768712846),(1455,599232499111751435999570624679),(1456,599232499222458924238951006376),(1458,100616455184519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e0a18149010d 0x9c3a9800315a1 0x261a001c72f0eb6 0x1043b0409190f2) (w 0x1d4a001c003012b 0xb1204bc02712ce 0x1cba063c2df04b6 0xe0018737012e)) (q (w 0x25e35285f915b5 0x88c1df814b0972 0x1d843a785d50ba6 0x32601387530082) (w 0x32e11c823f1421 0x32438c815305f2 0x9c3a9800105ba 0x1a14185842881b3))) (q (q (w 0xfac2c9869f1392 0x261c04484b71046 0x146c28987570eba 0xa640d680d501d6) (w 0x28440ca81810056 0x32c17882c705b6 0x1043b085d50ba6 0x1d4c00082650ec6)) (q (w 0x1d6c39b8147004e 0x27ec3b2402b8006 0x174c1638a330b9a 0x158427b82f30113) (w 0x1a9435085f910b2 0x58400b8223077e 0x36439b802b0e32 0xc078875b0ba6)))) (q (q (q (w 0x1d8c02087610e9e 0x9c3a9800104ca 0x3240a987188057 0x9c3a982dd05ea) (w 0xb142dd812681b3 0x5ac0c0829481e7 0x407982d905b6 0x3ce00580270ea6)) (q (w 0x32438c81530051 0x1d4c005802b01e6 0xae001875b004e 0xb1406580c90e31) (w 0x1d4c00082dd023e 0xefc04b40c9804e 0x40658719002e 0x1043b080270ea6))) (q (q (w 0x58417940978432 0x1d5207cc0f101e7 0x3bc0c786c11562 0x3e411f8297052a) (w 0x10c2dc87590ebe 0xb1408281250096 0x9c3a98001012e 0x14020876101e2)) (q (w 0xac0648737028e 0x22204bc0030eb6 0x5c3b186a110b2 0x6940d4871913ee) (w 0xb6c177816b0052 0x32439b809705b2 0x1d6c01387530002 0xac02087610006))))) (q (q (q (q (w 0x1044208760802f 0xb1c41180270ea6 0xc3ad8737028e 0x2262da87628057) (w 0x36400b802b05e1 0x5e001875b002e 0xae16e811b0589 0x98c16280b7052d)) (q (w 0x3a40488756812f 0x1cdc0a3829701aa 0x400b82630056 0xc3ad80270ea6) (w 0x7440f08a1e802f 0x9c3a980090b72 0x278c4e0402b802e 0x2812048c5d50ba6))) (q (q (w 0x54c05084a10716 0x3bc123804d007e 0x7c0d281d10aa6 0xbcc14b829503c2) (w 0x4048876505e2 0xac00180f10eb6 0x5c16082bd0b76 0x16e43af85b50ec6)) (q (w 0x1043b080270ea6 0x2460a182f28057 0x9c3a982bd0056 0x7c14b4017802e) (w 0xa5a015c26513ee 0x32600f81811422 0x13d206cca110529 0xd2c31440f98d62)))) (q (q (q (w 0xe641a2853d0ebe 0x1f440f081ed1502 0x1d4c2ea8169143e 0x21a07fc38d004e) (w 0x1043b083b51652 0x91a043c0270ea6 0x106c08080d302a6 0x9f417982f10d4e)) (q (w 0x9c3a9816b05b2 0x10f407741018082 0xb1453980b70eb6 0x78438c81430206) (w 0x287c3e882f30432 0xa5c080816905b6 0x1d8401387530baa 0x2b9c0c585af034e))) (q (q (w 0x21c07f41018082 0x19e4262887d0eaa 0x1c6453986cb0eb6 0x86411c81430aba) (w 0x284416d8a1f05e6 0x13ac0d3818b0202 0x1d4c2ea85d315ce 0x13dc0208761004e)) (q (w 0x203a043c74f0b5e 0x16e426b84f50042 0xbcc01387530206 0x3640f480410a3a) (w 0x1d4c13189f70352 0xa5419f8299004e 0x9c3a982db05e2 0x2e41ed800a81b3)))))) (q (q (q (q (q (w 0x4062da875281ff 0x121439b4109804e 0x10cc19a8910821b 0x54c0af8ad6822b) (w 0x4c634b8b188233 0x3ba099c01b16c9 0x5a09ac43d08a2 0x9c3a9875b0cb6)) (q (w 0x5041328a6e826f 0x11442d780ef052e 0x96c2d04173887a 0xf443a9419584ca) (w 0x1ffc3aa41ad804e 0x9bc077834b0862 0x1cdc001808f01e2 0x41408f804308fa))) (q (q (w 0x16ec162875f0eb2 0xa5c0d6827b0b72 0x2c2d78419032a 0x1d4c00081730eb6) (w 0x61410b4003804e 0x5a40648294811f 0x16bc20c8a6f032a 0x9c3a980030056)) (q (w 0x10457340038002 0x2cc417841738316 0x3640b581a9032b 0x5cc14a825b0056) (w 0x9c3a980010b5a 0x2b84108402b8006 0x14740d4821082e7 0x5cc06c89a7067e)))) (q (q (q (w 0x414a825b0006 0x4da06cc0270ea6 0x414c80d9026a 0x1543af40d98056) (w 0x1d8427480870a82 0x16b40008a2b031e 0xc06c81a70056 0x15608f80c68057)) (q (w 0xac2d680411369 0xe06c80010006 0x69c0d489f70329 0x60c0b5402b82ce) (w 0x10416d82d915d2 0x21e00080270ea6 0xa5c05b85b5058a 0x1d4c0018263052a))) (q (q (w 0xe72001c001004e 0x60c3ae80c789f2 0xb6c16c876102d6 0x401387530082) (w 0x3662c7816d058e 0x1d8a063c58f018d 0xaec14a875f01b2 0x9c3a985b90b6a)) (q (w 0x5ce00187650002 0xc3b284f90129 0x864365855c812b 0x150427182f10f9e) (w 0xa543af889702da 0x5cc2da85d30b72 0x65601387530002 0x1d7c2a08a6b0fa9))))) (q (q (q (q (w 0x1d8c00187650b72 0x9c3a981730b6a 0x1043b081950492 0x88c38c4095812a) (w 0x289c18a8756832b 0x13dc1d783b50eaa 0x1c042fc855d0abe 0x1c6424289c10df2)) (q (w 0x4dc0ab815f0e6e 0x174c17882f30432 0x1d743b180030eca 0x5cc2da84d7012a) (w 0x1d4c2a085bb0eb2 0x148209bc75f004e 0x61c41082110352 0x1d740018557026e))) (q (q (w 0x42da84d7012a 0x1d842dc80270ea6 0x25601387530082 0x25209bc3ef1371) (w 0xc2da8763118e 0x245a001c0270ea6 0x3a414b40958a7e 0x78410381d082e7)) (q (w 0x21c0d6c2f10b72 0x42400180270ea6 0x9c0d68752810f 0x17fc51941ad8006) (w 0x1d743f086e910b2 0x5ac06c81830ebe 0xb7416c8737118e 0x1d940d682c703c6)))) (q (q (q (w 0x40138753010e 0x1d8c02087610006 0x46400b40878212 0xa5200bc24702be) (w 0xa043c001010e 0x9c3a980870582 0x11402683a8810f 0x3660ac8028808b)) (q (w 0xbc417981a5002d 0x10416082bd052a 0xc04381c70392 0xe00080270ea6) (w 0x5e2ec86fb1465 0x21e44b84f909c5 0x1cba084c3cd0ad9 0x8c40bf411982ba))) (q (q (w 0x1d520e3c74f035b 0x16c43af41d7861a 0x29c20ffc76303b7 0x14142d2426f8a26) (w 0xc742e542838bb2 0x15042ed858f09f2 0xa2e129828a850b 0x1e42169c8250af1)) (q (w 0x132c09b42d58752 0xb5e2858a00826f 0x84216fc4cb0f45 0x17842fd42ed835e) (w 0x5240a387148617 0xc562f087ea8293 0x84a18ec0271191 0x1400d832f83a6))))))) (q (q (q (q (q (q (w 0xe5e08787368693 0x7f21cec4af0ea9 0x22f4311440f908e 0x9c2ed85d68837) (w 0x118e013896a88c3 0x58a128c251051d 0x21b20ccc19904e2 0x5e43db447187de)) (q (w 0x136e10188130ee6 0xbd2283c54115fd 0x8e417a451b846a 0x15de186839a8a93) (w 0x167e2ed83b50dc9 0x19722f4ca5b08d1 0x7940e945f1890e 0x17c624485f083cb))) (q (q (w 0x17fe2c78597099d 0x1482303c3b90cc5 0x17ca304c4ef1666 0xfda2f9c2a1053a) (w 0x14aa1fbc45d081a 0x11f425c445d8d8a 0x18360a388228c17 0x22c2308c50b0b5d)) (q (w 0x118230bcaf103ce 0x188a30cc54108ba 0x22dc2e5462994c2 0x196e36984e28c63) (w 0xd8642483611059 0x11a2331c1551299 0x3f2293c5cf0a4e 0xf0437e466d888e)))) (q (q (q (w 0x19e61e689468cef 0x182e2ed83bf0c15 0x21a2342c3c11299 0x6c54a46d584ea) (w 0x1c0623f86248deb 0x2402381c44713dd 0x11241ea4705804e 0xf941d44715898e)) (q (w 0x11fc2fd43e58f9a 0xe1418147d1804e 0x20962b588a30fbb 0xa86150816f0511) (w 0x2472417c5410ab9 0x5bc07d483d8926 0x3ee0d881b702ee 0x210601381b910e9))) (q (q (w 0x211e263849d1239 0x2092431c15f1521 0x1544501486d882e 0xac2437c56b0ada) (w 0x2c8407f48758372 0x3fe0c38627052a 0x21ee573827915d1 0x842444c4cb0af9)) (q (w 0x1aa446cb2103a6 0x2092302c5eb0c0a 0x1f8a412c4c71332 0xd2c48148ad804e) (w 0x22ee0be8b22916f 0xad20adc15b0e29 0x194e0dc88130ca6 0x260a36cc6d90ad1))))) (q (q (q (q (w 0x1d2a38ac50b046e 0x7a4578474b8b1e 0x1e410b48bd83e2 0x122c5a184ba842f) (w 0xec439348c1896e 0x1ec238ec7930e3a 0xecc3c547938bb6 0x232625b84bb08fa)) (q (w 0x213a47cc0dd0e5d 0x13dc50b484f82f2 0x13429b83669203 0xec452984aa809b) (w 0x240e23e871e86cf 0x1cf2185c3b30615 0x2c8a486c78b021e 0xdbc23449118306))) (q (q (w 0x11ec4b085fb0d26 0x11ee508898286df 0x49e0028007024d 0x14b23b4c7690f85) (w 0x14142b0493786a6 0x25ae12984629293 0x261e39e834b0e8d 0x2d5a279c4f30eb9)) (q (w 0xfbc2be498f82f2 0x166c308499384a6 0x44408985ee932b 0x26ce2cd85ae9337) (w 0x15a2461c3eb1185 0x5e457549b783e2 0x26ee2f187609373 0x275612988c70af1)))) (q (q (q (w 0x1d824f1c5dd0eb5 0x18f41018195832a 0x1e140dc87be93cb 0x1344032833c93cf) (w 0x24224f5c78d0e42 0x91a484c6ab0372 0x12624fcc16702d2 0x2a6c38c4a0382b2)) (q (w 0x1d4c19e8760941f 0x205e40b8784942b 0x18a250bc3b10ec1 0xefc25a4a21872e) (w 0x28963b08aa30e32 0x1faa516ca1d1295 0x28ce38c8a2f877e 0x51e39781470e6d))) (q (q (w 0xbcc178824502c1 0x1cb40a58716948f 0x122c3a641498292 0x294e19d856a8e5b) (w 0x8fc52dc15305ed 0x6a44fb8a7094c3 0x1cba4fbc167034a 0x29e638c8a758296)) (q (w 0x3ba544c8811645 0x260c14a82970316 0x54c24c87609523 0xecc1d887190e6e) (w 0x2a6e25d848b0eaa 0x2a6c41380031015 0x15260a985489537 0x24da554c1530931)))))) (q (q (q (q (q (w 0x2054174805f0b8e 0x7cc2db875f0372 0x18f43a9838d08b6 0x159c16788ea8b8f) (w 0x23ae2d284f70da6 0x188c4b089050b8d 0xeec43086730006 0x2aa417887190432)) (q (w 0x12242438737143a 0x1c62339c48b1536 0x28743b083bf1446 0x1fac24586730e6e) (w 0x24f43b146738006 0x51a430c0030b66 0x19cc49bc143039a 0x23643af467381e2))) (q (q (w 0x19cc00187e89537 0x2552339c0f1126e 0xa5446d84550632 0x2aa453882790b3a) (w 0x9ec52386110a16 0x24de308850b14e2 0x582558c3b10fd5 0xb9417982f1047e)) (q (w 0x4fa55ac16502ce 0x2ade17182f103d6 0x240a0f7c1ef05e1 0x1522464c4b71192) (w 0x26dc178454985c6 0x296c55a4ac38476 0xdf42b54ab5847e 0x277a56bc70f108a)))) (q (q (q (w 0x2cd24efc54902a6 0xb841784ad98482 0x5a44e5824702c2 0x28ee51d8a0495b7) (w 0x11da57dc34508ed 0x5045384b018242 0x2c2e18f8a4e9613 0x2c3e3a587e10e89)) (q (w 0xa6447a866b1021 0x24460b389108cd7 0x147223dc8dd08f5 0x2c7e5388b15867e) (w 0x1f82599c98304b6 0x1cac39187270e52 0x59c0c18b308e4f 0x2cc2394c24105e2))) (q (q (w 0x1f8c45f4b43834e 0xbc25a2c4f9117f 0x2d3e14a8983034a 0x1d625a9c31f0ffd) (w 0x2d0432b4b578cca 0xb1c50e88750e6e 0x92412f86f705e2 0x1d7c00181f31306)) (q (w 0x2aa439b4b418b62 0x1fa41d9848b0e32 0x2d6e3aa80030fd6 0x2d2e00186651695) (w 0x8640ca8a5b0e6d 0x1d842a085f713fe 0x296e27b8a7093ff 0xc5ad8ab10ec1))))) (q (q (q (q (w 0x298450e4b5b8eaa 0x2ad450e4b6385e6 0x3c42598b6585e6 0x50c0a38a750e32) (w 0x2d8a5adc0f116b6 0x2da638c8b6782a6 0x24da5b5c14714ea 0x28ec20c8455148a)) (q (w 0x2b645a049378c22 0xeec4fe4a3b8b62 0x2d9c10c87190b8e 0x1d642448487120a) (w 0x188c4b08a4705e2 0x2d8433287eb0fd2 0x24dc51d83431306 0x3c400184b303e6))) (q (q (w 0x2da21ddcb5b0ea6 0x2a5c4ff8737077e 0x1aac35285fd0bf2 0x1d7c3ac8aa3096e) (w 0x171e3b085b10b66 0x1c6456d8a5b14a9 0x3c425981f3032a 0x26fc55049378ec2)) (q (w 0x1a4442c89fd91e6 0x1aac34f86a10bfa 0x1cdc24582d1096e 0x1d8c488893716ce) (w 0x1d843a980030b8e 0x29cc38c45c78776 0x12da355c761032a 0x92424582d11212)))) (q (q (q (w 0x2ad45b389830e6e 0x12cc0f985410d56 0x1d843a980f10006 0x2d5a1ddc5c70776) (w 0xeec3af85c78b6e 0xeee0788b6b0006 0x904355c50f1161 0xc2e3490982ca)) (q (w 0x171c33985bc8b8f 0x1fa2339cb4b0e52 0x231c47549379546 0x16cc4308763054a) (w 0x122424386e70df2 0x1fa43f183af0eb2 0x19cc3ae83150cca 0xeec3b287530006))) (q (q (w 0x29d455487188ce7 0x19ce0788673028e 0x23cc2e482cf0bfd 0x17e442c85070442) (w 0x1a7c35286a1114e 0x18622ffc541096e 0x122424383150c0e 0x16c43af81b90bfe)) (q (w 0x1d843b280030ae2 0xb3c0b1448989b2 0x1be42f889c90b96 0xa9c15283b9090e) (w 0x24f418a87e90fc6 0x58a243c765118e 0xa9c57685f1043a 0x165c2e083b90d96)))))))) (q (q (q (q (q (q (q (w 0xc543f487e3117e 0x12243ae84f90ff2 0x1d9400184870ec6 0x2d9438c44878ec2) (w 0x121c0a1814714ea 0x3c425983bb0ce6 0x16ec5ab43bb8ea6 0x12261dd84878006)) (q (w 0x12240a18b39028d 0x11ea078c3bb01e2 0xaec17843bb8686 0xae0158b328913) (w 0x17fe01084311255 0x181e0a78a1d05f1 0xbca339c2e505f1 0x29c4584827b0206))) (q (q (w 0x106a430c50b0c22 0x38c49a48eb8372 0x24d64a4855e9257 0x25264fc827b05e1) (w 0x53c51681a905ed 0x2c8a4ffc05b14e2 0x13e44774a3b95d2 0x59411f867291df)) (q (w 0x2d7c591467382ce 0x1afc5204a459306 0x1f02523c7c50f7e 0x163c4a747c18a82) (w 0x1ee43dd87b714b7 0x1b5c1df85f68f77 0x8fc17487610e32 0xb1c50e82190dee)))) (q (q (q (w 0x6e402d894b05ee 0x1d7c078872f029e 0x1d6236bc7530b62 0x1cdc16885b31442) (w 0x16c43af81b90dae 0x1cba36bc7530006 0x1b5c48880f1145a 0x1a642fe89fc9297)) (q (w 0x1f8c40586230df2 0x1d8c00188610ec2 0x5c3b2486185a2 0x1cdc24582d110c2) (w 0xc36b87631296 0x21863a980f10e5e 0x1d824a5c14f13c1 0x1d94463894b0ff2))) (q (q (w 0x1d8c078872f13fe 0x21843ae80030dae 0x280c339851c93fb 0x114c25b8143141e) (w 0x17343b2858d0b5e 0x1cdc24582d1002e 0x1f8c34f86f913fa 0x1d4c43086d70ec6)) (q (w 0x114e07880030e5e 0x13ba339c5410e15 0x230236bc1830352 0x114a430c7e30d3e) (w 0x1cbc4b38a0f090e 0x1cbc06c845301e2 0x188a078c45301e2 0x10c422a445385d2))))) (q (q (q (q (w 0x52443048c18832 0x21862c386d68293 0x27f638b83bf0e91 0x27fe53889490b5d) (w 0x1fa43f5848b13f9 0x28862c787f893fb 0x1d043a388b70e79 0x8ec4db82f48e83)) (q (w 0x6ae0d58326936f 0xad2159c0270565 0x9c15b42b5804e 0xac601382b0856f) (w 0x204a193c0270d59 0x12c42bb46ad804e 0x15de2578abc8963 0x1a9a380c4a70e01))) (q (q (w 0x59c13746a78172 0x204e2ee88e884df 0x2bb238ac5170e29 0x129c30548e98bbe) (w 0x182e0138652894f 0xcf2329c5df11dd 0x9c2f4433d804e 0x213e175884e8bd3)) (q (w 0x136a477c02712d9 0x178c52a44db804e 0x18a6013862892db 0xa124dfc027137d) (w 0x9c4f542858996 0x28560018a1493d7 0x2792062c0270189 0x176449a49e58006)))) (q (q (q (w 0xa2e013828a926b 0x2bf2150c2eb0541 0x9c43a44af895e 0x28b60608b0490eb) (w 0x1b821b3c5e306cd 0x176c37244ad895a 0x1f1c52387b88dc3 0x1c9e1df87268dcb)) (q (w 0x15741df85410e49 0xb640464a478ac2 0x295617982f71396 0x1c5e38f847f0e2d) (w 0x29d63c28a730e35 0x1e9a4b6c4f912d9 0x1e8c38f87ab0ca6 0x2a862a087ae8e3f))) (q (q (w 0x12342d285050b95 0x5c15287d910b2 0xb4449e870d12c2 0x112a282c58f004e) (w 0x15842cb8595054e 0x112e2d285ab0aba 0x149634986db0a49 0x2ad610c8ac31161)) (q (w 0x8641d784f70add 0xc3435684b109c2 0x93c3694abd80ca 0x15e42a1854507d6) (w 0x163c2658aff141a 0x1c3436e85d70d8a 0x1b4e078875a87d7 0x172c247848d14ed)))))) (q (q (q (q (q (w 0x1cdc2a089c1054a 0x1d84281875f0e5e 0x231c3f385a50342 0xc3f186e70df2) (w 0x1cdc282805294ef 0x1d8c53b87610e5e 0x21e43a945058eca 0x1d7444b83eb141a)) (q (w 0x6ea1f5c75f0006 0x86420d80d701b6 0x5b418288b10852 0xfac27784ed1586) (w 0x1c3442584d70ebe 0x1b9c2d281a109ee 0xc3f382a50fc6 0x36e4df875881af))) (q (q (w 0x35c2dc87530b6e 0x188c2fe87e30df2 0x1cdc00189610d26 0x1d8c28288c70e5e) (w 0x5743b280d78eae 0x1d72152c6d302ae 0x2a5c3ac41d783ae 0x1d7c2da85b30ea6)) (q (w 0x188c2fe85b107d7 0xa9453bc7370006 0x1d52152c6d302ae 0x8640ca8a53157a) (w 0x7e42714a978e32 0x27fa0fcc4cb0a56 0x57c0f983bb0056 0x2a5a015c6d3054a)))) (q (q (q (w 0x6e457f82e90a7e 0x1d642db875f112e 0x17f437c82d1137e 0x19f435b86c50d32) (w 0x1d4c3ae87370886 0x202c31187e30ec6 0x57c0ab802b0bae 0x1b4c00182a508a2)) (q (w 0x1d8427b882e8057 0xeee0f989ff032a 0x2374509887913d1 0x175c2fc875f0776) (w 0xc2dc880b0d1a 0xac36982a502be 0xba42858ab48cfb 0x16dc3af81b90776))) (q (q (w 0x1be416889bf0eb2 0x1cdc2fc86990bfa 0x188c3f187630ea6 0xac33e85d71016) (w 0xc152815f02ae 0x1d4a015c7570da6 0x1cda152c75f11d6 0x55c53b43bb87d6)) (q (w 0x114a015c6d30056 0x1d7c3a981950372 0x88c392467d8006 0x1f8a417c1b913ce) (w 0x1b2c3e788a703f2 0x2b2a0fcc54111d2 0x27a641488eb939a 0xb124ffc9bf0f41))))) (q (q (q (q (w 0x115a53bc1050492 0x121400b4a979332 0x22ce01388b2957b 0x287439f80271579) (w 0xb1c3cf877b0f2e 0x1df4242873a8e7f 0x11842fc89348f2f 0xfbc45986248f3f)) (q (w 0x1d343d586eb0f12 0x24d620984769167 0x5a55ec02b05e5 0x2b2e3ac8763021a) (w 0x2b6655e82dd0a09 0x36401581f314a9 0x30c4e540d995b2 0x141417081f305ee))) (q (q (w 0x141655e802b01b2 0x4c19683470e79 0x1214231846b0156 0xe5c1f78a570952) (w 0x1e9c28189c88027 0x68422b840b0026 0xf3c2d287970b96 0x2a5c49e80170b1e)) (q (w 0x1b9c1728abf04da 0x1c3442587e30df2 0x287416389610d26 0x2ae11c82f68027) (w 0x287445940138026 0x1d8c001873f0026 0xac55e850512ba 0x4e078875b01b2)))) (q (q (q (w 0x7cc4e589f90185 0x30e06c802b05ee 0xb1c00b847902b5 0x198c45943478006) (w 0x30c4ae873f068e 0x4c01582f30eb6 0x4e3b180f101b2 0x5ac13682830ec1)) (q (w 0x11e449484570816 0x1b9c2c780170b96 0xb1c00187e30df2 0x1b4c17982f703d2) (w 0x1d9401580c312ba 0x27e404640c38ec6 0xbcc17b81e9048e 0x366249894c811b))) (q (q (w 0x1b4c046815b82b6 0xac061801303e6 0x28744df87368027 0x35a046c7590ea6) (w 0x4c0158829143a 0x30e01582f30eca 0x11e406bc44913dd 0x1d6c1638763002e)) (q (w 0x4c06182f301e2 0x4e3b280030056 0x7a416c89f702d5 0x26fc2db87a08187) (w 0x28ea141c77f0e86 0xa0c1708a71134e 0x1a4c17481b90f5e 0x258431186f91076))))))) (q (q (q (q (q (q (w 0x30c3bf80270fc6 0x86416380f10f66 0x4c17982f703d2 0x6a453842838056) (w 0x277c172434782ce 0x220c04180a28817 0x24741ea893b070e 0x16bc0d58a910012)) (q (w 0x62c275844708a2 0x9ec44089830b5e 0xa0c4e5840b04ea 0xbcc06181e903e6) (w 0x4c01582f7068e 0x9ec38a85ae8107 0x142c52240a384ea 0xd1c04180a314e2))) (q (q (w 0x4c17982f70186 0x2a5a009c02b03e6 0x2064267408394ba 0x6ae2a085070442) (w 0x20a141c3b50961 0xed419e4083924a 0xac4ae867c867b 0x4c55e85b5058e)) (q (w 0x1be400187e2870f 0xb842d9879711e6 0x7a4163816b0f06 0x102e0098abd0b6a) (w 0x1e7c1d7838f05a9 0x11a42e683450b2a 0x1e9402e8485021e 0x1d1c0b685b30406)))) (q (q (q (w 0x5ac13682e11102 0x110c17487690372 0x175c31186f90d26 0x102c01387e312c2) (w 0x16d41c38219058e 0x4c55e81e903e6 0x279c013845285ab 0x86416382d50f0a)) (q (w 0x16c40098abd0b6a 0x206412c42d58026 0x150442081b9056a 0xac16a82f684b3) (w 0xe1e0878aa685ab 0xdca1c7c1010025 0x189451b89db07e2 0x80c242806500c2))) (q (q (w 0x1d1c2d9816d0f4a 0x5ac39282e11102 0xba40dc81b70f36 0x188c37c86930886) (w 0x4c3f189610bae 0x7a410c8027058e 0xbdc122802b05ee 0xac41485b1157a)) (q (w 0x4e1c7801305aa 0xae3a2810f0f45 0x2cc2030c2310e9d 0x59c3a782d582fa) (w 0x186009806105e2 0x132c0b68a5f05a5 0x31e063858f0a82 0xb4e47487db0fc1))))) (q (q (q (q (w 0x1d6a174c0270ea5 0xdce3f1869f144a 0x2a1c7c17d10cd 0x163c16943f184c6) (w 0x1ebc3d6840b8a82 0x24da221c7b30f62 0x112610c84430006 0x29d43c185410f09)) (q (w 0x1f0c09e872a88a7 0x112409ec7b50f8e 0x11260a18219046a 0xbc2039c4cb00e5) (w 0x1126009874f0892 0x114e01385bb08a5 0x1fac37387270ec1 0x50c22184530fc6))) (q (q (w 0xbc422482350432 0x8d409e80130e9e 0x1d3c0a182f10432 0x61c290413d8026) (w 0x18426b813d0887 0x1dfa09ec0130e9e 0x1e143c0871b12da 0x1c9c3d34449804e)) (q (w 0x1fa43f586e708fa 0x1eb2229c1430fc6 0x12a63d987b11442 0x8640a1844908a6) (w 0x28ba224c5b705e2 0x1ed43e3872b004e 0x8d42dc84490f12 0x4c3a7814305e2)))) (q (q (q (w 0x12b43be4449827a 0xdca229c77b0f0e 0x3541248453004e 0x84404d8627052a) (w 0x16dc264853b1116 0x11242dc81870a42 0x184009874f027a 0x81c04b80ee827b)) (q (w 0x284414a8297030a 0x163c3b14373845a 0x1841b982f08893 0x4c09e815d0e9e) (w 0x1e14205878086e7 0x1eea205c7830f0e 0x1f043fc445385a2 0x9c587845311d2))) (q (q (w 0x1b2c37386f90ec2 0x29ac20580270fc6 0x4f40ab83730eca 0x1d7422487f886e7) (w 0x1d943a980270ec2 0xdce1b985b90817 0x135c267c4430e9d 0x4cc05c80ee8a0b)) (q (w 0x14ec4458627052a 0x14143a781870886 0x4c09e815d06e6 0x1504411413d80c2) (w 0x1e0c3c2877f0e76 0x208c3f14373804e 0x1cb43a685cf0df2 0x61c4408b308a0b)))))) (q (q (q (q (q (w 0x102e536840a8b9b 0x102c331c0ff0e9d 0x4c030813d05de 0x4f60098af500c3) (w 0x4c3a782d514d9 0x1cc233ec13d05b2 0x9c3bf873b0c1a 0x141628287b48c1b)) (q (w 0x258c37c874b0b95 0x14fc306875b0fc6 0x227429f85050286 0x235417782c70286) (w 0x1416030813d0cfa 0xb8c16ac2d502d5 0x1d3c2e6850505c2 0x173a282c13d0026))) (q (q (w 0x22d42db86d10df6 0x235444e853f03e2 0x1734282814f0082 0xb1c177867d0e9e) (w 0x14160308013027a 0x1f4490833b0d39 0xae414983db0672 0x22c41088b210a32)) (q (w 0x17341c7817d1142 0x55c43482db14da 0xa4e11b815f02ba 0xcec15cc9230ad9) (w 0x14dc099807d1242 0xce610882151642 0x15b41c7c8a30a3d 0x12143a543db8676)))) (q (q (q (w 0x172c56085cf0b96 0x1f40048b548a33 0x6141ed85350426 0xb9445a86d50672) (w 0x173446a889d03e2 0x1d3c11b8293027a 0x14140ab815d02be 0xbca030c01300c2)) (q (w 0x283c3ad413d910e 0xbcc118840a8527 0x184009874f027a 0xbda19cc06105ee) (w 0x102e3a783db846e 0x18600980610672 0x172a19cc85f0e9d 0x2c6c2d2450591b2))) (q (q (w 0x162c3f1858d0dce 0x3bc2d880bb09a6 0x97c14a8297030a 0x2ee3ae82e902d6) (w 0x1d3c11682310eca 0xba600980610b6a 0xce412f8103052d 0xba6174801300c2)) (q (w 0x110c0c385870529 0x1843a7823105d2 0x54c3a242e98026 0xce63f589630e46) (w 0x1d6a29bc2e905e1 0x19722e6c73712c6 0x58c1ba860d877a 0x50c2e6467d844a))))) (q (q (q (q (w 0x54c519875a8b9b 0x1eb22e6c1430b9a 0x1d8219cc1430672 0x19f422545cd8b9a) (w 0x1d7c38c88f30e0e 0x1be437386cb054e 0x13e42ca872f0fc6 0x1d945a287f904e2)) (q (w 0x17340af875d0ec2 0xb1c03085b10006 0x1a7c03642718a6e 0x27f43d8406d8fc6) (w 0x53c0ac814300da 0x53c0ae837302ba 0x16c429b82c704e2 0x3fc0a180610b6a))) (q (q (w 0x1b6009874f05d2 0xb1c47989c70ab5 0x1bbc17a88590bf2 0x207c2d582190dd2) (w 0x2562138c4f90a82 0xbdc1798231045a 0xba611a82f6854f 0xbdc118822d0175)) (q (w 0x4c2da874f00da 0x16cc37540bb80c2 0x1f0c3a6854113b6 0x1be42d880bb0f12) (w 0x1842da80030fc6 0x1b4009874f054e 0xdcc05d87c686e7 0xdce17188548177)))) (q (q (q (w 0x61c17a8b21155d 0x16cc543444b827a 0x9ec12f892b0b16 0x8c4116816b05e6) (w 0x112c26980bb05ee 0x16d43a785b100da 0x22d2036c0610026 0x8dc43488d51622)) (q (w 0x112e0d3888c8177 0x21a229bc8b1116a 0x8dc29b80bb05c6 0x4c2cac5b50e9e) (w 0x186030806d0b62 0x1843a7823701fd 0x1652009c06d0026 0x7e43af40618b62))) (q (q (w 0x1d843ae84f90ec6 0x268414a406d8eca 0x7e636582490f9e 0x165610c806d0e9d) (w 0x1ecc3d88a5b0f5d 0x17340af81948b9b 0x1f8c37c806d01e2 0x88c395467d8006)) (q (w 0x19f43da87c702be 0x3c403682f1058e 0x1d3c2ca82f70b2a 0x16562da85b900db) (w 0xa5c14c825b1649 0x21c3ae467d8d76 0xa54043c16d0ec2 0x1ad442f825b0dd7))))))))) (q (q (q (q (q (q (q (q (w 0xb6416a47238e1a 0x1d9435d872305e2 0x16e42da80030b2a 0x1656369874e85ab) (w 0x1c8e59181a51489 0x15043ea81f911d1 0x1e042c784cb09f2 0x9c3c387850f06)) (q (w 0x23a45238aa083f3 0x1f8c365833909f2 0x1e0422987448e4b 0x114c56988e888a7) (w 0x1be4365872502ae 0x258436d86e50fc6 0xb5411a82190492 0x1c3435a806d0dd6))) (q (q (w 0x114e16a821903f2 0x114c17980871101 0x217c0fc870d0d6a 0x21e16a806d0432) (w 0x16f433a845b06a5 0x6d40de84fd0c3e 0x1b142ae8529076e 0x167c13686190d96)) (q (w 0x9c23085410dc2 0x5ac39584cb115a 0x1f1c3de87890f86 0x8d411680870f92) (w 0xb5403682190462 0x1e0c063878080db 0x21e01387870f0a 0xa4406089d109c9)))) (q (q (q (w 0x9d4591826b02da 0x1ad427c86eb018f 0x6f616380870e1a 0xa54206816d0cb5) (w 0x132c124824f141a 0x5c2e585430a8a 0x1afc3df86e50f0a 0x1ad43dd81bd0f8a)) (q (w 0x258438686f90db6 0x21e16380870fc6 0x138c27e84fb0fe9 0xdc40da8a8902da) (w 0x173c29585930b22 0x1be435b86c50b96 0x22b423085410996 0x1f1c3de87890f86))) (q (q (w 0xbc416380870f92 0x1b6036801305aa 0x21e2e785b30f2d 0x9640438153102d) (w 0x87417b82f1058e 0x150447482210432 0x17f413f875f0ae2 0x1f8c37c86cb0c46)) (q (w 0x19741de8228810f 0x67430f81630c82 0xdd417281d5168a 0x23cc20884f90e0e) (w 0x150416385cb0b2e 0x6d61df8902833b 0x6740a981570eb6 0xb1c47984f90e0e))))) (q (q (q (q (w 0x6f65a88296833b 0x16342d9819d04be 0xbdc17882c70b96 0x1d7c2a088e90432) (w 0x1f8c36586f9010e 0x1b416a84d30006 0x1832036c7610eba 0xb543a94087876e)) (q (w 0x7e60ab8338833b 0x1d0a036c06d0ec9 0x12dc10ec7b313fe 0x50c03685b70da2) (w 0x1be434f86230bfa 0x9c4b086930fc6 0x27e43914221833a 0x59c0b282e48453))) (q (q (w 0x8a417880c71306 0x43c062816a818f 0x8b41188759090a 0x1d8a062c14305de) (w 0xbc4544817d011a 0x31c2db8737018a 0x17f423086b709f2 0x1a4c3f186f90c46)) (q (w 0x57c3ae802712c2 0xb5403680130442 0x246410e408d833a 0x25bc005814906be) (w 0x1a4c28c853f0a7a 0x1f8c4b085fd0df2 0x81c2db80270c46 0x5cc4c18697046a)))) (q (q (q (w 0x694172827501ce 0xbdc1638a8903d2 0x1354036801305e6 0x1d82062c19d05aa) (w 0x1b42d880c5011a 0x31623c8016811b 0x163c27c83bf0fbd 0x1e1c3c0877f0e36)) (q (w 0x39e0b388ba818f 0x526171822d05e1 0xbc410c87270ac1 0x39c0a4816b05c2) (w 0x1b9c27c80f10e9e 0x7e42fc84a90fc6 0x54c063802708c2 0x1c8a063c14302ae))) (q (q (w 0xbdc17182e110ba 0xb5404680c705e6 0x55c3ad408d8ec2 0x1b42d8808c818f) (w 0x167c3aa406d8eca 0x57c3af81950e32 0x2c2c00186d3011b 0x4c03685b909ae)) (q (w 0x3fa0cec7610e9e 0x135c0ce84430dae 0x17320cec06d0b72 0x1d0c3bf82d10df6) (w 0x3c426b8b0b011a 0x1d8c06d8736811b 0x25842fe86f90d26 0x36e3a986230fc6)))))) (q (q (q (q (q (w 0x4c442808d0b6e 0x2360ce874f00da 0x36a0fcc2230679 0x110c26b85b70006) (w 0x1b40ce8911011a 0xed450a408d8ec2 0x1d7c0ca87190eaa 0x12141c340db9502)) (q (w 0x1d4c3af87370eb2 0x16d43a785b3033b 0x8763b0808d0b62 0x3fc2c382310a41) (w 0x874110c187052a 0x13c2046c06d011a 0x60c0d48a130862 0xbcc17b81e91396))) (q (q (w 0xb6426b816b047e 0x7a4009806d0b72 0x87604682f305ee 0x2b2a114c2a50e9d) (w 0x2a240b682290b6e 0xb1c10c821d110a 0x87604682f305ee 0x1d4c39b82d11595)) (q (w 0x1d8212cc5b70453 0x16c42d9826b833a 0x87610e85b50e9e 0x23410e813d05ed) (w 0x1d9c2cf408d80da 0x1ebc3c687b10e42 0x54c3a7800301e2 0x135c58582f302ae)))) (q (q (q (w 0x4c2dc85b505ba 0x23210ec08d00da 0x9fe3a780f1018e 0x23403689110399) (w 0x1d8210ec27f043a 0x27ac3d740db81b6 0x218414a42a58efe 0x1b417b89cb0306)) (q (w 0x23413f821d16c6 0x9fe11880fe843b 0x1d6c38c830b0ea9 0xec09f84790006) (w 0x24cc13b80770086 0x55c31382951646 0x4f417782350286 0x14ec2dc888b0422))) (q (q (w 0x9fc221808d09ae 0x8740368013030e 0x1d94036821d0442 0x9040d388b080db) (w 0x16e446e8983052a 0x231c44b85790492 0x258436d875d0ec6 0x23603680410b72)) (q (w 0x9041bf8b430ad9 0xf9c57d413d82ce 0x2834297821d820a 0x17f426581b90cbe) (w 0x9c4b089050c46 0x1d7c11482d1018a 0x163c3a9875d0e6e 0x55c02087630e9e))))) (q (q (q (q (w 0x55c02082590b2a 0x1d3c078806d0eb6 0x3144fa4221811a 0x1d4c39b876305a2) (w 0x1b4c0368041018b 0x4c110808d0e9e 0x2344f0806c811b 0x2a02046c7650442)) (q (w 0x88602e8b2d10e6 0xbc414a82190789 0x23745658a11058e 0x2482114c6230c7a) (w 0x8841144277863e 0x16ec394875b02be 0x1b4046804101e2 0xf344aa42298026))) (q (q (w 0x8a216ac31f0fae 0x8a63a780f1018e 0x13dc18280250661 0x13d42f7865d075e) (w 0x5b40b1856b0ad2 0x42c246848f0a7e 0x86c10f80af049e 0x5c2e582050432)) (q (w 0x6e435688410cbe 0x1cbc3af871905a2 0x1be438687530e6e 0x188c2fe863d0fc6) (w 0x57c110815d0b1e 0x96426b87630082 0x121436640258082 0x4c0128594815f)))) (q (q (q (w 0x8a43a7806d011a 0x1d943a780f1018e 0x31439488ea804b 0x234012875b0082) (w 0x734078806d0026 0x1b404680250e52 0x124c28683028027 0x1d92012c5b70922)) (q (w 0x18a2009c74f0026 0x1d6416881b9072e 0x16cc3a987370ebe 0x4c2da874f0b62) (w 0x1d3c07880c70027 0x20a40e68012811b 0x1d52009c06d011a 0x17a41a2834b04ee))) (q (q (w 0x6e41688397090a 0x1d4c39b875f0eb2 0xaec0be8294811b 0x1b4009886914da) (w 0xb1c5658764818b 0x10405d85b705e2 0x3140368013046e 0x8dc06280e7169a)) (q (w 0x7cc030806d0026 0x8dc07f806d0026 0x260a009c06d0026 0x51438c40419356) (w 0xac2030c72f0e6e 0x12ba036c2c7035e 0x43c23f84ab106e 0x42e1cb8758818b))))))) (q (q (q (q (q (q (w 0x5ca0a2c17d1641 0x162414d421b84ce 0x886330816a843f 0x1d7a114c3ef1111) (w 0x51212cc7551282 0xdf448b41458466 0x99e38983a505fa 0xe9213bc0030cc9)) (q (w 0x12bc3aa430b91b6 0xfcc46143318ebe 0xa6400c88ce8673 0x61400285bb0b6e) (w 0xd4e1ab891c867b 0x174428385411001 0xdc633b891c86bf 0x135c19180511092))) (q (q (w 0x10f442485b30b6e 0x1d621bac82d00a2 0x10f41ba437f873a 0x95c15b437580a2) (w 0xb34164883b02e2 0x1ab4305834f0c6a 0x17d40dc84cb11a2 0xf3418d869c82e3)) (q (w 0xa1212bc05112fa 0x16dc3af873705a2 0xd7a142c7630ea6 0xa1424a8863032a) (w 0x1d743b184f90996 0xdd43b287530ec2 0x212402885b70ebe 0x16dc3a7837504ae)))) (q (q (q (w 0x135c19185b31092 0x4cc42485b70b66 0xe9a12bc5bb067a 0x142142c35711ea) (w 0xf0414242c99232 0x1442d980070592 0xa1612b80eb0642 0xa140c28079119d)) (q (w 0x24ec06d4285800a 0x124c52c874f00a2 0x3ac02882850592 0x231c520428584ae) (w 0xa12166c7630ebe 0xd5c16442858b76 0xc6e028825712fa 0x18d412486db0599))) (q (q (w 0x24ec5408203052e 0x206c10c80510baa 0xa640b681811572 0x124c1ba85b30eba) (w 0x95c02880eb0592 0xcf4142831b0e9e 0xa1626b84f48303 0x62c4d7832507fe)) (q (w 0x6062db82570302 0x87c48d4257905a 0x68a10fc25701d6 0x3ac48d821f0036) (w 0x1c48d840904ae 0x3ac0c0837f0cb2 0xc84133418184ae 0x10c409583a4843f))))) (q (q (q (q (w 0x67212bc051086a 0x6763a7805102ae 0x14421886431231 0xdfc0c080e90016) (w 0x217c429816a859b 0xdfc59d82cc8637 0xb362d9882d00a2 0x674263849d107d)) (q (w 0x242a0cec76100a2 0xc861e0812b07fa 0x672191c589052d 0xea403b829704be) (w 0x2c191890b06b6 0xc842da85b10436 0x20b402882cd0302 0x6762d9837f0b66))) (q (q (w 0x1d743b188a90ec1 0x107c384817a8437 0x231c3f087ef0dce 0x1d7c3b28763112e) (w 0x1bfc3ec85a4859b 0x2704190c4f90ba2 0x1d942c780728647 0xc8a039c051087a)) (q (w 0xb343ab43238b1e 0x16dc0ce875d0ec2 0xcf605e8296859b 0x11dc021c0430016) (w 0xea412b83a5085a 0x604028891906ae 0x243c02884350256 0x29221a7c0510876)))) (q (q (q (w 0x10e12b842d0086 0x1cf21a7c34f0599 0x11dc3bc883305a2 0x22a41f38393068a) (w 0x163c26580730fde 0x150419084790b96 0x1d8c3b2858f0646 0xd3c3ae87610ebe)) (q (w 0x6740c085d1059a 0x142039c5b70b76 0x14421e807306e2 0x1ce0398a8f00e6) (w 0x6043218b190865 0x1d4a166c37f105a 0x28fc3af43218372 0x20b41f3842d02f6))) (q (q (w 0x5b414c417b86fe 0xb3418284311126 0x1b9c3e7870902f6 0x2464095858f0b4a) (w 0x20b402885d1086a 0x1d7427c876306fe 0x18c0398761033a 0x18e0288073105a)) (q (w 0x247440e83610cd1 0x20b402883cd0dfa 0x243c1b089f080e7 0xf3437e84c71452) (w 0x1cc0bdc82d00a2 0xe14354419d80c6 0xb361338317122e 0x124c49080430751)))))) (q (q (q (q (q (w 0x10f421d86a90d3a 0x18c02883cd0302 0x5aa021c5b7033a 0xc5e2da825f11aa) (w 0xc5c2de813d1421 0x152c2a88157052e 0xdf412b8385098e 0x10f41e6843b122e)) (q (w 0x10c03180511232 0x4f64248043833a 0x13a0cec0e908d9 0xa6429b82070416) (w 0xd7458e842f1022 0x1cdc0b8875284af 0x2a0445a87550432 0x144031815f11aa))) (q (q (w 0x16cc3b1875f0eba 0x2ec3a7804306fe 0x18c12b81050242 0x6040ce800b1232) (w 0x10c1bf85b300a2 0x15441c485bb027a 0x10ec48c89170a96 0x144031843d098e)) (q (w 0x486021813d06fe 0x4840b8c4931231 0x4f4021805106fe 0xf4c48c813c8087) (w 0x10e02880630086 0x231c16886310a59 0x1d4c3b187370372 0x110c3a780638ba2)))) (q (q (q (w 0x11dc1a2891102ae 0x115c0778413016e 0x20b40c080510206 0x293c18c87610a82) (w 0x101a090c0431092 0x676209813d9312 0x95e1b1895708ed 0x1441a2815700c5)) (q (w 0xc5e0af805080c7 0x1d3c03d80630751 0x189c031c3171092 0x1504090819d04ae) (w 0x16dc2d984d70ebe 0x10c2dd87610302 0x144263882d1092 0x20b42d9813c8243))) (q (q (w 0x2c05b833c827b 0x60409e825708ee 0x14448e8357088e 0x4860908849105a) (w 0xc6409ec46f0749 0x48424984910606 0x10c424882d00a2 0x13ac11d82208243)) (q (w 0xea429f8a390ad6 0x1d7c43e807b00c6 0x135c4ad85bb062e 0x16dc0ce82570016) (w 0x14409085b3098e 0x604424882d0086 0x74c11b821080c7 0x95c03181871122))))) (q (q (q (q (w 0x16ec2db85b3033a 0x484424882d0086 0x101c12b406380a2 0x135c410807b0012) (w 0xea404d85b3033b 0x2474505837d0ada 0x18c4cf850b088e 0x21244168181098e)) (q (w 0x18e02881210086 0x143418c83610335 0x18c24984910606 0x144424882d0242) (w 0x24cc4d640638086 0xb52090c4d70016 0x1f5c0c38ad70136 0x28fc09087fd13ea))) (q (q (w 0x10ec48c8a3506ae 0xc7c1d58047087a 0x10c0c08051108a 0x36c267404780c6) (w 0x16cc26b85bb1222 0x11c021805102be 0x5c42db8051098e 0x14421e806300a2)) (q (w 0x486023837f00c6 0x6bc2b58389009d 0x18f410182050432 0x13b427b85a50de6) (w 0x17542e88b1d085a 0x24641ae843d0eca 0x484021805100c6 0x1d4a027c04706fe)))) (q (q (q (w 0x18d442c85cb153e 0x14fc2b682190406 0xf4577838b09d6 0x1fc540804f08ea) (w 0xa640b681870e9e 0x163c2ea85d106ba 0x57c2db84d70ec6 0x16ec21e89190eca)) (q (w 0x11c03189f506fe 0xf602881210086 0x100451c833d08ed 0x13c2758298809f) (w 0xf4005840115de 0xdfc2db80630302 0xf60908043008e 0x2a040dc863d0409))) (q (q (w 0x13e2d2874f0de6 0x13d427b816d030e 0x57c01e843109da 0x1d7c26b875302ae) (w 0x17542e885bb0b6e 0x484021858f13ea 0x14421e876506fe 0x16cc023876300c6)) (q (w 0xdfc012804706fe 0x10c02880470242 0xf4c48c8848807b 0x11e01e8051079a) (w 0x10c406d86270e9d 0x10f421a8a4f07aa 0x1442dd85b709ae 0x2124023803d0086)))))))) (q (q (q (q (q (q (w 0x18e1bf85b306fe 0x1fe028803d1676 0xc842ea88090bed 0x1d3c0b680db832a) (w 0x124077888b0532 0xebc02181810012 0xf40288063079e 0x1d3a090c0470ec2)) (q (w 0xa6c0b6818701b6 0x48400580b7017a 0x104c1d0839f08ee 0x604534894d149e) (w 0xf041e78043075e 0x4ac0238761105a 0x135c0318051007a 0x20b42dd85b70ebe))) (q (q (w 0x12fc028404380fe 0x20b201ec043007a 0xf601e807f0b66 0x17f446f865f0e71) (w 0x169458e86f3020a 0x19240dc84f7085a 0xf42e8874f1402 0x212448c80050b1e)) (q (w 0xb4439c404380a2 0x216446685cb04a6 0x1b9c37483e70e12 0x13dc57b85a515de) (w 0x15ac2b68b210a7e 0x240768043046e 0x10fc01e85d1000a 0x10e2c7884900a2)))) (q (q (q (w 0xb4408288df0e71 0x14fc1be85cb08ee 0x216435682190ad6 0x1bcc374863d0bfa) (w 0x2a040dc84f70b4a 0xf42e8874f1402 0x1d942c7815f02ae 0x1442638849087a)) (q (w 0x84c5a3856a808f 0x24642008047046e 0x10c0af800b00fa 0x10f43b284c702ae) (w 0x1d4c3af80511092 0x5b40c4804e8087 0xc9427684f509ee 0x11e42485d50ba2))) (q (q (w 0x57c02389090085 0x10f43b2858f098e 0x1d4c3af884900a2 0x11e01e87508087) (w 0x1cdc02182d10a09 0x1c2442c8a410eba 0x16a40ab86e70dd2 0x10fc2c7872f0546)) (q (w 0x174421e84c70eca 0x94c3af884900a2 0x142021c753008e 0x212402889f5098a) (w 0xa244eb855a809f 0x1b8c36f864d0bf2 0x17542e882a3119a 0x2b428183f680c7))))) (q (q (q (q (w 0x17e414589c10ab6 0x1ba4377864d10b2 0xa8c03185a90de6 0x1d94397836d0b1e) (w 0x174421e843f1232 0x94c424841d00a2 0x1d842a083af008e 0x1d4c26b8043009e)) (q (w 0x16dc3af87630b76 0x1cbc15188aa80c7 0x1d7421e843f0eca 0xebc027876100c6) (w 0x16dc3af84d70086 0x1d8c42480510b76 0x72c3a74043808e 0x18e1518118809f))) (q (q (w 0x246203fc04700a2 0x8dc29b40ad86ae 0x57c05d807a817b 0x16dc2dd805102ae) (w 0x1444be84c704ae 0xe9421680430752 0x10f402180ad108a 0x7b417840bb80a2)) (q (w 0x7ba06dc55303e2 0x4e404c805903d6 0xea423b89190716 0x95c02884c7015a) (w 0x16dc02180bb01b6 0x2642398a3c8133 0x18c47640998086 0x18e01e875100a2)))) (q (q (q (w 0x142c40d8a5109dd 0x14448e803d00e6 0x23ec10c82ec80e7 0x172c27b85730aba) (w 0x1be4277807b084e 0x5b40af85f90d1a 0x21ac32a86570ca2 0x47439b82d10e0a)) (q (w 0x95c23b800b020a 0x1d4412980510ba2 0xc144bb83a9007a 0x662056c541074a) (w 0x15742ad8225010e 0x13bc0af84f70e32 0xa3c2bd816d0b22 0x19342fc86db0516))) (q (q (w 0x109c347868b0d0e 0xc142a080ad07ce 0x1cc51483a50ec2 0xd4c22883a911f2) (w 0x1d8c12980630eca 0x1d5c3a9875f0ea2 0x17542e884c70132 0x16ec021803d00a2)) (q (w 0x142031c5b709ae 0x1ce02884350256 0x1cbc12982a30841 0x1d443b188c70eca) (w 0x1d5c3a98a69129a 0x14403183c100e6 0x10e2dd8043007a 0x15aa031c0b708ed)))))) (q (q (q (q (w 0x2d4c387837d14a2 0x762039c8450fae 0x172c294803902f2 0x14ac129824d09ce) (w 0x2904182853f02ea 0x1d7413389170996 0x229c384885900e6 0x16a437386e90f9e)) (q (w 0x10d421d872f0546 0xf402885d1087e 0x163c023837f105a 0x10c3af87630eca) (w 0x17b43f7408789ae 0x1d842c7837f0436 0x2c2c3b1875d0996 0x1d941bf882d010e))) (q (q (w 0x21e26b80430ebe 0x1f6427182811481 0x1b2c36787cf0e12 0x1d7427c84cb0ab6) (w 0xf343b08b0b0a82 0x1d7c26b8087075e 0xdfc41680510ba2 0x1d8c3b2858f008e)) (q (w 0xd6448c40878086 0x245c2a589188133 0x2b621d8099108a 0x2de02880991089) (w 0x14d416982190421 0x55c02c838b0a7e 0x5b402884c700a2 0x1f3c1d283051126)))) (q (q (w 0x71453f87e10dce 0x5e43a783a900ee 0xc143e789191126 0x2643f083a50dce) (w 0xdfc023882d00a2 0x1d8405b875d09aa 0xdfc4168051015a 0x21c3b187650b1e)) (w 0x878086 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491007),(1,63),(9,136351723815006),(10,59485062437019035034756677438475403335),(11,4464630031478080127036),(14,127008760782983),(18,1085494518890602715),(19,516155),(20,12550668433),(21,8486484144393913065499),(30,1499231),(32,1035928531555983534),(33,133055672705119),(34,114363102224523),(35,778294),(38,130305953980587),(39,129205167022126),(40,1835103),(41,1925178),(42,6899906541816393212043),(43,15680308985534809243696),(45,12147990681),(48,85772108693537),(49,8117553796212874993811),(54,1414234198319259698),(57,40047740028864455664509111518954643638),(63,88518806986809),(64,12618009843415447429145),(65,5030617005654120920731282910216344),(67,1117025763260498015),(68,1532018),(70,40047740028864153433054193564519219247),(71,824254950485901447),(72,1540129),(74,9150670554527931367533),(75,846779546565165203),(81,9187564020133684224177),(85,11611144337),(87,14020070494802197045277),(91,8671010164368872169567),(94,74962293200719305961234604),(95,1040449725315375251),(97,1121500223614935217),(98,279806791223248854758038175773),(99,10805813344),(100,842273747176317063),(101,842273747646161041),(102,100062470725671),(104,8523413693231168536710),(107,1085491220019675289),(108,123709890977945),(115,1089973376687399081),(120,824229107063308335),(121,1008909681094230160),(122,936862535235526801),(124,1089998116705755302),(125,2176963526717933445159),(126,132506252378321),(127,127005875372207),(128,1990714),(132,1085495068646301872),(133,119857236893723),(134,10469744731),(138,995413729243398294),(140,15100813336),(147,119857237680263),(148,75264524664617517454729372),(149,123709286916303),(152,7932924208295196156042),(153,12282093703),(154,1121520012408012934),(155,284758551638698843234070356047),(158,995415928132460742),(160,1121523862846480534),(162,1085468127255666827),(163,85772108308513),(164,11745468573),(170,123708816728209),(173,123709756219537),(177,222104838832168),(184,123709890978007),(185,118209782366355),(186,13208413748962376736809),(189,8892366589103936110687),(191,1040428282691272873),(202,131951059410991),(206,181107275920495060127087587652744062708840032183115910),(209,118211661652110),(213,517290349550164463064450039035320150122540),(214,127005338452137),(218,8043428996612623147089),(221,32340684347767820887670790),(222,9003105606939157389490),(227,127005002899502),(230,11275600029),(235,126457662332999),(237,1990762),(242,1053944578862850186),(252,34156102363161857339039758),(255,933994),(267,932341341542989959),(270,990912320115400731),(271,5030634339535196750064063037956231),(276,111829881547431942942285874),(286,132503232192657),(289,14020102020550821240924),(293,1414162722278776874),(296,93694038682141518159069203),(300,70729761082525511001456702),(307,614091105900292572028834799814),(309,8855491117552640426031),(311,136905439895721),(312,557121379434117189425739653176),(313,10805715040),(315,6510305312),(319,127005875364009),(321,100949475365900790123339790),(322,1089999768187879590),(325,11437499272096421175318),(329,123155772473377),(336,11437526291494759424041),(338,4746638506658633277096109250314287),(339,11745362077),(342,109411771653769707727052827),(343,1099011914909278386),(344,1414163272303001642),(345,1414163272303001626),(346,1414163272302936090),(347,1414162721943142426),(348,72846267097939996992471174),(356,14430077023),(358,5030634339535196763576511657279695),(363,75264524642109965081100456),(367,8486484121854260568154),(371,127007486189734),(372,11745362065),(381,13355924648408021327914),(388,16174669885),(389,1085484072322023622),(394,4464548966683982151712),(397,810744151469572235),(398,11437499272096421175334),(401,36574249303445074409676892),(403,1414180314733232157),(404,8486470663288824971398),(407,70729023428980979902038154),(408,12766200854575686836250),(412,34759827421229969580310534),(413,8892272009660383592600),(417,136905439977641),(419,136905439453353),(420,70729023428980979902242951),(422,8892267496166426804392),(424,136904768463029),(425,1121520016971915467),(426,32039633624114613744893962),(435,34155991763780352463994912),(439,316941969976580760890507526170),(441,96218878574749),(447,14631419999),(455,9150670556178675007656),(459,85768014356507),(477,1414263889361862703),(484,1085496166949920910),(485,1103514961828012178),(488,16443203764),(493,16174669984),(496,1080987069898670224),(497,824256600223375531),(498,72543814313632103021019278),(500,1925210),(501,1414263889360969757),(504,842273747645841542),(508,15101206704),(517,16174546990),(519,91282532736386614472073254),(525,38689094494803559316799526),(540,70730204160228680669446282),(544,14020102020550418202669),(548,16241336437),(549,70730757467960454830981289),(558,1914089222441812010),(561,4722789854223926706202),(568,111829918476942290041921591),(573,8892366574258918637736),(579,12550152224),(580,12550824112),(587,121510733349021),(588,16174547089),(592,123160135155868),(593,12987016787982039646225),(595,12987016787981838319633),(598,4243192539750297124886),(599,12765628834750780792858),(600,12322888959833724805134),(606,113809252540462),(616,8265069165717538734161),(621,747786514375139103323181146126),(633,127556637737062),(640,1612398074985767010),(646,1085496168560730313),(653,103365838373009),(656,9150666051479267508390),(658,8458081752435895626034420575330386),(659,63145347830451359732031829871780257818),(676,11611119761),(678,9187577558970112794774),(679,1085495067505434797),(699,12322906976431257542726),(719,34156102430726847872761873),(739,15771377696),(747,233105055793214),(754,213856219643910),(755,932341339932188806),(757,218254266155014),(759,222652312666118),(760,222657614946376),(761,1842038771873669164),(763,1657386792460615728),(764,3481969),(765,38689205319407381120532512),(766,3547451),(767,13826056343),(768,216057524879400),(770,2877773149089082458118),(771,96768298819737),(772,74962256293718159898493070),(776,136905574195431),(777,3318043),(778,56826413405907541311045770),(779,75264524655624065786445995),(783,218256548134952),(784,819750800968704143),(785,237503102304318),(786,104575551798932480008347677),(787,127005875363990),(788,4722789854223926640666),(789,218258695880776),(791,17531121683048928624328710),(793,3383599),(796,166584602312766),(798,3547439),(802,91277847263391892178780174),(803,7933036814229268979851),(804,8523413684433464967302),(806,3547447),(809,111225640025575111036100625),(817,127005875372078),(818,53332421361696),(819,9002857882568285814932),(821,4908912639373555927299068930474130),(822,136905372737745),(823,111230362982076263191945324),(824,100949254004974105169363023),(825,38689906381258822280511550),(828,9187564043226247192752),(829,1508763056686546982),(830,102816619552918),(831,3514703),(832,1013431426891784399),(833,1094475326778867880),(834,123709085573273),(836,1364708341146238998),(838,3514711),(840,3383643),(841,3416411),(844,3514715),(846,74962293200719307437859016),(849,933978),(851,6936818040514165268627),(852,74962293200719307437867208),(853,8892384612846214152361),(854,11142315338119512449038),(856,16242204859),(857,8966153550553756868782),(858,3449191),(859,3481959),(860,1540350927046369350),(861,12550791341),(862,198465338834984),(864,1040449725315760270),(866,3481963),(868,103915929870504),(872,123159933321309),(874,132503299317935),(876,1121528813937098924),(877,3416435),(878,3449203),(880,4169446097500903030832),(882,916150591401302634678472015922),(886,132503232192684),(888,851283146192576679),(890,1049465169229701263),(891,16174710961),(896,12765583798204147130397),(897,1121528813467697312),(898,11585073225236054728730),(899,4169446102999400841278),(901,4722888959806357078078),(902,230906032537662),(903,70730683825120790760251596),(904,38689869442725882024812606),(905,8634058125577939419334),(906,9187564044322940010673),(907,8043483056850581823504),(910,1080977169931051089),(911,7464540824947335925644485429248047),(928,7342811698354348181614135569932316),(947,8264925050529462878257),(955,1116992770998689846),(969,131956428775520),(997,103365838463143),(998,113813011112078),(999,3383655),(1000,316941969976580762539573641245),(1001,2941231),(1003,1040455773166624934),(1004,3449209),(1006,130306960687304),(1008,1693419988130340967),(1009,227057741840446),(1010,12617900201),(1011,4722911482202540195896),(1012,4722803383716721180704),(1013,4722803383715915874336),(1014,38690090808164962095530022),(1016,16711950422),(1017,131951059804241),(1019,316947410622438425180156444710),(1021,15200693644017212915768),(1022,9150666051479267770566),(1023,116562125701262),(1025,116562259992721),(1026,91277699689437103546294314),(1027,69823804979453883109982342),(1029,235304079048766),(1030,114363101986887),(1031,896299898865074310),(1033,1711431637323751453),(1034,11142671185715952746510),(1035,8855274904080005603375),(1037,132506722082992),(1039,4464621031426389114928),(1042,1085491219214500000),(1043,3514721),(1044,16174620832),(1045,3449143),(1046,14631485535),(1047,594281947880267333963476230187),(1048,113643749955257346237980728),(1050,102814874558598),(1052,2842939),(1053,3416379),(1054,136904298963163),(1055,102266662289564),(1056,38689574254271261716135983),(1057,13872496541113814605880),(1058,1040449725382910154),(1059,1121520016233332893),(1060,14362984543),(1061,3449175),(1062,1121528813870399654),(1063,38689426680315922522431502),(1064,2810191),(1067,2892119),(1068,3416445),(1069,136905573671081),(1071,12081045679),(1073,123709823770769),(1074,12215238719),(1076,16174776495),(1077,18136064257745605194104854),(1078,132505983910064),(1079,9187564032779745624237),(1080,4243165518152533065754),(1081,1040449725382910094),(1082,11585037196439035723823),(1083,16644833409),(1084,12550070355),(1085,9187568551774012203175),(1086,7674777888649368436870),(1087,68009899709672679297040544),(1088,103916131229862),(1090,12483674175),(1091,1040435430053781679),(1094,8633913992795529773222),(1095,8929260079443331440723),(1097,13208413754460270542886),(1098,128650578813027),(1099,133056611278947),(1100,8634085096041432768608),(1101,932347939015483531),(1103,134702658117778),(1104,100617059377294),(1106,8855446075509857976462),(1107,3383659),(1110,227057741840443),(1111,38689611147776452572176413),(1112,1085496168627437740),(1114,74962293200719305290121384),(1115,109411771653779054783848495),(1116,1878064824006098994),(1118,1121528813870096557),(1119,4722911475605470429240),(1120,9039913512398729969815),(1122,1918659564040838266886),(1123,16643956851),(1124,871575681714783857908936065056),(1125,1630414672786972770),(1126,1666398390298755122),(1127,8633913992245169733770),(1129,837768498549981340),(1130,132503634780316),(1131,93469629595694),(1133,132505379938511),(1134,16174768301),(1136,91277699838055891182370830),(1137,13872496542762679066649),(1138,13208332681418425950255),(1139,3121467),(1143,4722789853673566847002),(1144,1044962121573064870),(1145,1711429987989159996),(1147,12322934001327489499150),(1148,83568722632727),(1150,103915594293390),(1151,8486322025257252274310),(1152,132502963167313),(1154,3416427),(1155,1121520017039024288),(1156,132506856513705),(1158,8043708243427744768027),(1159,123709890977992),(1161,1810641),(1162,1053963823470960778),(1163,9150670557827942711496),(1164,15101255884),(1166,16711950540),(1167,1914089222441615402),(1168,1085491219147604166),(1171,1417376),(1172,123709823721632),(1174,932353984919879819),(1175,1085497818096238760),(1176,1058466322915647686),(1178,990912328840593562),(1180,127005875388591),(1181,123709823754385),(1182,544998783139168312),(1183,38689094629935189986885658),(1184,38689574245281106435366974),(1185,130307833176236),(1186,1630365194696540234),(1187,1121528813870252208),(1188,1103513862249234576),(1189,16174522521),(1190,15101165721),(1191,14020102020550821240892),(1192,1085496168627806416),(1193,1040449725517127830),(1194,7674777888649368625296),(1198,11342708881),(1199,1035925232752582790),(1200,228707009282110),(1202,11342651537),(1203,12550643865),(1204,1855553423006335036),(1205,38689869402176441069002778),(1208,1794162),(1209,38689094494807957900247062),(1210,113813010128967),(1211,114363102478471),(1212,126458200121478),(1213,3911169165215450349574),(1215,15101034649),(1216,8486466158589753508040),(1217,1035928531555958952),(1218,3121495),(1219,8634004053787322966044),(1221,1044962122311065769),(1222,1044962122311319758),(1223,108202698242195238399959087),(1224,8671005660219488985293),(1225,111829881506892948957519927),(1226,1121529914053157045),(1227,132503232192680),(1228,123709354016928),(1229,1824007880823758854),(1230,98416425255046),(1231,1121528814205984976),(1233,127558852591655),(1234,62480003920856322745138419141794258966),(1236,9187564044875917402320),(1240,10737918001),(1241,136905507012789),(1242,9187577558970112794791),(1243,132506721820832),(1244,108203104088588605979025455),(1245,16107184225),(1246,4746653365566915466453483746058440),(1247,7708172398800219968447085843800093),(1248,14020070494803673833564),(1249,792729752087707787),(1250,34760602292582301121044559),(1253,1080959579356135568),(1254,132503701921952),(1255,132506789224608),(1257,118211594018951),(1258,13651707570481151828023),(1260,132503768924305),(1261,14020102016151365050397),(1262,1089999768255258822),(1265,1835137),(1266,15975961310911032246286),(1268,16174768288),(1270,1089975025887764626),(1271,1085491220020101280),(1273,132502963200081),(1274,1085491220020125856),(1276,1080963428250927248),(1277,16712007797),(1280,8560329705972183711912),(1281,16174489745),(1282,16711868620),(1283,1121523315976560841),(1284,16711778457),(1285,1121528814138884321),(1286,38689906390261073732845630),(1288,842273747646120104),(1289,1040434330542112918),(1291,131947905556559),(1292,132506856513737),(1293,118211594469399),(1294,12684951709),(1295,12550799533),(1297,12617752721),(1299,1044962122311327951),(1300,1035945575999725770),(1301,9187564044322335940742),(1302,1049465171175858323),(1304,1666395090622799925),(1306,14832722120),(1308,1085496168627699915),(1309,75264561576132708438302900),(1311,1058460275534569670),(1312,13651113095330943262770),(1313,8634058129426297249993),(1317,13208332681419164295238),(1318,133055538421906),(1319,1117024664487215302),(1321,72846488427326089379152024),(1323,1540294300586926102),(1328,11342684305),(1329,79170139185167),(1330,8892375600151817486536),(1331,1121528813870399686),(1332,136904298864847),(1334,12685107368),(1335,16443654324),(1336,136905439903924),(1337,34156139337734039571529745),(1339,846779545691775003),(1340,83572548182049),(1341,968387729405624455),(1342,123709890822301),(1344,113259361722383),(1345,1085463729074946190),(1346,932356186829086859),(1347,119861130453138),(1348,1089975026156232870),(1349,1044962122311000233),(1350,1085496716772638891),(1353,12148015261),(1354,1049465169229701254),(1355,74961702814824861019668632),(1356,123152886276175),(1357,16108044397),(1358,111225898279992691517685777),(1360,1053965465691201632),(1361,14630527069),(1362,12987084341976450203677),(1364,16174522513),(1365,1058442130840731787),(1366,579413066993516285054074077322),(1368,38689795628729638152814624),(1369,56826413423925238221193362),(1370,132506856521777),(1371,990887036314665108),(1372,136355080093864),(1373,1085495068646342832),(1375,1013429776415981724),(1377,16175136941),(1378,56826413423925238221193367),(1379,8486321992267675230262),(1380,12550840480),(1382,6899879516919020281999),(1383,121510666248348),(1384,1532010),(1386,123152886276113),(1390,1310769),(1391,130304208887976),(1392,132503232192687),(1393,1062978720112394410),(1394,131957033582759),(1395,1121530463741853863),(1396,9187568551774012211367),(1397,13208386729564038815782),(1400,1121528814205984944),(1401,38689574240771459292577806),(1402,16174776366),(1404,119853948723275),(1407,13355929156955920621615),(1408,8117553796212875042955),(1409,15100813328),(1411,75264118786714899563806927),(1412,1121529363692970134),(1413,9150666051479267893455),(1414,4746653366473757432139193024839814),(1417,11745435808),(1418,131957033582760),(1419,134702456807590),(1423,9187568551774012211368),(1424,96768768655499),(1425,1089973376687440038),(1427,10805313552),(1428,88518270001231),(1429,15101141145),(1430,1085491219280551951),(1431,1925234),(1432,1089975025954881702),(1433,616567288431679148076333121704),(1434,1121528814071316649),(1435,316943783475972634528425705494),(1437,123709488242895),(1438,1013430876867518624),(1439,846776245681037363),(1442,38690090848697360352526392),(1444,8744810635517526139046),(1447,1035931280670605486),(1449,1040449725651345550),(1452,316945295002213565533790887965),(1454,96768768712846),(1456,599232499222458924238951006376),(1457,10738704529),(1461,10201341985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c1e082c91059 0x10f4021837f00a2 0x10e021882d00a2 0x23e43ab40878b66) (w 0x26c11b887c8133 0xdf42c289d30ad6 0x211418f807316a6 0x10d4021837f007a)) (q (w 0x131c043882d1232 0x2cfc0b5407380a2 0x90417785a90512 0x18dc2b687d91056) (w 0x1fb447080d309ee 0x1ec0bc81b90012 0x1d7c2ea85d10e9e 0x10fc39782a3086a))) (q (q (w 0x55c02e8047105a 0x1d9405e805102be 0xdfc10f875d0ea6 0xc142a883a9105a) (w 0x1cc13389170d3a 0x10f448c843b06fe 0x16d402884c7105a 0x2692039c0870086)) (q (w 0x1b0c06a864d0fb2 0x16144a289530d8e 0xc7c52783450992 0x2b62ea85d1108a) (w 0x2d2410881e50715 0x5b40bc874f0c8e 0xf41d283051126 0x100c50d828c807b)))) (q (q (q (w 0x8441d1800b02da 0x6e43a7821300f2 0xd141ad852d035e 0x19343e788a7007a) (w 0x207c37986e70432 0x1504056875d1086 0x16d43a980730ec2 0x1d7c021837f0baa)) (q (w 0x10fc39782a31232 0x20b4028843d0eca 0x14459d8087008e 0xf6043882d06fe) (w 0xf2039c8ff0e9d 0x1d7201ec0430b62 0x5c401e40438646 0x86417a408780a2))) (q (q (w 0xb9c0bd8760815b 0xa342e4816d0a82 0x1bcc374864d10b2 0x24c4151875f0b52) (w 0x253419a872f0132 0x11e42ea85d10982 0xc0c4248681008e 0x14401e84910926)) (q (w 0x1d92043c449010e 0x1442498087123a 0x8443a74087807a 0x21e2d980868177) (w 0xb34422837b0e1d 0x20b401e8051079a 0x10a05ec08706fe 0x135c05e87611616))))) (q (q (q (q (w 0x1d8c3b284790ebe 0x21c01e882d06fe 0xe1442289168087 0xa2c02940db86f6) (w 0x36c48c411d8c9a 0x14401e882d079a 0xada06dc08706fe 0x1f8437985fd0216)) (q (w 0x1d4c0d78253010e 0xe1424e85b915c6 0xf42c7804706f6 0x4863b0875d00a2) (w 0x1fc2d3811d0de5 0x11c02885d11332 0xc0c20a811501aa 0x2dc3ae84f90242))) (q (q (w 0x1d843b2803d0b1e 0xdfc21d804301b6 0x21c3b18051105a 0x10e01e8051097e) (w 0x211415182710eb9 0x130421f8a350e5e 0x1d94023837f0ba2 0x2f43b0875f105a)) (q (w 0x290c0438051007a 0x12fc043837f105a 0x10a01ec03d00a2 0x20b421e803d0b62) (w 0x7e201ec051010e 0x243415a404380ca 0x146285898c808f 0x2cd203fc5410a59)))) (q (q (q (w 0xb5c28584ef034a 0x2de0e488fe810f 0x1d3a05ec3690759 0x2d242b5408d811a) (w 0x15042ed8b5881b7 0x1d543af87370ec2 0x1f1a08ac03d0eb2 0x1d6208ec5d90bb6)) (q (w 0x29e43ad412184b2 0x4e402d86f68273 0x5ee4d888f282e3 0x1d6c21d8a7d0229) (w 0x8dc046851e822b 0x25444368a7d0482 0x16c425f843d0876 0x4543ad803d0b6a))) (q (q (w 0x914030408d8b62 0x10fc21d886d14fa 0x5c44364115897e 0x128424f8aa90702) (w 0x12da08ac417022a 0x136c31d88270bba 0xbcc09d827d04be 0x16c22c89a90b5a)) (q (w 0x1d3c54086f705c2 0x25444368219046e 0x16c423c81151552 0x127c1c082fd0942) (w 0xf420b808d0966 0xd2c15684ae822b 0x23cc3ac88a70d22 0x216434f87610a82)))))) (q (q (q (q (q (w 0xf423c84b70d42 0x5ec2fb413b8ebe 0x1a9435085f910b2 0x50c3b083b1096a) (w 0x11e409d875f007a 0x23408a85dd0eaa 0x2362da87530b62 0x45617e82ff093d)) (q (w 0xf40bc86390409 0x15ac28b892e8277 0x55c42341718ada 0x60655087b082f7) (w 0x5aa0ccc541116d 0x53c02d83731626 0x1d7c1a589448337 0x285c3aa41c58ec2))) (q (q (w 0x7661cb83308397 0x1d820f2c5d90ec9 0x59435541eb8bb6 0x7e601e863883df) (w 0x86e192818909e9 0x24fa10fc5dd0f25 0x2be43af4221807a 0x2bc4738326844b)) (q (w 0x95e01e8422815f 0x12da12cc03d0975 0xf42344267807a 0xa0601e846684e3) (w 0x12e2145c03d08c9 0xf425a429b807a 0xade01e8428855b 0x1092164c03d0855)))) (q (q (q (w 0xf423542cd807a 0xb5601e839885a7 0x1a22173c03d0735 0xf43f442ed807a) (w 0xc5e01e84a285ff 0x25ca190c03d1279 0xf43f14323807a 0xcf601e87e6864b)) (q (w 0x1c321a7c03d0c45 0xf44b04357807a 0xd6e01e880a86b3 0x23ba1aec03d0bad) (w 0xf44df435f807a 0xdc601e88ae86c3 0x29ca1bac03d1159 0xf43f5437f807a))) (q (q (w 0xe1e01e86248703 0x1fda1c9c03d0e0d 0xf45064399807a 0xe7601e85fa8737) (w 0x5a1cfc03d0e15 0xf42314017807a 0xef601e859e876f 0x149a18ac03d0629)) (q (w 0xf442043c5807a 0xf5601e86e087a7 0x106a1fbc03d0fa1 0xf442743fd807a) (w 0xdbe01e836e87ff 0x25aa200c03d0c51 0xf40784403807a 0x102601e8b4481e3))))) (q (q (q (q (w 0x2a92206c03d0ce5 0xf44644411807a 0x106e01e88be882b 0x4a20fc03d0a49) (w 0xf45584013807a 0x23e00c808e807b 0x15ac4c0837d1379 0x145c5384421879a)) (q (w 0x109634682b68847 0x18f410180cd0eb9 0x109e2e982cd0d1e 0x2c1a04cc0990ea1) (w 0x15aa214c43d079a 0xbc4215c4c503e2 0x6f2217c23b05ee 0x16bc28b842f0d06))) (q (q (w 0xfac3a044338b66 0x36c29f874f0ea6 0x16c42d984210ad6 0xbbc33343eb8b6a) (w 0x145c0ab83eb0476 0x16bc51680fd13de 0x1b1434785fd016a 0x2a1c04c82cd0d16)) (q (w 0x16c426984330b16 0x11342d9875708a2 0x8dc3a740b5887a 0x10864e784c687d7) (w 0x21a21ddc5b10775 0xd3611b86d5069a 0x1a3c2fe83bb0e9e 0x13140ab8099059a)))) (q (q (q (w 0x2d42d785170842 0x10cc228843d0eae 0x21aa05ac5b109a6 0x1cdc0bc839705a2) (w 0x1d4c3ae87510eb2 0x55c04c834d0e9e 0x16bc28b8421098a 0x2d41f3858b0492)) (q (w 0x114421e84d30866 0x18442da85b10b66 0xd3637688b0816b 0xd3407e854f1239) (w 0x2d42d6859b0b62 0xd3611d886e816b 0x2d63b184470169 0x2c344c080051229))) (q (q (w 0x26454084268777 0x20fc13a858b07ce 0xbdc10c875705e6 0x91411b8a7d0e9e) (w 0x134c2d6843305ee 0x26a44a88a351452 0x10f43b185b10b6a 0x12fc22884c1089a)) (q (w 0x75c17640b5816a 0x2d844c142ed89b6 0x6c0c8442188f6 0x26454082ec884f) (w 0x16ec21e87570ea6 0x91410c84510b6e 0x263c3a842ed8852 0xc3415b868b0d6e))))))) (q (q (q (q (q (q (w 0x13dc04c87550eba 0x10f421487571576 0x114404382ed088e 0x2d42b885b709ae) (w 0x16fc57f42ed8e9e 0x18d441d89050562 0x1d7c26581b90d5a 0x914540875d0ea6)) (q (w 0x108412482f10432 0xd0c2dd80511306 0x2d42b885b709ae 0x672219c2ed0e9e) (w 0x940c583a9048a 0xd4c33c850b09de 0x10f421983cd0852 0x16dc26b82ed088e))) (q (q (w 0x10a2012c0b50ae2 0x28b4031419d8cf2 0xa5c2aa80ef06fa 0x131426082750ad6) (w 0x2a240b588b10692 0x16ec178842f05ee 0x8dc22883430b6e 0xfe406d4063887a)) (q (w 0x3f41a640db846e 0x18c06d81910692 0xd0c2db85bb088e 0x9411b80b50ae2) (w 0x142c40d891c80c7 0x9411b806301b7 0x18e0e085bc804b 0xd24176ca6d10d1)))) (q (q (q (w 0x64400d821300c6 0x74a1a4cb3501b6 0x2c84108806305da 0x2a32031cb350692) (w 0x9403182f7098a 0x642031c0b50ae2 0x844109801b0686 0x2d42b880db00c6)) (q (w 0x84437a82128037 0xd0c46e816a80c7 0xa021a4c57101b7 0x95c3438693021a) (w 0x1d641f78753072e 0x55c1a4875703ae 0x3541664257804a 0x1c141248751052e))) (q (q (w 0x1a542fe884b0566 0x121416883870d36 0x1cdc3a983ef072e 0x17f419343498eb2) (w 0x55c1a4434d8d36 0xd263f88025016a 0x5ac16c88690d4d 0xa5c14a80c901de)) (q (w 0xd4e46e83431422 0xeac1c585b906d5 0x27143af436b8ac6 0x14fc3ab87590eba) (w 0xeac2b383f98eaa 0x24744bc836b1416 0x10f401284c50982 0x237402c80b505e2))))) (q (q (q (q (w 0x2403d81570692 0x282c26b405982be 0x16416bc50b05ae 0x5741a4843d06a6) (w 0x16605a85710686 0x282c2b3887d07f1 0x95a1b5c979016a 0xdac2d6827d10fa)) (q (w 0x111c262897901a6 0x164012815f02ae 0x10f41a9834305ae 0x2d42b8815d0692) (w 0x14093861480b3 0x2374012815700b2 0x225c25640598692 0x15c43ac875d01a7))) (q (q (w 0x9e430885b90eae 0x9402c824902d6 0x10f40ae83530132 0x15c41a1834911ba) (w 0x15c41a18a6d016a 0x6a012c349016a 0x10f41a98025046e 0x57405a85710692)) (q (w 0x86411186628037 0x16603883aa804b 0x3ba093cb170c21 0x251a111c0050012) (w 0xab20f6c99f03da 0x95e2f0835b104e 0x270a13ec00307a9 0xd0401642d78012)))) (q (q (q (w 0xd060dc835e805b 0x13d21b5c4390759 0xfbc11043f9830e 0x10ce26587c2885f) (w 0x1daa21ac699095d 0x10e626d878107fe 0xb22221c3ef0501 0x1405e444987de)) (q (w 0xd7205eca2b0046 0x1a3416444538bf2 0x115e45c83588593 0x22840be8b2100f9) (w 0x118648f835c88b3 0x118e5958a7d01ad 0x1d7a232c50f0ad9 0x1d6c3b08759018a))) (q (q (w 0x31639b87550ea6 0x25a2233c6c506b9 0x11a62a085db064a 0x109e10984270421) (w 0x9c2060c0c104d1 0x62410b427188fe 0x118e0a8846288d7 0x1182236c67f06b5)) (q (w 0xd2c16944618696 0x1d643af876307de 0xdec1d2446f8eaa 0x814417881686f7) (w 0x11b433844738406 0x96442b8a5688eb 0x1774245839c88f7 0x9c60878270891b)))))) (q (q (q (q (q (w 0xc34247c42506b5 0x127e2c7839e8923 0xea41d583351469 0x12863e58096866b) (w 0x1214251c003002d 0x12ae24287468953 0x80a233c4670a5d 0x12b60b681f983f2)) (q (w 0xd7a25ac4270e9d 0x30c17b435f84a6 0x176c1ad40c385e6 0x12e6119817e896f) (w 0x28ec2d781671629 0x12fe489886c8977 0x1d3c260c0f10eb5 0x10c41428b32899f))) (q (q (w 0x272c08180ef0b72 0x287c35d88dd0196 0x96c131826502d6 0x1222065c0190522) (w 0x32e13280cb068e 0xa1612d8265163d 0x1eb226ac3b107a9 0x12443cc44db9132)) (q (w 0x13964dd80f089c7 0x12241a380f90509 0x394148826506a6 0x3961f8802101d6) (w 0x1572075c1551239 0x36a07cc7611536 0x3ba06dc26504b6 0x1e921a9ca051412)))) (q (q (q (w 0xb321f8c7a91482 0x2292244c491111e 0xfc2278c3ab098a 0x1d6a1f8c57b07de) (w 0xbc21b3c76106ce 0x99412d8a710352 0x135c2ff84f489f7 0xa4413284fb050a)) (q (w 0x13ee15d85b901b6 0x1ec2281caa30eb5 0x135a268c71d09a2 0xd963eb86c106ca) (w 0xa141b2810301dd 0x30c15d82f10352 0x36c002826514e2 0xa4407280cb09f6))) (q (q (w 0xcaa065c26304b6 0x284c43d40e58862 0x9940b584230532 0x3c212dc0cb04b6) (w 0x1d3c131c75b0bba 0xcae33681ec84cb 0x6f2173c3b505cd 0x6f21b2c25f0b36)) (q (w 0x57c17444238b5a 0x141606e82b689f7 0x13c2283ca6d05e1 0x8d4287c103101e) (w 0x21ea28cc01f0416 0xa5c2a686270b02 0x223228fc0130532 0x1d7a292c16b02fa))))) (q (q (q (q (w 0x149e19286f9129e 0x1d82098c1310ead 0x8444da858d0a4e 0x134c1b2852503c6) (w 0xb1c07f85b10b66 0x28ea1b2c01305e2 0xd9454489b504f6 0xd9600980ff05e2)) (q (w 0x143a293c9790ffd 0x1674179852702e6 0x26d41058a3b04f6 0x4c00f8291030e) (w 0x842874527846a 0x642f3452d89e2 0x2a2405c82f30a5a 0x6611a8527052a))) (q (q (w 0xa544da859b10bd 0x8c411680190d06 0xc28f875506ca 0x7c28740198026) (w 0xeb41bc83aa86cb 0x11540ab826a86f3 0x281c1b280e901c6 0x16c400985990afe)) (q (w 0x13a40de40e38b66 0x4c2d980e30b5e 0x13c2071c2910e9e 0x4c074c5af09d6) (w 0xc142478756837b 0x35420c84f116a6 0x1b2c2b0876084d7 0x6f21b2c3af064a)))) (q (q (q (w 0x7a411c82f304d6 0xa4402081a502d6 0x6f407185a084d7 0x9ac17b815f088e) (w 0x1d3c078875b0026 0x59406382e481c7 0xbdc17880e31306 0xa443a780f104d6)) (q (w 0x25240de89ca818f 0x114c2b040e382ce 0x13ac1d583af037b 0xbdc1a8821909ee) (w 0x3c4139801305e6 0xf3c19a886284d7 0x63c071826b0f62 0x1d3c07880c702ce))) (q (q (w 0x4d43ad40c7803e 0x38e00f807b0012 0xbca135c74f01e2 0x2c9a139c2f10136) (w 0x1d6a20cc08501e2 0x27c1d28a35098e 0xcfc275841905ee 0x3c40b3818f06a2)) (q (w 0x9ac139801f0e9e 0xbda04fc013018e 0x27c593895d0d92 0x31c135808504e6) (w 0x27e3a780f10026 0xbdc54481e90d05 0x31e14a895d05e6 0x111c09980210ffd)))))))) (q (q (q (q (q (q (q (w 0x2e4260826b826a 0x1d3c04f8013052a 0x2e41358012813f 0x9ce36888f284d7) (w 0x1d7a135c26b0eb5 0x103c31a883b10ea 0x57c0ca8753081f 0xbdc0d286c88833)) (q (w 0x9240b682c70832 0x1cdc168840e8833 0xbcc10c81570ea6 0x9d420c440f85e2) (w 0xa640b6874f081e 0x103e04f82970492 0x13dc275836510f9 0x2c240c5874f032a))) (q (q (w 0x103c14b85b110f6 0xd96009809f0532 0x57c1e7899910fd 0x2c2428884eb06ca) (w 0xa6420785b110f6 0x1d6c009809f052e 0x643aa874f01e2 0x139459340198006)) (q (w 0x2b9414a409f8e9e 0x621b2c25f1366 0xd244f1401983d6 0xd2600c888105e6) (w 0x40c17181f114a5 0x5ac11d892705e2 0xb8e00c82990692 0x7921a4c88105e5)))) (q (q (q (w 0x9ac14c42e385c6 0x9ae17180f1052a 0x50430885650cd5 0xa4412e825f04f2) (w 0x3bc218887c8283 0x28e212ec8db0206 0x2403d83a90a66 0x167446d899f04ba)) (q (w 0x10438a801f0c22 0x1ee1228141052e 0x9d413d86111305 0x2f203dc07b05e2) (w 0x4cc2d885b30786 0x7c451584210ad6 0xbc40b58ac3117a 0x28c17b40bd932e))) (q (q (w 0x1ee05e807b05e6 0x1ec05ec1e50025 0x1ee00c874f04d6 0x2cd20a0c8770025) (w 0x55c0a083430b62 0x1ec46a82411052 0x265a03dc7550032 0x20a417982f70146)) (q (w 0xcec07a81608147 0xa5c28a810301ca 0x1b541a882e1030a 0x3fc17b88691102) (w 0x4a2072c141046e 0x3940b5814903e2 0x8dc17b88690282 0x14942d88b3081cb))))) (q (q (q (q (w 0x3940b3816502fa 0xe3a072c23710d2 0x15ac084854b123a 0x108c2de40f5879a) (w 0x3d426988b5033a 0x7c446a816b0daa 0xf3408481570ad6 0x21a417b80ff01ca)) (q (w 0x6403d82370eaa 0x1acc1a382848033 0x29c203dc2f1169e 0xb640b58295034e) (w 0x16d40a082db0576 0x28443980ee81cb 0x91c35381590136 0x13ac496800a81df))) (q (q (w 0x29c40718097058a 0x3bc0b4823903c2 0x30c14a82970316 0x38e178834700f6) (w 0x2c2427b84530ab9 0xbc410c80e30196 0x16e40c085b501ca 0x1d3c07887b10f1a)) (q (w 0x640a0821f0006 0x150423e839e81c7 0x1d6c28c87910f16 0xbc410385bb012e) (w 0x26d42c6816b05b2 0x19f412d829502fa 0x38c3b085b90d76 0xc0a0821f0186)))) (q (q (q (w 0x25c09a40e38032 0x5ac16c82f1040e 0x32c14a817d030a 0x4a04bc6bb0cfa) (w 0x6404b8013823a 0x252453740e581c6 0x1d52077c0c302be 0x16bc27584c512aa)) (q (w 0x30c0af80ef15ce 0x64071801301ca 0xa54065829881c7 0x6400980e30197) (w 0x62009c0190b6a 0x40c46040e38b6a 0x18445338a19026a 0x21a402084d70d4e))) (q (q (w 0x5ac16c82f10b72 0x32414b80e30686 0x30c06588dd04b6 0x4e05e80130032) (w 0x663b085f70ebd 0x21f2064c5170ad9 0x1774208405980b2 0x396175880481c7)) (q (w 0x162063c0c3018d 0x176c2064059800a 0x3d6001812081df 0x262a08ec25f055d) (w 0x177c20441218a26 0x4ee175813a8253 0xf20a0c5d9093d 0x166c08e403d8bc6)))))) (q (q (q (q (q (w 0x5a61188458823b 0x1eda0c0c50b0db1 0x11020c5c791166e 0x23f417a419d859e) (w 0x17643c441e1845a 0x96e2ed8748848f 0x9761418851056d 0x15a135c3390599)) (q (w 0x1d5c247835d0722 0x4c27b821903d6 0x10f413a829701aa 0xbdc0f4816b06a2) (w 0x1d3c0fc80bd05e6 0xd240b6827b136a 0x86417981e902d6 0x15e0f580bd05ee))) (q (q (w 0x7e605e80c31109 0xc1c34681b704d5 0x123c1ad83fd061e 0x1f14181879d06da) (w 0x4740fc80570f0a 0x10f422384e90e9e 0x2b9c4da833f01aa 0x9ec1a8816d052e)) (q (w 0x4c0b5834904ea 0x7a410c80c303d6 0x15e05e82f305ee 0x1e743dc80270921) (w 0x12443ae411d8f0a 0x7a63ab8013036f 0x6a42d785830242 0xa6406a8347052a)))) (q (q (q (w 0x15c21e82f7034a 0x9720fcc1eb017a 0x1e043bd8065061a 0x9c0fc425d8e36) (w 0x160c090811d04ba 0xa5414c85af01aa 0xd1c0d4874f087a 0x15c4ae8b13034a)) (q (w 0x2f400980c305ee 0x6dc3ab405783d6 0x10f40f581e8823b 0x16045734121817a) (w 0x35414b829910f6 0x48600180bd0242 0x20ec349836107d1 0x1d8c19283590df2))) (q (q (w 0x55c39b81eb0b62 0x6dc1ea875e836f 0xed40908057004a 0x963a980130ec2) (w 0x23c27a853b119d 0xc0128b26811f 0x15a012c0570966 0x25241e841219606)) (q (w 0x2f406581870b5e 0x1b2c54e8760836f 0x5b40f582030c66 0x2a040db84f70242) (w 0x9406581870e9e 0xe3402b815f017a 0x141c10c80030026 0x2f401280cb0306))))) (q (q (q (q (w 0x2f404b807a80af 0x2ba203dc057004a 0x15c03d82d90b6a 0x9605e80250196) (w 0x23a02bc1eb099e 0x32c4ce81330042 0x2f40c389390c4e 0x16c444f84ba8043)) (q (w 0x2e406580570042 0x1ee05e82950532 0x39c13c8b150b5d 0xa5402b80211476) (w 0xbc2047c0bd0196 0x4cc03d885f155a 0x8404783650196 0x2e400580bd00ae))) (q (q (w 0x31203dc2950532 0x149457481490b66 0xbdc283827b0286 0x4c1c6820b05e2) (w 0x8403d8ae702fa 0x23e05e8057004a 0xd940b5822d16b9 0x8403d817d017a)) (q (w 0x1c6a047c08f00ae 0x15041ea802706fe 0x25c0c5879a812f 0x138a04bc38d0e3a) (w 0x25c3bf87ad004e 0x2c25081730ec2 0x3540a18219046a 0x9ec14b82f305e2)))) (q (q (q (w 0x7ac0478ae910f6 0x940108ae70026 0x15c03d8185017a 0x9c551839c811f) (w 0x1dec23d877c812f 0x3540b980970f0e 0xbcc3ad871d0286 0x7ac2db887b052e)) (q (w 0x28ec13d82f1046a 0x2b9c04785b10b72 0x2f4012802100f6 0x2c009838d00ae) (w 0x8602b807b030a 0x1d6a03dc46d0505 0x9c1c0408f804a 0xe34047871d03d6))) (q (q (w 0x582047c7530026 0x5f40b580550206 0x15c0e4867d0d76 0x32c01280c30042) (w 0x27a02ac0bd011e 0x15405e80c3010a 0x5f411a850680af 0x15405e80cb00ae)) (q (w 0x23e13d831a80af 0x840378ae702fa 0x15405e823505e2 0x83c0e182e4812f) (w 0xbdc0a980971102 0x8411a806f05e2 0x31a04bc05700aa 0x27e04280bd164e))))))) (q (q (q (q (q (q (w 0x59c0b28a6111a5 0x3c404f818f12be 0x15402b80970e9e 0x156010800503d6) (w 0x257c10581a5011d 0x1e6202bc00515ce 0x9c03d8139088a 0x1c843bf87ad00ca)) (q (w 0x217c3a780f10f62 0xbdc02b80c70692 0x1540a180c305e6 0x940f580bd0026) (w 0x16c459140278042 0xe3410c89f9054a 0x1ec405e80cb0026 0x7ac3a780f1013e))) (q (q (w 0x16c45444055804a 0x1543b382a505e2 0x1d3c07887b1013e 0x940f58013071a) (w 0xd9a02ac0bd0196 0xd4c01d838b08f2 0x135c29885391556 0x50c2ff84f709ea)) (q (w 0x1a0c17983e10b5e 0x8b44438235113e 0x15407f827f0432 0xe3414a80cb0532) (w 0x1401280bd0026 0x8601380210012 0x9c0108187099d 0x21a2010c1eb004a)))) (q (q (q (w 0x2f406580210de2 0x22f40c0402584ca 0x26542ff89dc804f 0xe3414b80410e2a) (w 0x9040b580bd0026 0x12c201dc0210476 0x1d743ab830d0cf6 0xebc04e8161088a)) (q (w 0x8442b584f702da 0x78c0f88ac300ba 0x21a4009814911fa 0x1d3c11b80ff05ee) (w 0x10601080bd04c6 0xa5c13181310e9d 0x12244c285ce80ab 0x16c42db86d10bba))) (q (q (w 0x107422a83010aaa 0x2742b5853f00aa 0x354081816100de 0x1b541a882970a2a) (w 0xb1c07f801305ca 0x1d3c11b82f710d2 0x1d6c05e802504c6 0x15602080210006)) (q (w 0x2aa4170816902d5 0x4c1c6813300aa 0x84131874f10d2 0xf5c05240558082) (w 0xfe111803f140a 0x99c34f83750ea5 0xfc0e985b70da2 0xa5c081802d02c2))))) (q (q (q (q (w 0x5ac2ee86d505c2 0x85410988a1030a 0x50c434804100aa 0x98c3a7823705ee) (w 0x1d6c05e8021004a 0x1b54215816a804b 0x8dc17b8869004a 0x4d414b402d8042)) (q (w 0x5a403e8009005a 0x94009838d09f6 0x1262016c0bd0266 0x28c05e403f82be) (w 0x282c01d40418042 0x8dc01280bd0e2a 0x10f408e403b8042 0x4c06a8291024e))) (q (q (w 0x8ec0b580bd0036 0x9402080030482 0xa6201dc03b0042 0x1d3c540803b095a) (w 0x4c1c68219046e 0xc05e801b007e 0xee01080250082 0x78c010802d1505)) (q (w 0x5c202ac03b05e2 0x6e4258875f075e 0x1d7410287530eae 0xd6c1a7867f0c7a) (w 0x1d3c1c68a810006 0xfc00982e500aa 0x9402081570036 0xec17882750042)))) (q (q (q (w 0x36c010403f817a 0x35408e4057817a 0x10f401f816d0532 0x15c00980030036) (w 0x2f401080250082 0x9d402b82e5117a 0x9402081570042 0x4e05e803b05e2)) (q (w 0x10401084c50ad9 0x74a01fc03b004a 0x4d42628009151a 0x28ac283802d0426) (w 0x104010803f0a2e 0xa5400f803b004a 0x9605e8013052e 0x940b280551305))) (q (q (w 0xec1788013004e 0x223a009c0bd0042 0x8622b86db07e2 0x1d42012c5030739) (w 0x19943ad402d8026 0x6940f7403b8eb2 0xa8c19e403f831a 0x2a2c0d4817e8083)) (q (w 0x6000802480ab 0x963ae88310ec9 0x100202bc3570fb2 0xccc1ef406f872e) (w 0x6000875a80f7 0xa4a01dc0030075 0x23e09c807d80b6 0x299204bc43b122d)))))) (q (q (q (q (q (w 0x2c4a04fc4171226 0x8cc06440a38286 0x2e60a1851a814b 0x2f63ad82dd028d) (w 0x30e3ab80990921 0x2e605c84fb0179 0x246205ec0030185 0x6c1ad40c382aa)) (q (w 0xeec52b84c70d1a 0x114421e80990eae 0x94c3a985bb0eb2 0x162a062c7510006) (w 0xb3451c83e70b5a 0x10f404c87571302 0x31e2d884d308a2 0x924193817b0e6d))) (q (q (w 0x1d6441d868d018e 0x16cc1ac835b0ea6 0xc3b180b50b6a 0x26440698758818f) (w 0x10f421480990eae 0x3262b8875d08a2 0x10f406489910189 0x247417e80c705fa)) (q (w 0x26424740c58026 0x1d5c00d83050026 0x10f4263892108a2 0x267c0f689431472) (w 0x31600180c50a16 0x14426b857f0b5d 0x146062850b087a 0x6c24880130131)))) (q (q (q (w 0x10f426384510eae 0x31e3ae87550006 0x1d4c34c8397095d 0x1d8c05a85b506b6) (w 0x1d5c27b8759026e 0x10f404f849d0926 0x1d7c001891d089a 0x31c23c875d0eaa)) (q (w 0x792028c0c500a2 0x142c04f40c5816a 0x24e412f8ae0818f 0x1a4c1e240c981fe) (w 0xc941ac806f0df2 0x16d43a982d1072e 0x1d6423c8003018a 0x15c453e8737121e))) (q (q (w 0x276c08040cb83b6 0x2a6c2ed83250df2 0xc2d880cb0ec2 0x32e53e873708f2) (w 0x1be447982c70cdd 0xc942c688c70d96 0xc3af8a9b01de 0x176c065876308f2)) (q (w 0x20e438240d38ec2 0x3561688397070e 0x14a057c253015d 0x1d8c1ac869306c2) (w 0x243c3ac83250df2 0x176c001834f0bfa 0x1cdc06580538ec2 0x1d8a069c0d314fa))))) (q (q (q (q (w 0x31c3b284790946 0x27a206dc0d30196 0x1d44151872f02ba 0xc943fd40e78eca) (w 0x130c2dc895109ee 0x39c06d82c705e6 0x79446380af0ea6 0x1d8c06980c70eca)) (q (w 0xc00987510196 0x29f439b890f0eb2 0x25604a8140818f 0x31c23c80030986) (w 0x5a069c7630eca 0x1d9400182f5058e 0x1d3c59683fe81b7 0x36c10c8237012a))) (q (q (w 0x1d7423c800301a6 0x1d8c3b281e5018e 0x15c3b040958ea2 0xc39782a3012a) (w 0x231c0f28765018e 0x25fa02bc7510ec6 0x1d8c0018017058e 0x4c3b2847900ae)) (q (w 0x1c44514875480af 0x10f44898a350eae 0x1d7448787590006 0x25602b8763018e) (w 0xc9437c88f315a1 0x34e00187610bb6 0x14e53e80530e6d 0x1d5c2178a770451)))) (q (q (q (w 0x225c29581af087a 0xb1c029875f1536 0x1b6c1b0875301a6 0x1a6437c85fd120a) (w 0x12dc192834f06b2 0x11e400187610bb6 0x29f439b890f0eb2 0x15c063875d0ec6)) (q (w 0x3544f4875280a7 0x6c21e875707de 0x243c3ac8479012a 0x15c3b18a7d0e6e) (w 0x14e02980130ea2 0x14602880578b62 0xf343aa847503b5 0x10f43ab8051075e))) (q (q (w 0x1d7448787590006 0x14c2b880c5018e 0xcc41cb810080a3 0xc1ac869300ae) (w 0x29f4487875908f2 0x15e0298571018a 0xf344cc87dd122d 0x15e02880c700ae)) (q (w 0x245c1c285b10d51 0x14c26180c700a2 0x32c029405180ae 0x2561a582d480af) (w 0x1122062c24108c9 0x31e3ac876303ae 0x94200ac01509c1 0x24244cb40cb81be))))))))) (q (q (q (q (q (q (q (q (w 0x356563877281a7 0x1d3a06dc1b901c9 0x11f412b407980f2 0xecc0a5838081bf) (w 0x3c627b850081cf 0xd62012c8c70049 0x8a43af40218042 0x3fe3ab875d0eb2)) (q (w 0xb32080c5b50d61 0x1dc05b41038d1a 0x62430440b7800a 0x1a14263411d803a) (w 0x49e1c987608243 0x201c310801f14f5 0xde4181401f8fae 0xe8403d4131863e))) (q (q (w 0x2742da84d709da 0x7044e68a83084e 0x15b4458838302ca 0x21a203dc0130ad2) (w 0xbb44848063057a 0x107a03dc07b0026 0x1d7c43c8763118e 0x8341b5409d8b6a)) (q (w 0x2472099c7d7063e 0x243c06b41359276 0x20f438141379656 0x1ee11b807a8283) (w 0xa320a4c2071161 0xec4246414b8546 0x5860ae812082ab 0x185a0b4c1650895)))) (q (q (q (w 0xe8427641718a16 0x28fa0b9c9470a16 0x15e20bec9190782 0xb4400b417f8b86) (w 0x60e2c784688303 0x115a0c2c46d0aed 0x94c00b840308be 0xc543ad40178b1e)) (q (w 0x1dd20c5c7650006 0x9620c6c73501ba 0x1c5c133418f8bc2 0x3f442341b7862e) (w 0x17743bf40fd8936 0x25420edc75f0372 0x1bdc0f541e3867e 0x1dd20f4cac905ee))) (q (q (w 0x16f20f6c0130bb6 0x50405a81f18ae2 0x7a412385db0f0a 0x87a0f4c75f0372) (w 0x76e0f481db13d2 0x7ac0f4c01b03c9 0x26e20edc9e303b6 0x135a072c0e50fa6)) (q (w 0x4c28580871366 0x278c0f482f683f3 0x135c043875c840b 0x4c4f180b50ae2) (w 0xf341d4420b83e6 0x4c066820a841b 0xc14490876c819b 0x139c3b783450696))))) (q (q (q (q (w 0x1dc406a81410a5e 0x83e05a80130ee6 0x8560b5835105e5 0x82c05a80e509ee) (w 0x241435a820f0ebe 0x3340fe86350c6e 0x2d42b884d7010e 0x9040f980130ba6)) (q (w 0x278c10c81e90476 0x2d60f281db040a 0x1e9a066c1d90eb1 0x176c0c640e58bb6) (w 0x2d40f5418d8026 0x7662ed8784816b 0xc3414784250c95 0x1d5c06e85d302f2))) (q (q (w 0xac1a6828083b7 0x1c0c53e84790e8a 0xae3d1888f089a 0x11e407e83870e79) (w 0x192c1f787030d32 0x5e40ed828f0f16 0x174c06e82530056 0x2d42d887630b6e)) (q (w 0x43c438402b8eae 0xc3423c80fd0e72 0x1db43b787710e06 0x16c43b185b70056) (w 0x1d4c0098757016a 0x282a015c0b50b72 0x24720edc0b50a16 0x2d401583cd1322)))) (q (q (q (w 0x96a015c43d03b6 0x3ac16382b3021e 0x1a3c4e582f30bfa 0x76e0f6825314ae) (w 0x59c17b85a110b5 0x634072844703b6 0xac0ec843d0eae 0x16e42db85b10ec6)) (q (w 0xae39780b503e6 0x794015801b03d5 0x2d60ae80d68057 0x278c015845103c9) (w 0x10f452b87568057 0x1d3c11b81ea81af 0x278a015c2f70056 0x7940f5802b0036))) (q (q (w 0x25042e0839a8037 0xc1ae86c50a52 0x612015c01b0696 0x18b4188862b1496) (w 0xd2c23381bf0c5e 0x39600d83570d6a 0xd6a05cc0b90271 0x6c0de41678036)) (q (w 0xfbc2c7839a830b 0x151c1cf418d8036 0x2c020dec01b0906 0xbca0dfc363092e) (w 0x94c1db81d9858e 0x4c56487530ea2 0x114454c41db8036 0xa7c0d0872f030a)))))) (q (q (q (q (q (w 0x7ec0d8831d02c6 0x41c2f782d10562 0x1a43b0873703b6 0x17f4549875500ce) (w 0x94c1ab834f1056 0x21941368ac90ea6 0x6c009875103e6 0x4c432815480cf)) (q (w 0x57c3ad814303e6 0x54c39b87550ec2 0x1d8c10c824500ce 0x97c3b140679502) (w 0x41e2cd876280d3 0x16820aac58b0ec5 0x15c426b41858ae2 0x6c62b882688343))) (q (q (w 0x16aa0edc01b04b1 0x6c2d241e58036 0x7ae00d85a683d3 0x157a0f6c571080d) (w 0x6c2e541fb8036 0x82e00d829a840b 0x1582107c01b0559 0x6c17f421f8036)) (q (w 0x8a600d83228447 0xd3a119c01b0649 0x6c1ab423b8036 0x94600d8358848f) (w 0xd8212cc01b06b9 0x6c1b8425b8036 0x97e00d837484bb 0x2bca131c01b0701)))) (q (q (q (w 0x6c1cc42658036 0x9a600d839c84cf 0xf12135c57104dd 0x6c1e9426d8036) (w 0x9d600d83f684df 0xdba13cc01b07fd 0x6c200427f8036 0xa0e00d84028503)) (q (w 0x1b92142c01b0829 0x6c20d428d8ae2 0xa5600d89da8523 0x4ea046c08d0ec5) (w 0x15c44f6413b8036 0x88600d8220852f 0x10ba07ac01b01e9 0x6c21c429b8036))) (q (q (w 0xa962b883ca853f 0x1d8a156c01b06bd 0x6c23342af9366 0xb3600d84608567) (w 0x19ba16ac57108dd 0x15c453842e38036 0x3e600d80f885cb 0x115a175c5711499)) (q (w 0x6c0ce42ed8036 0x2f600d80bc833b 0x90a17fc01b0681 0x6c02042438036) (w 0x14e2b880528083 0x31a000c01b0001 0x6c03740c78ae2 0x15c400d802080df))))) (q (q (q (q (w 0x9600d80248043 0x30204ec01b0139 0x6c07340c18ae2 0x326064876281cf) (w 0x6da00bc01b002d 0x15c4033401b8036 0x8dc013886880cf 0x6de26582fa804f)) (q (w 0xc242843502cd 0xb4413682b485f7 0x1172087c10f090a 0x1e44136c2590996) (w 0x14aa15ac0030f1e 0x96436282cd05be 0xb7e0d7853f0006 0x8dc5908a951161))) (q (q (w 0x154c181c0050026 0xb7c2dd81d3039e 0x14d415a81e70a6a 0x7b215ac53f035e) (w 0x250c2aa84770602 0x12400481e70a6a 0xad429a875e85bf 0xfe42188298856b)) (q (w 0x79c0e781a1030e 0x33c09f41878a6a 0x21341038170819f 0x5260a484ee827f) (w 0x5c612983090561 0x1ddc102c3090409 0x8cc2fe86f902e2 0x1be410241718476)))) (q (q (q (w 0x5c43c482330b1e 0xb7c0c3813f0006 0x6bc29f81f10aa6 0x73c15a81a1009a) (w 0xb32026c53503ce 0xb343be41718006 0x158c17841878ef2 0x68401f84ef03e3)) (q (w 0x72415e8005056a 0x79c29a804d0aa6 0x7260018166809b 0x1eaa026c0130099) (w 0x7c40a44205859a 0x154c15a81a103a2 0x14d402681d3057a 0x261c145404d83ce))) (q (q (w 0x42c1404149870e 0x22d403483e283e3 0x74c0a280c915be 0x14d42a98089039e) (w 0x13dc0f2406983ce 0x8dc45840c98dce 0x154c04481cf0192 0x8cc02681e70a6a)) (q (w 0xb3402340c98006 0x12ac0a44047830e 0x5541f380470f06 0x13a436a827b05c2) (w 0x22c40b48a9515be 0x73c0d7853f1642 0x14d40e980050aa6 0x8ec2fe82c703ce))))))) (q (q (q (q (q (q (w 0x25c400181670d32 0x21a411b804d0112 0x14d40f38553039e 0x11e02680690112) (w 0x21a430382c703e1 0x1ccc1818237018a 0x11c3be876f0546 0x25c40d780c900d2)) (q (w 0x154c04481cf03a6 0x79c02685550706 0x8143e140478a6a 0x6bc29f80470f2a) (w 0x1344b880030a6a 0x2b7c0838610808f 0x15541c181cf014a 0x2240f38553008e))) (q (q (w 0x74c1818535009a 0x79c2a98089039e 0x1382023c535009a 0x96435b875d112a) (w 0x22c427b83050006 0x2240e883a90412 0xc2c1e1804503a6 0x79c2aa830106fa)) (q (w 0x7a2026c535008e 0x1d5c242809d0dd2 0x1d6404488c70e6e 0x7bc3b28adf019e) (w 0x13dc0268133027e 0x22415e88b10342 0x82400582c30b76 0xea44bb81d303a2)))) (q (q (q (w 0xf0c1be8389008a 0x79c29a89430aaa 0x14d40f38553008e 0x1d6c3f981fa808b) (w 0x225457f40478ec2 0xba2026c75d0ebe 0x13e4575406982b2 0x29634681c8813b)) (q (w 0x1e0c3c089b90ed5 0x32612982fe818b 0x91a067c48b0301 0x2cf2083ca571096) (w 0x127448c413382ae 0x5ea099c133028b 0x113c53e414994d2 0x5a623e826882ab))) (q (q (w 0x5960b281c1084d 0x1d6a0bdc08b0d59 0x12142214147828e 0xa6c2e282ec8303) (w 0x61e12983ef0506 0x706479885904a1 0x35a0e7c54104d9 0x253403040d78132)) (q (w 0x1d7413c802c83a3 0xb240b3402d832a 0x7962e182b083a7 0x1c643b08ad5024d) (w 0x65402341e78ebe 0x7c655180ee83df 0x25c2093c003024d 0x5aa102c40503da))))) (q (q (q (q (w 0x31202dc54900b6 0x259402d40c5809a 0x9ee0a7892680b7 0x52a140c14f1051) (w 0x13dc279414b81ba 0xa440b6830509be 0x1cbc151814b0a0a 0x59c346823b0c9a)) (q (w 0x5a20a5c7570006 0x1d64149807b0fe6 0x1d6c2dc85bb00d2 0x121c3ad40698336) (w 0x1d4c00180690172 0x1ee216897880d3 0x2e657881f901a5 0xbda069c9131089))) (q (q (w 0xa8c3b2416782b2 0xa2e27f81e883f3 0x2c2a123c003048d 0xb1c1584299888a) (w 0x84403682f8856b 0x5440aa812080db 0x54600182028243 0x7f20aac0030401)) (q (w 0xc14441fd8006 0x80e001828e8403 0xc82108c0030445 0xc11442238006) (w 0x8ce00182328453 0x94211dc0030475 0xc12c42518006 0x98e001826284b3)))) (q (q (q (w 0x99a132c00304c9 0xc13442678006 0xa2600183bc84d3 0x4a213fc00304fd) (w 0xc07741298006 0xa3e001829081df 0x88201ec0030079 0xc14d42218006)) (q (w 0x95e00182568523 0x11a214dc00308e5 0xc15942c98006 0xb3600184b68567) (w 0x10216fc0030919 0xc06540418006 0x8600180208197 0x39a06fc00301bd))) (q (q (w 0xc26a40e78006 0x5e001801685c3 0x3920dec0030379 0xc0c640e58006) (w 0x60e0018182831b 0x33a0f3c00303cd 0xc0e740cf8006 0x7c600181f0839f)) (q (w 0x5a20e9c00303a5 0xc0e041698006 0x9b6001826c8383 0x61a176c0030c89) (w 0xc08341878006 0x3f607e87028007 0x254a01fc03f0325 0xc6402c410785d6)))))) (q (q (q (q (q (w 0x9a6134875a8327 0xa6a13ec3af04f9 0x23fa14dc05d00e2 0xd8c36080050092) (w 0xc0a024c01300ee 0x4c47f81c30b6e 0x1dc00283630d82 0xd8c11a83e48387)) (q (w 0x1ec23b42eb80ee 0x2a1400281c305d6 0x1dc1b180490d82 0x4ac1fd847680f7) (w 0x1dc1d487cd121e 0x76c3ad41c386c6 0x6440e488270146 0x1240e1807b1642))) (q (q (w 0x1b041d483af000a 0x126009807706c6 0x8dc11986cb0031 0xebc2db82d70432) (w 0x661b180770752 0x1f3448789350255 0xd8c00c807b8752 0x23c18d412b80ee)) (q (w 0x50c09582e90146 0x98c3ad40a380ee 0x1dc1b183a9075e 0xf9c0e940a38146) (w 0x243c0b084770132 0x2a1418287cd0146 0x1d5c03b83630032 0x24d200cc0130092)))) (q (q (q (w 0x194c3b240499226 0x28e3b087190eba 0x1d7c0ca87f30bed 0xd8c03d412b8ec2) (w 0x68c024820480f7 0x6461b183a90012 0x6fc23c829304d1 0xebc03d819108ee)) (q (w 0x1ee1b187cd0752 0xd8c1d480491005 0x3640b0407b80f6 0x243c340819281b3) (w 0x104c0f641918032 0x125424981d08327 0x18f40ca829e8347 0xe841e686490476))) (q (q (w 0x643a78013000a 0x16ec03d807100ba 0x6fe4b885b70342 0x6fc02c842d0325) (w 0xd8c004847712e2 0x254401640098032 0x1d3c2db813d066e 0x243c038805d0032)) (q (w 0x1ec00481910d02 0x91c35a80c48013 0x652016c251120a 0x13dc016405980e2) (w 0x236c2b5856d0a7e 0x18f414f821900b2 0x16ec0d088070476 0x4c00283fb0b6e))))) (q (q (q (q (w 0x1ec02e80190e9e 0x12fc02c402d92e2 0x8ec31e829f0432 0x16ec2db847701a6) (w 0x1d3c0098363005a 0xb603d805d0032 0xe92062c3a10571 0x164062830b0092)) (q (w 0x8ec31e829f0432 0x643a78363000a 0x16ec2db807b00ba 0x79a016c013005a) (w 0xa6c0b684ef09ee 0x1c43a7823b0c7a 0x231c0f487648093 0x13bc27b82330dce))) (q (q (w 0xb4024803f010e 0x16dc2dd89710342 0x2403d8019000a 0xb7c39b40058026) (w 0x25c2016c75b0013 0x1d7c01fc7530192 0x1d3c00985b70ea2 0x1409281050032)) (q (w 0x7242ba8102800b 0xa8c06e80410452 0x12606387568033 0x15e202cc19b0e9d) (w 0xa8c111407189ba 0xc7407b820280f7 0x211455c40c584a6 0x10f404f8a350482)))) (q (q (q (w 0xf344fa88250876 0x31e1518128813f 0x182069c10d0945 0x1d6c0a184fb054e) (w 0x2dac3ad40dd96d6 0x15c49d40c38186 0x51c07bc43b1232 0x51403040c38186)) (q (w 0x1d72081c0c30272 0x4a40a883051346 0x1d840ca875505ce 0x13dc33f863d0e32) (w 0x2a0414781c90476 0x27d421e87650546 0x18409c81330206 0x1cbc06e874f0186))) (q (q (w 0x30e00987510286 0x16c06140dd887e 0x40e0a180aa80b7 0x40c0a1895d02d5) (w 0x4360b682028207 0x7fa094ca030185 0xb443b281c1019e 0x1d6c06184450916)) (q (w 0x1d8439b875301ba 0x2b2202dc05b0252 0x16e081805b0286 0x1f606180dd00fa) (w 0x50c17a82811439 0x37402d82930186 0x30a081c07d0dee 0x9ec0b54129888a)))))))) (q (q (q (q (q (q (w 0x37402d829300fa 0x23c4051407d8186 0x132427740a39502 0x3ec59785c10af2) (w 0x1d4c3ae8047041e 0x5540a88719077e 0x1d8409580a304f2 0x1b2c31e86dd0eb6)) (q (w 0x8cc11d82470d3e 0xbdc10c81a9034a 0x50c4b38b130e9e 0x4a408180130ea2) (w 0x30c06e805b0526 0x943b0405b80fa 0x1f61638182804b 0x1d3a051c10b0505))) (q (q (w 0x84a061c05d04f2 0x37611b813f02e6 0xa8c1318901051d 0x3c008826681f7) (w 0x40e08e874e801f 0x59208ec3951289 0xfbc0154129845e 0x1d5c44a87590ebe)) (q (w 0x4f61bd87128057 0x83209fc31f02f9 0x5161e683c90d3a 0x4c2022c0450ad5) (w 0x57409b4131886e 0x51e0ab89f4826f 0xf3423181570105 0x68406e80868107)))) (q (q (q (w 0x243c48340dd8026 0x8b4047816a82ab 0x50c17b8231046a 0x7d415a82f8811f) (w 0x20f409a41658432 0x80c0b6806c82e7 0x8ec2fe82471056 0x93c165826e80db)) (q (w 0x864061833482fb 0x55c41284c707b6 0x91441240c3879a 0x78c54b419187ba) (w 0x4dc04f8141098e 0x4cc0414193879a 0x28a2041c15701fa 0x131c09e83350746))) (q (q (w 0x181209ec3cd013e 0x2d8c085400d801a 0x6963a985b70217 0x6fe070897b1325) (w 0x1d411a81e1065d 0xbc054800c80eb 0x36e56e80da801b 0x17bc115803700fd)) (q (w 0x92c30081630c7e 0x5dc143887503be 0x3440a82ed032e 0x17f431e838d0152) (w 0x21412889050476 0x592006c74f0372 0x25c201bc23b0bfa 0xbb401b807f84a6))))) (q (q (q (q (w 0x1d3c11d863d102a 0x1804301806a8153 0x80c167816f02ee 0x6e4125864d10ea) (w 0x2a4017807f0bfa 0x2143a9874f0476 0x1403a800d071a 0x694085875f0ea6)) (q (w 0x16dc01d400d8ea6 0x14fc05c8a9a80d7 0x1d7c006803e80ff 0x1ac00280750e9e) (w 0xa1c05681fc800b 0x1401d400d8372 0x17044658476800b 0x15f41f3821108f2))) (q (q (w 0x1b743ae84cb0af2 0xfe1288905048e 0x238c39b819b0e5d 0x1ae3b288c7019e) (w 0x37454d8add008d 0x1b2c3a7803f00d6 0x1d7c3ad82330dce 0x5fa01fc75304a6)) (q (w 0x11e3ae804d0996 0x17c40a803705d9 0x58c0588613022e 0x18f43b282a1119a) (w 0x7cc12386dd0c9a 0x21d416782d102fa 0x1d4c11d85fd04a6 0x37403f81ee806f)))) (q (q (q (w 0x7cc43a8047006e 0x8ec2fe8253007e 0x91c36e82330d96 0x1d4c22d8251120a) (w 0x25c4082875f0e32 0xa0a002c0050b6e 0x1d4c002897103b2 0x129c3b040058076)) (q (w 0x76a01bc7590e32 0x143a8403f875e 0x252c39740058026 0x231c06788e30e6e) (w 0x13612f86e70eca 0x4c3ad81cb0001 0x96c5b1873680bf 0x1a642fe86f90e32))) (q (q (w 0x72411d82330766 0x1d4c3ac87550002 0x142db875b0026 0x1abc2f9822280eb) (w 0x5c2bc82cf099a 0x1b7412984d90b1e 0x26dc10a4017848e 0xb82042c8290a16)) (q (w 0x1d543b0875f15ba 0x2a63ad8075000a 0x1363a9804d0eb5 0xf6c3a7804710e9) (w 0x1b74482875304a6 0x8ec12382510bfa 0x21402640ad8ebe 0x1360548075015a)))))) (q (q (q (q (q (w 0x1b74129804704dd 0x11e1288905048e 0x1c6203ac04d165d 0x5a406683b316c6) (w 0x1a644b887591546 0x1d6c3a987550392 0x1d44026800500ea 0xfb41aa40058026)) (q (w 0xab413f83b90072 0xe5c13a82710e02 0xe60e486990e6e 0x209c01c8153006d) (w 0x148c1c680050392 0x1d643b0875b0ea6 0x122c14a40398b6e 0x54c18b8718809b))) (q (q (w 0x1be454d804d0e6e 0x1d840e48233104e 0xe400287530eb6 0x1d62a0804c8073) (w 0xf63aa803d0ec1 0x2cbc01cc0390eb6 0x54c4b88036810b 0x1d4c3b080750e6e)) (q (w 0x72411988270df2 0x2143af8039000a 0x1ec3b240378eb6 0x9b203ac72f0073) (w 0x2cd421381af03ca 0x1d3c2bc823700d6 0x4c023889504a6 0x1b9c11d85fd0eba)))) (q (q (q (w 0x11e12386dd0466 0x1ae39b810f0d45 0x1d4c02389710075 0xee2e380370ebe) (w 0x53c38c83b30059 0x2354213402d82b2 0x6e43a782370026 0x3ec3974047835e)) (q (w 0x25c203dc24502b2 0x1cdc0a7807580ea 0x1410885030916 0x1bdc01f8946810b) (w 0x374285803f855e 0xec0e48827010a 0x1c62042c0370b8e 0x1cbc3b2807b01ce))) (q (q (w 0x684013808680f7 0x142c01f80278026 0x724016882700f6 0xec00280850eaa) (w 0x7aa002c0370b8e 0x94c2c7831d00e2 0x16002875a805b 0xde0ca8a8104f1)) (q (w 0x1d5c01dc43f0e5d 0x231c01284710546 0x8cc37387650ea6 0x1d6459782470dba) (w 0xfe00280258b6e 0x1d4c3ae889513a9 0x25c412386dd00e3 0x484063872e80f7))))) (q (q (q (q (w 0x1d7c3ac810f0e6e 0x1d4c3b0875d0eca 0x8ec2fe81c90d32 0x1ee03d82330df2) (w 0x15c07b844f0179 0x2ca41da84c70e32 0x1d5427c8127075e 0x1d843ae87650ebe)) (q (w 0x8d43a740858026 0x1ee03d80848153 0x2cba01fc005007e 0xb442db80a38146) (w 0x2c60a480ad8e6e 0xdc05cc2a70e9d 0x1d7412d873701d6 0x2c459785b70eb2))) (q (q (w 0x17f416686990ea6 0x1d8411986f90476 0x1cdc16880a2806f 0xdc0ab80ac8147) (w 0x24a40aa40378ea6 0x43c14a875908f2 0xa22058c1490e6e 0x1d543b0871915ba)) (q (w 0x5cc23c80cc818f 0x2c406380eb026a 0x15f2058ca9b0ebe 0x94c1418945043a) (w 0x241412386dd112a 0x11e44b8875f04a2 0x43c16882950eb2 0x2a6c05881570e6e)))) (q (q (q (w 0x1d4c3b0875d0ebe 0x8ec2fe81c90d32 0xde01b82330df2 0xfa058c44d02a9) (w 0x129201fc005006e 0x266426389910186 0x2cba04fc3cd013e 0x27c0ab8737015e)) (q (w 0xfc00285b70eb2 0x27e3b2875d0ea6 0x12c402b89f50ead 0x86441283af07b2) (w 0xf6c3a78a8104f2 0x19fc3aa875d0322 0xb459740af8392 0x2bc0ae872f0546))) (q (q (w 0x91c32686e70dba 0x1d9404f823b0466 0xfc00287530eba 0x27e0c9813c805b) (w 0x1d4c04f815700d5 0x17f43af81c90d32 0x1c411986f90476 0x51a035c2470dba)) (q (w 0x1cdc23180bd011a 0x1d544b88759021e 0x1be436e807100d6 0x8cc12386990bfa) (w 0x1d743af81c90476 0xb4035c0130ea6 0x16c03f000a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1008926175512887328),(1,63228026216470),(2,123157785010208),(4,85768417181728),(6,6125753214118556424574990798938135),(7,517972787932028935),(9,183),(10,7261360160768925175141195976376392),(11,69819930712782909922041911),(12,544998782669348889),(13,106393515609144219029741600),(14,127008760782983),(15,69823804979453883109982376),(16,70730646931578211273465906),(18,74962256311734760786837559),(19,1121528814071767155),(20,12550668433),(21,8634058128870299459663),(22,1117019163907776544),(27,9187559539076863836215),(28,136347159814169),(29,15101255704),(30,131955220553760),(31,1080990366888812576),(32,66528238559257),(33,4169446089253156413457),(34,132505111232683),(35,72846266971810613948801067),(36,103371644061227081167429654),(38,1711427238538731549),(39,129205167022126),(40,132506252452040),(41,123709890822259),(42,1040455770481967273),(43,15101305032),(44,10537345070),(45,1761313),(47,1080987070502649888),(48,85772108693537),(49,8597218666330316988586),(51,75263233144817881511747599),(52,15033819194),(53,74962293200719308578570295),(54,53199193144077861693833238),(55,702611573675876394),(57,8486322022506594091054),(58,136354139930679),(60,113809051148334),(61,74962256307231161159467063),(62,851246857744949355),(63,1121524965579276397),(64,12618009843415447429145),(65,8892384609550498128029),(66,9150666053128803852494),(67,75264524655623515695136942),(68,1532018),(71,15033819169),(72,1540129),(74,12322906976431257542670),(75,74962293209726507833549008),(76,117659959230487),(78,108203325485551235583762470),(79,8892384612299746959520),(81,1058465769668960311),(82,343),(84,11879456814),(85,11611144337),(86,129203085729847),(87,8892366595151182954551),(88,1121520016971915424),(90,132506252443801),(91,8486434621845811880075),(92,10738704430),(93,96768433111086),(95,1040449725315375251),(96,950359589014364275),(98,93695994037013331371630617),(100,4243233054552609906714),(101,11437373171306787553299),(102,104580717454789898616406075),(104,8523413693231168536710),(105,702628070041542716),(106,8634112154473641828406),(107,846826250805469822252441559131),(108,123709756661913),(109,91279802820949878684180527),(110,9187564044875917287539),(111,66526963785808),(113,193520556310557),(114,1193230080741448620356065272052773300587347978),(116,5050924178592509706113763530375310),(117,136904298438801),(119,63779258589276),(120,1612416773058781282),(121,1008909681094230160),(122,1053962173397303378),(123,15101255825),(124,1657456619972001840),(126,1121528813467205789),(127,111834272426527470155358258),(128,1859771),(129,9150666051479267237934),(131,69823509831548701609443443),(132,1085495068646301872),(134,1396207697397170198),(135,114860719424477891580616733),(138,123160135155913),(140,15100813336),(142,109411956121223640170160143),(144,123708950945945),(147,131948576833616),(148,8892366574258851537069),(149,13577884630813323829295),(152,9187518998432672448654),(153,123709488226461),(154,136904298954897),(155,132506252435609),(156,123155504037921),(157,463901001343385614),(159,1058472921126330575),(160,1121528813467689120),(162,74962293200719308578742414),(163,1085491220020125853),(164,136904298848413),(165,117657945710647),(168,1360113478899384334),(173,123709756219537),(176,123709823770777),(177,222104838832168),(179,11812413585),(184,486447589735653418),(185,136904298946705),(186,13208413748962376736809),(189,747748125482682656079890096145),(190,517972784979550255),(192,12765664862997775097882),(193,544998784414605372),(194,134704402956403),(195,4243161012352003268634),(197,136354474885152),(198,544998783407841367),(199,1585333595798110240),(200,132506251952273),(202,131951059410991),(204,109411956121219791879364655),(206,1711431637256331309),(208,15705333875),(209,1013431426891251745),(213,517290349550164463064450039035320150122540),(214,127005338452137),(216,819754100241612915),(218,8043428996612623147089),(219,109412029908202684592807978),(221,32340684347767820887670790),(222,63779258458189),(223,503637012845616319352831089184251855388682),(224,62129588371516),(226,13356523701925722153039),(227,127005002899502),(228,428),(229,131955220553809),(230,11275600029),(231,517976086736068650),(235,126457662332999),(244,206716307144808),(248,981848498025357409),(252,136343267500057),(253,1657386792527724592),(255,933994),(256,1396146674501828646),(257,1396146124410372118),(261,1585320401323032608),(263,193520556802128),(264,6510313504),(267,932341341542989959),(269,1040455773166362759),(271,1657386792259289136),(272,50583642456090),(273,8121114680),(274,128657490829387),(281,413),(285,432),(286,132503232192657),(289,1711431637659377756),(291,420),(296,416),(299,66526963794000),(300,424),(301,114860719424482289627127837),(302,486438792501616669),(305,6510215200),(306,481935193277063182),(307,517972787932479526),(309,136904701190259),(310,517973337956999210),(311,481918149437308975),(312,12765583798203610259485),(313,114856217986605281734123580),(315,6510305312),(316,463901001410535438),(318,114906549280816),(322,12987489725869653237792),(324,508965587066945553),(325,1693419988130259017),(326,916150591327488634579128811570),(328,517964540790104090),(329,123155772473377),(330,1711427238203187229),(331,851280397144834163),(332,8855477611153751400601),(336,11437526291494759424041),(338,1103481976277581939),(343,136904768397426),(344,1414163272303001642),(345,58830449360938),(347,188022327394326),(356,63779258589244),(361,1558295504352788506),(362,104580717454789895864901658),(367,53331682918429),(369,13577925168710481223788),(370,136904768389235),(381,481935193209544730),(383,481917599077490714),(398,11437499272096421175334),(404,8486470663288824971398),(405,1121528813870391469),(408,12766200854575686836250),(437,8634058125027579117706),(441,96218878574749),(444,113813212414094),(501,16174686254),(517,16174546990),(537,9150638968851158327395),(565,1040445325121503367),(568,111829918476942290041921591),(596,544998782937825309),(602,8486322025807008301102),(604,1085494515534741673),(606,113809252540462),(616,1080987069696835665),(621,8634112177563386011744),(641,15034171485),(646,1085496168560730313),(656,9150666051479267508390),(754,213856219643910),(757,218254266155014),(760,222657614946376),(766,3547451),(772,74962256293718159898493070),(783,218256548134952),(791,17531121683048928624328710),(798,3547439),(806,3547447),(831,3514703),(838,3514711),(841,3416411),(844,3514715),(854,11142315338119512449038),(859,3481959),(860,1540350927046369350),(861,12550791341),(862,198465338834984),(866,3481963),(872,123159933321309),(878,3449203),(891,16174710961),(897,1121528813467697312),(911,7464540824947335925644485429248047),(1003,1040455773166624934),(1010,12617900201),(1022,9150666051479267770566),(1030,114363101986887),(1033,1711431637323751453),(1043,3514721),(1045,3449143),(1050,102814874558598),(1059,1121520016233332893),(1061,3449175),(1073,123709823770769),(1098,128650578813027),(1101,932347939015483531),(1112,1085496168627437740),(1122,1918659564040838266886),(1123,16643956851),(1126,1666398390298755122),(1131,93469629595694),(1138,13208332681418425950255),(1145,1711429987989159996),(1147,12322934001327489499150),(1148,83568722632727),(1150,103915594293390),(1154,3416427),(1156,132506856513705),(1186,1630365194696540234),(1198,11342708881),(1203,12550643865),(1208,1794162),(1210,113813010128967),(1215,15101034649),(1229,1824007880823758854),(1244,108203104088588605979025455),(1248,14020070494803673833564),(1253,1080959579356135568),(1254,132503701921952),(1260,132503768924305),(1266,15975961310911032246286),(1273,132502963200081),(1276,1080963428250927248),(1277,16712007797),(1280,8560329705972183711912),(1282,16711868620),(1294,12684951709),(1295,12550799533),(1297,12617752721),(1299,1044962122311327951),(1304,1666395090622799925),(1308,1085496168627699915),(1329,79170139185167),(1334,12685107368),(1344,113259361722383),(1357,16108044397),(1364,16174522513),(1369,56826413423925238221193362),(1370,132506856521777),(1371,990887036314665108),(1375,1013429776415981724),(1378,56826413423925238221193367),(1380,12550840480),(1382,6899879516919020281999),(1383,121510666248348),(1402,16174776366),(1407,13355929156955920621615),(1413,9150666051479267893455),(1417,11745435808),(1427,10805313552),(1428,88518270001231),(1429,15101141145),(1430,1085491219280551951),(1431,1925234),(1434,1121528814071316649),(1457,10738704529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1c0c0a08abf00ad 0x2b43a9407181fa 0xac2046c07102ae 0x17f43af8253008e) (w 0x1d4c39b82d10476 0x1cdc087875912e2 0x55c34c85fd0df2 0x1c40e4823b0466)) (q (w 0x11e04687530ebe 0xb6002803f005a 0x1d4c2db80170eb1 0x5e59785230eca) (w 0x88c4b8403f805a 0x23606c872f0546 0x8644b8807d05e9 0x644b8407d8512))) (q (q (w 0x3dc0ad87570e5e 0x2343aa807d0e32 0x1f63af87650ec2 0x1cdc09081330295) (w 0x6b40e6408d821e 0x5c43a78737035e 0x1d5454d8199021e 0x1d4c03e8759011a)) (q (w 0x1a643af87650ec2 0x1be411d85fd0392 0x1f612889050466 0x1cbc02088c712e1) (w 0x2b63b2807d02ba 0x1cdc056810f0eb1 0x17f437c807d02ae 0x72411d82330d32)))) (q (q (q (w 0x143a9803f0ebe 0x6243a7403f805a 0x1de03b874e817b 0x1d3a061c2090e9d) (w 0x226c3a740c7840e 0x36647e874e819f 0x2802073c1f31395 0x2b343a740fb83e6)) (q (w 0x42e3f2874e81fb 0x1d3a09ec6bb0e9d 0x7cc4fc4141842e 0x5561b9874e829f) (w 0x1d3a043c1f3010d 0x18c3a741598436 0x56e25c874e80c7 0x1d3a0b2c46b0e9d))) (q (q (w 0x7cc00f405580aa 0x2de05b874e803f 0x1d3a0b4c6090e9d 0x1a43a741298252) (w 0x1fe0f9807e80d3 0x1d3a036c06d0e9d 0x2c4c3a7408f811e 0x5de02d875682df)) (q (w 0x5420bfc8c708e1 0x2cba045c0930116 0x1d6412386dd02fe 0x1d4c00281770b6e) (w 0x89c1df821e82a3 0x1874154814d09fa 0x3844cd85eb0c9e 0x1640bc831d0406))))) (q (q (q (q (w 0x44c08885930e5e 0xfbc0c384710102 0x2cbc096817704a6 0x1d842db87590146) (w 0x1b2c2d1875d0ea6 0x212c11d864d0466 0x143ad82470dba 0x22c107405982a2)) (q (w 0x3842f2861b029a 0x61c06282030226 0x18f4119869f04a6 0x50c20581790196) (w 0x1d6411d864d0eba 0x16dc051812d0a06 0x5dc02c875b0ea6 0x23a02ccb2f000a))) (q (q (w 0x1d7c3ae814301b6 0x164002823b0c7a 0x23c00240598ea6 0x44436e81be8103) (w 0x88412380030226 0x16dc3ac850307de 0x148c26c800502ee 0xe02c8b2f0ea6)) (q (w 0x45c10c802f0d59 0x187c1f9860f05f2 0x231c0be819d119a 0x18f411986f908b6) (w 0x1d9412386dd0476 0x1d62017c26f058e 0xa84097802f02fe 0x50c12980c904de)))) (q (q (q (w 0x1b7411d864d0ebe 0xbe0bb8765048e 0x22e17f812f04dd 0x1d4c001802f12e1) (w 0xada047c0050102 0xd1412b80cd12ea 0x11fc04582c7001a 0x50c39b806f04e2)) (q (w 0x8ec31e875f0372 0x94434982471096 0x363ac81770eb6 0x1be0d582cf11e5) (w 0x276438c809302f5 0x1bc3b08909143a 0x1d64006850301be 0x50c3b2802f011e))) (q (q (w 0x1d6c3a9805909b2 0x8cc37c86cb0ebe 0x944482823b0c7a 0x3600280030102) (w 0x1cdc0438b630255 0x1fc57f804d0992 0x1d7c3ad81430026 0x8cc37c86cb0ea6)) (q (w 0xc0408251120a 0x1d4402c800d000a 0xbbc05d40038026 0x80c0d7816d05c6) (w 0x1b2c129826f0562 0x8ec2fe864d0466 0xb44164858d12e2 0x1d5c39b815d11f2)))))) (q (q (q (q (q (w 0x2a6c21e81490162 0x1d4c00180ad0ec2 0xe2002c5b70ebe 0x4dc397897101ba) (w 0x1600185b7000a 0x524051400d805a 0x1d6409f875702fe 0x2cbc12386dd0ea6)) (q (w 0xbe006802d0006 0x8cc24286f90529 0xfc54d81490e6e 0xbc3a9800d0eb2) (w 0x17f408740398006 0x8ec39b86f90d32 0xe404182330392 0x343a9875f0eb2))) (q (q (w 0x1cda006c003005e 0x1d6412d817f0292 0x17f436e85b703fe 0x8ec12386f90d32) (w 0xc3a982330392 0xbe291800d02ee 0xc04f803700f5 0x1cdc0a48764806f)) (q (w 0x143ac810f011a 0x50c3a9875f006e 0x72434c82330df2 0xc017823b0bfa) (w 0x50c0574005801a 0x5c001802d004a 0x10f406b400d800a 0x4c22885b70eb2)))) (q (q (q (w 0xc59781c90d1a 0x1ac03d400d801a 0x1f200bc003001a 0x96001803f0286) (w 0xb61da80650129 0x9600b800d0049 0x9428680570169 0xbe00b800d0006)) (q (w 0x51c39b403780ea 0x1443ac810f0296 0x8cc37c875f0eca 0x8ec2fe81c90d32) (w 0x14343a9802f006e 0x5c001800d004a 0x1b421e8098802f 0x25c412982890432))) (q (q (w 0x4c0b987190086 0x1c6402180b8804b 0x89412e873701d6 0x1d7c22880250eb2) (w 0x27ea012ca9b0ec2 0x1d8409382c909ee 0x55c594873705a2 0x1d7c3aa8761004a)) (q (w 0xc00680050ea6 0xabc0b54005802e 0x2424013850b0656 0xc0068005008e) (w 0xe0098751002e 0x4c2002c6bd0a11 0xeaa006ca0505fa 0xea200bc7fd078e))))) (q (q (q (q (w 0xaac00140259472 0xbe2dd8002804f 0x1d7c3b081cf0eb9 0xe61308002806f) (w 0xa01fc2d90005 0x13c00140438b72 0x1360928002808f 0xa027c1230005)) (q (w 0x47c0014051857e 0x166161800280af 0xa035c2dd0005 0xb14001406d8236) (w 0x1d6044800280df 0xa03dc2bd0005 0xb04001407d85b6 0x20e15d80028103))) (q (q (w 0xa044c0cf0005 0x287c001408b939a 0x23e5368002811b 0xa049c0270c5d) (w 0x2acc0014095958a 0x28e07e8002813f 0xa056c13d0005 0x40400140af92ce)) (q (w 0x2e641a80028163 0xa014c0290005 0x2b2400140b7816e 0x32601380e4818b) (w 0x1a2001c1290005 0x10cc3de4027804e 0x8e011836a80d3 0x1d543ae81b70eb1)))) (q (q (q (w 0x54c14240cb8ebe 0x33e46381f0819b 0xe00180631161 0x2cd4031c08f15e9) (w 0x10c3af40d787d6 0x9407883aa81b7 0x6bc01b40258996 0x26415b40dd8086)) (q (w 0x30c02240df8eae 0x10c06e83cd028a 0xa5c1784045804e 0x96436280ca81cb) (w 0xbc02181af008a 0x1d7404e875e808b 0x1adc05d816d0ec2 0x28c00540bb84b2))) (q (q (w 0x2dc03980bb01d7 0x8e01181408177 0x21405b80bb00f2 0x9c02180450eca) (w 0xfac00140bb805e 0x10c02280bb0007 0x1d6454d8170808b 0x1d205dc75f0eaa)) (q (w 0x3c602c8045808a 0x8e05b802300e5 0xa2c0c684810029 0x225427c89c1037a) (w 0x1d7c46387610eb2 0x1b9c37c86b70eba 0x1d941c6823304b2 0xbc07880430006))))))) (q (q (q (q (q (q (w 0x10c0428026802b 0xebc1324073802a 0x324018802b012e 0xfb41fa853f03ba) (w 0x2254169852906ee 0x1d6411280cb0662 0x1cc3ae875f0eaa 0x72412c86990d8a)) (q (w 0x9c01780150086 0x5603a8045020a 0x540d780d7006d 0x12d403c80ea8063) (w 0x1d52022c0b70046 0x114015c75d0056 0x42a022c43d02de 0x121425a81c1058e))) (q (q (w 0x12f43b087370146 0xc011875f0eb2 0x712011c04502ae 0x1d743aa8759112a) (w 0x9643628023008b 0x10c01780310006 0xe03a8027002a 0x1d6439b81810ead)) (q (w 0x4140138149087a 0x5400181c90d32 0x9643628045005e 0x10c06b802f0086) (w 0x3fa001c075002a 0x1340054015887a 0x4c0014023809e 0x5a406382f08007)))) (q (q (q (w 0x30c17840318342 0xc021807b0062 0xbc05d403180ea 0x2c402a808e808b) (w 0xc6001803100de 0x6d43d340738102 0x1e6131821104ee 0x5c18280a501bd)) (q (w 0x2a403c875b12fe 0xbc00580e500ee 0x2c2c08180310106 0x5e00180430342) (w 0xe403cc0ad02d5 0xc0e380170103 0x1b4200bc03100e6 0x1d6c268820b019a))) (q (q (w 0x1d440fc8200810b 0x2a417980850232 0x724413824901ca 0x5c040823b0c9a) (w 0x5b40188083005e 0x71c02181a10a42 0x20c04880730006 0x18a00bc0750062)) (q (w 0x11c00b80031212 0x5c0ad80628063 0xa4200bc0310006 0x1cdc018c759090a) (w 0x16602c801680c7 0x2a039c1650015 0xc027804d0206 0x13602181a1002e))))) (q (q (q (q (w 0x18c036805700e5 0x4140018b0b0eae 0x10c0d08059002e 0x2e439b404f809a) (w 0xb543ab82fb02b2 0x1a643af87590eaa 0x684026804f0392 0x5c08280030086)) (q (w 0x1340288af4809b 0x5e0098075002e 0x1ae2026c07b05e1 0xc1401781c90d1a) (w 0x11c0d080c709ea 0x30c00b800d0eae 0x6bc0228003009a 0xc43ab400d808e))) (q (q (w 0x41c14c80ec8063 0x36403b800a808b 0x2c402a809f02d6 0x3a2023c003001a) (w 0xfc054806f054a 0x22403b88d7018a 0xc00b80470016 0x15403c400b801a)) (q (w 0x3400180430342 0xe401f806e808f 0x2e006800b008e 0x5c21e802f00be) (w 0x5ac03e806e8073 0xc02181a100aa 0xd40494047801a 0x29c07080bb05aa)))) (q (q (q (w 0x11c12481b10406 0x3440b6816b03aa 0xe434c864d0eae 0x1543a881c90476) (w 0x3400180430342 0x43201ac00b005e 0x10f422880d10132 0xfc037824900be)) (q (w 0x2c43a8823b0c9a 0x5c017800b006a 0x2e4005c00d0006 0xe605f8044806b) (w 0xd401c80310e6d 0xc02181a10046 0xcc2018c00b020a 0x1a643ac8737090a))) (q (q (w 0x2e402181050392 0x2e00580310046 0x2f446b80b10039 0x8e0a18154803b) (w 0x2ac047897f00c1 0x5ac01180270286 0x2c02181a100aa 0x314001800d003a)) (q (w 0x3400e800b0286 0x35a001c0750006 0x4c00b80030086 0x2e24287588007) (w 0x1e92006c2730ebd 0x1e9a00bc18301a6 0x1cdc3b280170952 0xbc00bc2c700d6)))))) (q (q (q (q (q (w 0x1d7c36889c0803b 0x288c3b282f302be 0x740378249051a 0x91c36e82330df2) (w 0x9dc38f401d805e 0x5dc3ab813309b6 0x8cc36585790042 0x8e00182470dba)) (q (w 0x6c020803b09b5 0x35403481770eae 0x231c2bc80210046 0x5c0378249051a) (w 0x209c06e802f003a 0x10c12386dd0392 0x1c194802a8037 0x1bc04f80950182))) (q (q (w 0x10c00d802f002e 0x57c006400781ba 0x1ac163816b12ba 0xbc2006c76100fa) (w 0x8e40464017847e 0x1be4006801702d6 0x3601780430466 0x1cdc3af800b0381)) (q (w 0x2e3b0806b058e 0x5e17881a905c9 0x105c28e81850b5d 0x39c55b8157022a) (w 0x90c2c682e28037 0x25fc3af86d10a82 0x1b7400a80f2803b 0x743b04015848e)))) (q (q (q (w 0x5c0b5801b002a 0x1bc04f82490166 0x1be4017800d0016 0x1c02182330d96) (w 0x802003c00301ba 0x2312005c24d053a 0xacc00785450066 0x62a006c13b04da)) (q (w 0x864084856d075e 0x4418882790eaa 0x13dc12a800d0376 0x5d447285790016) (w 0x1d7c44a81791372 0x1adc3ae88c70eca 0x91c36e882b04b2 0x1c02187510006))) (q (q (w 0x67c0d980048017 0x2002c2790276 0x941d78b2d005e 0x1d7c00182590d6e) (w 0x2812000c05d0eba 0x14a429f856f07ae 0x75c11e83950eae 0x140008a810eaa)) (q (w 0x239427b832d1462 0x1d743af88951372 0x91c35b86c50dba 0x155c001804304b2) (w 0x1d44003800b0b46 0x1bdc04588b08017 0x10c3af89b909ee 0x1d443ae82590d6e))))) (q (q (q (q (w 0x1c001800b0286 0x99c4068066800f 0xbc410c817904f2 0x53c04d80a1007e) (w 0x1d9401f80c505e2 0x1d843af8179013a 0x1d4412c86b70eba 0x2e00380030086)) (q (w 0x914006c03f05e1 0x1c13c80011502 0x2c02180030eba 0x410c800c8003) (w 0x312000c751000e 0x600080070286 0x1d6a003c0ab02d5 0x9540dd400b81ee))) (q (q (w 0x163c0ba8579001b 0x1b74518813b000a 0x5e4133832d048e 0x1612c86b71372) (w 0x26e427b8ab504f1 0xda2007c2590d6e 0xeb41bc804b005e 0x99c182800f00ba)) (q (w 0x80a007c1790ebe 0x1d5c04c8313001a 0x82a006c17904ce 0x59c006800b0be2) (w 0x9e44f282190ab2 0x20ac0e488270476 0x58c0bc8267065a 0x225451880370366)))) (q (q (q (w 0x1d8427e82470dba 0x96435b875f1372 0x36001875d0086 0x1740fb827d074d) (w 0xdc4a28345001a 0x1b14000800f0ec2 0x99c182889504b2 0x1d740bc80430ebe)) (q (w 0x2aa400440018006 0x1453183910016 0x5e413383110aae 0x47400640058006) (w 0x75c3ab80050ec2 0x96436280010eaa 0x10c3af8267112a 0x1d44001875d02f2))) (q (q (w 0x160e5818e8003 0x14a004c15f0051 0x1d6a006c0b51656 0x2c38c400f8012) (w 0x1d64112802d11ee 0xa22005c75f0006 0x463b08719032a 0x72433f802f0015)) (q (w 0x4d2005c7550ec2 0x17c1f780f508f2 0x1d7c3aa80110eb2 0x2c3ab802f0006) (w 0x1d94002800e8017 0x72441380110016 0x1d54021875f0006 0x3ec27b81e8800b)))))))) (q (q (q (q (w 0x21c46387651212 0x1b9c0d08001000a 0x1602180030466 0x2a0401e8b270051) (w 0xc3aa800500ca 0x204c4f982de8017 0x642007c2330df2 0x1cdc007875b164e)) (q (w 0x21c46382451552 0x1454080650016 0xc02181a10eaa 0x69c00f40058002) (w 0x582005c7d7144e 0xb1c171400f80a6 0x33c0f888f30b1a 0x3e200ac75b0a06))) (q (q (w 0x14c27b8863032a 0x684135844d01f6 0x52c23c8160802f 0x5c463876501de) (w 0x1d8454d802f002a 0x400281a10016 0x1d7c11986f90d96 0x1cda00ac0030086)) (q (w 0x3a00bc0e3015e 0x1cbc00b875b0a1a 0x5404387650032 0x2c11987570d3e) (w 0xc00280430342 0x600987510002 0x160a180070525 0x1e0b9845100c1)))) (q (q (q (w 0x314149895d0009 0x2bc09c40058286 0x160a1800516c6 0x18455f80530269) (w 0x50c0028451000e 0x1fc02440078002 0xebc0fd80430292 0x2d8c423802f032a)) (q (w 0x8cc34686cb000e 0x11443b080990392 0x16c009814300e2 0x1e0018001000a) (w 0x2e3aa801101b5 0x4840d18acf00a5 0x1cbc004800b02c2 0x4c3a881770032))) (q (q (w 0x1d940018001000a 0x340024003800e 0x1cba001c0030002 0x1c3b280030032) (w 0x40bb80130ea2 0xea 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h55 h59 h79 h92 h95 h96 h108 h123 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1153 u55 55),Z2103,Z3342⟩,⟨(R Z351 u79 79),Z1343,(R u62 Z2335 62),Z3697⟩,⟨(R u108 Z595 108),(R u98 Z1739 98),Z2656,Z3877⟩,⟨Z951,(R u98 Z1942 98),(R u125 Z2945 125),Z4059⟩⟩,⟨⟨(R u65 Z129 65),Z1189,Z2183,Z3489⟩,⟨Z399,Z1403,(R Z2378 u126 126),Z3759⟩,⟨Z653,Z1790,(R Z2699 u114 114),Z3909⟩,⟨(R u18 Z985 18),Z1991,(R (R Z3016 u114 114) u126 126),Z4124⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1226 96),(R u108 Z2257 108),Z3547⟩,⟨(R u65 Z452 65),(R u125 Z1491 125),(R u108 Z2474 108),Z3803⟩,⟨Z723,(R u108 (R u98 Z1840 98) 108),(R u62 Z2755 62),Z3951⟩,⟨Z1051,Z2039,(R u62 Z3194 62),Z4159⟩⟩,⟨⟨Z306,Z1267,Z2285,Z3620⟩,⟨Z532,(R u96 Z1538 96),(R (R Z2615 u55 55) u59 59),Z3840⟩,⟨(R Z825 u79 79),Z1892,(R Z2884 u55 55),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u82 Z1103 82),Z2061,(R u63 Z3270 63),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1158,(R Z2115 u97 97),Z3399⟩,⟨Z357,(R Z1363 u59 59),(R u62 Z2343 62),Z3719⟩,⟨Z625,Z1752,(R Z2673 u50 50),Z3881⟩,⟨Z962,(R u98 Z1950 98),(R u125 Z2957 125),Z4063⟩⟩,⟨⟨Z159,(R Z1203 u32 32),(R (R Z2195 u44 44) u59 59),Z3512⟩,⟨(R u1 Z417 1),(R Z1420 u32 32),(R u63 Z2388 63),Z3763⟩,⟨(R Z667 u79 79),(R Z1795 u97 97),(R (R Z2721 u55 55) u61 61),Z3915⟩,⟨(R u82 Z1009 82),(R (R Z2008 u111 111) u119 119),(R (R Z3094 u44 44) u59 59),Z4130⟩⟩,⟨⟨(R u65 Z237 65),Z1235,(R u108 Z2262 108),Z3575⟩,⟨Z471,Z1506,Z2488,Z3823⟩,⟨Z792,Z1860,(R u62 Z2768 62),Z3957⟩,⟨Z1063,Z2043,(R u62 (R Z3198 u61 61) 62),Z4165⟩⟩,⟨⟨Z319,(R Z1285 u81 81),(R Z2300 u61 61),Z3637⟩,⟨Z554,(R u63 Z1568 63),Z2624,Z3859⟩,⟨(R u82 Z910 82),(R Z1903 u97 97),(R (R Z2907 u119 119) u128 128),Z4032⟩,⟨(R u82 Z1113 82),Z2065,Z3319,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1177 u95 95) u119 119),(R u34 Z2134 34),Z3446⟩,⟨Z369,Z1381,Z2356,Z3733⟩,⟨Z637,Z1765,Z2681,Z3885⟩,⟨(R Z967 u81 81),Z1965,(R u62 Z2971 62),Z4109⟩⟩,⟨⟨(R u1 Z206 1),(R u96 Z1213 96),(R u108 Z2205 108),Z3525⟩,⟨(R u1 Z424 1),(R Z1469 u61 61),(R u63 Z2399 63),Z3784⟩,⟨Z676,(R Z1824 u44 44),(R u125 Z2731 125),Z3924⟩,⟨Z1025,Z2019,(R u127 (R u125 Z3161 125) 127),Z4137⟩⟩,⟨⟨Z247,Z1247,(R u108 Z2268 108),Z3589⟩,⟨Z497,(R u62 Z1510 62),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3829⟩,⟨Z816,Z1872,Z2795,(R (R Z3964 u15 15) u79 79)⟩,⟨(R Z1072 u81 81),Z2047,(R u63 Z3235 63),(R Z1072 u81 81)⟩⟩,⟨⟨Z330,(R u18 Z1303 18),(R u125 Z2312 125),Z3654⟩,⟨Z565,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R Z2644 u123 123),Z3863⟩,⟨Z924,(R u34 Z1910 34),Z2912,Z4044⟩,⟨(R u82 Z1120 82),Z2077,Z3327,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1182,(R u108 (R u98 Z2157 98) 108),Z3458⟩,⟨Z381,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2364,Z3739⟩,⟨(R Z644 u15 15),Z1778,Z2692,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u18 Z972 18),(R Z1982 u55 55),Z2994,Z4115⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1222 96),(R u108 Z2253 108),Z3540⟩,⟨(R u65 Z446 65),Z1478,Z2459,Z3791⟩,⟨Z699,(R u98 Z1829 98),(R u125 Z2743 125),Z3944⟩,⟨Z1038,Z2028,(R u127 (R u125 Z3165 125) 127),Z4154⟩⟩,⟨⟨(R Z294 u66 66),(R Z1259 u17 17),(R u108 Z2275 108),Z3596⟩,⟨Z520,(R u96 Z1527 96),Z2594,Z3833⟩,⟨(R u96 Z820 96),Z1881,Z2878,(R (R Z3971 u15 15) u79 79)⟩,⟨(R u18 Z1081 18),Z2054,(R u63 (R u62 Z3265 62) 63),(R u18 Z1081 18)⟩⟩,⟨⟨Z345,(R u82 Z1323 82),Z2329,Z3680⟩,⟨(R Z587 u44 44),(R (R u96 (R Z1658 u92 92) 96) u128 128),Z2652,Z3873⟩,⟨Z935,(R u98 Z1932 98),(R (R Z2934 u59 59) u61 61),Z4053⟩,⟨Z1140,(R Z2088 u33 33),Z3335,Z1140⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1154 u55 55),Z2106,Z3384⟩,⟨(R Z352 u79 79),Z1346,(R u62 Z2337 62),Z3703⟩,⟨(R u108 Z598 108),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2664,Z3878⟩,⟨Z952,(R u98 Z1943 98),Z2947,Z4060⟩⟩,⟨⟨(R u65 Z130 65),Z1192,(R (R Z2191 u44 44) u59 59),Z3491⟩,⟨Z401,Z1404,(R Z2379 u126 126),Z3760⟩,⟨Z663,Z1791,Z2700,Z3912⟩,⟨Z995,Z1997,Z3071,Z4127⟩⟩,⟨⟨(R u65 Z231 65),Z1227,(R u108 Z2258 108),Z3553⟩,⟨Z455,(R u125 Z1493 125),Z2476,Z3805⟩,⟨Z777,(R u98 Z1841 98),(R u62 Z2761 62),Z3952⟩,⟨Z1052,Z2040,(R u62 Z3195 62),Z4160⟩⟩,⟨⟨Z307,Z1273,Z2294,Z3632⟩,⟨Z541,(R u96 Z1540 96),(R (R Z2616 u55 55) u59 59),Z3841⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1893,Z2898,(R (R Z3978 u15 15) u79 79)⟩,⟨(R u82 Z1107 82),Z2062,(R u63 Z3272 63),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1161,Z2117,Z3437⟩,⟨Z362,(R Z1364 u59 59),(R u62 Z2345 62),Z3721⟩,⟨Z626,Z1754,Z2678,Z3882⟩,⟨Z963,Z1955,(R Z2962 u123 123),Z4104⟩⟩,⟨⟨Z173,(R Z1208 u32 32),(R Z2196 u59 59),Z3517⟩,⟨(R u1 Z420 1),Z1447,(R u63 Z2390 63),Z3764⟩,⟨(R Z668 u79 79),(R Z1796 u97 97),(R (R Z2722 u55 55) u61 61),Z3916⟩,⟨(R u82 Z1012 82),(R (R Z2009 u111 111) u119 119),(R (R Z3096 u44 44) u59 59),Z4131⟩⟩,⟨⟨(R u65 Z238 65),Z1236,(R u108 Z2265 108),Z3578⟩,⟨Z472,(R u62 Z1507 62),Z2499,Z3826⟩,⟨Z795,Z1866,Z2782,Z3958⟩,⟨Z1064,Z2044,(R u62 (R Z3199 u61 61) 62),Z1064⟩⟩,⟨⟨(R Z322 u15 15),(R Z1286 u81 81),(R Z2302 u61 61),Z3639⟩,⟨Z558,(R u63 Z1571 63),Z2630,Z3860⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1904 u97 97),(R (R Z2909 u119 119) u128 128),Z4034⟩,⟨(R u82 Z1114 82),Z2067,Z3321,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1179 u95 95) u119 119),(R u108 (R u98 Z2145 98) 108),Z3447⟩,⟨Z373,(R (R Z1388 u92 92) u95 95),Z2357,Z3735⟩,⟨Z638,Z1766,Z2682,Z3886⟩,⟨(R Z969 u81 81),Z1969,(R u62 Z2972 62),Z4110⟩⟩,⟨⟨(R u1 Z207 1),Z1215,(R (R Z2222 u111 111) u123 123),Z3536⟩,⟨(R u65 Z440 65),(R Z1470 u61 61),Z2435,Z3786⟩,⟨Z694,(R u98 Z1826 98),(R u125 Z2734 125),Z3930⟩,⟨Z1027,Z2020,(R u127 (R u125 Z3162 125) 127),Z4138⟩⟩,⟨⟨Z249,Z1248,(R u108 Z2269 108),Z3591⟩,⟨(R Z507 u66 66),(R u62 Z1519 62),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3830⟩,⟨(R u96 Z817 96),(R Z1874 u33 33),(R (R Z2801 u114 114) u126 126),(R (R Z3965 u15 15) u79 79)⟩,⟨(R Z1074 u81 81),Z2051,(R u63 Z3236 63),(R Z1074 u81 81)⟩⟩,⟨⟨Z333,(R u18 Z1306 18),(R u125 Z2319 125),Z3661⟩,⟨Z567,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R (R Z2645 u119 119) u123 123),Z3864⟩,⟨Z925,(R u34 Z1911 34),Z2920,Z4045⟩,⟨Z1129,Z2080,Z3328,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1185,(R u108 (R u98 Z2158 98) 108),Z3469⟩,⟨Z387,(R (R Z1393 u95 95) u123 123),Z2368,Z3741⟩,⟨Z650,Z1779,(R Z2695 u114 114),Z3902⟩,⟨(R u18 Z974 18),(R Z1983 u55 55),Z2995,Z4119⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1223 96),(R u108 Z2254 108),Z3542⟩,⟨(R u65 Z447 65),(R u125 Z1480 125),(R Z2460 u44 44),Z3792⟩,⟨Z710,(R u108 (R u98 Z1836 98) 108),(R u125 Z2744 125),Z3945⟩,⟨Z1039,Z2029,(R u127 (R u125 Z3166 125) 127),Z4155⟩⟩,⟨⟨(R Z296 u66 66),Z1262,Z2276,Z3601⟩,⟨Z521,(R u96 Z1528 96),Z2597,Z3835⟩,⟨Z821,Z1882,(R Z2880 u55 55),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u18 Z1082 18),Z2055,(R u63 (R u62 Z3266 62) 63),(R u18 Z1082 18)⟩⟩,⟨⟨(R Z347 u79 79),(R u82 Z1332 82),Z2331,Z3683⟩,⟨(R Z588 u44 44),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2653,Z3874⟩,⟨Z936,(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61),Z4054⟩,⟨Z1141,Z2091,Z3337,Z1141⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1155 u55 55),(R Z2112 u97 97),Z3385⟩,⟨Z353,Z1347,(R u62 Z2339 62),Z3716⟩,⟨Z618,Z1746,Z2665,Z3879⟩,⟨Z960,(R u98 Z1948 98),(R u125 Z2955 125),Z4061⟩⟩,⟨⟨Z146,Z1198,(R (R Z2193 u44 44) u59 59),Z3495⟩,⟨Z402,Z1410,(R Z2380 u126 126),Z3761⟩,⟨Z664,Z1792,Z2706,Z3913⟩,⟨(R u82 Z997 82),(R (R Z2005 u111 111) u119 119),(R (R Z3092 u44 44) u59 59),Z4128⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1228 96),(R u108 Z2259 108),Z3572⟩,⟨Z459,(R Z1494 u95 95),(R u108 Z2479 108),Z3806⟩,⟨Z788,Z1852,(R u62 Z2762 62),Z3955⟩,⟨Z1053,Z2041,(R u62 Z3196 62),Z4162⟩⟩,⟨⟨Z310,Z1274,(R Z2297 u61 61),Z3633⟩,⟨Z546,(R Z1551 u126 126),(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨(R u82 Z906 82),Z1894,Z2904,(R (R Z3979 u15 15) u79 79)⟩,⟨(R u82 Z1108 82),Z2063,Z3317,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1167,(R u34 Z2122 34),Z3439⟩,⟨Z365,(R Z1366 u59 59),(R u62 Z2348 62),Z3722⟩,⟨Z627,Z1763,Z2679,Z3883⟩,⟨(R Z964 u81 81),Z1958,Z2965,Z4105⟩⟩,⟨⟨(R Z191 u66 66),(R u96 Z1210 96),(R u108 Z2198 108),Z3521⟩,⟨(R u1 Z421 1),Z1455,(R u63 Z2394 63),Z3765⟩,⟨Z671,(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),Z3918⟩,⟨(R Z1021 u92 92),(R (R Z2010 u111 111) u119 119),(R u108 Z3111 108),Z4135⟩⟩,⟨⟨(R u65 Z239 65),Z1239,(R u108 Z2266 108),Z3579⟩,⟨Z478,Z1508,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3827⟩,⟨(R (R Z798 u15 15) u32 32),Z1867,Z2783,Z3959⟩,⟨Z1065,Z2045,(R u62 (R Z3200 u61 61) 62),Z1065⟩⟩,⟨⟨(R Z326 u15 15),Z1288,(R u125 Z2308 125),Z3641⟩,⟨(R Z559 u79 79),(R (R Z1574 u15 15) u32 32),(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨Z917,Z1905,(R (R Z2910 u119 119) u128 128),Z4038⟩,⟨(R u82 Z1115 82),Z2070,Z3323,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1180 u95 95) u119 119),(R u98 Z2148 98),Z3452⟩,⟨Z374,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2359,Z3737⟩,⟨(R Z639 u15 15),(R Z1768 u33 33),Z2690,Z3895⟩,⟨Z970,Z1971,(R u62 Z2977 62),Z4112⟩⟩,⟨⟨(R u1 Z211 1),(R u96 Z1216 96),(R u108 Z2250 108),Z3538⟩,⟨(R u65 Z441 65),(R Z1471 u61 61),(R Z2456 u44 44),Z3787⟩,⟨Z695,(R u108 (R u98 Z1827 98) 108),(R u125 Z2735 125),Z3936⟩,⟨Z1032,Z2021,(R u127 (R u125 Z3163 125) 127),Z4139⟩⟩,⟨⟨Z261,Z1251,(R u108 Z2271 108),Z3594⟩,⟨Z512,(R u62 Z1520 62),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3831⟩,⟨Z818,(R Z1875 u33 33),(R (R Z2804 u114 114) u126 126),(R (R Z3969 u15 15) u79 79)⟩,⟨Z1076,Z2052,(R u63 Z3246 63),Z1076⟩⟩,⟨⟨Z336,(R u82 Z1319 82),(R u125 Z2321 125),Z3665⟩,⟨Z568,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨Z926,(R u34 Z1916 34),Z2922,Z4046⟩,⟨Z1130,Z2083,Z3331,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1186,Z2170,Z3471⟩,⟨Z388,Z1398,Z2370,Z3756⟩,⟨Z651,Z1780,(R Z2696 u114 114),Z3906⟩,⟨(R u18 Z981 18),(R Z1984 u55 55),Z3007,Z4120⟩⟩,⟨⟨(R u65 Z225 65),Z1224,(R u108 Z2255 108),Z3543⟩,⟨(R u65 Z449 65),(R u125 Z1482 125),(R Z2461 u44 44),Z3800⟩,⟨Z720,(R u98 Z1837 98),(R Z2749 u119 119),Z3949⟩,⟨Z1043,Z2030,(R (R u125 Z3175 125) u126 126),Z4156⟩⟩,⟨⟨Z300,Z1264,Z2277,Z3609⟩,⟨Z522,(R u96 Z1529 96),Z2598,Z3837⟩,⟨(R u96 Z822 96),Z1887,(R Z2881 u55 55),(R (R Z3975 u15 15) u79 79)⟩,⟨(R u18 Z1083 18),Z2057,(R u63 (R u62 Z3267 62) 63),(R u18 Z1083 18)⟩⟩,⟨⟨(R Z348 u79 79),(R Z1337 u92 92),(R u62 Z2332 62),Z3684⟩,⟨(R Z590 u44 44),(R u98 Z1735 98),Z2654,Z3875⟩,⟨Z948,(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61),Z4055⟩,⟨(R Z1151 u55 55),Z2093,Z3339,(R Z1151 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1156,(R Z2114 u97 97),Z3397⟩,⟨Z356,Z1355,(R u62 Z2341 62),Z3718⟩,⟨Z624,Z1751,Z2666,Z3880⟩,⟨Z961,(R u98 Z1949 98),(R u125 Z2956 125),Z4062⟩⟩,⟨⟨Z158,Z1201,(R (R Z2194 u44 44) u59 59),Z3496⟩,⟨Z406,Z1414,(R u63 Z2385 63),Z3762⟩,⟨(R Z666 u79 79),(R Z1794 u97 97),Z2710,Z3914⟩,⟨(R u82 Z1000 82),(R Z2006 u111 111),(R Z3093 u59 59),Z4129⟩⟩,⟨⟨(R u65 Z233 65),Z1231,(R u108 Z2261 108),Z3574⟩,⟨Z460,Z1500,(R (R Z2485 u111 111) u128 128),Z3809⟩,⟨Z790,Z1854,(R u62 Z2767 62),Z3956⟩,⟨Z1057,Z2042,(R u62 Z3197 62),Z4163⟩⟩,⟨⟨Z316,Z1277,(R Z2299 u61 61),Z3635⟩,⟨Z548,(R u63 Z1566 63),(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨(R u82 Z907 82),(R Z1901 u97 97),(R (R Z2906 u119 119) u128 128),Z4025⟩,⟨(R u82 Z1109 82),Z2064,Z3318,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1176 u95 95),(R u34 Z2126 34),Z3445⟩,⟨Z366,(R Z1367 u59 59),(R u62 Z2349 62),Z3724⟩,⟨Z628,Z1764,Z2680,Z3884⟩,⟨(R Z966 u81 81),Z1962,(R u62 Z2966 62),Z4108⟩⟩,⟨⟨(R u1 Z205 1),Z1212,(R u108 Z2200 108),Z3524⟩,⟨(R u1 Z423 1),Z1461,(R u63 Z2396 63),Z3774⟩,⟨Z674,(R u34 Z1811 34),(R (R Z2726 u55 55) u61 61),(R (R Z3919 u15 15) u79 79)⟩,⟨Z1023,Z2011,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4136⟩⟩,⟨⟨Z244,Z1242,(R u108 Z2267 108),Z3586⟩,⟨Z491,(R u62 Z1509 62),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3828⟩,⟨(R u96 Z815 96),Z1868,Z2789,(R (R Z3963 u15 15) u79 79)⟩,⟨(R Z1071 u81 81),Z2046,(R u62 (R Z3201 u61 61) 62),(R Z1071 u81 81)⟩⟩,⟨⟨Z329,(R u18 Z1290 18),(R u125 Z2310 125),Z3644⟩,⟨(R Z560 u79 79),(R u96 Z1646 96),(R (R Z2642 u119 119) u123 123),Z3862⟩,⟨Z922,(R u34 Z1906 34),(R Z2911 u128 128),Z4040⟩,⟨(R u82 Z1119 82),Z2076,Z3325,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨Z113,(R (R Z1181 u95 95) u119 119),(R u108 (R u98 Z2154 98) 108),Z3456⟩,⟨Z375,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2362,Z3738⟩,⟨(R Z640 u15 15),Z1777,Z2691,Z3896⟩,⟨(R u18 Z971 18),(R Z1979 u55 55),(R u62 Z2978 62),Z4114⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1217 96),(R u108 Z2252 108),Z3539⟩,⟨(R u65 Z443 65),(R Z1473 u61 61),(R Z2458 u44 44),Z3789⟩,⟨Z697,(R u98 Z1828 98),Z2736,(R (R Z3940 u15 15) u79 79)⟩,⟨Z1037,Z2027,(R u127 (R u125 Z3164 125) 127),Z4153⟩⟩,⟨⟨Z262,Z1254,(R u108 Z2273 108),Z3595⟩,⟨Z516,(R Z1521 u32 32),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3832⟩,⟨(R u96 Z819 96),Z1880,Z2859,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u18 Z1077 18),Z2053,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u18 Z1077 18)⟩⟩,⟨⟨Z342,(R u82 Z1322 82),(R Z2324 u111 111),Z3670⟩,⟨Z571,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z2647,Z3868⟩,⟨Z934,(R u34 Z1922 34),(R (R Z2933 u59 59) u61 61),Z4048⟩,⟨Z1132,(R Z2086 u33 33),Z3333,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1188,Z2181,Z3488⟩,⟨Z389,Z1402,(R Z2376 u126 126),Z3758⟩,⟨Z652,Z1789,(R Z2697 u114 114),Z3908⟩,⟨(R u18 Z983 18),Z1985,(R (R Z3013 u114 114) u126 126),Z4122⟩⟩,⟨⟨(R u65 Z226 65),(R u96 Z1225 96),(R u108 Z2256 108),Z3546⟩,⟨(R u65 Z450 65),(R u125 Z1483 125),(R u108 Z2472 108),Z3801⟩,⟨Z722,(R u108 (R u98 Z1839 98) 108),Z2753,Z3950⟩,⟨(R Z1044 u17 17),Z2031,(R u62 Z3192 62),Z4158⟩⟩,⟨⟨Z303,Z1265,Z2283,Z3613⟩,⟨Z528,Z1532,Z2604,Z3839⟩,⟨(R u96 Z823 96),Z1888,(R Z2883 u55 55),(R (R Z3976 u15 15) u79 79)⟩,⟨(R u18 Z1087 18),Z2059,(R u63 Z3269 63),(R u18 Z1087 18)⟩⟩,⟨⟨(R Z350 u79 79),Z1341,Z2333,Z3686⟩,⟨(R Z591 u44 44),(R u98 Z1736 98),Z2655,Z3876⟩,⟨Z950,(R u98 Z1938 98),(R u125 Z2943 125),Z4056⟩,⟨(R Z1152 u55 55),Z2102,Z3341,(R Z1152 u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
