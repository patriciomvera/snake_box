import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2577925 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 8389107757) (lf 8658067577) (lf 141838208024582)) (node (lf 8117414157133615939732) (lf 132506252353681) (lf 3547567) (lf 8117414157133615939732)) (node (lf 15637881001) (lf 130857454854310) (lf 85771570872336) (lf 15637881001)) (node (lf 32439284441139) (lf 13577380161131920359472) (lf 126456320278586) (lf 32439284441139))) (node (node (lf 43433863553039) (lf 4094107681) (lf 3482023) (lf 43433863553039)) (node (lf 18144022437905) (lf 12765570287955625001034) (lf 3440993) (lf 18144022437905)) (node (lf 128655344107691) (lf 136355549880488) (lf 113259898847256) (lf 128655344107691)) (node (lf 7852204085) (lf 137455330025650) (lf 126457662455886) (lf 7852204085))) (node (node (lf 7674638256168252850312) (lf 7315497035) (lf 3309861) (lf 7674638256168252850312)) (node (lf 1008894837821505688) (lf 68725987057741) (lf 3244397) (lf 1008894837821505688)) (node (lf 1433647) (lf 68727060930667) (lf 138548935098396) (lf 1433647)) (node (lf 8120639543) (lf 13872528070710125199416) (lf 138553498501216) (lf 8120639543))) (node (node (lf 50029725442067) (lf 1712209) (lf 3424567) (lf 50029725442067)) (node (lf 100617059377319) (lf 12987084341976450695200) (lf 3539321) (lf 100617059377319)) (node (lf 3288719401) (lf 16175194319) (lf 136351119769646) (lf 3288719401)) (node (lf 103916399648939) (lf 16846119099) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 9740205152083120300038) (lf 139100906021021) (lf 8658034801) (lf 9740205152083120300038)) (node (lf 10551816850933027127310) (lf 63227623530515) (lf 3342661) (lf 10551816850933027127310)) (node (lf 58827831877675) (lf 66528037642343) (lf 1179664) (lf 58827831877675)) (node (lf 63225878470707) (lf 1085498367650955440) (lf 138550948364346) (lf 63225878470707))) (node (node (lf 25840603750407) (lf 11806492702015035408416) (lf 3293449) (lf 25840603750407)) (node (lf 2214830105) (lf 16779018459) (lf 3539297) (lf 2214830105)) (node (lf 4094009387) (lf 1630362445917470794) (lf 131951596797976) (lf 4094009387)) (node (lf 1499191) (lf 68727597867123) (lf 136353267253326) (lf 1499191))) (node (node (lf 5570453523) (lf 1695823) (lf 3309867) (lf 5570453523)) (node (lf 1417385) (lf 139103053766813) (lf 3457393) (lf 1417385)) (node (lf 11142112670088899674150) (lf 68727060930605) (lf 1294366) (lf 11142112670088899674150)) (node (lf 3825541145) (lf 16712114361) (lf 138553901154406) (lf 3825541145))) (node (node (lf 50029859659795) (lf 62127843434569) (lf 3359035) (lf 50029859659795)) (node (lf 100067236446375) (lf 15101305041) (lf 3391869) (lf 100067236446375)) (node (lf 3288702993) (lf 16040943791) (lf 119858981978166) (lf 3288702993)) (node (lf 1126003273486450842) (lf 14020102025498824769596) (lf 1126003273486450842) (lf 1126003273486450842)))) (node (node (node (lf 5033287691) (lf 516143) (lf 1056881) (lf 5033287691)) (node (lf 10551960982613777399822) (lf 7852499029) (lf 3490127) (lf 10551960982613777399822)) (node (lf 10994736874783114616842) (lf 66527500754985) (lf 126453501706256) (lf 10994736874783114616842)) (node (lf 133603213615283) (lf 64329148555315) (lf 1884262) (lf 133603213615283))) (node (node (lf 96217938927759) (lf 56630151012359) (lf 3408159) (lf 96217938927759)) (node (lf 2214797329) (lf 16779010202) (lf 3424615) (lf 2214797329)) (node (lf 11879686315) (lf 131407546245291) (lf 102265050841116) (lf 11879686315)) (node (lf 1396149973103861798) (lf 13724936101522781667380) (lf 128657491050586) (lf 1396149973103861798))) (node (node (lf 1499289) (lf 12322848423588720623686) (lf 3506479) (lf 1499289)) (node (lf 1368103) (lf 138553499295900) (lf 3277173) (lf 1368103)) (node (lf 96218744414351) (lf 139104127639725) (lf 126454441230366) (lf 96218744414351)) (node (lf 1531963) (lf 16980599019) (lf 136355548954736) (lf 1531963))) (node (node (lf 50031738707979) (lf 62128917192781) (lf 3522875) (lf 50031738707979)) (node (lf 3825541159) (lf 194621209362531) (lf 3359103) (lf 3825541159)) (node (lf 7583703057) (lf 8855513644349823500462) (lf 131953610063926) (lf 7583703057)) (node (lf 4094124085) (lf 1139548161054572732) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 10470162573) (lf 4228309039) (lf 3293443) (lf 10470162573)) (node (lf 1318945) (lf 16711950489) (lf 3490139) (lf 1318945)) (node (lf 129205167038635) (lf 136905372803303) (lf 86871619387416) (lf 129205167038635)) (node (lf 133053390684339) (lf 1666395641519816754) (lf 2031736) (lf 133053390684339))) (node (node (lf 95668115996815) (lf 58829979639883) (lf 3178789) (lf 95668115996815)) (node (lf 123705863954589) (lf 68725987057755) (lf 3359083) (lf 123705863954589)) (node (lf 12685025453) (lf 130857723322538) (lf 123155772080156) (lf 12685025453)) (node (lf 1515577) (lf 136355885498548) (lf 126458870415456) (lf 1515577))) (node (node (lf 1261038684137005064) (lf 13960339598) (lf 3277107) (lf 1261038684137005064)) (node (lf 30239724199943) (lf 6376087631) (lf 3375481) (lf 30239724199943)) (node (lf 1071953480082833550) (lf 138554371817644) (lf 136350046027806) (lf 1071953480082833550)) (node (lf 11584834534455804051498) (lf 16846315739) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 120409073901723) (lf 101553901283135817486237712) (lf 3440961) (lf 120409073901723)) (node (lf 11879653543) (lf 1612345848116297766) (lf 3473791) (lf 11879653543)) (node (lf 132503030849705) (lf 62129454063665) (lf 1523770) (lf 132503030849705)) (node (lf 68723570860085) (lf 778303) (lf 68723570860085) (lf 68723570860085))))) (node (node (node (node (lf 2617368583) (lf 8389107741) (lf 8658067569) (lf 2617368583)) (node (lf 8117414157133615939724) (lf 131956429430990) (lf 3195205) (lf 8117414157133615939724)) (node (lf 1400875) (lf 15571148966) (lf 86871082516496) (lf 1400875)) (node (lf 63225610018867) (lf 1085498367919587536) (lf 128655343566906) (lf 63225610018867))) (node (node (lf 25840603750411) (lf 11806492702015303909424) (lf 3514795) (lf 25840603750411)) (node (lf 2214846489) (lf 12765570287955625000986) (lf 3473761) (lf 2214846489)) (node (lf 128655344124075) (lf 1925227) (lf 123155503644696) (lf 128655344124075)) (node (lf 12685058227) (lf 16376553650) (lf 128656685744206) (lf 12685058227))) (node (node (lf 1812111379) (lf 6241787981) (lf 3326245) (lf 1812111379)) (node (lf 1008894837821505680) (lf 105180088500219139439820828) (lf 3342701) (lf 1008894837821505680)) (node (lf 26941189349415) (lf 68726792478797) (lf 95668115193886) (lf 26941189349415)) (node (lf 66524279136281) (lf 1693423836756607032) (lf 128658296356966) (lf 66524279136281))) (node (node (lf 50029725442059) (lf 53331750412365) (lf 3473719) (lf 50029725442059)) (node (lf 127005338443943) (lf 106390194929471084095471648) (lf 3187075) (lf 127005338443943)) (node (lf 3288719377) (lf 16175194287) (lf 102266795671606) (lf 3288719377)) (node (lf 102816351084699) (lf 2072701) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 11275534473) (lf 139100905906333) (lf 8658034785) (lf 11275534473)) (node (lf 10551960982613844549658) (lf 1522266157712302098) (lf 3211591) (lf 10551960982613844549658)) (node (lf 58827831894059) (lf 62129454243913) (lf 113259361976336) (lf 58827831894059)) (node (lf 63225610002451) (lf 1085497268139327664) (lf 1687630) (lf 63225610002451))) (node (node (lf 43432789794823) (lf 630857) (lf 3375385) (lf 43432789794823)) (node (lf 53328528777241) (lf 14765744282) (lf 3162467) (lf 53328528777241)) (node (lf 4094042157) (lf 1630362445917470762) (lf 136349643374616) (lf 4094042157)) (node (lf 31339772796967) (lf 66528306159669) (lf 138552290541646) (lf 31339772796967))) (node (node (lf 99516339658901) (lf 44535523139599) (lf 3359023) (lf 99516339658901)) (node (lf 1482921) (lf 139103322218653) (lf 3482023) (lf 1482921)) (node (lf 11142112670088899674126) (lf 13429734148749316948012) (lf 113260301500446) (lf 11142112670088899674126)) (node (lf 8120639529) (lf 16712016057) (lf 131957099724906) (lf 8120639529))) (node (node (lf 32437673615371) (lf 62128917192783) (lf 3391803) (lf 32437673615371)) (node (lf 126455515512999) (lf 123709823778976) (lf 3416479) (lf 126455515512999)) (node (lf 7583703085) (lf 16040911055) (lf 123157516910646) (lf 7583703085)) (node (lf 1126003273486385306) (lf 14020102025498287898684) (lf 1126003273486385306) (lf 1126003273486385306)))) (node (node (node (lf 2885902347) (lf 516127) (lf 1056865) (lf 2885902347)) (node (lf 10805829787) (lf 2040033) (lf 3260753) (lf 10805829787)) (node (lf 10994736881380184383498) (lf 13282160193960348811304) (lf 131951059927056) (lf 10994736881380184383498)) (node (lf 133603213631667) (lf 64329148424243) (lf 1917034) (lf 133603213631667))) (node (node (lf 113810124972175) (lf 1468216364308684806) (lf 3473695) (lf 113810124972175)) (node (lf 6509830169) (lf 1810525) (lf 3457383) (lf 6509830169)) (node (lf 12684992683) (lf 138004616011947) (lf 1277980) (lf 12684992683)) (node (lf 1396149973036711974) (lf 13724936103172250435636) (lf 131956025983066) (lf 1396149973036711974))) (node (node (lf 1499295) (lf 12322848423588720623630) (lf 3522863) (lf 1499295)) (node (lf 56628003282983) (lf 6510338139) (lf 3309941) (lf 56628003282983)) (node (lf 792729753094504590) (lf 139104396091565) (lf 128653464518686) (lf 792729753094504590)) (node (lf 33539064487979) (lf 16980599003) (lf 138554572243056) (lf 33539064487979))) (node (node (lf 102815008792731) (lf 62128917192777) (lf 3350935) (lf 102815008792731)) (node (lf 3825606697) (lf 194621209395299) (lf 3383707) (lf 3825606697)) (node (lf 91882494582086001678942224) (lf 1974385) (lf 133053121708086) (lf 91882494582086001678942224)) (node (lf 4094124077) (lf 1139548160517701820) (lf 4094124077) (lf 4094124077)))) (node (node (node (lf 1171471) (lf 4228309023) (lf 3326211) (lf 1171471)) (node (lf 18144022470681) (lf 16644833432) (lf 3342685) (lf 18144022470681)) (node (lf 129205167055019) (lf 136904835915945) (lf 100065759117336) (lf 129205167055019)) (node (lf 3825639475) (lf 1666395641519685682) (lf 2064508) (lf 3825639475))) (node (node (lf 44533509398537) (lf 12175256455500821782538) (lf 3195173) (lf 44533509398537)) (node (lf 123705863954585) (lf 53332555816989) (lf 3391851) (lf 123705863954585)) (node (lf 15906250925) (lf 137454793089194) (lf 126454307012636) (lf 15906250925)) (node (lf 3825655861) (lf 138555110105268) (lf 128657893703776) (lf 3825655861))) (node (node (lf 1269787) (lf 130855844044942) (lf 3309875) (lf 1269787)) (node (lf 56628540203047) (lf 6376087583) (lf 3408249) (lf 56628540203047)) (node (lf 1071952929991475342) (lf 138554573168812) (lf 138549069316126) (lf 1071952929991475342)) (node (lf 11584834534455804051482) (lf 16846315707) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 102265185861787) (lf 132506252353743) (lf 3473729) (lf 102265185861787)) (node (lf 11342766217) (lf 1612345848116068390) (lf 3506559) (lf 11342766217)) (node (lf 132503030849681) (lf 13577380161132188991568) (lf 113262180548666) (lf 132503030849681)) (node (lf 68723570860077) (lf 210015311609918) (lf 68723570860077) (lf 68723570860077))))) (node (node (node (node (lf 4764852231) (lf 139100906021045) (lf 8658067553) (lf 4764852231)) (node (lf 1302559) (lf 123159329751184) (lf 3227973) (lf 1302559)) (node (lf 32438747504683) (lf 15973802150) (lf 95667175669776) (lf 32438747504683)) (node (lf 63225475784723) (lf 1085498367919587504) (lf 131953878499386) (lf 63225475784723))) (node (node (lf 43432789794827) (lf 11806492702015303909408) (lf 3547567) (lf 43432789794827)) (node (lf 2214846481) (lf 12765570287955624935450) (lf 3490145) (lf 2214846481)) (node (lf 1417261) (lf 59930565173291) (lf 126454038577176) (lf 1417261)) (node (lf 16443154611) (lf 16779206834) (lf 131955220676686) (lf 16443154611))) (node (node (lf 3422773267) (lf 7315529805) (lf 3162411) (lf 3422773267)) (node (lf 1008894837687255184) (lf 139103322218715) (lf 3285391) (lf 1008894837687255184)) (node (lf 26941189349391) (lf 68726792478765) (lf 100066161770526) (lf 26941189349391)) (node (lf 3825639449) (lf 1693423836756508728) (lf 131956831289446) (lf 3825639449))) (node (node (lf 50031738724379) (lf 62127843434573) (lf 3506487) (lf 50031738724379)) (node (lf 127005875314855) (lf 12987084341976450596896) (lf 3219847) (lf 127005875314855)) (node (lf 7583703087) (lf 16040943847) (lf 1490998) (lf 7583703087)) (node (lf 138001260109995) (lf 14020102025498824900700) (lf 138001260109995) (lf 138001260109995)))) (node (node (node (lf 1812062219) (lf 516155) (lf 1056889) (lf 1812062219)) (node (lf 86441664369572614550798350) (lf 6241820755) (lf 3244363) (lf 86441664369572614550798350)) (node (lf 58827026554891) (lf 62129454243881) (lf 119856431841296) (lf 58827026554891)) (node (lf 11289668611578937106450) (lf 1990771) (lf 1785946) (lf 11289668611578937106450))) (node (node (lf 43433863536647) (lf 178126521466952) (lf 3522841) (lf 43433863536647)) (node (lf 2214830097) (lf 137453719216282) (lf 3342691) (lf 2214830097)) (node (lf 7315267629) (lf 1630362445917274154) (lf 138548666662936) (lf 7315267629)) (node (lf 11437260579666835947558) (lf 68727329415221) (lf 123159932829786) (lf 11437260579666835947558))) (node (node (lf 12282224793) (lf 52232104534087) (lf 3440943) (lf 12282224793)) (node (lf 1482925) (lf 138553499295962) (lf 3391859) (lf 1482925)) (node (lf 11142112670088899641358) (lf 13429788193594314162220) (lf 119857371365406) (lf 11142112670088899641358)) (node (lf 8120639513) (lf 136905574121656) (lf 136355146301546) (lf 8120639513))) (node (node (lf 50031738740763) (lf 53331750412305) (lf 3440955) (lf 50031738740763)) (node (lf 126456052383911) (lf 63229100089443) (lf 3441021) (lf 126456052383911)) (node (lf 3288670225) (lf 16040911023) (lf 126456051843126) (lf 3288670225)) (node (lf 1126002723126591642) (lf 1139548161054703836) (lf 1126002723126591642) (lf 1126002723126591642)))) (node (node (node (lf 5033385995) (lf 4228341815) (lf 3162371) (lf 5033385995)) (node (lf 10671579279) (lf 1843353) (lf 3342675) (lf 10671579279)) (node (lf 102816082665643) (lf 13282196222757367775272) (lf 138548129792016) (lf 102816082665643)) (node (lf 102266796671155) (lf 63228563054643) (lf 1966192) (lf 102266796671155))) (node (node (lf 113811198713999) (lf 7047028807) (lf 3490079) (lf 113811198713999)) (node (lf 6509830161) (lf 53332555817045) (lf 3211625) (lf 6509830161)) (node (lf 11611234445) (lf 137454927315179) (lf 113260167282716) (lf 11611234445)) (node (lf 12282388647) (lf 139104933028083) (lf 136354072559706) (lf 12282388647))) (node (node (lf 12215107736) (lf 12322848423038629232654) (lf 3211569) (lf 12215107736)) (node (lf 30239321546759) (lf 6510338127) (lf 3342709) (lf 30239321546759)) (node (lf 1071953480082866342) (lf 138554573168874) (lf 131951999451166) (lf 1071953480082866342)) (node (lf 33539064487963) (lf 16980598971) (lf 138555109113976) (lf 33539064487963))) (node (node (lf 120407194837147) (lf 53331750363153) (lf 3375425) (lf 120407194837147)) (node (lf 7046832169) (lf 1892455) (lf 3408255) (lf 7046832169)) (node (lf 132503030849709) (lf 62129722695729) (lf 136351656640566) (lf 132503030849709)) (node (lf 4094124061) (lf 1139544861982818492) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 25840603766799) (lf 4228243487) (lf 3350935) (lf 25840603766799)) (node (lf 2214846493) (lf 1794139) (lf 3318163) (lf 2214846493)) (node (lf 102266259734699) (lf 136905372803241) (lf 102264782405656) (lf 102266259734699)) (node (lf 4094074931) (lf 1666395090623021106) (lf 119860592590926) (lf 4094074931))) (node (node (lf 6493974569610265067656) (lf 5436448843) (lf 3227941) (lf 6493974569610265067656)) (node (lf 123705863954577) (lf 68725718605853) (lf 3457387) (lf 123705863954577)) (node (lf 15906349229) (lf 137454927306922) (lf 128653330300956) (lf 15906349229)) (node (lf 3825655849) (lf 2039929) (lf 131956428636256) (lf 3825655849))) (node (node (lf 32437673631771) (lf 130855844044942) (lf 3326259) (lf 32437673631771)) (node (lf 56628003266567) (lf 6375989279) (lf 3424633) (lf 56628003266567)) (node (lf 1450033) (lf 16175194347) (lf 1425454) (lf 1450033)) (node (lf 11584834534455803985946) (lf 16846250203) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 119857371906203) (lf 123709085573265) (lf 3506497) (lf 119857371906203)) (node (lf 15637749927) (lf 1612345298024710182) (lf 3539327) (lf 15637749927)) (node (lf 132503030833297) (lf 13577380161132188991536) (lf 119859250413626) (lf 132503030833297)) (node (lf 68723570860061) (lf 2056431) (lf 68723570860061) (lf 68723570860061))))) (node (node (node (node (lf 4765048839) (lf 139100906021037) (lf 1056893) (lf 4765048839)) (node (lf 18144022454287) (lf 131956429430928) (lf 3293509) (lf 18144022454287)) (node (lf 58827026571307) (lf 1908841) (lf 102264245534736) (lf 58827026571307)) (node (lf 32439284424723) (lf 1085498367919390896) (lf 136351925076026) (lf 32439284424723))) (node (node (lf 43433863536651) (lf 11806492702015303843872) (lf 3383707) (lf 43433863536651)) (node (lf 6509830175) (lf 12765570287405265141786) (lf 3514795) (lf 6509830175)) (node (lf 3288703019) (lf 58830516477995) (lf 128653061865496) (lf 3288703019)) (node (lf 16443220149) (lf 2007157) (lf 133054732320846) (lf 16443220149))) (node (node (lf 5570256915) (lf 7315628109) (lf 3244331) (lf 5570256915)) (node (lf 160532187676712) (lf 123709890977949) (lf 3375473) (lf 160532187676712)) (node (lf 26941189316623) (lf 68727060930637) (lf 102265185058846) (lf 26941189316623)) (node (lf 8120639541) (lf 16712114409) (lf 136354877866086) (lf 8120639541))) (node (node (lf 32437673615379) (lf 53331750412361) (lf 3522871) (lf 32437673615379)) (node (lf 127005875364007) (lf 12987084341976316379168) (lf 3375485) (lf 127005875364007)) (node (lf 62125695688721) (lf 16040943823) (lf 113261912113206) (lf 62125695688721)) (node (lf 1126003273486450858) (lf 14020102025498824900668) (lf 1126003273486450858) (lf 1126003273486450858)))) (node (node (node (lf 2885804043) (lf 516151) (lf 8657969249) (lf 2885804043)) (node (lf 10551960982613844549646) (lf 7852433491) (lf 3457359) (lf 10551960982613844549646)) (node (lf 10994520702001000833034) (lf 66527500755017) (lf 123154966773776) (lf 10994520702001000833034)) (node (lf 11289920813158069854226) (lf 64329148555347) (lf 1835104) (lf 11289920813158069854226))) (node (node (lf 43433863667727) (lf 56629748359175) (lf 3359007) (lf 43433863667727)) (node (lf 6509830173) (lf 137453719216282) (lf 3359079) (lf 6509830173)) (node (lf 7315365933) (lf 1630361895557480490) (lf 86871887822876) (lf 7315365933)) (node (lf 1396149973103861810) (lf 13724918087124272185396) (lf 126458467762266) (lf 1396149973103861810))) (node (node (lf 1302681) (lf 43435743043599) (lf 3457327) (lf 1302681)) (node (lf 12081004712) (lf 123160135155868) (lf 3424627) (lf 12081004712)) (node (lf 11142112669538808283150) (lf 139104396091627) (lf 123155906297886) (lf 11142112669538808283150)) (node (lf 136901614297257) (lf 16980599027) (lf 138554169589866) (lf 136901614297257))) (node (node (lf 50031738707987) (lf 62127843434513) (lf 3506491) (lf 50031738707987)) (node (lf 3288670247) (lf 194620672491619) (lf 3539325) (lf 3288670247)) (node (lf 7583703081) (lf 16040714415) (lf 128655075131446) (lf 7583703081)) (node (lf 1548349) (lf 1139548161054703804) (lf 1548349) (lf 1548349)))) (node (node (node (lf 95118293082253) (lf 4228341791) (lf 3187075) (lf 95118293082253)) (node (lf 87971601793166) (lf 2039961) (lf 3391835) (lf 87971601793166)) (node (lf 129204361732267) (lf 13282196226605859799080) (lf 85772107743256) (lf 129204361732267)) (node (lf 133053122248883) (lf 1666395641519816786) (lf 1982578) (lf 133053122248883))) (node (node (lf 113811198828687) (lf 7047094345) (lf 3522847) (lf 113811198828687)) (node (lf 88521357631633) (lf 53332555817037) (lf 3342697) (lf 88521357631633)) (node (lf 15906218155) (lf 1126030764565946538) (lf 119857237147676) (lf 15906218155)) (node (lf 101167352135846) (lf 139104933028021) (lf 138553095848026) (lf 101167352135846))) (node (node (lf 1261025489527668744) (lf 15973613775) (lf 3162419) (lf 1261025489527668744)) (node (lf 56628540153895) (lf 6510338079) (lf 3252619) (lf 56628540153895)) (node (lf 1071953480082866318) (lf 131957302050988) (lf 133051511095326) (lf 1071953480082866318)) (node (lf 33539064422427) (lf 16846315755) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 120409073885339) (lf 62128917192721) (lf 3408193) (lf 120409073885339)) (node (lf 7046897705) (lf 1612345848116297798) (lf 3441023) (lf 7046897705)) (node (lf 97318524493969) (lf 62129722499121) (lf 138550679928886) (lf 97318524493969)) (node (lf 8389107771) (lf 1056863) (lf 8389107771) (lf 8389107771)))) (node (node (node (lf 43432789811215) (lf 4094107697) (lf 3449251) (lf 43432789811215)) (node (lf 53328528793629) (lf 51133398278219) (lf 3375457) (lf 53328528793629)) (node (lf 128654538801323) (lf 136355080093864) (lf 1245208) (lf 128654538801323)) (node (lf 4094107701) (lf 16779215091) (lf 123159127523406) (lf 4094107701))) (node (node (lf 7674638247921714299016) (lf 6241755211) (lf 3260709) (lf 7674638247921714299016)) (node (lf 123705863938193) (lf 68725987057749) (lf 3178861) (lf 123705863938193)) (node (lf 8707709976289488486540) (lf 1941613) (lf 131951865233436) (lf 8707709976289488486540)) (node (lf 3825655833) (lf 1693423836756607080) (lf 136354475212896) (lf 3825655833))) (node (node (lf 50029859676187) (lf 15973605518) (lf 3359031) (lf 50029859676187)) (node (lf 56628540137479) (lf 1843297) (lf 3449251) (lf 56628540137479)) (node (lf 3288719405) (lf 16175194343) (lf 131953073193006) (lf 3288719405)) (node (lf 11584834533905444192282) (lf 16846250171) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 119859250970779) (lf 132505178595473) (lf 3522881) (lf 119859250970779)) (node (lf 15637815465) (lf 15973810407) (lf 83572547584016) (lf 15637815465)) (node (lf 1466419) (lf 13577380161132188794928) (lf 123157785346106) (lf 1466419)) (node (lf 8389107765) (lf 2048238) (lf 8389107765) (lf 8389107765))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14160b881650a09 0x10ba257c4f3095d 0x137c22645d789e6 0x176e27984748bb3) (w 0x1776109806d0115 0x137223fc42508fd 0x11e623c85df89be 0x1282225c4f30895)) (q (w 0xb92250c4dd09be 0xefa26ec0a705ae 0x175c24f45e18612 0x109c27883fa8bc7) (w 0x179e27984d88bcb 0x127c2f4c4f309e1 0x17b617285eb87f6 0x178417b84af09b1))) (q (q (w 0x13cc23444af8612 0x140a2f7c49f08d3 0x11022f8c55504ee 0x8b40638487093a) (w 0x17d621084b28be7 0x17a426c45f785fa 0x117a2fcc3fb0bd3 0x3f419045e78bce)) (q (w 0x17f627984c68bf7 0x109421b45ff89e2 0x180608d815a886f 0x8a2301c0db0291) (w 0x13ec1fd460582ca 0x181e21a842309f7 0x10ce22784cb0865 0x158a29fc1f50a7d)))) (q (q (q (w 0x232304c20d041e 0x1836053860b80da 0x115a307c10b0295 0x63c21c845789c6) (w 0x7040d6418f818e 0x88e0fb82228c23 0x184e099813707dd 0xcd230ac3dd07fd)) (q (w 0xf4c1ff4617869e 0x186e1b783fe8c33 0x89a30ec037012d 0x129c252461f841a) (w 0x11f6171847d094b 0x13e4247c4cb091d 0x124625384908c43 0x11da311c41f08c1))) (q (q (w 0x11aa23bc4e909d6 0x1896218846b89d6 0x107c27bc4f707f5 0x18a6210844e8c4f) (w 0xf0a23dc47b029a 0x108c232462b88f2 0x10ba232c4350362 0x132c27c442f8bfa)) (q (w 0x534227c3fb089e 0x114e21284528bfb 0xdb41ff462d829a 0x18c627584e88c5f) (w 0x16fa211c4230869 0x55a21ac56b0382 0x10742214633806e 0xf841ff441d818e))))) (q (q (q (q (w 0x18d61ea83fe8887 0x18de2c782d30b19 0x159231cc0790b19 0x13ac24b463b841e) (w 0x18fe13d858a8c7b 0x15022ecc5d908c1 0x13c2320c1f703ea 0x13c61fd82270bb6)) (q (w 0x176e2c081f50a75 0x150e10982110a85 0x190e2ac82dd0b51 0x16ea322c2ed0aa5) (w 0xc7c1c2464785da 0x192e303808e8c93 0x12e2264c4210991 0x8a225cc4d909e6))) (q (q (w 0x11ec11444f382c6 0x11ee1fc83f702c6 0x16ba267c4df099d 0x11ea326c56901b6) (w 0x13641e2447b81b6 0xb9e2f782e68c9f 0x89226dc63109b5 0x138c20a45ef88ea)) (q (w 0x194606380010872 0x1332086c107021a 0x179c1e144cd89d6 0x42c0a74653835e) (w 0x195e0e085cc8cab 0x105620b84150001 0x105e0d885e70789 0x14aa32cc1310241)))) (q (q (q (w 0x1582295c1bf0382 0x77a2b0c5870216 0x53a32dc3f90312 0x1094238465d81b6) (w 0x11c60e183c2884b 0xe1a32fc0db05f9 0x7041144285850a 0x198e18483c48cc3)) (q (w 0xfc219bc34f066d 0x16621a7c3a703de 0xb542c546658382 0xfe432e46678b1e) (w 0x12f626584bc8cbb 0x132e099813902ad 0x76a07cc0f902ad 0x13ac25d46698312))) (q (q (w 0x31613f80c48977 0x1572335c42503b1 0x58c289466d806e 0x198a282c5050abe) (w 0x3440d8455f87ee 0x19be1a083ea8cc7 0xdfa338c3d90561 0x137c25846738682)) (q (w 0x137e1b5825e8963 0xdf233ac36b04ad 0xc960a482f9064a 0xe0c1c380ff063d) (w 0xe0e05c82ea81ff 0xc92270c62d09c1 0x1084263844d0966 0x11842318427083e)))))) (q (q (q (q (q (w 0x70c18481b108be 0x59c06d83f907ee 0xcb625e832c864b 0x107e13e803304b1) (w 0x10861b7803704bd 0x109e1b0827b04ad 0x159428f83250b31 0x164c029804f0526)) (q (w 0xc961b583670b22 0xfe406d84e10abd 0xbfc07e80e8889b 0x118e2c8845f860a) (w 0x147c2cc81c3089a 0x14c02782930aca 0xc9412f801b0aba 0x1574213859502ce))) (q (q (w 0xc9620f85090842 0x11360c081870ca1 0x12ce2c682d90b15 0xe92270c27705c9) (w 0x10c22afc3db0326 0x17a41e1462d89d6 0x17a61d483c387f6 0x13d233bc5eb05c1)) (q (w 0xfec150863d8c7a 0x103431582248543 0x19e61a083288c57 0xa942ee862d092d) (w 0xc1c1c4449780da 0x6940d381e68c5b 0x19ee2f182e4834f 0x19f610b805d0115)))) (q (q (q (w 0xa9233fc3cf07d9 0x3e40ad46818572 0x9cc1bd40f986de 0x1d404b46838616) (w 0x6bc31384608d0b 0x181e303808a88c3 0xb92313c67b0115 0x13d41fd467b84ce)) (q (w 0x1a2615c86768d0f 0xfec27484eb09e9 0x8b2275c3e509d3 0x139c1f344898912) (w 0x1a2e1eb83fe89eb 0xd9c1ff468d86ce 0x11de23b83ea8d1f 0x77c348c42509f9))) (q (q (w 0x120423341df87f6 0x1a4e1b283fe88cf 0xfea2fcc5f90bc1 0xd9434545ff8bfe) (w 0x1a5e07283008d2b 0xc12242c4850459 0x19fa2fdc2ff0bf6 0x1b4152467f876a)) (q (w 0xa6e028829a8d33 0xeea243c4870459 0x1a6e1cf83a5034a 0x1a2a250c4a1077d) (w 0xd741ff468b86ba 0x126625384988d3b 0x129e0ed869107f5 0xa8a2f5c5eb05c5))))) (q (q (q (q (w 0xfea151c3fb0c7a 0x7c04646218c42 0x1a460df82288c7b 0x178234fc0fb0015) (w 0x104c26e45e18812 0x11c6205847089bb 0x1a022eec2db0bb9 0x834111468185a6)) (q (w 0x12be20484ae8447 0x1382308c20f0c21 0xb5c30644e1881e 0x1a2616986888c1b) (w 0x2313c2d70c4d 0x106c00044198832 0x106e21c80c68003 0x31a21cc43b018d))) (q (q (w 0x10fc063443b887a 0x31e22080c6887b 0xfea116c4830459 0x13e41fd443f89fa) (w 0x10b6240842c87f7 0x1112220c4e30955 0x139421c444589c6 0x8b6272822c8873)) (q (w 0x121221dc4d70875 0x1314249448189ae 0x10f6262843c8907 0x1062214c49d0851) (w 0x12742434419893a 0x1176239845c890b 0x88a000c4730001 0x85c3064223880e)))) (q (q (q (w 0x121e16d849688e7 0xe22249c4050d11 0xd6409d80c9063e 0xf3c1ff40ff81fe) (w 0x12760fa8224892f 0x17ca150c2390541 0x47a255c30f0622 0x7a60f681e90266)) (q (w 0xdfa262c5e508e9 0xd7c1ff44d78bfe 0x13960b8837e89c7 0x13e61f8813d06ad) (w 0x94a27ec2010839 0x2fc175460d8c42 0x18862628228817f 0x17ca344c36b07fd))) (q (q (w 0xd0426b46a18212 0x1a8e02d82ac89af 0xfa2352c36107fd 0x4dc1ad46a78726) (w 0xc4a354c335067a 0x19e2189c439096a 0xea417685e10972 0xd241a385f28973)) (q (w 0xd262ff837a868f 0x13c227cc4f907d9 0x107426145e183ee 0xf961a083e48bff) (w 0xffa1a5c4c10695 0xd9419a46ab87be 0xf140d083b08d5b 0x8fc19443b1877e))))))) (q (q (q (q (q (q (w 0x107425b423f848e 0x7ac0d181968d5f 0x11d411441a383da 0xf0c1a7822483db) (w 0x10ec2238110869f 0x111e1ee869c8223 0x892358c01b012d 0x7dc30f46b383ee)) (q (w 0x106c222810e8d6b 0x13dc26783968d6f 0x1ae61e88692872f 0xfc235dc3d107fd) (w 0xd4c1f743f1827a 0xcc05b80968d7b 0x1b061b582fe8d7f 0x472361c3670d75))) (q (q (w 0x10e422a46c5826e 0xde4114417382e6 0xeb40c1839888ab 0x1b261d483e88d8f) (w 0x1072116c22d0915 0xbe2245c16b02de 0x63a365c31101ae 0x134c1d7418f8336)) (q (w 0x1214269419b890a 0x128625082e489a7 0x11d417284550789 0x13dc2f284a50bbe) (w 0x6c12c445589f6 0x1b3e21281dc8d9b 0x44e20d84450225 0x1ad2222c1cd0ae9)))) (q (q (q (w 0x1ad223ec2b908fa 0x1ac000447788ee 0x7fc11246d180ce 0x58420d46d3838e) (w 0x71411246d582be 0x5ec0ab41c583e2 0x3e4076815a8daf 0x56432c815a81f3)) (q (w 0xe1c19983fe8db3 0x1b7605c80968db7 0x134c1d846df80e6 0x134e07e80ec8763) (w 0x10d4370c2970a45 0x10ec24646e3837e 0xc1c0688416891b 0x11ea20bc2ff060a))) (q (q (w 0x19e42e0447b837e 0x152416b858e8dcb 0xe7c0d2819485af 0xd141f341a5874a) (w 0x1ba60ae81528dcf 0x1bae16b84210ccd 0x15aa376c05305ad 0x1b1419a46e38dc6)) (q (w 0x17640d946c5867a 0x17661fc80db0cba 0x14c28f847b0ac9 0x14242c880b5009e) (w 0xcc00d858f0cda 0xb542c5836b05ae 0x196a23dc3ff0b1e 0x42c2cb80ab05ce))))) (q (q (q (q (w 0x15e40d285330b26 0x1d4159836704c2 0x97c12c805b00f2 0x15742b282b10552) (w 0x13c02983f70a3e 0x18dc37582d70cce 0x118a055c47b0b1e 0x1bb42b281890bb2)) (q (w 0x165c00d83fd0dd6 0xf742c9810b07b2 0x2ac1f085790cda 0xb542c582d70c6e) (w 0x97c33342d78b1e 0x2ae05583fd05ae 0x52216bc3d90349 0x34c32842e782ca))) (q (q (w 0xd9c35540d381ba 0x8b6116823281bb 0xe6a119c2b30555 0x114c0a4439b899a) (w 0x11ee0c481ac88c7 0x1b122ecc1650d21 0x136c1f3463786ba 0x18b6130862c89b7)) (q (w 0x8540c081f903b1 0x85617685b083f3 0x2aa32dc2ed0731 0x113c0a7465d8526) (w 0x199e017864a889f 0x10fa2fec0db0bf9 0x1a460fb866b8cd6 0x43e08784190891)))) (q (q (q (w 0x1522224c4db0781 0xd8c0aa44db8426 0x1bb61ac83848dd7 0x1692377c3690d55) (w 0x14c2378c26d04ee 0x1422379c57f0576 0x14c31d46f58062 0x1bde1f082b08c77)) (q (w 0x14c2b2407980f2 0x1bee1da83ee8df3 0xfba300c3690c01 0x9ac17146fd86ae) (w 0x1c06184837c8dff 0x1c0e18c835f0709 0x183616c82390c19 0xe1c1c5835f063d))) (q (q (w 0xe2e1b183fe863f 0xab2382c2390549 0xd22156c07707c2 0xc821a4c4030682) (w 0x15321e5c3cb0202 0xc6c18047078572 0x104c0df86208637 0x17dc1fd47098166)) (q (w 0x6640db45f785da 0x1c2e1b486ba8333 0x1bea376c31d0dd9 0xc9405546fb879e) (w 0x1ab61eb86ac864b 0x1a6235ac4070d69 0x100c339469985b6 0x1c361ae86ba8ce7)))))) (q (q (q (q (q (w 0x19ba364c4010d91 0xdac182466f8806 0x18f616e863c8e1f 0x1b4a305c2db0c15) (w 0x8340e246d38802 0x1bfe20786fe838b 0x3e2354c3dd0d51 0x83c2ec40f986de)) (q (w 0x1c461b5845e8bb3 0x17e2376c0c90dd9 0x10042f445f98812 0x11f6169847c8bd3) (w 0x178236dc35d0db5 0x83434845e1841a 0x128620584a08d23 0x1a0a384c20f0e11))) (q (q (w 0x85c3054683881e 0x182e16a86fe842f 0xa822ecc4110bb1 0x104c23e42a185b2) (w 0x178620385e088fb 0x13c2348c4070d21 0x4dc1ab46ff83ea 0x1c5617682f88e27)) (q (w 0x175238bc3210601 0xffa38cc5c90612 0x1abc18a471b87b2 0xf3618c83cc862b) (w 0x1c76287826f0b3d 0x1c7e2e183090b99 0x18d2390c239065d 0xd74355463586c6)))) (q (q (q (w 0x1c8e1a983f28d57 0xffa392c3b90d79 0xd8c36b472786d2 0x39c1b683048e53) (w 0x1a4e1ef86928e57 0xefa396c3d507dd 0xee439645df8bbe 0x1b221abc3570e5f)) (q (w 0x6ba274c40109d2 0x17429b46c98312 0x1cce04682170e63 0x16b219bc3d1066d) (w 0x1cc239ac59f0472 0x8e4243473180da 0x1cde1af82fe890f 0x1cda19bc35d066d))) (q (q (w 0xaec2c647378632 0x17b239cc5330b1e 0x83423d473b8816 0x194036852e88f7) (w 0xb6416d854a8e7b 0x118e231843e8e7f 0x1d062ba80db0b8d 0x1d0e106840307f5)) (q (w 0x89a253c20d094d 0x1a342b9474582ca 0x70431045738ade 0x1a3601886d68c43) (w 0x13f2242c2bf0909 0x122c26a44fd83fe 0xb0415f84888daf 0x68436b83ae8e8f))))) (q (q (q (q (w 0x121616084848daf 0x1afa3a4c38d0331 0xc404b46bf80e6 0x1d3625e832a8e97) (w 0x10523a7c2b905c5 0x38c18d475180d6 0xc6e21d834a81c7 0x10fa1a5c281070d)) (q (w 0x9dc3a7443b8d9e 0x8342f246cf8806 0xece14783b28e9f 0x11a4334c20d0cd1) (w 0x8d418b446988ea 0xcf217ec2f905fa 0x19c3a8475387ae 0xbe23aac41b0ea3))) (q (q (w 0x42c335475785e6 0xecc1ce466b841a 0x135417783b38732 0xbbe20d841d0882) (w 0xbaa082c1050291 0x2fa0a4c0bd0502 0x42c0ec40bf8502 0x764022818e8eb3)) (q (w 0x1a5a022c20d03ba 0x17fc1a641018202 0x17fe120834c831f 0xbf234bc4d50765) (w 0x17823adc41d096e 0xae42da475d82ca 0x10cc0a7475f8baa 0x5642ae4433811e)))) (q (q (q (w 0x6c06881470ec3 0x5b4114476382ba 0x1d9e0dd841a8ecb 0x4f609e81390e05) (w 0x1bc4285826b0a25 0xae4136859c8a17 0x146a378c2e105ca 0x562222c52b088a)) (q (w 0x13c20bbc17701c2 0xaec33b451b82ca 0x1c8e10387228e07 0x13ca383c7070ab5) (w 0x1b430344c5898a 0x39607281988ed3 0x85a0ccc26109b9 0x178421d8423028a))) (q (q (w 0x51603681f709f6 0x17323b5c06d0ac5 0x8dc0cd45618ac2 0x10340b286208337) (w 0x84c20381448edb 0x146e208851a828b 0x14023b7c189094d 0x16a2280c0af016a)) (q (w 0xfca3b8c5670382 0x1c420c47738592 0x984366407180de 0x1dd606d87148d9b) (w 0x1dde2c3810b0b99 0x1de62c2810b0b95 0x1ab23bdc26b0bd9 0x15a356c753026e)))))))) (q (q (q (q (q (q (q (w 0xa441d840098012 0x162403685b680af 0x162408585ce8763 0x39606580e48ea7) (w 0xc24327c5e50c9d 0x1bce379857c8efb 0x15a3bfc36b0bf5 0x17e426c827104e6)) (q (w 0xc242f2873b0cee 0x14c402f857c80af 0x1e0613b867280bf 0x193a005c00b0079) (w 0x15e42ca8309041a 0x147a01ec5910b32 0xd943564783809e 0x76e10681da8d5b))) (q (q (w 0x7620eec20d03b9 0x83430741d9841a 0x1a361b1868c8c1f 0x19ea302c4110c09) (w 0x102438042d585aa 0xb4e16986ce8cf7 0x1c92279c21109e5 0x83439946cf819a)) (q (w 0x17f610c85fc8e03 0x77a392c2190ed9 0x100422441df841a 0x188610786208893) (w 0x10ea333c2dd0ccd 0x83437f443b841a 0x1cce10e81b28dff 0x1812364c20d0d91)))) (q (q (q (w 0x102c16a46058422 0xb6616c870485ab 0x1882205c20d0eb1 0x100c26b4621881a) (w 0x199e10e866689af 0x1642382c26d04a5 0x1ac4307475985da 0x1e16032853c8edb)) (q (w 0x19f23c3c3410b75 0x1942d7409b8136 0xdb438b467d8a76 0x1c116478981ce) (w 0x1740ed400785f2 0xe412f422d83fa 0x1e2e09081548073 0x1cc639e87310a99))) (q (q (w 0xb4e16985e3042d 0x147a2f1c1cd0a3d 0x14c26d473d8166 0x1e3e02985488f1b) (w 0x15223c8c04d0a91 0x10743a34793814e 0x1e5e03985328f2b 0x147a3ccc3670d89)) (q (w 0x1e4605380b30f22 0x19ea3cdc0510a3d 0x122c20e84f1025e 0x72c0e382910912) (w 0x1794263877d0bf2 0x1cec33b827104e6 0x19ee1b7825e84e3 0x16423cec2df0535))))) (q (q (q (q (w 0x14ba138c78d04e2 0x9c23c6c0af014e 0x9c62cc85950f22 0x1312381c20d0e05) (w 0x72c3b244c58422 0x179423a834e8ecb 0x18661b18618869f 0x1c823c8c0af0a65)) (q (w 0xb742ce479f85da 0x168239fc73f0a9a 0x16923d0c55105ba 0x164a3d1c55505ba) (w 0xfdc2ca859b07ca 0xaa4163807a87cb 0x2ac02986710f4b 0x162a3d3c55f07b2))) (q (q (w 0x16aa3d4c54905ba 0x16323d5c55b05ba 0x14c16dc54905b6 0xb1415447a78f4e) (w 0x13b23d6c2db0156 0x13b618483f70bbe 0x13b41f282b30551 0xf962ca859b0752)) (q (w 0xf94276c2930b31 0x1e9c05585970b22 0xd6a1f2c2db0f5a 0xcd409b82a9058a) (w 0x2ac3d48367067a 0x1a3c39f433d87ca 0x169a19ec3e5067a 0xb742d1435b85ba)))) (q (q (q (w 0xd6c2ab42dd8aa6 0xf961fe825686b7 0x16c044842f06f5 0x14241a080a10036) (w 0x166c28f825f0556 0x98413e85930a92 0xfe41fb830907ca 0xa541e983dd07fa)) (q (w 0x95a044c5990156 0x2ac1fe808905d2 0x22619e85910b2a 0x12bc25c824d0b15) (w 0x1eac32183a905da 0x1e843d182dd06b6 0xf4c1ee87a70112 0x14c16d865d067a))) (q (q (w 0x3fa050c6a50113 0xd84055827b0526 0x2841e983dd0112 0x14c3d4805305b6) (w 0x14c3d486750113 0x2ac13d87a88143 0xa4c3bf40a18142 0x1ea404480a10156)) (q (w 0x404072408980a6 0xa5404480548143 0x24c15540e58156 0x12cc05582eb01ca) (w 0x4061ee82a88127 0x18aa126c0890ac9 0x14cc1d482030152 0xb141fc85970b36)))))) (q (q (q (q (q (w 0x1a6a16dc0ab058e 0xb6c16282dd87b2 0x13b414a851f0386 0x24c12684b30156) (w 0x9360c186108127 0x24c16dc32501c9 0xc96101866e8127 0x24e05582930125)) (q (w 0xb7416dc2db0965 0x6240e1865285bb 0x15e42b287830752 0xfe41fb85990b2e) (w 0xb6c1f080e50112 0x22417482a88113 0xb7416d80930156 0xf4c15440898b36))) (q (q (w 0x2ac0448093858a 0x226055829305b6 0x2242f040ab8bca 0x162c243858c81cb) (w 0x174216dc5490b26 0x1aca16ec4010806 0x28c28b433d841a 0xdee0e1841686b7)) (q (w 0x14c2a480a305b5 0xdec07f803c85b7 0x147c16d85650386 0xba414982950802) (w 0x15e416684ed041a 0xf3c1eb83db0b36 0x3fe04482b307fa 0x113a16dc0890ced)))) (q (q (q (w 0x1d3a1bdc08901b6 0x2242f543e58112 0xd6e04e835a87ef 0x14221fcc7870b79) (w 0x8e433c44178042 0x14e404e854e885f 0x1194045444f8f1a 0x7d40ed44658112)) (q (w 0x147c04d843108d6 0x5fc1678533052a 0x1634029854900da 0xa4c166409b8112) (w 0xb2c14d42cd8d36 0xe7c04d82cd076a 0x3fc0e881a5074a 0xa6e04484f08137))) (q (q (w 0xb3e29980a90a3d 0xd6c28c80a90a5d 0x10c6108874486b7 0x1702071c36d01c5) (w 0x36c2b843f987f2 0x22427b44878b8a 0x12ce0448620895f 0xa8a25cc1030e41)) (q (w 0x22423042a38112 0x1994107840d08c3 0xe940bf855f0aca 0xb341cf83b50b32) (w 0x26e07f809b0af2 0x23a045c0890115 0x224172408f8112 0xb3604482e081ff))))) (q (q (q (q (w 0x242046c0890119 0x22415240918112 0xb8604482e2854b 0x94a153c089054d) (w 0x22412842538112 0x956044825484a3 0x1382171c0890c95 0x2242f442e58112)) (q (w 0xf0e04483c289c3 0x1a1a21fc089087d 0x22427d44f18112 0xfee04483fa89ef) (w 0x181a0efc08903bd 0x2242f644fb8112 0x14be04486908a2f 0x17da1a4c0890691))) (q (q (w 0x2241cb45578112 0x128604484a0872f 0x1bfa2d3c0890e11 0x2242fc45df8112) (w 0x13ae04484ea8bc3 0x13a22f2c0890e01 0x22425344e98112 0x17a6044873a894f)) (q (w 0x19aa2f5c0890e85 0x22426b45ed8112 0x17de044875c89af 0x17f2231c08908c5) (w 0x22437845f98112 0x10ee044843a8bfb 0x1c920a2c0890289 0x22428d46078112)))) (q (q (q (w 0x1886044876e8a37 0x1df202bc08900ad 0x224219462b8112 0x190e04487048867) (w 0x193a01ec0890079 0x224262464b8112 0x9c60448270898b 0x1152327c0890ef5)) (q (w 0x2243b444558112 0x197604487028ca7 0x1572044c089069d 0xed41cf415782ae) (w 0x1ec158434f879e 0x134e26986ea80f7 0x302335c01f011d 0xb8201fc03f002e))) (q (q (w 0x22060c263056e 0x31c20c84290086 0x724015812f0616 0x19ac1bf8381033e) (w 0x13241138229011e 0x128c23f8437085a 0x29c31384dd0952 0xfc020400984d6)) (q (w 0x10e1ea84e2807f 0xfca053c0f70629 0x10dc21f419f87aa 0x10a631884f08833) (w 0x77a216c2110a35 0x34437444a38216 0x146e209858e8953 0x1e12313c40d0b31))))))) (q (q (q (q (q (q (w 0xb62205c5b10816 0xa4c313466b8932 0xacc16c451b8a36 0xf441ae83348c4f) (w 0x2ac0f646778b26 0x772343c51b03db 0x127429c41dd8c4a 0x17ba312c51b0afe)) (q (w 0x1a3e28d85ef8156 0x146c112469183de 0x1a9615982e0844b 0x13c2359c4c907f5) (w 0xbc048439b8736 0x9fc1b083868dd3 0xcb619683fa8de3 0x13d237fc4bd07f5))) (q (q (w 0x100e1a084030156 0x6c20aac0ed02a9 0x3fa27ac43f08ce 0xedc37e470184d6) (w 0x5c43c046fd819a 0x8140d3872c8e07 0x3d418941a787aa 0x1c160d582fc8627)) (q (w 0x972384c05b0549 0x8e4196425d8066 0x10a621483ea865b 0x99613482650911) (w 0x10a2134c51b0535 0xea4275429b83ee 0x13ae1b682708853 0x13c2392c15d03d9)))) (q (q (q (w 0xcba39dc51b09b6 0x7042c346ff8dfe 0x91e123831a8e7f 0x1d0e06483530c91) (w 0xeba3a2c18903bd 0x7dc14d83e70522 0xb8a1d7c0ab09ce 0x1d443b3474f8a36)) (q (w 0x146c22684fb08c2 0x91e09682468ebb 0x6f4012802b0eb9 0x89c114874f03e6) (w 0x1d9e28d80ab08ea 0x7aa329c20d0ca5 0x1e6a104c20900e6 0x136c17187698146))) (q (q (w 0xe62171c51b0a92 0x6c171476f899e 0x1d642c9477b80a6 0x199a3acc6ef06da) (w 0x6642c747698ed2 0x1da42c5829304b2 0x1dec28d84f7094a 0x6662ae85430a92)) (q (w 0x56e1ff81e502b5 0x146c26d82390dfd 0x40c0f182b10b1a 0x242c741e587fa) (w 0x94028851f09da 0xef428d84db05c6 0x7940a9815d0a92 0xdb41b185910b2a))))) (q (q (q (q (w 0x164c2c5815b0eb2 0x6d40cc86010cf6 0x14c3bd81930b2e 0x56e32385b88013) (w 0x14f20c9c1650ce5 0x5942e941998cb6 0xb8e28d866683cb 0x16f22a1c7070a9d)) (q (w 0x7b2285c50b0e3a 0x106410b460182ca 0x196e12b858a8c8f 0x1652053c237014d) (w 0x18ec2a446738e6e 0x18ec04284da8c77 0xe261b1838889b7 0xe220dbc009036d))) (q (q (w 0x5943bc431d863a 0x18ce1b786328713 0xcf2104c3d50411 0x1044218433d880e) (w 0xe0e16583828823 0x1c02218c2190c05 0x83424e4603881e 0xb9e10882e6893b)) (q (w 0x13aa31dc40d0ec9 0x10142fe44eb86c6 0x87610e84328bfb 0x185a10dc21b08c9) (w 0x83414d443387a2 0x115620984548537 0x1972232c41305b5 0x10340444617815e)))) (q (q (q (w 0x89e28d82268113 0x18aa206c3bd0f39 0xf743cc44098812 0x86610c837a8c57) (w 0xa6a1bdc4010851 0x103c327429b880e 0x84e10984648803 0x1512203c4130c2d)) (q (w 0x7ec373440f8382 0xa9c1ca872083f7 0x14b42388576854f 0x161a209c5c10baa) (w 0xf0a214c51d039a 0x11f42ad41c38386 0xfb2238c54d0a8e 0x17c04643ed87e2))) (q (q (w 0x1064046405f8bca 0x103e207855887e3 0x174220cc73f0ac5 0x174223ec5710382) (w 0x14762d485bf0802 0x140a2a2c1c10679 0x11c6238855502e2 0x190429882030b11)) (q (w 0x20603f80808a07 0x143a23bc1f708ed 0x14062808539015a 0x1d1a0bcc1790639) (w 0x3fe16680ff04ce 0x76400981270221 0x7342ac412783b6 0x19842e642cd8a32)))))) (q (q (q (q (q (w 0x8e4129431d8ade 0x179616585328a33 0x10ea30bc09d0a65 0x1dac2b446418216) (w 0x9be13784e48c9f 0x4dc004c00903cd 0xee41ea820707e6 0xfb61ea83ed019a)) (q (w 0x81c0f5805300f9 0xb2c16283d5026e 0x3ac0db44e587da 0x197606483c98792) (w 0x139439783ef0c36 0xf543448207019a 0xd4408c833a89cb 0x454004411987aa))) (q (q (w 0x33439783ff06e2 0x139408c820707aa 0x6d404a81528013 0x79c03e83ff06e2) (w 0x2409d813703d6 0xb2c162811909ca 0x261ea820707da 0xa542a4835b0ccd)) (q (w 0x162c28d855d00a6 0x139400483ff06da 0x261f682cb07aa 0x1af4021838b0cb9) (w 0x81c1ea80090d9e 0x1c17b40098abe 0x1940fa843a800f 0x1b54082841a8087)))) (q (q (q (w 0xca203ec1bb037a 0xbe204ac23d048a 0x138a078c0f701e2 0xbb42c040f7879e) (w 0xdc07c41058b06 0x3e60858430806f 0x8ea08cc6b30701 0x4be120812f091a)) (q (w 0x16f42dd815b0dc9 0x6d628281ec8277 0x15fc2de85f70b81 0x15440a285ae83d7) (w 0xfdc1bb829a8477 0x8442f4423d81ca 0xbde05e874a848b 0xbe6099813d09a5))) (q (q (w 0xd4638781510cf5 0xdc620282b907ed 0xe441c0c4d5075d 0x7e4195852f0916) (w 0x10942f584bd0682 0x8340fb8403087e 0x8342458380875f 0x6ec0c081ae8703)) (q (w 0x83421f84670303 0x8b403682c287db 0x12240c4866904e6 0x109424583810936) (w 0x90c0fb820d087e 0xdf2116c3ed0536 0x14bc1d783910336 0x12f426481f90656))))) (q (q (q (q (w 0xa4421f84250bd6 0x90c10681f70806 0x1a820cdc3410536 0x6f4121819b046e) (w 0x132411184d706fa 0xa4421f847f0bd6 0xa6c10681f70806 0x1dfc2d4419b8682)) (q (w 0x7e6248832704a2 0x19e414f80470515 0xc2c2e381f9073a 0x12f427b8489046a) (w 0xb7427884cd0bd6 0x7dc201829106e6 0x161c1a0829b041a 0xbb418a41f9892a))) (q (q (w 0xde40fc822b047e 0x122c14d85eb097a 0xdcc16e83410702 0x7e60b7816b0b0e) (w 0x9942ac86330b51 0x19a40fc8349045a 0xe042ae81030312 0x5740b283af0916)) (q (w 0xb7421f84250336 0x7dc201829106e6 0x17341a0829b041a 0x10fc23381810b0e) (w 0x161c106837305ba 0xdd41bb84a08303 0x7e616482ac8337 0x145c15a82670911)))) (q (q (q (w 0x13dc25280c105b6 0x5840e481ec8183 0x7b628d84c48393 0xaa2034c06909f5) (w 0x2342eb849f0d4a 0x13ea115c2b100b6 0x6c129422d8a36 0x7dc21d425184c2)) (q (w 0x146c27b42658a36 0xa2e28d843a84cf 0x17ba0efc51b03bd 0x122c27e84030342) (w 0x13f40e085ee8343 0x8de11b8312853f 0x9d4063848505b5 0x11d4369863b02d2))) (q (q (w 0x146c1fd41698156 0x17bc0ea846084eb 0x2420eac51b09f6 0xa241ce409180da) (w 0x130420a8481030a 0xdd41a6818f097e 0x44002812d01ea 0x1c540a78463046a)) (q (w 0xfec2fa843f08a6 0x1bfc12084f1099a 0x7f4274401185da 0x9061d48402830b) (w 0xa260b880a501c9 0x10ba161c51b0155 0x50c0ec42db85da 0x14ba16ec18908f6))))))))) (q (q (q (q (q (q (q (q (w 0x1a8c3a2430b8312 0xc5634585968627 0x165a193c3db0b2d 0x109c2c54349874a) (w 0x3de07b8596869b 0x1c421bbc4970b2d 0x11340ec43798282 0xe9634a85968723)) (q (w 0x19fa048c02f0121 0xe842cb43af8136 0xa8c27386a68743 0x2ae28d80ab094e) (w 0xa8e227829506b5 0xd6e28d802f07e1 0xc6a08cc51b0231 0x1c7c2e5431b825a))) (q (q (w 0x6240dd812687b7 0x624230412781e6 0x162a106c51b041a 0xbc2c543ed882e) (w 0xf642cb43f18a92 0x6460c8859687b3 0x165a1cfc39f0b2d 0xf5c2cb43a38746)) (q (w 0x8a628d822887af 0x165a0cbc38d032d 0xed42cb43cf879e 0xf1628d83c4876b) (w 0xf021dfc51b077d 0x146c1bf43c18a36 0xfae28d83ea86ff 0xf9a1bec51b06f9)))) (q (q (q (w 0x146c17043e78a36 0xfa628d83e885c3 0x165a1fdc51b0c3d 0xe341dc44058ce2) (w 0x105e2af85968773 0xf0a213c51b08c1 0x146c21f43c38a36 0x10ee28d84ae885f)) (q (w 0xa8221fc51b09e1 0x146c1f242a18a36 0x71628d81c487cb 0x145a16bc2d70b2d) (w 0x146c306444d8a36 0x120628d855688c3 0x177a1cbc51b072d 0x1c6c2cb44898a36))) (q (q (w 0xfde28d83f6891b 0x165a24ac38d0d9d 0x1a6c2cb44978df6 0x12861c6872e8937) (w 0x165a1abc38d06ad 0x146c2f641a5834a 0x118e28d8462894f 0x17e2257c51b09e5)) (q (w 0x1ab42cb44bf8a36 0x131628d86208983 0xf202bc51b00ad 0x146c325403d8a36) (w 0x9c628d82708993 0x282266c51b0ca5 0x26c2cb40a1871a 0x86628d82188137))))) (q (q (q (q (w 0x1d121a7c34f0b2d 0x146c27a44d38a36 0x127628d849c89af 0xcb2271c51b0dfd) (w 0x146c275432d8a36 0x68e1c681a289cb 0x7ea1c6c51b0735 0x146c02141fb8a36)) (q (w 0xe6e28d84768087 0x128a137c51b04dd 0x146c0e144778a36 0x128e28d86468387) (w 0xc7207fc51b01fd 0x146c392431d8a36 0x72628d81c889d7 0x1802278c51b0c81))) (q (q (w 0x146c0da44f38a36 0x8f628d823c836b 0xe02060c51b0181 0x146c11543818a36) (w 0x1a628d80688457 0xa7a0d0c51b0341 0x146c0b4429f8a36 0x4628d801082d3)) (q (w 0x165a189c51b0625 0x14fc2c243af875e 0x13de0fa868e89eb 0x4ea153c239054d) (w 0xb0c273413b8e6a 0xaf4335826689f7 0x2a434744fd89b6 0x13f42cd4505837e)))) (q (q (q (w 0x14143c1451787aa 0x83c3cb81e703de 0x109a0f3c0530aca 0x14160bf8783037e) (w 0x14c2b2820f03ce 0x126425e82a683cf 0x6fc1338275084e 0x40c0f183490f06)) (q (w 0x18e42c5805b03ce 0x83c21086ef0b26 0x164c28b80530aca 0x18e421086ef0b16) (w 0xbaa0f3c05b0f2e 0x163c36e80b904a2 0x13f434082b30a66 0x16205cc23905b2))) (q (q (w 0x94c05882290076 0x10842c5801b0dea 0x142201dc04f0a3e 0x26405b858f0bfa) (w 0x6fc01d80970dbe 0x83c0f3804f0a3e 0xee1ea859b0842 0x43c0de80d50359)) (q (w 0xe3c1c984e30d6e 0xa841f48345075a 0xaf4031806107d6 0x2e401d85330406) (w 0x7440a083d50b36 0x127c215847503ce 0x126424882c309ce 0x83c21d862304ce)))))) (q (q (q (q (q (w 0x10842c58239053a 0xdb433183048077 0xbb43c18591037e 0xec0d1810309c6) (w 0x188c0d481e70472 0x83c210858b0876 0xec03c858c8077 0xc9c28283488077)) (q (w 0x164a01dc20f0076 0x1a3a01dc03b0dde 0xec37c4059837e 0x18e1e781a48077) (w 0x147a05cc4450d0d 0x109a06ac04f037e 0x182406a85790312 0x1d3206ac03b00a6))) (q (q (w 0xf9a087c27505da 0xd620d6c3a903ee 0x4dc199812107aa 0x1fe03f808283a3) (w 0xdf2041c3d30b19 0x1a5a053c37f014e 0x1dd42b141e78916 0xeca101c5830b02)) (q (w 0x10042bd425189a2 0x11da129c5850afe 0x2ec222429d8312 0xa9e0bf83a08177) (w 0xfda15ec2c70135 0x86a16cc57f0de6 0x152415180db0cca 0x1e402d85910aba)))) (q (q (q (w 0xb5c20280f70c6a 0x69210dc2c90352 0xf4c0d4821b0e46 0x86c1da839e8437) (w 0x2bc232421b87a6 0x83c15985330b1e 0x1312151c2c9058a 0x7bc2bc82af00b6)) (q (w 0xd4c15183f30e46 0x1c8a10dc3d30436 0x81c25042a387aa 0x2b428442af819a) (w 0x15e403284f0815b 0x15742c686770a66 0xd4c280844f0d1a 0x4cc105820703de))) (q (q (w 0x14cc14080ac8667 0x82c09c8333063e 0x2b610d83530192 0x2a41d385e507e9) (w 0xa5428f820f0786 0x2b605683530b32 0xddc1f983610135 0x13c39e431f879e)) (q (w 0x2b42c787930667 0x2bc2bf40ad8cca 0x129c20540af8a62 0xebc0c484c50e1a) (w 0x15742178425015e 0xd4c28086f10d1a 0x82c0f7820f0436 0x2b410381330272))))) (q (q (q (q (w 0x4e614c82ce815f 0x82c09c80af089d 0x1e442c740af815a 0x162c25c813e8273) (w 0x12f40be86f1002e 0x2d417682750a12 0x19cc33b858f0b22 0xd4c24b83730b1a)) (q (w 0x2b4057820f0272 0x5e05682930436 0xbb421d81890edd 0x19cc33b85910af2) (w 0xe9c107835306e6 0xb2c056c2a307ea 0x2be1058353092e 0x82c1a980ad092d))) (q (q (w 0x9841fb858e815b 0x11942c741398566 0x2bc05682b30547 0xa8a056c017041e) (w 0xee41fa82b30596 0x83c00b8353019a 0x171a056c0ad0416 0xc7a057c58701f2)) (q (w 0x82c05682a38436 0x83c21340ad86a6 0xb6410683ce8417 0x30c0be838704c2) (w 0x2b400b821b06a6 0xa541ea83fd041e 0x15ea061c665009e 0x2e20bec53509ee)))) (q (q (q (w 0x2e610781a902ba 0x15f434387630a31 0x10bc23386c90362 0x11141078275091e) (w 0x31216cc2610352 0xe1c16c817d04f6 0x5c10d83530172 0xf541fe820f015a)) (q (w 0x6a40618445079e 0x12740fa84688173 0x16c429e858300ca 0x30c22280b9018b) (w 0x2b400b821b0352 0x2e61e883cf07aa 0x1182061c3d50af1 0x7d423d85370ec6))) (q (q (w 0x1a3c343817d08ce 0x86c332820f085e 0xf541fe80ad002e 0x1db20bec0c3079e) (w 0x10bc02d873108a6 0x5740ba855d053a 0x187422f427b841e 0x4fa16cc05b0e62)) (q (w 0x103a00cc01906a2 0x108c311847b00be 0x6c237846d01a2 0x4cc26586690dd6) (w 0x1574210801903de 0x5f437882d9053a 0x9ec3a1838704c2 0x86c1a981a90186))))))) (q (q (q (q (q (q (w 0xff410780ad002e 0x6605c83cf07aa 0x86c00c86570189 0xf3c1ea80ad002e) (w 0x7d4262401987a2 0x14f42c1806500bf 0xf54056821b0b62 0x14da05cc3d1079e)) (q (w 0x76417681f50e42 0x134c21284bd0cfa 0x624107842f04ea 0xfd431f81388187) (w 0xbe408180c3078e 0x5c10d80c902aa 0x6439b820f015a 0xe1c05c81a9079e))) (q (q (w 0x30e1fe8353070a 0x10ec33e84b10ee9 0xc1c061855d053a 0x83c056821b070a) (w 0xf3c00c873707fa 0x118a061c0b906a6 0xa74085867d01b6 0x30c0ae81750aba)) (q (w 0x1cdc10780ad0436 0x6605c83cf0032 0x134425b87050765 0x6ec0de843d083a) (w 0xf5400c85788173 0x30e0b0875a8033 0x4540aa40c581b6 0x157209cc0c906c6)))) (q (q (q (w 0x1a1c2758139018a 0x12c409281a906e6 0x60c05c820f0876 0x81c39683a70732) (w 0x4941f183730af2 0x133c258801706a6 0x164a062c20f0876 0x1c341de80c505da)) (q (w 0xabc20c8690818b 0x164209cc353092a 0x5c0d48139018a 0x14ea062c019041e) (w 0x2e202fc67d00be 0x1940818337042a 0x127433481d90382 0x4941f1837303ea))) (q (q (w 0x109423f8189002e 0x10ec26784b1085e 0x2b4062805f041e 0xbb429e41398436) (w 0xe9c3868198827f 0x2e20bac35307de 0x1a3c19b81c1027e 0x4e40ba81ef0266)) (q (w 0x10ec25884cf00be 0xf8c1b980c50312 0x83c0568017024a 0x125202fc21b0032) (w 0x10d431240ad8e6e 0x83c0e0868e818b 0x4f409cc599024b 0x6400b80ad03de))))) (q (q (q (q (w 0x11e4112401980be 0x69202fc1c10782 0x199434740ad8352 0x641078017069e) (w 0x5c0f782a2802f 0x163a00bc01906a6 0x27c29940198f26 0x2742f2409f8b1e)) (q (w 0xa9a04ec44f0a92 0x2d42c7413d874e 0x7cc17740b58a12 0x5d60e08224827f) (w 0x43a0bec4fb0cdd 0xc441e041838682 0x81e16382ac8333 0x1612107c26106fd))) (q (q (w 0x3340cb421589e6 0x68e0d181e9023e 0x86e2aa840f09e5 0x16442c980db0901) (w 0xa4436b427b8aca 0x100c0be868f04d2 0xa8e0fb817482fb 0x7dc19e81270d69)) (q (w 0x44e0948112854f 0xaa2156c36508bd 0x77404542af85a2 0x1524051851e8117) (w 0xb662f8847083bb 0x1072045c06d0115 0x1a3c0e4815f033a 0x6fc2d380c1084e)))) (q (q (q (w 0xa8c2c240b38166 0x6762e985710ba2 0x11d4208847d0d1d 0x15920e4c2110586) (w 0x1052108c4f30cca 0x6c2151c02d004e 0x8442b8848708fa 0xefa108c43b0c46)) (q (w 0x10342b142ef861e 0x8b626d822c85f3 0x1dfa133c4db04cd 0x13d4347430f852e) (w 0x3cc022431f89b6 0x11fc21283fb044a 0x136c02c404589b6 0xb0e26d82c280b3))) (q (q (w 0x1d2a1a8c4db08c9 0x7dc2e94353816e 0x53626d814c86b3 0x53a0a5c4db0295) (w 0x136c114414f89b6 0x89e26d82268453 0x232047c4db011d 0x136c0d7408d89b6)) (q (w 0x6c626d81b0835f 0x6ca112c4db0449 0x136c3a741b389b6 0xe1626d84e086fb) (w 0xf0a1c7c4db0925 0x136c217439389b6 0xebe26d843a8743 0x9d21dac4db087d)))))) (q (q (q (q (q (w 0x136c150427589b6 0xee626d863c8543 0x11321dfc4db0da5 0x136c24043c189b6) (w 0xe5e26d83968787 0x17821fac4db07ed 0x136c27443f789b6 0x100e26d85e887f7)) (q (w 0x118a134c4db04d1 0x136c02b440b89b6 0x102626d840880af 0x1002213c4db0991) (w 0x136c22a440189b6 0x22626d80888857 0x1892217c4db0d0d 0x136c26b443b89b6))) (q (q (w 0x113626d875c887f 0x18ea1bdc4db06f5 0x136c3b3445589b6 0x118e26d84e288c3) (w 0xe32196c4db0659 0x136c28e438d89b6 0x11a626d868e88cb 0x128a0e1c4db0385)) (q (w 0x136c18e446d89b6 0x1f626d807c863b 0x6d2237c4db09e5 0x136c11e41b589b6) (w 0x30626d80c0847b 0x8aa08cc4db0231 0x136c034422b89b6 0x2ae26d80aa80d3)))) (q (q (q (w 0x42048c4db0121 0x136c0b4401189b6 0xd6e26d835a82d3 0x7520d0c4db0341) (w 0x136c12041d589b6 0xa7e26d829e8483 0x86a13dc4db04f5 0x136c02f421b89b6)) (q (w 0x5d626d817480bf 0x6120c1c4db0305 0x136c129418589b6 0xdc626d837084a7) (w 0x43a238c4db0dd1 0x136c32a410f89b6 0x85626d821488f3 0x3120bec4db02f9))) (q (q (w 0x136c04540c589b6 0x2ce26d80b28117 0x8420cec4db0339 0x4f4105421189b6) (w 0x75c0a5413d8726 0x57413441d7844e 0x120606480ec844f 0x15bc2c185450b99)) (q (w 0x9841fa448f8b9e 0xce41fe833a8927 0x58c010814a8673 0x1c542fa82748043) (w 0x12561c5855c8677 0x10bc10081cb0835 0xb0c23a83bf04d2 0x76400981da8403))))) (q (q (q (q (w 0x17d426780b883b7 0xebc21782ed03e6 0x12cc072826904ea 0x46c15644978b96) (w 0xe8c1e383ba8947 0xbfc09080cd032a 0x69403183fd07ae 0xebc31181b2832b)) (q (w 0xc1406885790312 0xab409143a386da 0x22a156c1a90746 0x14c2a4805103ba) (w 0xf442c6859b03ee 0x48c1b286c507ba 0x40c15685650e56 0x130408e408b8af2))) (q (q (w 0x22c0ca872b0246 0x6561a685948117 0x6c02881dd0439 0x157438784df01a2) (w 0x114c1d0421d8e56 0xf2c0db42ad829e 0xc14181835f0642 0xe8c06882ac8747)) (q (w 0x1cac2ae821d07e2 0x40c06480530a92 0x1a4c045421d8116 0x87610e872b023e) (w 0xf5439b84a30df9 0x3a438b4205840a 0xab608d83650866 0xdb41ea838b0bf5)))) (q (q (q (w 0x32c10282ad023e 0x32e04580cd043a 0x32407483210605 0x8161b6835f023e) (w 0xc1408a80fd019d 0x22c07ec45f05fe 0x812156c0cb043a 0xab610e82ad06ca)) (q (w 0x16c0cf82b30549 0x7a424c82390266 0xdb4133858b023e 0x3f42c9871306d6) (w 0x1cdc1a781970946 0xf5410e858d055a 0x8aa0cbc0cb0116 0x165404f802f04d6))) (q (q (w 0xd7c0fc858b0aba 0x15241ea836b06da 0x24c07e858f00f2 0x87404580cb032e) (w 0x32e221808a813f 0x64619381910691 0x118c31183950365 0x8e40c882a1075e)) (q (w 0x3440a8825f0b16 0x3f422f83050b26 0x159404581030946 0x16342c782b9043a) (w 0x32e04f859b0196 0x87407ec29500a9 0x117a065c0cb010a 0x22c06585490076)))))))) (q (q (q (q (q (q (q (w 0x11c42a440cb843a 0xcb402d86390846 0x15742c581a304ce 0x5462cd85930682) (w 0xc0c0a883c7073d 0x47c2ca80c901d2 0xd941b6835f040a 0x27c06583fd06d6)) (q (w 0x22e081808b043a 0x188c04fc0db0365 0xd0419640cb875e 0xd8c2c9858b0b2a) (w 0x32c2ae86ef06de 0x3a61fe82b10b1a 0xdbc389809b033d 0xac40f086ef0c6a))) (q (q (w 0x5fc0f180e90b36 0x105c2b283fd0692 0x3a6081808b0b22 0x5fc07480cb0ab9) (w 0x164420b83490aca 0x1652074c3fd0116 0x43a0a8c35d02ca 0x5442c9827b0022)) (q (w 0x36c20581a907c6 0x162a008c5910aba 0xcbc2ca824f06c2 0x164c13d82ed0306) (w 0x5442c88275097a 0x86420580110b36 0x164408181a901b6 0x46074855d0116)))) (q (q (q (w 0x5940a5805307e1 0x37606e835d0b2a 0x152402d861706b5 0x163403c82b100ee) (w 0x16541b0858b0472 0x164c1768183065e 0x18a41fe859b01ba 0x43e2c88275097a)) (q (w 0x4cc30983c90941 0xff406680c9026e 0x15740088565021e 0x43e081808b01d2) (w 0x159408780dd023d 0x157413a86290022 0x182c2c740118206 0x1dc049809d0566))) (q (q (w 0x163403c82b10552 0x118c252859b0472 0x165417682670306 0xdbc1b185930b16) (w 0x40c07480110dde 0x461fe808b0b22 0xb242c787910c15 0xfcc2c682b3058a)) (q (w 0x127c231859b0472 0x40c1f282ed0306 0x15e41fe808b0b22 0x16542c9836f0b16) (w 0x48409983630e26 0x163a04ec01106d2 0xfcc0fa84e50bca 0x10942cd81d9069e))))) (q (q (q (q (w 0xd240bf83a10a5e 0x4cc04e81a507fa 0xda41b181210e26 0x442bc83fd0206) (w 0x1794021858c813b 0xfcc138858f0126 0x5fc297859b069e 0x3762bc81a50692)) (q (w 0x6c1f8804d0015 0x18140a585090132 0x1d240dc81650042 0x624065400b8b16) (w 0x11d4314800b0aca 0x3ac06e83e504ea 0x4d409981310b2a 0xd9c19880cd0192))) (q (q (w 0x1574091811d0c6e 0xff40088579013a 0x2e04585910206 0x1e7c2c6401187fe) (w 0x861ef83e10b26 0x136029830b0ac9 0x15e4124855d07e2 0x16543788508813b)) (q (w 0x52c0ae816502c6 0x1522065c25f0036 0x8642b280530122 0xf742cd858d013a) (w 0x842bc812307a2 0x18a425e80cb0b16 0x74413382750846 0x157400581030022)))) (q (q (q (w 0x48a008c08b0b22 0x2c1ff83d7064e 0xdf42a440118022 0x2461eb861a8043) (w 0x10842a480a50041 0x442c580350a12 0x276008858b0cf6 0x162c04e801b0cf5)) (q (w 0x1aec2cd409d8022 0x15e4036828b03ee 0x12f43cf85930236 0x44005810304ea) (w 0x16340458591013a 0x3360d480fc8197 0x105c07e40dd810a 0x3a6042806d0af2))) (q (q (w 0x7dc1a483cf0b35 0x15e40ef828b02fe 0x3a406e8565082e 0x32e065858d0206) (w 0x1a406ec0010181 0x15e2034c58d013a 0x1a42c740e9899a 0x27401580250196)) (q (w 0x48424086d8804b 0x32e01d801080d3 0x1a4075c3d70349 0x32c04580110016) (w 0x942a4801b00a6 0x6cc06f80dc8197 0x19429986dd0b1e 0x62402d800d00de)))))) (q (q (q (q (q (w 0x15e4029856509a6 0x188c3cf85930236 0x32c13a83af097a 0x27408180250a92) (w 0x163400d808b0b22 0x26435840258022 0x1a426980ea80cb 0x19402d80730af2)) (q (w 0x22c00581030aca 0x14c00880250036 0x19402782ce80cb 0x3f400c4065804a) (w 0x164c313807e80df 0x45c08a81350266 0x1fe2c6809d0022 0x7bc2cd82cb0101))) (q (q (w 0x2062bc828b03ee 0x105c377879f0b25 0x1fc067804b0102 0x1bc0bb81dd0c2e) (w 0x99c13a8499097a 0x27400581030032 0x442c6808b0b22 0x21c28485490132)) (q (w 0x940328549003e 0x166a012c01b013a 0x15e400c809304ca 0x6410386168097) (w 0x12e2a480870096 0x196158805b0459 0xf84154406f87c2 0x40c025806e80ff)))) (q (q (q (w 0xfa037c0250a92 0x1441e0869f04c2 0x48432c86d900d2 0x6c03282df07ba) (w 0x152400f85090096 0x2c008809d004a 0xfe03781030116 0x1652025c7a50561)) (q (w 0x164c32c81830696 0x12c1ec81d107ba 0xfc2c780930b36 0x7c28485910206) (w 0x94037809d0a92 0xa2a01fc08b0016 0x16c03a853303ea 0x15e408180658562))) (q (q (w 0x1be012803f00f2 0x6c1ee805300d1 0x44012803f00f2 0x96037808b0016) (w 0x1d414581fd0a65 0x614276403f80b6 0xf6415982c70a66 0x166c01f82b10556)) (q (w 0x1e42bc81030126 0xa141a982d080df 0x60c01f85950556 0xf4c2c986590b36) (w 0x40c1ec81d107ba 0x15e42c8809d0492 0x22c005801100f2 0x1e42bc806500de))))) (q (q (q (q (w 0xb2403d403f8206 0x1e4c04640658552 0x99c21182b100b6 0x12c2c78549004a) (w 0x13742c7404b807e 0xe1c32482610526 0x129406481830b2a 0x4842c986590b36)) (q (w 0x7441ee83d304ce 0x2c081804b07b2 0xfc2a4808b0b22 0xac403b82ae8097) (w 0xdf2037c2df07c2 0x1bc03f82c9089e 0xfc2a4802505be 0x185c046406f8096))) (q (q (w 0x163c10382b100b6 0x94133842300de 0x12c1f0803f0a92 0xec3c98020807f) (w 0x1e3a025c011004a 0x99c211802508e6 0xfc2c6804b0af2 0x190c37a854880df)) (q (w 0x1a415c82390d32 0x18c1eb859b0b26 0x94005806f034a 0x15e413384990922) (w 0x4401f858d0096 0x85a037c08b013a 0x3b203bc5490f26 0x564029804101f6)))) (q (q (q (w 0x142437a815d016e 0xcfc135826f06fe 0x10cc19a85950506 0x10616f824907a2) (w 0x14cc020804d0b35 0x1e7c2c980770086 0x108c26384bd00de 0x15e413382c304ea)) (q (w 0x27400581030096 0x1634012808b0b22 0x1512020c011007e 0x1be43c185990162) (w 0x152417b85090526 0x7dc145805b00da 0x3f2025c2c308ea 0x164c3cf84170076))) (q (q (w 0x12f42c681030dde 0xfc020858f04ea 0x22c2c8809d0022 0xa64140803c809b) (w 0xa2c17585090442 0x1b404c81dd014a 0x99c2118549042e 0x1994106403d8af2)) (q (w 0xa4c1bb86f900df 0x12c2cd82cb007a 0x1342bc80430a66 0xfc2c680410b1e) (w 0x22c0058011004a 0x127c301400b8206 0x9615980888023 0x157201ec72b0ab9))))))) (q (q (q (q (q (q (w 0x3bc0b9403f85c6 0x12cc30881f103e6 0x3440d9404182ea 0x13636c855c8097) (w 0x28c03bc2950a3d 0x1fe00c807b8a92 0xb3c040c2c70555 0x2a403b4087809e)) (q (w 0x21c03a808b8a66 0x276199858e810f 0x1312043c07f010e 0x129c2c940a38a06) (w 0x166c19c818903ee 0x147a052c00b0af2 0x2c628482950162 0x1a342ae40c9813a))) (q (q (w 0x26404d82ea8197 0x14cc1c1859a8133 0x166422280a9070a 0x147c149809900a6) (w 0x29204cc41f052a 0xe7c2ae84f906aa 0xe9c1fe836d06ca 0x15942c881c30bf6)) (q (w 0x16542f180530812 0xa0414982e909da 0x21c14a851f0132 0x1752043c0c9013a) (w 0x21c03d40998302 0x2960a9855c80f7 0x1ee043807b0031 0x1572043c0350ab9)))) (q (q (q (w 0xe1409e40a982f6 0x1644276845f07fa 0x15740b28053097e 0x147c0df85950076) (w 0x166c36f801b0df2 0xa54167800b0412 0x166a06ec07f00f6 0xaf42cc8445070a)) (q (w 0x52414982cf0596 0x1fc02980b1052a 0x1afc06440b181ba 0x22c03d807f0162) (w 0x163203dc07f013a 0xec2ae807f8166 0x14c2b2804f0a3e 0x1cc37b86bf0b16))) (q (q (w 0x6fc21f40738b1e 0x15742c8878301b6 0x22e2b284210e22 0x1fe342807f0f05) (w 0x166c0fb80590f05 0x42c2ca8593066e 0x1ec25f821902ca 0x1fa04ec5910016)) (q (w 0x162c2bc809d0036 0x16541af845e80ff 0x1ec2ae807f0802 0x2dc045858b0aca) (w 0x12a40d8407f80a6 0xe840df85a708ce 0x1fc02780310a3e 0x14c2c785650016))))) (q (q (q (q (w 0x1004294403180e6 0x1ec14b86e30a42 0xae01586d080e7 0x1fe1e0862d084d) (w 0xe00180050785 0x16009801508c5 0xd42009c1f700b1 0xb2429c4015804a)) (q (w 0x22e0bc855c804b 0x276364821f024d 0x11ea050c0a10f11 0x2c618383c50bce) (w 0x1564207842b0aa9 0x168420085c48167 0x32613983c0816f 0x16dc28682890af9))) (q (q (w 0x11d415340dd8a9a 0x3b61da846b0586 0x7dc0be40fb8bee 0x156c2a1823c81fb) (w 0x10bc32b856e821f 0xefc36a411588c6 0x53c1c4814c822f 0xfd412582a48237)) (q (w 0x1060c48040823b 0x47e2b585450b81 0x4862c384290709 0x48e2c6807b01d1) (w 0x16a42b385450b55 0xe142c441278af6 0xe2098c5870832 0x1cac01cc25704fe)))) (q (q (q (w 0x1b0406880b08267 0x7dc23440b18e1e 0x4de385855c826b 0x75209ec01b04bd) (w 0xb04170414d8382 0x107407f414f84c6 0x1d4408b80e482a3 0xdf401780290b56)) (q (w 0x54e1d0847f022f 0x56607284b30aed 0xd6a0bbc26d0781 0x1d44116415382a6) (w 0x72c01481f30836 0x11bc1be842d038e 0x5ee135824482f3 0x5f61b286150245))) (q (q (w 0x2140bfc3d300c9 0x4820c2c1230303 0x2140bf858900a2 0x7dc08b828a8243) (w 0x54c2d185ab0216 0x1cac2ae82c308ea 0x5f40bf81210b32 0x5ca08bc0850246)) (q (w 0x3cc0dd810902ee 0x7dc19e84a70a5e 0x16fc2ea818908c2 0x49c1b985870aea) (w 0x5f41618475091e 0x1042bb4121822e 0x7ec0e581728083 0x1041d4833d077e)))))) (q (q (q (q (q (w 0x139c23a817705c6 0x5641d786230586 0x123c0908131023e 0x48c042817f024e) (w 0x45c161847506e6 0xdb4050404182fa 0x44225814a8143 0x17442b0802f02ca)) (q (w 0xbe2ae85a90b7e 0x15ec2bf817b0b09 0xb8c0bc85a4822f 0x2842ae802f022e) (w 0x752017c04102fa 0x286200857108fa 0x2843b886c90acd 0x1b22050c3af0c46))) (q (q (w 0x94c050856b086a 0x10401783af0c46 0xdb42ae402f80f6 0x28608481d88083) (w 0x214017836b0265 0x4ac1d58236822f 0x12cc0ba8393084e 0x15fc2b184190782)) (q (w 0x704058411f85ea 0x11fc08b811f0aca 0xbc1b985990742 0xbe03d802f0efe) (w 0x48c04283d900c9 0xbc09183d90936 0xdf4015822c805f 0x15e419e859a8057)))) (q (q (q (w 0xa5428f81cd00cb 0x16640c282c308ea 0x1d4436a402f805e 0xba046c08d03ae) (w 0x70404c402f80f6 0xbe42bf40b188fa 0x10342d641178b0e 0x99c21185dd0b6a)) (q (w 0x47c327822c823f 0x5342cc4117822e 0x45e0c08579022e 0x47e0c481c1035d) (w 0x15b2090c67b0ab9 0x48e1d78623023e 0x4ce2c4838f0af9 0x158c20c8199053d))) (q (q (w 0x15ec1d480ff081a 0x127c2c385890b02 0xbc08b82c309b2 0x72c160831a8297) (w 0xb8c076414d87ce 0xee20a9c5d50aea 0x36c0b9841b0ea2 0x7c40f980df01de)) (q (w 0x15dc0c481750c22 0x72c18d41738b92 0xcf41df817787ce 0x5cc1d4814f03ee) (w 0x1e74093815302b2 0x127c23a83730296 0x99c21182c309ce 0xc8c08b83af0c46))))) (q (q (q (q (w 0x72c1234127805e 0x3941df83e907ce 0x17041d481f7067a 0x49c0a5c57f0b7e) (w 0x45c161847509ce 0x2aa093c3730646 0x17542da875f00da 0xa6c15981008157)) (q (w 0x2ac1ee8335067e 0x2ae2c385d503ee 0x16da080c40d0261 0x534109414f899a) (w 0x7dc072833d077e 0x139c23a814f0752 0x2742bb414d8586 0xcd40ac833f035a))) (q (q (w 0xf74315840d0282 0xc8c0558101029a 0xebc31182c309ce 0x139c0a583a1084a) (w 0xc8c08b82c308ea 0x276093835d06e6 0x16242c083a907ed 0x15d2055c5870b0a)) (q (w 0x4062e880fb04e2 0xbc055859b081a 0x49e08b8323013a 0x11a409183f708f9) (w 0x40409383a903ee 0x45c01780ab0b36 0x148a080c09d0646 0x11a42b581cd00a2)))) (q (q (q (w 0xea418481f700be 0x16fc2dc85bd0b82 0xbc04e81010afe 0x5a413c405f822e) (w 0x8041bd83f50686 0x115c241848501fe 0x27622c845b08ba 0x634080c1a90261)) (q (w 0xbbc1cc8049013a 0x129426c84cf077e 0xb0c1d7837308fe 0xe841d48267072e) (w 0x16242c081050156 0x82a024c5870b06 0x10342bb81890382 0x17c024809d8baa))) (q (q (w 0xcaa055c02f022e 0x5da093c109068a 0x11a427382c1038e 0x7dc16180e50426) (w 0x52e17785f28263 0x71c0e581fb0ada 0x139c16082bf0382 0x84c234813109b2)) (q (w 0x10341d481f70586 0x1241b980ab0b32 0x2ae017811700be 0xd04098c6830e8d) (w 0x17342e8866f0342 0xb0c27384c70b8e 0x54e0cd85ca829b 0x54c120814b0b89)))))))))) (q (q (q (q (q (w 0xf9c16082bf025a 0x5341d483bf0426 0x7dc072833d01e6 0x11d426c84e7013a) (w 0xbc02480ab0586 0x17ca024c05f022e 0x7ec079823f051a 0x11a41fd83bf05de)) (q (w 0x11d426c84e70976 0x1cec0fb80e5072e 0x16e42e083a907ca 0x56c2dd857f0b7e) (w 0x21408b805f0092 0x17fc231402f805e 0x13541d981d30656 0x7c40f9841d0986))) (q (q (w 0xcaa024c3af099e 0xcea02fc109025a 0x10bc02480f501de 0x1632042c2ed08d2) (w 0x15e40178093099a 0xb2c044409d8b36 0x11a40e680768113 0xbc2cc857903ee)) (q (w 0xd8c2ae402f813a 0x15e4036858c80ef 0x961628024813b 0xbc04e805b0809) (w 0x126415d811c805f 0xbc116409d84ce 0x246048855c805f 0x8a2017c07b005d)))) (q (q (q (w 0xdc42c440ab82de 0xec411640ef8afa 0x2ae0de80aa81e7 0x34e035806701a5) (w 0x1632084c1d1070d 0x18bc2ae40e981d2 0x166c01580fe822f 0x15e41f2849f0c32)) (q (w 0x47620085948057 0x162c08e802b007d 0xfe2c7802b81d2 0x2e208ec0fd0b81) (w 0x216176808500be 0x152096c0ed0b9d 0x14bc2e44055852e 0x21604284968297))) (q (q (w 0x5361cc83a709f1 0x3a2098c1a10261 0xd414340e985ae 0xe3201ac4df0cea) (w 0x1c9c2ae4153874e 0x1634040853282b3 0x8b402d806d00ba 0x324003405d8af2)) (q (w 0xbb418482b7056a 0x16842ce85a50b52 0x1552003c3af0962 0x532036c54b0802) (w 0x3842ae40818312 0x386073855c8193 0x117a073c36f0ab9 0x10842ae414d8282))))) (q (q (w 0x5be394855c82d3 0x18aa0b9c1410c6d 0x38c2ae41778282 0x5560aa855c81c7) (w 0x15720bcc1410369 0x1bbc2ae4037806e 0x35606a855c82f7 0x157201dc03b0ab9)) (w 0x1a42ae417d8f16 0xe60a0803880d3 0x100201ac0350ab9 0x14180f6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(1,517972787932028935),(2,58830448975883),(3,337599989490938516192790291320694668640288),(4,1139534413333717165),(5,171),(8,1855545175393820704),(9,562982392705581081),(10,9335178467730839240736),(11,139104395567159),(12,15033679905),(16,10603462670),(18,1139532216457232412),(21,927843784329527327),(23,16644522015),(24,123155973906577),(26,1080990919196008494),(27,8486434619096227373102),(28,1085498365972824111),(29,12550660142),(30,15503646766),(31,1008919578711162911),(32,16040910894),(33,50031738830877),(34,1072090530620873365907048841248),(36,60150082125198666234387637052639764520),(37,170435509936178),(38,8781704123664273883182),(42,16711598238),(43,37481165033591828967596064),(44,32989040082969),(46,123707540635679),(47,13355924648405873598509),(49,139100704653426),(50,1441290431706365984),(52,589330189346628510162823004206),(54,8855364983771751514142),(55,136347159846967),(56,1824007880823758854),(57,75264487717085625153167384),(59,16175194158),(60,14698373279),(61,33),(62,117276946601783268303298598),(63,72846562074660554903322656),(64,61481926873724646820352432035173195831),(65,16980598874),(66,276899940642670960994690248978943539500857620267720736),(67,113809185431598),(68,76473782476058386017746976),(69,1121528812326428718),(70,53175245827216473766370217946274447366),(71,157232310509582),(72,129206508732462),(73,16980386011),(74,1630361895557537869),(76,76171477274726773384159287),(77,121510666289266),(78,29319808788878137319702543),(79,1396172513025081391),(80,11585037196439035723821),(81,76169189527141825707958298),(82,792727004046802990),(83,7464223873909382567510261274902572),(84,132503030603822),(85,1441214006856851488),(86,137451436654647),(87,6125901788082387373775800200724527),(88,623996742056138865518175526967),(89,74962256073004389526405150),(90,15033565217),(91,8855473096551423549472),(92,503677388511116232134092336718140674596908),(93,9150598470542459920441),(95,1085491220019650705),(96,1837521980388663328),(97,59485386977857125768472550465236992038),(98,792356586808438597562869219360),(99,222104838832168),(100,100616656707630),(101,1085460979356147758),(102,15100788791),(105,255033481667300729449699598363),(106,87418892378158),(110,76170370253894177145102426),(112,127005875298350),(113,136904701190190),(114,68723436552224),(115,16040714286),(116,837769593899712543),(117,129205100003442),(118,37783175091508114692096032),(119,76170370253860637745037344),(120,1612345298024603689),(121,9298140900131283927071),(123,139104396042354),(124,91277847448039477437923375),(125,37783175123059150875451424),(126,37783359595007339110293536),(127,15054128499941815476256),(128,9298276008119501275191),(130,8634112156672665083962),(132,9261351023368234991787),(134,32340684347767820887670790),(135,5111721883150107646282532538023966),(136,32038452888361113923944458),(137,32038784983802034270830602),(138,614088988361052308435596820512),(139,16779108398),(140,62129386946608),(141,91282754872004453815599118),(142,5111721853529801752251131358568480),(143,1396182412656336951),(144,13892698158),(145,8486321995566747009083),(146,66524480462880),(147,13356005718149585920045),(150,623992506203507665308861448224),(151,269898132273184108093777444874),(152,500916415587235270132292085041106319114272),(153,9298140900129472200736),(154,68723436617760),(155,16980467758),(156,136343468826656),(157,492770742851743850281249112283767907377248),(158,15973605391),(159,503638508511097502809358146676074482122792),(160,7584096335),(162,4612095878432226017311),(164,1085491220019667089),(165,9298194897142962077738),(166,130857387343919),(167,9298140866042061389855),(168,871547570167794833951163744288),(169,134697892593714),(170,71939572589096242903318574),(171,1071953479747092526),(172,16779141166),(173,8634112177563386011744),(180,13892837422),(183,1085460978416599086),(185,1126032413765877807),(186,1441218405239021600),(187,1058466322848366639),(188,1080943079164600352),(189,15772114990),(190,71939720181063231223414830),(193,4612203994514123972650),(199,37480832969660159670714408),(201,13577366650333239574575),(202,15100411982),(206,792357796619945124310748626976),(210,137451437211762),(211,1139540460647653546),(216,170428060852262),(217,170427993702438),(219,1121499123901980838),(226,1441184319908610073),(228,9150666024530091565088),(234,265743168031686687),(237,1414163272303001611),(242,1135039055814598703),(243,7504798598752878679705123849388081),(245,76171182081785596146475040),(246,30789479956497),(257,7261682063565781206096727329161263),(259,123709756498077),(260,1139513521471742109),(262,63225878478903),(263,1657439569421631536),(264,9150666050926557913120),(266,8855274856800871374880),(268,463901001343385614),(269,74962256073004386170961950),(273,1441220604195176496),(274,175925887434784),(275,11878760480),(278,2147737626),(281,14698102877),(285,569518310358178057068311076896),(286,4612194978517769216032),(287,1630361895557636173),(294,11437526324480443850790),(296,990463861641951598581708652594),(297,8855446074959296151584),(298,1504245711217672206),(302,1071971074416304273),(307,428),(308,4026925088),(314,424),(333,68726725247035),(334,4243233054552609906714),(335,15089999668771979329568),(337,1751943688910684175),(353,413),(358,1116979579207491614),(361,2535581004225145997741678519263246),(362,12987052816778052313120),(363,120409006981234),(364,5111761497232397998807281349951518),(365,896306371617738378730550288463),(366,6369444173129812637842476311650351),(370,1585329197751205905),(371,1360149213027319846),(382,891425031574052344718489354278),(391,131956899176601),(393,75565981279658299894456362),(394,16175161458),(398,96723216208173269390852128),(399,8855274910680699306016),(402,14020088508102268911645),(403,16845856882),(412,15839617194),(414,1441220604195176480),(419,37783101318056363772248104),(422,16175079502),(423,16980582514),(424,6510313504),(427,5132063720527541265758797457358963),(428,1135039055009390651),(440,563003285842821152),(443,16980492402),(444,127007486033967),(446,2147737614),(448,309521281802300122541280624689),(455,68725987041312),(456,6368825186185023938097789209231366),(457,8121122872),(461,4612172457768638611488),(463,16779214962),(464,432),(466,15772475506),(471,420),(473,921139219441970303187357696050),(474,416),(480,6510215200),(481,517972787932479526),(486,1121530463808970936),(487,16980598898),(491,16846250098),(493,9150666053128802877545),(501,1711436585126035516),(502,113259361722383),(504,113260301246479),(506,53332488618016),(508,9298240005718076661856),(512,62128917176352),(513,66526963695648),(515,53332421337117),(516,66528037625912),(517,26391433527334),(520,1441214007192444960),(521,931007081019835655304376189044),(522,213856219643910),(523,12550856818),(524,1116994974383554617),(525,213308745809960),(526,224853617901608),(527,123708950962321),(529,3514655),(530,3547451),(531,8121024568),(534,62126433886240),(535,3758489632),(536,11142297321521979711530),(537,139104396099819),(538,1117015865104793657),(539,3547423),(540,216057524879400),(541,96722330548270654896406560),(542,220455571390504),(544,3187043),(546,136351656902713),(547,16175161563),(548,37783396497499936803749944),(550,146093548989188213655050731526),(553,3547439),(554,1441218403963764753),(562,9150666047629634240544),(563,3547447),(564,4026990624),(566,409860003831472142),(567,62126165450784),(571,481917599077490714),(572,11142315338119445266446),(573,11437499272096421175334),(574,1117024661197946937),(575,3547457),(579,8855473083357954695207),(580,32438814507037),(581,224857711607857),(582,15973703794),(584,3514703),(585,114905475416096),(586,16779190318),(587,4868357695575536308212293714706464),(588,3514715),(590,1441184320109936669),(595,481918149437308975),(597,36573880323514957748928556),(599,1441182670238515217),(600,3449191),(601,66524144861216),(605,3416427),(607,463901001410535438),(614,50031738748959),(615,3449203),(617,517946396431958042),(623,15503843470),(630,1843320),(641,138550948626493),(645,1080987069696835665),(652,12322906976431257542670),(661,136349642858551),(663,68723436568618),(674,11806479223651947700256),(697,932345186075099190),(723,53330005327897),(748,11806425144171730042905),(749,1035930179346415677),(761,3099395317540793450536),(762,3481959),(763,563012079788089376),(765,136355549921511),(769,1585329197751590944),(770,1441214006924009504),(771,544997681010171936),(775,11142315338119512449038),(776,1396182408629731366),(792,3416445),(801,12322861933837510909966),(802,8633787858466026315806),(806,8486484158686758821927),(808,1918659564040838266886),(813,15973613646),(815,13208332681418425950255),(818,16643465271),(822,113810124955694),(825,16711999600),(828,13356005721448725102666),(833,13577312604388663763017),(846,16779190507),(852,1135039063466533083),(853,16175161531),(855,198465338834984),(860,16980467943),(863,932347937874485393),(865,16980467919),(867,13651153627726985224245),(868,1396179110363332663),(869,13208413748962376736809),(870,13892198415),(874,213308745850927),(877,1085496716772638891),(880,136904230830104),(881,123157516910649),(886,76171514199768713148104873),(892,1302582),(897,13577366650333239713809),(900,1558330689396105290),(902,16980517099),(903,15503843494),(906,13208386729564038815782),(908,9298276032309361516649),(921,11437229051170372501535),(923,16712081639),(924,123159933321309),(928,9150620988537844391975),(937,9298212957725321977899),(938,17833574498879822037737478),(939,108211921663782136115421222),(941,7261399777570449922909246547361830),(944,1071953479478657070),(953,9335178530960946200733),(954,108203104088588605979025455),(955,9150639005135377129515),(967,1499166),(970,37782510950181812616658984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2577925,get4 s2577925 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2577925 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1d820bfc02f0a91 0x184406880db0cda 0x12cc091846702ba 0x6060c481a90742) (w 0xf440d4821102b1 0x5661e8869d00f6 0x161c2c284090b01 0x109a0c2c1a90832)) (q (w 0xc418f418d8382 0x704303817982f2 0x6141b381808323 0x722048c09102fe) (w 0x6a40c2860706b2 0x16aa048c1590122 0x6062e985c10802 0x7040c2846903ee))) (q (q (w 0x166403d81590122 0x6160b4817e8123 0x7b428a827f04b9 0xc428141978382) (w 0x4d40f6850708d2 0x5640bf8185032e 0x6160e0809106ba 0x5b40cbc0310a0d)) (q (w 0x127c28180ff053e 0x15ec25982c308d2 0x166a07fc1c10b12 0x7dc092416d82b2) (w 0x6661eb8494824b 0x61407f812502d9 0x170207fc17f02b2 0x70407f857f026a)))) (q (q (q (w 0x32c05a40ff82b2 0x1ec07f40b58016 0x49609a85d481ff 0x161c092804f0a55) (w 0x24407f80b502b2 0x6240d940b582fe 0x10e425a82fd05e6 0x6ec03e815f0882)) (q (w 0x7dc23480e5037a 0x12c41d0846708a6 0x2d43a0807b075e 0x3fc2c385d50b8e) (w 0x6a40ac809106e6 0x704044407d8646 0x704303831e8123 0xf4403e870d0122))) (q (q (w 0x1c640c6407d826e 0x7040324091867a 0x1ec161847500fa 0x3c08940658b32) (w 0x3e2c084bf0862 0x176423781a900e5 0x14a2039c2c308ea 0x11ec0df807d852e)) (q (w 0x6a40398585090e 0x1b0c0d283a108ce 0x19409b83d10352 0x2d606d81b080e7) (w 0x192039c07b00e5 0x121c0d940ff8526 0x1ce07f80728227 0x10b405581bb001d))))) (q (q (q (q (w 0x11d42c2821502ca 0x3e1d084530586 0x6fc092c2970a59 0x3b42ad81d502b3) (w 0x15e403980650646 0x3b40c0416d82d2 0x15e4039832302da 0x8c014844c82db)) (q (w 0x17dc2ec81248047 0x119c08982c308ea 0x5b400783a10312 0x1cc03283230352) (w 0x3e032829300f6 0x1ce07680f30ab5 0x3ce2fb81450b65 0x3c056c3d70159))) (q (q (w 0xc8c2238072801f 0x156a089c00f0e1a 0x27c11d414f829e 0x6240898177029e) (w 0x1c341d084670af2 0x56423d409f801e 0xe8423385c901b6 0x14bc0a181b28227)) (q (w 0x5a4089c11301ca 0x1c3404f85790312 0x1941d08467001e 0x27e03d81a901d6) (w 0x3a075c03f0a8d 0x1cc075414f888e 0x3c0a7870d0646 0x16aa039c07b013e)))) (q (q (q (w 0x1b6c06540eb81da 0x98413685070152 0x1cc2bf857b01de 0x27c007814f0e1a) (w 0x7cc06b841c80e7 0x6fc02c81c508f6 0x119c16184750182 0x16dc09280598742)) (q (w 0x3ac07685c10b92 0xc8c0a7870d00e6 0x1ec007809f00ca 0x14b2039c00f0332) (w 0x5ca04fc0e50b4e 0x2a6039800f07ba 0x119c09981890225 0x4c37040cb8742))) (q (q (w 0x2a4065857f0b82 0x1cc007870d00ca 0x3e007831500f6 0x3a032c0310a1d) (w 0x2cc2a7400f81fe 0x3c1b285fa80e7 0x2ce35c800e8153 0xea40fb83070891)) (q (w 0xce42cd833f05fe 0x19942bc85990866 0x3c1b280a90016 0x109416e82228153) (w 0x32e0fb847f08ce 0x153a054c0a90159 0x6ec09f40ad85b2 0x35e237842d0156)))))) (q (q (q (q (q (w 0x3ae2a781450b59 0x15e433980fb0b35 0x2cc054800f0646 0x3e00783a500f6) (w 0x1ce0d4802f00e5 0x152036c06d0a9d 0x1ce03980a98352 0x1b2059c6830f29)) (q (w 0x1ec039403f807e 0x1b40b4825280db 0x12e025804c80e7 0x16ec2e584010b45) (w 0x133c1e98080809b 0x48c2e34081875e 0xb241a880c481db 0x3b417680810566))) (q (q (w 0xb0c23a81a9009a 0x3c036807302d2 0x2041598350818b 0x171400885a081df) (w 0x3be16180ef05da 0x10ec24481bb03cd 0x56c04082c9004a 0xef402680ef0b7a)) (q (w 0x6241618475018a 0xf8c00783af099e 0x96036807302d2 0xb0c24f8603000d) (w 0xb5402f85f2800f 0x125c2d286cb0756 0xd4411f80070ba2 0x12ec25882c3093e)))) (q (q (q (w 0xe641ce828f076a 0x133c0d480ed05da 0x832003c189075e 0x6a40268007086a) (w 0x1640278526800f 0x16ec2d185c30b62 0xf04018850a809b 0x180c2ce84070a6a)) (q (w 0x171202cc2c3093e 0xed425d84b1010a 0x832040c3af099e 0x13404080590dc6) (w 0x5a40128007077a 0x1b400781a907c6 0x1d4051400780e6 0x19b4025402580b6))) (q (q (w 0x2ca025c00f01ce 0x49c1a0823d075a 0xbb41cc84010b56 0x6241da84bb098e) (w 0x11d405583af099e 0x13609680b70586 0x17c0dd81bd02a1 0x125c2d282ed067a)) (q (w 0x11d402685c50ba6 0xed425d82c3093e 0xe84233804b025a 0x3c003818900da) (w 0x8cc14d404b80e6 0x9402583f90b82 0x1c039806d001e 0x1360b4806c804b))))) (q (q (q (q (w 0x4ea02cc04f0a59 0x94026812d0096 0xed425d8073000e 0x832003c07b001e) (w 0x9600781a90162 0x1022025c00f0b25 0x13441d9804d8382 0xb0c23a80ab087a)) (q (w 0x6241d784cf05da 0x3b409c81f303e2 0xf8c02582930352 0x202025c0070af2) (w 0xf8c02585cb023e 0x15e400783a108ce 0x1c14980248097 0x1e03d85790096))) (q (q (w 0x43421e818b04a1 0x46c17381290006 0xc2418684110376 0x160c2c2821501b6) (w 0x6a42c081050406 0xe8422982c308ea 0x3c1d784cf0962 0xa5c2934003800e)) (q (w 0x1734025c00f004b 0x11d42e586070bb2 0x16e00780070586 0x36c07c821f08f5) (w 0x1dca02fc189094e 0xcfc038864d0106 0xb9c05380c701b2 0x176c0b2846f0156)))) (q (q (q (w 0x7cc02f85c50246 0xa7425381ef03e2 0xc0c4805b0216 0xb0c26384750352) (w 0x1c1d0846708a6 0x15ea001c07b07c6 0x93c130801b04b2 0x197c33c81930236)) (q (w 0x160c2c2858901b6 0xb0c2638581020a 0xebc25883a108a6 0x1c00783b50976) (w 0x17c0a5406d8006 0x16a039c1890216 0xc036807300f6 0xe842298467000e))) (q (q (w 0x21c17284fe8007 0xc3c26f86e30a52 0xb0c24f81a9007e 0xc2bc820d037e) (w 0x6fc14c851e800f 0x15e40378007041a 0xfe00885aa800f 0x1e03d80d5000d)) (q (w 0x16e1e982c50625 0x1b62e581650639 0xb0c23a80d70b95 0x1d61d784cf0312) (w 0x20c023815307dd 0x3419f8071082a 0x31c20d80a701b2 0x2ac30282e70c1e))))))) (q (q (q (q (q (q (w 0xb0c263847502ca 0xa7408583a108a6 0x129c0f981f103de 0x1d42ca800d8312) (w 0x181c0064047877a 0x11d40d4806d0b2a 0xbd41f180470586 0x15e400780070006)) (q (w 0x172c07d85ce801b 0x27c18785aa808f 0x174c00181eb0022 0x42c29781e50586) (w 0x15e400680470312 0x14b2001c007001e 0x176400180b10532 0x42c29785d30c0a))) (q (q (w 0x15e40c4800d008e 0x1c16184750352 0xd3c001c07b001e 0x15440268558800f) (w 0xf6c0c685cc801b 0x19b40348036808f 0x1a600781a901ce 0x12cc0b8804d0a21)) (q (w 0x14ec02b853880eb 0x70424e80750062 0x1a423282c308ea 0x15e41f1802f001a) (w 0x11542f9400d8006 0xadc15a851305aa 0xd4401885b30b4a 0x127c00182d700d2)))) (q (q (q (w 0x11f418f85550b7a 0x7c4259812b0352 0xb0c23a85d102ea 0x360068579005e) (w 0x15e12182910955 0x181c0238165015d 0x3400783a108a6 0x11c0c885d0808f)) (q (w 0xbc0d4800d0436 0xf3c08b800d80f6 0x1c409740478006 0xbc423b8115000a) (w 0x31c25680d90356 0x107400882e7014e 0x16fc3bb81bb03e6 0x11bc216806d0156))) (q (q (w 0x131c22981650c0e 0x11c16183a108ea 0x15e4001800f0352 0x45a002c00d05ea) (w 0x1423e855502f2 0xbc00183cf0352 0x16003807b001a 0x67405880910131)) (q (w 0x3c0d482c308ea 0x46002800d8af2 0x44023c0410bf5 0x674058846e8023) (w 0x6a400882c308ea 0x4603d800f000a 0x3a2034c0050b35 0xbea036c0030352))))) (q (q (q (q (w 0xdd42e180df045e 0xafc0888391068e 0x8f40b5838101fa 0xebc25883a1084a) (w 0x6f40dd81f701ca 0x1d61618475067a 0x12b42e181ab0ead 0x122c07e81db06ea)) (q (w 0xe8421280750702 0x7dc07283af0962 0xb0c23a833d0376 0x1554027852880eb) (w 0x1b4034801300ea 0xef400785790006 0xb0c01f80350022 0x164a01ac0050ba6))) (q (q (w 0x4403e83bd01fa 0x15e401a80130006 0x4742dd4035801e 0x15e400180350b7a) (w 0x441de800f000a 0x15e414b809e806b 0xd40b28011000a 0x174c009807c807f)) (q (w 0x440028579007e 0x1ec002803503d6 0x176a008c295000b 0x1664044831f009a) (w 0x45c008844508d2 0x140d48003079e 0x4d42ad4011800e 0x44023800c806b)))) (q (q (q (w 0x149c07e8528801b 0x15e414c859b0026 0xef40078011000a 0x1662002c003001a) (w 0x3600285950c0e 0x17dc2e74007800e 0x3f42ca40118b96 0xef400380110b36)) (q (w 0x142bc8003001a 0x5f2001c07b001e 0x15e2002c0d102ba 0x1dc1bb400780de) (w 0x2fa003c0070006 0x1b240cb400d8596 0xe8423381ed02fe 0x176a008c1c1000e))) (q (q (w 0x119c0e08469016a 0xd7c03f40138742 0x704008843b0026 0x57400182c308ea) (w 0x52008c0070966 0x5fc03283cf0382 0x4400381c103da 0xfe15184788027)) (q (w 0xf3c00980150875 0x70416184750022 0x4e0d482d68023 0xfa008c0110b31) (w 0x129c36a81870356 0x6ec1d0845304d2 0x4603d8010802b 0x14dc28682cb0291)))))) (q (q (q (q (q (w 0x31c02d84d300e2 0x119c23d80d90286 0x12740f880630742 0x11d40af81610af2) (w 0xb0c25981ed08d2 0x6a4008817f000e 0x1ec2cc81c10006 0x463578316800f)) (q (w 0xfe083815f0861 0x10ba023c0a10171 0x5c007847b000a 0xc03b83a108ce) (w 0x6fc0258006800b 0xbb402480468097 0x12ec25883a1084a 0xebc2678189076a))) (q (q (w 0xdcc2c88047837a 0xc00383bd07c6 0x15e4002804b000a 0xc03b83770093) (w 0x11ec0dc83cc8097 0xc0406780d1076e 0xc6403b801701c6 0xe84233804b01ee)) (q (w 0x5e00380030af2 0x51c04680310a91 0x364288853b03e2 0x1274234842f01b6) (w 0xb0c23a847b03da 0xe84233843708a6 0x92025c579002e 0xe84233845300be)))) (q (q (q (w 0x7cc06c8650804b 0x129c033806b0e66 0x119c01285c308ee 0x92026c1890742) (w 0x13c2924025837e 0x6f40268549004a 0x12c026c1bb037e 0x5c0038579001e)) (q (w 0xdcc3398007069e 0x15e200bc0070006 0x342ed4005800a 0x12bc06d84690a22) (w 0x5c001847b000a 0xe8423382c308ea 0x13402440058af2 0x1c0078579000a))) (q (q (w 0xdcc3398007069e 0x1603d80070006 0x7dc2cd40078202 0x1e00280070272) (w 0x552006c0470b91 0x14bc0ae81030dda 0x4b4106800d01ca 0x6a403b85790312)) (q (w 0x3c002800306e6 0x30a006c007077a 0x11d4112842f03fe 0x5e1d784b10586) (w 0x5c0dd81bd0eb5 0x16042c480db007e 0xc1b98583020a 0xebc25883a108a6))))) (q (q (q (q (w 0x32a00bc00f000a 0x1cc2e785c3004a 0x1c1de800d002e 0x141d0845308ce) (w 0x552003c07b001e 0x3604580770212 0x5fa00bc0050b35 0x1c00940258152)) (q (w 0x100c02b8350800f 0x7c40278413084e 0x17540e0817503e6 0x11d40d485c10b92) (w 0x15e400282c309b2 0x15142cc4013804a 0xb0c23a8013008f 0x9841e040138af2))) (q (q (w 0x10bc0ae800d0093 0x4c2e084950352 0x162006c0050006 0x94002800d037e) (w 0x1bb40058154801b 0x57400180770026 0x3c00281a901ca 0x13b2006c579001a)) (q (w 0x11d400680170a8a 0x8a006c5790586 0x10c410c803f02c2 0x173c3a985c90ab6) (w 0x3c00283a108a6 0x1d52009c00d0af2 0x16c423c822d0052 0x8ec1c780db0a9a)))) (q (q (q (w 0xe84229800701d6 0x34072816102be 0x11d4009833d0376 0x8e2bc800f0586) (w 0x962a980150a95 0x3400183610071 0xa402e80248053 0x4c0fb833d0046)) (q (w 0x15e400782c308ea 0xc42a04013801a 0x145400385b70086 0x1d4c2e480f902c6) (w 0x141d084530b9e 0x4c0068579001e 0x6ac09e84788027 0x114c1b08593094e))) (q (q (w 0x11d419e81f70742 0xe3c2d840238586 0xe3c2ce40258b76 0x8c01280150b3e) (w 0x4c0fb833d000e 0x3c16184750006 0xd32003c00d0af2 0x7dc19e8593002a)) (q (w 0x15e40068007002e 0x3c16184750006 0x11d4023400780f6 0x142cd85790586) (w 0x1cdc001400580f6 0x153a001c005000e 0x162aa8547021e 0x14c003c0030ac9)))))))) (q (q (q (q (q (q (w 0x11b406e85b2801b 0x15e4090801b010e 0x4dc07386a9000a 0x3c4098400f801a) (w 0x4e1a080e5047a 0x39c1ff84cd0105 0x83a00ac5490af2 0x21c0ab825b02ba)) (q (w 0x60c38181030a0e 0x16042c4857f0682 0x131c07385830b0a 0x6c1be40178586) (w 0x4c01a40238242 0x153c2a9855b0c8a 0x5c01185550aa2 0xb0c1d784c70962))) (q (q (w 0x3e0b48015001e 0x166c2c782d30a11 0x21c00d85950b1a 0x21c24680ad0af2) (w 0x3c07383770242 0x5ac02284ee8027 0xd0415c839b07d6 0x15cc081857703ee)) (q (w 0xffc2b48037079e 0x158c2b8856b091a 0x4c00780e70006 0xc12007c01300a6) (w 0x3c073800701c2 0xef4276400f80f6 0x5a40bf800f0027 0x56149802e801f)))) (q (q (q (w 0x9242c780490cb5 0x3c124834d01ce 0xd8401c800f80f6 0x1c029817e802f) (w 0x5dc079859a800f 0x15e43618005001e 0x1c009800f02ee 0x7cc069400580f6)) (q (w 0x42c116840b03e2 0x15e42c88165085a 0x1400785950b26 0x108c04740078a92) (w 0x34400d811b08a2 0x1c007870f09be 0x5c03d8549000a 0xb342344005801a))) (q (q (w 0x640158548800f 0x1594029858f000a 0x15943c780150006 0x161f080038006) (w 0xa006c3270005 0xd5c001400f882e 0x5635580028027 0xa00bc1a70005)) (q (w 0x1e400140198412 0x960db80028047 0xa004c0090005 0x81c001402982f6) (w 0xbe35f80028057 0x92001c03b0005 0x292012c1cf0192 0x7bc047801b044e))))) (q (q (q (q (w 0x1ec0f78051000e 0x41c00840078192 0x4625f821901ea 0x1b2c1cc818b0219) (w 0x1b1c10c80110752 0xf0c11a83af099e 0x9d42fa877501b6 0xd61af814c8023)) (q (w 0xf402080550bf5 0xe603d837c806f 0xdc01dc54907e2 0x1ec30384ec806f) (w 0x5042c7403d8b2a 0xf401fc58b0b2a 0xc01b803d8df2 0xacc1924037806e))) (q (q (w 0x24c15485330b36 0xa42c980050056 0x940038012800b 0x2419f8017019e) (w 0xb6c176859b0652 0x8e40668565001e 0x12ec31880050b1a 0xfc13383b50846)) (q (w 0x162c01d80290b26 0x2c01b85910b2a 0x14001803d000b 0x1e0b78508800b) (w 0x1a004c07b0041 0x142c5801b003e 0x152401d80090016 0xc439c8350800f)))) (q (q (q (w 0x1244321850900f6 0x8c2c6823904ce 0x1400a8593000e 0x166a007c58f0b16) (w 0x2009c7390032 0x14cc060809d00c2 0x16342c5807b0062 0xb42c780070046)) (q (w 0x162c00783ed004e 0xca404a818e8003 0xbb412683110022 0xe8423383730e2a) (w 0xed425d83af0962 0x8c400084ed0a32 0x8c2c6823904aa 0x36c2c582670922))) (q (q (w 0xd42c88219020e 0x164c00386f900a6 0xe4a007c005002a 0xe7c17583a70176) (w 0xef4007800d0136 0x98400084ed00a6 0x1c011858d0a32 0x164c2c582670922)) (q (w 0x1c22006c005002a 0x2f40a480970566 0x4006801b07da 0x163411c82670932) (w 0x164c2c580070046 0x1c0018005002a 0xf02002c2490003 0x98413e858f00f6)))))) (q (q (q (w 0x6c00e82590a12 0x1e00085490012 0xbc12c87390925 0x42c780230066) (w 0xdc400983f48013 0x2c2c780230b1a 0x95c1b085948017 0x1424005826104ee)) (q (w 0x26000858f0012 0x59c25f86cd0231 0x13b420f83090a12 0xde42c88009032a) (w 0x1c03d80530df2 0xc002c0050002 0x1409080008007 0xe00185488003))) (q (w 0xc01c801b0001 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h95 h96 h97 h107 h111 h123 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u108 := (R (R (R u107 (R (R Z2217 u99 99) u105 105) 107) u111 111) u123 123)
  have u75 := (R (R (R u107 (R (R Z2222 u99 99) u105 105) 107) u111 111) u123 123)
  have u44 := (R u108 Z2223 108)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s2577925 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 Z1515 32),(R u63 Z3265 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z720,Z2057,Z3620,Z720⟩,⟨(R u82 Z1011 82),(R (R Z2642 u113 113) u123 123),Z3896,(R u82 Z1011 82)⟩,⟨Z1236,(R Z2884 u55 55),Z4059,Z1236⟩⟩,⟨⟨Z310,(R u32 Z1618 32),Z3335,Z310⟩,⟨Z782,(R Z2297 u61 61),Z3760,Z782⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2699 u100 100) u114 114),Z3928,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u18 Z1303 18),(R (R Z2960 u113 113) u123 123),Z4108,(R u18 Z1303 18)⟩⟩,⟨⟨Z404,(R u34 Z1911 34),Z3495,Z404⟩,⟨(R Z826 u96 96),Z2343,Z3813,(R Z826 u96 96)⟩,⟨Z1129,Z2755,Z3960,Z1129⟩,⟨(R u32 Z1401 32),(R Z3093 u59 59),Z4140,(R u32 Z1401 32)⟩⟩,⟨⟨Z625,Z2011,Z3575,Z625⟩,⟨Z948,(R Z2458 u44 44),Z3864,Z948⟩,⟨(R u32 Z1187 32),(R u127 Z2840 127),Z4032,(R u32 Z1187 32)⟩,⟨Z1478,(R u127 Z3166 127),Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z1536,(R u63 Z3269 63),(R Z164 u2 2)⟩,⟨(R Z745 u11 11),Z2074,Z3641,(R Z745 u11 11)⟩,⟨Z1032,Z2652,(R u97 Z3905 97),Z1032⟩,⟨Z1248,(R Z2910 u128 128),Z4064,Z1248⟩⟩,⟨⟨Z317,(R u32 Z1631 32),Z3357,Z317⟩,⟨(R u32 Z789 32),(R (R (R Z2323 u101 101) u105 105) u111 111),Z3764,(R u32 Z789 32)⟩,⟨(R u18 Z1081 18),(R (R Z2721 u55 55) u61 61),Z3936,(R u18 Z1081 18)⟩,⟨Z1341,Z2966,Z4112,Z1341⟩⟩,⟨⟨(R u1 Z426 1),Z1958,Z3524,(R u1 Z426 1)⟩,⟨(R u82 Z906 82),Z2365,Z3829,(R u82 Z906 82)⟩,⟨(R Z1151 u55 55),Z2768,(R u97 Z3968 97),(R Z1151 u55 55)⟩,⟨(R u32 Z1411 32),(R u108 Z3113 108),Z4157,(R u32 Z1411 32)⟩⟩,⟨⟨Z631,Z2017,Z3589,Z631⟩,⟨(R (R Z964 u67 67) u81 81),(R u108 Z2472 108),Z3874,(R (R Z964 u67 67) u81 81)⟩,⟨(R u32 Z1196 32),(R u127 Z2847 127),Z4040,(R u32 Z1196 32)⟩,⟨(R Z1496 u95 95),(R Z3200 u61 61),(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z3273 32) 63),(R u1 Z207 1)⟩,⟨(R Z750 u11 11),(R u34 Z2134 34),Z3686,(R Z750 u11 11)⟩,⟨(R Z1046 u17 17),Z2656,Z3912,(R Z1046 u17 17)⟩,⟨Z1268,Z2921,(R u97 Z4092 97),Z1268⟩⟩,⟨⟨Z334,Z1765,Z3462,Z334⟩,⟨(R u32 Z794 32),(R (R (R Z2328 u101 101) u105 105) u111 111),Z3787,(R u32 Z794 32)⟩,⟨(R u82 Z1103 82),Z2730,Z3945,(R u82 Z1103 82)⟩,⟨(R (R Z1366 u11 11) u59 59),(R Z2990 u50 50),Z4128,(R (R Z1366 u11 11) u59 59)⟩⟩,⟨⟨(R u107 (R u75 Z548 75) 107),(R Z1979 u55 55),Z3542,(R u107 (R u75 Z548 75) 107)⟩,⟨Z917,(R (R Z2381 u102 102) u106 106),Z3847,Z917⟩,⟨Z1167,Z2788,Z3975,Z1167⟩,⟨Z1447,(R u127 Z3152 127),Z4163,Z1447⟩⟩,⟨⟨Z638,Z2025,Z3596,Z638⟩,⟨(R u18 Z972 18),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3880,(R u18 Z972 18)⟩,⟨(R u32 Z1202 32),Z2855,Z4046,(R u32 Z1202 32)⟩,⟨(R u32 Z1501 32),(R Z3226 u128 128),(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),(R u63 Z1571 63),Z3325,(R (R (R Z295 u66 66) u69 69) u102 102)⟩,⟨Z777,(R u108 Z2268 108),Z3739,Z777⟩,⟨Z1058,Z2678,Z3919,Z1058⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2934 u59 59) u61 61),(R u97 Z4100 97),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1866,Z3488,(R (R Z347 u67 67) u69 69)⟩,⟨Z807,Z2332,Z3801,Z807⟩,⟨(R u82 Z1113 82),(R (R Z2749 u101 101) u113 113),Z3952,(R u82 Z1113 82)⟩,⟨Z1394,(R (R Z3015 u106 106) u114 114),Z4135,Z1394⟩⟩,⟨⟨(R (R Z590 u11 11) u44 44),(R (R (R Z2006 u99 99) u101 101) u111 111),Z3559,(R (R Z590 u11 11) u44 44)⟩,⟨Z934,(R u63 Z2396 63),Z3858,Z934⟩,⟨(R Z1180 u95 95),(R (R Z2804 u102 102) u114 114),Z3979,(R Z1180 u95 95)⟩,⟨(R Z1469 u61 61),(R u127 Z3162 127),(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨Z660,Z2034,Z3616,Z660⟩,⟨(R u82 Z997 82),(R (R Z2616 u55 55) u59 59),Z3884,(R u82 Z997 82)⟩,⟨Z1215,Z2878,(R u97 Z4052 97),Z1215⟩,⟨Z1507,(R u63 Z3246 63),Z1507,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u32 Z1516 32),(R u63 Z3266 63),(R u1 Z100 1)⟩,⟨Z721,(R (R Z2058 u100 100) u102 102),Z3633,Z721⟩,⟨Z1023,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3897,Z1023⟩,⟨Z1239,(R Z2906 u128 128),Z4060,Z1239⟩⟩,⟨⟨Z314,(R u32 Z1628 32),Z3337,Z314⟩,⟨(R u32 Z783 32),(R Z2299 u61 61),Z3761,(R u32 Z783 32)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2700,Z3931,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u82 Z1319 82),(R (R (R Z2962 u105 105) u113 113) u123 123),Z4109,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z411 1),(R u34 Z1916 34),Z3496,(R u1 Z411 1)⟩,⟨(R Z827 u96 96),Z2351,Z3817,(R Z827 u96 96)⟩,⟨Z1130,Z2761,Z3963,Z1130⟩,⟨Z1404,(R (R Z3094 u44 44) u59 59),Z4153,Z1404⟩⟩,⟨⟨Z627,Z2013,Z3577,Z627⟩,⟨Z950,Z2459,Z3866,Z950⟩,⟨(R u32 Z1190 32),(R u127 Z2841 127),Z4034,(R u32 Z1190 32)⟩,⟨Z1490,Z3177,Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z1546,(R u63 Z3270 63),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R Z747 u11 11),(R (R Z2086 u33 33) u43 43),Z3644,(R Z747 u11 11)⟩,⟨Z1038,Z2653,Z3906,Z1038⟩,⟨Z1251,(R Z2911 u128 128),(R u97 Z4080 97),Z1251⟩⟩,⟨⟨Z318,(R u34 Z1719 34),Z3432,Z318⟩,⟨Z790,(R (R (R Z2324 u101 101) u105 105) u111 111),Z3765,Z790⟩,⟨(R u18 Z1087 18),(R (R Z2722 u55 55) u61 61),Z3938,(R u18 Z1087 18)⟩,⟨Z1343,Z2969,Z4113,Z1343⟩⟩,⟨⟨Z497,Z1962,Z3536,Z497⟩,⟨(R u82 Z907 82),Z2371,Z3830,(R u82 Z907 82)⟩,⟨(R Z1153 u55 55),(R Z2776 u50 50),Z3969,(R Z1153 u55 55)⟩,⟨(R u32 Z1412 32),(R u108 Z3117 108),Z4158,(R u32 Z1412 32)⟩⟩,⟨⟨Z632,Z2019,Z3591,Z632⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2485 u111 111) u128 128),Z3875,(R (R Z966 u67 67) u81 81)⟩,⟨(R u32 Z1197 32),(R u127 Z2849 127),Z4041,(R u32 Z1197 32)⟩,⟨(R Z1497 u95 95),(R Z3201 u61 61),(R Z1497 u95 95),(R Z1497 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z3274 32) 63),(R u1 Z211 1)⟩,⟨(R u75 Z751 75),(R u108 (R u107 Z2255 107) 108),Z3692,(R u75 Z751 75)⟩,⟨(R Z1048 u17 17),(R Z2670 u50 50),Z3914,(R Z1048 u17 17)⟩,⟨Z1274,Z2922,(R u97 Z4094 97),Z1274⟩⟩,⟨⟨Z335,(R (R Z1768 u33 33) u43 43),Z3464,Z335⟩,⟨(R u32 Z796 32),Z2329,Z3789,(R u32 Z796 32)⟩,⟨(R u82 Z1107 82),Z2735,(R u97 Z3948 97),(R u82 Z1107 82)⟩,⟨(R (R Z1367 u11 11) u59 59),(R Z2991 u50 50),Z4129,(R (R Z1367 u11 11) u59 59)⟩⟩,⟨⟨(R u107 (R u75 Z557 75) 107),(R Z1982 u55 55),Z3543,(R u107 (R u75 Z557 75) 107)⟩,⟨Z924,(R u63 Z2385 63),Z3848,Z924⟩,⟨(R Z1176 u95 95),Z2794,Z3976,(R Z1176 u95 95)⟩,⟨Z1452,(R u127 Z3153 127),Z4164,Z1452⟩⟩,⟨⟨Z647,Z2028,Z3613,Z647⟩,⟨(R u18 Z981 18),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3881,(R u18 Z981 18)⟩,⟨Z1205,Z2859,Z4047,Z1205⟩,⟨(R u32 Z1502 32),(R Z3227 u128 128),(R u32 Z1502 32),(R u32 Z1502 32)⟩⟩⟩,⟨⟨⟨Z300,(R u63 Z1572 63),Z3327,Z300⟩,⟨Z778,(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3749,Z778⟩,⟨Z1064,Z2682,Z3923,Z1064⟩,⟨(R u18 Z1290 18),(R (R Z2935 u59 59) u61 61),(R u97 Z4102 97),(R u18 Z1290 18)⟩⟩,⟨⟨Z372,(R Z1874 u33 33),Z3489,Z372⟩,⟨Z810,Z2333,Z3803,Z810⟩,⟨(R u82 Z1115 82),(R (R Z2751 u101 101) u113 113),Z3955,(R u82 Z1115 82)⟩,⟨(R u32 Z1395 32),(R (R Z3017 u106 106) u114 114),Z4136,(R u32 Z1395 32)⟩⟩,⟨⟨Z618,(R (R Z2008 u101 101) u111 111),Z3560,Z618⟩,⟨Z935,(R u63 Z2398 63),Z3859,Z935⟩,⟨(R Z1181 u95 95),(R (R Z2805 u102 102) u114 114),Z3980,(R Z1181 u95 95)⟩,⟨(R Z1470 u61 61),(R u127 Z3163 127),(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z2045,Z3617,(R (R Z665 u69 69) u73 73)⟩,⟨(R u82 Z999 82),(R (R Z2619 u55 55) u59 59),Z3885,(R u82 Z999 82)⟩,⟨Z1218,(R Z2880 u55 55),Z4053,Z1218⟩,⟨Z1509,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z1509,Z1509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1533,(R u63 Z3267 63),(R u1 Z101 1)⟩,⟨Z724,(R (R Z2059 u100 100) u102 102),Z3635,Z724⟩,⟨Z1025,(R (R (R Z2646 u99 99) u113 113) u123 123),Z3900,Z1025⟩,⟨Z1245,(R Z2907 u128 128),Z4061,Z1245⟩⟩,⟨⟨Z315,(R u32 Z1629 32),Z3339,Z315⟩,⟨(R u32 Z785 32),(R Z2300 u61 61),Z3762,(R u32 Z785 32)⟩,⟨Z1076,Z2707,Z3934,Z1076⟩,⟨(R u82 Z1323 82),(R (R (R Z2964 u105 105) u113 113) u123 123),Z4110,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1917 34),Z3517,(R u1 Z423 1)⟩,⟨(R Z829 u96 96),Z2358,Z3823,(R Z829 u96 96)⟩,⟨Z1132,Z2762,Z3964,Z1132⟩,⟨(R u32 Z1406 32),(R (R Z3096 u44 44) u59 59),Z4154,(R u32 Z1406 32)⟩⟩,⟨⟨Z628,Z2014,Z3578,Z628⟩,⟨Z952,(R Z2460 u44 44),Z3868,Z952⟩,⟨(R u32 Z1191 32),(R u127 Z2843 127),(R u97 Z4037 97),(R u32 Z1191 32)⟩,⟨Z1491,(R Z3198 u61 61),Z1491,Z1491⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z3271 32) 63),(R u1 Z205 1)⟩,⟨Z748,(R u34 Z2122 34),Z3665,Z748⟩,⟨Z1039,Z2654,Z3908,Z1039⟩,⟨(R Z1256 u17 17),Z2912,(R u97 Z4084 97),(R Z1256 u17 17)⟩⟩,⟨⟨Z319,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3439,Z319⟩,⟨(R u32 Z791 32),(R (R Z2325 u105 105) u111 111),Z3774,(R u32 Z791 32)⟩,⟨(R u18 Z1089 18),(R (R Z2724 u55 55) u61 61),Z3939,(R u18 Z1089 18)⟩,⟨(R Z1363 u59 59),Z2972,Z4124,(R Z1363 u59 59)⟩⟩,⟨⟨(R u75 Z544 75),Z1969,Z3539,(R u75 Z544 75)⟩,⟨(R u82 Z910 82),(R (R Z2376 u102 102) u106 106),Z3835,(R u82 Z910 82)⟩,⟨(R Z1154 u55 55),(R Z2779 u50 50),Z3971,(R Z1154 u55 55)⟩,⟨(R u32 Z1413 32),(R (R Z3119 u123 123) u128 128),Z4160,(R u32 Z1413 32)⟩⟩,⟨⟨Z634,Z2020,Z3593,Z634⟩,⟨(R (R Z967 u67 67) u81 81),Z2499,Z3876,(R (R Z967 u67 67) u81 81)⟩,⟨(R u32 Z1199 32),(R u127 Z2850 127),Z4044,(R u32 Z1199 32)⟩,⟨(R Z1499 u95 95),(R Z3224 u128 128),(R Z1499 u95 95),(R Z1499 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u63 Z1566 63),Z3317,(R u1 Z212 1)⟩,⟨(R u75 Z761 75),(R u108 (R u107 Z2256 107) 108),Z3706,(R u75 Z761 75)⟩,⟨Z1051,(R Z2671 u50 50),Z3917,Z1051⟩,⟨(R (R Z1282 u73 73) u81 81),Z2932,(R u97 Z4096 97),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z336,(R u34 Z1802 34),Z3465,Z336⟩,⟨(R u32 Z797 32),Z2330,Z3794,(R u32 Z797 32)⟩,⟨(R u82 Z1108 82),(R (R Z2747 u101 101) u113 113),Z3949,(R u82 Z1108 82)⟩,⟨(R u75 Z1381 75),Z2992,Z4131,(R u75 Z1381 75)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R Z1984 u55 55),Z3546,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z925,(R u63 Z2390 63),Z3849,Z925⟩,⟨(R Z1177 u95 95),(R (R Z2800 u102 102) u114 114),Z3977,(R Z1177 u95 95)⟩,⟨Z1453,(R u127 Z3154 127),Z4167,Z1453⟩⟩,⟨⟨Z648,Z2029,Z3614,Z648⟩,⟨(R u18 Z983 18),Z2594,Z3882,(R u18 Z983 18)⟩,⟨Z1212,Z2872,Z4048,Z1212⟩,⟨(R u32 Z1503 32),(R Z3229 u128 128),(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨Z308,(R u63 Z1573 63),Z3328,Z308⟩,⟨(R u32 Z780 32),Z2276,Z3756,(R u32 Z780 32)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2691,Z3924,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u18 Z1293 18),(R (R Z2938 u59 59) u61 61),Z4104,(R u18 Z1293 18)⟩⟩,⟨⟨Z400,(R u34 Z1906 34),Z3491,Z400⟩,⟨Z812,Z2339,Z3806,Z812⟩,⟨(R u82 Z1120 82),(R (R Z2752 u101 101) u113 113),Z3956,(R u82 Z1120 82)⟩,⟨(R u32 Z1399 32),Z3071,Z4137,(R u32 Z1399 32)⟩⟩,⟨⟨Z621,(R (R Z2009 u99 99) u111 111),Z3561,Z621⟩,⟨Z936,(R u63 Z2402 63),Z3860,Z936⟩,⟨Z1182,(R u127 Z2834 127),(R u97 Z4021 97),Z1182⟩,⟨(R Z1471 u61 61),(R u127 Z3164 127),(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z2046,Z3618,(R (R Z666 u69 69) u73 73)⟩,⟨(R u82 Z1000 82),(R (R Z2620 u55 55) u59 59),Z3886,(R u82 Z1000 82)⟩,⟨Z1224,(R Z2881 u55 55),Z4055,Z1224⟩,⟨Z1510,(R u127 Z3254 127),Z1510,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z1535,(R u63 (R u32 Z3268 32) 63),(R u1 Z104 1)⟩,⟨Z726,(R (R Z2063 u100 100) u102 102),Z3639,Z726⟩,⟨Z1027,Z2647,Z3902,Z1027⟩,⟨Z1247,(R Z2909 u128 128),Z4063,Z1247⟩⟩,⟨⟨Z316,(R u32 Z1630 32),Z3341,Z316⟩,⟨(R u32 Z787 32),(R Z2302 u61 61),Z3763,(R u32 Z787 32)⟩,⟨(R u18 Z1077 18),Z2719,Z3935,(R u18 Z1077 18)⟩,⟨(R u82 Z1332 82),Z2965,Z4111,(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1922 34),Z3521,(R u1 Z424 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2359,Z3826,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1135,Z2767,Z3965,Z1135⟩,⟨(R u32 Z1407 32),(R u108 Z3111 108),Z4156,(R u32 Z1407 32)⟩⟩,⟨⟨Z630,Z2016,Z3579,Z630⟩,⟨Z961,(R Z2461 u44 44),Z3873,Z961⟩,⟨Z1192,(R u127 Z2846 127),Z4038,Z1192⟩,⟨(R Z1495 u95 95),(R Z3199 u61 61),(R Z1495 u95 95),(R Z1495 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u63 (R u32 Z1560 32) 63),(R u63 Z3272 63),(R u1 Z206 1)⟩,⟨(R Z749 u11 11),(R u34 Z2125 34),Z3684,(R Z749 u11 11)⟩,⟨(R Z1044 u17 17),Z2655,Z3909,(R Z1044 u17 17)⟩,⟨(R Z1259 u17 17),Z2920,(R u97 Z4086 97),(R Z1259 u17 17)⟩⟩,⟨⟨Z320,Z1756,Z3460,Z320⟩,⟨(R u32 Z793 32),(R (R Z2327 u101 101) u105 105),Z3784,(R u32 Z793 32)⟩,⟨(R u18 Z1094 18),(R (R Z2726 u55 55) u61 61),Z3940,(R u18 Z1094 18)⟩,⟨(R (R Z1364 u11 11) u59 59),(R Z2989 u50 50),Z4127,(R (R Z1364 u11 11) u59 59)⟩⟩,⟨⟨(R u107 (R u75 Z545 75) 107),Z1971,Z3540,(R u107 (R u75 Z545 75) 107)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2377 u102 102) u106 106),Z3837,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1155 u55 55),Z2781,Z3972,(R Z1155 u55 55)⟩,⟨Z1429,(R u127 Z3151 127),Z4161,Z1429⟩⟩,⟨⟨Z637,Z2021,Z3595,Z637⟩,⟨(R u18 Z971 18),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3879,(R u18 Z971 18)⟩,⟨(R u32 Z1200 32),(R u127 Z2852 127),Z4045,(R u32 Z1200 32)⟩,⟨Z1500,(R Z3225 u128 128),Z1500,Z1500⟩⟩⟩,⟨⟨⟨Z287,(R u63 Z1569 63),Z3318,Z287⟩,⟨(R (R Z774 u95 95) u111 111),(R u108 (R u107 Z2259 107) 108),Z3735,(R (R Z774 u95 95) u111 111)⟩,⟨Z1053,(R Z2673 u50 50),Z3918,Z1053⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2933 u59 59) u61 61),(R u97 Z4098 97),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z346,(R u34 Z1811 34),Z3467,Z346⟩,⟨Z805,Z2331,Z3800,Z805⟩,⟨(R u82 Z1109 82),(R Z2748 u113 113),Z3951,(R u82 Z1109 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3004,Z4132,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z587 u11 11) u44 44),(R (R (R Z2005 u99 99) u101 101) u111 111),Z3553,(R (R Z587 u11 11) u44 44)⟩,⟨Z926,(R u63 Z2392 63),Z3854,Z926⟩,⟨(R Z1179 u95 95),(R (R Z2802 u102 102) u114 114),Z3978,(R Z1179 u95 95)⟩,⟨Z1455,(R u127 Z3161 127),Z1455,Z1455⟩⟩,⟨⟨Z654,Z2031,Z3615,Z654⟩,⟨(R u18 Z985 18),(R (R Z2615 u55 55) u59 59),Z3883,(R u18 Z985 18)⟩,⟨Z1214,Z2875,Z4049,Z1214⟩,⟨(R u32 Z1504 32),(R u63 Z3235 63),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨Z309,(R u32 Z1617 32),Z3333,Z309⟩,⟨Z781,Z2281,Z3758,Z781⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2697 u100 100) u114 114),(R u97 Z3927 97),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u18 Z1299 18),(R (R (R Z2959 u105 105) u113 113) u123 123),Z4105,(R u18 Z1299 18)⟩⟩,⟨⟨Z402,(R u34 Z1910 34),Z3493,Z402⟩,⟨Z818,Z2341,Z3810,Z818⟩,⟨Z1126,Z2753,Z3957,Z1126⟩,⟨(R u32 Z1400 32),(R (R Z3092 u44 44) u59 59),Z4139,(R u32 Z1400 32)⟩⟩,⟨⟨Z622,(R (R (R Z2010 u99 99) u101 101) u111 111),Z3572,Z622⟩,⟨Z937,Z2435,Z3861,Z937⟩,⟨(R u32 Z1184 32),(R u127 Z2837 127),Z4030,(R u32 Z1184 32)⟩,⟨(R Z1473 u61 61),(R u127 Z3165 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z2047,Z3619,(R (R Z670 u69 69) u73 73)⟩,⟨(R u82 Z1009 82),(R (R (R Z2641 u99 99) u113 113) u123 123),Z3895,(R u82 Z1009 82)⟩,⟨Z1235,(R Z2883 u55 55),Z4056,Z1235⟩,⟨(R u32 Z1513 32),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
