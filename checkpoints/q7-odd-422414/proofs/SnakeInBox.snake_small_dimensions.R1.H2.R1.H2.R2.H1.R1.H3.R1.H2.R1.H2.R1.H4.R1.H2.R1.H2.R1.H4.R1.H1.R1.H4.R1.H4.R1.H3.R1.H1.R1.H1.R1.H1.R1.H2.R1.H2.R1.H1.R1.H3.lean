import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2400178 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7084382990303170461848) (lf 2007157) (lf 9518817198302440800262)) (node (lf 10134659219) (lf 14027399305) (lf 9664151568) (lf 10134659219)) (node (lf 10335993998) (lf 16443416787) (lf 13087719478) (lf 10335993998)) (node (lf 11812552846) (lf 6376087631) (lf 14362230870) (lf 11812552846))) (node (node (lf 10134610055) (lf 106115557073053) (lf 4722911483303528562744) (lf 10134610055)) (node (lf 1237015) (lf 14027432077) (lf 10201022488) (lf 1237015)) (node (lf 1368227) (lf 118211594469526) (lf 14362001466) (lf 1368227)) (node (lf 106114751733905) (lf 893029) (lf 1876070) (lf 106114751733905))) (node (node (lf 13624369291) (lf 614467) (lf 974959) (lf 13624369291)) (node (lf 14429642887) (lf 62128917192783) (lf 105563585773596) (lf 14429642887)) (node (lf 56628540153895) (lf 136903762043081) (lf 12885737536) (lf 56628540153895)) (node (lf 16443220149) (lf 1941675) (lf 16443220149) (lf 16443220149))) (node (node (lf 13892706443) (lf 1026937276964864194) (lf 8657838145) (lf 13892706443)) (node (lf 50031738707979) (lf 123709085524113) (lf 12886237248) (lf 50031738707979)) (node (lf 1417387) (lf 53332555816989) (lf 16644595832) (lf 1417387)) (node (lf 66524279136281) (lf 1974385) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 1597575) (lf 279256166205636650) (lf 8121147507) (lf 1597575)) (node (lf 12013723795) (lf 1663051) (lf 117657408552976) (lf 12013723795)) (node (lf 1228942) (lf 14564368533) (lf 123157516910646) (lf 1228942)) (node (lf 62126769446929) (lf 4722803383716721393744) (lf 1876058) (lf 62126769446929))) (node (node (lf 13355901063) (lf 4228341815) (lf 136905574121688) (lf 13355901063)) (node (lf 10268893331) (lf 61028331806795) (lf 117657945423896) (lf 10268893331)) (node (lf 10773348927599370633250) (lf 66526963769431) (lf 1876026) (lf 10773348927599370633250)) (node (lf 63225878470707) (lf 2007269) (lf 16644874360) (lf 63225878470707))) (node (node (lf 112710479093899) (lf 1728707) (lf 909375) (lf 112710479093899)) (node (lf 1253401) (lf 123709085573325) (lf 10469720092) (lf 1253401)) (node (lf 819747502366670982) (lf 123709622493337) (lf 12885917760) (lf 819747502366670982)) (node (lf 4353710855362368126998) (lf 1941613) (lf 4353710855362368126998) (lf 4353710855362368126998))) (node (node (lf 13892706439) (lf 47834057990151) (lf 3178789) (lf 13892706439)) (node (lf 1286173) (lf 8855378520966094717072) (lf 1335386) (lf 1286173)) (node (lf 12684992683) (lf 68725987057693) (lf 123159127523406) (lf 12684992683)) (node (lf 136901614297269) (lf 4722875450107657584688) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 1335443) (lf 1548349) (lf 7986896999) (lf 1335443)) (node (lf 14161436819) (lf 13893197963) (lf 9664512016) (lf 14161436819)) (node (lf 53328528777241) (lf 4353854988144777773126) (lf 131953610063926) (lf 53328528777241)) (node (lf 12953460905) (lf 123709890961617) (lf 16643981402) (lf 12953460905))) (node (node (lf 92919001391241) (lf 4722659250934311747616) (lf 1121530463204868280) (lf 92919001391241)) (node (lf 12282175639) (lf 114912858300615) (lf 10201382936) (lf 12282175639)) (node (lf 1417385) (lf 66526963769417) (lf 16643981370) (lf 1417385)) (node (lf 12416622771) (lf 66528037642313) (lf 16643981414) (lf 12416622771))) (node (node (lf 43431850270727) (lf 1679555) (lf 8658067569) (lf 43431850270727)) (node (lf 119309428007063) (lf 132505178595529) (lf 131951865233436) (lf 119309428007063)) (node (lf 12416589993) (lf 9150562459341049888920) (lf 737347) (lf 12416589993)) (node (lf 828762948696850582) (lf 16175177933) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 114908697059465) (lf 927851487757353094) (lf 3342661) (lf 114908697059465)) (node (lf 121508719730843) (lf 63228026216531) (lf 1335398) (lf 121508719730843)) (node (lf 15906250925) (lf 1008927826794610844) (lf 13825359950) (lf 15906250925)) (node (lf 101717107875993) (lf 132506789224625) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 9597689991) (lf 68723839311931) (lf 7986798647) (lf 9597689991)) (node (lf 117108525670547) (lf 14832738507) (lf 9664692240) (lf 117108525670547)) (node (lf 35736342700049) (lf 118761685926086) (lf 12885426234) (lf 35736342700049)) (node (lf 16174817457) (lf 15101264080) (lf 131956428636256) (lf 16174817457))) (node (node (lf 10403029131) (lf 106115490054320) (lf 1056887) (lf 10403029131)) (node (lf 12282159251) (lf 114363102478478) (lf 10201563160) (lf 12282159251)) (node (lf 1876141) (lf 119311441764505) (lf 117660629778496) (lf 1876141)) (node (lf 12685090997) (lf 1117024664621449384) (lf 16107143280) (lf 12685090997))) (node (node (lf 1187983) (lf 1876169) (lf 8658034785) (lf 1187983)) (node (lf 972878684850667656) (lf 132506252353741) (lf 12214255651) (lf 972878684850667656)) (node (lf 15637881001) (lf 423388948615217178) (lf 835651) (lf 15637881001)) (node (lf 100617260679318) (lf 1080994217999302828) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 936828446616682632) (lf 15638012103) (lf 83572547584016) (lf 936828446616682632)) (node (lf 990895282651873428) (lf 116562394103954) (lf 16644333688) (lf 990895282651873428)) (node (lf 11879637135) (lf 6510338139) (lf 123159664394326) (lf 11879637135)) (node (lf 136902151184565) (lf 132506990543024) (lf 136902151184565) (lf 136902151184565))))) (node (node (node (node (lf 1138823) (lf 9150449853405433594024) (lf 68727597867123) (lf 1138823)) (node (lf 10403094675) (lf 15638143177) (lf 105562780467216) (lf 10403094675)) (node (lf 10335993998) (lf 14295916693) (lf 113261912113206) (lf 10335993998)) (node (lf 11812520078) (lf 6376054863) (lf 136353804124246) (lf 11812520078))) (node (node (lf 11208351879) (lf 103915929829532) (lf 4722911483303528431672) (lf 11208351879)) (node (lf 30238247673875) (lf 15906611405) (lf 105563317338136) (lf 30238247673875)) (node (lf 1400995) (lf 1777753) (lf 737338) (lf 1400995)) (node (lf 132504104607913) (lf 1876195) (lf 16107044965) (lf 132504104607913))) (node (node (lf 13624500363) (lf 680003) (lf 974943) (lf 13624500363)) (node (lf 14429905047) (lf 53331750412305) (lf 13087506460) (lf 14429905047)) (node (lf 12282306727) (lf 119311441666201) (lf 131954281152576) (lf 12282306727)) (node (lf 1499191) (lf 15906463915) (lf 1499191) (lf 1499191))) (node (node (lf 13892706443) (lf 1630279) (lf 3162371) (lf 13892706443)) (node (lf 10537361555) (lf 132505178546321) (lf 1597603) (lf 10537361555)) (node (lf 1400971) (lf 51133398294557) (lf 1597564) (lf 1400971)) (node (lf 66524816023577) (lf 62129856946257) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 1204363) (lf 279256166205636634) (lf 8121147495) (lf 1204363)) (node (lf 14161207443) (lf 50033081294923) (lf 9664413712) (lf 14161207443)) (node (lf 10335993998) (lf 16443482325) (lf 12214640694) (lf 10335993998)) (node (lf 12953460909) (lf 4722803383716721393696) (lf 835674) (lf 12953460909))) (node (node (lf 13356032135) (lf 1581121) (lf 136905574121656) (lf 13356032135)) (node (lf 100615582834835) (lf 4058707078566841499718) (lf 10201284632) (lf 100615582834835)) (node (lf 1384611) (lf 53332287348761) (lf 835642) (lf 1384611)) (node (lf 100617462112403) (lf 4353927054535982366758) (lf 1876092) (lf 100617462112403))) (node (node (lf 112711552868493) (lf 1859779) (lf 778303) (lf 112711552868493)) (node (lf 119307280507029) (lf 132505178595533) (lf 123155772080156) (lf 119307280507029)) (node (lf 11879653543) (lf 136904298930377) (lf 13825065027) (lf 11879653543)) (node (lf 4353710855362368028694) (lf 68727060930637) (lf 4353710855362368028694) (lf 4353710855362368028694))) (node (node (lf 1695887) (lf 118211393167559) (lf 3326245) (lf 1695887)) (node (lf 103914386186389) (lf 8855446076609772716176) (lf 15033720928) (lf 103914386186389)) (node (lf 11611234445) (lf 123709890928797) (lf 15369617486) (lf 11611234445)) (node (lf 106115288719529) (lf 132507057856721) (lf 106115288719529) (lf 106115288719529)))) (node (node (node (lf 1597587) (lf 35738222026805) (lf 7986896983) (lf 1597587)) (node (lf 7748434236364146507923) (lf 927853687049044106) (lf 131951059927056) (lf 7748434236364146507923)) (node (lf 35736342732817) (lf 4353854988144777773078) (lf 12214747190) (lf 35736342732817)) (node (lf 11879653521) (lf 123709823844560) (lf 1015898) (lf 11879653521))) (node (node (lf 900812294115631238) (lf 4722659250934311682080) (lf 576529479565672540) (lf 900812294115631238)) (node (lf 14429659287) (lf 114912858267791) (lf 131951596797976) (lf 14429659287)) (node (lf 1482921) (lf 66526963769369) (lf 1015866) (lf 1482921)) (node (lf 12685058227) (lf 66528037642281) (lf 1015910) (lf 12685058227))) (node (node (lf 9731956875) (lf 1745091) (lf 8658067553) (lf 9731956875)) (node (lf 828746454143238280) (lf 132506252353743) (lf 10469916700) (lf 828746454143238280)) (node (lf 11879653513) (lf 9150593986187708924056) (lf 1597530) (lf 11879653513)) (node (lf 101167352135846) (lf 16175177901) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 114910844559503) (lf 963880284776317062) (lf 3318163) (lf 114910844559503)) (node (lf 121508719730837) (lf 50033618214931) (lf 16107044899) (lf 121508719730837)) (node (lf 12684992653) (lf 123160135106716) (lf 136353267253326) (lf 12684992653)) (node (lf 136901614297257) (lf 132506990739664) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 10134560903) (lf 68723570860061) (lf 7986667575) (lf 10134560903)) (node (lf 117110136348821) (lf 13758980237) (lf 85772107743256) (lf 117110136348821)) (node (lf 53328528744465) (lf 972895731106496662) (lf 548922) (lf 53328528744465)) (node (lf 16174686353) (lf 123709823844560) (lf 15033319520) (lf 16174686353))) (node (node (lf 10403045515) (lf 12953551032) (lf 1056879) (lf 10403045515)) (node (lf 14429642899) (lf 114363102445710) (lf 10940022812) (lf 14429642899)) (node (lf 1876149) (lf 123709622509769) (lf 12885639232) (lf 1876149)) (node (lf 12416622741) (lf 1080992018976014504) (lf 16643981426) (lf 12416622741))) (node (node (lf 13892722831) (lf 1745101) (lf 8658034753) (lf 13892722831)) (node (lf 972878684850651272) (lf 123709085556881) (lf 12215148598) (lf 972878684850651272)) (node (lf 15637749897) (lf 423388398255423514) (lf 1597542) (lf 15637749897)) (node (lf 1515577) (lf 7584211047) (lf 1515577) (lf 1515577))) (node (node (lf 936845489248256140) (lf 13490512009) (lf 85771570872336) (lf 936845489248256140)) (node (lf 990895282651873420) (lf 117661905731730) (lf 1335420) (lf 990895282651873420)) (node (lf 11476983951) (lf 6510338135) (lf 15369683030) (lf 11476983951)) (node (lf 106115288604825) (lf 132506722107568) (lf 106115288604825) (lf 106115288604825))))) (node (node (node (node (lf 1204359) (lf 9150418326558640242840) (lf 136905641074869) (lf 1204359)) (node (lf 12013707411) (lf 14564270217) (lf 13087408144) (lf 12013707411)) (node (lf 1261718) (lf 14832836821) (lf 117659958689846) (lf 1261718)) (node (lf 11409866894) (lf 1843297) (lf 14362312790) (lf 11409866894))) (node (node (lf 13355835527) (lf 4362592315) (lf 4722911483302723125304) (lf 13355835527)) (node (lf 47832447000599) (lf 14832738445) (lf 13087473688) (lf 47832447000599)) (node (lf 1466531) (lf 53332287348821) (lf 15033172026) (lf 1466531)) (node (lf 132504104607889) (lf 1908965) (lf 16108003440) (lf 132504104607889))) (node (node (lf 86321394720907) (lf 1630403) (lf 974911) (lf 86321394720907)) (node (lf 118209782145159) (lf 62127843434513) (lf 113260167282716) (lf 118209782145159)) (node (lf 11342766215) (lf 136903762043033) (lf 12885835840) (lf 11342766215)) (node (lf 34638441930775) (lf 1663147) (lf 34638441930775) (lf 34638441930775))) (node (node (lf 1171591) (lf 47834058006599) (lf 3187075) (lf 1171591)) (node (lf 10537361547) (lf 132506252353681) (lf 13825761358) (lf 10537361547)) (node (lf 7315365933) (lf 68725718605853) (lf 117661569302606) (lf 7315365933)) (node (lf 106115288719541) (lf 62129856716849) (lf 106115288719541) (lf 106115288719541)))) (node (node (node (lf 1335435) (lf 279256166205571098) (lf 8121147479) (lf 1335435)) (node (lf 12013756563) (lf 50033081278475) (lf 123154966773776) (lf 12013756563)) (node (lf 18143888220177) (lf 14832803989) (lf 15369420854) (lf 18143888220177)) (node (lf 11879686289) (lf 4722803383716721328160) (lf 16107044954) (lf 11879686289))) (node (node (lf 7305658333200028598407) (lf 35738356260921) (lf 136905573990584) (lf 7305658333200028598407)) (node (lf 118207768879251) (lf 4058707078566841499662) (lf 123155503644696) (lf 118207768879251)) (node (lf 1417379) (lf 66526426882073) (lf 16107044922) (lf 1417379)) (node (lf 98968060313746) (lf 1908841) (lf 16107044966) (lf 98968060313746))) (node (node (lf 918828891648401546) (lf 11953940565911115726914) (lf 576525630872207422) (lf 918828891648401546)) (node (lf 101715094462601) (lf 114912858316945) (lf 15369207836) (lf 101715094462601)) (node (lf 12416524455) (lf 123709622395033) (lf 13826023502) (lf 12416524455)) (node (lf 101717107957927) (lf 68727060930605) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 1187857) (lf 113812943986823) (lf 3178821) (lf 1187857)) (node (lf 121506572230805) (lf 1728595) (lf 1876131) (lf 121506572230805)) (node (lf 12685025453) (lf 123709890863261) (lf 13825261646) (lf 12685025453)) (node (lf 106115288719513) (lf 132507057856689) (lf 106115288719513) (lf 106115288719513)))) (node (node (node (lf 873787397950750854) (lf 35738222026797) (lf 7986896951) (lf 873787397950750854)) (node (lf 86321931657363) (lf 7315529805) (lf 9664610320) (lf 86321931657363)) (node (lf 53328528777233) (lf 4353854988144777674774) (lf 136351656640566) (lf 53328528777233)) (node (lf 16174686377) (lf 15101296856) (lf 15369764960) (lf 16174686377))) (node (node (lf 900812294652502150) (lf 4722659250934043246624) (lf 576529479565541436) (lf 900812294652502150)) (node (lf 100615582834823) (lf 114363102478534) (lf 10201481240) (lf 100615582834823)) (node (lf 1876137) (lf 123709622509781) (lf 13087801408) (lf 1876137)) (node (lf 12148170901) (lf 136905372803273) (lf 16107061360) (lf 12148170901))) (node (node (lf 9731956875) (lf 1679561) (lf 8658067521) (lf 9731956875)) (node (lf 972861642219094152) (lf 123709085573265) (lf 136349911810076) (lf 972861642219094152)) (node (lf 15637815465) (lf 423388948615282762) (lf 15033983072) (lf 15637815465)) (node (lf 101167352135830) (lf 15906480301) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 114910844559497) (lf 14027399367) (lf 3309933) (lf 114910844559497)) (node (lf 846763051944411276) (lf 118211795902611) (lf 16107462768) (lf 846763051944411276)) (node (lf 15906349229) (lf 123160135041180) (lf 13825441870) (lf 15906349229)) (node (lf 136901614297241) (lf 132506990739632) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 11208302727) (lf 68723839311901) (lf 2039929) (lf 11208302727)) (node (lf 954862087250813074) (lf 14832771277) (lf 10939990040) (lf 954862087250813074)) (node (lf 53330676293657) (lf 118761685926038) (lf 1597498) (lf 53330676293657)) (node (lf 106114751766673) (lf 125359560868002) (lf 136354475212896) (lf 106114751766673))) (node (node (lf 11476787339) (lf 12953551024) (lf 1056863) (lf 11476787339)) (node (lf 118209782145171) (lf 113813011087502) (lf 100066027552796) (lf 118209782145171)) (node (lf 1026919682631073954) (lf 136904298930391) (lf 123158187999296) (lf 1026919682631073954)) (node (lf 16443187381) (lf 1117020815994978472) (lf 1015922) (lf 16443187381))) (node (node (lf 13892722831) (lf 1876173) (lf 8657969249) (lf 13892722831)) (node (lf 1269787) (lf 132505178579089) (lf 475171) (lf 1269787)) (node (lf 1400875) (lf 1810525) (lf 16107724912) (lf 1400875)) (node (lf 35737953558553) (lf 7584211023) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 936845489248239752) (lf 14564335817) (lf 10939924496) (lf 936845489248239752)) (node (lf 990895282651824268) (lf 14564368595) (lf 12214288438) (lf 990895282651824268)) (node (lf 96768433111182) (lf 6510338127) (lf 14362132566) (lf 96768433111182)) (node (lf 136902151184553) (lf 1085497268139327664) (lf 136902151184553) (lf 136902151184553))))) (node (node (node (node (lf 1335431) (lf 9150449853405299277976) (lf 134705476960436) (lf 1335431)) (node (lf 10403111059) (lf 15638012041) (lf 113259361976336) (lf 10403111059)) (node (lf 1261710) (lf 16443449557) (lf 12214550582) (lf 1261710)) (node (lf 1450033) (lf 53332555800657) (lf 15033172058) (lf 1450033))) (node (node (lf 11208417415) (lf 4362592311) (lf 136904835801273) (lf 11208417415)) (node (lf 47832446984211) (lf 1695823) (lf 113259898847256) (lf 47832446984211)) (node (lf 1859747) (lf 53332287348809) (lf 827450) (lf 1859747)) (node (lf 1466419) (lf 1941733) (lf 1876082) (lf 1466419))) (node (node (lf 112709673787531) (lf 1663171) (lf 909407) (lf 112709673787531)) (node (lf 7896026202252887867526) (lf 62128917192721) (lf 117658213859356) (lf 7896026202252887867526)) (node (lf 12282290311) (lf 136904298930389) (lf 136352327729216) (lf 12282290311)) (node (lf 4353710855362368127014) (lf 129757540335786) (lf 4353710855362368127014) (lf 4353710855362368127014))) (node (node (lf 13892706439) (lf 56630687948871) (lf 3350935) (lf 13892706439)) (node (lf 85772310036618) (lf 8265082710607389065360) (lf 14362632278) (lf 85772310036618)) (node (lf 11879686315) (lf 68725987057749) (lf 13825163342) (lf 11879686315)) (node (lf 101717107974297) (lf 4722875450107926020144) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 1597579) (lf 279255615845777434) (lf 8121147447) (lf 1597579)) (node (lf 14161240211) (lf 13893214411) (lf 15369109520) (lf 14161240211)) (node (lf 35736342732825) (lf 1761367) (lf 12214648886) (lf 35736342732825)) (node (lf 16174686381) (lf 4722803383716452892704) (lf 933978) (lf 16174686381))) (node (node (lf 84122371432583) (lf 4722659250934311747632) (lf 136904768684216) (lf 84122371432583)) (node (lf 10268893319) (lf 4058707078566841466894) (lf 15369175064) (lf 10268893319)) (node (lf 1482915) (lf 66526963769429) (lf 933946) (lf 1482915)) (node (lf 1482805) (lf 66528037642343) (lf 933990) (lf 1482805))) (node (node (lf 1171471) (lf 1646787) (lf 8658067577) (lf 1171471)) (node (lf 119307280507017) (lf 123709085573321) (lf 10469818396) (lf 119307280507017)) (node (lf 15637749927) (lf 136904298930329) (lf 14362894422) (lf 15637749927)) (node (lf 101717107859607) (lf 13429734148748914294828) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 97316511015049) (lf 118211393151111) (lf 3293509) (lf 97316511015049)) (node (lf 103914386186381) (lf 50033618231379) (lf 835619) (lf 103914386186381)) (node (lf 11879686285) (lf 123160135106764) (lf 131955220676686) (lf 11879686285)) (node (lf 136902151184567) (lf 132507057660081) (lf 136902151184567) (lf 136902151184567)))) (node (node (node (lf 1105927) (lf 35738222026781) (lf 7986798679) (lf 1105927)) (node (lf 99516339626131) (lf 14027432139) (lf 136349106503696) (lf 99516339626131)) (node (lf 53330676293661) (lf 119311441649815) (lf 12214829110) (lf 53330676293661)) (node (lf 12953460881) (lf 15101296848) (lf 15033221216) (lf 12953460881))) (node (node (lf 9597722763) (lf 106115490054320) (lf 576529479028670524) (lf 9597722763)) (node (lf 118209782161559) (lf 936862535504150670) (lf 136349643374616) (lf 118209782161559)) (node (lf 1482925) (lf 136903762043093) (lf 113262583201856) (lf 1482925)) (node (lf 16443154611) (lf 136905372803241) (lf 136355548954736) (lf 16443154611))) (node (node (lf 9731956871) (lf 1745097) (lf 8658034801) (lf 9731956871)) (node (lf 972878684850667668) (lf 132505178595473) (lf 10469998620) (lf 972878684850667668)) (node (lf 12416524425) (lf 423388948615282714) (lf 1876163) (lf 12416524425)) (node (lf 101167352037526) (lf 132507057627309) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 792713258540826760) (lf 14564270279) (lf 3187075) (lf 792713258540826760)) (node (lf 990878240020267148) (lf 117661972979906) (lf 1335410) (lf 990878240020267148)) (node (lf 11879669903) (lf 121510263619740) (lf 14362034262) (lf 11879669903)) (node (lf 106115288703129) (lf 1085497268139327664) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 13355786375) (lf 106115557138589) (lf 4722911483303528562776) (lf 13355786375)) (node (lf 954862087519248530) (lf 15906513101) (lf 100065759117336) (lf 954862087519248530)) (node (lf 53330676293649) (lf 118761685827734) (lf 13825065018) (lf 53330676293649)) (node (lf 132504104607917) (lf 860261) (lf 15033401440) (lf 132504104607917))) (node (node (lf 11476885643) (lf 12953518256) (lf 1056831) (lf 11476885643)) (node (lf 12282159239) (lf 1712209) (lf 10469457948) (lf 12282159239)) (node (lf 1368103) (lf 123709622509721) (lf 15369502784) (lf 1368103)) (node (lf 12685058197) (lf 1941707) (lf 16644014200) (lf 12685058197))) (node (node (lf 1171595) (lf 1876181) (lf 8657969217) (lf 1171595)) (node (lf 50031738724379) (lf 132506252353737) (lf 1335354) (lf 50031738724379)) (node (lf 11611234443) (lf 68725987057755) (lf 1597554) (lf 11611234443)) (node (lf 66524816023607) (lf 7449927759) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 1204243) (lf 15638077641) (lf 100065222246416) (lf 1204243)) (node (lf 10403111055) (lf 14832804051) (lf 105565330604086) (lf 10403111055)) (node (lf 11812552870) (lf 6376087639) (lf 131955757547606) (lf 11812552870)) (node (lf 136902151184537) (lf 531488535422320690) (lf 136902151184537) (lf 136902151184537))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17061ed83dd0ad9 0xae22e1c27d04c1 0x16722e2c2bd04ea 0x12c22e3c597075e) (w 0xccc25945c98666 0x165a2e5c5b70b32 0x9822e4c5b10b92 0x6241f445cd8686)) (q (w 0x17461ed844c8b9f 0x174e11381df038d 0xaea2eac1db03a9 0xa5c2e145d78042) (w 0x13422edc2bb0bb3 0x13422eec58d06c2 0x2bc08445df842e 0x178e1d6841e8bc3))) (q (q (w 0x1796163811b071d 0x179e112822709f9 0x17a6205840d0af9 0x17ae1bc837b0aed) (w 0x17a42d884170b05 0x15e41bf85868bd3 0x106c28a45eb8bd6 0x103c28245ed881a)) (q (w 0xaf22f6c5ed0b06 0x103c28745db8bb6 0x10642d845ef8816 0x17be2f785150be3) (w 0xef22f9c0c30215 0x86411745f584f2 0xfec14f83f48bef 0x9d413e831e8bf3)))) (q (q (q (w 0x17f61d784248bf7 0x9d413882cb04c1 0x180610c82308bff 0x4f2301c2d307e5) (w 0xd3c06d460583ee 0x18261a683988c0f 0x422305c2d30731 0x2cc082460d8166)) (q (w 0x2c405985048c1f 0x1ac2b24611820a 0x184e08281070166 0x5230ac06b020d) (w 0x140a30bc54f09ce 0x17c00a461980d6 0x8ca30dc50109b6 0xd3c218461d844a))) (q (q (w 0xe941d485a903fe 0x18860d1823e8c3f 0x167a311c2df0731 0x13a400a462588aa) (w 0x158c00a44e98aa6 0x138400a462789f6 0x155400a44e18a6a 0x137c00a44eb89d6)) (q (w 0x5b4111451d8a3a 0x11c2314c23b047e 0x119e235824d08ce 0x1812235c1710479) (w 0xce42e6447183f6 0x181603585668b9b 0x18ae1c083830aed 0x1622316c2c904c1))))) (q (q (q (q (w 0x52317c57b06fe 0x18c613084ed89da 0x136e28084db0029 0x18ce0f680b101a5) (w 0x8f231ac15f0301 0x77c2c146378316 0x145231cc5390a0a 0x18ee28485050652)) (q (w 0x75231ec3450859 0x184083463f83ea 0x13ec0c5813c8c83 0x1ac0c046438b56) (w 0x14a40c584708c8b 0x644321447189be 0x15ec273813c89bf 0x16ac27d813c89cf))) (q (q (w 0xcfc1a785ec89f7 0x191e02f81068c87 0x762324c0a90209 0xc82325c121024a) (w 0x42a326c2450492 0x113c2a3464f80d6 0x7fc303465188aa 0x15d416985b88c0f)) (q (w 0x114c227859c8ca7 0x7040aa813c8cab 0x195e0b6842d085e 0xb2415c8299072d) (w 0x67c11e465980d6 0x12e422884b28cb7 0x48409281d28cbb 0x10741a7861f0cae)))) (q (q (q (w 0x187e0f6823b047e 0x6fc18680f3013d 0x195e122827281e7 0x197e2ad83db0ab9) (w 0xe54330c08101e5 0x27a331c0db01b2 0x6fc332c08301d6 0x18cc33181050612)) (q (w 0x198e0f6823b0162 0x199e10c821709ad 0x19a62958217099d 0x19ae29d82f10a89) (w 0x192e326864b0029 0x20c18680ed013d 0x15941ef857c813f 0x1534272801481db))) (q (q (w 0x17e60c785f889cb 0xa3c0b083d5078d 0x19b617a831c87ab 0x9fc1de43398672) (w 0x1602337c3f907ea 0x10aa338c4170822 0xfea339c3a50752 0x161a33ac27d0506)) (q (w 0x19de265859f06ca 0x19e61d3829f07b1 0xbae12b825b05d5 0x19ee09881370409) (w 0x39a33ec1a90415 0x92418d467f800a 0x6e4111431b848a 0x15a41c085868d03)))))) (q (q (q (q (q (w 0x11de23b84628d07 0xca342c06f01a5 0x86c21a4687850a 0x119423180008d13) (w 0x119613a865688c7 0xae2345c0290575 0x72a232c2bd08ca 0x77c25b41cb827e)) (q (w 0xdf42b3468d83ba 0x108a1bec68306f2 0xe8c1ce468383c2 0x19c084439d824e) (w 0x4fc0ae81848747 0xebc16383e88d1f 0x5a40b681808d23 0x52e0a581808d27))) (q (q (w 0x15d234ac1a100ed 0xb4c1c946978806 0x1a6e142807c8d33 0x1a76221843d0bf9) (w 0xcd419d828f04c1 0x9ac19a82608d3f 0x42a350c321063a 0x9ac18f46a38082)) (q (w 0x86c26046a58676 0x1aa61d784208d4f 0x982355c3350729 0x1ac15c46ad860a) (w 0x1ac601f81808d5f 0xfcc1fc81550779 0xcd419d82608d67 0x1ade13783208d6b)))) (q (q (q (w 0x98235cc34b04c1 0x6f420346bb85fe 0x41235ec429085e 0x1b060ec86bf811a) (w 0x10a421681590775 0x1b1614882bc8d87 0x1b1e223843d07d1 0x544364c155085d)) (q (w 0x1b360b181848d97 0x11aa316c2cf0c59 0x1b3e33c846b82ea 0xad2368c06b0579) (w 0x1a742ad46d385a6 0x1404252856103c2 0x30c0598323067a 0x1574122864d0632))) (q (q (w 0x154c1bf854f0da6 0xdfc30b46d5848a 0x127400a46d789d2 0x92436a449d894a) (w 0xe042c446d5848e 0x6e411e46d98ad6 0xd403c46db847e 0x1b76029807b0342)) (q (w 0x934000847708d9 0x11b60d9823a8003 0x11de2b983810b21 0x1b7e18e82ff0729) (w 0x1392095c12b0029 0x812370c4e90702 0x1b8e11e823b02a2 0x41a372c2df04c1))))) (q (q (q (q (w 0xe0428146e780a6 0xe0425546e98a0e 0xa741ca46eb894e 0x96c1a886ed8732) (w 0xdfc2b246ef84aa 0xfa2378c62b0ace 0x21c08446f3875e 0x4a237bc1070deb)) (q (w 0x5b411d446788ce 0x9f41ca46f9847e 0xdfc29146fb872e 0x37c26346fd8a42) (w 0xdfc25546ff8aee 0x11842a447018952 0x96c1ba470388a6 0xb1c1c7437386e6))) (q (q (w 0x1c1610b861c86eb 0x1c1e21481590859 0xe5a384c1ab03a9 0x1024226470b85b6) (w 0xde4229844c8e1b 0x1c4617883568e1f 0x6145828d0001 0x8c2145c33d0639)) (q (w 0x68c1fa428d88b6 0x7c13d80348e27 0xd341a48260803f 0x1ae61a386b884f7) (w 0x1092372c2d90dc9 0xd238ac3af0666 0x1f603e807b0032 0xae20a5c14b0309)))) (q (q (q (w 0xca38bc0410076 0x102c226415782ae 0x1c6e02d82ba8e33 0x40238ec05b0211) (w 0x28418a471f80a6 0x1c8e1af838a8e43 0xc52392c2c3071d 0xd7c219472784ce)) (q (w 0x1cae1b4838a8e53 0xe221f5c3eb0851 0x37c105472d86be 0xa418e472f8436) (w 0x9415a47318632 0xcb434147338572 0x1cde0ac823e8e6b 0xc6239cc3230729))) (q (q (w 0x9ca398c73104e2 0x1b0a139c2b50e66 0xcf41c94733867a 0x1cf613383108e77) (w 0x9ca39fc08b03a9 0x9843168741851e 0x1d160a783ba8e87 0x2dc1a94747885e)) (q (w 0x9321a9c3190642 0x115c20f424d88de 0xd6220fc3af0816 0xcd4398446f81be) (w 0x8260ae82088e93 0xe5c3a5c3050731 0x1d3e228844c8e9b 0x4143a8c03b0211))))))) (q (q (q (q (q (q (w 0x1d560f7842c8ea7 0xe723abc24b0739 0x4940d6439d848a 0x101e1d48406835b) (w 0xa4a17cc24905f1 0x92417b4293848e 0xbee12482fa85ef 0x17d20a4c1210291)) (q (w 0x91413845f5874a 0x176612385d884e3 0xeea1dcc3a50771 0xe9c1ec43bb874a) (w 0xef61d283bc87b3 0xce21d0c3a1079d 0x17c36640ad815a 0xf3e22e85e48673))) (q (q (w 0x17da2f2c2450bfd 0x11741ba45f7844a 0x17fe32686a086eb 0x2350c37b0629) (w 0xde439140018482 0x1d661bc83568d9b 0x113238ac4590e29 0x11a4094475b8836)) (q (w 0x936239824c8253 0x52090c1210029 0x49c00a412f825e 0x48e0918014824f) (w 0x52092c1250029 0x13c400a412d825a 0x11ce27b801488d3 0x52278c4f50029)))) (q (q (q (w 0x13e400a44bb8976 0x5623e801489eb 0x4f2003c0070279 0x4409e400d801a) (w 0x4f6271813c8023 0x17d223ec55709d9 0x92c09344e3829e 0x4f62ab813c824f)) (q (w 0x11ca234c55b08d1 0x157427844738abe 0x12ee26184ba89db 0x52261c56109e9) (w 0x11542fb4015890a 0x13d620785d289e3 0x1c5227bc4530d99 0x98c15a44f98816))) (q (q (w 0x17d601282708ba7 0x17de00680070249 0x187238ac2a307f1 0x294189475d8432) (w 0x1d860f182308ebf 0x394083803701ed 0x2040df809c8ec7 0x20608280f701f6)) (q (w 0x11323b2c36d0e15 0x69c2ea4767881e 0x1d2e3a582608bab 0xfe23b4c0df06ad) (w 0x8c090476b87a6 0x9a413280008edb 0xe8412684748edf 0xbc439e416582ca))))) (q (q (q (q (w 0xe8602b8108849b 0x1a2223ac403083d 0xf2c233468986ca 0xd1c1ca43cb879a) (w 0x119e0f6823a879b 0x32e08280cb01ed 0x3f407d80830139 0x178e2f183f28e7b)) (q (w 0x11341aa82a90711 0x2cc18e477185e2 0x17d62fa81088ee7 0xc7c18c808b05f1) (w 0x1dd60d2823c8117 0x1dde1fc827f07e9 0x8c230ec1870c39 0x2340ea477983b6))) (q (q (w 0x1df637283968ef7 0x8ec06c866101b5 0x1aae355877c8cc3 0x1dfe12b82750115) (w 0xe32212c1db0849 0x374105478186d2 0x1e160d2823e8f07 0x6b23c3c0c1063d)) (q (w 0x1e260ec81d70362 0x9822ecc2fd0bb1 0xcdc130478b876a 0xc941c443378682) (w 0x7fc11f432586ce 0x1e3618586bc86cf 0x170e182829d0b85 0x1e3e12b83b50d79)))) (q (q (q (w 0x1af23c8c3d107e5 0x93235ec25704fe 0x1b943c8424d8822 0x1e4e0b780fc8f23) (w 0xc441aa82890ba5 0x1e5617883108ba7 0x19b23cbc4010869 0x101421647998176)) (q (w 0x9bc2eb831e880b 0x1d7e195875e8baf 0x1e6e16381150719 0x22a2e9c2f10ba5) (w 0x10d23cec25704d6 0x95c1b8479f8806 0xe241f1843286e3 0x7bc11d43e38806))) (q (q (w 0x1e8e0ff823a8f43 0xad23d2c2990d59 0x9543a047a7851e 0x1aee14c86ba8e83) (w 0xbe23d4c06f0065 0x9b415d47ab85fa 0x1eb6178831284db 0x412081c0e30205)) (q (w 0x100c34147af8172 0x1ec618582608d07 0xfca3d9c36106b1 0x1ae23dac2610546) (w 0x7f421747b78592 0x1eee0e0842a8f73 0x74c0eb80b90359 0x1efe05881088f7b)))))) (q (q (q (q (q (w 0x136a3e0c43f0f3d 0x1f1601d87c381c6 0x127a3e3c33f063d 0xf7430c47c9879e) (w 0x1f36059849e8f97 0x1f323e7c03f0245 0xe1428a863b0666 0x1f3615d85028c77)) (q (w 0xf2a1bac33306e9 0x1f0a1d8c3b10766 0xdec1c743b381ca 0xdac13043cb8656) (w 0x104422647c386da 0x4400684da8fa3 0x1f2c3e647d38a1a 0xf7c28747cb87ba))) (q (q (w 0x140c30c85da8f9b 0x140412b82770f9a 0x1c3e945db8a1a 0x1dc42e985028fab) (w 0x10ec39445d386be 0xe5c28447298806 0x98428b83050e52 0x143428083c907a2)) (q (w 0x178a3b8c5130bb6 0xc8c2f1c7710806 0x145c28984410876 0x1f343d385028ee3) (w 0x14043b88515066e 0x10ec2e947718a1a 0x145c22384410892 0x1d041ef85028ba7)))) (q (q (q (w 0x174c28486b90a1e 0x144c191850d0a02 0x14522e9c7710a0a 0xc8c28b85d30bc6) (w 0x141c28984410876 0x174c3e585108ba7 0x111c21d872c8ba7 0x6023b8c2bf0bc7)) (q (w 0x1cb428b47a78336 0xafc223843b0646 0x174c28382d30a12 0x143a2e9c7cd0a06) (w 0x174c396c51107b6 0x1f2e1f781808ba7 0x6123ebc18f0301 0x1f6e0a587d98292))) (q (q (w 0x1e523eec2110419 0x11042e982630646 0xcf435945d3888e 0x1f7e169874107a2) (w 0x1f7c35a85d30a09 0x144c2ed850d0a02 0x143c1ed85110a0e 0x1acc1e487288fbf)) (q (w 0x1dc428a85db0a1a 0x14042e98505066e 0x144428983230a1a 0x1f7c284850f07b6) (w 0xfe22e9c5170a0e 0xf4415c83c702ee 0x14442e9828f0596 0xb2e28783db0eae))))) (q (q (q (q (w 0xb2c2e9c7cd0a05 0x176e03582ba8597 0x8fa394c50d0fa9 0x87c3e9477183f6) (w 0x7dc11d47d38442 0x8ea3efc21f0fab 0x54c00f47e1843e 0x1ca200fc07900f6)) (q (w 0x5223f1c221043e 0x104c3d6414f829e 0x3e40b9804c8f5b 0xb1423f47e581ee) (w 0x1c5c26d47e78a22 0x7ec39447e9810e 0x1e3421447eb83ee 0x4c40c7866e8f1b))) (q (q (w 0x1fbe1d683e88fdb 0xdf2173c29705cd 0x1eac18f47f180d6 0x1fce06084ea8f57) (w 0x17aa044c0890249 0x176418f47f58182 0x9bc35b86d10576 0x1ade3f881088bb3)) (q (w 0x13ac3fbc0e5020d 0x1adc3fa85eb0176 0x5743ed47f98fe2 0x1fc43fa844b041a) (w 0x161c3fc84cb01be 0x17ac35b80c30a4a 0x17ac10d859e8bd7 0x17ae29287f90996)))) (q (q (q (w 0x41c3f8c03f0fb5 0x1fe613b82708feb 0x6123fdc321063a 0x1b423fec1230242) (w 0x17623ffc245048e 0x6022ecc06b0182 0x1fd4274480182c6 0x176435b80c30176)) (q (w 0xdf403585890aee 0xde62f5837b06f2 0x8f21bec0610d89 0x1b3c1e983ef0d02) (w 0x1ade06081088bd7 0x412362c1130e09 0x2ec24e46cf8176 0x19cc2d447058952))) (q (q (w 0x20160c3875c9007 0xc8418e80250ff1 0xbd4182831c8ff3 0x2fc05c8616900f) (w 0xc00580c69013 0x74c05f80889017 0xb4432b408983ae 0xe641b5862c85a3)) (q (w 0x203e0418104901b 0x1afe05c86bf03a9 0x19c408c0270211 0x39c03381069027) (w 0x2e436b481589d2 0x100c2c946d7817e 0x1edc1cb48178b1e 0x195a3dbc379072a)))))))) (q (q (q (q (q (q (q (w 0x9dc32b427984f2 0xc32b837c9033 0xc243ee80fc9037 0x2054026836b072a) (w 0x6140ae81610dfa 0x112c40d84e9004e 0x424083808701ba 0xb2416a862b0c0a)) (q (w 0x18bc1bf85530c5a 0x154e3788379059e 0xaec38b802909d1 0x42408380870aa6) (w 0x1bc4315837f0c0a 0x173e16285ce8aa7 0xfa2302c267055d 0x106c3af462b858a))) (q (q (w 0x117e22f85b88c5f 0x14c237ec44b0f65 0x13f428c85250c3e 0x65c2a2475f8942) (w 0x1c23947b3892a 0x1a3eec5a7001a 0x17da40ac1910316 0x4240ec1910316)) (q (w 0x1c28e481f8a52 0x207c410c529001a 0x208e3948229103f 0x20960fb81fb03da) (w 0x186c413c2290a39 0x41c057882980be 0x194084482b820a 0x136a417c0af105b)))) (q (q (q (w 0x8a42834827904e 0x5240be48318a46 0x1a2620186889067 0x5a4417814902fd) (w 0x20d611e81ed03f6 0x1c091812102fd 0x209241bc13d001a 0xd842834825906a)) (q (w 0x5fc01d876c906b 0xbc43ac476d8302 0x8a40c587ea8eb3 0x11c6412847103da) (w 0xffa412c011106d 0xbfc17c43ff85e2 0x3400884e0906f 0x138241cc53f000e))) (q (q (w 0x194097483b80ca 0x1a242a2483d80be 0x20ee02f883a907f 0x21060828109011e) (w 0xe32421c06b0211 0x10fc41f48458586 0x8a427f81f50a8e 0x38c28c84c10a76)) (q (w 0x11c408281091076 0x13fc1148518907f 0x11c441f80b1108f 0x5440a6817e907f) (w 0x11c441f85489093 0x20fe0b0818488e3 0x2bc054861b020d 0x11c411381050162))))) (q (q (q (q (w 0x5440a6817c9097 0x213e2f38470909b 0x21461af836109ad 0x14b429586910901) (w 0x894224843f0a62 0x214e3df884e8d23 0x215609c83d30cdd 0x215429683af0b9d)) (q (w 0x10fc0ec81790a56 0x89428f85310892 0x7c40fa808d0902 0x213c058806b00b2) (w 0x11c4112884b10a6 0x214c032805f0a3a 0x89440f8471044a 0x213c0f881e708e2))) (q (q (w 0x11c6061810883e3 0x23c238806b0ff1 0x20e22e7c0c30c96 0x112c1ab484b83d2) (w 0x164419984aa909f 0x30c3a885ce90a7 0x1d4637283fa8b9f 0x215e225843f0e49)) (q (w 0x120429885250666 0x14b242cc4a10a3e 0x173c08243cf879e 0x6c40ec45cf8186) (w 0x216e0f88207028e 0x60a392c7250a3d 0x173a42ec14d00ca 0x211a2e7c0c3105a)))) (q (q (q (w 0x19441448478bce 0x217e2e781091053 0x208641082290e51 0x57c41380c110bd) (w 0x20a4410818b02fa 0x173c42381f903fa 0x1ca4114852890bf 0x5840bf48618022)) (q (w 0x7f442f88610316 0x217e2e7884703f2 0x215e18e832310ad 0xc74086833d0a12) (w 0x4143e2808f097a 0x20cc02c861908fe 0x1f1611480050176 0x127c3e288290301))) (q (q (w 0x8a4394818b03e2 0x173c42381f903fa 0x7f4114872902c2 0x1f162e7884703f2) (w 0xc7442b833d0a49 0x41425f808f021a 0x120405d88610442 0x164414823d0a3e)) (q (w 0x215e423817900d6 0x209c0c5815f1065 0x42405d80271042 0x217c3e284a110ae) (w 0x211c0fc81fd03e2 0x21343ec47c58b9e 0x2ec0608827007e 0x20862e78109020e)))))) (q (q (q (q (q (w 0x41442bc08f0ff5 0x186c03580bb10bf 0x8a42e7882100ca 0x1940a681489043) (w 0x1c92430c18102fe 0xccc225843f00d6 0x5341e0866e8e4b 0x218c392818290c7)) (q (w 0x76c29584f90a5a 0x14c40f884a10a52 0x216603588588e4b 0x1c9641087c50e49) (w 0x1b439288590301 0x7c441087c5070a 0x1c940cc83ce8e4b 0xccc2e788470896))) (q (q (w 0x208425087c50a62 0x100c29743cf83e2 0x14c40ed84450846 0x14cc21f87c51042) (w 0xebc29547259042 0x6e411e818707d2 0x1b3a42cc449087e 0x60c111882901e2)) (q (w 0x8140c8814d047a 0xe541cc82bf10b2 0x1f1429881f10cf6 0x216641085cf108e) (w 0x20a4367c0e30d9d 0x53411e81830446 0x1f1433d82050322 0x218e2e7884703e2)))) (q (q (q (w 0x30428e803f0fb1 0x1f6608481070176 0x8f40cc88590a59 0x1c9419188630372) (w 0xf3c29285cf108e 0xa8407e43cf9042 0x3d2392c36d072e 0x17c414804d01c6)) (q (w 0x6ec0dc87250fb2 0x149425f88630266 0x19ec1e7811b021a 0x20840f884a10f8a) (w 0x20ca1e7c06d0b9e 0x147401f87c5909a 0x42408380bb0182 0xf3c240819700b2))) (q (q (w 0xf3e2e788471042 0x19402c805f0029 0x2086061864a8fb3 0x192a426c2f504c1) (w 0x2166061805300ae 0x19c01287ab0ff1 0x13241b485928ff3 0x1a5c2b8485190a2)) (q (w 0x218e428838a8d2f 0x2196222843f0845 0xdda433c3230845 0x1cc2434c3950dda) (w 0x10fc341486b85fe 0xfa2341c32d088a 0xdda436c449087e 0xa94026486f860a))))) (q (q (q (q (w 0x1a82438c0f501f2 0x95c1bb46a1814a 0x214433b487384aa 0x214643986fa8cef) (w 0x1ce243ac1fd047d 0xb84130473986ba 0x9c0c1487785b6 0x1d5c1e348798042)) (q (w 0x10b4141874490f7 0x95c3a347458856 0xc1e3a28407060e 0x1da2203c3bd07f9) (w 0xb8c130474785e2 0x22c002827085c7 0x11642df487d85f2 0x14f232ac6550b3e))) (q (q (w 0x35a312c7030c4a 0xcb4250470383e2 0x18142b9487f8a62 0x1454196849e9103) (w 0x84421a85169107 0x1004394818b047a 0x10bc21481fd03f2 0xe541ae843f04fe)) (q (w 0x5a443044018732 0x7e4394818b047a 0x9841858707085a 0x143437683950802) (w 0x5b439444018a02 0x8ec11f81c102aa 0x14141e7842d085e 0xc8c20085090656)))) (q (q (q (w 0x2216114822509fe 0x41c3ed80bb0f9d 0xbfc2ec806b0bfe 0x1f8c439826105d2) (w 0x8fc0c88199032e 0x1bb41cc83950476 0xccc2828509079e 0x127c44285151106)) (q (w 0xc8c27f850d0a02 0x21ea2ecc229044a 0x8fc0ec817b0bd6 0xba43d78199011a) (w 0x16430b88090526 0x173c032805f00d6 0x8fc0e7817c82f7 0x6640cb82e88bd7))) (q (q (w 0x206c441c03f0bd6 0x5ec08481071012 0x15ec2a7826106d6 0x206c3fe417b8b9e) (w 0x3c407348858ffe 0x2e405f88851106 0x1bb41cc8109020e 0x130a078c323072a)) (q (w 0x19ba441c49d065a 0x1a04442c13902ea 0x7bc44187af01c6 0x1641748199047e) (w 0x3c4032805f00d6 0x3c619186ed0732 0x42405c80bf1105 0x7bc174806b1036))))))) (q (q (q (q (q (q (w 0x8f411d8199032e 0x17642e7817b01e2 0xc8c1ca86ed0732 0x5ee0af85ea81e3) (w 0x79411d821f10e5 0x221e0f7842e8bd7 0x3427380111105 0x8fc0b685eb102a)) (q (w 0xb2444c2590476 0xb603280bf028e 0x222e3d780e310a1 0x34084818b02f5) (w 0x220c30b417b80be 0x794016888b02f6 0xa042e788871112 0x3c412c827f04ea))) (q (q (w 0x17641918399072a 0x3c60908088805b 0x205409e800d0022 0x8ec11f81c102da) (w 0x9d60f78673085a 0x220e2ca83291005 0x221e194832d0959 0x221c25b832b0b39)) (q (w 0x22262e78582910f 0x22362bc83330951 0x9d444388890b9e 0xb62ec8323005a) (w 0x64413ac1eb047d 0xb62ec802d111f 0x1382448c6ed04c1 0x2e436048938672)))) (q (q (q (w 0x42405f88928d83 0x14da449c6c11076 0x424421804f0c0a 0xafc44981cf0a82) (w 0x14e4195853d0732 0x112c2248323079e 0xe5413f87b09127 0xc723d8c3990dda)) (q (w 0x10ba420c0c31082 0x151c29e842d0f62 0x210429c832d0656 0x14fc29a84a31126) (w 0x17641128323005a 0x6dc04881ac805b 0xeae13383aa835b 0x176612b825b05d1))) (q (q (w 0x160a420c6d10a6d 0x1592443c887111a 0x185a2b2c4a70656 0xcac2cd488d8c96) (w 0x5d44124893896a 0xf601e817e912b 0x164090824f0065 0x364084808500be)) (q (w 0x50c0a381f10e06 0x211c05881d703aa 0x207206cc1f10646 0x21409e84e71106) (w 0x173c38181d5036a 0x62c0c883230162 0x18ea042c1f1047e 0x6fc0e08703085a))))) (q (q (q (q (w 0xc8c04285090e52 0x8fc0c581910476 0xb411480d903e2 0x3661408032810b) (w 0x8fc3308191032e 0x414041883a836b 0x211c05881090e06 0xe640da83948c77)) (q (w 0x6d60f8882f0c76 0xb41128323010a 0xf601e8182805b 0x21612a827b0c45) (w 0x18ee09087ff09c9 0x1c0e0ce81a10e51 0x20761cb83350c59 0x8ca441c6b50731))) (q (q (w 0x136a44bc217022e 0x3f244cc0a9015e 0x20fc40a804d043e 0x226e28688470306) (w 0x20da2a9c30f0aa5 0x1b541bc4837811e 0x202606188088dab 0x1e923f5c1ed0fd5)) (q (w 0x92435d47a5848e 0x226605888988d77 0x17da3aec4550eb9 0x113c3cf45f78022) (w 0x1eb61bf87ac8f3f 0x1f5a44ec0af0741 0xdec192489f82c2 0x1dfe13e877e864b)))) (q (q (q (w 0x1e3a126c3810499 0xf74315478f84b2 0x1ec61d287b08c57 0x21523a2c6730e89) (w 0x106c39a48558262 0x1b7600186dc8e6b 0x1d82450c44f0e19 0xdfc1ad476188b2)) (q (w 0xe7e1cf83b09147 0xc421d8c2250899 0x111c1f148a58706 0x111e09e85f687c7) (w 0x18ba192c4530649 0x4e43f6437b86f6 0x18be22987808bef 0x1e523b0c11d0ec1))) (q (q (w 0x11541d8437f86fe 0xf8e21d83e28763 0x1f4a3c0c1470f11 0x7c411f823b0322) (w 0x46c08a849f097a 0xb4225843f071e 0x16423f8065108e 0x9c06347958452)) (q (w 0xf3c11f818303e2 0x4240838087047e 0x18ba3f6c8470fa7 0x1f8c25e8517022a) (w 0x11fc22581f10476 0x211c1148191032e 0x66423f85110f92 0x211c016844b032e)))))) (q (q (q (q (q (w 0x2044419462f8452 0x18bc3e9417d82fa 0x8a42848795108e 0xa240bb887a8c5f) (w 0xf24224844b055a 0x25c07188708f2b 0xf9a04bc00b043e 0x61c224843f0f2a)) (q (w 0x211c37b81990a22 0x1e5637b804f0452 0x10023e4c7bb0475 0x143a200c505067a) (w 0x304282831504ce 0xb422584450766 0x42405081070452 0x21c640580e68fa7))) (q (q (w 0x424083823b079e 0x229e41487d3108e 0x144a454c30f10e1 0x145428383650f82) (w 0x12f445385170422 0x8a43ca88290fa6 0x1f0445484008f83 0x20a408481070fa6)) (q (w 0x8a431788470f2a 0xc3c10f88708f2b 0x208c0fc84010476 0x424114818b0322) (w 0x100642386f7020e 0x39c04d836b1135 0x98c01382bb0c5a 0xc54063880b0dde)))) (q (q (q (w 0xb42258445061e 0x64441181970a1a 0x41c11487ff0316 0x211c08480a10dee) (w 0x1fc4413409b8802 0x1bdc04d85050182 0x140c30c8109020e 0x26e31782290f2a)) (q (w 0xd94281876f06b1 0x3741be82ef05e6 0xc5441582630a0e 0x28444c80a90626) (w 0x141425e80d30a2e 0xd34019821f037e 0x6d4417823b067e 0x644411809b03e2))) (q (q (w 0x112c22281970316 0x13644238225005a 0x26e31782290a16 0x20c40dac2ef0001) (w 0xb422280a10626 0x9a4132850b09b2 0xabc156882900fe 0x1864224844b009e)) (q (w 0x8fc1e785050fda 0xbce11488470136 0x40da83630ed1 0x41407184bd0a0e) (w 0x994134807f05e6 0x20a428282af055a 0x1fb41e7804f0c32 0x112c224809b047e))))) (q (q (q (q (w 0x8a428584d9108e 0x6d6001867e8137 0xf140c242658216 0xab615f82b904d3) (w 0xbce0cb81990fcd 0xab428183638fda 0xab604d8229108e 0x8a442383630135)) (q (w 0x1006015814e86c7 0xac08487e9020d 0xab41b185030576 0xab604d82bf0452) (w 0xfe41fd81591129 0x144411f823d0db6 0x164179847f058a 0x26c15f82ad0c32))) (q (q (w 0x26e11488470a1a 0x8a62ba82c30931 0xab60f581e51049 0x1382179c6b90ea9) (w 0x1e7a1b1c00f0026 0x2e438444d98436 0x50c3b584468a17 0x4c285808903aa)) (q (w 0x212c30cc0b90016 0xf4c1fd853f076e 0x109430c462f87f2 0x14fc0168445087e) (w 0x18bc2a383fb075a 0xfd2212c2250136 0x6c441c81590782 0x5fc04481d902c2)))) (q (q (q (w 0x2e40058013044a 0x10fc1c446198136 0x1114188462f8896 0xf3c29c802d0896) (w 0xf140c0467f844a 0x99c29b806b057a 0x14e4335867f04c6 0x19fe1128541079e)) (q (w 0x1ac149c2970525 0xf4c0b0818110f6 0x50c33f850b1072 0x26c00582250c32) (w 0x1c840854425884a 0xb4225844504ce 0xfc2f985390a82 0x6040c1814709c2))) (q (q (w 0x894212883b0136 0x1abc16886d08c33 0xb4430c853685a3 0x138401f80430be6) (w 0x20ec0c18181028e 0x109604d8225084a 0x186622584450629 0xd5c178862f0b35)) (q (w 0x2443fd467f8896 0x1c261e781d50c96 0x1d561d283a707e9 0x8fa3b5c6db0849) (w 0x1ddc1de876f83de 0x209404d817507ea 0xfd621287550ed6 0x1e562ba82670b65))))))))) (q (q (q (q (q (q (q (q (w 0x7bc2fbc3d30bed 0x1dac41283f50472 0x9d421287550136 0xc7a11cc4250136) (w 0x50c337427584e2 0x109601081d687eb 0x1504337c6050a71 0x38c3d7476b879e)) (q (w 0x11243b581d48f83 0x20ec05c804f0896 0x16424182c50136 0x1dae112806b0a6e) (w 0x6ac29f81cd060d 0x20ec2a1876b0136 0x58441c41cd844a 0x5fc3de81f30fa7))) (q (q (w 0x150c3b5809b0356 0x734112883b0472 0x7a43e941cd8472 0xfc270808d03aa) (w 0x26c0a381430216 0x99c390876b844a 0x604016844b088a 0x8940e681830a82)) (q (w 0x17cc01f87088e43 0xa9c39085390186 0x60c0a38181044a 0x1192390c09b039a) (w 0x2e406184e10086 0x89439085370ed6 0x7340c181470302 0x73604d876f0136)))) (q (q (q (w 0x28406187270a71 0xfc1b181248e43 0x20ec0c18181028e 0x17f42a0476b811a) (w 0x111421f81d503b6 0x150c3b58547005a 0x89404d81cd0472 0x1f4e14488a28ed7)) (q (w 0x1db23f3c1110981 0xd8c270876d807e 0x26c3b580bf0172 0x99c420476b844a) (w 0x10c2a0861904c6 0x14e441d84e10302 0x28405f80c30172 0x1fa6112809b005a))) (q (q (w 0x19ba3f6c76b0216 0x112c22485410e12 0x193c29b82c50136 0x19402f8483044a) (w 0x1fa43f6804f00b2 0x8e411285430ed6 0xab4032847c8cdf 0x111421f85fc855b)) (q (w 0x19bc0b4823c88fb 0x1b0415645fd82fe 0x60c337809b0bfa 0x6cc11b42ad807a) (w 0x26c15681d30f7a 0x142c00842ad8cde 0x16cc1d785be8bfb 0x1fa602f87f68ed7))))) (q (q (q (q (w 0x12723f6c23f0cdd 0x13b423484c309f2 0x13e608281090076 0x94c17483510731) (w 0x13ac09086ef049e 0x414084803b00b2 0xe6227cc84309f2 0x1bbc174839710de)) (q (w 0xeac2b4482b9116 0x16642e385970af2 0x4fc22484451056 0x13e408280e31086) (w 0x51c0ed81f1079e 0x42402c8239039a 0x26c15687ed039e 0x15bc302857e8757))) (q (q (w 0x22222e3c44b0892 0x11242e3847d1102 0xf3c421802d0896 0x13c11c81cd03b6) (w 0x26c3f681cf0212 0xd8433f45c7855a 0x171c2be858b099e 0x3741d58385005a)) (q (w 0xf3c27c810501c6 0x7340a381db03e2 0xab43f681cf0472 0x16408443ab8136) (w 0x15cc16284970b8f 0x1d2c1cb46058b6e 0x19fe009888b0dde 0x16403d81730479)))) (q (q (q (w 0x19fc2cc82c30926 0xafc2d2856f0022 0xb427c847d0e97 0xf3c0f281db028e) (w 0x73c0a188430c0a 0xeac04d82ad047e 0x181611c81cd0cde 0x15b433f82c10b2d)) (q (w 0x13e4302874b0b42 0x73c1e7884303e2 0xafc11f81db03ca 0x19bc0e682390756) (w 0x26c15681470286 0x17142f98656839b 0x8e6021803f057a 0xab605c800b0e11))) (q (q (w 0x51c06187ab0ff5 0x9c412b82f88757 0xba41c943ab8756 0x13e612b825b05fe) (w 0x21b22b6c0b10209 0x1e7a2e2c1cd030e 0x18ec044460586ba 0x41c0848041017e)) (q (w 0x2240a381208caf 0x26c28586568cdf 0x20e429b87ff00b2 0x8940e68193031a) (w 0x193c0e781848a17 0x19fe35787170086 0x1d2e04d80bf10b5 0x76c016847d0a81)))))) (q (q (q (q (q (w 0x26c0f482250a8e 0x7340c9818d1072 0x2fc3fe447d844a 0x11f428547ab8172) (w 0x89424185370d5e 0x26c2fe865688fb 0x1ac24781910316 0x7340cb84870ffe)) (q (w 0x195e3d581088a17 0x1ffc357850b0cfe 0x11f40cb848700d6 0x73404d82c70582) (w 0x1ffc32b447d857e 0x2fc00a450b80d6 0x1b0232bc1090dee 0x195e32b87d902f2))) (q (q (w 0x1ac0bc86c109c9 0x2fc272467f80ca 0x19fc28581090dee 0x73404d8657058a) (w 0x2e405f84e08a17 0x142c0cb80590212 0x142e0e6809b044a 0x1e401a82850731)) (q (w 0x14dc16284830326 0x10401c80b10d5e 0xc15f81070212 0x26c112853d00be) (w 0xd420c9c47d039a 0x17ac11d83bb0f76 0x17ae182819103ca 0x5ec2b582c5091d)))) (q (q (q (w 0x2c402086af0bd6 0xe641cb85cf020e 0xafc1f0809b0212 0x64c0c8819700be) (w 0x15e20bdc1cd0a16 0x193c2f980a10c32 0x15a42ed871704c6 0x65c0bd848d058a)) (q (w 0xb4285805f0326 0x11f415f81cd0136 0x64e0f281d082f7 0x1ff223ec0690d15) (w 0x2054006850b8022 0x17ae0c58191027a 0x11a22e2c17b0b89 0x62c40a800d0022))) (q (q (w 0x15040f286578322 0x44261467f8b42 0x1a2e2d48007001a 0x5440c581e503de) (w 0x13840a3883e8f77 0x1fb6112883b0136 0x1fb40b886a310f5 0x7a441c81671076)) (q (w 0x8940e681510136 0x1a8c0e783388d47 0x26c0f488390fda 0x73e0e6822502a2) (w 0x2292351c09b0d82 0x19ac3e946c18cd6 0x37429d822510f6 0x2e435181790216))))) (q (q (q (q (w 0x20e40b38171039e 0x1eec2a3853903d2 0x26c11283cf02a2 0x2e43bd41cf839a) (w 0xc14884648d47 0x1eac351864e8ef7 0x1eee3ff806b0cde 0x1abc3e9c1710cf1)) (q (w 0xc11c829110f6 0x26c29b87bb00d6 0x8e611283e1039a 0x51c3fd81ad0e89) (w 0x26c06181d503ae 0x99c36047ed87c2 0x8e415387ed0a72 0x1504112802d088a))) (q (q (w 0x2e40854239844a 0x89411c85468d83 0x242614239839e 0x1fb62d485fd0cde) (w 0x2430b88090c99 0xd841cb84ea9057 0x20ac178884f06ba 0x1f8423984bb01be)) (q (w 0x1ffc09e84e905d2 0x19bc004824f04a2 0x26c3f686730bfa 0x62c0cb81cf07c2) (w 0x1fb60e682390322 0x112421f87ef0f91 0x19cc006817b030e 0x7340c887ed0316)))) (q (q (q (w 0x16ea3e4c239039e 0x16fc1b2884f05e2 0x73c3f084d501be 0x26c06185830b22) (w 0x62c3e485a9001a 0x73411c81910fda 0x11b6236800c8f93 0x8e40c8818b0b52)) (q (w 0x1f240ea87ed039a 0x323f7c1cf0136 0x1fbc3398745036e 0x1fb43e481d703aa) (w 0x73c11c818b0322 0x73e1f081cd0136 0x8942e283af0cfd 0x8e60e681cf0136))) (q (q (w 0x19bc0bc86a30215 0x26c09e823903ae 0x8e60e681910316 0x7940eb81790211) (w 0x73404d87530472 0x10fc37985408473 0x7340c382250892 0x73c11c87c982f6)) (q (w 0x1f263e481ce8473 0x15641cf82ef0b15 0x10743b583af09de 0x16842f58313035e) (w 0x10fc1f483e7075e 0xb42258449088a 0x2840e7817b030e 0x8e40e681790f92))))))) (q (q (q (q (q (q (w 0x6bc379857c835f 0x5ec0c38449087e 0x26c11c80c3039e 0x100c2c2417b839a) (w 0x168423641af8b02 0x74c3e481910316 0x5ec11281cd0cfe 0x8e405c80bf08d2)) (q (w 0x73c2e283af0136 0x1d2c05c812e82f7 0x2240d881e903b2 0x6540c788390136) (w 0x8940e6817b0a86 0x99c01686188363 0x150404d85f30a72 0x28408541cf844a))) (q (q (w 0x150c1688537039e 0x89404d85f302f6 0xa443938536839f 0x14e4016844b088a) (w 0x42c050809b0be6 0x42c3d582250a82 0x8941b1809b039e 0x14ec37e84c0839f)) (q (w 0xb4c3fe853d01c6 0x1b442ed82890082 0x8941b1817b0a86 0xb4211cc1cf01ba) (w 0x150c04d82b108e2 0x8e611c822502f6 0x228a158c3cf03a9 0x14ec15885390cd6)))) (q (q (q (w 0x1ff43d582890356 0x14dc11c87170d5e 0x6540c788390136 0xd8c0e6817b0a86) (w 0x8e60e780dd044a 0xac6016844506fd 0x14e429d82670a8a 0x8942a0809b0e12)) (q (w 0xbea168c239054e 0xac2177c09b0756 0x1fec29c42b184ce 0x14ec2a282ef0562) (w 0xb44005803f030a 0xa9c0e782250a82 0x111411c87210472 0x150404d802d0896))) (q (q (w 0x6ac0ec41cf844a 0x73c41d81790172 0x6540c788390136 0x8940e6817b0a86) (w 0x240a381b0839f 0x6c604d81cf0006 0x1ac2f581e50f75 0x7340bd81990b4a)) (q (w 0x11920e7c1b10136 0x73c001804108e2 0x1ac083809b00d6 0x440d58192839f) (w 0x5e427680b90327 0x26c323810700ca 0x6642d281910316 0x8960bd81cd0362))))) (q (q (q (q (w 0x5e407f819309d9 0x16940c8818b00ca 0x99c1bf41938332 0xab42bf858d0b6a) (w 0x16b4016844509da 0x5ec0cc81cf0ade 0x8e60d8809b039a 0x8e400280090cdd)) (q (w 0x26c0c985eb03ca 0x7340d881990b4a 0x64e3a9822502f6 0x28406187270afd) (w 0x16b40e7856f0326 0x112c22281b10332 0x5ec0e6809b005a 0x26e05b81d4805b))) (q (q (w 0x1ad20bdc3650f3d 0x100c2d5419386da 0x1f720d8c5a90b4e 0x4426186270806) (w 0x6c60d88007001a 0x7362dc84030b69 0x73e26a83650b21 0x896225843f0f35)) (q (w 0xc8432682770d59 0xcb43d64239863a 0xac60118424855b 0x107a168c0bd03a9) (w 0x54c33042ef865a 0x128217dc23f072a 0x1e943574313805a 0x12bc37587010676)))) (q (q (q (w 0x1c1411c432d8722 0x12bc14c86bb0522 0x127440388908473 0xae413580610e0a) (w 0x154c25284af056a 0xde419687010bae 0x8e438286a486c7 0x154c2eb83630522)) (q (w 0x8e61bc832d0e02 0x1bdc013803f0c75 0x6040c18109020e 0xebc363818700d6) (w 0xc2c3808733096e 0xb3c169862d0966 0xa9c2588239057e 0x1bac1bc84a5095e))) (q (q (w 0xc3c06087048473 0x34008849c865b 0xd8e2578007095e 0xdfe00880070245) (w 0x147a106c02d0419 0x1d54412439f849a 0xf9e20c85ae8757 0x7260d484150391)) (q (w 0x34008800709d5 0x4540888478884b 0x3e401c804c8897 0x3400a40f981fa) (w 0x10962ca842488db 0x34008800708d1 0x443ee44ef8b42 0x175e1bc844c8b8b)))))) (q (q (q (q (q (w 0x1d3a30cc2d707f5 0xb4105463b805a 0x105420d85808cd7 0x10b43d8842e8d8f) (w 0x1c401946f3869e 0xe9421440718502 0x65c11e46fd8752 0x22601e80888e03)) (q (w 0x8f2384c0590f4d 0xf7c1574717833a 0x19c13642af84ce 0x9dc1cc426d8c5a) (w 0x153c37286d304c2 0x3b422647218af6 0x1d2e08f875c8e4f 0x20bc3b5c0e50c2d))) (q (q (w 0x1dae3b581068f37 0x19223d8c75d0b09 0x10642be47c981c6 0x1fb602c81068fbb) (w 0x1b9a3f7c89d0c2d 0xf6c31d480781ca 0x20fe1a7842c9063 0x1154420c02d0461)) (q (w 0xb422648478432 0x9cc12b87209097 0xe62390c2d30a9e 0xdac43b484f85aa) (w 0x21b61cc885b872a 0xb410580dd0c25 0x12a43e484c68417 0x122430b81190226)))) (q (q (q (w 0x184e02c806500be 0x1132081c0a90205 0x77c423486f8de2 0x12a43cd84c690e3) (w 0x41c04381190226 0x82a3cdc6130212 0xec410c857d07be 0x77425486f306f2)) (q (w 0x153c42381db0c72 0x16040d486c70a72 0x1e0c083420b8a0a 0x16040d4820b0c26) (w 0x141401685390432 0x884273420b8a42 0x8840fd84e68c73 0x1e0e3ef823d047e))) (q (q (w 0x5fa440c1bb01f1 0x62c273413f827e 0x1e0e3c187df0322 0x82601682090301) (w 0x4fa31cc21f0c71 0x76c34081c702d2 0x39a09fc23d047e 0x1ac08386f71036)) (q (w 0x15f20e3c8510de2 0x66440dc57f07b6 0x11442eb48898416 0x86c37f866a8baf) (w 0x1bfe29087df098e 0x1134130826d0de1 0x42407c80c706d6 0x7e40dd883d0dde))))) (q (q (q (q (w 0x15ec31c87e1012e 0x18ea445c4e70a9e 0x1bfc2eb888b038e 0x62c2738197005a) (w 0x6642bf84510322 0x16040d486c70416 0x71e44485210a0a 0x844104806b01d9)) (q (w 0x14142c081a9047a 0x3b60e3820b0a42 0x17b4035844f10dd 0x5340fe81830b06) (w 0x8f411f802d0c72 0x160436381a9027e 0x141401681c701da 0x9ea076c20b0a42))) (q (q (w 0x118430e413f8592 0xa041fd41c78af2 0x743434209850e 0x6e40df80d701a6) (w 0x15e423082328417 0x8c0a745d7805a 0x18762308896829f 0x3f2363c3cd0ef9)) (q (w 0xb433e46ff8612 0xe5c1a488768cfb 0x1bc4393486f872a 0x3b607685848e4f) (w 0x982444c02d0ef1 0x19d61fc86750546 0x8ea30cc1a50c31 0x1f74282488b83f2)))) (q (q (q (w 0x1f7635c83988a0b 0xe5c1cc836d0d71 0x225617283969123 0x15fa33ac3050ce9) (w 0xb4c1fd4897833e 0x228e108867c9137 0x15dc452c35f0f3d 0x86445248a78b02)) (q (w 0x15e44538582914b 0x229e29085850432 0x22a60f481f309cd 0xfe41fd83d70f15) (w 0xb7616e82e287af 0x8642bc84611111 0x71a171c5210b0a 0x71e29085850432))) (q (q (w 0x1ddc43d806b05cd 0xf4c384818107f2 0x200433742e782c2 0x50c27385fd107a) (w 0x71c17388a90112 0x3b4453854f0af6 0x161410c85d6838f 0x1e5c3a242e78a42)) (q (w 0xb8c17381870112 0x11842a7857706be 0x14842c282190af2 0x14e40e380ed114e) (w 0x71e01687d08113 0x6de3a281b7060d 0x2c43a986bf0fdd 0x47c254848903ea)))))))) (q (q (q (q (q (q (q (w 0x3b44538089023a 0x5fa044c5790a72 0x2ac30b42e387ea 0xc1e01685d085cf) (w 0xfd60d981b903a5 0x15de3cf8739083d 0x1c822ebc2190419 0xb4c3a083f9077e)) (q (w 0x115401687270a9e 0x61c2be86710b0a 0x148429c80890f62 0xb433885d0877f) (w 0xefc2bf857d08aa 0xefe29c85210b0a 0xb43bd87790f75 0x14e42c2821908aa))) (q (q (w 0x3b41df86f100d6 0x50c3de43bf8a42 0x1c9e35c83948e43 0x160239cc39705b6) (w 0x14e429082190f3e 0xdac37288908ea7 0x39408784c68eef 0x41c43788090952)) (q (w 0x1e6c30984890212 0x14e4076854f0af6 0x1d4a309c3bf0112 0x7d4379475386ba) (w 0xdac43b88908de7 0x4640878489098e 0x153c2bd86f30952 0x1bcc3a985828de7)))) (q (q (q (w 0x22429c80ed0c26 0x1e2044c585077e 0x82c0e840cf819e 0x139a0d9c1b30266) (w 0x7940f586390e2e 0x18e20e8c0ed0112 0x74411d823f0342 0x19dc1c541d18112)) (q (w 0xefe1af84348417 0xca309c0690309 0xf7c2d04287850e 0xda411246f38ad6) (w 0xda62288598844b 0x106e20d84170a1d 0xdfa38bc18d0301 0x17121bfc13d001a))) (q (q (w 0x4840e945c58b4e 0x122a0e9c007001a 0xffa3a9c49906be 0x37c26243ff8882) (w 0xa540b244418ace 0x11b20b2c433086a 0x74a14ac0070022 0xc8c3d641d3888e)) (q (w 0x45c08f847a8867 0xc1418680d488db 0x1e2e0e0842c8ef3 0x12ea20dc41b0a09) (w 0x12ee00680070022 0x19c42be84130b5d 0x19c6072871e8a0b 0x34003801109d9))))) (q (q (q (q (w 0x74e2fe81d28e3f 0x143a0b3c16706fd 0x144a2fec4150822 0x14c21f3c5fd07ce) (w 0x1aa6295852d0d52 0x1e5e22e84530b71 0x11320e9c13d03a5 0x4742a1479b8bd2)) (q (w 0x106425847b18966 0x169438f47bd893e 0x1f4619985308e3f 0x1fbe254811b0911) (w 0x11ea14ac48f0529 0x112e225849b0236 0x20f625c83330b7d 0x8a23e8c7d10941))) (q (q (w 0x8a61c7838b06be 0x22260ce81a50e3d 0x21d2453c40d09cd 0x7ac31048a98342) (w 0x22ae19584b08c43 0x22b625381110989 0x46c255835f0971 0x10342db47538ea6)) (q (w 0xc3404e48af8afe 0x16ca04ec0f501f6 0x16ba07dc58b0d9a 0x16ea366c4090816) (w 0xb0c24a48b18822 0x6bc20f48b38ae2 0x160c443857f0afa 0x22d6366844c835f)))) (q (q (q (w 0x1b3636688b10b61 0x88438f48b1889a 0x133425d48b78fbe 0x22e620585a08977) (w 0x190245dc84b103d 0xcac29048bd81ca 0x2fc1d0432b8942 0x12fc0bd8522917f)) (q (w 0x11c642c84709183 0x1e4e11087930479 0x1dc03d82810069 0x189c01688a090b3) (w 0x230e23984c30a3a 0x412462c2210cb5 0x6403848c781ca 0xcb6059832c80e3))) (q (q (w 0x83a0d0c1a11111 0xb4397420f805a 0x20ae007882a8e5f 0xaba32bc5a10cad) (w 0x9743c842af8706 0x1d0612887408707 0x21204bc137012d 0x7ec17d4085849e)) (q (w 0x1af612c86bc85f7 0x6ca27cc2fd09f1 0x116421141b38372 0xf5e09c83d68f23) (w 0x6da136c25704d9 0x4c41541b78ce6 0xe0e12883829057 0x722042c2590109)))))) (q (q (q (q (q (w 0x114c1df41c9805a 0x1af613e86bc877f 0x19d230ec02d0c39 0xb0c15746758eaa) (w 0x229e453868a9113 0xec35f82b10c95 0x192e06181050212 0xd42464c80709d5)) (q (w 0x1bbc17483990e9a 0x232e425852c86a3 0x5ea466c0bf0745 0x1bc11f48cf8436) (w 0x2c40f686630212 0x148c1b284be80df 0x73c3a3853091a3 0x17a445d41cf8b22))) (q (q (w 0x6403780328b23 0x2c404286630212 0x73c2df406f8c42 0xac408441cf89aa) (w 0x1bfc1ca4747817e 0x7ac2c846ff86d6 0xe541a4877c9177 0xb1616282ae91a7)) (q (w 0x1f61cc869b00f9 0x1a6e26780df0b15 0x166c2cc84750b2d 0xf6c07d48d58b3e) (w 0x1484194852481f7 0x82c194881a91af 0x1a24265420b916a 0x167c2cd85870a4a)))) (q (q (q (w 0xf7c2b7420b8416 0x16c22b7c5c10b5a 0x161e29885b7060e 0x11d22e0c4030971) (w 0x14bc296852b10fe 0x148601685210a66 0x14942408225097d 0x89601685330a5a)) (q (w 0xf6c298802d0f35 0x15a240dc5b70b62 0x15d243fc59707be 0x82401948b587be) (w 0x16441ed871e8413 0x64411581e50cfe 0x112c10545918316 0x206c105c22511aa))) (q (q (w 0x6ca112c887032e 0x7b411d82230162 0x8960cb818b044a 0x82e44380590415) (w 0x1a4c10581cf0b75 0x8fc11181ed035e 0x6be11286db047a 0x1a2c0d8841f0cad)) (q (w 0x164411d821f0e3e 0x62c0c881af110e 0x195c194841e8417 0x22dc212868b0362) (w 0x82c23387830fbe 0x82e0d781910316 0x1c7c1ed85a11049 0x884112c1eb1176))))) (q (q (q (q (w 0x82c36d823d047e 0x14843cd41af835e 0x1bdc3bd87fc8417 0x82c32f856f00d6) (w 0x160a105c5910e8e 0x73e10585bb039e 0x1c7c34581b105dd 0x87c31c865706c6)) (q (w 0x6442c8823b039e 0x11d429641cf8316 0x1dea105c5330a5e 0x11342b782ef80c6) (w 0x82c01685d109da 0xe6406c80da8417 0x3c3a1856e81b3 0x14ac234802d089a))) (q (q (w 0xc8c1a4834d0416 0x6cc05580b501b2 0x644111813b037e 0x7b411d818b032e) (w 0x6c42bb85c4816b 0x87c45b84df0cae 0x6440d785e9016a 0x7b411d82110316)) (q (w 0xc1c3af40b5839e 0x32405a85b70b62 0x17a411581c3039e 0x1a4a05ac1af070a) (w 0x17a4226856f00d6 0x8842c382230a42 0x8f436d85e9044a 0x2d605a823f03da)))) (q (q (q (w 0x18840cc86db0755 0x5d40b482e2835f 0x6bc09c819f047a 0x1c7a05ac0b502eb) (w 0x8ec0c8818b043e 0x88431b41af847e 0x2d632580b48367 0x73e122825306a5)) (q (w 0x6c421083af09dd 0x162a0d8c6cd0e3e 0x5dc15c420b86be 0xd9421a422590f6) (w 0x133c344858a84a7 0x86c129858c85c7 0x100c354425389a2 0x2d436681db0a5e))) (q (q (w 0x232c05ac6cd0c76 0xb8c29543078d9a 0x94c29642e38b5e 0xc1c17183db039a) (w 0xb8e10d860484a7 0x14cc2de83db038d 0x94c183c5b90b66 0x14941ba848084a7)) (q (w 0x4cc39043538942 0x162c1af83e286eb 0x16bc2cb85c90757 0x20c4277442187b6) (w 0x88410f8191103e 0x94c366823b047e 0xf6c0d984ee884b 0x10940f281eb016a))))))) (q (q (q (q (q (q (w 0x6cc38f40b584a6 0x2d40d781e503d6 0x22c205ac30704a6 0xb42db85b107b6) (w 0x2d605a81af8a62 0x193443b86b50dbd 0x7943f0425385b6 0x7b60f6823e860f)) (q (w 0x2d2212c8b50b65 0xf6c29540b582ea 0xf6c2cb44df8a5a 0x235c29845218b32) (w 0x161e0c8823e8aef 0x73a2c8c3cf0c95 0x16c20e7c24f0492 0x14b2302c5b707b6))) (q (q (w 0x14ba1a9c53106a6 0x14cc296852b08ea 0x192e02a88008c77 0x172e2e483db0b95) (w 0x5ae0c0816b10b1 0x11d62a484750a89 0x150a32bc11b0905 0x1f6223ac54108ea)) (q (w 0x127232fc83b023e 0x1f04461467f823a 0xd4c39584bf100e 0x221c01684490a66) (w 0x8641df4353870a 0x7360e6858d0d13 0x22c407d86a98b72 0x221c1a9863b08ea)))) (q (q (q (w 0x128207dc0b5070a 0x12c21a9c519023a 0x47445886df87b6 0x1ec41a9802d08ea) (w 0xe1444380b501f6 0x21ec3e982b881f7 0x58c14880630302 0x13b41ed846886a7)) (q (w 0xf6c21085b28e43 0x12cc10c87608843 0x18ec23a84210b72 0x214a210c3851162) (w 0x108441e85cb0e1e 0x2d41c286cd0b22 0x197c08440fb81f6 0x2dc44644218162))) (q (q (w 0x12040c486908b97 0x146429680b10b8e 0xeac2d74691805a 0x1b3422683db0b66) (w 0x1aa405a80fb0d22 0xeae05a863b08ea 0x11d60ec80910f11 0x26c1ea81e70021)) (q (w 0x2234056809104c2 0xf6c1a9826b0b42 0x1a443ab88b10ade 0x50c18f8385039e) (w 0x2dc191831d08ea 0xeac194808901f6 0x73429640fb816a 0x2d407d85430b72))))) (q (q (q (q (w 0x7363ff87fc81f7 0x128a135c0b705cd 0x15b437382e78cae 0x18ee2b6849c8757) (w 0x130405881110945 0x195e01d80e50212 0xc8c194831d0111 0x21c135849c8d23)) (q (w 0x394058849a84d7 0x1aa608e81170212 0x8d22e5c5cb0939 0x81a1f2c38f07ca) (w 0x3c4095812f0192 0x73e18781cf0b96 0x18ea1f2c3e50899 0x34a2e5c4e1023a))) (q (q (w 0x19fa31dc0d70d0e 0x982210c4e10842 0x2b400985cd0f3a 0x173605c864e815b) (w 0x9d207dc0fb035d 0x6be17c825705fa 0x162a02ac0550f4d 0x6bc3fd42758e32)) (q (w 0xca41778228835f 0x1f2c1e3467f8112 0x58c14880630572 0x128c45284b480c7) (w 0x8a43e88333107a 0x19fc03181af016e 0x2d43ab816300aa 0x16ca33fc00b01f6)))) (q (q (q (w 0x8b44324687914a 0x14bc2998403077e 0x8b6226802d0a32 0x147429785cd073d) (w 0xe7e194802d0a56 0x147423988a50c4d 0x1c8c299470f89c2 0x1a2429b47198652)) (q (w 0xf7c2e685750d2e 0x113438c870f0b9b 0x224366867f073e 0x1a1c2a0439f816a) (w 0x22438c839f0d0f 0x1c8c2de439f816a 0x2d40448329073e 0x1a2627b8532873f))) (q (q (w 0x8b636680b50459 0xe2c1af85cd0b65 0x73c11680b50d12 0xe7c05a83850cfe) (w 0x63c1e983f6845b 0x1f442f281e7103e 0xf5441c43d38a52 0x128c29b81e7015a)) (q (w 0x17e405643d58a7e 0x20f40f384fb0aea 0xccc1ea88a50b56 0x2b41ef8686815b) (w 0x1b343ab80b51096 0x151430085bc815b 0x76c07d80b5015a 0x50c27183d3005a)))))) (q (q (q (q (q (w 0xbd4048847505a2 0x8b41918691063e 0x2d41cf81cf017a 0x2b607d867f070a) (w 0x148c0a1c02d04e9 0xf7c0318566845b 0x162c274822d04eb 0x111a116c0fb0eae)) (q (w 0x35a1cfc1ab06ea 0xe7c04982f705fa 0x2ac21a8677012a 0xa340ed81e30956) (w 0xe142c984030432 0x148c01685890a76 0x3ec11685f70b1e 0x50a049c0ad016a))) (q (q (w 0x1d5c2c584e904ea 0xe7c0ea40ab81f6 0xb42c4828d03b6 0x148c2c98219017a) (w 0x24c05585f70a76 0x2b429180fb016a 0x14ac1ef851e8127 0x246048873e8157)) (q (w 0x13a2056c0c3035d 0x15411441438e1e 0xec005822d0ef6 0x15604980fb007e) (w 0x154031c0630159 0x1563ab80fb0016 0x15419480630111 0x3ec3ab80b50016)))) (q (q (q (w 0x50c071886280ab 0x18e04980b500aa 0x9ac348808f039d 0x18c19483330112) (w 0x24c1c280b500aa 0x47c08e847880ab 0xeac05886e700c7 0x2d43d781050b96)) (q (w 0x1aa432b409380aa 0x20c06a40fb8076 0x130408a84828287 0x42402c81cf88da) (w 0x3ec210808701c6 0x15602a80b50126 0x24e11885d50cd5 0xc37886d70745))) (q (q (w 0x3ec062810881f7 0x8b600287f88453 0x9ae34b8381102d 0x8b411442758846) (w 0x73207dc0fb018a 0x18d400641cd80d6 0x21342ff42298bd6 0x1bf217bc6a50026)) (q (w 0x91418c4333867a 0x2c410343818492 0x48409280f103b2 0x210a092c12f0256) (w 0x7662a982ef1012 0x7660ec80c31085 0x1fec0d7808f0f5d 0x3ec0ec86f10186))))) (q (q (w 0xe941d383f281f7 0x81e1cc837883b3 0x1a7a1cfc39706f1 0xf4435a43ab848e) (w 0xeac36986b3048a 0x9821e9c6990676 0xcf419d85a90ac2 0x3c00986e087ab)) (w 0x44c23c43f78012 0xe8606083a08843 0x21ac0e30101 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2028466290842674116885172300431366),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,7674741834561635860620),(22,516155),(30,11812520075),(42,74960152927990713460465758),(49,684626314707607585),(55,1085491218207924377),(56,114910240563337),(62,68009751991583457846370444),(64,8117522241875204046988),(66,132506252288153),(68,14362869846),(69,118761685942470),(72,116010826260627),(73,3712052378168065885318698760405018),(75,869294244422115472),(77,968375087236792473),(78,56826155056903920744022156),(79,121508115734677),(85,13825335354),(86,968387181864435846),(90,1116998822741934174),(101,8117544759873340907660),(103,65591900248762061748813964),(108,557138306461838821665126088838),(118,14362787926),(120,7158165463545855164550),(121,121508719665298),(124,66498447197157976588845200),(125,1499231),(129,86321931640974),(144,873790146729820294),(145,873792345753075846),(146,74960559017599351705911430),(147,124804368777350),(148,14315123789751604543522),(149,873791246241448070),(150,873793445264703622),(151,873797843311214726),(158,107214464712872),(159,68917073730263064254103705),(161,7969691581907475783816),(164,100066833784966),(165,11409891470),(167,128105319817359),(171,900821639964467334),(178,21270183520995053152184531856938041410),(179,1026919682966642856),(181,53199119393181497205833862),(186,136355616661687),(189,4612231017210325729309),(190,819751900614557838),(201,68917073748281861346967709),(208,869293696008462448),(214,16443400371),(215,968387179649843334),(216,614090801676328072139361951800),(217,12953428125),(218,10470252679),(219,1121528260960084135),(227,4722884457306845331515),(228,517946396499173398),(229,6161743979463638966294),(230,113809252499590),(231,864776900026572833),(232,117658281451606),(233,8412544060560386654376),(236,16175112400),(246,106115154444441),(248,12416393279),(259,14497218655),(260,8892123369431062618246),(261,68726322634845),(262,32989308600346),(263,32438948806682),(274,1062963875161915569),(276,8412584591306959995019),(278,118207567487111),(284,121506236194840),(294,4243215057748501389391),(297,8412728725739240865937),(306,85771974459527),(308,13624459406),(309,113257818792031),(310,8412728721340657844359),(312,113263121064070),(313,7896143326083192258754),(314,62264402621636704616513592),(316,128107467563142),(317,8412728726838417309849),(323,1049431081818857606),(325,1121520016703504534),(326,4464404833902378024992),(329,114912791191690),(330,810742502202146832),(342,4464630029828476837910),(343,463918595744325646),(344,101167351849095),(354,4169428079254035374094),(357,119309226336310),(360,968375087236792467),(366,8892357580805304238225),(369,8154023897061214609437),(371,7084234350619175419937),(373,1080987070167130256),(375,14362992779),(377,616567892451844588970341572791),(379,68917073721254765286047891),(380,14228807826),(381,1013428676367556761),(387,106115154485405),(393,10201063448),(397,118761685803158),(402,563003285574426704),(405,963853889651286074),(406,118207634554904),(409,136904567431383),(411,9187505488733838868674),(412,1360011),(424,614090803336724210853124178064),(425,16107823243),(433,810742502202212376),(435,136902151110809),(436,1080987064529297504),(440,1008927826257715356),(441,15034196124),(442,12349530281),(444,1835103),(445,436896998114123801),(446,13893157003),(447,1026919682631098536),(448,14497276099),(449,1085495068646342861),(462,1859783),(463,14765654111),(464,14429593735),(465,13892763783),(469,8412728726839155613899),(472,4612217503662865915963),(473,819741454247182390),(476,136355549880488),(477,131957033337000),(478,136355079848104),(479,563013731606028348),(485,4722803379867624931353),(486,136904298954965),(487,14429921343),(489,614091105678909126246164725967),(490,8302012232500166361208),(491,75264524556531677361733805),(492,131957301805228),(497,309521584070648515997811310680),(498,21270041536695653661576773987719381024),(499,1491063),(501,9187577559523492823249),(506,103916131229862),(507,13826023519),(511,4280162600086766542898),(512,128106460790951),(514,1121515068766748853),(515,74962293209714411527602344),(525,14362787959),(527,544999334170386520),(528,5608458752490387775512),(530,13825441903),(537,977344347165614102),(538,8117522241875069788300),(544,927827290380263451),(549,702645114417979425),(559,131950053392449),(561,14351864145614343323654),(562,963884133267914886),(563,106115490046105),(564,80273610948710),(565,15906381997),(566,702640713217089569),(567,3468402267055859392541),(568,118209782104209),(569,80273610948722),(571,136353267253343),(574,114363102060679),(590,684627416971264024),(605,810742502202245148),(609,1116972981198831736),(620,4612231017210392829981),(621,819735405792378934),(623,16107036730),(624,864771402066083904),(626,927821796849270862),(627,963869287847886934),(628,80273610948698),(629,1008886590141939808),(630,1080944184179867760),(631,98967590600806),(632,562985691509096496),(634,544971292731129894),(635,563003285842886688),(636,8855450582408893153424),(637,98967590600828),(642,1753207),(645,564559297457987292908827525254),(654,80273610948666),(656,131956428628064),(681,778327),(690,7896134288640320413774),(694,12282183833),(695,16107815023),(699,1117015867252219962),(707,12953518249),(712,14429904959),(736,684613671666475032),(737,1026942225639678146),(738,98967590600818),(739,1228945),(740,1117015863091576921),(743,1761463),(744,4722897969754994884670),(745,113261912383542),(747,562985691508981786),(748,1080981022584717456),(749,13960339654),(750,1080949679992873053),(751,8855139778499468304443),(752,10268819591),(753,4612185971318447603792),(755,12214345791),(756,16644751479),(757,1026926829993599118),(758,136353804632183),(759,16644489335),(760,136347495882807),(761,118209782169742),(762,113263121064086),(764,132506722082989),(765,118211527385238),(766,12214788211),(768,38690238206454625577926688),(769,1085497268139466959),(770,136355548954735),(771,9187491964736656015496),(772,123709018415257),(773,132506252411087),(774,14429659278),(775,14429667481),(776,84672663699510),(777,113810863341703),(778,1695898),(779,963850593868234838),(780,1085495067438227601),(781,819735406127923254),(782,436884901942657053),(783,1121520015226888345),(784,132504104657065),(785,132506252411081),(786,15033958529),(787,80273610948732),(788,106115221586076),(789,4722875446807444717585),(790,8412728724089973891266),(791,436899747296051263),(792,64080595611984007657504902),(793,869295343665315976),(795,12953551021),(796,7896075762190894997590),(797,55616786497414924738887814),(798,1121530462063755417),(799,1121496924475826326),(800,13892796555),(801,1013429225385042039),(802,13892976810),(803,1261707),(804,10336018579),(805,11812348043),(806,14430003350),(807,13892796566),(808,136352327803005),(809,1013424823445880910),(810,16644833409),(812,15101190349),(813,132504104698029),(814,131951596937240),(815,864771402401325089),(816,8154433764214355206280),(817,1013416031312617608),(818,954867036932235413),(819,85766269542459),(820,85768752603197),(821,32989308665882),(822,972895731307430035),(823,873799495061749898),(824,86321730297995),(825,16711983288),(826,8892326058356624605360),(827,15033663581),(828,131957301846188),(829,1116994424628682904),(830,517946946456313882),(832,103916265373852),(833,37783396492984789552783385),(834,55617118538808251510825103),(837,1116991675178483832),(838,1116976274834137143),(839,9529810983),(840,7748497284557959864409),(841,12684992654),(842,7121204400513036157064),(844,1085491220020134095),(845,85768752554011),(846,4464621029226829250616),(848,35666890743346460969328665),(849,101167351947411),(851,7084252354570109820987),(853,8892357587952868188354),(854,8412710712439907877058),(855,13960339658),(856,96767426281611),(857,9150670557827808493768),(858,8412728726839155589314),(859,14429569159),(860,9187505493132019597506),(861,1026942225236975816),(862,16711819465),(863,12349530259),(864,100615649910926),(865,9187577558973133029576),(866,4722659249284238778385),(867,9187564041576979857602),(868,1121515066820534441),(869,136903694622889),(870,2031735),(871,14429692051),(872,13893189830),(873,1085491219147604166),(874,13893132383),(876,15369617503),(877,12953493680),(878,62871522186868501603516555),(879,83570467921944),(881,9150454358654328406168),(882,8892357587952331268290),(883,10335953035),(884,113261912252470),(885,113259898986520),(886,15101264077),(887,1117016417008984216),(888,14362984543),(889,15369617519),(890,10403078286),(891,1204366),(892,12953518253),(893,15101296841),(894,16711983320),(895,1013427026764472460),(896,12953550993),(897,7121262966551994310710),(898,5608490317826732245016),(899,136905573990569),(900,16174629009),(901,123709823754385),(902,4722911481653858385982),(904,4243174525901812195354),(905,1085497268139204777),(906,1085489020191482032),(907,95119165497486),(909,114363102445713),(910,13892763793),(911,1080962878159519856),(912,1080944184179867759),(914,1013422628717961364),(915,9187505493132220924098),(916,819754099772031030),(918,131953610055734),(919,562999985160208413),(920,7969961829224957935810),(921,75264635363107906382389448),(922,4722911482202070376473),(923,128106058088617),(924,9187505493132220842129),(925,1121520017039089872),(926,66498742345067553988214924),(928,117661704511693),(929,68917073716753914639483074),(930,1121530463741477031),(932,68010010412656769361313986),(933,4612122903329330561041),(934,15101239504),(935,4612217505313207337022),(936,72846340947976033335263408),(937,684626314707836961),(938,16175112368),(940,4243188036700694306842),(941,4722861930511541452855),(942,562985691509030944),(945,120956816359563),(946,123708816728209),(947,4722911478904005312567),(948,3468402267056396263453),(949,7895913608963064643670),(950,873795095136190603),(951,136902151168176),(952,106114684625049),(953,118761685926041),(954,132504104698001),(955,75264524628598619060584605),(956,995412625906122888),(957,117661636870283),(958,8892357587952868163778),(959,14430118089),(960,100615381467271),(962,132504104665233),(963,118761685827719),(965,1121515067156136117),(966,1121523865866707160),(967,136905372664009),(968,4464643554371925901368),(969,990898032504709268),(970,113258019872839),(971,16107184225),(972,118761685950611),(975,563016481593065532),(976,136902151209143),(977,136902151209113),(978,1026942225639629000),(980,7379494858986439647366),(981,873798943158419594),(982,517963990832963606),(983,12282183827),(985,97314429992976),(986,596757225045801650684908077250),(987,9187505490382569357407),(988,1121523865061171369),(989,113811803005066),(990,100065759649816),(991,12282175630),(992,12282208403),(993,8412728729037172129949),(994,6826115059173148442758),(995,1013428126947156118),(996,10537345171),(998,100063007858742),(999,873792346357121158),(1002,106115490029721),(1003,132502762373262),(1004,9799065616),(1005,100066967797894),(1006,9187505493131415617730),(1007,106115020071065),(1008,106115221594269),(1009,7121294492848293650486),(1010,66498447057536491931697290),(1011,7084252339176946802713),(1012,1286283),(1013,869296444452053046),(1014,1261713),(1015,7895891089862395871265),(1016,819740353863180422),(1017,8265109701964690702432),(1018,100065088725126),(1019,10537255051),(1021,968389382431228038),(1022,873778601589293190),(1023,1695939),(1025,15369437304),(1026,6530723931569323991072),(1027,10537279627),(1028,100615448510550),(1029,963870386017198219),(1030,68917073748281311054282909),(1031,10067550355),(1032,11208343687),(1033,13892903047),(1034,1026926829993599111),(1036,119311374540934),(1038,68917073743778261719703746),(1039,98967590600762),(1040,968374534997622918),(1041,819754099772031039),(1042,1026919682899542184),(1043,819735405792378943),(1044,100065357193279),(1045,13087727702),(1046,1228935),(1047,1253511),(1049,6715407569834457809030),(1050,819708464736944157),(1051,14832787611),(1052,864790096045736000),(1055,1121530462734844057),(1056,4722659249834733010976),(1057,1695894),(1058,38689205319407381053177873),(1059,562985691509096480),(1060,12416532649),(1061,576525630872207419),(1063,123709555335313),(1064,15101141148),(1066,136355616522413),(1067,7933027778440564203654),(1069,68917073725759463754014865),(1070,101716638113927),(1071,968387179649851526),(1072,101717040824490),(1075,8006463455270622101560),(1076,123709555376284),(1077,66801121495539136127893698),(1078,8412728726287990104209),(1079,8412728728487013326993),(1080,4612230989720387510304),(1081,14832705692),(1082,136902151110825),(1083,8412728724089973784721),(1084,11812397191),(1085,15839346858),(1086,7969961830324805157064),(1087,123159127646304),(1088,544755279439176704206725947536),(1089,8412728725739174199490),(1090,9150670531985795293352),(1092,3800466176182080118798),(1093,136902151209141),(1095,12953510057),(1096,9187505493131415535773),(1097,1008889887065841751),(1098,132506252443793),(1099,7896075755594160406614),(1100,84122774093878),(1101,1085495068646301872),(1102,10268844167),(1103,16174653582),(1104,4612231017211601076286),(1105,851243555451494426),(1107,9150548929847785488503),(1108,136902151053457),(1109,684603224963620951),(1110,7600761203479598972961),(1111,1117024663345487984),(1113,927820695726727249),(1116,15368921207),(1118,13892821131),(1119,12282110087),(1120,5755947167478972907578),(1122,132504104575133),(1123,10537320587),(1124,8264848490437457002592),(1126,13893034119),(1127,4612231017210325721117),(1128,85770296336442),(1129,8892357587952868016281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400178,get4 s2400178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d2223c0fb0dd1 0x7841918443087a 0xde419f823908ee 0x8e6103839f088e) (w 0x1bc213ac0b30b8d 0x46423d42398472 0x108424d439f821e 0x8e41d586ae8843)) (q (w 0x1a742d0423986f2 0x764257871f03c2 0x4d409c85a90a1a 0xc8c19f82390276) (w 0x81e07d8379040e 0x8e61bc80bb05ed 0xbde2a980fb01d9 0x2bc1d14207840e))) (q (q (w 0x111e08c80148757 0x1e1a23ac14d047d 0x804339426f84de 0xbda23dc13b026a) (w 0xde41038399067a 0xbde1ca8378840f 0x1cca271c7c30729 0x162619e86fd0616)) (q (w 0x172e37b80c70211 0x8fc11e867b0d01 0x16942ae82608b9b 0x214443583768bab) (w 0x81c14e83790722 0x1f0a2f2c6f107ee 0x1b641fb85e50efe 0xfde10383790de2)))) (q (q (q (w 0x179636d88751049 0x784135886705ed 0xfdc221843d08ee 0x9ae07d86e90dd6) (w 0x1bc4135833d0729 0x39a135c3f706f2 0xc64159810706a6 0x18b43e1823905fe)) (q (w 0x1b5416782d30592 0x9ac07d855301da 0x8e610383790722 0x4243fb80870c61) (w 0x21a404582b3020e 0xe44137823904be 0x81c1bc82cf0592 0x3ec2a980ed0daa))) (q (q (w 0x7840d8408b84d6 0x4d409c850d095e 0xcd435a83d50276 0x10f436a808b072a) (w 0xde413582d30592 0x3ec2a980ed040e 0x18b42c487b68117 0x22c19e86d50dfa)) (q (w 0xb4c07d855301da 0x81c1bc826b059e 0x1f1c2fd85f48117 0x1bc40598379040e) (w 0xacc18f41b18116 0x81c19f80b30c1a 0x3b40d883790116 0x1082045c55301f6))))) (q (q (q (q (w 0x22c3b340fb873e 0x786045844c8363 0x81e22b844f0b71 0x960128021063d) (w 0x8e622784510b6d 0x17cc18f802504e1 0xb4300426b8186 0x9c610f888a84df)) (q (w 0xe2a159c08b08dd 0x188c3e142f78116 0xc7e04588448633 0x18c25681190919) (w 0xde60d1887480c7 0x1c521c5c08b1095 0xf7c2a0439f853a 0xf7c2c543f78a6e))) (q (q (w 0xa8c35944218ace 0x7d404d443d853a 0x110e37e86c28137 0x113622884550a85) (w 0x11be0fe86c910e9 0x21d223bc2070b7d 0x7ec2c345538322 0xd5e04583568b0f)) (q (w 0x21022dcc05300f1 0x9541b845f5842e 0x17de45c85a886e3 0xb9e03182e70a79) (w 0x15222efc5df0a85 0x116e32885bf08b6 0xff22ffc2ff0e91 0x11da1fec4070e6e)))) (q (q (q (w 0x115429d42398472 0x22c1aa44078b26 0x11de19f839886ab 0xe3229dc8070939) (w 0x117c2a4438d8116 0xc14398444d889a 0xda42cf445f85fe 0xc2c22143698f2e)) (q (w 0x1cc422f887c8887 0x17c620785f088bf 0xe3a188c08b0621 0x22c1ac438f8116) (w 0xe26045838886b3 0xd6a18ac08b0629 0x22c155435b8116 0x180604588a08557))) (q (q (w 0x1c32311c08b0eb5 0x22c0e346358116 0xec604583b0838f 0x1d3a328c08b0ed1) (w 0x22c2e846578116 0x19ee04587108ba3 0x15205ac08b0169 0x22c1f240558116)) (q (w 0xf9622985bc8117 0xcf439d878f08bd 0x19d2229c55f0b02 0x157c1cc83970332) (w 0x19fe2de84550a8a 0xde446282710b89 0x1f0c1e686e48d0f 0xf3616f855f0b4e)))))) (q (q (q (q (q (w 0x5fc011876f0291 0x151409881690d26 0x1012344c5bd08aa 0x1ee2349c5c50d02) (w 0x1a2434943b7876e 0x11542a283b7079a 0x19fc37283470b7a 0x10121e6c55f0b4e)) (q (w 0x67c1e6440583f2 0xd1c1db84050b8a 0x157c2d3867f0dca 0xf362de84550a8a) (w 0xedc202865b0b89 0x157c2d386e5068e 0x16f422a8545079a 0x115429c43b78cfe))) (q (q (w 0x11542a043cd8b0a 0x10e418844058b66 0x16ac22a853e8623 0x158c22a85348a7f) (w 0x15d422a85368cb7 0x8e01181488cff 0x1a260fe81f91049 0x53e0bf814f0301)) (q (w 0x1a4e17883650ca1 0x1a5e38f845109f5 0x8b20fec1fd03f2 0xd7c2c7422d8042) (w 0x9be137852e8d3b 0x11ca0dec1bd0401 0x1fdc08480c10176 0x1a7634e838c8403)))) (q (q (q (w 0x1aaa1f3c1c307cd 0x17fe16986e50bfe 0xcf43c7855f0b4e 0x1aec357469f8a0a) (w 0x114c39d80c3063a 0x105c19e878f0d3e 0x144c2d385af0a0a 0x1624316445387ce)) (q (w 0x1d742de4589859e 0x9ac04782f88d3f 0x17ec39983010c5a 0xc74229855f0b4e) (w 0xcf41f385130186 0x141419e83990a0a 0xbcc16d86dc8603 0xc0436642f390a2))) (q (q (w 0x114e33a83988603 0x19b20d5c1ab05a1 0x3143c040bd817a 0x6dc0ea40c5800a) (w 0xf9c28981ef03ae 0x144c2a283e10186 0x15120dbc50507ce 0xf9c2898439016a)) (q (w 0x7520dbc1b703ab 0x6dc2da81990ede 0x6de1f385130a8a 0x144c0eac0c30a09) (w 0x1ac432742d187ce 0x6ba336c7bb00d6 0x51c33687fb0122 0x144c28282d103ae))))) (q (q (q (q (w 0x187426941af87ce 0x14bc351847301ca 0x51c0bc85050be6 0x6dc180859b03ae) (w 0x7540c383e70a26 0x51e0d783e70a26 0x4740ed843904dd 0x144c0a381f5096a)) (q (w 0x6dc180859b07ce 0x11ca0a3c6cd0b7a 0x19c444e810501c6 0x15c029847282f3) (w 0x47c0bc8494835f 0x47425a811709a6 0x6de0a381e082f3 0x2a4057880708e5))) (q (q (w 0x12d4269849502f2 0x5e608e8117023e 0x75605780a908e5 0x11740ebc5d10b5d) (w 0xb43ba85b5028e 0x1a542e2426f8a5e 0xb46110821f01de 0x11cc083801b04de)) (q (w 0x12540bc8545035e 0x1fa40ea84b50236 0x9bc04387ec84df 0x75425a811b092a) (w 0xc4419426f8fd2 0xfc01c819700ee 0x2bc0ea8053020e 0x45425a84950162)))) (q (q (q (w 0x151413784d30222 0x7dc2e2417982f2 0x5e4082426f83f6 0x38c03284728603) (w 0x125222ec1090076 0x117426981150b8e 0x4220bcc1790602 0x6be08280e3035e)) (q (w 0x1c02180c45703c1 0x1bdc239801b05a2 0x201c0d78059020e 0x51c1c5852e8037) (w 0x16ec1f08207035f 0x166c2d3855f1122 0x176c2b8420782f2 0x1f0c13b820707ba))) (q (q (w 0x166c2af85a7072e 0x87c2f5420782f2 0xc2406380f910f2 0x1bdc08487f70f56) (w 0x170c03582c90c5a 0x154c2e242d18366 0xd4222ec1b304e2 0x11ca13ec27d05a2)) (q (w 0x17c03282a1086a 0x9f410086b5066a 0x6c0bc859b08ba 0x157c10385c307c2) (w 0xc042dd42018b4e 0x9f6016852e840f 0x11cc0d1885d047d 0x1f9410f80e30b8a))))))) (q (q (q (q (q (q (w 0x1bbc184876301f2 0x157c2d386ab0efa 0x8042da8687118a 0x6e00d81790b36) (w 0x1b6a168c1a30ce9 0xe4416885c50332 0x8042da88c50036 0x6e0bc859b0abe)) (q (w 0xf742de8451036d 0xb3c2da827d0ae2 0xe541cc87c30632 0x166c2af85a70036) (w 0xf740d7401b82f2 0x11442de41b78ae2 0x51c13e81d68403 0x5cc03e41d78402))) (q (q (w 0x1b6c1cc82d10b8a 0x69417288950eea 0x43424a81d70b6a 0x157c25a801b09a6) (w 0xff200dc1790b36 0xd3c13d82a30332 0x157c2d38399072e 0x6c0bc859b010a)) (q (w 0x35c05780d880fb 0x5ce02f87d681b3 0x1c406a41d783aa 0x8f40b481d70212) (w 0xbec06c826f033e 0x1b941a48395061a 0x157c2d3807d05ca 0x1f600d81790b36)))) (q (q (q (w 0x1f42da81ff040d 0x75e00d81f1028e 0x15c4100c3dd03c1 0x16ec22b81f1028e) (w 0x1f42da801b03fe 0x11cc13d8142840f 0x1c410383ab0592 0xec00d855f0b4e)) (q (w 0x5e42cd8109020a 0x1abc2b841438262 0xe5c3d281d707ba 0x166c2d383990c12) (w 0x6c03e85b502f2 0x27c06a41438286 0x17c114409f872a 0x50c0ea8131026e))) (q (q (w 0x50e37c801b0b4e 0x15c41e3839d0579 0x78421b83dd0792 0xfc269858f06ca) (w 0x191c01d804101ca 0x8ec13e8211028e 0x16d422b814304de 0x6c0ea85bd00fa)) (q (w 0x1d406c40418b76 0xe6417d866101e6 0x2a4020834f072a 0x50c137823b047e) (w 0x1060bc859b0036 0xe6417d80710cc1 0x643d4407d872a 0x3ce2e281bf01a6))))) (q (q (q (q (w 0x4cc0a9866501a5 0x1f41a6834901e6 0x8ec0208109020a 0x166c0a1826f047e) (w 0x14ba00dc01b02f2 0x15142de81470762 0x1f61ee801b0083 0x16d430482cf0ae2)) (q (w 0x44c26987c3010a 0x5e42cd855f0b4e 0x3ce24a801b0a8a 0x75401c80cf109d) (w 0x16c16a81070212 0x5e42cd807d0ae2 0x214359407d81e6 0xe641a7827b0546))) (q (q (w 0x166c03e85b505ca 0x3cc2d3855f02f2 0x33e005876c80fb 0x166c2af85a710dd) (w 0x32a079c07d02f2 0x125408984d30542 0x157c2d3827b01e6 0x5e42cd807d072a)) (q (w 0x166c1cb801b0a8a 0x11ca03ec07d02f2 0x1f407180e5105e 0x3cc24a811309a6) (w 0x11ca03ec01b0a8a 0x171c3f6808710f2 0x1f425a8119092a 0x32e00d8545030e)))) (q (q (q (w 0x144c0ee84f10b79 0x1642e387ab0a5e 0x46424a855f0196 0x6c2a2807d096a) (w 0x32c02285b88197 0x21b43e18391050a 0x46424a810f09a6 0x6c2a2807d096a)) (q (w 0x169c2af81790b36 0x11407280f681e7 0xe5c43b83090196 0x1254269886d01e6) (w 0x1f425a8119021e 0x5e42cd801b0a8a 0x2d200dc55f0b4e 0xbc41aa40458c3e))) (q (q (w 0x30405d84e080fb 0x3ce01685188197 0xcf43be829904e5 0x1ae416c83470696) (w 0x113429f845b0cb6 0xbc418841438c4a 0xf3419183b7080e 0x1894226845b067a)) (q (w 0x50c19e83cd0f2a 0x19fa0a1c62508b6 0x101c2a08743049a 0xd1c1a58323076e) (w 0x116c32d833d079a 0x1154312844d0a7e 0x1e3434c41438286 0x11340a1845b0a7e)))))) (q (q (q (q (q (w 0xa2403e41798c4a 0x5e41da8273080e 0x196c169869906ba 0x189422d844d076e) (w 0x14ca03ec3cd0286 0x13020bcc51908aa 0x11341db82f10ca2 0x135a0eac62508b6)) (q (w 0xbc40ea84550ca2 0x116c22683b7080e 0xe4c1ae81790c4a 0x5e631283cd0286) (w 0x196c0bc878f0f85 0x50c312853f0726 0x10120bcc45b089a 0x1f433f83cd055e))) (q (q (w 0x7560bc804f057e 0x5240da88790215 0x227c0c1837f03d2 0xfc4155828910f6) (w 0x1e3438383eb085a 0x1f0c0ea82bf0876 0x101413386e50616 0x196c03e867f0286)) (q (w 0xf340bc82df0a7e 0x1f6312845b089a 0x1e00680070a15 0x18940a1807d0729) (w 0x14fc32d85fe801b 0x50c312800d0f1e 0x18941cc844d08b6 0x21dc1cb400d8286)))) (q (q (q (w 0x50e00681e080fb 0x14c20a4c1610e2d 0x17b40f04179855a 0x2240f680ec83ab) (w 0x160c22780b483af 0x6942c2823f03de 0x75a0d2c08901da 0x131c08884a9032e)) (q (w 0xe417941d783a2 0x18a430b81c10dce 0x22fc3d081ef0d7e 0x75c2bc80b5008a) (w 0x3b40e8858508a2 0x6942bf857b0a9e 0x40c3b541a58112 0x1fbc2448115098e))) (q (q (w 0x3b2081c1a50af2 0x40c30b803b0ada 0x122408a84c70f92 0x40e0d285790fde) (w 0x3b431980eb08cd 0x2bc08281090032 0x1fbc29c84c70206 0x12242bc811f022a)) (q (w 0x115c44b4103834a 0x7462c180b509ce 0x8f411d87a103d6 0x46429c80ed060e) (w 0x20bc254810d098e 0xac20ebc1a50912 0x4240eb863903d6 0x14e426380ed1012))))) (q (q (q (q (w 0x20bc2548119021a 0x75e0d284890006 0xe440f6c5d90101 0x18405a8891085e) (w 0x11443fb803b006e 0x131c3e085850c2e 0x153c33184a9021a 0x40c0d284890af6)) (q (w 0x54c310857f03ae 0x1860f5823f02aa 0x1bc30f82390089 0x18e4263810d0952) (w 0x40c0d2848900c2 0x7ac0f281d0808b 0x11411e823b0f42 0x1f0c469404581da))) (q (q (w 0x1140444061810a 0x10a40de842e808b 0x604011817e80df 0x40e0ef828c8047) (w 0x59a0aac02d09f9 0x54611e823b02a2 0xaca0d2c1890d89 0x8ac0a141bd86c2)) (q (w 0x7461ef81e08287 0x1e920ebc0650d6d 0x7ae15c82bb04ee 0x1462103c6f90019) (w 0xaf2114c53103be 0xca417b426f878a 0x16d41db85ba84e7 0x1ab213bc451089e)))) (q (q (q (w 0xa1606980d7050a 0x51a146c5c30ce9 0x1c9a14cc1e10826 0x1d52151c7c30eca) (w 0x65c11f42ad8332 0xace20585d08563 0x10740f7880303a5 0x15ac2a6826083a7)) (q (w 0x1a8215cc2e105aa 0x1ff2164c4a10656 0x42404380290fe2 0x1ac3ff81c30c2a) (w 0x204c28e42d18da2 0x2202148c02d0522 0x185407387e1043e 0xa440c28043051e))) (q (q (w 0x1ac29485eb0316 0xb411380f3032e 0x1ac37a86148087 0x148a021c043044f) (w 0xd7430a80dd06b2 0x10e01682890086 0x1ac02182910305 0xb428f82d1044e)) (q (w 0xbbc3d5404382aa 0xa3e03587ff0186 0x10c148c06b0212 0x65c06786148087) (w 0x10c28f42d18ffe 0xc5c40c4043805a 0xaf414b82ba85df 0x7941fa823a857b)))))))) (q (q (q (q (q (q (q (w 0x1a2c22784fa83cb 0x9de13b85bc85e7 0xe0a180c199047d 0xcd41ea430784b6) (w 0xae616d82b88613 0x32067c00f019d 0x57c0b941fd83fa 0x15622c805482bf)) (q (w 0x1aca0b9c7550519 0x93c13641d983b2 0x9b616983d2849f 0x78212ac2550879) (w 0x4f4003428d8826 0x4f60168142800f 0x7420a1c4130629 0xe0422f430b882e))) (q (q (w 0x22e230808a8623 0x24a0b5c13102d5 0xbbc4274093805a 0x16c15b81090052) (w 0xa417742b785aa 0x7f60fe823885df 0x93a02ac41d00a9 0x115c159424f84b2)) (q (w 0x95612e82548567 0x2720b5c18d02d5 0x8e405a409d806e 0x1d140f240b582ea) (w 0x74c05a41758382 0x7bc11f816d02ea 0x5d644780b50f42 0xc020c6c3ad0c55)))) (q (q (q (w 0x2d60ba80b503de 0x13f20bac1610045 0xd7c2ba41d38452 0x12fc10e853283cb) (w 0x7942b341ef8cce 0x15cc1ef85b083cb 0x76419d83928453 0xc5608d838e83b3)) (q (w 0xdf4270802704d1 0x1ac08482270da2 0xa43f884e084d3 0x41c113828f04d2) (w 0x1502134c06b0212 0xc5e2a1828f87b6 0xcae18285c30f69 0x22604480b501d9))) (q (q (w 0x132c29e81130919 0x6408441cf839e 0xc3406d4351815e 0x224417082a286b3) (w 0x220c35a885a8547 0x6a439743618eca 0xdf60fa883e86cb 0x129a1c1c3db0b41)) (q (w 0xfc41dd439187be 0x85c29b427f84fe 0x45c2514217898a 0x132a1c9c49b095a) (w 0x1f0c1cb43ad821e 0x20bc05487ce8763 0xed62e387ed0e12 0xffa0adc15b050d))))) (q (q (q (q (w 0xc52143c4030352 0xbf406a43158586 0xef4141860a876f 0xc0c1db42838772) (w 0x1bf41298398876f 0x21bc152827a84a7 0x102432b43b98732 0xef63cf84d68777)) (q (w 0x133a1ddc3bb09a9 0xeee1dd83c987b6 0x4fe1cb813f0729 0xf3607280e30985) (w 0x304196811b0029 0x88400843d38176 0x22ac2cb43d5843e 0x191c032851c87d7))) (q (q (w 0x2fc41643f1820e 0xb4072851d07eb 0x2fc08543fd81c6 0xff401686c10a3a) (w 0x1943e0851c817f 0x3cc2f3802d017e 0x3cc2f383fd0c8e 0xfc63d783f0817f)) (q (w 0xfc406e867b0a5d 0x164404480bf11a2 0x2fe01680f30bce 0x99603280af04c9) (w 0x1eb21f8c02d0a55 0x15dc2018423038a 0xe14222843f0a62 0x2fc05a84fd01da)))) (q (q (q (w 0x58c28e41c5805a 0xb441486b70fb6 0x215c08543fd816a 0x2ec0028043054e) (w 0x10fc08a831e8217 0x12fa18fc04306be 0x164240831f0d9e 0x2fc01683fd0216)) (q (w 0x16444484808217 0xc7e021802d009e 0x2157c2af0085 0x99c22482ab064a) (w 0xc9c12640018086 0xb0c15780510002 0x65c2f240018086 0x1f6c0b080010902))) (q (q (w 0x13741f881c5063e 0x3b401685290a4e 0x1405f80b50216 0xb4164400180fe) (w 0x42974051888a 0x56c2184001805a 0x6fc0e0826501b6 0xd9c11d85eb04e2)) (q (w 0x18bc29483230aee 0x1b4161805103e2 0xb427e835f070a 0xfc408580ed04ce) (w 0x2d400088290086 0x1b6c40f4051817e 0x192c0c18827028a 0x14424081970292)))))) (q (q (q (q (q (w 0x2d401680011052 0xf3c4054001817e 0x14605a823b0faa 0x31c0bd86070a61) (w 0x214401984bf016a 0x65c0b1814b01ca 0x42402881bf0422 0x1bdc28e80cf0bd6)) (q (w 0x42948525020e 0x1282000c0bf005a 0x6d4417827102f2 0x14a40008879102a) (w 0x3b408480a1020e 0x2d401686f707fa 0x6016852f017e 0x7c407686830941))) (q (q (w 0x2d429784fd079e 0x2302028c0bf005a 0x8ec0c8821107aa 0x14a42988051047e) (w 0x405a88290a5e 0x10aa028c0bf005a 0x7e411d81c1031a 0x6440c5852d103e)) (q (w 0x16424081870332 0x21d40ba868880db 0x4028806d047e 0x10c21f802d0a52) (w 0x16d2000c0bf016a 0x17c23940438402 0xf940f0405180ca 0x542036c27d028e)))) (q (q (q (w 0xd3c17d40bf9116 0x33e06e8106818f 0xe5a06dc0670d6d 0x8cc2a2410b88a6) (w 0x52e0cd85b4828b 0x5462dd8457036d 0x614010802904de 0xce423940218042)) (q (w 0x1443fa40218042 0x86010802708e6 0x56e1f282770b35 0x5160c381990289) (w 0xe62010c0210211 0x5e6035816383d6 0x1c9407c87c3059e 0x17140fc81bb02a2))) (q (q (w 0x62c0cc81910b6a 0x8f411d870109a6 0x169c10682110436 0x175c2a241518abe) (w 0x10a0a8c15102f7 0x834108823d0332 0x51c2b885d70a8a 0x1a72021c15b04fa)) (q (w 0x1ecc2da82c702b6 0x8ac0a8859b0332 0x4c40b4802282a3 0x2d411e86db0446) (w 0x5d60988174831b 0x11d42e241b7816a 0x1ac0c1823d043e 0x544021818d036e))))) (q (q (q (q (w 0x9f40a2404382f6 0x15c41ef85ae828b 0x10e02185bc82a3 0x5ee00d88470a5d) (w 0x6360c184010575 0xa9c45982c10295 0x5c41f786788297 0x1b44357839d078e)) (q (w 0xa240de858e82e3 0x18742a2417182e2 0x15c41ee85b50332 0x5c60c3806d02e2) (w 0x820dbc01b0d3d 0x17ac13885b5012e 0x151405a8199032e 0x61c2d3806b036e))) (q (q (w 0x10c0ae817109a6 0x1a7c2a240218036 0x15c41ee85b50332 0x1b400d8021012f) (w 0x37430a4021830e 0xe3a0b8c52f0042 0x224c0b885710296 0x6c05480bb0b02)) (q (w 0x25a0a5c3e5070a 0x1b400d814b0c9e 0x14bc01080dd030e 0x25c0288106812f) (w 0x86297802101ba 0x57400d80dd0085 0x8430a86450a5e 0x10e0c683fa8043)))) (q (q (q (w 0x86010815100d9 0x6ba028c1730631 0x220c13c406d82b6 0x53c1e883c3056a) (w 0x10c44d83f900d2 0x70c2af85a70332 0x166c1ef857105a6 0x1b41ed85b50042)) (q (w 0xf0c35740698b5e 0x16d41ef857105a6 0x842cd85af07b6 0xfe41e28224812f) (w 0xf7c2b882d3012e 0xf6c2da80210b36 0x5141fc40978b5e 0x15c4169843b0036))) (q (q (w 0x16d4010859b07be 0x5162d7806d07b6 0xfea0a5c3ed029d 0xb4c0e1814b100a) (w 0x842cd83df0ae2 0x10ec2d783db0b6a 0x16f410c8097028a 0x14bc03680690a8a)) (q (w 0x17442da401b8036 0x10605a804080d3 0x16bc13e814700d1 0x6c28980b5001a) (w 0xf7c3a08570812f 0xcf402081458b5e 0x144c2af85a70d72 0x106010859b0036))))))) (q (q (q (q (q (q (w 0x9ec25a81e302f5 0xf7c2b8826d028a 0x25c02085bb03c2 0x9f40a3855f0b4e) (w 0x342d780210b36 0x6c28980b50a8a 0x5e42b840418b7a 0x166c2d785a707be)) (q (w 0x51c0f080410042 0x144c05a800d04fa 0xc2c2c040418036 0x25c16986ab0ae2) (w 0x157c2d380410b86 0x16bc010859b04fa 0x6c28980b5001a 0xf7c30585708083))) (q (q (w 0x166c02085af00da 0x342d780690042 0x51c00d8513016a 0x274083401b84fa) (w 0x6c2e0841e8043 0xcf42588323096e 0x9541e881d88083 0xcf402084b30dca)) (q (w 0xcd425784a50d6a 0x129a034c60b0083 0x102c227806903a2 0x12e401684b1096e) (w 0x1041ca40698942 0x1b43c7831080db 0x10430580690082 0x11e40d2849a80d3)))) (q (q (q (w 0x1ef409e84a2812f 0x1a425986df0942 0x11c40728096813b 0x128c006809d0be6) (w 0x1a4259800b0942 0xcb4082409780be 0x23c18e409d812e 0xcb40844145893a)) (q (w 0x940a24147812e 0x25c196809d028e 0x1dfc17440978082 0xd9425c409d853a) (w 0x2741b0849b0956 0x1294257801b00da 0x128404b80b5093e 0x1b6020839900d2))) (q (q (w 0xe5204ec0410731 0x12bc036809d0b12 0x1b60348041094a 0x103c22b831303c1) (w 0x2d424f806d096e 0x12cc25883db012e 0x9bc253406980d2 0x66c0c284b307ba)) (q (w 0x127443c80270052 0x1fb402c8109010e 0x38c091406d8fd2 0x1b3c24e409d81ca) (w 0x14ea0a2c8070742 0x12a20a3c8bf0f82 0xc4c24f81450c46 0xe4c0368461028e))))) (q (q (q (q (w 0x1b603184ad0456 0x1f6a0a3c3910961 0x1274083803f016a 0x52e1d0849d00a6) (w 0x128c0a580bb0b8d 0x294288414b80da 0x113c2b0414f8966 0x4d417941518ac6)) (q (w 0x1144288415b8276 0x57600680b50a2e 0x5c62b184510ab9 0x320b9c1ad0639) (w 0x1b4c2a64179847a 0x16320bdc245048e 0x6d42e5418d88a2 0x4d409c8696834b))) (q (q (w 0xc441ca41ad8276 0x6360c68592835f 0x2d41798205040d 0xb9408541b7801a) (w 0x56e09c815a837b 0x3b20e2c1a30ee1 0xc0411c41d18f5a 0x26407b41d9801a)) (q (w 0x1734091809d00a2 0x1d4442480b500ca 0x1340c1815b02a2 0xf40988771060e) (w 0x5641fd82e5029a 0x8e4006819903b2 0x1b6c0db403d8caa 0xf400682390332)))) (q (q (q (w 0x5fc05481208133 0x8240b4815f0ef2 0x20bc179839f06ee 0x26446981bd00c2) (w 0x66401e81790db6 0x195411c815102b6 0x341b3803d801a 0x1e8c0df80d88133)) (q (w 0x65c1b48697069e 0x2640cc81910316 0x26601e800d03fe 0x8ec0e0842d0079) (w 0x1eb400d40d9801a 0xcf407680a50646 0x3405a803d06d2 0x7f406c818d02ba))) (q (q (w 0x6640c8818b0d2e 0x69408340d9801a 0x66406c865c81ef 0x5f206cc099001a) (w 0xf40068875016a 0x57421c81ca8243 0x2840a8c17f087e 0x56e006823f03b6)) (q (w 0xa2c07680a502a1 0x4b40ad8105011e 0x7f4090806500be 0x19740ae823f03b6) (w 0x3405a836902e2 0x26606c8099007a 0x3405a83790045 0x8e04c80d9007a)))))) (q (q (q (q (q (w 0x8fc0c8878b02cd 0x7f40d6803d001a 0x6b405f802302d2 0x266011803d001a) (w 0x8fc11e81690d11 0x6643aa8023007a 0x26604c80bf801a 0x3405a821f01ed)) (q (w 0xf404c8369069e 0x3de11f800c81b3 0x3dc0fe816902f1 0x8ea05fc023017e) (w 0x6441bf817701b2 0x6b40c581fd0046 0xf404c8369067a 0x3600680bf0332))) (q (q (w 0xb14287402383aa 0x26600681e0807b 0x1b425140bf8bde 0x3de08d849c81b3) (w 0xfa2000c0010a65 0x1cf2090c00d07ba 0x3e20a8c16f02da 0x6ec0dc80fd0542)) (q (w 0x3f600681b081f3 0x8ba0adc00d0469 0x3417b415d801a 0x59e006838c82bf) (w 0x8c20b7c00d0711 0x3439a4171801a 0x5e6006838a82ef 0x71a0bec00d0c69)))) (q (q (q (w 0x340b2417f801a 0x24e006809282cb 0x17d20c6c00d0519 0x341e541a5801a) (w 0x6c6006830a835b 0xa620dbc00d04e5 0x3418a41b9801a 0x6ee2ef852c801b)) (q (w 0x26c05b834502e5 0x26204dc1f50c7a 0x13e417c40b78822 0x6f62b7809882e7) (w 0x1fd20e0c4150131 0x262001c00300be 0x429141c787ee 0x4740364001805a))) (q (q (w 0x7561d088c88397 0x7660aa82cb0131 0x341d983a108fd 0x57a0f0c50906e2) (w 0x78424f41eb8222 0x786191833b0686 0xd741a281eb093d 0x5f428a41eb8646)) (q (w 0xb2c28481eb03e3 0xcf40f841eb897a 0x11fa0fec2cb02aa 0xc84116801f001a) (w 0x5f428a8345093e 0x7f428481eb0766 0x140c0aa8261054a 0x14042e182cb0646))))) (q (q (q (q (w 0x20dc18e83050a1a 0x20dc281831d03c2 0x340c680ec801b 0xaea006c2cb02aa) (w 0x57a00fc0ff05de 0x14240888323106a 0x12f41a2849f067a 0x434385847e81ff)) (q (w 0x7862f781d882fb 0xb2c0c640ff81fe 0x3fe07f80ed02aa 0x2620c6c6430131) (w 0x190c0ec41eb82aa 0x984150808083fb 0xb2c1a381f08403 0x3040e8420782aa))) (q (q (w 0x93428740a18142 0x140c084822d01da 0x2841cb82070c5a 0x143428085070766) (w 0x81c100832301fe 0x140428686fb072e 0x7c2050c1fd01fe 0x143405085c31122)) (q (w 0x3fc0aa82cb0a02 0x22a43f1823c8143 0x136a0e8c11d09fe 0x7c61d086cf100e) (w 0x2262100c2b30a1d 0x22741d94207900e 0xb2c0c6849e8413 0x12f40aa86ed02fa)))) (q (q (q (w 0x12c02c807a82fb 0xac40fb87eb0e06 0x836306841a8097 0x127c08a804b08fd) (w 0x12f40be85090222 0x1ce039820c8097 0x1cc106c3670bdd 0x44424f811508fe)) (q (w 0x14441ee8099097a 0x12c16682dd0a06 0x5f4284811508fe 0x554280850d04b6) (w 0x1fac158404b897a 0x19142814073833a 0x1c24288417d87ba 0x1fac0b4809902fa))) (q (q (w 0x554039823f047a 0x1cc0cb820c80e7 0xcd42f681d880e7 0x143439c839500fa) (w 0x127c08885090a02 0xe52039c4bd00e6 0x45424f850904f6 0x1434039847f021a)) (q (w 0x12e02584bd0a02 0x28400d407386e6 0x5f603986ed00fb 0xb8443b82e50885) (w 0x140428687dd0d72 0x5f60be80730096 0x145c0cec79f0035 0x8f4108804b06ba))))))))) (q (q (q (q (q (q (q (q (w 0x5f60cb817d0a2a 0xa0401980710bc1 0xd3c0ff83990cc2 0x1dec17440c7818e) (w 0x19843f5818b10aa 0x170c14e82fb0066 0x31c30685010a1a 0x42444c8873015e)) (q (w 0x5f423f810d093e 0x31e25e804b00e6 0x7c28181b10a1d 0x41c07680c70732) (w 0x127c0aa860d0212 0x1cc0be847f021a 0xb2c0c6401f897a 0x127c0aa8399018f))) (q (q (w 0x1cc0be847f021a 0x2bc30d418d897a 0x1c443487790152 0x6342e1801f05f6) (w 0x43424f850d0a02 0x12c039817d08fe 0x61c0ae401f897a 0x145c10e81db02aa)) (q (w 0x12e25e801f09fe 0x14c03b80390dcd 0x21a443787791132 0x127c286850103fa) (w 0x1424089847f021e 0x12f400f84ff022e 0x3342e340398096 0x11fc087849f0072)))) (q (q (q (w 0x12f400f84ff0226 0x96c18682848073 0x41c01f88328097 0x12c03a80711132) (w 0x1424280886f0e9a 0xc401c850d022e 0x127c089847f005e 0x12f400f84ff021e)) (q (w 0xfc0638868807f 0x127c08b850902aa 0x12f400f84ff021e 0x136c40780d2807f) (w 0x127c02980571132 0x13fc089847f021e 0xfc01c84bd003e 0x170c1ac88768097))) (q (q (w 0x1cc1dc807880e7 0x21bc01c803f0096 0x44c284849f08fe 0x7c27f8117021e) (w 0x7e280850d097a 0x41a01cc89901a5 0x136a01fc01f0412 0x254025c05300ae)) (q (w 0xe2039c03f00af 0xfc02b803f00a6 0x3442e34057803e 0x81c00f405780ae) (w 0x1d403980d480eb 0x192202bc01f00ae 0xbc00f804b0766 0xe2017c03f00ae))))) (q (q (q (q (w 0x1f8c3b8876302a6 0x1faa01cc01f0476 0xe600f80390f26 0x145409083af0a1d) (w 0xd3c15f85030312 0xe541cb813f0a22 0x13fc08f850900c2 0x7c280850d0072)) (q (w 0x226201cc02f08fe 0x182414080d50fd2 0x47c28487c3069a 0x7c280850d09fe) (w 0xfe01c802f08fe 0xeac1d9864109b5 0x1442025c01f0f92 0x1f8c3b881a3007a))) (q (q (w 0x1844027803701ea 0x12c28180e50fee 0xbc23f801f007e 0x354006801a805f) (w 0x136c08281090032 0x1f24025802f1132 0x136a006c01f0072 0x7c0068095105e)) (q (w 0x8a006c01f0fd2 0x140428682a306c2 0x66165801f02aa 0x140428681930045) (w 0xbe165801f02aa 0xb2c0aa86ab0045 0x8f43f18875005e 0x13fc2868501003e)))) (q (q (q (w 0x3424f847f0232 0x8c10085108047 0x8f43f188750a2a 0x11fc08c84ff02aa) (w 0x8e00f800d093e 0x1f0c0a881910e51 0x8c0f0834b068e 0x6423f811909fe)) (q (w 0x127c00f85010a1a 0x1af42714019801a 0x9fc0d9806e8047 0x1b2c394800d0732) (w 0x1f8a017c01f0032 0x46427f86e30322 0x1434017886d08fe 0x3424f801f0a02))) (q (q (w 0x8440ce402f8032 0x11fc08c84ff047a 0xe641ae87c305c2 0x145c280850d072a) (w 0x1454006849f003e 0x1f8a01cc02f0032 0x46427f823d10ea 0x1404286886d08fe)) (q (w 0xe4006849f003e 0x80200cc019005e 0x1c0c0e8851502aa 0x47427f811b08fe) (w 0x3424f80190a12 0x17b40f5402f803e 0x11fc38181d103e2 0x47427f801f0236)))))) (q (q (q (q (q (w 0x3424f80190a12 0x144430c85030f9a 0x1f8c11f8159005e 0x11fc38181d10dc6) (w 0x47427f801f0236 0x3424f80190a12 0x47436d84fe8033 0xbe00c800d093e)) (q (w 0x13fc08c886d08fd 0xbc28480a10db6 0x127c00f85010a1a 0x21b2017c019001a) (w 0x47423f85090142 0x7c280850d0232 0x180201cc00d093e 0xb7c281851107ba))) (q (q (w 0xe541cc87c3059e 0x145c0aa85010a1a 0x87c11d81f90a2a 0x6401c84ff003e) (w 0x65c23f40198142 0x13fc00c85090236 0x3424f802f0072 0x20741ca400d8036)) (q (w 0xdb416788828033 0x2fa00cc0190f86 0xb3c288850307ba 0xe643e1836b0dca) (w 0x554280850d072a 0x284011401f80fa 0x143400f88910036 0x20341ca401f8a02)))) (q (q (q (w 0xbe1ef80988047 0xc3406b81570ef1 0x4241e984ea8073 0x2ec3f9403d8d6e) (w 0x12e08e83ac807f 0x36402587e70a79 0x12bc08784cc8097 0x132408684aa809f)) (q (w 0x1c7442f40578916 0x12ea037c03f09d6 0x1202039c295022a 0x12ea03ac4bf022a) (w 0x1f641c82950226 0x13aa017c02d005d 0x25602f80650cbe 0xbc41aa82a90bc5))) (q (q (w 0x13ac08f84e08143 0x15942b440af802a 0x7bc3538548817f 0x336301856a818f) (w 0x14a2068c8070c61 0x35604c802d805a 0x34414a40f58826 0x4ec02781190f82)) (q (w 0x97409c813504b2 0x5c4257855704be 0x20e407a86f3119a 0x4ec09c84e7005a) (w 0x76c1d4837d026a 0x8642d5404f8ce6 0x344027801a81a3 0x4ec09c88390a52))))) (q (q (q (q (w 0xe0c06a404f826a 0xb4c379809881a3 0xe9406885a507e6 0x229c016c02d074e) (w 0x4d409d8139009e 0xb419985f6809f 0x3342d2402d809e 0xe9c1d283db07be)) (q (w 0x11ec1a786fc809f 0x13e02785a0819b 0x352068c33f0ee5 0x143406685a9081e) (w 0x123a016c04f005a 0x1d540c3819b0e96 0x13ec01685951072 0x14a409d8139026a))) (q (q (w 0x13e20885a0805b 0x3360ef83290115 0x169427783db02fd 0x4e409d8135005a) (w 0x6a016c01b0a52 0xab4016404f809e 0x3541c185a481ab 0xb405a88230132)) (q (w 0x13c09d8139026a 0x31c0f78518805b 0x16341ed858a809f 0x3561e286d0818f) (w 0x209207ac02d06c1 0x982083c02d0366 0xb435a4121805a 0x4e601686e4826b)))) (q (q (q (w 0xcda008c02d0021 0xb4355413b805a 0x5460168814827f 0x20920aac02d10ed) (w 0xb42f5415d805a 0x5f6016837e82e3 0x1f0a0c4c02d0325 0xb4003418d805a)) (q (w 0x6460168688800f 0x220a030c02d00c1 0xb41954193805a 0x58e0168162833b) (w 0x1b1a0d9c02d0761 0xb402841d1805a 0x766016877680a3 0x8a00cc02d0031))) (q (q (w 0x1f7c0834023805a 0xd6a016c1990b0e 0x1ac1218241019e 0x104401740cf8a96) (w 0x156428d80cf0036 0x3cc0e3402f8aa2 0x22fc40384e0819f 0x2ec31340f38f82)) (q (w 0x5a40be40c18182 0x14d408f8484820f 0x40d8411f8aaa 0x266000809882fb) (w 0x150a0d8c3eb0af9 0x40dc41c7832e 0x6f600081bc8373 0x177408b869102bd))))))) (q (q (q (q (q (q (w 0x16dc05a854309a2 0x150c049852c822f 0x37407180b50376 0x16c2b7817883c3) (w 0x22bc0f081130926 0x150c268852d01a2 0x45c2cc8109016a 0x23c071808d0c7e)) (q (w 0x6f2046c0a90c92 0x23428880a987ce 0xdec288408d844e 0xbc404684b30f82) (w 0x45e2c6801b0afe 0x163400984330045 0x23407187af029e 0x45c2cc856f0036))) (q (q (w 0x21c2e340238afe 0x193c2b740878fda 0x7740d240b98172 0x76c451823a822f) (w 0x37c08b85430392 0x14b42888493021a 0x134404380b9029e 0x12cc00d857f0046)) (q (w 0x1192011c58d011a 0x15bc1ad828900d6 0x15fc178802301ba 0x1600d858d000a) (w 0x15bc00280bb1085 0x8e1f38098800b 0x56a043c0010205 0x4300408d8002)))) (q (q (q (w 0x2ee01784628173 0x22a017c02f02c9 0x407e408b8002 0x3f600083ba81bf) (w 0x2da066c0010199 0x40e040b78002 0x40e1c281ca8003 0x3e2079c0b501e5)) (q (w 0x7640e840f9826e 0x49605a8124822f 0x1732066c40d0199 0x2c0104137816a) (w 0x860dc80888017 0xc0c1db815701ad 0x17f404c414f85fa 0x56e0b1839682af))) (q (q (w 0x2620b1c2a70ca6 0x61c0464165884a 0x61e0558098811b 0x183c072882f09d9) (w 0x29c05180890966 0x84c09480bb00fe 0x13cc2d1852d0376 0x46c258407f8456)) (q (w 0x3dc00a40a38922 0xfec0ac8204814f 0x2ee0cc823f0db6 0x3de02c806b090d) (w 0x89c45e88110399 0x28a094c0f7090e 0x112c09480a387be 0xfda094c11b0192))))) (q (q (q (q (w 0xfda0ddc2a70db6 0x16b20e0c2a7023a 0x5720e5c14d0f0a 0x6ec0e081cb02c2) (w 0x4a402c811d0302 0x71a0aec3dd07be 0xf740ae81618336 0x7320aec129023a)) (q (w 0xb440c0c71d004e 0x32426088ad044e 0x602088c11d0222 0x1dd20c0c227117a) (w 0x15bc03b810101de 0x65c02c801d004e 0x644102401d8302 0x5ac11f86db029a))) (q (q (w 0x16405a8197003a 0x741348536803b 0x324094815d0222 0xa3c0b0401d823a) (w 0x1de02c8183032e 0x42406ac02901a9 0x61411388bd039a 0x112c08d80f7090e)) (q (w 0x32408e801d00ee 0x32400e80770146 0x1f24234401d823a 0x9c06a861280ef) (w 0x1ac1138109039a 0xb42b740a3917a 0xf74276402d828e 0x28c01640d589ca)))) (q (q (q (w 0x221411e402d803a 0x7dc0ff8073033e 0xc04016844b038a 0x124c1ed849080e7) (w 0xf2426840a380e6 0xb403980a3022a 0xeac11381cc805b 0xd7c0504073917a)) (q (w 0x28e0bc851c8143 0x1402077c7ff0245 0x3bc2a640f79056 0x106407b40ef8246) (w 0xf7c04c8469082e 0x3be091846901de 0x102404c40f78026 0x10941ef820a8203))) (q (q (w 0x1a3c107411183ca 0x8c006411589ea 0xf4a00ec01d016a 0x112a08dc1090fee) (w 0x2a091c3850296 0xd8c05382210076 0x46c367846f004a 0x740918271028a)) (q (w 0x22f403380a68017 0xc8c3a9816e804b 0x9425382c30016 0x51423c86cf0236) (w 0x262005c01d0246 0x514016800b0be2 0x2d4006801d0246 0x7603484ac8017)))))) (q (q (q (q (q (w 0xf2012c6cf03a9 0x1b3c07284eb00ca 0xfa01ec00b004a 0x2c01e81050fd2) (w 0x12340cb864a807b 0x7401e84cb021a 0x12341d0806f0016 0x7401e84cb021a)) (q (w 0x43425f403d8016 0x624040403f8902 0x68c1414067866a 0x42c19d833d033a) (w 0x1be169860b027e 0x206249810d09a1 0xc2400d80b90ac5 0x29e01e82510702))) (q (q (w 0x46e24c810d09ad 0x48e26a810d092d 0x153405383df0ab5 0x3bc1e340a78ffe) (w 0xa7c14b81d7024e 0x1b3c19d81350366 0x35404c41298fd2 0xdac09c841503ae)) (q (w 0x4a41ca83990036 0x4a636780190fd2 0x3f20a2c6bd0621 0x4dc0cc808109b2) (w 0x6c08d81450246 0x340538129007e 0xe64005801d016a 0x4de01e839506ba)))) (q (q (q (w 0x36c11383530399 0x29c01e813700de 0x15c46780fc80df 0x2ec08d80810036) (w 0x4a419e8123007e 0x2c00e80b5001a 0x2e01e80a700de 0x2d400685f10379)) (q (w 0x2c16c8659067a 0xf4053806f026a 0x1a040b487c48017 0x1c040cb805901ea) (w 0x29c00583a10562 0x8da005c0b5007a 0x760fd80d302a6 0x183201ec0df0019))) (q (q (w 0x3ac31d403f80ca 0xd443d440578476 0x6fc06b80d30686 0x2cc30686db0476) (w 0x19600581f70266 0x1f2404182230039 0xec05981310256 0x1a1200ec60f0c1a)) (q (w 0x74111805701d6 0x8fc0b6860d0c9a 0x7630780b30476 0x9d433e80750a49) (w 0x3400d80dd0422 0x183c04780d1016a 0x4431b800b0f92 0x2c032801d03f6))))) (q (q (q (q (w 0x64030817280af 0x2cc32680f501a2 0xf8c0d0802c8033 0xbb418e83230172) (w 0x64275835f06ae 0x37411e80e709d2 0x740ff84c30c4e 0xec02b801b00ca)) (q (w 0x2c059860f0c1a 0x3441df84ea8033 0x95c2e3814e805b 0x2cc274802d05f2) (w 0x6410884030076 0x7fc02b86270986 0x183c306803b003a 0xfc032801b0016))) (q (q (w 0x434260400b8016 0x73a00cc0fb0906 0x2c02580b30b8e 0x32a012c025003b) (w 0x171c00580b30206 0x9600e8807004a 0x1e403d81530069 0x75c36780ae805b)) (q (w 0xb9c05988c70016 0x7600e80250016 0x4d41ca877f0319 0x34408c8704804b) (w 0x3c29a84850c9a 0x75c005830f0492 0x17ec17f8120806b 0x1a201fc0b301a2)))) (q (q (q (w 0x9401f80578032 0xd409a83950016 0x3940248066804b 0x111c270403f867e) (w 0xe6c19f8041007e 0x75c005836d0d9e 0xcfc00c8040807f 0x2c02b40198016)) (q (w 0x6600c83988083 0xd400c803f0325 0x1834038809e8033 0x25c196833f0c1e) (w 0x54097812b0232 0xd40eb800b09c2 0x4fc0f640158d9e 0xdb4012403f8c1e))) (q (q (w 0x22f43fb8037007e 0xd400c801501ca 0x39c04780d0802b 0x2cc30681050076) (w 0x5600e80150082 0xc4238812f0405 0xc0c1db82f501ae 0x75c00581550ee6)) (q (w 0x2cc19f831b04a6 0x35200cc33f0732 0x1522012c0ef0e12 0x1464260854709b2) (w 0x43c1de84d48063 0xd740c4804f0062 0xcf40058013072e 0x9405c86268017)))))))) (q (q (q (q (q (q (q (w 0xcf400d800b0986 0x6403481d70732 0x4d414d802c8017 0xe6412381d70676) (w 0x64005805b056e 0x4b433c83c68017 0x5543cc812701de 0x661c082e503ae)) (q (w 0x4c1ee84710079 0x4d418482b90baa 0xb841498019066a 0x2c16a82e505b6) (w 0x6ba005c015003a 0x3c16d813505c2 0x6600e80150016 0xcec09a80470059))) (q (q (w 0x3c0eb84770732 0xb5400c402580a6 0x7400a800b004a 0xaec13181428017) (w 0x6c200ac2bf070e 0x774423401987be 0xf7c050858a803b 0x2d40c58174804b)) (q (w 0xc626f8098805b 0x211a01ac3170131 0x15dc27b403783c6 0xfe438859e807b) (w 0x152018c6cd0061 0x1e7c1144041818a 0x11e05584250432 0xcbc1f0802f02cd)))) (q (q (q (w 0x74c1af87910662 0x149c366803d0082 0x262017c5230806 0x184258403d8c0a) (w 0x5ea020c55b099e 0x184020804987be 0x1312027c0c901d2 0x427e405387be)) (q (w 0x16e0f481aa80af 0xdd2032c3410f1d 0xf9c0c3406783e6 0x1b6c0a6800680d3) (w 0x65c0c181490562 0xc0e6400780ba 0x3e43f0405d844e 0xbac15e817106de))) (q (q (w 0x39c23e802910f2 0x1c001805d0212 0x2d430a806b044e 0x66443c810880df) (w 0x1c605a806b00ba 0x162c295872f099d 0x1be038806e80eb 0x8fa038c415037a)) (q (w 0x1e601681990322 0x218434086cf01dd 0x6640eb823f047a 0x1ee05a8003005a) (w 0x108403c82870451 0x22400080ab084a 0x6037807100f6 0x8fa038c82f0985))))) (q (q (q (q (w 0x1ee05a819910c2 0x1ec36d81070479 0xc03840818332 0x6000801a80e3) (w 0x140c3e680b503d5 0x6c05a85fd016a 0x133a000c00100de 0x1d42d9405380a6)) (q (w 0x6600c80be80df 0x23e02e81b50c29 0x134090821f0dfd 0x93c1d1887902a2) (w 0xb40018659011e 0x405a800700ba 0xf62003c3e7037a 0x94407783c708d6))) (q (q (w 0x240078013048e 0x1c4a003c0070496 0x20411f81590782 0x1e003819900f6) (w 0xb6004800f01ed 0x612022c00b0089 0x424013802904de 0xa6035802780ba)) (q (w 0x3fc1ca82e30a2d 0x400f84bd09fa 0x145400d80b5000e 0x13f2000c0b5000e) (w 0x1c396850f02fe 0x403c801b016a 0x3840a0807e8003 0x85408a84f50392)))) (q (q (q (w 0x143908017010e 0x1ac0d481df07b6 0x1722002c3e70132 0x33404580ed0c1a) (w 0xc03580050b5a 0xc404c8521018e 0x160ef83e70386 0x148402e83ab0205)) (q (w 0x5e04a87fc800f 0xed4417846d0f92 0xd2018c11d00da 0x1401ac3e70002) (w 0x8a002c0a90036 0x70c0028035000e 0x161f3803d0152 0x4067800104d1))) (q (q (w 0x45201ac3e7000f 0x1ac060864f01ba 0x135a01ec5330352 0x6da026c1df034a) (w 0x12e405281ad002a 0xf4076804d00e6 0x6c299806b0386 0x560e18003006a)) (q (w 0x1400d8001005d 0xd400a8871002a 0x541f38164802b 0xd400a806910e2) (w 0x5401f8524802b 0x1c2408f4015806a 0xb60018031005a 0x70c0028015006a)))))) (q (q (q (q (q (w 0x1f240e7402f8002 0x155441783b509d6 0xb5c015871a8063 0x1fb42b48183013a) (w 0x5f4384819b00b2 0xc01880630096 0x155429e80450386 0x400a802f0b2e)) (q (w 0x211c2df4015800a 0x8a411380708057 0xac34681c30132 0x141f381c3005a) (w 0x542a385310b3a 0x70c01340058002 0x9e2b7801580d6 0xae000826907ed))) (q (q (w 0xb4c035808d0085 0xbe0ef81c30156 0xc6212806b02c5 0xd6169806b02b5) (w 0xbc1f088710061 0x1401180270056 0xf9c01380988057 0xf9c00080ce804f)) (q (w 0x13c253402f806a 0x100c4678177098a 0xc41ef84210156 0x121a018c3e10046) (w 0x13c1da84c50226 0x22540cd8050807b 0x43c24384c5007f 0xf7c01e84a70232)))) (q (q (q (w 0xf601a83e70132 0xed402081130921 0xfc26740418192 0x12c408c810f0922) (w 0x9c017803d0082 0x6a017c0050056 0x114017855b0062 0x140158027006a)) (q (w 0xac30280228057 0x26401a8228805f 0xbc015800507ce 0x70c0558056800b) (w 0x1f24272402b802a 0xbe39784c5105e 0x6a4017801d094d 0xc64178076805f))) (q (q (w 0x1d4018801d0961 0x1084212802f07be 0xac0d4809907ee 0xc00a83e70002) (w 0xb41fb40038386 0x4001802310fe 0x6c00a80270386 0x45c024855a8007)) (q (w 0x10840d4872f00a6 0xf9c04c80ab084a 0x140138003002a 0xed402540038036) (w 0x63c1eb4005839e 0xb940cd810a802b 0x4ec05e8120803b 0xa44014402380ca))))) (q (q (q (q (w 0x13ac40384ca804f 0x6e4022402985ce 0x9c06280ac8057 0x9c2b780b6805b) (w 0x1a6c3348092805f 0x141401680c30f82 0x143c2a0852b0132 0x15bc0018001005e)) (q (w 0xfd4092402f804e 0x6a018c7c10fd2 0xec078402f805e 0x7d42b687bf0d7e) (w 0x3cc08e8028806b 0x36402580e90f82 0x19ba014c8bf006a 0x1f042b680e503ea))) (q (q (w 0x401481cf05ce 0xaa014c003001a 0xae01780270ade 0xbe01380030ba5) (w 0xfda01dc6cd0132 0x154275403d808e 0x15b441787c1079a 0x26201fc0b1118e)) (q (w 0xfc33b803d0d9a 0xee01d80270002 0x8a42128037028d 0x9c00083f70156) (w 0xde01d86cd0132 0x4e41a480390729 0xe605880850216 0x14c42a386cd0279)))) (q (q (q (w 0x7a01dc0010202 0x7e01b80030062 0x108402988cf0849 0xec00f80270156) (w 0x7e01d80270452 0x1f6403081190939 0x1fa43fe801709c2 0xfd401580010f82)) (q (w 0x1a00bc003001a 0x1e00f800b0bd2 0x5c01580010009 0x20c0f380d2800b) (w 0x654073807d0066 0x1efc01c805f031e 0x3ec058856d010a 0x5c0038005003a))) (q (q (w 0x34015800107ea 0x82002c003003e 0x1e0ab87c1005a 0x24400884270bf1) (w 0x16c071802304d6 0x30c01680650ff6 0xbc1fa802700ce 0x2e002802b000e)) (q (w 0xd4005801902bd 0x21fc01783f50222 0x45c0148027000e 0x55a003c0050056) (w 0x1104335400b805e 0x9c000851f042e 0x2c04d80208003 0xf7c037400d800a))))))) (w 0x18fc0d38001001a 0x14003800b0162 0x3 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,13020373107),(1,55),(2,16644587635),(3,13020405875),(5,1491059),(8,98967590600851),(10,9187564032779745771693),(12,8265105228602035527769),(13,114),(16,1753198),(18,37783175114047005764804687),(19,207),(21,240),(22,14429905042),(41,113260167553052),(45,1121514516997644435),(51,16711606441),(68,1753174),(76,966766),(81,657601420891963502),(85,13825335354),(94,972895731307700371),(156,1085491219483205826),(528,13825335386),(530,13825441903),(544,927827290380263451),(642,1753207),(743,1761463),(827,15033663581),(841,4612203982418153529373),(940,4243188036700694306842),(1040,968374534997622918),(1087,123159127646304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x19dc22087590acd 0x173c04480270a3e 0x16ca006c00b070a 0x26400c83df004a) (w 0x173c044800d0a0a 0x1c0058027070a 0x21fc01040018002 0x400580270b9e)) (q (w 0x4409c80148003 0xb419e805b017a 0x1400580670056 0x2e0008021000b) (w 0x2ac21286930841 0x1c013800b00a6 0x6c00080050112 0x105c1ef80a28003))) (w 0x224013854d0ab6 0x2400780131042 0x180010a02 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h79 h80 h87 h95 h109 h111 h115 h117 h123 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u119 := (R u127 (R u117 (R u87 Z2847 87) 117) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u61 := (R u125 Z3124 125)
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2400178 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1441,Z2965,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z434 65),(R u98 Z1838 98),(R Z3902 u93 93),(R u65 Z434 65)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z2151 98),Z4037,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R u63 Z2396 63),(R Z4121 u121 121),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z125 65),Z1540,(R Z3093 u188 188),(R u65 Z125 65)⟩,⟨Z512,(R u98 Z1944 98),(R Z3924 u93 93),Z512⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2222 u111 111) u123 123),(R Z4054 u93 93),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1225,(R u34 (R u18 Z2560 18) 34),(R Z4142 u115 115),Z1225⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1666 1) 34),(R u63 Z3241 63),(R u65 Z238 65)⟩,⟨(R u79 Z556 79),Z2019,Z3946,(R u79 Z556 79)⟩,⟨Z926,Z2257,(R Z4073 u115 115),Z926⟩,⟨(R u82 Z1332 82),(R u125 (R u117 Z2735 117) 125),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 Z341 79),(R u98 (R Z1745 u66 66) 98),(R u63 Z3274 63),(R u79 Z341 79)⟩,⟨Z638,Z2055,Z3988,Z638⟩,⟨(R u117 (R u87 Z1053 87) 117),Z2333,Z4100,(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1404,Z2859,Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1469 u61 61) u157 157),(R u63 Z3019 63),(R u65 Z27 65)⟩,⟨(R u65 Z446 65),Z1852,Z3907,(R u65 Z446 65)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z2158 98),Z4041,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1202,(R Z2456 u176 176),(R Z4126 u109 109),Z1202⟩⟩,⟨⟨(R u65 Z129 65),(R u63 Z1566 63),(R (R Z3118 u123 123) u128 128),(R u65 Z129 65)⟩,⟨(R u79 Z539 79),Z1961,Z3929,(R u79 Z539 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2229,(R Z4058 u93 93),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1248,(R u98 (R u82 Z2587 82) 98),Z4150,Z1248⟩⟩,⟨⟨Z282,(R u98 (R u65 Z1694 65) 98),(R u63 Z3245 63),Z282⟩,⟨Z565,Z2039,(R Z3951 u109 109),Z565⟩,⟨(R Z967 u115 115),Z2262,(R Z4078 u126 126),(R Z967 u115 115)⟩,⟨(R Z1364 u155 155),Z2753,(R Z1364 u155 155),(R Z1364 u155 155)⟩⟩,⟨⟨(R u87 Z345 87),Z1764,Z3488,(R u87 Z345 87)⟩,⟨Z671,Z2060,(R Z3998 u109 109),Z671⟩,⟨(R u82 Z1107 82),Z2345,Z4105,(R u82 Z1107 82)⟩,⟨Z1424,(R Z2884 u184 184),Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1500,(R u63 Z3029 63),(R u65 Z31 65)⟩,⟨(R u65 Z452 65),(R u117 Z1894 117),(R Z3912 u115 115),(R u65 Z452 65)⟩,⟨Z790,(R Z2191 u171 171),Z4046,Z790⟩,⟨(R u87 Z1213 87),Z2472,(R Z4131 u109 109),(R u87 Z1213 87)⟩⟩,⟨⟨Z184,(R Z1629 u160 160),(R Z3123 u128 128),Z184⟩,⟨(R u79 Z544 79),Z1985,(R Z3934 u115 115),(R u79 Z544 79)⟩,⟨(R u82 Z906 82),Z2240,(R Z4063 u93 93),(R u82 Z906 82)⟩,⟨(R u82 Z1316 82),Z2664,(R Z4156 u115 115),(R u82 Z1316 82)⟩⟩,⟨⟨Z307,(R u98 Z1731 98),(R u63 Z3266 63),Z307⟩,⟨Z601,Z2043,Z3957,Z601⟩,⟨(R u82 Z1007 82),Z2273,(R Z4083 u109 109),(R u82 Z1007 82)⟩,⟨(R Z1388 u95 95),(R u117 Z2782 117),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z386,(R Z1795 u115 115),Z3641,Z386⟩,⟨Z707,Z2076,(R Z4006 u115 115),Z707⟩,⟨(R u82 Z1115 82),(R Z2377 u109 109),(R Z4111 u121 121),(R u82 Z1115 82)⟩,⟨Z1428,Z2904,Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1504,(R u63 Z3036 63),(R u65 Z115 65)⟩,⟨Z492,(R u98 Z1936 98),(R Z3917 u126 126),Z492⟩,⟨Z794,(R (R Z2217 u111 111) u123 123),(R Z4050 u93 93),Z794⟩,⟨(R u87 Z1217 87),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4137,(R u87 Z1217 87)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1654 u95 95) u128 128),(R u63 Z3233 63),(R u65 Z225 65)⟩,⟨(R u79 Z550 79),(R (R Z2008 u111 111) u119 119),(R Z3939 u126 126),(R u79 Z550 79)⟩,⟨(R u82 Z912 82),Z2253,Z4068,(R u82 Z912 82)⟩,⟨(R u82 Z1325 82),(R Z2695 u115 115),(R Z4164 u126 126),(R u82 Z1325 82)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R u98 Z1737 98),(R u63 Z3270 63),(R u87 (R u79 Z334 79) 87)⟩,⟨(R Z616 u80 80),Z2051,Z3983,(R Z616 u80 80)⟩,⟨(R u82 Z1011 82),(R (R Z2300 u61 61) u173 173),(R Z4091 u115 115),(R u82 Z1011 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2805 u126 126),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z401 u80 80),(R u98 Z1828 98),Z3895,(R Z401 u80 80)⟩,⟨(R Z720 u80 80),(R (R Z2115 u109 109) u121 121),Z4014,(R Z720 u80 80)⟩,⟨(R u87 Z1161 87),(R u63 Z2385 63),Z4115,(R u87 Z1161 87)⟩,⟨Z1433,(R (R Z2909 u119 119) u128 128),Z1433,Z1433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1442,Z2966,(R u65 Z24 65)⟩,⟨(R u65 Z437 65),(R u98 Z1839 98),Z3903,(R u65 Z437 65)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z2152 98),Z4038,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R u63 Z2399 63),Z4122,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1551 u93 93) u126 126),(R Z3094 u188 188),(R u65 Z126 65)⟩,⟨Z515,(R u98 Z1948 98),Z3925,Z515⟩,⟨(R u82 (R u65 Z862 65) 82),Z2223,(R (R Z4055 u93 93) u109 109),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1226,(R u98 (R u82 Z2577 82) 98),Z4145,Z1226⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1668 1) 34),(R u63 Z3242 63),(R u65 Z239 65)⟩,⟨(R u79 Z557 79),Z2020,Z3948,(R u79 Z557 79)⟩,⟨(R u87 Z948 87),Z2258,Z4075,(R u87 Z948 87)⟩,⟨Z1341,(R u117 Z2736 117),Z1341,Z1341⟩⟩,⟨⟨(R u87 Z342 87),Z1746,Z3317,(R u87 Z342 87)⟩,⟨(R u79 Z645 79),Z2056,Z3992,(R u79 Z645 79)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z2336,(R Z4102 u126 126),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1413,Z2862,Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1470 u61 61) u157 157),(R u63 Z3023 63),(R u65 Z28 65)⟩,⟨(R u65 Z447 65),Z1854,(R Z3908 u109 109),(R u65 Z447 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z2160 98),Z4042,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u87 Z1210 87),(R Z2458 u176 176),(R (R Z4127 u109 109) u115 115),(R u87 Z1210 87)⟩⟩,⟨⟨(R u65 Z130 65),Z1606,(R (R Z3119 u123 123) u128 128),(R u65 Z130 65)⟩,⟨Z541,(R Z1979 u167 167),(R Z3930 u109 109),Z541⟩,⟨(R u82 Z901 82),Z2230,(R (R Z4059 u93 93) u115 115),(R u82 Z901 82)⟩,⟨Z1264,(R Z2619 u179 179),(R Z4152 u126 126),Z1264⟩⟩,⟨⟨Z289,(R u98 (R u65 Z1695 65) 98),(R u63 Z3246 63),Z289⟩,⟨Z595,Z2040,Z3952,Z595⟩,⟨(R u82 Z997 82),Z2266,Z4079,(R u82 Z997 82)⟩,⟨(R Z1366 u155 155),Z2767,(R Z1366 u155 155),(R Z1366 u155 155)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z1777,Z3496,(R u87 (R u79 Z346 79) 87)⟩,⟨Z703,Z2063,Z4000,Z703⟩,⟨(R u82 Z1108 82),Z2368,Z4107,(R u82 Z1108 82)⟩,⟨Z1425,Z2897,Z1425,Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1501,(R u63 Z3030 63),(R u65 Z32 65)⟩,⟨Z455,(R Z1900 u109 109),Z3914,Z455⟩,⟨Z791,(R Z2193 u171 171),(R Z4047 u121 121),Z791⟩,⟨(R u87 Z1214 87),(R (R Z2482 u111 111) u128 128),(R (R Z4132 u109 109) u126 126),(R u87 Z1214 87)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1630 u160 160),(R (R Z3198 u61 61) u190 190),(R Z190 u66 66)⟩,⟨(R u79 Z545 79),Z1991,Z3936,(R u79 Z545 79)⟩,⟨(R u82 Z907 82),Z2242,(R (R Z4064 u93 93) u126 126),(R u82 Z907 82)⟩,⟨(R u82 Z1319 82),Z2665,(R (R Z4157 u115 115) u126 126),(R u82 Z1319 82)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1732 98),(R u63 Z3267 63),(R u79 Z328 79)⟩,⟨(R Z612 u80 80),Z2045,(R Z3958 u121 121),(R Z612 u80 80)⟩,⟨(R u82 Z1008 82),Z2275,(R Z4084 u109 109),(R u82 Z1008 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u117 Z2783 117),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z389,(R Z1796 u115 115),Z3756,Z389⟩,⟨Z716,Z2077,Z4009,Z716⟩,⟨(R u82 Z1119 82),(R (R Z2378 u109 109) u126 126),Z4112,(R u82 Z1119 82)⟩,⟨Z1429,(R (R Z2906 u119 119) u128 128),Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1510,(R u63 Z3037 63),(R u65 Z116 65)⟩,⟨Z504,(R u98 Z1938 98),Z3918,Z504⟩,⟨Z795,(R Z2218 u111 111),(R Z4051 u93 93),Z795⟩,⟨(R u87 Z1218 87),(R (R Z2487 u80 80) u128 128),(R Z4138 u121 121),(R u87 Z1218 87)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z3234 63),(R u65 Z231 65)⟩,⟨(R u79 Z551 79),(R (R Z2009 u111 111) u119 119),Z3942,(R u79 Z551 79)⟩,⟨(R u82 Z914 82),Z2254,(R Z4069 u109 109),(R u82 Z914 82)⟩,⟨(R u82 Z1328 82),(R Z2696 u115 115),(R Z4165 u121 121),(R u82 Z1328 82)⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1739 98),(R u63 Z3271 63),(R u79 Z335 79)⟩,⟨(R Z617 u80 80),Z2052,Z3984,(R Z617 u80 80)⟩,⟨(R u82 Z1012 82),(R (R Z2302 u61 61) u173 173),(R Z4092 u115 115),(R u82 Z1012 82)⟩,⟨Z1394,(R u63 Z2811 63),Z1394,Z1394⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z1829 98),Z3896,(R Z403 u80 80)⟩,⟨(R Z721 u80 80),(R (R Z2116 u109 109) u121 121),(R Z4016 u126 126),(R Z721 u80 80)⟩,⟨(R u87 Z1167 87),(R u63 Z2388 63),Z4117,(R u87 Z1167 87)⟩,⟨Z1437,(R (R Z2910 u119 119) u128 128),Z1437,Z1437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1444,Z3007,(R u65 Z25 65)⟩,⟨(R u65 Z440 65),(R u98 Z1840 98),Z3905,(R u65 Z440 65)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z2154 98),Z4039,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2435,(R Z4123 u126 126),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z127 65),(R u63 Z1557 63),(R Z3096 u188 188),(R u65 Z127 65)⟩,⟨Z522,(R u98 Z1949 98),Z3927,Z522⟩,⟨(R u82 (R u65 Z864 65) 82),Z2224,(R Z4056 u93 93),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1228,(R u98 (R u82 Z2583 82) 98),Z4146,Z1228⟩⟩,⟨⟨Z275,(R u98 (R u65 Z1689 65) 98),(R u63 Z3243 63),Z275⟩,⟨Z558,Z2021,Z3949,Z558⟩,⟨(R u87 Z949 87),Z2259,(R Z4076 u121 121),(R u87 Z949 87)⟩,⟨Z1347,(R u125 (R u117 Z2746 117) 125),Z1347,Z1347⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z1751,Z3318,(R u87 (R u79 Z343 79) 87)⟩,⟨(R u79 Z646 79),Z2057,Z3994,(R u79 Z646 79)⟩,⟨(R u18 Z1094 18),Z2339,Z4103,(R u18 Z1094 18)⟩,⟨Z1421,Z2869,Z1421,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1471 u61 61) u157 157),(R u63 Z3024 63),(R u65 Z29 65)⟩,⟨(R u65 Z449 65),Z1867,Z3909,(R u65 Z449 65)⟩,⟨Z788,(R u98 Z2161 98),Z4043,Z788⟩,⟨(R u87 Z1211 87),(R Z2459 u176 176),(R Z4129 u109 109),(R u87 Z1211 87)⟩⟩,⟨⟨Z139,Z1607,(R (R Z3120 u123 123) u128 128),Z139⟩,⟨Z542,(R Z1982 u167 167),Z3931,Z542⟩,⟨(R u82 Z902 82),Z2233,(R Z4061 u93 93),(R u82 Z902 82)⟩,⟨(R (R Z1286 u93 93) u121 121),Z2647,(R Z4154 u115 115),(R (R Z1286 u93 93) u121 121)⟩⟩,⟨⟨(R Z296 u66 66),(R u34 (R Z1729 u2 2) 34),(R (R u63 (R Z3247 u61 61) 63) u191 191),(R Z296 u66 66)⟩,⟨Z599,Z2041,Z3954,Z599⟩,⟨(R u82 Z998 82),Z2267,Z4080,(R u82 Z998 82)⟩,⟨Z1369,Z2768,Z1369,Z1369⟩⟩,⟨⟨Z353,Z1779,Z3632,Z353⟩,⟨Z704,Z2064,Z4004,Z704⟩,⟨(R u82 Z1113 82),Z2370,(R Z4108 u115 115),(R u82 Z1113 82)⟩,⟨Z1426,Z2898,Z1426,Z1426⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1502,(R u63 Z3031 63),(R (R u65 Z34 65) u66 66)⟩,⟨Z486,(R u34 Z1917 34),(R Z3915 u121 121),Z486⟩,⟨Z792,(R Z2195 u171 171),Z4048,Z792⟩,⟨(R u87 Z1215 87),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4134,(R u87 Z1215 87)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1631 u160 160),(R (R Z3200 u61 61) u190 190),(R Z191 u66 66)⟩,⟨Z546,(R (R Z2005 u111 111) u119 119),(R Z3937 u121 121),Z546⟩,⟨(R u82 Z909 82),Z2250,Z4066,(R u82 Z909 82)⟩,⟨(R u82 Z1322 82),Z2690,(R Z4162 u121 121),(R u82 Z1322 82)⟩⟩,⟨⟨(R u87 Z329 87),(R u98 Z1735 98),(R u63 Z3268 63),(R u87 Z329 87)⟩,⟨(R Z613 u80 80),Z2046,Z3959,(R Z613 u80 80)⟩,⟨(R u82 Z1009 82),(R (R Z2297 u61 61) u173 173),Z4086,(R u82 Z1009 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u117 Z2789 117),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z398,(R u98 Z1826 98),Z3816,Z398⟩,⟨(R Z718 u80 80),Z2094,Z4010,(R Z718 u80 80)⟩,⟨(R u82 Z1120 82),(R (R Z2379 u109 109) u126 126),(R Z4113 u126 126),(R u82 Z1120 82)⟩,⟨Z1430,(R (R Z2907 u119 119) u128 128),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1516,Z3071,(R u65 Z117 65)⟩,⟨(R Z509 u66 66),(R u98 Z1942 98),Z3921,(R Z509 u66 66)⟩,⟨Z796,(R (R Z2219 u111 111) u123 123),(R Z4052 u93 93),Z796⟩,⟨Z1222,(R (R Z2538 u115 115) u121 121),Z4139,Z1222⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z3235 63),(R u65 Z232 65)⟩,⟨Z554,(R (R Z2010 u111 111) u119 119),Z3944,Z554⟩,⟨(R u82 (R Z916 u66 66) 82),Z2255,Z4070,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1329 82),(R Z2697 u115 115),(R (R Z4166 u121 121) u126 126),(R u82 Z1329 82)⟩⟩,⟨⟨(R u87 Z336 87),(R u98 Z1740 98),(R u63 Z3272 63),(R u87 Z336 87)⟩,⟨Z618,Z2053,(R Z3985 u93 93),Z618⟩,⟨Z1023,Z2329,Z4096,Z1023⟩,⟨Z1400,(R u63 Z2814 63),Z1400,Z1400⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1836 98),Z3899,(R Z405 u80 80)⟩,⟨(R Z723 u80 80),(R u98 Z2145 98),(R Z4034 u93 93),(R Z723 u80 80)⟩,⟨(R (R u87 Z1176 87) u95 95),(R u63 Z2390 63),(R Z4118 u115 115),(R (R u87 Z1176 87) u95 95)⟩,⟨Z1438,(R Z2911 u128 128),Z1438,Z1438⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1446,(R (R Z3016 u121 121) u126 126),(R u65 Z26 65)⟩,⟨(R u65 Z443 65),(R u98 Z1841 98),Z3906,(R u65 Z443 65)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z2157 98),(R Z4040 u109 109),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1182,Z2446,(R Z4124 u109 109),Z1182⟩⟩,⟨⟨(R u65 Z128 65),(R u63 Z1560 63),Z3117,(R u65 Z128 65)⟩,⟨Z528,Z1958,Z3928,Z528⟩,⟨(R u82 (R u65 Z866 65) 82),Z2228,(R Z4057 u93 93),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1235,(R u98 (R u82 Z2586 82) 98),(R Z4148 u121 121),Z1235⟩⟩,⟨⟨Z277,(R u98 (R u65 Z1692 65) 98),(R u63 Z3244 63),Z277⟩,⟨Z562,Z2031,Z3950,Z562⟩,⟨(R u87 Z960 87),Z2261,Z4077,(R u87 Z960 87)⟩,⟨(R Z1363 u155 155),(R (R u117 Z2749 117) u119 119),(R Z1363 u155 155),(R Z1363 u155 155)⟩⟩,⟨⟨(R u79 Z344 79),Z1763,Z3328,(R u79 Z344 79)⟩,⟨(R (R Z669 u93 93) u109 109),Z2059,Z3996,(R (R Z669 u93 93) u109 109)⟩,⟨(R u82 Z1103 82),Z2341,(R Z4104 u109 109),(R u82 Z1103 82)⟩,⟨Z1423,(R Z2883 u184 184),Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1473 u61 61) u157 157),(R u63 Z3025 63),(R u65 Z30 65)⟩,⟨(R u65 Z450 65),(R u117 Z1881 117),Z3911,(R u65 Z450 65)⟩,⟨Z789,Z2170,(R Z4044 u115 115),Z789⟩,⟨(R u87 Z1212 87),(R Z2460 u176 176),(R (R Z4130 u109 109) u121 121),(R u87 Z1212 87)⟩⟩,⟨⟨Z172,(R Z1628 u160 160),(R (R Z3122 u123 123) u128 128),Z172⟩,⟨(R u79 Z543 79),(R Z1983 u167 167),Z3933,(R u79 Z543 79)⟩,⟨(R u82 Z903 82),Z2235,(R (R Z4062 u93 93) u121 121),(R u82 Z903 82)⟩,⟨Z1288,Z2652,(R (R Z4155 u115 115) u121 121),Z1288⟩⟩,⟨⟨Z300,(R u98 Z1730 98),(R u63 Z3265 63),Z300⟩,⟨Z600,Z2042,(R Z3955 u115 115),Z600⟩,⟨(R u82 Z1000 82),Z2268,Z4082,(R u82 Z1000 82)⟩,⟨Z1375,(R Z2776 u53 53),Z1375,Z1375⟩⟩,⟨⟨Z385,Z1790,Z3639,Z385⟩,⟨Z705,Z2065,(R Z4005 u115 115),Z705⟩,⟨(R u82 Z1114 82),(R (R Z2376 u109 109) u126 126),Z4110,(R u82 Z1114 82)⟩,⟨Z1427,Z2901,Z1427,Z1427⟩⟩⟩,⟨⟨⟨Z88,Z1503,(R u63 Z3035 63),Z88⟩,⟨Z491,(R u98 Z1932 98),Z3916,Z491⟩,⟨Z793,Z2205,(R Z4049 u126 126),Z793⟩,⟨(R u87 Z1216 87),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z4135 u115 115),(R u87 Z1216 87)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1653 u80 80) u95 95),(R (R Z3201 u61 61) u190 190),(R u65 Z221 65)⟩,⟨Z548,(R Z2006 u111 111),Z3938,Z548⟩,⟨(R u82 Z910 82),Z2252,Z4067,(R u82 Z910 82)⟩,⟨(R u82 Z1323 82),Z2691,Z4163,(R u82 Z1323 82)⟩⟩,⟨⟨(R u79 Z331 79),(R u98 Z1736 98),(R u63 Z3269 63),(R u79 Z331 79)⟩,⟨(R Z614 u80 80),Z2047,(R Z3960 u126 126),(R Z614 u80 80)⟩,⟨(R u82 Z1010 82),(R (R Z2299 u61 61) u173 173),Z4090,(R u82 Z1010 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2795,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z400 u80 80),(R u98 Z1827 98),Z3866,(R Z400 u80 80)⟩,⟨(R Z719 u80 80),(R (R Z2111 u109 109) u121 121),(R Z4012 u121 121),(R Z719 u80 80)⟩,⟨(R u87 Z1158 87),(R (R Z2380 u109 109) u126 126),(R Z4114 u109 109),(R u87 Z1158 87)⟩,⟨Z1432,(R Z2908 u119 119),Z1432,Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1538,(R Z3092 u188 188),(R u65 Z118 65)⟩,⟨(R Z510 u66 66),(R u98 Z1943 98),Z3923,(R Z510 u66 66)⟩,⟨Z797,(R (R Z2221 u111 111) u123 123),(R Z4053 u93 93),Z797⟩,⟨Z1223,(R u34 (R u18 Z2557 18) 34),(R Z4140 u126 126),Z1223⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z3236 63),(R u65 Z237 65)⟩,⟨(R u79 Z555 79),Z2011,(R Z3945 u93 93),(R u79 Z555 79)⟩,⟨Z917,Z2256,Z4072,Z917⟩,⟨(R u82 Z1331 82),(R u125 (R u117 Z2734 117) 125),(R Z4167 u126 126),(R u82 Z1331 82)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R u98 Z1742 98),(R u63 Z3273 63),(R u87 (R u79 Z340 79) 87)⟩,⟨Z628,Z2054,(R Z3986 u93 93),Z628⟩,⟨(R u87 Z1052 87),Z2332,(R Z4098 u121 121),(R u87 Z1052 87)⟩,⟨Z1401,(R u63 Z2823 63),Z1401,Z1401⟩⟩,⟨⟨Z406,(R u98 Z1837 98),Z3901,Z406⟩,⟨(R u79 Z761 79),(R u98 Z2148 98),Z4035,(R u79 Z761 79)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R u63 Z2394 63),Z4120,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨Z1439,(R (R Z2935 u61 61) u185 185),Z1439,Z1439⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
