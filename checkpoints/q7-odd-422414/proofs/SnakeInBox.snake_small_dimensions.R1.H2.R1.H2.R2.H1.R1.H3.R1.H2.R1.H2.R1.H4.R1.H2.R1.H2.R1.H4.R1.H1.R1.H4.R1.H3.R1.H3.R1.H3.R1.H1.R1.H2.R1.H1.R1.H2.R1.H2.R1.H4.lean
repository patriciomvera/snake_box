import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2518804 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 14362001443) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 62125695688745) (lf 50033618231379) (lf 134705476960436)) (node (node (lf 15944596496403) (lf 15369683030) (lf 15944596496403) (lf 15944596496403)) (lf 8120639543) (lf 103971162662587912732344344) (lf 3211559)) (node (lf 10403111055) (lf 1441184869865881632) (lf 6376054863) (lf 3473751)) (node (lf 7046897705) (lf 1679437) (lf 9150634525732254580904) (lf 3416479))) (node (node (node (lf 1269901) (lf 15369355310) (lf 1269901) (lf 1269901)) (lf 1080961228892078224) (lf 7852433491) (lf 7852499005)) (node (node (lf 10256632912558071889926) (lf 131956428636256) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 833265998702641304) (lf 52233044189259) (lf 3408183)) (node (lf 6509830161) (lf 56630151028807) (lf 15101272273) (lf 3440993)) (node (lf 10994520702001000833058) (lf 44535523139655) (lf 1062978719843958954) (lf 100065222246416))) (node (node (node (lf 43431850270727) (lf 136351656640566) (lf 43431850270727) (lf 43431850270727)) (lf 4094107701) (lf 52232775721031) (lf 3227907)) (node (lf 7969822190145161576596) (lf 103366643826842) (lf 990912328639266970) (lf 3473729)) (node (lf 368681) (lf 1646665) (lf 1941733) (lf 3359083)) (node (lf 3020251149) (lf 113813011087502) (lf 62129722695761) (lf 100065759117336))) (node (node (node (lf 44532435656719) (lf 1876035) (lf 44532435656719) (lf 44532435656719)) (lf 11437260579666835947542) (lf 1777753) (lf 3424537)) (node (lf 1794203) (lf 103915929829532) (lf 6241755165) (lf 3342667)) (node (lf 88858040197222780681601030) (lf 1663051) (lf 127008761233574) (lf 3391859)) (node (lf 26941189349415) (lf 101553310987325458780586000) (lf 7852548147) (lf 102265050841116)))) (node (node (node (node (lf 4764852231) (lf 15435874339) (lf 4764852231) (lf 4764852231)) (lf 3288702993) (lf 50033618214931) (lf 66528305946681)) (node (node (lf 10182981059645284720658) (lf 136353804124246) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 3825541145) (lf 119311441764505) (lf 3244331)) (node (lf 10738679950) (lf 811075) (lf 53332555800657) (lf 3359067)) (node (lf 11342766217) (lf 7315529805) (lf 59930565173291) (lf 3539325))) (node (node (node (lf 1400975) (lf 136351119769646) (lf 1400975) (lf 1400975)) (lf 32439150206995) (lf 7852499029) (lf 208914994659388)) (node (node (lf 14429905047) (lf 15704342629) (lf 14429905047) (lf 14429905047)) (lf 33539064487979) (lf 50033349713947) (lf 3211577)) (node (lf 10805780625) (lf 56630151012359) (lf 1859683) (lf 3539297)) (node (lf 11745468587) (lf 52232238784527) (lf 62129722712141) (lf 117657408552976))) (node (node (node (lf 1216014781417381894) (lf 119859250413626) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 93091568025198314593337364) (lf 103366625961301253300994070) (lf 3350935)) (node (lf 50029725442067) (lf 1548349) (lf 53332555817037) (lf 3178821)) (node (lf 1876137) (lf 5973352521) (lf 57731273482279) (lf 3539307)) (node (lf 7315267629) (lf 44535523155985) (lf 1657386792527921232) (lf 117657945423896))) (node (node (node (lf 6493974569610265067656) (lf 117661569302606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101717107957911) (lf 66526963769431) (lf 3277083)) (node (lf 85837127663781805736280084) (lf 4228341815) (lf 123709890977949) (lf 3457359)) (node (lf 127005338443943) (lf 12175256455500821782594) (lf 62129454243881) (lf 3539315)) (node (lf 11142112670088899674126) (lf 123709085573321) (lf 203417436438578) (lf 119857237147676)))) (node (node (node (node (lf 13745036271623) (lf 100067235512366) (lf 13745036271623) (lf 13745036271623)) (lf 7583703057) (lf 120410953392339) (lf 1693419988130136120)) (node (node (lf 1237015) (lf 126458467762266) (lf 1237015) (lf 1237015)) (lf 94300641405253634983526424) (lf 136903762043081) (lf 3408175)) (node (lf 18143888220177) (lf 1745097) (lf 12986944728738600517712) (lf 3490139)) (node (lf 15637815465) (lf 14027432139) (lf 1630362445917470762) (lf 3441023))) (node (node (node (lf 1663147) (lf 117659958689846) (lf 1663147) (lf 1663147)) (lf 3691405331) (lf 16443416787) (lf 25636356158)) (node (node (lf 48930482233367) (lf 16643981413) (lf 48930482233367) (lf 48930482233367)) (lf 11584834534455804051498) (lf 12765570287405265141786) (lf 3440955)) (node (lf 123705863938201) (lf 98531217821732469624815622) (lf 15705342179) (lf 3359079)) (node (lf 12550791339) (lf 12322848423588720590862) (lf 7584194605) (lf 15369109520))) (node (node (node (lf 11745239183) (lf 126456320278586) (lf 11745239183) (lf 11745239183)) (lf 16443154611) (lf 119311441748167) (lf 3547567)) (node (lf 1270064574820999186) (lf 499771) (lf 6241869901) (lf 3293509)) (node (lf 125356406571176) (lf 14027399367) (lf 1612345298024710182) (lf 3375473)) (node (lf 12684992683) (lf 53331750412305) (lf 16175177937) (lf 15369175064))) (node (node (node (lf 7674638256168252850312) (lf 15369617486) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101167352135846) (lf 66526426882073) (lf 3522845)) (node (lf 6936696433977169445004) (lf 4094107697) (lf 123709890863261) (lf 3293521)) (node (lf 126455515512999) (lf 129206509478091) (lf 66528037642281) (lf 3424633)) (node (lf 792729753094504590) (lf 123709085573265) (lf 8121131093) (lf 126454307012636)))) (node (node (node (node (lf 110511187435657) (lf 117659421818926) (lf 110511187435657) (lf 110511187435657)) (lf 97318524493969) (lf 14631485651) (lf 16711884985)) (node (node (lf 47830433718279) (lf 15033213024) (lf 47830433718279) (lf 47830433718279)) (lf 136901614297257) (lf 123709622395033) (lf 3211569)) (node (lf 6509830173) (lf 1876181) (lf 15101305049) (lf 3211615)) (node (lf 32438747504683) (lf 15906513101) (lf 129758144512202) (lf 83572547584016))) (node (node (node (lf 13758603405) (lf 15369420854) (lf 13758603405) (lf 13758603405)) (lf 12483723443) (lf 1761367) (lf 16644964576)) (node (node (lf 84628054252200188107210760) (lf 136354877866086) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103916399648939) (lf 120960977617098) (lf 3350935)) (node (lf 319523) (lf 127008023109831) (lf 893029) (lf 3506535)) (node (lf 1053944579064430763) (lf 114363102478534) (lf 132507057873069) (lf 136349106503696))) (node (node (node (lf 1695887) (lf 13825065027) (lf 1695887) (lf 1695887)) (lf 1499191) (lf 118761685926086) (lf 3244303)) (node (lf 12550643867) (lf 499757) (lf 6510321741) (lf 3293511)) (node (lf 56628540153895) (lf 14564335817) (lf 127558852821190) (lf 3482023)) (node (lf 15906250925) (lf 62128917192777) (lf 132506789224625) (lf 136349643374616))) (node (node (node (lf 5570224147) (lf 136353267253326) (lf 5570224147) (lf 5570224147)) (lf 1515577) (lf 66526963769417) (lf 3260709)) (node (lf 8117414155484147122316) (lf 1441185969646010416) (lf 6510338135) (lf 3342675)) (node (lf 3825541159) (lf 129207314800843) (lf 136905372803303) (lf 3187075)) (node (lf 96218677297294) (lf 132506252353681) (lf 8121131093) (lf 11677319203))))) (node (node (node (node (node (lf 2617319431) (lf 14630469667) (lf 2617319431) (lf 2617319431)) (lf 3288719377) (lf 5839167571) (lf 2039929)) (node (node (lf 46732801122323) (lf 126458199326806) (lf 46732801122323) (lf 46732801122323)) (lf 66524279136281) (lf 103972048106303450790821912) (lf 3326247)) (node (lf 87971266216078) (lf 581699) (lf 12913153249393756520526) (lf 3490135)) (node (lf 89464347826477860678582280) (lf 5436448843) (lf 9150666052578913616040) (lf 3441021))) (node (node (node (lf 1400973) (lf 126455514972206) (lf 1400973) (lf 1400973)) (lf 1466419) (lf 6241853525) (lf 7315628093)) (node (node (lf 12282175639) (lf 136354475212896) (lf 12282175639) (lf 12282175639)) (lf 1116994424628740264) (lf 51133398278219) (lf 3424567)) (node (lf 10805813401) (lf 56630687899719) (lf 15101272225) (lf 3473761)) (node (lf 10994736874783114616866) (lf 52232238784587) (lf 129207784521898) (lf 102264245534736))) (node (node (node (lf 43433863553039) (lf 12482797626) (lf 43433863553039) (lf 43433863553039)) (lf 3825639445) (lf 52232775720983) (lf 3260675)) (node (lf 7969822186296669536392) (lf 103366643761306) (lf 120410617757850) (lf 3506497)) (node (lf 10773348927599370633250) (lf 5436416071) (lf 2007269) (lf 3391851)) (node (lf 7315234859) (lf 1712209) (lf 62129722695729) (lf 102264782405656))) (node (node (node (lf 82209907429036952849072140) (lf 15704342595) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11437260579666835849238) (lf 53332287348821) (lf 3490073)) (node (lf 14698373275) (lf 516155) (lf 105180088500219139439820828) (lf 3359055)) (node (lf 88859811084653856798556166) (lf 50033081294923) (lf 1908841) (lf 3424627)) (node (lf 26941189349391) (lf 123709085573325) (lf 7852417075) (lf 10469531676)))) (node (node (node (node (lf 2617434119) (lf 15704342563) (lf 2617434119) (lf 2617434119)) (lf 7583703085) (lf 5839151123) (lf 66527500640313)) (node (node (lf 117108525703317) (lf 123159932829786) (lf 117108525703317) (lf 117108525703317)) (lf 8120639529) (lf 123709622509769) (lf 3309867)) (node (lf 10738647182) (lf 630857) (lf 53332555800609) (lf 3391835)) (node (lf 15637749927) (lf 5436448781) (lf 59930564976683) (lf 3359103))) (node (node (node (lf 1663119) (lf 102266795671606) (lf 1663119) (lf 1663119)) (lf 3959857203) (lf 7852433429) (lf 208914457788476)) (node (node (lf 117659959230615) (lf 15705350250) (lf 117659959230615) (lf 117659959230615)) (lf 33539064487963) (lf 12765570287955625001034) (lf 3326265)) (node (lf 15100813465) (lf 56630687883271) (lf 7181492323) (lf 3162467)) (node (lf 129204361732267) (lf 43435743043599) (lf 7315742797) (lf 119856431841296))) (node (node (node (lf 1187983) (lf 123157785346106) (lf 1187983) (lf 1187983)) (lf 12416622771) (lf 12617996333166656897046) (lf 3416479)) (node (lf 50031738724379) (lf 4094124085) (lf 6510321755) (lf 3195205)) (node (lf 1482925) (lf 7047094345) (lf 1612345848116297798) (lf 3244397)) (node (lf 7315365933) (lf 53331750412361) (lf 1657386792527921200) (lf 119856968712216))) (node (node (node (lf 7674566190327676371080) (lf 119860592590926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101717107859607) (lf 53332287348761) (lf 3326235)) (node (lf 85837127663781805736280076) (lf 4228341807) (lf 121510733455517) (lf 3490127)) (node (lf 127005875314855) (lf 12175328513094859710530) (lf 66527500755017) (lf 3252619)) (node (lf 11142112670088899641358) (lf 132505178595529) (lf 203416228479026) (lf 123155772080156)))) (node (node (node (node (lf 22541666230281) (lf 102266258800686) (lf 22541666230281) (lf 22541666230281)) (lf 91882494582086001678942224) (lf 119861130461395) (lf 1693419987324829752)) (node (node (lf 30238247673875) (lf 128657491050586) (lf 30238247673875) (lf 30238247673875)) (lf 101717107974297) (lf 119311441666201) (lf 3440943)) (node (lf 2214830105) (lf 1876169) (lf 12986944728738600517664) (lf 3539291)) (node (lf 15637881001) (lf 14832738507) (lf 1630362445917274154) (lf 3473791))) (node (node (node (lf 909820593553129612) (lf 119858981978166) (lf 909820593553129612) (lf 909820593553129612)) (lf 92484965266054652776169490) (lf 14295916693) (lf 2040049)) (node (node (lf 48932092846101) (lf 16644874360) (lf 48932092846101) (lf 48932092846101)) (lf 11584834534455804051482) (lf 121510733439179) (lf 3473723)) (node (lf 123705863938193) (lf 118211393167559) (lf 1876069) (lf 3408231)) (node (lf 129205167055019) (lf 12322848423038629232654) (lf 62129722466349) (lf 126453501706256))) (node (node (node (lf 13892722831) (lf 128655343566906) (lf 13892722831) (lf 13892722831)) (lf 12685090997) (lf 119311441748119) (lf 3383707)) (node (lf 1286299) (lf 4094124085) (lf 6241869853) (lf 3342661)) (node (lf 1368103) (lf 14564270279) (lf 128108608643271) (lf 3408241)) (node (lf 15906218155) (lf 62127843434513) (lf 16175177905) (lf 126454038577176))) (node (node (node (lf 5570207763) (lf 126457662455886) (lf 5570207763) (lf 5570207763)) (lf 101167352135830) (lf 66526963769429) (lf 3178789)) (node (lf 8117288054694580748428) (lf 4094107681) (lf 995415378645057692) (lf 3162451)) (node (lf 126456052383911) (lf 13893214411) (lf 108807456308923179341512744) (lf 3449251)) (node (lf 96768768688294) (lf 132505178595473) (lf 8121131061) (lf 128653330300956)))) (node (node (node (node (lf 109962438246537) (lf 119858445107246) (lf 109962438246537) (lf 109962438246537)) (lf 132503030849705) (lf 1744981) (lf 1121530463204868280)) (node (node (lf 47832447000599) (lf 15369764960) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297241) (lf 136903761928345) (lf 3162419)) (node (lf 2214797329) (lf 125358554317000) (lf 15101305041) (lf 3318163)) (node (lf 58827026571307) (lf 14027432077) (lf 129758144512170) (lf 85771570872336))) (node (node (node (lf 112710479126669) (lf 126456051843126) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 52232775721043) (lf 3162371)) (node (node (lf 101715631349911) (lf 131957099724906) (lf 101715631349911) (lf 101715631349911)) (lf 103916399648923) (lf 990912328639266970) (lf 3375425)) (node (lf 352291) (lf 117661570236615) (lf 958565) (lf 3211625)) (node (lf 1417261) (lf 936862535504150670) (lf 1080994218402152652) (lf 85772107743256))) (node (node (node (lf 13892968591) (lf 14362001475) (lf 13892968591) (lf 13892968591)) (lf 31339772796967) (lf 118761685926038) (lf 3490065)) (node (lf 14698127515) (lf 499741) (lf 53332555702301) (lf 3342663)) (node (lf 30239724199943) (lf 15638077641) (lf 127558852821158) (lf 3506545)) (node (lf 15906349229) (lf 53331750363153) (lf 16174948529) (lf 10469269532))) (node (node (node (lf 3422773267) (lf 119861129461846) (lf 3422773267) (lf 3422773267)) (lf 3825655861) (lf 53332287234073) (lf 3309861)) (node (lf 10805797015) (lf 1441185969646010400) (lf 6510338127) (lf 3359063)) (node (lf 7046766631) (lf 14698537163) (lf 132506789404841) (lf 3219847)) (node (lf 1450033) (lf 8855378520966094717072) (lf 8121131061) (lf 12214255651))))) (node (node (node (node (node (lf 1543626759) (lf 15033172003) (lf 1543626759) (lf 1543626759)) (lf 7583703087) (lf 6107603027) (lf 66528306077785)) (node (node (lf 29139004497941) (lf 128657222615126) (lf 29139004497941) (lf 29139004497941)) (lf 3825639449) (lf 123709622509781) (lf 3424553)) (node (lf 87971266216078) (lf 614467) (lf 1843297) (lf 3211609)) (node (lf 11879653543) (lf 6241755211) (lf 1925227) (lf 3473789))) (node (node (node (lf 1663117) (lf 128654538260526) (lf 1663117) (lf 1663117)) (lf 32439284441139) (lf 7852466261) (lf 208914994790492)) (node (node (lf 14429659287) (lf 15435874405) (lf 14429659287) (lf 14429659287)) (lf 1116994424494424216) (lf 51133398278171) (lf 3473719)) (node (lf 10805813393) (lf 56630687948871) (lf 15101206689) (lf 3490145)) (node (lf 10994736881380184383522) (lf 52232238784583) (lf 1941613) (lf 9664225296))) (node (node (node (lf 43433863536647) (lf 113262180548666) (lf 43433863536647) (lf 43433863536647)) (lf 7852204085) (lf 52232641470487) (lf 3293443)) (node (lf 7969822190145161576584) (lf 846779546229620890) (lf 1810525) (lf 3522881)) (node (lf 1417385) (lf 5973286983) (lf 1892455) (lf 3441003)) (node (lf 4094042157) (lf 53331750412365) (lf 62129722499121) (lf 10201096216))) (node (node (node (lf 82209907429036952849072136) (lf 16107044931) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11437260579116744491030) (lf 66526426882133) (lf 3162395)) (node (lf 14698373275) (lf 516151) (lf 123709890978005) (lf 3408207)) (node (lf 88859811120682653817520134) (lf 58829174317131) (lf 66528037642343) (lf 3473779)) (node (lf 25841409253391) (lf 132505178595533) (lf 203417436569682) (lf 113260167282716)))) (node (node (node (node (lf 4764917767) (lf 16107044899) (lf 4764917767) (lf 4764917767)) (lf 3288670225) (lf 6107586579) (lf 1693419988130267224)) (node (node (lf 116560313385109) (lf 14630559834) (lf 116560313385109) (lf 116560313385109)) (lf 8120639513) (lf 136904298930391) (lf 3326251)) (node (lf 10335993998) (lf 11953940565911115726914) (lf 53332555735073) (lf 3440987)) (node (lf 12416589993) (lf 7315628109) (lf 58830516477995) (lf 3383707))) (node (node (node (lf 1400987) (lf 12214362166) (lf 1400987) (lf 1400987)) (lf 32439284424723) (lf 14564368595) (lf 1711431637323710524)) (node (node (lf 1253401) (lf 16107044965) (lf 1253401) (lf 1253401)) (lf 33539064422427) (lf 12765570287955625000986) (lf 3359035)) (node (lf 15100813457) (lf 98530627489893313900199942) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 12550774955) (lf 12322848423588720623686) (lf 7315742765) (lf 123154966773776))) (node (node (node (lf 11745239183) (lf 12483076154) (lf 11745239183) (lf 11745239183)) (lf 12685058227) (lf 12617996333166656798742) (lf 3449251)) (node (lf 50031738707987) (lf 4094124077) (lf 53332555816989) (lf 3227973)) (node (lf 1876141) (lf 7047159881) (lf 1612345848116297766) (lf 3309933)) (node (lf 7315234829) (lf 62127843434569) (lf 1657386792527724592) (lf 123155503644696))) (node (node (node (lf 7674638247921714299016) (lf 123159127523406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 100617327796375) (lf 66526426882121) (lf 3375389)) (node (lf 121506840682637) (lf 4228309039) (lf 121510733389981) (lf 3539279)) (node (lf 127005875364007) (lf 12175328519691929477186) (lf 66527500754985) (lf 3375481)) (node (lf 11142112669538808283150) (lf 114912858284177) (lf 2007157) (lf 10469810204)))) (node (node (node (node (lf 40133852274697) (lf 11677491246) (lf 40133852274697) (lf 40133852274697)) (lf 97318524526737) (lf 14363033811) (lf 16712016089)) (node (node (lf 47830433718291) (lf 131956025983066) (lf 47830433718291) (lf 47830433718291)) (lf 136901614297269) (lf 136903762043033) (lf 3457327)) (node (lf 53328528777241) (lf 1745101) (lf 12986944728738600452128) (lf 3244381)) (node (lf 15637749897) (lf 15906480331) (lf 1630361895557480490) (lf 3506559))) (node (node (node (lf 11611021453) (lf 123157516910646) (lf 11611021453) (lf 11611021453)) (lf 102816619602099) (lf 14832836821) (lf 2040033)) (node (node (lf 84626873552489231146975240) (lf 128658296356966) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11584834534455803985946) (lf 121510733439131) (lf 3506491)) (node (lf 123705863905425) (lf 127007486189767) (lf 827491) (lf 3424615)) (node (lf 15772016811) (lf 114912858300615) (lf 110016382146554406048989228) (lf 128652524994576))) (node (node (node (lf 113811198713999) (lf 131953878499386) (lf 113811198713999) (lf 113811198713999)) (lf 12685058197) (lf 119311441649815) (lf 3293449)) (node (lf 12550643867) (lf 4094124061) (lf 6510321749) (lf 3162439)) (node (lf 30239724216359) (lf 15638012103) (lf 128108608413863) (lf 3441009)) (node (lf 12685025453) (lf 62128917192781) (lf 16175145169) (lf 128653061865496))) (node (node (node (lf 1812127763) (lf 128656685744206) (lf 1812127763) (lf 1812127763)) (lf 101167352037526) (lf 53332287332377) (lf 3195173)) (node (lf 8117414157133615939732) (lf 4094042145) (lf 1008927826794610844) (lf 3195219)) (node (lf 1384489) (lf 129207314784459) (lf 108807751456828358694338600) (lf 3473785)) (node (lf 96768768688270) (lf 123709085556881) (lf 958549) (lf 131951865233436)))) (node (node (node (node (lf 109962438312073) (lf 123156980039726) (lf 109962438312073) (lf 109962438312073)) (lf 132503030849681) (lf 5973385299) (lf 7852630109)) (node (node (lf 47832446984211) (lf 126458870415456) (lf 47832446984211) (lf 47832446984211)) (lf 136901614280857) (lf 1794139) (lf 3391797)) (node (lf 53328528744465) (lf 1630279) (lf 123709890896033) (lf 3375457)) (node (lf 58827831877675) (lf 15906611405) (lf 1062978719843958954) (lf 9663963152))) (node (node (node (lf 918828892453732493) (lf 128655075131446) (lf 918828892453732493) (lf 918828892453732493)) (lf 3825639475) (lf 48934106587207) (lf 3187075)) (node (node (lf 101715094462601) (lf 136355146301546) (lf 101715094462601) (lf 101715094462601)) (lf 846779546229620890) (lf 120960977617050) (lf 3408193)) (node (lf 417827) (lf 126457663258823) (lf 1876195) (lf 3309929)) (node (lf 3288703019) (lf 114363102478478) (lf 1080994217999302828) (lf 10200834072))) (node (node (node (lf 13892968591) (lf 14630469699) (lf 13892968591) (lf 13892968591)) (lf 31339772796951) (lf 118761685827734) (lf 3277077)) (node (lf 120409073885339) (lf 103916399665309) (lf 6510321693) (lf 3162443)) (node (lf 56628540203047) (lf 15638143177) (lf 1044962122311188646) (lf 3539313)) (node (lf 15906218125) (lf 62127843385361) (lf 1085497268139327664) (lf 95667980976156))) (node (node (node (lf 5570256915) (lf 123159664394326) (lf 5570256915) (lf 5570256915)) (lf 3825655849) (lf 66526963769369) (lf 3326245)) (node (lf 10805797007) (lf 1441185969645944864) (lf 6376087639) (lf 3408215)) (node (lf 3825606697) (lf 15772278987) (lf 136904835915945) (lf 3375485)) (node (lf 3288719405) (lf 8855446076609772716176) (lf 66528305913909) (lf 12482723875))))) (node (node (node (node (node (lf 2617368583) (lf 1876003) (lf 2617368583) (lf 2617368583)) (lf 62125695688721) (lf 6107619411) (lf 66528306077753)) (node (node (lf 46731190542357) (lf 131955757547606) (lf 46731190542357) (lf 46731190542357)) (lf 8120639541) (lf 136903762043093) (lf 3162411)) (node (lf 10738679958) (lf 680003) (lf 53332690051161) (lf 3342681)) (node (lf 12416524455) (lf 6241787981) (lf 59930565173323) (lf 3506557))) (node (node (node (lf 1269903) (lf 131953073193006) (lf 1269903) (lf 1269903)) (lf 3691421747) (lf 5973385237) (lf 208914994790460)) (node (node (lf 118209782161559) (lf 15436914790) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 52232909905995) (lf 3522871)) (node (lf 15100813469) (lf 47834057990151) (lf 1013430876934635680) (lf 3514795)) (node (lf 102816082665643) (lf 44535523106831) (lf 7584194667) (lf 113259361976336))) (node (node (node (lf 1215997189231337478) (lf 117660227125306) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 7852236853) (lf 12617996333166656897094) (lf 3326211)) (node (lf 1269787) (lf 102816283967642) (lf 53332555817045) (lf 3547567)) (node (lf 1482921) (lf 7047028807) (lf 57731273482311) (lf 3457387)) (node (lf 3288702989) (lf 62127843434573) (lf 62129454063665) (lf 113259898847256))) (node (node (node (lf 114910844690577) (lf 16643981379) (lf 114910844690577) (lf 114910844690577)) (lf 101717107957927) (lf 53332287348809) (lf 3244315)) (node (lf 1286173) (lf 516143) (lf 123709890977997) (lf 3440975)) (node (lf 100617059377319) (lf 58829979639883) (lf 62129454243913) (lf 3506547)) (node (lf 11142112670088899674150) (lf 114912858316945) (lf 203417436569650) (lf 117658213859356)))) (node (node (node (node (lf 4765048839) (lf 16643981347) (lf 4765048839) (lf 4765048839)) (lf 7583703081) (lf 102157552558725185994768402) (lf 1693419988130267192)) (node (node (lf 116560313417877) (lf 15369715802) (lf 116560313417877) (lf 116560313417877)) (lf 66524279021593) (lf 123709622509721) (lf 3359023)) (node (lf 1318945) (lf 1679561) (lf 53332287299617) (lf 3473755)) (node (lf 11879653513) (lf 7315496973) (lf 1630362445917470794) (lf 3408255))) (node (node (node (lf 1663131) (lf 113261912113206) (lf 1663131) (lf 1663131)) (lf 3959873587) (lf 14832804051) (lf 778303)) (node (node (lf 48929945346069) (lf 16108003440) (lf 48929945346069) (lf 48929945346069)) (lf 32439015923739) (lf 12765570287955624935450) (lf 3391803)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 15436906723) (lf 3342691)) (node (lf 129205167038635) (lf 12322848423588720623630) (lf 7584194637) (lf 9664503824))) (node (node (node (lf 13892722831) (lf 15369453626) (lf 13892722831) (lf 13892722831)) (lf 12148170901) (lf 12617996332616565440534) (lf 3482023)) (node (lf 1270046982634954770) (lf 4094124061) (lf 6241869909) (lf 3260741)) (node (lf 1876149) (lf 5973286921) (lf 1612345848116068390) (lf 3285391)) (node (lf 11879686315) (lf 62128917192783) (lf 1657386792259289136) (lf 10201374744))) (node (node (node (lf 7674638256168252850316) (lf 13825253454) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 828762948696850582) (lf 48934106505241) (lf 3490077)) (node (lf 121508719763613) (lf 4228358201) (lf 123709890928797) (lf 3244369)) (node (lf 100067236446375) (lf 120410416455883) (lf 66528037642313) (lf 3408249)) (node (lf 97318524510375) (lf 132506252353743) (lf 991349) (lf 15369207836)))) (node (node (node (node (lf 9740205152083657170950) (lf 113261375242286) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 132503030849709) (lf 14631469267) (lf 16712016057)) (node (node (lf 30238247673863) (lf 136354072559706) (lf 30238247673863) (lf 30238247673863)) (lf 101717107875993) (lf 123709622493337) (lf 3522863)) (node (lf 2214830097) (lf 1876173) (lf 12986944728738332016672) (lf 3162463)) (node (lf 1400875) (lf 14832771277) (lf 129207851638955) (lf 3539327))) (node (node (node (lf 11611119757) (lf 12214640694) (lf 11611119757) (lf 11611119757)) (lf 12215287987) (lf 14832803989) (lf 1974497)) (node (node (lf 84628054252200188107210772) (lf 131956831289446) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11584834533905444192282) (lf 120410684874907) (lf 3522875)) (node (lf 1008894837687255184) (lf 127008023060679) (lf 860261) (lf 3457383)) (node (lf 15772115115) (lf 114912858267791) (lf 132507057873101) (lf 131951059927056))) (node (node (node (lf 1433743) (lf 136351925076026) (lf 1433743) (lf 1433743)) (lf 16443220149) (lf 118211661586583) (lf 3211535)) (node (lf 14698127515) (lf 499765) (lf 53332555767837) (lf 3211591)) (node (lf 56628003282983) (lf 13490512009) (lf 127008828350631) (lf 3457393)) (node (lf 11879686285) (lf 62127843418129) (lf 16175145137) (lf 131951596797976))) (node (node (node (lf 3422740499) (lf 131955220676686) (lf 3422740499) (lf 3422740499)) (lf 100617260679318) (lf 66526426865689) (lf 3227941)) (node (lf 8117414157133615939724) (lf 3825606689) (lf 6510338139) (lf 3277139)) (node (lf 3288670247) (lf 14698520779) (lf 108807751488355205353373736) (lf 3539321)) (node (lf 96768768655502) (lf 123709085524113) (lf 958517) (lf 136349911810076)))) (node (node (node (node (lf 1171597) (lf 11677769774) (lf 1171597) (lf 1171597)) (lf 1080961229026328744) (lf 6241820755) (lf 7852630077)) (node (node (lf 47832446984199) (lf 128657893703776) (lf 47832446984199) (lf 47832446984199)) (lf 136901614182553) (lf 52233044189267) (lf 3359031)) (node (lf 6509830169) (lf 47834058006599) (lf 15101304993) (lf 3408225)) (node (lf 58827831894059) (lf 1695823) (lf 129758144315562) (lf 95667175669776))) (node (node (node (lf 1171471) (lf 131953610063926) (lf 1171471) (lf 1171471)) (lf 4094074931) (lf 48934106587159) (lf 3195139)) (node (node (lf 119309428072601) (lf 136355548954736) (lf 119309428072601) (lf 119309428072601)) (lf 103366643826858) (lf 120960977551514) (lf 3440961)) (node (lf 811043) (lf 126458200129735) (lf 1908965) (lf 3342697)) (node (lf 4094009387) (lf 114363102445710) (lf 1974385) (lf 95667712540696))) (node (node (node (lf 1187857) (lf 15033172035) (lf 1187857) (lf 1187857)) (lf 11437260579666835947558) (lf 118211594469526) (lf 3277079)) (node (lf 1532059) (lf 103916399599773) (lf 6241820701) (lf 3244363)) (node (lf 56628540137479) (lf 15638012041) (lf 127558852591782) (lf 3359091)) (node (lf 1433647) (lf 62128917192721) (lf 7852548179) (lf 100066027552796))) (node (node (node (lf 5570453523) (lf 14362124374) (lf 5570453523) (lf 5570453523)) (lf 3825655833) (lf 66526426767385) (lf 3162407)) (node (lf 10805764239) (lf 1441185969377509408) (lf 6376087631) (lf 3424599)) (node (lf 7046832169) (lf 15772377291) (lf 8855486620552901755048) (lf 3391869)) (node (lf 3288719401) (lf 1728595) (lf 7852433461) (lf 13825064995))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230610882050f3d 0x230e1e784fb0759 0x231609c813f0a99 0xef2463c3590635) (w 0x173a464c3c106a2 0x1e3439848cb9182 0x22742b288a2919b 0x234623e87d2919f)) (q (w 0x1f5a469c78d0d75 0x235645f88a108fa 0x15446bc3e70779 0x1b1632886c491b3) (w 0x234444e48db85fe 0x31c16048d19172 0x237e3b9877091bb 0x1dcc3aa48e18d7e))) (q (q (w 0x84417f48e38ee2 0x124e249831a91cb 0x2042473c78d0d1d 0x1c82474c2e705ca) (w 0x23b63b888eb8ee6 0x1832477c6110a2e 0x1e2c31848f18aca 0x1e343b648f38ca6)) (q (w 0x19343b8861091eb 0x23e63c6871c91ef 0x1c7447dc78d0f15 0x23fe28b88fd8c62) (w 0x23c42a588cd0ed9 0x1e3435649018aca 0x184447082fe9207 0x241e3278736920b)))) (q (q (q (w 0x23ec3b649098aa2 0x183a485c63111f7 0x234c347490d8eda 0x23d647a869e8d1f) (w 0x9ca487c3790971 0x62c2c1491184f2 0xefc1c888c69227 0x245e3c68750922b)) (q (w 0xfb418d49198f16 0x1c9c32d43e787ce 0x196e0d981f887db 0xb0a48dc15d03cd) (w 0x81417f491d832e 0x225426687f4923f 0x248e3ca86309243 0x111a492c2cf0fe9))) (q (q (w 0xb944154927863a 0x13e443d492985c6 0x13f4445492b89ee 0xf02495c92b10fa) (w 0x9c25f4915922a 0x9c2496c37b0782 0x1594465492f8326 0x24c60cf81e89197)) (q (w 0xb9c499c2e31025 0x182e30585ce926b 0x1c743a882ff0a2e 0xce444849378d76) (w 0xfc41df493990f6 0x24f6096810a9277 0x43234dc7790d35 0xa0412f493f8152))))) (q (q (q (q (w 0xd542aa85809283 0x250e16882f88b03 0x25162fd82d30c4d 0x80610085710b95) (w 0x172a398c9170e61 0x169c2b2861311c6 0xcf41f2831a928f 0xb2446e494986a2)) (q (w 0x252e48186ba91bb 0x1fa43f283790fe5 0x193c34a81ea929b 0x25463b586cc929f) (w 0x138e271830d0e2a 0x1c7a38ac16d0ab5 0x41a4a9c77f0f02 0x2940854955814a))) (q (q (w 0x25664aa881892af 0x41c05180a51061 0x257602e810892b7 0x1df24afc0571021) (w 0xb8c17e49618ca6 0x2596393872492c7 0x25a628a89678d86 0x1baa374c7590dd1)) (q (w 0x193435146eb8e4e 0x1dfc3c086bc8d47 0x1c224b6c2fd12d7 0x25c638e896f8f1a) (w 0x21224b9c7810d5d 0x1df24bac0d901b6 0x25a417e497792de 0x19743a7867892f3)))) (q (q (q (w 0x1b4a044c0890286 0x197633e830d0c92 0xee233cc3e90635 0x139c33c497b8672) (w 0x1e463c886308cf3 0x21aa244c4890925 0x21ea249c81b00ba 0x21aa4bec4ff0a02)) (q (w 0x193c34a497f80b2 0x253e4a786c09303 0x21a24c1c05910d9 0x26164c184f900b2) (w 0x261e27d850110f9 0xdec0194985930a 0x13e440e498990da 0xf8c18d498b9032))) (q (q (w 0x20c427e8832931b 0x1404070887a931f 0x1e3434f499189fe 0x265647086109327) (w 0x98c4cbc9930d75 0x266e3b986fe9333 0x1db437dc78d0df5 0x1a543ac8792933b)) (q (w 0x267e0f586958c62 0x1b9a34bc6510d2d 0xa0444449a19336 0x5b413b49a39062) (w 0x269e1178264934b 0x20d441884691081 0x26ae37d871c9353 0xaca4d6c7810efd)))))) (q (q (q (q (q (w 0x26be35d86530d5a 0xa0445149b192c6 0xba44d349b3906a 0x1aa43bd8674934f) (w 0x16408449b58286 0x7d24dcc0df136f 0x22040a849bb80ba 0x26fe364830c937b)) (q (w 0x19260a186490cf9 0x19f618682430da6 0x17a24e0c05b03f1 0x12fa4e1c64b0ec2) (w 0x15c08449c586f6 0x130c22b83c0938f 0xb0401682be9393 0x273647e85149397))) (q (q (w 0x4324b3c96705f9 0x13e442349cf81c6 0x6c440e49d19096 0x16402b881693a7) (w 0x275e02b810c93ab 0x1b8c1d849d981be 0x4324edc71d0ca6 0x8bc15949dd80ba)) (q (w 0x278611182c093bf 0x14524f1c94f05f9 0x1e3437149e589f2 0x1c2a4f4c71d13cf) (w 0x27b637e89eb8f02 0xccc1df49ef895a 0x27ce20384ac93e3 0x11342a789070e01)))) (q (q (q (w 0xefc01583b893eb 0x27e61bd84b893ef 0xc44fdc16d03f1 0x16c1df83bd067e) (w 0x27fe203889093fb 0x18c417e88d30f15 0x1fc2500c2db11a7 0x7e2501c851059e)) (q (w 0xb6c3ee4a058362 0x28262b2854e940f 0xa42505c7310b9d 0x14ac44f49b5936a) (w 0x23e127808e941b 0x16c507c1b103e9 0x1e5639387949423 0x14c2509c64f0ead))) (q (q (w 0x20a250ac02f0b3e 0x222a50bc81908d2 0x167a50cc7eb09a6 0x16f250dc1d103b6) (w 0xff250ec5410732 0x184250fc311062a 0x1e343a04a218bde 0xbfa511c76d0e83)) (q (w 0x253c17f4a258406 0x130a4a7c62f0406 0x1dcc3b14a2787fe 0x28a6511860e8ec7) (w 0x41a3c6c78d0ebd 0x28b60528a2b8246 0x1dfc517c5ef0c51 0x19443b44a318c96))))) (q (q (q (q (w 0x5744a787aa9467 0x13dc435849300a6 0xb8251ac03f09f6 0x25ac17d4a3781de) (w 0xb6c51dc6291473 0x20cc0ae8890947b 0x253e0ae894e947f 0x1a82520c78d0ea1)) (q (w 0x25843af4a438f02 0x184a522c62912c3 0x19343c14a478eda 0xb02326c7710c52) (w 0x1dba3b8c24b04a6 0x183c3128a49935a 0x26be4d782fa9497 0x293643684ff1115))) (q (q (w 0x19cc527c7790c75 0x183a528c1430002 0x14c3d14a538ac6 0x1e043b04a55908a) (w 0x1844221826094af 0x194c325876d0d42 0x110e317875f0ec2 0x10ec13088f50c21)) (q (w 0x18bc22185e9088a 0x11160cf81ec8887 0x1d863b087810e65 0xbf247ac5eb0aa2) (w 0xb44347c1e90d1e 0x9ba52cc62f0406 0x252dc1530446 0xcfa31dc63d0c76)))) (q (q (q (w 0x25cc399463d86a2 0x29764d687528e67 0xac252fc5ef0bd1 0x1a4432586af045e) (w 0xf0431e83bc8c97 0x194c35689de8c7b 0x1a42356c9630d76 0x13d2348c6af0f02)) (q (w 0x8bc13046af885e 0x1aec329869f14c3 0x1f62531c2fb0d3f 0xad2532c27f0502) (w 0x29a617d8a679296 0x29ae42b819f1051 0x20ba536c2811021 0x21e2537c83509f6))) (q (q (w 0x21aa538c8a309f6 0x293652684f709f6 0xc6a539c15d04c5 0x8bc15b4a7587d6) (w 0x5740f64a778c5e 0x194632886b694f3 0x43235bc3790b31 0x5742a84a7b8122)) (q (w 0x14be29e852e94fb 0xacc53fc9030ef9 0x2a0e32786a49503 0x88c11782c71095) (w 0xb401785a2950b 0x2a065408628950f 0x168a544c5a50b35 0x2a360148a8b8056))))))) (q (q (q (q (q (q (w 0x110e11785ef0885 0x2a3e43684f910d1 0x2a464c3892b06f2 0x184a549c28105fd) (w 0x245c3714a958aca 0x193e32786c08dc7 0x26ba48bc19703f1 0x1d5a4d7c62f059e)) (q (w 0x8bc4d7464f8c9e 0x26be01f81e88eaf 0x2a3a54bc22f0bd5 0x18bc53c4a8f930e) (w 0xbec4cb826094f3 0x1bcc3bc86729533 0x1d643a34a9b8286 0x7440ea81f48e8f))) (q (q (w 0x2a760c281f48eb3 0x29da39bca830e6d 0x1d0a399c5510e66 0x14ac2a847438f02) (w 0x2a0e32882b094ef 0x29ba54fc52b1109 0x13ec4254aa180b2 0x13dc4bf4aa3908a)) (q (w 0x25fe526839f1306 0x2a9642484f71095 0x2a9e44e84f71121 0x2aa644e84fb10e5) (w 0x1bca555c28114e1 0x2ab636486f38ef2 0x1b72557c30d081e 0xda436486dd8ef2)))) (q (q (q (w 0x139433c4ab1861a 0x2ace2b186128cf3 0x1eda472c62f11c9 0x184a55ac8270406) (w 0x81455a4ab788e2 0x230455a4ab983be 0x2aee2d3862a956b 0x117c22d83530679)) (q (w 0x122c199845c957b 0x2b062d385cc957f 0x9ca39ac7730e69 0xf02561c171030e) (w 0x139c25f4ac58672 0x2b2601383bc958f 0x12e2565c4e70635 0xb40844acd89ce))) (q (q (w 0x1741de4acf83ea 0x1a9c51985ea95a3 0x42a519c2650a56 0xe4c25e4ad38a4a) (w 0x2b560a582208727 0x2b5e242848b0635 0xa92385ca430e15 0x1d7c2f24a43828a)) (q (w 0x1394565475f8ca6 0x2b6e28f810695b3 0x17bc56ec4710c21 0x2b861db810a95bf) (w 0x17a2571c51f0211 0x8bc16a8a45948a 0x130c0158ae295cb 0xed422c4ae781c2))))) (q (q (q (q (w 0x2b8c01783bc95d3 0x2bb6217841695d7 0x2bbe2e787310a9d 0x164a578c1b503f1) (w 0xfa44c64af38e8e 0xfc402983ba931b 0x2bde02e83c095eb 0x223a561cac304ed)) (q (w 0x18aa57cc87109fe 0x1b22329c6530efa 0x1b261868001149e 0x21c04080150022) (w 0x5608880b70172 0x21e112822d14a1 0x15940ae8a0b0a99 0x21e427f88969417))) (q (q (w 0x2bee0258108949f 0x2bf641984ff105d 0x2bfe3e384ff0f95 0x25f443584fd10d1) (w 0x220428088709603 0x2c1632e81429607 0x2c1e43a85011109 0x2c263d485010f4d)) (q (w 0x2c2e40b85011031 0x2c36443850110ed 0x2c3e42384fd1091 0x18bc34fc69f05fd) (w 0x220c27e88909623 0x206427e881a9627 0x1f2427e87ca962b 0x204413f87be962f)))) (q (q (q (w 0x9fc0ae87d29633 0x18bc13082651632 0x169c269862a9633 0x221c27e88949637) (w 0x12c0968108963b 0x21d427d889e963f 0x205c27d881c9643 0x259e4b385129647)) (q (w 0x1d6a592c3df0a2d 0xb3c4d8475b8e4e 0x9844cb82fe964f 0x7ec0fa8ab4932f) (w 0xe3c0e68b049653 0x18ac143828b0856 0xbec07480eb0c52 0x73635d866d0efa))) (q (q (w 0x14ba1c7c3930985 0x23ec30843938aae 0x19b62f7842b8c62 0x1e3a47dc8fd0a25) (w 0x18c425588fd93d6 0x2cb627b84cb1657 0xa3e009828f0171 0x8bc256870b04c1)) (q (w 0x1b22385c2e9080e 0xd442af4b2f86c6 0xbc25c4b3186b6 0xb6c17d4b33897a) (w 0x26564ca82fa966b 0x2cde2ca82af0bd5 0x194e25586530e11 0x72384c5a70b1d)))))) (q (q (q (q (q (w 0x26ac28b4b3986ae 0x25443774b3b889a 0x107428783e1061a 0x100436446ef8692) (w 0x125c18d44098812 0xbcc30849518932 0x95c15f4b3d8a26 0xce422f4b3f84a2)) (q (w 0x2d0e26584ae9683 0x2b2254eca9d03f1 0x1e3c3184ac9805e 0x12b44b88512968b) (w 0x191c35c86e0968f 0x42a5a4c00106d6 0x1d6c3924b4b8252 0x1d6e1b788d68e4b))) (q (q (w 0x50c2b4820f0b95 0xc34368871b0cf6 0x18ac212824705b2 0x235e3a8877d0c4a) (w 0x14c5a6c37b0779 0x159c1ec85c8969f 0x49406a810896a3 0x24d4503805316a7)) (q (w 0xbfc18088170f3e 0x17340c083cf07be 0x1d4435d820f0b96 0x18ac5a98a0696ab) (w 0x2d3c029881b0996 0x2d3c40d4b53926a 0x235c2898b4f89ee 0x1b442ba830d09aa)))) (q (q (q (w 0x19ec3bd871b0e76 0x90416c81430cea 0x1e7c5a982ff05fa 0xf541ef83d9102e) (w 0x172c2e683c3079e 0x180c40f87f9102a 0x1aec28285bf0c72 0x2d543be87510e3a)) (q (w 0x50c212865c96a7 0x1fe440a8b550a26 0xf641ea871d103e 0x1e7c5a7877d0c4a) (w 0xf0c1e7881707be 0x2d3e06b81088cbb 0x14c5038b55824a 0x13dc591862b1036))) (q (q (w 0xb5c3154b578a0a 0x23045ab85150cba 0x19763be871d16a6 0x40e02581290205) (w 0x2d4e28b89e90759 0x144a5abc2c90585 0x172237fc6ff11d6 0x133447d48eb879e)) (q (w 0x5ac2bd855a96b3 0x2d6e1e585168af7 0x1c0a5aec47d0a25 0x23ea3cac6310f2a) (w 0x132c47d4b5f89ba 0x1dfc3c0878e96c3 0x18943c7c6310eff 0x1b4e369830c96c7))))) (q (q (q (q (w 0x189a5b2c0c10f7d 0x29c3df4b678efa 0x2dae4b5862a96d3 0x41a5b6c2d11025) (w 0x23e42884b6f821e 0x1c9c381478b8f16 0x18c43bf862a8e07 0x2dc609580aa91f3)) (q (w 0xadc5b9c6510f2d 0x29fc31542b78c62 0x23c447185c896eb 0x2de6087810896ef) (w 0x1e5c353c6c70d4d 0x4225bdc63104c2 0x47c47d4b7d8056 0x18c43bf862696ff))) (q (q (w 0x2e0616a82b28eff 0x2e0e2e487250a21 0x11625c2c2bf1025 0x14c3cf4b87867a) (w 0x2e2e23084589713 0x17325c6c33f0771 0x242c4784b8f879e 0x25c64b885149723)) (q (w 0x2e1616482d11709 0x1efa48cc9190c61 0x23041468b93826a 0x2e5e2b2854a972b) (w 0x112a5ccc1350f3d 0x168a5cdc7211336 0x5ac2ad4b9d86c2 0xc325d0c57d173f)))) (q (q (q (w 0xcec2ac46cd8d9a 0x15825d2c5631747 0x1722489c5591226 0x4843cf4ba78ac6) (w 0x2b361ba8acc9753 0xc325d5c18b0afd 0xa343df46d18da2 0xa3408982fa975b)) (q (w 0x2ec605680a0975f 0x152c2a8817b0aed 0x2e260908b889767 0x1f723c5c78b0c61) (w 0x43c08c895901a6 0x27a428a4bb58872 0x2ab41864bb7875e 0x276e4ed8516955b))) (q (q (w 0x130a388c7270e21 0x2dcc3184bb981ca 0x208c5c8882696e7 0x2c2c2428b869777) (w 0xc42cc4b879646 0x13443124bbd8b36 0x2dcc1594bbf8b5e 0x2f0e05488e89783)) (q (w 0x2f164118b97104d 0x2da6536828d16d1 0x149a5e3cb890779 0x2e661e183d31732) (w 0x12b25e4c0e31269 0xeb247ec63111fa 0xc944614bcb864a 0x2f3e19c8458979b)))))))) (q (q (q (q (q (q (q (w 0xec25e8c28d1329 0x9fc17f4bd3863a 0xf0c1f888ca97ab 0x2f660c4801c97af) (w 0x1602300c5430c01 0x14fc2bf45818a7e 0x160e29f85828aff 0x16ea2dec5410b79)) (q (w 0x4ec0d145bb8a82 0x15ce29b85728347 0xdb2198c3030661 0xc141b5436d860a) (w 0xda6182836886d7 0x15d20d2c13b0349 0x14dc2bb45758a6e 0x8ce09e82328aef))) (q (q (w 0x16d20b0c13902c1 0xc1c20745b58a72 0x68609d81a0881f 0x58a0b2c13902c9) (w 0xc0c19741638272 0xcb6181832c865f 0x2bc2296c13f0a59 0x13dc5a14af180ae)) (q (w 0x250e17189429687 0x2baa4a0c2e51281 0xc1c3774aeb80b2 0x2d261828b488ddf) (w 0x2cba59dc4f91675 0x13ec5a94b2f860a 0x2f6e27b8b6096a7 0x2d1a204c3070811)))) (q (q (q (w 0x19140004b4789ee 0x191e32380008c8b 0x231fc63f0001 0x190c00046418c82) (w 0x190e33981428003 0x50a339c6750285 0x19ec0a146758cee 0x60e34281828287)) (q (w 0xc32124c69d0491 0x1b3c18646778d96 0x19ee38c8502861b 0x18c2281c7170a05) (w 0x1e4c31846858f2e 0x9263c082488c63 0x60a330c7730cc1 0x1c9c33141838ee6))) (q (q (w 0x19be393866e8cc7 0x1caa338c6c70ce1 0x1de436a469d8ef2 0x19963bc86648d8f) (w 0x1a1a33fc7790cfd 0x1de428146878ef2 0x1b2e3bd86f48a07 0x19ca31fc77b0c7d)) (q (w 0x1dec33b46738ef6 0x19063b586408cef 0x1b3233ac76b0ce9 0x1d3c00046cd8ed6) (w 0xc363a7830c8003 0x1b6232ac71b0ca9 0x1c6c37846cf8e36 0x191638d86448dab))))) (q (q (q (q (w 0x19aa368c71b0da1 0x1ae4341466b8d72 0x1a3635c868c8d07 0x191a355c6b90d55) (w 0xc2429646478d72 0x14f4298452d8a6a 0x16060c585808a63 0x1c2a35cc02d1429)) (q (w 0x119436846d989fa 0x1bd622386f188da 0x1c2e1e183f51195 0x1efa38bc31d0771) (w 0xd9c5e547198256 0x1c9e4f586e48e37 0x183a395c0cb1701 0x1db42e5862705e2))) (q (q (w 0x2d144798a13135a 0xb3c17d474f8c62 0x1dce1468b348ed7 0xbfa3bcc3491609) (w 0x15b4582477b851a 0x23cc35d47818ad6 0x18a446e84ac8f27 0x23cc5a2877d13d6)) (q (w 0x237648c85cc8f2f 0x2e3250ac64f0b99 0x35407a4b8186de 0x2f2e4d083b2971b) (w 0x205a5eec9ed0961 0x1d1c3184bdf979e 0x2f8641288270e12 0xfc45f1c8c10b99)))) (q (q (q (w 0xb643244be58786 0x230450382fc97cf 0xeb418e891297d3 0x248c5f086eb0a52) (w 0xc7c3644beb9042 0x15bc5824bed864e 0x1e4c17f4bef8ae2 0x1efc460828d17e3)) (q (w 0x2e925f9c1310266 0x9540464ba58a52 0x189a079c0f301ee 0x2384309425594ba) (w 0x2440824bf585fe 0x2fe60ce8b0497ef 0x209441385a711f1 0x2446111891091f3))) (q (q (w 0x23725fdc7430b1d 0x37440948dd8b4e 0x2cd417d87dd05a2 0x2ffe06b87dc97fb) (w 0x30061468bfd0226 0x300e06383ff0979 0xec2602c9ad0c51 0x2cba194c0410652)) (q (w 0x12b4257840d881a 0x1c9c2554c0789fe 0x302618e83ac8e4f 0x1efc605c0a30181) (w 0x23a43078279051a 0x1df43c188f311be 0x131428f8a070c52 0x17bc2778437086a)))))) (q (q (q (q (q (w 0x209c2b288210636 0x2bac5c34c0d9046 0x208418d842f181a 0x303636282fa970f) (w 0x2e1a4bbc9770959 0x2e1e414851b0c6e 0x113a607cbc311e5 0x3046083831d0122)) (q (w 0x179406385291226 0x304e4108407095a 0x304c40c8c0f08b5 0x1df437d896f0f1a) (w 0x131428f8a070c52 0x10bc21a88290bde 0xc6c272881b09de 0x2f7a607cb871042))) (q (q (w 0x2f7e40d8b1509fe 0x14a460ac5a51779 0x1d8c3be85e50c4a 0x305e256870d12de) (w 0x2e1c5ef8637181d 0xc6c272842f086a 0x2fec3724b879042 0x14ac2d3871b06ce)) (q (w 0x206c40b8bbd104a 0x169c1b3865297f7 0x2e1e31a8b868ca7 0xb5406589770c51) (w 0x25bc3c68c1292ef 0x2d12607c77d0df6 0x1ba41d94c13980a 0x1e2436283009833)))) (q (q (q (w 0x1cac2f184ac9837 0x1b8c1d64c1d8c52 0x178c3144c1f8b92 0x308e11185e89843) (w 0x1e5e5a2879714ae 0x16f40e98b9d183d 0x15941928bbd0b4a 0x205c41388230a5e)) (q (w 0x1cb418e86f4973b 0x1794294852d1226 0x2d144918a570e06 0x303c31446f58a8a) (w 0x20a42f784d305b6 0x24d406a8b1e981f 0x1bd43be8bbe983f 0x303c3ee8c1f11e6))) (q (q (w 0x207c41083fb173a 0x101c2c28827102a 0x2e761e188290bde 0x208c3c28a131195) (w 0x134c16d8c0f0c52 0x2efe41485ef104e 0x24d4612c0d5136d 0x1efc04580f4984f)) (q (w 0xbfc17e828d0592 0x14a42d2859881eb 0x12ac2f2862506c2 0x1af44b7878d135a) (w 0x3544094c298d76 0x3d617e80f505a2 0x250c13c8c0b14d9 0x1efc0458c251026))))) (q (q (q (q (w 0xfc43cf80f50236 0x309c3c98c270a4e 0xfc44608bbf0fba 0xc6c29383c3173a) (w 0x20a44138b871042 0xc0414687188117 0x134c0968c291182 0x43c09387dd140e)) (q (w 0x20a420385ef0116 0x25b4314408b904e 0x3d62f784d305b6 0x41c1ff80c7182d) (w 0x1df44798bc308b6 0x1c6626982db0c52 0xffc2518c0908b1 0x74c5c28626973b))) (q (q (w 0x14a45de85a50b7a 0x2e162f485e50446 0xb642d78bef0c1d 0x18a43128b6905ae) (w 0x2e141ff8b9d08b6 0x1db43be8a570dd6 0x307c4798b451246 0x205c1fd87190fba)) (q (w 0x106c3fc8815103e 0x17bc41388210636 0x1c665c385270786 0x2b865e18ae108b9) (w 0x16f2604c11701e9 0x16642d18c0b83a6 0x2f3c1da852f182f 0xa345b24c2588b2)))) (q (q (q (w 0x204a5b2c27916d2 0xbe44a182c9171a 0x30942198b650f26 0x23045708c090fba) (w 0x149c38c83f10f3e 0x209c5c388210636 0x1c66414808b1032 0xffc2698c290601)) (q (w 0x1f7450388c1051a 0x49c09687bf08b6 0x43c2f7812b1786 0x1b143b987be96cb) (w 0x18a44608789026a 0x17bc26982db01ea 0x2fcc3ee40f5821e 0x1c640878b6501ea))) (q (q (w 0x209c414808b1032 0x1c6648988228117 0x307c4118c0f0fb9 0x209c24e83fb17f6) (w 0x2efc3ee47738786 0xf0c3b983f1184e 0x2d965d188228ee7 0x1d442b1856517ca)) (q (w 0x20643b988f30e9e 0x1dce41485ef104e 0x2b84085804b07f5 0xd9c5f54ae19786) (w 0x2f944118817171b 0x23cc3a787510aca 0x149c1e1877315c2 0x17bc2dd8531170e))))))) (q (q (q (q (q (q (w 0x209441385a71052 0x25ac31645bb8116 0x281c460830109a6 0x49c096828d0fba) (w 0x16ec087812b0f7e 0x22c41285ef0b4e 0x19b2045c8271052 0x61c0b845bb851a)) (q (w 0x204413982771226 0x26c18e82230a52 0x111c2f485e50122 0x1db437d878d0896) (w 0x20a414685ef0c22 0x101c24b87bf08c2 0xc6c04584851032 0x1934308408b9042))) (q (q (w 0x17bc26982db0c5b 0x1dce18f8b2e8c9b 0x1b4439e4ae1864e 0x15cc323873e977f) (w 0x17945d2860c97cb 0x16d4368874c974b 0x1cec2b94beb8396 0x18dc0454bf38ce6)) (q (w 0x2df65be84be8117 0x11c447b4bfb9792 0x104418088190d7e 0x49c2f784bd140e) (w 0x43c4608bc9051a 0x2fec096812b0f7e 0x209c5c388210636 0x23c4511870891ef)))) (q (q (q (w 0x20a2511c5ef0a56 0x23de045881b11ee 0x23da5e4c0e3097d 0x1e4c60048f78c6e) (w 0x3006051827297f7 0x1aec5fe827914da 0x16644124a6d91e6 0x281c31385a50b4e)) (q (w 0x1c6225bc4b701b6 0x1c66410831d064a 0xeb41b084b7097d 0xffc2f285290e32) (w 0x1df43b186eb1666 0x205c47987911246 0xf0c41485ef104e 0x244c2958822896f))) (q (q (w 0xed4412853117c2 0x12e448783610e33 0x8e41384bfd9042 0xd841bc8718981f) (w 0x38425f47199042 0x23dc25b8719183f 0x22c40d8b870a4e 0x1c662088b32896f)) (q (w 0x1f7459a8b951401 0x20a447986bb024e 0x1dfa5cac10f104e 0x12da3bfc8250b4e) (w 0xc6c38c8819172a 0x22c40d8b871042 0x12f225bc63711ee 0x10b424b87bf17f6))))) (q (q (q (q (w 0x22c40d88f7096e 0x20a45c388210636 0xef41be88248117 0x284c5e28bd70a56) (w 0x183c3b68775119a 0xc745b485ef00b2 0x208c2b2845908b6 0x18dc4138b1517be)) (q (w 0x125e40d84ff102e 0xf0225bc12b12ad 0x4240858457005e 0x3d43ee477580b2) (w 0x209c24b8775024e 0x2c5427f88170c6e 0x42207ac62f1036 0x1dd602c849781c2))) (q (q (w 0x1643ba85251699 0x3d607a87191616 0x10b458a89f91615 0xc6c04580f5090a) (w 0x22e4148b871042 0x42a07ac4d312ed 0x16bc58247758122 0x14c448948f78b62)) (q (w 0x27e611185e692ef 0x1722585c2db17a1 0x169c2e44b699232 0x2e562038818970f) (w 0xeb41ff83610971 0x248c4cd86eb089e 0xde460b4bc58f22 0x2f7e16888d297af)))) (q (q (q (w 0x305e26980cb1839 0xbfc60ec64f0b9d 0xb6c4b68b1a984b 0x307417e496d8c5e) (w 0x307631a808a9637 0x4c4460877b0f7d 0x2e923bdc133021e 0x2eec3c8876311be)) (q (w 0x309e4108150974b 0x2caa614c11912cd 0xe842884b2b86ce 0x27ac4b284470956) (w 0x1e445a289231336 0x2600483309857 0x15ca198c3cf0f15 0x10ac3068c2d8302))) (q (q (w 0x30ae2038c2a985f 0xffc618c0a508b5 0x22595cb2b1867 0x19dc1d783ad0dae) (w 0xbea61ac4790a12 0x26b43124c37823e 0x30ee2f78b629873 0x15c42e7817d0c1d)) (q (w 0x30fe2d38624987b 0x11f4620cbb50f7d 0x20a41988515142e 0x9c0834331879e) (w 0x244622c10b1887 0x2ed440c84070896 0x311e28b811f0f7e 0xa1c2f4823f05f5)))))) (q (q (q (q (q (w 0x82c10781430be6 0x142c5ce86d1126e 0x311c2308a1708f2 0xf3c19884c9098e) (w 0x259438186eb11e6 0x1d8c34286c51246 0x20543fc88290f22 0x230449b4331903e)) (q (w 0x11f43ee87bf025e 0x43c28a8517099a 0x23cc49189650662 0x1162198c829079e) (w 0x72c2da4b9d882e 0x1e7a623c6250c52 0x43c28a83d10252 0x16d63a585b49893))) (q (q (w 0x189431483c517d5 0x207c5da85ef0a2a 0x285c5a289ad102a 0x11f43df847308f2) (w 0x11f43df8b2b1052 0x25941988461142e 0x18a2198c8291246 0xcc43a5c5ef167a)) (q (w 0x2d144b288df135a 0xcc641489230f22 0xcc2595c11f1881 0x29422e43318996) (w 0x2ed616c8142967b 0x261d780090759 0x2ed25f5c0a708b9 0x6042b582410da2)))) (q (q (q (w 0x17bc336860d0c4e 0x205440f85a509b2 0x2d144d688df0ff2 0x1e444cd8447083e) (w 0xe141d64c41864a 0x143234c4b870e 0x2ed417e4c4d8762 0x14342ee81fb050e)) (q (w 0x1b443698c4d0786 0x18340c085630ad6 0x310462585ef0cda 0x111c226841f00f2) (w 0x1b144cd88df0dd6 0xc9434287911246 0x20a43fc8815103e 0x4125daca171032))) (q (q (w 0x237c6174c4181ae 0xfc6204c2f8f22 0x30ba620c091021e 0xec2617c6770e76) (w 0xc7c28b844d1882 0x17bc3ee8c2f0796 0x205440f84dd09b2 0x2064198881b1052)) (q (w 0x266c5da85bf142e 0x248c4b286eb0f22 0x30b43084bb589aa 0x19dc39d8c2d8c1a) (w 0x312e01584be9883 0x16c42e681c50c4d 0x14b42f3823d0286 0x18342b786d10e5a))))) (q (q (q (q (w 0x1d8c2f7866d187a 0x2d144d6879111be 0x1832626c6311426 0x3132627c5c90c3a) (w 0x1fe440a881f0b0a 0x173417b866c98a3 0x31444128c538b4e 0x159441386311426)) (q (w 0x237c26c84d5189e 0x145c3188a130f22 0x209c1e7892312ca 0x31461bf84b8989f) (w 0x20a450b8bb5189d 0x179403f840e976b 0x31563c68c4f8bce 0x315e2db83750b31))) (q (q (w 0x12fa62ccb2b0a2d 0xf2c62c4c5b81b6 0x205440f85ef185e 0x15142df892312ca) (w 0x135426c8bb51052 0x189c0e482fc98b3 0x1434143814305b2 0xeb262ec7f9103e)) (q (w 0x151c295836d86da 0x1b7c3798c5d189e 0x15ac36686d1137e 0x19b42f7860d0ada) (w 0x1a143628815103e 0x26b43c888df0ec6 0x136449186eb168a 0xf3c61786cd89aa)))) (q (q (q (w 0x136440a881f0796 0x208a36fc5ef09aa 0x10e44148c590d9a 0x3132366c331176a) (w 0x1b3441388f118a6 0x13542f786df0a2e 0x1fe440a881f09b2 0x2ed421c83311052)) (q (w 0x248c4b2879111be 0x316a366c6311426 0x205440f8c3506c2 0x1b7e26284730872) (w 0x2094617c37f18b5 0x206c26286df0a56 0x313c26e87dd09b2 0x1e4449187630dd6))) (q (q (w 0x13642f789bf0de6 0x11e421c8815103e 0xc7422e46df88e6 0xe341c2858e986b) (w 0xcc436f8bb498a7 0x1d2a366c8290d9a 0x248c46f89ad12ca 0x1b344148791168a)) (q (w 0x1d2e324873e8dbf 0x18a44a9c9530a25 0xb541178a80976b 0x36c07287dd1026) (w 0xdfc40884c3018e 0x1efc230845b014e 0x313a540c5ef08fa 0x1bcc2968c4712c2))))))))) (q (q (q (q (q (q (q (q (w 0x1b444df872d0e9a 0xc6c19b8b3c8e9b 0x2a04208874d0702 0x205440f88210b0a) (w 0x11cc234847908c2 0x16fc23e87bf1036 0x30c23a6c5450bde 0x2a0623e87bf08c2)) (q (w 0x88c53682c116d9 0x1efc54083ff0bd2 0x1e443b185ef08fa 0x161c004850f0592) (w 0x26fc36b86f3189e 0x189431485ab0cee 0x248c3b189ad0dd6 0x1d344128791168a))) (q (q (w 0x206c40a881f0a8a 0x17bc239846908f2 0x16941bf85988a1f 0x313a3a6c5ef0c4a) (w 0x209429585ab155a 0x1d8c4d686250e9a 0x208c2978791168a 0x205440f85ef0a1e)) (q (w 0x11cc23484791036 0x1b7c1988a170d9a 0x2cac50b43319052 0x248c4b285150dbe) (w 0xcc441383cf0d9a 0x143e2f78c3e8663 0x30a366c37f097d 0xd542ad46df811e)))) (q (q (q (w 0x5140b7474d8ac2 0x2a06559855e94db 0x30a2556cb9b0a25 0x93411b4ab3859e) (w 0xb1c5cdc2c316db 0x30fe01882c29853 0xb0a623c6bb05fd 0x31760db8c5981b2)) (q (w 0x317e18a84151599 0x13a43ee82d51825 0x207441485ef098a 0x18dc40e4c618662) (w 0x10546284c638662 0x317c045831118c2 0x149a628c331103a 0x1bd423088230e16))) (q (q (w 0x49c3188a13174a 0x30741c08c63104e 0xe7c40a881f1042 0x20a42f78331103a) (w 0x206440d84070b0a 0x1d8c4d68b848deb 0xc3c31b8791168a 0x206c20385ef0dea)) (q (w 0x20a4198881d1032 0x17bc07a86f58fba 0x20a440c881b080e 0x12b41558628974b) (w 0x1d8c4f589ad0bd2 0x1314155c791168a 0x314440d8407174a 0x2e9641485ef1032))))) (q (q (q (q (w 0x169c628c2d10c4d 0x20a42f78c63104e 0x2e944128b45135a 0xa2c4a14ba59026) (w 0x170c3074c61841e 0x319e192844698cb 0x1d3c2b1856516c9 0x17bc41285310b4e)) (q (w 0x131426986f496cb 0x317c40d84070f2e 0x20641cf8c1d16ca 0x17bc6318827174a) (w 0x1bd6198881d1052 0x12645b2cbad0cd9 0x10f41d6449988c2 0x100c25c8c4d06c2))) (q (q (w 0x16bc29485e507fe 0x208c2e685590b4e 0xd6c1a888cb1182 0x205440f83c307ee) (w 0x2064198881d0ff2 0x248c37587910ec6 0x20a42f786311426 0x1f744608a00887b)) (q (w 0x2eb60878131026a 0x149a2ddc4710b75 0x1efc5d68499087a 0x207441488190b76) (w 0x281c314443d8662 0x26b421e84c509d2 0x17bc6318827168a 0x1bd4198881d1052)))) (q (q (q (w 0x169c1fb8be2887b 0x13144128b990a4e 0x206c2038797170a 0x16ec3df8bad087a) (w 0x17bc37a830f0932 0x2064198881d1052 0x26b43c88763174a 0x209c3188a13168a)) (q (w 0x281c5d7443d98c6 0x45c5f444998fba 0x2e4a2ddc79f0fba 0xbe224cc5bb0932) (w 0x17e447b828b041e 0x16ee31586290bf6 0x1e5a24cc77b0931 0x149a37ac5ef080e))) (q (q (w 0x149a3cbc35d06b6 0x14a424785990732 0xffc5fd85e50f7e 0x17bc1ba8acd097e) (w 0x17925c2c7910ec6 0x208c1ff85590a52 0xfdc1a888cb08b2 0x2b5c3cb85270786)) (q (w 0x284c24c8b850116 0x1e4431886c50ec6 0x208431b88270d0a 0x17bc198881d087a) (w 0x123c5b247979052 0xd8400448cb88c2 0x50c06e86cf097e 0x15c42b783c31026)))))) (q (q (q (q (q (w 0x281c16c82d70aca 0x189c3a7852705a2 0x18dc41385a70932 0x1b144d686eb1196) (w 0x20943428b451246 0x10e43fc881f0f2e 0x17bc198881d087a 0x281c60940099052)) (q (w 0x207400484c509d2 0x2641485ef0662 0x101425484a3180d 0xeb42b785e50082) (w 0xc742e785290762 0x2e743cf88c10b32 0xc541fa83990722 0xf0c40d87f9103e))) (q (q (w 0xc441a88b9c8953 0x208c5c688248d9f 0x1b3c60e870b0952 0x284c24c85270786) (w 0x1b143b189eb0dd6 0x2d1449186311196 0x318c41386850f22 0x17bc198881d087a)) (q (w 0x1266004881b1052 0x12a618883371739 0x22c254852f1779 0x209450385a509e2) (w 0x26b428786290c4a 0x318c4138b451196 0x17bc0048499098a 0xcc440e843d1052)))) (q (q (q (w 0x22e29685e48013 0x2792198c4151665 0x2ffc082443d92ca 0xec428a803f09ba) (w 0x2f1437489650122 0x126619286311246 0x1b4a385c6330011 0x5fc2ba479789b2)) (q (w 0x179430e85c90b9a 0x126425e852d07fe 0x48c06b869d0e7a 0x1efc3ee89bf0da2) (w 0x118c23384dd09b2 0x259428b851508d6 0x18c449187631426 0x1c2c41383cf0f22))) (q (q (w 0x243018815103e 0x1f7224cc585103a 0x207424c8119185e 0xf3c21e89228933) (w 0xc6a21ec70b104e 0x2bea275c4ed09d6 0x4843ee879f01ae 0x302a276c10f0232)) (q (w 0x27962cc85a3073a 0x126426284ed0879 0x1a240d1443d903a 0x38436644998cea) (w 0x209c1e789cc89db 0x13b426286898e16 0x4743cf4b65903a 0x256408487bf0096))))) (q (q (q (q (w 0x2d940708959821e 0x26fa21ec81d087a 0x206a1b6c36d0dba 0x2efc2ba443d887a) (w 0x5fc1a684d509b2 0x17242e685150a2e 0x18c44918a1312ca 0x1b8e37185cc96cb)) (q (w 0xf3c5c2c5a716c9 0x207c2a28633104e 0x20940048603102a 0x2e4e30e858e971b) (w 0x2e6606b812516f9 0xffc1b08b930bc9 0x1f7406b84bd097e 0x1c2c4134b9389ba))) (q (q (w 0x25945c98515079e 0x2d1449187630e86 0x2e34411852b0f22 0x10f440e88251036) (w 0xf3c31988268e17 0x2e9606b8b7c971b 0x43c5d281190fb9 0x2eb601f83b0974b)) (q (w 0xec4070803f0211 0x17242b18559063a 0x284c31988270b4e 0x1c2a5d7c10f0dd2) (w 0x1c2e40e881b174a 0x8e25d2c16f0ab5 0x2efe13b82750496 0x248c4b28baf0a29)))) (q (q (q (w 0x2e3400488250c62 0x2eb25d7c4c50012 0x43c4ac8109064a 0x1ba43448b8d01c2) (w 0x245d788230c62 0x124422e4689898a 0x1a243854959866e 0x206c40e843d0a62)) (q (w 0x117401f8bd2887b 0x2bec3cf4689821a 0x2e361ff84b88e17 0x121e24884870635) (w 0x124626a84630a21 0x231e21a8397118d 0xbea5d6c4150971 0xddc62d4baf85a2))) (q (q (w 0x2f4e1688962978b 0x6825f1c5c50c55 0x17920d0c6430d0e 0x10f25f4c7910ec6) (w 0x1c2a21ec0090c6a 0x31242568121018e 0x248c38e87110a2a 0x18cc41383cf11e6)) (q (w 0x101c615846b0f7e 0x207421e84cb0012 0xf3c59589cc8e17 0x1c2c40c8633104e) (w 0x207421e84cb0012 0x95e12b8600887b 0x1c2e18883151839 0x2621e86350011))))))) (q (q (q (q (q (q (w 0x103221ec3610b41 0x101c633440d880a 0x2ffe063810697f7 0x1452603c79517f5) (w 0xe5c18d4c0b8e4a 0x2e1e1e78b869857 0x4643ee80dd0211 0xd8438b4c49821e)) (q (w 0x101c5968447189b 0x305e16a8c1698bf 0x318e02981250211 0x25bc2238c4d0955) (w 0xc545d64c678df6 0x2ffa5d6cbd713ca 0x1c4422584ad0122 0x317a634c10f0e06))) (q (q (w 0x1c7438185110786 0x156262fc8f31246 0x14c0844c6b8672 0x1f743cf80d718db) (w 0x31be0878115023a 0x23ea638c42d121d 0x31a6203892318d2 0x31ce2308b2b17b5)) (q (w 0x2d2436d830b065d 0x12b400680750c8e 0x1b6e22584470956 0x11846398c691031) (w 0x126c2758b989693 0x4843df87dd0f3e 0x23ec4108c6f0232 0x205c2308b491036)))) (q (q (q (w 0x1a6224dc81d0012 0xf02109c2130ce6 0x18cc50f804f06fa 0x1a6624e8339173a) (w 0xd841e080290b39 0x2d2622c83ff0956 0x25bc5a483b50b31 0x2440b85150e3a)) (q (w 0x169461c4b498786 0xf0c28a8b490e3e 0x26fc36e836a9693 0x31c60883b886d7) (w 0x2e2408446dd821e 0x304602783bc9733 0x25ec61cc02b077d 0x284c5d34c6f8672))) (q (q (w 0x14c439185a718d6 0xf0c34c8515104a 0x1a6640d881d18de 0x16942d38bbd1049) (w 0x14541ec83d511ae 0x14bc5ed88f30e3a 0x207c59586991046 0x2440b87f9102a)) (q (w 0x18cc413849b103a 0xf541b5449b9036 0xd8425686dd0a2a 0x27ac23384630e3a) (w 0x317c4798b2d1336 0x205440f8791168a 0xdae2038009102e 0x1a662f682790c35))))) (q (q (q (q (w 0x18cc413858506d5 0xd845e3865c86d7 0x169c4798b2d05b2 0x205c1b5882511f2) (w 0x101c31988270012 0x31c0878b9886d7 0x27ac38e84ad0a2a 0x2440b8b4511e6)) (q (w 0x235e06981088dbb 0x43c5c481190fba 0xdac1e186dc9733 0x206c24d8819080e) (w 0xf0c4e6436b903a 0xf7c608879e8937 0x205c479871d0a2a 0xde45d646dd8012))) (q (q (w 0xde45cc86dc974f 0x18cc4138009102e 0x19745c48c488dbb 0x23cc16882d91026) (w 0x205c41288f90b4e 0x1b7232ec8270012 0xdac32e8b990936 0x207400488170c66)) (q (w 0x197627584be86d7 0xcba36ec37d12f5 0xcbe2258447001a 0x2e7236dc4070db5) (w 0xef247cc3110666 0x2e761be85a30052 0x1d7a5a4c5ef1691 0x244c1ff871d0a52)))) (q (q (q (w 0xd644638bfd0a22 0x2eec19c897b0786 0x2440b882108c2 0x31c23afc8290bde) (w 0x31bc40b4435886a 0x231e595849b0012 0x23ec2308b491739 0x206c59588c70a5e)) (q (w 0x20a440e8009102e 0x29b42de48c786d6 0xe5c1fe859f1662 0x24b40278029014e) (w 0x1e2c22e847d0f7e 0xdac414881d0ebe 0x25ec1e18ac50672 0x2440b88c706f2))) (q (q (w 0x104421a8bce8ebf 0x1d7c1f283eb0636 0x231c1bc882112f6 0x302a21ac009102e) (w 0x209c2b285c91656 0x17441e185a51046 0x10d42978599173a 0x20a440e88c706f2)) (q (w 0x10d6004881706d6 0x1d7e1bc8ac9097d 0x17bc5c48a071769 0xef419a875f09d6) (w 0x31a440d83790772 0x206400488171042 0x231c1e1878a918f 0x209c2b28b828f17)))))) (q (q (q (q (q (w 0x16945ce83c30ba2 0x31a440d83790b32 0x285c3c588230a5e 0x2440b84351032) (w 0x10d61b58829103a 0x244a3c5c37b12f5 0x31ac63785d506b6 0x23ea463c8210672)) (q (w 0x24b600488171732 0x24b2476c8ed0a25 0x2440b88c7142e 0x10d4298836b103a) (w 0x1b5e33b86d6918f 0xb4411189cb1025 0x17bc31485e70592 0x1e443b188f30efa))) (q (q (w 0x209446388230a56 0xdae1b58829086a 0x10d6105820f0c91 0xef2463c40718cd) (w 0x164086492d86c2 0x2cae1be83bc94db 0xdc41dc4b31809e 0x29d61f28a749693)) (q (w 0x42246dc8db0e51 0x2e661e08b83805e 0x2e245cecac90211 0x25bc36d4b89821e) (w 0x1b6e289871d0df6 0xaae37a82ab1025 0x2f845098b511561 0x205440f852b0c62)))) (q (q (q (w 0x209441385a70012 0x2eb623485168deb 0xc6a5e3c37918b5 0x1c64637835b178a) (w 0x14c437a882318d6 0x13542628821178e 0x206c26e87dd09b2 0x205c40e836b0996)) (q (w 0xd2c62047198012 0x1c743b685170c1a 0x2c942348b64978b 0x169c479871d07be) (w 0x205440f88270dea 0xfac4f84b25904a 0x1c64208831b00b2 0x12fc1b784bd1042))) (q (q (w 0x131426e87dd01ae 0x132c40d8009102e 0x112a1b7c81d06d6 0x1c0c029812517ee) (w 0x205c59289230f3e 0xfae40d80d70012 0x1bec225809114d9 0x18cc41485ef178a)) (q (w 0x16fc40a881f0a8a 0xffc1b7881907d6 0x35c25f8379097a 0x2440b881b098a) (w 0x135426c84dd0fba 0xfae40e836b0996 0x2d143a18a571725 0x12fc1bc88250a56))))) (q (q (q (q (w 0x131426e87dd01ae 0x20741b584cb1036 0x209a38cc009102e 0x11a450b8633170a) (w 0x1c6441183eb0a12 0xde4412836f1032 0x205440f80d7097e 0x206c26e87dd098a)) (q (w 0x205c40e836b0996 0x10b420b436f8012 0x244a38ccb4107d7 0x1d9a4f8c55906ba) (w 0x171c17f4b258e06 0x237c35d85170c26 0x248c3c888f312ca 0x1c9639285ce9683))) (q (q (w 0x205c40e8b8906dd 0x2e342234b658012 0x31ac18e83b51032 0x1d442e485630ab2) (w 0x169c49188f30e06 0x209c5e388250a62 0x1f74286850b098a 0x132c40d836f09ba)) (q (w 0x2440b881d06d6 0xfcc5d44b8596ca 0x2e1437a88229713 0x205c5b28b89178e) (w 0x13541b784c50012 0x1f74265881b09b2 0xdae40e836b09ba 0x12c21b7c4070895)))) (q (q (q (w 0xefc1b08339172a 0x1e5422346f5877a 0x20623cac407063a 0xc7419c84a5088e) (w 0x1c4438183bf0dea 0x1bd62448b3c894b 0x209259ec407088d 0x231c1b8877d0a1e)) (q (w 0xce41a98819183a 0x1c2c4c6893b077a 0x118431b88271042 0x248a463c6351052) (w 0x26342f78bbb094a 0x208400488170e16 0xdac31a88290c6e 0x17bc4ca44a588c2))) (q (q (w 0x1d6c1a98c1c96cb 0x231c5dd475b9276 0x2440b84a50bde 0xdac31a88290c6e) (w 0x2634293804f08c2 0x205c09988210e16 0x1d6a252c36b0012 0x149c252881b009e)) (q (w 0x2440b870b131a 0x12961b581331042 0x5d4143840111ed 0x87c17f85cb0956) (w 0x75c35d87510e22 0x1594479892303f6 0x208c40c807100d6 0xcd4199835706c2)))))))) (q (q (q (q (q (q (q (w 0x205440f893b077a 0x205c385898d0ff2 0x18dc41388210012 0xd041b586351052) (w 0x4cc0048817009e 0x206c2788c1d098a 0x75e1b584a509d2 0x16bc30f86ef1775)) (q (w 0x173c2e585bb0956 0x1aec3a8877d0e22 0x1594479892303f6 0xd5c1b0882300e2) (w 0x207c49d83bd066a 0x1c2c4c687f9102a 0x17c4108009102e 0x18d44148637104e))) (q (q (w 0x75c027834106d6 0x13c42748c1d1036 0xdac09984a5098a 0x113a038c009102e) (w 0x101c099c4ab13da 0x18d4465882883af 0xdc4298421f86d6 0x1e5418789130772)) (q (w 0x46c14689048803 0x206420089510f7e 0x26342308bbb043e 0x208400488170e16) (w 0x18d441485ef0c6e 0x17bc155440186d6 0x101c1b586351052 0x13c460e88f91032)))) (q (q (q (w 0x26342008527098a 0x208400488170e16 0xdac31b8ab50f3e 0x1dea155c0711036) (w 0x18dc41382ab0f26 0xaae1b586351052 0x118420f89271031 0xe1c271821f0ab2)) (q (w 0x173428788230a4e 0x158c2b2856f0ef6 0x1aec3a8877d0e06 0x14c447989230e9e) (w 0x141440a881f0bde 0x2440b870b131a 0x18d441480e71042 0x18dc41388250b4e))) (q (q (w 0x1274274875f06d6 0x1c431b8ab50556 0x205c1b5870b131a 0x304a038c8210012) (w 0x281c3ee881b09a6 0x18d441485ef00e2 0x1dfc413421f86d6 0x307419a852e8557)) (q (w 0xde427383b913ca 0x17bc10f82ab0ebe 0x18dc31a8829140e 0x205c1b5870b131a) (w 0x2603888210012 0x9c2038c4711051 0x194415a421f8446 0xdae2168b328557))))) (q (q (q (q (w 0x10062898a310e3d 0x2ed2216c3611799 0x28c08544a589ba 0x18b62f7862c89c7) (w 0x23da377c0530215 0x12b23adc5fb0bf2 0x11ac40c475f8196 0x190c34381a48ef7)) (q (w 0x24a45ac88328eff 0x34c06f80e10fbe 0x9340c281508f2b 0xb1c0fc81f50eb2) (w 0x23a449481b10586 0x49426e87de918f 0x20bc47f83d10f42 0xac1bd8109118e))) (q (q (w 0x1e5441c84c5097e 0x20e446388fa9197 0x20aa47cc8cb0f2a 0x23ea482c2c90586) (w 0x232c47c895f05ce 0x20444af81f49197 0x231a47cc1fb040a 0x249e41c82e712be)) (q (w 0x1e54465883317b6 0xdec4e4810c8f2b 0x20cc41880e11197 0x2a8453784f709f2) (w 0x6d42cf493b8a0a 0x1e5649d879493db 0x109c12180730111 0x12b40be81c70166)))) (q (q (q (w 0xbec4b180eb01d2 0x1c74362867112de 0x12b2039c2cf0e52 0x11f44b787c11866) (w 0x18cc42089a9039a 0x2b2441783cf107e 0x1cc28a83c30692 0xb3c266879508c2)) (q (w 0x1f7c41589291066 0x31c06980df01c2 0x141441b87fb105a 0x109c33e40739276) (w 0x3a40be81c70716 0x12c46b408981d6 0x4643d087df0167 0x20f2075c10f0242))) (q (q (w 0x71e2d285a70b3e 0x73617e8bd31209 0x141421c89a90f29 0x28540e6424381d6) (w 0x90c319883f038e 0xf4407589270406 0xebc1b081c68487 0xe2e50986e90b9a)) (q (w 0xe2c213c19703d1 0x23a41e986311302 0x204431b883f1572 0x7321c5c5010f42) (w 0x19f63628697084e 0x131426584bf1065 0x90c1c58834920b 0xfc0158029004e)))))) (q (q (q (q (q (w 0x258a121c05f03be 0x20ba1c5c2cf0f26 0x1e82121c24300b2 0x259a121c2430096) (w 0x257a4b3c2db09ba 0xa3442042438486 0x71c1e985cc942b 0x28c602c802b105e)) (q (w 0x43c08d895b0f81 0xa4518875d0cfa 0x8140138b1f0f42 0xfc31b883f05ce) (w 0x241428a42438486 0x3ac173867d0e52 0x241605287c08cfb 0xac550803f0cf9))) (q (q (w 0x20bc1e88203004e 0x1e84121883500b2 0x6cc16342438096 0x90e121895e9463) (w 0x25a6265896917a5 0x21044d4847d1209 0x3ac03949058a0a 0x20c44c789f281d7)) (q (w 0x2f4c08987c1014a 0x1e243be86c512de 0x20fc26981c70c56 0x3ac41a863705a2) (w 0x38441587df1066 0x37c069802d005e 0x1e4c4a149f3818e 0x20fc01688f89543)))) (q (q (q (w 0xb543154b598c6e 0x2d640758834970b 0xa3432640eb93e6 0x43c03988348c9b) (w 0x1e84075810b127a 0x15c447b40eb8486 0x2dac5e949f38ade 0xb4017882b038e)) (q (w 0x18dc41f821101be 0x38441984d301d6 0x1f7c039883505b6 0x45c3ef407381a6) (w 0x1ce075807301a6 0x20f440882031581 0x3ae16181b70362 0x71e27085af0c55))) (q (q (w 0x20ac5acc1b7058d 0x4411186470452 0x27cc04280b50492 0x1b4c2e685cf0c0a) (w 0x71c00a847f08ee 0x1fec4168ac1107a 0x1af44d68091106e 0x1b0450986bf0cc2)) (q (w 0x18d4420828d0602 0x20fc108812b0f82 0x43c09687a10c6e 0x42409387df05b6) (w 0x2d61218073021a 0x20f4419896d0d09 0x20bc1de8b2b06f6 0x1b1449380b507a6))))) (q (q (q (q (w 0xb6c14682110602 0x20fc3d087df0f82 0x1494093812b1082 0x43c31a8637025a) (w 0x2d612180730212 0x20fc47c87930399 0xc43ca89050c66 0x43441c88c71276)) (q (w 0x90c0398109021e 0x90c1de80b5106a 0x4240878794838f 0x2d441a824300e6) (w 0x84426e8978839b 0x4a409187a10fbe 0x23dc31548c7821e 0xbec17e817d050a))) (q (q (w 0x1ca438f86c5135a 0x20dc3fd882d0a2a 0x249c46387c1021e 0x1cc08480b5106a) (w 0x271441948f98486 0x20d403984c50996 0x11d447c496d816a 0x42446387c108f6)) (q (w 0x249c4828633107e 0x90c08680b5106a 0x3ac3d048c780e6 0xb443ef882b024a) (w 0x284c46382c905b6 0x20fc4b685150e46 0x4340e689050c66 0x90c0398109021e)))) (q (q (q (w 0x71c1e180b5106a 0x2d449d883481d7 0x7364828794838f 0x432075c1c701d5) (w 0x90c084810f039a 0x73603980b5106a 0xbf4327c64f1581 0x1e841bf8211107a)) (q (w 0x1f7c4198125097e 0x231c26284dd0996 0x43c3ca8927038e 0xf3c12180730212) (w 0x20bc0e68633107e 0x73605a883501d6 0x204410180430cf9 0x1e8401881b107a2))) (q (q (w 0x1f7c41581250586 0x73416482db05a2 0x20d40e380eb105e 0x90c0398109016a) (w 0x2d623e88fa80e7 0xbea075c5ef1081 0x18a20e3c28705ae 0x73616b82fb048a)) (q (w 0x90e0fe81ff0c85 0x19f61688a6717a5 0xc6a3cac2c9145d 0x2aca463c4f109de) (w 0xa1417d48f9899a 0x7fc0a149058596 0xdc446c492783fa 0xb0c12682c69277))))))) (q (q (q (q (q (q (w 0x25e641c815092db 0x7d2533c5ef0bc9 0x14bc2d14ab3843a 0x2e362f7860c9713) (w 0x5ce54e817303f1 0x101c4f74b93836a 0xa3430849ef967a 0x2ea610e81f6972b)) (q (w 0x3545ddc1270211 0x2f1e02e83be978b 0x2fea5e6c3d116a5 0x2fea5e5c3251796) (w 0xdba5eec40717ba 0x2ce25f0c9230e06 0x1be035806f031e 0x164a0c7c56517e9))) (q (q (w 0x54c0fc4b3986ca 0x2fde0a981ea97eb 0x17225fec22f0bcd 0x1d842f24a419482) (w 0x1e343b68b948ec3 0x307611189ca972b 0x1faa39bc7370aa1 0x17640fa4c3385aa)) (q (w 0x312634b81e89883 0x43c31781fb164d 0x316e0708a4c964f 0x293444d84eb1865) (w 0x18bc13f8a989867 0x317e12682e09533 0xb3c54c4c6783aa 0x31c61688a9898d3)))) (q (q (q (w 0x29bc084810f0122 0x43405287cd0152 0x8bc547805718b6 0x316c08680a914de) (w 0x2a62639ca8f00ae 0xb1c1648c758446 0x31cc42589d30586 0x2940878a6f0f9a)) (q (w 0x43408480910152 0x15c0ef8a8f18b6 0xe6c2ed83fc98e7 0x28444c48ad11192) (w 0x77c09489d306f6 0xb1a4c4c0e3073e 0x77c54c822313a6 0x26243e68091021e))) (q (q (w 0x31cc42580e3021a 0x9b4163498980ae 0x274c63bc1f91533 0x38c086898900e6) (w 0x2626425805703be 0x274c3e68c75058d 0x3ec05480a5106a 0x31d608781df0122)) (q (w 0x31d463cc0df0219 0x212c02b89891256 0x31d663c884a9313 0x31d407d89d30585) (w 0x274e425805703be 0xb0a4cbc27f132d 0xb244e94c758362 0x266417f49899312))))) (q (q (q (q (w 0x31ee1f5845c93a7 0x212c63ec0df0211 0x262602b898918ff 0x130c25f842f1855) (w 0x2b44640c3511857 0x226c1bd80e115ee 0xb40b94c8398e6 0x321e14d8272990b)) (q (w 0x2bbc1118137119e 0x7ec0338b271142 0x2bdc0fa831d1292 0x2b24017802d0786) (w 0x434063810b1312 0x1fac44d805718e6 0x2b124a4cc83154e 0x176c50f4aef805e))) (q (q (w 0xb44a481f500ce 0x4345778c851592 0x320c49581530216 0x434069805718e6) (w 0x236409b494980ae 0xa6c09b40bf817e 0x2bbe01681f891b3 0x252602b810d1292)) (q (w 0x424087827f0d3d 0x7dc0fc81fb005a 0x2943e680910c5e 0x320c49580a9106a) (w 0x1a7e02b89891292 0xc7419c8a77154d 0x6d4018889f15ee 0x1aec17f81fb03ea)))) (q (q (q (w 0x98c3528993120e 0x34c084810f04fe 0x2943e680910c5e 0x320c49580a9106a) (w 0x54c02b8c731292 0x266417d4a778d3e 0x18bc167827f1333 0x1f34048810f1913)) (q (w 0x25240548835014a 0x1fac34f81531256 0x1a7e4c48c8314ee 0xb457b833902e5) (w 0x1a7c4c4c109005e 0x320c49589490152 0x293234fc05718e6 0x29de02b8949892e))) (q (q (w 0x265a639c1b11851 0x2943e389978c5e 0x7ec016810d0122 0x13ec43481f703f2) (w 0x29dc087869f09f2 0x31ca641c22f00ae 0x13ec641884501c6 0x320e12c8a4d0d3e)) (q (w 0x322e108864f17a5 0x2882646c10f07be 0x2eba647ca711556 0x43c31786331556) (w 0x29c423e8c8e9923 0x264c35d8c90991f 0x29dc317822f04ca 0x4340488c8302a6)))))) (q (q (w 0x13ec4228c5b00ae 0x323443b4c918d3e 0x211453b87a71922 0x3236590869f09f6) (w 0x43c0928c890fc9 0x1f1c4228c8d1923 0x24427c8869014a 0x320c0a98057021a)) (w 0x1a7c27d8a7718b6 0x191b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(4,95663820357678),(10,381132868086438622484051445136945460723729),(55,62871485144761566481203340),(56,9150368735829206351897),(57,1490998),(67,2028404386284037923462673126932486),(68,212523165492200682788326650029407069528578917757329434),(69,13652184952591946137682),(71,116560246309013),(89,10738704529),(90,36573585135081778856591385),(95,4543797079764499269959612514967708),(117,136351656615990),(121,66498742218954119836795020),(122,4280068013498871275549),(129,84672664223889),(153,232760536037201907819716591638),(161,14905419600110310195234),(176,10846928735012546469894),(177,10847144907794660253702),(178,10847144912192706764806),(185,1035927981598785678),(193,127243279689435022388150280),(199,299615645461891769839768698912),(208,247605539200129040543652315170),(209,1342130966160048171),(210,1342130966965354539),(227,1441218405373222944),(230,14020966698481713848352),(235,28413151371728747976245270),(256,13577348635934796931113),(265,2271877479334687806636249575604240),(271,101167352037427),(281,11289668611578937106450),(289,14315123789751940145186),(292,126034796609696959604080660),(298,202867680837692),(299,16443408573),(327,693282995252667918627511648273),(341,15975159623998677270554),(347,3468267141473241481242),(390,14794739153262386675778),(404,100949106390483070995275783),(406,12027664488512367419398),(407,6937391252185562137352696987500616),(408,120960977649876),(436,1486237360290627659),(437,120960977674453),(438,3724368744495445259213762556098501381221564482),(439,12617996334815991488534),(453,3468267141473107181597),(455,120410617782426),(457,15235342503),(499,1026937277300465809),(501,14631510227),(502,3514641),(512,36573585135081780601651232),(516,247615514129579597174357114886),(518,247615513981987629636415406086),(519,12470404365078758055954),(531,11142603570144931602446),(533,4464634535077439062072),(534,100952795824878851417890895),(538,15089945614031377539106),(542,1062978719843696715),(545,4464539955635027378231),(546,91277847263391892178780174),(579,1121521666105204940),(580,1026940026482163865),(584,12986944728738264948816),(585,981863339888590894),(587,14698152078),(588,262473513392659557448776220706),(589,7711175923657668542496),(594,35062427860561293230735389),(596,1040451375187288265),(603,123709487784078),(625,100616052613262),(629,1026942225773822109),(630,15772385499),(641,14351999287143101546574),(647,1711434386438447196),(662,194620672491619),(663,1884387),(664,1917155),(697,13282160193960348811304),(698,13282196222757367775272),(699,13282196226605859799080),(701,1085494518957400233),(703,1080992019110232232),(704,136355079839911),(705,1117024664621220008),(730,14610325769466728251436),(733,517282369294109227816516188389196643663906),(734,131957301805228),(768,16443408564),(773,111225640025567413313937456),(790,544986138352779320),(792,28454928446),(797,1751936541212688390),(798,1035945575932575886),(799,1769950939722170374),(800,1787965338231652358),(801,14315123789751604543522),(802,1823994135250616326),(803,1842008533760098310),(804,15089887040847405711394),(805,11179006164834193956906),(806,544985588596711449),(807,1445717609974202416),(808,3547451),(809,279806791112572900514021892156),(810,3318025),(813,1058448728514674830),(814,8412701696994047139994),(816,3449113),(817,3514649),(818,3186971),(821,3350811),(822,544987237864423480),(823,3514653),(824,3547421),(825,14499591230488700059682),(826,14647165183078376472610),(827,14499591248083033849922),(828,8412728729038447321295),(829,14462679751585358856270),(830,2287662003909097160730),(831,3186983),(833,3350823),(834,28991799358),(835,3186987),(836,827009236169686802115452338255),(838,3350827),(839,18740564029514220810010638),(840,2580783),(842,20334755902),(843,3547439),(844,1121523865060548665),(845,3186995),(846,3187043),(847,123157047148639),(849,3449143),(851,3547447),(853,3350841),(854,18740564079058215160250394),(855,1008927826727501980),(859,1062978719844098255),(860,129757674758299),(866,3547457),(867,3187015),(868,247613398103517356855681761286),(869,3219795),(870,129207382007962),(871,981903480452686025),(872,14942313105852063088706),(873,15052993570294320398402),(874,3318097),(875,12064621030353373036610),(876,227808473500905415388657041430),(877,1182078346846622992597807879193723389775986720),(878,1058472920455184591),(879,534854176828931903333271257224),(881,1508768004824498224),(884,3481935),(885,3514703),(887,113810192122001),(888,122408203798455938494070850),(889,3187027),(890,1026938926232289433),(893,3383639),(895,12654903335411828588576),(897,3514711),(900,1630365194696540234),(901,123709353738286),(904,3514715),(906,1044962122311065775),(907,114363102478407),(908,8523377666084021330070),(909,826976288808761382545797021775),(914,1589832797848731696),(915,12359741918334014865482),(917,11584965139944509423645),(920,3023207),(921,2089330854138393013960826750812186),(922,3449191),(923,1400676115538296870),(928,3383659),(929,3416427),(931,3481963),(933,13318999609771288756258),(934,127008761258150),(935,36574286196933771651694654),(939,28714165183879958476595226),(940,103915594293390),(941,2454461274167221145002836253540386),(943,104575551798932480008347677),(944,197370122616914),(945,3449203),(949,11806195462790361382941),(952,102816753819802),(953,16617195862012337906097615151594356742),(954,10738581527),(956,16617155289764583561958767352223170594),(957,7895990143215137570841),(959,262473513614047507931055063074),(960,20106703344301110340738612848971055138),(965,1040451924875935951),(966,3383667),(967,25569247294),(968,28186492990),(969,21542715454),(970,208919893844060),(971,123314123386407214513717314),(1120,95667176218673),(1121,12322934001327489499206),(1122,196819561537571),(1123,1026944424931295389),(1124,113813011112078),(1125,986406529786921102),(1126,3383655),(1127,9150621011627119288416),(1128,9150621011629736509529),(1129,423372453860212768),(1130,9150666047626010296409),(1131,10738704526),(1132,75263897245622235187871888),(1133,1589804757080735776),(1134,4169446097500903030832),(1135,3449209),(1136,3088705),(1137,3088753),(1138,11806425166162566578193),(1139,3383599),(1140,12215238719),(1141,13577312604388730871887),(1142,13909281932424078098464),(1143,299616551934922587820161171488),(1144,13872496542763753201752),(1145,27716730942),(1146,3800470677032324710438),(1147,2292182186367447838471540521107490),(1148,240188780735828489387202969629),(1149,3579091739248066805792),(1150,3468402267056396288026),(1151,3579091737048506679328),(1152,36574286196931022469922886),(1153,3383611),(1154,11806195462790160056345),(1155,3481959),(1156,1914086473058533414),(1157,25300811838),(1158,1855549574715605048),(1159,1058466873409683663),(1160,100615380738099),(1161,74962256293719262832951494),(1162,8412692695292820635790),(1163,96218408665131),(1164,24763940926),(1165,91277699689437103546294314),(1166,103366643630123),(1167,11806425148020624842784),(1168,8855419025868775497821),(1169,28723363902),(1170,1080949679992578107),(1171,14905419600110645796898),(1172,12483739711),(1173,123159933796447),(1174,114363101986891),(1175,1049439330438029478),(1176,91277847263391892245962766),(1177,102266258841646),(1178,12483674175),(1179,8356652372349728772538716555444256),(1180,8043712770668483002454),(1181,1058459725644292241),(1182,123705125642382),(1183,118209782169742),(1184,1396182408629731366),(1185,175925820325936),(1186,1711434386102509621),(1187,36574175489444981777039408),(1188,1008919576967233631),(1189,2629947),(1190,7490080713748104462364),(1191,255044362147287244147764895758),(1192,1026944424662892697),(1193,14056855885013754511392),(1194,118208238665881),(1195,118208238657678),(1196,1121523315238314134),(1197,720660613042978870),(1198,113811198836890),(1199,100065155137582),(1200,3121523),(1201,1441184870067208224),(1202,3514721),(1203,29319919509891470172880925),(1204,29319919523412165397970976),(1205,3121473),(1206,102816485294234),(1207,3383643),(1208,12802477288001504935968),(1209,3416379),(1210,86322065391674),(1211,74962256307231711116722374),(1212,819754099772031030),(1213,1040449725382910154),(1214,119861129502799),(1215,123159933214815),(1216,3481903),(1217,123154899664974),(1218,123159664779359),(1219,123159664386127),(1220,7933032296885276377230),(1221,1008923975952883758),(1222,1026944424327389391),(1223,981902378725531702),(1224,117658146824271),(1225,3383607),(1226,36574286084318489246892064),(1227,28714017582901922745229334),(1228,18740564065547415607050262),(1229,3449175),(1230,3088727),(1231,3468267135425726169102),(1232,2810191),(1233,1117010367546572857),(1234,1040432131183337622),(1235,1396148323769171990),(1236,9150593984536427307062),(1237,2892119),(1238,3416445),(1239,11142477469355365228586),(1240,18740564079055466381180954),(1241,1117015865104793657),(1242,2434136757675242939008448914014232),(1243,13892845722),(1244,13893066912),(1245,113811266068650),(1246,963869287847886934),(1247,14315123807345938333762),(1248,113811198918822),(1249,229255959691314),(1250,120960977592474),(1251,11745362074),(1252,66196621656208826298458254),(1253,12617998514),(1254,3579091739247529934880),(1255,120409073827982),(1256,1008923976758190138),(1257,18740416487087378012569622),(1258,9597206574),(1259,11745312918),(1260,12550791318),(1261,240188780625112005494513598478),(1262,113811198787734),(1263,11584834534455804092442),(1264,103366643630131),(1265,18740564029514220541575182),(1266,1080993118353596618),(1267,3383631),(1268,2892111),(1269,3416411),(1270,129758144315567),(1271,28413151371729298604474394),(1272,74962256293719262833090758),(1273,2454451369437833468400015279292450),(1274,257522661479598424338324570134),(1275,13960339654),(1276,203421664575586),(1277,1040432130981970062),(1278,7896143326083057901743),(1279,1035947767908458579),(1280,423372453054775325),(1281,1035930179346415677),(1282,102816082608270),(1283,95667981099054),(1284,13208413754460270542886),(1285,299615645461936815731579945007),(1286,1053965465020031072),(1287,102816149790862),(1288,113812004274351),(1289,3481969),(1290,1116992766971658265),(1291,9150548926544216793134),(1292,1008926173768187997),(1293,129206173802669),(1294,131957301846188),(1295,1080987070167130256),(1296,206716306915384),(1297,4464621031426389377098),(1298,11806195461140489961489),(1299,120410080493651),(1300,1634873192974450744),(1301,86321998798998),(1302,118208037339289),(1303,208915330203708),(1304,1058448728716075162),(1305,264950301272471737034850222102),(1306,539785080026943203427597344800),(1307,995399433578709153),(1308,1715905546915610656),(1309,4280058990355221512224),(1310,4280058990354952880157),(1311,8486484158686758821927),(1312,1670897591410032720),(1313,1116994424494465176),(1314,522468139813273650),(1315,1855549573910167608),(1316,3121529),(1317,4464634542775094444088),(1318,123159933730911),(1319,1117012568180719711),(1320,247607957051759260403119570950),(1321,1693481561117065272),(1322,837748151007264784),(1323,3416435),(1324,28714165143340415004581902),(1325,828762946816860199),(1326,3121521),(1327,203417771982898),(1328,11437260581316170539030),(1329,18740564079058765385826326),(1330,136349642858551),(1331,203417772114002),(1332,18740564079058764513411098),(1333,9150422825756194070571),(1334,13892796566),(1335,1008919578443243574),(1336,1117015866715603039),(1337,93695551328666912121282582),(1338,1085492868750647503),(1339,1008919577974014047),(1340,91277699838055891182370830),(1341,10335928343),(1342,13208332681418425950255),(1343,3121467),(1344,113647550331341190040584248),(1345,15975159623998677336106),(1346,8264907041627370348595),(1347,15772434587),(1348,129207784259693),(1349,129207784259727),(1350,15772434575),(1351,123159665295455),(1352,1058469072097337439),(1353,11806461176817576706080),(1354,13872496541113814548536),(1355,1666385743700254775),(1356,6899906535768877908119),(1357,12507342870528068485154),(1358,96218677321870),(1359,1053959967461892182),(1360,423372453793169456),(1361,1008919578711679034),(1362,1008926175781445690),(1363,1035951074228093023),(1364,1035951073422786655),(1365,9150593980132542062647),(1366,240188780772721991280060792854),(1367,2028463815567242959403672777801746),(1368,247615211787421711076870914114),(1369,1085463728873414798),(1370,131953073455153),(1371,13872496536164938219545),(1372,131951059410991),(1373,1711429987989159996),(1374,1035946125889749142),(1375,1013428127551529110),(1376,1657386792460615728),(1377,1035928531555958934),(1378,1040449725315760270),(1379,1013430326440575130),(1380,13960339611),(1381,8412728729038447345864),(1382,1058469622188753101),(1383,96768768606350),(1384,114363102478511),(1385,123709085106318),(1386,1080963428250878096),(1387,1026944424662982860),(1388,1026944424931451080),(1389,123709890445462),(1390,13872496542762007986201),(1391,1693419986183716889),(1392,2028466291749552967052931537059858),(1393,123709890445454),(1394,4280059001350270672925),(1395,123709890978002),(1396,7969961829225159319755),(1397,123709890887887),(1398,14832845011),(1399,96218408771726),(1400,15772016806),(1401,1914089222441615402),(1402,1013423729169449105),(1403,113813011087535),(1404,125908712800351),(1405,10738679953),(1406,981897980679020598),(1407,981897978665754648),(1408,119861130412127),(1409,125908444364895),(1410,2028448957264014187371642338213922),(1411,1053959974374162527),(1412,963883579619401744),(1413,36574286084318487367622681),(1414,1080981572138434655),(1415,981902378993967162),(1416,28714165183879959550361622),(1417,1035947775424774239),(1418,981902378188660782),(1419,981902376712265752),(1420,6288116484562634050352753722933270),(1421,34155991687202664849211424),(1422,1080983771698561119),(1423,15100756113),(1424,1053965471932301407),(1425,1008919577906372654),(1426,3039575),(1427,53500907797413479005265946),(1428,1080957378722119729),(1429,129206576603278),(1430,436899197137535038),(1431,2028466290842674116885172300431366),(1432,129206576603281),(1433,14765744338),(1434,1441185969377378333),(1435,916185040805901156987932467227),(1436,13355929156954645700650),(1437,29319698144468883111936022),(1438,12617996334815991488582),(1439,134702725243050),(1440,299615645240557876847072182304),(1441,1558298803491651610),(1442,27918057534),(1443,29319845736440270149648410),(1444,1058460275534569670),(1445,84122707042446),(1446,120410483581070),(1447,120407261945998),(1448,13577312604388663763017),(1449,29319698112943136233275424),(1450,120407060521102),(1451,102815746965565),(1452,129205167079578),(1453,106389051217824415813804064),(1454,106389936675054052161355801),(1455,3579091737047298474013),(1456,3579091738698310991904),(1457,522476936711864382),(1458,4464508416693807546400),(1459,226507180834876),(1460,4169450606599028211774),(1461,176478864769084),(1462,12685066419),(1463,10335993889),(1464,1013427576117665943),(1465,21140062270),(1466,173180329885756),(1467,299616552525281457371286798416),(1468,10335928353),(1469,3468267139824309649430),(1470,120960977207450),(1471,3579091739248066805785),(1472,69521315265630145689002184),(1473,13624410254),(1474,1711427238203187229),(1475,13577312603838975057999),(1476,129208052957354),(1477,118211594469465),(1478,206716307046488),(1479,13577312604388260962352),(1480,36574286196931022201487422),(1481,1058472368484507790),(1482,1670901989993283609),(1483,13208413754460270772294),(1484,113812742340750),(1485,842273197890289818),(1486,114363102134414),(1487,1044962122311065769),(1488,1121523315976364201),(1489,8560329705974331457736),(1490,8560329705972183711912),(1491,8855495625552529375439),(1492,1085463728604979342),(1493,8855486620552901755047),(1494,106389936675054051826204704),(1495,1441185969578901536),(1496,10257078785413855985670),(1497,7302553858654636807934968194465862),(1498,35062427860563494133268512),(1499,240188780772685958084458446862),(1500,120410617757883),(1501,123705595478158),(1502,15839617250),(1503,102266863665302),(1504,3468267142023601340442),(1505,118209178165311),(1506,123707608768654),(1507,114363102445743),(1508,120960977551547),(1509,255044061207253066431230197774),(1510,29319698108436787558088721),(1511,1040450275608510671),(1512,36574286084318489246695449),(1513,175925820260384),(1514,11806195460590801256473),(1515,8855495625552529318092),(1516,109962371203209),(1517,436899197540089888),(1518,255044061207253066431230197786),(1519,423372453793103904),(1520,3468397761807837020182),(1521,14020034453360123281457),(1522,2271889873847502045919047011418118),(1523,15089887045795744907298),(1524,522471439153643582),(1525,972895730301067417),(1526,2028456387322359838346025126608914),(1527,20106865608529699711243525526577840162),(1528,423372453591777312),(1529,2271889873848535090615370251567138),(1530,96218677100583),(1531,11142585555746422120462),(1532,145657470096019569166547312004427082432546),(1533,103366958029718377263194191),(1534,1666395640378646583),(1535,10738647067),(1536,101167352135833),(1537,120960976576539),(1538,229255959773244),(1539,31133308252838509085843518),(1540,4464521927491884130321),(1541,13614134027244725207072),(1542,1950092727538876448),(1543,837770698043064486),(1544,114363102478481),(1545,522469239996006460),(1546,15772434541),(1547,940939013525264341033458032669),(1548,15680155844453767626766),(1549,1715904447135481888),(1550,12617998387),(1551,14765744330),(1552,1711418441506193459),(1553,203421664575570),(1554,34155991687202664580775968),(1555,810743601982406702),(1556,102816552403098),(1557,8412701700842472407194),(1558,931039717331005828323848421448),(1559,129207382007965),(1560,118761685926041),(1561,554663938352343402493453508667),(1562,118761685434439),(1563,11806353090426855424025),(1564,114363102486726),(1565,544994934848716862),(1566,113652604392412726822567977),(1567,111613048217754),(1568,8892380097151891751054),(1569,10738647183),(1570,1310870),(1571,1855517135095595040),(1572,15975159617400802197518),(1573,120960977158287),(1574,114363101438023),(1575,111838108835818465202454612),(1576,208914994790459),(1577,1630361895557636173),(1578,124834061396675728830546004),(1579,1085496717980950733),(1580,103366643761309),(1581,123159128006751),(1582,129205234262173),(1583,103915862720668),(1584,1441218408795824169),(1585,113809990828177),(1586,113643491678320666631143473),(1587,103915862761628),(1588,235226441149428613694712127510),(1589,1044962122311327951),(1590,113810192154769),(1591,127008023118031),(1592,28714165179373610070122518),(1593,102816552444058),(1594,103366643802266),(1595,56524034363538295227605134),(1596,12550586510),(1597,981902930428346518),(1598,12550668430),(1599,1008894286991458362),(1600,8412701700842472399002),(1601,8265069182763525726263),(1602,1035927981598662798),(1603,1121496924475826326),(1604,235226441149374570499183681558),(1605,4169446089802912104465),(1606,70730425516644618163970103),(1607,931005871208491213610780385305),(1608,34230886718439097905145232589146234902)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518804,get4 s2518804 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518804 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe740ec80ed0079 0x167c0fa84bf0066 0x3244646837f036a 0x54c53b8a4d108a) (w 0x2943e380911906 0x21a462d8057021a 0x31cc34f84fb09f2 0x24fa01ec25918b6)) (q (w 0x29bc62d80ed80ae 0x13e427d8869007a 0x5b413a403d8d3e 0x30ae4408c2a94ef) (w 0x2662641c22f132d 0x130a4ccc62f14ca 0x2bdc02e810d08ae 0x2b441a88c2b06f6))) (q (q (w 0x1a7c27c837b15ee 0x432615c0e1007a 0x323601e805d005e 0x88c1fe80bf04e5) (w 0x21240638b270bb6 0x34c3f4833301be 0x21ec57b833902e6 0x1a7c27b8c2b09f2)) (q (w 0x43401681f500ce 0x1740858c8d15a2 0x30c09b40bf807a 0x37c1338239049e) (w 0xce40b981f901a6 0x2b440fa80670036 0x323457b83330216 0x174086802d153a)))) (q (q (q (w 0x30ac43d80bf007a 0x2fe34f84f909ee 0x85c2a785651129 0xa4c35d8151119a) (w 0x236409b889705fe 0x19c05f827304f2 0x5cc0fa815303f6 0x34c01681f9153a)) (q (w 0x2b4418e89390672 0x4340878c8d15ee 0x21ec02e862f0216 0x13dc615888f09f2) (w 0x5ca05fc03d0d3e 0xefc1de83390062 0x2c9e319822091b3 0x2943e580911905))) (q (q (w 0x5cc0d888491066 0x2fc01e805d0152 0x13e427b8c2b10f6 0x32360fd810f0d3e) (w 0x54c648c27f13a5 0xce457b803103f2 0x17431781fb191a 0x20cc05287cb0122)) (q (w 0x13e443d80bf0152 0xf434f84f71856 0x1cdc1324c8d821e 0x24e411787378a56) (w 0xc44498af7063a 0x7d44248153036a 0x18bc6468a1103ee 0x2a4419809100ba))))) (q (q (q (q (w 0x30ac27c887b017e 0x262401e869f09ee 0x30ac43d80bf0152 0x13e427b803d00ba) (w 0x1645cc403d8d3e 0x1a7e4bf810a817f 0x24ac5268339017d 0x15840c5816e9313)) (q (w 0x8bc12f4b998ab2 0x1f2c052869e9857 0x1fa2646c92b04fe 0x1f2c06988491912) (w 0x42404880a501be 0x1f2a51aca350216 0x1a7c0528a35023e 0x222c495815d191a))) (q (q (w 0x2624553803d1036 0x24ac054869e946b 0x32360cf81e68d3f 0x1a7e34f8a351065) (w 0x322251ac62f13bd 0x34c0ae87eb0226 0x29405487cd106a 0x42c0848c7f0122)) (q (w 0x13dc40e892b12fe 0x2624553803d0d3e 0xb3c08b89628d3f 0x262608d88e492ff) (w 0x80c45083f30f59 0x260c0844c7f840a 0x322634f80e1073e 0x265a356c62f0d59)))) (q (q (q (w 0x1eb4101811b150a 0x29bc3e6804b0052 0x41c04880a9014a 0x3224547894918b6) (w 0x16f24a4c03d103a 0x1a441584a85873a 0x8bc16388448d23 0x316c0834c898446)) (q (w 0x322410189969927 0x12c01487a7023a 0x2a405280730f8e 0x205c62d8c930122) (w 0x13ec27c803d10d2 0xce42b049499292 0x252602c89489913 0x27440cf82cf14d1))) (q (q (w 0x29a631780c701c6 0x32061e08c810779 0x1a7e4a484970d3d 0x1cca4a4c3391731) (w 0x1cce0ae819f0a56 0x1ccc649c5a31125 0x325601e84f71036 0x51c0c3823904e5)) (q (w 0x20cc64bcbbf02e2 0x24e419c852f192a 0x31c21c83c1063a 0x13dc424802f005a) (w 0x1a7c07d80e101be 0x31ec22f4939807a 0xf4102881c88bf 0x17462e8859e98f7)))))) (q (q (q (q (q (w 0x20d42d28b751469 0xb542978c970b3a 0x3ec063803d1432 0x1fac017802d0d3e) (w 0x28d606f884b01a6 0x31c64b87331069 0xf440e869f01f6 0xc7451a889f1096)) (q (w 0x24e45628aa70782 0x1cce070802f01be 0x17923abc2810ead 0x8bc2f449398a56) (w 0x2dd62d2859e946b 0x167264ac7330219 0x1b5c196459d8a5e 0x39c09b432d8606))) (q (q (w 0x32661028c908daf 0xff264dc5a50b41 0x24fc0394c9d872e 0x81c5054c9f8e66) (w 0x1ccc1bd89c89417 0x328634b81e69393 0x328e3d684f70f55 0x244087862f1931)) (q (w 0x326664f815d0d3e 0x327e3e684f70f95 0x329640e84f71035 0xf44e48c9f1932) (w 0x2726399810d014a 0x14f429f8c6b114d 0x329e1bd8ac49933 0x2ee442882051905)))) (q (q (q (w 0x24408783c108ae 0x2943e988231076 0xf449f8ca706f6 0x1ccc34f89c9021a) (w 0x2f561028bd49907 0x24fc5cc837d0a61 0x2b1401e83390e66 0x27264e48c83154e)) (q (w 0x320e41a84f71065 0x2252652c03d1949 0x2942653c8a109ee 0x157a654c3090a6a) (w 0x54c0ae8aa70672 0x80c6484cab994a 0xfcc2ea8ca31956 0x329434f810f0c5e))) (q (q (w 0xb441618aa49947 0x2a9c0ae89990592 0xefc1de83390062 0x29464f86331946) (w 0x32946538c950122 0x24fc34f810f1906 0x1ccc46589c90e66 0x21c427d889a8e67)) (q (w 0xd741aa845c9197 0x1eb409487cc86bb 0x4324ccc203051a 0x1f324e4c73318b6) (w 0x2492552c7c709f6 0x25cc2c982b10b4e 0x98435286a10e8e 0xcdc275863304fe))))) (q (q (q (q (w 0x2a940488a4d0c5e 0xf4591819f014a 0x27240548a6f045e 0x1ccc465848708b2) (w 0x2aa40ae873689d7 0x121c22c831d09d6 0x232c01e8b230c5e 0x2a4537822f0122)) (q (w 0x30ca275c7331392 0xcdc5cc4737991e 0xac42958aa90e6e 0x1d1c4b9876d0b2a) (w 0x98435286a11326 0x14c411784eb1556 0xf4591862f033e 0x2a940548a6f0122))) (q (q (w 0xd841c784bd014a 0x3ec261837f1642 0x1ccc52689c90d3e 0xe3c6148aa2871f) (w 0x3ec52684c30062 0x1ccc4e480a90d3e 0x18bc0ae8a32871f 0x13ac5cc8aa889d7)) (q (w 0xb0c0db8b210a62 0x2c8c1118237049a 0x1a7c07d8091007a 0x115c1ff80a914de) (w 0x8de399838f1392 0x18bc4c986bb05f5 0x13ae164869f021e 0x17bc5178a490c1d)))) (q (q (q (w 0x98c0a9855d0ac6 0x18bc5388aab09d6 0x2aa2350c4c50592 0x2aac35084eb14e6) (w 0x13ae01e8b230c5e 0x51c129857f0c35 0x13ac3198b9905c2 0x3bc12b84f5061e)) (q (w 0xc40d68531097e 0x8dc16382c1036e 0x1a7c07d8091007a 0x115c22980a914de) (w 0x29341c784111392 0x77401942378e66 0x43c63841dd83a6 0x8dc551822f0d3e))) (q (q (w 0x2a940548a6f0122 0x8de39989c9014a 0x95e45084fb10ed 0x9d422d861914e1) (w 0x179c0a983ff0bde 0x26043b181ed0bd6 0x18bc15886b30d62 0x1a7c11b80ff007e)) (q (w 0xb4401e8b23033e 0xe3c1118ac2871f 0x1a7c11b80ff007a 0x29e21c7caa90a56) (w 0xb441c78a6f0c96 0x8dc01f862f033e 0xe3e554803d1646 0x2aec538863304ad))))))) (q (q (q (q (q (q (w 0xac25f84c5145e 0x293411b869f01fa 0x2a8c07e82c30592 0x17ac3c6877d071e) (w 0x1a7c07f8abd07fe 0xa4554852b046e 0xa416344eb846e 0x2a8c27586198446)) (q (w 0x1a7c11b80fd071e 0x13ae4f284be871f 0x8dc34f80fd0c31 0x192e01482368c33) (w 0x1e343be8a890c4d 0x14bc1ff85ef0bd2 0x192c16182c90c32 0x3fc55e838f1642))) (q (q (w 0x186634f823701fa 0xdd425f839d0b41 0x1a960ed85bc8d43 0x29c431986a10b36) (w 0x3f432582c30c32 0x1a7c1c78b210a5e 0x2c8230cca4d046e 0x8dc297838f1516)) (q (w 0x65c34881ec871f 0x29bc0ae822f071e 0x186455182d1192e 0xf4591803f0c5e) (w 0x8dc34f80ff1552 0x18662308c34871f 0x237c325c5ef0c1d 0x1eb427d87a68d23)))) (q (q (q (w 0x2f4c1618aa28d43 0x43c31782fd0592 0x80c014869f01fa 0xf4591804b0d42) (w 0xffc1118a5e8d63 0x2ee41638a710d67 0x67c2ad8aa30af2 0x1e340f581e902a6)) (q (w 0x80c35886bb11ce 0xac01485310d42 0x3f401f862f0096 0x29341c7803d1646) (w 0x1cce590869f046e 0x26b439bc5ef0c49 0x167c35e84c50b4a 0xac01486b1097e))) (q (q (w 0x3f4399863314e2 0x1cce526869f046e 0x156c4e4c5630b95 0x28ce59085310b4e) (w 0xc6c243833708b9 0x54c519859f073a 0x1b044738a1303d6 0x18bc31c86b10d76)) (q (w 0xe3c46580ff007e 0x12c35082070052 0xf4591873304ae 0x3f42618411097e) (w 0x1a7c11b8a4d0056 0xbf211bc23700b2 0x262a12bc20305a2 0x173201ec237007a))))) (q (q (q (q (w 0x22145098a9116ea 0x296464586c1032e 0x1a7c087862f04ae 0x13e401e8207046e) (w 0xe3e11b89d107be 0x12fc350c42f0829 0xdec399cbb90d63 0x2a3c1c788cb81c6)) (q (w 0x17321c7c2371256 0xef42d2898b8786 0x284c4428a910b3e 0x1a3c3608197033e) (w 0x43c31782cf12c6 0x81411b8a8f0d3e 0x2a446404a33807a 0x109c1634a4d951e))) (q (q (w 0x265c35d822311ce 0x109e102862f17aa 0x1f9c51988cb108d 0xe3c3d48053024a) (w 0x8dc4958a8f0d3e 0xdec640438f89f2 0x29661ef8ac09467 0x29be11b80e11255)) (q (w 0x293611b8a4d1255 0x29c64958a33151d 0x22041c7803f14de 0x1b5a1c7c23709f2) (w 0x19a402480d100be 0x18fc00080a30cae 0x195e35884c28093 0x2a3c334c0e11901)))) (q (q (q (w 0x1ac644d82371256 0x26ba36bc5bf0c71 0x167c35889af832e 0x16942d3889f1522) (w 0x31ec01e82370c5e 0x55461546b1871e 0x1b4439e857504fa 0x172c21483870696)) (q (w 0x1ac431586270b9a 0x217c01e862f0a8a 0x1aec4c988e71132 0x1b0450986bd135a) (w 0x1a7c0878c7b12c6 0x1ab2358c38f05a2 0xfc44f8a4d018e 0x18bc0f381eb033e))) (q (q (w 0x1aec473889b007a 0x43c1c78c7b12c6 0x2272356c2d10d3e 0xf4356815d0d62) (w 0x20d436b8603071e 0x12408646ad871e 0xfc00380c700f6 0x7a415881e7056a)) (q (w 0x24ac24e89870c5e 0x201442f803d046e 0x1aec48188e70d5a 0x43c1c78c7b12c6) (w 0xef2024c2d10d3e 0x16942e683c3130a 0x67c44f8a910b3e 0x1b045098049032e)))))) (q (q (q (q (q (w 0x2a3c34f810f12c6 0xe3c63d803d046e 0x54c10f404985a2 0x1a5c32881e70562) (w 0x87e524862680f7 0x274407189c5151d 0xe3e11b892b0092 0xe3c1bd86a11771)) (q (w 0x1244e8892b151e 0x13e44504049846e 0x1260248237110e 0x2d921c7c15d1139) (w 0x8dc53846a185b6 0x260a356c4f91136 0x8dc27c86ad130e 0x2a442e883bc8d5b))) (q (q (w 0x174611b8a8f0092 0x67c53489990cf9 0xf434f810f0c5e 0x1fac07189d1018e) (w 0x1ac611b892b01ae 0xef40cb8c7f0cf9 0x1ac444f8a910ba2 0x31c07e80e313a2)) (q (w 0x18bc27c88a30d5a 0x24ac01e869f021e 0x12411b8a8f0c66 0xa3423e8b648ba3) (w 0x222408781290f92 0xb6c3f3467d8c66 0x28ca33ec1250cfa 0x1aec47381e9007e)))) (q (q (q (w 0x65c3e4828d05fe 0x211c3f382c30246 0x43c16482d105b6 0x80c31988891102) (w 0x21f4537867d0f52 0x1744317869f1256 0xf411b8a8f0092 0x48c14687c88d5b)) (q (w 0x137428387e7132a 0x1af44d685ef145e 0x1ea410186ad05fa 0x174443e88890cfa) (w 0x1a7c087862f0c66 0xf611b8049007a 0xba411282d30561 0x8de01f810a8093))) (q (q (w 0x2d92174c6371639 0x18d444b450788e2 0x19f61178c688ba3 0x190a34fc6350079) (w 0x2042e6863b0b66 0x2dc1eb8011010a 0xcfa2d9c0150172 0x445f246ad86aa)) (q (w 0x2e42d9830b0102 0x29ec1478015016e 0x200c44685451592 0x11c402c84fd10ba) (w 0x2c4c2b282e88023 0x49c3f48b010022 0x2adc3608a130cc2 0x43c17f86bf11be))))) (q (q (q (q (w 0x18bc09687ab0406 0x13f434f8897051a 0x149401e812b162e 0x11c42e84011807a) (w 0x239200ac4fd007a 0x542d986630d86 0x1dd442e8803111a 0x13f458080590022)) (q (w 0x239205bc2070222 0x44405b875d0d8a 0xa3e1468896816f 0x2de27e80b70d3e) (w 0x2e2174c6370079 0xa2435f8661002a 0x37c587877512fe 0x4c10381110212))) (q (q (w 0x441748b1d016e 0x2bd200acb0100b2 0x543d583f100de 0x2b4084802f0042) (w 0x2c0402c84fd007a 0xd4c19f40158022 0xf41f883bc816f 0x2c0402c8b831602)) (q (w 0x263c3ab8b0e8173 0x28c06380df022e 0x18d40858109112e 0x1eac580803d00b2) (w 0x13f400a87cb0172 0x235c3f440158022 0x2c0402c8011002a 0x322c649401189fa)))) (q (q (q (w 0x1fa45878557022e 0x34c06f833f03f2 0x1eac05f802d005e 0xfbc1f883e9163a) (w 0x424580803d0786 0x2c544be84fd0926 0x124c0848ac90022 0x2c04008897d09fa)) (q (w 0x5616d85068023 0xf43178635112e 0xf431a828f09fa 0x49c3f4810f09fa) (w 0x440958b1709fa 0x11c40c74011807a 0x3a205cc62f051a 0x179a040c0c90102))) (q (q (w 0xe542d141118a56 0xc941d8418f8b36 0xcfe1e985ce851f 0x1faa1c7c38f1069) (w 0xdd4563439585b6 0x141e06a81068927 0xb0a2d9c3cf075d 0x17460c7859b0d4a)) (q (w 0xb44330ca830d09 0x169437188c28cc7 0xf3c2d1859b06c2 0x13344b884ae8d3f) (w 0x213c0a846a58c5e 0x1b5e07182c68d63 0xb0a371c02703e9 0x1b8c161475781be)))))))) (q (q (q (q (q (q (q (w 0x24ae25a8aec8eeb 0x45c2698c1b1575 0x87c307497185b6 0x25f62d38565043f) (w 0x1a961b383d10d49 0x2eda476c8ed0c21 0x261631783d106ce 0x7ca19dc74d0675)) (q (w 0x302a4c3c18d030e 0x10bc209498f899a 0x69c3ac82c29333 0x1c8446f8a80834f) (w 0x133425f881a8e43 0x1e5416149d1898a 0x24d40d6829b1052 0xa5c1738293184e))) (q (q (w 0x274428a871f135a 0x1e7c40e83d10056 0x48c094812b0fba 0x205c3178107021e) (w 0x4344eb82e700b2 0x274617280728f2b 0x257c08447958f2a 0xb9c3ca80a30176)) (q (w 0x61c0f840bb85ca 0xf7c43b4187831a 0x1a94424479587a2 0x214c42287a30fc2) (w 0x1a9606380df01c2 0x42a4afc0df1095 0x263c4244a338256 0x34c07085cf0fc2)))) (q (q (q (w 0x1e8c2b283df0242 0x18bc42b885510a2 0x28cc4af80df05c6 0x7ec10b821502da) (w 0x2ec17181f503f2 0x15c4e880a30536 0x257c06f893492bf 0x37c358495f8176)) (q (w 0xb8c4af8293052e 0x2ec01689d10176 0xcf418884168177 0x384149c3eb08ba) (w 0x2a449a816d157a 0x19c2928136867b 0x24d419e8ac90dc6 0x42c069802d0176))) (q (q (w 0x1eea19ec0a9004e 0x1f2a1f5c7f708fa 0x2efa4afc89708fa 0x276a19ec0a9067a) (w 0x3b24c7c62f07a2 0x1f8219ec935067a 0xeb24edc84b099a 0xcf44944a4986ce)) (q (w 0x92c12982bc867b 0x1c3a0c3c1870542 0xa86255831d1832 0x61a387c1b10679) (w 0x1c3c06f8057127e 0x309a0c3c0bb067a 0x37c163470f85ce 0x23a419e8267149b))))) (q (q (q (q (w 0x18d409b4a69830e 0x2ec14c870f05be 0x132c3164a6f91d2 0x1efc40d881d08fa) (w 0xb2405d82791052 0x49c170462d85ce 0x29bc15281450c5a 0x434083824b0096)) (q (w 0x2ec13b833d0576 0x18b60c388e90152 0x18d4152814505c1 0x2ec13b824b024e) (w 0x3bc62542a591d2 0x41c31682a5026e 0x9dc15d810d0096 0x23a419e80bb0152))) (q (q (w 0x37c49f42a5830e 0x18b607c81368577 0x1d5a537c0e30585 0xa9619e8a69054a) (w 0x17a2534c0290575 0xa40864a718f1a 0x29a41524a738152 0x61e19e818711d2)) (q (w 0xa9631787270765 0xcf626584dd0fd1 0xb0a393c62f11d9 0x29a606f81090052) (w 0x20ea37fc6ff06dd 0x18bc5564a798a56 0x2a0e17289789503 0x2e8a544c2e50fbd)))) (q (q (q (w 0x2a2e29e83130a7e 0x2a3e187831109e5 0x7d250cc33d1431 0x2a8e0d88a91809a) (w 0xfd61fa83f70635 0x5f412083870ef1 0x189c31285c9038a 0xc00b41c58b96)) (q (w 0x19540a14003869e 0x18c03281c10006 0x5e1e785148007 0x814031c5650b95) (w 0x111c4d083ac80cb 0xd3e1b384ae8383 0x152a1fbc0dd0979 0x169c5b446558ec2))) (q (q (w 0x26860cf85908ec3 0x17422bec57d0ab5 0x1a6c3214aa58c66 0x2a9e1bc83bc8d37) (w 0x2aa61f880550779 0x2aae08f827f17e1 0x242629589090c61 0x30250bca171039)) (q (w 0x11c43e14aad8176 0xd6c2c14ab790ae 0x11a423887cc958f 0x1f6423588a295db) (w 0x11f43e44af595da 0x31042bf4b0f90fa 0xc541fd4b1386b6 0x2c3c4444b158622)))))) (q (q (q (q (q (w 0x11ac4344b1795ea 0x25843134b1d8f8e 0x227c23587d492c3 0x2c8e01481f29643) (w 0x7da46cc05b11b1 0x2c942f54b239646 0xefa592c40706de 0x7d2589c6ad1626)) (q (w 0x176e564802d0bb6 0x2cea507c057141d 0xc944ff4b69864a 0x20c25dbc44b089a) (w 0x12f450c4be585ca 0xbcc6024c0b898a 0x132c5ed8b450856 0x20fc1e7882e980b))) (q (q (w 0x4621c80109833 0x2c3a5d5c53f1755 0x146c5754aed95da 0xdbe27e836e95d7) (w 0x1c6a35cc53d0d71 0x13e4248471b89fe 0xd661ac86ce8923 0x2412367c4ff17f5)) (q (w 0x4fc654490585c6 0x2fee27f8c06961f 0x95a47cc2e311f1 0xb945ea425785ce) (w 0x19f6089867c97ab 0x2c624b3c11912cd 0xc3c5c04b1984b2 0x23de29c88f69703)))) (q (q (q (w 0x25a25eec4ff17b9 0x13f4099496989ee 0x27ce29b89f28267 0x1a3a3adc5390eb5) (w 0xb8c5ef468f85ce 0x301e1728c9097bf 0x1e02331c2e30cc5 0x14040e047818a6e)) (q (w 0x2aae1728aaa8383 0x1b6a03dc2eb00f5 0x13f459e42eb89ee 0x16ce27d85b28db7) (w 0x23e200bc4fb002d 0x13f44f748f989ee 0x2cf62808bca93df 0x75a4b8c21112e1))) (q (q (w 0x2a7458941d789fa 0xf4402183b09627 0x2aa25e5c4f9064a 0xfc53d4aa986f2) (w 0x306e26284bc94f7 0x3202613c52b0a99 0x16a45824c3386f2 0x1e6c1e887e4986b)) (q (w 0x316e192854e9883 0x1292634c24d04e5 0xc431e44a58c5e 0x1b8e01686e298e3) (w 0x160a4fac62f13e9 0x2da22c1c55b0e9a 0x15c46b4c7b879e 0x2b3e02b8ace98ff))))) (q (q (q (q (w 0x303a641c0a3020d 0x1a040b04c8f82d6 0x1d2e3a585749923 0x20a2649c02100d5) (w 0x5c413a4c95945e 0x1eb41e9886c993f 0x9be11c826e9947 0xdba652c0511279)) (q (w 0x63c2de4ca78df6 0x22cc0a84ca98b36 0xcee19d85609957 0x21f2656c37d0c79) (w 0x1652657c88b06de 0xf445b44cb186ce 0x32ce0c3827296d3 0x7265ac1b30ee9))) (q (q (w 0x16041df401d86be 0x29c139435f83ee 0x32de20385e48b03 0xcb265cc4f115ad) (w 0x17bc4594cbb88ee 0x54265fc151197b 0x8d40a84cc18a7a 0x10c621886009987)) (q (w 0x18063fb84d3112d 0x183a662c1bf0341 0x37425f4cc78aca 0x332e16d8aba9993) (w 0x2b02666c37f1771 0x330a52ecabb14ba 0x333e16382c305be 0xb7616e82350579)))) (q (q (q (w 0xb0a668c4350da5 0x1e5a669c1f9004e 0x18bc5ae47978c92 0x3356238836e96bb) (w 0x166a16ec0d905b9 0x160a66bcca903b2 0x5b413841918322 0x306e1ff8c1a99b3)) (q (w 0x336e01480310779 0x9cc13a816b1985 0x337e3c78a2e99bb 0x23dc4f9846d0c19) (w 0x2e5c1d285c888db 0x1df43c288cd1426 0xe962f785650c4e 0x179a670c0a914ed))) (q (q (w 0xa64660496192c2 0x8bc4b04cc1852a 0x1bac1d94ce385a2 0x2bac01e4ce59246) (w 0x33a631b87d699cf 0xee622c84b30771 0x2c6a259c62f13a5 0x18bc08b82db0422)) (q (w 0x2c6e5328a3a93a7 0x146c01e4ceb85b6 0x25ae4b58a2e99db 0x12d401e845715b5) (w 0x1f1c28087c915fe 0x43c6754adb99ce 0xb2408b8b1a99d7 0x2b943e18ceb14d2))))))) (q (q (q (q (q (q (w 0x18d431787d90bde 0x2a43e08b1f0f32 0xffc25a8adb08ba 0x139c56b84e90f76) (w 0x1f2401e87d115fe 0x131467387c70a02 0xf46738aff15ce 0x26b435d85ba95b7)) (q (w 0xd7a2ddcb4511e6 0x22ac0a8435f80ba 0x21cc0ae882e95cb 0x24ce499800895cf) (w 0x2c6e43683671115 0x33ae0a9819703e5 0x33be415819f1079 0xf442580b50f85))) (q (q (w 0x30ae1718c2a816b 0x542678c89b02a1 0xd842c94cf3914e 0x3286650868499eb) (w 0x33de420815d1171 0x2f0267cc2e30c61 0x6dc5c44bc185c6 0x33ee0cb81e69713)) (q (w 0x81417e4cfd8586 0x166c2e98cd699ff 0x8b611682648ba7 0x68e17181a30561) (w 0x22d251ac4071469 0xec41d7832506ce 0x2dae5b5894299af 0x2fc2680c5a71341)))) (q (q (q (w 0x1445594bf18502 0x52e0a58a429567 0x221a521c3d311b9 0x2212681c63700ca) (w 0x14a42d285870b32 0x168c442458786c2 0xd8429481970b1a 0x21a45c08bd69a0b)) (q (w 0x2e0644383c3079e 0x242e2f7890b0c1d 0x2d8a683c2e91112 0x14a41748bbd0b4a) (w 0x1e4c0e34d09910a 0x11cc26c850b0f02 0x200442d86051a12 0x18dc43e82e91112))) (q (q (w 0x268c683866d1a13 0x341e17382e91112 0x342e051804b0215 0x50c36883891875) (w 0x1a1436281c70a2a 0x11e4239892312ca 0x34360878d0a9877 0x34340e387971875)) (q (w 0x216c2398479162e 0x21f4444880110fe 0xba434286c50c6e 0x2dfc68687c89a1f) (w 0x18dc43e82e911f6 0x2e363c08b8c9a23 0x2e3414385fb0855 0x343c68884d909aa))))) (q (q (q (q (w 0x1ea4683879111be 0xb9c0ff81fd0406 0xba4444880110b6 0x242a2fdc63710fa) (w 0x22242b6828b05d2 0x28c02e810a8adb 0xb4465a88469217 0x7243134cb58592)) (q (w 0xbec0a186091a0f 0x136428586d1038e 0x2d1436289ad145e 0x15b423c84730d0a) (w 0x2224400887f10b6 0x206465a887d05d2 0x18dc44281fb0bf6 0x283c4234d0f910e))) (q (q (w 0x7ec6878d1185c6 0x343e44385fb1032 0x30da689c4d50da1 0x17bc3134d15851a) (w 0xa1c5c681c91a2f 0x28bc26c84d50cda 0x2d143c889ad11be 0xba4444880110b6)) (q (w 0x206465a863710fa 0x344444281fb0bf6 0x7ec2fd88191a1e 0xde443d45fb910e) (w 0x17bc2858628971b 0x4845ef450b85fa 0x8740d987a9108e 0x43c5674d0f8ba6)))) (q (q (q (w 0x1a1436282fd1a23 0x14a468782e9196a 0x18dc43e82e9110a 0x221a687c5fb110e) (w 0x3424307456d8ada 0x1b4426c8c3b05e6 0xb5c16c85ef0286 0x1b144d688df0a16)) (q (w 0x216c3428b450f22 0x17ec174880110fe 0x21f423c84730ada 0x142e44488870c6e) (w 0x1ea22b6c2d717cd 0x268c09087c91a1a 0x222417c82fd1a2a 0x33f25f3c63710fa))) (q (q (w 0x183443d854901ba 0xb4442385ef180a 0x259c3f38be70592 0x260436288df0a16) (w 0x206431886850f22 0x21f417488891a1e 0x142e2fd88870c6e 0x6cc2fdc5d3141d)) (q (w 0xb8c17388471032 0x142e44285290a16 0x43c29384c50b75 0x173c17e83c30692) (w 0x18c43428a130d8a 0x1a4435f45bb88c2 0xd2447b469185f2 0x18a431385cf0846)))))) (q (q (q (q (q (w 0x1af436089ad1426 0x256c4c8886892cf 0xbf4087890b9216 0x182414387c912ce) (w 0xa0414589a3051a 0x21fc42d85bb0d22 0x16fc31c88891002 0x184c47082f88b77)) (q (w 0x237c2f788f091c3 0x17bc5c849918d7e 0x264417e810f1216 0xa044d1828d0f92) (w 0x22242b285bb11c2 0x174c3ba45bb8a16 0xb2416888470366 0x221429485bb11c3))) (q (q (w 0x1f9c02888d68b77 0x43c09081190f52 0x1a4414389669217 0x79c0ab89910bde) (w 0x1942d2859b032e 0x1aec36088e71426 0x2214294880110b6 0x2064444850b0aca)) (q (w 0x9c51940658b76 0x16fc31c895b0146 0x268c14687c9021e 0x19417e82f90502) (w 0x1ea2032c50b1112 0x1f9a0abc1211a16 0x16ee16482db18ba 0x194348c2d1108e)))) (q (q (q (w 0x43c0ab4065910a 0x1b1468882fa82af 0x22242f7860f0eee 0x4d609a8ace92cf) (w 0x259c14687c90c72 0x81440c82110f52 0x22242df856503f6 0x14a447080650a16)) (q (w 0x1941028819110a 0x76c3ba40658a16 0x6cc2cd8ca90ba6 0x259e17388188ba7) (w 0xb8c42385bf0ba6 0x14a4442850b00ca 0x1314230852680cb 0xef40cb8cf48a17))) (q (q (w 0x29a24c8c05503ea 0xbfc1648be7821e 0x30164a1884705f2 0x1694311849b0bb9) (w 0x35457d449b85d2 0xac0fa4c3b8fce 0x196295806499eb 0x18d467ec03d0f25)) (q (w 0x2e0c2d14d0980ca 0x79c0f58197007e 0x20c40ae86850d2e 0x242c3e4881902ae) (w 0x55e5e9810f023e 0x14a4686cc150b95 0x18cc44388f30ea2 0x343e0328635007a))))) (q (q (q (q (w 0x31c4348b431719 0x34142d18aa50d3e 0x151c2a481e7032e 0x2064443863510fa) (w 0x14a403286330ba6 0x248c34b87111a1e 0x19431a803d0d0a 0x21f46848157108e)) (q (w 0x22140328635007a 0x2f8c4e64aa58a52 0x23da5c6c8f30efa 0x65c1a286630456) (w 0x16942c3859b1186 0x21f4294880110b6 0x18d401e8cf90dd2 0x161e0328633110e))) (q (q (w 0x17245a8854706d9 0x216c5d388690b0e 0x33e43748a1310fe 0x21ec5c08887007a) (w 0x18cc31a887d110a 0x23fc294854500ca 0x136426a887b1702 0xf42a28b8d0996)) (q (w 0x242c2e98847041e 0x2064470863510fa 0x18cc4438aa5040a 0x151e294888500ca) (w 0xb445e9850d1575 0x1d44560877d0d76 0x136426a86d28a1b 0x21a41e189908b0f)))) (q (q (q (w 0x151e2958546954b 0x211c40c85d3153d 0x18cc2a382e305ce 0x32a2032c52900ca) (w 0xac42a3c1bb032e 0x30543134a9f8346 0x15bc1c386d09703 0x18ac2e585cd0bf2)) (q (w 0x284c5de85a50c4e 0x2e9e35e86c1135a 0x6ec654802d12b5 0xa1c08786490f92) (w 0x2f4c6308281051a 0x211c1688ba71286 0x14a4400887f10b6 0x14b4397872d110a))) (q (q (w 0x222431b888700ca 0x14a45de4be38c6a 0x8042b686269a0b 0x200443f8d050b4a) (w 0x221c032852d0e5e 0x174c40c86351112 0x14a4442863717c6 0x1b0450986bd135a)) (q (w 0x34262f788889a0b 0x34166828d0f8c6a 0x19240dd81b71951 0x200443f828b050e) (w 0x14b439788850a52 0x18d4444863700ca 0x34660d281e69a23 0x1a4c46f8d0f0c1d))))))))) (q (q (q (q (q (q (q (q (w 0x15c42c181531a32 0xb5c16c864902ea 0x20646828d1105f2 0x21fc5f182a70ba6) (w 0x221444185291002 0x194296872f0d1a 0x18d44448637110e 0x1a4e265887a82eb)) (q (w 0x344a5adc47916b5 0x9f44ad4be389b2 0x2f040cc80c70c92 0xb442fb85e10cc6) (w 0x21fc479877d1702 0x1cbc44285291002 0xb4401e80650a5a 0x343e069895a9a0b))) (q (q (w 0x242c3e48d051031 0x30145e9810f023e 0x211c0ba887d19fa 0x344601e88f29a0b) (w 0x1ea2689c6bb02ea 0x43c09081191876 0x16ee2dd82fc9877 0x34146898d1b9876)) (q (w 0x5d6442817510fa 0x17bc1438c651289 0x18d44438889086a 0x200443f8cfd0c6e) (w 0x5d4032852d0e5e 0x1afc46f86bd135a 0x174c102881898cb 0x11e42b94cfd910e)))) (q (q (q (w 0xba43c94d058c1e 0x22140ba8cfd1a27 0x319663288470a52 0xbec11e8b730345) (w 0x82c21a88191216 0xf443e8887040a 0x200443f86350c66 0x20c20d1c2d10d1a)) (q (w 0x1242ad8223125e 0x26f43288169153e 0x183c0cb81ab0eee 0x14a42d285c30b36) (w 0x1cbc34688851106 0x221c40c80650a5a 0x894418492f8476 0x158c3288715153e))) (q (q (w 0x24bc4a2821f0f12 0x221c21a85ef050e 0x220c294880110fe 0x2224168868d110a) (w 0x1cbc0ba8c650346 0x24be40c80650a5a 0x268c54fc16d1645 0x18dc43e890b05f6)) (q (w 0x7ec4418819125e 0x5d463281a305a2 0x24be032852d0e5e 0x17bc174878f1701) (w 0x22244978205110e 0x221429482d10346 0x5d4032852d0e5e 0x5b44d1492f98ca))))) (q (q (q (q (w 0x6cc65a81f305f6 0x30ec0e382431032 0x18dc319887d1112 0x3194497884719fa) (w 0x220c294880110fe 0x194296869d110a 0x1f9a0bac17503f6 0x18d4688492f9a1e)) (q (w 0x2e062d38d1696e7 0x319647982e9110e 0x222435e89ad05a2 0x32d60ba86bb16e6) (w 0x222435e89ad18c9 0x31960ba86bb16e6 0x107c4ba89e10bd1 0x17bc1c386d3099e))) (q (q (w 0x15bc2b886490a1e 0x27862d38ac10b96 0xe14211856f0da5 0x17bc2c986110c1e) (w 0x20643ba81970a1e 0x7ec1788205086a 0x344c44385a713c2 0xb5c16d82d90fce)) (q (w 0x32d44238c650592 0x237c5098b731112 0x1b043a0878d135a 0x216c35d86bd0d7e) (w 0x31960ba880110fe 0x18d45b9850d10f9 0x22241688b80996b 0x206267ec175196a)))) (q (q (q (w 0x156c38a8153191a 0x1a5c50985cb0ac6 0x268c67e87890f0a 0x220c2948943196a) (w 0x5d42d38c6500ca 0x1d841a688fe991b 0x91421a858707b2 0x242c55d862705f6)) (q (w 0x2dcc01e887d0efa 0x200443f885b0c6a 0x33f610288190b4e 0x5b441889a31855) (w 0x1e243538b2302a6 0x206467e88891702 0x221c64681fb040a 0x31940ba80651106))) (q (q (w 0x24ba646c84705a2 0x2f4c140810f0232 0x33644d14d0f9286 0x336648582fb04f2) (w 0x256a688c34b0c19 0x80c3d4812f045e 0x336440c84dd0fce 0x194411182b5018e)) (q (w 0x18a42c486850cc6 0x5d403288830c4e 0x1f246878d0905d2 0x18dc43e88891a2a) (w 0x211c1688c8d0c66 0x3234174878f18ca 0x30ec67e82fc825f 0x18d4319887d110e)))))) (q (q (q (q (q (w 0x1ea45648afa8f1f 0x7ac1d4806110d2 0x156c38a81531032 0x2b042e583c30ac6) (w 0x1e1434b88f31426 0x17bc31387890efa 0xbf417c810f1346 0x222403288830a52)) (q (w 0x169c632812f0f1e 0x24465243a982ea 0x158c2ad815304c6 0x2a7c41889a3043e) (w 0x1ea42f787890d4e 0x8141088b811032 0x18e42d383a903f6 0x1944418529110e))) (q (q (w 0x3194097878f1112 0x344428b43a982ea 0x1df43148be308f2 0x249c479871d0eda) (w 0x34244d18a9f1032 0xbf40e382fb03f6 0x18dc174887d1876 0x216c3c788890752)) (q (w 0x194441880110fe 0xea60978c6502ea 0x172c1ec81810e95 0x200443f8c051582) (w 0x2a9428a495b8b4e 0x332443d4aa5802e 0xd8455284c50996 0x1ea43ba81970b26)))) (q (q (q (w 0x7ec10282111032 0x169c318874712b6 0x221c38e87511876 0x18cc5b9803d10fa) (w 0x34244adc6030c6a 0xb5c16c82db0fce 0x319409783a90592 0x1202552c17500ca)) (q (w 0x20c438382630162 0x156c38a864902a6 0x108c2b1856f0ae2 0x21fc17986110c1e) (w 0x19444185291002 0x1c540b681908163 0x237c0584191953e 0x216c4f086250eaa))) (q (q (w 0x2224153880110fe 0x2a9431c85050b4e 0x6444d182ff110e 0x1f9c4ad85291106) (w 0xb2416b82d905b6 0x1940ba812f0752 0x2c63c6899318ca 0x13a418d83351601)) (q (w 0x156429384ef09e2 0x18441e1856308c2 0x284c46f8ac10b96 0x23cc05887850f06) (w 0x2a942d386391112 0x268c17f810f110e 0x220429488830322 0xb6416d87e712b6))))) (q (q (q (q (w 0x4bc1d482c905ae 0x2c6632806502ea 0x184431283c30a15 0x1d443b6877d1582) (w 0x268c17f810f0162 0x220c2948aa50322 0x1f9c4ad86391112 0xb2416b82d905b6)) (q (w 0x194632812f0752 0x2c60ba88870b4e 0x2e8c268839f0a05 0x192432183510da6) (w 0x15bc2b885270ab2 0x183c23084230ac6 0x14a408782f30c22 0x131447986390a0a))) (q (q (w 0x237c2d385ef0c4a 0xa9c44389e10eaa 0xb6c3f3895b1112 0xea416482d705b2) (w 0x5d43c68c65025e 0x21fc40080651106 0x4c4534433590b6 0xcd417f828d0f92)) (q (w 0x1f9c4ad88890c72 0x319416482d705b6 0xea416c806502ea 0xfc5e24131825e) (w 0x158c2ad815303d6 0x4c43c28a130b96 0x18e4441852911ce 0xb6416d87e712b6)))) (q (q (q (w 0x4bc1d482c905ae 0x221c2d3806518ca 0x4c6058881902ea 0x65c26789750585) (w 0x54c1c381e70da6 0x1da42ad86250d2e 0x158c2b785ef0c92 0x2b042e5820113c2)) (q (w 0x206409887510efa 0x216c44385a70162 0x220c294880110fe 0x1f9c4ad8889054e) (w 0xb2416b82d905b6 0x5d4632812f0752 0x175c54f40b180ca 0x19444185290e2a))) (q (q (w 0x7a400381648263 0x374349400783ce 0x65c2c482c316c6 0x20643428697000e) (w 0x17bc321867f0262 0x30144d182810516 0x2c431b82e910fa 0x256c444880110fe)) (q (w 0xb5c16c82db0fce 0x319409783a90592 0x2f12058c06502ea 0x84440c87a900a2) (w 0x256c4438639040a 0xb5c16c82db0fce 0x5d4632812f0592 0x4c61d480b100ca))))))) (q (q (q (q (q (q (w 0x341219ac1b10ee9 0x19243b6842b0e7e 0x20640ff88f30bde 0x18dc174887d066a) (w 0x7ec17881310b7e 0x1f9c4ad88890162 0xb2416b82db05b2 0x21fc632812f0752)) (q (w 0x2c60ba80651002 0x1f22005c00b02c5 0x43c08c811f125e 0x156c2b18d0c825f) (w 0x79c2a38d188263 0x15c06f81a682c7 0x5b430b82711986 0xb9c5d088190e2a))) (q (q (w 0x220c294888117ca 0x2c4171884700ca 0xb9c0c8881882eb 0x194441852917ca) (w 0xcd62df81750162 0x175c2ea835f0675 0xb9c40c871502da 0x5d419a888717ca)) (q (w 0x14a403288830162 0xf447088d280cb 0x2c631a887d1216 0x1d0402d89170b21) (w 0x158c2e587510676 0x2ac20bac71502da 0x132c26c84d5079e 0x1c2455d8ac116a2)))) (q (q (q (w 0x1b043a089ad1426 0xb445e9850d0d7a 0x15a40d043358b4e 0x172c2c882d705b2) (w 0x1aec3a8874705fa 0xcd42d388f30c62 0x22142d381751106 0xf443e890b0162)) (q (w 0x200443f885b0c6a 0x952058c1df00ca 0x2ef42d285cb0bde 0x644441856511c2) (w 0x5d605888890b7e 0xd8426284b910f5 0x1c2428783ff094e 0x1d043c689ad1272))) (q (q (w 0x17bc3a887530e9e 0x5d444285a70b96 0x644441856500ca 0x2c605888890b7e) (w 0x16fc2e98bdf108d 0x18d443e890b007a 0x9f413d8cc482eb 0x1d1c60282fd0b22)) (q (w 0x21fc47986310d76 0x32d42d380651002 0x21f44858175110a 0x20c40ef8635007a) (w 0x166c0cb804882eb 0x15c42d2842311ee 0x189c31486110ade 0x26b446f85ef0c1e))))) (q (q (q (q (w 0x1aec35e86bf1206 0x174c470884705f2 0x20c42df880110b6 0x2fba024c1751112) (w 0x25142e5819d0bf2 0x284c2c88c530c4e 0x1af43608741135a 0xb444a18b6b0d76)) (q (w 0x15bc55842558b4e 0x12841c285f90746 0x2aec3138ac10b96 0x23cc4d68a130e12) (w 0x1aec35e86c10e82 0x316219ac5a705f2 0xd7e3a08591032e 0xea62d381a10b21))) (q (q (w 0x1d243538c1d04bd 0x220c2ad81530752 0x172c2b185650ae2 0xb643f3835f0ea2) (w 0xcd416482d705b6 0x22142d38255108e 0x200443f885b0092 0x222441881df00ca)) (q (w 0x2c40ba89a302ea 0x187c4fc82708093 0x301417e815304f2 0x260452b86bb03ce) (w 0x1943188b4511e6 0x96443e812f007a 0x20642d2859b032e 0x11d447d40b18c6a)))) (q (q (q (w 0x1aa45f186d10522 0xb5c16c86730286 0xbf41a583d50302 0x1aec2e585cd180a) (w 0x216c31888f31426 0xf4301880110fe 0x5d631a887d025e 0x50a058c2590162)) (q (w 0x1af44d68945174e 0x12063608a130402 0x1204423802f0ba1 0x65c2d18ca90376) (w 0x220c098815303ce 0x216c3608a131a06 0x20642df880110fe 0x88c60041319112))) (q (q (w 0xa343e485ef0bce 0x305409882f904f2 0x222403288e70f1a 0x181c31341318162) (w 0x2ef42d285cb0903 0x1aec3a8877d05f2 0x1a4405888890262 0x129e0938a688263)) (q (w 0x16fc05881310c71 0x318c43440b18092 0xacc0cb80c70d3e 0x2e6418e822f0cc6) (w 0x1ea43f381571106 0x30ec0908119108e 0x1a1435d865105fa 0x21f401e883111e6)))))) (q (q (q (q (q (w 0x54c67d8ca88263 0x55e5d2855b028a 0x179a098c6350261 0x55c2b185cb0c3e) (w 0x58c0ae825b1106 0x1a145a2869714ae 0x18d401e883100ca 0x20644428b730ea2)) (q (w 0x9f432186870b7e 0x21fc5b986bb180a 0xb6416b88311002 0x4c6442813105a2) (w 0x184c2e783490eb5 0x220c0ab85630c1e 0x65c0f3815d02aa 0x200442d85a50b36))) (q (q (w 0x237c41888190b7e 0x58e3608a130d7e 0x172c441856302ad 0x1b0450981631a06) (w 0x1f9a0abc8190b7e 0xb6c4238163894e 0xbe44a185038592 0x55e47381570a1b)) (q (w 0x151e307861f0b95 0x18e40ab86bb0a19 0x2c409888891346 0x2c602485bf110a) (w 0xf842ad806117ed 0xe8c2b1856f1106 0x2b042e58d030706 0x1b1450986d505fa)))) (q (q (q (w 0xa2c3c487850286 0x216c19a8627050e 0x169c032880110fe 0xd7c3f340618a0a) (w 0x17bc03082c905b6 0x34042c888470336 0x239c3a088f30e12 0x169c0ba888900ca)) (q (w 0x120419a406184b2 0x10541fb41318b4e 0x106c267887b02af 0x189426283870da2) (w 0x50c42387e70bde 0xb5c16882db05b2 0x172c100856f0262 0x1843a8877d1582))) (q (q (w 0x216c0ba88890c72 0x16fc032880110fe 0x2c42d380491032 0x109447d404984b2) (w 0x50c5f186d116c6 0x9ec16c83d507b2 0x30143c78ac104fa 0x211c35d87511876)) (q (w 0x32d45b9803d10fa 0x200443f885b0c6a 0xb6c0b140618b4e 0x140c19a41318592) (w 0x22244d1863904aa 0x200443f885b00c2 0x20c405885bf00ca 0x19fc00340498092))))) (q (q (q (q (w 0x6d44e040078c86 0x2c605187c880c3 0x2a9a0b1c5ef17f9 0xf7c43487a900aa) (w 0xc320bac3c3079e 0x1bdc2e78869079a 0x21ec20789f3121e 0x16bc262849f083e)) (q (w 0x26b450986270c52 0x21fc42d86bd0d82 0x9ca0cdc3ff1002 0x2c613c828d0162) (w 0x88c115819b05f2 0x17bc2f285e700fe 0x18d4444878d00ca 0x95616888f3007a))) (q (q (w 0xc3624f841f155d 0xb5c119c69b0465 0x16bc2d8830d145e 0x173c2e68c3d0ade) (w 0x237c35e89ad00fe 0xcd63608a130d7e 0xd24143828b11ed 0x183430785cb083a)) (q (w 0x18941c3830c86bf 0xcd41af856f0b82 0x1b044d688df1426 0xcd603f86bd0d7e) (w 0xf431a80b11111 0x4c6098803c86bf 0x88c19a835f05f1 0x216c2f785e50bce)))) (q (q (q (w 0x964032880110fe 0x4c401e86351112 0x1e344798255108e 0x4c40cd82f884ab) (w 0x179c423807f044e 0x1942f781630bca 0x268c01e86351112 0x1e34479803d0c6a)) (q (w 0x66e44282551062 0x66c12ac5850a61 0x137c497419b8092 0x173c1a4860c866b) (w 0x192419a89f30da6 0x28bc313838d0b62 0x200443f885b0bde 0xa3414387c9066b))) (q (q (w 0x18d4444828118c2 0xb443be876d0ea2 0x1aec4a18bd3021e 0x56c0f5435f8336) (w 0x50c0848645007e 0x17ac0cc80c700fa 0xb4411786631782 0x2d1452b86850d2e)) (q (w 0x4bc40c827b04fa 0xd7c01e887d1216 0x216c5e98943021e 0x1aec032880110fe) (w 0x10745f4435f8336 0x221468d887c8747 0x4c41d189f287c3 0x216c17c861105ae)))))))) (q (q (q (q (q (w 0x28ba1d1c0651002 0xb0c43d82c9099e 0x10540db86b9199a 0xe8c14389f30836) (w 0x216c2e685cf0b4a 0x1db43a886bb1002 0xd7c423819b0efa 0xe8e02488890bde)) (q (w 0x118429384c516c5 0x1844098810f0b82 0x222417c82ff0c1e 0xcd2098c3c30c6a) (w 0xa2c143810f05e6 0x16ec12c828d0f92 0x17bc1d181311346 0x1aec1f086351112))) (q (q (w 0x66c3be876d0ea2 0x954442835f108e 0x187462740498092 0x5d447f834d0b92) (w 0x68c43d86d30df2 0x295c26584d909aa 0x2d145c68a130d8a 0x216c1688cf90d0a)) (q (w 0x242c01e806510fe 0x81440c863510fa 0x2a42098c8850092 0x4c442381758366) (w 0x1ea4102881903f6 0x4c644280490422 0x338c3c685c31219 0x19441889a302c6)))) (q (q (q (w 0x87a0b1c8890bde 0x1f220cdc889182a 0x15940cd828d026a 0x17bc0b181911106) (w 0x1ea4102881903f6 0x18e444480490422 0x42209ac2d10b7e 0x4d4442419b80a2)) (q (w 0x14ba09ac8470262 0x81440c81fb153e 0x211c0b181350092 0x7ec0ba81310092) (w 0x8443d482051032 0x7d2098c8850092 0xb446624135836a 0x1d1c67e859105ae))) (q (q (w 0x169c5b986310d76 0x200443f8635007a 0x124107820500ca 0xfc44c841758262) (w 0xe943be88690e82 0x18e42f7874f0c4e 0x16fc03285a705a2 0x1ea4102881903f6)) (q (w 0x22242b280490422 0x644441813102ea 0x16fc02482051032 0x1d041d441a382ea) (w 0x189c10f877d050e 0x28a41d442558b4e 0x17bc12a82d705e2 0x82c032880110fe))))) (q (q (q (q (w 0x15940d1820f040a 0x20642df81911106 0x22240988049040a 0x58c02441a382ea) (w 0x211a0b1c1750346 0x8443d481631546 0x124102881903f6 0x58e26689cc8093)) (q (w 0x4c42c285310091 0x4c63a385908093 0x2e220bac4cb0a29 0xa0409741a386fe) (w 0x8ca097cbdf1542 0x179c14582d900fe 0x295c60282fd038e 0x23cc5a28bf10d76))) (q (q (w 0x194400887f17d2 0xba4097407f85d2 0x18cc444863710fa 0x4be4238049110e) (w 0x4bc61d82a700fd 0x22242f7863710fa 0x1fe02488870c66 0x313c0be81c91535)) (q (w 0x13540e382fb0c4e 0x1aec3be8a570996 0x17bc4798b4519be 0x194400887f1216) (w 0x222431b887d05d2 0x211c168807f0c66 0x90a097c049110e 0x179c627822b0de6)))) (q (q (q (w 0x337c52b84cb09aa 0x4bc40c85ef168a 0x200443f884705a2 0x18dc43e82e900ca) (w 0x12444386331112 0x294c24d412f80fe 0xba4479876d0c3e 0x21ec1fb87e68467)) (q (w 0x131426584dd07fe 0xba40328be919be 0x17bc31b887d025e 0x12444386331112) (w 0x183c0bf814284ab 0x11e43b68b6317c6 0xbc421588f30466 0x17bc12a82d705b2))) (w 0x1fc0fd812f1876 0xba4400887f10b6 0x18cc444863710fa 0x24c049110e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134342),(1,203543699398976242476939802418115188018589915515330574),(3,3367551376800435427685103380448792050972033058),(4,95663820357678),(5,10847144907794660253719),(8,14630510679),(10,36573216056065323367112729),(11,12987016787981905813536),(14,128104380170377),(30,1835103),(36,14362001470),(48,129206509232294),(49,13577348635934797389872),(50,14362107990),(55,62871485144761566481203340),(56,9150368735829206351897),(57,1490998),(61,1072111691360620170398830813226),(64,703177750965524787600633831443),(67,2028404386284037923462673126932486),(68,212523165492200682788326650029407069528578917757329434),(69,13652184952591946137682),(71,116560246309013),(88,7896030720144152641593),(89,10738704529),(90,554653358258817627955743113248),(91,126458401571015),(92,299615645461923308780518637593),(93,12416393279),(95,13893157024),(117,136351656615990),(118,118209782341786),(121,66498742218954119836795020),(122,4280068013498871275549),(129,84672664223889),(136,1666395640982986802),(152,1914089222441812010),(153,27808651550416138681237526),(154,129204428857486),(161,14905419600110310195234),(165,136351858401432),(171,8117553798412569632925),(176,10846928735012546469894),(177,29319919523412165599166493),(178,10847144912192706764806),(185,1035927981598785678),(186,12986944728738533343264),(193,127243279689435022388150280),(195,14429921343),(199,129207784546474),(200,9150666051479267631279),(205,96218006110353),(208,247605539200129040543652315170),(209,129208053096635),(210,1342130966965354539),(211,842269349196808334),(224,26599578134329822517215302),(226,4237642502641024136902981601790237691821367330),(227,1441218405373222944),(230,14020966698481713848352),(235,3394610784962370650134),(238,1067464173972308110),(256,13577348635934796931113),(265,2271877479334687806636249575604240),(271,4464634542775094181944),(278,93694038682141518159069203),(281,4888496505947908896461906078269472),(283,10738647055),(289,14315123789751940145186),(292,126034796609696959604080660),(299,1441184319505956881),(311,6863017558368784269462),(327,100949106390486919353589774),(329,8486484176836822155414),(336,492728548786953075409384194062),(338,227808473316528056540720521230),(341,15975159623998677270554),(347,3468267141473241481242),(349,118210050842766),(366,842273747780321437),(372,1974367),(373,144296673199045706213600313230392679481376),(390,2028476197083329784508317662986258),(404,100949106390483070995275783),(406,247614002861602096447494873094),(407,6937391252185562137352696987500616),(408,120960977649876),(413,1040455773099507878),(414,119857237205085),(415,13577312602188029493265),(423,104576031423286146071388186),(428,119861197545673),(430,128107534688406),(436,1486237360290627659),(437,120960977674453),(438,3724368744495445259213762556098501381221564482),(439,1540281106246066198),(453,3468267141473107181597),(455,8486511180284925698087),(457,15235342503),(458,123155772080189),(476,66801232180508277658476742),(499,1026937277300465809),(501,9150287705671201398812),(502,3514641),(506,1026944424327389329),(507,990912328639144093),(512,36573585135081780601651232),(516,247615514129579597174357114886),(518,247615513981987629636415406086),(519,12470404365078758055954),(531,31073828172354533782437102365253484558),(533,4464634535077439062072),(534,100952795824878851417890895),(536,16443400372),(538,15089945614031377539106),(542,1062978719843696715),(545,4464539955635027378231),(546,91277847263391892178780174),(559,119861197455510),(566,511804786775567017320404041085301027045410),(579,1121521666105204940),(580,1026940026482163865),(584,1585320400987529296),(585,1058469622188712090),(587,14698152078),(588,262473513392659557448776220706),(594,35062427833525951571165213),(595,123707676123293),(596,1040451375187288265),(601,28714054498908068703895574),(603,123709487784078),(625,100616052613262),(629,8855495625552529277082),(630,15772385499),(643,102815075901590),(645,1013424276105830489),(647,1711434386438447196),(662,194620672491619),(663,1884387),(664,1917155),(675,931042135182631542382517485616),(694,1842027227269890082),(697,13282160193960348811304),(698,13282196222757367775272),(699,13282196226605859799080),(701,1085494518957400233),(702,1121523315976249510),(703,1080992019110232232),(704,968375087236792473),(705,9150666051479267508390),(707,15052993577442286829634),(718,1062978720112394410),(729,12322934001327489499150),(730,14610325769466728251436),(734,131957301805228),(749,1085481321395085454),(765,1058470169796796586),(768,1117012564825276509),(773,111225640025567413313937456),(780,118207567044679),(790,4543804501660713809402361021595788),(792,28454928446),(797,1751936541212688390),(798,1035945575932575886),(799,1769950939722170374),(800,1787965338231652358),(801,14315123789751604543522),(802,1823994135250616326),(803,1842008533760098310),(804,15089887040847405711394),(805,206716307046456),(806,544985588596711449),(807,1445717609974202416),(808,3547451),(809,279806791112572900514021892156),(810,4280113056093288677446),(811,120410886193306),(813,1058448728514674830),(814,8412701696994047139994),(816,3468267142023601340458),(817,51681006338090),(818,3186971),(820,1026941125456904334),(821,3350811),(822,544987237864423480),(823,3514653),(824,3547421),(825,14499591230488700059682),(826,14647165183078376472610),(827,14499591248083033849922),(828,8412728729038447321295),(829,14462679751585358856270),(830,3505147116621345792022),(831,3186983),(833,3350823),(834,28991799358),(836,827009236169686802115452338255),(838,3350827),(839,2213825487468602064910),(842,20334755902),(843,3547439),(844,1121523865060548665),(846,3187043),(848,4464508416693538914333),(849,3449143),(850,4746593925704502560081979898282016),(851,3547447),(853,3350841),(854,128108541427911),(855,1008927826727501980),(856,837768498281513018),(857,203423812575353),(859,1062978719844098255),(866,3547457),(867,3187015),(868,247613398103517356855681761286),(869,3219795),(870,129207382007962),(871,12618036867212637823055),(872,14942313105852063088706),(873,15052993570294320398402),(875,120409074057386),(876,227808473500905415388657041430),(877,1540281106246066246),(878,1058472920455184591),(879,534854176828931903333271257224),(881,11812593819),(884,3481935),(885,3514703),(887,113810192122001),(888,122408203798455938494070850),(889,3187027),(890,1026938926232289433),(893,3383639),(895,240188780772735502629034262550),(897,3514711),(900,1630365194696540234),(901,123709353738286),(903,810743601982406719),(904,3514715),(906,1044962122311065775),(907,114363102478407),(908,8523377666084021330070),(909,100949254004974105169363023),(912,106696226868557072286023736),(914,1589832797848731696),(915,299616551934913580619765579808),(917,11584965139944509423645),(920,3023207),(921,986405979695833242),(922,3449191),(923,208915330334812),(928,3383659),(929,3416427),(931,3481963),(933,2434149150677748454006948261855266),(934,127008761258150),(935,36574286196933771651694654),(939,12617998506),(940,103915594293390),(941,299616854756740847033538379810),(943,104575551798932480008347677),(944,4169446102999400841278),(945,3449203),(949,11806195462790361382941),(952,102816753819802),(953,16617195862012337906097615151594356742),(956,16617155289764583561958767352223170594),(957,7895990143215137570841),(959,262473513614047507931055063074),(960,2454431560583041301546289728946210),(965,1040451924875935951),(966,3383667),(968,28186492990),(969,21542715454),(970,1080977166776803345),(971,16617317571325240029249762260622311458),(1120,95667176218673),(1121,12322934001327489499206),(1122,196819561537571),(1123,1026944424931295389),(1124,113813011112078),(1125,120410886234299),(1126,3383655),(1127,9150621011627119288416),(1128,9150621011629736509529),(1129,423372453860212768),(1130,9150666047626010296409),(1131,10738704526),(1132,968388282986971311),(1133,1589804757080735776),(1134,4169446097500903030832),(1135,3449209),(1137,3088753),(1138,11806425166162566578193),(1139,3383599),(1140,12215238719),(1141,13577312604388730871887),(1142,299616551934922590019721297952),(1143,299616551934922587820161171488),(1144,13872496542763753201752),(1145,27716730942),(1146,3800470677032324710438),(1147,279807395206457740615961870370),(1148,3579078226248215167005),(1149,3579091739248066805792),(1150,3468402267056396288026),(1151,3579091737048506679328),(1152,36574286196931022469922886),(1154,1441184319908610073),(1155,3481959),(1156,3948067154217207840806),(1160,100615380738099),(1161,74962256293719262832951494),(1162,8412692695292820635790),(1164,24763940926),(1165,91277699689437103546294314),(1166,103366643630123),(1167,11806425148020624842784),(1168,8855419025868775497821),(1169,28723363902),(1170,1080949679992578107),(1171,14905419600110645796898),(1172,12483739711),(1173,14832787611),(1174,114363101986891),(1176,91277847263391892245962766),(1177,102266259095598),(1178,12483674175),(1179,8356652372349728772538716555444256),(1180,1666395640982986834),(1181,1058459725644292241),(1182,123705125642382),(1183,118209782169742),(1184,1396182408629731366),(1185,175925820325936),(1187,36574175489444981777039408),(1188,8523413693780991590574),(1189,2629947),(1190,7490080713748104462364),(1191,255044362147287244147764895758),(1192,1026944424662892697),(1193,14056855885013754511392),(1194,118208238665881),(1195,118208238657678),(1196,1121523315238314134),(1198,113811198836890),(1199,9150566928848098377817),(1200,522476936980037682),(1201,1441184870067208224),(1202,3514721),(1203,117659421818943),(1204,3579078221850168655904),(1205,176479737184316),(1206,102816485294234),(1207,3383643),(1208,4169446095850024706065),(1209,3416379),(1211,74962256307231711116722374),(1212,819754099772031030),(1213,1040449725382910154),(1214,36574286196933221828493368),(1215,1441184319573041169),(1216,3481903),(1217,123154899664974),(1218,2170458015767001613512579800506382),(1219,101716571013289),(1220,11806425166162566520849),(1221,1657439569421631536),(1222,1026944424327389391),(1223,240186966904296145429062623246),(1225,3383607),(1226,36574286084318489246892064),(1227,28714017582901922745229334),(1228,121510666354899),(1229,3449175),(1230,3088727),(1231,3468267135425726169102),(1232,13355929156955920621615),(1234,1040432131183337622),(1235,1396148323769171990),(1236,9150593984536427307062),(1237,2892119),(1238,3416445),(1239,11142603614676092059695),(1240,18740564079055466381180954),(1241,1117015865104793657),(1242,2434136757675242939008448914014232),(1243,13892845722),(1244,13893066912),(1245,113811266068650),(1246,963869287847886934),(1247,14315123807345938333762),(1249,229255959691314),(1250,120960977592474),(1251,11745362074),(1252,1657452763561164848),(1253,12617998514),(1254,3579091739247529934880),(1255,120409073827982),(1256,1491007),(1257,4169432587251776462865),(1258,9597206574),(1259,11745312918),(1260,12550791318),(1261,8264979100320718872634),(1262,113811198787734),(1263,11584834534455804092442),(1265,18740564029514220541575182),(1266,1080993118353596618),(1267,3383631),(1268,2892111),(1269,3416411),(1270,129758144315567),(1271,3394610785512998879258),(1272,74962256293719262833090758),(1273,299615645683329272013247643682),(1274,257522661258232982507863982102),(1275,13960339654),(1277,1040432130981970062),(1278,7896143326083057901743),(1279,1035947767908458579),(1280,423372453054775325),(1281,1035930179346415677),(1282,102816082608270),(1283,95667981099054),(1284,13208413754460270542886),(1285,299615645461936815731579936785),(1286,1053965465020031072),(1287,12550799535),(1288,113812004274351),(1289,3481969),(1290,1116992766971658265),(1291,9150593984535890436142),(1292,123159933321309),(1293,129206173802669),(1294,131957301846188),(1295,1080987070167130256),(1296,206716306915384),(1297,4464621031426389377098),(1298,11806195461140489961489),(1299,120410080493651),(1301,86321998798998),(1302,118208037339289),(1303,208915330203708),(1304,1058448728716075162),(1305,123705327009934),(1306,13651113082135461191735),(1307,995399433578709153),(1308,1715905546915610656),(1309,4280058990355221512224),(1310,4280058990354952880157),(1311,8486484158686758821927),(1312,1670897591410032720),(1313,34156102430726847872761873),(1314,522468139813273650),(1315,1855549573910167608),(1316,100949253964441708053258310),(1317,4464634542775094444088),(1318,12550815914),(1319,1117012568180719711),(1320,247607957051759260403119570950),(1322,837748151007264784),(1323,3416435),(1324,13577312603838504894481),(1325,828762946816860199),(1326,4169446096401391386672),(1327,203417771982898),(1328,11437260581316170539030),(1329,18740564079058765385826326),(1330,136349642858551),(1331,203417772114002),(1332,12617998496),(1333,9150422825756194070571),(1334,13892796566),(1335,120409141239978),(1336,227056936435762),(1337,118209782309018),(1338,1085492868750647503),(1339,1040432681274695830),(1340,1035927977034801206),(1341,10334953487),(1342,13208332681418425950255),(1343,3121467),(1344,240188176162233725026115518486),(1345,819754099772031039),(1346,131957301944492),(1347,15772434587),(1348,100066027626524),(1349,127008962691278),(1350,15772434575),(1351,121510666248348),(1352,96768768688273),(1353,11806461176817576706080),(1354,13872496541113814548536),(1355,1666385743700254775),(1356,6899906535768877908119),(1358,96218677321870),(1359,127005875372207),(1361,102816149790865),(1364,8670983144970063831185),(1365,436900844592824345),(1366,7969714099905612644415),(1369,132502896590993),(1370,131953073455153),(1371,9150422813659485626426),(1372,131951059410991),(1373,1711429987989159996),(1374,1035946125889749142),(1375,1013428127551529110),(1376,1657386792460615728),(1377,1035928531555958934),(1378,1040449725315760270),(1379,1117024664621293736),(1380,13960339611),(1381,8412728729038447345864),(1382,1058469622188753101),(1383,11812593824),(1384,114363102478511),(1385,123709085106318),(1386,1080963428250878096),(1387,1026944424662982860),(1388,1026944424931451080),(1389,121506236194840),(1390,13872496542762007986201),(1391,1693419986183716889),(1392,2028466291749552967052931537059858),(1393,123709890445454),(1394,1053941280395296874),(1395,8486430115490425069607),(1396,7969961829225159319755),(1397,15101305039),(1398,1008923974476701785),(1399,96218408771726),(1400,15772016806),(1401,1914089222441615402),(1402,1117015863091470423),(1403,113813011087535),(1404,125908712800351),(1405,10738679953),(1406,981897980679020598),(1407,981897978665754648),(1408,119861130412127),(1409,125908444364895),(1410,2028448957264014187371642338213922),(1411,1053959974374162527),(1412,963883579619401744),(1413,36574286084318487367622681),(1414,1080981572138434655),(1415,3652689537967054798854),(1416,28714165183879959550361622),(1417,70428415458710187276583054),(1418,1080981022584717456),(1419,1117015867252736089),(1420,767592344011715148639780618262),(1421,8265123242997524987979),(1422,7896134288640320413774),(1423,15100756113),(1424,8634085116382599127127),(1425,11812593830),(1426,29622150978320222617223190),(1427,1121493625538412688),(1428,1080957378722119729),(1429,129206576603278),(1430,436899197137535038),(1431,2028466290842674116885172300431366),(1432,129206576603281),(1433,14765744338),(1434,1441185969377378333),(1435,916185040805901156987932467227),(1436,13355929156954645700650),(1437,29319698144468883111936022),(1438,31133197558862717653696526),(1439,134702725243050),(1440,299615645240557876847072182304),(1441,1558298803491651610),(1442,27918057534),(1443,29319845736440270149648410),(1444,1058460275534569670),(1445,84122707042446),(1446,120410483581070),(1447,120407261945998),(1448,13577312604388663763017),(1449,29319698112943136233275424),(1450,120407060521102),(1451,102815746965565),(1452,129205167079578),(1453,106389936675054051289276448),(1454,106389936675052950703570969),(1455,3579091737047298474013),(1456,3579091738698310991904),(1457,522476936711864382),(1458,4464508416693807546400),(1459,226507180834876),(1460,255044967790932804960025493521),(1462,12685066419),(1463,10335993889),(1464,1013427576117665943),(1466,129206173646957),(1467,299616552525281457371286798416),(1468,10335928353),(1469,3468267139824309649430),(1470,120960977207450),(1471,3579091739248066805785),(1472,1711434386438447164),(1473,13624410254),(1474,1711427238203187229),(1475,13577312603838975057999),(1477,118211594469465),(1479,13577312604388260962352),(1480,36574286196931022201487422),(1481,1058472368484507790),(1482,1670901989993283609),(1483,13208413754460270772294),(1484,1040455772025569454),(1485,842273197890289818),(1486,114363102134414),(1487,1044962122311065769),(1488,1121523315976364201),(1489,8560329705974331457736),(1490,8560329705972183711912),(1492,1085463728604979342),(1493,1080992019110232231),(1494,106389936675054051826204704),(1495,1441185969578901536),(1496,10257078785413855985670),(1497,7302553858654636807934968194465862),(1498,35062427860563494133268512),(1499,846820508149031752095234646038),(1500,120410617757883),(1501,123705595478158),(1502,15839617250),(1503,102266863665302),(1504,423371354281492506),(1505,118209178165311),(1506,123707608768654),(1507,114363102445743),(1508,120960977551547),(1509,100949106403997718168330257),(1510,29319698108436787558088721),(1511,1040450275608510671),(1512,36574286084318489246695449),(1513,175925820260384),(1514,11806425144171730042905),(1515,8855495625552529318092),(1516,109962371203209),(1517,436899197540089888),(1518,31133197558862717653696538),(1519,51681006321696),(1520,3468397761807837020182),(1521,14942313113000029519938),(1522,117659958689855),(1523,12617998369),(1524,522471439153643582),(1525,972895730301067417),(1526,2028456387322359838346025126608914),(1528,4464535438291236159520),(1529,2271889873848535090615370251567138),(1530,96218677100583),(1532,145657470096019569166547312004427082432546),(1533,3800439155134609088574),(1535,10738647067),(1536,101167352135833),(1537,120960976576539),(1539,2029358041783033077782),(1540,4464521927491884130321),(1541,1008921775722152029),(1542,1950092727538876448),(1543,837770698043064486),(1544,114363102478481),(1545,522469239996006460),(1547,940939013525264341033458032669),(1548,8855364996965891448886),(1549,120406858768467),(1551,14765744330),(1552,1711418441506193459),(1553,203421664575570),(1554,34155991687202664580775968),(1555,1612347497450889254),(1556,102816552403098),(1557,1396148323836420134),(1558,931039717331005828323848421448),(1559,129207382007965),(1560,118761685926041),(1561,8670996655768945770638),(1562,153825742750172195952898288667683769876514),(1563,11806353090426855424025),(1564,114363102486726),(1565,963873131104747553),(1567,111613048217754),(1568,7600761199081552486428),(1569,10738647183),(1570,1310870),(1571,1855517135095595040),(1572,15975159617400802197518),(1573,120960977158287),(1574,114363101438023),(1575,111838108835818465202454612),(1576,208914994790459),(1577,1630361895557636173),(1578,124834061396675728830546004),(1579,1085496717980950733),(1581,13208337187767973437478),(1582,129205234262173),(1583,103915862720668),(1584,1441218408795824169),(1585,113809990828177),(1587,103915862761628),(1588,851281496925184150),(1589,1044962122311327951),(1590,113810192154769),(1591,127008023118031),(1592,1035945575932321934),(1593,102816552444058),(1594,103366643802266),(1595,56524034363538295227605134),(1596,12550586510),(1597,279805582297415733729370046486),(1598,12550668430),(1599,11745362077),(1600,8412701699742960402574),(1601,100616052621465),(1602,1035927981598662798),(1603,1121496924475826326),(1604,1040455773166624934),(1605,4169446089802912104465),(1607,8523233532751855911081),(1608,14462490573459618586630),(1609,7674566195825435852936),(1610,14020642484390533234734),(1611,1035930181158944918),(1612,125908511481958),(1613,1058470170803388525),(1614,8855446083207178027152),(1615,8486331036854822174870),(1616,3468267135425726201894),(1617,8265069165717538734161),(1618,123706803404945),(1619,1860036679789371414),(1621,1116991675178483832),(1622,1058472370632253582),(1623,103371422700298189270614038),(1624,13355924648408021327914),(1625,968374537145204799),(1627,1666395640378908759),(1628,8412728729038313152669),(1629,20106601897586539520666268628722851846),(1630,16644874357),(1631,1116991675178483829),(1632,1121521114201645228),(1633,8412557571359201657000),(1634,247606446115881703097323814946),(1635,13872496542763753201720),(1637,1711429987989159965),(1639,68915671624569631903293594),(1640,2292159898610742275262896285294626),(1641,846779546028294310),(1642,12618117932005862875158),(1643,6774904233074746505169469876854798),(1645,13960339627),(1646,69823878640316744065187990),(1647,544987238132858940),(1648,1040449723772100783),(1650,3468343710914586329102),(1651,14832754783),(1652,123705259589656),(1653,96768767647783),(1654,14832771167),(1655,8633913996085943459883),(1656,1008905284121591904),(1657,1035926881885814886),(1658,111612242813098),(1659,9150620988537844391975),(1660,28454928443),(1663,11806425148020893278240),(1667,1711431634102132781),(1669,100616052613265),(1672,13872496542762075299913),(1674,11806461196059500052505),(1675,208915330334780),(1676,6126025544605040431963892701560870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518804 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe02480b117c9 0x2f94058c16d15e1 0x4be02482e71032 0x6cc097852f0bf5) (w 0xb9c40c82e3108e 0x2ec600412f8092 0x144c1118b1704ab 0x1e1c3c689650bce)) (q (w 0x14143178a2f0efa 0x333c10d8cf4854f 0x1d943a38595032e 0x12fc1ff83610bca) (w 0x21ec3f380dd07ee 0xa9c26284cb09ba 0x220431988890bde 0xb9c40c8be500ca))) (q (q (w 0x211c61d812f110a 0x21a210dc04905c6 0x5c1b083c315a2 0x1d044b287090a2a) (w 0x19455d877d0f0e 0x221417388190c5e 0xb8c4238c3b025e 0xa9e10d88870092)) (q (w 0x88c19ac1b1058d 0x1c243a287630bd6 0xfdc25f83ff06c2 0x137443d87e701ba) (w 0x221c15384c50996 0xb8c42380650436 0x221402482e71032 0x1fc4be421b825e)))) (q (q (q (w 0x6444b088830446 0x22242d385310bde 0x21f431b8635110e 0x206409788850436) (w 0x12403282e717ca 0x1fe0d88a4c80cb 0x31d2097c05703f1 0xb6c3f3821b81aa)) (q (w 0xb2402482e3108e 0x126024896700ca 0x16d2032c1690af9 0x4c467c41698cea) (w 0xaac34242a78b4e 0xd7e0fd89428557 0xe8e2db83750b3d 0xcfa1d2c0c70219))) (q (q (w 0xf443d443a98422 0x18ac2c584ae87c3 0x126e5f181428903 0x33420bac3df02e9) (w 0x13343af450387aa 0x15f633f86428a1b 0xef22dac2e313bd 0x2f022dbc8c9193a)) (q (w 0xb8c0b145bb845e 0x17061028bde82c7 0x15da2e1c3cb0aed 0x15de2a68551068e) (w 0x1746171819f0cc1 0xbe22e9c69d0a59 0x17cc2f345d58d76 0x175e39681430a5a))))) (q (q (q (q (w 0x32022fdc19903cd 0x181e2d18a8d005a 0x120a30bcbe3124d 0x167a241c6770e0a) (w 0x17aa30ec1cf03b2 0x64c5cf461f8a56 0x19861b083ba8327 0x1a5c17182371261)) (q (w 0x2d143a18594846f 0x59c60746758a56 0x93412982708cff 0x1a1e17188f2849b) (w 0x1f7a348c0a31465 0x319c16146938502 0x1a7e26588968d37 0x333a354c2031525))) (q (q (w 0xc742af46b981b2 0x11a41e888788dab 0xb8237bc5130a2a 0x1c1616082c703a2) (w 0x1c1e1818307089d 0x18a239fc20d05fd 0xb6c3f247498996 0x1da61928a7c8ecb)) (q (w 0xc7c23383cb1675 0x144c23487b8863f 0x31045d646f78dee 0x1bde37b84dd0fee) (w 0x1e543d383cf0f6d 0xf7c23488be8eeb 0x21aa3c7c5150a26 0x145c265879587a2)))) (q (q (q (w 0x132c60948818a26 0x238610a81f49193 0x240e5328a150f81 0x1efa36ac1530da9) (w 0xa240a1490b85ce 0x8640b381f6921b 0x243e10288d28433 0x267a48bc9190b9d)) (q (w 0x10c347492f82ba 0xa043d0468f8406 0xbec10189458f72 0x8145c7495b85fa) (w 0x259e1bf859e92c3 0x208a4bac2e71039 0x1b3e40d88170d9e 0x1c961e78725002d))) (q (q (w 0x1fd24bec4cb0f55 0xa2c2b6499185b6 0x14ec29b860c933f 0x54c13c82749347) (w 0x7b24e0c1eb05fe 0xe0c25749df832e 0x13245a289cd13d6 0xbec48f899093c3)) (q (w 0x28562b6858693f3 0x7b2514ca6b1179 0x8145f846958d2a 0x190433380ce949b) (w 0x12bc20684ac8ccf 0x464090879a881b 0x29ae5e588b894a7 0x1542549c15d18b5)))))) (q (q (q (q (q (w 0x169c43b4a9b864a 0x1a4c3fb4aa190ea 0x20bc14088788d27 0x25e41408caa954b) (w 0x278e17389e292f3 0x2a9e11784070bd5 0x4641c54aaf8a52 0x200c42e8b049563)) (q (w 0x21945824b6b911a 0x5c2582c80d115a 0x14ac47a41898312 0x76c2cd48f5864a) (w 0x130626284c096e7 0x542364c4030d91 0x331c42b41cf839e 0x22f25c4c85110aa))) (q (q (w 0x22ea5c6c857033e 0x16025c7c855033e 0x2ef236fc0a70dbe 0x14ac4d04b9f8a82) (w 0x2e9e08f87d69343 0x22da5d6c8af02a1 0x11f443c4bcb864a 0xf3c47f4be58f8e)) (q (w 0x2fde447815097df 0x1e625fec47d10ad 0xf443dc8c0188fa 0x2f96289851517ca) (w 0x1f0a602c7b102a1 0x13743f24bfd97fa 0x30562658be49827 0x1eaa60ec46b0fa5)))) (q (q (q (w 0x7aa61dc86b0086 0x22543d58c3b040e 0x1f5c08a87f49877 0x1ee45358888822b) (w 0x3dc21b808c94d7 0x27cc2e640f181e2 0x2a3465640f78b9e 0x25f44af8880987b)) (q (w 0x12a2440cbe5182a 0x27c44898ac70f16 0x151419c8c9918d6 0x2b1e0a38c8e8f17) (w 0x1edc3d185a71341 0x14fc2ac49a18f6a 0x316650e859e982b 0x291a62dc33908b9))) (q (q (w 0x2122523c56511e6 0x246419f49db93b6 0x159448b4207840e 0x22ec2f78110922f) (w 0x22dc5c088b48223 0x2e063f781509233 0x221a632c4dd1881 0x1fd2646c7d708d6)) (q (w 0x2212647c79b07be 0x34c4db4b219642 0x1f0c2358846993b 0x1eec23587e69953) (w 0x331e0258496996b 0x42a5c1c04b1705 0x215a664c04b0152 0x34c08340b5816a))))) (q (q (q (q (w 0x1ee40218878999b 0x760ca801c99b3 0xaca0cac0a91965 0xb8c15a42b385c6) (w 0xac617182b0856b 0x24c2395c2e30e55 0x1404147493185c6 0x292627f8a48851f)) (q (w 0x2ca286c4f70a19 0x13ec5ad40b3824a 0x5d627b817489f7 0x31a2512c2e71449) (w 0x14dc3a54b5b84a6 0x68609d81a08e97 0x5a2634c13b1989 0xc1c18641698a72))) (q (q (w 0x1aa617386a8861b 0x2932497c2ed125d 0xb8c15b4a4d85da 0x32ce27e8cd6856f) (w 0x21a5f8c2e517e1 0xb8c1554087827a 0x1e3e27c878e8557 0x305a37fc4f70dfd)) (q (w 0xb8c3524c1785c6 0xe2e171838a8d4b 0x1bda662c4ff19c9 0x4ec00144f989f2) (w 0x176e02d85da8007 0x247a37bc2e314c1 0x13fc1a7491f85ce 0x13f627e8b24869f)))) (q (q (q (w 0x103227bc4f71191 0x29ac43c440d89fe 0x298601587329193 0x44645f8111116d) (w 0x1e6a07ec0fd0575 0x542535c7ab099a 0x2a462241d383a6 0x335e2d3889e964b)) (q (w 0x13f2671c32510f1 0x2adc4234ce58a56 0x212426987e0956f 0x228c50c8cde99eb) (w 0x12c1fa8c9299f7 0xc944484c93963e 0xa3e1e9828e99fb 0x1ee445c8cd910f2))) (q (q (w 0x1c1e383885a9a03 0x340e44284710fa9 0x160a682c4cb0dfd 0x11a44254d0982da) (w 0x11c43eb4847908e 0x220c23887d29a1b 0x246616a89189a1f 0x32b20e2c1c50c1d)) (q (w 0x9046344d1380b6 0x1644313860f02f2 0x1d044d688df0a9a 0x1d443a98755119a) (w 0x169c29585ef0b96 0x20a441188250aca 0xcb23aac827103e 0xaea196c54d001e))))))) (q (q (q (q (q (q (w 0x15946794d1b80ae 0x34765d68cbf0c1e 0x246642889190fe1 0x19fa68fc3eb0fd5) (w 0x62c3c5467f828e 0x24c20c5cc6b1912 0x134c435478b8d2e 0x32ac2348cf09a43)) (q (w 0x11a44504cab937a 0x215a691c8bf110e 0x133444b4d25908e 0x21604282489a4f) (w 0x31661be8c591655 0x79a09ac04d0269 0x47c3e14d29840a 0x34b628286389a57))) (q (q (w 0x16741de81d91439 0x6d41be805b03ea 0x76605189d880b7 0x209a50ec0570215) (w 0x249c4694d2f85ce 0x23ec2c38be30ada 0x34ce0288b4a9a63 0x1d2269ac44d0091)) (q (w 0x320a4a9c4cb12a6 0x15c63b4d3781be 0x14140ec8b169a73 0x12c0864d3b9a36) (w 0x1ea45f087aa9a7b 0x11a422d804897c3 0x28c3dd4d3f88c2 0x8f46684d4181a6)))) (q (q (q (w 0x27845e083d9083a 0x58c28682fb11f6 0xb3c2668ab10196 0x248c38888f30d76) (w 0xc7469a416385c6 0xfcc38e83bf0df6 0x28c58b81370a26 0x164084810d0122)) (q (w 0x26ac36749e18a0a 0x141450b88190a26 0x28c08183e099a3 0x23ec2348b1710d2) (w 0x278466882e7139a 0x28c09b43e18a0a 0x6c44ec89c71566 0x278419e83e093c3))) (q (q (w 0x341440c43e18a0a 0xc7436d87c893c3 0xf0c51283bf051a 0x23fc5f086c51336) (w 0x278417386850f22 0x4340918091162e 0x2cc282805911ae 0xc941b38bcc93c3)) (q (w 0x209440c88170f3e 0x14141738823142e 0x2f860918c82979b 0x31de086803118ed) (w 0xf8402c863d13c2 0x2f345b049e19a5a 0x6c469c89d896c3 0x2c5c05989e116c2))))) (q (q (q (q (w 0x141469683e117c2 0x1c74653804893c3 0x30f408688810122 0x2cc29789e1151a) (w 0x34b41f08be1162e 0x1e4c51249e18a0a 0x85c5fb479385ce 0x15c5078a9d05ba)) (q (w 0x1e4c40d42178362 0x1f2c3d5828d042e 0xf840598be113c2 0xa4c55e42179a5a) (w 0x24fc05480590527 0x17aa10bc21707c3 0x187a4f0c13d027e 0x15ac698461f880e))) (q (q (w 0x19b40e3860d0516 0x1aec3c888df0bde 0x132c5404a2591e6 0x349408684070122) (w 0x24d407680570092 0x325a540c50505c6 0x24464b4b618152 0x248c381836f179b)) (q (w 0x2a045b0804908d2 0x2444eb4bf7842e 0x11a4491870306de 0xa2c39f4c3d8092) (w 0x2a040768c3c8e7f 0x1ff2540cbf7042e 0x2fde09d813d056e 0x254c177c2ef0e4d)))) (q (q (q (w 0x1e02393c5ef0996 0x71c30686270392 0x13542f782d117be 0x23cc3be876d0d76) (w 0xb8c47f88fb070e 0x2244401885d12a7 0x30f602484691092 0x71c66f84790c2d)) (q (w 0x1aec1688a2517be 0x2daa653c2e311e6 0x11cc23c84d90516 0x337c17d86270392) (w 0xb445ef8953038e 0x1aec401885d0bde 0x224417188f30efa 0x85e10b8a811092))) (q (q (w 0x254e53780310e65 0x1792540c37f0e65 0x2f841ff890b172a 0x2ed43ee84c507ee) (w 0x208c29585ef094a 0x31da252c2e7104a 0x12945b5c7330056 0x2ed610b89530592)) (q (w 0x1c1c44188011449 0x1d8c52f47078896 0xc416382230f22 0x131425e84bf07fe) (w 0x85c5da880191f6 0x2d5a441c2171502 0x346c49f84a50052 0x85a252c883042e)))))) (q (q (q (q (q (w 0x85c0d184a51002 0x10440c486de894b 0x2a45f08c3104ea 0xb9c4858a17030e) (w 0x297a0c4c4610a0a 0x88c26186df87fe 0x1d8c16182c10062 0xb1a400c2170f22)) (q (w 0x12fc1ff80311846 0x1df431484c5097a 0x182447987910ec6 0x1aec40082c905f6) (w 0x11f410b818911e6 0x17bc5224189894a 0x129469d81889003 0x1c0c5e687068313))) (q (q (w 0x23cc3b689a31246 0x10aa252c3ff1266 0x23ec1468d150c42 0x329a383c8f30d76) (w 0x1f0c3e987c50f7a 0x1db44d180a70e0e 0x24cc2528c9711e6 0x185a252c189126a)) (q (w 0x20244288bd3038e 0x131425284bc8c2f 0x85c0c4893511f6 0x214449c8852894b) (w 0x1c1e2f7862905a2 0x14d42958ca710a5 0x297c2f2813d0612 0xc2429a86169107)))) (q (q (q (w 0x17bc38385e51106 0x23cc3be86bb08f2 0x2ff230bc7910ec6 0x13140538cdf05a2) (w 0x185c1ff84bd1a7e 0x1cda30bc4690092 0x12fc2d284c50efa 0x185c1bf88f30b32)) (q (w 0x24d4499852f094a 0x1002252c2170312 0x1f0a177c5ef05de 0xffc5f085e5172a) (w 0x131426e84bd0fc2 0x214c2f7852b05de 0x234a30bc2e310a2 0x161c2b686491a0e))) (q (q (w 0xffc5f4813f0612 0x18344d184bd0696 0x1df426282870516 0x23ec47f866d0eda) (w 0x185e30b85ef11e6 0x1b32383c3d10f45 0xbbe17786cd898a 0x185c17786cd11f5)) (q (w 0x1220c4c2170312 0x12940c4846901da 0xd4c1ab80c28313 0x1e8c0488b688187) (w 0xbbe06f8188842f 0x268c42e8a251121 0xd4e479876d17b6 0xd4c2348b610091))))) (q (q (q (q (w 0xbbc49a893317ee 0x2f6a1a9c189018e 0xbbe1778c3d0e4e 0x176c1abc0a90525) (w 0x6241a982ef094b 0x129402442ef9a5a 0xd4c0c482ef08d2 0x6260c480e11a5a)) (q (w 0x18f2177c7950f55 0x1e621a9c02f004e 0x2bec252c121023e 0x43c083810f0146) (w 0x3502366c1890c2f 0x9c0858119023e 0x6263668189021e 0x2440518b1706dd))) (q (q (w 0x22244648059021a 0x266c37483e10a0a 0xb9c44b87910c62 0x2dfa1f0c1891052) (w 0x1fdc3ec8b17099a 0x12c0598129127e 0x20a417383e115f6 0xf860c488970a0a)) (q (w 0x2440518b171a09 0xf8407689d71112 0x62444b86170a0a 0x215c12b882887c3) (w 0x254c5398a6e8d9b 0x11341bd8ce28e4f 0x2c5c04888890e66 0x12c094810d127e)))) (q (q (q (w 0x1c0c10187b915f6 0x1c9c164892311a6 0x1ee239bc82905ce 0x102c31d46cd8d9a) (w 0x113422582430656 0x2444448ab1120a 0x24fc3fb87d9162e 0x12c0598129021a)) (q (w 0x1aec38186cd15f6 0x1cdc42b86871246 0x22c4433880f0a0a 0x20a417383e10c2e) (w 0x1b22366c1891172 0x112c19583230816 0x23ec3818387089a 0x215c171892311fe))) (q (q (w 0x22c4433880f16d6 0x2c5c04888891172 0x3b428289d70146 0xf8430b81890d9a) (w 0xbec48882b28647 0xaca1f0c6c30d6a 0x18bc4d846179296 0x1b26093810a8d6b)) (q (w 0x10ee21d84410ca9 0x1f82220c0e3127d 0x32ec309465585b6 0x1afc46688df0a96) (w 0x23941eb83dd0d76 0x18bc2b28211184a 0x4402443d7851a 0x224427f88728d9b)))))))) (q (q (q (q (q (q (q (w 0x225427f88768e6f 0x220e27f87aa8f2b 0x1f82464c53d173d 0x29b2482c62f147a) (w 0xddc25f494b81c2 0x24141688a3a9363 0x15941468c24920b 0x2a1c49f4a178c5e)) (q (w 0x1df40e24a25951a 0x1d143a088df0ea2 0x1594511870908ee 0x1cca0e2c52b0b4e) (w 0x139420a473381ca 0x1d1601e84c3097e 0x183418e83ff1715 0x1e3446f8b971272))) (q (q (w 0x14ac3be8783119a 0x2ba425c47838aca 0x29162958b968973 0x22cc3c1c7830a1d) (w 0x22bc4558a73997a 0x17bc3c14ae9914e 0x18bc14689048f07 0x288c6268900920b)) (q (w 0x24064558cbd0a56 0x22ac65e85a716ed 0x290449c4a238aca 0x3844e249398b4e) (w 0x2e605c87c6938b 0x21e2520c5010f8d 0x2da64448b618a02 0x2dae0708c4b0219)))) (q (q (q (w 0xdec3a24b778152 0x2a44a54b7f81c2 0x2e443c4b7f96fe 0x844024850110e6) (w 0x43408480a3021e 0x38458f8b09161a 0x1d1205ccb7f007a 0x38405c8b7f8056)) (q (w 0x5140a58c9e8173 0x325c561872718be 0x41c095812701da 0xf405c80a901c2) (w 0x1b3405cc03d0c6a 0x325c2928ad08297 0x24fc15d810b005e 0xf40a580a900b2))) (q (q (w 0x153c30c8a948297 0x237c35d88cd0aca 0xd5c58046198d7e 0xf431b80b90296) (w 0x52e07089b08173 0x1f1c3f285ef1615 0x49c024850110f2 0xf4317810f0256)) (q (w 0x1242388b60919b 0x4ac0248a41119a 0xddc5e448cd807a 0x211427f884886ef) (w 0x27c660a89f09363 0x2caa520cce71389 0x29043664a9580b2 0x1f9414680149483))))) (q (q (q (q (w 0x43c09581270f8e 0x56280803d0c5e 0x2c04585c0e116f9 0x2dfc5714b2b802a) (w 0x140443c8b2b01c2 0x2c0401e86350092 0x31bc05c4a419482 0x11444bb4b2b9482)) (q (w 0x2d8610285ca92ef 0x41c28f8b771481 0x290401e80a901c2 0x13fc1e987aa96ff) (w 0x205c27f881a9717 0x220e44187a6972b 0x30ec0218c090fc9 0x54c20b870b03d6))) (q (q (w 0x18bc29881910ab6 0x2a4291845b024e 0x1aec47382110172 0x1afc46f860f0ac6) (w 0x1e54096888311ca 0x4ac57f828d021e 0x290431a8a4f0bde 0x2e601e8b2b16fe)) (q (w 0x167c11a81db05c1 0x37c01582c70586 0x28920c8c2bb036e 0x2e40c88bbf0726) (w 0xf4093852308ba 0x2a46228a410152 0x13fc3f440b99482 0x18dc05c41918fca)))) (q (q (q (w 0x149401e40b9807a 0x311429280b891cf 0x2b1a05cc03d0152 0x2dfc36641938326) (w 0x18bc53140b98172 0x18bc51c86268d9b 0x28e61ff8b32944b 0x2b343b683ff14e1)) (q (w 0xf42308ad70c22 0x116c3c686de9483 0x1b3417d80910d76 0xb445208527021e) (w 0x17bc01e862f045e 0x288c45746cd8502 0x57425946df914e 0x1b742984a238502))) (q (q (w 0x22cc18d46dd8316 0x278a520c48d0916 0x1fdc41482db19ee 0x2f5c5744a638172) (w 0x1b74199852f0636 0x18d431b85190772 0xf427284e7098a 0x20ac1e98c8a8773)) (q (w 0x20fc417883d0f42 0x29c62e588be8dbb 0x3482350c62f0d41 0x2b1e2e6862b1716) (w 0x1b7a595c1170f31 0x1ec422883d313e2 0x2b5c59988af10e2 0x14c4230803d0296)))))) (q (q (q (q (q (w 0x52c5204b7f998e 0x2dfe5bf803d090a 0x6425cfc1130d41 0x220c5cf8bb58166) (w 0x18443bb86c51312 0x123c57f84610bde 0x2f3631b8795007a 0x29945bf8a4f007a)) (q (w 0x2e431b80730a46 0x2b5a5bfc03d091e 0x2dfc01e814b1192 0x2bfc1418bcc96ff) (w 0x2e45bf8afd149e 0x224a5bfc03d091e 0x2a842d384ff89fe 0x13fc43a4bcd8f2a))) (q (q (w 0xf428c8b7e89ff 0x2e4140807296ff 0x302608786a097ef 0x384111833510a9) (w 0x5ec41389411856 0x14ac2c485730d1e 0x1b44379873d189e 0x183c512838d137e)) (q (w 0x22ec3db85ef145e 0x10e443b8865115a 0x14b4627417b893a 0x289434e86f30b4e) (w 0x14dc3028565137e 0x169c2d7857390c6 0x5ec3258605144a 0x264c3c689ad11be)))) (q (q (q (w 0xb6c35d86bd0d7e 0x127421c862f166a 0x43c604847708fe 0x28920bdc03d025a) (w 0x169c16d85898bde 0x43c0bd87d50fae 0x193a0bdc03d0256 0x8444c4868f87a6)) (q (w 0x1f943cd87bb0fe6 0x3ec25e46f38fea 0x4b40bd86f2982b 0x18dc03981270256) (w 0x2fdc05c803d0a4e 0x12d4083417b96fe 0x1f440528c31096b 0x32f451d810f0226))) (q (q (w 0x13a418d87ef05b6 0x5ec26284e709ca 0x2dfc5fb803d0c5e 0x149c21b8aca82f7) (w 0x240c052812b0182 0x22cc05c803d04f2 0x2cd4108868e8183 0x4b445f87f70f72)) (q (w 0x149c31b810f024e 0x30456c803d0c5e 0x5ec43c88b3117a 0x1622060cb7f007a) (w 0x305422d417b821e 0xc6c29e8bbc886f 0xb6c0bd85a50296 0x149c21b841117ee))))) (q (q (q (q (w 0x16265bf80c1007a 0x1b3424980e30fc1 0x1cc2c487ef0636 0x10dc20881270172) (w 0x2dfc060803d0a4e 0x1394464831a8b13 0x30401e858909ce 0x52e0a5831a8183)) (q (w 0xf429384370822 0x3044598ad91166 0x212060cb7f007a 0x217440188f7044e) (w 0x11dc23f84d30ae2 0x17bc35086290c1e 0x237c35e89ad05b6 0xa043178b350d7e))) (q (q (w 0x284c56380b915fa 0x84435e86c1135a 0x2bfc44182db166a 0x4ac09687950322) (w 0x149c31b810f024e 0x2bf4140803d0c5e 0x3045bf8a4f0172 0x89e0528d32810b)) (q (w 0x294618892b020d 0x43c0898aff086f 0x64416d85ef1476 0xa0404284c5118e) (w 0x30457e8af9149e 0x2e401e862f16fe 0x2c0c56c814a810b 0x306042803d1602)))) (q (q (q (w 0x54060836b0a4d 0x2c0c5808ad90092 0x560428b69007a 0x1eca042c4710f8d) (w 0x46c3cd40c192e2 0x24430c414b8226 0x240c59a436b9446 0xf4317810f0256)) (q (w 0x159452544778172 0x26443f987f10b4e 0x18bc2f78a3b05b6 0x162605c88d889cf) (w 0xf5c0af8097180d 0x4b43e887b10422 0x14cc01e810f0256 0x1fc204bc0b91072))) (q (q (w 0x247a060c8910182 0x18dc0ae8ab906d6 0xdae01e80b900e6 0x22541ebc4d309cd) (w 0x23943cd46198fea 0x87c3bb82db0d8a 0x15942d385ef0c1e 0xf431b86190182)) (q (w 0x1fcc1eb88928183 0x30601e86370182 0x1fdc3dc8971117d 0x30410fc897117a) (w 0x4ac0968a6518de 0x18dc00a810f024e 0xf5e01e80b900e6 0x1fd43db81170c31))))))) (q (q (q (q (q (q (w 0xa040a580c08c33 0x87c347c0b900e6 0x2b6c5ce8a6500a6 0x1cc29388c7086e) (w 0x540c583d70172 0x87e298803d0c6e 0x30421bcb2b0f75 0x46c3eb40c18d1e)) (q (w 0x251c3e9468f8f6e 0x26843cf46a18faa 0x1a3c35089890f66 0xbfc17c82c9094e) (w 0x18dc3178ab50182 0x115448a40c1807a 0x115601e84850216 0x1db436287410181))) (q (q (w 0x18dc0c58a210eee 0x2e40398a650a62 0x46c4a740c1807a 0x1f643dc88b91052) (w 0x115401f80530182 0x1184247858914ca 0x54298818b043e 0xf405c80730c6e)) (q (w 0x142c48040c187ae 0x32644578c6f15d2 0x18dc1eb80c11166 0x1e6a060c015007a) (w 0x87e31785ef147a 0x30600a8a950181 0x3041ebcad91389 0x315222ac015007a)))) (q (q (q (w 0x32f43b684230a56 0x31ac68e8a731202 0x22bc5eb897915ca 0xc5c29f88b31932) (w 0x53c29e8149029a 0x127433d86cb0172 0x10e401e8505073e 0xf4060863708aa)) (q (w 0x5640c140c1802a 0xf5c01e40138026 0x3040248011002a 0x2e941bd8ad082b3) (w 0x12400880150172 0x14fc0a4853d0182 0x14ac21d418382b2 0x229c2b28cbd1202))) (q (q (w 0x22bc5eb88ab0306 0x56429e83171166 0x30431b80490022 0x12a200ac03d002a) (w 0xf400a8b010916 0xdac08d8afe8183 0x15c0838b95014a 0x2cc46b80d31106)) (q (w 0x1e54580851f151e 0x1d6a0acc03d0c6e 0x1ffc3078ac70026 0x26b446f8a1310b2) (w 0x1af435f86c11716 0x2cd416d89d30422 0x4b40c88aff1106 0x18bc08781270256))))) (q (q (q (q (w 0x159405c8afd007a 0x4c0ac85268027 0x18dc3ca80c10e6e 0x122c5278bf70682) (w 0x4e01e80151602 0x54024833313ed 0x12ca009c0130022 0x2e4420882919ee)) (q (w 0x5661088a5c8183 0x1ee20c1c991145d 0xea45504341843e 0x87c0c180630aca) (w 0x1b0450986bd135a 0x285a1b5c62f05fe 0x288c48c443b8422 0x2c441118755058e))) (q (q (w 0x1d340fc8b190182 0x1af40a98993135a 0x2ca417f84b30d76 0x3ec07f84bf0062) (w 0x49c087862f0122 0x18dc0958903025a 0xf428f80b900e6 0xf428f8b6b0a62)) (q (w 0x54009851f09da 0xdac48c40c1807a 0x2e644d682c714c6 0x265c22b86bd0446) (w 0x2ad4261811305fe 0x15c01580290de6 0x2b8c01f8531198e 0x2944818adb01c2)))) (q (q (q (w 0x1cc31b862f0122 0xf427484c50172 0xdae25a845a81f7 0x26b450985cb0305) (w 0x29c222ac6bd0d82 0xbfc36084551426 0x5bc2af85630296 0x167c2d285bd028a)) (q (w 0x2ad401484570a5e 0x271c57184c313ca 0x2b6c0708cc706fe 0xdac05280fb1206) (w 0x149c31b84c509d2 0xf4317848b0182 0x4c00a830f0172 0x1f9c28087e481f7))) (q (q (w 0xdae07d88cc82df 0x2b6c58480191925 0x2fdc51d8113022e 0x1314274816f05b6) (w 0xc4c188803d0c5e 0x17bc1b58013002a 0x12f200cc0fb16d2 0x110c42280e3082a)) (q (w 0x12403985010502 0x5418880b90032 0x6607d8b690026 0xf41df80ff157d) (w 0x3ee00a80190666 0x122c07d83b90a4d 0x640098015007a 0x5be16d8a2481f7)))))) (q (q (q (q (q (w 0x60c0a58989043d 0x2e7436289ad00a6 0x11c451087770ede 0x30407d80190092) (w 0xf427484c505d2 0x109c41441838026 0x38c084803f00ba 0x26c33e811310ae)) (q (w 0x222442088bf0fee 0x6405c89030306 0x13a417480c101f6 0x271456d8013007a) (w 0x149a009c0190026 0x304009895115d6 0x5418783130032 0x14044174013807a))) (q (q (w 0x1f2200ac0b91062 0x1ed200cc7c70a02 0x18d4009409b8752 0x3066768013807a) (w 0x10ea07dc62f1479 0x26220c1c0130786 0x299410fc2110c9e 0x4ac0968aff1106)) (q (w 0x2bf400983c3007a 0xf0c10f43338172 0x44c0b7421f8026 0x87c4418bb502df) (w 0xdae05c8afd0506 0xee60528c43096d 0xccc2f7836b15fe 0x293c580803d179a)))) (q (q (q (w 0x18d427f82e90f2a 0x60c45a4333807a 0xfbc30c88be8307 0x4c01e833307e2) (w 0x87c27388bc86d7 0x240c0a5836b0682 0xccc1f883ef0172 0x109e0568013007a)) (q (w 0x240c10f81831179 0x1e6a0c1c0b9015a 0x109c0c187ab09a6 0xfc4087812706d6) (w 0x240c009803d0666 0xdaa213c0b9015a 0x60a1b5c333193a 0x12840e241838236))) (q (q (w 0x1ebc2f787b30f06 0x1e743d287b50f56 0x62c1f881830f72 0xf419983ef0a62) (w 0x240c213836b0026 0xfbc298818b0172 0x2b4009803d0666 0x2b5c36f8a408307)) (q (w 0xf8c1e18461090a 0xf41f785310316 0x29944b841c58026 0x1f543e087990fae) (w 0x49c09587bb0f96 0xccc1f883ef0172 0xdaa213c013007a 0xccc1f788bf0502))))) (q (q (q (q (w 0x24e21b5c013007a 0x15942f78783093e 0x1f643e987cb0faa 0xfbc298818b0786) (w 0xccc0c18013007a 0x1bd41db84b68877 0x62c1f1836b0876 0x1cc00983ef0a62)) (q (w 0xf41998183084e 0x294062436b8172 0x5243e882a30036 0x60c213836b029e) (w 0xfa41f880b9038a 0x1241998013007a 0xf0c505401b8022 0xb6c3dd40c58026))) (q (q (w 0x1b1447282fd04fe 0xf0c3178ac10eba 0x6a0c1c2110026 0x4a00dc03d0c6a) (w 0x45c07d41c591ce 0x13a41fa87f50f6e 0x4c01e84c509ca 0x22fc14085ef1616)) (q (w 0x6c05c82e9107e 0x18dc45741c5838a 0x71601e81c50547 0x16bc2d384df0ae5) (w 0x30240bd8a2f0ade 0x43c00d849d0c96 0x4ac09386f305b6 0x5ee2df803d025a)))) (q (q (q (w 0x5ec45e81830f71 0x1aec3c6810f0dba 0x1afc46f86bd135a 0x2e448186f308ee) (w 0xf4096812b024e 0x2db4163417b8b7e 0x38c25f803114de 0x2e401e851d02f6)) (q (w 0x71421c801b0026 0x87c2f788bc82f7 0x52c379834101f6 0xd4437a8adb1206) (w 0x13942748ad907ea 0x2e401e84c5072e 0x7142df801b0026 0x60e585801a81f7))) (q (q (w 0x331a07dc17b01f6 0xfec01e817b825a 0x16fc07d8313062e 0x3ee00d8013038a) (w 0x71600986790079 0xc6c56b84110971 0x4c01e83e907c6 0x71607d801b038a)) (q (w 0xcce02e8c850211 0x14ac04b80c51042 0x22bc3d88c6b114e 0x14fc45988391156) (w 0xfbc1f881c50a7a 0x2e401e80fb073e 0xf431a84390026 0x31616d8158812f))))))))) (q (q (q (q (q (q (q (q (w 0x64532821f1611 0x5401e812b025a 0x2c3458380c10306 0x6c4e2809705d2) (w 0x5601e86350182 0x13843c6830d14bd 0x1aec049847f0a72 0x19f45cf816f120a)) (q (w 0x18bc0c88113166a 0x8bc2f782830022 0x664d880b915fa 0xe6c35a80c701e5) (w 0x2c541fd811b0422 0x1e5457f80131106 0x2cc01e81270c6e 0x4c168801906b2))) (q (q (w 0x2bfc1178a4f1602 0x26c405c8afd0182 0x2c2a00cc03d0c6a 0x6e009803d0a4a) (w 0x2c7a00cc0c10032 0x6dc2cf409381be 0x5418d83910732 0x4c580835915f2)) (q (w 0x25c0498b14812f 0x64009803d0c6e 0x2e45b68b58812f 0xf428e8a69002a) (w 0x25c00d80e30026 0x14bc54340198032 0x1641be8109158a 0x4c01e8525002a)))) (q (q (q (w 0x6e00c80110092 0x6c5eb853d07ad 0xfa41f783e3002a 0x66009803d0032) (w 0xf409583b91601 0x310c519401b8032 0x6401e80a50256 0x3841bf87448033)) (q (w 0x6e00d8019002a 0x271200cc0190091 0x445eb853d0cf2 0x6c1f183ef0032) (w 0x4600a8013007a 0xbe2009c14b086d 0x1f8200ac2d10c2e 0x23ca00cc7c30226))) (q (q (w 0x4843d5401b8022 0x25e09087b4807b 0x1fa205cc2e3175d 0x227a060c7cb0226) (w 0x46c3d64097812e 0x1a5207dc4a50f9a 0x194a0acc01102ba 0xa6c2c0416f8022)) (q (w 0x64666b88a08307 0x71643583cf1129 0xea210fc3670e11 0x45c3d542e98aca) (w 0xd0608c87e8861b 0x2e9a1a8c20505f1 0x14a410f4359879e 0x45c049879886d7))))) (q (q (q (q (w 0x2c7c0a540938226 0x24e04987bb01be 0x3121cbc2e719fd 0x5743d0439987a6) (w 0xffc150439b8f66 0xa86008845b08ba 0x20fa1dbc0d51459 0x1f421ebc8b702ba)) (q (w 0x2945a543f592aa 0x1fd408c88a087f7 0x10de00888fc884f 0x23b221dc5ef10f1) (w 0x4422344438022 0x11560088516888f 0x12ba23bc0110a25 0x44256447f8022))) (q (q (w 0x128600884aa893f 0x1442252c0110a29 0x4422644a98022 0x113e008844e889b) (w 0x12c2225c0110895 0x4422444ab8022 0x12b600889368893 0xec21d7c011075d)) (q (w 0x441d643b18022 0xece00883b2875b 0x23ea257c0111401 0x4433644b18022) (w 0x12d60088b7a8967 0x10aa07ac01101e9 0x443a7442b8022 0x12e60088684896f)))) (q (q (q (w 0x2d1226fc0110f21 0x4449144e58022 0x13fe008863089cf 0x305a15bc011056d) (w 0x4419445018022 0x142e00886888653 0x1a1a1b6c01106d9 0x4400445118022)) (q (w 0xcbe008832e8013 0x23fa289c01117bd 0x4433145158022 0x1476008875e8a2f) (w 0x242228fc0110ec1 0x445f445738022 0x185e00888ee8b13 0xe2a30cc0111555))) (q (q (w 0x444e6438b8022 0x18c60088b908c5f 0x24ca325c01116c5 0x4466f464f8022) (w 0x198e0088bc08ca7 0x290a336c01117e1 0x4467c46798022 0xa9e00882a68cf7)) (q (w 0x1742240c0110901 0x4446e45d18022 0x170600885c08cfb 0x19d2342c01111a5) (w 0x4465046758022 0x1a26008892e8d0f 0x2f92155c0110555 0x4455846958022)))))) (q (q (q (q (q (w 0x1ad60088a4c8d43 0x16ea365c011121d 0x4452345bb8022 0x81e00882068d9b) (w 0x2eda36ec01119f5 0x4444046df8022 0x1bd60088b5e8de7 0x622200c0110801)) (q (w 0x443c941898022 0x1d160088bee8e6f 0x245a3a7c0111681 0x440b147558022) (w 0x46008832282c7 0x1022191c71109cd 0x1c6c1d983c90082 0x22020c32506ce))) (q (q (w 0x1c0c22643c983ea 0x1c6e1ff844e8813 0x1d6e1b38cb31109 0x1b4a3afc3610941) (w 0x2223ac47508f6 0xbf41cb81fb153e 0x12941c685cc8ec3 0xf561ea871d0ea2)) (q (w 0x1dbe1e284c90949 0x9cc22d82510861 0x10c62628aba84a3 0x333a1aec35d0afd) (w 0x63433f457f81ba 0x5e60bc81e68eef 0x1d2a0f3c2851219 0x5e400347838302)))) (q (q (q (w 0x1b1434b89c0800f 0x946128861a82f3 0x50c13d82cb05f1 0x5540ad81990c8a) (w 0x1b1434b81eb03d2 0x108447b479185ca 0x139c4b284a88f27 0x37c5ac479588d2)) (q (w 0x200e4d684e48f3b 0x12e22eac01b0ba9 0xb9c36548318d8a 0x22060cf82b68d97) (w 0xec2127c24f0471 0x220e1e7845513d2 0x141a442c2db072d 0x132c2504507824e))) (q (q (w 0x23361e884a4918f 0x2b72218c2c90861 0x13a417048d3933a 0x7c663381f091bb) (w 0x3354469c5ef11a5 0x69c54e815091cb 0x38c53048e78362 0x23be1b382a491db)) (q (w 0x27421fec06707f9 0x125412848f3964a 0x23f6203843691f7 0x2247fc4070955) (w 0xa4638490183d6 0x24261178854920b 0x1ee2399c0310e65 0xfc1d2490d8406))))) (q (q (q (q (w 0x113a1d2cb3d17ba 0x1ccc0dc490f880e 0x1cce00d8c468373 0x212248ac407093d) (w 0x1645a6491783ae 0x212c3b587ea9233 0x23a647480089247 0x1d42495c76309bd)) (q (w 0xcba497c5cf0036 0x8442e6432f880e 0x1ccc509860a9267 0x6ac470460b89fe) (w 0x24de102873291c3 0x13923adc75b075d 0x251e20389399386 0x2aea4a7cc0d0971))) (q (q (w 0x2bcc27f49519006 0x262658a80f292e3 0x13fa4cbc4cb08ed 0x6c5b3499d8e8e) (w 0x4a463e49a18b4e 0x27061ef84a49363 0x29624e1c3cf08a9 0x5fc5f949cd8422)) (q (w 0x279637584e693a7 0x25c24f4c053077d 0x132c317497186ce 0x200e401862a93ef) (w 0x1292500c10f0d09 0x16ac3bc4a0b8786 0x18bc25885f50b5a 0x6c3be86290c56)))) (q (q (q (w 0x118c23386d28b57 0xf341e386d28ef3 0xf3626e862e878f 0x285e08b82cf0d09) (w 0x139a07ac5ef01e9 0x144a510c3250812 0xb444014a238422 0x28962f7864a9007)) (q (w 0x330c5d6825304e5 0x16aa0b3c167115e 0xffc2fb88a11816 0x4442f585e70c6a) (w 0x5fc13c82730446 0x1d8c362854d05f6 0x137c25c84af0e6a 0x203443288bb0a56))) (q (q (w 0xb2445b8153115a 0x32943db417f8fea 0x109e3fa8427022e 0xc94269840711dd) (w 0xfc4768877112a 0x346c08689dd110e 0x166c45d842702fe 0xb7c3fa80df0a5e)) (q (w 0x22dc0b381db03a2 0x59e06f8c7502da 0x7545d6417f84ea 0x59c12981f3130e) (w 0x6c4669817f0362 0xd9c1d2416782ce 0x1fc136812e82ff 0x139a03fc1b102ce))))))) (q (q (q (q (q (q (w 0x74622381678e06 0x215a0eac99d0b29 0x9e439942538502 0xe961c6816885bf) (w 0x109e3ce81b71735 0xada2d5c5ef0bcd 0x6d42d142b7845e 0xde430348ef86fa)) (q (w 0x7d40c2865a8c0f 0x6dc3ab41858366 0xf0c18e8b3a930f 0x12fc35784c2933b) (w 0x28f61e7867c8d5f 0x21d4439861f10d1 0x283444e486990d6 0x21f427e888a941b))) (q (q (w 0x290e23587989483 0x266c2588c1b0895 0x8145604a4789be 0x243e192890e9497) (w 0x206a526c1af0b3d 0x2064412882319ca 0x28844ff844a949f 0x25d4173877a94b3)) (q (w 0x2834520477b9216 0x297602c8a049483 0x298e18e844d0091 0xf0c28a8635195d) (w 0x137c4cd8a63077e 0x164084810f05ce 0x29740548a4f01be 0x298e111809104da)))) (q (q (q (w 0x2d82538c2e709cd 0x2282539c8a10322 0x14ac4ff4a8f991a 0x1242f4c5e70bd2) (w 0x2c8417384df0ec6 0xefc1e1851e93ff 0x17b430d85630d5a 0x1645908a8f13fe)) (q (w 0x88c31a82e708c2 0x2a431980a304d2 0x18d440e46ad94c6 0x1ab43df881908d6) (w 0x297405180a914c6 0x102453846ad84da 0xdc01a81368813 0x4dc34d806c806b))) (q (q (w 0x7606f801d0212 0x6b406f853f199d 0xd401983b5003a 0x14fc0a881ad0c6a) (w 0x1ab42b0855b1742 0x9b411a80590212 0x7629880df0146 0x1d8c4348a590091)) (q (w 0xb9c53884df0e06 0x2e1c5394033949e 0x17a201aca8f1642 0xd42b1861b0bda) (w 0x21a459084610092 0x137c00d87630ea2 0xcec019877b0012 0x28c05480910a62))))) (q (q (q (q (w 0x9a41368633003a 0x6c4097401d8446 0x76136801d0067 0x1a3c55a82e70d09) (w 0x18d400e4035904e 0x1dec08f8d04803b 0x1efc40c8009103a 0x3ea01bc81b0c6a)) (q (w 0x261c16486cb0c6a 0x1b2c0878afa825f 0xb2406f8037025e 0x2a3c1b74037930e) (w 0x29c401a8703163e 0xdc44a8827110e 0x2bc44c382c901be 0x18cc1368091003a))) (q (q (w 0x21da00ec0a30152 0x1b2c45b8a8f1442 0xb9c31a80490676 0x14c4051826d0122) (w 0x42408789530592 0x2a0431988cb14c2 0xd606f80a9003a 0x205c411846b18f5)) (q (w 0xcec40e88270f7e 0xd431a804903f2 0x298408488cb021e 0x2a044a985310572) (w 0x2a405180df003a 0x76319826d0122 0xbf201ac4cd0c5d 0x132c43540379322)))) (q (q (q (w 0x1dd465188a0825f 0x39406c8a188573 0x158616d879a876b 0x33222f4c1b30b35) (w 0xf4c1d8469b825a 0x1dd61a587828d5b 0x254e17180df1025 0x34124ffc0a314d9)) (q (w 0x1282527c9750ef6 0xdbc37e89eb125a 0x1c2c4c684070122 0x20a2496c4d31042) (w 0x1f7449684710c6a 0x232c40d8a4f024e 0x2443df82e31026 0x42408780a91032))) (q (q (w 0x27fc536881100b2 0xb94408881712a6 0x882409c2e71023 0x1223acc2bd0eb2) (w 0xd8404880a903ae 0x205e5e3831d15a2 0x24b6171863710a9 0x332c496863700fd)) (q (w 0x31c23f896f0efa 0x2b441b0881713ba 0x24b656489dc88ff 0x24640fc8a991091) (w 0x11fc496802f19b6 0x11fe568805d05c6 0x24b654a89191125 0x2a54429881713b1)))))) (q (q (q (q (q (w 0x11fe23f892d05c6 0x2a468981b513f5 0x174569881780ba 0x214c062885492a7) (w 0x9b43ac40c58f46 0x37c0d88a5d153a 0x3143acc9d91422 0x11fc1e183ef12a6)) (q (w 0x204c02e89d105c6 0x11fe02e8758818b 0x1bec024831d0e35 0x3b457b84bb0122) (w 0x3841bd894b0ea2 0x215467a82111582 0xfbc23f87a310a6 0x274440982e30786))) (q (q (w 0x18dc23f44bb898a 0x12ec48c884908ff 0x12ee40989d105c6 0x161440b8ad31259) (w 0x274406284d30976 0x316073881300ba 0x257446b80df0fc1 0x1f8225dc05d05c6)) (q (w 0xb8c25d812708fe 0x31640989d1018a 0x37c0d88a9914b9 0x2b4223fc81313a2) (w 0x212225dcaf7133a 0x32a425d837b1a0a 0x3ec23f884b0092 0xb8c04880a90146)))) (q (q (q (w 0x11fe062881313a2 0xd4a25dc0d313b9 0x12ec09b80bb14ee 0x12ee02e810b13ba) (w 0x122424a83e51a59 0x25bc24f83ff08b6 0x4dc1e184a50e3a 0x34c564884913b6)) (q (w 0x213c42584bb01c2 0x43c4ee80c705c6 0x11fc4ec805d0216 0x316062881313a2) (w 0xf9601689fb06a5 0x5b466d806703ed 0x2cfc48b447f93f6 0xb8c30d80491816))) (q (q (w 0x228446789f48977 0x2c5c008887d113a 0xc4c20981510976 0x27f418e80b70622) (w 0x19c0a9826b178e 0x7e45898ab3042a 0xd84018837b1376 0x257458f847f0c7a)) (q (w 0x2a405180b307ca 0x2de02e82190122 0x42c37180671591 0x17406280b713ba) (w 0x204a05bc9d11026 0xb8c05b884513b2 0xb8c5028844818b 0x2dc40981df13aa))))) (q (q (q (q (w 0x31406f81b11532 0x204c4e880b7108a 0xe441df40b785c6 0x286455d40c58782) (w 0xc4e2aa8baa84d7 0x11da1c8c01d04e9 0xe4413843e588d2 0x74e2a081d284e3)) (q (w 0x221c8c205171d 0xbb448d447f9022 0xa9615280b68977 0x2a022aac98f016d) (w 0xb8c3b5471b81c6 0x1dae1738d288eb3 0x1a82408c985016d 0x31ec05b46a185c6))) (q (q (w 0x126609d84989027 0x274a48dc2e3142d 0xb8c401492d8a6e 0x1c9e06f87269007) (w 0x256a473c0df11cd 0xb9c4fc495385ce 0x56171801492b7 0x5e21f0c2e307c1)) (q (w 0x4640b1417985ce 0x25761f88c1082c7 0x5620c4c6030311 0x15c473415985da) (w 0x26163018d2c91cf 0x224c7c0d71455 0xbfc48f81fb1376 0x274e2348442933b)))) (q (q (q (w 0x24b24eac0e50669 0xa0c22149dd83fa 0xec467e887a8507 0x7c07844438eb6) (w 0xc4e1aa831281e3 0x32d21aac0430f6d 0xa3a4fac515079a 0x80c3d6428f93ca)) (q (w 0x145463284b093cb 0x27fe695884a93f3 0x215a50bc5bd1779 0x25c2515c7c3051a) (w 0x222c436889f0322 0x293e108860a92e3 0x22fa129c2531055 0x22fa52cc83f0502))) (q (q (w 0xa0405c4a5d8e8a 0x298e0cf8cb094c3 0x111a32ac2d10ca9 0x5b40304a73864a) (w 0x56601f81589503 0x74e2cc81d30b45 0x12a254ecbcb10ed 0x1eb21acc47706b2)) (q (w 0x294e52987eb022e 0x215254fc03f0765 0xc141b64aab879e 0x29ca1b6c3ad070a) (w 0x2e5a1c2c9c31356 0x2d3a398c0630e62 0x2ad43424a738246 0x11541e585869563)))))))) (q (q (q (q (q (q (q (w 0x6f424c4abf88ee 0x2a413944998562 0xd240444ac184f2 0x2b1e2f789a08113) (w 0x22f2565c6a70971 0x159c4078867186a 0x173429b85650ad2 0xc945224ad38b9e)) (q (w 0x2b6616787e4948b 0xaaa56dc2031235 0x9fc3e54add833e 0x24ce1e9893295c7) (w 0x225445d861f116d 0x8142e64ae5910e 0x21ec522889095d3 0x152a43dc8971126))) (q (q (w 0x2974451432d865a 0xb3c1554a5d90f2 0x4843dc4aeb8196 0x13341774af39146) (w 0xbbe25885151882 0x2be63fb81250f71 0x190a57ec28d0f75 0x9ec13e82430bf6)) (q (w 0x8b604e822c8bf7 0xe0e1c183890b1d 0xe263ec8a65186d 0x2bfe3dd81190f99) (w 0x2bfc08f81130fd5 0x214c29588509603 0x29e653c883c9607 0x5ca583c4690a29)))) (q (q (q (w 0xb45594b0980ba 0x76c2d04b0b8336 0xfbc55c45a198be 0xdf457b4b0d87e2) (w 0x156430a89f09623 0x1e5626587948c2b 0x1452589c2d50ca5 0x220208ec3d1023a)) (q (w 0x17aa440c0c70446 0x2c661118b159256 0x228444f8a0d0e11 0x223465b887e9643) (w 0x1ed243fc53b0a6a 0x1cca30fc7b30c3e 0x7ec343488d956a 0x17044504b29832e))) (q (q (w 0x84448d4b2b9096 0x2bb65768bd0967b 0x23f24f6c37d13d9 0x31842364b3f818e) (w 0x147c3f94b418c4e 0x276400e82c6968b 0x9c450781ef01be 0xb9c54487e10fba)) (q (w 0x171440141ef85c6 0x222e2c5130c5e 0x19f43f94b4b926e 0x2d3e0b3844e969b) (w 0x1df43f08b571575 0x1fd42d3801b1006 0xdec5acca190c66 0x336c02787f3077a))))) (q (q (q (q (w 0xf0c6478b311592 0x7bc31a87eb0c66 0xdec5ac87f2809f 0x18d4017803106fa) (w 0x19541354b3183de 0x1343718a111902 0x8443be80090f36 0x19f400d81fb040a)) (q (w 0x18cc3fa86350fde 0x9ae598804f03de 0x18d40878c6d14a5 0x131425f833c9423) (w 0x2846508862f16b3 0x169430e8ae90791 0xb4013859f18b2 0x1fcc00d87511422))) (q (q (w 0x18d43f58b3104d6 0x13c0f786330fea 0x43c5c18a52809f 0x255e025895684d7) (w 0x43c08f8a5315fe 0x9ae31a826a9423 0x1f941e781ef0c5d 0x1fac31987f5009e)) (q (w 0xf22598c26b0c6a 0x19f41e4c1fb040a 0x2cc419e837f0fe6 0xf3c0f780310056) (w 0x18cc3fa804f0fca 0xcf2598c6350fd6 0x2d7e3f584c5183e 0x2cc65988b638c6a)))) (q (q (q (w 0x1f9c0848b3f0fd1 0x294c508804b198e 0xf3c598862f021e 0x1fac0f7804f0fca) (w 0x13e31987f50c6a 0xf0c0fd861d1699 0x8405e806b00d2 0xa7c084810b02a2)) (q (w 0x294c57f804b053a 0x1fac3f7810f023e 0x13c31987f50c6a 0x1f84551879a80d3) (w 0x2e40fd82110012 0x18cc3fa82ff12b6 0x323a035c04f04f2 0x12943f283c31822))) (q (q (w 0x1ac3618965002e 0x1fd431a87eb00d2 0xa5447340698c66 0x2a243f080bd8fba) (w 0x1fbc03482e305ce 0x2d0a034cb63009e 0x1e6a0f7c7e90646 0x1f944a68053139a)) (q (w 0xa761b0803f0b66 0x24400e82610fbd 0x1c14111829d021a 0x284c5a187e901c6) (w 0x1b044c989e712de 0x1fd431a87eb0d76 0xd8402782790c66 0x7ba035c06b00d2)))))) (q (q (q (q (q (w 0x1fac035877101c6 0x1a41b0804f0c6a 0xb9c05e8a8880d7 0x1a205ec04f0fde) (w 0x69c5a541ef84d6 0xc401582c305c2 0x1a413c86330fea 0x7bc03580c70ee2)) (q (w 0x253a035c04f017a 0x19543f082e304d6 0x13c13c806900d6 0x1fdc4d68d16809f) (w 0x1e6a034c5a7009e 0x1a43a98933163e 0x13c2df86390b4e 0x43c2714069805e))) (q (q (w 0xbe417e8afd0d26 0x1a12035c04f0fee 0xc401783c916f2 0x8d43ce40bd8056) (w 0x2a243f087dd11ce 0x1fcc05e82e305ce 0x22034c7ef00d2 0xbe40fd8205159e)) (q (w 0x12e44a786c5021e 0x164a05ec04f0d26 0x65c2d385c90742 0xf243f985651412) (w 0x5b402681350fe2 0x844591879b02a6 0x1d4402787f703f6 0x241c27287430036)))) (q (q (q (w 0x15c035404d89fe 0x2f425c86c5009a 0x167c2d28d16809b 0x1ec0cb819f0fe6) (w 0x1b143be82f904f2 0x2410284b90036 0x2f402787f7009a 0x34dc57e406980d2)) (q (w 0x1b2c362810f05f2 0x13c3fb82050972 0x1a603487e1017a 0x136034804d0011) (w 0x2c7c034c14715a9 0x1f7406f88e7141e 0x13417182e70fc2 0x16fc02787ef0c72))) (q (q (w 0x37c4b688e6809b 0x342c3dd406b8362 0x1ee087811f14a6 0x6c2d2875115d1) (w 0x6dc161802f0b3e 0xb2432a867d0fe6 0x2f610282e7009a 0x145203dc07b0fd5)) (q (w 0x69e10282e70c16 0x23c400380df1239 0x12e434b82590966 0x151a0f7c01b0eda) (w 0xf1c2b685710516 0x1d443b681ef083a 0x1fb42f789390036 0x13c3fb87e30fb6))))) (q (q (q (q (w 0xb5c16c820505ce 0x2f432a89cb0446 0x19b205ec04d0592 0x1f7c02787f717ce) (w 0xb241028655017a 0x1ac32a40bd809a 0x1fbc02680bd0fba 0x1f8403587dc809b)) (q (w 0x1f943f78668817b 0x131451241ef809a 0x169c0f78027097e 0x13405b804f0fee) (w 0x13142d28a2483df 0x9c01484bf0b3e 0x13405b804f0fee 0x1fbc33481ef0fe6))) (q (q (w 0x1fc20f7c04d0fca 0x16942ab85290e62 0x27b403088ef0792 0x2dc02787f7036a) (w 0x18618e804d0fca 0x9ae02680590fc9 0x13c3fb82050ea9 0xa1c16b82f8853b)) (q (w 0x2634586841b01ee 0x6c3f586bb0ea2 0x1fc456287e70f2a 0x1f8c3ed87ef053a) (w 0xef41e1804f0fee 0x1841088b4c81ef 0x1e543f583f10f36 0xf0c02787f70fce)))) (q (q (q (w 0xf0407b87dd077a 0x1f940f787e904d6 0x2d12030c04d016e 0xce43f8805b0aca) (w 0xf0c07b87dd00c2 0x1fa413583bd0782 0x16fc02787f703de 0x18602687e5016e)) (q (w 0x144c3428b570fc1 0xac01783c916f2 0x13405b80610062 0xb8c17380bc809b) (w 0x2bb43dd40618fde 0xb845ad80a90146 0x1fd42f786370592 0x18402787f7009a))) (q (q (w 0x1df41da8624817b 0x167c3c682c30b4a 0x14a429885e7036e 0x272c1118cc30af6) (w 0x1fac0c485ef017a 0x1fd402787f70c6e 0x167a05ec7ef009a 0x6b43ab40f78b72)) (q (w 0xed45ac40bd817a 0x1df405e82c9145e 0x1fd431b87eb0036 0x18402787f7009a) (w 0x1fd431b8b5e817b 0x13c3fb8653009a 0x2f605e865500c2 0x18402786530fed))))))) (q (q (q (q (q (w 0xb24161865483df 0xa1c27d849a84d7 0x253c38e81ff03fa 0xdec3f2801b0d0a) (w 0x2413581ef067a 0xbc018802b13f6 0x1f6c3f68189017a 0x1fac02787f70fc6)) (q (w 0x18402687f50c6e 0x1a4c030894e817b 0x1aba0f7c04f017a 0x19541bb83b5187e) (w 0x131419e81ef0592 0x1343fa86370fd6 0x1b4459c87e483df 0x7ec49383bd0466))) (q (q (w 0x18bc33687430786 0x12c4239847909ca 0xc40db80090fe6 0x1fb40cb81b10052) (w 0x1fac3fb87e30fb6 0x1a4c3ef80610c6e 0xb5c0f7804f017a 0x1d5c02687f50caa)) (q (w 0xbea119c6550592 0x2f4349823312d6 0x7bc02787f700c2 0x24436c87e080c3) (w 0x1fa450c80c701be 0x1f7c34981090216 0x1ec0258cc70fce 0x1840878a531422)))) (q (q (q (w 0x1343fa86370fd6 0x108c312404d809e 0x15b436985f90856 0x6c3be86bb05f2) (w 0x6c3a885cb0ade 0x1860878732809f 0x175a03dc1790971 0x2b7c3dd40bd847a)) (q (w 0x12c08241ef95fa 0x8f610887b48467 0x20a2135cc1d1139 0xa763ee87bf0c9a) (w 0x25bc2bc877d1929 0x134c0b784a1104e 0x20943ee8a0706ce 0xbe60b6833a853f))) (q (q (w 0xe7c17c818719c1 0xe7c19d4323816e 0x2c5c14e4377816e 0x5bc41386330c6e) (w 0x134c40c8407104a 0x1e740b7ca070fba 0x24d405d837704ce 0xed605b82e70646)) (q (w 0x261c0db8b731985 0xfc6410816b0f3a 0x954188808f0185 0x5bc5d185590146) (w 0xed41bb83f1053e 0x2dc1cf8819080e 0x23e1738323126a 0x1184246848f0539))))) (q (q (w 0xd9c40882a1103a 0xb9c3ee84d3016e 0x2092061c8f3021e 0x12c3cf80c307e2) (w 0x2a413a82bb007e 0xc8c49a808f030e 0xe4c22f408f85ce 0x30e0c380a904ea)) (w 0x1d9c50d87110ebd 0x337411185eb130e 0x16f84e6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979736741134342),(1,24846642993039092099235815724867576661325478240270),(3,3367551376800435435113348226649338853659590690),(4,11677450286),(5,10847144907794660253719),(8,1117019163707261025),(9,85772108693537),(10,265743167696273434),(11,12987016787981905813536),(12,837755302798901281),(13,3383358),(14,1121499123834839191),(25,12550791334),(26,3579078221850369851421),(27,96722920708948833243365408),(30,981863890114265121),(32,454635022720153215127120197213664087130129),(36,1753174),(38,1277980),(39,164715443125922526427241380262635662278690),(45,1080993118621917359),(48,88514847244336),(49,13577348635934797389872),(50,1121523315976298665),(52,131953543487632),(53,15302353071),(55,62871485144761566481203340),(56,9150368735829206351897),(57,1490998),(61,55313890549840965938708494),(63,1080966727188471920),(64,703177750965524787600633831443),(66,7600743172038122463310),(67,247607957310063223078939590662),(68,25942769225122153660669548427196984680334556897306),(69,13652184952591946137682),(71,8523413676185382248511),(73,1013412730965786657),(75,1053965467771551777),(77,111229809129352856005836879),(88,129208119910575),(89,1286289),(90,614085966194320428728758779936),(91,639039),(92,175925820325920),(93,12416393279),(94,549957784193475645477413794324276052295714),(95,13893157024),(96,981870490875019297),(97,1022436976610435135),(98,113813212414094),(117,136351656615990),(118,118209782341786),(120,56826155070416369027842191),(121,66498742218954119836795020),(122,544985588194304029),(123,1085496716369961130),(125,123155504037921),(126,968376736504094875),(129,84672664223889),(136,111834788980406327463247922),(138,8855139800492855271457),(142,3579064710501731868689),(151,981897974974750798),(152,1914089222441812010),(153,27808651550416138681237526),(154,129204428857489),(161,14905419600110310195234),(165,85771570913305),(171,8117553798412569632925),(172,644071375254183978),(176,10846928735012546469894),(177,279804675603064522010156875805),(178,10847144912192706764806),(179,2809918),(180,277331515939561726010775109666),(183,319903810988912879926015703495259361861714),(185,1035927981598785678),(186,12987016787981838319633),(188,130872972157180921396854798),(189,15101288593),(191,45338666302701163200045135),(193,1121514516997619865),(194,1058448728514699406),(195,14429921343),(196,126456119107681),(197,9150666051479267893455),(199,129207784546474),(200,1080992568462647392),(201,1040455771220271273),(202,118209782366271),(205,96218006110353),(208,30225285546890752019488808),(209,129208053096635),(210,1342130966965354539),(211,4464621025927287398432),(220,8634062632473886818475),(224,26599578134329822517215302),(226,8855419053355559501905),(227,1441218405373222944),(230,14020966698481713848352),(231,1026919682966642856),(232,396364601467912254),(233,1058470170803470504),(234,481939041164967978),(235,3394610784962370650134),(236,102816619552921),(238,1067464173972308110),(243,14905419602859089215513),(247,13872654188542457208860),(248,57128349699393020943892622),(256,13577348635934796931113),(259,4169432578454475628561),(265,2271877479334687806636249575604240),(267,30907613902407310180356840959578161184),(268,824254950418817166),(269,103366643802269),(271,13355951674954057736271),(275,118209245290641),(278,93694961032858202682998803),(281,87971266216081),(283,130872123606985967155937327),(286,1053921485226065969),(289,14315123789751940145186),(292,126034796609696959604080660),(294,103916131229862),(295,12483715221),(296,75264192533156596718952598),(297,1116994974383554617),(298,100617260572735),(299,1441184319505956881),(309,8486511163792654278743),(311,6863017558368784269462),(312,1121499123901980838),(321,299616551934913580619228512281),(327,34155954825249060804501518),(329,1035947775492735126),(337,15369773168),(338,27808651527893742229381134),(339,508965588342104106),(341,32989308600346),(344,1414163272303001642),(345,1414163272303001626),(346,1414163272302936090),(347,32439284351002),(348,1080987069696835665),(349,118210050842766),(366,842273747780321437),(367,101708986712096),(372,13577348635934461648913),(373,144296673199045706213600313230392679481376),(375,539804122564168675934457020448),(380,8523413693231168676015),(390,981863889644036125),(393,131957033328807),(399,3579060206902842753046),(401,1040455771018879039),(404,12322888955985366491143),(406,59485062437019639940397353020015870024),(407,846849518089044367295929499720),(408,120960977649876),(409,1035941725963935904),(410,102816284008602),(413,1040455773099507878),(414,119857237205085),(415,13577312602188029493265),(416,981870487184031777),(423,12765628834750780792858),(424,11806425148020893351983),(425,126458200187035),(426,8855085735304879267855),(427,1035947775492735159),(428,106394327247843223807918159),(430,8855486620552029077654),(431,175933739196472),(436,1486237360290627659),(437,13356465088610716835919),(438,55497419007054343473973257905663180870),(439,1540281106246066198),(443,1040455773099180095),(449,1630361895557537869),(450,279805582297415733729571758112),(452,792356584151810166637734625335),(453,32438814507037),(455,8486511180284925698087),(456,8855491099951259574315),(457,15235342503),(458,123155772080189),(459,1441214007192444960),(460,4169446096401324023825),(461,8486322008206566809616),(465,1085496717511073962),(466,277331515939638287204440408098),(468,1657386792259280913),(470,1504246261309063238),(471,1504246261309063182),(472,1504246261309030414),(473,1504245711217672206),(475,118210050629785),(476,123709487841433),(483,123314603015258981840576578),(484,765690009562366001),(486,436893148481060893),(490,15200626076826045120544),(491,8855473083357954695207),(496,129361814882669232803545114),(498,12987052816778924843040),(499,1026937277300465809),(501,9150287705671201398812),(502,3514641),(506,1031442522906509336),(507,990912328639144093),(509,118207768830094),(510,72543814259587258091184289),(512,4464548965585007378464),(516,396364600662417430),(518,7017961338679986557122570189225990),(519,12470404365078758055954),(531,129205167112346),(533,544999332492329016),(534,100952795824878851417890895),(536,1711489367120158827),(538,15089945614031377539106),(539,414381199000584218),(541,136353267228750),(542,1062978719843696715),(544,986406528444981390),(545,827014676889565655717609332750),(546,91277847263391892178780174),(547,1540279456911474758),(548,12617969311018801217558),(549,1540279456911474710),(550,1540279456911376406),(551,1540278906820018198),(554,1585320401054597152),(559,119861197455510),(566,511804786775567017320404041085301027045410),(570,123314123386405014953541657),(571,1585320401323098144),(575,11677581358),(576,940939005888303287318314573850),(577,2434136767347830231678982132613144),(579,1121521666105204940),(580,1026940026482163865),(584,1585320400987529296),(585,1058469622188712090),(587,14698152078),(588,52174349017582079009859655311515041832),(591,1558296054712647706),(592,1558296054712647754),(594,1585320401323032608),(595,123707676123293),(596,1585320401323098192),(597,1558295504352788506),(598,1020099166546597742856253079584),(599,34088081948701),(600,436899747295903776),(601,66526359568440),(602,279253966913945622),(603,4464634545524142047294),(604,3539006),(605,11142297321521979711530),(608,986403780672307293),(623,3440702),(625,100616052613262),(626,3407934),(627,3506238),(629,8855495625552529277082),(630,15772385499),(635,522470889196339260),(636,871584748658485019619367772192),(637,12987052816778052313120),(638,3615971714397513334806),(639,3473470),(640,14021083914119762370589),(641,18777373921608059924081185396179214370),(643,123707608768662),(645,100953275899619970961244239),(646,12765583798204147130397),(647,1711434386438447196),(648,3383355),(649,3959816224),(650,436897547735777312),(651,3959832618),(654,12765561280206010277917),(655,508965588744929342),(662,194620672491619),(663,1884387),(664,1917155),(682,29319698067898341047541774),(688,85771571142672),(694,1842027227269890082),(697,481941789675601958),(698,13282196222757367775272),(699,891425031574052344718489354278),(701,1085494518957400233),(702,10884029392041627942946),(703,68916852234211894783967389),(704,968375087236792473),(705,9150666051479267508390),(707,15052993577442286829634),(708,63778251751486),(718,1062978720112394410),(720,71032730740511821322862748),(725,203417772113970),(730,1414163272303042586),(731,72543814313632103021019278),(733,32989308706842),(734,131957301805228),(736,62126366777376),(737,891353100192605840606174502952),(738,4169401060403909713952),(744,481918149437308975),(745,213862125977699),(746,34088887451696),(749,132505044115611),(756,1062978719843836079),(765,64473683330875471024555292341729280034),(768,1117012564825276509),(771,1058471271926030543),(778,1080990919330308294),(779,36574286124865180886564896),(780,53330005327897),(783,916146359717779701518425276432),(790,4543804501660713809402361021595788),(791,436899746759032864),(792,4464634545523806371902),(797,1751936541212688390),(798,1035945575932575886),(799,1769950939722170374),(800,1787965338231652358),(801,14315123789751604543522),(802,1823994135250616326),(803,1842008533760098310),(804,15089887040847405711394),(805,63778922922046),(807,12483674158),(808,3547451),(809,66526628003900),(810,12483526717),(811,120410886193306),(813,1058448728514674830),(814,8412701696994047139994),(816,936862535235256395),(817,32989308665882),(818,3186971),(819,19949415999091713996111878),(821,3350811),(822,66524144861216),(823,3514653),(824,3547421),(825,14499591230488700059682),(826,481941789944037418),(827,14499591248083033849922),(828,4169446089253357748241),(829,3473467),(830,508965587134169136),(831,837770698043023529),(833,3350823),(834,34088887386144),(835,279249568330498086),(836,463901001410535438),(838,3350827),(839,1080947483117223969),(840,123707340300430),(841,1116992773615460380),(842,871584748658467005220858331168),(843,3547439),(844,1121523865060548665),(845,123709488029841),(846,3187043),(847,1117012562409168989),(848,53330273763357),(849,3449143),(850,579418203821350410166257311776),(851,3547447),(852,11806461172968749006865),(853,3350841),(854,12322933991431280402446),(856,837768498281513018),(857,203423812575353),(858,544997681010171936),(859,1062978719844098255),(860,8412557571358597644445),(866,3547457),(867,3187015),(868,123705595445390),(869,62126433886240),(870,4464621029226359275576),(871,846820508149536202532567310382),(872,14942313105852063088706),(873,15052993570294320398402),(874,127558851551271),(875,120409074057386),(877,1540281106246066246),(878,74961665939322517827600444),(879,103371644061157803948630038),(881,11812593819),(884,3481935),(885,3514703),(887,113810192122001),(888,122408203798455938494070850),(889,871584749101432061770966245408),(890,436897546527571997),(891,1396148323836420118),(893,3383639),(895,29319845736440270485192726),(897,3514711),(898,842272098311438490),(899,6862837367098044964922),(900,1630365194696540234),(901,123709353738286),(903,810743601982406719),(904,3514715),(906,1044962122311065775),(907,114363102478407),(908,8523377666084021330070),(909,129207314858171),(912,106696226868557072286023736),(914,34155991763780352463994912),(915,120409141239991),(917,1414180314733232157),(921,34088618950688),(922,3449191),(923,30789479956497),(927,11806461176816637050897),(928,3383659),(929,3416427),(930,4169401058206027333664),(931,3481963),(932,1711431636585504828),(933,297137347494716228791800496162),(934,127008761258150),(935,36574175444400737421295648),(938,4464621029225822404656),(940,1441184320109936669),(941,827014676889547573699134742542),(944,96722588789153246166351904),(945,3449203),(946,113260167282749),(948,108202661326189092844003375),(949,1360149213027319846),(951,12986944727088460570656),(952,102816753819802),(953,16617195862012337906097615151594356742),(954,297137347494756763937762803746),(955,837770147884556457),(956,123314123386405015691821122),(957,8265105211009849303103),(959,262473513614047507931055063074),(960,2454431560583041301546289728946210),(961,297137347494716231541116469282),(965,15975362285431414972430),(966,3383667),(967,871584749912597875665628561425),(968,71946493676244855658828510660783128590),(969,2373321731022415003854296943231010),(971,16617317571325240029249762260622311458),(974,15772115122),(1024,544986137950126130),(1025,7248511035),(1033,279805582297415733728296304662),(1035,1058459724167897239),(1048,2629694),(1059,8265105217604838694970),(1076,916146359718113035518801985586),(1085,7261716727097430492021553135042639),(1087,203424282624101),(1088,806229552631603247),(1089,34155733468823776454246414),(1090,1441214006319906845),(1094,8855220860884745650208),(1120,95667176218673),(1121,12322934001327489499206),(1122,196819561537571),(1123,1558298803491717194),(1124,1925349),(1125,120410886234299),(1126,12986944727638216015889),(1127,9150621011627119288416),(1128,9150621011629736509529),(1129,1544801198480490521),(1130,9150666047626010296409),(1131,10738704526),(1132,968388282986971311),(1133,1589804757080735776),(1134,8302030249096155398316),(1135,3449209),(1136,1058442131310518414),(1137,3088753),(1138,4464521941236316315670),(1140,12215238702),(1141,13577312604388730871887),(1142,120410886070415),(1145,14429716543),(1146,32342566095828767451004966),(1147,279807395206457740615961870370),(1148,3579078226248215167005),(1149,75264192528635954593996950),(1150,414381199336128538),(1151,1558295504688332826),(1152,11142617080943813640206),(1153,136351656902713),(1154,126458200187051),(1155,3481959),(1156,1080966172666945587),(1157,95667712679960),(1158,1116971880478548015),(1159,12618036867212570648598),(1160,100615380738099),(1161,74962256293719262832951494),(1162,1558296054712688666),(1163,539798075573630643529409052694),(1164,14698545359),(1165,32438814482449),(1167,1441214006924009504),(1168,8855419025868775497821),(1169,792349331851433204911765389344),(1170,1080949679992578107),(1171,14905419600110645796898),(1172,12483739711),(1173,3039294),(1174,277330306866150144393750085666),(1175,508963937866727472),(1176,11142315338119512449038),(1177,1657386792527716369),(1178,12483674175),(1179,508940846511808544),(1180,63777177845810),(1181,1058459725644292241),(1182,123705125642382),(1183,118209782169742),(1184,1396182408629731366),(1185,175925820325936),(1186,1116992772810154000),(1187,522467590393020466),(1188,8523413693780991590574),(1189,14698537110),(1191,34088887451680),(1192,508965587939475516),(1193,96723215973965194959642656),(1194,118208238665881),(1195,118208238657681),(1196,1121523315238314134),(1197,11806997156850347401248),(1198,123708951314577),(1199,9150566928848098377817),(1200,13577312604388260962351),(1201,1441184870067208224),(1202,3514721),(1203,129758144454826),(1204,3579078221850168655904),(1206,102816485294234),(1207,3383643),(1208,594281949282553230755086450730),(1209,3416379),(1210,123156980039743),(1211,5030631863655155117828756913938632),(1212,9150404814659709632569),(1213,1040449725382910154),(1214,981863890114289680),(1215,1441184319573041169),(1216,3481903),(1217,123154899664974),(1218,16107118689),(1219,15772123323),(1220,39881302521181481559271841915175305356),(1221,1657439569421631536),(1222,1026944424327389391),(1223,120407060586646),(1224,131951865233469),(1225,3383607),(1226,36574286084318489246892064),(1227,1585320401255989280),(1228,121510666354899),(1229,3449175),(1230,96721703286890912952025120),(1231,15089981642829000548386),(1232,522479686363103292),(1233,206716307021912),(1234,1040432131183337622),(1235,1396148323769171990),(1236,9150593984536427307062),(1237,2892119),(1238,3416445),(1239,11142603614676092059695),(1240,102814606041230),(1241,1117015865104793657),(1242,2434136757675242939008448914014232),(1243,13892845722),(1244,13893066912),(1245,113811266068650),(1246,963869287847886934),(1247,14315123807345938333762),(1248,12987016787981905428497),(1249,12987016787981637378080),(1250,14765744335),(1251,11745362074),(1252,1657452763561164848),(1253,12617998514),(1254,1657386792460754961),(1255,120409073827982),(1256,1491007),(1257,36574286124867380379582496),(1258,120409074057391),(1259,11745312918),(1260,12550791318),(1261,8265123232005697019962),(1262,277330306866150144393750110242),(1263,11142603570144864419854),(1264,24830951459),(1265,2213825487468333629454),(1266,1008885487811043375),(1267,3383631),(1268,114363102445713),(1269,3416411),(1270,129758144356527),(1271,3394610785512998879258),(1272,9150666051479267909830),(1273,299615645683329272013247643682),(1274,64683287418134133270364192),(1275,436899197003218976),(1276,62265435742876078438858784),(1277,1040432130981970062),(1278,7896143326083057901743),(1279,1008908581313396769),(1280,88514847277104),(1281,1035930179346415677),(1282,102816082608270),(1283,95667981099054),(1284,13208413754460270542886),(1285,1585381974309830688),(1286,1053968771675086944),(1287,12550799535),(1289,3481969),(1290,247617327739620402908436430882),(1291,1080993118353457324),(1292,123159933321309),(1293,129206173802669),(1294,11745362070),(1295,1080987070167130256),(1296,3800425643785434152982),(1297,62126366654481),(1298,66527701991486),(1299,120410080493651),(1300,9150639005139001606187),(1301,1116994972370288697),(1302,118208037339289),(1303,208915330203708),(1304,1058448728716075162),(1305,123705327009934),(1306,13651113082135461191735),(1307,995399433578709153),(1308,14765744211),(1309,4280058990355221512224),(1310,4169446099150103363632),(1311,8486484158686758821927),(1312,4746653367380451796788584267530262),(1313,5608458770086332391440),(1314,108203325476540737525571663),(1315,542264284430116438528821035030),(1316,12322906976431257542726),(1317,1657386792460615727),(1318,1062978718233223341),(1319,36574175408367542355623953),(1320,247607957051759260403119570950),(1321,123155772473377),(1322,837748151007264784),(1323,3416435),(1324,1117024661197946937),(1325,828762946816860199),(1326,614090803299794646622169186336),(1327,203417771982898),(1328,1441218405171912736),(1329,109411734719758510718410799),(1330,136349642858551),(1331,203417772114002),(1332,12617998496),(1333,8043483056850581823504),(1334,13892796566),(1335,120409141239978),(1336,3506223),(1337,120407060586638),(1338,1085492868750647503),(1339,1040432681274695830),(1340,1053968768856514614),(1341,10334953487),(1342,13208332681418425950255),(1343,3121467),(1344,1058472919918108847),(1345,819754099772031039),(1346,131957301944492),(1347,15772434587),(1349,127008962691278),(1350,15772434575),(1351,8855446079355061403737),(1352,96768768688273),(1353,108202698242195238399959087),(1354,15772287183),(1355,1666385743700254775),(1356,6899906535768877908119),(1357,13208332681419566997542),(1358,8855473096552094556231),(1359,1504280895925338182),(1360,1080992567254687822),(1362,1117005969499996217),(1363,13651032017342168522807),(1364,8670983144970063831185),(1365,8855274878243026100282),(1366,7969714099905612644415),(1367,13651612981694099316791),(1368,8855220860884745682976),(1369,132502896590993),(1370,131953073455153),(1371,9150548933144977547322),(1372,131951059410991),(1373,1711429987989159996),(1374,1035946125889749142),(1375,1010265461218782103974638534688),(1376,118209782366265),(1377,1035928531555958934),(1378,1040449725315760270),(1379,544997684499955772),(1380,13960339611),(1381,2547774),(1382,1058469622188753101),(1384,114363102478511),(1385,61149518423077930108209971155012288556),(1387,1026944424662982860),(1388,927827290380279867),(1389,32438747373585),(1390,481918149437284378),(1391,1693419986183716889),(1392,2028466291749552967052931537059858),(1393,981868287690743863),(1394,916148173254470455447329308722),(1395,8486430115490425069607),(1396,1657386792527724591),(1397,50031738830877),(1398,4543789635498434097595233125793817),(1399,96218408771726),(1400,15772016806),(1401,1117015862554853409),(1402,1117015863091470423),(1403,113813011087535),(1404,1116981226327212048),(1405,10738679953),(1406,702645112874147868),(1407,1008892088638775320),(1408,123155772538913),(1409,1053968769124950074),(1410,594245071879327059109264850984),(1411,4464548962835691454496),(1412,1035941725963935914),(1413,132502896509073),(1415,3652689537967054798854),(1416,129206509420719),(1417,544986136607940637),(1418,53881573195826),(1419,1117015867252736089),(1420,98412868026430),(1421,8265123242997524987979),(1422,7896134288640320413774),(1423,15100756113),(1424,109416642166248092570746954),(1425,11812593830),(1426,14429905056),(1427,1121493625538412688),(1428,797231146449887270),(1429,8855446063958139985952),(1430,436899197137535038),(1431,2028466290842674116885172300431366),(1433,14765744338),(1434,1441185969377378333),(1435,916185040805901156987932467227),(1437,29319698144468883111936022),(1438,62126366629905),(1440,34714856862287804649764918347452339216382394007586),(1441,1558298803491651610),(1443,29319845736440270149648410),(1444,1058460275534569670),(1447,391858252256100374),(1448,13577312604388663763017),(1449,29319698112943136233275424),(1450,120407060521102),(1452,909812896971366493),(1454,106389936675052950703570969),(1456,1657386792527921199),(1458,4464508416693807546400),(1463,10335993889),(1464,1013427576117665943),(1466,129206173646957),(1467,120960977658039),(1468,10335928353),(1470,120960977207450),(1472,810742502202245148),(1473,13624410257),(1474,1711427238203187229),(1475,13577312603838975057999),(1476,931005871798895159290219675704),(1478,9150639005135377129515),(1479,8855491099955487432747),(1481,1058472368484507790),(1483,13208413754460270772294),(1484,1040455772025569454),(1488,1121523315976364201),(1490,8560329705972183711912),(1491,1080947480969617441),(1492,1085463728604979342),(1496,10257078785413855985670),(1497,7302553858654636807934968194465862),(1500,120410617757883),(1501,123705595478158),(1502,15839617250),(1503,102266863665302),(1505,118209178165311),(1506,123707608768654),(1508,120960977551547),(1511,1040450275608510671),(1513,175925820260384),(1514,11806425144171730042905),(1515,8855495625552529318092),(1516,109962371203209),(1517,436899197540089888),(1520,100615851294873),(1521,14942313113000029519938),(1525,972895730301067417),(1526,2028456387322359838346025126608914),(1530,96218677100583),(1532,145657470096019569166547312004427082432546),(1533,3800439155134609088574),(1534,9150422813660022513722),(1535,10738647067),(1536,5608458783281008812048),(1537,120960976576539),(1538,810742502202146832),(1543,837770698043064486),(1545,927827291655610446),(1548,8855364996965891448886),(1551,14765744330),(1552,1711418441506193459),(1555,1612347497450889254),(1556,102816552403098),(1557,1396148323836420134),(1558,931039717331005828323848421448),(1559,129207382007965),(1560,118761685926041),(1561,8670996655768945770638),(1564,114363102486726),(1572,15975159617400802197518),(1576,208914994790459),(1577,1630361895557636173),(1579,1085496717980950733),(1581,1040450275608486038),(1582,129205234262173),(1583,103915862720668),(1585,113809990828177),(1588,30225396254380090710122536),(1589,1044962122311327951),(1590,113810192154769),(1591,127008023118031),(1592,1035945575932321934),(1593,102816552444058),(1594,103366643802266),(1596,12550586510),(1598,12550668430),(1599,11745362077),(1600,8412701699742960402574),(1601,100616052621465),(1603,1121496924475826326),(1604,1040455773166624934),(1606,8855401009271242760281),(1608,14462490573459618586630),(1610,14020642484390533234734),(1611,1035930181158944918),(1613,1058470170803388525),(1614,13892845725),(1618,123706803404945),(1620,7896044216647773003834),(1621,74961665921321318558793817),(1622,1058472370632253582),(1623,103371422700298189270614038),(1624,13355924648408021327914),(1628,8412728729038313152669),(1630,16644874357),(1631,1116991675178483829),(1632,1121521114201645228),(1633,8412557571359201657000),(1634,3357663246472329019406),(1635,14698152081),(1636,118209782218897),(1638,10738704534),(1642,12618117932005862875158),(1644,9150512881256066572303),(1645,13960339627),(1646,69823878640316744065187990),(1652,123705259589656),(1653,96768767647783),(1655,8633913996085943459883),(1656,1008905284121591904),(1657,1035926881885814886),(1658,981886983817895994),(1659,9150620988537844391975),(1664,6774938895399978805198602399047727),(1665,8634040080387332194393),(1668,74962256293718160435437736),(1670,8855121769051915493463),(1671,8486466127797655748697),(1672,13872496542762075299913),(1674,11806461196059500052505),(1676,6126025544605040431963892701560870),(1677,118210050842799),(1679,9150593952648576835612),(1681,9150666047630171045977),(1682,9150593984536695742522),(1683,9150566911255912357917),(1686,16644964449),(1687,131953073193023),(1689,96217536315537),(1691,102816619430041),(1694,10335994001),(1695,945838393240854617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2518804 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99e49a82670f39 0x20a42d28a4d1981 0x128456f862b06c2 0x1e34388876d0efa) (w 0x9dc11185eb0ece 0x9e405d87bf04ce 0x281c29e852902de 0x101c29887dd09a6)) (q (w 0x23c49a80c31032 0x13f20b7c2e7093a 0x1e74111801d00e2 0x5bc04880a30f7e) (w 0x127449a80c31032 0x23c298852905ce 0x1cc04785310162 0x14c4191407185ca))) (q (q (w 0x199a047c16d15e2 0x1bfc5a380950132 0x6b435c4095880e 0x61c0548cdd028a) (w 0x25d43bd80948163 0x41c0878127012b 0x1fe440a80e705c6 0x24d406a8be10f7e)) (q (w 0x252061c2e71032 0x1efc3fc881505c6 0x239204ac2e71032 0x25431a8829051a) (w 0x46c17388190f7e 0x30c04880b30f3e 0x3545f087bf0162 0xb9c0478821126a)))) (q (q (q (w 0x2564e8807101ce 0x2f145f0801f01e5 0x207406a81270e16 0x23c058c2e7126a) (w 0x274404a84c50996 0x32a410b407180e2 0x2f844eb80b3021e 0x3b402480b7138e)) (q (w 0xb8c02b8bbb1096 0xb8c428892901a6 0x44520409580e2 0x9b400e8af1162e) (w 0x275c16380910446 0x15c0d88bc517c2 0x2544e88d1b01aa 0x4ca04ac071093a))) (q (q (w 0x66a099c2a514f6 0x4ac641416f825a 0x1cd410f8bb2842f 0x1b94373873d0e86) (w 0x11bc23883b30da2 0x14ac086817f007e 0x101c09984cf09a2 0x5fe05b8367064a)) (q (w 0x7c20ebc32503ad 0x37c63a82c704da 0x276404a80570362 0xc9448b41f193a2) (w 0x127404880a90092 0x99e1718929016e 0x28cc14ec6351455 0x1a94362884b0602))))) (q (q (q (q (w 0xd3c0fd821d0e26 0x15c4eb80c70dc6 0x195417180b7073e 0x33d442882670b0a) (w 0x2540f8849d05c6 0x1c405b8367021e 0x4b400b884a843b 0xe643c387a312ca)) (q (w 0x2dc10e88551576 0x12741718cf50fc2 0x43c04a81f10caa 0x16c41428a50843b) (w 0x20419483010ad2 0xf4c108833f1266 0x4b409587a30f86 0x284c4b280171096))) (q (q (w 0x1e1c362867113ce 0x2dc3c4877d0f0a 0xb8c421884d0ffa 0x17fc0a14267821e) (w 0xa7e2b385690da6 0x1d7436281e70601 0x1914323829f0752 0x2041948211016e)) (q (w 0x2dc1e9866f0dd6 0x1b0c14e83008103 0x1e8c3e182110102 0x21343fe812d0256) (w 0x16bc08782e31086 0x99c314862b0b62 0x15a412289b48103 0xcfc05683010aca)))) (q (q (q (w 0x2dc3d181370422 0xb8c42687fd05ca 0x1e4c25041e7821e 0x1c941b085670ad2) (w 0x4d40da81fb0b3a 0x238410c86b10476 0x25bc50981e700a2 0x1ca438e87230d8a)) (q (w 0x16c4040884b002e 0x99c31586290b4a 0x24a40388851016e 0x33d43f088430ffa) (w 0x43c04a8655093a 0xb8c0f8821d10a6 0x18cc2f788568103 0x7c4040885505c6))) (q (q (w 0x4ac55b41e785c6 0x212c46687a28433 0x876087812b0252 0x2d7411dc6371095) (w 0xb8c3e18cf510ae 0x1e1c4b2821d0c66 0x20442a81e70c52 0xb8c67a80b7021e)) (q (w 0x2540f88655093a 0x3a4057844e8103 0x1c4c38686711336 0x31c20389ef093e) (w 0x1f8400c87c3138e 0x25432a849d19ea 0x2045928049064a 0x1c40f888511252)))))) (q (q (q (q (q (w 0x952057c0b705c6 0x27bc2308aad049e 0x2ffc0518b250092 0x12419280af0146) (w 0x24a467a8081164a 0x127404a81f110a2 0x20603880b705c6 0xb9c49a8d3711d1)) (q (w 0x2af440c40958102 0x2dc1cf83ff080e 0xc8401f83b0815f 0x31c0648b2f021a) (w 0x17d4057849f0942 0x25bc4d683290c52 0x129438e871f13ce 0x4a44ba879f07a2))) (q (q (w 0x28c04a810f0256 0x1c441188e9016e 0x134c50387f9103e 0x25604082e70fba) (w 0xb8447a89871049 0x5c414981451032 0x9d4111823502a6 0xe7c24e80af04e6)) (q (w 0xb9c41188e9016e 0x326c31540af926a 0x1bf441289ad036e 0x4cc227836106ce) (w 0x2f0c40c8325080e 0x24d441180b70122 0xb9c3ee84d3140e 0x326038852f0102)))) (q (q (q (w 0x209401485a1130d 0x101c099817f06c2 0x2b0c0c38819064a 0x14bc064810d015e) (w 0x1c441188e9016e 0x134c40a881f126a 0xb9c3ee80950f7e 0x20449a80df0102)) (q (w 0xe7c1ab8818812b 0x2be17388e9016e 0x23a426284cb0161 0x2c604a82e70102) (w 0x1e74164801d1929 0xd9c4d6882518ba 0x24422781d70dfa 0xb9c411832511d2))) (q (q (w 0x2540578407016e 0x12740388081126a 0x10e405880c30162 0x2044748095015e) (w 0x1c624e82e700e2 0x169c2c885e10a2d 0xb444d0867b0e8e 0xd2c5fc408185c6)) (q (w 0x172c13e83870102 0x19ec50989430cfa 0x268421484b90d8a 0x169c40182e305a2) (w 0x21e40c58048812b 0x16342ef83ad088e 0x1132058c7030dd6 0x103c32283b1000a))))) (q (q (q (q (w 0x1c24251807d06d2 0x159c45c80b10bd6 0x203c3698347069a 0x1c0c37588b110ce) (w 0x295c33d874709ce 0x268421485bf09ca 0x169c40182e305a2 0x2c637c86e110ae)) (q (w 0xc2c629852b0e95 0x19ec3a385c70162 0x215c2d384351006 0x83c407820b0286) (w 0x26ec43c40b19162 0x14c4058851f078e 0x240cb822f0b6a 0x7ec1028081086a))) (q (q (w 0x22c4433880f012a 0x268421484b90ca2 0x169c40182e305a2 0x2dba040c857117a) (w 0x198c058c091018e 0x9ec11280b904c2 0x12e435386c50102 0x20642b82d105c6)) (q (w 0x65c0fd805703e9 0x65c54840c39452 0x66c1718a008193 0x31c3dc80c903f6) (w 0x3265148857055a 0x1fdc0908bbb1145 0x15c171891b0d0a 0x31c51480c90186)))) (q (q (q (w 0x28b2061c857055a 0xf2c36940c981ae 0x11d42588515098e 0x3a627389650ede) (w 0x4ce0ff82890e65 0xf344a7866f0111 0x5fe26e84e70dea 0xf320ebc28d0171)) (q (w 0x92c4d241e7879e 0x8760518a7683e3 0x253a01ac1190069 0x10d42b689a1048a) (w 0x916140894e844b 0x5b40c4424b8ada 0x2bdc1c985a2849f 0x99e1f18b4884ab))) (q (q (w 0x3741fb849312ed 0x1022144c48d0916 0x3c4084429d88e2 0xa7e55c893081e3) (w 0x65c25f84310585 0x169c384859106c2 0xa962f786308543 0xdc44bd87d30fb2)) (q (w 0x12343e88ad708c2 0x2e5a156c7c7016e 0x2dc27f89070e2e 0x12143e887c7131a) (w 0x22170c48d0fb2 0x2b4c0fd81e103e6 0x65c0e181530686 0x7542a68b970b1e))))))) (q (q (q (q (q (q (w 0x1d444838747065a 0x13fc2f985f106c2 0x159431882e10036 0x1f4c29586370fae) (w 0x1f6423084390f9e 0x2dc56b8381091a 0x62a0f9c7d50fa2 0x7cc24685310c6e)) (q (w 0xab43eb41f38f8e 0x1f1c4c681f30c6e 0x124a0f9c4850fa2 0x1c43e187cb01c6) (w 0x1f642f7863105c6 0x1f4c3e88ad708c2 0x22a156cce9091a 0x27cc32184050d3a))) (q (q (w 0x1b4a045c5ef0396 0x22c51284cf0ada 0x1f3c3e287bd0482 0x15bc0c084df0ec6) (w 0x27cc36880bc8117 0x18a431384cf0b62 0x1f3c3e287bd0116 0x1d8c00d877d0bde)) (q (w 0x22e2b7818109be 0x11442f2852913e1 0x22c3e58acd07fe 0x137c3b687630c1a) (w 0x11842f784b30036 0x16143e88ad70702 0x12343ec82ad0a8a 0x23ca045c6370fae)))) (q (q (q (w 0x22e04580bd8a46 0x13fc18e86e91491 0xab62df83d31226 0x13fc156874706d5) (w 0x1f0c1688ac6855b 0xc7454f806e85c3 0x1d1c10f85290c2a 0xec27f83670dd2)) (q (w 0x134c512403b8fae 0xab43cc406f8b4e 0x122c03787bb0076 0x12343ec87d115ae) (w 0x148c29080bd03e6 0x22c3ea86370fae 0x2b5c14482e08077 0x2f424687d90fa2))) (q (q (w 0x1f5431b87d70a32 0xee01d87cb0116 0xec02682db158d 0x1f6405e86370fae) (w 0xee04587d5091a 0x1f5c23080bd0549 0xec3e9848d0fb2 0x346c485403b8c6e)) (q (w 0xb8c17287c30f82 0x1ae3e8806a80df 0xa4045c0a91851 0x2f606f8109020e) (w 0x30a40bc86ed0a15 0x16401487c707a6 0x37c102803f01fe 0x19e43eb40ff821e))))) (q (q (q (q (w 0x1a1a0f9c06f0c6e 0x1f1c56287d302ba 0xc40db87d503e6 0xaec3e08c29032e) (w 0x2c7c3cc80bd01fe 0x1ac3df820501be 0x1bc31b87d70076 0x1eec108838a80d7)) (q (w 0x1f5c0b78bbb0f32 0x2f603587c30c6e 0x1f5c05e85c10f7d 0x2de403587c30c6e) (w 0x1eec16785ba817b 0x1f0405e80c701a6 0x147205ec06b0f86 0x25fc35d896f09a6))) (q (q (w 0xffc3e587bb0422 0x116c07080d30f32 0x2f4054893f0d36 0x18dc3eb806b0f86) (w 0x5e4376406b8076 0x2a4083850b021e 0x7ac36a86ac817b 0x24bc4c086e90ac6)) (q (w 0x1f0434487d309fe 0x1efc55a83d3017a 0x15c01387990f8e 0x1ac01f804b00b2) (w 0x1bc31b87d70076 0x30ac67582b08077 0x1ae11786a70ca2 0x1be26384c9137d)))) (q (q (q (w 0x3fe07d80b315fd 0x8bc61581e10561 0x87e17a82f703e7 0x8bc15b8c031271) (w 0xa9637683b08513 0x101c3e58471112d 0x1982156c44d089e 0x3844e342bb863a)) (q (w 0xc06028810c85c3 0x11da185c637117d 0x1df461043219a7e 0xc8e00d8663086e) (w 0x214c4228a3d10a9 0xcfe2f78588865b 0x16bc3254347880e 0x2b841d7434b89a2))) (q (q (w 0x8bc13d8498869f 0x10c573436782fa 0xd5443b43698736 0xdae460890086ab) (w 0x50c2ba81c30975 0xe341a686d10e7a 0x284c4c08ae90b9e 0x8144588867101e)) (q (w 0xdc649288548387 0x2254449819f0ed5 0x233c1d4438d9092 0x25cc280884a8727) (w 0x1c427289ad13d6 0x1c444543b39116 0xf1e69388a2876b 0x2c821e5c3b50db9)))))) (q (q (q (q (q (w 0x9fc4a743e39636 0x1016230861a87e3 0x31ca122c2e50489 0xad2204c0df01da) (w 0x32c26982d50902 0x103e02b8b92856b 0x2bfa20dc0d313ad 0x8bc00a441d8076)) (q (w 0x66c37180c703f6 0x6420e814b04fe 0x31fc052810f0812 0x560878a1d021e) (w 0x26ea0a5cacb1855 0x107602e8ac50062 0x215a218cacb04c5 0x24421844358c66))) (q (q (w 0x1ccc0fd86e313ae 0x62218c15305ca 0x42c63f80a50296 0x15c2048431021e) (w 0x271a0a5c15305ca 0x7e40fd802d00c2 0xb9402b814b1646 0x52e481873280c3)) (q (w 0x43c49482d10d09 0x9fc3e180ed138e 0x1844eb80a50812 0x2c8c0fc81fb005a) (w 0x8bc565826502a6 0x24413f87c300ae 0x10240548929014a 0x10c611784b4805b)))) (q (q (q (w 0x4c2016c02d00c1 0x21d4030c4ff0a56 0x225a098c0b710e6 0x189a21bc88b08d2) (w 0x206a228c2b114fe 0x2122237c00900e2 0x1fda240c2e300e2 0x309a245c8a30a1a)) (q (w 0xe34327448d8aca 0x172a1c6c15302da 0x140a249c5cd0eea 0x47c07f449987b2) (w 0x276c258449b99e2 0xf3c5a9449f9096 0x212c3a288448947 0x137458944bf90aa))) (q (q (w 0x59e0b3836e8993 0xf22268c2d1129d 0xb4428982ab032e 0x6060c08a148793) (w 0x1772061c0c30561 0x212a1d6c3ad0786 0x127a27ec7e10232 0x225a281c857108e)) (q (w 0x26cc491450b8916 0x1fdc06588968a1b 0x984005825e8a33 0x147623486cc8017) (w 0x14863e881130fdd 0x148e60281171701 0x151e3dc81170fed 0x16222a6c73d1859))))) (q (q (q (q (w 0x1532201c4030852 0x20b441b8be301d6 0x34c51644299082 0x15b60918c7e8a9b) (w 0xbcc0cb8bf504bd 0x137c35185b5056e 0x15be11784e512e6 0x25c21d9c3b30fd5)) (q (w 0xd7c03543b5876a 0xb8c00d84b90d76 0x37c639406b85a2 0x15c632d853086bf) (w 0x21b22bcc9ab08a9 0x290c3d6458d963a 0x164e14687368b1f 0x20d43d6827f0e6d))) (q (q (w 0x228a2cec0fb0f9a 0x38c40d45a18d3e 0x24437d810d0db6 0x220c59d871d007e) (w 0x11fc08f83cf1386 0x270c18e87208b67 0x11c423f811f0b66 0xa0417d447f851a)) (q (w 0x1740d889fa8b67 0x43c63e45b986be 0xb2450781fb0d0a 0x13e441a45d793a2) (w 0x6c351871d04ca 0x4ac094822309be 0xaf4048810f0246 0x276406f89c70156)))) (q (q (q (w 0x274402481530362 0x15c2dc85d7140a 0x20cc5718262857b 0x2ac0948b268baf) (w 0x31e450780df138e 0x25b2032c53100ca 0x6cc0c2815101be 0x16e415e8a8b00ca)) (q (w 0x15c417c406580ae 0x16e402b806502da 0x2f1423f897480cb 0x317c41388291216) (w 0x5ac2bd8ba10146 0x23b46148cc3021a 0x14c40dc8a6f0dae 0x38c40c88210012))) (q (q (w 0x11bc38d806508de 0x237463a406580ca 0x169c03041858662 0x15c6038888e88ff) (w 0x22bc3a089ad0541 0x11dc319871d0e3e 0x1f44459811f08d6 0xcc40ec8189098a)) (q (w 0xc6444d857101c6 0x22ac2958d1b137a 0xb8c42785410bd2 0x14f429f871519e6) (w 0xa860a78149029a 0x346c18c80e30309 0x1c3c15082e3109e 0x5340a781491506)))))))) (q (q (q (q (q (q (q (w 0x18d465e41858ae2 0x33cc29584070b12 0x102438a88ab137a 0x5340a4814f0bd2) (w 0x14f444785410a7e 0x272c1648ac68543 0x24e411188c91156 0x18dc4598cbf115e)) (q (w 0x223c4de84070c6a 0x53c0a68149030a 0xb6c253804c8663 0x43c59244a78592) (w 0x81425385718d0a 0x129e0c28637115e 0xcc22b8c2050ae1 0x6141508009094e))) (q (q (w 0x129e0598c048543 0x5240a785210236 0x2d02290c7d1029a 0x26b435d84cf0456) (w 0x6c329893911be 0x218440384df09ca 0x32fc4578407030a 0x26f431a88b30c6e)) (q (w 0xa8442782d1111e 0x133e0a6814f0292 0x84448d841b0fdd 0x15c40048ca50f62) (w 0x15c605482d1030a 0x80c2ee83f91809 0x5340a4814f03f6 0xa8a1fcc5410a7e)))) (q (q (q (w 0x133c2b8c84f0ae2 0xfe445742a18542 0x2b1c45543f9840a 0x53c31a8978899f) (w 0x2dba2bdc14d0292 0x2c44a745b98122 0x15ec16885bb0dee 0xa8441c84b90d4e)) (q (w 0x6f458740b1830a 0x5dc158809f0be6 0x28d455385d5019a 0x16ec615822f0dee) (w 0x26f4198884f05a2 0x53c0a4857b111e 0x12e432886a7029a 0x18d445984df0ec6))) (q (q (w 0x3360c282a11072 0x30c2058c0b1109d 0x2c7c60241bd891e 0x1f44049811b01aa) (w 0xfe43368417037a 0xc6405884090012 0x6140a6814f0292 0xa8431a88b31072)) (q (w 0x13444274093819a 0x18d44598281030a 0x1f4411c85808163 0x6144a78279051a) (w 0x213c16886351166 0x17a426740cd829e 0xfe431b8009115e 0x18d445985410d0a))))) (q (q (q (q (w 0xa8629e80cd030a 0xb041ff82231271 0x1fbc27480dd07ee 0x32fc15082c905b6) (w 0x5340a78149019a 0x3360498635030a 0xb6c004821b0fdd 0x19b44a783f90592)) (q (w 0x18d42bd88b3030a 0x33441c80b18162 0x2c612c80b0819b 0xfda06ec3190829) (w 0x374599421b89d2 0x6141fc84ae8543 0x33406e821b0fde 0x254415143318126))) (q (q (w 0xcc400485e91156 0x1fbc16d82a1098a 0x150429e80dd0436 0x3760668093030a) (w 0x21c210dc6351165 0x282445583251552 0x844602821b091a 0x18dc60788af02a6)) (q (w 0x137c34282790e6a 0x14f438a8cf3129e 0x20e404981850a7e 0x26f442782d10162) (w 0x5240a7814d019a 0x1b2c15140b181ba 0xb440c280b10012 0x11b2058c0dd109e)))) (q (q (q (w 0x12dc145828708ca 0x2184403860f0c62 0x15940c284df11be 0x22bc31a88b3197a) (w 0x53c0a689bd0c6e 0xaf442740cd8292 0x18d42ad81531856 0x229c38a88390af6)) (q (w 0x1a8c29f853d019a 0x2c2066c18509be 0x560668839002a 0x149a06ec4090ae1) (w 0x37400a421b8786 0x29a44274015819a 0x15ec2ea82c905a2 0x241fc80b1021e))) (q (q (w 0x148a00ac185002a 0x5340a4814f198e 0x336058810f0126 0x43c06d8c830a41) (w 0x5404980cd0162 0x150429e86b6802b 0x2c601f84408127 0x12cc25882f30ca5)) (q (w 0x6dc2cd40cd898a 0x1d8c2f3852b1156 0x32fc2a0853d09be 0x6140a4814d029e) (w 0x34fc06640db8446 0x9b449c83ff1666 0x88c06d88a70ab6 0x32fc44d853f0a7a)))))) (q (q (q (q (q (w 0x52400a86331166 0x3360c2814f029a 0x244053844d1379 0x9e414682730fa2) (w 0x5340a781490966 0x36e0c284df1336 0x39405889df058d 0x13fc4c080db1956)) (q (w 0x6140a68149029e 0x9dc0a988b3002a 0x32ac23e87d1014e 0x5340a4814f01b6) (w 0x2445980151136 0x15640c440b1830a 0x14fc29e80b1063a 0x33445980151136))) (q (q (w 0x88c4ea40b18c66 0x14ac26f87630bce 0x1c542f48cf31156 0x14f43198cbf0162) (w 0x5240c285410a7e 0x32aa058c14f029a 0x53c0a484b30812 0x22cc00a8185029a)) (q (w 0x2c40a4814f12f2 0xeb443840cd829a 0x74c0498b2906c2 0xc742b988ab0b36) (w 0x32ac131809108ba 0x57435186e908c2 0x33cc26f84ff0966 0x25e40668009174a)))) (q (q (q (w 0x150429f853d1166 0x2c441c8015030a 0x18cc0a7814d0292 0x1f441db87ee8127) (w 0x11f465582db0163 0x53c0a484b30ca6 0x226c2658185029a 0x223c31988b3002a)) (q (w 0x15140c440cd8126 0x272c136832081bb 0x194c38e82c905e6 0x374453855b0036) (w 0x18cc4598979082e 0x52429f83190a7a 0x223c265814d029e 0x3340c280151136))) (q (q (w 0x62441c40938126 0x194c26285450512 0xb440c284f7111e 0x1622066c0151136) (w 0x166c455852b1472 0x131444780cd032e 0x14f465f865309ee 0x5444d81850a82)) (q (w 0x524049884f05a2 0x18cc459814f029a 0x11cc23c8796819b 0x7f406d86530456) (w 0x1744343822303fe 0x61443088070a66 0x67c16880151136 0x245de8ba51156))))) (q (q (q (q (w 0x24c42781850a82 0x54c31988b30292 0x229c2ac831d0ab6 0x36e29e853f019a) (w 0x1c5441c897900d5 0x18cc06688a701b6 0x24c427853f0a7a 0x1ae0a7814d0292)) (q (w 0x47c41c8be10fa1 0x1a143f7822f018e 0x226c35085d115ba 0x24e0c28009002a) (w 0x1fbc60280d70335 0x52408781190242 0x5444d814d029e 0x1fbc516849a819b))) (q (q (w 0xc8c0b185c5018e 0x218440385330996 0xb4400a889b030a 0x53c0a4814d109e) (w 0xfd206dc06b115e 0x5444d810f023e 0x1f4413f883881bb 0x114c24a823904e6)) (q (w 0x131413c84bd0c36 0x150c06e85c50172 0x53c44d81850a7e 0x22bc42785110d76) (w 0x37603580150c72 0x1f4408f80270791 0x198c41c82230306 0x18e406e80c70b76)))) (q (q (q (w 0xb4400a889b030a 0x223c03588af109e 0x2d442c340db81b6 0x201c29985a7044a) (w 0x5444d818510c2 0x37603588af041e 0x2f5c0e9842d10e1 0x132c44780dd1156)) (q (w 0xc5c29e85c517a6 0x1bac42780151136 0x52403588af09ce 0x66a06ec185029e) (w 0x223c2658323018e 0xb440c2805114e6 0x1fbc08f87d1021e 0x3740908c050232))) (q (q (w 0x1aec3a880db137a 0x226c679884f0a22 0x53c0a68149002a 0x24c46488aa81b7) (w 0x61406d8009040a 0x213c168806b115e 0x9e4202845481b7 0x25412f80cd0932)) (q (w 0x156c41c8153045e 0x14cc2a1853d0e2a 0x36c43088070a7e 0x2b1c45984e712ca) (w 0x1a9c4d085f709aa 0x2544265888f0972 0x213c16888c91156 0x226c03588af030a))))))) (q (q (q (q (q (q (w 0x8140494095802a 0x232445580950012 0xb4403588af030a 0x4640584093909e) (w 0x24c00a889b023e 0x29c14d88fa812b 0x33620480928163 0x118430d89851165)) (q (w 0x226c29f85430962 0x25449b8279002a 0x1ac45780cd0012 0xf640c040db830a) (w 0x14cc3118ae90b96 0x5444d8861100e 0x25449b86cb040a 0x334004801b0ea2))) (q (q (w 0x36c0c2806b115e 0x223c0ab87ee812b 0xc6426284cb09ba 0x25404980151136) (w 0x186c24c82de8127 0x11846558463039a 0x12c431786bb0efa 0x14fc29985430036)) (q (w 0x226c0c28861100e 0x26f403588af002a 0x5240a7814d012a 0x129c3f7406b8126) (w 0x52403581190242 0x5444d814d029e 0x1ae1bd8418802b 0x2152049c8cb0831)))) (q (q (q (w 0x115c20c4095926e 0xe7c05b8b4e819b 0x3762bc844a81b7 0x12920a4ca1f0829) (w 0x2fa0a6c7ad12fa 0x10620a7c4570a4a 0x10bc0a78157938a 0x2fa0a7c015131a)) (q (w 0x2dc205fc0ab08ae 0x2b241df810908ae 0x2ac20a7c14f00b2 0xc44087865513fa) (w 0x104c0848b1f1776 0x246402c80931592 0x2a41cf80b70c6e 0x10bc0ab4093829e))) (q (q (w 0x60600a898d02c7 0x8820c1c0a90091 0x60404941858eee 0x55a049c14f0152) (w 0x541f3842f0152 0x52605480930292 0x53e22a89ab0891 0x2a40abc9190831)) (q (w 0x18cc58b41498292 0x4841e184550303 0x736361896502ae 0x42401284330c59) (w 0x2b241de84131332 0x29d20e9c0591232 0xbf416481d302c6 0x17c0908203039a))))) (q (q (q (q (w 0x58e00a839f016e 0xfcc07d858f01b9 0x2440ab83ff0786 0x60c05480a30126) (w 0x1ac1e040dd8292 0xc740c0814e80d7 0xc444fe83c300d6 0x4840b18009082a)) (q (w 0xffc048839f016e 0x5240c180a30126 0x37606e80a900b2 0x60c1ff809101b5) (w 0x3744c1806b063a 0x1ae049839f0152 0x36e03584390155 0xe7c05b88311339))) (q (q (w 0x17cc1068c6881bb 0x52c4a784b50552 0x283439b81d50b12 0x227c3e6827f1132) (w 0x2e620a4c8a3106a 0x1eb43198149005a 0x22841df83f30a62 0x260c1be803101ba)) (q (w 0x9fc06d804908ae 0xe7c05b88350f9a 0x1ac04983ff0122 0x1ac055402d86c2) (w 0x133407c83ea81b7 0x115425282c912be 0x6c35d871d05f6 0x10bc208802f004a)))) (q (q (q (w 0x2dc1e18a750866 0x115c61c8015073e 0x96016863301b6 0x1ac01286331205) (w 0x24459685d6804b 0x2f543e940db87fe 0x36e06d815d07ae 0xffc06d8b2d1065)) (q (w 0x6c35d84df0d46 0x36c0b9800881b7 0x164035839f016e 0x10741fe89c681b7) (w 0x14c4635894906b6 0x1ac04980db18de 0xdf401783730062 0x94016836106f6))) (q (q (w 0x215a012c06b0156 0x13344e0402d8a16 0x20fc3d088330fbe 0x29420c4093906a) (w 0x961bd802501b7 0x37602c80151902 0x37408080250781 0x115c5a7804881bb)) (q (w 0xe7c05b80dd063a 0x33606683ff0122 0x9406680590781 0x43c03580be804b) (w 0x125a035c0db004a 0x1ac02c8025021e 0x12e41b48c48804b 0x5418d406b8d0e)))))) (q (q (q (q (q (w 0x33600a8488817f 0x244a06dc01515ad 0x540a840dd802a 0x52600a84868203) (w 0x33720a7c0151985 0x5432e4151802a 0x58e00a8cb882af 0x73a0c0c0150afd)) (q (w 0x543034183802a 0x5600a8c32839b 0xec20e7c36115a1 0xc2453341d3869e) (w 0x9462d41d5860e 0xa260a48221979e 0x2a5a150c2d10b65 0x219a151c3070612))) (q (q (w 0xc2431982e5067e 0xc2419f42bd860e 0xc1446342df860e 0x1d1c3844311860e) (w 0xc24182831789fe 0xc6615e886505da 0xc6e17682df10cd 0x38c36b89af0029)) (q (w 0xc44461885d10b2 0x17ac111863510be 0x1d8c34b86e90e22 0x137c25c84ff09ce) (w 0xc1c18483050606 0xc6c15e886505da 0x218c15e8865040a 0x1dfa00ac8150632)))) (q (q (q (w 0x24ac1514311837e 0x210c40a82ed0547 0xb8c1514015802a 0xb9427342a39086) (w 0x12ac072885c85db 0xc1c1828a31018e 0x39418b886281cb 0xaf44328309060a)) (q (w 0x54176871105ca 0xb9418383091632 0x99c06d40158546 0x99e051898e81cb) (w 0x3b440a82030179 0x1e941e88b5308c2 0x41c01f810f024a 0x2a41828303127e))) (q (q (w 0x2f60698015105a 0x17440a820300f5 0xfc05e80b710b2 0x4943d2810f127e) (w 0x20b405480d3020e 0x11ac223405d802a 0x48c27387c50e06 0xc0c1cf8c9d016e)) (q (w 0x1ee02e885b060e 0x2f6183830303a1 0x321a076c05d10b6 0x219c3e280a31632) (w 0xc24076846908d6 0x216c00a882d060e 0x7643e240ed80ba 0x2054171884308d6))))) (q (q (q (q (w 0x74600a882d05ce 0x1e940ecc1250335 0x3540e881c107a2 0xb8c1738843102a) (w 0x216c03d885901da 0xc1c182830300ba 0x1654431405d90be 0x1d1c55981970366)) (q (w 0xf4438088650f4a 0x7440e084470946 0x210c40a8d1b10b6 0xc0c17180b705ce) (w 0x20b41838309060a 0x46405e807b802a 0xc1c1848b14817b 0x28c64380d58446))) (q (q (w 0x11a423588670f8a 0x20b408c807b017a 0x1ec06a40bd802a 0x217c02e87e30232) (w 0x9e416d894e81ab 0x216c05480d504e6 0x1f8c08c807b017a 0x217c00a882d00ba)) (q (w 0x1ee38c822080bb 0xb7a05ec63510cd 0x17405e881505ce 0x111c23887c4817b) (w 0x1d9c0718703042e 0xc0c03881d510ba 0x346c42d805d060e 0x20b405e82e31086)))) (q (q (q (w 0x18d443382df002a 0x1fc42a401580ba 0x18442f9892c80bb 0x65c0c740718c26) (w 0x2f60928cc880ff 0x35609088db1381 0x2152076c1130eb1 0x63e41f88bf0542)) (q (w 0x1aec1cb8a59129d 0x24da0d9c2e70036 0x1ca0e0c877154a 0x26040f58cf70cda) (w 0x1a4a0e8c20509fe 0x17044428857178a 0x5c21181c283ab 0x7544d98a5d079e))) (q (q (w 0xfc03986b504fa 0x13fc49b824103a2 0x6c35d84e712ca 0x18ea0e1c1c10366) (w 0x21520e8c015008a 0x7b40cb82a9057e 0x1dc11f824303a2 0x98c12f866d0446)) (q (w 0x20fc1eb88bf14b2 0x7040e188ad101a 0x13fc4c084df0d46 0x19220d9c1b30592) (w 0x5417380e90266 0x2e9c3eb880d115a 0x1a0c0b241c39142 0x3a430c86870132))))))))) (q (q (q (q (q (q (q (q (w 0x5040fe81bf02ce 0x1f5c44388ad05ce 0x26600a8c8d0a8a 0x70c11f8247128d) (w 0x221c17385050132 0x152c1a2860c8133 0x17469740e98ad6 0xb8449a405d85c6)) (q (w 0x127424041418902 0x2ea4127843482cb 0x11541e887a300a2 0x20ac05b86fb0e3a) (w 0x59e49a82e305ca 0x70e49a80e10601 0x35c32f8bb1026d 0xfc002810d0002))) (q (q (w 0x2440e187a30aaa 0x59c223844d0816 0x43c3fe82e51096 0x2dc1718851064a) (w 0xb8c4248637002a 0x184c47183a882cf 0xb8c42b8a2b0aca 0x4ac3d18635016e)) (q (w 0x59c02e8851025a 0xb8c415814102ca 0x2b409b41c385ca 0x35c02380a100be) (w 0x408686590cbe 0xfc04880050c82 0xe1444188130816 0x59c02e81c31096)))) (q (q (q (w 0x2dc19281651092 0x1ff4172882b05ce 0xb8c4288141021e 0x3844eb4001802a) (w 0xe7c0548293008f 0xb94171882b016e 0x864692405f926a 0x11c49a40a185c6)) (q (w 0x32a431a884a808f 0x405080470146 0x20ac0a0805f0092 0x23c24082e505c6) (w 0x24d417282e31056 0x11e14c867e8003 0x23b40d68a99139d 0x37c173846f00ca))) (q (q (w 0x1c6c237405f8002 0xb9c02f83770a62 0x20a202fc08f0002 0xe6402e86331002) (w 0xffc262859f104a 0x1e7c16481db0fba 0x1c9c0c08bb91792 0x24fc237802b0096)) (q (w 0x88c0a281ad01fa 0x2c940ca840902a2 0xb9c05b805f0152 0x3bc62f405d8002) (w 0x5c45bb8727028a 0x6542048275015e 0x421c80a9164a 0x23b44e7405f80ba))))) (q (q (q (q (w 0x2a34086408f8002 0x206c20388f5104a 0x208c02f8819011e 0x37c29780b705ce) (w 0x17456182230002 0x206c0dc86d6811f 0x154439c8703121e 0x9b43ce88250a56)) (q (w 0x5c40a2808f0122 0x17c40c83250002 0x2dc02e82e71046 0x273c000408f82a6) (w 0x2be469844c8143 0x28c485828d08e2 0x9c413a88290122 0x20641928001011e))) (q (q (w 0x174173882300be 0x1d1c658405d816e 0x17202fc7011036 0x2047c00113b2) (w 0x23c136805d066a 0x4019800101be 0x37c000403380ba 0xcc0c3804880bb)) (q (w 0x3f60d88000811f 0x6b4019818700c9 0x17a032c2e70002 0xe7c05086cf0a56) (w 0xb9c411808f016e 0x17c04880ae80bf 0x11c40328823064a 0x65c0478279016e)))) (q (q (q (w 0x209401980bb1216 0x3f41738001036e 0xa6414a810080bf 0xb9c0d6805f1052) (w 0xa407e80330002 0x4476846e80bf 0x4341738033030e 0xb1c000406580ba)) (q (w 0x23c1348064811f 0x196019805d00be 0xcc163826913b1 0x19402e800100be) (w 0x2022000c2e500e6 0xce09c813f1536 0x27d44fc83d10b1d 0x2c1c43c405d8002))) (q (q (w 0x4273405f8002 0x23e00084b880cb 0x1002050c46b08a9 0x1452057c4dd05aa) (w 0x545f640b78002 0x41b8894e8177 0x2284547835881fb 0x54600084e48283)) (q (w 0x1f5c0b2c00107e1 0x6e000801a82cf 0x60609480530209 0x23f20c3c0010961) (w 0x45423b41958002 0x244433141159242 0x228454781148373 0x70e00081ea822b)))))) (q (q (q (q (q (w 0x7b20eac00103d1 0x417f41e98002 0x7b600082fc83d7 0x98a10cc00104c1) (w 0x417d423f8002 0x91e00084ac8487 0x992127c00104bd 0x4257425f8002)) (q (w 0x98e000899484c3 0x2cd2132c0011659 0x425942698002 0xa860008bda852b) (w 0x10aa151c0010969 0x425b42a98002 0xafe00084de857b 0x1bc216ac00109fd))) (q (q (w 0x5432242df802a 0xb9600a86d085c7 0x19da173c0150da5 0x5431d42ed802a) (w 0xbf600a863e85f7 0x23da17fc0011475 0x45fd4301802a 0x2600080088607)) (q (w 0x2d920e3c001038d 0x5417543058002 0xc1e00a878085d7 0x15ca184c0010a3d) (w 0x42c443178002 0xc6e000862e8633 0x3462190c0010c61 0x545f143238002)))) (q (q (q (w 0xcd600086528663 0x161a19fc0011a29 0x46624345802a 0xd66000867c869f) (w 0x21a1adc0010d09 0x433a4087802a 0xdc6000868686d3 0x81a1b9c0010d99)) (q (w 0x437a42078002 0xe16000874486ef 0x1d521cbc0010e9d 0x400343998002) (w 0xea60008760800f 0x1cca1d6c01508e9 0x543c843b78002 0xf6600089228793))) (q (q (w 0x28821f3c0010e7d 0x5424143eb8002 0xfd600089a087e3 0xf321fbc0150ef1) (w 0x452343cd8002 0xff600089f887f3 0xa3a200c0011271 0x401b428f8002)) (q (w 0xbbe00082ee806f 0x2ac2202c00114b9 0x44a744098002 0x10560008a4e8827) (w 0x8b2044c0150111 0x5455f422d8002 0x2d600080b48833 0x4ca20ec0010bf5))))) (q (q (q (q (w 0x449b41338002 0x10ae000888c8847 0xe22216c0010b89 0x449743898002) (w 0x54000804e8867 0x10d60008aec809f 0x5fa08ec0010239 0x79a0bfc0150002)) (q (w 0x401a41e78002 0x11060008a3c806b 0xcb21a5c0010695 0x4112432d8002) (w 0x111e00a8a14844b 0xd1a00ac01500dd 0x41b5406f8002 0xdae0008b06868f))) (q (q (w 0xd42224c001158d 0x412543518002 0x52e000814a8497 0x1322035c00100d5) (w 0x42d9444d8002 0x1196000851c88a7 0x2c4a235c00108fd 0x45a7446d8002)) (q (w 0x10c6000843088df 0x127a23ac0010add 0x425f447f8002 0x120e00089f68903) (w 0x1112030c00100c1 0x42ea44458002 0x2e000800a890f 0x100a244c0010a05)))) (q (q (q (w 0x404a44038002 0x1256000850c812b 0x63a06ac00101a9 0x40e0418f8002) (w 0x6ce00081b28383 0x8fa000c001128d 0x241eb808f0d4e 0x942614497907e)) (q (w 0x961bd80e11296 0xbfa1bdc2030a25 0xf0c18d42ff89ba 0x80c02181d48933) (w 0x18442f182188937 0xa2c32142198502 0x71c1ad83b705b2 0x92224ec01b0d76))) (q (q (w 0xa1c2fe80830452 0xbf417686730596 0x190a041c1610d02 0x244487416185f6) (w 0xb6c0bf835a8453 0x9260da896682ff 0x38402b81dd1509 0x776276824906fe)) (q (w 0x1e0a176c909107d 0x270c12082fd869a 0x1aec38e81ed03d6 0x127e2a485e6869b) (w 0x29da1f8c34907e1 0xa0c3e141f183e2 0x183a141c85717fa 0x72c1a644a3925a))))))) (q (q (q (q (q (q (w 0x190a253c5cf0b9a 0x6642f382fb0a76 0x3ca256c13b045e 0x21a0b1c48502c6) (w 0x194415982ab0332 0x134c0264087811e 0xcdc05f42b3866a 0xcde1988142817f)) (q (w 0x227c425878b011d 0x7e40c68182890b 0x44c026418383ee 0x25546638012831b) (w 0x13a45be44af821e 0x12be08780e1095e 0x3240878cc701f5 0x29411940c9895e))) (q (q (w 0x43c0648b0114a6 0x16ea064c0e1095e 0x255c52942338caa 0x2cc257c10f1602) (w 0x2940878ccc8963 0x12be25784b101f6 0x13cc21781bd0025 0x12c608d87a2885f)) (q (w 0x46c3dc82d10669 0x6f2258c4b1098a 0x13bc258803b082e 0x36c31a8527085e) (w 0xe40b140db821e 0x13c4293848f01a6 0xee40094039821e 0x36a0dec10f02c7)))) (q (q (q (w 0x262201cc1bd0072 0x7c28d8a2d0c6e 0x43c0698c9d11ae 0x32408781630072) (w 0x2acc0044039895e 0x2cc0c6803a8193 0x24f206dc4af0072 0x12c25780db014a)) (q (w 0xbcc21840398072 0x2206dc0910b76 0x2364004405580aa 0x6362f78c5082c7) (w 0x43c01c808b020d 0x43c06f81090052 0x2cc07d40398072 0x66412d82b08117))) (q (q (w 0xf240e88643083a 0xbdc13e827b05e6 0x2cc3f941bd8d2e 0x25e28280970232) (w 0x225a0e8c2d102c9 0xb44182425b86de 0xee6166800685ef 0x104a20bc2cd12c5)) (q (w 0xa340c382a90c42 0x266c10c844a8553 0xea210cc8df0d46 0x54c11f43a985a2) (w 0xcbc3638014885f 0x2dc38186db0686 0xafa00ac065030e 0xbc41b3432f9336))))) (q (q (q (q (w 0x266c10c825a8687 0x96e0c98d088433 0xd9e4248d250541 0x22da218c4690541) (w 0x2b92225c873070a 0xbb60a88a5705da 0x1aec28983430171 0x123e0a889730036)) (q (w 0x4e40f444af8b82 0x349424044b18276 0x3d620380f48967 0x8720c1c18314ed) (w 0xf9443c421d8536 0x15f4005429b802e 0x7d60fa80088017 0x7a60f483910385))) (q (q (w 0x60a1c8c9a31161 0x3b20c1c16d03e2 0xb6425140ed851a 0x210416885b483e3) (w 0x257c14683048947 0xa52182c8970f96 0x1eb225ac85704a6 0x34944cb44b794d6)) (q (w 0x5b45df44b99096 0x8441ef8246897b 0x11841108d24848f 0x11a4110804887bf) (w 0xe5c42544bf88c2 0xf7c1cbc85704a6 0x88419c80e487bf 0xf3c1a685ce81cb)))) (q (q (q (w 0x14dc29c85ca869b 0xf1426c84a48993 0x19241d68418878b 0xcd2142c3c5050a) (w 0xeb63f0865509ba 0x215a252c2e30d15 0xb5c0f844cf8cda 0x12d4209876d08f2)) (q (w 0x17bc12987fd0036 0x20ac42584cf10ae 0xd363a8834c83e3 0x22fa23cc3cf034d) (w 0x133e4588841095e 0x2a12dc25b0011 0x134616682cb041e 0x105e35d84170699))) (q (q (w 0x12d2269c5c110ed 0xa6c45f44d59a4a 0x11e442a429b87ca 0x23aa23cc8451096) (w 0x114a26cc5370a72 0x11cc20c44d189a2 0xb9e1e284fb05ce 0x2152214cd110851)) (q (w 0x1dac40643df87be 0x112442a44738272 0x202224c85710a6 0x12226fca590502) (w 0x84406a44e58526 0xa0435a84d081ab 0x202441d822f0cda 0x6c35d88b7114a)))))) (q (q (q (q (q (w 0x1642268c2bf0d46 0x1642273c19d0b5a 0x32420cec19d0392 0x8143398b97001e) (w 0x1f4c295848d033a 0x1f543eb87cf0f7a 0xe0c2d485c8801f 0x4d609a80088393)) (q (w 0xffc5048a5b14bd 0x29c5f5845b063a 0x16c40a182df0092 0x94c515828b0b5e) (w 0x183c15e81c704f2 0x1aec3b687350ec6 0x6c15f856508c2 0x1ff442888550642))) (q (q (w 0x189a053c5ef109a 0x225a190c53b0a72 0x278a1c1c8b9121e 0x83c0f544e985a2) (w 0x13be241884883d7 0x7aa278caab1089 0x158c34c41eb84fa 0xb4418483f50172)) (q (w 0xfd627884ee8613 0x195a275ca8709d5 0x22a424744f386fe 0x1d44253835a89ef) (w 0xa9c40544a78036 0x2fa27fc13b027e 0x2fe22d845d0822 0x2fa042c08510f1)))) (q (q (q (w 0x25c44f40cd819a 0x20fc67782a6812f 0x1302153ca79107a 0xd841b4445b87fe) (w 0x8ac16985d088bb 0x2124487884485a7 0x122197c32f10a2 0x73c5a144c187f2)) (q (w 0x73e42484ef0786 0xf5a132c40704c9 0x21221cdc39b02ea 0x5d442a44b98972) (w 0xdb20bac8490f46 0xf3c00b832509b2 0x12021b6c46708c6 0x384279446397fa))) (q (q (w 0x71415a87f48903 0xcf418d801709e2 0x194403289650e22 0x71600d877d011e) (w 0x20ca15acbfd08fd 0x884468433d8906 0x13745c2422188c2 0x13ce29685ea88ff)) (q (w 0x1761fe805d0b19 0x4720f7c1ef0fed 0x1f0c3d1884517fa 0x347c08e87e48a07) (w 0x1a5208ec7bb0f36 0x2c5a08ec11d09ba 0x127c30742218442 0x127e11785ef1856))))) (q (q (q (q (w 0x652020c0410f71 0x140444b44dd818e 0x169421e450590ae 0xa5412e836e887b) (w 0x4296872d05be 0x21242f7806f0696 0x194381885510ae 0x6d60da80088003)) (q (w 0x220d5c1ab0011 0x7e400441f783ee 0x6c60d8800883f3 0x220b6c16d0011) (w 0x144004405780ae 0x85610a800880a3 0x220d4c1a90011 0x2bc4004425d93fa))) (q (q (w 0xd2e0ef8ba485bf 0x22285c93b0011 0x77c64b417382e6 0x14560ef8ac28a1b) (w 0x252228dc1df1731 0x2c8c004451d83be 0x14862ed80088a3f 0x22291c9fb0011)) (q (w 0x1c540044525994a 0x16e02d80088a4f 0x22299c9c70011 0x66c004453d93b2) (w 0x5c60ef81708337 0x2229fc9bb0011 0x34cc0044227844e 0x150e40b80088a83)))) (q (q (q (w 0x10222a4ca810011 0x27b4004440983be 0x10ae0ef842a8aa3 0x222aacb090011) (w 0x2c2c00442f985f2 0x156e63f80088ab3 0x220b7c16f0011 0x77c1a3425584aa)) (q (w 0x15ae2b68008868f 0x222b6c9d70011 0x2c44004447588ea 0x103e20780088adf) (w 0x221afc35f0011 0x2bbc004441b8836 0x7660ec80088ae3 0x125a0c2c1850011))) (q (q (w 0x87400441df83be 0x7760ee8008843b 0x22124c2490011 0x11c0044497897a) (w 0x60e0c18008808f 0x22199c3330011 0x73c00442e185c2 0x73e01c80488013)) (q (w 0xa5225ec0591959 0x1694228457388d2 0xde42d18599032e 0x2144232885486f3) (w 0x7ec0fb44519096 0x1a9c61583b702a6 0x48c64e4465811e 0x1642328a650af3)))))))) (q (q (q (q (q (q (w 0x84402887b88af7 0x1e8a2bec3b708ca 0x2ff435a857f844e 0xdcc0e78049048e) (w 0x214442584510036 0x964129885710aa 0xdce167804c848f 0x11460cb81fb0a7d)) (q (w 0xa0412382d10825 0x161e12c840e8b03 0x15ce1408573039d 0x161c2b9838f1855) (w 0xa0412c808f0d4e 0x331a123c581048e 0x161425745818252 0x6f22c4c8bf1162))) (q (q (w 0x103c0ae8351045a 0xe40e784bd10f2 0x1aec35386510b12 0x22e400d808f05a2) (w 0x215c40788b1117e 0x29b2123c259048e 0x54c11f809101a6 0x7ec353865503ee)) (q (w 0xa04336808f0826 0x1d24448440f80b2 0x8bc2f7849f06f2 0x1e344d688df0a5e) (w 0x1aec35e86bf1326 0x19521bcca6105a2 0x1cdc3d184130166 0xde6140840f06f2)))) (q (q (q (w 0x834207c0b30f45 0x1c7432a82e70496 0x2114336801b0826 0x83614087fd109a) (w 0x834125c2d10489 0x237c24f420d86f2 0x1aec35f89930f1a 0x834425889d14c2)) (q (w 0x564082420d8502 0x21e04380c7055e 0x250411f8091013e 0x7fc04786a702ba) (w 0x8320acc281090e 0x5642c342af8ae6 0x212c44c889d05a2 0x83408781cf055e))) (q (q (w 0x153c2e183b082b3 0x2c3c0c0800d10f2 0x31c03a81e30122 0x8bc2dd851704be) (w 0x7f4339873b0aee 0x144c4a9827d04f6 0x22c440782590826 0x1a9c00d86bb05a2)) (q (w 0x1cd403286eb011e 0x7fc043400d857e 0x121c1278091013e 0x21e04786a7047e) (w 0x21c0de84bd10f1 0x43c01c81cf045a 0x1a9c3288389001a 0x33dc00d808f0d76))))) (q (q (q (q (w 0x22c445c82d10b0e 0x56442b88a3101e 0x3612c82470b7e 0x5ba043c12b05c1) (w 0x2e40acc7a301a6 0x19b420982110caa 0x3412c818f0502 0x3431b801b0d76)) (q (w 0x18dc00641bd8d6a 0x6c35d81bd031e 0x43c17041bd84b2 0x8362f78b8883c7) (w 0x8bc37b843f14bd 0x6c3b68295041a 0xafc3b1808f0d4e 0x18dc0de81cf0502))) (q (q (w 0x27c4d341bd801a 0x73c20e822d05f6 0x161c67b85c106a2 0x1aec34b86a705a2) (w 0x215c12c801b011e 0x6f445f88b1101e 0x105a006c00d0c6e 0xc4425d41bd8686)) (q (w 0x179a123c7fd10a2 0x129214ac53b0a6a 0x4ec0df81a500ee 0x30ac127823f000a) (w 0xd440ae86890976 0x9ec1234005840a 0x25410286cb03d6 0x6c35d884d10aa)))) (q (q (q (w 0x103a03bc08f0d2e 0x9a41db87e10422 0x123a0d2c01b0d76 0x8fe15f8763052a) (w 0x602123c22f0b0a 0x16ec3eb8091018e 0xb440e8825f0812 0x8bc12c85c107ae)) (q (w 0x23c353858500ee 0x11fc26580d08303 0x19940b480751006 0x16ec0fe81ff04f6) (w 0x2e420e825f078a 0xf5c43b82d10a26 0xa540c085c1101a 0x1df434b86a70ec6))) (q (q (w 0xafc11786bb0e3a 0x2cac03b801b011e 0x1de2c282590b0e 0x1e8c068c0d303b1) (w 0x60642584fd0242 0x26dc127c0c708e9 0xc02134c10f00b2 0x2a4c4b084910ace)) (q (w 0x9ec25e884509e2 0x214442a800504fa 0xe42c287fd1096 0x1c7435d8077039e) (w 0x1a9c34b801b0ea2 0x161c15f8735011e 0x1cbc20584f2800b 0xabe324864305f6)))))) (q (q (q (q (q (w 0x9f413d815d02b6 0x31c2dc82a304be 0x145c2dd813b0332 0x14117829505a2) (w 0x23c15f86a70ec6 0x161403b81cf0b0e 0x8fa002c00d0c6a 0x27c17d4077845e)) (q (w 0x8b620e825f045a 0x200a11fc0c702fd 0x18cc006430182d2 0x4a42ac4005800a) (w 0xc4604f8048801b 0xd4642887691089 0x1a4a1bcc3390add 0x119424a83430d42))) (q (q (w 0x19443b1887f0af6 0x6c04782bf0d76 0x9402c82590b0a 0xde412c800507be) (w 0x10542bf4343800a 0x215c1cb84630966 0xde642584f110aa 0x23542be82111801)) (q (w 0x2dc2b589030296 0xeda0a5c0b304b2 0x22843d683978422 0xae40a583b19366) (w 0x1320a5c2590166 0xc6c49084b7167a 0x240c23243d78572 0x12541eb8051044e)))) (q (q (q (w 0x77428886bb0296 0x52e1a1825906f2 0x203c45f81bd0af9 0x15142c2805f06d6) (w 0xa5404786510a22 0xde411782bf0ec6 0x17e00282590686 0xd0c15c82590762)) (q (w 0x14241408404837b 0x125414d846500be 0x6f435d871d00a2 0xd0c12c83790a22) (w 0x31c14084a280bf 0x194402881d908ca 0xde4024808f037a 0x12402f82590686))) (q (q (w 0x56432a405f8296 0x215433684130422 0x52e12c885704a6 0x133a0acc1270ab5) (w 0x195412c84130502 0x17c2c2814b02b2 0x5dc09c800a80bf 0xedc61582cd0596)) (q (w 0xa5404786a70826 0x2e11782bf0ec6 0x25040bbc15305bd 0x6f6117808f0d4e) (w 0x2bcc028824f0335 0xb7a0dec10f037a 0x77601781b504aa 0x6f602f81bd0301))))) (q (q (q (q (w 0x17c127c10f0ab5 0x5bc070800084ab 0x9543f081170f46 0x73c2a28585109a) (w 0x45e0de800500be 0x16e406383730cc5 0x95611782810546 0x151c25180c702dd)) (q (w 0x23c328824f04aa 0x45c0de805f04b2 0x2124012884480bf 0xa0c30b84cb07a2) (w 0x2cc3d1854d17fa 0x96412988571096 0x21140ec8706822f 0x132c424802501ae))) (q (q (w 0x12469289d30c2e 0x94c42b884b022e 0xbfc3f0411784b2 0x94c2f781170caa) (w 0x45e12c884b10ae 0x6f636189650de5 0x1de2c28077022d 0x93c529800d1601)) (q (w 0x17a03bc05f00ee 0x1fa202fc0770c6e 0x1ad442a4077861a 0x22fa127c05f10ae) (w 0x1aec0c742558b82 0x17c12c86b50a22 0x17c1278255049e 0xbd40f283c8849f)))) (q (w 0x2dbc0638663056e 0x27461582950272 0xa8c35387630122 0x8bc0e7808f057e) (w 0x13b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,41210936187435344551126812091478392887),(1,24846642993039092099235815724867576661325478240270),(2,129208052826167),(3,411078048925822023393198867443441444667426),(4,7018253527289380183219137486782490),(5,3763401534204780331040),(6,132501419991086),(7,33070466704712172334208917131908722345073587847192),(8,1117019163707261025),(9,85772108693537),(10,252569994738786168058883457056),(11,12987016787981905813536),(12,837755302798901281),(13,413),(14,1121499123834839191),(18,1794255),(22,856729468851422489244722987090),(25,1612415116274950179),(26,53332421509149),(27,11806997156854105505824),(28,1761313),(29,123709487775768),(30,981863890114265121),(32,30511612167709800151641673470340260763679257591842),(35,1121498574078943278),(36,1753174),(38,1277980),(39,2454451369135417437953835462361122),(40,9731956782),(42,113809185431598),(43,1171502),(45,1080993118621917230),(46,4543789651820224096652555698495520),(47,1117021912686845998),(48,59380809392170),(49,13577348635934797389872),(50,428),(52,131953543487632),(53,69520835506133846121111594),(55,66527030894679),(56,62476170250782487533876831007606669346),(57,1490998),(59,981870490338148385),(61,1040451375120113814),(63,129207784546347),(64,9150639005135377670199),(65,38091735754146744303198525659517859394725582487558),(66,9150512885652033036366),(67,123709756219438),(68,3166841946426044148029137236295895989476368410),(69,123155839647777),(71,432),(73,7140002459412134470337658932871200),(74,8855274856800871374880),(75,128657893703713),(76,326709458043291237177571974322561625743392),(77,111229809129352856005836879),(78,265743168031809569),(80,12986944724889504055321),(83,74962256289192566413803552),(87,4464548963384037736477),(88,1121523864993980569),(89,1286289),(90,74961665795205130460020768),(91,53332220182560),(92,175925820325920),(93,247614305093061503704348508178),(94,118209782194321),(95,8523382169133892862102),(96,981870490875019297),(97,6369290704535133238451958136061979),(98,113813212414094),(100,132502560841774),(102,8523382168583398432918),(104,10537279534),(106,508960090381287441),(109,680075983017222170),(110,9150666051479267770566),(114,1058472921126330575),(116,113652235457531251960594505),(117,136351656615990),(118,1441218405171699737),(120,6936786507619185672344),(121,66498742218954119836795020),(122,544985588529848349),(123,1085496716369961130),(125,123155504037921),(126,8855274910680699306016),(127,123155503128600),(128,12081004712),(129,84672664223889),(136,111834788980406327463247922),(138,871582331471207838678326116464),(139,74961665795153450930389024),(142,7140022266452320197468498955083808),(151,981897974974750798),(152,8634112167667311427626),(153,25841274978329),(154,129204428611630),(160,871582331471189790192002891855),(161,14905419600110310195234),(164,136903762043084),(165,614090803336598028689965695008),(166,106393737249296278226206736),(167,842273747646120104),(168,416),(171,986399382491603098),(172,15100780590),(176,30225064149929771279728646),(177,968388282986971182),(178,32989040082969),(179,8855121764100623228960),(180,277331515939561726010775109666),(182,127005875298350),(183,123705394077742),(184,126455112851503),(185,1035927981263011886),(186,871582331249702756118868475936),(187,15770959911),(188,130872972157180921396854798),(189,15101288593),(191,3689785682599610654746),(192,1008908575005065249),(193,1040432129304018990),(194,72542412189929220567334958),(195,53332488683552),(196,126456119107681),(197,9150666051479267893455),(198,208915330334779),(199,96723216235197071279128608),(200,1080992568462647392),(201,1040455771220271273),(202,50583642497050),(205,87971266175022),(206,13355924648405873598509),(208,30225285546890752019488808),(209,129208053096635),(210,837731656990654496),(211,4464621025927287398432),(212,11611234350),(213,129204227498030),(216,12550758446),(217,74962256289203565623631904),(218,15771983918),(220,6752183903911110189082),(222,794832466665738484727220543520),(224,74962256181103973447884832),(225,1360113478899384334),(226,4868318109000071929116391029465120),(227,175929981050912),(228,111234531356220838533414989),(230,129207784661199),(231,704545),(232,32439284269081),(233,55497297290311987246705503494408912910),(234,1360113478899417102),(235,1441218405171724313),(236,86321998733358),(238,129206509068334),(239,72544035498868365467181078),(241,14697218081),(243,508960089508675613),(244,91282754872004453815599118),(245,1441214006856851488),(246,175925887369248),(247,13873068521909278924828),(248,614085966194455547715380527136),(249,777520038636113978410867761199),(250,96768432914478),(251,96768164479022),(252,93469629595694),(256,13577348635934796931113),(259,508963937799495697),(262,931005871798895159290555220024),(265,2271877479334687806636249575604240),(266,97318390079534),(267,123707340308633),(268,127248593081333383692738582),(269,1013430876934242385),(270,1121523313090437166),(271,94912114086816708009779233),(272,9150593980686123450457),(274,1012669108237898796818969673760),(275,118207768829998),(276,12618253046592022700111),(278,422000315367260955034548346360129407729698),(281,837755296557752346),(283,130872123606985967155937327),(285,132503634182202),(286,1053921485226065969),(287,5718941076141293961245),(289,175925887434784),(290,66524480462880),(291,1058378351716450336),(292,129758144454702),(293,66524413354016),(294,103916131229862),(295,9150666053675605483552),(296,75264192533156596718952598),(297,1116994974383554617),(299,1441184319505956881),(301,74962256293718160636829742),(302,7896143326083057901614),(303,1396146124410372118),(304,3221487645),(305,4464634531777025081376),(306,53332421566538),(307,120408805449881),(308,932277562150076449),(309,8486511163792654278743),(311,6863017558368784269462),(312,1121499123901980838),(322,58488060295680909584238072413102014489),(324,1121523315238363340),(327,4169428079254035374094),(329,1035947775492735126),(330,24831107122),(333,871584749913088770774127009824),(334,4464503917491354017814),(335,91282754466637057448337422),(336,53332421574688),(337,30790016974870),(338,1945599024791339022),(339,594281949503770031254902587439),(340,544988887131619353),(341,32989308600346),(342,103372308143979641864503318),(343,503635517382986469937493116946188775735302),(344,1414163272303001642),(345,85770027884604),(346,5030592244736534175939894364815392),(347,32439284351002),(348,1080987069696835665),(349,936862531476611143),(350,544999334170427496),(351,420),(361,58827831943215),(362,424),(366,842273747780321437),(367,15771942958),(368,14698151982),(369,222653386473478),(370,1824012830304206920),(371,123323420653510604347793440),(372,13577348635934461648913),(373,17614339990117884059277381986131656736),(374,594281949503914164043688362096),(375,65894057930196371574030368),(379,544983937383333920),(380,8523413693231168675886),(381,213857293451270),(382,297137347494792792734781767714),(384,2271892346705413610077013898756130),(385,463920795304517711),(386,74961444281123621910839328),(387,299613227610234533879222730786),(388,792356888744416792031225405472),(389,136354542321776),(392,117651435347975),(393,131957033328807),(395,58830784872486),(396,7785431122),(397,53332488618016),(399,3579060206902842753046),(400,25502195772),(401,747805852612901954708832616486),(404,12322888955985366491143),(406,72544183180948030882267184),(407,69521278336101098568761366),(408,1824012831176761416),(409,1035941725963812910),(410,8120926268),(411,247617327739620395210714185762),(413,1040455773099507878),(414,8043600124601229033504),(415,1441218407722090521),(416,981870487184031777),(418,1837523630058872904),(419,11142482000992471924750),(421,8560329705972183662639),(422,68457675951880885720917213507196567584),(423,409871001766641678),(424,7261672152791911627048988138987567),(425,126458200187035),(426,8855364976076176875535),(427,1035947775492735159),(428,62129588273200),(429,4026925088),(430,8855486620552029077654),(431,12550848558),(435,614085967375191324302462369824),(436,58830784905258),(437,544988887064903712),(438,4103816289599820338179000673535831432927764512),(439,1540281106246066198),(440,26391433527334),(443,53332219789341),(445,32438747398161),(449,846825948758500339641530048534),(450,508960090113040416),(452,96723215838844014482128951),(453,32438814507037),(454,6125881982252345275668867631603802),(455,8486511180284925698087),(456,206724829847640),(457,911198830801367131686362013713),(458,123155772080189),(459,62126165327889),(460,544997684231667760),(461,58490900162348604317835842496829382688),(465,1085496717511073962),(466,277331515939638287204440408098),(468,11806956639300933345312),(470,837755300718846010),(471,1504246261309063182),(473,1008926175781945440),(474,72544183262030423676157994),(475,3758489632),(476,3367551376800415157656411500290138221190660130),(482,1585320400450592800),(483,9150593986731289845789),(485,9150593986733705789500),(486,53331682918429),(490,15200626076826045120544),(492,96722330548270654896406560),(496,129361814882669232803545114),(497,7342826558471408634656746782941280),(498,12987052816778924843040),(499,1441218403963764753),(501,463919145969901590),(502,3514641),(504,297135835857889432578336325656),(506,72543592885137672176615456),(507,15052993577442018517068),(508,66194370657973198062354454),(509,118207768830094),(510,7600761199081552543776),(512,7785300018),(513,53882311598165),(516,1080943079433035808),(518,7017961338679986557122570189225990),(519,102265117949968),(521,4026990624),(523,68457675951880885720917219554778955808),(524,123323420558933362301591584),(525,10537320494),(529,62126165450784),(531,129205167112346),(532,4192877687674134084469291464281497243262525494),(533,1080943079164600352),(534,508960090381312032),(535,1396207697464320022),(536,544988887333396512),(537,62129386946608),(538,554661820739554943553971159065),(539,9150593986729276547159),(541,136353267228750),(542,1058470168655405131),(544,508965588275159088),(545,827014676889565655717609332750),(546,11142315338119445266446),(547,30226724577590380878692386),(548,9150666053125849710650),(549,72544035606949261717733408),(550,66526963523613),(551,1540278906820018198),(552,113802742186027),(553,1441218405239021600),(554,1585320401054597152),(557,986399379404070995),(558,111607611711530),(559,119861197455510),(565,62129588461610),(566,66526627979293),(567,47834259308566),(569,1360219032015683619),(571,1585320401323098144),(572,594278926303777245608735531040),(576,15772377302),(577,53332421509152),(578,70730425426523139070091278),(580,614085967375191324306421792800),(581,856729468851143229779579912251),(582,13208413754460539248678),(584,1585320400987529296),(585,61146921975065661993044060364001869858),(587,1040433780786118702),(588,114905475416096),(589,1360130521329647633),(590,14315218391732326776864),(591,931042746618446637806444281911),(592,1558296054712647754),(593,11585672271060797972506),(595,2434168957718266375670545084858400),(596,1585320401323098192),(597,1558295504352788506),(598,61478782627287066269870273448305115142),(599,4169441597198401200160),(600,166029410197518),(602,1116994974383800378),(604,871584749322847067938688024608),(606,129208053055695),(607,1040445321497026649),(608,66196584523972169838100502),(612,202317723639856),(616,72544035498873316356612128),(617,8855364939788736389152),(618,9150593984536696504378),(620,1657386792058101839),(622,85218325913687),(623,74962256307206969016918071),(625,100616052613262),(626,1035947774888296534),(627,1630361895557357613),(628,2176931999320914526222),(629,1080993118353580234),(630,15772385499),(631,8043618138999738548256),(632,8855364999164914704442),(635,8633553640495855812640),(636,871584748658485019619367772192),(637,12987052816778052313120),(638,1008908581581832225),(639,128650444234787),(640,14021083914119762370589),(641,74961001712418480406143034),(642,940939013525957965203383451677),(643,123707608768662),(645,1058459725644046382),(646,1035930181158748207),(647,1711434386438447196),(648,3383355),(649,3959816224),(650,1035928531555762223),(651,3959832618),(652,9150566931048664883227),(653,1040455772025569327),(654,8523413693780991590447),(655,11812519982),(656,132505043951662),(657,1040432130646196270),(658,123705125642286),(659,1044962122311065646),(662,194620672491619),(663,1884387),(664,1917155),(665,10738679854),(670,12550586414),(671,113811266027566),(672,84122707042350),(673,1058459724167700526),(675,1116978479159509025),(676,1058472919918108718),(678,14429692057),(680,129758144356398),(682,1035941725963894830),(685,10738704430),(688,85771571142672),(693,10537345070),(694,10335993902),(696,91269868142638),(698,13282196222757367775272),(700,13892821145),(704,14698094737),(705,9150666051479267508390),(713,544961395582771217),(718,8264961083726608728111),(720,1117015867520909405),(725,203417772113970),(731,72543814313632103021019278),(732,10335035415),(733,32989308706842),(734,131957301805228),(736,62126366777376),(744,481918149437308975),(745,213862125977699),(768,1117012564825276509),(783,916146359717779701518425276432),(798,1035945575932575886),(801,14315123789751604543522),(804,15089887040847405711394),(808,3547451),(810,12483526717),(811,120410886193306),(817,32989308665882),(821,3350811),(823,3514653),(838,3350827),(839,1080947483117223969),(840,123707340300430),(841,1116992773615460380),(842,871584748658467005220858331168),(843,3547439),(846,3187043),(847,1117012562409168989),(848,53330273763357),(851,3547447),(852,11806461172968749006865),(853,3350841),(857,203423812575353),(858,544997681010171936),(866,3547457),(868,123705595445390),(869,62126433886240),(875,120409074057386),(877,1540281106246066246),(879,103371644061157803948630038),(884,3481935),(885,3514703),(887,113810192122001),(889,871584749101432061770966245408),(891,1396148323836420118),(897,3514711),(898,842272098311438490),(900,1630365194696540234),(904,3514715),(915,120409141239991),(917,1414180314733232157),(922,3449191),(923,30789479956497),(929,3416427),(931,3481963),(934,127008761258150),(940,1441184320109936669),(941,827014676889547573699134742542),(945,3449203),(946,113260167282749),(949,1360149213027319846),(951,12986944727088460570656),(952,102816753819802),(953,16617195862012337906097615151594356742),(967,871584749912597875665628561425),(1025,7248511035),(1059,8265105217604838694970),(1076,916146359718113035518801985586),(1085,7261716727097430492021553135042639),(1087,203424282624101),(1088,806229552631603247),(1090,1441214006319906845),(1122,196819561537571),(1127,9150621011627119288416),(1130,9150666047626010296409),(1131,10738704526),(1135,3449209),(1142,120410886070415),(1148,3579078226248215167005),(1151,1558295504688332826),(1153,136351656902713),(1154,126458200187051),(1155,3481959),(1158,1116971880478548015),(1159,12618036867212570648598),(1162,1558296054712688666),(1165,32438814482449),(1167,1441214006924009504),(1168,8855419025868775497821),(1170,1080949679992578107),(1171,14905419600110645796898),(1177,1657386792527716369),(1183,118209782169742),(1185,175925820325936),(1186,1116992772810154000),(1193,96723215973965194959642656),(1196,1121523315238314134),(1197,11806997156850347401248),(1198,123708951314577),(1199,9150566928848098377817),(1200,13577312604388260962351),(1201,1441184870067208224),(1202,3514721),(1204,3579078221850168655904),(1209,3416379),(1214,981863890114289680),(1216,3481903),(1217,123154899664974),(1219,15772123323),(1221,1657439569421631536),(1223,120407060586646),(1224,131951865233469),(1227,1585320401255989280),(1231,15089981642829000548386),(1236,9150593984536427307062),(1238,3416445),(1240,102814606041230),(1241,1117015865104793657),(1243,13892845722),(1244,13893066912),(1248,12987016787981905428497),(1252,1657452763561164848),(1253,12617998514),(1254,1657386792460754961),(1262,277330306866150144393750110242),(1264,24830951459),(1265,2213825487468333629454),(1266,1008885487811043375),(1268,114363102445713),(1279,1008908581313396769),(1281,1035930179346415677),(1284,13208413754460270542886),(1285,1585381974309830688),(1286,1053968771675086944),(1289,3481969),(1291,1080993118353457324),(1292,123159933321309),(1293,129206173802669),(1295,1080987070167130256),(1297,62126366654481),(1299,120410080493651),(1301,1116994972370288697),(1303,208915330203708),(1305,123705327009934),(1307,995399433578709153),(1311,8486484158686758821927),(1314,108203325476540737525571663),(1317,1657386792460615727),(1321,123155772473377),(1322,837748151007264784),(1324,1117024661197946937),(1329,109411734719758510718410799),(1330,136349642858551),(1332,12617998496),(1334,13892796566),(1336,3506223),(1342,13208332681418425950255),(1346,131957301944492),(1350,15772434575),(1351,8855446079355061403737),(1354,15772287183),(1358,8855473096552094556231),(1360,1080992567254687822),(1367,13651612981694099316791),(1371,9150548933144977547322),(1372,131951059410991),(1376,118209782366265),(1378,1040449725315760270),(1388,927827290380279867),(1389,32438747373585),(1390,481918149437284378),(1397,50031738830877),(1401,1117015862554853409),(1402,1117015863091470423),(1404,1116981226327212048),(1405,10738679953),(1406,702645112874147868),(1408,123155772538913),(1409,1053968769124950074),(1410,594245071879327059109264850984),(1419,1117015867252736089),(1421,8265123242997524987979),(1422,7896134288640320413774),(1423,15100756113),(1424,109416642166248092570746954),(1429,8855446063958139985952),(1435,916185040805901156987932467227),(1448,13577312604388663763017),(1450,120407060521102),(1452,909812896971366493),(1456,1657386792527921199),(1466,129206173646957),(1467,120960977658039),(1473,13624410257),(1475,13577312603838975057999),(1478,9150639005135377129515),(1479,8855491099955487432747),(1483,13208413754460270772294),(1500,120410617757883),(1501,123705595478158),(1502,15839617250),(1503,102266863665302),(1513,175925820260384),(1516,109962371203209),(1520,100615851294873),(1525,972895730301067417),(1534,9150422813660022513722),(1545,927827291655610446),(1548,8855364996965891448886),(1551,14765744330),(1556,102816552403098),(1557,1396148323836420134),(1559,129207382007965),(1577,1630361895557636173),(1579,1085496717980950733),(1582,129205234262173),(1585,113809990828177),(1588,30225396254380090710122536),(1590,113810192154769),(1592,1035945575932321934),(1601,100616052621465),(1604,1040455773166624934),(1614,13892845725),(1620,7896044216647773003834),(1623,103371422700298189270614038),(1635,14698152081),(1636,118209782218897),(1642,12618117932005862875158),(1644,9150512881256066572303),(1645,13960339627),(1658,981886983817895994),(1664,6774938895399978805198602399047727),(1665,8634040080387332194393),(1670,8855121769051915493463),(1671,8486466127797655748697),(1679,9150593952648576835612),(1681,9150666047630171045977),(1682,9150593984536695742522),(1686,16644964449),(1694,10335994001),(1695,945838393240854617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2518804 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15142c284810001 0x93c0e78039000a 0x7cc4a14001909a 0xb4436286a70ca2) (w 0xa0404e800083cb 0x17aa000c24f00be 0x56c29682e30816 0x50c321825f0d3a)) (q (w 0xac406381990b72 0x1a9c32887630cc6 0xafc179827d04f6 0x22c4117809d011e) (w 0x73c0008857101e 0x142a28585049e 0x50e31b800180be 0x142a2825903e1))) (q (q (w 0x7ce12581f18b7e 0x29428c83a30199 0xc4425640cd8166 0x1cbc03a80cd0a5a) (w 0x65c0f0864904be 0xe240fe81ff04f6 0x2f4c05c85170f72 0x228c251825705a2)) (q (w 0x1d8c14a81f3101e 0xafc35d86a70ca2 0x7c41178511011e 0x142a2858504b2) (w 0x3360a1800100be 0x55a0a1c3f313d1 0xe426a415781ae 0x27c0ad825e83c3)))) (q (q (q (w 0x56e140809c813f 0x9ec0f8c199055d 0x203c04e851704fa 0x1d8c04f829502b6) (w 0x161404782bf0d4e 0x9640f0822f039e 0x33402f80050a8a 0x3360f2808e80bf)) (q (w 0x6000863700bd 0x285a02fc1290155 0x13aa0adc0010c66 0x56e0ad8c5706ea) (w 0xadc2f580c7144d 0x78615f8763045e 0xffc30d855308b1 0x179c2f582790bda))) (q (q (w 0x1a9c294822f0dee 0x7ce15f8763011e 0x129a124c5bd0491 0x215442284f1040a) (w 0x2cac0f9824b8ffa 0x52405f80910492 0x180c2a280390512 0x2fe0ad80050002)) (q (w 0x14a40cb859703c1 0x18cc05f84808293 0x55c3f040bf8002 0x2154425884503ce) (w 0x9424080390292 0xdd4187815b0b3e 0xe7460f4149817e 0x18cc05f83750292))))) (q (q (q (q (w 0x99442440bf8002 0x16f42a841499096 0x56e1fa884a82af 0x55c05f81e1848e) (w 0xf4059834082af 0x73c5de8aaf1116 0x16f405f82bf0ec6 0x19520abc1570302)) (q (w 0x1b143e181ed0af2 0x354108872904fe 0x21243d184cb02ea 0x91c06ac8551096) (w 0x7ce05f81570a16 0x7cc07d857914a5 0x198a0f9c1570a16 0xb4401e81d9018e))) (q (q (w 0x145a01ec88b0682 0x1d8c01e8aaf00fe 0x60411781cf057e 0x2fc0ab81f303c2) (w 0x120c1e18a9480ff 0x12bc44a41579092 0x8bc15f8763052a 0x1fd4059840883e7)) (q (w 0x1704395824985a2 0x1614047865103e6 0x55e5958157045e 0xf04048831d08dd) (w 0x5240638361020a 0x132c2038a55032a 0xe7c42588490242 0x7c2082c1cf021e)))) (q (q (q (w 0x9ec13e82b10276 0x27c14a80cd05e6 0xafc35386510ec6 0x7c611781cf011e) (w 0x15142c28157020a 0x9ec1804157800a 0x132c406819903fe 0x1dbc28b851303ca)) (q (w 0x8bc26981f30b82 0x23c2c28b2b02b6 0x6660ab801b0e3a 0x1cf419181550ae9) (w 0x119c1fb82e50d1a 0x12a421983630b62 0x81426589610922 0x212442284f10292))) (q (q (w 0x21fc0f888551096 0x1d8c0cc8039039e 0xafc38e87510d2e 0x1fc0ab801b011e) (w 0x180c00285450b0a 0x431980bf0002 0x35410a853e80ff 0x91c012807f0356)) (q (w 0x2fc0128156817f 0x1e8a05fc0010c66 0x81410880d703b2 0x13c40f384a70fc2) (w 0x1ff442a884b108a 0x10242c087d681ab 0xb4412385c103a2 0x2fc2a2860301aa)))))) (q (q (q (q (q (w 0x78206ac0050002 0x18cc05f80d50332 0x16043d140bf8002 0x35642589ff0242) (w 0xa54158813b055d 0xbcc13d827d013e 0x33435386510ec6 0x16140f1808f057e)) (q (w 0x151406a822f039e 0x1405f807f0376 0x2fc1348180813f 0x354319815681ab) (w 0x10f206ac09f0002 0x101c31584a1155e 0x1c443b182d10996 0x19415f803d0efa))) (q (q (w 0xf611781cf0036 0x60401e855b0765 0x2fc087807f0356 0x8c42f5403d813e) (w 0xd2c3358529019e 0xd8c48a856307ee 0x132c20384a90b9e 0x13c40a482050232)) (q (w 0x21544258849108a 0x1c443b181f110fe 0x19415f871d0ea2 0x161412c803d0036) (w 0x1fc0a280050a8a 0x27c05f81cf0072 0x18d4000863301aa 0x2d4419b40018002)))) (q (q (q (w 0x65c0288172800b 0x212c4e6846b0f46 0x964428885310aa 0xf6000801b0ea2) (w 0x58203fc4d11171 0x57c03c820b0596 0x1bdc1db84130272 0xa5404786a71856)) (q (w 0x7ac15f8763045e 0xae203cc01b0d76 0x35c119409f8166 0xd8422d40bf818e) (w 0x127c04040cf8bd6 0x96408884df00fe 0x23c353801b0eda 0x8bc00082bf0ec6))) (q (q (w 0x10b42fb80048103 0x14ac2f384e70b4e 0xa540a887430ea2 0x7ac15f8763045e) (w 0xbf2002c01b0d76 0x105c13d8b870416 0x14005844b10e6 0x13dc00d875109fe)) (q (w 0xd2419440058c06 0x2c1410982fb0832 0x190c324842100fa 0x179c2dd827b04fa) (w 0x2e40ce83c50bd6 0x144c43b852b05a2 0x204002880d116e 0x1bac00d871d0d76))))) (q (q (q (q (w 0xa540a8874300ca 0x9427b82bf0ec6 0x1601e8001045e 0x283459080cf1005) (w 0x1d8c05f80050322 0x40a88743057e 0x232002c03d045e 0x287c2db80f900d2)) (q (w 0x58c018802303ee 0x24412f8c7102a6 0x1954536857903b2 0xadc15880c70592) (w 0x96402c8555032e 0x8bc04786510d4e 0x31c0ec4023807a 0x10b44be85bb1432))) (q (q (w 0x6c3a889cd05a2 0xf4000800509ee 0x71404f848280fb 0x13dc03e8877112a) (w 0xf400080050046 0x1401184f707c6 0x40a88743007a 0x42406380da800b)) (q (w 0x110a011c10f0216 0x8c01f80510572 0x1d8c03286eb10d2 0x78c1178039057e) (w 0x1408781810666 0x31a2002c00104b2 0x82c0d0403d85ae 0xf4209835b04f6)))) (q (q (q (w 0x214c42a81eb08d6 0x6c35d884d10a2 0x288c3d9403d8002 0x96426f807880fb) (w 0xafc3b1852b0bd6 0x63a03cc22f0002 0x30c2dd40818c6a 0x194400d86bb08a6)) (q (w 0x2361178001011e 0x18d412c807900fd 0xf400084f7000a 0x6c35d82590102) (w 0xf4c30f403d800a 0x8c01f80510eb6 0x1cd403286eb10f6 0xafc3b18039039e))) (q (q (w 0x83203cc22f0002 0x96431a885704a6 0x1fe002801b0eda 0x20608782590665) (w 0x137c37b80bf0b71 0x1fc04786a704b2 0x1431a8001007a 0x21a431a8078813f)) (q (w 0x1d8c0028081045e 0x964176807f057e 0x401e809f0072 0xfc1dd8844800b) (w 0xc741b083ab0786 0x29f43848a4b03d2 0x2c0c429885502ba 0x1a5c00d875110a2))))))) (q (q (q (q (q (q (w 0x1d0c15f8735011e 0xf6002800102a2 0x403cc5c11175 0x145a03fc03d000a) (w 0x27e1178081833e 0x7940ae822d039d 0x27c40588b500fe 0x1401e822f052a)) (q (w 0xafc34b86a70ec6 0x1fda002c001011e 0x23453282cf0ad6 0x2e2a2800b0502) (w 0x56a011c0570045 0x66c06380e10012 0x9fc3d187c30252 0x1d4442581a5139a))) (q (q (w 0x214c03287110036 0x52c004c8550002 0x7d2004c0090c6a 0x145c02b81fb032e) (w 0x26004822f0a26 0xd6201ec0230301 0xbd423084c50436 0x215c22484b50a1e)) (q (w 0x6c3be810f04b2 0x44298009007a 0x2401e863510aa 0x1fc011800880ff) (w 0x8e09d84728013 0x9ec2d382d90925 0x81448f86cb0d6a 0x15143fe885310aa)))) (q (q (q (w 0x6c3a886bb000a 0x22ea002c0010012 0x1d8c1178295095e 0x18d426f407f857e) (w 0x8bc040807e817f 0x160008009000a 0x212c19680250209 0x40048205000a)) (q (w 0xe1c027407f90aa 0x215c129850f0402 0x292c2d3807f0c6a 0x21344298855040a) (w 0x6c3be875104b2 0x404786970046 0x20404b404f8012 0x8bc0048001000a))) (q (q (w 0x2fc4a1407f809e 0x400d86bb04b2 0x13c10f807f009e 0x23c3538651000a) (w 0x31414440058012 0x10bc2b840098672 0x162c1d7404f8122 0x126c499804307a6)) (q (w 0x42c027810880ff 0x50a027c10f00ae 0x29f41a887a3063a 0x2064288b030242) (w 0x27411782f30ba1 0x2ff42a683ac813b 0x215c25a884b1a4a 0xb4404640bf84b2))))) (q (q (q (q (w 0x1431980bf011b 0x212c0408180817f 0x1cd405f81cf000a 0x2fa040c001057e) (w 0x25c040809f007a 0x1201ec001017e 0x18dc01e40818c6e 0x34579403d800a)) (q (w 0x13e027828114ca 0xf40058081022d 0x1aa420786548017 0x6c35d885708a6) (w 0x12005c08d0016 0x23c3538637009e 0x12d201ec0050016 0x2c01c8259108e))) (q (q (w 0x13e01e8281019a 0x25c027809d10ad 0x20401e800b0002 0x1f52000c0050c66) (w 0x10b2002c7b50236 0x20fc41a88330996 0x1ca005c0011056 0x94005403d8002)) (q (w 0x1c4459b88fe809f 0x1d0c15f876300ca 0x262a040c40702a2 0x1540fa83bd03f6) (w 0x27340cb83610f46 0x2c0c2d3846b0e12 0x214c42a88511096 0x5443a1801b0ea2)))) (q (q (q (w 0x23611e851280ab 0x19541ad84510555 0x2a449f841b018e 0x7ec289409d80b2) (w 0x27431e80310a7e 0xf402d805900aa 0x336c033818480ab 0x15c40fb81a9136e)) (q (w 0x164027816d0a46 0xd4c299404f80aa 0x13c02ac039021e 0x15c2b889b680cf) (w 0x43c039806702da 0x18d4027c001009e 0x1e8c515839680cf 0x1a44007409d90aa))) (q (q (w 0xd6c0be8287051a 0x13422484130a0a 0x1df439a87430caa 0xafc0a886510e22) (w 0x19c04780650036 0x402c8159004a 0x15402d803d009e 0x15601e8549001f)) (q (w 0xf402dc53104b5 0x13c31a8055001e 0x222c040889e801f 0xd4c008884b141a) (w 0x13e024863d06c2 0x1faa02ac3671095 0x19e451888b01ea 0xf42a181dd14d9)))))) (q (q (q (q (q (w 0x13c290893e8103 0x3c0408637004a 0x3c3198059007a 0x147c2ec825c809f) (w 0x14c42938c890e9a 0x13c0b6800f0102 0x170441f400f807a 0x206054850c809f)) (q (w 0x3c01e809f897a 0xda41e182ba817f 0x8141cc8b97033e 0x228c44e8a0d113e) (w 0x1cd405f884b1142 0x2bf2061c00f057e 0x27455c842b0716 0x42c3648a33025a))) (q (q (w 0x2565158094813b 0x170444a8cd50fad 0x2440518025012a 0x1240328703013a) (w 0xf40408d2d0186 0x34c5dd4081801e 0x8141c587f7012b 0x30c0408857117e)) (q (w 0x20602c8d2d001e 0x24fc04ec8810a29 0x27408640c38152 0xfc029829e813b) (w 0x3365c1895c818b 0x16408784e3000a 0x34c00c40cf913e 0x3ec05987ea8033)))) (q (q (q (w 0x235c066801281ab 0x6456e82cf01aa 0x43c2718109018e 0x2040078d2d019e) (w 0x6602c80bf007a 0x32c01a808908ed 0xb3c3508759099a 0x1aec03289650cde)) (q (w 0x62411d40358036 0x20601e801910ae 0x34c044c0350fed 0x44458880f112e) (w 0x7f41d240bf8312 0x71c0c683350516 0x33616880b917a6 0x201445185850b7e))) (q (q (w 0x1df435d800f019f 0x6401280bf0036 0x6431b803d0102 0x3e601280be81b7) (w 0x67c061845d0c79 0x6431b889f113a 0xf406d808101f2 0x27942424105801e)) (q (w 0x1ee410181d48223 0x18dc0884117971a 0x3e4082803f00a6 0x36c01e80190102) (w 0xd4c0844019801e 0x64087803900b2 0x1a5c16583b88033 0x81404786cb0846))))) (q (q (q (q (w 0x42e0882a80a7 0x206000883f001e 0x9400c80a900f5 0xc142bc87e880f7) (w 0x12416880af0862 0x12fc012807b00aa 0x138a057c03d0032 0x1f3206dc1231306)) (q (w 0xb442f780db086a 0x15402480af00ce 0xe7c01e802500f6 0x4160698be081f3) (w 0x122c28c871107c1 0xbac11080a3020a 0x228c34f840705a2 0x15407c8897101e))) (q (q (w 0xe7c012807b0092 0x6401e85850a8a 0xfc49f804880ab 0x318c1108117002a) (w 0x1fdc34b80d3020a 0x203c44b8035011e 0x9405788571162 0x1542a2800f073e)) (q (w 0xbda00ac03d0032 0x36c11087cd051a 0x944458aeb0fd6 0x212c451889f033e) (w 0x1514007839f002a 0x5601e801900aa 0x81403785d30939 0x1ff442688551092)))) (q (q (q (w 0x1f5c02c869080ab 0xa34238826280df 0x17042f7806f05a2 0x394012804900aa) (w 0x542c28545001e 0x1eea02ac03d0032 0x15203dc7cb01ea 0x28aa02ac0150c6e)) (q (w 0x7a4211803f0d22 0x2be047869710aa 0x11c40cf805300dd 0xfa41df406f9a06) (w 0x1a4403740db81ba 0xfc06d831d0db6 0x101c4f080af03d2 0x1a5c3b1838d10fe))) (q (q (w 0xafc02481530e06 0x62c2c18065011e 0x15140078001004a 0x1542988193002a) (w 0x5431b803d0032 0x22fc1f78a9480ab 0x215c00a800f0b82 0x14c185406f80aa)) (q (w 0x22c4407806f171a 0x3c000805510ae 0x5600a80190a8a 0x1cc4ff810509f9) (w 0x28c37740198002 0x32740878a531602 0x33d419a4053821e 0x9c27140558caa)))))))) (q (q (q (q (q (q (q (w 0x1ec037c217004f 0x1340e780550226 0x14c0878c9d004a 0x2be000801500e6) (w 0x225c28c86010329 0x43c64e80af10ae 0x5600a8025039e 0x34c63140af8c6a)) (q (w 0x36e0e6865502ea 0x27340698c630f45 0x1d4406d88530caa 0x19400d835b12ca) (w 0x3c42a884b040a 0x73400540db8a5e 0x27c007400b8a5e 0x4153400b8016))) (q (q (w 0x2a3c150409f801e 0x28c01285c1112a 0x1e406280c3013a 0x3c0478b2b0d2e) (w 0x2e06d800b013e 0x13e000804f1055 0x2a5401283c309dd 0x2a3c09484e280f3)) (q (w 0x132c4b482eb1572 0x1242e0880d112a 0x1640128ac50786 0xe7c03c837d152a) (w 0x3c59585850a8a 0x5d2005c00b0102 0x1b2c32a80b30b82 0x2cac0328965004a)))) (q (q (q (w 0x2bac1244079801e 0x1e442a8895171e 0x18cc007800b004a 0x14a005c0af002a) (w 0x2c00080730c6a 0x288c3dc400b802a 0x2f45bb814c801f 0x104c1db86550422)) (q (w 0x1184262825104f2 0x6c05b831b0e3a 0x34b4023835d0152 0x2a424b803d0152) (w 0x8fc3f24015807a 0x21bc02880bd127e 0x541e782b90ffe 0x304a00ac03d0016))) (q (q (w 0x11e58e812f04ce 0xdb43f8856b04d5 0xc6c0238483079a 0x6c3a8871d016e) (w 0x304a029c0650dd6 0x10b4028812f16aa 0x2c1e784f10572 0x8741d48ca880a3)) (q (w 0x1aec02880b700a6 0x54024800b0036 0x1e601e8d2d0b0a 0xa4c05480e10ad9) (w 0x2dc023831a8103 0x28c2a040478016 0xf40288046813b 0x83c1124047802a))))) (q (q (q (q (w 0x119c0298441068a 0xcc1c2801709b2 0x1d4439a8047079e 0xbe400d82bf0e3a) (w 0x1e429880150092 0x20200ac03d0016 0x2c0548bbf02da 0x15c0da81f48067)) (q (w 0xfaa023c51303f6 0x14604880a3151e 0x22ec18b8153177e 0x215445b8a9d008e) (w 0xcc024800b10ee 0x14c200ac03d002a 0x540b682f905be 0x56005803d0066))) (q (q (w 0x11e00080331069 0x2bd43e6828d0c25 0xe4c46787ad013a 0xb7c02d40539146) (w 0x20d4029805b82da 0x1db43a8886d0002 0x228402380490036 0x1eb203cc0150016)) (q (w 0x144c0fd8211026a 0x144c2e383088103 0x2efc04883eb08c2 0x283418b854b02a6) (w 0x21b4425889d064a 0x1cd400d86bb0016 0x227c0008835057e 0x27c29882f8813f)))) (q (q (q (w 0x11c02480790102 0x5441a884b1142 0x9d200ac00b0002 0x2a4211827902e2) (w 0x11e41e78ad8808f 0x155c2d18b8d034e 0x38401780d308be 0x65c11c8147008e)) (q (w 0xfc0a9893f0ed6 0x2b0434b817904ea 0x108c365808f04f2 0x81401e80a90016) (w 0x51c0b8402f802a 0xd340698ad8808f 0x6fc02385450496 0x24fc0a9876b0472))) (q (q (w 0x9e401f827504e6 0x108c36581790046 0x6c0478697040a 0xf4054800b002a) (w 0xa92017c02f0c06 0x203c253404782f2 0x1e61e78205034e 0x5400584d31089)) (q (w 0x15a435582908103 0x10cc05084a707ee 0x9041ea83cf070a 0x1d4426484230d96) (w 0x8c04082050036 0x29c404789650d2e 0xbc0248d2d0c06 0x5e2017c0150002)))))) (q (q (q (q (q (w 0x2a401f804b1572 0x2a428680148103 0x2ae4274409f807a 0x38449f803f0096) (w 0x259450540a190aa 0x31c01083e100da 0x2f449f89251242 0x2a40fd8ab90096)) (q (w 0xae41aa80468043 0x11ec206406d90ee 0xf8447c80450e22 0x1fd449080c713c6) (w 0x12c05e893f124a 0x1f5c5ec802100da 0x117c18e83130162 0x27c4ac80a1112a))) (q (q (w 0x540548bbf02a6 0x21dc42a88ad101a 0xf4696802f0016 0x22dc028850c8043) (w 0x116005804910ee 0x8ac26d84d71609 0x5f40a0831f03fa 0x4a4048835b0ba2)) (q (w 0x43449287f501fa 0x1edc02580b3198e 0x38445d8b8f0936 0x144438e88770902) (w 0x124047869710aa 0xbc00a80210016 0x2f8404c840880a3 0xd43fa80d30166)))) (q (q (q (w 0x840228051112a 0x2034456885510ee 0x2c00a803d005e 0x60a00ac0151656) (w 0x38469e402180ae 0x1fac07687cc805f 0x1eb402480bd044e 0x1b143b6839300a6)) (q (w 0xb54047801b1426 0x212c00088351146 0x215a022c00b10da 0xcc2404051814e) (w 0x2a8415e4053807a 0x241c2b28a450876 0x1f4046800f05aa 0x124005805100a6))) (q (q (w 0x5ba007c03d0066 0x3e00a800f01c2 0x2c00783570079 0x214417487a280a7) (w 0x1b60058857108a 0x1e9c19281771411 0xb5448385130422 0xf74195808280fb)) (q (w 0x173c5cb81c90396 0x14ac246806306b6 0x1e9c43a821107ce 0x284c0a8800b0002) (w 0x231404786c50e8e 0x18e16a89070aca 0x1f40318a450135 0x241c509800b0aca))))) (q (q (q (q (w 0x1b243fb406385aa 0x844147891b007e 0x2c03188790f72 0x15ac3e940638a4a) (w 0xedc1ad828d1406 0x18c45c87b30422 0xb54509852500da 0x21ac042836e80c7)) (q (w 0xe0c68786de80fb 0x1f6156807d064a 0x21fc03180910146 0x1c0c3b180530092) (w 0x540078065057e 0x9ba007c03d0016 0x7ec03483b704f2 0x14e00a85250a3e))) (q (q (w 0x2440518d0d07d5 0x22ec18b815300a6 0xcc0248a9d0902 0x22dc0058877007a) (w 0x28ca029c00f117e 0x24423887d700ae 0xcc024890f0606 0x1943818053112a)) (q (w 0x3c43b88b7117e 0x3e0058015007a 0xb3c06581b90eb1 0x3a029c7ab0f36) (w 0x184a007c0150c6a 0x2740548ab71456 0x214403685650a4a 0x13c007406390ae)))) (q (q (q (w 0x20e31a801480d3 0x144a042c17b0029 0x144007808d9572 0x21600a8635010a) (w 0x14600785c100a1 0x12c02482290215 0x21dc45b88951992 0x2c032870300a2)) (q (w 0x1a400a812d010a 0x1a6005835680a3 0x284c03685c1001d 0x144c42a408585aa) (w 0x3c0288ab9010a 0x18d401e805b0106 0x13e027800f802a 0x28aa028c12b00dd))) (q (q (w 0x5421180510b82 0x1f5a02dc00f009e 0x12c3fa84e301da 0x2152042c12d0166) (w 0x6c35d8085011a 0x16c45f8855002a 0x214a007c04f001e 0x3a00ac7a300fe)) (q (w 0x54422400f8106 0x28c15640158016 0xe428684810122 0x1c0c0008073039e) (w 0x21b444e832500ca 0x34b402281cf0016 0xa7407f404f801e 0x81411b80910146))))))) (q (q (q (q (q (q (w 0x2274022808f064a 0x6404b886d1146 0x73c087804f1a5a 0x3c005800100e6) (w 0x11628080c08033 0x25cc4d68063009a 0x544509871111be 0x27416a8065057e)) (q (w 0x3c039817b02b2 0xcba027c0190002 0x24405981ef008a 0x26b4037817b0a1a) (w 0x54438888df12e6 0x2c0e78065057e 0x40078073021e 0x1ba022c04f0032))) (q (q (w 0x3c039804f821e 0xa344a1405b8002 0x151a031c8bd0faa 0x21c0ac80770566) (w 0x564009406f85a2 0xb54509806d00de 0x1be00780450032 0x1e643e38565040d)) (q (w 0x16c4a1828d0fa6 0x1ba435d806d1a02 0x73c16a801b1426 0x11455c800f0016) (w 0x320a00cc01900de 0x1cc0878027804e 0x2cc580800f0002 0x14403d4045801e)))) (q (q (q (w 0x134089850500aa 0x5443888973135a 0x5ec05981cf00ca 0x40078073008a) (w 0x294c08280fa808b 0x114000800f00e6 0x4c051802080a3 0x13c028402182b2)) (q (w 0x13e007800100e6 0x157c2b18b750b95 0xe424082ad063a 0x19438182d51426) (w 0x18a02ac00f039e 0x54c02a8015033e 0xa4048834703aa 0x235c083803f0056))) (q (q (w 0x1ba435d801301a6 0xb5400d8a131302 0x1440108ab9021e 0x3c00080730032) (w 0x1a3a00ac04f008a 0x44c3eb4019804e 0x2cc02587f509c6 0x43c00a8019021e)) (q (w 0x56000800f00e6 0x2c04073811f01a9 0x43c013801981fe 0x18d400080730043) (w 0x249a007c00f002a 0xb4451780158662 0x1df427d8513038e 0x29c428889650d76))))) (q (q (q (q (w 0x11631b800e804f 0x144c05c81fd0509 0xcc0188656809f 0x14600780c901c2) (w 0x28641e580bf0169 0xf4068865500a2 0x189a006c00f001a 0x71c145820902d2)) (q (w 0x258c23684e10bde 0x228c3f583d90f5a 0x1df427c884b100a 0x2c00d86bb0e3a) (w 0x14632a800f0b7e 0x28c019898f0092 0x28c20d4055807a 0x2c02884e480b7))) (q (q (w 0xf4051805500b6 0x21e41e88af880a3 0xfe404881070312 0x1c7406b80e708aa) (w 0x17bc21a40558036 0x228c3e682d100c7 0x15402e406d9096 0xcc0248b1700da)) (q (w 0x1614028803d0016 0x228c0eb87cc80bb 0x1aec38e86f31096 0x17400d806f8016) (w 0x146006858500a2 0x21d43da83d106d5 0x2c149405d917a 0x22e4020802c80ef)))) (q (q (q (w 0x119c21b880f10f2 0x12443f805d08d2 0xb5437482ef00ee 0xafc3b180650e22) (w 0x4dc170402d8016 0x16c58b800b00aa 0x2c00d871d09f2 0x10601e80330092)) (q (w 0x314c20183070a95 0x71c1928a2f09ce 0x2274506889f05a2 0x212c402886d1146) (w 0xf401980490082 0x241c00d877d0d76 0x10600582d50e8e 0x16c32a802d0795))) (q (q (w 0x6c020806f0146 0x36006803d00a2 0x20d441780271081 0x441587fb106e) (w 0x28c01740278016 0x1f64099804e805b 0x215c458880f10f2 0x29c44b2802d0312)) (q (w 0x106005801b0d76 0x212c40280cd1145 0x1df435d800f0b7e 0x28c286404f8036) (w 0x1ee2028c00d004e 0x144281818904ae 0x6c35d804f0082 0x34013800b0b0a)))))) (q (q (q (q (q (w 0x249c20f82e4809f 0xb4431485e501d2 0xd9416985ef0a26 0x283444f819f0b2a) (w 0x201443688a3113a 0x1df43b6884b1132 0xb543a389070036 0x14600582bf0ec6)) (q (w 0x70c05b82870005 0xf4439b83e70936 0x21143d180430406 0x29c41f6800b109a) (w 0x23c34b801b0d76 0x1e9c56d87e48007 0x2c66c811680ab 0xeb4133850280b7))) (q (q (w 0x62402d405d8016 0x23c34b80510082 0x1060068027009e 0x259403480bf0971) (w 0x227a013c02714e2 0x222c0678a0d14c6 0x1aec007884b10da 0xb543a3801b0efa)) (q (w 0x1e9a013c0270016 0x9a027c7c70b26 0xb7a006c00d0082 0xcc17c402782da) (w 0x2c01e80270a62 0x2a4017400d801a 0x2c5c1bb806c804f 0xb4059804d004e)))) (q (q (q (w 0xdec3d04027807a 0x2b02019c0011056 0x12469f84130d66 0x263c27c83fd0caa) (w 0x144438e800b0146 0x10615f876300ba 0x5e422282030f69 0x24fc5df803f02a6)) (q (w 0x1e62028c6970152 0x2c5c1b583d10552 0x35c61780510092 0x1a54027811d098a) (w 0x1444047871d0082 0xce019800b00ba 0xcc42b837b0f71 0x1eb2019c00d004e))) (q (q (w 0xcc020c84b06f6 0x3322013c00d004e 0xce24482b50252 0x347c3de87cf0069) (w 0x13201ac47d12be 0xf40598033089a 0x22444b404f804e 0x13c028c8b1101e)) (q (w 0x9c01e80b30066 0x1fac16783ca8067 0x9c05980331096 0x34c5f0806e8067) (w 0x9c00d8033007a 0x215c23e8002809f 0x80c1e880468007 0x2fac029831d0086))))) (q (q (q (q (w 0x11a401a80490146 0x154230801b0d76 0x14400582ef0006 0x2c02782ef0006) (w 0xcc01e8027001a 0x18dc00680330082 0x4140454003801e 0x114000800300e6)) (q (w 0x19c0ca83408017 0x294c0e7802d1432 0x43c5808c83018e 0xc27e800100e6) (w 0x3c31980450016 0x182001c1b10003 0x2005c89d0322 0x2c44f400d9852))) (q (q (w 0x3e11a80008017 0x2013c1af0001 0x38c0004033836e 0xf606f8000806b) (w 0x2020c0d90001 0xb1400040438586 0x11e1608000808b 0x2027c2c70001)) (q (w 0x272c0004051835a 0x15662e800080a7 0x202dcbb90001 0x1dc4000405d94d2) (w 0x19e0a7800080c3 0x2034c1a30001 0x23b4000406d85ba 0x1de29e800080df)))) (q (q (q (w 0x203dc7050001 0x109c00040839362 0x21e4c38000810b 0x2044c2710001) (w 0x1b5c000401d803a 0x23639380008117 0x204bc35f0001 0x141c00040999372)) (q (w 0x22840bf87f48003 0x20ea04dc80d115a 0x306419e409d88d6 0x2865508130813f) (w 0xc62053cb17030d 0x101c181854b0c0a 0x227c16a852b120e 0x21f444e83251116))) (q (q (w 0x20f404e883e815f 0x2c60cb800c813b 0x1f1a05ac09100f9 0x13a05cc76502ca) (w 0x9b40fc40bd8006 0xc05e807700ae 0xf2a001c03d012e 0xe6c1c74057872a)) (q (w 0x26040ea4077947e 0x10a41f2409785aa 0x12441a89a906d6 0x40205ec0eb1082) (w 0x13c030816b004e 0x152013c27304ee 0xc8400a40558592 0x277430782f1066a))))))))) (q (q (q (q (q (q (q (w 0x1db4032896509f6 0x1b140e3801b0efa 0xeda00ac5ef011e 0xb9c00a835b133e) (w 0x22b200ac06512ca 0x18629b853916c2 0x65c02680410085 0xb2404481530ed6)) (q (w 0x108c365888504f2 0x265c44b40bf8006 0x4fc2d540c19146 0x137400840c3827a) (w 0x222445185a1112e 0x3260588096818b 0x1dcc0e983870941 0x19a05dc3270176))) (q (q (w 0x2bea028c04700a2 0x115c28d40cb807a 0xf3c3eb405b80b6 0x27c18d80b904fe) (w 0x16c50c83b512b6 0x14c400681970062 0x434041808f0d8a 0x21405980030096)) (q (w 0x17c084405b8092 0x10e402fc04b021a 0x129c550405b80b6 0x1d441aa81390b9a) (w 0x6c04b83710b3a 0x294041c2b91572 0x340cb8029021a 0x16c00185450c06)))) (q (q (q (w 0x1d94365409f810a 0xd5409183b5094e 0x25c04186570212 0x340cb80310052) (w 0xae455c85450c06 0x23c34b802300b6 0x16e0018085013e 0x2d6400b899102cd)) (q (w 0xfec050809d0016 0x12c02f81970062 0x1944b2800d0166 0x1aa005c05b010a) (w 0x2c55c805b0162 0x5c1ca400b8006 0x26c4b286cb0eca 0xd40208a1900ca))) (q (q (w 0xc0058017818e 0xd6040893e8017 0x1dac08a4041811e 0xc4126865702a6) (w 0x13c023807b032e 0x2bec0868129003a 0x10a023c0b30096 0x2ae40f682c900a2)) (q (w 0x1b140328965008e 0x13e020808f0d2e 0x2fc0a983550385 0x11c14c8ab90112) (w 0x1944b28041009e 0x2c04786c50d2e 0x2e00180170006 0x1eaa004c0590011))))) (q (q (q (q (w 0x11bc203888b1382 0x1b1450c831d006e 0x2ae4091851b12ca 0x2ac2988065011e) (w 0x264012805f0122 0x240248a6d010a 0x1eea004c00b0006 0x256c13f87d7110a)) (q (w 0x2ae403b8370802f 0x29404e8017024a 0x21404c8025032e 0x2594001800d14da) (w 0x2c04786c500ca 0x221402640098012 0x2640558123006e 0x1b1402f8ab914da))) (q (q (w 0x2c0018009011e 0x2a45364009807a 0x1dac0cb8044802f 0x224536815304da) (w 0x1b2c21182c904f2 0xde04786970006 0x29b44cb80a3151d 0x259401b88a1112a)) (q (w 0x2c012801700ca 0x322004c03d0012 0x43c084803f040a 0x48402587b68017) (w 0x43c084800b1142 0x84004800b8006 0x26ca004c009007a 0x15140e0842300f2)))) (q (q (q (w 0x4a446a40218366 0x2ae40fe80cb00e2 0x296445f84fb076e 0x7042a280211142) (w 0x1db403289650366 0x23c34b80230036 0x77a010c0030012 0x14c4481851d0846)) (q (w 0x29b40428091014a 0xde01080090006 0x251435a83c70f1d 0x24c3498a591366) (w 0x2ac55c8123076e 0x124536809900be 0xdc012806512ca 0xf401080090006))) (q (q (w 0x1b2c164808c8043 0x1f5a01bc0210006 0xb24204833f005a 0x22fc047808d0d8a) (w 0x2400180371142 0x28c081402d8042 0xa3403f87cd0f5a 0x34b443688a3113e)) (q (w 0x1a5c3a882c9010e 0x6c21186cb0dd6 0x240018065011e 0xe9c05d40378042) (w 0x131c1d084ab00ea 0xdac203836f0db6 0x1044438d230536 0x1bac381871112ca)))))) (q (q (q (q (q (w 0x228445f889500ca 0xdc43b88ad101a 0x840048003005a 0xf0c66d8042805b) (w 0x28c58b8caf016e 0xb2401a8a6d0122 0x19404786cb0e06 0xb401280090006)) (q (w 0x34b445040218042 0x2601e80090042 0x2e004803d0015 0x2c0878c830031) (w 0x18cc004c009007a 0xb2412283888017 0x240c151822300a6 0x1cc0868091014a))) (q (q (w 0x23c362800d0052 0x2cc1ca40198016 0x20d435484530f5a 0x1b1400180191146) (w 0x13e200cc00b011e 0x43408480ab0246 0x2594006802900be 0x64024800b00ca)) (q (w 0x21b424d87ac8043 0x34010819700be 0x6404786970006 0x13b450d8a368043) (w 0x9c007808d06fe 0x8403480a9020e 0x6f4121400f8902 0x9d40338279052e)))) (q (q (q (w 0xac2ab82c901ee 0x12c5468033010e 0x2a449f802708be 0x29a013c6330022) (w 0x2cc57d81291432 0x1bcc5f084f8805b 0x1944b2802d006b 0x2431980270092)) (q (w 0x104a013c00f0042 0x2f843e6828d00aa 0x9c451800f00ae 0x3e01080090c66) (w 0x14ec212860907e1 0x100420983fd0636 0x9c19a88a2804f 0x4dc1c080ad0c66))) (q (q (w 0x1314077822309ea 0x22c16483ff0822 0xa404684c3183e 0x24fc083802f0056) (w 0x1f32013c4390152 0x2c5c26088a300c6 0x22c04880a3003a 0x234018810d0592)) (q (w 0x24013865700de 0x543d340278042 0x12c410187af0f72 0x56047869702f2) (w 0x227c4458b1b069d 0xc742a2801510da 0x2a422f82930096 0xc49f800b007e))))) (q (q (q (q (w 0x8400780270b7e 0xb437940158012 0x2440518b17195e 0xbe03289650e06) (w 0x70c4f280350091 0x21b2018c33b02a6 0x4600880c5015e 0x1944b285310061)) (q (w 0x46008808f0d2e 0x4a450c80a700ad 0x41c01f80110166 0x54005802f021a) (w 0x8400780270006 0x286424c87ea801f 0x16418e8123077e 0xb6c203844f0132))) (q (q (w 0x2f410c8953086e 0x1b144b285bf0006 0x17c00d876d011e 0x1c0c00582bf0012) (w 0x124007802500ca 0x2e00c80ab0122 0x2c2a289050019 0x3c536800f0032)) (q (w 0xf9c223835a8017 0x30c4be83db0406 0xe440168187016e 0x1db43b18caf0182) (w 0xafc38189650d8a 0x2c5c032808f0036 0x24405480a30c66 0x3c01280090006)))) (q (q (q (w 0xf40078a6d0016 0x2e02580fa8013 0x424006c0290019 0x46004810f001f) (w 0x4240088c830015 0x2601e8009021e 0x4b4636400b963e 0x562b084128023)) (q (w 0x5200cc6350011 0x18dc4ad40158e6e 0x64481808f0d8a 0x252010c0030012) (w 0x860048021001a 0x540bc828d1219 0xfc0258635011e 0xec054893f0002))) (q (q (w 0x1ea42c987c8802b 0x7402240279112 0xdc401f8197021a 0x9e404481530386) (w 0x10241db86970592 0xc3198ab9011e 0x3c40cb806c803b 0xb640268007024e)) (q (w 0x904164825904c2 0x151405a8000800f 0x2341308007009a 0xedc01380610592) (w 0x2c7c55c80230812 0x23c34b80650e06 0x18dc00a801b0ea2 0x240108b1f003a))))))) (q (q (q (w 0x98402640018006 0xfbc1df40079572 0x49c1568007063a 0x29b404c80590122) (w 0x9c0328703004a 0x4401080170032 0x600180090002 0x2410b812b001d)) (q (w 0xc5407940018002 0x76c0098a850b7a 0xac641859f0c6e 0x240428033003e) (w 0x43c02e800b0212 0x27242ae40078002 0xd1c00281530b4e 0x18dc01f868f1572))) (q (q (w 0x6403e82ad063a 0x1bc29880910012 0x42400581070072 0x1a5c5388703021e) (w 0xc00d8751011e 0xe00081cf000e 0x2400182170019 0x264000810f0212)) (q (w 0x1e8001021e 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h55 h57 h59 h61 h62 h69 h73 h79 h95 h96 h97 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2518804 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3995,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1189,Z2065,(R (R Z3016 u121 121) u126 126)⟩,⟨⟨Z460,Z4117,Z460,Z460⟩,(R u32 Z1401 32),Z2245,Z3500⟩,⟨(R u79 Z761 79),(R (R u32 Z1632 32) u64 64),(R u63 Z2399 63),Z3721⟩,⟨(R u18 Z985 18),Z1905,Z2697,Z3875⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4027,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R Z1234 u96 96),(R u34 Z2125 34),(R u62 Z3196 62)⟩,⟨⟨(R Z533 u15 15),Z4137,(R Z533 u15 15),(R Z533 u15 15)⟩,(R Z1441 u96 96),Z2278,Z3574⟩,⟨(R u32 Z797 32),Z1752,(R u128 Z2478 128),Z3760⟩,⟨(R Z1044 u5 5),Z1959,(R Z2751 u125 125),Z3901⟩⟩,⟨⟨⟨Z307,Z4048,Z307,Z307⟩,(R u18 Z1299 18),Z2175,Z3321⟩,⟨Z614,(R (R Z1496 u95 95) u125 125),(R Z2327 u125 125),Z3617⟩,⟨(R u18 Z890 18),Z1799,(R u98 (R u82 Z2586 82) 98),Z3801⟩,⟨(R u18 Z1082 18),(R (R Z2010 u111 111) u119 119),Z2871,Z3923⟩⟩,⟨⟨⟨Z362,Z4088,Z362,Z362⟩,(R Z1364 u59 59),Z2223,Z3434⟩,⟨(R u79 (R u69 Z659 69) 79),(R (R Z1552 u96 96) u126 126),(R u62 Z2349 62),Z3670⟩,⟨Z938,Z1852,(R (R Z2646 u119 119) u123 123),Z3835⟩,⟨Z1130,Z2033,(R u57 Z2921 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4005,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1196 32),Z2077,Z3087⟩,⟨⟨(R Z483 u2 2),Z4122,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u32 Z1411 32),Z2253,Z3521⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),Z2446,Z3733⟩,⟨(R u82 Z999 82),(R u34 Z1917 34),Z2707,Z3879⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4032,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,Z1241,(R u34 Z2134 34),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨(R u79 Z557 79),Z4143,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1452,Z2294,Z3582⟩,⟨(R u79 Z808 79),Z1765,Z2488,Z3764⟩,⟨(R u69 Z1052 69),Z1967,Z2756,Z3907⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u15 15),Z4055,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1311,Z2192,Z3328⟩,⟨Z625,Z1500,Z2331,Z3632⟩,⟨(R u82 Z909 82),(R u34 Z1810 34),Z2598,Z3809⟩,⟨(R u18 Z1089 18),Z2015,(R (R Z2880 u55 55) u64 64),Z3929⟩⟩,⟨⟨⟨Z400,Z4103,Z400,Z400⟩,Z1370,Z2229,Z3446⟩,⟨Z694,(R u63 Z1566 63),Z2359,Z3684⟩,⟨Z950,(R Z1874 u5 5),Z2654,Z3841⟩,⟨(R Z1153 u55 55),Z2042,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3951⟩⟩⟩,⟨⟨⟨⟨Z146,Z4017,Z146,Z146⟩,(R u32 Z1202 32),Z2091,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z512,Z4127,Z512,Z512⟩,Z1418,Z2257,Z3538⟩,⟨Z788,(R u98 Z1736 98),(R Z2456 u64 64),Z3739⟩,⟨(R u82 Z1009 82),(R u98 Z1932 98),(R (R Z2722 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4039,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u57 Z1251 57),(R u98 Z2151 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z572,Z4149,Z572,Z572⟩,(R Z1469 u61 61),(R Z2302 u61 61),Z3593⟩,⟨Z816,Z1770,(R (R (R Z2539 u81 81) u97 97) u121 121),Z3784⟩,⟨(R u69 Z1063 69),(R Z1983 u55 55),(R u62 Z2768 62),Z3911⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4059,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u82 Z1323 82),Z2198,Z3339⟩,⟨(R (R Z640 u5 5) u15 15),(R u62 (R u32 Z1504 32) 62),(R u62 Z2337 62),Z3639⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1826 98),(R (R Z2620 u55 55) u59 59),Z3826⟩,⟨(R u82 Z1107 82),Z2020,(R u128 Z2899 128),Z3933⟩⟩,⟨⟨⟨Z404,Z4107,Z404,Z404⟩,(R (R Z1389 u95 95) u123 123),Z2233,Z3458⟩,⟨Z718,(R u32 Z1617 32),Z2370,Z3694⟩,⟨(R (R Z966 u67 67) u81 81),Z1881,Z2665,Z3860⟩,⟨(R Z1176 u95 95),Z2046,(R u57 Z2968 57),Z3955⟩⟩⟩,⟨⟨⟨⟨Z185,Z4023,Z185,Z185⟩,Z1214,(R (R (R Z2116 u73 73) u97 97) u121 121),(R u128 Z3116 128)⟩,⟨⟨Z521,Z4133,Z521,Z521⟩,Z1429,Z2267,Z3546⟩,⟨(R u32 Z793 32),(R u98 Z1742 98),(R u128 Z2473 128),Z3752⟩,⟨Z1025,(R u98 Z1943 98),(R (R Z2747 u119 119) u125 125),Z3895⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4043,(R u69 Z282 69),(R u69 Z282 69)⟩,(R (R (R Z1286 u73 73) u81 81) u121 121),Z2170,(R u128 (R (R Z3316 u96 96) u126 126) 128)⟩,⟨⟨Z590,Z4156,Z590,Z590⟩,Z1478,(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨(R u18 (R u1 Z833 1) 18),Z1789,(R u34 (R u18 Z2560 18) 34),Z3791⟩,⟨(R Z1071 u81 81),(R (R Z2005 u111 111) u119 119),Z2783,Z3916⟩⟩,⟨⟨⟨(R u79 (R u69 Z341 69) 79),Z4079,(R u79 (R u69 Z341 69) 79),(R u79 (R u69 Z341 69) 79)⟩,Z1341,(R (R Z2217 u111 111) u123 123),Z3385⟩,⟨(R u69 Z652 69),(R u62 (R u32 Z1515 32) 62),(R u62 Z2343 62),Z3649⟩,⟨Z926,(R u98 Z1836 98),(R (R Z2641 u119 119) u123 123),Z3830⟩,⟨(R u82 Z1115 82),Z2028,Z2904,Z3938⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4112,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1394,Z2240,Z3493⟩,⟨Z722,(R (R u32 Z1628 32) u64 64),(R u63 Z2388 63),Z3706⟩,⟨(R u18 Z972 18),Z1892,Z2678,Z3866⟩,⟨(R (R Z1181 u95 95) u119 119),Z2057,(R u62 Z2977 62),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z3997,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1190 32),(R u57 Z2067 57),Z3071⟩,⟨⟨Z469,Z4118,Z469,Z469⟩,Z1404,Z2247,Z3506⟩,⟨(R (R u79 Z771 79) u95 95),(R u34 (R u1 Z1663 1) 34),(R Z2404 u15 15),Z3722⟩,⟨Z995,(R u34 Z1906 34),Z2699,Z3876⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4028,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1235,(R u34 Z2128 34),(R u62 Z3197 62)⟩,⟨⟨(R u79 Z544 79),Z4139,(R u79 Z544 79),(R u79 Z544 79)⟩,(R Z1442 u96 96),Z2281,Z3575⟩,⟨(R u79 Z804 79),Z1754,(R u128 Z2480 128),Z3761⟩,⟨(R Z1046 u5 5),Z1960,(R (R Z2752 u119 119) u125 125),Z3902⟩⟩,⟨⟨⟨Z310,Z4051,Z310,Z310⟩,(R u18 Z1302 18),Z2177,Z3323⟩,⟨Z615,(R (R Z1497 u95 95) u125 125),(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),(R u98 (R u82 Z2587 82) 98),Z3803⟩,⟨(R u18 Z1083 18),Z2011,Z2872,Z3924⟩⟩,⟨⟨⟨Z377,Z4093,Z377,Z377⟩,(R Z1366 u59 59),Z2224,Z3437⟩,⟨(R u79 Z660 79),(R u63 (R u32 Z1557 32) 63),Z2351,Z3680⟩,⟨Z940,Z1854,Z2647,Z3837⟩,⟨Z1132,Z2039,(R u57 Z2922 57),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4007,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1197 32),(R u57 Z2080 57),Z3091⟩,⟨⟨Z498,Z4124,Z498,Z498⟩,(R u32 Z1412 32),Z2254,Z3524⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u34 Z1719 34),Z2448,Z3735⟩,⟨(R u82 Z1000 82),(R u34 Z1918 34),Z2710,Z3880⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4034,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u57 Z1242 57),(R u34 Z2137 34),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4144,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1453,(R Z2297 u61 61),Z3587⟩,⟨(R u79 Z810 79),Z1766,(R u57 Z2499 57),Z3765⟩,⟨Z1053,Z1971,(R u62 Z2761 62),Z3908⟩⟩,⟨⟨⟨(R u79 (R u69 Z328 69) 79),Z4056,(R u79 (R u69 Z328 69) 79),(R u79 (R u69 Z328 69) 79)⟩,(R u82 Z1316 82),(R Z2193 u59 59),Z3331⟩,⟨Z628,(R u32 Z1501 32),(R u62 Z2332 62),Z3633⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),(R (R Z2615 u55 55) u59 59),Z3813⟩,⟨(R u18 Z1094 18),Z2016,(R (R Z2881 u55 55) u64 64),Z3930⟩⟩,⟨⟨⟨Z401,Z4104,Z401,Z401⟩,Z1375,Z2230,Z3449⟩,⟨Z695,(R u63 Z1568 63),Z2362,Z3686⟩,⟨Z952,(R Z1875 u5 5),Z2655,Z3854⟩,⟨(R Z1154 u55 55),Z2043,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3952⟩⟩⟩,⟨⟨⟨⟨Z158,Z4018,Z158,Z158⟩,Z1205,(R (R Z2112 u73 73) u97 97),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z515,Z4128,Z515,Z515⟩,Z1423,Z2258,Z3539⟩,⟨(R u32 Z789 32),(R u98 Z1737 98),(R Z2458 u64 64),Z3741⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),(R (R Z2724 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4040,(R u69 Z244 69),(R u69 Z244 69)⟩,Z1256,(R u98 Z2152 98),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z581,Z4150,Z581,Z581⟩,(R Z1470 u61 61),Z2307,Z3594⟩,⟨Z818,Z1777,Z2541,Z3786⟩,⟨Z1064,(R Z1984 u55 55),Z2769,Z3912⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4060,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u82 Z1325 82),Z2200,Z3341⟩,⟨(R u79 (R u69 Z646 69) 79),(R u62 Z1507 62),(R u62 Z2339 62),Z3641⟩,⟨Z917,(R u98 Z1827 98),Z2623,Z3827⟩,⟨(R u82 Z1109 82),Z2021,(R u128 Z2900 128),Z3934⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4108,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1390 u95 95) u123 123),Z2235,Z3488⟩,⟨Z719,(R u32 Z1618 32),(R Z2380 u126 126),Z3697⟩,⟨(R (R Z967 u67 67) u81 81),(R u69 Z1882 69),Z2670,Z3861⟩,⟨(R (R Z1177 u95 95) u119 119),Z2047,(R u57 Z2969 57),Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4024,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1215,Z2117,(R Z3121 u123 123)⟩,⟨⟨Z522,Z4134,Z522,Z522⟩,Z1430,Z2269,Z3553⟩,⟨(R u32 Z794 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 Z2475 128),Z3756⟩,⟨Z1027,(R u98 Z1944 98),(R (R Z2748 u119 119) u125 125),Z3896⟩⟩,⟨⟨⟨Z288,Z4044,Z288,Z288⟩,Z1288,Z2171,Z3317⟩,⟨⟨Z597,Z4158,Z597,Z597⟩,Z1479,(R Z2324 u111 111),Z3614⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1794 u67 67) u97 97),(R u34 (R u18 Z2561 18) 34),Z3794⟩,⟨Z1076,(R Z2006 u111 111),(R Z2800 u126 126),Z3918⟩⟩,⟨⟨⟨(R u69 Z342 69),Z4081,(R u69 Z342 69),(R u69 Z342 69)⟩,Z1343,(R (R Z2219 u111 111) u123 123),Z3397⟩,⟨(R u69 Z653 69),(R u62 (R u32 Z1516 32) 62),Z2344,Z3651⟩,⟨Z934,(R u98 Z1837 98),(R (R Z2642 u119 119) u123 123),Z3831⟩,⟨(R u82 Z1120 82),Z2029,(R u128 Z2905 128),Z3941⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4114,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1395 32),Z2241,Z3495⟩,⟨(R u79 Z751 79),(R (R u32 Z1629 32) u64 64),(R u63 Z2390 63),Z3716⟩,⟨(R u18 Z974 18),(R u69 Z1893 69),Z2680,Z3868⟩,⟨Z1182,Z2060,(R u62 Z2978 62),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z3999,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1191 32),(R u57 Z2070 57),Z3085⟩,⟨⟨Z471,Z4119,Z471,Z471⟩,(R u32 Z1406 32),Z2250,Z3510⟩,⟨(R (R u79 Z772 79) u111 111),(R u34 (R u1 Z1666 1) 34),Z2435,Z3726⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),Z2700,Z3877⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4029,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1236,(R u34 Z2131 34),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨(R u79 Z545 79),Z4141,(R u79 Z545 79),(R u79 Z545 79)⟩,(R Z1446 u96 96),Z2283,Z3577⟩,⟨(R u79 Z805 79),Z1763,(R u128 Z2481 128),Z3762⟩,⟨(R Z1048 u5 5),Z1963,Z2753,Z3904⟩⟩,⟨⟨⟨Z319,Z4053,Z319,Z319⟩,(R u18 Z1303 18),Z2183,Z3325⟩,⟨Z616,(R Z1498 u125 125),Z2329,Z3619⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),Z2594,Z3805⟩,⟨(R u18 Z1087 18),Z2013,Z2875,Z3926⟩⟩,⟨⟨⟨Z378,Z4095,Z378,Z378⟩,(R Z1367 u59 59),Z2226,Z3441⟩,⟨(R u69 Z664 69),(R u63 (R u32 Z1560 32) 63),Z2356,Z3682⟩,⟨Z941,Z1855,Z2652,Z3839⟩,⟨Z1141,Z2040,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4009,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1199 32),(R u57 Z2083 57),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4125,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u32 Z1413 32),Z2255,Z3525⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2450,Z3737⟩,⟨(R u82 Z1007 82),(R u34 Z1922 34),Z2719,Z3881⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4036,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1247,(R u98 Z2145 98),(R (R u62 Z3203 62) u64 64)⟩,⟨⟨Z565,Z4145,Z565,Z565⟩,Z1455,(R Z2299 u61 61),Z3589⟩,⟨(R u79 Z812 79),Z1768,Z2511,Z3773⟩,⟨(R u69 Z1057 69),(R Z1979 u55 55),(R u62 Z2762 62),Z3909⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4057,(R u69 Z329 69),(R u69 Z329 69)⟩,(R u82 Z1319 82),(R Z2195 u59 59),Z3333⟩,⟨Z637,(R u32 Z1502 32),Z2333,Z3635⟩,⟨(R u82 Z912 82),(R u34 Z1813 34),(R (R Z2616 u55 55) u59 59),Z3816⟩,⟨(R u18 Z1095 18),Z2017,(R (R Z2883 u55 55) u64 64),Z3931⟩⟩,⟨⟨⟨Z402,Z4105,Z402,Z402⟩,Z1381,Z2231,Z3451⟩,⟨Z712,(R u63 Z1571 63),Z2364,Z3688⟩,⟨Z961,(R Z1877 u5 5),Z2656,Z3858⟩,⟨(R Z1155 u55 55),Z2044,Z2965,Z3953⟩⟩⟩,⟨⟨⟨⟨Z159,Z4020,Z159,Z159⟩,Z1211,(R (R (R Z2114 u73 73) u97 97) u121 121),(R u128 Z3114 128)⟩,⟨⟨Z516,Z4129,Z516,Z516⟩,Z1424,Z2259,Z3540⟩,⟨Z790,(R u98 Z1739 98),(R Z2459 u64 64),Z3745⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),(R (R Z2726 u55 55) u61 61),Z3885⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4041,(R u69 Z276 69),(R u69 Z276 69)⟩,Z1262,(R u98 Z2154 98),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z586,Z4153,Z586,Z586⟩,(R Z1471 u61 61),Z2309,Z3595⟩,⟨Z821,Z1778,(R u34 (R u18 Z2551 18) 34),Z3787⟩,⟨(R u69 Z1065 69),Z1985,Z2776,Z3913⟩⟩,⟨⟨⟨Z336,Z4061,Z336,Z336⟩,(R u82 Z1331 82),Z2205,Z3357⟩,⟨(R u79 Z647 79),(R u62 Z1510 62),(R u62 Z2341 62),Z3642⟩,⟨Z922,(R u98 Z1828 98),Z2630,Z3828⟩,⟨(R u82 Z1113 82),Z2025,(R u128 Z2902 128),Z3935⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4109,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1392 u95 95) u123 123),Z2236,Z3489⟩,⟨Z720,(R u32 Z1620 32),(R Z2381 u126 126),Z3699⟩,⟨Z970,Z1886,Z2671,Z3862⟩,⟨(R (R Z1179 u95 95) u119 119),Z2052,(R u62 (R u57 Z2971 57) 62),Z3957⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4025,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1218,(R u34 Z2119 34),(R u62 Z3194 62)⟩,⟨⟨Z528,Z4135,Z528,Z528⟩,Z1436,Z2276,Z3564⟩,⟨Z795,Z1746,Z2476,Z3758⟩,⟨Z1032,(R u98 Z1948 98),(R Z2749 u119 119),Z3898⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4045,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1290 18),Z2172,Z3318⟩,⟨⟨Z599,Z4160,Z599,Z599⟩,(R Z1494 u95 95),(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1795 u67 67) u97 97),(R u98 (R u82 Z2577 82) 98),Z3799⟩,⟨(R u18 Z1077 18),(R (R Z2008 u111 111) u119 119),(R Z2805 u126 126),Z3920⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4083,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1344,(R (R Z2221 u111 111) u123 123),Z3417⟩,⟨Z654,Z1532,(R u62 Z2345 62),Z3661⟩,⟨Z935,(R u98 Z1839 98),(R Z2644 u123 123),Z3832⟩,⟨(R u82 Z1121 82),Z2030,(R Z2908 u119 119),Z3943⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4115,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1399 32),Z2242,Z3496⟩,⟨(R u79 Z752 79),(R (R u32 Z1630 32) u64 64),(R u63 Z2394 63),Z3718⟩,⟨(R u18 Z981 18),(R u69 Z1894 69),Z2682,Z3873⟩,⟨(R u32 Z1184 32),Z2063,Z2981,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4002,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1192,(R u57 Z2076 57),Z3086⟩,⟨⟨Z472,Z4120,Z472,Z472⟩,(R u32 Z1407 32),Z2252,Z3517⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2436,Z3732⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),Z2706,Z3878⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4030,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u57 Z1239 57),(R u34 Z2132 34),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z548,Z4142,Z548,Z548⟩,Z1447,Z2287,Z3579⟩,⟨(R u79 Z807 79),Z1764,(R Z2483 u111 111),Z3763⟩,⟨Z1051,Z1965,(R u62 Z2755 62),Z3906⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u15 15),Z4054,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u18 Z1306 18),(R Z2191 u59 59),Z3327⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),Z2330,Z3620⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),Z2597,Z3806⟩,⟨(R u18 Z1088 18),Z2014,Z2878,Z3928⟩⟩,⟨⟨⟨Z399,Z4099,Z399,Z399⟩,Z1369,Z2228,Z3445⟩,⟨Z671,(R u63 (R u32 Z1562 32) 63),Z2357,Z3683⟩,⟨Z948,Z1866,Z2653,Z3840⟩,⟨(R Z1151 u55 55),Z2041,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4013,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1200 32),Z2086,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4126,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1414,Z2256,Z3536⟩,⟨Z777,(R u98 Z1735 98),Z2453,Z3738⟩,⟨(R u82 Z1008 82),(R u34 Z1924 34),(R (R Z2721 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4038,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u57 Z1248 57),(R u98 Z2148 98),(R u63 Z3246 63)⟩,⟨⟨Z569,Z4146,Z569,Z569⟩,Z1464,(R Z2300 u61 61),Z3591⟩,⟨Z814,Z1769,(R (R (R Z2538 u81 81) u97 97) u121 121),Z3774⟩,⟨Z1058,(R Z1982 u55 55),(R u62 Z2767 62),Z3910⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4058,(R u69 Z330 69),(R u69 Z330 69)⟩,(R u82 Z1322 82),(R Z2196 u59 59),Z3335⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1503 32),(R u62 Z2335 62),Z3637⟩,⟨(R u82 Z914 82),(R u34 Z1814 34),(R (R Z2619 u55 55) u59 59),Z3823⟩,⟨(R u82 Z1103 82),Z2019,(R (R Z2884 u55 55) u64 64),Z3932⟩⟩,⟨⟨⟨Z403,Z4106,Z403,Z403⟩,(R Z1388 u95 95),Z2232,Z3456⟩,⟨Z713,(R u32 Z1607 32),Z2368,Z3691⟩,⟨(R (R Z964 u67 67) u81 81),Z1880,Z2664,Z3859⟩,⟨Z1156,Z2045,(R u62 (R u57 Z2966 57) 62),Z3954⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4022,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1212,(R (R (R Z2115 u73 73) u97 97) u121 121),(R u128 Z3115 128)⟩,⟨⟨Z520,Z4131,Z520,Z520⟩,Z1428,Z2262,Z3543⟩,⟨(R u32 Z791 32),(R u98 Z1740 98),(R Z2460 u64 64),Z3750⟩,⟨Z1023,(R u98 Z1942 98),Z2745,Z3886⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4042,(R u69 Z281 69),(R u69 Z281 69)⟩,(R (R (R Z1285 u73 73) u81 81) u121 121),(R u98 Z2161 98),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z588,Z4154,Z588,Z588⟩,(R Z1473 u61 61),Z2320,Z3596⟩,⟨(R Z829 u96 96),Z1780,(R u34 (R u18 Z2557 18) 34),Z3789⟩,⟨(R u69 Z1069 69),Z1991,Z2782,Z3914⟩⟩,⟨⟨⟨(R u79 (R u69 Z340 69) 79),Z4063,(R u79 (R u69 Z340 69) 79),(R u79 (R u69 Z340 69) 79)⟩,(R u82 Z1332 82),Z2211,Z3384⟩,⟨(R u79 Z648 79),(R u62 (R u32 Z1513 32) 62),Z2342,Z3644⟩,⟨Z924,(R u98 Z1829 98),Z2636,Z3829⟩,⟨(R u82 Z1114 82),Z2027,(R u128 Z2903 128),Z3936⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4110,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1393 u95 95) u123 123),Z2239,Z3491⟩,⟨Z721,(R u32 Z1623 32),(R u63 Z2385 63),Z3703⟩,⟨(R u18 Z971 18),(R u69 Z1887 69),Z2673,Z3864⟩,⟨(R (R Z1180 u95 95) u119 119),Z2055,(R u62 (R u57 Z2972 57) 62),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4026,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R Z1230 u96 96),(R u34 Z2122 34),(R u62 Z3195 62)⟩,⟨⟨Z532,Z4136,Z532,Z532⟩,Z1440,Z2277,Z3572⟩,⟨(R u32 Z796 32),Z1751,(R u128 Z2477 128),Z3759⟩,⟨Z1038,Z1958,(R (R Z2750 u119 119) u125 125),Z3900⟩⟩,⟨⟨⟨Z300,Z4046,Z300,Z300⟩,(R u18 Z1293 18),Z2174,Z3319⟩,⟨⟨Z610,Z4163,Z610,Z610⟩,(R (R Z1495 u95 95) u125 125),(R (R Z2326 u111 111) u125 125),Z3616⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1796 u67 67) u97 97),(R u98 (R u82 Z2583 82) 98),Z3800⟩,⟨(R u18 Z1081 18),(R (R Z2009 u111 111) u119 119),Z2859,Z3922⟩⟩,⟨⟨⟨Z353,Z4085,Z353,Z353⟩,(R Z1363 u59 59),(R (R Z2222 u111 111) u123 123),Z3427⟩,⟨(R u79 (R u69 Z658 69) 79),Z1534,(R u62 Z2348 62),Z3665⟩,⟨Z937,(R u98 Z1841 98),(R (R Z2645 u119 119) u123 123),Z3833⟩,⟨Z1129,Z2031,(R u57 Z2920 57),Z3944⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4116,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1400 32),Z2243,Z3498⟩,⟨(R u79 Z755 79),(R (R u32 Z1631 32) u64 64),(R u63 Z2396 63),Z3719⟩,⟨(R u18 Z983 18),(R u69 Z1898 69),Z2696,Z3874⟩,⟨(R u32 Z1187 32),Z2064,(R u62 Z2984 62),Z3993⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
