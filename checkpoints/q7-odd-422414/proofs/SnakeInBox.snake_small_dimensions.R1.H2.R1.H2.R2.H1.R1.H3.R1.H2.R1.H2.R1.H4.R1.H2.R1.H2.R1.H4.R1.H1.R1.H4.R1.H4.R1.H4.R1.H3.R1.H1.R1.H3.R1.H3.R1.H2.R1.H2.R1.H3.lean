import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2400873 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10201096216) (lf 90119) (lf 90119)) (lf 7315234829) (lf 12322848423038629232654) (lf 1666395090623021106)) (node (node (lf 5301723143) (lf 11677769774) (lf 5301723143) (lf 5301723143)) (lf 1089971177462849698) (lf 14295916693) (lf 3162371)) (node (node (lf 963853893275631750) (lf 128657222615126) (lf 963853893275631750) (lf 963853893275631750)) (lf 4093992987) (lf 12839352759550854397980) (lf 3506491)) (node (lf 1482925) (lf 118211393151111) (lf 108807751488355205353373736) (lf 3260781))) (node (node (node (lf 2617368583) (lf 10469531676) (lf 2617368583) (lf 2617368583)) (lf 97318524510375) (lf 132505178595533) (lf 7852679221)) (node (node (lf 11879456911) (lf 128655075131446) (lf 11879456911) (lf 11879456911)) (lf 12416622741) (lf 119311441649815) (lf 3211543)) (node (node (lf 50029725442067) (lf 16108003440) (lf 50029725442067) (lf 50029725442067)) (lf 4362575925) (lf 1810649) (lf 3162443)) (node (lf 127005875314855) (lf 13490512009) (lf 1630362445917274154) (lf 3342709))) (node (node (node (lf 900812294652502150) (lf 524323) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688745) (lf 1728595) (lf 13872528070710125199416)) (node (node (lf 12013756563) (lf 13825065027) (lf 12013756563) (lf 12013756563)) (lf 101167352135846) (lf 14564384969) (lf 3326245)) (node (lf 8117414155484147122316) (lf 1630403) (lf 893029) (lf 3473751)) (node (lf 11879653543) (lf 120410416455883) (lf 7584194605) (lf 3359103))) (node (node (node (lf 13624500363) (lf 15436374118) (lf 13624500363) (lf 13624500363)) (lf 132503030800529) (lf 133605092909203) (lf 8657805373)) (node (node (lf 3691175955) (lf 16241942642) (lf 3691175955) (lf 3691175955)) (lf 66524816023577) (lf 12765570287955625001034) (lf 3162419)) (node (lf 319523) (lf 1026937276964864194) (lf 127008828350631) (lf 3359079)) (node (lf 96218878664843) (lf 14027432139) (lf 132507057856721) (lf 113259361976336)))) (node (node (node (node (lf 1204359) (lf 119856968712216) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 113813078204559) (lf 134706483716307)) (node (node (lf 113809185431691) (lf 131953073193006) (lf 113809185431691) (lf 113809185431691)) (lf 4094074931) (lf 14832803989) (lf 3260675)) (node (node (lf 48932092846103) (lf 14630559834) (lf 48932092846103) (lf 48932092846103)) (lf 172627352436762) (lf 121510733455517) (lf 3408193)) (node (lf 1368103) (lf 8486430125394151096454) (lf 136904835915977) (lf 3408241))) (node (node (node (lf 9597689991) (lf 119857237147676) (lf 9597689991) (lf 9597689991)) (lf 792729753094504590) (lf 114912858284177) (lf 136905641320661)) (node (node (lf 1812111379) (lf 548928) (lf 1812111379) (lf 1812111379)) (lf 31339772796967) (lf 118761685926038) (lf 3522845)) (node (node (lf 221195) (lf 16644874360) (lf 221195) (lf 221195)) (lf 35738222010417) (lf 1859683) (lf 3408207)) (node (lf 127005875298439) (lf 14564270217) (lf 15906726059) (lf 3424633))) (node (node (node (lf 5033287691) (lf 1335363) (lf 5033287691) (lf 5033287691)) (lf 35737416605713) (lf 50033618214931) (lf 136905641238713)) (node (node (lf 15944596496403) (lf 14630469699) (lf 15944596496403) (lf 15944596496403)) (lf 100617260679318) (lf 119311441666201) (lf 3244331)) (node (lf 157231907782670) (lf 598083) (lf 1941733) (lf 3391835)) (node (lf 11879653513) (lf 129207314800843) (lf 132507057627309) (lf 3473791))) (node (node (node (lf 774704907479523466) (lf 16107462768) (lf 774704907479523466) (lf 774704907479523466)) (lf 1466419) (lf 8929206032956583854226) (lf 1711438234930479164)) (node (node (lf 5838659591) (lf 119860592590926) (lf 5838659591) (lf 5838659591)) (lf 94300641436780481642561560) (lf 12765570287405265141786) (lf 3375413)) (node (lf 1368227) (lf 56630687948871) (lf 127558852591782) (lf 3506535)) (node (lf 783720904639398026) (lf 14832771277) (lf 132506990739632) (lf 15369109520)))) (node (node (node (node (lf 1335435) (lf 128653061865496) (lf 1335435) (lf 1335435)) (lf 1433647) (lf 114363102445710) (lf 16309182643)) (node (node (lf 113811198697611) (lf 12214362166) (lf 113811198697611) (lf 113811198697611)) (lf 4094074901) (lf 48934106587207) (lf 3416479)) (node (node (lf 12416393365) (lf 131956025983066) (lf 12416393365) (lf 12416393365)) (lf 4362575917) (lf 995415378645057692) (lf 3522881)) (node (lf 56628540203047) (lf 5973286983) (lf 8855486620552901755048) (lf 3539313))) (node (node (node (lf 13355835527) (lf 128653330300956) (lf 13355835527) (lf 13355835527)) (lf 96768768655502) (lf 16174948557) (lf 1103514964915290292)) (node (node (lf 3422773267) (lf 14630469696) (lf 3422773267) (lf 3422773267)) (lf 1396146674501828646) (lf 66526426882133) (lf 3473695)) (node (node (lf 120407060603019) (lf 136354877866086) (lf 120407060603019) (lf 120407060603019)) (lf 1441222253865304112) (lf 106994141370980030466244642) (lf 3539279)) (node (lf 8486322024707295297670) (lf 50033081294923) (lf 15772246187) (lf 3187075))) (node (node (node (lf 9597722763) (lf 14362001443) (lf 9597722763) (lf 9597722763)) (lf 62126769446929) (lf 120410953392339) (lf 136905574121656)) (node (node (lf 954862087250813074) (lf 1876163) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737953558553) (lf 16711885001) (lf 3408175)) (node (lf 157236471185422) (lf 1679555) (lf 57731273252903) (lf 3539291)) (node (lf 15637749897) (lf 8634004080183119200394) (lf 1974385) (lf 85771570872336))) (node (node (node (lf 1140973575) (lf 16644333688) (lf 1140973575) (lf 1140973575)) (lf 7717969971) (lf 7852433491) (lf 1056863)) (node (node (lf 100615582834835) (lf 128656685744206) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297257) (lf 14698569931) (lf 3473719)) (node (lf 434217) (lf 98530627489893313900199942) (lf 62129454243913) (lf 3309929)) (node (lf 1417261) (lf 15906480269) (lf 1990771) (lf 133050571571216)))) (node (node (node (node (lf 873787397950750854) (lf 10469269532) (lf 873787397950750854) (lf 873787397950750854)) (lf 1360113478899417126) (lf 62127843434569) (lf 8121131123)) (node (node (lf 44533509398543) (lf 119858981978166) (lf 44533509398543) (lf 44533509398543)) (lf 12685058227) (lf 12617996333166656798742) (lf 3547567)) (node (node (lf 1269787) (lf 15436914790) (lf 1269787) (lf 1269787)) (lf 499765) (lf 6376054863) (lf 3227973)) (node (lf 88859811120682653817520134) (lf 7047159881) (lf 59930564976683) (lf 3473779))) (node (node (node (lf 7305658333200028598407) (lf 11677319203) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189365777) (lf 14027399313) (lf 66528306077753)) (node (node (lf 12013707411) (lf 15704342592) (lf 12013707411) (lf 12013707411)) (lf 101717107957927) (lf 66526426767385) (lf 3195173)) (node (node (lf 119857170497674) (lf 133057014022256) (lf 119857170497674) (lf 119857170497674)) (lf 581699) (lf 8929278099347788546210) (lf 3342675)) (node (lf 3825606697) (lf 58829174300683) (lf 62129722712141) (lf 3416479))) (node (node (node (lf 11476787339) (lf 1876003) (lf 11476787339) (lf 11476787339)) (lf 97318524493969) (lf 120410819158163) (lf 1990891)) (node (node (lf 1677910023) (lf 15705071722) (lf 1677910023) (lf 1677910023)) (lf 66524816023605) (lf 1794139) (lf 3522863)) (node (lf 1286289) (lf 1876169) (lf 1612345298024710182) (lf 3514795)) (node (lf 3154468875) (lf 7315497035) (lf 13577380161132188991568) (lf 100065222246416))) (node (node (node (lf 43433863553039) (lf 13087653934) (lf 43433863553039) (lf 43433863553039)) (lf 133602945179827) (lf 7852433429) (lf 1056833)) (node (node (lf 118209782161559) (lf 119861129461846) (lf 118209782161559) (lf 118209782161559)) (lf 833265998702641304) (lf 6241869909) (lf 3359035)) (node (lf 1482915) (lf 113812943986823) (lf 66528037642313) (lf 3441003)) (node (lf 7315234859) (lf 43435743043599) (lf 63228563054643) (lf 10939990040))))) (node (node (node (node (node (lf 155655) (lf 13087473688) (lf 155655) (lf 155655)) (lf 11879686315) (lf 114912858300615) (lf 16443662563)) (node (node (lf 5301985295) (lf 15369355310) (lf 5301985295) (lf 5301985295)) (lf 1089970077883973778) (lf 14832836821) (lf 3187075)) (node (node (lf 963870385950048390) (lf 131955757547606) (lf 963870385950048390) (lf 963870385950048390)) (lf 3422904347) (lf 14832853205) (lf 3522875)) (node (lf 1876141) (lf 127007486173319) (lf 136905372803303) (lf 3309933))) (node (node (node (lf 4764852231) (lf 13087506460) (lf 4764852231) (lf 4764852231)) (lf 97318524510351) (lf 114912858316945) (lf 8121131093)) (node (node (lf 14027202705) (lf 131953610063926) (lf 14027202705) (lf 14027202705)) (lf 16443187381) (lf 118211661586583) (lf 3490073)) (node (node (lf 6107144219) (lf 16241279077) (lf 6107144219) (lf 6107144219)) (lf 4362575917) (lf 1810641) (lf 3244363)) (node (lf 100617059360903) (lf 14564335817) (lf 1630361895557480490) (lf 3252619))) (node (node (node (lf 1138699) (lf 1335360) (lf 1138699) (lf 1138699)) (lf 35737416622097) (lf 63227757764691) (lf 13872528070710125068344)) (node (node (lf 14161240211) (lf 13826023502) (lf 14161240211) (lf 14161240211)) (lf 101167352135830) (lf 16711885015) (lf 3162407)) (node (lf 1812127759) (lf 1663171) (lf 958565) (lf 3490135)) (node (lf 12416524455) (lf 129206509478091) (lf 110016382146554406048989228) (lf 3383707))) (node (node (node (lf 7453250302387237781643) (lf 15704342563) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 797232803100295312) (lf 133605361344659) (lf 7852630109)) (node (node (lf 5838659603) (lf 16643981379) (lf 5838659603) (lf 5838659603)) (lf 66524279021593) (lf 12765570287955625000986) (lf 3277107)) (node (lf 352291) (lf 1630279) (lf 127558852821190) (lf 3408231)) (node (lf 129204361732267) (lf 14832738507) (lf 132507057856689) (lf 117657408552976)))) (node (node (node (node (lf 1335431) (lf 10201374744) (lf 1335431) (lf 1335431)) (lf 11879686285) (lf 114363102478534) (lf 134706483585203)) (node (node (lf 96216999387271) (lf 133052584837166) (lf 96216999387271) (lf 96216999387271)) (lf 7852171315) (lf 16443416725) (lf 3293443)) (node (node (lf 10330573028832560988180) (lf 15369715802) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 172626681348122) (lf 121510733389981) (lf 3440961)) (node (lf 30239724216359) (lf 8486466154191170060422) (lf 136904835915945) (lf 3441009))) (node (node (node (lf 13355786375) (lf 10469810204) (lf 13355786375) (lf 13355786375)) (lf 96768768688294) (lf 16174948559) (lf 136905641320629)) (node (node (lf 1812127763) (lf 1597504) (lf 1812127763) (lf 1812127763)) (lf 31339772796951) (lf 118761685827734) (lf 3359007)) (node (node (lf 6107127819) (lf 128658296356966) (lf 6107127819) (lf 6107127819)) (lf 70922862534705) (lf 63229100089443) (lf 3440975)) (node (lf 6715398561535624495238) (lf 15638012041) (lf 130307900137643) (lf 3449251))) (node (node (node (lf 2885902347) (lf 1597603) (lf 2885902347) (lf 2885902347)) (lf 62126769446957) (lf 63227757748243) (lf 136905641107641)) (node (node (lf 29139004497941) (lf 14631329882) (lf 29139004497941) (lf 29139004497941)) (lf 1515577) (lf 136903762043033) (lf 3309867)) (node (lf 1288081172219478030) (lf 630857) (lf 2007269) (lf 3440987)) (node (lf 15637815465) (lf 120410416439435) (lf 1080994218402152620) (lf 3506559))) (node (node (node (lf 918828892453707914) (lf 16241279011) (lf 918828892453707914) (lf 918828892453707914)) (lf 3691421747) (lf 8929206034056095482002) (lf 1711438234930348092)) (node (node (lf 5838921751) (lf 13825253454) (lf 5838921751) (lf 5838921751)) (lf 101717107974297) (lf 121510733439179) (lf 3359031)) (node (lf 1400995) (lf 47834057990151) (lf 127008761233574) (lf 3539303)) (node (lf 1053937981860438178) (lf 15906513101) (lf 132506990543024) (lf 126453501706256)))) (node (node (node (node (lf 1597579) (lf 131951596797976) (lf 1597579) (lf 1597579)) (lf 26941189349415) (lf 113813011087502) (lf 133605898215603)) (node (node (lf 113811198697607) (lf 13087719478) (lf 113811198697607) (lf 113811198697607)) (lf 7852171285) (lf 48934106488855) (lf 3449251)) (node (node (lf 12416393353) (lf 133055537627226) (lf 12416393353) (lf 12416393353)) (lf 4362575901) (lf 6376087639) (lf 3547567)) (node (lf 56628003266567) (lf 7047028807) (lf 9150634525732254580904) (lf 3359091))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (lf 96218677297294) (lf 14027432081) (lf 1117027413064843444)) (node (node (lf 5570256915) (lf 827456) (lf 5570256915) (lf 5570256915)) (lf 1396146674501828630) (lf 66526426882121) (lf 3490079)) (node (node (lf 85772310036618) (lf 131957099724906) (lf 85772310036618) (lf 85772310036618)) (lf 1441222253865271344) (lf 133606435250403) (lf 3162451)) (node (lf 3288670247) (lf 58829174317131) (lf 1062978719843958954) (lf 3219847))) (node (node (node (lf 11476770955) (lf 14362632278) (lf 11476770955) (lf 11476770955)) (lf 91882494582086001678942224) (lf 133605092925651) (lf 136905573990584)) (node (node (lf 954862087519248530) (lf 15435874371) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524816023607) (lf 14564270233) (lf 3440943)) (node (lf 1288081172219478030) (lf 1745091) (lf 1612345848116297798) (lf 3244381)) (node (lf 1400875) (lf 8634058123378647646346) (lf 62129722695729) (lf 9663963152))) (node (node (node (lf 43431850270727) (lf 100067235512366) (lf 43431850270727) (lf 43431850270727)) (lf 7717937171) (lf 6241853525) (lf 25636634718)) (node (node (lf 118207768879251) (lf 131955220676686) (lf 118207768879251) (lf 118207768879251)) (lf 136901614297241) (lf 14698504347) (lf 3506487)) (node (lf 10773348927599370633250) (lf 98531217785703672605851654) (lf 62129454243881) (lf 3342697)) (node (lf 3288703019) (lf 8707854109071898132620) (lf 64329148555347) (lf 136349106503696)))) (node (node (node (node (lf 1105927) (lf 95667980976156) (lf 1105927) (lf 1105927)) (lf 1360113478899417102) (lf 44535523123217) (lf 66528306159701)) (node (node (lf 10035389090457605750792) (lf 12214640694) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12148170901) (lf 12617996332616565440534) (lf 3383707)) (node (node (lf 1946378251) (lf 15704342629) (lf 1946378251) (lf 1946378251)) (lf 499757) (lf 778327) (lf 3293509)) (node (lf 100617059377319) (lf 14027399367) (lf 58830516477995) (lf 3506547))) (node (node (node (lf 40133852274697) (lf 11678277678) (lf 40133852274697) (lf 40133852274697)) (lf 62125695688749) (lf 132505178546321) (lf 66528305946681)) (node (node (lf 10403111059) (lf 16107044928) (lf 10403111059) (lf 10403111059)) (lf 101717107957911) (lf 14564384981) (lf 3227941)) (node (node (lf 10478164998020038606868) (lf 136355548954736) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 614467) (lf 1876069) (lf 3359063)) (node (lf 3288670217) (lf 58829979607051) (lf 7315742797) (lf 3441021))) (node (node (node (lf 13624270987) (lf 1335397) (lf 13624270987) (lf 13624270987)) (lf 132503030849705) (lf 133604958691475) (lf 1990875)) (node (node (lf 3691192343) (lf 16107044931) (lf 3691192343) (lf 3691192343)) (lf 66524279119897) (lf 52233044189267) (lf 3178801)) (node (lf 1253521) (lf 1745101) (lf 128108608643271) (lf 3162467)) (node (lf 7181033515) (lf 6241787981) (lf 13577380161132188991536) (lf 9664200720))) (node (node (node (lf 3154239499) (lf 113261375242286) (lf 3154239499) (lf 3154239499)) (lf 133602810945683) (lf 14564368595) (lf 8658034801)) (node (node (lf 118209782145171) (lf 14362124374) (lf 118209782145171) (lf 118209782145171)) (lf 1116994424494424216) (lf 6241869901) (lf 3391803)) (node (lf 1417385) (lf 127008023060679) (lf 66528037642281) (lf 3457387)) (node (lf 4094042157) (lf 12322848423588720623686) (lf 1666395641519816786) (lf 95667712540696))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113259898847256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11611234445) (lf 114912858300559) (lf 16443662547)) (node (node (lf 81605370723237347941498886) (lf 126455514972206) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1482805) (lf 16443449557) (lf 3195139)) (node (node (lf 1253401) (lf 133055269191766) (lf 1253401) (lf 1253401)) (lf 172627352502314) (lf 14832853197) (lf 3350935)) (node (lf 1876149) (lf 127008023044231) (lf 132506789404873) (lf 3285391))) (node (node (node (lf 2617434119) (lf 113260167282716) (lf 2617434119) (lf 2617434119)) (lf 97318524477583) (lf 14027448521) (lf 8121131061)) (node (node (lf 7674638247921714299016) (lf 133053121708086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443154581) (lf 118761685926086) (lf 3375389)) (node (node (lf 221203) (lf 16242221170) (lf 221203) (lf 221203)) (lf 4362575901) (lf 1777873) (lf 3342667)) (node (lf 127005875364007) (lf 15638077641) (lf 15906726115) (lf 3375481))) (node (node (node (lf 1812062219) (lf 548899) (lf 1812062219) (lf 1812062219)) (lf 62126769446959) (lf 63228026200147) (lf 13872528070709319761976)) (node (node (lf 14161436819) (lf 14362001475) (lf 14161436819) (lf 14161436819)) (lf 828762948696850582) (lf 14564384921) (lf 3211559)) (node (lf 6375563287) (lf 1728707) (lf 1876195) (lf 3539287)) (node (lf 15637749927) (lf 113813212455051) (lf 132507057873101) (lf 3408255))) (node (node (node (lf 95117487743115) (lf 15704809578) (lf 95117487743115) (lf 95117487743115)) (lf 1080961229026328744) (lf 8043744303020015894674) (lf 7852630077)) (node (node (lf 47832446984211) (lf 16644595832) (lf 47832446984211) (lf 47832446984211)) (lf 94298575369917379513745432) (lf 12765570287955624935450) (lf 3309875)) (node (lf 417827) (lf 47834058006599) (lf 127558852821158) (lf 3424615)) (node (lf 129204227498123) (lf 15906480331) (lf 132506789224625) (lf 119856431841296)))) (node (node (node (node (lf 1597575) (lf 15369175064) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 936862535504150670) (lf 16309313747)) (node (node (lf 113809185431687) (lf 136351119769646) (lf 113809185431687) (lf 113809185431687)) (lf 4094107701) (lf 9003002018649834406036) (lf 3326211)) (node (node (lf 10330573028832560988168) (lf 126458467762266) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1548349) (lf 14832803997) (lf 3473729)) (node (lf 56628003282983) (lf 1646665) (lf 136905372803273) (lf 3457393))) (node (node (node (lf 10134610055) (lf 15369207836) (lf 10134610055) (lf 10134610055)) (lf 792729753094504590) (lf 14027448465) (lf 134706483601589)) (node (node (lf 3422740499) (lf 13825065024) (lf 3422740499) (lf 3422740499)) (lf 31339772698647) (lf 118211594469526) (lf 3408159)) (node (node (lf 745499) (lf 131956831289446) (lf 745499) (lf 745499)) (lf 11806492703664571351088) (lf 106993846205060452603936802) (lf 3457359)) (node (lf 8486285992611741450374) (lf 8560262142083443769480) (lf 15772442827) (lf 3473785))) (node (node (node (lf 5033385995) (lf 13825064995) (lf 5033385995) (lf 5033385995)) (lf 35737416572945) (lf 102157552558725185994768402) (lf 136904835801273)) (node (node (lf 86321931657363) (lf 1876035) (lf 86321931657363) (lf 86321931657363)) (lf 35737953558581) (lf 16711885013) (lf 3326251)) (node (lf 157236471218198) (lf 11953940565911115726914) (lf 1892455) (lf 3473755)) (node (lf 12416524425) (lf 129206509461643) (lf 1067481769849749676) (lf 3539327))) (node (node (node (lf 1171471) (lf 16241680498) (lf 1171471) (lf 1171471)) (lf 7717953587) (lf 1744981) (lf 1711438234393477180)) (node (node (lf 47832446984199) (lf 15369617486) (lf 47832446984199) (lf 47832446984199)) (lf 136901614297269) (lf 14832853203) (lf 3408183)) (node (lf 1466531) (lf 56630151012359) (lf 1908841) (lf 3178857)) (node (lf 1053936882281627786) (lf 15906611405) (lf 132506722107568) (lf 128652524994576)))) (node (node (node (node (lf 1335443) (lf 133051108442136) (lf 1335443) (lf 1335443)) (lf 26941189349391) (lf 1712209) (lf 1099011914909499570)) (node (node (lf 783705509597364358) (lf 113261912113206) (lf 783705509597364358) (lf 783705509597364358)) (lf 93091568025198314593337364) (lf 12617996333166656897094) (lf 3482023)) (node (node (lf 14564139161) (lf 136354072559706) (lf 14564139161) (lf 14564139161)) (lf 532541) (lf 6376087631) (lf 3178821)) (node (lf 88858040197222780681601030) (lf 5973352521) (lf 9150666052578913616040) (lf 3391859))) (node (node (node (lf 13355901063) (lf 133051376877596) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 132505178579089) (lf 2039929)) (node (node (lf 5570453523) (lf 1876032) (lf 5570453523) (lf 5570453523)) (lf 1396146674501730326) (lf 48934106505241) (lf 3522847)) (node (node (lf 119857237680274) (lf 133056611369066) (lf 119857237680274) (lf 119857237680274)) (lf 11806492703664571351088) (lf 8634112179769926238370) (lf 3277139)) (node (lf 3825541159) (lf 58829979639883) (lf 1941613) (lf 3375485))) (node (node (node (lf 13624254603) (lf 14630469667) (lf 13624254603) (lf 13624254603)) (lf 97318524526737) (lf 118211795902611) (lf 1121530463204868280)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 66524279136281) (lf 16711884953) (lf 3457327)) (node (lf 10537345169) (lf 1679561) (lf 1612345848116297766) (lf 3342685)) (node (lf 3154485291) (lf 1679437) (lf 62129722499121) (lf 10939924496))) (node (node (node (lf 3154255887) (lf 11677466670) (lf 3154255887) (lf 3154255887)) (lf 92487031301390908245950482) (lf 5973385237) (lf 1056889)) (node (node (lf 100615582834823) (lf 133054732320846) (lf 100615582834823) (lf 100615582834823)) (lf 136901614280857) (lf 990912328639266970) (lf 3522871)) (node (lf 1384611) (lf 118211393167559) (lf 66527500755017) (lf 3359083)) (node (lf 4094009387) (lf 1695823) (lf 64329148555315) (lf 85772107743256)))) (node (node (node (node (lf 1006706695) (lf 100066027552796) (lf 1006706695) (lf 1006706695)) (lf 1360113478899384334) (lf 62127843434513) (lf 66528306159669)) (node (node (lf 9731956877) (lf 15369420854) (lf 9731956877) (lf 9731956877)) (lf 16443154611) (lf 119311441748167) (lf 3244303)) (node (node (lf 237595) (lf 15705350250) (lf 237595) (lf 237595)) (lf 499741) (lf 778319) (lf 3342661)) (node (lf 127005338443943) (lf 14564270279) (lf 1630362445917470794) (lf 3539315))) (node (node (node (lf 756688309946753158) (lf 12214255651) (lf 756688309946753158) (lf 756688309946753158)) (lf 35737416622121) (lf 16174948497) (lf 66527500640313)) (node (node (lf 12013723795) (lf 16241279040) (lf 12013723795) (lf 12013723795)) (lf 101717107859607) (lf 136903762043093) (lf 3260709)) (node (node (lf 10478164998020038606860) (lf 136355683172466) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 680003) (lf 827491) (lf 3408215)) (node (lf 7046832169) (lf 99739700883462732043010058) (lf 7315742765) (lf 3473789))) (node (node (node (lf 11476885643) (lf 1876131) (lf 11476885643) (lf 11476885643)) (lf 132503030849681) (lf 133605361377491) (lf 1925339)) (node (node (lf 5838675991) (lf 16107724912) (lf 5838675991) (lf 5838675991)) (lf 35737953443865) (lf 51133398278219) (lf 3211569)) (node (lf 10470228112) (lf 1876173) (lf 128108608643239) (lf 3309923)) (node (lf 7181000715) (lf 7315628109) (lf 13577380161132188794928) (lf 9664225296))) (node (node (node (lf 5301723147) (lf 117659421818926) (lf 5301723147) (lf 5301723147)) (lf 133602945163411) (lf 14832804051) (lf 8658034753)) (node (node (lf 118209782145159) (lf 15369683030) (lf 118209782145159) (lf 118209782145159)) (lf 4094058539) (lf 6241869853) (lf 3440955)) (node (lf 1482921) (lf 118210990497927) (lf 108807456308923179341512744) (lf 3539307)) (node (lf 7315267629) (lf 12322848423588720623630) (lf 1666395641519816754) (lf 100065759117336))))) (node (node (node (node (node (lf 1138823) (lf 117657945423896) (lf 1138823) (lf 1138823)) (lf 15906218155) (lf 114912858267791) (lf 16443662515)) (node (node (lf 96216999387275) (lf 128654538260526) (lf 96216999387275) (lf 96216999387275)) (lf 3825639475) (lf 16443482325) (lf 3227907)) (node (node (lf 48929945346069) (lf 136353804124246) (lf 48929945346069) (lf 48929945346069)) (lf 172627352502298) (lf 14832853149) (lf 3375425)) (node (lf 1026919682631073954) (lf 7896134315035445444742) (lf 132506789404841) (lf 3375473))) (node (node (node (lf 4765048839) (lf 117658213859356) (lf 4765048839) (lf 4765048839)) (lf 96218744414351) (lf 132505178595529) (lf 112434528969722038816768052)) (node (node (lf 1204243) (lf 136351656640566) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 972895731106496662) (lf 3391773)) (node (node (lf 6107127827) (lf 16643981413) (lf 6107127827) (lf 6107127827)) (lf 12685050028) (lf 14765719760) (lf 3359055)) (node (lf 127005338427527) (lf 15638143177) (lf 15906726091) (lf 3408249))) (node (node (node (lf 2885804043) (lf 1597475) (lf 2885804043) (lf 2885804043)) (lf 62125695688721) (lf 63228026216531) (lf 136905641238745)) (node (node (lf 7748434236364146507923) (lf 14362894422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101167352037526) (lf 136903762043081) (lf 3309863)) (node (lf 6375563279) (lf 1859779) (lf 1908965) (lf 3359067)) (node (lf 12416589993) (lf 120410282221707) (lf 132507057873069) (lf 3441023))) (node (node (node (lf 95118293049483) (lf 16107044899) (lf 95118293049483) (lf 95118293049483)) (lf 1080961228892078224) (lf 8929188018558074372242) (lf 1711438234930479196)) (node (node (lf 3691175943) (lf 117661569302606) (lf 3691175943) (lf 3691175943)) (lf 94300641405253634983526424) (lf 12765561280206010400794) (lf 3326259)) (node (lf 811043) (lf 56630151028807) (lf 1044962122311188646) (lf 3457383)) (node (lf 129204361715851) (lf 13758980237) (lf 132506990739664) (lf 9664503824)))) (node (node (node (node (lf 1204363) (lf 126454038577176) (lf 1204363) (lf 1204363)) (lf 15906349229) (lf 114363102478478) (lf 16309313715)) (node (node (lf 113811198713999) (lf 12214337590) (lf 113811198713999) (lf 113811198713999)) (lf 7852204085) (lf 1761367) (lf 3350935)) (node (node (lf 12416393367) (lf 128657491050586) (lf 12416393367) (lf 12416393367)) (lf 4362575925) (lf 14832738461) (lf 3506497)) (node (lf 30239724199943) (lf 5436416071) (lf 136905372803241) (lf 3482023))) (node (node (node (lf 11208351879) (lf 126454307012636) (lf 11208351879) (lf 11208351879)) (lf 96768768688270) (lf 132505178595473) (lf 136905641074869)) (node (node (lf 5570224147) (lf 14362001472) (lf 5570224147) (lf 5570224147)) (lf 30239992635415) (lf 1777753) (lf 3440927)) (node (node (lf 120407060603027) (lf 133056342933606) (lf 120407060603027) (lf 120407060603027)) (lf 1441222253865304120) (lf 106994141352965631956762658) (lf 3490127)) (node (lf 8486322021408760414342) (lf 1663051) (lf 15772442795) (lf 3539321))) (node (node (node (lf 5033517067) (lf 13825761358) (lf 5033517067) (lf 5033517067)) (lf 62126769446953) (lf 102158438002440724053245970) (lf 136905574121688)) (node (node (lf 99516071190675) (lf 1597541) (lf 99516071190675) (lf 99516071190675)) (lf 35737953558569) (lf 14564368537) (lf 3359023)) (node (lf 157236471218190) (lf 1646787) (lf 57731273482279) (lf 3490139)) (node (lf 15637881001) (lf 8043708269824413548682) (lf 1080994217999302828) (lf 83572547584016))) (node (node (node (lf 1140973579) (lf 16643981347) (lf 1140973579) (lf 1140973579)) (lf 3691405331) (lf 6241820755) (lf 1711431637323710524)) (node (node (lf 84023517546404981246148614) (lf 126457662455886) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 101717107875993) (lf 14832853195) (lf 3424567)) (node (lf 1859747) (lf 56630687883271) (lf 66528037642343) (lf 3211625)) (node (lf 1053937981793255562) (lf 14832738445) (lf 1085497268139327664) (lf 131951059927056)))) (node (node (node (node (lf 1597587) (lf 136349643374616) (lf 1597587) (lf 1597587)) (lf 26941189316623) (lf 62127843434573) (lf 2007157)) (node (node (lf 927820697673220230) (lf 117659958689846) (lf 927820697673220230) (lf 927820697673220230)) (lf 12416622771) (lf 12617996333166656897046) (lf 3514795)) (node (node (lf 7969822186296669536392) (lf 15435874405) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4094074909) (lf 778331) (lf 3195205)) (node (lf 88859811084653856798556166) (lf 7047094345) (lf 1925227) (lf 3424627))) (node (node (node (lf 13356032135) (lf 136349911810076) (lf 13356032135) (lf 13356032135)) (lf 35737416622125) (lf 16174948553) (lf 66528306077785)) (node (node (lf 10134659219) (lf 15435874368) (lf 10134659219) (lf 10134659219)) (lf 1396146124410372118) (lf 66526426882073) (lf 3178789)) (node (node (lf 119857237680266) (lf 136355146301546) (lf 119857237680266) (lf 119857237680266)) (lf 1597507) (lf 8929260084949279064226) (lf 3293523)) (node (lf 7046766631) (lf 50033081278475) (lf 7584194667) (lf 3391869))) (node (node (node (lf 10403045515) (lf 14631067738) (lf 10403045515) (lf 10403045515)) (lf 132503030849709) (lf 133605361361107) (lf 136904768684216)) (node (node (lf 1677910035) (lf 15704342595) (lf 1677910035) (lf 1677910035)) (lf 35737953542169) (lf 9150562459341049888920) (lf 3506479)) (node (lf 1286297) (lf 1745097) (lf 1612345848116068390) (lf 3318163)) (node (lf 7181017131) (lf 6241755211) (lf 62129454063665) (lf 95667175669776))) (node (node (node (lf 5301739535) (lf 11677491246) (lf 5301739535) (lf 5301739535)) (lf 100617462112403) (lf 7852499029) (lf 1056881)) (node (node (lf 118207768879239) (lf 136353267253326) (lf 118207768879239) (lf 118207768879239)) (lf 136901614182553) (lf 1810525) (lf 3211577)) (node (lf 1417379) (lf 127007486189767) (lf 66527500754985) (lf 3391851)) (node (lf 3020251149) (lf 52232104534087) (lf 64329148424243) (lf 10200834072)))) (node (node (node (node (lf 1543626759) (lf 10469507100) (lf 1543626759) (lf 1543626759)) (lf 1360112928808026126) (lf 14027448525) (lf 7852679253)) (node (node (lf 9731956873) (lf 126456051843126) (lf 9731956873) (lf 9731956873)) (lf 12685090997) (lf 119311441748119) (lf 3457297)) (node (node (lf 6107144219) (lf 16107044965) (lf 6107144219) (lf 6107144219)) (lf 35738221977629) (lf 14832836817) (lf 3211591)) (node (lf 100616656707719) (lf 15638012103) (lf 1630362445917470762) (lf 3309941))) (node (node (node (lf 900812294115631238) (lf 12215148598) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189333009) (lf 8855378520966094717072) (lf 13872528070710125199448)) (node (node (lf 14161207443) (lf 16643981376) (lf 14161207443) (lf 14161207443)) (lf 100617327796375) (lf 119311441764505) (lf 3309861)) (node (lf 10537361549) (lf 811075) (lf 860261) (lf 3424599)) (node (lf 7046897705) (lf 99740291179273090748661770) (lf 7584194637) (lf 3539325))) (node (node (node (lf 13624369291) (lf 15435874339) (lf 13624369291) (lf 13624369291)) (lf 132503030833297) (lf 120410953375891) (lf 16242262234)) (node (node (lf 47832447000599) (lf 16241279043) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023593) (lf 50033349713947) (lf 3244337)) (node (lf 1335331) (lf 1876181) (lf 128108608413863) (lf 3342691)) (node (lf 90068884478223274941366282) (lf 7315496973) (lf 13577380161131920359472) (lf 13087408144))) (node (node (node (lf 3154239495) (lf 119858445107246) (lf 3154239495) (lf 3154239495)) (lf 819754100241744018) (lf 16443416787) (lf 8657969217)) (node (node (lf 819738705199775878) (lf 126458199326806) (lf 819738705199775878) (lf 819738705199775878)) (lf 4094058523) (lf 6241820701) (lf 3473723)) (node (lf 1876137) (lf 127008023109831) (lf 108807751456828358694338600) (lf 3244397)) (node (lf 7315365933) (lf 12322848423588720590862) (lf 1666395641519685682) (lf 10201071640))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21d249fc45d0949 0x1f6a4a0c24704a2 0x25064a087d7048a 0x250e19c833f0aa5) (w 0x25160b081670aa9 0x103a4a3c3a306c1 0x177a4a4c4130736 0x1d410d494b9282)) (q (w 0x253e3e18760929b 0x1c1c4a8c7c30d55 0x1b4a4aac14d12a7 0x255e3b286d38f56) (w 0xcc24acc7c30e0d 0x4b40a6495b92a6 0x257e02c809492bb 0x25860478423081d))) (q (q (w 0x1c3a388c6990e21 0x258e35983330d2e 0x1c2c4b2c7ab0f51 0x1ea43d5878a92cf) (w 0x25ae299856292d3 0x1b3a264c4c906c1 0x15bc31f496d8f86 0x1a6c3e0867292df)) (q (w 0x25ce3e187a492e3 0x1ea634987a90c85 0x1e924bac7c30f81 0x25bc2a98977929e) (w 0x1f0c37c49798ade 0x1c6c3ab86be92f7 0x1d9a4bec34d02e6 0x26062ac897f8d2a)))) (q (q (q (w 0x25d43d249838f5a 0x26164b7867312eb 0x1baa367c9590d9d 0xb2c161497392e6) (w 0x26260e28594930f 0x251a4c5c02d0821 0x263e208898d87c2 0xe041b083c50031)) (q (w 0x1f0c3c3499186ea 0xd824cac7c11327 0xd82211c4230852 0x1a6435a4429878a) (w 0x1f34096814f132f 0x64410c49998ce6 0x26760d182c69337 0x19ca4cfc2450665))) (q (q (w 0x1a643e649a18f96 0x1ac235ac6b50ce6 0x20ca4d1c6d50f1e 0xc4c41449a58626) (w 0x35416149a7865e 0x26ae07b84aa9353 0x104a4d6c12d029d 0x15bc4a5498f931e)) (q (w 0x26be0ed821a9297 0x104231ec63d0bbd 0x1ec437049b1885a 0x1b860b982750d6e) (w 0x26ce1cf855f0b25 0xcb24dac3c50815 0xa8c31949b7862a 0x189418c86689373))))) (q (q (q (q (w 0xfac2f449bb8cea 0x264c3b049bd8bda 0x155c4dfc5d90ec3 0x270633a85b70ade) (w 0x15bc32289690bb5 0x9fa4e1c6750b6e 0x25ec38349c5852e 0x27262c185e8938f)) (q (w 0x26324e5c42b0bcd 0x1e8c38c49cd88f6 0x1c66280834d0ea6 0x195a3a9c1a50ac9) (w 0x27462c189cf8996 0x274e198895302a1 0x275646388530031 0x1cb24ebc69b0f69))) (q (q (w 0x27663e4872d8f1e 0x1bba397c7590e5d 0x1ee438446938d26 0x277619889db8f6e) (w 0x277e09781310031 0x1c023a3c7c30e8d 0x1ee437d49e18d2e 0x1d3a4f2c6ad13c7)) (q (w 0x215c00c49e193c2 0x1d1c3da48579196 0x22ac421801893cf 0x27ae212836093d3) (w 0x27aa4f6c37f0815 0x1f1c33949eb8a0a 0x12fe25f84c88f8f 0x132628a851911f1)))) (q (q (q (w 0x4d24f7c6950da9 0xd8209ac137001e 0x22d44568137883e 0x27ce28d88e693e3) (w 0x27ca4fac51b115d 0x217400c49f38a3a 0x1bae3e186ea90bb 0x1c1a4fbc9670c85)) (q (w 0x27ee15a89f98dd6 0x1cfa4fec6970de5 0x27fe357873f8f56 0x1f0c39d4a018932) (w 0x264c3554a038f4a 0x281634986ae8d57 0x20fe449883f0031 0x19cc36a878f0f91))) (q (q (w 0x1b62503c21d0dab 0x282610e86d98d32 0x241a505c73f0e55 0x2836457889705a6) (w 0x1eda507c1a50591 0x1a5c3594a118f72 0x1ace26586528d2f 0x1ae239dc9590e75)) (q (w 0x284e0b986f70f66 0x214e47e8853030d 0x1b0250ac7150699 0x12a2347c1730d1e) (w 0x5b416446c188be 0xd142564a1782d2 0x278c3764a198682 0x1c9a376c2b7060e)))))) (q (q (q (q (q (w 0x1ee43a44a1b8f86 0x138c50fc73d143b 0x288e50281489443 0x289633c8675117d) (w 0x1d14513c9970291 0x28ae39686b09453 0x160c47f4a2d87fe 0x3cc08b4a2f9206)) (q (w 0x1b4e36986ee9463 0x542377c2cb0ca5 0x21f2519c87b145a 0x16c04a4a358a36) (w 0xe2a51bc4110816 0x146c47e4a398682 0x28f650081509477 0x4d40314a3f90fa))) (q (q (w 0x21ea520c3e30a0a 0x145c47c4a438a3a 0x6942b44a458a36 0x292628d88c6948f) (w 0x184525c1a50465 0x244208840f0716 0xcc44ac87c0949b 0x293e19289598ce6)) (q (w 0x22f2528c3131069 0x206a529c8b1088e 0xd1c2b54a55864a 0x81c1154a578682) (w 0x296621582570bd6 0x294e32e865914a5 0x155a52dc5171229 0x147447b4a5d8ade)))) (q (q (q (w 0x258e4b1815094bf 0xb9e4938a1305cd 0x20ee41d88790031 0x285e50c8a170031) (w 0x213e461884f0031 0x179a069c29b01a5 0x1154254429b8b92 0x298e0b481ac94c3)) (q (w 0x17ac2f483a50b25 0xa74303828294cb 0x299e08e882e8c0f 0x5423e5c7590f95) (w 0x152c3284a698d6a 0xe9c2f64a6b8a8e 0x1a543c64a6d8746 0x15241f585ce94df))) (q (q (w 0x1dd63e1877494e3 0xe0c2084a738f4a 0xc740ed830894eb 0x29e6121833294ef) (w 0x1e4a3cbc7ab0f2d 0xe0401c4a7b8f86 0x29f64ed832e8073 0x1dd43da4a7f8cd6)) (q (w 0x29ec3c34a818b3a 0x275e4eb87929507 0x1732542c7a50c89 0x28443d34a878a92) (w 0xcba3d3c6410cce 0x271c1834a898e0e 0x87a546c32f1517 0x1ec43404a8f8da6))))) (q (q (q (q (w 0x5cc00286b71523 0x2a5630d86429527 0x1e923cac7b90f29 0x8d42f54a9794f6) (w 0x2a6e0ed821e9533 0x2a7610d86cf0661 0x2a7e3388243062a 0x1a0634186810009)) (q (w 0x1eea341c39b1471 0x278c3b147a98f52 0x2a8e50887889543 0x19a2552c0350821) (w 0x18642ff4aa78c2e 0xad44b986449553 0x104c341840e9557 0x2ab64e383308d07))) (q (q (w 0x1b42557c20303d9 0xb4c40b4ab18f72 0x271c1844ab385a2 0x2ade0ed888c956b) (w 0x6255cc42706c1 0xc2a55dc02d0176 0x1a643814abd84e2 0x1c0e2da866c8d33)) (q (w 0x156255fc31d0cd5 0x151429b4ac18322 0x25ec3da453782de 0x2b1634a86f09587) (w 0xcca563c3c90825 0x15bc3224ac985a6 0x1c9e4c987269597 0x8ca4c9c6950e19)))) (q (q (q (w 0x264c3c64acd83a6 0x23924c9c3330f1b 0x1802567c8ab05a6 0x27e41594ad184e2) (w 0x288c1594ad3865e 0x9c456ac2d501b6 0x2b663c7877a95af 0x7041174adb8dfe)) (q (w 0x1d9e562876695bb 0x2a862ac8aa11579 0x1dda55ec271060d 0x2b6c2cf4ac58f72) (w 0x11fc2334adb8612 0x2b8634c830495bf 0x1dda2b3c1890acd 0x1ec439947779562))) (q (q (w 0xd3422687150e67 0x1c863d887209563 0x149a4f5c50313d5 0x90c3f74ae38856) (w 0x8441228ae59112 0x2b964a08ae495cf 0x19b2565c6711595 0x19744584ae98b6e)) (q (w 0x2bb616a88be95d7 0x12a41ba84bb06c1 0x6422f8aef895a 0x145c45883cb0782) (w 0x2bc642188b51156 0x2bce28b83cb1161 0x27d457880fb13d2 0x2bd628e88ac95e3))))))) (q (q (q (q (q (q (w 0x2bd257bc5171161 0xdd42554af195e2 0x100c2554af98982 0xd8423d847d0a4e) (w 0x22b257dcaf915de 0x11ec4c6851d0822 0xcc01b84ab095a 0x22d44558af1005e)) (q (w 0xbc2098af193ea 0x177257ecaf5006e 0x1eac3b24aff8b6e 0x298c0e182c28ecb) (w 0x2c061bf84128f57 0x22b4455842513e1 0xd8428285269607 0x102c2288375093a))) (q (q (w 0x2c1e02b840e960b 0x1144582cb031609 0x2c2645688b51156 0xd82585c37506c1) (w 0xdd427a8b0d8a0a 0x2c3e207840b00ae 0x12ec588c5030a4d 0x70c04781ac9627)) (q (w 0x30420782c302ba 0x131428284f513be 0x12b42548aef06fe 0x2c4c587801901f6) (w 0x13d44ef815c835b 0x2c0c577850301f2 0x2c240d6841f085a 0x147445685171162)))) (q (q (q (w 0x22d44558af115fa 0x207a0d6c9f51086 0x1bb44ef8af1863a 0x22f406a803304e2) (w 0x13d432d811915de 0x210c45a88ab0a06 0x6b444789f50312 0x107c1fa8b0315ee)) (q (w 0xcc01b84ac8ddb 0x2c26241836095fb 0x13d42828b0b0815 0x26f42e54b0b9626) (w 0x141403483f30cba 0x2c4c585836113be 0x23c1ba85171162 0x714207840b0122))) (q (q (w 0x6c40d7817b0382 0x6b442188b51156 0x1a64fa86ed13da 0x1a401780370819) (w 0x22b2034caf50dda 0xdd420546ed95f2 0x2c2e4568b0313bf 0x22ac28e8b051159)) (q (w 0x2bdc03489f5116a 0x2c142288af6960b 0x7b2034c06913ea 0x210c11785b100c2) (w 0x6bc0bd81c100d2 0x27d4421837f0362 0x6b657a8037035a 0x2bd20d8c39d0951))))) (q (q (q (q (w 0x6b603481ad0812 0x22b425d83c106c1 0x22ac22f84a50a3a 0x6b403489f5116a) (w 0x16c582c01915ee 0x2c3e455884300d2 0x22c422f84c10949 0x6b44fa8b0f0a2e)) (q (w 0x210c034805b0032 0x210c5824b0f9156 0x2c0c2084b059156 0x2c3c0d6851d115a) (w 0x2c165828b0f86ae 0x2c12589c18104cd 0x1292579c06915e6 0xf1c1b084510976))) (q (q (w 0x22d445585151162 0x2c1458781ad13ea 0x2bcc45643c780d2 0x273425543c7878e) (w 0x27d445a88ab15fa 0xf1c01981ad00d2 0xf1c01781ad0822 0x72c2c9406995ea)) (q (w 0xd820d6c5e70bd6 0x223a1e3c4bb0982 0x273616582d5058e 0xe2579c3810959) (w 0xd844f484ab0752 0x22ac228845f1322 0xf041e58843116a 0x1a445a88ab15de)))) (q (q (q (w 0xe628e88ad0782 0xea615a86d30431 0xd82369c42b0bd5 0xe44fa499189a2) (w 0x2a5c321403995ee 0x129e1e384a695fb 0x2bda582c5b51531 0xf1c4fa4b0f89de)) (q (w 0x22d457b83c10a4e 0xe42028b0f1156 0x2c3e0bd82fa8073 0x129a01cc03915e9) (w 0x17ea253c3e309d6 0x1e94295869b0f26 0x18642b58643116e 0x273432e88b90a72))) (q (q (w 0x210c45a88ab0ce2 0x12bc22088bd00d2 0x131426188bf0ffe 0x27d4256845d0956) (w 0x11f41b0479395ee 0x195c1518630939b 0x14743764b158c9e 0x153c2cf46ed93ea)) (q (w 0x1b443bd85db0432 0x1a6c34886950f0e 0xc2437c86fb0dfe 0x76c338831d0b6e) (w 0x22f456b888e8a9f 0x1ffc45f865b0592 0x30425484c50986 0x15c4f489f50186)))))) (q (q (q (q (q (w 0x1a4207806d0062 0x46445887930072 0x1a462818b0c8187 0xd82061c0c315e9) (w 0x22ac28185050dda 0x27d234ac8b1116a 0x1a5427a8527093a 0x1e4c01c88b10186)) (q (w 0x25042a740398a2e 0x153e25b86428187 0x2bba061c0c310e9 0x22b4581841f08a2) (w 0x27d428b851d1162 0xe601c88b51156 0xdd425284eb1615 0xf1c281836107ea))) (q (q (w 0x1a5645588b50a0a 0x1a6e45b852b1171 0x103234ac69515e9 0x12ec1e389f10782) (w 0x27a401a84a50982 0x22d44558abb0176 0x1292368c8ad1086 0xf041e385270806)) (q (w 0x147445686d109ea 0x1a5401c88b51156 0x13d41e58af48da3 0x22da376c6d10d2a) (w 0x10ac1bf88bb0186 0x22b42078413085a 0x197428e82331172 0x4c402e8057103e)))) (q (q (q (w 0x1b44376811900be 0x1474581406980d2 0xe424f86950a4e 0xad201cc06908a2) (w 0x1642034c5570ece 0x30e3278653039e 0x19c42ef87610aad 0xe601c8af68d2b)) (q (w 0x1b463388a810cd9 0x27d2376cad90b41 0x109409b40398072 0x1be6215840a826f) (w 0x623b0c7ab0591 0x242a3b3c8030ff2 0x1c523bdc8ed0a2a 0x1c561a680051522))) (q (q (w 0x1e4e135826f1525 0xd820bac1750031 0x152c58a47ab886e 0x144c47347f98c9e) (w 0x21fa264c4c911d2 0x19b2421c87d0a26 0x27c633885b709fa 0xe1a29ac5450a69)) (q (w 0x117425449f5873a 0x26ae25f89aa9503 0x102a548ca8b0661 0x73c3294abb8792) (w 0x6c42564ad78c9e 0x21cc03a87d88363 0xf7c100897c95eb 0x19b416c82df08f2))))) (q (q (q (q (w 0xcbc09d813d0cd6 0x80638386a50f6a 0x2bde28d80dd0299 0x53a581c7b90d59) (w 0x2c2e18a830713ca 0x186433989750c85 0x2c5e50e87c492eb 0x1c5258cc67309c2)) (q (w 0xc221d8c3b1076e 0x47457b8b1b93ca 0x2c7e26184a8963b 0x2c861598a0502a1) (w 0x19e4591c325065d 0x19f44fb832e964b 0x149c0ac843e93ef 0x1732593c35b06ae))) (q (q (w 0x16dc2ce45cd87da 0xac1d080409653 0x17b20e6c1cd0743 0x2c0c3a44b2b8b06) (w 0x4b4272895d0e93 0x134c26783609607 0x8d42b685ec965b 0xb841998645165f)) (q (w 0x264626689909663 0x13923d5c4310f55 0x1732599c3b5023e 0x2cd62f685e7041a) (w 0x29b42f485c906c1 0x197432c8468966f 0x2cee08e814c9673 0x8ca59ec37f0959)))) (q (q (q (w 0xbc51b4add95ba 0x17c5834b3f8822 0x2d064a08332960f 0xefc34687050e49) (w 0x27f43a14b43800a 0xaca5a2c2b313fb 0x27fc0a84a05940a 0x28040a64b47892e)) (q (w 0x15925a4c0eb1403 0x1d0a5a5c1a10b0e 0x12643e5c6730f96 0x2d3e3e28672969b) (w 0x1ede3db87b90f89 0x2d4633387c58ce6 0x19b238ec71d0699 0x26fc2a94b5393b6))) (q (q (w 0x2d562f0864e937f 0x19b23a1c7590e85 0x2d323dbc6730f6e 0x1a643e64b4d81d6) (w 0x17625abc6730616 0x1bd25acc96f12d2 0xacc3e686f58e26 0xc7440d4b5b8ce6)) (q (w 0x2d7e598887496bb 0x12a25b0c15b0129 0x102a5b1c4a5006a 0x19025b2c40f0062) (w 0xc741834b678596 0x2dae52a89f696d3 0x2d925b6c0350825 0x12bc32b4b6f8856)))))))) (q (q (q (q (q (q (q (w 0x2d8c1c484a496e3 0x2dd625784a496e7 0xe2e2058b650715 0x149a5bbc4c30185) (w 0xcc5314b798986 0x2d5a5bdc2c10586 0x3ac0a64b7d825a 0xfb41f5852696ff)) (q (w 0x264423f80c29703 0x26543394b8386c2 0x2e160ad87fa932b 0x176c322894105c2) (w 0x2e1e43a87870f4a 0xb1a5c4c56f0aa5 0x2fc1614b8b838e 0x2e3e0d08564971b))) (q (q (w 0xdc1c34b918b16 0x15aa5c9c5630aca 0x26242b54b958706 0x1ee45a749898ac6) (w 0x2e5e18486fb8df6 0x10425ccc5830c9d 0xebc1c54b9b805e 0x2e7e096830a973b)) (q (w 0x4dc5d0c3c30715 0x7142c84ba386c2 0x10740ac87d6974b 0x126406e87fa974f) (w 0x13925d4c4af09aa 0x1c6c1a64bab825a 0x154c3ab83670e37 0x2ebe17087fa975b)))) (q (q (q (w 0x16025d8c2e1065d 0x6de2a98559036e 0x1d3a5d9c4c316e5 0x3ac159474f8eb2) (w 0x22144c28888976b 0x1f0c3c3894a976f 0x222444286730f82 0x12dc1708b6a8f83)) (q (w 0x10fc0ad87fb10ea 0x1f0e293835b164e 0xc1a5b5c42b0359 0x2c5c27146fb8df6) (w 0xda41fd4b178ce6 0x2eee2b6863e9773 0x179a5dec37f0949 0x6242aa4bbf8b06))) (q (q (w 0x27664ec86729783 0x1dc0a74bc387f6 0x1dc516814e978b 0x2f1e03b87d6945b) (w 0x252e20a842d1295 0x34a29bc3470a6d 0x5bc29a40d38172 0xa0e0b682828a6b)) (q (w 0x11920d5c1690355 0x152c3184465868a 0x14e60b785388c63 0x11a21c3c341070d) (w 0x5ac0f44469868a 0x7ae0b581ea83d3 0xf3a0f6c16b03d9 0xd1423343cf8686))))) (q (q (q (q (w 0x11ae1a2846a88cf 0x26ca0d7c169035d 0xd041c449b38a8e 0xa060b682808713) (w 0x26e213fc16d04fd 0x152c31949b98a96 0x7be0b581ee8c67 0xf421e9c34307a5)) (q (w 0xd0c4c643d18686 0x16462a38590931b 0x173a2cac5470b29 0x15242e545cf8a92) (w 0x164e2a385928b97 0x181a4e2c16d1389 0xd1456f460782da 0x2abe0b58aae95bf))) (q (q (w 0x2ce24fac34113e9 0x58c0ef4b39868a 0x25be33d896e83bf 0xefa2bec53f0af9) (w 0xcec1de43bf8676 0x15fe29f857e877b 0x189a2c0c53f0b01 0x59413a46278a86)) (q (w 0x6560b0819484eb 0x11322e1c5410b85 0xcf4227444d867a 0x6660b08198889f) (w 0xdca0cbc161032d 0xce41b843738672 0x14be0b3852e86e3 0x14c2296c1670a59)))) (q (q (q (w 0x145c4ae453182ce 0x25e633d897892bb 0xb9a370c1650dc1 0x143459342e790de) (w 0x2d0e19d8b42964f 0x2932520c50f1481 0x28645774a4d8026 0xec619d83b095df)) (q (w 0x28b2253c343094d 0x19e45274a2d8a3a 0x2bee50c8afa949f 0x28ca5d4c51b1751) (w 0x28d451f4a339486 0x1a2e3458004947f 0x12346c68d0009 0x1a1c00246858d0a))) (q (q (w 0x1634480048d0f 0x5ca344c6b702e5 0x1aec0b946b78d72 0x1aee35e81728d73) (w 0xa520b9c6bf02e5 0x1c5c1a642958dd2 0x1af63e68672869b 0x1a9a339c7c90ce5)) (q (w 0x1e3c34f46a78f72 0x1a8e3ac86a28d3f 0x1d6a354c7130d51 0x1ec436146bf8f62) (w 0x1a163d986848d87 0xd3235bc7b30d6d 0x1e8c343434d8f66 0x1ae63d186b88d0f)))))) (q (q (q (q (q (w 0x12374c7850f01 0x1e1435d40058f0a 0x1c4e3ab87368d77 0x1c6a345c7570d15) (w 0x1c1436647178eae 0x1b9e38286e68d9b 0x62346c7050d19 0x5e400c416982d2)) (q (w 0x5be0b7801882f3 0x620afc15f0031 0x5b400c416b82d6 0x5de0bb801882db) (w 0x62382c8490031 0x218400c471b90b6 0x1d5e43680188e6f 0x623acc8690031))) (q (q (w 0x219400c475b90e2 0x663ea80188f03 0x61a005c00b030d 0x540c340118022) (w 0x61e4258186802b 0x14b2297c33f0a5d 0xcfc298452d867e 0x14be29e852e8a63)) (q (w 0x14c2296c53d0a59 0x234442e45318a7a 0x1e3e1a385348f0b 0x26ca29cc5450a71) (w 0xd1c0b747a3838a 0x57e423815e82df 0x1c6a382c3370e09 0x23440c3471b919e)))) (q (q (q (w 0x1cde46a8736830f 0x1d623abc8e10ead 0x23943ad475991ba 0x1e0646c87808eb7) (w 0x26da00cc7df0031 0x146c5bf47b18cf2 0x1ee628b8b028f67 0x29323e4c3ef1481)) (q (w 0x146c5a647cd800e 0x12cc25887168fab 0x211e50e8b4e8963 0x1002424c3630815) (w 0x1cb4274849b0286 0x1f1c3398a1d0e7e 0xed45dc484b969e 0x15bc2db85d890b7))) (q (q (w 0x223442ec659110e 0x1bea430c8891706 0x143440d8123063a 0x48c57b486584d2) (w 0x149c2578b8690d3 0x21742b785b7082a 0x21ea436c659110e 0x21c620a842b10b6)) (q (w 0x8340bd85930bd9 0x23460d688cf950e 0x29bc436888910e2 0x219433989710e5a) (w 0x21e44418361111a 0x210c32c888710fe 0x2da2432c88510fa 0x143440d886d8246))))) (q (q (q (q (w 0x1cb44f188710a4e 0x13340618673169e 0x221443e884310ca 0x21fc43c888306c2) (w 0x21961348659110e 0x19b444485b516d5 0x25ec5a787b513e2 0x48c18e830713c6)) (q (w 0x220c27b850d1036 0x26ce4cb895c91ab 0x1054444885d0f22 0x223446a852715c6) (w 0x9a44428659110e 0xaec4e248d581aa 0x2f446a8653136f 0x219425d84a916e6))) (q (q (w 0x185443f888306c2 0x219632c88790a6a 0x219446ac67910e9 0x1f0c21687c090cb) (w 0x210c339872d10e2 0x19d4442887f10fa 0x25c23e1c527082a 0x17643c389f18a2e)) (q (w 0x2b8c444856f0b6e 0x19d420a87c316e6 0x18a4243888d0a4e 0x22144328617090a) (w 0x21fc43c888306c2 0x21823e1c659110e 0x19cc3968a6f10e2 0x114c43e8659110e)))) (q (q (q (w 0x221443c888306c2 0x21fc29388d5082a 0x114c421847b08fa 0x21e444183610f86) (w 0x2c0b647c38cb6 0x4b457b48618022 0x2222432c1570ff6 0x217620a843110ba)) (q (w 0x21b4438c8651035 0x26845a7869713c6 0x21fc520c87d1086 0x1b428b8a68949b) (w 0x20ec20f83c5081e 0x2d8c5b980d5017a 0xcc2581c8790952 0x2cc45a6c31515ca))) (q (q (w 0x21b440d815910ea 0x25c44f187110f4a 0x149428b8b4f0d7a 0x2c0c25784c50ff6) (w 0x14d430a8269149a 0x196443f87c310f2 0xed4206887a949b 0x53c274806d075e)) (q (w 0x48c40d440d825a 0x13dc28784e31607 0x12541b1840c96d3 0x2c925b5c4af10fa) (w 0x12742064b7f85c2 0x21745b4852716d6 0x29bc34b87430e9e 0x196444386731342))))))) (q (q (q (q (q (q (w 0x293428b8441111a 0x21fc3e18885111a 0xc745568874881b 0x17ac40d823510da) (w 0x10c429383ed0a1e 0x290242ec8830186 0x1854134885d0986 0x21fc3e188790a6a)) (q (w 0x2c6229ac40d0cb2 0x1664336485d876a 0x1d1c508830909ce 0xcc4383870912f6) (w 0x8d418e812310ea 0xfb4287881b0bd6 0x30c218852709ee 0x196444387c31106))) (q (q (w 0x1d8443944e78882 0x26843a1849701be 0x1fec00480bf018a 0x135443e884308ca) (w 0x110427384af0986 0x1f0c1ad840d0a6a 0xfb42f5440d90fe 0x103646a840c89cf)) (q (w 0x7dc0dc839512f9 0x176c320863f08ea 0x4ec09e83090bb2 0x1aa434c8a6f12ca) (w 0x19ac3df87bd0f76 0xc74091856f0b6e 0xfa459a881b1112 0x220444184f70a1e)))) (q (q (q (w 0x221c1ea883910ee 0x21ec28a87c083ef 0x10542198431083e 0xa142c981f70a4e) (w 0xd6c442863302fa 0x223430b86590f86 0x2edc28a887a83ef 0xcca1cac431083e)) (q (w 0x145c5db447585c2 0x25f229ac4af10fe 0x13e43e0c5750aee 0x19a4333863f0636) (w 0x2d3c4b88a110f4a 0x14d40d685b50a2e 0x12bc3198285072a 0x2204441888d03ee))) (q (q (w 0xd6c442883910ee 0x185c43f87c307aa 0x276442d41f7881a 0x21ec5b9851510fa) (w 0xe562938415083e 0xc7433589f10f69 0x21fc27b850f1036 0x1f0c4428879072a)) (q (w 0x185c32c888710fe 0x2d743354395881a 0x206c27e8abe8a6b 0x26843da869710ca) (w 0x130c43e884312e2 0x185c43f81f7072a 0x2fc3b041f7881a 0x18140fb43958012))))) (q (q (q (q (w 0x25c438341f7881a 0x1f0e3888330881b 0x19ba42dc9950bb9 0x284418484e50b32) (w 0x7da337c9e3143a 0xf041c541f791aa 0x7de32d81f693b3 0x1eca4f8ca0b0801)) (q (w 0x28ac0a74a0b823e 0x293602d83d29483 0x21ea556c4110816 0x8345434abf977a) (w 0x19ca58cc5e70bda 0x221c4448b2915b2 0x12941b18bc296bb 0x115c229884296d7))) (q (q (w 0x10b44a085dc88af 0x38c3464b83882a 0x1a3a5c3c15101d2 0x295419843238646) (w 0x211c2724bb99282 0x206c5e1c123108f 0x2f261da84f70a1a 0x48c33689e709c9)) (q (w 0x26225e5c31d09fa 0x1cbc29483fb06c6 0x264444189a116ba 0x2f2c40d8ba7164e) (w 0x21ec1da88890b6e 0x220c1b0865b10fe 0x196444381f710f2 0x2f3e06e87b8979b)))) (q (q (q (w 0xd9427e81230401 0x1cbc43283fb1036 0x22344d089710d2e 0xc5441c88771102) (w 0x2e62100c87d10ea 0x114c5b54bd18c52 0x149c20a8bd10402 0xdac1b287148403)) (q (w 0x1e942928b5e96d7 0x1fec44689710e0e 0x80425784cf1322 0x21ec1da8bc9179a) (w 0xd840fb8659110e 0x196c43f88791106 0x22242db87b68403 0x2f26443831d16bf))) (q (q (w 0x156c30a82690df5 0x2f2421586f91632 0x11f424384f7075e 0x143440d8123063a) (w 0x8d41988874979b 0x2224388842b0bd6 0x13942da85b70ea2 0xc740918bcd1796)) (q (w 0x221c27b850d1036 0xc543c68330979b 0x21d44a08b8317a7 0x114c5de4bd5885a) (w 0x2f562db8bd497af 0x149c5eccae31112 0x2ec25e6c887179a 0x25c43838875062a)))))) (q (q (q (q (q (w 0x133c4c887fb111a 0x7dc32c8201179a 0x21fc43c888306c2 0x12ec55f42018cb6) (w 0x80422b88430a2a 0xd840fb865b10fe 0x1762100c8791106 0x2f1c1fe4457932a)) (q (w 0x2cca421c415087a 0x14a44c44abf89fa 0x1dd41fd859d06c6 0x25042ee87871436) (w 0x1eda599c4150866 0x1ede27b850f14aa 0xcc25e6c40d0665 0x2e9c40d4bdb96a6))) (q (q (w 0x2f7e05f846497bb 0x21ea5f0caa30cd1 0x2f8e1d783b513da 0x1b94337828b04e9) (w 0x13743458315060e 0x125407180e909be 0x1f544f187430932 0x20e443b8b4f1342)) (q (w 0x102c1b183bb0be2 0x21f41d783b510f6 0xccc4b3864489bf 0x179c11a856d0cdf) (w 0x1a5c4ae47d58bd6 0x1a3439c4be59342 0x2c41d4be7889e 0x15a241dc011002a)))) (q (q (q (w 0x5325f4c56d0312 0x29041fe4beb8d6a 0x53a520c077083a 0x75c4be4bed80da) (w 0x2d7e5af888697df 0x1edc4f185990611 0x143c40d831d169e 0x211c287881b0246)) (q (w 0x143c40d812309ee 0x1964443820110ea 0x211e0968a408f6f 0x21ec2db83b51665) (w 0x220c218841f1112 0x1964443820103ee 0x2f8c26f88749483 0x12bc0fb8659110e))) (q (q (w 0x137e3db8a410a4e 0x17ac3a882350f85 0x2d7c27287c38b6a 0x295409684fd1796) (w 0x135c0ab88751036 0x14038814e9667 0x113c0ac87350fae 0x13e427e80b51036)) (q (w 0xc1c27284e903ba 0x4b441c88770612 0x1c1c4a8897b0e8e 0x21d418a82e1065e) (w 0x2ccc24784c50ff6 0x1edc520852709be 0x196444385f1111a 0x211a26fc20106b6))))) (q (q (q (q (w 0x1f5c444887b076a 0x221c2198431083e 0x2cd23dbc2010cb2 0x2f2440d4a418b06) (w 0x220c27b850f1482 0x261e13489869667 0x1b443e80dd147d 0x8d45ed4b5f8ff6)) (q (w 0x160c2f385ed0b6a 0x12bc26a8b5e97b7 0x102c1b18b330a4e 0xed45f1887b081e) (w 0x2f2a599c887075e 0x290440d88890b6e 0x2d7e44388830a1e 0x2f2c5ed85b71111))) (q (q (w 0x1b825edc31509fa 0x112416882d705ba 0xc1c274832f03ae 0x278c50e87070612) (w 0x21943568951025a 0x21d418a8bdb1036 0x2de426a887d0ff6 0x1edc5998b5f0a4e)) (q (w 0x221c2f8888109be 0x7de10081f70cb2 0x2562100c5b710b5 0x70416044df95ca) (w 0x216e32d887e8f6f 0x118425641f783ee 0x2d7e28b887e9667 0x2d7a5edc3850959)))) (q (q (q (w 0x2f420fbc1f70cb6 0x23540fb4be3899a 0x2fc6508866a83ef 0x2fce2fd87970e55) (w 0x1ce039836d07fd 0x1da21b6c9e709c5 0xda42a984e10e9e 0x103419749e7876a)) (q (w 0x2fde2da85ea97eb 0xc74091836d0cd5 0x2fc65f88b4e86db 0x19025fcc619063a) (w 0x28e42084bfb85aa 0xf4c5fec05b000e 0x21b42fb84e297ff 0x278c50e886d8cd6))) (q (q (w 0xc744b88b4f0f6a 0x7dc4458c018246 0x17dc3354c039036 0x143427b8c028bef) (w 0x220c1b0850310fe 0x140c43f851710f2 0x300e43c888306c2 0x37424b873b0665)) (q (w 0x21d43fd84b705c2 0x1cee0ac81571282 0x1252602c0dd17d5 0x3a41fc83b10966) (w 0x1a5c5f5814f01c6 0x287427489a10e86 0x277433540e9969e 0x277630c84fd064a))))))))) (q (q (q (q (q (q (q (q (w 0x56c3888b7f0ff5 0x277433589410f7e 0x186443a84fd064a 0x301e06a84aa96ff) (w 0x26a2604c02f02d1 0x185c2fd49a984d2 0x12dc06e8b469817 0x206c08f80e8981b)) (q (w 0x3a641c888102ae 0x1e0a607c0dd092d 0x15f23c1c5c30e2e 0x2ca22bec6b70ede) (w 0x1864295896f14e6 0x303603b8c0c94e7 0x210e4d0872f1085 0x206a608c31317e9))) (q (q (w 0x30343eb4c1396fe 0xb84608881b02b2 0x111c43a80e90ff6 0x2fe627e8bf881d3) (w 0x206c0ac8bc71465 0x35443d8beb023e 0x21f425284a906c6 0x137a074c87b01d2)) (q (w 0x1cec40d88750626 0x252a26fc889088e 0x21f45de8885132a 0x2b8c216888909be) (w 0x3a6293841501d2 0x137e4448b271825 0xebc29485b50b65 0x13a42fd866903a6)))) (q (q (q (w 0x28743ca8a110612 0x1f5c5e286ad13c6 0x4b418a84df087a 0x137e43a887b0c32) (w 0x1d3c5938b0309d1 0x221c1da89a11086 0x1104293887b09be 0x11b4601888d01d2)) (q (w 0x222c43c888306c2 0xf645a144df83ee 0x19a4037807101ae 0x28440a7895d09d2) (w 0x1c243fd89510e8e 0x206c19881570e0e 0x18645bf812d062a 0xf6643a88390b2e))) (q (q (w 0x25c43c385b71705 0x1f5c1fa83d9110e 0x2224293842d1282 0x3a422084df15c6) (w 0x21e4441836108da 0x300c0fb888b111a 0x140408e8bc481d3 0x1a3c36e875504a6)) (q (w 0xb642db85bb0d6e 0x19ac33481b903fa 0x21d418a8331065e 0x1af438387b5132e) (w 0x186441c888112e2 0xf645ec887a87b3 0x3a443f865d110e 0x220c1b0846d0a4e))))) (q (q (q (q (w 0x222c4468c0310f2 0x13f41b640e983ee 0x17042df897c86db 0x1cee508866889bf) (w 0x210e170831513ed 0x133c3fd861910ea 0x220c1b080e9095e 0x7dc445888d10f2)) (q (w 0x26fa267cb5f01d3 0x22142db856f0a56 0x290c5718bbd1112 0x28d422884a506c6) (w 0x28d24a5c527082a 0x1974443894b0976 0x222c44680e9099e 0x21e4441836103ee))) (q (q (w 0x160c5c940e99806 0x252e22084a8899f 0x206c4cac4fd1801 0x13340fb888b164e) (w 0x3a443c888306c2 0x13f4438887c9467 0x185c23f866b1766 0xb2c32b86530b06)) (q (w 0x265c43a8315065e 0x25c435e87070f6a 0x21e44418361099a 0x194a519ca3301d2) (w 0x2562581c2cb0c2e 0x21d44a08b83862a 0x13f4091886c978f 0x10b45e3888890db)))) (q (q (q (w 0xccc3c685de978f 0x28cc5718bc69823 0xd842668c030a4e 0x28ce07488791106) (w 0x21f406a84510951 0x1fec08e8c0517d6 0x10fc593815b1036 0x220c1b084cd0a4e)) (q (w 0x21fc0748c0310f2 0xda42a94bc79466 0x22145d9852b10fa 0x194c2b6858308fe) (w 0x1d9419782cb0cae 0xc544b887c70e0e 0x19744438bc710ea 0x220c1b084cd10f6))) (q (q (w 0x7dc44580e910f2 0x221c5ec8a3310fe 0x149c519887f0cba 0xd8407484cd1806) (w 0x221a519c8791106 0x2224293865d17aa 0x290c5af84cd15c6 0xd8460180e91466)) (q (w 0x138a519c8791106 0xe525e3c11f09fa 0x11d43fd4395818a 0x11d60ab88751282) (w 0x55c3eb8c0d0ff5 0x56423a4bd582b2 0x1af440d871108eb 0x2fe440d4b7f96fe)))))) (q (q (q (q (q (w 0x222421885270a1e 0x223443f8a3316fe 0x179a5bfc1f71116 0x220c41d4bd98ada) (w 0x2fe60c485649077 0x11a2601c5b70ccd 0x301625584a5017e 0x158a3bfc77f0b85)) (q (w 0x158a606c37b0b0a 0xdec2b14c138a72 0x12400f868c982b 0xf42024c3ff07f6) (w 0x196c4454c1787ca 0xaac16188729833 0xb2c06a85ff04d2 0x17ec05a844c90e7))) (q (q (w 0x3f45ed4c1b8bfa 0xf741eb859c97b7 0x21ce4398496983b 0x21fa60fc68f0ee5) (w 0x18646014c218cba 0x34e06981169807 0x308e2b5839f0ac9 0x12aa5eccbd90aa5)) (q (w 0xdf41b04c25870a 0x30a63838332984f 0x111c1b68bd51035 0x21cc54a436d90fe) (w 0x149c1ec84af0886 0x223430c887d0862 0x1f1c4b287970e7e 0xc5443a43d989b2)))) (q (q (q (w 0x21ce44485b70cd2 0x14d627b85070a69 0x149c54ac3a71631 0x222c1ec80e9086e) (w 0x1864439865d110e 0x2d3c508888d1116 0x284429a865d110e 0x22344458619169e)) (q (w 0x2234445861906da 0x2e1457240e990fa 0xc54197833105c2 0xf66446836d90ea) (w 0x14d612782df0f61 0xf6635e871107b1 0x134c18a8baf065d 0x21e43d5852710ea))) (q (q (w 0x134e1ab888d1106 0x1442439c65b01d1 0xd5443e84d310ca 0x7dc1ab887310fe) (w 0x1af44cb871101d2 0x16d42f740e987b2 0x134e1b4849487b3 0x25d2432c0dd14d1)) (q (w 0x25045274873975e 0x21d40ab815b1036 0x2ee65dc8874975f 0x2ee45c28a551761) (w 0x93c1964b8590ea 0x189431184df05be 0x2e125d8c66d0cd6 0x16fc2ec447588ea))))) (q (q (q (q (w 0x1c4423a45bf882e 0x21ca23ac8890d7a 0x28ca439c4af098a 0x2e1629384370862) (w 0x1af4388887306da 0x2234445887501d2 0x141c52a8bf086db 0x186443a836d09ee)) (q (w 0x301252ac88d1116 0xf625dcc35706f6 0x190433382350ada 0x1c444b28a110666) (w 0xb8435e87c7169e 0xd5c28881570ff6 0x14842918b7f06aa 0x13dc446888b0c32))) (q (q (w 0x223452a836d08ea 0x2e1423a436d90ea 0xdb40fb84c1111a 0x196c1b640e981d2) (w 0x11d618a832e87b3 0x295617086bd0e22 0x16161aa85851631 0x1fea4a5c0d51295)) (q (w 0xf64288815714aa 0xd5c1aa8875111a 0x3a6074836d03ee 0x17ea1b6c4410bfd) (w 0xed45e143d98a5a 0x54e03e815294ab 0x1426285850906c1 0x142e35c86c903bd)))) (q (q (q (w 0x15942b180370355 0xb1c14b82828d93 0x11ec4c64b7f8592 0x2f5616586509787) (w 0x2fc622580e30935 0xd82615c58d06c1 0x158a616c4c7097a 0x162460a4c2f8b12)) (q (w 0x30c607e8c24982b 0x30ce2b1839d1725 0x2e6461ac4871629 0xfa44a34c378b06) (w 0x163458a49478906 0x17142f34c3986ae 0x30f631886529877 0xcc241dc1c71075))) (q (q (w 0x1a2c3634c3f862a 0x1dc40db4c41832a 0x310e03580a48ee3 0x15b42c685d91111) (w 0xd5c1d28b14988b 0x21d44a08c3e988f 0x15b42ec87910e22 0x28cc1ad8433162a)) (q (w 0x308444385b7188e 0x2e142938889082a 0x19b2610c0e91106 0x21d41928a4f0baa) (w 0x1c922eac9710f6a 0x16dc6224c498d1a 0x2c5461c88890baa 0x141c40d84f7110e))))))) (q (q (q (q (q (q (w 0x141451989710f0e 0x3a443f8c210a06 0x175643f865d1106 0x30863e387970bf5) (w 0x2854340812902a5 0xdac1b284430896 0x220406e8ba9092e 0xf54257883910ee)) (q (w 0x1d0c34b84d50ff6 0x21e444189911342 0x3a42ea84c310fa 0xbb432941539116) (w 0x175617886568897 0x2da45c24c458b16 0x30e451989a10e9e 0x222c22380e91106))) (q (q (w 0xd6c5194b6982a6 0x2b40244c4b86ae 0x1d7c38b83650936 0xedc62040498eba) (w 0x2b40d98025055e 0xda424d855707f6 0x17ec2ff80490a5a 0x2e9c2ef85d90cc6)) (q (w 0x220427c84fd1036 0x16fc223883910ee 0x1a5c60088708093 0x1f1c3b287970092) (w 0x1e1c4d0872f0e86 0x220c58a856d12e2 0x3a45b488891896 0x12644581530b2e)))) (q (q (q (w 0x2ecc1c480091671 0xe7c62588790b06 0x1f5c0968a2c855f 0x13dc29384150866) (w 0xf841f18b78876f 0x21d40ac8b4c8cc7 0x25c43838c011036 0xedc1fa82af1116)) (q (w 0x220c58a839f1466 0x312c26c8c0506c6 0x54c074804910fa 0xabe5e985de8093) (w 0xede2c8817d0c61 0x2f7241ccb4110e9 0x17cc333487189fa 0x1ed42ec887110ba))) (q (q (w 0x222c4b88b5d0f0e 0x22242db8153076a 0x15b42c18049110e 0x312c0748883162a) (w 0xda4602887c90e3 0x16742da8bd906c6 0x2d743b28ac50f56 0x221429587c7169e)) (q (w 0x1364441887910e2 0x12444383b51116 0x134a024cc4b02a6 0x1eac61d44d3888e) (w 0x26843a18c0e90e3 0x111c26a87fb095e 0x12407484c310fa 0x17aa024c1531116))))) (q (q (q (q (w 0x18ac2254153882a 0x22061d185848897 0x12b25a0c0db0299 0xbcc3294b4d81aa) (w 0x2da632c804896bb 0x20ea5d3c321065d 0x20ee2f385ed0b8e 0xed40ac88470fad)) (q (w 0x196429388870a22 0x312c26c81f706aa 0x1240fb84d1074a 0x1f5e024885b01d2) (w 0x221a423c5331829 0x1ed433385b716d2 0x1f5c327861712e2 0x3a402481f709a2))) (q (q (w 0x18ac41d8b188faf 0x1eac2c6864f0cae 0x220c43c87d71112 0x7dc26883551896) (w 0x149a3ebc0e90092 0x1240fb84d1074a 0x10e441c483b81d2 0xb2c4b887070a4e)) (q (w 0x1f5c27b883b0cae 0x3a402481f709a2 0x7dc2688b849073 0x20ec41c88889077) (w 0x3a402487d709ee 0x14c435f86888093 0x14c61d7884881d3 0xd823ebc31d10d9)))) (q (q (q (w 0xdfc2b148398b8a 0x102c1ce838a9077 0x21b6295855290b7 0x194a5b4c12d09c5) (w 0x1adc36e4b858c5e 0x262c25546dd84a6 0x11fc1b0498b8702 0x285439083be97a7)) (q (w 0x163c2c18a628e43 0xd4015811697b3 0xdd4602402b9472 0x3ec59e4bdd86ae) (w 0x303e30c866a9803 0x1a3a61dc34d0e3d 0x1902620c24b049e 0x3ac0a842a98552))) (q (q (w 0x313e14386e0989b 0x189a628c02f0355 0x2c223cfc7170f3e 0x2fa43224c5387c6) (w 0x315e1cf840a98ab 0x12a262cc3cd081d 0x179a62dc46101f6 0x12742054c5d87ca)) (q (w 0x31861e1840a98bf 0x185255cc4211571 0x18a425486530576 0x163458c42bb88a6) (w 0x277a631c361084e 0xd545d049df884e 0x185405e89c49743 0xaec4e2c4a90ca6)))))) (q (q (q (q (q (w 0x17b215dc4530c52 0x29342084c65838e 0xad2526c37f13da 0x3ac4ae4c5598aa) (w 0xd541ba8aac98cf 0x233e1f288ce98d3 0x6b262ecc5d1631 0xe7c58c48cf919e)) (q (w 0xd5432d8659155a 0x233c1c54c6b884e 0x27361f189cc98db 0x154c637c56d1631) (w 0x104420783630782 0x31ce20484f498e3 0x9c45694c75895a 0x168a63cc31518ef))) (q (q (w 0x6a45ca4c7b83ba 0x6a41c1856898fb 0x320623d846898ff 0xdfc25580bf1779) (w 0x158c1d389889907 0x162c17b8656990b 0x30be1bb8c2e85ef 0x6aa5f6c11917d9)) (q (w 0xbc43284c878382 0xde42084c898b16 0x322e223849686f3 0x177a646c4470929) (w 0x18644fb4c8f8ade 0xdd423084a493ef 0xdfc3ea8bb69923 0x223426b82e10c32)))) (q (q (q (w 0x7dc44587fb095e 0x10441ce8a3307ca 0x220c6258137081e 0x324e024887b10f2) (w 0x130c43e87cb1751 0x4dc20883631926 0x220c024887b1896 0x111c5a347cb90f2)) (q (w 0x21cc4464b4781ba 0x12bc5a3887d0986 0x2196432887c90e7 0x21cc44581f70982) (w 0x1fec43f87cb00da 0x3741b18a3e90e7 0x130c1e0887d0816 0x12bc44188791322))) (q (q (w 0x2ea618a89f6947f 0x28fc4468c9385c2 0x1fec43a8527095e 0x220c625813702ae) (w 0x1f2c0368c1910f2 0x149c0ab887510e6 0x12443d8c4b026e 0x126a3e5c8791106)) (q (w 0x21f2439c4e1143e 0x10441d78375179e 0x21ec6258137081e 0x28cc43c88830092) (w 0x262c51b4bcf8ff6 0x2f3c036886506ea 0x21fc29081570ff6 0x13dc28785071466))))) (q (q (q (q (w 0x21ec62581370f96 0x56443c88830092 0x206c4ca887e8f97 0x278418448658f96) (w 0x13d435a8bec90ff 0xf04205840f093a 0x312c09b83c70a0a 0x21e4441804910f6)) (q (w 0x2786277840a932b 0x1fec207806d147d 0x264451fc4d50782 0x12443d8c4b026e) (w 0x135a5e7c8791106 0x22246258355175e 0x102c1e48c129113 0x222451983a7073a))) (q (q (w 0x2f3c4468619176e 0x12443d8c4b026e 0x12bc2f888791106 0x2c62444c865132a) (w 0x28cc1d3839d1576 0x21e44418c4b026e 0x2c1c23384f4975f 0x135c0ad8095001e)) (q (w 0xf045b2840f147e 0x22245d783550a0a 0x21ec6258137132a 0x17c443c88830092) (w 0x19745e4488990ca 0x149c27b87cb1036 0x21e44418c4b026e 0x2194444804910f6)))) (q (q (q (w 0x1b406a8a689037 0xdd4208840b094e 0x12443d8c4b026e 0x141451988791106) (w 0x17c44418c38894f 0x17ec248863e932b 0x1d943cb89650aa6 0x22142b6852b0f8e)) (q (w 0x19744438585166a 0x21f44ca888d0c32 0x1414519881b094e 0x4dc43288890a4e) (w 0x220c024887b1896 0x1964556449190f2 0x4dc2888527073a 0x220c024887b1896))) (q (q (w 0x7dc1aa87cb10f2 0x222c32d84911116 0xdd425240498922 0x129e09184e28923) (w 0x1223e5c48706c1 0x36c590404991aa 0xd841f685e69037 0x21e62c1856290cb)) (q (w 0x18c243dc41f1321 0x2fc0b44883890a 0xe0425548858066 0x222626284aa910f) (w 0xcc246ac2e1114d 0x74c11749958626 0x12ac23d898e947f 0x137a5d7caf30702)))))))) (q (q (q (q (q (q (q (w 0x2bfa2bdc5790af6 0x2442074bb78f1a 0x494094868c9793 0x2e9e16c8ba6979f) (w 0xc84197828f0cd5 0x8dc11e868897db 0x306655a8c3e9827 0x14341b04c95862a)) (q (w 0x32662938c978a1e 0x326e18782d7065d 0x327611b823d02e5 0x227400a8011107d) (w 0xbc1128c86993f 0x327e0058c9e990f 0x8ba045c08b0461 0x16c41174ca184ba))) (q (q (w 0x329612b822e9947 0x1192653c0910825 0x6bc1194ca988f6 0x111c5104cab95ba) (w 0x2d43704a21991a 0x2c362418b0c991b 0x32b61188aaf0465 0x28f2657c1ed0455)) (q (w 0x21c44c84a3d81ba 0x6742b24cb1899a 0x2f7e23d8bde9967 0x134a65ac3e107a5) (w 0x12524f8c36913e2 0x327a50fc4e9143e 0x15bc3374c9f913a 0x25dc2ab466f848a)))) (q (q (q (w 0x7140d749778c8a 0x6760ce822a996f 0x1ea265cc3ed0359 0x145c0a747a98596) (w 0x6241194cbb823e 0x29dc5618ae8997b 0x2a544674ac3863a 0x251c02b84f4952b)) (q (w 0x32fe1e5840b0826 0x30a61acc350c9d 0x17621dbcb15076e 0x185c32a4a839506) (w 0x1c8e35c87228cab 0x12aa660c5b50bb9 0x2aaa661c4a5110a 0x158c2b5856d0312))) (q (q (w 0x331613882b29557 0x17ea663c5e5045d 0x167a54bc96f152e 0x2b642ed85550426) (w 0x33263388a6f12fe 0x2b4a665c1db153d 0xcca569c67105a2 0x320425549fb93f6)) (q (w 0x5b2666c38115e6 0x5ec0f64ccf817a 0x1746568cab035e 0x32d42084cd19956) (w 0x10445e184aa996b 0x334e2de86689787 0x12b4254839d0711 0x2a4a66bc45f19ab))))) (q (q (q (q (w 0x2edc61f4cd983ea 0xf4427a4bb784a2 0x33760d282c699b7 0x337e0b581690465) (w 0x17a2621c1811885 0x1846554ce1840e 0x338e208840f06fe 0x6aa672c2d113f5)) (q (w 0x6ae2b1856b038a 0xe04579847b0955 0x1dde3bb85a099cf 0x6aa674c37f0ad5) (w 0x14ac5504ceb86fe 0xb0a550c19103b6 0x298c0be81c30506 0x6345494ced96fe))) (q (q (w 0x14ac2fd418d8326 0x33be13885fe8327 0x176a678c375076d 0x194c2b6861717c2) (w 0x29ac4944be18cae 0x196429b85b299e7 0xce461d837099eb 0x195c2b6855486e3)) (q (w 0x1e542ff4c3b929e 0x33e636c821899ef 0x246267dc2710561 0x33f62a285471076) (w 0xdfc5808bc31679 0x11ec24e898e9787 0x1b3e367821899ff 0x168a624cc490779)))) (q (q (q (w 0xdfc2b44d01875e 0xe9c1cf84aa9a07 0xacc58185fe9a0b 0x33b40178b7e8bff) (w 0xbc018856a9607 0x34263ca86009a0f 0x1042685c243187d 0x34362138b19073e)) (q (w 0xc12687c5830ac9 0xf4a688c26b0632 0x29b441c4d138b5a 0x34561f183d29073) (w 0x19a268bc39f1471 0xe7451c4d198b6e 0x484064813a9a37 0x48629585fc8193))) (q (q (w 0x1f8268ec58d0bcd 0x12268fc08300ea 0x130c4f94d219486 0x34961b483fe9a47) (w 0x29a2693c41d0bbd 0x4744124d298106 0x34b608e88329a57 0x1762697c0eb1641)) (q (w 0x2b8435e4d318cee 0x22b2699c31515c3 0x2c3ab4d358106 0x8aa69bc9250022) (w 0x44005816b02d2 0x15c6044d39830e 0x34e2604c22f0456 0x11f42344d39802a)))))) (q (q (q (q (q (w 0x4400a89e89a77 0x2a1a69ec8b50016 0x34fe2f485ed07d6 0xe1a6a0c3b51161) (w 0x14cc2b543879846 0x22dc1b488ae9a87 0x351e29985649a8b 0x35260e381c30455)) (q (w 0x11926a5c47d08c9 0x78c6564d4d8956 0x68c1194d4f8466 0x354e1da8bca9aa3) (w 0x164a6aac4f70a4d 0x1eac2f64d579a0a 0x356e14b82c89ab3 0x3576347875f0a5d))) (q (q (w 0x8c26afc3b507f5 0xb226b0c1c70386 0x11541b04d638346 0x359e30c88f49acb) (w 0x14426b4c52b113d 0x3fa6b5c35506ae 0x8c26b6c4a916c6 0xd826b7cd07034e)) (q (w 0x8c26b8c4330872 0x2e926b9c02d0066 0x35d63288653074e 0x12141ab8ba50cad) (w 0xb025d2cd750c62 0x1640f64d778442 0x70c0bd8d490462 0x15bc2ed4d79838e)))) (q (q (q (w 0x16126bec2451af7 0x16161ab834f0f56 0x149a6bfc55b0949 0x2b142cf4d818f56) (w 0x13926c1c1db169e 0x10ec1b04d85876a 0x2440498cce8877 0x361e11882c1058e)) (q (w 0x11a460280090711 0x19dc2db84569b13 0x73c1d3859488af 0x5c413a4d8b8c9a) (w 0x1a2c36386e50332 0xc1418480210162 0x25b44bd82190436 0x5c60ed832d0e0e))) (q (q (w 0x25ec10d80450611 0xcb40b8870712da 0x76c2cf404583b6 0xe9c1ce896a82e3) (w 0x36361e4840e92d7 0x363e216808f081d 0xe2c51c83e31559 0x14ac4c086729b23)) (q (w 0x21ce22388729303 0x16526c9c0371985 0x3141414d95874a 0x1642305c29d0c16) (w 0xb02663c3a5198e 0x285c4ea4d97853a 0x366e4eb86689b33 0x3676252839f16e5))))) (q (q (q (q (w 0xa0a6cfc0590455 0x368616382c1017a 0x8c2671c09119c5 0x10f468f4d9f9b3e) (w 0x121441c4da38856 0x20e632b8d3f0ca2 0x36960e581c50461 0x331e68b8cc70821)) (q (w 0x2522686c3551a19 0x34fa6d3c35507a6 0xe7c32b4da98b1e 0x1b343924dab894a) (w 0x36b604188948d9b 0x221229cc3470a71 0x127c5ef4885868a 0x17362a485cc97bf))) (q (q (w 0x2732629c34318a5 0x19e461f49cd868a 0x2eae28b8baa987f 0x218257fc67715fd) (w 0x109c68e4861802a 0x303e33a8c0e884f 0x322a574c67715d1 0x78c6524c8b8a26)) (q (w 0x358e07e8d629b5f 0x2f125e3c517178d 0x145455f4bc58a3a 0x36c628b89ac957f) (w 0x30e2269c51509a5 0x146c5f84c3986b2 0x2e9e33a8ba697e3 0x35f2626c51b1899)))) (q (q (q (w 0x131c6d54d7d8cf6 0x26ae00689aa9b57 0x1c823cfc5430f3d 0x1c67147218676) (w 0x2b0e33b8ac299c7 0x33fa5dbc67f176d 0x29ac6ba4cff868a 0x36a60bd8da89aeb)) (q (w 0x25d24c2c67b1309 0x60c59b49758cea 0x27661aa89d8966f 0x29fa4eec67513b9) (w 0x19dc1574a7f8cf2 0x137e2a084de855f 0x15ea50fc513143d 0x19e45f6457b8a7e))) (q (q (w 0x2d1e28b8b4697db 0x2eba65fc013197d 0x5840c64baf801a 0x1f0629f87c0831b) (w 0x2e1a51ec51b1479 0x14644f34b878a36 0x212e28e884a93cf 0x2f823eac67d0fa9)) (q (w 0x19f45984be18cee 0x21860c388609663 0x2f722dfc6770b7d 0x19ec6014db3898e) (w 0x325633c8c949807 0x2172685c6791a15 0x144c510485d8a2a 0x27c628c89f09443))))))) (q (q (q (q (q (q (w 0x34ca5c1c6791705 0x144c4394d338cf2 0x19be33f866e8a27 0x212439cadd198d) (w 0x2dfa042c6870d3a 0x9746ac46878346 0x331e1e48d8e8d3b 0x25f26dac52b0aa9)) (q (w 0x157c65b45b98b72 0x9c0ca4db7806e 0x367c10381ec832b 0x345c2054db98456) (w 0x36f61aa8a869b77 0x36fe009801713d1 0x8c26e0c3690aad 0x245314dc38312))) (q (q (w 0x17a26e2cda10506 0x12aa6e3c5470a92 0x183c6834dc98712 0x6940cd8a649b97) (w 0x373e01682c69b9b 0x22c26decdbd0b25 0x6946ba4dd18cb6 0x34f40f081769aeb)) (q (w 0x36fe6df827904fa 0xb1a6e9cda71471 0x1746044d759aea 0x37562d785389813) (w 0x16562b28c230b29 0x375e2b68363148d 0xb9635b86f705c9 0xd6c23e843f0a4d)))) (q (q (q (w 0x307c2bf443f86ae 0x1bde1b185688aff 0xb0260fc5830ca1 0x15bc49e4dd984ee) (w 0x5466f4ddb925e 0x4400a875a9bbb 0x15aa6efc9290016 0x29bc6604387870e)) (q (w 0x37861da84e89983 0x168a6f1c6191209 0x18b430a4de5876a 0x379e30b86148c5b) (w 0x8c46cf802d012d 0x37ae0f1822a9bd3 0x292020c3ab0081 0x13bc57143ab811e))) (q (q (w 0x3e41614ded8816 0x37c622385fa9bdf 0x12926f9c50f078d 0x18644924df589d6) (w 0x186469b4df79252 0x2c00880150eb6 0x12a46c84d379bee 0x540b74df98a4e)) (q (w 0x37ee2a2800b0022 0x5a26fec1a50b29 0x38060088dff802a 0x24e2701c47f0c61) (w 0x18644534e058c32 0x382624383b69c0f 0xe962c883a518ad 0x216e42d83410815))))) (q (q (q (q (w 0x15bc3204c578a4a 0x383622e8b629c17 0xb1a551caa315fd 0xe745844e0f806a) (w 0x2c2625484ad1432 0x373a708c4b71915 0x17242f54dcf805e 0x264426687ab1c27)) (q (w 0x36f66de8d3e9c2b 0xb0270bc0fb0585 0x1842074e19834a 0x1f146074e1b80b2) (w 0x220c32b47c58cea 0x18fa70fc6511c3b 0x19d426f857b0966 0x262c02d87668967))) (q (q (w 0x129405f840b0822 0x366c2fe4e218956 0xbb41788dfa9b37 0x389628d88069c47) (w 0x13ae25284eb0815 0x38941ba83c71c41 0x200c406850306c2 0x17c432f4e218a0a)) (q (w 0x27ee33889fa9c4b 0x3884713c5171011 0x14744024e218a46 0x2662710ce211c53) (w 0x2c0b5499980ee 0x255c10e4e2b802a 0x38b608e882892af 0x26ba717c14f1b62)))) (q (q (q (w 0x1b223bbc1db0eee 0x1b644d746c98b06 0x17f43cb86ae9c63 0x38b60968e2c9c67) (w 0xaca71ac3b50f71 0x36c4034e3781b6 0x6440344e3981d6 0x38ee0ed88a080d3)) (q (w 0x364e003800d1b25 0x1dc71ec51d07fd 0x1ff406e88969c7f 0x268c6d84e419c72) (w 0x4400c49a38436 0x5400587369c87 0x33ea722c9190022 0x1d44d14e478322))) (q (q (w 0x33e435e49a383b6 0x392621785ec99f3 0xe9e1cf83a7127d 0x3362725c6770ce5) (w 0x393610e8219008e 0x35f2727c11d1681 0x19ba4c9c2451326 0x914198466f85c2)) (q (w 0x394e168832e9ca3 0x5ca72ac26f056d 0x395e2a181b5051e 0x1c17a82ed01fd) (w 0x20c0a84e59801e 0x90c03a89629cb7 0x33be2238cee9cbb 0x9d431386e70f41)))))) (q (q (q (q (q (w 0x151c32746e78516 0x250445d4e5f8a96 0x6444954e6195ce 0x398e10e89af1142) (w 0x2d4a732c7b11171 0x24ea5a9c7b10cf2 0x5c2733c67f0cfa 0xb4c5e64e698b6e)) (q (w 0x2c3e0c08b0e979b 0x53a43fc87f09c9 0x22ba735c12d00ea 0xe7c2f68235187e) (w 0x25444d64e6d8df2 0x39b447c8707148a 0x26b6207806d0a0e 0x2c644d6865d0a21))) (q (q (w 0xd841cf839d1b02 0x23f446387ab0df2 0x186431280e8873b 0xc86190832281d3) (w 0x7b2191c65d1489 0x56c4034205840a 0x31043d049ad85c2 0x3682736c28f0c4e)) (q (w 0x1d742974e6f8be2 0x18643128d5c9ce3 0x69c5ca46258cd2 0x86c0108198972b) (w 0x5643f14d5d8432 0x65a73ac2511ce7 0x36942ca4e77804a 0x18e43344e798aca)))) (q (q (q (w 0x1b0c6ae46398bb6 0x11bc5584d5d8d12 0x23453a44db89b6 0x34060e98d009563) (w 0x155253eca7d0cd1 0x1b0c2b78b89032a 0x167a0cac689129e 0x2441174e7b95b2)) (q (w 0x1cee39d87089cfb 0x8c273fc0931959 0xf2c4424e818346 0x2241e5840e9d07) (w 0x3a1e09486809d0b 0x17aa744c3c916dd 0x264426885910862 0x194a745c6510ca6))) (q (q (w 0x1ae43bf4e8d89aa 0x19b458283308eff 0x27241038d3e960b 0x16dc73d8e4a9d1f) (w 0x3a4e21e85ea9d23 0x3a5e2da8e958fc6 0x3a6612d825710a5 0x231c1c583570739)) (q (w 0x8d43d8439d8856 0x33140a283069d37 0x1bac4bd8971028b 0x241413883150cf2) (w 0x3a7618a86791512 0xf264f983c91489 0x3a7e18a867917e9 0x10542168bb70fc5))))) (q (q (q (q (w 0x9440ad87e29d43 0x195c51785b717c2 0x1cd42264be189aa 0x17f430086bb0c3e) (w 0x1e540eb8125025a 0x19e45a78d330df6 0x140c6314ea3862a 0x23f42158ae313b2)) (q (w 0x276c4ca4ea5918e 0x1f8c4138ae904a2 0x149c0ad815709ee 0x135475289031d42) (w 0x201c75189f3148a 0x283416782cd05a2 0x23ec47f852b1d3a 0x22bc18a867910a2))) (q (q (w 0x225c48282710b2e 0x3a7627b8ae293b7 0x378c4fb8a7f095e 0x25ec0a249f7920a) (w 0x2fd454482710dd6 0x241445783150cf2 0xaac5f54145912e 0x29140968e9f0df6)) (q (w 0x19e444b865b11f2 0x23e2375c8af062a 0x1bea544c12d0cba 0x2fd647c8a45025a) (w 0x24044ed854d17c1 0xb444038bf50cba 0x9c40a282cb141a 0x19e444b86eb120a)))) (q (q (q (w 0x349a0a2c8af062a 0x62415b46eb84a2 0x19b42cc84e4912f 0x28365f187aa93b7) (w 0x53c184806d147d 0x2f860368230947f 0x28fa5fac41f13b1 0x1af474fc9970d32)) (q (w 0x1b40c482289d4f 0x3aa607386808453 0x49409480810d01 0x3ab632d8a449d57) (w 0x3abe4a8897b147d 0x1a22758c1370a4d 0x1b41174eb38d86 0xdb630b836c9d6b))) (q (q (w 0x382a75bc58d1ab1 0x1ad45e24e0b8cf6 0x195c2428b368d6b 0x28bc4e48c1f1072) (w 0x23fc46388fd1206 0x3ae61228b82966f 0x1602553c5b5154d 0x16062aa85590726)) (q (w 0x29b475dc3ed06c1 0x196c47c4a6d8bd6 0x50c15b4ebd825a 0x28bc7244ebf843e) (w 0x4947434ec19206 0x62c761c6891d0f 0x344475f831b031e 0x1bd436c8b57060a)))))))))) (q (q (q (q (q (w 0x2eea0c5c6bd0d32 0x16d457185e7095e 0x1ed4607866909ee 0xc1437e897b12ca) (w 0x1b4c48146fd8856 0x3aa2369c5b50b6e 0x76c5704bbb81c2 0x14b430e85fc95c3)) (q (w 0x1a2a754c75d02e6 0x86275fc07f00f6 0x120c5364ec583aa 0x3b1e257852694db) (w 0xc22764c42b0bd9 0x25ec3a38a1113b6 0x2eaa765c7070e12 0x3a7c4808751076a))) (q (q (w 0x214a766c12d0cb2 0x94a767c2ed05e2 0x1ae434586df00e6 0x19b45f685bd02e6) (w 0x17b42e48c2a8d73 0x10d421d46df8bd6 0x2a9c2f744358dbe 0x76c182443b8ca2)) (q (w 0xc140588c4e954f 0x2a2475340b18612 0x367c6b98cce9513 0x30ae0d28cdd0582) (w 0xc0c33486211d45 0x25744d48306989f 0xcc4383895112f6 0x14ac3004ea3825a)))) (q (q (q (w 0x32be6cf8cae9da3 0x155a5c7c1cf171d 0x25ec0584ed38312 0xcc4022870705be) (w 0x9144ac404583b6 0x28fe0968a3e9dab 0x39d64578e751705 0xa6614c829f0581)) (q (w 0x19a41ee81fd0efd 0x19644828de30f8a 0x1ed45d3832f05be 0x17445c189710e0e) (w 0xc5433c885111f6 0x1f8a76bc597115e 0x1c1c59289ad935a 0x2e0c4b8882704a2))) (q (q (w 0x19e476b89031cea 0x28fc47c4e75915e 0x1f045d64a3f8cb6 0x16f423788e702e6) (w 0x19a460e85fb0da6 0x24146f187c50a56 0x2e9c19782df147e 0x278c56287950eca)) (q (w 0x8d438387b50d2e 0x25c44d08b4f0f8e 0x23fc73a89011706 0x19e442888fb118a) (w 0x28fe48388af062a 0xcbc11a82cb1855 0x2eb618a8679187e 0x19e44638a3f081a))))) (q (q (q (w 0xc8c51fc145115e 0x10ac6358c6c9ceb 0x231c47e865b0992 0x154c1c8863e8993) (w 0x30742de87c109b6 0x19a423780b504da 0x25940c98121181e 0x253c3ba8a7b1422)) (q (w 0x14ac38387090e16 0xebc27b86d089b7 0x1b4c596839d15c6 0x27cc46388fd17ea) (w 0x8d41708807148a 0x14ac26d8c3f065e 0x231426489051bc6 0xc5433c885111f6))) (q (q (w 0x23fc51f8907115e 0x652368ce751202 0x30fc29a87b50496 0x14ac26d8669174e) (w 0x291432d89051bc6 0x240436889030b6e 0x23ec46288ff1cea 0xc5433c82a710a2)) (w 0x28fc0a28907115e 0x19590fa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(21,569517707961641409315949715604),(28,778304),(32,1049431082355728518),(34,95792025181538502719688635939114997396823116695830562),(36,11677712430),(52,31435871654542306642878486),(57,100949106390483070995275783),(66,1582191371073917348503010435743750),(69,792729752825897095),(88,6368958896100940936211556945182760),(97,75264635363109006095352008),(100,85837127803408787347546131),(105,534854176828931903333271257224),(116,299616854498445912446888902690),(144,13651113095330943262770),(154,14631010459),(155,1026937277300465858),(162,14362787926),(169,132506990280785),(175,80273610948643),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(184,1630362445917470767),(185,14905419600110310195234),(186,873791246241448070),(187,873793445264703622),(188,873797843311214726),(195,107214464712872),(197,2596396045687462869207213706395682),(198,2089335797133173826439968242941962),(201,13651113095330943262802),(202,1117019165787078702),(203,10847144907794660253702),(204,10847144912192706764806),(206,1040428282691272873),(213,8523413684433464967302),(214,74962293209726508034818248),(215,1035927981128999046),(216,118211594494102),(219,7302553858654636807934968194465862),(230,109413823348873),(239,10994736874783114616842),(244,95669055742090),(245,128654538801323),(246,128654404575370),(247,128654538793098),(251,133604085973038),(256,4722875448457719054384),(258,128654337220746),(276,792729753093464079),(314,11289920813158069854226),(319,100067639189650),(320,133053122248883),(321,133052988022930),(330,124523639335178673135697940),(332,103916131229862),(333,1085495067505434797),(340,930969599633468175430514532391),(343,508963937866752048),(349,9187573047676118950101),(370,2028399433919380983149711151349784),(371,614054529363309102598229131288),(379,1121523315305160857),(400,15089887047995372142626),(401,15772336223),(422,14499591248083033849922),(438,1666466566462398514),(440,247614002861602096447494873094),(441,12027736546106405347334),(444,936862535436583047),(451,8523413693231168536710),(452,1035941177416278150),(453,69521130771167260737863874),(458,1035943925054292115),(462,72846267097939447572414550),(464,109412682498185),(466,8855486620551492485288),(467,1094502817254269129),(468,16926990832651539952484374),(469,62871780364736984255660168),(472,2028466290842674116885172300431366),(475,616567288431679170618536394952),(478,12175256455500821782538),(479,12175328513094859710474),(483,1026940026482163906),(484,129206979223647),(487,981897982156300426),(488,1053955576194228362),(489,1053962173263995018),(492,111838699131638170830815314),(518,21542994014),(529,8412670175645416308881),(531,1121528814205788361),(532,68916594069877852527411339),(538,616566985757421325704538464401),(541,7707932216373539738358353635573820),(543,8855410050012246818960),(549,1121529912375042229),(550,12470404365078758055954),(551,12470512451469814947858),(555,508965588745044048),(562,981902380739747986),(563,1089988771796639890),(564,1089990970819895442),(565,1089990970954113170),(570,175930450911288),(584,972895731106570441),(595,12765570287955625000989),(600,122408203798455938494070850),(601,511804786775567017320404041085301027045410),(607,8412692696941886718105),(612,614091710621474817371336859734),(615,616566985868164851538708725954),(617,103367400792108542938767439),(621,29322804011359887484757637560649094689786908082210),(623,279807395206457740615961870370),(627,1085489020191482032),(629,66801232180508277658476742),(644,8412710713539151020189),(645,2150183021712667094620374800023562),(649,34760011924705551143452694),(662,194620672491619),(663,194621209362531),(664,114363101438023),(667,16242229475),(668,16242262243),(679,113643749955257344492765209),(691,1044962122311188519),(701,299615645683329272013247643682),(702,2271889873848535090615370251567138),(703,2434149150677748454006948261855266),(704,891425031574052344718489354278),(706,1085496168560754889),(712,1080992019110232232),(713,1117020816129196200),(714,9150666051479267508390),(732,153825742750172195952898288667683769876514),(735,1657386792259280973),(737,13429734148749316948012),(741,131957302050988),(742,130307833176236),(743,131957301805228),(746,1121523865061089449),(763,114852675747837181495312435),(767,7505259151439076775040469900345366),(771,16443138194),(773,16443400371),(786,517250467822198011039931822523385060327458),(787,13724918087124272185396),(790,8966135550450710519986),(792,134706416484532),(793,136355885252788),(796,7708226811946639649682388093968432),(798,911162559004888571988586995760),(810,1121523865061097589),(817,136903627743435),(823,36574175471422335386771481),(825,28455207006),(832,14351864145614343323654),(833,8486466158039661658246),(834,14499438098204019736582),(835,8929048386624566739079),(836,14315123789751604543522),(837,14942159955973048975366),(838,15089733908562725388294),(839,15089887040847405711394),(840,1026942225773822146),(841,3449143),(842,279805884750263087619675389990),(843,3514655),(844,3547451),(845,1053968764360220736),(846,72846340947968885301567633),(847,3481873),(849,3514649),(851,3416349),(852,3547421),(853,3023135),(857,1121530462063755417),(858,576512434651742225),(859,14499591230488700059682),(860,704091447643262602780267427683036903954849978661868355669269947105538113643102218),(861,14794739135668052885538),(862,28992077918),(863,3187043),(864,986407080079573139),(865,3186983),(868,75264524642109965081100456),(870,2711851),(871,1445681871819456550),(873,7896138805434892771414),(874,20335034462),(876,3547439),(878,2271877479334687806636249575604240),(879,616566985757421333402327842989),(880,282280554095039643588122443794),(883,36272091640008663909163026),(884,3285357),(885,111225898279992691517825041),(886,1914089222441615402),(887,136905573990457),(890,3547447),(891,127558852329543),(892,132505044336838),(893,576512433376870426),(894,4888573260346407581819849819963434),(897,1711498159119368252),(898,80273610948675),(904,3547457),(905,3318099),(906,2028448957264014187361744988487686),(907,14942313105852063088706),(908,247616118703174372530829410332),(909,80273610948709),(910,15052993570294320398402),(912,262473514573395310948597170186),(913,12212194965348715659298),(915,3023183),(918,3481935),(919,3514703),(921,3187027),(923,1035908187906162790),(925,1445725856915619900),(927,3449175),(929,3514711),(931,3383643),(932,2842911),(935,3514715),(937,1044962122311065775),(939,1089951383434608754),(940,1080944184179867760),(941,1116972981198831736),(944,8486326530506415587462),(946,3449191),(947,684627416971264024),(952,8194979881215310306588647251050566),(954,3383659),(955,3984978645766543630350),(957,125908712800351),(959,2271899778577775211286597128749090),(960,1053922586415644778),(961,2271899778577775247328590166507564),(962,125903880405126),(966,3023169),(967,15705358563),(969,2028404385074964498368057458114566),(970,3416435),(971,3449203),(975,297140974714950986839901093940),(977,136355079839911),(979,38690090862210908685041720),(980,14057252220474607173720),(981,1085492868750647490),(984,175926222979120),(985,157236001693722),(987,828762948696940713),(988,50583642390550),(992,2454431560583041301546289728946210),(993,104883207119031707462279228),(994,544998783139414076),(995,28186771550),(996,995408229000396939),(997,9039931538342447481026),(998,64685206127272410331078795),(1002,72846488431799447537066040),(1003,940939013525417476617075908637),(1020,1121529363693240532),(1037,3468240117676453863438),(1052,5050916750045616617199726799225004),(1053,1044962122311327951),(1055,819735405792378934),(1057,544999332492353561),(1059,9187573052624927908041),(1060,114363102478407),(1061,38688983926947801589170246),(1063,927821796849270862),(1065,963869287847886934),(1067,981864992377716826),(1069,8486479672687237652682),(1070,4722848418613416312911),(1072,1026919683100868776),(1074,596757225045801650684908077250),(1076,1288079527045734425),(1078,13208386729564038815814),(1080,72846451646456523369586882),(1081,576949579437753854169768378502),(1084,1121528813870399686),(1085,9187505488733436240066),(1087,28413151371721600210911258),(1088,1085496168560664777),(1089,134706416525492),(1090,116009685147786),(1091,972895730904776839),(1092,118210788794518),(1099,1396207697397170198),(1127,614091105900292577526392905928),(1128,614091105900292577526392914120),(1130,9150404751430072582169),(1183,1094495120471548102),(1184,95667176218673),(1185,196819561537603),(1186,196819561537571),(1187,1026942225639678146),(1188,113813011112078),(1189,118761684885527),(1190,1360113478899417105),(1191,3383655),(1192,3383583),(1193,2629919),(1194,176477924704278),(1195,1616818657659502606),(1196,576512433712496688),(1197,1292603466162077744),(1198,19193880598),(1199,783720353071489158),(1200,932357836364963985),(1201,38689094508318756312367118),(1202,3449209),(1203,3088705),(1204,3088753),(1205,1094503917571219657),(1206,3383599),(1207,13872496542763753201752),(1208,27717009502),(1209,3088695),(1210,544998783139381304),(1211,316949223900487379383126261798),(1212,36574286196931022469922886),(1213,3383611),(1214,2028448957264014187371642338213922),(1215,3481959),(1216,38689869460746878073749542),(1217,1697913690944749606),(1218,4464634545523806421080),(1219,100615380738099),(1220,74962256293719262832951494),(1221,972895730972352647),(1222,1026940026280878283),(1223,68916778559838786648817806),(1224,1121521666105114818),(1225,316949224232551298954036707375),(1226,1441222253865205789),(1227,3547423),(1228,576512435457482769),(1229,11142297321521979711530),(1230,828762948495392903),(1231,11806492730053185962031),(1232,28723642462),(1233,481935191129317393),(1234,1080949679992610877),(1235,96722109052218387995303992),(1236,101167351095319),(1237,8412683683694915035271),(1238,7895751446385962459152),(1239,1360145914559586318),(1240,113812742217870),(1241,29058883606),(1242,936862535705477259),(1243,101716839293074),(1244,136355885252793),(1245,208915330334773),(1246,132506722082992),(1247,316946806196426614562297086022),(1248,36574175489444981240283174),(1249,36574175489444981777039408),(1250,616567893005251421379734683830),(1251,2629947),(1252,1121528814205984944),(1253,132506990739663),(1254,1026942225236975816),(1255,1121523864993988761),(1256,9187564043225575915673),(1257,38689094508320955335622670),(1258,963850593868234838),(1259,3121523),(1260,69521315265630145689002178),(1261,63145347830451359732031829871780257818),(1262,4464630029827000631325),(1263,1085485721589465289),(1264,995415928132460742),(1265,3416379),(1266,2580767),(1267,2170475350252355925755882562535503),(1268,80273610948672),(1269,8412710713539755106498),(1270,1040449725382910154),(1271,3481903),(1272,284757342233196325944452268046),(1273,14362984543),(1274,977398780709625990),(1275,4908939875867808642299751064633400),(1276,2629943),(1277,28714386544808844065030166),(1278,2810167),(1279,2810143),(1280,3468384250458057949206),(1281,3088727),(1282,1292563883072307222),(1283,4722789847626051534862),(1284,1950085030084919310),(1285,1288079527045947421),(1286,75264598474125008059375810),(1287,1040432131183337622),(1288,3416445),(1289,11548112178695171801122),(1290,14315123807345938333762),(1291,7932924192900087103622),(1292,14430003350),(1293,3383631),(1294,3416411),(1295,27506309415048039130251290),(1296,34760011924706101771681818),(1297,170975803129870),(1298,2031745),(1299,238046012424206),(1300,188567989174286),(1301,2744607),(1302,360331405596770321),(1303,9187528005075795230806),(1304,65289927187888124550340744),(1305,918844286824349742),(1306,117659421892654),(1307,7674777888649368436870),(1308,1035945575462789254),(1309,15369683039),(1310,396364600662237198),(1311,1117010367076876374),(1312,75264524655623515829674192),(1313,113261375381550),(1314,14631485535),(1315,1044962120432017583),(1316,14362894431),(1317,1040432130981970062),(1318,70730683825120790760251596),(1319,51681408974877),(1320,1089956879381569597),(1321,129198455414848),(1322,38689574254288856049901597),(1323,15503745190),(1324,1085481321395232934),(1325,136354072559711),(1326,13208413754460270542886),(1327,136353267253343),(1328,972895731307430035),(1329,1035923583082487942),(1330,74962293209726508034556072),(1331,126454307012635),(1332,70375052591118),(1333,16711983288),(1334,72846193342493847952310448),(1335,3481969),(1336,131957301846188),(1337,36574249303445074409619530),(1338,1040445877024571527),(1339,1414189110020775962),(1340,11806492703664302841873),(1341,3383667),(1342,4722888959804410658872),(1343,522468138672422968),(1344,1094495120471548054),(1345,13688060625574446301264),(1346,15200693644016407478328),(1347,130307833036972),(1348,581896502489520226119040286780),(1349,176475643199514),(1350,4722659249834531635226),(1351,1400645325454360590),(1352,4722659249834128965658),(1353,2028404384168011861222355525255174),(1354,5030634339535196795101158823264459),(1355,299616552599090951114170499154),(1356,132506990542897),(1357,1360145914492403726),(1358,38688024574640084908064782),(1359,3505174133821935853582),(1360,34760565381061610834354202),(1361,1715933587616432176),(1362,936862532081139847),(1363,1414189110893363247),(1364,1666398390298755122),(1365,4685796227187843842207020426387478),(1366,8634058125577939419334),(1367,128654740119690),(1368,1040445877024596103),(1369,1116976274834137143),(1370,176475643133978),(1371,1116988373153439787),(1372,8892357580805304344770),(1373,1058466322915647686),(1374,1414193508939915290),(1375,1558304301049831453),(1376,13208332681418425950255),(1377,4169446096399176540186),(1378,3416427),(1379,1058466322848465038),(1380,11806492734451232464944),(1381,113643491664804369251631160),(1382,96218408665131),(1383,136352528539703),(1384,1666395090623021111),(1385,28714386562823242708623382),(1386,4464359791306752598030),(1387,136905573990569),(1388,3481963),(1389,3984978658961488429082),(1390,96218677321870),(1391,1103514963975757970),(1392,4722848419710847303727),(1393,132505916866767),(1394,1080959577744744497),(1395,1080943079768596527),(1396,1711429987989159996),(1397,15771320384),(1398,1116927895785627673),(1399,8412683686994054316182),(1400,10469507133),(1401,968389382498336903),(1402,819750799357165583),(1403,157236001456153),(1404,118211393167510),(1405,8412683685344585539734),(1406,13688060629973029552184),(1407,1657386792460615728),(1408,1040449725315760270),(1409,73148498413213370851410063),(1410,940931152814725641882726572092),(1411,114363102093451),(1412,8412710711340798935190),(1413,423374102456385550),(1414,8412710713540291920066),(1415,136351858401432),(1416,120411020501200),(1417,1080963428250878096),(1418,9187568547375831777492),(1419,4722789871818260496410),(1420,1085496168627699916),(1421,157783945461786),(1422,391846155748876313),(1423,136903627784342),(1424,3468240117676453838862),(1425,1441222253865271325),(1426,175926222979101),(1427,1080982672120594589),(1428,1630365194696540234),(1429,1121528813870252208),(1430,1026940025743884441),(1431,132505110650929),(1432,931027632500442595834974445593),(1433,1094492920239800467),(1434,8892384613399460028624),(1435,75263528306233309789995094),(1436,129206845071506),(1437,157236471242774),(1438,1040449725517127830),(1439,7674777888649368625296),(1440,1288081174165667865),(1441,262466865186225991416331452422),(1442,1544765462205054998),(1443,4243161012903637884942),(1444,3468384250458058186778),(1445,1085494518957400233),(1446,118211594469399),(1447,27918336094),(1448,576524531226361948),(1449,3984911086825136128048),(1450,9187577559523492823249),(1451,576512432705716250),(1452,2596448045819939095722619451408464),(1453,4722789852024635015190),(1454,1121530462130856089),(1455,119858445148206),(1456,783710457399689350),(1457,118761685926023),(1458,114363102478471),(1459,13872784779737511657576),(1460,1558297154291458130),(1461,16617114724944771795730637837180223498),(1462,932356183674699911),(1463,132505044336775),(1464,136904768421977),(1465,69521204589670402503540930),(1466,118211594469465),(1467,75264635363109006095343816),(1468,136903963369680),(1469,8486331036855090659496),(1470,576512435457245226),(1471,1089971726278901906),(1472,15906570445),(1473,6308765744),(1474,1121515068766748853),(1475,123623216985055448723996682),(1476,13208413754460270772294),(1477,824256049930616982),(1478,950360688727310483),(1479,1040455771153162409),(1480,1121523315976364201),(1481,70126220951341723301773506),(1482,1040455772629491847),(1483,576512433376804890),(1484,1121530463808970968),(1485,936862535235461255),(1486,69521130771167260603596875),(1487,172629432877098),(1488,71032878368518053767520450),(1489,581901340111435754874072531138),(1490,616567288431679170616388649127),(1491,175929981149237),(1492,544998782736539704),(1493,190221686366282),(1494,11806956645352945868865),(1495,8412683685340961161351),(1496,4237577170420579582050390828394424811882250274),(1497,75264118741673954950840514),(1498,1396163716999209010),(1499,508965587134193681),(1500,8929264583050610270409),(1501,14351864157160289263626),(1502,1040450275608510671),(1503,1121528814205984976),(1504,1612380482799722594),(1505,8523422700980246069390),(1506,157235464585233),(1507,190221619183645),(1508,936862535503962251),(1509,4722852923312555245597),(1510,4722911470105966075952),(1511,1842008533760172038),(1512,9187573055923462799573),(1513,9039931532844889342146),(1514,136905574121529),(1515,8966158070098450620623),(1516,9187564044322335940742),(1517,1040449725516931207),(1518,8929206035155875651785),(1519,119861331779735),(1520,96768768655375),(1521,1121529914053157077),(1522,70375053156374),(1523,2312407645893552182416986062536710),(1524,127006881423399),(1525,70375052623894),(1526,1711543786435780661),(1527,17780452892580513814275791073520713762),(1528,1540294300318351379),(1529,1508769654561849426),(1530,8486488679886425268418),(1531,132505111232621),(1532,127558852821031),(1533,113643749955257345633607705),(1534,69521130771167260804972683),(1535,4746653365566915466453483746058440),(1536,8523364151436311453843),(1537,14020070494803673833564),(1538,8929206035155875692742),(1539,118761685827607),(1540,7158129430351393734795),(1541,1666466560019808338),(1542,1085494518957662409),(1543,1711434386572542012),(1544,38689795660247138023440432),(1545,117269494144196338226946082),(1546,1121523315976626377),(1547,1067481768373346442),(1548,4722659249833994698778),(1549,916177787583101432530488442964),(1550,1630361895557636173),(1551,1121530463808970936),(1552,4722888963654916227154),(1553,127008761258150),(1554,1040450275608019079),(1555,68916704772860842610278535),(1556,1855553419583356976),(1557,8523269561548874842287),(1558,9187505488733838868674),(1559,1121523315976560841),(1560,1040450275608289415),(1561,70126220951343373106135234),(1562,9187568547375831818456),(1563,75264561580636860640370904),(1564,1121529364297220297),(1565,124830778326637851139915814),(1566,9187568538578664751284),(1567,21475369008),(1568,123616834470152191827386402),(1569,4219246331805963177450369021198472),(1570,1121523315305275561),(1571,9187568545176003158217),(1572,1825610005947136739023415943446534),(1573,117109666349102),(1574,157236001693710),(1575,2329489013593202586972390636214168207647918143503834824731),(1576,819750800968704143),(1577,1026942225639629000),(1578,62480003920856322745138433435445420054),(1579,1035947225669820618),(1580,1058460275534053515),(1581,1094493471136735379),(1582,1085496168627699915),(1583,8006855317922267128010),(1584,1058460275534569670),(1585,616566985978854322080776290498),(1586,1085495067505270953),(1587,157236270391351),(1588,8634058129426297249993),(1589,133606837706953),(1591,1085496167017054313),(1592,7261699395936474623288240319029346),(1593,66499000698578623949652111),(1594,544759813907237043329574289551),(1595,38689869271572051673931798),(1596,4722884432564679270422),(1597,1630361895557480459),(1598,1040455772629557383),(1599,1044962121035997319),(1600,1089990971155439762),(1601,1040450275608486035),(1602,74962256293719262833090758),(1603,100067437764751),(1604,1121530463137489065),(1605,12618090910408166268950),(1606,282280555164959807612756787240),(1607,111225898316026437949849648),(1608,8966090515553747280019),(1609,544998782736539673),(1610,35737349472282),(1611,1026942224498704541),(1612,8412688189493700214941),(1613,1441222253865246745),(1614,122105197422654854925770786),(1615,819754099772031030),(1616,1085463728873414798),(1617,1058457524674879630),(1618,1085463729074946190),(1619,932356186829086859),(1620,981904030141407378),(1621,8486322025257252274310),(1622,1053938531213361290),(1623,1053939081573400742),(1624,75264524660127665212825794),(1625,1044962122311000233),(1626,70730204160228680669446282),(1627,1049465169229701254),(1628,614091105752709613889171071176),(1629,157236269916174),(1630,96218677100583),(1631,68916852369334729495330955),(1632,15680799886141133815856),(1633,7969961822627082592394),(1634,1396179110161997846),(1635,1058466322848276625),(1636,8620303888645783627377463232553007),(1637,3948031109475726401550),(1638,73148055835488931839885447),(1639,873796744135131270),(1640,70730646769481062965952646),(1641,14020102020550418202669),(1642,8486470663288824971398),(1643,69521315270132641979064454),(1644,16616688737389691836617105506075492358),(1645,579422437386256546727319519370),(1646,1040432681274695830),(1647,7158124910807975280774),(1648,1085495065357689003),(1649,7933036814229268979851),(1650,38688024552122086167093270),(1651,968391031765778567),(1652,1040455773166624934),(1653,69823804979453883109982342),(1654,73148498413213370851410054),(1655,13651113095329869389879),(1656,41377130306210330752672156457958498503),(1657,15369437304),(1658,1062978720112394410),(1659,1878064824006098994),(1660,4722789847626051567654),(1661,1396179110161997862),(1662,125908511481958),(1663,8412692696942356586638),(1664,1630414677014831202),(1665,1044962121573064870),(1666,128107534688406),(1667,127008760782983),(1668,1878064273109434418),(1669,175926222905361),(1670,1085496166949920910),(1671,1121528813870399654),(1672,172627016982570),(1673,1022436975872401546),(1674,1053963823470960778),(1675,1049465171377447046),(1676,14020102020550821240892),(1677,1035947225669755014),(1678,1121528814205796553),(1679,113259361722383),(1680,13825851438),(1681,136903761969247),(1682,100949106390486919353589774),(1683,111225898279992691517685777),(1684,576512434651914262),(1685,113260167282715),(1686,131951865233435),(1687,3468379729814993911822),(1688,1657386792527921232),(1689,51681408991274),(1690,113253993013263),(1691,9150675030637351862389),(1692,8412526042313250930856),(1693,1089992620489990290),(1694,98967590600768),(1695,1085496168627437740),(1696,981843547941068864),(1697,1094503917571063974),(1698,1035945567341568064),(1699,1094503917638443174),(1700,101716571013289),(1701,995415378779332754),(1702,65894427117316265315844242),(1703,788225053686874250),(1704,824254950485901447),(1705,38689611206324898136449053),(1706,14497218653),(1707,9150634525731381903510),(1708,8892375604000108069040),(1709,833266548525547670),(1710,411078048925814595148352666896638757109794),(1711,100949253964441708053258310),(1712,101716571005070),(1713,968374537145409671),(1714,68916704768357243050016915),(1715,1089984367642452046),(1716,8486321992267675230262),(1717,121510666248348),(1718,7969961829223346929810),(1719,1040455770549117063),(1720,1026937277300359313),(1721,96768768532615),(1722,75264635363083714307678358),(1723,6789226075725338370219),(1724,128655277023401),(1725,111225898316026438285582384),(1726,111225640025577860217970735),(1727,8597223194671640666322),(1728,8892357585203820658882),(1729,4722852930459850752047),(1730,104576031423286146071388186),(1731,62569069330520607659778214),(1732,4908912642396202648349303235002568),(1733,131957033476281),(1734,1058466322915647630),(1735,113813010899089),(1736,38884584378153020884084269259488247942),(1737,118761685573767),(1738,1117024664621293736),(1739,1103483076057931942),(1740,6752183951195412414550),(1741,38689906390266571559239730),(1742,70428415467721786926940354),(1743,96768768655499),(1744,1089972277175812262),(1745,132505177284623),(1746,128104850071694),(1747,8634058125027780444298),(1748,1121528814071316649),(1749,1121514518809747640),(1750,927841582420713487),(1751,1085496714558021774),(1752,19193880590),(1753,9187568539678377894089),(1754,13208386729564038815782),(1755,128106460790951),(1756,1067481766359851174),(1757,70428415458710739180142726),(1758,614091106010991057464523587752),(1759,601694174053664785228046057536),(1760,13208337187767973437478),(1761,96768768458791),(1762,599232499037977971053705937064),(1763,16175112368),(1764,69521204589668203077222534),(1765,1094501715057696903),(1766,614091105974070521880817033383),(1767,101167351849095),(1768,16308191296),(1769,4746653365566915461945481910894726),(1770,16242204843),(1771,1040432130981437511),(1772,828762948898177171),(1773,9150675058121249792105),(1774,4624869764775942602002249773301894),(1775,1116991675178483832),(1776,104576031423285595711594522),(1777,1089988765688963158),(1778,13355924648408021327914),(1779,1094498968359288949),(1780,7600851288121161212048),(1781,1058442681200779430),(1782,8892317050607614156998),(1783,968375087236792473),(1784,13651113095330339184727),(1785,8412710712440646025373),(1786,8154447287659701821638),(1787,136355684065397),(1788,318542515164977365302380361366157202210950),(1789,124806650757288),(1790,74962256293718160435437736),(1791,564559297457987292910505246854),(1792,68915929865476964466614406),(1793,134706416476340),(1794,1090003059340124272),(1795,1116992770998689846),(1796,5050926655077383331691285249196232),(1797,13872496542763753201720),(1798,1094495120471548039),(1799,896317493198766215),(1800,103367622207080622914215958),(1801,1085481873164337325),(1802,75264524628594219201986733),(1803,968375087236792467),(1804,1040432681274720431),(1805,114363102224523),(1806,9187582063672540201140),(1807,1121529363692978356),(1808,121506236194840),(1809,1121521114201645228),(1810,15705260147),(1811,119856968753176),(1812,113259898986520),(1813,68915929865476964667949194),(1814,14631010331),(1815,1288149350665142286),(1816,1950117465745121294),(1817,1292596872448065586),(1818,481935743771074582),(1819,1396146674501828633),(1820,117657945169943),(1821,1053942371987087403),(1822,1504246261309030414),(1823,1504246261309030417),(1824,117659959230487),(1825,564555065922452710034360025104),(1826,1035926881885814886),(1827,11437499296285676986415),(1828,1085495067438088337),(1829,28455084126),(1830,3367548648892260790728930442054176270729756678),(1831,1288081174165692441),(1832,11806492730053185994799),(1833,11806492703664571342873),(1834,1396146123604934675),(1835,14905496164052754554914),(1836,1121498024188764299),(1837,1288081175776452630),(1838,38689094508318756245258257),(1839,16711983320),(1840,1080959577744613423),(1841,91282533493058971835424782),(1842,1441280530733006896),(1843,136355549028417),(1844,1630365194696540207),(1845,1288081176581758993),(1846,19940793260981850140194676532354359330),(1847,828762948831068275),(1848,222109000056931),(1849,117658280968208),(1851,10847144907794660253719),(1852,74962256293718159898493070),(1853,1914089222441812010),(1854,932341891634380939),(1855,8634008567837344481415),(1856,824255500577259655),(1857,8080624277619236724887),(1858,986402681496150155),(1859,1751936541212762118),(1860,1085496717511090311),(1861,5050924177383547087601424062087336),(1862,136905573728409),(1863,75264524655624065786445995),(1864,508965588342390826),(1865,132506990280849),(1866,8892393610699619352592),(1867,8892294510612599980048),(1868,8892294512816187367510),(1869,175933739245624),(1870,132505648357469),(1871,15975673097580465061914),(1872,64685243020712723893370945),(1873,55617339787114704177430576),(1874,5050916749138848424992160075079766),(1875,6494042114255604908058),(1876,549957784193497929607120731413282958934050),(1877,14351922710002759065615),(1878,16309207135),(1879,15237803334632082997274),(1880,8412706208291061620930),(1881,10884029392041627942946),(1882,96768768688143),(1883,75264524628591470892826800),(1884,62128715735087),(1885,8744783633163631526082),(1886,133605024776219),(1887,14942159963120948363279),(1888,616558824733213519332892262486),(1889,247607957051759260403119644678),(1890,1360113478899441702),(1891,14765654105),(1892,132506722099376),(1893,794796194795468425341287497754),(1894,40379641243429788898388128015340658748),(1895,9187442420744721891414),(1896,13651108587333000773682),(1897,1612380482799722566),(1898,4722875441308947152943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400873,get4 s2400873 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400873 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fc2578ae313e5 0x13dc2db856d1206 0x14e460786690ea6 0x291432d89051bc6) (w 0x28444b283231202 0x6545d687090e16 0x514463887d147e 0x241c45783150cf2)) (q (w 0x84c0748554832b 0x19a430c80b103b6 0x17ac2f685b50ada 0xcbc48187e3087a) (w 0x90c11e82370eca 0x1ed434c8235048a 0x1af45c187c70e0e 0x214447d88ff12e2))) (q (q (w 0xc5433c8145054e 0x3a52074c907115e 0x16f402282350486 0x214447d88c50b6a) (w 0xc5433c8145054e 0x18940b84045915e 0x8f411b8ad90f6a 0xc2464a86ff12f6)) (q (w 0x3af40ed83150cf2 0x3b544818045808a 0x23ec2f886591202 0x22bc18a867910a2) (w 0x654074854d120e 0x342c4d6832e81d3 0x90c74b86688a6b 0x25c45c187b5046a)))) (q (q (q (w 0x3a46f18eb91206 0x241c45783150cf2 0x1e346be40e9832a 0x240c12285b7187e) (w 0x241c45788ff0992 0x196448080e9032a 0x214447d80448993 0x3252022c5f1115e)) (q (w 0x11448182451d7a 0x24040ed84c90a9a 0x65448388af0cb2 0x132619180e8808b) (w 0x23ec46284db0a69 0x136e18a867910a2 0x1b40448a9f0fc5 0x3c44ea83cb081e))) (q (q (w 0xb0416188070352 0x1bf416582e104d2 0xc5433c842b13ee 0x27cc0a28905115e) (w 0x136c47f81db0cbe 0x24146f184c91202 0x241c0ca80e9008a 0x1cec61f40e9915e)) (q (w 0x3a448182450b6e 0x1146f184c91202 0xc5433c8907032a 0x169c1ce4045915e) (w 0x231c2158ba10bd6 0xc5433c8a8881d3 0xc8c4578b83046a 0xe760418db0832b))))) (q (q (q (q (w 0x23e4074899711ce 0x2e0c32e82350d7a 0x65443e88af0cf2 0x1e401d809a81d3) (w 0x239c33487e30f06 0x1a7c20a843d046a 0x2efc2f48ae31422 0x13e427d87090e1a)) (q (w 0x201c0f885c709ee 0xbcc7678a7f065e 0x193c32b86170596 0x19742c188f91962) (w 0x23ec46285d101d2 0xc5433c88c711fa 0x165c0a28045115e 0x39ca01dc19510fa))) (q (q (w 0x1f5c413809b9cd6 0x25ec33c865d11f2 0x24143848a110e8e 0x30fc38389510cb2) (w 0x21f401d8903048a 0xee19188af032a 0x19a474c85b71205 0x2b475186e705da)) (q (w 0x13e44ae8307046a 0x25444bd8eaf1422 0xa9c38387091d96 0x51431a83150cf2) (w 0xf941c540e9825a 0x194c4c884d110f6 0x19a40cd86171d16 0x231c47e86d31b0e)))) (q (q (q (w 0x7c61438c8c832b 0xc8e184830703ae 0x1f404080af17cd 0x1c0434b8db112ba) (w 0x3b3427484f90646 0x1d440ca88e7076a 0x6e47578e9f0f6a 0xcbc5d682350596)) (q (w 0x231409680e9187e 0xa9c463885111f6 0x11445783150cf2 0x17c40a2803b1202) (w 0x3a647c803b0cbe 0x209c2f584fd0e05 0x240c3f1809b087a 0x91412186970f6a))) (q (q (w 0x3254380897b046a 0xc5433c812d0612 0x23e4074887d03b6 0x26e01d8901115e) (w 0x22bc074c6790819 0x36e42b68bc08647 0xffa21dc5eb0876 0x307438c807706ce)) (q (w 0x10f435c846d0fc6 0x174421d84150f56 0x214447e88fb118a 0x6e41658235008a) (w 0x1cbc61f8315065e 0x1d945a78ac51342 0x21f45d688ff0f8e 0xec48088c7028a)))))) (q (q (q (q (q (w 0x3a421b3c8af0cf2 0xd9c48185b7189e 0x25c43da819511ce 0xb2c0dc88ff0a56) (w 0x30fc1978bad046a 0x494094811d0646 0x19e4463885111f6 0x240402288af062a)) (q (w 0x196c48284d90076 0x6560a2809b10fa 0x1c1c61f82351d4d 0xc5433c819512e2) (w 0x360a0cac87d115e 0x2cdc2f5852b0b6a 0x1f8c1658903087a 0x342c1978235048a))) (q (q (w 0x19e448280e9187e 0x240402288af062a 0x26c0ca865b0076 0x2ba47508d548137) (w 0x2fd44c88ea51206 0x240418a88c711fa 0x149c6c58c2a81d3 0x3a842ed84f7046a)) (q (w 0x28bc2c185b715d2 0x3a42a687530ada 0x1c243868a1114de 0x22bc18a8679118e) (w 0x51432d85391202 0x1ed40c48c3a832b 0x3a46c3852b1322 0x8d416588ff17ea)))) (q (q (q (w 0x65461f832f175a 0x27cc522865b120a 0xc5433c88c711fa 0x26c01d8901115e) (w 0x1b7a0cac145008a 0x1f8a191ce151622 0x2a7c11a82451d82 0x3a40a3854d135e)) (q (w 0x25b44bd8a110612 0x291418a87070e12 0x3a64f9890103b6 0xc8c2a68bf5150d) (w 0x240c21e8ec10bd6 0x342c11a82450fc6 0x23f44f980e9187e 0x65443e8a45118e))) (q (q (w 0x22bc022803b0136 0x11675f8c9c8077 0x17a204dc19b1b41 0x186441a40e99072) (w 0x656169881c828f 0xc8e19c833d0935 0x62410b82310091 0x1eca10bc23500da)) (q (w 0x5021b3c0eb140a 0x1d44e943ff80a6 0x13261b48ac08877 0x272226dc2cd0d11) (w 0x8ca107c20f0412 0x1a4c44b45358126 0x10ee121843a8c4b 0x2f1a312c6250d5d))))) (q (q (q (q (w 0x1dc534469f888e 0x2acc46a87fc8d73 0x2acc57687fe8da3 0x1b9e0c486f68da7) (w 0x8c237ec0dd1cb5 0x38aa37fc2590336 0x2d0a381c1870022 0x644503473b87ae)) (q (w 0xdce38f83728f07 0x1c7e12180791539 0x1e363f982d30fb1 0x16ae03085ab182d) (w 0x1f6a403c1690581 0x502413c8ad00f2 0x47c488483989ee 0x265c65d48519066))) (q (q (w 0x6444ab855690fb 0x23560d08da0912f 0x2e5c34b82151b61 0x4b418a89a11706) (w 0x241e2c1865691fb 0x23e647c80eb1131 0x158a38ac1270e29 0x267a4abc3470682)) (q (w 0x5472149ad881a 0x2409c49d38016 0x90c4d149f7800e 0x4c4097884e9347) (w 0x201e0b68806940f 0x3ba517cab7126d 0x9e46f740ef8d42 0xe5c3cf46a185d6)))) (q (q (q (w 0x19f41228bcc8f3f 0x304c3618198947f 0x2a2654782b68d87 0x3b5247ec67911f9) (w 0x9c437d4a8f8cfe 0x1e3c0d4816e953b 0xbd43158652953f 0x2b061b48558956f)) (q (w 0x2bb600980170e6d 0x1a2a588c2f50015 0x16dc4794b37808e 0x65441b4b4391e2) (w 0x225416988f6832b 0x327c1698dde975b 0x247c46d897c9783 0x284c174497d90ce))) (q (q (w 0x9a40ed8b7c85d3 0x2df60ed8b9e9427 0xeee09583bb09d1 0x36d25cfc2030e05) (w 0x21f43a84be78322 0x20dc08e8a7690fb 0x30ee0ed8932982f 0x37ba43ec87d157d)) (q (w 0x38ba069c0f901a6 0x31b64d08c4f8d2e 0x24b2646c11d0fa1 0x1fa44e94d5586d2) (w 0x20146958af693a7 0x377e06e8b3a9b07 0x378e6948d2b17d5 0x322c70ac9ff12b9))))))) (q (q (q (q (q (q (w 0x32fc0b78c849c57 0x2cf41bf8bbd01f6 0x128c2b54cbf97b6 0xf942f54e43857a) (w 0x12aa735ca4d13da 0x4640a04e73990a 0x19603280a49ceb 0x53403a812d0fc9)) (q (w 0x3f40b74e8b82a2 0x305c49b4e9581f6 0x3a5e09884f4982f 0x39ca74cc9751271) (w 0x20ba739c37f19fa 0x27b274fc14712de 0x36545de8bb91d06 0x33f441d8c851312))) (q (q (w 0x3a0e2ca854d06fe 0x33b2739c54d1ce5 0x12ac1ca8b7f006e 0x23560be88d49d43) (w 0x24ea752c5470ac5 0x11fc6024e999d32 0x12aa753c37f177a 0x2c3b04eaf86fe)) (q (w 0x2c6ff4ebd90c2 0x2a126ffc011030e 0x4b44744a8592e2 0x3b2e2b78a849d83) (w 0x2c044c7c343131d 0x2f3c38e4ecd86fe 0x2cfe59f8ce89d9f 0x27d265fc45d197d)))) (q (q (q (w 0x20224fac0350942 0x263c2094ed58cb6 0x29ac5d28da0931f 0x3b5e32e8808974b) (w 0x2dea76cc03714c5 0x38140904dc59b8a 0x346276dc9391266 0x24b4497892b0c32)) (q (w 0x2cec4ae88289a33 0x6840e585649dbb 0x3b7e57489108343 0x1cdc3ad8ecb0eb1) (w 0x1060e880409dc3 0x395a0e8c2111cc1 0xd642c24e5782c2 0x349628c8d248b0b))) (q (q (w 0x1baa6afc5151abd 0x145c1dd46eb8cfe 0x27661a889d88777 0x2e82438c35d10e1) (w 0x19fc4cf4ba186a2 0x35ee33d8d7a933f 0x29925fac35117e9 0xd646234a659b8e)) (q (w 0x15fe29f857e988f 0x34ba21fc47b087d 0x15043bf4d2f8a36 0x39861ab8eb68eff) (w 0x2d2228cc5190df9 0x19fc4c946fd8a36 0x1e4e0b287929327 0x10d236fc1830dbd))))) (q (q (q (q (w 0x147469444358306 0x1ad628e86b49693 0x31c2074cdc701d1 0x19fc5d84c719b1a) (w 0x21c61a888709763 0x311a694c5151b09 0xc545a943a38746 0x311e1a78e6096a7)) (q (w 0x80233ec67d1799 0x371c53642018cee 0x10d612f843494db 0x284a28ac5151331) (w 0x3b6c49649998a2e 0x81c3814a139276 0x1fcc25b87ce979b 0x30ec12387ec9b0b))) (q (q (w 0x10746924e6183b6 0x3b6e19188c49d6f 0x25a66bd896912dd 0x2bda54bc52b152d) (w 0xc7468c4ee3823a 0x69452b8c2a9a33 0x36f66de8a649dcb 0x3b9e0d2860f0581)) (q (w 0x23fc4078ddf105d 0x377e311871c91ff 0x36f4774c1c5195d 0x372c1644eeb9a7e) (w 0x372e0d282311ae6 0xdc62aa802706e1 0x366e30c852b1b35 0x20ba603c363180d)))) (q (q (q (w 0x13fc3334d199a32 0x88c20744ff8c46 0x4244ae4eed99ea 0x51c3fa88290c82) (w 0x5f404d41479d3e 0x39cc0e28e828137 0xc1a739c83b19d2 0x3a7e18e8e83823a)) (q (w 0x2cfa777cd930591 0xd8259fc37f0856 0x197428185050b0a 0x1b1400181989de3) (w 0xe0b286b70dc2 0xc29e854102e1 0x87c0fd82890366 0x76c4d78b7d0612))) (q (q (w 0x170c37486e28007 0x7541ef829304ea 0x4ec064866d0cd6 0x3a7c27e8309027a) (w 0x3264188811063a 0x278c56289ef0005 0xe09686ad0d62 0x104a09ec4611801)) (q (w 0xd040098343012a 0x1edc5bd4293801a 0x170e0c48db487bf 0x1ade2078061045d) (w 0x385a362c19b1b3d 0x3ec36046e184fa 0x103c1068a708d83 0xf34048822f19ea)))))) (q (q (q (q (q (w 0x33c08b46e383ce 0xb240628b7e819f 0x1ba632c88b8822f 0x2052367c6cf0661) (w 0x2f9447447b785c2 0x2dee0448c5894e3 0x22e44588de11159 0x5cc00f8b3696fb)) (q (w 0x10362068a78966f 0x11a41ab847b1b91 0x5940b3860094f3 0x31660438ca09803) (w 0x22e26e4c4471da1 0x378645b88bd1302 0x1b1253cca7919a9 0xf940d646c584b6))) (q (q (w 0x2ab4205835506ba 0x2e360628b8c9da3 0x22b2779c39519d9 0x8d461f4d459a8a) (w 0x3bde55c840a9deb 0x13d25bdc42f16f5 0x10bc7424ef98782 0xcbc4c383069d0b)) (q (w 0x32b2387c70f0e02 0x196c32e8b7f005a 0x30c24c3c009000e 0x197429c4efb8986) (w 0x3bfe0d189869dfb 0x2402548c6711521 0xf044c849018a36 0x3c0e28d803a9e03)))) (q (q (q (w 0xd842828d81076d 0x12ac72f845106fa 0x130c77d84a91c1a 0xdf60068f0301fa) (w 0x14744744efb948a 0x12ac1c08f058a2e 0xdf477d80fd0986 0x3bee1e08b6486fb)) (q (w 0x14ac2db8cc90f59 0x24846fb856f12de 0x24a448c891d124a 0x12bc33883c71466) (w 0x28cc20f8efa9467 0x2be432d837d001a 0x3c0c07e83810956 0x33260d18e7e9467))) (q (q (w 0x23b2519c0071466 0x11446134e7f8a3a 0x341e38b630956 0x16dc12289689df7) (w 0x147447888f31ace 0x359e28e88ee92d3 0x25a601c84af12d1 0x3f44b48ea116c5)) (q (w 0x290c6b3837d14be 0x3f40048a330d0e 0x23ca4b4c65b1e06 0x304401c4a338a3a) (w 0x1a1e00486869d43 0x3f457984f116dd 0x237c3e04f079e06 0x58c311861903aa))))) (q (q (q (q (w 0x259410c86430c8a 0xccc383870b12da 0x3af4142803905c2 0x26f40d682350b92) (w 0x2dfc0c4819f1aae 0x359c52f80090ce2 0x12bc21883d506aa 0x1314714837d0cb6)) (q (w 0x3bec282835b1b02 0x3c0c0068e7f01fa 0x3bfc4b48f071486 0x117429c856a850b) (w 0xa140d48bdb070a 0x4dc5b242859e06 0xc54548470b801a 0xa1632e828492d3))) (q (q (w 0x114c613496d948a 0x341e38b630956 0x309e28b890c9523 0x145c488866f1011) (w 0xdf452d81f70072 0x2a441aa8285184e 0xe0425584af1112 0x33fa337c96d01fa)) (q (w 0x2bcc255866f0126 0x11a44b680fd0702 0x3c14673800915e6 0x19be4b680fd050a) (w 0x19bc444c5171215 0x270c487466f850a 0x246664af39222 0x3b4267fcf05199b)))) (q (q (q (w 0x2a442188f050702 0x25b4142837d01fa 0xf4c5b7437d8cde 0xe06003835d0ef6) (w 0xa141c0837d19fd 0x1964337896d01fa 0x25b407e828519fe 0x15a46c582c486fb)) (q (w 0x15aa1c0cce90c26 0xe1425d84690c1a 0xdf40d48bdb1862 0xa16004828512da) (w 0x33d21bec51d109d 0x145c42b466f8b9e 0x25b628b89108ef7 0x1284548c1370815))) (q (q (w 0x16c2084cff8976 0x91471689689aaf 0x114c2518a909d7b 0x15bc1708c109523) (w 0x4c6ab8a909823 0x3af401c4a918946 0x32640ae4ebd96be 0x114c09b8a909df7)) (q (w 0x26d41e34a918026 0x57277fc0130942 0x3c267828f078112 0x9a415f82331d79) (w 0x1f2428884870c2a 0x149c1ba8c991e12 0x3e470d8eff094a 0x1dec4448a910026)))))))) (q (q (q (q (q (q (q (w 0xafe782828501f6 0x3042316c2790c59 0x18a45bb4c118ce2 0x66c0f087029d7b) (w 0x8d44a08d9f045e 0x296c44480391822 0x1294203862d1d7a 0x109420f8137078e)) (q (w 0x2a4415f8415085a 0x222471386590f1e 0x3c143bd801312da 0xa1407d80f9184e) (w 0x2bba15fc65b148a 0x18b620f813708a6 0x185426184bb1371 0x118462d86e18dc2))) (q (q (w 0xf145e449b984fa 0x114c30883610ec2 0x145c5794a919432 0x22401c894105c2) (w 0x296c713840f0122 0x12bc26184c5078a 0x1dec54884a915de 0x18b432c878f1372)) (q (w 0xa14613896d1112 0x291415f8af91432 0xafe32d8f050cb6 0x264a4dcc51b13a9) (w 0x146c48149938b6e 0x3e417d880693ab 0x2a46142817502f2 0x2be400b8d6515dd)))) (q (q (q (w 0xd8c2208b7495e7 0x25945c481930c7e 0x1ed43dd894f14f6 0x2dd62b7852b0ce2) (w 0x29cc5e4c5171225 0x243a6b2c96d184e 0x145c3f24eff8a2e 0x3c2e5ba8c029e13)) (q (w 0x249448e8df71252 0x2dd43334f0d9242 0x24943388df71252 0x130c72f4f0f8b6e) (w 0x3c4e28e88f49e23 0x64a78ac51d11e1 0x11445b94f178882 0x2a5a78dc3b71e33))) (q (q (w 0x12bc2618a5f0c32 0x3c2e30c8f0a952f 0x19c433389d70325 0x29bc6be803893af) (w 0x1ef633886670f7a 0x12926bec4c117b9 0x6244bb4f179e2e 0x30416182c90596)) (q (w 0x127427a8057142e 0x103c67f840b06c6 0xa1433883c70782 0x14c44bc4977895e) (w 0x37dc2958a730a63 0x102a78ec925123a 0x25dc78fc3410686 0x15bc257865d1e3a))))) (q (q (q (q (w 0x37dc2db8b5892ef 0x2d662b78671123a 0x4640a486ab0bb1 0x13d406a85b700da) (w 0xd0450c88d90826 0x2d6409b898d068a 0x19c42b78977082a 0x1aae25d84af0cba)) (q (w 0x52459480d91891 0x1dac3b18997158a 0x62456d855903ba 0x30441b82c9063a) (w 0x15c3ad80a7025e 0xd8c24e84f50232 0x103c67f840b00da 0xf1c29583d50782))) (q (q (w 0x24f440b85b7026e 0x24dc43788e311ca 0x136414286ab1252 0x12ec26283f50cba) (w 0x2c3478e89288d57 0x13bc28f840b0682 0x1304257865d0d56 0x6244c186428d57)) (q (w 0x30416182c90596 0x127463a8057142e 0x103c2058cff06c6 0xa1433883c70782) (w 0x1d624bbcf1f095e 0x25da4c1c013002e 0x14ac4c18b0d026e 0x24ec4998e051272)))) (q (q (q (w 0x197414286ab1242 0xb0a355c4c10976 0x4bc0608d190f52 0x127463a8057142e) (w 0xf04207840b19fe 0x19741428671078e 0x24bc30c8919095e 0x2c3409b8f1f057e)) (q (w 0x1aac498891915da 0xafc14284bb0982 0x8bc62546ab9e06 0x1a6453b8c4a8f53) (w 0x14ac3c88233106a 0x27044df85d90312 0x25de2b786710b6e 0x19c411a82470f51))) (q (q (w 0x52403a8c4a8f53 0x1e440c489970466 0x1fb43d485df0d2a 0x1974338856f12ee) (w 0x12e4171897c92ef 0x190414381f90b76 0x3a7c18486690c7e 0x253c34c8a110f4a)) (q (w 0x19c42a9876b0ec6 0x1cd460d42e3863a 0x1ed40eb86bb14f6 0x366c3348adb04da) (w 0xa5225cc52b0ce2 0x9b40658c1b14f6 0x28544be873305b6 0x15d425c85bd0b76)))))) (q (q (q (q (q (w 0xc7429582e30aee 0x204c4998e051272 0x20cc43388db123e 0x2a44098805d12ee) (w 0x100c20384f50232 0x129406a80f906c6 0xafc23684510952 0x1b04247865d09b2)) (q (w 0x149c21684151e06 0x2edc45a40cb8d56 0xa56490891d0fd2 0x10b414a80cb026d) (w 0x19743558527082a 0xd141a084a48197 0xdd4786836085b7 0x141428184ed094a))) (q (q (w 0xb8e16d865d09ee 0x24dc3f98bb7117d 0x32c20a842d1276 0x197415f82e30a4e) (w 0x32e78186ab05b6 0x17468c87a91545 0x129427a84070262 0x10b409b87eb08a2)) (q (w 0xb6c3388527082a 0x24b432e892b1232 0x12441b042e38796 0xb8c282850309da) (w 0x32c49889190e6e 0xa1435586c105b6 0x2092065cf03057e 0x13d45038491863a)))) (q (q (q (w 0x29cc22083f7075e 0x14ac2578a9712f2 0x29ec78b43f78c32 0x17644df878706c6) (w 0x19a41fb8527082a 0x3c2c2db8b7509ee 0x297c2b7852b0c32 0x359c5198f151e26)) (q (w 0xa143388f030196 0x62065c65d057e 0x4c43c08759176e 0x100c27a803902ba) (w 0x114425484a501f2 0xb6c20a842d026e 0x130c5bc86c11cbe 0x32c32e82851e06))) (q (q (w 0x26446dd8b1487ef 0x12e65248a3b026e 0x130c2528e5f19e1 0x140c27684ef0972) (w 0xafc14283f70a0a 0xb6c78d43f78196 0x13662768d9c8973 0xd5c1d18b150a4e)) (q (w 0x39fc69182db0972 0xafc06583f713e6 0x12b407d877a8197 0x3c145228285136a) (w 0x4c00b877a87ef 0x64c6308efe8973 0x3c145228441093a 0xb2c5d480388aef))))) (q (q (q (q (w 0x128452e8189058e 0x29ec2bb83f706c6 0x186431f87a5129e 0x12bc25d83c7026e) (w 0x22247828a450ce2 0x15bc14284b91792 0x25945b343f7984e 0x6040bd878b1b8a)) (q (w 0x33d42da85cf0bb2 0xf34371841312be 0x15bc14286710cbe 0x107c2168415184e) (w 0x3c144b683f70a4e 0xafc0658bc90c32 0x16dc54181928aef 0x128c67645cf8ce2))) (q (q (w 0x173c77f86e30aee 0x291422084550ef6 0x4dc20a8c270ade 0x3c144b683f70a4e) (w 0x186444482850972 0x15de15f80cb1792 0x173e4b682471e11 0x2d7c2e78c110071)) (q (w 0x1054613865f0dc6 0x1dec7828527085a 0x3e4713828501f6 0x25b41fb85770952) (w 0xfde0658a45057e 0x2e0408b822719e9 0x103c1b080fb072a 0x89e4e6847d1672)))) (q (q (q (w 0x33d45af85b50f79 0x1dec70d83cd0dc6 0x186411384a901f6 0x13dc7858eff0a42) (w 0x35f414284b907ee 0x3c144b688891792 0xafc0658a45184e 0x303c18e8146872b)) (q (w 0x1e2c4cb8a1112ca 0x173c2ef87910f12 0x3e43bd86e316be 0x11f428684a901f6) (w 0xe5420a842d026e 0x13dc7858eff0a42 0x309c338856f07ee 0x3c145e4888912da))) (q (q (w 0x32c25c82bf148a 0x330467a4147850a 0x267c0f2870d072b 0x2d7c01c89410022) (w 0x2e9437182cb05e2 0x18bc4b686710cbe 0x1294201842d082a 0x3ec3bd848716f2)) (q (w 0x2ddc1db847f0952 0x222415f8f051afa 0x29140a38a5b0986 0x2a52065c2850196) (w 0x29244c88c570792 0x291421589d91476 0x197458c8d171bda 0x10ac1428a4513b2))))))) (q (q (q (q (q (q (w 0x151c62e41478196 0xdd46fa41e5919e 0x234215fc36113be 0xfb41e4cb190a8e) (w 0xfde7688375035a 0x15de2f580a112bd 0x1d8416482251dd5 0x15c50b80c10d57)) (q (w 0x6b424e85c918ea 0x141437c840f19fe 0xf240f2835d06a2 0x10ac14284c30982) (w 0x1cce32e81470196 0x2c644ef854706c1 0xb6c282850309de 0x10ac32e873315c6))) (q (q (w 0x572399c1470196 0x2c1c04487618282 0x9e43bd832701a2 0x4823c4c28504fa) (w 0x1e245e4861915fa 0xe4170867104d2 0x103c67f86ab1c4e 0xfb41f283f11dfe)) (q (w 0x296c0d685c50b92 0x131425d84c1078e 0x32c21584af0986 0x12e44448c27028e) (w 0x1921f8c733050a 0x196044801104be 0x734176815d0ef6 0x12a432980fb01f2)))) (q (q (q (w 0x2ab4288847d090e 0x2cd42c68c990b1e 0x10ac14284b915c6 0xbcc069425f9112) (w 0x17ac050803f02ba 0xd6c3318b81081e 0x163c2c68c9904be 0x51c21583f7166a)) (q (w 0x1ccc14284b91112 0x34e06583f115c6 0x1dec12fcb7b02b9 0x89c25480fb01f2) (w 0x34c32c8d7d1932 0x222425c83f115c6 0x10ac14281470e66 0x15242f340d38196))) (q (q (w 0x34c4f941478a8e 0xfc607d8cd6844f 0x34ac53b89e50291 0x3c4a355c51d104a) (w 0x12bc52f80391926 0x1cce32d84c51c52 0x149c11380d31e0a 0x2cd23c4c22716f2)) (q (w 0xf1c32e84ed1b3a 0xdf400987890a0a 0xa1473f8f0507e2 0x1e2611380d30196) (w 0x4c3d583c71e31 0x39fc78283f106fa 0x10dc11380d3050a 0x32e06587890862))))) (q (q (q (q (w 0x34e1e58b0709e9 0x3c02113cea51909 0x5bc67447898686 0x1ea61bf8c831986) (w 0x14e40b78e951665 0x39ac0508b3e8f7b 0x262467481a5119f 0xf1c1e08c610f7a)) (q (w 0x16c3d484c30982 0x27b41bf84110686 0x32c2a6828519fa 0x5c1be47bd9e06) (w 0x1ccc29348d18026 0x1292399c7bd1e06 0xf1c1b0837b09da 0x234439985050a06))) (q (q (w 0x3c0c06582851cfe 0x24fc61a44ed8f7a 0x140c1b0837b0b12 0x397c5bc82db0a0a) (w 0x3c0c06584ed0986 0xe2276c7bd1e0a 0x38a425787339086 0x297c2938619098a)) (q (w 0x1aaa3decf0316f2 0x694355ca431b46 0x12a432e8f1501aa 0x3c1421b836108a2) (w 0xa144688431078e 0x10ac0658e7f13e6 0x367c355495f89da 0xdf44af85650bca)))) (q (q (q (w 0x114425480d50d82 0x10c41e3843706c2 0x39fc4f9828511a2 0x32c32e85391e2a) (w 0x1aae276842b1e0a 0x332a4afc51d0fc1 0x1845258a431b46 0x3c5401c84f500b6)) (q (w 0x32c355865d0262 0xf1c360837d08a2 0x10dc1b0850313e6 0xa1446884311cfe) (w 0x10ac21e895f1e0a 0x10ac782865b09da 0x2edc01c46ab89da 0x28cc20a895f12ef))) (q (q (w 0x13b432e8f150d56 0x76c36749799e0a 0x6240d28a43048a 0x1aac51980cb0ce2) (w 0x1b3e782865d1e2a 0x15b45218245055d 0xc5436785651b3e 0x105406580a30072)) (q (w 0x1b041be86ab1466 0x3c144f984ed0a4a 0x197429c8979050a 0xdf6782865b1e0a) (w 0xb6c367c451026d 0x14e473984c3177a 0x33f435584ed0cba 0x25e61be80cb0a9a)))))) (q (q (q (q (q (w 0x2ef47398e430ca5 0x8745f485de9307 0x1e743cc86d914de 0x13b420a80cb0ce2) (w 0x15b41658ea0931b 0x186452d864f0ca6 0x2d7c2e7898d0bf6 0x16b45808ca700da)) (q (w 0x11044c185290a72 0x2ef475387a90956 0x25b425c8bc9078e 0x19c467e837f12f2) (w 0x1aac20a854d050a 0xdf420f842d0196 0x146c3f1497989da 0xe24c1c9d5048e))) (q (q (w 0x2bfc3c88711187e 0xdf421684151306 0x260e35589d509da 0x292c656805d09e9) (w 0x6942b584070806 0xdf42768983146a 0x14e44808a450196 0x43c7468dfc931b)) (q (w 0x24408b8da50202 0x260c51a81a50ea6 0x263422c847f1372 0x197409b89010a72) (w 0x25e45228a491476 0xdf435584ed050a 0x27ac69d49018196 0x33f46418bbd05b6)))) (q (q (q (w 0x13b428f80cb0a9a 0x292451d89ea92f3 0xdf42768979148a 0x130c49f49019202) (w 0x33f448086ab197e 0xdf4065837f0a9a 0x4dc1e38bd68d57 0xa1467e86ab0972)) (q (w 0xdf420f80cb0a9a 0x2404756890109da 0xa163888c3e8197 0x20721becb8f11a9) (w 0x147444a44ed94ee 0x2ec66d451d8196 0x19c463b46ab801e 0xb4c4e88a5e91ab))) (q (q (w 0x43c01c831511aa 0x12a406a86ab01fe 0xb6c6c0845116c6 0x39fc4f980cb0a4a) (w 0x234246ac4310a3a 0x235478c48d1801a 0x10dc21887ab078e 0x23564688e7f13e6)) (q (w 0x2ec35583e109e9 0x27cc06584a91ada 0x257c6b8815b08a2 0x27cc2928039176e) (w 0x105478a88d11cfe 0x19743de88d51466 0x15b42b347bd9e26 0x23563388a7c8acf))))) (q (q (q (q (w 0x1474480c2d30071 0xd0c1e083c692bf 0x32c39987fc92f3 0x2b5440749838c32) (w 0x48406d8810931b 0x1e9437a8a7b198a 0x263436986430f5e 0x19c430c898304e2)) (q (w 0x260e08c806d0cba 0x1b4c06d8a231989 0x32c4c188a7102e 0x1f024c1c11900da) (w 0xc2427f864503ae 0xc744f18a1112ca 0x9ac41a86ad0d5e 0x36c56a812f0292))) (q (q (w 0x229449e875705aa 0x205446f886b126a 0x32c3388983125e 0x13d408c806d0cba) (w 0x1ef42078b6f01a6 0xf242da83d5093a 0x25e44f6840b035a 0x12bc32e87bd028e)) (q (w 0x34e26084c50986 0x210c46a82d30ff9 0x32c2da8039062a 0x4fc04e815c89ff) (w 0x13d41a083c707e6 0x13144bc840f0816 0x246478e8920813b 0x12bc30c84ff013a)))) (q (q (q (w 0x1ef40698e73098a 0x4fe261865d0a72 0x2a840d78db91119 0xd8c08c817b041a) (w 0x2d9420584f50b96 0x24c449b8979013a 0x32c09f88a71252 0x14e43de80d31ce6)) (q (w 0x289a04ec4c30cba 0x13d43d7806d0232 0xb5406d8645081e 0x376c452893d12f2) (w 0x19c449c8925102a 0x130c25787bd0196 0x1ef4739809d098a 0x34c261865d0a72))) (q (q (w 0x2742788c5e813b 0x146c0a2409d8f7a 0x276065809d01a7 0x2bbc006801701fd) (w 0xd1420f80cb026e 0x2d64494413f826e 0x39cc09f89191242 0x14e426184c50976)) (q (w 0x34c2158415095e 0x19743de80cb013a 0x2bd44a88148813b 0x25a419882710e0e) (w 0x4fe0658671062a 0x526169819113f5 0x524451856f055d 0xe40e8813305c6))))))))) (q (q (q (q (q (q (q (q (w 0x33446b68c4b02ae 0x101c20184f50176 0x2d8c25484a501aa 0x1974065867108a2) (w 0x149c216841515c6 0x4da099c09d0f7a 0x10b420a8133052a 0x14e473982db0a4e)) (q (w 0x1ef404e8ae30cba 0x24dc4bb87f28267 0x2b8c32e81331276 0x1ef4293842d082a) (w 0x2edc3f84133813a 0x74409f8939126a 0x4646688c4b0072 0x354203840309ea))) (q (q (w 0x2d8c5de84a9094a 0x4cc72f813708a2 0x1974065867105b6 0x149c216841515c6) (w 0x32c069809d0f7a 0xf9464385ea813b 0x27b46748ecd149a 0x32c28b889881a7)) (q (w 0x4fe13881208267 0x1e9453d80d3184e 0x12ec71382d50c86 0x19c457184af098a) (w 0x22247828a450196 0x2f2452d86190266 0x34e29c809d1dfe 0x186478285311ac9)))) (q (q (q (w 0x2f24613852b12da 0x29140698e731d8e 0x27477f8a5b1e0a 0xaa409040d38a72) (w 0x253c53d89650aaa 0x14ac2ec87870f16 0x39cc2db8c270ade 0x34c20a842b12da)) (q (w 0x29143388eff0a72 0x296c30c81331e0a 0xf1a069c09d1792 0xf1a0a4c3430786) (w 0x1be40d683410b8a 0x2b8c260814913da 0x5244c587a8852b 0x39cc4f68347079a))) (q (q (w 0x13143998e268553 0x18642938a45095e 0xb8e04e8bc914b6 0x5241e3870b0971) (w 0x22247828a450976 0x2504564803889ff 0x19c401687a90122 0xdfc25582db0266)) (q (w 0x2fea28bca451e0a 0x26ac2b48e270ada 0x2224338877b1986 0x3c14641837f0266) (w 0x146e27f8a4505b6 0x146c1e685171601 0x1e7453d87110f4a 0x2ef429484410bf6))))) (q (q (q (q (w 0x296c5e48a451ce6 0x27427f896d1e0a 0x146e48081328a2f 0x129415a84071b85) (w 0x107c579845501aa 0x339a298c2db026e 0x4dc298816b1ae6 0x10ac67a86e305b6)) (q (w 0x14c42028ca28a63 0x16d411a85cf16be 0x1bd453785d90bbe 0x146c32087af0f5a) (w 0x4cc4448a450ce2 0x145c613856f09fe 0x34c20a842d083e 0x25b452d8bc90c32))) (q (q (w 0x27478282e30856 0xb8e08780fe81a7 0x33a425586530066 0x32c1bf8ea71906) (w 0x13fe52284c31e0a 0x3fc01685ad1601 0x13fc2558653021e 0x32c1bf8ea71906)) (q (w 0x13fe7828a450986 0x2d7c0c885cf0d29 0x3c142b683a51b4a 0xe96613896d0266) (w 0xea437881d30729 0x19c40c885cf056a 0xe56613896d0266 0x32ac0f18d610e05)))) (q (q (q (w 0x195c165839516be 0x130c44480cb074a 0xd8c2038403148a 0x2bbc2528b6301aa) (w 0x13fc061847f0c5e 0x107c16d81370cbe 0xe8c5718415085a 0x291406984c316f2)) (q (w 0x27604e88891e0a 0x272069c00d0971 0x1f5401c43958cb6 0x12bc78289ed07ca) (w 0xb5444480d3078e 0x2de452d84c51c4e 0xe961ca8133148a 0x185413480db15a5))) (q (q (w 0xe442183150c2e 0xe943c78ed1093a 0x131471384af1e0a 0x4cc5228b7914b6) (w 0x31521d2c395013a 0x1de406a86f512ca 0x18345948b3d0efa 0xdfc11383af0a52)) (q (w 0xea6257867113da 0x36e4115820507e5 0x6240c881f719c6 0x32c205836314ba) (w 0x11845a682b4840b 0x8ac204877b0312 0x76c0fb822f0126 0xebc1e285a103a6)))))) (q (q (q (q (q (w 0x1bd44a78775040a 0x270c3d787a5046a 0x16dc1d48c271596 0x27478283a512da) (w 0xf1c26084af1dfe 0x389c16a888901a6 0x29145bc8a5b098a 0x1ea2102c3950266)) (q (w 0xe964f68a4d078a 0x379a102c2050a4d 0x19c4159864104d2 0x1e2c37a89650a36) (w 0x296c2b785d90f22 0x309c3c78ebd0b6e 0xf1c22980d5177a 0x107c09b862d12da))) (q (q (w 0x81420a842b084a 0x222478286711dfe 0xe5452280d30266 0xf343d44205813a) (w 0x2721cac98b13da 0x359a04ec2050cb2 0x185c2c485b713ae 0x194c32b8a330882)) (q (w 0x257c52f8c391b56 0xb2c789809d09ee 0xad42b38640840b 0x1efc3dd86f512ca) (w 0x28cc2558c0301aa 0x13dc338858506f6 0x186478a851d013a 0xf1c6ce8b188753)))) (q (q (q (w 0x27428288d11cfe 0x1e94637864087e7 0xfcc220819314f6 0x13dc3388f0b1466) (w 0x359c04e86190a0a 0x140c1b083a91e2a 0x14144688e7f078e 0x162426c4193813a)) (q (w 0x3c4c0c98a5f162a 0xd8478a82050a72 0x234473f83c70a06 0x64e32e809d0a0a) (w 0x51c29082db057d 0x2462102c5030a0a 0xd8215fc91d1e1e 0x130c260892911ca))) (q (q (w 0xd841ba84ea8753 0x100e290809c87e7 0xafa204c37f09d5 0x19741f989211cbe) (w 0x13dc10282db0812 0x64c20185030a0a 0x274291865b013a 0x91401c41939e06)) (q (w 0x27b41f18a4c840b 0x27421583f7057f 0x64c4448f05148a 0x39cc7858c2687e7) (w 0x3bfc29c83f312da 0x3c145e48a5b09ee 0xfde0c9809d148a 0xf8c1f689ed0359))))) (q (q (q (q (w 0x1efc37a8cc48813 0x6b406a85b50cce 0x11f41ca8b090a36 0x10ac2048361078e) (w 0x4cc52284f70ce2 0x27444480d30c32 0x10260c98f0514b6 0x1ebc16a86f51c6d)) (q (w 0x12bc262896f1c42 0x64c0998a45013a 0xacc4a58aa88973 0x1ebc3d286f514f6) (w 0x9c425c851b0c82 0x18640998a450ce2 0x64c4b68c270ade 0x102452d88890552))) (q (q (w 0x29147828d7d07ee 0x27429181931792 0x2d7c4c980388553 0xe60c9851b1dfe) (w 0x18521fbc6710f4d 0x1dec2308df9199e 0x1e3c065803919c6 0x15bc28d83f70c2e)) (q (w 0x3c1415483a5184e 0x25b477f85b7148a 0x64c52d80d307e6 0x100c4c5809d09ee) (w 0x31a40c98a451e0a 0x148c0c98f05148a 0x19641544039813a 0x1e5409f40398072)))) (q (q (q (w 0x30141b185530ec6 0xb2c3298617090e 0x15b45e4852b0266 0x291401c84c3186a) (w 0x4fe04e81931112 0x1b41f68a990439 0x273423e840f06c2 0x1bd415a80d50952)) (q (w 0x6442aa876b0db2 0x4cc4448f05013a 0x291401c84c301a6 0xbd406742a98326) (w 0x97401f815d01e6 0x17343bd85eb002a 0x2740658a5919c6 0x262c06988891932))) (q (q (w 0x291401c84c31e0a 0xaa4067cb5f0326 0x2f24295858f027e 0x32dc2b68eff184e) (w 0xe9404e8889186a 0x34c01c84c31316 0x32c0c98a451e0a 0x4fc70480c2827f)) (q (w 0x262c1d2809d1112 0x3c1406980390986 0x33a09fc193148a 0xd8c0368235112e) (w 0xfb437c840f0bd6 0x163c613813307c6 0x222459a8cb70ada 0x130c4c583a5013a))))))) (q (q (q (q (q (q (w 0x291478280d30072 0x2712067c0cb0326 0x2740658453090e 0x64c52280390986) (w 0x644102821c8553 0x8160c9896d0266 0x118425480f302b9 0x2d7c4b080910ef6)) (q (w 0x199c3df86d9040a 0x30c03685b70c2e 0xf8c067840f12da 0x1e3c09f82a906c2) (w 0x19c44c583a5184e 0x130c64c8f0509ee 0x22240698a450072 0x33e0c98eff013a))) (q (q (w 0xfb42d98e1b03d1 0x18c41b0818107c6 0x15dc2d9413f890e 0x8161f183ed081e) (w 0x129406a836300d1 0x8141b0847d0952 0x2d7c09f86530596 0x14dc613898b0266)) (q (w 0x15b478280cf072a 0x291401c84c3186a 0x2740c9888901a6 0xfb477685ea8267) (w 0x974621413f87c6 0x3c0ae82f9011e 0x194c08780ff0082 0xd8423e84870952)))) (q (q (q (w 0x30d42c78133027e 0x222464c809d0196 0x33c4c580d3072a 0x291401c84c31e0a) (w 0x10606786590326 0x30c2438659076d 0x27406783950082 0x130c06988891e0a)) (q (w 0x10601c8193148a 0x3fa067c1571ad5 0x324457c80cf1316 0x274065804117ba) (w 0x291401c84c31e0a 0x2ef406140418326 0x109409b847d090e 0xe426180410856))) (q (q (w 0x2914782888901a6 0x2eda01cc09d0326 0x22843ec8041883a 0xf204ec8a3112a) (w 0x32e2f683ad0392 0x193c165861714fd 0x13b445040cf8cae 0x4ce2c18c3281a7)) (q (w 0x36a209fc14718c5 0x1b242c185650382 0x2f442298bb28327 0x121c30a41c98986) (w 0xe6c252420588fa 0x248446e83608553 0xe965db87d8872b 0x21fa1f6c67510b9))))) (q (q (q (q (w 0x1f941da81db062a 0x12412187e10fda 0xfce01c8235045e 0x9144d28c3b172d) (w 0x399c11a822f0092 0x1b4c44743f78072 0x24ec56188368807 0x2b0c4514409926e)) (q (w 0x2ad225cc8a1103a 0x18c11a87b103a6 0x2e041f783e30bd6 0x1ec21f7c3150a46) (w 0x367c13482351516 0x12942ad87a3040a 0x164c1f7851108fa 0x51c59a8d6b1b4a))) (q (q (w 0xfbe18a85230cb2 0x22e4456867514a9 0xe445f88b1103e 0x13ae105826689b3) (w 0x1c1c276c679065d 0x1416184897b09ff 0x145e2718edf121d 0x146e01c8a11143a)) (q (w 0x190228ecdb71985 0x2e040d645318cea 0x11f430685110ad6 0x14de0a38d6b094a) (w 0x1364368831514fd 0x3cc30b84f70acf 0x128c30a863302f2 0x35ac1c4855b040a)))) (q (q (q (w 0x148c32c8147166a 0x147429b8035199e 0x19642918147166a 0x1e041f6875a840b) (w 0x6b4612884f10ae 0x118423e85111702 0x196427b84a90882 0x17aa1f6c1471ad6)) (q (w 0x8141f645379b72 0x313c36b42058a46 0x34d21f6c0391cc6 0xfb601c83ed1706) (w 0x9740ae8b11012d 0xfb40248cad04ae 0x18142f58653046a 0x163c2888b731702))) (q (q (w 0x147410281c91482 0x35ac32c8147166a 0x159a102c0390a46 0x333c07986150c2e) (w 0xe2423085610952 0x32b46618d9302d2 0xfb66b5865909ee 0x12e420483f70cf9)) (q (w 0x7bc26c80391c5a 0x196427b83ed1a42 0x6e435d41ef840a 0x2fb40f985430e6a) (w 0x19ac238844f187e 0x2d605a8165065e 0x146c38383070612 0x1ab44a889e31422)))))) (q (q (q (q (q (w 0xc547338e2d1c5e 0xfb601c86590be2 0xfde018802d0955 0x102603683ed09b1) (w 0x196427b848f03de 0xe7447841ef840a 0x1c1c0ed8951121e 0x11c633c8331192a)) (q (w 0x204c61d82d10a09 0x11c4573824502b6 0x32b46908e2d0972 0x11c618a80cf0a3a) (w 0x22b42db86771aa5 0x22ec40f88b11172 0x34a441844b98072 0xc2418e88251052))) (q (q (w 0x3b7435689e3143a 0x12e228ec0391c5a 0xc1a238c65908e2 0x19e4184851b016a) (w 0x1c1c50889e3062a 0x38bc05ac6ad12a2 0x12e42adc0391c5a 0x17c4247847100da)) (q (w 0x13dc10281ef0cb2 0x30fc0e983f283df 0x25444f187070612 0x2f143c642058d5a) (w 0x347c02483ef175a 0x196427b82051c5e 0xe418a8e2d026a 0x74c3e48510826b)))) (q (q (q (w 0x35b4282847d07df 0x38b409a815b0da2 0x13dc26c800f062a 0x1c1c58241358cb2) (w 0x38bc35689511422 0x136401c83150cf2 0x196427b813500da 0xb8c32941358a46)) (q (w 0x2dcc1c486050956 0x4d40a386591482 0x3c00385231ad6 0x1dc3c6413583de) (w 0x146c384832f175a 0x3b7406a84a90882 0x399c18a8e2d040a 0x146c38442e38072))) (q (q (w 0x1b446b6832f0882 0x399c1f682e302b6 0x1964716848f062a 0x1d3c3da851685c7) (w 0xe4184870112f6 0xfce03b87d087db 0x3c27b82e309b1 0x13dc24784090cb2)) (q (w 0x2b341f642e38cb2 0x12a425584411b6e 0x347c76e804901aa 0xe418a8e2d040a) (w 0x11f41f783ec840b 0x56c6b683ed8882 0xc542ad80cf040a 0x3c2f884f7091e))))) (q (q (q (q (w 0x1b432c8e2d05c6 0x13dc24784b90ab6 0x7bc09a86590be2 0x18443d182c8826b) (w 0x215a0f7c4a90956 0x3f43c0884f1c6a 0x1844777420581aa 0x123c10284a91b32)) (q (w 0x243a171cc5b0cb2 0x28bc0ed86750192 0x572064ce2d1a42 0x278c50880c918b2) (w 0x147435681d30d4e 0x7bc06a80f91dba 0xb8c15386590be2 0x572064c0390ba2))) (q (q (w 0x44255843501f2 0x2904225858f0712 0x51c59a80070392 0x2cd406485230cb2) (w 0x148c6b58659028e 0x32627b813505c6 0x7be33a86771275 0x3b7406a83ed0951)) (q (w 0xc542ad806d016a 0x38b42f884f7091e 0x196425c80390cb2 0x4d406484f705c6) (w 0x32b47458d20816b 0x265c0038d93005a 0x289423086bd01fe 0x34142c684a501aa)))) (q (q (q (w 0x51c59a8c97073e 0x1964291815702b2 0x2472064c039016a 0x4d648588ed1c6a) (w 0x22b45d6825116a5 0xb8e5a188f30fc2 0x2f9453480770fc9 0x7bc17183898072)) (q (w 0x1ac44f78e6285c7 0x348468f8e8b03a2 0x18ac17c8d7907db 0xdec1cf86570c9e) (w 0xfb21f7c0390cb2 0x1c6c9802d195a 0x118430680ff182a 0x325c17183ef094a))) (q (q (w 0x55c27b80d5026a 0x196406480b502b2 0x2acc19741358072 0x2760f78315013a) (w 0x2df4171c12d1161 0x2684388874f013a 0x27601c81ef0d7a 0x397c327839f192d)) (q (w 0x12ac2208605013a 0x55c0ac81350952 0x27606480b50cb2 0x32601c838914e1) (w 0x1d2409ac03916d1 0x2894064438992ba 0x325c682858d01aa 0x148c0ac8147166a)))))))) (q (q (q (q (q (q (w 0x1fa402088b487db 0x32641ca88ed123a 0x9441708b52872b 0x1f8447b88ad100a) (w 0x2ec21f7cb4311e6 0x22e449b8933062a 0x284438388631236 0x1ab44a8833d076a)) (q (w 0x10264ae83890f72 0x1fbc3ed831515d1 0x265c3da8bc50fda 0x110409a87510e8e) (w 0x4b420480d50952 0x244402088b08813 0x1024020c90f0fca 0xb2c75143ef87de))) (q (q (w 0x19dc18a825116a6 0x23cc47487e1115a 0x94473244099686 0x1c1c45c89330fda) (w 0x25743dc8951076a 0x12a46d580d50596 0x193c06a8d0488e3 0x11c422086050712)) (q (w 0xfbc20480410cb2 0x55c0ac8395071a 0x143c28684f70a46 0x196405a83ed013a) (w 0x27601c89a08083 0x21fa020c5210081 0x2d601c8123063a 0xb545554395876a)))) (q (q (q (w 0x5c009820487db 0xfb41e48ee0840b 0x200c102883f05aa 0x147c26184c50cea) (w 0x28641d484af01aa 0x4c00b835105b6 0x341a7834106a6 0x13dc32c8041068e)) (q (w 0x36c4aa40418072 0x2e0a102c0391ca6 0x18ac5cc43518072 0xfb63a48d288753) (w 0xe40c886d5043d 0x194c165847487df 0x11c61f484e68813 0x175225cc3e91971))) (q (q (w 0x185c20444d98b1e 0x2f44db44098cd6 0x14160aa880489cf 0x30a286c2f31bdd) (w 0x19e445d40c39cbe 0xed459445178cee 0x100c5ad888e8a37 0xb64344451d8072)) (q (w 0x156e09683068a3f 0xcca2b0c9a51175 0xe44ac45678da2 0x164e294851a8aef) (w 0x10022d6c2e11011 0x22e43ed83b500f2 0x22c22e7c039115a 0x69c04545d58cf2))))) (q (q (q (q (w 0xe41f6814e8117 0xe140d3856a87db 0x11f42418b72834f 0x181601c89ac870b) (w 0x3392306cd1f0435 0xe458b461181b6 0x19062c785e68c67 0x3622321cbdf0585)) (q (w 0xe160208b73070a 0x199e64b8df31771 0x54415a82350451 0x1c444cb86f50666) (w 0x3ec0b542298072 0x2a32338c2c91ac6 0x337416482cb04d2 0xe40a64695834a))) (q (q (w 0x54601c8150829b 0x53a24ac0390929 0xe40a5414f8072 0x139601c84e48297) (w 0x1382271c03909c5 0xe424c44e18072 0x126e01c849a8933 0x13a224bc039092d)) (q (w 0xe41fe44e98072 0xfee01c83fa87fb 0x29a2200c0390801 0xe44b146a78072) (w 0x1b2601c8a4e8d77 0x2c2a369c0391641 0xe44ba46d58072 0x1bc601c8b3a8daf)))) (q (q (q (w 0x25c2385c03916b5 0xe435e47338072 0x1d5e01c87c68d7b 0x19ca3b1c039169d) (w 0xe45ab46738072 0x1dee01c8bea8ed7 0x2f2a3c0c0390fad 0xe4039478b8072)) (q (w 0x12601c804880e7 0x129a3c8c0391a65 0xe422b44a78072 0x1e8e01c898088af) (w 0x26123d3c0391841 0xe45a047ad8072 0x1ee601c8b508f5f 0x1f123dec0391c5d))) (q (q (w 0xe437d47c58072 0x1f1e01c8e4e8df7 0x392a33ec0390cf9 0xe474847d58072) (w 0x210e01c89da8faf 0x80243fc03915c1 0xe475c42018072 0x62e01c818a9113)) (q (w 0x1e0a446c03919f1 0xe410b47838072 0x225e01c8b96842f 0x10ea191c0390645) (w 0xe472e443b8072 0x1ae601c86b891a3 0x28fa46ac03911f9 0xe440d48fd8072)))))) (q (q (q (w 0x240601c8a8e9037 0x3b2a48cc0391539 0xe474c494b8072 0x255601c8c6c929f) (w 0x3a2a4acc0391db9 0xe447f495f8072 0x258601c8a8491ff 0x3b6a4b1c0391bc5)) (q (w 0xe420649698072 0x25b601c8de0881b 0x28024b8c03916f9 0xe45f249758072) (w 0xe601c8e5a92ef 0x260660f85831c39 0x2ffa4c1c02d1aa1 0x10ac2f5838b07ca))) (q (w 0x1d444cb814c930b 0x198c57d84e501aa 0x1b451e498d875e 0x2686207899386c6) (w 0x19e445e49ab8816 0x135b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,710612040883729943690815594510),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(21,569517707961641409315949715604),(28,157235464757270),(29,1753174),(32,1094496220117393614),(34,2028404388097315963414624241598479),(36,1425454),(50,4888625278009747088324176035012744),(52,31435871654542306642878486),(57,12322888955985366491143),(66,1582191371073917348503010435743750),(69,1040428282691068039),(77,1089972277175771305),(78,3506304),(88,6368958896100940936211556945182760),(90,414381198463549469),(97,9187577558973267247304),(100,981897978129154070),(101,4888635183947949998675866315522182),(103,9187523502574337007676),(105,94909310735715783997251610),(116,75264524646595972656660652),(119,118477903405421912725274630),(139,1089987120582672534),(144,13651113095330943262770),(153,616566985868164853188513087682),(154,190221686366290),(155,1026937277300465858),(158,8966158069548157690003),(159,616566985978782262287715107010),(162,14362787926),(163,16175112400),(164,8670996654669971448011),(165,157231907782670),(166,19193348118),(167,19193348110),(168,19193315342),(169,132506990280785),(175,80273610948643),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(184,1630362445917470767),(185,14905419600110310195234),(186,873791246241448070),(187,873793445264703622),(188,873797843311214726),(195,107214464712872),(197,316942875637765659303654801442),(198,2089335797133173826439968242941962),(201,75264524655623515695136942),(202,9150404801458388541468),(203,10847144907794660253702),(204,10847144912192706764806),(206,1040428282691272873),(208,1040455771018895529),(211,1040455773166362759),(213,8523413684433464967302),(214,74962293209726508034818248),(215,1035927981128999046),(216,118211594494102),(219,7302553858654636807934968194465862),(228,616567590699960000181830222018),(230,109413823348873),(232,131951059410991),(239,10994736874783114616842),(242,74962293200719307437859016),(244,95669055742090),(245,128654538801323),(246,128654404575370),(247,16644964481),(248,282280555164973319511150526504),(251,133604085973038),(256,62129588273200),(258,4722659249834464329753),(263,1121528813870096557),(267,3288653839),(275,9150666051479267909830),(276,1072108970798216939640472395798),(303,8892389103250359648395),(314,11289920813158069854226),(319,100067639189650),(320,133053122248883),(321,133052988022930),(322,29058670640),(329,113812541128848),(330,614091105937177054076980560079),(332,103916131229862),(333,1085495067505434797),(340,972895731106586825),(343,508963937866752048),(349,9187573047676118950101),(351,70730683838633239379574991),(365,14497276099),(369,14630256667),(370,2028399433919380983149711151349784),(371,614054529363309102598229131288),(372,2434136759790973803798492227059736),(379,1121523315305160857),(400,15089887047995372142626),(401,188022327369750),(422,14499591248083033849922),(424,532528),(435,391843957598208026),(438,1666466566462398514),(440,487301631484064890391735115939970007236679),(441,14462706763836066160646),(444,936862535436583047),(446,1089998118584770729),(448,330794342172799683370721218246018749218966),(450,569519219266561946583702241474),(451,8523413693231168536710),(452,50583642456086),(453,69521130771167260737863874),(458,3948017612972643139613),(462,157236270325807),(464,109412682498185),(465,136905439715529),(466,55011437963724442934190134),(467,1094502817254269129),(468,9187573055923462799541),(469,62871780364736984255660168),(472,2028466290842674116885172300431366),(475,616567288431679170618536394952),(477,1558304301049856011),(478,12175256455500821782538),(479,12175328513094859710474),(483,1026940026482163906),(484,74962293200719307437867208),(487,981897982156300426),(488,1053955576194228362),(489,1053962173263995018),(492,111838699131638170830815314),(495,8486331036855090684078),(502,3948017612972643008526),(503,4722830383870988599310),(504,69521315270132644193656966),(505,702640712008826895),(507,118761685377159),(509,1504246261309063238),(510,1504246261309063182),(511,66497856824778177679360139),(512,1504245711217672206),(513,1116992773347082297),(516,940931153109909575859098361916),(518,576496490189807633),(529,8412670175645416308881),(531,1121528814205788361),(532,68916594069877852527411339),(538,9187564032778806075537),(541,4722659249833927426065),(543,1080981022718935184),(549,1121529912375042229),(550,12470404365078758055954),(551,12470512451469814947858),(555,62129588469840),(562,981902380739747986),(563,1089988771796639890),(564,1089990970819895442),(565,1089990970954113170),(568,132505983885488),(570,175930450911288),(584,113260167282749),(586,1540279456911474758),(587,1540279456911474710),(588,1540279456911376406),(589,1540278906820018198),(595,1558296054712647709),(600,122408203798455938494070850),(601,511804786775567017320404041085301027045410),(604,74962293182703810289180872),(607,8412692696941886718105),(612,108202661326189092844003375),(615,616566985868164851538708725954),(617,103367400792108542938767439),(620,1121528812863414441),(621,960671696029278924051612762146),(623,279807395206457740615961870370),(624,1558296054712647754),(625,1558296054712647706),(626,1558296054712582170),(627,12416606359),(628,1558295504352788506),(629,1080961228623446157),(630,175926223011896),(639,226503757889592),(642,927827844632526872),(644,8412710713539151020189),(645,2150183021712667094620374800023562),(646,1121514516997619865),(649,34760011924705551143452694),(650,70374851731473),(651,1966209),(652,1288077327485755417),(653,13355951674954057736271),(654,74960116115567355508441110),(655,960678044181140015910979174434),(662,194620672491619),(663,194621209362531),(664,1693419988130267192),(666,932341341542989959),(667,8892384600201830457510),(668,16242262243),(679,113643749955257344492765209),(685,172629432959026),(688,131951865233469),(691,96723215973969597569703984),(699,70373106745392),(701,299615645683329272013247643682),(702,2271889873848535090615370251567138),(703,297137347494716228791800496162),(704,891425031574052344718489354278),(706,132506856513737),(712,1080992019110232232),(713,13356465088610716835919),(714,9150666051479267508390),(725,130305953980587),(726,8043465029807218630713),(732,153825742750172195952898288667683769876514),(735,1657386792259280973),(737,13208620921142909927527),(741,131957302050988),(742,130307833176236),(743,827014676003788606186489118767),(746,14630789210),(763,114852675747837181495312435),(767,7505259151439076775040469900345366),(770,576522879072927791),(771,16443138194),(773,16443400371),(774,11142761241211866308650),(776,4722659247085215596569),(786,1292624905967648790),(787,13724918087124272185396),(790,73450656225275166661820566),(792,134706416484532),(793,576511335945879578),(796,7708226811946639649682388093968432),(798,911162559004888571988586995760),(800,1121528814205796521),(801,8043757813267330162866),(810,1121523865061097589),(817,136903627743435),(819,599232802892917510876417245341),(823,72544220182532472010277034),(824,532372856547274895651708911754),(825,3473536),(830,66524816007216),(832,14351864145614343323654),(833,8486466158039661658246),(834,14499438098204019736582),(835,1089971726882881671),(836,14315123789751604543522),(837,14942159955973048975366),(838,15089733908562725388294),(839,15089887040847405711394),(840,1026942225773822146),(841,3449143),(842,571983612963129092403693584410),(843,3514655),(844,3547451),(845,1053968764360220736),(846,72846340947968885301567633),(847,1558308699096408093),(848,1094492919233421465),(849,3514649),(851,8590114830),(852,3547421),(853,579422437386256546727319494803),(857,1121530462063755417),(858,70374045990929),(859,7674777876554807623819),(860,70374045958161),(861,4722659247634971279374),(862,3539072),(863,3187043),(864,986407080079843475),(865,138851822372180542020913183647253517320198),(866,1085468127255666827),(868,4362469405),(870,2711851),(871,68916852360328080130695362),(872,1116992773347090489),(873,252231819058135054),(874,35737483558926),(875,66528171720760),(876,3547439),(878,2271877479334687806636249575604240),(879,75264524556531677361733805),(880,601707171408358357520178626707),(881,8855495627750747005067),(883,127558851551271),(884,16308322368),(885,13577312602188029632529),(886,1914089222441615402),(887,136905573990457),(888,19193372694),(890,3547447),(891,127558852329543),(892,132505044336838),(893,70372771119130),(894,396364600662482970),(895,824254950418817166),(897,1026919682631098536),(898,80273610948675),(901,576491542320398358),(903,129361814882706616601772058),(904,3547457),(905,3318099),(906,16617195854582279560451134473835200518),(907,14942313105852063088706),(908,247616118703174372530829410332),(909,80273610948709),(910,15052993570294320398402),(911,38688541105998743982129169),(912,262473514573395310948597170186),(913,12212194965348715659298),(915,3023183),(918,3481935),(919,3514703),(921,3383424),(923,1035908187906162790),(925,262471398731836522570574807046),(927,3449175),(929,3514711),(931,3383643),(932,2842911),(935,3514715),(937,1044962122311065775),(939,3440768),(940,1080944184179867760),(941,1116972981198831736),(944,66497856748214234832306316),(945,3408000),(946,3449191),(947,684627416971264024),(949,70372099964954),(952,8194979881215310306588647251050566),(954,3383659),(955,3984978645766543630350),(957,8590147606),(959,277331515939561726010775109666),(960,114860719424489438063583261),(961,4722830383871055749134),(962,125903880405126),(964,9187505489833484738763),(965,576520132038836253),(966,9150404794861318774800),(967,15705358563),(968,4362485802),(969,247607957162471252242194317318),(970,3416435),(971,3449203),(975,2434178864865653283477311055216692),(977,4722884455657577693222),(979,576524531696156754),(980,69823436044572409723961478),(981,1085492868750647490),(982,544999334170386520),(983,157233853972505),(984,175926222979120),(985,157236001693722),(987,8928908745346887721017),(988,70376529690716),(990,157244793782286),(992,2454431560583041301546289728946210),(993,104883207119031707462279228),(994,66528171753532),(995,157233853997081),(996,995408229000396939),(997,9039931538342447481026),(998,64685206127272410331078795),(1002,3473521),(1003,62129588420650),(1020,1121529363693240532),(1027,7158165463545855164550),(1037,252231819058159630),(1043,927820692370874383),(1052,6936682921528617173085),(1053,1044962122311327951),(1055,819735405792378934),(1057,7708172342584394489531290641326106),(1059,9187573052624927908041),(1060,114363102478407),(1061,38688983926947801589170246),(1063,927821796849270862),(1064,1080983767806246939),(1065,963869287847886934),(1067,981864992377716826),(1069,8486479672687237652682),(1070,4722848418613416312911),(1072,1026919683100868776),(1074,596757225045801650684908077250),(1076,1288079527045734425),(1078,13208386729564038815814),(1080,1085496718383546573),(1081,576949579437753854169768378502),(1084,1121528813870399686),(1085,9187505488733436240066),(1086,481935193209544718),(1087,576519580202450991),(1088,1085496168560664777),(1089,134706416525492),(1090,116009685147786),(1091,972895730904776839),(1092,7583834159),(1094,576487143736950822),(1099,70372771053594),(1127,40047740028864455664509109319864008847),(1128,4722659247634904170513),(1130,6107439151),(1148,981902378725490711),(1150,544997681681326127),(1151,10552573555734373138534),(1152,62126769537071),(1155,1121528813870317752),(1164,576523978249003034),(1183,1094495120471548102),(1184,95667176218673),(1185,196819561537603),(1186,196819561537571),(1187,1026942225639678146),(1188,113813011112078),(1189,4722911480553876947000),(1190,1360113478899417105),(1191,9150675063618673508408),(1192,3383583),(1193,2629919),(1194,119857237458958),(1195,15571148995),(1196,157244793782294),(1197,1292603466162077744),(1198,19193880598),(1199,1288149349859450902),(1200,576527279736946744),(1201,927827293735608342),(1202,3449209),(1203,3088705),(1204,188030850195478),(1205,1094503917571219657),(1206,73148646198809848877416486),(1207,13872496542763753201752),(1208,104580717454789893650120730),(1209,3088695),(1210,396364600662245398),(1211,8590680086),(1212,8412701705241391390923),(1213,3383611),(1214,594245071879327059109264850984),(1215,3481959),(1216,9187568552323835166900),(1217,824254950485975175),(1218,4888640139939716502281388394299568),(1219,986388935453491335),(1220,74962256293719262832951494),(1221,972895730972352647),(1222,616563056268869719187299983386),(1223,8412692695292820635790),(1224,1121521666105114818),(1225,896294946834407449),(1226,1441222253865205789),(1227,3547423),(1228,806214709224890415),(1229,11142297321521979711530),(1230,828762948495392903),(1231,1441214007528063023),(1232,62871780481843764881186841),(1233,481935192270168081),(1234,1080949679992610877),(1235,96722109052218387995303992),(1236,101167351095319),(1237,7674777890842619863065),(1238,16241401970),(1239,1360145914559586318),(1240,113812742217870),(1241,29058883606),(1245,208915330334773),(1246,132506722082992),(1251,2629947),(1252,1121528814205984944),(1253,132506990739663),(1254,1026942225236975816),(1255,1121523864993988761),(1257,810742502202146832),(1262,4464630029827000631325),(1263,1085485721589465289),(1264,995415928132460742),(1265,3416379),(1266,2580767),(1267,2170475350252355925755882562535503),(1268,80273610948672),(1269,8412710713539755106498),(1270,1040449725382910154),(1271,3481903),(1272,284757342233196325944452268046),(1274,119310837670039),(1275,14631002247),(1276,2629943),(1278,2810167),(1279,2810143),(1281,3088727),(1282,1292563883072307222),(1284,1950085030084919310),(1285,1288079527045947421),(1286,75264598474125008059375810),(1287,1040432131183337622),(1288,3416445),(1289,916150591401302634678472015922),(1293,3383631),(1294,3416411),(1295,27506309415048039130251290),(1296,34760011924706101771681818),(1298,2031745),(1300,188567989174286),(1301,2744607),(1302,360331405596770321),(1303,1117021362126258219),(1304,65289927187888124550340744),(1307,7674777888649368436870),(1308,1035945575462789254),(1310,396364600662237198),(1312,75264524655623515829674192),(1315,1044962120432017583),(1317,1040432130981970062),(1320,1089956879381569597),(1321,129198455414848),(1323,15503745190),(1326,13208413754460270542886),(1328,972895731307430035),(1329,1035923583082487942),(1330,9150670557827942449320),(1331,126454307012635),(1333,16711983288),(1334,8892326058356624605360),(1335,3481969),(1338,1040445877024571527),(1340,599232500292500697545736077446),(1344,1094495120471548054),(1347,130307833036972),(1348,16624574905800796888285198),(1353,2028404384168011861222355525255174),(1357,1360145914492403726),(1359,8634098644228005576842),(1362,936862532081139847),(1363,1414189110893363247),(1364,1666398390298755122),(1366,8634058125577939419334),(1367,128654740119690),(1368,1040445877024596103),(1370,176475643133978),(1371,1121529912375025817),(1372,8892357580805304344770),(1373,1058466322915647686),(1374,1414193508939915290),(1375,1558304301049831453),(1376,13208332681419566997542),(1378,3416427),(1379,1058466322848465038),(1383,136352528539703),(1384,1666395090623021111),(1387,136905573990569),(1388,3481963),(1390,96218677321870),(1391,1103514963975757970),(1393,132505916866767),(1394,1080959577744744497),(1396,1711429987989159996),(1397,15771320384),(1400,10469507133),(1403,157236001456153),(1404,118211393167510),(1408,1040449725315760270),(1409,73148498413213370851410063),(1415,136351858401432),(1417,1080963428250878096),(1420,1085496168627699916),(1421,157783945461786),(1422,391846155748876313),(1423,136903627784342),(1425,1441222253865271325),(1426,175926222979101),(1427,1080982672120594589),(1428,1630365194696540234),(1429,1121528813870252208),(1430,1026940025743884441),(1431,132505110650929),(1432,931027632500442595834974445593),(1434,8892384613399460028624),(1435,16616688715104353277841031299877453839),(1438,1040449725517127830),(1442,1544765462205054998),(1443,4243161012903637884942),(1444,70374046162966),(1445,1085494518957400233),(1450,9187577559523492823249),(1454,1121530462130856089),(1456,783710457399689350),(1458,114363102478471),(1461,16617114724944771795730637837180223498),(1462,932356183674699911),(1463,132505044336775),(1464,136904768421977),(1465,69521204589670402503540930),(1467,75264635363109006095343816),(1468,136903963369680),(1471,1089971726278901906),(1472,15906570445),(1474,1121515068766748853),(1475,123623216985055448723996682),(1476,13208413754460270772294),(1477,824256049930616982),(1478,116010826260627),(1479,1040455771153162409),(1480,1121523315976364201),(1481,70126220951341723301773506),(1482,1040455772629491847),(1484,1121530463808970968),(1485,936862535235461255),(1486,69521130771167260603596875),(1487,1026919682966642856),(1488,8671005660219488985293),(1489,581901340111435754874072531138),(1491,175929981149237),(1493,190221686366282),(1494,9150512902143969075257),(1495,8412683685340961161351),(1496,517282369294109227816516188389196844990498),(1497,75264118741673954950840514),(1498,1396163716999209010),(1499,508965587134193681),(1500,8929264583050610270409),(1501,14351864157160289263626),(1502,1040450275608510671),(1503,1121528814205984976),(1504,74960116241692341310070841),(1505,8523422700980246069390),(1506,157235464585233),(1507,190221619183645),(1510,1067478468093370536),(1511,1842008533760172038),(1512,9187573055923462799573),(1513,9039931532844889342146),(1514,136905574121529),(1515,8966158070098450620623),(1516,9187564044322335940742),(1517,1040449725516931207),(1520,96768768655375),(1521,1121529914053157077),(1523,108203104088588605979025455),(1527,17780452892580513814275791073520713762),(1528,1540294300318351379),(1529,1508769654561849426),(1530,1035948325181448397),(1531,132505111232621),(1532,127558852821031),(1534,69521130771167260804972683),(1536,203417369329699),(1538,8929206035155875692742),(1539,118761684787223),(1540,7158129430351393734795),(1541,1666466560019808338),(1542,1085494518957662409),(1543,1711434386572542012),(1545,117269494144196338226946082),(1547,11585672299650516713519),(1548,4722659249833994698778),(1550,1630361895557636173),(1551,1121530463808970936),(1553,127008761258150),(1554,1040450275608019079),(1556,1855553419583356976),(1557,8523269561548874842287),(1558,9187505488733838868674),(1559,1121523315976560841),(1560,1040450275608289415),(1562,9187568547375831818456),(1563,75264561580636860640370904),(1564,1121529364297220297),(1565,1080992560945946667),(1566,9187568538578664751284),(1567,21475369008),(1568,123616834470152191827386402),(1570,1121523315305275561),(1571,1121528813668868272),(1574,157236001693710),(1576,819750800968704143),(1577,1026942225639629000),(1581,1094493471136735379),(1582,1085496168627699915),(1584,1058460275534569670),(1586,1085495067505270953),(1587,157236270391351),(1589,133606837706953),(1591,1085496167017054313),(1592,886437913989574825051809439842),(1593,66499000698578623949652111),(1596,4722884432564679270422),(1597,1630361895557480459),(1598,1040455772629557383),(1599,1044962121035997319),(1600,1089990971155439762),(1604,1121530463137489065),(1605,12618090910408166268950),(1606,85771570864144),(1607,111225898316026437949849648),(1608,8966090515553747280019),(1610,35737349472282),(1611,1026942224498704541),(1612,8412688189493700214941),(1613,1441222253865246745),(1614,122105197422654854925770786),(1615,819754099772031030),(1616,1085463728873414798),(1617,1058457524674879630),(1618,1085463729074946190),(1619,932356186829086859),(1620,981904030141407378),(1621,8486322025257252274310),(1622,1053938531213361290),(1623,1053939081573400742),(1624,75264524660127665212825794),(1625,1044962122311000233),(1626,70730204160228680669446282),(1629,157236269916174),(1630,96218677100583),(1634,1396179110161997846),(1635,1058466322848276625),(1636,8634008572235994972295),(1638,8929206034605582499975),(1639,873796744135131270),(1641,14020102020550418202669),(1642,8486470663288824971398),(1644,16616688737389691836617105506075492358),(1646,1040432681274695830),(1647,7158124910807975280774),(1648,1085495065357689003),(1652,1040455773166624934),(1653,69823804979453883109982342),(1655,13651113095329869389879),(1657,15369437304),(1658,1062978720112394410),(1659,1878064824006098994),(1661,1396179110161997862),(1664,1630414677014831202),(1665,1044962121573064870),(1666,128107534688406),(1667,127008760782983),(1668,1878064273109434418),(1669,175926222905361),(1670,1085496166949920910),(1671,1121528813870399654),(1672,172627016982570),(1673,1022436975872401546),(1674,1053963823470960778),(1677,1035947225669755014),(1678,1121528814205796553),(1679,113259361722383),(1682,12322888959833724805134),(1683,111225898279992691517685777),(1684,12765628834750780792858),(1685,113260167282715),(1686,131951865233435),(1687,391843957598208014),(1688,1657386792527921232),(1690,113253993013263),(1691,9150675030637351862389),(1692,8412526042313250930856),(1694,98967590600768),(1695,1085496168627437740),(1696,981843547941068864),(1697,1094503917571063974),(1698,1035945575864393792),(1699,1094503917638443174),(1700,101716571013289),(1701,995415378779332754),(1702,65894427117316265315844242),(1703,788225053686874250),(1706,8855473044873370263623),(1707,936862535571259531),(1708,8892375604000108069040),(1709,833266548525547670),(1710,411078048925814595148352666896638757109794),(1711,12322906976431257542726),(1713,968374537145409671),(1716,8486321992267675230262),(1717,121510666248348),(1718,7969961829223346929810),(1719,1040455770549117063),(1720,1026937277300359313),(1722,75264635363083714307678358),(1723,6789226075725338370219),(1724,128655277023401),(1725,13577348635934797389872),(1727,8597223194671640666322),(1728,8892357585203820658882),(1729,10552465437457210073166),(1730,9150269686874108518416),(1731,62569069330520607659778214),(1733,131957033476281),(1734,1058466322915647630),(1735,113813010899089),(1736,38884584378153020884084269259488247942),(1738,1117024664621293736),(1739,1103483076057931942),(1742,70428415467721786926940354),(1743,96768768655499),(1744,1089972277175812262),(1745,132505177284623),(1747,8634058125027780444298),(1748,1121528814071316649),(1750,927841582420713487),(1751,1085496714558021774),(1752,19193880590),(1753,9187568539678377894089),(1754,13208386729564038815782),(1755,128106460790951),(1756,1067481766359851174),(1758,74962293200719305290121384),(1759,601694174053664785228046057536),(1760,13208337187767973437478),(1762,73148498417721920294600872),(1763,16175112368),(1764,111829881547431942942285874),(1765,8966158051953891205255),(1766,614091105974070521880817033383),(1767,101167351849095),(1768,16308191296),(1769,4746653365566915461945481910894726),(1770,16242204843),(1771,1040432130981437511),(1772,828762948898177171),(1774,4624869764775942602002249773301894),(1775,123314898239734150616121410),(1778,13355924648408021327914),(1780,7600851288121161212048),(1781,1058442681200779430),(1783,968375087236792473),(1784,13651113095330339184727),(1785,8412710712440646025373),(1789,124806650757288),(1790,74962256293718160435437736),(1791,1026919682631073959),(1792,68915929865476964466614406),(1793,134706416476340),(1794,1090003059340124272),(1795,1116992770998689846),(1797,13872496542763753201720),(1798,1094495120471548039),(1799,896317493198766215),(1800,103367622207080622914215958),(1801,1085481873164337325),(1802,23019085846),(1803,968375087236792467),(1804,1040432681274720431),(1805,114363102224523),(1807,1121529363692978356),(1809,1121521114201645228),(1810,15705260147),(1813,517963990832963606),(1814,14631010331),(1816,1950117465745121294),(1817,1292596872448065586),(1820,117657945169943),(1821,1053942371987087403),(1822,1504246261309030414),(1823,1504246261309030417),(1824,117659959230487),(1826,1035926881885814886),(1827,11437499296285676986415),(1828,1085495067438088337),(1830,3367548648892260790728930442054176270729756678),(1832,11806492730053185994799),(1833,11806492703664571342873),(1834,1396146123604934675),(1835,1819518574713471015),(1836,1121498024188764299),(1839,16711983320),(1840,8855491076861515391019),(1841,91282533493058971835424782),(1842,1441280530733006896),(1844,1630365194696540207),(1845,596757829619378413292138127536),(1846,19940793260981850140194676532354359330),(1847,828762948831068275),(1848,222109000056931),(1849,74962330121229603585056975),(1850,8117414155483744403483),(1851,10847144907794660253719),(1852,74962256293718159898493070),(1853,1914089222441812010),(1854,932341891634380939),(1856,824255500577259655),(1857,172627352502301),(1858,1085487920612253835),(1859,1751936541212762118),(1860,1085496717511090311),(1862,136905573728409),(1863,75264524655624065786445995),(1865,132506990280849),(1866,1022435325195247754),(1867,8117553796212875042955),(1869,175933739245624),(1870,132505648357469),(1871,21072592925),(1873,55617339787114704177430576),(1876,549957784193497929607120731413282958934050),(1877,14351922710002759065615),(1879,1040450275608486038),(1880,8412706208291061620930),(1881,10884029392041627942946),(1882,96768768688143),(1883,100949475365900790123339790),(1885,8744783633163631526082),(1886,616567590663134074275762970824),(1887,14942159963120948363279),(1888,119860592492571),(1889,247607957051759260403119644678),(1890,1360113478899441702),(1892,132506722099376),(1895,247613398103517356855681835014),(1897,1612380482799722566),(1898,133600864059416),(1899,129202817548312),(1900,1035937327380496551),(1905,157236001480729),(1906,1040432681274704047),(1907,8966158076143683952815),(1908,8634125661978016186537),(1909,74962293200719305290145964),(1910,584378731421040985658298343599),(1912,8892371100401084883138),(1913,73148498539319109830754438),(1914,21476286529),(1915,72846193301955953345216706),(1916,8117553796213210980506),(1917,68916741648332392160755856),(1918,16242204891),(1923,932330894974378123),(1928,16711983319),(1935,13960339651)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400873 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe124bac0dd12e9 0x8bc02443858d22 0x12624dac06d00f2 0x19e445749b78e86) (w 0x216c0a387889373 0x223a4dfc4c30856 0x2d1424b49c18cf2 0x271633c87fe9387)) (q (w 0x26e44e089c301be 0x274633c88b69387 0x4ca321c6430c29 0x1eaa099c8790682) (w 0x22d24eac3470a8a 0x19e445549d78cf2 0x1d0418186ec93b3 0x110424a8a1f1386))) (q (q (w 0x34f414b82ed0c2a 0x179c10681c70b6a 0x12bc165864d1ab2 0x1eac26189b909aa) (w 0x2d2181c9d713b2 0x265c63340b589fa 0x37c24c89c38e8a 0x1e4718873093b7)) (q (w 0x8d412b81f70b9e 0x218421a86df0fb6 0x276c447864304f2 0xed418186510b1e) (w 0x134425788ad1a8a 0x1eac2ea84c31372 0x13543ff89d713b2 0xc0e3c786791172)))) (q (q (q (w 0x104421ac0371c1d 0x9f40b68dcf0b9f 0x76c4cd49db8c86 0x1d140fb86d913e7) (w 0x28e401b84990a6a 0x60413149fb86c6 0x9fe004809304fe 0x7dc0ed81911511)) (q (w 0x27a413d801504ae 0x1b4447826904fe 0x11044e1849684f7 0x1044050827b0c2a) (w 0x276c44780df13f6 0x8d4557858f0c9a 0x216c4c28bfd18ba 0x12bc3c789d10606))) (q (q (w 0x175426189b909a2 0x1ffc4eb89d90f56 0x9ee33c88b909aa 0x1cfc15a86e70931) (w 0x16743be87790dea 0x22b409983b50a52 0xbb444780df1356 0x71c2da85c91a7a)) (q (w 0x2efc6ac8c5d0596 0x22e413d8583183e 0x135425786790ffe 0x175426189b90cb2) (w 0x27644c887ab0cb6 0x1e43bb427b93ae 0x216c2da88ad076a 0x31742f381f70fb6))))) (q (q (q (q (w 0x34f43d5825b04c2 0x8d42ea89d91172 0xa6c4c840799a7e 0x38020fbc9d90f56) (w 0x10ac78f83830382 0x1e409988790aca 0x180c33c81f71a7e 0x1344261865b0cb2)) (q (w 0x9ec323862b0a96 0x7de33c882680f3 0x1e472f89d90f55 0x9ee33c88ac84c3) (w 0x1e603c82610a4d 0x3744e082f31389 0x1334293426181d6 0x282c1f9427f80f2))) (q (q (w 0x126c3a2899702a2 0x574088848d0882 0x110470a849a8223 0x55c17c82a1091a) (w 0x4461b489c10222 0x12d429e80210761 0x155c69283fb0892 0x126c24c89450aa6)) (q (w 0x1ac439f87650e5a 0xbcc4e2895d0d5e 0x2b5c23682610222 0x18a4327856d0ca6) (w 0x10f420a84cd06d2 0x26e413d8be313a2 0xd4c57181c904fe 0x26b403c84cd06ae)))) (q (q (q (w 0x1e432d85d480f3 0x8c40244079935a 0x179c3148eba8223 0xe2c45641c98c9e) (w 0x2d605a8395075e 0x36441c580071a29 0x155c0368cbc84ff 0x1d34396897f0802)) (q (w 0x1246a283b51a52 0x48c05a81d303b6 0x27444ec88b9103e 0x15b413f867904f6) (w 0x325c32c81c91482 0x276403c84f7135a 0x2cd205ac5d513ae 0x26b405a858d0cb2))) (q (q (w 0x1e429089d700f2 0x16341ba80ca816b 0x130c64b815902ae 0x1be44e684a48197) (w 0xc0e08f898c8537 0x2440ae80f313d1 0x3c1c4f443539b1e 0x6444e08c5b01f2)) (q (w 0x110425483530092 0x28743b284e30aae 0x47c65d86ad0d5e 0x262c207806d103e) (w 0x19e44e8881f0606 0x15b42c1829b06c6 0x262c0658d6b0392 0x26b405a84c30082)))))) (q (q (q (q (q (w 0x275c4ec807909ee 0x2d603c85230baa 0x34f2065c9ff0935 0x34740e3820d0cf2) (w 0x47e21b89d7188e 0x72601880290759 0x193c32b862b023d 0x2d434884d10b1a)) (q (w 0x1e44d689d913ae 0x2d601781ae80f3 0x54208fc6910a4d 0x265c0a74303932e) (w 0x3604238851086a7 0x198427143b185b6 0x1d43f143f38612 0x11b60c485808893))) (q (q (w 0x15fa290c07702a1 0x17262ef85dd03fe 0x27b2330c07502a1 0xfdc3d4474d8782) (w 0x1dde4cb852087ef 0x380a3bccc071c79 0x1f8e5cc89070546 0xbe2333c5070ccd)) (q (w 0x1b9c71e48278546 0x254c23a498d843a 0x30ac02449ab9b62 0x394419782cb046a) (w 0x35429049c38662 0xbb46cb8652939b 0x1c1c4a886f093f7 0x26544a9814e93ff)))) (q (q (q (w 0x2242084995823a 0x281e07d8a609403 0x2f4a443c0fd110d 0x282e32b86530b1a) (w 0x38f250ac0831c79 0x34142c84a179456 0x287e12887f09433 0x26a511c11d029d)) (q (w 0x365c60f4a27838e 0x3c0804a3385da 0x6d410c4a35800e 0x940da8cd89473) (w 0x87410d80ab0096 0x265c36c8151029e 0x117c59e4a3b851a 0x2efc1068b2a947f))) (q (q (w 0x290e2e389c8841b 0x286251cca391ab9 0x28ec19841c5838a 0x53251dc7110666) (w 0x2a40a64a458d2e 0x1af2054c0d70216 0x29360a58a49932e 0x3022527ca110ec5)) (q (w 0x1c4435e4a55801e 0x296e0ed876a94b3 0x22c24a6c2471299 0x2440b64a5f9916) (w 0x32d42094a618a6a 0x29c603b87da94d3 0x31c2539c0fd13d1 0x280c2a74a778856))))) (q (q (q (q (w 0x15aa2a7ce110c32 0x10ac1064a03834a 0x29f6223863294f7 0x13a253fc1590fb5) (w 0x1d242744a83888e 0x279e29589e68e93 0x1fba542c0770fdd 0x32c45cc4a8982b6)) (q (w 0x268437c4a8b8b06 0x207c0ac8a709343 0x27c427084fd14e3 0x134c39e8a1d088e) (w 0x13442668ba304f6 0x32c42c188b7095e 0x1e432e85d50cf2 0x26e44eb89d90a2e))) (q (q (w 0xfca4f8ca250986 0xebc67a81d3025a 0x1a6450e89f107e7 0x9ec26987450e7a) (w 0x160c22388b71746 0x197465885c50baa 0x133426884af00f2 0x27644c884c31372)) (q (w 0x19e428b89d7144a 0x160c43688b689a7 0x104462e83630ada 0x148403688ad081e) (w 0x207c0ac87db168e 0x1d044cb897f10d2 0x1e406e8c8b0e8a 0x271426189b9095e)))) (q (q (q (w 0x27644c8843109aa 0x22e428b89d7144a 0x26823a0c67909a6 0x207a434c4310782) (w 0x474538486d94fe 0x4cc6a28975147a 0x26e4257886904f6 0x19e426a89c50986)) (q (w 0x1e42f884d30a72 0x27644c887410baa 0x4ce28b89d7144a 0x4cc4eb8c3515c5) (w 0x289428b80790be2 0xd8c06e851289a7 0x2840ad8411138a 0x175427b842b00f2))) (q (q (w 0x2894269858d0d22 0x145c57189d713b2 0x98401547418266 0xd842448c9902ba) (w 0x17541b1851307c6 0xe2c1d784f70d22 0x10ac4dc84d30b1a 0x275c5718c3713b2)) (q (w 0x289409980790be2 0x1b43de402b8a2e 0x32643a0802b0822 0xebc2708751132e) (w 0x17c461b842b0716 0x175403c844709ee 0x26e4269858d0d22 0x2b8c4eb89d9144a))))))) (q (q (q (q (q (q (w 0x17aa015c1330a2e 0xf8c1e9802b0b4e 0x1634348838b17fa 0x10ac5718c3709a6) (w 0x1e42f889d713b2 0xae0998a250a2e 0x207a1c5c3e3079d 0x287427181230cf2)) (q (w 0x2704075849b0e7a 0x1c0c0f4822113f6 0x11c43208cf50406 0x149c61b84f71702) (w 0x111c2f8813313ae 0x289428b80790baa 0x27045ae89c483d3 0x4ec55e849b020e))) (q (q (w 0x1d2c35486990e7e 0x129c18e8a210ea2 0x111c099881f0246 0x19e4512851700f2) (w 0xd8424381078baa 0x13dc4ec838b03d2 0x275c61b89d106d2 0x35ac015827b0be2)) (q (w 0x1e44dc81330a4e 0x33ba0f4ca250a2e 0x1cf43ca81070c2e 0x175422380eb0936) (w 0xe2e512851700f2 0xa7467a81e707bd 0x18c45c0847107c6 0x41c243864906c2)))) (q (q (q (w 0x7a41c589c1186a 0xda427b89d91ad6 0x275c2938c3713a2 0x145c09980790be2) (w 0x26e4015827b144a 0x41c61c8690820f 0x17c44eb852713b2 0x289428b813300f2)) (q (w 0x41c61c8c96820f 0x17c44eb852713b2 0x289428b813300f2 0x7a633c88b8820f) (w 0x1a442ea844713ce 0x276459a856d0b1a 0x13dc015827b1372 0x275c2938c3713a2))) (q (q (w 0x145c09980790be2 0x195a083c107144a 0x1cac39f849b04c2 0x28944e883691a4a) (w 0x1054015827b1372 0x122130c13300da 0x8d412b838b843a 0x70c6fd85c70bd2)) (q (w 0x38f41b185690312 0x1e743cc86d90e5a 0x195c5c985290bf6 0x9845cc86170c5e) (w 0x9ec0998a2500f2 0x1eac21b84150056 0x275c4ec8517020e 0xd4c398426180da))))) (q (q (q (q (w 0x111c32e85d486a7 0x289428b807904c2 0x2e424642619372 0x45c5bf82c90c92) (w 0x148c07589c1058e 0x4cc51280790be2 0x275c4ec85170f56 0x1754223849b01aa)) (q (w 0x1d942ab81890cba 0xda4692872b0e7e 0x9842b6858313a2 0x26e4512807900da) (w 0x41c20a802b04f6 0x19e43ed42618a2e 0x1bd43ca85fe879f 0x9c424d87450e7a))) (q (q (w 0x289428b807901d6 0x36bc69c43df8266 0x194c2f2862f1b8a 0x11c626c8657120e) (w 0x2e008800b1bb9 0x265c6d844899b5e 0x1240fb8e3d0e62 0x136423882ed0912)) (q (w 0x9ec2f883df1382 0x27643d584150056 0x984083843d13ae 0x19742ea84470266) (w 0x289428b80791372 0x8d40fb8a0887bf 0x17ec2f480490f3a 0x16940c481c30912)))) (q (q (q (w 0x15a430b862f0a52 0x160c5cc8b93120e 0xf7c1b1836913a2 0x98432e85d5088e) (w 0x26e40998a2500f2 0x10dc21e802b04f6 0x276428b81070f56 0x21e44e8426193ae)) (q (w 0x289428b836306d2 0xf7e015827b1372 0x270417985191389 0x7a44dc852b0992) (w 0x1cac3b28731132e 0x98429c83df1c7a 0x9ec51280790be2 0xac28b843d03ee))) (q (q (w 0x4020fbc107082a 0x261c17982c90d56 0x9a413881891382 0x1e543b285fd0ab2) (w 0xf7c21887290e56 0x185c61a81e90a56 0x1eac099864f08fe 0x27440fb804913ae)) (q (w 0x17c41308539099e 0xac083843700f2 0x11c628b8a2513b2 0x2c12b8ce11949) (w 0x35e42388e3d00da 0x1241ef841504f6 0x14e426789d103ee 0x10dc03c85f104c2)))))) (q (q (q (q (q (w 0x4cc327862f0056 0x145c08387ab144a 0x357a0fbc9d713b2 0x7dc2ea844717e6) (w 0x26e4099864f0c2e 0x14ac1ef841504f6 0x17c429c84cf13a2 0x27640158107086e)) (q (w 0x145c03c826103d2 0x1cbc71f41f7944a 0x11c62b685530ed2 0xf3c20a827b03ee) (w 0x274429583df087a 0x10dc2f88539099e 0x7a44ec802b020e 0x289428b807904c2))) (q (q (w 0x7dc238865683ef 0xf7c26789d10a56 0x1054015827b0266 0x10f41e789d9086e) (w 0x1e42f88539020e 0x9840f48a250a2e 0x114471280788057 0xac4eb89d90f56)) (q (w 0x2ecc2cb8517144a 0x10ac03c85f11872 0x289401589d90a2e 0x1dc1e741078266) (w 0x145c215827b087a 0x28741f984e883ef 0x36c409686ad13c6 0x2d5408381e903ee)))) (q (q (q (w 0x1104228847f0baa 0x1e42f88c391766 0x10ac51281330056 0x275c4ec85170f56) (w 0x1dc50b8520820f 0x12a425280d506c6 0x1e42f881070fc6 0x105451281330056)) (q (w 0x10ac13d843d079e 0x19e44f441078a2e 0x149c61b83851316 0x275c03c85f11872) (w 0x2894099851713b2 0x1940f4c1070056 0x30d42c78a0705da 0x30dc1c2829b039a))) (q (q (w 0x11f4254810f02ba 0x326429384870ca6 0xac61c89d7020e 0x289409980790be2) (w 0xeaa032c9d90a2e 0x3964024806b04ba 0x270417c80690302 0xb2c0e6815d00ca)) (q (w 0x12a432980d5021e 0x32641ad847d090e 0x30d42c7856d13a2 0x30dc1c2829b06c6) (w 0xac61c89d713b2 0x145c51280790be2 0x19609981070a4e 0x1a605082f502b9))))) (q (q (q (q (w 0x1a400a82570129 0x28c40ae40698142 0x2843298631054a 0x28401f81e900d2) (w 0xec41b08663081e 0x262c64c869100ca 0x163c4ec8c37070a 0x275c0838527186a)) (q (w 0x1e42f8802b1872 0xfe28b8a250266 0x12a40c0810f1879 0x244234815d04c6) (w 0x103c050803f001e 0x1941b083b10cc6 0x1a4461a83850b1e 0x41c2938c99186e))) (q (q (w 0x17c4099802b1872 0x28944ec89d700f2 0x2efc5d0402b8a2e 0xfe2138ab906c2) (w 0x2a0a032c22b0091 0x160c4ab4069875e 0x1ffc06f888e80d7 0x41e09684e880f3)) (q (w 0x1d4a099c6d10805 0x24b44518cdd0c9a 0x12bc70a8496839b 0x56c3ff41e9888e) (w 0x2ee05d89e883ef 0x231a130c7530091 0xd4c1fe427b85b6 0xa960a1849a8537)))) (q (q (q (w 0x36c217cc9571725 0xff21a9c12d0e92 0x13dc3968527082a 0xed40a783ed0d62) (w 0xf3e3998c288757 0x1cca1efc06d1959 0x296419743ed8056 0x17f43cb875687e7)) (q (w 0x100e537867287fb 0x22b2238c1e30e05 0x29bc31e44a7975a 0x2012264c673079e) (w 0x291437944cf82ae 0xefc36681de89a7 0x13a40fa804f07ae 0x1d3c1858307026a))) (q (q (w 0x18043ce879b0d32 0x1d0c24d430b825a 0xf5e5278668877f 0x20c04e8697029d) (w 0x144e67b876289c7 0x13e427483bb0e29 0xdac1b28a1d09f6 0xed4425876310ba)) (q (w 0x150c29e87a686cb 0x58c0b385a286d7 0xdac19c83648777 0x2b141dd84471096) (w 0x17aa1b2c3b50ec6 0x1bb4339436b885e 0x193c41386568777 0x148e56c86728a2f)))))))) (q (q (q (q (q (q (q (w 0xf5e2db867707ad 0x2d611780b50455 0x15f2090c6170241 0x1cbc04e41bd837a) (w 0x169639987a48afb 0x13a21ddc3b50775 0x293c33645c7876a 0x874730821e8bab)) (q (w 0xac4d388b08bf7 0x7c0eb8a928bff 0x1dec0a78309008e 0x1d8c4f1809d0d2e) (w 0x1c1c3d28b308c7b 0x106420b871c8c83 0x1aa64db809c882f 0x9441a846cd86d2))) (q (q (w 0x7ec1488a928ddb 0x2a408581bb003a 0x760a8810d0666 0x1ee2054c3150ba9) (w 0x93428f410b8c32 0x436198832f0492 0xe120ddc2c91145 0x24ca0fdcb790986)) (q (w 0x44c01e42918cba 0x10440e1809f0052 0xddc32b83ad0ad2 0xcba014c4d10b12) (w 0x21c133401d803a 0x1d6201ecd9f0466 0x1d8a04fc0fb01fa 0xd8c65341138056)))) (q (q (q (w 0xeb627e88308387 0x244228fc5230b45 0x91410c4523825a 0x17564f28e9e8433) (w 0x272379c2710f8e 0x167446b46778cee 0xfa381c33b067e 0x11dc313403f8b8a)) (q (w 0x1ed418a80a90cd2 0x3b0c0a746278e66 0x39c16682cf0622 0x1a9c1e78577132e) (w 0x1a2238ac02b0d7a 0x50c5dd8307061e 0x1c2c74384da8e53 0x1a643c987290ef6))) (q (q (w 0x20426dc02b0d7a 0x1c5418882cf00fa 0x1ccc38383310666 0x56c3f843338056) (w 0x1ca606d89768e2b 0x206a395c1a51149 0x56c3f2473185a2 0x9444ad8bc48e7b)) (q (w 0x1d2e4a38a6c8e83 0xff23a8c25710c1 0x74430643fd8a56 0x23bc6e488e68c1b) (w 0x1da647488f511e2 0x22ba3c9ca1d0225 0x2723ccc8bd14be 0x240444547b98056))))) (q (q (q (q (w 0x15da40dc939117a 0xac45d882795ca 0x194c23f84689097 0x354353485d9902) (w 0x21e606e815090d3 0x1a9a463ca491b61 0xed414d495781ba 0x23b446183608537)) (q (w 0x179a4bac439085a 0xc0a749878f56 0x28341064003825a 0x107471e49a18306) (w 0xbb43158c1e934f 0x18ac321844a936f 0x195a225c2ed04f2 0x2372321c2f309aa))) (q (q (w 0x12143d549b980d6 0x371c60f89071656 0x271675f86a69383 0x26e44e0891f02e6) (w 0x59411a8049048a 0xcac14381b90596 0x3aac3bd49d181ba 0x74c58e49d78d4e)) (q (w 0x8d40ac822d103a 0xc8c4eb8895011e 0x2dc424c422d81ba 0x10b420883630abe) (w 0x275c44a808f045a 0x270445182510fb2 0x3b9444d88930d12 0xb2c0b2823513a2)))) (q (q (q (w 0xcac19182870372 0x8b606e82d10652 0x3b940b989c50091 0x8d411688a7124e) (w 0xa1c0dc82cb02ca 0xb4417080dd0646 0x2704451422d8656 0x12477288a71126)) (q (w 0xb44116824b046e 0x8b6165823505c2 0xcae1c783930bb1 0x2e8a2ecc0df0931) (w 0x195a1bcc13706f2 0x19645bf49c19322 0x274630b83d6938b 0x66e69c819b195d))) (q (q (w 0x275e1a083430825 0x276620983e10821 0x2e6a2eac5d50de1 0x11224f3ca631db2) (w 0x1bea224c0751b0a 0x12b24d4c77b1352 0x10b43ed44ad81f6 0x22dc1fe88bc93e3)) (q (w 0x17b21fec02b1172 0x15245e64a098b1e 0x118c22e8100941b 0x28065008a3688c7) (w 0x21c250bc19f13cd 0x1094014487186b6 0x10ce21989748053 0xfc21acc359188d)))))) (q (q (q (q (q (w 0x19e423a43f18012 0x25d633f8e5088eb 0x2682510c01314a9 0x13f41ca49a180d6) (w 0x28960358a8a872b 0x2cd23a5cdc70e95 0x51c0d64a31828e 0x28de16d8b72835b)) (q (w 0x367251ece5f1869 0xd5c75e4a4585b6 0xa562158294949f 0x12e2355c0bf0d55) (w 0x19d42a744b986aa 0x2e0c3800a8a9f 0x142a0c3c6791355 0x314254450b82c6))) (q (q (w 0x282e1a28a0a9357 0x31e20dec53f0379 0x1c5004a558cf2 0x19fe33f89c29403) (w 0x2cf21dbce5f076d 0xac28e43818702 0xb6e16d83848a3b 0x276a1bcc00d06f1)) (q (w 0xac19843859e3e 0x5444a887071387 0x252e33d894a93b7 0x293a4b6c02b12d9) (w 0xd7425c4a4f86be 0x26060c089808973 0x2a2085c6750215 0xdfc1c040a98cf2)))) (q (q (q (w 0x266601589988703 0x1d4121895b029d 0x6f611b81bc92b7 0x129252cc23517c1) (w 0xc6c66946098c12 0x297e1038a648637 0x298e0c18e13078d 0x2022532c4470711)) (q (w 0x37542b54a6d81ba 0x2a2e16883f294e3 0x2a3640480db1131 0x67665981cb0339) (w 0x2d22e3c12d0b8d 0x7045c54a8f83c6 0x4e602b81389523 0x25a54ac7291009))) (q (q (w 0x22c254bc009001e 0x2742bb869712ba 0x22ec169893a9533 0x4b444b4a9d9146) (w 0x2a8e16984749543 0x26cc3be4aab922a 0x23a454a88949367 0x2abe388867e952b)) (q (w 0x1f6a559c7071ca5 0xac45888ad0a2a 0x2b0e04188f28a2b 0x502564c0f3018d) (w 0x1d42028c0510272 0x2984119413984b6 0x29860ab881e8ea3 0x3c466781e70ea1))))) (q (q (q (q (w 0x1d4666e8e19034a 0x1c841a6800106e5 0x13a4645849b096a 0x13e427d8a1d0e7e) (w 0x25741c486ad0d5e 0x13042934001825a 0x27f424d434d835a 0x1f2c2934373856e)) (q (w 0x21c45128cb10052 0x23ca1c4c5830856 0x251c43247219aaa 0x132c25444838906) (w 0x219612d8a088f97 0xf24fec56d1da5 0x7cc285403d83ce 0xc1c182804b1413))) (q (q (w 0x2ae46ab89de944b 0xf7438c4acb86ea 0x47e4df811e8e33 0x118409e878f0dc1) (w 0x30da370cc5b04fa 0x210a241c5830906 0x1d8c55087b5143a 0x3a32566c12d0e66)) (q (w 0xb2c1f94ad385e6 0x1c443778b2495ab 0x1b2445d46ef8d7a 0x323c45f4ad79066) (w 0x2b6e01588bb116e 0x21bc47185b9126d 0x14fc2b785730ae2 0x34c22b9c5df0bba)))) (q (q (q (w 0x135448345b98b6e 0x2b860ed88968bbb 0x2022573c1590fc9 0x4b444c4aed92ba) (w 0xac0e88a3a95df 0x22ec433891f11b6 0x22b428c87fe95e7 0x24cc6e4892c95eb)) (q (w 0x2bee48189391222 0x27b4208805b0f51 0xdc42a94afd9316 0x2bfe170881e86e3) (w 0x1fd2582c65b0081 0x17c461c4aff95fe 0x304c7628688960f 0x3952584c2cd059e))) (q (q (w 0x6d42aa40e581ca 0xfac5954b0b837e 0xd6c01f4b0d9392 0xc4c55a8b22807f) (w 0x2c466b488a0956b 0x27a258ac02b0d79 0x34f2079c0f301ee 0x10ac0e84b1785d6)) (q (w 0x8c2590c42d163b 0x2344d84b319b9a 0xd45bf4b3393d2 0x2ccc59cc037166b) (w 0x56440f4b3393d2 0x374259dc7ff1dc6 0x165c65680491332 0x104401a86e90592))))))) (q (q (q (q (q (q (w 0x285a374c08d085a 0x10b453a86e90346 0x1ba64f48b33011a 0x21a24ccccc90091) (w 0xc6476148698056 0xb24134887f14b6 0x26bc11f88690472 0x210445488b300ea)) (q (w 0xac33989ef0036 0x2c744f343199172 0x6240d4819f111a 0xac10881db0632) (w 0x27a44cc88b90fb6 0xebc59c8412833f 0x196445e844709d2 0x4b4015809d0e9e))) (q (q (w 0xbc4e243199162 0x67c32e8319005a 0x100c2ef419f93d2 0x22bc374819e8633) (w 0x1ba603a8a3a833f 0x1ba24ccc8df0fe2 0x37c447d46e98486 0x150c29e89091246)) (q (w 0x203c0ab882e91f7 0x279e03a87ee938b 0x2d9250bcae5079d 0x1ba435e43e387c6) (w 0x2cce11a8350963b 0x2bda1f1c3e907c5 0x219c64d8c131d0e 0x2ce640988db123e)))) (q (q (q (w 0xf3c34b8711048a 0x6c01587b90d7a 0x2bdc4094b3f8092 0x2ce42bb4b418a46) (w 0x2ce635e87111202 0x11d25a1c58318fd 0x196c77e4b458596 0xe046664b4798fa)) (q (w 0x6a40038e95184a 0xc34413438198fa 0xb1413c80d10282 0x27dc0cf802b1aea) (w 0xf8c2668b470702 0x1c5a18d8b02ba 0x2ac43238ad30012 0x264443d8b6507ce))) (q (q (w 0x3463f85470352 0x3443d8a75005a 0x2ab2068cc7f0a8e 0x285a1f1c52707c6) (w 0x194c20982cb0126 0x4dc20f862907a6 0x350c06883e3085a 0xe0c0d4802b001a)) (q (w 0x240cf8c7f0a8e 0x2d0c5a38381000e 0xf8e46a891081a3 0x15b40248ae50632) (w 0x78c4fd800a87cf 0x162c0d480930a6a 0x34429c8c7f0a8e 0x21ec21683e718fa))))) (q (q (q (q (w 0x31fc2a3802b001a 0xe040038009033e 0x6a620a8b43168e 0x572142c2850d79) (w 0x32641c0c48715a6 0x2ac41b089910a4e 0x34429c81a918c2 0x31fc63e85890a8e)) (q (w 0xb0a068c00d0706 0x3a3430382f301ea 0x181a0d4c00905e6 0x4dc2e743838012) (w 0xbc16243e7801a 0x152c1c183e7005a 0x72477d402f8c52 0x9fa0e4c00d011a))) (q (q (w 0x9fe00680071b4e 0x192429381c906f2 0x18a409b802f0c96 0x6a4068800d0a96) (w 0x72662e8b3e805f 0x10d43268cad0596 0x10445b28527006e 0x6a4068837904fe)) (q (w 0x2401d8007033e 0x72201bc00d026e 0x2d941c282cb0c9a 0x3442688ba30f1e) (w 0xec003819f0352 0x3409b8009005e 0x2cfa0e4c0370126 0x5741658c970b1a)))) (q (q (q (w 0x72432785270ca6 0x4dc01b808d0126 0x240cf81a9001a 0xde017803b000e) (w 0x30c5b7865907a5 0xdc1ab835b099a 0xbe01780d1000e 0x11d401bc95312b9)) (q (w 0x242c06e82cb011b 0x6a4017880d14d6 0xec0038009033e 0x249406e81e8805f) (w 0x7264068e5f1216 0x1a5c716815912bd 0x7a601587b90ef6 0x1a1c65685b116d9))) (q (q (w 0x1c04981a30a6a 0x7a606a81e884ff 0x16d42668e9d0151 0xd644c285eb1746) (w 0x30fc59c82351642 0x1a5c00d800d062a 0xac35e87110f72 0x67c01d81c901a2)) (q (w 0x1240d480070012 0x221a017c02f04fe 0xbe01781a98986 0x72611a8e8115c9) (w 0x1c0048285033d 0x2d9213fc1a90056 0x72142c02f09de 0xb2c06e8af70252)))))) (q (q (q (q (q (w 0x21644668a6b101a 0x2fd44c8401d8a76 0x149c25784d5003a 0x1a5c351803b050a) (w 0x67c35e8711013a 0xbc00680070012 0x760d4802b01a2 0x10b40e4809315c9)) (q (w 0x6a40cf827f003a 0x4fa00ec0070012 0x26fc5718bf50a06 0xbc00e8e890856) (w 0x36068800d0352 0x243200ec02d1549 0x1c664402f91aa 0x4fe237844e81a3))) (q (q (w 0x6a645e869f103d 0x2c4a0e4c8890091 0x3e466e427f82fa 0x15940e78594850b) (w 0xe0e18a83f286f3 0x3aa21c2c0f50d0d 0x1bb440f43e7850e 0x207a266c15b0fa2)) (q (w 0x19ec2668aff0706 0x3afc73844cd906e 0x13460ed89af1336 0x1afc75f83ef0a5d) (w 0x8ec120868902e6 0x8ee0ed8e6909a2 0xaac44d88910c79 0x9341438163015a)))) (q (q (q (w 0xfcc44b86fb0ef6 0x90633c831506a2 0x22e21f7c41516f1 0x2752268c7ed04a2) (w 0x1824606453597c6 0x211c58c83610736 0x30b45e88b9906c2 0x160c0358dc7161a)) (q (w 0x37fc6fd8d0e8737 0x31440198bae8b17 0x314a019cce919d6 0x102c57e82bf12d6) (w 0x2f5a15fc04106fe 0x10415f8ab9128e 0x163c63286568b9f 0x10dc2298a368b1f))) (q (q (w 0x28da303c4c30f56 0x36c4ae42a98552 0x191e5db87ce8c13 0xaee2298d7f0575) (w 0x29c41c380091669 0x1bdc71e46499baa 0x349a112c06d044a 0x3794431464b8e4e)) (q (w 0x189a33cc16302ce 0x31042fa86278f42 0x16dc688859f0f22 0x1af434c87d515b2) (w 0x189a351c31507ae 0xb3423a46279882 0x1c9e35e87110def 0x2af474f812d0a01))))) (q (q (q (q (w 0x3104313875504e2 0xf6c18a86bd0d32 0x176a280c7270152 0x1e4435185f50f3e) (w 0x2b645378d110b3e 0x11dc35e86990faa 0x2a41ed831507ae 0xe5c5f747278b6e)) (q (w 0x176c16783db0e4e 0x1f5453787b10402 0xf5c23b86bd0e22 0xe5e2db80a9062a) (w 0x125447b8e730075 0x1cbc2cd85f307f6 0x12621edc5f10e86 0x11343458e3d003e))) (q (q (w 0x2ca426e80b3077a 0x15c449883db0c02 0x21bc38e83930732 0x1d0c397892711c6) (w 0x1e543ea8ad9013a 0x11dc2e881ef0ec6 0x16dc054831507ae 0x2ce39c872503ba)) (q (w 0xd2c60e852b0afd 0x1f5456c85d70166 0x16dc3138c410152 0x92c0b985d103de) (w 0x2ce493824f10de 0x14e4059850108ad 0x189c2f88271157a 0x238c43783970d46)))) (q (q (q (w 0x7bc35e8699124e 0xc541eb84770ba2 0x1bdc49b85b70152 0x17440f786bd0e22) (w 0x5340388e868167 0x287c45e41ef82a2 0x326c761434b82b2 0x9345e280d9072f)) (q (w 0x5643f886b90492 0x1a5c49188df10d6 0x26b435e8711013a 0x24bc06e86cc8733) (w 0x2de459584af120a 0x20540ae843d0a4e 0x20d459282e1127a 0x8d449c84f70732))) (q (q (w 0x20544d686bd0e22 0x1ebc16a8a048733 0x1b9c15a43db81b6 0x140619480b089bb) (w 0x1af43888c3f1179 0x1974489457f8056 0xb5c18f83f28baf 0x20d408d86811826)) (q (w 0x53c06b80d902b2 0x265c0418b491476 0x237c49186e90fe2 0x205401586bd10d6) (w 0xb1a08dc88b117a 0x2cac5ec811f03d2 0x24f400685ed06b2 0xb2c17088a5046a))))))))) (q (q (q (q (q (q (q (q (w 0xcbc729881b0aee 0x10b438888e1124a 0x1ba43f8811b11ea 0x1af443588df1246) (w 0x222c45e88150056 0x46c0ac8a508237 0x21ac35e86e90fe2 0xac445892311be)) (q (w 0x90c38a411b917a 0x7a608d88bd1116 0x248c435815b1331 0x46c45e802b1116) (w 0x55c41a411b83d2 0xac08d86bc83d3 0x1dec05784e88237 0x49e04e874f024e))) (q (q (w 0x34fa18fc3311179 0x3b9445246278442 0x8d416582d30d47 0x26b408d835107e6) (w 0x74c44b46e7862a 0x47418e811b045e 0x15fa374c9ad106a 0x1ba637486f7846a)) (q (w 0x1ba40368a491445 0xc7a374c835135a 0x12dc2ec431f846a 0x175e09685d68bb3) (w 0x7c03780d71525 0x53c0a68c9b0492 0x55c0ac88150fe2 0x248c46f886b0dd2)))) (q (q (q (w 0x1c1c19781b9135a 0xc24380897b0d2e 0x26b445e8c95062a 0x1c560bd8ee8865f) (w 0xcba392c2f30585 0xa5c507432f83a6 0x104c0308a688e4f 0xf5c14783f28eab)) (q (w 0x3a3a3cfcc410642 0x36dc20847a18b06 0x158a3d7c5ed0462 0x206e5958583080e) (w 0x2052413c9cd0955 0xb4c17088a5050a 0x241a142c2cb0236 0xb2c142893d0986))) (q (q (w 0x211e03b8186850b 0x7060e581c10ad1 0x1a8a435c41f18c1 0x15b44b082cb05aa) (w 0x130c40a89bd127a 0x249425784c5078e 0x24144d686f711c2 0x26d471e42d58236)) (q (w 0x19cc10383630e5a 0x1bdc29c8a870ac6 0x211a351c8f5135a 0x197448988bd050a) (w 0x10f43f88ae311ea 0xa1648282d50a4e 0xd6c57185e10d45 0x10f43f884151b02))))) (q (q (q (q (w 0x249447082d50a4e 0x1b9c45e4285850a 0x1bdc14289c9127a 0x2ee464b86e8850b) (w 0x24941428ef10e96 0xa1637b890511c2 0xa1449c834b06a1 0x15fa142c8bd0dd2)) (q (w 0x30fa16ac6e90696 0x22f432e8913006e 0x55c40a828501ba 0x1cac11540378dd2) (w 0x55c40a832f040a 0xdc11a83150056 0x175c37488bd0236 0xcbe0158a8a806f))) (q (q (w 0x1bc40f445d7914a 0x274449c41e992a2 0xb4c49e85dd1d1a 0x7a438384750596) (w 0x229407585d7102a 0xc5401b8935050a 0x7a456a8ee483d3 0x7a6015811b062a)) (q (w 0x1dec1f982ff0e15 0x7a445e45d78056 0x29440ab810083d3 0x15ac66e8435017a) (w 0x123c08d81a50582 0xb2c2bb8539050a 0x8d445e8037079e 0x294201bc02b03d2)))) (q (q (q (w 0x2294168881502ae 0x8d42bb83cf006e 0xde45e802b03d2 0x23844928c9714a1) (w 0x19b418f8bf683d3 0x7a601584f703d2 0x2052142c2d51271 0x55c39983151566)) (q (w 0xb564d686e9117a 0xe0a1a5c34b1069 0x10d645e83838056 0x19b442d839911e9) (w 0xca42f585b507ca 0x174445e8037046a 0x1ccc3da843509aa 0x24944c884c30056))) (q (q (w 0x22f41a8828511c2 0x20540ab86e88733 0xa1425788bd0c82 0xac3998399127a) (w 0xd8c41342858a4a 0x26d46928e3d120a 0x6e4124850103a6 0xc541a88475063e)) (q (w 0x10ac21e88f50fe2 0xdc4978923082a 0x1ccc3838285117a 0x1cbc35e8699132e) (w 0xde16a802b013a 0x1ba423a81570f6d 0xac3998707117a 0x1c1c0f48c39127a)))))) (q (q (q (q (q (w 0x22f401587330f6a 0xde14280370a4e 0x8bc0368a230695 0x93c23a850103a6) (w 0x248c2bf82350496 0x19dc34b88bd0236 0x1af434c87330e0e 0xb5401580371272)) (q (w 0x2ee02b80ba806f 0xa8451a866700a1 0x22d445582eb0532 0x46e70c8a0f034a) (w 0x349c0f4c56d0449 0x34f412b88bb083a 0x1cb43c0881f0236 0x278c50e8a1114de))) (q (q (w 0x4b40a586ad0d62 0x196401b865d1162 0x24404388ad0fb6 0x352406a802b13d2) (w 0x8ac11a806d1c32 0x46e5078a4b034a 0x4d4104820b1071 0xbb450e80150352)) (q (w 0x153c0a588bf0d5a 0x294c01b88b1025a 0xb2c45a86590cba 0x1e640968a28826b) (w 0x4d43ff41a99162 0x3ec07880b7115e 0x352403680bb0236 0x38640d28a4b0456)))) (q (q (q (w 0x205bca0f01aa 0x294c01b88b107ea 0x22a432c865d0c92 0x3542cb854d1166) (w 0x22ac0d28671115e 0x79c4f480f10ffe 0x2582000ca0f016e 0x15b471188bf096e)) (q (w 0x15a42b587ff115e 0xb407a8d631a9e 0xb2c0008007006a 0x6940158a0f1c32) (w 0x67c32489828003 0x2de0d28b7f13d2 0x73c1188993148d 0x2f46d082fb1522))) (q (q (w 0x41400081a504ee 0x2dfc51a80b68177 0x41445781a50176 0x15f44d340b78c6a) (w 0x1cb40f485de8177 0x107439986730f0e 0x3740d440bd846a 0x34f46a7806d0cba)) (q (w 0x3c13b8da105e2 0x22fc4578001034a 0x19942fe411b816e 0x1a643ca85db060a) (w 0x1ccc35e87630f0e 0x15ac0e9856d0a52 0x27a401a89830ad2 0x3b9445d803d046a))))) (q (q (q (q (w 0x5f40c082ed1466 0x22fc08d828316fe 0x9a40d2802b016e 0x4d205bc0370002) (w 0x353c115806d01ba 0x3c06080b903c6 0x31146d082831a7a 0x12bc25b88bf13f6)) (q (w 0x22bc00081a5016e 0x22c4223830a816f 0x14a43ed80bd0cba 0x22ec1bc8a4b04aa) (w 0x4e45cf8d3d05e6 0x22d401582771b42 0x41348597034a 0x2e643a8a27006e))) (q (q (w 0x18642fe87770f39 0xe1c3ed88bf0a52 0x1d4412e8a33115a 0x60417580d5007a) (w 0x2e41418b7f02da 0x9a40d288ab144e 0xe1401b88af0002 0x2e643a80b70ffe)) (q (w 0x8ac14b82ef08e1 0x2dc3ff80b91dca 0x21d400081a5116a 0x35bc0e78dbe816f) (w 0x2e60d28ee50456 0xa0c2738d8b1355 0x3060c082571b42 0xf402d85e30b65)))) (q (q (q (w 0x304430827702f2 0x22d44558753034e 0x19645138001034a 0x186471940c19496) (w 0xf451988bf02a2 0x2dfc6e780d5199e 0x22ac4308277052e 0x413481a5116a)) (q (w 0xf60368659006e 0x31459e80bd1159 0xa0c45d87db09ce 0x60412b82551b42) (w 0x292c0608529007a 0x289c00081a50056 0x29cc5bf403d8cb2 0xf40f38b9f04ee))) (q (q (w 0x40d288b5144e 0x16bc5c7403d8cb2 0x8ac14b81e310c2 0x196405b803d1dca) (w 0x21d40d288b50002 0x280c20385ea8003 0xf677281a506f2 0x19cc39681531c79)) (q (w 0xac1bc803d115a 0x1b45018363034a 0x21d477280010a72 0x10043608d40807b) (w 0x22e40d288ad070e 0x21d450183630002 0x33a443c88ae816f 0x19cc4cb872d016e))))))) (q (q (q (q (q (q (w 0xbcc32687ff0d7a 0x1d4c0d2802b007a 0x429c8d0700da 0x7b40bb88751dca) (w 0x88c02c8d071b72 0x429c81a51156 0x27d44fd403d90ea 0x27ea05bca03034a)) (q (w 0x33a445786a9095e 0x280c1b1802b016e 0x21d40d280010a72 0x1ae445640b781aa) (w 0x9742f287db081e 0x2dfc06a80b70b2a 0x32b45cf800f00c2 0xac1be803d0462))) (q (q (w 0x14e43a981a5116a 0x2c3a01ec8750002 0x2de0f6817701e2 0x1b405ec02b0d4d) (w 0x269a078c0d50183 0x3c4525411b8c96 0x22ba09ac875007a 0x46c4568ce912ae)) (q (w 0xde43ed82f30ffe 0x34f409c82551176 0x4d466e8a0f052e 0x8ac0ce806d046a) (w 0x15b41b1803d1496 0xac29c87531406 0x443a81a5116a 0x9f44348a0e807b)))) (q (q (q (w 0xf4049809113d2 0x375c24c409390ea 0x14443e881e8237 0x28d432d8b051162) (w 0x4414c82a105d6 0x2a5c04b8d9f04ae 0x14601688ad116a 0xa5c09c860f0171)) (q (w 0x22d40e78051141e 0xf404980011172 0x3602028c875034a 0x27d42518b05091a) (w 0xa841758a0f146a 0x95c00882790546 0xc404b86c51b3e 0x22d44558051148e))) (q (q (w 0x24c43a81a5007a 0x3b9413c81388063 0x22d401880519c32 0x27a2018c03d10ea) (w 0x21d40d28d9f1b96 0x100c6934097807a 0x1f6c45d802b0ada 0x291c1b180ba8173)) (q (w 0x21d401582350172 0x24c45680311176 0x24c54b80970fb6 0x6840e38ee68063) (w 0x292c101803d04ce 0x21d40d280310462 0x1c58081008127 0x1d8204bc061001e))))) (q (q (q (q (w 0x350428f40b9960a 0x2e41c385290cb6 0x1740298097115a 0x74c45c802b000e) (w 0xbac00082a10532 0x9e450788b500a2 0x80c049825b1a7a 0x69401882311496)) (q (w 0xc46568875007a 0xc60008875034a 0x2c5a029c0771159 0x183c0d04093838e) (w 0x4040498e191b7e 0x3c00382310406 0x292c0d2803d07be 0x443a803100da))) (q (q (w 0x283c5488dbe8173 0x6941188a4b007a 0xf7c00380b910ea 0x694018806d0002) (w 0xdfc02940b990ea 0x1b411881cb148e 0x25c02940bb834a 0x9e43508a0f0ce2)) (q (w 0x80c05c80bb1a7a 0xc40368a4b0462 0x21d40d288ab0fb6 0x26cc6f24031807a) (w 0x196c58088b1115a 0x21c52581d300c2 0x35400088b91d2a 0x6941bc8529141e)))) (q (q (q (w 0xf413c8e1905da 0x97412a82591a7a 0x46a029c03110ea 0x12dc04e89610e86) (w 0x1ffc45f8053115e 0x354165809305da 0x34f413c8a0f1c32 0x21d4015825504b2)) (q (w 0x1df2029c031007a 0x22ec2db859f0606 0x2dc1768a0d1392 0x1b40e98ee51172) (w 0x14a450780d50002 0x27a413e8671070e 0x22ac1158d9f007a 0x22c0d28231011e))) (q (q (w 0x35e443a803100a6 0x21d400080531dca 0xc6378881e8003 0x1eb2029c20f064d) (w 0xda043c8170c32 0x21e043808b8cb2 0x12bc1e189ed101e 0x130c4068803078e)) (q (w 0x3443b34093900a 0x4cc10986e10092 0x5cc38b838f14ba 0xa3c31181b903e6) (w 0x252c22b85db0b42 0x1fdc2b785b70f5a 0xf54257880b1002 0x2b644bf87330f0e)))))) (q (q (q (q (q (w 0x205c40886750ce6 0x20141e283af0986 0x25e4068803078e 0xf9404b81ad1025) (w 0x4dc1e384c10986 0x12ec4068803100a 0x36c44044097901e 0x4dc207806d0cb6)) (q (w 0x12ec4068803100a 0x205c33a86bd132e 0x2e2204bc0970986 0x19ec339897f1092) (w 0x20344018805026e 0x27626188170976 0x167c14681f50f81 0x1ed456c863f0cd2))) (q (q (w 0x1ccc339846f0f4a 0x19d436b810b0f4e 0x1fdc0d685b50c32 0x14ac40b83d51002) (w 0x84c03240b7901e 0x6241c78573046a 0x2e242ce81d303f2 0x2b641b8851f0aaa)) (q (w 0x186c1d7878712fe 0x27439986730c3a 0x204c33d856f0f5a 0x25c01b852b016e) (w 0x12bc247880b101e 0xf5426188170982 0x200c4028137078e 0x19640884bb101a)))) (q (q (q (w 0x39ac11a83510ffd 0x4dc03289ed0782 0x200c1e388050976 0x14a45944097901a) (w 0x2b6404b8813044e 0xdfc40884c30ce6 0x4dc03289ed075e 0x203440188050976)) (q (w 0x19433a881680cb 0x12e414a40658986 0x25c0498812812f 0x4dc03283c313da) (w 0x200c1e384c3100a 0x21a032c4bb101a 0x21e261880f095e 0x1eac25c85c50699))) (q (q (w 0xf1c26180871026 0x21e25d880d1006 0x186433a85a50c7d 0x205c2578659006e) (w 0xf1c438856d0986 0xf62049c80d1006 0x15ec34484450d7e 0x1ffa04bc61903fe)) (q (w 0x42c27c871d0642 0x20043fb828d012e 0x19ec3ab87971016 0xf9a04bc579037e) (w 0x13e42e0857b0e2e 0x1fdc04b866b0cd2 0x1ed430c880b1002 0x19ec3ab87970e66))))) (q (q (q (q (w 0x18fc76b8579037e 0x186436b87330f4a 0xf1c1ea84af006e 0x15342cb880d1006) (w 0x130c40b867b010e 0x21e32c80931026 0x15b440985b5130d 0x203431f83d70cd2)) (q (w 0x196c01b40939006 0x12bc0498619012f 0x1e9426188170976 0x21c40887330f6a) (w 0x24c18a87fe8127 0x24e26188170cea 0x19cc1b1872d1abd 0x174433d841d1312))) (q (q (w 0x2de0ac87ce813b 0x76c1ca871f0fea 0x19d4043881100ca 0x2e618a84c3102e) (w 0x1e2c09187c309c9 0x14205dc31509fa 0x4b412088470596 0x12405d87f5016e)) (q (w 0xed432f87ff0172 0x204403280931012 0x130c40b8675010e 0x203440184bb0f56) (w 0x27456c85928237 0x5643e786750ce6 0x204c2db878b0fea 0x20241da86750236)))) (q (q (q (w 0x205c260880d0126 0x19404388110986 0x27630c83d68127 0x1c746bd8c410ffd) (w 0x10643c3828f0c46 0x115c39989610f5a 0x202c40087f70b6e 0x200c1e383d5095e)) (q (w 0x21c0328811101a 0x130c40b856f0cf6 0x1964098093101e 0x1f0418a846f0cd5) (w 0x17f4138826d05ca 0x1e5c31f831b1616 0x1e9c3d287b50eca 0x1b5c30c87330eae))) (q (q (w 0x1fdc01b852b0cea 0x203c1ea880b1002 0x1c542f6411b902e 0x8d40248a631b7a) (w 0x20243ff8c3f0172 0x19d435e87110cb6 0x12ec3d5811b102e 0x21c408809300ca)) (q (w 0x130c4068803078e 0x1fdc58e4065895e 0x2da043c80b1002 0x4cc23a40938486) (w 0x19d435e87110ffe 0x114c15440b7902e 0x2e657185271b02 0x46e6488acb0ecd)))))))) (q (q (q (q (q (q (w 0xf2209ac3571595 0x6b464b8b8104be 0x203462d8767026a 0x2dc03288871006) (w 0x1f1401b40b78856 0x1ffc18a8817016e 0xe9c2f740b789ee 0xdc2bb8041046a)) (q (w 0x10dc05487c50b6a 0x203427b80b705b6 0xc5440b867500ca 0x1dfc33440a98ffe) (w 0x13ec3da82d90a56 0xfcc124824d0f4e 0x186439987c50aee 0xdc3e784411012))) (q (q (w 0x2e421e82a908a2 0x2a457185271b02 0x205c33a87ff062a 0x194401880d0fee) (w 0x1ffa054c80f0ba2 0xb2c35e871108ea 0x10c4154802b1416 0x2a4032880d16f2)) (q (w 0xb6c5828c38816f 0x2a4032880d016e 0xd5c08d8c38816f 0x57208dc803101a) (w 0xec4331840f0142 0x1bbc3ff413986c2 0x1940158ae3090e 0x47c64b87f50272)))) (q (q (q (w 0x2b8c215898b0236 0x200c40680a9016e 0xdfc57e40a980ca 0x24fc2e740b78856) (w 0x46c7788c048237 0x46e29384a508fa 0x1ffa085c5b50215 0x17aa09cc23513ba)) (q (w 0x30dc40b81390216 0x1fd440482bf006e 0x46c1bd8c970d22 0x2a4406852709ee) (w 0x3862085c80300ca 0x4cc36a811b84d2 0x12409688470596 0x20143ff8077010e))) (q (q (w 0x200c03280a9016e 0x19d4085843d0f9e 0x15f46af4087902e 0x201442387fe8273) (w 0x1f3c40180a9016e 0xb2c032810b087a 0x1940548087120e 0x343c15e8d6c810f)) (q (w 0x1f3a0a9c4a9120e 0x201406a843d0d72 0x202422884a9016e 0x200c08587ab010e) (w 0x19d440680650152 0x14e43558153102e 0x10dc3488431016e 0x21c40484510952))))) (q (q (q (q (w 0x2034401810b0f56 0x202432e80a900ca 0x4e44044087810e 0x19d440288110cb6) (w 0x205c25283630cb2 0x1eac0438bd108a6 0x2a405b810b082a 0x21e0328803101a)) (q (w 0x26a40ac811d0fe9 0x204c19882510f9e 0x1ff43ff802b010e 0x2c8c08e82cb1232) (w 0x1bb43e781590fea 0x204c18a87330e0e 0xdc3ff802b010e 0x202406a89768153))) (q (q (w 0xafa05bce0d184a 0x16241b0869107d2 0xc5427b80cf0576 0x1f3c4238ed4819f) (w 0xb2c7588d71100a 0x203432786570c52 0x149c3ff80a91006 0x9443e7410b80ca)) (q (w 0x15b415d82af1ae2 0x33c29384150216 0x2a43ff8803101a 0x33e03280871026) (w 0x1ffc015813307e5 0x16dc29988108217 0x8d40e585db1bfa 0x1d9c3868d9f14de)))) (q (q (q (w 0x42c62d867f034a 0x1ffc0158803062a 0x21c05b856d1026 0x33c032802b0152) (w 0x201428d8ed48273 0x340c29487751022 0x6943a987071a8e 0x4e418a810b0cfe)) (q (w 0x204c05487ff1006 0x2a02067c0cf010e 0xe7401c880901aa 0x3542318aec8073) (w 0xe44028eaf177a 0x91461f870712a2 0xac05b80cf0ff6 0x21c40980a90ffe))) (q (q (w 0x22243ff403980ca 0x1d9a05bc0871026 0x221c216808f0d6e 0x42c11a87cf18b6) (w 0x1ffc18a83510dda 0x19404388130152 0x102205bc0b70092 0x3ac427b80cf862a)) (q (w 0x1c1c3da80b7149e 0x21c0328803101a 0xe405487ff0056 0x10546b88646816f) (w 0x200c4068a4f16f2 0x2a43ff80871026 0x31046ef410b8072 0xc545d3841907ae)))))) (q (w 0x15bc1a885b90b7e 0x20043fb810b102e 0x21c40987ff1016 0x1e1c3838039101e) (w 0x42e1f680b7100a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127005874454574),(1,34458333921665898718289934),(2,14794586003383372562438),(5,8412526041763293757582),(6,136903090692231),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,114363102060679),(20,136904701501641),(21,129),(23,1035947767908278319),(24,157240632279062),(25,571997215260460429914624344232),(27,1982578),(28,127008022659096),(29,1753174),(30,1089998115698114606),(31,616566986015747811327707029698),(32,1094496220117393614),(34,2028404388097315963414624241598479),(36,1425454),(40,73451135912689120964960431),(41,1121528813870096564),(50,119311441264664),(52,12766061192959392145434),(53,136905372786883),(57,12322888955985366491143),(60,819738700904136727),(66,1582191371073917348503010435743750),(67,132505580797976),(69,1925234),(70,50032141598742),(73,5792962222025576144920),(75,1794162),(77,1089972277175771305),(78,544998784414605372),(79,8855405529915917942896),(84,133055336611864),(88,6368958896100940936211556945182760),(89,9150638968851023798327),(90,8486322025807343861928),(91,1855601257869410328),(92,601711705359855810590960967874),(93,72845455053826855998595101),(94,180238),(96,1171478),(97,9187577558973267247304),(100,981897978129154070),(101,1292580927314640918),(103,114859759901112008771862593),(104,1053956124540526727),(105,94909310735715783997251610),(114,1396163716931960851),(116,75264524646595972656660652),(119,118477903405421912725274630),(120,1237135),(121,968358042658750528),(131,190221619183690),(133,990910125722918936),(134,7870367246532081557997141132328977),(136,96768164479022),(137,416),(139,1089987120582672534),(141,1040432681274695731),(143,5050916747929848818396837545836738),(144,13651694059682874056754),(147,70374851690515),(153,136351656902713),(154,72846193315466752160186507),(155,1026937277300465858),(158,8966158069548157690003),(159,12470512455318239862802),(162,14362787926),(163,16175112400),(164,8670996654669971448011),(165,157231907782670),(166,19193348118),(167,19193348110),(168,19193315342),(175,80273610948643),(180,873790146729820294),(181,873792345753075846),(183,124804368777350),(184,1630362445917470767),(185,14905419600110310195234),(186,873791246241448070),(187,873793445264703622),(188,873797843311214726),(195,50032141598734),(197,316942875637765659303654801442),(198,2089335797133173826439968242941962),(201,75264524655623515695136942),(202,9150404801458388541468),(203,10847144907794660253702),(204,10847144912192706764806),(205,70730572987011117943742636),(207,7896138809285666750528),(208,1040455771018895529),(213,8523413684433464967302),(215,1035927981128999046),(216,118211594494102),(219,7302553858654636807934968194465862),(221,8855238887383789076534),(222,2271889873847502041422045460684834),(224,127006882013353),(225,932356185285288007),(226,8855486620552029069462),(228,11677868097),(230,5050914270840438401461761145094198),(232,131951059410991),(239,10994736874783114616842),(242,74962293200719307437859016),(245,128654538801323),(246,128654404575370),(247,14352854955125624717329),(248,282280555164973319511150526504),(251,9731309592),(253,616563661211430903971785015490),(256,62129588273200),(258,4722659249834464329753),(262,1121528813870252205),(267,3288653839),(268,11142342363015744405542),(275,9150666051479267909830),(276,1072108970798216939640472395798),(278,6937156039043556040757949721944082),(285,33069842131380172303090404184728289072873994469394),(288,819713960415805457),(304,1044962122311065646),(314,11289920813158069854226),(317,14497112150),(319,131953543487632),(320,133053122248883),(328,131956093091946),(329,113812541128848),(333,3948013103325701685262),(338,12617964804669589118991),(340,8486475169637500330190),(365,69521647338553068435914952),(369,14630256667),(370,2028399433919380983149711151349784),(371,614054529363309102598229131288),(372,2434136759790973803798492227059736),(379,1121523315305160857),(380,8560329705974331457736),(389,284758249185828961998302756910),(396,576522881690370096),(401,188022327369750),(405,13577380161132188737607),(407,35738154885145),(409,30226060373202688702545954),(424,532528),(425,50033282596878),(428,136905372541104),(434,4722884455656772526159),(435,391843957598208026),(437,1085497266461343889),(438,1666466566462398514),(441,26297162157928486757777430),(446,1089998118584770729),(448,9187473961335276142736),(449,532536),(451,8523413693231168536710),(452,75264524660127115456929986),(453,1360182748199043086),(458,481935193209651229),(459,435582699335138179984106733395528743329798),(461,9187573055923462791344),(462,157236270325807),(464,109412682498185),(465,136905439715529),(466,55011437963724442934190134),(468,9187573055923462799541),(469,7969475375035735818254),(470,1053928081825964123),(475,75264561576132710451806408),(477,4722852930459380867114),(478,12175256455500821782538),(479,1932092074401251350),(483,1026940026482163906),(487,70373106712624),(488,1053955576194228362),(489,1053962173263995018),(491,63779258589244),(493,544965794837250073),(495,1053938531213328399),(497,1080983764853071919),(502,413),(503,136903963369553),(504,8486488680436113793171),(505,70373106745400),(507,69823436044572409724002442),(509,1504246261309063238),(510,8929278100439850025010),(511,66497856824778177679360139),(512,1504245711217672206),(518,576496490189807633),(523,123314603015258981840576578),(529,8412670175645416308881),(531,1121528814205788361),(532,68916594069877852527411339),(537,116562259484750),(541,4722659249833927426065),(543,1080981022718935184),(548,74961296707196870690463759),(549,9187573047676252905653),(550,12470404365078758055954),(551,12470512451469814947858),(555,62129588469840),(562,981902380739747986),(563,1089988771796639890),(564,1089990970819895442),(565,1089990970954113170),(566,891425033308082321392344514600),(570,21475369016),(577,616567288468577162365918314690),(580,596758131740044746872449204366),(584,113260167282749),(586,1540279456911474758),(587,1540279456911474710),(588,1540279456911376406),(589,1540278906820018198),(595,1117005969499996217),(598,968389381894627475),(600,122408203798455938494070850),(601,511804786775567017320404041085301027045410),(607,8412692696941886718105),(612,38690090848689662831632432),(614,136349911752732),(615,113260234391576),(616,1053921485226065969),(617,20871069718),(620,1121528812863414441),(621,16616688747294118882158346824367292422),(622,93700311349754512615596054),(623,279807395206457740615961870370),(624,1558296054712647754),(625,70374046162970),(626,1558296054712582170),(628,1558295504352788506),(629,1080961228623446157),(630,175926223011896),(639,226503757889592),(642,927827844632526872),(644,8412710713539151020189),(645,262473513392659557448776220682),(646,1121514516997619865),(649,576524531696025650),(650,119860593033280),(651,9187523502580377649304),(652,1288077327485755417),(653,13355951674954057736271),(654,9150404799259298119702),(655,576519582752784426),(656,157235464552465),(657,131956025983003),(662,194620672491619),(663,194621209362531),(664,1693419988130267192),(666,9187573055923462889681),(667,8892384600201830457510),(668,16242262243),(685,172629432959026),(688,131951865233469),(691,96723215973969597569703984),(699,70373106745392),(704,891425031574052344718489354278),(706,132506856513737),(709,75264524642111064458494120),(711,1121528812863619241),(712,1080992019110232232),(725,130305953980587),(726,8043465029807218630713),(737,13208620921142909927527),(739,1558304301049856079),(740,4103511361042210280158765329497078970909524002),(741,131957302050988),(742,130307833176236),(746,3355680790),(747,35737886449686),(748,12618117929805699014681),(750,1121528813870055577),(763,114852675747837181495312435),(765,91282754871981364071415822),(767,1441271737995706424),(770,576522879072927791),(771,5050921703014625791370707282280642),(772,157236270129177),(773,16443400371),(774,11142914397690499817514),(776,4722659247085215596569),(786,1292624905967648790),(787,72846414752939236207714471),(790,73450656225275166661820566),(792,134706416484532),(793,576511335945879578),(796,7708226811946639649682388093968432),(798,21269818397994202042139469699864543250),(801,136904768413849),(810,1121523865061097589),(816,157233317068817),(823,72544220182532472010277034),(825,3473536),(827,3506289),(828,1630431714076123171),(830,66524816007216),(831,96722588838731328396992572),(832,14351864145614343323654),(833,8486466158039661658246),(834,14499438098204019736582),(835,1089971726882881671),(836,14315123789751604543522),(837,14942159955973048975366),(838,15089733908562725388294),(839,15089887040847405711394),(840,1026942225773822146),(841,3449143),(842,571983612963129092403693584410),(843,3514655),(844,3547451),(845,1053968764360220736),(846,72846340947968885301567633),(847,1558308699096408093),(857,1121530462063755417),(858,70374045990929),(860,70374045958161),(861,4722659247634971279374),(862,3539072),(864,986407080079843475),(865,138851822372180542020913183647253517320198),(866,1085468127255666827),(868,4362469405),(870,4722830402015615115286),(871,68916852360328080130695362),(872,1116992773347090489),(873,252231819058135054),(875,66528171720760),(876,3547439),(878,2271877479334687806636249575604240),(879,75264524556531677361733805),(880,8966171580347039801491),(881,8855495627750747005067),(885,13577312602188029632529),(886,7583834129),(888,19193372694),(889,63225609822233),(890,3547447),(892,132505044336838),(893,70372771119130),(894,396364600662482970),(895,824254950418817166),(897,199027308986435),(898,80273610948675),(901,576491542320398358),(903,129361814882706616601772058),(904,3547457),(905,3318099),(907,14942313105852063088706),(908,269901155141203033518137425948),(909,80273610948709),(910,15052993570294320398402),(912,8855473096552094556231),(913,12212194965348715659298),(914,1121496924475826326),(915,8523229028602338467990),(916,70374851534873),(918,3481935),(919,3514703),(920,292764215704494094),(921,3383424),(923,1035908187906162790),(925,262471398731836522570574807046),(926,119857035821072),(927,3449175),(928,38689795547648900666179601),(929,3514711),(931,3383643),(932,1292583126337929242),(934,8523382168583667310797),(935,3514715),(937,1044962122311065775),(938,8634058125027579355278),(939,3440768),(940,1080944184179867760),(941,1116972981198831736),(946,3449191),(948,7505090787060779112545627602010162),(949,70372099964954),(952,8194979881215310306588647251050566),(956,100953275899579284265820174),(957,8590147606),(959,277331515939561726010775109666),(960,114860719424489438063583261),(961,4722830383871055749134),(962,125903880405126),(964,9187505489833484738763),(966,9150404794861318774800),(967,15705358563),(968,4362485802),(969,347),(970,3416435),(971,3449203),(975,8295822474699692718485548134891554),(976,9187564044875917033643),(977,4722884455657577693222),(979,576524531696156754),(980,69823436044572409723961478),(981,1085492868750647490),(982,544999334170386520),(983,72845455409661261185933454),(984,175926222979120),(985,157236001693722),(988,428),(990,157244793782286),(992,2454431560583041301546289728946210),(994,66528171753532),(995,157233853997081),(996,995408229000396939),(997,1121514518809354390),(998,64685206127272410331078795),(1002,3473521),(1003,62129588420650),(1009,9187568552323835429075),(1020,1121529363693240532),(1027,7158165463545855164550),(1037,75264524642109966758838415),(1053,1044962122311327951),(1055,819735405792378934),(1057,7708172342584394489531290641326106),(1059,409871001162547217),(1061,1080959577745129532),(1063,927821796849270862),(1064,1080983767806246939),(1065,963869287847886934),(1067,981864992377716826),(1070,9187568539678109270162),(1074,1121528812326477993),(1076,1237006),(1077,129206509478086),(1078,4295196688),(1081,576949579437753854169768378502),(1087,576519580202450991),(1088,1085496168560664777),(1089,134706416525492),(1090,116009685147786),(1091,972895730905047175),(1092,7583834159),(1094,576487143736950822),(1099,70372771053594),(1123,8590680078),(1127,40047740028864455664509109319864008847),(1128,4722659247634904170513),(1130,6107439151),(1148,981902378725490711),(1149,1666464917665529957),(1150,544997681681326127),(1151,10552573555734373138534),(1152,62126769537071),(1155,1121528813870317752),(1164,576523978249003034),(1184,95667176218673),(1185,196819561537603),(1186,196819561537571),(1188,113813011112078),(1190,1360149213027319825),(1191,9150675063618673508408),(1192,3383583),(1193,2629919),(1194,119857237458958),(1196,157244793782294),(1197,4722659249833927458833),(1198,19193880598),(1199,1288149349859450902),(1200,576527279736946744),(1201,927827293735608342),(1202,3449209),(1203,3088705),(1204,188030850195478),(1206,8929278100436763017254),(1207,13872496542763753201752),(1208,104580717454789893650120730),(1209,3088695),(1210,1441214007528095791),(1211,8590680086),(1212,8412701705241391390923),(1214,594245071879327059109264850984),(1215,3481959),(1216,9187568552323835166893),(1222,6775072593529606585026371066912782),(1223,8412692695292820635790),(1224,1121521666105114818),(1226,576496489652789262),(1227,3547423),(1229,11142297321521979711530),(1230,828762948495392903),(1231,1441214007528063023),(1232,1121529914053157037),(1233,481935192270168081),(1234,1080949679992610877),(1235,12322933991431280402446),(1236,828762945340538906),(1239,1360145914559586318),(1240,113812742217870),(1243,9187573055923462529205),(1244,136904701403248),(1245,208915330334773),(1247,9187564042676088807631),(1248,9187523509178924023992),(1249,175926223011888),(1250,126450682527768),(1251,2629947),(1252,1121528814205984944),(1253,132506990739663),(1254,157240296857617),(1255,1121523864993988761),(1257,810742502202146832),(1259,13893132430),(1260,113813212414094),(1261,292766964349321230),(1263,1085485721589465289),(1264,995415928132460742),(1265,3416379),(1266,2580767),(1267,1080943082922696719),(1268,80273610948672),(1269,8412710713539755106498),(1270,1040449725382910154),(1271,3481903),(1272,114912857161744),(1273,11142315362309238030383),(1276,2629943),(1277,1121515066753458342),(1278,1612416770911297606),(1279,21542182934),(1280,936862535235518603),(1281,1040455772025577647),(1283,972895731307700371),(1284,262473513392673069347169959946),(1286,130304208887976),(1287,1040432131183337622),(1288,3416445),(1289,916150591401302634678472015922),(1290,1504246261309030447),(1292,8855486620552029077654),(1293,3383631),(1294,3416411),(1296,96768768565387),(1297,19193372686),(1298,6368939089060312347606961734664232),(1299,1089971727017304233),(1301,2744607),(1302,360331405596770321),(1303,1117021362126258219),(1304,1085496168627806416),(1305,9187564043223428407462),(1306,117657945956491),(1307,8486475169637500305608),(1308,411078048925822023393198867443441444667426),(1309,8782600301256811104263360223657998),(1310,1121529363693281496),(1311,8523382168583599734931),(1312,75264524655623515829674192),(1313,9187564045425672847533),(1314,8597218685024632193230),(1315,1044962120432017583),(1316,2351232),(1317,1040432130981970062),(1318,70370489188366),(1319,9187573055373639868629),(1322,517949695034056726),(1323,15503745190),(1324,96218407903247),(1325,576519579531337754),(1326,13208413754460270542886),(1327,74962293182675219765354664),(1328,10268180508),(1330,517964540790104086),(1331,126454307012635),(1332,8634058125027579117706),(1333,16711983288),(1334,981868287690989591),(1335,3481969),(1339,108207753172554966517997666),(1340,599232500292500697545736077446),(1341,1121528813870244013),(1342,4722884447410435317786),(1343,10536615952),(1345,12765664862997775466522),(1346,1080943082922958863),(1347,130307833036972),(1348,131951663906832),(1350,981884784526180375),(1351,71032878224385271357874344),(1354,8043708257726362550350),(1355,113259563843727),(1356,981855091537870870),(1357,1360145914492403726),(1358,1117024661197946937),(1359,8634098644228005576842),(1360,70374851575850),(1361,175929981149239),(1363,1414189110893363247),(1364,1666398390298755122),(1365,11807033219734508675127),(1366,8634058125577939419334),(1367,130874743242844602582442044),(1370,4722659247634568683546),(1371,1121529912375025817),(1372,8892357580805304344770),(1373,1058466322915647686),(1374,1414193508939915290),(1375,1558304301049831453),(1376,13208332681419566997542),(1377,1080977167783157775),(1378,3416427),(1379,1058466322848465038),(1380,64987511238522682488291475),(1382,576519582350270524),(1383,136352528539703),(1384,1666395090623021111),(1385,136905573720217),(1387,131951865233456),(1388,3481963),(1389,111230326070596803785916464),(1390,96218677321870),(1391,1103514963975757970),(1392,576519580202426394),(1393,132505916866767),(1395,119857304256528),(1396,1711429987989159996),(1397,15771320384),(1399,119858981683227),(1400,10469507133),(1401,15975961310915394396174),(1402,10552465435253824553007),(1403,157236001456153),(1404,118211393167510),(1405,7505090788874315469965556129333298),(1408,1040449725315760270),(1409,73148498413213370851410063),(1411,1121528812863561843),(1412,7870322672226120318008302663680034),(1413,1612345298024603689),(1414,1121528813870227632),(1415,136351858401432),(1416,8634112154473641828406),(1418,432),(1420,1085496168627699916),(1421,157783945461786),(1422,38689315873756188189671441),(1423,136903627784342),(1424,114912857038895),(1426,175926222979101),(1427,1080982672120594589),(1428,1630365194696540234),(1429,1121528813870252208),(1430,1026940025743884441),(1431,132505110650929),(1432,614091105974070521880817033358),(1433,1450049),(1435,16616688715104353277841031299877453839),(1437,1288113066043170880),(1438,1040449725517127830),(1440,10552618593929401335895),(1442,21476352065),(1444,70374046162966),(1445,1085494518957400233),(1456,783710457399689350),(1461,16617114724944771795730637837180223498),(1467,75264635363109006095343816),(1468,136903963369680),(1471,1089971726278901906),(1472,15906570445),(1474,1121515068766748853),(1475,123623216985055448723996682),(1476,13208413754460270772294),(1478,116010826260627),(1480,1121523315976364201),(1482,1040455772629491847),(1484,1121530463808970968),(1486,69521130771167260603596875),(1487,1026919682966642856),(1491,175929981149237),(1493,190221686366282),(1496,517282369294109227816516188389196844990498),(1498,1396163716999209010),(1499,508965587134193681),(1501,14351864157160289263626),(1502,1040450275608510671),(1503,1121528814205984976),(1504,74960116241692341310070841),(1505,8523422700980246069390),(1506,157235464585233),(1507,190221619183645),(1511,1842008533760172038),(1514,136905574121529),(1517,1040449725516931207),(1521,1121529914053157077),(1523,108203104088588605979025455),(1528,1540294300318351379),(1530,1035948325181448397),(1532,127558852821031),(1536,203417369329699),(1541,1666466560019808338),(1543,1711434386572542012),(1545,117269494144196338226946082),(1547,11585672299650516713519),(1548,4722659249833994698778),(1550,1630361895557636173),(1551,1121530463808970936),(1553,127008761258150),(1558,9187505488733838868674),(1559,1121523315976560841),(1560,1040450275608289415),(1563,75264561580636860640370904),(1565,1080992560945946667),(1567,21475369008),(1568,123616834470152191827386402),(1574,157236001693710),(1582,1085496168627699915),(1587,157236270391351),(1589,133606837706953),(1591,1085496167017054313),(1593,66499000698578623949652111),(1597,1630361895557480459),(1598,1040455772629557383),(1604,1121530463137489065),(1605,12618090910408166268950),(1606,85771570864144),(1611,1026942224498704541),(1612,8412688189493700214941),(1613,1441222253865246745),(1614,122105197422654854925770786),(1615,819754099772031030),(1616,1085463728873414798),(1617,1058457524674879630),(1619,932356186829086859),(1620,981904030141407378),(1621,8486322025257252274310),(1622,1053938531213361290),(1623,1053939081573400742),(1624,75264524660127665212825794),(1634,1396179110161997846),(1635,1058466322848276625),(1639,873796744135131270),(1642,8486470663288824971398),(1646,1040432681274695830),(1647,7158124910807975280774),(1652,1040455773166624934),(1653,69823804979453883109982342),(1657,15369437304),(1658,1062978720112394410),(1661,1396179110161997862),(1664,1630414677014831202),(1668,1878064273109434418),(1669,175926222905361),(1670,1085496166949920910),(1671,1121528813870399654),(1673,1022436975872401546),(1677,1035947225669755014),(1679,113259361722383),(1682,12322888959833724805134),(1684,12765628834750780792858),(1685,113260167282715),(1686,131951865233435),(1687,391843957598208014),(1690,113253993013263),(1691,9150675030637351862389),(1694,98967590600768),(1695,1085496168627437740),(1701,995415378779332754),(1702,65894427117316265315844242),(1703,788225053686874250),(1709,833266548525547670),(1713,968374537145409671),(1717,121510666248348),(1720,1026937277300359313),(1722,75264635363083714307678358),(1723,6789226075725338370219),(1724,128655277023401),(1725,13577348635934797389872),(1728,8892357585203820658882),(1729,10552465437457210073166),(1731,62569069330520607659778214),(1734,1058466322915647630),(1735,113813010899089),(1738,1117024664621293736),(1743,96768768655499),(1745,132505177284623),(1748,1121528814071316649),(1750,927841582420713487),(1752,19193880590),(1753,9187568539678377894089),(1754,13208386729564038815782),(1755,128106460790951),(1756,1067481766359851174),(1758,74962293200719305290121384),(1760,13208337187767973437478),(1763,16175112368),(1764,111829881547431942942285874),(1769,4746653365566915461945481910894726),(1772,828762948898177171),(1780,7600851288121161212048),(1781,1058442681200779430),(1783,968375087236792473),(1785,8412710712440646025373),(1789,124806650757288),(1790,74962256293718160435437736),(1794,1090003059340124272),(1795,1116992770998689846),(1797,13872496542763753201720),(1803,968375087236792467),(1804,1040432681274720431),(1805,114363102224523),(1807,1121529363692978356),(1809,1121521114201645228),(1810,15705260147),(1813,517963990832963606),(1814,14631010331),(1820,117657945169943),(1821,1053942371987087403),(1822,1504246261309030414),(1824,117659959230487),(1826,1035926881885814886),(1827,11437499296285676986415),(1828,1085495067438088337),(1830,3367548648892260790728930442054176270729756678),(1833,11806492703664571342873),(1835,1819518574713471015),(1841,91282533493058971835424782),(1842,1441280530733006896),(1845,596757829619378413292138127536),(1846,19940793260981850140194676532354359330),(1847,828762948831068275),(1849,74962330121229603585056975),(1850,8117414155483744403483),(1851,10847144907794660253719),(1852,74962256293718159898493070),(1853,1914089222441812010),(1854,932341891634380939),(1857,172627352502301),(1858,1085487920612253835),(1859,1751936541212762118),(1862,136905573728409),(1865,132506990280849),(1866,1022435325195247754),(1867,8117553796212875042955),(1869,175933739245624),(1871,21072592925),(1873,55617339787114704177430576),(1879,1040450275608486038),(1880,8412706208291061620930),(1881,10884029392041627942946),(1882,96768768688143),(1883,100949475365900790123339790),(1887,14942159963120948363279),(1888,119860592492571),(1892,132506722099376),(1895,247613398103517356855681835014),(1905,157236001480729),(1906,1040432681274704047),(1909,74962293200719305290145964),(1910,584378731421040985658298343599),(1913,73148498539319109830754438),(1914,21476286529),(1915,72846193301955953345216706),(1916,8117553796213210980506),(1928,16711983319),(1935,13960339651)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400873 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a408586591021 0x2ec423c8e6c8217 0x11d4335811d0276 0x141c3fa8315187e) (w 0x13dc16d8041071a 0x1a943da80b70216 0x17c401c83ed0e0e 0x202c40087f70152)) (q (w 0x21c4098065101a 0x146a01cc7ff0056 0x1de429040658a56 0x974724408780ee) (w 0x33ec10983048153 0x9c43c840b784e2 0x4e60ed818a8217 0x9c4135826f0475))) (q (q (w 0x19cc09c86d915b2 0x1dc44a413b8d7a 0x1dc47b41538fb2 0x37c451416d8fe6) (w 0x1db42c0419d9026 0x6a606d8038834f 0x103a0d6c60b0951 0x1be446141cb8856)) (q (w 0x28da0e7c3410686 0xd141a781e38986 0xc5c136830683d3 0x7fe075814483f3) (w 0x3ada0d4c1a91c71 0xac524420380ee 0x82e0368caa8413 0x20da107c0f905f5)))) (q (q (q (w 0xac35a422382b2 0x8ee0ab81a8844b 0x93645c809d1175 0x1bec31987b50bed) (w 0x162a12ac02b0e66 0x18e212cc20d0752 0xcb416c82df09be 0x97e38e8c410056)) (q (w 0x23a2135c02b09c5 0xc62137c26b11aa 0x1b40c342778056 0x111c30c87a6830f) (w 0xc5418342838056 0xb345124285825a 0x37aa147c1b904e2 0x142474b429584ae))) (q (q (w 0x117401b42978796 0x9e613c80368533 0xda157c62b006d 0x14cc01b42bb8c2a) (w 0xb562f88630857f 0xda175c5f10a71 0x180c01b42ef8c26 0xc5e01583348607)) (q (w 0x191218cc5f108d1 0xac31f431b8056 0xc862298036863f 0x119a193c45b006d) (w 0x17c4235432d8be2 0xcd623080368663 0x176a1a5c02b0cd9 0xac334434d8056))))) (q (q (q (q (w 0xdc6015866a86af 0xda140c5f10501 0x9f401b43798c52 0xdee01586ba84fb) (w 0x1fe21c2c5f115bd 0xac385438f8be2 0xe9e5f180368733 0x19ca1d4c02b0ead)) (q (w 0xac3b543b18056 0xf66015877a8793 0x30da1f2c02b0f01 0x17c41d143e78be2) (w 0xfa62f88db28747 0xda201c02b1935 0x17c45bf440998d6 0xede2f883b68833))) (q (q (w 0x28f221ac5f11605 0xac3d144378be2 0x116e01587a688a7 0x34da22ec5f11c09) (w 0xac37d44618be2 0x119e0158e5288c7 0x210a234c5f11105 0xac43f446b8056)) (q (w 0x11e60158ea288e3 0x62a246c02b0aed 0xac446418b8056 0x130601587828973) (w 0x225a26fc02b1691 0xac21d44e38056 0x139e01588d08877 0x2462280c02b0d71)))) (q (q (q (w 0x17c44a7451b8056 0x14ce2f88e728a4b 0x284a29cc02b12a9 0xac4b0454f8be2) (w 0x15ce01589628aab 0x103204dc5f10135 0x17c44b6440d8056 0x15e652780368aef)) (q (w 0x3bca2bdc02b0e1d 0xac4bb457d8be2 0x45e2f881168aff 0x29e22c9c62d006d) (w 0x17c41be45958be2 0x816015820486fb 0xda2d0c02b0d29 0xac2b340418082))) (q (q (w 0x8a601582288acf 0x3222d2c02b0c65 0x17c43f140c98056 0x16ce2f889808b5f) (w 0x29f22dcc02b1475 0xac2e445bf8056 0x17262f88a268b83 0x18421e7c02b079d)) (q (w 0xac4ca45cf8056 0x177e015863c8bb7 0x13222fbc02b0e51 0xac08644c98056) (w 0x180e01586cc821b 0x147a1b2c02b06c9 0xac1dd451f8056 0x182e0158a4c8777)))))) (q (q (q (q (q (w 0x387a307c9b7006d 0x17c442e46118be2 0x185601589a88c27 0xff230dc5f10ed1) (w 0x268401b43fd8be2 0xcae015832a8c3b 0x1d02289c02b0a25 0xac4ad46238056)) (q (w 0x112e22580368c53 0x2bea09ec13d006d 0xac1f9462b8be2 0x18b60158acc87e7) (w 0x231a318c02b14b5 0xac54c46338056 0x18f60158a948c73 0x2a8231fc6e1006d))) (q (q (w 0xac58e46418056 0x120e2f884828c8b 0x1812323c02b15c1 0x17c447d46058056) (w 0x181e30380368c93 0xda325c5f10d0d 0xac1cb45358a6a 0xe6e1cd8036872f)) (q (w 0x49a32cc02b1569 0xac60c41278056 0x197e015879e8cb7 0xda01ec5f10079) (w 0xac05d405180a2 0x2e605c80368177 0x4e2067c02b019d 0xac09d41398056)))) (q (q (q (w 0x4ee12c80368057 0xe2a01bcab7006d 0x1e343ed42599282 0x3e426581ac8717) (w 0x6b617986b30a1a 0xfca286c251079d 0x10fc18c45f18626 0x10fe1f687b48633)) (q (w 0x12a422ac455071d 0xc7423583088cc7 0xe62235c12309fa 0x1741ff466784e2) (w 0x19a61dd889487ff 0x19ae1d8852b1cf5 0x1e4418a85f506ad 0x2b642cf852b116e))) (q (q (w 0x16d41f683b10f6a 0x16a471245f583a6 0x13d41ad832c8cdb 0x81c2d485cd150e) (w 0x19b4338c05d001e 0x19b62d4820703da 0x186445c831506ad 0x17d41f687b50b6a)) (q (w 0xfac0fd46738b52 0x23642a48a8706aa 0x24dc2d5866d040e 0x17d62d485f50ce6) (w 0x28342f189fb1bf9 0xdf411884190942 0xbac0d287531406 0x81c0f58059001e))))) (q (q (q (q (w 0x1b6458a40598b52 0x343c11087a08943 0x42e08588a68443 0xc541f687b506ad) (w 0x189e31385648cdb 0x42e08586190cd9 0x223c1388aa9117d 0x88408583a90f2e)) (q (w 0x19c427a80590882 0x16d471285cd0b96 0x17d417585ab03a6 0x16a410381eb00ba) (w 0x36e42f1856480b3 0x9c407582b68217 0x17d61dd89148b57 0x81c2d4805903d9))) (q (q (w 0x22b41ca881e80b3 0xeec41243959172 0x13b21d6c4fd075a 0xeb41a587bf0e22) (w 0xa841ff8395062a 0x35e4506829f0b9a 0x16a410381ed03d6 0x138a1cac5b503a6)) (q (w 0xe54414831d1c5a 0x283414f82a107fe 0x17340f581d31af2 0x25c10385a903da) (w 0x9e46bb429f80b2 0x1b140288a0d1b7a 0x172c0f581ed0a92 0x3baa13cc2070b52)))) (q (q (q (w 0x22c43d882a1846a 0x354255803a863b 0xc6c15a84b1095e 0x15b40c48db70eba) (w 0x1534313810b0a5e 0x2b642cf8529063a 0xec438387a50dea 0x243c44c83ed162a)) (q (w 0x74c2da88c91212 0x2a1c1ea85cb03d6 0x9e404b85a9040e 0x2282085c059053e) (w 0x353415d431d8cd2 0xac415a826901aa 0x1bd430b84af063a 0x25c58a85310636))) (q (q (w 0x6246db855d001e 0x16d42b685e31b3e 0x7b42e581eb03a6 0x16a41038a8706b6) (w 0x42c02c829f04f2 0x1ec4456429f8f4a 0x8d415ace650776 0x16d4383829f1a7e)) (q (w 0x81c2d485cb03a6 0xad214fc3ed0216 0xa7c58a87110542 0x7ac0e985b50216) (w 0x42e10385a90b96 0xb4c25383bb1171 0x16a40e985b5063a 0x16408582cb04f2))))))) (q (q (q (q (q (q (w 0x226416988b0853f 0x42c1658279053e 0x24da085c059012e 0x16d408588f70bea) (w 0x16404b85a903a6 0x183c3c7844a8217 0xa7e1f6870684f3 0x307c11a82cb056a)) (q (w 0x219450682af0f42 0x42c54383eb03d6 0x16a402c82070b96 0xad2150c5b503a6) (w 0x1c4411a85e317aa 0xa840d78b151b72 0x7b400381d30b6a 0x21945068279055e))) (q (q (w 0x42c54383eb03d6 0x16404b82070b96 0x2f5418b42a18b52 0x36e418a82350bc6) (w 0x14a411081af1162 0xec43888ad90b3e 0x9e4150890f162a 0x42c4328a0d055e)) (q (w 0x2a1c2e5800707d6 0x16404b81ed03d6 0x81c2d481d30b6a 0x35450788f880b3) (w 0x20c4229882e8217 0x7ae2b78db4835f 0x81e447827107f9 0x22dc45c8be7111d)))) (q (q (q (w 0x228c16886668443 0x18c2150c8bb1026 0x16d41ab42b584e2 0x1b5c26286d0863b) (w 0x223c26188a7095e 0x1a5c378881c872b 0x135472043ad8f72 0x17ba1d6c395075a)) (q (w 0x174c2da88a30862 0xc943648357046a 0xc96596888f0ada 0xeee40e8ee30ff9) (w 0xe540a287b90d2e 0x229c703831f064a 0xfb43d287b5075a 0x12bc449889d103a))) (q (q (w 0xd5a1cac157064b 0xeb630c8c0f0e32 0x18d436b83950265 0x3be444a4395895e) (w 0x1f6457b85210232 0x125c44c844102b2 0x1ee434b87431916 0x514720850f0ffa)) (q (w 0x229c261899109aa 0x12bc449889d072a 0x135401b4325864a 0xe56720857e806f) (w 0xe0a1eace410181 0x1f621f5c88f0266 0x228c0ac888f0dda 0x149c20a808687ff))))) (q (q (q (q (w 0x1ee472086970e5e 0x2b8c44a8153017a 0x1dc31944318fb2 0x277c1ea81ca8a1f) (w 0x2eaa1eac50f112a 0x1d3c1ea8899075e 0x141c44c87d90f72 0x55c21884f7192e)) (q (w 0x5641928893113a 0x286c04343d587fe 0x28441ab443192a2 0x25c44c452f8e12) (w 0x390405e455d825a 0x16a60ac815302ae 0x2e22e5c5070081 0x130c2e58d81074e))) (q (q (w 0xf54449889d0b52 0x163428b45a987fe 0x145e0ab8c990b1e 0x90445084c3007d) (w 0x223c28b89910aba 0x1f641ff85a90856 0xf54449889d02b2 0xffc0ab83ea87ff)) (q (w 0xffe16984ec87d7 0x39f2260c0750981 0x39dc158451783c2 0x395c2fe42b18566) (w 0x15a445b45a98a5a 0x15b412c89a70aa2 0x1ee413b86d90e5e 0x21d42e881d1162a)))) (q (q (q (w 0xc7a12cc7db083a 0x11dc22d455198de 0xd8c4d344438886 0x17363cb83a88ad3) (w 0x241c5cc82a30b15 0x1ee2151c25b04ae 0x93445f43bf877e 0x178e18a8af0849b)) (q (w 0x20b221fc43f15d1 0x274a2facbc702ae 0x8d412185ef087a 0x151c0c1817f030a) (w 0x189e12289210a92 0xb2c42980dd0119 0x2b4c5358f11101a 0x5fc4858d3d0a96))) (q (q (w 0xa0a334c1850306 0xebc67a891d0a56 0x138c50e81d31506 0xc5472285490226) (w 0x60c429812d1a7a 0x17d2141c17f030a 0x2bdc15d880d0882 0xa0c50e869704d2)) (q (w 0x4b408987b908c6 0x152c2a28853062a 0x19a4494890b1a7a 0xa0e0c2817f0306) (w 0x358c2a981c30f09 0x12447689bb0f82 0x166427d84f9075e 0x76c2e381d70b36)))))) (q (q (q (q (q (w 0xcd448e85a509d2 0x9a415d808b0882 0x138c3b28a1d1422 0x15141d4811308c6) (w 0x4b446688590a96 0x15242a389ca8387 0x274c21e8146866b 0x5fc19a88ed178a)) (q (w 0x2e220a3c183030a 0x11142fc825f0722 0x13a427284fb0f5a 0x14ec67a83af08c2) (w 0x34f446688590a92 0x6140bf81831c8a 0x83c164425f9252 0x24740f581891cde))) (q (q (w 0x1d940a3892104be 0x44c5088a1d0752 0xfb438383b114de 0x9b413487b90d2e) (w 0x74c49481c308c6 0x34f418a8e4509c6 0x4b40c1818502fe 0x51e14186691216)) (q (w 0x98a0e1c2351b8d 0x5fc2f38dc7087a 0x83e2a485470306 0x216429d86450fd1) (w 0x6140bf8d3d119a 0x20c4c6425f8306 0xd7c20a825f0866 0x6140bf8d3d0c4e)))) (q (q (q (w 0x151c3a980490306 0x2fe410e425f8a8a 0xa0e2a385450106 0x994052815b0741) (w 0x2a0a052c18302fe 0xf4c0458447054a 0x274c1d780a500aa 0x8740368075081e)) (q (w 0x158c429818906c6 0xa0c476883b0aca 0x28744f7872d04be 0xea408983b10e7e) (w 0x1d4c0248627041e 0x151c1ae8545028e 0x60c0c2817f1a7a 0x29ac5e040a59216))) (q (q (w 0x60c0bf81850596 0x5fc69e81478706 0x2960528183030a 0x27449081c306a1) (w 0x34f418a865d123a 0x24a40c1818502fe 0x27605280971e22 0x5fc69e82a7028d)) (q (w 0x23b20a3c183030a 0x297448e8369198e 0x9444e98cf303d6 0x70c73789210312) (w 0xea424682cb0eca 0x15143a98e4507e6 0x51c44e80a50a8e 0x2744298d3d062a))))) (q (q (q (q (w 0x2760bf81850306 0x27402486270919 0x6140bf8d3d062a 0x27605280970306) (w 0xfca052c4af063d 0x3f432541478596 0x60e12384c082ff 0x27409a84291ded)) (q (w 0x6160608412826b 0x8d41bd41c381aa 0x254403822b0596 0x7ae442816b13d2) (w 0x1d22107c0750179 0x1f944af8247825a 0x83c1d780190796 0x127c44381c30882))) (q (q (w 0x2572107c0d5017e 0x97e3f28247848e 0x13dc0a08481026d 0xd1427484e11c5a) (w 0x5063c9809d0882 0x53416e8071072d 0x1c444cb87b102a2 0x20244588311162a)) (q (w 0x50446488551212 0x104402a8639061a 0x17c117823504be 0xd1466f83cb00c2) (w 0x12405f849f110e 0x70c1d780f9041e 0x7aa02ac0d50882 0x35402a806d00b6)))) (q (q (q (w 0x127c44380bf068a 0x181404f40558386 0x104466f842f0092 0x221c1a289e90596) (w 0x35406080bf093e 0x2244d8405b80aa 0x16e02d805580aa 0x201a02fce2d07b1)) (q (w 0x127c443805b00aa 0x112202ac0bf068a 0xea439f8497085a 0x2b1c0688049017a) (w 0x34016801d0076 0x2fc22080d50202 0x26c400c401d80aa 0x67c05e864500da))) (q (q (w 0x16e382815f0e36 0x122038c0c119bd 0x7407a807100b6 0x15405f834501aa) (w 0x257c2168526803b 0x16e02487b90d2e 0x40402d808b01a1 0xcc46a58ca901aa)) (q (w 0x16e02a801d017e 0x16c07a857f10ad 0x7605f80d5003a 0x28d406a815700bd) (w 0x70a02ac01d00aa 0x7600e80550796 0xea02ac37d1bf9 0xd8c22080d5077e)))))))) (q (q (q (q (q (q (q (w 0xf3a00ec01d0946 0x2c8403a8adb0716 0x1e1c215842d082a 0x13c4209405b87da) (w 0x2fc081802d006a 0x22c1e9405f803a 0xb401a80070826 0xd6c198801d0206)) (q (w 0xd605f805f08ca 0x33a202fc3cd0309 0x60c00c40719a26 0x30641f87590e6e) (w 0x175a07ac2471131 0x91c48a88b105a6 0x1b3c20840f581ea 0xd140788a690203))) (q (q (w 0x3c604e80350946 0x40604e83450201 0x102c42b83af06a5 0xd425184411576) (w 0x2fc078802d00da 0x107c202866e8207 0x5ac0bb81030856 0x2fc1a2802d07ee)) (q (w 0x40e0788035093e 0x1244f48bc10451 0x20fc06080c3162a 0x5d40bb81790f52) (w 0x7405f80d502d6 0x1094215842d093e 0xd14208813708fe 0x27401a84a30206)))) (q (q (q (w 0x104c2d882328183 0x2c842b38ada8283 0x1c1c3c3842b082a 0x1240388b7707da) (w 0x11fc06080f70282 0x276421281370856 0x40c56384110826 0x741a2888501e2)) (q (w 0x1c604e80350946 0xbac675805b0179 0x4dc190805f0092 0x280404e8007068a) (w 0x7403884a301aa 0x128c500405b806a 0x184a02fc03500e2 0x4dc2288321021e))) (q (q (w 0xd41a2805b00be 0x74038800701fe 0x3d202dc09d017e 0x4dc23f810f0d66) (w 0x329c0808411075e 0x1c07f805b0122 0x7401a84a300e2 0x2fc220834501aa)) (q (w 0x1e3c15d401d813a 0x2741b040358116 0x17e04e84be80b7 0xf1a038c09d026d) (w 0x2743d540c1813a 0x3d604e898e81e3 0x264207bc09d16ed 0x27459640ff813a))))) (q (q (q (q (w 0x40e04e8a408203 0x4200ac09d0029 0x2741f34011813a 0x4de04e8c2c821f) (w 0x32c20a0c09d0a11 0x27464c415f813a 0x5d604e8bc282d7 0x36020bbc09d1ae1)) (q (w 0x2744f54179813a 0x61604e8ab88307 0x1e220e1c09d0b25 0x2744bc41eb813a) (w 0x52604e8148841f 0x1a42114c09d0d39 0x2746f9425f813a 0xa0e04e8c9684cb))) (q (q (w 0x2a152c09d0911 0x27416d400b813a 0xb2604e8b9e8577 0x108a0fdc09d03f5) (w 0x2740cd42db813a 0x47e04e811e8337 0xe2216ec09d1381 0x27401f430d813a)) (q (w 0xc8604e8482807f 0x162a019c09d0065 0x2747584331813a 0xd7604e8b30866b) (w 0x2e21afc09d0c0d 0x27402840b9813a 0x4ee04e813a80a3 0xa8a14bc09d052d)))) (q (q (q (w 0x11dc736409d813a 0xf5c21f83f3091a 0x3ac4ff8b248547 0xe2624e8d1a86c3) (w 0xe2e5de801d1d5d 0x1cbc0e98eb50801 0xcec19c87b90a3e 0x2efc47143a1867e)) (q (w 0xf1e20a85b50cfa 0x1cbc56283fb0e06 0xcec19c87b90226 0xe8411a88a90b2e) (w 0x1c0c10a83c68743 0x1cbc562840107f6 0xce43dc81130a3e 0x22a42cb833f0676))) (q (q (w 0xe8646083a10092 0x119c57b82ff1769 0xbfc27643c785a2 0xf364548bb50f66) (w 0xb2c16985dd11c5 0x1bd41e38801079a 0xc8c3a28711132e 0x2322191c8a901d6)) (q (w 0x27643a6806d06a6 0xcdc19d805f0842 0x17e1c5837f067a 0x91c464820f0df1) (w 0xcec02f880101b6 0x23141c5837f067a 0x232202fc3a10646 0xcfc568420f8cba)))))) (q (q (q (q (q (w 0x22c46b4323867a 0xcec083435380be 0x1d3c1078107867a 0x235c1a983230f36) (w 0x1734191405f80be 0x25fc1d8420f8116 0x15b44e789688647 0x1d942ac8553055a)) (q (w 0xb4447188010752 0x234c19f833905a6 0x1cfc3d882cb00be 0x17a411a8b150e22) (w 0xea43b285530ada 0x2b642ce85b50672 0x83c46b833f0762 0x22a419d805f11a6))) (q (q (w 0xec456c8b2880bf 0xcfc30c845a86a7 0x130c1c543a1867a 0x1ee43a78106878f) (w 0xf4e43580c0879b 0xcec107835311ad 0x17e02f88db067e 0x83e5948aaf0ef9)) (q (w 0x41e3838747020d 0xd4e04b83cd1191 0x44a1f3c08b0c7d 0xd4c19e833f1a12) (w 0xfee2f888a887ef 0xefa202c3131d05 0x542208c33d0672 0x1c444cb87b114b2)))) (q (q (q (w 0x108e036837a883f 0x1004212c72f0f71 0x10a6041833b0672 0xdfc1c584bb01e9) (w 0x20840ac87dc81eb 0xfee45483fb081a 0x4244718ad31001 0x185c24a83fb0c76)) (q (w 0x10443dc845b0e86 0xd4c19e833f0672 0x6f21fdc05f1122 0xf3c30285550516) (w 0x200417083f708b6 0x12bc26184c511c6 0x23041fd88c50716 0xcf4422833f0852))) (q (q (w 0x15341a988a90692 0x3bd476441bd90ee 0x130c32743499152 0xd2446d8b8911c6) (w 0x1c443b289430ada 0x116c58a83a90c2e 0xd4c19e833f0672 0x21da1a4c1bd11a6)) (q (w 0xd261a488c10852 0x18dc2b6864f11c5 0x1d9424a8943095e 0x116c1d487430c2e) (w 0xcf419f83390f72 0x23140de88d306a6 0xe841a941bd8692 0x83c46d433d91c6))))) (q (q (q (q (w 0xcec46b82eb1a1e 0xd4c454833f066e 0x17c44881bd034a 0xcdc083867e841f) (w 0x41e02f88911152 0x160c5198e230c21 0x41c46d8d0f052a 0xc54107865d1192)) (q (w 0x69419e83531152 0x41e0de805f1122 0xb0411582cb1d35 0xfdc0c481d304d2) (w 0xfb4229851f0e0e 0xcec19c865d11ae 0x22440de88a9067e 0xd4c08388d300be))) (q (q (w 0xdea02fc3cd1192 0x4ac0a7410781ba 0x1a6c28f412b80fa 0x5dc5bc41bd8b2e) (w 0x5344a984ec82ef 0x201457b88e6841f 0x53c4a987b08457 0x5ee0bd8a8e866f)) (q (w 0x28fa0a6cb1b0299 0x2a8c49d433981f6 0x5d219dc8bb1146 0x5643f7433d81aa) (w 0x6cc18b88ba867f 0x16f42dd866512fa 0xecc767814a862f 0x187c18b859d07f2)))) (q (q (q (w 0x9c2958867123e 0x1804479805f0516 0x110406a801d08b6 0x36d42a984a50956) (w 0xe342b6839f0596 0x14ac061864f0ca6 0x1e54562892d1266 0x1c441d487650226)) (q (w 0xc7a0a5cb15132e 0xa2e2ba85530722 0x5840b38ac110bd 0xd2602f8b6a862f) (w 0xea1a9cdd91cdd 0xdbe1b1836f095a 0x1a043b7810d0b01 0x6242ac836f0d0a))) (q (q (w 0x17c0538b8d06a6 0xdee26982b286df 0x89a060c0c10949 0x132c299422786fe) (w 0x109450a438d8716 0x22ec2b083f28743 0xfde3798832879b 0x138c34b82151445)) (q (w 0x158441987b915ae 0x6e459b8a2287f3 0x2b5c34b826d03e6 0xf6423184e3079a) (w 0x20cc48f88670f72 0x25c1e6c05f0ac2 0x4be0978119014e 0x270c27681b90161))))))) (q (q (q (q (q (q (w 0x118a058c7110d32 0x55c1fdc5611a5a 0x1754419440d84d2 0x55613481550823) (w 0x240c04b819d0541 0xf7c200419d881a 0x16646ba83490572 0xd2c30f893b0b76)) (q (w 0x219c0538371181e 0x3c00b8ccf123e 0x77445d83150012 0x51c6ba41dd9266) (w 0xd6c29384d70693 0x13d41e883e106aa 0x1e4418a81dd09ee 0x1ee43da872f0cba))) (q (q (w 0x333c134812f07da 0x314004800f002e 0x103448188f3012e 0x14620cec19d1176) (w 0x67402487b90d2e 0x23cc481840d1026 0x1240e68dfc833b 0xbac1be87911876)) (q (w 0x1b0445d854d0cba 0x9a404b82a707e2 0x240078017199e 0x2c7c54e8524839b) (w 0x73404b84a9095e 0x3c00b8ccf033a 0x153a0cec0c50012 0x9a451f81b101ee)))) (q (q (q (w 0x67432e81130f2a 0x3c00b8ccf018a 0xf320d8c0970012 0x25c05381cd9a5a) (w 0x32b40a08c7283bb 0x6945018dfd0b12 0x3c00b837d0ea6 0x153a1a5c65d05d6)) (q (w 0xd2c08987950692 0x11c402481dd012e 0x9a449988bb062a 0x240078017199e) (w 0x314097819d0cba 0x31343128cae8693 0x3ac036808f04fe 0x55440943718302))) (q (q (w 0x62411a82670b9e 0x7b41b88cad045e 0xa04075817d0302 0x11c402483491146) (w 0x9a404b88bb062a 0x67432e8933001e 0xdca0aac1b11206 0x104c1b18cad0312)) (q (w 0x283c451827101d6 0x1b432e84f10d06 0x110404b800f0012 0x2fc22f8903018a) (w 0x1c9422e893a82fb 0x116c05e80dd1026 0x283c148892d0a56 0x240c0628441012e))))) (q (q (q (q (w 0x6060be80bf08be 0x228c075817d0179 0x5f622f89030302 0x6060be89e70091) (w 0x12449984a1135d 0x5f402481d10cba 0x3ac0dd41818302 0xd8c54d849b0312)) (q (w 0x13c4207840b00da 0x11425c419d8882 0x17c1d889ef1536 0x1d0c4f7819c808b) (w 0x2fc49987b90762 0x12422f8903018a 0x11640c082db02fa 0x11205fc65d002e))) (q (q (w 0x24cc48f8867014e 0x22ec3c8826d0cba 0x2d1416040c5812e 0x1e4413480c50312) (w 0x1c1c0248c3b1176 0x4e2062c65d07da 0x9c402f891f10ce 0x25c02480c51146)) (q (w 0x44a062c65d1266 0x8405e417d93c6 0x3a1c1d48693056e 0x219c16782cd0d12) (w 0x295402f88bb123e 0x24cc0eb88bb04e2 0x5f418383050cba 0xc5404b827101aa)))) (q (q (q (w 0x36c52a417d9176 0x55414e82808303 0xb440c0419d812e 0x5f406380cd1026) (w 0xa9c0ce80971176 0x288a0bec12f017e 0xf2434b81d30416 0x3ac2ea41818f72)) (q (w 0x6041c68903033b 0x9c4153865d05d6 0x34b41fb88131066 0x31404b800902fa) (w 0x8bc680841282fb 0x114c3f78363011e 0x361c094818906de 0x8d40dc82cb0c2a))) (q (q (w 0x219c00b848d07e6 0x14ac45d8315123e 0x24cc49683ed0e0e 0xd2c1d88ad912fe) (w 0x3140be88a303ba 0x25c09780bf0cba 0xb542348b26817f 0x9a40aa829d07f6)) (q (w 0x24ca062c097017e 0x19742fe81558a56 0x5f649681130f2a 0x14a420f879d0bf9) (w 0x69470c83870596 0x37426f804902fa 0x22ec48188f31026 0x6060ab81cc82fb)))))) (q (q (q (q (q (w 0x17e40d8c68b0ee1 0x12dc4bf81290102 0xf6405e83bf096a 0x24b439086030762) (w 0x374479891f10ce 0x197417541bb80be 0x6c20eec1a5070e 0x25fc09480810be6)) (q (w 0xefc0be84b5096e 0x180c1d883d9017a 0x2449687210376 0x23cc48f8867014e) (w 0x3740628097017e 0x77402f88131206 0x204c06e84df0092 0x25c05f88f30012))) (q (q (w 0x25c05381811206 0x6060ab841082fb 0x22ec3f780770e61 0x228c13888f302b2) (w 0x3ac0c0881307ee 0x2fc0be88a304e2 0x385a0bec903012e 0x5f406288bb168a)) (q (w 0xa820c0c3ed0e0e 0x6c6451881301b6 0x6c456480cd0399 0x25c09780a70302) (w 0x3160be845f018a 0x23cc06e83e71205 0x244418a8847041e 0x204c0628523018a)))) (q (q (q (w 0x5643f788bb02ae 0xc5410240cd8596 0x334097c8a30a46 0x22ec0ab8813018a) (w 0x5f606a83d8819b 0x33406285230586 0x204c45d812f04fa 0x45a066c0c502ae)) (q (w 0x130c58f8663038a 0x1a0414f810c825f 0x247c43380a700de 0x24444ae8db1003e) (w 0x24ec19f805f018a 0x16842bd8697025e 0x22ec066800f013e 0x2d0204fc0c50a46))) (q (q (w 0x148c2bd869702ae 0x240c45d8315018a 0x244446a8049013e 0x5f445d8315018a) (w 0xdea04fc0c50a46 0xb44086c52304e2 0x55c40981a91176 0x314066809f1146)) (q (w 0x3360ad81a8813f 0x27c42880a70799 0x18b4499412f818a 0x22ec4d284fd0116) (w 0x31404f88331222 0x17c258409f825e 0x1602f800482fb 0x1a320c0c05f0d15))))) (q (q (q (q (w 0x17c5c341b180be 0x71602f87168377 0x1a020eec05f0e39 0x17c34241ed80be) (w 0x82e02f8bce840b 0x12ca0c6c05f0319 0x17c726420f80be 0x62e02f818a845f)) (q (w 0x2eea140c05f1d7d 0x17c743429180be 0xa7e02f85b8853b 0x136a150c05f0bbd) (w 0x17c19942c180be 0xb6e02f841685ab 0x1912042c05f0109 0x17c1cb433380be))) (q (q (w 0x7be02f81ee867f 0x4e2015c05f0055 0x17c1d6413980be 0x7ee0f481fa80bf) (w 0x2a6a1a4c42b06bd 0xc5402486470286 0x10644998189034a 0xec44f788bb0cba)) (q (w 0xd2e216840e8287 0x50c33087ef0112 0x2fc1e58b15132e 0xa5c69683d8817f) (w 0x19843f780891292 0x2c544cb83cb11ba 0x2fe05f801d01aa 0x50e40f82091445)))) (q (q (q (w 0x1f4441588190665 0x270c180821a8413 0x1c4436c814f06bf 0xdbe3dc8b150d2e) (w 0x103a1b8c3771401 0x2443a98d9f0bca 0xf2c0e54373834a 0x12dc4dd82e4870f)) (q (w 0x17ac18f85310b6a 0xec203856d0c32 0x33a42b58565117e 0x6240b0881b1166) (w 0x8d41218239047e 0xe1c036821b1536 0x1240ed8097054e 0x1ed43d28b150db2))) (q (q (w 0x86e1e5837307da 0xec06e81571021 0x10ec12185db1062 0x4d211cc8b9062a) (w 0x8e41bf8b3d08a2 0x72c036843b01aa 0x4c10d88b9062a 0x25c17583730092)) (q (w 0x11041df41358796 0x9c012803b052e 0x6046748c230fa2 0x2a6c64e8189023a) (w 0x10c009806d135e 0x1b6474287e70fa6 0x9b413981cb162a 0x1fb418a84710c8e))))))))) (q (q (q (q (q (q (q (q (w 0x12474281350fb6 0xf2c04b82eb06e6 0x54406a8434804f 0x2443dc81358d2e) (w 0x9c04b800f00da 0x15da013c65d070e 0x1b8c11a8189091a 0x292c510823306c6)) (q (w 0x9c04b83cb194e 0xfe202bc05700ba 0x12408c80271202 0x22e210dc5e300ae) (w 0x12410d86470cba 0x15e08c85e300ae 0x20ca10dc9010285 0x74410d88bb0bb6))) (q (q (w 0x1b404480910092 0x80210dc5e3004e 0x80645c840f082a 0x8e62f181d11202) (w 0x2e440f082671b3d 0x8fe52581a51cf2 0x138a133c5c904cd 0x6240d78373823a)) (q (w 0x74c0f082671b3e 0x13ac73e41af86c6 0x8fc0d7806315ba 0x197417583cb194e) (w 0x8e44254063812e 0x9c1e580630092 0x15c10d865d0bc6 0x18e1e5834a80af)))) (q (q (q (w 0x1a0a02bc21b00ae 0xcd20d7c3cb000e 0x6940d7838908a2 0xa5c0a0801d022e) (w 0x1c0488ca71292 0x15c04b83cb0026 0xd541ba80c08283 0x15f2060c013052e)) (q (w 0x25c00380c1003a 0x1ee403681348437 0x25c007821b035e 0x102c6ca8562826b) (w 0x17ea0d7c377185e 0x28ba10dc06d0112 0x74410084b90992 0x193c0ac84150092))) (q (q (w 0x103c1b1855f092a 0x11ec0c4821b0826 0x741968385022e 0x1b640d782970882) (w 0x2fc3dc8b150e86 0xec32e82eb06fa 0x25c1e5800f0026 0x15c0a081350092)) (q (w 0x11ec0384027804e 0x9c1c589ed0182 0x4c02b8141026a 0x146c44740278796) (w 0x32aa05fc48d00af 0xf2c580800700ba 0x13d202ec0270122 0x4c12f807108a2))))) (q (q (q (q (w 0xf2c048840f1292 0x13b4128878c8183 0x2c543888117891a 0x17602e80c0826b) (w 0x228c45083a5111d 0x3ac06587b28183 0x4642f180be8197 0x8d401380970262)) (q (w 0x2441c341419442 0x8061e58d8e835f 0x30606080eb077d 0x80412f84f50882) (w 0x5140a0865d035e 0x103c1b1841500ba 0x4c0488ca71292 0x30202ec0270796))) (q (q (w 0x149c209841506c6 0x1104228847b028a 0x72c013850309ea 0x103a060c65d0796) (w 0x4c1e580c100e2 0x22e455189368183 0x18c06041419142 0x97c0c1837080c7)) (q (w 0xcb2060c05d0026 0x74473141af88f6 0x6ac58a86d90403 0x9c00384070856) (w 0x224036805d0092 0x25c32e82eb00c6 0x149c24e81ae8357 0x13d404b81ab1402)))) (q (q (q (w 0x3e02e83cb001e 0xe7c36c8a310401 0x12432e89e1162a 0x97c044806d00ba) (w 0x30401380130306 0x34a007c063001e 0x2c5434c81310232 0x12432e8027001e)) (q (w 0xc4c45c401380ba 0x4c15a88310a36 0x1240988119012e 0x3e007865d00ba) (w 0x195c1a9856d0b85 0x1e3c1778bda8027 0x1760d28a32804f 0x2c52031c3231b69))) (q (q (w 0x4641ec4089853e 0x6fc18785c08183 0x9dc1e7848d0f0e 0x80c3ed40d387da) (w 0x347a098c8b71176 0x3743e7418382b2 0x22c016864a8357 0xb1c0e3800a805b)) (q (w 0x356c4ce41af8462 0xb40038d4f035e 0x148443641af8346 0x67c45686f1037f) (w 0x265c1a88009000e 0x3541188235162a 0x68c01681af01fa 0x2669683f8800f)))))) (q (q (q (q (q (w 0xc1a016c3b918f5 0xf6207ec3050096 0x4320cfc4630556 0xea0d1c2d101b6) (w 0x4341b380d502ea 0x142a086c52304e2 0x76c45c41af808e 0x86e0f686888403)) (q (w 0x228a11cc63310ad 0x16cc074423f84e2 0x3372074c06b0b06 0x9c41ed42778e4e) (w 0x2af44e383fe852f 0x327477280488557 0x35c0c042b5846a 0xc1e523804885df))) (q (q (w 0x204077c20501dd 0x8160958db112ba 0x20ca191c26b0091 0x32b4024432d899a) (w 0x8cc0e382c88697 0x28ac50a41c78462 0x8ce716851a8463 0xd21aac12f0eb1)) (q (w 0x74252403586f2 0x12200ecaf906ea 0x186418f4367811e 0xdde12e804886e3) (w 0x15fa044c2450111 0x204105437d81d6 0x840118452870b 0x12c026851e8047)))) (q (q (q (w 0x13606a857a8097 0x22c212bc2570091 0x1d721c3c2e30b7e 0xc5419741c5838a) (w 0x1abc4b2831a865f 0x12c0a743898ada 0xe3618a867e8097 0x1b1a1cbc8650091)) (q (w 0x65e0cb839f8302 0x33ea147c329051d 0xc6e2b6831b12e6 0x1d62054c5830151) (w 0x3ac71540c5818a 0x1e5411f862a874b 0x143c3f7423f8226 0x1bb43f243ad9222))) (q (q (w 0x1f6c2b482588773 0x1ee43978af3053e 0x1240e8821d0312 0x11d210ecb150db2) (w 0xfb43838351051e 0x226212cc11313c6 0x2072147c8a106ca 0xa7e1f588990d3e)) (q (w 0x9621b2c1571c59 0x58410f43bf9112 0xfac40e421f82c6 0x245416983608797) (w 0x33721b0c8991052 0xc5415143cd838e 0x20f445088a30547 0xac21e8c88f1136))))) (q (q (q (q (w 0x8dc05842b19d66 0xf6e1a881db162a 0x22b21efcba71825 0xf321f0c8b1073a) (w 0x1b41e6c1a504ee 0x1a5c1ec814f01aa 0xfde09683e78f72 0x5b645380cd02d9)) (q (w 0x22fc45383151579 0x6e444d8a0887f3 0x8cc32083f304da 0x278c2f1855b017e) (w 0x8ec1f543fb8226 0xa3c17080ee8477 0xfcc0b282730b2e 0x178c2ad83fb0466))) (q (q (w 0x4b4135857f0476 0x278c319808100fa 0x55c2f142338226 0x8cc44780570352) (w 0x278c02483cd07f2 0x44c13580d500da 0x15e096857f0c66 0x2c92119c0d50b41)) (q (w 0x54c40e815b0da2 0x3ac55f83ca8477 0x11bc0028735089e 0xed42e38d29024e) (w 0x20402483cd0282 0x18cc1ce80d500da 0x19e4095812d0afe 0x287456286970e22)))) (q (q (q (w 0x22c08987b9162a 0x55c546400580ae 0xb4c1cc80578bfe 0x1c44458889904e2) (w 0x16b423a428f962a 0x1c441f38e2d02ae 0x2b9c29c4399962a 0xe6402480830666)) (q (w 0x22c4147890910aa 0x38b41198958851f 0xf2e5a280508733 0x20c1998ae70f79) (w 0x1ee434b890910aa 0xb4c02b85d687f3 0xfe402483cb1132 0x24541478b150e22))) (q (q (w 0x1062002c0051162 0x46a02bc3cd152e 0x278c04682850596 0xc54119895d0d5a) (w 0x1b419e411b825a 0x2a0c600873a8467 0xec22385bf01c6 0x1b403d807f02ea)) (q (w 0x18cc3a7879501aa 0x4b43dc81130afe 0x10ac46780f4851f 0xf9c1378048867b) (w 0x9be00288ad1d82 0x165c1fb828f0091 0x9be712826f000a 0x22b447b8aa31129))))))) (q (q (q (q (q (q (w 0x15fc11986328797 0xec633829e8467 0x1a5c38883cb0466 0x44c3dc8b15143a) (w 0x122137c00504de 0xa7e46a811b8236 0xa0437243cb9172 0x10bc149427584ea)) (q (w 0xa7c45642939e3e 0xfe425383f287f3 0xfe600288ad062a 0xfee04887551495) (w 0x1f3411a84231959 0xfec0b744018a6e 0xb121fdc0d11406 0x25474a8b0f004e))) (q (q (w 0x2a7c0e080a104c6 0xcf42628e6b1402 0xe2c045842b01ea 0x4f41fd813d06fe) (w 0x9bc1fc808b06fe 0x25606a8276804f 0x56c0e0c0dd0ffd 0x1d43ed857f04ef)) (q (w 0xf2c001829f058b 0x9c01d83f70092 0x9bc04582a70a9a 0xd045018292804f) (w 0x8d419b433d868e 0x1314735806d0266 0xe2c045842b01ea 0xe243044337825a)))) (q (q (q (w 0x1be401c813318ba 0x223c45f842b098a 0xdfc257808b066e 0x9c1fc826f0716) (w 0x207427e862c866f 0xdf418a88a107d6 0xd6c1b18aac86fb 0x5ac3ff84d70bb2)) (q (w 0x1cfc235881f02ae 0x1abc4f18a1d1422 0x22fc45c8c670d5a 0xec2c2837d111e) (w 0xfe419b808b004e 0x9be1fc842b04de 0x275c4498acf030d 0xfe4013826f1156))) (q (q (w 0x30fc4b3831e804f 0x17ac2f382350ada 0x2cbc18f41878c32 0x1eec3888965187e) (w 0x61c2da83570f7e 0x1f120c3c619062a 0x61c2578ae309ee 0x61e18a89150856)) (q (w 0x4f61bf813d07f5 0x16140ab8a6d0801 0xe6409e803b0856 0xb2c276870712a2) (w 0x22c18a81a500a2 0x12209ec8e9030e 0x22c487813d07b6 0x24241538315030e))))) (q (q (q (q (w 0x9c458800511d2 0x12bc0c4831a800b 0x4f61c58ce91076 0x1444c82d30705) (w 0x1601388b1122a 0x9e09683f70645 0x9ac0c3c3e70091 0x9be148868884d7)) (q (w 0xc441878047049e 0xf2416a86330afe 0x229c49d827108c6 0xc6e096892710de) (w 0x122191c24f0581 0x19fc24883e70306 0x4b458a86330e22 0x1401388f31186))) (q (q (w 0x204c0ab8560804f 0x4b445181a30556 0xc8a0d1c005004e 0x1f4c3f3867d0622) (w 0x8ea191c153026a 0xc8c0ad81a907aa 0x15fc388807d0102 0x68c1128b150c66)) (q (w 0x14013812d0636 0xa5c26784908347 0x68c47b88950556 0xe320d1c027025a) (w 0x2c5438889111196 0x143439e8a8c852f 0xa5c44c82d3198a 0x24544888b150dea)))) (q (q (q (w 0x28e20d1c0050346 0x192431881db02ca 0x91414782d90622 0x1244cf897502ea) (w 0x1b643ca806d01aa 0x18cc2bf83e70e22 0xfd42a68b150226 0x279a147c12d054e)) (q (w 0xf9c024800902b2 0x1fca155c12d0c66 0x19fc03a83130446 0xf9c47287110092) (w 0x4b41478b150c66 0xa5c00281a30556 0x1b43194223800a 0x144518a9d021a))) (q (q (w 0xf4a086c2230346 0x38b2147c38b06fe 0xf5440e42ab82b2 0xc4c07a803b18ce) (w 0x18cc09a899700da 0x1a401d4135962a 0x1d3c03680f5081e 0x1a609687b90c66)) (q (w 0x68c0868135085a 0x1434488410d8446 0xec0ac8360826b 0x4d43f2808f01ea) (w 0x226416988fd0092 0x43409ac9151222 0x43600281a30446 0x265c447860903ed)))))) (q (q (q (q (q (w 0x22b458a826b0a2a 0x27c20d1c2e31162 0xf4319806900ea 0x3ac07a803a80d3) (w 0x88e319857f00da 0x68c034831b911e 0x6a2034c10d1162 0x15fc45180771512)) (q (w 0x148c488826b0c66 0x122086c00511e6 0x9c14b41a3879a 0x3344504027800a) (w 0x3ac1f5823a819b 0x11bc0d88739089e 0xed42e38d29024e 0x2040b68323019a))) (q (q (w 0x4b4319857f044a 0x265c388812b0cf2 0x2b143dc874f162a 0x2b9c2ff41278226) (w 0x245444c82d30a1a 0x4340138b150e22 0x5b60ad87e08257 0x49c253863d0a1a)) (q (w 0x43404580270256 0x89c1c5402780d2 0x14fc2a0834c821b 0x1414f8296824f) (w 0x896034808a8257 0xa82113c223114d 0x20742bf831301c6 0x226c41e83eb1142)))) (q (q (q (w 0x4b416982d905be 0xfac2f8881c81c7 0x8cc01d80e30446 0x4ac0138225044e) (w 0x14013812b026a 0x38e171826a804f 0x25c46948739027d 0x38407580cd0362)) (q (w 0x1d3c040807d0116 0x14543dc86330afe 0x1a445680e3111e 0x9c17188b11082) (w 0xc03680f4819b 0x153408682bf1172 0x1f6a001c001054e 0xb1431940e383ee))) (q (q (w 0x1a400080030076 0x33400280271162 0x9c45880cd0636 0x160d280568007) (w 0x213414e83df06a1 0x9e041807f11d6 0x15e0ef81810d95 0xc44187824f0561)) (q (w 0x1f404082c080d3 0xb5405e824b049e 0x3d60418088819b 0x41a086c0eb14a9) (w 0x20940ab880505c2 0x10f43f082430bb6 0x65408641079b46 0x1974001410d903a))))) (q (q (q (q (w 0x1243e28c168257 0x1a6411a82cb1dca 0x178c58a848d07e6 0x4fe5018048826b) (w 0x6cc012839f0331 0x1a603483fe83bf 0x4944d781df1535 0x9ac69a84df0252)) (q (w 0x21042a682a7007a 0xf658a86d9115a 0x8dc136822d05cd 0x6e4772804908e2) (w 0xd4423a82350596 0x1ee43838743062a 0x29c19c803b07da 0xbac1538c7d0eb6))) (q (q (w 0x4ac49b8003001e 0x35451f875a814f 0x62401982b7172a 0x3c41d8ce90b0e) (w 0x75c1824033914e 0x8416782c10622 0x1ecc6268bb50252 0x1a64019803b0b56)) (q (w 0x2c5413886970d26 0x29c45387b90752 0xc493886f126e 0x662019c12b05d6) (w 0x1fc140822f0d8e 0x33a419c8168814f 0x12320cccc7d001e 0x112053c36f014e)))) (q (q (q (w 0xb7c16c80a70d86 0x72406240a783b6 0xc0078c7d00aa 0x6941a988068393) (w 0x28fc079813283bf 0x223c45f800f027a 0xc4c0cf8b2481e7 0x4f61f68707023a)) (q (w 0x2c2111c0e702a1 0x219a058c23703b6 0xf6210cc1610432 0x6c2112c0bd070a) (w 0x38611280e701c2 0x1240c080d909bd 0x8d41658ee5056a 0x205c201835108ea))) (q (q (w 0x4a4092883702ae 0x21bc47b826b023a 0x39e1f68707124e 0x4ac27b85070269) (w 0x114407841358006 0x3e4293827b0952 0x11d207cc48f098a 0x1c1c07c803905c2)) (q (w 0xd7402440f987da 0x122112c06d1b46 0x124c0028e3d020e 0x179411280bd01aa) (w 0x149c20a843d0bc2 0xdc43dc872f095e 0xbe42b683ed0f4a 0x161409a80f90076)))))))) (q (q (q (q (q (q (w 0xc09582eb01ce 0x23dc07a893a81cf 0x15ca07cc92710de 0x1ee434b81510306) (w 0x4d614e8c12820f 0x1c1c0a8802707b1 0x9e3dc869707da 0x2a6a113c8891585)) (q (w 0x24cc23a80a7004a 0x87c0928245123e 0x9c113814f06be 0x39c02a804901f2) (w 0x2c5438386970db2 0xa9c2a683ed0f72 0x22e2012c12b05d6 0x25c0958025007a))) (q (q (w 0x25420040258006 0x77c165811505f6 0x2d2c63e800f034a 0x97c57182eb0332) (w 0xc19e812b0b0a 0xdc2013c0250856 0x1e942578b190ada 0x135c5b081ca807b)) (q (w 0x256007835b0782 0x2541f6803d0065 0x97c571842b004e 0x31f42c2833d0332) (w 0xc012812b05d6 0x1e9404a8550804f 0x41f682110c32 0x2b8c2578027117e)))) (q (q (q (w 0xcf42c2819904be 0xbac63e80030856 0x722013c0250256 0x9c095802505d6) (w 0x178c4a68a7e8067 0xcc45c824d03b6 0x3140248b150db2 0xc007802700aa)) (q (w 0x9409582eb18fa 0x54a012c003012e 0x654511815b027a 0x1ee41f986970da2) (w 0x199a013c5e3004a 0xf540ab81330352 0xc04b8025004e 0xa1c05682a0804f))) (q (q (w 0x1bc444d883d0067 0x6e408e813d080a 0x178c1f9848d032a 0x2c5434c87b90d2e) (w 0x1560d4851c807b 0x4743e38bc501c5 0x6a428087da812b 0x25440f815702b2)) (q (w 0x1ee434b888f115a 0x223a013c027004a 0x27e4276405580aa 0x25609981a90566) (w 0x4341b1811d0df9 0x13141e0803b0816 0x10ac2f180950202 0x2b8c1928271095e))))) (q (q (q (q (w 0xc095858504be 0x9401383f5039e 0x4cc0d48a54812b 0x2b8c192809502ae) (w 0xc0e7858504be 0x9401383f50256 0xfac01e88a0812b 0x2ca053c0250256)) (q (w 0x3ac2eb8a9d05a6 0x254299803b014e 0x4ac013802505d6 0x15204ac003012e) (w 0x3ac2ea881f02ae 0x2e544f480f30076 0xbac13881390092 0x21040018027001e))) (q (q (w 0x223c09588b91166 0xc04b8025012a 0x9618983728007 0x19f416988fd00d1) (w 0x245c42f889f04e2 0x1a4c1f68707125a 0xa7434440278752 0x1a66f7803a80ab)) (q (w 0x2560eb85bd0b3d 0x494136818d0089 0x28bc32384710252 0x24dc43789270092) (w 0x75c0fe859e808b 0x604037814e814f 0x7bc06c80d7067e 0x2ce0b986890dba)))) (q (q (q (w 0x16d403182130cd5 0x8d4764836b0ada 0x38e0ac87ea80c7 0x1a5c01281af1445) (w 0x9cc02b40e78f72 0x8540f98047003e 0x1bc4511840502c6 0x1a643dc8697004a)) (q (w 0x7cc0594057962a 0x1a5c09688d50612 0xc5458a86990f72 0x100c23a83510372) (w 0x2ca079c3ed0e0e 0x5643f983330492 0x20dc0ab88170806 0xd4423a81b900ae))) (q (q (w 0x1c1c2e8892710de 0x3e63dc869707da 0x17a43bf856d1289 0x16d40fe83dd138a) (w 0x8d40dc805705c2 0xd4423a87c506ae 0x3e430c8ba7062a 0xea438387b50eca)) (q (w 0x165c2e8800307da 0x16d429784ec81f3 0x6e416b80b28203 0x4740fc82e68167) (w 0x55c01e8837054e 0x11410880b3102e 0x1c1c34c8ac5014e 0x44c1f981b90d2e)))))) (q (q (q (q (q (w 0x1ee41f6852b162a 0x24c449b831506a2 0x1744001892710de 0x110c0ee404581f2) (w 0x14ac347803b0516 0x20443fb880f0072 0xea43b283ed0f4a 0x436431877e814f)) (q (w 0x17bc293856d0149 0x349403980ee814b 0x206441287d10252 0x288c0a780ab138a) (w 0xc01e8225017a 0x10543dc872f0d2e 0xea039c43d0856 0x55c03940ab898a))) (q (q (w 0x7f4053810d014a 0xd5c2da854107ba 0xb4c16c82e109ee 0x1e943da82350372) (w 0xfb41a883f30f8a 0x11418a86190ba2 0xcb2022c00301f2 0x1fcc2cb805702b2)) (q (w 0x1ce49d83510dda 0x7742b8832b0aa5 0xf5c32f8c1d0c3e 0x24dc2db852b087e) (w 0x25fc56c81b900e6 0x1f541a883f314de 0x21bc498893b062a 0x5f401d4073924e)))) (q (q (q (w 0x203c01c896f02e6 0x1a2052c8130fee 0x289418f826902fa 0x217c44485d302e6) (w 0x7f42a08315125a 0x3be433877e814f 0x11cc134820f00d1 0x15bc4b78a25128a)) (q (w 0xfac05380ef1112 0x1d943d28057065a 0x6e458a86990752 0xfcc16c82d30596) (w 0x7f43e283dd0a82 0xc541f687b506ae 0x15e1a880730c32 0x116c145846f12f9))) (q (q (w 0x15c2db892d0a56 0x15041ee81fd014a 0x6e416c82e106ae 0x1f143d287b50eca) (w 0xfb41d4835107e6 0x11403983150c32 0x9bc17240458006 0x13c18081f507b2)) (q (w 0x1d94585859d0cd6 0xbba02bc28d0752 0x7d41ec817301b2 0x19ac02b804f0602) (w 0xea43b28b0b0b3a 0x9b4150404f851a 0x15e1ec8463015a 0xb8a034c6331161))))) (q (q (q (w 0x2be40b540738cba 0x1454215840f0292 0x1ffc57b803b02b2 0x22c41f2881f02ae) (w 0x1d3c1f687b51156 0xf6406a8b150d32 0x1ee434b814f00da 0x17ac2f1831c814b)) (q (w 0x1f6c21e825d02b2 0x22b469a8bc50092 0x10ac6c640a7829e 0x53c03680a5014e) (w 0x1ed445f861900e6 0x1143dc869707da 0x22c41f28a60814f 0x1a643a783ed0f6a))) (q (w 0x1ffc32e87b9162a 0x382c03983d90212 0x22dc05388bb0f5a 0xfb43d288bf0c32) (w 0x53c003008a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127005874454574),(1,2031847),(2,69823066965558152318287987),(3,129204898619527),(4,131951865233455),(5,810744151738220686),(6,136903090692231),(7,14698537099),(8,98967590600843),(9,7261719197535645616398669905223783),(10,98967590600851),(12,657604719695413264),(14,118761685901513),(17,517972787932028935),(18,4362420253),(19,72544035498873317229379649),(20,136904701501641),(21,4169446100797760069666),(22,1630361895557521419),(23,1035947767908278319),(24,157240632279062),(25,2170465433734576264166749732290583),(26,9187514493733734596722),(27,136901345615986),(28,14429650968),(29,1753174),(30,1116992773615870017),(31,75264524660117768198791362),(32,995415378846400626),(34,16643940417),(36,1425454),(37,1288088323876831243),(38,15791237121565339631639),(39,492747977144723490756956546232218559127586),(40,8892371076209278574706),(41,1121528813870096564),(42,30225064149929771279802374),(43,34760565367545313387364378),(44,15906488491),(45,116561924391106),(46,9187564043223428407471),(47,7707615265637448891231962543915036),(49,596749666196792103724871196719),(50,109412029935226482185691215),(52,14630256654),(53,136905372786883),(56,116562259992770),(57,15771107355),(60,819738700904136727),(66,193132550029904561722414415878),(67,100955858448327420332859409),(68,4169414556358378012686),(69,1925234),(70,50032141598742),(73,5792962222025576144920),(74,199018786078765),(75,1794162),(77,828762948495548531),(78,9187564043225642967215),(79,16107331696),(82,8892389109294921416730),(83,16644923507),(84,9187564043225038971025),(85,14563876950),(88,8782565641052585676544873893077039),(89,435608951831528027239567690415940741382169),(90,8486322025807343861928),(91,777520040665260330118545809455),(92,72846267124965993877094514),(93,8892267442283242594333),(94,180238),(95,819718358126952474),(96,1269782),(97,9187577558973267247304),(98,1080984316354281584),(100,119860593033238),(101,391858252256043034),(102,34155844108748124477210646),(103,14020966784803711713345),(104,1053956124540526727),(105,297139765346391497843694501922),(112,1842015681995096074),(113,126454374121488),(114,1396163716931960851),(115,262473513872301926062567522333),(116,9187564043223495475315),(120,132505379938498),(121,4132521082505818030105),(122,4169414564056167473186),(123,9187577558973267239112),(126,172627352502283),(127,136903761952962),(128,1067416887723786296),(129,9187564044875917402320),(131,13824811030),(133,69823509827029160740732951),(135,9187564043225978830963),(136,96768164479022),(137,416),(139,96723215973965198516559932),(141,1040432125343965230),(143,616566985831239834895430254786),(144,13651694059682874056754),(147,202317723639856),(149,16644923623),(151,131951261278320),(152,100954161410884001644273728),(153,136351656902713),(154,247607654820326878592253517830),(155,1121515618656944322),(156,3948053621976506687522),(157,75264524642104469267742834),(158,4362526749),(159,1040455772025577518),(160,1441288235905368170),(161,10469507086),(162,14362787926),(163,12415672380),(165,5050924178592620490187938875727984),(166,32988167618582),(167,19193348110),(168,19193315342),(170,8855491060922825105507),(175,9187564045425740292290),(180,873790146729820294),(181,972891882144678045),(182,113259965956112),(183,124804368777350),(184,1630362445917470767),(185,14905419600110310195234),(186,1040449725315334286),(187,9187469458837106868369),(188,1085488470972596418),(189,8671005642625155195053),(191,968374536943755379),(192,1823976541990764550),(193,113260234137615),(194,1085484072456282306),(195,127005874307098),(197,3689596540212360855586),(198,255045873156951779398740230154),(201,75264524655623515695136942),(203,252553672137058329290067755014),(205,8633900484195738050732),(206,47832447205405),(207,32989174489114),(208,1040455771018895529),(209,1040432129304018990),(211,960749673774033640112840310822),(212,10200997911),(213,684626314036174864),(214,136903627563161),(216,1841990940500246534),(219,7302553858654636807934968194465862),(221,15090724729618878808074),(222,8486020246692380016682),(223,1288072928432455702),(224,83568722706455),(225,7933041317829701451890),(226,1598832848935682120),(227,833264898855452814),(229,132505044336782),(230,1080949680194322450),(231,16174833742),(232,131951059410991),(238,1837523629186318408),(239,571986937841323070591821987955),(241,9187514494833246453960),(242,74962293200719307437859016),(244,1121522765482541251),(245,1121516718302814411),(246,1751918947952836614),(248,282280555164973319511150526504),(251,9731309592),(253,9187514494833112236232),(255,117659958435863),(256,128647155802155),(257,12322934004626561294353),(258,708129208706829544793724616722),(259,8634112154473709068352),(260,702640711069458460),(261,224852409802758),(262,1121528813870252205),(267,3288653839),(268,11142914320168420458531),(269,247603725516224686323537100806),(270,72541969292388728630951950),(272,886435798775101724901966872623),(273,157233853874183),(275,1080977164629041167),(276,8892375595202806931601),(277,10552501493742019657754),(279,411077715827796721407849408258558233034758),(280,1292577078822617135),(284,981864992377716750),(287,594281949503914164043419377776),(288,819713960415805457),(291,50033282596886),(294,9150666053121085014076),(298,517964540789882906),(299,132503030833198),(300,4243228573493642059822),(304,1044962122311065646),(306,995414829090488477),(307,72542301482442081034174579),(314,282266651374322593258453221391),(315,79720432009239),(316,75264524655616365983866994),(318,100617327632498),(319,131953543487632),(321,121509458231453),(322,172629432999986),(325,113652235457531251960594505),(327,1058472920455176386),(328,1751930493898776586),(329,132505044279470),(330,1085496714558021798),(332,120410953375858),(333,3948013103325701685262),(334,213857293524998),(337,36271980955053269495324706),(338,72846451475293346767110286),(340,8486475169637500330190),(341,14630920219),(343,136905640812658),(344,421967084667289578646179748031015021772834),(349,8486497688185728516296),(352,2028401909194627655172777406709766),(356,98967926169768),(362,3689704634850291875874),(365,15053052125886106181711),(366,1121523864255873208),(369,14630256667),(372,2434136759790973803798492227059736),(373,15705333875),(379,1121523315305160857),(385,16443531378),(387,1044962120432017454),(389,284758249185828961998302756910),(390,9187564045425673101506),(395,1612415116274950179),(396,72543592907666668718784627),(400,75264524642107217510154355),(402,119309226369078),(403,117112149532786),(407,4362526745),(408,9187564043223227007144),(409,450395700019347473),(410,990910679506084034),(413,1441288236308021360),(420,75264524637600319951880306),(421,1053933581800390702),(424,532528),(426,1080939785864765552),(427,208914994790460),(428,136905372541104),(434,14630985755),(435,113809185431598),(438,1666466566462398514),(439,35737349513230),(441,4026875933),(443,132503030603822),(444,136905641074802),(445,252231819058167830),(448,9187473961335276142736),(449,532536),(451,981847946860093504),(453,127008090284239),(454,11806956645352945360961),(455,1121523865061326963),(458,117659959230555),(459,1121528812326428718),(461,9187564043225575850098),(462,157236270325807),(464,43985767284783),(465,136903225057395),(466,517963990832963639),(467,1121528813870293106),(468,420),(469,7969475375035735818254),(470,1080983767000940623),(472,424),(475,75264487744112722489966707),(476,981863891188006977),(477,10552357351066153181238),(478,12175256455500821782538),(479,4243260101991917428791),(483,136904701567183),(487,4362534960),(488,8855491097757001596982),(492,213014),(496,1288149354020339759),(497,1080983764853071919),(498,14021083914121373245469),(500,9187460451637516640371),(501,12215099446),(502,413),(503,136903963369553),(504,8486488680436113793171),(505,4362567736),(510,8634112118189757825074),(516,132505044328562),(524,824250001341431923),(531,1121528814205788361),(536,15237983500606471004177),(539,1121523865396904051),(549,9187496482082192269426),(550,12470404365078758055954),(551,12470512451469814947858),(553,517972787932479526),(554,75264192533156598530596979),(555,62129588469840),(557,63779392733266),(561,4026941466),(565,14021083914120836374557),(566,891425033308082321392344514600),(568,58827899027503),(570,21475369016),(572,6789226027889065426992),(582,4362567728),(584,113260167282749),(588,1540279456911376406),(616,1053921485226065969),(620,1121528812863414441),(622,93700311349754512615596054),(625,4026875930),(627,292764765258956817),(639,226503757889592),(640,5301780497),(642,927827844632526872),(649,63779392602162),(650,119860593033280),(651,932341891634405515),(652,1288077327485755417),(653,63225945579546),(656,157235464552465),(657,131956025983003),(662,194620672491619),(666,9187564043226381426802),(667,8892384600201830457510),(686,100063208980507),(688,131951865233469),(700,9187559539076192968818),(703,745494),(711,1121528812863619241),(712,1080992019110232232),(714,569518312461471699435135221875),(724,67133519155187911042231414372339908647),(725,1396179112242372646),(727,9187564043225643245683),(739,1558304301049856079),(741,995413728974577778),(747,35737886449686),(750,1121528813870055577),(753,1278013),(763,6107357209),(769,463919145969901590),(773,1745010702),(774,11142914397690499817514),(775,9187564043223428407410),(778,101167351169050),(781,7505070978810781986970028349177906),(782,1121528813869965426),(785,4169319980767075581969),(788,292766964282245137),(792,58827227914266),(793,745486),(799,8634044614227690414194),(801,136904768413849),(803,58827899002906),(810,1121523865061097589),(812,292764764923469850),(813,292766964349485082),(821,517973337956999210),(827,3506289),(833,8486466158039661658246),(843,3514655),(844,3547451),(845,1053968764360220736),(857,1121530462063755417),(866,1085468127255666827),(868,4362469405),(873,252231819058135054),(876,3547439),(878,2271877479334687806636249575604240),(879,75264524556531677361733805),(881,8855495627750747005067),(885,13577312602188029632529),(886,7583834129),(890,3547447),(895,824254950418817166),(904,3547457),(905,3318099),(912,8855473096552094556231),(913,12212194965348715659298),(918,3481935),(919,3514703),(929,3514711),(935,3514715),(940,1080944184179867760),(946,3449191),(967,15705358563),(968,4362485802),(971,3449203),(983,72845455409661261185933454),(984,175926222979120),(985,157236001693722),(988,428),(990,157244793782286),(994,66528171753532),(996,995408229000396939),(997,1121514518809354390),(1003,62129588420650),(1063,927821796849270862),(1067,981864992377716826),(1076,1237006),(1078,4295196688),(1081,576949579437753854169768378502),(1088,1085496168560664777),(1092,7583834159),(1130,6107439151),(1151,10552573555734373138534),(1152,62126769537071),(1155,1121528813870317752),(1190,1360149213027319825),(1192,3383583),(1196,157244793782294),(1198,19193880598),(1208,104580717454789893650120730),(1215,3481959),(1227,3547423),(1229,11142297321521979711530),(1233,481935192270168081),(1235,12322933991431280402446),(1240,113812742217870),(1244,136904701403248),(1247,9187564042676088807631),(1250,126450682527768),(1252,1121528814205984944),(1254,157240296857617),(1259,13893132430),(1261,292766964349321230),(1265,3416379),(1266,2580767),(1268,80273610948672),(1271,3481903),(1273,11142315362309238030383),(1278,1612416770911297606),(1283,972895731307700371),(1288,3416445),(1292,8855486620552029077654),(1294,3416411),(1297,19193372686),(1302,360331405596770321),(1304,1085496168627806416),(1306,117657945956491),(1307,8486475169637500305608),(1313,9187564045425672847533),(1314,8597218685024632193230),(1317,1040432130981970062),(1322,517949695034056726),(1323,15503745190),(1327,74962293182675219765354664),(1330,517964540790104086),(1331,126454307012635),(1332,8634058125027579117706),(1334,981868287690989591),(1335,3481969),(1339,108207753172554966517997666),(1341,1121528813870244013),(1343,10536615952),(1346,1080943082922958863),(1350,981884784526180375),(1357,1360145914492403726),(1363,1414189110893363247),(1365,11807033219734508675127),(1374,1414193508939915290),(1377,1080977167783157775),(1378,3416427),(1388,3481963),(1393,132505916866767),(1397,15771320384),(1399,119858981683227),(1401,15975961310915394396174),(1402,10552465435253824553007),(1403,157236001456153),(1411,1121528812863561843),(1412,7870322672226120318008302663680034),(1413,1612345298024603689),(1414,1121528813870227632),(1416,8634112154473641828406),(1418,432),(1421,157783945461786),(1423,136903627784342),(1426,175926222979101),(1427,1080982672120594589),(1428,1630365194696540234),(1429,1121528813870252208),(1433,1450049),(1437,1288113066043170880),(1442,21476352065),(1445,1085494518957400233),(1468,136903963369680),(1472,15906570445),(1474,1121515068766748853),(1484,1121530463808970968),(1486,69521130771167260603596875),(1498,1396163716999209010),(1499,508965587134193681),(1503,1121528814205984976),(1506,157235464585233),(1528,1540294300318351379),(1530,1035948325181448397),(1541,1666466560019808338),(1551,1121530463808970936),(1560,1040450275608289415),(1567,21475369008),(1574,157236001693710),(1582,1085496168627699915),(1587,157236270391351),(1604,1121530463137489065),(1606,85771570864144),(1615,819754099772031030),(1616,1085463728873414798),(1617,1058457524674879630),(1634,1396179110161997846),(1642,8486470663288824971398),(1647,7158124910807975280774),(1661,1396179110161997862),(1669,175926222905361),(1670,1085496166949920910),(1671,1121528813870399654),(1679,113259361722383),(1682,12322888959833724805134),(1684,12765628834750780792858),(1685,113260167282715),(1686,131951865233435),(1687,391843957598208014),(1690,113253993013263),(1694,98967590600768),(1695,1085496168627437740),(1717,121510666248348),(1725,13577348635934797389872),(1729,10552465437457210073166),(1735,113813010899089),(1745,132505177284623),(1748,1121528814071316649),(1750,927841582420713487),(1752,19193880590),(1758,74962293200719305290121384),(1760,13208337187767973437478),(1764,111829881547431942942285874),(1769,4746653365566915461945481910894726),(1780,7600851288121161212048),(1789,124806650757288),(1797,13872496542763753201720),(1805,114363102224523),(1809,1121521114201645228),(1810,15705260147),(1814,14631010331),(1821,1053942371987087403),(1827,11437499296285676986415),(1847,828762948831068275),(1850,8117414155483744403483),(1862,136905573728409),(1865,132506990280849),(1871,21072592925),(1888,119860592492571),(1905,157236001480729),(1910,584378731421040985658298343599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400873 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xbfc3e2846f00bd 0x36f202fc12d023a 0x1bfc12e8ca114be 0x34d45e280490fb6) (w 0x29dc0a7806d115a 0x17c0a7806d1c4a 0x1d943d2828b040e 0x1a6c22d88b70752)) (q (w 0x1ed430c80a707fa 0x1a5c45988bf07da 0x17e00180450f72 0x93470585b7009d) (w 0x1a6c45c805f1176 0x44c3d28ac5014e 0x22dc459884107da 0x11445f86190006))) (q (q (w 0xa0c132801c808b 0x17e0ad8208809f 0x1852053c0eb0bad 0x34402440d98596) (w 0x3be022809681a3 0xfca07cc0450115 0x42618a80d981b2 0x2022086c1e50395)) (q (w 0x24541f982e106ca 0xc5406c8315025a 0x10ac686810c822b 0x2bbc0968aaa821b) (w 0x21410288988293 0x5940568047003e 0x138c0a78647033e 0x52412083d908c6)))) (q (q (q (w 0xc5423a8133020a 0x5043dc8697091e 0x45407c83ed0e0e 0x5243d983ea808f) (w 0x504023803b007a 0xfb43dc87070d2e 0xf607780f9022a 0x11e2a1854106ad)) (q (w 0x6c439c8277089d 0x34a403e80af08de 0x2104456851512e2 0x18cc00f88b905c6) (w 0x1ee43a788b10afe 0x35ec04c8a7e803f 0x11ac2db8457103e 0x7c08688bb0ade))) (q (q (w 0x1e1c3da874f0d32 0xfb43dc8b1500da 0x22c407c88b90c66 0xf445b88bf008a) (w 0x2c3201ec0ef0006 0x4ea022c05b1666 0x93c3d8407d8b1e 0x228c18a851a8133)) (q (w 0xb3c04c40af8a46 0x3be04082228133 0x3e609481250319 0x11e4142824f03e1) (w 0x1ab416581d713c6 0x2574046814d048e 0x43a046c315054e 0x3a2082c321098e))))) (q (q (q (q (w 0x30fc23a82350596 0xe32074c3ed0e0e 0x28da086c3ed0e0e 0x2c1a087c451097a) (w 0x2c6c0a74115898e 0x26e178809a8267 0x6e4129829d0db5 0xd4423a809501b2)) (q (w 0x219c499852b062a 0x2ca09dc3ed0e0e 0xd4423a852b012a 0x6b447888050167) (w 0x213447582110cba 0x1ee434b83ed0e0e 0x9b407c41498ba2 0xc5447884711536))) (q (q (w 0xdbc0a782370cba 0x2c5436c87b90d2e 0x44c56281490092 0x3e601e88eb11de) (w 0x1e44271826d0269 0x1fc18a8351042a 0x23bc0a4804901f2 0x44c562884d11d6)) (q (w 0x11b416340f9807a 0x2f40dd80d50ee6 0xea43b287b90d2e 0x85c14e81a6826b) (w 0x2c2c09481350046 0x11d429580d90596 0x1974478831506a2 0x1d941f68707109a)))) (q (q (q (w 0x34aa09ac5d10752 0x2f40a780dd0a0a 0xccc3f087b90d2e 0xb0a0a4c84d11d6) (w 0x180413482ff028e 0x53c06a8cd50882 0x1e5c3dc8697017a 0x49404241478752)) (q (w 0x8c18a86ed01b2 0x1974478852b028e 0x8440bf884f0086 0xfc4479884d11de) (w 0x10e11380888047 0x2722042ca450c9d 0xc5416586170202 0xc944838b99013a))) (q (q (w 0x40648d82588113 0x302a0a9c1db0f21 0x59651b80c30882 0x24b40a581211265) (w 0x59c3eb88628243 0x7cc02a414b82c6 0x1e4428d82cf059a 0x247c16a831508ea)) (q (w 0x3bc1f6870710ce 0x5f613887b90d2e 0xadc0da8161032d 0x6361388cc5024a) (w 0x132c0368db11519 0x3ac01d838b02ea 0x4a40c6417581aa 0xe440e2852c832b)))))) (q (q (q (q (q (w 0x6043af85a8832f 0xc14092820b03aa 0x9c428d8aa701fa 0x2c5434c83a90f2e) (w 0x1eba0c0c18f02c2 0x53a047c42f011e 0x1a5c056828904ea 0x1ee4318864707b2)) (q (w 0x63e27e8254815b 0xf6469585211919 0x2aa0ccc7b90d2e 0x13d2055c1a901d6) (w 0x47446588230a0e 0xd0c1a28119025a 0x149c2c68a308233 0x69e21589bf023e))) (q (q (w 0x1220d7c1e70091 0x84413141b184b6 0x6960d28048836b 0x122048c0910091) (w 0x337c02441c583c2 0x7566c780488393 0x1220ebcca10091 0x21cc02441db9496)) (q (w 0x796776804883c3 0x1220f3c6e30091 0x1b1402441ef9946 0x64e108819283e3) (w 0x1220fac5370091 0xa9402441f98452 0x2e005804883fb 0x12205ac0b50091)))) (q (q (q (w 0x144024419b8336 0x81614a804880a3 0x122085c10b0091 0x145c024409d813a) (w 0x5ee0bd80488413 0x122105c2670091 0x2a4024405d80ba 0x83e108821c8153)) (q (w 0x1220e3c1c70091 0x8441494007800e 0x23e04780488423 0x122002c0050091) (w 0x37a4024409b8136 0x77e0ef8048842b 0x1220bfc17f0091 0x22402440238046))) (q (q (w 0x1ce03987b28093 0x195c329836d1489 0x58c076822e8113 0x6444cd82b701ca) (w 0x14f42fe421d85fa 0x3b40f6421f8a86 0x1074043422381ca 0x840b08054844b)) (q (w 0x89e62685ab0f66 0x1952044c4c30111 0x11042ab85130ada 0x35425584a906c6) (w 0x1d9458a86f5056e 0xdd406142298752 0x110428986170956 0x36c3ff84cb0952))))) (q (q (q (q (w 0x3541538bb5028a 0xf458a86f5198a 0x15fc575422d84e2 0x8a426587fe845f) (w 0x51411782ad01b6 0x265c13882a700e6 0xb2c45b803d162a 0x1bd445b8e470467)) (q (w 0x2224057423b962a 0xa9c32e823b015f 0x8a62658228848f 0x1f6a116c2330459) (w 0x8962618159044a 0x8940a281590261 0x3a7c40f822d115a 0x1cbc34b8271054e))) (q (q (w 0x2c5434c88bb0cee 0x87c12c422d807a 0x165c13883a90f2e 0x8b6123822d0467) (w 0x22a123c88907c5 0xb3c10e422d845a 0x12341e7899b051a 0x87658a86f50db2)) (q (w 0x10841e181e50bd5 0x279414241e58b8a 0x95c0bd424998ce 0x23e1bb808e82f7) (w 0x93645880eb14c9 0x1c04075869712b1 0x2c7a129ce2d157a 0xdec12ac14501aa)))) (q (q (q (w 0x194c165827104a6 0x178c716848708fa 0xa9c583816b00b6 0x73c0f280ff15c6) (w 0x8b432e842b07ea 0xada129c08b007a 0x84c0238b090522 0xc5405b816303b2)) (q (w 0x1ed436c86f50d32 0x2c5411d83510f22 0x22c129827107da 0x2c1c087805a83b3) (w 0x37c52a4253826e 0x88c15b40df85a2 0x43c28a42239612 0xaec0fd8179087a))) (q (q (w 0x22ac11684c3022a 0x512087c03d03b2 0x2c544cb810f00e6 0x222039c233054e) (w 0x1e5c1f68707168a 0x84c111410f8752 0x1e4423a80fd02c6 0x43c0a2831506a2)) (q (w 0x1e5c138821f0476 0x1c1c36c86f50d32 0x1cc1f68b150752 0x22c0ec803d054e) (w 0x6cc0b082b080e7 0xf3c67d8311061e 0x87c58a86f507e6 0x43e13883a90f2e))))))) (q (q (q (q (q (q (w 0x1bd434c80b70f61 0x1ca05bc3150e22 0x5d4117412b8256 0x2c544cb8073054e) (w 0x2be15380af0256 0x1e5c10f83bf1221 0x2ba0b0c2710752 0xc040c040af8cba)) (q (w 0x62c2d58bb50c16 0x22cc4208d3501d6 0x5d658a86f504e2 0x13e427d81970195) (w 0x111c1d282e30616 0x165c45988b1049a 0xf1c0a283f50a9a 0xa9c039812b0cba))) (q (q (w 0x55c41440cb84e2 0x9240ce81819012 0xf1c0a280cb01be 0xa9c039812b0cba) (w 0xc32057c0af04e2 0x4ac03980af00d6 0x3ac0ca87b2815f 0x207c112814502ea)) (q (w 0x1a6439780ef1d3e 0x2c543dc89970dea 0xa9c45d88ad04e2 0x2bc09580730a9a) (w 0x58206fc2330197 0x32c06f865d11aa 0x130c0a240cb8b2e 0x34bc12a86d281bf)))) (q (q (q (w 0x1f6c13882a700ee 0xb2c2d780af115a 0x10dc293843d120e 0x1cc2c1806b02be) (w 0x4aa057c0cb0256 0x2bc03980cb01d2 0x14ac04a40738116 0x1ecc094818d0582)) (q (w 0x1bd44cb80eb189a 0x87c0898ac5162a 0x2be1d4879704e2 0x24b2013c0271261) (w 0x6a406040cb82aa 0x11040ab850709ea 0x3a7c30083af103e 0x22ec45c869b1652))) (q (q (w 0xea43cb8b150d32 0x9c40398113158a 0xb4409e89c48183 0x89c0a240ef821e) (w 0x25431080390257 0x1bd44cb82a7065e 0x87c0898ac5162a 0x9c41d487970bfa)) (q (w 0x1acc125812a82ab 0x45c24682cb059a 0x55c0ad85e307e6 0x2c5437a8997054e) (w 0xea43cb8271043e 0x5541f687070132 0x185c1f687070132 0xea43cb852b0bfa))))) (q (q (q (q (w 0x15428d411784e2 0x25431081b90036 0xd441aa831508ea 0x14ac2fe811710ce) (w 0x2b141f6870701de 0x1e5c138821f0226 0x304080800f0752 0x15c422b401b80e6)) (q (w 0xecc07081dd05b6 0x81c594802d0c3e 0x22ec45688b90d36 0x2b141538841116e) (w 0x1e5c138821f0226 0x2240ff402d8752 0x23bc01382cb019a 0x59c065852b021e))) (q (q (w 0x1e5c138821f054e 0x8405740278752 0x2140a28c4d0b56 0x52c04c815509aa) (w 0x265c1f68707054e 0x18042208b150dea 0x40401385fd0c2e 0x9c41d48797005a)) (q (w 0x1540be88f280ab 0x6c039802d007a 0xb637687ea8037 0x185c0a283e901ed) (w 0x22fa02ac5fd1b92 0x1a6c10380550c32 0x1e5c45b88b11172 0x56441440898752)))) (q (q (q (w 0x15448883b9027a 0x1e5c077852b007a 0x9c404481010752 0x15603982a70036) (w 0x332042c4c30109 0x51430d80eb062e 0x9c410f8765054e 0x22e2044c3a90f2e)) (q (w 0x22ec45688b100ca 0x21401e4065916e 0x18042fe84410c2e 0xea43cb80270112) (w 0x154032810104e2 0x1cc0898ac50036 0xcec2618120804f 0x6c1388027047e))) (q (q (w 0x1e5c1f68707054e 0x5c200dc0730752 0x1a6c11089f30ba6 0xa9c45b88bb1172) (w 0x27cc1948cfa804f 0x15613884710322 0x1d9458a86d9004d 0x1cc0898ac50752)) (q (w 0x222449940278036 0x196013801b00e6 0x194042c27102a5 0x63200dc01b004e) (w 0x1ecc010c1290042 0x9e2d580eb189a 0x8944564065828a 0x9c40f8145078e)))))) (q (q (q (q (q (w 0xa9c45d803d1d3e 0x1bd44cb801b0a9a 0x1ee43978b150d32 0x841ec402784e2) (w 0x1bd413882b7017a 0x110458f80d5162a 0xe474686170a26 0x43c16882cb04e2)) (q (w 0xa9c013800300ca 0x1bd44cb801b0a9a 0xac45c4003962a 0xc42088b31176) (w 0x4e4499401b80e6 0x9e0b182188043 0x9c410f88890041 0x2c5436c801b004e))) (q (q (w 0x1cc00183a90f2e 0x25c23588b08007 0x1ed445c8003103e 0x1d3c58a869907da) (w 0x6e0ab80730f72 0xc2fb80971161 0xa8a00dc01b0ffe 0x20c4419882b1032)) (q (w 0x6c001813d02ae 0x86039803d0c6a 0x204440987f70545 0x8418a832f008e) (w 0xf431a83ed0f6a 0xe03980030036 0x8740f6832901f9 0x8a40a280ed01ca)))) (q (q (q (w 0xadc43188111612 0x1b64153819100aa 0x87c58a86990dea 0xb2c1d4879704e2) (w 0x18641fe401b85a2 0x1bc0254021917e 0x1ffa015cb15132e 0x35406d81450f96)) (q (w 0x9c41538cc5176a 0xf64092844c808f 0x5cc06d85f70e26 0x11c58582e9044e) (w 0x188404a86010882 0xff445b869b0c3e 0x1bd44cb88411172 0x44c5628765162a))) (q (q (w 0x1e5c138821f0c6a 0x36a405a40478752 0xd443c8823503a6 0x11c433281708097) (w 0x2b1445c83fd0d36 0x2da02ac2710226 0x8200dc92b0036 0x860398271008e)) (q (w 0xc153804b0079 0x8603982710042 0x154042801b0281 0x2c541f68707054e) (w 0x1b7a00dc02100e6 0x5ac40f402184ae 0x10241ec846b0156 0x10ac0d382e31162))))) (q (q (q (q (w 0x2c5434c83ed0f6a 0x22ac00187b90e9e 0x6c01e80731172 0x11c04b801e808f) (w 0x25a023c01b00e6 0x67c09681810036 0x4f418a832f08ea 0x6e02383ed0e0e)) (q (w 0x1774483807901bd 0x62467d82b70596 0xa9c17582711a1e 0x126416584dc808f) (w 0x5141578079183e 0x2de469e84af09aa 0x3c40d8809d0206 0x11c30e83a71a7e))) (q (q (w 0x160c2e889b9054e 0x2c5437a801b007a 0x1cc00187b90e86 0x16d429a8bbe808f) (w 0x64c29482eb02e2 0x22e40898ac5008e 0x6c0398003054e 0xc0748047807a)) (q (w 0x512025c03d0036 0xf3c11a839b014e 0xf400d8003054e 0x11202ac04b008e) (w 0x241c60f888106f2 0x26e403980550596 0x6c00185d1007a 0x343a001c04b008e)))) (q (q (q (w 0x244200dc16f02d2 0x1b41b386330772 0x11e5858056808b 0x66a025c4d106a1) (w 0xbb40ef40558412 0x76c08881af0592 0x1960d28a570136 0x71470d80a30415)) (q (w 0x6940ed834b0222 0x1ce31a83d080df 0x7cc127828701cd 0x94246846307e6) (w 0x63a03cc11d0626 0x197404588990246 0x223c1f5881d0626 0x281c1db40858006))) (q (q (w 0x8ba044c4c307d2 0x195c16583cf0382 0x3fc11a81e10c86 0x1a0c1e181ef0b62) (w 0x275c0e480890076 0xf40f3865d000e 0x1140344089810a 0x1974044804580da)) (q (w 0x174c2a940698116 0x26c41d783630b3a 0x9443ec81d506ce 0x44c3648765158a) (w 0x207444f852b0752 0x1cc01e408987d6 0x223c45188a10112 0x2c7a039c00300d2)))))))) (q (q (q (q (q (q (q (w 0x31a044c0fb08be 0xb7424582b9057a 0xcd41d185910186 0x13cc27884ef0a4e) (w 0x2243418bf503d6 0x3894007834b0392 0x26c03480d113ae 0x27a437680188133)) (q (w 0x70200cc09106ce 0x22dc00980bd05e6 0x2761d487651172 0xb40258b450025) (w 0x3fc3888765013a 0xec5fa8b150752 0x31400c80170112 0x1b41b380911c4a))) (q (q (w 0x1cc068803d0132 0x70c293401380d2 0x2bdc01d84c3009e 0x35440f81570ffe) (w 0xb8c458857f08d6 0x386c3e440199172 0x72419a807100b6 0x130c31f8579003a)) (q (w 0x1cc009806901a2 0x29a200ec9d7007a 0x1ed400c402d9ba6 0xfb44cb86990e9e) (w 0xb2c1e78b150f72 0xf1411a81e105ba 0x1a0c016805500c2 0x112c06889d7003a)))) (q (q (q (w 0xf4034878f012e 0x25c02280730026 0x93c02b40138026 0x226c41e888f017e) (w 0x47431a83d10006 0x207418988a3007a 0x214450888f07d6 0x36c453640198006)) (q (w 0x1c1c4a8801d82a2 0x77c16582f308ea 0x22c032806d0122 0x1c000803d0cba) (w 0x69452b828f0076 0x572003c0130032 0x77c179864d02d6 0x9841b38091080e))) (q (q (w 0x295c175806f027e 0x6400380d1034a 0xa6009803d0052 0xdc26a82f70015) (w 0x76c1a58a35038a 0x276a005c1a50346 0x1f9413e82510216 0x46c18a891110ae)) (q (w 0x1b41b380910002 0xf1c01480970016 0x1c0688013007a 0x1acc5ce40078032) (w 0x144417a862f0176 0x197464f88991ad6 0x149c1cb888f02f6 0x3fc215815d103a))))) (q (q (q (q (w 0xf404781e51126 0x2e00183eb000e 0x223c00380490115 0x2e01e800b0006) (w 0x16ec1de826d0e45 0x25433585a3060a 0x4c0e980b48027 0x6e411a812d1b52)) (q (w 0x2b1461f83150482 0xac38383830d32 0x2c441f68b150226 0x228444d883d111e) (w 0x4e01e8003113e 0x1f64009855d0481 0x223c00383f5011e 0x2e00580031142))) (q (q (w 0x223c00380490079 0x572009c00b0006 0x10ac1f5807d09aa 0xc003803d0152) (w 0x16a005c0130016 0x4e08a8137170a 0x194432b848500b5 0x16c42d381e1084e)) (q (w 0x7f417680130d06 0x4e0f2800d13ae 0x2b8c0b5838100b5 0x10ac0e780ff160e) (w 0x79404d801306ce 0x2c00383f5007a 0x6651187f48027 0xf471281cf034d)))) (q (q (q (w 0x4e00383f50026 0x7c4008825700a9 0x18fc0e44011800e 0xd2014c9d7005a) (w 0xe5c00a402b864e 0x9f401581850042 0x22c04b8279002e 0x44014806d0472)) (q (w 0x34045809704f2 0x2c0038013007a 0xbac12b8a428023 0x17404d8d0f0662) (w 0x440d28007007a 0x101c10640138016 0x343c7118307038e 0x14401e858300ba))) (q (q (w 0x2c00881a50026 0x235444c4007800e 0xc44780070cba 0x35c16b821a8017) (w 0x8dc11e807f00f6 0x196c099814d0cb2 0x56c3fe800b1c76 0xc4c08e86290fb2)) (q (w 0x20f444d83eb103a 0x2e0038003111e 0x46003865d048d 0x1d450e83e510d9) (w 0x18cc08987b50d32 0x1c45883ed162a 0x46045865d0022 0x210445c82e30159)))))) (q (q (q (q (q (w 0x91c009c0070006 0x2200ac007012e 0x24444d187ef02b2 0x4bc4998759001e) (w 0xf4005800d1176 0x207a006c0070022 0x1f6c0ac85e306e6 0x2c5436c8201129a)) (q (w 0x91461f400f800e 0x341f68707001e 0x4400a80070022 0x26fc583811e801b) (w 0x2840da400f8856 0x317417581a10396 0x160c53d830d1656 0x10ac108800f0023))) (q (q (w 0x38b406780a4801f 0x4545bc816b09ee 0x561f687070986 0x2b8c27b80cf070d) (w 0x5401d803f01fe 0x44c1f68a110e0e 0x34007842b0422 0x56003803d0016)) (q (w 0xebc0a7806d0395 0x22e410081bd05c6 0x18c3f24017800e 0x23541a88d0b121e) (w 0x1a5c3838017005e 0x3400787b907da 0x1c00a803d0016 0x1c108800b0022)))) (q (q (q (w 0x3e006842b007a 0xd4448789090161 0x4c58a88d5062a 0x22c0d380070006) (w 0x3401e80070422 0xc0c6444007801e 0x29ec30783311696 0xf4005800f000e)) (q (w 0x1ac00d4007801a 0xb8c14d88b08017 0x11a006c007115a 0x2c94189897f0a56) (w 0xec43838079023a 0xfac44f83ed103a 0xc447883d1136 0x2864228838e801f))) (q (q (w 0xc2008c4c3163e 0x1cb400388ad044a 0x4e58a89970762 0x20c200ac0070045) (w 0x33a00bc91b00f2 0x59421c8b7909ee 0x130c0ac80170a56 0xfb43da8b150e22)) (q (w 0x1fb200dc3a90f2e 0xe8c29340218a42 0xea43cb84c302ca 0x8c28381988047) (w 0x5400d80210a56 0x35458a89970026 0x3c32e809b0022 0x299a009c03d000e))))) (q (q (q (q (w 0x23bc1ec850101c6 0x4406a8013000e 0x4601e800f0136 0x2c7c50c84550b29) (w 0x3c0bf84c30136 0x4e0088007007a 0x2c9c18c8a45071d 0x1c261895902b2)) (q (w 0x265c00980d501f6 0x4401e800f162a 0x4c40ad8b3a8023 0x360a009c007115a) (w 0xfca00ac00702b6 0x6e16382cb0bc6 0x180c2578b450cad 0x6242b6801b01aa))) (q (q (w 0x541b484530aa6 0x25fc0ac80170a56 0x2c544cb87110762 0x1f8200ac00f0cba) (w 0x2d1416340178dda 0x80c3f684530312 0x1cb4003801706d2 0x8658a87110762)) (q (w 0x180c2578b27071d 0x154c2b6802101aa 0x1cb410187ed0a56 0x5c1b483b112fe) (w 0x3540cc4021800e 0x114c0c480210036 0x5c1b482030fda 0x1cb401d8013002a)))) (q (q (q (w 0x4458a89970762 0xf4003800f0cba 0x5640ad88fe8027 0x269c1c980d2802b) (w 0x94403b841d0dd6 0x217c47780150fd6 0x29bc31a8013116e 0x2c544cb83b10e5a)) (q (w 0x4e003803d0022 0x5e1718af703ed 0x364189815b0fe9 0x5644ac8e2d01ba) (w 0x5c00dcb15132e 0x2c544cb803b001e 0x422008c0130022 0x4428a83b9025a))) (q (q (w 0x3e0098007001e 0x51c04080770275 0x24b447988bb02fe 0x32c00383b115b2) (w 0x3c00188a30cba 0x10644e687ee8023 0x114c0e6818902b2 0x4401d872117e2)) (q (w 0x23cc04f865d1266 0x265c00188a3125a 0x3c3dc8743162a 0x5642b04011800e) (w 0x4429183ad01b2 0x3c45188bb11e6 0x25c007c0070006 0x15e402081768023))))))) (q (q (q (q (q (q (w 0x4c0ad83948027 0x207418986230fb2 0x225444c803d15de 0x223c44988a307d6) (w 0x4400780070006 0x22e403b800c802f 0x3600388ad0fb6 0x863f08bb711e1)) (q (w 0xed43a7804d0119 0x1f9c3f6812d0b8e 0x1c1a011c3150fca 0x8c1288c3f0862) (w 0xaa4220800d0042 0x7a40098b7907de 0x22c00384c30082 0x3600b8011001e))) (q (q (w 0x6a00fc007003d 0x7c00bc0170022 0xf4045800d0076 0xa8a006c00f0022) (w 0x12c0a586ed0fce 0x18d4008801f001a 0x36007803d0116 0x130c0098a850755)) (q (w 0x4e48888f311ba 0x4c01d80170759 0x22ec47989330a46 0x1c01e808b001a) (w 0x22b2006c011001e 0x58c68f88b3041e 0x341d889ef0c1a 0x74468f836f000e)))) (q (q (q (w 0x3e003800d02b2 0x1c69a8a23103d 0x49c07a84908023 0x4401382451202) (w 0x27bc34b800f0012 0x1c1d887b914de 0x1c1f0400d801a 0xfcc1278032801f)) (q (w 0xc4c36483d908c6 0xfac40e8079023a 0x223c41e889b1146 0xb2c73740138006) (w 0x85411a827f079e 0x40d28007000a 0x2002c00d0026 0x5e0068013021a))) (q (q (w 0x34b404b81590009 0x4c00681870a46 0x5641074005802e 0x22cc4568d350022) (w 0x143dc86971082 0x49c0214011800e 0x29bc0088245004e 0x1c00283b113de)) (q (w 0x240ac8af28023 0x440038b151586 0x20c00c4005800a 0x222409f40098a32) (w 0x22ac46e83470682 0xc00680051126 0x4742f18614800b 0xc447881f05e6))))) (q (q (q (q (w 0x2f1436e400d82ae 0x265c0f981b9050e 0x941f9848d08c6 0x4608e8313162a) (w 0x2072009c0410171 0x20f444d88950022 0x142e880070006 0x85c43482c68023)) (q (w 0x370453340178312 0x25fc00b86151a56 0xec00383b1091a 0x190c0d6856d0bc6) (w 0x340ab801105e6 0x34d40a1400d807a 0x1c0b64017800e 0x20c511805e8033))) (q (q (w 0x12344cb82430032 0x55c00b85e3162a 0xfbc043400d801a 0x56428a87db0a0e) (w 0x1cb458a8997115a 0xf426180070762 0x10f41ac81fa802f 0x4745e287db06ee)) (q (w 0x22b40028017103e 0xf40038b15132e 0x37477181be802f 0x2c544cb80170076) (w 0x1c00687ff115a 0xc1f58010802f 0x3e405c4011802e 0x33c07984f711d2)))) (q (q (q (w 0x1744003884d11d6 0x1ed438384c3000a 0x163421b401987da 0x2de40fd85cb0037) (w 0x7e2618005000e 0x5fc06480d50b29 0xd241548451140e 0x1c0ac801f01e2)) (q (w 0x3a4a010c4c3000a 0x57412983771702 0xf42618005000e 0x38b42f180d88047) (w 0x5c00680210046 0x4a008c03d0022 0x140038011012e 0xeea008c03d0986))) (q (q (w 0x3b02009c00307d6 0x1c477822b026a 0x2c544cb803b000a 0x1f9c05987ec8043) (w 0xfb438387cf0fd6 0x6da011cb15132e 0xda43b9852b0836 0x6ec40588111a4a)) (q (w 0x148409480dd101e 0x17440118077178a 0x2b1458a8997000a 0x25fc18b872d0226) (w 0x7d2011c03b0762 0x10f42f6836913fa 0x19740118377002a 0x4c01083b112fe)))))) (q (q (q (q (q (w 0x1401d8b15132e 0x6ac06440158c6a 0xddc02c8e928047 0x1b403b802303ae) (w 0x1c0108015003a 0x2c544cb80130c6a 0x8aa00ac0050076 0x8a010c0071d82)) (q (w 0xc5403b80d90556 0x5404b8021003a 0x1c58a89970026 0xec00b800d007a) (w 0x6c0fd40118022 0x1c22880f102f2 0x2a32009c4c3000a 0x1c0018895073a))) (q (q (w 0x1ef420a801e802b 0x5400c80830742 0x1a5c0068039001e 0x35425583630f72) (w 0x130c0088007020e 0x4c14c400f807a 0x41c06a8b1f001e 0x3e0038011007a)) (q (w 0x522009c00715e9 0x4c0038d830306 0xdba00ac7b90d2e 0x20c00485190126) (w 0x4c00a87b90d2e 0x34004c7b90d2e 0x36007803b0022 0x37ea007c0090075)))) (q (q (q (w 0x44474011840a 0x4417540018006 0x98402e81a50136 0x160c00180010092) (w 0xb2c27f4001800a 0xc4c511890712a2 0xfac6d6881d064a 0x140038003111e)) (q (w 0x39d451640118002 0x2c029836300ce 0xcc425287db02ba 0x10f4503848b05da) (w 0x2e6426c85af082a 0x30c45bc8179120e 0x160c32181050986 0x1c45680050022))) (q (q (w 0x4007803d001a 0x342c180110c86 0x1f82005c03d000a 0xd8c27381510462) (w 0xb2c58f84a501aa 0x16bc20a843d1b46 0x4142618b79120e 0xf40068001000e)) (q (w 0x190c007800b000a 0xf42c180010022 0xfaa000c005001a 0xe5c0ae83310c1e) (w 0x18742c1800303f2 0xe9c078807d09aa 0xec004803d000a 0x3c403e84c309aa))))) (q (w 0x3401e8001074e 0x56c4014001800a 0x265c5e28af70fbe 0x4640f18b150076) (w 0x230c1a2834f007a 0xf2001c0070002 0x4002800300d6 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h15 h29 h31 h55 h59 h62 h79 h80 h96 h112 h125 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2400873 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3926,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1095 18),(R Z1984 u55 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u15 Z318 15),Z4026,(R u15 Z318 15),(R u15 Z318 15)⟩,(R Z1283 u93 93),(R u98 Z2152 98),Z3317⟩,⟨⟨(R Z560 u79 79),Z4119,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u29 Z1455 29),(R Z2351 u48 48),Z3595⟩,⟨(R u82 Z910 82),Z1790,Z2673,Z3814⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3947,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1156,Z2040,(R u62 Z2972 62)⟩,⟨⟨(R u80 Z387 80),Z4045,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u82 Z1328 82),Z2205,Z3424⟩,⟨⟨Z625,Z4146,Z625,Z625⟩,(R u62 Z1513 62),(R u112 (R u80 Z2474 80) 112),Z3661⟩,⟨Z952,(R u98 Z1829 98),(R (R Z2724 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3987 u96 96),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1189,Z2064,(R Z3093 u59 59)⟩,⟨⟨(R u65 Z449 65),Z4079,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1389 u95 95) u123 123),(R u112 Z2254 112),Z3496⟩,⟨Z722,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2560 18) 34),Z3721⟩,⟨(R u82 Z997 82),Z1880,(R u62 Z2768 62),Z3880⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4006,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1227,Z2106,(R u62 Z3193 62)⟩,⟨⟨(R u15 Z524 15),Z4098,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1413,(R Z2297 u61 61),Z3553⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R Z1745 u66 66) 98),Z2636,Z3784⟩,⟨Z1052,(R u98 Z1932 98),Z2897,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1113 82),Z1997,Z2946⟩,⟨⟨Z330,Z4030,Z330,Z330⟩,(R u18 Z1293 18),(R u98 Z2161 98),Z3323⟩,⟨⟨Z575,Z4125,Z575,Z575⟩,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2362,Z3615⟩,⟨Z917,Z1795,Z2681,Z3827⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3951,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1176 u95 95),Z2044,Z2994⟩,⟨⟨(R u1 Z411 1),(R Z4065 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1343,(R (R Z2219 u111 111) u123 123),Z3458⟩,⟨⟨(R u29 (R u15 Z632 15) 29),Z4150,(R u29 (R u15 Z632 15) 29),(R u29 (R u15 Z632 15) 29)⟩,Z1617,Z2488,Z3682⟩,⟨Z963,(R u98 Z1840 98),(R u125 Z2735 125),Z3860⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3991,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1196,Z2077,Z3112⟩,⟨⟨Z460,Z4083,Z460,Z460⟩,(R (R Z1393 u95 95) u123 123),Z2258,Z3521⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u34 Z1714 34),(R u98 (R u82 Z2586 82) 98),Z3735⟩,⟨(R u82 Z1008 82),Z1892,Z2795,Z3884⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4010,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1235,Z2115,(R u62 (R Z3199 u61 61) 62)⟩,⟨⟨(R u15 Z530 15),Z4104,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1420,(R Z2302 u61 61),Z3563⟩,⟨(R u82 (R u65 Z859 65) 82),Z1763,(R (R Z2645 u119 119) u123 123),Z3791⟩,⟨(R Z1070 u93 93),(R u98 Z1942 98),(R (R Z2907 u119 119) u128 128),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3935,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1129,(R (R Z2009 u111 111) u119 119),(R u125 Z2957 125)⟩,⟨⟨Z342,Z4036,Z342,Z342⟩,(R u18 Z1305 18),Z2172,Z3331⟩,⟨⟨(R u80 Z603 80),Z4129,(R u80 Z603 80),(R u80 Z603 80)⟩,(R u29 Z1502 29),(R Z2380 u126 126),Z3619⟩,⟨Z935,(R u34 Z1801 34),Z2696,Z3832⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3956,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1180 u95 95) u119 119),(R u112 Z2051 112),(R Z3016 u126 126)⟩,⟨⟨(R u1 Z423 1),(R Z4069 u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1363 u31 31) u59 59),Z2226,Z3464⟩,⟨⟨Z653,Z4156,Z653,Z653⟩,(R (R Z1630 u16 16) u31 31),Z2513,Z3688⟩,⟨Z969,Z1854,(R u125 Z2746 125),Z3866⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3995,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1202,Z2091,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4090,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1400,(R u112 Z2266 112),Z3538⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u98 Z1731 98),Z2604,Z3741⟩,⟨(R u82 Z1012 82),Z1901,Z2859,Z3896⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4014,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u29 Z1248 29),(R u34 Z2125 34),(R u63 Z3235 63)⟩,⟨⟨Z541,Z4109,Z541,Z541⟩,Z1429,(R u125 Z2319 125),Z3577⟩,⟨(R u18 Z891 18),Z1768,Z2653,Z3799⟩,⟨Z1076,(R u98 Z1950 98),Z2912,Z3915⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3941,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1151 u31 31) u55 55),Z2017,(R u62 Z2966 62)⟩,⟨⟨Z363,Z4040,Z363,Z363⟩,(R u82 Z1319 82),(R Z2195 u59 59),Z3339⟩,⟨⟨Z618,Z4142,Z618,Z618⟩,(R u62 (R u29 Z1507 29) 62),(R u63 Z2399 63),Z3635⟩,⟨Z941,(R u34 Z1813 34),Z2710,Z3839⟩⟩,⟨⟨⟨Z139,Z3981,Z139,Z139⟩,Z1185,(R u112 Z2055 112),Z3086⟩,⟨⟨(R u65 Z440 65),(R Z4074 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1369,Z2243,Z3489⟩,⟨⟨(R (R Z670 u79 79) u93 93),Z4162,(R (R Z670 u79 79) u93 93),(R (R Z670 u79 79) u93 93)⟩,(R u34 (R u1 Z1663 1) 34),Z2539,Z3706⟩,⟨(R u18 Z981 18),Z1868,Z2756,Z3875⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4002,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1214,Z2097,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u15 Z517 15),Z4094,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1407,Z2276,Z3543⟩,⟨(R u112 (R u80 Z818 80) 112),(R u98 Z1737 98),(R (R Z2620 u55 55) u59 59),Z3763⟩,⟨(R u29 Z1037 29),(R u34 Z1911 34),(R Z2880 u55 55),Z3901⟩⟩,⟨⟨⟨Z310,Z4021,Z310,Z310⟩,Z1265,(R u34 Z2137 34),(R u63 (R u62 Z3268 62) 63)⟩,⟨⟨Z548,Z4114,Z548,Z548⟩,(R Z1441 u96 96),(R u62 Z2335 62),Z3589⟩,⟨(R u82 Z903 82),Z1779,Z2664,Z3805⟩,⟨(R u18 Z1083 18),Z1971,Z2932,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3927,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1103 82),Z1985,(R u125 Z2943 125)⟩,⟨⟨(R u15 Z320 15),Z4027,(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z1286 u93 93),(R u98 Z2154 98),Z3318⟩,⟨⟨(R Z564 u79 79),Z4120,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u29 Z1464 29),(R u112 Z2356 112),Z3596⟩,⟨(R u82 Z912 82),Z1791,Z2678,Z3816⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3948,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1158,Z2041,(R u62 Z2977 62)⟩,⟨⟨(R u80 Z399 80),Z4046,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u82 Z1329 82),Z2211,Z3437⟩,⟨⟨(R u29 Z628 29),Z4147,(R u29 Z628 29),(R u29 Z628 29)⟩,(R u62 Z1515 62),(R u112 (R u80 Z2476 80) 112),Z3665⟩,⟨Z960,(R u98 Z1836 98),(R (R Z2726 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨Z194,(R Z3988 u96 96),Z194,Z194⟩,Z1190,Z2067,(R Z3094 u59 59)⟩,⟨⟨(R u65 Z450 65),Z4080,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1390 u95 95) u123 123),(R u112 Z2255 112),Z3498⟩,⟨(R u15 Z735 15),(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2561 18) 34),Z3722⟩,⟨(R u82 Z998 82),Z1881,Z2776,Z3881⟩⟩,⟨⟨⟨Z244,Z4007,Z244,Z244⟩,(R Z1229 u96 96),Z2109,(R u62 Z3194 62)⟩,⟨⟨(R u15 Z525 15),Z4099,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1414,(R Z2299 u61 61),Z3559⟩,⟨(R u18 (R u1 Z836 1) 18),Z1746,(R (R Z2641 u119 119) u123 123),Z3786⟩,⟨Z1053,(R u98 Z1936 98),Z2898,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3932,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1114 82),(R (R Z2005 u111 111) u119 119),Z2948⟩,⟨⟨Z332,Z4031,Z332,Z332⟩,(R u18 Z1297 18),(R u98 Z2163 98),Z3325⟩,⟨⟨(R Z588 u16 16),Z4126,(R Z588 u16 16),(R Z588 u16 16)⟩,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2364,Z3616⟩,⟨Z922,Z1796,Z2682,Z3828⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3953,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1177 u95 95) u119 119),(R u112 Z2045 112),Z2995⟩,⟨⟨(R u1 Z417 1),(R Z4066 u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1344,(R (R Z2221 u111 111) u123 123),Z3460⟩,⟨⟨(R u15 Z633 15),Z4153,(R u15 Z633 15),(R u15 Z633 15)⟩,Z1624,Z2499,Z3683⟩,⟨Z964,(R u98 Z1841 98),Z2736,Z3861⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3992,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1197,Z2080,Z3113⟩,⟨⟨Z471,Z4084,Z471,Z471⟩,Z1394,Z2259,Z3524⟩,⟨(R (R u15 Z746 15) u16 16),(R u34 Z1719 34),(R u98 (R u82 Z2587 82) 98),Z3737⟩,⟨(R u82 Z1009 82),Z1893,(R Z2801 u126 126),Z3885⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4011,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u29 Z1236 29),Z2116,(R u62 (R Z3200 u61 61) 62)⟩,⟨⟨(R u15 Z531 15),Z4106,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1423,Z2307,Z3572⟩,⟨(R u82 (R u65 Z862 65) 82),Z1764,(R (R Z2646 u119 119) u123 123),Z3792⟩,⟨(R Z1071 u93 93),(R u98 Z1943 98),(R (R Z2909 u119 119) u128 128),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3936,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1130,(R (R Z2010 u111 111) u119 119),Z2958⟩,⟨⟨Z345,Z4037,Z345,Z345⟩,(R u18 Z1308 18),Z2179,Z3333⟩,⟨⟨(R u80 Z608 80),Z4130,(R u80 Z608 80),(R u80 Z608 80)⟩,(R u29 Z1503 29),(R u63 Z2394 63),Z3620⟩,⟨Z936,(R u34 Z1802 34),Z2697,Z3833⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3957,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1181 u95 95) u119 119),(R u112 Z2052 112),(R Z3017 u126 126)⟩,⟨⟨(R u1 Z424 1),(R Z4071 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1364 u31 31) u59 59),Z2231,Z3465⟩,⟨⟨(R (R Z665 u79 79) u93 93),Z4158,(R (R Z665 u79 79) u93 93),(R (R Z665 u79 79) u93 93)⟩,(R (R Z1631 u16 16) u31 31),Z2525,Z3697⟩,⟨(R u18 Z971 18),Z1855,(R Z2749 u119 119),Z3868⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3996,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1205,Z2093,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4091,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1401,(R u112 Z2267 112),Z3539⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1732 98),(R (R Z2615 u55 55) u59 59),Z3745⟩,⟨Z1023,Z1903,Z2872,Z3898⟩⟩,⟨⟨⟨Z307,Z4017,Z307,Z307⟩,(R u29 Z1254 29),(R u34 Z2128 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z542,Z4110,Z542,Z542⟩,Z1430,(R u125 Z2322 125),Z3578⟩,⟨(R u18 (R Z900 u2 2) 18),Z1769,Z2654,Z3800⟩,⟨(R u18 Z1077 18),Z1955,Z2920,Z3916⟩⟩⟩,⟨⟨⟨⟨Z88,Z3943,Z88,Z88⟩,(R (R Z1153 u31 31) u55 55),Z2018,Z2968⟩,⟨⟨(R Z378 u16 16),Z4042,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u82 Z1322 82),(R Z2196 u59 59),Z3341⟩,⟨⟨(R u15 Z620 15),Z4143,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u62 (R u29 Z1509 29) 62),(R u63 (R u15 Z2401 15) 63),Z3639⟩,⟨Z948,(R u98 Z1826 98),Z2719,Z3840⟩⟩,⟨⟨⟨Z159,Z3982,Z159,Z159⟩,Z1186,Z2056,Z3087⟩,⟨⟨(R u65 Z443 65),(R Z4075 u96 96),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1370,(R u112 Z2250 112),Z3491⟩,⟨⟨(R Z694 u16 16),Z4163,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u34 (R u1 Z1666 1) 34),Z2541,Z3716⟩,⟨(R u18 Z982 18),Z1872,(R u62 Z2761 62),Z3876⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4003,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1215,Z2100,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u15 Z518 15),Z4095,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1410,Z2277,Z3545⟩,⟨(R u112 (R u80 Z821 80) 112),(R u98 Z1739 98),Z2623,Z3765⟩,⟨(R u29 Z1038 29),(R u34 Z1916 34),(R Z2881 u55 55),(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4022,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1271,(R u98 Z2145 98),(R u63 Z3269 63)⟩,⟨⟨Z554,Z4116,Z554,Z554⟩,(R Z1446 u96 96),(R u62 Z2337 62),Z3591⟩,⟨(R u82 Z906 82),Z1780,Z2665,Z3806⟩,⟨(R u18 Z1087 18),(R Z1979 u55 55),(R (R Z2933 u59 59) u61 61),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3928,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1108 82),Z1988,(R u125 Z2944 125)⟩,⟨⟨Z323,Z4028,Z323,Z323⟩,Z1288,(R u98 Z2157 98),Z3319⟩,⟨⟨Z565,Z4121,Z565,Z565⟩,(R (R (R u29 Z1469 29) u31 31) u61 61),(R u112 Z2357 112),Z3613⟩,⟨(R u82 Z914 82),Z1792,Z2679,Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3949,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1161,(R u112 Z2042 112),(R u62 Z2978 62)⟩,⟨⟨Z402,Z4047,Z402,Z402⟩,(R u82 Z1334 82),(R (R Z2217 u111 111) u123 123),Z3451⟩,⟨⟨(R u29 (R u15 Z630 15) 29),Z4148,(R u29 (R u15 Z630 15) 29),(R u29 (R u15 Z630 15) 29)⟩,(R u62 Z1516 62),(R u112 (R u80 Z2479 80) 112),Z3670⟩,⟨Z961,(R u98 Z1837 98),(R u125 Z2731 125),Z3858⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3989,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1191,Z2070,(R Z3096 u59 59)⟩,⟨⟨(R u65 Z452 65),Z4081,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1391 u123 123),(R u112 Z2256 112),Z3500⟩,⟨(R u15 Z737 15),(R u98 (R u65 Z1694 65) 98),(R u98 (R u82 Z2577 82) 98),Z3724⟩,⟨(R u82 Z1000 82),Z1882,Z2782,Z3882⟩⟩,⟨⟨⟨Z276,Z4008,Z276,Z276⟩,(R Z1230 u96 96),Z2112,(R u62 Z3195 62)⟩,⟨⟨Z528,Z4100,Z528,Z528⟩,Z1415,(R Z2300 u61 61),Z3560⟩,⟨(R u18 (R u1 Z838 1) 18),Z1751,(R (R Z2642 u119 119) u123 123),Z3787⟩,⟨Z1059,(R u98 Z1937 98),Z2904,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3933,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1115 82),(R Z2006 u111 111),(R u125 Z2955 125)⟩,⟨⟨Z333,Z4032,Z333,Z333⟩,(R u18 Z1299 18),Z2166,Z3327⟩,⟨⟨(R Z590 u16 16),Z4127,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1500,(R u112 Z2368 112),Z3617⟩,⟨Z924,Z1799,Z2690,Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3954,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1178 u119 119),(R u112 Z2046 112),Z3001⟩,⟨⟨(R u1 Z420 1),(R Z4067 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1349,(R (R Z2222 u111 111) u123 123),Z3462⟩,⟨⟨(R u29 (R u15 Z634 15) 29),Z4154,(R u29 (R u15 Z634 15) 29),(R u29 (R u15 Z634 15) 29)⟩,(R Z1628 u31 31),Z2511,Z3684⟩,⟨Z966,Z1850,(R u125 Z2743 125),Z3862⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3993,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1199,Z2086,Z3117⟩,⟨⟨Z486,Z4088,Z486,Z486⟩,Z1395,(R u112 Z2261 112),Z3525⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u34 (R Z1729 u2 2) 34),Z2594,Z3738⟩,⟨(R u82 Z1010 82),Z1894,(R Z2804 u126 126),Z3886⟩⟩,⟨⟨⟨Z300,Z4012,Z300,Z300⟩,(R u29 Z1242 29),Z2117,(R u62 (R Z3201 u61 61) 62)⟩,⟨⟨Z532,Z4107,Z532,Z532⟩,Z1424,(R u125 Z2308 125),Z3574⟩,⟨(R u82 (R u65 Z864 65) 82),Z1765,Z2647,Z3793⟩,⟨(R Z1074 u93 93),(R u98 Z1948 98),(R (R Z2910 u119 119) u128 128),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3937,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1132,Z2011,(R Z2962 u123 123)⟩,⟨⟨(R Z347 u79 79),Z4038,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1311,(R Z2191 u59 59),Z3335⟩,⟨⟨(R u80 Z610 80),Z4131,(R u80 Z610 80),(R u80 Z610 80)⟩,(R u62 (R u29 Z1504 29) 62),(R u63 Z2396 63),Z3632⟩,⟨Z938,(R u34 Z1810 34),Z2699,Z3835⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3958,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,Z2053,Z3071⟩,⟨⟨(R u1 Z426 1),(R Z4072 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1366 u31 31) u59 59),Z2232,Z3467⟩,⟨⟨(R (R Z667 u79 79) u93 93),Z4159,(R (R Z667 u79 79) u93 93),(R (R Z667 u79 79) u93 93)⟩,(R Z1632 u16 16),Z2537,Z3703⟩,⟨(R u18 Z972 18),Z1866,Z2753,Z3873⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3997,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1211,Z2094,(R Z3121 u123 123)⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,Z1404,(R u112 Z2268 112),Z3540⟩,⟨(R u80 Z814 80),(R u98 Z1735 98),(R (R Z2616 u55 55) u59 59),Z3749⟩,⟨(R u29 Z1025 29),Z1905,Z2875,Z3899⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z4019 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1259,(R u34 Z2132 34),(R u63 (R u62 Z3265 62) 63)⟩,⟨⟨Z546,Z4111,Z546,Z546⟩,Z1436,(R Z2324 u111 111),Z3579⟩,⟨(R u82 Z901 82),Z1777,Z2655,Z3801⟩,⟨(R u18 Z1081 18),Z1958,Z2921,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3944,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1154 u31 31) u55 55),Z2021,Z2969⟩,⟨⟨(R u80 Z381 80),Z4043,(R u80 Z381 80),(R u80 Z381 80)⟩,(R u82 Z1323 82),Z2198,Z3385⟩,⟨⟨(R u29 (R u15 Z621 15) 29),Z4144,(R u29 (R u15 Z621 15) 29),(R u29 (R u15 Z621 15) 29)⟩,(R u62 (R u29 Z1510 29) 62),(R u63 (R u15 Z2402 15) 63),Z3641⟩,⟨Z950,(R u98 Z1827 98),(R (R Z2721 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3983,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1187,(R u112 Z2057 112),Z3091⟩,⟨⟨(R u65 Z446 65),(R Z4076 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1375,Z2252,Z3493⟩,⟨⟨(R Z695 u16 16),Z4165,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2551 18) 34),Z3718⟩,⟨(R u18 Z983 18),Z1874,(R u62 Z2762 62),Z3877⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4004,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1218,Z2102,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R u15 Z519 15),Z4096,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1411,Z2281,Z3546⟩,⟨(R (R u80 (R Z824 u79 79) 80) u96 96),(R u98 Z1740 98),Z2624,Z3773⟩,⟨(R u29 Z1043 29),(R u34 Z1922 34),(R Z2883 u55 55),Z3904⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4023,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1277,(R u98 Z2148 98),(R u63 Z3271 63)⟩,⟨⟨Z558,Z4117,Z558,Z558⟩,(R u29 Z1452 29),(R u62 Z2339 62),Z3593⟩,⟨(R u82 Z907 82),Z1781,Z2670,Z3809⟩,⟨(R u18 Z1089 18),(R Z1982 u55 55),(R (R Z2934 u59 59) u61 61),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3929,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1109 82),Z1991,(R u125 Z2945 125)⟩,⟨⟨Z329,Z4029,Z329,Z329⟩,(R u18 Z1290 18),(R u98 Z2160 98),Z3321⟩,⟨⟨Z569,Z4122,Z569,Z569⟩,(R (R (R u29 Z1470 29) u31 31) u61 61),(R u112 Z2359 112),Z3614⟩,⟨(R u82 (R Z916 u66 66) 82),Z1794,Z2680,Z3826⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3950,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1167,Z2043,Z2989⟩,⟨⟨Z406,Z4048,Z406,Z406⟩,Z1341,(R Z2218 u111 111),Z3452⟩,⟨⟨(R u15 Z631 15),Z4149,(R u15 Z631 15),(R u15 Z631 15)⟩,(R (R (R Z1548 u93 93) u96 96) u126 126),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3680⟩,⟨Z962,(R u98 Z1839 98),(R u125 Z2734 125),Z3859⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3990,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1192,Z2076,Z3111⟩,⟨⟨Z455,Z4082,Z455,Z455⟩,(R (R Z1392 u95 95) u123 123),Z2257,Z3505⟩,⟨(R u15 Z739 15),(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2583 82) 98),Z3733⟩,⟨(R u82 Z1007 82),Z1887,Z2783,Z3883⟩⟩,⟨⟨⟨Z281,Z4009,Z281,Z281⟩,(R Z1234 u96 96),Z2114,(R u62 (R Z3198 u61 61) 62)⟩,⟨⟨(R u15 Z529 15),Z4103,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1418,(R Z2301 u61 61),Z3561⟩,⟨(R u18 (R u1 Z840 1) 18),Z1752,(R Z2643 u119 119),Z3789⟩,⟨Z1065,(R u98 Z1938 98),(R (R Z2906 u119 119) u128 128),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3934,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1120 82),(R (R Z2008 u111 111) u119 119),(R u125 Z2956 125)⟩,⟨⟨Z336,(R Z4035 u96 96),Z336,Z336⟩,(R u18 Z1303 18),Z2170,Z3328⟩,⟨⟨(R u80 Z597 80),Z4128,(R u80 Z597 80),(R u80 Z597 80)⟩,(R u29 Z1501 29),(R u112 Z2370 112),Z3618⟩,⟨Z934,(R u34 Z1800 34),Z2691,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3955,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1179 u95 95) u119 119),Z2047,Z3007⟩,⟨⟨(R u1 Z421 1),(R Z4068 u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1355,Z2223,Z3463⟩,⟨⟨Z651,Z4155,Z651,Z651⟩,(R (R Z1629 u16 16) u31 31),Z2512,Z3686⟩,⟨Z967,Z1852,(R u125 Z2744 125),Z3864⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3994,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1200,Z2088,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z488,Z4089,Z488,Z488⟩,Z1399,(R u112 Z2262 112),Z3536⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u98 Z1730 98),Z2598,Z3739⟩,⟨(R u82 Z1011 82),Z1900,(R Z2805 u126 126),Z3895⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4013,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u29 Z1247 29),(R u34 Z2122 34),(R u62 (R Z3202 u61 61) 62)⟩,⟨⟨Z536,Z4108,Z536,Z536⟩,Z1428,(R u125 Z2310 125),Z3575⟩,⟨(R u82 (R u65 Z866 65) 82),Z1766,Z2652,Z3794⟩,⟨(R Z1075 u93 93),(R u98 Z1949 98),(R Z2911 u128 128),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3938,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1135,Z2014,Z2965⟩,⟨⟨(R Z348 u79 79),Z4039,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u82 Z1316 82),(R Z2193 u59 59),Z3337⟩,⟨⟨Z615,Z4141,Z615,Z615⟩,(R u29 Z1506 29),(R u63 (R u15 Z2398 15) 63),Z3633⟩,⟨Z940,(R u34 Z1811 34),Z2700,Z3837⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3959,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1184,(R u112 Z2054 112),Z3085⟩,⟨⟨(R u65 Z434 65),(R Z4073 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1367 u31 31) u59 59),Z2233,Z3488⟩,⟨⟨(R (R Z668 u79 79) u93 93),Z4160,(R (R Z668 u79 79) u93 93),(R (R Z668 u79 79) u93 93)⟩,Z1659,Z2538,Z3704⟩,⟨(R u18 Z974 18),Z1867,(R u62 Z2755 62),Z3874⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3998,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1212,Z2096,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u15 Z513 15),Z4093,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1406,Z2273,Z3542⟩,⟨(R u112 (R u80 Z816 80) 112),(R u98 Z1736 98),(R (R Z2619 u55 55) u59 59),Z3756⟩,⟨(R u29 Z1032 29),(R u34 Z1910 34),Z2878,Z3900⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4020,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1264,(R u34 Z2134 34),(R u63 (R u62 Z3266 62) 63)⟩,⟨⟨Z547,Z4112,Z547,Z547⟩,Z1440,Z2329,Z3582⟩,⟨(R u82 Z902 82),Z1778,Z2656,Z3803⟩,⟨(R u18 Z1082 18),Z1969,Z2922,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3946 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1155 u31 31) u55 55),(R u112 Z2039 112),(R u62 Z2971 62)⟩,⟨⟨(R u80 Z384 80),Z4044,(R u80 Z384 80),(R u80 Z384 80)⟩,(R u82 Z1325 82),Z2200,Z3395⟩,⟨⟨(R u15 Z622 15),Z4145,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1512,(R u112 Z2472 112),Z3644⟩,⟨Z951,(R u98 Z1828 98),(R (R Z2722 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3984,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1188,Z2060,(R Z3092 u59 59)⟩,⟨⟨(R u65 Z447 65),(R Z4077 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1381,Z2253,Z3495⟩,⟨(R u80 Z699 80),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2557 18) 34),Z3719⟩,⟨(R u18 Z985 18),Z1875,(R u62 Z2767 62),Z3879⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4005,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1224,Z2103,(R (R u125 (R Z3175 u93 93) 125) u126 126)⟩,⟨⟨Z522,Z4097,Z522,Z522⟩,Z1412,Z2294,Z3547⟩,⟨Z830,(R u98 Z1742 98),Z2630,Z3774⟩,⟨Z1046,(R u34 Z1924 34),(R Z2884 u55 55),Z3905⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4024,(R u15 Z317 15),(R u15 Z317 15)⟩,(R Z1282 u93 93),(R u98 Z2151 98),(R u63 Z3273 63)⟩,⟨⟨(R Z559 u79 79),Z4118,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u29 Z1453 29),(R u62 Z2348 62),Z3594⟩,⟨(R u82 Z909 82),Z1789,Z2671,Z3813⟩,⟨(R u18 Z1094 18),(R Z1983 u55 55),(R (R Z2935 u59 59) u61 61),(R Z3925 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
