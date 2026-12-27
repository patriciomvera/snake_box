import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2575318 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12953559225) (lf 3285391) (lf 9518817198302440800262)) (node (lf 1269787) (lf 1761367) (lf 917539) (lf 1269787)) (node (lf 58827831894059) (lf 1941733) (lf 917571) (lf 58827831894059)) (node (lf 35737953443865) (lf 4722911483303528431672) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 11208417415) (lf 1745101) (lf 9664544784) (lf 11208417415)) (node (lf 1286297) (lf 66526963769417) (lf 16241279022) (lf 1286297)) (node (lf 62126769446959) (lf 1117020815994978472) (lf 14362083414) (lf 62126769446959)) (node (lf 9150418326558640242840) (lf 8255332443) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 10403094675) (lf 15906611405) (lf 10201415704) (lf 10403094675)) (node (lf 1466531) (lf 53332555817045) (lf 138550679928886) (lf 1466531)) (node (lf 133603213631667) (lf 1990771) (lf 917600) (lf 133603213631667)) (node (lf 68723839311931) (lf 1056891) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 14429659287) (lf 133605092925651) (lf 10469900316) (lf 14429659287)) (node (lf 100616656707719) (lf 6376087631) (lf 12885639232) (lf 100616656707719)) (node (lf 9002857885867424759956) (lf 139104933028021) (lf 16241279088) (lf 9002857885867424759956)) (node (lf 139101174472861) (lf 8657969217) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 1597575) (lf 614467) (lf 3187075) (lf 1597575)) (node (lf 102814874558611) (lf 119311441748167) (lf 12482723886) (lf 102814874558611)) (node (lf 11879686315) (lf 15638225063) (lf 16913031292) (lf 11879686315)) (node (lf 106115288719529) (lf 136904835801273) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 92919001325703) (lf 1630279) (lf 138548129792016) (lf 92919001325703)) (node (lf 1581209) (lf 119311441764505) (lf 105565330604086) (lf 1581209)) (node (lf 106114751733905) (lf 549497984988561450) (lf 133055269191766) (lf 106114751733905)) (node (lf 4501284810151336230954) (lf 8255135803) (lf 4501284810151336230954) (lf 4501284810151336230954))) (node (node (lf 14161207443) (lf 423382350740144198) (lf 138548666662936) (lf 14161207443)) (node (lf 1417379) (lf 68725718605853) (lf 117660227125306) (lf 1417379)) (node (lf 8929061901273753084066) (lf 134156727894226) (lf 1876074) (lf 8929061901273753084066)) (node (lf 68723839311917) (lf 1007679) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 14429642899) (lf 1089988771729391762) (lf 1335342) (lf 14429642899)) (node (lf 819747502366670982) (lf 436900847076180048) (lf 12885819456) (lf 819747502366670982)) (node (lf 101717107957927) (lf 9298276040562678857908) (lf 138555109113976) (lf 101717107957927)) (node (lf 9298023808193998979228) (lf 3178789) (lf 9298023808193998979228) (lf 9298023808193998979228)))) (node (node (node (lf 1335443) (lf 1859779) (lf 9664053264) (lf 1335443)) (node (lf 1286173) (lf 118761685926038) (lf 639022) (lf 1286173)) (node (lf 15906349229) (lf 1859783) (lf 827470) (lf 15906349229)) (node (lf 136901614297257) (lf 1121530463204868280) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 13624270987) (lf 963880284776317062) (lf 100065759117336) (lf 13624270987)) (node (lf 12953297041) (lf 136903762026649) (lf 12214550582) (lf 12953297041)) (node (lf 32439284441139) (lf 68726792478765) (lf 1876058) (lf 32439284441139)) (node (lf 103916399583387) (lf 4722929499900524331068) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 7748434236364146507923) (lf 62128917192783) (lf 102265050841116) (lf 7748434236364146507923)) (node (lf 1876137) (lf 138553297895628) (lf 12483117114) (lf 1876137)) (node (lf 12416622771) (lf 2007157) (lf 16242221170) (lf 12416622771)) (node (lf 106115557187741) (lf 8658067577) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 14429905047) (lf 14832804051) (lf 12886237248) (lf 14429905047)) (node (lf 3825606697) (lf 1859683) (lf 639043) (lf 3825606697)) (node (lf 101167352135846) (lf 7986896983) (lf 101167352135846) (lf 101167352135846)) (node (lf 4228341815) (lf 3195205) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 4764852231) (lf 1745091) (lf 9664315408) (lf 4764852231)) (node (lf 8117414155484147122316) (lf 66526963769431) (lf 827438) (lf 8117414155484147122316)) (node (lf 279249018239107086) (lf 1908841) (lf 16241279054) (lf 279249018239107086)) (node (lf 136902151184553) (lf 8389615723) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 9731956875) (lf 58829979639883) (lf 10201186328) (lf 9731956875)) (node (lf 417827) (lf 4501428942933745877066) (lf 12214681654) (lf 417827)) (node (lf 100617462112403) (lf 576522881959002192) (lf 16643981402) (lf 100617462112403)) (node (lf 103366643761306) (lf 139104597409980) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 30238247673875) (lf 14027423888) (lf 117658213859356) (lf 30238247673875)) (node (lf 1026919682631073954) (lf 6510338139) (lf 138550948364346) (lf 1026919682631073954)) (node (lf 12416622741) (lf 136905641320629) (lf 917610) (lf 12416622741)) (node (lf 139100906021037) (lf 8658034801) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 14563877015) (lf 16443449557) (lf 14362632278) (lf 14563877015)) (node (lf 15637815465) (lf 860261) (lf 786499) (lf 15637815465)) (node (lf 1515577) (lf 2039929) (lf 1515577) (lf 1515577)) (node (lf 576496490592567352) (lf 3260743) (lf 576496490592567352) (lf 576496490592567352))))) (node (node (node (node (lf 1138823) (lf 12953559217) (lf 3342709) (lf 1138823)) (node (lf 50031738724379) (lf 65426915254343) (lf 1335408) (lf 50031738724379)) (node (lf 102815948431499) (lf 2007269) (lf 1597552) (lf 102815948431499)) (node (lf 66524816023577) (lf 4722911483302723125304) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 13355901063) (lf 1876173) (lf 9664593936) (lf 13355901063)) (node (lf 1286289) (lf 53332287234073) (lf 16643981358) (lf 1286289)) (node (lf 62125695688721) (lf 549498535348551754) (lf 15369683030) (lf 62125695688721)) (node (lf 9150449853405299277976) (lf 8255332411) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 12013707411) (lf 14832738445) (lf 10201464856) (lf 12013707411)) (node (lf 1859747) (lf 53332555817037) (lf 105565599039546) (lf 1859747)) (node (lf 133602945163411) (lf 4501537042520552914994) (lf 16241279072) (lf 133602945163411)) (node (lf 33539064504349) (lf 1056887) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 118207768879239) (lf 133605092909203) (lf 133051376877596) (lf 118207768879239)) (node (lf 12282306727) (lf 6376054863) (lf 12885688384) (lf 12282306727)) (node (lf 1499191) (lf 9298276040563618513076) (lf 16643981424) (lf 1499191)) (node (lf 139100905971869) (lf 8657838145) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 1204363) (lf 811075) (lf 3219847) (lf 1204363)) (node (lf 102814874558603) (lf 119311441748119) (lf 12885426222) (lf 102814874558603)) (node (lf 12684992683) (lf 1908935) (lf 14362001486) (lf 12684992683)) (node (lf 106115288719513) (lf 136905574121688) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 900812294652559497) (lf 12027664485213765386246) (lf 85772107743256) (lf 900812294652559497)) (node (lf 1581201) (lf 136903762043081) (lf 13087719478) (lf 1581201)) (node (lf 105564995944616) (lf 1941613) (lf 136353804124246) (lf 105564995944616)) (node (lf 4501284810151336230938) (lf 2072701) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 12013756563) (lf 423382350740144142) (lf 10940022812) (lf 12013756563)) (node (lf 1482915) (lf 68725987057693) (lf 12482986042) (lf 1482915)) (node (lf 8929043885775664726162) (lf 134156727894194) (lf 917605) (lf 8929043885775664726162)) (node (lf 68723839311901) (lf 974911) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 118209782145171) (lf 6241853525) (lf 12214255651) (lf 118209782145171)) (node (lf 1384489) (lf 576514084926357592) (lf 133053792796736) (lf 1384489)) (node (lf 101717107957911) (lf 8121147507) (lf 101717107957911) (lf 101717107957911)) (node (lf 4362592315) (lf 3326245) (lf 4362592315) (lf 4362592315)))) (node (node (node (lf 1597587) (lf 11953940565911115726914) (lf 100065222246416) (lf 1597587)) (node (lf 14832345243) (lf 118761685827734) (lf 14362001454) (lf 14832345243)) (node (lf 279249568330498086) (lf 1859751) (lf 1876046) (lf 279249568330498086)) (node (lf 136901614297241) (lf 136904768684216) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 11476885643) (lf 7047159881) (lf 102264782405656) (lf 11476885643)) (node (lf 12953264273) (lf 136903761928345) (lf 12214599734) (lf 12953264273)) (node (lf 32439284424723) (lf 139104127393965) (lf 868442) (lf 32439284424723)) (node (lf 102816351084699) (lf 139104664527037) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 954848893111279762) (lf 53331750412305) (lf 105563585773596) (lf 954848893111279762)) (node (lf 1482925) (lf 121510263619740) (lf 12483166266) (lf 1482925)) (node (lf 12685058227) (lf 68727597867123) (lf 16644874360) (lf 12685058227)) (node (lf 139101174472891) (lf 8658067569) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 118209782145159) (lf 16443416787) (lf 1597603) (lf 118209782145159)) (node (lf 11879653543) (lf 13060808269526108487714) (lf 1597518) (lf 11879653543)) (node (lf 101167352135830) (lf 7986896951) (lf 101167352135830) (lf 101167352135830)) (node (lf 4228341807) (lf 3260741) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 10134610055) (lf 1679561) (lf 117657408552976) (lf 10134610055)) (node (lf 1269911) (lf 53332287348761) (lf 1876014) (lf 1269911)) (node (lf 1450033) (lf 13282196222757233557544) (lf 16643981390) (lf 1450033)) (node (lf 136902151184537) (lf 8389615707) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 9731956871) (lf 58829174300683) (lf 117657945423896) (lf 9731956871)) (node (lf 811043) (lf 4501428942933745877018) (lf 12214730806) (lf 811043)) (node (lf 133602945179827) (lf 576522881959002160) (lf 16912449626) (lf 133602945179827)) (node (lf 102816283967642) (lf 139104597278908) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 47832447000599) (lf 14027391120) (lf 10469720092) (lf 47832447000599)) (node (lf 1368103) (lf 6510338135) (lf 13087801408) (lf 1368103)) (node (lf 16443187381) (lf 139104664576213) (lf 16241279082) (lf 16443187381)) (node (lf 139100906021021) (lf 8658034785) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 14563877013) (lf 14564368533) (lf 1335386) (lf 14563877013)) (node (lf 12416524425) (lf 958565) (lf 1597536) (lf 12416524425)) (node (lf 35737953558553) (lf 66528440393785) (lf 35737953558553) (lf 35737953558553)) (node (lf 576496490592567344) (lf 3318163) (lf 576496490592567344) (lf 576496490592567344))))) (node (node (node (node (lf 1204359) (lf 106115490054320) (lf 3277175) (lf 1204359)) (node (lf 10537361555) (lf 4353854988144777773126) (lf 16912769148) (lf 10537361555)) (node (lf 94569476931722) (lf 1908963) (lf 16241279043) (lf 94569476931722)) (node (lf 106115288719541) (lf 136905641238713) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 13356032135) (lf 1876181) (lf 133050571571216) (lf 13356032135)) (node (lf 1581213) (lf 66526963769369) (lf 16912449582) (lf 1581213)) (node (lf 62126769446929) (lf 549498535348551722) (lf 14362165334) (lf 62126769446929)) (node (lf 1531963) (lf 8255266907) (lf 1531963) (lf 1531963))) (node (node (lf 10403111059) (lf 15906480269) (lf 133051108442136) (lf 10403111059)) (node (lf 10773348927599370633250) (lf 68725987057755) (lf 13087752250) (lf 10773348927599370633250)) (node (lf 133603213598867) (lf 134706483585203) (lf 16643981408) (lf 133603213598867)) (node (lf 68723570860061) (lf 1056831) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 118209782161559) (lf 963886882651390098) (lf 136349911810076) (lf 118209782161559)) (node (lf 11342766215) (lf 53332555800657) (lf 15369502784) (lf 11342766215)) (node (lf 65424633258023) (lf 9150688575524852891828) (lf 16912449648) (lf 65424633258023)) (node (lf 139100905906333) (lf 3162371) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 1335435) (lf 1630403) (lf 83572547584016) (lf 1335435)) (node (lf 12550627475) (lf 119311441649815) (lf 548910) (lf 12550627475)) (node (lf 15906218155) (lf 1908903) (lf 737358) (lf 15906218155)) (node (lf 136902151184567) (lf 136905574121656) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 9597722763) (lf 14430052551) (lf 10939990040) (lf 9597722763)) (node (lf 10537345169) (lf 119311441666201) (lf 12214452278) (lf 10537345169)) (node (lf 97318323159184) (lf 68727060930667) (lf 138552827412566) (lf 97318323159184)) (node (lf 4501284810151336165402) (lf 4722929499901061333084) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 14161240211) (lf 423382350740111374) (lf 10469359644) (lf 14161240211)) (node (lf 1417385) (lf 139103053717661) (lf 12483035194) (lf 1417385)) (node (lf 8929061900174174208146) (lf 134156727763122) (lf 1876080) (lf 8929061900174174208146)) (node (lf 106115557187765) (lf 778303) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 12282159239) (lf 7852466261) (lf 12215148598) (lf 12282159239)) (node (lf 3825541159) (lf 576514084926357584) (lf 136352327729216) (lf 3825541159)) (node (lf 101717107859607) (lf 8121147479) (lf 101717107859607) (lf 101717107859607)) (node (lf 4362592311) (lf 3326247) (lf 4362592311) (lf 4362592311)))) (node (node (node (lf 873787397950750854) (lf 1646787) (lf 102264245534736) (lf 873787397950750854)) (node (lf 12684861589) (lf 118211594469526) (lf 737326) (lf 12684861589)) (node (lf 279249568330498062) (lf 1630375) (lf 868430) (lf 279249568330498062)) (node (lf 136902151184565) (lf 1121530463204868280) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 1171471) (lf 14564270279) (lf 105563317338136) (lf 1171471)) (node (lf 105563586494608) (lf 977398781112287384) (lf 12214640694) (lf 105563586494608)) (node (lf 63225878470707) (lf 138554371768492) (lf 917594) (lf 63225878470707)) (node (lf 103366643826858) (lf 139104664395965) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 954862087519273109) (lf 62127843434513) (lf 13087506460) (lf 954862087519273109)) (node (lf 1876141) (lf 138553297895580) (lf 133053390143546) (lf 1876141)) (node (lf 16443154611) (lf 112434528969722038816768052) (lf 16912449637) (lf 16443154611)) (node (lf 139100906021045) (lf 8658067553) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 1253401) (lf 14295916693) (lf 639011) (lf 1253401)) (node (lf 12416524455) (lf 1089996469384528034) (lf 14362894422) (lf 12416524455)) (node (lf 101167352037526) (lf 7986667575) (lf 101167352037526) (lf 101167352037526)) (node (lf 4228309039) (lf 3293509) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 11208351879) (lf 1745097) (lf 9664413712) (lf 11208351879)) (node (lf 1269903) (lf 66526426882073) (lf 868398) (lf 1269903)) (node (lf 26941189333009) (lf 16712016073) (lf 16912449614) (lf 26941189333009)) (node (lf 136901614182553) (lf 8389615675) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 79174434898054) (lf 7315497035) (lf 10201284632) (lf 79174434898054)) (node (lf 1368227) (lf 4501428942933745811482) (lf 133053121708086) (lf 1368227)) (node (lf 133603213615283) (lf 576522881958805552) (lf 1876064) (lf 133603213615283)) (node (lf 1548349) (lf 139104060407996) (lf 1548349) (lf 1548349))) (node (node (lf 10268893319) (lf 1728595) (lf 10469769244) (lf 10268893319)) (node (lf 30239724199943) (lf 6510338127) (lf 12885540928) (lf 30239724199943)) (node (lf 12685058197) (lf 139104664576181) (lf 16643981418) (lf 12685058197)) (node (lf 139101174472885) (lf 8658034753) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 14564139161) (lf 16443482325) (lf 1335392) (lf 14564139161)) (node (lf 15637881001) (lf 1876195) (lf 1876163) (lf 15637881001)) (node (lf 66524816023607) (lf 66528440295513) (lf 66524816023607) (lf 66524816023607)) (node (lf 576496490592534576) (lf 3342691) (lf 576496490592534576) (lf 576496490592534576))))) (node (node (node (node (lf 1335431) (lf 581699) (lf 3342711) (lf 1335431)) (node (lf 12550643867) (lf 4353854988144777773078) (lf 12214255662) (lf 12550643867)) (node (lf 1417261) (lf 15638225095) (lf 16644595832) (lf 1417261)) (node (lf 136901614297269) (lf 136905641107641) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 7305658333200028598407) (lf 1026937276964864194) (lf 136349106503696) (lf 7305658333200028598407)) (node (lf 1253521) (lf 136903762043093) (lf 102266795671606) (lf 1253521)) (node (lf 106114751766673) (lf 549498535348355114) (lf 14362214486) (lf 106114751766673)) (node (lf 33539064422427) (lf 8255266875) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 12013723795) (lf 8707854109071898132620) (lf 136349643374616) (lf 12013723795)) (node (lf 1384611) (lf 53332555816989) (lf 12482887738) (lf 1384611)) (node (lf 6863008549520194945170) (lf 133605898215603) (lf 16912449632) (lf 6863008549520194945170)) (node (lf 68723839311925) (lf 1007735) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 12282159251) (lf 1089987672217763986) (lf 138548935098396) (lf 12282159251)) (node (lf 12282290311) (lf 4722803383716721393744) (lf 12885770304) (lf 12282290311)) (node (lf 4353710855362368126998) (lf 9298262528114529304756) (lf 136355683172466) (lf 4353710855362368126998)) (node (lf 7084401006900703232156) (lf 3350935) (lf 7084401006900703232156) (lf 7084401006900703232156)))) (node (node (node (lf 1597579) (lf 1728707) (lf 85771570872336) (lf 1597579)) (node (lf 12550627467) (lf 118761685926086) (lf 1597486) (lf 12550627467)) (node (lf 15906250925) (lf 15637995687) (lf 786510) (lf 15906250925)) (node (lf 101717107875993) (lf 136905573990584) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 11476787339) (lf 14430036103) (lf 10200924184) (lf 11476787339)) (node (lf 12953297049) (lf 136903762043033) (lf 117659958689846) (lf 12953297049)) (node (lf 1466419) (lf 62129722712141) (lf 786522) (lf 1466419)) (node (lf 103916399648923) (lf 4722929499901061201980) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 14161436819) (lf 423381800648753166) (lf 100066027552796) (lf 14161436819)) (node (lf 1482921) (lf 139103053652125) (lf 15369453626) (lf 1482921)) (node (lf 7852204085) (lf 133605831098546) (lf 16241279077) (lf 7852204085)) (node (lf 106115557187757) (lf 576527830432333886) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 14429642887) (lf 14564368595) (lf 12483584058) (lf 14429642887)) (node (lf 7046766631) (lf 576514084926324816) (lf 138551351017536) (lf 7046766631)) (node (lf 100617327796375) (lf 8121147447) (lf 100617327796375) (lf 100617327796375)) (node (lf 4362592303) (lf 3350935) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 2617368583) (lf 1679555) (lf 105562780467216) (lf 2617368583)) (node (lf 14832607389) (lf 1777753) (lf 786478) (lf 14832607389)) (node (lf 279249568330465294) (lf 127558517047462) (lf 917582) (lf 279249568330465294)) (node (lf 136901614280857) (lf 8389615731) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 43433863553039) (lf 15638143177) (lf 13087473688) (lf 43433863553039)) (node (lf 319523) (lf 1117012018828214424) (lf 15369420854) (lf 319523)) (node (lf 102816619602099) (lf 130307430383788) (lf 16241279066) (lf 102816619602099)) (node (lf 103366643826842) (lf 139104597410012) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 1237015) (lf 62128917192721) (lf 10469621788) (lf 1237015)) (node (lf 1876149) (lf 138553297830044) (lf 136351925076026) (lf 1876149)) (node (lf 12685090997) (lf 139104933028083) (lf 16913309820) (lf 12685090997)) (node (lf 103916399599773) (lf 8658067521) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 12416393367) (lf 14832836821) (lf 1335374) (lf 12416393367)) (node (lf 12416589993) (lf 827491) (lf 1597530) (lf 12416589993)) (node (lf 100617260679318) (lf 13798705064518622036022) (lf 100617260679318) (lf 100617260679318)) (node (lf 1581121) (lf 3211591) (lf 1581121) (lf 1581121)))) (node (node (node (lf 13355835527) (lf 1876169) (lf 9664462864) (lf 13355835527)) (node (lf 10335993998) (lf 53332287332377) (lf 917550) (lf 10335993998)) (node (lf 35737416622097) (lf 16712016041) (lf 14362034262) (lf 35737416622097)) (node (lf 7084382990303170461848) (lf 8255332459) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 7674638247921714299016) (lf 14832771277) (lf 10201333784) (lf 7674638247921714299016)) (node (lf 1400995) (lf 1810525) (lf 136351656640566) (lf 1400995)) (node (lf 102816619585683) (lf 576522881690370096) (lf 868448) (lf 102816619585683)) (node (lf 35738222026781) (lf 1139544861982818492) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 12282175639) (lf 63228026216531) (lf 10469851164) (lf 12282175639)) (node (lf 10846928731713944436742) (lf 6376087639) (lf 117660629778496) (lf 10846928731713944436742)) (node (lf 16443220149) (lf 139104933028053) (lf 16912449642) (lf 16443220149)) (node (lf 139101174472877) (lf 8657969249) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 119309428007049) (lf 14832803989) (lf 1335402) (lf 119309428007049)) (node (lf 1400875) (lf 1908965) (lf 1597546) (lf 1400875)) (node (lf 66524279136281) (lf 66527500640313) (lf 66524279136281) (lf 66524279136281)) (node (lf 576496490458316848) (lf 3309929) (lf 576496490458316848) (lf 576496490458316848))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ae20f8123092d 0x15b609181250915 0x15b42088121082d 0x94416e82488adb) (w 0x150415284428adf 0xab411345718ac6 0x7bc0f68486855b 0x15d60bc81728ae7)) (q (w 0x11822bbc12103f9 0x11822bcc535058e 0x95c177457b837e 0x15fe0f9848a8afb) (w 0x16061d283a70995 0x160e0f581ed094d 0x16161b68375097d 0x1614295836f095d))) (q (q (w 0x161e08081148b0b 0x16260f781eb0911 0x162e06081450029 0xda22c6c071013d) (w 0x484089458f82b6 0x164e18a82928b23 0xee22cac151028d 0x7e22cbc10b021a)) (q (w 0xabc1c945998382 0x16761ab834c8b37 0x74627781d109b1 0x7440f081db0985) (w 0x13d423c801483a3 0x16860f581fa8b3f 0x168e265839b09b1 0x522d2c3d70a8d)))) (q (q (q (w 0x5223dc4f708f6 0x52284c4850a12 0x52238c4db08e2 0x5223ec47d09f6) (w 0xab2237c4c508de 0xc0c1db42ad8552 0xdb42b445a78602 0x11b400a45a98a5a)) (q (w 0xdd4260446d8956 0x12bc14c84be8b57 0xdb42a245ad8966 0x64c0b945af8a42) (w 0xe5e1cb83ae8b63 0x11e6291847901b1 0x16ce18083030771 0x12162ab848501b1))) (q (q (w 0xf9e06283e707d5 0x5da1f5c357071d 0x4240da45938b26 0xd2a2dac1cf040a) (w 0x16e617e85b78606 0x6ea2ddc1d3036d 0x3040bb45bd805e 0x23423d45bf817a)) (q (w 0x83c14a45c1811e 0x7d424545c3841a 0x13b41b584ea8b8b 0x12a41b784ec8b8f) (w 0x12cc1b785448b93 0x137c1b884ea8b97 0x173e1ab834a8b9b 0x17461eb83d109d9))))) (q (q (q (q (w 0x15122e9c3570715 0x15121e8c3d507a2 0x13b22eac3d907be 0x15122ebc4e307b6) (w 0x175e2eb83e307ba 0x176625983db097d 0x160426883a90a65 0x7040df84668b03)) (q (w 0x11a424780148bb7 0x170c2df801488d3 0x13cc23b80148b7f 0xbf4181834888ef) (w 0x15041ed85628bbb 0x4dc0da45d58baa 0xc0c1c645df839a 0xa6425145e185fe))) (q (q (w 0xb2429745e38926 0x6b22f2c45d0a8e 0x6822f3c1c50202 0xeb22f4c0cd01a6) (w 0x55c0db43ad865a 0xb8429745eb82a2 0x10241f245ed8a1e 0x6062800107d2)) (q (w 0xec2062c11b022d 0x5f422343e5865a 0xb7428643e982f6 0x7f2204c5ed05b2) (w 0xd408a45ed82fa 0x17c62b581148bdf 0xef22f9c27906c9 0x74c1dd45f584fa)))) (q (q (q (w 0x17e608d833c8bef 0x17ee24f811f0845 0x15b42fd45fd8242 0x17fe08081128bf7) (w 0x13ba300c17f09d9 0x9ec02a4603877a 0xcf20acc05102b2 0x7142294605865a)) (q (w 0x8401282948c0f 0x182e13b82268c13 0x130a306c0cd0345 0xcb419c460f8202) (w 0x10dc21680148c23 0x10de138828e885b 0x184e1a683510701 0x4c609881330001))) (q (q (w 0x4ce1da815f06d1 0x1452063c0c70029 0xed628b851d07ca 0x6ea30ac14102ed) (w 0x73c0dc46178282 0x186e12a833c8c33 0x187628f808308b1 0x187e1ea83e309dd)) (q (w 0xb5a118c2350461 0xd2216ac2d50442 0x6fc2d042d784fa 0x188e1d2849c8c43) (w 0x18961c580fd071d 0xd3a313c3a50a69 0x4e40b946298282 0x18ae1b583ce8273)))))) (q (q (q (q (q (w 0xd92316c3d5079d 0x7e2317c155068a 0x944125463187ba 0xe6419683228c67) (w 0x18d611c83288647 0xce231bc1410695 0xb1c175463984a2 0x18f615282ea8c77)) (q (w 0xbba31fc2c505d5 0x76c226464184a6 0x190e16282c7094a 0xf3a322c39d079d) (w 0x8c14846478736 0x94419e4649851e 0x18e61ef8638867b 0xbaa325c2d90571))) (q (q (w 0x944173464d8bc6 0x193e024817285cf 0xaea325c2c50c95 0xd5c1db46518102) (w 0xd6409d834c8ca7 0xa5403282b68277 0xfd41094655851e 0x195e162849487eb)) (q (w 0xd241a7815506d1 0x196e1eb83ce8cb3 0xbaa32ec2c505d9 0x20c15e465f852e) (w 0x7c424446618752 0x199601e809e8cc7 0x7f2333c2290499 0x6341c7466982f6)))) (q (q (q (w 0x536060814c8cd7 0x992074c0bd01d1 0xc0c1b24265841e 0xd9e181836686cb) (w 0x52a17ac0c305e9 0x83c133414b8182 0x41605f810484cf 0xd8a134c20f04d1)) (q (w 0x3040a443638606 0x51e06081468293 0xda22c7c3030b1d 0xc0419b43698606) (w 0xc8617f8320866f 0x165219ac3010669 0x7dc2fd45958182 0x17ce18185f28bf7))) (q (q (w 0x18ba118c20d0461 0x9f4099462f8606 0x8ae103822a8267 0xd5217cc2f90635) (w 0x2dc06f42fb85f6 0x2ee05d82f2816f 0x179a06fc3df0af9 0xe6c15c42f3873a)) (q (w 0xd561f182ea8637 0x18fa2bec2dd05dd 0xf7c19c45e785b2 0x19be16c82ba8cdb) (w 0x1662338c375079d 0xfc4109459983d6 0x84e1f9821287e3 0xdda1f9c40506ed))))) (q (q (q (q (w 0x102c1f84377880e 0xfe620083f887e3 0xfd2109c4010425 0xfbc1f643f587f6) (w 0x2f605e801487db 0x52065c0cb0029 0x2fc00a40c38186 0x3060608014817f)) (q (w 0x52064c0c90029 0x112c00a43ef8906 0x5623f801487f7 0x362003c00701b1) (w 0x4406c400d801a 0x36623980d88023 0x2ee17b820b0175 0x18ba105c2fd05e9))) (q (q (w 0xc0c09942f584e6 0x30e10880c28267 0xfba06cc4fd01b1 0x11541fd42f78a06) (w 0x5627f801487df 0x18ca179c1f305e5 0xf542f343fb85ba 0x122c0c684868803)) (q (w 0x1c060440583e2 0xe941e74407801a 0x112e11c82b88817 0x41222ac0330209) (w 0x6ec239c1b70216 0x120e005804d08ff 0x16820d3c1a7064d 0x9c416b44fd8382)))) (q (q (q (w 0xd2c139834e85af 0xc8e11c83228bcf 0x18be1dd8111066d 0xf9a319c087036d) (w 0x19c06141c98392 0x124132467380da 0x19de02782648ceb 0x41233cc2f10645)) (q (w 0x1c234467b805e 0x5ca33ec00d0022 0x15d233fc14300ce 0x74c1de4575825e) (w 0x1a0e1d383ce8d03 0x11ce0a084730c2d 0xc6a342c2630529 0x66433e431b8472))) (q (q (w 0x1012343c49b032a 0xaea202c4890b12 0xcac19c46898106 0x17e619585f88673) (w 0x1a2e036806708d1 0x18aa346c1db0775 0x5e40fe462b8742 0xd7c31783b68d1f)) (q (w 0x1a460df81fa8c5f 0x19f2349c01f0529 0x974225467d8936 0xb9e173849e8897) (w 0xa4200cc0190455 0xb3c113422b80c2 0x9741154695859a 0x1a5e24e82390572))))))) (q (q (q (q (q (q (w 0x92c12483f70031 0xa8615082e507e2 0xae4114825d051d 0x12413342e58ade) (w 0xfc61168293051e 0x10bc2f182970d2d 0xa4a1fbc4a3054a 0x64124469780c2)) (q (w 0xfdc17540198496 0xa8411c849c8493 0xb04161848d0932 0x92612484a30532) (w 0xbba150c35d0695 0x92424f82c184a2 0xb0e2f182ee8493 0x12521fbc3530759))) (q (q (w 0x74c0dc42498492 0x12660bc81f8891b 0x92612486230929 0x5ca311c22f0525) (w 0x13c24146998096 0x6dc08484548907 0xfc610e83f08d37 0x19f234ec14102e1)) (q (w 0x8e4125469f83b2 0x92612484968d43 0xbb21f3c3e70805 0x1bc31144038596) (w 0x1a9612882ec8d47 0x63410246a7893e 0x5d40a8814c8d53 0x1b407386ab82ee)))) (q (q (q (w 0x8b415582928d5b 0xa4c01a86668d5f 0xa9c1134667813e 0x1cc31142a78556) (w 0xacc15882268d63 0x3d40b680e88563 0x3a614983170042 0x5b61b081870719)) (q (w 0x3a611680e90725 0x1ace1b081d50775 0x6d40dc804b0295 0x1ade09f81768d6b) (w 0x1ae618f81910725 0x125425083a1079d 0x127c12886108d77 0x1a9a308c49d0632))) (q (q (w 0x125c2528495058a 0x78c0f2867c8d7b 0x127c12883388d7f 0xb1c22686bf077a) (w 0xb9418f8319057e 0x1aec1b88493093e 0x127411c84a10742 0x92435e8497092a)) (q (w 0x89c19983bc8673 0x1ae435f867d07e2 0x124c243835f06c2 0x1aec1b883730716) (w 0x126c15f82c7089a 0x125c24784950942 0xce619c82490d7a 0xce619c86a7092d))))) (q (q (q (q (w 0x15f21f8c2970801 0x94424f46bb852e 0xce619c84970d76 0x19b6128832d0cd9) (w 0x125c25282970c7d 0xeec35f844c8c7f 0xc7c35dc2bf058e 0x7e424542e785ce)) (q (w 0xeec22681bd03c2 0xbac0bc82bf058e 0xd5c14b82e7071a 0xeea173c3390492) (w 0xb9c31f46bd8222 0xf1c1d642e7892e 0xe2c1a8849f058a 0x92424e84a50c22))) (q (q (w 0x189435d86a6875b 0xce417383ad06ae 0x6da124c4970492 0x92424a42e78282) (w 0xd6409e834c8493 0x1274124840a8673 0x55c34f4249892a 0xd2433b834a875b)) (q (w 0x18fe0e782048c23 0xa1233bc31d0715 0x18bc113469f84be 0x1a9e12b82ec8c5f) (w 0x6da35dc047036d 0xd4c1cb46bf82be 0x1b0610e82d2872f 0xa4217dc3e705f5)))) (q (q (q (w 0x54c0a343e784c6 0x1b1613782668d87 0x1b1e18f81910719 0x1242364c221066d) (w 0x97c14342498492 0x1a5e15686968d97 0xaf2366c361071d 0xf7c24f46cf858e)) (q (w 0xee2124c249092e 0x9e41b346d1821e 0xe321b3c38d04f3 0x19c0a646d382be) (w 0xe5a36ac17102ea 0x1a9c20846d7878a 0x1b661e282ea8d4f 0x1a9a36dc29b0925))) (q (q (w 0x127c12483c50156 0x125c2528657092e 0x8402480bc8caf 0x1b76037809e8d4f) (w 0xd5236fc3a50971 0x60c25f46e18596 0x12fc15284308dc7 0xa9403084308dcb)) (q (w 0xbba373c4bf0b5a 0xf9216dc29b05b6 0x4840fd43e58732 0x7e40a783ae8dd3) (w 0xb1c1aa414f838e 0x44006846c8dd7 0xb1c33746ed896e 0x1bb600386ec8ddf)))))) (q (q (q (q (q (w 0x992378c1db0371 0x9bc33a46f384de 0x1bd6129857c8ceb 0x1bde047808d08d9) (w 0x6da376c4b70dd9 0xd641a546f9828a 0x37c25946fb827a 0x7bc25480ab0826)) (q (w 0x23c08246fd8976 0x12c0da46ff836a 0xdc436547018372 0x1c0e11c82bc8d97) (w 0x1fe03f80fb0055 0x45a382c1010649 0x5540a5470781b6 0xa3c35382928e13))) (q (q (w 0x1c3608083288e17 0x6ea387c17b03f1 0x1b14149471182de 0x11e02380c08e27) (w 0xd3c1a48155028d 0x1c5e09284fc8e2b 0x1c66037806908f5 0x1c6e26681010a7d)) (q (w 0xeec1dc824105a5 0x1c7e1a581af0e3b 0x1052390c1210b41 0xc6419d47238246) (w 0x1c9e2f085528e4b 0x67a334c1210cd1 0xe3c31281570402 0x1b4033859e8e53)))) (q (q (q (w 0x44a396c09f0e57 0x3fc2f7472f81b6 0x5c403680468e63 0x4bc0d4473382ea) (w 0x1cde1ab86368e6b 0x12a2322c3d30c89 0xb022e2c5730b8a 0x1840cf42c187be)) (q (w 0xf341e486ce8e73 0x34003846e8d9f 0x1c23d446f899e 0x7c4258447b801a) (w 0x7d4331473b8996 0xf341e282ec8cc7 0x1cfe12f866e8e7b 0x1b3a237c01108dd))) (q (q (w 0x97c1a147418472 0x1d0e13882668687 0x1d160e582c907c9 0x1c006801108e1) (w 0x179c2c7474789ca 0x1f4115458f8696 0x138c04187408e93 0x11c23a5c0a108a6)) (q (w 0x130a3a6c08d011e 0x39c245874d03e6 0x94c176474f8b8a 0xf3412986a08ea3) (w 0x15fe2bf84c28d43 0x138c165875109b9 0x2840538453082e 0x1d4e05483cd078a))))) (q (q (q (q (w 0x93a3aac1570369 0xf2439f424f8472 0x1d5e0ec86b48e7f 0x17123acc27104c9) (w 0x17d41b2475b827e 0x1d1c2cb810d0beb 0x1d6c0a58193031e 0x1d4c27781b9036e)) (q (w 0xd0c26f475b8152 0xd4417a85f30456 0x4bc27583cb0792 0x138c39f84de8687) (w 0xb4c15f82770456 0xeec1dc87430666 0x64c0c787470686 0x13ac3a984ef0296))) (q (q (w 0x8ae05484e10102 0xcda1a1c5970209 0x9f41de875d821a 0x1712110c3430442) (w 0xd0c11083650326 0x234043822b036a 0x1d4c277875b011e 0x23c1a142218152)) (q (w 0x5440ad81b7036a 0x2a43a984ef0442 0x1d1c0c785c482b7 0x55c3a984ef03b2) (w 0x27a0adc0a902b6 0x171402f8473005e 0x63c30b85c4831f 0x18520c7c15b0152)))) (q (q (q (w 0x1d3402e85c50e9e 0x56e054815b031e 0x1374273874b09c1 0x56e054815b0986) (w 0x199c1e683c50585 0x124424b8253079a 0x12520c7c0a70822 0x1f40c74221858e)) (q (w 0x63e0ad81ef0326 0x56a115c6a10825 0x1dc0c782c38ae6 0x11ce0a88754831f) (w 0x145a1b1c5f506c5 0x119a2b9c25304ae 0x19322fac2c5058e 0xf341e2825d0e92))) (q (q (w 0x125c24a82c70326 0x1624043844d0586 0x19bc0ad81ef031e 0x21c2268497058e) (w 0x7bc1e48589092a 0x56e0c7808102b6 0x19f20c7c2c70e7d 0x1f438542c383de)) (q (w 0x6cc05f8177004a 0x17c2e18033011a 0x19363a0849c80fb 0x1134385c3c90ddd) (w 0xa94215473f892a 0xa9421e442b88ca 0xc5414a47498a72 0x15fe2c4857e862b)))))))) (q (q (q (q (q (q (q (w 0x16261e683c50c81 0x135c2668641854a 0x1d2e21984c7082a 0x104424b86410921) (w 0x1d2c0f984a3085e 0x56c2bf818d0156 0x9c155807e8e97 0x7c4254407f8526)) (q (w 0x12ca2c1c5830986 0x8ae25c84ad0456 0x1d3e26682c708a1 0x129a15dc2c70575) (w 0x1d2c331840503e6 0xf1431d873a8ea7 0x12cc15280a5089e 0x10c43a984bf0b06))) (q (q (w 0xf343a581f102b6 0x160c33184a68b07 0x9438945838e96 0x1b3c25946638c12) (w 0x113c25884b90472 0x56414846cf895a 0x1cf6129873c82b3 0x12c2320c6410a71)) (q (w 0x1c42df422b8456 0x143438584568e97 0xb0c3a3470b8a1e 0x23c33185be8587) (w 0x125c321866e8cc7 0x114a3a9c3c9092a 0x7bc27084e30dde 0x16fc304825d0ea6)))) (q (q (q (w 0x204047808d010e 0xf240b481bb036a 0x1bbe2e280710b06 0x64416181d70169) (w 0x1b5a3a9c5c502b6 0x125425084970c86 0x190e0de84a3094a 0x13ac27682c5072d)) (q (w 0x7bc27084e303a2 0xf1405a81db0c86 0x1d4c0de81a502b6 0xa4c00f85bf0072) (w 0x1adc30a826704de 0x160c0d7809f02a2 0x7462e2807102ee 0x1c401c803b0b7d))) (q (q (w 0xf142fd81fe872f 0x139c12784dc83ff 0xa5411481ff09c2 0x27c01a839703a2) (w 0x5e41e681bd035e 0x1c40bb85830d6e 0x18ec22941af8b8a 0x125a0e8c4e109c6)) (q (w 0xf1424a844d0c76 0x7bc0e841ff879a 0xf14148829703fe 0xaec22941d1879a) (w 0xf341e484e109c6 0x113415d849683ff 0x9740ff81ef092a 0x1634040808703a2))))) (q (q (q (q (w 0x1c42c183cd0792 0x26405a41d18b8a 0x7c2df808f005a 0x9bc13a82710526) (w 0x7fe133839700e2 0x7c2df808f0371 0x6bc0e881ff052a 0x160c37786150d6e)) (q (w 0x6be2e2807102b6 0x746017801f0b7d 0x6cc2df860902ed 0xa540e8858d011e) (w 0x28c01e41ff80e2 0x4fc0ac824f813e 0x7fc002800b011a 0x6bc241815980e2))) (q (q (w 0x7fe0ad85830b8a 0x74137861504cd 0xbc0e885bf0526 0x6bc0ac8071013e) (w 0x7fc0ad85830b8a 0x16fc073817682b3 0x7fc0ac808f0366 0x160c2e28071035e)) (q (w 0x1bb40fa868682b3 0x6be0cc8195031a 0x7d420980370455 0xc4c385871f0cae) (w 0x27413380c900fe 0x6341e68081011a 0xe1c137825d0156 0x6bc107828b0512)))) (q (q (q (w 0x160c047858302b2 0x125c350849c80ff 0x7d420884950922 0x1fc04f80350456) (w 0x564055818d0516 0x6ce00f809e80ff 0x120c05f806f0526 0x74610781b90206)) (q (w 0x1244226864d092d 0x7d436741ff892a 0x7440ffc08103fe 0x6bc0c6858300fe) (w 0x199203fc1590402 0x1bc0d94047808e 0x74610680470367 0xe1c0a580c30691))) (q (q (w 0xa54147806900de 0x6e40db810303a2 0x6bc0ca818d0b06 0x1fc0ac82010156) (w 0x2940ac818d03fe 0x190420e407f82b2 0x6e20d7c50d087a 0x1c42df808f0206)) (q (w 0x1fc2c1815b0bd2 0x12c20e8c1590402 0x99a0ffc49503ea 0xadc01782910c2e) (w 0x23c10f82250b1a 0x6240c285bf001a 0x1b9c37e422b80e2 0x7d4236427583ea)))))) (q (q (q (q (q (w 0x7d4259428988d2 0xf3413a42bb892e 0x128c110863c84eb 0x27c13a842f089a) (w 0x23c15d81b9005e 0xf140e8822b0512 0x1fc2c1815b079a 0x7460ac8201014a)) (q (w 0x1304115c2cb0c79 0x7d4218844f097e 0x9d60ad83cd078a 0x2c04680690cc9) (w 0x564055858303a2 0x129411584a283a3 0xf341e2842f089a 0x564052807f02b6))) (q (q (w 0xa2607386148457 0x17d422d82cb0a75 0x17d433781ae8beb 0x9bc14981b30102) (w 0x2ac0ad83c904ce 0x9d40378289000a 0x74403f80a50456 0x6be12e858302b2)) (q (w 0x192414b85f505d5 0x2941e683c5035e 0xe020d7c15903a2 0xe02115c3cb078a) (w 0x19440d94275852e 0x974133826f0526 0x1bc00283cd0792 0xe0413a86488703)))) (q (q (q (w 0x150c1a9852f0bca 0x15142a382bb0512 0x5e41e583c5035e 0x564052807f0b06) (w 0xeea0d7c1d100de 0x8d42f982b704ee 0x182432482950c2a 0x1c086868084eb)) (q (w 0x86c10f81b505a6 0x9bc13382b70282 0xbd41dd4267800a 0x9430a81770e86) (w 0x61413a82670526 0x99e03780050312 0xf340fa86e50df9 0x20408281b884df))) (q (q (w 0xb4a13ac25d0e7e 0xeec324824104ee 0x8ac1a882750772 0x9bc21784a3054a) (w 0x5e413385e90576 0x804052807f02b6 0x6bc0e8800302b2 0x424082407f8b06)) (q (w 0x12ec0fa849e82b3 0x12bc0fa8492835f 0x99e1ab83b883a3 0x104a137c3cd0db1) (w 0x124213ac41103ea 0xe06256835383ea 0xeec1dc8241066d 0x160e12b865c879b))))) (q (q (q (q (w 0xc922f2c5f50bc9 0x86c12d45f585e2 0x74c102425984b2 0x17ee170862a84b7) (w 0xee2315c3a90d11 0xd5231dc36103aa 0x66412d463d8812 0x190e0cc838c8c83)) (q (w 0xc82324c1e30775 0xc861c480fd046e 0xe2630f85a509c5 0x79634a81e5077d) (w 0x125a2d2c18d02e1 0xa7421845e38bc6 0x7cc243464d897e 0x6341c941f183e2))) (q (q (w 0x197605e8732890f 0x199614c829d087d 0x1994223829b0a89 0x1484152843a8ccb) (w 0xd14027814c8d0f 0x1a1c295468982aa 0xb1c31546878cca 0x1b3e11c855e8c57)) (q (w 0x1b5e21c829b0a15 0x1a26148868902e5 0x110236cc5bf0b3d 0x150a372c53f0536) (w 0x1a22373c4450536 0x124c202866b00e2 0x125c152829b0946 0xa5c0f8857f085e)))) (q (q (q (w 0x15fa0f8c1f3034a 0x7c60f881a50152 0x1634047808d0db1 0x944256440580e2) (w 0x84410546898976 0x1a9e10786a68417 0x1d0a33ac28b0ce9 0x1c439546ed809a)) (q (w 0x1bf61eb84fc8ddf 0x101a302c3d30c09 0xf4c1f244078022 0x1b2e16f86ca87cb) (w 0x195a34fc3710d3d 0x163439646578812 0x1cae1ef86a48e17 0x1962382c3a70e09))) (q (q (w 0xe7c1fb46598bba 0x1ab600286ac87ef 0x19a238bc3e10e2d 0x3540f2466983da) (w 0xca61d2832883cb 0x4520a7c3d7029d 0xf843a2472d83de 0xa1617182848e7f)) (q (w 0x15da171c3db05dd 0xb64175474383de 0x101e06c84068e8b 0x1caa16fc2df0d3d) (w 0xf641fb469f85ba 0x1bae16c86ea87ef 0x19a2160c2dd0581 0xb8420542dd87c2))))))) (q (q (q (q (q (q (w 0x100e1ea84028cd3 0x1d0a27ec3e309f9 0x133c237472b87c2 0x179c1b4834a88df) (w 0x1a4e00d869286d3 0x9ba3a1c5e90409 0x125c226822103e2 0x8120f8c1f3014a)) (q (w 0x10a2110c18503ba 0x115a137c51d04a6 0x8123a9c40f04a6 0x19c09c4185830a) (w 0x1d5600d81748273 0x15f23adc04d069d 0x19c05f475f84a2 0x4e609c80108ec3))) (q (q (w 0x122a3b1c3130695 0x7ae0f981eb03e2 0x33c06980ab0259 0x107c12a850e83e3) (w 0xe340aa817283e7 0x1a6603386988917 0x242cf86ef0b85 0x1d9e03f81728ecb)) (q (w 0x6da139c2730521 0x73406985df08aa 0x177e0a0858e88ab 0x30a12ac2550c09) (w 0xbf4003800d0022 0x1dae09b84068ed3 0xf923b6c0110179 0xb2c34f476f858a)))) (q (q (q (w 0x1dce0e583e48ee3 0x6ec0dc81d70ed5 0x1dde0a081b48eeb 0x50434e802102e5) (w 0x3843b581728ef3 0xd8c1dc40218042 0xbd437683ba86c7 0x170c11a860a85eb)) (q (w 0xd9211ac291052a 0x170e1e683630d92 0x182e1af8277071d 0xd8a3aac01d0ea9) (w 0x5ca3bdc5c3021e 0x38c3b5477d80d6 0x121a3bfc17302ea 0x9e41c9436786ce))) (q (q (w 0x66418f8279871a 0x190c0ca8768890f 0x6443b44643871a 0x7540db4781830e) (w 0x1afe35f86368f07 0x10b23c2c19f071d 0xd323c3c06700da 0x1c00a47898906)) (q (w 0x1e2e2a48011001a 0x1e360088007017d 0x44006800708ed 0x7ac0d6478f8a26) (w 0x9240f584888f23 0x1e4e0f585868913 0xc9a3cac3570719 0x14ba3cbc3a70202))))) (q (q (q (q (w 0x6b23ccc50f0472 0x7d425341ad874e 0x74c0da479b83d6 0xee60e983b88f3b) (w 0x1e7e02d829b0d95 0x13423d0c0370a31 0x12e23d1c3a3073e 0xf3a3d2c4a70202)) (q (w 0x1c23e47a787b6 0x1ea629e800d0022 0x19123d5c409079d 0x7041f2464583d6) (w 0x7ac0d547ad8a7e 0x1ebe09e82a08357 0x14a2077c0ef05f1 0xe2a17cc37306ea))) (q (q (w 0x13a23d8c30305fe 0x4aa2b6c5fd0ada 0x5041a6412b81ee 0x1836069860c8f67) (w 0x7223dac3a90579 0x5c05b41c7838e 0x1caa00bc113022a 0xdec0fc40b782f2)) (q (w 0x7241e383ae8393 0xdee0ad860c8393 0xe743dbc1eb079d 0x1eee0f587aa8f73) (w 0x179e1a785e704c9 0x196a2c1c3d30b05 0xea428f465b873a 0x1efe13882d28f7b)))) (q (q (q (w 0x1eda348c3e30d21 0xe8c3dd47c18746 0x1f161ab83ba8f87 0x11e23e3c31f0f29) (w 0x48437e47c983be 0x44c0b281a88f97 0x8e43cb416583d6 0x14b23e6c32d0f2f)) (q (w 0x59232dc1eb0cb6 0x149a3e7c1c1073a 0x4043e787d18242 0x1324204865b0a4a) (w 0x137c2968493095e 0x6a60f581a88cb7 0x18723e9c2f9079d 0x187632d84c9014a))) (q (q (w 0x29422c82f30a49 0x14b424984c90c3a 0x1edc26442f38cb6 0x14841f1861d8812) (w 0x132426f85850f7a 0x4043e881648cb7 0xf8c25787b70a4a 0x132424984090a42)) (q (w 0x59626f84c90f7a 0x184417887050a49 0x99c3e2832b059a 0x10240f587d306ae) (w 0x11640de852107c6 0x59432d87bd037e 0x124c25784c909be 0x7743e4416585e6)))))) (q (q (q (q (q (w 0xf6c2c2861c8cb7 0x1ef43e4c5210a56 0xc7c32147d18992 0x196e0ef865b0c87) (w 0x196c133832b0e09 0xd5c2e7865b85e2 0xd5c32d47058a4a 0x4040f587348cb7)) (q (w 0x1c1424984c90a4a 0x132424982f302ca 0x13240f587d30fa2 0x149c1ef8409095e) (w 0x1c1626487bd0a42 0x34c39ac04f028d 0x196c19b85cf0692 0x99c3e285250482))) (q (q (w 0x6f424984c906ae 0x1f240b282f30e0a 0x149c1ef861c82cb 0x59417c42f38a42) (w 0x13243de84af05e6 0xbce105831682cb 0xfca19bc2390f69 0x1c8429342138426)) (q (w 0x124c3e585268c3b 0x196e26f852d0992 0x1a52382c36b0a51 0xfac3ca87c5046e) (w 0x1cbe39786d48e43 0x64c18e82b30725 0x132430e84928567 0x2b420d47b587c6)))) (q (q (q (w 0x161c0c180370876 0x48426481eb03fa 0x116424985270a16 0x132429587b5037e) (w 0x2b6290852507c6 0x18720fec2bf0d3d 0x132424983e3037a 0x1cba21dc4df0a42)) (q (w 0x7f409083bb06c2 0x6fc0bc84590e42 0x142c09081fb0aee 0x124c080843b0a4e) (w 0x13d42918525015a 0xf8c0b284c903d6 0x2b632d84df0a42 0x10ee0a9815702e1))) (q (q (w 0x116608b80db0da9 0x1cb22c3c32b0f2d 0x5f40fc461d806e 0xe641cd85328cb7) (w 0xdb41b885668e5b 0x1e5e08f85ec8e5f 0x7a23dac08b0ee9 0x7a60db81bb0216)) (q (w 0x108a3dec5e505d9 0x15ce2b9841904a2 0x15023e4c3990a7d 0x94c28647d187a6) (w 0xbac17782c50fa7 0x9dc11b82b48fab 0xe4a11bc38f071a 0x1b8c21847d7856a))))) (q (q (q (q (w 0x180421a46e387d2 0x7bc21743e987d2 0x343c64601886a 0xe942ad478d81b2) (w 0xb1c3a247d98742 0x5f42bb474588be 0x1f761d2853e8fb7 0x145219ec1210679)) (q (w 0x197a3efc50d074a 0x47c30e47e1857e 0x109c0be84128c3b 0x47e0fd81f9023e) (w 0x1c00680bd02e1 0x137401b84168fc7 0x138c0f784968fcb 0x11a40f784708fcf))) (q (q (w 0x10a4162841c8fd3 0x11840e585648fd7 0x143404184568fdb 0xe761ce853a8fdf) (w 0x14323f8c0e30da9 0x1192375c4570dd6 0x1a723f9c44f06de 0x30c2f347f581c6)) (q (w 0x14dc16384628fef 0x14cc1cf85368ff3 0x15dc3f647d98fb2 0x1dac3c1457783f2) (w 0x101c3f14783801a 0xe761d4839c8fc7 0x1f6a3f6c36b0a31 0x1c1429547db87ba)))) (q (q (q (w 0x39c061452b8e5e 0x15941cc85588e0b 0x14ec1d2855e8e5f 0x189c2ac472d8e5a) (w 0x1b7e36f84b08c4f 0x1fee28a832d0a2d 0x1a7a2d5c5ab0a59 0xc7c1c647fd858e)) (q (w 0x7bc0fd419d833a 0x200604780bc8fff 0x34003801105ed 0x4e609c87e29007) (w 0xf3a3f1c3a509c1 0xb1c22948058b92 0x202616983bc900f 0x1e2a405c1090f19))) (q (q (w 0x156a237c46f074e 0x13563d184d5074e 0x14522adc1d30b85 0x1da2406c4c7074e) (w 0x1572407c1df03ba 0x12c2408c4d70202 0x1572409c53906de 0xf3240ac4d7074e)) (q (w 0x14e240bc0d303ba 0x159240cc55d074a 0x15621eac3df07aa 0x181240dc4d30202) (w 0x17c0ba481d83e6 0x4e606c8138903f 0x208606780d30259 0x134a411c2510c09))))))))) (q (q (q (q (q (q (q (q (w 0x48c20c47238e46 0x17941f244198a2e 0xe761ce85a2904b 0xdbc3d345a3879e) (w 0xf3a3d3c4ad0a36 0xdb428d48279026 0x12ec1b785629053 0x46008847a9057)) (q (w 0x146a23dc54d1005 0x1c0a401c439054a 0x14c40084703874a 0x20b615284d68023) (w 0x94c21382a50819 0x20be17582ed1006 0x15a2418c78d0f39 0x10ca419c449054a))) (q (q (w 0xb14137482d905a 0x118241ac2ef05d6 0x20ca41bc5650596 0x14b2419c82f058a) (w 0x20d241cc4490536 0x9442b848339066 0x15c617582ed1006 0x1472414c8290a15)) (q (w 0xdb42b148358ff6 0x1c9c203483b8a4e 0x20fe20385ce907b 0xd3a420c01b0c29) (w 0x1812421c1710626 0x48c302484584ae 0xb1434f484784ae 0x14ec3a487d49093)))) (q (q (q (w 0x1f5641788330fd6 0x18540c683130bbd 0x30a3f5c14102e6 0x157a417c06b00e6) (w 0x1fc2419c4d90202 0x4dc22a47f1819e 0x188c190831688ab 0x5a408186d9045e)) (q (w 0x212e0db81b9027e 0x146a426c36b0ac5 0x78416947ed8fda 0x364003876c909f) (w 0x19d41a440d9801a 0xfac186830502ea 0xf323b6c3570f2a 0x1d3c26546d18da2))) (q (q (w 0x17cc139836490a3 0x9cc11a83ba84e7 0x5d4079876a86cb 0x74c2d9825b02e6) (w 0x214e0c6876c8be7 0x1aa242ac10f0259 0x14da42bc82102be 0x343534859858e)) (q (w 0x1c9c2da84551086 0x1a74071814102e6 0x115418983689087 0x16221b4c1410d3a) (w 0x1a6402345898536 0x1d4a42dc14d0016 0x149a137c26f0596 0x1ef242ec4430536))))) (q (q (q (q (w 0x14d23dec0a50ae6 0x1b94292485f87ca 0x10cc14d84c88dcb 0xd9c42b838c8993) (w 0x1ef605587bc86cf 0x1cce32e80e70e65 0x1d9a3d0c7a10849 0x17c3c3476780e2)) (q (w 0x215e05485c48f0f 0x10123b2c00f0ec9 0x7ac0d644058502 0x18ae16c862a835b) (w 0x122a31ac3a50c69 0x33c243448b830e 0x1afe09b86be890f 0x1e2216cc2d90b05))) (q (q (w 0xe9c3db4583828a 0x1e5e0f787968f13 0x17b23edc1f50fb5 0x2e409845ed83da) (w 0x4c61e181c88173 0x1c0a0e4c0130ec9 0xf8419e42e185c2 0x1c0e1ee8796867b)) (q (w 0x17b2348c1eb0d21 0xf2c09845ed87ba 0xda41bc88428263 0x6dc04d87ea86d3) (w 0x8060a083690402 0xda631f81090c31 0x198a3b0c06d0ec1 0x212c33d466380e2)))) (q (q (q (w 0x163403882810372 0x1a4c00f87128ecb 0xd8c087855a8d27 0x103a389c1d308aa) (w 0x37c3cbc41d058e 0x96a3f5c2eb0af2 0x2022389c7bd0e26 0xd7c15a821b0eba)) (q (w 0x1e3407c838d0726 0x74c2d9848d06d2 0xd7e12d80a9014a 0x182c16982170e65) (w 0x2342f9810f077a 0x20841af809b011e 0x1ef40e9825b0e26 0x1e321c6c0ab014a))) (q (q (w 0x1a1c3f5460b821a 0x2ac054838d031a 0x101c418438d814a 0x1d76410877a8e27) (w 0x135417587b710a1 0x1a1c052852b071a 0x2943f544d58152 0x6343f847eb8156)) (q (w 0x7ac2ff86e49013 0x81408d87eb0992 0x1b5406d813903be 0x2024054818d0bc2) (w 0xe363de838d09aa 0x6160ee88210309 0xe363de80ab071a 0x2340bb83130bcd)))))) (q (q (q (q (q (w 0x74c0a081b70136 0x2a434387ea8993 0x106c1b6842689ab 0xe3442984d48bff) (w 0x1bb411a438d8f7a 0xeec10282410eca 0x9cc3ae83630416 0x74c2d9818500e2)) (q (w 0x23407385be846b 0x18543bb81b70066 0x1c40e982350282 0x12c02342358156) (w 0x1d22139c14d0016 0x20b4148825d0c56 0x1c43f582970856 0xe3411a80a9014a))) (q (q (w 0x198c1b4442b8f7a 0x5d40b985f3027e 0x1413944d580e2 0xa040e484d5029a) (w 0x614038818d02e6 0x10ac0c6876d0156 0x14fa139c38d0f7a 0x15ac40e438d865a)) (q (w 0x14fc2f283f68857 0x2942a185450a8e 0xfde139854104e6 0xfdc10086450999) (w 0x9cc2a385af0a82 0x13563db84cc87ef 0x2ac0e9875d04b5 0x143c11482848b7f)))) (q (q (q (w 0x97c1c18319062e 0x6d40b4852f0416 0x16fc0bc81890c16 0x14f42a281d306c6) (w 0x6142a180a90cca 0x1f0426642858156 0x16bc1398543050a 0xa1613983f70a42)) (q (w 0x13340f586830a7d 0x16bc1fb82850992 0x48c12a428584e6 0x1234086855a84ab) (w 0x1c921c1c1d306c6 0x15041b3832d0ad6 0x9cc29f8547031a 0x1cca1b3c2850156))) (q (q (w 0x13ec1af808d011e 0x14fc1cf84d5031a 0xa141b381850a86 0x13321afc0ab04e6) (w 0xd7c2a382010f72 0x6341af876d04e6 0x20942a04201850a 0x14fc052845d038a)) (q (w 0xde40c68843099a 0xdc42a188530a8e 0xa1413985210402 0x8061078348838b) (w 0x40440d81230841 0xd7e0f585a2850b 0xd9e055856b0a81 0xe7e10682190ca9))))) (q (q (q (q (w 0x14fa16cc2d90829 0x9cc1fbc0ab0856 0x9cc2a344c98cae 0x1502264c4c9094a) (w 0x1326264849f04e6 0x109a26ac1890fe1 0x128c2b1855d04aa 0x168e16b86588ab7)) (q (w 0x1e740b582f506c9 0x33431f83330c16 0xe0c2e183630ef6 0xbd60e985b308aa) (w 0xd9626683a30a85 0x135a1c1c3a309a5 0x20c17045af8746 0x125c3af84908b7f))) (q (q (w 0xbd40e2849f0bc6 0x8ac12442f58992 0x8d40e286870946 0x16d41a881790316) (w 0x6dc01981050686 0x74c17a81410eee 0xdc08a418b8992 0xd9c115c41f038b)) (q (w 0x4040f5850f0156 0x9cc11ac53f099a 0x1df20c5c18b0912 0x83c1cf42f5827e) (w 0x60c3954343842a 0xd4603286d88307 0xd9e0dc81d90f05 0x1e0a1cfc7e309cd)))) (q (q (q (w 0x2d21b3c3670206 0x27c01c802f0de2 0x6dc09f80be8993 0x21c1f745c38372) (w 0xcfa1f7c08f011a 0xf3e09083cf06fa 0x1ada1a6c2610699 0xd4421645e380d6)) (q (w 0x32c03a81a286a3 0xd0c1a8865d018e 0xe8c26340758502 0xd4640384e08687) (w 0x4c616281c10261 0x1e42216c04f0c9d 0x1d42cf45f3837e 0x167e3e9841c80eb))) (q (q (w 0x6aa31fc04b0eb5 0x1a4a0d5c1f90aea 0xd6c1a64575800a 0x50c131834e869b) (w 0x83c106828e8287 0x5dc02f81a2841b 0x31c05e80c10cba 0x12c2c640bd8196)) (q (w 0x30c41786848097 0x48419d434f8416 0x50404785bc86b7 0x1c5c25345bd880a) (w 0x15a2322c4c10826 0xf9a2adc51b0ab6 0x67c2f043e780d2 0x1c3a2f0c0d701a2))))))) (q (q (q (q (q (q (w 0x23c17b464f837a 0x140c1134655811a 0x4c38a46598a9a 0x12e232ec211041e) (w 0xfa4254468386de 0x17b62f684d687d3 0x19a2342c85f0a65 0x1024402469386de)) (q (w 0x143c40182ea8de3 0x2941c482ec8e2f 0x1eb42a047258812 0x29416a475b89c6) (w 0x1d7e20486608ebb 0x10241e881eb104d 0x187e30f87e08ecb 0xbaa32fc4090cbd))) (q (q (w 0x704342476d8812 0xafc32f468589c2 0x1a0e341855c8cbf 0x69e11c81a705c1) (w 0xb8610c821705a1 0x87610d821d05a1 0x105a3a8c4090ea1 0x28421a477d8146)) (q (w 0x138c1c482eb054a 0xd7a3c1c40909da 0xbc42d1435f834a 0x18b6204862c8f5b) (w 0xd7a18dc4090635 0x1a0a1afc40907a2 0x1d6a3dbc82b07ca 0xafc051855b0262)))) (q (q (q (w 0xafc3c1835f05aa 0x4c615f868505aa 0x143c05880af0fa9 0x69a058c40907a2) (w 0x20ac34181a7865a 0x10241e8818b0f6e 0xafc16a835f0162 0x2c609881a5073a)) (q (w 0x10241e8818b0ec9 0x6941ce81310162 0x4c613181468163 0x51e2ac85bf08c1) (w 0xd7e27483e509cd 0x137427481a709cd 0x1a7c29f41a78382 0x3c417d43d18ab2))) (q (q (w 0x9b42cc86fd029e 0xebc19881eb0eda 0x1504240854b0762 0x10820a7c34107ca) (w 0x14fc27e81250146 0x6941ce814f0ab2 0xe741bc81a706be 0x2c415f82d5034a)) (q (w 0xf4c1eb84e88163 0xd22058c75d0162 0x4c20a7c38b060e 0xe3c1a4834b032a) (w 0x53c14741318cd6 0x14340fe852e829f 0xbb2058c0b10a6a 0x102417241a78812))))) (q (q (q (q (w 0xafc2a3855f0472 0x159429d81a5073a 0x15020fec0b10a3a 0xbac297426d871a) (w 0xbb605082b685cb 0xada17dc0930b19 0x94429a40af815e 0x187c2a342b78a1a)) (q (w 0x29420481fd0162 0x4040d640b185aa 0x1fbc22b8515037e 0x1c438a41ad89ba) (w 0xcda0fec3e70522 0xcc6232855d0106 0x1024297874905d5 0x6940d68488866f))) (q (q (w 0x1ff42e541ad8812 0x16321afc82b0fe6 0x97405a80390ca2 0xd7c038829100ea) (w 0xf9c2eb82810f76 0x198203ac4090d46 0xe3629f845d0f32 0xf3c177438f8812)) (q (w 0x15cc348846508c2 0x6942c081eb071e 0x1ff427443af8812 0x15b41d784e308a6) (w 0x160403a8489014e 0x10240d685d7034a 0x1a44090848880eb 0x138422d852f0a6a)))) (q (q (q (w 0x1d620481a500ea 0x143c286862b08ad 0x1d615f8074835b 0x8b434b880306a9) (w 0x143c28984dd0d2a 0xebe20482cf057e 0xec6415869f0b95 0x1a5432c869f0a79)) (q (w 0xec40388293045a 0x1eac16782cd057e 0x16040f583af0bae 0x1d60588075034a) (w 0xa4a10dc21b0d81 0x1ce2116c0710616 0xc1c38e829302ae 0x8b42ca85cf069a))) (q (q (w 0xd5c312838b07d6 0x2c403a81a507ce 0x8b418e8694845b 0x1d41ab838b0f62) (w 0xf8c27440758162 0xc440fe422d87be 0xf6429a41fd851e 0x29403a42cd8a72)) (q (w 0x143c1ed851a8617 0xcdc1af87aa875f 0x7f412e81ad0152 0x7ac15f85d50316) (w 0x102403a81a50b02 0x10dc11341ad8616 0x99c120831d060e 0xe2c3128131101e)))))) (q (q (q (q (q (w 0x1d40d683570f62 0xbaa03ac0b1034a 0xafc1c784090bae 0x175c1728075052e) (w 0x102403a8297057e 0x143c0f586688263 0x18f426e41ad8a7e 0x14c4156833683fb)) (q (w 0xb962bd84e8855b 0x48408085ef05f5 0x14fc0d685cb0912 0x150420481a503d6) (w 0x6b609885d709c6 0x6b42eb865f00e9 0x175c09882cf055a 0x4c603a80b1057e))) (q (q (w 0x29420482bf0719 0x1f8403a41ad8262 0xeba156c409035a 0xafc15683db0662) (w 0x4c40528409035a 0x14bc1ed87e08263 0x102403a81310a72 0xf7c0a385168263)) (q (w 0xa5c15f838f0eda 0xd54270414780ea 0x51c2978297057e 0x1f1a0d6c40900ea) (w 0x205c0ef80110332 0x9dc38e8147035a 0x2c4098835700ea 0x17742258548828f)))) (q (q (q (w 0x51c34a85310a26 0x2c40d282bf0b02 0x102403a81310556 0x1d40e4865c80eb) (w 0x13ba03ac281034a 0x2c62e8856907ba 0x134426c832309a5 0xc441474131898e)) (q (w 0x6b60f786e8828f 0xa3e14783110b45 0xa0403885bd0db1 0x18e0318622855b) (w 0x7f6287880303f9 0xbee29f85cb0cd1 0xc1e26e8751082d 0x1852185c58b08fd))) (q (q (w 0x2fa039c0e700e6 0x1ddc17380330112 0xae620482b88663 0xc6c12e87ad0645) (w 0x131c26884d909a6 0x4cc198431b857e 0x18ca099c0730c6e 0xc6c1478347012e)) (q (w 0xbb2147c07505aa 0xb5410e828f04ee 0x7f41d887aa843b 0x4cc2e280b10142) (w 0x1d415f831b043a 0x1502058c72d05aa 0x4ce2a3853f0646 0x147428a87fb0649))))) (q (q (q (q (w 0x10e20fec1b901fe 0x145c10ec4ad05ba 0xbac099428f89ba 0x102414b82f10712) (w 0xcc42e28249051e 0x4ce20482af057e 0x4cc117806f0529 0x2c41788131028e)) (q (w 0x1942099c07505aa 0x51e0db8409057e 0x51a136c26d0a8d 0x1cb4099825d068e) (w 0x4c603a82f10262 0x4c2099c3890769 0x208a098c2d5012e 0x133424481478242))) (q (q (w 0x134426c84c309a6 0x11da175c409098e 0x71a176c08b0112 0x40c1fe878d01d6) (w 0x6e40fe84770176 0x14441a082ed0df2 0xf94031851d08ea 0x137428e86fb051e)) (q (w 0x2ee24885170a2a 0x2ec075c0730661 0x2ec0de81328177 0x15cc39240bb857e) (w 0x6e42b680ff0456 0x102412480870146 0xafc17580bb0267 0xbac07585c50446)))) (q (q (q (w 0x4cc14740bb812e 0xabc19885c50492 0x1cc404f40eb8812 0x28c03781b90ada) (w 0x1cc2e28249010e 0x25c20482bf01d6 0xb5c16882eb0176 0xb5403a80b10262)) (q (w 0xcf424a40978e5a 0x14cc29a832d0a5e 0x25c286853b09c2 0x1b7204bc2d5014a) (w 0x1f442a340b1810e 0x18943c240bb87aa 0x3ae138827d0672 0x133415f869f09a5))) (q (q (w 0x1072098c075098e 0x1f7c3d341338e06 0xf420fec4090a1e 0x8ae2eb82bf0cd2) (w 0x8ac29a86a50a5d 0xec420485d7057e 0x102a0fec2bf03fa 0x17140fe422b8812)) (q (w 0xa3e17d852e83fb 0xb4620485d50e2d 0x10f2147c5d5051d 0x15c216bc441074a) (w 0xb4414784090baa 0x7f60fe80a9057e 0x6ba147c1f50939 0xafc1c082bb0d3e)))))))) (q (q (q (q (q (q (q (w 0x9dc07541fd83fa 0xee01d80c681d7 0x4ac07d803f0072 0xfe18287690f2a) (w 0x19d404f84c90075 0x173c1a4871f080e 0x178405a8729007e 0xd5c38e81d903aa)) (q (w 0x90c11f83570b06 0x7f409880eb05a6 0x1da441f403b812e 0x9c438e81d9007f) (w 0xfac3128197029e 0x4c401d82af0f62 0xee04b81fd06ae 0xa9c38e8271029d))) (q (q (w 0x74c1dc85b30482 0x7f41ab81310076 0xa9c33b403b812e 0xb3c1ab81db0b66) (w 0xec0ed85b30d2a 0xee04b813103fa 0xce17380330eed 0xec09880730559)) (q (w 0x50c188834e812f 0xec04b80050016 0xf7434984fe8077 0x18a423684db03da) (w 0x83c004800f0026 0xb4a04bc5070422 0x86410a820d015e 0xd241ab8097042e)))) (q (q (q (w 0x13dc27984c505c2 0x1d401d8211041e 0xdbc1b985668077 0x12f41b584be80eb) (w 0x1024177407580ea 0x2be20480de812f 0xba206fc4090579 0x102414340eb8812)) (q (w 0x4ae204824a81f7 0x19c2098c4090499 0x102400c41438812 0x53e20486668033) (w 0x9220cbc4090805 0x102437041ed8812 0x85620482e283fb 0x191a10bc4090911))) (q (q (w 0x10243c442198812 0x90e2048272847f 0xf3a0c5c4090315 0xf7c2b042498812) (w 0x80610882008497 0x1d7a015c02b004d 0x452126c2390592 0x65435a4273878a)) (q (w 0x15d2143c25b03a6 0x21640d3401b8036 0x29c212854304a6 0x14641e180a108c6) (w 0x118c3fe8518857b 0xb4629b8543014a 0xb4e1e582dd03d9 0xaf422282d109d6))))) (q (q (q (q (w 0xf0c34742bd8ac2 0x45a168c1250796 0x5d406d84a10f42 0x12f41e5812505a2) (w 0xc5a092c425057a 0x8c618f86b90462 0x5ca168c72b03d9 0x90c0f642e180e2)) (q (w 0x12f41e583c309d6 0xe4a171c543057a 0x28c3fc428d851a 0xf0c057876d084a) (w 0x14a437382e98a86 0xaf425e805f00e2 0xa7c10942eb8ac2 0x92404b4213854a))) (q (q (w 0xa7e1e383cb0786 0xb8c2b082eb0249 0xbae1288518824b 0x922174c2e90ac1) (w 0xf1c1e583c305d6 0x158425082e30a86 0x8f400c424985d2 0x11141518213067a)) (q (w 0xa041f983f9014e 0x49417185050a9e 0x94417484a10492 0x6615e85610a86) (w 0x6429480a70dcd 0x6628c82e9024a 0x1db2092c7d90f55 0x6ea109c4350536)))) (q (q (q (w 0x138a11ec13f008a 0xbc431a4249858a 0xaf614d82c08547 0x28420b85890869) (w 0xb8e27184dd0146 0x114c16383c50425 0xc1a109c4e309c2 0x114c1638213014e)) (q (w 0xf1427184e105c6 0xb8e07182308427 0x84c26f80710b89 0x1384162830685d3) (w 0x5d4331809f072e 0x13bc2e282f50282 0x84c26f807f078a 0xba427181eb0986))) (q (q (w 0x11c071836685d7 0x198c04f8755072e 0x139417a814102ea 0x84c26f807f09b6) (w 0xbac17481eb0986 0x1d9c2e240478b8a 0x11e10984df008e 0x138a109c3a10f55)) (q (w 0x8b6116854107c2 0xfa2174c1d90371 0x23c1b342eb8dc6 0xbbe2e281ec85db) (w 0x1eaa17dc1ef0f55 0x1a7c28543078b0a 0xdd425c43178a4e 0x55c369431b8a4a)))))) (q (q (q (q (q (w 0x14b40ec82668647 0x14b2192c32b065a 0x181415f832b0ca6 0x142c128869f067a) (w 0xbe42c285270636 0x69a198c521095e 0x18ec23c425784ae 0xcac19683250a5a)) (q (w 0xc7c293833b064b 0xcc40f643378632 0x208c29043318796 0x149c0cc87950b56) (w 0xcc426f85850a16 0x106a19cc4af05f2 0xce419280ab0c36 0x16141e185270a16))) (q (q (w 0x137c0b284af05f2 0x16141e183370662 0x14940b284af05f2 0x137c055841a82cb) (w 0x7b429381210246 0x812091c1650796 0xd5c1e64165832a 0x147c1ef822a85f3)) (q (w 0x74409185250a42 0x74602682648247 0x52a115c2b107d5 0xd841e64265809e) (w 0x5f4318432581a6 0x48e09185268663 0x74219bc6ff036d 0xa1439141d184e2)))) (q (q (q (w 0x12ca138c1170232 0xb1c3af42858ea2 0xd1e0de87908673 0x226044808b05ed) (w 0x22e26682db0865 0x18ca022c0450d75 0xa5c160434f83b6 0x151c1fd851c86ab)) (q (w 0xe0612882da86bf 0x1bbc3c380c109f6 0xf7c27d4389827e 0x140c09f80c10712) (w 0x304279813f0182 0xa6c2064389827e 0xe3e1b88018871b 0x1b41c443af8f56))) (q (q (w 0xec62f2876c8713 0x1b6c1dac1ef008d 0xd6a1e7c6010fce 0x8b4271854104da) (w 0x15021adc83904db 0xb7c24a43d190ba 0x4dc1b4840685bf 0xb8c1c4808f02d6)) (q (w 0x50410583890006 0x19b413642e380e2 0x1b5c1e886e506b6 0xd6e1e781ed04da) (w 0xc64116876d04d9 0xe0424b426d8bca 0x12442178493093e 0xc643da835b04da))))) (q (q (q (q (w 0xbb420382790206 0x17c03880030462 0xe24171822d0416 0x50409b816b02de) (w 0xbfc15a8390826f 0x4dc10f8303044a 0x4de02f807102d6 0x13ba0b5c38f0249)) (q (w 0x15020b7c5650242 0x84a0f9c57303e6 0x150c2978521071e 0x136416c84ca8427) (w 0x1c9c09c421f89a6 0x1fd209cc379031a 0x17ac3c642318322 0x90c287426d81ea))) (q (q (w 0x12b41da83c504f3 0x1b4216cc3530922 0x9e40f642e386ae 0x49c354427985b2) (w 0x1f1c36a435383be 0x6260c480cf01c6 0x9e428b83df0a1d 0x4de09b817484f3)) (q (w 0x18521adc18d0b4a 0x2102011c0250046 0x42c0224025803a 0x1da42db4381847a) (w 0x50430b810b04da 0x18a2136c15701ea 0xe2605f80c3041e 0x4121e7c777008a)))) (q (q (q (w 0x2c1c0c23d0702 0x5dc13682e687ab 0x18fa136c14102e6 0xf540bb826d0626) (w 0xc4c0bb43d58282 0xa2440043d78282 0x83c0bb826d07aa 0xa260a083d70c52)) (q (w 0x23c03680710fed 0x34c0ec81d703d2 0xf561ea814104f2 0xf5e0af87630875) (w 0x10e411881830a35 0x7b428b84dd0f1e 0x17c1ea827905b2 0x60e0a0828907ae))) (q (q (w 0x60c019806d079d 0x34c3ab41838512 0x4de09b81708463 0x5c61e483c10cb5) (w 0xa260708191026d 0x1cb21eac0d3066d 0x1a721eac3d503aa 0xf241e080e30932)) (q (w 0x1f64085878b037a 0x1cb21ebc3d509ce 0x12621ebc3d703a6 0x521edc3c90782) (w 0x1de40b9823d011e 0x1cb40e984e707b6 0x6f43ec83d70c2e 0xcc27f8760847b))))))) (q (q (q (q (q (q (w 0xe221ebc7d90eee 0xf5c30a808d01ce 0x8f43bb803305ce 0xcc1e7423d8fb2) (w 0x18a41c080c285cf 0x1cb21c0c7d90d4e 0xb9c0d882fd06ce 0xe0607183810fb2)) (q (w 0xd2c35f83030f19 0x6c434e80e30702 0x1de40b982e70216 0x170430b43818fb2) (w 0xe943ec87790702 0xc043054381847a 0xf040fc84e08713 0x8f41d281d30792))) (q (q (w 0x1b417381bd02f2 0xf3e39683810fb2 0xf5e3d785cf0345 0x1ddc23981d90021) (w 0x1f40c583d68023 0x4438285e70b9e 0x3d4396808f011a 0xe041e7861504da)) (q (w 0x1f641e0823d074a 0x1f7429740118b02 0x8f61ab834880fb 0x6b21c0c3ad042d) (w 0xf7c12b43ad87c2 0xf3e3a082d884af 0x16f21ebc6a105b1 0x1cf416c43db8006)))) (q (q (q (w 0xf860f7859087bb 0x47a0d6c3e30359 0x7bc2bb411f83de 0xf8e11686f083df) (w 0x7ea0d5c1eb0355 0x198a0fbc1f7045a 0x11c1f141fb811a 0xf963e4854687c7)) (q (w 0xe7a1f4c1f9073d 0xe9400a43f38e1e 0x6d4327839e87f3 0x97430943fb8f3a) (w 0x206414e817f01f6 0x6c4082810d04ce 0x16c3ec83c70782 0x23c16b80110dbe))) (q (q (w 0x1cb41e083fb0e5a 0xb5c00886df0792 0x6f40e983f281f7 0xb5c36f80fb036e) (w 0x1cb400883c90782 0x2341fc85c081f7 0xf041d2874485af 0x1dc1f5811e87e7)) (q (w 0xe7c04f80a700f2 0x7640d881d30cf6 0x1cb43ec83c1037a 0x3ec1e481ed0022) (w 0xa641f9813280ef 0x4436f872d069e 0x3ec05383c903da 0x1f64133807d1032))))) (q (q (q (q (w 0x2a41cf40798e5a 0x1dc19b810d00f2 0x2740dd407781f6 0xc44013407980ee) (w 0x1c01480e500f2 0xa043ec85b90bce 0x6d40ec808d07aa 0x23c16b805d0e5a)) (q (w 0x160407d80770376 0x13dc1d284fe804f 0x7640ea87688053 0xeec120826680bb) (w 0xc7c18e805d044e 0x1741dd407786ae 0x440be86de80f3 0x189c1e482d081cb))) (q (q (w 0x17a42da40e581ca 0xe7c0e980a9066e 0xde4008872d0b02 0x74c1f440e581ca) (w 0x16041e483c1037a 0xb3c38e40fb82f2 0x1e5415380fb0f8a 0xd5c10880770ba6)) (q (w 0x3942c088190b9e 0x48c2dc872d069a 0x9e3ec8011004e 0x612072c5d50315) (w 0xec1db40fb8156 0x47e18183010aa2 0x4600881410b01 0x4ce0e985b30e25)))) (q (q (q (w 0x62e23283d908c1 0x6c626983d909ad 0xb3e1e983df0a8d 0x4dc12d80f30259) (w 0x1352168c0e5031a 0x1ea4168831f0f2a 0x39216bc0e5031a 0xf7c16b41898312)) (q (w 0x4e609c80e485af 0xb5c094825b0311 0x4a6072818d0272 0x8dc15a86c9077d) (w 0x614072818d0166 0x5b436681dd063a 0x3940c6812906c2 0x4da059c2cf0502))) (q (q (w 0xf14072818d0e0e 0x215408d826708b2 0xd4c0ef820503da 0x2cc06680d3078a) (w 0xf7c2a380e5031a 0x99c0fd40b387a6 0x74c168810f06d2 0x2ac05d852104b6)) (q (w 0xf7c072818d026e 0x99c356885a8253 0x1c40b980d3021e 0x3cc09680e5031a) (w 0x5d405584fb0406 0x5b6072818d00e2 0x8840ef81891079 0x1c40b9816d0d52)))))) (q (q (q (q (q (w 0x1484072818d06f2 0x2cc09483df0176 0x7b401b841e8167 0x4a6072827906a6) (w 0x2ac20f8037092d 0x2ce05983df04f2 0x5b613c803703d9 0x5b40c2c0ab0845)) (q (w 0x62409c416d878a 0x20c11c80de83f7 0x15042ac85350af2 0x134c04883c104f2) (w 0x3140f640918166 0x24409b825b01b6 0xf14072818d02da 0x1182048c0bb0166))) (q (q (w 0x24604880b3014a 0x1b54102885504cd 0x34c06681df06a6 0x7ec072835b031a) (w 0xe4a059c0e506b6 0x77c0fd40c5861a 0x63412d82210d52 0x4a408b40df81ca)) (q (w 0x3ec09c80b301b6 0x85c12184cd03d6 0x37c08d80910312 0xde439382ec8167) (w 0x37c0c6813701e6 0x11a207dc0b301ca 0x39c07d847d0486 0x115440587010122)))) (q (q (q (w 0x4dc07983790e4e 0x74c06f80e5031a 0x18b441c40b38166 0xfdc2a340df812e) (w 0x24432b82430a82 0x9bc3b640918166 0xb1421e40b3812e 0x25c0d3829b1072)) (q (w 0x13f421440e58502 0xeda079c415082e 0x1b3c29d40fb8d7a 0x45e28e856506be) (w 0x1f143298111080d 0x17e410241298b9e 0x4443294139877a 0x3cc20f416d8f8a))) (q (q (w 0x62642484ca81e7 0x176c22881cb09b1 0x72e1ae8648831b 0x7ee29883a50a91) (w 0x6f40e98171073d 0x9c0a086df0e5a 0x5c640c85810fb2 0x80e3ec872d0ca6)) (q (w 0x80c1d9862502e1 0x4f439681d9080e 0x7ec2c087d9004e 0x5f409c839e827b) (w 0x1f7c128816702f2 0xd14148862700ae 0x4f43e283bb1032 0x4bc1e383c90782))))) (q (q (q (q (w 0x9c0a086df0e5a 0x15e03e85810fb2 0x15a09cc32b0679 0x206202bc7d90076) (w 0x15a09ec6270fb6 0x189c03e87df06aa 0xcec128883480af 0x2440914171867e)) (q (w 0x94426e40ad815a 0x944269417d89d2 0x8860f980968407 0x1dda121c17905c1) (w 0x1892019c033020a 0x6fc26e426f86ae 0xb1c2cf41bf88ae 0x9e63b680970ea6))) (q (q (w 0xa6e23280a3084d 0xfa077c37d01dd 0xfac13787b102ae 0xaa4148426f8f8a) (w 0x1f3c3d5426184c2 0x1efc1a442a98202 0x8b43d542b58776 0x12a41b983a1008e)) (q (w 0x36c08c81ec859f 0x3fc01780bf0bc6 0x6c01a84db008e 0x46604f8341059e) (w 0x138a0ddc13f0375 0x8b427082490ea2 0x38c1b384ee8493 0x13741cb84170492)))) (q (q (q (w 0x139400e81bb08e2 0x17ec276401d8b1a 0x11c427782ed0322 0x8b4270801b0492) (w 0x137402384eb09ca 0x1adc0ba8397082e 0x1c4136858d003a 0x6c08c84e08037)) (q (w 0x6e038826d09d6 0x85200ec16d04dd 0xa6410a4047854a 0x4600887d88233) (w 0x13342a087cb0a8d 0x85619087328377 0x92606880d508dd 0x3ee1dd80fb03cd))) (q (q (w 0x179c026804904d9 0x1122024c1410c52 0x103a026c43d0736 0xa7c17d41e78ea2) (w 0xa6611c833884df 0x13b42b182d3088d 0x1ff428d429f86de 0x158c40980a10fe6)) (q (w 0xb3e0b185cb06de 0x1fcc16387510a35 0xa7c05580a5084e 0x172c1b788130786) (w 0x1b0a14fc2cf02c6 0xd5c11e834b04c6 0xb461e183b0859f 0x2ac14b83c30441)))))))))) (q (q (q (q (w 0xd4431c86ea85a7 0xc8c18c876d0af2 0x194c3e280fb0656 0xf0c01d82d106ae) (w 0x48c14f8297034a 0x64169816306ea 0x28c11040fb86e6 0x3ee07d82970786)) (q (w 0x151a110c2cf0f89 0x143c01d82210f9a 0x14fc2a083cb03da 0xdcc00c81a50a5e) (w 0xdd4091829f01f6 0x1c340f6422182c6 0x14fc11082f10f32 0x3ee07d83c70796))) (q (q (w 0xae2110c84909c1 0x127422682390592 0x10ec0f442b98736 0x1b434582e7011e) (w 0x15fc0a083b50c2a 0x185c07f83288593 0xb3e16c8239011e 0xb3c234808d0615)) (q (w 0x128424e82c901ce 0xeac10882f10afe 0x122164c5c5076a 0x15fc25081410ece) (w 0xb262e282c9076a 0x124c12f82b905b1 0x125a12fc2c9076a 0x104424e83b507ae)))) (q (w 0x39c2028035072e 0x1fc03882f502ea 0x17141da857f04be 0x1f9c1ee841082eb) (w 0x5d60ba83b50146 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2028404384168011861222355525255174),(3,1026919682631073927),(6,1026919682631073931),(8,1499259),(10,80273610948714),(11,88858335381161155636838440),(12,16241320050),(13,7932964745640181710912),(14,1139547611231650008),(16,68915671629080378624761991),(17,1094484123408851079),(18,1094477526070321287),(19,1458299),(20,1597563),(21,4056972195766900522854823616430215),(25,1094478076094898348),(29,16309264599),(31,76473745663674068514472104),(34,103366643605651),(35,66526963695641),(36,1094498968627798199),(37,968374537212289166),(38,138548666654744),(43,1761403),(46,1139535512979595432),(49,118761685459079),(57,1094492919501873287),(58,136355683680375),(59,5132066197314277487908149192573115),(60,9335151504415446753448),(62,1007712),(63,14429921343),(68,842259452384034928),(69,6862873412937896820794),(72,1581239),(75,70375254458448),(86,14362820694),(87,62128917250065),(88,968376734759108743),(89,9297861653864911741016),(91,101712409403439),(92,2028404386284037923462673126735878),(93,2064513),(94,74960559017599351705911430),(95,873792345753075846),(96,873796743799586950),(97,124804368777350),(98,136903694680231),(99,873791246241448070),(100,873793445264703622),(101,873797843311214726),(108,1026919682631073959),(111,5111697104400939150935174668746814),(114,9297843630668228780112),(116,9187523508080217874633),(117,53332488683600),(119,13282191719156867989543),(121,9298023806542314602512),(125,119304998051895),(130,11544125578),(139,16912449550),(140,66526963753040),(143,139103590604914),(145,14362787926),(146,133049497862206),(148,626472924476817994562544238760),(149,43985767317518),(152,43985767284750),(153,9334921798841533825192),(155,1121499123901980838),(156,8744265651027836411951),(157,1121529911972389045),(158,1116960331915517999),(161,576527828351696951),(163,37783101309056311812956207),(164,1089973376620331187),(165,1089971177462849682),(166,1089973376486105234),(167,7969961798434873278543),(172,11879669898),(173,12416393279),(178,1121502422705283248),(181,133049497608254),(182,1139547611231649965),(183,1135012667535532079),(184,9297735536031304523824),(186,864759854106632255),(190,105559626489920),(193,133603213631566),(194,12952928272),(196,6862751807502291689530),(197,136349911883804),(198,1135009371148263485),(199,34760196392146287500435482),(203,68725986951197),(206,136905573605529),(211,70375254491216),(212,549472143847866410),(213,453131393819600686969470279706),(214,508960088569380911),(215,12214730815),(216,136351925149754),(217,118210855911559),(221,1135009367121731631),(223,864776895597092923),(226,2914864813214439653393),(227,123617277192009961460531234),(228,13087727702),(229,1139544311152943261),(232,121510397894811),(242,76473561164692741804105885),(243,47153420203777850956439580),(244,76169411027718040785748122),(245,516155),(246,507950),(247,9297861645064590524463),(248,12953493681),(249,1179729),(251,35738289143856),(253,1876091),(254,563003285641371677),(255,12214550591),(256,16376553667),(257,837722862441324602),(261,1982691),(262,14497276099),(265,1089988766158553150),(266,8597160126132700463242),(267,1523758),(268,576529479699750974),(269,14832705692),(270,6715299452101279096879),(271,1135009370343219258),(272,7084112736386806308928),(277,626472924476817982466171535513),(278,1572993),(280,9335142475223409205418),(282,106115355115567),(283,9187577548526832779416),(286,1139547611231699154),(287,70376663900219),(289,118209782366265),(292,125906565103739),(293,133049564938337),(294,4612167953620597694493),(295,707149813959966854),(298,4612194984014454841361),(299,62128917282833),(300,1712272),(301,1139516821147680944),(304,1094492921246458006),(306,1089987120515678387),(307,1139547611231781052),(308,133055269986450),(310,1094477526070411414),(311,316949526759176622491291885615),(312,6862837347854309441550),(313,580990743364321294),(314,100065222320144),(316,702640715297726552),(322,6715191354165417132049),(323,626472924439766858985140256938),(324,1121499123834757255),(326,9187523502031762817175),(327,7114055735),(332,3948040130970780131357),(333,136347495137296),(335,16643973175),(336,1139544311555596466),(337,1022375945392742442),(339,9187505488733838868674),(340,21270183535848821174927369975129047087),(342,8966085996559346057350),(344,9187505488733100589209),(345,136902688039065),(346,76473561196232233518071964),(347,6510297169),(349,12214599743),(350,508960090045931545),(352,62128917250127),(353,864790096045735999),(358,16644055130),(362,16913244316),(364,639039),(365,576514084456497177),(366,508942495712141337),(367,517962341498273838),(369,1139547611231387825),(370,864776897878794299),(371,8965964399369407094918),(372,1139513521673158810),(373,1116998272919207993),(374,9335079424828693086347),(375,12886392878),(377,133056477839526),(378,968376736571383955),(379,80273610948720),(380,1139547611231387820),(387,9150548930944343949374),(389,8965991420965225054342),(394,118211594215574),(395,117654254485590),(397,117659958960234),(400,15638143161),(402,139104932561077),(408,544971293200973879),(410,16913375404),(411,103366643826860),(412,436899196600541213),(414,4169450602749730758703),(417,102262836715598),(419,851247403742085146),(422,1139544310817661106),(423,139100771729565),(424,864776896872423488),(426,119304595710031),(433,9335169527061367193780),(434,133053390217312),(443,15053083661530871545910),(445,1116998273120706623),(448,1139514621990076462),(449,102262836715632),(452,130304208887976),(454,5608458770086332391440),(455,16241320023),(459,968374534997680271),(462,16912957563),(463,12885909568),(470,62126769537071),(471,1089941486755831870),(474,12885418031),(476,1139544861982597307),(486,139104597016748),(487,3948040130969706143770),(488,117657945636953),(493,1094492919501873291),(496,508942495175229478),(497,1116998272918962240),(498,16912441440),(499,133605160050835),(502,3350823),(503,102814740168732),(504,119305401016411),(506,14942313105852063088706),(512,68725987041368),(524,79170072092719),(533,648587073402265696),(534,116010826260627),(541,103916131229862),(564,80273610948654),(566,819735405792378934),(573,98967590600816),(575,102816283836554),(577,14161502355),(578,1135006073687965820),(579,1135044011536949417),(581,1121523862846480534),(582,1139516821147566234),(638,563003284097818672),(644,1134987379708313724),(661,136355683942519),(693,79172421287985),(694,105562780344367),(695,508960089509019718),(697,9664471121),(700,85769423954013),(702,576514084523606095),(703,12886425663),(704,1523835),(705,134156727574675),(706,136353804632183),(707,8744238626131537256495),(709,8965991420966902775942),(710,118209782169742),(711,9298276039463032791218),(713,972895729294393494),(714,837771247731761298),(715,139104596893867),(717,1121523864993988761),(718,1139547611231568050),(720,576496490458341424),(723,16980418780),(724,1135043459901522039),(725,1135024766056366199),(726,1117010367546597430),(727,1116994970424639603),(728,1121496924475826326),(729,16980418748),(733,1139516821147631770),(736,102814740168794),(737,58639839069354975732777094),(738,12886392895),(739,1117025761380720704),(740,1116998272918937664),(741,136351656632416),(742,1089988770453708864),(743,1139547611231699122),(745,1139547611231748312),(746,2031745),(748,136351656714294),(751,76171477315281164759933111),(752,1121522214183026840),(753,968376736504135827),(754,16912711773),(757,102816753819802),(758,9150422765828649181232),(760,43525498902666960890576910),(761,4501298320399321505818),(762,1022384192871030826),(763,1139544860908855483),(766,79169199677487),(767,1117010364996706320),(768,105563317329944),(769,8707854100274663620672),(771,7084252354570109820987),(772,118211594215559),(774,1116998273120706712),(775,7084387452663326171179),(776,1099011914909532372),(778,1094477526070509718),(779,1094477526070542490),(780,869297544030929050),(782,355820107844632593),(784,576496490391142429),(785,118761685434503),(787,1007728),(788,1094498968359362743),(791,76473745596115677668245698),(795,1099011914909311159),(798,53332488683585),(800,9335174003719671251113),(801,9187577551823958278313),(802,76169189644251362562154550),(805,4612235510914348630090),(806,9150404799260976144438),(809,1139547611231781084),(810,102814740168816),(818,136349643120727),(820,4722897966455654572094),(823,4501442453732627988506),(825,124806851911818),(828,8375384821547146109007),(830,98967590600750),(831,133603012305043),(832,1139540462862344379),(835,136353804386393),(836,100062068351030),(837,100615448510510),(838,1139544860908806301),(840,436884901942657053),(842,9335079443521531822237),(844,101167351947411),(845,846779546229678251),(846,1094477526137757862),(847,62128917282895),(849,14497276039),(853,8929061901822569136274),(855,136903627710614),(856,118761685704839),(857,1139547609687875765),(858,8929070911221921120426),(859,842273746773524627),(865,851282596369686674),(866,133055471313042),(867,136905573720233),(869,517963990832963606),(872,139104597016753),(875,963853889651286094),(876,6752183951195412414550),(879,12214820918),(886,133055739748507),(887,100615448510550),(889,119311374639250),(890,576514084523597841),(891,842273196279382070),(892,1094478076094660755),(894,68723839295536),(896,103366643761299),(898,1022417731935420554),(900,1103514961828012178),(901,824243403734728790),(904,6899906535768877908119),(908,118207634554970),(909,102261024219179),(910,1139544860371943580),(912,626472924476817976968210743453),(917,62126769504303),(918,2064507),(919,16912441456),(921,873799495061749898),(922,950361788171845811),(923,9335174031210079281335),(925,102266795933759),(927,4612194984015260295197),(929,74960522106096258035064984),(931,864790096045736000),(933,968374534997622918),(934,864793943195304000),(935,837755298839748666),(936,576514084792033297),(940,121510397894802),(943,414381198463688733),(948,124806650757288),(949,8412557571359201657000),(950,70375254491224),(951,4612194984015663161404),(952,563012082338488349),(953,4612194984015327404061),(954,68915671624569631903293594),(956,1094477526137757831),(957,9335169527058145902769),(958,105563652882448),(959,8412557571909225906326),(960,1121521114201645228),(966,1026919682631098536),(968,549472143847800858),(969,481917598943272974),(970,1139547611231748280),(971,702640713217318928),(973,102266795712559),(974,1139516821147631786),(975,4243188036150669795353),(977,12483256435),(978,837769589873303595),(980,98967590600800),(981,70376932425790),(984,16711983320),(985,1099011913835569335),(993,70376663965755),(994,1139547611231649980),(997,563012080190840879),(1003,75264192524147749270519960),(1004,1982587),(1007,1007694),(1010,864770297587687439),(1011,12885688383),(1012,864771402066083903),(1014,136355683164238),(1022,508960090314367005),(1023,576496490458251311),(1030,12483256398),(1032,1116994970222714923),(1034,136351925100664),(1035,139104597057717),(1037,102262097961003),(1039,101167352037529),(1040,12148154512),(1044,136353804116046),(1045,136351656632432),(1046,9150422813660022513722),(1049,1135009369000632363),(1051,1134992875521319005),(1052,9298122867041077305433),(1053,136353804116080),(1058,4612194984015662809105),(1059,4612194984015662800913),(1062,136347428741232),(1063,9335047913376606331069),(1066,130304007536784),(1067,12215066687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575318,get4 s2575318 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575318 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x5d60ba82c50fcd 0x9d212fc79b042d 0x2ac15d85e50ea2 0xb641d583c5014a) (w 0x1eac0bac1750122 0xed404884bc84eb 0x49215cc4a103ea 0x150c15c80190496)) (q (w 0x2443a6801a8033 0x92e04184528037 0x103215cc3df0885 0xd142fb425784ae) (w 0xf7c25941d183a2 0xae421f42c98976 0x104c14284ac859f 0x7fc3cf8256850b))) (q (q (w 0xe3c00c87ab035e 0x6bc15d8212835f 0x6be3ec8123050a 0x1504287856b0389) (w 0x14d20e2c1ed083e 0x71415c83df0f3e 0x2ac0d783c50592 0xafc07f80190246)) (q (w 0x42410283630336 0x43434080d303a6 0x1d0a0d7c0910462 0x2442cb810906ae) (w 0x21543a1410983a6 0x74c04886810f8a 0x1f40a14213819a 0xa3a118c76d0966)))) (q (q (q (w 0x7fc0f38285079e 0x175411882d90576 0x99c15f80930d0e 0x96c093810f0426) (w 0x186404080910246 0x74c0d780a90212 0xc44189802a821f 0x27404d821b0186)) (q (w 0x1c0406680ab011e 0x1f1411e86190126 0x6d40e8810f0342 0x6bc05481090c32) (w 0x74c04880d3019a 0xac0e982f88057 0x9fc0208052813b 0x14e0ca81608083))) (q (q (w 0x3dc07c82770729 0x43e099871d0c82 0x2940db804100a6 0x294087404183a6) (w 0x2ac42a405383a6 0x14c067815104b6 0x1f5a020c3b90082 0x3dc07c827d0436)) (q (w 0x1041b081330c82 0xcda020c02b014a 0x412029c1d30056 0x1ad402987090016) (w 0x27402085f70d66 0xae01581d30122 0x106221805b0975 0x1bd2029c0910959))))) (q (q (q (q (w 0x48c32684b30bb2 0x104c02980910056 0x1db2029c0ab0122 0x1f431380af0f2e) (w 0xaec0a1405b8baa 0x48c052805b04f2 0x1a1c05580530122 0xae054802b0baa)) (q (w 0x85c40d83df0e35 0x14fc1ef855880a7 0xad418285d280b7 0x8041208093054e) (w 0x1ad41ab82670f8a 0xac24683250b66 0x24405d85d503a6 0x14c07f8093845a))) (q (q (w 0x27608d827280a7 0x1c24067c00b02b1 0x24436883250d6a 0x52207bc2e3045a) (w 0x175417180f703e2 0x3de05d822d0122 0x165402785f50479 0x99c19583890126)) (q (w 0x24402d81510782 0x24e11685d50332 0x1142cb83870521 0x99401582870266) (w 0x66404981490296 0x54402980910baa 0x2ec07b822d040a 0x8f43218768808b)))) (q (q (q (w 0x1b0c0a4804f06ae 0x175405d81d303be 0x1140a9822d0122 0x13e0e98336808b) (w 0x272049c3c1064d 0x6642ea409d80a6 0x17c207bc22d040a 0x2ac02983c507be)) (q (w 0x14c13940f9845a 0x99c1958092820b 0x4d405c80190476 0x8ec0e180008127) (w 0x59c02c812b0352 0xb241e283c30782 0x1204167822d0122 0x106404985010a96))) (q (q (w 0x5e402980dd03e6 0x66c04882c900b6 0x41c280854b040a 0x175419280f708f6) (w 0x8b40558423023a 0x1184269810504e2 0x8b41e280ab01f2 0xa42000c22d014a)) (q (w 0xef41c386ed0136 0xcdc08685970212 0x4015879d0b76 0x8b410285d50336) (w 0x1a6c3ce4001808a 0x134c1ef84cc80b3 0x604e800080b7 0x2ea049c2e30031)))))) (q (q (q (q (q (w 0xc143ca40018002 0x6a409a80190b9e 0x11ec1ef87a88137 0x2740cc809a813b) (w 0x2441e082c900b6 0x74c0de804500a6 0x405d81dd03be 0x20c1664045845a)) (q (w 0x1140d8818b0f22 0x6f405d81d303c2 0x14c11683c10002 0x1160ee83248003) (w 0x143a029c0ab0459 0x41ef841f006e 0xdc28b405b80a6 0x14c02d809b8846))) (q (q (w 0xd7440b40018002 0x16e2ce801880a7 0x61e2800103d9 0x43d5409d860e) (w 0x2ee00082748173 0x145206ec0010431 0x50a07bc51d0732 0x33c0a540f98002)) (q (w 0x43e140cf8d6a 0x41e1a0814c820b 0x62084c3590031 0xd04105410d8b16) (w 0x46e1a0814a821f 0x1db204bc001012d 0xd5c00c411d8002 0x4ae1a08268824f)))) (q (q (q (w 0x69a099c2630031 0x50400c41358002 0x50e0a280188283 0x16820a2c00103f1) (w 0xd042e641498002 0x5361a085c68297 0x15f20a8c6290031 0x194c00c41538002)) (q (w 0x58630a801882b3 0x19a209dc13b0031 0x19fc00c418b8002 0x6663088018832b) (w 0x620cdc3410d55 0x431041a18e6e 0x6a6000833e834f 0x620d7c6f90031))) (q (q (w 0x173c00c41b18b1e 0x70e2ef8018836b 0x620e8c7790031 0x1a7400c41dd8c6e) (w 0x786133801883bf 0x1dea0f3c2a10031 0xd0424341f18682 0x7fe3d9801883f3)) (q (w 0x62100c7950031 0x411f420b8b06 0x85e3e280188427 0x14aa10cc7210031) (w 0x43ff421b8682 0x8c61a087ec845b 0x6211dc34106c9 0x40d5423f869a))))) (q (q (q (q (w 0x95e1ed80188357 0x1d4203ac34100e9 0xec00c42638002 0x1ce03980188077) (w 0x62132c2ad0031 0xc2c00c426787ce 0x9c61a082f284d3 0x62139c6170031)) (q (w 0x174c00c423d847a 0x8ae115801884eb 0xb6a045c0010115 0x41d742778002) (w 0x407242798682 0x60e0c1801881cb 0x37a13ec3410fb1 0x1dc00c40df8002))) (q (q (w 0x9b6136801880ef 0x1b1213fc2e70031 0x405942858682 0x7be00081ee8167) (w 0x62012c0250031 0x5b400c40238046 0xfe01f801882db 0x620e5c1cb0031)) (q (w 0xcc00c41298252 0x41a0816a8067 0x5c6000817082d7 0x62137c00104dd) (w 0x98400c401d803a 0xa1e00082a884c3 0x492024c0490031 0x62000c0010682)))) (q (q (q (w 0xd04067401980a6 0x33e17284d280a7 0x151a092c1bb09c5 0x13020ddc52f02ea) (w 0x2e2147c4b102ea 0x57402a42a186e6 0x14403d827b012a 0x50c0d781330522)) (q (w 0x1d2c236405180d2 0x1d603a80b880ab 0x12940f681750929 0x1374126845280f7) (w 0xccc0f2409589ce 0x50e15084ba8267 0x25a0aec691089d 0x92c27041af852e))) (q (q (w 0x92e0fa828e83cb 0x107a13dc6d70a1d 0xb04248428f871a 0xa7411482de854f) (w 0x38c07e84a304e2 0x180417784930322 0x3f601581ed02b6 0x2340bb80e70fd1)) (q (w 0x1dac17685eb0d16 0x126c0f680fd0cfa 0xa9a07ec02b05de 0x4dc2518497053a) (w 0x1a2c30082ed01c6 0x127c07e877f00be 0xbbc0f6849b0926 0x13ba07ec07b0056))))))) (q (q (q (q (q (q (w 0x14c20adc18d0c0e 0xb0a0bac48502ea 0xa7606a80d701a2 0x56414b82bf0c79) (w 0x1d1c18082ff04ea 0x9f429e80d501a2 0x15241cc855701ae 0xa740de833082b3)) (q (w 0x7743a38553096e 0x9f406b81590492 0x34406a82fd0606 0x15241cc85570b66) (w 0xbf408f819882b3 0x178208fc2250606 0x144a0ccc7b1055e 0xdac2a987b106aa))) (q (q (w 0x1524109854d0a7a 0x14c208fc4cf023e 0x7042a6853d0ede 0x3443a3811f090a) (w 0x152426780d501ae 0x7060c9859a823f 0xbfc18180b70721 0x35406b80d10e8e)) (q (w 0x154c28983550a9a 0xc0c17e81dd06d6 0x47e2a6811f0a7a 0xdbc29181990aa5) (w 0x7b408f84b706ea 0x56414e80b9053a 0x16cc42785a6823f 0x56608f82250446)))) (q (q (q (w 0x5d20ccc1fb0171 0x35c06a80d102b2 0xb1414b80ea82eb 0x144c29887b104a2) (w 0x24425b836f0aa6 0x3440ac8485023e 0x662068c0d701aa 0x14f42a680d102ea)) (q (w 0x356163813481a3 0x35e0ad818d0985 0x13ba075c39d0171 0x47e22984e3032e) (w 0x320acc0d1044d 0x344003400d81a2 0x56e068862e800f 0x1a520bac0d10561))) (q (q (w 0x3443ba418d81a2 0x8606880208333 0x8620fdc0d10efd 0x3443c6421381a2) (w 0x88e06882ec8433 0x362112c0d10455 0x34403b40d981a2 0xfe068803e80ef)) (q (w 0x4da068c0d10251 0x8606981870042 0x824103856f09f1 0x2e2094c50109e2) (w 0xc4c0b042078752 0xd1c04a86028413 0x25608081e50752 0x8e404a82bf0ebd))))) (q (q (q (q (w 0x1a04ac58708a6 0x1a428440078512 0x9f403a41e580de 0x80618f8200844f) (w 0x2140058005049d 0xb1c15b408580ce 0x1ea04bc11d012e 0x7d4218422b8496)) (q (w 0x12fa124c857085e 0x1d3c34f41f583ea 0x134c39d80a5099a 0x92e04882d903d6) (w 0x1fc12d805300b1 0x92c0e98091008a 0x7c2022c0910456 0x1fc055825b1042))) (q (q (w 0x92c115804503a6 0x7cc04540458122 0x7ac01581230156 0x14e05480450122) (w 0x2a40f980e50375 0x11409180530156 0x7d425140458122 0x1fc049820480a7)) (q (w 0x8ac022802b03a6 0x11c02940458122 0x2ac0f982bb008a 0x24412f80910492) (w 0xdea023c57f008b 0x64c40f4053808a 0x22e111807a80b3 0x1ccc1da81df01c6)))) (q (q (q (w 0x114023820f085a 0x1cca049c42d0256 0x3f4066813f0116 0x1141da848f008e) (w 0x5cc045868a81cb 0xed407e80cd01ca 0x362072c047008a 0x23c0af87110206)) (q (w 0x5cc071846904fe 0x5040ef819503a2 0xed404980e503fe 0x22a049c047008a) (w 0x7240fd8733019a 0x24c140807105ea 0x22e0238045076a 0x1f9a003c021000d))) (q (q (w 0xed424a844d031e 0x11402380870102 0x19cc07381608043 0x1fc01080490186) (w 0x11c046808f0116 0x11403f83b50926 0xa8c24a40218116 0x22c03f82d90092)) (q (w 0x11c02283b5093a 0x27c345810301fa 0x8403f8047076a 0x24e022808b01fe) (w 0x7c2cb838504e1 0x1adc02980bf00f6 0x123c045807f01fa 0x24c017868b04da)))))) (q (q (q (q (q (w 0x840238045076a 0x3f4174807a80a7 0x9cc022807f076a 0x11c045802100a6) (w 0xed41c081b680a7 0x3d40108047008a 0x1ec045805302d2 0x1142e28045076a)) (q (w 0x372022c0b90043 0x94c14740478042 0x14e01080df0166 0x2e203dc02102cd) (w 0x15e408e407f9056 0xa5c093868d0117 0xfc42b2807f0127 0x1bc31180730c4e))) (q (q (w 0x1504010803b0a6a 0x118405184228187 0x36616281fd04c6 0x13a406c80930ac9) (w 0x145c29a803b052e 0x15e413181848127 0x145c04980d9814a 0x24c010807e8127)) (q (w 0x149a03fc5410c4e 0x24e1ba80fb04ce 0x4d206ec02104f1 0x29c2a0857903e6) (w 0x81c29a40df8142 0xf4404540e58042 0xdcc049408b8a82 0x21425d409381ca)))) (q (q (q (w 0x79c0d140e58126 0x33c0d540fd836a 0x694048806709d2 0x39423080830752) (w 0x24c25d40838a6a 0xdcc02840838106 0x134c31380b9011a 0x170a028c0210106)) (q (w 0x2c0098005037a 0x51404184d3011a 0x12ec17a801b02f2 0x20c269800500a2) (w 0xd3c2bc40518042 0x4fc200811d0aca 0x150404184d30a6a 0x24e06f805107a2))) (q (q (w 0x22c1a784010ac9 0x24c02086cb021a 0x1504028852707a2 0x14d40058013000a) (w 0x14604184d301be 0x5aa041c02101f1 0x20c25d408b8042 0x2e601081148127)) (q (w 0x7da067c0210225 0x840a240df8042 0x3e6010818a81cb 0x7b2086c12907e9) (w 0x8400b41138042 0x4560108286802f 0x712000c0210001 0x8403a41298042))))) (q (q (q (q (w 0x4ae010814280eb 0x2720a1c0210541 0x84113409d8042 0x8601080ea828b) (w 0x11206cc0d90a2d 0x3642a040eb8c4e 0x1ee097807a81b3 0x189c00e864b0ac9)) (q (w 0x156411c803b0a82 0x14d4148825d0a2e 0x20ac0a08592825f 0x4be313812f008a) (w 0x1184044826d00fd 0x4bc14b8541012e 0x20ac07540898186 0x108c05181ee812f))) (q (q (w 0x184221817b04c6 0x742b28541058a 0x12ec089807f012e 0x22429a80d909d2) (w 0x224038803b0a2e 0x22604880bc80ff 0xa3204bc36d0089 0x2b205ec48b030e)) (q (w 0x191425440c381ba 0x37409140d98976 0x4be3d1804481d7 0x3920a9c29702a5) (w 0x1cc13240e5837a 0x12142d480f50bc6 0x9c0198157008a 0x17c10440338282)))) (q (q (q (w 0x70c04880330c1a 0x9fc0b9403389b2 0xa4a039c14103a2 0x8c0ee8049070e) (w 0x23c04685090e0a 0x694019816104da 0x75c04781e88047 0x19c036827f0a12)) (q (w 0x121401181410122 0x69401981870322 0x44c0b7822c8047 0x13bc0118073037a) (w 0x4341ff40238122 0x43630784e68067 0x4ba0abc39b0285 0xa1414a412f86e6))) (q (q (w 0xabc00e415f8526 0x446088833482cf 0x5a62c0802b0e59 0x5a2013c07b004d) (w 0x35422f407b80ae 0x15641288533014a 0x3b406740d58a2a 0x86c02240cf81e2)) (q (w 0x5fc013804481db 0x3c603d839e804f 0x12ea0b4c8450825 0x5ae256844f0ee2) (w 0x37e1dd81bd01bd 0x1120b7c0830245 0x80c263417f901a 0x61e0f1803e830b)))))))) (q (q (q (q (q (q (q (w 0x3a20b3c03b02cd 0x35429f40e98556 0x62e02384c081ab 0x63e29a824d08c1) (w 0x134c20a882d015d 0x65613e8142815f 0x2ac02283a7015d 0x2be14f80d50152)) (q (w 0x68e0da87350479 0x7cc18281af04e9 0x24400c81a30156 0x115a00cc195015e) (w 0x119c207811304aa 0x14743fe853a815f 0x29405781f3032e 0x2be06a80190156))) (q (q (w 0x108c41b82630a2d 0x6405580a5015e 0x6411a81128033 0x2cc029827a8033) (w 0x6404884b880a7 0x12b414c84b0815f 0x12cc052844f015e 0x660488019094e)) (q (w 0x2be00c81050985 0x11e277804709c1 0x134c08981210bd9 0x112059c0190986) (w 0x4e40f041058b02 0x131c09cc3ad037a 0x64261812f0166 0x2ce266811309a6)))) (q (q (q (w 0x1364196833d098d 0x130c26884cd0166 0x2ce08984d30032 0x16040cac29f0089) (w 0x48c01d801c832f 0x1140b1837501f6 0x65c09785810166 0x47a010c02101f7)) (q (w 0x13740be82550efa 0x3ec27784e709d2 0x47e089801909c6 0x9ac1f0803301dd) (w 0xb0434f832f0466 0x20cc28e8171067a 0x48407d855f0aaa 0x1bf40108113023e))) (q (q (w 0x44c08f80b30242 0x145c051818e8043 0x15942ac81150bfa 0x3ec1ce80b30042) (w 0x44c0928113023e 0x362010c0fb0032 0x432019c0210032 0x1d6400e40b38032)) (q (w 0x35c1d640d98de6 0x1b1c099818681af 0x49c10982250566 0xc7407440ef8326) (w 0x3ee11084ee81d3 0x130401980a302d5 0x28c0ae40338042 0x129c3d2861d0826))))) (q (q (q (q (w 0x12a40898121095a 0x43601084bb0032 0x1cac160837f0351 0x16bc1d18343030a) (w 0x44c0578121008a 0x66c0258176815f 0xf8405c80db006a 0xdac0a681211022)) (q (w 0x1c40898019015e 0x1f9405c404b821a 0x1ff422980a30ada 0x6426e80b309c2) (w 0x2dc0b940af8226 0x57c18780bd020e 0x522059c0710336 0x2e600c84c7037e))) (q (q (w 0x53a05bc0b70d31 0x94405b80bd86aa 0x1c405980850172 0x6406b40b38242) (w 0x12c05980ae816f 0x412025c10d0226 0x12e02580ad06e2 0x163417280810355)) (q (w 0x13a42fe83970146 0x4c2057c07100a2 0x2ce28b81f30136 0x2cc05182e50459) (w 0x1c40af8229015e 0x134c00c84e90226 0x434025838300a2 0x2bc1c180c2815f)))) (q (q (q (w 0xdc098404b8096 0x2be28781f3083e 0x2ba059c1a708b9 0x214051815f0452) (w 0x12cc26680710166 0x6427181210042 0x30c089804b0a82 0x1362025c04b0476)) (q (w 0x4e426040858312 0x28404a40af89fa 0x139c152843509c2 0x130c26e84ed0582) (w 0x28c05c40c38032 0x48428d826f03e6 0x35e08980c300ae 0xfb400b80cf0e55))) (q (q (w 0x11413783771022 0x48402b80d704a2 0x44c02580210186 0x1f943c940178502) (w 0x25604a80a30ada 0x130c26e84e709c2 0x4e401940c38032 0x30c00b8021095a)) (q (w 0xfa019c04b0226 0x49c0b681cb0d8e 0x131c05c87cb0a3a 0x13f410f40cf8242) (w 0x28c0798037022e 0xec0678139016e 0x5c06181210066 0x5e02581130032)))))) (q (q (q (q (q (w 0x6426e80950985 0x138400c811309ce 0x16b416040338032 0x25600b8021095a) (w 0x135a05bc82902fd 0x2dc12880ad0232 0x2042f940c3802e 0x187401a809f0536)) (q (w 0x464408855d0f26 0x205201ac2510242 0x94405680350232 0x44c00b8033016e) (w 0x199416040358186 0x25405b803500be 0x12b201ac017015a 0x12c01084a7015e))) (q (q (w 0xd408980330242 0xafc13d811c8043 0x147405c80cf01de 0x12c26384f30f96) (w 0x44c0198121002e 0x212010c021006a 0x1f2c41c40858272 0xdc05380f2812b)) (q (w 0x6414180950262 0x21409c82510242 0xd40108581008a 0x44c00b80ad0066) (w 0x5e01082c10096 0x28c2b6809b0f25 0x156411c833908c2 0x145c26980190a6a)))) (q (q (q (w 0x2ca00bc0170226 0x14fc08081290146 0x138c08985410242 0x5e00b84cd0032) (w 0x8f200cc18b0961 0x73400b402181b2 0xd60ea80168067 0x5a01bc08f002d)) (q (w 0x23400b404b810e 0x21e0dc8016810b 0x5a046c1db002d 0x74c00b408f8282) (w 0x26e0e78016812b 0x5a056c13f002d 0x76400b40af8206 0x2de2e080168167))) (q (q (w 0x5a05cc151002d 0x120c00b40c382c2 0x35e37b8016819f 0x5a06dc1a1002d) (w 0x66400b40ef8e9a 0x4060ef801681e7 0x5a081c79d002d 0xfbc00b41058416)) (q (w 0x2c60588016820f 0x5a086c1e9002d 0x11fc00b41158caa 0x4661348016822f) (w 0x5a08ec5e3002d 0x88c00b411f84e6 0x4a60c18016824b 0x5a02ec05d002d))))) (q (q (q (q (w 0x1dc00b412f826e 0x4c6136801680ef 0x5a099c27f002d 0x9400b4137869e) (w 0x1e603c8016804b 0x5a09fc5bb002d 0xac00b40498092 0x50612b80168057)) (q (w 0x5a00dc01b002d 0x82400b404f809e 0x1e00380168293 0x5a011c023002d) (w 0x1cc00b407f80fe 0x1ce07c852e802f 0x12ca05dc0bb016d 0x12ec25c84c102d2))) (q (q (w 0x13c0aa881681f3 0xcc0b2404f81a6 0x34e42680448067 0x5360c880e3025d) (w 0xa5c0bc80c5025d 0x472062c2c10e56 0x1ae03580cf062a 0x9c2062c0c50a41)) (q (w 0xa4a067c0e7045e 0xabc0e08065061e 0xd601a832480cb 0x12c208ec14301ad) (w 0x12b4259844f0ffa 0x9f4095804506e6 0x4be117815e8257 0x142c29380c509bd)))) (q (q (q (w 0x8bc037815e818b 0xef208ec085023a 0x10c04c815b048a 0x4dc046818d0236) (w 0x48c074811d0256 0x10e01a810f04fa 0x1d2c06782150d61 0x53409280c500d6)) (q (w 0x10e04581130086 0x12e4035c2cb0ee5 0x12a422784c10976 0x28c00083730966) (w 0x55c236408d8086 0x27c0f280690e32 0xdcc07c4099807a 0x10c13e856d008a))) (q (q (w 0x162046c08d0226 0x3cc05a405980ca 0x1d2c01c802f00b2 0x149201cc14d0b1a) (w 0x14b42858527028e 0xdc401c814b0a42 0x1cac00d814a8073 0x144033817302f2)) (q (w 0x31201cc039015a 0x7c13883210d46 0x1407387330e16 0x10c08980390006) (w 0x60008371011a 0x1b6409783170a41 0x1142f283710dde 0xdc025808504fa))))))) (q (q (q (q (q (q (w 0x6021808d0002 0x94405e4003828a 0x1141b582310a8a 0xc00080ed00e2) (w 0x413e80d304fa 0xe6042812e803f 0x22413e80ed00da 0x7c0018037010a)) (q (w 0x6cc0af40018002 0xe2001c00500de 0x46c09f401f80de 0x86201cc091009e) (w 0x2bc0fc812d0066 0x13e04d80868087 0x13c09680330019 0x26403a81f90086))) (q (q (w 0x9f404880390156 0x2ac01e40338002 0xcc0058069013e 0x24413e80eb0002) (w 0x143a001c0030002 0x9f406a805300e6 0xdc405580a9014a 0x244001802b0246)) (q (w 0x2ec24240038002 0x32c06483730206 0x35c06080bf018e 0x21401b80010122) (w 0xa005c00304fa 0x48a001c00b003e 0x404880030116 0x142439f81148003)))) (q (q (q (w 0x2dc08380ef002a 0x7ba001c085006e 0x1cac03f400b82f2 0x8dc03c80d0802b) (w 0xe2a00fc1270402 0x49c0a480770516 0x23c11f80db00b6 0x54c00e402b8002)) (q (w 0x5f400084dd0076 0x1374000807f01f6 0x172402b8044803b 0x138a00ec4e3003a) (w 0x48c0be843504ee 0x11a00ec4e3003a 0x1384337816d078e 0x20412e83510076))) (q (q (w 0x9400386090162 0x1c400d80c30262 0x1e2718001003a 0x49c02d810501b1) (w 0x1382012c001011e 0x9401180490cf2 0x137400084e909ce 0x6c2003c007003a)) (q (w 0x14070870501fa 0x1c400d80c302e6 0x137a002c08f0282 0x13b40088005012e) (w 0x16000801d000e 0x1e21f82dd0965 0x44c00280010029 0xec06f401b85d6))))) (q (q (q (q (w 0x403f8121024e 0x71c0d6401d8226 0x12d4260801906ee 0x44c0bd818108d6) (w 0x66000807f0502 0x6422481470881 0x1fc1bc81130e56 0x44c003801d0002)) (q (w 0x874002800100fe 0x44c002800100fe 0x33407283cc800f 0xd400f8179033e) (w 0x1c0008005024e 0x10c402680828033 0xf94041401d857a 0x3dc041401f8966))) (q (q (w 0x7600f801d095a 0x6400e872f0125 0x6c003c0070246 0x10401385628033) (w 0x161439584bb0886 0x1c17580190246 0x20ea003c0050226 0x5200cc0450e56)) (q (w 0x404781130486 0x6e0158024802b 0x21438280f501f9 0x1c408b80c302e6) (w 0x4003808f0282 0x5c071805c803b 0x12400c81790202 0x44c008801b003a)))) (q (q (q (w 0x5e0008007000a 0x4c40b9804b0015 0x5c000808f0226 0xe42005c005000e) (w 0xc24084813b0de6 0x1e040a68101001a 0x28c2ff400d8092 0xc4c21d810d008a)) (q (w 0x3fc085861d001a 0x19cc01b811f0022 0x2c03680670266 0x1400b80150092) (w 0x40038129011e 0xec10b40058226 0x1ec00240078002 0x1e04a80068017))) (q (q (w 0x179409a80ab0ae5 0x10aa006c007014a 0x1c00685470156 0x5bc00080d500fe) (w 0x65400580050122 0x1a2409a40078016 0x113c25984b1058e 0x1c0028091014a)) (q (w 0x189c09c87de800b 0x1cb4000811300fa 0x4f436f400781e2 0x1e00380f10226) (w 0xc14120817504e9 0x5b4059802103c2 0x674082803f02ce 0x40028127006a)))))) (q (q (q (q (w 0x16ac035844e8017 0x3602283750636 0x13bc42380a7082d 0x44c27184e709d2) (w 0x4440434011800a 0xc4016802f048e 0xc0ac8119013e 0xabc03186af04c2)) (q (w 0x2c002800100c2 0x48c006801e8007 0x4400382590006 0x1405082d5014e) (w 0x1fc0b740038016 0x1c00080030976 0xc00383e28007 0x12fc344826e8017))) (q (q (w 0x1fc022829f0b96 0xc00380010226 0xc003800b013a 0x21407380888007) (w 0x30c09885b1006e 0x4001808f00be 0x2a40024001800a 0xe10880018002)) (q (w 0x2002c0090001 0x3c0004007841e 0x2e00980008013 0x832006c0290001) (w 0x2e2007c4f506aa 0x15425584f501ba 0xbdc00784fa8023 0x2c00280090002)))) (w 0x4279800d0106 0x1c001800d0022 0x2400580050002 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h95 h109 h111 h112 h115 h117 h119 h123 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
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
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u103 := (R u127 (R u119 (R u115 Z2849 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2575318 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u80 Z1644 80),Z3823,(R (R u1 Z18 1) u2 2)⟩,⟨Z618,Z2170,(R Z4009 u120 120),Z618⟩,⟨Z1038,(R u98 (R u82 Z2586 82) 98),(R Z4095 u120 120),Z1038⟩,⟨Z1411,(R Z3094 u188 188),Z1411,Z1411⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1739 98),(R Z3913 u117 117),(R u65 Z128 65)⟩,⟨(R u80 (R u79 Z804 79) 80),Z2240,(R Z4031 u87 87),(R u80 (R u79 Z804 79) 80)⟩,⟨Z1191,(R Z2699 u120 120),(R Z4115 u112 112),Z1191⟩,⟨Z1444,(R u63 Z3136 63),Z1444,Z1444⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1948 98),(R Z3935 u117 117),(R u65 Z437 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2330,Z4049,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1274,Z2912,(R (R Z4137 u112 112) u120 120),Z1274⟩,⟨Z1504,(R u63 Z3232 63),Z1504,Z1504⟩⟩,⟨⟨(R u79 Z545 79),Z2093,(R Z3957 u120 120),(R u79 Z545 79)⟩,⟨Z951,(R u63 Z2396 63),(R Z4069 u109 109),Z951⟩,⟨Z1337,Z3004,(R Z4162 u120 120),Z1337⟩,⟨Z1542,(R u63 Z3273 63),Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u34 (R u1 Z1666 1) 34),Z3866,(R u65 Z27 65)⟩,⟨Z650,Z2198,(R Z4018 u87 87),Z650⟩,⟨(R u82 Z1103 82),(R u115 Z2624 115),Z4102,(R u82 Z1103 82)⟩,⟨Z1425,Z3117,Z1425,Z1425⟩⟩,⟨⟨Z175,Z1746,Z3917,Z175⟩,⟨(R u80 (R u79 Z809 79) 80),Z2253,Z4035,(R u80 (R u79 Z809 79) 80)⟩,⟨Z1225,(R (R Z2726 u55 55) u181 181),Z4121,Z1225⟩,⟨(R Z1469 u157 157),(R u63 Z3140 63),(R Z1469 u157 157),(R Z1469 u157 157)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1979 u55 55) u167 167),Z3939,(R u65 Z447 65)⟩,⟨(R u82 Z902 82),Z2339,Z4054,(R u82 Z902 82)⟩,⟨Z1283,(R (R Z2959 u123 123) u125 125),(R Z4144 u117 117),Z1283⟩,⟨Z1515,(R u63 Z3240 63),Z1515,Z1515⟩⟩,⟨⟨(R u79 Z551 79),(R Z2116 u109 109),(R Z3982 u87 87),(R u79 Z551 79)⟩,⟨(R Z964 u87 87),(R (R Z2457 u16 16) u176 176),(R Z4075 u120 120),(R Z964 u87 87)⟩,⟨Z1369,Z3017,Z4167,Z1369⟩,⟨Z1552,Z3488,Z1552,Z1552⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 (R u65 Z1695 65) 98),(R Z3900 u87 87),(R u65 Z31 65)⟩,⟨Z671,(R (R Z2219 u111 111) u123 123),(R (R Z4022 u87 87) u103 103),Z671⟩,⟨(R u82 Z1120 82),(R u119 (R u115 Z2632 115) 119),(R Z4106 u103 103),(R u82 Z1120 82)⟩,⟨Z1429,(R Z3121 u123 123),Z1429,Z1429⟩⟩,⟨⟨(R u65 Z233 65),(R Z1794 u103 103),Z3923,(R u65 Z233 65)⟩,⟨(R u80 Z817 80),Z2265,(R Z4040 u109 109),(R u80 Z817 80)⟩,⟨Z1236,Z2762,(R Z4126 u109 109),Z1236⟩,⟨Z1481,(R Z3201 u190 190),Z1481,Z1481⟩⟩,⟨⟨Z455,Z2019,Z3945,Z455⟩,⟨(R u82 Z909 82),(R (R Z2376 u109 109) u112 112),(R Z4060 u117 117),(R u82 Z909 82)⟩,⟨(R u82 Z1316 82),Z2965,Z4148,(R u82 Z1316 82)⟩,⟨Z1529,(R u63 Z3265 63),Z1529,Z1529⟩⟩,⟨⟨(R u79 Z557 79),(R u98 Z2148 98),Z3988,(R u79 Z557 79)⟩,⟨(R u18 Z981 18),Z2488,(R Z4079 u103 103),(R u18 Z981 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3030 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u63 Z1566 63),Z3633,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1732 98),(R Z3906 u103 103),(R u1 Z101 1)⟩,⟨Z722,Z2229,(R Z4026 u87 87),Z722⟩,⟨(R (R Z1155 u55 55) u151 151),Z2647,(R Z4111 u103 103),(R (R Z1155 u55 55) u151 151)⟩,⟨Z1438,(R u63 Z3126 63),Z1438,Z1438⟩⟩,⟨⟨(R u79 Z328 79),Z1866,(R Z3928 u103 103),(R u79 Z328 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2297 u173 173),(R Z4045 u117 117),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1264,(R (R Z2880 u55 55) u184 184),(R Z4131 u109 109),Z1264⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3225 u125 125) u128 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z515,(R (R (R Z2061 u103 103) u112 112) u120 120),Z3950,Z515⟩,⟨(R u82 (R Z916 u66 66) 82),(R u63 Z2385 63),Z4064,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1328 82),Z2995,(R (R Z4158 u117 117) u120 120),(R u82 Z1328 82)⟩,⟨Z1535,(R u63 Z3269 63),Z1535,Z1535⟩⟩,⟨⟨(R u80 Z598 80),(R u98 Z2157 98),Z3996,(R u80 Z598 80)⟩,⟨(R u82 Z1009 82),(R u34 (R u18 Z2557 18) 34),(R Z4085 u112 112),(R u82 Z1009 82)⟩,⟨Z1394,Z3071,Z1394,Z1394⟩,⟨(R (R Z1629 u16 16) u160 160),Z3647,(R (R Z1629 u16 16) u160 160),(R (R Z1629 u16 16) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u80 Z1646 80),Z3849,(R u65 Z24 65)⟩,⟨Z628,Z2178,(R Z4010 u120 120),Z628⟩,⟨Z1057,(R u98 (R u82 Z2587 82) 98),(R Z4096 u120 120),Z1057⟩,⟨Z1413,(R Z3096 u188 188),Z1413,Z1413⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1740 98),(R Z3914 u120 120),(R u65 Z129 65)⟩,⟨(R u80 (R u79 Z805 79) 80),Z2241,(R Z4032 u87 87),(R u80 (R u79 Z805 79) 80)⟩,⟨Z1192,(R (R Z2721 u55 55) u181 181),Z4117,Z1192⟩,⟨Z1446,(R u63 Z3137 63),Z1446,Z1446⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1949 98),(R Z3936 u120 120),(R u65 Z440 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2331,Z4050,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1277,(R Z2935 u185 185),(R Z4138 u112 112),Z1277⟩,⟨Z1506,(R u63 Z3233 63),Z1506,Z1506⟩⟩,⟨⟨Z547,Z2106,Z3958,Z547⟩,⟨(R u115 Z952 115),(R u63 Z2399 63),(R Z4070 u112 112),(R u115 Z952 115)⟩,⟨Z1341,Z3013,(R Z4163 u120 120),Z1341⟩,⟨Z1545,(R u63 Z3274 63),Z1545,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R u1 Z1669 1) 34),Z3868,(R u65 Z28 65)⟩,⟨Z652,Z2200,(R Z4019 u87 87),Z652⟩,⟨(R u82 Z1107 82),(R u119 (R u115 Z2626 115) 119),(R Z4103 u103 103),(R u82 Z1107 82)⟩,⟨Z1426,(R (R Z3118 u123 123) u128 128),Z1426,Z1426⟩⟩,⟨⟨(R Z193 u66 66),(R Z1770 u51 51),Z3918,(R Z193 u66 66)⟩,⟨(R u80 (R u79 Z811 79) 80),Z2257,Z4037,(R u80 (R u79 Z811 79) 80)⟩,⟨(R (R Z1230 u87 87) u120 120),Z2753,Z4122,(R (R Z1230 u87 87) u120 120)⟩,⟨(R Z1470 u157 157),Z3177,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1982 u55 55) u167 167),Z3942,(R u65 Z449 65)⟩,⟨(R u82 Z903 82),Z2345,(R Z4055 u109 109),(R u82 Z903 82)⟩,⟨Z1285,(R (R Z2960 u123 123) u125 125),(R Z4145 u120 120),Z1285⟩,⟨Z1516,(R u63 Z3243 63),Z1516,Z1516⟩⟩,⟨⟨Z554,(R u34 Z2128 34),Z3983,Z554⟩,⟨Z970,(R (R Z2458 u16 16) u176 176),Z4076,Z970⟩,⟨Z1370,(R u63 Z3019 63),Z1370,Z1370⟩,⟨(R u63 Z1557 63),Z3496,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u34 (R Z1729 u2 2) 34),Z3901,(R u65 Z32 65)⟩,⟨(R u80 Z701 80),(R (R Z2221 u111 111) u123 123),(R Z4023 u87 87),(R u80 Z701 80)⟩,⟨(R (R Z1151 u55 55) u151 151),(R u119 (R u115 Z2633 115) 119),(R Z4107 u103 103),(R (R Z1151 u55 55) u151 151)⟩,⟨Z1430,(R (R Z3122 u123 123) u128 128),Z1430,Z1430⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1813 34),Z3924,(R u65 Z237 65)⟩,⟨(R u80 Z820 80),Z2269,(R Z4041 u112 112),(R u80 Z820 80)⟩,⟨Z1247,Z2799,(R (R Z4128 u109 109) u117 117),Z1247⟩,⟨Z1490,Z3221,Z1490,Z1490⟩⟩,⟨⟨(R Z507 u66 66),Z2020,Z3946,(R Z507 u66 66)⟩,⟨(R u82 Z910 82),(R (R Z2377 u109 109) u112 112),(R Z4061 u120 120),(R u82 Z910 82)⟩,⟨(R u82 Z1319 82),Z2966,Z4150,(R u82 Z1319 82)⟩,⟨Z1530,(R u63 Z3266 63),Z1530,Z1530⟩⟩,⟨⟨Z558,(R u98 Z2151 98),Z3992,Z558⟩,⟨(R u82 Z997 82),(R Z2512 u51 51),(R Z4080 u103 103),(R u82 Z997 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3031 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u63 Z1568 63),Z3637,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1735 98),Z3907,(R u65 Z125 65)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2230,(R Z4027 u87 87),(R u80 (R u79 Z751 79) 80)⟩,⟨Z1182,(R Z2671 u51 51),(R Z4112 u103 103),Z1182⟩,⟨Z1439,(R u63 Z3127 63),Z1439,Z1439⟩⟩,⟨⟨(R u79 Z331 79),Z1868,Z3929,(R u79 Z331 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2299 u173 173),(R Z4046 u120 120),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1265,(R (R Z2881 u55 55) u184 184),(R Z4132 u109 109),Z1265⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3226 u125 125) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z522,(R (R (R Z2062 u103 103) u112 112) u120 120),(R Z3951 u109 109),Z522⟩,⟨Z917,(R u63 Z2388 63),Z4066,Z917⟩,⟨(R u82 Z1329 82),Z2997,(R Z4159 u117 117),(R u82 Z1329 82)⟩,⟨Z1536,(R u63 Z3270 63),Z1536,Z1536⟩⟩,⟨⟨(R u80 Z604 80),(R u98 Z2158 98),(R Z3998 u109 109),(R u80 Z604 80)⟩,⟨(R u82 Z1010 82),(R u34 (R u18 Z2561 18) 34),(R Z4086 u112 112),(R u82 Z1010 82)⟩,⟨Z1400,Z3075,Z1400,Z1400⟩,⟨(R (R Z1630 u16 16) u160 160),Z3756,(R (R Z1630 u16 16) u160 160),(R (R Z1630 u16 16) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1654 u95 95) u128 128),Z3855,(R u65 Z25 65)⟩,⟨(R u79 Z645 79),(R Z2191 u171 171),Z4016,(R u79 Z645 79)⟩,⟨(R (R Z1072 u87 87) u117 117),(R u119 (R u115 Z2621 115) 119),Z4097,(R (R Z1072 u87 87) u117 117)⟩,⟨Z1421,Z3112,Z1421,Z1421⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1742 98),Z3915,(R u65 Z130 65)⟩,⟨(R u80 (R u79 Z806 79) 80),Z2242,(R Z4033 u87 87),(R u80 (R u79 Z806 79) 80)⟩,⟨Z1202,(R (R Z2722 u55 55) u181 181),(R Z4119 u117 117),Z1202⟩,⟨Z1447,(R u63 Z3138 63),Z1447,Z1447⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1950 98),Z3937,(R u65 Z443 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2332,Z4052,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1280,Z2948,(R Z4139 u112 112),Z1280⟩,⟨Z1510,(R u63 Z3236 63),Z1510,Z1510⟩⟩,⟨⟨Z548,(R Z2112 u109 109),Z3959,Z548⟩,⟨(R u115 Z953 115),Z2446,Z4072,(R u115 Z953 115)⟩,⟨Z1356,Z3015,(R Z4164 u120 120),Z1356⟩,⟨Z1546,Z3317,Z1546,Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 (R u65 Z1689 65) 98),Z3895,(R u65 Z29 65)⟩,⟨(R u79 Z656 79),Z2205,(R Z4020 u87 87),(R u79 Z656 79)⟩,⟨(R u82 Z1109 82),(R u119 (R u115 Z2627 115) 119),(R (R Z4104 u103 103) u109 109),(R u82 Z1109 82)⟩,⟨Z1427,(R (R Z3119 u123 123) u128 128),Z1427,Z1427⟩⟩,⟨⟨(R u65 Z221 65),(R u115 Z1780 115),Z3921,(R u65 Z221 65)⟩,⟨(R u80 Z814 80),Z2258,(R Z4038 u103 103),(R u80 Z814 80)⟩,⟨(R (R Z1231 u87 87) u120 120),Z2755,Z4123,(R (R Z1231 u87 87) u120 120)⟩,⟨(R Z1471 u157 157),(R Z3198 u190 190),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1983 u55 55) u167 167),(R Z3943 u87 87),(R u65 Z450 65)⟩,⟨(R u82 Z906 82),Z2374,(R Z4056 u112 112),(R u82 Z906 82)⟩,⟨Z1286,(R (R Z2961 u123 123) u125 125),(R Z4146 u120 120),Z1286⟩,⟨Z1527,(R u63 Z3246 63),Z1527,Z1527⟩⟩,⟨⟨(R u79 Z555 79),(R u34 Z2131 34),Z3984,(R u79 Z555 79)⟩,⟨(R u18 Z972 18),(R (R Z2459 u16 16) u176 176),Z4077,(R u18 Z972 18)⟩,⟨Z1375,(R u63 Z3024 63),Z1375,Z1375⟩,⟨(R u63 Z1560 63),Z3506,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1730 98),Z3902,(R (R u65 Z34 65) u66 66)⟩,⟨(R u80 Z709 80),(R (R Z2222 u111 111) u123 123),(R (R Z4024 u87 87) u109 109),(R u80 Z709 80)⟩,⟨(R (R Z1153 u55 55) u151 151),(R u119 (R u115 Z2639 115) 119),(R (R Z4109 u103 103) u117 117),(R (R Z1153 u55 55) u151 151)⟩,⟨Z1433,(R Z3123 u128 128),Z1433,Z1433⟩⟩,⟨⟨Z300,(R u98 Z1827 98),Z3925,Z300⟩,⟨(R (R u80 Z829 80) u112 112),(R Z2271 u112 112),Z4042,(R (R u80 Z829 80) u112 112)⟩,⟨Z1248,(R (R Z2801 u117 117) u120 120),(R (R Z4129 u109 109) u120 120),Z1248⟩,⟨(R (R Z1495 u95 95) u125 125),Z3222,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z511 u66 66),Z2021,Z3948,(R Z511 u66 66)⟩,⟨(R u82 Z912 82),(R (R Z2378 u109 109) u112 112),Z4062,(R u82 Z912 82)⟩,⟨(R u82 Z1323 82),Z2989,Z4151,(R u82 Z1323 82)⟩,⟨Z1533,(R u63 Z3267 63),Z1533,Z1533⟩⟩,⟨⟨Z565,(R u98 Z2152 98),(R Z3993 u103 103),Z565⟩,⟨(R u82 Z998 82),(R Z2539 u117 117),Z4082,(R u82 Z998 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 Z3037 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u63 Z1571 63),Z3639,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1736 98),(R Z3908 u109 109),(R u65 Z126 65)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2233,(R (R Z4029 u87 87) u117 117),(R u80 (R u79 Z752 79) 80)⟩,⟨Z1188,(R u115 Z2681 115),(R Z4113 u103 103),Z1188⟩,⟨Z1440,(R u63 Z3128 63),Z1440,Z1440⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R u34 Z1911 34),(R Z3930 u109 109),(R (R Z349 u87 87) u103 103)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2300 u173 173),Z4047,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1268,(R (R Z2883 u55 55) u184 184),(R Z4134 u112 112),Z1268⟩,⟨Z1500,(R (R Z3227 u125 125) u128 128),Z1500,Z1500⟩⟩,⟨⟨(R u79 Z543 79),Z2064,(R Z3952 u112 112),(R u79 Z543 79)⟩,⟨Z934,(R u63 Z2390 63),(R Z4067 u103 103),Z934⟩,⟨(R u82 Z1331 82),Z2998,(R Z4160 u117 117),(R u82 Z1331 82)⟩,⟨Z1539,(R u63 Z3271 63),Z1539,Z1539⟩⟩,⟨⟨(R u80 Z610 80),(R u98 Z2160 98),(R Z4000 u112 112),(R u80 Z610 80)⟩,⟨(R u82 Z1011 82),(R u98 (R u82 Z2577 82) 98),Z4090,(R u82 Z1011 82)⟩,⟨Z1401,Z3079,Z1401,Z1401⟩,⟨(R (R Z1631 u16 16) u160 160),Z3774,(R (R Z1631 u16 16) u160 160),(R (R Z1631 u16 16) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u34 (R u1 Z1663 1) 34),Z3857,(R u65 Z26 65)⟩,⟨(R u79 Z647 79),(R Z2193 u171 171),(R Z4017 u87 87),(R u79 Z647 79)⟩,⟨Z1076,(R u115 Z2623 115),Z4100,Z1076⟩,⟨Z1424,Z3113,Z1424,Z1424⟩⟩,⟨⟨Z139,(R u98 (R Z1745 u66 66) 98),Z3916,Z139⟩,⟨(R u80 (R u79 Z808 79) 80),Z2252,Z4034,(R u80 (R u79 Z808 79) 80)⟩,⟨Z1222,(R (R Z2724 u55 55) u181 181),(R Z4120 u120 120),Z1222⟩,⟨Z1455,(R u63 Z3139 63),Z1455,Z1455⟩⟩,⟨⟨(R u65 Z446 65),Z1955,Z3938,(R u65 Z446 65)⟩,⟨(R u82 Z901 82),Z2333,(R Z4053 u103 103),(R u82 Z901 82)⟩,⟨Z1282,Z2958,(R Z4140 u112 112),Z1282⟩,⟨Z1513,(R u63 Z3237 63),Z1513,Z1513⟩⟩,⟨⟨(R u79 Z550 79),(R Z2115 u109 109),Z3960,(R u79 Z550 79)⟩,⟨(R u115 Z963 115),(R Z2456 u176 176),(R Z4074 u117 117),(R u115 Z963 115)⟩,⟨(R Z1364 u155 155),Z3016,Z4165,(R Z1364 u155 155)⟩,⟨Z1547,Z3328,Z1547,Z1547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 (R u65 Z1694 65) 98),Z3896,(R u65 Z30 65)⟩,⟨(R u79 Z658 79),(R (R Z2217 u111 111) u123 123),(R Z4021 u87 87),(R u79 Z658 79)⟩,⟨(R u82 Z1115 82),(R u115 Z2630 115),(R (R Z4105 u103 103) u112 112),(R u82 Z1115 82)⟩,⟨Z1428,(R (R Z3120 u123 123) u128 128),Z1428,Z1428⟩⟩,⟨⟨(R u65 Z232 65),(R u115 Z1792 115),(R Z3922 u87 87),(R u65 Z232 65)⟩,⟨(R u80 Z815 80),Z2259,Z4039,(R u80 Z815 80)⟩,⟨Z1235,Z2756,(R (R Z4124 u109 109) u112 112),Z1235⟩,⟨Z1479,(R Z3200 u190 190),Z1479,Z1479⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1984 u55 55) u167 167),Z3944,(R u65 Z452 65)⟩,⟨(R u82 Z907 82),Z2375,Z4058,(R u82 Z907 82)⟩,⟨(R u18 Z1303 18),(R (R Z2964 u123 123) u125 125),Z4147,(R u18 Z1303 18)⟩,⟨Z1528,(R (R u63 (R Z3247 u55 55) 63) u191 191),Z1528,Z1528⟩⟩,⟨⟨(R u79 Z556 79),(R u98 Z2145 98),Z3986,(R u79 Z556 79)⟩,⟨(R u18 Z974 18),(R (R Z2460 u16 16) u176 176),Z4078,(R u18 Z974 18)⟩,⟨Z1381,(R u63 Z3025 63),Z1381,Z1381⟩,⟨(R u63 Z1562 63),Z3613,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z1731 98),Z3903,(R u1 Z100 1)⟩,⟨(R u80 Z713 80),Z2223,(R (R Z4025 u87 87) u112 112),(R u80 Z713 80)⟩,⟨(R (R Z1154 u55 55) u151 151),(R (R u115 Z2644 115) u123 123),(R (R Z4110 u103 103) u120 120),(R (R Z1154 u55 55) u151 151)⟩,⟨Z1436,(R u63 Z3125 63),Z1436,Z1436⟩⟩,⟨⟨Z310,(R u98 Z1839 98),Z3927,Z310⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2275 u112 112),Z4043,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1262,(R (R Z2802 u117 117) u120 120),(R Z4130 u109 109),Z1262⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3224 u125 125) u128 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z512,Z2031,(R Z3949 u103 103),Z512⟩,⟨(R u82 Z914 82),(R (R Z2379 u109 109) u112 112),Z4063,(R u82 Z914 82)⟩,⟨(R u82 Z1325 82),Z2992,Z4152,(R u82 Z1325 82)⟩,⟨Z1534,(R u63 Z3268 63),Z1534,Z1534⟩⟩,⟨⟨(R u80 Z597 80),(R u98 Z2154 98),(R Z3994 u103 103),(R u80 Z597 80)⟩,⟨(R u82 Z1007 82),(R u34 (R u18 Z2551 18) 34),(R Z4084 u109 109),(R u82 Z1007 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z3042 u51 51),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1606,Z3644,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1737 98),(R Z3909 u112 112),(R u65 Z127 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2236,(R (R Z4030 u87 87) u120 120),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1190,(R u115 Z2682 115),(R Z4114 u109 109),Z1190⟩,⟨Z1441,(R u63 Z3135 63),Z1441,Z1441⟩⟩,⟨⟨Z402,(R u98 Z1942 98),(R Z3931 u112 112),Z402⟩,⟨(R u82 (R u65 Z862 65) 82),Z2329,Z4048,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1273,(R (R Z2884 u55 55) u184 184),(R (R Z4136 u112 112) u117 117),Z1273⟩,⟨Z1503,(R Z3229 u128 128),Z1503,Z1503⟩⟩,⟨⟨(R u79 Z544 79),Z2076,(R Z3956 u117 117),(R u79 Z544 79)⟩,⟨(R Z941 u51 51),(R u63 Z2394 63),Z4068,(R Z941 u51 51)⟩,⟨(R u82 Z1332 82),Z3003,(R Z4161 u117 117),(R u82 Z1332 82)⟩,⟨Z1541,(R u63 Z3272 63),Z1541,Z1541⟩⟩,⟨⟨Z611,(R u98 Z2161 98),(R Z4008 u117 117),Z611⟩,⟨Z1023,(R u98 (R u82 Z2583 82) 98),(R Z4094 u117 117),Z1023⟩,⟨Z1404,Z3091,Z1404,Z1404⟩,⟨(R (R Z1632 u16 16) u160 160),Z3799,(R (R Z1632 u16 16) u160 160),(R (R Z1632 u16 16) u160 160)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
