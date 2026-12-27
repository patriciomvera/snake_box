import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1450033) (lf 66526963769369) (lf 15369175064)) (node (lf 1187857) (lf 3825655861) (lf 958565) (lf 12482986042)) (node (lf 10537361547) (lf 1876173) (lf 132507057856721) (lf 10537361547)) (node (lf 1482925) (lf 62128917192783) (lf 16376365244) (lf 1482925))) (node (node (lf 13355901063) (lf 132503030833297) (lf 9150593986187843240136) (lf 133051376877596)) (node (lf 12013707411) (lf 1116994424628641944) (lf 15504007335) (lf 123159127523406)) (node (lf 8117414157133615939724) (lf 1035945575462789254) (lf 16443662563) (lf 8117414157133615939724)) (node (lf 8486322024707295297670) (lf 132505178595473) (lf 8658034785) (lf 8486322024707295297670))) (node (node (lf 11476787339) (lf 133603213631667) (lf 123709890863261) (lf 16107462768)) (node (lf 47832447000599) (lf 1548349) (lf 8855486620552901755048) (lf 1876058)) (node (lf 2214830097) (lf 13893214411) (lf 2040039) (lf 2214830097)) (node (lf 11745468587) (lf 133055269994707) (lf 3342661) (lf 11745468587))) (node (node (lf 96216999387275) (lf 16443220149) (lf 4722803383716452892704) (lf 136351119769646)) (node (lf 48932092911641) (lf 4228309039) (lf 1941709) (lf 131956831289446)) (node (lf 123705863905425) (lf 61028331806795) (lf 16712114409) (lf 123705863905425)) (node (lf 15906349229) (lf 423386749323591702) (lf 123154966773776) (lf 15906349229)))) (node (node (node (lf 1204363) (lf 7583703087) (lf 123709622509769) (lf 136349643374616)) (node (lf 97317584773263) (lf 66524279136281) (lf 2007269) (lf 131953878499386)) (node (lf 12550627475) (lf 56630687948871) (lf 132506990739664) (lf 12550627475)) (node (lf 1368103) (lf 53331750395921) (lf 1056891) (lf 1368103))) (node (node (lf 92919001325703) (lf 1080961229026328720) (lf 4501428942933745877018) (lf 12214255651)) (node (lf 12013756563) (lf 4501284810151336230954) (lf 1908841) (lf 133054732320846)) (node (lf 10805764239) (lf 15638012103) (lf 1099011914909499570) (lf 10805764239)) (node (lf 12416589993) (lf 132506252353737) (lf 1056865) (lf 12416589993))) (node (node (lf 13624500363) (lf 8929043885775664726162) (lf 1008927826794610844) (lf 100067235512366)) (node (lf 10268893319) (lf 4094074909) (lf 15906463915) (lf 16643981402)) (node (lf 53328528744465) (lf 1679437) (lf 1990871) (lf 53328528744465)) (node (lf 12550791339) (lf 14832804051) (lf 3309923) (lf 12550791339))) (node (node (lf 113809185431687) (lf 279253966913945622) (lf 123709890896033) (lf 117659958689846)) (node (lf 88520954912905) (lf 576494841190809632) (lf 7584211047) (lf 136355548954736)) (node (lf 811043) (lf 4058707078016750108686) (lf 136905641238745) (lf 811043)) (node (lf 4058562945784431853582) (lf 14564384919) (lf 133050571571216) (lf 4058562945784431853582)))) (node (node (node (lf 4764917767) (lf 3288670225) (lf 119311441666201) (lf 102265050841116)) (node (lf 7674638247921714299016) (lf 136901614297269) (lf 495453140528414758) (lf 14362001475)) (node (lf 121506840682651) (lf 127007486189767) (lf 1085497268139327664) (lf 121506840682651)) (node (lf 96218610196615) (lf 123709085573325) (lf 1007727) (lf 96218610196615))) (node (node (lf 110512261243017) (lf 63225878470707) (lf 53332555817045) (lf 13825761358)) (node (lf 86321931657363) (lf 103916399648923) (lf 132506789404873) (lf 14362124374)) (node (lf 10738679958) (lf 14027399305) (lf 16712114419) (lf 10738679958)) (node (lf 15637881001) (lf 8265082710607389065360) (lf 3350935) (lf 15637881001))) (node (node (lf 774704907479523466) (lf 12416622771) (lf 6376087639) (lf 117659421818926)) (node (lf 12282159251) (lf 12685107373) (lf 129757540335786) (lf 133055940280416)) (node (lf 10805813393) (lf 13758980237) (lf 1761463) (lf 10805813393)) (node (lf 1417261) (lf 16443449557) (lf 85771570872336) (lf 1417261))) (node (node (lf 11745222795) (lf 101717107957911) (lf 123709823778976) (lf 15369420854)) (node (lf 7969822190145161576596) (lf 614467) (lf 7449927727) (lf 7969822190145161576596)) (node (lf 1859747) (lf 113813078204559) (lf 8255332411) (lf 1859747)) (node (lf 97318524510351) (lf 53332287348821) (lf 95667712540696) (lf 97318524510351)))) (node (node (node (lf 10134610055) (lf 132503030849709) (lf 136904298930377) (lf 123155772080156)) (node (lf 1204243) (lf 136901614182553) (lf 128108608643271) (lf 16107044931)) (node (lf 121508719730843) (lf 118211393151111) (lf 549502933931933778) (lf 121508719730843)) (node (lf 127005875364007) (lf 132505178595529) (lf 909375) (lf 127005875364007))) (node (node (lf 9597722763) (lf 102816485367955) (lf 53332555702301) (lf 15033720928)) (node (lf 954862087250813074) (lf 103366643826858) (lf 132506789159081) (lf 133055269191766)) (node (lf 1318945) (lf 8560262142083443769480) (lf 16712114357) (lf 1318945)) (node (lf 32438747504683) (lf 8855446076609772716176) (lf 3162411) (lf 32438747504683))) (node (node (lf 25839664226315) (lf 12685090997) (lf 53332555800609) (lf 15369355310)) (node (lf 14429905047) (lf 851282596235411612) (lf 1941613) (lf 16108003440)) (node (lf 15100813457) (lf 15906611405) (lf 576527280542384216) (lf 15100813457)) (node (lf 12685025453) (lf 16443416725) (lf 102264245534736) (lf 12685025453))) (node (node (lf 13892706439) (lf 12282388631) (lf 13060808269526108487714) (lf 136351656640566)) (node (lf 1269787) (lf 1679561) (lf 4722875450107926216784) (lf 1269787)) (node (lf 1482915) (lf 114363102445710) (lf 16443482301) (lf 1482915)) (node (lf 792729753094504590) (lf 53332287348761) (lf 113259898847256) (lf 792729753094504590))))) (node (node (node (node (lf 1138823) (lf 3288719405) (lf 123709622509781) (lf 126454038577176)) (node (lf 114908697059469) (lf 3825655849) (lf 1876195) (lf 123157785346106)) (node (lf 12550643867) (lf 1876181) (lf 132507057856689) (lf 12550643867)) (node (lf 1876141) (lf 53331750412305) (lf 15839494332) (lf 1876141))) (node (node (lf 13356032135) (lf 132503030800529) (lf 9150562459341049888920) (lf 136349911810076)) (node (lf 10403111059) (lf 1531963) (lf 127008828350631) (lf 15369617486)) (node (lf 8117414157133615890572) (lf 1646665) (lf 16443662547) (lf 8117414157133615890572)) (node (lf 11879653543) (lf 132506252353741) (lf 1056889) (lf 11879653543))) (node (node (lf 13624270987) (lf 133602945163411) (lf 15101304989) (lf 16241680498)) (node (lf 10268893331) (lf 4094124085) (lf 9150634525732254580904) (lf 15435874394)) (node (lf 53328528777233) (lf 113813212455051) (lf 2040023) (lf 53328528777233)) (node (lf 102815948431499) (lf 133055135768722) (lf 3162439) (lf 102815948431499))) (node (node (lf 113809185431691) (lf 16443154581) (lf 4722803382616941264928) (lf 102266795671606)) (node (lf 119307280507029) (lf 279256166004293664) (lf 1941677) (lf 133056342933606)) (node (lf 1008894837687255184) (lf 4058707078566841499718) (lf 16712114393) (lf 1008894837687255184)) (node (lf 1433647) (lf 423386749323493398) (lf 15369109520) (lf 1433647)))) (node (node (node (lf 1335435) (lf 62125695688721) (lf 136904298930391) (lf 10940022812)) (node (lf 114910844559501) (lf 8120639541) (lf 1892455) (lf 133053390143546)) (node (lf 12550627467) (lf 47834057990151) (lf 132506990739632) (lf 12550627467)) (node (lf 30239724216359) (lf 62128917192777) (lf 1056879) (lf 30239724216359))) (node (node (lf 110511187370119) (lf 1080961229026295952) (lf 4501428942933745811482) (lf 12215148598)) (node (lf 14161240211) (lf 4501284810151336230938) (lf 66528037642343) (lf 136353267253326)) (node (lf 10403111055) (lf 13490512009) (lf 2007157) (lf 10403111055)) (node (lf 11879653513) (lf 123709085524113) (lf 3162371) (lf 11879653513))) (node (node (lf 7453250302387237781643) (lf 8929061900174174208146) (lf 6510338139) (lf 102266258800686)) (node (lf 12282175639) (lf 4094009373) (lf 15235375275) (lf 15369764960)) (node (lf 6509830169) (lf 14027432139) (lf 1990839) (lf 6509830169)) (node (lf 11745452171) (lf 16443416787) (lf 3309941) (lf 11745452171))) (node (node (lf 11745239183) (lf 279253966913847318) (lf 123709622460577) (lf 12214550582)) (node (lf 101715631349909) (lf 576494840922374176) (lf 7584211023) (lf 136355683172466)) (node (lf 1368227) (lf 114912858300615) (lf 136905641107641) (lf 1368227)) (node (lf 4058562945784431820814) (lf 14430036119) (lf 136349106503696) (lf 4058562945784431820814)))) (node (node (node (lf 9597689991) (lf 7583703081) (lf 136904298930389) (lf 113260167282716)) (node (lf 7674638256168252850316) (lf 101717107875993) (lf 495453140528185382) (lf 737347)) (node (lf 86322065875085) (lf 113812943986823) (lf 1990771) (lf 86322065875085)) (node (lf 127005338443943) (lf 132505178595533) (lf 1007711) (lf 127005338443943))) (node (node (lf 900812294115631238) (lf 92487031319405306755432466) (lf 53332555817037) (lf 14362001443)) (node (lf 117108257235091) (lf 103916399583387) (lf 132506789404841) (lf 15369683030)) (node (lf 10738679950) (lf 15638143177) (lf 16443662549) (lf 10738679950)) (node (lf 15637749897) (lf 8855378520966094717072) (lf 3178789) (lf 15637749897))) (node (node (lf 918828891648401546) (lf 12685058227) (lf 6376087631) (lf 11677679662)) (node (lf 14429642899) (lf 12685107357) (lf 15839346858) (lf 136354475212896)) (node (lf 15100813469) (lf 14832771277) (lf 1117025763931635894) (lf 15100813469)) (node (lf 11879686315) (lf 14564368533) (lf 10939924496) (lf 11879686315))) (node (node (lf 13892706443) (lf 12416639155) (lf 123709555343520) (lf 126456051843126)) (node (lf 7969822186296669536392) (lf 680003) (lf 7449731119) (lf 7969822186296669536392)) (node (lf 10773348927599370633250) (lf 114363102478534) (lf 8255135803) (lf 10773348927599370633250)) (node (lf 96218744414351) (lf 66526426882133) (lf 100065759117336) (lf 96218744414351)))) (node (node (node (lf 11208351879) (lf 97318524493969) (lf 123709622395033) (lf 15369207836)) (node (lf 3422740499) (lf 833265998702641304) (lf 128108608643239) (lf 16643981379)) (node (lf 121508719763613) (lf 127007486173319) (lf 549502933931933746) (lf 121508719763613)) (node (lf 127005338427527) (lf 114912858284177) (lf 778303) (lf 127005338427527))) (node (node (lf 10403029131) (lf 133603213615283) (lf 15101305045) (lf 1876131)) (node (lf 954862087519248530) (lf 103366643826842) (lf 136904835670185) (lf 136353804124246)) (node (lf 18143888220177) (lf 1663051) (lf 16443416757) (lf 18143888220177)) (node (lf 10994520700901422022666) (lf 1728595) (lf 3277107) (lf 10994520700901422022666))) (node (node (lf 25839664226311) (lf 12416622741) (lf 4722803383716721393744) (lf 126455514972206)) (node (lf 7896026202252887867526) (lf 516155) (lf 1974509) (lf 16242221170)) (node (lf 88521223381137) (lf 14832738445) (lf 576527280542384184) (lf 88521223381137)) (node (lf 11879686285) (lf 9003002018649834406036) (lf 113259361976336) (lf 11879686285))) (node (node (lf 113811198697607) (lf 12282290327) (lf 16309346531) (lf 12482797626)) (node (lf 50029725442067) (lf 1745097) (lf 4722875450107926216752) (lf 50029725442067)) (node (lf 1417385) (lf 113813011087502) (lf 15906611389) (lf 1417385)) (node (lf 96768768688270) (lf 66526426882073) (lf 117657945423896) (lf 96768768688270))))) (node (node (node (node (lf 1204359) (lf 3288719401) (lf 136903762043093) (lf 131951596797976)) (node (lf 88520417992841) (lf 3825655833) (lf 1908965) (lf 15369453626)) (node (lf 102814874558611) (lf 125358554317000) (lf 132507057660081) (lf 102814874558611)) (node (lf 1876149) (lf 62127843434513) (lf 134156258083004) (lf 1876149))) (node (node (lf 7305658333200028598407) (lf 797232803100295312) (lf 67626206978131) (lf 11677319203)) (node (lf 12013723795) (lf 33539064487979) (lf 15503777959) (lf 126457662455886)) (node (lf 10805797015) (lf 14027399367) (lf 134706483716275) (lf 10805797015)) (node (lf 12416524455) (lf 123709085556881) (lf 8657969249) (lf 12416524455))) (node (node (lf 11476885643) (lf 133603213598867) (lf 14832803997) (lf 16643981347)) (node (lf 100615582834835) (lf 4094124077) (lf 9150666052578913616040) (lf 16107044954)) (node (lf 6509830173) (lf 13893197963) (lf 2039991) (lf 6509830173)) (node (lf 12550774955) (lf 1744981) (lf 3318163) (lf 12550774955))) (node (node (lf 9731956871) (lf 1499191) (lf 123709890961617) (lf 12214362166)) (node (lf 101715631349911) (lf 576494841190875184) (lf 16175177933) (lf 136354877866086)) (node (lf 352291) (lf 4058707078566841499662) (lf 16712114361) (lf 352291)) (node (lf 61026184060967) (lf 423386199232135190) (lf 126453501706256) (lf 61026184060967)))) (node (node (node (lf 1335443) (lf 3288702993) (lf 123709622509721) (lf 95667980976156)) (node (lf 114910844690577) (lf 8120639513) (lf 61029942616135) (lf 136351925076026)) (node (lf 837755303000948874) (lf 98531217785703672605851654) (lf 132506990543024) (lf 837755303000948874)) (node (lf 56628540203047) (lf 53331750363153) (lf 1056863) (lf 56628540203047))) (node (node (lf 92919001391241) (lf 1080961228892078224) (lf 4501428942383386017818) (lf 12483584058)) (node (lf 14161436819) (lf 4501284810151336165402) (lf 62129454243913) (lf 14362034262)) (node (lf 87971266216078) (lf 14564335817) (lf 66528306159669) (lf 87971266216078)) (node (lf 15637815465) (lf 132505178546321) (lf 3187075) (lf 15637815465))) (node (node (lf 86321394720907) (lf 7852171315) (lf 6510338135) (lf 11677491246)) (node (lf 14429659287) (lf 103916399665309) (lf 15839543498) (lf 126458870415456)) (node (lf 6509830161) (lf 14832738507) (lf 1892567) (lf 6509830161)) (node (lf 12550758539) (lf 14295916693) (lf 3187075) (lf 12550758539))) (node (node (lf 13892722831) (lf 279253416822489110) (lf 123709823844560) (lf 123157516910646)) (node (lf 6789122479188201341064) (lf 576493741410746400) (lf 7584210991) (lf 6789122479188201341064)) (node (lf 1400995) (lf 114912858300559) (lf 1121530463204868280) (lf 1400995)) (node (lf 4058562945234340462606) (lf 972895731106496662) (lf 85772107743256) (lf 4058562945234340462606)))) (node (node (node (lf 11208302727) (lf 7583703057) (lf 123709622493337) (lf 117658213859356)) (node (lf 7674638256168252850312) (lf 136901614297257) (lf 495452590436827174) (lf 15033172035)) (node (lf 121506572230805) (lf 118210990497927) (lf 67627817787443) (lf 121506572230805)) (node (lf 100616656707719) (lf 114912858316945) (lf 1007679) (lf 100616656707719))) (node (node (lf 900812294652502150) (lf 102816619602099) (lf 53332555816989) (lf 14362632278)) (node (lf 99516339658901) (lf 102816351084699) (lf 136905372803273) (lf 126458199326806)) (node (lf 10738647182) (lf 14564270217) (lf 16443662517) (lf 10738647182)) (node (lf 8560118009301034123400) (lf 8855446076609906966672) (lf 3260709) (lf 8560118009301034123400))) (node (node (lf 918828892453707914) (lf 12148170901) (lf 6376054863) (lf 123156980039726)) (node (lf 12282159239) (lf 12685058205) (lf 129757540335786) (lf 15436914790)) (node (lf 10805780625) (lf 15906513101) (lf 2039929) (lf 10805780625)) (node (lf 12684992683) (lf 16443482325) (lf 95667175669776) (lf 12684992683))) (node (node (lf 113811198697611) (lf 100617327796375) (lf 1859683) (lf 131953610063926)) (node (lf 7969822190145161576584) (lf 811075) (lf 1974385) (lf 7969822190145161576584)) (node (lf 1384611) (lf 936862535504150670) (lf 16443613405) (lf 1384611)) (node (lf 792729753094504590) (lf 53332287348809) (lf 102264782405656) (lf 792729753094504590)))) (node (node (node (lf 13355835527) (lf 132503030849705) (lf 136904298930329) (lf 126454307012636)) (node (lf 10134659219) (lf 1116994424628740264) (lf 15638257831) (lf 117661569302606)) (node (lf 8117288054694580748428) (lf 1035945575865450695) (lf 549502933931802674) (lf 8117288054694580748428)) (node (lf 6715398561535624495238) (lf 132506252353743) (lf 576527829895462974) (lf 6715398561535624495238))) (node (node (lf 13624254603) (lf 133602810945683) (lf 123709890928797) (lf 15436374118)) (node (lf 954862087519273109) (lf 103366643761306) (lf 9150666052579048063176) (lf 15033172058)) (node (lf 2214830105) (lf 50033081294923) (lf 9150688575524852891828) (lf 2214830105)) (node (lf 102816082665643) (lf 63228026216531) (lf 3178821) (lf 102816082665643))) (node (node (lf 43433863553039) (lf 16443187381) (lf 4722803383716721393696) (lf 131953073193006)) (node (lf 1253401) (lf 516151) (lf 16175177933) (lf 16643981413)) (node (lf 123705863938201) (lf 8707854109071898132620) (lf 576527280542253112) (lf 123705863938201)) (node (lf 15906250925) (lf 1761367) (lf 117657408552976) (lf 15906250925))) (node (node (lf 13892968591) (lf 828762948696850582) (lf 1089997568963535010) (lf 113262180548666)) (node (lf 50031738724379) (lf 1876169) (lf 4722875450107926020144) (lf 50031738724379)) (node (lf 1482921) (lf 1712209) (lf 16376496348) (lf 1482921)) (node (lf 96768768655502) (lf 66526963769429) (lf 10201284632) (lf 96768768655502))))) (node (node (node (node (lf 1335431) (lf 3288719377) (lf 119311441764505) (lf 133051108442136)) (node (lf 114908697059465) (lf 8120639543) (lf 1941733) (lf 126456320278586)) (node (lf 102814874558603) (lf 1630279) (lf 132506789224625) (lf 102814874558603)) (node (lf 1026919682631073954) (lf 62128917192781) (lf 134156258083004) (lf 1026919682631073954))) (node (node (lf 84122371432583) (lf 1080961229026328744) (lf 4501428942933745877066) (lf 11678277678)) (node (lf 14161207443) (lf 67624059232307) (lf 1044962122311188646) (lf 131955220676686)) (node (lf 10805797007) (lf 14564270279) (lf 16309313715) (lf 10805797007)) (node (lf 15637749927) (lf 132505178579089) (lf 1056881) (lf 15637749927))) (node (node (lf 13624369291) (lf 6863008549520194945170) (lf 14832738461) (lf 16644333688)) (node (lf 118207768879251) (lf 4094124061) (lf 15906660555) (lf 16241279066)) (node (lf 2214797329) (lf 113263389532298) (lf 1990887) (lf 2214797329)) (node (lf 102816082649227) (lf 14564368595) (lf 3162467) (lf 102816082649227))) (node (node (lf 96216999387271) (lf 279253966913945638) (lf 123709890961569) (lf 113261912113206)) (node (lf 119307817394327) (lf 576494841190875168) (lf 16175177901) (lf 133057014022256)) (node (lf 417827) (lf 4058707078566841466894) (lf 16712016089) (lf 417827)) (node (lf 4058562945784431853606) (lf 14564384967) (lf 131951059927056) (lf 4058562945784431853606)))) (node (node (node (lf 89070240874630) (lf 7583703085) (lf 136903762043081) (lf 100066027552796)) (node (lf 7674566190327676371080) (lf 101717107974297) (lf 495453140528414790) (lf 13825065027)) (node (lf 103914654638235) (lf 118211393167559) (lf 132506722107568) (lf 103914654638235)) (node (lf 100617059377319) (lf 62128917192721) (lf 1056831) (lf 100617059377319))) (node (node (lf 110511187435657) (lf 1466419) (lf 1810525) (lf 1335363)) (node (lf 7748434236364146507923) (lf 103916399648939) (lf 136905372803303) (lf 123159664394326)) (node (lf 87971266216078) (lf 15638077641) (lf 13724904574675183108148) (lf 87971266216078)) (node (lf 12416524425) (lf 132506252353681) (lf 3285391) (lf 12416524425))) (node (node (lf 95118293082253) (lf 7852204085) (lf 6510338127) (lf 113261375242286)) (node (lf 118207768879239) (lf 12685107381) (lf 15839543466) (lf 131956428636256)) (node (lf 10805813401) (lf 15906480331) (lf 1892535) (lf 10805813401)) (node (lf 6862972516324592599178) (lf 14832836821) (lf 83572547584016) (lf 6862972516324592599178))) (node (node (lf 113811198713999) (lf 101717107957927) (lf 123709823844512) (lf 12214640694)) (node (lf 7969714099905612644488) (lf 581699) (lf 7449927759) (lf 7969714099905612644488)) (node (lf 1466531) (lf 114912858267791) (lf 8255332443) (lf 1466531)) (node (lf 97318524510375) (lf 1777753) (lf 10939990040) (lf 97318524510375)))) (node (node (node (lf 13355786375) (lf 97318524526737) (lf 136903762026649) (lf 10469720092)) (node (lf 7674638256168252833928) (lf 136901614297241) (lf 15638257891) (lf 15435874371)) (node (lf 103914386186381) (lf 127008023109831) (lf 64329148424243) (lf 103914386186381)) (node (lf 100617059360903) (lf 123709085573321) (lf 909407) (lf 100617059360903))) (node (node (lf 2885804043) (lf 100617462112403) (lf 53332555767837) (lf 1335386)) (node (lf 117108525703317) (lf 846779546229620890) (lf 136905372803241) (lf 131955757547606)) (node (lf 10335993998) (lf 15638012041) (lf 16712114389) (lf 10335993998)) (node (lf 1400875) (lf 8855446076609906933904) (lf 3326245) (lf 1400875))) (node (node (lf 1171471) (lf 16443154611) (lf 1843297) (lf 11677769774)) (node (lf 14429642887) (lf 12684992669) (lf 15168258218) (lf 16107044965)) (node (lf 15100813465) (lf 14027432077) (lf 66527500640313) (lf 15100813465)) (node (lf 15906218155) (lf 14832803989) (lf 100065222246416) (lf 15906218155))) (node (node (lf 11745222791) (lf 12282388647) (lf 13060754226330580041762) (lf 133053121708086)) (node (lf 7969822190145161560200) (lf 11953940565911115726914) (lf 62129856716849) (lf 7969822190145161560200)) (node (lf 1417379) (lf 114363102478478) (lf 16443613373) (lf 1417379)) (node (lf 96768768688294) (lf 66526963769431) (lf 10201096216) (lf 96768768688294)))) (node (node (node (lf 11208417415) (lf 132503030849681) (lf 136903761928345) (lf 131951865233436)) (node (lf 10403094675) (lf 1116994424628740248) (lf 15504007367) (lf 13825163342)) (node (lf 8117414157133615939732) (lf 1035941177416278150) (lf 549502383035138098) (lf 8117414157133615939732)) (node (lf 8486322021408760414342) (lf 123709085573265) (lf 8658034801) (lf 8486322021408760414342))) (node (node (lf 10403045515) (lf 102816619585683) (lf 15101305037) (lf 16107044899)) (node (lf 1237015) (lf 102816283967642) (lf 9150666052579048063144) (lf 827482)) (node (lf 53328528777241) (lf 50033081278475) (lf 2040051) (lf 53328528777241)) (node (lf 96218878664843) (lf 118211795902611) (lf 3293509) (lf 96218878664843))) (node (node (lf 9731956875) (lf 12685058197) (lf 4722803383716721328160) (lf 133052584837166)) (node (lf 48930482233367) (lf 516143) (lf 16175177901) (lf 16644874360)) (node (lf 123705863938193) (lf 1695823) (lf 576527279736946744) (lf 123705863938193)) (node (lf 12684992653) (lf 423386749323591750) (lf 9664413712) (lf 12684992653))) (node (node (lf 7600842263877932630150) (lf 1515577) (lf 827491) (lf 117660227125306)) (node (lf 10537361555) (lf 1745101) (lf 4722875450107657584688) (lf 10537361555)) (node (lf 1876137) (lf 53331750412361) (lf 16376496316) (lf 1876137)) (node (lf 96218677297294) (lf 66526963769417) (lf 123155503644696) (lf 96218677297294))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bb610a82090ba9 0x1bbe27484eb0d49 0xdda378c32d0609 0xc941bb46f386fa) (w 0x1bb427f46f586f6 0x1b84276865a8def 0x13a4278865c8df3 0x81c17546f98df2)) (q (w 0x1bf60c684948df7 0x1bfe36684ab0da5 0x1812380c4010c05 0x1c0e37486cf0802) (w 0x1c0637287010d99 0xc12382c21505d5 0x12ac32d44118822 0xb7c16e86488e0f))) (q (q (w 0x1c2e14682ea8e13 0x1792386c5730b39 0x1672387c6e1071e 0xa1c133471189d2) (w 0xd2c378471385ba 0xe6c182471586f2 0xd0c1824395872a 0xe6e0e481fe8687)) (q (w 0x118238bc18d03cd 0x90415c471986fa 0x1c7610482ea8e37 0x10d430f471f8caa) (w 0x3fc09947218d8a 0x1c96163861e8e47 0x198a393c0c90269 0x1ab2394c2db05ba)))) (q (q (q (w 0x1af2395c44b089a 0x1cae39586af08a2 0x1bda38ac71506f5 0xb6c32546f78956) (w 0xfdc230472d85be 0x1cc62ab84fe8e5f 0x3a399c2eb08c2 0x4d239ac16f048a)) (q (w 0x36409b473782b2 0x1cee25584928e73 0xc1239ec4ab0abd 0x1cfe192831f0726) (w 0x1d060ea81d70afd 0x14223a1c4db0a11 0x136c2664745873a 0x1d2620d84728e8f))) (q (q (w 0x4d23a5c39d08e5 0x334098474d819a 0x19a23a8c6510e9f 0x1d4e09880cb019a) (w 0x3a3aac07d0265 0x1d6603887578c6a 0x1d6e20680cd01dd 0x1d76324807d0ccd)) (q (w 0x19243158071001d 0x1d8616d82e88ebf 0x1a0a3b1c3a908e5 0x16a435e47658b52) (w 0x1da631b800e8ecf 0x3a3a7c74f0e55 0x18b4007476b8c72 0x1db607f81010c5b))))) (q (q (q (q (w 0x10fc21d83970609 0x1dc623784730edf 0xc1421f839108e1 0x1dce3b8841b082a) (w 0x10fc3bac43b0609 0x101e20384108eef 0x1a7a208c19903ed 0x1ab23bcc65300fa)) (q (w 0x1a723bdc45308aa 0x114422986b30ee6 0x1da4039869e8efb 0x1d6e0ab875a8eff) (w 0x1e063b580730d41 0x1e0e350807d0ca9 0x19aa3c2c3910609 0x1b023c3c66908a2))) (q (q (w 0x3a3c4c6b308a2 0x112c360463b8c76 0x12242be478b8d96 0xd542be478d890e) (w 0x3a3c7c3050a7a 0x6fc0fd47918c56 0x1e4e14386ba837f 0xfdc33c47958cd2)) (q (w 0x1b4a3cbc66d0cd2 0x1e6e3368799850e 0x4ca3cec07d026d 0x1e86085879f80e6) (w 0x1e8e33887730ccd 0x3a3d2c07d03f5 0x16bc2dd47a78216 0x61a119c5b50466)))) (q (q (q (w 0xbda2d7c6b30c6a 0x12242bf45b58b7a 0x9ec0ff45bb890e 0x5cc2d885b68f53) (w 0x16de03881328b63 0x4243d5c0c30261 0x18d631a87a68f5b 0x198c31587ad001d)) (q (w 0x1cc038864e8c57 0x42c08487688f4f 0x1ec60e481f68f5f 0x42c3d9c071026d) (w 0x42c084800e8f6b 0x1ee60e484d28f6f 0x133a3ddc2dd0cd9 0xea43bb47bd88f6))) (q (q (w 0x1f061de84288f7f 0x19d23e1c5a30d75 0x1b4a3e2c6710f7e 0xc123e3c5a90b46) (w 0x1f262388373069a 0x1b0a3e5c19903fd 0x18723e6c6e3077a 0x1a2a3e7c687058e)) (q (w 0x7fa3e8c621058e 0x189c00747d3838e 0xf5c08a80ba8fab 0x13bc35a43d7813e) (w 0x18c400747d78d3a 0x1f6612a80ba8c63 0x130a39fc73f0a1d 0x1f6e286850b065e)))))) (q (q (q (q (q (w 0x143a3eec2350571 0x134a3efc32d0666 0xfdc33047e1808e 0x78426947e38ca2) (w 0xbfc1dc47e583aa 0x30413547e785f6 0x1fae18d83788fd3 0xa7e150817d053d)) (q (w 0xa862cd858d0df5 0x13e23f6c2310555 0x53c09847ef8956 0x60414e47f1819a) (w 0x8fc15d47f382f6 0x1fde0a282e68feb 0x177a3fcc1a90449 0x1a7c3bc806d0542))) (q (q (w 0xfb23fdc44f0896 0xc641bd47fd880e 0x200607f81308fff 0x200e06b80d3001d) (w 0x20162a685490dc5 0x201435a85470d71 0x94412c82ba900b 0x1a8422986bc900f)) (q (w 0x202e2e685aa9013 0x20363d780650bbd 0x2ea407c1890929 0xcd4019481187a6) (w 0x1b942a686ba9027 0x15042a186b4902b 0x150c35c4815902a 0x152435d48178a7e)))) (q (q (q (w 0x1ae240cc8170dd6 0x19da40dc6690a96 0x206e40d85510a92 0x240ec20703d1) (w 0xc822d5c5ad0b56 0x8bc13645ad864a 0x20861c784fc903f 0x9aa411c02106f1)) (q (w 0x9aa412c59b0512 0x20a62cd8827850a 0x16b61bd85ad06ed 0xb9a415c20105d1) (w 0x804175482d8582 0x5ac0b681fe905f 0xa1414386089063 0x20d614386489067))) (q (q (w 0x2024225844f0d3d 0x20de1cc83049013 0x1fea0f6c18d03d9 0x1d3c09b8139050e) (w 0x112c2a186c9019a 0x1cac2a8866a8e9f 0x1cac2a486c69073 0x5c4241847c9077)) (q (w 0x20fe03c8134907b 0x200c3c0834506f5 0x18e41f580d701a6 0x11c26b478186be) (w 0xec2421c0451083 0x2116285850d065e 0x211e020804309ad 0x133a424c28705d5))))) (q (q (q (q (w 0x634133484b89b6 0x1782426c59b0caa 0x4e43cc884f8542 0x4dc098878300da) (w 0x150c2a8866d0f02 0x1e66404835f0e56 0x4c414481390ff5 0x1d3c40185fd026e)) (q (w 0x112c41c86370d92 0x150c40483450f32 0xb1c173474f8e56 0x21462cd858d0f33) (w 0x178426d82150d9d 0xb0408881510b06 0x214417582e70c32 0x4e43a7859b0b1a))) (q (q (w 0x21560e481fa90a7 0xbac10082070caa 0x4e42f0859b0b1a 0x1c7a42bc74f024e) (w 0xe8404686cf10aa 0x1edc18c837910ae 0x18e4395859b0b1a 0x1d3c09381391012)) (q (w 0x1c7c42986828e3f 0x1edc11886828e3f 0x4d403e8079109a 0x1b342a8866d0e3e) (w 0x200c2a486d10a9a 0x1cac3a780470c72 0x150c2a8879b1012 0x1ff42fe46398e56)))) (q (q (q (w 0x1b243b482890156 0x1e41b8878b1072 0x11c39585430682 0x202431c844b0e9e) (w 0x11c3958803026a 0x8c4133471f8e9e 0x1ebc0c686810ffb 0x20e441d86c30ef2)) (q (w 0x1c7c2a6859b00f2 0x113c31b8803026a 0x1d3c02386390896 0x160238fc8090e56) (w 0x13fa426c52b0582 0x7f2429c4ab071e 0x6240c68653105e 0x4e4225859b0b1a))) (q (q (w 0x21662cd87fc90af 0x4e42cd858d105d 0x136c2be485b8e3e 0xf241e587e710bb) (w 0xde420383ed0786 0x424081831902c6 0x101e09385490f5e 0xd0420388590d01)) (q (w 0x153436188570f16 0x1c7c41c883b024e 0x1d3c02386371006 0x202431c844b0e56) (w 0x12ac10484fe880f 0xde41be83a10d8a 0x1ebc42a83190ca6 0x54430b88510d02))))))) (q (q (q (q (q (q (w 0x1b24361885b080e 0x150c2cb858d1012 0x1cac31c844b0a9a 0x1d3c38f81270272) (w 0x20e414386c8880f 0x18e422584070c6f 0x1b4a203c72b0a86 0x19a231cc66d0a8a)) (q (w 0x7a238fc5450a86 0x8c428f474f80ae 0x20e626c84fc8fcf 0x20ee2a0853f08f9) (w 0x215e2a5854f08f9 0x18da42cc17108f9 0x15442a1879b0896 0x1ebc0e746378e56))) (q (q (w 0x200c09a807900fa 0x200a42dc16d008a 0x216c099813100e6 0x2144340485b82da) (w 0x4dc0a887af0c2e 0xc6418783eb0772 0x4e43fd837b06ee 0x202431b844b10b6)) (q (w 0x138426d84e309ae 0x15342a48859099a 0xfae203878b0e56 0x3fc34188510c31) (w 0xdec18c876b0f6e 0x202431b8127008a 0x153442c84d702da 0x1cac2a484070f16)))) (q (q (q (w 0x213a3fdc13907d6 0x1fec09b878300da 0x1e041af86370272 0x18de1f5872b1012) (w 0x1e403e87b7039d 0x1e0e0988135008a 0x20241f587810c6e 0x133427184d702da)) (q (w 0x1cac2a6854910b2 0x1e0a1f5c4070f16 0x6340f5440782da 0x1cae11882688c6f) (w 0x1e062c182610af9 0x1e0e0eb81dd03f5 0x1e2e0ea81d903f5 0x7ea3dbc7830b06))) (q (q (w 0x7c0cf47fb8346 0x20260fd81ff0346 0x160c2be82610a79 0x3c41887d4909f) (w 0x216e1cc837890b3 0x160a42fc2c10559 0x1422430c2c109b2 0xe3c23148638962)) (q (w 0x219616082e888c7 0x219e098806d02c5 0x11b2434c3d50b05 0x1f43ea486b873a) (w 0x1e4393486d80f2 0x166c2c687048e4f 0x197410385e68e0b 0x21c60f1820910df))))) (q (q (q (q (w 0x1cf2437c6ed10dd 0x1bb427e48738b1a 0x1e400f813690eb 0x21e61e7830490ef) (w 0x11b243dc07d06ed 0x6b4261487d8eee 0x11ba43fc5090a1a 0x1024182488187a2)) (q (w 0x76416c48838806 0x221e0a98470910b 0xc12444c39d0a19 0xc9c182488b8832) (w 0x8ac0bd8228911b 0x223e1b781368457 0x13ea448c2310a39 0x63441248938956))) (q (q (w 0x22560e581fe904b 0xdd23c2c3970f09 0xdea44bc39f00da 0x11443ab489980fa) (w 0x17bc007489b8ed2 0x1a8c22986c08bdf 0x440585bc913b 0x114c364400185ee)) (q (w 0x5d400745bd8d56 0x1da4229863082eb 0x227e1d483049017 0x199a450c05f0265) (w 0x17f2451c66b08a6 0x11ba452c5f908a6 0x108c453c47306a6 0x1a72454c2f905fe)))) (q (q (q (w 0x22ae3bd869f08a2 0x11ba456c241057d 0x15f2457c471065a 0x115432848b187a2) (w 0x114434048b38c9e 0x3f430a48b58cfe 0x114436148b78d5a 0x114432948b98d6a)) (q (w 0x11442fe48bb8ca2 0x114436248bd8bf6 0x56409948bf8d6e 0xe3c23048c180be) (w 0x231616387609187 0x231e2ca858905cd 0x1eb2464c53f0cc1 0x8cc0b948cb82ae))) (q (q (w 0x1172119c24d0a2a 0x128c41e424d885e 0x15242a6847c8947 0x14562b987c088fb) (w 0x619e833f0001 0x167219ec5a305cd 0x14ac2ac433f8b4e 0xcac01a48cd8952)) (q (w 0x10541824017802e 0x12a428748cf8836 0xa34175855f0402 0x222e209888a91a3) (w 0xae244fc3a3113d 0x1182469c25704c2 0x10042af48d58706 0x4c01a48d78956)))))) (q (q (q (q (q (w 0x7fa01ac0970126 0xfc1bb47fb8ff6 0x13cc2ce48d9808e 0x237637682ea91b7) (w 0x167246fc28d0abd 0x138426648e18df2 0x1b41bc48e38682 0x239e0aa813491cb)) (q (w 0x12b6256838b09f1 0xf8a474c38109f1 0x55409648eb8182 0x136c32e48ed80be) (w 0x23a2478c59f11df 0x10d422e48e98956 0x123c25588ee91e7 0xdfe1bf846091df))) (q (q (w 0x73a47ac30907c5 0x167247bc73503ae 0x183247cc65b09de 0xbda47dc43505a6) (w 0x12ac24745c18b82 0x196c32e86f911fb 0x2406039813691ff 0x196c32e86f90fdd)) (q (w 0x198426c84db06fa 0x135c02088f69207 0x240c1b948f78a4e 0x240e2a4853f0642) (w 0x4c2474c4ef11d1 0x23a432e49058272 0x73439a48e989b2 0x198426d88e8920f)))) (q (q (q (w 0x91c00481ce91d3 0x1ddc2c08253055e 0x91e29484d703ae 0x189c123847511fd) (w 0x55c06d42478cb2 0x210c484c133026e 0x23dc48381cf0012 0x23de2a5852909ae)) (q (w 0x11d4277830911dd 0x14cc12384df11ee 0x23a432a86610612 0x193c2a486510a7e) (w 0x189c2a5865b1206 0x23be0ab846e91d3 0x193c277830906c5 0x20d42af4363873a))) (q (q (w 0x1974481c4ab11ef 0x152c32d84db120f 0x13e2485c53f0cc2 0x8a40da490d86fa) (w 0x3a40758161030e 0xf6c23784bd04a6 0x1ddc26d84e30b02 0x1f8c1fd86550be2)) (q (w 0x14cc294890b07de 0x68447484c70cb2 0x152432886270a96 0x17c2074c53f0cc2) (w 0x1f8c1fd865511de 0x741b940eb87de 0xdf422d401d86ee 0xe0400e864e8343))))) (q (q (q (q (w 0x1be425584f906fa 0x195432d84d90cba 0x14fc074866109b6 0x172423c88fe8453) (w 0x16fc1bc85c5060e 0xe1c2ea82f700d2 0x19341be838b071e 0x1fbc32e86570c4a)) (q (w 0x196c26c865d0df2 0x1954114834709b6 0xc1e282ff0a26 0x8a6074853f0cc2) (w 0xc24327890d0039 0x197437c82470956 0x19442a5865b09b2 0x3a4299853f0cc2))) (q (q (w 0x4c2123c2290a92 0x136c12343db82ae 0x11e6483865a848f 0xfec2f881570e4d) (w 0x8a412383471216 0x1524328800305fe 0x151c074853f0cc2 0x3a447888c881d3)) (q (w 0x8a603685d481d3 0x761b9801d0641 0x11b2123c38109f9 0x138418244bd8816) (w 0xf7a074c65901d2 0xcec21345c98612 0x16fc2e285ca9193 0xe1c12782f70a5e)))) (q (q (q (w 0x12b427c85590abe 0x1172256c4ab0b4a 0xe0422d48e98fc6 0x22cc07585c891ff) (w 0xd641aa801d0c9e 0x1984328865b069e 0x19343f184ac81d7 0x197437c84d90cae)) (q (w 0x11b2256c65b0cc2 0xf242568655121a 0x3ac18283c5078e 0x196432e86f90956) (w 0x3a41dd84d90a26 0x23c42a485470cb6 0x3a626d853f0cc2 0x3ae1c0844d08b5))) (q (q (w 0x1e141e2c3410039 0x16fc17b44ad860a 0xd040d0801c85ef 0x167c2ac41a18c9e) (w 0x53411445bf8956 0x3fc032800e8453 0x17540808803026a 0x5140a687510c1a)) (q (w 0x189e1ee86270272 0x123a3a8c5a108b5 0x3f4215448f8612 0x1241a348038ae6) (w 0x15f2478c4cf099a 0x242e29989078876 0x15f2486c5a10caa 0x24463a8890f885e)))))))) (q (q (q (q (q (q (q (w 0x11ca489c0e9120d 0x11e248ac471079e 0x19543f186610a96 0x11e62a4853f1226) (w 0x1f8c488c37d1221 0x152433089130caa 0x1964074853f10fe 0x294098447988f2)) (q (w 0x245e3bb857c9227 0x245a48cc89f10fd 0x68248bc65901d2 0x1974328890f01d6) (w 0x3ac488887e81d7 0xc1448b86550fc6 0x1524074865908f2 0x156a075c53f0cc2))) (q (q (w 0x1974255852b106a 0x14fc330854b0cb6 0x6862a488bb01d6 0x68443f837d06c5) (w 0x14fc328865b0cb2 0x3ac29084cd0676 0x68607485491176 0x19543f188350ab9)) (q (w 0x152c075852b0342 0x152445d853f0cc2 0x197448c865481d7 0x3ac2cf85a1121a) (w 0x3a432c853f0cc2 0xabc0ea81ce81d3 0x686257850881d7 0xcf2074c54701d1)))) (q (q (q (w 0xa141754363851a 0xdf41cf86f688f3 0x28605087d8921b 0x672125c16f0495) (w 0x122429e419d82d6 0x9260b782488a7b 0x67a0e7c16d039d 0x121425f419f82d6)) (q (w 0x130624284c0897f 0x130a262c4850989 0x1cc43644c3890a 0x20ee0b8883a8fb3) (w 0x11f242bc17110ad 0x5bc075447d82e2 0x14be240852e81d7 0xc320ddc1650375))) (q (q (w 0x5a423b430d85de 0x11de038889482d3 0x230a404c8311011 0x120411948318b4a) (w 0x120627486f68467 0x237bc44d07c5 0x16a422e400185e2 0x2256227846090db)) (q (w 0x235a461c44b0851 0xfe447548d78b42 0x1cce2d1873291d7 0x1d423c7c78d0f1d) (w 0x1694231475187ee 0x5ce2d9817288c7 0x170a2d9c5cd0b8d 0x17342dc45c38b9a))))) (q (q (q (q (w 0xbde2e282f68b73 0x3a0b5c16b001d 0x5c4007417982f2 0x5b60b6800e82e3) (w 0x3a0b7c16f001d 0x18bc007417782ee 0x171e31e800e8b8b 0x3a2e6c643001d)) (q (w 0x182c007462f8c82 0x18f6323800e8c17 0x61a007c5d3001d 0x2c0c34007800e) (w 0x3600681868017 0x5a623f82f502d1 0x12020b3c1670465 0x1143f041878b3e))) (q (q (w 0x11fe22885148467 0xf92240c4550ea1 0x1c0b745158182 0xd6428645d38016) (w 0x190e21784268c83 0x1924323c0c107c1 0x1dd632c87748ea3 0xb9a3f0c4e510fd)) (q (w 0x40c15d4911851a 0xdf41cf8874922f 0x27412f80b890eb 0x2466098811d0242) (w 0x11041d2815f08e1 0x2476417850c9237 0x2c00680070fa9 0x24742a58834923f)))) (q (q (q (w 0x248e002810c9243 0xde2492c0fd0851 0x10c00189278642 0x23c426c84f89253) (w 0x24b60ac83b29257 0x1f52497c83505d5 0x237a498c0d501a2 0x19441fd89338956)) (q (w 0x153c2a885f10cb6 0x238249ac70902ae 0x218443a49378a9a 0x21d61cf86ed05d2) (w 0x21d437c854f125d 0x1dd4496839f0dda 0x11bc32e89350272 0x21d6330877508da))) (q (q (w 0x13e2496c01b02d5 0x15bc2ce44f98e0e 0x24be275859c8e0f 0x1c2426c854f09f1) (w 0x16641be865d0afa 0x1be42a7875089f3 0x1dd448a84f90e0e 0x17c41e883ef0cc2)) (q (w 0x100c32883bd082a 0x197c32c830510ea 0xb0417644f981d2 0xa340ac86ed0b02) (w 0x16023a8c65d0272 0x24cc32d4935905a 0x17c43a884f89267 0xc1443a841507a2)))))) (q (q (q (q (q (w 0x13e633087750cb2 0x11d43a8c52b0a31 0x24e63ba846e90eb 0x153c32785c90cb5) (w 0x1dd43848471073a 0x100c32883bd07de 0x3a432f8659060a 0x19242a7865a9277)) (q (w 0x17540a38934927b 0x24ec1468915075e 0x24e420a83d10be2 0x19843ba8659060a) (w 0x55c2f8493989f2 0x21342ae493b87f6 0xc2449e484d85ce 0x17c41f083df0182))) (q (q (w 0x193c1de893b02ae 0x1544384493b90d6 0x24fe2a6865a927b 0x193c2ce894189de) (w 0xf2c49a494390d6 0x24f42b78942928b 0x197c3ba893b0ca2 0xef42e4493b81d2)) (q (w 0xf443ba885c8b93 0x24e432c83051276 0x4d227cc66109f2 0x24bc32e493980ca) (w 0x13e627c86529277 0x19742cb890d08d9 0x24fc229864f10d6 0x1d32486c6531176)))) (q (q (q (w 0xa34382493d82ae 0x243420188ba927f 0x1dd432c830509f2 0x3e421644f98cc2) (w 0xa340a382ea921b 0x13e42a287089287 0xef428a85f0928f 0x1924328830911de)) (q (w 0x15042a285430cb6 0x13e420987750c9e 0x197c3298659060a 0x1504470451581d2) (w 0x194c2b7851510d6 0x104c3ba80e90cbe 0x251c32c830509f2 0x251e26f850a8a2b))) (q (q (w 0x1c12459c5431165 0x19240ab85f1050a 0xe7c32e85d50a8a 0x11b409c88b310d6) (w 0x13e4209851508de 0x13e632c83050eea 0x160a28ac56f125d 0x1e043c7477584c2)) (q (w 0x986130853c8f1f 0x38e09880e30239 0x10fc23883550f1d 0x1e3e27c82ff01d2) (w 0x9862be82610b05 0x247a459c34d0999 0x24be0ec891f8cb2 0x252621788fb0b05))))) (q (q (q (q (w 0x197a47fc8ff0cb9 0x88c1d8494b81d2 0x2536259850b0a12 0x247c2ce84ef0cb6) (w 0x183429d82ff05ae 0x10d448782610b06 0x15bc26d8513085e 0x116a487c6550c9e)) (q (w 0xd862ce842706c2 0xbfc16b894d123d 0x243c32e494d8a76 0x243e327870709d6) (w 0x153432883bd06c1 0x243c38384ef0cb6 0x193c32a894b0ade 0x111c18243618ca6))) (q (q (w 0x11d428f490f888a 0x193c4a087069297 0x109a4a0c7e30ca6 0x15243f143bb8776) (w 0x160a4a0c9410cbe 0x25041b0494f83b2 0x145432e43618caa 0x22c61e788b09283)) (q (w 0x189c2f8495184c2 0x255607f87d492a7 0x136c17c847d11e1 0x1f8c22b865906c2) (w 0x25662a6887e92af 0xd824abc35f12ad 0xd861be85090962 0x255e28a89570cb9)))) (q (q (q (w 0x136c22b836108b5 0x196c28a865d06be 0xd864ab870709de 0x25324a9c14b12a5) (w 0x9842be858305f6 0x1c1c277865b09b6 0xd8421784350c1a 0xd7c28985150cba)) (q (w 0xc94284436188ae 0xcbc28545158652 0x151c47c494d8a1a 0x13321b0c3610cbe) (w 0x8043b0495788f6 0x157c127852e92b7 0x1f8c230424f8ab2 0xd861b086528a5f))) (q (q (w 0x11822acc4db0a29 0x12e4497495d8702 0x1d0c2c1894d0a6a 0xe0432e84db10ba) (w 0x136c4a4848106fa 0x109422d44818ca6 0x151c32d830907be 0x3a4240865d0702)) (q (w 0x15bc32f85730c96 0x19441b086610ca6 0x14842bf44258fc6 0xd7c26d88f10903) (w 0xbec22482d311fe 0x1f8c22b80e905f2 0x15bc32f85730c96 0x109421783610ca6))))))) (q (q (q (q (q (q (w 0x255c1a688f0884b 0x94c12448ff88f6 0xafc4abc2bd125f 0x25862a4865e92bf) (w 0x258e19683330e85 0xd84329856f12c1 0x31c3ea4361884a 0x227c23840c7819e)) (q (w 0x10960e282bc819f 0x11b41d483a309f1 0x1e3c204876292c3 0xd5417f82608f1f) (w 0x2596457847109f2 0x24b3c9630ec5 0xf841f283f30616 0x3e407d8131017e))) (q (q (w 0x195c1de8429084e 0x15bc19186610c4a 0xdf4255892a8003 0x197432d883d0df2) (w 0x10243c7854d08e6 0x183432980010ca2 0x10bc3bb843f0886 0x19541af865912ca)) (q (w 0x6330865f06c2 0xbfc07dc4e104c1 0xfce27282608617 0xd8432a830b09f1) (w 0x1e3e4b189608617 0x15bc49d83610caa 0xc2e185865f0ca6 0x23c4495c4b11079)))) (q (q (q (w 0x250449dc4db0e86 0x1ddc21f84690ca6 0xd7c32c80010616 0x632f83610caa) (w 0x1954000896701d1 0x61c32d430b86c2 0x3a41be83ab0a8e 0x24cc32e41878cba)) (q (w 0x106c2f885471267 0x19840c3847307de 0xd8432a800101d2 0x27405d41878616) (w 0x24ca185c0f501ee 0x1e3c074493387f6 0x1e3e1b086550002 0x151c0ab89330be1))) (q (q (w 0x43c781870cc2 0x19423c7c3610caa 0x6000878f0a92 0xbaa3c7c4db1239) (w 0x4e43c7893390de 0xa340ac800108d2 0x61c0ab85f10cc2 0x2482000c3610caa)) (q (w 0x150447c418789b6 0xe0422f43618002 0x23e602b81328f1f 0xc12490c4dd0999) (w 0xc12202c40f080a 0x1bc2207c41f082e 0x1422378c3cf06a6 0xb442c1494189ba))))) (q (q (q (q (w 0xb3c2c0496189c6 0x2a412449658a72 0xd824b4c2b9057a 0xd8632f86530ade) (w 0x25ae27182d70b05 0x8924b6c14d08bd 0xbfc27c496f83a6 0x227c3a1497185f6)) (q (w 0xb5416b891e92e7 0x10d44b5860c92eb 0x227c4a04977885e 0x25e60a5886c9283) (w 0x16024bdc2210a21 0xd4c182497d83c2 0x2606273857e92ff 0x6000853f06c1))) (q (q (w 0xd8603681510265 0xf7a4c1c06d0265 0xc9c00e4985877a 0x1bc442e498786e6) (w 0x262e1a083049313 0x263603480630fa9 0x1c1a323c3f90c8d 0xb3c48f498f8df2)) (q (w 0xd143a0857f039e 0x13342678561096e 0x193c4c784db0e86 0x196441d85410002) (w 0xe844b685d49323 0x193c4c8837d131e 0x197c32985410002 0x44186496d8caa)))) (q (q (q (w 0xc12008c3e107be 0x22c421040fb81f6 0x2482186c4db12c6 0x254c22e44218682) (w 0x254e17d84489243 0x16c2490c9210ca9 0x1704175820f0426 0x193432b845f070e)) (q (w 0x20d42ad852d0c4a 0xff41ff85510c4e 0x197425584010be2 0x25621c3c54d0cb6) (w 0xfb21fec30f06d6 0xd1406383fd0776 0x136c26686530676 0xe1c20085f107de))) (q (q (w 0x197c4b686611242 0x193c32c847d0caa 0x15bc32940c78002 0x2552063c65f018e) (w 0xddc0998727008e 0x17c40a282290c1a 0x116c09c814b06fa 0x1f8c000864f08ba)) (q (w 0x31e32a896d018e 0x4d21c3c34d10f1 0xdca1ddc139017e 0xd141bb43fd8652) (w 0x18961a785088a5b 0xf12313c393106d 0x22c418243c585f2 0x4ca41bc4db12c6)))))) (q (q (q (q (q (w 0x24861bd8879808e 0x23da122c245057d 0x12ac2a487e30a96 0x19842a3865b0cba) (w 0x8a422e48f78a7e 0x3a428a839906f2 0x14fc2a487e309b6 0x432780c711ee)) (q (w 0x14fc3f140c78caa 0x25b62a6865091ef 0x13342678345039d 0x252626d89771292) (w 0x197c4b6883d131e 0x193c06386550ca6 0x170c008496d8002 0x432686570b6a))) (q (q (w 0xe2c2304977877a 0x122c218843312ee 0x197c329896d0cba 0x21721c5c655018e) (w 0xe2c4a4887590ea 0x1954063856f085e 0x194c32f896d077a 0x23821c5c0010c9e)) (q (w 0xe2c41e89499292 0x31c2b780010c9e 0xe2e329865f0caa 0x193a1f9c2ff07e5) (w 0x19542b780011292 0x1f8c2a0883d018e 0x194c4b683dd0716 0x1d0a1c5c65f0caa)))) (q (q (q (w 0x25d407484b90732 0x183421784db0b06 0x172c1274949886a 0x198419184ab05ee) (w 0x151c29f80e90cb6 0x193432b89490cba 0xe2c28980010c9e 0x31c32984310866)) (q (w 0xa2c2d8424f8caa 0x93c2a488f68517 0x1752127c38b0caa 0xc4c1bc42f79062) (w 0xe2e1de83e08647 0x11642a686510776 0x8a432a824f018e 0x195412780010c9e))) (q (q (w 0x10ce07f812e8777 0xeee32983bb0cbd 0xeec329898f0cbd 0x23c0d589748777) (w 0x236402681210126 0x14fc48186608b97 0x31c12784590a96 0x19742a3865b0caa)) (q (w 0x1c9c4aa43bb8776 0x4e411485cb06c2 0xeec1d0814b0be2 0x10bc32984350c1a) (w 0x93c000864f018e 0x93c0a685d50caa 0x23241b940c78caa 0x93e06881308453))))) (q (q (q (q (w 0x31c20d89430be1 0x150425643bb8cc2 0x4327865912e2 0x31c20c840b018e) (w 0x3ee3bb80fa88b3 0x5642ea86ed0775 0x1e1422c865d08e2 0x432780c712e2)) (q (w 0xef419d86430cb2 0x1024193865106e6 0x193c4b8878501f6 0x15bc06386590002) (w 0xeee329865f08b2 0x139428484af0959 0x1e1420c888b0816 0x193c063865912e2))) (q (q (w 0x1ddc1f944598002 0x1164063865909f2 0x24da1ddc3bb12c6 0x116632f86530ade) (w 0x167437c83110451 0x15bc22c8651077a 0x197c3bb842f0ca6 0x25c43c283bb08da)) (q (w 0x31c000864f0cb2 0x133c044896e8453 0xca4286883d06f2 0x25cc26d84b10972) (w 0xeec236877708e6 0x31c32c89710f0a 0x8a6000864f0452 0x1984144854b0c91)))) (q (q (q (w 0x3a420d85f10832 0x151c32d84ab0abe 0x106433083ef0cba 0xeee063822901d2) (w 0x237222cc33b0855 0x14fc330883502b2 0x4e432e82290a96 0x25c43c283bb08e6)) (q (w 0x31c000864f0cb2 0x12b617c88368777 0x12b42398139030d 0x25cc25a86610f0a) (w 0xeec074865912e2 0x31c000864f0452 0x31e2e4865a8003 0x11fa0c3c5a90ca9))) (q (q (w 0x10643bb422981fa 0x15f21ddc47308e2 0x169c32e447f8ac6 0x31a27cc001095b) (w 0x194432f8509095e 0x222c20580e909ca 0x31e32c83ef0832 0x1ddc074c4b50e85)) (q (w 0x194c32c80c708da 0x1602063c1870c9e 0x168c33045cb8a6a 0x13e400080c70c87) (w 0x195e280857c818f 0x10ec41ac53710b9 0x31c3218659113e 0x31e000818709f2))))))))) (q (q (q (q (q (q (q (q (w 0x61e18283590a11 0x89227cc5a90001 0x15a42c381d902b2 0x13942868509035a) (w 0xe4423885a70cba 0x196420c888b0eee 0x13e432a80c70002 0x1972464c0010c86)) (q (w 0x19643bb85a701d2 0x195400088c908da 0x190e000864309f2 0x4321839d0959) (w 0x627c8655018e 0x1422063c3911115 0x12b6272857d0ad2 0x4d227cc0cb0269))) (q (q (w 0xe3c22f464380da 0x23761fc86509193 0x21b247bc1cb09a5 0x71c15e4903886a) (w 0x250e07f8790926f 0x1d724a4c1b703d1 0x19e24aac4eb09da 0x10d422f496d851a)) (q (w 0x25de0e482be92eb 0x199a4c7c04502d9 0x4044a1499186f2 0xfe422684609287) (w 0x26560e682be9327 0x175c21a81510c1d 0x17cc1fc8668932f 0xba24ccc0c301a6)))) (q (q (q (w 0x20ac0fd499b842a 0x267e10482e8933b 0x80e101820502e5 0xc12102c06f10a9) (w 0xafa4d0c441087a 0x269615e89a384a6 0xafc3c58253000d 0x7ec0ff81a3057a)) (q (w 0x340058790934f 0x10ec2c149a98ce2 0x13ac4aa89909357 0x26b61c185d69323) (w 0x258c33a832d1321 0x1c4d449af864e 0x20f4459885c9363 0x136c41b84af0ad2))) (q (q (w 0xc324d9c6710e86 0x20dc1f9877712b2 0x26bc33889b309b6 0x26ce277866692b3) (w 0x7da4dac49d03ed 0x26a410e850f034e 0x131c2648529047a 0xf1c29f887f09be)) (q (w 0x1ec182879107a2 0xdcc1bc8341068a 0x199c4ac89af0ce2 0x19cc278864909de) (w 0x160a11ec9590a8e 0x1fec4d844c785a6 0x16044b584c905aa 0x19c421a860f1162))))) (q (q (q (q (w 0x256633583d1079e 0x8f611e89910ce9 0xfca4b5c06703f9 0x19c437885470a82) (w 0x13ac33a84ef0ce6 0x262411e4991847a 0xc141e884eb0cea 0x264633889af1322)) (q (w 0xaf24d4c21f03f5 0xf444c449b78392 0x26bc11e8393060a 0x26264c886670ce2) (w 0x162c1f7895908b5 0xdec11e837d0b2e 0x255438a84ed0c92 0x199c33889890cea))) (q (q (w 0xef4486445b9322 0x220c23586690266 0x19ac33b845b0cda 0xdec17f833b0a8e) (w 0x13a44aa86730e2a 0x164433889890cea 0x2644333823d0b2e 0x116e28281fa847b)) (q (w 0x7ea38ac50703f9 0x34c3c8490d8432 0x127438a495981ae 0x1fec0cf81fe8e2b) (w 0x264612985809313 0x26124dcc4a503fd 0x165c11e830707de 0x20ec43f49bb8cd2)))) (q (q (q (w 0x19d4210839309ba 0x1086338867309d2 0x13844dec49f0999 0x8f44d784210682) (w 0x19dc4dd866a8843 0x19d24ddc23d07ce 0x151c33984e9106e 0x108621086711376)) (q (w 0x199c27785410ce5 0x151c4a849bb8842 0x199c27786731376 0x19c44de83870842) (w 0x13bc339823d135e 0x19d426d84210cce 0x8f6210866709d6 0x108608181530265))) (q (q (w 0x25da4d7c07d06f1 0x1c2439489bb814a 0x26fe2e48672937b 0x26f406d81c9134d) (w 0x1ca4338813301ce 0x7c1cd40e78e12 0x42c0518791134f 0x39e384872901ce)) (q (w 0x26ea4dec8af0845 0x39c03b875f0256 0x39e38482df0e52 0xae24ddc3831129) (w 0x1edc00382cf0476 0xee23dbc671085e 0xd2c235808d0a0a 0x26bc1bd84cf065a)))))) (q (q (q (q (q (w 0x1e440cd8023107a 0x21540ff810b0212 0x72403e8137026a 0x7fc0cd89be9383) (w 0x1e424dfc1c900ee 0xd1a4e1c10b0212 0x271626b84cf069e 0xafc038822f1296)) (q (w 0x199c4df89c3026e 0xfbc28983bd1382 0x19a4335859b0b2a 0x1ca438481c901ce) (w 0x1dc40781fe937f 0x11d429382bf1386 0x271e2a386730392 0x27140388047026d))) (q (q (w 0xc244e389c989ae 0x151c33981c90cce 0xdec3db8458938f 0x7fc3fd80f90046) (w 0x271c03e8989026e 0x7244df86770a8e 0x165411e866901ce 0x19ac38487290b36)) (q (w 0x7244e089c881cf 0x39c2a4847d07d2 0x39e33887290e12 0x11c21f4c6711361) (w 0xd344464459873e 0x1e5a3dbc37706f2 0x5a446c5410a9a 0x26c604780930356)))) (q (q (q (w 0x10041fc871f0cf1 0x2706252819e937f 0x271e090809f0245 0x25c0d983370069) (w 0x7640ee8582806b 0xcde0c981f6812f 0x272615e80a90571 0x26b24e5c1d90a19)) (q (w 0x1d76324875d00d6 0x47408f81df00a5 0x148c1e5853c83bf 0x148e0c481ea8797) (w 0xdca028c1db00a1 0x95c12449ad8732 0x29400c816e939b 0x5ec10c87da939f))) (q (q (w 0x274e14282a093a3 0xb9a4eac34b0761 0x166c2c689d7850a 0x9d415f49d9858e) (w 0x5ba4eec1ff13b7 0x71c4af49df814a 0x5b40b581fe93c3 0x166c2c6847893c7)) (q (w 0x2486039892093cb 0x279e06b80d30ed1 0x81c36283a10bbd 0x52c2fe49e98412) (w 0x27b606b813493d7 0x23124f7c13d13b1 0x51c38249f18282 0x27d6069813093e7))))) (q (q (q (q (w 0x17ba4fbc8330541 0x11224fcc5fb01a6 0x27ee2c0857f06b2 0x11e22dcc5b902e5) (w 0x12a424849fd8412 0x124e0c684928923 0x121424385090db1 0x2806100847893ff)) (q (w 0x134a501c20903d1 0x3443ab49499292 0x2406d4a0581aa 0x231430a40db8006) (w 0x281e2c68760918b 0x1b32504c18903cd 0xc4c42d4a0b831a 0x177c4e988bc90b7))) (q (q (w 0xfac09c815902ae 0x51c4f249d388a2 0x11cc21e878493cb 0x3243b44a0d88de) (w 0x1e142394a0f8186 0x283c1f580f1016e 0x1e142208470816f 0xfac05b8415119e)) (q (w 0x27943b985fc816f 0x1144455878907d6 0x283c09a4a1193a6 0x3044144a1380da) (w 0x28442ef8a13117a 0x20a64e984511156 0x2541bc81b3002d 0x22fc0368a130a1e)))) (q (q (q (w 0x81c10489e90bbe 0x114445588290402 0x1e43f5401793a6 0x27a610382e89053) (w 0x16342a2870b0d91 0x22f409c870b8b36 0x5642ef820702ae 0x1e1a508c45107d6)) (q (w 0x1eda4e9ca1113a6 0x1164508c473122a 0x284e1f5806d073e 0x284c50ac6fb0bbd) (w 0x16343c488ab13a6 0x22e42a086c9050e 0x166c2288017031a 0x185c05b85fc802f))) (q (q (w 0x177c00b8141028e 0x1e2445589d31426 0x1dcc1f5401788a2 0x4ca05bc7891156) (w 0x22e63b4810d00f2 0xfac3b880c70775 0x5e00b8786942f 0x344054852304f9)) (q (w 0x15c03c877f049e 0x22ac3bd85970b36 0x354068889a8a47 0x4d410385229433) (w 0x284c2ef80171432 0x1144455878913a6 0x9fc0a08850802f 0x22d403685df002e))))))) (q (q (q (q (q (q (w 0x1dfc07f86170f5e 0x22ac09a80790ef6 0x148e2288a190262 0x148c3b98a17053d) (w 0x5c455878907d6 0x4e40ac8a148a47 0x163400b827f0a46 0x5e22883eb0b36)) (q (w 0xfac1ce84b5124d 0x1dfe19483208a47 0xddc1e783270685 0xe741bc847308e2) (w 0x16344f8434387d6 0xc09987af116a 0x274c1a188bf0416 0x22ac228801700e6))) (q (q (w 0x26c444b43438f12 0xec1a185df073e 0xfac06e8133008e 0x22ac00b807308a2) (w 0x2dc2fe434393a6 0x2de4e984510686 0x185c1a1c1010265 0x5c03989d3016e)) (q (w 0xc8200bc4511156 0x32449080451372 0x1de40998135141e 0x114400b88bb0ef6) (w 0x2de45583eb072e 0x11406d87cb0641 0x4cc09a80031242 0xf4c42f8122912f)))) (q (q (q (w 0x22e4029843d08de 0x6dc0e481c1116a 0x225c3b4801f03fe 0x3e42c9859b016e) (w 0x22ec09a81330146 0xe7c3bd80170ef2 0x1e2422887850722 0x14e45583eb072e)) (q (w 0xde446c80210ed1 0x4d409980a300a6 0x5c3bd84510ef2 0x25dc45a40539156) (w 0x28643c3812513b2 0x1de41bc802113be 0x185c0ab88bd0ef6 0x4e422883eb02a6))) (q (q (w 0x22ac00b88bb00a6 0x1ebc011839a816f 0x143a2c9c13706f2 0x22fc36484a50a46) (w 0x80410a828d03fa 0x166c2c689f105ce 0x55c45e85df0272 0x185c45a82c706f2)) (q (w 0x5642c9810d000a 0xfac02981531156 0x11443bc80b7026e 0x2de00b88bb0ef6) (w 0x4dc0ff827b01b5 0xddc05b80470092 0x5c45d877b0ef2 0x14c0ab84511156))))) (q (q (q (q (w 0x1c2c335401787d6 0x55c45e813913ca 0x5c1ce88bf042a 0x11440ac85df1156) (w 0x142200bc3eb00a6 0xd3c26b4053896a 0x282c33640b7899e 0x148e2d2895c894b)) (q (w 0x133a2c9c1030261 0x1c2e6470b89be 0x18b23bcc6db0016 0x1dee342800b000e) (w 0x217e06480770269 0x1c0b6816b03ed 0xfc49648978016 0x6f445ac1fb03ee))) (q (q (w 0x230e1de88c29173 0xaf40de89c91171 0x343bd48b9837a 0x24b608582bc924f) (w 0x225a4d8c9c91169 0x26c415e4897801a 0x274e0a082ec9363 0x14f21e4c3c90785)) (q (w 0x160c4ecc57f07aa 0x282e13982b893cb 0x1e2a50ac2191169 0x42409b4a1780ee) (w 0x1dc0bc4a1b8186 0xef428c4a1d80e2 0x287e1c1845e8a33 0x2712510c3090929)))) (q (q (q (w 0x96415c4a2390ae 0x6a40d281f6944b 0x138c4ec8960944f 0x55449c49d985a2) (w 0x1cbe1c1872e9453 0x25a2461c5951185 0x21a429e4a2b85a2 0x25f64be857c90d3)) (q (w 0xd9a516c1c103fd 0x1a0c33e83090706 0x166433f86870bb2 0x118c36c4a2f8b36) (w 0xfdc3c6850b085e 0x121c36f85e30d96 0x7c400685af090a 0x1f451782bf037a))) (q (q (w 0x4c409c854f0aa2 0xafa231c13700ae 0x1cb448f87f503aa 0x4c40aa815708c6) (w 0xa3c16f82db04e6 0x2742231c293052e 0x138c26747f589ce 0x4da518c1c1145f)) (q (w 0x1e2c15e4a3380ee 0x1cbc3b54a35837a 0x154409c81570eae 0x18c431e800f0262) (w 0x1dc038806b0fb2 0xb7c2cd858f026e 0x14ba397c463052e 0x4e42a8859b0b1e)))))) (q (q (q (q (q (w 0x193c0ab86550706 0x4c40aa85d50fb2 0x1cbc16f8463052e 0x163c4ba4463826e) (w 0xb7416f875d0b36 0x4e40a7860f0cd6 0xb742318131026e 0x14bc1ed866c8a5f)) (q (w 0x4ca1edc2dd08c6 0x32406180e50ebe 0xb7416f83db0196 0x118e1288a2487b7) (w 0xb6c33181c90e11 0x118c331452f85ba 0x1cbe29782dd05b6 0x28960d481a503e9))) (q (q (w 0xfa450a88c90ce9 0x10d4297872f144a 0x4e40ab85d70f76 0x19ac307885f1452) (w 0x42408180c900ee 0x163c38486631386 0xf6c16e82db0b36 0xe0c1c786a68a5f)) (q (w 0x1eee0cb81fe8e5f 0x4243b548c98a5e 0x4d250ac6830216 0x214c2ec4a2582ae) (w 0x163c34686890d0e 0xae4429c2db0b32 0x9bc0cc8a25142a 0x1e2c1008219042e)))) (q (q (q (w 0xb6c46481fb03fe 0x14bc065829707b6 0x60c26f87da84df 0x1c40c18a2289bf) (w 0x9be137852f00fa 0x60c464c0791445 0x42408587d50a5e 0x9bc16f83db0e5a)) (q (w 0x163c2a888e8946f 0x194c21a82970b36 0x32c5128655028a 0x1cb4081860d0a5e) (w 0x9bc51b82df07b6 0x424342800c84df 0x230e21a88c291d3 0x186c36586c10db6))) (q (q (w 0x1dc003854b144a 0x28de16f891f0196 0x1ac10089d3001d 0xae40ff88970582) (w 0x18ec0b7816b0c16 0x40c2a885af146e 0x247c474877b0216 0xb6c13f858f04de)) (q (w 0xa3c1ed80f905be 0x28da137c52f0526 0x16bc0b6877b0206 0x11407c82db11d2) (w 0x152c43487408c77 0xa4c31d81d703aa 0xf6c297828f052e 0x9be297855104de))))) (q (q (q (q (w 0x235214bc89f0a1d 0x1a221edc59b0b1e 0x136c285452f91ae 0x1dee02288088c77) (w 0x48a46ac0ff13e9 0x23a6220847106ae 0x27d2394c5510e51 0x1c400749d38212)) (q (w 0xa7a4fac07700d6 0xafa14fc26f0a86 0x163c47941f383e6 0x154414f48f38b36) (w 0x1dc16e875e853f 0xb7c48f4a3783c6 0x277c03f8136923f 0x4cc02082bc9473))) (q (q (w 0xb843284a3b8216 0x273c15d4a3d8cd2 0x14c42bf4a3f8266 0x290e02e83669483) (w 0x3b251dca3b147d 0x32401480f51022 0x204616782b88053 0x4ca315c0710c55)) (q (w 0xafa315c62b1386 0x6940fe4a3f82de 0x1c2451b8132948b 0x29260e489c4948f) (w 0x4d2525c2dd0ce5 0x1c244e189a7934e 0x291c3848a3705ba 0x291e0848976946f)))) (q (q (q (w 0x4244898709146e 0x66c0fe4913946e 0x293620e846e946f 0x293e1d283ab0609) (w 0x294600c801f03f9 0x1c2a4bfc3d512fd 0x3441e8a538382 0x13fa11bc243046e)) (q (w 0xbe41db424389da 0xbfc1d843b5876a 0x13fe0d4850a876f 0x224e27882091125) (w 0x217252ac02f01dd 0x160a3bac4db0eea 0x142a4bfc57f12fe 0x15cc49244af895e))) (q (q (w 0x14e4167857e924b 0x296644f846c94af 0x136c2bf4835906a 0x29761de851e94b7) (w 0xc1252fc5a908f1 0x52c52f4a61875a 0x1f8e3f1865494bf 0x17d2531c26f01e1)) (q (w 0x1942532c68d07f6 0x15142a8866107f6 0x17ea533c6490be2 0x17ca534c5f30aa2) (w 0x1312535c67907f6 0xfec31e44c5865e 0xfec2ff4a6d8bde 0xfe43694a6f87ee)))))))) (q (q (q (q (q (q (q (w 0x17ea538ca6f0c12 0xeca539c6af0802 0x1aea53ac2fb05fe 0x2492538ca7114e6) (w 0xfe43684a77886a 0x233c3b14a798c0e 0x69c0fe4a7b85f2 0x34c09b4a7d835a)) (q (w 0x8fc0f9813694ff 0x42c09b41f381a2 0x4dc084816a9503 0x71c4ef4a819502) (w 0x19a2541c2bb057a 0x7244694a8585ba 0x19d41c08666950f 0xf601e80549513))) (q (q (w 0x90a545c1b709a5 0x220c2394a8d8b4a 0x2a4629d8304951f 0x2a4e163814505d1) (w 0x2a5606180c90f21 0x215a41dc4831075 0x120c23e48578906 0x5e1ee801688fb)) (q (w 0x26321e4c0ab0791 0xb74073498d80de 0x281606c8a0481cf 0x22324e0c0231381) (w 0x29bc539488d8a9e 0x29ce0658a9494df 0x26623bec77d07d5 0x342e9499981a2)))) (q (q (q (w 0x2a561cc80528ba7 0x28a254bc4510715 0x60c3fa4a298192 0x24360e0890c8feb) (w 0x1e3a2e4c4530b91 0x6044ec478f8b4a 0x224e2cf889293b3 0x1eda475c44d11d5)) (q (w 0xb744fe47b7879e 0x2a6616f8a0293fb 0xa226fc17b09bd 0x1684488402982fa) (w 0x2a6e228842c9223 0x11e254ec2df03d1 0x16842304a9f85ba 0x297e16e8a5e9543))) (q (q (w 0x2472551c2df0e39 0x168c4684aa58b46 0x2a9e225845c91a3 0x2612323c44d0c8d) (w 0x113c3c7445188a2 0x148e22785228f1f 0x27824c2c18313a1 0x169c4fe49d18012)) (q (w 0x27f62768a9893c3 0x24ea014c0050051 0x52c488493b85f2 0x2a662d38aa29223) (w 0x113418483831485 0x1284293883c889b 0x249e34289269487 0x248a47ec4e911f9))))) (q (q (q (q (w 0x151426149238006 0x2aa626d850c9547 0x23c2555c34b068d 0x2ab62418301090e) (w 0x2abe24284870a15 0x7840ea84111309 0x6640c787da83c3 0x2ac607f824e8823)) (q (w 0x2252559c0490b59 0xcec54d4ab58702 0x2ae602288b4956f 0x18f4317873d0b8d) (w 0xf6e1ed85ea9577 0xd0a47ac59b11e9 0x32c0984abd80e2 0x133402481ce957f))) (q (q (w 0x1e442d4ac1899e 0x34406a89e29587 0x1a82563c135158b 0x2a6a564c5e1070a) (w 0x2b2e2ca8a9b877a 0x208a39bc06b0e6d 0x72c5634acd80f6 0x12ac3754ac783e2)) (q (w 0x344f14acf8dc6 0x65c06a827c95a3 0x2c006863c95a7 0x16b256ac6df000e) (w 0x2b660018ad7868a 0x1aba56dc0d1026d 0x1b4456ec6bd152e 0x2b8618386f695bf)))) (q (q (q (w 0x2b143d4c0490f51 0xdce1f3837295c7 0xf9e286836d0999 0x160a572c0a30575) (w 0x55c3f14ae789ce 0x21a44c04ae994ce 0x11044414aeb89ce 0x2bbe1fd88f495db)) (q (w 0x5c2578c5450cc1 0x120c003800b001a 0x2bd611a85d295e7 0x1aa257bc00d02d5) (w 0x15b257cc5e9070a 0x29ac3344afb8952 0x130419783fc94d7 0xff62358986865f))) (q (q (w 0x117a235c1c91361 0x19c0ff4afd828a 0x2bfe538845c80cf 0x14f2580c54f1079) (w 0xfec54b453d8a8a 0x2c1605182be9607 0xdda583c8470735 0x1172584c0410092)) (q (w 0x119c2b64b0b87ee 0xa243f444678af2 0x2c3616782ba8fd3 0x2c3e16d89130be9) (w 0x17c4534854313ed 0x4e40ac85cf135e 0x1ddc18784090ee2 0xfac3008017117a)))))) (q (q (q (q (q (w 0x22941f586010ede 0xf7406b89f88edf 0x2c00685ee93ef 0x27e630080070c02) (w 0x2c46006800702d9 0x3400580070c61 0xb6c1564b138d46 0x2c563968000855b)) (q (w 0x1fb258bc5c90d0d 0x17435447ed8ae2 0x2c6e2d0859c9633 0x2c00680070ed5) (w 0x50c09f85ce963b 0x1ff616d87fc963f 0x2c72590c00b001d 0x1c2e34b1d8d96))) (q (q (w 0x2c8e36a800b001a 0x1b923bcc00d0ef1 0x1672592c679031a 0xe842874b2787d6) (w 0x2cae16d82aa9653 0xb92596c14105cd 0x7145174b2f8412 0x2cc60c687e8945f)) (q (w 0x1d0a448c3bd1121 0x21c0194b338c4e 0x6a411340878662 0x169c2d186e8966b) (w 0x23c0d58226966f 0x1ac4d44b398126 0xc2427783669353 0x1d260ab87489677)))) (q (q (q (w 0xc8e3c280790645 0x7f259ec5730855 0x1f409a4b3f8322 0x4043ab4b418196) (w 0x4ca5a2c85f1687 0x28ec0984b439686 0x6ea5a3c1031477 0xde0f381eb006e)) (q (w 0x79a0ddc3ff06fd 0x1e5417341b98372 0xdfe035842083d7 0x1d5a1ffc10306c1) (w 0x146c35c4b49820a 0x40c0a98a3a8a37 0x2d3607f87aa9697 0x4ca034c0690fd5))) (q (q (w 0x7043de4b4f80d6 0x2d4e0e581fa96a3 0x22825aac07503f5 0x1dc3ab4b578202) (w 0x7ae29f81ea96b3 0x16ba5adc2db05cd 0x16725aec21d0432 0xd042694b5f85b6)) (q (w 0x2d8e16d8b2696c3 0x11cc237843d149d 0x2d9e48d88cf16cb 0x11ca5b4c53f0f29) (w 0x2d3430a4b6b82ae 0x1d5c0a381410bf6 0x1ac03b80710bba 0x1143ab4b6d8272))))) (q (q (q (q (w 0x2dc6061843296df 0x2caa5b9c42f08d9 0x29445b74b7581f2 0x18525b7c0a303f6) (w 0x51c0a085fb168a 0x4e409a81330146 0x151c35a4b4596da 0xab25bcc4e916ef)) (q (w 0x29c42ae4b7b836e 0x22de45b8b2a96fb 0x26ba595c2db03d5 0x151c3eb8321073a) (w 0x1acc5bc86b714f6 0x17ea5bcc15710be 0x13a440249d793ae 0xb5c2d74b7f8d6e))) (q (q (w 0x12cc31d4b8185aa 0x160c4a6890e9707 0x138c5a84b8589ce 0x2e1435b84e90d6a) (w 0x2da41754b518d66 0x16a433f82db0402 0x2e1e26d894c970b 0x14cc3134b89921e)) (q (w 0x12cc48787d70afa 0x136c286850b129a 0x2dfe2898b7f0d66 0x21224e0c9c106f1) (w 0xb1c5954b8b8b46 0x15cc5af4b2b8c2a 0x2e3e16082e2971b 0x1ad4274863b0d6d)))) (q (q (q (w 0x16ba5c8c193034e 0xbaa2e5cb810b96 0x1e142364b938b4e 0x2e5e2d48a92972b) (w 0x172a5ccc5410d69 0xa5a5a8cb5116fe 0x86c2e54b9b896a 0x2dfc5c045cb842e)) (q (w 0x136c35b4b5196a2 0x1ae25bfc58309d6 0x19fc3348231170a 0x2d442ce4b858d5e) (w 0x19a411886b905b6 0x2de42ce4b518cfe 0x1ae416d8b51170a 0x19fc2b986690462))) (q (q (w 0x275c0a786ad0efa 0x2d46334867f05b6 0x1d5c5c080b1023d 0x7dc03b80711722) (w 0xaa407c81b703f6 0x15cc0a782db0556 0x19fc5a8895b0d5a 0x4cc06187588553)) (q (w 0xaa42ce42ab8262 0x53c35685730efa 0xb6c4eb867f05b6 0x11ba154c6690cfe) (w 0x256e06787598826 0x1abc35d86b702a6 0x1acc2d485a30b4e 0x2d45ba811e93af))))))) (q (q (q (q (q (q (w 0x17ec14282e496a3 0x16bc2b8823116a2 0x85c10d86b91702 0x275c16d82010b96) (w 0x172e09c8b450bba 0x2d0e5b8885f1685 0x4e45a285dd00d6 0x4ca5a8c9d70552)) (q (w 0x1abc39b8b6f96de 0x4e45a885fb0296 0x172c5a285dd00d6 0x19fc33489d70552) (w 0x53c03e8b428553 0x1c407f87568b97 0x53c42f8b430556 0x15cc4eb8b5e8557))) (q (q (w 0x53c356877d0cfe 0x1a7415482c116fe 0xb6c41745cb8b96 0x17ec14289d71687) (w 0x54c4de846e96a3 0x14cc35d8b7d137b 0x2dd62c0852b0a62 0x157435b852b10b9)) (q (w 0x6243fe4b7989d6 0x1a745bec07d03fa 0xa1435d8a7116f2 0x15043eb4b798bf6) (w 0x54c5bc8b7d16ff 0x17ec1428b750d72 0x172c15482c116a2 0x2df633f866913ae)))) (q (q (q (w 0x1ada5b7cb6f0269 0x13ac454846f106e 0x1f434e8b7f16f2 0x1ae43598b7d16de) (w 0xa1433f8b5116ea 0xaa416085cb0bf6 0x2c9a5bcc66913ae 0x2c9e2b882db02a6)) (q (w 0x4c409a80ff16b1 0x2d8e2b88b6296b3 0x2d6407f809d023d 0x2dbc03b80710eae) (w 0x2dd435c8b79164e 0x172c2fd828516a2 0xaa416089d70cd2 0xf4c09145cb8cfe))) (q (q (w 0x11bc2388a4f0116 0x293c1e885808247 0x52c357846f08e2 0x2d142ee82ab0bf6) (w 0xaa416085cb0272 0x27c42ee42a98d66 0x16a410081550b97 0x185433f81570d5e)) (q (w 0xb6c3f649d78552 0x19fc15488c48fdb 0x293435d48c58402 0x23142d485a30d5e) (w 0x105452748c593ae 0x1abc4ebc46f08e2 0x2d140a285dd149b 0x185435988c50272))))) (q (q (q (q (w 0x4f417148c58552 0x80446285fb050a 0x1854163866905b6 0x1d82462c67f0552) (w 0xaa45954b27842a 0x8c445b4b2b8cfe 0x19a459586b90ae2 0x19fc1548615058e)) (q (w 0x15dc2b0850a9657 0x158c52c457790ba 0x1adc2bb85810a6e 0x168c2d386af0d76) (w 0x15de46286b30b52 0x5142ee8a4d0bf5 0x2cac09c8b45027a 0xaa430a86b30aee))) (q (q (w 0x1d2406d810c8553 0x1cdc1d581330146 0xaa4359877702b2 0x2bf4357457780d6) (w 0x25341be877707d6 0x185421786b30a1a 0x20542b88710918b 0x29362aa82db102e)) (q (w 0x110c357814b1685 0x2e2257ec2ab0bf6 0x17ec1428afd0d66 0x19fc15486690556) (w 0x52c1f58afe95fb 0x2d8a57fc5fb0d5e 0x155440b881509d2 0xaac57e86b715fe)))) (q (q (q (w 0xaa4217867f0886 0xb6c54986ae8557 0x80433f82ab0c2a 0x2a4c2bb85ca9527) (w 0x19fc15586150402 0xb6c3fb86ae8b97 0x19fc1558615058e 0x2cb42ee47f78f2a)) (q (w 0xb6c3ca87f70aee 0x19fc1558615058e 0x1adc26d88c48fef 0x172c33f82a9149a) (w 0x231615583eb0fee 0x1acc5cd8b270d6d 0x177430a8141058e 0x23143bb843b0aee))) (q (q (w 0x1acc15585cb0fee 0xb8a155c2a90cfe 0xb1c10085fb050a 0x18545cd87490272) (w 0x10ec20c889f0ec6 0x1aec35b84430eee 0x16a42d185a70d5e 0x19fc16d86b30556)) (q (w 0x1ae2154c2a90cd2 0xd6418242ab8ae2 0x14422bbc50d0fbe 0x10741ac835b006a) (w 0xebc23984711116 0x81c35b85dd02b2 0xd635982010412 0x20121adc7fd0d71)))))) (q (q (q (q (q (w 0x7943fe45118462 0x11cc220888a8b97 0x16a45af47df88e2 0x1ab2462c4f10fef) (w 0xfac4628a4d8ae6 0xaa4328867f0d5e 0x19fc2a3835a9527 0x794172435b8cd2)) (q (w 0xb6c1ad859d05b6 0xfac15486510cfe 0x293435a86af0b52 0x79633f87951526) (w 0x189a1adc2db05c9 0x2e640f24afd8a6e 0x12c459941e59526 0x136c2c18445121e))) (q (q (w 0x13b427986b70d3a 0x231435a859d0d66 0xfac154865105b6 0x185416086af0b52) (w 0x293433f81e5058e 0x14cc2c041e58cfe 0x17741d78aa8918b 0x80410482070d6e)) (q (w 0x168c16d82e51527 0x17740af80ce95ff 0x1acc10482070d6e 0x1ae42c0853303ce) (w 0x13c416d8231054a 0x185422182c1031a 0x11c20f3caff058e 0x1c4a152c159075e)))) (q (q (q (w 0x14440f3c18d03ce 0x19440f286bb0f2a 0x144633f86690552 0x79435d879515fd) (w 0x2bfe33f82a90ca2 0x16cc0b485470a35 0x1ac4389818b02e6 0x160429586b50c66)) (q (w 0x160a0b4c44303ce 0x14440b4418b8886 0xb1416382c30c2a 0x19fc3ca8aff0582) (w 0x79415486510cd2 0x6345bb41698d76 0xb0e1e7857683cf 0x51c1dd83af0bb9))) (q (q (w 0xb1617186b30272 0x2e2171c53f02d1 0xd544e385870a72 0x107420988e906ae) (w 0x54c3ef846f1116 0xb0416386150886 0x1ddc23740b98d66 0x10740ab8a7b0a23)) (q (w 0x146c16285fa8a37 0x1acc1ad85a70d6e 0x2e4328803505b6 0x11bc22188b6806b) (w 0xa142fd841d02ae 0x1ae411880b9006a 0xaa4334867f05c6 0xd6a01ac16903ca))))) (q (q (q (q (w 0x19a205cca930b12 0x1ae4154865103ce 0x5a633f80350ae2 0x5a405c82a70e25) (w 0xd433486bb0f2a 0xaa432881e50cfe 0x19fc01a8571102e 0x74c0ee84d2806b)) (q (w 0x5a61d38a608173 0x79611182210b5d 0x24a0f3c07d13a9 0x8640f04093809e) (w 0xa3c14985af15d6 0x97412c857e83c3 0x29c438c88d0854f 0x1abc2d486bb0bf6))) (q (q (w 0x25344bf42a987d6 0x78415442c58a1a 0xd433f82db0a96 0x8dc088810c83c3) (w 0x7c43ba827d026e 0x2b1c10e8b5d03de 0x72c502854f0d66 0x1ac0f34237806a)) (q (w 0x18ec3ed894d14fa 0x212c26682371552 0x215c2a786b309b6 0x78635b81e1006a) (w 0x7860f085450069 0x1ad42b884e90fed 0x99433f854f1036 0x78401a86af07d6)))) (w 0x293458d41e18ca2 0x1abc1f5867f05b6 0x1aec0f086b509e2 0x3c3)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,807167736690852362737047683144),(11,778327),(14,8486466158589753508040),(20,6789163015433541066887),(26,117660227911766),(27,737845511161783546451987890214),(30,918845935957803149),(40,797222905616375946),(41,1121528814205796553),(51,788223404419457159),(52,1040445877024596103),(67,941344690694856838),(73,62870636653085369849487502),(75,14765400237),(80,116560246309013),(91,15168282794),(92,13557440685),(99,9187505493132019638479),(103,8892357587952868163744),(109,963870386017198219),(113,66498926686394856932319372),(115,14564114495),(116,136905372598473),(117,851278747542053002),(125,9150675057029188059336),(145,564568668108900894724743995537),(179,37178785752499914044407826),(180,1085492868750647441),(181,91819019944070),(182,94018043199622),(183,98416089710726),(184,124804368777350),(185,14315123789751604543522),(186,92918531571846),(187,95117554827398),(188,99515601338502),(195,72846340947973834312122568),(197,129757473112221),(206,819750800968704134),(207,1035927981128999046),(208,1121528814205984976),(220,33247747701406211737231398),(221,38690090776634817505730592),(223,792729753295634571),(231,837765199746654346),(239,544755278406032920444406988938),(240,74961887327304891983642656),(242,8892294512816187121750),(245,601703543339235547127562600480),(246,33249260347934903093248014),(249,6899906538517656977555),(257,14315123789751940145186),(258,932347939015483537),(276,4243165518152532975645),(277,131953275027600),(281,15838961803),(286,119309226336310),(289,4722875446807511826479),(290,1094477525197996179),(291,38689795687284131098124336),(292,1089971177462849682),(293,1089973376486105234),(294,8154037394664548139040),(295,100616052621459),(304,1117025764334338260),(311,12416393279),(325,123617129618052972596756514),(331,8892375604000980631728),(335,14429921343),(336,427872754080153617),(338,132506252443793),(339,15839207605),(341,1089988765822926907),(342,549472143847800858),(353,8892357585753643548848),(354,1085497267870728368),(379,430846659170219523820350717984),(389,534854176828936409132123234440),(390,1117025213773193430),(401,8412728724089839624327),(407,8855486620551492485288),(411,1040428282691272873),(414,544969643799281696),(415,549501284328915006),(417,87971467477131),(432,113809990828177),(433,544969643799085081),(441,977399330599723210),(447,1013412732240896145),(451,1026942225639629000),(453,4243174525351855054870),(458,1026937277300465809),(461,102816082608270),(474,1080987069898670224),(475,8265100726655300206736),(477,1121521666642018464),(482,1035945575999725773),(484,133055739748507),(485,136355885244596),(491,121508115734677),(493,614061785242710218238216101920),(499,8892393617298770231439),(500,819754099772031030),(501,1835103),(505,1117025764669882573),(510,69521536640073127620591777),(511,113812004118673),(514,1121521666105204940),(515,932339692342608022),(519,1121521666105114777),(520,614091105974070521880817033383),(528,123707608768654),(530,103366643785882),(537,720662262109593742),(550,33249260505578484384784401),(552,517963990832963654),(556,1013430876330262673),(557,8892398111550401233038),(561,102816753819818),(563,75264192573692292235722913),(565,103366643810479),(571,11745411211),(572,4722645736286333435929),(574,1859799),(575,136905037152473),(576,133606502326460),(583,4058752127208774099023),(584,1049399193229869094),(585,4058752127206894788655),(593,133056142303399),(594,8486511180284925698087),(598,9187564037178396377293),(599,1121528814205984944),(606,1121520017039089872),(607,1117024664621465768),(608,1080992019110232232),(609,1117020816129196200),(610,1117024664621293736),(611,129757137559709),(623,1117025214175510701),(636,100616052613262),(639,1085497268139139241),(648,1026944424595751072),(650,132506990485703),(652,4501528034770401583191),(657,508960090113040416),(662,114363101986955),(663,594267438372170602137740836889),(670,1103514963841310900),(684,16174883015),(713,102815075901590),(725,14351864145614343323654),(726,8486466158039661658246),(727,963869287847886934),(728,15089887040847405711394),(730,14315123807345938333762),(731,96218006110347),(732,11031603344631304355874),(733,1876156),(734,136353267253343),(735,544999334170386520),(736,15052993570294320398402),(737,3187015),(738,80273610948675),(739,1035908187906162790),(740,4243215057748501389391),(741,34760712756848120325087279),(742,1089951383434608754),(745,1026919683100868776),(759,684627416971264024),(773,702641815480746012),(786,1085495067505434827),(787,1085492868750647503),(789,463044587274605774300076523574),(790,837749804301860922),(791,1080944184179867760),(792,927821796849270862),(794,7896048721899956518998),(795,33249260347934903160397838),(796,123153356161078),(797,16175136944),(798,1116972981198831736),(800,1085489020191482032),(801,113810192122001),(803,436896998114123801),(811,1099010815867715793),(886,95667176218673),(887,126457662546031),(888,125359158403281),(889,113813010628689),(890,113813011112078),(891,436897548205604886),(892,131956831797359),(893,4722645736836022140945),(894,4058747620858488348719),(895,9150621011627119288416),(896,9150621011629736509529),(897,9150666047626010296409),(898,508958988453543953),(899,4722884457306241327166),(900,12215238719),(901,132506319167658),(902,4722861930511809888315),(903,8855473062466563088465),(904,4722915984153504366654),(906,8892380109248801398926),(907,33249260347934903160397866),(909,1094478076094898346),(910,4722875423716157022240),(911,16710811702),(912,1080949679992873053),(913,87971467518094),(914,1080949679992578107),(915,113810192146567),(916,14429929535),(917,4243030392569445408790),(918,12483674175),(919,1080977166776803345),(920,316949224232560298457716695088),(921,2454451369739769748374696164196384),(922,1094477525801844870),(923,123706803404945),(924,118209782169742),(925,4464621033075656671270),(926,4722911480553876947000),(927,596757225119620152176533700742),(928,16375980203),(929,16175136976),(930,1085497268139466959),(931,16175087818),(932,123709018415257),(933,1085491219751624864),(934,118208238657678),(935,5276264235128024588330),(936,1103448986633388114),(937,720660613042978870),(938,113811198836890),(939,963850593868234838),(940,1121520017039073440),(941,1013428123927216264),(942,6715258910908740976686),(943,6715272446999947296814),(944,576493741612072992),(945,1085491219751575712),(946,123157785616442),(947,15033442394),(948,80273610948698),(949,1008886590141939808),(950,837755852756664378),(951,121506236194840),(952,1026944424595808416),(953,1026944423991443609),(954,16175038645),(955,125359426871496),(956,8929251051358054056050),(957,69519950030899164897984651),(958,963858291455942747),(959,1049465171377447046),(960,15839494325),(961,130303873360014),(962,1026944424327389391),(963,117659958763574),(964,15369683039),(965,103915594293390),(966,1876188),(967,508960090381475872),(968,819735405792378934),(969,1117010361103884343),(970,1117010367546572857),(971,9150593984536427307062),(972,4722645738485893562397),(973,1117015865104793657),(974,113811198787734),(975,113810192154763),(976,113812004143243),(977,8301854576272678174774),(978,113811266068650),(979,78624410157102),(980,7490202348875288789131),(981,87971266240659),(982,102815075868819),(983,102814740168794),(984,102816149790886),(985,96217603424395),(986,102816082477195),(987,8412710712440176369806),(988,129755929600175),(989,824254950485901447),(990,133606502359210),(991,1085492869623161041),(992,36876480672772091640733722),(993,136353804197974),(994,8302030243598126940214),(995,16644833409),(996,564568667813843078033297686688),(997,1040432130981970062),(998,1089997560506671187),(999,1035930179346415677),(1000,1089973374874959933),(1001,842269348726947979),(1002,783706608773414958),(1003,1035945575864721494),(1004,113809252540462),(1005,74962293209726508034556072),(1006,846779546565255338),(1007,9187505493131415257245),(1008,74962293182703809416765640),(1009,9150593984535890436142),(1010,13557538989),(1011,4501523521823851372599),(1012,4464503913093844484121),(1013,1040445877024571527),(1014,517946946456313882),(1015,38690090848701209583083600),(1016,118208037339289),(1017,136351858475181),(1018,1117025214175502509),(1020,833263249520951440),(1021,96218677321870),(1022,517946396499173414),(1023,968387732895285383),(1024,87971467542675),(1025,3468402267055859392541),(1026,7651246166),(1027,102816753819802),(1028,8486322025257252348046),(1029,927821796849270879),(1030,842258352066740240),(1031,752161617823416390),(1032,102816485359786),(1033,977373487780929670),(1034,8053899350),(1035,16711041110),(1036,8053997654),(1037,7651115062),(1038,4058562945234340290574),(1039,806178421851078678),(1040,38689795687284131097870353),(1041,936862532081139847),(1042,36573806500493921026777110),(1043,279253416017076246),(1044,127007553347719),(1045,797207506949996576),(1046,851250702478409760),(1047,797207506949963808),(1048,4169401061505165950993),(1049,136349642858551),(1050,9187564041576979857624),(1051,132506453745868),(1052,8744333213820420489264),(1053,2040035),(1054,16242229475),(1055,113810192121991),(1056,124256223715467),(1057,15167873163),(1058,72846488503903778604712080),(1059,15167774859),(1060,4722911452513108885536),(1061,16175087786),(1062,66495642990271411838713888),(1063,9150675061427435962580),(1064,427874403951575069),(1065,614090803521065516708879917104),(1066,102816149790862),(1067,1859767),(1068,657603620183785518),(1069,1085481323139809415),(1070,16376537308),(1071,96218006102151),(1072,14764843069),(1073,1085497268072218825),(1074,851250702478344224),(1075,67707483553111964004827279),(1076,9150688575525389566132),(1077,1085491220020134095),(1078,436900847076180000),(1079,131953073455153),(1080,131951059410991),(1081,4464621029226829250616),(1082,8892353081597884260434),(1083,113810661916807),(1084,111611168800907),(1085,114363102478511),(1086,1026944424595816648),(1087,74962293209726508034818248),(1088,1103505618529591456),(1089,1026944424662982860),(1090,851282596235452572),(1091,123709823778973),(1092,1085497267669557424),(1093,1121521666642092236),(1094,127008626122806),(1095,941366134929834134),(1096,36876517660835281210138679),(1097,544997684567400495),(1098,4722803380417381130272),(1099,8412526042313250930856),(1100,113813011087535),(1101,963850593868234847),(1102,15369617503),(1103,1085492869623087313),(1104,87971266175115),(1105,113261912252470),(1106,113259898986520),(1107,123709555318944),(1108,9150598488137598763160),(1109,14362984543),(1110,1094477526070542490),(1111,123709823721632),(1112,15839469781),(1113,129757540491469),(1114,792729753094414482),(1116,846779546095444141),(1117,117659421892654),(1118,117657945497624),(1119,131955757547615),(1120,123705394077835),(1121,34760196392146287500435482),(1122,133605428469948),(1123,67623992098848),(1124,8412539549811450396807),(1125,123707608735891),(1126,1103510010401333336),(1127,1026944424662892697),(1128,72845455022300008533983257),(1129,134702725243050),(1130,118208238690451),(1131,4464621029226963206169),(1132,114363102093451),(1133,4722915973706533027887),(1134,7895990143215137570841),(1135,576527279736946713),(1136,72544035462848368970809406),(1137,15168299213),(1138,114363102445713),(1139,84122707042446),(1141,436896997308817433),(1142,693638465322098827),(1143,123709823844505),(1144,129757540368588),(1145,3579078226248483471389),(1146,3800425643785434161174),(1147,129755929501835),(1148,10738679823),(1149,57128644842754463595454510),(1150,544997684231815238),(1151,1094504467327066318),(1152,113809789468811),(1153,3579091738698310746141),(1154,10335993889),(1155,134156258123989),(1156,68009973379526243141140614),(1157,133606502310101),(1158,132502896615566),(1159,125359158263965),(1160,544988885387018265),(1161,102816552321087),(1162,123709354016928),(1163,103366643826845),(1164,66498742218954119836795020),(1165,123708816728209),(1166,72846488431803294082859040),(1167,810743601982406719),(1168,113812742340747),(1169,102265051635847),(1170,3468402267056396263453),(1171,837768498281513018),(1172,69521130771167260804972683),(1173,1090003616613032137),(1174,103366643761291),(1175,1089975025887764626),(1176,824254399454986286),(1177,72541969292404120653070368),(1178,9003001970261188083744),(1179,846779546028163211),(1180,87970997739655),(1181,1090003614935138505),(1182,123709487784078),(1183,4464621024824554364945),(1184,8892375604000980631757),(1185,819741454247182390),(1186,66498779342109899158388768),(1187,132506721845421),(1188,71334076337298947059343374),(1189,1022384193340588082),(1190,132506990485680),(1191,129757137477805),(1192,1117025764334338265),(1193,1008927826257715356),(1194,819733754847027254),(1195,73146911988722182323912850),(1196,968373985577353270),(1197,9187564041576979857568),(1198,38689795628729638756933664),(1199,8929066404872709161106),(1200,14765482157),(1201,16175014089),(1202,136903963140277),(1203,132506252288160),(1204,8929070911221921120426),(1205,792729752825897095),(1206,1116992766971658265),(1207,797232803033186448),(1208,1013427025824710702),(1209,1085495068847775956),(1210,38689205319406831364472861),(1211,102816284008602),(1212,436900847076179993),(1213,8892393620597372199057),(1214,16376365229),(1215,1062974870412394684),(1216,134156593365165),(1217,113810192154769),(1218,9150670557827942441133),(1219,8486479672687237652682),(1220,8486322025257252274310),(1221,1026937277166215368),(1222,932325396946477102),(1223,94018647244934),(1224,134155184021683),(1225,4722803379867624931353),(1226,102816283836555),(1227,55012065080957659177730064),(1228,680124364347875382),(1229,4722875423716425334801),(1230,52896777140706607632973856),(1231,4722875423716425457696),(1232,1026944424931295389),(1233,851283146058317978),(1234,102816485294234),(1235,842269348324294791),(1236,132502896590993),(1237,129757473317052),(1238,1085481323207401670),(1239,114363102445743),(1240,846779546095444138),(1241,927841586246377526),(1242,1049465718582927530),(1243,103366643802266),(1244,1040440927074992270),(1245,4722803380417313636369),(1246,74961702841849758124056728),(1247,819708464468508697),(1248,7674777879852872949902),(1249,842273196279382070),(1250,124258639757450),(1252,103366643761299),(1253,1085497266528559277),(1254,1103514961828012178),(1255,98416425296010),(1256,8929066404873044705419),(1257,118210050654355),(1259,8412728728484731625617),(1260,136355683721389),(1261,6899906535768877908119),(1262,56524034363538295227605134),(1263,98416425255046),(1264,508936997617008665),(1265,788210208669253766),(1266,1117025764334076084),(1267,118207634554970),(1268,4722645739035045396497),(1269,83569394008097),(1270,118208238567559),(1271,427874403884441625),(1272,576493191117905937),(1273,508958988453486609),(1274,96217066496016),(1275,968357492902936600),(1276,810742502202212376),(1277,1099001468609331356),(1278,62125561430030),(1279,15369633904),(1280,6530723896934036406297),(1281,4169459590705384341518),(1282,100615448510550),(1283,427874953908846624),(1284,6161707950666083065898),(1285,846779546699489450),(1286,8412728726288862544029),(1287,84122774093914),(1288,68917073748276913007493262),(1289,1026934525232554079),(1290,1008891537675518010),(1291,103915594293383),(1292,963870935705796703),(1293,102814606057614),(1294,99517547561103),(1295,38689205319407381053177873),(1296,4058747620859629396006),(1297,1026933977020448906),(1298,123705327009934),(1299,101716571013289),(1300,10268844167),(1301,8929066404873380405418),(1302,96218878623886),(1303,15168135341),(1304,15168037037),(1305,96217603424391),(1306,842269349196808334),(1307,1040428282691043463),(1308,62266284428242797739458694),(1309,103366643679386),(1310,963870387493060671),(1311,6899847980176219652230),(1312,136905507045564),(1313,15235178663),(1314,833262699832221838),(1315,102816284008595),(1316,1017926778034184330),(1317,126456051843135),(1319,1026944424327389329),(1320,96768768532615),(1321,132506319184045),(1322,65289410570967669760229521),(1323,136905036882101),(1324,8892357587952868196564),(1325,16376537276),(1326,4501523521824455581746),(1327,53330005327897),(1329,7969714099905612644415),(1330,9150422813659485626426),(1331,783709904019308590),(1332,83568655515672),(1333,9150548930945954291766),(1334,74959009283906837427200087),(1335,1008923974476701785),(1336,1117015867252736089),(1337,84122774093878),(1338,1080981022584717456),(1339,3579091738697908314141),(1340,8929233021562488823895),(1341,8892357587951592669337),(1342,128104850071694),(1343,118207835955342),(1344,842264949606695046),(1345,6936818041062713122950),(1346,117659958689855),(1347,134702725243055),(1348,8855364996965891448886),(1349,15839346731),(1350,4169432588351288246319),(1351,8412728725739174199456),(1352,1103507266723184821),(1354,1121528814205788361),(1355,517963990832963606),(1356,62126165450784),(1357,4501523517975896342554),(1358,495422350444281870),(1359,576490992094674969),(1360,4464548966684519170080),(1361,1049465170437791912),(1362,72846488431799445792161824),(1363,4722803382617142657056),(1364,16174940336),(1365,114912791191690),(1366,1876174),(1367,16175112368),(1368,100616052646035),(1369,69521130766643865874161798),(1370,4722875442959758254112),(1371,7489927583114235363354),(1372,792729752087707787),(1373,5030631862443092946351995080081464),(1374,96218006134923),(1375,100616052621465),(1376,1062973769357050028),(1377,132505044328583),(1378,824254949210833034),(1380,8265069165717538734161),(1381,4243161012353009967130),(1382,936862533691826311),(1383,9150675058121249792105),(1384,564555066033151200969620537478),(1385,828762948696924295),(1386,1116991675178483832),(1387,8486466158035635101830),(1388,1035945575932084363),(1389,100615649910926),(1390,8265105178570498179094),(1391,8929233055646141317142),(1392,896269658066968598),(1393,914331341415440526),(1394,846779546229465235),(1395,132505916637357),(1396,74961296806285408341508142),(1397,9150675064173530349741),(1398,8412728729038313152669),(1399,36573806464478319221088278),(1400,100616991866926),(1401,124806650757288),(1402,8412557571359201657000),(1403,68915413320611904489603206),(1404,8929151952371149840465),(1405,1121530462130864233),(1406,9187582063122516156623),(1408,16242204855),(1409,4464630029828476837910),(1410,842270998262898835),(1411,1017916331868340363),(1412,114363102224523),(1413,38690090776634818378260512),(1414,102816485359770),(1415,819743103312715800),(1416,8412526040113959207050),(1417,927840490828922958),(1418,102266259095598),(1419,569508637365048019613859307578),(1420,8929151935873978343439),(1421,4501550550019692281918),(1422,1008905284121591904),(1423,684626314707345437),(1424,564555065922452710034360025104),(1425,1035926881885814886),(1426,9150620988537844391975),(1427,4722875422616846598161),(1428,1085495067438088337),(1431,4722875423716425531439),(1432,36573806464468972835561497),(1434,1080965627274182828),(1435,16644964481),(1436,594274089419844137426158207116),(1437,3800452665383265624078),(1438,3468402267055859392538),(1439,792729753027199111),(1440,932345739924996249),(1442,963866533296349201),(1443,103366643679389),(1444,64684431138816591129526358),(1445,123707676123293),(1446,87971467567251),(1447,96218006110353),(1449,96768768458891),(1450,932341891634380939),(1451,87971467501707),(1453,576493741612138528),(1454,8892294512816187367510),(1455,576527829895462971),(1456,129756265291946),(1458,8412728726285708402833),(1459,8412728695499181465745),(1460,1094492369409720377),(1461,123709555343513),(1462,963866537121988641),(1464,720662262310920334),(1465,123709555343453),(1469,770182610516664346),(1473,132506654736553),(1475,16174882992),(1477,544969643463671840),(1478,576521231751929915),(1479,851214418191974432),(1481,508940846511816736),(1482,8412728728488490205391),(1483,436883252675215389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7860f0854f0069 0x7820f3c4d91125 0x90a0f0c0350a8a 0x8de35d86b50956) (w 0x4d4514803f0ead 0x32c1328ab10ea6 0x53430a85fb0bba 0x78409c81450296)) (q (w 0x1c420f0c6af006a 0x55c5a042a985b6 0x13841d942e39156 0x22bc5b3835b89b6) (w 0x5742c1877308e2 0xa3430a85fb0886 0x1d8417582c1058e 0x146e2d182db0d66))) (q (q (w 0x1f5c35b84db1111 0x8045af86b509d2 0x15cc0f0854f0a36 0x19fc35686bb0b46) (w 0x12e4182451b806a 0xd42a2851a8aef 0x16ce38386b88a37 0x54c4de88810b0d)) (q (w 0xb0416386150886 0x17ec14682e70c67 0x78433f82db05c6 0x1aec28d80350b1a) (w 0x1ac60ab877c85c7 0xe742868201140d 0x1ab435886331156 0x1c4e33f81e10a36)))) (q (q (q (w 0x1c4c35b8209140d 0x19fc35686b10c66 0xb8c328851b03c2 0x17740ac8a1285c7) (w 0x1acc26d86b70e0a 0x17ec14688ab05c6 0x78428d86ad0d62 0xb8e01a85450d76)) (q (w 0xe9428dc88b08dd 0x5844eb463388e2 0x1c660a385fa8e27 0x11bc06785dd082a) (w 0x1df609c86b3054a 0x1fde21e889f0fbd 0xea409e87490bf5 0x1df422187770c2a))) (q (q (w 0x1df617181e10d66 0x17ec080813d0c29 0x4d40998713140a 0x1acc5a28b6d0bba) (w 0x1c642ee48818272 0x11bc3598633083a 0x153c11b46338272 0x4e4238837d0b4e)) (q (w 0x1adc01a88810ca2 0x78417186330efa 0xd444086510412 0x1df435b82e303c2) (w 0x18ce1d58748846f 0x4f40a085fb0bba 0x8dc22187770c2a 0x78617181e10d66))))) (q (q (q (q (w 0x212211bc28705cd 0x2fc54b42e3840e 0x22062598b288efb 0x222617782f307c9) (w 0x28da45bc2071539 0xe242e048e980f6 0xbaa4dec3f507e2 0x1fea4e3c2830422)) (q (w 0xc2437e49d580ea 0x19e0e4806693af 0x179a503c07b03fd 0x1cbe39785db0702) (w 0x13cc51bc4f10d49 0x167446d8a36949b 0x231e14288c691b7 0xe8425b82230a1d))) (q (q (w 0x298610b81fa946f 0x25b42f94a93837a 0x714385496d9066 0x2b1e16f85f08e17) (w 0x2d8257fc00b1621 0x6dc40e4b1189c2 0x262e4c584cc903b 0x243c18284e50b05)) (q (w 0x18de27886369653 0x1142595c7070dd5 0xa1c38e4b2d860e 0x1de636d87789667) (w 0x1182123c209048d 0xb445734b418e5e 0x13cc27686a69687 0x17ac14385d696a3)))) (q (q (q (w 0xba4173820716b3 0x2d8e16f865496c3 0x196a5b6c2df0fa9 0x194c327865f0b92) (w 0x27c1ec80ba96df 0x2dde1a983b096eb 0x10de21c84370b81 0x1aba164c2c90b61)) (q (w 0xc2424944398b52 0x2b9e16b8ae68927 0x24a2d8c5b11379 0x10d431040938442) (w 0x41e0838b48937b 0x4822d9c5b30d59 0x2bd4586404f809e 0x6dc54e41218016))) (q (q (w 0x1c0068b209693 0x24e1d080929643 0x3da027c2d7009d 0xb5408f40338066) (w 0xb1c2e840b5816a 0x2de61f78a96823f 0x2202599c5a31665 0x5342e848818446)) (q (w 0x11343724b7d828a 0xa1c1fb855e889b 0x1940964b7f8b52 0xa1c355412d8192) (w 0xa1c56a4b818cce 0x343054b8587d2 0xba25c4c00b000e 0x4044764b9185be)))))) (q (q (q (q (q (w 0x1c006862e91db 0x5143094b998016 0x29761188a5c9737 0x68240fc81f0571) (w 0x74c57f4b9d89ca 0x13025d0c1ad173f 0x121c56044c182fa 0x2e960a586049747)) (q (w 0x2e9e2b785730d15 0x2e9c34085710d8d 0x17f42b985f49753 0x17f42b786069757) (w 0x19ac2b98662975b 0x2c0038768975f 0x2eb42ce4bb1801a 0x2e6636c8b989767))) (q (q (w 0x2ec25dac3090dc1 0x10043464bb18d82 0x2ee60888582976f 0x1742590c5e31641) (w 0x52658f85ed0292 0x180a58fcbb70be9 0x4fc30f4bb787f2 0x40c15e4bbb8c0a)) (q (w 0x17ac22686ba977b 0x2efe2a786f8889b 0x1b9a560c4db1581 0x73426b478f8f1e) (w 0x2c0038af69783 0x21fc17d826095ef 0x19f42b9869e9787 0x1a342978686978b)))) (q (q (q (w 0x2f1e12b824a8a5f 0x2f2637387070d89 0x1ada5c4c61b1711 0x1cba5e5c60507f2) (w 0x1e7a5e6c37d06f2 0xfe433f479f8202 0x17c43c4bcf8bea 0x2f4606a893890f3)) (q (w 0x4c2297c52f0be9 0x1743554bd38202 0x2c642f44bd58bd6 0x21e00980869633) (w 0x27da131c26316e9 0x115459d49f7819a 0x1ac635883ea88ab 0x2dc253bc44b14ed))) (q (q (w 0x5445ab4b3b829e 0x2506180894096af 0x6ea572c0a515c9 0xb7c37d41bb889e) (w 0x1bee16e89c6889f 0x1f6a4e3c4ef13ad 0x60457547db955e 0x7ce08481f293af)) (q (w 0x2d9a448c56f1121 0x13cc1234aeb82b6 0xb8e16f82e2848f 0x124a31bc2e10c6d) (w 0xb84599449389de 0x29762b78a5c9667 0x157239fcaaf0e7d 0xb7c1724b678b42))))) (q (q (q (q (w 0x212616e884896e3 0x11321c5c44b0715 0x112c4ba444d89e6 0xc8e17d832292eb) (w 0x29ea225c44b0e0d 0xb6c3954a7b85fa 0x6ee2d081ba8e57 0xb8a123c5a7048d)) (q (w 0xb6c5cb42e38b46 0x21262d1884896eb 0x1aaa161caaf0585 0xbec1db444d889a) (w 0x354068816c876f 0x177c21a85d0972f 0x75e0eb8afe97af 0x112417c835310fd))) (q (q (w 0x6142c1857f07aa 0x2f6e2a786e297b3 0x177a5eec54f0d99 0x11525efc5d90ae6) (w 0x2d5c3b54be180ba 0x2b3e567855e97c7 0x2f9623989150845 0x20fa5f3c8a90766)) (q (w 0x299433f4be981aa 0x29b65368aba94cb 0x2aee2378415019d 0x1a425f5c38508a9) (w 0x3f436148899112 0x8fc0b74bed8c3a 0x1764418868297df 0x1a0a5f8c2db0d12)))) (q (q (q (w 0x1a9a33fc67f07ee 0x1bbe37786e109de 0xaa43724bf38b3a 0x2fd634686e90553) (w 0x1a825fbcb5f0d19 0x1b0a5fcc6cd09de 0x1a1a5fdc6870ae6 0x1b325fec68909d2)) (q (w 0x2c725ffc6cf09d2 0x30062d78ad507ee 0x249e49385710ef1 0x300e34185710da1) (w 0x1b3a602c5710d11 0x301e37486b707ee 0x1bac604c5710d19 0xfdc155867e9817))) (q (q (w 0x1a32155cc031816 0x10d4364467f8cfe 0x6f60de8afe9817 0x303637484e90dc9) (w 0x2a62607c38108a9 0x18bc2f78c11851a 0x305614685ee9827 0xafa60bc109049d)) (q (w 0x42c09b8c1984f2 0x3a60dc1c700e2 0x7cc13e4c1d9062 0x27d20f9c23f01a2) (w 0x52c2f749f5829a 0x4e44fa81330216 0x17d260bc139182e 0x30545364c1f8296))))))) (q (q (q (q (q (q (w 0x30860a8824e94db 0x308e31784e90b8d 0x32c0f987b50c5d 0x27d409a4c2584de) (w 0x1f8a613c1390196 0x30a622b855105be 0x1eb2615c2df0cb9 0x1eb46134c2d82aa)) (q (w 0x1ac4734c2f8272 0x176410a88529863 0x309a429c0cb1862 0x15440f04c339562) (w 0x2b1a61bc3f7186b 0xb7c32d84ab11be 0x2db40858abe91bf 0xbda61ccc2d02aa))) (q (q (w 0x237c61c85d5029a 0x48217bcc2905be 0x171a46fc2bd05a2 0x30562f78c1511ae) (w 0x4c4169806b02c5 0x30e608482bb026e 0x306c60a823f01a2 0x30c460e4c1588ae)) (q (w 0x9bc06581f30f6a 0x1ed43ab4c15982a 0x29c413780cb03e6 0x30762a8845707ee) (w 0x305460bcc2f182d 0x14ba17bc2f7183a 0x14be16d85f5051a 0x14bc0658c3117e1)))) (q (q (q (w 0x14be17b872d08ae 0x214e16d8853163d 0x2afc61380ff0c21 0x14bc09c8c1f028a) (w 0xb6c17b872d10a6 0x58c10d81f485ef 0x4cc46f82d304ea 0x42c0388a83057e)) (q (w 0x1b64068862f038e 0x18bc11f8c3883eb 0x197461281f50f6a 0xb6c17b868905be) (w 0x1b409b41f588ae 0x237c0e1812085ef 0x14be26c85848243 0xa345d9465d9126))) (q (q (w 0x437c854b1532 0x112c371485383ea 0xb4c5a3444b8d86 0x5140a585ed1127) (w 0xafa429c8530272 0x8fc0b648df9692 0x19725a4c2bd0576 0x16fc22e852b085e)) (q (w 0x152c22588650002 0x7d437c80010412 0x1aa42b7869e8897 0x152c2a885b28b7f) (w 0x7d437c844b07ee 0x4e455f88528897 0x40c30545b38896 0x214e085865d8212))))) (q (q (q (q (w 0x112e22581450b66 0x7d437c854b1791 0x18c296444b8896 0xdf41c78bdf00c7) (w 0x18b42b987688b67 0x2f262a58ba89767 0x5dc0bc854b124d 0x2afc2f7492782ea)) (q (w 0x40406585ec97e3 0x23860fa88e0982b 0x307605180cb0bdd 0x112e2258bc911c1) (w 0x1c82470c28d089d 0x71c4ee4c2581fe 0x2b5e56b86ee93bb 0x133c0c784870241))) (q (q (w 0x90441e81c7160e 0xee2090c1c7057e 0x1bd402584e10116 0x134c03a81fb06ee) (w 0x12e37781cb068a 0x11841c085b31789 0x484025859d186e 0x22e22581f508ae)) (q (w 0x2b5a090c1f50b39 0x135a120c03f0aa2 0x114023854b107a 0x8fc15f408b8116) (w 0x152c3e645b38392 0x2ade55b85ac95af 0x1bbc617c0d10f39 0x118427b82ea9873)))) (q (q (q (w 0x48461c8c2289ef 0x1732090c08b0896 0x30e63b4856f0a96 0x249c0b7816d057d) (w 0x30ee2b8867c924f 0x48449385b31791 0x1672090c08b0896 0x2c2c35a49279846)) (q (w 0x1b0c30e84350aa2 0x22c49381050e22 0x2ada493c12103ea 0x1c3c352806f15ae) (w 0x3e43618aa112ba 0x1c4435a8121186e 0x1c3e0fa844b124e 0x1c3a27bc4f70b39))) (q (q (w 0x289c13e470f8aa2 0xb44243800d031e 0x7244e484cf059e 0x28c054854b107a) (w 0x4843878c391792 0x1672045c44b0116 0x2fc2025c4570096 0x4e402581218296)) (q (w 0x249e1698b488e1f 0x112c0fa824f0e1d 0x1672387c08b0272 0x309c53642418482) (w 0x204c076495d8896 0x63c035814901e2 0x27c558827d026a 0x9fc4ae80a90146)))))) (q (q (q (q (q (w 0x90409c83f70e7a 0x7d4225808b0e1e 0x514558861c9027 0x305c61a88130b8e) (w 0x22c38782410272 0x2f22120c1f50896 0x112c0458241182e 0x3443ce8bf28117)) (q (w 0x112c0fa804b0c5e 0x15cc362404b8116 0x4dc4ee82418d12 0x12c045844b00e2) (w 0x1e740358b408097 0x15440688c07026e 0x112c22b804b0c5e 0x2e4116404b8116))) (q (q (w 0x32c61888b50ff6 0x187c16389110c0a 0x11408581010d12 0x1c3e0048047007e) (w 0x4246128c3708b9 0x7d4025870f0c5e 0x23a025c08b0896 0xb1c48841f5805e)) (q (w 0x514619861e8e1f 0x22c0258139174a 0xb7c388404b8896 0x12c37286e90cc2) (w 0x112e2a586ea8117 0x2fc0658a710716 0x15443da87118d76 0x1b24045804b08ae)))) (q (q (q (w 0x1ac1ed48138096 0x1e7409b8a710d56 0x15440f980d104de 0x18f41edc59d08ae) (w 0x1ba437284e91026 0x12c5fa808b0096 0x204e03887388117 0x112e364856f0895)) (q (w 0x42c045c08b0096 0x2444154868c9223 0x18f2154c04b0dd2 0x22c02582a90212) (w 0x18f2045c04b17ea 0x22a154c1090216 0x18f2045c04b0896 0x188c2f58ab116ae))) (q (q (w 0x22c09c8145029a 0x734425404b8096 0x112e2a5883d0117 0x12a488c14f157d) (w 0x23ec22e444b8896 0x23ee6148b4905be 0x18724aec44b0b3a 0xfdc5538927086a)) (q (w 0x15444ae84f10d6a 0x23ee22588fb0002 0x25762d981c9147d 0x2f0a225c8fb0896) (w 0x2a84217837d09b6 0x154435683f708ba 0x112e22586c10096 0x23ee1fb85510d59))))) (q (q (q (q (w 0x1342225c54b0895 0xd1403a837708b6 0x1f84182445b8396 0x2174466874289a3) (w 0x1174550842f06fa 0x212c0ea89d68fc3 0xf9c0fe48cd9582 0x341a3821d031e)) (q (w 0x13343ba878d07e6 0xfdc3f043e789b6 0x112e025844b03c2 0x1f8617f839309a1) (w 0x1882225c5510895 0x7341fb89271206 0x20f45d3884b1036 0x12c2a5856f04ca))) (q (q (w 0x3145d649038896 0xf6419e80af051a 0x10bc42e82610796 0xb3c35683f710da) (w 0x2d242a8823f0582 0x212c26d81cd0ed2 0x3162ca883d1752 0xf2e42581d51581)) (q (w 0x112c481854b0189 0x24dc5a440c58096 0x112e12b899087b3 0x5b2481c2c70559) (w 0x2792493c84b1086 0x136c42582b317b2 0x20f44938105107a 0x416062804b08ae)))) (q (q (q (w 0x7841f383f70499 0x210c4c2855102da 0x31426d884b119a 0x316082804b107a) (w 0x416023803f0b59 0x312126c25905b1 0xdb41a340c58a96 0x5340a585ce87cf)) (q (w 0x4e406588a1124f 0x4e412781310242 0x197249bc0c50243 0x305232ec10b028a) (w 0xfc09a81450296 0x190c31849858272 0x52c2e4800f183a 0x171c3b485cd029a))) (q (q (w 0x261432e8139186e 0x17240368612930b 0x185c310861d0ba2 0x3fc09a8145029a) (w 0x4e44c283f70146 0x31432e8c35018a 0xe8403140c5926e 0x3162a580c4926f)) (q (w 0x2a5a4c2c1450c15 0x264605f80cb14e2 0x1aec2268073026e 0x1b24375855108ae) (w 0x152c06286610c7a 0x29c421a8978889b 0x55439c86230c12 0x1134450805f16ae)))))))) (q (q (q (q (q (q (q (w 0x31431e86c908ae 0x204c38887b2889b 0x1b2422b863d089a 0x2cac364444d818a) (w 0x1b9433084f105be 0xf6a388c54b018a 0x1bac2b78bf709de 0x152c06286e509de)) (q (w 0x11343888c2f0d56 0x48609080c50d92 0xf6e1f5815917a1 0x6f2226c1530269) (w 0x6f60fe81ff0352 0x2b0c1ce84db10fd 0xa342a78705117e 0x17745128139117a))) (q (q (w 0x1aec1ed8079107e 0xfac3c488ab1432 0xf6e00b85450006 0x1c4636184530d49) (w 0x25e636284530d4d 0x2e8a4eec4530bbd 0xf6a50cc4830306 0x1f44f143db8aa2)) (q (w 0x29b643e83ea947f 0xb9c382811f0bb1 0x9e415f81e0823f 0x4142d681370092) (w 0x9e6039801707b6 0x1bb40f0823f11bd 0x30bc02b806d1176 0x1bb600b8597026e)))) (q (q (q (w 0x22fc376810903c1 0x5c50283db0eae 0x47a13cc55104f2 0x22aa08fc59b0b1a) (w 0x134213cc2790aa2 0xe7420584030812 0x258c3f0883687b7 0x1f860e482248ddb)) (q (w 0x25cc42589d9035a 0x56421d81e11552 0x1514376874b10d6 0x1e2413c83eb073a) (w 0x15442a5883d002e 0x1214243850884f3 0x9e613c88aa8ddb 0x2ade33e84530d01))) (q (q (w 0x14b213cc55104f1 0x114c329452d80e6 0x27742ed4ad78c9e 0x184c229861693bb) (w 0x2c2e1038b9088a7 0x102c441835512a1 0x9e62a782789657 0x160a5a0c0bf0e55)) (q (w 0x1fba5a4c4cf0566 0x9fc57d47ef89b2 0x2e461a0888295f7 0x4e430f88510d11) (w 0x47e08f83eb02a6 0x173a427c4e5109d 0x35c49c48518282 0x2e8e4f989789273))))) (q (q (q (q (w 0x220c427873d12f1 0x25b444e85bd0e22 0x9e42c685490a9a 0xfac201840d07de) (w 0x2e9e44e8776909f 0x25b2427c3eb109e 0x2f0e13c83eb16d6 0x213e44e884f14d9)) (q (w 0x4c25e4c0cd1861 0xfec2fc4bd98792 0x213e42788aa97e3 0x2fce09e81470ba1) (w 0x1812428c8510bd9 0xfb25fac5e7028e 0x1c145cc4bf781ae 0x5fc0c186ed0bc6))) (q (q (w 0x5644b68a6d030a 0xfac239813902ae 0x2e441b94a6d84f2 0x1b521b9c3eb109e) (w 0x2e642a6828910e6 0x1b7c33886ed0c02 0xdcc0c2817f0306 0xfac53683ef081a)) (q (w 0xf4449a437384f2 0x4e435686b10846 0x1ddc23887930b36 0x9e43c383eb0f12) (w 0x29b41b980170b1a 0xa861508ad686e7 0xf0c405831517ed 0xfac455840905f6)))) (q (q (q (w 0x1e4e2a4893a862b 0x27745d188ab06e6 0x1d2423988a502b2 0xdcc45584091786) (w 0xb4457f484f87d6 0x212c25c82bb161a 0x24cc17e8743119a 0x152423e83c3015a)) (q (w 0x4a4093896d07da 0x26bc1bc813902b2 0x1634204830f08e6 0x213c17d82790b36) (w 0xf0e1b983eb0e92 0xc444d7844f1175 0x22f4144884f0b1a 0x177409c87870e92))) (q (q (w 0x1aec1b983eb02b2 0x21ce13c80170786 0x89408482d10575 0x12e444d8735135e) (w 0x1d0c5618aa90652 0x56413c8017006a 0x1c1445f493387d6 0x154c29689330e0b)) (q (w 0x22f4144884f10e6 0x9e43c383730e92 0x5642ee81390d76 0x1e1e1f580170786) (w 0x21ce15f81b7116d 0x4242ee8131014a 0x226c50988bb00ae 0xc9c29689af06f2)))))) (q (q (q (q (q (w 0xd43c384730646 0x9e41f585970786 0x213c00b837305fa 0x2540ed80548647) (w 0x25b417541db811e 0xf0e0a3800e86e7 0x22aa3c3c285089d 0x1f82427c3230a86)) (q (w 0x133c28481ad03a6 0x56426d87e18a1a 0x5c1f58279006a 0x1c7c2ee82850e0a) (w 0xc8c00b85431076 0x55c3b781590272 0xd3c1fe470587d6 0x222c2b185410afa))) (q (q (w 0x11b425e884f0f12 0xd3e1f583230e0a 0xe1c1fec5410039 0x106420588ab0f12) (w 0xfac1a7847308e2 0x2e9c1f543238646 0x11a45ec83ec869f 0x12f619183eb08ca)) (q (w 0x9e4038877b0b6d 0x2b5c41288a48ac7 0x34c18a8563019a 0xd3c19284bd017e) (w 0x16f42a4854d0e22 0x11a413c88a31156 0x22ac2a1832307d6 0x277441989f2862b)))) (q (q (q (w 0xfac0ab8159114a 0x23ba192c2791146 0x202a1a7c3eb081a 0x12f645580d301ae) (w 0x202c2b1c3bf07d9 0x12f625e88ab063e 0x160459f853b112d 0xb0410080770fea)) (q (w 0x113c17382eb15ae 0x227c2cd858d097a 0x5644ee893f12f2 0x2274595846f0272) (w 0x16f414483eb0646 0x153418a834f114a 0x9e445188ab0a92 0x42c4e882a0897b))) (q (q (w 0x27744f78ab7097a 0x4e40a9815908a6 0x22941448b2b08de 0xfac2de8549069e) (w 0x228c44e88ab0646 0x22ac2a1831504f2 0x25e419288ae8543 0xc541f583230752)) (q (w 0xa8645585430542 0xc56084810b0c5d 0x2622192c8830ee1 0x1b641824453838e) (w 0x16f6060872a897b 0x2302382c28513e5 0x211c09947118216 0x7340b6476f9086))))) (q (q (q (q (w 0x1dee13c892f057e 0x35c3c4c079026d 0x158e06985628feb 0x3bc07a825b07ad) (w 0x96c05d480b8262 0x23c2412c0ef01ea 0x1fbc40c484f89b6 0x22fc3c2890b100a)) (q (w 0x163428985490d66 0xa841ce837d0b2e 0x165e00b832307d6 0x4cc06982b30219) (w 0x133c1b68345080e 0x60c243857f099a 0x110c3b884830912 0xfac191846908ca))) (q (q (w 0xe7408f44078542 0x4e419182a1073e 0x9e44b683eb02a6 0x1e341918391064a) (w 0x101c1a785430542 0x25141f6411f87d6 0x166c2c684d706d6 0x2cac13c896d0f0a)) (q (w 0x4941a785430272 0x1e341918391064a 0x4961f582a108fa 0x49426487ff02d9) (w 0x210c09381091692 0xc8c1c8832508fa 0x4961f582a10f1a 0x135c3bd836b0ac5)))) (q (q (q (w 0x1fd423e8323057a 0x223c2b143258542 0xc940e6816d01a6 0x1e1408f81250fea) (w 0x165c15083231656 0x47e1f584070f1a 0xe7445f87050cd1 0xa84191839f0bba)) (q (w 0x1ac42fd827907d6 0x5e00b811f0d5a 0x167208fcbf310a1 0x5342ed4125802e) (w 0x5342ef42798d42 0xc8e00b845e8543 0x4f430b4325829a 0x5c401434f8bfa))) (q (q (w 0x101e00b845c87d7 0x11764d081530ec5 0x178222fc017143d 0x158e49385ff028e) (w 0x19022c6c01716bd 0x165e1a680b906a6 0x18da2cdc2150bc9 0x5c214459d80ba)) (q (w 0xeac0b084728853 0x1ac62d186aa8c83 0x23a382c5a30d91 0x5c5c6477b80be) (w 0x1ffe1638b5a8fdf 0x185a401c2f912a5 0x10243bb4805828a 0x17bc38885ce90a3))))))) (q (q (q (q (q (q (w 0x2fca2e7c13d0282 0x17b4305810b1182 0x19408f45cf8b9e 0x274c2e780d7026a) (w 0x223e16f899e8b9f 0x226e2f2818d0bad 0x2cfa44ec19b12d5 0x5c21348a3843a)) (q (w 0x229608187f0884f 0x17ba455c96d16e1 0x71c0b648b796ae 0xb044d848bb857e) (w 0x1ee245ec2e70402 0x236a1acc359069a 0x63433a48bf802e 0x56423948db8dc2))) (q (q (w 0x59c2ad49278756 0x24ce00b8b1a82cf 0xbaa473c0cd11cd 0x2e6c35048bd917a) (w 0x187c0a286ce926b 0x1b4c59986ce927f 0x136c4bf887e928b 0x12dc28449538b76)) (q (w 0xf7e00b83de92d7 0x10aa230c01708c1 0x5c1f1442b802e 0xf9600b83e487c7) (w 0x10b21f0c01707c1 0x5c399442d802e 0xd9600b83648e67 0xda21b3c01706cd)))) (q (q (q (w 0x5c4364369802e 0x20c600b883090db 0x2383c0170e0d 0x5c0084001802e) (w 0x249600b89248023 0x2c524bcc0171541 0x5c59e49b1802e 0x1c3600b870c93bb)) (q (w 0x1f0219fc017067d 0x5c44447c1802e 0x31600b80c49113 0x13da025c0170095) (w 0x5c09044f7802e 0x5bc00c81fe802f 0x1eea090c23f04ea 0x3e421647bb8032))) (q (q (w 0x1ddc1d480e893df 0x12b444540e98db6 0x1064074886a895b 0x222c2b3862493e7) (w 0x1ddc4354625873a 0x15044f9801d0c4a 0x18961ce86db0a86 0x3a620c80e908d9)) (q (w 0x1ddc25686db10f9 0x227a074c6db01d2 0xea436d89a10eb2 0x6f400044ad82a6) (w 0x69422a805700ba 0x15b412c877905b2 0x15f42c0850109ce 0x1b6c2aa858f1032))))) (q (q (q (q (w 0x1504371837d0d52 0xea431287770a6e 0x227c20983af0bd2 0x3a607484ad0db6) (w 0x227a0dec0c107c1 0x3041f144ad8906 0x189629f80e88a03 0xf923acc3090a01)) (q (w 0x10bc191487d877a 0x284e160888e93e7 0x160a50fc3a31739 0x4e41744a6d86aa) (w 0x2ade16184729543 0x272a56bc2150bd1 0x9fc22749cb89ce 0x40c0a88130961b))) (q (q (w 0x21862178860962b 0x2c6e09880ff0b99 0x1732476c8ed1452 0x492595c06500be) (w 0x17a259ec6e709da 0x514310814d11da 0x23b609c814b0c0e 0x30c0648b570b99)) (q (w 0x181c31085e911da 0x23b60a58145029a 0x2d2606480c30b99 0x4925adc44308e1) (w 0x2dc63548b5f89e6 0xd940f4833b1515 0x13ac2f4820b1632 0x13ac092420b8d52)))) (q (q (q (w 0xf5c0774a8b8d52 0x42c4ca43d788de 0x2e361aa84d2932b 0x106c0a086410bd1) (w 0x1b6c22187770c42 0x2ae2320c8ed0da2 0x1b6c3894ab98012 0x2e4632088ed0da2)) (q (w 0x504310835701c5 0x1b6c4678b910bd2 0x1b44320813908de 0x1b4409c847111da) (w 0x1b9a5cdc64111da 0xe8c1aa83910416 0x11c4237837d119e 0x190447686d10db6))) (q (q (w 0x197c081868b05b6 0x3fc08085cd10be 0x4e40a086211736 0x197a105cb910bd2) (w 0xb6c16f868b06fe 0x28c52885cc8c83 0x1b4409c8737169e 0x181c0a385e911da)) (q (w 0x11725c8c2010416 0x1b9c1d782a50586 0x8045c8865f0412 0x17a447686d10db6) (w 0x181c09e8621028e 0xb0429742c38416 0x1bac14682e509fa 0xf4444585a709da)))))) (q (q (q (q (q (w 0x11bc373837d149e 0x1b6c22182a508e2 0x1b4448d86410272 0x18840a385e911da) (w 0x11761058607027a 0x1de422182d50245 0x7c5288a2d0436 0x1cdc5a780a30b9a)) (q (w 0xb0c22e800100d6 0x188432081390db6 0x181c0a385e9027a 0x48e47686d10416) (w 0xcd4091804d0ef5 0x18845b289a108ca 0x181c0a385e9027a 0x4e447686d10416))) (q (q (w 0x40408e42c38db6 0x293c1e98123009a 0x18845b282c308e2 0x181c0a3813d0bd2) (w 0x4e447686d10416 0x2ad435441238db6 0x20c426d86e68417 0x5442f485830246)) (q (w 0xb4c5a58b470da2 0x160a161cba907de 0x162442643d389c2 0xb7c19f445d8b2a) (w 0x1b40aa84f8867f 0x19dc14686a90c0e 0x48c59984f7156a 0x181a297c2df0b46)))) (q (q (q (w 0x48c09a81551822 0x42c5d4464180da 0x181c0aa8b490266 0x1b409186411822) (w 0x48c297820b0cbe 0x82e32f86eb0b46 0x82c1fb8b331035 0x82e32f86eb0246)) (q (w 0x14be1f6854d063d 0x26f2263c4db098d 0xfbc092886d0586 0xf3c16f84ed0b4e) (w 0xb92161c8ed0d8e 0x1bac30382c1051a 0x1b4420984150b02 0xb7c2d382090586))) (q (q (w 0x1b9a161c3d1079e 0xf3c1e882c310ba 0xe3c03685e88587 0xf4655a84610d52) (w 0xf9a320c4011031 0x133455283e78696 0x11f440c883309b6 0x1ae406e85431036)) (q (w 0x1b9a06ec2df0246 0x2409180dd07a2 0x1ae406981370b52 0x2e0c41e40dd8c82) (w 0xb44478877907a3 0xe9c4bf83a1059e 0x1b9c26d8aa9170e 0x80410382090bd2))))) (q (q (q (q (w 0x1baa3bdcba90db6 0x153435c48198a82 0x13b419f484d87ee 0x1de457a8810867f) (w 0x219c09b48118db6 0x2b1455981fe90cf 0x9ee2a7827b01aa 0x23b642b8c1b1491)) (q (w 0x164a4dec05706d1 0x65c1cd459382a6 0x2ad611f8b049567 0x281a582c38506cd) (w 0x9de11f816f04ee 0x26225c8c273057d 0x28d40054b9b8392 0xd925cec1c70ff6))) (q (q (w 0x2f40574ba3870a 0x65c54040af8782 0xf062348378817b 0x2e9e18c812706f1) (w 0x13425e1c9610459 0xbfc1d189410966 0x15dc4b9494185f2 0x2f6612c85808aef)) (q (w 0xd1a5fbc1f112dd 0x1c5684c15869a 0x24364868ad18016 0x1b3a60bc5a91639) (w 0x305a60dc5a90b4e 0x30760c2817f0306 0x295c2bf82d1182d 0x2e1c5fb84ce984b)))) (q (q (q (w 0xc3c1bc84db0aee 0x21ac21d843f0eee 0x2cdc1ce86ed07b6 0x11f42a685430f8e) (w 0x272c240883c87b7 0x26bc4b782251096 0x145428484b9129a 0x1bb4435877710c6)) (q (w 0x120659b87c7073a 0x12024a6c5a30dd5 0x12f2240cb3709b6 0xa9c57f4bf78b4e) (w 0x189c29b856d0352 0x30740e985070a0a 0x12dc6124c27873a 0x169c3734c258a16))) (q (q (w 0x1adc1de86c49853 0x27743444c2f8b4e 0x1a22619c5a70d8a 0x30cc362861f01fa) (w 0x10bc43d833b0b4e 0x30ce0e48c1b0886 0x169c37087170ce9 0x1514619800110e2)) (q (w 0x163c2c5846d0a82 0x30ce60d81b70902 0x162c000886f0e2d 0xcbc2b64c358b1e) (w 0x72416c817d04b2 0x150433a86e1186a 0x1d040db84810a8a 0x13243b881530b4e))))))))) (q (q (q (q (q (q (q (q (w 0x14dc21d85810afa 0xe5c1c88bf70606 0x1d062408c331836 0x189c18281a10789) (w 0x309c61243c5952a 0xcec1f587650fc2 0x18643b3883b099a 0x2174217890f0eee)) (q (w 0x16a454a83c50a6e 0x1d0426d83db0902 0x2abc61386ec8ecb 0x1d0624087410eca) (w 0x1d96376839d1839 0x1d04240883b1095 0x30962d486d0955f 0x160c3c089cb182d))) (q (q (w 0x30ce41e884a984f 0x138c61ac83b099d 0x30f624087411873 0x1a2261fc5a71731) (w 0x14ac4b486751122 0x12ec2b6854508ce 0x169c35b86c5097a 0x11cc3a08c3d187e)) (q (w 0x14fc614843f0876 0x2abc60d846d0902 0x109c362446787b6 0x1504197833b0b4e) (w 0x119c0be85390ada 0x162429f8c29185e 0x11b4217848107b6 0x1a22197caaf1836)))) (q (q (q (w 0x14fc15c8c290452 0x1d04240825104b2 0xf6c35b832f085e 0x110c2d3861f0d8a) (w 0x8a65578c1b08da 0xc1c6148c2f07c9 0x181419c853f0182 0xa640d781b10cea)) (q (w 0x12f41148b99052a 0x12041ed85a70d6e 0x306c236843f0876 0x12020d7c32f155e) (w 0x14fc61442298a8a 0x15140ab829a8673 0x6bc0bd81811836 0x306c2408473065e))) (q (q (w 0x1e9443741af955e 0x163c2c08b8f0402 0x10ec24085370e82 0x55c30282850272) (w 0xe445fb83030ee2 0x19d460d81af072e 0x2a6a0d7caaf0b4e 0x8a40d7429b8676)) (q (w 0x2cdc20c8c1a835f 0xcbe2d18ad48453 0x109e0d789630451 0x6f2233c53f1849) (w 0x153c3758679077a 0xfbc20a86090a8e 0x14428644818b46 0x108c272835d02ba))))) (q (q (q (q (w 0x1aea028c777060a 0x1cc02885a30902 0xf6c00e8705035e 0x109c3bb847106ee) (w 0x1463e3839d0eca 0x104c00e8a1f0609 0xff4028435d873a 0x17fa1fec3db084e)) (q (w 0xfbc2d48639037a 0x10e461283bd035e 0x103c2aa876707b6 0x1441ae83fd0726) (w 0xf6c0d784270eca 0x2fda028c0510a7e 0x261c60d835d8722 0x306c1ed84270826))) (q (q (w 0x15040288b37035e 0x306a028c051166e 0x20dc5fb8b370826 0x14421381af0682) (w 0xe462d186df00a3 0xe4e2d389ff00a1 0x104c1c9839d06b9 0x6be1c88427035e)) (q (w 0x1460d78c1d00a1 0x1b120d7c5410f8d 0x169c302435d8b4e 0xe4e2d386b68723) (w 0xf6e028815908e1 0x306c51b84db184d 0xf6e1ed87c700a2 0x1441d0839f1835)))) (q (q (q (w 0x109e26d8c1a87fb 0x24a441e81cf1095 0x2a5452b801d0a7e 0x87c60b8541084e) (w 0x28dc1fe8aa90442 0x150c3e380511836 0x2241bc401d8f8e 0x136c0e7c50d0a2a)) (q (w 0x1d943bb89630ec6 0xff41ed801d00a2 0x2fdc1148926884f 0x7421d843f084e) (w 0x761fe805107b6 0x14600e85a90d41 0x306c3e385670e85 0x1bc4282847e8453))) (q (q (w 0x8a43e38c1b183a 0x30741d3883687b7 0x18ea1d3c2291836 0xec41aa857d0ad2) (w 0x1f1c00e83db074e 0xcb460e86f11836 0x222c35842298452 0x25321aac229003a)) (q (w 0x222c37240e981d2 0x18221d3c2290b46 0xef42d18679037a 0xc0c41b43b18a9e) (w 0x8a21edc2290746 0x11943c683db113e 0x30433c43db8452 0xff61f185a30c12)))))) (q (q (q (q (q (w 0x151c2a583a70612 0xbfc1aa841507de 0x104c20187c30606 0x10541d844278452) (w 0x1f0c1aa85c9074e 0x109c07483ef0806 0xc0c11484130e0a 0xb1c3f6435585fe)) (q (w 0x1f0c2e48704884f 0x8a41f78883074e 0xcba21cc01d0d62 0x11960c2817f0306) (w 0x19e21f9c43f07e5 0xec4382447f8b46 0x10e444188cf0f86 0x3a41f7846507e6))) (q (q (w 0x1ddc42e43b18452 0xf6c3a184850ad2 0xec611483b10832 0x11941aa848b09a1) (w 0xf6c1d885130c4a 0x1b921aac3330452 0x272c19744398b46 0xf6c1aa84390966)) (q (w 0x1e0411485130c4a 0xf6c28483b10b06 0x1d642a383a6865f 0x11fc00e86b107de) (w 0x189423288830f86 0x182411483b10a26 0x144c3128465119e 0x13942a582290762)))) (q (q (q (w 0xcbe2d183b1065e 0xff21aac5470761 0x10e418487c30a96 0x214420d87c306aa) (w 0x1ac4232832f0eee 0x741d885130c4a 0x1b82197c22907de 0x150459b43558b4e)) (q (w 0x172419c43a7865e 0xe4c1f783a706aa 0x8a41978b370816 0x1a9a114c32f06ba) (w 0x8a419cc01d0b4e 0x57c2374229865e 0x15041aa432f8886 0x5644938510874f))) (q (q (w 0x19d406083e48763 0xd5418485a70a8a 0x150c1c983bd0a82 0xd5659b853f1852) (w 0x169c1aa81570c09 0xd7460d822908de 0x304405860487b7 0x30a461783e5017e)) (q (w 0x2cdc23483310a7e 0x1b641c983db0eee 0xff62d382291836 0xff43a483550721) (w 0x1b641ed835d0eee 0x3ba1aac5a71836 0xc241d340bb8176 0xe4c59b867506aa))))) (q (q (q (q (w 0x150c59b85450b4e 0xb4c5a54355966e 0x110c0a9846e86bb 0xe4e3b185108723) (w 0x309a1d3c62508cd 0x213c1a5834d12d6 0x20f43e3801d099a 0x1f1c1d38513035e)) (q (w 0x6be1aa84db06aa 0x29621d3c537120d 0xf6e1d3857d0912 0xff63bb84691275) (w 0xe8c00e847d109d 0x1f1c1aa822908da 0x1ddc234879288cf 0x11941c9801d08ce))) (q (q (w 0x119e11483550f8e 0x14ac23a851901d1 0x136c42e884f1216 0xe8c234889f0e0a) (w 0x11941c9801d0b12 0x1f0c11483550f8e 0x123c21c40e988ce 0x213c47f84a908ea)) (q (w 0x162c26d83fd12e6 0x11b421f843b003a 0xe4c23387c301d2 0x8a41aa87c708ca) (w 0x10e6522889681d3 0x23c21edc4db07b5 0x14c1824465895a 0x10fc21d84650dda)))) (q (q (q (w 0x8a400e84db07b6 0x14e1aa80e9035e 0x1ac2074c6570ad9 0x14400e86a3106a) (w 0xff411480530672 0xe4c35886250a26 0xce4351822900a2 0x2c7200ec01d00a6)) (q (w 0x14609c814d0ee2 0x84029c9230f39 0xf2c0f883790efe 0x272c4258aff14ae) (w 0x140c2be857f121e 0x1bb425a84b70ac2 0x1d0c2a18aa91076 0x1e6430c41af8a82))) (q (q (w 0xb9a114c01d0d06 0x740924339803a 0xf6e2448afc86ab 0x1b2c2f1842f0649) (w 0x15b2192c01d0f1a 0x212a232c4b709fe 0xc8a233caf315fe 0x12061be847f803a)) (q (w 0x4e40a487270065 0xce1cc83a10902 0x133407e833b13b9 0xcc30c86830d7a) (w 0x97c167853f107a 0xc94233825905aa 0x11941be83a1073a 0x30ca019c57b0af2))))))) (q (q (q (q (q (q (w 0xce01981d50a7e 0x240409980e501b5 0x25fa072c003020a 0xe64019814989b6) (w 0xdf41d0839d064a 0x97e1ed85808067 0xf6c074854301c9 0x2072c54500e6)) (q (w 0x141421c44658e12 0x9642b2857d09ce 0x10e603e83db01d2 0xce01983db10b9) (w 0x1c0078051089d 0xb9a028c01d001a 0x139c02882990ac6 0x3a42be827f04b2))) (q (q (w 0x10e4384846507b6 0x10bc12f80e50582 0x742a283250066 0x6bc1ce83a106fa) (w 0xd2c47840338a82 0x294c3274051899a 0x86445c40e5949a 0x199c16e812481d3)) (q (w 0x6be00e80330a8a 0x136c2668c1510b9 0x12dc10e863a84bf 0x72c12f85391626) (w 0x193c41d80e51096 0x150401981af149a 0xcc29f85be81cb 0x15144e6403381ca)))) (q (q (q (w 0xbac57d84fa81cb 0x22f20d7c5910b2a 0x6b425f425f8392 0xc9639882ea8533) (w 0x298221ccb510249 0x252432841c18382 0x7427e84d90f72 0xcec0f0838509d6)) (q (w 0x119e2758ba2870b 0x2da2247c3a10a19 0x51419144b38a96 0x113c12f80008977) (w 0x251c2d744fb803a 0x2d740fb83370936 0x4e45a344ff8392 0xebc55b82a48a07))) (q (q (w 0x4e40a585118d5e 0x2d5c61687568a33 0x17ec0f085659452 0x51428845198a32) (w 0x144609c85190c2a 0x232c51487110ead 0x14660f081450d5e 0x14440f282cd0a05)) (q (w 0x15942fd41e583c2 0x17ea166c6af0296 0x1854281c13d0a32 0xb0445541e583ca) (w 0x8243ab8ae50ca2 0x19440328a051116 0x230458a891b16ca 0x1acc1bf8aeb0842))))) (q (q (q (q (w 0x740f286b70272 0x40c281861503c2 0xb34281861503c2 0x7960f085030c2a) (w 0x7942ee814d0d5d 0x4c408181e0859b 0x1a721bfc1390192 0x50430a450396be)) (q (w 0x1c640f285dd06fe 0x2aea1bfc1e50bba 0x119a288ca7b1342 0x81c28886b7070a) (w 0x1cc3288a850d3a 0x2d14488875700ae 0x185408387ad0842 0x7840a381410bf6))) (q (q (w 0x7942ee82cd06fe 0x21b2083c6b30272 0x97414e41e5885e 0x2c408e42cd8ad6) (w 0xbec19680ba86ff 0x5f40c082268177 0xe161c78322865b 0x55451486350265)) (q (w 0x41c4ba44219436 0x14fc3ca8a9888cf 0x41c19f856f0d72 0x1dca28cc6ad0ca2) (w 0x15bc356456582ae 0x1dda2b4c6b90acf 0x59a2bec7130c66 0x12ac1758213041e)))) (q (q (q (w 0x41c04d853f0d76 0x99c13586b50d72 0xa8c35a84e9024a 0x19a435c85470966) (w 0x26e542801d006a 0x20540b3c4e90249 0x160429b8784841f 0x15a4107421388da)) (q (w 0x26c1438513150a 0x97a04dc01d0cd2 0x74542809b020e 0x281a04dc0350a32) (w 0x21944b4420f8336 0x7408389650a7e 0x7240fb8201150a 0x146404d8189006a))) (q (q (w 0x1d5c03d8a4884d7 0x133c583857b1392 0x9ac41d839b0392 0x26c0c480350a32) (w 0x26c3ca825e8137 0xd428c801d150a 0x234c2bf409b820e 0x724425426b859e)) (q (w 0x146615389e48967 0x1ddc21d84b1052d 0x1adc2598034852f 0x57428844b18136) (w 0x72426d826a8a23 0xd4258883d09fe 0xba2258c09b0d6e 0xb0410084ff803a)))))) (q (q (q (q (q (w 0x28ac2d789691706 0x12c451e810704d6 0x1adc26d8035107a 0x8945c345698136) (w 0x1e5448e897f02d2 0x1acc08385af0a72 0x160c1ea801d147a 0x26c35b84db0afe)) (q (w 0x136c2a089e48b47 0x21942f1c83d02fa 0x17ee100801d020e 0xd42d782cf0b45) (w 0x168c2fd8b828b47 0x26c35b84b1147a 0xd42b481c5107a 0x17ee143833c8ad3))) (q (q (w 0x140a312c2e30bb9 0x140e2588651147a 0x140c1cc86b30291 0x185231ac09b0d6e) (w 0xd4356846705a6 0x140c1ce86af06fa 0x159c31a809b0d6e 0x6b42d144678d72)) (q (w 0x212c5548743038a 0x15a4258809b0d6e 0x119e00e8467006a 0x296c29a8b5d08d5) (w 0x26c35b803508ce 0x119c08381ea8963 0x12c41608a85003a 0x12c6083882c83d7)))) (q (q (q (w 0x41c48e81690c49 0x5a428745038d66 0xb8c17585dd0402 0x140c27283050972) (w 0x14c429986bb0f2a 0x1adc3598669020e 0x2a1400e84670136 0x296a25cc1eb0ca2)) (q (w 0x1adc00e8a850962 0x16bc25c8b690136 0x5f42d144b188ce 0x140a0f5c1eb0962) (w 0x14cc32886bb0f2a 0x139c4c080e91482 0x1adc33481eb05a2 0x7401a84670136))) (q (q (w 0x13c40924035950a 0x3a627887168137 0x198a0f5c5150eed 0x16e2233c2db1226) (w 0x3a401b828302ca 0x170201bc18d05d6 0x19ca0b2c3f107ea 0x19e21f8c59f0e7a)) (q (w 0x277a1fac6730a82 0x12c61cd8977003e 0xe6425cc1f106f1 0x15344a9830f170e) (w 0x1c7c0db82ad0582 0x140e40d8571006a 0x140c01a847d1095 0x140c04d86488a07))))) (q (q (q (q (w 0xb6c2a68673003a 0x26e01a881b0ae2 0x26c07c89590f39 0x26e01a847d08b6) (w 0x35c06989d10f21 0x151c404445b8a92 0x12c4281c1c713a2 0x14c603e89c30f3a)) (q (w 0x159e03e84b10f39 0x15a600e813906e5 0x264c33683a70f09 0x4e4338801d0ad2) (w 0xdf410085f3006a 0x159c33184c905b6 0x29445668a0706f6 0x21dc06b80c90042))) (q (q (w 0xc03e879d0266 0x141c53e84c4874f 0x1632262c541094e 0x243c3ba4507803a) (w 0x19d410e885b121a 0x1314339850709d2 0x132c3318baf021a 0x1400186710392)) (q (w 0x281c52883a7159a 0x1f4010837b003e 0x1bd41dc887a8acf 0x160c27084c909b6) (w 0x54c0888151021e 0xe9c0028003021a 0xe6c5038567026a 0x25d433643b980fa)))) (q (q (q (w 0x74335837d0272 0x26bc1d381030c1e 0x159c09a83b90046 0xe745e1456980fa) (w 0x2154046856908d2 0xee401189af0322 0x11a603e8567026a 0x19b42f989bf08c1)) (q (w 0x11a40868153029e 0x8c4d7837d003a 0xe9c00280030772 0x1f42b381350272) (w 0x1f44dc8988874f 0x4cc046822c8773 0x133c28287830ff6 0x26bc0ff89890942))) (q (q (w 0xe9c03e83b90f4a 0x19ac5d783bd13de 0xdec33b80350676 0x26241dc85470a9a) (w 0x11a61d3853100fa 0xcec33b85470b59 0xf74214842b077a 0x24ca214c66b086a)) (q (w 0x19e433a867309d2 0xd438f809b0a9a 0x3e433182db0852 0x250c3078531175e) (w 0x27c204dc07d074e 0x10a633a801d042a 0x19b40ac839d0bae 0x28c30781350136)))))))) (q (q (q (q (q (q (q (w 0x14c4331807d1286 0xe9c23481cb0f22 0x175c214860e8137 0x198c0ac8153073a) (w 0x159e00e84608853 0x10a433689990272 0xdf404d879d0266 0x72c3c8853100fa)) (q (w 0xd204dc3a708d2 0x2fc069899907c6 0xfaa214c3070f22 0x19ac3078569886a) (w 0x10a43ce45a38cda 0x198c33685a301fe 0xe9c0e587910a62 0x26c1bb833b06f2))) (q (q (w 0x1c8a214c46900fa 0x8f45b945a382a6 0x168c307858d07d6 0x2ebc19d8429003a) (w 0x1e4404d83770cd6 0x14c433184690396 0x271204dc07d074e 0x7fc3fd819f0942)) (q (w 0x25b43cc419f8136 0xe9e00e813902ae 0xb1c07e8b7b033d 0x19ac0048663175e) (w 0x19dc5818678833f 0xd42f985470a82 0x29ac1f144298cd6 0x21f433b4469806a)))) (q (q (q (w 0xc24234c4690a7e 0x34c01a84290ce6 0x270c4658137017e 0x26c333866b033e) (w 0x13bc5d7858c833f 0x7404d86670ce6 0x128442145a38cc6 0x1534484804503fe)) (q (w 0x168e0cf87910b46 0x168c4e185030f69 0x19aa0cfc19f0f22 0x10a4339830908d2) (w 0x35c01a80bf0cce 0x26c099813702ae 0x248c0cf4429833e 0xd2214c60f0852))) (q (q (w 0x292423a847d1442 0x6240cd867309de 0x10a41cd80030cce 0x67e307809b033e) (w 0x11ca214c4670249 0x8f44aa846f0f8a 0x4245d781270852 0x67c03b80710f22)) (q (w 0x11a627781248853 0x11c4457835b12a1 0xef4492842f08de 0x10a21adc66b0cee) (w 0x151c1ad4429803a 0x199c2b984690ce6 0xd6e335801d08ce 0x26c1ad89770cc5))))) (q (q (q (q (w 0xd44ef806b0c1e 0x1e44214813101a6 0xd6e0cf807700e2 0xfbc239837d06cd) (w 0x19cc277830907c6 0x34c01a835b0a82 0x26c3338131017e 0x1dc038879100ae)) (q (w 0x4921adc429033e 0x19cc27782db0ae2 0x19dc29f83a68b47 0x168e16d801d0b46) (w 0x199c2d18541074d 0xbec39f43a785b6 0x85418f83290cea 0x2b417683ed0402))) (q (q (w 0x153415e82bf0582 0xe9c0e48662815b 0x2b41ad809b0c1e 0x1c43c884fb01ce) (w 0x74094813900ee 0x175c21483a70cc6 0x25b4307819f00d6 0x26c1ad81570a86)) (q (w 0x39e0e48244815b 0x19ac094c56f0cee 0xef44a58a48848b 0xd44bb866b045e) (w 0xe9c3318245015a 0x1e44214860f06b6 0x26c0cf807100ee 0xe9c33180e70cee)))) (q (q (q (w 0x1dc3c8842906b6 0x26c307819f00e2 0x4720cfc443015b 0x4760ef847106ae) (w 0x151c339801d08d1 0x2740cf811c848b 0x2d3c09880770f22 0x2b40a981330b6e)) (q (w 0x2c0c18483f4823b 0x19dc0cfc3bd07ca 0x2fc06b8035048a 0x19ac5d781350be6) (w 0x4744a1807710be 0x54c233809b0cce 0x2b6056835d015a 0x26c333819f0be5))) (q (q (w 0x101c1c18996823b 0x67e09c801d08c2 0x198c524884313a1 0x19cc41e84ef0fde) (w 0x26c333819f111a 0x144c056866d003a 0x250c098419f8cd6 0x250c53b860e848b)) (q (w 0x29cc09842ed877a 0x19b442f82ed0b6e 0xc7e0cf866b015a 0x4d4098807705d9) (w 0x19ac18f811d017e 0xbb60cf80ad0cda 0x47605f811d0cd5 0x198c0cf89c30262)))))) (q (q (q (q (q (w 0x47409a431f85da 0x4760cf831f00ee 0x198c08e885f0c55 0x19aa08ec19f05da) (w 0x217c4e186630fde 0x19cc277801d0ea6 0x26c33380350a9a 0xbb621a866a833f)) (q (w 0x17cc4df813f10da 0x4fe056866d033e 0x4cc09880d30ebd 0x250c09f860e833f) (w 0x47401a81e3033e 0x4fc03b89ec827f 0x17ca09fc11d006a 0x67e16d81550e1e))) (q (q (w 0x1e6410682110515 0xe0c191843713e2 0xb6c0dd819f0bae 0x7431486650cde) (w 0x2924331419f8272 0x11f4056866d033e 0x26c333871f0cf2 0x47401a8003027e)) (q (w 0x26fc1c189788377 0x53c0a885f30bae 0x2b433681bb0c1e 0x199c08e871f0cf2) (w 0x6ee09f81390136 0x17cc2eb89bf1375 0x19b400e814f02a2 0x4e404d8667015a)))) (q (q (q (w 0xbb4191420d827e 0x270c22d81370eba 0x834307819f0cc6 0x19e409f81390376) (w 0x78c08e80350e3e 0x19b400e809b0cce 0x424073411d815a 0x152073c11d0cee)) (q (w 0x130c0488b1505f2 0x1e440c88015003e 0x87c0e381fd0a1e 0x175c33a8a931352) (w 0xdf43ae83830702 0x19b404d866703c6 0x19dc29f8547015a 0x225200ac0e7023a))) (q (q (w 0x19b400e81350272 0x2b42a4853f0f2e 0x47404d86670cee 0x39c3c88077002a) (w 0x19b437b80bf0f6a 0x2b42a4853f0f2e 0x19dc2a386730612 0x47440d809b0cce)) (q (w 0x14fc3cb83e2802b 0x19cc18480ad0a92 0x26c33386770a8e 0x17ca048c11d1036) (w 0x19d409c815511a2 0xe0c1c081350bae 0x19b40f1837d0eba 0x152429f87970cf2))))) (q (q (q (q (w 0x26c3338677015a 0x5433182db023a 0x118200ac091017e 0x7403581350272) (w 0x152429f87970cda 0x2fc056811d0cee 0x250a04dc0150122 0x4c409a860f00ee)) (q (w 0x175c23081390286 0x24405f80150136 0x19dc2a4853f0f2e 0x2b4336801d023a) (w 0xe241c685b4802b 0x18bc41e88408123 0xf640cc89c90e36 0x2e6204dc1c9032e))) (q (q (w 0x63c04d82cf05a2 0x153c41e8b068137 0x2e62056c09b0a96 0x9640fb8a2703b2) (w 0x47603b839a81cf 0x47209fca0b04f9 0x2b411f862f0136 0x9f4073813e815b)) (q (w 0x26e0e4809b015a 0x7fc3dd803f0c5d 0xb3c56840ad8136 0x18bc01f86d90f16) (w 0xafc056818f032e 0x482056c09b156a 0x2b413a81ff00e2 0xfc09040ad8136)))) (q (q (q (w 0xaf4073c27503fe 0x72404d80ad0572 0x2b6143868c8137 0x48633b8b330dd5) (w 0x4fe4ca81cd12ad 0xcda0a1c0570c6d 0xfec280418f843a 0x6ee41b8032833f)) (q (w 0xf12106c06d11cd 0x2134203421189ba 0x284c2c142598246 0xa2e19f86e684eb) (w 0x135a176c2871031 0xb9a18fc3450396 0xbb4175435b85da 0x1ddc1fe896685db))) (q (q (w 0x1f4417443838db6 0x13a442586e68713 0xd921d3c6e3107a 0x56c52a43659632) (w 0x2aa40d6874282b7 0xf662a28662878b 0x21f1c153115d 0xb4c2ca89b7048e)) (q (w 0x1b121f2c4d90206 0x136c1f286e70ade 0x208436243e59752 0x13642c885890bbe) (w 0xb4c4db84db10de 0x1fd42e643f58206 0x181c53c86b901ba 0x1b9c51d8831029e))))))) (q (q (q (w 0xfd42b781230bd2 0x136c00085bf06c2 0xb4c22b8595136e 0x3761f28ba90206) (w 0x2a5402b886f03d1 0x145728a39026e 0x6dc2c8890f01ca 0x21a42ca89b70002)) (q (w 0x122415e82570b06 0x40c15d80dd02a2 0x28ec2bf8ba905a6 0x2ea4169810301ba) (w 0x1de42b78bb081bb 0x25cc495884a81cb 0xf9636d87770876 0xf4a1fac9e11759))) (q (q (w 0xb0c17483050582 0x1b6c2ca85890ef6 0x48c36d877708da 0x1bac0918c1087a7) (w 0x1b9c20d8bad0832 0x97c32f442992c6 0x1bac5d6828d0852 0x16542c484190836)) (w 0x97a20cc1231752 0x16542c48677050a 0x12fcba90246 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677450286),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,98531217830747915955060808),(10,12215246902),(11,74961887142624318423302241),(14,129),(20,6789163015433541066887),(25,136905372663886),(26,14362787926),(27,1427397434063243934195463210103303631265955872),(30,918845935957803149),(37,74962256289190918019350625),(39,8117346603139205382289),(40,129757540393166),(41,7637789812264182923399),(49,114363102011531),(51,842269348726972551),(52,1040445877024596103),(67,114910240563337),(69,132506319282315),(72,117269494288329120636485649),(73,72845418363038630533013646),(75,14765400237),(77,1080966727188471920),(80,116560246309013),(86,1116994966062047287),(87,40213487833089871499438319610413367443),(90,8117382631936224346265),(91,15168282794),(92,13557440685),(93,4239521313466557384883049461858440),(94,6899906538517656944782),(98,74961887142613322904313953),(99,9187505493132019638479),(103,8892357587952868163744),(109,963870386017198219),(110,1089957430748471393),(113,66498926686394856932319372),(114,1089970077414260859),(115,56524034381555443589931159),(116,3800308532600855978026),(117,851278747542053002),(125,9150675057029188059336),(130,8486466158036507517062),(131,14362001441),(142,102816082608263),(143,85772108693537),(144,74962329859956496182665248),(145,16241279009),(146,70376932360254),(148,463044587274578749403039490102),(150,720660613043462279),(159,8929066404871635353739),(161,644071375254192175),(164,1085492868549247164),(173,65289410557456870878118033),(178,123314123386405015691821122),(179,576527830096863294),(180,1085492868750647441),(181,91819019944070),(182,94018043199622),(183,98416089710726),(184,124804368777350),(185,14315123789751604543522),(186,92918531571846),(187,95117554827398),(188,99515601338502),(195,72846340947973834312122568),(197,129757473112221),(199,1085494515534741673),(206,819750800968704134),(207,544983388365709337),(208,1121528814205984976),(215,5050924171335154380814745243877408),(220,33247747701406211737231398),(221,1121528813668892750),(222,396364601467789337),(223,792729753295634571),(224,96218878451854),(231,72846488431846734121148561),(235,1067478468093370536),(237,515044717463179285298995609736),(239,544755278406032920444406988938),(240,14362820694),(242,121502545149984),(243,1067419639724433455),(245,8892393618399490187463),(246,33249260347934903093248014),(249,842274297670394003),(250,62871558931738411075223692),(257,14315123789751940145186),(258,932347939015483537),(261,74962329823944741661581409),(262,118211392774289),(263,1040445325121503367),(264,75264524628592571142758605),(265,75264044999739154615623868),(276,67706708789828976325885984),(277,131953275027600),(281,15838961803),(283,4722911452513444487200),(286,119309226336310),(288,131953878589552),(289,4722875446807511826479),(290,6715335505092386275382),(291,508966138030972975),(292,1089971177462849682),(293,1089973376486105234),(294,851282596570955932),(295,100616052621459),(300,73148535058974399290679388),(303,8929043883023127167001),(304,1117025764334338260),(305,134700644655253),(309,129754922918058),(311,12416393279),(314,8707854065085257736224),(315,62568811071597777008279690),(316,1008919575892967457),(317,7896138809287613014158),(325,1090003059407208495),(331,8892371100401353334960),(332,1117024664621465777),(333,7489927596308643373082),(335,14429921343),(336,79171347496993),(338,132506252443793),(339,15839207605),(340,1116995522328051832),(341,74962330049162661013184601),(342,549472143847800858),(353,1089990421130395695),(354,1085497267870728368),(356,123616354679154344234074141),(358,1103501218134016168),(369,544965794635972625),(374,599232799203086725201732698144),(379,113809789468817),(389,534854176828936409132123234440),(390,1117025213773193430),(394,1080966725309087856),(399,124258706907275),(401,576514084792041504),(402,2596448044913133964965615501705248),(406,131953543487662),(407,123709554925713),(411,1040428282691272873),(412,34088887451680),(414,544969643799281696),(415,8188207151),(417,87971467477131),(423,85772108251169),(426,8188182590),(428,121509793718447),(429,599232799203086725202068299808),(430,15101026461),(432,113809990828177),(433,544969643799085081),(434,4908853198905425678483894095659055),(435,495439944778039310),(436,495439394686681102),(441,74960116115567355374207008),(447,66496823744058005826723980),(449,8929309622895510143090),(450,4722875442960026304529),(451,1026942225639629000),(452,599219199820696807733807415328),(453,4243188036150737166358),(456,15101264029),(457,1085492869623120032),(458,1026937277300465809),(461,102816082608270),(467,1089997565070295151),(472,125359426830481),(474,1080987069898670224),(475,1008923428546789520),(476,7637848362908904669318),(477,1121521666642018464),(480,8302030242499689455758),(481,5387097863744825597977),(482,16174940329),(484,133055739748507),(485,1085491767695327406),(488,1090003616209961129),(489,73148314058376916279115823),(491,557138306314228841378277933192),(492,136901680382006),(493,1121531013564604623),(495,48384350765126),(496,48384350765078),(497,123709823721629),(498,8929309622895509848178),(499,114912589373578),(500,819754099772031030),(501,414381198463688733),(504,69519949787681691047231542),(505,1117025764669923533),(506,73145620450888353038327840),(510,73148904444273018004947105),(511,113812004118673),(514,1121521666105204940),(515,576514084792107040),(519,1121521666105114777),(520,614091105974070521880817033383),(524,8929237560902082846834),(528,7896048720800377847894),(530,103366643785882),(531,517946396431851546),(533,549489738181591066),(534,549489187821797402),(537,720662262109593742),(540,8855364967280755064879),(549,14765433011),(550,123705595445390),(551,576491541783379985),(552,517963990832963654),(553,69520134529876093897367686),(554,463918595744325646),(556,1013430876330262673),(558,8117121401712728801312),(559,4722803382616336891921),(560,576514084523606048),(561,102816753819818),(562,12215238702),(563,100066296062006),(564,576527829425578046),(565,103366643810479),(571,11745411211),(572,4722645736286333435929),(574,1859799),(575,53332488618016),(576,114905475416096),(583,1085497266461343889),(584,1049399193229869094),(585,3837386685927263756335),(593,133056142303399),(594,8486511180284925698087),(598,1085492319867273425),(599,1121528814205984944),(600,6899870498174692081802),(601,132506319282351),(604,7674777888649570017451),(605,576514084792041501),(606,1080980472493310064),(607,1117024664621465768),(608,1080992019110232245),(609,1117020816129196200),(610,571996610170284746407102693518),(611,132505916629149),(616,74962293182703809685225672),(623,1117025214175510701),(635,316949526463956654768890773536),(636,100616052613262),(637,842207218937102353),(639,34088887386144),(641,56523997470041351514079371),(643,8188182587),(648,1085492869622636697),(650,132506990485703),(652,1117025764334076089),(653,9187505493132220924064),(657,508960090113040416),(662,13960339595),(663,65289927305010855409795206),(664,7637794319713375928374),(670,1103514963841310900),(684,16174883015),(689,123155504037921),(690,125359426756761),(691,53332220182560),(692,436899196600541213),(699,8892357587952331227305),(702,125359426314385),(710,70376932360251),(713,123707608768662),(715,132505983885485),(717,1035907086716551217),(718,3800385093794521276433),(725,14351864145614343323654),(726,8486466158039661658246),(728,136129065463174158265326177157794008154129),(729,842273747377537171),(731,96218006110347),(733,1876156),(734,4243142982560129671193),(735,133054732394574),(737,3187015),(738,80273610948675),(739,1035908187906162790),(740,4243215057748501389391),(741,34760712756848120325087279),(742,1089951383434608754),(743,68010010295535687903150113),(745,1026919683100868776),(753,1090003616210059433),(759,684627416971264024),(765,544969643799273504),(773,702641815480746012),(787,1085492868750647503),(790,837749804301860922),(791,1080944184179867760),(792,927821796849270862),(793,123708548259985),(795,463901001410535438),(796,123153356161078),(797,16175136944),(798,1116972981198831736),(800,513463689807577113),(801,113810192122001),(803,436896998114123801),(814,842258351462817825),(831,9150593984536695742522),(886,16175112400),(887,131956832059503),(888,125359158403281),(889,113813010628689),(890,113813011112078),(891,436897548205604886),(892,131956831797359),(893,576490991624912913),(894,4058747620858488348719),(895,9150621011627119288416),(896,9150621011629736509529),(897,9150666047626010296409),(899,576523981604741182),(900,12215238719),(901,132506319282349),(902,576521231550365755),(906,8892380109248801398926),(910,4722875423716157022240),(911,16710811702),(912,1080949679992873053),(914,1080949679992578107),(915,113810192146567),(916,14429929535),(917,517946396499173398),(918,12483674175),(919,1080977169931051089),(921,299615645720186729164356059168),(922,1094477525801844870),(923,123706803404945),(924,118209782169742),(925,4464621033075656671270),(926,4722911480553876947000),(929,16175136976),(930,1085497268139466959),(931,16175087818),(932,123709018415257),(933,1085491219751624864),(934,118208238657678),(935,5276264235128024588330),(936,1103448986633388114),(938,113811198836890),(939,963850593868234838),(941,1013428123927216264),(944,576493741612072992),(948,80273610948698),(949,1008886590141939808),(950,837755852756664378),(951,15167914123),(952,1026944424595808416),(953,1026944423991443609),(954,16175038645),(955,125359426871496),(956,1089970077414260850),(957,1089938737439580207),(958,680106771759169623),(960,15839494325),(961,130303873360014),(962,1026944424327389391),(963,4722614206689821532177),(964,113809789468807),(965,103915594293390),(966,1876188),(967,73148867037304135663345696),(968,819735405792378934),(971,9150593984536427307062),(973,1117015865104793657),(974,113811198787734),(975,113810192179339),(976,113812004143243),(977,8301854576272678174774),(978,113811266068650),(979,78624410157102),(980,7490202348875288789131),(981,87971266240659),(982,102815075868819),(983,102814740168794),(984,102816149790886),(985,96217603424395),(986,102816082477195),(987,8412710712440176369806),(988,129755929600175),(990,133606502359210),(991,1085492869623161041),(992,4501523518525920698394),(996,564568667813843078033297686688),(997,1040432130981970062),(998,1089997560506671187),(999,1035930179346415677),(1000,1089973374874959933),(1001,842269348726947979),(1002,783706608773414958),(1003,1035945575864721494),(1004,113809252540462),(1005,9150670557827942449320),(1006,846779546565255338),(1007,9187505493131415257245),(1008,8892393617298837430416),(1009,9150593984535890436142),(1010,13557538989),(1011,4501523521823851372599),(1012,4464503913093844484121),(1013,1040445877024571527),(1014,517946946456313882),(1015,70376126898235),(1016,118208037339289),(1017,136351858475181),(1018,118211392782471),(1019,75264524628598619060306077),(1020,833263249520951440),(1021,96218677321870),(1022,517946396499173414),(1023,576493191654801437),(1024,87971467542675),(1025,123160135016604),(1026,85768417263649),(1027,102816753819802),(1028,8486322025257252348046),(1030,842258352066740240),(1031,752161617823416390),(1032,73146911993221933660700786),(1033,968374536943911051),(1034,8053899350),(1035,16711041110),(1037,7651115062),(1038,6309281903255692124174),(1039,56826413369817163788238870),(1041,936862532081139847),(1042,534854175943384603354314457224),(1043,279253416017076246),(1044,127007553347719),(1045,797207506949996576),(1047,797207506949963808),(1048,508960090112655377),(1049,136349642858551),(1051,132506453745868),(1052,8744333213820420489264),(1053,2040035),(1054,16242229475),(1055,113810192121991),(1057,15167873163),(1058,72846488503903778604712080),(1059,15167774859),(1060,66524144861216),(1061,16175087786),(1063,132506319438028),(1065,102814740168732),(1066,102816149790862),(1067,1859767),(1068,657603620183785518),(1070,16376537308),(1071,96218006102151),(1072,7315628093),(1073,1085497268072218825),(1074,851250702478344224),(1075,8265073675916987793558),(1077,1085491220020134095),(1078,53332488683552),(1079,131953073455153),(1080,131951059410991),(1081,56523849801488973426728974),(1082,8892353081597884260434),(1083,113810661916807),(1084,111611168825483),(1086,517963990765715478),(1087,74962293209726508034818248),(1088,1085494517682217105),(1089,1026944424662982860),(1090,851282596235452572),(1091,123709823778973),(1092,14361845782),(1093,1121521666642092236),(1095,576522878737309728),(1097,12550668445),(1100,113813011087535),(1101,8486322008206566809616),(1102,1040428282691068039),(1103,1085492869623087313),(1104,87971266175115),(1105,1085463728806281351),(1106,118210050629785),(1107,123709555318944),(1108,9150598488137598763160),(1110,1094477526070542490),(1111,123709823721632),(1112,15839469781),(1113,129757540491469),(1114,792729753094414482),(1115,5792962266562240233496),(1117,6899884020518647644294),(1118,56523739193092021818949664),(1119,8486430085806564032559),(1120,123705394077835),(1121,34760196392146287500435482),(1122,133605428469948),(1123,553975743206653977),(1124,8412539549811450396807),(1125,123707608735891),(1126,9150675064176080535726),(1127,1026944424662892697),(1128,72845455022300008533983257),(1129,134702725243050),(1130,118208238690451),(1131,4464621029226963206169),(1132,114363102093451),(1133,8855473083357954695207),(1134,7895990143215137570841),(1135,56523849801488973494083598),(1136,4722911444265227984913),(1137,15168299213),(1138,114363102445713),(1139,118207768830094),(1140,1040445325188653191),(1141,436896997308817433),(1142,113262248517807),(1143,123709823844505),(1144,129757540368588),(1145,3579078226248483471389),(1146,3800425643785434161174),(1147,129755929501835),(1148,10738679823),(1149,824225258772578393),(1150,544997684231815238),(1153,549471592951029786),(1154,10335993889),(1157,133606502310101),(1158,8892357563210836279438),(1159,125359158263965),(1160,100615851294873),(1162,123709354016928),(1163,103366643826845),(1164,66498742218954119836795020),(1165,123708816728209),(1166,72846488431803294082859040),(1167,810743601982406719),(1168,113812742340747),(1169,102265051635847),(1171,123709555286161),(1174,103366643761291),(1175,1089975025887764626),(1176,824254399454986286),(1177,549505682375450686),(1178,1008919576698273825),(1179,132505043869835),(1180,118208238592135),(1181,1090003614935138505),(1182,123709487784078),(1183,1080987066341130273),(1184,9150670553429560631465),(1185,819741454247182390),(1186,74962256262121486197055520),(1191,129757137477805),(1193,1117025214175707324),(1197,9187564041576979857568),(1198,6899906538516784431238),(1199,8929066404872709161106),(1200,14765482157),(1201,16175014089),(1202,136903963140277),(1203,132506252288160),(1204,8929070911221921120426),(1206,136351656902713),(1207,797232803033186448),(1208,1013427025824710702),(1209,1085495068847775956),(1210,4722803382066648186909),(1211,102816284008602),(1212,544988887132012576),(1213,8892393620597372199057),(1214,16376365229),(1215,1062974870412394684),(1216,134156593365165),(1217,113810192154769),(1218,5756041752418271895585),(1220,8486322025257252274310),(1221,8707890147764991549640),(1222,932325396946477102),(1223,94018647244934),(1224,614085967227477740884092215383),(1225,4722803379867624931353),(1226,12550815883),(1229,4722875423716425334801),(1230,52896777140706607632973856),(1231,4722875423716425457696),(1232,1026944424931295389),(1233,851283146058317978),(1234,102816485294234),(1235,842269348324294791),(1236,132502896590993),(1237,129757473317052),(1238,1085481323207401670),(1239,114363102445743),(1240,12483674158),(1241,927841586246377526),(1242,1049465718582927530),(1243,103366643802266),(1246,644075225155715142),(1248,7674777879852872949902),(1250,124258639757450),(1251,3800470679781707800623),(1252,103366643761299),(1253,132505111339181),(1254,1103514961828012178),(1255,98416425296010),(1256,8929066404873044705419),(1257,118210050654355),(1258,932341341543014539),(1259,1117025764669620397),(1260,136355683721389),(1261,6899906535768877908119),(1263,98416425255046),(1264,508936997617008665),(1265,788210208669253766),(1266,1117025764334076084),(1267,118207634554970),(1268,4722645739035045396497),(1269,83569394008097),(1273,995365892903272480),(1274,788210208736026657),(1275,118207634554904),(1276,810742502202212376),(1277,1099001468609331356),(1278,62125561430030),(1280,6530723896934036406297),(1281,4169459590705384341518),(1282,100615448510550),(1283,932341341542989959),(1284,6161707950666083065898),(1286,8412728726288862544029),(1287,84122774093914),(1288,68917073748276913007493262),(1290,1008891537675518010),(1291,103915594293383),(1292,15369453742),(1293,102814606057614),(1294,99517547561103),(1297,1026933977020448906),(1298,123705327009934),(1299,101716571013289),(1300,10268844167),(1301,8929066404873380405418),(1302,96218878623886),(1303,15168135341),(1304,15168037037),(1305,96217603424391),(1306,842269349196808334),(1308,62266284428242797739458694),(1309,103366643679386),(1311,932341339932147846),(1312,136905507045564),(1313,15235178663),(1315,102816284008595),(1316,1017926778034184330),(1317,126456051843135),(1318,126457662529583),(1319,1026944424327389329),(1320,96768768532615),(1321,132506319184045),(1323,136905036882101),(1324,8892357587952868196564),(1325,16376537276),(1326,4243192539750297198647),(1327,53330005327897),(1329,7969714099905612644415),(1330,9150548933144977547322),(1331,783709904019308590),(1332,83568655515672),(1333,9150548930945954291766),(1334,120960306487484),(1335,1008923974476701785),(1336,1117015867252736089),(1337,84122774093878),(1338,1080981022584717456),(1339,436899197137412125),(1340,8929233021562488823895),(1341,1085491218744606873),(1343,118207835955342),(1344,842264949606695046),(1345,6936818041062713122950),(1347,134702725243055),(1348,8855364996965891448886),(1349,73147612721771263569043518),(1350,4169432588351288246319),(1351,8412728725739174199456),(1352,1103507266723184821),(1354,1121528814205788361),(1355,517963990832963606),(1356,62126165450784),(1357,4501523517975896342554),(1358,495422350444281870),(1359,576490992094674969),(1360,725149912912068656),(1361,1049465170437791912),(1362,72846488431799445792161824),(1363,4722803382617142657056),(1364,16174940336),(1365,114912791191690),(1366,1876174),(1368,100616052646035),(1369,842273747377438855),(1372,96768768565387),(1374,96218006134923),(1375,100616052621465),(1376,1085491767493902508),(1377,132505044328583),(1378,824254949210833034),(1379,95667712679960),(1380,8265069165717538734161),(1381,4243161012353009967130),(1383,5030636814202585928514251344511032),(1384,8412526041763293757582),(1385,828762948696924295),(1386,1116991675178483832),(1387,1089950282312196145),(1388,1035945575932084363),(1389,100615649910926),(1390,8265105178570498179094),(1391,8929233055646141317142),(1392,896269658066968598),(1393,914331341415440526),(1394,103366643605651),(1395,132505916514461),(1396,74961296806285408341508142),(1397,1026944420635943057),(1398,8412728729038313152669),(1399,36573806464478319221088278),(1400,100616991866926),(1401,124806650757288),(1402,8412557571359201657000),(1403,1026919682631073959),(1404,8929151952371149840465),(1407,1026919682631098536),(1408,16242204855),(1409,4464630029828476837910),(1410,4169459600052776476686),(1412,114363102224523),(1413,576493740806635537),(1414,833236302962098193),(1415,819743103312715800),(1416,13893214378),(1417,927840490828922958),(1419,569508637365048019613859307578),(1420,8929151952371149299727),(1421,73145915751936266257612914),(1423,9150422813660022513722),(1424,810742502202146832),(1425,1035926881885814886),(1426,9150620988537844391975),(1427,4722875422616846598161),(1428,8892357580804700209309),(1429,1089951383904444530),(1430,896279553872953431),(1431,4722875423716425531439),(1432,36573806464468972835561497),(1433,544997681010171936),(1434,1080965627274182828),(1436,594274089419844137426158207116),(1437,86321931640974),(1438,73148867100368275818135599),(1439,792729753027199111),(1440,680106769611423799),(1441,132505916629165),(1444,1089955232597753970),(1446,87971467567251),(1447,96218006110353),(1448,131955220668463),(1449,96768768458891),(1450,932341891634380939),(1451,10537279627),(1452,1116992772810154000),(1453,123709018079389),(1455,576527827814826031),(1456,614073270923579870046956412960),(1457,123156980039743),(1458,8412728726285708402833),(1459,544999333096521784),(1461,123709555343513),(1462,783706608773414975),(1463,73148498516796158119698478),(1464,73147612721771263568625711),(1466,53330273763357),(1467,8265136755452319170704),(1468,977344347165614102),(1470,85771571437601),(1471,544992736026746935),(1472,1117005969499996217),(1473,132506654736553),(1474,9150404814659709632569),(1475,16174882992),(1476,810742502202245148),(1477,544969643463671840),(1478,114912724074666),(1480,842274847426166938),(1481,508940846511816736),(1482,8412728728488490205391),(1483,100616790794378),(1485,8486344547104015368326),(1486,68915671611061580860604555),(1487,1026919682966642856),(1488,1049464069583937707),(1490,1080947480969617441),(1491,7933036814227859529863),(1492,16241868923),(1493,102264782938136),(1494,133051108515864),(1495,102266796204086),(1496,98967590600794),(1497,837749804301860987),(1498,8855473044873370263623),(1499,8486186877131357364311),(1500,1062952876958261403),(1501,8855139800492855271457),(1502,103366643761309),(1503,131953677680751),(1504,124258371461259),(1506,113262180917326),(1507,1103514962096447634),(1508,118209245290641),(1509,8855401009271242760281),(1510,8855328947281171587153),(1511,7896044216647773003834),(1512,100616052547719),(1513,87971467542667),(1514,9150512881256066572303),(1515,702640713217318928),(1516,134155184054453),(1517,133053188816998),(1518,123157584068704),(1519,102264246067216),(1520,3800421136337515962385),(1521,8264848490437457002592),(1522,74961702814824861019668632),(1523,5030631860934444735308793803636880),(1524,113811735707783),(1525,4169428079254035374094),(1526,1035913683047768091),(1527,842273747645841542),(1528,7600743172038122463310),(1529,85771570913305),(1530,1080947483117223969),(1532,1035951073422860384),(1533,126456320450662),(1534,1080990366889271354),(1535,1080990369439408224),(1536,74961665921321318558793817),(1537,1089994267609227360),(1538,1080966173405634672),(1539,9150666047630171045977),(1540,1116994970424639603),(1541,1116958684795871261),(1542,1117024664419237999),(1543,4169428084752130891790),(1544,544997680473178137),(1545,594257163425198727807384281120),(1546,121509860958346),(1548,842273747041992855),(1551,837753100084658209),(1552,824245053807550609),(1553,8855473063568490938479),(1557,131953073193023),(1558,102814606057617),(1560,96217536315537),(1562,16712040618),(1563,837770144125821017),(1564,16711524522),(1565,927843786075037774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfec1468acf0dcd 0x215c40d86eb0966 0x97c132854f0a8a 0xd9212fcba90b12) (w 0x27421b2caf90b22 0xd9432f84cf10ae 0x134c19d8347008e 0xd9641c85bf1752)) (q (w 0x2be417c85910b12 0x11c2214c6330dce 0xf4a21bc44302ba 0x16540f443d38832) (w 0x6dc1b241e98b22 0x151437541e983d2 0x116e146867706cb 0x14060918a9913c2))) (q (q (w 0xf941e2896f1551 0x168c28086e68b47 0x11b423981e302b2 0x1ddc3a48bad07a6) (w 0x16be36d83d308da 0x1dec2c8858903d1 0x293c3c281e99632 0x1b9c36d843f0876)) (q (w 0x7a22dac5af06fa 0x7a61be82f90756 0x16241d984e104e9 0xb0c1d842758dce) (w 0x1b6c0f48275149e 0x2eb20f4c6e70246 0xb0c3b881570a02 0x16d40f486db0f0a)))) (q (q (q (w 0x5220f4c6e70b5e 0x16542c483a910ca 0x168a13ac77b0db6 0x11cc3bb8383039e) (w 0x136c13a83d308da 0x78c09186db03d2 0x290c518822c83d3 0x724093839b0ff6)) (q (w 0xb0e12f8bac84eb 0x11ac15c8275136d 0x2ea40f4865f0392 0x136c1f2858284eb) (w 0xe0e250883c85f3 0x56413a43a98736 0x7a432f81c905f2 0x231c09442759752))) (q (q (w 0x1f409381751446 0x1fec5d6807100ee 0xb3c168877902ae 0x1b1c36d82750582) (w 0x7a432f81c90246 0x68c1cd41299752 0x3ea0d1c1c903f6 0xb0c36d8415083a)) (q (w 0x7a432f88af08de 0x10643bb42758252 0x10a2161c6db04ea 0x1dc430383ab15ae) (w 0x1b9c161825f08e6 0x4a413a877707ca 0x2ea40f4865f0392 0x20ac19b41298db6))))) (q (q (q (q (w 0x5344e4883d0582 0x1f42f481751492 0x68c035807100ee 0x4a436885950b12) (w 0x3920f4cba90392 0x160212fcba912c2 0x7a412f82cf11a6 0x1cca0f4cba90392)) (q (w 0x16542f4814d071e 0x1bac105825f8b22 0x2ea43ba89650dce 0x43bd81290da2) (w 0x1b4213ac59503d2 0xb0e0f481290416 0x1b8c2a280e90ced 0x7a4000877b0a82))) (q (q (w 0xb0c12f40e98b2a 0x4a436880e90dd6 0x16540f480010ef6 0x10d425d40e9836e) (w 0xdf4169862104bf 0x1b9c26d83c50b06 0x16240e28aff01d2 0x1b4436386db1752)) (q (w 0x97a074c2750252 0xb4c1e2862106fa 0x136c4b085830ef2 0x1b443638ba90b12) (w 0x55453c425f8252 0x15440b84071672 0x3743108961086a 0x18c588806d0586)))) (q (q (q (w 0xe041c785bf0bd2 0x1b44363858906fa 0x3a45d481e90252 0x15613a825f0dce) (w 0xc8a031c2d31779 0x188421a814500aa 0x2ea42c480e900c6 0x15609486d10d8e)) (q (w 0x3a62ca858905d1 0x16fc3bd82050cbd 0x1b9c1c783810bd2 0x1b445d4837d1552) (w 0x20f20f4c2010252 0x15ec3bc84cf066e 0x72423582cf05a2 0x16240f48322840b))) (q (q (w 0x15421781290da2 0x1b442c4832283d3 0x97e02a842f0252 0x97c1be874f06ed) (w 0x132437382470b7e 0x1b442c884d909b6 0x165400081e90252 0x20ec4c54275836e)) (q (w 0x1b4436d80dd1006 0x1e3a06ec0550252 0x16fc60a84cd0bc6 0x10bc09486d101ba) (w 0x5f45d489e5039a 0x15413a857f07aa 0x2ea402a820501bb 0xe3c10585e88587)))))) (q (q (q (q (q (w 0xbe609486d104be 0x295c17c82c50dcd 0x2bfc02a820504ea 0x1b6c5d481c50586) (w 0x16540f4858910ca 0x16542c4886484eb 0x25a2162c1e90587 0xf4e5d482f98a8a)) (q (w 0x1b9c1c785e90416 0x4a4368837d1552 0x9d45d48055040a 0x1b442c48323058a) (w 0xb1602a842f0252 0xf960c0817d1021 0x13642ba840f035d 0x140413581210c0e))) (q (q (w 0x40f486db0b12 0x15410283e50b2a 0xe042df8b111752 0x4a436882c504be) (w 0x2e1c0a4412184ea 0x1b9c102caa9035f 0x2ea416282cf0242 0x28a430341218db6)) (q (w 0x2474084828d02da 0x14e40b482bb0dd6 0x89457f83d504ae 0x16542c480dd0afe) (w 0x136c09080550db6 0x7a41618ba9039a 0x150412c86ea82d3 0x16240b4884b107a)))) (q (q (q (w 0x15421781290da2 0x17a422f81ba82d3 0xb4411089d70b2e 0x1b6c5d4858902d2) (w 0x15421781290da2 0x30e44ec41698242 0xf4a12bcba9038a 0x95c11380dd065a)) (q (w 0x15b206ec12102d2 0x3742bc886d07de 0x15421781290da2 0x95c11381ad166a) (w 0x8ac105812102d2 0x4a436881690dce 0x7a407440dd8242 0x86413580e482d3))) (q (q (w 0x2ea40e484db043a 0x7a610785cc835b 0x1ee4119883d182a 0xe6a105c1c9099e) (w 0x86c4c688111382 0xe3c1c085e90b7e 0x82c271825f06fa 0x26dc4e481ad0dce)) (q (w 0x78c0e481690582 0x4a43688ba901ba 0x156091812100aa 0x3760a080630c2d) (w 0x177c51487af169d 0x72402a856f01ba 0xe12090c1391752 0x288a094c589085e))))) (q (q (q (q (w 0x27340d1803f04ee 0x5a64b08581045a 0x26dc09086c10252 0x1b140e489c90572) (w 0x15bc5d4846b035a 0x11aa094c08100aa 0x272415c89b702d2 0x14f44e641698392)) (q (w 0x7244e482b911a6 0x25a407380f28417 0x8b40be8a270356 0x284105857f09c6) (w 0x110c21f843b119e 0x20409486bd02d2 0x72415c89b70d82 0x1542b7846b035a))) (q (q (w 0xbc07b40819752 0xbe0b08777119e 0x2865d480631005 0xc141e7815501ed) (w 0x118c12a802f0142 0x39422583590d82 0x2042ef821b042e 0xae402a856f08d6)) (q (w 0x1eba017cba90392 0x2042ef802f004e 0x2ea402a856f136e 0xcdc41e8a48805f) (w 0x72410d806f00c2 0x266c36240618346 0x16240fb81a70c76 0xb0409081c90b2a)))) (q (q (q (w 0xb4407280610bbe 0x15bc5d4802f059e 0xbc160882b00aa 0xbe09085950b12) (w 0x2ea416782d101c9 0x177c10a86c48103 0x2040d380610c76 0x15bc100846b03ee)) (q (w 0x2865d481c900aa 0xb0414682f90d91 0x177c0a382e905d6 0x16542c4817d00c2) (w 0x2ea40e480550ade 0x186050802f175a 0x15bc01f80770ed1 0x2044e489b700aa))) (q (q (w 0x2865d481c900c2 0x2bd40cc883d1461 0x19ac142826681cf 0x2841cd818901ce) (w 0x18404082b9045e 0x1542b786c10b2a 0xbc5d68ba90392 0x20421280e4805f)) (q (w 0x241417540619752 0x6c431d86c50412 0x2a405280610352 0x1542b785890492) (w 0x94413f85950002 0x1b12030c273005e 0x223c36240a19532 0x136c4fe86c481cb))))))) (q (q (q (q (q (q (w 0x6dc157854513ca 0x27a2073c23500ae 0xaf42ef82c101ba 0x16243b487af00be) (w 0x402a856f1752 0x232207bc595005e 0x8fc07380f70006 0x1542b786c11752)) (q (w 0x39e2ca802f0002 0x37407683f50d89 0x203409584db0026 0x95413587af024e) (w 0x2ea44978249057a 0x1842ca802f0002 0x1542b780e70cd6 0x290c24b81b481bb))) (q (q (w 0x27140428089107a 0x2c2c2ef40859472 0xb04040808500da 0x2944e48131120a) (w 0x37400280090152 0xbc0008ba90b12 0x1542b780610b2a 0x1944388a9c80c3)) (q (w 0x16444e6816d14b6 0x15c2ca802f0002 0xabc0e681b701ce 0x280a042cba900c2) (w 0x15c2ca80010b22 0x2a60178061036e 0x296c4f283db00a1 0x1b1426d85e3078a)))) (q (q (q (w 0x21411c800d0152 0x71402a856f0d82 0x1865d48061055e 0x2e0a042c04307cd) (w 0x6dc41e8a9d0402 0xf1404284d3099a 0xbc00085910102 0x2a626d80570b2a)) (q (w 0x42461688730bbd 0x3762ca80010b22 0x204131841713f5 0xa407680f50d92) (w 0x1da4009827f050e 0xbc02b8a0f01ba 0x1844ca80550ade 0x39e5d48103024e))) (q (q (w 0x9fc073827d0cd5 0x81c46f801b05d6 0x3743b480650bbe 0xbc0008995141e) (w 0x1842c480570b2a 0x1542b78ba90b22 0x233c21f85808037 0x3b407a808104c6)) (q (w 0x1542b786c10052 0x3ea014cba90206 0xa2073c4150836 0x237c093801b161a) (w 0x81c00985910b12 0x3743b480650bbe 0x1844ca8057141e 0x402a856f1752))))) (q (q (q (q (w 0x185a00dc595005e 0x6c48281410206 0x3743b480650bbe 0xbc02a856f141e) (w 0x2ea4030899500ae 0x1af41ae86168037 0x245a014c9eb027a 0x207440640dd85a6)) (q (w 0x16442ca82bb0572 0x2a407240f780ae 0x2eb401480f70582 0x2ea42c480610036) (w 0xbc00080550ade 0xf44425401b8b2a 0x18610082090d8a 0x16245d6802905d1))) (q (q (w 0xacc054c0610582 0xbc00080811752 0x39602a856f0b2a 0x3945078aa10269) (w 0x42c482b300c2 0xb0400d8595005e 0x2045d480550ade 0x396507813680c3)) (q (w 0x3de2ca8589133d 0x2e0c31d84b70aa5 0x3a44f38b970402 0xa407b86c5026e) (w 0x18415f80e5175a 0x402a856f132a 0xb0400d8595005e 0x2a2030cba90102)))) (q (q (q (w 0x2045d48061055e 0x15bc2ca802f0002 0x32c09f408180aa 0x2040728a1b026e) (w 0x1542b780610562 0x24b2030cba90036 0x20c43624081839a 0x1af409c88571096)) (q (w 0x177c5078135144a 0x286c04087691452 0x18402a856f0036 0x23ec36440a99752) (w 0x289435e80a90a8a 0x6c0308081141e 0x2a602a856f1752 0x1b141c789f30895))) (q (q (w 0x2a412489cd14b6 0x1af409c85890572 0x177c5078135144a 0x18404087691452) (w 0x15bc5d4801b1436 0xdc36140a980aa 0xa0416586c90a82 0x162417582e905c6)) (q (w 0x81c35f85910b2a 0x40c30b82a30bbe 0x450781350272 0x286c3b48a290b2a) (w 0x2ea4030808101ca 0x1542b7802f0036 0xa4c1478bb0806f 0x3a4504827c81d3)))))) (q (q (q (q (q (w 0x71415a80370cd6 0x177c10380a9036e 0x3943b48a0f1452 0x1542b785911436) (w 0x6c2ca802f0002 0xde5d480610102 0x133455283991555 0x304436284db12a6)) (q (w 0x185c364813d051a 0x457a80dd0a8a 0xdc5d68595005e 0x184040854f107a) (w 0x15bc3608ba9038a 0x6543d740a980aa 0x4da072c2bb04fa 0x2e5c05480e5056a))) (q (q (w 0x20400d80550ade 0x1b12054cba900c2 0x212c26786c903ce 0x153c41e86c30a8a) (w 0x2a42ca802f0002 0x1c72054c0550ade 0x262a072c5950b12 0x13341ea8c151586)) (q (w 0x20426d858314b6 0x3de09c813481d3 0x4090c9e10d89 0xdc5d68595005e) (w 0x1542b780a90cd6 0x125c4bf87428253 0x273441e80dd1006 0x136c2c18a5b01d2)))) (q (q (q (w 0x1da405486c10252 0x18404080550ade 0x125c4b941299752 0x136c07489ab107a) (w 0x436081290242 0xdc5d68595005e 0x2043b480a90cd6 0x1542b78ba900c2)) (q (w 0x15bc0148ba88153 0xa601b8bad00aa 0x42401bcae5026d 0x2ea400d80290152) (w 0x394362401b80c2 0x340d881a90c76 0x4244e48807038a 0x2e2054c27f0d82))) (q (q (w 0x12bc5d8835f1556 0x20f42f180330342 0x3a415385190ad6 0x20436084db14b6) (w 0xa405487690142 0xbc00080550ade 0x2ea403080810b2a 0x49200dc01b04fe)) (q (w 0x6c09240298df2 0x246c0af851a805f 0xd4401e40559342 0x1861a58b8c807b) (w 0x197c3288a970ca5 0x11a43e683e08143 0x2d8c16f88dc8153 0xb7c09240e5958e))))) (q (q (q (q (w 0x1cc3e940e9803a 0x4a65e586ce8243 0x432a80e50715 0x2b2436740e58ca2) (w 0x13b436741618e5e 0x656461860c82d3 0x1b120d0c1c9099d 0x15cc35e41ad8716)) (q (w 0xe7c3518304836b 0x1e143ef41e78756 0x28c09a420b8cce 0x65210bc07d0eaa) (w 0xb6c32580f90206 0x65632985510ca2 0x17c402486f31325 0x1ce406589310ca2))) (q (q (w 0x4e411f87d9026e 0x65451d82bd0576 0x197c16d864b0b1e 0x2fc43342278c9e) (w 0x151400b40e581ca 0x32c09b80790a9e 0x1544072422b8b1e 0xb4c22b865f0456)) (q (w 0x65432982db0c96 0x39632f864f044e 0x3e41bb833b1595 0x1f5409a8ba70ca2) (w 0x42432989310fb2 0x25c43c2865f0216 0xb6c32586590b1e 0x19841fd80a0832b)))) (q (q (q (w 0x1ce405f85450ca2 0x28611f87d9026e 0x19642b285f10576 0x89e0ca82db0c96) (w 0x28616d80a10c95 0xdd4329830710f9 0x4dc05f89310092 0x2ba024c6510cbe)) (q (w 0x1243d387d91262 0xb4c0508551057e 0x1e140ca8227059e 0x19542b289710be2) (w 0x1964327858f01ca 0x19242a582db0c96 0x52024c2df05ba 0xe6a050c04905ba))) (q (q (w 0x36413d40af817a 0x1f405740bd80fa 0x4d40a9805281cb 0xa6c2d6405380fa) (w 0x1a040cac55103c2 0x152c345854f00a6 0x1f42ca82db01ca 0x16b2029c79d01f2)) (q (w 0x2f402940e58f52 0x42c0e38c1880a7 0x12402980a0844f 0x71c4ed812080a7) (w 0x1f40508ac50216 0x1f457141218092 0x8ac57088988457 0x48434181e1179e)))))))) (q (q (q (q (q (q (q (w 0xb6c05f80d90196 0x48602980490142 0x312115c5050459 0x153c2a2868d1246) (w 0x1e742c782db029e 0x1a22119c07d026a 0xa342c188d709b6 0x153c34385450d1a)) (q (w 0x58c2fa8111021e 0x1f409a879d0466 0x2b4a119c2db0d06 0x65c503826f056a) (w 0x42408189e302c6 0x1e7409a82330f6a 0x12403e80a10242 0x1f2c082405380a6))) (q (q (w 0x2340fe4105808a 0x3943e581991612 0x36456281050eaa 0x2362072c07d01aa) (w 0x2f3a082cab9011a 0x184434088f30aa2 0xb6c0cb8a81142a 0x28542a2804a8243)) (q (w 0x432119c58f05b6 0x1403e879d015e 0x87c2a7879d0466 0x4d408281510e6e) (w 0x416072879d00fa 0x544082812103f9 0x1cdc61881350272 0x1f402980e50f3a)))) (q (q (q (w 0x19f2029c0a10092 0x12405082db015e 0x25dc02440e580a6 0x14c33e8109047e) (w 0x1dc31880a105b6 0x1ed4024805301ca 0xb6c029867d0092 0xb6c113867c81cb)) (q (w 0x39406a80d10c62 0x12602980490142 0x1dc423889630eed 0x1bb2029c39d0dda) (w 0xfdc23040a1873a 0x41660886aa81cb 0x4861cc8311135d 0x1de2113c1811455))) (q (q (w 0x35409b423385a2 0x121c0eb423580ee 0x79e1d281e683af 0x223a11cc0ff1841) (w 0x110c44342498b4e 0x9560a78b4c84a3 0x2c1212bc5a50709 0x13a439d425989d6)) (q (w 0x3162d080c484bf 0x21fa131c8e70841 0x16ec4bf42678dda 0x9d647a804884e7) (w 0x7b213bcaef0091 0x4e42e741ed89e2 0xa3e0bf857684f7 0x2ea153c3011281))))) (q (q (q (q (w 0x107407340bb8662 0x73e1d081ce81cf 0x2e72157c0cd0a5d 0xb7c5b042b18216) (w 0x4fe004813e856b 0x13da105c6710415 0x1b41bb42c38b52 0x155406242c5873e)) (q (w 0xbe62cf873c818b 0xac20f6c2e103d9 0x1ec59f42b180e2 0xd2e0648a32865b) (w 0xd4616882cf15e5 0xd6633a85230cd9 0x18621bac2151725 0x1745f5438581fa))) (q (q (w 0xf4e60f868287a3 0x14221edc44b0ba5 0x1374028850d1742 0x8541924051816e) (w 0x2b60568662816f 0x2d9a028c051109d 0x1c0c4bc43258e06 0x4142fc43e58dd2)) (q (w 0x136412341058d4e 0x1aac27786e4848f 0xfd62a4801a87cf 0x135a20bc15117a1) (w 0xde20ebc4cd03ae 0x144c5804419965a 0x424011816a883b 0x132428544218736)))) (q (q (q (w 0x7bc26244258f4a 0x128426741ef8996 0x109428281ef03fe 0x1f44d787151132) (w 0x10a65da86a6884b 0x112e33185710ced 0x61e1e786f1030d 0x2df430c81410bc1)) (q (w 0x11a61c08688879f 0x125e013815501dd 0x2eac0a581b507a5 0x12de29f801a895f) (w 0x12ee35384550dc1 0x12dc34685730d91 0xfdc2a481e0899b 0x1f7c1d5805489c3))) (q (q (w 0x13de0cd81fe80ab 0x2280c4f101d1 0x153401a4519867e 0x14be274859a8a37) (w 0xb1c3e784e90c3d 0x1b5229ecbfd0a73 0x1ddc25e856b89d2 0x249a2b7c43f0876)) (q (w 0xbf437c806f0f6e 0x1be377856f072e 0x1ba437383fb0831 0xc7220cc5450a96) (w 0x15643bb431d8ab2 0x1d0a2acc6050c02 0xe7437687770652 0xf7418ec31d0aeb)))))) (q (q (q (q (q (w 0x3f40e486888aef 0xc4c20c842b0772 0x187c362836b06e2 0x15dc37786f90ade) (w 0xcec2c88443085e 0x1bbc36c856486e3 0xdc42ac831d0773 0x152441e431d87ba)) (q (w 0xc742ba87d7109e 0x15621b8c43f09ea 0x180a1dcc3710772 0xdac1dc84e90e92) (w 0xdae1b8856f0dde 0x9fc14281f30a61 0x162c17482eb0a7a 0x14bc37c86ef0b32))) (q (q (w 0x1ada0f9c1391846 0x1dc41b581f3063a 0xbf41878313064e 0x1bbc2b7806f068a) (w 0x1bd2037c44306e2 0x1bbc37c856f00fa 0x7ce2ba806f80de 0x7cc26d8aad03d5)) (q (w 0x25b4552406f80de 0x1d244b3854b0272 0x12b43bb853f07ce 0x136c4278aad107a) (w 0x7ae2cc843f0876 0x275c4c085211095 0x26bc112896f03b2 0x7ce1ce83c51552)))) (q (q (q (w 0x1ddc0dd8053039e 0xd7c1ce86ed09b6 0x73e037843f03d6 0x15bc1cb89af0df1) (w 0x1be0e786ef00de 0x30d20e7c4ab0925 0x3ba0f5c1d303ba 0x1dda12dc0f504b6)) (q (w 0xa3a13fc4430c36 0xba147c4db1216 0xa142fe431d803a 0xdc610e8b8286d7) (w 0x194a1dcc54513b1 0x152c1dc44198b92 0x97612e8bd88773 0x18242f5857d0da5))) (q (q (w 0x1b7c09e8141028a 0x1b4c0a685ea8857 0x80c0dc817289eb 0x8420b9c2810506) (w 0x111446241b985fe 0x17b40a285fe8407 0x52c09e86188423 0x13c437e42838422)) (q (w 0x14f64d088868a63 0x26a442f80c3131d 0x8922accc31169e 0x15d6554856f878a) (w 0x25da22fc01d08bd 0x22cc42745778e6a 0xe74438457989b6 0x4242d9457b873e))))) (q (q (q (q (w 0x1a1c52582df0cb6 0x196c3da85c705b6 0x162616d868705be 0x1624057c077015d) (w 0xb6c34382df0cb6 0x7407245899496 0x104620881fc8b17 0xd522c7c13917d1)) (q (w 0x1ec55945958092 0x1b3c60389788b2f 0xf1c07745998dd2 0xf1e3c683da81df) (w 0x1f8400384c908c5 0xc4c1cc89ad0e16 0x12142a5883d1546 0x12fa1edc54f0362))) (q (q (w 0x153c0d883db0a8a 0xa64196802887b7 0x740248545097e 0xa661af854b0036) (w 0x1872196c3f707bd 0x2a9c2178435098e 0x1b0c37286cd07ee 0x69c0d9802488c7)) (q (w 0x1e406a8ac30986 0x962a782990a8a 0xc42580eb12a5 0xc4c011802104fa) (w 0xa642a28597004a 0xf6c2a5854f107a 0x740248028804b 0x1242cb802881d7)))) (q (q (q (w 0x152c2a7801b003a 0x118c35a402986be 0x1b320d3c01d09e2 0x39635a86e501ca) (w 0x7402481a70249 0x153c1af854b0036 0x1514014839d0b1e 0x14240ee856e834f)) (q (w 0x12400081a70a1e 0x165c014802506be 0x1b4c60885fe804b 0x163c53884610b32) (w 0x741be83a1073e 0xd7c0248001004a 0x10d420b86228053 0x6ce0ac8be8834f))) (q (q (w 0x3aa14cc6f901d1 0x3ae2a5801b06be 0xc4e00d85010c05 0x1242c78a7111a1) (w 0x92189c31306be 0x69c20341b38366 0x29c418986c90da6 0xa407581b30b1e)) (q (w 0x1240008025003a 0x92014c54b06be 0xa62a780291452 0x94014819700cd) (w 0x6441140258a8a 0x19e2a5824a8053 0x9f2075c3cd01dd 0x152c00d406780ce))))))) (q (q (q (q (q (q (w 0x69e1048a8c81df 0x23da0d9c1b50d05 0x1d422941b5868a 0x13cc074424b8006) (w 0x97e184825e8627 0x18f21edc4ab16fd 0x4ba20bc0d701a6 0x268a229c10100be)) (q (w 0x71e54182b1038e 0x1b32230c15108a5 0x543844463976e 0xe6c03b816e897f) (w 0x5be4bb85b308ee 0x4cc2db80770c59 0x143e0ac8b4e898f 0x29922b7c157157d))) (q (q (w 0x93c263458f82ae 0x165e2a18034898f 0x1b4a28dc3bd0a35 0x166633685ff0fd2) (w 0x17322cdc0750c79 0x4242e645a18216 0x743ce8a8a8b47 0x16944e784b08b4b)) (q (w 0x25dc4db82530562 0x25dc32f44b18db6 0x169616d868b05be 0x16be03b80710b99) (w 0x32c37582770c0d 0x16bc09b8545017e 0x8fc35c854f0dc6 0xb7432f86770aa2)))) (q (q (q (w 0x169416d868b05be 0x169621a825684ef 0x19dc2e685af1565 0xb7408581090cbe) (w 0x9dc16d868b05be 0x4ca2d9c12504ef 0x1eb45958a290b42 0x16ce00e85b28b43)) (q (w 0x1c7437383a11551 0x7413b865f050a 0x16d41008a5e8b6b 0x9dc32f8b5f0d52) (w 0x19022dac01d0296 0x115c30385b994f2 0x6c2da86068b77 0xe8446883648b6b))) (q (q (w 0x197c145814b04ee 0x181c22b85b90036 0x16ca145c5b50cee 0x197c14586a909e6) (w 0x151433b428b8036 0x16d60a588e086cb 0x197c00e814b0f0d 0x17a42da86eb06ca)) (q (w 0x181c145865f003a 0xd96142845a8517 0x51c32f801d089e 0xbaa22dc6070bd2) (w 0x16e6091801d04ee 0x16e42dfc2011551 0x116c14586d1075e 0xa2c54c86e68517))))) (q (q (q (q (w 0x181c1b281230cbe 0xd9600d85b28517 0x136c554894f0ae9 0x15d44e589d688b7) (w 0x7413b82e88aeb 0xe645b845b98246 0x197c13b86db0292 0x197c13b8b3d003a)) (q (w 0x81c2dc82c1003a 0x2c6a103c01b0cbe 0x5545ab85b99692 0x1aa22e0c28b1452) (w 0xcfc27986e70742 0x5542d0868b0fde 0x197c00d82070bd2 0x81e363828b003a))) (q (q (w 0x6c19f86e70b7e 0x7413b82e90cbe 0x16843e845bf8246 0x16fc14581550b82) (w 0x296c2b085748517 0x6c1458b3d0e86 0x7410385bf0582 0x13f2103c2770cbe)) (q (w 0x8541c7801d10c2 0xe3c00e81230646 0x286c59d87d08517 0x1f429688290b9a) (w 0x13ac27486a90dc6 0x2daa191c2070516 0x1b6c19186d101ce 0x232c04085cc8647)))) (q (q (q (w 0x1b6c07383910fa2 0x7a41d3452d8582 0x1f404081c91436 0x1b441da87d10516) (w 0xb041038157029e 0x7a637385e90646 0xc7c23b84a31241 0x14b41da82170b9a)) (q (w 0x17a419181e910be 0x1f420f4c6e7040e 0x5545a485a116ae 0x7a610381e91862) (w 0xb045ab80810fa1 0x294450086768103 0x28c04085cd158a 0x1ac5a7801d026a))) (q (q (w 0xc8e091820704ee 0x3541daca9f0ced 0x17a437382150b4e 0x11e623c86768a5b) (w 0x9dc29685cd01a2 0x17a437382150b4e 0x4c407f85ae8a5b 0x81c3e8852d026a)) (q (w 0x269c2e6452d8246 0x81c4db81090b5e 0x181c19182c10a5a 0xe0c421432383d2) (w 0x81c19184770b6e 0x6d427586a88647 0x8b400d84e30b66 0x1c40fd87fb0102)))))) (q (q (q (q (q (w 0x20637382070396 0x25b42a68a6f0585 0xe9c2a081990dd6 0x54436885e90516) (w 0x9dc3e881531752 0xc8c0f481230dce 0x11e20ccc20703fe 0x26dc08485cd032e)) (q (w 0x7ec0ff82010332 0x48c160820704ee 0x169c04081e90c0e 0x100416140818dce) (w 0x1b8c2a086eb051a 0x2ea436885b309d2 0x48c13b87d102a6 0x26dc09380808333))) (q (q (w 0xb0410381990392 0xc8c0f486070dce 0xdec26584c48103 0xc6c0cd820f0fd6) (w 0x16e2093c07b11d2 0x81c0a7885f157a 0x7c00c839a8333 0x277c0518976836b)) (q (w 0x7a610381b50b9a 0x81c0da86db038d 0xea442141c783d2 0x81c0f481c7007e) (w 0x7a62508a52838f 0x16320fdc0fd0d8d 0xb3c119428b89d2 0xc6e0878bb88467)))) (q (q (q (w 0xc8e55486db035d 0x14ec2c343838582 0xea61cc8627121e 0x1b8c2a782ed0ced) (w 0x14141d486a909de 0x1de410082770db6 0xbb6103821d0432 0x1b8c431853b1651)) (q (w 0x1aa427784db14b6 0x12e41d343a98db6 0x1dd448788630a2a 0x8643bc83a90db6) (w 0x136c1d4c207043a 0xb041c187d105da 0x16341c1c2a3055a 0xba223cc01b003a))) (q (q (w 0x7423c82770102 0xa2c37142e98402 0x7400d84790dce 0x8de13b82368517) (w 0x25dc19b82530ef1 0x135a129c2070392 0x2dd219bc8990946 0x127c21244a38402)) (q (w 0x25b416144259096 0x1f2c21285410dce 0x48c13b83a70b76 0x81c03e83650b22) (w 0x6dc25186210332 0xea2174c12305d2 0x48c26d82d505da 0x8643bc8365003a))))) (q (q (q (q (w 0x1b9c176c207043a 0x188417486a909d6 0x296a174c3650946 0x1de41198207150e) (w 0xe9e103821d0432 0x1b8c3ce820f0b45 0x1b9c27584e90d52 0x1ed41b281c9074e)) (q (w 0x2a7a1d3c207038e 0x181c100801d0246 0xea606880c30cee 0x128c37382ed0c41) (w 0xea43ce86a909d6 0xba407c8365040e 0x58a1d4c3a70d16 0x1b9c10f845705da))) (q (q (w 0xbb6103836509d6 0x1a2c0cc84a30c41 0x2f41da4425874e 0x109430382ed0d52) (w 0xea42d781370266 0xe9c34582e901f2 0x7409182070402 0x2f4413867685d3)) (q (w 0x6243038277017e 0x81c174807d03fa 0xa2c47485cc85db 0x6dc09180f901fe) (w 0x1e940e4868b0396 0xbb43ce428b840e 0xa2e17482070516 0x7ec1c180810559)))) (q (q (q (w 0x724345828b0c42 0x6dc2c8801d0246 0xba410383650f4a 0xab624e863a8517) (w 0xa1417382c10409 0x7409182770db6 0x13ac373860705d2 0xb9e1b2828b0d52)) (q (w 0xd9435484ef17b5 0xbb4173867685db 0xab40fb428b8516 0xb9e1c181b7055b) (w 0x1b8c12981e903ed 0x13bc23581c90dce 0x9dc3ce86a90962 0xd9417481c70b22))) (q (q (w 0x72445a41c7840e 0xba410381c70212 0x1b9c0408b26838f 0x48c3d281b708f2) (w 0x17a40e3868b003a 0xba455c8b491862 0x7a607c828b040e 0x13bc37382e70dc5)) (q (w 0x3e40f486a909d6 0x164400e8123040e 0x71c34582e906ca 0x7de156820683d3) (w 0x7dc0db81fb08f1 0x13ac27786e70dc6 0xba41b281230d52 0x1a2c14581990c42))))))))) (q (q (q (q (q (q (q (q (w 0x72c5a44199838e 0x81c0cc87a50f3a 0x6660f4828b05d2 0x8da0e3c1e50ee9) (w 0x167c2a786770246 0x20437385410dd6 0x11ac1008b8a8103 0x8cc103812304ee)) (q (w 0x153c0c786eb0cee 0x20410381c90a82 0xfcc41b839283d3 0x48c13b835a83ef) (w 0x153c33b801d0582 0x7ec191808083f7 0x7de2a081f68467 0x8cc100801d0711))) (q (q (w 0x7a60f4812304ee 0x9dc2a7854106e5 0x20436d85110246 0x66436881e9003a) (w 0x48c10082048247 0x20636d808103f6 0xca452c837907f9 0x212c3a1896303e2)) (q (w 0x1de2091c2fb1552 0x1bc5188775078a 0x13bc37386a9073a 0x1b44103836509d2) (w 0x20441e86e30332 0x48c2a282668103 0x202091c83d09b6 0x180407d41998a92)))) (q (q (q (w 0x102c20184090a92 0xf7416e8a6881f7 0x24ea0f8c12503d3 0x29642a48777113e) (w 0x7ca0fdc60101f6 0xc3c1bc8b870112 0x29643bb854303f6 0x3ec3008393113e)) (q (w 0x17e427781f08113 0x74301843b10d6 0x2242a4801b01f6 0x152418e40898a9a) (w 0x224302860309d2 0x257a044c1e90a9a 0x3f43f640fb8a92 0x7c64b6845c83d3))) (q (q (w 0x136c4b188b10845 0x17bc07f836083e7 0x17e41d0893700d2 0x13c427986050c06) (w 0xdea034c5f109da 0x17e430188e503de 0x7fc30284eb09d2 0x294400f8021043e)) (q (w 0x1ac09a80a30bde 0x1a60348abd169e 0x5b20f7c5470101 0x1ff20fdc10101fe) (w 0x2ac445b417382e6 0x224c257420797a2 0x492119c2110272 0x16a409c8207161e))))) (q (q (q (q (w 0x17fc108823300d2 0x2392034c1390ac6 0x81e1ca8305061e 0x202108c53f0101) (w 0x32405d42338fda 0x17845f086a0846f 0x94e0b086550d9a 0x19d213bc4a50b31)) (q (w 0x1b22145c6050182 0x2f5c20342ad952e 0x30456f42e79062 0xa2c0d642e98bfe) (w 0x17425d41ad8d9e 0xd2176c35f0bce 0x14d404042fb88aa 0xc762898552861f))) (q (q (w 0x8ca191c51313c9 0xbb435342338a92 0xd6e290808085db 0x13f21b2c01d0871) (w 0x136428286e909d2 0x22d4100847d0342 0xdf400286e50392 0x7418c807b06f2)) (q (w 0x133c0ee822a8707 0x20fc3fd847d011a 0xde400187a5082e 0x20fa0eec31900f6) (w 0x248c26484170636 0x1ec1bd800303ba 0x26720eec3830632 0x74160835f0092)))) (q (q (q (w 0x1f74486431980fa 0x1b9436f84e90dd2 0xd7c02481250f96 0xe0e00e831901de) (w 0x18f4084823f056d 0xc641c1807500f6 0xade18c82bc80eb 0xc641af8049103d)) (q (w 0x1d60c480750cf2 0x1d4503859b03fd 0x1fea03ac2b70212 0x277c3ce42b780fa) (w 0x140048109057e 0x2d5403d81768633 0xaf456a81d90f16 0xc6618c82b7134a))) (q (q (w 0x182451289750da5 0xdf409c80750182 0x1b2435d883f0cf2 0x8c0cb862306f2) (w 0x7fc10781dd003e 0xc6403e82a90206 0xac200fc01d056e 0x77636f8075934a)) (q (w 0x2b520ffc2d115a9 0x1cd403b8a170ff6 0xafc4d282bd03ba 0x77411a892e83bb) (w 0x492158c2bd000a 0x6c00e801f07ce 0x8fc33c82dd03ba 0x1b7c03a82b10c7a)))))) (q (q (q (q (q (w 0x7fc15e4075857e 0xba092c1c9134a 0x151c0b7867905ba 0x63c37484eb0326) (w 0x7c355812500ea 0xaa203ac01d0392 0x2d7a03ac07500ee 0x3040344125803a)) (q (w 0x63e00e8b2e82df 0x2020eec0c902ed 0x7445f41ff8f7a 0xade2a580808563) (w 0x20211dc23b0101 0x11ec04042bd8a52 0xe0e39a80808633 0x2021c4c5250101))) (q (q (w 0x7417543958a4e 0xb9600e82e485d7 0x15721d3c5330101 0x742af43a9803a) (w 0x101e00e855a876b 0x20f2204c01d0ec1 0x242c040440b8a26 0x9862898260884b)) (q (w 0x2a9a21cc01d0e0d 0x144c4e8445d803a 0xf2628983c888d7 0x2762121c01d0485) (w 0x144c4eb44798a26 0x1276520808088f7 0x113a24fc01d0fdd 0x144c5b7444f803a)))) (q (q (q (w 0x129600e86fa8947 0x12a257c5131805 0x144c466404b803a 0x5e00e80168963) (w 0xdca155c5130555 0x7445e4373803a 0xfce28983f28973 0xff225dc8ad0101)) (q (w 0x743ff43fd8a26 0xad600e82b4898b 0x4fa26bc01d1325 0x144c054413f8a26) (w 0x144c4af40a9803a 0x6e289801a89b3 0x89a073c51301cd 0xa3c04042278a26))) (q (q (w 0x112e289844a851f 0x1c3205bc01d016d 0x138404044fd803a 0x74289802e89c3) (w 0x141600e882e805f 0x16d2101c2030101 0x740724521803a 0x59e00e816681cb)) (q (w 0x202292c5130ae9 0x144c5e340818aee 0xcde28983368a4f 0x48a0fbc51303ed) (w 0x7417341238a26 0xb9e28982e8803b 0xba65d782870999 0xc12289c7250d11))))) (q (q (q (q (w 0x75c1a084bd0ad6 0xbe436745298dde 0x3fc1e7452d8d9a 0x4d4098806d0a67) (w 0x302c36945358272 0x14fe16e83548a77 0x26bc3c1808d0455 0x64442a8a490342)) (q (w 0xc23e811d0046 0x47603b80d7026a 0x29220c8c6ef06a9 0x4740848171147e) (w 0x136404045478216 0x9942a3811d0392 0x102c42586ee823b 0x151c3ce853f0a9a))) (q (q (w 0x6640e4811d01a6 0x4742a88014823b 0x1c4281411d87ea 0x151c08e88130f6a) (w 0x1c40e58988823b 0x4043d945038006 0x16042728a908a8f 0x240a272c1850b06)) (q (w 0x2c5c024454981fa 0x52c034454b85b6 0x156e49c8be28aa7 0x1a2434185230cf9) (w 0x91653982448abb 0xf261f683c90331 0x157e335823d0871 0x19ca2b0c12b0f6d)))) (q (q (q (w 0x12fc2af456b8b92 0x15d62be85d68abf 0x64c10d806b03f9 0x15de5f586728437) (w 0x183a2c3c9330cf1 0x19b4221858d827a 0x19b22ccc5f30296 0x19c40a281410aea)) (q (w 0x19b22cdc5990aeb 0x166c3078443029a 0x56c05887908b3f 0x2d5c53940b188a6) (w 0x2c6338890f0162 0x4b4064811502b5 0x2c6338890f0162 0x4bc047804d14e5))) (q (q (w 0x8f420f8586822b 0x119c4498baf0162 0x19c448784430cda 0x166c307859f0bae) (w 0x1e42058c1390b32 0x17c032894306fe 0x250a041c1330106 0xb32041c0831452)) (q (w 0x125c07685810352 0x250c089811714e6 0x2540478115009a 0x194122404d8106) (w 0xfa2026c04d00be 0xb44a1804f016a 0x2c409c804d004e 0x9c2ba860e804f))))))) (q (q (q (q (q (q (w 0x9c2c685f2804f 0x19d40f783f0809b 0xfbc2af867912da 0x19b41978055054a) (w 0x2c409c86710296 0x9e02680270be6 0x8f4026cbaf06a9 0x53433683911126)) (q (w 0x9c2eb813908ce 0x13c0a0860e809f 0x14f2013c0270bae 0x13b41aa404f8ce2) (w 0x2560af8b648107 0x80c160896d0671 0x2bac2338027149e 0x2542af815f00aa))) (q (q (w 0x1560af8b5b0ce2 0x9c1aa844303e1 0x29ac1af80490cf2 0x2c61af8594812b) (w 0x19d205ac55f0331 0x9c05a886b06ea 0x110c1af80490bae 0x25602a809512da)) (q (w 0x21ac33a821506e5 0x12402a85d7004e 0x254221823d06be 0xbfc0cc8422812b) (w 0x220c17d40b58abe 0xf8c23880b506fa 0x19cc04a86670ce2 0x157c0f7844302a6)))) (q (q (q (w 0x3b600a8648816b 0x25433380b500ba 0x13202ec0550bae 0x13c1ab80e30206) (w 0x174467841b0882 0x119c3388391047a 0x13e108804d82a6 0x19d433983d10c91)) (q (w 0x1c7c2a080150416 0x157c237843d0fee 0x1542eb804d009e 0xd2026c67102a6) (w 0x29b421b404f8332 0x1294164405585a6 0x188c2f5816509fe 0xfdc34d86dd0c8a))) (q (q (w 0x17622b83cf10da 0x76404ac1ef09bd 0x1192071c583016b 0x99410082190b3a) (w 0x4561d6897a8227 0x188a08bc9b508c9 0xb5c23d412d8856 0x57e25483b482b7)) (q (w 0x5960c082d10645 0xf3c24781251269 0x20dc0fc839308ca 0x133c03080850936) (w 0x1f944e5863b09be 0x11ec16b81d903aa 0xb7400d818304ca 0x14fa030c4e70272))))) (q (q (q (q (w 0x99410c846509e6 0x6cc0a68bde810b 0xde40a186cc83e3 0xc1431388630a2a) (w 0x218c27885e48287 0x534182862706aa 0x60c04282790286 0x184273857f074e)) (q (w 0x86423282dd0402 0x2e7c03181f104ca 0x111c0c1817b0302 0x18404a84e70b06) (w 0x88404a4063879e 0xc12031c06100c6 0x18c4b38085887e 0x60c2c1857f074e))) (q (q (w 0x2d4030813909ce 0x504007406180c2 0x18440a2868280c7 0x4960928464812b) (w 0xf3c24789a9126a 0xb5c16e84e704ca 0x18425b81d503b2 0x256c3df83ba8287)) (q (w 0x60c0a1820b8272 0x884102414380c2 0x8f60a18183079e 0x2b9a08ac4b50229) (w 0x139c0c18115121e 0x91654a8844822b 0x14ac28e83bd0b2d 0x5342ec82310afe)))) (q (q (q (w 0x139c24e801b04ca 0x45415081391126 0xa86030823d0286 0x44c366851b0a39) (w 0xcc2bf852b048a 0x2b9c223890f081e 0x1af434185630462 0x45444982a10bc2)) (q (w 0x4e40c18265047a 0x139c0a1849d0036 0x60c030820b00c2 0xb5c273818a80c3) (w 0x127420585788227 0xcc1af82d709ce 0xb9a019cae70a82 0x1014207803510da))) (q (q (w 0x10bc223803307de 0x99424e811315ce 0xb5c03084e70306 0x1422089c15b0067) (w 0x117c35586270922 0x1b4c2f58b2509e2 0x7fc23a88490dca 0x8645cf84651096)) (q (w 0x99410282010442 0x1840c1817b0302 0x110c21782030066 0x139c16b81130b06) (w 0x44e16e82ea8067 0x14fa08ac4c50c25 0x28bc34341438036 0x13c4529846482b7)))))) (q (q (q (q (q (w 0x9940a1815b02f7 0x109c30e415b8816 0xcc132817b17da 0x56e0a1815b0816) (w 0x1af20bdc0ad0671 0x11fc114418b870a 0x3f436441ff85ba 0x7fc23f879a81fb)) (q (w 0xdf4217829704ca 0x59423d81d91396 0x1840ad80330a82 0x1aaa0b2c18309ce) (w 0x45a0ffcb81080e 0x7541ce81ff09e6 0x272c0a1850b0952 0x56c2a0847b03b2))) (q (q (w 0x25f4295826509ce 0x26a4232411782ca 0x7541af84f3076e 0x98423d89cb0286) (w 0x9940ad854109ce 0x119208bc11702ca 0x7fc24787a5056a 0x5944be852b022e)) (q (w 0x7640ea850b0952 0x56c2a0847b0582 0x45e03084e704ca 0x188a0a1c287080d) (w 0x14ec23f40fd81fa 0x1840a1837d0c46 0x143428584a90066 0x50c369415b89ce)))) (q (q (q (w 0x139c28584a902b6 0x99a0a1c1170422 0x200c24e835303de 0x15fc1ea8449022e) (w 0x139c0a181d90b06 0x17401a41438066 0x2d44c0405d8332 0x84408b81430a56)) (q (w 0x1bc1aa40b5822e 0x2a920a1c0b505ba 0x7bc0a184cd05d2 0x45c16e806104ca) (w 0x60c44f84e70546 0x45c05a84e7084a 0x45c10884e701c6 0x8445a1817a81c7))) (q (q (w 0x56e16e85fa8287 0xce40b2c7491065 0x10940c18777113e 0x38c0a1821109ce) (w 0x18416e8117016a 0x141426f40b584ca 0x1ddc43182dd00c2 0x160c2bf83d5113e)) (q (w 0x2d4160849d0306 0x227c0b2811709ce 0x45c24e81830eee 0xb042c1857f07aa) (w 0x172071c4e7016a 0xd2421782dd03a2 0x884132879b0402 0xf5422483530a1a))))) (q (q (q (q (w 0xcc2c180e30afe 0x139c05a82c1093a 0x14341008113022e 0xf54071844906a6) (w 0x2d416085830afe 0xce27380610066 0x28fa02ec2c10811 0x38454b4061824e)) (q (w 0x2b7205ac72b06d6 0x5bc05a40e18296 0xfec31c40b5820e 0x41c03480b507f2) (w 0x110c03480e10886 0x1a842e48bdc81c3 0x52c35e85630c86 0x9c07080bf01be))) (q (q (w 0x1a409c83d3016a 0x224a05ac443020e 0x49205ac0b50272 0x1daa06fc265157a) (w 0x4e406f88d51272 0x37e16d814b0036 0x1a8406f8551004d 0x1b2c449820707a6)) (q (w 0x2d403485630296 0x4e42218445088e 0x180409e861a816b 0x13cc16f843881bf) (w 0x1b403586130c1a 0x23c01d813281c3 0x13cc21c403b83b6 0x4f42fc8ac70be2)))) (q (q (q (w 0xec036806b01c2 0xec419a8a4f0272 0xd3c08f828301be 0x10ec21f80df0eee) (w 0x5d201dc0b50506 0x5fc0428749046e 0x2e22047c43b0272 0x119205acb210282)) (q (w 0x4c206fc47706ca 0x23c070c0c307ae 0xa4c0d2826f01be 0x29ec018830b0ee2) (w 0x2d40bf80850836 0x6c21d803b0272 0x28745a94031879e 0x37c0bc817d033a))) (q (q (w 0x8b40c287730036 0x29ec16e817902fa 0x32406580270186 0x106c3a4833104b6) (w 0xc421d8185010a 0xc609c803b079e 0x89c05d81c303b9 0x1d240c083b91196)) (q (w 0x6040708176811f 0x37e0028236816b 0x6fa070c01b06c9 0x7ac07089b100e2) (w 0x2405d80cb0fe6 0x9bc04780df016a 0x29ec3b983310616 0x60c042841b0e92)))))))) (q (q (q (q (q (q (w 0xec09c80310302 0x1daa018c3cf0876 0x216038807713ea 0x199a047c4eb0d11) (w 0x19d205ac02706b2 0x1e5c05a40bb89d6 0x386085846a81bf 0x38e007814d0ed5)) (q (w 0x44e3448a770c3d 0x113a08bc07709ed 0x5c45244125850a 0x5962a784648287) (w 0x121c08489a515ed 0x12840e481a102d6 0x153c07081930336 0xb7414382e482d7))) (q (q (w 0x72410089c90582 0x45c03e814300ea 0x3843d881c90736 0x5ac2a780150a82) (w 0x1a8a03ac165002b 0x120c27785290e8a 0x121c242830305fa 0x6140bf81831646)) (q (w 0x45e16e867081c3 0x38410884390d81 0x3862a281170a82 0x120c024835f11e1) (w 0x146208bc4870602 0xfac36c86850342 0x75c478833b0142 0x5fc24181850036)))) (q (q (q (w 0x121c17e827f0602 0x45c360878d085e 0x45c2818e8287 0xfac36c86850342) (w 0x75c478833b0142 0x9fc07083010906 0x12242bf82c105fa 0x1b043c6842f090e)) (q (w 0x6140bf8183022e 0x2862050c143056e 0xc0424188f10eaa 0xb6408c811b090e) (w 0x12242bf8183030a 0x1122070c78d090e 0x12242bf80e105a6 0xc0c3c680a1090e))) (q (q (w 0x2d4400040a18602 0xa1c1fb82c281c3 0x466050857c822f 0x46e27883450b8d) (w 0x13fa0a1c2c70491 0x13a4361416590de 0x59c344416b8d8a 0x3bc05841678d0e)) (q (w 0x5be0a78abc8163 0x5ee335849f0cc5 0x1dca0bfc0a10609 0x2843b841818142) (w 0x61605087768307 0x1e120c7c0a10f91 0x28444f41938142 0x676050888a8337))))) (q (q (q (q (w 0x320d0c0a1119d 0x284005400d8142 0x1e05080068017 0x25ca0d2c0a1106d) (w 0x28406741bf8142 0x74605083ba819f 0x243a063c0a1018d 0x28452741d78142)) (q (w 0x76e0508a5883b3 0xe1a0eec0a10c4d 0x2843ef41eb8142 0x80e0508aea83ff) (w 0x2bb2103c0a109a1 0x284568420b8142 0x52605081488433 0xe4a110c0a10761))) (q (q (w 0x2841fe42298142 0x8de05085108463 0x159211ec0a1151d 0x28410942458142) (w 0x6ee05081ba8427 0x61a073c0a101cd 0x2840dc41878142 0x14605080508373)) (q (w 0x6ba12dc0a11421 0x2845ca41af8142 0x9fe050841084c3 0x48a149c0a10a79) (w 0x2840fb41238142 0x816050820483ef 0x283214bc0a10ac1 0xb0410240a18142)))) (q (q (q (w 0xa1c17585fb0402 0xbd42b887e68543 0x55c0fb42c985e6 0xfec1fb85f70d2a) (w 0x1a6c17982ef07be 0x7bc2a686910a82 0xfec37b869483ef 0x1c9c01485f7073a)) (q (w 0x85c09a85c5017e 0xcb2166c07d05de 0x17da168c2f305de 0xb4434a8157033e) (w 0x140c108869b059a 0x1a440fb826505de 0xfdc108869a859b 0xbc44de8a250d2a))) (q (q (w 0xbbc17983df09de 0x222405f80c10bee 0x1a5c34882cd0d1e 0xb24166c19903ee) (w 0xb44259867a85a3 0xb360fb82cd0816 0xbbc16685310c99 0x7de0fb869705ea)) (q (w 0x84434b88fd0d35 0xb3617a82ef03de 0xb840fb80830d31 0x844041c64d0036) (w 0xbd417788fc85a3 0x1a5a16bc1f70d32 0xb4434d82d703de 0x12427e40838106)))))) (q (q (q (q (q (w 0x203c1cd42d186be 0xbbc34982d10cf6 0x1a6434b84e905ea 0xb46041807d03ee) (w 0x7dc34c82c90599 0xe6a166c67b0593 0x12541b4818900ae 0x20c17a82f105de)) (q (w 0x7dc34c869709d2 0x62616682d10d1e 0x20c1328227002a 0x20c2b8867b0392) (w 0x291a00ac18903de 0x6240f7851f045e 0x19ec00a82f305ea 0xd42166c0830592))) (q (q (w 0xb342e2831f13aa 0x83c28f822f0572 0xb2433d81c903de 0xbd41aa84eb0d1e) (w 0xb740fb869905e6 0x5600a80830312 0x20e00a82b70cc9 0x62617982ef07bd)) (q (w 0x6241fb85450d35 0x1a420c4c0150cca 0x5433281890aa2 0x153c33241898d2a) (w 0x6c04141f7802a 0x7dc34b84f106aa 0x14a0fbc64d05be 0x20c00a86650246)))) (q (q (q (w 0x13bc347839d03ee 0x62434b84e90d32 0x217c3da85c48247 0x7dc0ab80cb1196) (w 0x5433282db0cf6 0xfec1ef40cb8312 0x154434880cb0bee 0xbcc177812306aa)) (q (w 0x153c34d80150cca 0x19942a280150cca 0x56041801b002a 0x15423882370765) (w 0x110c45781190302 0xc441a0817e80ab 0x32e04d86888107 0x68c51a89a50431))) (q (q (w 0x4f426241238392 0x7de0f182988313 0x30aa107c1510865 0xf6211bc2db0196) (w 0x1a1a14cc2dd05b6 0x18b402287cb04ea 0x299405f80d101aa 0x15440f084f9026a)) (q (w 0x1cb416e8663098e 0x298c532404585b6 0x27c095855107de 0x11403b80710c5a) (w 0x1cb416e8663098e 0x172415b404585b6 0x1242a78687008a 0xb74331855103c2))))) (q (q (q (w 0x1dd2022c2db0d02 0xa64022412b8af2 0x152c16d8680808b 0xb6c2c7867e84eb) (w 0x1ca40f082750a8a 0xb6c02282dd0cc6 0xb7416d8663056e 0xb7416d86630a9e)) (q (w 0xb7c20c8650808b 0x19542b78a670092 0xb74001810b018a 0x153c32d8551008a) (w 0xb7c15b85450cc2 0x3d40098a2484eb 0xfbc3f18a6715d2 0x24c45b686530b92))) (q (w 0x12415b854504ea 0x196c2a8865105ba 0x1952009c54f05be 0x198403f80c502b2) (w 0x4242a2824f026e 0x4c002800901a2 0x11416f804906be 0x138a9e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11677450286),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,98531217830747915955060808),(9,101167352102975),(10,67),(11,9150620989089882620001),(13,1007731),(14,5756032731472638705696),(15,9150517408498885935224),(18,963884132261617799),(19,12214255649),(20,114363102060679),(23,7718420542),(24,995381289220464673),(25,16174653495),(26,14362787926),(27,846779544618819726),(29,121506236358689),(30,111611974221965),(34,1523775),(36,639039),(37,9150666050926625734753),(38,123707273224246),(39,12214747222),(40,132506319438004),(41,132506252337312),(42,1013412731234263193),(46,103907808641056),(48,1040445325121306762),(49,5387097863744825597981),(51,56221839838157080735432850),(52,123155503128600),(55,126458938499183),(58,1040434329803448366),(64,6899870498173819601010),(65,1040448076048326855),(66,1008902533597487137),(67,114910240563337),(68,123709487775768),(69,132506319282315),(71,1080966172600033338),(72,117269494288329120636485649),(73,72845418363038630533013646),(74,1008908581581832225),(75,14765400237),(77,1080966727188471920),(80,1013428677307007133),(84,569489294551920674197889073174),(86,1116994974383554617),(87,842273747377504391),(88,13893034094),(90,8855446074959027961910),(91,299615645720150700367336964113),(92,13557440685),(93,1080963973576777782),(94,113811735830679),(98,1035928528602734689),(99,1121520016837714127),(101,1080964527627829306),(103,1085491220020101280),(109,963870386017198219),(110,12550815901),(111,74962256262186367517638710),(112,1080977171944431678),(113,8264798949741574537249),(114,74961887327304886346448928),(115,123709622001779),(116,8188182575),(117,7859263322892843270280),(118,12214255662),(119,1499259),(123,10067492897),(125,7932942224892393373842),(126,1116978477548396571),(130,74962256181087480773468192),(131,14362001441),(137,72542412068296291466829906),(138,7600761162795118428192),(139,302093943761077187263051784224),(140,15100747921),(141,69520872494198690998509615),(142,14429937839),(143,85772108693537),(144,1085494517682479279),(145,102816082509966),(146,247723820176318481),(147,127007485976711),(148,8855446079355061403737),(149,132506319438005),(150,136349911810081),(159,842273196212314227),(161,508939196640264221),(164,132505178538172),(173,66524480462880),(175,128101225529400),(176,1080987069696835665),(178,8855220860884745682976),(179,8855473085557649162298),(180,1080987063321100335),(181,131956831281242),(182,94018043199622),(183,96217804775563),(184,124804368777350),(185,64469890545049873853869430322393038882),(186,92918531571846),(187,95117554827398),(188,99515601338502),(189,102266796097590),(191,14228750536),(192,123708950970521),(193,123709555335328),(194,15101305032),(195,1085495068377948360),(196,32439351353369),(197,1008892084880891931),(199,68009899709672679297040544),(200,1080990368231538750),(201,123709286916303),(202,38219503798173295451649907972800995354),(204,1761394),(205,132506252378321),(206,136904298930380),(207,544983388365709337),(208,123709622419609),(209,102816082632846),(210,16175014092),(211,508963939007725615),(214,594278925418180404388435787863),(215,132505178439856),(217,123157785567328),(218,102816082485383),(220,1121528812729393357),(221,136905372565582),(222,396364601467789337),(223,132506722246868),(224,96218878451854),(227,1085467022508884000),(231,36574175471421786570547247),(232,136904298856608),(235,14832697501),(236,123709286916241),(237,1085491220020134100),(238,132505379938511),(239,544755278406032920444406988938),(240,14362820694),(242,121502545149984),(243,1013426478417846350),(244,4243160997508596293661),(245,121510599155912),(246,463901001343385614),(247,1892466),(248,1008908580777058337),(249,1117025213303406744),(250,62871558931738411075223692),(251,131956831371311),(253,94018781536390),(255,1121520016233332893),(257,123705595469969),(258,16174776496),(259,9150670554528199868616),(261,1013431426757615773),(262,118211392774289),(263,707147614735442062),(264,2039922),(265,9187491979584291332284),(267,113811198836883),(268,810744151738220686),(269,127005338443921),(272,15101264017),(275,842273197487636595),(276,132506252411040),(277,8744698040578771058832),(280,8892344074954022854771),(281,968306909193363482),(282,100617059254407),(283,131953677172799),(284,100615851237521),(285,102816485367922),(286,1013428127618662560),(288,131953878589552),(289,508963937866612783),(290,15101190297),(291,1067415240603983919),(292,62126433886240),(293,8486434621845811880075),(294,851282596570955932),(295,100616052621459),(296,15101198493),(297,594280740356679555341418758231),(298,10537345171),(299,508960090381090833),(300,508950193299922958),(301,8302030243050049241230),(302,14765465781),(303,4464621029226292305958),(304,1013430876934668495),(305,842257252689756246),(307,9150670557827942711496),(309,129754922918058),(311,12416393279),(313,129756399468732),(315,5030607101830246737927361733836847),(316,1008919575892967457),(317,8302003209903990308897),(319,74962293209700666021634190),(321,123155772538913),(325,8855256894083166822423),(327,1085491218946007154),(329,123709018407069),(331,8154438276061863305367),(333,7489927596308643373082),(335,14429921343),(336,1085434034810970144),(338,132506252443793),(339,1117025213840203945),(340,1116995522328051832),(341,74961665921324613804908633),(342,9150125555743046950934),(343,65289927305010855409819782),(344,1035941172180664367),(346,9150404794860983148576),(347,1499250),(350,1099002567986659442),(353,36876406899304394714972192),(354,123708951314577),(369,544965794635972625),(372,102266796204089),(373,34088618950688),(374,594280739692317511422292131887),(379,113809789468817),(380,544997684231733304),(390,1117025213773193430),(391,16443154546),(393,8187928623),(394,1080966725309087856),(396,15504007282),(397,129753177890971),(398,1117019165787865203),(399,124258706907275),(401,1117022462577901683),(402,5030631860629925501287845489025080),(411,7637861869859160514675),(412,34088887451680),(414,544969643799281696),(415,8188207151),(417,87971467477131),(421,96217603448967),(424,124807254859944),(426,8188182590),(429,16443531378),(430,15101026461),(432,113809990828177),(433,544969643799085081),(434,1080977168454369327),(435,495439944778039310),(440,132506654728361),(441,9150404799259163885600),(449,842271545871089778),(452,134705409581170),(453,4243188036150737166358),(456,15101264029),(458,15235178610),(461,102816082608270),(467,16443416690),(468,66528238829624),(474,66527433523256),(480,8302030242499689455758),(481,5387097863744825597977),(482,16174940329),(483,120958292951208),(484,8154433776309922652310),(485,1085491767695327406),(487,123155772473377),(488,4169428079254035619857),(489,1008908581313396769),(491,557138306314228841378277933192),(493,4464621029226963460151),(496,48384350765078),(497,123709823721629),(498,614090803299551447844848795680),(499,1117019165250486383),(500,819754099772031030),(505,1117025213840203891),(506,1761403),(511,113812004118673),(517,15436898419),(523,1117010915222438008),(526,15235211379),(528,7342646410684390293642),(530,129757473316978),(531,517946396431851546),(532,8855473096552094556231),(534,549489187821797402),(540,63229301317694),(549,837769594504372278),(550,123705595445390),(551,30789479956497),(552,517963990832963654),(554,463918595744325646),(556,1013430876330262673),(557,1085488470435414160),(558,436899747497443360),(560,86321730297995),(561,8486511163792654278743),(564,8855274878243026100282),(565,6899902034917157068915),(571,11745411211),(572,136351992619123),(574,1859799),(575,53332488618016),(576,114905475416096),(583,1085497266461343889),(585,3837386685927263756335),(590,136905036890226),(593,69520835470089108868227118),(594,30239321489425),(598,1085492319867273425),(599,1008908579367706720),(600,9150670552327431503987),(603,2039931),(604,6899870506964811710496),(605,842273747041992818),(606,1080980472493310064),(607,12214329398),(608,1080992019110232245),(609,1117020816129196200),(610,32439351377949),(614,12483256440),(619,436896997979717657),(620,6899902032168378056819),(623,1117025214175510701),(624,837736058795597913),(626,1085488469898657973),(634,1117015862554853409),(637,842207218937102353),(639,34088887386144),(640,8188125231),(641,126456052441227),(643,8188182587),(647,123706803437713),(649,1080966175620202557),(650,132506990485703),(656,544988884380098577),(657,508960090113040416),(658,9150670542431021301875),(659,1103484175300837491),(662,72544035688024500303757368),(663,1035907086716624945),(665,1008891538548326433),(666,1008920126051999777),(668,72544035516906956923576379),(669,1117015860944019485),(675,96217804750987),(676,549489186278031389),(681,123155503652897),(684,1085463728202391697),(685,67707778719033190731882592),(686,72543814246066556087255072),(687,119309226369078),(689,123155504037921),(691,53332220182560),(692,436899196600541213),(693,569507428439228404984684601398),(695,123707340308633),(699,569507428365423409341319487502),(701,1013424829015400495),(708,126453904359487),(709,544988887064903712),(713,123707608768662),(722,4169401059852140388369),(725,14351864145614343323654),(726,8486466158039661658246),(728,136129065463174158265326177157794008154129),(734,4243142982560129671193),(737,3187015),(739,1035908187906162790),(740,4243215057748501389391),(741,34760712756848120325087279),(759,684627416971264024),(773,702641815480746012),(791,1080944184179867760),(792,927821796849270862),(795,463901001410535438),(797,16175136944),(798,1116972981198831736),(803,436896998114123801),(814,842258351462817825),(831,9150593984536695742522),(887,131956832059503),(892,131956831797359),(895,9150621011627119288416),(896,9150621011629736509529),(897,9150666047626010296409),(912,1080949679992873053),(914,1080949679992578107),(915,113810192146567),(917,517946396499173398),(921,299615645720186729164356059168),(923,123706803404945),(929,16175136976),(931,16175087818),(933,1085491219751624864),(934,118208238657678),(936,1103448986633388114),(938,113811198836890),(939,963850593868234838),(941,1013428123927216264),(948,80273610948698),(949,1008886590141939808),(950,837755852756664378),(951,15167914123),(954,16175038645),(958,680106771759169623),(960,15839494325),(961,130303873360014),(964,113809789468807),(968,819735405792378934),(971,9150593984536427307062),(974,113811198787734),(975,113810192179339),(976,113812004143243),(977,8301854576272678174774),(978,113811266068650),(981,87971266240659),(982,102815075868819),(983,102814740168794),(992,4501523518525920698394),(999,1035930179346415677),(1005,9150670557827942449320),(1010,13557538989),(1012,4464503913093844484121),(1013,1040445877024571527),(1014,517946946456313882),(1016,118208037339289),(1018,118211392782471),(1020,833263249520951440),(1024,87971467542675),(1025,123160135016604),(1026,85768417263649),(1027,102816753819802),(1028,8486322025257252348046),(1034,8053899350),(1042,534854175943384603354314457224),(1044,127007553347719),(1049,136349642858551),(1053,2040035),(1057,15167873163),(1059,15167774859),(1060,66524144861216),(1061,16175087786),(1063,132506319438028),(1065,102814740168732),(1066,102816149790862),(1067,1859767),(1068,657603620183785518),(1070,16376537308),(1071,96218006102151),(1078,53332488683552),(1079,131953073455153),(1080,131951059410991),(1082,8892353081597884260434),(1083,113810661916807),(1084,111611168825483),(1088,1085494517682217105),(1090,851282596235452572),(1097,12550668445),(1100,113813011087535),(1101,8486322008206566809616),(1102,1040428282691068039),(1104,87971266175115),(1105,1085463728806281351),(1106,118210050629785),(1107,123709555318944),(1108,9150598488137598763160),(1111,123709823721632),(1112,15839469781),(1114,792729753094414482),(1117,6899884020518647644294),(1120,123705394077835),(1125,123707608735891),(1130,118208238690451),(1133,8855473083357954695207),(1137,15168299213),(1138,114363102445713),(1141,436896997308817433),(1142,113262248517807),(1143,123709823844505),(1148,10738679823),(1160,100615851294873),(1162,123709354016928),(1164,66498742218954119836795020),(1167,810743601982406719),(1169,102265051635847),(1176,824254399454986286),(1177,549505682375450686),(1178,1008919576698273825),(1179,132505043869835),(1180,118208238592135),(1182,123709487784078),(1183,1080987066341130273),(1186,74962256262121486197055520),(1193,1117025214175707324),(1198,6899906538516784431238),(1200,14765482157),(1203,132506252288160),(1206,136351656902713),(1207,797232803033186448),(1211,102816284008602),(1217,113810192154769),(1218,5756041752418271895585),(1220,8486322025257252274310),(1224,614085967227477740884092215383),(1236,132502896590993),(1238,1085481323207401670),(1239,114363102445743),(1241,927841586246377526),(1250,124258639757450),(1251,3800470679781707800623),(1257,118210050654355),(1263,98416425255046),(1265,788210208669253766),(1275,118207634554904),(1276,810742502202212376),(1282,100615448510550),(1290,1008891537675518010),(1293,102814606057614),(1298,123705327009934),(1300,10268844167),(1302,96218878623886),(1304,15168037037),(1311,932341339932147846),(1316,1017926778034184330),(1318,126457662529583),(1320,96768768532615),(1321,132506319184045),(1325,16376537276),(1326,4243192539750297198647),(1330,9150548933144977547322),(1336,1117015867252736089),(1338,1080981022584717456),(1339,436899197137412125),(1341,1085491218744606873),(1343,118207835955342),(1348,8855364996965891448886),(1355,517963990832963606),(1356,62126165450784),(1357,4501523517975896342554),(1358,495422350444281870),(1362,72846488431799445792161824),(1364,16174940336),(1374,96218006134923),(1376,1085491767493902508),(1377,132505044328583),(1379,95667712679960),(1385,828762948696924295),(1386,1116991675178483832),(1388,1035945575932084363),(1389,100615649910926),(1394,103366643605651),(1400,100616991866926),(1401,124806650757288),(1409,4464630029828476837910),(1417,927840490828922958),(1423,9150422813660022513722),(1432,36573806464468972835561497),(1433,544997681010171936),(1440,680106769611423799),(1446,87971467567251),(1447,96218006110353),(1448,131955220668463),(1451,10537279627),(1452,1116992772810154000),(1466,53330273763357),(1467,8265136755452319170704),(1468,977344347165614102),(1470,85771571437601),(1471,544992736026746935),(1472,1117005969499996217),(1473,132506654736553),(1475,16174882992),(1480,842274847426166938),(1481,508940846511816736),(1483,100616790794378),(1485,8486344547104015368326),(1490,1080947480969617441),(1493,102264782938136),(1495,102266796204086),(1497,837749804301860987),(1501,8855139800492855271457),(1503,131953677680751),(1504,124258371461259),(1506,113262180917326),(1508,118209245290641),(1509,8855401009271242760281),(1510,8855328947281171587153),(1513,87971467542667),(1514,9150512881256066572303),(1519,102264246067216),(1522,74961702814824861019668632),(1523,5030631860934444735308793803636880),(1524,113811735707783),(1527,842273747645841542),(1528,7600743172038122463310),(1529,85771570913305),(1530,1080947483117223969),(1532,1035951073422860384),(1533,126456320450662),(1534,1080990366889271354),(1535,1080990369439408224),(1536,74961665921321318558793817),(1538,1080966173405634672),(1539,9150666047630171045977),(1540,1116994970424639603),(1542,1117024664419237999),(1543,4169428084752130891790),(1544,544997680473178137),(1545,594257163425198727807384281120),(1546,121509860958346),(1548,842273747041992855),(1553,8855473063568490938479),(1558,102814606057617),(1560,96217536315537),(1563,837770144125821017),(1565,927843786075037774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c024835f11d9 0x102c5244013808a 0x122c022810b06be 0x2bc207ac2b70092) (w 0x9bc56382df07f6 0x194c15b85c90026 0x3d616f804901ea 0x9d606a854f0b11)) (q (w 0x424085854f0b8d 0x3d607a8275008a 0x19443ab8a05015d 0xb7c085810901ea) (w 0x2be009829f008a 0x2bc09b40f5846a 0x34413888ba846b 0x3d40578045046a))) (q (q (w 0x4c14f82df0ca2 0x8d4038895c846b 0xb7c32880f5015e 0x1c6009829f008a) (w 0x11207ac2590091 0x128c15b42358392 0xb7c038804906be 0x2b1c03883fb0a9e)) (q (w 0x9c611a801304de 0x198414a82910015 0x11416f81c304e2 0x4da005c2350026) (w 0x2bc16f800b1262 0x5642ea400b846a 0x12429180f50caa 0x8da07ac13905be)))) (q (q (q (w 0x6c409880f50c76 0x4c0e2891f0352 0x196c18480af008a 0x126024807105be) (w 0x247c1fd82950cc1 0x1c402281c50092 0x15c009826f158e 0xb7c00580411262)) (q (w 0x1142a78807046a 0x2bc5c880af0026 0xb7425f8013008a 0x12dc009c3550017) (w 0x1260b0858a808b 0xba028c12b00a1 0x2c13440718016 0x3d614483b4815f))) (q (q (w 0xd52095c5410dd1 0x1b3a0d8c00b180a 0x21b20e1c6e9064a 0x2c0c84235980e) (w 0x8de2a786ee8323 0xd92134c54d0ddd 0x58426b426f8016 0x9d62a686b684e3)) (q (w 0x1be2144c79d02c9 0x1b4097429183de 0xb2c2d8429582aa 0x1294436847f0502) (w 0x1b5c31f844f02ca 0x2c00a85e70002 0x55c30f86cf0e42 0xa543d58139029e))))) (q (q (q (q (w 0xa0635b86750186 0x59403f8a1b0a25 0x1409c8155029e 0xd520b2c00b0012) (w 0x2d440b287ad0482 0x2c000828102cb 0x584390847e8503 0x53c14cc1570d9e)) (q (w 0x1e7461881310272 0xa62140c0c30502 0x30c409887f10272 0xa6614080c30f3a) (w 0x2c14c81650001 0x16ac0b9868882cb 0x15c02c805b1436 0x1b8437c88db0c6e))) (q (q (w 0x18fc04c81990a9a 0x2c33a80010dae 0xa542f3886f002a 0x30c140829902ca) (w 0x1b3c390823480b3 0x2661de811280b7 0x4e42a8854500b5 0x1642b78911049e)) (q (w 0x51461b886c80b3 0x16e374861f0e42 0x10e437c82170ddd 0x2c36282b70a9e) (w 0x151402d86cf02ae 0x1402c831501fe 0x64407381ee80b7 0x1b3c122815708de)))) (q (q (q (w 0xc54120842f0e42 0x59602c80ff000a 0x7bc13a87c10d89 0xc5412080f90dde) (w 0x5ce0b28059000a 0x1d6c157832b07d9 0x5cc1aa4275881a 0x16400283150482)) (q (w 0x5ce0ab81810016 0x1a2407c85130465 0x16407f8005062a 0x16e02d86750d6e) (w 0x26436782110469 0x1b1449f805b07ba 0x16407f8005062a 0x1660b986cf02ca))) (q (q (w 0x32a02dc4d70c09 0x1a2204cc61f098a 0xa3404c8b9b098a 0x54c108861f0dd2) (w 0x1f402c8605000a 0x7bc37782170272 0x844381886c8133 0x1b3c39086cf0272)) (q (w 0x84429581c28197 0xa142d684cb057a 0x1e7405380a501a6 0x19d44c480cb01fe) (w 0x85c03e8099056e 0x181400281ef0dde 0x2eec436409980b2 0x26414840a58e42)))))) (q (q (q (q (q (w 0x29e0a88b4e8133 0x18145a8800104e2 0x32e00586b708ae 0x3fc362877d0f39) (w 0x2442e1801082cb 0x10c426b8015071a 0x59400084f108ba 0xef430286d70bce)) (q (w 0x32c1af86b71796 0x16404c80ff174a 0x19d2008c00b0d8a 0x181400882390c8e) (w 0x26435b83bd00b2 0x2de405040118d8a 0x3fc127828b0d8a 0x5604c815300b2))) (q (q (w 0x1554454844303bd 0x1bbc098809d0256 0x3fc0a98009002a 0x16435b80110d9e) (w 0x143c1b080e0802b 0x3fc00886cf002a 0x245404140118016 0x2d441cf82c511ca)) (q (w 0x143c00ac0010df2 0x52041c00b02b2 0x56404180a30e6e 0xbdc11b40158016) (w 0x44c0d680bf0212 0x5436781290716 0x26435b83bd00b2 0x2efa00ac0110d8a)))) (q (q (q (w 0x2c14440838136 0x3440418513046e 0x16430285e70276 0x20e00880150c3e) (w 0x179c09d82850989 0x13ea04dc6750123 0x26c34482850276 0x4404186750c3e)) (q (w 0x16430280150bce 0x1f42d640838016 0x10b419d8bbf0a9e 0x1a240488675046e) (w 0x5404180f9062a 0x1adc1de80110c3e 0x16430286c5000a 0x1544008c0990b22))) (q (q (w 0x20e1348010802b 0x3fc0a8879d10dd 0x34c0c482eb0c3e 0xa1409c80830022) (w 0x16430280150cea 0x153437c40158016 0x266008811d0123 0x1a2400a82170121)) (q (w 0x4600880830132 0xd5200ac13911a9 0x4a405240838022 0x15cc04140918d9e) (w 0x20a04cc00b0d8a 0x1c82041c00b07ea 0x8fc5d2886d01ba 0x4a436780990d12))))) (q (q (q (q (w 0x24204dc0590106 0xa2c54b838301ba 0x20c35b81290136 0x1643628009000a) (w 0x2cc2041c0990d12 0xd8c37440918016 0xb0402c86050422 0x26434481090576)) (q (w 0x2c008802f0016 0x26c01783828137 0x1a240088009000a 0x181409e800b0132) (w 0x20c1ae861f00b2 0x11c2017c0990d12 0xbaa041c23d087e 0x2c27f40998016))) (q (q (w 0x27600583388137 0x9b2052c00b0e65 0x2c19e40cb8016 0x4ae0058aa481c3) (w 0x209dc00b0871 0x2c3f440018016 0x5ce005893282cb 0xb0a0c0c00b1725)) (q (w 0x2c1b941898016 0x70e00584b8835b 0x2da054c00b0151 0x2c13b40b78016) (w 0x8ce00582b083bf 0x59a08bc00b022d 0x2c15041678016 0x8d6160809c8017)))) (q (q (q (w 0x48a11ec4570aa5 0x13ac009423f8842 0xea428b80ae849f 0x96c23840af850e) (w 0x9a6581860484b7 0x642136ca4d00e1 0x14400d854f00f6 0xadc2a7807b0816)) (q (w 0x19c0d4821884e3 0x1bc009406783fa 0xadc00d83c70353 0x28b4033817d04fa) (w 0x9c41cd854f000a 0x6a412e417d832e 0x153c0be82b70036 0x9c41cd8a2d00ce))) (q (q (w 0x5f606a8005032e 0x18ba0d4c54d03c1 0x28fa138c63109d6 0x9de3cf8727042e) (w 0x5bc42f8b4d001d 0x14d20b7c3cf0272 0x1e7c393800f0186 0xc6213ec3cf0272)) (q (w 0x176a140c47514ba 0x5bc00084f304fa 0x53422b814b00d2 0x9f60618c3082df) (w 0x427988010c25 0x278a144c0c304fa 0x18c4279800100d6 0x13cc5ab8612851b))))))) (q (q (q (q (q (q (w 0xa3409c85590002 0x28a403481390512 0x115c0a58069028a 0x13ac49a428982de) (w 0x2af41384291927e 0x413e829110be 0x5bc09c828916a2 0x9f622b814b00d2)) (q (w 0xa2609c806d0685 0xbc14487270c5d 0x4e413b800109da 0x72c43c83368513) (w 0x7bc10c817908ee 0x85c0e0821b10be 0xa2449f84ed0002 0x115c0a580690272))) (q (q (w 0x70613e816f00da 0x3e40f785911535 0x20144c280c3052a 0x115c0a58069126e) (w 0x1b41bb833b1052 0xe844728317020e 0x86e13e816f0382 0x7ba144c0c3041d)) (q (w 0x5d42a08c0108a2 0x24c14481790ed2 0xc1c18b81070436 0x24dc1d0882911ca) (w 0x4e413e806d0382 0x115c0a5806902de 0x18610b80608127 0x67a0b7c3130c61)))) (q (q (q (w 0x1b120e0c6050852 0x139210dc69f09d6 0x156a13ec2d503ae 0x22843b5428991aa) (w 0x24e415189d3142a 0xa562b880128523 0x82e201820b1231 0x66214cc54d1499)) (q (w 0x534366429f80e2 0x1e413642a18bca 0x4d42a680770002 0x35e0cc80d70272) (w 0x141a07bc0cd01ed 0x3dc036893509e6 0xf3c6188001012a 0x8f207bc283019a))) (q (q (w 0x5b44e242b1819a 0x13c428342bb82e2 0x28fc2e3876d0002 0x11842a6812f041e) (w 0xac403680d70272 0x406b816e825f 0x4bc00a823d1862 0xa2407b82b108c2)) (q (w 0x38a097c0f70272 0x4e45e980d7002a 0x3dc0978563019a 0x3de206811e802b) (w 0x4be128813908e6 0x1fc449e808707ad 0x51c04489f7081a 0x35c007817902ea))))) (q (q (q (q (w 0xe42043c13911aa 0xd0c3f880390416 0x4bc09c80870202 0xfb41b782748073) (w 0xfc08680ab013e 0x47c066893d0262 0x4e4097803901ee 0xa7201cc01501ae)) (q (w 0x3c4016855102f2 0xabc1e680eb077e 0x35c1cf83ab03b2 0x33420681390a86) (w 0xb609c840d08e6 0x20a01fc9a90001 0x93c25e40838272 0xeac110840303ce))) (q (q (w 0x5404183af074a 0x126426a40158072 0x20e10f80008073 0xa7a00ac3f50029) (w 0x5408e800116a2 0x51c49e89f8810f 0x1fc0bc817502ee 0x544e9811d001e)) (q (w 0x9ea007c0d70272 0x3c01682a50886 0x3ea007c087002a 0x4cc098804101b2) (w 0x544e9800f0216 0xf0c4fb400f8272 0x3c3d0859307fe 0x35c09c801513a6)))) (q (q (q (w 0x182c0168062810f 0x3c3d0808704f6 0x4e400a89d301ae 0xa4432e8130801f) (w 0x4e414183cf019a 0xb6007801501ae 0x1a42b1814b0511 0x54007802d114a)) (q (w 0x2ebc283400f8272 0xb60d18000802b 0x18e333856b0cd5 0x2043c4cd0025) (w 0x48c00040898386 0x2ae184819e813f 0x1a7a057c0af07c1 0x18c0608a970152))) (q (q (w 0x148c61d40638036 0x2be05782ac8153 0x19ca06bc1170d89 0x19fc2ae40d99366) (w 0x19d4274867281d7 0x3de1d381dc81e3 0x3ee18782d514b5 0x8a200ec3f70039)) (q (w 0x2bcc0d287750462 0x1441b8803307e6 0x10c24d81f88203 0x7543f2863b068e) (w 0x1dd42c183e9110a 0x404114804d0462 0x1441b883f3034a 0x2c333404389b6)))))) (q (q (q (q (q (w 0x1d4442e41018d56 0x1a0c33f845d085e 0x7841de84750036 0x4be10a80988247) (w 0x29610a838f0149 0x6a20a3c54d0cfd 0x624341416f87ee 0x51e0a38175815a)) (q (w 0x1a2205dc0bb0ccd 0x9fc0004147828e 0x68e205805082f3 0x8620d4c00b0d19) (w 0x1ec451867f038e 0x12c452980c50aa2 0x1ee341868d0816 0x4a0e1cc090025))) (q (q (w 0x303400941c7895e 0x26e297809a83ab 0x17620f3c2a7051d 0x82e08c81f9825e) (w 0x136c3a1832904cd 0x75c1d3885c841f 0x8741e28b8703ba 0x76a0ebc0fb15aa)) (q (w 0x123a0edc06f084a 0xccc1034219843e 0x10940ed819b037e 0x80c5d541db89b6) (w 0x11a433e420397be 0x2b040e98204840f 0x1b3a0e9c3cb1096 0x1aaa10ec6a109d6)))) (q (q (q (w 0x23c33e421f97e2 0x1ba427586aa811f 0x9d62808672849f 0x784346819f0be9) (w 0x3c6078801284f7 0x28fa13fc2f90c05 0x157210bc2170a06 0x8740e34289963e)) (q (w 0xa460cf85fe851f 0x1a3214ec54d0e01 0x29c207ac5f501ea 0x57c31d429d853a) (w 0x85c491875482bf 0x70625581c0853f 0x259c0d283a304cd 0xac41242a78452))) (q (q (w 0x72c000402b8192 0x7260e480008397 0x20cbc1970001 0x78c03f407780ee) (w 0x7f60fe800080ff 0x1be2112c1e30449 0x1ac00042ad83c6 0x1f603e800080d7)) (q (w 0x1fe2157c8090001 0x1e0c00042b183c6 0xb0e44c8000857b 0x2162c4770001) (w 0x217c00042c988d6 0xb3645a80008597 0x2168ca490001 0x2b4c00042d58f3a))))) (q (q (q (q (w 0xb6e528800085af 0x216ec9af0001 0x78c25842df8e6e 0x74e0f181d285c3) (w 0x25ba172c89d0001 0x2d3c00042e783c6 0xbbe476800085d7 0x2178c9770001)) (q (w 0x1e9400042f39462 0xbde3aa800085eb 0x217dc31f0001 0x215400042fd9792) (w 0xc06618800085ff 0x2181c34b0001 0x2f400041218242 0x8fe11f8000817b))) (q (q (w 0x1492182c1e308b5 0x49c000430783c6 0xc2e2ac8000824f 0x2040c0810001) (w 0x2af4000424b8496 0x6d60da8000861f 0x94a188c50f0001 0xcdc000425383c6)) (q (w 0x7e00f80008627 0x218bc5030001 0x474000431f947e 0xc962a38000823b) (w 0x2042c0850001 0x78c5df40a7814e 0x19e033800083c7 0x20bec17d0001)))) (q (q (q (w 0x9dc000406180c2 0xca61b8800084ef 0x2021c0430001 0x75c0004217842e) (w 0x86610c800083af 0x41a000c29f0001 0x1cc56c4107801e 0x5960b28baa80e7)) (q (w 0x7ac0c784dd0071 0x1d2c53d81a1030e 0xe61ce891508e2 0x5ca0c3cb7f0069) (w 0x6c0b3417389d2 0x5445e683e482cf 0x7f409a8023029e 0x8e04c820105b6))) (q (q (w 0x44611815b0a72 0x1f45ff828709d2 0x1fb20a8c013055a 0xb540a780f90a72) (w 0xd438080cd0e9a 0x54437081170312 0xab45ff831700fa 0x6c13281670026)) (q (w 0x1c9c11e40cd850e 0x5461568bff042e 0x994066813900e2 0x59e0a78276819b) (w 0x33600d80cd03a9 0x1a1c344801b02e5 0x33437782950d06 0x33606686ef0386)))))))) (q (q (q (q (q (q (q (w 0x99418e800f0015 0xc6c3114173819a 0x1b2409a82d50ad2 0x5cc34686d3082e) (w 0xcec18b84db00fa 0x102c170831d0e8e 0x6a20c4c265019a 0x334132831d001e)) (q (w 0x5cc1f38506819b 0x3360c480cd0ae2 0x3d20b9c2fd0bb1 0x61c34182fd163e) (w 0x2b4341812f0bb2 0x1a1c34684ab04ca 0xf4c165821681eb 0x3d613280f50272))) (q (q (w 0x62613280ad1531 0x3d40c48b7f020d 0x1a1c344868d0956 0x45c02740f58d06) (w 0xf6c362404f84ca 0x15cc0cc803517f6 0x99407a80cd0026 0x6260d9801281eb)) (q (w 0x248c18140f581ea 0x23ac302818f82ce 0x66401a8b7f091a 0x13c00886e11846) (w 0x33407a859117fe 0x14b2027c265062e 0xb2c0348a710296 0x13c09c800f042e)))) (q (q (q (w 0x902027c28704ca 0x13c0fb80f59666 0xa1c17c8bfa8343 0x41c1fb81f70482) (w 0x13c15681a10312 0x13c6068086809f 0x9940cc8186809f 0x3920d0c4ab030f)) (q (w 0x1a941c080cd0332 0x68606681a1009e 0x6220d9c2910d5d 0x68602786ef0342) (w 0x159c0b08a290381 0x61c2708199006a 0x1b3c01786e10c5e 0xc5c02780cd0342))) (q (q (w 0x21442c418784ca 0x30c18081f08343 0x1a416581910342 0x14ca0e0c1390296) (w 0x1dac06181310602 0x1a8418481b30596 0x3c08381c10d9a 0xc5c02781870272)) (q (w 0x1bbc043418784ca 0x2a640c3c187009e 0x61c0fb82870482 0x70637780e88367) (w 0x7045fd83db0481 0x13c0c381b3020e 0x1a8437f84928383 0x41c0e086cd0d9e))))) (q (q (q (q (w 0x21c0c3804f0366 0xb72027c04f0dde 0x2c0274187841e 0x85c39385628367) (w 0x6820e0c1390432 0xc2c1658b7d169a 0x52e09c814b00d2 0x7040a58bf90311)) (q (w 0x13c18b84db0366 0x80417a418984ca 0x188c2a48b75036e 0x1a340eb84cd0d92) (w 0xf9c04341a18da6 0xcc06681890342 0x271c3504189809e 0x13c404341a18d9a))) (q (q (w 0x21e0c481b30dca 0x1b40d9c20f06f1 0x7c400941c18742 0x6240e082a109e2) (w 0x2c4a0e1c04f010e 0x24d413c80fb0446 0x57c0838033138e 0xa1c11983f717f6)) (q (w 0x6840e98475020e 0x74c23a80cd0386 0x21c083804f0312 0x7044e386aa819b) (w 0x41c06686e509ea 0x6240e98475010e 0x4e40a8404f809e 0x3365a683ce810f)))) (q (q (q (w 0x4e4165830b0ed6 0xfbc11085d881f7 0x2c34482f9042a 0xe740c341519092) (w 0x1a1c056815082bf 0xb0a056c04f04ca 0x8415788b10992 0xe44128844d0326)) (q (w 0x131430f415180fa 0x13a40178c2302a2 0x1bbc1438265062e 0x54c0a882168313) (w 0x5443e7815a82a3 0x56e13286ef0312 0x56c0ed815f0345 0x2b602780ad0026))) (q (q (w 0x2934152839d0609 0x2b4009806f055a 0x1f412d40ad809e 0x854101415b873a) (w 0xd4184819f0302 0x2f141208bfb05d2 0x99400d81510332 0x6260fc86888303)) (q (w 0x1c94163812f0ba1 0x40ac8189013a 0xa1c027818104ca 0x82c13d409d815a) (w 0x6c0cc80350612 0x99434386890cfa 0x131430b412f850e 0x4bc2b982870302)))))) (q (q (q (q (q (w 0x3d402780ad013a 0x66c095409d815a 0x136c00d82e9084a 0x2b40278265013a) (w 0x2b60a88000813b 0x13c09c82650322 0x130c0df40f5813a 0x136c0f38967084a)) (q (w 0x99418e80f5025f 0x13c04e800f0272 0x33a0c0c1f701eb 0x259c2058185084a) (w 0x3d40c084db03a6 0x3d604e8139009e 0x30c12c80570269 0x4641658bdf1766))) (q (q (w 0x2fec18480ab1756 0x3d40838241178a 0x27409c80ad062e 0xc740978265009e) (w 0x274007813904ca 0x9140b240ab809e 0xfbc11040ad831a 0x12ac1e883b517be)) (q (w 0x90414380ad178a 0x3d4055810717f6 0xa9a055c04f013a 0x4e402780ab09b6) (w 0xe7c12d409d813a 0x133404e81d48157 0xf9c00940ad813a 0x274056804f02be)))) (q (q (q (w 0x133404e86e50a02 0x276022804f813a 0x429c81550135 0x1bbc5fe826502ce) (w 0xa142de4001813a 0x84427480010c06 0x9940278543006a 0x5aa000c09d17fa)) (q (w 0x63c094828b152e 0x1bbc000802f1846 0xd41088317013a 0x6132804f0a86) (w 0x404e80870ddd 0x13c25b81f704ca 0xb64260856c8003 0xe5c29b8151049a))) (q (q (w 0x674236821304c2 0x27403786ef11c6 0xbcc000804f04ca 0x7dc02782110816) (w 0x29a000c04f096e 0x53416585d90eda 0x4e434183d3012a 0x28406381fe80df)) (q (w 0x238c0dd408782a6 0x13c000840b06be 0xc2a04ac04f0422 0x254028409b82aa) (w 0x13c10880010816 0x13e00d81468003 0xc9204ac0d70d91 0x2d0416a409d81b6))))) (q (q (q (q (w 0x25b404e831f01fe 0x276093826502ce 0x188a04ac0950d79 0xef40898a77022e) (w 0x99401a8571012a 0x18640c584268143 0x4027809d0142 0x13e000854d04ca)) (q (w 0xa2407580b702e5 0x81c344868d02ea 0x27600d808f0d06 0x272050c54d0001) (w 0x29e132804f052a 0x1ac5ab80230519 0xbc1278287043a 0x87412781170092))) (q (q (w 0x2742b88035014e 0x44a011c265009e 0x29c10e824f022e 0xd404a83bd0046) (w 0x994027809d0ae2 0x30405740238142 0xd41228a650bea 0x23c01182650142)) (q (w 0x452024c01b0026 0x2d34138404f850e 0x17e204ac30f0596 0x2c0a04ec21f037a) (w 0x27427586050516 0x93c10d83bd012a 0x9940a9830f00c2 0x3e4213409d852a)))) (q (q (q (w 0x2fc06082d50bda 0x187a053c2450e56 0x13c275872503d2 0x274053824f0436) (w 0x914127404f852a 0xa540278833050e 0xd401180010092 0xb12011c2650142)) (q (w 0x18402381cb0626 0x24c10e404785ee 0x4e4023806f052a 0xe42024c0010046) (w 0x23c038404f81ce 0x40118139008e 0x2fc16f4061852a 0x22bc1f78be7152e))) (q (q (w 0x25410d83910886 0x46401888ee80df 0x28c086403181ce 0x47c16f831101b6) (w 0x1840378031001e 0x413280470092 0x8c083800f0272 0x8a023c1a90047)) (q (w 0xa0442740498016 0x9f422381210d92 0xca456a88150eea 0x1f02030c48b0066) (w 0x1dd421786c901fa 0xcc1948ad5102a 0x12403085710916 0x11e0118001008e))))))) (q (q (q (q (q (q (w 0xfc17582e503f5 0x52c07d85630106 0xa0a01fc139061e 0x11c01f83cf0136) (w 0x10a01fc0230002 0xfc023813902b6 0x8e011800104ca 0x8c3468b330d11)) (q (w 0x2642e58506807f 0xfc01182870ae2 0x10c19f86e88087 0xfe01f85710046) (w 0x1c2018c04f0061 0x10e011868909da 0x10c14a809302d1 0x10e01f80010046))) (q (q (w 0x11e011833f0d11 0xc45fa803b08b1 0xa542768b510272 0x8c021801b008e) (w 0xa540d44031807e 0x48c340403b8062 0x1b2201fc1d30a9a 0x2c2a6803514ba)) (q (w 0xc401f81d308ea 0xfe13280010046 0xc1a021c3a111c9 0x11e1ce805302b2) (w 0x1aaa024c00b0061 0x13cc01f8049008e 0xee01880230076 0xfe341809300e1)))) (q (q (q (w 0xa5404982810d79 0xfc083802303a6 0x8e00080310076 0xfe1f981a50451) (w 0xc401d81390046 0xc60aa80da8047 0x1504000802303dd 0x3342b140018002)) (q (w 0x8e0358139010a 0x92416082470939 0x2f9c22183e28077 0x1260078139023e) (w 0x13e302813d0c3d 0x65c16b825d00cd 0x3fc2c0831f0a4e 0x1f409a810f0222))) (q (q (w 0xa6c35e406185aa 0x184491804b0b5a 0xbec179855103c2 0x3e4077807d0816) (w 0x407680bd05aa 0x19e00080f080c3 0x1ae00082b701d9 0x4076406180c2)) (q (w 0x184041c54f00df 0x18425b806680c3 0x1842a080610a8a 0x19e05e813480c3) (w 0x1ba042c54f004d 0x6540b5408f8162 0x1f40be80ef011e 0x2f416a80f900c2))))) (q (q (q (q (w 0x18603782b700de 0x182033c07d00cd 0x2cc07940618106 0x80402e8952811f) (w 0x61c0bc807b0732 0x1f403784db02be 0xadc037854500c2 0x19a02ec08300de)) (q (w 0x402e80270272 0x45d780e880bb 0x7da030c05d055a 0x18602e806101de) (w 0x19e02e800104e9 0x19e0338001175d 0x11c15b407b8162 0x13c437280c50d9a))) (q (q (w 0x19c030805d00f6 0xe7414989228107 0xdf407240959586 0x17403d84f10aa2) (w 0x19c06a8789012a 0x1e40d980610106 0x188a033c0610106 0x51427a863d0472)) (q (w 0x14d203dc457018a 0x4e45f4876b01a2 0x1cc5f4807b00a6 0x9c007813900c2) (w 0xcfa029c00100ce 0x5ea030c0010896 0x19d402e84ed0002 0x153c02940678002)))) (q (q (q (w 0x74a033c06700e7 0x11741de842f10ea 0x112c2a681e10cd6 0x19e4029816f00ba) (w 0xc640e9407b8002 0x19b4029805d00f6 0x19e03980670002 0x17403080470ce9)) (q (w 0x14c0f7800100ce 0x14c04280530a9e 0x150413a40538002 0x14c00084b700ba) (w 0x6ea029c0530a8a 0x183a02ec35f0372 0x198c33a804d0286 0xbf42f9404d8002))) (q (q (w 0x2d405284010bae 0x19d405d867901be 0x2a2030c0530002 0x154402980130556) (w 0x184029823700c2 0x30142a7819080cf 0x186029806100ce 0x402980bb008a)) (q (w 0x1142a28060808b 0xcfc022c053051e 0x148c2ab824280c3 0x15c461d82071532) (w 0x11410480611812 0x9bc022406180a6 0x6c403084b700a6 0x71c029804516a2)))))) (q (q (q (q (q (w 0x116029804516a2 0x11403540618332 0x159c01d879680cf 0x14c00086671512) (w 0xee0308067008a 0x12ac5148161034d 0x1ce35581050d4a 0xfdc5388a2917a9)) (q (w 0xe0418483670ace 0x12c039838101ca 0x784029806716a2 0x19a01dc03b00c2) (w 0xec25b805304de 0xec02281ee8077 0x19d402282b68077 0x19b201dc0010076))) (q (q (w 0x114000803b056e 0x14c37780708077 0xea025c06b008b 0x12e025803b809a) (w 0x12c022c045056d 0xec037854f0097 0x9a01dc04b0a9e 0x153c000803b008a)) (q (w 0xee000803b004e 0x8840e8841303b1 0x14c00080d8808b 0xec02981a28097) (w 0x199a01dc06f0a9e 0xec52684f30a9e 0xee029800100e2 0x4331804b0029)))) (q (q (q (w 0x401d82b68003 0x401d81ee8003 0x200ac2a30003 0xb3c000403b8476) (w 0x1360e280008097 0x2029c1cd0001 0xe0c00040618392 0x1ae085800080cf)) (q (w 0x2037c1030001 0xae400040738212 0x20e169800080f7 0x2042c2bf0001) (w 0x1eb400040958566 0x2763d780008137 0x2050c8cb0001 0xb2400040a392c2))) (q (q (w 0x5600a8a14814b 0x2053ca1b0001 0x11e400040a985a2 0x2c64e98000815b) (w 0x2059cae50001 0xaa400040b5985a 0x2ee4298000816f 0x2044c0890001)) (q (w 0xbbc00040bd862a 0x31e5e080008183 0x2066c4bb0001 0x306400040d185e2) (w 0x366135800081af 0x206dc2630001 0x4fc000402d805a 0x3961a8800081bf))))) (q (q (q (q (w 0x2074c2ff0001 0x13640004037806e 0x37606e800081d7 0x2077c2270001) (w 0x20400040f1847e 0x3ce12580008103 0x2012c0250001 0x7c00040f5836a)) (q (w 0x3ee4498000803f 0x207ec65d0001 0x47400040ff87fe 0x1d603a80008207) (w 0x2082c7a10001 0x154000410997de 0x27e04f800080ab 0x92000c08b0001))) (q (q (w 0x210c054408b8aa2 0x42c05280a88217 0xa1c04440a58816 0x31400f4089803e) (w 0xc00b401f8116 0x18400f80a90216 0x316081831c803f 0xc5c0408077013d)) (q (w 0x18404480ec8103 0x2e460a85848113 0xec1c48af309c6 0x1dc01680e500f6) (w 0x22408581710077 0xc5c0408073059a 0x5203bc0c500c2 0x4cc165807b81fa)))) (q (q (q (w 0x4e407d80230506 0x4d407a82168047 0x8c03b408980fa 0xadc205801e8047) (w 0x544c882d4803f 0xadc00f86bd0d5e 0x8c06081030116 0x8e03e809e803f)) (q (w 0x8e01180a50101 0x102c26782bd0455 0x844074802d00c2 0x3c407482dd011a) (w 0x1ac00f808900fa 0x29410840778046 0x7c2a28077003e 0xe74051822c803f))) (q (q (w 0xb407482dd0782 0x2240ac807d01e2 0x1de00f80f3005b 0x1cc0b8803b0599) (w 0x18418b80810152 0x42a01dc077018a 0xc5c41d8023005a 0x211a011c01f0076)) (q (w 0x34406681090816 0x8c00f817d013e 0xc7c085402d80c2 0xb4039806b02fa) (w 0x8c00f82b70816 0xfbc057855e803f 0x136c06c8af28047 0x3bc03a402d9096))))))))) (q (q (q (q (q (q (q (w 0x7c0f7801f00c2 0x2a7200fc01f0a9e 0x15c05980290236 0xc7428a83790792) (w 0x6ec0d2817f03ba 0xd3460a83d50402 0x2542c1857f040a 0x136c0008747036e)) (q (w 0x6205801f1096 0x2aa40d7804b15a9 0x9bc00f403b9706 0x2d44038404b8036) (w 0x102c028804a80c3 0x1d61a280c68097 0x1fa03bc16d01d5 0x1f609981310032))) (q (q (w 0x4ca025c5410095 0xc602f81370062 0x7c03f8a7f00ed 0x2d403b405f81be) (w 0x3ec1e782830062 0x4c40998019001e 0x24c36740818272 0x29a044c4ed055a)) (q (w 0x2600480b500fe 0x1e241be80c900b5 0x15340b680351052 0x1b3c2a780eb01be) (w 0x1c84240882880b7 0x1b3c02d806f017a 0x13b45a88011055a 0x1c2008c01f00e2)))) (q (q (q (w 0x4600f80110112 0x14202dc0df00ed 0xdb4183407790ae 0x11f40e081370e8e) (w 0x522044c54d01a6 0xb0415a40838106 0x1743f582730742 0xd7c00f800109b6)) (q (w 0x402046c0791586 0x2934008854f0a82 0x24e00f807109e6 0x4402d85430111) (w 0x77204fc093003e 0x89415881ab011e 0x26c0aa803b060e 0x13c414e83f70186))) (q (q (w 0x2b4049801f00e2 0xad201dc0110a82 0x160c00682c11102 0xec0f284db0eea) (w 0x150400f8093015a 0x2c369400d8022 0xd4186800d0cda 0xc72006c0110a82)) (q (w 0x4402d800d00ba 0x1b32006c09f0126 0x13c42a2854f002e 0x36006801f00e2) (w 0xa4021808302c5 0x1e2409980c90042 0x440068ac300f2 0x5b4425400d8126))))) (q (q (q (q (w 0x5e039806b02e2 0x5c2a680250119 0x5e00680110126 0x1ad2000c5510001) (w 0x187421a80010f82 0x3e400b86c30d9a 0x13c4279800d00de 0x440388591003e)) (q (w 0x362a780810003 0x1a403181ed08c5 0x2e5c0b680270012 0x1dbc4ef8085036e) (w 0x41c00f800d0816 0x4c4099801900ae 0x24d2004c0010272 0x24037807109e6))) (q (q (w 0x38a004c001003e 0x1b41e7856304aa 0x41409881330032 0x28a403d400d8272) (w 0x3403783cf0506 0x4ca000c0010012 0x564058400980ca 0x1544000805b00be)) (q (w 0x11401182208023 0x56409880bf006a 0x4600880178002 0x15045c080e10d55) (w 0xb0403884f3149a 0x37c008807f006e 0x212008c01f00b6 0x23040988109172e)))) (q (q (q (w 0x4a011c00102b2 0x7c009c07703c6 0x5b404240258036 0x4201dc109006f) (w 0x14c06b4011804a 0x1160ac8982804b 0x150c03880890559 0xc1a029c01f0a9a)) (q (w 0x41ce801f00ba 0x14c03884ed005e 0x40088045003e 0x107403a402f80b6) (w 0x21c40f18a9c80a7 0x2b6c0db8057008e 0x14c084803b010a 0x44022802f0a8a))) (q (q (w 0x1c2008c001003e 0x4400f87f50532 0x260ac8008805f 0x6c014839d03ed) (w 0x7c2a0804b0f12 0x6b201dc0010022 0x8040d6405390e2 0xc743c080071706)) (q (w 0xbc02984db0462 0x14075804d0076 0x44004800300fa 0x1ba2001c01f0002) (w 0x12a412186c504d2 0x15ec265831d094e 0xa41bd837d073a 0x21dc3c480bf0042)))))) (q (q (q (q (q (w 0x7c075800300f2 0xd400880050002 0x9b2001c03b005e 0xc06a87890a9e) (w 0x16a001c01f0022 0x15bc0ab81310192 0xe00080030142 0x64011800f002d)) (q (w 0xc09c81310266 0x1fc01280de800b 0x4c40998019003e 0x1e0018139000a) (w 0x15040438bf30c05 0x5b404d80050002 0x6dc5cb802703da 0x6408289df010a))) (q (q (w 0x4cc02b8131000e 0x2600f80030272 0x2fd443884ed1539 0x26b426485088023) (w 0x1d2c5f283270666 0x26c0048011073a 0x277c04281b702da 0x400f8007020a)) (q (w 0x4cc00c8057001e 0x1400181390262 0x1603582ba8007 0x182003c00300e6) (w 0x40ac801f007e 0x4f42f740098096 0x46039806b0176 0xfc00bc8710131)))) (q (q (q (w 0x1bc08f8001003e 0x12c4b680090006 0x1bc08f80168033 0x254269401792da) (w 0x8c41a387810646 0x6400b83f309b6 0x24001806b003e 0x7c00980010096)) (q (w 0xac1d940098036 0x229c239800714ea 0x1bc08c80e70452 0x240ab800300e6) (w 0x1740fb40078002 0x6c00f85410a86 0x304c05b4009800e 0x46039806b0022))) (q (q (w 0x6b2009c1590155 0x4c08f88710116 0x24023801100f2 0x4001806f003e) (w 0xe43174009800e 0x4ec27884ed0b8e 0x55c393809d02da 0x1ac03980070012)) (q (w 0x600f80010006 0x415b40038422 0x260008198800f 0x1ba2008c00103dd) (w 0x1814009c429033e 0x154c00f8a990cea 0x25b400f801103be 0x5e00480350006))))) (q (q (q (q (w 0x37452d82830469 0x4028839506b6 0x5e00b800312da 0x4e00f8a990025) (w 0x4c00cca990c09 0x8841734013803e 0x7cc019802d0fb6 0x400f84db03ce)) (q (w 0x2401a80130037 0x25b400b800103de 0x73c30940138006 0x9fc083813d0c3a) (w 0x884027812d07de 0x7c09c804901f6 0x7bc00d896d002e 0x5c0008013001e))) (q (q (w 0x304400f40138006 0x6e33c85f3004e 0x14421284ad0255 0x19e400d867509b6) (w 0xc4b68013004e 0x1e00380170002 0x2a6437080910dd1 0x7c001801112da)) (q (w 0x415b8009006a 0xc4b6801f0032 0x17aa009c001056e 0x182200bc00b024a) (w 0x7c0e080170016 0x4c00380110006 0xe74290866c8017 0x70426d85d70256)))) (q (q (q (w 0x17cc33c8a990cea 0xc4b6801f0016 0x400382b70022 0x3403782828017) (w 0xe7c14b81348027 0x47c036804508b2 0x4c09c80fb0306 0x32a003c0070016)) (q (w 0x8943ed400b845e 0x400f84db03ce 0x4e00880070232 0x5e003815d00a9) (w 0x28a405e80310c5d 0x1c9c03d401980b2 0x303a006c139001a 0x4cc2e3863100ae))) (q (q (w 0x2d451481550062 0xc43b58035000e 0x2400c80050037 0x440038a29016a) (w 0x1b242d285ea8043 0xd4129801d0c46 0x8400f80030012 0x53c07d401d8022)) (q (w 0x741764023800e 0x840b08009006a 0x760118011003e 0x18f406d83db0031) (w 0x41400a85c70f22 0x2d4036820d0266 0x4400381551452 0x17ac29d8256802b))))))) (q (q (q (q (w 0x2a62010c58b0c46 0x841c7802596b2 0x844a2866c8043 0x540118009006a) (w 0x8600e801f0006 0x19d42f382e30dd1 0x7c00e80150042 0x66400c40158006)) (q (w 0x6a00cc0070002 0x6403d80071452 0x3400780111452 0x1c00a81390136) (w 0x115403788f8801f 0xa841e7827902c2 0x4e4083800d001e 0x3e0088007002a))) (q (q (w 0x140188067006d 0x2d451480010012 0xf40fa4015800e 0x4142d6832102ee) (w 0x83407f80430742 0x28a405a801500da 0x3c008800702aa 0x200c5bb8266802b)) (q (w 0x136c028835b10ba 0x3c00082110046 0xc1200cc011002a 0x400f885d01ee) (w 0xb0415a801e8037 0x5400d880312a6 0x6400082110046 0x212007c011001e)))) (q (q (q (w 0x4cc05f80410016 0x1bc0c6813100fa 0xf3c09c8027001a 0x4400a800f0542) (w 0x179a005c007003e 0xf44355400d804a 0x12007c6e50dd2 0x28451281330192)) (q (w 0x3a002c00702ae 0x19d2007c01f05c6 0x3400787a30aee 0x7bc001801f0232) (w 0x1402b80350002 0x1c12281570012 0x25c26f40058016 0x1453d8013030a))) (q (q (w 0xc0ab800103de 0x33a002c00b000e 0x29ec1148185082a 0x176c12f85e48013) (w 0x184a006c5e71136 0x50430f861d07a2 0x464083800d020e 0x4b400f8011000e)) (q (w 0x140058003002e 0x1c00581570012 0xadc003800b048a 0x2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h79 h95 h96 h97 h109 h117 h123 h125 h126 h128 h143
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1182,Z2242,Z3933⟩,⟨Z353,(R u32 Z1395 32),(R u34 (R u18 Z2561 18) 34),(R Z4055 u109 109)⟩,⟨(R u79 Z646 79),(R u98 Z1740 98),Z2897,(R u79 Z646 79)⟩,⟨(R u82 Z910 82),Z2019,(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1224,Z2270,Z3958⟩,⟨(R u65 Z440 65),(R Z1445 u96 96),(R u123 Z2635 123),Z4105⟩,⟨Z721,(R Z1796 u97 97),(R u123 Z2940 123),Z721⟩,⟨Z969,Z2047,(R u63 Z3270 63),Z969⟩⟩,⟨⟨(R u65 Z232 65),Z1274,Z2370,Z4010⟩,⟨Z522,Z1500,Z2696,(R Z4126 u109 109)⟩,⟨(R u32 Z791 32),(R u117 Z1881 117),(R u127 (R u123 Z3049 123) 127),(R u32 Z791 32)⟩,⟨(R u117 Z1053 117),(R (R Z2111 u97 97) u109 109),Z3641,(R u117 Z1053 117)⟩⟩,⟨⟨Z329,(R u82 Z1332 82),(R Z2460 u176 176),Z4032⟩,⟨Z584,(R u63 Z1571 63),(R u126 (R u117 Z2787 117) 126),Z4154⟩,⟨Z821,Z1961,(R u123 Z3099 123),Z821⟩,⟨(R u82 Z1120 82),(R (R Z2193 u59 59) u171 171),Z3909,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1191 32),Z2254,Z3938⟩,⟨Z387,Z1404,(R u98 (R u82 Z2587 82) 98),Z4061⟩,⟨(R u79 Z656 79),Z1763,(R (R Z2906 u119 119) u128 128),(R u79 Z656 79)⟩,⟨Z917,Z2026,(R u63 Z3232 63),Z917⟩⟩,⟨⟨Z175,(R Z1232 u96 96),(R Z2299 u173 173),Z3983⟩,⟨(R u65 Z449 65),(R Z1469 u157 157),Z2647,Z4111⟩,⟨(R u79 Z755 79),(R u98 Z1828 98),(R Z2963 u125 125),(R u79 Z755 79)⟩,⟨(R u82 Z1007 82),Z2054,(R u63 (R u32 Z3274 32) 63),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1285,(R Z2377 u109 109),Z4017⟩,⟨(R u79 Z543 79),(R u32 Z1512 32),(R u117 Z2736 117),(R Z4131 u109 109)⟩,⟨Z795,Z1905,(R u127 (R u123 Z3056 123) 127),Z795⟩,⟨(R u117 Z1064 117),(R u98 Z2148 98),Z3773,(R u117 Z1064 117)⟩⟩,⟨⟨Z333,(R (R Z1364 u59 59) u155 155),Z2476,Z4039⟩,⟨Z602,(R (R u32 Z1630 32) u160 160),(R u63 Z2811 63),Z4163⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1984 u167 167),Z3111,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1153 u151 151),(R u123 Z2206 123),Z3915,(R Z1153 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1199 32),Z2258,Z3945⟩,⟨Z402,Z1424,(R (R Z2616 u59 59) u179 179),Z4081⟩,⟨Z701,Z1778,(R Z2911 u128 128),Z701⟩,⟨Z949,Z2039,(R u63 Z3238 63),Z949⟩⟩,⟨⟨Z187,Z1248,Z2330,Z3994⟩,⟨Z486,Z1479,Z2679,Z4116⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1838 98),(R u126 Z2992 126),(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R u82 Z1011 82),Z2059,Z3328,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1316 82),(R u63 Z2394 63),Z4023⟩,⟨(R u79 Z550 79),(R u126 Z1535 126),(R (R u117 Z2749 117) u119 119),Z4138⟩,⟨(R u79 Z805 79),(R u98 Z1938 98),(R u127 (R u123 Z3063 123) 127),(R u79 Z805 79)⟩,⟨Z1076,(R u98 Z2157 98),Z3896,Z1076⟩⟩,⟨⟨(R u79 Z340 79),Z1370,(R (R Z2485 u111 111) u128 128),Z4043⟩,⟨Z614,(R u34 (R u1 Z1666 1) 34),(R u63 Z2824 63),Z614⟩,⟨(R u82 (R u65 Z866 65) 82),Z1997,(R u63 Z3137 63),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1158,Z2224,Z3922,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1212,Z2266,Z3952⟩,⟨Z406,Z1440,Z2623,Z4095⟩,⟨Z707,Z1790,(R (R Z2933 u59 59) u185 185),Z707⟩,⟨Z961,Z2043,(R u63 Z3245 63),Z961⟩⟩,⟨⟨(R u65 Z221 65),Z1267,Z2344,Z4000⟩,⟨(R Z509 u66 66),(R (R Z1495 u95 95) u125 125),Z2692,Z4121⟩,⟨Z777,Z1850,(R u126 Z3004 126),Z777⟩,⟨Z1025,Z2063,Z3517,Z1025⟩⟩,⟨⟨Z303,(R u82 Z1325 82),Z2448,Z4027⟩,⟨(R u79 Z557 79),(R Z1547 u96 96),Z2753,Z4146⟩,⟨(R u79 Z812 79),(R u98 Z1948 98),(R (R Z3092 u59 59) u188 188),(R u79 Z812 79)⟩,⟨(R u82 Z1113 82),(R u98 Z2163 98),Z3902,(R u82 Z1113 82)⟩⟩,⟨⟨(R u79 Z344 79),(R u123 Z1383 123),(R Z2513 u53 53),Z4048⟩,⟨Z618,(R u98 Z1735 98),(R Z2880 u184 184),Z618⟩,⟨(R u82 Z903 82),(R (R Z2009 u111 111) u119 119),(R u126 Z3222 126),(R u82 Z903 82)⟩,⟨(R Z1178 u119 119),Z2230,Z3928,(R Z1178 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1184 32),Z2250,Z3934⟩,⟨Z383,(R u32 Z1399 32),(R u98 (R u82 Z2577 82) 98),Z4056⟩,⟨(R u79 Z647 79),(R u98 Z1742 98),Z2898,(R u79 Z647 79)⟩,⟨(R u82 Z912 82),Z2020,(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1227,Z2273,Z3959⟩,⟨(R u65 Z443 65),Z1447,Z2636,Z4107⟩,⟨Z723,Z1799,(R u123 Z2941 123),Z723⟩,⟨(R u82 Z997 82),Z2051,(R u63 (R u32 Z3271 32) 63),(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1277,(R u126 Z2371 126),Z4012⟩,⟨(R u79 Z539 79),(R u32 Z1501 32),Z2697,(R Z4127 u109 109)⟩,⟨Z792,Z1882,(R u127 (R u123 Z3050 123) 127),Z792⟩,⟨Z1057,(R (R Z2115 u97 97) u109 109),Z3642,Z1057⟩⟩,⟨⟨Z330,(R u82 Z1334 82),(R Z2461 u176 176),Z4034⟩,⟨Z595,(R (R u32 Z1627 32) u160 160),(R u126 (R u117 Z2788 117) 126),Z4155⟩,⟨(R Z829 u96 96),(R Z1979 u167 167),(R u123 Z3100 123),(R Z829 u96 96)⟩,⟨Z1129,(R (R Z2195 u59 59) u171 171),Z3911,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1192,Z2255,Z3942⟩,⟨Z395,(R u32 Z1407 32),Z2594,Z4062⟩,⟨(R u79 Z658 79),Z1764,(R (R Z2907 u119 119) u128 128),(R u79 Z658 79)⟩,⟨Z922,Z2028,(R u63 Z3234 63),Z922⟩⟩,⟨⟨Z176,(R Z1233 u96 96),(R Z2300 u173 173),Z3984⟩,⟨(R u65 Z450 65),(R Z1470 u157 157),Z2652,Z4112⟩,⟨(R u79 Z761 79),(R u98 Z1829 98),Z2965,(R u79 Z761 79)⟩,⟨(R u82 Z1008 82),Z2055,Z3317,(R u82 Z1008 82)⟩⟩,⟨⟨Z244,Z1286,(R u63 Z2385 63),Z4018⟩,⟨(R u79 Z544 79),(R u32 Z1514 32),(R u117 Z2745 117),Z4134⟩,⟨(R u32 Z796 32),(R u98 Z1932 98),(R u127 (R u123 Z3057 123) 127),(R u32 Z796 32)⟩,⟨(R u117 Z1065 117),(R u98 Z2151 98),Z3848,(R u117 Z1065 117)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1366 u59 59) u155 155),Z2479,(R Z4040 u109 109)⟩,⟨Z603,(R (R u32 Z1631 32) u160 160),(R u63 Z2814 63),Z4165⟩,⟨(R u82 (R u65 Z859 65) 82),Z1985,Z3113,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1154 u151 151),(R u123 Z2216 123),Z3916,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 Z1200 32),Z2261,Z3949⟩,⟨Z403,Z1428,(R (R Z2619 u59 59) u179 179),(R Z4083 u109 109)⟩,⟨Z702,Z1779,Z2912,Z702⟩,⟨Z950,Z2040,(R u63 Z3239 63),Z950⟩⟩,⟨⟨(R Z190 u66 66),Z1260,Z2331,Z3995⟩,⟨Z489,Z1481,Z2680,Z4117⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1839 98),(R u126 Z2997 126),(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R u82 Z1012 82),Z2060,Z3488,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1319 82),(R u63 Z2396 63),(R Z4024 u109 109)⟩,⟨(R u79 Z551 79),(R u126 Z1536 126),(R (R (R u117 Z2750 117) u119 119) u125 125),Z4139⟩,⟨(R u79 Z807 79),(R u98 Z1942 98),(R u123 Z3068 123),(R u79 Z807 79)⟩,⟨(R u82 Z1103 82),(R u98 Z2158 98),Z3899,(R u82 Z1103 82)⟩⟩,⟨⟨(R u79 Z341 79),(R u123 Z1371 123),(R (R Z2486 u111 111) u128 128),Z4044⟩,⟨Z615,(R u34 (R u1 Z1668 1) 34),(R u63 Z2826 63),Z615⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2005 u111 111) u119 119),(R u63 Z3140 63),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1167,Z2226,Z3923,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1214,Z2267,Z3954⟩,⟨(R u1 Z420 1),(R Z1441 u96 96),Z2624,Z4099⟩,⟨Z713,Z1791,(R (R Z2934 u59 59) u185 185),Z713⟩,⟨Z962,Z2044,(R u63 Z3246 63),Z962⟩⟩,⟨⟨(R u65 Z225 65),Z1268,(R u126 Z2367 126),Z4004⟩,⟨(R Z510 u66 66),(R (R Z1496 u95 95) u125 125),Z2693,Z4122⟩,⟨Z788,Z1852,(R u126 Z3010 126),Z788⟩,⟨(R Z1048 u53 53),Z2064,Z3559,(R Z1048 u53 53)⟩⟩,⟨⟨Z306,(R u82 Z1328 82),(R Z2456 u176 176),Z4028⟩,⟨Z562,(R u63 (R u32 Z1557 32) 63),(R u126 (R u117 Z2781 117) 126),Z4148⟩,⟨Z814,(R u98 Z1949 98),(R (R Z3093 u59 59) u188 188),Z814⟩,⟨(R u82 Z1114 82),Z2166,Z3906,(R u82 Z1114 82)⟩⟩,⟨⟨Z345,(R u123 Z1387 123),(R u117 Z2525 117),Z4051⟩,⟨Z625,(R u98 Z1736 98),(R Z2881 u184 184),Z625⟩,⟨(R u82 Z906 82),(R (R Z2010 u111 111) u119 119),(R u126 Z3223 126),(R u82 Z906 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2233,Z3929,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1187 32),Z2252,Z3936⟩,⟨Z384,(R u32 Z1400 32),(R u98 (R u82 Z2583 82) 98),Z4058⟩,⟨Z650,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2901,Z650⟩,⟨(R u82 Z914 82),Z2021,(R u126 (R Z3228 u125 125) 126),(R u82 Z914 82)⟩⟩,⟨⟨Z139,(R Z1229 u96 96),Z2282,Z3981⟩,⟨(R u65 Z446 65),Z1452,(R u123 Z2640 123),Z4108⟩,⟨(R u79 Z751 79),(R u98 Z1826 98),Z2947,(R u79 Z751 79)⟩,⟨(R u82 Z998 82),Z2052,(R u63 Z3272 63),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1280,(R u126 Z2374 126),Z4013⟩,⟨Z541,(R u32 Z1502 32),Z2699,(R Z4129 u109 109)⟩,⟨(R u32 Z793 32),(R u117 Z1894 117),(R u127 (R u123 Z3051 123) 127),(R u32 Z793 32)⟩,⟨(R u117 Z1058 117),Z2117,Z3756,(R u117 Z1058 117)⟩⟩,⟨⟨(R u79 Z331 79),Z1341,Z2472,Z4036⟩,⟨Z597,(R (R u32 Z1628 32) u160 160),(R u126 Z2793 126),Z4156⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1982 u167 167),(R u123 Z3101 123),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1136,(R (R Z2196 u59 59) u171 171),Z3912,Z1136⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1196 32),Z2256,Z3943⟩,⟨Z399,(R u32 Z1413 32),Z2600,Z4063⟩,⟨(R Z669 u109 109),Z1769,(R (R Z2909 u119 119) u128 128),(R Z669 u109 109)⟩,⟨Z935,Z2029,(R u63 Z3235 63),Z935⟩⟩,⟨⟨Z184,(R Z1234 u96 96),(R Z2302 u173 173),Z3986⟩,⟨(R u65 Z452 65),(R Z1471 u157 157),Z2653,(R Z4114 u109 109)⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z1836 98),Z2969,(R (R u79 Z771 79) u95 95)⟩,⟨(R u82 Z1009 82),Z2056,Z3318,(R u82 Z1009 82)⟩⟩,⟨⟨Z275,(R u18 Z1297 18),(R u63 Z2388 63),Z4020⟩,⟨(R u79 Z545 79),Z1532,(R (R (R u117 Z2747 117) u119 119) u125 125),Z4135⟩,⟨(R u32 Z797 32),(R u98 Z1936 98),(R u127 (R u123 Z3061 123) 127),(R u32 Z797 32)⟩,⟨(R u117 Z1069 117),(R u98 Z2152 98),Z3866,(R u117 Z1069 117)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1367 u59 59) u155 155),(R (R Z2482 u111 111) u128 128),Z4041⟩,⟨Z612,(R (R u32 Z1632 32) u160 160),(R u63 Z2815 63),Z612⟩,⟨(R u82 (R u65 Z862 65) 82),Z1988,(R Z3123 u128 128),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1155 u151 151),(R Z2218 u111 111),Z3918,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 Z1202 32),Z2262,Z3950⟩,⟨Z404,Z1429,(R (R Z2620 u59 59) u179 179),Z4085⟩,⟨Z704,Z1781,Z2919,Z704⟩,⟨Z951,Z2041,(R u63 Z3240 63),Z951⟩⟩,⟨⟨(R Z191 u66 66),Z1262,Z2333,Z3996⟩,⟨Z497,Z1490,Z2690,Z4118⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u98 Z1840 98),(R u126 Z2998 126),(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨Z1021,Z2061,Z3493,Z1021⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1322 82),(R u63 Z2399 63),Z4025⟩,⟨(R u79 Z555 79),(R u126 Z1545 126),(R (R u117 Z2751 117) u125 125),Z4142⟩,⟨(R u79 Z808 79),(R u98 Z1943 98),Z3071,(R u79 Z808 79)⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),Z3900,(R u82 Z1107 82)⟩⟩,⟨⟨Z342,Z1381,Z2488,Z4046⟩,⟨Z616,(R u34 (R u1 Z1669 1) 34),Z2859,Z616⟩,⟨(R u82 Z901 82),(R Z2006 u111 111),(R u126 Z3220 126),(R u82 Z901 82)⟩,⟨(R Z1176 u95 95),Z2228,Z3924,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1215,Z2268,Z3955⟩,⟨(R u65 Z434 65),(R Z1442 u96 96),(R u123 Z2629 123),Z4103⟩,⟨Z719,(R Z1793 u97 97),(R (R Z2935 u59 59) u185 185),Z719⟩,⟨Z964,Z2045,(R (R u63 (R Z3247 u59 59) 63) u191 191),Z964⟩⟩,⟨⟨(R u65 Z227 65),Z1271,Z2368,Z4006⟩,⟨(R Z511 u66 66),(R (R Z1497 u95 95) u125 125),Z2694,(R Z4124 u109 109)⟩,⟨(R u32 Z789 32),Z1854,Z3015,(R u32 Z789 32)⟩,⟨Z1051,Z2076,Z3632,Z1051⟩⟩,⟨⟨Z310,(R u82 Z1329 82),(R Z2458 u176 176),Z4030⟩,⟨Z565,(R u63 (R u32 Z1560 32) 63),(R u117 Z2782 117),Z4149⟩,⟨Z816,Z1955,(R (R Z3094 u59 59) u188 188),Z816⟩,⟨(R u82 Z1115 82),Z2170,Z3907,(R u82 Z1115 82)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1388 u95 95),(R Z2538 u97 97),Z4053⟩,⟨Z628,(R u98 Z1737 98),(R Z2883 u184 184),Z628⟩,⟨(R u82 Z907 82),Z2011,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u82 Z907 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2235,(R Z3930 u109 109),(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z1190 32),Z2253,Z3937⟩,⟨Z386,(R u32 Z1401 32),(R u98 (R u82 Z2586 82) 98),Z4059⟩,⟨Z652,Z1746,Z2904,Z652⟩,⟨(R u82 (R Z916 u66 66) 82),Z2025,(R (R u126 Z3229 126) u128 128),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z172,(R Z1230 u96 96),(R Z2297 u173 173),Z3982⟩,⟨(R u65 Z447 65),Z1454,(R Z2643 u119 119),Z4110⟩,⟨(R u79 Z752 79),(R u98 Z1827 98),(R u123 Z2953 123),(R u79 Z752 79)⟩,⟨(R u82 Z1000 82),Z2053,(R u63 (R u32 Z3273 32) 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1282,(R u126 Z2375 126),Z4014⟩,⟨Z542,(R u32 Z1503 32),(R u117 Z2732 117),(R Z4130 u109 109)⟩,⟨(R u32 Z794 32),(R (R Z1900 u97 97) u109 109),(R u127 (R u123 Z3055 123) 127),(R u32 Z794 32)⟩,⟨Z1063,(R u98 Z2145 98),Z3765,Z1063⟩⟩,⟨⟨Z332,(R (R Z1363 u59 59) u155 155),Z2474,Z4038⟩,⟨Z598,(R (R u32 Z1629 32) u160 160),(R u126 Z2794 126),Z4162⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1983 u167 167),(R u123 Z3105 123),(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1151 u151 151),(R u123 Z2204 123),Z3914,(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 Z1197 32),Z2257,Z3944⟩,⟨Z401,Z1423,(R (R Z2615 u59 59) u179 179),Z4079⟩,⟨Z700,Z1777,(R (R Z2910 u119 119) u128 128),Z700⟩,⟨Z948,Z2031,(R u63 Z3236 63),Z948⟩⟩,⟨⟨Z185,Z1235,Z2329,Z3991⟩,⟨Z455,Z1478,Z2678,Z4115⟩,⟨(R (R u79 Z772 79) u111 111),(R u98 Z1837 98),(R Z2990 u62 62),(R (R u79 Z772 79) u111 111)⟩,⟨(R u82 Z1010 82),Z2057,Z3324,(R u82 Z1010 82)⟩⟩,⟨⟨Z287,(R u18 Z1303 18),(R u63 Z2390 63),Z4022⟩,⟨Z547,(R u126 Z1533 126),(R (R (R u117 Z2748 117) u119 119) u125 125),Z4137⟩,⟨(R u79 Z804 79),(R u98 Z1937 98),(R u127 (R u123 Z3062 123) 127),(R u79 Z804 79)⟩,⟨Z1070,(R u98 Z2154 98),Z3895,Z1070⟩⟩,⟨⟨Z336,Z1369,(R (R Z2484 u111 111) u128 128),Z4042⟩,⟨Z613,(R u34 (R u1 Z1663 1) 34),(R u63 Z2823 63),Z613⟩,⟨(R u82 (R u65 Z864 65) 82),Z1991,(R u63 Z3136 63),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1156,Z2223,Z3921,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1211,Z2265,(R Z3951 u109 109)⟩,⟨Z405,Z1430,(R u123 Z2622 123),Z4091⟩,⟨Z705,Z1789,Z2922,Z705⟩,⟨Z960,Z2042,(R u63 Z3244 63),Z960⟩⟩,⟨⟨(R u1 Z206 1),Z1264,Z2342,(R Z3998 u109 109)⟩,⟨Z498,(R Z1494 u95 95),Z2691,Z4120⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1841 98),(R u126 Z3003 126),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1023,Z2062,Z3496,Z1023⟩⟩,⟨⟨Z300,(R u82 Z1323 82),Z2435,Z4026⟩,⟨(R u79 Z556 79),(R u126 Z1546 126),(R (R (R u117 Z2752 117) u119 119) u125 125),Z4145⟩,⟨(R u79 Z810 79),(R u98 Z1944 98),Z3091,(R u79 Z810 79)⟩,⟨(R u82 Z1109 82),(R u98 Z2161 98),Z3901,(R u82 Z1109 82)⟩⟩,⟨⟨(R u79 Z343 79),(R u123 Z1382 123),(R Z2511 u53 53),Z4047⟩,⟨Z617,(R u34 (R Z1729 u2 2) 34),Z2869,Z617⟩,⟨(R u82 Z902 82),(R (R Z2008 u111 111) u119 119),(R u126 Z3221 126),(R u82 Z902 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2229,Z3926,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1218,Z2269,Z3957⟩,⟨(R u65 Z437 65),(R Z1443 u96 96),(R u123 Z2634 123),(R Z4104 u109 109)⟩,⟨Z720,(R Z1795 u97 97),(R (R Z2938 u59 59) u185 185),Z720⟩,⟨Z967,Z2046,(R u63 Z3269 63),Z967⟩⟩,⟨⟨(R u65 Z231 65),Z1273,(R u126 Z2369 126),Z4009⟩,⟨Z512,(R (R Z1499 u95 95) u125 125),Z2695,(R Z4125 u109 109)⟩,⟨Z790,Z1867,(R u127 (R u123 Z3045 123) 127),Z790⟩,⟨Z1052,Z2094,Z3639,Z1052⟩⟩,⟨⟨(R u79 Z328 79),(R u82 Z1331 82),(R Z2459 u176 176),Z4031⟩,⟨Z572,(R u63 (R u32 Z1562 32) 63),(R u117 Z2783 117),Z4150⟩,⟨Z818,Z1958,(R (R Z3096 u59 59) u188 188),Z818⟩,⟨(R u82 Z1119 82),(R (R Z2191 u59 59) u171 171),(R Z3908 u109 109),(R u82 Z1119 82)⟩⟩,⟨⟨Z349,Z1394,(R u34 (R u18 Z2551 18) 34),Z4054⟩,⟨(R u79 Z645 79),(R u98 Z1739 98),(R Z2884 u184 184),(R u79 Z645 79)⟩,⟨(R u82 Z909 82),Z2016,(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u82 Z909 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2240,Z3931,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
