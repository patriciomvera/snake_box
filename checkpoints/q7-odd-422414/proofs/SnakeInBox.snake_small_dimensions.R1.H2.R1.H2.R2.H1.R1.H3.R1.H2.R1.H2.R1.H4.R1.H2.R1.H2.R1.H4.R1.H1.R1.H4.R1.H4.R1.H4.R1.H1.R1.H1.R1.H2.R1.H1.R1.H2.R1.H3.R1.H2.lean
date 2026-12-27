import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2575902 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119856431841296) (lf 90119) (lf 90119)) (lf 1876149) (lf 1663171) (lf 66528037642281)) (node (node (lf 3154239495) (lf 12483584058) (lf 3154239495) (lf 3154239495)) (lf 8633913990596238000266) (lf 6241787981) (lf 66528305946681)) (node (node (lf 84023517546404981246148614) (lf 15435874371) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 92487031319405306755432466) (lf 6241820755) (lf 3522863)) (node (lf 121508719730837) (lf 101717040857240) (lf 990912328639266970) (lf 3490145))) (node (node (node (lf 4764852231) (lf 13087473688) (lf 4764852231) (lf 4764852231)) (lf 100616656707719) (lf 6912925767) (lf 129207851638955)) (node (node (lf 82209907429036952849072140) (lf 1335408) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906349229) (lf 5436432399) (lf 3162371)) (node (node (lf 7969822190145161560200) (lf 133055269191766) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4094074931) (lf 1761367) (lf 3506491)) (node (lf 87971601793166) (lf 846779546229620890) (lf 995415378645057692) (lf 3506539))) (node (node (node (lf 1138699) (lf 10469531676) (lf 1138699) (lf 1138699)) (lf 11879653543) (lf 7047094345) (lf 62129454063665)) (node (node (lf 5570256915) (lf 133052584837166) (lf 5570256915) (lf 5570256915)) (lf 96768768655502) (lf 7583965257) (lf 3522833)) (node (node (lf 87421711769739) (lf 16242221170) (lf 87421711769739) (lf 87421711769739)) (lf 31339772796967) (lf 66526426882133) (lf 3211591)) (node (lf 2214830097) (lf 12685107381) (lf 8929260084949279064226) (lf 3178869))) (node (node (node (lf 13624369291) (lf 10603749406) (lf 13624369291) (lf 13624369291)) (lf 58827026554891) (lf 58829979623499) (lf 133605898215603)) (node (node (lf 954862087519248530) (lf 117660227125306) (lf 954862087519248530) (lf 954862087519248530)) (lf 97318524526737) (lf 102158438002440724053245970) (lf 3195173)) (node (lf 8043492070650799079562) (lf 3825655849) (lf 119311374647496) (lf 3424599)) (node (lf 352291) (lf 4228325409) (lf 1612345848116297766) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 128652524994576) (lf 1335431) (lf 1335431)) (lf 56628003282983) (lf 1646787) (lf 128108407095464)) (node (node (lf 96216999387275) (lf 14362001443) (lf 96216999387275) (lf 96216999387275)) (lf 4094042157) (lf 7315496973) (lf 1693419988130136120)) (node (node (lf 84628054252200188107210772) (lf 917571) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 102816485367955) (lf 5973385237) (lf 3309875)) (node (lf 8117414157133615939724) (lf 33539064487979) (lf 6241869901) (lf 3309923))) (node (node (node (lf 9597689991) (lf 15369175064) (lf 9597689991) (lf 9597689991)) (lf 127005338427527) (lf 98531217821732469624815622) (lf 129207784521898)) (node (node (lf 6493974569610265067656) (lf 1335416) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941189316623) (lf 183623811153934) (lf 3260675)) (node (node (lf 32437673631771) (lf 126458467762266) (lf 32437673631771) (lf 32437673631771)) (lf 7852204085) (lf 1540279456911474758) (lf 3375425)) (node (lf 10738720910) (lf 846779546229620890) (lf 5973352481) (lf 3342701))) (node (node (node (lf 5033287691) (lf 10469810204) (lf 5033287691) (lf 5033287691)) (lf 12416589993) (lf 14564270279) (lf 1657386792259289136)) (node (node (lf 14161191059) (lf 13087719478) (lf 14161191059) (lf 14161191059)) (lf 62125695688749) (lf 14027423888) (lf 3277083)) (node (node (lf 120407060603027) (lf 15435956326) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579666835947542) (lf 66526426882121) (lf 3244363)) (node (lf 2214797329) (lf 12685058205) (lf 860261) (lf 3252619))) (node (node (node (lf 112710479126669) (lf 10604027934) (lf 112710479126669) (lf 112710479126669)) (lf 90068884532266470469812234) (lf 99740291233316286277107722) (lf 1099011914909499570)) (node (node (lf 47830433718291) (lf 126456320278586) (lf 47830433718291) (lf 47830433718291)) (lf 1466419) (lf 118211795902611) (lf 3326245)) (node (lf 8043618172539877081226) (lf 66524279136281) (lf 51133398212635) (lf 3211609)) (node (lf 1400995) (lf 3825606689) (lf 127558852821190) (lf 3539327)))) (node (node (node (node (lf 1597579) (lf 85772107743256) (lf 1597579) (lf 1597579)) (lf 56628003266567) (lf 1876169) (lf 58830516477995)) (node (node (lf 96217938911371) (lf 1876003) (lf 96217938911371) (lf 96217938911371)) (lf 7315234829) (lf 13758980237) (lf 2007229)) (node (node (lf 119307817394313) (lf 983107) (lf 119307817394313) (lf 119307817394313)) (lf 133603213631667) (lf 16443416787) (lf 3408183)) (node (lf 18144022454287) (lf 11584834534455804051498) (lf 12839352759550854397980) (lf 3424615))) (node (node (node (lf 13355835527) (lf 133051108442136) (lf 13355835527) (lf 13355835527)) (lf 8486322021408760414342) (lf 127008023044231) (lf 13429720636300764741676)) (node (node (lf 7674638256168252850312) (lf 13087653934) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11142112670088899674126) (lf 663629) (lf 3350935)) (node (node (lf 50029859659795) (lf 14630715482) (lf 50029859659795) (lf 50029859659795)) (lf 12685058227) (lf 119311441748167) (lf 3522881)) (node (lf 2214846493) (lf 4094124077) (lf 193519952724000) (lf 3457393))) (node (node (node (lf 9597722763) (lf 10469900316) (lf 9597722763) (lf 9597722763)) (lf 15637881001) (lf 15638077641) (lf 64329148424243)) (node (node (lf 945853788618653843) (lf 15369420854) (lf 945853788618653843) (lf 945853788618653843)) (lf 7583703087) (lf 63227757764691) (lf 3522845)) (node (node (lf 102815008776339) (lf 133056611369066) (lf 102815008776339) (lf 102815008776339)) (lf 101167352135846) (lf 66526426865689) (lf 3440975)) (node (lf 88521357631633) (lf 516143) (lf 1908965) (lf 3473785))) (node (node (node (lf 1171471) (lf 10604118046) (lf 1171471) (lf 1171471)) (lf 129205167038635) (lf 129207314768011) (lf 66528306159669)) (node (node (lf 47832447000599) (lf 12483231802) (lf 47832447000599) (lf 47832447000599)) (lf 63225878454323) (lf 120410953375891) (lf 3326247)) (node (lf 85837127663781805736280076) (lf 8120639529) (lf 1558296054712582170) (lf 3473755)) (node (lf 1384611) (lf 1441185969377509408) (lf 127008761233574) (lf 9663963152)))) (node (node (node (node (lf 1105927) (lf 95667712540696) (lf 1105927) (lf 1105927)) (lf 88859811120682653817520134) (lf 1026937276964864194) (lf 1630361895557480490)) (node (node (lf 783713206178758790) (lf 15436374118) (lf 783713206178758790) (lf 783713206178758790)) (lf 15906218155) (lf 15906611405) (lf 16443613405)) (node (node (lf 972865490711117960) (lf 15369683030) (lf 972865490711117960) (lf 972865490711117960)) (lf 8929043885775664726162) (lf 14564368533) (lf 3522871)) (node (lf 10551816850933027127310) (lf 103916399648939) (lf 121510733389981) (lf 3342697))) (node (node (node (lf 92919001391241) (lf 10940022812) (lf 92919001391241) (lf 92919001391241)) (lf 3825606697) (lf 5436416071) (lf 130307900154029)) (node (node (lf 1812127763) (lf 15369355310) (lf 1812127763) (lf 1812127763)) (lf 96218744414351) (lf 925777) (lf 3547567)) (node (node (lf 50031738707987) (lf 15705350250) (lf 50031738707987) (lf 50031738707987)) (lf 12416622741) (lf 14497276102) (lf 3227973)) (node (lf 2214846481) (lf 4094074909) (lf 106994141352965631956762658) (lf 3359091))) (node (node (node (lf 10403045515) (lf 10940039198) (lf 10403045515) (lf 10403045515)) (lf 58827026571307) (lf 8560262142083443769480) (lf 1666395090623021106)) (node (node (lf 117108257235091) (lf 133053121708086) (lf 117108257235091) (lf 117108257235091)) (lf 3288670225) (lf 50033618214931) (lf 3473695)) (node (node (lf 120409073901723) (lf 16241328242) (lf 120409073901723) (lf 120409073901723)) (lf 12349530278) (lf 66526426767385) (lf 3162451)) (node (lf 88521290514576) (lf 4228341791) (lf 57731273482311) (lf 3219847))) (node (node (node (lf 2080497675) (lf 11678277678) (lf 2080497675) (lf 2080497675)) (lf 129204361715851) (lf 1679437) (lf 16443662549)) (node (node (lf 30238650327047) (lf 14631329882) (lf 30238650327047) (lf 30238650327047)) (lf 63225610002451) (lf 8929188018558074372242) (lf 3309867)) (node (lf 121506572230797) (lf 101717107974297) (lf 120410684874907) (lf 3318163)) (node (lf 1482921) (lf 614467) (lf 62129454243881) (lf 102264245534736))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 9664503824) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1026919682631073954) (lf 1728707) (lf 108807456308923179341512744)) (node (node (lf 3154370575) (lf 1597475) (lf 3154370575) (lf 3154370575)) (lf 3288703019) (lf 7315529805) (lf 66527500640313)) (node (node (lf 1253401) (lf 15436636262) (lf 1253401) (lf 1253401)) (lf 102816619602099) (lf 7852433491) (lf 3211569)) (node (lf 6936696433977169445004) (lf 101717040758936) (lf 120410617757850) (lf 3514795))) (node (node (node (lf 2617434119) (lf 117657945423896) (lf 2617434119) (lf 2617434119)) (lf 127005875314855) (lf 5839052807) (lf 129758144512202)) (node (node (lf 82209907429036952849072136) (lf 16241279011) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218125) (lf 5436399631) (lf 3187075)) (node (node (lf 1269787) (lf 14362280022) (lf 1269787) (lf 1269787)) (lf 7852171315) (lf 48934106587159) (lf 3522875)) (node (lf 87971601793166) (lf 103366643826858) (lf 6241853521) (lf 3178861))) (node (node (node (lf 5033271307) (lf 13087506460) (lf 5033271307) (lf 5033271307)) (lf 12416524455) (lf 7047159881) (lf 1657386792527921232)) (node (node (lf 5570453523) (lf 11677925422) (lf 5570453523) (lf 5570453523)) (lf 96218677297294) (lf 5436416017) (lf 3277077)) (node (node (lf 102815008792731) (lf 983141) (lf 102815008792731) (lf 102815008792731)) (lf 31339772796951) (lf 5973401673) (lf 3293511)) (node (lf 2214830097) (lf 103916399599773) (lf 8929278099347788546210) (lf 3277173))) (node (node (node (lf 13624500363) (lf 13087522846) (lf 13624500363) (lf 13624500363)) (lf 58827831861259) (lf 7181393995) (lf 134156727894226)) (node (node (lf 954862087519273109) (lf 119859250413626) (lf 954862087519273109) (lf 954862087519273109)) (lf 97318524493969) (lf 102158438020455122562727954) (lf 3227941)) (node (lf 8043618172539944263826) (lf 3825655833) (lf 119311240331416) (lf 3473751)) (node (lf 417827) (lf 4094107697) (lf 1612345848116068390) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 9664593936) (lf 1597575) (lf 1597575)) (lf 56628540153895) (lf 1679555) (lf 1925227)) (node (node (lf 87420906365063) (lf 14362632278) (lf 87420906365063) (lf 87420906365063)) (lf 3288702989) (lf 14027432139) (lf 1693419987324829752)) (node (node (lf 119307817394325) (lf 1597552) (lf 119307817394325) (lf 119307817394325)) (lf 133603213615283) (lf 7852499029) (lf 3326259)) (node (lf 8117414155484147122316) (lf 33539064487963) (lf 6241869853) (lf 3342691))) (node (node (node (lf 11208302727) (lf 126454038577176) (lf 11208302727) (lf 11208302727)) (lf 127005875298439) (lf 127008023060679) (lf 1941613)) (node (node (lf 7674566190327676371080) (lf 100067235512366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 25841409253391) (lf 183623811121166) (lf 3285391)) (node (node (lf 50029859676187) (lf 128657491050586) (lf 50029859676187) (lf 50029859676187)) (lf 7852236853) (lf 1540279456911474710) (lf 3440961)) (node (lf 10671571086) (lf 102816283967642) (lf 193520221225040) (lf 3285391))) (node (node (node (lf 2885902347) (lf 15369207836) (lf 2885902347) (lf 2885902347)) (lf 11879653513) (lf 15638012103) (lf 1990771)) (node (node (lf 12013756563) (lf 117659958689846) (lf 12013756563) (lf 12013756563)) (lf 3288719401) (lf 14027391120) (lf 3375389)) (node (node (lf 102814874558603) (lf 133056342933606) (lf 102814874558603) (lf 102814874558603)) (lf 11437260579666835849238) (lf 66526426882073) (lf 3342667)) (node (lf 270361) (lf 12684992669) (lf 893029) (lf 3375481))) (node (node (node (lf 112711552868493) (lf 15369224222) (lf 112711552868493) (lf 112711552868493)) (lf 102816082665643) (lf 129207314784459) (lf 133605831098546)) (node (node (lf 17044108140551) (lf 128655343566906) (lf 17044108140551) (lf 17044108140551)) (lf 32439284441139) (lf 133605361361107) (lf 3162407)) (node (lf 1286173) (lf 3825639449) (lf 50033349713947) (lf 3359067)) (node (lf 1466531) (lf 1441185969646010416) (lf 127558852821158) (lf 83572547584016)))) (node (node (node (node (lf 1335443) (lf 86871619387416) (lf 1335443) (lf 1335443)) (lf 56628540137479) (lf 1745101) (lf 1630362445917470794)) (node (node (lf 96217938911367) (lf 1335397) (lf 96217938911367) (lf 96217938911367)) (lf 11879686315) (lf 14832771277) (lf 1941725)) (node (node (lf 119309428072601) (lf 1597560) (lf 119309428072601) (lf 119309428072601)) (lf 133602945163411) (lf 14295916693) (lf 3424567)) (node (lf 18144022421519) (lf 11584834534455804051482) (lf 14832853205) (lf 3457383))) (node (node (node (lf 13356032135) (lf 10201530392) (lf 13356032135) (lf 13356032135)) (lf 1384489) (lf 963880284776317062) (lf 13429734148748914294828)) (node (node (lf 7674638256168252833928) (lf 117659421818926) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11142112670088899641358) (lf 7583965261) (lf 3449251)) (node (node (lf 32437673615371) (lf 15435874405) (lf 32437673615371) (lf 32437673615371)) (lf 12148170901) (lf 118761685926086) (lf 3547567)) (node (lf 2214846493) (lf 4094124061) (lf 1859683) (lf 3482023))) (node (node (node (lf 10403029131) (lf 133051376877596) (lf 10403029131) (lf 10403029131)) (lf 15637749897) (lf 15638143177) (lf 1666395641519816786)) (node (node (lf 46732801122323) (lf 126456051843126) (lf 46732801122323) (lf 46732801122323)) (lf 62125695688721) (lf 63228026200147) (lf 3359007)) (node (node (lf 120407194820755) (lf 15704457322) (lf 120407194820755) (lf 120407194820755)) (lf 101167352135846) (lf 8120901705) (lf 3457359)) (node (lf 88521357598865) (lf 516127) (lf 1941733) (lf 3506553))) (node (node (node (lf 2080514063) (lf 133051511095326) (lf 2080514063) (lf 2080514063)) (lf 129204227498123) (lf 981896882577490058) (lf 66528305913909)) (node (node (lf 30238650327059) (lf 14362001475) (lf 30238650327059) (lf 30238650327059)) (lf 63225475784723) (lf 133605092909203) (lf 3162411)) (node (lf 121506840682651) (lf 8120639513) (lf 1558295504352788506) (lf 3490139)) (node (lf 1417379) (lf 1441184869865881632) (lf 1908841) (lf 10939924496)))) (node (node (node (node (lf 4764803079) (lf 100065759117336) (lf 4764803079) (lf 4764803079)) (lf 100617059377319) (lf 1630279) (lf 130307900334283)) (node (node (lf 1187857) (lf 15704342563) (lf 1187857) (lf 1187857)) (lf 12685025453) (lf 14832738445) (lf 15906611389)) (node (node (lf 972878685320454292) (lf 126458199326806) (lf 972878685320454292) (lf 972878685320454292)) (lf 8929061900174174208146) (lf 16443482325) (lf 3211577)) (node (lf 10551816850933027094542) (lf 103916399648923) (lf 14832853149) (lf 3359083))) (node (node (node (lf 110511187435657) (lf 95667980976156) (lf 110511187435657) (lf 110511187435657)) (lf 7046832169) (lf 5973286983) (lf 62129722695761)) (node (node (lf 3422740499) (lf 126455514972206) (lf 3422740499) (lf 3422740499)) (lf 792729753094504590) (lf 663569) (lf 3383707)) (node (node (lf 50031738707979) (lf 917605) (lf 50031738707979) (lf 50031738707979)) (lf 16443187381) (lf 14430126278) (lf 3293509)) (node (lf 270367) (lf 4094009373) (lf 106994141370980030466244642) (lf 3391859))) (node (node (node (lf 11476787339) (lf 95668115193886) (lf 11476787339) (lf 11476787339)) (lf 58827831877675) (lf 1663051) (lf 134706483716307)) (node (node (lf 99516339658901) (lf 12214796342) (lf 99516339658901) (lf 99516339658901)) (lf 7583703081) (lf 63227757748243) (lf 3490079)) (node (lf 120409073868947) (lf 12282380454) (lf 103972048106303450790821912) (lf 3293523)) (node (lf 88521156264080) (lf 4228309039) (lf 57731273482279) (lf 3416479))) (node (node (node (lf 3154239499) (lf 12214255651) (lf 3154239499) (lf 3154239499)) (lf 129205167022219) (lf 5436448843) (lf 16443662517)) (node (node (lf 47830836371463) (lf 1876035) (lf 47830836371463) (lf 47830836371463)) (lf 63225878437907) (lf 8929206032956583854226) (lf 3359023)) (node (lf 103914654638229) (lf 101717107875993) (lf 120960977617098) (lf 3375457)) (node (lf 1876137) (lf 680003) (lf 66527500755017) (lf 9664225296))))) (node (node (node (node (node (lf 1138823) (lf 15369109520) (lf 1138823) (lf 1138823)) (lf 1368103) (lf 1859779) (lf 108807751456828358694338600)) (node (node (lf 81604190059559036492267526) (lf 1335363) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 4094009387) (lf 5436448781) (lf 1693419988130267224)) (node (node (lf 31338296188951) (lf 15704342595) (lf 31338296188951) (lf 31338296188951)) (lf 100617462112403) (lf 6241853525) (lf 3162419)) (node (lf 8117288054694580748428) (lf 101716906541208) (lf 1810525) (lf 3539297))) (node (node (node (lf 4764917767) (lf 119856968712216) (lf 4764917767) (lf 4764917767)) (lf 100617059360903) (lf 6912794631) (lf 129758144512170)) (node (node (lf 114910844559503) (lf 16241680498) (lf 114910844559503) (lf 114910844559503)) (lf 1433647) (lf 5033746447) (lf 3195139)) (node (node (lf 17044376608787) (lf 14630559834) (lf 17044376608787) (lf 17044376608787)) (lf 4094107701) (lf 48934106488855) (lf 3277117)) (node (lf 10738720922) (lf 103366643826842) (lf 6241853473) (lf 3244397))) (node (node (node (lf 1812062219) (lf 117658213859356) (lf 1812062219) (lf 1812062219)) (lf 11342766217) (lf 7047028745) (lf 1657386792527921200)) (node (node (lf 10403094675) (lf 102266795671606) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 7583965201) (lf 3211543)) (node (node (lf 120407194837147) (lf 1876088) (lf 120407194837147) (lf 120407194837147)) (lf 31339772698647) (lf 8120901719) (lf 3342663)) (node (lf 270365) (lf 12685107373) (lf 1876069) (lf 3309941))) (node (node (node (lf 86321394720907) (lf 117658348077086) (lf 86321394720907) (lf 86321394720907)) (lf 90067113590792198824411146) (lf 6107521035) (lf 134156727894194)) (node (node (lf 17044108140563) (lf 12483076154) (lf 17044108140563) (lf 17044108140563)) (lf 97318457409704) (lf 120410953392339) (lf 3260709)) (node (lf 8043618172539944263818) (lf 8120639543) (lf 1794139) (lf 3490135)) (node (lf 811043) (lf 4094107681) (lf 1612345298024710182) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 133050571571216) (lf 1204363) (lf 1204363)) (lf 30239724199943) (lf 1679561) (lf 59930565173323)) (node (node (lf 96216999387271) (lf 14630469667) (lf 96216999387271) (lf 96216999387271)) (lf 7315267629) (lf 14832738507) (lf 2007277)) (node (node (lf 119307280490633) (lf 16241279043) (lf 119307280490633) (lf 119307280490633)) (lf 133602810945683) (lf 14564368595) (lf 3391797)) (node (lf 8117414157133615890572) (lf 33539064422427) (lf 6241820701) (lf 3359079))) (node (node (node (lf 13355786375) (lf 128653061865496) (lf 13355786375) (lf 13355786375)) (lf 6715398561535624495238) (lf 118210990497927) (lf 62129722712141)) (node (node (lf 7674638247921714299016) (lf 102266258800686) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 34637770711055) (lf 183623408467982) (lf 3293443)) (node (node (lf 50031738724379) (lf 14630649946) (lf 50031738724379) (lf 50031738724379)) (lf 93091568025198314593337364) (lf 1540279456911376406) (lf 3473729)) (node (lf 1318945) (lf 1548349) (lf 193520221224992) (lf 3375473))) (node (node (node (lf 5033385995) (lf 126454307012636) (lf 5033385995) (lf 5033385995)) (lf 15637815465) (lf 13490512009) (lf 64329148555347)) (node (node (lf 14161240211) (lf 119858981978166) (lf 14161240211) (lf 14161240211)) (lf 62125695688745) (lf 1728595) (lf 3391773)) (node (node (lf 120407060603019) (lf 15436021862) (lf 120407060603019) (lf 120407060603019)) (lf 11437260579116744491030) (lf 8120901717) (lf 3359055)) (node (lf 270353) (lf 516155) (lf 958565) (lf 3424633))) (node (node (node (lf 918828891648401546) (lf 126454441230366) (lf 918828891648401546) (lf 918828891648401546)) (lf 129204361732267) (lf 120410282221707) (lf 2007157)) (node (node (lf 30238650343447) (lf 12483166266) (lf 30238650343447) (lf 30238650343447)) (lf 63225610018867) (lf 120410819158163) (lf 3211559)) (node (lf 51131384569877) (lf 8120639541) (lf 1558296054712647754) (lf 3391835)) (node (lf 1859747) (lf 1441185969646010400) (lf 1044962122311188646) (lf 85771570872336)))) (node (node (node (node (lf 1597587) (lf 10200834072) (lf 1597587) (lf 1597587)) (lf 88858040197222780681601030) (lf 1876173) (lf 1630362445917470762)) (node (node (lf 711647915559436422) (lf 1876131) (lf 711647915559436422) (lf 711647915559436422)) (lf 12684992683) (lf 15906513101) (lf 1941693)) (node (node (lf 119309428007049) (lf 119861129461846) (lf 119309428007049) (lf 119309428007049)) (lf 133603213598867) (lf 14832836821) (lf 3473719)) (node (lf 17044242358287) (lf 11584834534455803985946) (lf 121510733455517) (lf 3211625))) (node (node (node (lf 891803995215036551) (lf 86871887822876) (lf 891803995215036551) (lf 891803995215036551)) (lf 3288670247) (lf 1035937878814244998) (lf 15906726093)) (node (node (lf 1204243) (lf 119858445107246) (lf 1204243) (lf 1204243)) (lf 11142112669538808283150) (lf 663625) (lf 3482023)) (node (node (lf 50029859659787) (lf 15436914790) (lf 50029859659787) (lf 50029859659787)) (lf 16443154611) (lf 118761685926086) (lf 3178821)) (node (lf 2214846489) (lf 33539064504349) (lf 63229100089443) (lf 3506545))) (node (node (node (lf 11476770955) (lf 10469965852) (lf 11476770955) (lf 11476770955)) (lf 1400875) (lf 14564270217) (lf 1666395641519816754)) (node (node (lf 10182981059645284720658) (lf 128655075131446) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 3288702993) (lf 63227623530515) (lf 3408159)) (node (node (lf 102815008776331) (lf 16241279088) (lf 102815008776331) (lf 102815008776331)) (lf 12349530290) (lf 5973286937) (lf 3490127)) (node (lf 88521223381137) (lf 4228341815) (lf 2007269) (lf 3539321))) (node (node (node (lf 3154255887) (lf 10604183582) (lf 3154255887) (lf 3154255887)) (lf 102816082649227) (lf 1053954476615417994) (lf 13724904574675183108148)) (node (node (lf 47830836371475) (lf 14362894422) (lf 47830836371475) (lf 47830836371475)) (lf 32439284424723) (lf 133605361344659) (lf 3195179)) (node (lf 103914386186389) (lf 66524279021593) (lf 121510733439179) (lf 3244381)) (node (lf 1482915) (lf 1597507) (lf 66528037642343) (lf 95667175669776)))) (node (node (node (node (lf 1543626759) (lf 102264782405656) (lf 1543626759) (lf 1543626759)) (lf 96218610196615) (lf 5839069255) (lf 130307900334251)) (node (node (lf 44533509398543) (lf 15704809578) (lf 44533509398543) (lf 44533509398543)) (lf 11879686285) (lf 8707854109071898132620) (lf 134156258083004)) (node (node (lf 972878684850651272) (lf 128657222615126) (lf 972878684850651272) (lf 972878684850651272)) (lf 1482805) (lf 14832803989) (lf 3359035)) (node (lf 10551816850382935736334) (lf 103916399583387) (lf 14832803997) (lf 3391851))) (node (node (node (lf 900812294115631238) (lf 100066027552796) (lf 900812294115631238) (lf 900812294115631238)) (lf 7046897705) (lf 7047028807) (lf 62129722695729)) (node (node (lf 5570224147) (lf 128654538260526) (lf 5570224147) (lf 5570224147)) (lf 96768768688294) (lf 7583965201) (lf 3244303)) (node (node (lf 85231410240267290920763402) (lf 1876080) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12685058197) (lf 1777753) (lf 3342661)) (node (lf 2214830105) (lf 11658617006051033448476) (lf 133606435250403) (lf 3424627))) (node (node (node (lf 13624270987) (lf 100066161770526) (lf 13624270987) (lf 13624270987)) (lf 32438747488267) (lf 6107537483) (lf 134706483716275)) (node (node (lf 117108525703317) (lf 12482797626) (lf 117108525703317) (lf 117108525703317)) (lf 7583703057) (lf 63228026183699) (lf 3522847)) (node (lf 120409073868939) (lf 1515577) (lf 119311441764505) (lf 3342675)) (node (lf 1335331) (lf 4228309023) (lf 56631493189671) (lf 3359103))) (node (node (node (lf 25840603750407) (lf 12215148598) (lf 25840603750407) (lf 25840603750407)) (lf 6862972516324592599178) (lf 6241755211) (lf 1103514964915290292)) (node (node (lf 47832447049751) (lf 1597541) (lf 47832447049751) (lf 47832447049751)) (lf 92484965266054652776169490) (lf 1744981) (lf 3457327)) (node (lf 121508719763613) (lf 833265998702641304) (lf 120960977617050) (lf 3440993)) (node (lf 1482925) (lf 811075) (lf 66527500754985) (lf 13087408144))))) (node (node (node (node (node (lf 1204359) (lf 126453501706256) (lf 1204359) (lf 1204359)) (lf 30239724216359) (lf 11953940565911115726914) (lf 108807751488355205353373736)) (node (node (lf 87420906365067) (lf 1597603) (lf 87420906365067) (lf 87420906365067)) (lf 7315234859) (lf 7315628109) (lf 1693419988130267192)) (node (node (lf 48932092846101) (lf 15705071722) (lf 48932092846101) (lf 48932092846101)) (lf 133602945179827) (lf 7852466261) (lf 3277107)) (node (lf 8117414157133615939732) (lf 1531963) (lf 6241869909) (lf 3162467))) (node (node (node (lf 4765048839) (lf 10201374744) (lf 4765048839) (lf 4765048839)) (lf 127005875364007) (lf 56630687883271) (lf 129758144315562)) (node (node (lf 97316510998665) (lf 983075) (lf 97316510998665) (lf 97316510998665)) (lf 26941189349391) (lf 183623811153990) (lf 3227907)) (node (node (lf 17044376608779) (lf 15369715802) (lf 17044376608779) (lf 17044376608779)) (lf 3825639445) (lf 47834326425623) (lf 3350935)) (node (lf 87971601793166) (lf 103366643761306) (lf 6241787937) (lf 3309933))) (node (node (node (lf 2885804043) (lf 119857237147676) (lf 2885804043) (lf 2885804043)) (lf 15637749927) (lf 14027399367) (lf 1657386792527724592)) (node (node (lf 12013707411) (lf 12214362166) (lf 12013707411) (lf 12013707411)) (lf 3288719405) (lf 14027423944) (lf 3424537)) (node (node (lf 102814874558611) (lf 128658296356966) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579666835947558) (lf 5973401625) (lf 3162443)) (node (lf 2214797329) (lf 12685107357) (lf 827491) (lf 3342709))) (node (node (node (lf 95118293082253) (lf 119857371365406) (lf 95118293082253) (lf 95118293082253)) (lf 90068884478223274941366282) (lf 7181262859) (lf 134156727763122)) (node (node (lf 30238247673875) (lf 15369453626) (lf 30238247673875) (lf 30238247673875)) (lf 97318323159184) (lf 133605092925651) (lf 3309861)) (node (lf 8043618171440365453450) (lf 66524279136297) (lf 51133398278219) (lf 3539287)) (node (lf 1368227) (lf 4094042145) (lf 127008828350631) (lf 3506559)))) (node (node (node (node (lf 1335435) (lf 9664659472) (lf 1335435) (lf 1335435)) (lf 56628540203047) (lf 1745097) (lf 59930564976683)) (node (node (lf 96217938927759) (lf 14631067738) (lf 96217938927759) (lf 96217938927759)) (lf 7315365933) (lf 15906480331) (lf 2007261)) (node (node (lf 119309428007061) (lf 16241942642) (lf 119309428007061) (lf 119309428007061)) (lf 102816619585683) (lf 14832804051) (lf 3359031)) (node (lf 1302559) (lf 32439015923739) (lf 6241755165) (lf 3408231))) (node (node (node (lf 11208351879) (lf 10201464856) (lf 11208351879) (lf 11208351879)) (lf 8486285992611741450374) (lf 127007083520135) (lf 62129722712109)) (node (node (lf 7674638256168252850316) (lf 11677491246) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11142112670088899674150) (lf 1712209) (lf 3326211)) (node (node (lf 32437673615379) (lf 133055537627226) (lf 32437673615379) (lf 32437673615379)) (lf 12416622771) (lf 1540278906820018198) (lf 3506497)) (node (lf 18144022470681) (lf 4094124085) (lf 193520221159456) (lf 3441009))) (node (node (node (lf 5033517067) (lf 128653330300956) (lf 5033517067) (lf 5033517067)) (lf 12416524425) (lf 14564335817) (lf 64329148555315)) (node (node (lf 14161436819) (lf 12214640694) (lf 14161436819) (lf 14161436819)) (lf 3288719377) (lf 50033618231379) (lf 3490077)) (node (node (lf 120409073885339) (lf 15704391786) (lf 120409073885339) (lf 120409073885339)) (lf 101717107957927) (lf 5973385241) (lf 3408207)) (node (lf 88521357631641) (lf 516151) (lf 1876195) (lf 3449251))) (node (node (node (lf 918828892453707914) (lf 128653464518686) (lf 918828892453707914) (lf 918828892453707914)) (lf 102815948431499) (lf 129206375243915) (lf 66528306159701)) (node (node (lf 47830836387863) (lf 133053390143546) (lf 47830836387863) (lf 47830836387863)) (lf 32439150206995) (lf 133605361377491) (lf 3309863)) (node (lf 85837127663781805736280084) (lf 3825541145) (lf 1558296054712647706) (lf 3440987)) (node (lf 10773348927599370633250) (lf 1441185969645944864) (lf 127558852591782) (lf 86871082516496)))) (node (node (node (node (lf 873787397950750854) (lf 10939990040) (lf 873787397950750854) (lf 873787397950750854)) (lf 88859811084653856798556166) (lf 1876181) (lf 1630362445917274154)) (node (node (lf 783705509597364358) (lf 15435874339) (lf 783705509597364358) (lf 783705509597364358)) (lf 11611234445) (lf 14027432077) (lf 1810621)) (node (node (lf 828750302635262088) (lf 14362124374) (lf 828750302635262088) (lf 828750302635262088)) (lf 6863008549520194945170) (lf 16443449557) (lf 3506487)) (node (lf 10551816850933027127318) (lf 11584834533905444192282) (lf 14832853197) (lf 3309929))) (node (node (node (lf 84122371432583) (lf 10469269532) (lf 84122371432583) (lf 84122371432583)) (lf 3825541159) (lf 1646665) (lf 15906726061)) (node (node (lf 5570207763) (lf 11677769774) (lf 5570207763) (lf 5570207763)) (lf 97318524510375) (lf 7583965257) (lf 3514795)) (node (node (lf 50031738740763) (lf 15704342629) (lf 50031738740763) (lf 50031738740763)) (lf 12685090997) (lf 14497276114) (lf 3195205)) (node (lf 2214846481) (lf 33539064438813) (lf 106993846205060452603936802) (lf 3539313))) (node (node (node (lf 13624254603) (lf 10603487262) (lf 13624254603) (lf 13624254603)) (lf 32438747504683) (lf 15638012041) (lf 1666395641519685682)) (node (node (lf 86321931657363) (lf 12214730806) (lf 86321931657363) (lf 86321931657363)) (lf 7583703085) (lf 63228026216531) (lf 3440927)) (node (node (lf 120407194820747) (lf 983152) (lf 120407194820747) (lf 120407194820747)) (lf 101167352135846) (lf 8120901657) (lf 3539279)) (node (lf 88521290514584) (lf 4228341807) (lf 1892455) (lf 3187075))) (node (node (node (lf 25840603750411) (lf 11677319203) (lf 25840603750411) (lf 25840603750411)) (lf 129205167055019) (lf 1053962173196812426) (lf 13724918087123332661300)) (node (node (lf 47832446984211) (lf 14630469699) (lf 47832446984211) (lf 47832446984211)) (lf 63225878470707) (lf 8043744303020015894674) (lf 3244331)) (node (lf 121506572230805) (lf 94300641405253634983526424) (lf 121510733439131) (lf 3342685)) (node (lf 1417385) (lf 581699) (lf 62129454243913) (lf 100065222246416)))) (node (node (node (node (lf 2617368583) (lf 10201096216) (lf 2617368583) (lf 2617368583)) (lf 127005338443943) (lf 6912811079) (lf 130307900137643)) (node (node (lf 44533509398541) (lf 917539) (lf 44533509398541) (lf 44533509398541)) (lf 15906250925) (lf 5436432455) (lf 3129406)) (node (node (lf 972878685320454280) (lf 14362214486) (lf 972878685320454280) (lf 972878685320454280)) (lf 3825639475) (lf 9003002018649834406036) (lf 3391803)) (node (lf 88521357615247) (lf 102816351084699) (lf 14832738461) (lf 3457387))) (node (node (node (lf 900812294652502150) (lf 102265050841116) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046766601) (lf 5973352521) (lf 62129722499121)) (node (node (lf 3422773267) (lf 11677859886) (lf 3422773267) (lf 3422773267)) (lf 96768768688270) (lf 7583965261) (lf 3490065)) (node (node (lf 87421711769747) (lf 16241279077) (lf 87421711769747) (lf 87421711769747)) (lf 1499191) (lf 5973401685) (lf 3162439)) (node (lf 2214830105) (lf 103916399665309) (lf 8634112179769926238370) (lf 3473779))) (node (node (node (lf 11476885643) (lf 102265185058846) (lf 11476885643) (lf 11476885643)) (lf 58827831894059) (lf 7181279307) (lf 134706483585203)) (node (node (lf 954862087250813074) (lf 13087752250) (lf 954862087250813074) (lf 954862087250813074)) (lf 91882494582086001678942224) (lf 102157552558725185994768402) (lf 3178789)) (node (lf 6862900449933387776138) (lf 3825655861) (lf 119311441666201) (lf 3359063)) (node (lf 319523) (lf 4228243487) (lf 1612345848116297798) (lf 3383707))) (node (node (node (lf 2080497671) (lf 12482723875) (lf 2080497671) (lf 2080497671)) (lf 8633859947400709554314) (lf 7315497035) (lf 66528306077785)) (node (node (lf 47832446984199) (lf 1876163) (lf 47832446984199) (lf 47832446984199)) (lf 92487031301390908245950482) (lf 5973385299) (lf 3506479)) (node (lf 121506572181645) (lf 101717040857256) (lf 120960977551514) (lf 3473761)) (node (lf 1876141) (lf 1630403) (lf 66528037642313) (lf 117657408552976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c24adc4ef0a65 0xb443fa495d8b96 0x12e4253495f85ba 0x177a4b1c95712c3) (w 0x17824b2c3f707fa 0x10624b3c1df03ca 0xb744074969889e 0x25b63ef878c92d7)) (q (w 0x1ca4369c7df0da5 0x20aa4b8c19712df 0x1f7c39449738aae 0x25de4b783ee92eb) (w 0x25e64ab8557105d 0x25ee1e98137032d 0x24c443a88f10376 0x1cc635c873092fb))) (q (q (w 0x25cc4a6497f87e2 0x260609183a492e7 0x1cac4c1c7cf0f99 0x1f343e787ae930b) (w 0x17a24c4c649130f 0x157c20c498b8b7a 0x263e3ef86fa931b 0x26461e883cf1155)) (q (w 0x264e3e687cf0ef9 0x6ec2d849958b62 0x26662fa8684932f 0x1a7a4cdc6d30ef5) (w 0x1dea35dc6bb0fba 0x1f7c3ee499d8fbe 0x268634f877b133f 0x25b43e549a38b62)))) (q (q (q (w 0x1c763ef871c934b 0x269e4a484c5100d 0x17944d4c6b50f25 0x267e4cf87ca9357) (w 0x25d437d49ad8d3e 0x26be1ae83548df7 0x25a24d8c2470c11 0x1f7c3d649b38916)) (q (w 0xd524dbc7dd136b 0x179c1ad49b98626 0x1b724ddc3130cd6 0x1f243d249bd8d72) (w 0x270631886e3137f 0x101c31889bf0e71 0x1afe3c186be937f 0xaba4e1c2770585))) (q (q (w 0x26244cc49c5841e 0x271e18883549313 0x1eb24e4c22506b1 0xc441d149cb931e) (w 0x273e16883f0939b 0x2746496858b10a1 0x1fa24e9c7e70d3d 0x1b7636e869f0d72)) (q (w 0x275637e87b30db1 0x211a4ebc3b310a1 0xe924ecc3ed0766 0x217a4edc31502a2) (w 0x188a4eec85b04ee 0x23124efc401080a 0x6624f0c3cd079e 0x27960dd89e3826e))))) (q (q (q (q (w 0x279e4a4822311ad 0x88c2f7825106a5 0x27ae12f82b093d3 0x27b61e883cd1159) (w 0x23c44f7c5451345 0x73c42249f191c2 0x155c48a88230b16 0x6b42d885af0a8a)) (q (w 0x27d6341864893e7 0x1dec3d683f10b62 0x8a42f749f78e52 0x7ac18a801693f3) (w 0x1c163eb870493f7 0x19124fec365068d 0x14e2166c2cd0c02 0x1e324ffc447089e))) (q (q (w 0x111c21a4a01936a 0x27564ea81989407 0x1ca24c0c3ad1301 0x89c2f54a058e3a) (w 0x28261e383a4940f 0x5a505c1a510b5 0x5a506c8f51116 0x22ac464887d0122)) (q (w 0x28462af8118941f 0x1e02509c3cd07dd 0x285e3978a158f06 0x1d523a9c7b30ea5) (w 0x286637f87558f06 0x16ba359c6b30e25 0xf5442f47139336 0x5240a6801687ab)))) (q (q (q (w 0x1dae3ef876a9437 0x1adc3904a1d8ef6 0x287e3ed871e8e43 0x238a390c7210ee5) (w 0x286e46f88811436 0x223e47c888f002d 0x286c0a781470296 0x237c44080169437)) (q (w 0x288609f81411103 0x7bc36187ab0dc9 0x1ac439e40d581aa 0x1a7a361c6e9080e) (w 0x15744c64a238fc6 0x289635a86fc931b 0x58a513c72d0566 0x57a0b1c165001a))) (q (q (w 0x5a0b2c011002a 0x100c2bd4895912a 0x1f7c3874a298802 0x28ae35b87168e1f) (w 0x1d82516c6db0696 0x1f7c3af47618f9e 0x1b5a517c7cb0ebf 0x1ae43db4a318d66)) (q (w 0x28ac1a64a338c92 0x21f400b4a358db6 0x1ecc3f24a379192 0x1bf634f86fd1473) (w 0x1ae43804a3b8566 0x28fe3b08750947b 0x290646583651245 0x1062521c22706b5)))))) (q (q (q (q (q (w 0x151446d4a458b2e 0x1d7c3bd4a479196 0x1ade35b86da9493 0x7bc38d87d90dc1) (w 0xc0435587068db7 0x222c10146ab8dca 0x1cd4203471b9232 0x7bc35886e89117)) (q (w 0x101c193873d0d63 0x5c02c82c28dd3 0xe9c1d180cb069e 0xf3c42e4a4b84d6) (w 0x293e04881a6949b 0x1992528c1510349 0x29562e78a538baa 0x295e1d2805f0745))) (q (q (w 0x1dea52cc05b0755 0x5a52dc2b3131e 0x2314464887d14a2 0x297650b83ee90fb) (w 0x14da52fc1590355 0x7ac1ad4a6189e2 0x5444474a6383ce 0xaf2532c15902aa)) (q (w 0x2440d54a6784ee 0x14ea535c15514d3 0x28da536c3ff0806 0x29be0aa8151079e) (w 0x7ba538c2770c4d 0x16f431249c19382 0x289e51383ee94e7 0x1d3253ac1530349)))) (q (q (q (w 0x29e63bd8a778fbe 0x29f62d78a7b8956 0x1b623b6c7db0ed9 0x6040704a7f8ea6) (w 0x22b2540c33d0a3a 0x217a541c85b07b2 0xf5e54183df07ae 0x17ba3a8c7cf0ea1)) (q (w 0x89c1614a83844e 0xfbc4ba87dc950b 0xecc42649758d3e 0xecc4774a8791d2) (w 0xf4442d4a8990a6 0x10142f84a8b87a6 0x17d42f14a8d87fe 0x250c36d8376951f))) (q (q (w 0x21e4458801686ef 0x298e53180168db7 0x16d44374a9194da 0x38254ac8731527) (w 0x16640c24a978666 0x173c2ea86629533 0x2a7613a82be9537 0x2a7e2ae84e90a6d)) (q (w 0x1f9a117c1e7045d 0x1b740cd47e78f06 0x104420b85609543 0x2a9618783549547) (w 0x1924553c6b50f61 0x22cc2a288c29553 0x1e6e3ef879a9557 0xe061c181f90701))))) (q (q (q (q (w 0x1ef21c1c2cf07e1 0x16c05447bd8f9e 0x1f7c3dc4aad80aa 0x2abe0e781a48f73) (w 0x2ac60fb81fd06fd 0x2ace1ff84030a69 0x1c463dd87db0e21 0x116255ac13f0349)) (q (w 0x1f2c3454ab784a2 0xcbc19b83a49573 0x2af6124871a9577 0x1b7c55fc7d70d41) (w 0x984560c1ef0006 0x19bc3444ac384b2 0x2b1e3ed87ba958b 0x1e3a564c25f0569))) (q (q (w 0x19642f287bb0fb6 0x2b2e22a803c8f77 0x1bee15886fb07dd 0x1a8635186a10005) (w 0x20ca351c2930501 0x230a566c36306ca 0x22aa567c8f104be 0x5642be4ad186ca)) (q (w 0x1ae635c872295a7 0x1702391c20f0bc9 0x1c522e0c1ed0b9e 0x1843144ad58d6a) (w 0x1743144ad780be 0xd941f84ad980b6 0x2b762fa868a95b7 0x26d632489b50e99)))) (q (q (q (w 0x1ad63d886b50e59 0x13143244adf87e2 0x29162c98a4495c3 0x56c2be4ae38af6) (w 0x1e7e3d9879e95cb 0x2b9e14a829b057d 0x1e4a574c241057d 0xbdc1c94ad595aa)) (q (w 0x2bb612f861695d7 0x13e23cec7db0f39 0xb8c1604aef8a22 0x2bce2da861895e3) (w 0xac257ac6b90721 0x100c2c149cb9396 0x1f5c3ac4af78802 0x1a2257cc7350eb3))) (q (q (w 0x1f5c3a34afb8cda 0x2bf62f9868a8e8f 0x202a2f6c5f30bd9 0xb4457fc8bf059e) (w 0x257c57f4b01854a 0x2c0e3af87ac95ff 0x34419c851901c5 0x2c1e2778582960b)) (q (w 0x14ea584c7cf0f21 0x145420c4b0b8066 0x124c4ff8537161b 0x2c462248536961f) (w 0x6aa589c48d0af9 0x7f41734b1582a6 0x2c66174835a962f 0xb0a58dc1f70709))))))) (q (q (q (q (q (q (w 0x1e7c30b4b1d84f2 0x272e4e58646963f 0x8ba380ca330e01 0xd6c519c3550486) (w 0x2c8e0d280cb1643 0x205e4108817002d 0x1cd23d7c7af0c91 0x1cd62038003157e)) (q (w 0x208617582f51581 0x69a0f8c1f1002d 0x16cc3324abf810e 0x2c9e188835a964b) (w 0x7ba594c3110755 0x173c2df46c38d86 0x2cae22484328b7f 0x16c252eca5d0b59))) (q (q (w 0x1e0c3da4b2d898a 0x2cbe27785368f6b 0x2cc62cb846b0afd 0x198a599c98d0a71) (w 0x2cd6275857d0a36 0x7ba588cb110a75 0x126c05646ab8d56 0xa44361449b8926)) (q (w 0x65c4cd85ac966f 0x2c4e58985829673 0x19aa59dc0ef032d 0x179c2e04b3d8622) (w 0x2d061828354967f 0x267e34f899f0d11 0x1f825a1c9a10b59 0x1a7c2b68b458eda)))) (q (q (q (w 0x11742328734968f 0x15ec03084749693 0x197c33e4b4b8afa 0x19b43424b4d866a) (w 0x2d3e2f486630be6 0xfe016844d007d 0x133e26c84cf0e69 0x2d46231812b0ae1)) (q (w 0x6644cdc99b0b61 0x2d5603984bb16a7 0x2d5e1ec8129032d 0x17d42ab89950d15) (w 0x2d660e881a8932b 0x100420c84e508e5 0x2ba657482c296b7 0x2d762b78a1d0b59))) (q (q (w 0x6a25afc6350c45 0x1ed43c04b6183a6 0x1ed618886648f03 0x69a5b1c4b90c8d) (w 0x12e42d74b65828a 0x21c0e981a096cf 0x16c453c84a68343 0x28ae515876496d3)) (q (w 0xd225b5c58b1075 0x266c0cb4b6d9462 0x2dc625c864296df 0x16c25b9c58b1685) (w 0x155c2d64b75896a 0x2de625d87f496ef 0x1f9e34f87e70ec9 0x1b744bd4b7b8a5a))))) (q (q (q (q (w 0x1f863f0869e96fb 0x2dfe110837b06b1 0x198a39ec73d080d 0x2e0e2de8b818cf2) (w 0x1e4e34f8a390f25 0x28e645f85f50bbe 0x17d42ef89a50d15 0x6925c2c8bb117e)) (q (w 0x26742d54b87835a 0x28042ef499d8fba 0x28062fa84b90c86 0x2dea3b2c7830ec9) (w 0x22fa5c4c0fd07ba 0x19e433185b31402 0x27ea5c5c62b0842 0x2e2c4594b8d84f6))) (q (q (w 0x1ae43f44b8b9186 0x190a5c7c69f072e 0x22fc2fa8999130e 0x1ccc38c4b919176) (w 0x1a7c1a487e90e33 0x2e5607883691727 0x14ea5cbc1cb1685 0x230c5008b998836)) (q (w 0x19e433185b31716 0x280631588bb117e 0x2e2e45f84b91721 0x14da500cb831401) (w 0xcc1ac4b918a7a 0x26b64d689989737 0x28045cec6350831 0x16ba500c8b11172)))) (q (q (q (w 0x2c0c2944b9f943a 0x2aac25c84210c86 0x18d420c84e71166 0x22e445f88c30bea) (w 0x2804266862b1162 0xc444f64b039176 0x2e8e21085289743 0x1a7a5d2c0fd032d)) (q (w 0x17d42ef49b7936e 0x2ea61248358974f 0x101a5d5c2230bd5 0x22e45ce47398e72) (w 0xcc2194bad9162 0x14a25d7c5e90bd6 0x1ec420d87b30ec6 0x182412386430be2))) (q (q (w 0x2aac25c8baf0be6 0x22e45d684e71166 0x2804266862b1162 0x1ec645f8b030b7a) (w 0x1ece2f489b10be1 0x1c7e38f87db0fc1 0xdc05549b1872a 0x2a2c0ac89ec9403)) (q (w 0x1cee39d84069607 0x177c33685b30cc5 0x1f3c3e587911332 0x17d43ee87e30fbe) (w 0x1f3c14687ae8fbb 0x2e2c3d187cd0c62 0x1e1c33687d70d0a 0x22bc2d985bb0cc6)))))) (q (q (q (q (q (w 0x182c32588b710ee 0x22fc25c88bb0bea 0x1dec1f085b08c63 0x2e143c687df0d3e) (w 0x22ec2fa87dd0bbe 0x2e641f0c8bf0972 0x11e429b853d0c62 0x230c45c88b10832)) (q (w 0x108431883e08f1b 0x230c23c88bb1556 0x22c420c878d1166 0xa344df46319172) (w 0x1ebe4c986848f1b 0x5a3e6c99d0d3d 0x5040d4813f0116 0x282c42d883b0fea))) (q (q (w 0x6b40dd81c5039a 0x101a3eec8b110f2 0x29ec2d847e395f2 0x1dce3c18772933b) (w 0x160a505cba11321 0x1f9434f4a7b82ba 0x2be607e83488fcb 0x22ea5c2c9ad117d)) (q (w 0x2e1445d4a399472 0x147e06e851e970b 0x2aac45d842107c1 0x22cc46186630b66) (w 0x188c031847287c3 0x19e41f04b8b8c4a 0x1c7c1c943e18c62 0x2e6629b83e08e3f)))) (q (q (q (w 0x1a2c5d0c98507d9 0x20641d683730396 0x14f428a898d0d3a 0x199c2fa8a0b1732) (w 0x22e41f08679117e 0x18c420987b11162 0x1e421f0c8bb1186 0x15ba318c9610ea2)) (q (w 0x129a3a8c69f168a 0x10844b047918842 0xe6414a827c9417 0x2aac2f98684968b) (w 0x2e6646188b1175e 0x2daa5c1cb8307c1 0x32c06385ab0316 0x2e6421880171722))) (q (q (w 0x1d343ef877b0f96 0x21e43d9841b12c2 0x22fc25c88b11172 0x19ac5a286630cda) (w 0x123424888b510f2 0x22e45c1841908d6 0x188c031845b1162 0x1ec41f08a730b7a)) (q (w 0x1d36039819887c3 0x17023efc41b0955 0x31c54b45c1880a 0x2a5e1ff8b3e90f3) (w 0xc6a2dfc1ed0b7d 0x79c116431b83d6 0x13de20184f6845b 0x170a33ec5d50cf9))))) (q (q (q (q (w 0xffc21945c383da 0xc660f583188867 0x9f227dc40309f5 0x7a4140427d83d2) (w 0x9fe0f4827e8503 0x13e2239c40108e5 0x79c11844f98806 0x10d61ff84348463)) (q (w 0x11d218bc1eb062d 0x100423b44758802 0x26ce20089b288ef 0x2bba304c5d10c11) (w 0x7a43514aef8806 0x2cae1ff8b2a8d47 0x99a59fc5d51699 0x1724301426783c2))) (q (q (w 0x19d62e686748c07 0x11a2214c3f70851 0x784134446987f2 0x18162e4860484d3) (w 0x19da303c5c90c0d 0x78c18046778b9a 0xbfe0f182fe8603 0x85217ec1e305f9)) (q (w 0x172c319421583be 0x138e1fd84e28c67 0x138226fc3fb09bd 0x78413244e187f6) (w 0x8660ef821884cb 0x16e210bc1df042d 0x7942db45b983ca 0x16ee0f285ba8b6f)))) (q (q (q (w 0x280a58ec0911639 0xf3c4fe4a0387fe 0x2d161ee8ba493fb 0x2c3a1bbc8a706ed) (w 0x7845614b0f94da 0x2d261fc8b489587 0x292a267c3fb099d 0x1ab40014a4b83e6)) (q (w 0x1abe35780028d5b 0xa352c6a50005 0x1aa400146a78d4e 0x1aa636f81ee8007) (w 0x7ba36fc6e103dd 0x1b940f746e18dc6 0x7be37381ee8dc7 0x101a196c70d0659))) (q (q (w 0x1fa434f44078e6e 0x1b363ed86cc8d3f 0x1b1a196c7db0659 0x1e0c36746c78f9e) (w 0x1b0639986c08d9f 0x1e1a368c7330da1 0x1f5c39f46e58fae 0x1bae3eb86ea8dcf)) (q (w 0x1bd2379c7d70de5 0x1f6435246f58fb2 0x1b7e3ec86de8d4b 0x1a9a203c7d9080d) (w 0x1f2437046a78f92 0x1c363e487388dc3 0x1b8a001c7ab0005 0x1de43a146e38f56)))))))) (q (q (q (q (q (q (q (w 0x1cde3bc875a8e67 0x1cea356c7790d59 0x1c9c37847398ef2 0x1c2e393870a8de3) (w 0x5a357c7270d5d 0x7d400b41e783ce 0x7b60f6801683eb 0x5a0eec1dd002d)) (q (w 0x7ac00b41e983d2 0x7ce0f9801683d7 0x5a393c885002d 0x216400b473b9126) (w 0x1d0e44c80168e7f 0x5a3adc8a5002d 0x20e400b47799142 0x1e1e45480168f07))) (q (q (w 0x5a3d5c89d002d 0x2410140178fe6 0x3e00782028013 0x80a009c0130405) (w 0xff42dc4203910e 0x16de1fe85b68b73 0x16e22ddc3fd0b75 0x171c2db45b98b8e)) (q (w 0x16ee2e385ba8b6f 0x16fa3e4c8ff1129 0x173c2e147cf880a 0x1f5e2888b3e8b87) (w 0x7720f6c40503d9 0xfd439341dd9106 0x1cee47e873a8e4f 0x1cfa101c8ff0405)))) (q (q (q (w 0x240c3a1473f90c6 0x1d6e487875a8e87 0x1e0a3bcc90b0ef1 0x244c3c347839086) (w 0x1eae48387aa8f0f 0x279200bc7fd002d 0x6e45aa47d987b2 0x14bc0ca84ac8fb7)) (q (w 0x1db43b087530ae6 0x1fa63f08a230fca 0x1e423f9c22b062d 0xac117479188c6) (w 0x3c00481ea9073 0x2216231857290b3 0x1f82443c3b307d9 0x118c5a348938eda))) (q (q (w 0x17ec2fe86c2912b 0x22760038b209133 0xeac1d2829504fd 0x228600680cd04ff) (w 0xfba452c6bb0e51 0x1ad432348a98e62 0x2cfe356870893cb 0x14aa5a3c20506b1)) (q (w 0x19aa517c689145e 0x662288c6650a22 0x2d362568a7f94fe 0x1aba5aac1430749) (w 0x2dae0cd80fb01ea 0x2e0e211841d0e69 0x13da5ccc89316a1 0x8ac1ac4ba5819e))))) (q (q (q (q (w 0xd641288608975b 0x27964f283ee9763 0x1a2a5d9c8a507e1 0x1d724c2c3f1130a) (w 0x2436d4bb58d5e 0x65a5dbc00f0026 0x12f43234bb98dba 0x29fe53f84a89777)) (q (w 0x6a25dec00702cd 0x12f453f4bbf80e2 0xba45924bc180e6 0x2f0e17489ae964b) (w 0x2f1609184cd0af9 0x2d225e3c4310a75 0x106c2534bc989ba 0x2f3639883ec9797))) (q (q (w 0xfb2517c0f1145d 0x2f2c2994bcf914a 0x22ea5e5c4cd0ace 0xbc0f34bd18f66) (w 0x28be1b48a2e97a7 0x108c5eac41d1691 0x2f6639c879697af 0x180a5edc0f51691)) (q (w 0x6a23cac6df0f2a 0x10845e84bdd8116 0x1b6a5e8c8b90836 0x15fa5efc15702a6) (w 0x14da5f0c45b0246 0x1ad43244be3899a 0x33c44e46b587e2 0x2f963de876e913b)))) (q (q (q (w 0x18ca5f3c0310a75 0x2eda5f4c613050e 0x1f8c2704bb79172 0x22ec2de8bd08fc7) (w 0xf8426685290842 0x2f46010842887c3 0x2fae25c84a912c2 0x10625f6c4b90f99)) (q (w 0x19625f7c59d0b3e 0x17643214bf18b66 0x1eb43098beb12c2 0x274c35d879d0eaa) (w 0x1ec445e84630fc2 0x17662a285530c56 0x147e33c84e70a3d 0x2f423d4c6b10f51))) (q (q (w 0x101c25484a70e82 0xfb23d8c5530b46 0x1f742d74beb8396 0x1b6a5fac4b917e7) (w 0x69402c808b027e 0x73442d87f50352 0xfb25fbc5b1132e 0x19c41b686570642)) (q (w 0x27dc16b82db03de 0x154c2d28bcb0e72 0x20ec5fb853d1556 0x2fd42c485870b16) (w 0x28543aa86bb0972 0x1ef434f873113a6 0x22bc43b88c31446 0x257c4fb4bcb916e)))))) (q (q (q (q (q (w 0x155c41d881903aa 0x6b42d785b10b16 0x2fde266853297eb 0x2fd45e54bf98836) (w 0x12e435d89d3142a 0x8d40f74bcb9186 0x2ff6266856e97f7 0x2e2a5e5cbcb117d)) (q (w 0x26845f94bff881a 0x300645f84b917e7 0x16e427087370f11 0x12a45e884a689c3) (w 0x300e218853897a3 0x10ac231898b1179 0x17cc2fa88bb0f62 0x1f943aa8aa70c86))) (q (q (w 0x168c2a285d913a6 0x22dc2a984070e82 0x18ac2c38589115e 0x16f431145d9917e) (w 0x116c23188bd180b 0x22bc45b88bb0f62 0x301e2a285870b12 0x1abc09881a310b5)) (q (w 0x2f8c2b98123008a 0x2584254842500e2 0x1924146895d08c6 0x2fd460385f50c86) (w 0x1db43aa8a15154e 0x1f844e987e50d76 0x1cf42d1853d10ee 0x22dc2a9870d0f4a)))) (q (q (q (w 0x17642c38589115e 0x2f2c55588bf1182 0x19d22eccc011186 0x16c2194c68b0652) (w 0x12e44e98a150fba 0x17662ec87dd917e 0x2f2e33c84e70cc5 0x1992194c3290d09)) (q (w 0x11f42534bf58cf6 0x743574c018902 0x301e25584a70092 0x1074294852d09b6) (w 0x16443ba87770e1a 0x1f042f983289813 0x22ec2dc86e50bd2 0x2d9442d4c0b8b66))) (q (q (w 0x301c3ae4b658326 0x14a429680bd09c6 0x303e2478474981b 0x304625a841d1819) (w 0x2d960d6807116c9 0x534609c4710afd 0x121c1f48646982b 0x22bc45b81c51812)) (q (w 0x302260bc4b910ee 0x21dc45788b7038a 0x11c40a486da9813 0x17bc115857b0afa) (w 0x133432883491156 0x12a420d8b650a56 0x163c23e8c011076 0x1a2c2f98c090b0a))))) (q (q (q (q (w 0x1c6445a8c17133e 0x288c4c187610d3e 0x16c43f28aa70eaa 0x194625c89d3142a) (w 0x4141ae811f1031 0x115c229852b0d16 0x2d3c2f484cd0be6 0x30342de841b07c2)) (q (w 0x21dc45786511182 0x1d5451189830ec2 0x274c50a85b1035a 0x22cc55588bf0972) (w 0x14aa082c5d91186 0x12a43098b650c9a 0x163c243847d1076 0x22d460b899f1812))) (q (q (w 0x1f843ce8a230ec2 0x16c43f28aa70eaa 0xf8625c89d3142a 0x194638687750b21) (w 0x121c23e8c0b0c25 0x22bc45b81c50ca2 0xf846088c0d0836 0x22bc45d8105117a)) (q (w 0x288c4c1876110ee 0x16c43aa87e10f3a 0x22fc25c89d3142a 0x176446188b31556) (w 0x14a43268c0c820b 0x175c21089991472 0x230c43b88af020a 0x12e455588b30bb2)))) (q (q (q (w 0x1d5451189830ec2 0x15fa082c8bf13a6 0x265c115885b17be 0xd74568835915a2) (w 0x267c5b284a908b6 0x142c41d852b170a 0x16c4082858d0a02 0x274c3b08755142a)) (q (w 0x2aac45f84b91446 0x176445a88c31166 0x30c26f41058b0a 0x14da061c6550ca6) (w 0x12423443e1931a 0x2aa326c4ab094e 0x421447758922 0x1d043a484690c9a))) (q (q (w 0x154c203870d0f62 0x2cca000c5a30a9a 0x423c8c010836 0x22dc45c88b10c16) (w 0x155c40c8521115e 0x19643088b8e8003 0x22b45dc8c0705f6 0x1b6c5ef815d10b6)) (q (w 0x48c29c841b0862 0x15ec2bf84cd09e2 0x22dc39e87b108b6 0x14842c28877115e) (w 0x16942a685530a7a 0x1d5451187bd0b46 0x9923d8c8bb13a6 0x195c37a81ef05e2))))))) (q (q (q (q (q (q (w 0x1d0439980470506 0x185c266867f0c02 0x190c32384a917a2 0x11e4243847d1696) (w 0x22fc00088bd0f62 0x148443b88b71162 0x288c3de85a30aa6 0x274c3aa87e10f3a)) (q (w 0x230c3ee87e5154e 0x176445a8585020a 0x1924243878c8003 0x22fc37ac5f50c86) (w 0x230c45788b70c16 0x1ec620d85388e67 0x22b6243847d0c25 0x190c324862f17f5))) (q (q (w 0x19c433f85e1117e 0x1ce444587590186 0x1ccc45e85b5115a 0x1ef43ce8aa70002) (w 0x288c3f087e51612 0x148443b88af116e 0x15342a985d9020a 0x230446187dd0b46)) (q (w 0x4143ee853d165e 0x1e62000c5d9116a 0x10ac29941058d62 0xfb450b85ac8a67) (w 0x12e40008bf28bb3 0x8ac1ad4001917e 0x1d660ae8c128e67 0x1f762f8844b0bd5)))) (q (q (q (w 0xe9251ccafd0bdd 0x53c1d24ad18d2e 0x30142468b8a95fb 0xcc418c4b4f8b7a) (w 0xeac5c2c3a716cb 0x2fce216853897bf 0x19925fdc713032d 0xe9a604c67b0616)) (q (w 0x303613d8c0b8296 0x13da608c0cb06a9 0x228260bc473001a 0x10ac29c48a1819e) (w 0x306e22d857e9833 0xd4a60ec4750afd 0xf145db4c1f8622 0x308e35887c69843))) (q (q (w 0x16562cc85950831 0x1b8637086f704cd 0x12e4612c9a10b5d 0x19343a3888a984f) (w 0x30a617d86568e8f 0x69a5eccbd90c09 0xcc1164c2b80e2 0xc6a616c5eb0bd2)) (q (w 0x30be1ad8359065e 0xd741f84c318456 0x14e403887de9867 0x3d42974c358356) (w 0x17c13e4c3789b6 0x18e631186290c72 0x25a628a849312d1 0x2d7a61cc1490af9))))) (q (q (q (q (w 0x32c18c4b5f88d6 0x1d2a61dc3a3074e 0x193403c807f0d5e 0x19362108c370956) (w 0x1bce35486f304c9 0x1d2e51187bd0ca5 0xd6a61ec5f30bd1 0xe408f4c3f861e)) (q (w 0x134e2698bc89883 0x28762d68a1d0ae1 0x6925e4c4d71745 0x1f9c5e44c438246) (w 0x311e27a866a988b 0x16ba624c38d0c31 0x3b40cb4c4b8f02 0x313e2498418989b))) (q (q (w 0x2a2628c3110749 0xcdc6104c5380ce 0x198c5d286649843 0x315614c827c974b) (w 0xb7e16f86df0e05 0x1c0e0ea80670305 0x2dae0cc812716d5 0x15fa62bc7810c8d)) (q (w 0x1f5c34e4c598b2a 0x31763af852898b7 0x16b206cc0d901a1 0x133429d49939326) (w 0x318620785a098bf 0x318e16b82db0d61 0x17f62fe820b0bc1 0x17ba632c0fd0335)))) (q (q (q (w 0x13cc29b4c678be6 0x25fe4bf878498d3 0x158620684130ac1 0xc5a635c0fd12f5) (w 0xc541d54c6d8662 0x31c638382fc98df 0x16c2639c7390f89 0x31de3218c758f02)) (q (w 0x15f263cc4410bbd 0x13d461c4c7b89da 0x31f628684fa9873 0x31fe2f484530f65) (w 0x1ac23d7c7af0b61 0x19041f84c8186da 0x260c39485b10d16 0x274c51186bb142a))) (q (q (w 0x2cb43c086489907 0x135c2954781898a 0x321e09f81a2990b 0x1922644c4d70a51) (w 0x27ec1d24c8b8bea 0x1c863908394991b 0x1e82385c70b0e79 0x315c59647a18eaa)) (q (w 0x116c5054c57898a 0x26262fa8988991f 0x324610285b30bc1 0x2a9c649c4b90c91) (w 0x325e12a8614992b 0x3266229824d0c11 0xdd630083750d15 0x326e26085ff0c91)))))) (q (q (q (q (q (w 0x22ca64ec12d0add 0x144c0704c9f8a8e 0x328e2de87b29943 0x9dc16082290b7d) (w 0x322e64588d28b7f 0x17cc2fa85ef11a5 0x16c43bf8aa70c92 0x2d0a652c8db148e)) (q (w 0x12e446b4ca78b0a 0x27845b988cc9953 0x5040aa8157107a 0xcc4120800e96e7) (w 0xeac16182bf15ce 0x26444f08275074e 0x32b665489a29957 0x16142bf805d1956))) (q (q (w 0x2d0a657cb7311a2 0x32bc5b988d11956 0x32ce1d388c49963 0x32c450783d11685) (w 0x20f2657ca37195e 0x32aa658c58b078e 0x28dc46883d1141e 0x1fdc4d08b2c9957)) (q (w 0x2dcc65588d7010e 0x7443fb49a1946e 0x1dec2c58b2d107a 0x26840d386bb1686) (w 0x32bc4668cab11ae 0x16c24d0ca3716e6 0xe9a4bfc37312fe 0x2dc06a4b7384ea)))) (q (q (q (w 0xa2c0838509064e 0x5c40b7856f0472 0x1b443b583ed1426 0xecc3c2877b0e62) (w 0x2dc65485ae816f 0x2784466858b1342 0x5540ab883d118a 0x233c43d81230282)) (q (w 0x142437440d5946e 0x5bc11c828b090a 0x2ad451b410782e2 0x21740d480870116) (w 0x7140dd87f7107a 0x28da145c1ad039a 0x2682242c059027e 0x14261458521148e))) (q (q (w 0x12160e784850349 0xb3c46b828b1949 0xc445587f70976 0x1484049808b005e) (w 0x25c00685088da3 0x1ba604d82a50da2 0x1a7c39881c507dd 0x235a652c3b307a2)) (q (w 0x20f44628ca505a2 0x32ca652c13f02a2 0xac41d683b304aa 0x1e143988a3d07de) (w 0x206c41e85470b62 0x12e40d281d303a2 0x329446b82d10516 0x1c43688087146e))))) (q (q (q (q (w 0x1ba61e886e90fee 0x2b02652c28b1345 0xdb41b8828f0086 0xfc41f780a10846) (w 0x1cc436084ab0952 0x315c4fb878514ee 0x131416e828b0b62 0x21ec46388db11ae)) (q (w 0x1c452380b5119e 0x1fdc3688a0f0a42 0x32ae37488ab011e 0x222c339836d0d11) (w 0x8fc35686a103de 0x10c14884890036 0x12ac2548c9b0c92 0x2a9c4c180a10146))) (q (q (w 0x1dfc3be86c114ee 0x2cb462b87850ef6 0x236c46b84c505ba 0x27840a88b87148e) (w 0x23c05a87f71956 0x231c37488ab141e 0x148403888cf10f6 0x4fc41e401b8da2)) (q (w 0x10e0d681c3034a 0x7ba148c37311b5 0x1ab41478371064a 0x9c1f783f10c8e) (w 0x12a43988aa7009e 0x1dfc15882b30956 0x16c44c78a770f0a 0x21ec46384b913ee)))) (q (q (q (w 0xa2c1e882d1119e 0x2d403888db11ae 0x1c1528096809f 0x155c46d4489801a) (w 0x1b460e9881b0d83 0x14dc06681a50912 0x6c465804f0a7a 0x122629e8c34809f)) (q (w 0x235c4fb89a114ee 0x232c1e8828b11b6 0x12ec16780590036 0x13c51b80870fee) (w 0x12ec1e88ca4809f 0x14e43fb853d0dd3 0x232c027808b0062 0x106c53e404f8036))) (q (q (w 0x20f4466853b0b16 0x1c409f8153019a 0x6c46580430976 0x24c507808f0fee) (w 0x26724d0c04f1156 0x14dc29d853d0836 0x329613b83aa94fb 0x118c09688d5118a)) (q (w 0x29dc3b584a90ade 0x32ae2c585af0ef6 0x235465289e113a5 0x285453b84a908c6) (w 0x33c27888cd0ef6 0x1fdc25d804314fa 0x283c4d08071011e 0x232c02788ab0126))))))))) (q (q (q (q (q (q (q (q (w 0x1b042d84caf8036 0x121440d8caf1967 0x13c44668cab107a 0x268453e84cd019e) (w 0x1fdc03884bb0086 0x22ac0498a0f011e 0x6e00d88cb009e 0x235c16e83b31425)) (q (w 0x14f42d887850e62 0x33441e88c50a6e 0x6a40d6813f02a2 0x17d455440438036) (w 0x10c42d888d30efe 0x13e29b853b0a7a 0x1dfc1148aa71915 0x14c408885b1006a))) (q (q (w 0x472242c1ad0a7a 0xb9c0fc82491942 0xb416182c10526 0x13c24285390066) (w 0x6c0d481ad11ae 0x29dc3ef8538809f 0x1ba44fb853d090b 0x13c455899100ea)) (q (w 0x235c0ed82dd01aa 0x6c0d481ad11b6 0x235a021c0430136 0x155c4bf404f85ba) (w 0x206c4f0804f11b6 0x6b40218143039e 0x1aea021c01b0352 0x64284404f93c2)))) (q (q (q (w 0x119423f84cf02a2 0x23342c5857116ba 0x13c0a18159107a 0x1dac55386490bfe) (w 0x16c462b877b0efe 0x21ec52388db11ae 0x6b44658123119e 0x10e021801b0352)) (q (w 0xfb2027c5bd0c51 0x206c0d687310522 0x23141d989e103a6 0x6c0d481d1107a) (w 0x32a465945098fee 0x6b40e9881b0dd3 0x1e143fb801b0352 0x15c23efc1590a12))) (q (q (w 0x1dac46a897f88c6 0x32cc15f877b04ee 0x235c16884b91156 0x48c002800702ce) (w 0xb140e9881b035a 0x23340e8883d0b16 0x1fdc00d81a90fbe 0x1e1436085ac9157)) (q (w 0x22ac06a81510a12 0x6b43ef88cd0b16 0x74441e81d31036 0x3563fb801b0352) (w 0x1fdc00d86d10351 0x11ec23f86468a13 0x326c1ba81ef0e72 0xeec344850311ae))))) (q (q (q (q (w 0x231c1b983f30772 0x15c446d88cf10f6 0x1dac553898316ba 0x1dec3bf877d0e62) (w 0x162c28485ad0f0a 0x20f40e9881b0246 0x6b43fb80d503a2 0x1ba21bac01b0352)) (q (w 0xecc509872f142a 0xdd44668159118a 0x74441e81d31036 0x6a40d687f701aa) (w 0x131402140d58036 0x10e06a88d705ba 0x6aa1bac1ad0351 0xeaa00dc01b0086))) (q (q (w 0x155c5a1404384f6 0x155c1b985d887e7 0x4bc09986ae8a13 0xb1c16586a88bb3) (w 0xebc1b583ec8d83 0xb1c16581ee8da3 0x1f7e0ac85828dd3 0x22ae1d383310755)) (q (w 0x2344009800f146d 0x2aa60a783a69343 0x268262bc58b16b9 0x143433149a18012) (w 0xf1c1d34c8b8a2e 0x328604682c09937 0x322a655c277074d 0x143427b4c8b8b7a)))) (q (q (q (w 0x2a5e3258a96995f 0x1a8e16086a30585 0x32ce2bf80cd0af5 0x11d265ac21f0bd5) (w 0xeac589858304ee 0x32e62318618996f 0x32ee0aa8151146d 0x32f6312848f08e5)) (q (w 0x29e42544cbf8c52 0xca663983289983 0xe924d0c8d11341 0x51c0c34c73862a) (w 0xf4c4e94cc3878e 0xb442fa8984998b 0x1a2c4d285e2930b 0x6324d2c3730bea))) (q (q (w 0x14e2663c189018a 0x332e0d48cc98062 0xe8a666c21f0579 0x662667c3a70196) (w 0x8141614cd18256 0x3356522857c99a7 0x179266bc5150af9 0x1c041594ad595aa)) (q (w 0x2c4c66b84188e03 0x33662728cd499af 0x313a66dcc7d0a71 0x313e2c1857f0a1e) (w 0xc5a66ec1f70501 0x337e3358663066a 0x14dc670c4490869 0x33962788ce38a76)))))) (q (q (q (q (q (w 0x19aa673c4ef0cd5 0xcd62778663066a 0x19aa674c2851581 0x33ae2778335062e) (w 0xd62676c27517bd 0x79c1614cef844e 0x91c1164cf183d2 0x188a116c5e90be2)) (q (w 0x17ba62ac62918aa 0x10ac20c4cf388a6 0x33de266865899eb 0x7e4121831b06a9) (w 0x2b0267ccc2f045e 0x195a67dc2110412 0x28f41574cfd958e 0x340617b834699ff))) (q (q (w 0x179430c879d0f1d 0x14dc0188ce09a07 0xbc6174ce18a76 0x14f43d84cf999f2) (w 0xbc01885f09a0b 0x14dc2158cd69a0f 0x14e266bca6d0a76 0x2b1c32c4d098a7a)) (q (w 0x343619086c29a17 0x514687c59b0afd 0x13e4287857e9a23 0x143c27c4a7b94f6) (w 0x2c661028b189a27 0x195268ac5b5125d 0x123c3144d178b6a 0x20c3f7448f8c4a)))) (q (q (q (w 0x10842554d1980ea 0x31de25c8c769a37 0x16c268ec0831541 0x2142660c4b91982) (w 0x347e47688710252 0x1a7a690c4b90951 0xab435d4af595ea 0x29dc4b684ab0bc6)) (q (w 0x2e7c2b842ad8842 0x1ab437c4b9f8b16 0x244404d2384ca 0xeaa692c8e7001e) (w 0x24c0d44d2782b2 0xf561ea885c9a53 0x240f481e70579 0x2d72695c203001e))) (q (q (w 0x16404a4d2d8a8a 0xaf402c8bd29a5f 0x135c5ae4bd3857e 0x34ce0aa83a69a63) (w 0x34aa69acccf17a5 0x34d41d34d2b8026 0x21ac695826b1a6b 0xf4c5264d3790c6)) (q (w 0x151429b8864949b 0xf146954d398a7a 0xdec1bc8a8b1a6e 0x21ac52683cd10be) (w 0x4c14d8a4a9a77 0x10844364d3d800e 0x29dc2e184ab1a0e 0x2cb422d877b0c4e))))) (q (q (q (q (w 0x219469c81cd1982 0xc403888630a76 0x143c27d4d39897a 0x1f5c34e85778aee) (w 0x21c418882c31a72 0xb841d182250fde 0x21d4149829f1496 0x218c4358d3b1a7a)) (q (w 0xde41bd83cd10be 0x1cfa525ca8b149a 0x34e64358009001e 0xa4c14d8a4b074d) (w 0x2a2c69d8d3d1a72 0x217c526837b06f2 0x292e4358863079a 0x34e643580131a71))) (q (q (w 0x292a69dc22506b5 0x24c5734a4b87a6 0x34fe0a881aa9a7b 0x350623184bb173d) (w 0x14dc6a1c1130351 0xeac14a83a49a8b 0x35263ee84329a8f 0x352e1ad80cb0349)) (q (w 0x353622b844d0bdd 0x17aa6a7c5bd0be1 0xcdc1d14d518b7a 0x355606686669aa7) (w 0x355e12482430579 0x312a6acc1d317b9 0x260c57d4d5b8b16 0x34b626b8d2c9abb)))) (q (q (q (w 0x30ea6afc9ab0ee1 0x143c27b4d61878a 0x160c58984749ac7 0x17cc54188e89acb) (w 0x12ac345841b0842 0x1dec3be8a771306 0x12ec47085450b62 0x44c03887f90a6e)) (q (w 0x6940d581ad03a6 0xf344788a4b06ba 0x9b43514d6793da 0x33c6b34d698586) (w 0x6aa6b5c35b061e 0x9c44504d6d812e 0x351c5db4d6f8756 0xdec1bc83d113da))) (q (q (w 0x34fa6a3cd6b069e 0x317269fc3ab0572 0x23843bd85450842 0x133427a84f313e6) (w 0x317631b862493e7 0x16d44758d7184da 0x19243d6896d0bc2 0x23bc47685f505ba)) (q (w 0x23c425d89f30b82 0x292a4f9c3cd11d2 0x27cc6b34d738356 0x35cc04787f9034a) (w 0x89c69f88e70026 0x35ac102834f1a8e 0xdec1bc83cd1496 0x34fe04981aa93e7))))))) (q (q (q (q (q (q (w 0x351e1358ae7074d 0x10842f98a830e85 0x260c255868b0836 0x16c43bd877d14ee) (w 0x6b450684bb0a8a 0x1e1c00b81a51522 0x1c40498091011e 0x27cc525835d0356)) (q (w 0x1df44c18a389acf 0x230c6018aab0b62 0x2aac210899c9473 0x28e445d85391166) (w 0x28e6038802f0062 0x16142c5857f1169 0x9bc61083a69ad7 0xde45db89ed0db6))) (q (q (w 0x12ec51c837b07a2 0x6b40e981130fea 0x27cc525835d034a 0x292c0d58d6707a2) (w 0xf3c00d8a4a93e7 0x354a4f9c9f31acf 0x13345ae4d53865e 0x92412182ba9ae7)) (q (w 0x35de11282c29aeb 0x35044714d799ace 0x35ee47587f9107e 0x35f6091815502ae) (w 0x48c0a881531af5 0x22046a08a649af7 0x35ec00b87ab0f06 0x19226bdc1231afa)))) (q (q (q (w 0x7342c58c4b9896 0x20fc47185f5098a 0x23c447688e90ff2 0xf340a8813f02a6) (w 0x20fc6ad88e29afb 0x7340a081570c92 0x1fe444085f5098a 0xf3447888ed11d2)) (q (w 0x89c1d18d5b9afa 0x2b9c16282e1069e 0x27cc6bc82bf0586 0x35ea6bcca4b1ace) (w 0x73420081430c52 0x7b400b81f31102 0x133c4704d7b879a 0x23a46708425083e))) (q (q (w 0x1dac11384ab0ade 0x11943bd835b14ee 0x162c5cf85af08ba 0x20fc47181cd0976) (w 0x334472887f0ff2 0x54409f80cb02a6 0x1c409183cd1af6 0x35e404780910126)) (q (w 0x2e7e5258d6713e6 0x22cc29e8d7317cd 0x162c25d8d2d1472 0x1fd459381c11182) (w 0x48c1ae808b005e 0x2c0c45a8d671186 0x20ec0a881550db6 0x27cc52589ed0286))))) (q (q (q (q (w 0x16ba51ccb9f07a2 0x1dac3bd8d5916f2 0x35743334b798ade 0x16b4460877d0622) (w 0x35144598aab09ae 0x162c461835d099a 0x359c0e28b03116a 0x292c4f681431076)) (q (w 0x2de46aec3d113e6 0x20ec51c858b038a 0x5540a881430db6 0x2e7c58189ed116a) (w 0x292c4f9812307a2 0x5546bb8a909473 0xde46a280cd1a4a 0x239c0094b0386f6))) (q (q (w 0x24c5484b7982a2 0x34940aa8b03173f 0x2c0e1bc837b16f2 0x25042c581c51a59) (w 0x2c9c4a2884b124e 0xf445db82250012 0x2c0c38d8a631ae7 0x34940aa81590286)) (q (w 0x28e41018bb716f2 0x27cc09183d1079a 0x292c6b3837b06f2 0x5640a18d729473) (w 0x2de438d81e91a4a 0x17c09183cd0406 0x7145558b5c9607 0x22d40918d5d0b16)))) (q (q (q (w 0xf440a1883b02b2 0xdec51c8b0304d6 0x292c4f98d6706f2 0x1fd40e08d4096f3) (w 0x20ec45e8b790116 0x50c138826b116a 0x2c0c09183d102b2 0x359c1bc837b1472)) (q (w 0xb025bcca4b13e6 0x27b41128d258126 0xdec581829316f2 0x292c4f98d6706f2) (w 0x2bec3344b799472 0x1f3c3be88ef1306 0x71411385ad1a5a 0xd746b485450b16))) (q (q (w 0x9b447088f10246 0xde41bd8b0313da 0x20fc06680cb1ace 0x22040a988e3027e) (w 0x292c51c805f16f2 0xd6a334c3cd13e6 0x220406586690572 0x359c02f83cd13da)) (q (w 0x19a65bc8a3913e6 0x19a40a8826b0db5 0xf445258b0316f2 0x17c6b3837b06f2) (w 0x14e2334c9f31472 0xd6c019802f1a86 0x17c0a8839f03d2 0x13bc0b34afb94da)))))) (q (q (q (q (q (w 0x24c18d81cf1a8a 0xde40038d3b1a52 0xd6c15c8d449607 0x2c0c54880cb019a) (w 0x17c3348afb13da 0x292c4f98d671472 0xd6c11384348cd3 0x14ec29b84490196)) (q (w 0x16c24f9ca91019a 0x27cc4f64a398972 0x3384113809693e7 0x2bee2ab88f09497) (w 0x19a440e81ad18ae 0x6a40a08123107e 0x89c67184cd00b2 0x55c1e688e313da))) (q (q (w 0x155c62b4b0393e6 0x21542ab881096f3 0x24c42ab88249a5b 0x20ec5bc88189a83) (w 0x27b25bcc8c3116a 0x16402f8b030586 0x12f44ca49f393e6 0x350e33481da9607)) (q (w 0x27cc0d5808f034a 0x357625d899c9a8b 0x14dc29d853d0836 0x1c4113835b019e) (w 0x23c3fc81a5035a 0x4f45ae4d678356 0x2d2400185870d92 0x107c53b84a908ca)))) (q (q (q (w 0x16c46ae877b084a 0x5ac4718afb0976 0x23a46a284cd09e2 0x20743fc8d6719c2) (w 0x19a446e88e510fe 0x6940d68071031e 0x24454880b5011e 0x27b41e689f30356)) (q (w 0x894197835a827b 0x1b2633489ed070a 0x9241218d2513d9 0x2c0e0e48b0293e7) (w 0x4f609e89f30d91 0x129a364c78b0b71 0x13cc67149f388c6 0x4f609e89e096bb))) (q (q (w 0x24c0478091002d 0x2c2c0198cda9a4b 0x6ac1e780d49a8b 0xe7c16140d59a4a) (w 0x2a441128d6786b6 0x34940d5815501aa 0xae41d540d5827a 0x14da6b4c30f06b6)) (q (w 0xf3c3fb4b05960a 0x5440d5808f1ad2 0x359206ac13d01aa 0x34fc0f48d6989e2) (w 0x9dc13a815915ee 0x35404d8d429ae7 0x5445488a6e9a87 0x35e61e7801a94df))))) (q (q (q (q (w 0xae453681e9187e 0x350c0a18d3f0356 0x283a6a1c13d04ea 0x283e1528093079e) (w 0x6a26bdca510352 0x350c5288d7b173e 0xdf25cfc13d04ea 0x2e7c5078d751aa6)) (q (w 0x35da1bec669027a 0x29ac1be8a910126 0x30fa1bec13d173e 0x26c1c080071496) (w 0x5440d58a6b01aa 0x356334837d027a 0x54406a80cf0755 0x35609e8b9f06fa))) (q (q (w 0xe121bec3d1176d 0x19a409e82431aa6 0x283e1e381da8703 0x2e7e043808b1521) (w 0x6ac5cf8a0f0349 0x19a461f835b0736 0x283e06a8991027a 0x12d435e80850955)) (q (w 0x15c423284d30d4e 0x16b43bd8a770ed6 0x20ec62b858b09ba 0x22bc43b88b51182) (w 0x14f420d83d1116e 0x21600c85370a76 0x19642da86291179 0x162c2b7876f0f7a)))) (q (q (q (w 0x22ec45a88c11076 0x2d6c60185c107a2 0x103c20b84130a1a 0x26c04284cd09f6) (w 0x5640a18a9103b6 0x6ac0d6812302aa 0x30fc593818f0352 0xe041ad82e9027a)) (q (w 0x21606a89910cd2 0x1440d2818b03b5 0x14e40188a9102aa 0x2e7c28685130a1e) (w 0x11960ac83a680a3 0x2a42028c05109f5 0x14429d80311a66 0x30fc507808508ca))) (q (q (w 0x19a409e8381164e 0x2a42028c0d51322 0xd6a042c05b0062 0x5541cf8a911616) (w 0xe0629d80850356 0x2c140d581d11495 0x544528830f187e 0xe061c08007001a)) (q (w 0xc3c6b78abb06f9 0x54461f82431322 0x3544c880510702 0xe1235ec669027a) (w 0x166c0c548778cd2 0x76c2b1840d00da 0xcbc06f887703ee 0x2c9c1ad8a0f09f6)))))))) (q (q (q (q (q (q (q (w 0x2a4429c802f0a1a 0x6ac02d8b9f010a 0x26440288381034a 0x1af4334813d01aa) (w 0x19a41e88b7880db 0xd6c01781a9035a 0x5640a1839f1522 0x1af4036812302aa)) (q (w 0x26440288381099a 0x14606a813d0cd2 0xe8a036c5b511a5 0x35e452640858782) (w 0x37e2108d5c81ab 0x268209ec277197d 0xf3c41e4381879e 0x21de13b86288d7b))) (q (q (w 0x56c2c180cf0749 0x22de22d846310ce 0x34e4507c21d1941 0x218c135827503d2) (w 0x23404481e6960b 0x218c58282bf057a 0x234044873e960b 0x87404682ba96b7)) (q (w 0x7f469b4b7985c6 0x32fe150829f03ee 0x34ce18883c50745 0x34de31280630c45) (w 0x132a6a1c5e110d9 0xa02264c4c9081a 0x7dc6ab82c100b6 0x1912265c2490486)))) (q (q (q (w 0x35be1688d5d8bea 0x129a6bcc03b0231 0x2aa251fc529147e 0x1b9c3544aa9878e) (w 0x274c3aa84a89af7 0x1840af4d7d88c6 0x36061e78b969aff 0x18226c1c46310cd)) (q (w 0x361e1288d8588a6 0x262a6c4c25f0c29 0x25826c5c4530892 0xf546c6c7e50ea6) (w 0x116c237873f0626 0x19ac5c68635180a 0x2e3643185bd091e 0x7dc13686091859))) (q (q (w 0x15945c684729b1f 0x335c4334b8d8836 0x1f742198871171a 0x21ac69c827d043e) (w 0x363a5c6c0630b7a 0x7dc1368c2d0896 0xc3418980cb171a 0x112e2de8007019e)) (q (w 0xc5a5c6c25106b1 0x104c5d2867b1762 0x10c45d7803308e6 0x18c225873f085e) (w 0x2e025d8c5bd10c6 0x11ac275c41909d6 0x112c39f842f1762 0x18c2de886b10c6))))) (q (q (q (q (w 0x11ac59a84188897 0x2cd62de886b10c6 0x734262854516d1 0x122c24880ad0fde) (w 0x9344388b3508e6 0xb469c8865175e 0x9c4218842f1a0e 0x112c18589fb073e)) (q (w 0x21d420d85bd10c6 0x13da225c06308b6 0x1cfa59ac433000e 0x2cd25c0c43109e6) (w 0x1cfa59ac41908d6 0x10342178b8b09ea 0x19ac2888b81166a 0x218c30f80630896))) (q (q (w 0x1cfa225c5bd10d6 0x2cd660b84f508e2 0x198a5c0ca190565 0x10ac2178b350d1a) (w 0x112c2478625081e 0x123c275868d8b7a 0x16f4431886b0896 0x145e5843289d7)) (q (w 0x1a3420c84eb08e6 0x21ac431844b091e 0x16f45e5444b8b7a 0x1a365c685ea89d7) (w 0x21ac43184eb1739 0xca2275c44b180a 0x1f2c32184b70966 0x14a43b1875f154e)))) (q (q (q (w 0x144c08e88130a96 0x18243318251099a 0x13f4645867910e2 0x10cc2f9802d173a) (w 0x218c2758865175e 0x192c434886110d6 0x18ac43a841b0b7a 0x2b2259c44b180a)) (q (w 0xad41578d19058a 0x15442d83d70dfa 0x95456c827904f6 0x1134223844b0c52) (w 0x16f425987dd040a 0x32c34c858089d7 0x160627a86630cd6 0x474409854b145d))) (q (q (w 0xc5433584cd0192 0x88c10f885d18aa 0xa6433d8d390486 0x19b42de8629180a) (w 0x13ac39f8581174a 0x10bc22687dd10ca 0x12cc20784490856 0x16f443a844b180a)) (q (w 0x112e1838bf4885f 0x9e4139822d1a72 0x16f42f88247000a 0x9f2139c42f1316) (w 0x33c185873f0452 0x12ce33d86630cca 0x17c412382991a72 0x9cc217898b0b7a)))))) (q (q (q (q (q (w 0x17c40fe84b28533 0x12ce139842f0b7a 0x8b2275c7f30e7d 0x17c427580070626) (w 0x218c5ff8608845b 0x8b433584f50532 0x34e4138827304da 0x16f42f882470966)) (q (w 0x2b82116c42f1316 0xabc4c782998f5a 0x341c05687ef05a6 0x8b422884570e7e) (w 0x216c1eb88710c12 0xa4c14b826d04e2 0x95413984b31a72 0x17c412382050be6))) (q (q (w 0x8b6217898b0b7a 0x1544139c7c70ce9 0x1a2c34382c90d62 0x2a9c3e58645059a) (w 0xda41a387150e1e 0x21a442b811d1026 0xa5e42e85f1040a 0xb1425e80ad0fdd)) (q (w 0x1aec3d686450c86 0x8a439f8ad900ae 0xccc1ea829710b6 0xba4183830b065e) (w 0x115c18e867b0cca 0x182463f8d3908a2 0x21ac31b887510e2 0x17c412385f30c96)))) (q (q (q (w 0x18ac314842f1316 0xa5e2de822d0c4a 0xc34164c6371a71 0x10bc4c585f1048e) (w 0xa5c2de822d0c4a 0x199433d82c8852f 0x91c1168625052e 0x16f4217898b0be2)) (q (w 0xa5e0308168845b 0xb260e583631765 0x16d4166c9ab0fc9 0x23c42a5881c86d3) (w 0x24c112803487ab 0x15142a3883287af 0x11462ab8822885f 0x178a259c5571025))) (q (q (w 0x15464b684eb8842 0x16060a9815703cd 0x10be21784511245 0x14da228ca911419) (w 0x33c5484699819a 0x34fc29b83550122 0x16c15e47158356 0x95403882ba8ec7)) (q (w 0x216e21a85388fe7 0x21ca3b1c7630581 0x91c16049ab845a 0x5442284a2f849a) (w 0x313259ac1ab02aa 0x24454e41af835e 0x16d46af85729717 0x4f44834b8d88c6))))) (q (q (q (q (w 0x1d0c26b8421171a 0x32ec59e8227121e 0x7b450683cf0806 0x29940a88a6f03ce) (w 0x814091815902aa 0x232a5c6c1ab14df 0x10745ec4b9d879e 0x1fba5d7c5c907ee)) (q (w 0x66a5d8c1bb039a 0x20c0cc4bd98106 0x1cf403b86ae97ff 0x170e20285c2982f) (w 0x21622bbc0cd0aed 0x157428f48598026 0x1b461e686d08a3f 0x2d2a626c00b1665))) (q (q (w 0xfec3f14b4b9452 0x30c60038c308fc7 0x348a627caf7189d 0x10845d74c5583c2) (w 0x1bee1e886fa975f 0x226265dc1df19f5 0xf3c16448998b92 0x26161e889848593)) (q (w 0x2da525c02f1495 0x18c23940b7879a 0x216267dc6230c4a 0x167428f48598406) (w 0xf661ec89e28a3f 0x33b24f1c3dd18c9 0x72c2844c65801a 0x16fe00585be8a13)))) (q (q (q (w 0x25d205bc12d016d 0x8946174ced8766 0x315e26b8c569a47 0x17826afc5850af9) (w 0x145de4d918b6a 0x18b43614bbd8356 0x365601382149b27 0xb026cbc4bb0fd9)) (q (w 0x33ea6ccc071040a 0xc4c1ad4d9b8ba6 0x1a2c2a887ca9b3b 0x17c5e945518bea) (w 0x17ac3ee86089b3f 0x37e06f880e9b43 0x69a6d1cc110349 0x369e0488da58282))) (q (q (w 0x9f26d4c58b1001 0x36ae312862300c6 0x17ba082c1050c09 0x8940f34dad8836) (w 0x162c50e4daf86b2 0x36c606d818c943b 0x106c2108a8310d9 0x252c2fa89589b67)) (q (w 0x251c2fa89529b6b 0x36e60098cf09b6f 0x2400780130f0d 0x35242f84dbb928a) (w 0x36f65368a0c9a93 0x13344424dbf8016 0x370e02883549b83 0xd424c9c9930d15))))))) (q (q (q (q (q (q (w 0x135c3294dc58436 0x3c00981ec9b8f 0x21626e4c5cf0012 0x4c0f34dcb8606) (w 0x1c9637187249b9b 0x333c1d3806102c1 0x37462fa86869b9f 0x198a6e9c2771a69)) (q (w 0x4943574dd589de 0x28545b34125824e 0x1cf407586ae824f 0x37660a7857e9baf) (w 0x86c58282e11a71 0x376e1aa83590606 0x272655289c90e7d 0xd526eec08d0585))) (q (q (w 0x17026efc2211b96 0x32fc3128d3319de 0x32fe1e6885f04ee 0x2932699cc630e79) (w 0x37861e6885f164e 0x217c6838c3f0e7d 0x372c1ad4de3879a 0x217c526826b10d6)) (q (w 0x21c26f2ca8b079a 0x1f2c6f3c68b0bea 0x37ae43a875f1bd3 0xf3442f8c3f1499) (w 0x219c2668d649bdb 0x29346d98bc90a52 0x217c545827504ee 0x1ee46f44def879a)))) (q (q (q (w 0xba40188c5f0cb2 0x1cfc1128d3b0582 0x2a2c1e6885f04ea 0x37a6526887506ba) (w 0x22de1e688b710bd 0x379e43a835d1bcd 0x194c17e866f0e15 0x186217ec3cd0cb2)) (q (w 0x379c3e5879b116e 0x37b410d8d39066e 0x21bc13582551bd2 0x2a2c1e6885f04ee) (w 0x281c436470b949a 0x192c2e18a4d0e16 0x2a2c1e6885f04ee 0x89c4b68d428e17))) (q (q (w 0x1a2c6f287cb040a 0x2a2c52685f304a2 0x199245bc87506ba 0x89c69c87cf0676) (w 0x29341888de10436 0x217c545826b04ee 0x22dc3854d43879a 0x2934113886d152a)) (q (w 0x2a2c1e6885f04ee 0x2b1c17e470b8c96 0x340c433878f08c2 0x106c26684f10bca) (w 0x14f42ac85390a6e 0xc7454a88750e16 0x1cfc69c886d016a 0x814112821b044e))))) (q (q (q (q (w 0x9541e7886910c2 0x9dc437827504d6 0x204c54583cd10be 0xbf6526864b0cd2) (w 0x1cfc6f480311a11 0x378c4368a951bda 0x9d417e85c30582 0xf3442f8277149a)) (q (w 0x37ba17ec64b1516 0x9446f5835b073e 0x21b443a8de50a96 0x9d452682c11bc6) (w 0x170c334881306ba 0xf3442f82770c96 0x118617e88651516 0x1f2c4b68db30bc9))) (q (q (w 0x21d42a588b71bce 0x814113886d152a 0x217c13b8a4d08c2 0x19a44098a8b079a) (w 0xbf617e88650c96 0x14ec53684491619 0xbf443944618a6e 0xd6c15b82fd9a86)) (q (w 0xf3442f8a8b0746 0x1c2e1e28d388ab3 0xc0c1c2478f866e 0x15641e6885f0cd2) (w 0x15661e6885f0f1e 0x92412182fd0579 0x17ba17ec5591516 0xbf452645598862)))) (q (q (q (w 0x17b620d85ec85fb 0x1e3e00580110e7d 0xd62430ca151471 0xf0438548b7805e) (w 0xc3c17e83548e17 0x2c361e6885f149a 0x1c2a681c62b0c89 0x217c1a98a8b0436)) (q (w 0x1c2e52682fd079a 0xd62684cad91385 0x372c526821b05fa 0x1c2c526886b078a) (w 0x1cfa385c3cd10be 0x1c2c5454d43916e 0x1cfc45b82c28e17 0x18a46e580610436))) (q (q (w 0x293417e886b197e 0xf3442f83a7161a 0x33ba65fca8b0e16 0x350a6d9ca4d05fa) (w 0x350e52682fd00b2 0x376c4b682990fdd 0x350c16182050bc2 0x32fc54a8bd3058a)) (q (w 0x36cc43685c10bea 0x1e3c43a82fd1516 0x27341d183a7161a 0xf3442f8a4d0e16) (w 0xbf44e4429990e2 0x217c5458275149a 0x160a14cc299079a 0x89c1a942fd88b6)))))) (q (q (q (q (q (w 0x1e3e2668d5e8e17 0xd541ac82231b95 0x2c360ad8bd29393 0x21ba65fc4210bc9) (w 0x350e439822d845a 0x37226afc2f70691 0x27226d9cd531aae 0x376e11185eb04a2)) (q (w 0x12b26f0c3c10749 0x2c1a6f1c9d30eaa 0x199a583c05f00c6 0x9ac66748a19142) (w 0x4c00481e89bcb 0x37a64f680009bcf 0x24a26f5c129108d 0x4dc6f54ded8b6a))) (q (q (w 0x3f407688229bd7 0xfce1f9881c9bdf 0x37c63c1858b111d 0x70e0e181bf0fd5) (w 0x20d2680c3cd1a01 0x20fa6f9c12d026e 0x3bc4654df58256 0x5a6f7cdef1036)) (q (w 0x243a14df7801e 0x37e649a800f0026 0x37ee1588a190951 0x253267fccff0d3d) (w 0x15f26fec8db041e 0x37fe2778b1308c2 0x3806223844f12b5 0x1084701c0830959)))) (q (q (q (w 0x381e07e834a9c0b 0x191238fc3cd0e3d 0x2b7c6b7495d92ba 0x19b45924e0985a2) (w 0x2c2434389fd0bc2 0x340a592c9830d66 0x9dc69a8625058a 0x2b7e56f8ae09a07)) (q (w 0x273262ec27118b9 0x106c01a4e0b84e2 0x383e16883ee9c1b 0x38461b181b507d9) (w 0xa6217ac2f50699 0xf7c14c4e1387a6 0x108423189469c2b 0x251a70bc4ab0952))) (q (q (w 0xacc4f588d5041e 0x386e12482e49c33 0x2bc055824b05c9 0x387e1b28bb29c3b) (w 0x14da710c3110ccd 0x7f458d4e23819e 0x1c8639085709637 0x27f2712c5850311)) (q (w 0xdcc5f54e278e32 0x325664a87e49c53 0x3252715c1411419 0x38be4918e2d8bea) (w 0x23c0d44e31923e 0x73443287ff1c67 0x69271ac1ad0376 0x38d45e64e378286))))) (q (q (q (q (w 0x1bd42d74bcd8d3e 0x15342a9873d097e 0x130425f873c9c73 0x38e44cc89a30cde) (w 0x288c5538a151306 0x1e2c2dd87e513a6 0x2f341b683e918c6 0x248c444891711e6)) (q (w 0x247c71882d11166 0x38e419586b09333 0x28544c1868b0d0e 0x1f944e98a23154e) (w 0x23cc4cc83e707c6 0x248c2fa8889122e 0x247c71882db05ae 0x189434a8d349333))) (q (q (w 0x154c39c4bcd84ee 0x9246d74e318a9a 0x333c1d38dcb02aa 0x189414f86950746) (w 0x384c4598277179a 0xf344708b9d07a2 0x23d448c891d1332 0x318c3e349998b66)) (q (w 0x153419586751c73 0x38ee1f6868b0d0e 0x190c4d1862d1c61 0x12e4718c7e5154e) (w 0x38ec1b681ef1c7b 0xb5c16d88b31c6a 0x1cc44c18e2f05a2 0x245c479869f1446)))) (w 0x17d44cc85b51112 0xe2f9246 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677450286),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,12215115830),(31,109412682498185),(33,1058448728715903115),(39,1094503917571096746),(40,118209916428351),(54,8486321992267675230262),(66,102816485359786),(91,7159938205905548295119050396401693),(97,916177787583101432530488442964),(106,1491007),(108,7859258829188887683219),(111,43525757188623486551326734),(130,2434149150677748454006948261855266),(131,212523165492200682788326650029407069528578917757329434),(146,123615100178952994481725446),(147,235852828213280),(158,8670987648018593210506),(177,981886983952629915),(178,878304192523108507),(208,716157013416091787),(215,86440483746426149857869849),(225,83572547657757),(238,80273610948643),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(247,14905419600110310195234),(248,873791246241448070),(249,873793445264703622),(250,873797843311214726),(257,107214464712872),(266,10846928735012546469894),(267,10847144907794660253702),(268,10847144912192706764806),(278,1094501713648107550),(279,1035923583082487942),(280,1035927981128999046),(306,10994520702001000833034),(307,10994736874783114616842),(308,10994736881380184383498),(313,1837532977048485940),(318,837765199746654346),(319,8633918497494601515146),(320,1053944578930204810),(325,12214255649),(328,100059383775257),(331,8043694749126906568850),(332,10603716638),(342,15237479035876024123439),(356,3691380761),(358,463924642387050534),(367,2271877479334687806636249575604240),(378,93694038682141518159069203),(382,120410617364555),(383,11289920813158069854226),(384,11289920815357093109778),(395,837769598330101906),(396,1089971177462849682),(397,1089973376486105234),(404,62476170255734852596722090179832643650),(406,126034796609696959604080660),(410,1094498968963571893),(436,4243233078742872473638),(442,10671472673),(443,36269877760486248263516184),(446,810743601982406719),(448,819754099772031039),(449,11806195461140489961489),(490,837753099548024890),(491,7305734908138730094727),(492,10551947470165694996494),(496,8412683686993852907673),(505,56220658967264800935460896),(515,14499591248083033849922),(532,12027736550504451858438),(535,14362542169),(537,117661167575174),(538,126457260597382),(549,133605830877365),(552,824239005419749462),(560,1026942225505468620),(562,986391685037899935),(564,12175328519691929477130),(569,119860459298954),(570,128656552321162),(571,128657491845258),(578,1860105407788875790),(580,12323393402579375038544),(583,129207784546474),(589,8154384215269987958920),(601,711652312129151006),(612,1712272),(613,1053944579802652841),(615,2028466291749516060052333485178886),(617,284756435538809090376894529542),(623,12470404365078758055954),(624,34458149440711615975153682),(625,12470512453668838203410),(629,1612345848116207654),(635,981902380739747986),(636,1089988771796639890),(637,1089990970819895442),(644,544986136607948825),(648,133605831123122),(655,1094492921246490777),(665,1040450275608510665),(680,36574175471422336863240230),(684,1044962121572728967),(688,14564376781),(699,133055739748507),(704,8080547694432385982598),(714,8412710713539151020189),(731,194620672491619),(732,194621209362531),(733,194621209395299),(735,68613440138143526198296711),(736,16242229475),(737,16242262243),(748,123615100291544634567647238),(758,1040455769877454919),(766,13208413748962376736809),(769,13282160193960348811304),(770,13282196222757367775272),(771,13282196226605859799080),(772,15638003880),(792,197369921093702),(793,1639371844329504812),(796,71032730754029767500349595),(806,3813882065300745560858799776979027927192846367),(808,247616118703174372530829410332),(820,12416393279),(826,1675403390463148084),(827,1675405039931916340),(830,134706416484532),(838,1040455771018829990),(844,118761685475475),(847,3539006),(848,14351864145614343323654),(849,8633913992245169733770),(850,14499438098204019736582),(851,14647012050793696149510),(852,14315123789751604543522),(853,2312442300355490579888528234397714),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,3449143),(858,34155991687202664580775968),(859,3514655),(860,3547451),(861,3383358),(862,100066027626524),(863,3514641),(864,14315123789751940145186),(865,2028448957264014187371642338213922),(867,3449113),(868,224308023312483),(870,3416349),(871,3514653),(872,1441184319908610073),(873,3383583),(877,783706608773414958),(878,2351166),(879,14499591230488700059682),(880,2150183021712667094620374800023562),(881,14794739135668052885538),(882,3187043),(883,3187015),(884,14905419600110645796898),(885,3186983),(888,3350823),(889,2028384577127457100133599765872650),(890,500915750973232424705161973518060919259202),(893,2213825487468602064910),(894,2482238),(896,279805883901564223847603159054),(897,56825896802486888877424785),(898,3186995),(901,1040432681274720431),(902,14647165200672710262850),(903,3383607),(904,3039543),(905,157786093256736),(906,65289927187904619036795034),(908,3547447),(909,963869287847886934),(910,3383611),(911,32989308665882),(912,227808473021303582470382632986),(913,13208332681418425950255),(914,11695686131284848214050),(915,80273610948675),(920,3547457),(921,127005875388551),(922,2028448957264014187361744988487686),(923,3318099),(924,14942313105852063088706),(925,80273610948709),(926,15052993570294320398402),(927,711649014735487006),(929,1035908187906162790),(931,55497419007053436558229601451265015874),(933,522480785270915134),(934,10551816850933027127313),(936,414381199000584218),(937,3481935),(938,3514703),(940,1058466873409495179),(941,1089951383434608754),(943,3383639),(944,3449175),(945,96768768655499),(946,3514711),(949,3383643),(950,3416411),(953,3514715),(954,62871706699349633019265160),(956,80273610948720),(960,4169432583401338306577),(961,702641815480746012),(963,80273610948728),(966,269902968788159846498022473777),(967,120406858768467),(968,12322906983029065572432),(969,2940990),(970,2271889873848535090615370251567138),(973,3383659),(974,3416427),(975,3481963),(976,2974031),(980,13466573562360965169186),(981,1053922586415644778),(983,4464634540574997348384),(984,14497275975),(985,1040456873416392902),(986,1099011914909311159),(988,3383667),(989,34760417784597621097512998),(990,3449203),(996,125903880405126),(998,50583441113150),(999,15705358563),(1003,16443400371),(1004,1288079525166702606),(1005,396350854149652497),(1006,127008761258150),(1007,986403780672577695),(1008,3407934),(1009,282280555275775397087943393298),(1010,3473470),(1011,2809918),(1012,27506272499037495259283487),(1017,792729752825061391),(1035,684627416971264024),(1040,16616688732438838669006218255830958086),(1052,1035923583082487945),(1068,1026919683100868776),(1069,1035946675981058182),(1072,235852828180512),(1083,1058470170803527855),(1084,116560246309013),(1086,55012028466717430552936502),(1088,837749804301860922),(1090,1558304301049856026),(1091,11806195462790361382941),(1093,14315123807345938333762),(1095,981864992377716826),(1097,2842686),(1098,481935743771099198),(1100,2454431560583041301546289728946210),(1102,1035943925054292115),(1104,73753441168057331587858579),(1106,2629694),(1108,1950092727538810912),(1109,102816485294234),(1110,1630361895557636173),(1115,101167351849095),(1197,1094495120471548102),(1198,911233885333066412979218939948),(1199,95667176218673),(1200,183626025746502),(1201,183626495508550),(1202,196819561537603),(1203,196819561537571),(1204,1026942225639678146),(1205,79172891189297),(1206,3383655),(1207,2629919),(1208,11843088936092695740438),(1209,126454038577241),(1210,34088887386144),(1211,1292567181942718496),(1212,10201464921),(1213,10551947470165694996502),(1214,10552519497145815859222),(1215,1558304301117038618),(1216,102816283074587),(1217,3449209),(1218,36574175471422334782791712),(1219,3088753),(1220,36574286196931021798768688),(1221,1094503917638443206),(1222,8412692696941886718105),(1223,3383599),(1224,12215238719),(1225,4464580490782398939168),(1226,36574175471417936736157721),(1227,193519952723999),(1228,963828601286582358),(1229,157785824821280),(1230,396360752371597326),(1231,544999332492329016),(1232,819754099772031030),(1233,48383880839200),(1234,36574175471422335722242073),(1235,126453501706321),(1236,3481959),(1237,1058472916629209118),(1238,4464634545523806371902),(1239,12282380345),(1240,279256166205571098),(1241,1026940026280878283),(1242,1508768004556062768),(1243,3022910),(1244,133603012305043),(1245,8966158066798841749651),(1246,3547423),(1247,269902968788159846498022473772),(1248,269902968788123804504984715298),(1249,1058448728514674830),(1250,91277699689437103546294314),(1251,133603213639863),(1252,8523422685585540047020),(1253,279807092827383838476777897998),(1254,1094478076094898346),(1255,11806425148020624842784),(1256,119857237327965),(1257,3506238),(1258,11179006149439151882254),(1259,85769423659067),(1260,792347517355601882278124781600),(1261,1094478076094701715),(1262,8670739917045080899614),(1263,15839617219),(1264,12483739711),(1265,10551929453568162258958),(1266,34156139261155254525624352),(1267,761200153763561526),(1268,1040440377856114857),(1269,91277847263391892245962766),(1270,12483674175),(1271,544983389036855328),(1272,7896044177063005339680),(1273,1504261105521393734),(1274,111225640025567413313937456),(1275,124523824041323385225347104),(1276,1044962120431952007),(1277,8965991420966902775942),(1278,1396182408629731366),(1279,14430118089),(1280,62870046267194771252543623),(1281,126457864577158),(1282,2629947),(1283,1044962122311065775),(1284,102816283861146),(1285,1504264404861640778),(1286,963850593868234838),(1287,792729753027223687),(1288,7933005263191407755400),(1289,1441184870067208224),(1290,3514721),(1291,2892097),(1292,2744623),(1293,707150362641645626),(1294,3357703778866424946714),(1295,3416379),(1296,6862904954082770862138),(1297,3440702),(1298,3481903),(1299,18740564029514220541575182),(1300,14765744323),(1301,2810167),(1302,10588710352276196474902),(1303,128104850071694),(1304,2547999),(1305,8486326530506415726726),(1306,10588710351726105116694),(1307,819735405792378934),(1308,193521630511136),(1309,279249568330465294),(1310,3547439),(1311,3247018815225808371782),(1312,117659958689849),(1313,127005875388591),(1314,1026942225773822146),(1315,117659958714422),(1316,2892119),(1317,64987511261047826846703754),(1318,12215107647),(1319,788217906391629963),(1320,102815075917971),(1321,133606032556210),(1322,16309330098),(1323,103366643826827),(1324,842270997189091467),(1325,13023680565607273906190),(1326,3394597260418653487136),(1327,120409073901710),(1328,120411020517523),(1329,873798942822842502),(1330,842260551895662682),(1331,1058448728581857446),(1332,96217939001483),(1333,102816082550923),(1334,1761475),(1335,56523739179598271608832063),(1336,1062978718233223343),(1337,1094504467595583658),(1338,120407261962387),(1339,3383631),(1340,2892111),(1341,599229175598864247485581377675),(1342,968389373974544398),(1343,24181246789656263671365646),(1344,121508719665298),(1345,1044962120432017583),(1346,1040432130981970062),(1347,1035930179346415677),(1348,1089973374874959933),(1349,11678236735),(1350,15503745190),(1351,13208413754460270542886),(1352,968374534997622918),(1353,8633787858466026315806),(1354,8929278060856559296542),(1355,124807925784691),(1356,66196252509633430609363084),(1357,16309330130),(1358,842269899086741643),(1359,118211795427475),(1360,279240771163570190),(1361,15369707734),(1362,102816686727315),(1363,3481969),(1364,120409073991837),(1365,117659421843502),(1366,6494024117452704669832),(1367,87421711761561),(1368,12416630957),(1369,14497276099),(1370,87971601817747),(1371,65289669010057027776749704),(1372,1855549573910167608),(1373,102816753819802),(1374,7896039728446677811286),(1375,720663361889640587),(1376,2028404384168011861222355525255174),(1377,2170465435547780508135207559380998),(1378,13872496542212319518776),(1379,3416435),(1380,91277847263391892178780174),(1381,977373487780929670),(1382,10201014327),(1383,837765196256469035),(1384,121508585685146),(1385,990912328639144095),(1386,1400676115538296870),(1387,129207784136843),(1388,129207784038539),(1389,11806461176817576706080),(1390,13872496541113814548536),(1391,34155991606134572216221713),(1392,1657386792259026961),(1393,8412701701392228221122),(1394,990912328639144083),(1395,103915594293390),(1396,96218677321870),(1397,94904919870141509616984090),(1398,13355929156954310008879),(1399,1103514963975757970),(1400,788222854663643278),(1401,13355960682153647882282),(1402,279256166205636650),(1403,14698438810),(1404,93694961032856553415655455),(1405,102260554547225),(1406,986391685037965469),(1407,11678122033),(1408,9664077871),(1409,4464621029224211488785),(1410,463043982848657011876903919646),(1411,1094495120404078731),(1412,3449191),(1413,118211594215559),(1414,66195846802871445708161179),(1415,1026942225505468625),(1416,14430126281),(1417,120410617782426),(1418,120407194755214),(1419,99517681959056),(1420,12281339943),(1421,12416557208),(1422,1058442130840871051),(1423,1914089222441615402),(1424,1035928531555958918),(1425,69519986919886462005698694),(1426,1042418959786412277014991396902),(1427,133603213631654),(1428,1094477526070542490),(1429,119311374540934),(1430,1585329197147226129),(1431,133605361385687),(1432,129207314784410),(1433,8412683683694915371161),(1434,6899906529719886069846),(1435,18112759891526742782501742838389424141),(1436,27808540757334215062929430),(1437,86441406115155582617075737),(1438,1094498968359362743),(1439,11326598117525976858630),(1440,101167352160403),(1441,50583440965664),(1442,10551929453568162258970),(1443,12349530151),(1444,247615514018863101733507317766),(1445,1053963273782313164),(1446,22367710486281730232893454),(1447,73450951463264434129682626),(1448,12765628834750780399645),(1449,26599319789814406535397390),(1450,846779546229530781),(1451,10551803340134145040406),(1452,87421711687822),(1453,6457072074813548388382),(1454,1094501167717834886),(1455,129207784661197),(1456,87421443252366),(1457,202317723697200),(1458,1089975025887764626),(1459,193521630543904),(1460,396360752640344096),(1461,67962582269071984779177599206112337934),(1462,10588710352276196573206),(1463,26599319789814406535397398),(1464,202317723697256),(1465,846779546028163211),(1466,193519952666656),(1467,1585333595462172697),(1468,788223404620783751),(1469,396364600662540310),(1470,3357586677029776121878),(1471,100616656593031),(1472,12359597778953730048014),(1473,2028456387322249135360833805762570),(1474,73146911988722182323912850),(1475,10671570977),(1476,396364600662482975),(1477,842269899086880907),(1478,56523739179598270736416831),(1479,279255615845777434),(1480,14430126169),(1481,279253966913945622),(1482,4464503913093844582425),(1483,50583440965657),(1484,3948017612971502198813),(1485,109413756493959),(1486,117659958689855),(1487,7932924197847889485967),(1488,1697891148406128672),(1489,1540287703315832914),(1490,9003105606939157643476),(1491,13208413754460270772294),(1492,100617193595046),(1493,1044962122311065769),(1494,127005942538375),(1495,36271648796553706417479720),(1496,10604380193),(1497,34088618950688),(1498,12507189738243388162054),(1499,810743601982406702),(1500,279240771163602966),(1501,1657386792527462417),(1502,8043618173089699971207),(1503,10738720783),(1504,34154884801476954362691601),(1505,12281389107),(1506,120960976576539),(1507,127008023134343),(1508,12618090917005437370455),(1509,133605831139541),(1510,8670987634824453685423),(1511,34088887451680),(1512,100957333674372041076719688),(1513,7158129430352400441490),(1514,2028466291749552949036331521163270),(1515,247615514129584100224161562642),(1516,10551816859179431485462),(1517,16617195862012337758510131421869432838),(1518,87971601719431),(1519,8929066404872709161106),(1520,120960976511003),(1521,14497275987),(1522,3039579),(1523,118211594018951),(1524,901329760518984575619112189995),(1525,1441185969646010393),(1526,62128581705790),(1527,1026942224498704541),(1528,1666456664415027250),(1529,118761685852295),(1530,133605830860978),(1531,118761685827667),(1532,118761684885575),(1533,27808245609429035710103574),(1534,1558361475721682970),(1535,10551816859179431485466),(1536,183624683593798),(1537,127008090284167),(1538,1094504467595583690),(1539,1012735900393173226457181380626),(1540,133605830910133),(1541,846779545692643467),(1542,1058449279075721355),(1543,130307833028746),(1544,101167351947411),(1545,1058466873409224843),(1546,1058466873409249419),(1547,136126905203972540194209550650157849239558),(1548,127008090284233),(1549,120960977158219),(1550,8634067138824306376842),(1551,1094477526137757862),(1552,6973711534709032681518),(1553,13761721467540317995042),(1554,50582904094752),(1555,62128581492768),(1556,13651113095329265180691),(1557,87971601793039),(1558,8560329705972183711912),(1559,1089973376687325330),(1560,1089998115900416135),(1561,1441253589745270816),(1562,12323397936965664063568),(1563,12618090908207934595091),(1564,1094495670428213395),(1565,8929070911221921120426),(1566,127008761233513),(1567,102816619479187),(1568,7969822195093433688209),(1569,10738720795),(1570,4243215057748501389374),(1571,1094498968963268755),(1572,109411734719749163661615131),(1573,4169432585602509176864),(1574,8412683683694915035271),(1575,8412701700842472407194),(1576,1094478076094898330),(1577,53199119357155448965939336),(1578,163425616307353245215308726278),(1579,34759975017706602023329818),(1580,68916852301775236653883546),(1581,1062970472500002995),(1582,129207784399021),(1583,14430027859),(1584,995415378108162204),(1585,15089945614031377539106),(1586,8929066404873044705419),(1587,127006881923177),(1588,133605160050835),(1589,86441553801713007995387935),(1590,851282596369686674),(1591,1094477525197996179),(1592,14757656497436332810258),(1593,1094478076094660755),(1594,202865801560096),(1595,508966138500808736),(1596,13208332681419164295238),(1597,990912328840200339),(1598,1089990971155439762),(1599,1040456873416532166),(1600,123617129618052972596756514),(1601,4464621020978277187616),(1602,12618090910408166268950),(1603,720663362090983566),(1604,12618090910408166268998),(1605,1094503917571219669),(1606,73449401725068866288173190),(1607,1504313883556110423),(1608,1612413472376422503),(1609,202317723664432),(1610,62129386799152),(1611,1630397080600928354),(1612,15638143153),(1613,102815746990234),(1614,12765561280206010277917),(1615,963865983741968409),(1616,792729752825897095),(1617,8966176092744169619654),(1618,1058448728716075162),(1619,121501940957216),(1620,12214476854),(1621,1058449279075868826),(1622,819703514854244384),(1623,981904030141407378),(1624,6973711533054328791094),(1625,120960977551507),(1626,1044962122311000233),(1627,66196437098682903925309578),(1628,1630361895557619754),(1629,2089335797133173826439968242941962),(1630,8670987648019666911370),(1631,1612345298024849446),(1632,508955141370806286),(1633,8117409653533988520083),(1634,3506207),(1635,8117414157133615882380),(1636,118761685377159),(1637,972895727750733959),(1638,1040428282691272873),(1639,103366643761299),(1640,86441553689108172293513230),(1641,96218677100583),(1642,8412701701392093954202),(1643,8523422703179806687386),(1644,68916852360329179038236826),(1645,8929206034605851328658),(1646,1053944578863079562),(1647,8966135548799832473746),(1648,126458267320463),(1649,126458267320454),(1650,1035948325248065670),(1651,1094498968963571890),(1652,16616688737389691836617105506075492358),(1653,73450582456316567458594962),(1654,279255615711477789),(1655,127005942538415),(1656,7158124910807975280774),(1657,1040450824424702118),(1658,69823878766432928203858114),(1659,1666447868322136114),(1660,73148498426729119146459279),(1661,1062978719844090060),(1662,1878064824006098994),(1663,279249568330498086),(1664,11437499272096421175334),(1665,7464508634273745836448484766392424),(1666,14429134919),(1667,127008760782983),(1668,8670987630975357599883),(1669,1878064273109434418),(1670,16617053857906804222989030279853965346),(1671,120410080518298),(1672,120410080534685),(1673,1089992620221554834),(1674,8929205975224974860378),(1675,13651113095330943262770),(1676,86871082655759),(1677,1504258906229702670),(1678,279249017567961110),(1679,837756402579406875),(1680,183626025746446),(1681,8929061901823173083271),(1682,788217355763310608),(1683,986391134678106271),(1684,96218006151303),(1685,8412526042313250930856),(1686,85772108242972),(1687,711653962940539014),(1688,34760011924706101771370522),(1689,2292159898610742275262896285294626),(1690,7158183480145401471146),(1691,129758144512139),(1692,810742502202261534),(1693,100617260753031),(1694,851276548451590279),(1695,96217939001479),(1696,119856968712281),(1697,1040418382992457758),(1698,8929206034602898112647),(1699,842269349196808334),(1700,1040455773099180166),(1701,824250002012627091),(1702,127007083249801),(1703,1094503917571063974),(1704,1094503917638443174),(1705,102816753819818),(1706,1099011911687823507),(1707,101716571013289),(1708,87421443252359),(1709,569508638988649759265931124784),(1710,13577348635934797389872),(1711,93695994050526330485137430),(1712,8929066404873380405418),(1713,995415378779332754),(1714,1053962723422060682),(1715,6899906538517589876878),(1716,8634062633022300250250),(1717,7453268316782458159133),(1718,6420183094663736017030),(1719,13577348635934797389871),(1720,129207784300717),(1721,8080642281020750913695),(1722,833262149740863630),(1723,824254950485901447),(1724,7969898751338826858641),(1725,12064621012759039246370),(1726,481935193276923918),(1727,7490215850328657715346),(1728,50583440908313),(1729,981871587366625310),(1730,15638143144),(1731,15638143161),(1732,13355929156955920621615),(1733,1094503917571219657),(1734,62127373598782),(1735,71032915316044996990574763),(1736,13208386729564038815782),(1737,153825742750172195952898288667683769876514),(1738,10847005300604660940839),(1739,85771571306524),(1740,96768767614991),(1741,1058471821681836236),(1742,133602945056915),(1743,7158129430351393734795),(1744,127008760987814),(1745,828762947488833683),(1746,720663362090942603),(1747,788217906391654539),(1748,981863889845329936),(1749,8707921672960638042284),(1750,127558852329543),(1751,7158165463547801387146),(1752,66497856869815823421874316),(1753,8375664084311025746090),(1754,1089997561312190569),(1755,1053968764226060393),(1756,4624869764775942602002249773301894),(1757,98967590600824),(1758,878282200948195414),(1759,107212182732886),(1760,1558361476728315930),(1761,968374537145278527),(1762,828762948696924329),(1763,13651113095330339184727),(1764,124806650757288),(1765,8412557571359201657000),(1766,564559297457987292910505246854),(1767,65893947393870761792094364),(1768,13872496542763753201720),(1769,8670843516337842946223),(1770,1099011914909573335),(1771,136126905203972540193729921790144319471626),(1772,990912328102273181),(1773,69823878815958778800079017),(1774,788223404419457159),(1775,68915671629080378624761991),(1776,102816485359770),(1777,40686628356110),(1778,846779546028318867),(1779,68915929865476964667949194),(1780,12483674158),(1781,981870484633411611),(1782,8486484121854260568154),(1783,963870386016215063),(1784,8043483057952845250653),(1785,711654509138894875),(1786,6862891406993494630427),(1787,564555065922452710034360025104),(1788,1035926881885814886),(1789,24181246789665060838260750),(1790,1035927977906790439),(1791,1094500068475199642),(1792,1094495120404390089),(1793,1504242962169978911),(1794,12322888959833321889823),(1795,93694961032856553415557151),(1796,299615645646426764571274764320),(1797,8966176069101918019757),(1798,747675612596985927),(1799,11806425148020893278240),(1800,11806195463340050079769),(1801,1294399),(1802,10603716655),(1803,100953940049925980071526414),(1804,6125867125761139547940346212507662),(1805,101716705263788),(1806,62870562861605474578579596),(1807,544969643463671840),(1808,1099011913835569335),(1809,118761685672083),(1810,6936696433977169379421),(1811,1950125162796302374),(1812,1441218405373280281),(1813,64683398121148463931506774),(1814,544997684231520304),(1815,7895715426937074270270),(1816,67294621737980199399420334780942106656),(1817,96218006151313),(1818,117659488927777),(1819,102815075917981),(1820,13761780040724289822754),(1821,4192975678860301862589501662287807593987719200),(1822,8214675505124536059499551646007328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575902,get4 s2575902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7144328e371089 0xfb471fc1ad0376 0x38be717891e9c83 0x276c1d2815909ed) (w 0xc4459e85110d22 0x23847098b9d0f6a 0x16d44908e2f079a 0x18a24ccc5b31332)) (q (w 0x154c5ba4e2f88e2 0x2ad471581a496eb 0xb040188d489c57 0x81c4fe4e438be2) (w 0x21146ac8e2a9c8b 0x1d8c66e4e2b90ca 0x1ffa66ecda1057a 0x7dc6ed47ff9c56))) (q (q (w 0x8626edc2271b42 0x38ae15782b1003e 0x391e0a383090749 0x89c6d0825119dd) (w 0x246c2d98e49940e 0x29045d94e4b9332 0x85a726ce351c96 0x27f41a48e4f8046)) (q (w 0xbac1f687290e1e 0x393416d8c63075e 0x245c2db878b0de2 0x248c48f89991112) (w 0x29044658e35054a 0x340436446f19c96 0x33741d7820518c6 0x1acc39482c507da)))) (q (q (q (w 0x182c51186bb1c3e 0x392c4658a410de2 0x16cc44489171c6a 0x248c48f89991236) (w 0x1ffc41146c991c2 0x7340dd81c50de3 0x1ca41f78e29035a 0x22cc16889230d76)) (q (w 0x32523ffc91f0d92 0xec41d786b10c02 0x245c2db878b0ffe 0x238449189991112) (w 0x247c36488b305a2 0x17ac2f98c928fff 0x1eb451e82af040a 0x1ffc12f86bb0d3e))) (q (q (w 0x238436488b305a2 0x247c4cc891b0b66 0x1ffe25c89f68d93 0x38fc491891f0d76) (w 0x2f3445948238d92 0x247441182c505a2 0x1b2448f85b311ea 0xd243758e4e979b)) (q (w 0xcac32786a913fa 0xb4416b8e3b0d0e 0x34344fe464f85b6 0x268c102847d0a9a) (w 0x19042f58b670c2e 0x193c2f985ff0c7a 0x1a7c3f287190f3e 0x38fc444891711e6))))) (q (q (q (q (w 0x232c16d82d7179a 0x34d412a87cb0ef6 0x1aec3948e41075a 0x246c6ed8a411246) (w 0xb1448c85b31332 0x208c16888b30d92 0x1bc2327c8f5123e 0x7340dd81c50396)) (q (w 0x28bc6d046c9835a 0x95467f46f18bd6 0x2f362a687389047 0x22ca649c39b06a9) (w 0x24645ce83d11bb6 0x23844cc891b0b66 0x60a327c64f079a 0x1b243ff499980ca))) (q (q (w 0x38aa364c6bb1246 0x2b923ffc6a90dd6 0x23c0d34c9589ea 0x2e9c6ca85e099bb) (w 0x107c5d34d0d8bea 0x1bac10b4d958c9e 0xebc0118ddb8d52 0x1cc438c83ed1a02)) (q (w 0x38ae17b869f1726 0x106c2a68c010e79 0x318c2f489a3184a 0xebc2f986410bfe) (w 0x1d4c4c183ed1c76 0x1a7c3f28a230e62 0x2904715892311e6 0x38d42eb8e491196)))) (q (q (q (w 0xb5c16882db1166 0x38fe48b88890d92 0xafa4dfc487137d 0x15344df4e4b84f2) (w 0x2dc45b389a31c9b 0x1eb44d48d950972 0x23cc35d87e50ef6 0x22cc71a82d7122e)) (q (w 0x248c2fa86c905a2 0x190c72685ae9ca3 0x2a9c50a8d950d16 0x1cb4397896d1306) (w 0x245c47987290e56 0x394448d4e4d8bea 0x348271fce3f1ca3 0x15342a9873d08fa))) (q (q (w 0xb044d18c2500e2 0xebc11384b918c6 0x23cc71583ed1196 0xb5c1628889122e) (w 0xb444598e3505b6 0x1a7c39885d70d92 0x16f449087e50ea6 0xd746778a409ca7)) (q (w 0xb444598e531cab 0x38fc72889230d92 0x39347204e3f923a 0x86c25c891b1482) (w 0xf141e0871b043e 0x9dc69a82bd075a 0x248c71a8e3f11c2 0x22cc16b82c511ea)))))) (q (q (q (q (q (w 0x38fe48e86c905a2 0x1f742f88d070865 0x343471e86ee8fbb 0x23cc3f28e351352) (w 0x38fc16d864f122e 0x392448d85f5067e 0x248c36482d11166 0xe2431e86149a1b)) (q (w 0x38ac1f689fd1c76 0x1cc438c879f1306 0x1a7c3f28a231c6a 0x245c48d8e43040a) (w 0xb5c162864f1112 0x1b2416888b305b6 0x343452088cb1246 0x12fc7184e2b9c7e))) (q (q (w 0x19bc63181ef0e7a 0x38ec34383af1c63 0x26a44c183ed1b2a 0x1f945118e350e62) (w 0x23cc71585f50d3e 0xb6c16b8889122e 0x38fc36482d11166 0x38ae6868a411246)) (q (w 0x18fc71ec58b1849 0x56c30a8845122a 0xe9412a8a0d028e 0xeb41748d3514ae) (w 0x1c643cf8e4113fa 0x23d434f87e50e62 0x232c4918e3f0c9e 0x38ac4708d0d1482)))) (q (q (q (w 0xb147218229040a 0x1b2416888b31c6a 0x1a1c3388e309197 0x26a44c18d951c76) (w 0x1a7c3f28a230e62 0xb5c444891711e6 0x34345208e3f05b6 0x248c465891b0bea)) (q (w 0x1b2416888b31c6a 0x268c4568bcc9197 0x19042ff81ef16ce 0x23cc1f68e3b075e) (w 0xb5c3278889122e 0x170c325892305b6 0x22cc71a860b1196 0x1a7c39886c905a2))) (q (q (w 0x288c4c187e50f3e 0x395471f89d3142a 0x1f3c36482d11166 0x246e71f860b1196) (w 0xeb431e8c971a69 0x222448b8e411c76 0x248c162864f11ea 0x182c46585c30c96)) (q (w 0x22cc71a891b11c2 0x1a7c39886c905a2 0x288c4c187e50f3e 0x89c60f464f9c7e) (w 0x2a72520c35d1482 0x29043274a9d8112 0x170c3e7891b11c2 0x1b2416888b31196))))) (q (q (q (q (w 0x1852327ce3f0c16 0x1d1421446c98f3e 0x22dc11282c08e8b 0x246e0a08abe9197) (w 0xd52327c64f123d 0xae45c64a418cd2 0x325e1ad8225179b 0xf045e98abd1b5d)) (q (w 0xe8c0a88155078a 0x238447a8c970756 0x22cc7098b9d079a 0x283255ec64f07a2) (w 0x384c13a839f1a7e 0x2af418783d11166 0x193c1e688e1173a 0xb0c0488dae992f))) (q (q (w 0x2c6a686c21b1aae 0x5546d78d958cd2 0x34346e583c5074e 0x22cc55e830f192e) (w 0x24645ce83d11c26 0x193c1e688e111ea 0x2af609986a08c9f 0x2f3a5cec4b91345)) (q (w 0xb745704c978376 0x19ac28884f69a1b 0x144603882c089ef 0x1c4715c2050575) (w 0x3e43504e31869a 0x38ee25f8d329c6b 0x19da71fc58b1939 0x1bac3544e418a06)))) (q (q (q (w 0x2bae1e68aea9c87 0x26525e0c45b1781 0x1b743a64e4d8972 0x394e1e68e3c9ca3) (w 0x17842f2843d0c0d 0x2af60978abc8c0f 0x3cc71a4e558d52 0x395e2a985aa9c6b)) (q (w 0x2bd61e6825f15e9 0xfaa26fc73709bd 0x390432c4e598e52 0x1f1c2db8e418caa) (w 0x396e35486b10dca 0x7bc2db86710ca9 0x1dc3564e5d8f12 0x33c18b4e5f80fa))) (q (q (w 0x39866f78864862f 0x9ce358850704e5 0x156e20387690ab5 0x1da6149829f0c4d) (w 0x1962731c25f0721 0xeb44ba4e658b6a 0x39a635d89f69ccf 0xd5a5d5c2511755)) (q (w 0x141c33a4e6b840a 0x18ca736c6870d16 0x16145b347a98f52 0x1f843ce86189cdf) (w 0xf62739c5b51ce3 0xf3435d4e758106 0x311e1898c469cef 0x306a576c46315d9))))))) (q (q (q (q (q (q (w 0xd9441e4e798b0a 0x2cfe59f83009cf7 0x22a273ec2cf15b5 0x16c41d38785075a) (w 0x302e13a8c0a9153 0x273fcb6712ad 0x8141548e818582 0x2cfa741c2c500e2)) (q (w 0xfc205fc1e3017e 0x2cfe1b082d985b2 0x2db607e8b6d1689 0xc841dec7250779) (w 0x3a1621087228e4b 0x1aa2743c0390239 0x9dc6ee4e8986be 0x12ec25c880a9bbb))) (q (q (w 0x2ce60958b389d17 0x2172746c2e1057d 0xa4440d4e8f8106 0x8146d64291959a) (w 0x37bc07888129b5b 0xf4440c4e918a42 0x3a4e0778bd89033 0x3a56171821b0581)) (q (w 0x379a74bc2d112e9 0x15ba6f3c203001e 0x582291c7730a46 0x192274cc013001e) (w 0x83c51d49b7936e 0x11ec03e8c169477 0x15c466884dd09fe 0x1db421f89bd0ade)))) (q (q (q (w 0x1f84612869f1686 0x214260bc12b0b16 0x148c5dc4e9b85a2 0x2ce2291cb4313a6) (w 0x2a6c4a04b398b16 0x3a7e25f87349d3b 0x1fda750c0751019 0x303a751c80f06ca)) (q (w 0x2d8a30fc0630c3e 0x11c43134b6385a2 0xd4e0f38352981f 0x1b6a752c4330bdd) (w 0x2f2445d4ea787a2 0x312a5e4c8b51182 0x1640b04c4b8972 0x2d9c50b89ce9d53))) (q (q (w 0x3ab649286509d57 0x3abe2c7858d0e79 0xfec47b88951209 0x1cf41dc86b0920b) (w 0x4dc2914eb187da 0x83c5c08d1a9d67 0x13ae10284ea9703 0x3ad62e685c90d09)) (q (w 0xdb41b883b103dd 0xe0c4ba8eb78e72 0x32041f64eb98986 0x12d43948ebb9d5e) (w 0x3af64d186bb1686 0x81475fc35d06b1 0x2f3a760c2b307e2 0x3b0e43a885d06ca))))) (q (q (q (q (w 0x17a2762c6b719a1 0x3a7a763c40507fe 0x150c2918c250262 0x11ec2b84e9f8a7e) (w 0x16243f08c250eda 0x3b2e13783a69d93 0x582766c0670311 0x2482767c005000e)) (q (w 0x222448a8845182e 0x3782768c8f3122e 0x37da769c00f1b96 0x23126fbc0090026) (w 0x1a40c24ed5826e 0x3b361e58ecc9daf 0xa5e24e8cc7052d 0xd4a76cc0db022d))) (q (q (w 0x9141ac435383d6 0x3b762c486c29db7 0x10d276fcacf12a5 0xf147054ee1800a) (w 0x31061bd8c409dc7 0xad2772c6c50201 0xc1c1aa4ee78dfa 0xc7c1bb4ee986f2)) (q (w 0x3bb61688e1e9dd7 0x46c08b845517dd 0xa5e14b81889ddf 0x1fb2778c2f70e3d) (w 0x2e9a779c1c5039a 0x8ac0f64ef58842 0x12d472b4ef78f9e 0x15c4269856e9caf)))) (q (q (q (w 0xd942a2868a89a7 0x3bee02386ac9df3 0x3bf61e183bf1a71 0xf4477fc1cd12e9) (w 0x39ee73d88549e03 0x26864d083651b75 0x3c00480130f05 0x2bfc0d087789e07)) (q (w 0x289e1e88a269e0b 0x46a783c1410341 0x12d44d14f0981ba 0x4c3bc4f0b8a86) (w 0x1962786c00f0012 0x33b2787c2f709ae 0x23dc3614f11838a 0x1b0a789c925111a))) (q (q (w 0x3c5644f893b1212 0x1ab241cc2451071 0xdfc08f413b8276 0x10842da87ba9e2f) (w 0x3b6e76d811e8f77 0x2dc209dc1390275 0x2d0a61ec41b187a 0x134439a4e9f9d3e)) (q (w 0x117c25a82111e33 0x30dc1b4852908ce 0x10842a28e051a36 0x288c3b087e50ea6) (w 0x1abc764873c986f 0x1dc03e8193032a 0x3c6e2c58b508327 0x20fa149c2931bcd)))))) (q (q (q (q (q (w 0x364278ec8eb1e36 0x15ac32c4f1f841e 0x23b46e888f08ad7 0x97c4a94f2191d2) (w 0x1c4c6684f2391e2 0x133444a47138b16 0x23b412f894e99a3 0x3c9e041885e9e4b)) (q (w 0x2d5a794c4b90e25 0x18ac4e54f2b8366 0x72c41749cb84aa 0x6ec0e588129e5b) (w 0x3c3649e8f0c9e5f 0x3ca2798c4211291 0x39d44964f298106 0x155c3f54f3391da))) (q (q (w 0x12ec6d48d969e6b 0x20164028df69b53 0x70c40881c90fd9 0x2bee57d881c8387) (w 0x16b42d784b912f1 0x3cde2a3882a9bef 0x6fe41781bf10a1 0x50c1d34f3997da)) (q (w 0xca628583289e77 0x255279ec4130ac5 0x12ec4064f3f8972 0x33060418cc09e83) (w 0x17a262fc41b18bd 0x246e64f438ba2 0x2ae26e6c00f0406 0x3ca442a4ab98d76)))) (q (q (q (w 0x2ae2794c9571262 0x14f45ce4f458bea 0x3d2625c88709e8f 0x1f2c25f84c10651) (w 0x1aec4d18b43135a 0xab43bd43298bea 0x3212156c4b90b62 0x5243c34f4b8eca)) (q (w 0x3d3e019822e9e9b 0x1e027a8c5f5136d 0x25ec4234f5385a6 0x305c4964f5596ae) (w 0x227c49d895510a2 0x1dec6fb4f579212 0x27541584f598d76 0x3c0e4258f0293ab))) (q (q (w 0x3d6e4178547123d 0x3d760438157034d 0x6a27afcbad06a5 0x3ce45a14f61973e) (w 0x3d8e2778be69e73 0x1de42fa83cd1571 0x3d963a187871102 0x203a7b3c1410349)) (q (w 0xefc7234f6980ea 0x3a4619f8e909c8f 0xe521c9c3cd0725 0xf341cb4395879a) (w 0xe461e68390872f 0x27aa6dfc0111b7d 0x148459a49eb879a 0x321e0e78c86966b))))) (q (q (q (q (w 0x6ba48dc1d11235 0xf3c70841af87ba 0xe0e1e883829c23 0x41259fc3cf167d) (w 0x78437941058b92 0x1c861e687208de7 0x26fa450c3151141 0xf745b649bf8b96)) (q (w 0x39f61e88e7c96db 0x3ab251dc3db1475 0xf6c7764ead91ee 0x1ea62e587a89ddb) (w 0x2e3a62ccaf718b1 0xf3470c4b8f879a 0x387e1e78e1e9c33 0x26c2410c1e31041))) (q (q (w 0xf3467649b1879a 0x3b0e14c8ec29ed7 0x36fa7b6c5bd0cc5 0xf747034dbf802a) (w 0x357e1e68d5e9c0f 0x2be24e7c3d1139d 0xf347314af987ba 0x3a4e1ef8e929cc7)) (q (w 0x325a704c3d11c11 0xf447554c9787a6 0x2ce60d98b389d57 0x1c4a68ec3df1a39) (w 0xf6c5c047138366 0x305e0d98c169703 0x29ea7b7c4bb0951 0x104c60e4f7180ba)))) (q (q (q (w 0x30766b284f90a1e 0x67c0ac8d451669 0x2f9c0188cda833f 0x35166ae892c99b7) (w 0x3dce400858b0fd9 0x37c45068d310eb5 0x34c60aa812314ca 0x3d4a7bac5f50f01)) (q (w 0x2ef46714f538bea 0x22dc5484bbd99c2 0x6940d480591b46 0x3dc60068f709eef) (w 0x198a7bcc0ef16ad 0xf544704f7b8806 0x3d2e7a589d287ab 0x346a7bec4211251))) (q (q (w 0x86c5334f7f897a 0x3e0618781ea94cf 0x23b44748f750ff1 0x15144704f83879a) (w 0x31c60018c7091c3 0x23c442a8f7910e9 0x23c27bcc9231066 0x24459a49939326)) (q (w 0xc3c1ac8daf044a 0x14846df8dc300a2 0x17e42fb86c29f0b 0x3e26277857a9f0f) (w 0x39427c5c1290725 0x14cc20c4f8d826e 0x3e3e29e8be28a67 0x35164948d451261)))))))) (q (q (q (q (q (q (q (w 0x21d443682991359 0x16d477a4f9190e2 0x1c6c2a28dba9f27 0x21d47ba87ee9f2b) (w 0x255c2a2891e9eeb 0x3de636e8f789f2f 0x24c27ccc8e111e1 0x8145474f9b8b16)) (q (w 0x2c642f24f9d8836 0x14e4266841b0cb2 0x1447bb45e58a6e 0x3e7e1358de69633) (w 0x17922c0c581034d 0x2247254fa18b6a 0x3e8e25c8d1a9c97 0x1de440b83731309))) (q (q (w 0xdcc40b4fa58e86 0x3ea6122822e9f4f 0x273a7d5c2d1055d 0x3eb62d887850e62) (w 0x20727d7c1cd1a49 0x28cc5934fb18396 0xdcc7264a338622 0x3ed6474881d1f67)) (q (w 0x2c827dbc1d10349 0x21843974fb9861e 0x2a94535877890c3 0x3eee33483d30532) (w 0x3ef60d68faf0351 0x29427dfc3d1117d 0x21841f74fc183a6 0x38dc4384861875a)))) (q (q (q (w 0x3f0e0e281bb10a2 0x3f160d68a511f79 0x3ef27e3c08f16c1 0x33c6174fc9956a) (w 0xb747c14fcb86b6 0x246c3a14f838ff2 0x2134403886d1646 0x3f3e48d87789f9b)) (q (w 0x7340dd8f511f99 0xb440d685a9038a 0x20640e58fb29f9b 0x1fd27d9c3d11176) (w 0x6927e8c95f0f02 0x3f040e98ea702aa 0x7347e84fd39516 0x17d47d98fd30fea))) (q (q (w 0x20ea3fac3d11176 0x73c4af8c4b1ad6 0x3f4c02c805d035a 0x3ee459a8b191522) (w 0x1fd42ab8aab1032 0x2a2c1e888bb0bea 0xe9c1e28ed28feb 0x3e9c726874292bf)) (q (w 0x23c0ed4aab902e 0x6ac0d283c71ad7 0x3e9e1878151074a 0x1e02555ca6b1556) (w 0x1d0c00b85f505ba 0x19a45528a6b1f8e 0x1e061e982991556 0x19a45528a6b1419))))) (q (q (q (q (w 0x2aae7c28545085e 0xa645558fc50f01 0x35d460f478187a6 0x57402c8e990436) (w 0x27341d583c1078a 0x1fd2555c31104ea 0xf347da47818f02 0x1fd47e38f828feb)) (q (w 0x1e041e9829913da 0xb746ad47f5879a 0x19a438a8fc70ff2 0xf3429e8afb1f32) (w 0x20fa38ac3d30532 0x7140d28fbd027e 0xa6438a87f5035a 0xf343c089ed07a6))) (q (q (w 0x29ac7d387788e2b 0xf4c45f82991f76 0xf3438a88ed07a2 0x18c653857e8e2b) (w 0x1fd604381aa8f03 0x3b4a6adc37b1d0d 0x3eb2137c95f04de 0x20ac1b9895f8972)) (q (w 0x3a1e315869c9aeb 0x208c1d34ed39ade 0xd641028e97075a 0x208e168898506ba) (w 0x35d638a80011aea 0x20444128c171061 0x209c40a881f1026 0x24a460b894a902b)))) (q (q (q (w 0x2404499886d109a 0xdcc4c28827912e 0x52c0ae8a33102a 0x3e9260bc00102aa) (w 0x46ba8c171f72 0x326c0ed4c178e2a 0x6ac0d2808700b6 0x12ac53b89f69937)) (q (w 0x326c40984b90106 0x14e420d855705a2 0x20526bac53d085e 0x35d40aa814b02ba) (w 0x155c7dc88171466 0x205638a8001182e 0x72c7978e371021 0x205640a81ad038a))) (q (q (w 0x22a602d8e8b1151 0xe9412a83ad0df5 0x3d4c00b46fb8756 0x22a437d830f0e86) (w 0x6940d581d300e2 0x35ba37dc00105a2 0x1eb42c583bd051e 0x219c35d8b4312ea)) (q (w 0xdc4168886910ae 0x33fa454c98506da 0x2d1e1d38255168e 0x2d1a60bc3ad1d2d) (w 0x9bc1bd8975075a 0x41688823126a 0xe9a411c715102a 0x3d2c4874c17982e)))))) (q (q (q (q (q (w 0xe9c1d281e90622 0x35be59c8783078e 0x142c26081930561 0x2d0c4d18a3d01ea) (w 0x223c34f8d6f135a 0x114439d81dd0e4e 0xe9c1d28255061e 0x29747dc8df08327)) (q (w 0x22a40c983ad078e 0x64e00082d1070e 0x1d0c1878e670749 0x64e00082d10326) (w 0xe9c1d2830f03d1 0xd747dc83529153 0x21844544a5d930a 0x1bec411819315ee))) (q (q (w 0x205438a800105a2 0x19b42c28ed28327 0x1aec4d68b430f5a 0xd7464946fb8002) (w 0x28cc41389850df6 0x40aa814b02ba 0x34c2411c1930e2a 0x21860a881431522)) (q (w 0x26163a18147104d 0xf1c0b0801514b9 0x28cc43089850df6 0xab422841618002) (w 0x5840ad87430bea 0x1c5400081931046 0x81475f89ce82c3 0xb4435d8cff0e52)))) (q (q (q (w 0x356c0ec419384aa 0x305a0ecc37b1db6 0x64e38a80010326 0x3822156ced110c9) (w 0x764315822f1d7e 0x15dc3eb85130d3a 0x2c8429b839b09f6 0x5745198827055a)) (q (w 0x400681550296 0x7647dc845083b3 0x58429e85450326 0x2fb20b0c8150e2a) (w 0x1540c485851f9a 0x218c1e383a71152 0x1c5400081a5106a 0x5840dd81c5035a))) (q (q (w 0x5540a588348327 0x5440a1878283b3 0x20d40a3873e855b 0x6ec0c981d9055a) (w 0x2bca0b0c161038a 0x2ee44aa879d0ad2 0x95418887e1172e 0x30341d383a5129e)) (q (w 0x24b459c8851078e 0x161c2fd873c8327 0x2e5c55c86af0b12 0x24b40c980e501d6) (w 0x10449d8909113e 0x16145cb40eb86e6 0x325a0c9c0630afe 0x3ac0c983a7075a))))) (q (q (q (q (w 0x20bc1b98c9b10e2 0x5844a4871512f2 0x2d1c1d68f0081d7 0x40d08f051016) (w 0x9bc1bd800d0e2a 0x2a20c9c161127a 0xb14580803903aa 0xe9c5a3805500b6)) (q (w 0x9bc1bd8f57078e 0x20c61b4055927a 0x247c53d8471129e 0x3449d8909113e) (w 0xb1c75e41a192aa 0xeb44288083144e 0x227c3c083a71552 0x814119893b1212))) (q (q (w 0x9bc1bd800106b2 0x30344a741d9927a 0x106c43c8369078e 0x14dc29c811d09ca) (w 0x3ea40ec8b210a7a 0x1540d08359040a 0x28cc4aa819310e2 0x413780eb06f6)) (q (w 0x5844a4893d0e2a 0x1547dc877880ab 0x28cc7ab405582c2 0x52c0ae80eb90e2) (w 0x3aa0c9c00102aa 0x1de40ad814702a2 0x1c5400080550326 0x6b47e1405582c2)))) (q (q (q (w 0x1560b0805501d7 0x23a44368b7d1251 0x64e63a864882c3 0x39a20d0cbef1d99) (w 0x1c5400084b905a2 0x12e47a8886c83b3 0xb440dd81a50aef 0x1c5400081d9035a)) (q (w 0x35c0ea81168df7 0x61c1e480128f03 0xec40acbef1d9a 0x1cfa411c0d70072) (w 0x183437a4827834a 0x15cc2b785a30c86 0x21862a9854d0bea 0x14f42a285370c9d))) (q (q (w 0x26160668b9d10f3 0xa6c01d8bef0d39 0x18ac05780ab1c3a 0x1eb47a88d5d095e) (w 0x54c5484a278d76 0x3e443368a2694bb 0x2ec40b1886d10d6 0x416881a91e5e)) (q (w 0x1540ec81bb035a 0x16402980110e2a 0x3f340004a278df6 0x6a40a6883494f7) (w 0x7140d68059144e 0x1bec0ec8a7b0376 0xb447164a278e2a 0x1d0c09f884c94f7))))))) (q (q (q (q (q (q (w 0x289c2bb81c514f6 0x7640dd800105a2 0x3ae20ecc7150df6 0x161c48d880b1602) (w 0x268c5a1848113a2 0x1ca449d8909113e 0x21422bbc92d0d76 0x69478281cf1e22)) (q (w 0x1740d546fb92f2 0x2d0c2bb85850afe 0x3447680010df6 0x1adc79980008df7) (w 0x17742564a2793a6 0x3c9430c8083056a 0x29ee22d8471129e 0xecc78882a71361))) (q (q (w 0x347c579c8510332 0x289c53d857f0b36 0x28f43ce86fb10e2 0x1a7c3f086b70eaa) (w 0x1c54476800113a6 0x1bee0ec894900aa 0x1ce41f683270dd1 0x154c1d98f1102de)) (q (w 0x15dc42889d10a9a 0x24ec484889f0282 0x3b2435d86cb0e52 0x21c20b7c123125a) (w 0x40b783279e66 0x5be4e986b711da 0x55c0a68af310e1 0x44e986b702de)))) (q (q (q (w 0x1c5437d812311da 0xe0a0b7c05503b2 0x73c405882f06e6 0x21e22bbc1a51f6e) (w 0x274471f8b43099a 0x23b42bb86fb90a2 0x274c3b986bb0e52 0x274c35b8327125a)) (q (w 0x289e0e9882e864f 0xecc7888e291602 0x1ca40d2857710a2 0x381432745778d76) (w 0x15fc2be845b09e2 0x274c3aa8b430b0a 0x3e5c278887894f7 0xc9c2bb887114f6))) (q (q (w 0x2742193c77911da 0x21c22bbc153027e 0x2d0c35b857717fe 0x33443c812313a6) (w 0x40b78779064e 0x7644a480550e2a 0x21c455a8fce80ab 0x7340dd88511016)) (q (w 0x76402a81ad038a 0x2d9a0b7ca6900ab 0x76648a88450b16 0x245c5b38c631d5d) (w 0xc9e422888911e6 0x81410d8a8f1bf1 0xc9c29c83590836 0x2e7429e85450aa6))))) (q (q (q (q (w 0x2c241f6835d06da 0x1aec51187290ef6 0xb143b1432792ea 0xf041e283269113) (w 0x9d41d383ad078e 0x25d41478d5c864f 0x142c39e8c630d62 0x3d144d6837106da)) (q (w 0x1eb42fa896512ce 0x1f2c75a8a231612 0x38e47364a7b8d76 0xfb41f8832b15e7) (w 0xd64325835d0d0e 0x2e9c10285c7185e 0x2ce62fa8967151e 0x2ec63183af0725))) (q (q (w 0x1cf42d186a113ee 0x74764856f1116 0x24a40b083d9026e 0x240449988e910da) (w 0x133420d8b39112e 0x154c32788790a72 0x2e7429e85450a9a 0x1f2c3948041001a)) (q (w 0x274c3b986b70d76 0x288c584869f0d72 0x2d9c73c896082c3 0x151432785390836) (w 0x1d540b08b9d0a7a 0xc9c35d89d30ef6 0x2d1e13c8e2e864f 0x15438a816f064d)))) (q (q (q (w 0x1f2c5848b3882df 0xc9e35d8a230e52 0x162c4d380b70b5d 0x25cc426892903a6) (w 0xc9c44b893311d2 0x193c0d485390836 0x55c5ce853d0a8a 0x16400681550282)) (q (w 0x269e2c58c26816f 0x2d0c25f84c114f5 0x34544954a7b9346 0x171c4308d09164e) (w 0x2a3c5d382050b66 0x14dc29c84cd0836 0x29ec29e854503b2 0x1eb43b98b0912ca))) (q (q (w 0x1aec4e98a230ef6 0x269c49441d98bea 0x52c0ae81d9109a 0x106c19341d98246) (w 0x14f42a2864f0a72 0x320464b432794f6 0xb5c4268a871d5e 0x30944fb814d05b6)) (q (w 0x240444b86bb02c2 0x34193886d1266 0x10d44ff80ae82c3 0x268c2a98160864f) (w 0x1c5405b81d90972 0x371205bc16f00aa 0xfb4009816186ba 0x22a46f083ad078a)))))) (q (q (q (q (q (w 0x283447a8919061e 0xd74552835282df 0x29b445483ad07da 0x1ca453d854502de) (w 0x130475d416f8d76 0x268c5a1872905ae 0xd520ecc6bb12ea 0x8cc0ec897306f6)) (q (w 0xf1c1e28de7109a 0x22a41d58de1075a 0x24d43a18015061e 0x5bc44b89011266) (w 0x14e47ce8fca82df 0x193c2288c6910f2 0x2c2453d853d0a8a 0x1c0c40341d99446))) (q (q (w 0x37e442682dd075a 0xde471f83f107da 0x24a4394877306ba 0x1aec4e9821b06aa) (w 0x133406480cf09e2 0x193c63488791f96 0x2e7429e854512e6 0x5bc0ec874311d2)) (q (w 0x32605b80550e2a 0x5be13b830f0755 0x1d0c53d854508a1 0x1c5405b80c9130a) (w 0x3260dd8834816f 0x6ec41341d9838a 0x7641e38c0b06a7 0x762381c1ad1f8a)))) (q (q (q (w 0xccc0d68abf1332 0xd42413c31b0662 0x166c2be486189d6 0x2e946578f0892cb) (w 0x13ac1ac49858cc6 0xd742fa8a231612 0x13ae32785451e8a 0xd742f18d051e89)) (q (w 0x209c6178355040a 0x209e5118b090bea 0x6ec43581a11a71 0x178c20d85390abe) (w 0x2ec40d682050436 0xc9a0d0cf2f03b2 0x16a429c8649058a 0xd641ae8f450a7a))) (q (q (w 0x13ac4138ee90342 0x1aec51187ad1612 0x3cbc00887030bea 0x2ec40ec80650112) (w 0x21b2193c1ad149e 0x293c19384eb8376 0xc9e0d68353035a 0x20521a9c3c71151)) (q (w 0x46c01c803b1546 0x15147a2835d0f02 0x1c0e06b80150c9e 0x545a081a106b1) (w 0x3f2a40ac1ad034a 0x68429e887918d2 0x20541ae83791e8a 0x17d45118b090e06))))) (q (q (q (q (w 0x3cbc0ec8bb1002a 0xd4c27581ad034a 0x5400681a503b2 0x6b402a8715064e) (w 0x52c0ec41a1816e 0x347de43279f8a 0xccc777818c8e07 0x218418d82010662)) (q (w 0x3cbc0068011035a 0x2612198c64f03b2 0x19b419883591922 0x15147a289ad06ba) (w 0x3cbc00681ad0c9e 0x288c58485f503b2 0xf9438f885e8663 0xd741aa82e90376))) (q (q (w 0xb1471585e28667 0x16a429c86490836 0xcc41998f450a7a 0x1aec51187ad1612) (w 0x7640a684eb0bea 0x16402f83270e06 0x152193c12300a6 0x2b2c08b43319f7a)) (q (w 0x86c04781c30236 0x31455a83510352 0x3d141ae83310196 0x2dc0d081ad0a8a) (w 0x2ef2062c71500aa 0x2a4452e80cd156a 0x2ad442641c38c9e 0x70c0628743038a)))) (q (q (q (w 0x68419381ad1f8a 0x31638a8055016e 0x51c0e1c1bb0e7d 0x26bc7a2433183b2) (w 0x32c066887909d6 0x68419380c50386 0x31605b80550e2a 0x1d5429e8c351f2d)) (q (w 0x23c74589d31346 0x31402a87150356 0xc9e7cb8b428343 0x394c365809f02e1) (w 0x202c1d986bb1e22 0xecc284882f1f8e 0x23b4428892d13a2 0x48c0aa814102ae))) (q (q (w 0x15dc43c8b42813f 0x68404f8779019a 0x27e06280550e2a 0x86c0b8c88912e9) (w 0x9d41d3826f075a 0x274c3b986fa8343 0x1cf2199c92d11da 0x7407a86af1e16)) (q (w 0x2ae41d888988a13 0x1ca41b98e290da2 0x3adc1f845a98d76 0x1ca404e84c312ea) (w 0xb8c786409d8d76 0x61476680af01b6 0x274405806503aa 0x161c25785a9105e))))))))) (q (q (q (q (q (q (q (q (w 0x227c5a189a30b0a 0x130e038893b1212 0x99c44c86110bbd 0x1c7c1cb83b1075e) (w 0x14e42b980bb0836 0x1cf426686f90d5e 0x154c7cb88790e72 0x130c133c53d0a9a)) (q (w 0x1f64764801d0666 0xa944968b7d026e 0x10449d8909113e 0x1ae44e987730d6e) (w 0x23b45118b090d3e 0x1a82199c93d0342 0x1c7c445801d0176 0xecc795858d0332))) (q (q (w 0x242444f88511a3e 0x274c35b88711276 0xec055439791da 0x267c1b9882f03aa) (w 0x194427e850b0832 0x3a2c5ba839702d6 0x15fc02e805708da 0x268c2c284af0902)) (q (w 0x24f449d89091686 0x1aec3bd80410022 0x2d1c4a743978aca 0x17044aa85e50b6a) (w 0xe5c29e8f971bfe 0x2b1c58481a10666 0x252449e87e11446 0x58478641a190e2)))) (q (q (q (w 0xeb41e083c5192e 0x21c402a88a9061e 0x5860628779002a 0x3c341ae80390f01) (w 0x61c1d683c9192e 0x202c06b81d51d9a 0x161c2d4809d105e 0x227c49689d10fb2)) (q (w 0x274c35b893b1212 0x2d0c4d184810b0a 0x13c45d1891e8667 0x1614199857d099a) (w 0xcce4e987651686 0x1f642b9801d1691 0x13c44968b7d026e 0x154c7cb8879099a))) (q (q (w 0x1adc3b983330a9a 0x2d449d889f13a6 0x6840b088ed0ef2 0x21c44a480550e2a) (w 0x3e820b0c0c5013e 0x253c5638b090a7a 0x18a43f08a231686 0x27442e08955064e)) (q (w 0x1c540a5815d1556 0x27c4a4893d00aa 0x58402f8061018a 0x3c1d68db08343) (w 0xe416282e112ea 0x202c0ea80ab015e 0x12bc2d4809d105e 0x2d0c4d185850b0e))))) (q (q (q (q (w 0x24f449d8909113e 0x2c243ec801d04ce 0x3b2435b87730d72 0x274c34f8a231772) (w 0x24ec484889f054a 0x24b40b188ed0082 0x164029812310e2 0x2ec1418ac0813b)) (q (w 0x1c7c4d8836d06e2 0x21441d98f11192e 0x66400e809d029a 0x23b44e98bb90d6e) (w 0x15438a80410342 0x252449d8909113e 0x48c062809f10e2 0x14dc7cb409d82c2))) (q (q (w 0x27445a141a18a7a 0x1422133c14702b6 0x242444f891f00f2 0x24b47648bb91276) (w 0x338c4e986b70332 0x21c44968b430b0e 0x3340d08123013e 0x1c540b0809d0ef2)) (q (w 0x7477d4327818a 0xa0c0cc833383de 0x26c435b836d06e2 0x274c5dc8f11192e) (w 0x52442883978766 0x68413388ed064e 0x2743bc80b5019a 0x24ec484889f0e2a)))) (q (q (q (w 0x48c062809f10e2 0x3f24438409d82c2 0x6b40e281bb10a2 0x15602a80c5013a) (w 0x1854720862f1845 0x9ec4ac89530b6a 0xc94174831104aa 0xeb44e783a5074e)) (q (w 0x3a5c394879d158e 0x250c45386bb0fc2 0x2514137823307a2 0x2764ab88c3129a) (w 0x27474b83ad1151 0x255c46183d11226 0x17e42fb8edc813b 0x2cb43248c250a0a))) (q (q (w 0x1aec3d6877b098a 0x230c73a8874813f 0x2afa062c93111e2 0x27c40780c503a2) (w 0x250c48888a71262 0xebc1d889d30d6e 0x23c478888551d2e 0x230c4ab83d105a2)) (q (w 0x18642ee8cfe818b 0x11c44a98edf12c2 0x3142cd857f08b6 0x3c443aa879d10aa) (w 0xb441e889d30fc2 0x253447889571186 0x2572062c055013a 0x7bc15785f9159e)))))) (q (q (q (q (q (w 0x1dc72f8cbb0f4e 0x21d409b83d91d92 0x229c04f880f1f6e 0x1eb405a89431222) (w 0x28f44e986b70d76 0x3a5c1d783b10d3e 0xf444788f1110aa 0x248a03bc8c305a2)) (q (w 0x15f422d84f11416 0x1dc498859b1966 0x274c788875510aa 0x23c446182d107a2) (w 0x255c04e80c50f0e 0x21d203bc055129a 0x9ba04ec3d314d6 0x203c04482bb0436))) (q (q (w 0x2744ba82c505ba 0x255c4a283a7075a 0x27603b827500aa 0x10bc038808f01bd) (w 0x2a9449186690356 0x27e1e988751f0a 0xeb41f6835d1549 0x244c35d87291152)) (q (w 0x2743c3809f0f0e 0x27603b8055129a 0x130427f831f1a65 0xfb45a18ec90e3e) (w 0x3c440968e531c7e 0x1aec39483b30b16 0x27e1e689d30ee6 0x19242c485871f0d)))) (q (q (q (w 0xec41d784b916ce 0x250c48888a712ea 0x253435d87ad0ef6 0x27447883cd12ae) (w 0x282a062c0551262 0x274c3aa8f0b17b6 0x1aec3bd8b670b0e 0x27fc22680ac81bf)) (q (w 0x37c3278539086a 0xf6400e8b9d0a7a 0x246c032887512fa 0xb1416e880f0112) (w 0x24c404f8855018a 0x1dc4a18911114e 0x23c41e689d30d6e 0x1544ab894d013a))) (q (q (w 0x129c3d8864e80ef 0x12e42bf845b1416 0x300432840c58b0a 0x274c3aa8f0b0842) (w 0x1aec3bd8b670a0a 0x31206fc3cd173a 0x1dc5ce8b670a7a 0x1aec4e9877b0eaa)) (q (w 0x23c41e68957129a 0x1f8a03bc055013a 0xebc7c340c5817a 0x5861f786490762) (w 0x1e143bf8731154e 0x338a0d0c3cd0b62 0x2d9c3bd876b17fa 0x2a9c1e6816084cf))))) (q (q (q (q (w 0x58636987290db2 0xabe2aa86d11a65 0x75429c8a03015d 0x203c03282af1066) (w 0x1ca40b082c505ba 0x250c48888a70da6 0xabe29e84b9129a 0x14ba193c59b10a9)) (q (w 0x14fc2b38b49003a 0x108468d8a0b16ce 0x24c425c8b9d1e16 0x1e1c05a8943114e) (w 0x1aec3bd892300ee 0xf344e987650eaa 0x255c4a6809d11e2 0xc7c63144c380aa))) (q (q (w 0x4a47578c970e3e 0x13f61e683b31e22 0x1c427e8b1510e9 0x3c2c68d80df16ce) (w 0x1d5426185650972 0x248c35d89d30ef6 0x25344a18911114e 0x27447883cd12ae)) (q (w 0x37e02a80770f0e 0x1dcc5a18f8f0add 0x1fc5a444c393a6 0x21d42558963086e) (w 0x14e461a841b086a 0x13c429e85051262 0x338c25c8b9d16ce 0x1aec4e9877b0eaa)))) (q (q (q (w 0x1dc3c380b501be 0x229c04e88f1079a 0x1de02a89571286 0x248c5dc80fb1d3d) (w 0x99c4a18911114e 0x215449883d30b16 0x5540a5815d10ea 0x104091805512ae)) (q (w 0x150c4d1409d80ee 0x161c39a40df8982 0x25f475980fb01ea 0x3b2442a814110ea) (w 0x24444538931013e 0x1adc02081231286 0x23c41e680df13a6 0xb5c16d8eea84cf))) (q (q (w 0x3c4438f8c9709fb 0x21d442a8b3b0766 0x1adc1338157029a 0xf34091892313a6) (w 0x48c261426791e2 0x27413388f1079a 0x24c419f895700ee 0x3d1c2f2450980aa)) (q (w 0x2b1c4ac89530b6a 0xf345118b090fc2 0x25342e0862911e2 0x274133805f00c2) (w 0x15403b833f12ae 0x1dcc6e08ce28b53 0x23c41e6812313a6 0xcfc4ab809d04ce))))))) (q (q (q (q (q (q (w 0x154498895300ee 0x25f41578b6e8bbb 0x12e443a88f1079a 0x12e40b08e74855f) (w 0x250c48888a705a2 0x58643a893111e2 0x6842aa80e51bad 0xabc77484b91066)) (q (w 0xb143b4821b1b92 0x230c31482bf0586 0x21d42d485dd02c2 0x162c2c488550282) (w 0x229c49885090b0e 0x48c4a689431222 0x17c02c80610082 0x1dc04e826711e2))) (q (q (w 0x58619f805512ae 0x325c0d0cbc30e3d 0x23c442a83b310ea 0x2740b08157029a) (w 0x27603b812300aa 0x130c0b0c5231245 0x215449883d30b16 0x5440a3815b10ea)) (q (w 0x15404e87870246 0xebc17f426780ee 0x15cc4d88b8f09ae 0x1c243578049008e) (w 0x3ec2c387390e7a 0x21d44be816107b2 0x1adc3b98855027e 0x274c04f8ec901be)))) (q (q (q (w 0x250c48888a71246 0x23c41e680b50246 0x255c19f8ce31262 0x1dc04e8787019a) (w 0x13f206fc05504ce 0x3c4464b871f0206 0xecc43a83cd1ef2 0x52467188f110aa)) (q (w 0x33413380df02a6 0x255c19f809d0f0e 0x1de03b812300aa 0x2760a881550f0d) (w 0x21d455a891b0f0d 0x7340dd8855101e 0x15403b81ad038a 0xf44452838280ab))) (q (q (w 0x103c286885a80ef 0x79432c40df89f6 0x135c732416183c6 0x18a420081ea83c7) (w 0x99e0b782770756 0x338a157cc451099 0xdc416c40df81be 0x13f644e8ce285b3)) (q (w 0x22a2284c48d08e5 0x7ac13f450d96e6 0x16a606783548a47 0x476224844d0239) (w 0x19aa2eec15714b9 0x14da2f1c0cb019a 0x72c3f545158a2a 0x71415645e5839a))))) (q (q (q (q (w 0x52c198461182aa 0x7143c1433183b2 0x1bee2da8cb88db3 0x39aa381c1bb10d5) (w 0x16c0d5470986ba 0x136c78c471588ca 0xb0c1248f9e89b7 0xcc29c47a78582)) (q (w 0xd5c4e4831a8fb3 0x18246c381f903ee 0x1c66d43578ba2 0xc4c279866a8fc7) (w 0x209e187827e902b 0x46242dc46d0af5 0x54c63d48618a26 0x13c402e8a909113))) (q (q (w 0x177467181ab0afe 0x22967a18c7e913b 0x298c20483ff0f65 0x2b923e4c1ed0f92) (w 0x216c5a5495d89e2 0x25f6168864490b7 0x2cd4188815514b1 0x266616282bc930b)) (q (w 0x1b0a4d3ce911cc1 0x83c4fe46c38c5e 0x3682501c8d71292 0x304a52cc1e703e2) (w 0xb745dd4a5d82ae 0x256c5598cf494f7 0x1fe468688ec92b7 0x5440aa8778950f)))) (q (q (q (w 0x100c00a8cde951f 0xce40704aa3880a 0x1fb2070c119023e 0x21ba555c1b70362) (w 0x15ba55fc867112a 0x332421a4ac1826e 0x130a565c1ab0a72 0x73440044c3826e)) (q (w 0x2cd60e68808959f 0x219a59ccc271259 0x6ec4374b3b8376 0x219c0d888469697) (w 0x2dce0da881096df 0x22025ddc1cb1059 0x6947838d59027e 0x6b47d881cd0ff2))) (q (q (w 0x38440768970977b 0x2f0e2e78d9a92e3 0x6a40a08cc9012d 0x3b9a5edc1ad034a) (w 0x2a6c2994bfd841e 0x5cc6654533899a 0x2b0455f4c13886a 0x305e04387aa9583)) (q (w 0x304e5658c130a71 0x2dca500ccc91401 0x2fb44174b738362 0x2ad47b04c23972e) (w 0x30de5f68f2c986b 0x213a63ac4b91259 0x1db41e68895193a 0x254a63dc3cd0fc2)))))) (q (q (q (q (q (w 0x31ea63fc93112fe 0x10b46264c7b97c6 0x59c77085389903 0x2ddc4164acb9596) (w 0x274c44a8a1512a6 0x35045cb4b778b0a 0x22545dd4825904a 0x2dde2c2882516ee)) (q (w 0x10b40d18c171011 0x16bc5f781230976 0x1db450a89390ade 0x16143f089d3112a) (w 0x68c2168c16972f 0x24e40918bef166a 0x305e2c288950ade 0x32461e68c7b1671))) (q (q (w 0x31ec649c1c5108d 0x305a63dc5851922 0x14e43f08b970eda 0x31a41e68b77039e) (w 0x2dde29b84cd18f6 0x2b3c0bf80870155 0x10b46128a11111e 0x12e40e789ff089a)) (q (w 0x24b44128bef1666 0x31ec2cf8b77124e 0x20961e6858518d2 0x1db45f183cd1581) (w 0x20942c283cd0fc2 0x24b459d8c269583 0xf342c288251582 0x2b0606b8118904b)))) (q (q (q (w 0xe5c5dc80bb0e3d 0x2d3a1cbc3b3079a 0x2f8c2b74b778d26 0x37cc1e687e10eda) (w 0x12645e585a0972f 0x214260bcb4f0b7a 0x10346304c7b96ce 0xe1c6348aca98c3)) (q (w 0x2b2e4128c1718c2 0x211c4338deb072d 0x23dc492888d1262 0xe5e2c28acb172e) (w 0x5fc5588e1b0165 0x3d845088e33023e 0x37dc74581cf0076 0x30944e984af142a))) (q (q (w 0x2ddc6098c690b0a 0x5fe1cb8825079a 0x30947a483cd0985 0x161459c4397879a) (w 0xdb435444c3879a 0x16141cb84c291ef 0x1e34324417f82fe 0x2fb42fa854d16e2)) (q (w 0x21444268e570972 0x327442a88491082 0x274c3bd87ad0ee6 0x11e464983cd0d76) (w 0x14dc266850f0b42 0x5fc305858516ee 0x2d3c6094397904a 0x130e5f785d30e06))))) (q (q (q (q (w 0x205a3c6c2d107d5 0x113421681770232 0x2f6c48d8539034a 0x34940d44177835a) (w 0x6b40e581cd02ee 0x5fc1cb84c318d2 0x31340e14177904a 0x2e9c6f4841b1c96)) (q (w 0x19242d982c505a2 0x17d467d87ad1612 0x3d2434986bb1446 0x2b040dd887510e2) (w 0x2ec479784eb0076 0x167c0d683cd02ee 0xe1c2618b770822 0x5de412817f072e))) (q (q (w 0x5fe54d8cd11271 0x2fb41cbc1c510a1 0xf342c284c39686 0x1182412c1770a7a) (w 0x28462c28895099a 0x5fc5a1898d186d 0x14f46114a9b8a7a 0x26345f6893c9597)) (q (w 0xf342c2853d1596 0x5de412859f02ee 0xfc2412ca831bd1 0x12e47964acb8522) (w 0x198a59cc5ad0b56 0x2e5e20284030d1e 0x6f441a417782ee 0x28ca5b9cb731026)))) (q (q (q (w 0x383a5edcb270fb2 0x26142284c1387a2 0x20c5fe4c238a42 0xc2c1358858986f) (w 0x32366058c8c9923 0x32461d38c910749 0x225264dc2291941 0x23ac64ecb431f1e)) (q (w 0x32ee1158b26995f 0x314402f814703d1 0x2ef442f4ccb939a 0x50c5574bbd8376) (w 0x336e12a83a899a3 0x27e267ac4b9129d 0x8a42f849f98862 0x7a41d14d058862))) (q (q (w 0x302c64689fb028e 0x12ac2318cf4991b 0x32ec6654cf5895a 0x34c61688c4a9a2b) (w 0x34fa6adc1430355 0x9d40f44d6f8286 0xfce7d883f29aeb 0x34d228ac50f0a29)) (q (w 0x366e1f682c5075a 0x29c26d8c3651c3e 0x2c926e0c499091a 0x146c7104b2586ca) (w 0x6dc3a6450f8a1e 0x252410788d68a37 0x72c1b18eaa9b8b 0x235c61b88709baf)))))))) (q (q (q (q (q (q (w 0x7146574c379292 0x167c1f04caf93c2 0xfcc2668caf107e 0x239c2c288f1112a) (w 0x5dc47189e111d6 0x154c3988eb087c3 0x1e1416b82db0a9a 0x17d45b38c4b1326)) (q (w 0x21fc2c2847911da 0x71447888dd11ca 0x5dc60b88e9107e 0x32be28a85a087e7) (w 0xd944f083e107e6 0xfce0bb88f1118a 0xfb4790832b0779 0xb5c16d87311306))) (q (q (w 0x2d9c62587850efa 0x23a45de88ed0bea 0x239443f858516ee 0x23141b289e107c2) (w 0xfcc0b5817711e2 0x5fe0bf892687c3 0x21d21f9ca2d17b1 0x28b642a89531732)) (q (w 0x22542668b910985 0x2e44755894e9723 0x95465c4b9186ca 0x1cc43cf85b31b62) (w 0x133434f87e50cc6 0x326c3d54b99912a 0xb1416e8b8b1012 0x2d9c3c2873107e2)))) (q (q (q (w 0x1a3c4ed8b99129e 0x16145c880010d2e 0x310c4bf4b9986ca 0x36c62c287e10eda) (w 0x36c46fbc1c5109d 0x2e665cc8db1835a 0x255c25c81c51849 0x326c6784e0590aa)) (q (w 0xb745c588011a4a 0xfc434b89db058a 0x3aac3c288b50e62 0x24b425c81c50b5e) (w 0x38141b28b99108e 0x21424edc3e10b0a 0x1db425c8f4916a2 0x1aa25a8c7e1184a))) (q (q (w 0xfb416b82db0772 0x1e43988e3507e2 0x2d9c5fd87130f0a 0x21bc4a7812b0972) (w 0x2d4444d8937109e 0x24140ec8a2d06ca 0x27f474181988e27 0x2d463983010246)) (q (w 0x326c13a870503d2 0xee44008d350d52 0xb7416b82db075a 0x1c641f883ed058a) (w 0x22d43c28731137a 0x24b41b28eab16ce 0x2234423893110ce 0x1c4c0ec864b124a))))) (q (q (q (q (w 0xf840bb858513b6 0x1c1661388d68603 0xc04482c83d038a 0x153439a43018b0a) (w 0x16b4040807b0176 0xacc4fe834b0bf6 0x263c3878b25142a 0xfc4394872b0e5e)) (q (w 0x20222fdc365041e 0x265416e882d1f8e 0x2e4425c8c4b0002 0x251c4a785f506ca) (w 0x1c4e3898c9d12a6 0xee42a9854d1e25 0x1cc44c183ed0d16 0x1e143be82d705b6))) (q (q (w 0x17d41b28b671896 0x211c4988929125a 0x36c40ec47138e26 0x168423c87131926) (w 0x161418087cf1796 0x15b2180c585120a 0x29dc3b589f318be 0x118c25c8b670ef6)) (q (w 0x35606a83008e27 0xc0641a81c10fdd 0x10d40168cc90935 0x14f4261449b8a72) (w 0x17ec1628b010936 0x24ec44f89091292 0x126e23c858512ae 0x21d22fdc3651d55)))) (q (q (q (w 0x1c47b48b611e52 0x2b343c28a3d0566 0x17ec6fe8eab16ce 0x31842c2849b05a2) (w 0x235c2fa8d308937 0x126c46d876b91a6 0x1df66cd83f08937 0x204224dc5850935)) (q (w 0x7a40e28ef31ab2 0xe5c528801b1bae 0x161424d81ad03b2 0x189c13d8dc10002) (w 0x305c28a85a1091a 0x126e1f080d50d26 0x126c4c88dc1195d 0x2fda06ac3e101aa))) (q (q (w 0x24b44a788951536 0x255a24dc3651d56 0x3d6224dc49b184e 0x28444a745158b0a) (w 0x20262c285fb125a 0xba42dd8ad51405 0x52c35683a90f12 0x1de420d804104f6)) (q (w 0x13cc2af8c810a72 0x3e40798461105e 0x21c410783f301da 0x17ec44f89091292) (w 0x182c325858506ca 0x2d9c0418a5a8753 0x255c6fe887505a2 0xfcc1d4876a87e7)))))) (q (q (q (q (q (w 0x2afc2af85328753 0x14ce2c281bb1e5e 0x300a2fdc1bb10e9 0x1dae64689f908a6) (w 0x10ac3b5849b0001 0x167c2c2817f17de 0x1c143498b4f078e 0x126e06a83e10b0a)) (q (w 0x3234000880907e5 0x2fbc28a8cd11902 0x167c1e3849b02fe 0xfce2c283e101aa) (w 0xfcc466889511a9 0x16143e78663099a 0x33821f9c49b0d1e 0x50c6ad83a50cc2))) (q (q (w 0x2fbc53880010752 0x30345e18cfb08e6 0x167c2c2849b07e6 0x1a4c06a83e1078e) (w 0x5fc2998bee8753 0x16742cf8585169e 0xf840d68e370d26 0x2afa0bfc0d50752)) (q (w 0x1f3c33184cd0376 0x2b040e143f38b0a 0x3cbc2af8c810076 0xfcc6068bc317de) (w 0x6b471b8bb102fe 0xf1c2cf868f0752 0x29c20bfc0d507c2 0x167c605869308e6)))) (q (q (q (w 0x35bc64643a9878e 0xf1c0bf8991149a 0x21ba06ac3e101aa 0x1264311417f9b06) (w 0xf865e585a1091a 0xfce0d28d6b0355 0x20fc0e2871311d9 0x5dc47588e30b0a)) (q (w 0x2fcc60c80548933 0x3aac41288e88937 0x112440e8373132a 0x12e424d855f08a6) (w 0x12645f78bbd11da 0x5dc2c288e711e2 0x17c4e6449981aa 0x32ec228449b98a2))) (q (q (w 0x1ed471087cf09e6 0x148434b868f14ae 0x114606a84990622 0x2a1c6f482051941) (w 0x2a9c16282d10bc2 0x1dec3bf8c4b12da 0x7144748b670bea 0x305c47680550b66)) (q (w 0x3542c2883f07c2 0xf860bb88f108a2 0x23b41b985f51325 0x320429e881d1f62) (w 0x2ddc02a88e917e6 0x16141f0859f17de 0x23c4473845101aa 0x158c5ed417782ee))))) (q (q (q (w 0xdec0048a3287c3 0x37041f08ee906aa 0x318460b85a1082a 0x1144771850f0622) (w 0x21c21f0c0d502ee 0x2c044ea886d1eea 0x14f40548bb11a32 0x2f6c70d802b005e)) (q (w 0x9545458001164e 0x50c0b98179138e 0x314466589cd0246 0xf841e383a91a2a) (w 0x35422881771dc6 0x2aac18040d5972e 0x5de76289d282e7 0x1d40bcc2bf0001))) (w 0x30180e2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677450286),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,12215115830),(31,109412682498185),(33,1058448728715903115),(39,1094503917571096746),(40,118209916428351),(42,15436537990),(54,8486321992267675230262),(59,30789479956497),(66,102816485359786),(78,842260551895662712),(79,279804675381590999284989558813),(91,8486326506313602703392),(95,282270278373146871828672757766),(97,916177787583101432530488442964),(98,282280555275775397087943393303),(100,86871887847452),(106,133605495619799),(108,7859258829188887683219),(111,8929260079450915225734),(112,65289816399338940839116936),(117,12550275105),(130,297137347494716228791800496162),(131,212523165492200682788326650029407069528578917757329434),(142,905332938857717908),(146,123615100178952994481725446),(147,235852828213280),(157,122407096840672632358789126),(158,8670987648018593210506),(176,203417369329699),(177,981886983952629915),(178,878304192523108507),(183,8670811988390866796691),(184,6457108099756705939488),(185,86871888756769),(187,3357586662186302021646),(188,792727002435534894),(191,1053962170175938590),(201,4169432583403485921312),(207,4908875494824631283617992176525458),(208,824191721117523994),(215,10551785325185745502233),(223,85772108431393),(225,711649014735487009),(236,10604478497),(238,80273610948643),(241,111829881547431942942285874),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(247,14905419600110310195234),(248,873791246241448070),(249,873793445264703622),(250,873797843311214726),(257,107214464712872),(266,10846928735012546469894),(267,10847144907794660253702),(268,10847144912192706764806),(278,1094501713648107550),(279,1035923583082487942),(280,1035927981128999046),(306,10994520702001000833034),(307,581900129672843494267743715462),(308,10994736881380184383498),(311,8412557571358463312011),(313,289712427268387664956875931682),(318,837765199746654346),(319,8633918497494601515146),(320,1053944578930204810),(325,12214255649),(328,12215058489),(329,1026919682966642856),(331,321263112565330333312722423503567937839244),(332,10603716638),(342,6899798441129537486876),(343,569499570421400909895048871964),(356,3691380761),(358,463924642387050534),(364,11806461176816637050897),(367,2271877479334687806636249575604240),(378,93694038682141518159069203),(382,120410617364555),(383,11289920813158069854226),(384,792726997066457103),(395,950361788171845811),(396,1089971177462849682),(397,1089973376486105234),(403,121510732693532),(404,2454453846526764071801098437378080),(406,126034796609696959604080660),(408,842260002139848737),(409,16616688715104353277841031299877453839),(410,1094498968963571893),(425,58639802157838136153030790),(427,599233407466489758337000063122),(436,4243233078742872473638),(442,10671472673),(443,36269877760486248263516184),(446,810743601982406719),(448,819754099772031039),(449,1441182670238515217),(456,1414163272303001642),(457,1414163272303001626),(458,1414163272302936090),(459,10469900321),(478,247606446115881701997610811420),(490,963872585039945786),(491,7305734908138730094727),(492,10551947470165694996494),(505,788217356434489496),(515,14499591248083033849922),(532,12027736550504451858438),(535,14362542169),(537,117661167575174),(538,126457260597382),(549,133605830877365),(560,1026942225505468620),(562,986391685037899935),(564,12175328519691929477130),(569,119860459298954),(570,128656552321162),(571,128657491845258),(578,1860105407788875790),(580,12323393402579375038544),(583,129207784546474),(589,1094478076094898315),(601,711652312129151006),(609,85768081702974),(612,1712272),(613,1053944579802652841),(615,2028466291749516060052333485178886),(617,7017998479299053705291418459914246),(621,19109680895795185690677187267669344262),(623,14942268070955837972498),(624,34458149440711615975153682),(625,12470512453668838203410),(629,126454441230369),(635,8966135553199758000274),(636,1089988771796639890),(637,1089990970819895442),(638,8486470648443270488198),(644,121510666264714),(646,58639839069354977142194310),(648,96768768655375),(653,1288063580369010705),(655,1094492921246490777),(657,579414578187675272742492520582),(680,36574175471422336863240230),(684,1044962121572728967),(685,2434136767347830231678982132613144),(688,14564376781),(693,111829881506892948152139803),(699,716157562768982109),(704,66195846712790655993757830),(714,8412710713539151020189),(724,116010826260627),(731,194620672491619),(732,194621209362531),(733,194621209395299),(735,68613440138143526198296711),(736,16242229475),(737,16242262243),(748,123615100291544634567647238),(750,8080642278820653785222),(753,133605830647955),(754,10201727009),(758,1040455769877454919),(765,10604183585),(766,13208413748962376736809),(769,13282160193960348811304),(770,13282196222757367775272),(771,891425031574052344718489354278),(772,15638003880),(776,842260551895662625),(783,15906463915),(792,197369921093702),(793,1639371844329504812),(796,71032730754029767500349595),(806,3813882065300745560858799776979027927192846367),(807,1753174),(808,247616118703174372530829410332),(820,12416393279),(826,1675403390463148084),(827,1675405039931916340),(830,134706416484532),(838,1040455771018829990),(844,118761685475475),(847,3539006),(848,14351864145614343323654),(849,8633913992245169733770),(850,14499438098204019736582),(851,14647012050793696149510),(852,14315123789751604543522),(853,2312442300355490579888528234397714),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,3449143),(858,34155991687202664580775968),(859,3514655),(860,3547451),(861,3383358),(862,100066027626524),(863,3514641),(864,14315123789751940145186),(865,153825742750172195953045889649568328777762),(867,3449113),(868,1914089222441812010),(870,3416349),(871,3514653),(872,1441184319908610073),(873,3383583),(876,702641815480746017),(877,783706608773414958),(878,2351166),(879,14499591230488700059682),(880,2150183021712667094620374800023562),(881,14794739135668052885538),(882,3187043),(883,3187015),(884,14905419600110645796898),(885,3186983),(888,1040455770481934478),(889,247605539200129040543652315146),(890,500915750973232424705161973518060919259202),(893,13355960682153648021546),(894,2482238),(896,279805883901564223847603159054),(897,15369224225),(900,100617259786279),(901,1040432681274720431),(902,14647165200672710262850),(903,3383607),(904,3039543),(906,8080520683829738029195),(908,3547447),(909,963869287847886934),(910,3383611),(911,32989308665882),(912,27808651491857247890653210),(913,13208332681418425950255),(914,247606446115877198397983440924),(915,80273610948675),(920,3547457),(921,127005875388551),(922,2028448957264014187361744988487686),(923,3318099),(924,14942313105852063088706),(925,80273610948709),(926,15052993570294320398402),(927,711649014735487006),(929,1035908187906162790),(930,15053002578592818323462),(931,55497419007053436558229601451265015874),(933,522480785270915134),(934,10551816850933027127313),(936,414381199000584218),(937,3481935),(938,3514703),(940,1058466873409495179),(941,1089951383434608754),(943,3383639),(944,3449175),(945,96768768655499),(946,3514711),(948,129206173704365),(950,3416411),(953,3514715),(954,62871706699349633019265160),(956,80273610948720),(958,792340264944765192415224463392),(960,6789108968389117878408),(961,702641815480746012),(963,80273610948728),(966,11806425148020893351983),(967,120406858768467),(968,12322906983029065572432),(969,2940990),(970,2271889873848535090615370251567138),(973,3383659),(974,3416427),(975,3481963),(976,2974031),(979,68915671633582329186009230),(980,33853944681719847509622818),(981,1053922586415644778),(983,4464634540574997348384),(984,14497275975),(985,1040456873416392902),(986,1099011914909311159),(988,3383667),(989,34760565381070958495154214),(990,3449203),(996,1040432129035550854),(998,50583441113150),(999,15705358563),(1003,16443400371),(1004,118761685573767),(1005,396350854149652497),(1006,1040455773099180175),(1007,986403780672577695),(1008,3407934),(1009,1089990971020664967),(1010,3473470),(1011,2809918),(1012,27506272499037495259283487),(1017,792729752825061391),(1018,87421510361227),(1023,3367551376800435427685103380448792050972033058),(1026,810742502202146832),(1034,1094498968694874259),(1035,684627416971264024),(1036,95667712679960),(1040,2028404386284037923462673126735878),(1041,4624869758730649340069411061637257),(1043,70729060353993773749002378),(1052,126455515504777),(1068,1026919683100868776),(1069,1053963273782313099),(1072,7969952822572371615880),(1083,1058470170803527855),(1084,14093852761),(1086,55012028466717430552936502),(1088,837749804301860922),(1090,1558304301049856026),(1091,11806195462790361382941),(1092,990912328840241299),(1093,14315123807345938333762),(1095,981864992377716826),(1097,2842686),(1098,481935743771099198),(1100,2454431560583041301546289728946210),(1102,69521352181640137924665478),(1104,9003105611335123452051),(1106,127008761389254),(1108,58639839069354975732777094),(1109,102816485294234),(1110,1630361895557636173),(1115,101167351849095),(1125,828762948562706567),(1136,963872582959571002),(1147,117270269065076169429549090),(1165,87421711687819),(1197,601708682971479263127449272524),(1198,990912328974688403),(1199,508955140162969632),(1200,183626025746502),(1201,183626495508550),(1202,120410617389210),(1203,196819561537571),(1204,1026942225639678146),(1205,79172891189297),(1206,3383655),(1207,2629919),(1208,18740564061031171126149145),(1209,126454038577241),(1210,34088887386144),(1211,1292567181942718496),(1212,10201464921),(1213,10551947470165694996502),(1214,1657386792527921199),(1215,1558304301117038618),(1216,102816283074587),(1217,3449209),(1218,73450176483814163774267526),(1219,3088753),(1220,36574286196931021798768688),(1221,1094503917638443206),(1222,8412692696941886718105),(1223,3383599),(1224,12215238719),(1227,193519952723999),(1228,96218677297201),(1229,157785824821280),(1230,396360752371597326),(1231,544999332492329016),(1232,819754099772031033),(1233,48383880839200),(1234,36574175471422335722242073),(1235,7896026205551489114135),(1236,3481959),(1237,1058472916629209118),(1238,4464634545523806371902),(1239,12282380345),(1240,32989308600346),(1241,1026940026280878283),(1242,1508768004556062768),(1243,508963937866727472),(1244,133603012305043),(1245,8966158066798841749651),(1246,3547423),(1247,32947139713123221101887532),(1248,269902968788123804504984715298),(1249,1058448728514674830),(1250,91277699689437103546294314),(1251,133603213639863),(1252,8523422685585540047020),(1253,586835264369383258416033947662),(1254,1094478076094898346),(1255,1441214006924009504),(1256,119857237327965),(1257,3506238),(1259,85769423659067),(1260,792347517355601882278124781600),(1262,8670739917045080899614),(1263,15839617219),(1264,12483739711),(1265,10551929453568162258958),(1266,34156139261155254525624352),(1267,761200153763561526),(1268,1040440377856114857),(1269,11142315338119512449038),(1270,12483674175),(1271,544983389036855328),(1272,7896044177063005339680),(1273,1504261105521393734),(1274,111225640025567413313937456),(1275,124523824041323385225347104),(1276,1044962121572802695),(1277,8965991420966902775942),(1278,1396182408629731366),(1279,14430118089),(1280,534855084408654759800486330503),(1282,2629947),(1283,1044962122311065775),(1284,102816283861146),(1285,1504264404861640778),(1286,963850593868234838),(1287,792729753027223687),(1289,1441184870067208224),(1290,3514721),(1291,2892097),(1292,2744623),(1293,707150362641645626),(1294,3357703778866424946714),(1295,3416379),(1296,6862904954082770862138),(1297,3440702),(1298,3481903),(1299,725166960912760856),(1300,14765744323),(1301,2810167),(1303,128104850071694),(1304,2547999),(1306,10588710351726105116694),(1307,819735405792378934),(1308,193521630511136),(1309,463901001410535438),(1310,3547439),(1311,3247018815225808371782),(1312,100617260572735),(1313,127005875388591),(1314,1026942225773822146),(1315,117659958714422),(1316,2892119),(1317,64987511261047826846703754),(1319,788217906391629963),(1320,102815075917971),(1321,133606032556210),(1322,16309330098),(1324,8523413682232025497734),(1326,1058466873409265803),(1327,120409073901710),(1328,120411020517523),(1329,873798942822842502),(1330,842260551895662682),(1331,8670811988390934077609),(1332,96217939001483),(1333,102816082550923),(1334,1761475),(1335,56523739179598271608832063),(1337,1094504467595583658),(1338,120407261962387),(1340,2892111),(1341,202317723697169),(1342,968389373974544398),(1343,24181246789656263671365646),(1344,121508719665298),(1345,1044962120432017583),(1346,1040432130981970062),(1348,1089973374874959933),(1350,15503745190),(1351,842260551895662704),(1352,968374534997622918),(1353,8633787858466026315806),(1354,8929278060856559296542),(1355,124807925784691),(1356,66196252509633430609363084),(1358,842269899086766219),(1359,118211795427475),(1360,279240771163570190),(1361,133603750527158),(1362,102816686727315),(1363,3481969),(1364,120409073991837),(1366,6494024117452704669832),(1367,87421711761561),(1368,12416630957),(1369,14497276099),(1370,87971601817747),(1371,65289669010057027776749704),(1372,544992735422562360),(1373,102816753819802),(1374,117570471193471488694116358),(1375,70730203939491268247666718),(1376,7969714102104837218440),(1377,2170465435547780508135207559380998),(1378,13872496542212319518776),(1379,3416435),(1380,91277847263391892178780174),(1381,11806735945873339318304),(1382,10201014327),(1383,119856431841313),(1384,121508585685146),(1385,990912328639144095),(1387,129207784136843),(1388,129207784038539),(1389,11806461176817576706080),(1390,13872496541113814548536),(1391,34155991606134572216221713),(1392,1657386792259026961),(1393,8412701701392228221122),(1394,990912328639144083),(1395,103915594293390),(1396,96218677321870),(1397,11585073225236054728730),(1398,13355929156955450859567),(1399,1103514963975757970),(1400,788222854663643278),(1401,62476170255737572827444203485907001378),(1402,481918149437308975),(1403,14698438810),(1404,11437373169657520209951),(1405,102264782659642),(1406,986391685037965469),(1407,11678122033),(1408,9664077871),(1409,4464621029224211488785),(1410,463043982848657011876903919646),(1411,1094495120404078731),(1412,3449191),(1413,118211594215559),(1414,66195846802871445708161179),(1415,1026942225505468625),(1416,14430126281),(1417,120410617782426),(1418,120407194755214),(1419,99517681959056),(1420,968374535937318975),(1421,12416557208),(1422,1058442130840871051),(1423,1914089222441615402),(1424,1035928531555958918),(1425,69519986919886462005698694),(1426,127248408177052279909048358),(1427,133603213631654),(1428,1094477526070542490),(1429,119311374540934),(1430,1585329197147226129),(1431,133605361385687),(1432,129207314784410),(1433,8412683683694915371161),(1434,128652524994593),(1435,18112759891526742782501742838389424141),(1436,193524247789656),(1437,119857371365409),(1438,1094498968359362743),(1439,1441182120080048145),(1440,101167352160403),(1441,50583440965664),(1442,10551929453568162258970),(1443,1058470171944280203),(1444,247615514018863101733507317766),(1445,128653464518689),(1446,22367710486281730232893454),(1449,26599319789814406535397390),(1450,846779546229530781),(1451,10551803340134145040406),(1452,87421711687822),(1453,6457072074813548388382),(1454,1094501167717834886),(1455,129207784661197),(1457,202317723697199),(1458,1089975025887764626),(1459,193521630543904),(1460,396360752640344096),(1461,67962582269071984779177599206112337934),(1462,26296202859679909463449626),(1463,981871590655082529),(1464,202317723697256),(1465,86871888822305),(1466,193522167259168),(1468,788223404620783751),(1469,396364600662540310),(1470,3357586677029776121878),(1471,100616656593031),(1472,31133049948863736691679246),(1473,2028456387322249135360833805762570),(1474,73146911988722182323912850),(1475,10671570977),(1476,396364600662482975),(1478,56523739179598270736416831),(1479,32438948806682),(1481,279253966913945622),(1482,4464503913093844582425),(1485,109413756493959),(1486,62128313057312),(1487,7932924197847889485967),(1488,1697891148406128672),(1489,1540287703315832914),(1490,9003105606939157643476),(1491,13208413754460270772294),(1492,100617193595046),(1493,1040455771153162409),(1494,127005942538375),(1495,36271648796553706417479720),(1496,10604380193),(1497,34088618950688),(1498,12507189738243388162054),(1499,810743601982406702),(1500,279240771163602966),(1501,128653061865505),(1503,10738720783),(1504,61357154588843860138606609),(1506,120960976576539),(1507,127008023134343),(1508,846824135369770947384649113646),(1509,133605831139541),(1510,56523739197617068433260607),(1511,34088887451680),(1512,100957333674372041076719688),(1513,7158129430352400441490),(1514,2028466291749552949036331521163270),(1515,247615514129584100224161562642),(1516,10551816859179431485462),(1518,87971601719431),(1519,8929066404872709161106),(1520,120960976511003),(1521,14497275987),(1522,3039579),(1523,118211594018951),(1524,901329760518984575619112189995),(1525,1441185969646010393),(1526,62128581705790),(1527,1026942224498704541),(1528,1666456664415027250),(1529,118761685852295),(1530,133605830860978),(1532,118761684885575),(1534,3800308532600788828174),(1535,10551816859179431485466),(1536,183624683593798),(1537,127008090284167),(1538,1094504467595583690),(1539,1012735900393173226457181380626),(1540,133605830910133),(1541,846779546028187787),(1542,1058449279075721355),(1543,1062978719373934731),(1544,101167351947411),(1545,1441214007192444960),(1546,1058466873409249419),(1548,127008090284233),(1549,120960977158219),(1550,73148646149317537614151818),(1551,1094477526137757862),(1552,6973711534709032681518),(1553,73450176483814163774324870),(1554,50582904094752),(1556,13651113095329265180691),(1557,87971601793039),(1558,8560329705972183711912),(1559,1089973376687325330),(1560,1089998115900416135),(1561,1441253589745270816),(1562,7932924198398517813393),(1563,69519949954314325759221802),(1564,1094495670428213395),(1565,8929070911221921120426),(1566,13577844094016550699079),(1567,102816619479187),(1568,7969817691493806317713),(1569,10738720795),(1570,4243215057748501389374),(1571,1094498968963309715),(1572,109411734719749163661615131),(1574,8412683683694915035271),(1575,8412701700842472407194),(1576,1094478076094898330),(1577,53199119357155448965939336),(1578,163425616307353245215308726278),(1579,34759975017706602023329818),(1580,8412701696994047139994),(1581,1062970472500002995),(1582,129207784399021),(1585,15089945614031377539106),(1586,8929066404873044705419),(1587,127006881923177),(1588,133605160050835),(1589,86441553801713007995387935),(1590,851282596369686674),(1591,1094477525197996179),(1592,1338782651207984607975840436797446),(1593,1094478076094660755),(1594,14630469713),(1595,508966138500808736),(1596,13208332681419164295238),(1597,1585352836915658780),(1598,1089990971155439762),(1599,12766200861174635659290),(1600,8412683683695116361863),(1601,4464621020978277187616),(1602,12618090910408166268950),(1603,716158662683549838),(1604,12618090910408166268998),(1605,1094503917571219669),(1606,73449401725068867697614982),(1607,1504313883556110423),(1608,73450656103665879947215002),(1609,119857237147681),(1610,1094495670428459155),(1611,4026990623),(1612,15638143153),(1613,1040428282691068039),(1615,963865983741968409),(1617,8966176092744169619654),(1618,1058448728716075162),(1619,121501940957216),(1620,12214476854),(1621,1058449279075868826),(1622,819703514854244384),(1624,6973711533054328791094),(1625,120960977551507),(1626,1044962122311000233),(1627,66196437098682903925309578),(1628,1630361895557619754),(1630,8670987648019666911370),(1631,1612345298024849446),(1632,4169360518110651875359),(1633,8117409653533988520083),(1634,3506207),(1635,8117414157133615882380),(1636,118761685377159),(1637,73449401725068868234485894),(1638,1040428282691272873),(1639,103366643761299),(1640,102815008792729),(1641,96218677100583),(1642,8412701701392093954202),(1643,8523422703179806687386),(1644,68916852360329179038236826),(1645,846779546229489707),(1646,788217906391629969),(1647,8966135548799832473746),(1648,126458267320463),(1649,126458267320454),(1650,1035948325248065670),(1651,1094498968963571890),(1652,16616688737389691836617105506075492358),(1653,73450582456316567458594962),(1654,279255615711477789),(1655,127005942538415),(1656,7158124910807975280774),(1657,1040450824424702118),(1658,1504330924509675534),(1659,1666447868322136114),(1660,73148498426729119146459279),(1661,1062978719844090060),(1662,1878064824006098994),(1663,279249568330498086),(1664,11437499272096421175334),(1665,7464508634273745836448484766392424),(1666,1040455773166362759),(1667,127008760782983),(1668,8670987630975357599883),(1669,1878064273109434418),(1670,202317723664401),(1671,120410080518298),(1672,120410080534685),(1673,1089992620221554834),(1675,13651113095330943262770),(1677,1504258906229702670),(1678,25840670990358),(1679,837756402579406875),(1680,183626025746446),(1681,8929061901823173083271),(1682,788217355763310608),(1683,986391134678106271),(1684,96218006151303),(1685,8412526042313250930856),(1686,85772108242972),(1687,711653962940539014),(1689,2292159898610742275262896285294626),(1690,7158183480145401471146),(1691,129758144512139),(1692,810742502202261534),(1693,100617260753031),(1694,851276548451590279),(1695,96217939001479),(1696,119856968712281),(1697,1040418382992457758),(1698,13577839586018541125680),(1699,842269349196808334),(1700,1040455773099180166),(1701,824250002012627091),(1702,127007083249801),(1703,1094503917571063974),(1704,1094503917638443174),(1705,102816753819818),(1706,1099011911687823507),(1707,101716571013289),(1708,87421443252359),(1710,13577348635934797389872),(1711,11437499272096421175318),(1712,8929066404873380405418),(1713,995415378779332754),(1714,1053962723422060682),(1715,6899906538517589876878),(1716,8634062633022300250250),(1718,6420183094663736017030),(1719,842269348257308807),(1720,129207784300717),(1721,8080642281020750913695),(1722,7158178969948368552070),(1723,824254950485901447),(1724,7969898751338826858641),(1725,12064621012759039246370),(1726,481935193276923918),(1727,7490215850328657715346),(1728,50583440908313),(1730,15638143144),(1731,15638143161),(1732,13355929156955920621615),(1733,1094503917571219657),(1734,62127373598782),(1735,71032915316044996990574763),(1736,13208386729564038815782),(1737,153825742750172195952898288667683769876514),(1738,12416557119),(1739,85771571306524),(1740,96768767614991),(1742,133602945056915),(1743,7158129430351393734795),(1744,127008760987814),(1745,828762947488833683),(1746,720663362090942603),(1747,788217906391654539),(1748,981870490338173009),(1749,8707921672960638042284),(1750,127558851551271),(1751,7158165463547801387146),(1753,8375664084311025746090),(1754,1089997561312190569),(1755,1053968764226060393),(1756,4624869764775942602002249773301894),(1757,98967590600824),(1758,878282200948195414),(1759,1597526),(1761,968374537145278527),(1762,1035927977369919527),(1763,13651113095330339184727),(1764,124806650757288),(1765,8412557571359201657000),(1766,1026919682631073959),(1767,65893947393870761792094364),(1768,13872496542763753201720),(1769,8670843516337842946223),(1770,1099011914909573335),(1772,990912328102273181),(1773,2069053383298060412922936460328966),(1774,8670811983992216232071),(1775,68915671629080378624761991),(1776,102816485359770),(1777,40686628356110),(1778,846779546028318867),(1779,1026919682631098536),(1780,12483674158),(1781,981870484633411611),(1782,8486484121854260568154),(1783,963870386016215063),(1784,8043483057952845250653),(1785,711654509138894875),(1786,6862891406993494630427),(1787,128653330300961),(1788,1035926881885814886),(1789,24181246789665060838260750),(1790,1035927977906790439),(1791,1094500068475199642),(1792,1094495120404390089),(1793,1504242962169978911),(1795,11437373169657520111647),(1797,8966176069101918019757),(1798,747675612596985927),(1801,1294399),(1802,10603716655),(1803,100953940049925980071526414),(1804,747786514375139103323181146126),(1805,101716705263788),(1806,62870562861605474578579596),(1807,66524144861216),(1809,118761685672083),(1810,6936696433977169379421),(1811,1950125162796302374),(1812,1441218405373280281),(1816,6287982784922623065658916853694479),(1817,96218006151313),(1818,117570471175457090184601610),(1819,102815075917981),(1821,2292159898610926742703633380810786),(1822,409871550716837917),(1824,112443752355270242096021554),(1825,10884029392041627942946),(1826,11437526291494759424041),(1827,102816485187731),(1828,127008761110703),(1829,1058442681200550027),(1830,4464621029224211546137),(1831,10847144907794660253719),(1832,279240771163602961),(1833,409871550515511325),(1834,16616688732437931716369072554770653190),(1835,193522167414857),(1836,1855517135364096048),(1837,503637843795665278203456558679590902759458),(1838,549957784193497929607120731413282958934050),(1841,11585037196439035723823),(1844,4464621016580230610976),(1846,113652751966364216383176756),(1847,193528878473248),(1848,481939041164967978),(1849,4243233078743140909098),(1851,3383355),(1853,100066027577372),(1854,11806461172968749006865),(1855,193522100305952),(1856,792724803412279342),(1857,34088149114895),(1858,13208332681419566800943),(1859,134155184078957),(1860,117269494108169190139822114),(1861,1179729),(1862,788225053955334286),(1863,819741997224288271),(1865,10551929449170115747865),(1866,824254950418817166),(1867,508940846780244000),(1868,564566551012904980684949651611),(1869,85765195685916),(1870,15369650290),(1872,1089950282311655439),(1873,100065222270992),(1874,8560329699376321839238),(1875,783706608773414975),(1876,8043492070650799079567),(1878,65889888668765151050661916),(1879,15052993575241854238749),(1882,206716307021912),(1887,12282282041),(1888,792372905793811860984156127246),(1889,819741997626818590),(1891,15571148995),(1892,409869901449396250),(1893,846779545893945483),(1894,8117346603139205382289),(1895,981871590655615111),(1898,6863008500583537827867),(1899,66498483964537087903039633),(1900,6789217058629136621704),(1903,1053944579064004651),(1905,1094503914618151085),(1906,118477903405421912725274630),(1910,544997681010171936),(1912,517946946456313882),(1913,10470162465),(1914,13208413754460270772311),(1915,8634098644228005576842),(1916,1693419987324821559),(1918,6973711525362110013470),(1919,34088887386129),(1921,810742502202245148),(1923,716158662683533451),(1926,98967590600816),(1927,111829881506892948957519927),(1928,34088820277277),(1930,33853022344527157685223464),(1931,65288709684773108353015944),(1933,1558304301049438237),(1934,104580717310647218387501087),(1935,108203104088588605979025455),(1936,13872987473606244515896),(1937,1053944575439527979),(1938,1053944574902657067),(1939,837756396002205711),(1942,10201464865),(1943,10604445729),(1944,126451354099783),(1946,684626316318416912),(1947,1035911484024758359),(1948,702645110928244798),(1949,846779545692659869),(1950,119310770569368),(1951,16241279057),(1952,133050571571281),(1954,4464621029226359275576),(1956,10603864094),(1957,4243161012903638188054),(1958,8080381054647694049400),(1959,1035937327380496551),(1960,4464621029225822404656),(1962,86446239585456102966550550),(1964,83569058234400),(1965,117657945636953),(1966,986376289995858059),(1967,8523269561548874596490),(1969,1094495120403849351),(1970,69520097474238018390523960),(1971,87971601817739),(1972,79172890648591),(1973,32438814507037),(1974,1099011915513651410),(1975,183623408033806),(1976,73148092724462484783751307),(1977,981870490338172944),(1979,968375087236645023),(1981,134156727894211),(1982,1035947767103152199),(1983,12322934004626560786446),(1984,7158178974346951868550),(1986,7932942225442484772927),(1988,1094495670428688586),(1989,11584825526706189361181),(1990,3357586677029776121873),(1993,108203325485551235583762519),(1994,963869287847886937),(1995,14362214489),(1996,117660227149882),(1997,119854821253149),(2001,1504264404861640718),(2005,11142342361366476963878),(2007,788217355763310625),(2011,87421711761553),(2012,8486344547653704114310),(2015,11677859903),(2016,842260551761551505),(2019,96217938993297),(2021,1089987120784138406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21721d4c4051ef5 0x1c821f0cdef134e 0x10842974451825a 0x5960b28af68933) (w 0x143e2318e171239 0x14560cb897b1be9 0x412299c0730335 0x16863248647051e)) (q (w 0x1a3e2a785550e79 0x1c16231825f1bf5 0x2389ca170b61 0x304c1f6835d19de) (w 0x352413685c28e43 0x1dae1708c9b057a 0x1eb42d784870c8d 0x12aa25fc4bf0ef6))) (q (q (w 0x16242d7477f8106 0x131405147898962 0x20265f7818c8147 0x1aba412c1290331) (w 0x12e44cd40e581ca 0x8dc674482d97b2 0xac405c804b0046 0x28f40cd81990566)) (q (w 0x16ba482c325137a 0x1c27e497b94f2 0xe0e389838289fb 0x412389c1431f6d) (w 0x24141f74105847a 0x3b02482c73107e2 0x16c24c9c731147a 0x4fc3ad49958f0a)))) (q (q (q (w 0x3c1c6ac899b834a 0xd7c1d783ea934f 0x95c12e86ad03de 0xacc1588207041a) (w 0x27561e78731147a 0x276e04580870eb5 0x214c0e689a71019 0x21cc0e58831038a)) (q (w 0x1f324d3c1ad0376 0x25a409047cd8a8a 0x25a40594121830a 0x5540214a038232) (w 0x284624a86268087 0x367a516c36511b1 0x4340594a33801a 0x3962526c069030a))) (q (q (w 0x9dc5744a578d76 0x29c61e88e9694b7 0x267253bc25f171d 0xeb4743499d8972) (w 0x2a945358dae94f3 0x2f942b94a878cd2 0xc3c0f34a8b8cb2 0x2a6e1ac8355044a)) (q (w 0x9d46a38ae9001d 0xe661cc835a9557 0xd6256ac2251719 0x2d3e0a889c7033e) (w 0x32225a8c37906a9 0x135c2b94b618eca 0x2e2e2da895296ef 0x2e3600780091b71))))) (q (q (q (q (w 0xe525c8c2f711d9 0x23d25cbc28f050e 0xb543584b999566 0x116c0918b4c977b) (w 0x2d36514857b19aa 0x23125e1c15504dd 0x2f6e70c88e91476 0x14ba2b7c4d70add)) (q (w 0x29144444be589ae 0x145447148898832 0x264400045159eaa 0x188c2458cfa9323) (w 0x2fee2c285ae97ef 0x1ad24b8c1b512e1 0x9dc3be4c1785a2 0x2ecc55389f4984f))) (q (q (w 0xf1c1d149f58fca 0x9b61368e8c9897 0x317e10285b30bd5 0x12a2630c2d11765) (w 0x33f43f0450f8a1e 0x674252852e993b 0x2c7c3f2419d8ae6 0x3286482869e963f)) (q (w 0xb92657c0d70309 0x2cda172c1f903fa 0x28411f84450a0a 0x2cb438086470b5e) (w 0x1afc26284bf0146 0x263c3d686ff142a 0x16ba050c2d30566 0x2ec35540a3898a)))) (q (q (q (w 0xfb41a3834b0642 0xb6c16b87310e32 0x1e5211fcbb30d3e 0xd0430342d38476) (w 0x181e3aa89d2888b 0x2c7a355c0370069 0x135c44246bf88c6 0x1c0646688d50dff)) (q (w 0x219c43786ff10e5 0x1e560d689748dff 0x2c7e29f85430e79 0x8c23c8c6070f21) (w 0x33b259bc2c315d2 0x10845bd4cbb8382 0x33b61e689a299d3 0x29e01d80a71011))) (q (q (w 0x20262bd8d7f0af9 0x63c70981b1110d 0x89c112805499fb 0xf041e28f0c9a2b) (w 0x51c0a587789a33 0x356e68a83589a63 0xaf46ab829b1e19 0x35fe68a8d6b866e)) (q (w 0x14326c1cd5b04ea 0x1448582c300b2 0x143668a82751b06 0x2a6c68a83991afd) (w 0x2a2a1ccc50d1216 0x48c4a784630b6a 0x2a140d589c31292 0xba418787790126)))))) (q (q (q (q (q (w 0x119449684d70a1a 0x25547c2891f0732 0x34541ad8d15164e 0xe7c69f87788733) (w 0xe641ad850d061e 0xe9a1cccd151c26 0x1ca4369874d0246 0xaf46b582c507e2)) (q (w 0x21c40db835d0732 0x1e9c046880b0126 0x24f46ad83031a2a 0x1196286830f0ef2) (w 0x1954195847f0f51 0x16d41f686150c32 0x1ef4398879f05aa 0x1a7c3f28bb31292))) (q (q (w 0x372c68382331446 0x9dc135894f0b86 0x21c40db846504aa 0x1e9c04680931016) (w 0xe644aa893d113e 0xc3c3bc830305d2 0x2c9c6ad835d0a1a 0xdec78643999a2a)) (q (w 0xe641ad446586f2 0x384c3f043999a2a 0x2a2e1b288f08a1b 0x27626b5ce131765) (w 0x276670988e316de 0x21525b7c0cb0b05 0x4dc4764d7f8362 0xd944e74d83925a)))) (q (q (q (w 0x2e126cdc8d912b2 0x2e3a5c2c04304f6 0x28ac6af4d9f85ee 0x14bc27f84e29457) (w 0x39540cc4db18a5a 0x3e41af83610762 0x2a845d98975137a 0xebc3544db98d3e)) (q (w 0x37060ca8e350726 0x2ee45c98abd1d11 0x1a7c35c88211b82 0xd8403c807f1b83) (w 0xfbc1f88db90762 0xa626dcc6bb0e52 0x122c3ba4dd787ba 0x37662cd8dd88eeb))) (q (q (w 0x265a6bcc1d51af1 0x2bec51c4997942e 0x37be1e38f3a942f 0x60a6fac0cb1d51) (w 0xf1c5aa4dfb828e 0x3816041800096ab 0x38261e286370d39 0xc0e1bc830306a9)) (q (w 0x383e16282d11d01 0x38462ea85d30d39 0x14aa70bc4631ce1 0x288c3b08b430f1e) (w 0x2f962108be48f1f 0x24aa508c48b1421 0xf4464f4d179a2e 0xf444e94c9f9032))))) (q (q (q (q (w 0x388613b86249c33 0x12aa715c6dd07b1 0x11040824e2d897a 0x2aec6f34e2f8c8a) (w 0x3c42964e398486 0x2b5656a89c28a5b 0x2c9a71fc033164d 0x37245294e55805e)) (q (w 0x2ca414a8e3914a7 0x396619b82430622 0x7a40f684031679 0xd6c72c8c509cbf) (w 0x2c32628c31106aa 0x7f46b04e59873a 0x39860eb80b29ac3 0x16c2732c5450b59))) (q (q (w 0x103c66c4e678a8a 0x336625885ae881f 0x75a735c1591a7d 0x2b605780ad006e) (w 0x379a0ebc073101d 0xb447924a5394a6 0x39e64b281d89ceb 0x1a423ac06508e9)) (q (w 0x2bf61e38afc9d03 0x37a2156c1550559 0xde45a04c219842 0x37a60038fb89683) (w 0x3eda5ecc3df17b1 0x1c6724e87827e 0x28ce0088a3299cb 0x20924e2c3db1389)))) (q (q (q (w 0x144c24825879a 0x25c61e78970930b 0x209a640c40d1901 0xf344434827801a) (w 0x3a361e88faa910f 0x384a207c417081d 0xf347884a6f94de 0x2c8e0038b229d23)) (q (w 0x1c125bec3cd16f9 0x80c5c64705879a 0x1b860f086e08407 0xb4a5c6c3cd1975) (w 0x55438a42d38b92 0x2afe14c8abe8e2b 0x2932555c1551555 0xfec26d4a4d83aa))) (q (q (w 0x2e160068b8489b7 0x264a1e9c3d31209 0x71404f490587a2 0x264e13b82be813f) (w 0x2ff2208c4111901 0x2d3c7bb43db87b6 0x2ff60ae8f70969f 0x20b20cfc151033d)) (q (w 0x24455543df87be 0x2aae1e88c16905b 0x30da1abc45306ad 0x25dc0cc44539c2a) (w 0x305e0a28aae92ef 0x372261bc1450349 0x2172640c3c50782 0x3f424c4cbb86ca))))))) (q (q (q (q (q (q (w 0x11400f80be9c2b 0x2d147038af90772 0x26f438c83ed13c6 0x3a0c7034e978e62) (w 0x144616285109d3f 0x2452754c66d133d 0x143e28784ab1efa 0x15cc2b681231c49)) (q (w 0x3aae03a880a9c4b 0x3862758c6071efd 0xd8c5e74eb38d6e 0x58c029818c9d6f) (w 0xdcc478405382d2 0xf1c6464163903a 0x32d41268ccc9d73 0x3aee09b8884996b))) (q (q (w 0x3af627983150cd5 0x5a25d4c2411751 0x17423b4ec180b2 0x1c00680949d8b) (w 0x3b4636e8198812b 0x6e60dc84bb1849 0x76205fc31f017d 0x27d218fc1ad0312)) (q (w 0x32ec43a4ed385ba 0x2a2e54588c49db7 0x3b7646b836512ad 0x2ffa770cb9d12ad) (w 0x1fba5ffc9d30d6e 0x2b02773c87105ba 0xb744ba4ee9931a 0x299c1248c1e9dd7)))) (q (q (q (w 0x385c1164a678436 0x1e84256422d90ce 0x20c43847a19972 0x14e0298186983f) (w 0x160a70bc1d117b9 0x290a689c57f1a26 0x16cc2e0865905d2 0x3f44364eef8c96)) (q (w 0x12e44764efb91a6 0x11f41fc87469e03 0x3f45ab4f05894e 0x14a42108efa9e0f) (w 0x29245d1452b8a56 0x2bfc4ba4a499472 0x12c14186e095ff 0x41a784c3930722))) (q (q (w 0x2cbc3274107887e 0x34e221fc53d0a8a 0x2afa785c2e105c6 0x2634433886509ae) (w 0x21cc2c2859b0b3e 0x35c75c8cc30232 0xf1c6e9886b000e 0x3c2c0ec8b0510c6)) (q (w 0x7e40d68f2f0072 0x2c1614c86be957f 0x21ba661c2290585 0x35c6fd4b05960a) (w 0xef454a85fc9bf7 0x2c146d0862f10da 0x21c443488570b86 0x1f3a54ac87510de))))) (q (q (q (q (w 0x2a5460485b3045a 0x1aec4d4872907d6 0xd741bc885d0fca 0xe8c12a82b7022e) (w 0xb1418e83870532 0xcbc08b422d90ce 0x36c0b5814f045a 0x2aec08b422d9dfa)) (q (w 0x45a116c0db045a 0xe1c15289dd1aa6 0x218c43580a7045a 0x2ae2053c0db1dfa) (w 0x4642fa835d0a7a 0xdc64d886d022e 0x21c443a8e470e7e 0x29c06d8c0b0532))) (q (q (w 0xdc62940a79dfa 0x379439f822d811a 0x302c0538f0b1a72 0x3cbc55f81d91dfa) (w 0x26d468d40a7835a 0x1d5c25542998bea 0x235456d8952863b 0x24446c9895290d7)) (q (w 0x17d42fc85f7114e 0x26d632486470b92 0x12a24eec0511c25 0xce408c4a9588c6) (w 0x37d41d14339823e 0x37cc41f4abf874e 0x37ac4718adb8256 0x354e12f89b0960b)))) (q (q (q (w 0xc6c06580c70309 0x37ae76a88cc9b27 0x2c0440581b707a5 0x37ce44f893b1212) (w 0x37d643881b110a1 0x24a2723c2d10c8d 0x24c449589151f26 0x27744e3883e9dab)) (q (w 0x41c2d64efd879a 0x1dec50983ed0b5e 0x1b5436986cd0e52 0x26c2366c3b3079a) (w 0x3c4609686d58766 0x2d72789c1cd101d 0x36a44d14b5d800e 0x3c46744da99686))) (q (q (w 0x21540e8880e9e33 0x3cae1b988109e53 0x3cce20284010c51 0x3d0e6138f3b84ee) (w 0x18b47a3c43b0e79 0x16d43218507174e 0x85c7a285f51ba2 0x8c63186a90dd6)) (q (w 0x1c646808d5f075e 0x288c58489830d3e 0xb5c1e786bb0f5a 0x1ec1ed4f5385b6) (w 0x3dc17a4f5584ba 0x3d5e22189be85eb 0x210442488370141 0xc4c52140a190a2)))))) (q (q (q (q (q (w 0x3dc62de85e29ec3 0x14da346c68d1b41 0x14e2273c4e70aba 0x2faa7bac42b1b16) (w 0x20427bbc833159a 0x16d44744f79838a 0x1b446a4f7b91d6 0x3df612f89c480db)) (q (w 0x38e2739c4631ce5 0x9a27bfc3ab04e2 0x1f9c2974f838df2 0x3e3e4fd8ca49f0f) (w 0x18a27c8c5f51e3d 0x10624e5c6231396 0x268a645cc8b1b16 0x245a0e4c4bb0392))) (q (q (w 0x171c492893f1b8e 0xdcc64149178b9a 0xb447a884ea9b17 0x6ec4384dc78bf6) (w 0x348a6e3cdc71f3b 0xb745c64d23800e 0xde61bc8ed8971b 0xf2c0c682a30d39)) (q (w 0x64e16881928547 0x2cf427b80cd18a1 0xb446504b3d8622 0x6940ec4ca18106) (w 0x275434f4ed9835a 0x3e860d68a509f3f 0x2a827d2c4b910a1 0x35647bc4fa781fa)))) (q (q (q (w 0x3ea677981d90396 0x3bcc7d6c0870351 0x5e27d8c1ad03b2 0x1e0a0bcc2c505a2) (w 0x3e44104fb39806 0x20d410289fd0696 0x2a745278763107e 0xb5c00087ed1466)) (q (w 0xb1416882dd05b6 0x1cc438c81ad07d6 0x20f473d869f179e 0x10442a88411092) (w 0x293e0fc8b1687d7 0x20ec41681f91785 0xf4470986bd107e 0x25d258bc84b079a))) (q (q (w 0x1d8c02c82c51db2 0xfac02a8227150a 0x25d27dacb17000a 0x15476c82271c1e) (w 0x1402d805f07d6 0x15411843eb962e 0xfae1f58fb49f6f 0x13c34a8061074d)) (q (w 0x3ec45384a7394e6 0xfae58b83eb0002 0x3ed616883d11cd1 0x3ee625c88551f62) (w 0x20f442a8fb11c3d 0x3e242c488469f77 0x154c2c2873d0c9e 0x318c429854d0a8a))))) (q (q (q (q (w 0xebc7a989a3184a 0x5e441f884f00c6 0x1fb40448a9d1c96 0x3eec16282dd07ce) (w 0x20f435e8e7b0972 0x215442088371092 0x18e7dc883b07d6 0x89c3b182c51cd1)) (q (w 0x2c5c7d884b900aa 0x3ee441d800510aa 0x193a031c85100c6 0x267c29e85451c46) (w 0xfae331866b0cda 0x21143368545133d 0xfac06784f30cca 0xfae42a86bd1cf6))) (q (q (w 0x1af452083f31075 0x15144cf83d11c26 0x16a473d466390aa 0x6940644a4186ba) (w 0x178c33140c9835a 0x199433684f3108a 0xfaa331ca41019e 0xc4e331866b0626)) (q (w 0x2cf21f5cefd0d79 0x3bf441f883b1cd6 0xf341e88e130d7a 0x198e03183130f06) (w 0x1fb47958b031021 0xb0c14982e316fe 0x89442a884b0582 0x2c5e16e86b49607)))) (q (q (q (w 0x2341ae87ed1b2e 0x112c7d48b03116e 0x2154724884d0bea 0x214403183130f06) (w 0x17d458b4b038cc6 0x23442687ed1b2e 0x3ea442888551a0e 0x39ec7d286b4962f)) (q (w 0x215442885f51f52 0x8145928a229cd3 0x21542fa8e691c1e 0x39ec58b883d10a2) (w 0xc4c3c186631606 0x8a43784b2580c6 0x2c5c592884d1dfb 0x198c03183130f06))) (q (q (w 0x3bf2581cb031cf6 0x3e947da4b179a0e 0xc4c3c188551f52 0x198c581800100c6) (w 0x8ac346431390a2 0x17ac1288da08cc7 0x115c12986088d1b 0x7644cb83f088af)) (q (w 0x265e0d48e0f106a 0x265c03886070955 0x14f408883eb1cf6 0x106c01f85371376) (w 0x18c016878309e6 0x214422b85ef0972 0x211c22d8ae2807f 0x1f943a989f3094e)))))))) (q (q (q (q (q (q (q (w 0xf3c25c88431096 0xfc12789b9107a 0xb4226878309e6 0x16f42f7884f0836) (w 0x115c428831300c6 0x1ad475f8e68807f 0xa47d28fa91c1e 0x17d45ae83eb0f06)) (q (w 0x18c42a803f109a 0x179c7db403f90a2 0x9143c184f30a76 0xc4c031803f0056) (w 0xac1228fb6807f 0x1f2c4b68ef48223 0xfae42a8845049f 0x265e1ae83591cf5))) (q (q (w 0x21342fa83eb0d16 0xac01684570bde 0xb642a88450a8a 0xfae41d87931d09) (w 0xc4c2d9802d10a1 0x1a44667402d807e 0x95412f883f1142 0x213c031802d0f06)) (q (w 0x115c75247939076 0x20f2450c02d007e 0xf341e7883f164e 0x211475888509607) (w 0x2c0c450884d007e 0xfaa592c7ed00e2 0xc4c2d98b25011e 0x2284426803f108a)))) (q (q (q (w 0x1e0c6ce883d1606 0x3c621f5c063005a 0x2c960e988111a5a 0x1dc12582c11075) (w 0x6b459287ed007a 0x213442283eb0352 0x20f401f8b031142 0x18c01687831b3a)) (q (w 0xfc474f89e2807b 0xfae39889bd0e32 0x2c9642a8dd110a1 0x76459283eb0fa9) (w 0xfaa3eac835108a 0x1262064c8350192 0x133406680c90ece 0x18c01687830cce))) (q (q (w 0x19b4422883501fa 0x32601f884d0faa 0x1adc76c8cd50a29 0xc540678af90e2e) (w 0x3f406482e90196 0xf441a8d9d107a 0xfc42288431096 0xb43c18b031142)) (q (w 0x93c77c403d80c6 0x21342d988510bea 0x20f401f88450626 0x215401e8d4d00aa) (w 0x3b646d4403d805a 0x204406684f51f8e 0xba441a80f10cce 0x19b41a38e070696))))) (q (q (q (q (w 0x814511899f0d66 0xf3c01f88450a8a 0x21540888227107a 0x18c0168783007a) (w 0x28943c98faa807f 0x20ec1e887e510a2 0x81408885bd007e 0x39ea01ec313007a)) (q (w 0x1e0c01e835d1372 0x1e0a016c063005a 0xd7473d8bad1372 0x2343f6403d80c6) (w 0x3ed44fb883b05ba 0xfe42a8fa51f52 0x3bcc6cb8ed31905 0x193a064c8550fda))) (q (q (w 0x215429e854518d2 0x6940658d548223 0x320c33681ad03b2 0xfc3c18111133e) (w 0xfe03188550d76 0x1ad429c80331c1d 0x193c3c18fa51f52 0x215429e85450222)) (q (w 0x383c324424f80c6 0x2a9c2f082050972 0x1a2c3e587d112da 0x16cc42a85f5049e) (w 0x2152127c03f0626 0x6a40ec43139906 0xfc18983eb835a 0x4447d9864e807f)))) (q (q (q (w 0x215401f853d0a8a 0x93c426403f80c6 0xb447a8403f807e 0x12e44cb82251076) (w 0x39ec01e8055109a 0xf5a01ec855007e 0xab4628403f9c7e 0xf44709883b007e)) (q (w 0xb41e6883f0d7a 0x13cc4dd853a805b 0x2144016803c807f 0x384c6e186bc805b) (w 0x3267e380c8807b 0x2b6c1d78ec91a65 0x2ecc1d683a5107e 0x20ec0648835179e))) (q (q (w 0x2124520803d18c2 0x211c0668841106e 0x1e0c711885109e2 0x3e1441f403d80c6) (w 0x1ad41e686bd1c26 0x2aac41d82c1058a 0x21542fa84b9132e 0x300c019884d10a2)) (q (w 0x21e429c803d1992 0x34b42a685530c9e 0xf629e88550a8a 0x3b647d480cd0f05) (w 0xf429e853700c6 0xf42a28844807b 0x359c0d5403d90aa 0xeaa064c093044a)))))) (q (q (q (q (q (w 0xab41878c3f1c72 0x2a6c58d80c90f06 0xf4470981119076 0x18c421884b0d7a) (w 0x1af2127c3cd107e 0xf44334883b1536 0x210c1e6883f049e 0x9ac1d5424f80c6)) (q (w 0x1e0c1568f03061e 0x210c54d80c906f6 0x9fa189c0630606 0xc3c5528c3f1efe) (w 0x24144ca43d782a2 0x6ac0d680710976 0x1266167803d034a 0xb3c12781ad1765))) (q (q (w 0x213228ac35d0fda 0x21146228ab918ce 0x6a401887e3005e 0x2154429835d0a2a) (w 0x564423824f007a 0x1e0c6ac87ed0932 0x20ec031884b07ae 0x211228ac02d0626)) (q (w 0x14545a78f5f055e 0x1fb424c8159108e 0x20ec1eb87831ab2 0x214c421884b0626) (w 0x18c127803d005a 0x21447d4895e855f 0x21541578f2b007a 0x88c1e083848627)))) (q (q (q (w 0x30fc6f488a906aa 0xc4c3c182ad061e 0xabc0318843054a 0x210c42582af0222) (w 0x290c02a411180c6 0x1e0c189c0cb055f 0x2e7442843d780c6 0xf5c0d281ad0933)) (q (w 0x444127803d1a46 0x3184428402d805a 0x2843f64111849e 0xdb44cb81d3040a) (w 0x1c40d681111e56 0x93c42a81ab034a 0x3bcc6cb89a28143 0x3cac60887831ab2))) (q (q (w 0x93c01e885506ba 0xb441d80a100c6 0x28f474d82b28143 0x1e0c6a582050d3e) (w 0x6a4038824f1f52 0x20ec0508111035a 0x20fa016c063005a 0x1c405a8fa11f3e)) (q (w 0x31847d483eb0f06 0x20dc424885105a2 0x20f412780631082 0x3bca031c02d1cf6) (w 0x18c41d81ad1c66 0x18c641885080c7 0x39ec127803d10aa 0xf424c402d805a))))) (q (q (q (q (w 0xb601681d9049e 0xf60a0813f0f0d 0x89c6a480c91861 0x18c4ee8cee80c7) (w 0x24c0f540a18b86 0x32940b78b1d1386 0x7b404986a28223 0x93e5e683aa82df)) (q (w 0xf5e1ad822514dd 0xf444c88c511181 0x1f8c0d543eb93da 0x26444598de901be) (w 0xfac32589ed07a2 0x79465c889a87d7 0x23c15f449983c2 0xda4210864e8a2b))) (q (q (w 0x26e406789591496 0x1e1c5e7835d135e 0x89c1128091129a 0x145415e82bf040a) (w 0x23c41c68953079a 0x3b7c43a8255058a 0x9425d84aa8bc3 0x229c1af81ef0d5a)) (q (w 0x2e446d89431222 0x8141a3834d0472 0x236c16282bd0602 0x1f943a9869f0e32) (w 0x1452180c8f1079a 0x1e5228ac87504aa 0x14541628cdd079a 0x23c41c68123101e)))) (q (q (q (w 0x3bfa28acedf10ea 0x2e1c4ba46bd879a 0xc045c385e08e2f 0x95443a85150d7a) (w 0x254c12d8edf04c6 0x23c41c6838f0246 0x14561e389cc8603 0x17860f081e50c29)) (q (w 0x266a35ec1550eb5 0x1e4e5ee87679236 0xd6a3cac1b71ca1 0xf3c46088d90436) (w 0xa546f08de707a2 0x23bc4a083a50756 0x2443ad47d1879a 0x236418781ab0126))) (q (q (w 0x23bc1e883cf1182 0x1f4670987d1079a 0x230446c80c90eb5 0x384c1e883cf02aa) (w 0x1f441e688ef0196 0x23041eb88d88fab 0xf3447783d1079e 0x69a3e8c7d50fa2)) (q (w 0x29444ed8d590d7a 0x1f5653a875a8d7b 0x268c2c384b50e79 0x28543c4868f1686) (w 0xdbc5d947ed93a6 0x31844aa436f8596 0x20464d387d11182 0x20c4408837312b1))))))) (q (q (q (q (q (q (w 0x2ee405e85729023 0x24344518ca0906f 0x269c46087d1127e 0x1dcc0988836907b) (w 0xeb45e7483793a6 0x46c0c3835d1087 0x20f641e89548237 0x116c2c2897b0951)) (q (w 0x15ea450c5830afa 0x1b4c22d877b17f6 0x2284091819914fe 0x250653889549153) (w 0x391c221823d0d85 0x1b0e3f28aa7136e 0x20446ac81d30ecd 0x1f523b3c83d10e6))) (q (q (w 0x20440e98d591eba 0x23023eac83d10e6 0x3d5a4a0c9a71282 0x391c3248505051e) (w 0x1e143db80a3165a 0x25623dbc4c5059e 0xa3c4df897b8aa6 0x26562828941121a)) (q (w 0x269c6cd8ea11209 0x1cc4460880d059e 0x243430589550f6e 0x1f544068941134e) (w 0x141436147b79182 0x131425f80a3165a 0x1aec3bd8077059e 0x250403b832512aa)))) (q (q (q (w 0x1f5440687b712a2 0x24fc3e888c1134e 0x2a22051c8a3121a 0x20440e987670d7a) (w 0x1af64a0883d10e6 0x24bc7a08ea11529 0x23044e987550d7a 0x28e4a887d10146)) (q (w 0x268c3d689951c8d 0x255426286bb184a 0x1af440680a30c16 0x28e3e888c1134e) (w 0x1f444d18ed312b1 0x155c6c546bd898a 0x15145ce46c38fa2 0x25644aa89a70fa2))) (q (q (w 0x35c34c811a8ecf 0x326c544875b03aa 0x16141628dd31c96 0x3094406853d13ea) (w 0x248425c86bd173a 0xeb43e8890f0ece 0x25540518959134e 0x20c44d386c28237)) (q (w 0x46e4aa89590236 0x24fc45183e315e5 0x120e24189c08d33 0xfc4322864906e2) (w 0x228c1d883af0d32 0x23ba34cc7d1127e 0x243c2fa86991a06 0x25641d6860b0146))))) (q (q (q (q (w 0x1aec39487ad0f96 0x252c4aa89a70fa2 0x266a34cc11b0b82 0x28c0e78d291b4e) (w 0x1aa411d8e6c8d7b 0x2f3c4c18289075e 0x24fc4518a231c3e 0x14b2361c7c10fa2)) (q (w 0x159c253452d8a96 0x136407a819c8acf 0x13661978a42833b 0x1e4a3b3c1c51c79) (w 0x20dc357479383a2 0x118c54a807900fe 0x27cc7a387e50ea6 0x25443dbc7e50ea6))) (q (q (w 0x141449f890d1146 0x214c3c988730b12 0x1f444d18c250b16 0x1a644d847c1934e) (w 0x95413b88ef026e 0x15a469046998146 0x1a6415f80710332 0x28c3c988730f82)) (q (w 0x274c35b87e50ea6 0x1f44612858b10a6 0xf1c6e94699934e 0x20c42ab89588f27) (w 0x1af47c688728f83 0x243c3c988ef0f82 0x162c42989a30146 0x1e4e4d387d1184a)))) (q (q (q (w 0x24fc48688a30f6d 0x30942c489a30a0a 0x1e4c4a889a70fa2 0x1f0234cc699101a) (w 0x214c34c88730d7a 0x1f444d18c250b16 0x3943474699934e 0x18343d885de81cb)) (q (w 0x18343d889608c1b 0x2c244a58db516e2 0x1d4c35d87ad1446 0x1514490853d0fca) (w 0x269c3e889a312b2 0x3a0c361823e8c1b 0x228c5e88d210dce 0x15143f28753127e))) (q (q (w 0x269c4fb89a30aa6 0x8fe1b287d10d76 0x32cc2bf8a330eb5 0x392446c823f08b6) (w 0x28c30685d71806 0x170c61285850a7a 0x248434c892f12a2 0x1f444d189590a8a)) (q (w 0x1c84516423f934e 0x1bd44a5811b179e 0x269c49f890d12b2 0x1f4435d87ad0e52) (w 0x141411f897b0c16 0x269c3e889a3184a 0xcc02a411b92aa 0xd7429c8cef06b2)))))) (q (q (q (q (q (w 0x28c70f8bb311b2 0x248408d82c50a7a 0x269c3e889a30a8a 0x17ba051cf3f12b2) (w 0x377208dc24d0482 0xa6c6d9423f8452 0x2f3c1c58b928c1b 0x1d746d8468f9772)) (q (w 0x1c2c30683a28d33 0x1962306c227057a 0x1a8438682f309aa 0x18cc3d487a30f4a) (w 0x84146823b0c7a 0xad467f843d0092 0x26a434f8a3d1b22 0x11fc3f08ac70fca))) (q (q (w 0x27ca179c5b51ce2 0x353c05144d58c0e 0x129c2d385708c67 0x161c2c4888a8b4f) (w 0x159e2b385aa8d7b 0x205a2d5c1ad17b9 0x3de42d5891b156a 0x1b0e0d685e51e5e)) (q (w 0x3272385cce70145 0x1d6e17b8d9f178a 0x1d7641780f111ad 0x240a335c66b0145) (w 0x1ef472d47939d8e 0x98c23386188f4b 0x203c0db897484c7 0xaf404482c508cf)))) (q (q (q (w 0x21d41d383ad0586 0x2514455882d1bae 0x3a223dbcb2911b6 0x38d44ba8bcf05aa) (w 0x10445389431222 0x14ca16ac1b70466 0xba40db82d5146a 0x21d41d383ad0756)) (q (w 0x2514455882d1bae 0x2a74407820511b6 0x2ca400282310482 0x35f449842d58f6e) (w 0x38c455047b792a6 0x3b823e0c69f0e32 0x266401985390a7a 0xb143e080fd1246))) (q (q (w 0x375c43a83ad12ea 0xe9c1d582e911b6 0x2de46dd47c19652 0x35fc0db83c3101e) (w 0x21d41d388ab0f82 0x34f45748dba8f83 0xb544fd87c10126 0x244c1d588ab074e)) (q (w 0x35dc046846685ab 0x266469f88751c26 0xb541d68b65044a 0x1e1a233c3a7000e) (w 0x248a3e0c467199e 0x1e1c06781e319c6 0xb54051894d08ce 0x1f461748a230f7a))))) (q (q (q (q (w 0x254c3e88d651261 0x1f462338787019e 0x1084491869b12b9 0x36ec52d8071095a) (w 0x4f4710845b0542 0x274c3aa87d110ee 0xc2416a85c1129a 0xf3c3e084670f0e)) (q (w 0x119c3c3830f11b6 0x22ac4168e1288cf 0x5da34dc94508ce 0x315443a8d7f00fe) (w 0x184c14384dd14d2 0x16d42318cb90cb2 0x215410d8d0912a6 0x1ef43cf83c704de))) (q (q (w 0x24444988a230fca 0x17041528387128a 0x1a6c63283a70082 0xb544a680a305d2) (w 0x7140b847c188ce 0x2aa413788550436 0x1f041d383ad128a 0xb54233869b18ca)) (q (w 0x1c3463c84d482e3 0x99462a86f7084a 0x288c58484631ce2 0x5c60b883aa84cb) (w 0x22ac1d383c51b75 0x119e04781aa85ab 0x22ac52d8d471b75 0x9dc16a469b84ee)))) (q (q (q (w 0x2546778b648def 0x2e1c1e789748e1b 0x244c386811111b6 0x1a6c1d383ad0756) (w 0x9346a882c51aae 0x5c466682e3043e 0x2b7a126c2770dee 0x6dc4ab85f306ba)) (q (w 0x21d45418cef1c26 0x203c0db8ed08d37 0xb1434d88db07ba 0x203c43a89131ba6) (w 0x236c1ee87948d37 0x203c43a824d0246 0x6dc5e0887687bb 0x273470985c112ae))) (q (q (w 0x21d4407869b07ba 0x1e1c049808d0062 0x48c038839b0196 0xf7613b824d00b2) (w 0x2f4c16281b712ed 0x244c0388875012a 0xe8c1d6824d0246 0xf76407827707ba)) (q (w 0x66234dc0930139 0x51c4e986b71afe 0x1c41ee808d0f0e 0x1a6c43a80590246) (w 0x93434d8e13049a 0x5c415c8c3e849b 0xf3c46d830f1486 0x24c048869b0f0e))))))))) (q (q (q (q (q (q (q (q (w 0x12ec3db43dd9c26 0x1bde1d280cf1aca 0xeb438b82dd12ad 0x1a6c1ee80710dee) (w 0x2440498787049a 0x236a34dc08f101e 0xfb44f1835d06a2 0xae439486b70bf6)) (q (w 0xeac35d89d3075a 0x13c40678923074a 0x1c4006815b1aca 0x93434d887507ba) (w 0x234044878686a3 0x203c0db88748def 0x3dbc5f0874c8e1b 0x274c2c287530d6e))) (q (q (w 0x1c425d8c250fca 0x1c34407887507ba 0xd4634d83510dee 0x255a37bcc6f0145) (w 0xf7403887b70972 0x28a1a8c24d06a2 0x1a4463943dd96ba 0x1c3618a85e30cca)) (q (w 0x35aa38bc8790b59 0x1ede76d87959dce 0x23b44eb8df512e9 0x19241f48ab88f83) (w 0x1aec3d685ff096e 0x12de3f3852887d3 0x1faa078c0f10d85 0x204a0dac7ef036a)))) (q (q (q (w 0x6d60da81c7036e 0x6720dbcdb7129d 0x2f5c254419d8262 0xbdc1af8f08838f) (w 0x20c43147d18472 0x12ce25988748fab 0xc6a277c4ef0145 0xc1c051431b8c96)) (q (w 0xc2e18580a2860f 0x28a186c30d0145 0x1994051467b8cf6 0x199e33380a28ccb) (w 0x19f22dec5bd0145 0x27ec051467d8c96 0x170e32585c28fcf 0x28a32ec65d0145))) (q (q (w 0x196c05146618cc2 0xc6632583188cb7 0x28a27dc64b09f5 0x192c27c46798cf2) (w 0x13d627a80a289f3 0x28a279c4f30145 0xc44051465f8cbe 0xc5618a80a28623)) (q (w 0x17023f7c64b15dd 0x2c9c05145c18c96 0x20465e580a2901b 0x28a418c98b0145) (w 0x3014051451f8a3e 0x214e3258c30907b 0x28a439cba50145 0x328c051487798d2))))) (q (q (q (q (w 0x230661c80a29147 0x28a46ccceb0145 0x192c6174335866a 0x24363258c6491df) (w 0x28a487c64b19f1 0x2cbc051492198e6 0x24fe6ea80a2925f 0x28a4a0c9c70145)) (q (w 0x273405147b58f6a 0x25465fa80a29297 0x28a4aaccdf0145 0x382c0514959960e) (w 0x25de70080a292bb 0x28a4bdcdff0145 0x112c051498b9812 0x13de27b80a28897))) (q (q (w 0x28a027c04f0145 0x192c5e44995992a 0x26667b680a2932f 0x67a4cdc64b17f9) (w 0x2054051419f8c96 0x269e62380a2902b 0x3f2a3f1c64b0fc5 0x192c06f49b98c96)) (q (w 0xd5e325835681bf 0x28a4c2c9850145 0x35405145e38bc6 0x26ee64680a281ab) (w 0x28a4e3cf890145 0x332c051449b8936 0x276e64880a2939b 0x28a4fdcee30145)))) (q (q (q (w 0x256c0514a2d9846 0x28ce55180a292b7 0x307251acb290145 0x192c61d4a418c96) (w 0xea61d480a29497 0x28a3b5c64b0ed5 0x192c37f4a7f9aa2 0x2a0e3258b848dff)) (q (w 0x28a529ca530145 0x31440514a899cbe 0x2aae3258bde9547 0x28a56dc64b18f9) (w 0x29540514adf9caa 0x2ba671f80a294ab 0x344a577c64b1ac1 0x3ae40514af38c96))) (q (q (w 0x10fe21f80a295f3 0x28a581c64b1b25 0x299c0514b079d7a 0x29ce53980a294cf) (w 0x28a28ac5150145 0x3dc40514b1b9eea 0xfe01f80a2964b 0x282593cc8b0145)) (q (w 0x192c48b40a18c96 0x2ca63258d22922f 0x28a031c64b00c5 0x139c051464b9f1e) (w 0x2cb67b080a289cf 0x28a597cb3d0145 0x3d8c0514b3d9b3a 0x28e38680a296bb)))))) (q (q (q (q (q (w 0x7bc30282871389 0x121c22187390f2e 0x2a9c5128e470c92 0xb444a18911114e) (w 0x1c364eb88ec8c0b 0x3bca3cbc1d51531 0x262c5294a99827e 0x2f4c3e7826b073e)) (q (w 0x1a4433249939326 0x2d961d18a539902 0x6c0d683cf1685 0x24c0d4853d0192) (w 0x1a725bcc0330a72 0x1f5c7088859053e 0xadc5b2839b0616 0x2b6c5bc85851326))) (q (q (w 0xcc10e85391616 0x56400580070452 0x3e6a15bc0931a7e 0x31fa1cdc02d1c3e) (w 0x48c4e98e1f0ee6 0x270c16283cf0736 0x35bc00d82b70582 0x6a40d68d3f02b2)) (q (w 0xe9a15bc0c90126 0x15ca1cdc9211aea 0x19ac1c084cd1126 0x29942318123145a) (w 0x7b40ac813d0f56 0x7cc0f881f503d6 0x224e0a88155056e 0x544449815901bd)))) (q (q (q (w 0x7c40f68da1056e 0x5440aa82b703ce 0x29b40f4489394da 0xadc19f88931556) (w 0x264e53681ea9243 0xeac335840303d1 0x7b444989211326 0xd941264921856e)) (q (w 0xf3c44981ab179e 0x333c1d68a51035a 0xd944a9424d9242 0xeb41268993979e) (w 0x29440d683cf199e 0x106c67a424d9242 0x274c3aa80710a76 0x24ac44981ab079e))) (q (q (w 0x28b612682771ae6 0xe941d683cf1325 0x93413b8a2d019e 0x224c4908a51035a) (w 0x5ec19e80e2849b 0x14dc068810b0a32 0x2f3c1b283508217 0xf3c06783a5075a)) (q (w 0x42e08583a482f7 0xd9438787290ef9 0x81415c869b13fa 0xba418a85c30bd6) (w 0xf3c0bd8ce10216 0x182c52881ad002a 0x224c49081ab049a 0x29440d6817a8217))))) (q (q (q (q (w 0x2ae20bdc8930356 0x14dc29e869b06ca 0x224c2f981ab079e 0x42e490810b02f6) (w 0xe820bdca91146d 0x30fc1ae82b91086 0x6c5528f85061e 0x5ec52881ab035a)) (q (w 0x29ac44982b70216 0xb8c170800e8217 0x54c2788cd682f7 0x24413c8b36849b) (w 0x50453442b7800a 0x14661488bb28743 0x1a6e3f285b50d91 0x1e7c35f8ded0c29))) (q (q (w 0x151449846bf8fca 0x210e1028cfe8d93 0x224e475836911d1 0x248666381690311) (w 0x191a4c9c5f51b21 0x3c7c4624a2d9c5e 0x38ea59bc8eb11d2 0x72c3614b658982)) (q (w 0x2e165ce88ec96f3 0x2da25d2c7c31c81 0xbdc53b4bad8972 0x2f1675486669783) (w 0x1dcc50a8e5709a5 0x103479e44d393a6 0x6640248b769793 0x10e435e86a1026a)))) (q (q (q (w 0x3d407d89a31686 0x274c3b986b71e96 0x43608680aa9797 0x87c171808f0581) (w 0x25dc24584c6979b 0xc8c638448b938e 0xc06180839092ef 0x20fa5ebc1c510a9)) (q (w 0x3df44a64bdf838a 0x340442f4be191e2 0x3e6c42a4bf59c0e 0x39025fdcc2513de) (w 0x1ac43e18799088a 0x11161af83610dc6 0x1a1a5fec3b31de1 0x2ffa5d0c3651742))) (q (q (w 0xd1a095c1b10256 0x70a0d8c3491c9e 0x3ba2602c00b0022 0x6cc3c14c09802a) (w 0x30762a28f448367 0x2132224c44919e5 0x178c4bd4c23838a 0x13bc29d48d991b2)) (q (w 0x13bc2cb8460985f 0x32a45b44c3191a2 0x116c20d892f0a7a 0xa2c61889c7185e) (w 0x1d546008746985f 0x14fc2a189d3184a 0xa2c46388cf19da 0xf34617864f0aca))))))) (q (q (q (q (q (q (w 0x235c30584b9118a 0x13d4636869c8e8f 0x20f44cc86650aea 0x31dc3d7862b0cda) (w 0xa2c46b88db0972 0x20c42f985bd0a4a 0x30bc327842111a6 0x1d2a2bac7470836)) (q (w 0x32b2268c4d10a16 0xcac33b47478516 0xbec09c86570e3e 0x95466983468273) (w 0x1acc5758d9f07ca 0xbdc3f08a1f1446 0x20c66438cf08cef 0x182620486090f25))) (q (q (w 0x1e4e521839f1509 0x5a618c1551219 0x7b46a44017839a 0x30ee0498cc29873) (w 0x4f2619cc3319dd 0x1d72623c23f03da 0x31465c980f118c2 0x6ac64481591169)) (q (w 0x26743bd80710ebe 0x152c20d81cb1472 0x88c12888c30bde 0x20644c888bf1166) (w 0x3a9a45fc0010cd2 0x2aec0a8835b0456 0x22fc5db8dcb1786 0x27244c888b90002)))) (q (q (q (w 0x36ba45cc9911172 0x44458e8db302a2 0x2a3472485c304ee 0x30ec61c4111844e) (w 0x2c5c0f848bf84ee 0x2a3445f85c31b42 0x10cc6d9811c9323 0x31c640811b07e6)) (q (w 0x329465582bd1bde 0x5446a485c304ee 0x4446188991000e 0x71464143f39172) (w 0xb47ca89a11e1a 0xf3c6f788ab05aa 0x6aa16ac1510036 0xae60a882d50572))) (q (q (w 0x8a415c860903cd 0x30c42eb83f3043e 0x1eaa088c8b90222 0x5445328b7708c6) (w 0xd941f642b98246 0xfce20d899c85ab 0x2922219c85314c5 0x20a45bc893d0a8e)) (q (w 0x281c6fc88ff150e 0x17543da84d70ba2 0x239c7c2871b0b9e 0x7ec10081ff079a) (w 0x39ac02a4609924e 0x281c1e688e70c12 0xdf470985cf0ba2 0x7fc10081fb0702))))) (q (q (q (q (w 0xe062c2869c86fb 0x1542304c37d179d 0xc5c74e4551841e 0x20a218bc20114aa) (w 0x48c0e58703155e 0x3a446a989751096 0x17aa3dac37d0002 0xdf42e885cf1086)) (q (w 0x249a421c93d05a2 0x1a742cd81ef0276 0xec442582090422 0x29dc67f83ad075e) (w 0x210c6fc8af51d22 0x173c6d5893904be 0x22442e985c50baa 0x295417488e711f6))) (q (q (w 0x7ec1be800105a2 0x82649e81ff0402 0x14f46648cfb0d45 0x141ac835d1e8a) (w 0x175443980551a2a 0xdf42e98417082a 0x17445038df9127a 0x7ec0ff83170b9e)) (q (w 0x2e8a108c9450402 0x84449f871b1f2a 0x281c6fc8a230ec2 0x3a7418b84cd0412) (w 0x17540fd85cf0402 0x8261be85d103fe 0x251468a8ebf1839 0x173c1008a071bf2)))) (q (q (q (w 0xdf42e881ff03f6 0x15146414211927a 0x51466e431786ca 0x734381884b100a) (w 0x8040fd81ad038a 0x2ca402a441783fe 0x17442e78a070b8b 0x1a742cd884a8e37)) (q (w 0x268430483ad0766 0x174c2ea84170e36 0x239c0ff820103f6 0x135449c44178412) (w 0x10542e78cfb0972 0x249c49e837d0ba6 0x18265b28c24882b 0x14f429c841b0829))) (q (q (w 0x251449e837d1906 0xcfc0fd82011342 0x3f1c402441583fe 0x7ec0e6870316f2) (w 0x2342421c1ff0402 0x246442184150e36 0x251220ac4170412 0x105e49e837d062e)) (q (w 0x34a40478da51061 0x1c0c5bc884b100a 0x105c0d681c5039a 0x7ec47f821111a2) (w 0x84620a81ff0402 0xdf4000825f1ce5 0x28644f94415924e 0x81420d84b91d1a)))))) (q (q (q (q (q (w 0x105449a85eb0bd2 0x24f42e885cf124e 0x10561be800104be 0x212c1d6859b0d39) (w 0x24e420a8e910f6a 0x8440008dab05a2 0x7fc2e985d50b9e 0x824473893d06fa)) (q (w 0x20a4668884a8413 0x8240e581c50e06 0x34e40938cc48423 0x7fc10081fb0216) (w 0x49e108893d0412 0x26844658a07016d 0xfbc5e782c506ba 0x49c2c28e11075a))) (q (q (w 0x8040fd82110ba2 0x173c35d872903fe 0x2de4a2837d127a 0x1aec3bd821116cd) (w 0xe04093c37d127a 0x2dc0008a71075a 0xdf42e985d50422 0x7145ce40b7927a)) (q (w 0x1a741e3884b1f2a 0x24f41be85d30baa 0x8040ff80b70412 0x2de093858503f6) (w 0x612093cc6111d9 0x6b40ec805700c2 0x21c476d8c6080af 0x7fe0e78da683f7)))) (q (q (q (w 0x352100c25f07b5 0x826209859909f6 0x26ca108c0b70831 0x2dc4c6437d816e) (w 0x105e05b8b0e882b 0x313220cc0b71489 0x2dc3d94599816e 0x4e05b80128b9f)) (q (w 0x22007c0b7001d 0x2dc4b44009816e 0x165605b85948ba3 0x2cca2e9c0b71145) (w 0x2dc5f745d5816e 0x1c0e05b8c4e8bd7 0x2b8a38dc0b710b1 0x2dc66b47b3816e))) (q (q (w 0x201605b8d2a8f6b 0x377a414c0b71b95 0x2dc2304831816e 0x210e05b89c888c3) (w 0x3a62425c0b712f5 0x2dc6f34859816e 0x224605b8c5890e7 0x1e9a137c0b704dd)) (q (w 0x2dc4ed47a7816e 0x22e605b895a9147 0x2d32465c0b71405 0x2dc10148d1816e) (w 0x48605b81208407 0x2222416c0b71059 0x2dc5e14889816e 0xa4e05b829291cf))))) (q (q (q (q (w 0x2c9a47dc0b71b99 0x2dc0bd48ff816e 0x93605b824c82f7 0x3022411c0b71045) (w 0x2dc46c4919816e 0x3045da84e2816f 0x10846748f8709fe 0x2a845dc804500fe)) (q (w 0x71e0e384aa8183 0x3682271c3451765 0x262c62e8cb511f6 0x274a27fc5bd04ee) (w 0xfdc4b048d9879e 0x1d54493c90907f2 0x13fc05b48d991b2 0xfdc25b44ff8b7a))) (q (q (w 0x151448844b787f6 0xfdc25c8a3f126b 0x24e647983fb07f2 0x320424d803f1ded) (w 0xc441aa82430b7a 0xf1424d493d901a 0x2c1c225872711f6 0xd54121822b127a)) (q (w 0x2364463880d0622 0x24043188ba68897 0xff41fc83f70896 0x242449c89091222) (w 0xfe41fb8d8c8897 0x242422588dd079a 0xcc56d85388897 0x23bc39386319616)))) (q (q (q (w 0x5140a18141027e 0x1c9e46c88c70896 0x244425d855716d1 0x2abc40f83f907ee) (w 0x6940e887fb035a 0x12dc47947278e4e 0x342c3f044b78e4e 0x23cc49a84b69223)) (q (w 0x2a1c40f44b78e4e 0xf3446e83f50a8e 0x236446383d1115e 0x207e0e88cdc87eb) (w 0xfd451f84bb0ff6 0xf4446e88af0286 0x1c9c47984b7079a 0x12de1fd83f907ee))) (q (q (w 0x23cc1fa8bad1211 0xf4446e88af1f0a 0x231c1fc83f7079a 0xff448843f591b2) (w 0xfd4174844b07f6 0xfe625b8841038a 0xb361fe83f70599 0x290c4578c611211)) (q (w 0xd7410282cd1202 0xfd41fc835506b6 0x231c25b8841038a 0xecc7c542cd91b2) (w 0xfc4288819a87eb 0x249a1fbc731137a 0xb361668e130c0e 0x3cec133815b03cd)))))))) (q (q (q (q (q (q (q (w 0x13a133c225168e 0x1abc34c404f997a 0x1e409a819887f3 0x145c2ce869c87f7) (w 0x177c5fc865887fb 0x12de1cc88ec8897 0x1c43988e0f1865 0x89c51c8b530f0a)) (q (w 0x19c416944bb8972 0x1ed2288c68b0d12 0x84228bc4fd09e2 0x22c0d5459d89ca) (w 0x15fc659815e8c0f 0x1cfc6788e0482bf 0x296c118469980e2 0x22ac10147279386))) (q (q (w 0x1fee13b8a5b1a8e 0x362420c4f303d1 0x74461a40d989d2 0x381c02280be915f) (w 0x1c645a289e3069a 0x301205fc2cd137a 0x278c46448c7802a 0x314446b48d990c6)) (q (w 0x387a46ec3d118c2 0x255c46b880b039a 0xb341f3860891e7 0xb6c1de858b0c13) (w 0x3a1c6b6490185ae 0x242609f800d000e 0xdbc16383210d61 0xb243f68b93179e)))) (q (q (q (w 0x244616681cb06c6 0x23fa493c1bd110d 0x16f4536892f16be 0x84447f8c18926b) (w 0x300c420493994da 0x174a420ca6d0a6e 0x21ca2e9c4311636 0x24f66c78dab043e)) (q (w 0x2d0c4d1858b18e9 0x25162068d8e927f 0x31d450a858b0e2d 0x3b8434287af0fa6) (w 0x6b4348818b005a 0x94c12889e1022e 0x29fc2f9894510e6 0xc34063866d127a))) (q (q (w 0x2c1c40a866b1332 0x2f2429e85e309e6 0x11bc246884103d2 0x123c31a883d0922) (w 0x204449a8939081a 0x31e2e985bd14da 0x10c445286610a75 0x3b745e7418b9806)) (q (w 0xf4435d87291826 0x138c46783d284a7 0x347404182b303be 0xb343f28a250d3e) (w 0x2d9c2828604861b 0x3bb41b08ee10972 0xc941868edb0036 0x28543f28c6105a2))))) (q (q (q (q (w 0x1a82186c25313a6 0x1236166808100f6 0x9541c483a311d9 0xc84360848d056a) (w 0xd1c70f82e90176 0x37144ab8edd0696 0xc3449d889f11ae 0x1f945128a230d66)) (q (w 0x2fa186c253075a 0x1a7c5d9807d0552 0x1f607e83d11542 0x2fe1e684b71f7d) (w 0x2202154c1a91c25 0xaa404980910626 0xf3c46289ed034a 0xe12154c3cd1c26))) (q (q (w 0xc4e1ad8669065e 0x17d434589871a19 0x58e1e688f102c6 0xf3c4628d1513d9) (w 0xc4c1ac4389879a 0xf3c1e688c50712 0x23142658cee8627 0xf3418989ed079e)) (q (w 0x290c5b788e28713 0x193c31084d70866 0x2eac4ee8d570b7a 0x384c1c48b1d06b2) (w 0x27b4189821b11be 0xe261e783cd118a 0x2314189821b06b1 0x10ce1e689ed079e)))) (q (q (q (w 0xf3440e8e4d11e1 0xdec05f82a9035a 0xe24474843306ba 0xf3c1e688c50626) (w 0x2cf453f8f648553 0xdec1ea825106ba 0x24c3b184cb13ba 0xc4c10d82490582)) (q (w 0x384c1e783cd118a 0x1d4c716438993da 0x17bc777841b0f7e 0x1fe40b188e91a92) (w 0x1c4049808f0712 0x92412883d50582 0x86c709837b13ba 0x231405f89ed0626))) (q (q (w 0x58e21983cf079a 0x13340b1421b8552 0x239c7af41638436 0x384c08881f7061e) (w 0xd541e888b102c6 0x28458e88be8437 0x384c10d8aa5044e 0x2860b1894102c6)) (q (w 0x210c7af81f711cd 0x2842908aa51b7e 0x1162050c1631c26 0x76c2af89ff023a) (w 0x91c540817d0832 0x1b6c117889d0e2a 0x6ac1f5802f173e 0xd644a0819f1072)))))) (q (q (q (q (q (w 0x2c640858aa51b7e 0x58c1e88e130a42 0x266c52f411d8142 0x6aa0bec1631c26) (w 0x135c3dd88bd15b2 0x474459817d116a 0x5542e083d11176 0x2c841748e1302c6)) (q (w 0x5f610280050142 0x67e0b18a5f1c25 0x135c3dd8c5d1179 0x20c4174819f116a) (w 0x5f47538355116e 0x4744598163040a 0x2842e083d11176 0x25040b1417d86b2))) (q (q (w 0x2840b18de902fa 0x1eec26b88f882fb 0xc443d58a6f1aca 0x240c79d820505d2) (w 0xd54005840311ea 0x2845358a9b06b2 0x58c0be8aa5023a 0x3a44bb40a19c26)) (q (w 0x78c329801d008e 0x1ef42568cb90a5e 0x1dbc3a9879f0ec2 0x135c23185b50ee2) (w 0x77440b87ab0572 0x5541e783cd14ca 0x1084709816302a2 0x32470940e9859a)))) (q (q (q (w 0x4f407480c982c6 0x55405086690b82 0x175c709816302b2 0x3a418883d681d3) (w 0x152c4d240e982c6 0x203410288c3017e 0x28433488190842 0x315a08ec16307a2)) (q (w 0x19a440c817d837a 0x14464f419f8142 0x76e05086691c26 0x22d441d811d033e) (w 0x56409183d101d2 0x3a670981630286 0x22d441d81db02f9 0x28433483d11032))) (q (q (w 0x58c0a181590246 0x6f450e411d9c26 0x20ac494884d08c6 0x24c56a8793128e) (w 0x56409180a10cd2 0x5f670981630286 0x1440f680630e85 0x58c0a881550142)) (q (w 0x1e4c79b419f9c26 0x4740cf809302fa 0x28433481631c26 0x8ac45d411d81d2) (w 0x2cbc0f6880d07ae 0xf44074811d0622 0x5640aa80a100a2 0x193c709816302a2))))) (q (q (q (q (w 0x3a60508e1300a2 0x384c05080510c9d 0x32459e8a88823b 0x1e820bec16304ea) (w 0x10846b2888f08c6 0x1eac3a184030b6a 0x95408e80e903d2 0xf440388111187e)) (q (w 0x32470980a100a2 0x58c13b827504d6 0x2aec0b1417d82fa 0x5f43d380e90142) (w 0x3e4a0bec0a102c6 0x1a2c55187cb12da 0x2841ae81630bea 0x67e08e854b01d2))) (q (q (w 0x6f607481ab1c25 0x1d7c05f87cb15b9 0x474050835d132e 0x26720edc3d11176) (w 0x6940f1c0bf035a 0x22ec21080e91c26 0x230a0fbc11d07a2 0x206408e81f70a96)) (q (w 0x6f403880a10cd2 0x4420bec17d07a2 0x28402881bd9b2a 0x58c1e88e131546) (w 0x78a0bec17d01d2 0x76c52f81a500e2 0x28d470988c30a96 0x22ec21086691032)))) (q (q (q (w 0x3a40be811d07a2 0xe9a08ec0a102c6 0x6f408e41db878a 0x28d4709805107a2) (w 0x58c05080e902fa 0x1d0c0cf8912823b 0x7b479d890700c6 0x29ac05f8f81102e)) (q (w 0x384c02883ab061e 0x5f451a80a10cd2 0x47406480e902c6 0x384c064824e80a3) (w 0x58c0508051069e 0x30841d240bf81d2 0x90c074816307a2 0x2fc0508051069e))) (q (q (w 0x14670983cf0036 0x2862b685a3094d 0x199205fc67b1331 0x3a617480c98cda) (w 0x15cc0228c010e69 0x15045a48de30ada 0x14416684d70a92 0x58e23c8210823b)) (q (w 0x77c0f28cbf112d 0x1444f7887482fb 0x6f602889d2833f 0x16c20f1c0510d3d) (w 0x14436e41f78a8e 0x8be02889a28437 0x12d41fd8e350d79 0x274c4d18b430d6e))))))) (q (q (q (q (w 0x1352123c051059a 0x1442d186bd0876 0xb345c1424f859a 0x1c409187fa84a3) (w 0x346a154c9e3168a 0x28c40cb42b99d16 0x212189c0510692 0x3992042c0091052)) (q (w 0x3824786434f8b0a 0x1c5bf87ef0606 0xeac13884648607 0x1de47c0815b0b52) (w 0xc0e3ac890b0606 0x39c44e882551895 0x1444968463112a 0x253c0c588a50b66))) (q (q (w 0x14ec2668c030ba6 0x91c55043898862 0x227c4388c1f0376 0x14446b853d1276) (w 0x360438989d0879b 0x24b400083cd0a7a 0xe0a1e7c05111ae 0xd8c1e7880b1d16)) (q (w 0x235c29e882f1e5a 0x24fa1c1c0510002 0xe0c6688851072e 0x429e892d079a) (w 0x5743bc438380a2 0x1c345e743cd82b6 0xa9c41243cf80a2 0x274c3e089b10d6e)))) (q (q (w 0x1c3442888ed10e2 0x56c09180511bea 0x144000814902a6 0x1c1528b20854f) (w 0x146c40543d18196 0x1b4c412807104da 0x90c47d8cfd0e52 0xd541ad835d0676)) (q (w 0xf4400043d580a2 0x269c3e7866707aa 0x21c406680cb0246 0x37d4428815b11da) (w 0xf46028814902a6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11677450286),(1,14794586003383372562438),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413281),(13,12215115830),(22,1277980),(30,716158662817661048),(31,1040449723704696946),(33,1058448728715944075),(39,71032915316054891789631602),(40,63),(41,4462669911486872350414054800654482),(42,15436537990),(43,8117481710027910766625),(49,69823804974937088873193587),(54,8634112154473641828406),(59,30789479956497),(62,282276625233717865230715060255),(66,6899906536868590977159),(74,86871284777103),(78,842260551895662712),(79,34155844162791870029905949),(80,104584406231583161454248006),(81,124257364500594),(83,6899870500373311791134),(86,515036254908655006599934476423),(91,8338914727845095194738),(95,1058472920119418994),(96,18943588250979730954127444442672783382),(97,916177787583101432530488442964),(98,282280555275775397087943393303),(99,129208120172658),(100,124256760275058),(106,121510666362994),(108,7933059316282608001171),(111,8486484176832459489395),(112,65289816399338940839116936),(114,16617155269953007911884985071055224838),(116,124252666609715),(117,12550275105),(120,684594975807381527),(130,297137347494716231541116469282),(131,25942769225122153660669548427196984680334556897306),(133,118210050777247),(134,537328847096122236276697055372),(136,69823362131476081516896302),(141,127006882013353),(142,3858483556694910338239653052797115670122872838),(144,34730016632954332886450009156426498184),(146,123615100178952994481725446),(147,6862468050486445858848),(149,409861654105546781),(156,7545972484459510328561382350872595),(157,122407096840672632358789126),(158,8670987648018593210506),(175,66499000662538279307149450),(176,203417369329699),(177,116561655906381),(178,986395533261389980),(183,579424551788798115483334361226),(184,8486344543255389225080),(185,86871888756769),(187,3357586662186302021646),(188,765690009562366001),(189,810745251450986635),(190,196828017123363),(191,1053962170175938590),(197,1040449723436163186),(201,4169432583403485913120),(206,856757880895007686585502392339),(207,711616575249317918),(208,824191721117523994),(215,10551785325185745502233),(216,6288274916705013683695291581448232),(217,5756041752418271371295),(218,86871620321313),(219,128658296356969),(220,50581695881233),(222,428),(223,85772108431393),(225,711649014735487009),(227,6774572423133787505701352387002382),(228,48382672576529),(235,79172890517519),(236,10604478497),(237,102815948423322),(238,80273610948643),(241,432),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(247,14905419600110310195234),(248,873791246241448070),(249,873793445264703622),(250,873797843311214726),(251,1585314902959194137),(253,6715326445659416166430),(255,788217356501590155),(256,3948067134974747598862),(257,810744151738220686),(260,8154429270511741804690),(264,116561924391106),(266,10846928735012546469894),(267,10847144907794660253702),(268,10847144912192706764806),(269,287),(278,435807790716356108556700885127),(279,5906235424),(280,1035927981128999046),(287,8671010148973494280327),(291,247615514166346961439781281815),(294,1040451924875534483),(295,14315155341340563955801),(296,247614305093047990154204168202),(297,100059585044512),(305,1630361895557357579),(306,80076315231497168894443133698063346154660227876798474),(307,71032730817071915745009831),(308,10994736881380184383498),(310,1058442131310518414),(311,842273746907775115),(313,289712427268387664956875931682),(318,837765199746654346),(319,8633918497494601515146),(320,1053944578930204810),(325,12214255649),(328,12215058489),(329,98967926169768),(331,321263112565330333312722423503567937839244),(332,36574175471421786637598734),(337,9003001995006777204884),(339,986383986308833392),(340,708172733763010338040922243103),(342,842260551895662620),(343,100617260753030),(347,8671005642625087955083),(348,1504281447291871246),(356,3691380761),(358,67),(361,277330306866150144393750085666),(362,11806461176817912307744),(364,11806461176816637050897),(367,2271877479334687806636249575604240),(370,12148154542),(377,1282441229808002139230268479771888431241936930),(378,93694961032858202682998803),(382,120410617364555),(383,11289920813158069854226),(384,6369256027704488171994453201109019),(385,39050535048577129657756816709012840560),(387,100617462112370),(389,102816485367922),(390,1035927974014476320),(392,102816619585650),(393,16926990841650492131721238),(394,102816350888050),(395,4464621020428521365536),(396,819754100241612915),(397,837768498751094899),(398,237499880882190),(399,8117414156033902870561),(403,121510732693532),(404,2454453846526764071801098437378080),(406,126034796609696959604080660),(408,842260002139848737),(409,16616688715104353277841031299877453839),(410,1017933926738862194),(412,972877036053012616),(423,1585388572990169120),(424,102816082419832),(425,58639802157838136153030790),(427,70428452365695938834088051),(436,4243233078742872473638),(439,279249018171949081),(442,10671472673),(443,36269877760486248263516184),(444,6752323570481717518472),(446,119311240405195),(448,134156257820765),(449,8043757800073056338032),(452,69823509831537705486270576),(456,1414163272303001642),(457,1414163272303001626),(458,1414163272302936090),(459,10469900321),(460,102816619552880),(461,58639839069350577686233202),(464,96217939026059),(468,16376160370),(478,247606446115881701997610811420),(486,986391133134307440),(487,837755300114530336),(488,69521315125989416155103344),(489,8782530966338077492384473463119886),(492,10551947470165694996494),(493,463901001343385614),(494,126458266804338),(495,4169360503266238259222),(496,963870386419859479),(500,4464621020979015434273),(505,896278454159540238),(506,1414162721943052317),(507,1072108970650345744525976395798),(508,465525221272416040123208303148576356253702),(509,10551947471814962438155),(510,1062968823366779037),(515,14499591248083033849922),(519,986406530189901978),(520,118210990121095),(522,977399330331181209),(523,121510464995537),(524,121510733349058),(532,12027736550504451858438),(535,14362542169),(538,126457260597382),(543,120404644347993),(546,4126125166018348756271647798104106132606124066),(548,127008157278374),(549,7505377983709173266250119955365938),(552,27808651491857247890653213),(553,8486322015907510345770),(555,1908873),(560,121510464995532),(562,833266547921461360),(563,96217939001489),(564,12175328519691929477130),(569,119860459298954),(570,8633995072431021236365),(571,128657491845258),(577,269902968788146322503121567778),(578,1860105407788875790),(580,12323393402579375038544),(581,990912328974868594),(582,1751926095852224527),(588,199027308847139),(589,846779546564911218),(601,86871619870750),(605,4685689757392588285763967095398426),(607,1855545174051389472),(609,85768081702974),(612,1712272),(615,2028466291749516060052333485178886),(616,4243192540849809039422),(617,2454456318477427859897789362421766),(618,481935193276989502),(620,1040433231030558895),(621,2332724718724998253256490438705158),(623,14942268070955837972498),(624,34458149440711615975153682),(625,2287643989510386352151),(627,118211795427442),(629,126454441230369),(631,120410953375858),(633,118211661160562),(634,120410684416114),(635,8338910223695174844530),(636,963886882650996851),(637,981901281160478835),(638,1035946124077547667),(639,71032915284528045936205938),(644,121510666264714),(646,3408030),(647,100953940049995807582715918),(648,511804786755282129721090455014657052999714),(650,842273747042017394),(651,8080642278821660410003),(652,819738699226284064),(655,968391028410359922),(657,579414578187675272742492520582),(661,103371643899066700337438802),(662,12618117929805699014681),(665,10551816850933027094545),(680,299615645461891783583664103471),(684,1044962121572728967),(685,2434136767347830231678982132613144),(688,14564376781),(691,106397794961004555527651398),(693,111829881506892948152139803),(695,12765664863547799822362),(698,71032472414033342697488407),(699,716157562768982109),(704,66195846712790655993757830),(714,995415927595483293),(716,968386083359498375),(718,8080642294216836841666),(720,500915584819723041118006952914951292125218),(723,104584406231574914311397402),(725,87420906299425),(731,194620672491619),(732,194621209362531),(733,194621209395299),(734,129208120270962),(735,68613440138143526198296711),(736,15436898419),(737,15705333875),(738,1035930181158953075),(743,127008761249990),(744,121510599205058),(746,968386083359834265),(748,123615100291544634567647238),(750,8080642278820653785222),(752,199018853261347),(754,10201727009),(757,121509458231453),(758,1040455769877454919),(765,10604183585),(766,13208413748962376736809),(769,13282160193960348811304),(771,87421510361223),(772,2292159901028889017358588934758434),(774,69823841746828046554751146),(776,842260551895662625),(783,15906463915),(792,8043748781876269080691),(793,1058472919313989746),(796,71032730754029767500349595),(805,581890458266250536891381235826),(806,3813882065300745560858799776979027927192846367),(807,1753174),(808,247616118703174372530829410332),(813,134705409843314),(814,134705409581170),(815,134704335839346),(816,124808731189362),(817,127008761110663),(818,134155586650226),(819,134154512908402),(821,124258908258418),(826,1675403390463148084),(827,433321934859509808119773667354),(828,16443416690),(830,134704402956403),(838,127008761127078),(839,18740527172059267785285654),(844,58638732080038228083064847),(845,4243237584543737692202),(847,3539006),(848,14351864145614343323654),(849,8633913992245169733770),(850,14499438098204019736582),(851,14647012050793696149510),(852,14315123789751604543522),(853,7305658334849497415815),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,3449143),(858,34155991687202664580775968),(859,3514655),(860,3547451),(861,3383358),(862,14315123812294747291714),(863,69521277926230652866773034),(864,14315123789751940145186),(865,10200817688),(867,3449113),(868,119852807954519),(870,5821299172063615574813113483239450),(871,3514653),(872,1441184319908610073),(873,3383583),(874,32438411829274),(876,702641815480746017),(879,14499591230488700059682),(880,262473513392659557448776220682),(881,14794739135668052885538),(882,3187043),(883,3187015),(884,14905419600110645796898),(885,3186983),(888,1040455770481934478),(889,247605539200129040543652315146),(890,500915750973232424705161973518060919259202),(891,842266599142613106),(893,13355960682153648021546),(894,2482238),(895,856725237389422654143160631322),(896,856725237389530740534217719834),(897,986403230916870298),(898,32342123342433154566053902),(900,100617259786279),(901,1017933926738837618),(902,102265051283517),(903,3383607),(904,3039543),(905,102815008792721),(906,986391685037809803),(908,3547447),(909,98968060395688),(910,3383611),(911,32989308665882),(912,96722588789153246166351904),(913,13208332681418425950255),(914,247606446115877198397983440924),(915,71032878246906568029356166),(920,3547457),(921,127005875388551),(923,3318099),(924,14942313105852063088706),(925,80273610948709),(926,15052993570294320398402),(927,711649014735487006),(929,1035908187906162790),(930,15053002578592818323462),(931,100061464215606),(933,522480785270915134),(934,10551816850933027127313),(936,414381199000584218),(937,3481935),(938,3514703),(940,1058466873409495179),(941,544759810254353795049513738282),(942,819738702582046743),(943,3383639),(944,3449175),(945,96768768655499),(946,3514711),(947,50033148280861),(948,129206173704365),(949,69823362077433436214272115),(950,3416411),(953,3514715),(954,7564079388915934544008),(956,80273610948720),(958,792340264944765192415224463392),(959,1504246260704862239),(960,6789108968389117878408),(961,702641815480746012),(963,80273610948728),(964,193520154026016),(966,11806425148020893351983),(967,66194370617440249982484502),(968,3948067152569081397310),(970,711647909720096798),(971,542279700448223087761007190156),(973,3383659),(974,3416427),(975,3481963),(978,573055446647536724749984978595671617896482),(980,33853944681719847509622818),(981,1053922586415644778),(984,14497275975),(985,986403780672684226),(986,1040451924875952282),(987,819742003263963166),(988,3383667),(990,3449203),(992,6862900449930501406768),(996,1040432129035550854),(998,544986138285834302),(999,15705358563),(1000,52174531574135881641439197620817240110),(1002,107212987293711),(1003,16443400371),(1004,118761685573767),(1005,396350854149652497),(1006,1040455773099180175),(1007,986403780672577695),(1008,3407934),(1009,981902925864427635),(1010,3473470),(1011,7158178972145177116786),(1012,27506272499037495259283487),(1014,123314123359370771865796633),(1017,792729752825061391),(1018,87421510361227),(1021,1058448728514576526),(1023,3367551376800435427685103380448792050972033058),(1026,810744701695393960),(1028,66499000698567076326113426),(1030,102816619479154),(1032,124259244089458),(1039,788217356501598353),(1040,2028404386284037923462673126735878),(1041,480369098068483409437768425609),(1042,10551803340134145040398),(1043,8633918500243380584595),(1044,842273747646120104),(1046,842272098110136459),(1051,3357640721874572009491),(1061,120410952908914),(1065,1040433780785995891),(1068,65893098771575330949005467),(1069,1053963273782313099),(1072,7969952822572371615880),(1077,96722699465110240505495584),(1081,98967590625448),(1083,118761685409906),(1084,14093852761),(1086,55012028466717430552936502),(1088,837749804301860922),(1090,1558304301049856026),(1091,1441184320109936669),(1092,8080592748572950388883),(1093,14315123807345938333762),(1095,981864992377716826),(1096,986399382491603098),(1097,579425458482892557694504747046),(1098,481935743771099198),(1100,2454431560583041301546289728946210),(1104,8080619744874295721998),(1105,6936818041063652671602),(1106,127008761389254),(1108,66196436616733962524680206),(1109,102816485294234),(1110,1630361895557636173),(1111,968374535870193809),(1115,101167351849095),(1116,69823546729544850863652978),(1120,990912325082046578),(1123,13087522849),(1125,4482892896340901601518390718070920),(1128,4462672394016559032512377516187662),(1132,86445391152376732155379726),(1134,55011732994507992415461408),(1136,963872582959571002),(1143,837770147146121331),(1145,100065222721584),(1147,117270269065076169429549090),(1149,98967590600871),(1151,8671010165468115255410),(1152,18777373906752778751630803302479175714),(1154,15975704552955713945614),(1156,95668183212179),(1158,6899902034917157068915),(1159,69520097640890996618289267),(1160,247615513207116276753844346902),(1163,1666451723256750181),(1164,64987289796530653948436616),(1165,87421711687819),(1168,4462669911486872350414054800588938),(1171,1441184320109912089),(1175,120411020517490),(1183,981833101439402013),(1184,102816686727282),(1189,846779546565165170),(1192,124256962101362),(1194,8338874179505261527154),(1196,986406527370879090),(1198,8670816494190054449266),(1199,508955140162969632),(1200,183626025746502),(1201,183626495508550),(1202,120410617389210),(1203,196819561537571),(1205,79172891189297),(1207,2629919),(1208,270246216292581401),(1209,126454038577241),(1210,34088887386144),(1212,10201464921),(1214,1657386792527921199),(1215,1558304301117038618),(1216,102816283074587),(1217,3449209),(1218,7932942225441410867314),(1220,36574286196931021798768688),(1223,3383599),(1225,108203325485551235583762470),(1226,990912327095312498),(1230,508955141102370830),(1231,544999332492329016),(1232,819754099772031033),(1233,48383880839200),(1236,3481959),(1237,1058472916629209118),(1238,4464634545523806371902),(1239,12282380345),(1240,32989308600346),(1242,7464506124238155085720052270759980),(1243,508963937866727472),(1244,950361788238839923),(1245,58639839069350577887559794),(1246,3547423),(1247,32947139713123221101887532),(1248,269902968788123804504984715298),(1249,1058448728514674830),(1250,11142297321521979711530),(1251,990912328974811250),(1253,4766925866810822756533348409401358),(1254,58639839069354975934070898),(1255,1441214006924009504),(1256,119857237327965),(1257,3506238),(1258,71946493676244855658828510660783128590),(1259,85769423659067),(1260,96722109187342873920225336),(1263,15839617219),(1265,10551929453568162258958),(1266,34156139261155254525624352),(1267,761200153763561526),(1268,1040440377856114857),(1269,11142315338119512449038),(1271,544983389036855328),(1272,7896044177063005339680),(1273,1504261105521393734),(1274,36574175408367542355755040),(1275,124523824041323385225347104),(1276,1044962121572802695),(1277,1058448729051603058),(1278,1396182408629731366),(1280,534855084408654759800486330503),(1282,2629947),(1284,102816283861146),(1285,1504264404861640778),(1286,963850593868234838),(1287,792729753027223687),(1288,129206643695786),(1289,1441184870067208224),(1290,3514721),(1291,12987345580992682737696),(1293,707150362641645626),(1295,3416379),(1296,6862904954082770862138),(1297,3440702),(1298,3481903),(1299,725166960912760856),(1300,14765744323),(1301,12654984380961251581974),(1302,61146921975065661993044060364001869858),(1303,128104850071694),(1305,107214867447922),(1306,842273747041992818),(1307,819735405792378934),(1308,193521630511136),(1309,463901001410535438),(1310,3547439),(1312,70730241085215083955568755),(1313,127005875388591),(1315,117659958714422),(1317,6936818044912748806259),(1318,4462667441652123926058495919726737),(1319,12148154512),(1320,102815075917971),(1321,851283145856974962),(1323,34088887451696),(1324,8523413682232025497734),(1325,1058448728514699406),(1326,1058466873409265803),(1327,120409073901710),(1328,120411020517523),(1329,873798942822842502),(1330,842260551895662682),(1331,8670811988390866919538),(1332,96217939001483),(1334,1761475),(1336,62126433886240),(1337,8671010148973158686834),(1338,120407261962387),(1340,134155183431741),(1341,202317723697169),(1342,968389373974544398),(1343,1058473471284396146),(1345,71031291804385585078034547),(1346,1040432130981970062),(1348,56524034345510701504708722),(1349,102266795671609),(1351,842260551895662704),(1352,968374534997622918),(1353,8633787858466026315806),(1354,1504261105521393678),(1355,124807925784691),(1356,716157562769244193),(1358,842269899086766219),(1359,118211795427475),(1360,279240771163570190),(1361,102816619380850),(1362,102816686727315),(1363,3481969),(1364,120409073991837),(1365,6899902032168378056819),(1366,6494024117452704669832),(1367,87421711761561),(1368,12416630957),(1369,14497276099),(1370,87971601817747),(1371,65289669010057027776749704),(1372,544992735422562360),(1374,117570471193471488694116358),(1375,65893393987035604224016527),(1376,7969714102104837218440),(1377,2170465435547780508135207559380998),(1378,13872496542212319518776),(1379,3416435),(1380,91277847263391892178780174),(1381,11806735945873339318304),(1382,10201014327),(1383,119856431841313),(1384,121508585685146),(1385,990912328639144095),(1387,129207784136843),(1388,129207784038539),(1389,981904029939548275),(1391,842273745229897842),(1392,1657386792259026961),(1394,990912328639144083),(1395,103915594293390),(1396,896319142465953906),(1397,11585073225236054728730),(1398,13355929156955450859567),(1399,842273197487636595),(1400,788222854663643278),(1401,8080637785666051260531),(1402,481918149437308975),(1403,14698438810),(1404,7158178969947428929650),(1405,102264782659642),(1406,120409074057373),(1407,783705504160907296),(1408,9664077871),(1409,544749838977813500052443857011),(1410,8043618172539943247899),(1412,3449191),(1413,118211594215559),(1414,66195846802871445708161179),(1416,14430126281),(1417,120410617782426),(1418,120407194755214),(1419,127008761045127),(1422,1058442130840871051),(1423,15052993573043837698114),(1425,8486326528306452881555),(1426,1058472916428152946),(1428,837770147750010995),(1429,119311374540934),(1430,1040432130981781618),(1431,8338910223695779127410),(1432,129207314784410),(1434,128652524994593),(1435,7261682063565781206096727329161263),(1436,193524247789656),(1437,119857371365409),(1439,1441182120080048145),(1440,100617461899411),(1441,50583440965664),(1442,10551929453568162258970),(1444,247615514018863101733507317766),(1445,128653464518689),(1447,7932942225992777457819),(1448,100617462104217),(1449,26599319789814406535397390),(1450,102816283877533),(1451,10551803340134145040406),(1452,87421711687822),(1453,6457072074813548388382),(1454,986406525491798130),(1455,129207784661197),(1456,15827824379233628250182),(1457,202317723697199),(1459,193521630543904),(1461,67962582269071984779177599206112337934),(1462,26296202859679909463449626),(1464,202317723697256),(1465,86871888822305),(1466,193522167259168),(1467,12765664862997775466522),(1468,1245217),(1469,396364600662540310),(1470,409860003831472150),(1471,100616656593031),(1472,31133049948863736691679246),(1474,837717913363759136),(1475,10671570977),(1476,396364600662482975),(1477,1053908291220725859),(1478,62126366629905),(1479,32438948806682),(1480,837732760126152755),(1481,279253966913945622),(1482,4464503913093844582425),(1483,1414190210337841178),(1484,14497112150),(1485,109413756493959),(1486,62128313057312),(1487,7932924197847889485967),(1488,36574286156376083284811808),(1489,1540287703315832914),(1490,120906233092572646318964786),(1491,13208413754460270772294),(1492,12282372265),(1495,36271648796553706417479720),(1496,10604380193),(1497,34088618950688),(1500,279240771163602966),(1501,128653061865505),(1502,123616354638624696366809105),(1503,10738720783),(1504,4243233054552609906714),(1506,63475173115656505253150776),(1507,127008023134343),(1509,156546505979496182317536164062762849533983),(1510,1040427732532715665),(1511,34088887451680),(1512,100957333674372041076719688),(1513,7158129430352400441490),(1514,2028466291749552949036331521163270),(1515,10469965857),(1516,1288055334098952214),(1517,747786514375157185341655736334),(1518,87971601719431),(1519,102265050841121),(1520,747785303825726813419417763887),(1521,14497275987),(1522,12618090917005437362198),(1523,118211594018951),(1524,901329760518984575619112189995),(1525,1441185969646010393),(1526,62128581705790),(1528,1666456664415027250),(1529,118761685852295),(1530,767579045237236939775961128998),(1531,1062978719844090065),(1533,8043483025513359327264),(1534,517946396431851546),(1535,279249017567961114),(1536,183624683593798),(1537,127008090284167),(1538,107212988104737),(1539,1012735900393173226457181380626),(1541,846779546028187787),(1542,1058449279075721355),(1543,1062978719373934731),(1544,101167351947411),(1545,1441214007192444960),(1546,1058466873409249419),(1547,120407194837145),(1548,127008090284233),(1549,120960977158219),(1550,4464621029226292166712),(1551,86868935172111),(1553,126454307012641),(1554,50582904094752),(1555,792352656692724705340506439712),(1556,13651113095329265180691),(1557,87971601793039),(1558,8560329705972183711912),(1559,986406528108871734),(1560,6899902034917492613235),(1563,120407261962397),(1565,1040427732599824519),(1566,13577844094016550699079),(1567,102816619479187),(1568,7969817691493806317713),(1569,10738720795),(1570,4243215057748501389374),(1571,581901641973834159522176966794),(1572,109411734719749163661615131),(1577,53199119357155448965939336),(1578,163425616307353245215308726278),(1581,1062970472500002995),(1583,127558851780647),(1584,508940846511808544),(1585,15089945614031377539106),(1589,86441553801713007995387935),(1594,14630469713),(1597,1585352836915658780),(1600,124807254859944),(1601,4464621020978277187616),(1602,12618090910408166268950),(1604,12618090910408166268998),(1607,1504313883556110423),(1609,119857237147681),(1611,4026990623),(1612,15638143153),(1613,1040428282691068039),(1618,1058448728716075162),(1619,121501940957216),(1620,12214476854),(1621,1058449279075868826),(1623,66496823744058005826723980),(1624,6973711533054328791094),(1625,120960977551507),(1626,1040455770481967273),(1627,66196437098682903925309578),(1628,1630361895557619754),(1629,819742001720664094),(1632,4169360518110651875359),(1634,3506207),(1636,118761685377159),(1638,1040428282691272873),(1639,103366643761299),(1644,193520221134880),(1645,846779546229489707),(1646,788217906391629969),(1649,126458267320454),(1650,126458535796883),(1652,463919145969762326),(1654,48383880814624),(1655,127005942538415),(1656,7158124910807975280774),(1658,1504330924509675534),(1659,1666447868322136114),(1661,1062978719844090060),(1662,1441184320109928477),(1663,279249568330498086),(1664,11437499272096421175334),(1666,1040455773166362759),(1667,127008760782983),(1671,120410080518298),(1672,120410080534685),(1674,12282355879),(1675,916146359274931756155043266610),(1676,103916399558768),(1677,1504258906229702670),(1678,25840670990358),(1679,837756402579406875),(1680,183626025746446),(1682,788217355763310608),(1683,986391134678106271),(1684,96218006151303),(1686,85772108242972),(1687,711653962940539014),(1688,842259452384034928),(1690,7158183480145401471146),(1691,129758144512139),(1693,100617260753031),(1695,96217939001479),(1696,119856968712281),(1697,1040418382992457758),(1698,13577839586018541125680),(1699,842269349196808334),(1700,1040455773099180166),(1701,824250002012627091),(1707,101716571013289),(1708,87421443252359),(1709,12349530287),(1710,13577348635934797389872),(1711,11437499272096421175318),(1713,995415378779332754),(1714,1053962723422060682),(1716,8634062633022300250250),(1718,6420183094663736017030),(1720,129207784300717),(1722,7158178969948368552070),(1724,7969898749689559416977),(1725,12064621012759039246370),(1729,981886980864598043),(1730,15638143144),(1731,15638143161),(1732,13355929156955920621615),(1740,96768767614991),(1743,517946396431958042),(1744,127008760987814),(1745,828762947488833683),(1747,788217906391654539),(1748,8043483056849977589792),(1750,127558851551271),(1753,8375664084311025746090),(1756,2028404387190879880142831814443039),(1758,878282200948195414),(1759,1597526),(1760,9135121242309525917839832591471040145752812765190),(1762,1035927977369919527),(1763,8486213886632144527393),(1764,124806650757288),(1767,65893947393870761792094364),(1768,13872496542763753201720),(1769,8670843516337842946223),(1772,120410080764061),(1773,2069053383298060412922936460328966),(1776,102816485359770),(1777,40686628356110),(1778,846779546028318867),(1780,1035930730914758803),(1781,8043618185727237677083),(1783,102815747006621),(1784,8043483057952845250653),(1785,15975528947754618576910),(1786,86871888494625),(1787,128653330300961),(1789,56826413324833400894414988),(1790,1035927977906790439),(1793,1504242962169978911),(1795,11437373169657520111647),(1798,747675612596985927),(1799,747675611052884017),(1802,12618036865013211652127),(1803,87421711687815),(1804,3506223),(1805,101716705263788),(1806,62870562861605474578579596),(1807,66524144861216),(1808,1062978719843836079),(1810,856711332602670283501880361034),(1811,1950125162796302374),(1812,1441218405373280281),(1813,3357586677029776121870),(1817,96218006151313),(1818,117570471175457090184601610),(1819,102815075917981),(1825,10884029392041627942946),(1826,11437526291494759424041),(1828,127008761110703),(1829,1058442681200550027),(1833,409871550515511325),(1836,66195846811884692344004763),(1837,503637843795665278203456558679590902759458),(1838,549957784193497929607120731413282958934050),(1840,515036254908655010448426500232),(1841,11585037196439035723823),(1842,1585333595462623264),(1843,1585333595127021600),(1845,986391134476689543),(1846,113652751966364216383176756),(1847,193528878473248),(1848,481939041164967978),(1850,1053944570674798635),(1851,3383355),(1852,986403777719517217),(1853,100066027577372),(1854,11806461172968749006865),(1855,193522100305952),(1856,1053953923772194957),(1857,34088149114895),(1858,13208332681419566800943),(1859,87421711704209),(1861,1179729),(1862,1360149213027319846),(1863,819741997224288271),(1864,3959816221),(1865,10551929449170115747865),(1866,824254950418817166),(1867,589388002770738416113124974973249449615389),(1873,100065222270992),(1877,79172353777679),(1878,65889888668765151050661916),(1879,15052993575241854238749),(1881,2351151),(1882,206716307021912),(1883,279256165937053721),(1885,12765628834200420835359),(1888,8043618172539877081231),(1889,819741997626818590),(1890,128657491845263),(1892,409869901449396250),(1893,846779545893945483),(1894,8117346603139205382289),(1895,981871590655615111),(1896,279240771163602958),(1897,36574175408367542355623953),(1898,886435798775263908915116384346),(1899,66498483964537087903039633),(1901,100066161795102),(1902,12214730809),(1903,1053944579064004651),(1904,65976603754528),(1906,118477903405421912725274630),(1909,508940846780121105),(1910,544997681010171936),(1912,517946946456313882),(1913,10470162465),(1915,8634098644228005576842),(1916,1693419987324821559),(1917,8486322015906839584791),(1920,12482912314),(1922,6774587281134563412350251209130054),(1923,86441406101657428185833501),(1925,6641625099887354978334),(1926,98967590600816),(1927,111829881506892948957519927),(1928,50031738830877),(1929,9664659489),(1930,33853022344527157685223464),(1931,65288709684773108353015944),(1933,1558304301049438237),(1934,104580717310647218387501087),(1936,13872987473606244515896),(1937,1053944575439527979),(1938,1053944574902657067),(1939,837756396002205711),(1940,725166959234351120),(1942,10201464865),(1943,10604445729),(1944,126451354099783),(1945,15772180650),(1946,684626316318416912),(1948,702645110928244798),(1949,129205704024239),(1953,96722736381154319212675104),(1954,4464621029226359275576),(1956,10603864094),(1957,4243161012903638188054),(1958,8080381054647694049400),(1959,1035937327380496551),(1960,4464621029225822404656),(1962,463903200903553035),(1964,83569058234400),(1965,117657945636953),(1967,8523269561548874596490),(1970,69520097474238018390523960),(1971,87971601817739),(1972,79172890648591),(1973,32438814507037),(1977,981870490338172944),(1979,11806600820292332257335),(1981,8634112156672665083962),(1982,91277847448039477437923375),(1984,7158178974346951868550),(1985,14905446625006609326090),(1987,391858252256100374),(1992,886401642377635721902182293551),(1993,108203325485551235583762519),(1995,14362214489),(1996,117660227149882),(1997,119854821253149),(1998,10604118049),(2001,1504264404861640718),(2003,3210012722241076453390),(2006,87971601719435),(2007,788217355763310625),(2010,544997682687893536),(2016,842260551761551505),(2019,96217938993297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0c11c83331049 0xf3c3e086b705e2 0x274c5dc871f1362 0x23b4438893b113e) (w 0xb346fa870d10a2 0x2d41e8823980a2 0x5240ad81530246 0x34041b3895685e3)) (q (w 0x11c35086a90416 0x37d45dc882501f2 0x1adc35983b7076a 0x274c511871f1b3e) (w 0x24ec44f80b505ee 0x23b40a988710246 0x25240a4885102b6 0x14416682f111ae))) (q (q (w 0x1e403f83f88667 0x2d1436b87611e62 0x2d41ee891f01fa 0x21c40918565113e) (w 0xccc17888d702a6 0x21c40918ed1059a 0x54c0ec805102a6 0xd0c38f42f18292)) (q (w 0x1c344768bb9079e 0x290c46b833380a2 0x56c0658123054e 0x5246fa82f110e2) (w 0xe6413f415382a6 0xbc60a9884a854f 0x13d40a98ca70af9 0xe5c02882f11f2e)))) (q (q (q (w 0xbc627a815312ca 0x1445bd84a31345 0x3bc5508f5b06cf 0x1440dd891f105e) (w 0x1c3468f871e81df 0xba40a9896511da 0x188415e43b5819e 0x1c474588a0876f)) (q (w 0x29d40d581ad03a6 0xed60678153076a 0x16141e8cf5b1671 0x54c35d877b0afa) (w 0xf5602883b5019e 0x338a1ebc7b519c9 0x3a2c2d743eb8f6a 0x54c1f583d487f3))) (q (q (w 0x21eac0cf000e 0x1aec18687291e86 0x118457243eb80a2 0xf540a980cf1626) (w 0x3be07788708867 0x1444388c1f1f4d 0x6940e98f5a88b3 0x422c84c31ada)) (q (w 0x235c5728585000e 0x54c067800d061e 0x14442881c5123e 0x118434b8caa88c3) (w 0x346b28ae512ca 0x10cc1ea8153019e 0x3418782a687ab 0x8e668f8238854f))))) (q (q (q (q (w 0x44a786fd13d5 0xd3c4ab443380a2 0x54c1ea83a4869f 0xeac12a845288c3) (w 0xa940a987b50a2e 0x247c1a78ae488a7 0x14435d877b08a6 0x25c7e080e2869f)) (q (w 0x297c19e851d0302 0x2b4c006800701a2 0x12bc16280b281c7 0xcf60288eb68303) (w 0x54c23080e3069d 0x29447ce40e3854a 0x2071c0e3035a 0x54c00680e3196e))) (q (q (w 0xc0c41740e380a2 0x37d422c8e9311ae 0x274c35b891f078e 0x144652800110e2) (w 0x13c423082f10d2e 0x1182181c15301c6 0x87c578434f9a32 0x14cc00080711016)) (q (w 0x274c35b84591542 0x114e028887101fa 0xd3c22983c71be9 0x235c07e852f1e62) (w 0x11844388303054e 0x38c278891f099a 0x1440a989d30eca 0x20bc7ad81c8854f)))) (q (q (q (w 0x1c4c60b880b0393 0xae44a4430380a2 0x1c04b82a50222 0x13c448f82f1001a) (w 0x2c5403889d30eaa 0xa9c693829501c6 0x3c5214ac05108c2 0xb1c1b5843906de)) (q (w 0x7dc25885290b1a 0x3d6c1e882b117d6 0x119c7e08001105e 0x6b41818851052a) (w 0x349c0d2807104aa 0x1d9451282a7162a 0x274c3f287290ef6 0x1334278891f0d76))) (q (q (w 0x11841d6815301c6 0x253a071c3d500a2 0x300461242958b6a 0x2c7c10b84b10842) (w 0xd9c35686af0dde 0x2ee4550813300fe 0x1444e987551a3a 0xd3411b81bb059a)) (q (w 0x2d45118b930d66 0x23b417b893b113e 0x247c07e82f101c6 0x119211bc05110e2) (w 0xec3c082c518a6 0x307c6f983d303aa 0x3400380010132 0xb34438893b113e)))))) (q (q (q (q (q (w 0x1a43cb42a780a2 0xa9c1088c1f1be6 0x34415784ed0002 0x6ec34f823901ae) (w 0x1c077823711ae 0x38c0a980b5002a 0x1441ea887105e2 0x13c40a983d681a3)) (q (w 0x61a068c0d101df 0xeb406b81cf0b36 0x3440718bcf079e 0x2e1c76e805102a6) (w 0x8de0a980d1067e 0x2c5404b83b5055d 0x8dc46b8a7503a6 0x344071800d000e))) (q (q (w 0xb1c25a8f14846f 0x3a440fb858d0b1e 0x24241b7885107a2 0x6b4368877b0002) (w 0x39dc39480d114ea 0x8dc41780e311da 0x8e602880ef123e 0x8e42338e8b03ed)) (q (w 0x29d40d680ef123e 0x39dc3bd80d102a6 0x8dc41780e311da 0x73c4e883f881a3) (w 0x3445288fc1035a 0x3be365810681c7 0x16b435d8bcf1d22 0x227c4e881c50b5e)))) (q (q (q (w 0x2144096870d1276 0x144166892d11da 0x38e55780e301a2 0x1dec0a9c0510d75) (w 0x7de2bb80e381c6 0xf3c74880ef0ecd 0x1c341cb84c30d76 0x4fc476885103ee)) (q (w 0x1c0718123151e 0x344496893b113e 0x16b2071c051059a 0x2ad2077c9d1037e) (w 0x68449341bf835a 0xe1c428870d025a 0x68602886bb0e52 0x3ba0fbc363124d))) (q (q (w 0x1440e440ef9eb6 0x2ef43f641c99016 0x202c1648b3f0da2 0x1ca455a81ad03a2) (w 0x20bc49d889f0d76 0xb34068892d01c6 0x25441c2423780a2 0x38c74381c88473)) (q (w 0x3a2c24489a28393 0x1d540df81c9115e 0x4fc11b88d713a6 0x68441741c980a2) (w 0x34449681c901c6 0x1aec39481f68343 0x72442880e3105e 0x68602881a111ae))))) (q (q (q (q (w 0x12c41dc83bb1e29 0xdbc19e854f0aaa 0x21444e88f39184a 0x3400380970e26) (w 0x6ac06880e3105e 0x6b4085800102a2 0x1440d088ed14a2 0xeb466d82b4812f)) (q (w 0x14434f8bcf147a 0x2a9461f835d040a 0x1c404b88d7061e 0x29440d58001035a) (w 0x68447681510216 0x2d544e8409780a2 0xc3c0e4cf2d1686 0x3d6c0d088ed01a2))) (q (q (w 0x7de02880e3012e 0x1d747a587e70391 0x25c48f8f5b03ee 0x24b40068015000e) (w 0x68447680e301a2 0x1444cf409780a2 0x1c0a383528343 0xc4a0e4c00d002a)) (q (w 0x7de4768d8305ee 0x8de2318be91971 0xaca153c05113e1 0x14415842af80a2) (w 0xace02882b48563 0xfba15ac05107e1 0x1440cb42b980a2 0x66e028819a832f)))) (q (q (q (w 0xd220ccc0510331 0x1441a542f180a2 0xc4e02883ec8607 0xd1a19ec05113ed) (w 0x1441a6434780a2 0xd2e0288aa08693 0x2d0a1a6c2cd1585 0x1443ed434f80a2)) (q (w 0xdae0288b9286a7 0x1fa21b7c0511729 0x1445f643b580a2 0xf560288a2287a3) (w 0x1f921ebc0510fc1 0x14444a43ed80a2 0xfc616686a687df 0x1ab2001c2cd0005))) (q (q (w 0xb3435743f9859a 0x116616686f488a7 0x1ce2230c2cd0ca1 0xb344454467859a) (w 0x123e166873c8913 0x1a82203c2cd080d 0xb3435244b7859a 0x132e1668c068987)) (q (w 0x1d32276c0511771 0xb3432644f580a2 0x146e0288c448a2f 0x1762000c0510001) (w 0xb3462a451d859a 0x150616688988a5f 0x1d2a1b4c05106d1 0x144612454b80a2))))))) (q (q (q (q (q (q (w 0x49616681248a9f 0x38a22aac0511359 0x1446f1457780a2 0x16be02889748b53) (w 0x20822e9c2cd1c69 0xb3455e45d9859a 0x181616689be8bc7 0x3aba326c05119fd)) (q (w 0x1447414651859a 0x19a60288ec88ca7 0x19ee166805116d5 0xca209dc2cd0275) (w 0x3d12194c2cd00a2 0x1443ff468580a2 0x1a5e0288ab88d17 0x2e7234fc0510d69))) (q (q (w 0x14464146a180a2 0x1a9e0288f508d4b 0x2b2a04fc2cd013d 0x1443be46ad80a2) (w 0x1ad602887508d5f 0x14ca1e9c2cd07a5 0x144390453380a2 0x1b2e02888d08d77)) (q (w 0x2eca36dc0510f99 0xb344ea46dd80a2 0x1441668dc08deb 0x1c5e02889f48dfb) (w 0x33a216cc05105b1 0x1446dc472180a2 0xb342ad4735859a 0x5de02881768ab7)))) (q (q (q (w 0x39c239cc2cd163d 0x144613473d80a2 0x1d3602887908e97 0x3a5a3a8c0510f1d) (w 0x2d4a3b7c2cd00a2 0x1447a1477180a2 0x1e3e0288da88efb 0x3d623c8c0511dc1)) (q (w 0x14457f479380a2 0x1e860288eea8f2f 0x3b4a3d3c051179d 0xb3408347af80a2) (w 0x1ed602889e4820f 0x38aa17ac05105e9 0xb3436647bb80a2 0x1efe028886a8d9b))) (q (q (w 0x31823e0c0511b8d 0x1440dc47cd80a2 0xb3402887ec8373 0x1f6e0288f768fa7) (w 0x5e23f0c051136d 0x1444e5417980a2 0x1fa60288e0e8fcb 0x20da3f6c0511151)) (q (w 0x1445ff47ef80a2 0x1d9e02887668fff 0xbce166805105e5 0x996166805104c9) (w 0x39235ec2cd0d79 0x14434740e5859a 0x1d6e028875a8d1f 0x27ba26ac05109a9))))) (q (q (q (q (w 0x1440ce481580a2 0x1e36028878c833b 0x2fea1f4c05107d1 0x1440fd481780a2) (w 0x1466028851883f7 0x2e8218bc051062d 0x14416a481980a2 0x20760288c1c85ab)) (q (w 0x19da410c0511f0d 0x1445c2467780a2 0x134e02884d29057 0x1afa34dc0510d35) (w 0x1445e246bf80a2 0x20de0288ac89063 0x295a41cc0511125 0x1440d8483b80a2))) (q (q (w 0x1d1e02887468363 0x20f616680511795 0x1342095c0510255 0x14409344d180a2) (w 0xb3402880c0824f 0xb3602884e28183 0xfea1fbc05107ed 0x14425d43fb80a2)) (q (w 0x138e02886988977 0x2402304c0510c11 0x1447a5469980a2 0x210e02889109083) (w 0xc32435c051127d 0x1c64181405180a2 0x235c0008dc503c6 0xf361e6884a861b)))) (q (q (q (w 0x1dec084816d0b59 0x6bc36b86d30d8e 0x6ec1b180ed12e2 0xb8c19a8f0c8213) (w 0x2b43e7800105c2 0x1b2c248846b183e 0x165c24587b31016 0x14ec20d843106a6)) (q (w 0x4244178411082a 0x212c091814f10a2 0x2d74485818f0376 0x203446b892f0a7a) (w 0x21c2056c4ef1616 0xf345ae80ad14be 0x416282c0815b 0x255c0288e1f0213))) (q (q (w 0x6be0e0885082db 0x1c4c57c8c1f0001 0x1d544e88e8b19ea 0x253c0de83ef09aa) (w 0x24b44858435018e 0x14e4266841b015a 0x27441f741c18a6e 0x41d6894f1816)) (q (w 0x14439882d507d6 0x1540f188d71dba 0x704215892d12ae 0x133427980eb0ef2) (w 0x70605685390a6e 0x2ba4019816d11ad 0x14e40e083891992 0x6620b6c0eb015a)))))) (q (q (q (q (q (w 0x12dc09887ef0942 0x1af4389887107f6 0x3a2c25a88510d6e 0x8bc43581bd069e) (w 0x14f444f893b0032 0x3ac056892d02da 0x2be455183828383 0x242c43588511a62)) (q (w 0x5b429e80eb015a 0x26043d340ad8382 0x7060c78b0482db 0x29ca198c6110661) (w 0x42c088433584f6 0xe261c682b08707 0x28f40cc838d8572 0x38640f186b70e62))) (q (q (w 0xfae2668820879b 0x16bc18982dd1d45 0xb4a1f7c1e30e62 0x1b7425a832b0512) (w 0x20540d08697192e 0x13bc2be448b8376 0x184601b87748923 0x14ba363c0cd0309)) (q (w 0x118c65c8613050e 0x1b2e3518000850f 0xb3e16780750561 0x1e9a36bc3d303c5) (w 0xd743d34775875a 0x132c60087389117 0x1682449c0f70a4a 0x16bc3d6823d075e)))) (q (q (q (w 0x16860a987e10dba 0x19cc06982ef0659 0x101c36f83af06da 0x34e10a86ed0986) (w 0x73c0a08d290ef1 0x2d4073882f155e 0x1aa42e984b710e2 0x24ec476870d075e)) (q (w 0x12c1c940e7913e 0xd0c27642158722 0x1ef422242ef8e3e 0x1b742da83b11352) (w 0x387c2d783ed07aa 0xcb644f893b129e 0x173a1a1c4b70d51 0x217a203c40907fe))) (q (q (w 0xf2c0c644458376 0xf941c8467380ce 0x78c35986b91abe 0x1932386c2f707aa) (w 0x7b42e7489585a2 0x173e0f4840907fe 0x1a6a44cc4b90fd9 0x225400042f385e6)) (q (w 0x28dc3bc8001041e 0x1542e7874304aa 0x282c48548958b9e 0x1adc46c8dbc913b) (w 0x14fc5a448a1837a 0x135c0ce83b50a86 0x1d9435b84210a36 0x4021dac1bd0ee6))))) (q (q (q (q (w 0x114c36283b50fa6 0x367c5c782fb0986 0x9dc440813716fa 0xfb43cf86fb120e) (w 0x7a439d81dd04aa 0x223c2e78743112a 0xbee2018ce28203 0x283407e87390e41)) (q (w 0x118c3f7845305f6 0x2a2479d8a370f56 0x28543c4873b03ba 0x1d0c0f48895037a) (w 0x2aca17dc88f0b9e 0x31ac1238a0d0a7a 0xc84001870705fe 0x2df45c789b10176))) (q (q (w 0x1adc17d8881026e 0x1cec0ee8255037a 0x1e408081e9111e 0xcfc4aa400380fe) (w 0x4060f4840303da 0x173c08080551191 0x227217dc1e90203 0x28340de84630eaa)) (q (w 0xbec79d810b0f56 0x218c44785cf0e86 0xbee44a81e90006 0x119c5a487c50271) (w 0x15142a1853f0142 0x135c5f2801d0f12 0x2a4450684210a36 0x1d943aa873b03ba)))) (q (q (q (w 0xf543de81bd0ee6 0x367c09181aa8143 0x9dc44080a1146e 0x1dec3cf86fb120e) (w 0x218c17d815307da 0x173c3a182550006 0x7a444a888f00e2 0xc0d68bbe8007)) (q (w 0x28460281e88143 0x2d9c48540038006 0x6f450a8a290b0a 0x2860f48003180a) (w 0x4e6514859b02c9 0x48c0a286d50f05 0x1f7c440825515ee 0x100420180a105f7))) (q (q (w 0xbea001c1e90006 0x2860f484010806 0x66217dc1230331 0x1adc57b81230386) (w 0x28439f8003037a 0x10842d440a183d2 0x2a240e188a085ff 0x42c12a873d0b6a)) (q (w 0x1d0c23182ff141a 0x3cec3d580030b9e 0x284447889503d2 0x4060f48101076b) (w 0xf6639f81c307b1 0x2a4405882450461 0xb1450681d10582 0x191c68d87fd1a4a)))))))) (q (q (q (q (q (q (q (w 0x131c31584b914f6 0x102c20489df0ef2 0xf6478887830e86 0x1e7c08086fb120e) (w 0xfb435b87550f5a 0xed444081bd02a6 0xc2e7874304aa 0x7a444a80a1111e)) (q (w 0x20bc798852c8007 0x1a4c13c8c0e8203 0x2e4446b423194ba 0xed61ae86dc84f3) (w 0x28e419284430209 0x1ca43bd82b9056a 0xf6626c8cee820b 0x10265758a0505a9))) (q (q (w 0x194c1a2816d0331 0x5b60de86b7059a 0x12c4254847d0a9d 0x41223ec1bd0eaa) (w 0x13663248647051e 0x1ba4296ccef0001 0x33d463a84aa8b53 0x10ec25b86bc8b9f)) (q (w 0x15a425384a90042 0x3b92098c3fb0262 0x153424445698986 0x1adc1fd85d3048e) (w 0x8d416f4653837a 0x387c4fe83af0762 0x1ffc00042df85aa 0x1b5601b83388d8b)))) (q (q (q (w 0xcbe19d832f0ccd 0x26c412b825d0bb1 0xe4e0f186b90726 0x14da335c4cd0cd5) (w 0x682070c0e110c2 0x10ac10845a58b4a 0x1cee23688908e0f 0x19ae0f6866b0d69)) (q (w 0x43c004865f0545 0xa146bd84288547 0x68441d843d0656 0xd940ef82070d2e) (w 0x12ac75a82af0562 0x78c3aa87cb147a 0x6451d8e1902a6 0xa8c1ac46b580e2))) (q (q (w 0xa2c5bf837906b6 0x6b45808e8b0d6a 0x3c4c779802f0052 0x82460b87e30a7a) (w 0x14e42cc8be71de6 0x34a400080070a42 0x22e018808b035a 0xa8e29c8adb0a75)) (q (w 0x2a22ccc1cd100d 0x6a2058c0b1092e 0x1792045c1ad0116 0x1052045c08b0b56) (w 0x271c7978bb10c22 0x24bc045800b035a 0x157c79745ab96ba 0x76449785ab0b2a))))) (q (q (q (q (w 0x18e22cac08b0016 0x17bc2bc8bdb0b82 0x1c40038be711de 0x28f40008031005e) (w 0x2340a7859503c6 0x1a405980ab058a 0x6b40ec800b082a 0x22c5d88f2f006e)) (q (w 0x105403480b31932 0xdc0d681d90016 0x15e60458bb11e5e 0x224422d8d211f39) (w 0x1c42bc81bd0eaa 0x157c20a80690156 0xdc0ec800b035a 0x15e60458f2f1762))) (q (q (w 0x624124829b0011 0x10b455b45958166 0x1a403382110012 0x3324055442d8016) (w 0x46408f80dd085a 0x2ec401b85790daa 0x22c0d68f2f03b2 0x2ec40d68a008af3)) (q (w 0x16ae0458f2f0116 0x10b2308c08b1e5d 0x1b5408f811901ba 0x16ac3088bb1006e) (w 0x382216c08b035a 0x10b45b98173006e 0x3860458007035a 0xb140388a3b09d5)))) (q (q (q (w 0x22c5d8808d0002 0xd640b48594885b 0x17bc216828b15be 0xc401780051932) (w 0x82417285790fc6 0x234059800717ce 0x1a40d680370156 0x2ec40ec800b082a)) (q (w 0x22c797808b01c2 0x3860458bb0805f 0x22c07080371e5d 0xb0c124829281c3) (w 0xd6c1bf41698582 0xa6c34e867d0cbe 0x2c40b482491c36 0x8441048033092a))) (q (q (w 0x104429b8cc90a72 0x1b5408f811901ba 0xbc0058007035a 0x3cbc5d881d901c2) (w 0x1f0400041198116 0x90c50785ef0413 0x63419b80090492 0x6b40878d870ce6)) (q (w 0x125c2e881d9095e 0xbc0058bb1082a 0x43e0458f2f0232 0x6f43aa8a951675) (w 0x9f403886271696 0x140d68a0f0162 0x90401a427d9762 0x1c0c004827d014a)))))) (q (q (q (q (q (w 0x12bc0ba83c70796 0x45c06d8bb1092a 0x29679781d9035a 0x2484275855501d5) (w 0x19f432d84ef114a 0x36c052869d0cda 0x6b4298810f022e 0x14f40ec80e1000a)) (q (w 0xdf42fd844f0ba2 0x157420a8495092e 0x3cbc08c802f0016 0x262407540a58116) (w 0x1434e89210cda 0x17ec29e81d9095e 0x17442bd8495092e 0x2f9c05882c506fa))) (q (q (w 0x13ac0d6841501c2 0x1574052853b0862 0x22c5d88f2f0232 0x822075c02f0016) (w 0x45c06d800905c6 0x2ec40ec8f2f035a 0xcdc1248008821f 0x10c407583cb021e)) (q (w 0x2945f3853b0162 0x76407084af035a 0x3cbc08c84151762 0xbe017800b0116) (w 0x76427881491cf1 0x70c0a68d0e8117 0x2960ec802f0116 0x2a4058c249023d)))) (q (q (q (w 0x1054108800f0076 0x11b406d80dd1d9a 0x19402b814d00ba 0x6b404581c30b36) (w 0x2ec40ec8f2f005e 0x1b0a02bc0a50802 0x15c045c1cb182e 0x68c04386d8814b)) (q (w 0x29d401780a51de6 0x1b62052c057035a 0x29d40528157028a 0x15e01781ad00ae) (w 0x39741fc820d13f9 0x3ad46718e450bae 0x1f2c017853d17ae 0x1ef40f1871902a6))) (q (q (w 0x95c12e800107aa 0x367c17b8bc103c2 0x59c06680b50246 0xaba052c00100ae) (w 0x1d5451e84ab0302 0x23ec03581bd03c6 0x81411181150836 0x352c6d18b230a76)) (q (w 0x6b4052828b1682 0x1c47e3800117be 0x33429b8015082a 0x2de4779805702ce) (w 0x12b42318df680d7 0x14ec20d81bd0eaa 0x1c403583dd164a 0x15c6498167019a))))) (q (q (q (q (w 0x6b40d281ad0352 0x1ae0d68ef31f5a 0x1b0c0008bc109cd 0x28840e58faf0f56) (w 0x6940d48ab50246 0x22bc145802f035a 0xc31440a580d6 0x157429b84e903da)) (q (w 0x2de42098473005e 0x1ac48d8057014a 0x38609f8cae814b 0x1e1c4d085a50cd5) (w 0x223c45780c9005e 0x7cc0f581f503da 0x1a4070840b03e2 0x326017891b035a))) (q (q (w 0x15c0648da101bd 0x102c0f881e703da 0x246c0d6806901c2 0x167c0d68c43005e) (w 0x842064c06b16f2 0x3c5a070ca6d1622 0x7d40f88415089a 0x2de453685d50422)) (q (w 0x22bc01781ad037e 0x32403580a51236 0xbc0df8016814b 0x1ac05281ad1ece) (w 0x125c65784fa80d7 0x131a052c4130926 0x208a064c4fb0826 0x31a075cac1019a)))) (q (q (q (w 0xf2400740c98192 0x1db4712810f8796 0x2d2c4f984630e9e 0x3ac0e180650192) (w 0x6b426685311882 0x2cec5d881d9095e 0x10d41ff841b00ae 0x1ac7978447005e)) (q (w 0x2cec25784d48193 0x456035841b00ae 0xd6c47783051605 0x2d2c0638bf70bce) (w 0x105424b8495022a 0x6b40648537082e 0x1ac02b81d91e5e 0x111c017843507fe))) (q (q (w 0x29406684fa8193 0x48c0528536822b 0x131c50882551b3e 0x11140d68bf70b7a) (w 0x106c14584d51696 0xbc21a8b3b095e 0x1ac79781d9088e 0x125426340a580ae)) (q (w 0x111c06480a50233 0x1ef42b584a6814b 0x6f41ea8d9f0eaa 0x29420a8a1104aa) (w 0x2fdc2d985bd05ee 0xa2c26a8b4b0232 0xffc22384350192 0x3cbc257802f0836))))))) (q (q (q (q (q (q (w 0x1ac02b8b3b088a 0x89c0bd8762814b 0x2a545a540c987b2 0x2a455680710c4e) (w 0x43c41d8039058a 0x19b43aa869d075a 0x6b41b281a1037a 0x2a65d881d91e5e)) (q (w 0x196c4f4810f0d39 0x15208cc8a50cc2 0x2a41458119005e 0x14ec08a84f30386) (w 0x764257802f035a 0x17ec1be853d1676 0x125424b855d0ba2 0x29402b8f2f082a))) (q (q (w 0xaec00040a980d6 0x231c0548538822b 0x3cba052c0a500d6 0x1ec45d340a980d6) (w 0x4661ea8b090b6a 0x70c21a80eb0a69 0x188c67d846f081a 0x2ec40ec802f035a)) (q (w 0x18ac5b840eb918e 0x17d408c8b4b01d6 0x54c3d685fb0b82 0x15c03580a909d6) (w 0x2ba075c06b1f3a 0xf24762847702f6 0x18ac0008297093a 0x118c37d861304be)))) (q (q (q (w 0x11140d68b4b0b6a 0x7645d880691676 0x35c3638ce28233 0x46431a8d370386) (w 0x157c20a85eb00d2 0x13ac286879d01d6 0x17040ec8bb1118e 0x1ac02b802f035a)) (q (w 0x1272075c0a9014a 0x20ea08cc46f0c6a 0x1545268edb058a 0x38942b983ad0246) (w 0x4645a584631d76 0x231c01781ad082a 0x2ec403281bd0ee6 0x3b04766800e8233))) (q (q (w 0x2cc05583390492 0x14e421a844d023e 0x6b467184cd0232 0x2cec22280d5014a) (w 0xf740e1806500ae 0x3ac0ec802f0152 0x43a054c06b1762 0x3b04075c0ab0072)) (q (w 0x3b5a08cc185031a 0x2a7c29b8211019a 0x542f5414981ae 0x5ee2af8d7882cf) (w 0x15cc309850109c1 0x14343b9879d0ae2 0x118c24e862b037a 0x175c5928b4b08ee))))) (q (q (q (q (w 0x2cec09180b5001a 0x290c04c8e1c816b 0x6b41508ef10516 0x169a04cc3ad005e) (w 0x116c0de87550ee6 0x106c05a8099093a 0x32c2228b3b0a76 0x6140c68123019a)) (q (w 0x5ec108816700d2 0x1ac02b81ad0a42 0x2a7c0068015014a 0x1ac5d880d70152) (w 0x17aa04cc06b03b2 0x2a42908b991832 0x462054c06b03b2 0x19402b80a5035a))) (q (q (w 0x76401780990386 0x2d6054806b1762 0x43c01c80b10165 0x70c03280a5035a) (w 0x7645d8802f0132 0xa7c14b40b180d6 0xe401d800f0422 0xc7c76080ab015e)) (q (w 0x2d406d80dd0162 0x2ec40e180650152 0x6b42908b9903b2 0x2940358057005e) (w 0x3b04086403b8132 0x7640d6831f031a 0x157c05285eb1762 0x70c03288c700ae)))) (q (q (q (w 0x2ec40ec802f0132 0x762054c06b0076 0x2d2a057c8c70bd6 0x1274315863515da) (w 0x1114286879d015e 0x45d881d900ca 0x2cec052805d0112 0x15742af821100ae)) (q (w 0xbc04c81c3118e 0x3ac035803b1762 0x2ec40e180650152 0xbc0d6809903b2) (w 0x1ac79780a500d6 0x15e1e3831e8077 0x17606d83bf0305 0x37ec0e1814b1d95))) (q (q (w 0xbc0d680670786 0x2ec40ec8f2f0076 0x1ae1d3803a80cf 0x1ac0ec83c70075) (w 0x1ae01d81d90296 0x19341078c1909d5 0x6b42278c410516 0x15a04ccbb11e5e)) (q (w 0x37404c82110926 0x2ac16282490242 0x9d402d8aad0002 0x3c01c806b04aa) (w 0xec0d6814b00ba 0x231c5d881d91e5e 0x924465400f80ce 0x61400980390f02)))))) (q (q (q (q (q (w 0x70c0a380d700ba 0xec01781ad001e 0x231c5d881d91e5e 0xc2406c400f80ce) (w 0x35e401c82110026 0x105448c814701ae 0x3c03280690386 0x7645d888c700ce)) (q (w 0xec01781ad1e5e 0x6b419881a4801f 0x3e01d800f005e 0x1d0c51d82d10ef1) (w 0x12aa017cab5177e 0x12e435085a10876 0x6f43aa8eed05a2 0x175c5ac80710ef2))) (q (q (w 0x28dc0078001005e 0x2ad448d81dd1102 0x38cc45781d117ba 0x1b5a017c71303a2) (w 0x4fc3d5403985a2 0x213c6ac81a50282 0x2d2c5dd8b35038a 0x1d24234403b835a)) (q (w 0x11645b3405787e2 0x16e2a9854d0972 0x2df402ec7890ca5 0x1a82032c1530ef6) (w 0x194c27640678a7a 0x1adc3aa85890262 0x12e40de85530a9e 0xec49b889b0d42)))) (q (q (q (w 0x12e42a74069929e 0x266091875080d7 0x1812052c07f0a39 0xc8c1b540a984ae) (w 0x2ae23387c50cea 0x19fc3028643129d 0x15342a981530f5a 0x176c2db40af8b46)) (q (w 0x16241de80c31a02 0x1cdc233878b0ca2 0x195a058c1ef0d62 0x8ec05882ed17c6) (w 0x24dc44d80af0d0e 0xf5c56381530f96 0x154c29e81e30e32 0xa242a2891d0a9a))) (q (q (w 0x1a1c320894e815f 0x19c4304894e8167 0x1e9c057854f0166 0x24dc44d854d0f7e) (w 0x54c3e58729067e 0x7c0108368815f 0x12c026873c803f 0x2ce13580008043)) (q (w 0x205ac15d04dd 0x296c00040c39a8e 0x36623385a88197 0x321206dc3670695) (w 0xec450940dd9456 0x43658b800081d7 0x2087c2a90001 0x1fec00041198d5e))))) (q (q (q (q (w 0x331441e8b608243 0x66402682fe827f 0x12d45d184db00f2 0x26f43b087531802) (w 0xfb41a7822f01f6 0x108439081e307aa 0x5ee1f187d082cf 0x24b20c0c96f0ef9)) (q (w 0x6041544183862e 0x108460085168303 0x3e5c4a68b670972 0x3443bc41858a8a) (w 0x5f40c286a0831b 0x2c240de87650eaa 0x24ec0b341bf87aa 0x5f40df81851292))) (q (q (w 0x2c240de87650eaa 0x1a94438418587aa 0x5c20dfc8751db6 0x70e3c3827502ba) (w 0x59a0eec6a11291 0x59e1ea8b0902fa 0x1b244a984631415 0x8ba0bec5451f2e)) (q (w 0x2c041e941f18982 0xaca104c1e30002 0x1d1a111c1e103be 0x2d143804249948e) (w 0x9be0b48cee84d7 0x236a13ec5450651 0xa4e46988cf0652 0x254c14bc4b90e99)))) (q (q (q (w 0xa864988957129a 0xaa65d184210acd 0x24c44ab894d0972 0x16641548ace8577) (w 0x54c3bd8e8b045e 0xaa60de87650eaa 0x36a172c0fd09d9 0x14cc40742ff8a8a)) (q (w 0x6f440a86b710ea 0x21d40eb84aa860b 0x8bc40a87550a4a 0x15d20ebc1bd060a) (w 0x3044a6430581fa 0x390c0d840c1914e 0x16ec229878a866f 0xafe15f800086cf))) (q (q (w 0xdf61598e75055d 0x9ba1e4ceb51285 0x15c2137c22707b2 0x9ba1e5c54f0942) (w 0x6f435b819900e2 0x23145ba865287e3 0x28543c488e511e2 0x174c12743ff837a)) (q (w 0x236c4a982470817 0x6f435b83fb1286 0x171c11b8936881b 0x206410c42378f46) (w 0x1bb4301866f075e 0x130c3cc848f0d82 0xb2c0118453096e 0x118c3f784b68433))))))))) (q (q (q (q (q (q (q (q (w 0xfec46788d50912 0x8da209c1bd0d6e 0x2dd420980650ba6 0x1e241e5840d0b0e) (w 0x13b41fd8499142a 0x6f435b819900fe 0x9bc04a88ee846f 0x105e4dc88788797)) (q (w 0x10b607e80c70c9d 0x1d54000813107e1 0x6f47da854f0d6e 0x23c447684b90d42) (w 0x10d647188e510fe 0x4dc362813707e1 0x1c44dc8a7c8877 0x2223c22704de))) (q (q (w 0x105a226c7ff07e2 0x1a847da8001044e 0x105e498892d0972 0x1a6221ac4350876) (w 0xffc3d3836b05da 0x2a2c476854d1c3e 0x21fc41588f1118a 0x174c354446991ca)) (q (w 0xec41d7804705b6 0x2e3c39a87bb16fa 0x236c4ab82f70e3e 0x11b609b8943114e) (w 0x1960328553048d 0x52427d851300a5 0x14e0ea85371832 0x24ec76e806503ed)))) (q (q (q (w 0x52623688d7113e 0x172433f8c291691 0x25840b0860516e2 0x14dc20d84cd09aa) (w 0x1fc32782d70a72 0x1c5c3aa87ad158e 0x205429e85530a9a 0x54c28687bb0a9e)) (q (w 0x52425c86a1037a 0x10d4234846d031e 0x16141d680528293 0x1e9c4ec864f1002) (w 0xb742a7853d1a82 0x1a841b283170e62 0x23340f18e1f0972 0x52447c8931125a))) (q (q (w 0xcf20a4c18f086a 0x2a120fbc2dd098a 0x2a2c35242478c42 0x6ec0a4443591e2) (w 0x11a60328b7c8293 0x227c476844d11ae 0x360c4ab892d1276 0x12e4082864888df)) (q (w 0x11ce1378000820b 0x4c223bc5bd1c91 0x1a842a789bd0eaa 0x12e422681e3037a) (w 0x10ee21d88e510fe 0x21dc40080c9111d 0x1ebc32780011806 0x1a8440a8fb50a7a))))) (q (q (q (q (w 0x32621d8c751262 0xdac2a683210d31 0x1a841ff8e1f0f4e 0x2314478887f11ca) (w 0x10b4206443b9516 0x1a2206c8a711b6 0x126426684131d76 0x205432780c70a6e)) (q (w 0x14f4282840d16ea 0x12e4350866916ce 0x2df43dd807f026e 0x6f43b981530ef6) (w 0x63c21d850d0f3a 0x1a60a4846f0192 0x14e4756841b1801 0x154c2a6864f0766))) (q (q (w 0x153c3d387550a7a 0x238c0de86a1062e 0x2334206cc7506ca 0x52406480691262) (w 0x9bc76f406988de 0x172c32240c980e2 0x6ec03441498b92 0x9be11383ca80d3)) (q (w 0x6c21e5c3f90df1 0x104e3778e5d0e22 0x2216ce1f11e1 0x3ed47cc843b888e) (w 0x23b425c88f10d42 0x104c05e84de888f 0x2c4190865705e2 0xb6c3028b710cfe)))) (q (q (q (w 0x1eb438c8ac705ae 0x387c3d385530a9a 0x78c286854f102a 0x2394776843502a6) (w 0x231425c88f110fe 0x175c0c784471516 0x23b430580690aca 0x41238e488163)) (q (w 0x412123c0710106 0xec473b82f18f5a 0xc864ab88a70bae 0x18142308129172d) (w 0x28e42218505090e 0x2a9c50a864916ce 0x1ca4396872f0e3a 0x159419086bb0f6a))) (q (q (w 0x255c25c89430c16 0x21542cd8cb28643 0xaf409487870c42 0x89c1f88c9b1c96) (w 0xb74000880f1c92 0x255c19082c505a2 0x2ca41e680008643 0x30542bf8779048e)) (q (w 0x2c40918d1f0b36 0x91e03480d1031e 0x1ffc000822711dd 0x1a406882470827) (w 0x1ba4338854a848f 0x1e2c59485b70002 0x1de400c851d07f2 0x25942cd8c15099a)))))) (q (q (q (q (q (w 0x48c099812f1a3e 0x227c0c7860b0bae 0x91c20980d11276 0x91e058806901a2) (w 0x392411383b70afd 0x42c28123058a 0x3ed42a7844d0e2e 0xc8412384b90d42)) (q (w 0x1e9a123c0b100d2 0x2b1c0bd8e5b075e 0xb4416b82db0d72 0xbdc39a81e30a1a) (w 0x250c45388db12ae 0x227c39a4321831e 0x2b1c1eb43b79276 0x14743c585b70cb2))) (q (q (w 0x305426687790032 0x48c68f89650b36 0x34444f860b031e 0xd4c507880a8827) (w 0x300c2f7853d1b0a 0x30543bc82290862 0x44eb864f0b36 0x104c3ff840916da)) (q (w 0x235c76e83b7058a 0xc8403480d104f2 0x1b7a1a9c5d70c16 0x1b843a0875b10f6) (w 0x300403c807f0852 0x33f41d7846108fa 0x1724341867f0f4e 0xb5c16d860516e2)))) (q (q (q (w 0x161439487ad0eaa 0x20542a9854d0e2e 0x3ed42a78e77037a 0xc841a984b90d42) (w 0x182c2b285d7048e 0x3ed2058c0b100d2 0x392400042478972 0xebc16d83368643)) (q (w 0x1d5c69043538762 0xb443f283d308b6 0x23940c78f27076f 0xa9a1e9c4b910fe) (w 0xf4c000847709fe 0x16f403488ed0972 0x178c47b43d38162 0x28f41e482230916))) (q (q (w 0x3ec16582c70f96 0x1ffc1e6815303c6 0x36e2a2808301b6 0x229c4ab84b9076d) (w 0x22e21dbc0831286 0x1a8406d44099022 0x102406dc64f0a8a 0x63c09c8b5f11fe)) (q (w 0x403485bd0bae 0x11dc00083b708ee 0xede1e980b10b7a 0xb6c03c807f0df9) (w 0x102639a834b05ae 0x3ae39480eb05e1 0x229c46d840912ad 0x193c18282ff1286))))) (q (q (q (q (w 0x16f403483b7016e 0xe2058c3d30162 0xd9434742f18106 0xc162cd81d885ff) (w 0x23b2058c1bb0161 0x2d9c68f406b80d6 0x39dc3bd818f089a 0x21521dbc58500d6)) (q (w 0xd3c7328a471e0e 0x39dc0de877b0d6e 0x10ac20c43d38c9e 0x1dec2d6853d0a72) (w 0xedc0358e7707a6 0x1614034818f02ca 0xede7328e7e82cb 0xc14034859b02c9))) (q (q (w 0x16720b2c069031e 0x5360a6857d0e76 0xc165e38f4d0af9 0x236c42a82f707e9) (w 0x3241ca43d391e2 0x1ca4369871d104a 0x23c409483b30d76 0x3ac4c782b08193)) (q (w 0x255c76f808305a2 0xac600088a711e2 0x20da1cac24711d9 0xb4449d894f0432) (w 0x88c23e8133025e 0x113468e8b75079a 0x78c51e85d70106 0xac41ca81530ef6)))) (q (q (q (w 0x170c2eb8e490002 0x5343c342198162 0x14dc29c84f10856 0x14f407e864f1a0a) (w 0xac43c883d30812 0x244c47888db12ae 0x170c2eb8943114e 0x318a0a6c1e30d72)) (q (w 0x15fa1e6c6510772 0x286c23c818908ea 0xf3441f846103aa 0x43fc83ad1a0a) (w 0x387c16a8f990a0a 0xe545ba8a1703ee 0x23b4462882b00d6 0x170c2b288e510fe))) (q (q (w 0x6260a9877b0e52 0x1bac2f187ff0361 0xebc07c82350d52 0xb543478d010762) (w 0x235c76e82791c3e 0x54c394889f1276 0x5e20d8c3d50d66 0x1c40af857f00be)) (q (w 0x106c4b084ab08b6 0x6f43aa818f0a72 0x17e350853d0972 0x57e2438c3d1801) (w 0x7562e485cb16e1 0x159402f816b08c1 0x1a843bd8b670a0a 0x57c0a987ad03aa))))))) (q (q (q (q (q (q (w 0x12e42a2833d0c9e 0x1a45ba8b670d42 0x54c3d6877b0b86 0x2c40d881bd0eaa) (w 0xd4c16a405f8bae 0x53402f818882bf 0x59405880690432 0x1e42e9405f8376)) (q (w 0x1184244882516ae 0x13bc42d8304829b 0x1aec22d8c4882cb 0x48c398879b0afe) (w 0x28e425d87850ef6 0x1e7445684608313 0x150c29f850d0a9e 0x16cc0b2864f0312))) (q (q (w 0x12e442a8e490b36 0x175c4ab82b10192 0x250c02f80690aca 0x254c478818f0bf6) (w 0xbbc67e40c98162 0x54c39481290766 0x3f4497864e82cb 0x255c3c884090a7a)) (q (w 0x229c4a1805f00d2 0x236c478818f0bf6 0x256435140c98192 0x3c9c0008227150a) (w 0x63c27787ed00e2 0x2c447684b9054e 0x22e20c4c06900be 0x165c20c85930892)))) (q (q (q (w 0xfc5e381ed10b6 0x1984521403f89de 0xfc42c281230afa 0xfc3278545069e) (w 0x63c09c82271c92 0x20942c286cc807f 0x3444288d1f1012 0x1fb425c889f1276)) (q (w 0x1c2a0d8c18f0106 0x230442d81eb03da 0x6c410cc4ef0b36 0x63c09c84ef178e) (w 0x175c01f800101b6 0x32402f80b100d2 0x1a5a01fc1bb0312 0x3e40cd40db85a6))) (q (q (w 0x66e07e82fe8313 0x10d40d8c53d125d 0x1a447684b9054e 0xcca153c03f00be) (w 0x48c21886a50432 0x24bc425853b0a7a 0x28cc617836509de 0x193c0cd82488433)) (q (w 0x17c03482a70432 0x6ec058803f0192 0x17e04c84ec807f 0x1a60ef8e8d113d) (w 0x2661a580a509d9 0x26407c80f308a5 0x229c1788956814b 0x3c9c01c40c99286))))) (q (q (q (q (w 0x63c472887f11da 0x88c2f186c08337 0x238a10cc199071a 0x212423442a79e3a) (w 0x367c0b281e1108e 0xcfc0e082a707a6 0x78c35c81bd0ee6 0xdac14187248383)) (q (w 0x387c16a86fb0bfa 0x2a2c4748f7b07fe 0x239443f88f111d6 0x54c394833f11c6) (w 0x14343ce83d51612 0x7040b5803f031e 0x1dcc09b82368383 0x11f40a64237837a))) (q (q (w 0x2dd433780730372 0x24c44948d1705be 0xcfc11b888d124a 0x1adc0a9877b0e52) (w 0xf543de86b3037a 0x20c100407385ee 0x8dc03989291256 0x14343ce81c1067e)) (q (w 0x3362039c03f031e 0x7bc35884670ca2 0xecc228414d8772 0xc9c2bf41b98b16) (w 0x1812100c1230252 0x12e42c38717051a 0x1ac51c8b7116ea 0x1eb43bd88ed11e2)))) (q (q (q (w 0x23a447185f502a6 0x182c01f88f111da 0xa9e2e28000846f 0x360a158c0c911b6) (w 0x235a177c7ff048e 0x234c467874700b6 0xac417780010b8a 0xfc0a987ad0ef6)) (q (w 0xbfe236893080b7 0x360c2f181d50d51 0x6643f98d9e860b 0x77c0118235060a) (w 0x1a3c1d783b1040a 0xd9416a89fd058a 0x14400082ff1c3e 0x1ca402d833f05ee))) (q (q (w 0x6f435b81530f5a 0x8e01f83d50d66 0x4dc2f189250d51 0x8dc305802280b7) (w 0x178c03c8198846f 0x1e9c1d786a90ba6 0x5ec16b82db01f2 0x171446d87350812)) (q (w 0x229c4a180c90002 0x6f435b895711e2 0xc1630581e30d72 0x1eb42a6855308b1) (w 0x54c03586a1064f 0x182c47684b911ca 0xcce01f88e9060a 0x15a20c2c1850c9d)))))) (q (q (q (q (q (w 0x864099812f0da2 0x468e8c1f0ffe 0xcfc02a80190b8a 0x1adc73b8729031e) (w 0x227c0f18a3d037a 0x39a097c5211276 0x3e410584f50266 0x1a3c68082df0762)) (q (w 0x3b7413c800105aa 0x614097805111ae 0x1ca444f893b1292 0x6f435b8e770ef6) (w 0x4ce01f83d50d66 0xb6c07c83af1bb5 0x102416a89fd05ae 0x225c46982f71c3e))) (q (q (w 0x1acc73b87291266 0x153422c418587aa 0x12e43508b6716ea 0x17140c2827983aa) (w 0x182c09982470002 0x1dec11b83050aca 0xfc1998e770f5a 0x171417780008267)) (q (w 0x8de01f833f0562 0x2312158c2ff11e1 0x235a0e0c1330382 0x262039c13300e6) (w 0x122424780d30ba6 0x98c2ef88ad084a 0x16d40ef82d705b6 0x264c38b854d0bea)))) (q (q (q (w 0x12e43508b67030a 0x704011807303aa 0x8dc02882b116ea 0x2c240a987ad0ef6) (w 0x63c286879d07aa 0xe541534023807e 0x324153407391e2 0x3e5c0b3864e8133)) (q (w 0x1cc49d8949025e 0x1cc12382a680e7 0x1182039c03f0132 0x17f42a682d7029a) (w 0x2dd44568e1f05aa 0x3dec03588c51056 0x23c447588ed11d2 0x1dec39488e510fe))) (q (q (w 0x1ae1ea8b0902a6 0x22b42c880a50eed 0x2d9c282816504c6 0x255c3c888db0b6a) (w 0x1dec453894d12a6 0xec4073409982a6 0x1e9c2fe826301f2 0x3b7446b85b50d1e)) (q (w 0xf545848949129e 0x40c7850d0f3a 0x34a052c03f00a2 0x22b416b82db004e) (w 0x2d9c3f08ba704c6 0x1b44c98b750972 0x54c3bd88d5119e 0x2c242fa89670f3a))))) (q (q (q (q (w 0x16d4225402787aa 0x1a94327853d015e 0x9c17b8365062e 0x26405281850bea) (w 0x2c24039805100d6 0x14343ce83d50f7a 0x159401f8133031e 0x3bb40af40238046)) (q (w 0x234c17b8e1f06ca 0x1ca44a48933112e 0x9e1ea86b302a6 0x1ae12d828d0c29) (w 0x3574324828f0905 0x17d41b6837107c6 0x12e40988b6680e7 0x23946c183290133))) (q (q (w 0x238c47488f110fe 0x1d5435b81530ef6 0x29601f8023037a 0x3e402d820b13f9) (w 0x1a3c14483af0716 0x223470f836505aa 0x1acc0a98729026e 0x10440b1405b87aa)) (q (w 0x3504327848909ce 0xca42a2854d0aa6 0x15400c85e3125a 0x37ac492888d11f2) (w 0x4dc498892900b6 0x16e011803f014a 0xca47cc8e6f0921 0x1dec47688f111ca)))) (q (q (q (w 0x8c01f88e902a6 0x6f43aa8c8e814b 0x166c248864f12ae 0x48c4a6820110aa) (w 0x161463d40af8252 0x1dec277849112ca 0xa4c76e40d382a6 0xdb410c80011ab6)) (q (w 0x118428581a106ba 0x15f426685290872 0x12040ca80fd01f6 0x39941e487510b0a) (w 0x34c3278545102a 0x1dec39481290aca 0x1d9435b81530f96 0x2bc0f18a3d037a))) (q (q (w 0x8c02d8123014a 0x38344f9405b807e 0x285c13c8d15006e 0x23a447880550972) (w 0x66c27a80010ff2 0x1d540a987ad0ef6 0x6f435b819900e2 0x9ca052c8e311da)) (q (w 0x3c8416d82d70656 0x2a2c70f87a70d0a 0x1f2c47680a5118a 0x239402d802302a6) (w 0xfc47488f110fe 0x1ac43e38e6c814b 0x332429e8770815f 0xc1c0b440d380e2)))))))) (q (q (q (q (q (q (w 0x39e1128d3b06b2 0x34c06481298002 0x3264ab80550972 0x114c3c8845d0e71) (w 0x250c210807912c6 0x7407a8931114e 0x6f427687bb0eaa 0x24c44a680c90c9e)) (q (w 0xb6c16b86fc8193 0x3e44ab873500f2 0x32446d84ed0f76 0xfc4a188a71262) (w 0x326052805b0046 0x34e466888511a9 0x403880e700a9 0xfc10d81990ffe))) (q (q (w 0x235a073c02300b6 0x227c49d892d00ca 0x234c234892880cb 0x19413c81d5112e) (w 0x13b40a987ad0ef6 0x19475d840c81eb 0x133406981bd0ee6 0x6f43b983dd12aa)) (q (w 0x19630587cf09da 0x1943278b450491 0x39c0de86b701ea 0x2940648023007e) (w 0xc1c5a8406580b6 0x23b429e8684814b 0x2a2c07e864f125e 0xfc47888e9118a)))) (q (q (q (w 0x11ac3e740c98046 0x13bc05b89c701c2 0x193c419859b0a3e 0x59407e80ed10aa) (w 0xff407040f591b6 0xeb4404846b0c36 0xb543e784190f66 0x2dc4978b1107ba)) (q (w 0x4be09c84ef185e 0x3bec467827d11ad 0x3d4097864f168a 0x8c032818f0192) (w 0x6f435b81530e52 0x16c01f80e709da 0x16e0d88a388047 0x15a032c08d0001))) (q (q (w 0x346c256847b009a 0xc9c2a7405781f6 0x472046c1530d42 0x10840ce8be501f6) (w 0x1d943aa86b70a36 0x24c2064c1bd0ee6 0x8a073c94d17ca 0x15241f440238376)) (q (w 0xad207ac00f0c9e 0x62207dc36105b6 0x12143bd411d80fe 0x9b474a8202825f) (w 0x4de11585588267 0x16ba09cc1b10d41 0x5360a987ad09b2 0x10ac70184191835))))) (q (q (q (q (w 0x1394383415f8836 0x17a0b1c5370a72 0x10540b1405f8a8a 0x5962b088fe82c7) (w 0xea0b3c405080d 0x6441c4416993d6 0x6260f28366830b 0x15a20c7c55303e1)) (q (w 0x36641a440e581ca 0x6461ea86b30696 0xbb417984270699 0xd2441c85f905f2) (w 0x21fc472820f166e 0x1acc47588c511d2 0x3e0a0cdc3d51612 0x28ec025828307f2))) (q (q (w 0x3cc07c819507b6 0x6640268d208097 0x3f1c745404d80f2 0x3c120cac7930a9e) (w 0x12e45b3842103aa 0x20aa0cec5430a7e 0x146c0ee41b195f6 0x55c2388af28383)) (q (w 0x3d240cf400d801a 0x13345f88ad6833f 0x1cfc238857b0afe 0x1b9c5e841e594c2) (w 0x219c0bf81f1849e 0x80643481bd0eaa 0x350c43688690119 0x674327420b8c16)))) (q (q (q (w 0x394c7cd805b80b6 0x54c3d687550c16 0x28545b384b911e2 0x10fc350419d837a) (w 0xc799421990ea 0x86e00a800b0022 0x193c4368c0303c9 0x21a443a819f011a)) (q (w 0x1ef443886a10a7a 0x3d242a7858507aa 0xbf439e41e58c16 0xf543de8659099a) (w 0x2a4c17b844a846f 0x96e1ea87bd1612 0x2962136c0ff0311 0x9dc000427383da))) (q (q (w 0x896112800084ef 0x2114c2290001 0x24c000421d843a 0xa3615e80008127) (w 0x2149c2c10001 0x9d400042b18586 0x89e113800084eb 0x2048c0910001)) (q (w 0x224000408f811e 0x87e10f80008113 0x215ec2e30001 0x2b9c00042c185c2) (w 0xb7e58e80008587 0x2170c2a51859 0x33c400042e38b7e 0xbce486800085df)))))) (q (q (q (w 0x217ec2a5121d 0x34a400042ff999a 0xc1e69a8000860b 0x2193cbd30001) (w 0x4f400043339aae 0xd4e69d8000827b 0x21b3c9c30001 0x34940004371900a)) (q (w 0xe2e54280008713 0x21c6ca2f0001 0x36cc00043959bca 0xf4e58680008793) (w 0x37a21eeca9d0001 0x29a400043e9854a 0xfd6152852287e3 0x21fec9bb0001))) (q (q (w 0xa9413f43ff9146 0x1016682800084ff 0x2203cc9b0001 0x3374000440993f2) (w 0x104e1528f4e881b 0x220ac2a509f9 0x32ac00042038406 0x109e65280008833)) (w 0x214cd710001 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425454),(1,94018043199622),(4,98967590600839),(6,8670956120620299018355),(7,1761313),(9,98967590600851),(11,657604719695413281),(13,12215115830),(15,517972787932028935),(16,58830448975883),(17,1523743),(19,69519949787682791498407968),(22,1277980),(23,118208171581585),(28,34155843964615892427595790),(29,15704342561),(30,716158662817661048),(31,15503671327),(33,1058448728715944075),(37,2150190451166623591223145204506647),(38,12323713132855963148299),(39,71032915316054891789631602),(40,126456051392544),(41,21102883267698866722254243916710678920551740874867),(42,15436537990),(43,3724368744993824620562818228358145883599159310),(45,500954136914303014331915408424784116785184),(46,58488486233713853835939959350816399383),(47,8080218887670598983702),(49,69823804974937088873193587),(50,79724190687278),(51,14563549216),(52,166029410254883),(53,13355924648405873598509),(54,8634112154473641828406),(57,7464226349789387355821755966365730),(59,30789479956497),(62,282276625233717865230715060255),(66,6899906536868590977159),(68,79724190720046),(69,120407194837025),(70,36574175484941382955171872),(71,87420906364974),(72,87420772114478),(73,87420772081710),(74,86871284777103),(75,10671513712),(76,479173073694554328113884617025942603423771),(78,842260551895662712),(79,4169414570652834480157),(80,986382336437338246),(81,124257364500594),(82,100617461899378),(83,6899870500373311791134),(84,269902968529905427266192924715),(85,2373324204182447391987775830417430),(86,118210050277488),(87,62476170255734852596577957397422997538),(88,129208119935007),(89,102815948431406),(90,986391135013634187),(91,8338914727845095194738),(95,1058472920119418994),(96,569488690052126385931982987286),(97,842268248410013742),(98,282280555275775397087943393303),(99,129208120172658),(100,299616249924855636294883360799),(101,1058448728111824942),(104,14698045552),(105,104580717454776699510505498),(106,121510666362994),(108,38385190794772798360790299043072188450),(109,20106845318688828603590038584048320546),(110,284753715345052498620337020950),(111,8486484176832459489395),(112,118211728785612),(113,87421443268720),(114,136127736174303901696204015106241329184774),(115,103371644061175398013788182),(116,124252666609715),(117,1020098864315165345651284525088),(119,12987489730268505505904),(120,684594975807381527),(122,66528037380129),(125,1441214006856851488),(128,103371643763938372161822775),(130,8357263916845346266541680109043744),(131,3166841946426044148029137236295895989476368410),(132,91268994965550),(133,118210050777247),(134,127008760717358),(135,708172733762614003680923615263),(136,69823362131476081516896302),(138,792727004046802990),(140,96721223748137525847638048),(141,127006882013353),(142,1288059732145463303),(144,1058448727105191982),(146,15089589791726120427526),(147,837701420286599200),(148,824236806195003438),(149,50030933434397),(151,1589889430146646030),(152,454664764135694342648345186741701778333723),(153,8670793972343089799310),(155,1044962121572868231),(156,986406523545460768),(157,14942272559708702466054),(158,8670987648018592907310),(159,284756435538831614969550995487),(164,202317723639856),(166,36271944012010679278256160),(169,413),(175,6774896802114429387461016557051935),(176,203417369329699),(177,8523382168583398768793),(178,8671010165468786344050),(179,1892547),(180,91282532722869768208785422),(182,56523849355593576647745559),(183,579424551788798115483334361226),(184,8486344543255389225080),(185,86871888756769),(187,409845160357371918),(188,93468018745393),(189,6368961373795883984928796530057262),(190,100953939995950405582004311),(191,1053962170175938590),(192,581888342202947982872447025183),(193,8043325401176138506272),(194,747734222024050808454564274203),(196,4206335084793312657414),(197,1040449723436163186),(198,120405785362544),(199,66528037380128),(200,53199192671194951473946646),(201,4169432583403485913120),(202,96217938493472),(203,1288047087694594070),(204,1288047087694594062),(205,38884584291486334148847883814657450006),(206,4766826806824737666140936260026397),(207,86867257327646),(208,66528238829624),(215,85769423429649),(216,102264782405664),(217,5756041752418271371295),(218,86871620321313),(219,128658296356969),(220,409868251980709917),(222,428),(223,819741999505866782),(224,8486020237897226706976),(225,69521315144014809713918072),(227,6774572423133787505701352387002382),(228,102816619405459),(234,24696987749),(235,711647911800864800),(236,10604478497),(237,102815948423322),(238,126450683019296),(241,432),(242,71032472287895715196436510),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(247,14905419600110310195234),(248,454635022699870806128079037575067691728968),(249,873793445264703622),(250,873797843311214726),(251,1855549574513688593),(253,819741996754403358),(255,788217356501590155),(256,318540520105769208135666155099426937962526),(257,810742502202130478),(260,52593586265908254033043470),(261,581879575498629045377996947486),(264,116561924391106),(266,1414163272303001611),(267,10847144907794660253702),(268,8080385535705654493214),(269,1925315),(270,92919940833326),(271,127004935774254),(273,166029410197518),(274,100616522227758),(275,127005875298350),(276,127004801294382),(278,435807790716356108556700885127),(279,5906235424),(280,1058466320700661899),(283,66194370739048437453832234),(284,8338761585115591278706),(287,8671010148973494280327),(291,66528037167136),(292,14362787894),(294,1040451924875534483),(295,14315155341340563955801),(296,247614305093047990154204168202),(297,100059585044512),(301,38884300409545151749055793121754275870),(305,1630361895557357579),(306,1193230081073897613502191509241534831472558090),(307,71032730817071915745009831),(308,10994736881380184383498),(309,57494912166266087438690674832132268058),(310,282282369144133660350315905034),(311,69822329095795204473094259),(313,1040438176349503622),(314,102815813951534),(315,129205167022126),(316,111234162457371460030488608),(318,36574212409954727765925920),(319,8633918497493259206703),(320,1053944578930204810),(323,7342497225312351914061631659786246),(325,12214255649),(326,96768433111086),(328,12215058489),(329,96768164479022),(330,1053905542240329827),(331,508965588677910615),(332,36574175471421786637598734),(336,1053968771272605783),(337,981902929555505267),(339,1035930181158461486),(340,1035947770727039063),(342,842260551895662620),(343,1360113478899384334),(344,93469629595694),(345,1360112928808026126),(346,175925618933792),(347,8671005642625087955083),(348,175925887369248),(349,871613163137945753330517737559),(350,97318121644078),(351,96768432914478),(352,97318390079534),(353,103915459821614),(356,3691380761),(358,247724370401951767),(359,166029410254865),(361,277330306866150144393750085666),(362,1441218405239021600),(364,1441218403963764753),(367,1058437182568620078),(368,8560329705972183662639),(369,68613440138141325228826670),(370,391843406298734618),(375,7157994304219489812526),(376,4169414546461900931103),(377,6899902023371278147630),(378,11437373171306787553299),(381,1288114707726852110),(382,69520097640875603253944367),(383,1040428282355720238),(384,6369256027704488171994453201109019),(385,1396146674501730326),(386,87971601637422),(387,7158183480145401430062),(389,102816485367922),(390,8486322024703603441686),(392,102816619585650),(393,175925887434784),(394,102816350888050),(395,544997683157721120),(396,819754100241612915),(397,837768498751094899),(398,237499880882190),(399,8117414156033902870561),(400,127008761110574),(403,7158129427602614665262),(404,36574212409954727765934112),(406,579390699135406464953406062624),(407,115461137539186),(408,102814740168737),(409,101716235460654),(410,1058472918575571058),(411,421967084667289578646179748031015021772834),(412,972877036053012616),(414,15200662114419358433312),(417,247603725516224686323537100806),(419,1396146674501828646),(420,1396146124410372118),(421,17594266599438),(422,264949393471234821048244518918),(423,6174736416),(424,102816082419832),(425,100617260425262),(427,70428452365695938834088051),(435,1058448727910498350),(436,517972787932479526),(437,30790016974870),(439,544983387359035417),(440,810744701494034478),(442,10671472673),(443,36269877760486248263516184),(444,6752323570481717518472),(446,11142887365091109683214),(448,134156257820765),(449,69822365953252905672663086),(452,716152614697680912),(453,1040432130646196270),(454,128104447197230),(456,1414163272303001642),(457,247606143921333798935885725702),(458,846779545893888046),(459,10469900321),(460,102816619552880),(461,58639839069350577686233202),(464,96217939026059),(468,16376160370),(474,12415533088),(475,193520221216800),(478,247606446115881701997610811420),(484,8375664084310824402990),(485,1346594981489491974),(486,279804675455404998278110265373),(487,837755300114530336),(488,7584055384),(489,66195846802871445372493870),(490,420),(491,416),(492,127005875413167),(493,463901001343385614),(494,842269897073451054),(495,4169360503266238259222),(496,963870386419859479),(500,1035930730914537519),(501,116004315774998),(502,424),(503,819734304602423328),(504,87421510311982),(505,896278454159540238),(506,579414578187585196351361695791),(507,130872677081337733121826838),(508,1823976541990764550),(509,1288079523354763275),(510,58639839069340680739242030),(511,6936818037214422122542),(514,1040455773166034990),(515,1040428280677720110),(516,1044962121572474926),(517,17780452914867968620375939894923681802),(518,720663361889640494),(519,986406530189901978),(520,118210990121095),(521,1035937326977835055),(522,1035946124077326383),(523,69823509700931115926896672),(524,1058449279075696686),(531,1058448728715903022),(532,129207784284206),(534,837701420219498528),(535,14362542169),(537,8633859914407843594254),(538,6863008512680447655968),(541,571993284775662990700585533472),(546,102265185058849),(549,7505377983709173266250119955365938),(550,1040432121384263706),(553,1841990940500246534),(555,1908873),(556,61146942257474661218891842470466420808),(560,30226576990133590396829724),(562,833266547921461360),(569,127005875093550),(571,1058472918307430514),(574,5167644686),(580,1747451636638908488),(581,299615343193543391778951151647),(582,1751926095852224527),(588,199027308847139),(589,846779546564911218),(601,86871619870750),(603,1751918947952836614),(607,1855545174051389472),(609,1769933346462318598),(612,1712272),(613,123624987840963526472687634),(615,2028466291749516060052333485178886),(616,517967839459205205),(617,299616249814139143052050251782),(618,58829979648070),(621,2332724718724998253256490438705158),(625,7158048349614041513999),(629,126454441230369),(630,17594266632214),(631,120410953375858),(633,118211661160562),(635,8338910223695174844530),(636,963886882650996851),(644,121510666264714),(646,3408030),(647,100953940049995807582715918),(648,511804786755282129721090455014657052999714),(650,842273747042017394),(652,100065759068192),(653,517970588104065111),(661,103371643899066700337438802),(662,127005942538286),(663,17531121683048928624328710),(672,299613227610234533879222730786),(677,63779392733266),(679,6174670880),(680,299615645461891783583664103471),(685,297135835857889432578000748568),(692,212942008510136900825406062598),(695,12765664863547799822362),(699,175929981108249),(704,66195846712790655993757830),(716,126453501706273),(727,4026925088),(732,194621209362531),(734,129208120270962),(736,15436898419),(737,15705333875),(743,1504330933032501262),(745,14351814606019314769930),(748,247605841542286926641138581510),(750,8080642278820653785222),(752,199018853261347),(754,10201727009),(758,1040455769877454919),(765,10604183585),(766,13208413748962376736809),(770,4021867640762111950892),(771,87421510361223),(772,279804675418565553326421057570),(774,69823841746828046554751146),(783,15906463915),(792,8043748781876269080691),(793,1058472919313989746),(805,581890458266250536891381235826),(806,26391433527334),(807,1753174),(808,1837523629790265373),(809,20106601902535277141803227785355059223),(814,134705409581170),(817,127008761110663),(818,134155586650226),(819,134154512908402),(820,50032946708506),(826,1675403390463148084),(827,52895744001403356337938458),(828,16443416690),(829,1012721393541430119660534341646),(834,544997684231733304),(837,411078048925814595148352666896638757109794),(838,127008761127078),(843,66527433523256),(845,517973337956999210),(847,4169432579003828797472),(848,7584022560),(850,544997683224838176),(851,544997684231667760),(852,14315123789751604543522),(853,7305658334849497415815),(854,1441251946517626912),(856,15089887040847405711394),(857,3449143),(859,3514655),(860,3547451),(862,1747451637243011144),(863,8486484121854327742506),(865,10200817688),(869,8633913987295756763182),(871,3514653),(875,30224916589484681816432654),(877,66526628208720),(878,3758489632),(879,14499591230488700059682),(881,14794739135668052885538),(882,3187043),(884,14905419600110645796898),(888,1040455770481934478),(889,247605539200129040543652315146),(890,8782530964222715566986650928168974),(891,842266599142613106),(893,13355960682153648021546),(895,856725237389422654143160631322),(898,32342123342433154566053902),(900,100617259786279),(902,4243016879570600337430),(903,3383607),(906,986391685037809803),(907,4464621021529240895520),(908,3547447),(909,98968060395688),(911,32989308665882),(913,13208332681418425950255),(915,71032878246906568029356166),(920,3547457),(921,127005875388551),(924,1837523629521952844),(926,58830449360938),(927,711649014735487006),(929,1035908187906162790),(930,15053002578592818323462),(931,12214534198),(933,96722736412686121257336864),(934,481941791085092944),(936,8080367507011749019670),(937,3481935),(938,3514703),(940,1058466873409495179),(942,819738702582046743),(943,3383639),(944,3449175),(946,3514711),(947,6107562013),(948,129206173704365),(949,69823362077433436214272115),(951,8782565635006407011434389515264029),(952,3246987262537337356302),(953,3514715),(954,12684034080),(956,80273610948720),(959,1504246260704862239),(964,193520154026016),(966,1441214007192518703),(967,981870490338132000),(968,8053784608),(970,711647909720096798),(971,95667175784480),(974,3416427),(975,3481963),(976,62126433763345),(978,573055446647536724749984978595671617896482),(979,4026990624),(980,33853944681719847509622818),(983,4464621021529240764433),(987,819742003263963166),(988,3383667),(990,3449203),(991,11806970149549589790752),(992,1035914781082902561),(996,1040432129035550854),(998,62126165450784),(999,15705358563),(1001,1837523629655719961),(1002,107212987293711),(1003,16443400371),(1004,118761685573767),(1005,1441235451695824951),(1006,1040455773099180175),(1007,986403780672577695),(1008,62129386946608),(1009,981902925864427635),(1011,7158178972145177116786),(1012,91268995489841),(1015,409868250168680467),(1018,87421510361227),(1023,25840670990362),(1030,102816619479154),(1034,66526292607008),(1035,981870486512861216),(1038,544997684231725112),(1039,788217356501598353),(1040,47834259308566),(1043,8633918500243380584595),(1044,842273747646120104),(1046,842272098110136459),(1048,7748434218219788238904),(1053,4026990640),(1056,517963990832963606),(1057,30226503045510964816584726),(1061,120410952908914),(1065,1040433780785995891),(1068,65893098771575330949005467),(1077,119852673269789),(1081,98967590625448),(1083,118761685409906),(1086,55012028466717430552936502),(1091,1441184320109936669),(1092,8080592748572950388883),(1093,12415631392),(1097,6774572423738324215995762104090647),(1100,8080619722331086118926),(1106,127008761389254),(1109,102816485294234),(1110,1630361895557636173),(1111,968374535870193809),(1115,101167351849095),(1120,990912325082046578),(1134,55011732994507992415461408),(1136,963872582959571002),(1143,837770147146121331),(1145,100065222721584),(1149,98967590600871),(1154,15975704552955713945614),(1163,1666451723256750181),(1165,87421711687819),(1175,120411020517490),(1184,102816686727282),(1189,846779546565165170),(1192,124256962101362),(1198,8670816494190054449266),(1199,508955140162969632),(1200,183626025746502),(1202,120410617389210),(1205,79172891189297),(1209,126454038577241),(1212,10201464921),(1214,1657386792527921199),(1215,1558304301117038618),(1217,3449209),(1218,7932942225441410867314),(1223,3383599),(1225,108203325485551235583762470),(1226,990912327095312498),(1230,508955141102370830),(1236,3481959),(1237,1058472916629209118),(1239,12282380345),(1242,7464506124238155085720052270759980),(1244,950361788238839923),(1246,3547423),(1248,269902968788123804504984715298),(1250,11142297321521979711530),(1254,58639839069354975934070898),(1255,1441214006924009504),(1256,119857237327965),(1259,85769423659067),(1265,10551929453568162258958),(1267,761200153763561526),(1269,11142315338119512449038),(1273,1504261105521393734),(1277,1058448729051603058),(1278,1396182408629731366),(1284,102816283861146),(1285,1504264404861640778),(1287,792729753027223687),(1290,3514721),(1295,3416379),(1296,6862904954082770862138),(1298,3481903),(1299,725166960912760856),(1300,14765744323),(1302,61146921975065661993044060364001869858),(1305,107214867447922),(1306,842273747041992818),(1308,193521630511136),(1309,463901001410535438),(1310,3547439),(1312,70730241085215083955568755),(1313,127005875388591),(1315,117659958714422),(1317,6936818044912748806259),(1319,12148154512),(1320,102815075917971),(1321,851283145856974962),(1327,120409073901710),(1329,873798942822842502),(1330,842260551895662682),(1331,8670811988390866919538),(1336,62126433886240),(1338,120407261962387),(1340,134155183431741),(1341,202317723697169),(1343,1058473471284396146),(1345,71031291804385585078034547),(1349,102266795671609),(1351,842260551895662704),(1352,968374534997622918),(1353,8633787858466026315806),(1354,1504261105521393678),(1355,124807925784691),(1356,716157562769244193),(1361,102816619380850),(1363,3481969),(1364,120409073991837),(1365,6899902032168378056819),(1367,87421711761561),(1368,12416630957),(1370,87971601817747),(1375,65893393987035604224016527),(1378,13872496542212319518776),(1379,3416435),(1382,10201014327),(1384,121508585685146),(1387,129207784136843),(1388,129207784038539),(1391,842273745229897842),(1392,1657386792259026961),(1396,896319142465953906),(1397,11585073225236054728730),(1398,13355929156955450859567),(1399,842273197487636595),(1402,481918149437308975),(1404,7158178969947428929650),(1405,102264782659642),(1406,120409074057373),(1408,9664077871),(1412,3449191),(1418,120407194755214),(1429,119311374540934),(1430,1040432130981781618),(1431,8338910223695779127410),(1432,129207314784410),(1435,7261682063565781206096727329161263),(1437,119857371365409),(1442,10551929453568162258970),(1445,128653464518689),(1447,7932942225992777457819),(1450,102816283877533),(1453,6457072074813548388382),(1454,986406525491798130),(1455,129207784661197),(1457,202317723697199),(1459,193521630543904),(1464,202317723697256),(1466,193522167259168),(1467,12765664862997775466522),(1468,1245217),(1472,31133049948863736691679246),(1475,10671570977),(1476,396364600662482975),(1477,1053908291220725859),(1478,62126366629905),(1485,109413756493959),(1487,7932924197847889485967),(1490,120906233092572646318964786),(1491,13208413754460270772294),(1492,12282372265),(1495,36271648796553706417479720),(1496,10604380193),(1503,10738720783),(1504,4243233054552609906714),(1507,127008023134343),(1510,1040427732532715665),(1514,2028466291749552949036331521163270),(1515,10469965857),(1516,1288055334098952214),(1518,87971601719431),(1519,102265050841121),(1520,747785303825726813419417763887),(1529,118761685852295),(1530,767579045237236939775961128998),(1534,517946396431851546),(1537,127008090284167),(1542,1058449279075721355),(1544,101167351947411),(1545,1441214007192444960),(1551,86868935172111),(1553,126454307012641),(1557,87971601793039),(1560,6899902034917492613235),(1563,120407261962397),(1565,1040427732599824519),(1571,581901641973834159522176966794),(1581,1062970472500002995),(1583,127558851780647),(1585,15089945614031377539106),(1594,14630469713),(1600,124807254859944),(1602,12618090910408166268950),(1604,12618090910408166268998),(1609,119857237147681),(1612,15638143153),(1620,12214476854),(1624,6973711533054328791094),(1626,1040455770481967273),(1628,1630361895557619754),(1629,819742001720664094),(1632,4169360518110651875359),(1636,118761685377159),(1639,103366643761299),(1649,126458267320454),(1654,48383880814624),(1659,1666447868322136114),(1664,11437499272096421175334),(1667,127008760782983),(1672,120410080534685),(1674,12282355879),(1677,1504258906229702670),(1678,25840670990358),(1680,183626025746446),(1686,85772108242972),(1687,711653962940539014),(1695,96217939001479),(1698,13577839586018541125680),(1700,1040455773099180166),(1701,824250002012627091),(1708,87421443252359),(1711,11437499272096421175318),(1713,995415378779332754),(1714,1053962723422060682),(1716,8634062633022300250250),(1722,7158178969948368552070),(1730,15638143144),(1732,13355929156955920621615),(1743,517946396431958042),(1747,788217906391654539),(1750,127558851551271),(1759,1597526),(1762,1035927977369919527),(1764,124806650757288),(1767,65893947393870761792094364),(1768,13872496542763753201720),(1769,8670843516337842946223),(1772,120410080764061),(1776,102816485359770),(1783,102815747006621),(1784,8043483057952845250653),(1790,1035927977906790439),(1795,11437373169657520111647),(1802,12618036865013211652127),(1803,87421711687815),(1804,3506223),(1807,66524144861216),(1808,1062978719843836079),(1811,1950125162796302374),(1819,102815075917981),(1826,11437526291494759424041),(1836,66195846811884692344004763),(1837,503637843795665278203456558679590902759458),(1840,515036254908655010448426500232),(1841,11585037196439035723823),(1842,1585333595462623264),(1843,1585333595127021600),(1845,986391134476689543),(1851,3383355),(1853,100066027577372),(1854,11806461172968749006865),(1856,1053953923772194957),(1858,13208332681419566800943),(1861,1179729),(1862,1360149213027319846),(1863,819741997224288271),(1864,3959816221),(1873,100065222270992),(1877,79172353777679),(1881,2351151),(1889,819741997626818590),(1895,981871590655615111),(1898,886435798775263908915116384346),(1901,100066161795102),(1902,12214730809),(1910,544997681010171936),(1912,517946946456313882),(1913,10470162465),(1915,8634098644228005576842),(1916,1693419987324821559),(1917,8486322015906839584791),(1920,12482912314),(1925,6641625099887354978334),(1927,111829881506892948957519927),(1929,9664659489),(1930,33853022344527157685223464),(1933,1558304301049438237),(1937,1053944575439527979),(1938,1053944574902657067),(1940,725166959234351120),(1943,10604445729),(1944,126451354099783),(1946,684626316318416912),(1949,129205704024239),(1956,10603864094),(1962,463903200903553035),(1967,8523269561548874596490),(1970,69520097474238018390523960),(1972,79172890648591),(1973,32438814507037),(1977,981870490338172944),(1981,8634112156672665083962),(1982,91277847448039477437923375),(1984,7158178974346951868550),(1992,886401642377635721902182293551),(1993,108203325485551235583762519),(1995,14362214489),(1996,117660227149882),(1998,10604118049),(2001,1504264404861640718),(2006,87971601719435),(2007,788217355763310625),(2010,544997682687893536),(2016,842260551761551505),(2019,96217938993297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2575902 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2215c82d0001 0xa9441344398ed6 0x111e5218000887f 0x21ccc3990001) (w 0x374c00044499c42 0x119e3a5800088a3 0x2234cfc70001 0x3964000446b9cd6)) (q (w 0x11be69f800088db 0x1e5a053c0a70001 0x2d6c0004475854a 0x8b6116800088f3) (w 0x223dca0f0001 0x32d400044839e16 0x123e5338000890b 0x2031c0630001))) (q (q (w 0x192c000416f82de 0x124e6d380008923 0x224acb2d0001 0x1834000423f847e) (w 0x5c60b88000892f 0x21a8c3510001 0x2be400044a19e76 0x12b668a8000894f)) (q (w 0x2257cd750001 0x19dc00041ff83fe 0x12ee3788000896b 0x2260cbcd0001) (w 0xe6c00044c5988e 0xade15b80008737 0x2263cc3b0001 0xe0c000410b8216)))) (q (q (q (w 0x136661880008707 0x21d0c3a10001 0xfdc00044df9f5e 0x99e133800087ef) (w 0x10ca270c7270001 0x207c0004433854a 0xc36152830c89cf 0x822118c2310001)) (q (w 0xf640004209854a 0x70e0e18000854b 0x20c0c1810001 0x9bc0004195832a) (w 0x6460c8800084df 0x2099c1330001 0x3c327400188ee 0x6b45df8d1a87b3))) (q (q (w 0x3d54136447787b2 0x1d5423b426d9d0a 0x162c4bf4477837a 0x16cc78785bc89d3) (w 0x20741ec808c89eb 0x182c4388f4909f7 0x3b6c436887510d2 0x16c227ec33f0046)) (q (w 0x73c0e88e8b12f2 0x23b20e8c77b0352 0x351227fc8e9103a 0x18a4315845b16ee) (w 0x2bac12a83e70c4a 0x1ae45c381231b3e 0x6f40f187ad0ee6 0x14061ec85c11cee))))) (q (q (q (q (w 0x340436e82050211 0x13ea28bc1e30e32 0x239447488ed1e02 0x116430444fb86ca) (w 0x374421b85070b9a 0x3a2c06888890d0a 0xa34049808f0142 0xebc10d8b5f0a2e)) (q (w 0xb5401382b7058a 0x182c19f80511c3e 0x1eb439483650b82 0x77c1028e770f96) (w 0xbdc0f1871913fa 0x11a453a801688b3 0x308a283c1ad060a 0x34283820f0116))) (q (q (w 0x116400783d901e2 0x1c644fe836506d6 0x232006c2f703c6 0x3a2c04b8dd10b9a) (w 0xa34049808f03d2 0xadc162821b0a2e 0xcfc0288e1f004e 0x39dc3e583650c16)) (q (w 0x78c38c89fd040a 0x13ec006850105ee 0x203a006c4fd0c16 0x1b7428b82dd011e) (w 0xec42fb86048117 0x5ec2d787e10c8e 0x1e442a785050116 0x250c305833f00a2)))) (q (q (q (w 0x1eb44ab84b9129a 0x2360f186b91cee 0x117439c80f70995 0x344449882bb01ce) (w 0x2f5c505842108b6 0x1d543b2808d07b2 0x39dc25c81bd0ef6 0x229c4a18957129a)) (q (w 0x3627e800d11e2 0x3bb4046c4690ff1 0x1a141ec81f715f6 0x23b447484ff02a6) (w 0x39e19f8a8b11e2 0xb6c16b83af015d 0x54c70f87a70f96 0xcc17740af86ca))) (q (q (w 0x21dc29c83890fd2 0x1a9432781f70a7a 0xd9418b81531c3e 0x3419f82b70436) (w 0x7441e740f189fa 0x1de40e8c09302a6 0xadc1b280f1012e 0xaa2078c4fd067e)) (q (w 0xc147b28a7508d2 0xaa626f82ee83d3 0x72c2a281e90d85 0x3c41b283d9035a) (w 0x3c627e833f056e 0x203c794808f0351 0xaee147860483d3 0x2b8453d83ef0bee)))))) (q (q (q (q (q (w 0x14140f4809b05ba 0x1e442a787ad033a 0x255c25c860b02a6 0x253427e833f001a) (w 0x253425c847701e2 0x26e27e80f112ae 0x26c078c33f00a1 0xf442858604833b)) (q (w 0x17fc3c683b116c6 0xbd413641e98a8a 0x7a44a48dc5061a 0x1ca43d687191612) (w 0x78c1ea86970342 0xd9419f80e702a6 0x6741ec84fd0a8a 0x676305800d0136))) (q (q (w 0x2c2417a81891d09 0x1ec0f183d50e32 0x3c41ec8b810102 0x25346fe84b905a2) (w 0x26c0ce88f112ae 0x36006860b067e 0xf6a04dc3ad0b5d 0x48c1c781a300e2)) (q (w 0x27f418180ff0726 0xb2c0f18719041e 0x3bca078c3651076 0x3a41a34189956a) (w 0x676182877881d3 0x19520bdc17b01d5 0xf2a0d1c5cd0b8e 0x78414282690176)))) (q (q (q (w 0xd1c1818047003a 0x83c51d89c51a02 0xebc1038e5a83d3 0x225c17b83b11a02) (w 0xb443c681e911d2 0xb440f4878c84d3 0xd2400e84b683d3 0x1aa41078a3b05ea)) (q (w 0xe440f082571cb6 0xf941b0835f042a 0x68c1ec82d104d2 0x13342bd425785ee) (w 0x1fe451084e684d3 0x6b45ef81cd060a 0xb6e09184b484db 0xbbe43a8545037d))) (q (q (w 0x2320c1c1831261 0x23c421a81b10f5e 0x6c642f8f0111da 0x79402942f58162) (w 0x14f425988350b0a 0x1e541d683b30a9e 0x32ec7618f49037e 0x34058833f10ea)) (q (w 0x3264149405385ee 0x300c11480930812 0x796126823104e6 0x73c0ff8ab504e5) (w 0x22c16e8f3483ff 0x7fc148851912f2 0xcfc117853d1806 0x8c60178e8b005e))))) (q (q (q (q (w 0x27447b98b8d0059 0x145a126ce8b0a9e 0x93404784690522 0xbd402981e50462) (w 0x7fa029c00d067e 0x22a0f2c1cf060a 0x2054453895702f6 0x39dc17785d70c16)) (q (w 0x1ef40d181e30d72 0xcfc17a82f707aa 0x3a2c045c00d0162 0x168c1b2879082f7) (w 0x23c1db85170116 0xbbc73b817b0ef6 0x34058833f05ea 0x59c029408b8c9e))) (q (q (w 0xcda029c00d0116 0xec41d7823503be 0x1c643d386dd1a02 0xf543de81a303c6) (w 0xec410a408b85ee 0x85c37684c30dbe 0x3dc300867117ea 0x68450f871901fe)) (q (w 0x14340f1836b0d2e 0x175c0bdc54505ee 0x21d465d805307b2 0x215c42f8871067e) (w 0x7fe00680b110d2 0xb7c2348a990551 0x1b0c1028b87060a 0xf640d6836f13fa)))) (q (q (q (w 0x85617b81e30e32 0x3c4c04782db0819 0x7fc13681ad042a 0x692029c21b00a6) (w 0xf60e78305007a 0xaac1fc80451b3d 0x340472286f503de 0x3fc07b83b1075e)) (q (w 0xdac1ec883b0e32 0x1f3416882f703c6 0x21c442f885710d2 0x7be19f88751976) (w 0x7fe4788eed11d9 0x2c04479421580a6 0x85c01783ce842f 0x3405881ef067e))) (q (q (w 0x85e0298eed06ca 0x13d477c82050bd9 0x1ee44c189fd0a52 0x1ca4395870f0ebe) (w 0x4ec12e8d9e8437 0xad41d786e907f2 0x3fc07b821b05aa 0xd9417b84d701ba)) (q (w 0x30dc0e788dc81bb 0x37449683cf0c9e 0x24ec10b864f1f2e 0xcfc1b28eed113e) (w 0x34058805303de 0x1e9206ec21505ee 0xf541b0835f0762 0x250c4ab87cd14e2))))))) (q (q (q (q (q (q (w 0x175c30580dd114e 0x85417b8053001a 0xef41478b6281bb 0x1a5c3d6832b0c02) (w 0x7140a9883b0342 0x23944768f9905a2 0x374007805310fe 0xaac37a413b86ca)) (q (w 0x48c38f8d9f07ce 0x34040d181df170e 0xdac38c87bd01ee 0xbdc1ec81e307aa) (w 0x14c0f7813b039f 0xd9406e800d0162 0x1c7c0918b868277 0x23c417b81cf07ca))) (q (q (w 0x2c40f780dd0276 0xd22029c053001a 0x31a06ec0ff041a 0xfc209dc00d00a6) (w 0x254406781eb15ae 0x352410f88fb017e 0x31c2de810d0852 0x3451980b11356)) (q (w 0x257a058c053067e 0x2a2c476813b1f32 0x36a05fc0b1067e 0x227c7cb82c7075e) (w 0xd943e68e1f0f4e 0x2054220869681b7 0x193c3e680db1f2e 0x31c2eb80db86ca)))) (q (q (q (w 0x2fc00680530162 0x2c43e68956817f 0xec44e08a2c8277 0x54c12987ad097e) (w 0x255c1688943114e 0x23c409d836106be 0x2c42eb860b017e 0x3a205fc33f001a)) (q (w 0x3a60f181a10e32 0x115c53f824505c1 0x90c47d413b8b7a 0x47c19c8ab1039f) (w 0x2c409d80bf035a 0x7be19f800d00a6 0x6b40f7868d023d 0x2c42de813b017e))) (q (q (w 0x1b0c19f800d00a6 0x3c51981650396 0xcfc0068053017e 0xf3c017880a801b) (w 0x2c6136844480a7 0x193c29e85f504b5 0x217c17781bf10e2 0xcfc011887510da)) (q (w 0x207443840bf801a 0x13ac01185fb1db6 0x2fe19f80bf07b2 0x9e44a3413b81ce) (w 0x1eb43bd894f12a6 0x2ff4016416582a6 0x13342be8123028a 0xbdc1ea87bd0cb2))))) (q (q (q (q (w 0x9e013894c8397 0x16d40e585850329 0x4ec19f8165004e 0xd0a0e5c00d017e) (w 0x84c05e82d7075e 0x357c36e87a703be 0x68c0f187191a02 0x3ec1ea87bd05ee)) (q (w 0x135207dc1530e52 0xd8c498855b083e 0x12e413180fb0d02 0x68c0a9877b1472) (w 0x1ef432a86590a06 0x1e7445682f707aa 0xcfc01385b507ae 0x3ec18b82a081f7))) (q (q (w 0x2dd40358f1481f7 0x255c19685fd0ce2 0x1dec0ca88ad01f6 0xf5c3ce8b0902a6) (w 0x16d432a86590a06 0xf543de833f004e 0x340e5816505ee 0x6a2035c13b017e)) (q (w 0x3ee0d68a7509be 0x1c40478e8b0a1d 0x3c0de875506ea 0x3405f806b01f6) (w 0x2fe14a894880d7 0x161431f809b0d39 0x84023897f0952 0x140c26e866d04ca)))) (q (q (q (w 0x1dcc3aa86590caa 0x1bec1ea87bd037a 0x184c316862f0c56 0x3ee1eb879d08c6) (w 0x1ca416a83011de1 0x340f186b902a6 0xbe45d2413b85ee 0xa1400f834d0dc6)) (q (w 0x304c1af837d1d1a 0x49c10785f50bf2 0x3dec59b88eb11da 0xcfc43f88e511d2) (w 0x78c51e81530e52 0x341ea87bd1612 0x3bb44a9401f80d6 0x49e006806b129e))) (q (q (w 0x83c7be83e31a01 0x9c0e5c2f715ea 0x28f419f801f024e 0x7e03581e30e32) (w 0xd3432c83230a95 0x3fc07b8e8d0a4e 0x66c10787230bf2 0x3dec59b88eb11da)) (q (w 0x28f419f88e511d2 0xf543de8b0903c6 0x7a2013c06b001a 0x253c4a3825706ca) (w 0x1c6451e81530e52 0xf543de81e30d72 0xf64013806b001a 0x2e1c77d40ff803e)))))) (q (q (q (q (q (w 0x2f040e5870d0246 0xf6401380ff04be 0x1c6451e833f003e 0x6c200fc06b03c6) (w 0x9e00f833f007e 0x3b6c1d9803d10a9 0xcfc01f813b159a 0x9c2eb808b06ca)) (q (w 0x5ec4384027803e 0xfc2fd8edb10ae 0xf6400f85d7067e 0x9c05882f70346) (w 0x137a035c3d50f7a 0x22e04781ad0312 0x9c03580ff86ea 0x9c01f81fa804f))) (q (q (w 0x1a201fc33f003e 0x7fc013406983c2 0x253c16887be80d7 0xb447768104824f) (w 0x1a40a987ad0bae 0x94c1d881e3147a 0xbc5804105867e 0x21444ab8e1f01b6)) (q (w 0xcfc12983b3020a 0xfc013801f0bae 0x35c27c401f80d6 0x166c4b281870a26) (w 0xef43178b62807f 0x1e3434486010ce2 0x23c45458f991df2 0x1f2c3d68729067e)))) (q (q (q (w 0x3447588e502a6 0x23b41ec800f038a 0x78c51e8069003e 0x81c1a1406b804e) (w 0x3a341d783b101ee 0x2f0457a80450e1a 0x28f401d816904be 0x3741ea87bd0346)) (q (w 0x340f1871905ee 0x21c2022c2d107b2 0x48c1f38185170e 0x1144a78bc115ea) (w 0x28f4034806b05ee 0x7c006802703c6 0x7dc0468afa803f 0x8c478843510be))) (q (q (w 0x9e476833f02a6 0x23b401382d10859 0x1112022c0b1004f 0x1852035c02701ce) (w 0x9643178e8d18be 0x1804195808d877a 0x3be441d81a10be6 0xcfc4788a8b1f32)) (q (w 0xb4400788e510fe 0x1f2c0e288ed008a 0x1e740f18a3d02a6 0xf6400688eb07ae) (w 0x12a2013c06b004e 0x29ec03a84bd0c1e 0x17d40574045859e 0x21d442b886900d7))))) (q (q (q (q (w 0x2bc4a9407590da 0x2be49b889b036e 0x201c40187f100d5 0xca2035ce1f05ba) (w 0xbc4268d2d1092 0xd94443806b08d2 0xb22035c1530e52 0x107c407855b05ba)) (q (w 0x161c42a84d5005e 0x65404f84b90f12 0x253445387911262 0x193c05b806b1286) (w 0x1d405781530ef6 0x9c011833f0f9e 0x2082035c00d003e 0x1614449845b04d2))) (q (q (w 0x65425c84211416 0x2534453879102fa 0x1ac29083171286 0x1d5400f802700ea) (w 0x1ae0068023037a 0x202c5ba82d91e29 0xbc49685890b0e 0x1f3c00f80b7032a)) (q (w 0x3b741e788710ef6 0xebc70f8289067e 0x54c394895705aa 0x1ac0138023001a) (w 0x1204285854080eb 0x39947338ef90342 0xebc03a864f1f2e 0x3b7470f82d50512)))) (q (q (q (w 0x1ac44f894912ae 0x1dec3948027067e 0xcfc02881530f96 0x17ec76d881c80d7) (w 0x6a203ac3d910da 0x3fc03a40af8116 0x2c6035833f0046 0x2de04b84930339)) (q (w 0x8c058839710e2 0x21c2058c06b035a 0x18ac1c0407580ea 0x19b41d68b6307a2) (w 0x15141b281a10f1a 0x1eb439482d117c2 0xf640f18a3d02a6 0x34035803b0162))) (q (q (w 0x3c41f38f7c81af 0x35c49d894912ae 0xf6401d80b100ea 0x78c51e806b035a) (w 0x340118027067e 0x182410c820080d7 0x15341d786dd1e92 0x21d442b8869031e)) (q (w 0x21bc0df8ec31db6 0x8c013800d05de 0x7c19f806b0bae 0x1fac2ab86a48163) (w 0x193a06bc1e5005e 0xb7401680d7062e 0x1ca41b28e1f110e 0x25ac35640d782a6)))))))) (q (q (q (q (q (q (q (w 0x1f6a017c1e5005e 0x21541d983ef08d2 0x54c394833f005e 0x1e4401e842e805f) (w 0x74c2c087e8807b 0x1f6c0c1808f080e 0xecc04f82c507de 0x193c01e88551ed6)) (q (w 0x35c4a188a7005e 0x9c19f81530e52 0x7c19f806b1466 0x3bb4075402f8162) (w 0x78c51e806905a2 0x175c013802f02a6 0xe843bc402f80d6 0xcfc76e83cf03a2))) (q (q (w 0xf60118871012e 0xf403b805301b5 0xbc4ab8edd10e2 0x175c0118027067e) (w 0x16cc074402f80d6 0x1fa412a82050c2a 0xf5c3ce863d02f2 0x3484460817e807b)) (q (w 0x191a029c07108f2 0x14c01e883b14f2 0x19b47a483d10b0a 0x3b6c77c85450342) (w 0xcfc0ec8bb10bf6 0x54c3e587ad07b2 0x2bc01d81bd0eaa 0x3401781ad003e)))) (q (q (q (w 0x18ec36d403d8046 0x16e433a8d890a16 0x1aa437186e50f86 0x18040d083af0762) (w 0x21a477c85450f1a 0xcfc2fd8edb10ae 0x54c3e5872907b2 0x118203bc3d70f3a)) (q (w 0x97c576861708be 0x27e07b848c811f 0x18f4055848913d6 0x17fc285808f0c5a) (w 0x78c51e86970342 0x7541e883d70f3a 0xecc0a987ad0a8a 0xf6403483650f1a))) (q (q (w 0x78c51e81530e52 0x32e4498408f8076 0x16e430c845b1a22 0xebc1d886b10f16) (w 0x398a055c8a71286 0x81c055878d0682 0x1dc0478bd71d1a 0x1ae43ce803d04be)) (q (w 0x78c1eb8729147a 0x175c011802702a6 0xbc01d801f00d6 0x1074294403d801a) (w 0xbac41882d3099a 0xf9c1638e6305d2 0x78c35c869707b2 0x1aa404f836a80ef))))) (q (q (q (q (w 0x81c1d783b10bb2 0x193441d808100f6 0x3c943b280770866 0x21c47cb80b71c32) (w 0x24ec1cb89571dba 0xf6401d803d113e 0x3401781ad001e 0x1ac2eb8023004e)) (q (w 0x6ba006c01f067e 0x7e0d6880b016e 0x3a32013c5c30641 0x16b2017c7cd0e12) (w 0x162c0968767020e 0x1b3c1d98e91110e 0x54c39481bd142a 0x7b40f58664807b))) (q (q (w 0x10ec153406b8752 0x21c40cf84b90c9e 0x1de006802310ba 0x21d443884b90415) (w 0x1c6a047c0770046 0x9bc22382a50872 0x36b4255409f844e 0x3ed443a40ab855e)) (q (w 0x8c43884b9015f 0x2bc03b408f811e 0x1de01188710972 0x24bc20d89f310cd) (w 0x1a843aa853d0a72 0x193c057c4b9037a 0x21bc03b8875102a 0x8c43884b9011e)))) (q (q (q (w 0x1fdc234881a80ef 0x54c3a381f70aae 0x1dc00688d711b6 0x25c29e83f2811f) (w 0x23bc03885370a76 0xa9c11384731372 0x29ec15d85ae8163 0x150c234880f05ba)) (q (w 0x1a8440a842f0a7e 0x1dec3d68b670972 0x23c058864f02a6 0x1b2a05bc60b00ee) (w 0x15400282250126 0x20ba031c5c300c6 0x74474583731ab2 0x12b416f8779102a))) (q (q (w 0x18c05b8957012e 0x1dc04780b10c9e 0x1dc006801a80c7 0x7744c980728037) (w 0x104c29c853d0f22 0x5241ea8b0914e2 0x1a416881530f5a 0xd6410281e3147a)) (q (w 0x3c8a039c7cd06ba 0xa8c2f38629048e 0x214c7af85dd00c2 0x95418d81f900e6) (w 0x8140d58e8d1822 0x28f4482835900e2 0x1f340f1835d135e 0x1dc00d85211b7e)))))) (q (q (q (q (q (w 0xc72030c06305a2 0xec41bb4073920a 0x8f41928f990a8e 0x29c43508fb50fc2) (w 0x193c00684b90f9a 0x18603182d100c2 0xb447da88a70299 0x2c62eb808f8972)) (q (w 0x275c7458577144d 0xa8c29e8145045e 0xcc0d581a90a72 0x1ca44ab805505fa) (w 0x23bc47680631cee 0x1dc00d8061012e 0x2e7c58089048067 0xf442840b780e2))) (q (q (w 0x6ac2ee8141082e 0xcc4298779016e 0x23b449d889f0036 0x1840f18077012e) (w 0x15dc417403380c6 0xf670b8d5913ae 0x16341ae836d01b1 0x275c42883cf0b5e)) (q (w 0xf43bc80551236 0x20541db8e8b0962 0x1dec5ba80330c9e 0x6c4ab8e770e52) (w 0x25c476893b113e 0x4a2019c06100ee 0x5ba030c0550126 0x14b4239868d0122)))) (q (q (q (w 0x1840008227092a 0x603b80330036 0x111c049809103d5 0x19c29c401b88e6) (w 0x43e6835d1736 0x186000805100aa 0x23146548a4719d9 0x64a031c061001a)) (q (w 0x23c447088e90bea 0x10bc6ac8f6880cf 0x10840398ced0a8a 0x19c04784b905a2) (w 0x193c00080550972 0x18603b806300c2 0x13bc4258bc70bb9 0x175c047800080c7))) (q (q (w 0x3aac482406180c2 0x23b4398803d1602 0x78c01ec00d11ae 0x3446b807700aa) (w 0x19e03089570002 0x3a2c5808eab0e09 0x118c0dc8851115e 0x31c496894f1e4a)) (q (w 0x23b400688d700c6 0x6ac0ab89d080c7 0xf43bc80871236 0x20540f1834f1d16) (w 0x3e5c3278957012e 0xcc000806700c6 0x1fd2000c06100ee 0x24140f1403382ae))))) (q (q (q (q (w 0x1fe402288ea807b 0x4cc140811480c3 0x11e424184ad045a 0xdc1bc8007000a) (w 0x1f040d6800d0516 0x7645d88f4900aa 0x4006828b1e5e 0xdec04f40378046)) (q (w 0x34145800f0a5a 0x18e4d580011e5e 0x16cc32684d10151 0x106c2f785e9040a) (w 0x1ec04084db0a52 0x1f8424385f30156 0x1d9403182d116c6 0x1b6c3d68a250ea6))) (q (q (w 0x39dc1f681bd01ea 0x215c42f860b1356 0xf642a28f4910d2 0x9c02940638002) (w 0x1d4c006828b08e6 0x21d436d858507da 0x41ec80231e92 0xdb41d7883a804f)) (q (w 0x1f8431786010d16 0x9c1688b6304be 0x2d2c1f68aa7144a 0x340ec8f4900c6) (w 0x215c42f800110ea 0xdc2eb802310d2 0x152013c0011762 0x9c01bc1ad17ba)))) (q (q (q (w 0x14e00680010516 0x1c404582d10531 0x3c4c2cc8e8b0352 0x14c00083d9035a) (w 0x11a45bc4053804e 0x81416882ae80c7 0x1c402c87c91a96 0xa2c0d681a50352)) (q (w 0x41f68a25001a 0x14c0d68bdd00c6 0x182031c001004e 0x2a9c512875302d2) (w 0xc458083ed0c66 0x6c03888530456 0x2abc0a081a9002e 0x6b477985e5156a))) (q (q (w 0x9c00680010516 0x21c200bc06300a6 0x41458023006e 0x734405401b801a) (w 0x1de200dc0010036 0x25c0d68bdd1f5a 0xc43198432804f 0x1643bc88530456)) (q (w 0x3aac58081a50352 0x25c00d8027003e 0x8c00b88ed10e2 0x34000828b035a) (w 0x2c3e48054802f 0xa2c00b80150022 0x298a000c001001a 0x35640e9803314ea))))))) (q (q (q (q (q (q (w 0x5e1c38000801b 0x455582fb0e7d 0x1a0c5d7855a8037 0x1634323843d0476) (w 0x2d9c08181d50b1e 0x12e45b889610d42 0x119c76e82911cf6 0x1ca43bd87ad0ea6)) (q (w 0x764000815307da 0x18a43158aa908b6 0x413b85c10892 0x3b7402d86a0803f) (w 0x159455481d908ce 0x1dec39482770c16 0xfb43a981530f5a 0x7642d740238002))) (q (q (w 0xeb4236814f058a 0x413b83a30756 0x25341b28466804f 0x2aa401181d911a6) (w 0x54c394801f04ee 0x60448f401f8002 0x235c05688711dba 0xaf474540238002)) (q (w 0x9c3d688290c8e 0x4162839902a6 0x99c214862b051a 0x7c13b85c10892) (w 0xc4452940278002 0x7c013894b091e 0x1ea200fc00104ee 0xeec39e847f0772)))) (q (q (q (w 0x2fc2fe869b05aa 0x25244ab8851129e 0x54c39488d7113e 0x2d9a013c3ed1352) (w 0x387c16a8b75079a 0x259430f8c5a8067 0xf1c6ec8afd0b36 0x15fa01bc001029e)) (q (w 0x8dc22d82e915a2 0x2532029c0010e7a 0x171c03685b50066 0x3594266816100a6) (w 0x1ef40a9877b0e52 0x33243f4405387aa 0x1a8425c853d0fc2 0x26a42fa8993040a))) (q (q (w 0x5b41b4405987da 0x236c0cc84ed094a 0x40f189bd10ea 0x1647c9864e80b7) (w 0x26a42da873d00b6 0x24cc019405987da 0x164469894d112e 0x48c1cf815b0142)) (q (w 0x54c3bd872900a6 0x401b802d04aa 0x7c0b28037004e 0xce000827504aa) (w 0xce019803703b1 0xcf4328887b18c5 0x54c0c7836506da 0xeec4da894c80a7))))) (q (q (q (q (w 0x236c0bc835f0b5e 0x12e4282805306a2 0x3b743508b6703aa 0x2aa40ec802d0232) (w 0x1eb43bd87290066 0xce000801f02a6 0x202cc3090001 0xf04000405b8616)) (q (w 0x18e1df800080c3 0x2033c2710001 0x9dc000407384f6 0x1ee3f3800080ef) (w 0x2040c15d0001 0x53c000408b82b6 0x2860ac8000813f 0x2054c1550001))) (q (q (w 0x52c00040d7873e 0x36e0a1800081b3 0x206ec1510001 0xe8c00040e7828e) (w 0x3ae1d3800081d3 0x2078c3a50001 0xeac00040f7878e 0x41e1888000820b)) (q (w 0x2059c0b30001 0xc54000411584ea 0x4b618780008253 0x2099c3c50001) (w 0xe74000413b8786 0x50e52880008283 0x21f20a2ca650001 0x20340004147802e)))) (q (q (q (w 0x5363ac80008297 0x20a7cc0d0001 0x32c4000415185c6 0x55e37b800082ab) (w 0x20accccf0001 0x5c297415b85e6 0x586183800082bb 0x209ec13d0001)) (q (w 0x30c000416986ce 0x5b655480008187 0x20b7c8290001 0x5c37941799b9e) (w 0x5f64a5800082f7 0x20bfcde10001 0xe54000418192ba 0x61e1e48000830b))) (q (q (w 0x20c4c3d30001 0xf740004193932a 0x66e1f48000832b 0x20cec3f50001) (w 0x274000419f9f82 0x6961568000813b 0x20d7c3fd0001 0x273400041b18936)) (q (w 0x46608c8000836f 0x20dcc3ff0001 0x9fc00041bf951e 0x72e51a8000838b) (w 0x20e6ca4b0001 0x10c00041d18832 0x77e21380008087 0x20f0c42b0001)))))) (q (q (q (q (q (w 0x10fc00041e5969e 0x7fe6f7800083df 0x2100c3990001 0x114400042078892) (w 0x32e06580008417 0x2106c4670001 0x1f7c000420f9506 0x85657e80008427)) (q (w 0x210bcc810001 0x5c3b7421988d6 0x8b655180008437 0x2117caab0001) (w 0x2b7c000423196aa 0x8de5748000846b 0x211dcaef0001 0x2afc00040a7814e))) (q (q (w 0x91e2478000847b 0x2126c3350001 0x2cbc00042538922 0x9664c2800084af) (w 0x211fc23f0001 0x125c00040a38146 0x5c60b8800084b7 0x212ec8ab0001)) (q (w 0x1284000425f86a2 0x9964fd800084c7 0x2133ce370001 0xcc400042698e2a) (w 0x9be253800084db 0x2138c9410001 0x13140004275895e 0x9ee1cd800084ef)))) (q (q (q (w 0x2085c10b0001 0x1364000427f8706 0x44608880008503 0x2144cf810001) (w 0x297c000428f8a2a 0xa662708000852b 0x2151cdd90001 0x5c03e41218242)) (q (w 0x76e0ed800080fb 0x2087c10f0001 0x7240004085810a 0x2b605680008393) (w 0x2143c017050d 0x70c00042a59412 0x605a80008387 0x3ea025c0170095))) (q (q (w 0x5c04640b5802e 0x235c3d087f6802f 0xa0c14285ae811b 0x2f4036865881f7) (w 0x572036c0f30176 0x11c0ae40bb81f6 0x3f402f80c0808f 0x193c2b2824905de)) (q (w 0x2f615e847a80bf 0xcc02f81390159 0x17e1d682d48067 0x10846b280fd07d5) (w 0x2ec4275809f014e 0xa2c1ec811503b2 0xdaa060c033003e 0x41407e82e906ca))))) (q (q (q (q (w 0x7645d8809f014e 0xa2c1ec80c10bf6 0x25cc0ee40338066 0x5bc32c837b0b6a) (w 0xd4c266835905d2 0x89408a80b31aca 0x3061ea87bd00aa 0x59406080d706b5)) (q (w 0xd4a060c055044a 0x7c02a80c1020e 0x222c1ac40c18066 0x1e5207dc0eb075a) (w 0x26f403880650332 0xac209cc2b103c6 0x48c09c835d116e 0x3ee02a822501f6))) (q (q (w 0x4e6083835300a9 0x30601980c101f5 0x41a07dc21503b1 0x8042fd80fb1f26) (w 0xf641f689a90076 0x7c01980c109d6 0x21d470a894c803f 0x193c2958a470a8a)) (q (w 0x30607e81908067 0x24c207dcb8b1299 0x75425c8b6700a6 0xc4c0138e7b1e36) (w 0x1cc41d680f71d86 0x54c3d6877b03c6 0x9e0b281bd0ee6 0x193c12480c105dd)))) (q (q (q (w 0x9d40678ce300a7 0x95401380f105d2 0x7c0ad85c1027a 0x1f8c31882928183) (w 0xba40608053000e 0x4f412a802701e2 0x14e00f815b0b82 0x141422182a10ab5)) (q (w 0x1a845b387e1067a 0x40c76e84bf0972 0x14c1628519056a 0x9c07882e90346) (w 0x1ef40a9877b0e62 0x170409e81e307aa 0x14e12a801f02b6 0xec27586fb1675))) (q (q (w 0xfb43cf825500a6 0x7c0ad85c1027a 0xdb4026817a80a7 0xae418982831dba) (w 0x7640d180271d86 0xeb407b82e90466 0x414117823b0026 0x14c0b8825d01d6)) (q (w 0x1cc44de87550f7a 0x4f40f181bd07aa 0x9e2e0801f02b6 0x2332029c2d511ad) (w 0xeb45b382d502aa 0x54c3bd81e30e62 0x200c02e83f68183 0x3a8c3f887f71002))))))))) (q (q (q (q (q (q (q (q (w 0x1dec0f180bd0f6e 0x6e40fb821d02a6 0x54c0c780c104f6 0x193c267803280bb) (w 0xfec3c4811d16ea 0x21c449688d7015a 0x7c02e889f1276 0x1dec0f189bd004e)) (q (w 0x9e0de876502a6 0x2645b3840b09d9 0x236c3c88931009a 0x250c453895710ea) (w 0x26f43bd8755004e 0x78c0a981bd02ca 0x3e72013c077003e 0xec2758b3b052e))) (q (q (w 0x1dc00f802707b2 0x3043988052804f 0x5c4019c3ad03c6 0x3ac00f80f703b2) (w 0x2d143274027804e 0x14e43888d7015a 0x17646986fb1199 0x1a1c2a7866d0701)) (q (w 0x54c3e5863d0c7e 0x1bec49640998c56 0xd9404c40c19292 0x1bec49840999c3e) (w 0x1740608099129a 0x1dc0a081650d7e 0xfb43cf802704aa 0x2b5c09e405d803e)))) (q (q (q (w 0x37c31882b08183 0x9ac0cc864f00e2 0x6f43b981e3137a 0x40e70f885c81bf) (w 0x5640b082c501be 0x1b414340df8066 0x24c427680f9009a 0x255c43a88db01f6)) (q (w 0x26f4091816501be 0x1e7c0de875503c6 0x1741ea87bd07da 0x7c01385c10182) (w 0xd9413c88d280bb 0x78c398860b041a 0x1b60a987ad0ef6 0xa6429e87d90c9d))) (q (q (w 0x236c3c8810f02d2 0x78c4de887504be 0x37c036802281bf 0x117c244402380ba) (w 0x1a94024854d0ba6 0x2641b285e10c2e 0x1260c783ed0f3e 0x3cc02482d7008d)) (q (w 0x31200ec01d1c3e 0x34c13e854d0cd2 0x744698747119a 0x78c4de84ed0332) (w 0x1eb40ea81bd0ee6 0x190a00ec18f02a6 0x21b47a480990bea 0x594019801d10ba))))) (q (q (q (q (w 0x26f402981530f5a 0x134205401d83c6 0x1e4449884ed16ce 0x74453887511b6) (w 0x1eb43aa805303aa 0x6f40b289bd0ef6 0x8c02e81e302a6 0x7600f80270246)) (q (w 0x15142108b89014d 0xf642fd84eb1762 0x4f200ec01d0516 0x4c2011c0c102b6) (w 0x12e43508b670932 0x54c3bd81e3137a 0xfb43cf81bd0eaa 0x9e0a987ad03aa))) (q (q (w 0x8a019c7ef050d 0x2b6409040238b82 0x7c2e0813d0182 0x5f410b80c0808f) (w 0x1dc02381cb048e 0x112a023c01d003e 0x17d41a9853d05d2 0x24a476a86a10b6a)) (q (w 0x1ef41f689a91262 0x12602a820107aa 0x1bec02687ef0175 0x1d540f189bd08c6) (w 0x8041f6879f037a 0x7c2029c0550032 0x118c5b384b90a8a 0x1dec0c7805303ba)))) (q (q (q (w 0x8040ea81bd0eaa 0xca029c1530f5a 0x14c07d8463009a 0x6f43aa81e3137a) (w 0x6410083ed0f3e 0xd4a019c04900aa 0x21b454980b505d2 0x1540b280490066)) (q (w 0x54c3d6820103aa 0x13ac7c985fa8067 0x80401983d90076 0x4fa019c3ed1352) (w 0x7c01940498a8a 0x7409c8047003a 0x4c0998184803b 0x81c34a81d08027))) (q (q (w 0xc5c12f401f8142 0x290412480d1162a 0x7c14080a10c9e 0xce00e85c10216) (w 0xcc0d68a751481 0x17040508281003e 0x60a00fc01d0216 0xa8412485450382)) (q (w 0x7c08580230c9e 0x151428d4033803a 0x99c1508c231926 0xcc32781ad003a) (w 0x7400f810b0046 0x94c0498120803f 0x11bc0e14023856e 0x3cc2019c0a10a8a)))))) (q (q (q (q (q (w 0x13343c88529062e 0x16140c9857d0066 0x42c3278249076e 0x54c3b0877b0142) (w 0xce00f801d07aa 0x6b40d38a7509bd 0xce00e80a10066 0x18dc3b485090d39)) (q (w 0x3a402d865d1b92 0x7b404980cb042e 0x8c06e83270182 0x7c00e8077056e) (w 0x28c13a40238066 0x8c3e7801f08de 0x42c1244047803a 0x9ec02f8170809b))) (q (q (w 0x1ca400f846f008e 0x7e00e804d02a6 0x36c04e8df11cc9 0x402023c0dd0152) (w 0x15143c78d59062e 0x2152029c1bd0eca 0x14c498895309d2 0x7c09180db008e)) (q (w 0x6f43bd8773009a 0xcc085864f02a6 0x7407f801d0046 0x7410c8054803f) (w 0x11bc02a4023803e 0x245427488448067 0x12e41004047923a 0x6f43b98047102e)))) (q (q (q (w 0x154049822502d2 0x42c019812301b6 0x24c04882888067 0xca023c12103be) (w 0x3fc00f801d0046 0x37c42b7401d803a 0x2a406d8123028a 0x35a413a401f81ba)) (q (w 0x904101402380ee 0x97406182bf0562 0x13616a88cc8067 0x21d2029c05b02fd) (w 0x914146405d8206 0xac0b4405f8496 0x27c0ec402b8052 0x45c15e81b480db))) (q (q (w 0x5d409d81871b92 0x21ca031c1ad00c6 0x2460598275017a 0x22416281730b5d) (w 0x5ba044c033051a 0x42204cc2bd0582 0xbbc4f185af00e2 0x9d204ec1bd0d6e)) (q (w 0x170c00e80a7821a 0x92205dc1df016b 0x13204ec64f013a 0x12ec038825f02ee) (w 0x87c04e8023005a 0x740bf82a510e6 0x1cc42e181150166 0x3b0c05d800703c6))))) (q (q (q (q (w 0x8e07881df075a 0x8c026c2a503b1 0x13cc04883ee8047 0x199c1d6809d015a) (w 0x21cc10f80f10d22 0x74059802302fe 0x27616284068047 0x8e082804d0045)) (q (w 0x173a026c0770169 0x12ec2f880710836 0x1646b28873043e 0x2cc00e804d019e) (w 0x6f43aa85c3022a 0x193a026c02300ee 0x2ec402cce8b03ae 0x16c09480910316))) (q (q (w 0x7408a804d00f6 0xaf404a404d8046 0x8ec12e871a80f7 0xac204ac04d0046) (w 0x87c17f831900f6 0x8c00e809503f2 0x389c046407b809a 0xeb401182e903c6)) (q (w 0xcc0ca820504be 0x74146822903ce 0x134075829b02ae 0x9bc044408d80f6) (w 0x1ac10f80eb075a 0xbfc08d80310cba 0x1c6c242803302ae 0x1ec011805b011a)))) (q (q (q (w 0x47a035c04d003a 0x46c0da80311656 0xbfc199805f057a 0x3c0ec813b0e36) (w 0x3ac019806b035a 0x8c026807b00b6 0xb9446d4023803a 0x274081403390ea)) (q (w 0x22c053404d8f6e 0x1dc01185c3003a 0x14dc29e886a80bf 0x39c035c0cd005a) (w 0x8c00e840504ea 0x1ee02f80770b86 0x1ec327826b0dfd 0x6f435b877300be))) (q (q (w 0x17e03b80230246 0x48c03681bb0dfd 0x1ee0de877307b2 0x17e03b802300be) (w 0x2d74204838d1b09 0xd9410d4089925e 0x92401981e305de 0xb413a80890c9e)) (q (w 0x8c091809f0116 0xd2019c05f003a 0x6f435b819900e2 0xd40268874806b) (w 0x8a4204843108ae 0x9d40d7806a806b 0x8c0a08123006a 0xce019805f003a))))))) (q (q (q (q (q (q (w 0x193c12482e505dd 0xce01181230066 0x39c65c85b309ed 0x3c0ec803b1676) (w 0x35c12a83ed0f3e 0x17c019802300da 0x3dc0e6403380ee 0xd607380d903ea)) (q (w 0x20404582730039 0xb9a026c0230077 0x8c0c4823b0236 0x8a41588031047e) (w 0x136026801d0066 0x32a02fca4f0399 0x1ae17f82bd1a5e 0x14345638cf70a75))) (q (q (w 0x193c087824880db 0x6f435b805d00da 0xb141748169152e 0x85c10580e9047a) (w 0xd402680c10b66 0x74011803300d6 0xc9c07b805e80bb 0x174003823f1d9e)) (q (w 0xcc011801d009a 0x434271801a809b 0x22c04081bd0d6e 0x170c0198023003a) (w 0x1c5c498401b809a 0x3b7478d886b18ea 0xb408c81bd0ee6 0x3a40ac81eb01b2)))) (q (q (q (w 0x23ec16280610f7e 0x101415882bf090a 0x9ac0cc864f00e2 0x1dcc35b85c30246) (w 0x740f18731037a 0x3b6c08c405d8476 0x6c019802300ba 0x6e02681e30e62)) (q (w 0x7407380d904e5 0x5840308370809b 0x293c03181cc80bb 0x30419382770056) (w 0x27c07380d9006a 0xcc01181d9003a 0x6c011807b0036 0x1740fe80128037))) (q (q (w 0xcc00e82ff064e 0x26c07440138046 0xaf4160885900b6 0xcc00982c5009a) (w 0xae00d80230076 0x1a743eb867901c1 0x16426480d5093a 0x5e4074829f053a)) (q (w 0xac410f88fb0586 0xac6978013149e 0x8c00e803b009a 0x162009c0330036) (w 0xc42f78c991992 0x8a419382b100ca 0xcc0118013000e 0x326408f4013803a))))) (q (q (q (q (w 0x293c08d85ef06fe 0x1940188029036a 0x13419382290562 0x4c0d681d901ce) (w 0x4e019801d0046 0x3ac14d8ba91b91 0x96c1468099149e 0x89c19085c300ee)) (q (w 0x1a7a00dc01d0026 0x2ec474585ef0be6 0x34bc1ac803106ba 0x96c16280990036) (w 0x170c03b8169051a 0x4c1908201044e 0x89c0a5401b803a 0x4e00e80130036))) (q (q (w 0x8a403280910561 0x9ba003c01d000e 0x7400980b304fe 0x6c77983ee8037) (w 0x9d413d8097075a 0x9fc43984c108de 0x6e009801d0166 0x6c085823b0221)) (q (w 0x9ca011c01d0026 0x131c011815703c2 0x6e009801d0036 0x6c0fe827f00a5) (w 0x7ca00dc013003a 0x2a400e80b3098e 0x205a011c01301ba 0x1c18281ad1d16)))) (q (q (q (w 0x9cc06d80a10c9e 0x7400d80a901ba 0x1ab2003c0130216 0x54c39482c501fe) (w 0x24c0a88a4f1ab2 0x9cc00384c7021a 0x6c05480dd003a 0x170c3ee40078026)) (q (w 0x2cc011838b008e 0x89c009810b0222 0x89c0a5801d000e 0x144003c01d000e) (w 0x371476e8e068027 0x12c0cc401b90e2 0x32ec0f4401d8696 0x1acc0dd886d10ea))) (q (q (w 0xfb41ea8729144a 0x8e145800702a6 0x6ec4368f9110e9 0x26a4359801b0046) (w 0xf6414583ed07aa 0xd1a00dc0070026 0xfa011c2ed06be 0x20c003402981ee)) (q (w 0x1adc111801c8057 0x761f68a25037a 0xb44011893b0dd1 0xacc157826107f2) (w 0xd2c07c80f30e32 0x1c0f18a3d0446 0x106c0af85ce8047 0x1a5c3c84031800e)))))) (q (q (q (q (q (w 0x17bc29c85f30a7a 0x8c10283450062 0x66409181bd0eaa 0x3f432781e3137a) (w 0x24dc01c40238696 0x28f41118023129e 0xaba011c00703c6 0xac0114033859a)) (q (w 0x7ec00340238036 0xe2011c0230057 0x235c00388cf10f6 0x3a3c011885d006b) (w 0x399a011c0070046 0x1cc31340399e92 0x2cc40b1403b88e2 0x2dd4329892d007f))) (q (q (w 0x24ec4ab882f08fa 0x88c32782d10246 0x3b407e80330ffe 0x78c1a5877b147a) (w 0x6c011800702a6 0x1c01580830056 0x1c74780348037 0x53200dc01b10ba)) (q (w 0x4bc1398b670b0a 0x226427884b91806 0x49421b87448047 0xfc034802d0ac6) (w 0x116c0918a3d0546 0x33043b88785004a 0x14f41ef8a39133a 0x12e444c84e50046)))) (q (q (q (w 0x8e32785d7000e 0x960a686930075 0x8ac6018357026d 0x5b2015c12d0512) (w 0x20c0114033806e 0x1ccc0c64023800e 0x94327802b0046 0x175c04780068047)) (q (w 0xedc5ba8650804b 0x24ec60f89570cf6 0x28f40348023004a 0x6f40f186b7142a) (w 0x6c019802d000e 0xa940a7802a8047 0x1134428812301ee 0x1c012892d0256))) (q (q (w 0xbc2012c0230036 0xae1ea87bd122e 0xac4ab80491259 0x28f43de8069122e) (w 0x9432781e307aa 0xf2011c0070046 0x9600382d10106 0x1c01180b110e1)) (q (w 0xae012801a8047 0x113c22a84111cc1 0x2cc4108806f17e6 0x160028033081e) (w 0x4d422987d30ad1 0x19c0ed402d8172 0x64016892d000a 0x82402a82c50246))))) (q (q (q (q (w 0x307c1a586d70ffe 0xcfc015893b113e 0x8c29080070036 0xb440a482f0800b) (w 0x15a015c1530f5a 0x247c4a480c91e62 0x2e4015893b12ae 0x1d540418d1d0ffe)) (q (w 0x78c51e8069037a 0x8c3058007000a 0x21b43538874800b 0x1c43882d10046) (w 0xbc2002c0051e92 0x28f43d681d500d2 0x8e00381e302a6 0x170c01888a50a71))) (q (q (w 0x6f43ff81230eaa 0x279c000402b800e 0x24b41ae8a4106b2 0x247c7cb80490916) (w 0x24ec19f85d70056 0x48c0f78957113e 0x2b12000c0070ffe 0x1aa4244836d0a9a)) (q (w 0x1540108019096e 0x2e45ba8001017e 0x28543e582c70596 0x1b5c23e834b0ffe) (w 0x253c4ab81bd02a6 0x8c49d889f183e 0x600280070036 0x1c000808f10e1)))) (q (q (q (w 0x128c48240218bae 0x2c2443a8ba70d4e 0x21b42da81e307aa 0x21c443782d10042) (w 0x6c00380050002 0x172c4be893a8003 0x95401740058b92 0x1c53883ad01d2)) (q (w 0x27c014401b8512 0x3c0d681d91e5e 0x12042b640218002 0x108c1288bd5038e) (w 0xa60dd80008047 0x123425280b916ed 0x17cc35e8c890156 0x1d543b28773147a))) (q (q (w 0x21043f080f50db6 0x8443381bd03c6 0x41ec88750a8a 0x21c4168886910ae) (w 0x860148f49000e 0xa40008f490f81 0x672000c021000e 0x8600381a7010e)) (q (w 0x6943b384b9037d 0x50c5ee8021028a 0x1fd40ce40218002 0xb4404b4029800e) (w 0x6ac0388905016e 0x2e1c000402b83c6 0x35643b9801e805f 0x36c7798b79037a)))))))) (q (q (q (q (q (w 0x14200fc3d90142 0x74c4bc40318162 0x2c0416380210a22 0x1de45ba86dd041e) (w 0x175c0188edd12ae 0x6f450a800100a2 0x28f403481530f96 0x25a010c00703c6)) (q (w 0x400380210062 0xce01880068043 0x235c73e86071015 0x78c018873112ae) (w 0x8600080070042 0x24b44e8801909a5 0xc400289570ef2 0x28f403481530f5a))) (q (q (w 0x28406d80dd03c6 0x1c01081230152 0x9a400d40058002 0x78c5388a3d075a) (w 0x6e0028001000e 0x11d42bb800d105d 0x78c1348731075a 0x6c04b89570ef2)) (q (w 0x360028001000e 0x1400380b100a9 0x2e425180228037 0x32242c3849f0ae6) (w 0xedc40a84d7190a 0x2854015891f1f2e 0x1043aa87650ee6 0x255c3bc892d037a)))) (q (q (q (w 0x6c04b893b113e 0x140008007001a 0x2c04038803c801b 0x1c00681ab0c0e) (w 0x792006c0050002 0x205c491401b876a 0x10bc6ac8e8b1f6a 0x1c168801b0d42)) (q (w 0x1405480dd14c6 0x400680a101b6 0x24b44e884d28037 0x6c49d889f12ae) (w 0x6406d80a10246 0x3405480dd14c6 0xba002c001000a 0x60008005003e))) (q (q (w 0x1b7475180451db9 0x38643aa8b01024e 0x1eb40f18a3d0e62 0x198c139400582a6) (w 0x42de824d0146 0x66259895e801b 0x40cc81230459 0x1a00dc0070106)) (q (w 0xc4056401f9a3a 0x7a010c001000e 0x7e797802107c2 0x21741b187cd10e1) (w 0x1c797801f1026 0x26bc00c8870803f 0x1adc00d8001020e 0x7c7978007037a))))) (q (q (q (q (w 0x6e759801a8033 0x7e00080a10459 0x31a010c8431259 0x35c02740238002) (w 0x341c14a81ab09ee 0x16f412680a304e6 0x3c36e402b8002 0x2b4148800705a2)) (q (w 0x2843a8402f8002 0x24ec44f875d0042 0x10bc3e688d7105e 0xa44017864f16f2) (w 0x62010c019000e 0x3a3200fc021003e 0x1ca4042898f04aa 0x52c4e782050442))) (q (q (w 0x26bc20a80ad1522 0x9940838043000e 0x1a72017c00d0002 0xcec197861d1ac6) (w 0x8841c28085042e 0x1540a583550336 0x994006802f04ae 0x840838019000e)) (q (w 0x8e2017c01f0002 0xd5406e8ef70486 0x1c12c81c50296 0x401081070032) (w 0x54c3bd80ee806b 0xd7413840378f9a 0x8c40178035006e 0x840838019000e)))) (q (q (w 0x665bc801f0002 0x193a00fc7750301 0x2b446b8edd00fa 0xcc003800110e2) (w 0x423282708043 0xd7434f402f8032 0x3d2416885f504e2 0xbc012886d10ea)) (q (w 0x40108265001a 0x960dd800d800e 0x21b476d85450aa1 0x17ec7ce80251356) (w 0xf641458001000e 0x25801a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1589363),(1,94018043199622),(2,1053942378026885152),(3,1589294),(4,98967590600839),(6,129205636677664),(7,1761313),(9,126456857804832),(11,33069842272957076901639159379948862988460944015388),(12,1589400),(13,873798936178196511),(14,32040334496790677473714190),(15,8670793968490704732192),(16,106664843001888),(17,129208120172738),(18,129205636874398),(19,8633585183283889823771),(20,70729318500313418972668038),(21,1058472920387960991),(22,16617195859527389223479101474446958598),(24,100063141814304),(28,12987219463158941089822),(51,15772000427),(58,1035927980456812574),(79,14698127515),(80,14698143899),(82,100617461899378),(84,10671579275),(87,64985592488886097466884126),(109,10671595675),(110,10671579283),(113,87421443268720),(114,136127736174303901696204015106241329184774),(123,1548445),(131,12282388594),(161,10738720915),(163,6715335506191092596790),(165,12282282098),(169,413),(179,1892547),(203,1288047087694594070),(207,87421443268753),(208,66528238829624),(216,103366375071858),(217,5756041752418271371295),(219,7158183477945102811250),(222,428),(223,87421577379952),(228,12282208403),(231,101716906573991),(236,10604478497),(255,11409809565),(265,120410617757855),(278,12282183794),(282,100614911615090),(283,109413688991858),(295,14315155341340563955801),(299,1017933376915955826),(305,15772180526),(307,10738720925),(310,10402971681),(325,12214255649),(327,100616723734642),(337,14698496157),(399,8117414156033902870561),(492,704545),(502,424),(635,8338910223695174844530),(646,3408030),(679,6174670880),(716,126453501706273),(745,14351814606019314769930),(765,10604183585),(807,1753174),(843,66527433523256),(848,7584022560),(853,7305658334849497415815),(859,3514655),(929,1035908187906162790),(934,481941791085092944),(938,3514703),(956,80273610948720),(959,1504246260704862239),(964,193520154026016),(966,1441214007192518703),(974,3416427),(999,15705358563),(1002,107212987293711),(1015,409868250168680467),(1018,87421510361227),(1023,25840670990362),(1100,8080619722331086118926),(1290,3514721),(1298,3481903),(1300,14765744323),(1329,873798942822842502),(1354,1504261105521393678),(1408,9664077871),(1445,128653464518689),(1472,31133049948863736691679246),(1496,10604380193),(1503,10738720783),(1516,1288055334098952214),(1557,87971601793039),(1708,87421443252359),(1784,8043483057952845250653),(1856,1053953923772194957),(1861,1179729),(1901,100066161795102),(1913,10470162465),(1915,8634098644228005576842),(1998,10604118049),(2001,1504264404861640718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2575902 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x52c1aa80a5039d 0x4083828f00ce 0x340ec80250032 0x1c00d8020801b) (w 0x405788708037 0x8401c88648043 0x21bc43a81530ef6 0xc7a00dc00d0036)) (q (w 0x3dc2cd82a31d02 0x76404f8bb1001a 0x6ec00d40218036 0x18041958016804b) (w 0x5ac5a58f9d0f1a 0x1e74434885703b2 0x28940a987290a1a 0x1a5c2f981a107da))) (q (q (w 0x151400680071db6 0x6c1ec85fb004a 0x5e00d802500ea 0x3bdc11a82370d55) (w 0x840d881b709ee 0x3400c80f70392 0x5c0838bb1001e 0x36000801b03b2)) (q (w 0x5e00680230055 0x35640df87f50ef1 0xc4002801b81c6 0x5c0068019000e) (w 0x35641368028800b 0x6b40a182671de6 0x5c0068019000a 0x1c425c8b80800b)))) (q (q (q (w 0x1fd40d38743028e 0x67c6ac81d3000e 0x6200bc64f0032 0x14009401b8036) (w 0xb4413680168027 0x140038d590036 0x3400c8013001e 0x2e0406d8c2a801f)) (q (w 0x16645808ef31d16 0x6b41ec828b001e 0x1400680070026 0x95c00f87ce800b) (w 0x6a477981130a72 0x8d411b8d590456 0xd741bd8a630012 0x2a405080db01ba))) (q (q (w 0x52c1168355014a 0x40068005020e 0x1600580018032 0x2003c4030001) (w 0x5400040098022 0x3620080008017 0x2007c8830001 0x2c001401191fa)) (q (w 0x2262001c009000a 0x1c2c1809f0366 0x34004800b000a 0x560b380008027) (w 0x5e2a781ff1be1 0x745ec802d0ffd 0x1dfc54a83d9084a 0x6f435b87551f46))))) (q (q (q (w 0x23e400780110972 0x5448187790026 0x2c00280090002 0x6600088630faa) (w 0x12e40098a9511f1 0x6cc2a740138002 0x160c514809f0b0a 0x4004800b000a)) (q (w 0x39200dc007001a 0x65c3f7824f0ba6 0x1a842a78789004e 0x23e4231874d07b2) (w 0x4c03c807f0036 0x6f435b8755142a 0x5448187790972 0x64131890710c6))) (q (q (w 0x240008011001e 0x5a007c00b000a 0x1de400784b90426 0x2c00280090006) (w 0x3e8a001c00d000e 0xc0d683d9177e 0x240c3bc81bd0eaa 0x24000800f002a)) (w 0xb000a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  intro h32 h39 h48 h55 h59 h61 h75 h95 h96 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u112 := (R u48 Z2435 48)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2575902 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3908,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z914 82),(R u98 (R u65 Z1692 65) 98),Z2665⟩,⟨⟨(R u39 Z319 39),Z3986,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1074,(R u34 Z1916 34),Z3087⟩,⟨⟨Z536,Z4091,Z536,Z536⟩,Z1260,(R u34 Z2122 34),Z3543⟩,⟨Z716,(R (R Z1443 u96 96) u124 124),(R Z2327 u125 125),Z3762⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3927,(R u1 Z101 1),(R u1 Z101 1)⟩,Z951,(R u39 Z1763 39),Z2745⟩,⟨⟨Z377,(R Z4010 u120 120),Z377,Z377⟩,(R u82 Z1120 82),(R u39 Z1962 39),Z3317⟩,⟨⟨Z617,Z4121,Z617,Z617⟩,(R u18 Z1293 18),Z2170,Z3595⟩,⟨(R (R Z771 u75 75) u95 95),(R Z1494 u95 95),(R Z2377 u112 112),Z3808⟩⟩,⟨⟨⟨Z194,Z3947,Z194,Z194⟩,(R u82 Z997 82),(R u34 Z1811 34),Z2878⟩,⟨⟨(R u1 Z424 1),Z4031,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1180 u95 95) u119 119),(R u48 Z2028 48),Z3399⟩,⟨⟨Z646,Z4148,Z646,Z646⟩,Z1343,Z2226,Z3644⟩,⟨(R u32 Z791 32),(R u126 Z1533 126),Z2538,Z3842⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3967,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1039,Z1860,Z2958⟩,⟨⟨(R Z510 u66 66),Z4054,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1211,Z2088,Z3489⟩,⟨Z666,(R u32 Z1399 32),(R (R Z2270 u112 112) u124 124),Z3719⟩,⟨(R u18 (R u1 Z836 1) 18),(R u32 Z1612 32),(R (R Z2616 u55 55) u59 59),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3913,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,(R u98 Z1730 98),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z329,Z3995,Z329,Z329⟩,(R u18 Z1087 18),(R u34 Z1924 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z588,(R Z4095 u120 120),Z588,Z588⟩,Z1267,(R u34 Z2132 34),Z3560⟩,⟨Z721,Z1452,(R u48 Z2331 48),Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3933,(R u65 Z115 65),(R u65 Z115 65)⟩,Z962,Z1770,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z400,(R Z4014 u124 124),Z400,Z400⟩,Z1135,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3323⟩,⟨⟨Z621,Z4127,Z621,Z621⟩,(R u18 Z1303 18),(R (R Z2191 u47 47) u59 59),Z3614⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),(R Z1498 u125 125),(R u48 Z2453 48),Z3817⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3953,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1007 82),(R u98 Z1827 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4037,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1186,(R (R (R Z2061 u103 103) u112 112) u120 120),Z3446⟩,⟨⟨Z651,(R Z4154 u120 120),Z651,Z651⟩,(R Z1364 u59 59),Z2231,Z3665⟩,⟨(R u48 Z795 48),(R u126 Z1545 126),(R u34 (R u18 Z2557 18) 34),Z3854⟩⟩,⟨⟨⟨Z288,Z3973,Z288,Z288⟩,Z1048,Z1877,(R Z2962 u123 123)⟩,⟨⟨Z516,Z4059,Z516,Z516⟩,Z1235,Z2094,Z3496⟩,⟨Z670,Z1404,Z2285,Z3726⟩,⟨(R u82 (R u65 Z862 65) 82),(R u32 Z1623 32),(R (R Z2641 u119 119) u123 123),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3918,(R u65 Z30 65),(R u65 Z30 65)⟩,Z936,(R u98 Z1737 98),Z2719⟩,⟨⟨Z340,Z4002,Z340,Z340⟩,(R u18 Z1095 18),(R u98 Z1938 98),(R u128 (R u126 Z3216 126) 128)⟩,⟨⟨Z609,(R Z4099 u124 124),Z609,Z609⟩,Z1274,(R u98 Z2151 98),Z3574⟩,⟨Z726,(R Z1469 u61 61),(R Z2354 u62 62),Z3787⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3937,(R u65 Z127 65),(R u65 Z127 65)⟩,Z967,Z1792,(R Z2778 u62 62)⟩,⟨⟨Z404,Z4021,Z404,Z404⟩,(R Z1153 u55 55),(R u48 (R u39 Z2013 39) 48),Z3328⟩,⟨⟨Z631,(R Z4131 u124 124),Z631,Z631⟩,(R u82 Z1319 82),Z2198,Z3619⟩,⟨(R u32 Z780 32),(R u32 Z1502 32),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3829⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3957 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1011 82),(R u98 Z1837 98),Z2922⟩,⟨⟨(R Z455 u75 75),Z4043,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u32 Z1191 32),Z2067,Z3458⟩,⟨⟨Z656,Z4159,Z656,Z656⟩,(R (R Z1388 u75 75) u95 95),Z2239,Z3683⟩,⟨Z805,(R u63 (R u32 Z1562 32) 63),(R u98 (R u82 Z2583 82) 98),Z3862⟩⟩,⟨⟨⟨Z300,(R Z3977 u120 120),Z300,Z300⟩,Z1058,Z1898,Z2969⟩,⟨⟨Z522,(R Z4063 u124 124),Z522,Z522⟩,Z1242,Z2103,Z3506⟩,⟨Z695,(R u32 Z1412 32),(R (R Z2300 u47 47) u61 61),Z3738⟩,⟨(R u82 Z901 82),(R (R u32 Z1631 32) u64 64),(R (R Z2646 u119 119) u123 123),Z3898⟩⟩⟩,⟨⟨⟨⟨Z88,Z3922,Z88,Z88⟩,Z941,(R u98 (R Z1745 u66 66) 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R Z352 u103 103),Z4006,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u82 Z1109 82),(R u98 Z1948 98),(R u126 Z3220 126)⟩,⟨⟨(R Z613 u75 75),Z4117,(R Z613 u75 75),(R Z613 u75 75)⟩,Z1285,(R u98 Z2158 98),Z3579⟩,⟨(R Z748 u47 47),Z1478,Z2364,Z3800⟩⟩,⟨⟨⟨Z184,Z3942,Z184,Z184⟩,(R u18 Z981 18),(R u34 Z1800 34),Z2789⟩,⟨⟨(R u1 Z417 1),Z4027,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1167,(R u48 (R u39 Z2019 39) 48),Z3339⟩,⟨⟨Z637,Z4144,Z637,Z637⟩,(R u82 Z1328 82),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3635⟩,⟨(R u48 Z786 48),(R u32 Z1512 32),Z2512,Z3833⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3962,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1027,Z1850,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z489,Z4047,Z489,Z489⟩,(R u32 Z1199 32),Z2077,Z3464⟩,⟨⟨Z660,(R Z4165 u124 124),Z660,Z660⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2243,Z3697⟩,⟨(R (R Z827 u96 96) u112 112),(R u63 Z1569 63),Z2597,Z3868⟩⟩,⟨⟨⟨(R u39 Z315 39),Z3982,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1065,Z1905,(R u126 Z2997 126)⟩,⟨⟨Z529,Z4084,Z529,Z529⟩,Z1251,Z2114,Z3524⟩,⟨Z706,Z1423,Z2320,Z3756⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1666 1) 34),Z2654,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3910,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R Z916 u66 66) 82),(R u98 (R u65 Z1694 65) 98),Z2670⟩,⟨⟨(R u39 Z320 39),Z3990,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u18 Z1077 18),(R u34 Z1917 34),Z3091⟩,⟨⟨Z565,Z4092,Z565,Z565⟩,Z1262,(R u34 Z2125 34),Z3546⟩,⟨Z718,(R (R Z1445 u96 96) u124 124),(R (R Z2328 u111 111) u125 125),Z3763⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3929,(R u1 Z102 1),(R u1 Z102 1)⟩,Z952,(R u39 Z1764 39),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z378,Z4011,Z378,Z378⟩,(R u82 Z1121 82),(R u39 Z1965 39),Z3318⟩,⟨⟨Z618,(R Z4122 u124 124),Z618,Z618⟩,(R u18 Z1297 18),Z2174,Z3596⟩,⟨(R (R Z772 u75 75) u111 111),(R (R Z1495 u95 95) u125 125),(R u48 Z2446 48),Z3810⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3948,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z998 82),(R u34 Z1813 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u1 Z426 1),(R Z4032 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1181 u95 95) u119 119),(R u48 Z2029 48),Z3417⟩,⟨⟨Z647,(R Z4149 u124 124),Z647,Z647⟩,Z1344,(R u48 Z2228 48),Z3649⟩,⟨(R u48 Z792 48),Z1534,Z2539,Z3847⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3968,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1043,(R u39 Z1866 39),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z511 u66 66),Z4055,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1214,Z2089,Z3491⟩,⟨Z667,(R u32 Z1400 32),(R (R Z2275 u112 112) u124 124),Z3721⟩,⟨(R u18 (R u1 Z838 1) 18),(R u32 Z1617 32),(R (R Z2619 u55 55) u59 59),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3914 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,Z926,(R u98 Z1731 98),Z2700⟩,⟨⟨Z331,Z3996,Z331,Z331⟩,(R u18 Z1088 18),(R u98 Z1932 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z604,(R Z4096 u120 120),Z604,Z604⟩,Z1268,(R u34 Z2134 34),Z3561⟩,⟨Z722,Z1453,(R u48 Z2333 48),Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3934,(R u65 Z117 65),(R u65 Z117 65)⟩,Z963,Z1780,Z2753⟩,⟨⟨Z401,Z4017,Z401,Z401⟩,Z1141,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3324⟩,⟨⟨Z622,Z4128,Z622,Z622⟩,(R u18 Z1306 18),(R (R Z2193 u47 47) u59 59),Z3616⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R (R Z1499 u95 95) u125 125),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3823⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3954,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1008 82),(R u98 Z1828 98),Z2912⟩,⟨⟨(R u65 Z449 65),Z4039,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1187 32),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3451⟩,⟨⟨Z652,Z4155,Z652,Z652⟩,(R Z1366 u59 59),Z2233,Z3670⟩,⟨(R u48 (R u32 Z796 32) 48),(R u126 Z1546 126),(R u34 (R u18 Z2560 18) 34),Z3858⟩⟩,⟨⟨⟨Z289,Z3974,Z289,Z289⟩,Z1051,Z1886,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z517,Z4060,Z517,Z517⟩,Z1236,Z2096,Z3498⟩,⟨Z671,(R u32 Z1406 32),Z2294,Z3733⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R u32 Z1628 32) u64 64),(R (R Z2642 u119 119) u123 123),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3919,(R u65 Z31 65),(R u65 Z31 65)⟩,Z937,(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z343,Z4003,Z343,Z343⟩,(R u82 Z1103 82),(R u98 Z1942 98),(R u128 (R u126 Z3217 126) 128)⟩,⟨⟨Z610,(R Z4100 u124 124),Z610,Z610⟩,Z1277,(R u98 Z2152 98),Z3575⟩,⟨Z729,(R Z1470 u61 61),(R u126 Z2361 126),Z3789⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3938 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,Z970,(R Z1794 u103 103),(R Z2779 u62 62)⟩,⟨⟨Z405,Z4023,Z405,Z405⟩,(R Z1154 u55 55),(R u39 Z2014 39),Z3333⟩,⟨⟨Z632,Z4141,Z632,Z632⟩,(R u82 Z1322 82),(R (R Z2217 u111 111) u123 123),Z3620⟩,⟨(R u48 Z781 48),(R u32 Z1503 32),Z2488,Z3830⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3958,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1012 82),(R u98 Z1839 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z469,Z4044,Z469,Z469⟩,Z1192,Z2070,Z3460⟩,⟨⟨Z657,(R Z4160 u124 124),Z657,Z657⟩,(R (R Z1389 u95 95) u123 123),(R u48 Z2240 48),Z3684⟩,⟨Z808,(R u63 (R u32 Z1563 32) 63),(R u98 (R u82 Z2586 82) 98),Z3863⟩⟩,⟨⟨⟨(R u39 Z309 39),Z3978,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1059,(R Z1900 u103 103),Z2981⟩,⟨⟨Z524,Z4081,Z524,Z524⟩,Z1245,Z2106,Z3517⟩,⟨Z701,(R u32 Z1413 32),(R (R Z2302 u47 47) u61 61),Z3739⟩,⟨(R u82 Z902 82),(R (R u32 Z1632 32) u64 64),Z2647,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3923,(R u1 Z92 1),(R u1 Z92 1)⟩,Z948,Z1746,Z2732⟩,⟨⟨Z353,Z4007,Z353,Z353⟩,(R u82 Z1113 82),(R u98 Z1949 98),(R u126 Z3223 126)⟩,⟨⟨(R Z614 u75 75),Z4118,(R Z614 u75 75),(R Z614 u75 75)⟩,Z1286,(R u98 Z2160 98),Z3582⟩,⟨(R Z749 u47 47),Z1479,(R u126 Z2365 126),Z3801⟩⟩,⟨⟨⟨Z185,Z3943,Z185,Z185⟩,(R u18 Z983 18),(R u34 Z1801 34),Z2871⟩,⟨⟨(R u1 Z420 1),Z4028,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1176 u95 95),(R u48 (R u39 Z2020 39) 48),Z3341⟩,⟨⟨Z638,(R Z4145 u120 120),Z638,Z638⟩,(R u82 Z1329 82),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3639⟩,⟨(R u48 (R u32 Z787 32) 48),(R u32 Z1514 32),Z2513,Z3835⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3963,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1032,Z1852,Z2946⟩,⟨⟨Z497,(R Z4048 u124 124),Z497,Z497⟩,(R u32 Z1200 32),Z2080,Z3465⟩,⟨Z663,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2247,Z3704⟩,⟨(R (R Z829 u96 96) u112 112),(R u63 Z1571 63),Z2598,Z3875⟩⟩,⟨⟨⟨(R u39 Z316 39),Z3983,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1069,(R u34 Z1906 34),(R u126 Z2998 126)⟩,⟨⟨Z530,Z4088,Z530,Z530⟩,Z1254,Z2115,Z3536⟩,⟨Z709,Z1428,(R (R Z2323 u111 111) u125 125),Z3758⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1668 1) 34),Z2655,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3911,(R u65 Z24 65),(R u65 Z24 65)⟩,Z917,(R u98 (R u65 Z1695 65) 98),Z2671⟩,⟨⟨Z321,Z3991,Z321,Z321⟩,(R u18 Z1081 18),(R u34 Z1918 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z571,Z4093,Z571,Z571⟩,Z1264,(R u34 Z2128 34),Z3553⟩,⟨Z719,(R (R Z1446 u96 96) u124 124),Z2329,Z3764⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3930,(R u1 Z103 1),(R u1 Z103 1)⟩,Z960,(R u39 Z1765 39),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z389,Z4012,Z389,Z389⟩,Z1129,(R u39 Z1971 39),Z3319⟩,⟨⟨Z619,Z4125,Z619,Z619⟩,(R u18 Z1299 18),Z2179,Z3602⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R (R Z1496 u95 95) u125 125),(R u48 Z2448 48),Z3813⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3950,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z999 82),(R u34 Z1815 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4034,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1182,(R u48 Z2031 48),Z3424⟩,⟨⟨Z648,(R Z4150 u124 124),Z648,Z648⟩,Z1349,(R u48 Z2229 48),Z3651⟩,⟨(R u48 (R u32 Z793 32) 48),(R u126 Z1535 126),Z2541,Z3848⟩⟩,⟨⟨⟨Z275,Z3970,Z275,Z275⟩,Z1044,(R u39 Z1867 39),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z513,Z4057,Z513,Z513⟩,(R (R Z1230 u96 96) u120 120),Z2091,Z3493⟩,⟨Z668,(R u32 Z1401 32),Z2276,Z3722⟩,⟨(R u18 (R u1 Z840 1) 18),(R u32 Z1618 32),(R (R Z2620 u55 55) u59 59),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3915,(R u65 Z28 65),(R u65 Z28 65)⟩,Z934,(R u98 Z1735 98),Z2706⟩,⟨⟨Z332,Z3997,Z332,Z332⟩,(R u18 Z1089 18),(R u98 Z1936 98),(R u128 (R u126 Z3214 126) 128)⟩,⟨⟨Z606,Z4097,Z606,Z606⟩,Z1271,(R u98 Z2145 98),Z3564⟩,⟨Z723,Z1455,(R u48 Z2342 48),Z3784⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3935,(R u65 Z118 65),(R u65 Z118 65)⟩,Z964,Z1781,Z2756⟩,⟨⟨Z402,Z4018,Z402,Z402⟩,Z1146,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3325⟩,⟨⟨Z628,(R Z4129 u120 120),Z628,Z628⟩,Z1311,(R (R Z2195 u47 47) u59 59),Z3617⟩,⟨Z777,Z1500,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3826⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3955,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1009 82),(R u98 Z1829 98),Z2920⟩,⟨⟨(R u65 Z450 65),Z4040,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1189,Z2064,Z3452⟩,⟨⟨Z653,(R Z4156 u124 124),Z653,Z653⟩,(R Z1367 u59 59),(R u48 Z2235 48),Z3680⟩,⟨(R u48 (R u32 Z797 32) 48),(R u63 (R u32 Z1557 32) 63),(R u34 (R u18 Z2561 18) 34),Z3860⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3975,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1053,Z1887,Z2965⟩,⟨⟨Z518,(R Z4061 u120 120),Z518,Z518⟩,Z1239,Z2097,Z3500⟩,⟨Z690,(R u32 Z1407 32),(R (R Z2297 u47 47) u61 61),Z3735⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R u32 Z1629 32) u64 64),(R Z2643 u119 119),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3920,(R u65 Z32 65),(R u65 Z32 65)⟩,Z938,(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R Z348 u103 103),Z4004,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u82 Z1107 82),(R u98 Z1943 98),(R u128 (R u126 Z3218 126) 128)⟩,⟨⟨Z611,Z4114,Z611,Z611⟩,Z1280,(R u98 Z2154 98),Z3577⟩,⟨Z735,(R Z1471 u61 61),Z2362,Z3794⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3940,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u18 Z971 18),(R Z1795 u103 103),(R u126 Z2787 126)⟩,⟨⟨Z406,Z4024,Z406,Z406⟩,(R Z1155 u55 55),(R u48 (R u39 Z2016 39) 48),Z3335⟩,⟨⟨Z633,Z4142,Z633,Z633⟩,(R u82 Z1323 82),(R (R Z2218 u75 75) u111 111),Z3632⟩,⟨(R u32 Z783 32),Z1506,Z2499,Z3831⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3959 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1023,(R u98 Z1840 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z483 u2 2),Z4045,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u32 Z1196 32),Z2074,Z3462⟩,⟨⟨Z658,(R Z4162 u120 120),Z658,Z658⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),(R u48 Z2241 48),Z3686⟩,⟨Z814,(R u63 Z1566 63),(R u98 (R u82 Z2587 82) 98),Z3864⟩⟩,⟨⟨⟨(R u39 Z310 39),(R Z3979 u124 124),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1063,(R Z1901 u103 103),(R Z2990 u62 62)⟩,⟨⟨Z525,Z4082,Z525,Z525⟩,Z1247,Z2109,Z3519⟩,⟨Z703,Z1414,Z2307,Z3745⟩,⟨(R u82 Z903 82),Z1659,Z2652,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3924,(R u1 Z99 1),(R u1 Z99 1)⟩,Z949,(R u39 Z1751 39),Z2733⟩,⟨⟨Z363,Z4008,Z363,Z363⟩,(R u82 Z1114 82),Z1955,(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨(R Z615 u75 75),Z4119,(R Z615 u75 75),(R Z615 u75 75)⟩,Z1288,(R u98 Z2161 98),Z3589⟩,⟨(R Z750 u47 47),Z1481,(R u126 Z2374 126),Z3803⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3944,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z985 18),(R u34 Z1802 34),Z2872⟩,⟨⟨(R u1 Z421 1),Z4029,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1177 u95 95) u119 119),(R u39 Z2021 39),Z3385⟩,⟨⟨Z639,(R Z4146 u120 120),Z639,Z639⟩,(R u82 Z1331 82),Z2223,Z3641⟩,⟨(R u32 Z789 32),(R Z1525 u62 62),Z2525,Z3837⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3964,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1037,(R u39 Z1854 39),Z2947⟩,⟨⟨Z498,Z4051,Z498,Z498⟩,(R u32 Z1202 32),Z2083,Z3467⟩,⟨Z664,Z1394,Z2253,Z3706⟩,⟨Z830,(R u63 Z1572 63),Z2610,Z3880⟩⟩,⟨⟨⟨Z317,Z3984,Z317,Z317⟩,Z1070,(R u34 Z1910 34),(R Z3015 u124 124)⟩,⟨⟨Z531,Z4089,Z531,Z531⟩,Z1256,Z2117,Z3540⟩,⟨Z713,(R Z1441 u96 96),(R (R Z2325 u111 111) u125 125),Z3760⟩,⟨(R u82 Z910 82),(R u34 (R u1 Z1669 1) 34),Z2656,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3912,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,(R u34 (R Z1729 u2 2) 34),Z2673⟩,⟨⟨Z328,Z3992,Z328,Z328⟩,(R u18 Z1083 18),(R u34 Z1922 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z581,Z4094,Z581,Z581⟩,Z1265,(R u34 Z2131 34),Z3559⟩,⟨Z720,Z1447,(R u48 Z2330 48),Z3765⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3932,(R u1 Z104 1),(R u1 Z104 1)⟩,Z961,Z1766,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z391,(R Z4013 u124 124),Z391,Z391⟩,Z1132,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3321⟩,⟨⟨Z620,Z4126,Z620,Z620⟩,(R u18 Z1302 18),Z2185,Z3613⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1497 u95 95) u125 125),(R u48 Z2450 48),Z3816⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3951,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1000 82),(R u98 Z1826 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4036,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1184 32),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3434⟩,⟨⟨Z650,Z4153,Z650,Z650⟩,(R Z1363 u59 59),(R u48 Z2230 48),Z3661⟩,⟨(R u32 Z794 32),(R u126 Z1536 126),(R u34 (R u18 Z2551 18) 34),Z3849⟩⟩,⟨⟨⟨Z287,Z3971,Z287,Z287⟩,Z1046,(R u39 Z1868 39),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z515,Z4058,Z515,Z515⟩,(R (R Z1234 u96 96) u120 120),Z2093,Z3495⟩,⟨Z669,Z1403,Z2281,Z3724⟩,⟨(R u82 (R u65 Z859 65) 82),(R u32 Z1620 32),Z2636,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3916 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,Z935,(R u98 Z1736 98),Z2710⟩,⟨⟨Z334,Z3998,Z334,Z334⟩,(R u18 Z1094 18),(R u98 Z1937 98),(R u128 (R u126 Z3215 126) 128)⟩,⟨⟨Z607,Z4098,Z607,Z607⟩,Z1273,(R u98 Z2148 98),Z3572⟩,⟨Z724,Z1464,(R u48 Z2344 48),Z3786⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3936 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,Z966,Z1782,Z2757⟩,⟨⟨Z403,Z4020,Z403,Z403⟩,(R Z1151 u55 55),Z2011,Z3327⟩,⟨⟨Z630,Z4130,Z630,Z630⟩,(R u82 Z1316 82),(R (R Z2196 u47 47) u59 59),Z3618⟩,⟨Z778,(R u32 Z1501 32),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3828⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3956,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1010 82),(R u98 Z1836 98),Z2921⟩,⟨⟨(R u65 Z452 65),Z4042,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 Z1190 32),Z2065,Z3456⟩,⟨⟨Z654,(R Z4158 u120 120),Z654,Z654⟩,Z1369,(R u48 Z2236 48),Z3682⟩,⟨Z804,(R u63 (R u32 Z1560 32) 63),(R u98 (R u82 Z2577 82) 98),Z3861⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3976,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1057,Z1888,Z2968⟩,⟨⟨Z519,Z4062,Z519,Z519⟩,Z1241,Z2102,Z3505⟩,⟨Z694,(R u32 Z1411 32),(R (R Z2299 u47 47) u61 61),Z3737⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R u32 Z1630 32) u64 64),(R (R Z2645 u119 119) u123 123),Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3921,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z940,(R u98 Z1742 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R Z349 u103 103),Z4005,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u82 Z1108 82),(R u98 Z1944 98),(R u128 (R u126 Z3219 126) 128)⟩,⟨⟨(R Z612 u75 75),Z4116,(R Z612 u75 75),(R Z612 u75 75)⟩,Z1282,(R u98 Z2157 98),Z3578⟩,⟨(R Z747 u47 47),(R Z1473 u61 61),(R u126 Z2363 126),Z3799⟩⟩,⟨⟨⟨Z172,Z3941,Z172,Z172⟩,(R u18 Z972 18),Z1799,(R u126 Z2788 126)⟩,⟨⟨(R u1 Z415 1),Z4026,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1156,(R u39 Z2017 39),Z3337⟩,⟨⟨Z634,Z4143,Z634,Z634⟩,(R u82 Z1325 82),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3633⟩,⟨(R u32 Z785 32),Z1508,Z2511,Z3832⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3961,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1025,(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z486,(R Z4046 u120 120),Z486,Z486⟩,(R u32 Z1197 32),Z2076,Z3463⟩,⟨⟨Z659,(R (R Z4163 u120 120) u124 124),Z659,Z659⟩,(R (R Z1391 u75 75) u123 123),(R u48 Z2242 48),Z3688⟩,⟨(R (R Z826 u96 96) u112 112),(R u63 Z1568 63),Z2594,Z3866⟩⟩,⟨⟨⟨Z314,Z3981,Z314,Z314⟩,Z1064,(R Z1904 u103 103),(R Z2991 u62 62)⟩,⟨⟨Z528,Z4083,Z528,Z528⟩,Z1248,Z2112,Z3521⟩,⟨Z704,Z1418,Z2309,Z3749⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1663 1) 34),Z2653,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3926,(R u1 Z100 1),(R u1 Z100 1)⟩,Z950,(R u39 Z1752 39),Z2736⟩,⟨⟨Z369,(R Z4009 u120 120),Z369,Z369⟩,(R u82 Z1115 82),(R u39 Z1959 39),(R (R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z616 u75 75),(R Z4120 u120 120),(R Z616 u75 75),(R Z616 u75 75)⟩,(R u18 Z1290 18),Z2166,Z3591⟩,⟨Z752,Z1490,(R u126 Z2375 126),Z3806⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3945,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z986 18),(R u34 Z1810 34),Z2875⟩,⟨⟨(R u1 Z423 1),(R Z4030 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1179 u95 95) u119 119),(R u48 Z2025 48),Z3397⟩,⟨⟨Z645,Z4147,Z645,Z645⟩,Z1341,(R u48 Z2224 48),Z3642⟩,⟨(R u48 Z790 48),Z1532,Z2537,Z3839⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3965,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1038,(R u39 Z1855 39),Z2948⟩,⟨⟨(R Z509 u66 66),Z4052,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1205,Z2086,Z3488⟩,⟨Z665,(R u32 Z1395 32),Z2258,Z3716⟩,⟨(R u18 (R u1 Z833 1) 18),(R u63 Z1573 63),(R (R Z2615 u55 55) u59 59),Z3881⟩⟩,⟨⟨⟨(R u39 Z318 39),Z3985,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1072,(R u34 Z1911 34),Z3085⟩,⟨⟨Z532,Z4090,Z532,Z532⟩,Z1259,(R u34 Z2119 34),Z3542⟩,⟨Z715,(R (R Z1442 u96 96) u124 124),(R (R Z2326 u111 111) u125 125),Z3761⟩,⟨(R u82 Z912 82),(R u98 (R u65 Z1689 65) 98),Z2664,Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
