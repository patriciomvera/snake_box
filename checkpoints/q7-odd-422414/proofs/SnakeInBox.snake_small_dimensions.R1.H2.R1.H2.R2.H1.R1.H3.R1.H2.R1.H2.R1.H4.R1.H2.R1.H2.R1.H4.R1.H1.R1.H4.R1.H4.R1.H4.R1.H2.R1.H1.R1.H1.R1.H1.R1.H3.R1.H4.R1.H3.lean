import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 138550679928886) (lf 155659) (lf 155659)) (lf 63225610002451) (lf 1777753) (lf 3416479)) (node (node (lf 1812127763) (lf 136354072559706) (lf 1812127763) (lf 1812127763)) (lf 16711622837) (lf 106994141370980030466244642) (lf 3457359)) (node (lf 10335993998) (lf 1630279) (lf 62129722712109) (lf 3473785)) (node (lf 90067113590792198824411146) (lf 13893157006) (lf 9298276040563618513076) (lf 827420))) (node (node (node (lf 4764917767) (lf 13826023502) (lf 4764917767) (lf 4764917767)) (lf 4094074931) (lf 136903762043081) (lf 3195173)) (node (node (lf 29139004497941) (lf 16242221170) (lf 29139004497941) (lf 29139004497941)) (lf 103366643826842) (lf 1612345848116297798) (lf 3490139)) (node (lf 1876137) (lf 598087) (lf 8855504637150434525356) (lf 229392)) (node (lf 4094009387) (lf 63228026216531) (lf 70926621122665) (lf 13825761358))) (node (node (node (lf 1812062219) (lf 16643981379) (lf 1812062219) (lf 1812062219)) (lf 1499191) (lf 120960977617050) (lf 3326259)) (node (node (lf 14429642887) (lf 138554572243056) (lf 14429642887) (lf 14429642887)) (lf 139100906021037) (lf 66528037642313) (lf 3539303)) (node (lf 127005338443943) (lf 58829979639883) (lf 64329148424243) (lf 16643981328)) (node (lf 11142049619144025096206) (lf 1744981) (lf 14020102025498824900668) (lf 16644333688))) (node (node (node (lf 25839664226311) (lf 14362083414) (lf 25839664226311) (lf 25839664226311)) (lf 12282388647) (lf 139103053766861) (lf 3162431)) (node (lf 12550627467) (lf 811075) (lf 59930564976683) (lf 3408241)) (node (lf 12416524455) (lf 8634058124478159274122) (lf 68727597867123) (lf 15704342552)) (node (lf 62125695688745) (lf 48934106587159) (lf 210015311609918) (lf 136351119769646)))) (node (node (node (node (lf 1335431) (lf 117660227125306) (lf 1335431) (lf 1335431)) (lf 102816485367955) (lf 66526963769431) (lf 3547567)) (node (node (lf 5570453523) (lf 15435874400) (lf 5570453523) (lf 5570453523)) (lf 33539064487979) (lf 827491) (lf 3293523)) (node (lf 811043) (lf 98531217785703672605851654) (lf 110016382146554406048989228) (lf 3375485)) (node (lf 129205167038635) (lf 6510206993) (lf 2040051) (lf 16107044892))) (node (node (node (lf 10134610055) (lf 14631329882) (lf 10134610055) (lf 10134610055)) (lf 7852236853) (lf 136354006204616) (lf 3211559)) (node (node (lf 1237015) (lf 16913309820) (lf 1237015) (lf 1237015)) (lf 33539064504349) (lf 15638257891) (lf 3440993)) (node (lf 1026919682631073954) (lf 7047159881) (lf 7584194665) (lf 12482723856)) (node (lf 11879686315) (lf 102158438002440724053245970) (lf 13872528070710125199416) (lf 14631067738))) (node (node (node (lf 5033517067) (lf 117661569302606) (lf 5033517067) (lf 5033517067)) (lf 34638441930791) (lf 1810525) (lf 3424567)) (node (lf 31337759301641) (lf 4228341815) (lf 136905372803303) (lf 3342697)) (node (lf 127005338427527) (lf 99739700883462732043010058) (lf 1666395641519685682) (lf 1335320)) (node (lf 97318524510375) (lf 7852466261) (lf 139104664527037) (lf 11677491246))) (node (node (node (lf 113811198697611) (lf 128657222615126) (lf 113811198697611) (lf 113811198697611)) (lf 1515577) (lf 6510338135) (lf 3195205)) (node (lf 120409073868939) (lf 1859779) (lf 1630361895557480490) (lf 3359091)) (node (lf 11879653513) (lf 893005) (lf 68727329415221) (lf 16912449560)) (node (lf 11879702697) (lf 52232641470487) (lf 8658034801) (lf 13087719478)))) (node (node (node (node (lf 1597579) (lf 15369453626) (lf 1597579) (lf 1597579)) (lf 133603213598867) (lf 66526426882073) (lf 3293463)) (node (node (lf 10403111059) (lf 16643981408) (lf 10403111059) (lf 10403111059)) (lf 11584834534455803985946) (lf 1876195) (lf 3473751)) (node (lf 1859747) (lf 118210990497927) (lf 132507057873101) (lf 3359103)) (node (lf 129205167022219) (lf 7583932433) (lf 1990887) (lf 11677319203))) (node (node (node (lf 13355901063) (lf 15435874371) (lf 13355901063) (lf 13355901063)) (lf 12685058227) (lf 12765570287955625000986) (lf 3408175)) (node (node (lf 47830433718279) (lf 136354877866086) (lf 47830433718279) (lf 47830433718279)) (lf 68723570860061) (lf 15504007367) (lf 3539297)) (node (lf 56628540153895) (lf 15638143177) (lf 132507057856689) (lf 14362001424)) (node (lf 12685025453) (lf 120410819158163) (lf 16712114361) (lf 15436374118))) (node (node (node (lf 11476885643) (lf 15369617486) (lf 11476885643) (lf 11476885643)) (lf 11437260579666835849238) (lf 53332555816989) (lf 3277113)) (node (lf 1269787) (lf 12685090993) (lf 136905372803241) (lf 3457387)) (node (lf 8486322024707295297670) (lf 129207314784459) (lf 16443662515) (lf 548888)) (node (lf 792729753094504590) (lf 16443416787) (lf 139104597409980) (lf 119858445107246))) (node (node (node (lf 13892968591) (lf 138552827412566) (lf 13892968591) (lf 13892968591)) (lf 66524279136297) (lf 6376054863) (lf 3162439)) (node (lf 33537051025421) (lf 1679555) (lf 129207851638955) (lf 3506547)) (node (lf 1400875) (lf 1695823) (lf 112434676557187076642734132) (lf 12214255644)) (node (lf 16174686377) (lf 12617996333166656897046) (lf 3187075) (lf 12214599734)))) (node (node (node (node (lf 1105927) (lf 133053390143546) (lf 1105927) (lf 1105927)) (lf 8929061900174174208146) (lf 53332287234073) (lf 3522841)) (node (node (lf 14161240211) (lf 15705350250) (lf 14161240211) (lf 14161240211)) (lf 103916399583387) (lf 1892455) (lf 3359067)) (node (lf 1417379) (lf 8486466157489772093634) (lf 139104396091597) (lf 3473791)) (node (lf 8633913990596238000266) (lf 7584096273) (lf 1892535) (lf 12482723875))) (node (node (node (lf 22541666230281) (lf 16107044931) (lf 22541666230281) (lf 22541666230281)) (lf 16443187381) (lf 121510733439131) (lf 3522863)) (node (node (lf 10256777027746147745798) (lf 136355146301546) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12685107381) (lf 66528037642343) (lf 3408231)) (node (lf 56628540137479) (lf 50033081294923) (lf 16175136944) (lf 15435874320)) (node (lf 1433647) (lf 133605361344659) (lf 2072701) (lf 16107462768))) (node (node (node (lf 24740957921293) (lf 133054732320846) (lf 24740957921293) (lf 24740957921293)) (lf 12416639155) (lf 68725987057693) (lf 3473723)) (node (lf 50031738724379) (lf 12617973936) (lf 9150634525732254580904) (lf 3309933)) (node (lf 7046897705) (lf 129207314768011) (lf 16309313715) (lf 14630469656)) (node (lf 96218677297294) (lf 14832803989) (lf 1139544861982818492) (lf 126455514972206))) (node (node (node (lf 3288473615) (lf 126458467762266) (lf 3288473615) (lf 3288473615)) (lf 11511308765289616048152) (lf 12987084341976450695256) (lf 3162443)) (node (lf 10478164980977407000588) (lf 1745101) (lf 129207784521898) (lf 3375481)) (node (lf 32438747488267) (lf 113813078204559) (lf 139104664576181) (lf 13825064988)) (node (lf 63225610018867) (lf 14430134471) (lf 3285391) (lf 128655075131446))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12482797626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 92484965266054652776169490) (lf 53332287348821) (lf 3449251)) (node (node (lf 3422740499) (lf 138553095848026) (lf 3422740499) (lf 3422740499)) (lf 16711622825) (lf 8634112179769926238370) (lf 3490127)) (node (lf 319523) (lf 56630687948871) (lf 68726792478765) (lf 3506553)) (node (lf 102816082665643) (lf 113813011087502) (lf 9150688575524852891828) (lf 1875996))) (node (node (node (lf 4765048839) (lf 14362001475) (lf 4765048839) (lf 4765048839)) (lf 7852171315) (lf 1117012018962530504) (lf 3260709)) (node (node (lf 46731190542357) (lf 16643981413) (lf 46731190542357) (lf 46731190542357)) (lf 103366643761306) (lf 1612345848116297766) (lf 3318163)) (node (lf 1482925) (lf 7047028807) (lf 9298226494919463764140) (lf 1335312)) (node (lf 7315234859) (lf 63227757748243) (lf 70926621122649) (lf 14362001443))) (node (node (node (lf 2885804043) (lf 16644595832) (lf 2885804043) (lf 2885804043)) (lf 34638441930803) (lf 120960977551514) (lf 3375413)) (node (node (lf 14429905047) (lf 136355683172466) (lf 14429905047) (lf 14429905047)) (lf 16980091061) (lf 66528037642281) (lf 3178857)) (node (lf 100616656707719) (lf 50033081278475) (lf 63228563054643) (lf 16912449552)) (node (lf 11142112670088899674126) (lf 5973385299) (lf 14020102025498824769596) (lf 16912769148))) (node (node (node (lf 43433863553039) (lf 14362124374) (lf 43433863553039) (lf 43433863553039)) (lf 12282388631) (lf 121510666338508) (lf 3350935)) (node (lf 14698111115) (lf 1630403) (lf 1630362445917470794) (lf 3441009)) (node (lf 11342766217) (lf 630859) (lf 66528306159701) (lf 16107044888)) (node (lf 62125695688721) (lf 52232775720983) (lf 8658067577) (lf 138550143057966)))) (node (node (node (node (lf 1597575) (lf 119859250413626) (lf 1597575) (lf 1597575)) (lf 133603213615283) (lf 53332287348761) (lf 3383707)) (node (node (lf 10134659219) (lf 15704342624) (lf 10134659219) (lf 10134659219)) (lf 33539064487963) (lf 860261) (lf 3359063)) (node (lf 1368227) (lf 118211393167559) (lf 110016824868412175078228012) (lf 3391869)) (node (lf 102816082649227) (lf 7583948817) (lf 2040039) (lf 16241279004))) (node (node (node (lf 11208351879) (lf 786499) (lf 11208351879) (lf 11208351879)) (lf 7852171285) (lf 1794139) (lf 3375401)) (node (node (lf 30238247673875) (lf 128658296356966) (lf 30238247673875) (lf 30238247673875)) (lf 68723570860085) (lf 15638257863) (lf 3473761)) (node (lf 1368103) (lf 14564270279) (lf 62129722695729) (lf 548880)) (node (lf 12684992683) (lf 102158438020455122562727954) (lf 13872528070710125068344) (lf 786467))) (node (node (node (lf 10403045515) (lf 119860592590926) (lf 10403045515) (lf 10403045515)) (lf 30239992635415) (lf 53332555817045) (lf 3473719)) (node (lf 10330573028832560988180) (lf 4228341807) (lf 132506789404873) (lf 3359083)) (node (lf 6715398561535624495238) (lf 99740291179273090748661770) (lf 1666395090623021106) (lf 11677319192)) (node (lf 97318524510351) (lf 7852499029) (lf 139104664395965) (lf 13087653934))) (node (node (node (lf 11745222791) (lf 131955757547606) (lf 11745222791) (lf 11745222791)) (lf 31339772813337) (lf 6510338127) (lf 3260741)) (node (lf 981886983751221386) (lf 630857) (lf 130307900334283) (lf 3391859)) (node (lf 15637815465) (lf 14832738507) (lf 68727597867061) (lf 286748)) (node (lf 132503030849705) (lf 47834326425623) (lf 8658034785) (lf 113261912113206)))) (node (node (node (node (lf 1335443) (lf 126456320278586) (lf 1335443) (lf 1335443)) (lf 6863008549520194945170) (lf 66526963769429) (lf 3375385)) (node (node (lf 12013723795) (lf 16912449632) (lf 12013723795) (lf 12013723795)) (lf 11584834533905444192282) (lf 1908965) (lf 3490135)) (node (lf 368681) (lf 127008023109831) (lf 132507057873069) (lf 3383707)) (node (lf 6862972516324592599178) (lf 7584096329) (lf 1990871) (lf 11678277678))) (node (node (node (lf 13356032135) (lf 15436636262) (lf 13356032135) (lf 13356032135)) (lf 16443154611) (lf 12765570287955624935450) (lf 3440943)) (node (node (lf 47832447000599) (lf 138553901154406) (lf 47832447000599) (lf 47832447000599)) (lf 68723570810909) (lf 15503777959) (lf 3309923)) (node (lf 30239724199943) (lf 14564270217) (lf 16175169768) (lf 14630469648)) (node (lf 15906250925) (lf 133605361377491) (lf 16712016057) (lf 15704342563))) (node (node (node (lf 13624369291) (lf 126457662455886) (lf 13624369291) (lf 13624369291)) (lf 11437260579116744491030) (lf 68725718605853) (lf 3359035)) (node (lf 32437539397651) (lf 1548473) (lf 132506789159081) (lf 3506539)) (node (lf 1384489) (lf 129207314800843) (lf 134706483716275) (lf 1597464)) (node (lf 96768768688294) (lf 14832836821) (lf 139104597278908) (lf 11677728814))) (node (node (node (lf 927837190347636870) (lf 14630518874) (lf 927837190347636870) (lf 927837190347636870)) (lf 66524279136281) (lf 53332690051161) (lf 3211591)) (node (lf 51131384569883) (lf 1745091) (lf 129758144512202) (lf 3539315)) (node (lf 32438747504683) (lf 5302214727) (lf 139104933028083) (lf 12482723868)) (node (lf 1080961229026328744) (lf 12617969311018801217558) (lf 3195139) (lf 12214640694)))) (node (node (node (node (lf 4764803079) (lf 136351925076026) (lf 4764803079) (lf 4764803079)) (lf 8929061901273685835922) (lf 66526963769369) (lf 3375389)) (node (node (lf 14161436819) (lf 16107044965) (lf 14161436819) (lf 14161436819)) (lf 102816351084699) (lf 57731273482311) (lf 3391835)) (node (lf 1482915) (lf 8486430125394151096454) (lf 139104396091565) (lf 3506559)) (node (lf 8633913991695749628042) (lf 1728595) (lf 1761463) (lf 12483584058))) (node (node (node (lf 40133852274697) (lf 16107724912) (lf 40133852274697) (lf 40133852274697)) (lf 12685058197) (lf 121510733373595) (lf 3162419)) (node (node (lf 12282159251) (lf 138554169589866) (lf 12282159251) (lf 12282159251)) (lf 12685107373) (lf 62129454243881) (lf 3424615)) (node (lf 88858040197222780681601030) (lf 58829174317131) (lf 132506990739632) (lf 15704342544)) (node (lf 26941189349391) (lf 8043744303020015894674) (lf 70926889558077) (lf 16241279011))) (node (node (node (lf 13691363466) (lf 136353267253326) (lf 13691363466) (lf 13691363466)) (lf 12416639143) (lf 68725718556701) (lf 3506491)) (node (lf 50031738707979) (lf 581699) (lf 1925227) (lf 3342701)) (node (lf 7046766601) (lf 8043708269824413548682) (lf 16309182643) (lf 786456)) (node (lf 1450033) (lf 16443416725) (lf 1056863) (lf 128654538260526))) (node (node (node (lf 3288473609) (lf 128657491050586) (lf 3288473609) (lf 3288473609)) (lf 12416639157) (lf 1859683) (lf 3342667)) (node (lf 1269911) (lf 1876173) (lf 1941613) (lf 3408249)) (node (lf 58827831894059) (lf 13893189830) (lf 139104933028021) (lf 14362001436)) (node (lf 63225878454323) (lf 14430134423) (lf 3293443) (lf 131953610063926))))) (node (node (node (node (node (lf 1138823) (lf 13087752250) (lf 1138823) (lf 1138823)) (lf 102816619602099) (lf 66526426882133) (lf 3482023)) (node (node (lf 5570224147) (lf 827488) (lf 5570224147) (lf 5570224147)) (lf 1116994424628740264) (lf 8929260084949279064226) (lf 3162451)) (node (lf 352291) (lf 56630687883271) (lf 68727060930637) (lf 3187075)) (node (lf 129204361732267) (lf 6510207049) (lf 9298262528114529304756) (lf 15435874332))) (node (node (node (lf 9597689991) (lf 14362894422) (lf 9597689991) (lf 9597689991)) (lf 4094107701) (lf 136354006221012) (lf 3309861)) (node (node (lf 14228299922) (lf 16644874360) (lf 14228299922) (lf 14228299922)) (lf 102816283967642) (lf 1612345848116068390) (lf 3375457)) (node (lf 1876141) (lf 729161) (lf 9298240007367613317292) (lf 11677319184)) (node (lf 4094042157) (lf 63228026183699) (lf 70926621024345) (lf 14362632278))) (node (node (node (lf 5033287691) (lf 16912449603) (lf 5033287691) (lf 5033287691)) (lf 31339772796967) (lf 990912328639266970) (lf 3359031)) (node (node (lf 963870385950048390) (lf 138554706460786) (lf 963870385950048390) (lf 963870385950048390)) (lf 16980091053) (lf 108807456308923179341512744) (lf 3211625)) (node (lf 100617059360903) (lf 58829174300683) (lf 1666395641519816786) (lf 229400)) (node (lf 11142112670088899641358) (lf 7852433491) (lf 14020102025498287898684) (lf 100067235512366))) (node (node (node (lf 11745222795) (lf 15369683030) (lf 11745222795) (lf 11745222795)) (lf 12282290327) (lf 138553297895628) (lf 3547567)) (node (lf 14698373275) (lf 1663171) (lf 1630362445917470762) (lf 3457393)) (node (lf 15637749927) (lf 7315497035) (lf 66528306159669) (lf 16241279000)) (node (lf 11879702701) (lf 48934106488855) (lf 8658067569) (lf 102266795671606)))) (node (node (node (node (lf 1204363) (lf 12483035194) (lf 1204363) (lf 1204363)) (lf 102816619585683) (lf 66526426882121) (lf 3490065)) (node (node (lf 10403094675) (lf 16107044960) (lf 10403094675) (lf 10403094675)) (lf 11584834534455804051498) (lf 893029) (lf 3408215)) (node (lf 1400995) (lf 127007486189767) (lf 110016824881924623227781164) (lf 3416479)) (node (lf 129205167055019) (lf 7584096333) (lf 2040023) (lf 16643981340))) (node (node (node (lf 13355835527) (lf 1597536) (lf 13355835527) (lf 13355835527)) (lf 93091568025198314593337364) (lf 52233044189211) (lf 3162411)) (node (node (lf 47830433718291) (lf 131956831289446) (lf 47830433718291) (lf 47830433718291)) (lf 33539064438813) (lf 15638257831) (lf 3490145)) (node (lf 30239724216359) (lf 15638012103) (lf 7584161841) (lf 1597456)) (node (lf 11611234445) (lf 120410953392339) (lf 13872528070709319761976) (lf 1335392))) (node (node (node (lf 11476787339) (lf 13825212494) (lf 11476787339) (lf 11476787339)) (lf 11437260579666835947558) (lf 53332555817037) (lf 3506487)) (node (lf 10330573028832560988168) (lf 4228309039) (lf 132506789404841) (lf 3391851)) (node (lf 8486285992611741450374) (lf 120410416455883) (lf 16443662563) (lf 12214255640)) (node (lf 97318524477583) (lf 14564368595) (lf 139104127525053) (lf 113261375242286))) (node (node (node (lf 13892706439) (lf 133055269191766) (lf 13892706439) (lf 13892706439)) (lf 66524279136309) (lf 6376087639) (lf 3293509)) (node (lf 33537051025429) (lf 11953940565911115726914) (lf 130307900334251) (lf 3424627)) (node (lf 15637881001) (lf 15906480331) (lf 112434528969722038816768052) (lf 1335324)) (node (lf 16174686383) (lf 52232641372183) (lf 8657969249) (lf 117659958689846)))) (node (node (node (node (lf 1597587) (lf 128655343566906) (lf 1597587) (lf 1597587)) (lf 8929061901273753084066) (lf 53332287332377) (lf 3424537)) (node (node (lf 14161207443) (lf 15436914790) (lf 14161207443) (lf 14161207443)) (lf 103916399648939) (lf 1941733) (lf 3539287)) (node (lf 10773348927599370633250) (lf 118211393151111) (lf 139104127639757) (lf 3408255)) (node (lf 8633913991695816810658) (lf 6510157841) (lf 1990839) (lf 12214255651))) (node (node (node (lf 7305658333200028598407) (lf 15704342595) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685090997) (lf 12765570287405265141786) (lf 3457327)) (node (node (lf 47832446984211) (lf 131957099724906) (lf 47832446984211) (lf 47832446984211)) (lf 68723570745373) (lf 1044962122311188646) (lf 3342691)) (node (lf 56628540203047) (lf 1044953874296258696) (lf 132506990739632) (lf 786448)) (node (lf 15906349229) (lf 120410953375891) (lf 136905641238745) (lf 15704809578))) (node (node (node (lf 13624500363) (lf 128656685744206) (lf 13624500363) (lf 13624500363)) (lf 101717107957927) (lf 53332555767837) (lf 3391803)) (node (lf 32437539397643) (lf 1548465) (lf 136904835670185) (lf 3539307)) (node (lf 7046766631) (lf 120410416439435) (lf 134706483585203) (lf 13825064984)) (node (lf 96768768688270) (lf 16443449557) (lf 139104060407996) (lf 11677769774))) (node (node (node (lf 26939175854093) (lf 14630559834) (lf 26939175854093) (lf 26939175854093)) (lf 66524279119897) (lf 6510321753) (lf 3260743)) (node (lf 51131384569877) (lf 1679561) (lf 129758144512170) (lf 3178869)) (node (lf 58827026571307) (lf 52232104534087) (lf 136905641320629) (lf 548892)) (node (lf 1466419) (lf 12617996333166656798742) (lf 3219847) (lf 15369420854)))) (node (node (node (node (lf 1543626759) (lf 138550948364346) (lf 1543626759) (lf 1543626759)) (lf 1482805) (lf 103972048137830297449857048) (lf 3391773)) (node (node (lf 7748434236364146507923) (lf 16108003440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846779546229620890) (lf 57731273482279) (lf 3440987)) (node (lf 1417385) (lf 8486466154191170060422) (lf 139104127393965) (lf 3539327)) (node (lf 1417261) (lf 63227757764691) (lf 1117025763931635894) (lf 1597603))) (node (node (node (lf 11275411590) (lf 16241279043) (lf 11275411590) (lf 11275411590)) (lf 16443220149) (lf 120410684874907) (lf 3277107)) (node (node (lf 14429642899) (lf 133057014022256) (lf 14429642899) (lf 14429642899)) (lf 16980091067) (lf 66527500755017) (lf 3457383)) (node (lf 100617059377319) (lf 58829979623499) (lf 1990771) (lf 16107044880)) (node (lf 34637904994343) (lf 8929188018558074372242) (lf 68727329366077) (lf 16241680498))) (node (node (node (lf 1171471) (lf 138552290541646) (lf 1171471) (lf 1171471)) (lf 12416639127) (lf 68725718491165) (lf 3522875)) (node (lf 12550627475) (lf 614467) (lf 59930565173323) (lf 3285391)) (node (lf 89464347826477860678582280) (lf 8634004080183119200394) (lf 1099011914909499570) (lf 1875992)) (node (lf 26941189365777) (lf 1761367) (lf 1056831) (lf 131953073193006))) (node (node (node (lf 10035244958226898321416) (lf 131956025983066) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12416639145) (lf 63229100089443) (lf 3408207)) (node (lf 1269903) (lf 1876181) (lf 68727060930667) (lf 3424633)) (node (lf 58827026554891) (lf 113813011087502) (lf 136905641074869) (lf 14630469660)) (node (lf 32439284424723) (lf 14430036119) (lf 3326211) (lf 133053121708086))))) (node (node (node (node (node (lf 1204359) (lf 113262180548666) (lf 1204359) (lf 1204359)) (lf 100617462112403) (lf 48934106603545) (lf 3514795)) (node (node (lf 3422773267) (lf 1876064) (lf 3422773267) (lf 3422773267)) (lf 1531963) (lf 8929278099347788546210) (lf 3277139)) (node (lf 417827) (lf 98530627489893313900199942) (lf 68727060930605) (lf 3219847)) (node (lf 102815948431499) (lf 7584096335) (lf 9298276040562678857908) (lf 15704342556))) (node (node (node (lf 10134560903) (lf 14630469699) (lf 10134560903) (lf 10134560903)) (lf 7852204085) (lf 136354006221000) (lf 3326245)) (node (node (lf 14228553877) (lf 16912449637) (lf 14228553877) (lf 14228553877)) (lf 1548349) (lf 1612345298024710182) (lf 3408225)) (node (lf 1876149) (lf 860233) (lf 1974385) (lf 12214255632)) (node (lf 7315365933) (lf 102157552558725185994768402) (lf 13872528070710125199448) (lf 14630469667))) (node (node (node (lf 5033385995) (lf 16913031292) (lf 5033385995) (lf 5033385995)) (lf 31339772796951) (lf 120410617757850) (lf 3408183)) (node (node (lf 31337759301653) (lf 138555109113976) (lf 31337759301653) (lf 31337759301653)) (lf 1135011022429913260) (lf 108807751488355205353373736) (lf 3309929)) (node (lf 127005875364007) (lf 58829979607051) (lf 1666395641519816754) (lf 286744)) (node (lf 11142112669538808283150) (lf 5704933397) (lf 139104664527069) (lf 102266258800686))) (node (node (node (lf 13892706443) (lf 126458199326806) (lf 13892706443) (lf 13892706443)) (lf 828762948696850582) (lf 6510338139) (lf 3178821)) (node (lf 120409073868947) (lf 1728707) (lf 1630362445917274154) (lf 3482023)) (node (lf 12416589993) (lf 761933) (lf 68727329415253) (lf 16643981336)) (node (lf 132503030849709) (lf 52232641470535) (lf 8658067553) (lf 12214362166)))) (node (node (node (node (lf 1335435) (lf 12483076154) (lf 1335435) (lf 1335435)) (lf 133603213631667) (lf 48934106505241) (lf 3277079)) (node (node (lf 14161191059) (lf 16241279072) (lf 14161191059) (lf 14161191059)) (lf 11584834534455804051482) (lf 958565) (lf 3424599)) (node (lf 1466531) (lf 113812943986823) (lf 139104396091627) (lf 3441021)) (node (lf 129204361715851) (lf 6510190609) (lf 2039991) (lf 16912449564))) (node (node (node (lf 11208417415) (lf 1876163) (lf 11208417415) (lf 11208417415)) (lf 12416622771) (lf 12765570287955625001034) (lf 3359023)) (node (node (lf 30238247673863) (lf 133056342933606) (lf 30238247673863) (lf 30238247673863)) (lf 68723570860077) (lf 128108608413863) (lf 3514795)) (node (lf 56628003282983) (lf 13490512009) (lf 13577380161132188991536) (lf 13825064976)) (node (lf 15906218155) (lf 133605361361107) (lf 16712114409) (lf 1876131))) (node (node (node (lf 13624270987) (lf 13825253454) (lf 13624270987) (lf 13624270987)) (lf 11437260579666835947542) (lf 68725987057755) (lf 3522871)) (node (lf 10330573028832560971784) (lf 1432179320012849198) (lf 136905372803273) (lf 3441003)) (node (lf 8486322021408760414342) (lf 129206509478091) (lf 16443662547) (lf 12482723864)) (node (lf 96218744414351) (lf 14832804051) (lf 139104597410012) (lf 117659421818926))) (node (node (node (lf 113811198697607) (lf 136353804124246) (lf 113811198697607) (lf 113811198697607)) (lf 31339772715033) (lf 6376087631) (lf 3342661)) (node (lf 51129237069845) (lf 1646787) (lf 130307900137643) (lf 3473779)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 112434676543674628493180980) (lf 11677319196)) (node (lf 16174686381) (lf 12617996333166656897094) (lf 3162371) (lf 119858981978166)))) (node (node (node (node (lf 873787397950750854) (lf 131953878499386) (lf 873787397950750854) (lf 873787397950750854)) (lf 8929043885775664726162) (lf 66526963769417) (lf 3490073)) (node (node (lf 12013756563) (lf 15704342629) (lf 12013756563) (lf 12013756563)) (lf 103916399648923) (lf 2007269) (lf 3178841)) (node (lf 1384611) (lf 127007486173319) (lf 139104127639725) (lf 3441023)) (node (lf 8633859947400709554314) (lf 7583899665) (lf 1892567) (lf 12215148598))) (node (node (node (lf 13745036271623) (lf 15705071722) (lf 13745036271623) (lf 13745036271623)) (lf 12416622741) (lf 121510733439179) (lf 3506479)) (node (node (lf 47832446984199) (lf 133056611369066) (lf 47832446984199) (lf 47832446984199)) (lf 11658617006051033448476) (lf 1908841) (lf 3359079)) (node (lf 56628003266567) (lf 1663051) (lf 16175169712) (lf 1875984)) (node (lf 8707709976289488486540) (lf 133605092909203) (lf 1121530463204868280) (lf 16107044899))) (node (node (node (lf 15944059559947) (lf 131955220676686) (lf 15944059559947) (lf 15944059559947)) (lf 101717107957911) (lf 53332555702301) (lf 3440955)) (node (lf 50029725442059) (lf 1515697) (lf 8855486620552901755048) (lf 3178861)) (node (lf 7046832169) (lf 129206509461643) (lf 16309313747) (lf 14362001432)) (node (lf 96768768655502) (lf 16443482325) (lf 1139544861982818492) (lf 15369355310))) (node (node (node (lf 26939175854089) (lf 15369715802) (lf 26939175854089) (lf 26939175854089)) (lf 66524279021593) (lf 8657838173) (lf 3342663)) (node (lf 10478020865789331144716) (lf 1745097) (lf 129758144315562) (lf 3309941)) (node (lf 58827831877675) (lf 12322848423038629232654) (lf 139104664576213) (lf 1597468)) (node (lf 32439284441139) (lf 12617996332616565440534) (lf 3260675) (lf 126456051843126)))) (node (node (node (node (lf 4764852231) (lf 13825065027) (lf 4764852231) (lf 4764852231)) (lf 3825639475) (lf 136903762043093) (lf 3178789)) (node (node (lf 15944596496403) (lf 16241279077) (lf 15944596496403) (lf 15944596496403)) (lf 103366643826858) (lf 57731273252903) (lf 3473755)) (node (lf 1482921) (lf 1646665) (lf 9298240007368016167116) (lf 196624)) (node (lf 3288703019) (lf 63227623530515) (lf 2039929) (lf 13825064995))) (node (node (node (lf 1138699) (lf 16241942642) (lf 1138699) (lf 1138699)) (lf 9002857885867424759956) (lf 120960977617098) (lf 3309875)) (node (node (lf 12282159239) (lf 136355548954736) (lf 12282159239) (lf 12282159239)) (lf 139100906021045) (lf 66527500754985) (lf 3506535)) (node (lf 96218610196615) (lf 58829040082955) (lf 64329148555347) (lf 16241278992)) (node (lf 11142112670088899674150) (lf 8929206032956583854226) (lf 14020102025498824900700) (lf 16643981347))) (node (node (node (lf 25839664226315) (lf 119861129461846) (lf 25839664226315) (lf 25839664226315)) (lf 100617327796375) (lf 139103053766869) (lf 3326269)) (node (lf 14698111123) (lf 680003) (lf 59930565173291) (lf 3375473)) (node (lf 11879653543) (lf 8634058123378647646346) (lf 2007157) (lf 15435874328)) (node (lf 26941189333009) (lf 52232775721043) (lf 778303) (lf 133052584837166))) (node (node (node (lf 1204243) (lf 133055537627226) (lf 1204243) (lf 1204243)) (lf 16711622839) (lf 106993846205060452603936802) (lf 3440975)) (node (lf 1237135) (lf 1026937276964864194) (lf 62129722712141) (lf 3449251)) (node (lf 58827831861259) (lf 13893189774) (lf 139104664330421) (lf 786460)) (node (lf 63225878470707) (lf 972895731106496662) (lf 3350935) (lf 136351656640566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232639a81e30fa5 0x216a285c48d0a15 0x232e45f8891070e 0x1aec466c6ff0c65) (w 0x2346026837e919f 0x234e44484b91121 0x12e446ac41b0ebd 0x223420d876291af)) (q (w 0x235444448d9917e 0x34415048d59162 0x237637f86fc91b7 0x237e37e86ff0dc5) (w 0x238637c87130c5d 0x1bf4471c6ff0d51 0x239e25c85a691cb 0x23a630587110bc1))) (q (q (w 0x16aa475c7130df1 0x1c42476c6030dfa 0x178435287118e26 0x23c6389865291df) (w 0x23ce45683990e71 0x45433686a30c49 0x181435e48f585da 0x1be247cc4a711ef)) (q (w 0x23ee2f087118e22 0x1be42d448fd91ce 0x2406475864491ff 0xdea481c353087d) (w 0xc4c1bd49058602 0x2426025837e920f 0x762306c6af0c19 0x4d40df490b831a)))) (q (q (q (w 0x243e0b882a2921b 0x2244488c3990e81 0xe6443e4913917e 0x21f42288788922b) (w 0x246638d85e0922f 0xe0248dc3010705 0x11a442f491d8602 0x11b4439491f88ce)) (q (w 0x70a48fc91f10c2 0x84400b492182f6 0x1c1431d4923821e 0x249606181008c77) (w 0x249e19684af09b1 0x178c2b582ab0b81 0x16b446f852e8ad7 0x178c27e84b91253))) (q (q (w 0x75402784f69257 0x6ac0d785d0925b 0x24c62878532925f 0x1a9a499c50f09e5) (w 0x5a49ac70b0e1a 0x1faa49bc8250f4a 0x1c2249cc7c500e2 0x1abc356493b8c16)) (q (w 0x1a0637386808d5b 0x1922341c6af0d05 0x24fe128893d8c06 0x1a9434cc7130d31) (w 0x250e303865a9283 0x1a824a2c70d0ca9 0x1ea400b49439286 0x211c00b49479052))))) (q (q (q (q (w 0x20b400b49498f86 0x1e6c00b494b8f5a 0xed400b494d900a 0x1c5e38b85e0929f) (w 0x2546230834d0885 0x254e3e880711095 0x25564a380671095 0x21324abc6050c69)) (q (w 0x5a4acc94b00ce 0x20943d2884900ce 0x21824adc95908d2 0x256c4aec46b08e2) (w 0x213403887d292b7 0x253e4a7844692bf 0x11a442480710f9d 0x1ebc00b496192be))) (q (q (w 0x37c07180168f5f 0xb94173843e92c7 0x221c233887692cb 0x224c233888292cf) (w 0x25ae389864492d3 0x1fc42d5890104a1 0x181c326496d9122 0x125424b85ce92df)) (q (w 0x25ce37f868e92e3 0x1be4345c7130d15 0x1fa43cb801692eb 0x18d4373871892ef) (w 0x25e60e286358bc2 0x7144bdc6090c71 0x118417f497d8d2a 0x1fb420487fe92ff)))) (q (q (q (w 0x1a2c35249818fe2 0x2616386870a9307 0x4a24c3c0710201 0x1f0c3f1898983ca) (w 0x1c40ea498b9152 0x262c0f487e2931b 0x21943d281289317 0x264633382ec931f)) (q (w 0x264e24a84970ba1 0x265645487c30251 0x189a4cbc26503b1 0x11022ffc1150bfe) (w 0x7a44c44627812a 0xb640d4829e9313 0xaf415049998576 0x267607281009337))) (q (q (w 0x267e40684691011 0x268603380650f99 0x39407080dd128d 0x26960c681d29347) (w 0x3844d3c0650201 0x38406e80169353 0x26b60f682d89357 0xa3c4d7c9450c8d)) (q (w 0x37c00b49b184a6 0x26d6386869a9367 0x26e621889b78d1a 0x22424ddc3130701) (w 0x22424dec5e70bc6 0x1ffa4dfc5e90bda 0x1a424e0c7f10bd6 0x233432449c391ee)))))) (q (q (q (q (q (w 0xc724e2c1c5119b 0xe8443c49c785c6 0x6bc0e949c9915e 0x12924e5c1e70a6e) (w 0x1f2c00b49cd8972 0x1e8400b49cf8f26 0x11f444549d19042 0x22242f588b093a7)) (q (w 0x275e085814c93ab 0x75a4ecc1650a71 0x1c6a4edc13d03d2 0x17ac45f471b8d5e) (w 0xa7a4dfc9bf111a 0x14e24eec2b9040a 0x181437249df8662 0x1f3c20487e08dcb))) (q (q (w 0x224c229887293c3 0x132c19a49e38efe 0xe04018894a93cb 0x27a62b085aa93cf) (w 0x1d6a4f5c7130d95 0x11a444889ed8822 0x27c618b838093df 0x27ce25982d703ad)) (q (w 0x58412d8033029d 0x222449581db03ae 0xe044f987ad04d2 0x2134038889113de) (w 0x14e24f7c47108d2 0x27d62d689f3896e 0x944322860b0df2 0x4ac12d87f10166)))) (q (q (q (w 0x1d6c20881ed03ae 0x224413485df0bb6 0x224c44589ef111a 0x11a4238884d00e2) (w 0xac40bd829093df 0x344072880d0efe 0xb4c15049f78bbe 0x223c0ff880d13f3)) (q (w 0x4d40fa88890b22 0x9743f88251049e 0x194c4fb81010152 0x27ee13485df0c8a) (w 0x27f608e81230509 0x22344ffc2d70a71 0x1584447859111a6 0x1be42d685ab096e))) (q (q (w 0x1d6c20889fb0c16 0xf7448f82690bb6 0x1f4c44588931122 0x25b24fdc46913de) (w 0x120c09a855d0abe 0x177c2ed85911112 0x1fc444387ad105a 0x7fc150880c9403)) (q (w 0x93c1698a0383ea 0x1d6c3f882690166 0x177c37c860b0c8a 0x27b42d54a0588d2) (w 0x176c2b08a05140f 0x2816234889104d2 0xac40bd86550519 0x248c323880d0c02))))) (q (q (q (q (w 0x2cc500825103ea 0x4d43ad877f0822 0x223c2c883b91112 0x9a42ef87f1140a) (w 0x11a44458891105a 0x28161ee891f01be 0x282619b839b088d 0x1b2c37484e90a8a)) (q (w 0x5ec37c860b1417 0xa84208880d0b56 0x9a42ed82d30eb6 0x11f412c83dd123e) (w 0x165444785991112 0x1654447856108d2 0x256c03380df140a 0x27bc3e989fb00da))) (q (q (w 0x224442688931116 0xf742388469123e 0x27ee29c888c93df 0xa7c1518097042d) (w 0x283637f86ec940b 0x234c4fd4a0f8cae 0x182c37c85a9096e 0x11f42ed85470dd2)) (q (w 0x224c2b0888b1112 0xe0442649fb9122 0x75c2378a118066 0x3944d580fd10e6) (w 0x1eb441689fd032e 0xa8414f805105ae 0x27ec0fa81ff101a 0x165c13482d705a6)))) (q (q (q (w 0x164c447859b0fe2 0x1f4a509c9ef10c2 0x234c09a888d03da 0x1be432385a9049a) (w 0x1ba4375860b0c02 0x177c2ed854713f6 0x1584445888908fa 0x223250ac8911126)) (q (w 0x13ec27e8a178a6a 0x1c4e38986e89433 0x223450dc4fb0a6d 0x287e27d8534943b) (w 0xe02510c16d0a71 0x254c4258a23862a 0x39441480e51356 0x65c0dc846b08ce))) (q (q (w 0xd72512c10d00a2 0x11042238a2786d6 0x6e44a980711453 0x151c30486f29457) (w 0xb8c17383fe945b 0x21f41cc8732945f 0xb8c172837a9463 0x28d603680169467)) (q (w 0x28de3f7813510f1 0x1bac51cc70d0c8d 0x5c40fa829e9477 0x170c0e3824d054e) (w 0x180438486310c8e 0x176c37486eb0c16 0xfe42234a3d8bbe 0x24ec3744a3f86f6))))))) (q (q (q (q (q (q (w 0x7fc15885470b86 0xc541c14a418bb6 0x2592522c0171487 0x291e17882f308ca) (w 0xa12524c4591481 0x291c00b81170236 0x284c235846712aa 0x292e2cd806d00ce)) (q (w 0xde423283d307fd 0xed42238441069a 0xa7a526c0bd01be 0x27f416981f5032e) (w 0x29044058a3d0a8e 0x4d42b0847d08b2 0x1fbc43c887f0efa 0x9a4526887b12a6))) (q (q (w 0x174509846b08ce 0x165c2cd807100ce 0x28f652580130b26 0x21aa525c6f90b59) (w 0x148c29b8a4f8732 0x1be2528c865069a 0x16ac529c28d11e2 0xee4436856103fe)) (q (w 0x5ec1588a51088e 0x27f40cb82a3133e 0x9a42ef85db0fda 0x258443487a500e2) (w 0x1d5c20d873108d6 0xb4c16b877b1426 0x28f449b891f01be 0x2946033806d13de)))) (q (q (q (w 0x1bf42e186030e1d 0x15844cf85ab0562 0x96443682a10dfb 0x11641698a510b2a) (w 0x37c3ab841b0ef6 0x1b451e891f126e 0x27bc13485db00ce 0x1345134a3d9426)) (q (w 0x39415284470882 0x7d40ff839b100e 0x289e41085470a8a 0x1be42d5841b0ea9) (w 0x11f451386e90c16 0x1fac42988590ac2 0x21542cd85970b26 0x176c51e88491096))) (q (q (w 0x11ac23389ef04d2 0x3944fc4a3d9426 0x151c0fa81ff100e 0x16ac37c860b0dd2) (w 0x158423e87550836 0x164c3f5885310b2 0x212c42a859b0b2e 0x119c13485db1092)) (q (w 0x2f400b4a5188d6 0x4041aa8a558182 0x288c00b4a57888e 0x295c52cc0df01c6) (w 0x11f42ce85450736 0x23ca52dc53d0932 0x11642df84fb0a6e 0x21aa52ec5db0f0a))))) (q (q (q (q (w 0x297e27d84fd0a6e 0x176c3bd84590b7e 0x165c52d8a5c94c3 0x14dc45a4a5b94c2) (w 0x11642df84fb0732 0x29762ed87870e76 0x13ec27e85371179 0x164c3c584590b7e)) (q (w 0x1c2c52e8a6114b6 0x1bec30586010dd2 0x296e2ed85ab0df2 0x297643585931179) (w 0x298639f85930e61 0x124c19684ab09b1 0xe6452e8a210a72 0x125429144ab8702))) (q (q (w 0x165c2c988ae94bb 0x219c2c8886c94c7 0xbd42914a6394c6 0x14e424984d90a6e) (w 0x2982533ca2114cb 0x9a452d85610956 0x39422c86fc8957 0x166c080877b10da)) (q (w 0xb5c255859504ba 0x28f452882690bb6 0x97652389ef1426 0x972255c0310701) (w 0xa1237eca130836 0x45c08d87a50b36 0x8bc11a82a0947b 0x296e4c286fa94a3)))) (q (q (q (w 0x235c27e85a90b7e 0x974533847311b2 0x27f43b2856105ae 0x1d842cd85970b26) (w 0x176c51e86fd0eae 0x9764f78a1304d2 0xb4c1508a25053d 0x151c0fa81ff1016)) (q (w 0x16ac37c860b0dd2 0x15843ac89fd0836 0x1fbc43c887f08fa 0x21ec2cd85970b26) (w 0x9a42ed825d123e 0x1f8a12eca1308ce 0x128c095813503ae 0x16b437c860b0d6e))) (q (q (w 0x106c53388c10972 0x176c4fe876905ae 0x11f42cd880104d2 0x164c46285971166) (w 0x29344a444739176 0x21c4239806700da 0x27bc12e896910ba 0x5a12eca1308d6)) (q (w 0x19c0368473949a 0x4041fd8a568dfb 0x1bf4512ca5911af 0x210c42d886f1102) (w 0x119c235825d0f82 0x14d212ec9ef1426 0x4d443587cf03da 0x171412684fb09fa)))))) (q (q (q (q (q (w 0x182c30087090c8e 0x116414786530caa 0x267c3bd82b103fe 0x177c2ed80d101ca) (w 0x1c224f7c861123e 0x7fc2e2824f12d6 0x6bc502899f0562 0x284e2ef85db09f6)) (q (w 0x284c51ec535149d 0xb4c398877b08b2 0x27bc08080a905ae 0x21c443487ed131e) (w 0x219c43688610f4a 0x16242c5858f04d2 0xa0c140858d0b66 0x75c3e949ef84ba))) (q (q (w 0x246a509c12b026a 0x138c2538a57866e 0x180430286cd0d7a 0x284c12886470c96) (w 0x2cc16b85df1432 0x223c426875b08fa 0x224c44587f11112 0x163c13489ef08d2)) (q (w 0x25742d985890b16 0x20224f7c25d0b1a 0x5c40bd81f5054a 0x18bc32281c7049a) (w 0x23341264a598bbe 0x7d4535c1c714d3 0x2814536c2a102e2 0x29aa502c5df0576)))) (q (q (q (w 0x267c537c1ff02f6 0xa041418129140a 0x19c036801701be 0x21a442487ed026a) (w 0x219c43688650f4a 0x162c2c782690bbe 0x258402e891f0b12 0x29ba502c58d12ba)) (q (w 0xf9c2534a6f8bbe 0x181437586bd0a96 0x29c6323864b0c02 0x65a539c5df049a) (w 0xa841528a758356 0x203453981f514ef 0x1b44a580df14de 0x213423e813500ce))) (q (q (w 0x222c3f88889111e 0x6e450284690f5a 0x291c4f7805d12c2 0x16242c6895d123e) (w 0x9a412e858f0b16 0x3940338a7684bb 0xf74238891f109a 0x26ac53b49ef8f5a)) (q (w 0x29d253cc06700da 0x29d615082a5009a 0x29ee426846f10e5 0x29d44168a7901ca) (w 0x1c142f74a7d8f5a 0x454001861f14ff 0x2a0e0ba817d1503 0x223c5378a7d1019))))) (q (q (q (q (w 0x2a160fa81b900ba 0x131a543c5630b55 0x2a2624581150a02 0x159c2a283c7019d) (w 0x44c0ad84bb0a1a 0xbb420a8a871512 0x5f427284e9067e 0x17cc30780030172)) (q (w 0x187c33386c30dae 0x19d42f885f50bf2 0x8418386710ce6 0x129c24582db0646) (w 0x192435d82510946 0x184c37c86cd0dd6 0x18cc30586010c06 0x177c2ed862f0c62))) (q (q (w 0x33e23e846908d6 0x5c40fa80fd0549 0x1e6c37e899e8227 0x119c403880b100a) (w 0x71c089817d88d6 0x29bc10081f9019e 0x33e083805d0bbe 0x21fc41f86fd10d9)) (q (w 0x11a406787bd10b2 0x33e542846708d6 0x7fc42a8a791029 0x20dc3da88b708d6) (w 0x7d40dc80cf1116 0x44e20d85aa819f 0x182c3ab855f0df2 0x37c1dc8a590aba)))) (q (q (q (w 0x120c033806d002e 0x21bc43287a51092 0x1742ed846910d2 0x164c48f895d0b12) (w 0x16ac1f18250867f 0x182c30186f90c92 0x157431786330abe 0x252c0bd83b9038e)) (q (w 0x120c033806d101a 0x2184448884d14fa 0xcfc3d688871116 0x16244ae891f148e) (w 0x176c0fa80cf0b26 0x6e424c805d0bbe 0x16345398860819f 0x222c24c89fb08fa))) (q (q (w 0x8440368958878f 0x164c4ae884d14fa 0x20341e3888f0acf 0x71c0dc888b02f6) (w 0x180c31981c503b6 0x174067824d0c92 0x84440443c78bbe 0x5ec19f8067002e)) (q (w 0x1e94412884900da 0x11a4235859310d2 0x17ce29c886a867f 0x1cc425181e3096e) (w 0x17e60ed886d08fa 0x4542b28569118d 0xe9c34285f10c3e 0xb7c24783c502ae)))))))) (q (q (q (q (q (q (q (w 0x11f42a585470946 0x19cc37e887e8ce7 0x8c410b801500fe 0x268c15282a3021e) (w 0x289a339c58d00da 0x2164425856108fa 0x1634339885b10ba 0x180437582410bf2)) (q (w 0x192c30286bd0c8e 0x7140cf8171020a 0xcfc234846b08ce 0x180c31981c7078e) (w 0x177c067824d0c92 0x21ea19fc49900ba 0x1ed443488550dfa 0x11ac23385f9906e))) (q (q (w 0xcfc0be467388d2 0x18cc0e3867302f6 0x33c12686490c06 0x33e1e3805d0bbe) (w 0x28a20bec70d0dd5 0x21cc4a580df076a 0x11bc4ae806500d6 0x20b44af87d306e2)) (q (w 0x37c1da8a2a867f 0x254c3e6806b13a2 0x1e4c23943c79342 0x291c1e3807100da) (w 0x11ac4b089531342 0x33c239c33f08ce 0x151c38986f8819f 0x151c51d824e8ce7)))) (q (q (q (w 0x4d423946758bbe 0xf8c12740cf819e 0x180437c86470b56 0x176c37486eb0c16) (w 0x24042d544738bbe 0x15241f483df049e 0xf7e2ef85db08e6 0x7d40ff89ef1019)) (q (w 0x158403883df08e7 0x25744308891109a 0x16442cb858b111e 0x1b0e06788931112) (w 0x20244fdc07114f1 0x11ac3d288251092 0x27ec4094a2788d2 0x165c42987b11066))) (q (q (w 0x11ac0fa81ff144e 0x21e24fdc46914c6 0x214c3d888330dfa 0x11ac2338a298b2e) (w 0x70c0ed85369457 0xe6427d84df10d6 0xe6c22084490b7e 0x1ba438585470a92)) (q (w 0x1bec30586010c5e 0x177c2ed85ab0df2 0x24dc06f873100ba 0x11ac424806700da) (w 0x106c3ab4a7388d2 0x11ac4b08a7314fb 0x21bc438891f08d2 0x28ac43488670b16))))) (q (q (q (q (w 0x1b0c4fd846914c6 0x162c43749fb819e 0x298c43888670ac2 0x22c42b088b29457) (w 0x27ec515858d0b2e 0x33c361846914c6 0x182c3748546819f 0x1faa4fdc1f50d87)) (q (w 0x1fa43cb87ef0dfa 0x119c0678a738b36 0x29f42d54a8588d6 0x2a2623485db0df2) (w 0x4ac545c17b038d 0x151c0fa8267144e 0x2a24305862f0dd2 0x219c05d856108fa))) (q (q (w 0x166449b886f10da 0x19c036858f0b2a 0x21c442489610fda 0x11ac2348a8510d2) (w 0x33c02e825d0bbe 0x99c09584a6950b 0x151c2a281f507ce 0x281a544c6b70dd2)) (q (w 0x2ec544860b0df2 0x2134033806d1296 0x2574430856108fa 0x166c448888f1112) (w 0x1fc42c785950b32 0x33c54288931116 0x29e2067c25d0bb6 0x13ec2994a07841a)))) (q (q (q (w 0x203415885c114f3 0x169c44684b7140e 0x1d6c3bf841111ce 0x2a2430586f90e12) (w 0x14f423e859d0176 0x222c3d6882d0bb6 0x252c4b081b910c2 0x2574426806700da)) (q (w 0x1d6a542c59f0932 0x16543f88a8d84e6 0x94a542ca85111e 0x2a3e2ef85471476) (w 0x25840dc847310c1 0x223c2c787f112ba 0x1ae425344738b12 0x2a3c37583ed0c02))) (q (q (w 0x4d423e84730a8e 0x163c2c487f1111e 0x21844458a851122 0x1ae2542c95d12c2) (w 0x129c548c6eb0e1a 0xfa41f68a938a96 0xfb6538825287d3 0x1fc409a83e987d2)) (q (w 0x1584448858f08e6 0x218444585df08fa 0x2242538c95d12c2 0x2a5e3f88a95951a) (w 0x2a1254cc5950b12 0x29c654c888f14e2 0x22242cc858b152d 0x18c40e34a7194e2)))))) (q (q (q (q (q (w 0x2a663008a83150b 0x2a5a54dc2a70b81 0x29c454ec59b0b1a 0x29c6067825d1126) (w 0x1d621e3c821078d 0x1bf2526c755149a 0x2a7e52389d10e92 0x255454f80670ea9)) (q (w 0x1b43aa4a4d949a 0x29c42358467149a 0x12642ce80cf04e6 0x2a7e29e82410b3e) (w 0x211c3e186fd10e1 0x1d5a550c96910ba 0x33c1398a9f1452 0x29c4234846b08ce))) (q (q (w 0x22c42cb886e9453 0x162c2c68866953f 0x2bc54c4a9f953e 0x7d42a38a8f0dd6) (w 0x1dec22c8a41144e 0x1fc3ab826b04de 0x1b40338135126e 0x208c42489610f46)) (q (w 0x1742ef886310e2 0x2a7c23e846b019e 0x2a6653884691452 0x216c3e088430df9) (w 0x2a642c68aa39102 0x28a4538846b08ce 0x2a662b08aa09453 0x2a6654c886f1546)))) (q (q (q (w 0x14e40f785230a65 0xe641bd886b069a 0x129c2518301096e 0x2a7c31986030d76) (w 0x163442488650b3e 0x14e2550c46908d6 0xaec0948aa389a2 0x21ac51388090462)) (q (w 0x76c0f1817b05b2 0x9742ef81c5038e 0x25843d2886500ba 0x11a42c6846b0e62) (w 0x11a43988aa114e2 0x4d42c6891f14e2 0x163454f896108fa 0x17e45148a990b3e))) (q (q (w 0x29c4233846b08d2 0x16242c6886c8bf3 0x230c2c9886e9453 0x20fc37e4a299452) (w 0x164c3de885910fe 0x17e451482730eae 0x11a42358467019e 0x165443640cf94e2)) (q (w 0x164c3fe45f98fda 0x99a2fcc5f90b36 0xa3437ec12b03ea 0x182c3178653038e) (w 0x116415885c30e12 0x15844cf817b0ef6 0x24dc43780bb140e 0x1c403680670b1e))))) (q (q (q (q (w 0x21c442489610fda 0x29cc43487a5104a 0x11ac23480cf0bf2 0x176c02e8a7108ce) (w 0xa067c25d0bbe 0x4dc538c5f10bde 0x166408a88670c3e 0x218c2fc87ed03f6)) (q (w 0x298a539c7a31046 0x77c539813503fe 0xa3406980d503ba 0x5ec14881c3038e) (w 0xd541bf4a738bbe 0x2fc05d80169543 0x106c476870e954b 0x28ac54f85c304e6))) (q (q (w 0x65a476c8710bb6 0xb6440482a30352 0x2a9e3d282a70562 0x2aa615d81a905b1) (w 0x312555c19b032e 0x2ab615280930956 0x1712557c9450d71 0x297e2ed870914be)) (q (w 0x94c13981ff1451 0x76c0df4ab184a2 0x180c52f86331567 0x2ac432286490c16) (w 0x2aac556899f02f6 0x6e455388ed026a 0x1164434825d0bbe 0x21843ab877b10e2)))) (q (q (q (w 0x2a8455287ed0152 0x33c080895d1092 0x2a9e48f8a470f4a 0x75c0178165029d) (w 0x13f443581ed0a6a 0x662556c7a509f6 0x2ad60eb81d903ca 0x182c3228ab10256)) (q (w 0x126455685c50e12 0x176c4cf82b111da 0x11643ab88690bbe 0x2a443088710ef6) (w 0x21245508aa50fda 0x1e94067810112ba 0x2a9c3e7891f148e 0x182c36584e4956f))) (q (q (w 0x2aee0f68a4e9573 0x182c19b86cb09cd 0x171404a8709088e 0x5c41538017157b) (w 0x75c0ea82d9005e 0x176c24c8aad1576 0x19141274aad8f4a 0xa8437c81f50c16)) (q (w 0x9cc20d82a70b56 0x2ab45158a9f11da 0x1fb455387cf156e 0x2a45508aa50e62) (w 0x9742ef85db0202 0x1d5c4ae884910d2 0x1dec22c8a470f4a 0x218443880cf123e))))))) (q (q (q (q (q (q (w 0x297c3188ab2954f 0x194c32a860b0c02 0x177c0bd81350522 0xb640d5819894bf) (w 0x1f3c55d8aad83aa 0x21a4476873114be 0x3443d2875708b2 0x21c415880e501c6)) (q (w 0x7b429c48ed8ef6 0x21ac25b87cf14bf 0xa4447385a702f6 0x182c30086530df6) (w 0x106c2e187090e16 0x166443788670ac2 0x23b42fc87ed0b1e 0x344072899f0562))) (q (q (w 0x1d5c3bd8459154e 0x176c430886910e2 0x33c48f825d0bbe 0x252c50c8abc91db) (w 0x404094802f02ca 0x2a840cc80e50572 0x75416c81710356 0x1eb448f85db03ae)) (q (w 0x2574426888b110e 0x53c2c788d29433 0x5c40ec80330966 0xdfc1c0833709ce) (w 0x180436586e10a5e 0x1714384870b0c16 0x7a40f6888d09fa 0x1eb42ed8a1903b6)))) (q (q (q (w 0x1b864ae884d1116 0x2a844f3c20913cd 0x262407282a10202 0xa9c15882d9101a) (w 0x1eb43bf8893110e 0xa844f381009433 0x2a840cc80e50572 0xcc1c049e78f5a)) (q (w 0x11a44ae8a10954f 0x37c31381009423 0x26240f289e68c4f 0x40401781d703b2) (w 0x1eb4550894b110e 0x28440ec4ab38c4e 0x221c4c481e513ce 0x1b8422486271296))) (q (q (w 0x247c4ae884d1542 0x39455684690f5a 0x286437084491566 0x1eb4550889304ba) (w 0x25744768469109a 0x29c2370c0cf123e 0x45407b861f013e 0x7740ef807500be)) (q (w 0x1d62ef81bf038e 0x7fc2b0827307bd 0x16442c5888f1122 0x1fc409a888901ef) (w 0x18c403a812b04ce 0x8c430586010c36 0x194c32a817b043a 0x27dc07d880d058e))))) (q (q (q (q (w 0x1eac48f80d101ca 0x1dfc44988851056 0x15224f3c2a708d2 0x11a407b4a118ac2) (w 0x279c255810081ef 0x1b843e9875b1116 0x2a84313894b0032 0x33c48f895d109a)) (q (w 0x11a412e873505b2 0x78c49549e791da 0x14dc1398411111a 0x94a495c8891122) (w 0x28660ff828d135e 0x24ac556c589111e 0x2cc07b88891426 0x24ae0bd84690bbe))) (q (q (w 0x11f447388eb1511 0x22242b08411111a 0x2fc4488537111e 0x1fc42c785950b32) (w 0xaec0da880d1256 0xb64153873513ce 0x222c449825d0bb6 0x252c37087d30eb6)) (q (w 0x25744268aa10c4e 0x23b423480cf123e 0x6fc37e854691d7 0x180430186310dda) (w 0x203432a865702f6 0x158423e80e513ee 0x224444788890202 0x163c2ca8599017e)))) (q (q (q (w 0x6fa37ec91f0bbe 0xa3409a865912ae 0x5ec07b81ff1112 0x24ae23485df0562) (w 0x279e07282d50545 0x22443198273127d 0x223c09a8589037e 0x24ae07b892b1112)) (q (w 0x2cc4f3880d02f6 0x23ac0ed86fd0fe2 0x224c2ef86271296 0x1f4c3ad877f1116) (w 0x213455086e11556 0x1eb4067891f12ba 0x23ae12e88ed08d2 0x11a42ef80b31255))) (q (q (w 0x37c4a5492b82f6 0x2a9437e8101127f 0x279c406892b0fe2 0x2a843ad877f03b6) (w 0x2574234884d0f5a 0x24ec54446fd923e 0x22242b0847d0b86 0x16645528891111e)) (q (w 0x1eb42ed858f0b2a 0x1dc0e3493b88d2 0x180c3098633019a 0x94432286490c16) (w 0x2cc2ef82730822 0x279c556889093cf 0x3dc49588891426 0x2cc23485df02f6)))))) (q (q (q (q (q (w 0x94448085ac81ef 0x104450984b71257 0x2244444816f04e6 0x16242c8802f004e) (w 0x24c09482171296 0xa9415d82b90202 0x2cc07b880d01ca 0xa9c39a893b0fe2)) (q (w 0x23ac22486fd05b2 0x2a8437087d31556 0x222c426877f0eb6 0x11a43d688871126) (w 0x9742ef85db11da 0x247c523895d019e 0x3de0d48198804f 0x195412ec70d0c61))) (q (q (w 0x1bf65508aa48dc3 0x1f3a475c21904cd 0xe40ae48ed83aa 0x2a9c0ec415d897e) (w 0x279e1e784649277 0x27de53181350f9d 0x284e085810d03b1 0x284c5124a89956a)) (q (w 0x28965238027019e 0x1e6c23e85611491 0x1e5c3d887bd0eda 0x252c00b87c10f6a) (w 0xb1c16c4a499292 0x2ab608e811f03e2 0x1f82524ca231491 0x2922559c81b02f6)))) (q (q (q (w 0x33c07180e501be 0x164c2cb858d0b36 0x2a3a524ca47004e 0x11f42b0879b03fe) (w 0x1ef43c982a5026a 0x1f0c3da87970f62 0x2a4086810f0f82 0x2894524810111ae)) (q (w 0x165c2c6859b019e 0x1f0e52380270b26 0x2896447846b10b1 0x29263f8846b0fd5) (w 0x2ad6448846b10b5 0x2ade42e846b1125 0x1f3255dc0e50881 0x4ac09a805503b2))) (q (q (w 0xfec12889d1088e 0x191405480c1017a 0x1be4072860b0202 0x106c52085ab100e) (w 0x1d5423e845904e6 0x11ac42a88530ef2 0x15842cb85df0bb6 0x2af602a84469483)) (q (w 0x30405e83fb1296 0x203407282a50202 0x9cc50a81f503fe 0x2ad455b8a410eb6) (w 0x33c3e18a251492 0x164c2cb858d0b36 0x11ac42547c3804e 0x268a50aca7b08ce))))) (q (q (q (q (w 0xa84520c381062a 0x1df422c85c3054e 0x151c0fa81ff1016 0x182c30086e90e16) (w 0x106c2d586f90df6 0x1fbc2ed875904e6 0x163444085610b36 0x11f42c9846710fe)) (q (w 0x119c43d887910fe 0x1dfa53dc5930b2e 0x10b41474abf8562 0x1c2432b8abf0b86) (w 0x1ba4376860b0c06 0x177c2ed81ff0a8e 0x2a454a8674885b 0x166c3f8858d0202))) (q (q (w 0x26aa560c593111e 0x20b45608ac39446 0x1584216880d0f5a 0x222c23e858d1122) (w 0x223c43985971112 0x29ec2cd87f10b26 0x9c3e18969142a 0x1544a54ac1819e)) (q (w 0xff406080bd0706 0x7d45618101054a 0x1584216880d1582 0x2224447887308fa) (w 0x1eb444587f11122 0x25a450a8a7b105a 0x16342cd80cf0f86 0x9e01385930b2e)))) (q (q (q (w 0x16aa067c2a7121d 0xa4a216c401151a 0x71a3e1c5df03fe 0x182432e490f826a) (w 0x13cc27d85c48c13 0x1dec24284590562 0xc5418b886510e2 0x197623485db0706)) (q (w 0x2ad453dc5610b85 0x1de42c684590562 0x5c32e8849156e 0x9c2ed8a4701be) (w 0x197629e846908d6 0x1704560c2b10ef9 0x2204279856109f6 0x20a42c68597090a))) (q (q (w 0x197448f896712d2 0x14f423380270bb6 0x116415885c28cbb 0x15843be8ac58bb6) (w 0x247c4b4858d1102 0x194c305870908ce 0x2b142b08ab4958f 0x212455b87790b1a)) (q (w 0x14432e8ac706a6 0x434234846b004e 0x1976329860b0e12 0x2b1e424858d10b5) (w 0xd4c432848509e5 0x2a7c24c8ac711ae 0x2b142e2856109f6 0x11ac2ed84590562))))))))) (q (q (q (q (q (q (q (q (w 0x1dea562c53d08d2 0x21c2564c77911ae 0x2b24562885d11ae 0x11a42358027148e) (w 0x22041398758958b 0x2b1448f858d1597 0x197408080a9049e 0x7fc08684670bbe)) (q (w 0x191c329860b0e12 0x21e232ec6550c02 0x1742ef8953121e 0x29360358a4c958b) (w 0xd4c42d87cd04e6 0x2a642a4839b088e 0x11a42358467004e 0x29343e64a998b1a))) (q (q (w 0x253a526c46b08ce 0x44a4a7c35300da 0x2adc42d8a4d0ac2 0x9c2ed8a99129e) (w 0x182c37c81ff021a 0x195c30186ed0ca6 0x2b14523858d009a 0x1804318865d0b2e)) (q (w 0x119c23581710caa 0x1ac03687cc949b 0x43452680df002e 0x165c5628a47009a) (w 0x195430086310cba 0x2936233846b02e2 0x6bc242835309e5 0x4d40c9889510a6)))) (q (q (q (w 0x291c52681b9038e 0x9c2ef8597158a 0x5c4086846b08ce 0x180431882870a7a) (w 0x1974026805d0caa 0x151c23d84f2949b 0xd4c0c98a2b035e 0x21240dc81c7026a)) (q (w 0x9c2ef891f12c2 0x5c4086846908d6 0x180431881ff050e 0x195c30186ed0caa) (w 0x197632e804d00ba 0x1d54089c2730225 0x1976526865c9533 0x253c55b82b10ef1))) (q (q (w 0x4342358027009a 0x2af400b4a4d948e 0x30405e8abd87f6 0x4345238a4d0202) (w 0x29345608968949b 0xac43bd4a4d88ce 0x34452688711583 0x7fc32e87c3051a)) (q (w 0x19760b884690bbe 0x13cc1bd84b10909 0x110c1e7846506de 0x20241a980e5088e) (w 0x247c43288251092 0x2936234846b004e 0x253c403818d00e5 0x1c00680bd0202))))) (q (q (q (q (w 0x1974526846b004e 0x2b36523810d0a7a 0x18bc30586f91531 0x15843e68135038e) (w 0x2adc42d885300d6 0x174026894f002e 0x9c2ef85db0202 0x165c2c6817108d6)) (q (w 0x43429e865d149a 0x2af2567cacd148e 0x29345668acf0182 0x291c086853d0cba) (w 0xd4c0368a42957b 0x14406f8807002e 0x9c5238abd01ca 0x14f432e8a4d08d6))) (q (q (w 0x1b45114abd821a 0x2b3e23389a3159b 0x944568c0a90201 0x182c3178645158a) (w 0x1d6413981130df2 0x6343e88135159e 0x220443c880b0ac2 0x165c55e8969142a)) (q (w 0x176c32e8a4d0b1a 0x11ac23380270bbe 0x197629e8171021a 0x2af648f859b0fdd) (w 0x5c567c0711485 0x39402880df0326 0xd4c27981af147e 0x1fd43f58ad3890a)))) (q (q (q (w 0x2b56086859b0b2e 0x64c56bc07106fd 0x6bc526828700a2 0x1fb42cc848509e6) (w 0x21241a98865021a 0x11ac29e8a4715aa 0x119c32e8abd08d2 0x261c0c94ad9804e)) (q (w 0xf3c1de800d0176 0x6bc56c84470886 0xa1c2cc848509e6 0x212452687ed06a6) (w 0x2af45238ad510ca 0x119c013853d0cba 0x1976086846908d6 0xee41bf806d12b5))) (q (q (w 0x2b560138353088e 0x24dc56cc06d06fd 0xd4c56a805101be 0x11ac013884910da) (w 0x2b4a56dc4690cba 0x2b6c2c988591142 0x4342358027148e 0x11a432e8a630932)) (q (w 0x247c2c9887e95a7 0x119c32e8ad315b7 0xd4c24284f88cbb 0x2b4e42c88a10f7a) (w 0x1f3c56ec135094d 0xcc30581d90d6e 0x17141c187090602 0x1dec49b82b100da)))))) (q (q (q (q (q (w 0x37c0718449133e 0x13ec223843f01ca 0x13e427b847b0aae 0x164c438884906a6) (w 0x126456d8a4715a6 0x9c2ed8a630bf2 0x1974234846b08ce 0x1c2422485be8aaf)) (q (w 0x1ba406f860b0886 0x7fc036854712b6 0x12c451587ed0706 0x121427d84990b32) (w 0xd4c27c84f708f6 0x1e944388849149a 0x11ac01385db10ca 0x155c29e865d08d2))) (q (q (w 0x124424246b7948e 0x1bec54c4a2b8222 0x11ac2ed870b0c02 0x16fc22c8778949b) (w 0x13d427d85db149a 0x216c2b0859b1492 0xd4c55b846b0b1a 0x1adc2cb8a2b09f2)) (q (w 0x9c32e853d148e 0x23c438446b78aae 0x11642df48f1851e 0x1bec300877d0e16) (w 0x158427d87590226 0x165c242888109ea 0x20a43d48abd0b1a 0x1adc48f896712d2)))) (q (q (q (w 0x119c32e85570a7a 0x192a2abc0270bb6 0x7d4534465d8c0a 0x13d4536880c8d6f) (w 0x170c27d82a70562 0x9c2ef85db0b7e 0x22442b0882d1456 0x164c44788930b1a)) (q (w 0x1fc42cb8889026a 0x2032414c5570b36 0x25a60fa81ff054a 0x19140e3824d02e2) (w 0x20a4384860b0c5e 0x2a5409a89e30efe 0x177c080805d12be 0x1fc450a83710b1a))) (q (q (w 0x223c2cb88890b36 0x20a62ab891f0b26 0x29544ac83570705 0x20b41fe80c1017a) (w 0x13e2526c3710f5a 0x170a536c05100a6 0x278c3bf82b111e2 0x176c4d5880d03fe)) (q (w 0x224c3d6882d0bbe 0x20a451188f181a2 0x22442b08027149a 0x164c44788930b1a) (w 0x28542ab859b0fe2 0x20a4478806d123e 0x22444478561149a 0x166c2c685930fe2))))) (q (q (q (q (w 0x224c013891f142a 0x127412648298aae 0x2a342ef85db0b52 0x16342cb88911112) (w 0x10fc1a9884d12ba 0x15242a384490736 0x1c2432386ed0b86 0x182c30086030df2)) (q (w 0xa3c32986550cae 0x9c2ef85db03fe 0x23c641485571126 0x76432981710521) (w 0x4d437c87d30c16 0x2cc208896d0b56 0x224412085df0bb6 0xe0c0198a950eb6))) (q (q (w 0x2224426835300da 0x16242c8895d10c2 0x9c478888f0b26 0x2b62478c8290aae) (w 0x25744268ab786a6 0x20a42ab80270b36 0x2b7e1a9838295a7 0x2134570c35306fd)) (q (w 0x155c414802712ba 0x22442b0888e95c7 0x2b8a572c58d0b26 0x2b944ae884d00da) (w 0xac456987f111e2 0x38c406877f1296 0x155c44980e501be 0x28fa478c0d11052)))) (q (q (q (w 0xdbc2324a3f86a6 0x110c27983ad15a7 0x165c2c98a2b088e 0x9c416882911e2) (w 0xbdc2324ae38aae 0x10b41ff802d0636 0x16fc38586010df6 0x165c2ed8449086e)) (q (w 0x2954448889315ca 0x166c3f8858d0f5a 0x155c41688f1147e 0x20a40138ae306a2) (w 0x166c4b487f0805b 0x152218dc593111e 0x4d418d824d1476 0xed44a5806b0fa6))) (q (q (w 0x13bc01684410736 0x224c57285df09f6 0x164c44785971112 0x166c3f8858d152a) (w 0x155c013882911e2 0x72c29a402d95c6 0x12dc46987d3111a 0x1be431985a9038e)) (q (w 0x1914324860b0c06 0x224402e85df0bb6 0xb5450b442d82e2 0x1be42d484b711a6) (w 0x1f4c0e3862f0c16 0x7fc406818d0542 0x176c216824d03ea 0x224c572805d0bbe))))))) (q (q (q (q (q (q (w 0x163454a888f1122 0x5c4478859b0fe2 0x28ac013802d09ea 0x165c2ab882d0b26) (w 0x25a61c5888c885b 0x72c39a8a3b8a6e 0x13d421681350fa6 0x22242cd87f1005a)) (q (w 0x21342cb85931456 0x20b441488f1147e 0x13e2016c557004e 0xb4216c04d009e) (w 0x9c2cb85931456 0xdea016c557105a 0xdbc2798ae38962 0x111c1d8844308ca))) (q (q (w 0x256c414802706a6 0x155c4ae884d00da 0x13ca573c02d11e2 0xec45738a2b15a6) (w 0x256c22384430772 0x2574426806d06a6 0x155c4168027005a 0x2132016c8f11052)) (q (w 0x2544ae83bd15aa 0x155c416810107f6 0x111c22183cf005a 0x2132569c82911e2) (w 0xd641a98a5512ba 0x23c4016810115a6 0x155c41687ad1052 0x11a44244027804e)))) (q (q (q (w 0x247c1a9802d909a 0xe64397455792ba 0x13d4287882990ae 0x23942d648f188d6) (w 0x2b561cc885695a7 0x11ac0e5872f0a6e 0x292e25c8a4a95cf 0x44a573cae700e5)) (q (w 0xb543aa85d10abe 0x215c25c85ac95d3 0x1d5429b841b04e6 0x18bc30586f915d2) (w 0x1ac3e68135038e 0x23c40b884ef15ce 0x214c52a810100ba 0x177c2ed846b0f42))) (q (q (w 0x165c1728a2b004e 0x2ad42cd8a4906b2 0x155c2c983530b1a 0x7fc4cd880c91e3) (w 0x143c27a4ae783ea 0x23240b8888d15d3 0x180c31981c5038e 0x1f4c09a824d0c92)) (q (w 0x25a2575c0270bbe 0x72c51d4aed8a1e 0x222402e8aeb09de 0x165c17285931456) (w 0x166c524884d0e6a 0x2bb427a4a3b8aae 0x28ac0138ae71476 0x165c4268593144a))))) (q (q (q (q (w 0x1eb452a8a950202 0x29242c682e506b2 0x1cd42ab859b06a6 0x2b9c575435991e2) (w 0x1740388a9511e3 0x22244478a4d0202 0x16342cd80270fe2 0x165c17285931456)) (q (w 0x28ee1ac8a150aae 0x7d40ff899b1015 0x2bbe29c887c949b 0x71425b84b903b6) (w 0x180c37c86330b5a 0x93432286490c16 0x1744a98135149a 0x1d64080841b04e6))) (q (q (w 0x1ea4440887914aa 0x28ec2338abd15b6 0xd6450a837106ae 0xb9401385df0bb6) (w 0xd662ab85970b1a 0x1740358a8d15d5 0x22242c688911456 0x37c4a582e50b2e)) (q (w 0x39440681ff00a6 0x223c2cd87f106b2 0x173a51dc5570b26 0x2bb42d58a4d8abe) (w 0x224401385db0df2 0x5c40ec4a8d8b1a 0x194c12682930256 0x75a578c5df0c8a)))) (q (q (q (w 0x17541ff82d50066 0x182c5468aed0802 0x1cd45758a8d95e2 0x22240688a2b004e) (w 0x10ec21e8a550b2e 0x37c4a58353109a 0x39440681ff00a6 0x2a542c9888f06b2)) (q (w 0x163417287ad1476 0x2bce2ab859b0fe2 0x1cd40318a8d0fa5 0x7fc51d8a9515e6) (w 0x37c426880d1296 0xd4c21e843b01ca 0x1fc4068858d004e 0x29542c9888f0b36))) (q (q (w 0x155c1ac80530f5a 0xf5c2314a3b85ca 0x13bc11f8a8d8baa 0x76416a82d71312) (w 0x19543e1498983ae 0x191c0ea860102e2 0x4ac0a7824d03d2 0x165c01385df1312)) (q (w 0x1fc444387ad01a2 0x155c2c9888f0b36 0x1c07e8a15069e 0x14c075808d012e) (w 0x26261ac82871476 0x187c0dd815d0229 0x18400185ef0be2 0xaa4575815d80be)))))) (q (q (q (q (q (w 0x1954149828f0342 0x4d412686470c02 0x1cd403f89890fa6 0x177c3bf80eb0eb6) (w 0x34417285931456 0x20ac3d5835900a6 0x22442cd87f1110a 0x155c2cb88890b1a)) (q (w 0x6ee31582871476 0x2b0a2f7c18d03a9 0x28543d6855705ca 0x26261ac80fd1476) (w 0x262440681ff0375 0x164c447859b0fe2 0x4d43e941bb8aae 0x177c0ff8af1049a))) (q (q (w 0x2a342e849898c8a 0x2624561880c951b 0x34407e81bb0c16 0x165c444859b0fe2) (w 0xd643d68593111e 0x28ec50a82e50aae 0x16342cd87f1152a 0xa9c2e941bb8aae)) (q (w 0x44c1478a3b8abe 0x182c30086f90caa 0x177c2ed86450c8e 0xb5427785d49587) (w 0x4d43e681d703b2 0x1d54561824d0256 0x10ec072880703fe 0x292455a8a2510a6)))) (q (q (q (w 0x166c01385df142a 0x155c2c985970b1a 0x3f40dd846b01a2 0x7b45184ac386b2) (w 0x4ac09a87d103ae 0x7b448a4a3188ce 0x26bc1264aeb88ce 0x202c0b881ff0f86)) (q (w 0x177c57585ef03aa 0x12dc5774aeb88ce 0x182c37c85ad0732 0x176c0ff824d0c8a) (w 0x2bbe20d84670bbe 0x22045778a411015 0x119c39987590b1a 0x1594156815c9483))) (q (q (w 0x44c1478293038a 0x18ac37c86550c66 0x192430586010c06 0x7fc12686450c8e) (w 0x268c4a3880b00fe 0x1f4452081db1446 0x1df43ac873315d6 0x209c3d385df0bb6)) (q (w 0x165c43c8a3110ea 0x3f42c684671102 0x143c2e7415d81a2 0x2af40ae8ada8c57) (w 0x6ec2338ac306a6 0x5761ac855700a6 0x1d521accacb1579 0xd4c5248ab504e6))))) (q (q (q (q (w 0x119c235815d06b2 0x155c2cd858d0376 0x235c033894e82bb 0x155e1cc87628377) (w 0x1c7c51584f30a1e 0x164c2cb82730ea6 0x37c07e8a44929f 0x28ac0dd8a6d1463)) (q (w 0x253c3e08843158e 0x165c2c98a9508d6 0x57401383dd0b1a 0x2a54234886e929f) (w 0x29161bf884c9483 0x2914234837f1091 0x29164ae815d01fa 0xa8416c81cb0325))) (q (q (w 0x26c28b85cd0202 0x13cc0068013012a 0x117c51583bd09f2 0x2914223844305ce) (w 0x574013858b0b12 0x2b0e1398756948b 0x291454a8a4108d2 0x28c24a7c269129e)) (q (w 0x2242518c1bb01c6 0x1fb2520c7f10b1e 0x1ffa522c58f0b1a 0x11a4522886f0b36) (w 0x293c3984acb9482 0x1e5c51887ea95d7 0x532518c7e90fda 0x404133807102be)))) (q (q (q (w 0xb6400380950136 0x110c22f85cd077a 0x166c2cc8595088e 0x53407e837e829b) (w 0x2574279884d15df 0x16542cc859b090a 0x20b43d688870fe2 0x13ca578c15d004e)) (q (w 0x2094424848515de 0x16642cd88650f4a 0x11a42fc853d1462 0x5740138af108d6) (w 0x152a4a7c94f04d2 0x16242424a3183fe 0x16642424aef8b16 0x119c1ac4af18b2a))) (q (q (w 0x253c48f858d153a 0x4441748484929f 0x3f403888f0953b 0x2224447837f00ba) (w 0x166c50a894f0fe2 0x247c2cb8593153a 0x23c6013815d12ce 0x106c56288e10b59)) (q (w 0x21f425c875906fe 0x119c55e888110f2 0x13cc0b8850f11e2 0x164c1b88a9d09f2) (w 0x259c50a858d0b2e 0x57401385db123e 0x43427c48e1929e 0x165c2c981bb1456)))))))) (q (q (q (q (q (w 0x28aa0ddc44705ce 0xb9c27c88f195c6 0x253e470815d088e 0x57422382e711e1) (w 0xa840c948f191c2 0x23c427985170b9a 0x4c1dc809b129e 0x111c22181bb12b6)) (q (w 0x3f4033806d00e2 0x6ee470815d004e 0x10fc470c45f12fd 0x5740dd837e91e3) (w 0xc444b184468377 0x20a4426431187f2 0x11ac57687349053 0x13cc28781bb1052))) (q (q (w 0x164c2cb8a2b004e 0xfec080415d82ba 0x11ac410494f8872 0x6ec0ae895b905a) (w 0xb64ae802c82bb 0x111a0aec1bb02ba 0x243a0ddc0e7076a 0x11a44a5490f8bbe)) (q (w 0x25fe1fe8031126e 0x24ba54ec30b06f5 0x160a562c1230b06 0x4d45374ae387aa) (w 0x2bce11985d295db 0x293257ac25d0dd5 0x65a526c54509f6 0xafc10b4af7958a)))) (q (q (q (w 0x2bee53a82a315f3 0x112457ec55f0ba5 0x2c06073844095ff 0x1104151845f15ed) (w 0xb8c18588e09607 0x1b42582c383087e 0x13a432c8b078dce 0x20340bd87c31613)) (q (w 0x8f42e74b0b911e 0x6cc0ea4b0d8baa 0x6c40ea4b0f835e 0x2c3c2ea8b118356) (w 0x2c560af81d49627 0x7640af802f029d 0x119c3d44b1783aa 0x1440ec47a98f5a))) (q (q (w 0x197435e4b199512 0x19762ef84a7049a 0x4d458dcb190fa5 0xc4417f4b1d8256) (w 0xb8c3d688870623 0x1e844288310963f 0x117c2308b1f08d6 0x9c1bf8a15087e)) (q (w 0x160a188c3f905c6 0xdb42ea85cf047a 0x214421d82f90f43 0x5740138a1506ba) (w 0x2c7e02985930b1a 0xd7c17c836b0f41 0x16340ae802712ce 0x2abc3e147a18b26))))) (q (q (w 0x11f409a817b094e 0x1ef450987930f36 0x5c3da87970f62 0x11ac58f83151346) (w 0x165c2cd815d08ce 0x37c06883010b26 0xb8c18880530f42 0x2c6a4b3c3fd0202)) (q (w 0x252c23e80331616 0x222c3f88889111e 0x1e8406f896701ca 0x344188833700a6) (w 0x57417183fd0202 0xc462c985970b36 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(19,2064479),(22,14362984543),(58,15167218782466206608490511937305001379987890233629593414279174),(103,102814672461867),(123,8633913993345017069706),(137,113643749955257345163845657),(166,42041642840054336497993396519248871578),(174,1925215),(190,3416435),(221,986406529451647123),(302,3399983),(392,118210855813215),(397,968367388708569139),(415,1053920934329311278),(428,1117012560731390009),(483,70730093475227646187651118),(495,299616552599009877521965965362),(500,2332732149690222740870238845681702),(502,19109741770262304693208996623824502806),(534,129207784038539),(569,75264266311086103977517107),(597,113809588076679),(645,13429788191944845393964),(683,131947905089553),(691,73450877460084015860809823),(693,14020088512500382261301),(759,1058448728581857422),(761,1044952773106204758),(764,7651115062),(767,15089887040847405711394),(772,3547451),(774,3514641),(787,120960977100942),(789,1139544862318485724),(794,166584602312766),(797,3186995),(814,255045270280565551812747608102),(825,1697920838911410226),(826,287236849347511855567058911254),(832,3481935),(833,3514703),(837,3383639),(844,3383643),(854,3514721),(859,11179533087089906606118),(865,1860050425496748082),(880,2580783),(882,3481969),(894,66196326449746406966222990),(904,3137913),(905,3383667),(907,230906032537662),(909,3498367),(976,8043748801670699630687),(980,14631067743),(983,1031430977094762630),(993,94904920018759747295854618),(1044,16107814990),(1124,95665095704625),(1125,136355549659256),(1126,2548015),(1127,2941231),(1128,113813010866315),(1129,1117019159009239136),(1130,136354877718617),(1131,66196621656204428788842638),(1132,136355548889177),(1133,103366643826715),(1134,3449209),(1135,3088753),(1136,9335079443522806939842),(1137,3432801),(1138,3088737),(1139,113643749955257346237980760),(1140,227057741840446),(1141,4908803693395658425400620282462354),(1142,7895999190550123823150),(1143,194072393007166),(1144,76472970792326687528386754),(1145,131956831207521),(1146,2028448957264014187371642338213922),(1147,3481959),(1148,1914086473058533414),(1149,207266532540478),(1150,316949224343254281396377288766),(1151,15200693644017212915768),(1152,3088695),(1153,1058466873409683663),(1154,13893189703),(1155,127008023109834),(1156,113813010735243),(1157,1058448728514674830),(1158,91277699689437103546294314),(1159,91277699838055891182370830),(1160,136347495833697),(1161,16644964472),(1162,1080983763846643729),(1163,1080983764853334109),(1164,235304079048766),(1165,113813010628679),(1166,13892698183),(1167,14631485535),(1168,91277847263391892245962766),(1169,8965991420966902775942),(1170,118209782169742),(1171,9150634524630796533927),(1172,316949224232551299505336025136),(1173,2596448042192239092483072089964566),(1174,8707921645472109117579),(1175,139104596893867),(1176,139104396075240),(1177,1139543212648317130),(1178,3121505),(1179,963850593868234838),(1180,819733752497750062),(1181,932341341542793351),(1182,3449143),(1183,986373539807412320),(1184,2892123),(1185,2842939),(1186,3416379),(1187,981864992377716826),(1188,1134987379708313724),(1189,80273610948704),(1190,837749804301860922),(1191,995415928602255502),(1192,1139531116141191322),(1193,981863339888590894),(1194,8043438020307035308110),(1195,3481903),(1196,657604169670852686),(1197,13826023519),(1198,14362075215),(1199,78621524475950),(1200,963848941714653230),(1201,986394981894938758),(1202,14765744323),(1204,131947838431249),(1205,3383607),(1206,41209759584827969112032564896728399894),(1207,3498295),(1208,16980418780),(1209,3449175),(1210,3088727),(1211,819735405792378934),(1212,38689094494803559316766734),(1213,3547439),(1214,12654745684133082873870),(1215,896299348773650527),(1216,1117010367546597430),(1217,2892119),(1218,3416445),(1219,113811198787734),(1220,68125815170897999441215588833283203098),(1221,1135006074023149614),(1222,113811266068650),(1223,963869287847886934),(1224,14315123807345938333762),(1225,16980418748),(1226,1135006073687965820),(1227,824254950485975182),(1228,102816686686381),(1229,139100771729562),(1230,120409073827982),(1231,117660227199034),(1232,78624410157102),(1233,102814740168794),(1234,1058448728581857446),(1235,96217603424395),(1236,102816082477195),(1237,873801142919979142),(1238,132503769120943),(1239,2580791),(1240,153522700935644899692685508630),(1241,8080547691683338338438),(1242,3416411),(1243,2842967),(1244,12654889823513367691290),(1245,127008023109774),(1246,16644055165),(1247,16644964481),(1248,136351656714294),(1249,2941271),(1250,11474154063415671570446),(1251,1035945575462789254),(1252,8929260079443331440723),(1253,132502896615590),(1254,13208413754460270542886),(1255,783706608773414958),(1256,927821796849270862),(1257,1053905541636317280),(1258,136354877939814),(1259,1035923583082487942),(1260,132502963691687),(1261,100617059377294),(1262,102816619602090),(1263,132505715417264),(1264,9150548926544216793134),(1265,138553095618653),(1266,8892371093802672767112),(1267,138553297887436),(1268,113643749973274493660627000),(1269,3383659),(1270,66526896660567),(1271,579412462235449547763995107415),(1272,127007485706375),(1273,16174678121),(1274,113647919167122581708537912),(1275,7895990152560785154087),(1276,102816753795226),(1277,1860085060180271202),(1278,136351858475181),(1279,16175136953),(1280,2765623197962623055126446640206229502073102358),(1281,6936669389285767962675),(1282,75264266221037204328407126),(1283,4746596413070557184484947577168015),(1284,120406858686539),(1285,1015177026584755381853013950506),(1286,3449203),(1287,3039547),(1288,13651153631026661179442),(1289,11745386638),(1290,14631419999),(1291,1062977067220336736),(1292,284744949599716521441556217878),(1293,16174678125),(1294,96764540330080),(1295,132506721845357),(1296,132503567728809),(1297,118211392684167),(1298,133054732320863),(1299,70730056455638709672075322),(1300,8053997654),(1301,133056343859394),(1302,1941115218789417010),(1303,118761685803158),(1304,13651108582383788974135),(1305,1695939),(1306,7637825833913705160842),(1307,8486484158686758821927),(1308,3399991),(1309,139102985822269),(1310,71335183610380406330408977),(1311,1058466323385409690),(1312,8053850166),(1313,968387732895285383),(1314,16710811702),(1315,16913227971),(1316,113261912252470),(1317,124524082331787358871683128),(1318,111834973357709642949214290),(1319,1080981564823355409),(1320,102816753819802),(1321,13909124287743207555114),(1322,968380583385424010),(1323,113808983547975),(1324,558098641722982353425460157753607275724814),(1325,3121529),(1326,1135037413930401964),(1327,16175136943),(1328,7651115024),(1329,7651246166),(1330,623996742093032377854448730280),(1331,623996742093032377855052742828),(1332,11179006162634902224934),(1333,153521491862228812826698629134),(1334,129207784136843),(1335,2332742052302514354012721793777678),(1336,14351864145614343323654),(1337,3501628092827567667193663437462765372545572878),(1338,70729060331475776149078159),(1339,70729060331475776149078154),(1340,16175136877),(1341,114852675792889122835365948),(1342,963836847221055574),(1343,3186947),(1344,2028404384168011861222355525255174),(1345,17780452848007417922643620327522975750),(1346,15347970318344586051598),(1347,113643749955256794804297784),(1348,8633913992245169733770),(1349,91277847263391892178780174),(1350,1139540462728216764),(1351,287236849347511855016967454742),(1352,3039591),(1353,34760417784597621097512998),(1354,136345884762167),(1355,136351656443961),(1356,930993173945227602329380438071),(1357,14020376746725965987948),(1358,118211393175753),(1359,8053899350),(1360,120410415939723),(1361,136905372336297),(1362,873798943896690826),(1363,113810661818503),(1364,102816686645419),(1365,8633904984496494887050),(1366,1135039609732268201),(1368,767548818549719492721832566806),(1369,9150422825756194070571),(1370,136353267253343),(1371,129207314800775),(1372,1860046026913366058),(1373,120960977617083),(1374,119853143506998),(1375,68725919686715),(1376,963839045505884219),(1377,963836846482595895),(1378,76473708765682323615490219),(1379,113257751429198),(1380,542276376086686582216397013020),(1381,8053841974),(1382,14430101639),(1383,968387732895555719),(1384,10335928343),(1385,13023977843318680387640),(1386,1080977166776778769),(1387,13893189807),(1388,13893189767),(1389,119854418616410),(1390,13208332681418425950255),(1391,1058466322848465038),(1392,129207314800782),(1393,9150688575524852932788),(1394,118205889552480),(1395,9334746118868009672755),(1396,1139543212648317098),(1397,131955757424726),(1398,2332742054721694172326636405776398),(1399,1121521666776121506),(1400,1026945522630844578),(1401,1139531664621740211),(1402,3039535),(1403,42041866003513379682089702459127906442),(1404,626470806864200637224127316114),(1405,344405969217409110571819079415277787693199),(1406,139102986403957),(1407,139100838338653),(1408,990912328639144083),(1409,23112760262131735914642129113551291024525279576202),(1410,626466576730762746629197480078),(1411,3481963),(1412,1418692713071067178),(1413,40212919665628774997893699807868215322),(1414,139104060407989),(1415,130303873360014),(1416,103915594293390),(1417,1139531663749259406),(1418,788223404620963982),(1419,69519950030907411973464206),(1420,8633913992245169840270),(1422,579412159155300279537753317415),(1423,64987363777182073862479950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a42af82c30ba5 0x2c4c37c813f0b56 0x10043e9860b1632 0x2a541ff8b0b1312) (w 0x20344a58a5508fa 0x1fc44488889111e 0x5742ed87ad1116 0x164c2cb858d0b36)) (q (w 0x37c07280d10622 0xa3a4b3c02712e2 0xe0458f498983fe 0x10ec21e896708d6) (w 0xcdc18880530f42 0x259e2338abc8f43 0x1e5c52487f111ae 0xe0450a4aaf8b36))) (q (q (w 0x6c5414abd8622 0x129c115809f02b6 0x33408985ad09d2 0x1be436686bd0196) (w 0x182c30086050c26 0x94432286470c96 0x11f420d8273026a 0x213c42987550f9a)) (q (w 0x289442a879f103e 0x2af446b8ac9156a 0x5742ef85db08d6 0xcdc2c9858d07ba) (w 0x15458b8aaf0152 0x40406080bd002e 0x6e2cd85970f42 0x17444068af90549)))) (q (q (q (w 0x138c27484fb02f6 0x191c2af86010d9a 0x1f4c23e824f0cea 0x2224447831b152a) (w 0x15458b801b1116 0x57401385df002e 0x164c2cb858d0b36 0x30405e80a9066e)) (q (w 0x6e3d08aaf0202 0x191c0adc70d0d99 0x5ec55884e90637 0x11f44e7879b026a) (w 0x1ef45098749054a 0x43408787b50f62 0x304557801b001e 0x1e8408080a9017a))) (q (q (w 0xf740ae85df066e 0x111a00dc5930b2e 0x274233ac10107f6 0x45235ec94b08d6) (w 0x187c2b284bf02ee 0x17c408985ad0f86 0x180433886f90caa 0x191432383070c16)) (q (w 0xd4095824d0cba 0x1d5418f833304e6 0xf4c230840105fe 0x177c2ed843f07fe) (w 0x207c3cf801907ba 0x214c23e8851109e 0x7fc1c1859708d6 0x174c2af8a988be3))))) (q (q (q (q (w 0x1be432b828f054e 0x1ba4376860b0c06 0x17c41cd894f0a96 0x214c403847d03fe) (w 0x177c2ed846b10aa 0x29242cb815d004e 0x28942c68ab50b36 0x30407280d10b26)) (q (w 0x19d407180df0d7a 0xc4400d8383142a 0x1ba62af85d08be3 0x138c2a382a709f6) (w 0x195436686eb051e 0x197432383750c02 0x11f40ff8b1d049a 0x222454a884d101a))) (q (q (w 0x34407285f11116 0x28545248a250cea 0x9c2ef801b0706 0x165c2c6859b02ba) (w 0x256a00dc3110b26 0xc4400d82e50706 0x6c1bf802c8037 0x22344ff82668623)) (q (w 0xa4c25b88d303ea 0x181435c86590942 0x1b34368859f0c02 0x2c2c2748acb0fe2) (w 0xcdc2ef853d08fa 0x5ec06888890622 0x5744458b190fa6 0x247c08080e5133e)))) (q (q (q (w 0x8c410943758036 0x16542bb85d30aba 0x39421e8375111e 0xc3c080848305fe) (w 0xc044bf8033062e 0x221c1a6815d004e 0xd543d68627002e 0xb9400d891f005a)) (q (w 0xf441de43758622 0x17c613e82d88aef 0xe0232ec1ff07bd 0x11a400d802d06ea) (w 0x19d654487d286eb 0x10444b68a010256 0x176c2ce85510eb6 0x10dc1aa815d0bbe))) (q (q (w 0x2a54448855f0152 0x1eb408086fd0fe2 0xdd421d802d05ca 0x11a400d891f0622) (w 0x164432e888e8f43 0x1fc44488a950f42 0xdd421d81010dfa 0x247c18882e50f5a)) (q (w 0x6c4cf8469005a 0x4d433a465d8abe 0x11f454786758256 0x1624444888f03fe) (w 0xd542af865d0b16 0x1fc4054815d1116 0xdd421d81010dfa 0x247c18882e50f5a)))))) (q (q (q (q (q (w 0x6c4cf8469005a 0x11f433a83ec8cbb 0x1624444888f03fe 0x222c1aa85df0b16) (w 0x1bf43f880a902ba 0x1eb41ba843b0202 0xb448f831105ca 0xfb600d899f08d2)) (q (w 0x24c33ac97f0701 0x10ec08083550f43 0xb448f831106ea 0x120c2ae484f8036) (w 0xc341c048d78b22 0x213c46b859d129f 0x10dc0ae865d07da 0x1bf4013888711c2))) (q (q (w 0x1eb41ba843b0202 0xb448f831105ca 0xa821f6c4690036 0xd542e6865d8f42) (w 0x10ec0808027005a 0x6c48f831106ea 0xaf42e847a187da 0x1e841f68027109f)) (q (w 0x24c11982168f43 0x1e842e582a10aa2 0x10ec08086fd07da 0x9c23487ad06ea) (w 0xb9400d802d123e 0xd5432e43758622 0x247c18880e50202 0x9c15e801b005a)))) (q (q (q (w 0x7fc54489f687db 0x1976558824f0256 0x19d23d0c47d09d1 0xc4448f802d06aa) (w 0x11f451446758036 0x157c089895b953e 0x139c27484fb0ba2 0x191430586f90bb6)) (q (w 0x25b632386010d9a 0x5ec3e7894f162d 0x189c470896d02e2 0x218419b80270cea) (w 0x267c432815d10d2 0x1d5c37e87ed07da 0xb9448f802d0f4a 0x19d600d83750622))) (q (q (w 0x106c0df80770199 0x7fc5318a29026a 0x1f3c0bd8a73051a 0xb54162819903aa) (w 0x19543198675054e 0x182c30086030c26 0x197432286470c92 0x21a443080270bbe)) (q (w 0x2a41f6899f02ba 0x1e943ab86fd0fda 0xb9448f802d06aa 0x6c398877b0622) (w 0x5ec476407786ea 0xb1432a828d0332 0x19d430082a705aa 0x21a401385df0c8e))))) (q (q (q (q (w 0x9cc51481ff02ba 0x1fb41aa875700ee 0xc4417287a50dfa 0x267c1ba802d123e) (w 0x1f3a309c01b07da 0x2ac409581351512 0x1dc1398a9f0c26 0xfb44cf815d0bbe)) (q (w 0x1d5c37e87ed0152 0x247c01683550f4a 0x6c1ba831105ca 0xa9c27d85d480ef) (w 0x19542ef829109ce 0x2a9c58c46138d9a 0x1976434817b0f9e 0x2c64589813f131d))) (q (q (w 0x7dc050822c8ceb 0x50c03a87ed04d6 0x1e8c41188630256 0x182c321861b0032) (w 0x1d62ef82910ca6 0x17e43f6853d11d5 0x1cc43ab80750226 0x1e942ed898f05a6)) (q (w 0x4043bd80df01a2 0x1f3c4ad82c5054e 0x173c2af823d0cea 0x1b4427484e709f6) (w 0xa9c14886590c0a 0x1bec31888610bbe 0x5c32e86130c02 0xb941aa87a501be)))) (q (q (q (w 0x34448f843b005a 0xfb44cf80770202 0x57400d837510d2 0x1d60138311066e) (w 0x1fb41348aa704cd 0x8b620d81130b56 0x8b456587c31451 0x196414981f50eae)) (q (w 0x157c27386d10c0a 0x1d42ea85d309f6 0x197430986010df6 0x34406f843b002e) (w 0xfb44cf80770202 0xdd443088690f4a 0xc44172833706aa 0x176c00d891f005a))) (q (q (w 0x6e0ae80270bbe 0x1d637686ff0d9d 0x13ec03bc54509c6 0x11042ea83370736) (w 0x28b431c422d8886 0x76c4cf81c503fe 0x177c55582d90546 0x25840dc805d02ba)) (q (w 0x6c016806712ba 0x16dc199816e8623 0xb14161898f09aa 0x219447085cb05aa) (w 0x18c44874333904a 0x289c375817b0c02 0x11041cd809b0a8a 0x28140a883110666))))))) (q (q (q (q (q (q (w 0x256c1208499026a 0x2b2c54f8a2910de 0x21a4430805d004e 0x25744b081b902ba) (w 0x1e94036801701be 0x209400d802d00ce 0x1d42744311923e 0x182414643338a8a)) (q (w 0x44c0ff8a5286eb 0x11f443385990fda 0x21b4513817b0666 0xcdc1cd83b90136) (w 0x177c2ed84430882 0x21a4430895d12c2 0x1b400b80df02ba 0x6c01680670f4a))) (q (q (w 0xcce188891f104a 0x293a1f6c4cb0a65 0xb0c4c78a3d09a6 0x218401382d5058a) (w 0xccc47085cd0e62 0x20944328027054e 0x121c25a4333923e 0x219c2c8830d0996)) (q (w 0x21ac52c812b026a 0x9cc37c83990c16 0x258402e85db0226 0x37c0ae886912ba) (w 0x19c3d2806d002e 0x6c016873110c2 0x209443288e10622 0xcd2309c027123e)))) (q (q (q (w 0x7c40a6803d06f2 0x12dc43582d90a66 0x16ac2d388e704d2 0x5ec505860b0df2) (w 0x281c433899f08fa 0x184c2fc87ed0b32 0x176c22f88e1084a 0x21940ae8869004e)) (q (w 0x37c4ae89610372 0x19c3d2806d002e 0x6c016891f104a 0x2184188841b0b3e) (w 0x2794433414d8666 0x8b401e852108fa 0xbfc212811f0246 0xee41d8858310da))) (q (q (w 0x11042ea85d306f2 0x167c199814d0886 0x21940ae88690622 0x1b400b80df12a2) (w 0x209400d80670f4a 0x536016891f004e 0x132c116c12b0969 0x289c17f852114de)) (q (w 0x173c04d83b1036a 0x1740ae84410ba6 0x25444ae801b12c2 0xb448f802701be) (w 0xf40b184b48623 0x109452789e50996 0x9c188845f11c2 0x19c036801710d2))))) (q (q (q (q (w 0x6c0168731123e 0x534531858b0abe 0x21942c8848710c2 0x9cc3d2882502ba) (w 0x2a7c43385990fda 0xc34470844282c7 0x9c433816306f2 0x1b400b80df10ca)) (q (w 0x6c01680670f4a 0x4a20b1c91f104a 0x146c16b81f1047e 0x21ac29985390b9a) (w 0x157c398832d0732 0x2194470808f029a 0x111c04d80270886 0x1b400b891f01be))) (q (q (w 0x209401680670f4a 0xb41bd801b10c2 0x97612e86cc8623 0xcce2ef84e90386) (w 0x202419ac2bd0545 0x2584013817102f6 0x37c0ae886912ba 0x19c3d2806d002e)) (q (w 0x247c412801b005a 0x180c324824c8c27 0x243c35b88d68c37 0x17e41dc8273026a) (w 0x177c4ad847d10da 0x25744b0891f00ba 0x5c432815d10d2 0xb403387a500da)))) (q (q (q (w 0x5342af88250036 0x29ca0a6c61302c6 0x9a416c877b054e 0x106c50385ad133e) (w 0x19644878acb0fda 0x181425b86f90c62 0x1b4429c860b0c02 0x13a40ed86cb0d9a)) (q (w 0xe64435814d0666 0x58c18883370c26 0x21a4430805d0bb6 0x25744b081b902ba) (w 0x1e9403680170e62 0x209400d802d00ce 0x268c19a414d8eae 0x9c444881308ce))) (q (q (w 0x9a0b1c0070b2e 0x277c1ff4311866a 0x78c1bc88e1102e 0x1ca41da84470882) (w 0xc4440588071022 0x2f400a801b004e 0x11ac23381db029a 0x37c4d1880a8c0b)) (q (w 0x181600384670c0a 0x2034309c9ab0669 0x177c09a81c50c0a 0x1c00d805d004e) (w 0x5340b180150026 0x181430987e48c0b 0x9c0038013002a 0x28d2302c14d0b36)))))) (q (q (q (q (q (w 0x1fa43cb8a4900ce 0x164c2cd8afa8c27 0x201c235880c8c73 0x5c02580670c72) (w 0x190e00d815d004e 0x1e6c329c0e50549 0x255232ec10f0f52 0xdc4036895908ce)) (q (w 0x1b44034675942a 0x2014406864308d6 0x18e2321c65d0036 0x9c33a864301ca) (w 0x18e632e801b02ba 0xcdc29984fb09c5 0x12e41da8447102e 0x11f4251880b096e))) (q (q (w 0x206440d813508ce 0x166c18887e5101a 0x1b340b185930b1a 0x180c35d86310c02) (w 0x6e431c86050c66 0x119c4064163829a 0x181606f80dd1016 0x5340bd863902c6)) (q (w 0x22d2321c1710372 0x7141cc81db0a72 0xcc432486030c66 0x9cc0ff83ff049a) (w 0x1d8440a837911c2 0xed418884470882 0x295400b873b01be 0x21ec42a806700da)))) (q (q (q (w 0x22dc233846b026a 0x22643fc88b91156 0x190c44588370f6a 0x57401385df02e2) (w 0x16342cd801b00ba 0x190e0a685930b2e 0x1d8431982730c35 0x22dc487813503fe)) (q (w 0x177c3fc88b91156 0x16342cd801b00ba 0x186e0ae85930b2e 0x298429983991179) (w 0x13a4273847d09f6 0x10a430083310d9a 0x163402e890f0c62 0x117c19b86430b26))) (q (q (w 0xd741bc83ff004e 0x57400a844106d6 0x2f4223801b001a 0x23ca32ec14d076a) (w 0x180436684e714f2 0x14e445646b78c62 0x1adc0e181db03c6 0x225439c88e10662)) (q (w 0x6c02e80270bbe 0x1bf60ed85388d6f 0xe6419883330ff6 0x17e4393842908fa) (w 0x166c02e86b70cba 0xcdc32185970b1a 0xde41ff802708be 0x54220836b06ba))))) (q (q (q (q (w 0x111c00d800d02ba 0x19760a683b5017a 0x1ade4478a9515d9 0x186c32e87f11112) (w 0x16342cd801b00ba 0x190c0a685930b2e 0x2b6c1ac8aec8c37 0x6c02e86b708ce)) (q (w 0x21e21acc5930b1a 0x1fc232ec88908ce 0x119c43d46b792ce 0x197435b83591116) (w 0x165c2cd815d0c36 0x119c56d4359829a 0x180432a87c3111e 0x197435b890f0c62))) (q (q (w 0x1741ac80d101be 0x164c2cb859b0036 0x20521acc643029a 0x18140ae81630622) (w 0xf5c2ea416386b2 0x24bc0d78ac50623 0x58c0cb81250356 0x574013800d0026)) (q (w 0x6e40a685930b1a 0x29d4091821682c7 0x1340cd819701ca 0x66e2c9859b021a) (w 0x11ac00b806d10a9 0x111a1acc88b106e 0x214a302c2e505ce 0x1af230dc88908d6)))) (q (q (q (w 0x1d5232ec0171466 0x2ad454a827308d6 0x1adc576861a8d6f 0xd6432e806d144a) (w 0x164c2cb858d00ba 0x66c31c859b0c26 0x6e40ae801b0cea 0x243c09a8a6886b3)) (q (w 0x28940ff86b70c36 0x6c02e85df00ce 0x186e2c985970b1a 0x1ef457682730e91) (w 0xd643e087b50f62 0x19d40cd86390c36 0x6e432181630c26 0x166c00d805d02ba))) (q (q (w 0x5342c985970b1a 0x199c382868482c7 0xe3c17683a70337 0x1be43768a870a96) (w 0x1b2c367860b0c06 0x1f1c0ff84670bb6 0xb5427d82a309c6 0xe643ee89df0a66)) (q (w 0xffc57b831f0662 0x117c47082730836 0x11043a5833706f2 0x37c1da847d088e) (w 0x1f543928a5500fe 0x273c3ed87d70f92 0x1f2c3ef87e10fb2 0x24e403680710f26)))))))) (q (q (q (q (q (q (q (w 0x11ac1e389531342 0x164c0b1833f08ce 0x5342cd858d0b2e 0x53600d815d004e) (w 0xf8c46b855f0b55 0x1924126825103ea 0x18cc30586030df2 0x267c0bd890f0c5e)) (q (w 0x224454a85670772 0x1742ef85db0b3a 0x6e40ae888b110e 0x20b403687ad002e) (w 0x247c016806708d2 0x258409a82410932 0x534238801b07ba 0x223c23e83e882c7))) (q (q (w 0x4d40b1858908e6 0x6c1ee89610bbe 0x534234888b08e2 0x12dc250416382ba) (w 0x223430085390d72 0x13a40ed81e30d9a 0xf9c22383370666 0x37c39a805d0736)) (q (w 0x1654447847d123e 0x1fc4503899f02f6 0x1b400b81b902c6 0x20b43d6802d00ce) (w 0x25840ae84691116 0x534238801b07ba 0x76c0f18a1c8667 0x18c436781c309ca)))) (q (q (q (w 0x1bac37686010c06 0x1cd402e85df0a96 0x5ec2ca888f08fa 0x58c3f88a07133e) (w 0x19c03680170372 0x222c41687ad005a 0xf744b0815d08d2 0xccc0a684710036)) (q (w 0x14dc28d8128867f 0x99c446827d04f6 0x70c09581db03c6 0x17401385df038e) (w 0x5ec5528735110e 0x58c3f88a07133e 0x19c03680170372 0x222c41687ad005a))) (q (q (w 0xf744b0815d08d2 0x7d40a684710036 0x1c1433c433f867e 0xbb41a4866706b3) (w 0x1dfc18f829101aa 0x110c2e888e1054e 0x13ec1b2855f0ac6 0x13a42728545066e)) (q (w 0x180432a86cd0dd6 0x5ec199833f0c62 0x281c447899f08fa 0x58c56587f10b2a) (w 0x20ac23680270bbe 0x5744458887110a 0x37c23889610372 0x20b403687ad002e))))) (q (q (q (q (w 0x6c016806708d2 0x58e0a683dd123e 0x152c4f781ff133d 0xcdc223839b0136) (w 0x6e40ae888b09d2 0x5c06f847112c2 0x19c416806d0f5a 0xf7448f801b005a)) (q (w 0x164444785990fe2 0x53423481631112 0x2c0a199c6eb0d9a 0x9c4f7809b057a) (w 0x25840dc888702ba 0x37c2c5859108e2 0x20b403687ad002e 0x247c00d802d00ce))) (q (q (w 0x11a40b1888907ba 0xc3425a433f829a 0x174c2d688e1096e 0x4ac2af82a707c6) (w 0x29bc1ef828d049e 0x192419f899f03fe 0x18cc30586030df2 0x9c2ef85db0c5e)) (q (w 0x222c238896100ba 0x5742c88487111e 0x162c54a8891110e 0x6c016882d0f5a) (w 0x16643f883dd123e 0x53423481631112 0xfcc19184c487c7 0x1b1437c86930b5a)))) (q (q (q (w 0x19342fa860b0c0e 0x45412786210c8a 0x159429f84110166 0x78c57383df0eb6) (w 0x71c0e1812d03ba 0x177c2ed833307c6 0x11c44b0805d004e 0x223c39a88850f56)) (q (w 0x162c54a88910b22 0x1b43d6801701be 0x6c0168067105a 0x16643f883dd123e) (w 0x53423481631112 0xcfc4cf40278caa 0x25840ae888b02f6 0x11a41ee801b08e2))) (q (q (w 0x2cc3ad401b829a 0x267c0ff824f005b 0x9c3008647067e 0x1fc44478a950036) (w 0x22242cc85910b16 0x5341ee846902c6 0x158442e401b8bbe 0x220442189b2804f)) (q (w 0x1b403889ce829b 0x58e1a9844682bb 0xcce152810d14ed 0x5ba19fc2bd0ba5) (w 0x942197c32f065a 0x13f42e243df8256 0xece1d9844687c7 0xbfa1f3c6ff0d75)))))) (q (q (q (q (q (w 0x37c08043e987a6 0x14dc0b584d887e7 0x23340df446b8a66 0x131619582fe88e7) (w 0x16aa2b3ca390d35 0x138a2edc5610822 0x2c1c27345f5949a 0x180e03883828c03)) (q (w 0x181e3a98749002d 0xbb40018a7f0ccd 0x27c01d80370c17 0x184e06580cd0146) (w 0x186e0fb81fd1501 0x18be2e5823d0b0d 0xa8a08bc117002d 0xf542e746398576))) (q (q (w 0x19161e6843e8c87 0xc72239c47304a5 0x1244241432f865e 0x19261a9837a8907) (w 0x1956223836b0881 0x19762f087110b55 0x23bc23c46678ac2 0x19e64da87148ceb)) (q (w 0x113c342c5e1085e 0x121234dc4670bce 0x182a242c5930b2e 0x173a19cc3390686) (w 0x14c1ae4343836a 0x160a35bc441087e 0x148a35dc2330aaa 0x394150452386de)))) (q (q (q (w 0x1b2e16587e50d7b 0x1b3625b855f0b4d 0x138a375c1f10a69 0x132429c46ed89fa) (w 0x1b44373869e8e23 0xa7a368c4e9085e 0x10ca373c233047a 0x2c540ec4749889e)) (q (w 0x1e5e02989088ea7 0x1e6e218894108f1 0x1a842a286af0de1 0x17f4331867a8f4b) (w 0x13ca33dc0030696 0xe6439247a98a2a 0x93c4b786928f5b 0x235e1c487248f87))) (q (q (w 0x1a3e34788e308f1 0x19d2471c41b08f1 0x57c4eb48eb8892 0x178438d869291db) (w 0x1c5638a85e08e37 0x1dba477c4590ce9 0x1c3438a490988a2 0x247e2df890f8e16)) (q (w 0xbb24a9c44f0ce9 0x1a9c23c466f8cde 0x402385c70b0e1a 0x1abc349495580ce) (w 0x2576304871c8d27 0x193a4b0c5e10526 0x93c38e864f8cca 0x2cc13989678bc2))))) (q (q (q (q (w 0x1f2c3c9896292db 0x258e158828e8f27 0x7c44b7ca2105b1 0x1eb63d687dc92ff) (w 0x1f824cfc1f105b1 0x2b6418e49a18b12 0x3943e3431d86f6 0x26ce25c84a09357)) (q (w 0x27be354897307e1 0xc724fbc7ad0fa5 0xb244d549ff866e 0x28061a7831c9357) (w 0x1782336c66d05d9 0x55426347198e32 0xbb20aac4a1094e 0x12dc299419b8336))) (q (q (w 0x1a8635786a0940b 0x1782505c0e9088d 0xb243e3495d92ba 0xa3e4ae828e9427) (w 0x10c24aec2a705b1 0xb6233cc5e10cf2 0x12dc29a4a1582da 0xa540d58192943b)) (q (w 0x289e2648532944b 0x28aa516c71b07dd 0x4442414a2b85d2 0x86608782188907) (w 0x5420a5c10b0295 0xb9c1dd41518216 0x160e24b85828777 0x121a2c2c4970b09)))) (q (q (q (w 0xb8c18c44878222 0x85e08782168633 0x64a1dfc2e7077d 0x4340ca4193821a) (w 0x6660868198832b 0xd6a0cbc10d032d 0xb9c1de435b85ca 0x53e085814e877b)) (q (w 0x249a10dc10f0435 0x125c2c049278926 0x85608782148b03 0x161a109c10f0425) (w 0xb941af4587892e 0x148624a852086bf 0xd821aec2e506b9 0x124c26b436185ca))) (q (q (w 0x149624a852489af 0x136228fc4950a3d 0x19c0ae44d98926 0x15de173857682bb) (w 0x2bba51ac49715c5 0x43407b4a398222 0x28f60888af081ef 0x18ba35dc4970d75)) (q (w 0x444242462f87ae 0x26ae16689aa890b 0x239a512c10f1449 0x123c2b748e78bd2) (w 0xd2e16e834a8adf 0x131a1a4c2dd0691 0x123c2b844c78916 0x15b6247856c8ae3))))))) (q (q (q (q (q (q (w 0x4ea101c1070405 0x1234286413b8206 0x142624685088a1b 0xe9a1d5c2df0755) (w 0xb7c1d443a785be 0x60608281808753 0xc1a184c2db0611 0x42423f430785b6)) (q (w 0x1206084848088ff 0x44a4f2c30d13c9 0x119c3a441138bd6 0x2926561886e8e93) (w 0x532526c10d1555 0x19c550414d8f82 0xcbe171832e949f 0x26c233dc2dd0cf5))) (q (q (w 0x41454149b18592 0xce616e833894a7 0x1e6a4a9c46712a5 0x43457b479b88ce) (w 0x281e0098a0694ab 0xa2fdc5fb0005 0x17dc00145fd8bfa 0x17de30f81148007)) (q (w 0x45230fc6210229 0x189408a46218c46 0xb3e33082ce822b 0xbb2311c66905d9) (w 0x1c742f042ed8cd6 0x1876386861c8bc3 0x185a30ac6ff0c29 0x199430c46178d5e)))) (q (q (q (w 0x189638286708c33 0xb3a316c7050c59 0x1c1c30f42cf8e0a 0x188e38386228c3f) (w 0x1882001c6dd0005 0x1b7417646218dba 0x1846351861085db 0x17ea330c6a30d11)) (q (w 0x1a8c33645fb8d46 0x190633186408ccb 0x17f232fc6630cbd 0x42c00b45fd8cc6) (w 0x46e08d80168217 0x5a088c111002d 0x43c00b410d821a 0x46608c8016821f))) (q (q (w 0x5a331c7b1002d 0x1ee400b46698f7a 0x19b63b680168cd7 0x5a338c7c1002d) (w 0x1c8c00b46898f6a 0x260048128802f 0x4a2007c00f0251 0x1e7409440138026)) (q (w 0x11fe170847e8253 0x11fa240c2e10901 0x1224240447f8912 0x1a8e41787ae8903) (w 0x121a357c2e90905 0x59449344878922 0x1bfe1748a388dbb 0x1aea382c2e91479))))) (q (q (q (q (w 0x125c31746bb87a2 0x121617484848c5f 0x4a2088c2e90221 0x20cc3314129905e) (w 0x19a641f86688cc7 0x19b2335c83b0cd5 0x210c338466d8eee 0x1a2641b86888ce3)) (q (w 0x1b2a00bc72d002d 0x179c4a946cb859a 0x1c360388a068e0f 0x199238ec9c30941) (w 0x19f2391c40d080a 0x136429c472d936a 0x1db652e81b3023a 0x43a3bbc0d912c5))) (q (q (w 0x1c523cec00f0012 0xd0434247af936a 0x12f425f88f48d0b 0x1ec60288196897b) (w 0x1ed600680990665 0x18fa3dcc15d0701 0x25d41f8463f8bf6 0xd3418e47bd8b56)) (q (w 0x20be28c846a8f83 0xe041bd804f06bd 0x14e40d98a5c9067 0x6d4290483f8a66) (w 0xcdc1bf49278ba6 0x258e2fe86b492a7 0x273a4bac04d032d 0x270e00780130012)))) (q (q (q (w 0x3aa503c2730cb9 0x1b3429940eb800e 0x28e63d784328d9b 0x257251ec2bd0ba9) (w 0xe6c220495d84d2 0x1cb42174a5981a2 0x29a64c286b88e5b 0x1afa3dec0b30f79)) (q (w 0xc0c250842f0d42 0xa0c4e14a6f8682 0x16fa539c7d70502 0x2614217854509ba) (w 0x144e3838089bb 0x14da53ac35f009e 0x2ec4e74a778a26 0xf442e94a7f817e))) (q (q (w 0x2a1e0d785249507 0xb62547c4f309f2 0x2a860ed8a9984d2 0x42a552c0b307e1) (w 0x9cc3de4aab8056 0x1b1e33286c68f7b 0x1b62557c17d0a89 0x11fa558c5090cca)) (q (w 0x2c1c348496392c6 0x11f41f784e3156b 0x2af61d083410606 0x10f43cb8ad9139d) (w 0x2b162b087e2887b 0x23d6283850511e9 0x2a3a493c9270b9d 0x144c29a4a8f86a6)))))) (q (q (q (q (q (w 0x2b2e11e85d49593 0x10ba56dc23d0b05 0x186430947a58f4a 0x173c56d85d48c27) (w 0x2b8e1b584f295b7 0xea24e1c7d71385 0x28142d3419b8336 0x1b6e2ff86da8753)) (q (w 0x2b6c321c3d30c85 0x2b9e4c285be940b 0x1422576c4fd0b7d 0x69e2df85c3034e) (w 0x14263f0841b0e95 0x16fc53cc4b714f1 0x142433a4aef8b4e 0x2bc62c987de8a13))) (q (q (w 0x15ba57bc32d0a65 0x2be62d385ad044e 0x2bee3f184590edd 0xd72581c5910fb1) (w 0xf4456d4b0b86da 0x91c1014b138b9e 0x151404483a6962b 0xd442794b178a8e)) (q (w 0x17fc3644b1b8a22 0x2bc62b08af08d93 0x69a385c70b0b85 0x2bb20d3c6650db2) (w 0x8cc2c146d98ac2 0x174c2aa82a095db 0x27be4f784788aab 0xa8c58ec231042d)))) (q (q (q (w 0x24c2590c2a5163f 0x2641de4b238662 0xc0c1f74b258886 0x1ed604d87b4964f) (w 0x2ca615081a90f61 0x13e427981890a49 0xaec0c482a29657 0x2cbe25b8a1e965b)) (q (w 0xd742214b3183b6 0xef400680991667 0x235c3e94b358d6e 0x2ce6205874a966f) (w 0x19d250fc1db143d 0xdbc5434b399672 0x1712543c4f309f2 0xcdc2fa4b3b926a))) (q (q (w 0x17d622084430736 0x13ca59ec5110a65 0x107c17f4b3f8a22 0x2c9421f441f8842) (w 0x1ea61a887a8964b 0x2d0628b82c10ba9 0x2d0e2bd82bf0ba5 0xa7c1518097042d)) (q (w 0x17dc3168180968b 0x1c5c50685448303 0x161611e85848c5b 0x10ca5a3c57b1385) (w 0x2c9a5a4c4791282 0x1c6e38d8b278742 0x1b4a5a5c4fb0ba1 0xdcc2504b4d8d5a))))) (q (q (q (q (w 0x2c0e1818b0286e7 0xb625a7c51b0ba1 0xcdc4824b518576 0x1a641f7842f16a7) (w 0xbe45924b558d16 0xc72547ca8f150e 0x240a5abc37b0656 0xd345924b59879a)) (q (w 0x2d761a782fe96b7 0x19ec33b82eb0611 0x8402380810bfa 0xfc41f7842f0862) (w 0x19de0d7819285d7 0xd2a33dc4fb15cd 0x15c2573c99106b2 0x2d7e2a2854b0446))) (q (q (w 0x2a925b0c5170ba1 0x17448d4aa58816 0x2d6e17c8b5a9237 0x1f3a547c353151d) (w 0x2ce63e9858d1672 0xfc41f780210611 0xbae1d082ea8613 0x69e2df8369034d)) (q (w 0xd5c5b1c8d109f1 0x2c8c321842296cb 0xf4c5ac44238a1e 0x2cfe1a78b3e96b3) (w 0x110c21ec0990879 0x11e25b3c3531206 0xb0c4e148e591ca 0xbdc2314b69858a)))) (q (q (q (w 0x1f4c59c850896d7 0x12fc09884a28a13 0x2db615e829e9673 0x2d525b7c541049d) (w 0x2da42e94b558742 0x2dce254893096e3 0x15b633286f70ad9 0x28b21f4c36b07d1)) (q (w 0xf242b64a2d8602 0xd5c1bf43c98452 0x17141e485be86af 0xee407384468793) (w 0x2dd61b685328adb 0xbfa500c2f51401 0x190e2878b230c86 0xdfc3b6c36d0ed9))) (q (q (w 0x8c41094b2388d6 0x2dd65ba883e8427 0x1baa3b6c76d08d5 0x8441524b77899a) (w 0x2dee287853696f3 0xbaa47dc8fb0b59 0x11e4352868b0d32 0x2df633286f685d7)) (q (w 0x1f34284844916cd 0xec42204b67966e 0x2e061cc87dc96ff 0x2bee2848afb0fa5) (w 0x14243e989090fa1 0x2e0e37c85a69213 0x2b6a5c2c6930de1 0x242256dc2f90a32))))))))) (q (q (q (q (q (q (q (q (w 0x37c0ae4b8796ce 0x2e244f887929713 0x1424224839b0882 0x1e4e4848b370f9a) (w 0x14e45c5c15f0295 0xec417f84cb096a 0x2e24220815d00da 0xd341c087d70f96)) (q (w 0x1f4c2cc87ad06f6 0x1f3448485090892 0x2e1c3e58487166e 0x1e4c2cb87cf145a) (w 0x1e4c2c589e08f27 0x1f723c9c7d30b2e 0x128425b85290a66 0x138c1c084fb0602))) (q (q (w 0x1c5c0ad83e71712 0xcdc3ed847d0e2a 0x112421f84411206 0x242459b87cd0a12) (w 0x1eb63ef87930fb2 0x56c0be843d0be9 0x2e1c3ed847d0e2a 0x2bec28484490f5a)) (q (w 0x1f6459b87cd1212 0x14823c9c7df0f26 0x164c3c947ad85f2 0x254421e843e9207) (w 0x16443c94a2d869a 0x25c14b8212970f 0x1ee25c4c4410aba 0x110c1aa89cf061e)))) (q (q (q (w 0xebc1dc843d05fe 0x1f5c3e585951712 0x174c59b87cd145a 0x1f2c24185090892) (w 0x242457d879316ce 0x281c3a543af970e 0x1f842af85950f8a 0x2bec3c983af0ae6)) (q (w 0xc3e1878380875f 0x240c1d7858913c1 0xfc21d7c7d30f26 0xe841f7443d8742) (w 0x128453c84e28a13 0x15841d087bc8f27 0x240e4748a4a8f73 0x242621789b707ed))) (q (q (w 0xa424f0c58d0fc1 0x16243ef4a079286 0x190c1958832945b 0x1a642194a4b85ea) (w 0x16d45b485d094f3 0x2bee498850f09a2 0x2d9e26885b516e1 0x270c5b4857b0ba5)) (q (w 0x14cc29c851b03e2 0xdbc2e84b6796ce 0x13442da82ff16d2 0xf4c3eb87cb0662) (w 0x162c55e87d88b6b 0x13ec28c841f0f9e 0x1f6c5b385b50a66 0x1f5c3e5840115f6))))) (q (q (q (q (w 0x17b43ee85eb0fc2 0x16da20fc5e70fc6 0x7c453989c30af6 0x2af629985390a36) (w 0x14dc2e881ef168d 0x29cc16c4b4796d2 0x2da45a3851b0a62 0x28b255ecabd09a2)) (q (w 0x17ac3f08abd083e 0x179c3f185ed0fba 0xebc3e887d30f9a 0x28b62bc85d2883f) (w 0x1a325a3c5790ba1 0x18241484aaf955e 0xbfc1b7853296e3 0x1f5c3e58a4b0b6a))) (q (q (w 0x17ac3f08b6707a6 0x17b43ee85e70fc6 0x1f843ee87e3157a 0xebc2f585ed0bce) (w 0x1f3220fc7d3083e 0x1f4a46bc7d311ae 0xe3c5be4a4b8bce 0xfc42a3839d0ae2)) (q (w 0x138c3678973141a 0x1f1c23e80b303fe 0x1f7c3ec87c5043a 0x163c0cb89c30546) (w 0xcdc21d85890b16 0x13ec2e68725009e 0x1d2c3e781b303e2 0x277c299838106f6)))) (q (q (q (w 0x16d418f832b0842 0x2bec5b387db11c2 0x1f5c3e585ed0fba 0x167c20087c90faa) (w 0xebc52587d30fc6 0x1f4a20fc8d7083e 0xebc20f87e10bd6 0x1f7455e87e2883f)) (q (w 0x17ac2f685e70fc2 0xebe20f83af0fa6 0xb6220fc1b30ba1 0x2cec23c442183b6) (w 0x1c2a525c4590b6b 0x90c101470b88b2 0x11fc2a28547073e 0x17fc2fb86b50c76))) (q (q (w 0xac426184c111ea 0x169c47382b50566 0x170c36c85bf0b56 0x1a9438985dd0ac2) (w 0x1aa446e86a7130a 0x18ee06c8430873f 0x1b6601780950215 0x1fc255ec3890fd5)) (q (w 0xe643934afb8732 0x2d9e1c387ea9677 0x1fea5c3c3890fe1 0xe243934b898732) (w 0x1d3249cc939171b 0x2af25c7c7ff0836 0x6341524b9180da 0x2e561c087ea9727)))))) (q (q (q (q (q (w 0x1fea5cbc2b10b89 0xe0c55e4b6796ce 0x130426188f49733 0x23d659d87fa8983) (w 0x6441524b9b8fe2 0x2e7e0728446973b 0x2e8615182310549 0x1fd4009800f12ed)) (q (w 0xac0e68b8a9747 0x2e2e0f681d2839b 0x2e8a5d2c4510f35 0x12b40e94ba38012) (w 0x2e9e0c682a2895b 0x75a5d4c5610b4d 0x53c0ec4bab8966 0xe844dc4bad8ea6))) (q (q (w 0xcc0ec49b98a12 0x110c04c843e975f 0x2ec60cc81d2887f 0x1bec4c28a1b0b7d) (w 0xf4c1e684408df7 0x2ece0388380879b 0x1c9a5dac33706ed 0x15742ce4bb7970e)) (q (w 0x25042174bb98906 0x26dc1f7494188f2 0x82c14f4bbb886a 0x2efe0198bb2977b) (w 0x2f0607080dd12ed 0x13e427a836d06b5 0x1c449d8bac9787 0x109417b84269277)))) (q (q (q (w 0x109e5be8af8884b 0xa825bec7f51745 0xdac2624ba38422 0x1ffa262c37f0702) (w 0x2f1620d840b148a 0x3125e3c4b3029d 0x53a5e4c03107fa 0x2bec3934bcb82ca)) (q (w 0xa7c070819695f7 0x2f3e0a081d2979b 0x2f4615d82b916f9 0x2f4e1518097053d) (w 0xbfa5eac5e70ce9 0x160a5ebc951061a 0x14da5ecc54f07a2 0x4ac0ec4bdb83da))) (q (q (w 0x2f7e470844097bb 0x13925f0c31b04a1 0x2a442a24be389f6 0x2f9611982169523) (w 0x70a5f3c1e70a6d 0x1bb44494be992f6 0x1cd41c5895e97d7 0xfce05e83f297db)) (q (w 0x4025f7c093021d 0x15456b4bf18f2e 0x2fd61c5873497e7 0x2fe64468bf7909a) (w 0x2c820d0c1a11501 0x132452f4bfb8316 0x43408581d897fb 0xb8c172860297ff))))) (q (q (q (q (w 0x300e0388a229803 0xdfc18980551759 0x5ec44543138702 0x24fe071893e980b) (w 0xa32602cc051019 0x19dc27946e18dc2 0x974273467789f2 0x27164e28252980f)) (q (w 0xdf617182e506f9 0x2a02604c35309f1 0x118a097c137025e 0x4de2e985d106de) (w 0x1522605c1ff0a91 0x25ec0df4c0d82fa 0x30460ff824c981f 0x304e17084891501))) (q (q (w 0x1ae260ac1ef16a1 0x129c27486b982b6 0x30661588788982f 0x161260dca5b0b51) (w 0x28242a545858b96 0x172e0ad817d09d2 0x71a504c1b50a49 0xe6433546e18dc2)) (q (w 0xef42234c1d802e 0x37c04a8100983f 0x2fc05d89369843 0xef41e784429847) (w 0x340624a0b9416 0x308c0804c25800a 0x296e52d85c0984f 0x2222614c3cf0779)))) (q (q (q (w 0xcb41c04c2b826a 0x2a0c5ef4c2d907e 0x2a0e30282f708be 0x106c37dc6fb0b55) (w 0xaac1464c2f8ac2 0x27c2155c2c903ee 0x11f42724c3180da 0x21ec61ac17b1867)) (q (w 0x15c02c8a80986f 0x16623e854680af 0x13e2267c4cf0a65 0x1cf261cc4f506da) (w 0x30ee42b888d0712 0x71a18cc3190069 0x4d44bc46358c6a 0x30ae61587f092f3))) (q (q (w 0x11e261ecbb70fd5 0x144c27a4c3f88b2 0x13d450482a29883 0xdd42f04a099872) (w 0x3c004866886eb 0x7940044c439142 0x4340e94c4583d2 0x42c094800f0012)) (q (w 0x2532623c00f0012 0x3126408800f0012 0x284a623c129188d 0x1940ea4a13859a) (w 0x10243cd4c4b8316 0x74c0258aaa989b 0xe843cd404b83aa 0x201c1c487289557))))))) (q (q (q (q (q (q (w 0x31260098c48989f 0x112422985d51001 0x314e07082a298a3 0x311a62acbd30095) (w 0x31541514c478026 0xefa62bc18318ab 0x160a1dfc439079e 0x175462cc5d107ae)) (q (w 0x19ce33985a898b7 0x46a62ec0dd0201 0xa8262fc06500d6 0x6bc29b4c6181ba) (w 0x239647285aa98c7 0x3196015807113ad 0xa7a633c09b088d 0x1c1412c84f5036a))) (q (q (w 0x8d414f4c698312 0x59c0b081d298d7 0x145c62c8b4098db 0xe846264b418582) (w 0x85c14f4c4d8bba 0x31be1608b4498b3 0xd72638c3cf0775 0x31ce223865500e2)) (q (w 0x201a188c3110b05 0x1ca44068c758712 0x31e61c4885898ef 0x13d263dc51b17cd) (w 0x205a63ec1850a2e 0x1ac0804c7f8732 0x60c58882a29903 0x31ae1178c6a9623)))) (q (q (q (w 0x2b52188c3110b01 0xe6439045818712 0x11443c74c838f12 0xe644064c85889e) (w 0x322640b8729190f 0x313a645c0e1189d 0xe244e84c8d81ba 0x322c6468017191f)) (q (w 0x38406e894a9917 0xe643944c8d901a 0x17745d24c91902e 0x1e3420d87449927) (w 0x220420d8758992b 0x25a629c8968992f 0x1a9264cc3890f99 0xb2463b4ab99572))) (q (q (w 0x11443b94c77987a 0x1c463a4c9b901a 0x184e30986b098eb 0x1fe264ec50f0a69) (w 0x14d464e84fb1866 0x27ac46e85ad096e 0x30ce2ee86a50d52 0x75c3f586dd1765)) (q (w 0x1f1449c83890a72 0x1c9c3f883990ff6 0x166c16482cb05ae 0x5840a74c9f8b1a) (w 0x32860ea81d300d6 0x1bea63acc751425 0x1dcc40e84590ac2 0x14dc00281990a1e))))) (q (q (q (q (w 0x31d40eb8161029e 0x20641cc88171942 0x9a42ee85930b2e 0x166c3f28a1313fa) (w 0x1d3c2c6881b0836 0x7b463f46fb993e 0x166c3f28a130df6 0x1ca464f880d193e)) (q (w 0x19400b46fb993e 0xb5c0ea4a1380d6 0x1bec06080170316 0xe1c39e4c759426) (w 0x1a941a08a7898ff 0x106c5d984790e5e 0x16340eb87410066 0x177c2ee818d0e76))) (q (q (w 0x1ccc390845101a2 0x1c7c39a81d501ca 0x404070801705ae 0x29e637d8a1318ea) (w 0xd0423c8b4d09d1 0x2d362ef85dd08a2 0x31d6223865506b9 0x106c23e8b4d0e66)) (q (w 0xa843a087390136 0x1cec2c6859714c2 0x1cd41518171031a 0x1c7c39782d30e42) (w 0x37405e810100e2 0x1bec1ee8a79001a 0x29e60608c8094c3 0x4341da8c7307e5)))) (q (q (q (w 0x62c072860514f2 0x31e44474b4d831a 0x14d44f58be298e7 0x114423c88570d4a) (w 0xf1c3bc841b0732 0x17741c48ac70eaa 0x21321e3c3dd0bbe 0x31cc23e83c712d2)) (q (w 0x25a61c48888878f 0xf1e2cb83c710a6 0x2f8e42a83891115 0x1634142816d078e) (w 0x6340b88a610372 0x8340e580710df6 0x40452889f91246 0x62c53c810d017a))) (q (q (w 0xe6445a43c78df6 0x31ce1c4887293f3 0x31e641083891059 0x29841e38c819802) (w 0x245648a8872878f 0x129a56acad51099 0x11f460b4c9f8d72 0xd041c48889111e)) (q (w 0x13ec64f84e4982f 0x245443f853708fa 0x13ec55c491590f2 0x114429b847d08f2) (w 0x214c56a88590836 0x1d544268ab98ef2 0x2f8c48a8c17158e 0x212a48ac5df0bba)))))) (q (q (q (q (q (w 0x2b1c3aa884d1572 0x278a55cc5df0bba 0x10cc22485d30712 0x16b2563c5df0d42) (w 0x126c44787650836 0x25a413485dd08fa 0x1c0c36984e912b6 0x164c1ee8341158e)) (q (w 0xf7455c8c730b2e 0x24545f185970b26 0xcc1428bb30472 0x165c0eb812b02c2) (w 0xf742cd85930b1a 0x2d340c6817114c2 0x320408649158df6 0x37414c82d7122a))) (q (q (w 0x29841e380d101fa 0xa8a1e3c6fb0316 0xb5c16981d501fa 0xa8a1e3c6fb078e) (w 0xb34539491581ca 0xa0c140827f16fa 0x298610b82a092d3 0x40255ccbef0201)) (q (w 0x2b565f78ac780e6 0x278c1a0872d06ed 0x177c445884d10e6 0x2f8e1c4873a8e5b) (w 0x305e42583890e65 0x1fba530ca5114c1 0x1fea639c7d1059a 0x30bc3ef4c818a72)))) (q (q (q (w 0x1d2c3f187e113ee 0x2982617c2690bba 0xb4c64fc59b0b26 0x25da650c6fb01c2) (w 0x17e24e7c9cf059a 0x1aa446e85ab0ac2 0x32844e74ca388f2 0x1fc2650c3c70b36)) (q (w 0x23d2652c7d3059a 0x5b464e89f7059a 0x27f46528285032e 0x294415182a1041a) (w 0x106c6514ca7801a 0x1dc43ff880108b2 0x177c2ee82cd0e9a 0x11646174ca384d2))) (q (q (w 0x328c617c76f0fc6 0x329c5d1859b194a 0x1bec1ee8ca101ba 0xb4c16b858d078e) (w 0x237457885aa9943 0x116420d84790d52 0x1d2c3b787e30fc2 0xf1c13485df0bba)) (q (w 0xe243a045ab8b1a 0x220a653c85b15e3 0x3216642877d08b2 0x2162654c3891095) (w 0xe6439f4027804e 0x22fa656c8bd1957 0x158445b4caf9222 0x1d0c2b0873e9963))))) (q (q (q (q (w 0x239265ac3891967 0x328a65bc5df0bba 0x16341ee85ab0b36 0x16ac2cd8ca48b57) (w 0x290c46b45ab878e 0x1a9434c8433066e 0x1f8420d845108f2 0x177c2ee874b0ede)) (q (w 0x5c46358c5891af 0xe6423c87fb1866 0x1fdc5e285f908a2 0x1c9c3a687710ffe) (w 0x34407e88d7059a 0x165c6528c7314c2 0x177c2ee859b0b26 0x16341e383dd04d2))) (q (q (w 0x328400382d305ae 0x327a1e3c6fb0b56 0x328400383c701ca 0x1ee21e3c6fb05a6) (w 0x16ae20885df0bba 0x1bee3fd82cd0fb9 0x1ee63f682cd0f9d 0x27da46bc5730ba1)) (q (w 0x3202521c16d0a72 0x290c16687270732 0x29842c4828502da 0x329416b82a10126) (w 0x1a3c21e4a4394a2 0x1d2c3ef840b0d1f 0x290a619c5df0bba 0x27d43f04a4381f6)))) (q (q (q (w 0x316613485dd0b12 0x316461785b30a71 0x1aa446e82d713ee 0x1ee420585dd08f2) (w 0xb343a58ca5078e 0x16c44974c2f8bbe 0xd4c52a819718b3 0x2984026800715aa)) (q (w 0x111c54181010542 0x30cc63980e5122a 0x2cc3e587d71486 0x1a943458aa50736) (w 0x1ee420585dd08f2 0xb343a58ca5078e 0x32da52acc2f0bbe 0x19843f086f70ade))) (q (q (w 0x2a9421583ab0b12 0x28404f86a50d16 0x1ac430c80cb0146 0x102c2ef85dd08f2) (w 0xf1c3dc80b3194a 0xb343a5876f04d2 0x295429e8c2f0b72 0x57458187cc8143)) (q (w 0xfd452181011746 0x177423c86a50d16 0x2cc652840b0bbe 0xf1c3dc82cd0e96) (w 0xe0c3e64a5594aa 0x3f421983370672 0x1e443ea8a5501a2 0x32c051809f0d32)))))))) (q (q (q (q (q (q (q (w 0x33401b803b0ede 0x1c9413486b10c32 0x1a9434583f50602 0x102c2ef85dd08f2) (w 0xb343a580b3194a 0x28463983c70f72 0x155404d85768077 0x11042e982a1013f)) (q (w 0x116463987e301ca 0x1dbc01d844908a2 0xee1e38ca5059a 0x1b2c220809f0ba5) (w 0x1164639880101ca 0x27e3e2844908a2 0xec3938b9112ed 0x404151804d194a))) (q (q (w 0x11f43fb40a19486 0x27f4274858b0147 0xd4c19b81970ff2 0x26c56a87fd088e) (w 0x1fa405080071746 0x27c23c86a513d6 0x1d3420585dd0ee2 0xa842ef8ca50076)) (q (w 0x1ee4151804d02e2 0x2865218101078e 0x136c2c589fd032d 0x1e543f387f705d6) (w 0x1d3420585dd06e2 0x25a43ff45558bbe 0x126c3fc85ad165a 0x14242a5855508fa)))) (q (q (q (w 0x2e8c56a87fd0742 0x1a2c3f48269000e 0x1aa446e86a50e26 0x17743b8809f08f2) (w 0x329401d874d0816 0x13415081f50bbe 0x4041e387b90546 0x27e0508c731486)) (q (w 0x27c4bb806d1879 0xec08082a3009a 0x17744f7403b9486 0xb34393409f8bbe) (w 0xe6438f40a18e4a 0x15de1b785208aab 0x18662e985d1031a 0x4c15c82090539))) (q (q (w 0x290e0e581e503d2 0x13e252ac18d1785 0x1ac0ec4b03831a 0x30be2c88bb89723) (w 0x1cc25facbf51119 0x1cba619c8490712 0x2fe461ec58118fe 0x278e64289e298ff)) (q (w 0x15740c685910905 0x545d1809917a6 0x17442bb85d28907 0x10e621c8c708aef) (w 0x75a638c55d0b26 0x662640c029005e 0x47463681d7009a 0x14ba64fc16702c2))))) (q (q (q (q (w 0x20c58a4ca18972 0xaf416c4b15843e 0x143c565862a9947 0x32e626485349597) (w 0x328a65dc7b114a1 0x7ac29c4cbd8506 0x33060f88ca2997f 0x10ca661c50f0ba1)) (q (w 0x2a442504cc58682 0x331e0bd84e49523 0x231a3dec4110f79 0x26f64de88930bd6) (w 0x23e623e88f90e31 0x28e2484c3a11211 0x1f3a51cc2cb01b2 0x163c2cd87e10822))) (q (q (w 0x2242664c7c50e96 0x1d6a665c40b0822 0x332e66587670812 0x33363a6859b0ead) (w 0x166c437841b10c1 0x33465e287f0999f 0x1d32666cccd199e 0x3332667c7ff0822)) (q (w 0x1d32666c2c91996 0xb24666858f19a2 0x27b620489ec999b 0x42a53eca7d10c1) (w 0x21ba668c0df01c6 0x22ea669cccb14fa 0x102c4244cd58682 0x29a42514cd78eaa)))) (q (q (q (w 0x222c205876094d3 0x1d94205888e99b3 0x79416282d899b7 0x337e02681d299bb) (w 0x24b2189c0690625 0x337c0eb492d831e 0x10f45c2854a99bf 0x5940eb4b858742)) (q (w 0x2f45ff4ce182d6 0x30b617a8c2c99c7 0xdfa672c0bd0201 0xdea673c2f506be) (w 0x27e439d43e987d2 0x2712674c88b13f3 0x4d416680b303fe 0x22ac3fc88b7102a))) (q (q (w 0x162c2c78589066a 0x7bc0f681970fb6 0x1194674853903b6 0x1741aa83310ec2) (w 0x20cc21d83d30702 0x22641bd83e905ea 0xcc62128869106e 0x83408081cf0549)) (q (w 0x38408043e98176 0x30046458100938b 0x31744e2810b1296 0x155c38f49c5850e) (w 0x42c60089d08aaf 0xa8c0c58bee98bb 0x11044f14c8b8542 0x7bc5be4ce98892)))))) (q (q (q (q (q (w 0x15fc17f4ceb83e2 0x121e174848699db 0x1c1237fc4910dfd 0x124424247058922) (w 0x1b6617386d8890b 0xefa2c2c3d70b09 0x125429143bf8132 0x308e0618c228a47)) (q (w 0x29f25e3c033178d 0x4c3ce49ed93da 0x29ee2f18a7a8f3b 0x10f21f1c5e507c5) (w 0x11bc593443d88da 0x24964928c2694fb 0x31a2084c1091825 0x48c5a04b27824a))) (q (q (w 0x1c3600a870c9683 0x66a35bc9650d6d 0xb74573419b85be 0x1c6e237871a95cf) (w 0x1312189c0050625 0xb8c5eb44c587a6 0x2a0e17e8a8297af 0x199a47ec5e911f9)) (q (w 0xbd43e046678bc6 0x2eee2368bba8f83 0x1c2a260c48b0981 0x40c0974c138bce) (w 0x12f624584bc825f 0x29ba59ac9651669 0x119c1754a6f88e2 0x13d402a835a85d7)))) (q (q (q (w 0x4a43ce4c2789e6 0x2a962348aa48f3b 0x120a284c46d0a11 0x345fd44838422) (w 0x1a16237868497f7 0x24224dcc46d1371 0x11b45aa490988da 0x31a60d7852096ab)) (q (w 0x88c10180470c7d 0x10c421780810162 0xe8421e854b0a8a 0xb6231fc5df08fa) (w 0x15445764cef8472 0x14c21d835e95db 0x20464088c4899e3 0x2b42624c3a11925))) (q (q (w 0x11242204c9380ba 0x33d606c8aaa99e7 0x177467a4cf788a2 0x11f42514cf5999a) (w 0x3ae00280ea99f3 0x27f416c4cfb8202 0x33fe0f68b9a99fb 0xb2416587c503ae)) (q (w 0x340e1648bb69a03 0xcc257c4af1795 0x341429c8b9a9a0b 0xb2468187eb0702) (w 0xb2c3e28cff1a02 0x24e43f84cff8592 0x24e616482cb19fe 0x1c0c22c86ad08f1))))) (q (q (q (q (w 0x1f8428d85ad0fc6 0x9f413f827b1386 0xb2c2ef85dd04d2 0x292a67fc939199a) (w 0x138a525c5df0bba 0x1f444f5896513fe 0x177423c8cf50d4a 0x11f43e78ccd0bbe)) (q (w 0x4ea4ffc2cb0fb2 0xf9c25184a10046 0xc7419b84e30d9e 0x1f4431189650c52) (w 0x11f44ff845108aa 0x16542cd87d90fbe 0x16643ed815309a6 0x1f8c2e6850f16d2))) (q (q (w 0x33fc16c82a71496 0xe241c783950f9a 0x1f2439287d30ede 0x24e41648ccd0faa) (w 0x14dc27d8539096e 0x1945d840238596 0xb6209dc9db027a 0x311c314c27b0586)) (q (w 0x146c287813b13ff 0x33fe1c4874296d3 0xe243bc4d0190ba 0xac45254d038e42) (w 0x341e6668d011a06 0x154684c1af0331 0x2b5c0ea8d0b89de 0x296c2d34d0d80e2)))) (q (q (q (w 0x16544478a410ac2 0x24e41648ccd0bba 0xac444984fb096e 0x343468388930efe) (w 0x124c27d802316d2 0x24e414385390a6e 0x74c66f8d088047 0x296e13d82d88593)) (q (w 0xc0c2524b69988e 0x17409581d69a0f 0x343e35a84809a13 0x309a688c3890e71) (w 0x344e24882fb092a 0x345613e827b1385 0x345e24984950a69 0x1c2e2ef85dd0e15))) (q (q (w 0x271a68cc58f1271 0x34765d98d1b99ce 0x33d268fc05506fd 0x1f3c3e88cf588a2) (w 0xb2c3b787d30fbe 0x348e028804a9a43 0x2fb2692c0bb0219 0xe2442d4bed8596)) (q (w 0x8c61e8bec9a4f 0x75c01180711876 0x34ae1c387349a53 0x37c430850910e5) (w 0x1a4c44789870b36 0x42c35f85950176 0x7541808055094a 0x257c6008bb315ae))))))) (q (q (q (q (q (w 0x222439a838b109a 0x346466682cb11a6 0x34a40a381450256 0x11443994d2d9272) (w 0x1ab44c3847901be 0x129408586bf0176 0x2b5c0ea830100aa 0x12e40388c011766)) (q (w 0xe643a0872f0e42 0x177469688f3070e 0x34640118ccd0bbe 0x34a40a381450256) (w 0x165445e4d199272 0x37c435887d19ea 0x19ac05d89870b36 0x1c456b81d500aa))) (q (q (w 0x1e24446873d0b02 0x34a40a280231a32 0x158460945819272 0x33342ef82b11a33) (w 0x160401189f69a53 0x1540c940238596 0x17420c9c4f509e6 0x166449c42d185a2)) (q (w 0x1f7c69487e08b03 0x24e416585950b1e 0x1dbc3e98d298fc6 0x1b41874d2d8596) (w 0x81e10382669a5f 0x29fc69789d70236 0x326453fc7cb149e 0x16542cd8d2111c2)))) (q (q (q (w 0x1f2c2c087d71a5a 0x34540f889c30fa6 0x8c392893903de 0x29fc17f4c998596) (w 0x166c2bf8519166a 0x1f5c2e985d50b2a 0x270c5658d150f96 0x348253fc1ef03e2)) (q (w 0x160453f85950b36 0xb2c01182d51272 0x1dbc3e98d291932 0xb2e16589f70596) (w 0x2ffa2c0c4511691 0xd4c3138b19028a 0x2fc5ff46278876 0x265c4c34a7f8176))) (q (q (w 0x2b5c038879700aa 0x33d43138732932f 0x265c53f89870e42 0x16542cd873f0e62) (w 0x30040388939050e 0xe1c39782cb15ae 0x265c5fb46278732 0x1cbe31382cb1272)) (q (w 0x2c624cbc3a11775 0x21cc1a9893f028a 0xcdc4c380d1132e 0x2ecc56b8a7f0602) (w 0x2fb44308bf71802 0xb2c6668287111e 0x24e42cd85950c4e 0x86413346278e5e))))) (q (w 0x2d2603784aa8e5f 0x2eee27a8c390a49 0x3c5f6c01317fd 0x7940f48129188a) (w 0x188b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948624),(13,95),(17,11811676219),(19,9298248997517256466510),(22,52782397054999),(29,56826413437437136883367999),(37,7158129430352400441490),(43,16616688715103144019930474951534026758),(44,13651113095330943262770),(58,3039595),(59,35063092006408789468790858),(79,29319845722928921511976982),(80,100067235586064),(81,8486321992267675230262),(103,102814672461867),(117,119859250946183),(123,1053944579265749130),(132,29922832695026112912244742),(133,873790146729820294),(134,873792345753075846),(135,873796743799586950),(136,124804368777350),(137,13872496542762679066649),(138,14905419600110310195234),(139,873791246241448070),(140,873793445264703622),(141,873797843311214726),(148,107214464712872),(151,2089335797133173826439968242941962),(155,1139544860774793404),(157,70729023460506727251017897),(165,819750800968704134),(166,9150283194377475915866),(167,1035927981128999046),(168,1035927981531652230),(170,7302553858654636807934968194465862),(173,3416427),(174,113809252540462),(177,1058466323049865370),(190,3416435),(192,2028384577127457100133599765872650),(201,8707921672960638042284),(202,1053944579064430763),(203,1053937981860438154),(204,1053944578930204810),(205,282280555275775397087943393298),(208,16616688737389691836617105506075492358),(211,517250467903347459517702984790224400875586),(221,986406529451647123),(230,100067437764751),(257,11289668611578937106450),(259,6789226077373867409555),(265,851282596369686674),(266,1089973376620331187),(267,1089971177462849682),(268,1089973376486105234),(269,1089973376620322962),(278,1044962122311188519),(302,2973999),(327,38689094494810157191938074),(341,11585118260682304167978),(356,8744810635517526139046),(357,11677458491),(359,1751934893556154414),(360,1139544861982531761),(373,1427404240209083502869363181046295735891935266),(374,14794739153262386675778),(387,12027664488512367419398),(388,6937391252185562137352696987500616),(391,113812943519879),(392,9150688575525389566132),(393,968387731553378443),(396,4665484109443757495728421985124487),(397,2974007),(398,8486466158039662133442),(407,569517102945257209550647640198),(408,70730314885735167118852202),(409,8633918497494601515146),(410,139100771664026),(412,2028466290842674116885172300431366),(415,139104597278907),(417,1139544860908822701),(420,12175256455500821782538),(421,12175328513094859710474),(427,129206508961931),(428,3187019),(429,981897982156300426),(430,1053955576194228362),(431,1053962173263995018),(432,1053962173398212746),(441,13208337187768711635019),(442,38689094494810157191938090),(446,13893132430),(463,3936251688831021646868733900778557884997058589),(467,12470404365078758055954),(468,113647919437338559350997080),(469,12470512453668838203410),(471,95663820357678),(473,1094495120404332698),(477,981902380739747986),(478,1089988771796639890),(479,133055739748507),(483,14429921343),(484,4237315833064303522959802078134545244209348674),(486,120411087610010),(495,11437733460926311882774),(497,14020088508102268911676),(499,3449191),(500,6899906538517656977555),(502,132506990731465),(505,120410952851598),(527,1139544858761240749),(528,12617973809),(529,9335169526511544508630),(530,16644776150),(531,4192714342501109059612010883309064809450373186),(534,129207784038539),(540,995413179554291858),(542,12618090910408166268950),(543,120960977551507),(565,9150670557827942875336),(569,153521189446297461233054695446),(575,194620672491619),(576,194621209395299),(577,9003105586046356021395),(578,1859799),(579,16242262243),(597,113809588076679),(598,1049465718582927530),(599,1049448126799470726),(606,2454431560583041301546289728946210),(608,2535600816102142132265419658395682),(610,8412710712440109154446),(611,13282196226605859799080),(615,136905372827849),(619,1080992019110232232),(620,1117020816129196200),(622,4650209049288385189583074884517069763633700946),(644,12618090910408166268998),(645,13429788191944845393964),(646,13429788193594314162220),(655,1135039063399416012),(656,1080994218401956012),(657,1135037413930541228),(658,1135039063399170220),(682,7584096280),(683,16106922008),(691,2842935),(693,14020088512500382261301),(694,1094495119531794579),(695,13724936101522781667380),(696,13724936103172250435636),(699,9335151511563211866284),(704,316941969976580766938626760730),(705,1117027414004367540),(706,134706416558269),(707,1135043461982617780),(725,309521584070549423609587621913),(730,316950432973853928304224698428),(741,1032508187134746197703323435050),(749,930969599781064652067789275161),(752,237503102304318),(759,1058448728581857422),(760,103366375375017),(761,1044952773106204758),(762,7505387898412236316570225952514146),(763,14315123789751604543522),(764,7651115062),(765,14942159955973048975366),(766,15089733908562725388294),(767,15089887040847405711394),(768,1914089222441615402),(769,113813011087535),(770,14698438810),(771,80273610948632),(772,3547451),(773,2028448957264014187361744988487686),(774,3514641),(776,3318039),(777,3936217655110472940055403155513522409217073162),(778,3449113),(779,3514649),(780,626471413208682846405227020459),(781,16616688732438838669006218255830958086),(782,3416349),(783,14499591230488700059682),(784,14794739135668052885538),(785,14499591248083033849922),(786,3187015),(787,7583817787),(788,139100503318704),(789,1139544862318485724),(790,38689906390261073732845630),(791,136355885326525),(794,38689094494803009225408526),(796,102815948423322),(797,104575551798932480008347677),(799,18582342366498421890572724843370519975576434993427417890308121),(800,3350835),(801,76473450479740094625972418),(802,990912329109119178),(804,129207314800838),(807,3547447),(809,120409074057386),(810,120410617782426),(814,38690090862203211029659704),(815,3350845),(816,3318099),(817,1035908187906162790),(818,14942313105852063088706),(819,37783396492988639521259576),(820,1089951383434608754),(821,1080944184179867760),(822,80273610948636),(823,15052993570294320398402),(824,1116972981198831736),(825,316949224343263289145656016946),(826,4722803383716721393726),(827,8670987639222433071242),(828,38689094629935189986885658),(829,15385651980962586591324),(832,3481935),(833,3514703),(834,38689574245281106435366974),(836,1053922586415644778),(837,3383639),(839,2596433184796368979650289248952342),(841,3514711),(844,3383643),(845,4612122917624525439038),(848,3514715),(849,125903880405126),(854,3514721),(855,15705358563),(859,8634067138824709456076),(860,2974055),(861,136355885244595),(862,120409141239986),(865,1860050425496748082),(867,13318999627365622546498),(868,13318999609771288756258),(869,8080520681082233282607),(870,113648067033868521261965400),(872,264948790558054204299589271594),(876,116009685147786),(877,13466573562360965169186),(878,136355079839911),(880,153522700935622380045549748238),(882,3481969),(883,134702725243050),(884,139104060145781),(885,132506990739625),(886,13356005721448725102666),(893,1080963977804906559),(894,16175136817),(895,2040035),(898,1859767),(899,563003285842886718),(901,37783211944479808920453149),(902,8634008574435555172495),(904,136905372786864),(905,3383667),(906,228707009282110),(907,230906032537662),(908,233105055793214),(909,316947410474810426097557692478),(910,1544791853705740358),(913,122408203798455938494070850),(918,5111746641952664164749667373408270),(919,599219200853962210131911557266),(932,12765709902292852490266),(937,96218677321870),(950,623996742093032377857938645192),(955,94905288935628472513347613),(969,896376796195283413657660768326),(971,13892804747),(973,38689205310399632647012378),(974,1026919683100868776),(976,13355960682153647882282),(978,287236849347507371761057022026),(980,1139539913509396685),(982,1080994218402029740),(983,190773858123838),(984,1053937981860438171),(986,1053958323832209555),(988,963870387493060671),(990,316949224343168704206558650393),(992,8486488679886425268418),(993,12654745688531666354198),(1032,837768498281513018),(1044,16107814990),(1047,76473708761179824573751496),(1049,1053962173465329862),(1055,1135039612953886924),(1063,139104597409979),(1124,95665095704625),(1125,136355549659256),(1126,2548015),(1127,2941231),(1128,113813010866315),(1129,1117019159009239136),(1130,136354877718617),(1131,1139547611231781052),(1132,136355548889177),(1133,103366643826715),(1134,3449209),(1135,3088753),(1136,9335079443522806939842),(1137,106390195037559124554121241),(1138,316949224343182218854402818104),(1139,13872496542763753201752),(1140,227057741840446),(1141,8154037394664548139070),(1142,1035925232752582790),(1143,38690238350587407786033181),(1144,76472970792326687528386754),(1145,131956831207521),(1146,131953609941046),(1147,3481959),(1148,316947410622438425180156444710),(1149,38690090808160015501213752),(1150,36574286196931022201487422),(1151,15200693644017212915768),(1152,3088695),(1153,316949224232528776009641082936),(1154,13893189703),(1155,127008023109834),(1156,34760011924705551143452694),(1157,1058448728514674830),(1158,91277699689437103546294314),(1159,209465555796030),(1160,136347495833697),(1161,16644964472),(1162,120409141239978),(1163,1080983764853334109),(1164,235304079048766),(1165,113813010046991),(1166,13892698183),(1167,38690238436163497690366014),(1168,91277847263391892245962766),(1169,8965991420966902775942),(1170,824243403734728790),(1171,9335151511563212128460),(1172,316949224232551299505336025136),(1173,2596448042192239092483072089964566),(1174,1062978716488294539),(1175,139104596893867),(1176,139104396075240),(1177,1139543212648317130),(1178,3121505),(1179,963850593868234838),(1180,12214329403),(1181,1035941725963935914),(1182,3449143),(1183,120406926213216),(1184,316941969976585272188461531210),(1185,2842939),(1186,3416379),(1187,981864992377716826),(1188,1134987379708313724),(1189,80273610948704),(1190,837749804301860922),(1191,127007486189710),(1192,1139531116141191322),(1193,13892698187),(1194,113809789468811),(1195,3481903),(1196,657604169670852686),(1197,65977879126102),(1198,11811659833),(1199,78621524475950),(1200,38689094494809606832078874),(1201,262474119589653374185372729350),(1202,14765744323),(1203,38689094494807957900247062),(1204,1121498023719174207),(1205,3383607),(1206,316949223531480426020239458329),(1207,132503769055401),(1208,16980418780),(1209,3449175),(1210,1053937981860438159),(1211,819735405792378934),(1212,316943783365179566349508534286),(1213,3547439),(1214,12654745684133082873870),(1215,16174776489),(1216,1117010367546597430),(1217,2892119),(1218,3416445),(1219,113811198787734),(1220,94904919870141509616984090),(1221,1135006074023149614),(1222,113811266068650),(1223,963869287847886934),(1224,14315123807345938333762),(1225,16980418748),(1226,1135006073687965820),(1227,34759975017706604842237978),(1228,102816686686381),(1229,139100771729562),(1230,120409073827982),(1231,132503769120937),(1232,133602340700206),(1233,102814740168794),(1234,1058448728581857446),(1235,96217603424395),(1236,102816082477195),(1237,986383986308145207),(1238,132503769120943),(1239,2580791),(1240,18136064257745605194104854),(1241,13208413754460270772294),(1242,3416411),(1243,2842967),(1244,34760011924706101771681818),(1245,127008023109774),(1246,16913465473),(1247,16644964481),(1248,136351656714294),(1249,810743601982406702),(1250,6899870505321450553478),(1251,1035945575462789254),(1252,8929260079443331440723),(1253,132502896615590),(1254,13208413754460270542886),(1255,6715398549439050203199),(1256,927821796849270862),(1257,1053905541636317280),(1258,136354877939814),(1259,1035923583082487942),(1260,132502963691687),(1261,100617059377294),(1262,102816619602090),(1263,132505715417264),(1264,118209177911342),(1265,16913219677),(1266,8892371093803075444872),(1267,138553297887436),(1268,113643749973274493660627000),(1269,3383659),(1270,14362288217),(1271,316941969976585270539126980630),(1272,127007485706375),(1273,16174678121),(1274,113647919167122581708537912),(1275,16107552814),(1276,131957099675745),(1277,1860085060180271202),(1278,136351858475181),(1279,76472970630178407433207976),(1280,8671005660219421860034),(1281,6936669389285767962675),(1282,9335169527061367455961),(1283,12802319643320634392602),(1284,76171182131347188388020378),(1285,599229175598864247485581377675),(1286,3449203),(1287,3039547),(1288,13651153631026661179442),(1289,96217066496016),(1290,128105722544297),(1291,1062977067220336736),(1292,284744949599716521441556217878),(1293,16174678125),(1294,132506990280809),(1295,132506721296433),(1296,132503567728809),(1297,118211392684167),(1298,851278747542053002),(1299,136905372827879),(1300,8053997654),(1301,16242229475),(1302,1139544311153000629),(1303,118761685803158),(1304,13651108582383788974135),(1305,1695939),(1306,1117027414004408500),(1307,8486484158686758821927),(1308,316941063208429071974319644701),(1309,139102985822269),(1310,139104060407995),(1311,1058466323385409690),(1312,8053850166),(1313,68915671597550781978534031),(1314,16710811702),(1315,16913227971),(1316,1117010361103884343),(1317,37782916796574629567627293),(1318,1053943479552794762),(1319,14698537099),(1320,102816753819802),(1321,2170465435547780508135207559380998),(1322,71032730812578761746538634),(1323,113808983547975),(1324,120960976576539),(1325,103366375415984),(1326,1135037413930401964),(1327,16175136943),(1328,73146948904731627220058258),(1329,7651246166),(1330,623996742093032377854448730280),(1331,623996742093032377855052742828),(1332,1715928639545819174),(1333,153521491862228812826698629134),(1334,129207784136843),(1335,2170475350252355925755882562535503),(1336,14351864145614343323654),(1337,1121498023719174190),(1338,579425459663930110101102878920),(1339,132506923172013),(1340,118209245298823),(1341,14020088512500852293692),(1342,103367400792108542938767439),(1343,7158160955548516860042),(1344,2028404384168011861222355525255174),(1345,1139531116543705242),(1346,15347970318344586051598),(1347,9298240006267967611082),(1348,8633913992245169733770),(1349,91277847263391892178780174),(1350,1139540462728216764),(1351,623994928667413969166757707983),(1352,35063091988392191936053318),(1353,34760417784597621097512998),(1354,136345884762167),(1355,136351656443961),(1356,12617908281),(1357,14020376746725965987948),(1358,118211393175753),(1359,8053899350),(1360,12616933425),(1361,136905372336297),(1362,12618009843415447429145),(1363,113810661818503),(1364,102816686645419),(1365,316947410253454002462005059610),(1366,1135039609732268201),(1367,1544798451580813394),(1368,2271899778577775247328590166507564),(1369,9150422825756194070571),(1370,2974039),(1371,129207314800775),(1372,7158142929604531273862),(1373,120960977617083),(1374,927841585306451985),(1375,68725919686715),(1376,963839045505884219),(1377,963836846482595895),(1378,9297942706013082640430),(1379,7600842269375960531078),(1380,1085496718383251629),(1381,1139543212648267957),(1382,14430101639),(1383,968387732895555719),(1384,10335928343),(1385,13023977843318680387640),(1386,62266837853094002950226054),(1387,13893189807),(1388,13893189767),(1389,9335169527061703000269),(1390,13208332681418425950255),(1391,1058466322848465038),(1392,129207314800782),(1393,1062978719844114637),(1394,118205889552480),(1395,262473514573395310948597170186),(1396,1139543212648317098),(1397,131955757424726),(1398,136355885252787),(1399,7708246653139680928347438711537752),(1400,136347495702607),(1401,1139531664621740211),(1402,3039535),(1403,132506990485703),(1404,7627107077052457967525339046019156),(1405,12214738998),(1406,139102986403957),(1407,139100838338653),(1408,990912328639144083),(1409,1058470170803527855),(1410,626466576730762746629197480078),(1411,3481963),(1412,1418692713071067178),(1413,1067481768373346442),(1414,139104060407989),(1415,130303873360014),(1416,842269349196808334),(1417,9335169527061367455955),(1418,1378133375638200343),(1419,916177787583101432530488442964),(1420,8633913992245169840270),(1421,1085496717980950733),(1422,1089975025887764626),(1423,73146911988722182323912850),(1424,8929066404872709161106),(1425,5111781311226121239412233649848462),(1426,8929215044004330766538),(1427,1058448729185902765),(1428,70729097265498520244568235),(1429,76171182131347189529133243),(1430,129205167038618),(1431,132502963200105),(1432,132498466873393),(1433,70730278001249820706291850),(1434,599233709292125307270466224332),(1435,11677589550),(1436,13208413748962376736809),(1437,100063142223926),(1438,132506923630797),(1439,1085496717980852429),(1440,9335169527061300076717),(1441,1139547609687875765),(1442,8929070911221921120426),(1443,1139544312226742453),(1444,113811198763143),(1445,139104597016685),(1446,986406528444915883),(1447,1139544862318100653),(1448,102816686669997),(1449,13892149319),(1450,124829228345221518832894039),(1451,8486479672687170502850),(1452,1058466323519676623),(1453,8929215044004330725581),(1454,71032804572534009650282690),(1455,921139219441970303187357958226),(1456,1139544861915447469),(1457,1058470171139195019),(1458,129207784562827),(1459,1080977172481187894),(1460,68915708518061078327165096),(1461,121510666272969),(1462,139100771729578),(1463,767558189680284468151704805398),(1464,15975159623998677270554),(1465,1139543212648358115),(1466,1135039612953886923),(1467,132506990731433),(1468,1094477525197996179),(1469,139104396075184),(1470,819754099772031030),(1471,990912328840200339),(1472,1080959574590472209),(1473,15200693644017212915800),(1474,284755831186615783449415794710),(1475,100060860170257),(1476,1080963972637048849),(1477,132502896591014),(1478,100062068334646),(1479,1116992769656299574),(1480,96218677297287),(1481,1058448728716075162),(1482,891812791307583542),(1483,114852675792881974466011165),(1484,61058059620925166322106385),(1485,16107618358),(1486,1058448728715903115),(1487,120410617757883),(1488,102816485294234),(1489,1094478076094660755),(1490,38689205305894383349112858),(1491,1058449279075868826),(1492,113643749973274493660758104),(1493,1040440927142142094),(1494,8486322025257252274310),(1495,896312544523829383),(1496,70729023428980979902234762),(1497,13893157039),(1498,12323339323644685369358),(1499,12214460470),(1500,5030641767175432444328564204421298),(1501,9298240006267967209642),(1502,1094478076094881962),(1503,113811198894215),(1504,842273196279382070),(1505,8670987648019868237962),(1506,819708464468508697),(1507,109413622153383),(1508,109413622014098),(1509,1049465169229701254),(1510,70729097265498520043225243),(1511,1040428282691272873),(1512,851283146125410358),(1513,103366643761299),(1514,4612122919274464084030),(1515,626467483757186866425871523994),(1516,136355885244596),(1517,16175169711),(1518,96218677100583),(1519,76472970792326687394119834),(1520,13392615451480048320534),(1521,128649974784079),(1522,1103514961828012178),(1523,132506990272685),(1524,15975159617400802197518),(1525,109417084343102678267330634),(1526,4624869764775942602002249773301894),(1527,873796744135131270),(1528,113809520967819),(1529,113811198926987),(1530,16106913871),(1531,13825351776),(1532,16107815008),(1533,8929066404873044705419),(1534,136905372786863),(1535,7158124910807975280774),(1536,13893132463),(1537,118211392954503),(1538,1053944573828915243),(1539,1364650067902414890),(1540,1058470171944542378),(1541,13651113095329265180727),(1542,1878064824006098994),(1543,15975159617400802197542),(1544,93695994050526330485137446),(1545,37783211944483109133058077),(1546,132503702012077),(1547,119860592648282),(1548,1080932637562347579),(1549,14056995511447220715576),(1550,1080944184179867745),(1551,73148092724476231900414098),(1552,120410684416142),(1553,100615448510550),(1554,117659959222411),(1555,8707921672962785788108),(1556,1089992620221554834),(1557,1035927976296177703),(1558,9298244509316563935374),(1559,5030641769895663112414069523923122),(1560,15503843463),(1561,117661569392726),(1562,109412029912708484048576559),(1563,7342811698350990658017191619158063),(1564,129207784546474),(1565,16107815024),(1566,16107815009),(1567,106390195055573523063570461),(1568,1085496717980573866),(1569,8929034874177625145458),(1570,1026919682966675598),(1571,8412526042313250930856),(1572,284755528844466903999616098330),(1573,102816149790859),(1574,299616249703458678613350015002),(1575,113262180704314),(1576,71333560152741101678542877),(1577,103366643761291),(1578,7158183480145401471146),(1579,7158183480145401471149),(1580,1139547607338950827),(1581,9335169527061367193780),(1582,6457112607209724887118),(1583,873797845257437327),(1584,103366643826835),(1585,132502963724459),(1586,1035941725024346255),(1587,986399381082292371),(1588,1080994218401956011),(1589,102816753819818),(1590,101716571013289),(1591,76473487157030168680571050),(1592,73753441132047226266411154),(1593,981884786002575423),(1594,8634062630277010899082),(1595,113262181400639),(1596,13826023441),(1597,139104395583661),(1598,1139539913509036205),(1599,1966286),(1600,96768768532615),(1601,16106922012),(1602,138553095626845),(1603,102262165159953),(1604,16107651130),(1605,58639839069350577686372486),(1606,85221144526906),(1607,7600716159789227057169),(1608,131953878376506),(1609,10334953487),(1610,136345952133148),(1611,1117012560865607769),(1613,102260823253050),(1614,1139543212648366256),(1615,1053944579802652841),(1616,111225898316026438285582384),(1617,139100771778736),(1618,100067235856447),(1619,136353267253345),(1620,981897974974726161),(1621,133048558297185),(1622,133057014022241),(1623,136355548954721),(1624,8929278042715825545322),(1625,1135040155125456912),(1626,9298248950787743686735),(1627,36574286124867380446748728),(1628,1121528814205984944),(1629,70729060363004822636822699),(1630,1139547607473193129),(1631,132506721837225),(1632,1139543209426747561),(1633,1139544862318485692),(1634,104576031423286146071388186),(1635,13355929156955920621615),(1636,95663484747822),(1637,16643727447),(1638,5973205051),(1639,1116992769119412278),(1640,986394982230483078),(1641,16644751449),(1642,9298212923638247186507),(1643,963883576465236046),(1644,128649974718551),(1645,133048558100567),(1646,139100570378413),(1647,96768768655499),(1648,128104850071694),(1649,64986920929199874894807174),(1650,118207835955342),(1651,8634058125027780444298),(1652,138552559222877),(1653,1085467577835462710),(1654,76473598022154291630325941),(1655,134702792351920),(1656,1053963822531436699),(1657,120410617364573),(1659,316947410253449497213042909213),(1660,13208386729564038815782),(1661,981886983415644295),(1662,1116996073896149165),(1663,138546787393615),(1664,138552290541665),(1665,13825220636),(1666,128106460790951),(1667,13208337187767973437478),(1668,96768767614991),(1669,130305752514731),(1670,1067466923623973039),(1671,224308023345251),(1672,126450683093071),(1673,129207985979598),(1674,833266548055834670),(1675,16175112368),(1676,309521584070576449057320304669),(1677,4746653365566915461945481910894726),(1678,4746653365566915461932287771361414),(1679,113810930253963),(1681,7158129430351393734795),(1682,7158160953349493571718),(1683,1117005965339402257),(1685,7583948816),(1687,13893181575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32660a280bf04cd 0x2400780130ce1 0x2ec0804cf5914a 0x21cc21e88609a43) (w 0x21c2696c88f1a53 0x13a2698c86d0ac2 0x17742c04d338682 0x2adc54445818bbe)) (q (w 0x38c06f866b028a 0x21aa69ac1ed00e2 0x114445e88bf189a 0x22342ca858f0b36) (w 0x8c165862703da 0x1e2469a887d1272 0xb2c31381ed050e 0x34d606889390046))) (q (q (w 0xd5443e80d90b01 0xdfc4468789066e 0x300469a810114fe 0x189c49c8ccd00e2) (w 0x30ec01182cb03da 0x189c01182cb03da 0xb2e20d8cb68047 0xe02313c51b0a6d)) (q (w 0x311a36ec1d70dba 0xa8249cc2bb0572 0x1ec415040918122 0x1ec615c812313ba) (w 0x28f2666c9d704cd 0x7c42f84d358a1e 0x34de20d8a4a8be3 0x2d3a69cc3a10a89)))) (q (q (q (w 0x32da5a7c51b0622 0x170269dc41b08b2 0x177427e847d14d2 0x22842b088a894d3) (w 0x158462148a9914a 0x3c00986711292 0x6da454c8a90012 0x44269ec51f00b6)) (q (w 0x1244004800f0026 0x3506102879c9a7f 0x22f26a1c1e516a1 0x22026a2c8c10ac2) (w 0xb626a3c78d08a6 0x352615c89dd0392 0x352e3fe85610ffd 0x353614181e905b1))) (q (q (w 0x2d5e5ab82e306f5 0x16a26a7c1cb06fd 0x319c1504d518972 0x63462a4c6781ce) (w 0xb941788b2a9aa7 0x33842db4b2b85d2 0x355e0a182669aab 0x83c14f4d5983e6)) (q (w 0x19ce2ee8672841f 0x177e2ef85dd11c5 0x1aee35d83bf0ba5 0xaec0c4820f1681) (w 0x128c0de852e841f 0x160a0dec5dd0972 0x1eb62bb8c5b0f5a 0x29a2471c20d053d))))) (q (q (q (q (w 0x316a534c5610972 0x13d25a0c7ad0366 0x29ba6adcbbb0366 0xcdc2234a6f8742) (w 0x33ce1cd8cf29abb 0x243e2f1890f14f5 0x29ea6afc1f10a71 0x14e249ac479126a)) (q (w 0x358e0f88d61899a 0x12a6b2c1e9179d 0x6346b24d6781ce 0x1044059892a9ad3) (w 0x7fc127492b84e6 0xafe15f82a09ad7 0xece02880550765 0x5c4273833715ad))) (q (q (w 0x2ec05f86069adb 0x1b7603886dc9adf 0x1d7400780130c0d 0x174a303c75d0012) (w 0x2434443438686 0x1d7644c8013001e 0x43244cc18317a5 0x27426b8c0130012)) (q (w 0x2144009800f0012 0x214c09a87ea9ae7 0x129c46781c490a7 0x274423e830300c6) (w 0xdec3348937026a 0x25dc2c4858d0cc6 0x20dc2c7858b139e 0xb8c00581db0a1e)))) (q (q (q (w 0x1f2c17280150022 0x233e647894a8f97 0x5400b87cb0ba1 0x1f1a3e5c00b0022) (w 0x29ba4e7c3af0046 0x9746634a6f88fa 0x5ec09a847d037e 0x1d745be8c430cc6)) (q (w 0x8fc00780091022 0x323e10d80a50d96 0x301e0bd8c071241 0x4d4271825d0389) (w 0x1f94409847d1aeb 0xcdc02e8c071032 0x31d422381010662 0x1b2c11f808f0116))) (q (q (w 0x35d2045c0df001a 0x1f94409847d059a 0x8c603408f9032 0xcc402e8337011e) (w 0x26c56a8101088e 0x4c06f808b0126 0x273c6478007001a 0x15460f408b87a6)) (q (w 0x24540728197001a 0xcac00d84630116 0x163c2e983d305fe 0x16dc2c585890b1a) (w 0x13ec28785190a62 0x26b43e585d1092a 0xb640f781db133e 0x331c03a85468117)))))) (q (q (q (q (q (w 0x6fa03ac1ff08fa 0x4d4047c54715ea 0x2df433181ff08fa 0x5ec011858f0b16) (w 0x2ba43ae829f129a 0x244e18c43021a 0x1e740948013001e 0x125c2b9857b1a7e)) (q (w 0x267c4d6808b0abe 0x22e16c81ef03b6 0x129c12983eb0a95 0x23dc49e8a0d0663) (w 0x4d414686590cae 0x11f45c589c302f6 0x4343318ae90eba 0x4a469f82a70216))) (q (q (w 0xb1440881ff0046 0x14ca365c2c3057a 0x243e5c493092a 0x2bd604582c50586) (w 0x310c36587cb001d 0x16344c7858b0b12 0xb14161858f16fa 0x4a57acaf50116)) (q (w 0xb0c1628af50f96 0x7c4551408b8116 0x21ca045c08b15eb 0x1f92603c84d0682) (w 0x2f8260fc023059a 0x25a44088cc7026a 0x2e2c23e829f14e6 0x198c08686cb0166)))) (q (q (q (w 0x4a4621898f0216 0x243ae8b7d0c0e 0x146c007879d0026 0x9a424a84fb0a1e) (w 0x22c141827f0502 0x42e2c5858d0b12 0x16c408582d10a69 0x932045c08b0b66)) (q (w 0x11f409a8cc70636 0x1b1a085c1ff059a 0x55c2638365078a 0x13a42a585470646) (w 0x42c0df84a3094e 0x23dc4ab847d02f6 0x191c0be864b160e 0xb3409a81ff049a))) (q (q (w 0x4ac0b881d285a3 0x1b1e03188588637 0x1b2e3f2817b0ff1 0x1d942f5841b0ce9) (w 0x251a4b4c01b111e 0x29ce336894b08a2 0x3c00980091295 0x30460118c1097c3)) (q (w 0x14015819903a9 0x2f826bac14f191f 0x23346084be1910e 0x22240bd8135037e) (w 0x223c3f8880d1116 0x4c62148cd983e 0x13ec19b84e6983f 0x303c2f04c4386fe))))) (q (q (q (q (w 0x1ffc09a88b0981f 0x8c2f287189aef 0x6fc02181a09af3 0x8c1474043838a) (w 0xa3e0b881be8343 0x8c04081fd04a5 0x35f603187349af7 0x10ca605c3a11815)) (q (w 0x4fc0eb4a07940e 0xe340d1850a9aff 0x9b42ff41a38a5e 0x34c42d4438d84e2) (w 0x14be58384e48a17 0x19ba6c0c353087d 0x1e5c49b4d83871a 0x361657588608f2f))) (q (q (w 0x35e26c3c02311d1 0x17826c4c4fd0a5e 0x2f2c29c4b7196e2 0x74c0ea802b1b17) (w 0x363e0388ae09b1b 0x364605480d10201 0x10ca6c9c38910c1 0x74a270c5c509c2)) (q (w 0xe644304d958256 0x36126ccc7311b2f 0x334c33a4d9b83da 0x367e6cb886a9b3b) (w 0x21ac4248d0d0a6d 0x21843988d970712 0x368626585389a1b 0x364e4248d930e61)))) (q (q (q (w 0x368e118822f1359 0x1cc468681ed1b3d 0x367e2e685369a1b 0x259a5e5c02b1795) (w 0x18ea145c0230516 0xf142b84da588a2 0x369e02e81d48ae3 0x262206dc0db12c1)) (q (w 0x15cc2e949898046 0x36ae0ff81a09b53 0x362a6d6c0230ce9 0xab42fb4c8f991e) (w 0x364e0388d929b5f 0x16da6d8c2c5131d 0x2d8c33b44d589aa 0xc8c2634b6386a6))) (q (q (w 0x682191c4a3094e 0x178432781fd1af6 0x164443344c78046 0x277c1b782fe9af7) (w 0x4b412649df8a6e 0x12042514db384e2 0x1dec66988ee9b6b 0x8c43085e70036)) (q (w 0x36de2c488711012 0x171414681731561 0x251420c8415071e 0x1c546cb86750e12) (w 0x218c41184db11d2 0x11642f3801b0046 0x5ec1ba4ab190c2 0x2ac43ab43758046))))))) (q (q (q (q (q (q (w 0xdd443487310ef6 0x7fc00d88610bce 0x20246db8ac110da 0x21c468687cf0fda) (w 0x17f46878b388eaf 0x21aa558c1fd0c36 0x15c42a54ac1993a 0x5e406d45718a8e)) (q (w 0x158c04283a70bf6 0x1c540be85470a96 0x1cc206dc6610046 0x208c00e8ab103ba) (w 0xe9e02087a310c6 0xe9c330cac304a1 0x8c14881bf038e 0x12e456043a7826a))) (q (q (w 0x71425281db096e 0x3272010c01d0042 0x7c43581c503b6 0x128c25384b70972) (w 0x9441c686b50902 0x5e40b98ab10042 0x218c4118869074e 0x7e09a80230f46)) (q (w 0x19841d3c05d1b21 0x8c0bd8291038e 0x9b40108a808903 0x934129817902e6) (w 0x218c411828d1b66 0x8609a80230f46 0x21a401081ff003d 0x25ec32783e70902)))) (q (q (q (w 0x178438b84c7128a 0x7e01181350e2a 0x35ea010c2c31b61 0x3042136c5eb003e) (w 0x15942a344819586 0x131e359811508fe 0x131c2fd80d30ef5 0x5e40b984810266)) (q (w 0x26241ba828d1b66 0x193c136886d03fe 0x1c542f0894502fa 0x1e8c4318823003e) (w 0x1f3c3f688090046 0x17ac00d87571a1a 0x1cc200fc86110de 0x7c464e426d80be))) (q (q (w 0x120625b84b910d6 0x844c7850f168d 0x8625c848110d6 0x8443581ef1939) (w 0x186a010c4b70972 0x208c128826d003a 0x120601187a310c6 0xe9c0e281e30e61)) (q (w 0x21b40ff898904a6 0x25144bd864f0b12 0x8c09a87150bc2 0x22c43585ed0fda) (w 0x167c00d8809153e 0x1d5c00f8d0d0f9e 0x5cc0df401f90c2 0x15ba330c023034a))))) (q (q (q (q (w 0x16a42d686f70826 0x120413681570bf6 0x76c54c8251003a 0x7f414481c7037e) (w 0x8c3d1882303ee 0x17ac29e82a70b72 0x198446e886110de 0x846da4157826a)) (q (w 0x71a010c53d09b6 0x5ec0fbc961074e 0xe3435a802110d2 0x19840ab824d04a6) (w 0x1c5c4bd864f07ce 0x218c43785eb0bc2 0x218400d80230f46 0x1d5c4048589026a))) (q (q (w 0x34343e787ed003e 0x17844bd81f68043 0x292460841578046 0x21bc2f585e10c9e) (w 0x189418341f78046 0x68c1c383930dae 0x9e20d1c5ed094a 0x188402186510156)) (q (w 0x71400e81a30976 0x5ec2108225026a 0x3044129826902ae 0x193c1f386df0cc2) (w 0x178438b88e912f6 0x167c045886b0bda 0x8443681ff03ee 0x1e8c4318823026a)))) (q (q (q (w 0x1f3c3f688090046 0x6c3ab85b91a1a 0x7600f82a710c2 0x298a010c1130171) (w 0x6c430801d03ee 0x1dea021c8090fda 0x8a4089415781aa 0x11fc35a80b90bfe)) (q (w 0x694263861101b6 0x208c1d380810386 0x1c540be87a310c6 0x1c5c46e85e112f6) (w 0x17ac01181ff12c2 0x2e4561828a8173 0x8c0ff896109b6 0x8a401040b98bd6))) (q (q (w 0x29c40d2860f0bee 0xe9c04089210006 0x1e8c43188231ad6 0x23742f0864f12f6) (w 0x2b0c01185eb0e2e 0x258405c886902ae 0x21b40ff80230bd6 0x1ad42b285fe8043)) (q (w 0x36c042847f0a92 0x8c38a817d098e 0x20452489668103 0x5e40b984c70bf6) (w 0x21b40ff802102f6 0x10c099812d1af6 0x21bc2f5871502fa 0x8c3d188631046)))))) (q (q (q (q (q (w 0x34343e787ed1012 0x7400f88610036 0x7600e88670b16 0x31c200fc3d313bd) (w 0x13da010c55d0132 0xa32021c1a90366 0x11f42a5408182f6 0x26666f8bb0810b)) (q (w 0x143205cc16b1261 0x56c27440db8db6 0x1e3a0abc47d0e2a 0x349a0b9c78b0ac2) (w 0x1c1c3f741a38812 0x7de1d08548834b 0x2302114c04715cd 0x68c23c426d8732))) (q (q (w 0xc0c47c88b88347 0xb6c16f83f684f3 0xa2e1818adc8513 0xc1e0da81b11971) (w 0x1d021d3c06f03b1 0x68e0d184790812 0x108668184591a01 0xe2439f41a38346)) (q (w 0x2232240c85908ff 0x113c65444bb8bca 0x694400450d88f2 0x4a40078d70834b) (w 0x7de0be81f68bf7 0x183e27982e516b9 0x184609a830311f1 0x2c2a328c8a1183d)))) (q (q (q (w 0x22c2330c05509de 0x21f213cc8c304f2 0x1cca359c8c1089e 0x19ba35ac743089e) (w 0x80a36bc45708aa 0x4ac0e340898112 0x123c24585a68407 0x1d5e1c487208db7)) (q (w 0x22e23d1c2330f39 0xd8c11449219566 0xd2e023834a8453 0x222a4efc6270f39) (w 0x27cc2524a9f980e 0x341a558c1350606 0x82c1504ab3826a 0x216c2048ba89583))) (q (q (w 0x4c3364ac390b2 0x19aa585c00f0012 0x2ce600780090026 0x2a4e181847d1525) (w 0x183e17f85150c1d 0xa4a305c39d0c15 0x283e2ee854b141e 0x5ac5aec1a90bf5)) (q (w 0x9e613c885a9753 0x1e725d8c13519f1 0xaf44c987ad03e2 0x31c61628b4e983f) (w 0x22e264ec12b1821 0x32a645d88b50116 0x22e265cc4090cb9 0x341e45588b51aa2))))) (q (q (q (q (w 0x343616282c31a7d 0x343e16282c319e9 0x349e09182c30aed 0x35c668088ef1a05) (w 0x36462f685e71181 0x365e40b817b1169 0x36c608f812303e5 0x1cc2370c17b0dc1)) (q (w 0x30d43c24db380c6 0x36d60f782d8986b 0x4c0078009128d 0x36e62878b769b6f) (w 0x189a59cc89d1671 0xc0c4564dbb83de 0x1d5420d885a9b7b 0x21de43b8db69b7f))) (q (q (w 0x1c7a6dbc41b1035 0x36fc1c487410836 0x17ec5b64dc188f2 0x37164c98d411b87) (w 0x371e3b4841b118d 0x1e326dbcdb70e9d 0x116442e4dc988b2 0x113c6804dcb8ef2)) (q (w 0x11643c44dcd88f2 0xe643594dcf9182 0x113c6e346b38d6a 0x102c4384dd19b82) (w 0x37244634dd38ed2 0x37366e88dcc9b93 0x35ca6cec9e31b39 0x1d7a6e8cb39070e)))) (q (q (q (w 0x18c3994dd58816 0x199c3284dd79096 0x212c62488589bb3 0x21fa6edc8490ef2) (w 0x220c3d3887d073e 0xe7e41388810efa 0x21c44378d310b85 0x247c29485a68f4f)) (q (w 0x109a413c71711ba 0xe4c1b388dd0796 0x19d438b84b911fa 0x109e0918c708727) (w 0x28ac638c50f0325 0x14326eec599084e 0x373435a8883192e 0x1acc23c450d9b82))) (q (q (w 0x1ad617c84288d67 0x37664ca8dd919e9 0x377e46086671179 0x378640e817b1175) (w 0x21ba6f1c5610b81 0x19d26f2c59b0b1e 0x8143d84de79b92 0x1cf465988e68f63)) (q (w 0x36d26f4c74111e6 0x7bc29d4db5858a 0xb0c5794deb8a36 0x330613e8cc095e7) (w 0x2d8220fc41f0aed 0x23ac2e94b61858a 0x37b6579821891d7 0xb1428b831116c1)))))))) (q (q (q (q (q (q (q (w 0x326e64d880a9bdf 0x7ca6f8c3990e85 0xe6439b4df38366 0x37de1a986769beb) (w 0x22f445a8d4500b1 0x32c627e8cb09bf3 0x19da53bc1ef14ed 0x17d21abc35306ae)) (q (w 0x13f448f4dfb88fa 0x1a940d18c329bfb 0x43427c4dff91d2 0x1e0e3c18b0a9c03) (w 0x19d46f483991b9d 0x3612585c8e90df2 0x36162cf8b0b0812 0x356a6e7c2b905b1))) (q (q (w 0x111a701cb510312 0xa644f3c44313ce 0x2c92702c35309f2 0xd4617c8351150e) (w 0x30f2703c0591129 0x2d8c6ff4e0986a6 0x37fe51581b91b3a 0x16fc0f784fb0325)) (q (w 0x1a9c153898505b2 0x11642b085df0e16 0x20743b988191036 0x334c6ff80230e9e) (w 0x28ac0dc859b0b1e 0x3252705c5950b32 0x3704706cdc708b2 0x383e47486a51ae2)))) (q (q (q (w 0x22ec45981571189 0x2c9422c83371bc2 0x13642d382f702e6 0x37243e0883f096e) (w 0x19d437c8a470892 0x334c4748e0f1b3a 0x151431e808882e7 0xad438986210a8e)) (q (w 0x1c2c352827704ea 0x11642b085df196e 0x1dcc40c881b08fa 0x203c40e88151026) (w 0x5cc011874f0f32 0x166c2c78cd3155a 0x9042ca85991c16 0x18860118c908113))) (q (q (w 0x18f63b1840b10d5 0x30f2136c26d0e85 0x3364434483f8702 0x1d3c205880899b3) (w 0x9b44778c829b3b 0x1d14205877a9c17 0x236420d85549c1f 0x163c5858e11995e)) (q (w 0x18842ca80890b32 0x158447e40898112 0x1be44fa8dc89c27 0x34ea4fac8e90cea) (w 0x206440d87730ac2 0x3856011874f103a 0x385413e8dff02e5 0x224134827f0b2a))))) (q (q (q (q (w 0x382a0b9c59b0b32 0x9a470a81731c22 0x2262ca808904fe 0x19a4611868f128d) (w 0x216a0b9c0bb0152 0x1cfa4a3c74100c6 0x22a416546c78d8e 0x212a611c60719ea)) (q (w 0x21643aa879f0c7e 0xa244e4830310aa 0x1a2c619809f07ea 0x11e435287130d32) (w 0x27261b58cf08f3f 0xa4a148c0230521 0x8c14642938046 0xb3e01182ce851b))) (q (q (w 0x36923bbc0230eed 0x22c2134c3388ce 0x33c60918dee884f 0x28023e0c2f10f81) (w 0x24c0484a0185e2 0x32862f48ca08123 0x6025a7c123169d 0x3741f44181820a)) (q (w 0x281e0118a0687d3 0x36a4bcc2cd12f1 0x8c4b040db891a 0x41e083861a92c3) (w 0x1a3a30dc02316e1 0x11c4308446788ce 0x68e23481a288e3 0x18fa1cfc875073d)))) (q (q (q (w 0x8c6b544698046 0x11be2378cc48c23 0x3522040c0230101 0x11b45c2463f84f6) (w 0x7e68b801e88db 0xd42238c2cd08e1 0x278c3cf43519636 0x19c468c89488d1f)) (q (w 0x1a3a338c6690cda 0x1541c18d711416 0x17ec19786710322 0xa9c16a82b91a2e) (w 0x99413182a50542 0x334c2cc82870482 0x3fc05485950b1e 0x305405d80bf01f6))) (q (q (w 0xb5429b468f8112 0xb4c12b82a08f3f 0x95e04480fb0d1e 0x112422183530841) (w 0x169c24e88948d1f 0x22a42fd85470382 0x8140b8865119ea 0xa8c0ed81f103ea)) (q (w 0x25ec60a82d90542 0x237435287130d62 0x171468048958d52 0x34c4561885c96e3) (w 0x2b0e2d38cb30712 0x240b784b7194e 0x345c03980250056 0x225416a82b91c0a)))))) (q (q (q (q (q (w 0x28ac1a88c15085a 0x11e435488dd0b32 0x95c080805d0d1e 0x16542c78cd301ca) (w 0x282a012c1b90112 0x297429b404f809e 0x31d41de816f85f2 0x834027810f00da)) (q (w 0x25d415182a505aa 0x3940808605004a 0x305412b81b90b2a 0xac13340258112) (w 0x1a3e5e18073144a 0x4c10689d904cd 0x345c347806d0ce2 0x40451581b9085a))) (q (q (w 0x2cbc561468f854e 0x1aa446e8ca716e2 0x278c23c86a7130a 0x1b4033867093b3) (w 0x25d4152820d13b2 0xa9c16a82b90d1e 0x1664080805d112a 0x278c23c8c1504ae)) (q (w 0x16542c78cd3004a 0x1cc2347c1b90112 0x18c3638dd7189a 0xa6c133812b0382) (w 0x2f0c6538ddb02e2 0x1ac44bd8a2b0cea 0x1b1e06889e308f2 0x13d414f84950f39)))) (q (q (q (w 0x2a9c4eb489593ba 0x1b1c44a829b04ce 0x28ac16c81db03e2 0x9460a82570b32) (w 0x6e42ca858f19a6 0x22434780e101fa 0x345c0a180088d8f 0xae4338c67104ce)) (q (w 0x1b1c153829705aa 0x95c2ca858f19a6 0x1a3c06e80e1182a 0x22a470346c78112) (w 0x7d43ce875d0ca2 0x305416c829f03e2 0xa5c16a867093b3 0x1ec40cb89d9054e))) (q (q (w 0x1a3c07080dd0d8e 0x278c23c86a50e26 0x334c2cc8c15004a 0x6e404485950b1e) (w 0x964150402584ae 0x94169808904af 0x2c9c2fd829e8ce3 0x32da347cd1704b2)) (q (w 0x278c6ed8ca7196a 0x1b1c6738b228d8f 0x1a3c33a8c23024a 0x3f407280e113c6) (w 0xb5c169867101a2 0x94134827d04f6 0x16542c78cd30b32 0x5ca012c59b0112))))) (q (q (q (q (w 0x2fc6b789250816 0x19c605f8d2482e7 0x404347c06d1879 0x28ac50481910ce2) (w 0x9459585950b32 0x78c45e46c78112 0x7043d38b550e7e 0x1a94353897b130a)) (q (w 0x382c23c839f0d62 0xa844f1812b054e 0x1cc1068a8f04ce 0x40402e86c7021a) (w 0x28240b881910ce2 0x2242ca8a2b1656 0x334c01285990372 0x32c46a241c18b1e))) (q (q (w 0x1ac665785c30b8a 0x1b1e45f8df91159 0x1b1c3d3c3991bd1 0xa9c150892583ea) (w 0x1c4c4c288dd0d62 0x1acc35286a70d52 0x282a4ecc26d13c6 0x98c1528a4d00aa)) (q (w 0x16640e089d90176 0x6e42ca858f19a6 0x2cca4eec089004a 0x31d41de83cf05f2) (w 0x2934152810f00da 0x1ca512c605009e 0x2894003800d0e1a 0x7044ec89dd0202)))) (q (q (q (w 0x6e404480250b2a 0x7062cc858f19a6 0x1ac41538925053d 0x1aa4389898511ba) (w 0x11e413686a50d4e 0x16542c78a4d19a6 0x70407289e301c2 0x16640dc80250112)) (q (w 0x4346ac82d88d63 0x380c5dd82990536 0x1ac42cc8a2b1656 0x70407d80e101ba) (w 0x6e404480250b2a 0x22b423488b48383 0x1e9a358c7b710d6 0x1d8a492c6a911ba))) (q (q (w 0x382c49288bd0d62 0x1c4c34c868b19a6 0x1e6c16f85990d4a 0x3944f186b3073e) (w 0x334c705824101a2 0x224012859504ae 0x95e0e082d304fe 0x35041cfcdf51671)) (q (w 0x308a358c2a1165a 0x3944f18e0b164e 0x9f413482570d62 0x9fc66982d304f6) (w 0x22401285950382 0x20f42848822804b 0x166c012408985b6 0x4043478c1c804b))))))) (q (q (q (q (q (q (w 0x35040c881f104c6 0x6a4102820d183e 0xaf44c983350542 0x307c14f41c1804a) (w 0x1ec462d81b3032e 0x328443e4257857a 0x1b942198caf10f2 0x11e435286ab0d32)) (q (w 0x1cc44cb87328d1f 0x1a3e34789170732 0x1aae39984510e41 0x1ac633a89170732) (w 0x13e418083370d1d 0x32b460e829b006a 0x57c0b484fb04ce 0x76c6d881f318b6))) (q (q (w 0xd651580d119a6 0x17441b5857f08c5 0x143c69a85fb09e6 0x28ac01a8ae903e2) (w 0x3f412b820f0b32 0x3ec07280e101ba 0xaf44c981b90382 0xd62c780251946)) (q (w 0x1d020e0c1af0bf5 0x1cfc3988733189a 0x21ac6248788841f 0x83a12bc8bd10fa) (w 0xe64399872108a2 0x34428d86b104ae 0xa7c48a82a31a82 0x9fc62d8cd30382)))) (q (q (q (w 0x264c01a827d04f6 0x370a01ac025057a 0x36c45a0420f8f3a 0x9fe06c8ba484af) (w 0x19443c18cf71021 0x11aa347c877131e 0x17441eb846305ea 0x313a359c1270baa)) (q (w 0x202440c880b16aa 0x11e433a86a50046 0x1e2c61a87868e67 0x21e461b887e90ef) (w 0x56c43bc87708a2 0x1ccc64d80230e2a 0x166434786b309f6 0x23aa399c1b904ae))) (q (q (w 0x23ae40885830046 0x8c46e83a91035 0x157c23c86750d52 0xea62ea85d10892) (w 0x275c492c0bb040d 0x313c5278d2f129a 0x265e0dc86750046 0xef469780bb1999)) (q (w 0x11242208af3166a 0xea428c82ff132e 0x2a0c30288eb024e 0x36d42cc81f10e66) (w 0xb6466981b904ae 0x174a1d4c035004a 0x19d454184490b06 0x265e64880230d62))))) (q (q (q (q (w 0xb641d48ddd1b62 0x334c01a80250372 0x276631086b08753 0x2c4a4eec6210ce9) (w 0x110461e89510a42 0x25464ec89dd0892 0x1a2c34c871308d1 0x202c64d85df0d4a)) (q (w 0x20643cc881b0e9e 0x205440488031026 0x21da234ccd30046 0x326c0ad853709f6) (w 0x90423486750e2a 0x17d23ccc59919a6 0x11f44f587131b3e 0x2c542a5480b9026))) (q (q (w 0x16b44b98a0d07e2 0x190427184b70d9e 0xcdc1cd84fb0a72 0x110c22085370dae) (w 0x1be423c8449072a 0x1ca423e880b0d4a 0x2064407881b0ee6 0x205440488031026)) (q (w 0x37ec43346418b32 0x2a41f8886d10d2 0xbfc1d8821904ce 0xe6c29c816509a6) (w 0x28340ad8adb0882 0x1c5c38a844912e6 0x181432080230cea 0xb5409085990f32)))) (q (q (q (w 0xea416182c512a2 0x1906012803519a6 0x3c004847d0cc5 0x56c4b885f50026) (w 0x1c5c38a8449141a 0x1d7401185990cea 0x190434788110ca2 0xb141618cd3006a)) (q (w 0x110a1d4c0250752 0x1ac46d684491c12 0x6e46ee8c910046 0x2d3c4084641804a) (w 0x1a3c54188ea8ebb 0x9ec1698997169e 0x9432083a904fa 0x45a1d4ccd3006a))) (q (q (w 0x11244b282191aae 0x27644ee80e301be 0xcc41f4641823e 0x37b42cc826713ae) (w 0x1ac433a80df0892 0x940dc86410c42 0x3f407d8cd3006a 0xd5c6e846418752)) (q (w 0x331c23e88c286af 0x157c27d8cb91a0e 0x17545758c9111e6 0x23740ad85990ba6) (w 0x19d438b87150892 0x334c01a80250c42 0x188632082d304d2 0x34fc01183570d61)))))) (q (q (q (q (q (w 0x9ec3108cf11022 0x940dc864104fa 0xea407e8cd3006a 0x33442e6896486af) (w 0x99c0b281430dd6 0x1e6416c80df0432 0xea407d811f03e2 0xd401283571bba)) (q (w 0x1ccc52d46218372 0x3774669868f0586 0xd5c6da80350372 0x22320c621004a) (w 0x19d44eb844912e2 0x204410c802304ce 0x174c56d8cec8d1f 0x313a375c12711c2))) (q (q (w 0x20144a686eb1a5e 0x15fc6978b348e67 0x174c56d811b0dd6 0x8c33a844912ca) (w 0x166434782c30e66 0x334c32080e301be 0x6e46ee83a901f6 0x941ab8db5006a)) (q (w 0x2bf465c43a98c42 0x11245a78cf5131e 0xb4c3ae80230cea 0xea4134827d04f6) (w 0xd40128cd306ae 0xb0c6d88a5a804b 0x962c78024806b 0x921abc1a9032d)))) (q (q (q (w 0x222a012c59b0b2a 0x13042e043a989fa 0x23744c2845b0b4e 0x1c5c38a890f04ea) (w 0x158401182b10cce 0x21cc4f18b548c43 0x13f4426888b151e 0x1c043728ca10716)) (q (w 0x234c44485a70df2 0x223c2b085990e0a 0x218466588910e6a 0x6e444688c91126) (w 0xfba320c595004a 0x34027468f955e 0x13e347839b18ea 0x13764da817d09b9))) (q (q (w 0x278c60383a10da1 0x154505837f10e6 0x98c4a582a502e2 0x3fc07d80bf0176) (w 0x1664444847d10c2 0x24146034701911e 0xe843d2868f066e 0x1584430887313c6)) (q (w 0x1a3e447847d1126 0x293c386806d1295 0x2134181804e8e1b 0x1a3c072899d0e1a) (w 0x2184445847d0e02 0x2224449888f0ac2 0x2e744a5404f8b32 0x3ec05f80bb04c6))))) (q (q (q (q (w 0x169c24d854484c7 0x1a7446e8a0d0937 0x1a3e1d084311372 0x1c4c46e849b0a11) (w 0xe84384870f0d16 0x9644cf8d408937 0x126c53d82a70542 0x278c34780d1165a)) (q (w 0x224c2b0888710e6 0x256212cc5991112 0xd4c0368e0518ce 0x19ec33e449b86e2) (w 0xcdc17b837708d6 0x33a4220844708ca 0x110c3408bb48cf7 0xef41f783cf0d22))) (q (q (w 0xc0c003867b0736 0x10b424d884d00e6 0x3944ce835100ba 0x221c027826304b2) (w 0x223c2b088611996 0x222438288911126 0x64c445404f8b32 0x12f427d819d0a06)) (q (w 0x117422d85a70b82 0x243c37c870904ea 0x8c1588d870cce 0x1c14444804f101a) (w 0x6e444785610b32 0x1d6c448882b0efe 0x224c4308ccb0f56 0x13e2ca8641004a)))) (q (q (q (w 0x2f8212cc27d1945 0xaf45a787b11982 0x29f45aa884c84eb 0x174c224868b10e6) (w 0xef42778446885b 0x10b40728a83122a 0x157c1318267041a 0x239c12b8df302be)) (q (w 0x1b8c13488dd1946 0x13ec65089290dbe 0x332c44882bd18b6 0xd4444888f10c2) (w 0x166444688d31192 0x64c280888a806b 0x174433282c5022a 0x328427d8391072e))) (q (q (w 0x157c2b2856304ee 0x361c47e88fb0dbe 0x234c01a880d0046 0x20ac39a888d1192) (w 0x22143d5875b1122 0x1c1444788611996 0x1aca01ac5991112 0x143c62d82050d7a)) (q (w 0x174212bc2bd04ea 0x139427d86cd0f3e 0x1be423e817b02b6 0x8c6c3888b0e2a) (w 0xd412b880d1bba 0x6e444785991112 0x944308ccb1122 0x96201ac595009e))))))))) (q (q (q (q (q (q (q (q (w 0xa840e081af183e 0xaf462d8993066a 0xd62c78034809f 0x1eba12bc47d08d9) (w 0x206c1d0863b0046 0x1e3446388811a8e 0x224c4f1890e84b3 0x263a131c891111e)) (q (w 0x9d66ec86070822 0xe4615d82b90ca1 0x9a413d827519e9 0x10f4181887884eb) (w 0xa24411439787ea 0x27b446988fa8513 0x10b60da8bba877b 0x116e3c280d910f1))) (q (q (w 0x239a22ec1e913ed 0x3324236cca111be 0x1f6c3ec856109fa 0x262c3ef87dd0fc2) (w 0x126e08f81db03d2 0xa54280c0ff04cd 0x337c0e981990ac7 0x4744fb813d13b6)) (q (w 0xd42cc849b05b2 0x117224dc27d0482 0x634163445d806a 0x47c4fb813d03a6) (w 0x181e13e82d9023a 0x181a320c13d1349 0x117622e849b006a 0x19c4133829b130d)))) (q (q (q (w 0x126e60081c90316 0x38412fc25f0539 0x238c0a28c5d138a 0xdc4038849b03b2) (w 0x29fc0b9882c8937 0xa6c080417381f6 0x62c0e5817304ce 0x3ec12f41738392)) (q (w 0x97e0ec8145138a 0x194509806b119d 0x126c0b988e304be 0x11a4406417385ae) (w 0x904011817304bf 0x22342b0882682e7 0x5cc58589691126 0x43a0b9ccd313c6))) (q (q (w 0x34f414e82f1041a 0x75403280fd00d6 0x308c13a44698306 0x97a13ac26917c2) (w 0xef46ef425f8046 0x9d4234825f1616 0x5cc52d82d904d2 0xd44fb845d0482)) (q (w 0x5ce4898cd313c6 0x11b212fc37f18fd 0x222c44484fd0ac2 0x9d6449888f111a) (w 0x267224dc3991671 0x18140c581cb0ce2 0x8c64880e5122a 0x334c0ed82751b0a))))) (q (q (q (q (w 0xd44fb82d902e6 0x1cdc2fd42759226 0x385423489150936 0xb5c13d82691b0a) (w 0x7d40c1829e88d3 0x11f40118673101a 0x22242b0866711a6 0x224c447888d1116)) (q (w 0x9ec134846917c2 0x60c48a446999a6 0x181e0118de68937 0x224467a849b1036) (w 0x9d413d8cd308d2 0xd44fb845d02e6 0x63444a41738b32 0x11a60118c8884eb))) (q (q (w 0x1be422787a710f9 0x334c474867504da 0x223470988888937 0x11a424d8893111e) (w 0x2a3c63f467199a6 0x9d44898a2b0ce2 0x19c651582d903ca 0x19ce0c68b2b18a9)) (q (w 0x203233dc0231922 0x8c33d8be1164e 0x30f233dc2d704f6 0x126e515849b151e) (w 0x1a3e4498667111d 0x334c134867b0936 0x27dc0b9845d0ce2 0x181c448467b806a)))) (q (q (q (w 0x334c339867b1036 0x27dc22e867105ae 0x5ce2cc8173006a 0x22a44ca870b1b09) (w 0xae415d8be10f06 0x2032303ccd3054e 0x22343ad877f0c42 0x20ac3d58893111e)) (q (w 0x181c2348d850c43 0x13f4525460799a6 0x22fc45c878d1616 0x334c3038891118e) (w 0x1c2c4134607854e 0x265459c84590812 0x2f843c1898f1152 0x19c615382b90576))) (q (q (w 0x102433dc5610e15 0x207440c880d0ee6 0xa9c01186711012 0xaec0c68bba8ce3) (w 0x334c24d86208d67 0x2a3c42d449b8ce2 0x21bc4618259070e 0x1acc24d8891117e)) (q (w 0x27dc2cc8a2b0c0e 0x5ce0b9845d006a 0x273c15c82bb1385 0x17dc13b8d3a84b3) (w 0x1f543c887d30ac2 0x9de15982b50fbe 0x75412a80fd0539 0x345c62381af03a6)))))) (q (q (q (q (q (w 0x26b40f6827b0a6e 0xb3c13b42b38be2 0x1dbc2b08c13075e 0x1f7c3f187d30e96) (w 0xacc3f082410566 0x9de01a817319a6 0xace0118e151019 0x21ba167c9f50d1d)) (q (w 0x319415982cf04f2 0x74c0ea812b19a6 0x345c62381af0a26 0x7b4134827b0a6e) (w 0x17c413b89cf135a 0x311a13cc03502e6 0x9ec0e98d1718c6 0x273c4d6814703da))) (q (q (w 0xd42f8827904ee 0x19ec3b7414782e6 0x1f7c1d787e30fa6 0x276c2b181d284ef) (w 0xb4c68b8939027a 0x9dc3f0427985aa 0x5cc01a8cd304f2 0x1dca13bc147054e)) (q (w 0x8c40e880d1496 0xace28081d684f3 0x4046b8893f04c5 0x73c2778ad704ca) (w 0x223a167c035139e 0x35c438488931bc6 0xb3c0ea807111d2 0xb3e27d8035139e)))) (q (q (q (w 0x22444638dc90b69 0x326416782b288bb 0x13ec22e8035139e 0xb1c6d18a6504f2) (w 0xa9c29b84fb036a 0x334c01a89cf05aa 0x51c1698277155a 0x21c20a3c59902e6)) (q (w 0x2620b9c8930812 0x16540a3427782ca 0x9e6464888c828f 0x78e45681e30e71) (w 0x51a024c0490301 0xd44fb41478b36 0xdac23141818b36 0x1744279857f0876))) (q (q (w 0xafc3d88d350a1e 0x28ac5a78dc51a82 0x165415e85f11326 0x7520c0c1470302) (w 0x316c02781c101fa 0x264c6518a5b04fa 0x3ec133404f857a 0x2d046a082bf0c7e)) (q (w 0x13c16b81e503d2 0x6040a382bd1326 0x9d40f48640809f 0x28ac02782bd19e2) (w 0x2da2027c1470302 0x9d62f881ed18f6 0x60413a8595009d 0x13e0a382bd1326))))) (q (q (q (q (w 0x222444588d319f1 0xd20c0c88d111e 0xd602789cf0b36 0x29fc080814519a1) (w 0x30f452780711512 0x19d4358844912ca 0xb544af81d684eb 0x157c4d985770606)) (q (w 0x60447e847d0256 0x223c44488911116 0xf9c13a8861111a 0x6e466984690e2e) (w 0x13c0a3803519ba 0x1ac46c78c3c8303 0xd42348cd30302 0x2d2c6504181809e))) (q (q (w 0x2fda159c1db05aa 0xb0c5f089db00e2 0x1b7c2af82b305b2 0x22244488d8711fa) (w 0x33740c0880d111a 0xd42348cd3028e 0x5c41464181809e 0x602167c2a70567)) (q (w 0xef444841818b2a 0x334c1348275111a 0x13c01a818108d2 0x311c6fa8be084eb) (w 0x51c13a8cf11672 0xb5c13e827b006a 0x4ea0c0c5950302 0x1024446427583d2)))) (q (q (q (w 0x6021dec8bf10d6 0x2dec13a41818b36 0x31ec68b8629188e 0x13c0c0803503da) (w 0x17ea01ac599028e 0x4f466f404f8306 0x2ec1f48266828f 0x346c1c04181841a)) (q (w 0x6044d4866a87d3 0x117622884668303 0x19b2234cc0117fd 0x19aa24dc0e101ba) (w 0x27ba2b1c0e101ba 0x111c221839b0892 0x181e1d08c328b6b 0x2342310c0bb130d))) (q (q (w 0xe84042463f80aa 0x190641782fe810b 0x11aa0a3c1eb028d 0xdec17a82fb06da) (w 0xbe4320466d9066 0x7ac09e81d28c83 0x2ba40d58c708ce3 0xbf417b876c8cf7)) (q (w 0x269c4c3835c8d1f 0x18ac5658bd88d63 0x1ace57b837a8c57 0x182a366c9651c01) (w 0x7ec097460b8746 0x19dc18b8a2a825f 0x19de002835315be 0x11a2371c0e312a9))))))) (q (q (q (q (q (q (w 0x3a4505446980e2 0x37c5bf40e9801a 0xbe41b68b248e03 0x1db42498b7485f3) (w 0x1b5430482908927 0x1c361da8b008e17 0x138a26bc4d70b6d 0x7bc2fd470f93d6)) (q (w 0x20046a585be8e67 0x1db661281008ebb 0x2f1a3cccac50fbd 0x1e965448199023a) (w 0x2d123d3c18b1759 0x356c2f747dd8b12 0x143c6134805831a 0x202e00d88e89013))) (q (q (w 0x224a3d7c7af08dd 0xac4503480f9a02 0x2fba408c01b01b2 0x4d431a48278182) (w 0x1ebc44546358036 0x11aa3d7c01b109a 0x4c4128482f86de 0x6c6c3427184e2)) (q (w 0xea61d4888c9067 0x6c4398c970ce9 0x21de17a8b6a907f 0x225642685eb10b5) (w 0x233e5f085eb19e9 0x222a468c1f103de 0x273c0bd89210bd6 0x21ca46fc01b050e)))) (q (q (q (w 0x19d2471c8810bd6 0x9a460a46758036 0x1ce409a872691cf 0x82c0c1879c91d3) (w 0xcca475c2a30542 0x179c42e49139246 0xea44494929909a 0x25460c5810c927f)) (q (w 0x1fea147c1db051d 0x224a4c5c8ad026a 0x236a25dcd910976 0x6c38b48db8416) (w 0x19e600d86788e2f 0x1bea399c1f10e65 0x143c5ed4997870e 0x9e013885a933f))) (q (q (w 0xfba472c01b11c9 0x6c23c43ef8036 0x10ce00d843288f3 0x10ba218c01b0861) (w 0x6c1fa442f8036 0xfde00d83f687eb 0x10d21f8c01b07e1 0x6c1bb44358036)) (q (w 0x199e00d866686ef 0x25b24b3c01b12cd 0x6c32e496d8036 0x178600d85e08cbb) (w 0x246238ac01b0e29 0x6c38c49198036 0x1ef600d87bc8e33 0xeba4b0c01b12c1))))) (q (q (q (q (w 0x6c36843af8036 0xc2600d83088da3 0x28e24d2c01b1825 0x6c31d49a78036) (w 0x23e600d88f88c77 0x23f2316c01b0c59 0x6c48f48fd8036 0x26e600d89ce923f)) (q (w 0x682487c01b121d 0x6c50341a18036 0x275e00d8d78939f 0x13824ecc01b1b11) (w 0x6c1ba44e18036 0x55e00d815686eb 0x303a4edc01b17a9 0x6c4bc49dd8036))) (q (q (w 0x186e00d861a92f3 0x37324f6c01b1b81 0x6c6d549ef8036 0xe4e00d839293eb) (w 0x240a012c01b0049 0x6c6fe49038036 0x98e00d8262940f 0x30fa1cbc01b072d)) (q (w 0x6c2864a0b8036 0x96600d82588a1b 0x23ba47dc01b11f5 0x6c14448ef8036) (w 0x137600d84dc8513 0x24d201ac01b0069 0x6c2da49358036 0x6e00d89408b6b)))) (q (q (q (w 0x179c45e808b1189 0x1a4c1fa49418bda 0x1c7638e83ee944b 0x1f0e2ee87c307e1) (w 0xfd2408c4531021 0x1774059813512fa 0x273e06c89ce92fb 0x204a51cc30307ed)) (q (w 0x53a525c7850562 0x18c4be402b8056 0x250c31d497d8606 0xa0c1408c469287) (w 0x74c5e581d494bb 0x345c0e0853494ff 0x2d12547c5b3168a 0x2a9e65182bd0502))) (q (q (w 0x2a9c1408993009d 0x13e65182bd197a 0x223a553c183036d 0x10643374ac38902) (w 0x32ac4474ac5882a 0x289c0d9871095d7 0x2bf60708b9c95ef 0x348a585c80b0e11)) (q (w 0x5ec4b04b13801a 0x2c8e1958648962b 0x25062f589411185 0x43a593c0e50885) (w 0x31d2595c0931692 0x2eca599c0e7012a 0x2c440074b4b8602 0x10ba5b4c18b0ea6)))))) (q (q (q (q (q (w 0xfd25b5c68d136a 0x17742058a0b1306 0x2dc607e890a9307 0xe024e2c1491389) (w 0x144c5044b7f81fa 0xe8433c4b8589ea 0x2e761d084348cf3 0x2fb21adc36b06b5)) (q (w 0x65a004c00f0012 0x6a431f835f1a9e 0x6545f98198801f 0x65c4ba8d1e974b) (w 0xbfc5138a00976b 0x31ac5a244cf899e 0x289e37f84f49403 0x2c725cec3371739))) (q (q (w 0x11f44474bc78126 0x2f560ec83ae9797 0x17c03080ad14e1 0x2d7c0e1843d0dea) (w 0x1b3c1e5897b12e6 0x151427486d10daa 0x1a8423740ad8742 0x65c02a80e88da3)) (q (w 0x4d40ff808e81d3 0x1c14617408f8bba 0x7fc3e14b5f8aba 0x2abe55783ee8f87) (w 0x11ba5ecc1ff04a5 0x143c35b4bed8892 0x11c0974bf38a32 0x1045384047810e)))) (q (q (q (w 0x23dc3628154810f 0xb7419d86ef0c46 0x151424585a50652 0xc0c5488aaf00ee) (w 0x5400b407788fa 0x3a40ca40178022 0x4be04b810081d3 0xfda0aac3a10861)) (q (w 0x238438041958742 0xdfc1af832985fe 0x79c62b433b822e 0x151634983f68917) (w 0x10c22d2cb0b0b81 0x303438a46238892 0x180630087188ddf 0x1db2380c6ad1231))) (q (q (w 0x31523b6c19712ea 0x2a460c182bb03ca 0x2c2e15c82bb131d 0x74a606cb070e31) (w 0x1c62015c1d50056 0xc343244c0f91ee 0x305604d82169827 0x307650081af18b5)) (q (w 0x15da60fc4510865 0x1672611c1230af6 0x17ac4304c2f8b3e 0x24dc1048c60986b) (w 0x31545e78b0a986f 0x30fe00e88251b36 0x23fa626c0dd0095 0x27140eb48ff9016))))) (q (q (q (q (w 0x368c15080fd01f6 0x366c6b0898f1616 0x21ac00e8c3f0306 0x7b46c64c3f9b32) (w 0x30be61f8c2e98af 0x2a8c52e8b0b05b1 0x315c0f688650306 0x21ac00e8c2f10de)) (q (w 0x14ca617cc3f1b32 0x2dcc2434c3f8952 0x315e5158d9910d6 0x16fc14f89fb0e11) (w 0x27ee23d84fb09da 0x21aa630c2730cb9 0x30fe5158d99187e 0x27ec635c91513c5))) (q (q (w 0x162c4378d310bc6 0x121c515886d09da 0x30fc00e8c5710e2 0x34c42f185a493f7) (w 0x2ddc2c584fb10de 0x744fd82a71616 0x36644358c2f0f72 0x169662b88711456)) (q (w 0x70a116c22d10cd 0x5c44fdc1db1b66 0x36644358ae916f6 0x30bc3e785a50f72) (w 0xa04285886e987f 0x263c58582d904d2 0xb646988a9a8a17 0x142c268816d10de)))) (q (q (q (w 0x14e4285c871096e 0x1be44fd853709f6 0x17844bd880b0e12 0x21ac00e81710312) (w 0x17844bd8c3f1b32 0x212461787cf0f72 0x13ec298850a8313 0x7144bc822c8a17)) (q (w 0x76c6d983770602 0x13d419b850b0a72 0x30fc0c48c4109f2 0x1be4384897b0d06) (w 0x7440585e11232 0x1ee46cc886b0fda 0x30bc3e788490b4a 0xe9448a885e8313))) (q (q (w 0x162c100886f1422 0x4b4099886714a6 0x18c10e81c512f2 0x1cc44c78b0b02e2) (w 0x76c0f781f113f6 0x1fb44118863003a 0x25ec4368d9910d6 0x1ee438b8a0d0bc2)) (q (w 0x2d12116cc2f0f9e 0x142c09181b5035e 0x21c411685390a6e 0x1be44348d9910d6) (w 0x1ee40c4880b0e12 0x8b600e8c2f1092 0x28040b68cbb0509 0x109c04585391946)))))))) (q (q (q (q (q (q (q (w 0x11bc42f43a5857a 0xcfc06880e50892 0x263c0b886e7066a 0x109c1d281f113f6) (w 0x3664435801d045a 0x1a842f0897b10d2 0x21243dc81891232 0x1e5a0c4cc2f0f9e)) (q (w 0x25d4151822d97a6 0x7c4585837f15b2 0x624617801d16ea 0x21ac29c85330366) (w 0xe023cbc4db1b32 0xcd20e6c4b5039a 0xc5c375800f045a 0x263c2ce81cd061a))) (q (q (w 0x20940f8808b057a 0x7429c81b30b4a 0x366443585330a32 0x8b60c484db0f2e) (w 0x217c4f180d10865 0xdfc57082a3066e 0x25e40df805d02e2 0x2c2c2c58867026a)) (q (w 0x6243e787ed03e2 0x24c400e853903b6 0x17844bd8d9910d6 0x8b443489190d42) (w 0x30da3cbcc2f0f72 0x2d942ce81cd062e 0x170415381f1131e 0x1c243cb886f1a62)))) (q (q (q (w 0x21a4498880b10e2 0x30bc3dc801d045a 0x6cc27d81890b4a 0x366443585390a66) (w 0x1ee469888fe8313 0x132443784b7185e 0x133458582d904d2 0x746cc886b0312)) (q (w 0x8b428783a4845b 0x3664435801d0a6e 0x29242d4422d985e 0xe96437880b0df2) (w 0xe942af884f1a61 0x1fb400e822d0a62 0x21bc25b8c2f0f72 0x366443581890992))) (q (q (w 0x21a46078bb0845b 0xa3c57443a590da 0x144c28544cd96f6 0x14dc14784f48a17) (w 0x1c244bd84cd0a16 0xe9440585e10df2 0x12dc1168867026a 0x21ac3f6801d0312)) (q (w 0x30bc3e787b91b32 0x179c43041898b4a 0x22c61a886e845b 0x3664435822d10e2) (w 0xaf44bf41898312 0x3664435801d131e 0x36646dd886a851f 0x2d7c2418438874b))))) (q (q (q (q (w 0xcfc028850f032e 0x15e45b682bf109e 0xaf41d2828f0416 0x366443588250116) (w 0x1802147c01d0312 0x2f3415043a58682 0x21846698a0a8873 0x13443bd880b0d4a)) (q (w 0xa3c438822d1616 0x120e00e8d9910d6 0x1ee45858d9319c1 0x2992241c01d0906) (w 0x5b452e818d0b22 0x7b44d6848b18aa 0x21ac43288250f72 0xa3c00e81891b32))) (q (q (w 0x2b4c505448b8906 0x2184669877b099b 0x8b416c826910de 0x120c25b828f10e2) (w 0x142c2c481888a17 0x144e09a89dc8a17 0x82c14f81711af6 0x6243f681ef131e)) (q (w 0x21ac1478871045a 0x122c241801d1b32 0x120e285816b03b6 0x142c24181ed075d) (w 0x120e6cc886b0916 0xa7c0b8851314c5 0x7bc585898f0416 0x62429e87ed03e2)))) (q (q (q (w 0x21ac1478871045a 0x1ee40ed801d1b32 0x17ca00ecd9b0f9e 0x7600e84831b32) (w 0x1fc44c084591269 0x1dc43fe88010ffe 0xdac53a4189937a 0xd8c1a4422d863a)) (q (w 0x11ac275831c851f 0x1bfc24882e90d5e 0x35540c4431d890a 0xa9c15e82d317a2) (w 0x10ec2af82a1169a 0x20042c58d4a8693 0x320408e892f029e 0x157c07b81991512))) (q (q (w 0x3dc595834881ef 0x1fd43588071098a 0x1541ae843b0fd2 0x14dc5c440f786d6) (w 0x65c0d781a90e4e 0x3de02a87f101ee 0x62615382bd0311 0x242c5c9802f17dd)) (q (w 0xd262778536805f 0x1a2c1fa83031729 0xcfc22484790d4a 0x16242a887f71382) (w 0x102c01880a90b22 0x745f780290fe2 0x1fa415e82a1104e 0x368c20f435d8e9a)))))) (q (q (q (q (q (w 0x36c2241c1230eda 0x1744241802f0a1e 0x298410b8be51946 0xcd43f4835d104e) (w 0xd7615e82a10126 0x2f241ae80551731 0xaf419a82a10126 0xd763f8872701fe)) (q (w 0x6440fa80590ff1 0x29ec15382a30542 0x17e43fb87ff1a96 0xf742cb85930b1a) (w 0x2ecc63a4059984a 0x2af2241c1230eda 0xe6c223848306a6 0x7423383f10fde))) (q (q (w 0x24c10b88271792 0x1a2c39380a90fd2 0x1c4c353898500b2 0x1d345e28a0b0d4a) (w 0x1dc43f884590bce 0x1663fe835d1002 0x2aec3f58adf01ed 0xe6c1808303088e)) (q (w 0xfc41fa87f70fde 0x1ffc522858b08ce 0xa8415389350b86 0x116407f80a900b2) (w 0x1a9c4c286a50d16 0x179c3a68bc51416 0x20043fe87710fe2 0x2f1c151405986ba)))) (q (q (q (w 0x2e5202cc059054a 0x1fdc1fa83030602 0x16429e85910bf2 0x179c50586a50d16) (w 0x3fc054835d1002 0x1d343f88bc50ee2 0x3de045880080b3 0xe642f389c10ff6)) (q (w 0x261a1aecbc508f2 0x261a241cbc100b2 0x242c075848b9692 0x2efc0388ae100e2) (w 0x145df8a8881d7 0x124a262c0eb00e2 0x13f43fe87fb0b12 0x2c1c27484e708fa))) (q (q (w 0x314421988010d3e 0x8b41b683370baa 0x5c414c800f06fe 0xcc3fb83a703ae) (w 0x339c3b88315062e 0x131407287ef1766 0x122c06880eb0ff2 0x3e03887e9000a)) (q (w 0x1c45d684b303b1 0x3ac02a87a481d7 0x120c038838106fe 0x3ac5d943a7801e) (w 0x36460f40eb801e 0x20041538a8c8917 0x1dc42288811139e 0x120c3f287f10fde))))) (q (q (q (q (w 0xcdc570800f02e2 0x1c41bf84ef069e 0x2462007c3a701d6 0xe9e18180eb944a) (w 0x1faa241c3b918e9 0x3e3f8800f171a 0x1a92249c0590201 0x247a259c47916aa)) (q (w 0xe544c844c58ac2 0x8d40c044eb871e 0x8d60a2813d1672 0xa92285c1450ac5) (w 0x6ac285826184c2 0x9540c04235846a 0x8d40a28183053a 0xa740e781008303))) (q (q (w 0x4f444e81811a82 0x4f60a28563046a 0x17740a2c58f0069 0x73e4df80348303) (w 0xd9406d42358b1e 0x14241d08b6a81b7 0xd9660684e884ab 0x142e57e8191163d)) (q (w 0x32940ed81711319 0x2c1c38a8ca109ce 0x10cc34f89b50dca 0x26f444683a913c6) (w 0xdb451e846b1126 0x27241af836105ea 0xcdc44380d100a6 0x22242c488910b2a)))) (q (q (q (w 0x14e44588730b22 0x2ecc08080311a39 0x16542c88ca500e2 0x33c27345a58b26) (w 0x1c643848b070b8a 0xea44f185a51016 0x28f42358893137a 0xd8417a836b06da)) (q (w 0x162419b888706be 0x33e029888b0b22 0x312a1b0c96d0eb5 0x7d41b08ca505aa) (w 0xa8c19a82a5137a 0x224402980cf00aa 0x21842ca87f10b12 0x18bc22040538b26))) (q (q (w 0x16242a8854f0542 0x6d42e68522819f 0x26f449f86008a47 0x6bc4978537194a) (w 0x16240b881a90306 0x154448a888b0b2a 0x14c35e8053066e 0x10142068d828a9f)) (q (w 0x17442af88fd0b52 0x2c1c273893f09fe 0x234c40587190df2 0x6bc29b888d137e) (w 0x6740b881ab0352 0x224444287ab1056 0x21842ca87f10b12 0x8c2c888890b26))))))) (w 0x4059116 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,68915929865478614002499726),(7,12215246902),(9,1026919682631073939),(11,13087326224),(13,38689205310399632647012426),(14,14362787926),(15,1085489020795371696),(16,9003105606939358675099),(17,516155),(18,100613904670767),(19,9298276038911934242894),(21,8486322025807343861928),(22,52782397054999),(23,581890458266250536892253716618),(26,16644497536),(29,56826413437437136883367999),(33,129206173704365),(35,156547004622504095305528774521976065941531),(36,247610677356250354299502420008),(37,7158129430352400441490),(39,76473745659147929032982703),(41,8966171581996038840416),(43,16616688715103144019930474951534026758),(44,842273196212412470),(58,287236849716500806075570118703),(59,175604977469897564060945623318035337723983),(64,11585037196439035723823),(66,111829881547431942942285874),(67,117570471080877648846643206),(68,12618662935181008764995),(69,16980582641),(71,21436154476303134535663187721095340074),(72,103366643605651),(76,8633913992795529773222),(79,29319845722928921511976982),(80,100067235586064),(81,8486321992267675230262),(86,1246948550023716741886526505845057516832927918636235828171181989765137),(92,1139543212647915689),(103,1103515514066919578),(109,307042983687451524422865059874),(116,73148646149317538956542123),(117,4722762847470307754006),(123,1121528810581229622),(131,2028404386284037923462673126735878),(132,29922832695026112912244742),(133,284758853980834193189330411567),(134,873792345753075846),(135,873796743799586950),(136,124804368777350),(137,13872496542762679066649),(138,14905419600110310195234),(139,873791246241448070),(140,873793445264703622),(141,873797843311214726),(148,107214464712872),(151,98416358219918),(155,1139544860774793404),(157,70729023460506727251017897),(158,72542449083416268139315312),(162,1499264),(163,1085468127255666827),(165,819750800968704134),(166,9150283194377475915866),(167,1035927981128999046),(168,1035927981531652230),(170,12765664863547799822362),(171,38689869460746876731506730),(173,3416427),(174,113809252540462),(177,1058466323049865370),(183,9298244509316966383788),(185,1135024762164027481),(190,3416435),(192,1499199),(196,74962330004112920911724598),(201,8707921672960638042284),(202,12618090910408099020822),(203,1053937981860438154),(204,1053944578930204810),(205,282280555275775397087943393298),(208,576493741612089370),(209,106394770402106482864431191),(210,76170370235846239772459062),(211,517250467903347459517702984790224400875586),(221,986406529451647123),(222,7464813135786118542237998321754159),(224,1067478468093370536),(230,70126220951337874474057905),(231,16644964535),(241,1080990361251618863),(251,15385107038258567241778),(257,11142585555746354970638),(259,6789226077373867409555),(263,9335079424828491792552),(265,851282596369686674),(266,1089973376620331187),(267,1089971177462849682),(268,1089973376486105234),(269,1089973376620322962),(276,32040223946947669726396443),(278,579425459774628592790361669826),(282,1966263),(298,34760011924706101771714630),(299,284758551601751309691830812694),(300,103915527143470),(302,2973999),(303,16107782286),(304,842273747042099354),(305,76171477310773160978137148),(310,138554572243041),(312,93696215596104448922165270),(314,8633913996643820470441),(315,70730757467960454830981289),(316,131953073061937),(319,38689205305894383349358621),(324,188030850195478),(325,108202661326189092844003375),(326,1414163272303001642),(327,1486237360290619402),(328,1414163272302936090),(329,1414162721943142426),(341,11585118260682304167978),(345,1414224295265525810),(351,1139513522210095258),(356,8744810635517526139046),(357,36574286124867378768969753),(359,1414234198319259698),(360,163354646046384696539016463816118745096239),(373,1427404240209083502869363181046295735891935266),(374,14794739153262386675778),(380,8929291605748087439565),(387,1121528813870096557),(388,846849518089030855946956030024),(391,113812943519879),(392,9150688575525389566132),(393,968387731553378443),(396,4665484109443757495728421985124487),(397,96768767647783),(398,1085493969268891848),(401,891425031574052344718489354278),(404,76472970792323388859236499),(407,569517102945257209550647640198),(408,503677392283632035385616142014243649503270),(409,8633918497494601515146),(410,139100771664026),(412,2028466290842674116885172300431366),(413,344404639867768392285658914938061864386694),(415,139104597278907),(417,139104597278893),(420,1085496716437094571),(421,12175328513094859710491),(424,76171255918323485374070989),(427,1053939631262097546),(428,3187019),(429,995415378242396298),(430,106392187177829942664830993),(431,1053962173263995018),(432,38690090772127368446664754),(434,4722848421910810181674),(441,13208337187768711635019),(442,4722848401019082522671),(443,1504245711217672206),(446,13893132430),(454,123617129618052973334986786),(456,1089975026223218802),(457,174245177351909006016041879820547385737278),(459,846820508149126327687409426454),(463,8855468578662843220065),(466,38689611206323248063561770),(467,38689426653311919024750614),(468,1080992561818869856),(469,12470512453668838203410),(471,11677450286),(473,1094495120404078731),(477,981902380739747986),(478,1117024663345430617),(479,133055739748507),(483,14429921343),(484,4237315833064303522959802078134545244209348674),(486,120411087610010),(495,11437733460926311882774),(497,14020088508102268911676),(499,3449191),(500,579425459663930110096941596806),(502,132506990731465),(503,1540279456911474758),(504,1540279456911474710),(505,120410952851598),(506,1540279456911376406),(507,1540278906820018198),(514,73450877397031968655884347),(527,9335151511563211866289),(528,138552290320477),(529,9335169526511544508630),(530,16644776150),(531,139104463233197),(534,76171182140359338062487722),(535,1558296054712647754),(536,1558296054712647706),(537,1558296054712582170),(538,1558295504352788506),(540,8633923006042299809964),(542,12618090910408166268950),(543,120960977551507),(557,1035947767908229147),(558,316947410253449497213042663446),(563,316947410253454002462005059606),(564,932341339932147846),(565,9150670557827942875336),(566,36574286196933771584536624),(567,12765628834750780792858),(568,316947410622438421332469669935),(569,153521189446297461233054695446),(572,1585337444088905816),(575,133048558166095),(576,133054732320865),(577,73450877604216796861325450),(578,1859799),(579,16242262243),(581,12765583798203610259485),(585,842273196212338742),(589,102814740168732),(597,113809588076679),(598,1049465718582927530),(599,1049448126799470726),(601,512545866133563138642522341463),(605,16913399937),(606,2454431560583041301546289728946210),(608,2535600816102142132265419658395682),(610,38690238458685345057439806),(611,549957784193497929607120731413282958934050),(614,316950433453500801067063377949),(615,5050916749743495842771508758438082),(618,9187577545777181294761),(619,616567892894588971334980010152),(620,1117020816129196200),(622,8458081755156015649691427482067026),(624,63145347830456800377835441619514777626),(629,14315123814493300736017),(640,828762948696850575),(644,12618090910408166268998),(645,73148682898672904771354763),(646,106394770402113085168943201),(649,38689426536200734446575658),(655,1135039063399416012),(656,1080994218401956012),(657,130307833176253),(658,1135039063399170220),(663,1914089222441812010),(674,1932092074401251350),(679,73450877532149309433552992),(682,7584096280),(683,16106922008),(689,1080966725309087856),(691,2842935),(693,14020088512500382261301),(694,1094495119531794579),(695,13724936101522781667380),(696,921139219441970303187357696050),(699,9335151511563211866284),(704,29319808829433625991946266),(705,1117027414004367540),(706,134706416558269),(707,1135043461982617780),(725,309521584070549423609587621913),(730,542278793643060787966204633110),(741,1032508187134746197703323435050),(749,930969599781064652067789275161),(751,12987052816778924646425),(752,28992077886),(759,1058448728581857422),(760,132503769112745),(762,7505387898412236316570225952514146),(763,14315123789751604543522),(765,1026919682631098536),(766,15089733908562725388294),(767,15089887040847405711394),(769,113813011087535),(770,14698438810),(771,104576326584701574281912349),(772,3547451),(773,19109680895795185690677187267669344262),(774,3514641),(775,626468692683038006252437831874),(776,11437499272096421175318),(777,3936217655110472940055403155513522409217073162),(778,3449113),(779,3514649),(780,626471413208682846405227020459),(781,576493741612023834),(782,3416349),(783,14499591230488700059682),(784,932345739924947091),(785,1558366973212639258),(786,3187015),(787,139104395591853),(788,139100503318704),(789,9335169526511544533203),(790,4722888963654916128830),(794,38689426536200734379425806),(796,102815948423322),(797,12765561280206010277917),(798,1080981565830078553),(799,13892935819),(800,626472622171585122908172255426),(801,76473450479740094625972418),(802,990912329109119178),(804,129207314800838),(807,3547447),(808,1089970077414260850),(809,120409074057386),(810,120410617782426),(814,4722911482202137542712),(815,3350845),(816,130305953980587),(817,1035908187906162790),(818,14942313105852063088706),(819,4612231017210124419128),(820,1089951383434608754),(821,1080944184179867760),(822,74962293200719308108980422),(823,15052993570294320398402),(824,1085468127255675049),(825,76171182131326297667141807),(826,576514084792107070),(827,599234011486632664189098901639),(828,38689869393186286123597850),(829,76473450479738993235148974),(832,3481935),(833,3514703),(834,38689574245281106435366974),(836,1053922586415644778),(837,3383639),(839,76171477306278366437613771),(841,3514711),(844,3383643),(845,4612122917624525439038),(848,3514715),(849,125903880405126),(853,119853277749264),(854,3514721),(855,15705358563),(857,1085497266461556937),(858,136354006147272),(859,8634067138824709456076),(860,2974055),(861,76473708765672976156090523),(862,120409141239986),(865,1860050425496748082),(867,7505115550093248009750285254524978),(868,13318999609771288756258),(869,8633913996085943459883),(870,581900130890490747562029564038),(872,15827788350986566361114),(875,123314123386407213708361757),(876,116009685147786),(877,1693423836756484184),(878,1117020814585495727),(880,264937908971150434294726705166),(881,120410416005259),(882,3481969),(883,134702725243050),(884,139104060145781),(885,5132063721132262569601880192155829),(886,13356005721448725102666),(887,4722888963653842223154),(893,1080963977804906559),(894,16175136817),(895,2040035),(896,23690477630),(898,1859767),(899,563003285842886718),(901,1634839654044090394),(902,990912328974688403),(903,1860046026913366090),(904,136905372786864),(906,27918336062),(907,28186771518),(908,28455206974),(909,316947410474810426097557692478),(910,31435871780660690543067206),(913,122408203798455938494070850),(918,5111746641952664164749667373408270),(919,599219200853962210131911557266),(921,1085492866602901675),(932,12765709902292852490266),(937,96218677321870),(939,6510207004),(942,7707939646129764452722697076178998),(955,11585118278274758623261),(961,98967590600732),(969,896376796195283413657660768326),(972,9298248979925070422062),(973,38689205310399632647012378),(974,1026919683100868776),(975,16175169725),(976,13355960682153647882282),(977,1103507265045233832),(979,69520134529876093897367686),(980,1139539913509396685),(982,626472622208523650349258932396),(983,579418202788067001072802578458),(984,1053945129424298158),(986,1053958323832209555),(988,963870387493060671),(990,38690090862199362336251929),(992,1035948325181448397),(993,2616715591679679256470698315931670),(997,1974501),(1006,9187325328253854843050),(1026,76171182131347188388061326),(1028,76473450479738995181469900),(1029,27717009470),(1031,16913121404),(1044,16107814990),(1047,74962293182703810289180872),(1049,27717009467),(1055,9150566915653623300158),(1063,139104597409979),(1065,8486430115490425069607),(1083,14832845001),(1098,136353267327054),(1100,846779546028318867),(1108,76171477310752275358351477),(1124,95665095704625),(1125,136355549659256),(1126,4908922549542187436908397598212143),(1127,1116991675178483841),(1128,1117025210820075649),(1129,1117019159009239136),(1130,136354877718617),(1131,1139547611231781052),(1132,136355548889177),(1133,1094478076094881819),(1134,3449209),(1135,9150638998538911440939),(1136,9335079443522806939842),(1137,136354072633434),(1138,38690090862204860565749816),(1139,132503701921849),(1140,1035927973007777808),(1141,73450656103665879947215002),(1142,1035925232752582790),(1143,4722929486155286560797),(1144,76472970792326687528386754),(1145,131956831207521),(1146,131953609941046),(1147,3481959),(1148,38689869460746876463071270),(1149,4722911475605067776056),(1151,4722911482203211284536),(1152,3088695),(1153,38690090848697359949873208),(1154,13893189703),(1155,127008023109834),(1156,34760011924705551143452694),(1157,1058448728514674830),(1158,91277699689437103546294314),(1159,4612231017210392854588),(1160,136347495833697),(1161,601709588411321238805166506118),(1162,120409141239978),(1163,1080983764853334109),(1164,28723642430),(1165,113813010046991),(1166,13892698183),(1167,4722929496601989447742),(1168,9150639005139001606187),(1169,8965991420966902775942),(1170,828762948898177171),(1171,9335151511563212128460),(1172,138552290582606),(1173,316949223900415307494430392345),(1174,1062978716488294539),(1175,139104596893867),(1176,139104396075240),(1177,1139543212648317130),(1178,316950433453550340663233151036),(1179,963850593868234838),(1180,8412566580757278351528),(1181,1035941725963935914),(1182,3449143),(1183,1135039063197065312),(1184,133049564938337),(1185,11621863147636018077725),(1186,3416379),(1187,1117005965338992655),(1188,1134987379708313724),(1189,80273610948704),(1190,837749804301860922),(1191,127007486189710),(1192,7158178969948368552070),(1193,13892698187),(1194,113809789468811),(1195,3481903),(1196,657604169670852686),(1197,65977879126102),(1198,11811659833),(1199,78621524475950),(1200,576493191252230170),(1201,262474119589653374185372729350),(1202,14765744323),(1203,4722645736836559159318),(1204,1089937637928304702),(1205,3383607),(1206,38690090731581227435180057),(1207,132503769055401),(1208,16980418780),(1209,3449175),(1211,819735405792378934),(1212,4722830383871055749134),(1213,3547439),(1214,21435890738124688538264389997746659345),(1215,16174776489),(1217,309514329482519478918208233494),(1218,3416445),(1219,113811198787734),(1220,11585073225236054728730),(1221,8855473083357954695207),(1222,113811266068650),(1224,14315123807345938333762),(1225,16980418748),(1226,1135006073687965820),(1227,8855256906176788029503),(1228,102816686686381),(1229,139100771729562),(1230,120409073827982),(1231,139104396075183),(1232,133602340700206),(1233,102814740168794),(1234,4612208489316382900253),(1235,38689020838445948128845853),(1236,102816082477195),(1237,986383986308145207),(1238,132503769120943),(1239,2580791),(1240,18136064257745605194104854),(1241,13208413754460270772294),(1242,3416411),(1243,2842967),(1244,12483674158),(1245,127008023109774),(1246,16913465473),(1247,16644964481),(1248,136351656714294),(1249,810743601982406702),(1250,8523238031402606968974),(1251,1035945575462789254),(1252,128657693171867),(1253,132502896615590),(1254,13208413754460270542886),(1255,27808651491857247890653213),(1256,927821796849270862),(1257,1053905541636317280),(1258,136354877939814),(1259,233104854622267),(1260,4612194984015730008106),(1261,563003285909995582),(1262,4722645732437975711782),(1263,76473450448188506404946088),(1264,118209177911342),(1265,16913219677),(1266,8892371093803075444872),(1267,1135027516312469658),(1268,113643749973274493660627000),(1269,3383659),(1270,12987624833857400610908),(1271,106394770402106482864431195),(1272,127007485706375),(1273,16174678121),(1274,4722884429816101527578),(1275,16107552814),(1276,131957099675745),(1278,136351858475181),(1279,76472970630178407433207976),(1280,8929070911222122463402),(1281,6936669389285767962675),(1282,9335169527061367455961),(1283,38690238436166247341850686),(1284,76171182131347188388020378),(1285,12987084357369814777885),(1286,3449203),(1287,319423290368873197568212156442),(1288,13651153631026661179442),(1289,96217066496016),(1290,128105722544297),(1291,1062977067220336736),(1292,284744949599716521441556217878),(1293,16174678125),(1294,132506990280809),(1295,132506721296433),(1296,132503567728809),(1297,118211392684167),(1299,136905037275306),(1300,8053997654),(1301,16242229475),(1302,1139544311153000629),(1303,118761685803158),(1304,13651108582383788974135),(1305,1695939),(1306,1117027414004408500),(1307,8486484158686758821927),(1308,12618036865013211848726),(1309,139102985822269),(1310,139104060407995),(1311,1058466323385409690),(1312,8053850166),(1313,68915671597550781978534031),(1314,16710811702),(1315,16913227971),(1317,1035930177266040893),(1318,1053943479552794762),(1319,14698537099),(1320,102816753819802),(1321,2170465435547780508135207559380998),(1322,71032730812578761746538634),(1323,113808983547975),(1324,120960976576539),(1325,103366375415984),(1326,9187505471139035340972),(1327,16175136943),(1328,73146948904731627220058258),(1329,7651246166),(1330,623996742093032377854448730280),(1331,623996742093032377855052742828),(1332,2535600816706752625042968336105510),(1333,153521491862228812826698629134),(1334,129207784136843),(1335,284758551638698843234070356047),(1336,14351864145614343323654),(1337,981864992377716829),(1339,16175161517),(1340,118209245298823),(1342,103367400792108542938767439),(1343,8597218666330316988586),(1344,2028404384168011861222355525255174),(1345,1139531116543705242),(1346,15347970318344586051598),(1347,9298240006267967611082),(1348,8633913992245169733770),(1349,91277847263391892178780174),(1351,41377130308673515597364319624701018280),(1352,106665178685613),(1353,284758551601733291994249576486),(1354,136345884762167),(1355,136351656443961),(1356,12617908281),(1358,118211393175753),(1359,1053962173397336139),(1360,12616933425),(1361,136905372336297),(1362,12618009843415447429145),(1363,71333560175304735186067596),(1364,102816686645419),(1365,316947410253454002462005059610),(1366,1135039609732268201),(1367,35063091961362347096424518),(1368,886437912402681890776988180527),(1369,108202698242195238399959087),(1370,2974039),(1371,129207314800775),(1372,7158142929604531273862),(1373,120960977617083),(1374,927841585306451985),(1375,68725919686715),(1376,1094478076094881946),(1377,16242032754),(1378,123314123386405014953541657),(1379,7600842269375960531078),(1380,1085496718383251629),(1381,1139543212648267957),(1382,14430101639),(1383,968387732895555719),(1384,10335928343),(1386,62266837853094002950226054),(1387,13893189807),(1389,9335169527061703000269),(1390,13208332681418425950255),(1391,1058466322848465038),(1392,129207314800782),(1393,1062978719844114637),(1394,118205889552480),(1395,262473514573395310948597170186),(1396,1139543212648317098),(1397,16241279089),(1398,136355885252787),(1399,7708246653139680928347438711537752),(1400,136347495702607),(1401,139102986346675),(1402,16712081577),(1403,136905372786861),(1404,7627107077052457967525339046019156),(1405,12214738998),(1406,129205167079563),(1407,139100838338653),(1408,990912328639144083),(1409,1058470170803527855),(1410,626466576730762746629197480078),(1411,3481963),(1412,1418692713071067178),(1414,139104060407989),(1415,130303873360014),(1416,842269349196808334),(1417,873795096478441611),(1418,4722848400468722704410),(1419,916177787583101432530488442964),(1420,8633913992245169840270),(1421,1085496717980950733),(1422,1089975025887764626),(1424,8929066404872709161106),(1425,1058466323519627465),(1426,8929215044004330766538),(1427,120960977551547),(1428,70729097265498520244568235),(1430,129205167038618),(1431,132502963200105),(1432,132498466873393),(1433,70730241049204429214081162),(1434,599233709292125307270466224332),(1435,11677589550),(1436,1080962878159519856),(1437,100063142223926),(1438,132506923630797),(1439,1085496717980852429),(1440,626472622208523650349258932401),(1441,1139547609687875765),(1442,8929070911221921120426),(1443,1139544312226742453),(1444,113811198763143),(1445,13892968519),(1446,986406528444915883),(1447,9335169527061702738093),(1448,102816686669997),(1449,13892149319),(1451,1035947225669820618),(1452,1058466323519676623),(1453,8929215044004330725581),(1454,1026919682966642856),(1455,614092012926716688527108096178),(1456,139104597401773),(1457,8670987648569691291822),(1459,1080977172481187894),(1460,68915671611061580860604555),(1461,1544785255830536266),(1462,139100771729578),(1463,767558189680284468151704805398),(1464,1058448728514674843),(1465,1139543212648358115),(1466,1135039612953886923),(1467,132506990731433),(1468,1094477525197996179),(1469,139104396075184),(1470,819754099772031030),(1471,13893157019),(1472,1080959574590472209),(1473,15200693644017212915800),(1474,76170997623352613229904026),(1475,100060860170257),(1477,132502896591014),(1479,1116992769656299574),(1480,96218677297287),(1481,1058448728716075162),(1483,114852675792881974466011165),(1485,16107618358),(1486,12766061192959392145434),(1487,120410617757883),(1488,102816485294234),(1489,1094478076094660755),(1490,1053956124741828779),(1491,1058449279075868826),(1492,1049464069583937707),(1493,1040440927142142094),(1494,8486322025257252274310),(1495,896312544523829383),(1496,108203104088588605979025455),(1497,13893157039),(1498,1053956123936522411),(1499,12214460470),(1500,5030641767175432444328564204421298),(1501,9298240006267967209642),(1502,1094478076094881962),(1505,8670987648019868237962),(1506,819708464468508697),(1508,109413622014098),(1509,1089929940608770144),(1511,1040428282691272873),(1512,851283146125410358),(1513,103366643761299),(1514,765703205648056366),(1515,626467483757186866425871523994),(1516,93695994050526330417889302),(1517,16175169711),(1518,96218677100583),(1519,76472970792326687394119834),(1520,98967590600800),(1521,128649974784079),(1522,1103514961828012178),(1523,132506990272685),(1524,15975159617400802197518),(1525,109417084343102678267330634),(1526,12766142253354638237722),(1527,873796744135131270),(1528,113809520967819),(1529,76473450488742895968469198),(1530,16106913871),(1531,13825351776),(1532,16107815008),(1533,8929066404873044705419),(1534,136905372786863),(1535,7158124910807975280774),(1536,13893132463),(1537,118211392954503),(1538,1053944573828915243),(1539,981897975645864011),(1540,1058470171944542378),(1541,111829918476942290041921591),(1544,11437499272096421175334),(1545,1058472920723611849),(1546,1089987120515678387),(1547,119860592648282),(1548,1080932637562347579),(1549,14056995511447220715576),(1550,5132063721130307070606631761248429),(1552,120410684416142),(1553,9335174029561348718773),(1554,117659959222411),(1555,8707921672962785788108),(1556,1089992620221554834),(1557,1035927976296177703),(1558,9298244509316563935374),(1560,15503843463),(1561,12765583798204147130397),(1564,129207784546474),(1565,16107815024),(1566,16107815009),(1569,13356510176286385987626),(1570,1026919682966675598),(1571,8412526042313250930856),(1572,284755528844466903999616098330),(1573,102816149790859),(1574,7158178970498392998043),(1575,113262180704314),(1577,103366643761291),(1578,7158183480145401471146),(1580,1139547607338950827),(1581,9335169527061367193780),(1582,6457112607209724887118),(1583,873797845257437327),(1584,38690090862199910749888537),(1585,132502963724459),(1586,1035941725024346255),(1587,986399381686542483),(1588,1080994218401956011),(1589,1135010472741126237),(1590,101716571013289),(1591,76473487157030168680571050),(1592,76473450479738993033724076),(1593,981884786002575423),(1594,8634062630277010899082),(1595,113262181400639),(1596,13826023441),(1597,139104395583661),(1598,1139539913509036205),(1599,1966286),(1600,96768768532615),(1601,16106922012),(1602,138553095626845),(1603,102262165159953),(1605,58639839069350577686372486),(1606,85221144526906),(1607,4888640139938535766528438799007911),(1608,131953878376506),(1609,10334953487),(1610,136345952133148),(1611,1117012560865607769),(1613,119859250438202),(1614,11437733490063571353655),(1615,1053944579802652841),(1616,13577348635934797389872),(1617,139100771778736),(1618,100067235856447),(1620,1053910490579599466),(1622,133057014022241),(1630,1139547607473193129),(1631,132506721837225),(1633,1139544862318485692),(1635,13355929156955920621615),(1639,1116992769119412278),(1641,16644751449),(1642,9298212923638247186507),(1643,963883576465236046),(1644,128657222615129),(1645,133048558100567),(1646,139100570378413),(1647,96768768655499),(1648,128104850071694),(1649,64986920929199874894807174),(1650,118207835955342),(1651,8634058125027780444298),(1652,138552559222877),(1653,1085467577835462710),(1655,134702792351920),(1657,120406858768467),(1658,1116991675178483832),(1661,981886983415644295),(1662,1116996073896149165),(1663,138546787393615),(1664,138552290541665),(1665,13825220636),(1666,128106460790951),(1668,96768767614991),(1669,130305752514731),(1670,139103456174248),(1671,1139547057851531384),(1672,126450683093071),(1673,129207985979598),(1674,833266548055834670),(1675,16175112368),(1678,4746653365566915461932287771361414),(1680,100615649910926),(1683,1139544862251368629),(1684,103371201321300480420937750),(1685,7583948816),(1686,103372086783084842814472214),(1687,13893181575),(1689,13355924648408021327914),(1690,1139543212648267963),(1691,309521583812322014981077049369),(1692,13651113095330339184727),(1693,309521584107469920160161439769),(1695,124806650757288),(1696,8412557571359201657000),(1697,102816686661805),(1701,9150675031733708955702),(1702,136901815558313),(1704,113643749955257346237980728),(1705,8670843516337842946223),(1709,9298240006267967250602),(1710,120410617364555),(1711,16175136937),(1712,132506654736553),(1713,16175128745),(1714,127005338452137),(1715,66195846802871445708161179),(1716,1058472918575866025),(1718,13356375050707324993643),(1721,927840490828922958),(1722,4746653355894328173782950527434919),(1723,9150620988537844391975),(1726,52781860118543),(1727,792729753027199111),(1728,1058466873409659027),(1733,8892366571509669748870),(1734,8892366571509669814442),(1738,96768768688167),(1739,8855491099955487432747),(1742,963872581348958266),(1743,1139543211708489904),(1744,132506654941360),(1745,132503299317935),(1747,96768768688143),(1748,1139547611231649980),(1751,960671695881713977011655163933),(1752,131953543487662),(1754,139104395657389),(1755,1116994968679555130),(1756,1139543212648358057),(1757,16980517037),(1758,8855473044873370263623),(1759,1117005963795832910),(1763,1135043453861503065),(1764,1135043453593067613),(1765,1135020362305347662),(1767,102816686710960),(1769,1135024762163830873),(1770,1035883995898519639),(1771,981897974504611855),(1774,626472622208528154498507923630),(1776,9298212957725321977899),(1778,12281905238),(1781,139104396050605),(1784,138546787524705),(1785,1080994214576505000),(1787,71032730817082911062605962),(1798,1135043452049530969),(1799,117654254460956)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32842d486e9127d 0x1624448888d11a6 0x144a206c5911112 0x10345f387d302f6) (w 0x2a5c3f881db0366 0x1be436f85890b2a 0x222c2c888891016 0xb4128440d8046)) (q (w 0x103401587d3026a 0x1fc408e85e10c9e 0x2a5c19b84050046 0x21842c88889101a) (w 0xb62c485950b26 0x16244de8dbb137d 0x7840208106881b 0x27344ee861b060a))) (q (q (w 0x5ec09a863506ea 0xac29b87d3111a 0xf9c15381b1036a 0x8c2028717005a) (w 0x20ac0ce811d101a 0x16244488337110a 0x164c43085950fe2 0x103444585911112)) (q (w 0xb415d854e805b 0x5ec5848080805b 0x290401581ff0fa6 0x222423e859f0b1e) (w 0x128c6ca83ae8083 0x1c5c1b283e702f6 0x14dc44689bf11a6 0x8c444847d0082)))) (q (q (q (w 0x7fc01183608083 0x78416289bc83c3 0x166444888610fe2 0x2034020858b0b2e) (w 0x6c40da81ab0576 0xcdc445811d054e 0x26fa27fc02d111e 0x2242289c9bd084e)) (q (w 0x144c2cb886103c2 0x13fc5a2880d0b16 0x223c2cc87f10246 0x9a4526454f805a) (w 0xea429a84b70b52 0x1c6437c8b0709ce 0x22444458ca51016 0x251438a43a982e2))) (q (q (w 0x8c0ff8abf051a 0x15841d48aa7101a 0x6b4188892f1126 0x153c0b88055035e) (w 0x166444887f10a26 0x223c19b81230b16 0x27da1d4c4ff005a 0x24fc40681bd154e)) (q (w 0x223438c892f0046 0x224429b85130622 0x6b40d784ff0246 0x1b7c36783e7160e) (w 0x11f40b884e913d6 0x223c19b83a91112 0x12ea0dec88b005a 0x2ec41b284b70a6a))))) (q (q (q (q (w 0x1b3c1f387d3194a 0x151a2a7c47d09d2 0x7fc1b2828d0b76 0x153c553880d0046) (w 0x283436a86091126 0x153e23e84e90d9e 0x157c4e48a030a8d 0x29042a7892f0baa)) (q (w 0x28340de859f0b1e 0x6bc0d684e90d9e 0x11f427f833702e2 0xb444783a91112) (w 0x9a460841ad9116 0x13a436a82d90c9e 0x1f4c406817b026a 0x163c520802b0fba))) (q (q (w 0x11f408e81230b3e 0x174449f41bd9112 0x138c27d85370622 0x48c011871502b6) (w 0x6f4289888908fa 0x223c27f83a9035a 0x153e016888b066e 0x20342d2c0351689)) (q (w 0x6b40de85130a9e 0x223c19b81230752 0x6b627f888b005a 0x5ec49f81e7075d) (w 0x56c445836509c6 0x28420dec0230e2a 0x79e333896707c2 0x21843f88a9703fe)))) (q (q (q (w 0x11f444485970b32 0xcdc38a817d037a 0x224c2d2880d0046 0x223c0d983110ba2) (w 0x6b40d485131122 0x48c445802d09fe 0xea60f281ac837b 0x5ec274825d1219)) (q (w 0x11f401183a90fa6 0x29043ee8889101a 0x6f42cf858f0b16 0x13fc0d681db0352) (w 0x48c19b802d111e 0x15842a3402d9116 0x316c38a889302fa 0x163c0fa8a410a26))) (q (q (w 0x48c5a2829f0482 0x7bc49f41ad8a7a 0x1c542e8815b198e 0x203409185130622) (w 0x6c40d981a9035a 0xcc20dec88b0a7a 0x18cc0be893d07ce 0x7fc48681350c62)) (q (w 0x1634520888910c2 0x5ec0de859f0b16 0x76c44581ad101a 0x6b60d481b30362) (w 0xa2c18083831099 0x4d447b805d094e 0x1fc4430871912f2 0x16542c9840d1112)))))) (q (q (q (q (q (w 0xb40d6888f0b22 0x51465241ad83b6 0x2f2c44441bd8bba 0x224a198c5990b2a) (w 0x21842e88a9703ce 0x165c0ff88910622 0x2d14444880d0b16 0x1fc4091853d08fa)) (q (w 0x79e38a817d0662 0x137c65081ef1119 0x16444488889121a 0x255c0f3888f0b12) (w 0x6c40ed87190dca 0xcc43f881a90366 0x222c3e981bd035a 0x162c23e888883cf))) (q (q (w 0x79c2068513111e 0x6f43e9888b035a 0x2a6416841ad83ca 0x11f4442882b13b2) (w 0x16c416c41e782f6 0xcc62d982d88623 0x5c44ec888d0a6a 0x224c0f383af0056)) (q (w 0x29042c780230ba2 0x162c444847d0b3e 0x1f4c54c810a83cf 0x79c27d81af0056) (w 0x162c52088890622 0x79e08e859f0b1e 0x48c16c80350509 0x6b40f38513023a)))) (q (q (q (w 0x1fc20f3c53d1116 0x165c2cc886103c2 0xdd4023829083c3 0x4ac0e987d302f6) (w 0x234c4a288f70946 0x11f444687150e32 0x78444485370082 0x67408e88910a26)) (q (w 0x6b444588851056 0x6d415380230a7a 0x2ec2020c1e70356 0xb1447b84bb143a) (w 0x1f4c1ba80810cb2 0x2904015888903fe 0x1042cf858f0b16 0x79c15381b50356))) (q (q (w 0x1060d6888b023a 0x16c40d785d10975 0xaec5a887dd151e 0x11e2c7811d0246) (w 0x18d447c891b1099 0x1f4c0de813508e2 0x21320f0c1710306 0x11c447c81e7920a)) (q (w 0xac3e981bd026a 0x2224430804703c2 0x163c2c5858d1482 0x11e29e811d0b3e) (w 0x12dc25c81b5142d 0x48c1208bb1168a 0xd43f841e18a7a 0x6f438c88f703c2))))) (q (q (q (q (w 0x11c28988910fa6 0xb40d68041101a 0x78644588890a7a 0x4f46b38a6904c5) (w 0x99413085371126 0xa9c0da82c10256 0x78462a81d30056 0x14f4416811d1112)) (q (w 0x10440680471122 0x4f6445802d035a 0x4f42cc82bb1689 0x104406853d0246) (w 0xe844f184dc827b 0x786449856110e6 0x78463382170d79 0x222c2cb859910c2))) (q (q (w 0x224429e8c5b0e2a 0x24fc27241e1837a 0x784444853708fa 0x316c0de871502b6) (w 0x5c40d581af0306 0x20340238513027a 0x222c091853d0082 0x2772020c1ad005a)) (q (w 0x1f4c0de81351192 0x9c41f289cc808f 0x1c8c15581150262 0x23dc48189450c9e) (w 0x2a5c38a85e106c6 0x2034011840513ae 0x6740b880470306 0x103444287ab1056)))) (q (q (q (w 0x21842ca87f11122 0x16442c488890b26 0x2732023c041111e 0x1c6447b8ab303ce) (w 0x4563e981bd026a 0xb408e80470056 0x1fc4448840d035a 0x22242c988610b2a)) (q (w 0x223c2c8858911a6 0x2a5c47f40478082 0x60c2af880d0046 0x224c08a802b125e) (w 0xb408e88d3008e 0x1624448840d035a 0x164c43085950fe2 0x10444785911112))) (q (q (w 0x2acc0f384a4808f 0x239c1264115826a 0x29c2098c29f03ea 0x17dc04180b7008a) (w 0x944126863509ce 0x203454b817b0ad6 0x193c08a84bf0262 0x1784384815b11ee)) (q (w 0x4d440587150e32 0x224c01587d3037a 0x146c27d81b5035e 0x2184023888d0a6e) (w 0x103444888890fe2 0x16242c885950b26 0x67408e8041111e 0x222c44287ab1056))))))) (q (q (q (q (q (q (w 0x2582016c1ad005a 0x9cc3a0404183fe 0x2e4c5af40458e3e 0x5407383b9019e) (w 0x213c2768b6c808f 0x16442a685590d5e 0xb8427188348107 0x6a45bd411585ba)) (q (w 0x2772098cae918e2 0x4f640c88b702f6 0x3407387b518e9 0x7bc0f8865081cf) (w 0x2e605c8b7a833b 0x6340ea815f1215 0x6d65e78a2a835b 0x4da0c8c19118a5))) (q (q (w 0x274c44441bd87a6 0x79e205871e83c3 0x25cc33a8cf307e1 0xc0c0ca42618e2e) (w 0x1f6412b87d0832b 0x95e3ef87cf0fb6 0x34aa132c63d1119 0xe5c42542718716)) (q (w 0xc460c684f48557 0x33d468a85eb0049 0xd8e13e827b17c2 0x21f21c5c5eb11c9) (w 0x17ac406439788ce 0x24a21d4c92111be 0x20821f0c8950116 0x29442fd43e59466)))) (q (q (q (w 0x2cc4c1440582c2 0x12fe05983f48947 0xb545d544dd8816 0xb6226fc0311916) (w 0x75449c818314ba 0x2ffc18980c489db 0xc4e5a480711802 0x1df43ac84a31105)) (q (w 0x2ecc26f8d1c89ff 0x300403880fb005e 0x2ecc0a089c6805f 0x119417b82fd1272) (w 0x75c017834d1602 0x25404882d5057a 0xc4c003800d017a 0x155a017c24100e2))) (q (q (w 0x10cc34e897309ba 0x242444742f789fe 0x1d6c43980530166 0xdb451e89e305ee) (w 0x242c0f689c906be 0xc54019801d03ae 0x34412083370602 0x39406e8bff1766)) (q (w 0x300401781011352 0x321c40b402f80e2 0x14e011872903da 0x205c17bcd050a71) (w 0x203439483990702 0x2b5c017805303ae 0xbe120802300e2 0x3f407d89c51215))))) (q (q (q (q (w 0x14e425b84cc80a7 0x177415e82fd90ba 0xbf2189c023100e 0x11242ef42fd8bba) (w 0x1c0c11c86ad0ba6 0x12dc0b685ad1ae6 0x27f417e85390bba 0x36fc1398313135a)) (q (w 0x1d54426877910b6 0xbf641481ed0482 0x26b44e8889914b9 0x2a8c276893900d6) (w 0x7b4625885105fa 0xbc4148023100e 0xdec258831c805f 0xbf617a8b3f069e))) (q (q (w 0x134427d8d370fc1 0x96415385390a6e 0x160212cc2cd0e96 0x1f4420584a314ae) (w 0x34407e80e5003a 0x96416c803b078e 0x1f1c3e9876f0e96 0x96616682410046)) (q (w 0x1dbc3a589050945 0x34ea189c2cd0fa6 0x16343f082730f32 0xb343f1874b0b26) (w 0x160446d87de862b 0xcdc1a987d108ce 0xb5422c85dd0626 0x9640f781f11386)))) (q (q (q (w 0xc5400e80b30fc6 0x8c3e3876f0fa6 0x102c16682410e96 0x1dbc3a58315003a) (w 0xc4e16682410fa6 0x1f842af82730595 0xaf40458cc30892 0x1f4c3a583131a6a)) (q (w 0x2e0401182cd0f8e 0xb2e16687d30e4a 0x11446398353164d 0x82c4e143138892) (w 0x7bc16a81f10872 0xe6437d8259062b 0x1d2c1398d3b0f32 0x1f1c3e9876f0e4a))) (q (q (w 0x1f8c16582410046 0x245412b431d859a 0x2ed40fa80b30816 0x1d2c2c68439003a) (w 0x162c16a81ef0fa6 0x1f8c12c82cb062a 0x1f1c18e87e113ee 0x1f341208023059a)) (q (w 0x27843dc4257859a 0x1f4c3a5840b0836 0xc760458b8084b3 0xaf45a287331681) (w 0x1a9419b870e869b 0x13ec23c847d06fe 0x5742e884490fb2 0x8241198af30b2e)))))) (q (q (q (q (q (w 0xc741a681230872 0x1c943eb85dd0fbe 0xb6412c87db0fa6 0x8c3e382bd078e) (w 0xc5618a8b8082bb 0x1c941e382d902ba 0x8c3e382bd0fa6 0x8c18a87c682bb)) (q (w 0xcf41a38612862b 0x1f44228858108f2 0x328c01d80d101ca 0x1e442ee8273062a) (w 0x1c943a587d50f92 0xaf43ed87d30ede 0xb3412c80230f8e 0x7405989a10482))) (q (q (w 0x9043a582cb02ba 0xec5544315859a 0x31cc4d5891501d2 0x2cc18a87df08ba) (w 0xaf412c815d003a 0x1dbc3e982cb04ae 0xbc3e387cd0e96 0x17740118241059a)) (q (w 0x344624876e805f 0xbc0c087c482bb 0xee169803a84af 0xb541cc8aa30df5) (w 0x1fc452682a317a2 0x3401187e50076 0xb4e25987ee8597 0x279c169431586a6)))) (q (q (q (w 0xe6437d808b167e 0x1bfc3f88bc50bba 0xc542c487fd148a 0x29143fe82cb0626) (w 0x1f942ee8bc50b12 0x1c9c3f8874d0046 0xf6c2ae42cb8ee2 0x27427882b9014e)) (q (w 0x344918b791746 0x20046a58aee814f 0xffc1cc86fb0c86 0x29c3fe83150f72) (w 0xde43f7801b0736 0x177419b8353069e 0x1fa43fa80230fca 0x1a9c4c287ff0836))) (q (q (w 0x1d341ae86a911ba 0x1bec287875c8037 0x1214279839909f6 0x62463340a78bba) (w 0x167424c82eb0fde 0x177429e80a70fda 0x1e543f380230fca 0xdea053c4db0fe2)) (q (w 0x5445e882d5065e 0x1ff42c985911746 0x1a9c4c2801b014e 0x1dc4393831306ba) (w 0xb2c3ff841b0076 0x16408087f10e9a 0x6043f580230fca 0x24d4400401b805e))))) (q (q (q (q (w 0xcd467487fd054e 0x29343da89130546 0xec3f485dd0036 0x106c00680230fca) (w 0x1d343f582cb0ffe 0x6e01781810fe2 0x6c4bb805912a9 0x6043f580230fca)) (q (w 0x1b4249401b805e 0x1fac01187e50036 0x160200dc181005e 0x3f43f78bc512a6) (w 0x1dc400d80d101ca 0x1f943f5874d0fe2 0x6e01780230302 0x60400d802f001d))) (q (q (w 0x28f41b68c688037 0x8cc150837f1392 0x6342bb81d7188a 0x311a017c2bd1522) (w 0x15cc20f403b8276 0x29e4de814480b3 0x17ac3a0413b8b1e 0x1c1457441458e6a)) (q (w 0x54604581711242 0x60604585951bb9 0xcdc1bf8c650a01 0x16644ea847d09d2) (w 0x172a0c4c08b006a 0x220401b80390212 0x36406980d500fa 0xa4c15680f101a2)))) (q (q (q (w 0x18340c481f50102 0x18c431b894502b6 0x1d043b388b90386 0x22c68782d903b6) (w 0x46c0a68d20806f 0x220452786eb061e 0x13a43678a0d015a 0x379419b847d19a6)) (q (w 0x16641bf89d50b36 0x21043df85950b72 0x1d040ed88b91086 0x17404580350ece) (w 0x33d416c821d006e 0x16544a085eb1a1e 0x1b2201bc08b006a 0xa3419181dd03f6))) (q (q (w 0x25ec30483e7037e 0x13ec66386d50d9e 0x149c09581650a6a 0x181a01cc47d02a6) (w 0xca432d88810d42 0x206c0fa82190102 0x273a056c843114a 0x293c19b888108a2)) (q (w 0x3fc05f833b06fe 0x134c32080ad04ce 0x25043a080391abe 0x1efc45188a51036) (w 0x47c2cc88b91086 0x37942f882a703e2 0x22c01a85eb0b2a 0x54401b859913aa)))))))) (q (q (q (q (q (q (q (w 0xebc2f5881b0f1a 0x22c1b180350302 0x50c05f872e806f 0x45a01cc11f000e) (w 0x40443980bb149e 0x182414880d101b2 0xdfc19b84e90daa 0x134c19440ad905a)) (q (w 0x14dc29c866d0a32 0x367c21f40bb86f2 0x255c101826681e3 0xa44507865903ea) (w 0x3c443980d90742 0x256402e80ff0176 0x166c4308039015a 0x7c42cc82a703c2))) (q (q (w 0x22c01a801b0be2 0x1654447880d110e 0xe6445882d046a 0x2b607f820712b1) (w 0xd542748ab51a59 0x30c1bf8cd3066e 0x249408d8bf10152 0x2b641688ed015a)) (q (w 0x34bc05f86eb19f5 0xb0c045859500da 0x223c0f080ac8177 0x18a405d85991116) (w 0x20b43bf803917c2 0x16541d78363006e 0xd40c083a90036 0x36ec11a813b0116)))) (q (q (q (w 0x9201bc2350276 0xebc01b884d07c2 0x272a012c2350036 0x9ec13e8c4704b6) (w 0x27fa01bc1ed1a2e 0xdc68b813b19ba 0x2dec4de403783da 0x47401d858f006a)) (q (w 0x7b468b8037023e 0x118a012c235004a 0x143c27983d70876 0x293469a8b3f1986) (w 0x17ec028827b135a 0x28ac6a08b6d0542 0x166421385f11326 0x941f080a7057a))) (q (q (w 0x16542c78035046a 0xde2308b5a804b 0x2b6c35b83d11669 0xee2688cbe8073) (w 0x31ba028c1eb1ac1 0x31a429080ad8246 0x2fe20484788177 0x402061c06d0201)) (q (w 0x12540e040f18122 0x4ee22484788213 0x282a0a1c257075d 0x118456d414d8bce) (w 0x460088b1282a3 0x6a0b2c2cd1219 0x8c37041898712 0x7ae1b782f88383))))) (q (q (q (q (w 0x176a0fdc11d04e9 0x3459942038bc6 0x8660068482840f 0xd4212bc7cb08d5) (w 0xbd4417425b8f52 0x26094800884cf 0x147a023c593008d 0x179450340bb8176)) (q (w 0x9d62f388ee8253 0x182a165c0e116d1 0x3428542d385be 0xb061608c1c85f3) (w 0x240a12cc259075d 0xb3431a430f8bd2 0x99e17d82668627 0x11a17dc5e30989))) (q (q (w 0x19416540478422 0xb2e0c68b848423 0x4ea160c1230581 0x33c2ae413b8d4a) (w 0xc560378d7e819f 0x746035813f03a1 0xc765af82e90ab9 0xa8419f80830041)) (q (w 0x10241c54021857a 0x175428d84388107 0xcee2af833e865f 0xe2a19ec9fd1331) (w 0x9740e3434784e6 0x1dc444434d89ce 0x173c1e084fb10c2 0x1adc01c8b350736)))) (q (q (q (w 0x16640a883710a4e 0x14ea1a7c025006a 0x238416a835189a6 0x1734443882d17c2) (w 0x223c1618427069e 0xd1405882d286c7 0x331c27483f506d2 0x18cc0ad89730eb6)) (q (w 0x1cd403181c30c62 0x26b40ed89b90752 0x9ec52d831f155e 0x7845f088e10606) (w 0x1eac430882d1112 0x17c4447834f110a 0x109c2ee83631326 0x9401a8599101a))) (q (q (w 0x168c38e40b19116 0xf0427d80770b42 0xe459a81e10b9e 0xc0c1b885271116) (w 0x26f40a888611112 0x2f8201cc5eb111e 0x146c2e480778be2 0xe6c2ca803884f7)) (q (w 0xd44de862b004a 0x3643bf40398b32 0x3643858d3285a7 0x20343bf81fb11be) (w 0xa9c16182bd17c2 0x29f20fdc88b004a 0x166c430897319a6 0x175427d84e30d9e)))))) (q (q (q (q (q (w 0x7844458c0703f6 0x2b6c213888f1012 0xdc443985951456 0x22240538035004a) (w 0x166c59a41fb8b32 0x146413d83d10af2 0x17542e9850f17e6 0xe213dc02506e2)) (q (w 0xdc40a886b70b36 0x2dec2ca89bf004a 0x26fc2f5827b05aa 0x7ea01cc0a7006a) (w 0xe401a89bf0bd6 0x328c05c81988073 0x311c13e81470ce2 0x29c0f68c7b0c52))) (q (q (w 0x22445788024828f 0xaf42ca8b4e83f7 0x166c66980b084f7 0x21cc27d85d10abe) (w 0x11f40ad8d33198e 0x16540e1888f0c62 0xa1c0c083a91116 0x76c16185991112)) (q (w 0x29c314873500c6 0x221c0a383af004a 0xd42ee81fb0bd6 0x10ec40440b1839e) (w 0x143c1338a2b09e6 0x8143d882bf0b2a 0x941b880b1101a 0x51c2cc80a70072)))) (q (q (q (w 0x7ec01a85eb110e 0x9ec03b40b1839e 0xd42f580a7057a 0x1de05881fb039e) (w 0x51c03b81810059 0xd42f58be1110e 0x73c05380b103f6 0x21cc60389ce8163)) (q (w 0x8141a888e0840b 0x7c415385230efe 0xea444580b10be2 0x51c03b8181101a) (w 0x29c2f58887105a 0xe422481cf006a 0x96012837103f6 0x83a01ac2c31459))) (q (q (w 0x9201cc2bd1326 0x18c39e40258b1e 0x29e031874280ef 0x1e72058c4210ce9) (w 0x356c0ea414795e6 0x14dc5d485328303 0x27ba0e7cc390a22 0x335444141fb8e02)) (q (w 0x8142f38a9e840b 0xe92102c4bb07c2 0x21cc426888b127e 0x73c404420f8976) (w 0x231c68785d2839f 0x15d42bc88c684cf 0x9f64d68c7e84f7 0x111a15fc30307dd))))) (q (q (q (q (w 0x9521a7c4431852 0xdfc1c083370602 0x3740198c5c84ab 0x36f442b43519216) (w 0x4ac09a8bd486c7 0xdbe012801c86d3 0xfc43fb80b30ebd 0x24c10d42bf857e)) (q (w 0xf061d087bc874b 0x25144c48a3b1815 0x943b843d182fa 0x179c0d143db84e6) (w 0x4e425344218b72 0x26dc31d4305860a 0x305a230c3a1087a 0x11ae33a8d0308a2))) (q (q (w 0x13e21edc3db0e89 0x120e0c682e905ca 0x1d02249c37118fd 0x102c20d87310b1a) (w 0x1cd422c85e70cea 0x2e8c50944a38e3e 0x14fc15381d50e7e 0x16fc2e280d102e2)) (q (w 0x10bc23784e309ce 0x1a9c34c89eb130a 0x26b2259c3410d4a 0x102c49c8731078e) (w 0x12cc4f784790076 0x7b438f853709f6 0x128c01180a10e52 0x16e41b88737004a)))) (q (q (q (w 0x124c39a84590bce 0x25ac5b783f08947 0x179c48f44b38d16 0x205423e8812898b) (w 0x28e05187f8899b 0xbfa269c17b02c9 0x13e226ecb591646 0x1a0c1bb44df890a)) (q (w 0x14064918b9289ff 0x142e2878ae31011 0x2ef2289c2b91581 0x1824146451f8572) (w 0x14fe58387928a43 0x223444581e117d5 0x227c69c88628a9f 0x1226247848910ea))) (q (q (w 0xfc2014c0290955 0x179c65444ab8d26 0x1a43d345578bd6 0x14a417d4559800a) (w 0x941c687708ad7 0x1dac3c08773055e 0x11d4333878c855f 0xe363bf878d07b6)) (q (w 0x130c2608221098d 0x15842f485a91aa2 0xa1c15b42218a0e 0x197c1108225055e) (w 0x141c282866f0cca 0x1c5c48782fb141a 0x17a43ba876b0f02 0x202c37c85610252))))))) (q (q (q (q (q (q (w 0x1e342f48413082e 0x2e0a094c38d0efe 0xe34094880b0ad6 0x4a63c685610bd2) (w 0x1f0a110c42d09e9 0x1c4401542258742 0x1c44dd42af9546 0x30f42648420856f)) (q (w 0x31fa17dc01b06e2 0x1d6c2d588910992 0xe3600d837105f6 0xafc1edcdd51111) (w 0xe343f844218036 0x25cc352842105f6 0x278c217869d0d32 0xbee1d085b90856))) (q (q (w 0x1ca21c6c3031211 0xe2405044218312 0x94216c01b194a 0x102c059809e88eb) (w 0x1f941d0874f013f 0x2064011844f004a 0xb5449c44c18046 0x130c02982a28987)) (q (w 0x13040c68d691a26 0x6c1b8842b0b22 0x14e00d8d1108ea 0x2354457827313d1) (w 0x165c3fb875f1162 0x27bc35488dd0b26 0x6c1b885dd0b1a 0x1082260c5b9004a)))) (q (q (q (w 0x130400e44218046 0x28aa029c02500a6 0x7b462281810a3e 0x14020c0c18d0bde) (w 0x295451580fd05d2 0x344c0c0806500d6 0x10ac02984990842 0x11d400d83710b72)) (q (w 0x290c0da84c280a7 0x29544a58ba716f2 0x634032806b01fa 0x2f4c08d41b59a26) (w 0xb5462281490322 0x6d42f7890b0302 0xdc40c68d13105a 0x10ac029880d0036))) (q (q (w 0x14e23a85b90046 0x9400d837118ed 0x6d6138801a8323 0x14c00d84a30e75) (w 0x6c3ab801b0712 0x278c53782fa84e3 0xd0421585b9004a 0xeec18e42e98036)) (q (w 0xa046d1823901ba 0x130c62389ad11d6 0xe6c5dc42fb83da 0x17418182950e5a) (w 0x161c4448a7f135a 0x358c0b684d119c2 0x6c1b882fb023e 0x14e454883dd110e))))) (q (q (q (q (w 0x5bc0f68025105a 0x5b60f6882d1522 0x5b444782e90a71 0x7b4029888b0856) (w 0x16e40c88271111a 0x170a029c475036a 0x224454a8ae51836 0x14e415384c309a2)) (q (w 0x14c00e83c7135a 0x1fc4443888d03da 0x278c23a85dd04e2 0x10ac2dc80250322) (w 0x297c4464053836a 0x6d402984b704e2 0x16e40fd405388ea 0x2b942d4416d80a6))) (q (q (w 0x1c5c47d88dd19a6 0x5b43f88891152a 0x9402989bd0dba 0x5b62dc8539096e) (w 0xac4d6818314b9 0x5b455184c90986 0x5b629c8d17004a 0x1fc43ad892b1121)) (q (w 0x6d66318a7e82df 0x6341108d5b0ce5 0x8860a48b9083f7 0x62644781890e7d) (w 0xd4c5518d610d1d 0x19541c8846500e6 0xcd448a8abb173e 0xe3c50d83c884e3)))) (q (q (q (w 0x276c38489690832 0x20f43b2873f1016 0x25040ce8189113e 0x2314447887f089e) (w 0x1c0ce8271066a 0x24c08080dd001a 0x9460a821701ba 0x25a466d8a28833b)) (q (w 0x223c4a081890cea 0x21fc447845104e3 0x67415c89150f16 0x259c0598a62833b) (w 0x40402e81890626 0x1f7c1348a610126 0x5c40fa80250ffa 0x1d9414d888f1282))) (q (q (w 0x230a049c19d052a 0x22bc531858b12da 0x1ff40c489dd026a 0xb640ed82e9804a) (w 0x223c4a087650126 0x1f7c0ce8171052a 0x2bac45e409383ea 0x532049c093033b)) (q (w 0x178c47742fb8812 0xeee4a0888e8723 0x21fc46282bd0d79 0x223c138845108b2) (w 0x1e2a049c78b0126 0x22c46180bf08a2 0x6740c489190d5a 0x67644783bb10fe)))))) (q (q (q (q (q (w 0x223c0c48cdb0e0d 0x67643f819d118a 0xf0c0cd800115cd 0x30cc1c783950cea) (w 0x1e2c39f8451134e 0x62448c86a1113e 0xf0c0fe819a8003 0xe3c1ca8b150cea)) (q (w 0x1cfc06c84511866 0x943fe889f0f16 0x40c489190d42 0x20643ef819d10fe) (w 0x11fc44783bb0126 0x11fc4474001911e 0x28ac25886488337 0x66c42c809316c6))) (q (q (w 0xf141d5419b8002 0x2a9434388c30cba 0x298c001858b19b6 0x914099805f115e) (w 0x4f40e184d303fa 0x1ff441e87bb05d2 0x25cc40c817b004a 0x250438c89570e2e)) (q (w 0xe0c488b7111e 0x230c139807b0199 0x298c2c58cdb0166 0x250438b8615115e) (w 0xa3203dc189111e 0x41c3c5829301e6 0x1ec189806100be 0x251400181df03ba)))) (q (q (q (w 0x223c13889410e2a 0x1ff40c4889f107a 0x22dc0bd842b004a 0x1f7c049819b1032) (w 0x63b2873f0002 0x75a001c3370e91 0x7b40b6405f83da 0x1ee139825080c3)) (q (w 0x24e0eb82f70701 0x14ec0688621095d 0x342c019861b0cd2 0x7540eb81710c7e) (w 0xdfc1c083bb1032 0x22f40f6800100e2 0x20643c582b10002 0x12fa066caeb118a))) (q (q (w 0x33456141078822 0x4f60f68cac819b 0x19d20b6c11d04ed 0x4f400041898892) (w 0x26b426180cc827b 0x14dc53f81af14ba 0x22f429c803b0e22 0x22842dc873f0732)) (q (w 0x336012813d0002 0x334462808b1959 0x22f436e8538819b 0x334240873f0732) (w 0x2b3a000c001027a 0x444740cd86a6 0x4f625685388003 0x14e20cdc53114fd))))) (q (q (q (q (w 0x164c000416d82da 0x179415881a0833b 0x304418d828c8343 0x7f60ff864f0c12) (w 0x916225844d1321 0x2138c5910001 0x22c3b142778b12 0xba62f585ed0ece)) (q (w 0x7fc0208a590ddd 0x179c174876885ef 0xa1402887ac8637 0x248c4cd40518582) (w 0x82160c0fd00d6 0x58414d80390af2 0x58615e8993080a 0x62c0b082c103ad))) (q (q (w 0xaf416c8a9118aa 0x31b428f879c8583 0x31e450943ab853e 0xeac0b081d700e2) (w 0x5415e82d91326 0x944fe41618582 0xaf416c858902c2 0x147c2bc861882c3)) (q (w 0x7b40f481e50072 0xe020b0c2bd02c2 0xd6c07e837106a2 0x2e9c5368b030876) (w 0x2e9a1d5c33f057a 0x2dc21ddc2bd01c2 0x28ac1dd810f0292 0xa7c5e984830756)))) (q (q (q (w 0xaf42bb8ba7031a 0x31fa1ddc1ed02c2 0xdf401743c383da 0x7241e182bd1326) (w 0xe41dd86e70396 0x4da017c1ed03d2 0x2ffa0e4c2f301ca 0x3f406e81d70292)) (q (w 0x14452882390392 0x13c500818d0316 0x58401782d9004a 0xbc027859d057a) (w 0x2b2017c161004a 0x940b0802f0306 0x1fec2f687f0805f 0x14618d875a809f))) (q (q (w 0x48c0d78c5918b5 0x9405681a905b2 0x15cc67e40ad857a 0xaf4012892f0352) (w 0x36a46f98cfc82c3 0x47415e8025147a 0x19d41b087f08353 0x72433a88908393)) (q (w 0x112466989bf085a 0x36d40d981a911ae 0xbc012801d1946 0x2b40b0829f03ea) (w 0x265c6524161857a 0x162414241a98036 0x48c08e80ad02c2 0x23405240ad804a))))))))) (q (q (q (q (q (q (q (q (w 0xa0411f408d87b2 0x5ac1e985b6814b 0xe409b8cbd02ce 0xa8435e808d014a) (w 0x2e7c0de408d857a 0x59c0b584ef0b6e 0xe45a28c15197a 0xaf42bb884f004a)) (q (w 0x37cc65140a58116 0x234052811f045e 0x2b52046c08b109e 0x2b8c23140a582c6) (w 0x540068197014a 0x2f9460a829b000e 0xc64086416187ae 0x21dc2c582f10c1e))) (q (q (w 0x37407e80fb08c6 0xa8421c86bd15fa 0x32f40af816902c2 0x171c1eb8039168a) (w 0x9437f808d0af6 0x2b401782bd1326 0xe8451b408d8b12 0x21ca0afc6ef13ba)) (q (w 0x1f4a0b0c87d0bda 0x1f4412c83af02ba 0x3f412f415d804a 0x10e427782a10116) (w 0x2d1451e802f015a 0x1624012808d1686 0x7dc3184167857a 0x50c0af81c302c2)))) (q (q (q (w 0x2b5402e83710036 0x7400081f50202 0x65c27784450b16 0x1c00a800d0122) (w 0x59c5f28c150536 0x2d1465e817103b6 0x28f45a1855f0072 0x22c2c4808d067e)) (q (w 0x2b401782bd004a 0x28046d88ca2811b 0x57e15e8025168a 0x862bc820b0041) (w 0x222444684b902dd 0x59e4df88911856 0xa820b4c5510b39 0xcfa0b7c2bd16fe))) (q (q (w 0x5bc0c4802502d2 0xebc0b389bf19a6 0x9400e808d005e 0x4d4022825082d3) (w 0x5be0128afb0732 0x1a940b7891708f1 0x23cc34a868b0c9e 0x334c0b4830107ea)) (q (w 0xbc1d78167137e 0x5a6012801d011a 0x16d41a98355032d 0xaf40b480e5122a) (w 0x59c4df8cd3015a 0x74046802f075e 0x26c0b14169804a 0x1b8c0618197021e))))) (q (q (q (q (w 0x39435e89150c0a 0x1d8c05987fa82df 0x15540598b3a8367 0xebc0b381690366) (w 0x9400e808d005e 0xbc01281a918fe 0x5a6228867482cf 0x1674010897f0071)) (q (w 0x6a605682bd004a 0x59a0dec4490675 0x3a20b3c08d0352 0x39448a85b506a6) (w 0x1644000845d0fde 0x2b401782bd0ee2 0x17ac0b3801d199e 0x6a604680250ffe))) (q (q (w 0x10e43d682330aed 0x940d487ea8393 0x1fc20d4c0250fe2 0x1fbc3b889c102d2) (w 0x1fac0d480a902de 0x333c05682bd0036 0x94017801d011a 0x394633834e82d3)) (q (w 0x5a40128b8682df 0xe20b4c0250e4e 0x6240a341a99ac6 0xf040de84668313) (w 0x6f63c6877d0bd6 0x157c259813b067d 0x1174440827318c2 0x19c104810c8277)))) (q (q (q (w 0x34412a83351336 0x26d444a84311862 0xe8421e868d0712 0x210c3a0888108a2) (w 0x4ea0fbc1bd0bd6 0x6f40fb845d18e6 0x11743ac413b804a 0x4ee09d82e90e8a)) (q (w 0x10e406886231a69 0x26d412781f50542 0x1a5434683a10c9e 0x329454a8d2d10e6) (w 0xbc15e801d0276 0x5a40b38025015a 0x84000808d19a6 0x3a4277884e8277))) (q (q (w 0x1af448a816f0466 0xbc15e80210276 0x59c05681a9015a 0x264c0c484388277) (w 0x34455587588313 0x112411982a10d7a 0x40c48d351986 0xb346b180390042)) (q (w 0x2cc3ad874b05d2 0xaf400e8cd30276 0x9404680ad005e 0x11e2010c16902ce) (w 0x34b209dc3990d56 0x245a0c4c75b0166 0x1ab40c484790276 0xb3448c41a98d26)))))) (q (q (q (q (q (w 0x57615e82a102ba 0x22340d98917072d 0x7de639883e837b 0x1d1c3a280d712c5) (w 0x1e6c2a580b7016a 0xe8421e8089154a 0x4669801d03ee 0x1d6408988808113)) (q (w 0xcfc2af85490742 0x1a9434580890892 0x136c0b384990276 0xaf401780ad0392) (w 0x5a40d486f10e06 0x334c4df8001037a 0x9400e8021011a 0x224465283608113))) (q (q (w 0x5740fa808901af 0x94017801d0352 0x2344df8cd302d2 0x1742044c0010042) (w 0x5bc54184ef15da 0x57c04480e50d7a 0x2b401782bd0392 0x59c2c88021011a)) (q (w 0x25c2a88be48043 0x365c2f68c048113 0x2364dc83a90116 0x72056c5ed0aad) (w 0x2b444541138166 0x20342f38de0815b 0x2b40bd81b9011a 0x8040fc8a52811b)))) (q (q (q (w 0x944127812d0266 0x179c4ca415d8bba 0x1634010415f97c2 0x5a625d89bf02cf) (w 0x11f4191416f811a 0x22242f388b28353 0x21142f3882a837b 0x179c44241c98116)) (q (w 0x87c30f41f7914e 0x94c0ac83230d8a 0x22cc09a8bb108fa 0x1774000815d0b16) (w 0x149c0568175020a 0x5bc04581f70b3e 0x5762c581bc82b3 0x26f20bac9bd026a))) (q (q (w 0x179c39a41f98b16 0xae40af421f8e86 0x27042f380f6847f 0x375a07bc0250fe2) (w 0x25ec35081c508de 0xc0425386c10d7e 0xf8409a847d07fe 0x4dc1bf89d507a6)) (q (w 0x272400086bb0b2e 0x51c2c982330892 0x76c0f881ef0072 0x2b40b780f70bba) (w 0xaf448a899316da 0x3ec07e80d10042 0x2340b889bd066a 0x328c2c98a008073))))) (q (q (q (q (w 0x26f415e80210072 0xe60468171004a 0x9414b8a0105b1 0x2e8431c815e828f) (w 0x2340b881471546 0x16240b780390116 0x162401c41478072 0x138c5978bb084b3)) (q (w 0x19f433f815b07ce 0x8fa12fc00108fa 0x163400e423f8576 0xa6e0128303052f) (w 0x18c14d825f06ed 0x2b407b8929040a 0x9642c581bd043e 0xe404581470ca6))) (q (q (w 0x97e0b8808d02de 0x220c14e80fd04a9 0x194c000823f13c6 0x5c40a382591546) (w 0x179c1ee8dd3011a 0x9560b780390116 0x1a4432788f702b1 0x1624000843d0d2a)) (q (w 0x23416a89151106 0x3dc02880b30392 0x22c1ee8dd302e2 0x5662f3816f0072) (w 0x5660ac825504bd 0x34412885670861 0xb6414e8c2b04d2 0x278c43983a10b16)))) (q (q (q (w 0x2a8c3298001047e 0x942ee814704b2 0x22c02880b3011a 0x5c40b780f70072) (w 0x17452b414782b2 0x1a840e284a7085e 0x192c326895711ee 0x6464642558bba)) (q (w 0x7d4100829d14a6 0x954128825304de 0x162400083a103c2 0x6f44f18873043a) (w 0x5d40fc891502be 0x76c16a81f103de 0x72404685dd028e 0x22c02880b303ee))) (q (q (w 0x5ec0b780f70072 0x660ac8171015a 0x8142c4838d0001 0x24540de89e310e6) (w 0x24a412f82d503f2 0x3dc05981590032 0x22c028808d02e2 0x94a00cc16f0072)) (q (w 0x6414b408d9926 0x200200cc039004a 0xe601287f10bce 0x129c2c683eb0039) (w 0x5f4012847d0a96 0x24f412983e70c62 0x4d42ee81650c66 0x51e059805081ef))))))) (q (q (q (q (q (q (w 0x3dc13b41598072 0x26f42c581bd0072 0x3e20b7c1db03ea 0x17423b8ad101a2) (w 0x31c137805700fa 0x1e3405580af0192 0x11442088a30f7e 0x93454a85eb00a2)) (q (w 0x18dc30e893d0c1a 0x17740df86310c66 0x9404589c103b6 0x165c4ea4057843a) (w 0x27040fa8057026a 0x64056816f0116 0x51c4e0407d804a 0x1f400e80c7804a))) (q (q (w 0x5bc04588cf004a 0x7c40f78019015a 0x86c1d2812e80fb 0x326012805d0b22) (w 0xab406a80d31501 0x18c44a280810526 0x4cc6bb80c90386 0x7d401285dd025a)) (q (w 0x206c3df88a31082 0x177423940c98116 0x2b4064878c81f3 0x22c4e080f9043a) (w 0x32600c81f5004a 0x32c04080ed0525 0x19343238617128a 0x1dfc0288cd3049e)))) (q (q (q (w 0x3242f5880d152a 0x76c0fa85dd0042 0x22c46780251382 0x7bc00c80ad02de) (w 0x27542cb807d03e2 0x270403e80f9026a 0x94056816f0116 0x1f60ed81f50032)) (q (w 0x12ea040c4970f45 0x341ab40c980fa 0x107c6118b4517ca 0x852097c059004a) (w 0x26fc02c812f1b62 0x32403e81b9004a 0x264c51089de80fb 0x32603e82d9045e))) (q (q (w 0x852097c589137d 0x3244df812f02ce 0x1f416c822f004a 0x12dc48e84a48193) (w 0x4d4126864b11ee 0x4be13481f50bba 0x2c1c0978c430a69 0x6f409a824d0c96)) (q (w 0x24a425d80390bba 0x9a4056821f00c6 0x640fa807d05b2 0x26f42c5805d0192) (w 0x1774535412f8192 0x4d457b81bc82df 0xa0c0af812f02de 0x8bc25d89bd0072))))) (q (q (q (q (w 0x7d400c82d904d2 0x139a03ec0c900fa 0x206a064c4a50d72 0x2072097c80d0bd6) (w 0x8520b7c80d0bce 0x26fc25d82bd0b12 0x7020bac231004a 0x275409a81c1811a)) (q (w 0xa3432b893d0b22 0x8544e0812f012e 0x177415e808b0426 0x8c415381f5004a) (w 0x7062ee81c083f3 0x26f46b1830702bd 0xa344d781c08403 0x94109816f012e))) (q (q (w 0x70601c82a703ea 0x4d40e08af5047d 0x26f401c8201037a 0x8c4056817503f2) (w 0x26f203ec01900fa 0x16244de417595ea 0x23dc4f98bb08383 0x40ff828d0cb2)) (q (w 0x2b400c82d50382 0x8fc0b78039054e 0x5764de815d02ea 0x740b780b317b1) (w 0x1624000858d0872 0x48c03e80250bba 0x18cc49e813500a2 0x6e42c581bd02ca)))) (q (q (q (w 0x26f414082d903b6 0x70601c801902ba 0x13440af81ef0661 0x7e60e0815d137a) (w 0x4241688a0102dd 0xb6429a81c904d2 0x40ba815f03de 0x7e42c58589037a)) (q (w 0x149c012815d0382 0x167c01c81f7015a 0x179c3bf415d937a 0x164c00e41758f1e) (w 0x15fc2e941c18002 0x146446782ff0586 0x7264b8808b0a36 0x14dc58681b1119d))) (q (q (w 0x7320d8c08b0baa 0xc3401a8539090e 0x146c0e488cf0996 0x22c0128d630362) (w 0x11f400041cd9466 0x233c27d803509ca 0x22c0f881ef0362 0x12945a9834c8363)) (q (w 0x14e429b84b709f6 0x18cc0ad83e70362 0x275409a81c70c62 0x2b400c85dd039a) (w 0x940ae808b1382 0x2c3446741b187c2 0x7de0e4808b16ee 0xe0419b83010191)))))) (q (q (q (q (q (w 0x4d40d8805d06fe 0x358c25b84fb13aa 0x2b400c85390a6e 0x940ae808b1382) (w 0x210a064c1f107c2 0x10e20d8c82d0bd6 0x9ec00041f9857a 0x13ec28d8075119e)) (q (w 0x16e413385d50abe 0x22c68780251382 0x1364196866c8403 0x2b410089d4840b) (w 0x324687832f025e 0x57404581b900fa 0x8061f0815d039a 0x157c03a81cd13a9))) (q (q (w 0xd42e984fb0002 0xb446782c3161a 0x22c01289c1015a 0x17ac06483e102ba) (w 0x9cc11240758402 0x27040288cd30166 0x233a0e6c025003a 0x4ba100c2c50586)) (q (w 0x324100832f00ea 0x574045807d0372 0x42c1028a1e80eb 0x2b42f58273119a) (w 0x1441f080251382 0x22c4ea853d050e 0x15c07c40c982ba 0x36d416c88cf03b6)))) (q (q (q (w 0x210445182d104d2 0x165c4ea81350192 0x80405685270032 0x57404589c103fe) (w 0x1745424057804a 0x11f44e483810b96 0x275454e830b026a 0x5444c9859705fe)) (q (w 0x642ee805708be 0x80403a81b1015a 0x27040ff853d07c2 0x15e012815d0116) (w 0x15c064c53d0b39 0x42e012815d0116 0x334c0e684610f19 0x2704028801d0166))) (q (q (w 0x52c25a41cd804a 0xbfc61884cb061a 0x238c22f80371326 0x121c02b810b039a) (w 0xf840dc80250a7a 0x80403a84490362 0x94202bc15d0116 0x25ec32781651542)) (q (w 0x2ee41cd83f10d2a 0x4d405988cf0af2 0x275400e8cd3081a 0x642ee85910b26) (w 0x6c401289c100fa 0x574028808b0402 0x4bc19e84388217 0x94085800100ae))))) (q (q (q (q (w 0x22c100807d0372 0x109c21c405782ba 0x52e2c980208217 0x14dc0f8852312dd) (w 0x15e03a805703e2 0x51203ac1f10a6d 0x2ac400e414580c6 0x71c31983e70b26)) (q (w 0x15c00c85dd028a 0x22c4e0813503e2 0x27520e6c02502ba 0x57404581cd1ac6) (w 0x8166b089d4839b 0x11f40e3825d09c9 0x814109c5dd026a 0x13ec0e68001028a))) (q (q (w 0x15c00c81f100ea 0x57404589c1015a 0x31c1fb4075804a 0x233c2bc855d0736) (w 0xc0c55984b71bd6 0x25cc1f38593003a 0x84c0e380010c66 0x177435789d5026a)) (q (w 0x2b402b807d0032 0x22c03a80251382 0x25456340c782ba 0x111c1a78007001a) (w 0x40ff829301a2 0x238c0108591025e 0x139c19b83410b2e 0x70c318894502b6)))) (q (q (q (w 0x1774265853903b6 0x15c1b880190372 0x22c01289c1015a 0x10ba0e6c0c702ba) (w 0x72400e84490742 0x70c0ed85370b2e 0x1b54369897b0d42 0x942ee834109ce)) (q (w 0x7da0e4c08b0362 0x72447188e1084e 0x2b402b80190a7a 0x1d40ae808b0362) (w 0x9c406387cb039a 0x165c00e40c7818e 0x1754224842f0742 0x238c1a08001004a))) (q (q (w 0x22c0d88b470dd6 0x7bc46780ad07da 0x4ba0e4c08b0402 0x17442af8439011e) (w 0x6e40e489d508fa 0x944e080ad00fa 0x76c0e18631136a 0x2d1c00080190bba)) (q (w 0x31c27d81ef119e 0x1d41008057028a 0x233a047c15d0116 0x80421385d119de) (w 0x36d20e4c53d0116 0x45a388cf13fa 0x31c27d808f0392 0x9403a8201028a)))))))) (q (q (q (q (w 0x15e02b815d0116 0x203203acb2916d9 0x1dfa047c8170bda 0x9da063c7890bda) (w 0x17b45f041458a86 0xb0c611415d9672 0x3de0ff80f68393 0x73644485ed1159)) (q (w 0x7de42685ed10ad 0x81607b858b0399 0x40ed8019011e 0x1f403a805700b2) (w 0x102c01640598372 0xa3414980ed0196 0x19343238617128a 0x9dc05981ff0c22))) (q (q (w 0x1d62c6801d018e 0x5740288167011e 0xb6413482830502 0x15c00c802500b2) (w 0x15c012804f015a 0x15c012804e80b3 0x20ec2f6882c80fb 0x77413580da81db)) (q (w 0x3dc16884e909ca 0x1cf42c581cd08fa 0x643db889b1072 0x54c056859f00ae) (w 0x17b4464820481b7 0x15c00c81b901b6 0x19645838051015a 0x23c0ae81ff051a)))) (q (q (q (w 0x15c00c85890002 0xb0c16282a70b72 0x6603e8059057a 0x26fa02cc5791a4d) (w 0x15c25d80570032 0xa2c0a283f68033 0x1f611782d880af 0x57206dc5970041)) (q (w 0xc0c02b40f78502 0xdfc0de801d1252 0x3f4277858b0b1a 0x7fc0b782a10dce) (w 0x24f44b983e704a6 0xe400c80250bba 0x8f42ba80010116 0x220c2f3887280af))) (q (w 0xc2c00e8909028b 0xbfc4f183370602 0xdf4570837f0702 0x71402e806307c2) (w 0x942ee80570c66 0x6428884970116 0x15e2ba80010afa 0x59e41685e7108d))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1982578),(1,12766061198457352970266),(4,8412526041763293757582),(7,12215246902),(8,96768768565387),(9,1026919682631073939),(11,13087326224),(12,15704530991),(13,639039),(14,14362787926),(15,1085489020795371696),(16,16980295867),(17,516155),(18,183),(19,9298276038911934242894),(20,13892771975),(21,8486322025807343861928),(22,15704891488),(23,139102583742639),(26,139104530170037),(27,9335142492817743012045),(28,16912490550),(29,136905372328105),(32,4722884429266077171738),(33,129206173704365),(34,136343267500048),(35,9150679555678462664851),(36,247610677356250354299502420008),(37,7158129430352400441490),(39,131953610203190),(40,1056792),(41,8389353535),(43,2776776293984445853100143328934347481851019281),(44,1139544312495554741),(47,132502896558222),(48,1085470326278561883),(58,338961119039662766805300204884466533220377),(59,1080925488522059791),(61,93696215411453014768295958),(62,103366241181872),(64,134702188298408),(65,4464634536726975143992),(66,111829881547431942942285874),(67,117570471080877648846643206),(68,134702389682331),(69,16980582641),(70,93697432896561880404115471),(71,131953878638650),(72,103366643605651),(73,8892262988718240293006),(76,8633913992795529773222),(79,29319845718422571830403097),(80,100067235586064),(81,8634112154473641828406),(82,4766908538071113218896641993556102),(83,1134975281120272399),(86,15704531050),(88,9298086825048106795070),(92,139104396075177),(93,73148867591322213893497014),(95,12987084355170791555159),(97,113809789468807),(99,16107184156),(100,1117019165787865203),(102,8670956121173276352647),(103,73450582456313818746601626),(107,614073272030384533163039186994),(109,16980435131),(115,8634062628076712738963),(116,73148646149317538956542123),(117,4722762847470307754006),(118,16107724929),(120,846779544618819726),(123,9187559514334295294081),(124,319405154710538418069537341462),(131,12618117929805699014681),(132,130304208887976),(133,626470808782873693371478982830),(134,873792345753075846),(135,873796743799586950),(136,124804368777350),(137,963870379506606103),(138,199027308986435),(139,873791246241448070),(140,873793445264703622),(141,873797843311214726),(148,9150148073742861320220),(151,136351925149754),(152,9335137998015013798062),(155,1139544860774793404),(157,12987489682986619379800),(158,1085494515601891498),(161,11677581358),(162,138553095888986),(163,70924338913303),(165,16980533435),(166,1585335794821431325),(167,1035927981128999046),(168,9335169527061702992077),(170,12765664863547799822362),(171,38689869460746876731506730),(172,138547122855959),(173,3416427),(174,1080962878159519873),(175,1135006073687965825),(176,131956026122330),(177,1058466323049865370),(178,11142297321521979711530),(179,16913031297),(180,16107659393),(182,8892384588107202551977),(183,138550948405306),(185,1135024762164027481),(186,16912490524),(190,3416435),(192,76170997641389552667320462),(196,846824134927031032336156909623),(200,1523775),(201,8707921672960638042284),(202,103367400792108542871592982),(203,1053937981860438154),(204,1053944578930204810),(205,72846525437937515333279914),(206,1761394),(208,4612194957624229470234),(209,106394770402106482864431191),(210,76170370235846239772459062),(211,517250467903347459517702984790224400875586),(212,7302553858654747528935655724089382),(214,1058448728514699406),(216,16644595841),(217,1080963973643952151),(218,72846377850447738093035693),(221,986406529451647123),(222,138553901195366),(224,12214747222),(228,1139547611030438069),(230,131956831428710),(231,626470506330030860124707995828),(232,792729753094529159),(240,1053968764360220768),(241,1080990361251618863),(243,53332287348752),(245,1090001416650145997),(251,131955220815950),(252,9335106446426121814188),(253,9298240006267967332527),(254,1072109273214080734491128037431),(256,1139547057851531393),(257,113643639274792352479641625),(259,8634062628076712550547),(263,623994323983066660770618523690),(264,1026923531458699403),(266,1089973376620331187),(267,1089971177462849682),(268,8966171582545995710611),(271,16912490512),(272,127005338452103),(274,2616715592586410537187815752917014),(276,32040223946947669726396443),(278,579425459774628592790361669826),(282,1966263),(287,1135011022496923777),(290,117269494288334069109948482),(299,1117025214578606280),(301,8929282601847367581901),(304,542264285573855104046893350934),(305,76171477310773160978137148),(306,131955757547609),(310,138554572243041),(312,1892466),(314,563003285641347101),(315,2039922),(316,131953073061937),(318,113262315634863),(319,38689205305894383349358621),(324,188030850195478),(326,1414163272303001642),(327,1486237360290619402),(328,1414163272302936090),(331,16711598166),(341,6937153602761000305435512970862614),(343,9187564016284923715754),(345,1414224295265525810),(347,127008023109807),(351,103371643899028217363316815),(352,9335146982671662842031),(356,8744810635517526139046),(357,76170997623352613364146330),(359,1414234198319259698),(361,52782665523227),(373,1427404240209083502869363181046295735891935266),(374,14794739153262386675778),(379,4462672369230480880070081273847850),(380,8929282580404407320715),(381,12987070844371909402653),(382,132506923425997),(386,13208332681419566800903),(388,846849518089030855946956030024),(391,4464621029226359275576),(392,1062978719843836079),(393,4722830383870988599310),(394,932341891634372743),(398,74962403921718345767469234),(404,76472970792323388859236499),(409,8633918497494601515146),(410,139100771664026),(412,2028466290842674116885172300431366),(415,139104597278907),(417,139104597278893),(419,36574286124867380446683161),(420,1085496716437094571),(421,12175328513094859710491),(423,8929210537655118545042),(424,581891969423525055727873900622),(428,3187019),(429,995415378242396298),(430,106392187177829942664830993),(431,1053962173263995018),(433,8855473096552094556231),(434,4722848421910810181674),(436,6272532552837344190503),(439,1753174),(441,13208337187768711635019),(442,4722848401019082522671),(443,1504245711217672206),(453,4464634536726975152184),(456,4612231007314519769117),(457,174245177351909006016041879820547385737278),(463,8855468578662843220065),(467,38689426653311919024750614),(469,9335151508813895917743),(471,11677450286),(473,1094495120404078731),(478,1117024663345430617),(479,133055739748507),(481,13825876143),(486,120411087610010),(488,8458391268877788209022059355234330),(493,126450683027543),(495,11437733460926311882774),(496,132504976629838),(497,14020088508102268911676),(498,1597518),(499,3449191),(500,579425459663930110096941596806),(502,132506990731465),(503,1540279456911474758),(505,120410952851598),(507,1540278906820018198),(529,9335169526511544508630),(530,16644776150),(531,139104463233197),(534,12215238719),(535,1558296054712647754),(537,1558296054712582170),(538,1558295504352788506),(540,8633923006042299809964),(542,12618090910408166268950),(543,120960977551507),(557,1035947767908229147),(560,284754017687192385712879280150),(563,316947410253454002462005059606),(564,932341339932147846),(565,8043708228035857285182),(566,36574286196933771584536624),(568,316947410622438421332469669935),(572,1585337444088905816),(577,129205704024239),(578,1859799),(579,16242262243),(580,1666464917665529957),(581,12765583798203610259485),(585,1966159),(589,102814740168732),(597,1932092624492707862),(601,8376924879037196996799359030321174),(605,16913399937),(606,2454431560583041301546289728946210),(609,1026924631440089256),(610,4612208495364301094974),(614,8634112156672665083962),(615,5050916749743495842771508758438082),(617,91277847448039477437923375),(618,9187577545777181294761),(619,616567892894588971334980010152),(620,1117020816129196200),(622,71032804604064704868483266),(623,129207046324394),(624,63145347830456800377835441619514777626),(629,14315123814493300736017),(630,75264044828578176767950990),(639,1932087675817869326),(640,601709890642776143012215996550),(644,12618090910408166268998),(645,76473450479738995382894798),(646,106394770402113085168943201),(649,133603213615258),(656,1950091627960090666),(658,1135039063399170220),(663,1914089222441812010),(671,1052357241145241328294950420550),(674,1932092074401251350),(679,896344759624742164809917399114),(684,8486434621845811880075),(689,1080966725309087856),(694,1094495119531794579),(695,13724936101522781667380),(696,921139219441970303187357696050),(699,9335151511563211866284),(705,1117027414004367540),(706,134706416558269),(730,542278793643060787966204633110),(752,28992077886),(759,1058448728581857422),(762,7505387898412236316570225952514146),(763,14315123789751604543522),(765,1026919682631098536),(766,15089733908562725388294),(767,15089887040847405711394),(769,113813011087535),(770,14698438810),(772,3547451),(776,11437499272096421175318),(779,3514649),(783,14499591230488700059682),(784,932345739924947091),(786,3187015),(787,139104395591853),(790,4722888963654916128830),(797,12765561280206010277917),(798,1080981565830078553),(801,76473450479740094625972418),(802,990912329109119178),(804,129207314800838),(807,3547447),(809,120409074057386),(810,120410617782426),(816,130305953980587),(817,1035908187906162790),(818,14942313105852063088706),(819,4612231017210124419128),(821,1080944184179867760),(822,74962293200719308108980422),(826,576514084792107070),(827,599234011486632664189098901639),(828,38689869393186286123597850),(829,76473450479738993235148974),(832,3481935),(833,3514703),(834,38689574245281106435366974),(836,1053922586415644778),(837,3383639),(841,3514711),(845,4612122917624525439038),(848,3514715),(849,125903880405126),(853,119853277749264),(854,3514721),(855,15705358563),(857,1085497266461556937),(858,136354006147272),(859,8634067138824709456076),(862,120409141239986),(865,1860050425496748082),(867,7505115550093248009750285254524978),(869,8633913996085943459883),(870,581900130890490747562029564038),(872,15827788350986566361114),(875,123314123386407213708361757),(876,116009685147786),(877,1693423836756484184),(885,5132063721132262569601880192155829),(886,13356005721448725102666),(887,4722888963653842223154),(894,16175136817),(895,2040035),(899,563003285842886718),(902,990912328974688403),(904,136905372786864),(906,27918336062),(907,28186771518),(908,28455206974),(909,316947410474810426097557692478),(921,1085492866602901675),(937,96218677321870),(955,11585118278274758623261),(961,98967590600732),(974,1026919683100868776),(975,16175169725),(976,13355960682153647882282),(982,626472622208523650349258932396),(983,579418202788067001072802578458),(986,1053958323832209555),(990,38690090862199362336251929),(992,1035948325181448397),(997,1974501),(1026,76171182131347188388061326),(1029,27717009470),(1031,16913121404),(1049,27717009467),(1055,9150566915653623300158),(1063,139104597409979),(1065,8486430115490425069607),(1083,14832845001),(1108,76171477310752275358351477),(1125,136355549659256),(1127,1116991675178483841),(1128,1117025210820075649),(1130,136354877718617),(1132,136355548889177),(1134,3449209),(1136,9335079443522806939842),(1137,136354072633434),(1140,1035927973007777808),(1144,76472970792326687528386754),(1145,131956831207521),(1146,131953609941046),(1147,3481959),(1148,38689869460746876463071270),(1149,4722911475605067776056),(1152,3088695),(1155,127008023109834),(1157,1058448728514674830),(1159,4612231017210392854588),(1160,136347495833697),(1161,601709588411321238805166506118),(1162,120409141239978),(1163,1080983764853334109),(1164,28723642430),(1169,8965991420966902775942),(1171,9335151511563212128460),(1172,138552290582606),(1174,1062978716488294539),(1175,139104596893867),(1176,139104396075240),(1177,1139543212648317130),(1179,963850593868234838),(1180,8412566580757278351528),(1181,1035941725963935914),(1182,3449143),(1183,1135039063197065312),(1185,11621863147636018077725),(1186,3416379),(1187,1117005965338992655),(1188,1134987379708313724),(1189,80273610948704),(1190,837749804301860922),(1191,127007486189710),(1192,7158178969948368552070),(1194,113809789468811),(1195,3481903),(1197,65977879126102),(1198,11811659833),(1199,78621524475950),(1202,14765744323),(1203,4722645736836559159318),(1206,38690090731581227435180057),(1209,3449175),(1211,819735405792378934),(1212,4722830383871055749134),(1213,3547439),(1214,21435890738124688538264389997746659345),(1218,3416445),(1219,113811198787734),(1220,11585073225236054728730),(1221,8855473083357954695207),(1222,113811266068650),(1224,14315123807345938333762),(1225,16980418748),(1226,1135006073687965820),(1229,139100771729562),(1230,120409073827982),(1231,139104396075183),(1233,102814740168794),(1234,4612208489316382900253),(1236,102816082477195),(1238,132503769120943),(1240,18136064257745605194104854),(1241,13208413754460270772294),(1242,3416411),(1246,16913465473),(1247,16644964481),(1248,136351656714294),(1250,8523238031402606968974),(1252,128657693171867),(1256,927821796849270862),(1258,136354877939814),(1262,4722645732437975711782),(1265,16913219677),(1266,8892371093803075444872),(1267,1135027516312469658),(1270,12987624833857400610908),(1272,127007485706375),(1273,16174678121),(1274,4722884429816101527578),(1276,131957099675745),(1278,136351858475181),(1282,9335169527061367455961),(1284,76171182131347188388020378),(1286,3449203),(1290,128105722544297),(1292,284744949599716521441556217878),(1293,16174678125),(1296,132503567728809),(1297,118211392684167),(1299,136905037275306),(1301,16242229475),(1303,118761685803158),(1304,13651108582383788974135),(1305,1695939),(1306,1117027414004408500),(1307,8486484158686758821927),(1308,12618036865013211848726),(1310,139104060407995),(1311,1058466323385409690),(1315,16913227971),(1317,1035930177266040893),(1319,14698537099),(1320,102816753819802),(1322,71032730812578761746538634),(1326,9187505471139035340972),(1327,16175136943),(1330,623996742093032377854448730280),(1331,623996742093032377855052742828),(1334,129207784136843),(1336,14351864145614343323654),(1337,981864992377716829),(1339,16175161517),(1340,118209245298823),(1343,8597218666330316988586),(1347,9298240006267967611082),(1348,8633913992245169733770),(1349,91277847263391892178780174),(1352,106665178685613),(1353,284758551601733291994249576486),(1354,136345884762167),(1358,118211393175753),(1361,136905372336297),(1362,12618009843415447429145),(1366,1135039609732268201),(1369,108202698242195238399959087),(1371,129207314800775),(1372,7158142929604531273862),(1373,120960977617083),(1374,927841585306451985),(1378,123314123386405014953541657),(1380,1085496718383251629),(1381,1139543212648267957),(1382,14430101639),(1384,10335928343),(1387,13893189807),(1390,13208332681418425950255),(1391,1058466322848465038),(1392,129207314800782),(1394,118205889552480),(1396,1139543212648317098),(1401,139102986346675),(1404,7627107077052457967525339046019156),(1407,139100838338653),(1408,990912328639144083),(1409,1058470170803527855),(1410,626466576730762746629197480078),(1411,3481963),(1415,130303873360014),(1416,842269349196808334),(1418,4722848400468722704410),(1419,916177787583101432530488442964),(1420,8633913992245169840270),(1421,1085496717980950733),(1422,1089975025887764626),(1424,8929066404872709161106),(1426,8929215044004330766538),(1427,120960977551547),(1430,129205167038618),(1432,132498466873393),(1435,11677589550),(1436,1080962878159519856),(1437,100063142223926),(1438,132506923630797),(1442,8929070911221921120426),(1443,1139544312226742453),(1444,113811198763143),(1445,13892968519),(1446,986406528444915883),(1449,13892149319),(1451,1035947225669820618),(1452,1058466323519676623),(1454,1026919682966642856),(1456,139104597401773),(1457,8670987648569691291822),(1459,1080977172481187894),(1461,1544785255830536266),(1462,139100771729578),(1465,1139543212648358115),(1466,1135039612953886923),(1467,132506990731433),(1468,1094477525197996179),(1469,139104396075184),(1470,819754099772031030),(1477,132502896591014),(1479,1116992769656299574),(1481,1058448728716075162),(1483,114852675792881974466011165),(1485,16107618358),(1486,12766061192959392145434),(1487,120410617757883),(1488,102816485294234),(1489,1094478076094660755),(1490,1053956124741828779),(1491,1058449279075868826),(1494,8486322025257252274310),(1495,896312544523829383),(1496,108203104088588605979025455),(1497,13893157039),(1499,12214460470),(1501,9298240006267967209642),(1505,8670987648019868237962),(1506,819708464468508697),(1508,109413622014098),(1513,103366643761299),(1515,626467483757186866425871523994),(1517,16175169711),(1518,96218677100583),(1519,76472970792326687394119834),(1520,98967590600800),(1521,128649974784079),(1522,1103514961828012178),(1524,15975159617400802197518),(1526,12766142253354638237722),(1527,873796744135131270),(1529,76473450488742895968469198),(1530,16106913871),(1531,13825351776),(1532,16107815008),(1533,8929066404873044705419),(1534,136905372786863),(1535,7158124910807975280774),(1536,13893132463),(1537,118211392954503),(1540,1058470171944542378),(1541,111829918476942290041921591),(1544,11437499272096421175334),(1545,1058472920723611849),(1546,1089987120515678387),(1548,1080932637562347579),(1552,120410684416142),(1553,9335174029561348718773),(1554,117659959222411),(1555,8707921672962785788108),(1557,1035927976296177703),(1558,9298244509316563935374),(1560,15503843463),(1561,12765583798204147130397),(1565,16107815024),(1566,16107815009),(1570,1026919682966675598),(1571,8412526042313250930856),(1573,102816149790859),(1574,7158178970498392998043),(1575,113262180704314),(1581,9335169527061367193780),(1583,873797845257437327),(1584,38690090862199910749888537),(1589,1135010472741126237),(1594,8634062630277010899082),(1598,1139539913509036205),(1599,1966286),(1600,96768768532615),(1601,16106922012),(1602,138553095626845),(1605,58639839069350577686372486),(1606,85221144526906),(1607,4888640139938535766528438799007911),(1608,131953878376506),(1610,136345952133148),(1611,1117012560865607769),(1613,119859250438202),(1614,11437733490063571353655),(1615,1053944579802652841),(1617,139100771778736),(1620,1053910490579599466),(1633,1139544862318485692),(1635,13355929156955920621615),(1641,16644751449),(1643,963883576465236046),(1644,128657222615129),(1646,139100570378413),(1647,96768768655499),(1648,128104850071694),(1649,64986920929199874894807174),(1650,118207835955342),(1651,8634058125027780444298),(1652,138552559222877),(1653,1085467577835462710),(1663,138546787393615),(1664,138552290541665),(1668,96768767614991),(1669,130305752514731),(1670,139103456174248),(1675,16175112368),(1683,1139544862251368629),(1684,103371201321300480420937750),(1695,124806650757288),(1697,102816686661805),(1702,136901815558313),(1705,8670843516337842946223),(1710,120410617364555),(1711,16175136937),(1712,132506654736553),(1713,16175128745),(1714,127005338452137),(1716,1058472918575866025),(1718,13356375050707324993643),(1722,4746653355894328173782950527434919),(1726,52781860118543),(1728,1058466873409659027),(1733,8892366571509669748870),(1734,8892366571509669814442),(1739,8855491099955487432747),(1742,963872581348958266),(1744,132506654941360),(1745,132503299317935),(1747,96768768688143),(1751,960671695881713977011655163933),(1752,131953543487662),(1755,1116994968679555130),(1756,1139543212648358057),(1757,16980517037),(1759,1117005963795832910),(1763,1135043453861503065),(1764,1135043453593067613),(1765,1135020362305347662),(1767,102816686710960),(1769,1135024762163830873),(1784,138546787524705),(1787,71032730817082911062605962),(1798,1135043452049530969),(1799,117654254460956)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57a0eec1ef1591 0x15a102c2830502 0x15e045821f03b6 0x133c0c986bd184d) (w 0x57c040857d00ae 0x6e416c815903e2 0x163400e849702ce 0x6f409a86ff004a)) (q (w 0x16bc0ee82050b16 0x15e04580390032 0x15c11e8d5f02bd 0x22c00c85af03ba) (w 0x14442d7853280af 0x10f202bc01900ae 0xcdc0a283a116d6 0xf8426e8b5713c6))) (q (q (w 0x14e40ed821f12fa 0x14cc24a80510166 0x162400e8001167a 0x942db84010b1a) (w 0x162c0de81670032 0x22c01c8057040a 0xc04324814480af 0x2acc25280d907c2)) (q (w 0x192c15388f71362 0x7fc298825305b2 0x6e42ee816f0326 0x12dc01c81350032) (w 0x5144f1843283bb 0xa8435e89b501a2 0x3e40df81f50c62 0x289c2798171066e)))) (q (q (q (w 0x8fc6e781db0a62 0x740ac817503ba 0x16242c686ff0002 0x4d402b84d102be) (w 0x1774102858b037a 0x22c01c8019004a 0x3da02bc01914ee 0x2d8c63f40f78506)) (q (w 0x8407cc1b91456 0x645b085730b1a 0x5162c580570976 0x1bc4350863b018d) (w 0x5140b083a11816 0x15cc2ea80010892 0xb145b085170abe 0x9400e8019009e))) (q (q (w 0x12ec2c68021011e 0x171c0c9414580ae 0x118420085b70dfe 0x5662c480010892) (w 0x2a940afc58b1855 0xf44323868d04a6 0x40ff83a102b2 0x3640b580b30b12)) (q (w 0x177406381f300a2 0x7400c804f0372 0x1634010808f004a 0x15c0a280f70976) (w 0x2cc0af89b082b3 0x196c3508c3300a2 0x13c0ff83a11312 0x3641538025003a))))) (q (q (q (q (w 0x3dc0ac82d9018e 0x1634010808f028a 0x9dc02b81610976 0x8407c8018828b) (w 0x51402b84bb0b1a 0x24ca02bc58b0b12 0x24c417f836b0952 0x175466183d70362)) (q (w 0x36e4100850f1326 0x15c4de8019137e 0x644de850f07da 0x238a07cc057137e) (w 0x26d4068843b0866 0x2040c986311336 0x76c0f781f102ca 0x17545bd8cc30892))) (q (q (w 0x143c01289c10372 0x2ba40b880f913aa 0x26f44df8933066e 0x19ea0a2c01900ae) (w 0x640dc8145057a 0x51602b89bd137e 0x644de80b91a19 0x2e60a28057137e)) (q (w 0x2e45bd8b4711a1 0x143c07c81451456 0x6402b89bf137a 0xebc5ed89be8033) (w 0x202bc5dd0032 0xc74059812f044a 0x270400e802119a6 0x238c2cb8051004a)))) (q (q (q (w 0x6c417f88e1079e 0x7b41348d1716f6 0x26b411c8da30a32 0x641d7851b119e) (w 0x368402b89bf0bba 0x177400c83af03da 0x26b411c85d3137e 0xebc02b851b119e)) (q (w 0x2e64df85dd0032 0xebc0128d750591 0xffa07cc5dd0032 0x940a78c810066) (w 0x177400c83af03da 0x51407e805e828b 0x266c19f83bf003e 0x2e407c802f0296))) (q (q (w 0x6c44678da30472 0xebc0f68b7b135a 0x15c28d85dd0032 0x7b44d68a21137e) (w 0x177400c83af137e 0x15e4c68c7e805f 0x177400c83af03ca 0x1d205cc02f0116)) (q (w 0xebc0288cdd04d2 0x22c02785dd0032 0x2e40b88025005e 0x1d6017808b011e) (w 0x353403a8c2302b9 0x22c2ee8019075e 0xbc0458169005e 0xbc16b8a5c80eb)))))) (q (q (q (q (q (w 0x264c2ee8019075e 0xebc6a6815c8173 0xbc04585dd0032 0xf4c2c584d681f3) (w 0xebc6a6846310ee 0x14542e985dd0032 0xbc04580750ba2 0x2e401780f90af6)) (q (w 0x30240e58ae081f3 0x641d78c3d028b 0x2fda0a5c6ff0bba 0x1bfc0a5888d028a) (w 0x177400c83af05b2 0x1d4017808b0172 0xdac02d402f81f2 0x6dc49684f70baa))) (q (q (w 0xbc0f281850a2e 0x177400c83af00ea 0x16e2a68000805f 0x31fa03acb7b137d) (w 0x641d7808b00e2 0x7205cc0750bba 0x3e6012858d028e 0x23c0a2c5dd1431)) (q (w 0x4ac15e82a701f2 0x2e40ea817103ae 0x22c01785890002 0x177400c83af00ea) (w 0x641d78025001e 0x1d601782d50bba 0x80205cc2d5005d 0xebc05c89bf02da)))) (q (q (q (w 0xaf403a85dd0032 0x51e2c680f9805e 0x13a44c6834503ed 0x29c401f817f0332) (w 0x40c13585710dea 0xe8c05989b10c22 0x1440a3801d060a 0x24f4506854b05be)) (q (w 0x196432b88f7160e 0xa9c2dc80251312 0x7fc05c859f057a 0xebc2c581cd08fa) (w 0x405685dd0032 0x3e404582c50b12 0x1bca01fc075005e 0x17dc2b881770a42))) (q (q (w 0x40c09c8a710dea 0x54c2cf82a70b72 0x162c0e6847d03fe 0x5742c48001015a) (w 0x35403a82c3058a 0x22c063803f01a6 0x29c209cc02f01f2 0x5dc36085f7060a)) (q (w 0x94c0a2864f020a 0x7fc0a982a70272 0x17742c581cd08fa 0x1d42c48001015a) (w 0x14405980d301aa 0x22c0ae80c7007e 0xbc16182c501f2 0x20e42f6882a8273))))) (q (q (q (q (w 0x238420084d4828f 0x185c0be85f50196 0x192c3268647160e 0x4e4113822b0c22) (w 0x11f407680f7091e 0x4056858b039a 0x34403a81210b12 0x2cc0a380d902c2)) (q (w 0x574063803f00a2 0xb0c16280f90116 0x5c402b403f805e 0xa9c3798609051a) (w 0xebc2c4800103fe 0x3e404585dd0032 0xfa02bc0b9005e 0x7fc02b85470abe))) (q (q (w 0x2b42c581cd08fa 0x3e404585890002 0x9407c829700ea 0x2704045804e807f) (w 0x23a01fc03f004a 0xbc15e803f0116 0xbc15e803f025e 0xfe5108aac805f)) (q (w 0x12ea027c02f1379 0x177400c83af03da 0xbc25d4057805e 0x3634388804e80eb) (w 0xebc012805700ea 0x13a02bc5dd0032 0x2a8c11f408f8b12 0x641d781ed005e)))) (q (q (q (w 0x28e2056c04f0bba 0x1c404e89290736 0x1a4c62f80fd01fe 0xa34095865b03ae) (w 0x7fc0a28da30476 0x2cc056816f058e 0x42c681bd003a 0xa9c0d5808f0b16)) (q (w 0x7b402b8171004a 0xe42ee8019075e 0x1d4028802f02ce 0x42429b402f809e) (w 0xbc4d68d4d0502 0x641d7807503da 0x6602b804f0bba 0x216c3a083891121))) (q (q (w 0x2de4000402f80e2 0x23a403188528073 0x14603b8856809f 0x6c13a858d19ad) (w 0x15e045877910ba 0x1c7c13a840b052d 0x18c05380a10e42 0x22c01281b900ae)) (q (w 0x15c6be884c80af 0x19d202bc1b91b62 0x6420d8c6115fe 0x106c333874300eb) (w 0x1c9c39a80450e3e 0x940dc80630142 0x372c1c540778002 0x1d541398075004e))))))) (q (q (q (q (q (q (w 0x6c3f5884d1b7e 0x944a382d500ee 0x1654000402780ae 0x1de105800080af) (w 0x160a047c55d0001 0x248c00040a18a7a 0x2b629e8486814f 0x85a05cc5530001)) (q (w 0x6423c40c78a7a 0x3de00c85ac81db 0x16a207cc0190b4d 0xee400041098032) (w 0x4e61db8000825f 0x17120a2c55b0001 0x642e041478032 0x56600c85c28297))) (q (q (w 0x28aa0aec53d0429 0x14f451a415f8a7a 0x59e00c867482c3 0x25b20b4c01912cd) (w 0x64405416b8032 0x5be00c85e082db 0x1c520bac0190e2d 0x6448c41858032)) (q (w 0x6ae00c87188327 0x2be20d8c0190d09 0x643de41b78032 0x6fe29e8b24837b) (w 0x1c6a0e5c56d0001 0x14f450241cd8032 0x7be00c883283bb 0x2c820f8c01905d5)))) (q (q (q (w 0x14f45fd41f38a7a 0x80629e858483ef 0x23e2102c53d077d 0x2e8c000420b8032) (w 0x85600c862c8427 0x316a10bc53d1151 0x14f43d6421b8a7a 0x87e1d98000843b)) (q (w 0xdd2112c01909c1 0x640ab42278032 0x8ae00c89dc82af 0x25e2117c0190db5) (w 0x640d342318032 0x8ee00c8466834f 0x11c20d1c0190345 0x644f6423d8032))) (q (q (w 0x93600c89f4847f 0x98a127c0190725 0x14f437542558a7a 0x97600c827e84b3) (w 0x143212fc53d084d 0x14f436342638032 0x9ee00c88fa84cf 0x96a13fc019172d)) (q (w 0x642da425b8a7a 0x7ae29e81ea8503 0x19da0a8c53d02a1 0x64189428b8a7a) (w 0xa5e00c883e8527 0x214dc53d1639 0x6433c429d9226 0x3a629e80e8855b))))) (q (q (q (q (w 0x2f92162c53d1689 0x6402042c98a7a 0x86610c80008083 0xd92168c019074d) (w 0x11c00042d78032 0xba629e82f8808f 0x98205fc019017d 0x14f405d42618032)) (q (w 0x3ae00c80ea8177 0x2c201bc53d006d 0x6437740b18032 0x33e067800085d7) (w 0x11aa178c53d069d 0xd400042f98032 0xc1600c8b14806b 0x2183c01918c1))) (q (q (w 0x643d7430b8a26 0xc4e29e8488861b 0x305218cc5010001 0x6417b431b8a7a) (w 0xb06160800085ef 0x62209dc0190275 0x6406b41898a7a 0x35e29e810a8033)) (q (w 0x9a000c0590001 0x24f40ba40278a7a 0x42e0668c7e80b3 0x224c2bb8b0f0ba1) (w 0x151c0d082a70abe 0x11f40ff824d02fa 0x42c445819d030a 0x8c3bf80d1111a)))) (q (q (q (w 0x1fc453c80e5101a 0x1ac2cb8889004a 0x6740b880408217 0x203408581ed0096) (w 0x943f8882d01ca 0x1fea085ca7901a2 0x14c44941a188da 0x7c1ff431d90e6)) (q (w 0x328c11c833f040a 0x345c53282c1188e 0x4fc0a48a7903da 0x3040198a910b1a) (w 0x7e6018c7f0016 0x300c00f805f18fd 0x2241d5401f80d6 0x7b414f8485100a))) (q (q (w 0x7c0c685ef05aa 0x7e53c806b0b36 0x4440f68b6d03f5 0x374070804b021e) (w 0xc62019c483031a 0x34fc1088d6902be 0x2e842418a910922 0x362a044c18d0066)) (q (w 0x7ec0f68b8b0b2e 0x63401983350112 0x28ba019c025003e 0x33fa044c2f30852) (w 0x5b44c2801b028e 0x4fe13186a50d4e 0x4fa102c31d04a9 0x278c0ce82051436)))))) (q (q (q (q (q (w 0x338453f8071169a 0x24e429c8d631546 0x7b468b8025054e 0x29740c18a7e827f) (w 0x7b468b80250992 0x84452882848423 0x4fc4d68a2114be 0x4da09fc1ed004a)) (q (w 0x28842fd41378142 0xcd4651862714a2 0x4fe0f68d17027e 0x9563f780531001) (w 0x1c44c3855919c5 0x9463f801f1802 0x64a09fc597027e 0x14e02984530da2))) (q (q (w 0x17ec1798d4d026d 0x941628183021a 0x22209bc2bd0d46 0x46c2c682ef01f6) (w 0x3440298949026e 0x1a2407289a30936 0x38423489d10066 0x67409f80dd003e)) (q (w 0xce2c688b8803f 0xa42029c05904a5 0x36422982b1044a 0x3ee4a187768113) (w 0x14032818f1759 0x4ac10f81d8826f 0x38c56882510c22 0x942071c3f317fe)))) (q (q (q (w 0x7fc0b4413f80b2 0x6ac23e852e831f 0x21cc2048880843f 0x1ab41318d28844b) (w 0x1f92160ccd30d26 0xbbe40a88131762 0x59a179c44902cd 0xc12191c80d1936)) (q (w 0x364156430583fe 0x1fc420082f2865b 0xcbe13a87f085e7 0x52a198cbb70035) (w 0xe420a5c2a709f6 0x1ffc19887710802 0x145428e81f88677 0x76c32181a0867b))) (q (q (w 0xcf40918ca30872 0x58411984fb0472 0xaf419f8a3d0abe 0x1fa43fa833b1002) (w 0x1fdc3f887ff0802 0xbcc00f858d0b2e 0x5c416b41618662 0x8e617a86b48343)) (q (w 0x159414784bd06e5 0x2c5c271817f02ee 0x1e543fb80a3043e 0x2c1c0ba8a0d07ce) (w 0xd6417686870356 0x136c3f387f31322 0x5de18f83dd0b2e 0x1fe4321864916cd))))) (q (q (q (q (w 0x1fa43fa832b02ee 0x190c5b341778fde 0x5fe3f487f516b2 0x249c2718d630145) (w 0xcdc5be817f0ff2 0x174c1a188f10586 0x5dc17f83d5075a 0x1fbc0ee84fb0472)) (q (w 0x1124228845708aa 0x9d40b38b071002 0x1fa43fa87ff0356 0x5843f283310802) (w 0x23d20b0c7710fe2 0x100413a88010116 0x5843b887f10662 0xebc0f6813c82c3))) (q (q (w 0x139c27186cb0146 0x13ec3fc83371a16 0x4f432281be827b 0xcc401081ab160e) (w 0x108c04581dd02c2 0x58459d87fb0116 0x1dc422887ef0892 0xcc42008166827b)) (q (w 0xcba09ec7f1027a 0x4f440087710802 0x25cc0ba413d8662 0x23dc0d54161887a) (w 0x5fe169887282ef 0xc3a0dfc01f0041 0xf2c10a41dd8812 0xe841844239873a)))) (q (q (q (w 0x83e18e820e851f 0xbe44b981890fe1 0x972161c01d02ea 0x80c448425d8742) (w 0xb3412a42d38eb6 0xbb61c4871e84ab 0x199a179c5610379 0x584441888104e6)) (q (w 0x91c17543098166 0xe840b085610cce 0x1d343ac87690ece 0x1d3c228832c848f) (w 0xc7e3a2875b0eb2 0x2034195c0b30c21 0x28340ba432d8fe2 0xcc607081f6865f))) (q (q (w 0x1cd219dccd71099 0x3b40c441e783ce 0x64a19ec6930d5a 0x30944d443418a8a) (w 0x1e0c4d28be08687 0x75c0a08217132a 0x334c15382b905aa 0x374038858b01e2)) (q (w 0x16641a18c3108d2 0xd1601083c30687 0x3141038c3d041d 0x940eb8149138a) (w 0x7540b885ef0686 0x3dc11d8880841f 0xb0c1348703063a 0x81c4d682c113c6)))))))) (q (q (q (q (q (q (q (w 0x14e406284c3096e 0x83c3888cd31a2e 0x5040a489c50152 0xd0c1a281d70bde) (w 0x3de012801d0042 0x3f46b08a51188d 0x81e0f68d17135a 0x345c1038d631271)) (q (w 0xd0c63f420783da 0x3de01080f7040e 0x50a103c4831aa5 0x83e07b8143966e) (w 0x8ee1f189850309 0x1bb415a8049043d 0x6140ad823b09fa 0x5b4352404988fa))) (q (q (w 0x49c3e5839e8477 0x48644381250242 0x231a092c4fd043d 0xa4062412782e6) (w 0xa61fd8025012a 0x23a461583991315 0x1a2409a820a818b 0x2fa20b9c9770cc6)) (q (w 0x13e115816f009e 0x91c18481a50fe1 0x48417f41a584aa 0x95609088e0848f) (w 0x4a15ac1211609 0x4843ce40138242 0xb0e09088f08583 0x2f5a17fc12117bd)))) (q (q (q (w 0x48462343098242 0xd160908c448687 0x17ea1a6c1211271 0x484399434f8242) (w 0x26090800886af 0xca21b0c12114b9 0x4845ae43298242 0xdae09084ec86cb)) (q (w 0x130a0e7c121039d 0x4840c043738242 0x89c0ff82708243 0x60601287f10562) (w 0x7fc2cb80190039 0x604449808b04e2 0x5ec1158c2b0efe 0x222c0ed81ed075e))) (q (q (w 0x203401287f10046 0x29c41548dae8033 0x7fc06a80d3044e 0x34e0968133060a) (w 0x20ac3d58c2b04e2 0xebc01287f1110a 0x2cc03d412d8046 0x9dc448875b00f7)) (q (w 0x1fc4011819d003a 0x25741134133804a 0x4b409981ff1822 0x5d449e83af1116) (w 0x1dfc01287f10046 0x13456883de825b 0x4ce0cc801119be 0x1ec04e81390039))))) (q (q (q (q (w 0x317c07f80fd1822 0x4cc0e981d50256 0x8dc4488175127a 0xb41a183611b46) (w 0x20b41348c9f0eb6 0x4b401287f10046 0x70204ec019101a 0x8c0fe82510166)) (q (w 0xabc54a40ff854e 0x5d40b7893d01fe 0x1fc401181d30256 0x2743ad82d9004a) (w 0x2764068019025a 0x945518711029d 0x3fc54a813e81ff 0x337c0268ad10256))) (q (q (w 0x2740cc80050022 0x4b401287f10046 0x460168019101a 0x7200cc98d17ed) (w 0x4ac12880b3056e 0x1d6c5fc807103ae 0x943f88175127a 0x44a016c80d0046)) (q (w 0x4ac0a782511446 0xb45fb807103ae 0x1fc40ba893d0eb6 0x8c008888d004a) (w 0x62016c11d101a 0x5d449e802d0266 0x943f8880d0046 0x38a00cc011111a)))) (q (q (q (w 0x22443983f30216 0x1fc4416801f101a 0xdc400d8071004a 0x4ac6b681d8805b) (w 0xb400e80b304a2 0x24f4304870902b6 0x5bc0b681850d42 0x224c49f819302ea)) (q (w 0x1d6c3bf80250fe2 0x222c1b8801b00e2 0xd140c78000805b 0x2cc40680110032) (w 0x943f8801d0042 0xdc400d80710eb6 0x24f464e8b188003 0x7fc0b4817515a2))) (q (q (w 0x40ce801f101a 0x6c03880250fe2 0x7b4049400186e2 0x940388001005a) (w 0x31d436c81008003 0x184625887301ca 0x400881ed00be 0x66000889318fe)) (q (w 0xd32016c00118fd 0x3dc35e80c91546 0x31d4548812f0136 0x7b4030801f10e6) (w 0x3f44a5802d0022 0x224c00c806500d6 0x660008025105a 0x6fc016c01118fd)))))) (q (q (q (q (q (w 0x2fd2000c0010032 0x1d4a00cc1bf0022 0x2f8202fcd4d059e 0x644af805f0392) (w 0x182454a827703fe 0x2034008802302de 0x1fc40dc81bf19ba 0x660008269004a)) (q (w 0x2b440b88bdd04a5 0x24f430480d1051a 0x7fc0ba816f049a 0x943f8880d0562) (w 0x6c3bf80191126 0x31aa02fc1b912be 0x2234092804902e2 0xdcc07b81ed1112))) (q (q (w 0xa1c00f8d4306d6 0x9a4445888500be 0x2a543bf80191126 0x1fc43ad826b04de) (w 0x257c00d8001004a 0x1fc454a82770372 0x9f2024c001004a 0x9a46a18be10572)) (q (w 0xb402483710002 0x31d2016c04906e2 0x39454983310736 0x222c18e82430492) (w 0x31d2024c84d0fe2 0xe8443980e50662 0xc0c02483410736 0x24fc10f4049909a)))) (q (q (q (w 0x263400d8aa302e2 0x162c444804906e2 0x7405981e91116 0x2a546a682c7003e) (w 0x47c00c811d0002 0x1d6c01287f1005a 0x943f88a9504ee 0x158410a40018002)) (q (w 0x24a00cc2df05c2 0xdda016c1ed00e2 0xb5c34181711b4e 0xb8416e82db0326) (w 0x17e1c4872a8093 0xcbc16f82e11461 0x196011827100c3 0x19603280db1005))) (q (q (w 0x19442282f30ea1 0x162c2cb88411046 0xd02032c27105be 0x22641182df05b6) (w 0x208c04480b30ea1 0x24e0308089833a 0x634188819b14bd 0x57c12080931006)) (q (w 0x129a049c0650112 0x1f2404ec13502ee 0x20c417082db0126 0xb6c04e409380ca) (w 0xa22071c83105c2 0x34241bb40ff8b1a 0x6ac1f38681094e 0xb8416e82db02ea))))) (q (q (q (q (w 0x6c02f882a8217 0x116404f405f8126 0x208c42287510eea 0xb7c00f81bf1056) (w 0x194418810b0127 0x8c024409f83da 0x20d40f6809f1006 0xf9c29f404980be)) (q (w 0x6c16d81750356 0x20c402f883505c2 0x12602482dd00ca 0x1243e482cd0139) (w 0xb8416d80651062 0x20c44d988408093 0xb8416d827104ee 0xb6c56e405f82ee))) (q (q (w 0xb3402f409d85c2 0x20c204fc0491072 0x2761f3809d0b16 0x210441881771365) (w 0xb6c010858d01b6 0x12441c82cd05c2 0x5d404e88408217 0x2114166809f0032)) (q (w 0x18200cc7c90216 0x6440187c9059a 0x6413880e28033 0x22200cc7c9059a) (w 0x3fa044c3710036 0x129c2a588410496 0x25cc1f38a0d1366 0xb7c17082db02ea)))) (q (q (q (w 0xdc400d80491072 0x182044c8310112 0x8c02f40618046 0x200c024883900c2) (w 0x14a448581148047 0x129c1bb812b00ba 0xf9c3408b070942 0xb7416d81750356)) (q (w 0x20e4418801905c2 0x8c044881f0092 0x12404980188093 0x1f9a00cc0650046) (w 0x224a00cc019004a 0xfe415a40238042 0xb0a024c3530706 0x31a02fc247075a))) (q (q (w 0x2e84004406195e6 0x1960c681ad1622 0x59a044c0c10185 0x29c15240938836) (w 0x6341b981d1189a 0x27662582070906 0x6e4012820f0191 0x23a04fc11d003e)) (q (w 0x3e415f855f0736 0xa54017868b11ba 0x338435786a50d52 0x35840d184b714fe) (w 0x27c04e800114be 0xdc44d6803b19a6 0x740df81ed0036 0x28840128191003e))))))) (q (q (q (q (q (q (w 0x3dc138402f83da 0x81c00f89fd14ce 0x23c1088538811f 0x6fc0178373135a) (w 0x10b401281ed0322 0x124c00d402f804a 0x142c565401b805e 0x10d40438696805f)) (q (w 0x6419c841d06ee 0x16600d8058810f 0x219a047c01b0475 0xe240f3409d87b6) (w 0x64a04fc01b0162 0x6c0b740e38036 0xbe01781ce81f3 0x84c5e9847d0341))) (q (q (w 0x99414040ff8036 0x42e44683dd0366 0x3392089c01b0d35 0x5b208ac05d0ac6) (w 0x23c05f411d8036 0x4bc06f84410892 0x67444688bf10d6 0x6c0b4408f84ee)) (q (w 0x4964c383ae823f 0x2fbc45681571b2e 0x22d4003800d002a 0x111c19b808f02c6) (w 0x4b600d80df0136 0x349c099cc191181 0x49445a8817044e 0x7d4096859902ba)))) (q (q (q (w 0x1c006801517de 0x26c06f8c3b02c6 0x261a092c01b011e 0x1b140d4412d81be) (w 0x162c30f88ad1316 0x56445f85030ad2 0xb14153890f028e 0x1edc59c819702a6)) (q (w 0xebc0b687091136 0x6ac47b88b51182 0x5ac3b141398036 0x162c00d886b117e) (w 0xaec07f88ad0b2e 0x1fec047800d0272 0x4e606f8163116a 0x75c1bc8a150969))) (q (q (w 0x22b209fc1e90282 0x22d419b813f01fe 0x213c4c3813881ff 0x545f781f50176) (w 0x112432a8007001a 0x111c19b820d1602 0x37c0b181250412 0x213a05dc08f0136)) (q (w 0xa4a09cc3350cc2 0x2eec1d78171022a 0x57c596813903f6 0x1c0478597115a) (w 0x31d410687fb088e 0x37c04d800d0176 0x29208ac01b024a 0x26c003800d002a))))) (q (q (q (q (w 0x3463a818d014b 0x29209cc0df0136 0x35a40af40a581be 0x149409c80a509ea) (w 0x8240478b2d1672 0x26c0068c750caa 0x8409280bb01be 0x142052c115024a)) (q (w 0x1fec149805d15c2 0x162c1d788ad0b1e 0x29415281711726 0xfda028c01b01be) (w 0x45600d820b0496 0x454180860306c5 0x111c435839b0a96 0x1a4c0be83370376))) (q (q (w 0x11f40c9818505ae 0xccc3fd858b115a 0x3402888b5046a 0x2941528171011e) (w 0x83a028c01b01be 0x37c0dc82a50306 0x282092c0a5011e 0x2ec10483d70b16)) (q (w 0x2a1c37f83bc8143 0xdec180830907de 0xec404d80710666 0x111c221837f0736) (w 0x1a4c43580df001a 0x2544c387b48137 0x261c1008c8a8273 0x23c00a8007024a)))) (q (q (q (w 0x26c1a981391602 0x284199412581be 0xd4c09c8b01024a 0x23c06f800d0136) (w 0xac430482b28137 0x7ac46086f309ee 0x91c12a854b0f12 0x346fb8c1308f6)) (q (w 0xec41cd808f102e 0x1e22050c015086e 0x255c092ca8b01a6 0x28409fc8b50356) (w 0x1edc21b837f00ba 0x23c40b81ff1136 0x50600d8019075e 0x1fec04d8125102d))) (q (q (w 0x22d41d7889b0f6e 0x58c0d589570b2e 0x6406f805d011e 0x4ca092c5990036) (w 0x54092894f05fe 0x6c0c9881701be 0x16f42ec88c0824b 0x157c19b84e709f6)) (q (w 0xe6c0a082eb0886 0x6ac1538b07024a 0x22d46cb82270b2e 0x23c40b81ff01be) (w 0x282092c01b075e 0x36041a98163120e 0x205c0ff80df024a 0x25409640a1811e)))))) (q (q (q (q (q (w 0xd4c012810a824b 0xed443580df0272 0x4b602e8c208217 0x346fb80a102bd) (w 0x4fc0858125011e 0x1edc09680250ff6 0x205c09283af1136 0x6c00c808f0216)) (q (w 0x34c0468a8a8143 0x8d43fd81ff0f12 0x6ac0ba8957127a 0x23c44d87b7075e) (w 0x37c0508163116a 0x23600c801b102e 0x2a4544812b00a5 0x58c006898700e2))) (q (q (w 0x7fc04680df0142 0x14e00d808f102e 0x1fea085c01b0309 0x37c04680530c42) (w 0x80407f808080a7 0x23c0b180ad0176 0x37c05084471602 0x5602980151522)) (q (w 0x1124028890f117d 0x2845808201054e 0xa844cd88c1011e 0x6c02980df002a) (w 0x8040528332802b 0x55c0b8891500a3 0x22d4006809b115a 0x14c22383371602)))) (q (q (q (w 0x2840b180150326 0x20600d808f01be 0x54580800d00a1 0x37c0298163011e) (w 0xb5c0b882a30142 0x2042cb88ad08fa 0x22d40298447066e 0x23c06f80a102c6)) (q (w 0x14663f80158036 0x59a029c3a101f5 0x6c15640818036 0x23e48b80ec811b) (w 0x245c0b3858d11b1 0x26e00d8051111a 0x2234028891702cd 0x14600d809b04ca))) (q (q (w 0x26e00d813500f5 0x70a050c01b0389 0x6c0e340a58036 0x2ee00d8250815b) (w 0x199a07dc01b04a5 0x6c38340ff8036 0x4ae00d816a824b 0x6aa096c01b02e9)) (q (w 0x6c0d841338036 0x4fe00c85fc8273 0x7320a0c0190cc9 0x640f841478036) (w 0x54e00d890e829f 0x8aa0abc01b02ad 0x6436b41598036 0x58e00c81a682bb))))) (q (q (q (q (w 0x59e00c801b049d 0x9ea0b4c01b061d 0x6c13a416b8036 0x5be00d829682db) (w 0xb420bac0191589 0x6427541778036 0x60600d82d682fb 0x3aa0c2c01b04c1)) (q (w 0x6c05840eb8036 0x63e00d82ea8163 0x12ca0c8c01b05f1 0x6c18341938036) (w 0x68600d83688337 0x13120d1c01b0619 0x6c09441a78036 0x6a600c82448253))) (q (q (w 0x1d20d5c01b05ed 0x6c0b940758036 0x13e00d804e82e7 0xd020d8c01b03b9) (w 0x6c0b041b38036 0x70600d832282c3 0x87a0e1c01b063d 0x6c11c41c58036)) (q (w 0x6600c80d2838f 0x24a03dc01b00f5 0x1a4335401b8036 0x24e0128cea80d3) (w 0x7ca023c277008d 0x31f416540d3804a 0x736012835c8393 0x35a0e7c35100c9)))) (q (q (q (w 0x62443040d7857a 0x3de00f80f68313 0x1b320e8c3dd0679 0x293c0888a4f1b02) (w 0x150425541d3887e 0x2cc0cd811f01c6 0xd4c0e941d584e6 0x34402041d3956e)) (q (w 0x7661f2810c83af 0x24da0eec4030671 0x9dc0ce8843017e 0x1ab401289770082) (w 0x2594068844901c6 0x2e7c4a6894b0c0a 0x43417282e702e2 0xc0c27f80e283d7))) (q (q (w 0x7ee24e854683e3 0x206c6db83470e9d 0x11420d816a83fb 0x15840cd42018e82) (w 0x78a103c81b103a 0x4a43c4420b826a 0x2a405d41298f1e 0x83661581588177)) (q (w 0x9fa108c9f302d5 0x262109c4591436 0xca04cc1ed191e 0xce3b08cd90836) (w 0x8565278be310a9 0x5dc45a8bfd1155 0x21a442a8033070e 0x87c5a580ea843f))))))))) (q (q (q (q (q (q (q (q (w 0x1d8443480b30066 0x27e2075c0250ff2 0x1634075421f83da 0x5a410888b481d7) (w 0x22e413988ab043e 0x3ac01287f90ec2 0x1102115c5970066 0x184440a423581be)) (q (w 0x1a5445d833f0c9e 0x6f455282f30abe 0x1fe43b080b304e6 0x1ac58c41bd804a) (w 0x8d4344814901ca 0x8540de839b0882 0x22e4138822b10d2 0x64c352414981d6))) (q (q (w 0x52422480ed0106 0x22e4139803304e2 0x8ac43480b301d6 0x20e01287f90ec2) (w 0x14e453f81b51749 0x1a2418a8a648293 0x52401080471522 0x5dc45a88550192)) (q (w 0x20c455821f0362 0x20dc11588690166 0x22e413982150066 0x943fc876101d6) (w 0x2042288786808f 0xce019804710f6 0xe64654816d0f0d 0x163466c859f0e76)))) (q (q (q (w 0x3540bc8290808f 0xcfc03a8815054e 0x57445d8945027e 0x42c193855f0892) (w 0x66c0b5808102da 0xcc0a188970f66 0x11c45c841b04e6 0x1fe405580af0f0e)) (q (w 0x47a019c761004a 0x50437b856f0446 0x9cc0b583270107 0x11c45c80330836) (w 0x225c01287f90ec2 0x1e1c22c845708aa 0x11c45c841b0336 0x20401287f90ec2))) (q (q (w 0x1d8402388b90836 0x11c00d88b88157 0x3d44c4401b8ec2 0x185c4a280cb01de) (w 0x2be308864d0c8e 0x2bc40a82bd00e9 0x2ac00d84591176 0x9cc20d87870066)) (q (w 0x1fe43b080471172 0x60c0a1401b804a 0x11e58881428067 0x1fda055c1ad0285) (w 0x2be3f587ef028e 0x6a2032c0650285 0x1424190828f0c4a 0x32e07180810d26))))) (q (q (q (q (w 0xaaa06ac9e30101 0x4b4059897302c2 0xec0a140af815e 0x3ae58181428077) (w 0x2b2077c1db0421 0x228a07ac1050206 0x1bc0344103845e 0x41612a81d280d3)) (q (w 0x21ca08fc44903a5 0x2a7402f413f8346 0x540348ae080bf 0x104c20b8162802b) (w 0x474384844f024a 0x3b4192816280d3 0x2fe08f80be824b 0xd4c28786b30209))) (q (q (w 0x5260008142820b 0x2eb200dc01b1115 0x55a0aec383175e 0x292c4594157866e) (w 0x134c03c829282c3 0x1584034407982f6 0xc045ba837a80d3 0xbbc4098add096e)) (q (w 0xcdc02f4163899a 0x28c0a880c909d2 0x28e0b881d680bf 0x95a027c1db009d) (w 0x5de5f986b705ea 0x1220bccdb70381 0x57c0648b6300e2 0xdbc05f89108093)))) (q (q (q (w 0x2d8a05fc0490b2e 0xd4c37f818395ae 0x54036828a8327 0x64c05f80510cd6) (w 0x9464881ef0d4a 0x36dc1034015949e 0x28c26f40bf8e9e 0x9b2051c353147e)) (q (w 0x60a0d1ccd302da 0x68c094418386a6 0x60c0af858b0b2e 0x5c426f4015802a) (w 0x3642458041066e 0x1a846698c95192e 0x4ec04741a981c6 0x4ee0d48178811f))) (q (q (w 0x16341b7840b0385 0x1ab4047813b0353 0x9cc195413b81c6 0x5ba0d6c8810eb2) (w 0x23520d8cdc70eee 0x14c3ac41b58b2e 0x3214707840b1ba6 0x1df43b5814e80a7)) (q (w 0x5600a813a829f 0x22442cb812b06dd 0x7fc01281930092 0x334c07f4049901a) (w 0x162c2cb8891152a 0x124449818302be 0x257c0d040498eb6 0xdbc2cb88891856)))))) (q (q (q (q (q (w 0x224454a812b1822 0x3e4327880d03fe 0xdbc5ce84f88257 0x5c4095858d0dfe) (w 0x9407180410d42 0x21cc1b8875b101a 0x54406804902fe 0x10622c827e802b)) (q (w 0x2632024c92f0331 0x134a095c071068a 0x50c6638bb10a56 0x157c69380490256) (w 0x3e44bd847d0a8e 0x56c0968a0d07ce 0x4ae0ff8a4f0216 0x1b402481a11821))) (q (q (w 0x22fc335855f04e6 0x4ac2a380510ec6 0x6c2cb88f308fa 0x4b450680f90c9e) (w 0x5464881ff149e 0x3f44f88bfe8093 0x1104479814301be 0x6ac1cd847d02f6)) (q (w 0x249c2af818f0a8e 0x334c040844912ca 0x32440ff8049006e 0x540968a0d0036) (w 0x11244934049949e 0x151c31e855f0102 0x162c479847d0256 0x32440ff858d006e)))) (q (q (q (w 0x4b4506801b0092 0x2b5c0a14049802a 0x122c18283370257 0x5e464b8c9501b2) (w 0x6a406cc0e30d42 0x38c3568049011e 0x102024c0150036 0x99c020cdf109fa)) (q (w 0x2fc0d181ff0b2e 0x283408e87090252 0x18f40b64129825a 0x163464180411182) (w 0x12438481291922 0x10600a801b023a 0x9e40bd801902b1 0x1eac3bf80010286))) (q (q (w 0x6c0208885101a 0x23a00acc7f002a 0x6746698081023e 0x9dc00a80e30d5a) (w 0x80200ccc7f002a 0xe643a0871f0972 0x23640b6404191e6 0x10602087891182)) (q (w 0x22440ce8cd302d1 0x9c454a888d1112 0x6600a801904ee 0x1d02024c19d19a5) (w 0xe6408188f302ce 0x16e408e86f90092 0x6743e0408f802a 0x157c2248917124e))))) (q (q (q (q (w 0xe240cd808110ae 0x1d8c39e88d9117e 0x10400c8015011e 0x23e00a82708083) (w 0x5600a82770082 0x6c0bd808f0419 0x40a18279101a 0x601280150032)) (q (w 0x330a00ac99f0261 0x540af805b0f3e 0x10600080198a1e 0x325422c80a30361) (w 0x3e430481ff1b8e 0x11240e989e280b7 0x23e07186ad01da 0x16e047805b19a5))) (q (q (w 0x28e0588e0d047d 0x2fc07186ad00b6 0x334c04780b080b7 0x47e020805b033a) (w 0x302406680df03b1 0xdc45278a3f16c6 0x4a62c68d9c819b 0x16341b7818300a5)) (q (w 0x104047812903fe 0x47a029c15f023e 0x27c19d41298b1a 0x4c61b7809f8162) (w 0x9dc02080530252 0x2dcc00a4041823e 0x12c45ff8b6280a7 0x37c07e8adf062e)))) (q (q (q (w 0x293c52382fd13ce 0x9740d640df86a6 0x334c0a781d10c9a 0x136c05f859706de) (w 0x32141b882710932 0x4020805301be 0x1b0a05fc0410b16 0x8fc0fe86a503fe)) (q (w 0x2b2c66184490abe 0x5469f8d0d08f6 0x9c46dd808b1b72 0x16c05f80010082) (w 0x1042c5804104e2 0x84416a8074802b 0x1d3c40d8db704e6 0x2632020c0010116))) (q (q (w 0x35740c0405b83da 0x4b4506854b0736 0x256c03a875e817f 0x34415380bf08fa) (w 0x50c0bd8305044e 0x3240cc83dd00b6 0x22c6dd8025149e 0x94016407583fe)) (q (w 0xc1403c845a805b 0x3b4355802d0286 0x25ec020807501b2 0x6c07180f90d5a) (w 0x1d600a80010116 0x59402280ef0e81 0x3e44bd817b00f2 0x2cc1398082808b))))))) (q (q (q (q (q (q (w 0x22c422a83950336 0x1143c287390ebe 0x20437c83670206 0x16c0a18041023a) (w 0x6741b78ba519a6 0x16e46dd808b00ea 0x16e00080150036 0x940b1802d0285)) (q (w 0x136203ac12d07ce 0x1c452f803f185a 0x2cc40e2407983da 0x20e0bd84d31762) (w 0xb40a1822702c2 0x400d807503fe 0x4b41f380f912f6 0x5b203ac01500b6))) (q (q (w 0x36640e87731b6e 0x76c6e382131929 0x3e44bd84d3008a 0x11606c811d0e12) (w 0x1e1446a816d1165 0x6c03c8143008a 0x9dc00a805b0002 0x9404c404580ea)) (q (w 0x16e00a80011b76 0x89c04180f30f09 0x6c02d8143060a 0x4b41f380f912f6) (w 0x7fc07186ad047e 0x54000808b189e 0xafc3aa405b808a 0xe6c0bb4075954a)))) (q (q (q (w 0x6440ce836f00ea 0x8fc224805b0092 0x9407186930d5a 0x40458015008a) (w 0x16e2c68e0e8093 0x182414682b11a01 0xaa03ac1ff01f2 0x50c0f68025007e)) (q (w 0x16a015c17102f6 0x4c201fc0b100ea 0x28c015803f033a 0x12407186ad189e) (w 0x5400d8001008a 0xfe0da8cd28057 0x27943c182590ef9 0x109415380f30196))) (q (q (w 0x165c182822706de 0x358c016803d0286 0x40c0408a331862 0x126400d8371007e) (w 0x47437c80151b76 0x9c4045804103fe 0x334a020c0010056 0xbb43aa40458b2e)) (q (w 0xdbc02dcaa50093 0x54435b85970736 0x8fc22480450322 0x38c34986ad0082) (w 0xac138808b002a 0x7543a240418002 0xc14113836f01e6 0xb40ff81430b2e))))) (q (q (q (q (w 0x3640408dc904e2 0x10424c801b007e 0x162c00080150056 0x1ab405140158056) (w 0x10400a858b01c6 0x6400840158056 0x8140668cd28033 0x224c158815f01fe)) (q (w 0xae448877f101a 0x41c03d849f02d5 0xac0ce836f19a6 0x38c07c86930c9e) (w 0x2a5444888890eb6 0x9340c1817e8057 0xac13b880d02be 0x6444982b10022))) (q (q (w 0x422015c77f101a 0x7fc2b08c1103f6 0xdbc1818106805b 0x224454a802d033a) (w 0x213444988890eb6 0x3e432780e30d26 0x4b4506811d0df2 0xb600c880d0056)) (q (w 0x7c407d805d0341 0x13e41b783370166 0x7fc14681710b1a 0x1824016827702be) (w 0xac42680f90c9e 0x222400c88930562 0x1dfc3ad8011101a 0x4602980108033)))) (q (q (q (w 0xdbc19689010405 0x9c44488a950b2e 0x6400888930b16 0x9400080150eb6) (w 0x460c681428003 0x50a00ac06f0285 0x6e4039401980d6 0xb60dc81968057)) (q (w 0x50a020c18b0285 0x1c40a1404583d2 0x1ae0f2814280a7 0x1ed2037c7530285) (w 0x2eb40a140718372 0x1d65d9814280e7 0x50a03cc1f70285 0x29540a1404b8096))) (q (q (w 0x20e4c3814280f7 0x50a04ccb490285 0x6e419940b19352 0x3360dc829c8197) (w 0x50a06cc1b901d1 0x2e9c0a140098012 0x3a65c9814281bf 0x50a076c1c90285)) (q (w 0xc440a1400f801e 0x39e0dc80e681df 0x50a079c3150285 0x24ec0a140fb839e) (w 0x3fe18c814281fb 0x50a081c5590285 0x6e406b41078242 0x4260dc81f881af)))))) (q (q (q (q (q (w 0x50a08fc9510285 0x8840a14121826e 0x7e00f81428253 0x50a07bc0f70285) (w 0x6fc0a141318662 0x4ee6b28142826f 0x2e6a0a1c15d0285 0x401287e9020a)) (q (w 0x1fe439387f1157a 0x23a082c001004a 0x41455e87f1178a 0x1fe43a687270fe2) (w 0x202082c001004a 0x1144012814f978a 0x1fc43a681050fde 0x41600080250ee2))) (q (q (w 0xd425b80930a71 0x1bdc3ff805f036e 0xe543fd81410116 0xe64224845708aa) (w 0x3c5e281cd0d96 0x1c9c3b887f10fe6 0x1a942dc87e90e9a 0x42c0ad811d0df2)) (q (w 0x94000810509b6 0x1fec04587fe806b 0x9404083990836 0xd43f7805f88a2) (w 0x1d3439387710fe2 0xca201ac0250002 0x358c4bb803d13ca 0xdc1cc87fb1862)))) (q (q (q (w 0x165c02f87ef149e 0x1fc401a8271027a 0x1fa43a687270ee2 0x53a01ac0250002) (w 0x1dc401a880108b2 0x9400087f10e9a 0x43f88727157a 0x6543af4001804a)) (q (w 0x201ac7550eb2 0x540884037850e 0xd4c0a181cb01d6 0x15c00080110206) (w 0x41a980eb02be 0x1e418d8c74807b 0x15e0008ba1054a 0x202fc2090001))) (q (q (w 0xae4000407780ee 0x4600880008117 0x2049c0a70001 0x38400040a781ca) (w 0x37606e800081c3 0x2072c29f0001 0xa8400040eb8546 0x4f61528000820b)) (q (w 0x2019c0330001 0xaf400040418082 0x50e15d80008283 0x20a7c1870001) (w 0x268c00041518532 0x1c6038800082b3 0x20aec1cb0001 0x26740004161965a))))) (q (q (q (q (w 0xe601c800082c7 0x20b2cbd30001 0x34c00041679412 0x1e603c800081a7) (w 0x32320b4c3350001 0x1ec0004037806e 0x11e023800080f7 0x20b5c84f0001)) (q (w 0x2c4000417796da 0x32e06580008163 0x2066c0cd0001 0x37c0004179858a) (w 0x3a6074800081bf 0x20bdcabb0001 0x2c9c00040ed81da 0x3be077800082ff))) (q (q (w 0x2055c0ab0001 0x24400040e781ce 0x60617480008123 0x20c1c70d0001) (w 0x3c40004187973e 0x62e0f9800081e3 0x2067c0cf0001 0xc2c00040fb81f6)) (q (w 0x63e4cd8000831b 0x207fc0ff0001 0x41c00041038206 0x860108000820f) (w 0x206bc0d70001 0x194c00041919742 0x42608480008327 0x208fc11f0001)))) (q (q (q (w 0x3dc000401f803e 0x4c6098800081ef 0x20cbc20f0001 0x36c0004137826e) (w 0x8e011800081b7 0x20ccc1bb0001 0x1bc004400180ca 0x4bc0674009808e)) (q (w 0x114079811f0126 0x104019818d069e 0x200417d87708083 0x5400440458ffe) (w 0xe40c8813d021e 0x56536807a8013 0x57c00a807900f5 0x123c24681a68073))) (q (q (w 0x19600f80c8808f 0x1be02980fb00e9 0x64000407986e2 0x2203dc12101fe) (w 0x1ec3578a4f0082 0x334a004c065014e 0x7ac0c94041803e 0x58c05881450032)) (q (w 0x61422480a90882 0x29c10c80410102 0x1ec00f801d0012 0x522004c065014e) (w 0x29c004806500f6 0xdc4090806e8013 0x10c1ad85d68083 0x1dc05c8d3f0a2e)))))))) (q (q (q (q (q (q (w 0x2ac0838d0d01ca 0x10400a81110032 0x48403d80dd0096 0x5600480650022) (w 0x8b41af836d0ba9 0x14c673801f0256 0x49c001812a8033 0x38c04086a1044a)) (q (w 0x34400e89e3003e 0xc404181510032 0x1d400f805307d2 0x2400a810301fa) (w 0x98a001c0150292 0xc09b811d0d4a 0x9400a81490012 0x33643d0809c8007))) (q (q (w 0x740998185160e 0x1cc5f78171019e 0xf43578a4f003e 0x14c1bf83370152) (w 0x26405380830052 0x2eea004c0a70106 0x110416085cd0076 0x57c18d80ed01de)) (q (w 0x1ec07480df0322 0x4605380030022 0x31d41cd805b001d 0x1a4c053801d0262) (w 0x24008801f01c6 0x522004c00304ee 0xe6c08a400f807a 0x4c40b880bf18ea)))) (q (q (q (w 0x1fc4053805703c2 0x7442683031116 0x7c07186931112 0x3c008800304ee) (w 0xc41f440098012 0x40c041800100ea 0x2ba000c01f00a6 0x46024800f8816)) (q (w 0x7c00e80090002 0xd200ac00304ee 0x38400c4031801e 0x21ec0ab812a8033) (w 0x7c00e808d10f2 0x278c13b80fd02e2 0x1e407e81510032 0x38406880090006))) (q (q (w 0x2343ac4035802a 0x74007813713c6 0xd400a80d10012 0x560018277003e) (w 0x1e407e81510031 0x23200cc0010206 0x7c00e801913c6 0x4068801510e6)) (q (w 0x600182770012 0x2d419281c7010d 0x1a0c35080b70166 0x38c0f081b30272) (w 0xe41d081471116 0x21cc3d588850fe2 0x9dc444884d0606 0x7400480150002))))) (q (q (q (q (w 0x163c001859f003e 0x1f406340018006 0x1143f840038536 0x5613880008013) (w 0xcc00cc0f704e1 0xa1416c40358002 0x540cb806b0286 0x7c00080350276)) (q (w 0x48c07b818c802b 0x46200ac001002a 0x38400080330252 0x400a801901ba) (w 0x42cc80010b16 0x86c0d7821c8003 0x2dec006802c802b 0x63c12f8357018e))) (q (q (w 0x52c075401982d2 0x8cc693401f89ea 0x292019c1230212 0x17401ac13312ae) (w 0x5c400181768073 0xee05080ad03b6 0xa4c01d817102c9 0x8c201ec141026a)) (q (w 0x23dc5d884b70dfa 0xdfc01340418266 0x31c03080031392 0x10e02e80d7012e) (w 0x62a022c14f01b1 0xac55c4049821a 0x5c401c404b8002 0xb201cc0eb01e2)))) (q (q (q (w 0x32c0c580c70246 0xac6728048805b 0x222a029c1810002 0xac0804057847a) (w 0x196006800100b7 0xe8422781dd085d 0x1da405b8385028e 0x1d343aa875f0eb2)) (q (w 0x1a4c00780310e8e 0x652018c0e30d42 0x21cc3ad88890166 0xbc018884d0fe2) (w 0x38c349858b0dfe 0x1fc402b888880d7 0x6040244057909a 0x7466981a480df))) (q (q (w 0x1541fe838280e7 0x293c5f780ca80eb 0x1c01640778002 0x1ee114842e80f3) (w 0x232a029c02500a5 0xa9c674880f02a6 0x12c01581051842 0x14c06d80730302)) (q (w 0x162c000802500de 0xb541a4818680fb 0xac082813d1842 0x36c039807d0096) (w 0x9403781810b16 0x16da015c0530002 0xf4c1eb84d10506 0x22c0bd801308ca)))))) (q (q (q (q (q (w 0x2c6c0328091012a 0x11c442401382c2 0x4c03589e3114e 0x840af8c7f0192) (w 0x1fc029801d0056 0x13a009c02500de 0x35c0b4800302e2 0x2ea001c0250002)) (q (w 0x4043f88c2b152a 0x34c024804d0146 0x3e432780e30d5a 0xc2c68001004a) (w 0xe009859718fe 0xc00680bd00b5 0x11402440038002 0x36012800101a6))) (q (q (w 0x94000858b00e5 0x15a015c00d0042 0x74006802b0022 0x4c00080250006) (w 0x4e40388ce8801b 0x6c42688730742 0x39c0128021003a 0x162c01840118002)) (q (w 0x39c03983130022 0x4b4506800d00fe 0x4c0018021003a 0x5aa001c0250002) (w 0x94287818f0592 0x2c6c1a489e6801b 0x28c61580ac8023 0x38c07c86ad12f6)))) (q (q (q (w 0x165c63f858d001a 0xb4080817100ba 0x9400080c10316 0x360018007000a) (w 0x76c1b280270069 0x13c4277801116ee 0x842c5807305e2 0x4663f8171004a)) (q (w 0x25ec009c0630159 0x3e442687351856 0x62c0b88011013e 0x3400e8021000e) (w 0xb40008003004a 0x40018005000e 0xbc63f4003804a 0xc2cb80a702be))) (q (q (w 0x1cd46158012800b 0x2f0c0b8823f109a 0x38400289e30b1a 0x25ec07186ad02be) (w 0x165c053800101f2 0x5e2002c0250006 0x94019858d002a 0x2fb442940078282)) (q (w 0x35c01d8061146e 0x1a8406880070086 0x9407c897b01c6 0x4fc2c6823e800f) (w 0x1400d800713c6 0x42cb80e30d5a 0xc05380dd01a2 0x21cc0078758800b))))) (q (q (q (w 0x278c039858b011a 0x29c0028021003a 0x94000800301a2 0x78c01e8b9a8007) (w 0x6407c803512f6 0x5a40c7817100be 0x40402e802501b6 0x1e1a98198800b)) (q (w 0xd45cd829303c5 0x17fa006c16702e2 0x77c0ba81250ad2 0x8c41c78415033e) (w 0x1ffc3a087670526 0x6d46e3804700d2 0x278c0b784db011e 0x47438480e30d5a))) (w 0x3e07c897b01ea 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1589294),(1,13826015347),(2,9334746138112886202415),(3,1058466323385409683),(4,12987642871349278072886),(6,5111761502371956351913610990444558),(7,2810231494173338560641541519677412393334726670),(11,13087326224),(12,76473450241022921867681839),(13,1917034),(14,14362787926),(15,114856623851011399696228468),(16,2072790),(17,14362312800),(18,183),(20,14161666199),(22,70728875755933253222948911),(27,10402971744),(28,846761402206388271),(31,16643833945),(32,72842023864860149641764878),(36,58639617559786961476042867),(40,16107331696),(44,311),(47,12148170899),(55,71031550058799867695775859),(56,128657021624367),(58,7933032290836351664267),(59,70730241053711877333508230),(60,70728875755928854975111215),(61,57491261000731415088767554085653643291),(64,6510313560),(66,111829881547431942942285874),(68,118211392782471),(70,517964540790104090),(71,1135036312605958232),(77,93696215596118192817561625),(78,126458199326809),(79,1135024767666757719),(80,1360113478899384334),(83,1794203),(86,1360112928808026126),(97,113809789468807),(98,1080990366620311591),(101,1053940179675463727),(102,70729318477786623937232943),(106,138553095626840),(110,1269907),(112,1269899),(113,428),(120,103364428980366),(124,432),(133,416),(134,873792345753075846),(135,873796743799586950),(136,124804368777350),(137,563003285842837578),(139,873791246241448070),(140,873793445264703622),(141,873797843311214726),(142,413),(150,420),(160,2072765),(166,1585335794821431325),(170,12765664863547799822362),(172,10402971738),(173,3416427),(174,120410080436338),(175,15436898419),(180,16979935386),(182,68725987016733),(185,4746653354684074017435684610555951),(187,16980000938),(189,14765744338),(190,1747451637511389201),(191,14765744330),(193,120960977658003),(195,14698561738),(196,103371201321300480420937783),(197,819748601005752435),(199,16980000922),(204,120410953302163),(206,1761394),(211,563013732344275036),(218,136353871085657),(232,129665337452049656940519479),(236,770195809891303502),(241,1080990361251618863),(243,5973401616),(261,8855473013534738472999),(267,76171477031524700146016371),(301,8670987648570161209459),(312,1892466),(315,2039922),(329,463901001343385614),(361,113648177191848884143054904),(393,1666451723256750181),(421,12175328513094859710491),(428,3187019),(486,120411087610010),(499,3449191),(537,1558296054712582170),(679,896344759624742164809917399114),(804,129207314800838),(810,120410617782426),(822,74962293200719308108980422),(841,3514711),(848,3514715),(1194,113809789468811),(1213,3547439),(1226,1135006073687965820),(1265,16913219677),(1267,1135027516312469658),(1286,3449203),(1319,14698537099),(1337,981864992377716829),(1354,136345884762167),(1382,14430101639),(1390,13208332681418425950255),(1392,129207314800782),(1394,118205889552480),(1449,13892149319),(1479,1116992769656299574),(1485,16107618358),(1496,108203104088588605979025455),(1508,109413622014098),(1527,873796744135131270),(1540,1058470171944542378),(1554,117659959222411),(1641,16644751449),(1652,138552559222877),(1769,1135024762163830873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2577496 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x2b941498171003d 0x3c3f888931112 0x942c6811d0e12 0x1c006852702be) (w 0x174002859702be 0x403780bd0202 0x160018089004a 0x19c02a8bc90705)) (q (w 0xdc401281d912aa 0x82c5cd400782d2 0x17c02e8019015a 0x5c400380f10072) (w 0xc0a08169031e 0x9400080f912f6 0xde41e683fe800f 0x60c0cc865508ca))) (q (q (w 0x32c087810100e2 0x2240008a4f00ee 0x25540338074801b 0x22401280490316) (w 0x14b45d8400f8006 0x2e6c06280a103c6 0xf9c07c897b00a2 0x2b745c74011825a)) (q (w 0x6d4336847d0602 0x4b41f380810b1a 0x2222009c0250036 0x4400987f10082) (w 0x2f44f1810100ba 0x165c003800d001e 0x404480050036 0x69a002c003004a)))) (q (q (q (w 0x13d410b899509f6 0x464539811102ee 0x43c08681170236 0x29c06e80e1006e) (w 0x140018acd0b1a 0x5cc5a98432800f 0x384068815914e6 0x29c07186a101ba)) (q (w 0x140038acd0b2e 0x1600180250002 0x96c32484b102bd 0x1e010835313ce) (w 0x38c04781d10fe1 0xd2c089400d93c6 0x5f41d0815506b2 0x102c201838f0eb2))) (q (q (w 0xc4c07186a11ba6 0x1ea007c12d141a 0xe840aa840f080e 0xc4c00788730eb6) (w 0x343508a0d03ce 0x741b880e3025a 0x8400389e309b6 0x1e0018025000a)) (q (w 0x360128c2512a9 0x94003802d0001 0x3e0018005001a 0x20454a82d30045) (w 0x12642c5803f0012 0x26012801d0042 0x1d341cc804100a1 0x20420581e7013a))))) (q (q (q (q (w 0x46012801d0036 0x1fc444480410a9d 0x17419b80090022 0x1c4080818719d2) (w 0x1be4352802100ee 0x6c085815b023a 0x1401280070002 0x334a004c00f0006)) (q (w 0x5604080138b16 0x543f880130311 0x38c349802113c6 0x4e0048005004a) (w 0x44444808510e5 0x7d45f7810100ba 0x3401080cb13c6 0x2834004800f0006))) (q (q (w 0x1c000801b025a 0x4c0128005003a 0x4003800d00f2 0xe0028003004a) (w 0x1df43ac840b0299 0x23435288731106 0x34405389e3023a 0x14010801d0006)) (q (w 0x160ce8003804a 0x9c2003c00304ed 0x16404d40098006 0x4440868c08801f) (w 0xd4c570815d00da 0x2242006c00d0006 0x3e3ad8889001e 0x9400e8021013d)))) (q (q (q (w 0x354053800d0023 0x746698009001e 0x400380050042 0x30c066400d804a) (w 0x29c008802906aa 0x11244f1817b02fe 0x334c004800f0102 0x1c0028021003a)) (q (w 0xc0128001001a 0x2004205816c8003 0x1fc40028021003a 0x9400087710e9a) (w 0x2001c00b0003 0xb94000400585c6 0x20841c48016800f 0xdec0008003105a))) (q (w 0x5000e 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h40 h55 h59 h61 h79 h80 h95 h96 h111 h123 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4049,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1251,Z2223,Z3331⟩,⟨⟨(R u1 Z417 1),Z4131,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 Z1433 96),Z2513,Z3684⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1746,Z2757,Z3862⟩,⟨Z1044,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3013,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4080,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1293 18),Z2257,Z3489⟩,⟨⟨Z471,Z4148,Z471,Z471⟩,(R (R Z1496 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3739⟩,⟨(R u82 Z909 82),(R u40 (R u34 Z1800 34) 40),Z2802,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u18 Z1081 18),Z2076,Z3082,Z3994⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4099,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1341,(R (R Z2325 u111 111) u125 125),Z3561⟩,⟨⟨(R u79 Z556 79),Z4164,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1535,Z2664,Z3792⟩,⟨Z950,Z1866,Z2922,(R Z3916 u72 72)⟩,⟨(R Z1152 u55 55),Z2117,(R Z3199 u61 61),Z4014⟩⟩,⟨⟨⟨Z306,(R Z4115 u112 112),Z306,Z306⟩,(R u123 Z1382 123),Z2363,Z3606⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1669 1) 34),Z2710,Z3827⟩,⟨(R u82 Z998 82),Z1904,Z2966,(R Z3935 u76 76)⟩,⟨Z1189,Z2174,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4054,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1267,Z2229,Z3339⟩,⟨⟨(R u1 Z426 1),(R Z4135 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1452,(R u34 (R u18 Z2551 18) 34),Z3704⟩,⟨(R u18 (R u1 Z840 1) 18),Z1769,Z2776,Z3873⟩,⟨Z1058,(R u40 Z2020 40),(R u127 (R u123 Z3045 123) 127),(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4084,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1306 18),(R (R Z2275 u76 76) u112 112),Z3500⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,Z1506,(R u123 Z2622 123),Z3760⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1813 34),(R u40 Z2871 40),(R Z3902 u72 72)⟩,⟨(R u82 Z1103 82),Z2088,(R Z3093 u59 59),Z3998⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4103,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1346,Z2329,Z3575⟩,⟨Z573,(R u63 Z1566 63),Z2678,Z3800⟩,⟨Z962,Z1874,(R (R Z2935 u59 59) u61 61),(R Z3921 u76 76)⟩,⟨Z1156,(R u34 Z2131 34),Z3221,Z4020⟩⟩,⟨⟨⟨Z342,Z4119,Z342,Z342⟩,Z1394,(R u63 Z2388 63),Z3633⟩,⟨Z664,(R u98 (R u65 Z1695 65) 98),(R (R Z2726 u55 55) u61 61),Z3833⟩,⟨(R u82 Z1008 82),(R u40 (R u34 Z1917 34) 40),Z2972,(R Z3939 u76 76)⟩,⟨(R u96 Z1213 96),Z2183,(R u63 Z3269 63),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4058,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1280,Z2233,Z3428⟩,⟨⟨(R u65 Z443 65),(R Z4139 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1471 u61 61),(R u98 (R u82 Z2577 82) 98),Z3721⟩,⟨(R u82 (R u65 Z866 65) 82),Z1781,Z2782,Z3880⟩,⟨Z1069,(R u40 Z2027 40),(R u127 (R u123 Z3055 123) 127),Z3981⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4091,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1319 82),(R Z2299 u61 61),Z3538⟩,⟨⟨Z521,Z4156,Z521,Z521⟩,Z1510,(R u123 Z2634 123),Z3764⟩,⟨Z926,(R u98 Z1839 98),Z2898,(R Z3907 u72 72)⟩,⟨(R u82 Z1113 82),Z2097,(R u123 Z3101 123),Z4006⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4107,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1366 u59 59),Z2333,Z3585⟩,⟨Z618,(R u96 Z1643 96),Z2691,Z3806⟩,⟨Z969,Z1886,(R u123 Z2942 123),(R Z3926 u76 76)⟩,⟨(R Z1176 u95 95),(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128),Z4024⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4123,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1403,(R u63 Z2399 63),Z3642⟩,⟨Z679,(R u98 Z1731 98),Z2745,Z3840⟩,⟨Z1023,Z1958,Z2991,(R Z3944 u78 78)⟩,⟨(R u96 Z1226 96),(R Z2193 u59 59),Z3318,(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4062,Z88,Z88⟩,Z1286,Z2241,Z3439⟩,⟨⟨(R u65 Z450 65),Z4144,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1481,Z2594,Z3733⟩,⟨(R u82 Z902 82),Z1793,Z2793,Z3884⟩,⟨Z1074,(R u40 Z2031 40),(R u127 (R u123 Z3062 123) 127),Z3985⟩⟩,⟨⟨⟨Z158,Z4095,Z158,Z158⟩,(R u82 Z1329 82),Z2309,Z3543⟩,⟨⟨(R Z534 u15 15),Z4160,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u96 Z1527 96),Z2652,Z3786⟩,⟨Z937,Z1854,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z3912 u72 72)⟩,⟨Z1129,Z2109,Z3177,Z4010⟩⟩,⟨⟨⟨Z261,Z4111,Z261,Z261⟩,(R u123 Z1371 123),Z2345,Z3594⟩,⟨Z628,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2697,Z3816⟩,⟨(R u18 Z985 18),Z1898,(R u123 Z2953 123),(R Z3930 u76 76)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2161 98),(R Z3229 u128 128),Z4028⟩⟩,⟨⟨⟨(R u40 Z363 40),Z4127,(R u40 Z363 40),(R u40 Z363 40)⟩,(R Z1420 u32 32),(R Z2458 u16 16),Z3661⟩,⟨(R Z693 u16 16),(R u98 Z1739 98),(R (R Z2752 u119 119) u125 125),Z3858⟩,⟨Z1037,Z1997,Z2998,(R Z3949 u78 78)⟩,⟨Z1239,(R u123 Z2210 123),Z3324,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4051,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1256,Z2224,Z3333⟩,⟨⟨(R u1 Z420 1),Z4132,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 Z1438 96),Z2537,Z3686⟩,⟨(R u18 (R u1 Z833 1) 18),Z1763,Z2762,Z3863⟩,⟨Z1051,(R (R Z2010 u111 111) u119 119),Z3015,(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4081,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1297 18),(R Z2270 u112 112),Z3493⟩,⟨⟨Z472,Z4149,Z472,Z472⟩,(R (R Z1497 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3756⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),Z2804,(R Z3899 u72 72)⟩,⟨(R u18 Z1083 18),Z2080,Z3083,Z3995⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4100,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1342,(R (R Z2326 u111 111) u125 125),Z3563⟩,⟨⟨(R u79 Z557 79),Z4165,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u96 Z1539 96),Z2665,Z3793⟩,⟨Z951,Z1867,Z2932,(R Z3917 u72 72)⟩,⟨(R Z1153 u55 55),(R u34 Z2119 34),(R Z3200 u61 61),Z4016⟩⟩,⟨⟨⟨Z310,Z4116,Z310,Z310⟩,(R u123 Z1383 123),(R (R Z2377 u78 78) u112 112),Z3613⟩,⟨(R u79 Z659 79),(R u98 (R u65 Z1689 65) 98),(R (R Z2721 u55 55) u61 61),Z3828⟩,⟨(R u82 Z999 82),(R u40 (R u34 Z1906 34) 40),Z2968,(R Z3936 u76 76)⟩,⟨Z1192,Z2177,(R u63 Z3265 63),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4055,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1268,Z2230,Z3341⟩,⟨⟨(R u65 Z434 65),(R Z4136 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1453,(R u34 (R u18 Z2557 18) 34),Z3716⟩,⟨(R u82 (R u65 Z859 65) 82),Z1777,Z2778,Z3874⟩,⟨Z1063,(R u40 Z2021 40),(R u127 (R u123 Z3049 123) 127),(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4085 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1308 18),Z2276,Z3508⟩,⟨⟨Z515,Z4153,Z515,Z515⟩,Z1507,(R u123 Z2628 123),Z3761⟩,⟨Z917,(R u98 Z1827 98),Z2872,(R Z3904 u72 72)⟩,⟨(R u82 Z1107 82),Z2089,(R Z3094 u59 59),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4104,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1355,Z2330,Z3577⟩,⟨(R Z588 u16 16),(R u63 Z1568 63),Z2679,Z3801⟩,⟨Z964,Z1875,(R (R Z2938 u59 59) u61 61),(R Z3922 u76 76)⟩,⟨Z1158,(R u34 Z2134 34),Z3222,Z4021⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4120,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1397,(R u63 Z2390 63),Z3637⟩,⟨(R Z669 u78 78),(R u34 Z1719 34),Z2732,Z3835⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),Z2978,(R Z3941 u78 78)⟩,⟨Z1215,Z2185,(R u63 Z3270 63),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1282,Z2235,Z3432⟩,⟨⟨(R u65 Z446 65),(R Z4140 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1473 u61 61),(R u98 (R u82 Z2583 82) 98),Z3722⟩,⟨(R u18 Z890 18),Z1789,Z2783,Z3881⟩,⟨Z1070,(R u40 Z2028 40),(R u127 (R u123 Z3056 123) 127),Z3982⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4092,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1323 82),(R Z2300 u61 61),Z3539⟩,⟨⟨Z522,Z4157,Z522,Z522⟩,Z1519,(R u123 Z2640 123),Z3773⟩,⟨Z934,(R u98 Z1840 98),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z3908 u72 72)⟩,⟨(R u82 Z1115 82),Z2102,(R u123 Z3106 123),Z4007⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4108,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1367 u59 59),Z2339,Z3589⟩,⟨Z624,(R u96 (R u80 Z1644 80) 96),Z2692,Z3808⟩,⟨Z970,Z1892,Z2947,(R Z3927 u76 76)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),(R (R Z3226 u125 125) u128 128),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R Z349 u72 72),(R Z4124 u112 112),(R Z349 u72 72),(R Z349 u72 72)⟩,Z1404,Z2436,Z3644⟩,⟨Z681,(R u98 Z1732 98),(R (R Z2747 u119 119) u125 125),Z3841⟩,⟨Z1025,(R u40 Z1959 40),Z2992,(R Z3945 u78 78)⟩,⟨(R Z1231 u72 72),(R Z2194 u59 59),Z3319,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4063,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1287,Z2242,Z3451⟩,⟨⟨(R u65 Z452 65),Z4145,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1490,Z2597,Z3735⟩,⟨(R u82 Z903 82),Z1795,Z2794,Z3885⟩,⟨Z1075,Z2064,(R u127 (R u123 Z3063 123) 127),Z3986⟩⟩,⟨⟨⟨Z159,Z4096,Z159,Z159⟩,(R u82 Z1331 82),Z2311,Z3553⟩,⟨⟨(R u79 Z550 79),Z4161,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u96 Z1528 96),Z2654,Z3787⟩,⟨Z938,Z1855,(R (R Z2911 u104 104) u128 128),(R Z3913 u72 72)⟩,⟨Z1132,Z2112,Z3190,Z4011⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4112,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,(R u123 Z1376 123),Z2348,Z3595⟩,⟨Z638,(R u34 (R u1 Z1663 1) 34),Z2700,Z3817⟩,⟨(R u18 Z986 18),Z1900,(R u123 Z2954 123),(R (R Z3931 u76 76) u112 112)⟩,⟨Z1182,(R u98 Z2163 98),(R u63 Z3235 63),Z4029⟩⟩,⟨⟨⟨(R u40 Z372 40),Z4128,(R u40 Z372 40),(R u40 Z372 40)⟩,(R u96 Z1421 96),Z2488,Z3670⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1740 98),Z2753,Z3859⟩,⟨Z1038,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3004,(R Z3950 u78 78)⟩,⟨Z1242,(R u123 Z2212 123),Z3325,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4052,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1262,Z2226,Z3335⟩,⟨⟨(R u1 Z421 1),(R Z4133 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1444 u76 76),Z2538,Z3697⟩,⟨(R u18 (R u1 Z836 1) 18),Z1766,Z2767,Z3866⟩,⟨Z1053,(R u40 Z2016 40),Z3016,(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4082,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1299 18),(R (R Z2272 u76 76) u112 112),Z3495⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z4150,(R (R (R Z507 u66 66) u76 76) u78 78),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3758⟩,⟨(R u82 Z912 82),(R u40 (R u34 Z1810 34) 40),Z2805,(R Z3900 u72 72)⟩,⟨(R u18 Z1087 18),Z2083,Z3088,Z3996⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4101,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1343,(R Z2327 u125 125),Z3572⟩,⟨⟨(R Z562 u76 76),Z4166,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u96 Z1541 96),Z2670,Z3794⟩,⟨Z960,Z1868,(R (R Z2933 u59 59) u61 61),(R (R Z3918 u76 76) u78 78)⟩,⟨(R Z1154 u55 55),(R u34 Z2125 34),(R Z3201 u61 61),Z4017⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4117,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u123 Z1387 123),(R (R Z2381 u78 78) u112 112),Z3620⟩,⟨(R u79 Z660 79),(R u98 (R u65 Z1692 65) 98),(R (R Z2722 u55 55) u61 61),Z3829⟩,⟨(R u82 Z1000 82),(R u34 Z1911 34),Z2969,(R Z3937 u76 76)⟩,⟨(R u96 Z1210 96),Z2179,(R u63 Z3266 63),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4056 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1273,Z2231,Z3397⟩,⟨⟨(R u65 Z437 65),(R Z4137 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1469 u61 61),(R u34 (R u18 Z2560 18) 34),Z3718⟩,⟨(R u82 (R u65 Z862 65) 82),Z1778,Z2779,Z3875⟩,⟨Z1064,(R u40 Z2025 40),(R u127 (R u123 Z3050 123) 127),(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4086 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1311,Z2280,Z3517⟩,⟨⟨Z516,Z4154,Z516,Z516⟩,Z1508,(R u123 Z2629 123),Z3762⟩,⟨Z922,(R u98 Z1828 98),(R u40 Z2878 40),(R Z3905 u72 72)⟩,⟨(R u82 Z1108 82),Z2091,(R Z3096 u59 59),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4105 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1363 u59 59),Z2331,Z3578⟩,⟨(R Z590 u16 16),(R u63 Z1571 63),Z2680,Z3803⟩,⟨Z966,Z1880,(R u123 Z2940 123),(R Z3923 u76 76)⟩,⟨Z1161,(R u98 Z2145 98),Z3223,Z4022⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4121,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1398,(R u63 Z2394 63),Z3639⟩,⟨Z677,(R u34 (R Z1729 u2 2) 34),Z2733,Z3837⟩,⟨(R u82 Z1011 82),(R u98 Z1937 98),Z2989,(R Z3942 u78 78)⟩,⟨(R u96 Z1217 96),Z2188,(R u63 Z3272 63),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4060,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1283,Z2236,Z3434⟩,⟨⟨(R u65 Z447 65),Z4142,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1478,(R u98 (R u82 Z2586 82) 98),Z3724⟩,⟨(R u18 (R Z900 u2 2) 18),Z1790,Z2787,Z3882⟩,⟨Z1071,(R u40 Z2029 40),(R u127 (R u123 Z3057 123) 127),Z3983⟩⟩,⟨⟨⟨Z139,Z4093,Z139,Z139⟩,(R u82 Z1325 82),(R Z2302 u61 61),Z3540⟩,⟨⟨Z528,Z4158,Z528,Z528⟩,Z1520,(R Z2643 u119 119),Z3774⟩,⟨Z935,(R Z1850 u104 104),(R (R Z2907 u119 119) u128 128),(R (R Z3909 u72 72) u112 112)⟩,⟨(R u82 Z1120 82),Z2103,Z3111,Z4008⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4109,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1369,Z2342,Z3591⟩,⟨Z626,(R u96 (R u80 Z1646 80) 96),Z2693,Z3809⟩,⟨(R u18 Z974 18),Z1893,Z2948,(R Z3928 u76 76)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),(R (R Z3227 u125 125) u128 128),Z4026⟩⟩,⟨⟨⟨Z356,Z4125,Z356,Z356⟩,Z1410,(R u40 Z2446 40),Z3647⟩,⟨Z690,(R u98 Z1735 98),(R (R Z2748 u119 119) u125 125),Z3842⟩,⟨Z1027,Z1969,Z2995,(R Z3947 u78 78)⟩,⟨Z1235,(R Z2195 u59 59),Z3320,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4064,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1288,Z2249,Z3452⟩,⟨⟨Z455,Z4146,Z455,Z455⟩,(R Z1494 u95 95),Z2598,Z3737⟩,⟨(R u82 Z906 82),Z1796,Z2799,Z3886⟩,⟨Z1076,Z2067,(R u123 Z3068 123),Z3992⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z4097,(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,(R u82 Z1332 82),Z2320,Z3559⟩,⟨⟨(R u79 Z551 79),Z4162,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u96 Z1530 96),Z2655,Z3789⟩,⟨Z948,Z1860,Z2912,(R Z3914 u72 72)⟩,⟨Z1134,Z2114,Z3195,Z4012⟩⟩,⟨⟨⟨Z300,Z4113,Z300,Z300⟩,(R u123 Z1377 123),Z2349,Z3596⟩,⟨(R u79 Z656 79),(R u34 (R u1 Z1666 1) 34),Z2706,Z3823⟩,⟨Z995,Z1901,(R Z2963 u125 125),(R Z3933 u76 76)⟩,⟨Z1185,Z2170,(R u63 Z3236 63),Z4030⟩⟩,⟨⟨⟨(R Z374 u16 16),Z4129,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u96 Z1425 96),Z2499,Z3682⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1742 98),Z2755,Z3860⟩,⟨Z1039,(R (R Z2006 u104 104) u111 111),Z3007,(R Z3951 u78 78)⟩,⟨Z1247,(R u123 Z2216 123),Z3327,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4053,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1264,Z2227,Z3337⟩,⟨⟨(R u1 Z423 1),(R Z4134 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1447,Z2539,Z3703⟩,⟨(R u18 (R u1 Z838 1) 18),Z1768,Z2768,Z3868⟩,⟨Z1057,(R u40 Z2019 40),Z3017,(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4083,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1303 18),(R (R Z2274 u76 76) u112 112),Z3496⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z4151,(R (R (R Z511 u66 66) u76 76) u78 78),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,Z1500,(R (R Z2620 u55 55) u59 59),Z3759⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1811 34) 40),Z2859,(R Z3901 u72 72)⟩,⟨(R u18 Z1094 18),Z2086,(R Z3092 u59 59),Z3997⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4102,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1344,(R (R Z2328 u111 111) u125 125),Z3574⟩,⟨⟨Z568,Z4167,Z568,Z568⟩,(R Z1551 u78 78),Z2673,Z3799⟩,⟨Z961,Z1872,(R (R Z2934 u59 59) u61 61),(R Z3920 u76 76)⟩,⟨(R Z1155 u55 55),(R u34 Z2126 34),Z3220,Z4018⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4118,(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1388 u95 95),(R u63 Z2385 63),Z3632⟩,⟨Z663,(R u98 (R u65 Z1694 65) 98),(R (R Z2724 u55 55) u61 61),Z3830⟩,⟨(R u82 Z1007 82),(R u40 (R u34 Z1916 34) 40),Z2971,(R Z3938 u76 76)⟩,⟨Z1212,Z2181,(R u63 Z3267 63),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4057,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1274,Z2232,Z3427⟩,⟨⟨(R u65 Z441 65),(R Z4138 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1470 u61 61),(R u34 (R u18 Z2561 18) 34),Z3719⟩,⟨(R u82 (R u65 Z864 65) 82),Z1779,Z2781,Z3876⟩,⟨Z1065,(R u40 Z2026 40),(R u127 (R u123 Z3051 123) 127),(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4090,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1316 82),(R Z2297 u61 61),Z3536⟩,⟨⟨Z520,Z4155,Z520,Z520⟩,Z1509,Z2630,Z3763⟩,⟨Z924,(R u98 Z1829 98),(R Z2881 u55 55),(R Z3906 u72 72)⟩,⟨(R u82 Z1109 82),Z2096,(R u123 Z3099 123),Z4004⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4106,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1364 u59 59),Z2332,Z3579⟩,⟨(R Z591 u16 16),(R (R Z1574 u15 15) u32 32),Z2690,Z3805⟩,⟨Z967,Z1881,(R u123 Z2941 123),(R Z3924 u76 76)⟩,⟨Z1167,(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128),Z4023⟩⟩,⟨⟨⟨Z345,Z4122,Z345,Z345⟩,Z1402,(R u63 Z2396 63),Z3641⟩,⟨Z678,(R u98 Z1730 98),Z2736,Z3839⟩,⟨Z1021,(R u98 Z1948 98),Z2990,(R Z3943 u78 78)⟩,⟨(R u96 Z1223 96),(R Z2191 u59 59),Z3317,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4061,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1285,Z2240,Z3437⟩,⟨⟨(R u65 Z449 65),Z4143,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1479,(R u98 (R u82 Z2587 82) 98),Z3725⟩,⟨(R u82 Z901 82),Z1791,Z2788,Z3883⟩,⟨Z1072,(R u40 Z2030 40),(R u127 (R u123 Z3061 123) 127),Z3984⟩⟩,⟨⟨⟨Z146,Z4094,Z146,Z146⟩,(R u82 Z1328 82),Z2307,Z3542⟩,⟨⟨Z532,Z4159,Z532,Z532⟩,(R Z1521 u32 32),Z2647,Z3784⟩,⟨Z936,Z1852,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z3911 u72 72)⟩,⟨Z1126,Z2106,(R Z3123 u128 128),Z4009⟩⟩,⟨⟨⟨Z249,Z4110,Z249,Z249⟩,Z1370,Z2344,Z3593⟩,⟨Z627,(R u96 (R u80 Z1649 80) 96),Z2696,Z3810⟩,⟨(R u18 Z983 18),Z1894,(R u123 Z2952 123),(R Z3929 u76 76)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),(R Z3228 u125 125),Z4027⟩⟩,⟨⟨⟨Z359,Z4126,Z359,Z359⟩,Z1414,(R u40 Z2449 40),Z3651⟩,⟨(R Z692 u16 16),(R u98 Z1736 98),(R (R Z2750 u119 119) u125 125),Z3848⟩,⟨Z1032,(R Z1984 u55 55),Z2997,(R Z3948 u78 78)⟩,⟨Z1236,(R Z2196 u59 59),Z3323,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4079,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1290 18),Z2252,Z3488⟩,⟨⟨Z460,Z4147,Z460,Z460⟩,(R (R Z1495 u95 95) u125 125),Z2604,Z3738⟩,⟨(R u82 Z907 82),Z1799,Z2800,(R (R Z3895 u72 72) u76 76)⟩,⟨(R u18 Z1077 18),Z2074,Z3071,Z3993⟩⟩,⟨⟨⟨Z194,Z4098,Z194,Z194⟩,Z1337,(R (R Z2323 u111 111) u125 125),Z3560⟩,⟨⟨(R u79 Z555 79),Z4163,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1533,Z2656,Z3791⟩,⟨Z949,Z1862,Z2920,(R Z3915 u72 72)⟩,⟨(R Z1151 u55 55),Z2115,(R Z3198 u61 61),Z4013⟩⟩,⟨⟨⟨Z303,Z4114,Z303,Z303⟩,Z1381,Z2361,Z3604⟩,⟨(R u79 Z657 79),(R u34 (R u1 Z1668 1) 34),Z2707,Z3826⟩,⟨(R u82 Z997 82),Z1903,Z2965,(R Z3934 u76 76)⟩,⟨Z1188,Z2171,(R u63 Z3246 63),Z4031⟩⟩,⟨⟨⟨Z406,Z4130,Z406,Z406⟩,(R u96 Z1427 96),Z2511,Z3683⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 (R Z1745 u66 66) 98),Z2756,Z3861⟩,⟨Z1043,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3010,(R (R Z3952 u78 78) u112 112)⟩,⟨Z1248,(R Z2218 u111 111),Z3328,Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
