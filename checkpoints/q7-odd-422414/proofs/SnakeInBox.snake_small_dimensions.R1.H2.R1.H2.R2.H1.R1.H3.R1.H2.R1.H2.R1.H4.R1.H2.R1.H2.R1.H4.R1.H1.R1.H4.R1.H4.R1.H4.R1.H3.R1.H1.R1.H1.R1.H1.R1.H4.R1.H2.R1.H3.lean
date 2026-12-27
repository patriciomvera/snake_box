import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2577961 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 12483076154) (lf 155659) (lf 155659)) (lf 8707709976289488486540) (lf 1728595) (lf 3227907)) (node (node (lf 113811198713999) (lf 15705350250) (lf 113811198713999) (lf 113811198713999)) (lf 16443220149) (lf 12765570287405265141786) (lf 3506491)) (node (lf 6107144219) (lf 811075) (lf 106994141370980030466244642) (lf 3178861)) (node (lf 1876141) (lf 8043708269824413548682) (lf 70926084153393) (lf 131951596797976))) (node (node (node (lf 4764917767) (lf 1876163) (lf 4764917767) (lf 4764917767)) (lf 26941189365777) (lf 6241820755) (lf 3178773)) (node (node (lf 7674638247921714299016) (lf 16912449650) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1515673) (lf 68725718605853) (lf 3342667)) (node (lf 981886983818403986) (lf 1630279) (lf 1612345298024710182) (lf 3309941)) (node (lf 3825606697) (lf 14832771277) (lf 63228563054643) (lf 131951865233436))) (node (node (node (lf 2885804043) (lf 13825261646) (lf 2885804043) (lf 2885804043)) (lf 16174686381) (lf 48934106587207) (lf 3195173)) (node (lf 1220629) (lf 102816283967642) (lf 123709890928797) (lf 3391835)) (node (lf 1288081172219478030) (lf 5436416071) (lf 130307900137643) (lf 3539327)) (node (lf 32438747488267) (lf 113813011087502) (lf 1908921) (lf 15033720928))) (node (node (node (lf 918828891648401546) (lf 15369715802) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816485367955) (lf 12691792317210438565960) (lf 3522863)) (node (lf 188423) (lf 139100906021021) (lf 778327) (lf 3359079)) (node (lf 352291) (lf 50033081294923) (lf 132507057873069) (lf 138548129792016)) (node (lf 8633913991695816810658) (lf 123709085573325) (lf 139104664527069) (lf 11677646894)))) (node (node (node (node (lf 1335431) (lf 131953878499386) (lf 1335431) (lf 1335431)) (lf 1360113478899417126) (lf 63227623530515) (lf 3350935)) (node (node (lf 927820697673220230) (lf 1876082) (lf 927820697673220230) (lf 927820697673220230)) (lf 170428060811302) (lf 120960977617098) (lf 3547567)) (node (lf 3959644179) (lf 1859779) (lf 860261) (lf 3375473)) (node (lf 3154452519) (lf 5436448843) (lf 13577380161132188794928) (lf 10940022812))) (node (node (node (lf 13355835527) (lf 15705071722) (lf 13355835527) (lf 13355835527)) (lf 62125695688721) (lf 5973385237) (lf 3244315)) (node (lf 3422773267) (lf 33539064422427) (lf 53332555702301) (lf 3490127)) (node (lf 10478164980977407000588) (lf 56630687899719) (lf 13282160193960214593576) (lf 3187075)) (node (lf 11879653543) (lf 44535523139599) (lf 1666395090623021106) (lf 11678277678))) (node (node (node (lf 5033517067) (lf 138552290541646) (lf 5033517067) (lf 5033517067)) (lf 132503030800529) (lf 12617996333166656897094) (lf 3326245)) (node (lf 10182981059645284720658) (lf 33539064438813) (lf 139103053717661) (lf 3539291)) (node (lf 1288081172219478030) (lf 7047094345) (lf 129207784521898) (lf 95667175669776)) (node (lf 90067113590792198824411146) (lf 44535523155985) (lf 70926889558125) (lf 15704342563))) (node (node (node (lf 1140973575) (lf 14630666330) (lf 1140973575) (lf 1140973575)) (lf 3825639475) (lf 15101272265) (lf 3408183)) (node (lf 10201784466) (lf 16980091053) (lf 12986944728738600517712) (lf 3506535)) (node (lf 1400995) (lf 58829174300683) (lf 139104396091565) (lf 95667712540696)) (node (lf 4094009387) (lf 132506252353743) (lf 139104597410012) (lf 15369355310)))) (node (node (node (node (lf 1597579) (lf 13826023502) (lf 1597579) (lf 1597579)) (lf 97318524510351) (lf 63228026183699) (lf 3547567)) (node (node (lf 10035389073414974177288) (lf 16107044966) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1515577) (lf 120410617757850) (lf 3260741)) (node (lf 6107389979) (lf 1745091) (lf 1908965) (lf 3539313)) (node (lf 6912532487) (lf 7315529805) (lf 132507057660081) (lf 113260167282716))) (node (node (node (lf 40133852274697) (lf 1597554) (lf 40133852274697) (lf 40133852274697)) (lf 97318524526737) (lf 16443416787) (lf 3522845)) (node (lf 12013707411) (lf 1414163272302936090) (lf 123709890978005) (lf 3359063)) (node (lf 12684861595) (lf 56630687883271) (lf 15638012073) (lf 3416479)) (node (lf 12416589993) (lf 100948774286038799349235726) (lf 16980549845) (lf 1597603))) (node (node (node (lf 11476787339) (lf 1876054) (lf 11476787339) (lf 11476787339)) (lf 3959857203) (lf 1777753) (lf 3309867)) (node (lf 954848893111279762) (lf 11658617006051033448476) (lf 6510338139) (lf 3375457)) (node (lf 15100780689) (lf 14564270279) (lf 62129722712109) (lf 9664380944)) (node (lf 96218878664843) (lf 53331750412305) (lf 70926889492541) (lf 933923))) (node (node (node (lf 43433863553039) (lf 15033221216) (lf 43433863553039) (lf 43433863553039)) (lf 12416622771) (lf 1008925627771322520) (lf 3522871)) (node (lf 48932092846103) (lf 12685090993) (lf 123709890961617) (lf 3309929)) (node (lf 10773348927599370633250) (lf 99740291233316286277107722) (lf 9298226494919463764140) (lf 113259898847256)) (node (lf 90673421238059478307651596) (lf 132505178579089) (lf 1056863) (lf 11677876270)))) (node (node (node (node (lf 1105927) (lf 14631329882) (lf 1105927) (lf 1105927)) (lf 96768768688270) (lf 119860996235458) (lf 3457291)) (node (node (lf 11879456911) (lf 15704408170) (lf 11879456911) (lf 11879456911)) (lf 12416622745) (lf 68725987057755) (lf 3211591)) (node (lf 120409073868947) (lf 1745101) (lf 56631493189671) (lf 3473779)) (node (lf 92370185240710) (lf 14027432139) (lf 132506990543024) (lf 10469810204))) (node (node (node (lf 900812294652559497) (lf 119860592590926) (lf 900812294652559497) (lf 900812294652559497)) (lf 11879702673) (lf 14564368533) (lf 3473695)) (node (lf 12013756563) (lf 102816351084699) (lf 139103053766869) (lf 3490135)) (node (lf 14832345229) (lf 113263121064130) (lf 1630362445917470794) (lf 3408255)) (node (lf 1400875) (lf 114912858300559) (lf 2007273) (lf 1335382))) (node (node (node (lf 13624500363) (lf 933974) (lf 13624500363) (lf 13624500363)) (lf 3959840787) (lf 53332287348761) (lf 3408175)) (node (lf 5838675991) (lf 16980091067) (lf 6376087639) (lf 3539297)) (node (lf 1843345) (lf 15638143177) (lf 110016824868412175078228012) (lf 9664512016)) (node (lf 129205167055019) (lf 62127843418129) (lf 14020102025498824900668) (lf 102266258800686))) (node (node (node (lf 5301723143) (lf 138553498501216) (lf 5301723143) (lf 5301723143)) (lf 12685090997) (lf 50033349713947) (lf 3326265)) (node (lf 1269787) (lf 12617973936) (lf 123709823844560) (lf 3441003)) (node (lf 1417385) (lf 129207314800843) (lf 62129722695761) (lf 10201374744)) (node (lf 15906218155) (lf 132506252353681) (lf 8657969249) (lf 113262180548666))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369453626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1433647) (lf 50033618231379) (lf 3260675)) (node (node (lf 113811198697611) (lf 16107044965) (lf 113811198697611) (lf 113811198697611)) (lf 9002857885867424759956) (lf 121510733439179) (lf 3522875)) (node (lf 50029725442067) (lf 1630403) (lf 125359560868002) (lf 3244397)) (node (lf 1876149) (lf 8634004080183119200394) (lf 13577380161132188991568) (lf 10201481240))) (node (node (node (lf 4765048839) (lf 835651) (lf 4765048839) (lf 4765048839)) (lf 62125695688749) (lf 7852433491) (lf 3277077)) (node (lf 1204243) (lf 12416524441) (lf 68725987057749) (lf 3359055)) (node (lf 981886983818403978) (lf 47834058006599) (lf 1908841) (lf 3342709)) (node (lf 7046832169) (lf 15906513101) (lf 1666395641519816786) (lf 10469916700))) (node (node (node (lf 5033287691) (lf 128656685744206) (lf 5033287691) (lf 5033287691)) (lf 132503030833297) (lf 48934106587159) (lf 3227941)) (node (lf 15944596496403) (lf 1548349) (lf 139103322218701) (lf 3440987)) (node (lf 157236471218198) (lf 5973286983) (lf 129758144512202) (lf 83572547584016)) (node (lf 58827831894059) (lf 1712209) (lf 16443580633) (lf 1335397))) (node (node (node (lf 918828892453707914) (lf 14630568026) (lf 918828892453707914) (lf 918828892453707914)) (lf 102266662445218) (lf 15101272277) (lf 3178801)) (node (lf 5838659591) (lf 12685058205) (lf 778319) (lf 3408231)) (node (lf 417827) (lf 58829979623499) (lf 139104127639757) (lf 85772107743256)) (node (lf 8633859947400709554314) (lf 132505178595533) (lf 139104664527037) (lf 119858445107246)))) (node (node (node (node (lf 1597575) (lf 12483182650) (lf 1597575) (lf 1597575)) (lf 1360113478899417102) (lf 63228026216531) (lf 3449251)) (node (node (lf 927837190414786698) (lf 16912449637) (lf 927837190414786698) (lf 927837190414786698)) (lf 170428060811286) (lf 120960977617050) (lf 3178821)) (node (lf 6107127827) (lf 11953940565911115726914) (lf 893029) (lf 3408241)) (node (lf 6912548903) (lf 6241755211) (lf 13577380161131920359472) (lf 95667980976156))) (node (node (node (lf 13356032135) (lf 16107044931) (lf 13356032135) (lf 13356032135)) (lf 62125695672337) (lf 7852499029) (lf 3391773)) (node (lf 5570256915) (lf 32439015923739) (lf 68725987057693) (lf 3539279)) (node (lf 10478164998020038606868) (lf 56630687948871) (lf 16175145161) (lf 3219847)) (node (lf 12416524455) (lf 44535523106831) (lf 2007157) (lf 12482723875))) (node (node (node (lf 80396297311661228071944203) (lf 14630469718) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 16174686353) (lf 12617996333166656897046) (lf 3309863)) (node (lf 86321931657363) (lf 68723570860077) (lf 139103053652125) (lf 3244381)) (node (lf 10537345169) (lf 7047159881) (lf 1941613) (lf 102264245534736)) (node (lf 90068884478223274941366282) (lf 53331750412361) (lf 70926889558109) (lf 15704809578))) (node (node (node (lf 43431850270727) (lf 138553095848026) (lf 43431850270727) (lf 43431850270727)) (lf 7852171315) (lf 123709622395033) (lf 3424567)) (node (lf 10201784454) (lf 16980091037) (lf 12987084341976450695256) (lf 3539303)) (node (lf 1466531) (lf 58829979607051) (lf 139104127393965) (lf 102264782405656)) (node (lf 7315234859) (lf 123709085573265) (lf 139104597409980) (lf 11677777966)))) (node (node (node (node (lf 1335443) (lf 704579) (lf 1335443) (lf 1335443)) (lf 96218744414351) (lf 102157552558725185994768402) (lf 3383707)) (node (node (lf 10035389090457605750796) (lf 933990) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 3825639449) (lf 1810525) (lf 3293509)) (node (lf 85232590957988797898440714) (lf 1679561) (lf 1941733) (lf 3359091)) (node (lf 88859811084653856798556166) (lf 5436448781) (lf 132506789224625) (lf 10469687324))) (node (node (node (lf 9740205152083657170950) (lf 16912449603) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 132503030849709) (lf 14295916693) (lf 3359007)) (node (lf 14161191059) (lf 1414162721943142426) (lf 123709890977997) (lf 3408215)) (node (lf 14832345243) (lf 98530627489893313900199942) (lf 1080992018976014504) (lf 3506557)) (node (lf 11879653513) (lf 12322848423588720623630) (lf 16980549813) (lf 13825064995))) (node (node (node (lf 13624270987) (lf 835670) (lf 13624270987) (lf 13624270987)) (lf 7717953587) (lf 53332287348821) (lf 3326251)) (node (lf 954862087519273109) (lf 12685107381) (lf 6510338135) (lf 3408225)) (node (lf 1843357) (lf 15638012103) (lf 68726792478797) (lf 119856431841296)) (node (lf 129204361732267) (lf 62127843434513) (lf 68727329366109) (lf 1335410))) (node (node (node (lf 3154239499) (lf 128657893703776) (lf 3154239499) (lf 3154239499)) (lf 12685058227) (lf 1794139) (lf 3178809)) (node (lf 10330573028832560988180) (lf 1548473) (lf 15101305049) (lf 3342697)) (node (lf 1384611) (lf 120410416455883) (lf 9298240007367613317292) (lf 10201251864)) (node (lf 11879686315) (lf 132506252353737) (lf 25636634718) (lf 138550143057966)))) (node (node (node (node (lf 1543626759) (lf 15033172035) (lf 1543626759) (lf 1543626759)) (lf 96768768655502) (lf 116562394103954) (lf 3244303)) (node (node (lf 14026940559) (lf 138554169589866) (lf 14026940559) (lf 14026940559)) (lf 1515701) (lf 53332555816989) (lf 3293511)) (node (lf 120409073868939) (lf 1876173) (lf 1612345848116297798) (lf 3506547)) (node (lf 1384489) (lf 14832738507) (lf 132506722107568) (lf 15369207836))) (node (node (node (lf 1006739467) (lf 123159127523406) (lf 1006739467) (lf 1006739467)) (lf 16174686383) (lf 16443482325) (lf 3490079)) (node (lf 14161240211) (lf 103366643826858) (lf 139103053766861) (lf 3539287)) (node (lf 8117414155484147122316) (lf 927851487757353094) (lf 1630362445917470762) (lf 3441023)) (node (lf 32438747504683) (lf 114363102478534) (lf 2007257) (lf 14630469667))) (node (node (node (lf 15944059559947) (lf 16912449622) (lf 15944059559947) (lf 15944059559947)) (lf 7718002739) (lf 48934106505241) (lf 3440943)) (node (lf 5838675991) (lf 103916399665309) (lf 6376087631) (lf 3162467)) (node (lf 123155772539024) (lf 15638012041) (lf 110016824881924623227781164) (lf 128652524994576)) (node (lf 129204361715851) (lf 62128917192777) (lf 14020102025498824769596) (lf 11677491246))) (node (node (node (lf 5301985295) (lf 835685) (lf 5301985295) (lf 5301985295)) (lf 12416622741) (lf 12765570287955625001034) (lf 3391803)) (node (lf 1946378259) (lf 581699) (lf 1859683) (lf 3457387)) (node (lf 1482921) (lf 120410416439435) (lf 62129722695729) (lf 15369175064)) (node (lf 12685025453) (lf 8265082710607389065360) (lf 3162371) (lf 12482953274))))) (node (node (node (node (node (lf 1138823) (lf 12483084346) (lf 1138823) (lf 1138823)) (lf 26941189316623) (lf 63227757764691) (lf 3293443)) (node (node (lf 113811198697607) (lf 16108003440) (lf 113811198697607) (lf 113811198697607)) (lf 3825623079) (lf 121510733373595) (lf 3244349)) (node (lf 50029725442059) (lf 1663171) (lf 1876069) (lf 3342701)) (node (lf 1026919682631073954) (lf 8634058123378647646346) (lf 13577380161132188991536) (lf 138548666662936))) (node (node (node (lf 79187223900077411688054791) (lf 1597542) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 26941189333009) (lf 6241853525) (lf 3326229)) (node (lf 3422740499) (lf 1531963) (lf 53332555767837) (lf 3408207)) (node (lf 1286173) (lf 56630151028807) (lf 62129454243913) (lf 3252619)) (node (lf 7046897705) (lf 15906611405) (lf 1666395641519816754) (lf 138548935098396))) (node (node (node (lf 2885902347) (lf 131955220676686) (lf 2885902347) (lf 2885902347)) (lf 11879653521) (lf 48934106488855) (lf 3260709)) (node (lf 29139004497941) (lf 33539064504349) (lf 123709890863261) (lf 3473755)) (node (lf 157236471218190) (lf 7047028807) (lf 129758144512170) (lf 85771570872336)) (node (lf 58827026554891) (lf 53331750412365) (lf 134155989614776) (lf 835619))) (node (node (node (lf 1171471) (lf 128657491050586) (lf 1171471) (lf 1171471)) (lf 98968060313746) (lf 123709622493337) (lf 3309875)) (node (lf 712727) (lf 16980091061) (lf 1843297) (lf 3424615)) (node (lf 811043) (lf 58829979639883) (lf 139104127639725) (lf 10200834072)) (node (lf 8633913990596238000266) (lf 123709085573321) (lf 139104664395965) (lf 123156980039726)))) (node (node (node (node (lf 1204363) (lf 138550948364346) (lf 1204363) (lf 1204363)) (lf 1360113478899384334) (lf 50033618214931) (lf 3482023)) (node (node (lf 927837190414786694) (lf 16913309820) (lf 927837190414786694) (lf 927837190414786694)) (lf 170428060712982) (lf 120960977551514) (lf 3195205)) (node (lf 3959644171) (lf 1646787) (lf 958565) (lf 3457393)) (node (lf 3154436103) (lf 7315497035) (lf 132507057856721) (lf 102265050841116))) (node (node (node (lf 7305658333200028598407) (lf 16107724912) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11216124826914660876304) (lf 14564368595) (lf 3440925)) (node (lf 5570453523) (lf 1414163272303001642) (lf 68725718491165) (lf 3277139)) (node (lf 10478164998020038606860) (lf 47834057990151) (lf 16175145129) (lf 3375485)) (node (lf 11342766217) (lf 43435743043599) (lf 68727329415221) (lf 12483584058))) (node (node (node (lf 13624254603) (lf 15033172054) (lf 13624254603) (lf 13624254603)) (lf 8855234388183685070992) (lf 12617996333166656798742) (lf 3162411)) (node (lf 99516339626131) (lf 68723570860061) (lf 8265136760400524181660) (lf 3342685)) (node (lf 1286297) (lf 7047028745) (lf 68727060930667) (lf 13087408144)) (node (lf 90068884532266470469812234) (lf 62127843434569) (lf 70926889558077) (lf 16107044899))) (node (node (node (lf 3154255887) (lf 15033213024) (lf 3154255887) (lf 3154255887)) (lf 4094107701) (lf 15101272217) (lf 3473719)) (node (lf 10134634630) (lf 139100905906333) (lf 12987084341976450695248) (lf 3178857)) (node (lf 1859747) (lf 99739700883462732043010058) (lf 9298240007368016167116) (lf 10201096216)) (node (lf 4094042157) (lf 132505178595473) (lf 139104597278908) (lf 128654538260526)))) (node (node (node (node (lf 1597587) (lf 1597526) (lf 1597587) (lf 1597587)) (lf 792729753094504590) (lf 102158438020455122562727954) (lf 3424519)) (node (node (lf 10035389090457605750792) (lf 16912449638) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3825541145) (lf 53332555817045) (lf 3342661)) (node (lf 120407060603019) (lf 1745097) (lf 2007269) (lf 3391859)) (node (lf 96218610196615) (lf 7315628109) (lf 132506990739664) (lf 119857237147676))) (node (node (node (lf 110512261243017) (lf 16913031292) (lf 110512261243017) (lf 110512261243017)) (lf 11879702697) (lf 14832836821) (lf 3408159)) (node (lf 12013723795) (lf 103916399648939) (lf 139103322218715) (lf 3424599)) (node (lf 121508719730843) (lf 98531217785703672605851654) (lf 1925227) (lf 3359103)) (node (lf 15637815465) (lf 12322848423588720590862) (lf 16443416757) (lf 13825761358))) (node (node (node (lf 11476885643) (lf 15704342614) (lf 11476885643) (lf 11476885643)) (lf 63225878454323) (lf 48934106603545) (lf 3522861)) (node (lf 1677910035) (lf 12685107373) (lf 6510338127) (lf 3490145)) (node (lf 1253521) (lf 14564335817) (lf 68726792478765) (lf 123154966773776)) (node (lf 129205167038635) (lf 62128917192781) (lf 68726792364093) (lf 16912449571))) (node (node (node (lf 5301723147) (lf 131956428636256) (lf 5301723147) (lf 5301723147)) (lf 12148170901) (lf 51133398278171) (lf 3211577)) (node (lf 12416393365) (lf 1548465) (lf 15101305041) (lf 3359083)) (node (lf 1417379) (lf 129206509478091) (lf 1974385) (lf 119856968712216)) (node (lf 12684992683) (lf 123709085524113) (lf 8658067569) (lf 12482797626)))) (node (node (node (node (lf 2617368583) (lf 15033983072) (lf 2617368583) (lf 2617368583)) (lf 96218677297294) (lf 1744981) (lf 3457297)) (node (node (lf 11879456905) (lf 16107061360) (lf 11879456905) (lf 11879456905)) (lf 12416524441) (lf 51133398294557) (lf 3342663)) (node (lf 837755303000948874) (lf 1876181) (lf 1612345848116297766) (lf 3539315)) (node (lf 3825541159) (lf 15906480331) (lf 64329148555315) (lf 10469818396))) (node (node (node (lf 2885787659) (lf 13825253454) (lf 2885787659) (lf 2885787659)) (lf 132503030849681) (lf 14832803989) (lf 3522847)) (node (lf 14161436819) (lf 103366643826842) (lf 139103053766813) (lf 3277145)) (node (lf 1812127759) (lf 109964519030918) (lf 1630362445917274154) (lf 3473791)) (node (lf 58827026571307) (lf 114363102478478) (lf 2007225) (lf 14631067738))) (node (node (node (lf 24740957921293) (lf 123159932829786) (lf 24740957921293) (lf 24740957921293)) (lf 7717937171) (lf 53332287332377) (lf 3457327)) (node (lf 188435) (lf 139100906021045) (lf 778331) (lf 3309923)) (node (lf 1335331) (lf 8560262142083443769480) (lf 139104396091627) (lf 131951059927056)) (node (lf 129205167022219) (lf 62127843385361) (lf 14020102025498287898684) (lf 13087653934))) (node (node (node (lf 81605370723237347941498886) (lf 1876070) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 16443187381) (lf 12765570287955625000986) (lf 3440955)) (node (lf 1946378251) (lf 614467) (lf 63229100089443) (lf 3506539)) (node (lf 1876137) (lf 129206509461643) (lf 62129722499121) (lf 10201382936)) (node (lf 15906250925) (lf 8855378520966094717072) (lf 3187075) (lf 119859250413626))))) (node (node (node (node (node (lf 1204359) (lf 128655343566906) (lf 1204359) (lf 1204359)) (lf 25841409253391) (lf 63228026200147) (lf 3326211)) (node (node (lf 783705509597364358) (lf 933989) (lf 783705509597364358) (lf 783705509597364358)) (lf 3422871575) (lf 120410684874907) (lf 3350935)) (node (lf 50031738724379) (lf 1728707) (lf 827491) (lf 3285391)) (node (lf 1368103) (lf 1679437) (lf 13577312604388730732592) (lf 10469269532))) (node (node (node (lf 11208351879) (lf 15704342595) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 7852466261) (lf 3490073)) (node (lf 5570224147) (lf 33539064487963) (lf 68725987057741) (lf 3457359)) (node (lf 33537051025429) (lf 43435608825863) (lf 62129454243881) (lf 3449251)) (node (lf 7046766601) (lf 1695823) (lf 1666395641519685682) (lf 11677319203))) (node (node (node (lf 5033385995) (lf 13825359950) (lf 5033385995) (lf 5033385995)) (lf 16174686377) (lf 47834326425623) (lf 3309861)) (node (lf 46731190542357) (lf 68723570860085) (lf 139103322218653) (lf 3490139)) (node (lf 157236471185422) (lf 5973352521) (lf 129758144315562) (lf 10939924496)) (node (lf 58827831861259) (lf 62127843434573) (lf 2072701) (lf 1335398))) (node (node (node (lf 1140973579) (lf 131956025983066) (lf 1140973579) (lf 1140973579)) (lf 1482805) (lf 14564368537) (lf 3359031)) (node (lf 5838659591) (lf 12684992669) (lf 53332555800657) (lf 3457383)) (node (lf 1368227) (lf 50033081278475) (lf 139104396091597) (lf 10939990040)) (node (lf 3288703019) (lf 132505178595529) (lf 139104127525053) (lf 11677769774)))) (node (node (node (node (lf 1335435) (lf 13825065027) (lf 1335435) (lf 1335435)) (lf 1360112928808026126) (lf 63227757748243) (lf 3514795)) (node (node (lf 1187857) (lf 15704342630) (lf 1187857) (lf 1187857)) (lf 170427658059798) (lf 990912328639266970) (lf 3227973)) (node (lf 6107127819) (lf 1679555) (lf 1876195) (lf 3482023)) (node (lf 6912598055) (lf 6241787981) (lf 132507057856689) (lf 13087506460))) (node (node (node (lf 13745036271623) (lf 933955) (lf 13745036271623) (lf 13745036271623)) (lf 11879702701) (lf 14832804051) (lf 3490077)) (node (lf 10403094675) (lf 1414163272303001626) (lf 105181121517887267174711324) (lf 3342675)) (node (lf 10478164998020038557708) (lf 56630151012359) (lf 132506789159081) (lf 3391869)) (node (lf 15637749927) (lf 12322848423588720623686) (lf 13724936101521842143284) (lf 1597475))) (node (node (node (lf 10403045515) (lf 827478) (lf 10403045515) (lf 10403045515)) (lf 1466419) (lf 12617996332616565440534) (lf 3244331)) (node (lf 810733705035423890) (lf 68723570745373) (lf 9298167940976408625308) (lf 3318163)) (node (lf 1286289) (lf 14027399367) (lf 62129722712141) (lf 113259361976336)) (node (lf 102816082665643) (lf 62128917192783) (lf 70926889492573) (lf 16107462768))) (node (node (node (lf 5301739535) (lf 15369764960) (lf 5301739535) (lf 5301739535)) (lf 7852204085) (lf 14564270233) (lf 3506487)) (node (lf 1253401) (lf 9298010295745849426076) (lf 12987084341976450662480) (lf 3211625)) (node (lf 434221) (lf 99740291179273090748661770) (lf 8855504637150434525356) (lf 13087473688)) (node (lf 7315267629) (lf 132506252353741) (lf 139104060407996) (lf 131953073193006)))) (node (node (node (node (lf 873787397950750854) (lf 14630469699) (lf 873787397950750854) (lf 873787397950750854)) (lf 96768768688294) (lf 120410819158163) (lf 3178761)) (node (node (lf 9731956877) (lf 131957099724906) (lf 9731956877) (lf 9731956877)) (lf 1405154423310975000) (lf 53332555817037) (lf 3162439)) (node (lf 120409073885339) (lf 1876169) (lf 57731273482311) (lf 3424627)) (node (lf 95668787273890) (lf 7315496973) (lf 132506990739632) (lf 123155772080156))) (node (node (node (lf 900812294115631238) (lf 13825130574) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030849705) (lf 16443449557) (lf 3440927)) (node (lf 14161207443) (lf 103916399583387) (lf 123709890977949) (lf 3473751)) (node (lf 12684861589) (lf 113812943986823) (lf 58830516477995) (lf 3383707)) (node (lf 15637749897) (lf 12322848423038629232654) (lf 1135041811574325428) (lf 704547))) (node (node (node (lf 13624369291) (lf 16107044950) (lf 13624369291) (lf 13624369291)) (lf 63225475784723) (lf 53332287348809) (lf 3359023)) (node (lf 204823) (lf 12685107357) (lf 794719) (lf 3514795)) (node (lf 1843353) (lf 15638077641) (lf 68727060930605) (lf 15369109520)) (node (lf 102816082649227) (lf 53331750395921) (lf 14020102025498824900700) (lf 16912769148))) (node (node (node (lf 3154239495) (lf 15033319520) (lf 3154239495) (lf 3154239495)) (lf 16443154611) (lf 51133398212635) (lf 3277113)) (node (lf 7969822186296669536392) (lf 1515697) (lf 15101272273) (lf 3391851)) (node (lf 1482915) (lf 129207314784459) (lf 70926084186217) (lf 123155503644696)) (node (lf 11611234445) (lf 132505178546321) (lf 8658067553) (lf 13087752250)))) (node (node (node (node (lf 4764852231) (lf 1597541) (lf 4764852231) (lf 4764852231)) (lf 1450033) (lf 5973385299) (lf 3490065)) (node (node (lf 14027202705) (lf 138554572243056) (lf 14027202705) (lf 14027202705)) (lf 1515689) (lf 51133398229021) (lf 3162443)) (node (lf 981870491076804746) (lf 1026937276964864194) (lf 1612345848116068390) (lf 3277173)) (node (lf 7046766631) (lf 13758980237) (lf 64329148424243) (lf 128653330300956))) (node (node (node (lf 1812062219) (lf 15369617486) (lf 1812062219) (lf 1812062219)) (lf 11879686289) (lf 9003002018649834406036) (lf 3178789)) (node (lf 7748434236364146507923) (lf 103366643761306) (lf 139103322218709) (lf 3359067)) (node (lf 157231907782670) (lf 1646665) (lf 1630361895557480490) (lf 3506559)) (node (lf 58827831877675) (lf 114363102445710) (lf 1908953) (lf 15033172003))) (node (node (node (lf 918820095555379338) (lf 14630559834) (lf 918820095555379338) (lf 918820095555379338)) (lf 92487031319405306755432466) (lf 53332287234073) (lf 3506479)) (node (lf 5838659603) (lf 139100906021037) (lf 6376054863) (lf 3342691)) (node (lf 319523) (lf 1663051) (lf 132507057873101) (lf 9664610320)) (node (lf 6862972516324592599178) (lf 62128917192721) (lf 14020088509751603462204) (lf 113261375242286))) (node (node (node (lf 96216999387271) (lf 15704342629) (lf 96216999387271) (lf 96216999387271)) (lf 12685058197) (lf 12765570287955624935450) (lf 3473723)) (node (lf 3959660571) (lf 680003) (lf 106993846205060452603936802) (lf 3539307)) (node (lf 1482925) (lf 129207314768011) (lf 70926084153425) (lf 128653061865496)) (node (lf 15906349229) (lf 8855446076609772716176) (lf 3195139) (lf 123157785346106))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x228e3aa82290fc9 0xeba452c50b0ab1 0xc7a453c3cf09aa 0xd3c1de48a986aa) (w 0x1b410548ab8782 0x1b8639b86e0915b 0x196a319c7370c65 0x22c637288af8e4e)) (q (w 0x1ffa459c051010d 0x1cdc32b48b58222 0x218c08888048caf 0x22e631986d0916f) (w 0x183c45dc73f0be5 0x22fe0a388bd8c76 0x230630987350be5 0x17cc36887370e69))) (q (q (w 0x1d62461c4ef0e6b 0x191a462c89107be 0xc2c0b886930d9e 0x1b9e30686e6918f) (w 0x1b43ac48c98a42 0x23361bc84889197 0x233e18283090a85 0x1c22468c3991151)) (q (w 0x184431e48d38e6e 0x1a3c39287028c7b 0x187a2acc30b0ab2 0x76410e461f8dae) (w 0x235e0c7820891ab 0x236632e870f0c71 0x13ba46dc3210781 0x4440a248dd87be)))) (q (q (q (w 0x23860e1820a91bf 0xd3c19d83e3063d 0x86402985468677 0x239646c814491c7) (w 0x17aa473c0d7028d 0x1652474c1f503f2 0xde43cf48eb8aba 0x832476c7950f22)) (q (w 0x23be31c860d0cba 0xb5c40648f1828e 0x23d614c818491e7 0x5a479c2eb11e5) (w 0x1cb247bc8150f72 0x1b5c36a46138c26 0x1a9e38786a68dab 0x197c354c6d70d51))) (q (q (w 0x182e305866a91f3 0x1afa47dc8b909d9 0x183c34046bf8e6e 0x23fe398867a91fb) (w 0x23f436349018c6a 0x20643de801691fb 0x1f5c41a80168f7b 0x1f0440e80169207)) (q (w 0x1fdc3d680168f83 0x12cc1f2831e8f5b 0x1cee39d85f2920b 0x241e26184bf063d) (w 0x123247ac29d11e9 0x1972484c4bb06e6 0x34090490b8c1a 0xf8418f41218246))))) (q (q (q (q (w 0x2436270885a8247 0x472487c4e1106d 0x243a488c011002a 0xc1c244490f89c6) (w 0x1cdc3334913860a 0x2456307866e8ccf 0x17a248bc63b051a 0x1ad248cc5130a2a)) (q (w 0x246e31b86b58e4e 0x1cdc358491d889a 0x247e30586368d63 0x1c462c586110e21) (w 0x245631d8915051d 0x1c3c39e492184b6 0x83432ec5f30cba 0x249630886609247))) (q (q (w 0x1b42493c4bb063d 0x24ae22689298d62 0x18ea496c7310e5d 0x1cac320460f8c1e) (w 0x61233ac1710cea 0x1ee43f082d3046a 0x24be0fd87fb10a2 0x1ee642887b90309)) (q (w 0xaea498c68b0615 0x17aa499c16902d6 0x23d449ac5130a2a 0x1f5c0c248f59266) (w 0x182432447d7911a 0x7cc15d460982e2 0xaf2324c2d505f2 0x1cd4276493385b2)))) (q (q (q (w 0x83432b86d0926f 0x24ee0ec85469273 0x19a249ec23b05f1 0xa3c157893f91fe) (w 0x250e12782bc9283 0x1a8a4a2c4b50915 0x1b02351c6d10e6e 0x1ace35989478e62)) (q (w 0x25263f9823b113d 0xed44a5c6a70c71 0x23be477813e929b 0x1e02335c8af0cd5) (w 0x51a457c7850bea 0x1f824a7c7df129a 0xc0c19e495189c2 0x2556270885092a7))) (q (q (w 0x1f844abc91d028d 0x256e27187de92b3 0x257627084dd1095 0x218a4afc4e11029) (w 0x1f7400b49618816 0x1ed400b47a98f52 0x135c42647b59022 0x13f4439496389c2)) (q (w 0x1e5c080885c92cb 0xcee19d859a92cf 0x25a640280ff0f39 0x18ec39fc6d70e7d) (w 0xd541ac859a8c77 0x1836306870c92d7 0x1e5c43c84a110b9 0x7d40ff854692db)))))) (q (q (q (q (q (w 0x25c639b86f492df 0x25ce16681c30561 0x93c12d82bd0ffd 0xd7c200849092eb) (w 0x25e6393871692ef 0x234c37a497b8cfa 0x1cde39b87128deb 0x65a469c54b0b2d)) (q (w 0x63c431497d8356 0x14e44b8872c92ff 0x260e12782ba9303 0x176c309c6130e25) (w 0x17c412d82cd0b4a 0x261628985708e27 0x261e13882790579 0x78a4c4c66b041d))) (q (q (w 0x262e15e82c103ea 0x18fc4c6c7290bf5 0x7144c7c1710006 0x1cc438a4991837a) (w 0x26561af85389327 0x17ee2fe85fb0005 0x254a2fec18f10a5 0x96c42c4997869e)) (q (w 0x8bc0f24999851e 0x1c2a4cdc21b043a 0x63c438470b925a 0xab449f828e933b) (w 0x265c1de499f84b6 0x1cc432c49978782 0x1f824d1c67b1343 0x8724d2c853031e)))) (q (q (q (w 0x266e4cd816702d2 0xbe20cbc167032d 0x5e40bd824705de 0x26a61f3831e934f) (w 0x83a4d5c25b0565 0x184434149ad831e 0x17f62fe820e8c23 0x140a341c18f0a41)) (q (w 0x15224d7c16d0a1e 0xf024d8c05500ae 0x14c2a449b386f2 0x15742a249b580a2) (w 0x96c49987fc936f 0x16ac2f449b9849e 0x26f6015821a9377 0xaea4dfc1d90431))) (q (q (w 0xb0c2f649c185b2 0x15742f449c38b56 0x249e25c8926938b 0x1c524e3c2770bd9) (w 0x152c4dd47159342 0x46424549bb8b46 0x1bee38786fa9393 0x273629f89cb8cfe)) (q (w 0x273e2f782810bd1 0x27460fa81fb0431 0x8724e9c1a90431 0x17b24eac99b00aa) (w 0x96c15749d785ca 0x276e39886f693b3 0x13f442c49dd8cd2 0x278616c85ec93bf))))) (q (q (q (q (w 0x17aa4f1c4310835 0x16442b749e585b2 0x277e4ef885293cf 0x14fc38b87270df1) (w 0x27a630882ac8e2f 0xafa37bc9a10ded 0xc1c24849a185b2 0x1ca434f49eb860a)) (q (w 0xc2c1b6868b0d3f 0x2416258890493db 0x12424f7c3e909f1 0x13d424649f186f2) (w 0x5a44c549f3877a 0x16c42f6498b8582 0x87c2c449f585b2 0x27e62a685dc93ef))) (q (q (w 0x1b924fdc54d0b11 0x13c1de46e58e4e 0x27fe259831e93fb 0x822500c39b0915) (w 0x11a418f4a038cd6 0x281e1a8831e940b 0x282616080bd0915 0xb024ffc4b113fd)) (q (w 0x1cc43524a0b849e 0x26ec29c46a58cf6 0x17c44c085dc9377 0x283637d853c9303) (w 0xeea091c3e50245 0x1c443304a0f87d2 0x1dbc3b380168cc3 0x1d9e38485888e23)))) (q (q (q (w 0xc2c001898d0d15 0x94412c898e8d17 0x5ce0b980168edf 0x26aa1f9c3f3063d) (w 0xb5415f498d9346 0x26ae21b85e89347 0x1e4a508c1b50499 0xa3a509c84b020e)) (q (w 0x13643f14a039406 0xde41dd4a158fc2 0x286625a85ec942f 0x50a500ca010921) (w 0x18d250dc4e101b2 0x1cd42754a1d8e62 0x287e4a387388e6b 0x1264510c5f308f6))) (q (q (w 0x1a2a511c4d10bee 0xac21b3c36106ce 0x3fc50d8a259202 0x122402b8382944f) (w 0x247c0a34a298916 0xe942b84a2b8516 0x14fc15585a88ae3 0x28be1238596945b)) (q (w 0x50a518c54d0a71 0x28743604a338222 0x44423f8a330d83 0x1034201868a943b) (w 0x11ac232831e8807 0x11ae291859a88cb 0xfca502c4631409 0x40423f43f387de))))))) (q (q (q (q (q (q (w 0x7f42b84a3586ca 0xaea2b8c59b0b2a 0x50a51bc2770502 0x116448e4a3981fe) (w 0x11fa51dca1b01b2 0x274c10e4a3d8932 0x27f602b89fc93a7 0x18ee2f9863b0289)) (q (w 0xdbc30386870d41 0x158c2a14a3f8006 0x14941ed85829483 0x291645e81429487) (w 0xa2a523c06f117d 0x29260a1891f923e 0x246e225891b028d 0x50a525c3cf0b05))) (q (q (w 0x291248ec0e5123a 0x1cfc35c4a4d8222 0x293e226873f8be6 0x1cd2528c7390be5) (w 0xb843c54a538956 0x295624c849b0fe6 0x1ce252bc4990e69 0xc2a397c72f0e62)) (q (w 0x1cf42f946958d2a 0x13b239ec70f0e73 0x3940a34a598786 0x1ae636b86b894b7) (w 0x1772527c0e5149d 0x1d02397c5f30e5e 0x29762f982b30c22 0x1d04338c6890ce1)))) (q (q (q (w 0xeea52fc5f30516 0x1c32014c3bd0052 0x1cf62c1870d8e7a 0xbe2530c3e90051) (w 0x1cc45284a638522 0x299e12382f894cb 0xcf2534c3cf09d9 0x1d2219ec3bb0052)) (q (w 0x3940a14a6b82b2 0xe941d184f894db 0x29c61af854894df 0x19ea347c68f0615) (w 0x2996158867b94ca 0xcf252bc4d114ad 0x29ce18f812306ea 0xc2a53ac11108fd))) (q (q (w 0x7bc2ac46938d26 0x14840cf85288ab3 0x1b5c363419f8a36 0x29de08d84908d8f) (w 0xaba53cc0e50515 0x1cd43f2467b8cf6 0x150c02c838094f7 0x12fc2f44a7d8a8a)) (q (w 0x2a0616182f894ff 0x287e2f98a1f08f9 0xaf2541c4b11199 0x148c2cb4a8585ae) (w 0x2a2619583ae950f 0x29aa453c32b114d 0x1bc0a24a6b80de 0x1bc4a681449517))))) (q (q (q (q (w 0x26be18489ae929b 0xce22dbc5150b6d 0x5ac13243398606 0x77e0b481de84cb) (w 0x7920f0c16903c1 0x5a40f141e582d2 0xe06182838083c7 0x106a20cc3070831)) (q (w 0x59c0cc441b860e 0x98e0b582628333 0x15ba1c2c3050709 0xc141c1456f8a26) (w 0x234618288d08707 0x15ca299c5110a65 0x144c2b645738a26 0x25f60b3897c8adb))) (q (q (w 0x140a4f1c30713c5 0x5840e5450382da 0xdc617e83708397 0xdb21b7c2fd06dd) (w 0x5840e6436d85fa 0x14a62848528839b 0x97a2d7c50d0b5d 0x142c2ad425f82c6)) (q (w 0x105617f84148ab7 0x722209c2ff0825 0x57c0c941c982c2 0xcd617d83348327) (w 0x13fa199c2fb0665 0x59428044ff82ca 0x239e26b88e68a03 0x28ca4f3c51313cd)))) (q (q (q (w 0x134451e4a3389ba 0x23762fc88dc947b 0x264251fc2fd147d 0xbf41b3499182c2) (w 0x135e26b8a3a86cf 0x2532201c2ff0805 0xc0c19d494d89c6 0x253e4ad894e8677)) (q (w 0xa4acc95112b1 0x181c00146058c0a 0x17fe2ff80028c0f 0xa300c6010005) (w 0x185401240038c06 0x12e30c804a804b 0x5c2301c63f02e1 0x190c0b846158c82))) (q (q (w 0x18fe32281708c33 0x7c20b8c64702e1 0x1a3418541f18caa 0xc2e348830a8c83) (w 0x18aa2f9c7410be5 0x1c9c012462b8e62 0x1876387861c804b 0x189a025c70f0095)) (q (w 0x1b5c31746278dae 0x18c634486308c5f 0x1b6a0f8c68903e1 0x1ca434b46438e52) (w 0x191e394864c8c8b 0x18522ffc72b0bfd 0x1cac32046158e56 0x180639286008c83)))))) (q (q (q (q (q (w 0x1a3a30cc7250c31 0x1c1c001464d8e4a 0x18fe383863e8007 0x1a6a185c7070615) (w 0x1b3c30246558d9e 0x1a2636786928c0b 0x194a312c6870c49 0x1a1c33c46538d0e)) (q (w 0x181e34386068cf3 0x5a0b3c167002d 0x5b400b417782ee 0x5760ae801682db) (w 0x5a0b4c169002d 0x5d400b416b82d6 0x1a1e3e1801682eb 0x5a346c7c7002d))) (q (q (w 0x1f3c00b468f8fa6 0x1a4e3c480168d23 0x5a34bc7cb002d 0x240c240178e8e) (w 0x3e00781848013 0x612009c0130309 0xc0427f41858f62 0x1406180850089ff)) (q (w 0x140227fc50709fd 0xc2428145018a0e 0x5b6184816c8a07 0x1a1a0aec7af02b9) (w 0x20840c24687903e 0x1a6e1d189e6830b 0x1a3a346c8250d19 0x20b4348468f9062)))) (q (q (q (w 0x1a4e3c786928d23 0x5a34bc8290d2d 0xb6447a40178e9a 0x1b5e2708a6c8d9f) (w 0x295a36dc4dd1439 0x138452747078bee 0x1c9619083ba8e1f 0x5aa393c3651511)) (q (w 0x2882394c00f0012 0x1540f1472b86ca 0x3405d898a8e63 0x1c3638685888e83) (w 0xcf2332c6050cc9 0x19c4145474786e6 0x1e2608086d68e9b 0x252c0a2478f8f16))) (q (q (w 0x1f0e35984808f63 0xefc1dd80530709 0x166c0fe89848f8f 0x1bec39c47cb8b2a) (w 0x1f3e3f687ef1462 0x1f4e2f681ff0add 0xc8e19683230d15 0x78a410c4a11469)) (q (w 0x181c35748f580a2 0x4c00487a892b7 0x1ec41d949e7801e 0x286a3d8c06f07a6) (w 0x1da43c58a1d8202 0x1cba510c15702a6 0x1cbe3f687ef0a9a 0x17ba51dc0d912b1))))) (q (q (q (q (w 0xa445404a4f85b2 0x1c362a6870c94af 0xed245ec8bd1435 0xd9a035c06b065e) (w 0x136c23e847f0822 0x251c080847c94db 0x2a063f0840b14a2 0x1f8c260878b0926)) (q (w 0x1f743f4831f0962 0xc7c2588a150fe2 0x1ba250ac7dd0fd2 0xcac28d847b0d8e) (w 0xa7c4f34a8986ca 0x11f2546c7e90536 0x1da40808a1b0d82 0x15842cc4a8f82ae))) (q (q (w 0x27da548ca8d05ee 0x10c42f649f78a96 0x292612d8a489527 0x152454ac1f90ae5) (w 0x36c2254a978a86 0x2a6e01381669533 0x1bc254ec5ab0b45 0x264c2d14a9f8d12)) (q (w 0x18ee037863a9543 0x112429c86fb0d6d 0x102c1b2832b09fa 0x2a9603283c09547) (w 0x121c4fe80290f51 0x28fe1c68a3e93fb 0x54c3c584a1151d 0x2aa606c88be954f)))) (q (q (q (w 0x2aae303869d0669 0x16c43e9c7d30bd1 0x2abe31e8a20955b 0x2ac63f187e10be6) (w 0x17a2559c0f90915 0xd7c2444ab58b62 0x1aa422783af0802 0x36c39d88bb0d6a)) (q (w 0x1f7c19581570ed2 0x1fac23184f90786 0xde454b4ab78fc2 0x2ae607c86d6952f) (w 0x13f43e7835f091a 0x17cc31e8a970fda 0xadc0ef4abb8b8e 0xde424685491362))) (q (q (w 0x17b42f481ff0ade 0x27bc55d87f30b62 0x140c3f587e1156e 0x118c50a87f11562) (w 0x28563ee87e9063e 0x2852558c5610b2d 0x128423e4a1592a2 0x3e44a14ab78202)) (q (w 0x2aee4bc86c29287 0x17ba4f3c7e913cd 0x1a2a52ac49314aa 0x13f429c4abd80f2) (w 0x152c2ae87ed06ca 0x1324265831e957f 0x132e30487048993 0x1202382c4351355)))))))) (q (q (q (q (q (q (q (w 0xd3c2ca49ab945a 0xd5c2cb4a2d86a6 0x92c2cd4ac18b32 0x113400d83b69587) (w 0x52c3b44ac5865a 0xe3c1c583ae8297 0x193436584ae958f 0x2b261e788c28d97)) (q (w 0x2b2e2af83770a85 0xed41d7804306e1 0x162c1ca8558959b 0xe2c29c45598b06) (w 0xdfc2464acf872a 0x12ac2754ad18236 0x2b5603a868a95a7 0xafc56bc27304c9))) (q (q (w 0x23ec0a14ad98582 0xd541ac88ea95b7 0x123405d841a95bb 0x2b86195844895bf) (w 0x1cc23a0c0bd0e81 0x15ca571c2bd03e6 0x2b962a4854303aa 0x2b9e16a81d5057d)) (q (w 0x1232574c4010b4d 0xe0c2464aeb86be 0x106c00680bb15db 0x26bc53e4aef9452) (w 0x252c1d94a7d8aba 0x15241d28a9495e3 0x193c0e54a958a86 0x1a7c498464f8c32)))) (q (q (q (w 0xd7c4dd4acd959a 0x26ee245848d0802 0x113a579c2a10ed1 0x150a57ac40f01be) (w 0xf1456a4af78abe 0xebc1db84050796 0xcac5628af50892 0x11bc233831e958b)) (q (w 0x100455986d695ab 0x1f8c19580e5089e 0x22ec307873b0d6a 0x2af2559c7eb0fc2) (w 0x2b141db845300ea 0xf141e5832b15ea 0x10d41d088a8957b 0x2af41d488be9153))) (q (q (w 0x1f6c3f387e101ca 0x1cec35a87f10f4e 0x13b43f587390d4e 0x2af645d86d50926) (w 0x1f92562c55f0b29 0x279a559cab3157a 0x2b7c2444abd8362 0x15944b785ee95bf)) (q (w 0x2bd617585ee92df 0x17b2520c3771481 0x99257cc5b305ba 0x2bee15d82bf0172) (w 0x1f840728a6b117d 0x191c0e44a6b9566 0xa042db4ab38c06 0x159417685ee95fb))))) (q (q (q (q (w 0x2bfe2d989e685db 0x2c0618a83191429 0x1ae4581c0e5089d 0x102c3f5832b1176) (w 0x29ae3f087f114d6 0x26ac0e384110c0d 0x125452a86950fb2 0x1e9c3ed87e7092e)) (q (w 0x26ae29c854b0a7e 0x1e2a582c32b0fc1 0xbb6249849b05da 0x29ea570c40b15c1) (w 0xfcc5624a7b88a2 0x2c1e06b8142958b 0x2af2584c3a1063d 0x2af62ca859b0ac2))) (q (q (w 0x1c92585c2d505f1 0xc6456f472586be 0x27b2586ca97152a 0xd4419e49ed8092) (w 0x10b44664b0f8776 0x2c4e03281449623 0x51258ac37315bd 0x1124200849101f2)) (q (w 0xeec1de832100ca 0x2c660fc81de962f 0xdba58dc3c3126d 0x16ba1b7c9310d3e) (w 0x2c762d185a904d6 0x233258fc5b1063d 0x2a62590c43b0862 0x19446d4b2388b2)))) (q (q (q (w 0x2ab6556831e91b7 0xc7a592c3191629 0x2bca55ac927156a 0xdba579c73508b2) (w 0x11f402384ed07aa 0x110e221814686df 0x11ea586c3791619 0x115c22986d106de)) (q (w 0x294439a88c1128e 0x29ac3ed87e70fde 0x2b0c043436f8816 0x2ca62d585c4964f) (w 0xa42958051164d 0x1f7419e8549077a 0x2cae53587df164f 0x2c8c3b4814d0f1d))) (q (q (w 0x1b24361863d0d6a 0x140c595835f08f6 0x14d41b7840b0fd2 0x113a1b7cb1b0fc2) (w 0x24c42fd833101ce 0x11ec12e836306d6 0x251c22b84530b52 0x294439a86b512f2)) (q (w 0xdbc3f684fd0e76 0x1e9c3ed87e70816 0x1712073c7e10fd6 0x133c16d8abd0b6e) (w 0x2f415e85e7152e 0x2b7c0ef81190922 0xc541a980510f52 0xeec1de80290626)))))) (q (q (q (q (q (w 0x150c0fc87dd067a 0x1f7c58d83790a92 0x1f8c3f4850314d6 0x1f943f88a7b01ce) (w 0xdbe54e85c485b7 0x1ad458b8af30886 0x17cc31e873b12f2 0x29ac3ef83bd00ca)) (q (w 0x1f7419e83bb06a6 0x1f843f88a6b0fbe 0x110438f8b1c8887 0x15e4229851b0616) (w 0x2ad419f84ed09d6 0x14e43f9854b0a9e 0x110c1af83730f9e 0x1f6c3f387e90fba))) (q (q (w 0x13f43f08a6b0fbe 0x276c39d89790dca 0x1fac46086d114a2 0x110e3f787f10fda) (w 0x7f4361ca8d0b89 0x2b7c19d87cb0bc2 0xc4c18a852b145a 0x1f7419e83bb0052)) (q (w 0x94c2d2433b8fd2 0x154c34481710b5a 0x62c194841d0fe6 0x147428d831f156a) (w 0x7ac2ca85230a56 0xdcc29c853f0a96 0x1f74221833b06be 0x1e9c3ed87e70fd2)))) (q (q (q (w 0x13f43f08a6b0fbe 0x276c39d89790dca 0x1fc43f687eb14a2 0xb6c46086d114b2) (w 0x1f9453d80e70fc6 0x1441de40e78fe2 0x2c4216dc37d0a92 0xdd457b433b886a)) (q (w 0x110e05d89fc86eb 0x279a2a9c6410d31 0x13323c7c2e905ca 0x1e3c2f647a9862a) (w 0x28b61af83bc93fb 0x165252cc3530775 0xf8c4d44a7b873a 0xf9c29587ca9353))) (q (q (w 0x2a42fd4a9d863e 0x2b74382831e957b 0x39451947058aba 0x2bde344872095e7) (w 0x183429d8a4313d9 0x294439c87cf13b6 0x29ac3ed87e709fa 0x27b63f687ef0a9a)) (q (w 0x1faa588c9af1619 0x29ac3ef8b1113da 0x12643f184a70946 0x1fcc3f887e501ce) (w 0x15242b081de93db 0x45c08a89af0a86 0x1e2c2498379091a 0x39c24c87e30956))))) (q (q (q (q (w 0x45653587df0fca 0x146c2fd83491261 0x51407184470082 0x100424580f9148a) (w 0x174c2d285a3015a 0x2c5c1af853f0a72 0x264c37284ef0786 0x1b4430786b913b6)) (q (w 0x230445d8a510e76 0x1f6c3f387eb09fa 0x129c25184930f4e 0x1f9407384990fc6) (w 0x1f843f68a6b0fbe 0x1fc44f687f3022a 0x291401f8abc815b 0x111419885a9117e))) (q (q (w 0x264c372819f0882 0x1fac27e8a510e76 0x115c49886890de2 0x4543f687e1015a) (w 0x1f6c3f389ed0aea 0x39c25384a30f4e 0x2b63f987f10fca 0x45603288e70295)) (q (w 0x150c2a2837d03bd 0x52e2ae82ed14aa 0xefa176c6b90e35 0xf0c3a48321022a) (w 0x1ae427788dd0892 0x230445d86d10c1e 0x1f7c4d7814b0fde 0x126c3c580ad14d6)))) (q (q (q (w 0x1f8420587e501ce 0x181a08ac7e30fe2 0x29434a89ab06d6 0x11242d480210652) (w 0x1b1c4ed89930896 0x13f445d8a510d72 0x1f9c08a87ed0fd6 0x125c05687a70fb6)) (q (w 0x102c3f280e7092a 0x863f187f10fc2 0x156458e85171605 0x294438486b91326) (w 0x52c3f788c11176 0x171c53587df0a6a 0x1a2439080ad0816 0x125c24a87db0fce))) (q (q (w 0x2963f580e70fca 0x13f452889931639 0x1fac4d780a50fda 0x139c22b86890e42) (w 0x12543f0840b0042 0x1f6c3f387e3092e 0x2b42e380e70fca 0x3e458940218fe2)) (q (w 0xadc4f185ec814b 0x15244d880bb03be 0x23341bc896f091a 0x8453587df0926) (w 0x45607389af015a 0x26ec07c86d70fc1 0x294430789db1326 0x4543f684fd1176))))))) (q (q (q (q (q (q (w 0x1fac05680210926 0x1222010c0e70fe2 0x2b61b989090886 0x112a073c337077d) (w 0x102c22441158816 0xd2655487e08297 0xdf606c840b1235 0xeec06c832112b1)) (q (w 0x1f7450283730fc2 0x82220c4510fd2 0x1acc227444382a6 0x1cfc0a5444588f6) (w 0x2a3a224c3bf0642 0x174e3f085598816 0x174a38dc8fd0561 0x1e2c01087e30942))) (q (q (w 0x110239fc7f30886 0xdcc3b483bd00ca 0x2c040918a0508da 0x1fa453587df0042) (w 0x2c52220c73f0fba 0x29415f48fd8966 0x1f641af81b9077a 0xb0c16687cf0a76)) (q (w 0x1fb4397854d09fa 0x294431e89db161a 0x1e2c3f589af0be6 0x13e43f784930886) (w 0x1f743f48b010246 0x11040108a6b0fbe 0x2c9a052c7f30e7e 0x110e54e89af06f2)))) (q (q (q (w 0x12cc05287e90fba 0x48c39f844109f2 0x29ac3ef80211602 0x51a052c7dd0fd2) (w 0x2943f8444181b2 0x28142598ade814b 0x1124032837c8e5f 0x2c0409187e10ed2)) (q (w 0x29ac3ef87dd0fd2 0x1144010846d0042 0x1cfe1a887c68893 0x11263f884490fc5) (w 0x1fc42498a810fc5 0x112427c84c70f16 0x1f743f48b010246 0x2940108a6b0fbe))) (q (q (w 0xc4c382873e8893 0x11941a487688e7f 0x28541a883bf00ca 0x112425a84f9015a) (w 0x1fa45808123014a 0x8453587df0fba 0x170c3c785ea8043 0x296475855d0a5a)) (q (w 0x2b629685c313f9 0x279c3c785b30bd9 0x16542cd8569048e 0xe942f540ad815a) (w 0x14b42e1831f0f1e 0x10d43f487dd06b2 0x1f8455187ea8693 0x2b41a485950a96))))) (q (q (q (q (w 0x1fbc22880a50fda 0x11262fb87f30bf2 0x17bc2f68567163d 0x1f74295852d0f1e) (w 0x16cc2e244658fd2 0x15a41238a8d13ce 0x2bfa2e1c5950b36 0x1e3c2cc85eb0482)) (q (w 0x163c54682f88f9f 0x14b43c787cf0ad2 0x11243f845c38b86 0x1fcc2fc87ef0b86) (w 0x35c36d44498bee 0x17bc517878e8f9f 0x1fac55187f09213 0x152c2ae87ed0fc2))) (q (q (w 0x114445484651212 0x17e43f787e90fba 0x246e22485f70fe6 0xe842f5843b063d) (w 0x163429684650f1e 0x11963f487dd06ae 0x1e3c4f385b30bd5 0x25be2cb8a2f0482)) (q (w 0x2a342e285e305f1 0x11944b785910ad2 0x1fbc3ef84491236 0x1f942fb87f30bf2) (w 0x2abc35d44498fc6 0x1fac22887e115c2 0x174c3c5491b8fe2 0x246c27c81530926)))) (q (q (q (w 0x11243f187df0fe2 0x251c53645d38042 0x253431a832f064a 0x1e2c25081011516) (w 0x1fac3d387e702a6 0xfe420e87490fe2 0x1fbc2e983c307e6 0x1fa43ee87f30bea)) (q (w 0x8422487df0fc6 0x253458287ea864b 0x1e2c3a4810107a6 0x1f7c3f1815302b2) (w 0x28aa48dc0210892 0x178436149ab81ae 0x246e48d87ee8d87 0x1fb439386a90df9))) (q (q (w 0x17a44e287e1157e 0xf0c3ef85b10fd6 0x1fa43ee83f3097e 0xc9448d85d30fe2) (w 0xc9601084490fc6 0xd2418f83a50b29 0x10d43f487dd0e7e 0x1fbc2fb87f3015a)) (q (w 0x1ac459144498bf2 0x13a43f886d10816 0x17b4175878b0936 0xc7c3f087690b62) (w 0xf8c1f388a915aa 0x1f7422884490786 0x17dc3f987e30fd2 0x1e3a224c5f90fde)))))) (q (q (q (q (q (w 0x11942f685c5053e 0x17142b48a8c8ba7 0xc7c2d8846512de 0x11242e183e307ce) (w 0x17e42fb87ef0fe6 0xc9401087e90fba 0x1f842058aa68893 0x11243f287e30fe2)) (q (w 0x54c2ac878a8e7f 0x1fca3c7c7e10ab3 0x1ad454c473f8e7e 0x102c48dca210c6e) (w 0x11b43f087690fe2 0x114422487e50fc6 0x1f8c3c787f09377 0x13e422487e50926))) (q (q (w 0x1e3e22487e51376 0xb0c28c825b1281 0x27d42f687eb0fb2 0x113c185871f163a) (w 0x246c4c986b508b6 0x102c31a8637093e 0x1f84510855901b2 0x13d42e387db0fce)) (q (w 0x48c2d887f1083a 0x1f8c08081570ed2 0x1fa43c781530f16 0x1f9419287dd0e7e) (w 0x36c49543258892 0xf443f584e90656 0x1f842288ac30e92 0x17e43f7846f0ed2)))) (q (q (q (w 0x2b424989270692 0x17e43f787e90fba 0x28a2224c5f70fe6 0x159c2ae831f085a) (w 0xd54454846512de 0x17dc3f787f30892 0x843f487dd0bf2 0x1faa224c7df064a)) (q (w 0x1bc06c89590656 0x5643f087690e92 0x28ea2acc45108da 0x106a38fc7e100de) (w 0x15643ef473f817a 0x2812224c4490fca 0x17dc3f284690e8e 0x2bda2acc7e90fba))) (q (q (w 0x13a420285af07ae 0x25e436a844b0b4a 0x14e437c86fd0d6a 0x1f6427e80db04b6) (w 0xafc3f887eb04ce 0xd7c24281e313ce 0x152c2f3874900a6 0x1da43f081fd048e)) (q (w 0x165456183bf0776 0xcfc1a8846f12d6 0x1fb424989270692 0x17e43f780a5015a) (w 0x1f6c3f387e90fba 0x2c52052c7f308a2 0x1f945028463096a 0x1f742ac87f3014a))))) (q (q (q (q (w 0x112419280210fd2 0x2b61f08a04814b 0x96c29c89cb055d 0x1fac3ec87f109fa) (w 0xb0c16c835f01f2 0x10b42f684890916 0xc7c2a587ed086e 0x1fcc1f18ab50e0a)) (q (w 0x1f942fc85f70fde 0x2941aa88a9015a 0xc9401087e90fba 0x170c3f940a58892) (w 0xd262fc85f70fde 0x18242d082951455 0x113c37782cf033e 0x1b9432086950bbe))) (q (q (w 0x99c1e4892d0d6a 0x18d431b84550b56 0x1c7c2e289e7129e 0x152c12380d90882) (w 0x1f841958a910ac2 0x1fac2b885950b36 0x1f6c3f387e90fe2 0x14ac19f84930f4e)) (q (w 0x55c3b485f50fde 0x5643a487df00de 0x841a487e50fe6 0x12dc259831f0f16) (w 0x1f9427c84b50962 0x843f487dd0692 0x253a21bc0a5064a 0x1fac3ef80d90656)))) (q (q (q (w 0x1da4220c06f0fc2 0x1fbc1fc874902ae 0x1fcc2fb85f50fca 0x10dc1e187df0042) (w 0x159c2ae8aee8893 0x1f742e985b11212 0x15a4361455988ca 0x1fbc232855912de)) (q (w 0x29401087e50bf2 0x11261928449086e 0x5643b484410e91 0x10dc1e187df02ae) (w 0x16c42e944378892 0xf8c1f38927063e 0x17dc1a487ef0fe6 0xd263f487dd0bf2))) (q (q (w 0x1fcc2fa84430fdd 0x13e425a84b10966 0xd243f287e90fba 0x140c4d8811c8883) (w 0xde416c8417091a 0x54c5568a191506 0x1fbc2fa87f30b62 0x48c1f283e90962)) (q (w 0xd243f2844107c2 0x29421b87e90fba 0x17aa010c021064a 0x87c17c40a583fa) (w 0xd261cf8060864b 0xb0221bc10708f9 0xb342ee444183b2 0x11260dc82188887))))))))) (q (q (q (q (q (q (q (q (w 0x1196084810d0c0d 0x140e085810f0c09 0x130626284c1063d 0x9cc16044c589f2) (w 0x45c15f4559857e 0x174e11d82168b87 0x872361c1d9057d 0x122237ec9d30332)) (q (w 0x85a382c48d0176 0x3644ab471f83ca 0x118c5628a048e93 0x10d4216848a8ed3) (w 0x12440ec83828f17 0xe123c7c2c11402 0x1f0c57047a78732 0xe741c047c38816))) (q (q (w 0x281a3ecc5490a8a 0x1f6e1de83bf0736 0x17ba3efc0810435 0x6623f1c1fb03fa) (w 0x2e415d47e7835e 0x13740a247e9857e 0x249c24547eb8202 0x1fbe4ee828c8fdb)) (q (w 0x82a3f9c27704c9 0x19841064909924a 0x246e51888788cc3 0x1244246842f1611) (w 0xefa1a7c34f1257 0x7a44c747a78f4e 0x255e0eb8ad8929f 0x25660b481670439)))) (q (q (q (w 0x25be3ff81c310e5 0x150a4c6c98d0415 0xa3a4ddc5491632 0x19ae0c789ad0cd6) (w 0x14824d6c3df0ea1 0xd3c1de49cb8642 0xde42a4434f8782 0x27d627e85a293db)) (q (w 0x169a4fec2290e95 0x6e45054a0784b6 0xcca505c209051e 0xffa2a9c2fb0aa6) (w 0x264c2d343ff8742 0x285649282088b4f 0x2c2a510c25b0511 0x179457e4a3b8482))) (q (q (w 0x14fc4bb85a894ab 0x15ca4bbc9db1326 0xf7c44e4a6b83fe 0x106c217848c94db) (w 0x7f42b74a7794ee 0x106a540c2f90bd6 0x2a4c3f64a83885e 0x12e64f583150972)) (q (w 0xab2235c3c308d5 0x263a163c251058e 0x169202dc05b00ba 0xe742a4498f89fa) (w 0x1b43a74a8f8a8a 0xcac1da4a9180f6 0x197632e820e9527 0x248a54cc07b117d))))) (q (q (q (q (w 0x3942254923831e 0x1fe407f8790954f 0x202407f87a09553 0x2ad62b08544955f) (w 0xeca55ec0e51455 0x17e45254abf879e 0x151453582be9497 0x27a42f94a6b951e)) (q (w 0x724302865093d3 0x2bde11c875e958b 0x222400780090d1d 0x152c2498a4e95ff) (w 0x8d411780089603 0x3c00487ac9607 0x59c10b4b059006 0x614007800902d2))) (q (q (w 0x85c0278a9a9613 0x4c5824a9b8432 0x2c4e3f48a9a960b 0xafa584c0131611) (w 0xe8c4c24b139626 0x12421d1c5970b36 0xb7c57d4b15817a 0x8740e9899a85bf)) (q (w 0x74c2b28544962f 0x73c4e882be9633 0xf441ef88449637 0x126424d87a4963f) (w 0x2c9e1f9859a9647 0x662595c55d0b2d 0xd941d741ab8356 0x12445008382965b)))) (q (q (q (w 0xa6c14f80088707 0x1e54255886a965f 0x9941604b239646 0x2cce2de88e89663) (w 0x1f6259ac3a50add 0x7642a44b3783b2 0x25b6591896c9673 0x2c8e2f58b350bd9)) (q (w 0x2cd610b81d90745 0x133259dc9db1461 0x13241d08907124e 0xc641fd43a18876) (w 0x2cf616c82f88993 0xe862f583a10bdd 0x47259fc0650431 0xa7c59e4b4180ae))) (q (q (w 0x2d161f984f89687 0x231a5a3c55d0bd5 0x16cc4eb4b498652 0x2d2e1b2847e93af) (w 0x1cf21fbc3f7063d 0x14ea39ec5f50a9a 0x23e41064b4d8386 0x2d3e1bc83bc91f3)) (q (w 0x126c50e88b909d1 0x2d4e22c85f116a3 0x232627e88c90e71 0x226a222c40b0889) (w 0x116441b4b5586ca 0x11643bf4b578ee2 0x116443b4b5990e6 0xba417c4b5b8f06)))))) (q (q (q (q (q (w 0x14410b4b5d845e 0x238e0ed88e296bf 0x2a425afcb5f0435 0x16a25b0c3e907f2) (w 0xbb6205811505da 0x2d8e0da81af0435 0x2d9618983851155 0x1f1a5b3c52d0745)) (q (w 0xd641898571097a 0x13a41e8875a96d3 0x2b8435886d11586 0xd64228888f1132) (w 0x124c245896c86b3 0x18e026806295c3 0x30412785ab0505 0x24b409582af0bb6))) (q (q (w 0x306166862b11fe 0x295234dc1fd0d35 0x1341a44a558876 0xd260158198809b) (w 0x27ea53ac4dd14e9 0x4c39449fb8bea 0x27e62fa89f88e53 0x452553c4e1154d)) (q (w 0x136c51a411589b2 0x1c9e26d8726946b 0x2a2a55bc4dd156d 0x136c4104a8b89c6) (w 0x237e26e88de9043 0x29a252dc4e114b5 0x244c5144a698bf2 0x1f6e21a87da9453)))) (q (q (q (w 0x2b12495c9eb1255 0xc7425c4ac582c2 0x2dae0bc8b668973 0x1ec23a3c3130e8d) (w 0xc3453e47b189c6 0x1f0e26d87c294fb 0x1d221bec4dd06f9 0x138445e44dd89c2)) (q (w 0x22f64898aee8e93 0x2a22397c4630e5d 0x140464a8989be 0x1c075408b8116) (w 0x1641c0408d81d2 0x1ca2074c5430a8a 0x17e452140eb830a 0x52e26c814a8e53))) (q (q (w 0x29a2521c4d5157d 0x22a43ed44d589aa 0x255e00689568fb7 0x29f2395c4db0e55) (w 0x13642224a698626 0x136626f8aa2888b 0x23253ec1f90add 0x186c03e4aa382aa)) (q (w 0x12141c24abf8c02 0x200c582438580ae 0x2c1625a870495df 0x14725b6c4930915) (w 0xde41a74b6f89fa 0x2dce01587e696e3 0x7925bac2e505f1 0x2dde10b8b5f03f2))))) (q (q (q (q (w 0x86a5bcc32b0a3d 0x165a5bdc065030e 0x22525bec5110a26 0x254a5bfc8490656) (w 0x1644cb495396ca 0x2e0602a8a9a96cb 0x77a5c1c081077d 0x77e2a2854300b2)) (q (w 0x20ea178c2f10bd5 0x15ca5c2c75507a6 0x25625c3c545151e 0x2c0c0078b898026) (w 0x2c0e1178235030a 0x21dc42e81151099 0x2e361b2853e9717 0x2bc60a0836515e1))) (q (q (w 0x2e3e1f683e902b5 0x2c22050c0810141 0xaf25c8c2d505a6 0x2e3c2cd47318e62) (w 0x2e5620585a29727 0x15125cbc2cf02e1 0x4c0b64b9983b2 0x2e6e2878009001e)) (q (w 0x2c2a5cec1b90575 0xf4c4234b9f845e 0x7a45594ba18ebe 0x2e9629185c49747) (w 0x26f604289bd0781 0x2e9e14f823505f1 0x1fa415f8057023d 0x2ea64d7854880af)))) (q (q (q (w 0x2966299835714b1 0x2c3e58783030775 0x2c5608c8b150579 0x2b925d5c1d91625) (w 0x2b961848305061e 0x4ac06180c500b5 0x3ec30340c3825a 0x1c2c4fd40c581fa)) (q (w 0x8f410c470b93f2 0x2ebe2428056975b 0x2ec65c381fd0a89 0x1242544c40b1511) (w 0x10045b64bb386be 0x14402c83bc96db 0x26d41dc808880a3 0x2a6a5dbc549176b))) (q (q (w 0xc0c19e4bb98232 0x17125ddc379142e 0xa2a5deca5509e6 0xb7415e4bbf84b6) (w 0x3c00987109783 0x2f0e3bd80090ef6 0x4c00780090d2d 0x240b44bc59102)) (q (w 0x243da4bc78026 0x2f2641f8013001e 0x2f2e1238195042d 0x165c2cd856707f5) (w 0x2f360c7884087f7 0x1c429088b10419 0x63c3da84fd0656 0x1a341dd868f11ee))))))) (q (q (q (q (q (q (w 0x87c2ae869b1052 0x5400883030016 0x5c2f587dd060a 0x1f760058011002a) (w 0x2a22458c0ff0f29 0x3944ef4a8989fa 0x276c30781470a76 0x258c10586590cbe)) (q (w 0x210c1ac8854979f 0xd664b1887310ca 0x1ff43fd837d0ed5 0x6e40e182bf1016) (w 0x845488359179e 0x56c25e813316d2 0x124c21a831f06a2 0x2b5450285ed12c6))) (q (q (w 0x1a6c2c785c508a2 0x144c2a5855d0ace 0x87c49e87dd0bd6 0x8221acc2f90496) (w 0x13f40c785a50e2a 0x1eb40e1868d04b6 0x5a44db8bc50576 0x3c00489e715fe)) (q (w 0x2e6c07581850026 0xd642d585150b66 0x90410f8a67127a 0x111c2d4435985f2) (w 0x25e438ac521051e 0x19fc33e86e70c16 0x279c0e1818f055a 0x26dc5e284fd0ba6)))) (q (q (q (w 0xb0c0b381690d1a 0x2bbc12d81851736 0x1f7617282d905d2 0x244f3c2f516f9) (w 0x299e1ac82e905ca 0x2bfc3ee89e7001d 0xd6417482e50f72 0x279c0094a6794ce)) (q (w 0xd6417282e914ce 0x28a409080be93cf 0x10b40ad83ed1546 0x13dc56a831f0872) (w 0x159c2f385c512d6 0x165c2cd82630bc6 0x5f417282eb05b2 0x91c1ac852d1656))) (q (q (w 0x18da533c01513ce 0x2da62d28aa392f2 0xfee2e2846f07f5 0xfec5e7c5e3145d) (w 0x279c123852d02b6 0xbb21fdc35905d6 0x1ef427e80e504b6 0x1eb447b868f0d1a)) (q (w 0x2b7c00580111052 0x114423388d115aa 0x165c2f185e70b8a 0x56c1fd859b07c6) (w 0x2cac0be82eb05b2 0x14b4533824706b2 0x218a176c96313ce 0x2f3c1ac43e389fa))))) (q (q (q (q (w 0x135a1fdc9e70a5a 0x2e4c42a88430656 0x1e7c3bf80ff111e 0xbac16c8873100e) (w 0x14b417681551656 0x119e1ac89e7048e 0x212c1b2849b0f9d 0x1f0a468c4d70f9f)) (q (w 0x1dd43c1877306ca 0x135c46887928f87 0x213426c885c89af 0x1f3c3c948d190ee) (w 0x1f0c46884d70656 0x20dc5a8877089af 0x135c41d88390f22 0x2d4c3a444d792c6))) (q (q (w 0x214c438877d10c6 0x22c226bc4d70f3a 0x135e26b87498222 0x1ff43fd84d90ff1) (w 0x28a426b880b100a 0x179c1e18471085a 0x25ac5c9854b0ace 0x171422885970b36)) (q (w 0x55459582eb05b2 0x279c123852d05da 0xbb61fd846706b2 0x166c2f184f70b89) (w 0x91c29682ed0b2e 0x1fba176c35913ce 0x2a345778b4d031e 0x36c2e984fd0576)))) (q (q (q (w 0x59c34681690fba 0x2f0c0c28aff0f72 0x3ac0098009178a 0x152c2ae8569001e) (w 0xa8414d82910a26 0x165a1acc2ed053e 0x17042de835905e2 0x277414442ed85da)) (q (w 0x96c27e818f169a 0xe342118a9e85e3 0x16941a281a30a52 0x1474290853f0b52) (w 0x13f40e182f10412 0x19b437d86e71216 0x96c14486691326 0x24a42744359831e))) (q (q (w 0xfee06d8459022a 0x1dca233c071108d 0x1f02238c0e501ae 0x135e00780130012) (w 0x1401381e50431 0x15a6080878c89b3 0x1f063b580d90ff5 0x1f0e10588d911bd)) (q (w 0x1a3226bc86f09ad 0x21f400780130012 0x1f760098afe8f9f 0x23c23f7c1570f05) (w 0x201406b806d031e 0x14f2458c76b0e96 0x1f0a468c54b06be 0x28542f947c380da)))))) (q (q (q (q (q (w 0x1f0e0e187c292d7 0x1ce24eec3ed0b35 0x1ec1db49e78bea 0x3941464a158656) (w 0x824020894e94cf 0x3fc583494f841a 0x2a7e0dc8208951b 0xab415780450395)) (q (w 0x674137817095ff 0x1ec41d4b4d8a1a 0x2d4e03d814696a3 0x2e2a5c9c6c1156d) (w 0x102c5034bcf8d72 0x1c6e38d847e940f 0x86a524c4711491 0x1b40a24bd1832a))) (q (q (w 0x128c3444bd38222 0x2574586890e97ab 0x2f661ea869497af 0x1a525edc1ff1625) (w 0x2f525eec4a70946 0x7ac4524bd5894e 0x22962c5858507aa 0x168a5efc35f14e9)) (q (w 0x1945164be18802 0x16242ea84ec945b 0x2f960a7879297c7 0x13b25f3c6fb0a75) (w 0x5343c94be98932 0x2fb61bc870497d7 0xb5c4fc84ab0f25 0xde40144bef8586)))) (q (q (q (w 0x2fce08685fa97e3 0x279a5fac37914c1 0x28f25fbc54d17ce 0xd7c1bc884b0222) (w 0x234e29188d2947b 0x2fe6487837912b9 0x212c4ae81110cf5 0x2ff602d809297f7)) (q (w 0x1e4a5ffc1571099 0x55c2384c0182a6 0x1122602ca331807 0x11260a282b100ca) (w 0x1d42603c0ff1801 0x5543a84c09829e 0xac449f89989817 0x86410d81b9030e))) (q (q (w 0x18f43088448927f 0x183c60244498be6 0x30061668c00980b 0x17dc3408c051099) (w 0x212c0888bfb055e 0x17d449e8856980b 0x11c45248a450522 0xb0c1668793029a)) (q (w 0x212c4ae8111180a 0x194c0e54c0584b6 0x129c1a585570d2a 0x162c2c482ad084a) (w 0x1844461893713f6 0x17cc1ef810d0c1a 0x258c426867b13ce 0x194e2fa884f1026))))) (q (q (q (q (w 0x27ca47ec31911f9 0x2f5c0f289d506f6 0x61c032821d135e 0x55c2388999027e) (w 0x19f4487860f0c16 0x301c157867b0d02 0x215c3a885f50ca6 0x87c11d8239045e)) (q (w 0x301412d85c70406 0x852329c7fb10b2 0x239c1478065030e 0x5340dc877308e2) (w 0x19c43088793055a 0x19ec2f980ff0c7a 0x96c4b1884d0bee 0x19409f467d90b2))) (q (q (w 0x55c238893f927e 0x301c15786810c1e 0x216412d86530cfa 0x1b545f146538ff6) (w 0x279c45d83df0c1a 0x54c2fa8963109a 0x8ec11c88570ea2 0x19f61668793043e)) (q (w 0x258c42685f714bd 0x19f417c81530522 0xb343c9814d08e2 0x216412d86530586) (w 0x24040a446538ff6 0xf7c5f441498562 0x12ac49b467d8bea 0x17d44b1884d07be)))) (q (q (q (w 0x279e07085fa93ab 0x249a5ebc6c11469 0x9c3f34be39582 0x301609184f897d3) (w 0xa222d7c4230b5d 0x9cc4e34c0d830e 0x38401d85fa938f 0x3fc51c814501ba)) (q (w 0x258c25a895c8077 0x30462958b26981f 0x212a609c9d910b1 0x53425e84711466) (w 0x22ac1ff83bc982b 0x8bc4eb87b887ff 0x258c2244c17846a 0xbb442b884d0bf2))) (q (q (w 0xbac3c980ff0586 0x194c42d8c170ff6 0x11c412d8a5e8893 0xbe414882a110b2) (w 0x258c3fd8c170892 0xbb442b884d0bf2 0x1fea224c65310b6 0x24fa609c2c31826)) (q (w 0x3fc60986810c1e 0x11c416181530f26 0x216c60b844902ae 0x276249fc7fb0ca6) (w 0x16f450c4c1991fe 0xa4442c8a4912ba 0x3fc49f82f902ae 0x305c22481530f26)))))))) (q (q (q (q (q (q (q (w 0x11263fd865310b6 0x29d442583791501 0xffc249835f0736 0x2a2c0a2883700ca) (w 0x1afc60a879301fe 0x13b436c86d10c7a 0xf7c17285b30536 0x8e411787510f72)) (q (w 0x17e46078493046a 0x1afe42682ed10ae 0xec1c983471261 0x4b427584ed0852) (w 0x18bc30786d50256 0x1a04609403b81fe 0xbac3c980ff0076 0x1edc42788130586))) (q (q (w 0x215c2fc8c0f0926 0x216c224884d05da 0x2b6a01dc7fb0ca6 0x212c3a8811107be) (w 0x303c24984bd029e 0x292442c412d8bf2 0x4b43c980ff0727 0xbe414882a108e2)) (q (w 0x1fec42686bf0076 0x112460782ed10ae 0x171201dc65310b6 0x17943dc829f0a62) (w 0x241c23482e505d2 0x20da096c851102a 0x104452c819106ce 0x21644298999080e)))) (q (q (q (w 0x213c2d9829b0b8a 0x11a419f82ed0f6e 0x212c4288815120e 0xe4a1b3c35f096a) (w 0xd9c3dc8b5d0522 0x18dc4a3860b086e 0x11c454686db0c6a 0x4b45d381570ee6)) (q (w 0x12d43c9884b1426 0x1fec607803b098e 0x1124249865310b6 0x14841a285288077) (w 0x92c4ee412d8a3a 0xe4e0368c0886cf 0x10a6107813d051d 0x1ec41b8a3d069d))) (q (q (w 0x3e440a885100ca 0x2fca224c1111096 0x14c630185298212 0x10a4165818d0312) (w 0x249452e82ad058e 0xb1e2f986110ce2 0x18444ec80ff17d5 0x112447387730be6)) (q (w 0x22ec363860f13b2 0x70c42a85f30c22 0x1edc2fb825b058e 0x512165c813109e) (w 0xb3415487930726 0x22ec30782c70596 0x21342fb885904b6 0x1edc427881312c6))))) (q (q (q (q (w 0x1fec42d803b0fc2 0xe4e0ac87508597 0x3744f3444980da 0x6340c4876e8bcb) (w 0x17f20e0c1bb0382 0xacc224867f1216 0x17f642c825b180e 0x18d447f8c01055d)) (q (w 0x96c42d8c07028a 0x18be3f0844910b2 0x21543178bf91751 0xb2c2fe81b90386) (w 0xb2e01d87e10ff6 0x16a22fec1c313d1 0x13fc2d7c5a50b5e 0x180c30486430e46))) (q (q (w 0xde452188368c5f 0x6e45fd854906be 0xab4147813d10aa 0x26bc12d89d90bfa) (w 0x1aa447f867110b2 0x63c45d8a510be6 0x214c17688570bf2 0xec3f089630ff6)) (q (w 0x1812329c84d0596 0x82235fc07700e6 0x83a49fc1ed0376 0x17cc4928a5d027a) (w 0x1c0432283329333 0x162c45283cf07b6 0xa5a322c5f90a3e 0x18fc4a7867701aa)))) (q (q (q (w 0x83400d86450a4e 0x70c192826d031e 0x288414782911332 0x19c43728709127e) (w 0x17cc39d88c1124a 0x96c17688570bf2 0x213c409818f10b2 0xec3f087fb0f6e)) (q (w 0x21344b182cb0b8e 0x35642986530586 0x4fa322c55d0b31 0x564329c75100da) (w 0xfa42cd46778c1e 0x2efc33b866e914b 0x19de603815708e2 0x56430784710ca5))) (q (q (w 0x301c4ec868102ae 0xa3c0c7862e8ca7 0x264c30581c30376 0x4fc31a8637131a) (w 0xe4c12d806d0452 0x55c3b98471052a 0x213c33b865304da 0xbb442b85c70f6e)) (q (w 0x1f843fd8859180e 0xee06a82cb0076 0x15244da8055069d 0xb2e1f883f681ab) (w 0x1c7a1c9c1c30559 0x132c2ad43f196be 0x132e2d98b2287ef 0x13f452889db0a7d)))))) (q (q (q (q (q (w 0x19de379812c8ca7 0x14f238fc52f063d 0x199412f493f945a 0x19960e783a284bf) (w 0x44e30086290225 0x18a60a388d9041d 0x113a46cc0850435 0x824a7c2fb05fe)) (q (w 0x1940c382050436 0x2a412f4205843e 0x7645b5425f82c6 0x39448f86d6931b) (w 0x266604189d2923f 0x296a4eec0850439 0x1b43a249e780ca 0xd6e1ad803693d3))) (q (q (w 0x2c7c3a783cf0eb9 0x28b616981849427 0x166a51ec5f510e9 0x9261f6852d0492) (w 0x2f1a0eac1d51569 0x47a524c185001e 0x1d6a53ac013001e 0x112a540c75d0aba)) (q (w 0x1cd452286b908ea 0xcac4644adb9176 0x1cc415d4ba9831e 0x1f7644487dc8e63) (w 0x2f1e3b084990ea5 0x2fce3d0810110cd 0xb02365c85f0d95 0x1a5253aca4914ea)))) (q (q (q (w 0x1faa252c4a9094a 0x23e454944a98c7a 0x25ec50348f9831e 0x2aa45224bfb93b2) (w 0x3944254c019532 0x302630787ea980f 0x47a19ac3430669 0x29d2607c005000e)) (q (w 0x9dc0754a7581d6 0x26264c4828e9827 0x288a5bcc18f16f1 0x543464a238816) (w 0x15344224c158022 0x4c3494c179086 0x1a42349c00f0012 0x306e00780090026))) (q (q (w 0x217c3dd8817118d 0x165c0ff83a2983b 0x4418289ba983f 0x19d414b4c218612) (w 0xaec127828e8ceb 0x3096202868a9847 0x25ee2d4897b0565 0x1e7a613c18f16dd)) (q (w 0x5343cb4c29829a 0x12a625486c89857 0x225a616c07b0fd5 0x1d6a617c89b05da) (w 0x2c8a5e9c80717a6 0x227a618c17f05ca 0x225a619c5f90bee 0x93261ac8090386))))) (q (q (q (q (w 0x1fe261bc17b02fe 0x27f44044c3980f6 0x2114114874e93fb 0x306660c86349877) (w 0x1d1261ec51303bd 0x5ca61fc74b01fe 0x25ea1bfc30506fe 0x2f4c4324c4189fa)) (q (w 0x116406c8ada97a7 0x3c00487bc95b7 0x221460d4c438026 0x311619588909837) (w 0x2702621c8611885 0xc40484c479492 0x246036874a8063 0x286a624c14f0ea5))) (q (q (w 0x28e2625c7711552 0x116442d4c4d81b2 0x2e3c2cc4c4f8f0a 0x1e94616884898a3) (w 0x315622c877c98a7 0x315e41c80710ea5 0x2a4260bcc171091 0xde44dd4c59829e)) (q (w 0x316e0a787589377 0x2aa262ec55d03bd 0x317e0a3814300f6 0x3186406811110d5) (w 0x226a5f2c4ab17c9 0x1a52631c80d0386 0x31961ea83db08ba 0x1d6a052c0a51645)))) (q (q (q (w 0x7f41264c6782aa 0x31ae08087fc98d3 0x31b651c8a330f29 0x82a637c1690a91) (w 0x1e6c34948e591ca 0xddc54a8ade8d27 0x116442b43778632 0xf7c3d04c718f02)) (q (w 0x27e44334c738e8a 0x2d665ac885498eb 0x31de3b584590ff5 0x31e63b184590f25) (w 0xe12233c4670ebd 0x57c5a643858736 0x2a4e26f8a92969b 0x1d1a596c4db1659))) (q (q (w 0x137c50a430f861e 0x1346268867c8e8f 0x2e8a33ec1611565 0x138455e4a1582c2) (w 0x2af618a8c109567 0x24720e0c1630381 0x205c365491d89c2 0xfde28583f68d97)) (q (w 0x1dba1fdc4d307f5 0x138c54c44d382c6 0x137e26f8ba88edf 0x18ea40bcbaf057d) (w 0x136c5a544e389c6 0x18ee1868abc89b7 0xdda386c5f50e19 0xc5426443779596))))))) (q (q (q (q (q (q (w 0x10bc18c8aec8993 0x2922217c3830836 0x3ac6234a9983f2 0x2b2e0f981e2957b) (w 0x289a576c54d10e5 0x8a43ad4b4b859a 0x1faa5d1c1c3186a 0x21ac3d28ba980da)) (q (w 0x2ea43d14baf8ec2 0x1f725d4c75f10d2 0x170a608c2d505a6 0xf4c54945c385ae) (w 0x253e4a78812988f 0x2c4a63dc1ff170d 0x286a572c1d915ca 0x1bc26e4c7d81fe))) (q (q (w 0x1d843c2884916fe 0x31343ce4c7f90b6 0x313642988050efa 0x154a1eec3dd0d11) (w 0x1d62011c51d0046 0x2bc22a9c8910452 0x12433e4af18202 0x2f1e1ef8bc69903)) (q (w 0x1d721eec3d907b9 0x320e0ac8aaf1516 0xb9e173822f05f1 0x321616680ff055d) (w 0x4418280870781 0x266a643c00b0606 0x54c6414c89830e 0x322e51c879c9907)))) (q (q (q (w 0x2e1a646c14d0ef9 0x293441c4c8f82d2 0x12f42454c918ff2 0x325619588469927) (w 0x325e0b181650b51 0x4542268c951125 0x26dc0fa8c5c992b 0x2df42f38be29933)) (q (w 0x31be4898c6e97c7 0x2e3264dc3b90701 0xfb41df4c9d89fa 0x30962078c24993f) (w 0x215264fc321193d 0xdcc5024ca189c2 0xd76279835c86e7 0x4c659081311431))) (q (q (w 0x152454b82b71431 0x48c0144ca386f2 0x30f2652c00b12c6 0x23da61ec50f0302) (w 0x13844294ca789c2 0x32ae27088569953 0x29de006811b14ed 0x27d2656c18716bd)) (q (w 0x184e2f885d70c26 0x32be18183050775 0x17c429c86f50b05 0xc641ce8ade8deb) (w 0x144428985949963 0x25cc480813e9967 0x4fe3c887f91552 0x1d421b9c30506e5))))) (q (q (q (q (w 0x32ac1148cb589c2 0x1fee27087fa996f 0x23f44aa89131409 0x258c27c8963121e) (w 0x153427e86f49973 0x32ee1bd8a768deb 0xb4265ec4e10075 0x18643448685095a)) (q (w 0x58c129822b02e2 0x27ec2ec85d705fe 0x1c2439689f5131e 0x149437c897112f2) (w 0x1bd451885090a4e 0xb462a685f109fa 0x33a292c4e110b1 0x171421f827b01ea))) (q (q (w 0x1bd416885230b56 0xa9408b89c90a4a 0x122c244835f197a 0x10741f48cab0786) (w 0x24341f58cb50246 0x243c4898cb9015a 0x32a4650896312aa 0x160c1488ba4819f)) (q (w 0x11c4338860d0516 0x16a40ab871d0e32 0x258c2f887fb04b6 0x26f44a840f58a9a) (w 0xdb213dc21f196e 0xb0c350870b159e 0x93c12e82bb0c0e 0xbf40b081b90092)))) (q (q (q (w 0x1cdc518853b0b52 0x15344fd870912e2 0x2cbc29985c485a3 0xee42438b1b17a2) (w 0x87c65b827b12a2 0x32ec653801905a2 0x278c29284fd01ea 0x32a40678401082e)) (q (w 0xf0c1d384731942 0x48c1f48cab07ca 0x32e4056890d07d6 0x258c4aa890f1226) (w 0x258c65c83e91622 0x26bc65140ad921e 0x16c45fc848d197a 0x255409180ad155a))) (q (q (w 0x32e41f483e507c2 0x25744b1890f1226 0x12dc2708792815b 0x21a067c0ad12c6) (w 0x152404c80f58422 0xde45a78ca505b6 0x241425a8a9d0c76 0x12cc4d784b1063e)) (q (w 0x2554487895f015a 0x272c1dd427b92c6 0x28c42d2835f050a 0x1cb437089710e6e) (w 0x153427e85f10bae 0x1c241928584850b 0x28c44c089710586 0x148c1a983bb06be)))))) (q (q (q (q (q (w 0xa4414285ab0b8a 0xa162a684fd0be2 0xa42488119194d 0x32ec4b88a3106be) (w 0x184c3fd872d0802 0x124c2f887130bae 0x33c4af8955120a 0x1534654852509fa)) (q (w 0x26bc4878b0d1942 0x12d4486827b1956 0x329a168c0ad12c6 0x1fec1618cbb162a) (w 0x124c2f8844313f2 0x2c34650854d019e 0x9ec65589af121e 0x2b44b184b5121a))) (q (q (w 0xbdc10b895086db 0x14ec0c3818f0372 0x1cb437089710a42 0x2c34650854d09fa) (w 0x32a413d8cab135e 0x243c25a890d0a4a 0xc7c1a985c50642 0x12cc4af8a050962)) (q (w 0x16ac4aa8963015a 0x11c43a642d185a2 0xaf40ab86ff049e 0xb0c1af84851462) (w 0x110c4fc836d0ff6 0x13f42f8833705a2 0x2c3465082850a9a 0x32a413d8cab135e)))) (q (q (q (w 0xc7c0678525140a 0x255448284b10966 0x258c25a890d12be 0xb460568493121e) (w 0x55c12784710515 0xb3433887fb057a 0x28c44c086ff0586 0xb441dd835f090a)) (q (w 0x328427e854d050a 0x32a413d8cab161a 0x124c2928a05135e 0x243c48284b5121a) (w 0x12c42598955063e 0x33c4af8963015a 0x33e1208a48815b 0x3d616d80f50a91))) (q (q (w 0x257213dc0570a91 0x5d464740ad815a 0x75c37e417582da 0xb4663a8864850b) (w 0x1d4a16dcb770b31 0x2b452688bf00de 0x1d8219bc0ad1922 0x63c32e436d80de)) (q (w 0x23ec54543eb815a 0x24da221c0ad07a2 0x2bb443a4487815a 0x1496056873489c3) (w 0x50a2ebc0ad1181 0x2b022f8c0ad122e 0xc4c3d446138aba 0x197648082b28c33))))) (q (q (q (q (w 0x13aa342c111055d 0x2f5c62944eb815a 0x1a8642487a51136 0x1e42254c4a9156d) (w 0x2adc3cf46e1956e 0x2b423d86e106ca 0x1c2e03d83ea8deb 0x2122389c18f0eb1)) (q (w 0x21e238cc83b0bee 0x75c0b444e189c2 0x1cd610f8a9e8e3b 0x224239bc18f1121) (w 0x28f443c470b8e16 0x2b439d474d9866 0x2b448b8b528e77 0x1fee616879c8f53))) (q (q (w 0x33a460c0ad143d 0x2b40a140cf848e 0x51e05681468287 0x512277c0ad09dd) (w 0x2b40a04145815a 0x237605688dc8283 0x11f223fc0ad08fd 0x2b423d447d815a)) (q (w 0x13b605684ec88f7 0x1132274c0ad09d1 0x2b4227444d815a 0x112e056844a889f) (w 0xeca240c0ad0901 0x2b41da43b3815a 0xec605683b0876b 0xeda1d7c0ad075d)))) (q (q (q (w 0x2b445f43b7815a 0x23c605688f0917f 0x28e247dc0ad1455 0x2b452f4905815a) (w 0x17ce05685f2921b 0x22ea487c0ad14a1 0x2b439c48bb815a 0x245e0568a5c8e73)) (q (w 0x1aa49bc0ad1489 0x2b4563406b815a 0x25560568acc92a3 0x230a010c0ad0041) (w 0x2b421b48c3815a 0x1cf6056873c886f 0x2c1a464c0ad1191 0x2b4458495d815a))) (q (q (w 0x19ee056867a9163 0x2a3238dc0ad0e35 0x2b45fb495f815a 0x17f605685fc92c7) (w 0xb1a386c0ad0e19 0x2b40a442c7815a 0x194e05686528293 0x248a4b5c0ad12d5)) (q (w 0x2b447c4923815a 0x816056820491f3 0x291a4b8c0ad14c9 0x2b456d4981815a) (w 0x26ae05689aa931f 0x23924e5c0ad17a5 0x2b457848e5815a 0x18a6056862893c7)))))))))) (q (q (q (q (w 0x31324fac0ad18d9 0x2b45694a1f815a 0x28e60568c009457 0x294a51ec0ad18bd) (w 0x2b44a74a45815a 0x291e0568c94929f 0x2932528c0ad1591 0x2b45a94a4d815a)) (q (w 0x2b60568c8a94a7 0x228252ecc091175 0x63c4784a5f85da 0x1fc4546c06d14cb) (w 0x8ec0ab875f08e2 0x222431d821f0496 0x1b0423f4a9f9126 0x1e8c43481010f12))) (q (q (w 0x222424984c113fe 0x29ea260c35f1062 0x29ee1f48a050b7e 0xcf453d84c113dd) (w 0x20c44448859153e 0xcac44944c187d2 0x14040cf8892953f 0x228444385751042)) (q (w 0x1f2a560c6e5108e 0x12cc1b8852b0a6a 0x1054244800113fe 0x190c34f8ac110d2) (w 0xc2c49886ef0d5a 0xd7c20083c90c82 0x2a7c1db844f076a 0x20c4444845b08aa)))) (q (q (w 0x1d7c037882f110e 0x364260884702b2 0x1ad417681570f06 0x454f84dc8003) (w 0x18dc31c89470d4e 0x1e0c06c81470c6a 0x5643af806f02ae 0x642c84c1108e)) (q (w 0x600081530f45 0x296a1b8c2190041 0x224c54986ab0c7a 0xf0c260884710b2) (w 0xfe43af806f0002 0x626088470002 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16175079538),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,1425454),(17,487301631484064890391735115939970007236679),(18,127242025229758921382625287),(20,114363102478471),(24,82209907541623095242637324),(29,1523798),(37,128451098641342737766514699),(38,111611974123661),(40,114363102224523),(43,8043694750228364476572),(45,16616688715103144019930474951534026758),(49,918845935957803149),(53,12322888955985366491143),(69,113261375783055),(70,1245335),(72,837748699420811279),(80,62871780364736984255660168),(82,9335151511563211866289),(86,1288115262180515862),(96,69289822828910869462437631637948964890),(97,3166841946425577600608726120151796729356886022),(98,15089733908563463725062),(103,1085492866602901675),(106,581900735574761486513669161099),(115,936862535436583047),(116,8707921672962785788108),(117,1026919683100868776),(122,4766925868627680023343532468199558),(137,1825580289944514897476308764278790),(138,12618090910408166268950),(144,119859250954395),(145,8412728724089973891266),(150,108816532138533191453835302),(152,626468692572326017162544390299),(159,4178636939199577401712405676998670),(160,157231907782670),(161,19193348118),(162,19193348110),(163,19193315342),(164,2213875024314650247182),(165,12618090910408166268998),(174,80273610948643),(179,873790146729820294),(180,873792345753075846),(181,873796743799586950),(182,124804368777350),(184,14905419600110310195234),(185,873791246241448070),(186,76171182131329593450250374),(187,873797843311214726),(194,107214464712872),(201,10847144907794660253702),(203,11678318759),(204,11275657350),(207,891425031278863905493223014470),(213,12416508038),(224,30225580726323877744304167),(228,10994520702001000833034),(229,10994736874783114616842),(230,10994736881380184383498),(234,1085496717980688557),(239,8707921672960638042284),(240,1053944579064430763),(241,1053937981860438154),(242,1053944578930204810),(248,130870204740245898366631948),(258,3288653839),(292,132505044066449),(303,282270278373146871828672757766),(305,12483723443),(306,12081062034),(317,71032730812568866141847708),(322,842269347116310662),(355,2596457944502815885657300934148130),(357,8892357580805304238225),(360,940906974040123966614305194044),(365,72846414644858892733243558),(367,1139513522142945450),(371,101166815223965),(374,2072817),(376,34760602292582298973306927),(389,14794739153262386675778),(391,120410483581133),(401,16617114724944771795730637837180223498),(402,12617973809),(409,12027664488512367419398),(410,12027736552154121953286),(411,65894058065304362475282454),(412,13826064583),(413,1058466323519676623),(414,936862535504167106),(420,13356040359),(423,68916852324294334302339214),(428,2332754435331308178302276473389103),(429,1049431081818857606),(430,70125999567891541779857544),(435,132506722099345),(438,1134986279256711183),(439,111834198576482082192375890),(440,96768432914478),(441,8412728727938801459403),(442,1085496717980852429),(443,1135036313882026189),(446,4243161012903637884942),(447,8670956114573656211590),(448,981897982156300426),(449,8634062630277010899082),(450,128657693171867),(457,11585037196439035723823),(464,76473265980763713637466300),(465,9298244509318241452204),(471,1504246261309063238),(472,12322785372643846045710),(473,1504246261309063182),(474,1504246261309030414),(475,1504245711217672206),(494,122407908650548009959440401),(497,981847947866824794),(501,576517380306714638),(504,8633913992795529773222),(505,8892357587952331268290),(507,307042983687456028022492430370),(509,34760196396652087762092057),(511,72543814313632103021019278),(513,2028466291749516060052333485178886),(521,12470404365078758055954),(522,12470512453668838203410),(524,14631469267),(525,14228807826),(532,93702893078760104319565851),(535,8634062628074497917066),(539,12765561280206010277917),(544,1058448728716075162),(545,4722803382616336842769),(546,34760011924705551143452694),(548,123700829872143),(549,1540279456911474710),(550,1540279456911376406),(551,1540278906820018198),(562,15089733922307694616582),(563,927820695726317583),(565,132502963167313),(568,1245207),(573,1558296054712647754),(574,1558296054712647706),(575,1558296054712582170),(576,1558295504352788506),(579,70375254491216),(594,123314123386407213708361757),(596,562999986703540238),(604,1139531116543705242),(610,68917073725758914401157277),(612,1008923428546789520),(613,9335133493863080435884),(616,12987070839973862924305),(617,247607957310045204831870730246),(618,1585329197751697487),(619,1008905284121591904),(620,70729023428980979902242951),(621,12765628834750780792858),(623,38689869460746877604061231),(624,9298240005718076661856),(625,70374045990929),(628,1585320401323098192),(629,1585337444088905816),(630,1585337444088905808),(631,1585337444088873040),(639,194620672491619),(640,194621209395299),(641,14942272563556993163270),(658,70375254491224),(660,14351864159359312551942),(664,2028404386283927211470834052063238),(665,131957033337000),(681,1080943082251624495),(684,102816485294234),(685,13429788193594314162220),(692,837755298705260571),(694,1135039063399416012),(695,1080994218401956012),(696,76171219020335037466517712),(697,1135039063399170220),(723,1878064824006098994),(727,112443752373284640605503538),(731,138554908508340),(737,120409073991837),(745,132502896591014),(747,3383424),(754,1751936541212729354),(760,30788875927574),(761,3539072),(765,14351864145614343323654),(766,4722848401019082522671),(767,14499438098204019736582),(768,14647012050793696149510),(769,14315123789751604543522),(770,14942159955973048975366),(771,15089733908562725388294),(772,15089887040847405711394),(773,3449143),(774,3481969),(775,3514655),(776,3547451),(777,1139543212648112304),(778,14499591230488700059682),(780,1008927827197239452),(782,3481873),(783,3514641),(786,3350805),(787,3514649),(788,211692274780913678),(789,3416349),(791,503638508409663170661393010583121042931746),(792,3547421),(793,3383583),(797,1085492869622997168),(798,3547423),(799,14794739135668052885538),(802,1139543212648169648),(803,3186987),(804,102816686686381),(806,14647165200672710262850),(807,2150183021712667094620374800023562),(809,4722884455657577725994),(810,3318087),(811,3383599),(814,1292565532004139034),(816,316946806048744545341571121166),(818,623994626214584604382704558251),(819,3383607),(821,3800254485006878162958),(824,3547447),(826,30225248653401504820248600),(827,123323641973908741550309414),(828,3350841),(829,576493741612089370),(830,247605539200129040543652315146),(833,1612345298024710191),(834,1414180314800414770),(835,80273610948709),(836,14942313105852063088706),(837,2028448957264014187361744988487686),(838,80273610948710),(839,80273610948722),(840,1080944184179867760),(841,810742502202245148),(842,15052993570294320398402),(843,1053922586415644778),(845,130307833077937),(848,623992509561040302441979666479),(849,2892111),(850,2744635),(851,3481935),(852,3514703),(856,3383639),(857,2842967),(858,3449175),(860,3514711),(863,14942159963120948363279),(864,2842911),(865,1058449279075868826),(867,3514715),(869,539779337260333621221463228444),(871,1139513522478481561),(874,3514721),(875,19193847834),(877,414381198463688726),(880,104579684157854059401461838),(882,3449191),(883,3481959),(890,856725236946691794672770834514),(891,2973999),(893,3481963),(894,96218677100678),(898,120960977551507),(899,68725987041368),(901,8855013677710841339946),(902,563012083009585200),(903,70374650470470),(904,684627416971264024),(905,79167991635984),(906,7505378012115240624332668513173542),(907,1670894292203814954),(908,1135030265225158734),(909,27808651491857247890653210),(910,7158178969948368552070),(911,72846377841457033391915177),(914,114363101438023),(915,100949254004974105169363023),(916,13577312604388663763017),(917,4722848418613416312911),(919,8412728727938801418434),(920,8633923006042299809964),(922,1360184405720948774),(923,131948911910951),(924,3473536),(925,3440768),(926,563012083009781840),(927,14228807859),(928,1053958323832209555),(931,12322888959833657655343),(932,119857236893723),(934,138554573062273),(947,15200693639618629337136),(948,72846451646456524242100418),(951,70374046162966),(964,157236270391325),(965,120411087610010),(967,542281213413427157804422217866),(979,70730204160228680669446282),(980,355815160042274838),(982,837749804301860922),(984,508950193568432145),(986,927821796849270862),(988,98967590600790),(990,981864992377716826),(992,102264782405655),(993,3948013091778749390865),(995,8634058125577939419334),(999,98967590600806),(1001,9335151511563212128460),(1003,1135006073687965820),(1004,8670987648019868237962),(1005,8412710712440109154446),(1006,98967590600818),(1007,932341891634348177),(1009,139102986313901),(1011,15637733510),(1012,103366643761299),(1013,157236269916174),(1014,76472970792326687394119834),(1015,15100428312),(1017,16443138194),(1021,10552240227784933892143),(1035,8154375214670621786268),(1040,12765709907790410670109),(1105,8264925050529462878257),(1106,1085495068646301872),(1107,100949475365906288218857546),(1108,1026942225639678146),(1109,113813011112078),(1110,1360113478899417105),(1111,1135039057694302232),(1112,6862873421732043423791),(1113,783720353071489158),(1114,1008908577555570715),(1115,119859250511899),(1116,2892063),(1117,3506304),(1118,8634067138824843673804),(1119,8590114830),(1120,576511335945879578),(1121,70375254458448),(1122,1080943082252017745),(1123,2028448957264014187371642338213922),(1124,4722884455657577693222),(1125,79171682689039),(1126,1058466873409683663),(1127,15839617219),(1128,1630433370859986986),(1129,132502963200105),(1130,1058448728514674830),(1131,1360143715536330794),(1132,932341891634348167),(1133,113813010046991),(1134,1585329197751664657),(1135,157236270161934),(1136,11142315338119512449038),(1137,1062978716488294539),(1138,216198623455821838),(1139,157236672536590),(1140,139104596893867),(1141,1139543212648366288),(1142,7490080713748104462364),(1143,1771099121151069306894),(1144,216198623187353614),(1145,103914385932346),(1146,1053937981860438159),(1147,80273610948694),(1148,31133049948876930831212558),(1149,30789681201166),(1150,123709756661965),(1151,3416379),(1152,2580767),(1153,1134987379708313724),(1154,157234122432534),(1155,9335079445721964413122),(1156,1950085030084952078),(1157,3481903),(1158,70372502683670),(1159,3408000),(1160,107214867234971),(1161,14765744323),(1162,157783274340374),(1163,576493191252230170),(1164,16980418780),(1165,896344759033901351275193958474),(1166,48384350666778),(1167,47832514314266),(1168,1292596318933663766),(1169,576517380373864462),(1170,3547439),(1171,9335079443522806939842),(1172,2892119),(1173,8412701700842472407194),(1174,3416445),(1175,851277642123919406),(1176,14315123807345938333762),(1177,139100771729562),(1178,16980418748),(1179,8590147606),(1180,1589797059895279630),(1181,1062978718233223343),(1182,132503769120943),(1183,109415461452963107158966287),(1184,2213875028713502097430),(1185,103366642786331),(1186,1139534415481421978),(1187,3416411),(1188,1135004421198839854),(1189,2744607),(1190,360331405596770321),(1191,22951780374),(1192,1504253408134668358),(1193,70730204160226477888061574),(1194,454634856505781752285016908601761049657410),(1195,102816082509963),(1196,7158124910807975280774),(1197,12507189738243388162054),(1198,19193348121),(1199,157234122432537),(1200,981847947531182163),(1201,563012083009732650),(1202,8634085096041432768608),(1203,1008926173768187931),(1204,102265051201563),(1205,576487143736950822),(1206,1135030266030686301),(1207,8634085135073625366571),(1208,576493741612023834),(1209,94905289007684416478355482),(1210,8264988106421938421811),(1211,1032508187134746197703323435050),(1212,3449203),(1213,34760233245086644238106650),(1214,12416565415),(1215,119852807610407),(1216,70374045958161),(1217,103366643761203),(1218,1135037413930401964),(1219,102816753819802),(1220,1844886099645736075278),(1221,8633918497494601515146),(1222,76171218808635065097347241),(1223,576514084724989977),(1224,2170465435547780508135207559380998),(1225,3416435),(1226,1630414672786972770),(1227,113813010628742),(1228,932341341543014539),(1229,8633913992245169733770),(1230,123151745146919),(1231,4243021385369251004438),(1232,139100771664026),(1233,102815948423322),(1234,11677646887),(1235,9298244482926741102748),(1236,8892357580805304344770),(1237,30789681225742),(1238,648580475258585169),(1239,227),(1240,129207784136843),(1241,1058466322848465038),(1242,129207784038539),(1243,1139543212648317098),(1244,9335034370685913481267),(1245,71032730817082911062605962),(1246,932356185352691847),(1247,1058448728581857422),(1248,139100771729578),(1249,139102985822269),(1250,1139544862318485724),(1251,139102986346675),(1252,990912328639144083),(1253,86446830160559465074343983),(1254,1418692713071067178),(1255,139104060407989),(1256,103915594293390),(1257,96218677321870),(1258,8264704357103479005201),(1259,16980345013),(1260,1414193508939948058),(1261,3416427),(1262,932341341542989959),(1263,7181459542),(1264,139104597278907),(1265,32342123342444148407058446),(1266,139104597409979),(1267,19194306647),(1268,702640709861343247),(1269,14698438810),(1270,1058470171944542378),(1271,1085491220020134095),(1272,1058466323049865370),(1273,8302021235300703092878),(1274,1288149350664855574),(1275,13577871088677286715472),(1276,14020088508102268911676),(1277,13577366650333239574576),(1278,8855274904080005603375),(1279,8412728729038447247554),(1280,120410617782426),(1281,1844890605994411081750),(1282,1026944424662892738),(1283,13651113095329869389883),(1284,8117553783566343815315),(1285,767614105156092539241568190486),(1286,1914089222441615402),(1287,1085491219147604166),(1288,8855486591412219510928),(1289,1080977169931051089),(1290,247606446115881703097323814922),(1291,1058466322915647686),(1292,1139544861244612796),(1293,157236001456153),(1294,1288079527045734425),(1295,1288131758479573094),(1296,1396179110363332646),(1297,4612203985716957077578),(1298,1292566082363932698),(1299,3210003717241516040217),(1300,8634067138824709456076),(1301,12987084357369814777885),(1302,878305843736838312),(1303,132506990739625),(1304,13356005721448725102666),(1305,157236270161942),(1306,12765628834750780792861),(1307,134702725243050),(1308,7600896313669523464214),(1309,132503702012077),(1310,10552465453950152597526),(1311,269902967976462551764787347462),(1312,1139539913509396685),(1313,12322934001327489499150),(1314,576529478290440221),(1315,12618500737974256984086),(1316,1026919682631098536),(1317,13577312604388730871887),(1318,70374851567638),(1319,139104060407995),(1320,576522881220673615),(1321,157235464757270),(1322,16443482301),(1323,11811659833),(1324,1080992017566744744),(1325,19193847822),(1326,70374851321870),(1327,16174252146),(1328,1085491219147604103),(1329,12617908281),(1330,463897153052524558),(1331,170430141235238),(1332,9335137998014477091017),(1333,76171182131347188388020378),(1334,1080926589241925649),(1335,130307229155533),(1336,129207784259659),(1337,71032804631083553853604034),(1338,68916815340722098231640220),(1339,120410080764043),(1340,170430141235250),(1341,72846193360508246394757314),(1342,1080994218401956011),(1343,1139544861982859477),(1344,9335119933581074186256),(1345,14832787602),(1346,102816283861146),(1347,132506990280809),(1348,284758551638698843234070356047),(1349,157235464585233),(1350,463897153052524561),(1351,129207784546474),(1352,113259361722383),(1353,12322888959833724805134),(1354,9298240006267967611082),(1355,76171182131347190535807180),(1356,1067478468093370536),(1357,7158129430352400441490),(1358,623994626214566603730171035842),(1360,1878064824006230098),(1361,3039519),(1362,113813011087375),(1363,188022394642514),(1364,927843788289327131),(1365,2068998919981883390543564107759622),(1366,626470204061682465020520759490),(1367,1080966175620202523),(1368,1085496718383251629),(1369,47832514314254),(1370,1085496717980573866),(1371,1558314196654506013),(1372,19194404951),(1373,3039579),(1374,9335079424828491792552),(1375,1582191371073917348503010435743750),(1377,132506722107537),(1378,163425616307353245215308726278),(1381,1053939631262097546),(1383,1630361895557636173),(1384,1058466873409495179),(1386,1026940025743884441),(1387,12685041810),(1388,102815746965650),(1390,1139543212648243401),(1391,120960977633482),(1392,9298167934925336166493),(1393,70729097265498520244568235),(1394,76171182131326297667141807),(1395,129205167038618),(1396,1666447868389384242),(1397,120960977158219),(1399,837768498281513018),(1401,157236270391355),(1402,139104060407965),(1403,97318524043280),(1404,139102986395829),(1405,103366643843242),(1406,138554908508349),(1407,777516413555760094553181634604),(1408,139100771164253),(1409,1026919682966675598),(1410,1139534415481356435),(1412,8412526042313250930856),(1413,102816686669997),(1414,9298240006267967594703),(1415,119310971953354),(1417,7158183480145401471146),(1418,986399381686542483),(1419,6862977020473640075402),(1420,1139539913509036205),(1421,842269349196808334),(1422,112443752373284640605765714),(1423,1080977166776803345),(1424,1103511116020621519),(1425,9335151511563211866284),(1426,120960977592525),(1427,72846340947976033335263408),(1428,127557845844085),(1429,1139543212648366256),(1430,12322906976431257542726),(1431,125356742115463),(1432,842272097774551186),(1433,139100637470891),(1434,623994626140594960057253593254),(1435,71032730812578761746538634),(1436,1058470170803527855),(1437,15385147569556775780426),(1438,139100771778736),(1439,96768768688143),(1440,914332989407846546),(1441,139100771713193),(1442,72846193360509896266252482),(1443,1139544862318485692),(1444,140212952286151590811827214222322659819554),(1445,4612077864033380966425),(1446,1819518574713471015),(1447,1058466322915647630),(1448,1008919572671488015),(1450,9298212923638247186507),(1451,927825092632322126),(1452,1053965468308422745),(1453,1008889887065841751),(1454,139100570378413),(1455,96768768655499),(1456,1085491219280551951),(1457,128104850071694),(1458,932339140640465030),(1459,9298244509314483323049),(1460,1292596872448065586),(1461,1135039612953428137),(1462,120406858768467),(1463,13208386729564038815782),(1464,71032804604059206437519502),(1465,15637995687),(1466,139100570427568),(1467,8744810635517526139046),(1468,13208337187767973437487),(1469,96768767614991),(1470,16175112368),(1471,1135020364117237831),(1472,7158129430351393734795),(1473,936862535235526801),(1474,8265069165717538734161),(1475,9298240006267967209642),(1476,4624869764775942602002249773301894),(1477,12618581872587074895894),(1478,13355924648408021327914),(1479,1085482423054205080),(1480,8412566580757278351528),(1481,1292601818639646749),(1482,13651113095330339184727),(1483,1000293334364073782189368819741),(1484,1062978719843836079),(1485,124806650757288),(1486,103366643826731),(1487,102816686661805),(1488,927820695726858321),(1489,594281947880267333963476230187),(1491,12617900201),(1492,10552519480652201869359),(1493,8670843516337842946223),(1494,1085463728873414798),(1495,86447494243329625943932975),(1496,9298240006267967250602),(1497,120410617364555),(1498,71032730772044712946819206),(1499,71032730772026571004960902),(1500,66195846802871445708161179),(1501,1058466322915647688),(1502,1044958823440687288),(1503,1396179110363332630),(1504,1139513522210095258),(1505,810742502202212376),(1506,1053941280395296874),(1507,76170370064718250629636177),(1508,927840490828922958),(1509,1085463728873611399),(1510,113254932537383),(1511,15828315341412536877078),(1512,792729753027199111),(1514,122408351372412926619615298),(1516,1010193227901060127682560852034),(1517,71636012991137276994363562),(1518,123315045737123898500644930),(1519,1558357077675171899),(1520,1666447868389384290),(1521,76473450416684750496833712),(1522,653090671955779670),(1523,1914089222441812010),(1524,15637733519),(1525,10268360732),(1526,1058466873409659027),(1527,940891558501511095802221305942),(1528,1058466322915647623),(1529,1080983767806246939),(1530,8892389113150192607367),(1533,35063091929836598136889370),(1534,24846642980786600741089406530492738447876611489798),(1535,10268442710),(1537,1843223),(1538,68917073743777711762563266),(1539,14630469655),(1541,10268360720),(1542,170435509944370),(1543,119857237680263),(1544,103916399558770),(1545,1103507265045233832),(1546,13087326310),(1547,9298240005716868702286),(1548,1292596319000944666),(1549,1080962878159519856),(1550,539769061058762446553242501160),(1551,9298244509318241558704),(1552,129205704016046),(1553,11437828105245613670422),(1554,19109680895795185690677187267669344262),(1555,13208386729564038815791),(1556,128653128974364),(1557,123155570753564),(1559,128651182866538),(1560,1139544862251368629),(1562,8855491099955487432747),(1563,1080963428250927248),(1564,927843781712404495),(1565,8855364976073895190575),(1566,129207985717422),(1567,837755302261776400),(1568,284758551601710761349782781978),(1569,981883686357368922),(1570,1080925489059192903),(1571,100949475365900790123339790),(1572,119857304256528),(1573,86445796998759657125896270),(1575,1134990677303369817),(1576,8892393606851329228952),(1578,684603224963620951),(1579,8043708236831480209423),(1580,113260234137615),(1581,10536927248),(1582,76473450479738993033724076),(1584,1135026965348057115),(1585,9298212957725321977899),(1586,1010193227901060130431339872281),(1587,128653128974352),(1588,8855504605810728960144),(1589,981886977240703003),(1591,581900130890490747562029564038),(1592,1080947480969617497),(1593,8855139796093801996316),(1595,837753100084912186),(1596,702645111263797276),(1597,76171182140359338062487722),(1598,1288077326143430681),(1599,9298086838245400739928),(1600,247610677356250354299502420008),(1601,10552618597779973734479),(1602,1414199006430904349),(1603,113812541128848),(1604,8633913992243559088167),(1606,10536927256),(1609,1139531116342124698),(1611,203417369329699),(1612,76473450479738993235148974),(1613,8043721780623295242378),(1614,109412029908202684592807978),(1615,1085481319381712967),(1622,96768768434215),(1623,13960339651),(1624,130306893635789),(1625,16175112400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577961,get4 s2577961 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577961 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdca1e4c6b90899 0x12ce1f48b0f1966 0x2d840c3821b0041 0x1b9c549851f00ca) (w 0x130619583c30d4e 0x214a26ec1070e35 0xb3440246419566 0x4fc42146438f3a)) (q (w 0x1a7e48889ea827f 0x2f2438dc8f90f71 0x16d454883c30f9e 0x244c5a289ef09f2) (w 0x1f2e1208247043e 0x190a54fca9111f1 0x242c2ef820b173a 0x51c31a8639125a))) (q (q (w 0x2f344784643912a 0x2a4453286429583 0x2d3c53080f48c87 0x9dc2a5864306f2) (w 0x13d42db85950ae2 0x16ac3e584930962 0x54c4d782ed0b8a 0x8417c821f02b2)) (q (w 0x3d60ab8471127a 0x32bc60a8a9114c9 0x164c27c89ff0016 0x8423880f50a56) (w 0xbe449e8159043e 0x7fc51640f582ae 0x27fc29685990d3e 0x18ec0a98bbd09ea)))) (q (q (q (w 0x1c6c3e744b185ea 0x25a460c46439476 0xec4588a9f015a 0x1c6e54884711582) (w 0x1f2e355863d028d 0x12241af8a2d8766 0x190c29685c50862 0xb0c560871b05a6)) (q (w 0xc2321ca9108e2 0x12b412e868900b6 0x18740b880c3051e 0x18e4149862b0c16) (w 0x51c2f886350c6e 0x1e443a787710442 0x212441e880f0f66 0x11c4548818f145a))) (q (q (w 0xc451688408063 0x3e41af837f0032 0x10c424584891392 0x66c2968b6b0b8a) (w 0xc6548841d08e2 0x2b6419580f91299 0x29240078bc9002e 0x2400987cf0f72)) (q (w 0xc61768a3b0062 0x130419586b7089d 0x4fe09f884886ff 0x201444781c3144d) (w 0x4fc1bf877d0f3a 0x28a42918401095b 0x7d40ff8ab50b2e 0xbb4018803b05de))))) (q (q (q (q (w 0x11c417a82c3135e 0xf0c3218a910632 0x12c44898b4509f2 0x3d40a9815702b2) (w 0x77c25640318002 0xec291858d0802 0x9fc16985c5087e 0x2a44018817f0b6a)) (q (w 0xb0c4d782ed0406 0x11c417a815902a6 0x13e44898b4502ae 0x2012018c0f50962) (w 0x3e454d89d9056e 0xecc1af87051256 0x18d431c88ff0d4e 0x21043ac806f028e))) (q (q (w 0x12b61e189130586 0xdfa260c7cb1525 0x171421f85230802 0x274452485b504fe) (w 0x269c26080650432 0x2d140a982ed0076 0x8425683c31226 0x18ec25884f90062)) (q (w 0x56417a815708e2 0x22213fc00101ea 0x2cd44df8ad1032a 0x2e7c5c8852d16d6) (w 0x3064625419585da 0xec13f8aa90ff2 0xb0c0188021032a 0xbd40ac815702a6)))) (q (q (q (w 0x27bc00080f50962 0x2812018c0f50962 0x13cc2ca89131962 0xc601885bf09ee) (w 0x2f243e7818f0f51 0x11c414d829f0522 0x25cc44740f58542 0x2dfc3ce8969100a)) (q (w 0x1ad4353844f1526 0x18d431b863911fe 0x28a409f8401028e 0xbb45b080f50ac2) (w 0x165c150847102a6 0x13d41f783c3114a 0xec2e082f70b36 0x6560138198827f))) (q (q (w 0x5aa13fc5d30432 0x268c3f482bb0236 0x25f407a813f005a 0x244c13f80210116) (w 0xe427a8a990672 0x18ec2cd8597114a 0x56417982f7011a 0x170414d82a1053e)) (q (w 0x1c447c40318062 0xfa43ab8021107e 0x87c125823b0786 0x21f45be8cb310a2) (w 0x27fc27c40318062 0x12cc4ff89ee8073 0x22e31d83e9195e 0x6645af80890435)))))) (q (q (q (q (q (w 0x1dc45a587f881eb 0x1e7209fc8490f22 0x165a13fc805144e 0x7e41bfc2f90b82) (w 0x2e4449e443f83ea 0x10fc26c8b2f095b 0x2df40cc80270432 0x12b2258c2ed16d6)) (q (w 0x10fc58481e50536 0x2dac2588b5f042e 0x3a221fcb7d05da 0x1df21f7c3ef0b1a) (w 0x1d240a4427f84fe 0x18d44a3847c895b 0x1e2420581010963 0x124c25687fd0f1a))) (q (q (w 0xec23883ef09f2 0xfbe0dc80010b7e 0x314465785410679 0x1da42e244ad87d2) (w 0x1dd463e87fc8b6b 0x1ae4227840b0f2a 0x147c37586e90c7a 0xfbc032821b030e)) (q (w 0x2c2da832b0a46 0x9fc25680f5027e 0xbbc140803b08e2 0x54c0ab8159134e) (w 0x18ec176893d0586 0x7640dc89af16fa 0x4fe0008031087e 0xfbe14f829b1611)))) (q (q (q (w 0x269c45289b5166d 0x86401381990fce 0xfbc09f8153042e 0x10fc4d78b7d05da) (w 0x2fa410c413f8062 0x74c2cb84ad842e 0x4fe21f813f0ac2 0x212441c840b0dc1)) (q (w 0x2de4425443f906e 0x208442a45b590c6 0x1a8437a840b0f26 0x31f41668c188b7f) (w 0xbb43ca886b0eea 0x54c0ab80010e92 0x28cc2b445d38062 0x2adc3ce45698286))) (q (q (w 0x102c21f8b7f0656 0x124c1af847a887f 0xc8421f89ef141e 0x1ad408a844f08a2) (w 0x15a431a8637128e 0x401882ed0816 0x174c3fe464382a6 0x11c432145d38062)) (q (w 0x174e01d81570ba6 0x1a9c10783b51799 0x16fc2da46439216 0x18d431b89470dca) (w 0x299442945b5828e 0x1ad408a897e8b7f 0x16fc0a388f10c6e 0x1b8603687508d43))))) (q (q (q (q (w 0x1ba63c4840b1725 0x190c549843f10c5 0x18e45e689470d4e 0x10fe0a386290c6a) (w 0x1f644d8800d1661 0x2a441e1843f0372 0x14b45b588a50b36 0xbd41698b7d14ea)) (q (w 0xc4176815902a6 0x55c00085d308e2 0x124c2da443f935e 0x1714291859309f2) (w 0x2a4456086a108a2 0x303c02789970a92 0xafc02b8277023e 0x54c15d8afb0fd2))) (q (q (w 0x11c401882ed02b2 0xbe410f81570002 0x183c0a340578ba6 0x1d4a2dac20b0cbe) (w 0x27bc249844500da 0xef4190835f14f6 0x2d8465783bf1966 0x6e42da80651522)) (q (w 0x10fc17c821f00ae 0x4238803102b2 0x26bc2e98a3b02ae 0x1bbc2d0812c80af) (w 0xa4c30a8ab7051e 0x8944a3860b0dca 0x18dc2f8862903ce 0x1fac0c785bf0c6a)))) (q (q (q (w 0x1dcc42986e10202 0x213c42587930ea2 0x54c02b885b0f6e 0xc4176857502b2) (w 0x840ab800108e2 0x2df454c85968063 0xbcc02bc5c115f6 0xc414f829b05ee)) (q (w 0x8ec09f40318ba6 0x17d43eb40318062 0xa7c14d813f9836 0x8640ca8216887f) (w 0x215c20584a8832b 0x12a62fa88670f42 0x18d4228899306dd 0x102c3f5837d09fa))) (q (q (w 0x1e1442d88951136 0x26bc5c3886b0f4a 0x85c21f8195035e 0xdbe10c80650952) (w 0xb64254c29b15f5 0x282456c45d3967a 0x6bc5de89131772 0x10fc1b782f9032a)) (q (w 0x85c018815702a6 0xb5457d436f8ba6 0xdbe1b7817f0c87 0x219c3d086e910ad) (w 0x9ac5a446a18bea 0x113c24f842b0aa2 0x11f429d85a30b52 0x276c4c986b509fa))))))) (q (q (q (q (q (q (w 0x18d431b8895128e 0x102c0808a1d0336 0x216c44f889b0fae 0x222c43587a50f0a) (w 0xbe416987d51066 0x24d41f7442b887e 0x10aa374cb3d05b2 0x2d22215c4710d42)) (q (w 0x153c2a8826b084e 0x168c2d4844f0896 0x276c4c986b50a76 0x9ae27e86350c6e) (w 0x122c20b83731809 0x21245de8173132e 0x1940378b6317a2 0x14fa0b9c88d13d6))) (q (q (w 0x9ac4ed84011766 0x13f40b981470c6a 0x226c3eb88950336 0x222c3b0885b113e) (w 0x12420b9c7d51066 0x14ec1af85c917c2 0x9ae4ed89930a7e 0x86c37981870259)) (q (w 0x286c0328069018a 0x9ac31a86e3028e 0x215c448819b09fa 0x306c44b87810eba) (w 0x17d43e687a11056 0xb4c15b842b02e6 0x73c374843f05f2 0xdbc0dc81d903ae)))) (q (q (q (w 0x11c4018815902a6 0x73c374417382ae 0x17d4450826b8ba6 0x5ce0188173113a) (w 0x224c5d0806f0981 0x1d7c42c889d108e 0xa6c0e787b886df 0x216c59e8b430ba6)) (q (w 0x10ae0378146884f 0x13062fa86a11139 0x102c27e8aa10c69 0x21ac44a889b1436) (w 0x16cc450878510b6 0x47c05782830b56 0xaec07c81d903ae 0x146422745a3857a))) (q (q (w 0x182c35a85a9051e 0x287431a86371326 0x216c43588950816 0x11c445087a50f0a) (w 0x9ee0ec827a8b93 0x24d459185b314e9 0x172412785a28d43 0x26bc13d86a10fae)) (q (w 0xf74033809284f7 0x1c84391860700b6 0x16a42d78405081e 0x18e400c89930c3a) (w 0x286c48182950c6a 0x1f5407c811b123e 0x16ba033c88b1066 0x27cc391835f0e2e))))) (q (q (q (q (w 0x10ac50d8849018a 0x84400c89770c6a 0x255c15f89030372 0x87c127826100ce) (w 0x99c41987d51142 0xc841e08b7e80cf 0x14ec1af85770a36 0x18dc4ed86e50a7e)) (q (w 0x6e41088a1b0c6a 0x19c15e82bb01f2 0x19e44a88a109fa 0x19c44d81d91761) (w 0x1e943c2876110b6 0x5640a987d71292 0xbd40ab84710406 0x2bea033c235045e))) (q (q (w 0x24d450c85b31492 0x55c0a9827b00ce 0x8bc17a82f70062 0x19e4d78173046a) (w 0x16942e685cb0185 0x18d400c862b1326 0x286c0b584fd052a 0x3e408d8897123e)) (q (w 0x1fa415f8bb1049e 0x20ac3e685c70576 0x24e2fa882d1106 0xb3c2aa81f10dfd) (w 0x16c1af81710a7e 0x3ec14a89f30c0a 0x51c1458845007e 0x18d4334842b1436)))) (q (q (q (w 0xae40b589770032 0x20ac3e6824f04c2 0x99c2fa882d1106 0xa542f8411b8372) (w 0x173c2e880c30316 0x6431589db0a76 0x46450d89590c6a 0x13f408d82bd01f2)) (q (w 0x8440ec81d7112e 0x306c44880930372 0x20b43c0875d10ae 0x1f343d0882b1106) (w 0x19c2fa84c1113a 0xc40ac8153135e 0xbd410f815708e2 0x19e0b98235045e))) (q (q (w 0x802049c06d028d 0x22e427640c3839e 0x117422f86948237 0x75e0ac875e82e7) (w 0x1c2427683950b11 0x2520f8c3d50da2 0x252c1da409587be 0xe5607f814484f7)) (q (w 0x1a2a1eac06d0b69 0x13b21eec4210156 0xde443444058d46 0xa7414c87dc88bf) (w 0x130631e85f28533 0x70410645778282 0x1726496890e8b47 0x1d9a2e5c00d1701)))))) (q (q (q (q (q (w 0x70c48b45cf8bae 0x1a861cc8c9a8ba3 0x1a8e1aa8351142d 0x22b2371c5f9131d) (w 0x297c44e46e98452 0x1822375c5f90bee 0x1e9c1e041ed83da 0x106406980be8deb)) (q (w 0x106620588c081a7 0x1c5e12d80ff123d 0x120238dc7470041 0x9e42f647478816) (w 0x12040e3840284f3 0x1b063608480838f 0x5123a7c39b0701 0x2e22355c6ab0c7a))) (q (q (w 0x10aa004c00f0012 0x2d9213dc06f04f6 0x7840f280050106 0x23d40028b6483cb) (w 0x29642e2475783c6 0x1da64d785448ecf 0x1dc65038abb086d 0x1b0608086c10f11)) (q (w 0x1660f1805914ed 0x9ea3d3c25b051d 0x39413d47a981b2 0x1f2e2d885c484f7) (w 0x29fa3ecc9af0a85 0x29a448347eb8b62 0x1aac1d9480f896a 0x4400a80168d57)))) (q (q (q (w 0x16602c81e0802f 0x5120f0c32b0f51 0x102c23e47a980da 0x20ae49385ec9043) (w 0x24da43ec0e5117d 0x15a43fe488d81f2 0x233c1d048ad93ea 0xe6407448b98aba)) (q (w 0x124c27648c18a86 0x240e35c844e91eb 0x17624a4c6710be5 0x183c0a2494b8b92) (w 0x243a4acc07b1176 0x5643a545a78b4e 0x5041d6844e92e7 0x4044ae43ad8902))) (q (q (w 0x25f6353873892ef 0x5124d3c3ed0b31 0x283439c49b18dc2 0x27be16b82be93a3) (w 0x73c16a822f1625 0xb4c16a87b893e7 0x282637d873893eb 0x252e2a685f51295)) (q (w 0x1ce2506c471117d 0x40449b4a0f8dce 0x24943388a0a9437 0x1e4c2388a1a9417) (w 0x1b842fc814f02aa 0x3ec49b4a1d8fc2 0x2c3442a4a2981ba 0x213c0dc89911382))))) (q (q (q (q (w 0xa3c127896b1026 0x5c411189af1292 0xa4c14a8a290d7e 0x15d440987b7109e) (w 0x1ec41b8077031e 0x5543b9814f0f26 0x2cf439a89a09453 0x28ac63284ec945b)) (q (w 0x1b54516885b0956 0x314336866f1216 0x28a42f8828d01f2 0x5543c9877308e2) (w 0x1dc50e884b029e 0x213c01d85f90dc2 0x1f840c788130f6e 0x213422487e0943b))) (q (q (w 0x3f42f24449943a 0x204c3db85bf028a 0x5542fc8a0c943b 0x28362248159109a) (w 0x19840d3834d0065 0x197c30f83df012a 0x2ffc2fc8229041a 0x197c3078a1d0c2e)) (q (w 0x384238818f041a 0x8a422485bf01ae 0x2fac3f08a0d0ea2 0x1d4411485bf08e2) (w 0x214c22487e1141a 0x1dc0628bd88067 0x99204ac34708ba 0xf7c27641a7817a)))) (q (q (q (w 0x8a437085be869b 0x1492224c7e10ea2 0x22fc49b8487012a 0x124c3c9884d0bf2) (w 0x2a64527814f02b2 0x11c4224829f0536 0x204c3db884f0ee6 0xcc25487e110a2)) (q (w 0xcc150803b05b2 0x11260fc8afa812b 0x11c222ec9490511 0x8a4146875102aa) (w 0x1f842f9896b0ce2 0x216c2fa80330522 0x1172254c9a5012a 0xcc14882bb049e))) (q (q (w 0xec04a885b0bea 0xbcc25481b9134a 0x16c409140338066 0x11c204ac4f90bda) (w 0x2754605445d829a 0xd3458085888953 0x8e43a885bf87be 0x73c3678b3d043e)) (q (w 0x2134254885b1382 0x11743c9847102ae 0xec144828d049e 0x183439d860b0066) (w 0x117645d86d50e72 0x2c8c11a85b30f71 0x2e7c2ba82d9167a 0x26b44fd46178522)))))))) (q (q (q (q (q (q (q (w 0x2fbc17c821f0472 0xa4442a861710b6 0x25744a1828e8c2f 0x24bc0ab877308e2) (w 0x187e01d8203054a 0x124c2ce8aeb1461 0x109c2a689f90bb2 0x2574147884b01f2)) (q (w 0x1dcc238879312ee 0xbe40ab81530586 0xa4430b884d0c3e 0x1bec307872d08ba) (w 0x22ec2eb860b0c1a 0xec019873b0e72 0x19c426442790aa 0x117601d80330bf2))) (q (q (w 0x2e1a213c859084e 0x76416c8617935e 0x185a30fc81513e6 0x109c0ec881513e6) (w 0x185e01d85750066 0x4cc4d788170a91 0xaec57d8617138e 0x109c0ec861f0d86)) (q (w 0x109e01d80330aea 0x11744ee84e3106d 0x1d4407c804f11ee 0x24bc11c86c30fd2) (w 0xa940ec88d5042e 0x61c01d80330406 0x11742714617884e 0x1fc4ee8751106e)))) (q (q (q (w 0xcc15c80b911ee 0x13c21381870076 0xfbc17c407f81f2 0xaec0e782110c3f) (w 0xec019885100fe 0x8745928a7c80ff 0x124c24d8a4f1096 0x1d44037834d106e)) (q (w 0x2134254885b02aa 0x5140a6879302ae 0x24dc368860f08e2 0x1fc22e85d71176) (w 0x61c01d80330aea 0x1fe07c8617084e 0x2c8c13b8ba71491 0x13f442942bb839e))) (q (q (w 0xaec42d854d0a76 0x216422e87390df6 0x1fc15e82bf0372 0xec019857510a2) (w 0x282203fc61710aa 0x1fc16c885b0bea 0x277c29d42bb8076 0x216c2a682170372)) (q (w 0x61c30b885505b2 0x1fc49782bb084e 0xec15280330406 0x1fe0bf84ca8067) (w 0xaee16e8a370bd5 0xb7601982ed10ad 0xe8e2cb8bdb0745 0x2dac1f789f505f1))))) (q (q (q (q (w 0x8ec42881d9039e 0x152404d8bb4884f 0x8645b58bcb0b36 0x8ec2138195095a) (w 0xb7401988570076 0x3e44d842dd935e 0x117657d803a884f 0x121c1768be510b5)) (q (w 0xcc42b83f9109a 0x1cfc24743f98786 0x1e4c16b8117057a 0x124c24c84ab1096) (w 0xf0c42684c9090e 0x12a6213848c891f 0xd8418586bd08c1 0x13d420e84a91096))) (q (q (w 0x216c24784e507e6 0x21444098815109e 0xd7c2f9863d10ae 0x1c41da83430766) (w 0xf0c45d86a90ea2 0xc2e42b82ed106e 0x15240dc83eb10a5 0x12a4425836510aa)) (q (w 0x20dc3a8807109ea 0xc2c461436186be 0x1c41d98361109a 0x18f435483f90ea2) (w 0xec41b85f31176 0x26bc16e87e10066 0x109c495430b8786 0xbb442d436190a2)))) (q (q (q (w 0xfa4426849907e7 0xec16c84b887f3 0x5fc0fb845c88c3 0x1e4c16b813b009a) (w 0x122c42d84330956 0x212c1b0842708c2 0x121c31e849307f2 0xb743f0803b0be6)) (q (w 0x205442889a90786 0xfa442683ed07ce 0x13601988570616 0x27d4185c29b05f1) (w 0xd862c7852d0f72 0x1d44038892310a5 0xcc42b821f0496 0x11221f3c2dd0fc2))) (q (q (w 0x16641b0817f03fe 0xcc42b83e70b36 0xf9e01d8837009a 0xd9c42986e11245) (w 0x166c10f83e70fc2 0xb74026803310ae 0x21545078c2687cf 0x15841b043f990b2)) (q (w 0x166439a854486c3 0xfe42f9892506c2 0xf9c2918853031e 0xcc42b803b009a) (w 0x1364d782dd0fc2 0xfcc2fb80311099 0xce0198857009a 0x312026c36513a1)))))) (q (q (q (q (q (w 0xb760a2814701c2 0x821b0c1f51569 0x19941d143e78476 0x114c22b86948747) (w 0xfe64be872687e7 0xbe41618a250289 0x17dc2558486884f 0x11260dc89708867)) (q (w 0xd7627a835d120d 0xcac1e4c3c91175 0xe661cc88bc88bb 0x2242230c55d1275) (w 0x2d04245448f89fa 0x30dc17c44a98912 0xbc0c880248973 0xbe504853e804b))) (q (q (w 0x132643381111011 0x1f940e189cd0725 0x21c427e819504b6 0x7ec0fa82d50ffe) (w 0xd7c43981790586 0x165c3a644cb90ee 0x1f94613802f0a46 0x13f429f86f90dca)) (q (w 0xab42e685a48ac3 0x30c3ff825b005e 0x1bfc30888790ac2 0x13f429f86f912f2) (w 0xe144ba85a48187 0x30c47485ef0b56 0x7dc29f86f912f2 0x132c1af81b903f2)))) (q (q (q (w 0x21cc43b887109fa 0x19c41488a208187 0x63c29f86ff05f2 0x2bec3f287ff0386) (w 0x13f40bc817f032a 0x21dc1af80c310e2 0x8bc061c4cb10e6 0x14fc37b88d683ef)) (q (w 0x13f40fb87e50386 0x7cc57d88710ffe 0x21dc26580c3043e 0x30e439817f06be) (w 0x1c520fbc17f15f5 0x196c4c9860b0dca 0x96c46b818f0cb2 0x1ffc0e18871109a))) (q (q (w 0x7ec10f887303ee 0x21c21c2c87703e6 0x1f941c2887709fa 0xd621c2c22f10e6) (w 0x21b440d896314c6 0xbe2265c1c309fa 0xdfc43a45618b7a 0x840ca81b912c6)) (q (w 0x13f42f588790996 0x298c178437f90e2 0x152c0fc81950fca 0x5e4438856106fe) (w 0x309a178c873070a 0xba4373874d150e 0x1f942fe83930cfe 0x7d40ca887104b6))))) (q (q (q (q (w 0x5e417882c303fe 0x1d32178c38510e6 0x15c2de81f90bd6 0x5fc16a8b0b15f6) (w 0x236c41d405782f2 0x63c26f83eb1192 0x190c0dc81cf0fca 0x5fc438884d00ae)) (q (w 0x30c43982f10ffe 0x245a02bc877070a 0x2e4c4bb40c384b6 0x257c4808c8485e3) (w 0x17d445d437f84b6 0x113c20f8414870b 0x55c43b4393889a 0x237a26fc7830997))) (q (q (w 0x444e45618982 0x1e8a308c5f50bfb 0x53c3d14617829a 0x3561bc80d48c87) (w 0x3408c87410705 0x90412387dc8cc3 0x1af606b8a4c8ccb 0x1b0e32281b511d5)) (q (w 0x106c05b80b301ed 0xc4c01a8ad50546 0x1b44724035862a 0x8640d488d48167) (w 0x14c35040b783b2 0xa8e03688f08353 0x21c2350c3cf0e19 0x1dbc41d46e192ca)))) (q (q (q (w 0x1be622c87428def 0x1ad42928b6d0895 0xe7c03146ff8e76 0xe7e638887480c7) (w 0x21d238ac3191559 0x27e239aca13170a 0xf543ac45c98b92 0x1d4611d8b7c8e7f)) (q (w 0xe523b9c0d9028d 0xa8a3dbc0650982 0x23c23f0c7551146 0xbb438c47e59522) (w 0x116406d844c9027 0x2e440e7861e906f 0xc84222484b8432 0xdd64d78374888b))) (q (q (w 0x205a015c02b0de9 0x27044d089c70266 0xc141e0481785b2 0x228c478484d8606) (w 0x25b44fc485190ea 0x1e4c036877290b7 0x1f923b9c7450ec6 0xb1434247939876)) (q (w 0x1a164c988ff0b5e 0x1dca3f2c5b31861 0x83432f860f072a 0x184630888a09147) (w 0x2262059c0ff0165 0xfa465948d58f86 0x12ee25d8b2491b7 0xb7a15bc2b71771))))))) (q (q (q (q (q (q (w 0x1c7c59342df82fe 0x29f416f856e8e3f 0xc542d8882a91d3 0x24be296859a9057) (w 0x18ea49dc5131531 0x442e5463b862e 0xd362fc834c8b97 0x32c2415c31d1055)) (q (w 0xa945d143a5874a 0x7c62fc81f09293 0xcf22b8ccb30ae1 0x24d41d0433d995e) (w 0xdde52083768743 0x193a004c1850011 0x5f401a418582c2 0x15b6474856c806b))) (q (q (w 0xf72327c5f71489 0xbfc61243dd85fe 0xc46188882a91d3 0xd206ac01101a9) (w 0x17e45284035861a 0x25960428bd09057 0x28924bac6a50559 0x1a224d2c39501fe)) (q (w 0x2af224ec49f093a 0x31aa4d6c2d9126a 0x6e453849b18e92 0x1e942fa87a0939b) (w 0x1ec07f88ee93a3 0x27ac09a891291df 0x12643ba41358d3e 0x13bc2768459189e)))) (q (q (q (w 0x27764e380ea93ab 0x1dd24efcbb10431 0x55401b49f581ae 0x4443fc403781ee) (w 0x74c0ca4a099072 0x1ec06b8628941b 0x1a343da8711031e 0x1ed606b85f08e23)) (q (w 0x226003800d0111 0x24da507cb5510d5 0xf442434a1d81ae 0x28ae06b88be9453) (w 0xa3c146826904bd 0x290606b8146945b 0x27de2f789f705f1 0x29161d98a431709))) (q (q (w 0x1d52526c07b1089 0x2a0c2484a518856 0x9b45cb4a59891a 0x150c49d854894c3) (w 0x147e190851e94c7 0x52a028c3e900a1 0x251c35a84810e4a 0x1c9620586350c6e)) (q (w 0xffe46689ff07fd 0x2dd2534cc451089 0x23e2538c2390536 0xf3c40443d387a6) (w 0x29ee11b892e94eb 0xbf61c582fd12a9 0x2f721c5c0e51209 0x255627584ef0796))))) (q (q (q (q (w 0x113a01cc4b30071 0x3c6205814b01e2 0x52e1ab85930a65 0xc3618682ed0a65) (w 0x4440e1825b12f5 0x8bc01082df1162 0x7cc10f815702b2 0x1f1c42045938816)) (q (w 0x12d4261859309fa 0x1fec01045938fc6 0x11ec364863d045e 0x131c2c983651512) (w 0x241c1a9814b0a46 0x1f8c0bc8493061a 0x201a2c9c40b0302 0x1fee07c8107057e))) (q (q (w 0x8431e82df1395 0x11f43648159045e 0x102c2c9879f0ff6 0x12d40fd84c703e6) (w 0x8223ec7e30926 0x8bc6038753151a 0x164e431821f047e 0x11f63f184b508fa)) (q (w 0x11fc08382df1015 0x8c438d46c58d8a 0x1b1435387271742 0x124c0f983a706ca) (w 0x1e8c25a8869113a 0x211a118c7e3098e 0x12d426182310f8e 0x11f444988990fc6)))) (q (q (q (w 0x241c1a9852b0296 0x6043f18179061a 0x102c3b8414b8066 0x20e43fc87910463) (w 0x7cc3b4814a861b 0x18f45d4414b83fa 0x41c23f86c9047e 0x235223ec8690f46)) (q (w 0x11f43af835f0a8e 0x87c11787f1047e 0x12d4434849303e6 0x11f60fe87e3098e) (w 0x7cc23e81f71015 0xf4c3a941f783f6 0x8c4433886318ae 0x1acc22741fb874e))) (q (q (w 0xc842c9840b086e 0x87c0fd830d0f8e 0x1f0c3cf41fb854a 0x11c40fd87450f2a) (w 0x16ac3b4815709ea 0x8bc01082f70b8a 0x7cc10f82ed047e 0x52c26184c70926)) (q (w 0x1f8c25a81fd03ee 0x7de0f982de8297 0x8bc0ab88b10041 0x52c10f81f7047e) (w 0xd941d9414b8066 0x14e029874e83ef 0x7ee08081110f19 0x50a0fec7490ffa)))))) (q (q (q (q (q (w 0x295c4ec42318962 0x182c31a88ff177e 0x270c503423f8c6e 0xc364c988ff13b2) (w 0x169a1e9c9211209 0x106620584191286 0x146a21bc03113a1 0x9f413c40238046)) (q (w 0xcc40c8852084f3 0xc24182854884fb 0xd0c34a447d83b2 0x28cc08887248963) (w 0x250c48640d981b2 0x11a4539451b926e 0xe4429c446388c6 0x67428e43898712))) (q (q (w 0x13f44024593834a 0x257c3d146b3900e 0xcec351831e8d8b 0x1a8e35483b68677) (w 0x1a2a0e6c6510399 0x101c5c68045065e 0xedc1c483410822 0x7dc39584fd09b6)) (q (w 0x1ce437d86a706ca 0xd6a1c4c8bb0d8e 0xf4446141b7836e 0x21cc370891a86b7) (w 0x2e5442743d190ea 0x1434283885f110e 0x1046036875c880f 0x136e45d88c3179d)))) (q (q (q (w 0xa12345c5f7185d 0x7b2041c0050106 0x7b62ec858904da 0x28ca142cc7b0a89) (w 0x315443846c981ae 0x1c9617a8b908e37 0x277a0dbc1b70b89 0x7644df823b135e)) (q (w 0x1d3e0fa84ac8e4f 0x5840b28b8d0f91 0x5e40e781948ee3 0xa145d88ae48fc7) (w 0x213e4d787fb83b2 0x149446acb5b10b1 0x224a48dc8770dd6 0x248c4494921831e))) (q (q (w 0x6e406b83d49287 0x22840ab89a10f06 0x250c2fc85f510ee 0x2e43f8822900da) (w 0x1dbc423497b8ebe 0x39442c49bf8dd6 0x21da4dfc9bf1387 0x26fe4df89cb8002)) (q (w 0xa4451d852d0fb9 0x55c45287831356 0x21f442c46658cca 0x277e37588be90fb) (w 0x199443b86eb10f9 0x93c4bd889d137e 0x1fc43af806d04c2 0x122c249891a8ccb))))) (q (q (q (q (w 0x13043c1897710d2 0x53c3d188770dd6 0x2f4332815502b2 0x248414746658172) (w 0x1fc443ec6370c16 0x17cc4908a0a9237 0x1fc417c821f01ae 0x1994132827115ae)) (q (w 0x1b40eb88769243 0x246c49081470dd6 0x75e12787f101ae 0x82c0c482210c05) (w 0x2b642f281b9041e 0x249431e814501fa 0x20bc3e889df0be6 0x1b43d186eb110e))) (q (q (w 0x21dc0aa814d0ebe 0x1fc40eb878302ae 0x75e332826504ce 0x35c332c1550f05) (w 0x1ea2490c0f9126e 0x1bac490875f0982 0x24860eb80f90fe2 0x1e0c06b891b0285)) (q (w 0x93c490887702ae 0x25720ebc1d701f2 0xd3243ec0d710fa 0x46a48dc2291272) (w 0x21642cd8a5b0786 0x63c48d889d0a5a 0xbd445084ab1126 0x1bac03682d91822)))) (q (q (q (w 0x1bac03689428237 0x21dc08d82f9043e 0x1e8c0aa875f02ae 0x46e15087f1029a) (w 0x246e08d8a2b0f05 0x35c490c22907a9 0x6e40ac875f1273 0x17d443b88a11382)) (q (w 0x1e0c0eb891b0dd6 0x246e3f8889d0236 0x2dc416185c91131 0x228444684ab057a) (w 0x1bac44e88311112 0x172444689328b93 0x286c43445c98dd6 0x21dc3d186eb0b92))) (q (q (w 0x1d7c4238159029e 0x19403680d700f6 0x1e0c0eb87f11236 0x25dc32145c98236) (w 0x22362f9863d10d2 0x1e0a48dc15910ed 0x1b4515488d911a 0x46c446875f0f06)) (q (w 0xf0c497488d8fe2 0x1dba497c877090e 0x91c38f494381ae 0x46c4a187828e3f) (w 0x2a124a1c7f1108e 0x12ac497497b822e 0x22844bd87a310ee 0xaf460882471266))))))))) (q (q (q (q (q (q (q (q (w 0x24be2e4888d03ae 0xfa44c5852f1775 0x24bc4a18051114a 0xb0415e8c11048e) (w 0x14644685c903ae 0x46c0ebca1d0f05 0x1842028c05101f2 0x46e375887705da)) (q (w 0x1ed2028c5c900a2 0x1e0c0a582f90522 0x1e8c08381df02ae 0x17bc26184c7140a) (w 0x26bc40588311112 0x1fc40288893031e 0x172606b82a28a5f 0xbe40ac821f0ebe))) (q (q (w 0xa7c14d87dc8f6b 0x1e0c29785650f6a 0x1fc4449818f02ae 0x8a403688a28a5f) (w 0x224c0c781590ebe 0x35c47747b585d6 0x22360ac875f0452 0x14440580ef0f69)) (q (w 0x14be29787ef0fe2 0x5643af82290f85 0x46c44e852f1132 0x1fc437588770c22) (w 0x46e43480511016 0x202c08d86bd0cc9 0x1582297c86900a2 0x1fc4297875f00da)))) (q (q (q (w 0x46c43480511016 0x1ec3758a2a8237 0x183c1ca86168a5f 0x1ec29787831176) (w 0x1fc4028880b0dd6 0x1ba40e0887c8a5f 0x1d7c443882f111a 0xe5431c890b01fe)) (q (w 0x56423381530f46 0x168c0594467874e 0x2ce1ca86391216 0x55c3c184670bf9) (w 0x202c3f8852f10ee 0x22c44e446780a2 0x1bac374821f10ee 0x22642f981c311c2))) (q (q (w 0x26ea045c06d1112 0x22c4d780d581aa 0x51c31c863d1216 0x1fc444480d700da) (w 0x119c42380511016 0x1bac48d408b8236 0x22fc37d893e8a5f 0x257c32145a38e72)) (q (w 0x22c3af852f0982 0x1994045c0511016 0x70c03683ea8bfb 0x224c4d780d51132) (w 0x14440587f11112 0x1d7c08d8467108e 0x1bac26540518bfa 0x146045878300a2))))) (q (q (q (q (w 0x42c49b80a70901 0xeca045c8bb0d8e 0x122c1af8493080a 0x23d424440a78922) (w 0x1aac319835f0da2 0x29e05380f9028a 0x76459c881715f5 0xffc05d811c8237)) (q (w 0x56a05dc34f1156 0x109c3478299160a 0x2ec03280850422 0x76c0dc88311112) (w 0x202c3d180ff00a2 0xbe44de81aa8177 0x2c6405d82390fbe 0x1444d785490236))) (q (q (w 0x222411c861e8177 0xcac42c41ab80a2 0x6ac3af8ba1129a 0x1e8c05d80ff108e) (w 0x26bc58c8893113a 0x1bac43b40bb80a2 0x35c07c893702a6 0x53425e8783091a)) (q (w 0x1d9c1b740bb8176 0x1f740ac85b30536 0x21645d38a0501ca 0x20c444486eb10ee) (w 0x270c49b41ab80a2 0x2ec43481110356 0x1442a185631632 0x117c1b740bb935e)))) (q (q (q (w 0x2ec53880e515e6 0x2e9c58c87dd10b2 0x6ae4d780510586 0x35c49b82a70515) (w 0x1e0c0edc5f30ce2 0x1f745ae82910542 0x1441618ba700fe 0x1e0a0d5c5750356)) (q (w 0x184443b429992ee 0x24041ca42a78dd6 0x112410c43ff990a 0x1e8c07f82cd00a2) (w 0x101640588a1054e 0x3044af84ab09bd 0x18f458182f705ea 0x14444485f3121e))) (q (q (w 0xa9c450840501fe 0xa9c3db880b0f46 0x10ca060c80b0f46 0x2d740604405879e) (w 0x14444487dd0e4a 0x174c427442785e6 0x302224c05103b2 0x54c060445f85ca)) (q (w 0x3040a681d688cf 0x75e2e382a7054a 0x297a240c6131171 0x6bc1f844cb83ae) (w 0x16cc45043f182f2 0x8d411787dd03ae 0x8bc3ee8c3100a2 0x75c4508051046a)))))) (q (q (q (q (q (w 0x87c2e744df8996 0x132c44e83df0dd6 0x1f744e7854b15ee 0x22840288235045e) (w 0x1bac24345cf83ae 0x21dc2e7849307be 0x14457b84cb113a 0x21a424986da8b9f)) (q (w 0x2ec50c85ed06be 0xb9442c85b301b6 0x137c2e781570f06 0x14411782350fba) (w 0x2ee26581d71142 0x25c416182a105f1 0xa440ed44df8176 0x1e0c4b882c305f2))) (q (q (w 0x21a20edc0bb09be 0x12c1af836b160a 0x134c02d80650d1e 0x62c44c821b11b2) (w 0x74c0e881870322 0xa441f78195051a 0xb1412c82f9174e 0xac415982c30592)) (q (w 0x18dc31c88ff0c16 0x1e0c06b895f0c6a 0x54c0ab875f0f46 0x76c375852f10ee) (w 0x2224443882f0fa2 0x2ec0eb88a100a2 0x62c269404b9126 0x1ec4146889906d2)))) (q (q (q (w 0xb2406b8b1900d6 0x1e0c3ee875f1742 0xa4414d81590f46 0xbe45d3815302ae) (w 0xac437582c310ee 0x23fc30586a71176 0x18d431b86390c1e 0x22740288887105e)) (q (w 0x1b143c1405b908e 0x21dc150815300d7 0xb0c0d586eb05f2 0x227405d81d71142) (w 0x26bc025805b0996 0x228426580bb1126 0x55c03541ab83ae 0x1bac035c87702a6))) (q (q (w 0x2ec02d81ab12e2 0x12c2658893135e 0x1aa02dc1d71142 0x245c34086eb0c1e) (w 0xeb202dc05b0566 0x28b2035c40d01be 0xfc034821b030e 0x14441788bf00ca)) (q (w 0x29b205dc73b0c16 0x37e0288af70476 0x1d403c808b0c0d 0x1ce4353836503ee) (w 0x1ce43538b2d0962 0x121c24d86428357 0xb845d541d78dd6 0x864032856083b7))))) (q (q (q (q (w 0x235212cc6eb00a2 0x12c42342b189ca 0x6e42b0811100de 0x20c40ed880b04b2) (w 0x1e8c24c88a100a2 0x76e37584870936 0x96408881b90095 0x12c135880a8097)) (q (w 0x20bc3e881ab108e 0x230c2128051110e 0x121c24c88a1092e 0x1d7c0ed88990dd6) (w 0x5e40ca404b83ae 0x8620d5c56f14fa 0x122a0ebc05113ce 0x7943ee82b7006a))) (q (q (w 0x6ac2f781d703ea 0x2c943e98aad0b66 0x20c4444885916b6 0x22ec30784e500a2) (w 0x1bac24384931186 0xd602588690aea 0xd7c56f83150e29 0xd442c8847114e)) (q (w 0x1a9c41888891126 0x1bac24384930e72 0xd602588690aea 0xa341488b2903d9) (w 0x216452d80e5040a 0x1cec30588870fa2 0x183c2eb872d0e12 0x1bac46184511176)))) (q (q (q (w 0xd2c5ee85230a9a 0x68c41784871186 0x175c38489fb0e7a 0x1bac44c80351142) (w 0x149c4494035910e 0x202c57f82510c12 0x16242ea8557109e 0x14410188870fa2)) (q (w 0x243c47f85d70e12 0x12e45085350aea 0x202c0a6838b0f45 0xd415888590892) (w 0x230c45d860f0aea 0x16e44e240358dd6 0x26cc42341d79656 0x67c03283210656))) (q (q (w 0x1bc4280889314b6 0x12645ea88690dba 0x20bc22b81d71142 0x183c39d86e5110e) (w 0x121c24988c31176 0x14d401a889d0dd6 0xbb444e41d790b2 0x14a412f41db806a)) (q (w 0x299c147801904d2 0xfc10d81870332 0x296c07286d700ca 0x1f4442c84571262) (w 0x2dac0288887105e 0x230c21284a703ae 0x1cec30588bb0c1e 0x76c4508035113a))))))) (q (q (q (q (q (q (w 0x226201ac6eb090e 0x191c450804b13f6 0x152c4988695139e 0x162c2c481f10696) (w 0x8bc11a889d0fba 0x144443882f0476 0x109424985d70e12 0x87c37588c3090e)) (q (w 0x2e0c3af4035806a 0x1441e783df108e 0x1c94060404b8786 0x7e41f7893d029e) (w 0x166c53d8599095a 0x2820ccc0511112 0x5e40d6814f00c6 0x2041de821b0692))) (q (q (w 0xf3c025884700c7 0x1443af8199113a 0x171c01a80df0786 0x1c9417180c08103) (w 0x7e449d83ef127a 0x166c53d8599095a 0x171c04083df113a 0x37c1e180511112)) (q (w 0x18c3af4081806a 0xf3c1ef804b108e 0x20445082ed113a 0xd406f83c300a2) (w 0x86c5b983be806b 0x18e24086448097 0x21da040c04b0b35 0x109a050c03508ce)))) (q (q (q (w 0xbe4392815308be 0xd443b80511112 0x21dc03380508183 0xb941d040df806a) (w 0x22743ee870d1142 0x1a6c11d8235045e 0x22640288831043e 0x3fc05d41998786)) (q (w 0x9ac02841ad926e 0x12342e5811c83af 0xecc434835f0e0a 0x1a9c028806f13c6) (w 0x1e8c40589050c72 0xf840d587ea83b7 0x76c423812307d2 0x35c0d6861103ae))) (q (q (w 0x13d43d187830ebe 0x22240a9815702b2 0xd443b80511062 0x6660cc83c31132) (w 0xa620ebc0351395 0x21a41c2860f02ae 0x241c4ff87a31142 0x20c444484f9098a)) (q (w 0x22740cc803510ee 0x13cc43b41db83ae 0xef20f6c1db006a 0x404032886906e6) (w 0x260449b88bf108e 0xd443b8889054e 0x2be440542058332 0x8d411780ff0fba))))) (q (q (q (q (w 0x6b602881ad126e 0x251c1948331038d 0x18d448e805b06be 0x21a445689b1067a) (w 0xdbc1c384bb1016 0x6b4502885901be 0x1d7c3d180d7040a 0x55c0ac81530f06)) (q (w 0x20c444488870fa2 0x11440eb88991126 0x21dc0cc81ed03b6 0x8ec31d40df806a) (w 0x211c56285a28333 0x260401f80fb00d2 0x35c4ae82cf117e 0x1d7c3d182a513f2))) (q (q (w 0x5640a984670926 0x1cb4101882f09f2 0x15342f9863d0bae 0x22640288199113a) (w 0x37c0ab87831142 0xc4c502803510ee 0x20c401a887701be 0x1bc54941999112)) (q (w 0xfd4423875f10b2 0x21dc0cc83c307ca 0x1aa406f8893006a 0x25dc43441999176) (w 0x71e26384b50f46 0x11c43af81ad0f45 0x55c0cc815902a6 0x1e0c0e3803510ee)))) (q (q (q (w 0x17cc31e819902ae 0x100a0ccc03510ee 0xc840328859004a 0xdac1b183bb1156) (w 0x28d423f884706be 0x18d431b8231128e 0x1d7c06b89770202 0x21dc44387d102b2)) (q (w 0x9619f8893006a 0xd4442c87c7148d 0x18dc27c86b508a2 0x11cc01289770926) (w 0x35c0a987a31132 0x21dc18981570f06 0x11a427c4025806a 0x18440128869096a))) (q (q (w 0x2162012c03510ee 0x211c1e1889303c2 0x1e0c1fa875f07ca 0x37c01281ad82ae) (w 0x9601a88770332 0x37e01a81ad10ed 0x21dc02887fb08cd 0x46a0ccc9af006a)) (q (w 0x26bc028811b85b2 0x21a20d6c0250332 0x124c25a854917be 0x281402d84f90372) (w 0x257c07f8635128e 0x55c0a987830f46 0x22240cc81ad1016 0x26bc01a88771062)))))) (q (q (q (q (q (w 0x6b606f8313004a 0xd4c5a283bf101d 0x26dc4758add0422 0x6520e3c3150c8a) (w 0xc54189823b0e3e 0x6b40e380a103b2 0xd443b88311112 0x37c0288025135e)) (q (w 0x35c05d895c81bf 0x2843c1875f054a 0xd443b815702b2 0x17cc31e80510476) (w 0x202c63e87a28143 0x1e0c028826b02a6 0x2ee01a887702ae 0x6b611a89d70fb9))) (q (q (w 0x2c6448388590176 0x26bc02888311112 0xfba05dc03510ee 0x2224060819503a6) (w 0x2840cc40c180a2 0x942f9863d0176 0xb0c51340a181be 0x202c3d18ba70372)) (q (w 0x9ac0a980c1042e 0x55c3c1885900a2 0x61c0d6803510ee 0x18dc06d860b051a) (w 0x21640ab80bb0f06 0x2843088b19120e 0x26bc02888311112 0xd443b80df004a)))) (q (q (q (w 0x14cc1dc8b628177 0x16c427c85c507fa 0x2a3c2a4831f140a 0x3fc3d140c1920e) (w 0x16c01a887702a6 0x3040dc81d91016 0x1844000829102b2 0x9406f80a10176)) (q (w 0x21dc02888311112 0x12b2012c9af006a 0x10242d440358b1e 0x1c0c2fd864d04ae) (w 0x15ec2ad83f70e02 0x10c00f81ef0346 0x2dbc107896b068a 0x1ce437385f3124a))) (q (q (w 0xbc1c6890f1326 0x25f4596405189fa 0x286080877480b7 0x2ee24a84971261) (w 0x1e02060c1c3058d 0x17dc3c285f905da 0x1c2436885be81bf 0x2c8c4d7811a8333)) (q (w 0x26b42d9823b05b2 0xb7a08dc26b046a 0x1f8208dc11b039e 0x6b601085f9133a) (w 0x6b420887371311 0x37c3bb41ad8042 0x7cc59982f881bf 0x1d4a0e3c2d905be))))) (q (q (q (q (w 0x10620ebc8671242 0x24cc0eb824f035a 0xb640ad8133097a 0x76e0108493004a) (w 0x12d41ae844503ad 0x150c467835f03b6 0x124c01282ed0066 0x46c0108471135e)) (q (w 0x6cc0da85e10b56 0x26b45a182450372 0xb6449a8afb038e 0x3413241b38b66) (w 0x2bec0d9873103c6 0x71c08d82d90b66 0x6b439a84da8367 0x114427987db162a))) (q (q (w 0x5412285c5010e 0x6e42a081dd000e 0x9945a181b1036a 0x46c49a89ad15f6) (w 0x6cc59189e508e2 0x93c17682d9038e 0xce40168710835b 0xae452c83bd0c32)) (q (w 0x2340dc854103ba 0xb440b8548805b 0x27c04c809d032e 0x2cf46348159029e) (w 0x6b40bd827104c2 0x279408d8021135e 0xb640e381b31646 0x2bc068402d85da)))) (q (q (q (w 0xa6c1414099887a 0x1714279815a813b 0x2d0c0d881b5048a 0x4cc04c809d135a) (w 0xb640d9802d057a 0x17e442e402d838e 0xf543aa409990ce 0x1d0c371875c813f)) (q (w 0x2392057c1d707aa 0x16ec00a80951522 0x2bc04f8153023e 0x3e449a81b913c2) (w 0xb6457c8afb00aa 0x11c456f82ed0042 0xcc15e87310a82 0x27842d88a4f0236))) (q (q (w 0x91410f82d915f6 0xb457c89ad1686 0x2a44335409f838e 0x281460284710e7e) (w 0x18409d815b0042 0x3405881e30ac6 0x93c3f982b9002a 0x6e410f8245013e)) (q (w 0x16c44d68afb1686 0xb44f08a4f15f2 0x71c08d82d9126a 0x6e43058c22805b) (w 0x63c0a386290c6e 0x27e06d878080c3 0x2e2a057c4930461 0x2392068c77701b6)))))))) (q (q (q (q (q (w 0x15044cb8a910372 0x2bec02a88b31596 0x30dc07c821f0042 0x47e2f085c480ab) (w 0x106c56a85410912 0x2bec18883a51596 0x9340da8c37126a 0x2cf408d82d902aa)) (q (w 0x303c0e3802d0d9e 0x15400280070016 0x1b3c0aa8b3d029a 0xb408d82d9038e) (w 0x2e43f9405585da 0xe6c30c831e8267 0x1cc42a188cf090a 0x293c2f5843b0266))) (q (q (w 0x55c0a6893500aa 0xb408d82d9038e 0x1b44284055935e 0x4ce4ce875501ca) (w 0x17e437486570331 0x3943898a028277 0x26840dc80210276 0x16d209dc933049e)) (q (w 0x8409d841101ca 0xf5209dc9a10372 0x8409d875501ca 0x4ee4d081b9043e) (w 0x18640768435006d 0x2b2c02c8005099a 0x9d44f28b470ace 0x33c4ee827704c2)))) (q (q (q (w 0x2684499813b048e 0x2cf40ab815500aa 0x71c016814d0d9e 0xcc16c89350236) (w 0x22fc07f8090805b 0xde45f89e9126e 0xbb461a85f912dd 0x5643ad40558042)) (q (w 0x18bc012405980da 0x50431a8993031e 0x6243018529040e 0x7040c681610376) (w 0x840e1882710fe 0x30d42d280008123 0x17dc2fa85cd10e6 0x23fc4c982af0122))) (q (q (w 0x14a427f81410c6a 0x58430486030dbe 0x6340c482070376 0x209c43f81c1031e) (w 0x601082a50386 0x21ca048c5f90d15 0x33e44b80910062 0x23c44d582930001)) (q (w 0x252402c80d70166 0x5643bf879f0eb6 0x21fc101815702a6 0x226c0168807104e) (w 0x21cc06785750bea 0x17dc63140018122 0x70c10180550ffe 0x17d43ae40558002))))) (q (q (q (q (w 0x94c4c840598ec2 0xa2c0c4818d04ba 0x17dc3eb40cf851a 0xb43a640ed89ae) (w 0x20d42fa882c8237 0x2bec14d84b88277 0x222a0c6c1b90406 0x29920cbc8830bea)) (q (w 0x1b444f88950452 0x6b627e80248333 0xa4c30486f3025a 0x1e0439b8891051a) (w 0x6f40b081990bea 0x1b94305819b032e 0x16403681470c6e 0xb4c16a813f08e2))) (q (q (w 0x40ab8159031a 0x22c20c6c11b005a 0x55c0ac81b193fa 0x40e1818d00aa) (w 0x6340188054831b 0x6ce27e812c80ab 0x70643885f71129 0xc441985f71035)) (q (w 0x1ad44a741c785da 0x17dc43641db8c6e 0x267414641e19116 0x1bbc134861483db) (w 0x164c096828f03df 0x9443886e1133a 0x40de816103da 0x784372860b0aea)))) (q (q (q (w 0x7b60c682ed0062 0xa3c0d281ef0259 0x22540c78c2709fa 0x6f40b08025019e) (w 0xc40f085750002 0x17dc000c18d05da 0x76c372860b03da 0x33e03681470c6e)) (q (w 0x92c0edc5f70ea9 0x71c16982f90002 0x6372860b031a 0x4076824716cd) (w 0x15406782ed1476 0x260c1454001831a 0x182c000829105e6 0xafa000c1b900aa))) (q (q (w 0x1d820f6c1b905e6 0xb4c07641db83b6 0x92c12482f903df 0x3e40f68a3b03b6) (w 0x18dc52981430e32 0x15406782ed0002 0x60c68031031a 0x402ac0e50065)) (q (w 0x33e16a81ee8003 0xca048c09110e5 0x13f42d48521088e 0xa3c37286591326) (w 0x63c46b865b0c16 0x93c0e08025031b 0x404882ed043e 0x3db))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,128651517878315),(1,14794586003383372562438),(4,8412526041763293757582),(7,1026919682631073931),(9,1026919682631073939),(11,107212048482320),(16,1425454),(17,59485062437019639940397353020015870024),(18,114),(20,114363102478471),(21,70730204160208885702017159),(22,2072763),(23,576519582752784426),(24,1974497),(25,86),(26,1085497817961980074),(27,6862891436135250518038),(28,596756016009292562215130955970),(29,1523798),(37,8597119600882410184846),(38,4722852930459380867114),(40,11693395901397533929811390012770551132068507861026),(41,995415378242396303),(42,23),(43,128657894252640),(44,1135039057157431312),(45,4722848418062922276934),(48,6936818001473112817678),(49,9335137998015148032176),(51,123707608916097),(53,856757880895007686586643202067),(63,1139542662825083061),(64,8892267506061763010702),(65,113812004266123),(68,113259563843727),(69,70374851690515),(70,1245335),(72,128657893892202),(73,157233317068817),(74,626466576952146196810383769788),(76,1080987070502019162),(78,1098981675319574676),(79,1080947480969535511),(80,981868283596857368),(82,9335151511563211866289),(83,66196436832925989313568782),(86,1288115262180515862),(87,995345550931083286),(89,2028404386283890336000933097512974),(91,1058448728514699406),(93,117269494288334069109948482),(96,2596457946619690480110059634679842),(97,576523978181787674),(98,15089733908563463725062),(103,9298167923382544564353),(104,103371422700264104410153047),(105,4422090234580950779851825938088083),(106,71032804635591001771557038),(108,515045622497044264321464885273),(111,123155503915032),(115,936862535436583047),(116,8707921672962785788108),(117,1026919683100868776),(118,9298167918433735606401),(120,103367400738063147178860569),(122,7600851288121295372422),(137,1825580289944514897476308764278790),(138,12618090910408166268950),(141,131956429250689),(143,9335119981966901575864),(144,119859250954395),(145,8412728724089973891266),(150,108816532138533191453835302),(152,626468692572326017162544390299),(153,72543814101928278804324399),(154,120409611018426),(157,138554572824705),(159,9298239976027773534337),(160,157231907782670),(161,19193348118),(162,19193348110),(163,19193315342),(164,2213875024314650247182),(165,1139534415279825069),(174,80273610948643),(179,873790146729820294),(180,873792345753075846),(181,873796743799586950),(182,124804368777350),(184,14905419600110310195234),(185,123314123386405014953541657),(186,76171182131329593450250374),(187,873797843311214726),(194,262473513392659557448776220682),(198,34760565381050615248314410),(201,10847144907794660253702),(202,96768768688296),(203,138554572284005),(204,9298239945233058152465),(207,891425031278863905493223014470),(211,14161445043),(212,119860794843279),(213,8855504637148823683247),(214,7181492323),(216,8855274908483823550511),(217,891425031389584906180752637990),(219,9002983986654507769990),(224,138553498542182),(227,16174293059),(228,10994520702001000833034),(229,10994736874783114616842),(230,14905446625006609326090),(234,1085496717980688557),(235,72543592605861715365937174),(237,1135030261064409104),(239,8707921672960638042284),(240,138553498542181),(241,1053937981860438154),(242,1053956124741828779),(246,72846414716912638547206191),(248,1855545175393804336),(251,12322906976431257542670),(253,102265051111451),(254,119859250954267),(280,414381199000289302),(287,10589223795069578067990),(292,132505044066449),(303,282270278373146871828672757766),(305,12483723443),(306,12081062034),(309,139100771713199),(316,139102986379445),(317,391857153348517905),(318,1612345298024849415),(319,56220806680834478296236074),(322,9298240006267967348906),(337,216198623187353617),(349,1139540460647653546),(355,2596457944502815885657300934148130),(357,8892357580805304238225),(360,940906974040123966614305194044),(365,72846414644858892733243558),(366,15090724718074006839310),(371,101166815223965),(374,2072817),(376,562999986703540249),(382,454634856505789181738788928763192979030086),(389,12617949360),(390,1032518465439183130984138104858),(391,120410483581133),(392,139102919499964),(401,16617114724944771795730637837180223498),(402,12617973809),(409,12027664488512367419398),(410,12027736552154121953286),(411,65894058065304362475282454),(413,71032804604064704868483266),(414,114363102478536),(422,1585329197751697425),(423,68916852324294334302339214),(428,2332754435331308178302276473389103),(429,576514084523597841),(432,1085496717980704941),(435,132506722099345),(438,1134986279256711183),(440,96768432914478),(442,132506923425997),(443,129207784661197),(446,4243161012903637884942),(447,563013179299569689),(448,981897982156300426),(449,8634062630277010899082),(452,174243681686432774924282416076835116040206),(457,846853145309220564801958363154),(458,157234122432526),(460,70730278001253119577145547),(463,1080987066072694873),(465,623994626214584608231733461167),(466,15906595021),(471,1504246261309063238),(472,12322785372643846045710),(473,1504246261309063182),(474,1504246261309030414),(475,1504245711217672206),(484,576509136654090262),(488,896344759624742161511382515786),(489,517946395291000854),(490,216198623455789073),(494,2028471242300489109506482273075206),(497,981847947866824794),(499,16174686254),(501,576517380306714638),(503,1026922431678636204),(504,8634125667475641458857),(505,123314123386405015691821122),(508,38689574294820702671994959),(509,34760196396652087762092057),(511,562982392370012174),(513,2028466291749516060052333485178886),(514,563012082338488349),(515,24832065637),(520,1080943082922696719),(521,12470404365078758055954),(522,12470512453668838203410),(525,14228807826),(532,93702893078760104319565851),(533,157235464552465),(535,8634062628074497917066),(537,68725986951197),(539,1135030811625529372),(543,1135039059909247105),(544,1058448728716075162),(545,4722803382616336842769),(549,1540279456911474710),(550,1540279456911376406),(551,1540278906820018198),(558,4722830402015615115286),(560,9335137998013403193519),(561,8670996659068152176834),(562,15089733922307694616582),(565,132502963167313),(568,1245207),(573,1558296054712647754),(574,129205704024239),(579,70375254491216),(583,1080927140004585571),(590,122407429003680743806222365),(594,123314123386407213708361757),(596,8117553796211801292946),(598,128104917229738),(601,1085491219953033423),(608,2351232),(612,1080983769819512859),(616,12987070839973862924305),(617,247607957310045204831870730246),(618,1585329197751697487),(619,1008905284121591904),(620,70729023428980979902242951),(621,8265123200115296305174),(622,27808651491857247890653213),(624,9298240005718076661856),(625,70374045990929),(628,1585320401323098192),(629,1585337444088905816),(630,1585337444088905808),(631,1585337444088873040),(639,194620672491619),(640,194621209395299),(641,14942272563556993163270),(653,846779542873243670),(655,1612398074985766950),(658,70375254491224),(660,14351864159359312551942),(664,2028404386283927211470834052063238),(665,131957033337000),(681,1080943082251624495),(684,102816485294234),(692,1288131758479073302),(694,1080994218401956027),(696,9298244509318241820880),(697,1135039063399170220),(699,70370489188366),(713,1612345298024603689),(721,62871780148527365951406102),(723,576524531696025650),(727,112443752373284640605503538),(730,216198623455789070),(731,138554908508340),(737,120409073991837),(740,216198623187378193),(744,4722848400468722704410),(747,3383424),(754,1751936541212729354),(760,30788875927574),(761,3539072),(765,14351864145614343323654),(767,14499438098204019736582),(768,14647012050793696149510),(769,14315123789751604543522),(770,14942159955973048975366),(771,15089733908562725388294),(772,15089887040847405711394),(773,3449143),(774,3481969),(775,3514655),(778,14499591230488700059682),(782,3481873),(786,3350805),(787,3514649),(788,211692274780913678),(789,3416349),(791,503638508409663170661393010583121042931746),(792,3547421),(793,3383583),(798,3547423),(799,14794739135668052885538),(800,56078851522574),(803,3186987),(804,102816686686381),(807,68725987016733),(809,4722884455657577725994),(810,3318087),(814,1292565532004139034),(816,8634062628076712738963),(819,3383607),(821,3800254485006878162958),(824,3547447),(826,30225248653401504820248600),(827,123323641973908741550309414),(828,3350841),(829,576493741612089370),(830,247605539200129040543652315146),(833,1612345298024710191),(834,8458685869592918490303781568659485),(835,80273610948709),(836,14942313105852063088706),(838,80273610948710),(840,1080944184179867760),(841,810742502202245148),(843,1053922586415644778),(847,120409610993820),(848,4612194984015663063088),(849,1932087675817869326),(850,2744635),(851,3481935),(852,3514703),(856,3383639),(857,1053944575104409658),(858,3449175),(860,3514711),(863,14942159963120948363279),(864,409875400350056477),(865,1139543212648169641),(867,3514715),(868,157236270161945),(869,539779337260333621221463228444),(874,3514721),(875,19193847834),(882,3449191),(883,3481959),(884,1360149213027319825),(890,8634058125027579117706),(891,8265069156920304459798),(892,5608458770086332391440),(893,3481963),(894,96218677100678),(895,66194370797589734380724246),(898,120960977551507),(899,68725987041368),(901,8855013677710841339946),(902,563012083009585200),(903,70374650470470),(905,79167991635984),(907,517961789863297053),(908,1135030265225158734),(909,1008889886260535383),(910,7158178969948368552070),(914,1026924631440089256),(915,1135036311264419982),(916,13577312604388663763017),(917,4722848418613416312911),(919,8412728727938801418434),(920,8633923006042299809964),(922,1080987069696835665),(923,131948911910951),(924,3473536),(925,3440768),(927,5313121686781776183318),(928,1053958323832209555),(931,12765664862997775466522),(932,119857236893723),(934,138554573062273),(935,1049442628838744237),(936,16175112367),(939,1053956123936522411),(948,15839617194),(951,70374046162966),(952,1630431714076123171),(953,10552240255276281094172),(964,157236270391325),(965,120411087610010),(967,542281213413427157804422217866),(969,72543149883997349266898966),(979,1396179110363185174),(980,157233317101585),(982,837749804301860922),(984,508950193568432145),(988,98967590600790),(990,981864992377716826),(992,102264782405655),(997,1139538263570817208),(999,98967590600806),(1001,9335151511563212128460),(1003,1135006073687965820),(1004,15839617226),(1009,102816149790893),(1010,139104328958133),(1011,15637733510),(1012,103366643761299),(1014,76472970792326687394119834),(1017,16443138194),(1021,9298240006267967332527),(1033,1085490669324083278),(1040,12765664863547799822362),(1045,62128917250127),(1051,1540284404713701401),(1061,8412557567510642491534),(1062,13893132430),(1063,1135039063264813231),(1069,7707939638875323974224144726057020),(1106,1085495068646301872),(1107,100949475365906288218857546),(1108,1026942225639678146),(1109,113813011112078),(1110,1288149352678916118),(1111,1135039057694302232),(1112,6862873421732043423791),(1113,783720353071489158),(1114,1008908577555570715),(1115,119859250511899),(1117,3506304),(1118,8634067138824843673804),(1119,8590114830),(1120,8707921672962785812686),(1121,70375254458448),(1122,1080943082252017745),(1123,2028448957264014187371642338213922),(1124,4722884455657577693222),(1125,79171682689039),(1126,1058466873409683663),(1127,15839617219),(1128,1630433370859986986),(1129,132502963200105),(1131,1360143715536330794),(1132,932341891634348167),(1133,132506520920271),(1134,1585329197751664657),(1135,157236270161934),(1137,1062978716488294539),(1139,157236672536590),(1140,2332724718724998253256490438705158),(1142,7490080713748104462364),(1144,216198623187353614),(1145,103914385932346),(1147,80273610948694),(1148,31133049948876930831212558),(1149,30789681201166),(1150,123709756661965),(1151,3416379),(1153,1932092074401251350),(1154,157234122432534),(1156,1950085030084952078),(1157,3481903),(1158,70372502683670),(1159,3408000),(1160,107214867234971),(1161,14765744323),(1162,157783274340374),(1163,576493191252230170),(1164,16980418780),(1167,47832514314266),(1169,576517380373864462),(1170,3547439),(1171,9335079443522806939842),(1172,2892119),(1173,8412701700842472407194),(1174,3416445),(1176,14315123807345938333762),(1178,16980418748),(1179,8590147606),(1180,508932599234895889),(1181,130304208887976),(1182,132503769120943),(1184,2213875028713502097430),(1186,1139534415481421978),(1187,3416411),(1189,563013732679901244),(1191,22951780374),(1192,1504253408134668358),(1193,70730204160226477888061574),(1194,8276094666767776804783863443873858),(1195,102816082509963),(1196,70374046162970),(1197,12507189738243388162054),(1198,19193348121),(1199,157234122432537),(1200,981847947531182163),(1201,563012083009732650),(1202,932341891634372743),(1203,1008926173768187931),(1204,102265051201563),(1205,576487143736950822),(1206,1135030266030686301),(1209,123707540848656),(1210,1508738864477782058),(1212,3449203),(1213,120409074057373),(1215,119852807610407),(1218,1135037413930401964),(1219,102816753819802),(1222,76171218808635065097347241),(1223,576514084724989977),(1224,2170465435547780508135207559380998),(1225,3416435),(1226,1630414672786972770),(1227,113813010628742),(1228,932341341543014539),(1229,8633913992245169733770),(1230,123151745146919),(1231,4243021385369251004438),(1232,139100771664026),(1233,102815948423322),(1234,270248416054059022),(1235,1085497266461343889),(1236,8892357580805304344770),(1237,30789681225742),(1238,1139513522142937256),(1239,227),(1241,1058466322848465038),(1242,129207784038539),(1243,1139543212648317098),(1244,9335034370685913481267),(1248,139100771729578),(1251,139102986346675),(1252,990912328639144083),(1254,129207783481387),(1256,1135039057962737692),(1257,96218677321870),(1258,871585958027008468822969213008),(1260,1414193508939948058),(1261,3416427),(1266,139104597409979),(1267,19194306647),(1269,14698438810),(1270,1058470171944542378),(1271,102815746990234),(1272,1058466323049865370),(1273,106665178685613),(1274,119856968712215),(1275,911200341589544677946864574544),(1276,14020088508102268911676),(1278,8855274904080005603375),(1279,8412728729038447247554),(1280,120410617782426),(1281,1844890605994411081750),(1282,1026944424662892738),(1284,981897980947316763),(1286,1058442681200779432),(1287,9298212975317508284491),(1288,8855486591412219510928),(1289,1080977169931051089),(1290,247606446115881703097323814922),(1291,1058466322915647686),(1292,1139544861244612796),(1295,1288131758479573094),(1296,1396179110363332646),(1297,4612203985716957077578),(1298,1292566082363932698),(1300,576514084792033297),(1303,132506990739625),(1304,13356005721448725102666),(1305,157236270161942),(1307,134702725243050),(1308,7600896313669523464214),(1310,10552465453950152597526),(1311,269902967976462551764787347462),(1312,19193339918),(1313,12322934001327489499150),(1314,827011653689239581708784320526),(1316,1026919682631098536),(1317,13577312604388730871887),(1318,1080977167783157775),(1320,10552546495649674813462),(1322,16443482301),(1324,120410080493714),(1325,19193847822),(1326,70374851321870),(1328,1000293334364073784938147889181),(1329,1058470170803470504),(1331,170430141235238),(1332,1080977167783485511),(1333,76171182131347188388020378),(1335,130307229155533),(1338,8855274878243026100282),(1339,120410080764043),(1340,170430141235250),(1344,9335119933581074186256),(1346,102816283861146),(1349,157235464585233),(1351,129207784546474),(1352,113259361722383),(1353,12322888959833724805134),(1354,9298240006267967611082),(1355,76171182131347190535807180),(1358,623994626214566603730171035842),(1361,3039519),(1362,113813011087375),(1363,188022394642514),(1364,927843788289327131),(1365,2068998919981883390543564107759622),(1367,1080966175620202523),(1368,1085496718383251629),(1369,47832514314254),(1372,19194404951),(1375,1582191371073917348503010435743750),(1377,132506722107537),(1378,163425616307353245215308726278),(1381,1053939631262097546),(1383,1630361895557636173),(1386,1026940025743884441),(1387,12685041810),(1388,102815746965650),(1391,120960977633482),(1392,9298167934925336166493),(1393,70729097265498520244568235),(1395,129205167038618),(1396,1666447868389384242),(1399,837768498281513018),(1401,157236270391355),(1402,139104060407965),(1405,103366643843242),(1406,138554908508349),(1409,1026919682966675598),(1412,8412526042313250930856),(1413,102816686669997),(1414,9298240006267967594703),(1415,119310971953354),(1419,6862977020473640075402),(1421,842269349196808334),(1422,112443752373284640605765714),(1423,1080977166776803345),(1424,1103511116020621519),(1425,9335151511563211866284),(1433,139100637470891),(1436,1058470170803527855),(1437,15385147569556775780426),(1438,139100771778736),(1439,96768768688143),(1446,1819518574713471015),(1447,1058466322915647630),(1448,1008919572671488015),(1451,927825092632322126),(1452,1053965468308422745),(1454,139100570378413),(1457,128104850071694),(1460,1292596872448065586),(1461,1135039612953428137),(1463,13208386729564038815782),(1464,71032804604059206437519502),(1467,8744810635517526139046),(1468,13208337187767973437487),(1469,96768767614991),(1474,8265069165717538734161),(1475,9298240006267967209642),(1478,13355924648408021327914),(1479,1085482423054205080),(1480,8412566580757278351528),(1484,1062978719843836079),(1485,124806650757288),(1487,102816686661805),(1491,12617900201),(1494,1085463728873414798),(1495,86447494243329625943932975),(1497,120410617364555),(1499,71032730772026571004960902),(1500,66195846802871445708161179),(1501,1058466322915647688),(1502,1044958823440687288),(1503,1396179110363332630),(1504,1139513522210095258),(1505,810742502202212376),(1506,1053941280395296874),(1507,76170370064718250629636177),(1510,113254932537383),(1514,122408351372412926619615298),(1518,123315045737123898500644930),(1521,76473450416684750496833712),(1523,1914089222441812010),(1526,1058466873409659027),(1528,1058466322915647623),(1529,1080983767806246939),(1530,8892389113150192607367),(1533,35063091929836598136889370),(1534,24846642980786600741089406530492738447876611489798),(1537,1843223),(1538,68917073743777711762563266),(1539,14630469655),(1542,170435509944370),(1545,1103507265045233832),(1547,9298240005716868702286),(1549,1080962878159519856),(1550,539769061058762446553242501160),(1551,9298244509318241558704),(1552,129205704016046),(1555,13208386729564038815791),(1556,128653128974364),(1557,123155570753564),(1560,1139544862251368629),(1562,8855491099955487432747),(1563,1080963428250927248),(1564,927843781712404495),(1566,129207985717422),(1567,837755302261776400),(1568,284758551601710761349782781978),(1569,981883686357368922),(1571,100949475365900790123339790),(1572,119857304256528),(1580,113260234137615),(1581,10536927248),(1582,76473450479738993033724076),(1584,1135026965348057115),(1587,128653128974352),(1591,581900130890490747562029564038),(1592,1080947480969617497),(1593,8855139796093801996316),(1595,837753100084912186),(1596,702645111263797276),(1598,1288077326143430681),(1599,9298086838245400739928),(1600,247610677356250354299502420008),(1601,10552618597779973734479),(1603,113812541128848),(1604,8633913992243559088167),(1606,10536927256),(1609,1139531116342124698),(1611,203417369329699),(1612,76473450479738993235148974),(1614,109412029908202684592807978),(1615,1085481319381712967),(1622,96768768434215),(1625,16175112400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577961 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7b20f7c5151825 0x29e401941ed8062 0x1b4105865b0c16 0x16423883d4840b) (w 0x43a6815702b2 0x2b2a122c1ed043e 0x1fc57d87f3001a 0x1fc1314251814a)) (q (w 0x9140f6820304a2 0x9c4016826283db 0x1e02122c1ed05f2 0x81403682291356) (w 0x55c0ac803100b2 0x152c0d6853a840b 0x19b437d85c10b2e 0x1d340e0818f0512))) (q (q (w 0xbe414882050122 0x914000824f03da 0x81616c826283db 0x19ac2a9424584e6) (w 0x11c402c806d07aa 0x914127815702b2 0x22542fa8890848b 0x7b4000824484a3)) (q (w 0x19ac13f42458062 0x269c0ff80ec84af 0x1c640ed824b0492 0xbb412cc07b00da) (w 0x9d612281ed04e6 0xa0e3ff85f71019 0x40e080550cd5 0x9d41768245049e)))) (q (q (q (w 0x9cc102874c84eb 0x7b60f6824504ea 0x165c141893b15f5 0xa4414d85c106b2) (w 0x2dac17c8025038e 0x71e0f080910aea 0xca102c06d03b5 0x76c036824594b6)) (q (w 0x1e942fb879684eb 0x197c30782748513 0x71c10f824b11ae 0x96431441c78002) (w 0x40e081c7031e 0x257a13ac0df01ae 0xa2414cc0ff144a 0xb0c16982e30506))) (q (q (w 0x7040e380df04ea 0x5540ed42758002 0x3fc072814900da 0xb8c14182890066) (w 0x71c13a82c305a6 0x9120a4c0010382 0x83c32f82758c1e 0x63c0e3814904b2)) (q (w 0x52601880010382 0x5220e3c06d1349 0xb64398414985da 0xac62918366854f) (w 0x1ffa15bcae31381 0x1e5a15cc8090bf2 0x1d8a16fc7a10bf2 0x1f02170c1571482))))) (q (q (q (q (w 0x17d444b433982ae 0x11c431443499136 0x17d4433434b8002 0xa4c22a88c686a3) (w 0xca4146844b052a 0x1684012429381b6 0x306c2fc84d68653 0x1c4c114873686b3)) (q (w 0x41aec20f0416 0x1b402c43638292 0x1d542fc841086d3 0x96c0c6436b80da) (w 0x21c42fc8890831b 0x20ec2fc884486df 0xae40c6836e86e7 0x524012821f0002))) (q (q (w 0xe1610181ed056e 0xe1e458818d1195 0xadc012821f0002 0x80c1c2815703da) (w 0x22c41ca82e08717 0x82c32f860f02a6 0xadc10f80010716 0xe140ab820303da)) (q (w 0xca0f6c38502b2 0x63215bc0ff123e 0x1e843ce87450452 0x524000825b056e) (w 0x54c0ac82f90522 0xce41ea418d83da 0x524000874b13fa 0x940ac818d056f)))) (q (q (q (w 0x8fc364418d805a 0x15a170c0d70222 0xacc09380f308b2 0x19a431388ff055a) (w 0x36c12d8bbf0cde 0xb7c0a7836a81e7 0x96c07988fb024f 0xae401980db004a)) (q (w 0x6341ac80df005a 0xa4414f829b0542 0x52400081ed05f2 0x63607f865c81e7) (w 0x40ac89390eb5 0x55c3bf8149112e 0x1d62079c0f30122 0x1b41c38581184e))) (q (q (w 0x1b9c0ab83630822 0x96c156867f1216 0xb6416181490002 0xada0f6c0f3004a) (w 0x1d6a15bc0f305b2 0xadc0f6879f038e 0x3cc17582c30002 0x20b42fc881c838f)) (q (w 0x5241b5836283db 0x96c156867f1216 0x401281c70572 0x3cc16c82c30292) (w 0x257c0aa80de838f 0x96c15686810c1e 0x415c82df004a 0xbac16c82c30292)))))) (q (q (q (q (q (w 0x71a000c1c701e6 0x942000c00102b2 0x5641b4834b031e 0x524000874d02ae) (w 0x5f40c0813e8003 0x17d440640f38306 0xd4443541499012 0x3cc25a85e8838f)) (q (w 0x18ba15bc5150a26 0xa2c157802504da 0x182c07f80b30376 0x18dc3b588ff1326) (w 0xb40c4818f0c6a 0x16d44788a5b0bea 0xcc238806d0452 0x1d0c3b18781115e))) (q (q (w 0x14d43b687790eca 0xc40a981590002 0x1694551895e8167 0x9b612d850d0a0e) (w 0x96c0a4828500c1 0x1bcc09684fb0a02 0xa3413486090dbe 0x6e430586e5051e)) (q (w 0x18dc3e682250442 0x51c2fa88f10c52 0x94406b8199031e 0x14d40cb805906d2) (w 0xa4455940598002 0x1d644b487b08333 0xff2110c8911082 0x281427c85c506ae)))) (q (q (q (w 0x179c2f18549060a 0x95c0ef81b90ac6 0x54c16182e905e6 0x11c40198203187a) (w 0x9412d8001135e 0x2cc02c802d0362 0x8960ac8a910062 0x95e0c788f90f25)) (q (w 0x95c39f89cd0441 0xbe427c821f0786 0x54c2f685bd0b76 0xc402c89af0066) (w 0x8860ac8a910002 0x6642e28a1105f1 0x13cc07485650bc2 0x89411084c3096a))) (q (q (w 0x11c401982031522 0x9412d8001135e 0x2cc02c802d0362 0x47a074c1590062) (w 0x93404a81df036a 0x56417a82f70296 0x41018c3d0062 0x1d2411f88ac812b)) (q (w 0x321c23180d5012a 0x11c44d7802501d2 0x40a98203187a 0x2cc02c802d0362) (w 0xaba02cc1590062 0xbe204ac2c504aa 0x87c23540b384e2 0x1b9c1068a9316f2))))) (q (q (q (q (w 0x1aec35b89250d4e 0xb4c17c40e9831e 0x1660ab8058823f 0x3a619580e90899) (w 0x1ec0ed83ed1025 0x21720a5c05900da 0x20d20ccc86b0bee 0x2ac20d8c81d0bee)) (q (w 0x245452d41b58482 0x96c0a6825908e2 0x88602c828305de 0x25b407780c90255) (w 0x2c845c780f90c46 0x94c40982c10c7e 0xa3c549824f04ba 0x6e4315860b0d4e))) (q (q (w 0x18dc31c81e702c2 0x296c47886290c6a 0xf0c0f080010296 0x164144818f083a) (w 0x21e41fd886a8257 0x9409580328297 0x63c11082d701ca 0x2bf4076819b0382)) (q (w 0x16417682c30502 0x3b2095c0250066 0x76a0f0c29f0536 0x39410f824b0546) (w 0x7040c7803305f2 0x42dc81b503c2 0x166a112c05905da 0xa0407682470256)))) (q (q (q (w 0x1642dc81b5044a 0x1652095c2ed0002 0x157c1ba83771182 0x280c127809c844b) (w 0x60c18f80e50872 0x87c1aa81b9019e 0x16543b481df01da 0x63c1018a2f0b2e)) (q (w 0x89401985c50382 0x6c409581e1135e 0x276000805905da 0x1e2c57084e910b9) (w 0x19bc07c81070daa 0xa2412d828f1282 0x3b406782e30506 0x91e21682c308a2))) (q (q (w 0xcec4b684e901a1 0x1b54226832b1026 0x11440d880010d72 0x16401980df01b6) (w 0x21742cf82f081a3 0x25b40a585f70bbe 0x52e01282890066 0x233438c825901d1)) (q (w 0x19bc399828f0296 0x5ec11082d701a2 0xc7c161842d048e 0x16441aa88a905f2) (w 0x11440e0818f0786 0x37c06d854b004a 0x89404e851315aa 0x6c42e28001135e))))))) (q (q (q (q (q (q (w 0xbb409581e10066 0x17240ed40d180b2 0x3442cd8ac3043e 0x2742898ad501be) (w 0x42e289af044a 0x7840e0818f0362 0x27602c82ed0256 0xa0c068c0ff047d)) (q (w 0x1b410f8147023e 0x5340ed82890546 0x940e0818f02aa 0x14b4076803301ca) (w 0x16417681e1013a 0x183c5dd8a3c81d3 0xb8433782e30332 0x16342c7828f05f2))) (q (q (w 0x80c14181df04b6 0x1640e0818f0002 0x18412582048257 0x70409580cf023e) (w 0x16406f805901da 0x9401980e501d2 0x274295852d135e 0x18602c82ed03c2)) (q (w 0x904000836105f1 0x6d42e089af00c2 0xc32000c00100c2 0x444072840b015e) (w 0xcc030caf30c6a 0x49a057c025013b 0xb415c8a5b120a 0x16400080e50e9a)))) (q (q (q (w 0xa3c337860f0066 0x9412d803301ca 0x43a6802d0572 0x41b7818f00b2) (w 0x1d1c429400180b2 0x1c8c34284fd0a6e 0x2544a3826d0c12 0xacc0b089d90592)) (q (w 0x674080863511fe 0x18dc305828f177e 0x49423982a5115a 0x1de433a405984b6) (w 0xb240b0819d00b2 0xacc04a8bbf051e 0x18dc47f860b13b2 0x40423988ad0c6a))) (q (q (w 0x16612d82a5024a 0x2bba04ac2ed00fd 0x171c02c8095135a 0x11c4012822f174e) (w 0x166000802102ae 0x2e9c04a81530d25 0x8bc02c80010042 0x2f1202cc0010042)) (q (w 0x8bc5d3805900fe 0x16617680010042 0x8bc5d3807f06b1 0xbb402c80010042) (w 0xb8413582b880b3 0x9417680010042 0x16417c82a101be 0x2bbc599821680ff))))) (q (q (q (q (w 0x15a42f8823f030e 0xa6c1488ba708e2 0x9ac0fd80250542 0x16403f815305f2) (w 0x6aa02cc0010042 0x17ac59180a50ad6 0xbb400080210b7a 0x7f411f895e80ff)) (q (w 0x1e544fa87fd0eea 0x96c4c98ae8812b 0x4740128635128a 0x4c621895f0b56) (w 0x1a4c5778b23001e 0x1fc5ae89ad1786 0x2e9c49a87e502a6 0x840ab805905da))) (q (q (w 0x8fc012400f8002 0x8bc15c895f01fe 0x2d7415080df01ae 0x845d387e506b2) (w 0x1fe176800f0002 0x7e412d8b3f1355 0xb7c25e85ef004a 0x37c08d82b900fe)) (q (w 0x8bc5ae82910542 0x3c04c87e506b2 0x40108ba700b2 0xbdc1f7400f85da) (w 0x16649a80010042 0x26b4621809d15dd 0x40108025174e 0x102c0fe823080ff)))) (q (q (q (w 0xf40638128813b 0x7a41ec8185183a 0x183415989d90b0e 0x18e414a862b11fe) (w 0x1d2463e87170c6a 0x1d4c3ba87951372 0x2743fe885f10ce 0x9411c821f0a6a)) (q (w 0xbb4000802105f2 0x14cc19f8121001e 0xb423885c50a46 0x55c0a984f30066) (w 0xbb40008021174e 0x17b424985eb0a96 0xbb40578098807b 0x16cc01e802d0572))) (q (q (w 0x164176807f04ce 0x13a44948836807b 0x17e43aa407f98e2 0x1fc06f409d9502) (w 0x211203fc5f90066 0xd5c1a9827b142e 0xcc03f846f0b8a 0x8444d9407f8bf2)) (q (w 0x2961908a6913da 0x2be4f68211169d 0x29403f83c31426 0x401082390bf2) (w 0x2e1203fc9af0066 0x22aa052c3c3015e 0x2be4f683790422 0x2bc1b9832b04f5)))))) (q (q (q (q (q (w 0x27403f8875014a 0x249c01989af06de 0x17ac2f681ed0926 0x24d429a85b31432) (w 0x401082f90472 0xf400782ed00b2 0x12d420d84a880b3 0xd644d6801302a6)) (q (w 0x2e9c01e831100b2 0x24d4000802105da 0x25c1cd805e807b 0x238c2a385ef0272) (w 0x74c2b282190402 0x84007803d045e 0xe6c3ec400f8002 0x1f6201ec00f0bce))) (q (q (w 0x2a4a02cc00f0bce 0xdbc019825b12ea 0xde415c873506e6 0x3c16c82c3096a) (w 0x102c360405f85da 0x34a03fc09905be 0x1fc0ab84bf011a 0x21409081690066)) (q (w 0x94131805f00a6 0x19402c835f05da 0x238c16c82e505d6 0x8400785e7119e) (w 0x2ef2029c1b90002 0x401084f50096 0xb7a025c00f05e6 0x12c04c82b909ba)))) (q (q (q (w 0xbac161835f0702 0x179c471849305b2 0xf40008021001e 0xeba01ec2ed0372) (w 0x96c19582ad0d4a 0x1cd41b9836f0066 0x12d41bc80250572 0xbb402c835f007a)) (q (w 0x6e400782d90586 0x179c3b4403d80a6 0xa6416f404b801e 0x55406f82ed0572) (w 0x12c0dc803d02b2 0x3c16c82eb0586 0x16042bf8bfc807b 0x296a025c51d04fa))) (q (q (w 0x6e415686810c1e 0x401082c3042e 0x96c0328033001e 0x2b540ad4053804a) (w 0x178c18285c5140a 0x6bc3b48a8f0a92 0x2c2417580530426 0xf448c83ef05ca)) (q (w 0x4010800f05d2 0x146458e4053935e 0x127c24e82930e42 0x8c4227845b0456) (w 0x148c205837d0b0e 0x17142a5809503fa 0x10742d885430e0a 0x13e460283c30772))))) (q (q (q (q (w 0x1fe404284630f5a 0x1ad430686a7188e 0x18dc31c89930c16 0x1f043b581470c6a) (w 0x1fd43a5880502ae 0x1fdc40488010f56 0xbac2e380530572 0x24641f782ed05b2)) (q (w 0xcc00782e9007a 0x26bc4da8065004a 0x23b2029c0010042 0x1a9c07c848d188e) (w 0x18431c823f0f2a 0x1e740ab8471028e 0xb7c3d087450f1a 0x14d416c82eb00a6))) (q (q (w 0xcc007803d05da 0x257a029c065004a 0xb7c06f847101a2 0xbac0ac81550572) (w 0x1fe202cc00f05b2 0x22b421580f916e2 0x311a02fc7f70286 0x1f2c602406180de)) (q (w 0x1a9c03087f908c6 0x55c13f805f0c72 0x1fdc5b1803305d6 0x1544cf874b1012) (w 0x86c0c382190372 0x16416c82c300a6 0x246458483ef004a 0x401082e9007a)))) (q (q (q (w 0xae4176800f05ca 0xb641618055133e 0x8640dc821b030e 0x3c012805900a6) (w 0xbd4000802105da 0xbd4007403d801e 0x102c0838c4080a7 0xcc62187cf0372)) (q (w 0x1a4c17682b7032a 0x2c2401e8bc505d6 0x9400782e505d2 0x9412d80010042) (w 0x1d244a0405980a6 0x17a45bb83a5030e 0xb0c00080210fa6 0xf400782d905d6))) (q (q (w 0x17e012825b00a6 0xb0c3a48bfb0129 0x14c00782d905d6 0x2b7c602839880ff) (w 0x16ec27c807f026a 0xcc02f85ab0b62 0xfc40128bbd00aa 0xbb401e800f05b2)) (q (w 0x16414f815702fa 0x14e000802100a6 0x85c4cc84d902cd 0xba4000802103ca) (w 0x16601e800f05b2 0x183c02fc6d70065 0xb0c03fc9d90d02 0xb7c07f800f004a)))))))) (q (q (q (q (q (q (q (w 0x3c02982ed05d6 0xa3c129804a80a7 0x194012818709fa 0x1644e982170146) (w 0x201403087f903ca 0xbac3c6803d100e 0x1fd43d588010fee 0x5643a588090336)) (q (w 0x8411a815708e2 0xb941748aef0002 0xb6402982ed0572 0x18dc372860b001e) (w 0x12e31c86a70c3a 0x1fe403281e513a5 0xf4025842b14b6 0x55c23881590e96))) (q (q (w 0xba457780010042 0x14c17682b905ca 0x3e019800f05b2 0x2dac04d89af176d) (w 0x3c25681950b36 0x8ec10c8217004e 0x652013c0010042 0xf60008021053e)) (q (w 0x5ec0bc806705dd 0x8401e82f9032a 0x9c3a681530002 0x54c3a6403d801e) (w 0x71a025c027001e 0xdfc63f80d9061e 0x22bc03384f70292 0x1144502846d0066)))) (q (q (q (w 0x2744079813b0e9a 0x8401e82390096 0x9400780270002 0x96c5b4890480a7) (w 0xd240a480e509fa 0x16ac5c38a370066 0x8bc09f843f0b8a 0x4010803d046a)) (q (w 0x9c128804b13a2 0x14c4d78025001e 0x13f42a2889a80a7 0xb2430487230b5e) (w 0x62c47f899313b2 0xf4c1bf863502be 0x65c12d890501fe 0x12c4e8813f04ce))) (q (q (w 0x15cc4d7802504a2 0x8d402985330626 0x4010803d045e 0x3c0138471115e) (w 0x12e0338148807b 0x3c3a68157007a 0x9e01380010042 0x6e412d818d1209)) (q (w 0x10dc012804b004e 0x1d340ab847102a6 0xf600780010042 0x1945b78187162d) (w 0x96c33689ab0dce 0x73c14181d1177e 0x148c14881d30122 0x8ec0fc81c10b2e))))) (q (q (q (q (w 0x24f415080df01ae 0x4010802703ea 0xf4012800f0062 0x296c5bd899e8097) (w 0x96c15686810c1e 0x8411d80270372 0x33a029c0e50002 0xcc0298283131a)) (q (w 0x78417c82c3004a 0x8ec013800f0096 0xf401880010042 0x1bf2007c4c10003) (w 0x3c36b402780ca 0xf600085f28063 0x138a025c28f0ce2 0x445f40538002))) (q (q (w 0x2562030c0e500b3 0x42c03540678002 0x1c4c0388bcc80d7 0x24603d881080e3) (w 0x13aa04ac00109dd 0x42c140978002 0x27600085dc8133 0x1762052c0010b09)) (q (w 0x427640af8002 0x33e00085da818f 0x2432068c0010a49 0x438740d38002) (w 0x37e00085d681b3 0x243a074c0010e75 0x445d40ed8002 0x41e000873881e7)))) (q (q (q (w 0x245a08dc0010e55 0x449b411f8002 0x49600088c28243 0x121a093c0011191) (w 0x433d41298002 0x4d600082c68257 0x25aa09cc0010ca5 0x4491413b8002)) (q (w 0x526000876e827f 0x28e20a5c001131d 0x4221415b8002 0x5ee00083ea82cf) (w 0x1c2a0c2c001066d 0x4061418d8002 0x656000845c8187 0xba0cbc00114b9))) (q (q (w 0x4026402f8002 0x66600083f8809b 0x15da0d5c0010dfd 0x41e441af8002) (w 0x6d600089d48363 0x169a0e0c0010ded 0x428d41c78002 0x74e00085d083a3)) (q (w 0x27da0edc00112a9 0x41c441df8002 0x7b60008a2883c3 0x136a0fcc00106b5) (w 0x42d141fb8002 0x29e00080a68403 0x142045c0010115 0x402d40518002)))))) (q (q (q (q (q (w 0x30600080c080b7 0x1cb2000c001006d 0x96c069403781be 0x41c27e8be6840b) (w 0x88642088430423 0x1bec02683e30a75 0x16740574225820e 0x201c09388048457)) (q (w 0x201c61388048463 0x1ffc41587f8847f 0x96c0e942419012 0x91e0dc802e83a7) (w 0x454126c6b501d1 0x95624c812884a3 0x4fa12bc0ff00fd 0x124c0ef425980da))) (q (q (w 0x77e08381290c1a 0x98a135c3c30249 0x2d5c41d426d84e6 0x9ee37c875484e7) (w 0x208213ec90301e5 0xdc4fc427f8942 0x11640ca87ce806f 0x6040be818310de)) (q (w 0xdfc3eb42818ef6 0xa0e0c0817d0306 0x28c41678c810421 0x3b44ed80370a9a) (w 0x1d44442403789fa 0x845cc8881006e 0x94c146818f0316 0x200c01e80d30ce2)))) (q (q (q (w 0x143c25b879b0506 0x1f5c3e785130a0a 0x124c0c0817d0306 0x14441358594806f) (w 0x200a0c5c86f0a26 0x34c127825b12f6 0xc7418d8037099e 0x1dec06d80250522)) (q (w 0x145428885c50542 0x3b427e8b3a806f 0x62c1bc88851102 0x21bc1408459107e) (w 0x60c01287d70f9e 0xd7c3bd818102fa 0xa0c0e888028317 0x62c0a982f30f36))) (q (q (w 0x1dec06d803715be 0x1714148831d0542 0xde01285150a22 0x2efc40182f303a1) (w 0x19c4150877b01b6 0x17141488033007a 0x62e01285150a22 0x24620e8c25110c1)) (q (w 0x13c419e426b896a 0x13f429c835f0912 0x100444288810a9a 0x20fc22588db152e) (w 0x3b40ca86b513b6 0x74413587d701d2 0x1144236877b01b6 0x943e780330316))))) (q (q (q (q (w 0x5f418b850f0306 0x95a0c5c31b0302 0x17ac175879b0586 0x200c01285130a2a) (w 0x6040c1817d135a 0x9ae2a6821083a3 0x20fc54b8a2310c1 0x143c531835f114e)) (q (w 0x1f5c0c5886f0636 0x60c0e881070d4e 0xa06442818102fa 0x954228803710c1) (w 0x1f5c0c5886f024a 0x60c0c087b903a2 0xcf441f403782fa 0x13f4518835f079e))) (q (q (w 0xc5c44282811102 0x1f3c3eb818b10de 0x74407689db0f72 0xf0c0c0817d0306) (w 0x9401b83c31966 0x5f61148258806f 0x60648884b71225 0x1d6a0c1c24d0895)) (q (w 0x2abc09040938126 0xf403889088317 0xdc18f40718276 0x48e01b812283a3) (w 0x4a114c0371409 0xdc54e4013806e 0x96601b8ad4849b 0x24aa140c0370e5d)))) (q (q (q (w 0xdc1a74283806e 0x3ae01b80ea850b 0x26a2144c0370fd9 0xdc5814293806e) (w 0xa6e01b8b908533 0x27fa151c0371491 0xdc16542ad806e 0x2601b8008855f)) (q (w 0x212a15bc03707dd 0xdc01c42b9806e 0xb1601b8b708073 0x1c92163c0371809) (w 0xdc06a42c9806e 0xde01b806281ab 0x9202bc057056d 0x8ec02b4063840a))) (q (q (w 0x9412b879680af 0x1d3c3ff84d705c6 0x24f41618c1f0592 0x8ec1768b6b00ae) (w 0x1f8c17b82b680af 0x9ac012420585ee 0x91403282190372 0x2cf443c80f30c1e)) (q (w 0x21c4439805710ea 0x2c3c2e24245840a 0x12450a894b0b56 0x941e8826b06be) (w 0xf0c39a85230a4e 0x21e4270870d014a 0x99c43882a510da 0x3b44ed80df0e12))))))) (q (q (q (q (q (q (w 0x135c016887310ea 0x91410f82350472 0x15c1018205173e 0x1d540378a4480af) (w 0x79410e40a59076 0xa3c148818705ce 0x3a4305825b177e 0x183c528883b00ca)) (q (w 0x3fc3cb814f01e6 0xcc072812100b2 0x15e01280570ffe 0x107c055895b0829) (w 0x1e4195819504fa 0x2ae02c8121007e 0x14842d48287129d 0x3a435a86e512f2))) (q (q (w 0x9417f830105f6 0x43c0a241e59046 0xabc2cc420580ea 0x1ddc06b8120843b) (w 0x1234382811c848b 0x95e4e38264823b 0x2dc58d85590011 0x5e450640b783b2)) (q (w 0xabe1ee844a82f3 0x1c1c0688bc7113d 0xb2e06f86d1012a 0x6d41cf83df04f5) (w 0x6d606f86d10596 0x79403380450bc9 0x42c00f8aaa84f7 0x48413e8457007e)))) (q (q (q (w 0x794205825100b2 0x3842c9828a8597 0x14e40f58ac50cfa 0x13f42cf8479005e) (w 0x1b9430580ed13b6 0x794085810f01d2 0xb3e016884e8517 0x25216cc71b10a5)) (q (w 0x179405d409588b2 0x34430783cb040a 0xb7e0f280f3024a 0x139c05d834300b5) (w 0x6e408f42e183ca 0xb960f2832285c7 0x943f484fd048d 0x19407c80b6848f))) (q (q (w 0x215a174ca5b0dae 0x3e4079860f0dae 0xbc6649889e85df 0xbde0d883ab0249) (w 0x122c43a849302cd 0x1bc1ff889f128a 0x211440487a1155e 0x554177814d0eba)) (q (w 0xa3a0b3c0bd049e 0x84074860b0e6e 0x215c0b3809f049e 0xe7c0fc875c813f) (w 0xbe4641823910ea 0x27c42280f30c1e 0x59c136826304e2 0x164c0c88530813f))))) (q (q (q (q (w 0x99c032828f0282 0x98c37e80e514f2 0x215c12788830f9a 0x20240df81b909fa) (w 0x41c37380f30c1e 0x30d401080e90c16 0x12441af88910272 0x5060f289f1112e)) (q (w 0xa3c5a681910c09 0x59e0f280e514f2 0x2f401280070281 0x6ca04fc09f05de) (w 0x185444887370dde 0x27406785550b5a 0x78c0cd8afb0586 0x1cb444187cd1836))) (q (q (w 0x225c44f802101be 0x22420a0c1070dce 0x50416a81b3848e 0x27c444b8025001a) (w 0xd7c0d9414185de 0xb7437941b3912e 0x41c30786e7025a 0x61c44884fd01e6)) (q (w 0x86410b87a100ca 0x8d40d982b505ae 0x5044f98c1b0336 0x543e6856d13ca) (w 0xd7c4e484931402 0x225c04f82610922 0x9405e82ef13e2 0x293452d414183ca)))) (q (q (q (w 0x76401080f30c1e 0xbbc05e800d0706 0x280457385730ed2 0xbbc05e800d0706) (w 0xb442b809f0282 0xb1452641e3813e 0x84448817b00ca 0xb040dc80150882)) (q (w 0x113a0fcc2ef03c6 0xa12123c127050e 0x16a41238a6913ce 0xd7c24888570802) (w 0xbc30786b91326 0x224427e80f301da 0x9400a81f9112e 0xbbc0f182c10372))) (q (q (w 0x91e241828483f3 0x3b44c9848f0b51 0x5416288970802 0x2242131c02505de) (w 0x202416081b90272 0x2f41af826304b6 0x5403282c5112e 0x91c246802505de)) (q (w 0x164177801500ca 0xbc2123c85701ca 0x220c3e68aaf0182 0x96c0e981e51012) (w 0x27c444b80250042 0x98e40482ef048e 0x1e0406b80631011 0x91c04f80bf0196)))))) (q (q (q (q (q (w 0x4dc5d3406385de 0x18c14882e71836 0x91c17780bf019a 0x5340468263013e) (w 0x6e4013839480c7 0x96c079811f0c1e 0x18c55787a11012 0x9e1318025000e)) (q (w 0x27c40a08a550365 0xbbc12384911392 0x29540fc4063804e 0x18c15e82471392) (w 0x16da013c02705de 0x2f44e4843b005a 0xbbc15e826103c6 0x524072885680c7))) (q (q (w 0x82046c027108a 0x9c006808d0f1e 0x29a4227408d85de 0x23442b840101ca) (w 0x23601380f30d72 0x2f40f18a550915 0x18e1778063011a 0x62a046c4fd112d)) (q (w 0x215c03180e502a6 0xcac4a88128813f 0x192c1f98193078a 0x1e417b86050c0e) (w 0x5240908059021a 0x6740f280f30d52 0x3a4069860b051e 0x211444187cd0146)))) (q (q (q (w 0x96c013809f10ea 0x39401280631012 0x5543ae402790ae 0x28e12d8024813f) (w 0x180205fc1e51321 0x79400140cb83ca 0x3360f286048007 0x1a2208fc1e50c0d)) (q (w 0x794498413783ca 0x62e0f285fa8283 0x140a0d9c1e50bfd 0x79423241e383ca) (w 0x91e0f28ac483f3 0x2f52062c1e50189 0x7945ee426383ca 0x4d60f2813484db))) (q (q (w 0x179215ac1e50d7d 0x79426942d583ca 0xb760f2852885af 0x44a173c1e50949) (w 0x79412f411383ca 0x5ce0f2817284bf 0x2afa177c1e507e5 0x7940ed42f183ca)) (q (w 0x7860f281e083b7 0x2ea028c1e500a1 0x79406040bb83ca 0x2ae0f280aa8183) (w 0x612069c24f01a5 0x1dc08f4185854a 0x4ce099802083cb 0x936149830f0499))))) (q (q (q (q (w 0x361bd800d14b1 0x13c1bd8005132d 0x74c3a54005801a 0x3cc30787a90eb6) (w 0x974147400d8042 0x145f68c6e809f 0x5b6382800502da 0x14e40f5c1eb048d)) (q (w 0xf72149c365171a 0x7c17dc341071e 0x1b5c04a80d1007e 0x183c06f86d111ce) (w 0x3cc35c80db0896 0x36e0a88a90812b 0x5b20a8c18b0c05 0x29a0b6cbf106f2))) (q (q (w 0x14410840a7879e 0x5ec048802080a3 0x2a940bd42ff8042 0x1a3418181b905fe) (w 0xbfe0b483050042 0x3cc3078a5b11ed 0x5a4408884d00ca 0x51407c89ea8603)) (q (w 0xc3e07288f6861b 0xe441a3840304f9 0x1340cc832b032a 0x1fdc23e869711ee) (w 0x5740dc813d0222 0x1a3417f81690d0e 0x136180807500f2 0x1ef4026830f0241)))) (q (q (q (w 0x13455c89ea809b 0x23dc079860f02d2 0x5760c089ea809b 0x60648984bd0d3d) (w 0xc32187c0f90289 0x5a402680f30c1e 0xcac35180f2861b 0x1a341b288f70623)) (q (w 0x11f434b804d0602 0xc343de82ff02d2 0x3cc30788de82d3 0xc343de81690f5a) (w 0xa44606404d809a 0xb0c0dc82f9042e 0x19bc34089d90566 0x62c05d416984b6))) (q (q (w 0xebc1d9801f0686 0x2ee102810b08ee 0x1a62025c99d0095 0x85401042b38366) (w 0xc60188854842b 0x201c01880ff1851 0x33e13780ce85ff 0x18b2180c3d718cd)) (q (w 0x6440978a670c16 0x1824447875b00ba 0x2f140cd8155052e 0xaf406482c305a6) (w 0x1f2412782530c92 0x19e431280ef10fe 0xa3a02ec14d0f3e 0x18cc3338a5b003a))))))))) (q (q (q (q (q (q (q (q (w 0x2984067419b81ca 0x29e4147819d052e 0x1a463340cf81ca 0x182c09b80ce8627) (w 0x296c06386370602 0x66c39683130da2 0x1e7c07d80c500ba 0x1f242298457029a)) (q (w 0x226c42a80ef10fe 0xc407c82ff005a 0x7c08f405d8cf2 0x2a9c226803f081e) (w 0x1b4431e86b114b6 0x25e07280970db2 0x1f2404b82a100b9 0x27202ec03110aa))) (q (q (w 0x324161812f072e 0x33c1278253057a 0x62c06686210ce6 0x19c44968a5b0626) (w 0x1b64369863d0c62 0x114c1778301018e 0x1e7c07e80fb01a2 0x21fc3e4805d029a)) (q (w 0xb444d885501de 0xc601880f905fe 0x226c01884ab1851 0xc601282ff005a) (w 0xa3a02ec0f90355 0x16433880651912 0x25406c4097807a 0x21543bf887f0f92)))) (q (q (q (w 0xc6272803116b2 0x49a04ac10b0241 0xba064c01d003e 0x822067c045008e) (w 0x8206cc1a1033a 0xbdc02c40ef839e 0x4de25e8796825f 0x820cdc2e90041)) (q (w 0xe3c15740b7816e 0x1ae41a0801f007e 0x6c4090805901a2 0x217c0fd885d01e6) (w 0xbea0e7c2510f76 0x344092883d0f66 0x16401f801f025e 0x3cc35c844b0242))) (q (q (w 0x11320d8c1b103f7 0x65435c883b03f6 0x4bc438419581e6 0xbc20cac1951082) (w 0xc4439401f803e 0x5e611781788063 0x192a0fdcb390041 0x21720c9c193019a)) (q (w 0x3943d34209916a 0x114c22b82fc84a3 0x229c19584d5079e 0x20143fc88010482) (w 0x1342a442a19012 0x1f8a157c015060a 0x39416542338466 0x652165c7c510c6))))) (q (q (q (q (w 0x7c4474419581ca 0x5840af820e85d3 0x87611e821c841f 0x1b7a057c26f015d) (w 0x100a11ec501023e 0xb5430142f7821e 0x8061e1820085f7 0x31e1e284a7018d)) (q (w 0x72e0e580cd0ca1 0x1e41e583270761 0x13fc36e80cd04c6 0x1234200835f0b52) (w 0x98e29a84930916 0x1b440fc80c705dd 0x4bc06f812100f2 0x4c408e412f80b2))) (q (q (w 0x57425a82c7091a 0x76a08ec00506f2 0x142c525413185de 0x3840a341db8a12) (w 0x17602e8120858f 0x183c0a380db02b5 0x89411040db81e6 0x6fc2aa853a844b)) (q (w 0xf3c05d84d485df 0x2514649879685fb 0x4de25a813685ff 0x82180c0550241) (w 0xe3c04c421d843a 0x29d43fc40998a9e 0xb1e03c82c68627 0xcbc04582050315)))) (q (q (q (w 0x4a41b2860f05c2 0x201c079812500b6 0x1eac40287f90626 0xf1c201405b9002) (w 0x2a54246418b879a 0x38c0fc8130840b 0x220c44f812f018e 0x7cc01b40e38f9a)) (q (w 0xde64c89b718ba 0x5943e489630fa9 0x54c456412f82c2 0xc5e0a981fc8263) (w 0x64e0ce815f0325 0x1fe402c806f12e5 0x10ac4b9431b88e2 0x28cc62488ac863b))) (q (q (w 0x3cc3078185011e 0x61602b8020811f 0x1d9218fc1550ed5 0xa3a191c787029a) (w 0x96c5df81090326 0x56e62c815a8327 0x2bd2193c5ab038d 0x1ba462d432f897a)) (q (w 0x3fc39b818f0f3a 0x70c12d81d30852 0x2494074860b0062 0xcde0108025007a) (w 0x12f419788d10919 0x89c11182d6865f 0x16ac0e380248447 0xcbc2f684010556)))))) (q (q (q (q (q (w 0x89e25e82eb1926 0x104a16bcc8d12d1 0xce62d485a50846 0x7e435782d709fa) (w 0x39407080d705af 0x42408880e912f2 0x84219dc12f04b6 0x16945a68551037e)) (q (w 0x74066819309fa 0xcec02c8bbf051e 0x25e43058203025e 0x96c084810d01d2) (w 0x16940b3803a825f 0x1f3444f84fd05de 0x182c12d812f1122 0x3b44ed80e912f2))) (q (q (w 0xc40128109021a 0xd3403e412f866e 0x47c30d826d09aa 0x4bc02f407d8196) (w 0x25a2065c0f30c1e 0x3e407689db044e 0x15e40b38022825f 0x4a426a81bf0722)) (q (w 0xd7c249853f0a72 0x12442458787067e 0x14342118c930512 0x13f42d485a50802) (w 0x182c06f86d104b6 0x276c07489790dca 0x145c04c402381da 0xd341c984af159e)))) (q (q (q (w 0x7e417886af0d9a 0x1ae406f87090da2 0x3fc07689db01e6 0x4440558109021a) (w 0x1484194827c8133 0x182c0c88331051e 0x1e1a0b3c0e90dca 0x2620c8c161065e)) (q (w 0x296c0d5816708a6 0x183c011803301ca 0x42408685c701e6 0x3e407f81910302) (w 0x2aba011c0ed13b6 0x80c0978023044e 0x8e07c80ed13b6 0x1ca436581ad159d))) (q (q (w 0x124c21285ef0a96 0x53c3a9834d11ba 0x22dc26481fd05d6 0x1b4407f81110046) (w 0x3b44ed80df0e12 0x183c065805f0b8e 0xcdc02b803101e6 0x210413184d48047)) (q (w 0x26bc12d820506f2 0x21ec084810d01f2 0x37c36888910f8a 0x3a44bc80f30d52) (w 0x10041934099912a 0x12f464980cb8bda 0x9412d809905d6 0x21c445b896901f2))))) (q (q (q (q (w 0x115c03e40998046 0x57c00e8849107a 0x296c12888a7032a 0x42408682030066) (w 0x183c06f86d10132 0x3a430580f30d52 0x3e4102837906be 0xca097c023135e)) (q (w 0xde4097884501c6 0x26bc07c8023040a 0x1f2071c0df0da2 0x296c1288457003a) (w 0x217c0198c07039e 0x38c2648c610f76 0x42408681110406 0x3cc30780df0da2))) (q (q (w 0x38e01280e90c16 0xa643398267052d 0x67422c821b05ba 0x1940c3815f003a) (w 0x296c1288a7900ba 0x183c12d803301ca 0x76074860b01e6 0x2efc621829d13e9)) (q (w 0x77c249829104f2 0x53c3a983df069a 0x7426481fd05d6 0x37c368811102f2) (w 0x8c07180e90c16 0x53c052401d804a 0x3e4102835f06f2 0x17607f879710ea)))) (q (q (q (w 0x4dc17f82eb0195 0x3e44d7825b00ba 0x3cc35480ff0f2e 0x194162883a80bb) (w 0xcc0728a5b0156 0x824079860f00ba 0x8c00e881d0f7e 0x7604c811101f2)) (q (w 0x58402081e90395 0x6c03f80c301ba 0x3cc090860f028a 0x7401182030a6a) (w 0x2f34147401d804a 0x88c46b405d8292 0x20f4422807f8556 0x1dc162805d1082))) (q (q (w 0x15402c814900ca 0x182c07c810d13d6 0x17c01e892501d2 0x301a04cc0f30c1e) (w 0x1dc03f40a58222 0x217c0528059051e 0x43445b84c912fe 0x2494074860b0222)) (q (w 0x59411e407f807a 0x26403f805e814b 0x3cc30780210046 0xc8c16b401d803a) (w 0x96c07280e101ae 0x8e084811101fe 0x8c04b8cad051d 0x8ec074860b12f2))))))) (q (q (q (q (q (q (w 0x8e00e803104b6 0x51403282e30431 0x96c01181690c1e 0x8e012801d0476) (w 0x225203fc8d30421 0x21ec4b480c1065e 0x10a40af897f031e 0x74c12d80f90222)) (q (w 0x2494074860b0386 0x26607689db007a 0xc40118021004a 0x1645bd828e8047) (w 0x154060c0e90c16 0x30e00e823b04b6 0x108406840cb804a 0x9bc0e38413083e))) (q (q (w 0x28840dd81a102e2 0x13fc0c7817b027e 0x1b7c35783390a0e 0x4f410781f9019a) (w 0x434088825b01c2 0x3a44bc860b0212 0x25fa068c03d124a 0x8402e828f01aa)) (q (w 0x17407280d080bb 0x14d408880e90c16 0xc0412d89af0042 0x147202ec0cb0046) (w 0x28244bf87530562 0xb140ad40d1916e 0x294068805900ca 0x164372807700da)))) (q (q (q (w 0x3e40a4853501d2 0x84088810d0212 0x32c02e80551842 0x154090801d0046) (w 0x15c04c80208047 0x35c06040578062 0x17611d814d0eee 0x1514301854b015d)) (q (w 0xaa40dd8a210342 0x1cb4305813f0372 0x3a45a882d5026a 0x12c4ce887901be) (w 0x174010803701aa 0x3fc08682090f2e 0x26bc43887bf10da 0x74011805704b6))) (q (q (w 0x9141668c2a8097 0x30c01b88790256 0x26bc12d80570096 0x760128023003a) (w 0x44c1da834305cd 0x16c189824109aa 0x1b443ff88010ff2 0x202407986a901be)) (q (w 0x374070811f027a 0x1eac40386b3019e 0x2dbc1a283328047 0xde40388050462) (w 0x11e40b78247005d 0x16942d483390516 0x8c1d38037050e 0xc0d986ad0d32))))) (q (q (q (q (w 0x200407280e101ba 0x25e437288050f56 0x201c35980cf01d2 0x14e412e81ea8007) (w 0x10041af85a9005e 0x1ff4249848b091a 0x1ffc3fc805b09aa 0x3a44bc80df0da2)) (q (w 0x1acc40480ed13b6 0x201440380590192 0xd141734023803a 0x44c1188b6f069a) (w 0x9740c382f1023e 0x11cc00280971336 0x37c36887ab1002 0x33c10180e90dca))) (q (q (w 0x16406480650d66 0xde1d38805100e 0x134423a84951639 0x25439082f1069a) (w 0xe9c01b87fd03c6 0xc02c80c90046 0x20143d586b3019e 0x37c36888070ffe)) (q (w 0x7440480e912f2 0x17c01280f90406 0xcca001c0f30c1e 0x39407080dd0566) (w 0xde13580508047 0x1dc12e8253017d 0x3a43058059051e 0xee072803a8097)))) (q (q (q (w 0x8c429380370096 0x201c3d58801047e 0x20140c780e90dca 0x1d2c06b831e806f) (w 0xc010880502fa 0x97a025c01d1012 0xa3403b807304d2 0x12c0908059051e)) (q (w 0xc010818f006e 0x2024074860b100a 0x43c0064003803a 0x1eac1d383670046) (w 0x78427381f6806f 0xdc3fc8c3905be 0x201c3ff87ab1002 0x80c00180f30d52))) (q (q (w 0x63c11883450a46 0x3a4372823f100a 0x3201bc01d004a 0xe9c1b38023019e) (w 0x80c35988070f56 0x63c11883450a46 0x3a4372823f100a 0x8b417381ec801b)) (q (w 0x68c089811f0cc6 0x4fc06781bd04f6 0x1fe461c806702f6 0x8c41a28037001a) (w 0x1eac400818f047e 0x1b9440387ff100a 0x1acc001857501d2 0x7406e80e1004a)))))) (q (q (q (q (q (w 0xbb4219880c801b 0x47a01bc2db0786 0x84429c82e70092 0x165c1e1854b0252) (w 0x2dbc1a285230b36 0x1e3401b81870462 0x34010823b029a 0x38406b80dd0ed6)) (q (w 0x1ffc40287ab1002 0x276c07486e5100e 0x94359800301da 0xd9c3a5400d803a) (w 0x8fc61c806d0a46 0x6e403f8b6e806f 0x8ec10d8219030e 0x16403280370042))) (q (q (w 0x201c4028025001a 0xc00e80e90dca 0x79c06681cc8007 0x4f40bd813f008a) (w 0x290a006c0dd01c2 0xde03a8145008e 0x3cc307814d1159 0x19407c87f7058a)) (q (w 0x7402c81210006 0x52c019404580aa 0x1ff43ff80450ed6 0x3e43fb8003058a) (w 0x7402c80650242 0xa84019404580aa 0x1143fc824105fa 0x1eac40080550242)))) (q (q (q (w 0x202400185350ffe 0x1aa430780df0da2 0x23ca022c01d01e6 0x1ff445683c304aa) (w 0x1ffc3fb82c50102 0x48407c80f30c1e 0x61c1468291127a 0x164032823b0436)) (q (w 0x74074860b0006 0x2a9a001c04500aa 0x4b4194803318ee 0x554378876b052a) (w 0x10ac163874b019a 0x61c14680030ff2 0x8ec060821b04ba 0x943ff88050f56))) (q (q (w 0x1ae430780450aea 0x3a4372860b01e6 0x48402c803f00ca 0xefa001c01d00aa) (w 0xd9c1f685230a3e 0x63c61c806d0e96 0x16403280030042 0x201407486e500aa)) (q (w 0x4c2001c045003a 0x16407c8065058a 0x1fdc00180550242 0xc7200ec0f30c1e) (w 0x74022c7f900aa 0x7600180f30c1e 0x150c08e8a6f152d 0xde40ae828106f2))))) (q (q (q (q (w 0xa023c9af0006 0xc5c001404982ae 0x11c025c03b0242 0x1e442158744808f) (w 0x96c060823902a6 0x48407f80f30c1e 0xc06d802100a3 0x1e443c380aa80af)) (q (w 0xcc0248153143e 0x3cc090860f01fe 0x12602b800308e6 0x23a02bc0ab0065) (w 0x74023803b0092 0x11e0a98002803b 0xd4c043823b1149 0x285c0b682ad02b2))) (q (q (w 0xfa40028bf5169e 0x16c0ab831a80b7 0x17600e800302ba 0x16c02e8c030091) (w 0x76001801d02ba 0x12a024c93d0041 0x44157401d803a 0x15444ca405b8016)) (q (w 0x164c19081710782 0x33412f86b30462 0x9a40ac874b00d2 0x1944cd8187051a) (w 0x48402c80a901fa 0x19c4002803b012e 0x276c07486e5007a 0x1eac400800301da)))) (q (q (q (w 0x11400e8807100a 0x183c40480470f1a 0x25a022c00301e6 0x1400e803b0146) (w 0x1e1c02b405d808a 0x241402880ad1552 0x183c239803b0242 0x11c022800301e6)) (q (w 0xec000404580ba 0x84001804702b2 0x12b2022c0450003 0xb6c45280810426) (w 0xc1f4801d0476 0x30fa000c0450002 0x183c0908aa90856 0x40ac803b01e6))) (q (q (w 0x482000c0470006 0x402540039806 0x7624981288003 0xee16c88c50249) (w 0xba022c4ff0b51 0x25e42d484011766 0x14ac2b8404781d2 0xfa4259803909f2)) (q (w 0x12e0ec80208073 0x22ca028c0850041 0x85c01040578406 0x17e11b802080bb) (w 0x82034c2350041 0x274c010407f845e 0x21610187408103 0x82043c9570041)))))))) (q (q (q (q (q (q (w 0xa64010408f974e 0x25e5d68020812b 0x8204ccb630041 0x2ee401040a38536) (w 0x2ae1018c36814b 0x1d5a056c4ad0041 0x3d401040af8406 0x2600480208183)) (q (w 0x82061c2b70041 0xe8c01040cb9732 0x33e2308020819b 0x82068c2030cc1) (w 0x259401040d58572 0x38e164802081b7 0x82041c0830041 0x1c9c01040ed8ff6))) (q (q (w 0x3f646c802081eb 0x8201ac0350041 0x80c15340ff88fa 0x43638e80208213) (w 0x82088c2330041 0x80c0994021859e 0x16e184805a8227 0x169208ec2cb10e1)) (q (w 0xa3a092c50d0a0e 0xde452c412b831e 0x2360468890825f 0x2098c9530de9) (w 0x121412b4133854a 0x44d089c10172 0x4d601680008173 0x41bc89af03f5)))) (q (q (q (w 0x3b405c8548826f 0x2e6000804b135e 0x11a09ec5c30001 0x53c127803b09fa) (w 0x408b814d12f6 0x3e403282848077 0x4e41af86d714b6 0x80421940478066)) (q (w 0x2254072879d0a9a 0xf431e803b008e 0xcc05c81850062 0xa2023c001005a) (w 0x10cc09c83c306be 0x18c448889f0d22 0xc401d80470f42 0xb400280b9030a))) (q (q (w 0x2541b840298002 0x296c07c80650ab2 0xa40dc80010dae 0xa601e863d0066) (w 0x6e40c2803b0061 0xdb40aa8784805b 0x3e40a2895d0077 0x124c017835f091a)) (q (w 0x212444a84d509fa 0xf431e80df0da2 0x1e72031c1b9008f 0x2561358841080a) (w 0x1e02031c1b900c6 0x1cd41d4815511ce 0x2343d0802f0866 0xb40318845113e))))) (q (q (q (q (w 0xf431e81b9026a 0xa405c81850062 0x11e04a8046805b 0xb0404381a70705) (w 0xea031c0010ab2 0x1f201dc84901ae 0x6c3cc807d81ba 0x101441e807c811b)) (q (w 0x1e7200dc01b011a 0x6c39483db0866 0x11c0b080410a9a 0x6e06f87090da2) (w 0x35c545809f0f01 0x48401d801b108a 0x4d403180f9028a 0x614014802d027a))) (q (q (w 0x2e401e863d0062 0xa613080008037 0x2016c2d30001 0x12c000403b83ba) (w 0x12e08c8000808f 0x2031c2bf0001 0xb04000407d857a 0x25609981c8811b)) (q (w 0x204fc0ef0001 0x21400040b9930e 0x35e5858000810b 0x2077c9c90001) (w 0x2b64000411794d6 0x21e04380008233 0x209cc9a10001 0x28c000413d9346)))) (q (q (q (w 0x52e5e080008147 0x2052c0a50001 0x2bec000415b94ee 0x57e15d800082bb) (w 0x20b2c9ef0001 0x32c0004167950a 0x33606680008197 0x2067c0cf0001)) (q (w 0x35400040d181a2 0x5a60ea800081ab 0x2071c0e30001 0x3b400040838106) (w 0x3d607a800081db 0x20b6c5590001 0x42400040ff81fe 0x43608680008213))) (q (q (w 0x2088c1110001 0x8400040b7816e 0x60cd80008043 0x320b7c1330525) (w 0x204004400d8266 0x6e00d80248013 0x2b0a040c05f01b5 0x2dc08c80890136)) (q (w 0x26e1f380a48113 0xd404d80470111 0x6c02381370ed2 0xa0c1dc80d4814b) (w 0x26141f38b6b0b32 0xbb412683150632 0x2de00d80a50222 0xf9c040805101a9)))))) (q (q (w 0x12c002801b061a 0x6c05b809b016e 0x1c141ce88bc800b 0x17c2968be30b2e) (w 0x12e03e814b0026 0x14ac10e83a503a1 0x1c5b580cd0182 0xe0c05e84170096)) (q (w 0xf9c0888087085e 0x1605280050036 0x1400dc0f90601 0x14401580fc800b) (w 0x12e0ed883c8057 0x22444338c9d1089 0xa3 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,157245934067758),(1,1843226),(2,123160000741422),(4,810742502336348206),(6,3911173640228849278999),(7,287),(9,98967590600851),(11,107212048482320),(13,155),(14,14831853648),(15,193140106259071069617402273802),(16,16108052526),(17,2878016373706805403658),(18,114),(19,131956093378672),(20,12148170899),(21,70730204160213833235882030),(22,1548469),(23,58830449360938),(24,15705309290),(25,86),(26,1085497817961938990),(27,12323713132860325617675),(28,76171219020331188571726018),(29,15771984011),(30,432),(34,111838699127129623132520498),(35,15771983918),(36,132503769120814),(37,1657437920154132577),(38,94018043199622),(39,1396179108953767955),(40,896341132035500417667486801962),(41,5301813265),(42,23),(43,770194710715220015),(44,180238),(45,1925315),(46,96768433111086),(48,712718),(49,12617859226),(51,5301985306),(52,11879653422),(53,104584702257691367991533587),(56,927820691297132586),(62,12617924762),(63,11879686190),(65,13892673582),(66,128657021624367),(67,10335903790),(68,72846451646444425922691118),(69,6107512851),(70,11946770586),(71,12617850926),(72,113262784274447),(73,10552591531646619344918),(74,1342097980676988938),(75,1085460978416599086),(76,128104447197230),(78,1711436585126035516),(79,11611234350),(80,981868283596857368),(81,103915661361198),(83,8080619722335448588302),(85,1080963428250681391),(86,128104917188654),(87,1053956123802296367),(89,103366241181872),(92,12416622746),(93,454664764135704246773196207125198964801563),(95,264949393471234821048244518918),(97,101716638138414),(98,1841990941238583302),(99,1585335794821357645),(100,517972787932028935),(101,129758144512046),(103,1139543212648120366),(104,1053962723153567791),(105,12012945430),(107,12349472941),(108,1360118426701742121),(109,932341891231440942),(111,413),(113,12684951598),(115,936862535436583047),(116,420),(117,98968060395688),(118,1135039063265132590),(119,120960977617043),(120,103367400738063147178860569),(121,428),(122,138554236846126),(127,15772180526),(131,424),(132,1139539360531972143),(134,873792345753042990),(136,16174653486),(137,8855446040868396130351),(138,12618090910408166268950),(139,9298240006267967193242),(140,11409768594),(141,481935743771099215),(142,8265123192969410306126),(143,1841990940500246534),(144,213014),(145,1013426478418354370),(146,203417369485362),(147,517972787932479526),(148,6510313552),(149,1396172512689512470),(150,108816532138533191453835302),(151,1058466322848104594),(152,8634058125023820988550),(154,253),(156,16979935386),(157,26391433527334),(158,11611226266),(159,56628070440974),(160,1747451636638908488),(161,19193348118),(162,19193348110),(163,19193315342),(164,5301985302),(168,247603725516224686323537100806),(173,14698496139),(174,12617941162),(175,139104060088490),(178,11409793178),(179,11946664090),(180,132506923581613),(181,873796743799586950),(182,12148097178),(183,7342497225312352008637223834566662),(185,15052993577442018426905),(186,76171182131329593450250374),(187,873797843311214726),(189,56628003291150),(190,62129319567377),(193,48384350765078),(194,128657893621806),(197,18777373906753686220848848906372595718),(198,1080925488522059818),(203,6107144206),(204,3948067152569081397327),(207,891425031278863905493223014470),(211,14161445043),(212,119860794843279),(215,1745010702),(216,927794855458562070),(218,5111761499046967292828344759574615),(219,9002983986654507769990),(224,1008919572671488022),(231,8265123192968470781974),(232,116561924391106),(235,72543592605861715365937174),(242,15089648340169805389834),(247,134702188298408),(248,1855545175393804336),(251,12322906976431257542670),(263,166029410197518),(264,517973337956999210),(266,792727004046802990),(272,8634004031248475471914),(274,70730204155676696490369066),(276,123709622419650),(277,114852565067381536404766771),(292,132505044066449),(298,68725987041360),(300,119310703411353),(306,12081062034),(309,4612203994514123972650),(313,1008919576429928526),(314,3514382),(318,47834259308566),(319,104576695600647841765367834),(337,98967590625448),(346,1823983689890152463),(355,19193782279),(360,940906974040123966614305194044),(362,213857293492234),(368,960673812940915499691307376719),(370,2028456387322359838346022978994186),(372,4594110059563465920458517808717843849694756870),(374,2072817),(379,2028466291749516060052333485318150),(381,30225064149929771279769610),(384,26),(389,12617949360),(391,19194404878),(392,463918595677175822),(402,12617973809),(409,12027664488512367419398),(410,12027736552154121953286),(430,11142914363599129755662),(438,1134986279256711183),(475,1504245711217672206),(499,16174686254),(515,24832065637),(520,1080943082922696719),(533,157235464552465),(535,8634062628074497917066),(551,1540278906820018198),(568,1245207),(573,1558296054712647754),(618,1585329197751697487),(665,131957033337000),(713,1612345298024603689),(731,138554908508340),(773,3449143),(775,3514655),(798,3547423),(800,56078851522574),(803,3186987),(807,68725987016733),(810,3318087),(824,3547447),(827,123323641973908741550309414),(828,3350841),(833,1612345298024710191),(840,1080944184179867760),(848,4612194984015663063088),(852,3514703),(858,3449175),(860,3514711),(865,1139543212648169641),(867,3514715),(875,19193847834),(883,3481959),(884,1360149213027319825),(890,8634058125027579117706),(893,3481963),(916,13577312604388663763017),(952,1630431714076123171),(953,10552240255276281094172),(964,157236270391325),(999,98967590600806),(1003,1135006073687965820),(1011,15637733510),(1045,62128917250127),(1069,7707939638875323974224144726057020),(1106,1085495068646301872),(1131,1360143715536330794),(1139,157236672536590),(1150,123709756661965),(1157,3481903),(1161,14765744323),(1181,130304208887976),(1198,19193348121),(1200,981847947531182163),(1203,1008926173768187931),(1206,1135030266030686301),(1212,3449203),(1225,3416435),(1227,113813010628742),(1239,227),(1243,1139543212648317098),(1276,14020088508102268911676),(1280,120410617782426),(1287,9298212975317508284491),(1303,132506990739625),(1311,269902967976462551764787347462),(1322,16443482301),(1325,19193847822),(1331,170430141235238),(1352,113259361722383),(1387,12685041810),(1392,9298167934925336166493),(1414,9298240006267967594703),(1423,1080977166776803345),(1461,1135039612953428137),(1485,124806650757288),(1495,86447494243329625943932975),(1502,1044958823440687288),(1529,1080983767806246939),(1537,1843223),(1547,9298240005716868702286),(1555,13208386729564038815791),(1560,1139544862251368629),(1593,8855139796093801996316),(1596,702645111263797276),(1611,203417369329699),(1615,1085481319381712967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577961 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x102c3dd82e910cd 0xac190821f04fa 0x115c09886f50032 0x296c0e78065007e) (w 0xf431e80df01ca 0xae0748979080e 0x20ac26a87710175 0x1b4401e863d079e)) (q (w 0x1bec07986a901be 0x37c384804b020e 0x8c376819e8097 0xac180402385aa) (w 0x26bc07680830066 0xae0128135000a 0xdc163808b02dd 0x226c4248a0f09fa))) (q (q (w 0x3b444f886b112a 0x1aa401e863d135e 0x17e08386fb01e6 0x79c0a086470129) (w 0x153435084a30e52 0x31c26a803704d6 0x217c433886310ca 0x1b4401e863d1072)) (q (w 0x3cc35480df0e12 0x20660b8220806f 0x2041e78051112d 0x113c1d4801e80a3) (w 0x296c085810f08f6 0xcc36b840b01ca 0x126458f805102c2 0x1bec02f803704aa)))) (q (q (q (w 0x41c31e86b90d8e 0x26bc076803d01e6 0x1409a802b004a 0xcc0078000803f) (w 0x1b0a000c01f030a 0x57c5cd80090352 0x11c4db855d019e 0x3d40d4859a8013)) (q (w 0x15142a4803507ce 0x11c0888009135e 0x2002c0050002 0x28c024400985da) (w 0x3e1f38b6b0186 0x408880050012 0x160db80f68003 0x2609180e703a1))) (q (q (w 0x219200fc0ad1149 0x219c431886b04d6 0x2b5c05982648057 0x183c2388146806f) (w 0x300c147404981e6 0x8540c3808d049e 0x4a01ec03d0ce2 0x1fc034811902da)) (q (w 0x55c0244013807a 0x4e0098065007b 0x1263ad826b0eb1 0x222028c36d0eba) (w 0x32c1f38035003e 0x26bc00080470042 0x16dc21880ee803f 0x2642e2810d177a))))) (q (q (q (q (w 0xbd401682f301b6 0x14ca010c13501c6 0x5dc2e28009062a 0xa8c0f782710052) (w 0x194010808f00fa 0x23f401c822900b2 0x27c0008c03026a 0x16421580508013)) (q (w 0x3c04081591806 0x24079860f026a 0x7c00081b9013e 0x1f9c5de4009810e) (w 0xbd4179848b00ba 0x2340318007034e 0x4004811902da 0x1e74135879e8013))) (q (q (w 0x4845f981010f4a 0x54c007802b1806 0x40dc809f026a 0x400f80090026) (w 0xc0004009804a 0xd72000c00901f2 0xe083890b1522 0x259c63c84590141)) (q (w 0x11c40ac81cf0242 0x26019814f02aa 0x4a446b857d0821 0x474089809d02f6) (w 0x242c06f872d12da 0x3cc3078baf020e 0x4140818a3e801f 0x9fc23d8c97013a)))) (q (q (q (w 0x1dcc0eb840b0942 0x2ebc007815708e2 0x1f40b380190586 0x14d40dc826502ea) (w 0x183c01983a70076 0x37c39680f30d8e 0x2c3400480e912f2 0x3e00089af026a)) (q (w 0x11c40eb81b50225 0xcc000814d02a6 0x31cc3c481d68027 0x25b4089812901ca) (w 0x11ea00fc0f30c1e 0x1dcc0eb840b0942 0x2ebc00f815708e2 0x15c4cb835f0026))) (q (q (w 0x1b1c004800f000e 0x2c3401980f30c1e 0x4d40dc8001135e 0x52413981b0801f) (w 0x55401984710382 0x4007800302b2 0xa4406940038372 0x7cc0fa80d700fa)) (q (w 0x3e01980af01ca 0x4e208806d0091 0x3e0008003001d 0xd7c068815b085d) (w 0x22542a6853d044a 0x63403d817b111e 0x41c37d800f0102 0x40dc81350006)))))) (q (q (q (q (q (w 0x4e44d781168007 0x7e42d8030801f 0x27e444a84710255 0x2b840048021804e) (w 0x1cb40aa81590062 0xb0c074860b01be 0x9640024009810a 0x842388092800b)) (q (w 0x28042498a55000a 0x1cb4079860f01de 0x4074860b01be 0x4a002c0070586) (w 0x11c401e828f040e 0x1e074860b02ae 0xb4420881970f41 0x2ebc0038ae1003e))) (q (q (w 0x2d414f8009000a 0xb0c042824f0162 0x57408c808d01d6 0x183c09c8165027a) (w 0x3c06f872d01e6 0x512001c0010006 0xa002c059001a 0x83c002400785da)) (q (w 0x41c48580f30c1e 0x71408f8676800b 0x5ec06e80e10346 0x63c28e8059027e) (w 0x542004c1070dce 0xbc06485550086 0x1d82006c17b0422 0x3e3eb88490492)))) (q (q (q (w 0x28bc096854b0455 0x6e415180d90a5a 0x1f404686f10586 0xa3c054824f056a) (w 0xcc07286d714ce 0x3cc307818f0aea 0x1b9c48580df0e5a 0x4e074860b020e)) (q (w 0x182c0c78055051d 0x299a00fc00101d2 0x4b41a28333034a 0x860c786830a3a) (w 0x3a013c27d0065 0x1403d806d0026 0x7c0b180010a6a 0x4e13a80f2801f))) (q (q (w 0x1b442082490eb1 0x1f3c009802b80f6 0x5a40038001001e 0x22007c9af0006) (w 0x242c107800509fa 0x327c0134009820e 0x8427e85a10eb6 0xad408f86f10d3a)) (q (w 0x15400f816304ba 0x182c08386e70aea 0x1ec03b806501d2 0x4e000806d00e6) (w 0x9a42c980bf0019 0x484146828f0152 0x309c09383450046 0x212441e87b309fa))))) (q (q (q (q (w 0x1ec03980131086 0x15d40c7800900ee 0x3a430581070dce 0x296c42940098002) (w 0x3600480f30c1e 0x16640ff893b02b9 0x1d643e783ed0486 0x1ec036802b1082)) (q (w 0x3c0008009001a 0x235a001c003000e 0x1e083890b064a 0x193c0f880c502e5) (w 0x1df4438879d12ba 0x5540ac814f043e 0x225437487590616 0x37c00387c51122))) (q (q (w 0x41c48580f30c1e 0x3a44bc8125005a 0xa40b581350032 0x1f40dc803b049e) (w 0xc016816d0172 0x6e40b640078002 0x42413b8c308013 0x2446b400d82fe)) (q (w 0x26016830b043e 0xfc07d81e502e5 0x257432781f111ce 0x22543be88710f3a) (w 0x243e2887b1122 0x2ac0aa8159029e 0xb4006830b043e 0x242c079860f01be)))) (q (q (q (w 0xc0008007020e 0x260c7813a800f 0x36083890b0415 0x19e414b833501e1) (w 0x11436e86df0caa 0x4bc4318961022a 0x182c35a828f0312 0x39431a86371326)) (q (w 0x1b4429864114b6 0x1c41d380090eb2 0x5ac10f824b0032 0xec1278029006e) (w 0xb4031807d0372 0x14d400182670002 0x374027400f800e 0x66016830a8027))) (q (q (w 0x2e417c401f843e 0x9e10f8023805a 0x6f40e2818905f5 0x242c006820d00b2) (w 0x92c00c400d820e 0x1d6412580228033 0x1f14133800d00da 0xc447802710f6)) (q (w 0x36000800f000e 0x8427e80190eb5 0x1b408f869d0de6 0x15d4009807700f6) (w 0x4fc0208161031e 0x41c37380030012 0x400680e90c16 0xc00f8007001e))))))) (q (q (q (q (w 0x2c000c0250036 0x1e18380008007 0x2004c3030001 0x54000400b8022) (w 0x3e1828000801b 0x2008c7af0001 0x340264013903e 0x207200ac00b0006)) (q (w 0x660008007014e 0x1c24880f900cd 0x6e0008811001e 0xbdc08d84250305) (w 0xf341e3832d05ca 0x6bc0fb83b7021e 0x1ac35480e506ca 0x3cc36386b90c1e))) (q (q (w 0x200fc0130022 0x7dc002402180b6 0x20641e780f30d52 0x1a44408881d0032) (w 0xc0058001104a 0x56400b4005801a 0xc000817d0047 0x20943488091000a)) (q (w 0x34001800b0002 0x640fb8818800b 0x66000881d079e 0x440e801d1225) (w 0x50c16a82e0803b 0x206441581290096 0x1aa400c8075003a 0x20741e780f30c1e)))) (q (q (q (w 0x3fc41486911022 0x40098011000a 0x6600680030016 0x124407c80530045) (w 0x3c00380030002 0x400f8814803b 0x6640c5827c803f 0x1e401980e50656)) (q (w 0x3fc414801f00ea 0x44009801d1032 0x204400280190002 0x3400088250d22) (w 0x5a002c0030016 0x2044032806f012e 0x540018001000a 0x3c18784908007))) (q (q (w 0xc444124005800e 0x6c003c81906ca 0x8441480910066 0x1a005c0011022) (w 0xcc079860f000a 0x84414800b0006 0x241e080011022 0xcc0308065001e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h27 h31 h55 h59 h61 h80 h95 h96 h123 h124 h125
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have good : Claims4 f s2577961 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4057,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1126,Z2064,Z3321⟩,⟨⟨Z336,Z4144,Z336,Z336⟩,(R u82 Z1332 82),(R Z2302 u61 61),Z3595⟩,⟨(R u15 Z622 15),(R u34 (R u1 Z1669 1) 34),Z2513,Z3810⟩,⟨(R u82 Z912 82),Z1900,Z2877,Z3936⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4090,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1185,(R u34 Z2122 34),Z3412⟩,⟨⟨Z402,(R Z4166 u121 121),Z402,Z402⟩,(R u124 (R u96 Z1439 96) 124),Z2339,Z3670⟩,⟨(R Z667 u79 79),Z1746,(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),Z2932,Z3957⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4108 u115 115),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u96 Z1223 96),Z2172,Z3489⟩,⟨Z459,(R (R Z1499 u95 95) u125 125),Z2368,Z3735⟩,⟨(R (R u15 Z746 15) u16 16),(R u34 Z1800 34),Z2736,Z3886⟩,⟨Z1037,(R (R Z2010 u111 111) u119 119),(R u124 (R u123 Z3106 123) 124),Z4000⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4126,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1267,(R Z2244 u60 60),Z3543⟩,⟨(R u27 (R u15 Z529 15) 27),Z1536,(R u63 (R u15 Z2401 15) 63),Z3784⟩,⟨(R u18 (R u1 Z836 1) 18),Z1854,Z2783,Z3917⟩,⟨Z1071,Z2039,Z3220,(R Z4023 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4061,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1151 u31 31) u55 55),Z2074,Z3328⟩,⟨⟨(R Z348 u79 79),(R Z4148 u121 121),(R Z348 u79 79),(R Z348 u79 79)⟩,(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3620⟩,⟨(R u15 Z630 15),(R u98 (R u65 Z1695 65) 98),(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨(R u27 Z922 27),(R u34 Z1906 34),(R Z2883 u55 55),Z3942⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4094,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1192,(R u34 Z2132 34),Z3445⟩,⟨(R u1 Z423 1),Z1455,Z2344,Z3686⟩,⟨(R Z693 u16 16),Z1754,(R Z2673 u60 60),Z3866⟩,⟨(R u82 Z997 82),Z1962,(R (R Z2938 u59 59) u61 61),Z3982⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4113,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1227,(R Z2191 u59 59),Z3496⟩,⟨(R Z483 u2 2),Z1508,Z2374,Z3741⟩,⟨(R (R u15 Z750 15) u31 31),(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125),Z3900⟩,⟨Z1044,Z2015,Z3188,Z4007⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z4130 u121 121),(R u15 Z305 15),(R u15 Z305 15)⟩,(R u18 Z1290 18),(R u124 Z2266 124),Z3574⟩,⟨(R (R (R Z561 u79 79) u91 91) u107 107),(R u96 Z1541 96),(R Z2457 u16 16),Z3791⟩,⟨(R u82 (R u65 Z862 65) 82),Z1868,Z2794,Z3922⟩,⟨(R u18 Z1081 18),Z2045,(R (R Z3224 u125 125) u128 128),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4080,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1158,Z2083,Z3339⟩,⟨⟨(R Z375 u16 16),(R Z4154 u115 115),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1394,(R (R Z2328 u111 111) u125 125),Z3637⟩,⟨(R u15 Z634 15),(R u98 Z1732 98),(R u98 (R u82 Z2583 82) 98),Z3832⟩,⟨(R u27 Z937 27),(R u34 Z1917 34),Z2901,Z3949⟩⟩,⟨⟨⟨Z159,(R Z4098 u121 121),Z159,Z159⟩,Z1211,(R u98 Z2151 98),Z3458⟩,⟨(R u65 Z440 65),(R (R Z1471 u31 31) u61 61),Z2356,Z3716⟩,⟨(R u80 Z700 80),Z1766,(R u124 Z2693 124),Z3875⟩,⟨(R u82 Z1007 82),Z1980,(R u124 Z3003 124),Z3992⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4117 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u27 Z1236 27),Z2223,Z3524⟩,⟨(R Z507 u66 66),(R Z1521 u32 32),(R u63 Z2385 63),Z3758⟩,⟨(R u80 Z818 80),(R u98 Z1827 98),Z2757,(R Z3907 u107 107)⟩,⟨Z1052,Z2020,Z3192,(R Z4011 u121 121)⟩⟩,⟨⟨⟨Z310,(R Z4135 u115 115),Z310,Z310⟩,(R u82 Z1316 82),(R Z2271 u107 107),Z3579⟩,⟨Z575,(R u96 Z1643 96),Z2472,Z3799⟩,⟨(R u18 (R Z900 u2 2) 18),Z1877,Z2804,Z3928⟩,⟨Z1100,Z2053,(R u63 Z3235 63),(R Z4031 u121 121)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4084,Z88,Z88⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2111 u107 107) u121 121),Z3366⟩,⟨⟨(R u80 Z387 80),(R Z4159 u121 121),(R u80 Z387 80),(R u80 Z387 80)⟩,(R u96 Z1432 96),Z2332,Z3644⟩,⟨Z663,(R u98 Z1739 98),Z2610,Z3839⟩,⟨(R (R Z967 u91 91) u115 115),(R u98 Z1932 98),(R (R Z2909 u119 119) u128 128),Z3953⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4104,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u96 Z1216 96),(R u98 Z2158 98),Z3464⟩,⟨(R u65 Z449 65),Z1490,Z2361,Z3722⟩,⟨(R u80 Z712 80),(R (R Z1793 u107 107) u115 115),(R (R Z2721 u55 55) u61 61),Z3882⟩,⟨Z1023,Z1988,(R u124 (R u123 Z3099 123) 124),(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4121 u107 107) u121 121),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u27 Z1247 27),Z2230,Z3538⟩,⟨(R u15 Z519 15),(R u96 Z1530 96),(R u63 Z2394 63),Z3764⟩,⟨(R u96 (R u80 Z823 80) 96),(R u98 Z1839 98),Z2778,(R Z3912 u115 115)⟩,⟨Z1064,Z2027,(R Z3199 u61 61),Z4018⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4140,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u82 Z1325 82),Z2294,Z3587⟩,⟨Z618,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2482 u111 111) u128 128),Z3805⟩,⟨(R u82 Z906 82),Z1892,Z2871,Z3932⟩,⟨(R u82 Z1109 82),Z2057,(R u63 Z3272 63),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4058,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1129,Z2065,Z3323⟩,⟨⟨Z342,Z4145,Z342,Z342⟩,Z1337,Z2307,Z3596⟩,⟨Z625,(R u98 (R u65 Z1689 65) 98),(R (R Z2538 u115 115) u121 121),Z3813⟩,⟨(R u82 Z914 82),Z1901,(R Z2880 u55 55),(R Z3937 u121 121)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4091 u115 115),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1186,(R u34 Z2125 34),Z3417⟩,⟨Z406,(R u124 Z1440 124),Z2341,Z3680⟩,⟨(R Z668 u79 79),Z1751,Z2647,Z3849⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),(R (R Z2933 u59 59) u61 61),(R Z3958 u121 121)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4109,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1224,Z2174,Z3491⟩,⟨Z460,Z1500,Z2369,Z3737⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125),Z3895⟩,⟨Z1038,Z2011,(R u124 Z3111 124),Z4003⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4127 u115 115),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1283 u91 91) u121 121),(R u124 Z2261 124),Z3545⟩,⟨(R u15 Z530 15),(R u96 Z1538 96),(R u63 (R u15 Z2402 15) 63),Z3786⟩,⟨(R u18 (R u1 Z838 1) 18),Z1860,Z2787,Z3918⟩,⟨Z1072,Z2040,Z3221,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4062 u121 121),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1153 u31 31) u55 55),Z2076,Z3333⟩,⟨⟨(R Z350 u79 79),Z4151,(R Z350 u79 79),(R Z350 u79 79)⟩,(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3632⟩,⟨(R u15 Z631 15),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2560 18) 34),Z3827⟩,⟨(R u27 Z926 27),(R u34 Z1910 34),(R Z2884 u55 55),Z3943⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4095,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1198,(R u34 Z2134 34),Z3452⟩,⟨(R u1 Z424 1),Z1464,Z2345,Z3688⟩,⟨(R Z694 u16 16),Z1763,(R u124 Z2690 124),Z3868⟩,⟨(R u82 Z998 82),Z1965,Z2965,Z3985⟩⟩,⟨⟨⟨Z218,(R Z4114 u107 107),Z218,Z218⟩,(R u96 Z1228 96),(R Z2193 u59 59),Z3505⟩,⟨Z486,Z1509,Z2375,Z3745⟩,⟨(R u80 Z814 80),(R u34 Z1813 34),Z2753,Z3902⟩,⟨Z1046,Z2016,Z3189,Z4008⟩⟩,⟨⟨⟨Z307,Z4132,Z307,Z307⟩,(R u18 Z1297 18),Z2267,Z3575⟩,⟨(R (R (R Z563 u79 79) u91 91) u107 107),(R u96 Z1542 96),(R Z2458 u16 16),Z3792⟩,⟨(R u82 (R u65 Z864 65) 82),Z1872,Z2799,Z3924⟩,⟨(R u18 Z1083 18),Z2046,(R (R Z3225 u125 125) u128 128),(R Z4028 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4081 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1167,Z2086,Z3341⟩,⟨⟨(R Z377 u16 16),(R (R Z4155 u115 115) u121 121),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u27 Z1397 27),Z2329,Z3639⟩,⟨Z643,(R u98 Z1735 98),(R u98 (R u82 Z2586 82) 98),Z3833⟩,⟨Z940,(R u34 Z1918 34),Z2904,(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4101,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1212,(R u98 Z2152 98),Z3460⟩,⟨(R u65 Z441 65),(R (R Z1473 u31 31) u61 61),Z2357,Z3718⟩,⟨(R u80 Z701 80),Z1768,(R Z2696 u115 115),Z3878⟩,⟨(R u82 Z1008 82),(R Z1982 u55 55),(R u124 Z3004 124),Z3993⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4118 u107 107) u115 115),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u27 Z1239 27),Z2224,Z3525⟩,⟨(R Z511 u66 66),(R u96 Z1527 96),(R u63 Z2388 63),Z3759⟩,⟨(R u96 (R u80 Z819 80) 96),(R u98 Z1828 98),Z2761,Z3908⟩,⟨Z1053,Z2021,Z3194,(R Z4012 u121 121)⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4136,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u82 Z1319 82),Z2276,Z3581⟩,⟨(R Z588 u16 16),(R u96 (R u80 Z1644 80) 96),(R u80 Z2474 80),Z3800⟩,⟨(R u82 Z901 82),Z1880,Z2805,(R Z3929 u107 107)⟩,⟨(R u82 Z1103 82),Z2054,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4085,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2114 u107 107) u121 121),Z3385⟩,⟨⟨(R u80 Z388 80),Z4161,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u124 (R u96 Z1433 96) 124),Z2333,Z3649⟩,⟨Z664,(R u98 Z1740 98),(R (R Z2615 u55 55) u59 59),Z3840⟩,⟨Z970,(R u98 Z1936 98),(R (R Z2910 u119 119) u128 128),Z3954⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4105,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u96 Z1217 96),(R u98 Z2160 98),Z3465⟩,⟨(R u65 Z450 65),(R (R Z1495 u95 95) u125 125),Z2363,Z3724⟩,⟨Z722,(R Z1795 u115 115),(R (R Z2722 u55 55) u61 61),Z3883⟩,⟨Z1025,(R (R Z2005 u111 111) u119 119),(R u124 (R u123 Z3100 123) 124),Z3997⟩⟩,⟨⟨⟨Z249,(R Z4123 u107 107),Z249,Z249⟩,(R u27 Z1248 27),Z2232,Z3539⟩,⟨(R u27 Z522 27),Z1532,(R u63 Z2396 63),Z3765⟩,⟨(R u80 (R Z825 u79 79) 80),(R u98 Z1841 98),Z2779,Z3913⟩,⟨Z1065,Z2028,(R Z3200 u61 61),Z4020⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z4141 u115 115),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u82 Z1328 82),(R Z2297 u61 61),Z3591⟩,⟨(R u15 Z619 15),(R u34 (R u1 Z1663 1) 34),Z2488,Z3806⟩,⟨(R u82 Z907 82),Z1893,Z2872,Z3933⟩,⟨(R u82 Z1113 82),Z2059,Z3317,(R Z4054 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4059 u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1135,Z2067,Z3325⟩,⟨⟨Z345,Z4146,Z345,Z345⟩,(R u27 Z1343 27),Z2311,Z3601⟩,⟨Z627,(R u98 (R u65 Z1692 65) 98),Z2541,Z3817⟩,⟨(R u82 (R Z916 u66 66) 82),Z1903,(R Z2881 u55 55),Z3939⟩⟩,⟨⟨⟨Z113,(R Z4092 u115 115),Z113,Z113⟩,Z1188,(R u34 Z2128 34),Z3420⟩,⟨(R u1 Z420 1),Z1447,Z2342,Z3682⟩,⟨Z671,Z1752,Z2653,Z3854⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),(R (R Z2934 u59 59) u61 61),Z3960⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4110,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u96 Z1225 96),Z2179,Z3493⟩,⟨Z471,Z1506,Z2370,Z3738⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125),Z3896⟩,⟨Z1039,Z2013,(R (R u124 Z3123 124) u128 128),(R Z4005 u115 115)⟩⟩,⟨⟨⟨Z300,Z4128,Z300,Z300⟩,(R (R Z1285 u91 91) u121 121),Z2262,Z3560⟩,⟨(R u27 (R u15 Z531 15) 27),(R u96 Z1539 96),Z2435,Z3787⟩,⟨(R u18 (R u1 Z840 1) 18),Z1866,Z2788,Z3920⟩,⟨Z1074,Z2042,Z3222,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4064,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1154 u31 31) u55 55),Z2077,Z3335⟩,⟨⟨(R Z351 u79 79),Z4152,(R Z351 u79 79),(R Z351 u79 79)⟩,(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3633⟩,⟨(R u15 Z632 15),(R u98 Z1730 98),(R u34 (R u18 Z2561 18) 34),Z3829⟩,⟨(R u27 Z934 27),(R u34 Z1911 34),Z2897,Z3945⟩⟩,⟨⟨⟨Z139,Z4096,Z139,Z139⟩,(R Z1208 u32 32),(R u98 Z2145 98),Z3454⟩,⟨(R u1 Z426 1),(R (R Z1469 u31 31) u61 61),Z2349,Z3703⟩,⟨(R Z695 u16 16),Z1764,(R u124 Z2691 124),Z3873⟩,⟨(R u82 Z999 82),Z1971,Z2972,Z3986⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4115 u107 107),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1231,(R Z2195 u59 59),Z3517⟩,⟨Z491,Z1510,Z2377,Z3749⟩,⟨(R u96 (R u80 Z815 80) 96),(R u34 Z1815 34),Z2755,Z3905⟩,⟨Z1048,Z2017,Z3190,Z4009⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4133,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u18 Z1299 18),(R u124 Z2268 124),Z3577⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),Z1546,(R Z2459 u16 16),Z3793⟩,⟨(R u82 (R u65 Z866 65) 82),Z1874,Z2800,Z3926⟩,⟨(R u18 Z1087 18),Z2047,(R (R Z3226 u125 125) u128 128),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4082 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1176 u95 95),Z2089,Z3343⟩,⟨⟨(R Z378 u16 16),(R Z4157 u115 115),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u27 Z1402 27),Z2330,Z3641⟩,⟨Z653,(R u98 Z1736 98),(R u98 (R u82 Z2587 82) 98),Z3835⟩,⟨Z949,(R u34 Z1922 34),(R (R Z2906 u119 119) u128 128),Z3951⟩⟩,⟨⟨⟨Z187,Z4102,Z187,Z187⟩,(R u96 Z1213 96),(R u98 Z2154 98),Z3462⟩,⟨(R u65 Z446 65),Z1478,Z2358,Z3719⟩,⟨Z707,Z1769,Z2700,Z3880⟩,⟨(R u82 Z1009 82),(R Z1983 u55 55),(R u124 Z3007 124),Z3994⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4119 u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1242,Z2227,Z3534⟩,⟨(R u27 Z515 27),(R u96 Z1528 96),(R u63 Z2390 63),Z3762⟩,⟨(R u96 (R u80 Z820 80) 96),(R u98 Z1836 98),Z2762,Z3909⟩,⟨Z1058,Z2025,Z3197,Z4015⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4137,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u82 Z1322 82),Z2283,Z3582⟩,⟨(R u80 Z603 80),(R u96 (R u80 Z1646 80) 96),(R u80 Z2476 80),Z3801⟩,⟨(R u82 Z902 82),Z1881,Z2859,Z3930⟩,⟨(R u82 Z1107 82),Z2055,(R u63 Z3266 63),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4086,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1181 u95 95) u119 119),Z2117,Z3395⟩,⟨⟨(R u80 Z396 80),(R Z4162 u121 121),(R u80 Z396 80),(R u80 Z396 80)⟩,(R u96 Z1437 96),Z2336,Z3651⟩,⟨(R Z665 u79 79),(R u98 Z1742 98),(R (R Z2616 u55 55) u59 59),Z3841⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),Z2921,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4106,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1218,(R u98 Z2161 98),Z3467⟩,⟨(R u65 Z452 65),(R (R Z1496 u95 95) u125 125),Z2365,Z3729⟩,⟨(R u15 Z735 15),(R (R Z1796 u107 107) u115 115),(R (R Z2724 u55 55) u61 61),Z3884⟩,⟨Z1027,(R (R Z2008 u111 111) u119 119),(R u124 (R u123 Z3101 123) 124),Z3998⟩⟩,⟨⟨⟨Z261,Z4124,Z261,Z261⟩,(R u27 Z1251 27),Z2236,Z3540⟩,⟨(R u27 (R u15 Z524 15) 27),Z1533,(R u63 (R u15 Z2398 15) 63),Z3773⟩,⟨Z830,Z1850,Z2781,Z3914⟩,⟨Z1069,Z2030,(R Z3201 u61 61),Z4021⟩⟩,⟨⟨⟨Z323,(R Z4142 u115 115),Z323,Z323⟩,(R u82 Z1329 82),(R Z2299 u61 61),Z3593⟩,⟨(R u15 Z620 15),(R u34 (R u1 Z1666 1) 34),Z2499,Z3808⟩,⟨(R u82 Z909 82),Z1894,Z2875,(R Z3934 u115 115)⟩,⟨(R u82 Z1115 82),Z2060,Z3318,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1141,Z2070,Z3327⟩,⟨⟨(R Z347 u79 79),(R Z4147 u121 121),(R Z347 u79 79),(R Z347 u79 79)⟩,(R u27 Z1355 27),Z2320,Z3613⟩,⟨Z628,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨Z917,Z1905,(R Z2882 u55 55),Z3941⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4093,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1189,(R u34 Z2131 34),Z3437⟩,⟨(R u1 Z421 1),Z1453,Z2343,Z3684⟩,⟨Z677,Z1753,Z2654,Z3861⟩,⟨(R u18 Z986 18),Z1958,(R (R Z2935 u59 59) u61 61),Z3981⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4111 u121 121),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1226 96),Z2185,Z3495⟩,⟨Z472,Z1507,Z2371,Z3739⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125),Z3899⟩,⟨Z1043,Z2014,Z3177,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4129,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1288,(R u124 Z2265 124),Z3572⟩,⟨(R u27 Z532 27),(R u96 Z1540 96),Z2446,Z3789⟩,⟨(R u82 (R u65 Z859 65) 82),Z1867,Z2793,Z3921⟩,⟨(R u18 Z1077 18),Z2043,Z3223,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4079,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1155 u31 31) u55 55),Z2080,Z3337⟩,⟨⟨Z353,(R Z4153 u115 115),Z353,Z353⟩,(R (R (R u27 Z1367 27) u31 31) u59 59),(R Z2327 u125 125),Z3635⟩,⟨(R u15 Z633 15),(R u98 Z1731 98),(R u98 (R u82 Z2577 82) 98),Z3830⟩,⟨(R u27 Z935 27),(R u34 Z1916 34),Z2898,Z3948⟩⟩,⟨⟨⟨Z146,(R Z4097 u121 121),Z146,Z146⟩,(R u96 Z1210 96),(R u98 Z2148 98),Z3456⟩,⟨(R u65 Z437 65),(R (R Z1470 u31 31) u61 61),Z2354,Z3706⟩,⟨(R Z697 u16 16),Z1765,Z2692,Z3874⟩,⟨(R u82 Z1000 82),(R Z1979 u55 55),(R Z2991 u60 60),Z3990⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4116 u107 107),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1235,(R Z2196 u59 59),Z3521⟩,⟨(R Z506 u66 66),Z1520,Z2381,Z3756⟩,⟨(R u96 (R u80 Z817 80) 96),(R u98 Z1826 98),Z2756,Z3906⟩,⟨Z1051,Z2019,Z3191,Z4010⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4134,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u18 Z1303 18),(R u124 Z2269 124),Z3578⟩,⟨Z565,Z1551,(R Z2460 u16 16),Z3794⟩,⟨(R u18 Z894 18),Z1875,Z2802,Z3927⟩,⟨(R u18 Z1089 18),Z2051,(R (R Z3227 u125 125) u128 128),Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4083,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1177 u95 95) u119 119),Z2097,Z3351⟩,⟨⟨(R u80 Z381 80),Z4158,(R u80 Z381 80),(R u80 Z381 80)⟩,(R (R Z1420 u32 32) u60 60),Z2331,Z3642⟩,⟨Z654,(R u98 Z1737 98),Z2597,Z3837⟩,⟨(R (R Z965 u91 91) u115 115),(R u34 Z1924 34),(R (R Z2907 u119 119) u128 128),Z3952⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4103 u107 107),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1215,(R u98 Z2157 98),Z3463⟩,⟨(R u65 Z447 65),Z1481,Z2359,Z3721⟩,⟨(R u80 Z709 80),Z1779,Z2719,Z3881⟩,⟨(R u82 Z1012 82),(R Z1984 u55 55),(R Z3016 u121 121),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4120 u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1245,Z2228,Z3536⟩,⟨(R u27 (R u15 Z518 15) 27),(R u96 Z1529 96),(R u63 (R u15 Z2392 15) 63),Z3763⟩,⟨(R u96 (R u80 Z822 80) 96),(R u98 Z1837 98),Z2768,Z3911⟩,⟨Z1063,Z2026,(R Z3198 u61 61),Z4016⟩⟩,⟨⟨⟨(R u15 Z317 15),(R Z4138 u121 121),(R u15 Z317 15),(R u15 Z317 15)⟩,(R u82 Z1323 82),Z2285,Z3585⟩,⟨Z615,(R u96 (R u80 Z1649 80) 96),(R u80 Z2479 80),Z3803⟩,⟨(R u82 Z903 82),Z1886,Z2870,Z3931⟩,⟨(R u82 Z1108 82),Z2056,(R u63 Z3267 63),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4089,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1182,(R u34 Z2119 34),Z3397⟩,⟨⟨(R u80 Z399 80),Z4164,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u124 (R u96 Z1438 96) 124),Z2338,Z3661⟩,⟨(R Z666 u79 79),(R u98 (R Z1745 u66 66) 98),(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨(R u18 Z974 18),(R u98 Z1938 98),Z2922,Z3956⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4107,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1222 96),Z2166,Z3488⟩,⟨Z455,(R (R Z1497 u95 95) u125 125),Z2367,Z3733⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1799,(R (R Z2726 u55 55) u61 61),Z3885⟩,⟨Z1032,(R (R Z2009 u111 111) u119 119),(R u124 (R u123 Z3105 123) 124),Z3999⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4125,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1260,Z2241,Z3542⟩,⟨(R u15 Z525 15),Z1535,(R u63 Z2399 63),Z3774⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z2782,(R Z3915 u121 121)⟩,⟨Z1070,Z2031,(R Z3202 u61 61),Z4022⟩⟩,⟨⟨⟨Z332,Z4143,Z332,Z332⟩,(R u82 Z1331 82),(R Z2300 u61 61),Z3594⟩,⟨(R u15 Z621 15),(R u34 (R u1 Z1668 1) 34),Z2511,Z3809⟩,⟨(R u82 Z910 82),Z1898,Z2876,Z3935⟩,⟨(R u82 Z1120 82),Z2063,Z3319,Z4056⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
