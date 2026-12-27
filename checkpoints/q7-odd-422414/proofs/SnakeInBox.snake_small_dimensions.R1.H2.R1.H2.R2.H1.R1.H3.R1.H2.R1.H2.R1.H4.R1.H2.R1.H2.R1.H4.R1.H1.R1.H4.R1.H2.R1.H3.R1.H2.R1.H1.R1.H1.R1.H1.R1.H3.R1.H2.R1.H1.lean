import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2514915 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4094009387) (lf 62127843434513) (lf 3391835)) (node (lf 96216999387275) (lf 8855234388183685070992) (lf 991321) (lf 113260167282716)) (node (lf 47832446984211) (lf 136902151184565) (lf 1639371844329504812) (lf 47832446984211)) (node (lf 4362346525) (lf 127008023060679) (lf 3547567) (lf 4362346525))) (node (node (lf 13355835527) (lf 26941189349415) (lf 5704933395) (lf 3391851)) (node (lf 7600770206283894702214) (lf 4094074931) (lf 14832795804) (lf 105564793733166)) (node (lf 10330573028833030750228) (lf 1548349) (lf 132506990739632) (lf 10330573028833030750228)) (node (lf 1482925) (lf 14564270279) (lf 3195173) (lf 1482925))) (node (node (lf 10403045515) (lf 96768768655502) (lf 14295916693) (lf 3506547)) (node (lf 3422740499) (lf 31339772796967) (lf 15571148966) (lf 126456722931776)) (node (lf 1286173) (lf 1581121) (lf 16443408564) (lf 1286173)) (node (lf 127005875364007) (lf 5436448843) (lf 3408183) (lf 127005875364007))) (node (node (lf 918828891648401546) (lf 97318524526737) (lf 119311441649815) (lf 3506559)) (node (lf 10182981059645553156114) (lf 35737953558581) (lf 136904835915977) (lf 1966192)) (node (lf 87971601760398) (lf 178126521466952) (lf 1056889) (lf 87971601760398)) (node (lf 12416589993) (lf 44535523106831) (lf 3342661) (lf 12416589993)))) (node (node (node (lf 9799024774) (lf 7315365933) (lf 132505178595533) (lf 3440993)) (node (lf 113809185431687) (lf 1466419) (lf 136354006204616) (lf 136349911810076)) (node (lf 100615985488019) (lf 1116994424628740264) (lf 15906472108) (lf 100615985488019)) (node (lf 4362346513) (lf 127008023044231) (lf 3277077) (lf 4362346513))) (node (node (lf 1140924423) (lf 11142112670088899674150) (lf 118211795902611) (lf 3539307)) (node (lf 1187857) (lf 12416622771) (lf 1585317652275527712) (lf 131953073193006)) (node (lf 2080612379) (lf 12953559197) (lf 7852417075) (lf 2080612379)) (node (lf 56628003282983) (lf 15638077641) (lf 3326245) (lf 56628003282983))) (node (node (lf 13624369291) (lf 35737416622121) (lf 16443482325) (lf 3375481)) (node (lf 12013707411) (lf 11437260579666835849238) (lf 1908841) (lf 117661569302606)) (node (lf 8117414157133615939724) (lf 96718788228421268288241712) (lf 13872528070710125068344) (lf 8117414157133615939724)) (node (lf 1035923583082487942) (lf 14027432139) (lf 3522871) (lf 1035923583082487942))) (node (node (lf 43431850270731) (lf 132503030849705) (lf 118761685827734) (lf 95667175669776)) (node (lf 98966516703378) (lf 4362543159) (lf 136904835670185) (lf 98966516703378)) (node (lf 18144022470673) (lf 14228750536) (lf 1056833) (lf 18144022470673)) (node (lf 15637749897) (lf 1504245711217672206) (lf 3359055) (lf 15637749897)))) (node (node (node (lf 1543626759) (lf 15906218155) (lf 132505178595473) (lf 3539297)) (node (lf 96217938911371) (lf 1378131176279400466) (lf 190221686292506) (lf 105563719991326)) (node (lf 118208171532423) (lf 1548467) (lf 13577380161132188991568) (lf 118208171532423)) (node (lf 106113677893777) (lf 5436416071) (lf 3522841) (lf 106113677893777))) (node (node (lf 1812062219) (lf 11142112669538808283150) (lf 14363025554) (lf 3285391)) (node (lf 114910844559501) (lf 12685090997) (lf 843875) (lf 113261912113206)) (node (lf 87421711769747) (lf 106115557073053) (lf 203416228479026) (lf 87421711769747)) (node (lf 56628003266567) (lf 630859) (lf 3440943) (lf 56628003266567))) (node (node (lf 95117487743115) (lf 62125695688721) (lf 1761367) (lf 3187075)) (node (lf 14161207443) (lf 101717107859607) (lf 66527500754985) (lf 1687630)) (node (lf 10551816850933027127318) (lf 106115557171361) (lf 136905574121688) (lf 10551816850933027127318)) (node (lf 3825541159) (lf 14832771277) (lf 3440961) (lf 3825541159))) (node (node (lf 43433863553039) (lf 106114751766673) (lf 5973401673) (lf 117657408552976)) (node (lf 1237015) (lf 4362543157) (lf 1117024664621220008) (lf 1237015)) (node (lf 270367) (lf 56630151012359) (lf 3227907) (lf 270367)) (node (lf 1342097980676988938) (lf 114363102478478) (lf 3490127) (lf 1342097980676988938)))) (node (node (node (lf 4764917767) (lf 15906349229) (lf 1080978823225868432) (lf 3178857)) (node (lf 113810124955783) (lf 12282388627) (lf 761941) (lf 131951999451166)) (node (lf 963857191810515078) (lf 1466539) (lf 132507057856721) (lf 963857191810515078)) (node (lf 105563922071696) (lf 5436416009) (lf 3473695) (lf 105563922071696))) (node (node (lf 5033385995) (lf 96218744414351) (lf 7852433429) (lf 3506545)) (node (lf 1204243) (lf 16443220149) (lf 1612345848116068390) (lf 136351656640566)) (node (lf 10537361547) (lf 4362592287) (lf 1675405039931916340) (lf 10537361547)) (node (lf 127005338443943) (lf 13826097355) (lf 3244337) (lf 127005338443943))) (node (node (lf 112711552835723) (lf 62126769446953) (lf 1540279456911376406) (lf 3383707)) (node (lf 7748434236364146507923) (lf 101167352135830) (lf 13282196226605859799080) (lf 131956831289446)) (node (lf 88521357615247) (lf 106115490054320) (lf 136904768684216) (lf 88521357615247)) (node (lf 11879653543) (lf 14832738445) (lf 3547567) (lf 11879653543))) (node (node (lf 43432789794823) (lf 132504104607913) (lf 8120901717) (lf 1179664)) (node (lf 5838725143) (lf 136901614297269) (lf 199018852991018) (lf 5838725143)) (node (lf 2214830097) (lf 12027736550504451858438) (lf 3350935) (lf 2214830097)) (node (lf 11745452171) (lf 5436465229) (lf 3473751) (lf 11745452171))))) (node (node (node (node (lf 1138823) (lf 7315234859) (lf 7583965261) (lf 3490139)) (node (lf 113809185431691) (lf 8855301943827497320592) (lf 136903762043093) (lf 117658213859356)) (node (lf 30238650327047) (lf 136902151184553) (lf 132507057627309) (lf 30238650327047)) (node (lf 4362346513) (lf 127008023109831) (lf 3383707) (lf 4362346513))) (node (node (lf 11208417415) (lf 26941189349391) (lf 712787) (lf 3441003)) (node (lf 7600842263877932630150) (lf 7852171315) (lf 14832730268) (lf 113261375242286)) (node (lf 10330573028833030750216) (lf 1423171020843745308) (lf 132506990543024) (lf 10330573028833030750216)) (node (lf 12081004712) (lf 15638012103) (lf 3227941) (lf 12081004712))) (node (node (lf 11476787339) (lf 96218677297294) (lf 14832836821) (lf 3277173)) (node (lf 5570224147) (lf 11437260579666835947558) (lf 127558852591782) (lf 131954281152576)) (node (lf 6936696433977169445004) (lf 35738222010417) (lf 2039929) (lf 6936696433977169445004)) (node (lf 127005338427527) (lf 6241755211) (lf 3424567) (lf 127005338427527))) (node (node (lf 1171471) (lf 132503030849709) (lf 118211661586583) (lf 3539327)) (node (lf 99516339626131) (lf 3825655861) (lf 136904835915945) (lf 2031736)) (node (lf 87421510402190) (lf 1679561) (lf 8658034753) (lf 87421510402190)) (node (lf 15637815465) (lf 1504246261309063238) (lf 3162439) (lf 15637815465)))) (node (node (node (lf 1105927) (lf 11879686315) (lf 114912858316945) (lf 3473761)) (node (lf 96217938927759) (lf 3691421747) (lf 6241804315) (lf 1277980)) (node (lf 118208171532435) (lf 1116998273120780456) (lf 1974385) (lf 118208171532435)) (node (lf 88521357631633) (lf 963883583378350214) (lf 3375385) (lf 88521357631633))) (node (node (lf 4899086345) (lf 11142049619144025096206) (lf 14363033811) (lf 3178861)) (node (lf 88520417992845) (lf 12685058227) (lf 1585337443753328672) (lf 136351119769646)) (node (lf 1946378259) (lf 12685058205) (lf 203417436569682) (lf 1946378259)) (node (lf 56628540153895) (lf 15638143177) (lf 3162411) (lf 56628540153895))) (node (node (lf 13624500363) (lf 26941189333009) (lf 14832803989) (lf 3424633)) (node (lf 14161191059) (lf 11437260579116744491030) (lf 66528037642343) (lf 126457662455886)) (node (lf 8117414155484147122316) (lf 96718788228421268288241696) (lf 13872528070709319761976) (lf 8117414155484147122316)) (node (lf 1035927981128999046) (lf 14832738507) (lf 3277117) (lf 1035927981128999046))) (node (node (lf 25839664226311) (lf 106114751783057) (lf 118211594469526) (lf 100065222246416)) (node (lf 116558702747794) (lf 66524816023607) (lf 1117024664621465800) (lf 116558702747794)) (node (lf 35736342749213) (lf 1630279) (lf 3162371) (lf 35736342749213)) (node (lf 1400875) (lf 114912858300615) (lf 3408207) (lf 1400875)))) (node (node (node (lf 2617368583) (lf 12685025453) (lf 132505178579089) (lf 3424615)) (node (lf 113810124955787) (lf 12282405043) (lf 190221686226970) (lf 113260301500446)) (node (lf 118209782210711) (lf 1548459) (lf 13577380161132188991536) (lf 118209782210711)) (node (lf 88521290514576) (lf 5973286983) (lf 3359007) (lf 88521290514576))) (node (node (lf 2885804043) (lf 97318524510375) (lf 7852433491) (lf 3375473)) (node (lf 114910844690577) (lf 12416622741) (lf 1892455) (lf 117659958689846)) (node (lf 87421711769739) (lf 864795044384964764) (lf 2007157) (lf 87421711769739)) (node (lf 56628540137479) (lf 647243) (lf 3457327) (lf 56628540137479))) (node (node (lf 112709673787531) (lf 35737416605713) (lf 48934106488855) (lf 3219847)) (node (lf 12013756563) (lf 100617327796375) (lf 57731273269289) (lf 131955757547606)) (node (lf 10551816850933027127310) (lf 106115557105825) (lf 136905574121656) (lf 10551816850933027127310)) (node (lf 3825606697) (lf 15906513101) (lf 3473729) (lf 3825606697))) (node (node (lf 25840603750411) (lf 132504104607917) (lf 8120901719) (lf 126453501706256)) (node (lf 3691175955) (lf 4362543145) (lf 7315677227) (lf 3691175955)) (node (lf 35736342749201) (lf 56630687883271) (lf 3260675) (lf 35736342749201)) (node (lf 11745468587) (lf 114363102445710) (lf 3359063) (lf 11745468587)))) (node (node (node (lf 13355786375) (lf 15906218125) (lf 1728595) (lf 3211625)) (node (lf 113811198697607) (lf 100067639189650) (lf 761933) (lf 136350046027806)) (node (lf 963870386419851410) (lf 1466523) (lf 132507057856689) (lf 963870386419851410)) (node (lf 160532187676712) (lf 7047159881) (lf 3490079) (lf 160532187676712))) (node (node (lf 9597722763) (lf 792729753094504590) (lf 14564368595) (lf 3539313)) (node (lf 1812111379) (lf 16443154581) (lf 1612345298024710182) (lf 1490998)) (node (lf 10671579283) (lf 4228309039) (lf 136905641074869) (lf 10671579283)) (node (lf 100616656707719) (lf 13691871370) (lf 3162419) (lf 100616656707719))) (node (node (lf 95118293082253) (lf 62126769446929) (lf 1540278906820018198) (lf 3408255)) (node (lf 1220629) (lf 101167352037526) (lf 136905372803303) (lf 136354877866086)) (node (lf 88521357582479) (lf 106115490054304) (lf 1056831) (lf 88521357582479)) (node (lf 12416524455) (lf 15906480269) (lf 3178821) (lf 12416524455))) (node (node (lf 43433863667727) (lf 132503030800529) (lf 729173) (lf 86871887822876)) (node (lf 5838921751) (lf 106115288719529) (lf 199018181902378) (lf 5838921751)) (node (lf 270365) (lf 118211393167559) (lf 3449251) (lf 270365)) (node (lf 95669055742090) (lf 5436465225) (lf 3490135) (lf 95669055742090))))) (node (node (node (node (lf 1204359) (lf 4094042157) (lf 7583965257) (lf 3318163)) (node (lf 87420906365063) (lf 8855301943827497287824) (lf 136903762043081) (lf 126454307012636)) (node (lf 47830836371463) (lf 864792845495992488) (lf 16108069068) (lf 47830836371463)) (node (lf 270353) (lf 118211393151111) (lf 3244303) (lf 270353))) (node (node (lf 13355901063) (lf 26941189316623) (lf 5839151123) (lf 3457387)) (node (lf 7600842271574581174410) (lf 4094107701) (lf 6241853521) (lf 117659421818926)) (node (lf 1269787) (lf 12953559221) (lf 132506722107568) (lf 1269787)) (node (lf 1368103) (lf 13490512009) (lf 3260709) (lf 1368103))) (node (node (lf 13624270987) (lf 1450033) (lf 16443449557) (lf 3309941)) (node (lf 3422773267) (lf 11437260579666835947542) (lf 127558852591782) (lf 136352327729216)) (node (lf 8117288054694580748428) (lf 35738221944865) (lf 66527500640313) (lf 8117288054694580748428)) (node (lf 127005875298439) (lf 7315497035) (lf 3473719) (lf 127005875298439))) (node (node (lf 17043571204107) (lf 106114751783081) (lf 118761685926086) (lf 85771570872336)) (node (lf 117110136283283) (lf 66524279136309) (lf 136905372803273) (lf 117110136283283)) (node (lf 1318945) (lf 1745097) (lf 1056881) (lf 1318945)) (node (lf 12416524425) (lf 1504246261309063182) (lf 3211591) (lf 12416524425)))) (node (node (node (lf 1006706695) (lf 12684992683) (lf 132505178595529) (lf 3490145)) (node (lf 113810124972175) (lf 3557187603) (lf 6241738779) (lf 95668115193886)) (node (lf 118209782145171) (lf 1116998273120764072) (lf 62129722695729) (lf 118209782145171)) (node (lf 106113677910173) (lf 1035941177416278150) (lf 3424537) (lf 106113677910173))) (node (node (lf 109962438189190) (lf 11142112670088899674126) (lf 117661972979858) (lf 3244397)) (node (lf 97317584773263) (lf 12148170901) (lf 1585337443753263136) (lf 1425454)) (node (lf 2080595987) (lf 12684992669) (lf 203417436569650) (lf 2080595987)) (node (lf 30239724199943) (lf 15638012041) (lf 3309867) (lf 30239724199943))) (node (node (lf 7453250302387237781643) (lf 35737416622097) (lf 16443416725) (lf 3449251)) (node (lf 10403111059) (lf 101717107957927) (lf 62129454243881) (lf 131955220676686)) (node (lf 1302559) (lf 96718788228421268288176160) (lf 136905641238745) (lf 1302559)) (node (lf 1035927981531652230) (lf 15906480331) (lf 3350935) (lf 1035927981531652230))) (node (node (lf 43431850270727) (lf 132504104607919) (lf 1777753) (lf 105562780467216)) (node (lf 116560313360530) (lf 3825655849) (lf 1080992019110232232) (lf 116560313360530)) (node (lf 2214846493) (lf 56630687899719) (lf 3187075) (lf 2214846493)) (node (lf 3154485291) (lf 114912858267791) (lf 3440975) (lf 3154485291)))) (node (node (node (lf 4764852231) (lf 11879686285) (lf 132505178546321) (lf 3457383)) (node (lf 113811198697611) (lf 100617462112403) (lf 190221015138330) (lf 117658348077086)) (node (lf 118209782145159) (lf 1548443) (lf 13577380161132188794928) (lf 118209782145159)) (node (lf 105563922088092) (lf 7047028807) (lf 3408159) (lf 105563922088092))) (node (node (lf 5033287691) (lf 97318524510351) (lf 7852499029) (lf 3457393)) (node (lf 7674638247921714299016) (lf 16443187381) (lf 1612345848116297798) (lf 126456051843126)) (node (lf 10671595675) (lf 4362592311) (lf 8121131093) (lf 10671595675)) (node (lf 100617059377319) (lf 614411) (lf 3506479) (lf 100617059377319))) (node (node (lf 95118293049483) (lf 62126769446957) (lf 1540279456911474758) (lf 3416479)) (node (lf 14161240211) (lf 828762948696850582) (lf 13282160193960348811304) (lf 136353804124246)) (node (lf 10551816850933027094542) (lf 106115288670369) (lf 136905573990584) (lf 10551816850933027094542)) (node (lf 7046832169) (lf 14027432077) (lf 3506497) (lf 7046832169))) (node (node (lf 43432789794827) (lf 132503030833297) (lf 729175) (lf 131951059927056)) (node (lf 5838659603) (lf 8120705081) (lf 199018853187658) (lf 5838659603)) (node (lf 2214846481) (lf 12027664488512367419398) (lf 3293443) (lf 2214846481)) (node (lf 96218878664843) (lf 113813011087502) (lf 3408215) (lf 96218878664843)))) (node (node (node (lf 10134610055) (lf 8707709976289488486540) (lf 5839167571) (lf 3309929)) (node (lf 113811198828687) (lf 1482805) (lf 761885) (lf 1294366)) (node (lf 963870385950048390) (lf 1400987) (lf 132506789224625) (lf 963870385950048390)) (node (lf 1417385) (lf 7047028745) (lf 3522847) (lf 1417385))) (node (node (lf 11476770955) (lf 96768768688294) (lf 14832804051) (lf 3391859)) (node (lf 3422724115) (lf 9002857885867424759956) (lf 128108608413863) (lf 113262583201856)) (node (lf 10671579275) (lf 4228309023) (lf 16645005524) (lf 10671579275)) (node (lf 127005875314855) (lf 13826089098) (lf 3277107) (lf 127005875314855))) (node (node (lf 112711552966797) (lf 91882494649641645356941328) (lf 119311441748167) (lf 3441023)) (node (lf 1946329107) (lf 100617260679318) (lf 132506789404873) (lf 1884262)) (node (lf 87971601793174) (lf 106115489988768) (lf 25636634686) (lf 87971601793174)) (node (lf 11342766217) (lf 8707854109071898132620) (lf 3227973) (lf 11342766217))) (node (node (lf 81605370723237347941498886) (lf 132504104607889) (lf 8120901705) (lf 100066027552796)) (node (lf 30238650327059) (lf 136902151184567) (lf 1941613) (lf 30238650327059)) (node (lf 35736342732817) (lf 127007486189767) (lf 3482023) (lf 35736342732817)) (node (lf 1417261) (lf 7583965263) (lf 3539287) (lf 1417261))))) (node (node (node (node (lf 1204363) (lf 7315267629) (lf 7583965201) (lf 3375457)) (node (lf 96216999387271) (lf 8855301943827363070096) (lf 119311374647496) (lf 131951865233436)) (node (lf 47832447049751) (lf 1116998273120780468) (lf 16108069036) (lf 47832447049751)) (node (lf 532513) (lf 127007486173319) (lf 3178773) (lf 532513))) (node (node (lf 13356032135) (lf 25841409253391) (lf 679955) (lf 3506539)) (node (lf 7600842271574581174406) (lf 7852236853) (lf 1585337443753328720) (lf 126455514972206)) (node (lf 17044376608787) (lf 12953559213) (lf 1085497268139327664) (lf 17044376608787)) (node (lf 30239724216359) (lf 14564335817) (lf 3309861) (lf 30239724216359))) (node (node (lf 11476885643) (lf 35737416622125) (lf 14564368533) (lf 3252619)) (node (lf 10134659219) (lf 11437233557518980268054) (lf 15503769766) (lf 1572928)) (node (lf 8117414157133615939732) (lf 35737953509409) (lf 13872528070710125199416) (lf 8117414157133615939732)) (node (lf 819750800968704134) (lf 6241787981) (lf 3506487) (lf 819750800968704134))) (node (node (lf 25839664226315) (lf 97318524493969) (lf 118761685926038) (lf 86871082516496)) (node (lf 117110136348821) (lf 35737953558569) (lf 136905372803241) (lf 117110136348821)) (node (lf 2214846493) (lf 1745101) (lf 8657969217) (lf 2214846493)) (node (lf 15637881001) (lf 1504246261309030414) (lf 3342663) (lf 15637881001)))) (node (node (node (lf 2617319431) (lf 11611234445) (lf 114912858284177) (lf 3514795)) (node (lf 113811198713999) (lf 3691405331) (lf 190221686292554) (lf 100066161770526)) (node (lf 100615985488007) (lf 12685041835) (lf 62129454063665) (lf 100615985488007)) (node (lf 106113677910161) (lf 1035945575462789254) (lf 3490073) (lf 106113677910161))) (node (node (lf 1138699) (lf 11142112670088899641358) (lf 14228807826) (lf 3342701)) (node (lf 114909770817679) (lf 16443154611) (lf 1585337443484827680) (lf 105565330604086)) (node (lf 2080595979) (lf 106115557138589) (lf 203417436438578) (lf 2080595979)) (node (lf 56628540203047) (lf 1663051) (lf 3408175) (lf 56628540203047))) (node (node (lf 86321394720907) (lf 62126769446959) (lf 9003002018649834406036) (lf 3506553)) (node (lf 12013723795) (lf 101717107957911) (lf 66527500755017) (lf 136353267253326)) (node (lf 17044242358287) (lf 96718788228421268019740704) (lf 136904835801273) (lf 17044242358287)) (node (lf 1384489) (lf 13758980237) (lf 3375425) (lf 1384489))) (node (node (lf 25840603766799) (lf 132503030849681) (lf 5973401685) (lf 113259361976336)) (node (lf 116560313417877) (lf 8120639543) (lf 1117020816129196200) (lf 116560313417877)) (node (lf 4362346527) (lf 56630687948871) (lf 3195139) (lf 4362346527)) (node (lf 3154468875) (lf 114363102478534) (lf 3457359) (lf 3154468875)))) (node (node (node (lf 2617434119) (lf 15906250925) (lf 941365585509941392) (lf 3539303)) (node (lf 96217938911367) (lf 12148170899) (lf 1810525) (lf 126454441230366)) (node (lf 819742003734659206) (lf 12013887643) (lf 13577380161131920359472) (lf 819742003734659206)) (node (lf 105563922088080) (lf 7047094345) (lf 3440927) (lf 105563922088080))) (node (node (lf 2885902347) (lf 97318524477583) (lf 6241820693) (lf 3482023)) (node (lf 7674638256168252850312) (lf 12685058197) (lf 1612345848116297766) (lf 131953610063926)) (node (lf 10537361555) (lf 4362592303) (lf 8121131061) (lf 10537361555)) (node (lf 96218610196615) (lf 113813212455051) (lf 3522863) (lf 96218610196615))) (node (node (lf 112710479093899) (lf 35737416572945) (lf 1540279456911474710) (lf 3359103)) (node (lf 14161436819) (lf 101167352135846) (lf 13282196222757367775272) (lf 1753174)) (node (lf 88521357615255) (lf 869298094524989600) (lf 1121530463204868280) (lf 88521357615255)) (node (lf 7046897705) (lf 15906611405) (lf 3522881) (lf 7046897705))) (node (node (lf 25840603750407) (lf 106114751733905) (lf 8120901719) (lf 136349106503696)) (node (lf 3691241495) (lf 106115288719541) (lf 199018853187626) (lf 3691241495)) (node (lf 4362346527) (lf 12027736546106405347334) (lf 3326211) (lf 4362346527)) (node (lf 11611234443) (lf 1712209) (lf 3424599) (lf 11611234443)))) (node (node (node (lf 11208351879) (lf 1433647) (lf 696403) (lf 3342697)) (node (lf 6420178585566483398790) (lf 3825639475) (lf 14832795852) (lf 100067235512366)) (node (lf 963870386419851398) (lf 103366039781530) (lf 132506990739664) (lf 963870386419851398)) (node (lf 1482921) (lf 14027399367) (lf 3178789) (lf 1482921))) (node (node (lf 13624254603) (lf 96768768688270) (lf 16443416787) (lf 3424627)) (node (lf 1812127763) (lf 1499191) (lf 15571148998) (lf 117660629778496)) (node (lf 711654513434574986) (lf 4228243487) (lf 16645005492) (lf 711654513434574986)) (node (lf 100617059360903) (lf 1679437) (lf 3326259) (lf 100617059360903))) (node (node (lf 918820095555379338) (lf 106114751783085) (lf 119311441748119) (lf 3473791)) (node (lf 5704491029) (lf 1515577) (lf 132506789404841) (lf 136355548954736)) (node (lf 87971601793166) (lf 106115221553312) (lf 8658034801) (lf 87971601793166)) (node (lf 15637749927) (lf 1695823) (lf 3260741) (lf 15637749927))) (node (node (lf 87420906365067) (lf 7084346957107568115856) (lf 729161) (lf 105563585773596)) (node (lf 47830836371475) (lf 136901614297257) (lf 7584194605) (lf 47830836371475)) (node (lf 2214830097) (lf 113812943986823) (lf 3514795) (lf 2214830097)) (node (lf 3288703019) (lf 5436465169) (lf 3359067) (lf 3288703019))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b96128825b0d41 0x1b94334824f0cd9 0x1b9e1d383688dcb 0x1ba61fa839f07e1) (w 0x164a375c36b0969 0x19342d845938cb2 0x19642e746ed8c26 0x1bc624086de8ddf)) (q (w 0x1b6a2ebc5810bad 0x15fc2ea46f38902 0x192a37ac59b069e 0xcd434f46f78c9a) (w 0x193430446f9866e 0x12bc325c64b0df7 0x1bfe2c986068dfb 0x195c2ae470182aa))) (q (q (w 0x196430345838b06 0x1c1632c86568e07 0x12bc383c55d0c0e 0x1b6420386728e13) (w 0x18562be86148e17 0x1c14324470d8976 0x13c2387c55d0e0b 0xf24373471183be)) (q (w 0x1964319471387e6 0x1c562ae85170cae 0xda238bc3630775 0x167238cc40b081e) (w 0x6bc114459d8b02 0x1c76127834e8e37 0x157238fc49d0d0d 0x166c2bf87218cc2)))) (q (q (q (w 0x16cc31b85988e47 0x1c9e1b583f28e4b 0x12ba389c71307e9 0x145a394c1650902) (w 0xe0c33945458a8a 0x19442dd472b8ce2 0x1cb608981628b77 0x1cbe1d184bd09dd)) (q (w 0x1cc620483b707dd 0x1cce1cf83a708d1 0xe7c1c6840906d1 0x5c407b81548e6b) (w 0x136c2904737867a 0x1cee0e084c08e73 0x57a39ec3290d8d 0x274358473f813a))) (q (q (w 0x24400447418d3e 0x183c30647438d5a 0x17ba2eac5d50e8b 0x183c2f847478c6e) (w 0x15ee2bd85c28be3 0x181c2e1c6590bfd 0xd842bc85e08bff 0xe0c1f747498b52)) (q (w 0x197632e855c8e97 0x16ca3a6c1c10479 0x15fc2e3474f8afa 0x17da3a8c59b0592) (w 0x1d562cb87538c9a 0x19642f9475788b2 0x1d662bd85968be7 0x18ee28b85810c75))))) (q (q (q (q (w 0x15742d986370cbd 0x16da3adc22f0b67 0x1d7611785818b02 0x8fa2f6c7530bd9) (w 0x70416e41f583ea 0x1acc23986b88ebf 0x1d8e2f986068ec3 0x57a2bfc57f0b35)) (q (w 0x68a3b2c13d0126 0x1da6356876784be 0x1ab23b5c09d047d 0x1da63b4876d84ca) (w 0x16a23b7c5db06c1 0x57a2bcc19b0af2 0x17541a645a98122 0x1dce04980088ee3))) (q (q (w 0x1dd609e809102c5 0x1a823bbc7730d79 0x1abc04e87798676 0xcd43a0477b8d7a) (w 0x223bdc77b066e 0x1dfe09e877d8276 0xd623c0c09d02c5 0x19642f4478384da)) (q (w 0xf9c32cc6070bd3 0x1e1e32a86008f0b 0x1e2e24887898bea 0x1e36356826d0dc1) (w 0x27a3c7c6150bf1 0x27e1f983ef008a 0x90a3abc75702a9 0x1bbc32b47918382)))) (q (q (q (w 0x90a377c55d069a 0xcdc346479383f2 0xcfc35047958d22 0x552350c7950672) (w 0x8fa37ac3390dea 0x1e5e04a879583f2 0xcfc117872502a9 0x1e6e39a85248f33)) (q (w 0xda439a85030a3d 0x1e7621484668e6b 0x148c29083a909dd 0x6d413282408f3f) (w 0x198630786608f43 0x1c8c0aa459b8b36 0x1e9614c82d88f47 0xfd41d383c90831))) (q (q (w 0x15f431a47a787e6 0x1a9423986aa8f53 0xd941b384188f57 0x1ebe1c383f28f5b) (w 0xc1e185819f060d 0xc2e0ce81a10611 0x18fa3d8c24d069d 0xf241dd463f8c9a)) (q (w 0x1ed61f983f50f67 0x14223dbc4fd0a41 0x1ee6292852107a6 0x19442b547bb83ce) (w 0x66c000859f0f7b 0x1f060f681ef0f7f 0x15223e1c5350a91 0x195431e47c58902)))))) (q (q (q (q (q (w 0x15b42b580008c7b 0x15b61cf838e8ad7 0xfc23e3c02507e5 0xda22b6c3f50ada) (w 0xbbc3e247c9881a 0x1f2e07881628f8b 0x174a3e6c1af0975 0x6622bec6350afa)) (q (w 0xbac34845d3826a 0x189631b86248c6b 0x1f3e1068213047d 0x18823e8c1d9047d) (w 0xbec1ac46218caa 0x1f5626484b48fa7 0x19d23ebc0990011 0x93c354c6a9049a))) (q (q (w 0x1b9435447d9843e 0x1f6e17786c48d53 0x364159844701dd 0x1f7e1d0838c8fbb) (w 0x184a3f0c46b08ce 0x76c16c46138c9a 0xe0c1fa47e38392 0x8c013846a8fcb)) (q (w 0x1fa622183688fcf 0x1dda3f5c09d07e1 0xfd23bbc6bd0132 0x68414347ed804e) (w 0x148c0f184ee8fdf 0xe1423547f18a3e 0x1fd60ce830c8fe7 0x15023fbc09907e9)))) (q (q (q (w 0x1fe62a88559056a 0xa0e142819d0505 0x1562142c4b10d81 0x13b23fdc2df0992) (w 0x1ff62a8855503ce 0x13e23ffc1e30ab1 0x2741fa48018c4a 0x16de31d85b69007)) (q (w 0x34c31dc7e305b9 0xd723f1c10902ba 0xa04402c35f0562 0x176a403c19f0342) (w 0x176e1b080010f7a 0x37c06e802b0052 0xa60bc81210246 0x57a015c1e10611))) (q (q (w 0x13242a940dd80fe 0x5e63a4819a81bf 0x1b1a3a4c0d10239 0xe841c547bd8ad2) (w 0x1dc63b884aa9013 0x128625083670945 0x18e2251c407095d 0x79c2aa46398c1e)) (q (w 0x19542ca480b8aa2 0x157438285488cab 0x203638384aa8e0b 0x123c407c7870cb5) (w 0x1d640aa48118aba 0xf5c2844813858a 0x118c230844e87af 0x6c1d2802c902b))))) (q (q (q (q (w 0x14920f2c1e50037 0x1d8c25743a589b6 0x1954300481788b2 0x195626485248c03) (w 0xbd41a7854b048a 0xecc09484929033 0x207628183689037 0x152a37fc6ff095d)) (q (w 0x1bf626584810dfa 0x90a40fc38308d5 0x7c04f47d18fa2 0x1041f8482187e6) (w 0x17fc25548238092 0x166c0a948258922 0x18e4306459b8aba 0x12bc32c83e28c1b))) (q (q (w 0x17dc37d84aa8c73 0x115c3aa81548bef 0x1d5637f81508df7 0x209e0de84df0981) (w 0x542414c3fb095d 0x7640e447238e46 0x157433085fa9057 0x1572416c4590cc3)) (q (w 0x17841b0465b8cb6 0x20be19e869e8bc3 0xfd2418c09302c5 0x1c0c25348338126) (w 0x183c2fd44a78cae 0x17262ec85c88bf7 0x195e2ae82c50cc6 0x1c0e232802508cd)))) (q (q (q (w 0x20d61f8802107dd 0x18dc32fc65f0ab9 0x20de23685588c6f 0x1c0e381838d08c9) (w 0x20e61f78835071d 0x20ee013802505b5 0xb5c16c80230391 0x20fe0838150907b)) (q (w 0x115a420c4cb0969 0x1562421c6090ea6 0x211627184c103b6 0x138c423c1bd0981) (w 0x17762ee83609093 0x12fc26080270715 0x21361c384c69097 0x1c4625f8711098d))) (q (q (w 0x13b2427c4db0aa1 0x1224233485183be 0x129e253855c90a7 0x19661f286590959) (w 0x180a3c2c785095d 0x20bc34646038c1e 0x20be38384ac8d1b 0x12422f7c6370bdd)) (q (w 0x119231bc55d101e 0x136c28f480f8706 0x215e1b583e690ab 0x155242cc2e9069d) (w 0xd04354485b85fa 0x1f5e04987d68d53 0x128a3e2c5610f89 0xcf441f44a38aca))))))) (q (q (q (q (q (q (w 0x204e19e8812907f 0x1bf23b8c5690ee1 0x15d400046fd8ac2 0x15de2bb80008aeb) (w 0x22b7c56f0001 0x15cc00045718ae2 0x15ce2cf819a8003 0x66a2cfc5a10335)) (q (w 0x16940cd45a18b46 0x66e2d3819a8b47 0x15721b0c5df06c1 0x19342c6455d8cc6) (w 0x163e307858e8b1b 0x178a2c8c5d90b21 0x19442d545a58ca2 0x15be329856e8b4f))) (q (q (w 0x15c22cfc6530b3d 0x191c2d045718c8e 0x16ae32385dc8b43 0x168a000c6310001) (w 0x18c41b045a38c62 0x15d6302857486c3 0x15da2dfc5cd0b7d 0x77c39745778b9a)) (q (w 0x17662b087288b9b 0x125422d814f07d1 0x197c3c387530e8e 0x17aa0a7c65b0cba) (w 0x13bc29245dd8f0e 0x177e2848217033a 0x1e1c32d45e38fe2 0x18161d988108bd7)))) (q (q (q (w 0x5e626784d102f1 0x18ea267c01d0239 0x173a307c00501a2 0x4d40a346318b06) (w 0x4a441f46478652 0x194602283ba8c9b 0x1422329c3f307de 0x198e28f8525042e)) (q (w 0xd3a394c33106b9 0x17bc1f2472f8c62 0x204602181fa8e8f 0xb5a42ec10905b1) (w 0xe24235485f83b2 0x218e085800890c3 0x219618083030345 0xfca433c6310695))) (q (q (w 0x21a60228003071e 0x21ae08781090011 0x22436c0fb08ad 0x186c26a486f803e) (w 0x2140b044d58b3e 0x1164031872690e3 0x21d6087816090e7 0xd7c1ad82130501)) (q (w 0x9cc193835c90ef 0x15dc2f3837690f3 0x21f626d884a90f7 0x145a43fc41b08cd) (w 0x15622bec34f0afa 0x541bc488185fa 0x129e1fe84a686f3 0xd2a317c5790c5d))))) (q (q (q (q (w 0x106c2324883830e 0x344217488586d6 0x12fa443c46908ca 0xd72444c38109ba) (w 0xe0425f488b84fa 0xf941bc83e2911b 0x223e13e852486f3 0xf0e1e383c307c5)) (q (w 0xf8c01a80110aed 0xdac25f489187ce 0x22560c8835c9127 0x225e0c8827d06bd) (w 0x11a2430c11510c1 0x15e430f489986d6 0x131c1d184c09137 0x210e42184aa913b))) (q (q (w 0xa6a44fc38908d1 0x34c16c48a18556 0x228e1b7845481a7 0xe7e1b2839f110d) (w 0xe061b28381110d 0x22961b184dd0cc5 0xd6243fc0f110fd 0x9c0e348a785fa)) (q (w 0xda2454c4c1097e 0x120c1b448ab89ca 0x138425f48ad890a 0x2236270888c915f) (w 0x212a44fc115113d 0x1b9a458c4bf0742 0x1fe2373c44307a2 0x1552459c36509ca)))) (q (q (q (w 0xea43fc48b58a82 0x169c0f848b786ca 0x18fc29545a78ae6 0xa6416e452b8cba) (w 0x22ee26484b89173 0x150245ec2b90a81 0x149245fc4ed033e 0x108c45148c187ee)) (q (w 0x149a461c6611147 0x2292293c50304ea 0x3dc0a848a5874e 0xd8c1b38486918b) (w 0x23261938358918f 0x57a465c003022d 0x12fa466c08d0316 0x2340af48cf8706))) (q (q (w 0xfbc1d0883891a3 0x235629d855491a7 0x72246bc43f06d1 0x21b246cc4e709b6) (w 0x641bb486d88ea 0x221a1bbc45708aa 0x12aa46dc36506f6 0x9642bc464b8c96)) (q (w 0x6ac25b48dd84aa 0x41c0aa41ab89a2 0x237e00f81c689a3 0x1fa2470c2fd06b5) (w 0xe8c1f747e98796 0x23961e6851e91c7 0x14923e4c4090f91 0x19441f948e783c2)))))) (q (q (q (q (q (w 0x57a328c3830e96 0x194a474c3f50092 0xf342ef48eb86f6 0x239647286628bbf) (w 0x152a2efc5df0fe1 0x16f4148470f8e1e 0x23be26d88ce91db 0x10ba478c1c51099)) (q (w 0x34440748f38876 0x207a47ac38308d2 0x1c4247bc0d5019a 0x190247cc4bf0756) (w 0xdf445746418bf6 0x23ee0ec81c6915f 0x12bc2a5850f069d 0x160c3a286f70b9e))) (q (q (w 0x145a47ec7210cba 0x183620384a30c1a 0x115247fc42308ad 0x108c37d49018846) (w 0x4240ae46fb81f2 0x123c3c4845a9207 0xa442df85e08f13 0x204e07b88128b7f)) (q (w 0x12fa482c5f10c4d 0xc0c2ac490789b6 0x242e22285409213 0xae42a9490d8aa6) (w 0x244623a86a4921f 0x22489c31105ad 0x245e011891581a2 0x1ae248cc38508d1)))) (q (q (q (w 0xbd435c491b8902 0x17a442b8468923b 0xfd420583ba90af 0x11a421d8712923f) (w 0x15ca490c7f3070a 0x66a491c2470492 0x1562492c2470492 0x79600d81e503d2)) (q (w 0x23ea493c3ff0cd5 0x209247dc01f046e 0x9bc11f4929893a 0x24b6131823e9257) (w 0x90a497c09507e9 0x1e2a498c7d10396 0x1d5a3c5c9010846 0x9bc120475781f2))) (q (q (w 0x24d60dc84c09267 0x18e249bc09d07e5 0x17fc247463987fe 0x1ca613887288bff) (w 0x1c8249cc137028d 0x68a49dc3390ad2 0x24fe198893d865e 0x72a49cc0e31271)) (q (w 0x63c1af494183be 0x25160dc823c9287 0xc9c4a3c3250345 0x252e003811c9293) (w 0x1a7c3a0808b124d 0x249e09481528d3f 0x8ba4a6c17f0cf5 0x22fc3fe494f834a))))) (q (q (q (q (w 0x10341f748bf8ff2 0x254e299855692a3 0xa6a4a7c581129d 0x245c2344955855e) (w 0x74004491788ca 0x98c3cf4957819e 0x147411f4959833a 0x25762c0822c92b7)) (q (w 0x11a22dbc5b7045d 0xe143f9895f91e6 0x258e067800892c3 0x200c3d9c7b307e5) (w 0x259e1c1893092cb 0xb6a4b4c2010f7d 0x12c498496b8382 0x25b61f983f10706))) (q (q (w 0x23a24b7c1f91261 0x77c0e348e98126 0x21d24b8c4bf098e 0x42c0ae48758132) (w 0x25d61c184c692e7 0x1efa4bbc38312e1 0x10620d4c1b10352 0x18f4297497987a2)) (q (w 0x25f62c0822892f7 0xfc242cc24f10b1 0x9cc464497f876e 0xeac1d184689303) (w 0xac41a883049307 0x1f7a4c2c5551016 0x1f7e23584670042 0x131a44cc46d1131)))) (q (q (q (w 0x23aa4c3c01f0042 0x122624483630e66 0x131a399c2990c75 0xc4a54989804a) (w 0x262e43581629297 0xb6c16b810f12c5 0x198c1d183f2931b 0x136c2604663881a)) (q (w 0x19561fb8654931f 0xe3a4c8c3cb0775 0x8740d149938746 0x265e1d0838e932b) (w 0x90a4ccc13302bd 0x2676013899b863a 0x147a4cfc4b10a59 0x1ec33349a189ca))) (q (q (w 0x1bc33749a380e2 0xf9a4d1c9a30d26 0x100428b49a586de 0x16ce2d98230934f) (w 0x1be637c87790d5d 0x1de619f833b0d1d 0x1d6a4d4c07b0f45 0x5d4336475b835e)) (q (w 0xf924d6c6911357 0x1ec34849af87fa 0x15d42d649b18d7a 0x9943b341f183e2) (w 0x1d9e04b81608b5b 0x21ba2eec5dd07c9 0x21be11f823d0082 0x68a42bc8570c0d)))))))) (q (q (q (q (q (q (q (w 0x1de434649b3864e 0x1de614d831e8d1b 0xc7a4dac1f30345 0x26e611e89b7859a) (w 0x2444ddc0970011 0x7c04e81c8937b 0xffc1d98658937f 0x22741c546598ab6)) (q (w 0x1b041b786be9383 0x7840ed823c9387 0x271e1b584c6938b 0x1b444e4c49d0cb1) (w 0x76c11d49cb8d16 0x101c36649cd83c2 0x127434549cf87fe 0x218643087de93a3))) (q (q (w 0x274e3ef81c10145 0x24a24dfc81f137d 0x120434449298ab6 0x275e4c184ee93ab) (w 0x1e162ad83ff0f09 0x119c235846d06d6 0x276e2f483e493b3 0xf924eec3b307c5)) (q (w 0x4c44b943e58766 0x57c088877e93bf 0x4ec4b949e182c2 0x25cc4de89e092e7) (w 0xaa4158831e93c3 0x273411f8355060a 0x55c00481f913c7 0x26f44f081110226)))) (q (q (q (w 0x1f9c013895e93cb 0xc744f4c24313cf 0x27940b1813d0012 0xc5c12149e5937a) (w 0xcb40d149eb85ba 0xac44f7c19913db 0x76c11c831f06a2 0x119a4f8c29905ba)) (q (w 0x22c33c47dd8fba 0x279409d810b02c6 0x44404b816293cb 0x1ede3db84f693e7) (w 0x18c4f281651395 0x240858163013a 0xb724fac1f913e6 0xc744fa49f7837e))) (q (q (w 0x27e6431816293eb 0x27ee36383350d75 0x56c11c80091172 0x4d40c689f313f2) (w 0x26ea4f9c1f913ea 0x224ddc1f912e6 0x25cc4dd81610222 0x224ddc1f913e6)) (q (w 0x1cb44f149f3827a 0x1df24f1c13d0122 0xac418f815713d2 0x26f44e683050552) (w 0x27364dd89e113c6 0x2404b81bf0485 0x26ec4f089e3139a 0x25c0df823a939b))))) (q (q (q (q (w 0xaa43bc49e98012 0x27a411f8159063e 0x278c4e6835506a2 0x272a4e6c9bb13c2) (w 0x6340b18063013a 0x42c09d89e502ca 0x1dea4f4c9cd13c2 0x22e23bdc06313b2)) (q (w 0x2a43bd800513a6 0x27844f1816513ca 0x4ec0b1809d1376 0x1dee4f489cd0216) (w 0xac44e289f10609 0x27a43bd80d7063e 0x273409d810b02c6 0x279405489bb13c2))) (q (q (w 0x23d42a788ce8ef7 0x1f7421483689377 0xccc250821907ba 0xef40c580ab015e) (w 0xc7c44689bb0146 0x4ec4b981c902c6 0x76c1868005000e 0x2403f81988157)) (q (w 0xcb40ae8163003e 0x279c0044333862a 0xccc18f813d138b 0x76c08980ab0346) (w 0x2ae3bd86f9059a 0xc7c09e813b1389 0xb3408980ab0562 0x22055c77b0df2)))) (q (q (q (w 0xb72199c07f010a 0x1dec37c81130622 0x844af8860938b 0x218609e80090132) (w 0x2ac16e831b0e59 0x27363bd86f90226 0xec0ae814b0331 0x11a40108009027a)) (q (w 0x44c21d8441087a 0xc324ecc42f0666 0x1f7c26081e70a9e 0x11ac01080090126) (w 0x27144e689d908ce 0x2ac16e88b90552 0x2ae3bd86f90226 0x271602180210011))) (q (q (w 0xc5c00487e705b9 0x11ac4e2872d027a 0x62c4e949c58226 0x1f740b181db137e) (w 0x4ec4b982991172 0x44c4e28005000e 0x2bc25083dc937f 0x26ec05183bd0316)) (q (w 0xc344468369041e 0x76c0fd81a10422 0x22e4214860f02c6 0x1c09d89730532) (w 0x2ac4df8113000a 0xb72107c77b0df2 0x2400f830d8632 0x2ac08981630086)))))) (q (q (q (q (q (w 0xc74107877b0df2 0xcec35d40ab8156 0xbf41dec6ad041f 0x58a307c0ab0ef6) (w 0x1f724ddc1110042 0x257c23547dd8216 0x5844dfc02112bf 0x214a4e2c9730222)) (q (w 0x214e1b18367085e 0x24c03189cb0cf1 0xc2c004813d0e5a 0x63c0c681650c1e) (w 0xbdc0d149cb8156 0xef24e9c2fb139b 0x2ac4e589d30ef6 0x23d421484889397))) (q (q (w 0x4ec14c863b0fba 0x58c05183bd0216 0x272c003813b0216 0x63c0c6860f0ef6) (w 0x1dec35644898156 0x14dc0bc86dc8c1f 0x23d603886588fbb 0x594368867913a2)) (q (w 0x2ac0c6860f031e 0x1224088800512c2 0x1ab2244c9c50157 0x44c1de460f8676) (w 0x1224004813d02ba 0x2ae3bd80ab12e6 0xc7a244c2a9063d 0x255c18f477b83f6)))) (q (q (q (w 0x33c3bc495782be 0x17dc47f49c5863e 0x272e25886b48bef 0xd6a421c55b1085) (w 0xa5c18f49d9864a 0x27260bf89c893c3 0x1824f1c13b02bd 0x50c0a383d987b2)) (q (w 0x57c4de83bc828f 0x210e211884293cb 0x1dfc0b080231335 0x27941de89bd077a) (w 0xd7c0ed81a293cb 0x278c4f249e9864a 0x27c611a835c93c7 0xc942d689e90479))) (q (q (w 0xef40038957064e 0x279409d815d13f6 0x255c18989f092af 0x255e1de89e313f6) (w 0x1aea4f1c30306bd 0x255c34e49e5867a 0x70c120495793ca 0x20400449e9930e)) (q (w 0x6dc043823a93e3 0x8c12041b784ce 0x98c0d149f5803a 0x15541d5885093f3) (w 0x21442ac49fd8aa6 0x27f42a0844506ca 0x280611982d693ff 0xf8a501c3fd0959))))) (q (q (q (q (w 0x1d1a1f1c4550bda 0x10440c945ed8766 0x281625886968e8f 0xda2503c3b30925) (w 0x1d1c2914415882a 0x221c002838c9413 0xeac2784a0b885e 0x19ea506c54f03ce)) (q (w 0x138c2604a0f82f6 0xe2c002842c9423 0x284e17e88c88717 0x20e41c783cb0ca5) (w 0x285e2b086e2942b 0x1cba50cc2fd05ad 0x286e0c3856905d2 0x1c36258870d0cbd))) (q (q (w 0x90a3c4c4230f11 0x256c2764a1d85a6 0x120436a495b8752 0x11d43644a1f88ea) (w 0x288e15782d69443 0x462512c10d0011 0x10c11e4a27837e 0x28ae23986949453)) (q (w 0x9024b6c09512d9 0x9cc0d14a299452 0x19042984a2d84f2 0x902320c42311fe) (w 0x1cb2517c1e303be 0x256c1f94a318efe 0xd8c3314a339326 0xd8c1dd86e88cc7)))) (q (q (q (w 0x28de27387b8946b 0x26e20b3c1671189 0xbec17b81a303e6 0x4243d248c586b2) (w 0x26e604887948f4b 0x58a51cc13b02c5 0x28e651c8009027a 0x28ee0bb81890ccd)) (q (w 0x1aca51ec07b0d61 0x28ec4d646b381f2 0x191e0c68646935b 0x24e2293c4130a4d) (w 0x10344d049398656 0x268608a89f6881b 0x280a1cfc3a7073d 0x15a444149f78aca))) (q (q (w 0x25b6001896c9107 0x28da42cc33510b1 0x15942534a03833a 0x286e19a8a1a894f) (w 0x206229ac5350fb9 0xc05347dd8ac6 0x1408f40a5814a 0x121446d40a78236)) (q (w 0x47e19e84d08237 0x2592268c56710b1 0x1f445194819813a 0xffc03883e690b3) (w 0x161403e48db86de 0x153c290407d8ae2 0x161621189288ae3 0xcbc0718131028d))))))) (q (q (q (q (q (q (w 0x18c3e54147800e 0x259625884b69253 0x2502519c30b06b1 0x68a51bc027097a) (w 0x28fe2918a3b8432 0x290636883ff0cf1 0x1422521c2f706b1 0xaac16c4a4586c6)) (q (w 0x274c0d18359148f 0x1f3c453879e9493 0x7043d0823f0422 0xdbc36e4a4b8482) (w 0xfb42634a4d8da2 0x29461c68468949f 0x864106874d12b1 0x7040da879e8e9b))) (q (q (w 0x294e00e82da92b3 0x64a522ca4509dd 0x4c44814a55815e 0x29660e089fc94af) (w 0x206452dca35071d 0x297e025856c94bb 0x19fa530ca5905b5 0x22742784a6382f6)) (q (w 0x13fc2b944f18982 0x1b7426586e2913b 0x135e44d84d694cb 0x154a533c1d91225) (w 0x6fc0044a6989b6 0x27443c54a6b931a 0x29b608780088f17 0x26c537c0950011)))) (q (q (q (w 0x154c15782d894e3 0x29d617b85ac94e7 0x34a4e0c9c1098d 0x21ac3c080d38212) (w 0x4240b14a7794d6 0x29ee1d9849494f3 0x13ea53ec7ad090d 0x2ac16c4a7f8766)) (q (w 0x2a0e0ef87b89503 0x8f2325c64b0a95 0xc940d183131506 0x9b44628a83864e) (w 0x279434e4a85819a 0x1d32542ca85150f 0xd744f289d305fa 0x8f23a6c26d06be))) (q (q (w 0x9b44e982d103e6 0xcc452a8a3e9513 0x9b40d0819d1496 0x1a743a68a890f06) (w 0xeb61d6802c9497 0x68c0da8a290011 0x2a243c18a4b064a 0x45c542826d13ea)) (q (w 0x292e13689f5150a 0x28fe1368325147d 0x13bc2e683630ca5 0x6d41368a3f114e) (w 0x284c5244a558382 0x231402080a09493 0x9b428c8a3f14aa 0x2251fc1bf036a))))) (q (q (q (q (w 0x2843a38a55826e 0x1a743a688c50082 0x256451f8525037e 0x8fc52581b51492) (w 0x23161368a87047a 0x1b6c36788a30da9 0x18242f986f70a96 0x287c255855b0c0e)) (q (w 0x178c264898313a2 0x23c05785030a4a 0x231416f89d30322 0x29244ac89490f06) (w 0x8f411f81b50382 0x1d340b2826d0ab6 0x1d365438a4b0d3a 0xc3c4a481b505a9))) (q (q (w 0x1d340f989d30f06 0x284a3a6ca871496 0x111445e48c584e6 0x139c45388810aa6) (w 0x2434440495984f2 0x1dea51fc2fd1307 0x1f4a3bdc007019a 0xcfc35647d384f2)) (q (w 0x4623a6c69d0e9a 0x17c10e4a49804a 0x704278405f8a0a 0x2a1614981a29497) (w 0x1502544c25f1191 0x8cc1ac4a8b887e 0x169e10085a6951b 0xaf22e5c5a30b95)))) (q (q (q (w 0x12c44204a8f81d6 0x13b41d488e29523 0xcac149831e91c7 0x9c413b8a849527) (w 0xca409b831e952b 0x6ec54282d8952f 0x23742f04a998046 0x2a1417c82d691bb)) (q (w 0x118408c4a9b8346 0x2a7e0208008953b 0x294a512c9a11449 0xa4c2a04a53803e) (w 0x2a4e09c8a929543 0x78c551c913114d 0x6f40d14aa583be 0xc7c06682d8954f))) (q (q (w 0x7454f4aa98532 0x291652287b8953f 0xb5a555c10d05b1 0x12c1f84aad8382) (w 0x6f45424aaf8086 0xd62558c2d905b6 0x198447f4ab3861e 0x2ad613289448cc3)) (q (w 0x154c55bc90b0ab1 0x2aee18184e31573 0x1ac255ec11312d5 0x22a255fc6cb035e) (w 0x1d8c2544ac189b6 0x12a607d847511fe 0x1aca561c5610e11 0x25f42ae46b381ee)))))) (q (q (q (q (q (w 0x1ae40d786da92fb 0x2b1e2088524958b 0x2b264fb807b0e01 0x25a2565c1070591) (w 0x2b3611782290066 0x2422567c18f06b9 0xcfc34e4ad189c6 0x10c01d899495a7)) (q (w 0x1f6437286c2932b 0x5be0b786968dcb 0xd723ecc2eb0e5d 0x1e945354ad584d6) (w 0x24aa56cc9b915af 0x9c41ae4adb8116 0x1fd60d087f495bb 0x20a2441c2f51105))) (q (q (w 0x70c426482988fa 0x130451784f0909b 0x2b86359869495bf 0x1eba466c1351199) (w 0x22c0af4ae38112 0x1e56040879495cb 0x2702573c62509ed 0x6c05a4ae9930e)) (q (w 0x26c0df82408037 0x2bb609980dc95d7 0x2842577ca1f1019 0x8443dc4a118372) (w 0x5dc4334af18e72 0x269e12d89a695e7 0x15aa57ac1a50475 0x9ac44a4af78206)))) (q (q (q (w 0xaac1548782912b 0x2bee0c2867095f3 0x206a201c40311b9 0x7c4a048dd8c02) (w 0x10ce21985389283 0x14e6374897907e1 0x12dc25d839509b1 0x2b1e13e8ac692f3)) (q (w 0xd6a57bc0fd15ed 0x10cc2984afd8602 0x1cc2ba44338a5a 0x1c43644aff80ee) (w 0x149428188aa9603 0x104c20a48ab8a46 0x27d44b144139156 0x7044b582d71452))) (q (q (w 0x27d615789fe882b 0x12c42984b0393fa 0x211e0f38846960b 0x1c52317c62f0a01) (w 0x188427d4b078996 0x2c2e2588b098cb6 0x2c362bc861f12f1 0x12ba4f6c32b13d9)) (q (w 0x1c941184b0f8e02 0x95c1a7472582aa 0x172c191425785ce 0x172e20386e08647) (w 0x1ce2588c0950fa1 0x90a589c2190426 0xff433a4b158136 0x13124e7c9cf0cde))))) (q (q (q (q (w 0x112455044c589c6 0x110c1d58486962f 0x149258cc5550aa6 0x2c6e20884e704f6) (w 0x2c760f98261047d 0x247251eca3d0d1d 0xba43ed491d85d2 0x15642228aa08fb7)) (q (w 0x55258fc4db14d2 0x2c8e07c8b2180f6 0x68a592c24f0ddd 0xb5a13dc27504f6) (w 0x122c22b4b2783be 0x1c8440687230bf6 0x6bc1b7870c8917 0x19dc175866a9653))) (q (q (w 0x2cae1a6834b049a 0x2cb635e80710cd9 0x228e35188a30d4d 0x1a1a597c3d1082d) (w 0x23744934b318252 0x253c16d48dd893a 0x253e3d1855d01e2 0xd3c0d282df05b5)) (q (w 0x136c2ac4b33845e 0x2cde2bf8926966b 0x20bc3c383c10925 0x20f21e0c49b0cb6) (w 0x4e452a4b39950a 0x2cee38e86e094ab 0x1552592c5671649 0x6243324b3d9542)))) (q (q (q (w 0x1f542ac41898302 0x2cfe31685008fab 0x2d0629082190f71 0x19fa20ec41d0bb5) (w 0x8642904b4382da 0x2d1e09c8008968b 0x25925a4c20b0345 0x5d43324b4b835e)) (q (w 0x1594370416d82da 0x67c0d0828082eb 0x5b44a68666969b 0x25361938adc82db) (w 0x122a56ec27306b1 0x1c22245c47501f2 0x5c45074b4f880e 0xd6413e8192941f))) (q (q (w 0xff437f4b5186b6 0xdbc36c46ff9646 0x1bfe03d86ff0eae 0x1c223abc4810d9d) (w 0x120433b4b2387fa 0x12ac256875707fe 0x2d561388ace96a7 0x2d5e0bd81850cc9)) (q (w 0x20325acc4810dc5 0x29042574b5b93a2 0x2d7e23a86d696bb 0x260a5aecb5916b9) (w 0x2d8617d819f03c6 0x12b43ab83fd0de1 0x5c43334b638956 0x5ec3404b65830a))))))))) (q (q (q (q (q (q (q (q (w 0x2da60bd868696cf 0x1a02253cb67094e 0x281a5b3c6c90b0a 0x3b2300c1530c02) (w 0x112e0a181490896 0xd5a5b5c53b090d 0x21ca1abc19104e2 0x21ce32e87a30ea6)) (q (w 0x5c45b6c9a90da1 0xfdc4394b6f81f2 0x64444548738e12 0x268c4e78b0e9117) (w 0x5c437f4b0f95a6 0x1bc37d46ff88ea 0x2b4c4398b6e8df7 0x21ce07c847502e2))) (q (q (w 0xcc41ac82150295 0x2d725b8c19316df 0x1c0656989a30e02 0x280a198c33106ad) (w 0x172c33c435784f2 0x148a5b9c4af0b97 0x9f4328874b079a 0x24f41ad46518822)) (q (w 0x19e2198c3310322 0x23e4234493d80de 0x2dde092814a96eb 0x2d6c394c1910e51) (w 0x2dee02880b496f3 0xa040c9832f1485 0x2202197c1a110ee 0x2df626d890708c2)))) (q (q (q (w 0x205427787350345 0xfdc24b809f06f6 0x48425784ab01b6 0x165c2c9858d0c0e) (w 0x2de40d140db81e2 0x1cd64d486c88b1b 0xd641af893f1411 0x233c04f851d0a32)) (q (w 0x21cc10f86d70706 0x25d436b409f8046 0xbf453989828a33 0x11a421d87c8927f) (w 0x2dfe40f83831042 0x12bc5c0c3fd0da1 0xe0c5ba4b838dc2 0x1bdc532854a96eb))) (q (q (w 0x2e1e370865d170b 0xe043884b898dc6 0x121a47cc38311f2 0x220422283a116fa) (w 0x136c534890705b2 0x2c7e17e83a1963e 0x8725bec89716b5 0x7dc0288815103a)) (q (w 0x1ca400484a101d2 0x14fc0d184c7064e 0x9f45be82f705a2 0x1c044448115021a) (w 0x21cc58f80f10e6a 0x1d72074cad302e2 0x2d741ac8611048a 0x2df418881a51346))))) (q (q (q (q (w 0x2c7c56982d905b6 0x1cd63838b5c8e03 0xbdc0d18b7915a6 0x5c456980e90e02) (w 0xb4404f40e9963e 0x1b5a04fc8730a32 0x2b740d145198ca2 0x25d2380c2930622)) (q (w 0x146404f86d716fe 0x3a6439821f01d2 0x146617e88c51671 0x2db2380c7011079) (w 0x2b0a3aec17101e2 0x9cc56986e31182 0xbdc36b81a313ae 0x5c4569875d0e02))) (q (q (w 0x87c074851910e6 0x36c49e81548ebb 0x87c078858d022a 0x2b4c43986d702e2) (w 0x9cc29240db8a7e 0x1b5c0d180db13ae 0x1c041fb82df05ee 0x3a428c875d0e12)) (q (w 0x21cc0b88ad3043e 0x2a1454a8a1281b7 0x1ec094868081d3 0x18442ce815502a2) (w 0x2c3c19889d10956 0x14fe17e8ad301e2 0x914338860d0da5 0xa640748a1312be)))) (q (q (q (w 0x2ac416d84c9097a 0x163617e893f05b2 0x3b41e883d516ed 0x1eb420c83290eaa) (w 0xcbc410819307ee 0x10fc2aa432f90ee 0x102c4568369101e 0x16740aa806307e6)) (q (w 0xcc44e884ab0c22 0xe0c4ba810d065e 0x3c429f88af0dae 0x2b4c10f82fd0b1a) (w 0x2a1454a88c8865f 0x2b4c3838b828663 0x1b5a1e8c0db02e2 0x2dd436b453f91f2))) (q (q (w 0xcbc29f83d08b1b 0xcbe06d887302e2 0x13b41b283ab1169 0xbf441e82931306) (w 0xcc6198883c87a3 0xf4419882df1711 0x87c390874516e6 0x5c456980db065e)) (q (w 0xd640de891281b7 0x2562197c2fb04f2 0x27fc551433185f6 0x14fe17d819f16c2) (w 0x9dc1ac832913a1 0x3c43d1806f0cf2 0xd62380c80d05f6 0xb640ec87078622)))))) (q (q (q (q (q (w 0xbec569870105b6 0x1cd206dc17101b6 0xffc4ed4701912e 0x1ca45ae86770c0e) (w 0x275438082f70346 0x1d5c03d83b311ba 0x11a2380c48102e2 0x1c041c18651013e)) (q (w 0x11b45698b1f143e 0x14645ac409f81b6 0x27e06d821f013e 0x286429d84bd110d) (w 0x15544408a850346 0x4e40a5465185fa 0x854224844d0326 0x284c2a088e104e2))) (q (q (w 0x2432881a1064e 0x155436b889f021a 0x2dc2328c2fd08da 0x2c5c5508877089a) (w 0xb6455880e90636 0x87c17e85550ca2 0x21cc06d8b5908da 0xe0c23440e9813e)) (q (w 0x3a41e88b588ca3 0x27e06d821f013e 0x27c06d833116b1 0x11b45688b5881d3) (w 0x1c0429f8b588e03 0x27e06d809f01d2 0x9e406dc4df0f71 0xcc428c40e9833a)))) (q (q (q (w 0x27e04f869c8a33 0x14fe01284611011 0x229a380c4db1101 0x1832394cb4d0572) (w 0x1bc4a7460d84a2 0x6f40f184c08eab 0xdac3b983f4837b 0x1184243475788b2)) (q (w 0x2904384475d888a 0x1cd65ab87348f5b 0x1b82404c4750da5 0x1a0a40ac679169e) (w 0x1ca42a9481d88ea 0x183437048219306 0x1b84532860d8cf2 0x2226087887090e7))) (q (q (w 0x225e199811302c1 0xd72253c4a71019 0x146244fc273168a 0x11621d0c2fd0742) (w 0x152c36b84c91126 0x182437b86070be6 0x17dc36a48938956 0x2c0433848939126)) (q (w 0x1d5c36b48b58bee 0x7ac025822b116a 0xd6418f81a5048a 0x1604149832505ae) (w 0x12ac30385f30c22 0x21ac0ab810901e2 0x27441d08a1f021e 0x27c10f8165031a))))) (q (q (q (q (w 0x2ac44c0832f0346 0x7dc0d147579302 0xb340b1831f0146 0x1b8a46ec9c10efe) (w 0x84429084c90a96 0x24fe14c813b063e 0x2374004813d1061 0xb7418d816291bb)) (q (w 0x23724a7c1c5130e 0x3c40d1894f127e 0xbdc1a883551126 0x182437b875705be) (w 0xe840b28a1f0956 0x6344e8821f065e 0x26045584757813e 0x11a41c187349127))) (q (q (w 0x224c055880d08da 0x5944e887570226 0x87c04f83a1031a 0x1a0c4e486c88eaf) (w 0x224e45a88430ce2 0x2a021d6c1e90759 0x87c37248b58226 0x24fe2b389a68dcb)) (q (w 0x29ca4a7c18b15d9 0x33c3bd495985f2 0x59e19e81668ef7 0x2aea0a3c1a1028d) (w 0x159c38e4983833e 0x1ec619b87b08e3b 0x291a12bc33504ad 0xcec3ad49a78562)))) (q (q (q (w 0x1f6619a87d88eb7 0x2a7a4e4c56915e5 0x6340a349db819a 0x291e19e8aca828f) (w 0x20a238ec3370e39 0xe9c45b48298ac2 0x158e2b187d8874f 0x27223ecc33f1591)) (q (w 0x9d420948b78672 0x26a619f89a88827 0x1d5a4e4c33b1651 0x27323abc09f031e) (w 0xd6a539c879065e 0x21e41978a73128e 0x9e4542432f8eae 0x1d5e4c08359063e))) (q (q (w 0xc443dc8b270f3d 0xedc284875706a6 0x2034449856d0096 0xcbc4c089d110d6) (w 0x287c0c7818d02ca 0x56c078821f0742 0x1d5e04f810f02ae 0x1e7c449c2110345)) (q (w 0xd541a882cf063e 0x55c3ab82fb05ee 0x27c10f83a1065e 0x2d9c47a86788eaf) (w 0x9e40e448f593a2 0xc440b1835914a6 0x29ce16d82d90636 0x1f5c33c86590da1))))))) (q (q (q (q (q (q (w 0x58c18f80630532 0xeec3f682dc8faf 0x4ec18d88f50012 0x1f5c0928159027a) (w 0x1e7c0d185030422 0xbec17b835506a2 0x1d5c4e8880d14e6 0x87c1d0832f143e)) (q (w 0x27c0c7818d02ca 0x275c460882e8eaf 0x274417d83550156 0x6343ab811314e6) (w 0x27c1d0832f02ca 0x9e40d1432f843e 0xd6c1af83250743 0x1d5e43c89d310f2))) (q (q (w 0x21840b0432f865e 0x21ca3ebc97302ba 0x2a941e847ed943e 0x5943f688619042) (w 0x87c04f832f031e 0xc9455389129183 0xf9c36848f5864e 0x145c26484bf06d6)) (q (w 0x19d432c86cc93a7 0x18c3b989cf13a6 0x2aa418f82d302c6 0xa04278820b038a) (w 0x23d41ac8245037a 0x181c30585e90f52 0x59450f84ab102a 0x19660c689d1031e)))) (q (q (q (w 0x63c0b28b5f0c19 0x229a306c09f065e 0x132430648a7928e 0xcbc46086591042) (w 0x183610f809f031e 0x18340ab831b05b1 0x94433c460d813e 0x18c0f5822a8cb3)) (q (w 0x4ec32c8163063e 0xb340e288dd0dc2 0x1fb427881a505a2 0x287c5b986110b02) (w 0xbec17b82fd06a2 0x87c0b2818f0c1a 0x21da115c32f013e 0x87c1ad835f14ce))) (q (q (w 0x21aa306c22b065e 0x19660af815d00fe 0x223f6c8890efe 0xc5432c487780fe) (w 0x2d840d1465986b6 0x196430648c1864a 0x572306c22b013e 0x13c416881c50efe)) (q (w 0x71650f8b5710e6 0x112c1ae82150501 0xbec09a832914ae 0xcbc10f81c505ee) (w 0x8ac30682fd05f6 0x8ac04f87ed013e 0x7244e986cc838b 0xdac12281d907ce))))) (q (q (q (q (w 0x1ea4188895f06b2 0x18c303860b0bd2 0x294c0048093139e 0x44c16d82d90532) (w 0x24c5ae818f0e5a 0x5943968a530012 0x44c16c8299031e 0x5644f38a308457)) (q (w 0xa64115860d8226 0x8ae08982db05b2 0x20844ff84bd12bd 0xb6c14982990456) (w 0x8ae0c7811305b2 0x14144dd89950011 0x1cb4089885312be 0x28c2c6863a8cb3))) (q (q (w 0x87c00280070532 0x44c396865908a2 0x163617e82f705f6 0xb7418b805f0345) (w 0x4f409d860d10a6 0x63c0c681130b1a 0xbf41aa82f705f6 0x27c10f822b06a2)) (q (w 0x44c3eb81c5065e 0x199202fc09f038a 0x1614343409f893a 0x236c36641c58da6) (w 0x82c0fd422b8db2 0x16362588640865f 0x2a5a306c32716a9 0x5a449346598532)))) (q (q (q (w 0x1a7433c868b00de 0x84c460416995a6 0x100620089a48d0f 0x8ec529815b0231) (w 0xb5c16d8299061e 0x1db41ac86ad036a 0xc7a3b6c2fb00be 0xc5c0b147d785a6)) (q (w 0x7e411a886b05aa 0x55c3eb42d58466 0x26f412181bf1472 0xb561aa82d51552) (w 0xc7c18bc2990011 0x8fc0488159012e 0xd644e687d783e6 0x17c356876d05aa))) (q (q (w 0xb5c51382d885ab 0xd545428a011552 0x17a41f247ed84be 0x12ac0e283fd0c0e) (w 0xc7c092880d16ce 0x20404380090532 0x7cc11f8063011e 0x273450f89d102ca)) (q (w 0x2e1430441c58326 0x208633c86e10946 0x287c0e281910dc6 0xb543f6835905be) (w 0x17c356876d02ca 0x17c356876d1496 0xb5600088ec838b 0x7160e2876d1291)))))) (q (q (q (q (q (w 0x8fc1668159063d 0x1e7c0d18211047a 0x1f4c3c1826d05ee 0x192a3f6c6ad0edb) (w 0x2bc29284c913a2 0xb7c17b81a3163a 0x1ab40c98b5104da 0x1f4c0b2805f0fda)) (q (w 0x192e3718a1f038a 0xb3432c886f063d 0x68c108823d0c96 0x1e0c13682f70f3e) (w 0x17c0e287d30d5a 0xbdc4da823c8c97 0x1ab43c181c104da 0x714325805f0fa6))) (q (q (w 0x25240da8912838b 0xd4402f86ad0c97 0x29143cf41c5838a 0x252453a835a8fdb) (w 0xbec0d1487384ca 0x20141ae835f064e 0x17c0e286ad10e6 0x21ce0688118838b)) (q (w 0x1ab2460c4730dad 0x94433948dd80be 0x24451848ed8db2 0xa6416d8a6b037e) (w 0x23d608988b50156 0xa4c4d2c1b50345 0x273654482d905b6 0xd541a887d70345)))) (q (q (q (w 0x44c4e682f705f6 0x27409a87348faf 0x25cc0b0815d112e 0x71408988f50fae) (w 0x2d1c18f473591ba 0x268455582d70466 0x9ac1a98193150a 0x27c23ebca8904ca)) (q (w 0xc3c0da823b036e 0xb5a0dbc299150a 0x64c19281b7134a 0x7143eb83590652) (w 0x6de46e8a890e6a 0xd7c187c3250ed1 0x237410f81b706b6 0x1e5c04d8008836f))) (q (q (w 0x28428289948ed3 0x8f40df82d110a6 0xbdc0c986590ed2 0x7cc11f835d05f6) (w 0x8fc04786d08faf 0x1bf40f987d707fa 0x59437086dd0346 0xbdc16f89b306ba)) (q (w 0x6dc3718a7505f6 0x6de39a88dd038a 0x1bf617d81bd0829 0x6de0db88dd1496) (w 0x1fb428188eb09dd 0x1cd63a38a090a4a 0x68c4a4876d10f1 0x9b456c82f705f6))))) (q (q (q (q (w 0x1d1e094868a85f7 0x9b439a808f0f41 0x281c368473585f6 0x1cd439086030edb) (w 0x274434e87470326 0x71446e82fb0e9a 0xd4432541c5836e 0x28409c831e8c97)) (q (w 0x19640df82cd0ed2 0x224c0c8823d047e 0x1e0c521879f038a 0xbec136864b0fa6) (w 0x6dc3ab81b711ba 0x105417b89b4838b 0x7140e0823d0dfa 0x6de0db88dd04da))) (q (q (w 0xf720e2c85f1079 0x11cc36942f780b2 0x14dc0bc42fb8dbe 0xf7614c8aaa82f3) (w 0x1b1a325c481170d 0x1bf63568659866e 0x1dfc0af4735836e 0x5940c58b5a8eaf)) (q (w 0x46443b8a1f0eae 0x20ac0db828305b6 0x61c34847698e6a 0xa640e2479f82e2) (w 0x1fc33647698ed2 0x5940c2818702be 0x1f5e50f88148fa7 0x65240ac94f16b5)))) (q (q (q (w 0x2de05b80b5009e 0x1b4436b86ff0d39 0x7740e441958106 0xfdc0ca80b705b6) (w 0x2440a8ac30232 0x1bf435687690fae 0x19b20cac1b7143e 0x2e1c17a81dd830a)) (q (w 0x5943cf875710ee 0x287c0db86fd032a 0x6dc42e86a0832b 0x122c34e46ff8532) (w 0x65437f87a50dae 0x1da609d89028dff 0x65437f81650f3e 0x42445c4195836e))) (q (q (w 0xb7c39a864a8dff 0xcb418f4195832a 0x1f44121828705a6 0x4f404881f91372) (w 0x4f40b1815f0332 0x6540db80090122 0x17cc47f86d68faf 0x62c4e884ab0c0e)) (q (w 0x287c0b1815f01e2 0x6543eb808b13e6 0x20ae19c86c68faf 0x6dc3eb88538d3a) (w 0x58c04588208faf 0x1e94084813b05be 0x6dc415869d0fae 0x1d5a3ebc195143e)))))))) (q (q (q (q (q (q (q (w 0x1da43cf8165137a 0x192a3b4c1650f3e 0x1f5c325c6c705ea 0x6560ca81b70ed2) (w 0x214a3b4c18b1205 0x6540db873511ea 0xa64086863a832b 0x6dc0ca864a8e6b)) (q (w 0x192e24e85f6832b 0x287a3ebc08b0331 0x1fc0b1482191ea 0x1984338485d8efe) (w 0x4ce0998a628cc3 0x19ea42fcb430d21 0x217e42f818102ee 0x225e35e81770d25))) (q (q (w 0x1af2099c1870265 0x65437148eb94f6 0x2656048872c832b 0x224d2c1090f01) (w 0x236c45149bd929e 0x17cc33680930eee 0x21740b187750bd2 0x192c25580f10c0e)) (q (w 0x192e3608007093a 0x1904144873d063d 0x15b40b1804b01e2 0xecc1f146418126) (w 0x190435e89c307fe 0x1afc21186c10962 0x192c33f894f0cda 0x1f721f1c6bf08e6)))) (q (q (q (w 0xdac22c86a5066e 0xfcc2eb85f30dee 0x104430886070c12 0x3c450f81990956) (w 0x6dc049815f02c6 0x12ac3b188a28c13 0x2bba320c7ab0d4a 0x18263048641066e)) (q (w 0x7e42d48adb0331 0x19044e886088c83 0xbd43d84609836e 0xcdc2ae86610bae) (w 0x58c0788a1f0d5a 0x18e2320c94f0126 0x1a8c334836f0766 0xcdc35387ab0d4a))) (q (q (w 0x1136226814a8c73 0x2c441318a930345 0x15b432089b90096 0x6dc1f186090126) (w 0x18e43d64641832a 0x2a4c3e889f88c73 0x18e40fc80911372 0x182450f894f0c82)) (q (w 0xf8e0ca81b707c6 0x182619b86310f61 0x29421f1c3e30d39 0x18e621783650876) (w 0x1cb408980930fbe 0xf8e1f1869d000e 0x19fc23981290b09 0x176a2c2c3390d7e))))) (q (q (q (q (w 0x240408280ff06da 0x126c36e86d711fe 0x17ec017880d0932 0x1b1c46083390e42) (w 0x177a1b6c3e3036e 0x177e1f983f106f6 0x93430482df0ea9 0x19e404185de8c83)) (q (w 0x16ac0f68b3e8bbf 0xecc41484f509f6 0x142c25885df0da2 0x196c31087210e8a) (w 0xfdc36386410dba 0x203456184990936 0x6dc0a686a10d5a 0xdb41f181950902))) (q (q (w 0x177e040892a86db 0xfcc0d2836b0e19 0x1b743d680950486 0x7e42ef8ac307ee) (w 0x6540db882b0902 0x1cca1b6c36d07c6 0x6dc35080090212 0x177e39a800887c7)) (q (w 0x14c41c885370b7d 0x108c22a80b90a56 0x1b5c36e80090962 0x203456184990936) (w 0x197431f87210bf6 0x2c1222ac2bf1182 0x177c22a452b8846 0x58a1f1c36d07c6)))) (q (q (q (w 0x21ac2dfc15d0fae 0x16160db85850d3a 0x1b4433c83ff07c9 0x293403187848bbf) (w 0x26940b186790da2 0x1b5c00481090ed2 0x1b1c19c869d0b0a 0xce434e8821036e)) (q (w 0xf8c1b681b70d8e 0xc7c11987ec8b0b 0x6d43fa81a30562 0x43445c829907ba) (w 0xdb40db85850012 0x11542c2c19507c6 0x8141a5445586da 0x173c24d8535069e))) (q (q (w 0x160c406870f0e0a 0x1c3436045358d8e 0xd3c122879a8c83 0x10a41b586410c62) (w 0x14d4236846708d2 0xb7c08688b9034a 0x22e40da89d707ba 0x161422a8009021a)) (q (w 0xdb40ca81b707c6 0xf8e31c87e086db 0xfbc1b183cd0fe1 0x6d411e44558ca6) (w 0x1f241f7453584d2 0x1a7449d86c687df 0x16164e884ab0e8a 0xdb40db813d0272)))))) (q (q (q (q (q (w 0x4ec09b85848c63 0xdb40db86310012 0x1042b6436d8902 0x1f4c00445858092) (w 0x6dc3cf81651206 0x1f8c004463186da 0x1e7c0b281b70266 0x18e61b681b70c62)) (q (w 0x19b2320c4b114fd 0x22c0c4867f02fe 0x24066813102c2 0x18c43cf81650266) (w 0x4ce31c836d036e 0x23fa0bfc41107e5 0x4cc371436d943e 0x1076212841c8c63))) (q (q (w 0x26d2212c1e1050d 0x192e120824303c2 0x26fa330c00512c1 0x7d40d14669800a) (w 0x9d45bd41f58b5a 0xe0c48b89748cff 0x1c1607d8ae08d43 0xeea399c11110e1)) (q (w 0x252c0b1473d8006 0x19ac49f86b68eab 0x136c45847778d62 0x13040ec8a028f0b) (w 0x1eae560879b89b6 0xfd23e8c28b0f7d 0x2640b147d38776 0xc223f0c1110faf)))) (q (q (q (w 0x1f6c35747e3900a 0x5cc0b586648fb7 0x1fc61358ace8ccb 0x127e1b18365093d) (w 0x16ca410c27913c5 0x1ffc4f145b3835e 0x9944f147ff8606 0x21763a881509057)) (q (w 0x2d920eec18703b9 0x278a438c16515aa 0x206c34e48c184ee 0x59a40dc6d10d16) (w 0x6bc33541678252 0x67406d48db8ce6 0x13c02d81fa81b7 0x112e0cb844a80b7))) (q (q (w 0x131a262c1b90989 0xfa2481c3890386 0x7e4004492b8766 0xd6c403802a927f) (w 0x3dc34b402b86ba 0x6bc35b4807835e 0x11243fe49618db2 0x27dc07888568893)) (q (w 0x2c8242bc3fd0fb2 0x5f433347518ea2 0x5dc34d49a58cf6 0x199633289a4936b) (w 0x2ada4d2ca2505b9 0x1c824dfca6909b6 0x139c48449c3966e 0x273618088d49213))))) (q (q (q (q (w 0x1a3a4e9c5fb08b1 0x72a359c6b30e0a 0x250411f41cb803e 0x1e0c3bd4705847a) (w 0x2a6408c81a3064a 0xcc454282d91432 0x5524a0c2fd118a 0x7433449d780de)) (q (w 0x11ec23f85e08cd3 0x11fe15a830488f7 0x15522eac5d5095d 0xfca4f8c2f91446) (w 0xa545554a018106 0x436086879c852b 0x235a3cec1151231 0x235e2ac855509ca))) (q (q (w 0x12b217bc50305ed 0x15621fcc3f90936 0x288c534491988c2 0x1c08c4a2385f2) (w 0x2ec2ed4a258006 0x7444b440bb886e 0x8b405f8037002e 0x16040aa8153045e)) (q (w 0xe9200bc2a50b3a 0x1ec210bc855042e 0x62c0ae44378baa 0x75c26b45d5826a) (w 0xd3c00b834c89af 0x160459940178bae 0xdac22c47b18bae 0x215644081b688b3)))) (q (q (q (w 0xc7a4b4c5c9148d 0xcdc5924a2783d6 0x165c2bd8a46948b 0x295e09986c494a3) (w 0x1ed2533cb1514dd 0x6fc18b4a6f8472 0x123a539c2db05b2 0xb622fac5f50f0e)) (q (w 0x7042634a7585fe 0x2a7e0e18a389503 0x1ed2551c99b02c5 0x10624cdc99b004e) (w 0x4444314aa58166 0x2aae2118636954f 0x125255bc5fb1201 0xc52f4abb8846))) (q (q (w 0x234a52fc1fb1022 0x194c45689970e7a 0x234e31585008e7b 0x10aa3edc91d0fb5) (w 0x108c2484a0b9416 0x2b06211845a8923 0x1f4a564c2df0e5d 0x1f4e46c80270006)) (q (w 0x115a0c1c1830c11 0x151207cc47701f2 0x151632f872f0f52 0x1cba565c5fb08b5) (w 0x25ec32d4acf849e 0x2256194889492f7 0xc7a568c4110a45 0xacc154814300b6))))))) (q (q (q (q (q (q (w 0x5c43418695026a 0xc94135835b02f6 0x1a0a02dc165100a 0x9dc1ae832902f6) (w 0x5944a6805b0346 0x2006400865e80b7 0x2bec02d81870d7d 0x253604d899a80b7)) (q (w 0x1562487c2b1121d 0xd6223fc55108fe 0x72c11e45518602 0x35c14d41cb847e) (w 0x2b6620384ac9337 0x2c5256dc3fd095d 0xfb42614add8386 0x1352261c2410a4a))) (q (q (w 0x173412044d583aa 0x1ee22e6c09d1032 0x2b860e58705033a 0x72a160c2c112f1) (w 0xfdc3844aed9406 0x23ee47d83f295df 0x2002579c08d07e5 0x1ddc35748018766)) (q (w 0x23ae21188ea8eef 0x29ee358842314f5 0x11be23784710bc1 0x1f762e786490fb9) (w 0xd741ad81e11691 0x12bc3b188fe83c3 0x96c377476388ea 0x2c061b7882c95f7)))) (q (q (q (w 0x1cba546ca8d1551 0x261c3c84aa9848a 0xbe417f81a2960b 0x184c23687d4961f) (w 0xdbc258865d1602 0x2c0615c81a28fab 0x2c7e3de88530cb5 0x17d648084230be9)) (q (w 0x214c3de872f0d21 0xc261848358964b 0xd7a114c24f0451 0x1a1e17e88e10d0e) (w 0x256a470c2691289 0x2c9e04e8823008e 0x2c9c39681f910b1 0x27417c8a770006))) (q (q (w 0xeac2764b27833e 0x2cce03787989653 0x275a59bc2e90591 0x26bc36849d782e6) (w 0xb3c0f187069673 0x203c08c48819102 0x2a540528a8b07a2 0x68c4648a891302)) (q (w 0xa4c14c885b1102 0xf42052c2cf003a 0x260408c8461098e 0xa4c14c81a31512) (w 0x294167801d05a6 0xb3c5b08706814b 0x28a2052c0a507a3 0xb3c1498ab903c6))))) (q (q (q (q (w 0x273c28b485b85a6 0x1a740aa85990f52 0x91437084c10992 0x18c0788415137e) (w 0x26b442987bd012a 0x2cf2040c0810122 0x2ae427683650756 0x166616783ab8526)) (q (w 0x1664440c9f90479 0xb3c149885b0102 0x24405281f905a6 0xa4c29a88808103) (w 0x14d618c8242814b 0x1ef434a87d50d2d 0x1ef44d4859990a6 0x1b2c29586c88fab))) (q (q (w 0x1e7c54a835e90b7 0x2c62440c16516ca 0x166434949f9962e 0x18fc3da885a8b33) (w 0x1ef426387d50cba 0xb4c078828910a6 0x2204012811514a6 0x28a61678317021e)) (q (w 0xb4c51485350d59 0x28a618b82cf14a6 0x8ee2d68ab30475 0x1b4c40486fb0ce9) (w 0x2a5402f85650d32 0x4544a086ad0e0e 0x28a411d810f1102 0xb3c169831714a6)))) (q (q (q (w 0x2b4c35645ad8526 0xa4c514823b0b5a 0xb3c529810f05a6 0xdbc560423b862e) (w 0x1bee0fc80a48b5b 0x1a12383c8ad0231 0x1c8c31e899f0252 0x250642987bd163e)) (q (w 0xa242aa853310be 0x26fc28c869d01e2 0x8ec16786fb0526 0xedc4d1499f85a6) (w 0x87428e82f70f46 0x140c42f84a10826 0x267c383836700b2 0x1a7400180f10532))) (q (q (w 0x139c0d181f70f7a 0x146442986ad1572 0x244c11d86fb137e 0x16614982d3059e) (w 0xbde58b844d1541 0x1c1c1b384130895 0x16402a82f70aaa 0x14640d1831b1226)) (q (w 0xa6455c89bf09ce 0xb3c37d80030526 0x52a02cc2d30476 0x15424389f9088e) (w 0x16409e8113065a 0x139c0d184e50476 0x104e14982cf1572 0x2d41dcc4110771)))))) (q (q (q (q (q (w 0x56c0cc804d04f6 0x11365ab880c82b7 0x62419b88430d49 0x56c06e844d0d8e) (w 0x1bec078829313a2 0x1ef4089813d05a6 0x14641d6836701bb 0x16400182d30df6)) (q (w 0x139c0d1823b03ee 0xb3c14989bf1572 0x1a9a0adc41308da 0x57a0c4c6a50b1a) (w 0x56c01d80510332 0x139409e8413090e 0x44c16986fb0a32 0x139c0d1823b00b2))) (q (q (w 0xb3c14989bf1572 0xee01d815e82b7 0x18fc36b84230a5d 0x2442209c7bd0cba) (w 0xa2406e84130cb2 0xb4c37d8519075a 0x155455083670a66 0x68c01d81f702b6)) (q (w 0xc4df813d09ce 0x44c14982cf1572 0x14640cc823b00b2 0x26fc11d82d30df6) (w 0xbda01dc2cf0526 0x13206ec32d00aa 0x1fc02880b50772 0xc1d6813d04f6)))) (q (q (q (w 0xec14981a303ee 0x1554550836701ba 0x2ae427381a302b6 0x16409e82cf0526) (w 0x59440a403b8476 0x196409e809302be 0x11b404987a70f7a 0x1b4c2c686d880b3)) (q (w 0x16406ec05f0aca 0x11b401d80f10512 0x44c11d8003132e 0x56e049879280b3) (w 0x3721dcc17500bd 0x264c2ac40dd8512 0x104c57783f28827 0xb3c06e87bd0cb2))) (q (q (w 0x24c0af81650006 0x62402c803b027a 0xb4c11d815b0226 0x1c8202cc28901e2) (w 0x2d7a06ec7bd0cb2 0x37202cc0590226 0x1a92209c6d713a6 0x27445af84130bea)) (q (w 0x1ab2141c283129e 0x87414183b98772 0xebc01f83b70a0a 0x284c0cc421d83ee) (w 0x14610a805500a2 0x57c0cc82830169 0x1341d78003075a 0xcb410e4283827a))))) (q (q (q (q (w 0x4f40af8051009a 0x872209c1f70126 0xfac2098283064e 0x68c0fb8051009a) (w 0x131c260884906d6 0x24c0af815b00b2 0xec16980f10526 0x14611d813d0226)) (q (w 0xb4c16789c10755 0x8ec089803b0006 0x2c8c369405987a2 0x18fc42d88ff00b6) (w 0x196406e865d0bf6 0x27045af87bd0312 0x164089800301e2 0xb4c11d803b00a2))) (q (q (w 0x24412140518512 0xb4c028805983f2 0x250434940518476 0x8ec0fc8a1c81bb) (w 0x87624e882e8313 0x20611d80810311 0x1ab20c4c43f085d 0x14444042838102)) (q (w 0x180434c43d1859e 0x1554236880c87d7 0x2b4c24b8b170827 0xb3c1e8828300a2) (w 0x3b2226c03b02ea 0xbdc0a58555088e 0x1662076c2930532 0x155421f84650f46)))) (q (q (q (w 0x13c38383691346 0xa6409c80ed00ae 0xa0c0288ad301e2 0x113401d817507a2) (w 0xc27484e3071a 0x2ae40f183590476 0x1f52027c2cf0526 0x2a2c48580dd08ca)) (q (w 0x2b4c4e884130a66 0xe341ac804f02ea 0xa2427181e309d2 0x14411d800301e2) (w 0x2ae401d83d10506 0x2cc2027c293059e 0x1f641f540dd90ae 0x1b44569807b01ba))) (q (q (w 0x3c429f89d10d3a 0x3760018119098e 0x37409c805501d9 0x113402781a30756) (w 0x8ec16982930532 0xa0c16780510076 0x93c363404f87a2 0x6242aa40558dc2)) (q (w 0xc4402740dd91e6 0x3b625884b4809f 0xdac32e86130dba 0xa0e4ba81188273) (w 0xc441ac81e30756 0x13c01d80031572 0xb3c169823b00a2 0x1a7217bc2990526)))))))))) (q (q (q (q (q (w 0x3c4031838d8f46 0xbdc42987bd07a2 0x102c05b43eb80a2 0x119205bc0030e0e) (w 0x2ae426480b70272 0x46406e88530f7a 0x24f434e40b78006 0x78c0f480b7071a)) (q (w 0x8ec07882990756 0xb3c55c87bd07a2 0xbdc42986ad0526 0xec040804f00a2) (w 0xb4c14c828307d6 0x144027823b0006 0xbfc2738ab88077 0xb6c5588b02809f))) (q (q (w 0xa4c0d182ff009e 0xff4510404f8076 0x54434c40519012 0x2de2eb859d0e3a) (w 0x144208cc39709ad 0x252a09cc391072a 0x7a601281f912ce 0x181c21185f308b5)) (q (w 0x205c40e849d095a 0x7a4004810b0dae 0x2742ad80f1004a 0x255c0c6816506d6) (w 0xcd4363869d057e 0x4ec4ce800883d3 0x2740f481630eea 0x1a743f583f71006)))) (q (q (q (w 0x7cc432835883d3 0x106211dc23f1292 0xedc4b6826d073e 0xa0e004811d1372) (w 0xc167c0250f69 0xa0e0c7809d0506 0x20644e8836b0f11 0x3c419a86c7031a)) (q (w 0x42c36b8957000e 0xc4c11f42f7857e 0xebc17b8282873f 0xcd436382bf12ae) (w 0x4ec4a680088507 0x27414181630eea 0x183c368869d03d2 0x19642ad805e83d3))) (q (q (w 0x7a60f486ba80bf 0x18c202fc6ad00be 0xb440cc8a931572 0x56c39f879110b2) (w 0x43c2ad813d03f2 0x2740f4886b0226 0x1c4a141c05f0d3a 0xbde2a98997088a)) (q (w 0xa0c3c085d302c1 0xa0e02f869d013a 0xeae4ac896b164d 0x27459382f710a9) (w 0x6dc17e8a770006 0x288c3748a7c85ef 0x7040258aaf13e2 0xeac08982f70f22))))) (q (q (w 0x6dc17e8a7703ea 0x7a42ad82830f42 0xa0e02f869d013a 0xbde02387910b09) (w 0x70455780b30481 0x156431843ab8f22 0x2cc1688937132e 0x12c3b5824310b2)) (w 0xbdc39f83ab0ada 0x156c087811310d6 0x3ab813a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(11,8782600290678562532121020840796174),(13,62871485216827956612153484),(20,693273021172001792512732831754),(21,614090802156015483349516943504),(29,136901480046743),(39,136901480046764),(40,1080981572138246225),(42,131954280636463),(44,96218408804491),(45,14362001441),(47,95662746624030),(62,23575750664013640577925126),(64,1121496924543115415),(79,85771571404816),(82,8892154900677848809638),(83,117659959279767),(85,118209916428351),(91,71949333441372147768217701629982621718),(93,28110329535413350150782982),(105,828762947421692051),(109,132506654736553),(110,136903359135890),(111,136905573728361),(116,132506654875817),(118,196819561537606),(124,1540297598853333023),(134,972895731307700371),(140,36271648864106050285371436),(141,136903627759817),(143,10551929453568162258958),(153,9150620989088540393593),(156,13577380161132188737607),(163,7121258451406152687760),(167,316938947219255821704282751007),(173,932341341274497163),(179,157233854013469),(180,1288116365316718639),(182,86871888756769),(183,1035914782559445025),(186,1966209),(188,36574323054390371930439724),(191,1085481322938507406),(193,576496490189807633),(196,16443400338),(202,9150666050926625734784),(205,222104838832168),(212,31131758528153741401669642),(213,13208413748962376736809),(219,136352395354240),(222,127005875380393),(226,8486331036855090684078),(229,8486322025807343861928),(238,12886081569),(240,869298094256513184),(242,136903694803081),(244,100060793135134),(248,1697298636805591089158),(250,7121253956603356496011),(263,12214329391),(267,1121528813870252205),(270,576504736929546269),(276,91278068637833224842985510),(277,827016490278240978391219429393),(285,9187347840204207882382),(299,96718788228417418722279441),(317,132503232192657),(321,932324292937900062),(322,126456722907200),(330,968375087236817043),(352,59822521210098784730594229708680224808),(359,932328145524179079),(362,1992482575180009390086),(379,529900905477604360850783690886),(381,1117024663345430617),(387,136352328261814),(388,74960522106096258303525032),(389,136351858475181),(390,100616790917270),(391,106115557105710),(395,100617327558790),(401,274748167525040156),(407,97318457401482),(408,1121528811319910569),(409,87420973490319),(427,136905372475561),(432,220457719136328),(438,1540367426364563478),(443,846849518089030855946956030024),(444,827042477460455760500823244872),(448,127008090284233),(453,7896161342680993431751),(454,5829747622131529859086),(463,103915661418638),(464,1085473625149415596),(466,1121528813870252208),(467,16711819465),(469,62568663461605393585807423),(470,15637487750),(476,131954348843182),(478,12215238719),(480,576503087662104602),(481,1504253408134668358),(491,15906611372),(492,995390085313699978),(494,118209849516179),(497,8486470661086043586694),(498,183623811194894),(503,1085484072322023622),(508,1585337442880823328),(512,100949475365900790123339790),(513,34155253821948813988233265),(518,1121528814205788361),(522,1040432681274704047),(526,3210107309380807507974),(530,8855301948225745158288),(537,13726043988679308247090),(539,316939249376860688774806634513),(548,75264487744115471537578184),(549,3894688163763383785316653089292428),(554,9150670554527931424966),(556,1540340479873966102),(567,224306345467980),(573,27381145676),(575,9187523502581048852648),(580,846778446919319706),(581,576508585220243487),(584,190221686333466),(591,1810633),(592,1810588),(593,1585329197147226129),(595,72543149938068035606347838),(596,414378999843053600),(609,72846340961476934196650150),(610,1121523314097250473),(615,963870385950048399),(616,11806425149669825175584),(618,33853797224871843798065196),(619,36271648864101102483046444),(632,1117024664486740134),(659,1085495067303846033),(661,203416564064306),(666,98418036097166),(668,8855432564711244300430),(671,119310837670039),(674,2596448044912359161173876716994592),(680,1121502422705283248),(686,28992077886),(689,544971292731113504),(693,213856219643910),(694,8486466158039661658246),(695,216055242899462),(696,9187564045974489211056),(697,213308745809960),(698,222652312666118),(699,224851335921670),(700,224853617901608),(701,3449143),(702,2596428235151315392007591835336736),(703,3514655),(704,3547439),(705,27717009470),(711,3514649),(712,3547417),(713,3383583),(717,4722645723640808816654),(718,3547423),(719,216057524879400),(720,218256548134952),(721,220455571390504),(722,3187015),(723,2250736989464842010634),(724,788217906391629963),(725,218258695880776),(726,1540287703248658454),(729,38689426536200734379425806),(731,2596428235151315378489095767769102),(733,3186995),(735,7084337941660902310038),(737,3383643),(740,3547447),(741,16107307089),(742,74961997931187249117126794),(746,87421711728785),(747,3547457),(748,193524852006992),(749,3099395317538511470598),(750,1562793056464879630),(751,183632267444238),(752,224306009833544),(753,9150670554527931400392),(756,3383631),(757,23287824446),(758,576504738070642702),(759,22482518078),(760,3514703),(761,3383639),(763,4722780862419713654806),(765,3514711),(767,194069976989770),(769,3514715),(770,576511335341875262),(772,4722659247634904252433),(774,106114483216529),(777,3449191),(778,3481959),(784,3416427),(786,3481963),(791,4132561606655254822952),(792,1117019163707097216),(794,7084261359569871495198),(795,576511335341735962),(796,74961887142635313539580025),(797,8486326530506415587462),(798,3416435),(799,3449203),(800,199018517487658),(803,990898031565185172),(805,833264898855452814),(806,10551929453568162258973),(808,1040450275608486038),(809,114363102494918),(810,132502963167313),(811,4722645736836559159318),(812,12885418031),(813,27918336062),(814,28186771518),(815,28455206974),(816,118211392749703),(817,132505044328590),(818,711654512695713825),(820,14429577351),(831,72845455256518530608226440),(835,136902151168160),(838,100067236364351),(847,6715330993791546343470),(848,1040450275608486026),(852,1080959577744744497),(857,117659959279639),(882,1080969473349263407),(883,14832836817),(885,1612398074985767010),(886,2941231),(887,4722659250934311682080),(888,136355548889177),(889,136354877718617),(890,316932297167877614730114940942),(891,3449209),(892,105565331505215),(894,12886327359),(895,100616455315603),(896,9187564043225643098295),(897,8486475169637500305608),(898,8597218666330316988586),(900,576509136184262688),(901,1080990364070625361),(902,576517381850382374),(903,4722911475605067776056),(904,1117024664487002310),(905,977397681265098894),(906,4722875446807511941168),(907,13624746122),(908,116562259992721),(909,91277699689437103546294314),(910,11806425149669892284448),(911,131951865233501),(912,28723642430),(913,4722645723640808816662),(914,153518771299465282552003215374),(915,114363101986887),(916,616568195125877223662843969680),(917,7637848342013284106256),(918,968374535870169230),(919,4722659250934043246624),(920,1085481323408703627),(921,968361891486376071),(922,8486470648443270488198),(923,157233854013454),(924,1121528814205984944),(925,127558852468911),(926,9187514495932623872204),(927,932341340871843994),(928,6715330993791345016878),(929,716152614698401838),(930,3514721),(931,10469236763),(932,963886330949066886),(933,1040449725382910154),(934,132504104452159),(935,3481903),(936,1602463880180344178788912194641942),(937,3449175),(938,7896026206101379858571),(939,87971601694854),(940,2547999),(941,4722830383871055749134),(942,1103501219140788375),(943,1040432131183337622),(944,1117010367546597430),(945,576508586428203030),(946,113810192195723),(947,788217906391597191),(948,6752224489640446550161),(949,932341891634380959),(950,190229336784922),(951,213310893555784),(952,27808540770861508565794848),(953,932332543839166598),(954,96217938968715),(955,911196412064140109638250856502),(956,6936795525814429106322),(957,846772399001231507),(958,87421577412742),(959,10671579270),(960,932341340804694166),(961,1085473625686343855),(962,9187564043225710379214),(963,3416411),(964,414378999440523286),(965,702609926220464154),(966,106114751266862),(967,2941271),(968,1040432130981970062),(970,96768768483467),(971,113811266068619),(972,14508844000472858901004302),(973,136905372786857),(974,972895730905047175),(975,12886196257),(977,4722645723640808783886),(978,101167351980179),(979,8855414550312466382990),(980,3481969),(981,1121528813870039214),(982,7600707147089326882848),(983,1040445877024571527),(984,71948177324236739686803869238558982158),(985,932356736584630410),(986,113812742193290),(987,13356528204431072444458),(988,132506721845420),(989,1085469226834428073),(990,1572993),(991,1918659564040838266886),(992,1918673076490464280582),(993,13872528070708245995576),(994,206716307144759),(995,936862532081139847),(996,132505379938511),(997,87421510336535),(998,13208332681418425950255),(999,103915594293390),(1000,16624611785777044571373574),(1001,616566985941866253940921000078),(1003,932332544376094855),(1005,136352328237113),(1006,1020135437826175646525613916192),(1007,8486470663288824971407),(1008,968387730009702535),(1009,74960522092585459152912544),(1010,1040449725315760270),(1011,118211594215559),(1012,121510599155912),(1014,9150670554525783654568),(1015,8855301946026721869968),(1016,869298093920870545),(1017,968389382498336903),(1018,136352328261805),(1019,932356186828955783),(1020,136904768684244),(1021,136903694032953),(1022,9187577558973267247304),(1023,1121515067424448672),(1024,576520131233431594),(1026,106115020226720),(1027,8486213872887242481687),(1028,131955757547609),(1029,136905573990569),(1030,576511335744389152),(1031,1040450275608510671),(1032,95669055742095),(1033,2066283061724913590286),(1036,932353986262196362),(1037,1558358731372331100),(1038,117658213883932),(1039,1040449725517127830),(1040,1121528811319795872),(1041,114363102093451),(1042,4722780862419378110490),(1043,132506654793897),(1044,1585333594590093344),(1045,1121502421832769696),(1046,4722762847470307754006),(1047,576511335207518240),(1048,932332544376094859),(1049,932356186828955787),(1050,114363102478471),(1051,136904768421977),(1052,8486466158589753508040),(1053,109413756493959),(1054,8486331036855090659496),(1055,10551929453568162258970),(1056,13208413754460270772294),(1058,136904701575337),(1059,127006009647273),(1060,136904701305001),(1061,1044962121505947848),(1062,127007485976711),(1063,1121530463808970968),(1064,1080992019110232231),(1065,12886196287),(1066,1044953873759264896),(1068,576949579437753854169768378502),(1069,13651626560120932646962),(1070,153521491862174761384094679062),(1071,105563720744993),(1072,616566683599667824452074586256),(1073,968361341193633926),(1074,136902151184556),(1075,4722659250934311747616),(1076,69521130771167260804972683),(1077,100615985488010),(1078,188022327492663),(1079,792729753094414482),(1080,869298093920862241),(1081,963886329338454150),(1082,932345738918355079),(1083,716152614832693382),(1084,132504104575136),(1085,30830486416546749686562822),(1086,9187564043225508987080),(1087,118761684885527),(1089,1441218405574623292),(1090,118761684885575),(1091,118761685942470),(1092,824246703410520199),(1093,1085473625686122641),(1094,136904701567177),(1095,1085495067505336465),(1096,123624987840968476690931730),(1097,130304208887976),(1098,106114617417873),(1099,927847086958428193),(1100,118207567044679),(1101,198465338834984),(1102,1747458785142013992),(1103,1085495066498539680),(1104,103916064104594),(1105,103371644007161887487352878),(1106,132506655072457),(1107,9187347844052565721256),(1108,1044962119358202024),(1109,9187564032779745624237),(1110,136903762043084),(1111,136904701501641),(1112,1044962121707339982),(1113,136905372664009),(1114,968374537145278527),(1115,35738154893343),(1116,100616455241875),(1117,1612416766616059942),(1118,16443408573),(1119,9187559539076260069576),(1120,1121502421430042769),(1121,4722830402015615115326),(1122,1121528811319910573),(1123,14564376781),(1124,106115221553325),(1125,819742003734659211),(1126,113810125070481),(1127,127558852731087),(1128,932333094467485841),(1129,1747458235386396716),(1130,1121515068766748853),(1131,9187564034978970435768),(1132,9187564044322335940742),(1133,8486322008206566809616),(1134,106115154428032),(1135,819750800968704143),(1136,1085494515534741673),(1137,8855486620551492485288),(1138,132506722107595),(1139,1085495067505270953),(1140,932353985255563403),(1141,12766074746089203302426),(1142,8855473062466562695215),(1143,1121528813870309583),(1144,127007486042247),(1145,14564352146),(1146,968374536943951935),(1147,1040449725315375251),(1148,1117024664487125199),(1149,7674777888649905578151),(1150,316949224232461206070567043104),(1151,188022394642454),(1152,188022394642502),(1153,127008022847623),(1154,2974031),(1155,136905372786886),(1156,1121528812863496361),(1158,1121523865128206516),(1159,136904768463029),(1162,116008611299462),(1163,972895730300936330),(1164,9187523502031762817175),(1165,136351656386614),(1166,136351656190009),(1167,7711671376794841366666),(1168,968387729405624455),(1169,1747432393037717551),(1170,1819489987075645487),(1171,10551816850933027151886),(1172,87421509361679),(1173,183623744012302),(1174,1085463729074946190),(1175,932356186829086859),(1176,8486322025257252274310),(1177,1085463728604979342),(1178,127558852403369),(1180,990891434562527379),(1181,28723126303),(1182,79167991570447),(1183,96218744242310),(1185,869295894964723857),(1186,1040428282691272873),(1187,106115557064872),(1188,12953559208),(1189,117659959222411),(1191,87421711687819),(1192,1085481323207401670),(1193,1121523865061097589),(1194,134702389682322),(1195,12215124031),(1196,1121523862846480534),(1197,70428415436174596618125454),(1198,15975159617400802197518),(1199,118210788769938),(1200,8855473083357954695207),(1201,98416425255046),(1202,196819561537574),(1204,15975272211790069809183),(1205,1040432681274695830),(1207,8486322025255373201542),(1208,1040440377788973190),(1209,118208238706835),(1210,127008023109798),(1211,8523364149785366216838),(1212,891425031574052344718489354278),(1213,576524529481269298),(1214,4722645732437975711782),(1215,936862535705018507),(1216,132504104665261),(1217,136904701386921),(1218,9187577545776375972001),(1219,15503319175),(1220,127004734316679),(1221,824246153319137418),(1222,828762947891486858),(1223,136905372786854),(1224,14832722058),(1226,7932924206644854997131),(1227,1035947225669755014),(1228,720663362090942603),(1229,116010692018355),(1232,968374537145409671),(1233,927828394320977935),(1234,7932924208295196278922),(1235,103916131229846),(1236,4722722293080878473238),(1237,864770297587572767),(1238,105563720646689),(1239,1504264403250921486),(1240,7600923336362504347663),(1241,106115557130408),(1242,1116979577060073505),(1243,6936809038262578765978),(1244,96768768598155),(1245,968383331963191431),(1246,716158662213771398),(1247,1121528813870055604),(1248,1040449175492542598),(1249,4722645723640808841230),(1250,6936795525814429106327),(1251,15503507527),(1252,4722830401465322233903),(1253,126456051818550),(1254,1121515068766822581),(1255,131955220938833),(1256,1278045),(1258,136349911556124),(1259,86440594458424585733980177),(1260,106115221594272),(1261,10403111055),(1262,183623811194950),(1263,968361891486474387),(1264,846776247157735571),(1265,1121502421899878560),(1266,12214329375),(1267,968365739173101703),(1268,127005405601927),(1269,6752296552182353936526),(1270,12684951709),(1271,7084401003601362952336),(1273,87421577478278),(1274,75264672256597150561362087),(1275,1585329197416046624),(1277,12886392895),(1278,9187577558973266985127),(1279,9187559539074112323751),(1280,936862535235281035),(1281,136905372336297),(1282,126454441205790),(1283,190221686267930),(1284,72846488427326089379168412),(1285,8486475167988299972808),(1286,131957033476281),(1287,10604478497),(1288,136904701239465),(1289,1121502422369697965),(1290,69521389052606440527167622),(1291,2031745),(1292,1121502422369714342),(1293,4362526768),(1295,16644751449),(1298,117658348609675),(1299,103366039650347),(1301,963857189796782110),(1302,132504104632497),(1303,128104850071694),(1304,968374535870070918),(1305,9150454358654328373421),(1306,113812943519882),(1307,128106460790951),(1308,87421241901190),(1309,130304812941480),(1310,7600878300365559554063),(1311,1121523863517585588),(1312,13825605713),(1313,869298094457921712),(1314,508942496047685664),(1315,11437373169657520111647),(1316,963879732268687506),(1317,9150666051476381884584),(1318,126457662332999),(1319,1040446426780582031),(1320,10588822942266880737311),(1321,101167351849095),(1322,10537361542),(1323,74961887183172657988239424),(1324,75264635363083714307678375),(1325,69521130766659259036942470),(1326,569517103240364572985693126790),(1327,8486466158037782855851),(1328,75264635363083714307678358),(1329,105563585773601),(1330,136354877808745),(1331,7637740269920173834383),(1332,1121530463808970936),(1333,6789226074074862731402),(1334,824246153117843594),(1335,7637843855460718141578),(1336,113811198722191),(1337,828762948495392906),(1338,1121496924475957398),(1340,824246153319178382),(1341,12766074740591645081626),(1343,199018181943338),(1344,127006882062511),(1345,1085473625753387183),(1346,100617327837352),(1347,12215107647),(1348,106115221545133),(1349,16443400372),(1350,58337607600940520966512787),(1351,604178819176509683061008597138),(1352,1612355194636263494),(1353,824258249020907659),(1355,869292596027170963),(1356,828762948294205575),(1357,1121496924073296038),(1358,8006783231187345358982),(1359,8523183983808495141006),(1361,788221204926480526),(1362,8855378519866314465441),(1363,118208171532426),(1364,6530723898583773806624),(1365,576511335677280282),(1366,1040432681274720431),(1367,114363102224523),(1370,1040437628540108969),(1371,235851150450758),(1372,136904768422068),(1373,190221350682650),(1374,8523364137141049614495),(1375,8486430115490425069607),(1376,188022327394326),(1377,544983938792669216),(1378,9150620988537844391975),(1379,1085495067438227601),(1380,6825871803763126566944),(1381,1932092074401251350),(1382,50179614501320403205255507223513284614),(1383,38689795484596856347287584),(1384,1085497266461343889),(1386,869298093920878737),(1387,828762948495466634),(1388,12987084350772409008145),(1389,12987084350772140957728),(1390,1040445325121503367),(1391,9150666051475844939918),(1392,8892366571509669814442),(1393,1040445877024596103),(1394,788217906391629969),(1395,233653469462570),(1396,1040449175492542607),(1397,932345739992227975),(1398,75264524637582175795273898),(1399,941322696770699296),(1400,9187564043776405405867),(1401,936862535235395729),(1402,792729753094307879),(1403,1751930493697449994),(1404,1085473625216540847),(1405,38689795484596856615600145),(1406,1121502422705283232),(1407,1823983689688825871),(1408,134702859387048),(1409,9187559539074112315559),(1410,1040432130981970055),(1411,38690090848697359413002288),(1412,576514633339748394),(1413,576517382118817834),(1414,7261399777570449922909246547361830),(1415,136901614297260),(1416,932341341543014539),(1417,1121528813870096557),(1418,932341341542989959),(1421,1121528812259319953),(1422,96218878451854),(1424,86441110967258649668608022),(1425,4722875438011351810080),(1426,7084261323835139424286),(1428,1080992019110371496),(1429,53174150319632040882461218977415028768),(1430,7600923328665922953231),(1431,995410430440046736),(1433,14508844000472858901004305),(1434,1121528813870317752),(1435,11437274093764252844054),(1436,1504315532823314446),(1437,792354165414479504619965112352),(1440,132506721951920),(1444,98967926169768),(1445,1612345848115945519),(1446,1080963428250927248),(1449,106394622638968623977955360),(1450,869298093786652817),(1451,10470162465),(1452,2031705),(1454,12987624833858474606624),(1455,1753177),(1457,106394622792125096169013280),(1458,10604380193),(1460,131951865233441),(1461,9187582049927437025461),(1463,66498041350774506225090708),(1472,13825351761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514915,get4 s2514915 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514915 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e044f581bf1471 0x1a7414183ab013a 0x17e36881e900be 0x21620f4ca9d0f4d) (w 0x7a442a88bf0236 0x8c0e0823704d6 0x1ab452c853b036e 0x156c1928359036e)) (q (w 0x7a642982d10e9a 0x27fc141c1c10d59 0x156c06681e9036e 0x534429874d067e) (w 0x7a616886d100be 0x6dc51f81df1291 0x156c0f4831f064a 0xb4c02f814d10a6))) (q (q (w 0x2aba1d5c31303d3 0x1dec14080090166 0x764119820b0d46 0x7a41d5835b06b2) (w 0x1d3419f802305a2 0x7a602f814d10a6 0x214c2ad8a19036d 0x6da1d5c05f029a)) (q (w 0x534429855b0076 0x7a41d543d180be 0x11844cb41e987a2 0x5340f48a868757) (w 0x279402f41e980be 0xb6c4fa82d887a3 0x6dc17e8a6112d6 0x214c1e881e90e9a)))) (q (q (q (w 0x1ab42ad805f029a 0xfca02fc05f067e 0x1e9a0f4c3f50792 0x1c5c47143c9897a) (w 0x285c0db43d190a2 0xfae01d82da836f 0x1d72205c2fd1432 0x1c045348907114a)) (q (w 0xc945218783038a 0x13c16c83310346 0x1a42027c2fd118a 0x2de2ce80b702a2) (w 0x716360852b0d7d 0x1492198c3eb05ad 0x43c0b143eb89ce 0xbfc1984413812e))) (q (q (w 0x1d3442941bb8376 0x111600287348833 0x1da2223c33f1641 0xcec38d41318262) (w 0x11862b28ad8889b 0x2b6a243c33913ad 0x158409944b58aca 0x8a619b82288267)) (q (w 0x1c92272c8691071 0x158431c433f867e 0x141619e885c89d3 0x119a288c7bd14ad) (w 0x10417b40d781ae 0x146604e8a5c85ef 0x15f2245c1710915 0x157c583452f8ace))))) (q (q (q (q (w 0xcf619e87508abf 0x2cea2b0c3371655 0x15a447e4567866e 0x5e19c80168ad3) (w 0xd3219bc3370f61 0xeaa19cc3410f7a 0x150c099434d804a 0xeae2a184e88267)) (q (w 0x26fa274c33b0b65 0x33c06b457d8342 0xbde00182f681af 0x116a2b2c5651645) (w 0x136c3dc445b86d6 0x163631a868e8b0b 0x9722ccc7c90a49 0x124a12ec5a10b72))) (q (q (w 0x1c433a45a18bba 0x6dc50988a68b67 0x174e0cf89fe8b73 0x102a2eec40b036d) (w 0x154a205c1b70382 0x2a3400445f59652 0xbf44fe89ff0572 0x17740df81b70816)) (q (w 0x1ca44ff440b8772 0x6dc17e88608c03 0x68c54981928c1f 0x183c0fc8a89036a) (w 0xbf419886870816 0xd4c2dc460f836e 0x7e404081b5063e 0x1a1c17e83310eea)))) (q (q (q (w 0x1804205813d036e 0xbf419889fd0c1e 0x9ac2dc4081836e 0xbf419883b9036a) (w 0x2372040c081036e 0x5d404085dd0382 0x20402781b68103 0x1a740c78678809f)) (q (w 0x1612040c07b00e2 0x108c4bd41b79626 0xee623a84ae85fb 0x102e429804f150d) (w 0x36a2c2c0f70d75 0x25120ecc1c703b2 0x2822dcc93503c6 0x1b42050c005000e))) (q (q (w 0xecc59c45dd8766 0x217a300c6d10dc2 0x1b12307c1650292 0x163434d4635936a) (w 0x1a6412d86668c73 0xcf607b833c8ceb 0x1a1e53f890507d1 0x1a3e34d84810ac9)) (q (w 0x2222351ca670485 0x2e0428b46a58316 0x1b0c1fe86bc8dd3 0x110e22184488df7) (w 0x1bba1f5c26907d5 0xbd434d44498d52 0x1e7c1948a0e8e03 0x59456a879e8e0f)))))) (q (q (q (q (q (w 0x19d437747078e0e 0x168603885a08e2f 0x2a4238dc0ab10a5 0x5ac1a7472586de) (w 0x1ef42f588ea82d7 0x1ef438b86908bd7 0x47c33e471790a6 0x14ac36c4729924e)) (q (w 0x11435047358da6 0x3623a6c74b07e6 0x6cc25d4751814e 0xc044ec41b386e6) (w 0x75c0e884b68ebb 0x1ce41e983a483a3 0x1da623987088e73 0x20c23bdc3990175))) (q (q (w 0x187c26c47939046 0x1ec60bb89aa8f43 0x13c0b288750f3d 0x1bae26486ea8fab) (w 0x1b1a3ecc10f0fad 0x1bc00b47eb809e 0x21d44d64803849a 0x194a40ac04f02ca)) (q (w 0x205e1b1837f0752 0xeec4a8484389da 0xdfe001836306fe 0x20d429185030775) (w 0xee433845038006 0x17c39086090e8a 0x1ab242ac3f707be 0x2aa4281885515d6)))) (q (q (q (w 0xdfc27782f90346 0x1fac02787bd00be 0x20540f382df07be 0x23c40f3884311e2) (w 0x6ec1e8833086ff 0x205c27543d18006 0x7a43e943d187a2 0xcc452981bf004e)) (q (w 0x1a74243867889d7 0xc16d898d01e2 0x1f4e4018672890f 0x1ab4390857f090d) (w 0x28d427781df145e 0xf7c02787bd00be 0x1fac47883d109d6 0xdfc529837f0006))) (q (q (w 0x1b9440a872e86ff 0x1fac02787bd00be 0x10921e8c2df07be 0x6fc58a824103e6) (w 0x13c1e886ad0136 0x26c41d87b487a3 0x19ca212c3d10006 0x5cc50244878a56)) (q (w 0x13ae2118531090e 0x1f4a40bc52b0d2d 0x1ef427588170a56 0x157c2a986e289d7) (w 0x1b741d7883507ee 0x13ac3ec81251576 0xdfc36b82fd0a66 0x1fac35486ad07a2))))) (q (q (q (q (w 0x1cd439086030aba 0x17c212865b0c7a 0xf7c478804f0f7a 0xb6401182d685fb) (w 0xbf61e882fd0512 0xf46001801d059d 0x1ef402f881515dd 0x1f62212c3df009e)) (q (w 0x127434d8689026a 0x20bc23986771006 0x15741fb87eb084a 0x13c3de805f102a) (w 0x176443a442587be 0x19c436a88030d2a 0x1c842ae8745084a 0x1fac02787bd00be))) (q (q (w 0x109640a83f707be 0x256455c82df10a9 0x13c3de8815084a 0xf461e8837f0fd6) (w 0x20d428f83cd0775 0xdfc00186ad07a2 0x14d416e42fd85fa 0x26c0df87b5004a)) (q (w 0x2a1217ec00305fa 0xb6e16d82dd03ce 0x1c221bfc6a90e5d 0x1ef41fb87d5143e) (w 0xf461ef805f009e 0x1524102843502f1 0xbd42a588830e5e 0x160c324855d0bae)))) (q (q (q (w 0x5e6384880d078e 0x127434d86a50d11 0x5e436a84258916 0x1ef440682fd0fd6) (w 0x1f541ef805f009e 0xbd42b44179943e 0x287c0bc86db0db2 0x1fac1ef805f0faa)) (q (w 0x287c2c187dc82f3 0x1ef41ef805f0faa 0x203221ac7eb009e 0x287c21a86d5084a) (w 0x1ef41e881790faa 0xf7c02f82fd009e 0x5e41e887ae82f3 0x140a0bcc2fd0112))) (q (q (w 0x2c0c13dc41104f6 0xcc441e8a990526 0xa4e0bc81bb05fa 0x175c144871d0e69) (w 0x17c32d863d0aba 0x1ab402787bd07be 0xbf43ea87eb04f6 0xa4c17c81a305be)) (q (w 0x140a13dc1790376 0xb721e8c41104ea 0x3d40d280b7021e 0x187c1488979018a) (w 0x12c449185790b76 0x219c15f87350542 0x92432f86150aba 0x1b4c36c865b0c7a))))))) (q (q (q (q (q (q (w 0x13c3de872f049e 0x68c0fe827b07a2 0x1fac14982df05f2 0x17c35681bb0a86) (w 0xbf40bc87d507be 0x1f5456440b791e2 0x6fc1208331048a 0xbf40448179016e)) (q (w 0x13c3de83df00be 0x2c40a140898fd6 0x200c2ae40b18166 0x31600e87c6816f) (w 0x1e7408a88f30fe5 0x198207ac0050112 0x1f2422a4179822a 0xc04a896e84f7))) (q (q (w 0x10fc1db83ee8527 0x8f217ec46511ae 0xf460df81f304c6 0xedc0298aaf0099) (w 0x1fba026c0831046 0x15145614053833e 0xd0612783410cb2 0x10964c381c315bd)) (q (w 0x10d626081e709e1 0x233c4ba851d11f5 0x8c490448b8706 0x13ae4ba897711be) (w 0x1562281c1e906d1 0x140a28fc4e711ce 0x6344cc45038706 0x2704012830c8a57)))) (q (q (q (w 0x94551430d898e 0x70454089c10042 0x151638d8abc8a6b 0x9043af82a91691) (w 0x2c140108025108e 0x2a042a289c11076 0x151602f83df0382 0x940fc88631381)) (q (w 0x11fa2afc4c70486 0x6344ef45bb8a7e 0x2774442848e8bb3 0xe0c53746a98766) (w 0x79c0d1471b92ea 0x1c761af880510f2 0x222a39acafd03c1 0x72419847af8652))) (q (q (w 0xfec2f047c7966a 0x11ec40687090932 0xfee390874507f2 0xbce12482f30e5d) (w 0x61c17a8481086d 0x1c8c0618494886f 0x11ee3908603025a 0x130a24ac4810ad1)) (q (w 0x130e26f81b904d2 0x113a3e9c2330f71 0x60410e47d58a76 0xfd402587b48303) (w 0x1f7626d8af0843b 0x4ca3f7c1c11171 0xfca3f9c1bf0382 0x200e2928241146e))))) (q (q (q (q (w 0xe9426d83ed097d 0x201604e89c087db 0x16ac14684210a61 0x18bc315862d0ad6) (w 0x81c0ea850d0a02 0x25f41ca8035002a 0x15742c089650462 0x196c31e865f0c2a)) (q (w 0x81e2588b09078a 0x9b45a08a330f71 0xe0c3a6428d809e 0x14062f789dc8843) (w 0x126624c849b0edd 0x12aa015c04f0055 0x1f0204fc4a3013e 0x6b4286c28f0516))) (q (q (w 0x156c16482c5034e 0x16ae3ae81a2835b 0x285c3de88791042 0x15ec0d6462b82ea) (w 0x59403781550b2e 0x1b72316c55b0c56 0x1e640d281af131e 0x64c1948359048a)) (q (w 0x59431682df142e 0x1ef40a681750c56 0x167a0a6c06f0152 0x75c4bc861b053e) (w 0x6bc5a584b10596 0x156c0d687ab0dba 0x142c0f6821f009e 0x6b63de81750a86)))) (q (q (q (w 0x285c14fc04f0f55 0x15ec0d6459f8f7a 0xdd230dca170c26 0x12ec56384d3090e) (w 0x2d2c25884c912f2 0x18642f387ab0dba 0x185431e856b0aee 0x17142e080b90512)) (q (w 0xc041648779063e 0x13c2ad82df06a2 0x142c0f781eb043e 0x5d450b85430f7a) (w 0xd621a8c6d10c56 0x19e413e8b1b128e 0x89c09283511302 0x5540a886d100ee))) (q (q (w 0x285c30d8597088e 0x5340b287bd0ab6 0x1aea0a6c62b02ea 0x532113c7bd009e) (w 0x58a0a6c22701ee 0x153c2cc43518fbe 0x271423383510906 0xc441ac83011336)) (q (w 0x87c02787ab0636 0x5d450b869d03d6 0x25e2223c14d0f7a 0x92c241c56b0c32) (w 0x1854031822f0366 0x171405c81630e9e 0xc04161829b138a 0x156c188835905be)))))) (q (q (q (q (q (w 0xa242a187bd009e 0x1b7425881af0636 0x89c28581ef0f56 0x63c33c821f03d6) (w 0x285c315814d0d3a 0x13c22386d702ea 0x25243de41b38f7a 0x172430a81ac888f)) (q (w 0x3ec47f85fd0bf2 0x285c2288b5f044e 0x8bc49482ca835b 0x2d2c30b85810b92) (w 0x68c15785530992 0x156c122835504e6 0x6cc18d82890f7a 0x1b740d7814d0d3a))) (q (q (w 0x18ac0ba8227142e 0x29042ee85a08637 0x4f400486610da2 0xc7c092813b02ae) (w 0x6b436b818f0cf2 0x7ac315818d13a2 0x5363de814d0d3a 0x1ef40d982790635)) (q (w 0xd5c22341ad82ea 0x6ce50b87bd02ea 0x6cc0a6859f0359 0x2d2a0a6c21f02ea) (w 0x37c0d6c44d0dda 0xabc53486dd044e 0x91450b81a30602 0x5343de827304f2)))) (q (q (q (w 0x13245a540df82ea 0x6bc16185c50c2a 0x6ce16f82890ab6 0x148427e84b109ed) (w 0xb0c2e286250366 0x89c2ad86dd035e 0x37c1ac82df02ea 0x1eac0a682890f7a)) (q (w 0x285c0ba821f009e 0x28ec56840df8f7a 0x1b4433c827d1636 0x285c34e807b00de) (w 0xc4406f41b38f7a 0x1ef41ab8a1681bf 0xfbc2ee4279888e 0x12ec1b585530a76))) (q (q (w 0xebc0d785b10c26 0x16bc31084b109f6 0x87c14f86dd089a 0x285c1808359048a) (w 0x53411387bd04f2 0xc6c26481ac8637 0xd64122829f0dba 0x285c0a6821f0602)) (q (w 0xc6e13c87bd044e 0x1ac03380f30fa1 0x8c416482c300cf 0x92c30b85810b92) (w 0x19e416f81ad1696 0x7f41398b5506b2 0x139c36e81a3035e 0x5342ad84c909b6))))) (q (q (q (q (w 0x9e43de8227142e 0x92c033406b8636 0x113411882c90586 0x1edc31485810b92) (w 0x12c41ac867905be 0x7f41398b55035e 0xd5c3d581a30dba 0x53410f804f0ab6)) (q (w 0x9e43de8a17044e 0x2b42033c06b0636 0x49433c831f1126 0xcfc28286d100de) (w 0xb7c18080f7067a 0x5341ae835902ca 0x6bc033869d01be 0x1ef450b8357044e))) (q (q (w 0x2d9407b879880d7 0x91413e867900de 0x89c3de81af00d6 0x1ef2035c0670d3a) (w 0x5c419f40df853e 0x1b7403581af0366 0x87c0a68a1701be 0x19c34e822701ee)) (q (w 0x19c19287bc80cf 0x285c06f86dd00d6 0xe8c13d4067843e 0x5d2035c4ef06ca) (w 0xaa41ac406780ce 0x2734459836881bf 0x53643287bc81e7 0x6b61ae871d1681)))) (q (q (q (w 0x1ab40d9c26d02e9 0x72a0fec7bd00ce 0x2084432824b9626 0x1ef4027835f06ba) (w 0x1ab40ba81fd142e 0xe9c20b427380ce 0x285c39c83a504f7 0x1a740c7876b15da)) (q (w 0x13c0fe817504e6 0x285c3de80670d5a 0x9b40278ae083fb 0x9ce3de80670d5a) (w 0xb2416f81b706b1 0x3dc0aa85970af6 0x7f450b816504e6 0x8fc031823d034a))) (q (q (w 0x156c03386ad04da 0x5320dbc2270f7a 0xd7c1ae88210496 0x9b450b804f036e) (w 0x5d403386ad0f7a 0x7f60f986ac836f 0x2c02113c1b700ce 0x5341ac85551212)) (q (w 0x1ab40ba826d142e 0x89e11387bd00ce 0x83410885710f05 0x285c03386ad0f7a) (w 0xd620dbc227036e 0x1ef40db814d04f2 0x1ab40d98175142e 0x1574033c7bd00ce)))))))) (q (q (q (q (q (q (q (w 0x5d616585c9029b 0x24e20d9c0670bd9 0xcac071814307b2 0x5b40a1c1a1026e) (w 0x19d459241b782ca 0x1ec2cd420d8d22 0x227c3dc422780ce 0x9ce03387208497)) (q (w 0x2afa13cc0670e29 0x1b3214fc8db00e2 0x1ec368431b8b66 0xcfe45d8558867b) (w 0x2063ae80810da1 0xd5636880710cf1 0x1a021d1c07b0d1d 0x1c7c1d1869302ce))) (q (q (w 0x1c84303857f16c6 0x6443468a3d0b06 0x13c10f8165031e 0x19c1aa827d0102) (w 0xd3e033834e86ab 0x12ba1a4c0670691 0x19c25543a380ce 0x111e033854887b3)) (q (w 0x151a243c0670a95 0x19c28a44ab80ce 0x134e0338512895f 0xd2a256c0670959) (w 0x19c28b434b80ce 0x13de03387a289df 0x1f0a27dc0670de9 0x19c406450580ce)))) (q (q (q (w 0x145603386568a27 0x53a28bc0671049 0x19c2c1414f80ce 0x1526033865c8a8f) (w 0x197a2a5c0670cb5 0x19c302455b80ce 0x15c603387228abb 0x1c222c1c0671185)) (q (w 0x19c386459980ce 0x167e033882e8b37 0x2c2a2d0c0670ddd 0x19c4be45af80ce) (w 0x16ce033875a8b63 0xf022e0c0671351 0x19c12b43c180ce 0x171603385f684af))) (q (q (w 0x2d4a2f6c0671391 0x19c5b145f780ce 0x18160338b5c8bfb 0x129a30bc0670e1d) (w 0x19c30444a780ce 0x65603381948c13 0x13a230cc0670c61 0x19c31b44e980ce)) (q (w 0x16de03385b68c37 0x5a1fcc06707f1 0x19c555401780ce 0x18ae033872e8c53) (w 0x60a19bc067066d 0x19c2b0418380ce 0x18b603387628ac3 0x2c22318c0671385))))) (q (q (q (q (w 0x19c400463780ce 0x195e033882c8c7b 0x4e21dcc0670771 0x19c1c6413980ce) (w 0x196e03387ac871b 0x159a32ec06712f5 0x19c0b5456780ce 0x1126033844882d7)) (q (w 0x219a32fc06715f5 0x19c374467580ce 0xbce03382f28d1b 0x10da05bc067016d) (w 0x19c567443780ce 0xdfe033837e8d1f 0xfea1a0c0670681 0x19c23d43fb80ce))) (q (q (w 0x606033818088f7 0x81a366c0670ed1 0x19c280420780ce 0x17be03385ee8a03) (w 0x2a8a033c067013d 0x25c088800513ce 0xcd619a86c6813f 0x2a0a0d6c26d0359)) (q (w 0x6743dd46e984da 0xe9c04e84168ddb 0x148414683d30476 0x1bb40d6818f0a4a) (w 0x8ee13686e90f06 0x136c43281f30e09 0x17da290c26d009e 0x27442e685470c0e)))) (q (q (q (w 0x1e0c055823b0a42 0x5940c6818f0dd2 0x8ee13689b9035a 0x27c3c0829310c5) (w 0x17de03186008b9b 0x17dc0b1896f10c5 0x173430286070bd2 0x59411d804f013e)) (q (w 0xbbc37146e9831e 0x69418f8289058e 0x7e44dc855f06a6 0x17dc0b187cb10c6) (w 0x184430385c90bd2 0x59404f86bb0c0a 0x1ba447c818f009e 0x2a9c0ae42c78476))) (q (q (w 0xb1e16382ef8b52 0x167a1a9c9730011 0xb8c44e45f793a2 0x1dbc014813905da) (w 0x22b420f856b077e 0x123c09587cb08da 0x1b403486a913ba 0x18041d9876d00c6)) (q (w 0x17c33c86e10d16 0x17a430885910d76 0x182c3d486070b86 0x274402785f7095a) (w 0xb1c0c789cf031a 0xa617781650476 0x140c3d389cd03e9 0x22344c183830012)))))) (q (q (q (q (q (w 0x1cfc2e6810b031e 0xb1c014809d0f02 0xa6027809f0476 0x1a609d809f13e5) (w 0x27c00440298052 0x4ae2f885de80db 0x58c031833504e6 0x58c04587810216)) (q (w 0x4e601480690216 0x1b20fac46d0c2d 0x27ec0d9406d8272 0x87c3a080630d3e) (w 0x42c03481630052 0xc7c19086748273 0xa6445c82df0472 0x4e41ee87eb11ea))) (q (q (w 0x42c4b9816302ca 0x1a404f806d0012 0x5942d086c680db 0x265401489fb0b52) (w 0x1b44dc824500d2 0x1a44ca86ba813f 0xc7c144817500da 0x27ec0d2809f0642)) (q (w 0x1dd44ca80f10486 0x1a403681f90122 0x12c3b540298052 0x1a604e87e50012) (w 0xc32036c91d0c55 0x12c4573409f8382 0x17c36581398ab6 0xd6419d878c82eb)))) (q (q (q (w 0xa445a86f90d76 0x16b20d9c40b0156 0x1b7436b86230ea6 0x8ee27e83b309f2) (w 0x6343c182b301dd 0xb7400489fb01b2 0x20440218239012e 0x8ec078816302ba)) (q (w 0xd9c28581b30856 0xc6428485070816 0x13f431e831d0626 0x7ac0ba821103d6) (w 0x282c38140ef89fa 0x7044d2809e82eb 0x8ee071814a813f 0xb1e4c782330fb9))) (q (q (w 0x52a171c7d30981 0x59430240e781ce 0xbb60a4801b8036 0x9cc177c6031035) (w 0xc1c547433b93a2 0x9cc3a282ed0a7a 0xefe05a860485db 0x1d14176801b06b9)) (q (w 0x146c0d9889304e6 0x25c426089c109be 0xc07787ab03b2 0x10c01e8047000e) (w 0xf5c0fc83190626 0x142c28483d306ce 0x196a00dc2110a0e 0x58c05a840b0c1e))))) (q (q (q (q (w 0x212c50f82d10a36 0x209c016804f1382 0x28c40d9833a85db 0x142c29e82bd05da) (w 0x1f1c29f895885db 0x209c26d890705f2 0x11c07582ec8677 0xc641898043007a)) (q (w 0x1c1b383d307ae 0x6c41388930676 0x844283850906c6 0x3ae077800303f2) (w 0x17a176c7450c09 0x189c13984f90766 0x16c412283be8a07 0x19640d285030e8a))) (q (q (w 0xacc01682d70d5a 0x3ac0a4814b02ca 0x13c41388930676 0x141c1b183d30036) (w 0xc640fc83d70a12 0x11c01e80430626 0x8440f584fd0006 0x8e44e0401b81de)) (q (w 0x18942ee84f8805b 0xf60f584fd0ab6 0x274450f80fb0b89 0x1aec4ab86d702ca) (w 0x2411d803d0366 0x137c28d889313d2 0x142c16382e3013e 0xf5c284850707b6)))) (q (q (q (w 0x7ec18e83130632 0x6e10880ef0036 0x1a5a01ec5470b9d 0x18540768685124e) (w 0x11e0a6855b0b3a 0xfac449823b036e 0xf6c1eb83df00be 0x24047806306d6)) (q (w 0x20d404e8313063a 0xfc411a87b90992 0xfbc2048aaf03f6 0x8442848367079a) (w 0x1f6c0fa409f8036 0x52c06580c708ce 0x79c1ac89ad008e 0x269404f806b0dc6))) (q (q (w 0xf5c1ef805f071e 0xfbc1b583db06c6 0x8e4047806306ce 0xc4c18e88350012) (w 0x1ee4264809d0632 0x7ec1e683f1046a 0x6c2848409155e 0x1d7c39440478422)) (q (w 0x249c0aa868301e2 0x1b5c239890080d7 0x1a7403585970ea6 0x1b8c449823b036e) (w 0x11c38d82c701b6 0xc741898319013a 0x18c04782350012 0xfc441a81fb06d6))))))) (q (q (q (q (q (q (w 0xf341ed8aaf07de 0xf5c28483670812 0x6c1ef805f0422 0x259200dc2110a0e) (w 0x46426940478996 0x1014201406b895e 0x3ae3a98548813f 0xd455d40ed91fe)) (q (w 0x12642b5812f02a6 0x41456185130722 0x180c2bf80ed01fe 0x181c1d1403584e6) (w 0x132426d877681df 0x46603785b2820b 0x167c366849d0d11 0x187c16084328293))) (q (q (w 0xb9c2d185790c86 0x7cc0e541b385c2 0x1ccc00441b7833a 0x79e4ef81cb929e) (w 0xdda0f9c18714c5 0xa9419141f58846 0xb0621d842a8423 0x1462cf80510a25)) (q (w 0x10aa171c0fb01d9 0x70c121433b887a 0x3c419b4377812e 0x213c15a81a2877f) (w 0xad61348263166a 0x21b2028c9d100a1 0x201456f43d38846 0xf6e175834a87af)))) (q (q (q (w 0x20641b580eb1581 0xfae565827281d7 0x241f7c94b0ee9 0x21ac3f7893e8807) (w 0x704044879102b6 0x17c075415b813a 0x58c00380f107be 0x3ae36b809d0276)) (q (w 0x56c075884d0805 0x1df40e1855e81d7 0x57c0b0804f07de 0x70c2af8aa282b7) (w 0x55c4f0811c82c3 0x27040d18233153e 0x56c0b08265009e 0x1aea0abc0eb061e))) (q (q (w 0x5940c689d10952 0x4744e7813b02be 0x1b5c12081c3153e 0x6e44a487f1009e) (w 0x17120adc0eb0482 0x5940c68a1f13a2 0x3c40ad81ad0fba 0x55c120823f153e)) (q (w 0xb418f41578dae 0x56406d81a315f2 0x9b404b80eb06ba 0xb40748948805b) (w 0x260c0dc83d6805b 0xc9401681a3012e 0x37c18f402d82ae 0x8dc0d1835d02b2))))) (q (q (q (q (w 0x25c4e081b90472 0xb60758157005a 0x36e04b80eb1381 0x2201ec03d0691) (w 0x25c3be831f052e 0x3b20abc2390122 0xb0400480d901e2 0x1b5c3be855508da)) (q (w 0xae415589fb056e 0x5f41ed41598562 0x175c35d868b0cf2 0x1b8c36389fb029a) (w 0x55c19089ed02b2 0x36c0dc81c10346 0xb404b80910116 0x1b1c3ed803c8123))) (q (q (w 0x27ec190839f048a 0x6e451784c0807b 0xb2435c40db8346 0x152437b857b0956) (w 0x14f41b2884b0992 0x31c18382bd0a66 0x1f6c0788009052e 0x70c0d289fb153e)) (q (w 0x271c560415787de 0x27ec36b85490ea6 0x56e2ee8aba82b3 0x1e1c0b18161824a) (w 0x3c40ac417d8a96 0x55c4fd86d702fa 0x244075803d01b6 0x7cc028403d805a)))) (q (q (q (w 0x131c14380250baa 0x3ac120898f1382 0x1aea028ca1113f6 0x15ec06dc6c7166e) (w 0x2a7c07881a50a92 0x21f43c288b282af 0x27ec0ab805082b3 0x14d4048802d007a)) (q (w 0x167a016c6ad01d6 0x96c2574051813e 0x94408c4091880e 0x60c16f80dc813f) (w 0x1ab402786910cce 0x34453883ab0d36 0x7443940eb803a 0x1a6426485b68233))) (q (q (w 0x25d447788cf034a 0x10dc34d83df00be 0x24022874b07ee 0x934075801d0232) (w 0x1ab4333804f0d22 0x3ae03180d114e2 0x34451280f50011 0x155416889748233)) (q (w 0x1c0424a41578ffa 0x17c34c81570d36 0x13c3cf869107be 0x46422f8365087e) (w 0x12742ff84ac82fb 0x1241fb81450cf6 0xfd41f983af007e 0x118c20d80eb032e)))))) (q (q (q (q (q (w 0x34422f879d0012 0x10f4220804f0f3e 0x104450040eb8232 0x1e74004846301d6) (w 0x5f4068811908be 0x22075c0d1085e 0x1e7406883f50106 0x17c27b414588be)) (q (w 0x13c07889ad07be 0x51603180eb028a 0x17c0bec06f09ed 0x5141fa418387be) (w 0x88c178834e828b 0x18dc03b85cf0f82 0x13dc2a382f308f6 0xf7c02f86730962))) (q (q (w 0x19b20c1c183075e 0x17c0c1817d82fa 0x5f20c1c04f07be 0x13c4d683df00be) (w 0x2cca0bec0f101d6 0xbd433a4197849a 0xc7c19080dd0cee 0x694169819705a2)) (q (w 0x12c024817d12ea 0xf7c02f81830d42 0x117c0a2804f135a 0x3ae07880d101d6) (w 0x6240bec5570c31 0xb441f98b1112b6 0x2402587910486 0x1ab4068845f0f3a)))) (q (q (q (w 0x22075c14501d6 0x3440758045808a 0x3ae0a2845f0f3a 0x34422f879d0011) (w 0x10fc3fe8618828b 0x1c64208840f12ea 0xb4422f879d07e6 0x5160a280eb0106)) (q (w 0x25d416b803b0329 0x5f20c1c45f0f3a 0x55c47c417d90a2 0x117c3ce818302fa) (w 0x1c64208840f087e 0x3ac041814507e6 0x34422f879d0012 0x118c52440838232))) (q (q (w 0x29c041c0d10106 0x2400e87b481d7 0x3ac08cc46301a2 0x20e06880831196) (w 0x10c2075c46311d1 0x516041811301a2 0x115c1fb85f301dd 0x1b5c08e8a1f018a)) (q (w 0x514068841b01e2 0x12740a589d4818b 0xd2c1d184ad0642 0xfc2a385cf0c0e) (w 0x110421e83bb0092 0x17c1fb87c90812 0x1141f940ef87be 0x44406880ef008b))))) (q (q (q (q (w 0x31604180c508c6 0xfc158814b0bed 0x202c1dd83050092 0x110421f843d11ae) (w 0x1141fb87c90812 0x17c088845f08c6 0x51404180d107be 0x943d94045818a)) (q (w 0x31608e894b0132 0x51404180d1008a 0x20c06880c4808b 0xbf400440c5828a) (w 0x44422f84630aaa 0x11416f87db018a 0x1b1c0a2808301a2 0x36e07880da808b))) (q (q (w 0x6bc4b084d10d81 0x15242bd86bb01b6 0x1ab206dc5470b9e 0x17c06d80ef9262) (w 0x24c088814507be 0x16a206dc0830232 0x25dc1d48069154a 0x34406d8421119e)) (q (w 0x46422f8111028a 0x1241db804b0106 0xeea022c0450232 0x1a60a280451296) (w 0x11403483670859 0x1274230404581a2 0x1a635b866b0cfa 0x31422f8463110d)))) (q (q (q (w 0x180c4e8848e818b 0x6341ef805f04e6 0xeec049804902be 0xebc20d80c506ce) (w 0x1d22022c083008a 0x1260a2802508c6 0x31604180451066 0x20c06287f71229)) (q (w 0xb3a022c049008a 0x20c48a80498132 0x514075894a818b 0x20c062804502ca) (w 0x20e049852a808b 0x121a062c04f1389 0xa7c4ae40d1943e 0x1aea06dc5b1029a))) (q (q (w 0x1fb2075c20f05c6 0x1dec09141198dda 0x19920a2c3c70242 0x2a6419841578e0e) (w 0x19420bec1a105f2 0x22b40c1c80f008a 0x5ce0b9862a832f 0x1d2a107c18b15c9)) (q (w 0x68a128c1830dce 0xe2a0bec17d0376 0x4bc0a941bb88ba 0x1a944de426580ea) (w 0x17ac35f41318262 0x5ce12d8172853f 0x121c223853709a9 0xb3e04281628557))))))))) (q (q (q (q (q (q (q (q (w 0x72e2ec818d0395 0x151c30385cb0745 0x12741a2805085af 0x14612a82590646) (w 0xbcc12382a10af1 0x286c1fd85150cea 0x280a12ac18705d2 0xc4c38242f384da)) (q (w 0x87c027802d051a 0xbcc0ce802904da 0x9b437684190f06 0xc2c01e8118833b) (w 0x9ea01ec029043e 0x14840db85250e72 0x25243c1803d10ca 0x9b44ab818f033a))) (q (q (w 0x1064027805f07be 0xef201ec04f077a 0x676027840b0052 0x273c35d80fb0c59) (w 0x1b5c4ab8165031e 0x17c1ef819d0816 0x1bf401ec03d009e 0xf4429854501f7)) (q (w 0x9ee01486ac833b 0xf442980290df9 0x17e43128a7e8053 0x3ec3ba8a72851b) (w 0x16b2179c03d10a6 0x214a17ec4bb0f1e 0xc1e07d803d15ae 0x293436e84b105f9)))) (q (q (q (w 0x67402f83df0dae 0xbcc0d280f10052 0xa402c83068053 0xa601e885301f6) (w 0x214c09d813d14d9 0x1dfc4294059807a 0x25c551419d807a 0x67401e8853037e)) (q (w 0x214a02cc0fb00b2 0x67602c803d0826 0x214c01480ab0dad 0xecc34342f3807a) (w 0x1bfc00442fd80be 0x7e40ce803d10a6 0x214c055802c860f 0xf432c81f70052))) (q (q (w 0x228c258828c861f 0x1a9c179805f07be 0x11dc187803d0cb2 0xa3618381eb05e6) (w 0x7dc1468b0f0d55 0xc1c014803d0cb2 0x16401e88531316 0x7ac25882fc851b)) (q (w 0xbcc1b7828d00c6 0xf7c186428d80be 0x214c01480ab00be 0xa34353405f807a) (w 0xf432c830700be 0x19643a1885280bf 0x67412186ff007a 0xf4429805f01f6))))) (q (q (q (q (w 0xc7c4f685be80bf 0x214c0ce8a390472 0xb4416681db007a 0x3ec02c802900be) (w 0xa601e83350d76 0x11d432d403d8bde 0xa413940598052 0x2ae014814c80bf)) (q (w 0x140207dc0290b31 0xa425284990726 0xb143ac8150833b 0x87c31d41db8052) (w 0xa36014854684e7 0x1662179c0290a29 0xbf6014865707c2 0xc1e38f8b6907b1))) (q (q (w 0x289c118430d9012 0x53433a85810642 0xa42b8414d8052 0x8be014822e861f) (w 0x8c2116c0290459 0xa41a742318052 0xce60148338866b 0x5520a8c02902a1)) (q (w 0xa40a941558052 0xb1601482c482a7 0xd2a164c0290591 0xa416143458052) (w 0xb2e01482ca8587 0x144a1a4c02909ed 0xa43b8434b8052 0x53e014814e869f)))) (q (q (q (w 0x152a1c5c0290a91 0xa42ad439f8052 0xeae014855c8753 0x166a1dec0290b05) (w 0xa42cf43c78052 0xf860148acc87af 0x16ba1f7c0290b41 0xa42d844038052)) (q (w 0xf0601483c08817 0x129a207c0290c2d 0xa429744138052 0x108601485648833) (w 0x186a216c0290ad1 0xa4314442f8052 0x10ee014862a886f 0x18da21ec0290c61))) (q (q (w 0xa41c6443f8052 0x1106014865a871b 0x5aa223c0290cb9 0xa4224416b8052) (w 0x115e014865e8893 0x2da22fc0290ce9 0xa434740b78052 0xdfe014837e88ef)) (q (w 0x9e21fdc02907f5 0xa423d42798052 0x606014818088f7 0x89a103c029040d) (w 0xa428042278052 0x5260148148891f 0x36a036c02900d9 0xa41ed40db8052)))))) (q (q (q (q (q (w 0xfae01483ea87b7 0x4e2076c02901d9 0xa417141398052 0xd6014803485c7) (w 0xa7a132c02904c9 0xa40b9429f8052 0xb5e01482d682e7 0x952028c02900a1)) (q (w 0x1c0a140298052 0x7360ec81cc8287 0x7660c188f3103d 0x9564ac82f91231) (w 0x19aa24ac10707d5 0xf5a252c6b708c2 0xf1c33944a787ee 0xa3c16544a991b6))) (q (q (w 0x132e083830e8977 0xbf2268c0f102a9 0x108437042fd96be 0x141414785da89a7) (w 0xf430044d5858a 0xf9e44c83e6807b 0x29fc27a820303e1 0x18541d442038766)) (q (w 0x2d7c07d44df92ca 0x11ba27bc3ff09eb 0x17ec02f446f8786 0x70404789328a03) (w 0x5be0b786c08383 0x2482281c0871265 0x126c05d4505822a 0xf641d18399001a)))) (q (q (q (w 0x163c3a281230242 0xb140ed80310b8e 0x2ee07b81711026 0xe8c006812f0289) (w 0x48c0a8873707b2 0x5c42c7857f0e8a 0x14a428b400d81ee 0x15ac1b0812f0936)) (q (w 0x10e407085870b12 0x4841ce800f017a 0x3e15181710246 0x4c24d839709a9) (w 0x1cdc1ec83a3025e 0x16442c9861102a2 0x121c164800f0b16 0x3432785c70f8a))) (q (q (w 0x12040b880f70176 0x3e16080d8801b 0x4e205dc1770d8d 0xe6c26b40bd840e) (w 0xce419a84b5054a 0x213a070c5cf0c0e 0x1ee2090c739115a 0x15da091c4db0afa)) (q (w 0x4421385e1076a 0xc3c21783c10926 0x17c3018129087a 0x12bc10480e08023) (w 0xa841a240e189de 0x1ab2094c29105e2 0xdc41f44145882a 0x5c055417780f2))))) (q (q (q (q (w 0x81e0b8869c83b7 0x104a148c1af0585 0x72c33c42a193a2 0x5ec3458207030a) (w 0x230430685aa82f7 0x72e15481a2830b 0x1e7a151c56f0bc9 0x5ec0f942c582f6)) (q (w 0xce604786ac85e3 0x772137c26f0d59 0x5ec16282f103ce 0x62c1a9417b82ca) (w 0x62e4a785d50222 0xb220f3c48906b5 0xf9c21042c585d2 0x17c40bd86bd0df6))) (q (q (w 0x93c0ed42f180be 0x2b8c1c3891e83b7 0x31c0ae43458006 0xc3c43f842e86a7) (w 0x3ec32a840e86c3 0xb7c1b5833e870f 0x3c402282c908ca 0xe5e096830e867f)) (q (w 0x4e0098015078d 0xde01b8039087d 0x22421ccc1070595 0x1ab21cdc0ff08a6) (w 0xf44356439d84c6 0xed626286ac8747 0xf0635883bd0d69 0x2ada1e8c4250d59)))) (q (q (q (w 0x54a01ac93b006a 0x2dac59a43e7806e 0x169424c43e994d2 0x17ec480839103ea) (w 0x7d602f834b01f6 0x1a5434b83bd0d25 0xf0617183c08723 0x23fa209c92d0d59)) (q (w 0x10b434c44158ea6 0x1096348869b0c72 0x10720dbc263036d 0xdbc03c83eb0786) (w 0x181c17d86cf13ee 0x11cc02f85f1051a 0xd24187803108e2 0x1b2c21086d88063))) (q (q (w 0xe6c23789f684c7 0xc436783fd08a6 0x17c4146860705f6 0x3ea018c47300be) (w 0x20fc53d42fb880a 0xf0e528811e8737 0xb0a11fc23f0d59 0x2bdc2b944058512)) (q (w 0x109e54086ac883b 0x103a0aac10302a9 0x1ec0ed440f85ea 0x10be57a86ac83b7) (w 0xbc1d7847b00f9 0xf7c10f87b507ea 0x13dc33c43f580c6 0x90e12186ac8873))))))) (q (q (q (q (q (q (w 0x4ca229c7c907e5 0x21c3564115822a 0x11be2bf8152810f 0xcd207cc42301f1) (w 0x55212cc2e704b2 0xbe414a407980f2 0x22b4545846682ab 0x137a090c7390242)) (q (w 0x121445942958992 0x18cc07083ee85cf 0xf3c0a540e1851a 0x119c54587fc88e3) (w 0xbea240c365139a 0x23c40142fb88fa 0xa8c1ba408f8822 0xa8e083810301fa))) (q (q (w 0xd2416580770a19 0x26ba242c38b0af6 0xe603a81530072 0x1ab203ac33f0901) (w 0x6bc36e433f8f06 0x1b8c23984d28903 0x16941bc44878da2 0x19c1834379833a)) (q (w 0x11b40c186f280cf 0x9ae13586ac860f 0x71a0dac1b50d59 0x6fc35641c7843e) (w 0x26e04d86ac837f 0x1ab20e1c1c30d59 0x87c0514097812e 0x8f611e86ac8147)))) (q (q (q (w 0x1ab2120c2410d59 0x9b4356426984d2 0x7ee10f81fa84db 0x1ab213fc21f04fd) (w 0x22c35641f983f2 0x8e611c86ac8117 0x1ab211bc2370d59 0x2743564095812a)) (q (w 0x8d611a86ac813b 0x1ab20dcc1b90d59 0x984356426784ce 0x8ce11986ac84c3) (w 0xa0212fc25f0d59 0x1e5c3564281843e 0x72610f81c88927 0x22a224dc7cf0d59))) (q (q (w 0x87c4b844b5843e 0x134e10f8976898b 0x1ab226ac9450d59 0x268435644d790de) (w 0x13de54486ac89df 0x1ab2283c7810d59 0x87c46c450994d6 0x144e4dc86ac8a1b)) (q (w 0x1ab228ac7910d59 0x14643564517945e 0x146e42c86ac8a33 0x20f2290c73b0d59) (w 0x2be43564525843e 0x14ae58e86ac8a53 0x1ab2297c21f1699 0x87c22245359496))))) (q (q (q (q (w 0x14f649786ac888b 0x1eaa2a2c7750d59 0x21c43564547843e 0x152e50886ac8a93) (w 0x1ab22abc9030d59 0x1c14356455b934a 0x157e10f8a5e8abb 0x1ab22b2c8950d59)) (q (w 0x87c19745698ebe 0x15be47086ac865f 0x1ab22b8cadd0d59 0x2ab435642f785ee) (w 0x29605286ac8ae7 0x1ab22bcc7950d59 0x1a8c356457d8e0e 0x112610f84488b07))) (q (q (w 0x1ab20e6c21f0399 0x87c27545878b72 0x130e26186ac89d7 0x1ab21bfc21f06fd) (w 0xa4c356458993d2 0xae10f802a8527 0x1ab210fc7ef0d59 0x24fc356458b8fe6)) (q (w 0x164656f86ac8b1f 0x1ab215ac2b50d59 0x6dc3564593909a 0xb1e16386ac836f) (w 0x1ab21bbc3770d59 0x55c35641ad835a 0x83e10786ac82af 0x1ab20e0c1c10d59)))) (q (q (q (w 0x2ad435645978c96 0x140e28186ac8b33 0x1ab22cdc7670d59 0xfd4356408f811e) (w 0x167e41586ac87eb 0xb8a02dc17b00b5 0x133c0af42e388ea 0x133e0bd816502ba)) (q (w 0x12e422384c912a5 0x11a4233836b0836 0x2ac2e482cb01e2 0x23a20dc38b0c26) (w 0x2340ee408f84de 0x1a6c23984248973 0x7d623981f4884b 0x104457945a18d8a))) (q (q (w 0x138c45888448b47 0x169604581dc89c7 0x65e1c181e9032d 0x1b20f4c37d06d1) (w 0x226c26c406d849a 0x167403283e686fb 0xe7445540658156 0xdac45d88e487cf)) (q (w 0x114e3e4845307e2 0xda226cca5b0f69 0x16a617388ad11aa 0xb9c456810d06d1) (w 0x16be12683368b57 0x1e4c1f980f108b1 0x191421944598126 0x1dc0398aff05aa)))))) (q (q (q (q (q (w 0xfcc02681e885ab 0x23941f841e98e32 0xebc20688388867 0x100e09c840309fa) (w 0xb7c03180d314f1 0x4240558477066e 0x1fec13c40d3849e 0x38213cc24f08ee)) (q (w 0xd061fe824f0682 0x166a206c3370155 0x4c40f9459b821e 0x162c28141dd83ba) (w 0x11d41de458b8266 0x1c42d743bd8ce6 0x15f40b645af877a 0x1adc22b866a8b63))) (q (q (w 0xfbc37d44578d5e 0x13fc0ff8201095e 0x14c2257c28d0c66 0x3f406080c31396) (w 0x7c625781f08b6f 0x47c1658063085d 0x10be2e4859d020e 0x1412257c1410b61)) (q (w 0x83204dc0890136 0x1674031808702a6 0x6d419840878156 0x12c436d41b585fe) (w 0x14160d6879e841b 0x1f9a21cc4390da1 0x904013891711e6 0x1812013c0050cd2)))) (q (q (q (w 0xbac22f45b98322 0x1ad432086b08b7f 0xd2408384568b87 0xdac21183ea88af) (w 0x47c03187b507d7 0x1716055859d020e 0x171e055859d0e6d 0x10fc03e848d08c1)) (q (w 0xa3430384b10026 0x1ed41c280ef03d6 0xa4c1ef85c700c6 0x1b7435d812f025a) (w 0x16140a8407d8dc2 0x1f6055859d00fa 0x1f436b85c50d75 0x80a03ec69d0526))) (q (q (w 0xe403c80ef88f6 0x1b7436883b30962 0x17c4055859d0dc2 0x1aec1d4862500be) (w 0x1f6103807d0d3a 0x1a2a096c25307dd 0xd2c23e84790022 0xcfc19486e313a2)) (q (w 0xc8a008c26d0232 0x12ac03182a7087a 0x1fb42648517039e 0xf6c12282050f72) (w 0x175c36382eb0ac6 0x6dc14686490156 0x460db80110dc6 0x4660db855d0f71))))) (q (q (q (q (w 0x1aec03e80110d39 0x21944a4833e8023 0x68a097c26d1406 0x9143178a03053a) (w 0x142c45b843b0412 0x6cc104812c82a3 0x4e421f83b102a2 0xea430a85430a16)) (q (w 0x95c258838b0c7e 0x169a096c0ab0bae 0x9141f7843b05c2 0x19409681eb0232) (w 0x1b7433c84b104ae 0x23c05585d7036e 0x4409786c70d3a 0x4635d807d036e))) (q (q (w 0x440b281ad1359 0x15da008c07d011e 0x12c40774065851e 0xea431286dd0766) (w 0x1e4055859d04ca 0x1aec055859d0da2 0x1412008c0110d3a 0x1f4008807982ca)) (q (w 0x1f604d86188023 0x4544af409b8022 0x1b240188034822b 0x11ec0f840318d7a) (w 0xc41d986410072 0x12c4420836b022a 0x17c4055859d009e 0xea4312861500be)))) (q (q (q (w 0x65400580050dc2 0xff423983788063 0x1b2c13183b313ee 0x17c430382fb0062) (w 0xc614686e100be 0x8341d9803901dd 0x2ac2ce80310d9e 0xea4312805f0be2)) (q (w 0x1a740ca800b0dc2 0x225c39286348063 0x1b84018805b02de 0xc61d48615009e) (w 0x1b2401ac4730069 0x107c1d540398d7a 0x15dc2b585e10932 0xfe4132882908f6))) (q (q (w 0x2ac2ce80390766 0x2a1201cc28d0c0e 0xc277802704d2 0x28ac1c840278746) (w 0x4cc00580270072 0x1b8c2c589ad009e 0x26c008804f0062 0xdac00983f48017)) (q (w 0x69407883c70692 0x2a1417c833105b2 0x2a419c852b0346 0x7441084027836a) (w 0x5cc1f7818109fe 0x19e412d84070122 0x185414686330d8e 0x13c01384b10752)))))))) (q (q (q (q (q (q (q (w 0xc7c28d890e804f 0x136454281f905ee 0x6d419c852b0346 0x9c370403181ea) (w 0xce429540278dba 0x9e013869c8073 0x13c0bd80311359 0x4341f381a28063)) (q (w 0x25fa048c1b502aa 0x68c17c85a90812 0x26e04a81b50826 0x6d40fe82391535) (w 0x10cc37583f281df 0x163c04d8008821b 0x26e07a84090b56 0x24411b854f1681))) (q (q (w 0x2416e82d9063e 0xd240a980f1024a 0x3bc03180ab0b3a 0x3d404a869d062e) (w 0x436258810c8123 0x185404d80910dba 0x2d02048c0270752 0xc7c0d28237052a)) (q (w 0x54c078812505ba 0x18c055859d0692 0x7ac04a83170d3a 0x13d41fb8403021a) (w 0xea430a802701ea 0x2c01886dd0122 0x5f42c7400b8022 0x542b5402783fa)))) (q (q (q (w 0x27dc1f2819d08f6 0x10841d9848f04ca 0x181c2f886d107fa 0x2ac146805f0b3a) (w 0x80a00ac6e10d3a 0x1b741d984b102ee 0x1b4413283b308f6 0x17c2f880ab0b3a)) (q (w 0x2c34e83a90c4a 0x108c1d9814e8063 0x5bc44b869d06de 0x13c005803100b6) (w 0x127421b400b8022 0xc61e986ba8023 0x2461c587530dae 0x281a04dc00b04f6))) (q (q (w 0x287c1a54115893a 0x25c0b1411993a2 0x4be30c812d821e 0x45636481150d05) (w 0x662099c0110d01 0x4cc1fe86e10a06 0x17c30181150292 0x4ec00481bf0b36)) (q (w 0x4bc0928135027a 0x2c03e804f04f6 0x166c3ab407d8136 0x13c03e81650b4a) (w 0xf0203ec00b0136 0x3bc4c5411588ea 0x1e94284412f83f2 0xb7c22f86c68267))))) (q (q (q (q (w 0xc5c18f83210266 0x1b1a0a4c12f009e 0x91418f832107de 0x13c2a285130076) (w 0x53c0968148829f 0x2c03e809b025e 0x9ec07a8518825b 0x8fc04b8008825f)) (q (w 0x4bc14f843b048a 0x4f4092804f04f6 0x4cc01382df0276 0x26c096813d0276) (w 0x13c0ee800b00fa 0x2b02005c00b0136 0xa6a013c6d70d66 0x26b203ec8a101be))) (q (q (w 0x167c0d1409784ce 0x1de204dc1fd0eba 0x16b436e40df864e 0x1004336412d8da2) (w 0x56a097c6c10d7a 0x4ce36b805f0c06 0x52613382611509 0x15e411e81bf062d)) (q (w 0xdac01341498292 0xd620a7c8f9043a 0x53c11c8235086a 0x53e02f85fb0626) (w 0x24043b084230929 0x54602f85fb0dae 0xdac10e8239098d 0x1b5c0a7842502a2)))) (q (q (q (w 0xca42a4414f91f2 0x26b20adc4af0d16 0x2c0a7815b0afa 0xd741198434829f) (w 0x56e0b2831306b6 0x5be00583d10b1d 0x16e42b2814303c1 0x50c4e885fc8287)) (q (w 0x53c02f87450626 0x50e005815b02de 0x2ac2eb83db0dc5 0x1b420b7c6bb02b7) (w 0x2c2c880631256 0x68c14e805082e7 0x1c441b581730372 0x10b423684790702))) (q (q (w 0xbac02f85f10016 0x5bc37186e10ac6 0x1b1c24386bb0dae 0x1e7c0a1814f03fa) (w 0xbac37140518286 0x56c4f681568287 0x161c35d89490d8e 0x2c028831f0642)) (q (w 0xb5a0a7c31900a3 0x1404013415788e6 0x9ac0ab402786d6 0x1b5c371805100fa) (w 0x13da0adc00b11f2 0x5be14b81a30616 0x53c005859902b6 0x16e44e8415b80a2)))))) (q (q (q (q (q (w 0x9ac1ad89cf095a 0x1d1414d807d0552 0xc440ad816f00be 0x53c005859900a2) (w 0xd6c12f81ca80fb 0xc4403e816506ba 0x53c028800b0b32 0xd94013871080fb)) (q (w 0x124c04a805303d2 0x2c47c80090536 0x68c01c815682b7 0x1b5c2c3815b052e) (w 0x2c2b886e311f2 0x55e03e814f00a2 0xa2435d87db0585 0x13c40d280ab0b92))) (q (q (w 0x56e03e80510016 0xa6c12182670141 0x56c0cf81b909aa 0x53c028800b02ae) (w 0x56c04b84d480a3 0x53c005807d00a2 0x94419d875080a3 0x1f241dd806101ce)) (q (w 0x2c0478a090812 0x18600d81f903fa 0x1ebc03ec9d107ad 0xf540a5408f87ee) (w 0x23c0c98417165e 0x148c2c4858f00c2 0x14a426e82b30036 0x68c4a487b906b2)))) (q (q (q (w 0x2c07481ad04da 0x872030c1fd00a2 0x23e1c189750472 0x25e12084bd0439) (w 0x148c04b8239149d 0x1e220a7c1fd0f72 0x8ec36b89d10d66 0xebc1dd83cf0796)) (q (w 0x13041b5851d07e2 0x53c11a8233043a 0x7e400d8313011e 0x163c0fe84c30346) (w 0x55e00580510b26 0x56e35d85bf0d8d 0x50434e82eb0019 0x1aec37180610d8e))) (q (q (w 0x2744177805e801b 0x14403c8157001a 0x1b8c190815a801b 0xc7c005856f1292) (w 0xc22030c00d00a2 0x15bc13689490a52 0x506006800b00a2 0x91416181a50479)) (q (w 0xbac05585630b92 0xa2436386bb0dc6 0x3600680610282 0x18635780350dad) (w 0x3602880790019 0x4433e4051863a 0x4636b830f020e 0x20fc2ca87870921))))) (q (q (q (q (w 0x1e403086b880f3 0x11aa030c6d713a2 0x1aea03cc0cd01aa 0x23e436b869d0996) (w 0x50600681250016 0x17c3a2826b0c09 0x1b1c0a1816a82af 0x55c52a86bb0d16)) (q (w 0x18c2ab823f048a 0x2c1cd81530dae 0x15fc028800d024a 0x2ac2eb805f0c06) (w 0x1aea0a0c69d0282 0xcfc16f869d0786 0x186030869c8287 0x23dc36b83150286))) (q (q (w 0x135c52a81a500c6 0x15c4092823d047e 0x3402881410016 0x122c52a80608287) (w 0x4942b8814304da 0x2c0288141001a 0x6b4057888e80c3 0x1b1c17583868287)) (q (w 0x119c25e846d0286 0x33411f823d00f2 0x4cc00584d701aa 0x135c37180a10d76) (w 0x1440068125047e 0x1b8a030c0610282 0x9b435d86c70ac6 0x1860a08061048a)))) (q (q (q (w 0x2c2b88a550b61 0x146006806100a2 0x17c301816100b5 0x36006806100a2) (w 0x14d421a81bd0289 0x146005800d0506 0x1bdc56080d10da9 0xcd42e785d10be6)) (q (w 0x6c4d6814f048a 0x3c44e082df0382 0xdac01285730ab6 0x109c54284c905b6) (w 0x7f40fc88270982 0x14414187eb009e 0x1a72012c00b001a 0x26b407882df09f6))) (q (q (w 0x91413785690ae6 0x145411e80a500c6 0xa0c3f5804f004a 0x36005800d00a2) (w 0x156415d82c10ea1 0x11fa012c2970aa6 0x9415980a7001e 0xc4c2a88297012e)) (q (w 0x23c0fe854b0346 0x10aa007c00b001a 0xa5c15e80d90a76 0x18c359838c804b) (w 0x2c047800f00a3 0x153406582bc801f 0x18614b846908d6 0xaec1b488c70aa9))))))) (q (q (q (q (q (w 0x1384030802501ca 0x7f42a581a3097e 0x186005800d0626 0xaec458845d01b1) (w 0x18425e85530ab2 0x342a581a3052e 0x29a030c1fd0016 0x14ec25f854d110e)) (q (w 0x7f4005854b0346 0x14fc2ac4079801a 0x31c15e8079097a 0x68c189829700c2) (w 0x340fe800b0a96 0x25a435d4061801e 0x11a203cc69d0156 0x1fe2047c4bf141a))) (q (q (w 0x10a404784bd0376 0x245a047c88d01b2 0x16ea04bc4bf141a 0x1b5c0478097097a) (w 0x18416f82b300f2 0x154414b81f9034a 0x2c2a581a30626 0x3e007800d03fa)) (q (w 0x17c2bf87370d75 0x3c12080630d3a 0x29c012400f8b1e 0x11c41dd402581c6) (w 0x2c406c83f10676 0x941808053014e 0x96189829701c6 0x9434e87470021)))) (q (q (q (w 0x152c0d1858f03f2 0x8d4006819703fa 0x1b82012c00b001e 0x91414686330d1a) (w 0x8cc26084c9004a 0x131a007c00b001e 0x2c0e18557004e 0x59404d879e804b)) (q (w 0x3e0068025001e 0x3a008c0110d39 0x45c0ec400f863a 0x126c04a8008804b) (w 0x3c2c387790346 0x1fa407340278016 0x12f429e8713007e 0x255415485530aaa))) (q (q (w 0x22bc2c389ed063e 0x155201fc0950486 0xc7c4aa85530792 0x90c192830104d6) (w 0x113c236834e80a7 0x3b2030c321056e 0xc7c156844f08da 0x12844e886c700c2)) (q (w 0x7a4359853b0dae 0x91401f8053050e 0x6840048493012a 0x161c0128431004e) (w 0x9e007800b001a 0xc7c4e2899b103d 0xe0c1da81a3065a 0x2ac21786ba807f))))) (q (w 0xd2408386ba80a7 0x52c4c8853900c6 0xe434e8053042a 0x161c4f6831f0512) (w 0x27b418f80c90dae 0x3401f85870346 0x9c003800f0016 0x7f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,1884206),(6,16644292654),(7,1080963977603956782),(8,7896026205551757361178),(9,6912335879),(10,131955221053472),(11,130868618266211813188427790),(13,1941675),(18,69823399115041718974693510),(19,4868290867064619706408684170362912),(20,355820108381544470),(21,74962256122560482330673199),(22,1040449173210783790),(24,22952722519),(26,544983388029976607),(27,6576889867),(28,113811064496174),(29,136901480046743),(30,16107814926),(31,39881038783000013874531324370673319968),(34,14161666199),(35,1612355194636263462),(36,932332544174669959),(38,936862535705043083),(39,1581239),(40,963870386419785760),(41,450663373308226289466675036191),(42,131954280636463),(44,113259362050080),(45,704545),(47,428),(50,1842002487586930694),(51,12987588777573664620576),(52,106394327382983651711434784),(53,7464223873909382567510261274902572),(54,9150404751429401313297),(58,32704556089745844000011707178544847674259743891494),(62,10469638176),(64,9187406396345614196751),(65,932351236409368715),(67,4868253721609332739372574012866586),(68,117661637206151),(69,87420906364974),(72,1753270),(78,113810124955694),(79,4169428061659701960721),(81,7600707155339020124207),(85,432),(91,292759816450072593),(93,12885172255),(94,463909797436407846),(98,7121289988149288845463),(105,55314222974075996373114912),(107,118761685672083),(109,69520835506133846121111594),(110,136903359135890),(111,58337386221991740048621714),(112,297139765346391501691985199136),(116,132506654875817),(117,100061464420399),(118,5906292758),(119,1121496924005982254),(121,9187564034978500583605),(122,13893034119),(124,188024609234975),(125,5906235424),(130,7464543298711831151550780046180406),(134,13208954238649337233511),(138,126457663111255),(140,136353804419104),(141,136903627759817),(143,10551929453568162258958),(144,75264524642103917632946326),(145,1121528813870055600),(148,96725355269307110237929490),(149,235859069763598),(150,1540357530223042582),(151,6774894322304493104983017079177230),(152,100615985537169),(156,7248601130),(163,7121258451406152687760),(164,824257149509181486),(166,440753200027979498089762521102),(168,1117010367546441759),(169,1288047087694594062),(170,1121514516997644435),(172,1121528813870301390),(179,157233854013469),(180,1288116365316718639),(182,86871888756769),(186,8486475169637634523336),(188,118211393020039),(189,1761313),(191,1085481322938507406),(193,127008090284239),(194,1121502420826054801),(196,16443400338),(197,118208171581585),(202,1117024664419754118),(203,1121523315238363278),(205,222104838832168),(212,31131758528153741401669642),(213,13208413748962376736809),(218,136901479964718),(225,127004801294382),(226,13651626560119993008178),(227,819747502366441519),(228,1035920284480225327),(230,1085467576962695215),(232,1612345298024603689),(237,4169319980766203215903),(240,869298094256513184),(242,136903694803081),(243,7121289988699044708506),(249,12886179873),(250,544991635843956768),(253,94569476735023),(254,11611234350),(259,1294369),(262,136354877866083),(263,716158662750642222),(267,1121528813870252205),(271,1040432129304059950),(275,355810211233259546),(276,11142342363015744405542),(277,827016490278240978391219429393),(278,1360113478899417102),(279,1360113478899384334),(280,1360112928808026126),(286,96768433111086),(287,96768432914478),(289,93469629595694),(293,1085495066498564256),(298,9187523502031762809013),(300,11806425149669825126432),(302,33852284366665173325643792),(303,106114751766574),(311,132503030603822),(313,8486326530504804843567),(316,75263601773401251372195872),(317,14429708334),(319,7084346956007787855919),(320,8855234387083904811055),(321,127005875298350),(322,126456722907200),(326,413),(328,11437445227251558137903),(336,131955221037144),(337,23576710133417695275835402),(341,7626485626316221622787699097608236),(346,9187564043225642967086),(353,1396146674501828646),(354,1396151622304055318),(355,1121528813869948974),(356,1396146674501730326),(357,1396146124410372118),(359,716157013214765191),(362,7504788688581221611257855404556303),(365,1049439330035351702),(369,712759),(371,136905372655817),(374,1932180593409392672),(376,594276206220710150237466394638),(377,30790016974870),(382,7895598320148126285839),(387,1117010918980239449),(390,1585399024592322672),(391,17594266632214),(395,100617327558790),(397,8855364976076176875535),(401,274748167525040156),(407,97318255804463),(408,136901547188390),(409,87420973490319),(411,1072111387911702669827462397966),(414,113252852031503),(416,4169423571255422214176),(418,1040445323108008071),(420,17594266599438),(421,6174736416),(422,126458401448087),(424,69521167673662054769836182),(425,720663361889673363),(426,62266800968614704522321935),(427,136905372475561),(432,7969961764342093570074),(438,1540367426364563478),(443,1040424983082360878),(446,36271907132028932963270696),(447,8855085709464812511264),(453,420),(459,17594266599443),(460,11437373169107428753439),(462,132503030833198),(463,416),(464,1085473625149415596),(466,1121528813870252208),(467,16711819465),(468,424),(470,15637487750),(476,193519885615136),(478,1035907084971532304),(479,1072111384775679615552410804238),(483,6912786470),(491,6174670880),(492,193520221224992),(494,118209849516179),(496,6125438744705404038538038238920710),(497,8486470661086043586694),(498,183623811194894),(500,75264524642103369219375285),(501,13355376662),(502,9187564043225038979215),(503,35738154827808),(509,27381063712),(514,1396214294534086694),(517,26391433527334),(518,55313890563351764820819982),(519,66527433523265),(521,1085462629361762350),(522,231453103939606),(524,34155991687204313848217632),(525,616559429491307237530281590822),(526,16624648679265192862998538),(528,62128313196576),(537,1085495067505451150),(539,6174728218),(540,117661569777696),(541,35737886392352),(543,6577274922),(544,113259362058272),(545,9187559539076595622088),(546,1035946124077326383),(547,7785300018),(548,8855085709465080946720),(549,3894688163763383785316653089292428),(550,11142297321521979711530),(553,108207753141029769126404134),(554,9150670554527931424966),(555,4868253728862924334377912450146318),(556,103370832354918000979804247),(557,1540340479806816278),(560,1585329197415661585),(567,1932061834408574990),(568,66498484158208914511577236),(571,508942495779250208),(576,126447528566823),(577,59485386977857125768418501220448157702),(578,136187610786372457348691386390),(580,846778446919319706),(589,103915459821614),(591,1810633),(592,1810588),(593,1585329197147226129),(594,106394327382977051152007200),(595,14026506272),(596,8486322008208110379024),(602,1044962119358152751),(604,932350686653440033),(605,1396146123604934675),(610,1040440377788645423),(615,819742553691799585),(616,1288112508703596558),(617,8523364149785365889071),(619,792727003308638254),(623,6980165670),(625,1121523315171246249),(626,8486466158589753491595),(628,463901001343385614),(629,8523364149785366167599),(637,19647110820264355939139598),(643,932332544376094766),(646,9187564044321865908271),(648,9150620994039631102016),(650,1040432130646196270),(655,1121528812863619241),(656,127558852468782),(658,8486331036855090610223),(659,1085495067303846033),(661,95117487751214),(663,1080963428250681391),(671,119310837670039),(675,1121528813870039087),(680,1121502422705283248),(687,8486466158037648629807),(688,792356585258722879859044245536),(691,11806997106822568337440),(693,213856219643910),(694,8486466158039661658246),(698,222652312666118),(699,224851335921670),(701,3449143),(703,3514655),(704,3547439),(705,932338592495321134),(707,127005002899502),(710,7084369466306188484638),(715,833264898251276334),(718,3547423),(720,74960484825246309282218016),(721,1085481322938622097),(724,9187564034428744695989),(725,9187564034428744687763),(727,71949130679198805914854944043604238368),(729,463901001410535438),(731,13651626542517002100755),(736,355810211233259542),(737,13356478650541922500650),(740,3547447),(745,9187559539074112233639),(747,3547457),(748,968380033428332691),(751,183632267444238),(753,9150670554527931400392),(758,463918595677020207),(760,3514703),(762,75264635363109005356892328),(765,3514711),(769,3514715),(770,1585403422101864480),(772,292764765259038737),(777,3449191),(778,3481959),(780,136354878382214),(784,3416427),(799,3449203),(803,990898031565185172),(806,10551929453568162258973),(809,114363102494918),(816,118211392749703),(817,132505044328590),(831,72845455256518530608226440),(857,117659959279639),(882,1080969473349263407),(888,136355548889177),(897,8486475169637500305608),(901,1080990364070625361),(907,72542633438249964938723358),(915,114363101986887),(917,7637848342013284106256),(918,968374535870169230),(920,1085481323408703627),(922,1121502422705201312),(926,9187514495932623872204),(930,3514721),(931,10469236763),(935,3481903),(938,7896026206101379858571),(942,136902151151776),(946,113810192195723),(950,190229336784922),(953,932332543839166598),(956,6936795525814429106322),(959,10671579270),(965,702609926220464154),(973,136905372786857),(975,12886196257),(976,15053083657681976754216),(984,105562780213279),(986,113812742193290),(988,132506721845420),(991,1918659564040838266886),(992,1918673076490464280582),(998,13208332681418425950255),(1002,75263749811297729922900116),(1003,932332544376094855),(1004,932345738851205255),(1005,136352328237113),(1008,968387730009702535),(1009,74960522092585459152912544),(1013,1499200),(1018,136352328261805),(1023,1121515067424448672),(1027,8486213872887242481687),(1038,117658213883932),(1043,132506654793897),(1044,1585333594590093344),(1048,932332544376094859),(1051,136904768421977),(1052,8486466158589753508040),(1060,136904701305001),(1069,13651626560120932646962),(1071,105563720744993),(1077,100615985488010),(1083,716152614832693382),(1085,30830486416546749686562822),(1086,9187564043225508987080),(1097,130304208887976),(1110,136903762043084),(1111,136904701501641),(1113,136905372664009),(1118,16443408573),(1119,9187559539076260069576),(1124,106115221553325),(1126,113810125070481),(1127,127558852731087),(1128,932333094467485841),(1129,1747458235386396716),(1133,8486322008206566809616),(1138,132506722107595),(1142,8855473062466562695215),(1143,1121528813870309583),(1147,1040449725315375251),(1148,1117024664487125199),(1152,188022394642502),(1155,136905372786886),(1158,1121523865128206516),(1159,136904768463029),(1165,136351656386614),(1170,1819489987075645487),(1182,79167991570447),(1185,869295894964723857),(1188,12953559208),(1189,117659959222411),(1191,87421711687819),(1194,134702389682322),(1196,1121523862846480534),(1199,118210788769938),(1201,98416425255046),(1209,118208238706835),(1210,127008023109798),(1212,891425031574052344718489354278),(1216,132504104665261),(1217,136904701386921),(1218,9187577545776375972001),(1219,15503319175),(1220,127004734316679),(1223,136905372786854),(1229,116010692018355),(1233,927828394320977935),(1235,103916131229846),(1238,105563720646689),(1240,7600923336362504347663),(1241,106115557130408),(1243,6936809038262578765978),(1245,968383331963191431),(1248,1040449175492542598),(1250,6936795525814429106327),(1255,131955220938833),(1256,1278045),(1261,10403111055),(1265,1121502421899878560),(1270,12684951709),(1271,7084401003601362952336),(1275,1585329197416046624),(1278,9187577558973266985127),(1279,9187559539074112323751),(1290,69521389052606440527167622),(1295,16644751449),(1299,103366039650347),(1302,132504104632497),(1314,508942496047685664),(1315,11437373169657520111647),(1322,10537361542),(1330,136354877808745),(1332,1121530463808970936),(1338,1121496924475957398),(1355,869292596027170963),(1363,118208171532426),(1367,114363102224523),(1372,136904768422068),(1375,8486430115490425069607),(1378,9150620988537844391975),(1379,1085495067438227601),(1396,1040449175492542607),(1407,1823983689688825871),(1414,7261399777570449922909246547361830),(1417,1121528813870096557),(1421,1121528812259319953),(1430,7600923328665922953231),(1440,132506721951920),(1445,1612345848115945519),(1451,10470162465),(1452,2031705),(1455,1753177),(1458,10604380193),(1463,66498041350774506225090708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514915 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2744030c46d0695 0x23e005818300f3 0xc844a484570e2d 0xa24029869c812b) (w 0x8fc0318095063e 0xb7c41b890080a7 0x12f402f843b0bf6 0x14412187b506d6)) (q (w 0x14c122825f0d8e 0x23c36b8039000e 0x3400785870346 0xe6013803f0016) (w 0xae401fc0790aa9 0xa5c18f832b0562 0x3c00680270072 0xe64f68778804f))) (q (q (w 0x1460a584970695 0x119c456846d00ba 0x1aea029c32d001a 0x172402ec69d0732) (w 0x1b5c4e081a50156 0xa244cd80c900a6 0x68c196831f138a 0x3c00585870072)) (q (w 0x18c01e4039804e 0x14e0d1849b007b 0x266c233846d07b1 0x2744029831f138a) (w 0x3c00585870072 0xe6013805f0e8a 0x161c0138053063d 0x172029c00f0016)))) (q (q (q (w 0x27040d280530512 0x2ac01c85c90dae 0x14201cc0270016 0x11b400488ad00ae) (w 0xb2a028c00d0aaa 0x1444e081a50d66 0xaa435d80ab0b92 0xa2414b82ad055e)) (q (w 0xe4005832b063e 0xa82028c027001e 0xac415c855508da 0xabc154803e80a7) (w 0xe40288053063e 0x9e007800d004e 0x23dc012403994aa 0x49400580390022))) (q (q (w 0x27443b64011804e 0x494012c05f0c06 0x46013801114aa 0x9e0e189870485) (w 0x3c01382070021 0x33426b400f8016 0xfb443e8121138a 0x2c4c1ce8413074e)) (q (w 0xb1c3cd81a3042e 0xaa453440118016 0x1e2c36b4027855e 0x2d94220403991de) (w 0xc7c0928a550072 0xad4137846d004e 0x440d0890f0f72 0x1304163836b0386))))) (q (q (q (q (w 0x3400784db120e 0x854225400f8016 0xb7416d81490622 0x8f4290804f043e) (w 0xcc417c859701de 0x3c005800d0506 0xec4f6831e8023 0x165c07781b50022)) (q (w 0x34141833105f2 0x1062008c00f0016 0xb740a48583139e 0x1a7427d80f1043e) (w 0x1484264801110be 0x18c16f87eb009e 0x165c077823d048a 0xa0c006833105f2))) (q (q (w 0x4600786e10016 0x4dc3cf80870011 0x10409282df009e 0xcc417c85970022) (w 0x2c0078283001a 0x276c10f813e804f 0x165c0088041004e 0xa0c006833105f2)) (q (w 0x68a008c00b001e 0x3bc11e8011073a 0x6d419882f90b2e 0x2c006800f0506) (w 0x141c24d89c4801b 0xddc004400f813a 0x4ec09e800b03fa 0x273c1dc4011801a)))) (q (q (q (w 0x1b5c02f8745041e 0x22c295402784f6 0xfe4e7807c8073 0x7f4008800f004e) (w 0x9ec01680390342 0x2d5a013c00b001a 0x5940ae89c5065a 0x7f40088039004e)) (q (w 0x9ec005802d0342 0x4ac02f4027801a 0x68400780390083 0xb40fe841300c6) (w 0x2c016801104f6 0x3e013800d04f6 0x7f428a809d15d1 0xa0c006827b005a))) (q (q (w 0xd2a005c00b001e 0x644006c9d116b2 0x3e18981e102ca 0x1aec240893d0461) (w 0x461d4874f0d3a 0x3e0f5800b001e 0x2072013c74706c1 0x11b401386d70c9a)) (q (w 0x1aec0c889d10696 0x440b2805f0afe 0x7ac34e83130e6a 0x2d2a007c00f0016) (w 0x1aec37086dd14ca 0x2c008c3a90c2a 0x1a740b3868a804f 0xd62016c3290d76)))))) (q (q (q (q (q (w 0x1b7201cc30304ee 0xbca028c6bb0522 0xe2c2bd82c3100e 0x232416f805080a7) (w 0xa2401c81a304e2 0x17c2bf802d063e 0x5a2016c38b0af6 0xe602f857f0652)) (q (w 0xc0c1ac81e31571 0x1b7404f867880a3 0x154a02bc6bb0d3a 0x127c22184ed0a82) (w 0x15c35b405d96de 0x15e02e82df00a6 0x12941ad82df00a5 0x17c3a289d10326))) (q (q (w 0x1440d1805702da 0xc7c3bc82890192 0x3c013802d0072 0x2e43bc400f8016) (w 0x6bc22683e103d6 0xc8417080770dba 0x291423b8259002e 0x173c05586c7049e)) (q (w 0x1aec1d4874f051a 0xb8416140278d3a 0x9c370402d8516 0x3c3cf800f0016) (w 0x9e07b8348801f 0x14dc2de81290a59 0x234a000c7c10002 0x10fc0d883c50ad6)))) (q (q (q (w 0xea43a782310272 0xa2c17282c28073 0x7b420e848480a3 0xf1c0d580bd03de) (w 0x1441d486150962 0x14e1c5857b035e 0x12c42ba81ab0335 0x16dc08181ef03da)) (q (w 0xea430a834909d2 0x15ec0d780510c7e 0x104433c40578716 0x198c1b385e300bb) (w 0x1b441d4861508a6 0x15c031807b00de 0x120a02bc00b035e 0x16dc08181d503de))) (q (q (w 0x18fc1a485b309d2 0x18540d784b70716 0x2b1c33b40798752 0x1e403d806f0d9e) (w 0x15c10684b70992 0xea430a850b035e 0x1b1a02bc6dd0016 0x5fc367407d85d6)) (q (w 0x19dc1b5806300f6 0x83405b87cd00f2 0x185428580530d8a 0x2c02b86dd0752) (w 0x15e5a0831e80a7 0x1aec029c0530d39 0x22b420d4087801e 0xb2c16f81070dae))))) (q (q (q (q (w 0xe2c2bd81af0586 0x75c523408b8016 0x12dc4bc839506ea 0x19ca047c1af0f9a) (w 0x1ec03786cb1636 0x1e62588078812b 0x179c047c4b1011d 0xa3c57f85770c3a)) (q (w 0x142c22983670116 0x15ec1d486150a86 0x1dc03181af0716 0x1b44005807300f6) (w 0x150c285807900f6 0x141d6408b8016 0x224c10d8779016a 0x9d421985230432))) (q (q (w 0x1b2c33981a30822 0x18c03d806f012a 0x22e005808b004e 0x13a40ea81ed06f9) (w 0x22c34e40958b66 0x1e82043c00f010e 0x641ca81d50aee 0x661e384df045e)) (q (w 0x1aea045c4110219 0x7fc12e4087810e 0x16cc274834703a6 0x9141af87b10152) (w 0xb7c0b2850b0b66 0x1f40e88978812f 0xd7a03ec50b0962 0x187403e89810742)))) (q (q (q (w 0xa3c145809715fe 0x6bc16482cb05be 0x16c35d810702ca 0xe2c2bd83a90c2a) (w 0x21c00786dd0016 0x25e516824a80fb 0xb2408087c10179 0x185402881ab0b1a)) (q (w 0xdcc1c5857b0752 0x26b2028c1af078e 0x25403183f30822 0x25c3488051005a) (w 0x13241ca869306d6 0x12c45a585ed078e 0xea41c586150af6 0x1aec03e8697035e))) (q (q (w 0x2c043816500b6 0x202007c00f0a16 0x6bc2d983c70e4e 0xb61928551048a) (w 0x14bc05680b30dba 0xc94008875d0aa2 0x76c15184848023 0xe540f786c7099a)) (q (w 0xf1c1d486151696 0x1d3c3638229035e 0x1b7437081af0752 0x2cc01640118022) (w 0x1d742a8852f015a 0x30c298402d864a 0x4c3e0828f0596 0x1a4412782290b66))))))) (q (q (q (q (q (q (w 0x11c266869b005a 0x1a6425881af1696 0x1d3c14e80110d2e 0x18fc2bd83a90c2a) (w 0x3c00586bb0716 0x4e0d7840a8023 0xb61d4874f0459 0x10ea028c0fd0975)) (q (w 0xc942a8407d85d2 0x7bc0d3841c8103 0xb4117834903da 0x202043c3a90e9e) (w 0x1f4360409584fa 0x21c0378673012a 0x2bfa03ec29d0016 0x2494013822500a2))) (q (q (w 0x1f412280810d82 0x44007829d00a6 0x1a5c005838b0af6 0x179c30f808e80fb) (w 0x14403b807b0aee 0xcc2a181af0a16 0x185400985b30d3a 0x1f41c5857b0752)) (q (w 0x4e00880530016 0x18c4d8808b0cd9 0x92412387be8067 0x1dc039806f0066) (w 0x142c14e805100f2 0xe2c2bd83a90c2a 0x91c5864033835e 0xcc25886910492)))) (q (q (q (w 0x150c00982450102 0x142c007829d00a6 0x6bc1d486150022 0x4635d800b00fa) (w 0x4b2009c32503cd 0x4c34e81070abe 0x17c2fd80bb0342 0x3c0b2817b00b6)) (q (w 0x1a7400580110d76 0x49407b830e801f 0x3e35d869d001e 0x134a008c19711f1) (w 0x460058011130e 0x1a74005833d004d 0x108c22d84c48027 0x18c0378679068a))) (q (q (w 0x4436b8107023e 0x2c02f857f0bf6 0xe4c1cb887a8023 0x9e36b80ed02a2) (w 0x4600780110025 0x25d446781df09d5 0x41c1ef80268067 0xd2403b80730dae)) (q (w 0x41c00885470966 0x3c00980330dae 0xb8c34a40118016 0x4400780130066) (w 0x1702007c6bb0016 0x4603d80ab077e 0x4e2ce84d1066d 0x8bc092846f0b69))))) (q (q (q (q (w 0x9d410589a3063e 0xb441668121048a 0x9540d18ab91626 0x21244838159034a) (w 0x5400784db131e 0x88400c40278016 0x2fc25880370072 0x91c00cc0ab0b02)) (q (w 0x89c2e085430067 0x142c36e807b0022 0x2c01387eb0da2 0xaaa013c015001e) (w 0x20a43718b5905ea 0x1d14259850b0dc6 0x91c146864900be 0x9c3f5800b0022))) (q (q (w 0x111a008c00f002a 0x1b42028c0c10186 0x1fac00740118022 0x1b6c019801680a7) (w 0x2ac03d82270b82 0xf1c1b880008067 0x92401b80390442 0x1b7400b84b1048e)) (q (w 0x170411380bf0066 0x175c28582bf00f6 0x2c1c5863f0156 0x4400a800f0da2) (w 0x634e8053004e 0x91c12780190db1 0x150c1a481530026 0x4602f857f0156)))) (q (q (q (w 0xc8c0938051061d 0x14cc0e7820107c2 0x6944fe81c90452 0x93c16f82a50662) (w 0x2ac2c08477148a 0x2ac02a8012802b 0xe5a00bc00b009e 0x1ac27982d501fe)) (q (w 0xcc40d2822903da 0x11dc52282df054a 0xafc37080550dae 0x18fc14686330a86) (w 0x13c05585810716 0x2c00b8063032e 0xb3402b40178966 0x49412281eb0246))) (q (q (w 0x16040a980130462 0x9e4c781a509b6 0x18c037805d0865 0x2c00b84db004e) (w 0x402f857f0156 0x1b8200bc053001e 0x3d40088077002a 0xcc42e981c88023)) (q (w 0x56005847705be 0x1b72008c0110015 0x54c00982470032 0x15fc2a1800b0692) (w 0x4e28580ab00be 0x88c29184fd09f1 0xcc416f843b048a 0x10cc1f8850d075e)))))) (q (q (q (q (q (w 0x4c031806f00ba 0x188402980170022 0x407a800b073e 0x104433f4011801e) (w 0x7240cf8ab88027 0x1afa00bc3310a1a 0x17ec02786c501f2 0xd4371401980be)) (q (w 0x60c236840e804f 0x233c26486c70dc6 0x6600c8033809e 0x64013c0270dad) (w 0x4008800f0066 0xce02785108033 0x4400c81790c31 0xca01ac00f0002))) (q (q (w 0x6401a8089004e 0x1a740088001001e 0x28a000c69d02e2 0x3e0af815d003a) (w 0x1afc210846d04f1 0x1d52008c6c90da6 0x258c0b1401980fe 0x1b42013c00b0146)) (q (w 0x1d144e886e113ee 0xba435d403380be 0xca01ac6c70ace 0x1b5c00080378316) (w 0x270427181c68073 0xe601c84510016 0xe416780231311 0x2a9c0b140238002)))) (q (q (q (w 0xe6000800b0146 0xc6c59680e10da1 0x1464e786e5005a 0x15540f58955063d) (w 0x1462a1853f00a2 0xb7c028803d02c5 0x1b1c224843b0642 0xe400384c50dca)) (q (w 0x8c00584b30002 0xe24088895e80a3 0x1460008051000a 0x12d421d82e90209) (w 0xa3431986c709c6 0x2c01186e500a2 0x1b5c2fd80308047 0xc602f8001006e))) (q (q (w 0x25540cf85f50aa9 0x9c00380378ef2 0x7ac19082df063e 0x1b1c06d844906fe) (w 0xc437280230002 0xdc18f40278016 0xdfc0f5832105be 0x1436380db0892)) (q (w 0x8c01886e5004e 0x4d401940238016 0x8e0008023004f 0x44c19b824f0dc1) (w 0xbc4361403180c6 0x44c39680630062 0xbf436b40338156 0xc34127822f0da2))))) (q (q (q (q (w 0x253c03f816301e2 0x17c3a280010016 0x1b4201bc0ab0b02 0x1b9433c822f00e2) (w 0x1b1c4e081a5006e 0xcc05585810012 0xde00580010046 0xb6416f85670d8d)) (q (w 0x1b1a028c2990212 0x58c3728063066e 0x14401b810f059e 0x400580ab0bae) (w 0x67c29240378046 0xb7c01d833113fe 0x14e03f856702c6 0x19e400880150455))) (q (q (w 0x1b1c0048053139e 0x14402f85f10066 0x8c01b80ab0bae 0x1b0a008c00b0002) (w 0x1b9419b86bf025e 0x43c0b182cf00c6 0x2ac01985f10022 0x4005803700be)) (q (w 0x4600080270046 0xd200ac94b1061 0x8e00580ab0bae 0xc01ac0490fad) (w 0xde08886608007 0x1b5c024c9d1086d 0xb4c513822880a3 0x241988831034a)))) (q (q (q (w 0x11dc069832105be 0x160407a800b148a 0x436386e10156 0x3d43bf80230022) (w 0x4600080110046 0x40b2803d02bd 0x40af84b90022 0x7ca01ec01102ca)) (q (w 0x401e8053826a 0x1fac01140118022 0x1b3c0fa86c8807b 0xcc0ca84b30682) (w 0x8c00880010016 0x1cb2019c6e1007a 0x34c00440318062 0x23344e840558016))) (q (q (w 0x12cc1f984590e56 0xd2c251819507ee 0x1540498a1f01f6 0x2ac2fd87450062) (w 0xcc008800b00be 0x1560008023007a 0x1b4c0ca84b303e9 0x2ac02a80310dbe)) (q (w 0x2c01e803307be 0xc601180110002 0xb3c37280630819 0xc408781630d8e) (w 0xc601180010016 0x2407a8001004e 0x8c018813d0276 0x287c20a40238002)))))))) (q (q (q (q (q (q (w 0x440bd805b0716 0x14c0b2815d01e2 0x1b1a008c0230002 0x151c0054023830e) (w 0xdc403283fa804f 0xa140d787cd0596 0xe2c2e486130d82 0xc635786bd0156)) (q (w 0x170c0148abf0589 0xe7c31080ab0b92 0x261424483048053 0x1c0c28f818901ba) (w 0xd2c1eb846d07ee 0x1c41f2403385ce 0x27444a7867907fe 0xf602f85f10da2))) (q (q (w 0x57c031807f0bbd 0xa40f5803d0066 0x17c2f8802f0062 0x2401383e301e2) (w 0xa600880010016 0xa400480190871 0x1840ba40198002 0xd4421482e713a2)) (q (w 0x2b40c580af074a 0x42c4b981630146 0x9c08a4029800e 0x6401486d7005f) (w 0x6600880010016 0x1d14302818b0019 0x3600c800100be 0x1b7200cc1cd1381)))) (q (q (q (w 0x6436886bb0bda 0x44005800d0dae 0x1b5c50f80ea801b 0x4444dd895e8033) (w 0xbc0084029800a 0x400680290dae 0x400580290032 0x26dc55c400d801a)) (q (w 0x10c0cc895913da 0xccc424898f09b6 0x57439683e30012 0x149c0d1402f8226) (w 0x16ac0518a7509b6 0x1c14c844502aa 0x44c008800b005e 0x102017c0010e5a))) (q (q (w 0xc7a018c0630666 0x209c0fd81a3134e 0xa6422283dd0fea 0x1cb40178031000e) (w 0x34000800b0226 0x129c291402f8022 0xcb4109821913a2 0x21ac0d181f7063e)) (q (w 0x182433840318076 0x1fc0e2885b0b5e 0x9cc0b18289062e 0x2ac1c5863f0062) (w 0x5c16f82f905fe 0x34000800b02b2 0x17a018c02f0022 0x4c408c403385da))))) (q (q (q (q (w 0x401780310066 0xef4338402f801a 0xb7c21d824d0cde 0xcc0ac83310d8e) (w 0x58c010801f12be 0xbc002810f059e 0x44000800b001a 0x16a415987d4800b)) (q (w 0x2c6c0f280130346 0x13425083690bc6 0xd34231810b0012 0x10442d1816306f6) (w 0x134c00088cd011a 0x10242d4400d8016 0xc7c0fb8aaf0346 0x15542ac895509ce))) (q (q (w 0x18241f782df0642 0xd3400484a9049a 0x42c00584d306d6 0x1cc455340138002) (w 0x1b1c0098465115a 0x1140008011001a 0x182433c4013800a 0x3400987db0d8e)) (q (w 0x4e00280110016 0x7e35d85b30db9 0x1b1c00f824d0cf1 0x7e0b1806309a6) (w 0x19ac46d84050299 0x2ac2e4824d0686 0x34009801e8043 0x4400280010016)))) (q (q (q (w 0x41f585a2801b 0xc7a009c0f10dae 0x148c197827f0426 0x20e447283cd09ce) (w 0x22ca00fc38f0ca6 0x7c017c3630e7a 0x1c06783b907ee 0x1d140058027023a)) (q (w 0x3400986d700be 0x3c41b680050022 0x3436b805f0bf6 0xc4406484708027) (w 0x20e450a801f0ca6 0xee41fb802f071e 0x9c36b800b0332 0x57402f87450022))) (q (q (w 0x20c40b1808d0012 0x4002800d0026 0x6c1978522803f 0x168403686788037) (w 0x58c04683df0966 0x2b140d481f4805f 0x8bc152820103de 0x1584010843b005a)) (q (w 0x2e400f802f0d8e 0x58c031808d0012 0x175c2c080131062 0x2c00686d70156) (w 0xc00283df0002 0x2001c0050002 0xfa455c400d90d6 0x263c45784db05a2)))))) (q (q (q (q (q (w 0xfdc22c86d68027 0x287c02f85fb01f6 0x10444f7831e803f 0x139402582f905fe) (w 0x4c331856d002e 0x1d94049801f0076 0x40058113001a 0x3600180050022)) (q (w 0x58c031814d0fd5 0xb7c16e81a50016 0x34418831705b2 0x1f6400280030002) (w 0xe00080050006 0x1609281350049 0xa006c0010006 0x1ed2008c0010efe))) (q (q (w 0x4f40088099070a 0x3600680010006 0xc09a812500a1 0xe011800d0002) (w 0x3614080810345 0x21dc0af40119306 0x7dc0084013831e 0x1d744d980c48023)) (q (w 0x68406f401782ba 0x44006801f809e 0x4c01c80331306 0x3600180010016) (w 0x63c13e87e31285 0x17c3a28605009e 0x13c006802701d2 0x2006c0030002)))) (q (q (q (w 0x2432008c0030026 0x278c3ff830303c6 0x57c3ae8043002e 0x634194802b0027) (w 0x2c0088039007e 0x57a008c0030002 0x20200bc18f0666 0x7dc0d180db048a)) (q (w 0x177a010c04f03d6 0x7c0d1808106aa 0xd5c00480130042 0x4400b805f0be2) (w 0x2c0008003001a 0x17c3a280170c0a 0x28a006c0030002 0x42c4b98163031e))) (q (q (w 0x4005800d000e 0x13c048400d8006 0x2006c003001a 0x57a008c00d0052) (w 0x1b5c02c818f010a 0xc000800d0022 0x2342002c001000a 0x1d445f400d831e)) (q (w 0x19c1eb846d0e16 0x2ac2e4805f0e8a 0x274408d838b0c26 0x17c3a280690902) (w 0x11c33b4011809e 0x19c18386f108c2 0x274403484810022 0xe2c309805f0e8a))))) (q (q (q (q (w 0x20c0044011809e 0x2c26980108027 0x1f84009800d009e 0x460008003000a) (w 0x68c1f883b701e5 0x24557801f0126 0xd2c1eb846d07ee 0x27441ab80010fc2)) (q (w 0x400287e10026 0x432004c0030022 0xf5c18383f70ee6 0x241c586130696) (w 0x1f8400989d10022 0x260008003000a 0x23b41eb850f1695 0x1b840348481045e))) (q (q (w 0x2ac2c0805f0e8a 0x464e8838b0c26 0x10a418f88bd1309 0x13c23380d70036) (w 0x1f3448d4007800e 0xc1c22a84b106d6 0xf5c23683f7000e 0x13c1c586130696)) (q (w 0x27440b180630022 0x242ec810b12e6 0x2c3f084d3001a 0x14001804f0002) (w 0x1c01b877e800f 0x52003c0050002 0x11d41a54009809e 0x1c36b801313a2)))) (q (q (q (w 0x460008003000a 0xd4a009cb5f0695 0x125c4e88647031a 0xc00880070026) (w 0x400480350002 0x1600380050006 0x1409281350091 0x1600080070dae)) (q (w 0x252c00c8185001d 0x5940ae817b009e 0x1400180010016 0x51c0f08a96800f) (w 0x13c2678b570652 0x1d94006896302ca 0x5740af801d000e 0x140b280030002))) (w 0x49421b805a8007 0x14001813513a2 0x2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h29 h55 h59 h61 h62 h76 h93 h95 h97 h112 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u93 Z3154 93) 125) 127)
  have u121 := (R u127 (R u125 (R u93 Z3163 93) 125) 127)
  have u117 := (R u127 (R u125 (R u93 Z3165 93) 125) 127)
  have u109 := (R u127 (R u125 (R u93 Z3166 93) 125) 127)
  have u12 := (R (R (R Z3939 u62 62) u76 76) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u45 := (R (R (R Z4132 u62 62) u109 109) u126 126)
  have u48 := (R (R (R Z4140 u62 62) u112 112) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u53 := (R (R (R Z4161 u62 62) u117 117) u126 126)
  have u57 := (R (R (R Z4166 u62 62) u121 121) u126 126)
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2514915 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1081 18),Z2021,Z3735⟩,⟨Z329,Z1231,(R u48 (R u12 Z2242 12) 48),Z3949⟩,⟨Z528,Z1433,(R (R Z2779 u50 50) u62 62),Z528⟩,⟨(R u48 Z793 48),Z1780,Z3339,(R u48 Z793 48)⟩⟩,⟨⟨(R u65 Z127 65),Z1130,(R u57 Z2074 57),Z3803⟩,⟨Z348,(R u18 Z1293 18),(R (R (R Z2378 u109 109) u112 112) u126 126),Z4019⟩,⟨(R u12 Z588 12),Z1500,(R (R Z2907 u119 119) u128 128),(R u12 Z588 12)⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),Z3489,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1180 u95 95) u119 119),(R u98 Z2152 98),Z3840⟩,⟨(R u1 Z420 1),Z1343,(R (R (R Z2642 u113 113) u119 119) u123 123),Z4073⟩,⟨Z671,Z1606,(R (R (R Z3016 u114 114) u121 121) u126 126),Z671⟩,⟨Z961,(R u34 Z1906 34),Z3574,Z961⟩⟩,⟨⟨(R Z296 u66 66),Z1211,Z2205,Z3885⟩,⟨(R Z484 u2 2),Z1395,Z2681,(R (R Z4164 u62 62) u126 126)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 (R u48 Z3270 48) 63),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1007 82),Z1965,Z3641,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1094 18),Z2040,Z3760⟩,⟨Z333,Z1235,(R (R Z2275 u76 76) u112 112),Z3959⟩,⟨Z550,(R Z1444 u76 76),(R (R (R Z2804 u114 114) u117 117) u126 126),Z550⟩,⟨(R u48 Z797 48),Z1792,Z3417,(R u48 Z797 48)⟩⟩,⟨⟨(R u12 Z146 12),(R Z1151 u55 55),Z2094,Z3809⟩,⟨Z353,(R u82 Z1316 82),(R u48 (R Z2457 u47 47) 48),Z4030⟩,⟨(R u45 Z622 45),(R u93 Z1529 93),(R u57 Z2922 57),(R u45 Z622 45)⟩,⟨Z924,(R u98 Z1837 98),Z3496,Z924⟩⟩,⟨⟨(R u65 Z238 65),Z1187,(R u98 Z2160 98),Z3858⟩,⟨(R u65 Z440 65),(R Z1366 u59 59),Z2647,Z4103⟩,⟨Z721,Z1628,(R Z3094 u59 59),Z721⟩,⟨(R Z966 u81 81),(R u98 Z1932 98),Z3579,(R Z966 u81 81)⟩⟩,⟨⟨Z304,Z1215,(R (R Z2221 u111 111) u123 123),Z3900⟩,⟨(R (R Z506 u66 66) u76 76),(R u12 Z1400 12),Z2693,(R (R Z506 u66 66) u76 76)⟩,⟨Z779,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R u48 Z3274 48) 63),Z779⟩,⟨(R u82 Z1012 82),(R (R Z1984 u47 47) u55 55),Z3680,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1109 82),Z2047,Z3764⟩,⟨Z340,(R (R Z1256 u17 17) u29 29),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3966⟩,⟨Z556,(R u125 (R u93 Z1480 93) 125),(R Z2880 u55 55),Z556⟩,⟨Z817,(R u34 Z1800 34),Z3439,Z817⟩⟩,⟨⟨(R u1 Z205 1),(R Z1155 u55 55),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3823⟩,⟨Z395,(R u82 Z1325 82),(R u57 (R u53 Z2499 53) 57),Z4038⟩,⟨Z645,Z1540,(R (R (R u57 Z2938 57) u59 59) u61 61),Z645⟩,⟨Z936,(R u53 (R u45 Z1860 45) 53),Z3539,Z936⟩⟩,⟨⟨Z276,Z1192,Z2170,Z3866⟩,⟨(R u65 Z447 65),Z1375,Z2656,(R (R Z4113 u62 62) u126 126)⟩,⟨(R Z747 u47 47),Z1644,(R (R Z3118 u123 123) u128 128),(R Z747 u47 47)⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),Z3616,(R u18 Z972 18)⟩⟩,⟨⟨Z310,Z1222,(R u48 Z2228 48),Z3907⟩,⟨Z512,(R u12 Z1406 12),(R Z2699 u114 114),Z512⟩,⟨(R u48 (R u12 Z784 12) 48),Z1765,Z3321,(R u48 (R u12 Z784 12) 48)⟩,⟨(R (R Z1044 u17 17) u29 29),(R (R Z2008 u111 111) u119 119),Z3686,(R (R Z1044 u17 17) u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1120 82),(R Z2063 u112 112),Z3793⟩,⟨Z344,(R u93 Z1273 93),(R u48 (R u45 Z2330 45) 48),Z3977⟩,⟨(R Z560 u76 76),(R u125 (R u93 Z1491 93) 125),Z2897,(R Z560 u76 76)⟩,⟨(R (R Z829 u76 76) u112 112),(R u34 Z1812 34),Z3464,(R (R Z829 u76 76) u112 112)⟩⟩,⟨⟨(R u1 Z212 1),Z1167,(R u34 Z2137 34),Z3831⟩,⟨Z406,(R u82 Z1332 82),(R (R Z2619 u55 55) u59 59),Z4048⟩,⟨(R u93 Z652 93),(R u63 Z1563 63),(R (R Z2991 u50 50) u62 62),(R u93 Z652 93)⟩,⟨Z950,(R (R (R Z1899 u97 97) u109 109) u117 117),Z3547,Z950⟩⟩,⟨⟨Z283,Z1200,(R (R Z2195 u47 47) u59 59),Z3881⟩,⟨Z455,(R (R Z1390 u95 95) u123 123),(R Z2673 u50 50),Z4154⟩,⟨Z752,(R (R Z1654 u95 95) u128 128),(R (R Z3122 u123 123) u128 128),Z752⟩,⟨(R u82 Z997 82),(R u98 Z1949 98),Z3620,(R u82 Z997 82)⟩⟩,⟨⟨Z318,Z1226,(R u48 Z2235 48),(R (R Z3917 u62 62) u126 126)⟩,⟨(R u12 Z519 12),Z1424,(R (R (R u53 Z2724 53) u55 55) u61 61),(R u12 Z519 12)⟩,⟨(R u12 Z788 12),(R Z1770 u33 33),Z3328,(R u12 Z788 12)⟩,⟨(R u93 Z1063 93),(R u48 Z2013 48),Z3721,(R u93 Z1063 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1083 18),(R u48 Z2025 48),Z3739⟩,⟨Z330,Z1232,Z2252,Z3950⟩,⟨Z529,Z1438,Z2795,Z529⟩,⟨(R u12 Z794 12),Z1789,Z3341,(R u12 Z794 12)⟩⟩,⟨⟨(R u65 Z128 65),Z1132,(R u57 (R u45 Z2076 45) 57),Z3805⟩,⟨Z349,(R u18 Z1297 18),(R (R (R Z2379 u109 109) u112 112) u126 126),Z4022⟩,⟨(R u12 Z590 12),(R (R Z1525 u29 29) u62 62),(R (R Z2909 u119 119) u128 128),(R u12 Z590 12)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1828 98),Z3491,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),Z3847⟩,⟨(R u1 Z421 1),(R Z1363 u59 59),(R (R Z2643 u113 113) u119 119),Z4075⟩,⟨Z718,Z1617,Z3071,Z718⟩,⟨Z962,(R u34 Z1910 34),Z3575,Z962⟩⟩,⟨⟨Z300,Z1212,Z2211,Z3886⟩,⟨Z491,(R u12 Z1397 12),Z2682,(R (R Z4167 u62 62) u126 126)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1735 98),(R u63 Z3271 63),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1009 82),(R (R Z1979 u47 47) u55 55),Z3642,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1103 82),Z2041,Z3761⟩,⟨Z334,(R u57 Z1239 57),(R u45 Z2283 45),(R (R Z3960 u62 62) u126 126)⟩,⟨Z551,(R Z1445 u76 76),Z2859,Z551⟩,⟨Z805,(R Z1794 u97 97),Z3432,Z805⟩⟩,⟨⟨(R u12 Z159 12),(R Z1152 u55 55),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3810⟩,⟨Z381,(R u82 Z1319 82),(R u48 (R Z2458 u47 47) 48),Z4032⟩,⟨(R u45 Z625 45),(R u93 Z1532 93),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u45 Z625 45)⟩,⟨Z926,(R u98 Z1839 98),Z3517,Z926⟩⟩,⟨⟨(R u65 Z239 65),Z1188,(R u98 Z2161 98),Z3860⟩,⟨(R u65 Z441 65),(R Z1367 u59 59),Z2652,Z4108⟩,⟨Z722,Z1629,(R Z3096 u59 59),Z722⟩,⟨(R Z967 u81 81),(R u98 Z1936 98),Z3602,(R Z967 u81 81)⟩⟩,⟨⟨Z306,Z1216,(R (R Z2222 u111 111) u123 123),Z3901⟩,⟨(R (R Z507 u66 66) u76 76),Z1401,(R Z2694 u114 114),(R (R Z507 u66 66) u76 76)⟩,⟨Z780,Z1746,Z3317,Z780⟩,⟨Z1023,Z1985,Z3682,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1113 82),Z2053,Z3787⟩,⟨Z341,(R u93 Z1262 93),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3969⟩,⟨Z557,(R u125 (R u93 Z1482 93) 125),(R Z2881 u55 55),Z557⟩,⟨(R (R Z825 u76 76) u112 112),(R u34 Z1801 34),Z3460,(R (R Z825 u76 76) u112 112)⟩⟩,⟨⟨(R u1 Z206 1),Z1156,(R u34 Z2125 34),Z3826⟩,⟨Z399,(R u82 Z1328 82),Z2594,Z4039⟩,⟨Z646,(R Z1552 u126 126),Z2965,Z646⟩,⟨Z937,(R u53 (R u45 Z1866 45) 53),Z3540,Z937⟩⟩,⟨⟨Z277,Z1196,Z2179,Z3868⟩,⟨(R u65 Z449 65),Z1381,Z2657,Z4120⟩,⟨(R Z748 u47 47),Z1646,(R (R Z3119 u123 123) u128 128),(R Z748 u47 47)⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),Z3617,(R u18 Z981 18)⟩⟩,⟨⟨Z314,Z1223,(R u48 Z2229 48),Z3912⟩,⟨(R u12 Z515 12),(R u12 Z1411 12),(R u53 Z2707 53),(R u12 Z515 12)⟩,⟨Z785,Z1766,Z3323,Z785⟩,⟨(R u93 Z1051 93),(R (R Z2009 u111 111) u119 119),Z3716,(R u93 Z1051 93)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1121 82),Z2064,Z3794⟩,⟨Z345,(R (R Z1285 u81 81) u121 121),(R u48 (R u45 Z2331 45) 48),Z3979⟩,⟨(R Z561 u76 76),(R u125 (R u93 Z1492 93) 125),Z2898,(R Z561 u76 76)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1813 34),Z3465,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1176 u95 95),(R u98 Z2145 98),Z3832⟩,⟨(R u1 Z411 1),(R u82 Z1334 82),(R (R Z2620 u55 55) u59 59),(R (R Z4049 u62 62) u126 126)⟩,⟨(R u93 Z656 93),(R u63 Z1571 63),Z3007,(R u93 Z656 93)⟩,⟨Z951,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3553,Z951⟩⟩,⟨⟨Z287,Z1202,(R (R Z2196 u47 47) u59 59),Z3882⟩,⟨Z459,(R (R Z1392 u95 95) u123 123),Z2678,Z4156⟩,⟨Z755,(R (R Z1655 u95 95) u128 128),(R u63 Z3236 63),Z755⟩,⟨(R u82 Z998 82),(R u98 Z1950 98),Z3632,(R u82 Z998 82)⟩⟩,⟨⟨Z320,Z1227,(R u48 (R u12 Z2236 12) 48),Z3940⟩,⟨(R u12 Z522 12),Z1425,(R (R (R u53 Z2726 53) u55 55) u61 61),(R u12 Z522 12)⟩,⟨(R u48 (R u12 Z790 12) 48),Z1777,Z3333,(R u48 (R u12 Z790 12) 48)⟩,⟨(R (R Z1072 u81 81) u117 117),(R u48 Z2016 48),Z3722,(R (R Z1072 u81 81) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1087 18),(R u48 Z2028 48),Z3756⟩,⟨Z331,Z1233,Z2257,Z3955⟩,⟨Z530,(R Z1441 u76 76),(R (R (R Z2800 u114 114) u117 117) u126 126),Z530⟩,⟨(R u48 (R u12 Z795 12) 48),Z1790,Z3385,(R u48 (R u12 Z795 12) 48)⟩⟩,⟨⟨(R u65 Z129 65),Z1135,(R u57 Z2080 57),Z3806⟩,⟨Z350,(R u18 Z1299 18),(R u48 Z2446 48),Z4023⟩,⟨Z618,(R u93 Z1527 93),(R (R Z2910 u119 119) u128 128),Z618⟩,⟨Z917,(R u98 Z1829 98),Z3493,Z917⟩⟩,⟨⟨(R u65 Z233 65),Z1182,(R u98 Z2157 98),Z3848⟩,⟨(R u1 Z423 1),(R Z1364 u59 59),(R (R Z2645 u119 119) u123 123),Z4077⟩,⟨Z719,Z1620,Z3091,Z719⟩,⟨Z963,(R u34 Z1911 34),Z3577,Z963⟩⟩,⟨⟨Z302,Z1213,(R (R Z2217 u111 111) u123 123),Z3896⟩,⟨Z495,Z1398,Z2690,Z495⟩,⟨Z777,(R u98 Z1736 98),(R u63 (R u48 Z3272 48) 63),Z777⟩,⟨(R u82 Z1010 82),(R (R Z1982 u47 47) u55 55),Z3644,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1107 82),Z2043,Z3762⟩,⟨Z335,(R u57 Z1245 57),(R u45 Z2285 45),Z3963⟩,⟨Z554,(R Z1446 u76 76),Z2872,Z554⟩,⟨Z806,(R Z1795 u97 97),Z3434,Z806⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R Z1153 u55 55),(R (R Z2112 u97 97) u109 109),Z3813⟩,⟨Z387,(R u82 Z1322 82),(R u48 (R Z2459 u47 47) 48),(R (R Z4033 u62 62) u126 126)⟩,⟨(R u45 Z631 45),(R u93 Z1534 93),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u45 Z631 45)⟩,⟨Z934,(R u98 Z1841 98),Z3524,Z934⟩⟩,⟨⟨Z244,Z1190,(R u98 Z2163 98),Z3861⟩,⟨(R u65 Z443 65),Z1369,Z2654,Z4110⟩,⟨Z724,Z1630,Z3111,Z724⟩,⟨(R Z969 u81 81),(R u98 Z1937 98),Z3613,(R Z969 u81 81)⟩⟩,⟨⟨Z307,Z1217,Z2223,Z3903⟩,⟨(R (R Z509 u66 66) u76 76),(R u12 Z1402 12),(R Z2696 u114 114),(R (R Z509 u66 66) u76 76)⟩,⟨(R u48 Z781 48),Z1754,Z3318,(R u48 Z781 48)⟩,⟨(R u53 Z1027 53),Z1991,Z3683,(R u53 Z1027 53)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1114 82),Z2056,Z3789⟩,⟨Z342,Z1264,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3970⟩,⟨Z558,(R u125 (R u93 Z1483 93) 125),(R Z2883 u55 55),Z558⟩,⟨(R (R Z826 u76 76) u112 112),(R u34 Z1802 34),Z3462,(R (R Z826 u76 76) u112 112)⟩⟩,⟨⟨(R u1 Z207 1),Z1158,(R u34 Z2134 34),Z3829⟩,⟨Z402,(R u82 Z1329 82),(R (R Z2615 u55 55) u59 59),Z4044⟩,⟨(R u93 Z647 93),(R u63 Z1560 63),(R u57 Z2968 57),(R u93 Z647 93)⟩,⟨Z948,(R u53 (R u45 Z1872 45) 53),Z3542,Z948⟩⟩,⟨⟨Z281,Z1197,(R (R Z2191 u47 47) u59 59),Z3875⟩,⟨(R u65 Z450 65),(R Z1388 u95 95),(R Z2670 u50 50),Z4122⟩,⟨(R Z749 u47 47),Z1649,(R (R Z3120 u123 123) u128 128),(R Z749 u47 47)⟩,⟨(R u18 Z983 18),(R u98 Z1944 98),Z3618,(R u18 Z983 18)⟩⟩,⟨⟨Z315,Z1224,(R u48 (R u12 Z2230 12) 48),Z3914⟩,⟨(R u12 Z516 12),(R u12 Z1413 12),(R (R (R u53 Z2721 53) u55 55) u61 61),(R u12 Z516 12)⟩,⟨(R u48 Z786 48),(R Z1768 u33 33),Z3325,(R u48 Z786 48)⟩,⟨Z1052,(R (R Z2010 u111 111) u119 119),Z3718,Z1052⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1126,(R u57 Z2067 57),Z3799⟩,⟨Z346,Z1288,(R u48 (R u45 Z2333 45) 48),(R (R Z3980 u62 62) u126 126)⟩,⟨(R Z562 u76 76),(R u125 (R u93 Z1493 93) 125),Z2904,(R Z562 u76 76)⟩,⟨(R u82 Z906 82),(R u34 Z1815 34),Z3467,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),Z3835⟩,⟨(R u1 Z414 1),Z1337,Z2630,Z4067⟩,⟨(R u93 Z658 93),(R u63 Z1572 63),(R (R (R Z3012 u114 114) u121 121) u126 126),(R u93 Z658 93)⟩,⟨Z952,(R (R (R Z1904 u97 97) u109 109) u117 117),Z3559,Z952⟩⟩,⟨⟨Z293,Z1208,Z2198,Z3883⟩,⟨(R u12 Z460 12),(R (R Z1393 u95 95) u123 123),Z2679,(R (R Z4157 u62 62) u126 126)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1656 u95 95) u128 128),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z999 82),Z1955,Z3635,(R u82 Z999 82)⟩⟩,⟨⟨Z323,Z1228,(R u48 Z2240 48),Z3944⟩,⟨Z524,Z1427,Z2753,Z524⟩,⟨Z791,Z1778,Z3335,Z791⟩,⟨Z1076,(R u48 Z2019 48),Z3724,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1089 18),(R u48 Z2031 48),Z3758⟩,⟨Z332,Z1234,(R (R Z2271 u76 76) u112 112),Z3957⟩,⟨Z531,(R Z1443 u76 76),(R (R (R Z2801 u114 114) u117 117) u126 126),Z531⟩,⟨(R u48 (R u12 Z796 12) 48),Z1791,Z3412,(R u48 (R u12 Z796 12) 48)⟩⟩,⟨⟨(R u65 Z130 65),Z1141,(R u57 (R u45 Z2083 45) 57),Z3808⟩,⟨Z351,(R u18 Z1306 18),(R u48 (R Z2456 u47 47) 48),Z4028⟩,⟨Z619,(R u93 Z1528 93),(R Z2911 u128 128),Z619⟩,⟨Z922,(R u98 Z1836 98),Z3495,Z922⟩⟩,⟨⟨(R u65 Z237 65),Z1184,(R u98 Z2158 98),Z3854⟩,⟨(R u65 Z434 65),(R Z1365 u59 59),(R (R (R Z2646 u113 113) u119 119) u123 123),(R (R Z4078 u62 62) u126 126)⟩,⟨Z720,Z1623,(R Z3093 u59 59),Z720⟩,⟨(R Z964 u81 81),(R u34 Z1916 34),Z3578,(R Z964 u81 81)⟩⟩,⟨⟨Z303,Z1214,(R (R Z2219 u111 111) u123 123),Z3897⟩,⟨Z504,Z1399,Z2691,Z504⟩,⟨(R u12 Z778 12),(R u98 Z1739 98),(R u63 Z3273 63),(R u12 Z778 12)⟩,⟨(R u82 Z1011 82),(R (R Z1983 u47 47) u55 55),Z3651,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1108 82),Z2044,Z3763⟩,⟨Z336,(R u57 Z1251 57),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3964⟩,⟨Z555,(R u93 Z1478 93),Z2878,Z555⟩,⟨Z811,(R Z1796 u97 97),Z3437,Z811⟩⟩,⟨⟨Z194,(R Z1154 u55 55),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3817⟩,⟨Z388,(R u82 Z1323 82),(R u48 (R Z2460 u47 47) 48),Z4035⟩,⟨(R u45 Z633 45),Z1538,(R (R (R u57 Z2935 57) u59 59) u61 61),(R u45 Z633 45)⟩,⟨Z935,Z1852,Z3538,Z935⟩⟩,⟨⟨Z275,Z1191,Z2166,Z3863⟩,⟨(R u65 Z446 65),Z1370,Z2655,Z4112⟩,⟨Z735,Z1631,Z3117,Z735⟩,⟨Z970,(R u98 Z1938 98),Z3614,Z970⟩⟩,⟨⟨Z308,Z1218,(R u48 Z2224 48),Z3906⟩,⟨(R (R Z511 u66 66) u76 76),(R u12 Z1404 12),(R Z2697 u114 114),(R (R Z511 u66 66) u76 76)⟩,⟨(R u12 Z783 12),Z1763,Z3319,(R u12 Z783 12)⟩,⟨(R u53 Z1039 53),(R (R Z2005 u111 111) u119 119),Z3684,(R u53 Z1039 53)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1115 82),(R Z2059 u112 112),Z3792⟩,⟨Z343,(R u93 Z1267 93),Z2329,Z3975⟩,⟨(R Z559 u76 76),(R u93 Z1490 93),(R Z2884 u55 55),(R Z559 u76 76)⟩,⟨(R (R Z828 u76 76) u112 112),(R u34 Z1811 34),Z3463,(R (R Z828 u76 76) u112 112)⟩⟩,⟨⟨(R u1 Z211 1),Z1161,(R u34 Z2135 34),Z3830⟩,⟨Z404,(R u82 Z1331 82),(R (R Z2616 u55 55) u59 59),Z4046⟩,⟨(R u93 Z650 93),(R u63 Z1562 63),(R u57 Z2969 57),(R u93 Z650 93)⟩,⟨Z949,Z1882,Z3543,Z949⟩⟩,⟨⟨Z282,Z1199,(R (R Z2193 u47 47) u59 59),Z3880⟩,⟨(R u65 Z452 65),(R (R Z1389 u95 95) u123 123),(R Z2671 u50 50),(R (R Z4123 u62 62) u126 126)⟩,⟨Z751,(R Z1653 u95 95),(R Z3121 u123 123),Z751⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),Z3619,(R u18 Z985 18)⟩⟩,⟨⟨Z317,Z1225,(R u12 Z2233 12),Z3916⟩,⟨(R u12 Z518 12),Z1421,(R (R (R u53 Z2722 53) u55 55) u61 61),(R u12 Z518 12)⟩,⟨(R u48 Z787 48),(R Z1769 u33 33),Z3327,(R u48 Z787 48)⟩,⟨(R u93 Z1057 93),Z2011,Z3719,(R u93 Z1057 93)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1129,(R u57 (R u45 Z2070 45) 57),Z3800⟩,⟨Z347,(R u18 Z1290 18),(R (R (R Z2376 u109 109) u112 112) u126 126),Z4017⟩,⟨(R Z563 u76 76),(R (R u93 Z1494 93) u95 95),(R (R Z2906 u119 119) u128 128),(R Z563 u76 76)⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),Z3488,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),Z3837⟩,⟨(R u1 Z417 1),Z1341,(R (R (R Z2641 u113 113) u119 119) u123 123),Z4068⟩,⟨(R Z666 u109 109),(R u63 Z1573 63),(R (R (R Z3013 u114 114) u121 121) u126 126),(R Z666 u109 109)⟩,⟨Z960,Z1905,Z3561,Z960⟩⟩,⟨⟨(R Z295 u66 66),Z1210,Z2200,Z3884⟩,⟨(R u12 Z472 12),Z1394,Z2680,Z4163⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1657 u95 95) u128 128),(R u63 Z3269 63),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1000 82),Z1958,Z3637,(R u82 Z1000 82)⟩⟩,⟨⟨Z328,Z1229,(R u48 (R u12 Z2241 12) 48),Z3946⟩,⟨Z525,Z1429,(R u53 Z2757 53),Z525⟩,⟨(R u48 Z792 48),Z1779,Z3337,(R u48 Z792 48)⟩,⟨(R u18 Z1077 18),(R u48 Z2020 48),Z3733,(R u18 Z1077 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
