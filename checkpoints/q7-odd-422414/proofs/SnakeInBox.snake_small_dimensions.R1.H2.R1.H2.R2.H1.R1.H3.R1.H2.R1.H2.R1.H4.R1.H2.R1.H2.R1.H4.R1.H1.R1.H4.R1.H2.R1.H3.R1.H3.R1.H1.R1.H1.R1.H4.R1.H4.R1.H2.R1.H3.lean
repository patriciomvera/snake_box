import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155655) (lf 1499191) (lf 6375989279) (lf 102265185058846)) (node (lf 87970460827784) (lf 175925887434784) (lf 133605831098546) (lf 87970460827784)) (node (lf 6789122479188201341064) (lf 14832738507) (lf 3408159) (lf 6789122479188201341064)) (node (lf 2392116) (lf 1761367) (lf 3514795) (lf 2392116))) (node (node (lf 11208417415) (lf 3825639449) (lf 56631493189671) (lf 138550679928886)) (node (lf 14161207443) (lf 113812943986823) (lf 139104933028053) (lf 14161207443)) (node (lf 87421711769739) (lf 12322848423588720590862) (lf 3162419) (lf 87421711769739)) (node (lf 3959775243) (lf 136353804878024) (lf 3244397) (lf 3959775243))) (node (node (lf 11476770955) (lf 1414163272303001626) (lf 128108541313192) (lf 126458199326806)) (node (lf 30238650327059) (lf 1712329) (lf 1711436585662906428) (lf 30238650327059)) (node (lf 8117288054694580748428) (lf 63227757764691) (lf 3440961) (lf 8117288054694580748428)) (node (lf 32439284441139) (lf 120960977551514) (lf 3187075) (lf 32439284441139))) (node (node (lf 43432789794827) (lf 11658900734477227950108) (lf 139104127639725) (lf 138554169589866)) (node (lf 118209782161559) (lf 120410282221707) (lf 3326211) (lf 118209782161559)) (node (lf 1318945) (lf 133605361344659) (lf 3539279) (lf 1318945)) (node (lf 133603213598867) (lf 139103053717661) (lf 117657945423896) (lf 133603213598867)))) (node (node (node (lf 1204363) (lf 30239992635415) (lf 1585318752055590944) (lf 128653464518686)) (node (lf 114359947870344) (lf 1745097) (lf 66528306159669) (lf 114359947870344)) (node (lf 32437539397651) (lf 15906513101) (lf 3522847) (lf 32437539397651)) (node (lf 12081004712) (lf 12617996332616565440534) (lf 3342691) (lf 12081004712))) (node (node (lf 10268778631) (lf 101717107974297) (lf 128108608643271) (lf 126456320278586)) (node (lf 7748434236364146507923) (lf 127007486173319) (lf 2039929) (lf 7748434236364146507923)) (node (lf 120409073885339) (lf 936862535504150670) (lf 3359031) (lf 120409073885339)) (node (lf 129204227498123) (lf 51133398278171) (lf 3482023) (lf 129204227498123))) (node (node (lf 13624270987) (lf 103916399648939) (lf 1630362445917274154) (lf 136353804124246)) (node (lf 47830836371463) (lf 1646729) (lf 139104597278908) (lf 47830836371463)) (node (lf 1302559) (lf 63227757748243) (lf 3178821) (lf 1302559)) (node (lf 32439284424723) (lf 6241869901) (lf 3416479) (lf 32439284424723))) (node (node (lf 5301723143) (lf 139100905971869) (lf 1990771) (lf 5301723143)) (node (lf 100615985488007) (lf 129206509461643) (lf 3514795) (lf 100615985488007)) (node (lf 2214846489) (lf 1089990970819895442) (lf 3293523) (lf 2214846489)) (node (lf 3825639475) (lf 1135028616763703452) (lf 138548666662936) (lf 3825639475)))) (node (node (node (lf 1543626759) (lf 1396146124410372118) (lf 194620672491619) (lf 102266795671606)) (node (lf 1812127763) (lf 47834058006599) (lf 13724918087124272185396) (lf 1812127763)) (node (lf 50029859659795) (lf 15906480269) (lf 3260709) (lf 50029859659795)) (node (lf 1324114369164140550) (lf 118211594469526) (lf 3539303) (lf 1324114369164140550))) (node (node (lf 900812294652502150) (lf 136901614297241) (lf 127558852591782) (lf 138550948364346)) (node (lf 954862087250813074) (lf 1035945575462789254) (lf 206716307046456) (lf 954862087250813074)) (node (lf 120409073868939) (lf 1712209) (lf 3211577) (lf 120409073868939)) (node (lf 15906218155) (lf 12765570287955624935450) (lf 3539315) (lf 15906218155))) (node (node (lf 7453250302387237781643) (lf 4094124085) (lf 129758144512170) (lf 136354072559706)) (node (lf 84023517546404981246148614) (lf 58829979639883) (lf 3129438) (lf 84023517546404981246148614)) (node (lf 10551960966121102983182) (lf 120410953392339) (lf 3162439) (lf 10551960966121102983182)) (node (lf 11289920813158069854226) (lf 8389369933) (lf 3441023) (lf 11289920813158069854226))) (node (node (lf 13892706443) (lf 1532087) (lf 63228563054643) (lf 13892706443)) (node (lf 6715326495144419672198) (lf 1053962173263995018) (lf 3211543) (lf 6715326495144419672198)) (node (lf 2214830105) (lf 1745107) (lf 3391835) (lf 2214830105)) (node (lf 4094074901) (lf 778327) (lf 113260167282716) (lf 4094074901)))) (node (node (node (lf 9597689991) (lf 3825655861) (lf 15705358563) (lf 126456051843126)) (node (lf 5570256915) (lf 12027664488512367419398) (lf 136905641320661) (lf 5570256915)) (node (lf 50031738707979) (lf 44535523106831) (lf 3211559) (lf 50031738707979)) (node (lf 100066833784966) (lf 14430052505) (lf 3391851) (lf 100066833784966))) (node (node (lf 5033287691) (lf 33539064487979) (lf 197919140266056) (lf 1687630)) (node (lf 17044108140551) (lf 7047094345) (lf 2072701) (lf 17044108140551)) (node (lf 1286173) (lf 14027448525) (lf 3522875) (lf 1286173)) (node (lf 352271) (lf 120410684874907) (lf 3252619) (lf 352271))) (node (node (lf 13758603405) (lf 68723570860061) (lf 1941613) (lf 136354877866086)) (node (lf 87421443301511) (lf 120410416455883) (lf 3227907) (lf 87421443301511)) (node (lf 10805829775) (lf 133604958691475) (lf 3342667) (lf 10805829775)) (node (lf 133603213615283) (lf 121510733455517) (lf 86871619387416) (lf 133603213615283))) (node (node (lf 113810124955787) (lf 499769) (lf 1666395090623021106) (lf 113810124955787)) (node (lf 10330428900450345598984) (lf 7315497035) (lf 3162395) (lf 10330428900450345598984)) (node (lf 10805829789) (lf 1810645) (lf 3375457) (lf 10805829789)) (node (lf 16443154611) (lf 6376087631) (lf 1277980) (lf 16443154611))))) (node (node (node (node (lf 141838208024582) (lf 31339772796967) (lf 6241787937) (lf 113260301500446)) (node (lf 936836692953890952) (lf 696393) (lf 2007157) (lf 936836692953890952)) (node (lf 1269787) (lf 15906480331) (lf 3440927) (lf 1269787)) (node (lf 1417385) (lf 1540282755446358086) (lf 3539297) (lf 1417385))) (node (node (lf 13355901063) (lf 8120639541) (lf 1612345848116297798) (lf 113262180548666)) (node (lf 12013756563) (lf 127008023060679) (lf 139104933028021) (lf 12013756563)) (node (lf 120407194837147) (lf 12322848423038629232654) (lf 3277107) (lf 120407194837147)) (node (lf 7181131819) (lf 117661972889752) (lf 3309933) (lf 7181131819))) (node (node (lf 13624254603) (lf 1414163272302936090) (lf 136355079848104) (lf 128657222615126)) (node (lf 47830836371475) (lf 15638077641) (lf 1711436585126035516) (lf 47830836371475)) (node (lf 8117414157133615939732) (lf 63227623530515) (lf 3506497) (lf 8117414157133615939732)) (node (lf 63225610018867) (lf 120410617757850) (lf 3219847) (lf 63225610018867))) (node (node (lf 5301723147) (lf 139100906021045) (lf 139104127393965) (lf 1982578)) (node (lf 100615985488019) (lf 129206375243915) (lf 3350935) (lf 100615985488019)) (node (lf 18144022470681) (lf 1089990970954121427) (lf 3178833) (lf 18144022470681)) (node (lf 837769598330101906) (lf 139103053652125) (lf 119856968712216) (lf 837769598330101906)))) (node (node (node (lf 9799024774) (lf 1396146674501828646) (lf 193520355377184) (lf 1294366)) (node (lf 114359947853960) (lf 1745101) (lf 68727329415221) (lf 114359947853960)) (node (lf 32437539397643) (lf 14027432077) (lf 3178789) (lf 32437539397643)) (node (lf 1368103) (lf 14430134471) (lf 3359079) (lf 1368103))) (node (node (lf 92919001325703) (lf 136901614297269) (lf 128108608643239) (lf 128655343566906)) (node (lf 86321931657363) (lf 127008023044231) (lf 206716307144808) (lf 86321931657363)) (node (lf 120407194820755) (lf 114363102478478) (lf 3424567) (lf 120407194820755)) (node (lf 129205167022219) (lf 51133398212635) (lf 3391859) (lf 129205167022219))) (node (node (lf 11476885643) (lf 12550824107) (lf 1630361895557480490) (lf 138552827412566)) (node (lf 47832447049751) (lf 15638012041) (lf 139104060407996) (lf 47832447049751)) (node (lf 18144022421519) (lf 63228026183699) (lf 3227973) (lf 18144022421519)) (node (lf 63225878470707) (lf 8389369947) (lf 3359103) (lf 63225878470707))) (node (node (lf 5301854223) (lf 139100905906333) (lf 64329148555347) (lf 5301854223)) (node (lf 118208171532423) (lf 129207314768011) (lf 3547567) (lf 118208171532423)) (node (lf 2214846489) (lf 6241820755) (lf 3424599) (lf 2214846489)) (node (lf 4094074931) (lf 1135028616763637916) (lf 86871887822876) (lf 4094074931)))) (node (node (node (lf 4764852231) (lf 100617327796375) (lf 194621209362531) (lf 113261912113206)) (node (lf 3422740499) (lf 56630687899719) (lf 13724936101522781667380) (lf 3422740499)) (node (lf 32437673615371) (lf 8707854109071898132620) (lf 3309861) (lf 32437673615371)) (node (lf 100616656707719) (lf 16711868629) (lf 3211625) (lf 100616656707719))) (node (node (lf 1138699) (lf 136901614182553) (lf 127008761233574) (lf 117661569302606)) (node (lf 954862087519248530) (lf 1646665) (lf 16712114409) (lf 954862087519248530)) (node (lf 6862900449933387776138) (lf 5436465229) (lf 3359035) (lf 6862900449933387776138)) (node (lf 12684992653) (lf 12765570287405265141786) (lf 3277173) (lf 12684992653))) (node (node (lf 10537246859) (lf 4094124061) (lf 129758144315562) (lf 138553095848026)) (node (lf 87421443301523) (lf 50033081278475) (lf 3162371) (lf 87421443301523)) (node (lf 10551960966121102950414) (lf 133605092925651) (lf 3211591) (lf 10551960966121102950414)) (node (lf 11289920815357093109778) (lf 8389369885) (lf 3473791) (lf 11289920815357093109778))) (node (node (lf 10671480967) (lf 1532063) (lf 1666395641519816786) (lf 10671480967)) (node (lf 7895918115861830975622) (lf 1679437) (lf 3277079) (lf 7895918115861830975622)) (node (lf 270365) (lf 14832804051) (lf 3490139) (lf 270365)) (node (lf 7852236853) (lf 778319) (lf 117658213859356) (lf 7852236853)))) (node (node (node (lf 13355786375) (lf 3825655833) (lf 16242229475) (lf 128655075131446)) (node (lf 12013707411) (lf 12027736546106405347334) (lf 136905641320629) (lf 12013707411)) (node (lf 85232590831888008332066826) (lf 43435743043599) (lf 3309867) (lf 85232590831888008332066826)) (node (lf 15637749927) (lf 16711868569) (lf 3457387) (lf 15637749927))) (node (node (lf 2885902347) (lf 33539064487963) (lf 197920146923592) (lf 133054732320846)) (node (lf 30238650343447) (lf 14027399367) (lf 68727329366077) (lf 30238650343447)) (node (lf 51131384569877) (lf 14027448521) (lf 3277117) (lf 51131384569877)) (node (lf 319503) (lf 120960977617098) (lf 3375481) (lf 319503))) (node (node (lf 13758734477) (lf 4094074909) (lf 200118431989836) (lf 138553901154406)) (node (lf 118208171548823) (lf 129206509478091) (lf 3260675) (lf 118208171548823)) (node (lf 10671579279) (lf 133605361377491) (lf 3359055) (lf 10671579279)) (node (lf 133602810945683) (lf 139103053766861) (lf 100065759117336) (lf 133602810945683))) (node (node (lf 113810124955783) (lf 4094107681) (lf 134156727894226) (lf 113810124955783)) (node (lf 10805780631) (lf 6241787981) (lf 3244315) (lf 10805780631)) (node (lf 10805829785) (lf 2007253) (lf 3408225) (lf 10805829785)) (node (lf 12685058197) (lf 6376087583) (lf 136349911810076) (lf 12685058197))))) (node (node (node (node (lf 1138823) (lf 31339772796951) (lf 193520355475536) (lf 119857371365406)) (node (lf 114358739894408) (lf 178126521466952) (lf 68727597867123) (lf 114358739894408)) (node (lf 32437673631771) (lf 13758980237) (lf 3473695) (lf 32437673631771)) (node (lf 1482921) (lf 1540282755446358038) (lf 3162467) (lf 1482921))) (node (node (lf 13356032135) (lf 8120639513) (lf 1612345848116297766) (lf 117660227125306)) (node (lf 14161240211) (lf 127008023109831) (lf 1117027414004367540) (lf 14161240211)) (node (lf 120407060603027) (lf 113813078204559) (lf 3309875) (lf 120407060603027)) (node (lf 7181000715) (lf 136353670561944) (lf 3342701) (lf 7181000715))) (node (node (lf 10403045515) (lf 1414162721943142426) (lf 1925227) (lf 1753174)) (node (lf 47832446984211) (lf 14027399305) (lf 139104597410012) (lf 47832446984211)) (node (lf 8117414157133615939724) (lf 63228026216531) (lf 3522881) (lf 8117414157133615939724)) (node (lf 63225878454323) (lf 1810525) (lf 3375485) (lf 63225878454323))) (node (node (lf 2080497671) (lf 139100906021037) (lf 130307833036972) (lf 2031736)) (node (lf 118208171532435) (lf 129207314800843) (lf 3449251) (lf 118208171532435)) (node (lf 2214846493) (lf 981902380739747986) (lf 3244369) (lf 2214846493)) (node (lf 1089973376620331187) (lf 1135028616763703500) (lf 1245208) (lf 1089973376620331187)))) (node (node (node (lf 1105927) (lf 1396146674501828630) (lf 1859683) (lf 136350046027806)) (node (lf 1204243) (lf 14228750536) (lf 68727597867093) (lf 1204243)) (node (lf 50031738724379) (lf 15906611405) (lf 3195173) (lf 50031738724379)) (node (lf 3691307015) (lf 14430134423) (lf 3424615) (lf 3691307015))) (node (node (lf 11342651529) (lf 101717107875993) (lf 127558852821190) (lf 1523770)) (node (lf 99516339658901) (lf 963883583378350214) (lf 1693419988130267192) (lf 99516339658901)) (node (lf 120407194820747) (lf 114363102445710) (lf 3473719) (lf 120407194820747)) (node (lf 102266125508746) (lf 12765570287955625001034) (lf 3424627) (lf 102266125508746))) (node (node (lf 13624369291) (lf 846779546229620890) (lf 130307900334283) (lf 126458467762266)) (node (lf 47832446984199) (lf 1663051) (lf 1139544861982818492) (lf 47832446984199)) (node (lf 17044242358287) (lf 12470512451469814947858) (lf 3293509) (lf 17044242358287)) (node (lf 63225610002451) (lf 6241869853) (lf 3383707) (lf 63225610002451))) (node (node (lf 9961593097067773902854) (lf 851282596235411612) (lf 64329148555315) (lf 9961593097067773902854)) (node (lf 118209782210711) (lf 981897982156300426) (lf 3383707) (lf 118209782210711)) (node (lf 270367) (lf 7852433491) (lf 3490135) (lf 270367)) (node (lf 7852171315) (lf 1135028616360984732) (lf 100066027552796) (lf 7852171315)))) (node (node (node (lf 2617434119) (lf 828762948696850582) (lf 194621209395299) (lf 117659958689846)) (node (lf 5570224147) (lf 56630687948871) (lf 13724936103172250435636) (lf 5570224147)) (node (lf 50029859659787) (lf 1695823) (lf 3326245) (lf 50029859659787)) (node (lf 127005875314855) (lf 14430150809) (lf 3342697) (lf 127005875314855))) (node (node (lf 1812062219) (lf 833265998702641304) (lf 1908841) (lf 119860592590926)) (node (lf 1237015) (lf 5436416071) (lf 16712016057) (lf 1237015)) (node (lf 8043618171440365453450) (lf 5436465225) (lf 3391803) (lf 8043618171440365453450)) (node (lf 15906349229) (lf 121510733439179) (lf 3309941) (lf 15906349229))) (node (node (lf 13758472331) (lf 8389107771) (lf 1062978719843958954) (lf 128658296356966)) (node (lf 100615582834835) (lf 12175328513094859710474) (lf 3187075) (lf 100615582834835)) (node (lf 10805829787) (lf 133605361361107) (lf 3244363) (lf 10805829787)) (node (lf 100617462112403) (lf 105181121517887267174711324) (lf 3506559) (lf 100617462112403))) (node (node (lf 13892706439) (lf 1499295) (lf 1666395641519816754) (lf 13892706439)) (node (lf 1253401) (lf 5436448843) (lf 3424537) (lf 1253401)) (node (lf 270361) (lf 16443416787) (lf 3244381) (lf 270361)) (node (lf 12416622771) (lf 778271) (lf 119857237147676) (lf 12416622771)))) (node (node (node (lf 11208351879) (lf 8120639543) (lf 16242262243) (lf 1490998)) (node (lf 10403111059) (lf 118211393167559) (lf 139104664576213) (lf 10403111059)) (node (lf 85232590957988797898440714) (lf 12322848423588720623686) (lf 3457327) (lf 85232590957988797898440714)) (node (lf 15637749897) (lf 16711852185) (lf 3539307) (lf 15637749897))) (node (node (lf 5033385995) (lf 32439015923739) (lf 136904835915977) (lf 136353267253326)) (node (lf 47830836387863) (lf 1646791) (lf 68727329235005) (lf 47830836387863)) (node (lf 85837127663781805736280076) (lf 1728595) (lf 3350935) (lf 85837127663781805736280076)) (node (lf 166029074677774) (lf 990912328639266970) (lf 3424633) (lf 166029074677774))) (node (node (lf 1171471) (lf 8389107765) (lf 200119438647372) (lf 1917034)) (node (lf 100615582834823) (lf 113813212455051) (lf 3285391) (lf 100615582834823)) (node (lf 10671546511) (lf 120410953375891) (lf 3457359) (lf 10671546511)) (node (lf 102816619585683) (lf 121510733389981) (lf 102264782405656) (lf 102816619585683))) (node (node (lf 927828394254614662) (lf 499745) (lf 134156727894194) (lf 927828394254614662)) (node (lf 10268893321) (lf 7315496973) (lf 3391773) (lf 10268893321)) (node (lf 10805813401) (lf 1745045) (lf 3440993) (lf 10805813401)) (node (lf 16443220149) (lf 6376054863) (lf 138548935098396) (lf 16443220149))))) (node (node (node (node (lf 1204359) (lf 31339772698647) (lf 193520355475488) (lf 126454441230366)) (node (lf 114359947870348) (lf 1679561) (lf 66528306159701) (lf 114359947870348)) (node (lf 50029859676187) (lf 14832771277) (lf 3490079) (lf 50029859676187)) (node (lf 1482925) (lf 1540282755446259734) (lf 3309923) (lf 1482925))) (node (node (lf 7305658333200028598407) (lf 11511308765289750364184) (lf 1612345298024710182) (lf 119859250413626)) (node (lf 14161436819) (lf 118211393151111) (lf 1135043461982617780) (lf 14161436819)) (node (lf 120407060603019) (lf 114363102478534) (lf 3326259) (lf 120407060603019)) (node (lf 1342130966965346314) (lf 1794139) (lf 3285391) (lf 1342130966965346314))) (node (node (lf 11476787339) (lf 12685107379) (lf 1630362445917470762) (lf 133055269191766)) (node (lf 30238650327047) (lf 1908937) (lf 139104597409980) (lf 30238650327047)) (node (lf 8117414155484147122316) (lf 50033618214931) (lf 3547567) (lf 8117414155484147122316)) (node (lf 63225475784723) (lf 6241869909) (lf 3391869) (lf 63225475784723))) (node (node (lf 43432789794823) (lf 139100906021021) (lf 138554371571884) (lf 2064508)) (node (lf 118209782145171) (lf 120410416439435) (lf 3482023) (lf 118209782145171)) (node (lf 2214846493) (lf 1089988771796639890) (lf 3162451) (lf 2214846493)) (node (lf 1482805) (lf 995415378645057692) (lf 136349643374616) (lf 1482805)))) (node (node (node (lf 1006706695) (lf 1396146674501730326) (lf 63229100089443) (lf 138549069316126)) (node (lf 1812111379) (lf 1630279) (lf 68727597867061) (lf 1812111379)) (node (lf 32437673615379) (lf 14832738445) (lf 3227941) (lf 32437673615379)) (node (lf 6912663591) (lf 14430036119) (lf 3457383) (lf 6912663591))) (node (node (lf 13490135177) (lf 136901614297257) (lf 127558852821158) (lf 136351925076026)) (node (lf 117108525703317) (lf 1035941177416278150) (lf 206716307144760) (lf 117108525703317)) (node (lf 120409073868947) (lf 113813011087502) (lf 3522871) (lf 120409073868947)) (node (lf 12684992683) (lf 12765570287955625000986) (lf 3506547) (lf 12684992683))) (node (node (lf 13624500363) (lf 1548349) (lf 129758144512202) (lf 1785946)) (node (lf 84023517438318590189256710) (lf 50033081294923) (lf 1139544861982818492) (lf 84023517438318590189256710)) (node (lf 10551960966121102983190) (lf 12470512453668838203410) (lf 3342661) (lf 10551960966121102983190)) (node (lf 63225878437907) (lf 8389369941) (lf 3408255) (lf 63225878437907))) (node (node (lf 10671480971) (lf 1135011022429913260) (lf 64329148424243) (lf 10671480971)) (node (lf 118209782145159) (lf 1053955576194228362) (lf 3293455) (lf 118209782145159)) (node (lf 2214830105) (lf 7852499029) (lf 3359067) (lf 2214830105)) (node (lf 7852204085) (lf 778331) (lf 102265050841116) (lf 7852204085)))) (node (node (node (lf 4764917767) (lf 1515577) (lf 133606435250403) (lf 119858981978166)) (node (lf 3422773267) (lf 47834057990151) (lf 139104933028083) (lf 3422773267)) (node (lf 50031738740763) (lf 44535523139655) (lf 3162407) (lf 50031738740763)) (node (lf 127005875298439) (lf 16711868617) (lf 3359083) (lf 127005875298439))) (node (node (lf 2885804043) (lf 1531963) (lf 66527500755017) (lf 126457662455886)) (node (lf 17044108140563) (lf 7047028807) (lf 136905574121656) (lf 17044108140563)) (node (lf 8043618172539877081226) (lf 1513254010252525640) (lf 3506491) (lf 8043618172539877081226)) (node (lf 352295) (lf 121510733373595) (lf 3342709) (lf 352295))) (node (node (lf 11611119757) (lf 33539064504349) (lf 129207784521898) (lf 1884262)) (node (lf 118207768879251) (lf 12175328519691929477130) (lf 3195139) (lf 118207768879251)) (node (lf 10805829783) (lf 120410819158163) (lf 3293515) (lf 10805829783)) (node (lf 133602945179827) (lf 139103053766869) (lf 3539327) (lf 133602945179827))) (node (node (lf 13892837519) (lf 12483739806) (lf 1666395641519685682) (lf 13892837519)) (node (lf 10330428900450345598996) (lf 6241755211) (lf 3522841) (lf 10330428900450345598996)) (node (lf 88521357631641) (lf 14295916693) (lf 3318163) (lf 88521357631641)) (node (lf 12685058227) (lf 6376087639) (lf 128653330300956) (lf 12685058227)))) (node (node (node (lf 13355835527) (lf 66524279136281) (lf 1892455) (lf 136351656640566)) (node (lf 12013723795) (lf 127007486189767) (lf 139104664576181) (lf 12013723795)) (node (lf 87421711769747) (lf 12322848423588720623630) (lf 3522863) (lf 87421711769747)) (node (lf 1400875) (lf 16711753881) (lf 3178861) (lf 1400875))) (node (node (lf 10403029131) (lf 1414163272303001642) (lf 136904835915945) (lf 138552290541646)) (node (lf 47832447000599) (lf 15638012103) (lf 1711436585663037500) (lf 47832447000599)) (node (lf 6936696433977169445004) (lf 50033618231379) (lf 3375425) (lf 6936696433977169445004)) (node (lf 1466419) (lf 120960977617050) (lf 3449251) (lf 1466419))) (node (node (lf 2080497675) (lf 8389107741) (lf 139104127639757) (lf 136355146301546)) (node (lf 118207768879239) (lf 129207314784459) (lf 3293443) (lf 118207768879239)) (node (lf 720663361889681550) (lf 133605092909203) (lf 3490127) (lf 720663361889681550)) (node (lf 133602945163411) (lf 139103053766813) (lf 113259898847256) (lf 133602945163411))) (node (node (lf 14026924173) (lf 466977) (lf 134156727763122) (lf 14026924173)) (node (lf 10268876937) (lf 14027432139) (lf 3359007) (lf 10268876937)) (node (lf 88521290514584) (lf 16443482325) (lf 3490145) (lf 88521290514584)) (node (lf 16443154581) (lf 6376054815) (lf 100066161770526) (lf 16443154581))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcaa334c2c10519 0x162a335c32f0576 0x173427f458b8b9a 0x53c337c53f0cdb) (w 0x19ce08b814e8ce3 0x151233ac3390655 0x16fc2de454589d6 0x10b22a0c5410cef)) (q (w 0xe641464679882e 0x16f42df857c8cf7 0x5b41fa840a8afb 0x19f633685788b7b) (w 0x13a42eac5d509a1 0x1a060a9867f8a0e 0x1a0e27685cb09a1 0x17342e546858b76))) (q (q (w 0x102c2e5c4d10af2 0x14ce2e685328d0f 0x6042a685770a25 0x1a142574689850a) (w 0x1a36273858e8d17 0xb941dd468f884e 0x1a4e0cd84428d23 0xcb4334c2ff0cd1)) (q (w 0xce419d828c8d2b 0x142627585088d2f 0x1a6632783cd0bf1 0x1a6e26884eb0bad) (w 0x1a7628e85a90a09 0xcb234fc2530bf1 0x45c0a846a1851e 0xcba352c16d0d47)))) (q (q (q (w 0x78400546958d2a 0x142c2e085208d4f 0x82a290c18103a2 0x2ec0a946a9843a) (w 0x7d40f146ab82d6 0x6bc0d884c68d5b 0x1ac6299853e8d5f 0x11fa334c3710cd1)) (q (w 0x17242bd46b3892e 0x13b42e246b58b8e 0x1ade116810089db 0x150c2bfc5810afd) (w 0x15762d4855c8d73 0x14aa2afc5810abd 0x13b427f44e589ca 0x13fe2e6856e89db))) (q (q (w 0x13a429b452b8af2 0x15be2e485348a6f 0x14dc2b946bb8a02 0x47c090800a8a6f) (w 0x1afe15283268d7b 0x14ba2e8c5d109a1 0xb641e0469b8d36 0xe5433d46c187b6)) (q (w 0x1b0e273851c8cf7 0x12ba294c5cd0a51 0x14a429f46c58a82 0x902364c20f0d8f) (w 0x16fc2b546cb837e 0xe1c366c5030ad7 0x1b4627285028d9f 0x134428e85a90ba5))))) (q (q (q (q (w 0x147e275851e8a3b 0x192630a821d0c91 0x171a369c3db0519 0x13a428346d58b92) (w 0x14c42e1850c89d3 0x137429145078302 0xa1226ec51103a6 0x138c28a45238a92)) (q (w 0xfc431244e38302 0x14c624b847c8a2b 0x156e2bc85cd0ab5 0x14122b8c5c90ae1) (w 0xb9c1dd46258aba 0x95412985fc8daf 0x89e28382268db3 0x502283c40f0c11))) (q (q (w 0x6d422946db87ba 0x17342cb46dd835e 0x1736154832c8b2f 0xbba2d6c5bf0b59) (w 0x1b7e1df83c30602 0x902370c3310659 0x134a358c2810d62 0xc28586e38b82)) (q (w 0x1b9e0d286e58302 0x1ba631180770c01 0x6f22d5c5c90b55 0x134c00146eb8346) (w 0xaec15844d389aa 0x179a26ac32f0656 0x18ba376c21b043a 0xfcc31d46ef8346)))) (q (q (q (w 0x184e1f986128c77 0x18d2378c3f30c79 0x14e2379c3ef07e6 0x121426044eb89d6) (w 0x1bd610d85e08a73 0x14b237bc18f084d 0x13422b44e789ce 0xb94197452d8096)) (q (w 0x11c02484568df3 0x1bf61f886328df7 0x1322358c2530d61 0x1c0624186ff849e) (w 0x1b4a381c1cb0d61 0x1c161dd86d387ae 0x83237ec3f30df9 0xefa363c2810d8e))) (q (q (w 0x16a42cd4707825e 0x82c273858e8b37 0x72c12044e7884e 0x16662e485988b1f) (w 0x132a2d4c37506cd 0x8fa384c24f08b2 0x63c105470b89d6 0x1c3e1f986368e1b)) (q (w 0x15242b3c5c10acd 0x1c4e17283c28e23 0xaba38ac29f0659 0x1c5e1c882af857a) (w 0x163238cc35b0785 0xa94197458d8b7e 0x1c76022832a8e37 0xb0438fc3790519)))))) (q (q (q (q (q (w 0xc041df4721860e 0x1c961bd828c8e47 0xefa393c2a70721 0x1cae146872986f2) (w 0x1522396c59b0891 0x152614280030dc6 0x1b8e0e081c90dc9 0xab2397c37b0989)) (q (w 0xa2c1f54731857a 0xb7c1e043e987d2 0xdfc23d43eb87b6 0x1cd61aa83bf0e67) (w 0xe4239bc2e5064d 0x13740c04739857a 0x1cee33e840689bb 0x53a391c7230785))) (q (q (w 0x1a2a39ec3ff017a 0x172c203473f890a 0x1d0e2b885ce8e83 0xf2c3a2c4d1075a) (w 0xb4c2a4474787de 0xaec2184749859e 0x13417742c38586 0xa023a5c3bf0776)) (q (w 0x1b14140474d84be 0xd1c19f85488d8b 0x174e2e984d0868f 0x53a33ec67d0815) (w 0x2f4367474f820a 0xd4417646cf8e7a 0x640184751851a 0xe4200cc08b010e)))) (q (q (q (w 0x13438e4753854a 0x173e2e784d08e3b 0x14ae1d7852b080d 0xb54270853d0ab1) (w 0x117c22742d58006 0x8323aac2db0ab3 0x19fc0a7469b8d36 0x19f633e814e8eaf)) (q (w 0x19ca3acc3350815 0x15ec203467f8cfe 0x1d761e987408eb7 0x171c3afc5c90b9d) (w 0x1d861e587408b8f 0x15b22a7c54f0509 0x13ac2eb456d8b02 0x1d323b1c4d1048a))) (q (q (w 0x14ba3a6c5830a8a 0x5d43a0452f8a8e 0xcac00f83268ecb 0xac619382b10ecf) (w 0x16d23b4c0cb029d 0xa14249854d0aee 0x10fc0ca842e8ed7 0x126c0eb847c8edb)) (q (w 0x1dc61c5842c8edf 0xa123b9c37106c9 0xaa4219454b8a96 0x10b434984328eeb) (w 0x14d63af85348d27 0x125c262475f8486 0x91608b82448eef 0x11023bcc2db0561))))) (q (q (q (q (w 0x45c1d8477b8336 0x15362a682848efb 0x11ec24081f9094d 0xa1638882848eff) (w 0x9022b9c5810ae5 0x1d3420345358a6a 0x113c02782ec8b03 0x172c204471188a2)) (q (w 0x13443a183ae8b97 0x1aae1fa86aa8e87 0x1a92339c3fb0ce5 0xfbc3b046a587ea) (w 0x1b3e1fa86ce8e9b 0x14aa33ec3f50cf9 0x137c001452b87de 0x1386270800289bf))) (q (q (w 0xa26bc4d70005 0x136c00144d989b2 0x136e28581808007 0x602285c50d0301) (w 0x14440c0450d8a1e 0x60628981808a1f 0x13f2268c5d709a1 0x16fc27a44fd8b92)) (q (w 0x13de2a384f689eb 0x1542288c5c10b09 0x170427c45138b82 0x145e2e0851689f3) (w 0x142a26bc5c309ad 0x16e426c450b8b86 0x14362dc850c89b3 0xa2a3c5b90a95)))) (q (q (q (w 0x169c28740038b4e 0x13be2bb84ee8a1f 0x15a22a5c5770aad 0x15dc26f45518aee) (w 0x15362bb854c89bf 0x1382293c53d0a4d 0xffc3b444e18a7a 0x155e0b586ce8a7b)) (q (w 0x11f22b4c2530501 0x14fa2bbc365014e 0x137c29245858d06 0x16e608282408b4f) (w 0xdcc39945bf84a6 0x11f41ba84808b83 0xc8c312815086eb 0xc9c02482f08b87))) (q (q (w 0x6d423245c9865a 0x30c27045d78992 0xd92312c1530192 0xcf423f46cf8142) (w 0x1d8615583908e67 0xa023b4c5c70981 0x19bc14045858b0a 0x1e060d884668cdf)) (q (w 0x1d223c1c44f08ae 0x168a14bc2970522 0x10e22d1c45b0a9a 0x1a822c9c50b0b26) (w 0x175c26246a180ba 0x1e0a3a4c4a10baf 0x7f4252478585ca 0x1d1616887448f0f))))))) (q (q (q (q (q (q (w 0x1e1e26287870995 0xa32142c2850699 0x11e21a6c3e107c6 0x138c2d24789881a) (w 0x1e1c1bc872e8b4b 0x116e2d0845a8e5f 0x113a3c3c4170efd 0x7bc249478b882e)) (q (w 0xc72249c4ab0962 0xd3a18ec2fb05ee 0xd3e1c18387012a 0xf562a3857507a9) (w 0x1d822bac3050105 0x138c2ca476181de 0x1ad635a84068f1b 0x49c38c478f8982))) (q (q (w 0x1e4e17583c08f23 0xafe21982bf085d 0x1c420fec1fd094d 0x1e5620b878b0602) (w 0xd9a3cbc0ab0151 0x19e23ccc3c1014a 0xb341e0479b857a 0xbbe17783c08f3b)) (q (w 0x1e7e34587010501 0xa323d0c4e30b6d 0x67c11f47a3873a 0xf741ec828c8f4b) (w 0x115c18687808f4f 0x940cc4781889e 0xa32012c42f085a 0x10b23d4c3970726)))) (q (q (q (w 0xe7c3d147ab887a 0x1e663cc83ba8f47 0xefa3d6c2550501 0x6fc10a47af824a) (w 0x128c11584b68f63 0x156616f85588f67 0x1ed62e885ad08e5 0x12023dbc2cd08a9)) (q (w 0x1b4c3bb47b986c2 0x1ef605d814e8f77 0x1efe18683030775 0x1ea23e0c3db0eed) (w 0xa323dfc35b0f7e 0x1efc3e047c3860e 0x15c04047bf8f52 0x15de2bb847a8f83))) (q (q (w 0xac619382bd0561 0x1e623e2c3710d21 0xb6c14647c785b2 0x1f2e0d881ac8f93) (w 0x1f1a3a4c7490519 0x1e9c1e047c78516 0x122c0e184748f9b 0xe0c00b829a8917)) (q (w 0x11c195429b870a 0x1f3e1748457008f 0x101a3e2c3790f89 0x32c0a9457d8afa) (w 0x1f4e0f485208fa3 0x1a4a3eac3010e3d 0x1e8424847d7858e 0x1f66174832a8f43))))) (q (q (q (q (w 0x19d23edc49908f5 0xb6c193467585b6 0x1de614387788fbb 0x1f7e143828b0741) (w 0x12c2339c0cb0ce5 0x6fc23e46858d0a 0x1dd60cb87748fc3 0x1eba3f1c1970861)) (q (w 0xdc41b447af86c2 0x1f5e3eb842c8fcb 0x90a3d5c29f0f55 0xc2414647e784a6) (w 0x10fc11784b68fd3 0x1fb61a283848fd7 0xe0a3f7c11f02bd 0x121436247f1868a))) (q (q (w 0x1fce39084c48d8b 0xeba3fac52f041d 0x105c34947f7821a 0x16061e985808d27) (w 0x115a3fcc2250c3d 0xce417847fb882e 0x96426147fd865e 0xa9c1dc832e8fff)) (q (w 0xdc434a48018e4e 0x1382401c727054e 0xa02402c10f0226 0x1302403c22304ba) (w 0x97612e828103de 0x2026088811509bd 0x202e12882210501 0x20361bd837108f5)))) (q (q (q (w 0x7dc264480f882e 0x204e01c82d49023 0x20561e080a50775 0x1b3a362c2550d89) (w 0xc0c17646cf86e2 0xb2c00c481788a2 0xa32165c08b033a 0x126c23e4819858e)) (q (w 0xa7c14641d983b2 0xca240dc6c10937 0xcb2153c2a700ea 0x1b4c1df432980ea) (w 0x207e1fa860a903b 0x94c363c21b0d8d 0x208e04f800a9043 0xf0c1e083730f85))) (q (q (w 0x11ec0fc81e28f87 0x19a419648258902 0x86c36482808cd3 0xd6c24046c984a6) (w 0x11ec0fc8480904f 0x78c240482986b6 0x2a414c35b1052 0x1bcc40f812d0256)) (q (w 0x1cae391872a9057 0x20b607580e50015 0x10b4219819b0331 0x10b61b887268337) (w 0x112a417c3ef0c9d 0x72c3634831881a 0x20d639c872a9067 0x20de0c081a109bd)))))) (q (q (q (q (q (w 0x70427588398486 0x109c27385910392 0xaac21944e7831e 0x115c3e5844e8b23) (w 0x20ee0ad881e8f97 0x177a41ec073103d 0x2a378c6f10736 0x20d41ae883f80de)) (q (w 0x18cc417881f107a 0x57441d83f107e6 0x1f0c1934633903e 0x18ca41dc28705b2) (w 0x1c3a319c81f00ee 0x103414782ab09ce 0x18ec1ad88290722 0x94c309800d0e06))) (q (q (w 0x86c10e86f089cf 0x188c2f8817309ce 0xfcc00588010c26 0x48c081827304ea) (w 0x18cc417815f025a 0x110425b44e7903e 0xe74059818503fe 0xaa400d82a10202)) (q (w 0xcbc17f87a28037 0x192437a801b065a 0x2c37e8123042e 0x1854417815f025a) (w 0x6e40f827507e2 0x72429f85331071 0x6c35882810382 0x17cc006817304a6)))) (q (q (q (w 0x139c00586150a2a 0x9cc0818123025a 0x20bc40f815f04ea 0x20c200dc63307e2) (w 0x190429f84330b2e 0x1b24129818f0502 0x207c13985150346 0xb9432182cd02e2)) (q (w 0xfc437e882f065e 0xfc437a40b38c66 0x191c127883289cf 0xefc1bb83550286) (w 0x5d419d87a7051a 0x9cc196883b0a2a 0x139c05985f30246 0x36401080230bc2))) (q (q (w 0x2d4319882f103e 0x1f0a010c3f10dfa 0x8e197832b0576 0x1852059c2e7025a) (w 0x2cc00580e90042 0xfc4417881f0dfa 0x2a010c01b0c66 0x20a059c0eb0166)) (q (w 0xde414680838592 0xefc39187210086 0x3ac415800b0786 0x8441786330166) (w 0x512021c01b103e 0x954029863f07be 0x208436385f1049e 0x18ec1ad804281d3))))) (q (q (q (q (w 0x188c0ba80e90396 0x20ac30985df04e6 0x36c07580b30016 0x6c05a802101da) (w 0x18cc1f9882f103e 0x83c0c582c28037 0x167414f852f065a 0x10641bf844b051a)) (q (w 0x86240847f081a 0x17cc12a83df0c95 0x191c0e588210d8e 0xb9432181a30042) (w 0x1c8c0ba821b059a 0x18542f083c3077e 0x27c05085150dfa 0x9cc05a80e501a6))) (q (q (w 0x6c095827502be 0xfc4417881f0c66 0x86152819a8037 0x10e00d8155103d) (w 0x1324263830d07cd 0x3a60e584768167 0x207c15dc1570035 0xdde2d584768587)) (q (w 0x1d4a23bc1cb0415 0x139e152871b0cd2 0x14561b8838b0d29 0x20d22cbc2a50861) (w 0x10c41782c30a2a 0xb0e0db823e8087 0x14fc29485330416 0x17c410d82530502)))) (q (q (q (w 0x5840bd81790bbe 0x9cc1f986230396 0xd6c31d82750c26 0x207c00d8155106a) (w 0x207c15d80430de6 0xe4400f82ae8087 0x7400f843282ab 0x7e1af841c803b)) (q (w 0x6c40f81590085 0x10e1b983668037 0x6e00d83f10c89 0x13241da87a90aed) (w 0x11f4125824708ae 0x12da0acc49708f6 0x564123c6ad1032 0x125c23e847b014e))) (q (q (w 0x115412481e282b3 0x1314263830103ee 0x20340ac424988be 0x11f423d80a70492) (w 0x60c2334159892e 0xa3416384b7046a 0x92c0ec84510f46 0x11ec0538159048e)) (q (w 0x115a0ecc80d08fa 0xab211ac4510606 0x143e7819b0716 0x78c0c381ac848f) (w 0x110412380a70496 0x78c0c282870612 0x91e05382350496 0x91c22782e30359)))))))) (q (q (q (q (q (q (q (w 0x78c3568187096e 0x29c0ec82350496 0xc820ecc47d08f6 0x14740de4247852a) (w 0xabe03586808493 0x17e215dc0cb0709 0xfc6316860b020a 0x18e432b82950645)) (q (w 0x145638584d088ab 0x15fc2d7451d84aa 0x14ce2be84ae8a53 0x10ca2bec2a9004d) (w 0x105c217459d882e 0x138c2c484128b5f 0x177e1af87168827 0x18622f0c497098d))) (q (q (w 0xb3c1a345f3881e 0xc3423242cf85a6 0x1196241873285a7 0xb4e26382d30991) (w 0xf9a0d8c1b10311 0xdfc1a683070da6 0x12dc163877a8c27 0x186609383c08c2b)) (q (w 0x9ac263463385d6 0x1c403a800a8c77 0x131c30984ca8c83 0x190e00d85ca8c27) (w 0xcc4323c01b0d0d 0x192e1e687408c93 0xec2334c04d0265 0x4a41df46ad85a2)))) (q (q (q (w 0x1b1e13484c88d63 0x111a364c3db0989 0xf2c30246f18346 0x1bd6163879a8de7) (w 0x1bf60c184430049 0x2a381c04f0359 0xb94195470b86be 0x103c34785d28e1f)) (q (w 0xa1c178866a8d1f 0x58e0b187bc8e67 0x1dee17f830908a5 0x184c26483090e49) (w 0x132a309c2c10e42 0xc46188805904da 0x1df2367c38d0d9d 0xffc15d472587f6))) (q (q (w 0x1df61fb87ec8577 0x1f421fdc3fb0d45 0xfd42ea46a387fe 0xffe1ff86248f37) (w 0x1fc202dc05b0621 0xfe43a2431187ee 0x16e187805a87ef 0xede02683b705e1)) (q (w 0x129e1ba84a708f9 0x189600280070265 0x10923a2c3c5077d 0xb9401147bd881e) (w 0x10bc15f84428f87 0x10be2358422857f 0x1c0e2288703089d 0x1f4600282e909a9))))) (q (q (q (q (w 0x198a3f6c2d10895 0x14ea3f8c667090a 0x2e4270453b8a1e 0xe4415e871e9003) (w 0x1d1619e87449033 0x130229cc5c70a71 0x1714232c3af08ca 0x171e2ea86830ae6)) (q (w 0x8ae115822f0311 0x207e025804f0e31 0x5441fd81050be9 0x20ae24b84b69043) (w 0x20be30881a30c35 0x20d2418c01b0e81 0xb1c3ea483386b6 0x20e61ad83bf0e32))) (q (q (w 0xc8a2e1c4010b85 0x83a41dc29500d6 0x5a4140483d8196 0x72410848418436) (w 0x4fc18781429087 0x3a61a280e8861f 0x74424885270b6d 0x240f1449183da)) (q (w 0x15361e7854c8a4f 0x153a142c48d0509 0x1d04422c3d1079e 0x1f8624187e0908f) (w 0x104a2a6c3d10a99 0x1732209c485091e 0x166c22345cd80ea 0x212e17288149093)))) (q (q (q (w 0x1d9a423c4e3108d 0x44c269484d85ca 0x116e286845a909f 0xfd61fa816d0b09) (w 0xd92286c3310b79 0x11921bac48106ea 0x134a232c6d50ae2 0xf343fb4851818e)) (q (w 0x12561b68494879b 0x14d23fbc4970991 0xadc21d48538396 0x213a213c425084e) (w 0x215626d884f821e 0x1452428c0c110a1 0x144420845158346 0x125423c451189b6))) (q (q (w 0x105c0ac449588ea 0x216613c847690af 0x604208848908e9 0x17c26f45878b0e) (w 0x29c0f1485b80ca 0x217e24e84c890bb 0x1192430c6f50519 0x8a232c3cb022e)) (q (w 0x218e22b86fb0096 0x119608b86cb08c9 0x1f4a365c1a3047d 0x2196121823f012e) (w 0x1102433c24f099d 0xa02220c7b3058e 0x169422e486990ca 0xb4e25182d28b4b)))))) (q (q (q (q (q (w 0x103c2e785990895 0x138c2ca842690d7 0x21be03583fa90db 0x17b2438c85b0301) (w 0x169c0e94873843a 0x136427d811c83a7 0x13ee274879a823b 0x9820e9c09703a5)) (q (w 0x1040a342618a76 0x14ee1e584c0828f 0x136a2d3c2950ded 0x19c08e48758432) (w 0x194404406780c2 0x1da61e587689013 0x176e37687f90bb5 0x15da3fcc06b02a5))) (q (q (w 0x1f242274577892e 0x1bce379860e8f93 0x21de2fc825f0ccd 0xfea43cc1bf0a69) (w 0x17543af84e90372 0x21ba43dc11704aa 0xbd41d844fb89f6 0xf242e785cb0ae2)) (q (w 0x1d40cb857c8b97 0x5122bec02901ba 0x1c09b405780ae 0x9ac02b4137800a) (w 0x2b6056810080af 0x34232fc6ef0cbd 0x9ac2f044f189e2 0x145c0c846ef88c2)))) (q (q (q (w 0xcd4202451789b6 0xde01b84de90fb 0x17ea43fc7210281 0x10fc25b487390e6) (w 0x9a40c442338466 0x17c60b985f084d3 0x22060e5834508f1 0x6ce13781b30281)) (q (w 0x3f43d180550101 0x9be1a0854881fb 0x53427085cb0a9d 0x52e02f80650296) (w 0x1ef2122c1a30489 0x66415f4341831e 0x18b40d1865c9107 0x18c41fd860e910b))) (q (q (w 0x188c0358600910f 0x222e0ba85e49113 0x17660b681750bb1 0x193a446c2950cad) (w 0x17e2447c62d10de 0x17e2448c66707a6 0x1f2a0b8c5e502e2 0x1bec3e8489385ca)) (q (w 0x221e4438652912b 0x225e31881170ca5 0x226607380ef0015 0x226e333873f0cc5) (w 0x5423ebc2a50fad 0x13a428f81bd0076 0x227602f85d509a2 0x115a44dc89b0cc9))))) (q (q (q (q (w 0xaf41d2489f8356 0x125c30a48a18722 0x228e15286948c2b 0x41e2f781070c4d) (w 0x20404382c50061 0xb1618083b68063 0xf32123c3fd048d 0xff441d43b787de)) (q (w 0xff61f98758879b 0x1192157c401055d 0xfbc325440187de 0xfce1f9887c88cb) (w 0x1da21fcc3f90d59 0x5cc2c043ef87de 0x3ee07d80fc8b03 0xbba07ec16708c9))) (q (q (w 0x1b7c1b383730516 0xbbe1ad83ba82cf 0x6421b9c2590b71 0x142c29085190002) (w 0x91412181bd03d6 0x14142b786c30346 0x21bc000c1170a02 0x5d42ee450b80d6)) (q (w 0x5b413a860a8b73 0x12ac21b88470c97 0x88c33386570fe2 0x1ab634185bb1136) (w 0x1ad61e586b50a75 0xbac3acc1270f99 0x219400582b3110a 0x17e432787af108e)))) (q (q (q (w 0x1d344038281078a 0x95423487410eba 0x134427586830a7e 0x199c100864b0c5a) (w 0x1332159c6ad04e2 0x1c43ec46ad88b2 0x2ac0be81008ed3 0x15c13481428fe3)) (q (w 0x2ac016802f069a 0x7ac04986e4805b 0x197444282450486 0x18b408b84d109d6) (w 0x15c286876880af 0x1a94122c63900ca 0x18b4327888f0cfe 0x13a434185790066))) (q (q (w 0x108419142698baa 0x18e4225806b037a 0xbac173865d110a 0x6e43af4421859a) (w 0x14362fc815104a6 0x10841e083df07e2 0x166413a860b04d2 0x173c274855f0a3e)) (q (w 0xacc31685d509a2 0x912134c65704e2 0x182c3ab8151111e 0x40c019864f04ea) (w 0x175427486830af2 0x49c286860a848b 0x17542748245025a 0x9c413481030c5a))))))) (q (q (q (q (q (q (w 0x124c15a842e848b 0x52c21b86870956 0xb5439283b3078e 0x172c02b85b5088a) (w 0x45c032805f10b6 0x182c447867f0d4a 0x234316864f04ea 0x15cc27486830b76)) (q (w 0x15e2e8858d0baa 0x1cdc32e888510d5 0xe0c1e6828f0c72 0xd741b086450cc6) (w 0xf041df82cd067a 0x1a1c3a08331078a 0x182c2ea856d0abe 0x2c25c805704ea))) (q (q (w 0x4ac08f869880af 0x11ac1c180d08297 0x12ac2498423044a 0xa0c21b82b50d0a) (w 0x16d42b184f3066e 0x17c42d84d30006 0x1d5c0a8806b00ca 0x163417d814b0c16)) (q (w 0x1d042dd84e90ada 0x1a0c2ea85d10d0e 0x2c02b8103011a 0xacc25c8201048a) (w 0x15e325865704e2 0x4fa068c35308fd 0x5b42f5413f82fa 0x5b4301424582e6)))) (q (q (q (w 0xa0e1ef83be84d3 0xde0c08011006d 0x1ee202bc0570cc9 0x9440e842b383be) (w 0x11e027804685ab 0x1086341853f0f3d 0x13520fcc1f91021 0x1202211c04d008a)) (q (w 0x168a217c0a3014a 0x494005446b87e6 0x17041f24493824e 0x9be1a4826e89ab) (w 0x10062b782550801 0x106a286c0e71065 0xb9437c87cb0552 0xda43934563800a))) (q (q (w 0x1b2a1b4c007085a 0x127406845a38db2 0x77c1af848081a3 0x170617083ba8b6b) (w 0x172e14583030f31 0x1d2a343c0790fb1 0x63c35445c18b82 0xa2c1aa874a8d4b)) (q (w 0x187435286568e4b 0x1da609687928e97 0x1be23c9c2730c59 0xc2422747998552) (w 0x1ee600d86828f3f 0x1e823ecc16d0c09 0x95412e853b06da 0x160c2a282d1075a))))) (q (q (q (q (w 0x15ec36a857909fe 0x182a27fc01b080e 0x21e42e3453b82da 0x2ec338457b8036) (w 0xf922e3c01b1082 0x922338c2870512 0x1352124c01b031e 0x13563ca8417061a)) (q (w 0x1e5612087e10981 0x68c33284130895 0x1b54260865d05a2 0x107c2e782550b32) (w 0x13541e286390036 0x222c27f44138c9e 0x18e4327865d08d2 0x135420984a90736))) (q (q (w 0xfdc32e4413878a 0x1bc039800a89ff 0x1f643ca810302be 0x1d042b786d502c2) (w 0x18e427f82550b9e 0x1dfc19e86cf06be 0x1c2a27fc01b0832 0x57c0aa806f00e6)) (q (w 0x9541e2857b0206 0x1d6a0aac17701b6 0x55430182690802 0x114a0aac01b078a) (w 0x11ac2614401835a 0xfbc36a857f091a 0x6c22285cf0baa 0x5541e2866504aa)))) (q (q (q (w 0x193c1bc83a505e6 0x19c41f483c509fe 0x556209837907ca 0x1d321d2c7650bc5) (w 0xe940aa839b1116 0x6c0aa839b078a 0x6c2ec874082ab 0x5560aa8666874b)) (q (w 0x17d21f7c22309b5 0x5cc2fc441382e6 0xf1400d874108d7 0x6c445874089ff) (w 0x13fc1f183c50cf6 0x222c203415582aa 0x6c2c244ff8036 0x161600d873a8af7))) (q (q (w 0xa122f1c3c51061 0x26433d868b05e6 0x15c42bc83f907e6 0x8742e7868307ee) (w 0x183c304860d0bfe 0x6c2ec838102da 0xfce1fb862a850b 0x54406080c70239)) (q (w 0x1f64035889d055e 0x175427482730c0a 0x6c3138139031e 0x9a6134883087ef) (w 0x9cc13482850e81 0x5543168469078a 0x55431682710036 0xc8c168865c84d3)))))) (q (q (q (q (q (w 0x9cc1d242858036 0x18b41d2c39b078a 0x9a6327815504d2 0x195a1fcc1550c59) (w 0x340e945f58e1a 0xeb41d7800b007a 0x7b423f833d06be 0x17d400d84690906)) (q (w 0x92c332821d0d16 0xf1430e84530356 0x174427285cf0ae2 0xf9418683010036) (w 0x13541fc815506f2 0x92e1fc827104d2 0xde632b818f0c39 0x92e1fc83a50495))) (q (q (w 0xfa426a83f70c99 0x185c0aa863504d2 0x55431382710496 0x6c2e841558496) (w 0x9cc12285e28497 0xe642ec426987f2 0xfe4139834d074b 0x5560aa82690bc6)) (q (w 0x14ca134c01b0e85 0x6c0a743af8036 0x54e00d8152829f 0x102a1c1c01b0705) (w 0x6c20343e58036 0x54600d815087d3 0xeb21d8c01b0761 0x6c20443ad8036)))) (q (q (q (w 0xfe600d840487ef 0xe221c3c01b070d 0x6c1c243898036 0xece00d83b2870b) (w 0xc8218fc01b063d 0x6c19143218036 0x101600d86808647 0x1d3a203c01b0e7d)) (q (w 0x6c34d44098036 0x135600d868a8817 0x173a268c01b09a1 0x6c2ea45338036) (w 0x174600d85d28b9f 0xd3a2e9c01b0ec5 0x6c3ab434f8036 0xc7600d831c8bab))) (q (q (w 0x115214dc01b0535 0x6c28e44558036 0x17d600d868e8a3b 0x58a302c01b0f69) (w 0x6c41041638036 0x14e600d85388c1b 0x145229ac01b0a69 0x6c43545158036)) (q (w 0x160600d85808c2f 0x21ea338c01b0ebd 0x6c42946818036 0x1a2e00d889a8d07) (w 0x1d72342c01b0d09 0x6c02b468f8036 0x1a6e00d86b480af 0x19fa35ac01b0f1d))))) (q (q (q (q (w 0x6c3fc467f8036 0x6e00d84208d9f 0xe22210c56d070d 0xce43d446cd8d9a) (w 0xf241fb470b8d7e 0x4140a8470d8666 0xdac04c85488e77 0xdae1ae87528133)) (q (w 0x53a2a4c55b07ed 0x23e05b80f7011e 0xfe42adc7b90af1 0x13423a0c3310e7f) (w 0x1b5429947438a12 0x50407f808a8e9f 0x4840a0408b80b2 0x61422140ff80a6))) (q (q (w 0x1d5e0d185d28887 0x1cda232c17308c9 0x9a23adc2c1057a 0x15b4188475d868a) (w 0x1d8e1a283b28ebf 0x5423b2c30105d9 0x18b22b0c5610a12 0x9d430e478f8396)) (q (w 0x15862b0831e8f2b 0x207416681030b85 0xc043b347a18776 0x132636984c88f6b) (w 0x171a3f0c3c507ed 0x72c20545c782d2 0x20460b4873c8ff3 0x173a1c4c56d0711)))) (q (q (q (w 0xddc29948218ada 0x20ee2ae85d086ef 0x1ada396c72d0ba1 0xfa2015c02b01ba) (w 0x1fc43f46b78796 0x506055814080ff 0x50a423c3c507d1 0x166c2e848538bc6)) (q (w 0xcb416c849a90cb 0x137224dc6970656 0x61c16944dd83d6 0x109e101842685a7) (w 0x1cb2435c0770659 0x1d0c0a8472d85a2 0x1d3e3a784c290df 0x173a43cc3d30c85))) (q (q (w 0x21f614a887b8842 0x3dc00781f10dc9 0x3e0a980f9011e 0x1f52047c2550e9d) (w 0x3e6195832d057a 0xefa0f8c40f0cad 0x15a2334c3bb0cd2 0x9940c4416582ca)) (q (w 0x8b40c4426384c6 0x3c140422d8452 0x996432844a801f 0x18b23a7c21d0c5d) (w 0x174a432c64f022e 0x1aec1b9487f8396 0x132c0d7845086e7 0xfee3a183fa835f))))))))) (q (q (q (q (q (q (q (q (w 0x15d235dc2e510c5 0xb94335457585fe 0x404164871e8e87 0x1c5634b87148593) (w 0xe1238fc06b0645 0x92c2b588310e8a 0x1ea43d180f28e8b 0x45c000815081e7)) (q (w 0x218e051800a8003 0xcb2211c0050845 0x102217fc32f05fe 0xcf41c1437386e6) (w 0xd7c07383908813 0xf6c3e3488f854a 0xa2425084c88f8f 0x214014817e8993))) (q (q (w 0xa0c122489b810e 0x229624b847a913b 0x172a07fc17901fd 0x1b5c2e045cb861a) (w 0x1b5e143867a8b83 0x22a144c2890e29 0x12a402b408b82fa 0x1a2e254868a8e2b)) (q (w 0x47608e80350d45 0xcaa453c21d0bfd 0x6223f4c66b0fd2 0x119c38841f983f2) (w 0x6ce0d981429153 0x6b2455c21f09a9 0x41c0a841ad8a4e 0x78424041078c1a)))) (q (q (q (w 0x7a40e941e186be 0x5840a2824483a7 0x18363a786108a4f 0x1d3e30e821d0cc9) (w 0x6d63fb81b50eed 0x18e2456c21d0f59 0x22c630588af80d6 0x18c2459c0d70151)) (q (w 0x97e36c85ef04be 0xe0a24fc49f0d8d 0x10c1e148b5852a 0x6c422b40438782) (w 0xb9c3ac41b1889e 0x1d66446863888af 0x21123c8c2eb0f21 0x22361f483e5066a))) (q (q (w 0x163a3bec8210ef9 0x68c33845378a6e 0x163c38080e89043 0xa02074c5ab0ade) (w 0x5b4340458f8e9e 0x22de38c81548e03 0x9222efc0070bbd 0x210a45cc1a100c6)) (q (w 0x11840d740c5818a 0x210e20b842e835f 0x186a42fc3e110bd 0x1d6c14645f38be6) (w 0x146c0d3461b8f8a 0x218640788608eb7 0x57a39fc3cb0e7d 0x51206cc07301b2))))) (q (q (q (q (w 0x2402980b103f6 0xd1408b83b28163 0x1d4045889a828b 0x1d9c16c8305026e) (w 0x4de19c827104ea 0x1e8a0fdc2db0f95 0xc1c3da4137826e 0x204209bc1370f46)) (q (w 0x9d426d860b109e 0x15142f2862d1016 0x342e784d109d2 0xc1628e866685b3) (w 0x19123dac2710c59 0xb66138813705b2 0x1cf244dc2750bb1 0x1cf62f4860f112e))) (q (q (w 0x1d445dc0ef1005 0x4dc44d42d985b2 0x15d4153413785b2 0xa403a867b0d2e) (w 0xa9e06e842d02c2 0xe82056c2290159 0xac01380af0542 0x2b43e081890326)) (q (w 0xa41538275048a 0x37409b816100ea 0xae36e8400804f 0x226a056c0ef0e4d) (w 0x11c0284027804e 0x1c438e82dd00aa 0x484037815e808f 0x2be03b84e680a3)))) (q (q (q (w 0x1d4a06ec2ff0519 0x1e4005835f01ca 0x1420c9c8a300f6 0xa9406e405182f2) (w 0x10a404f839081bb 0x8a6259847b08fe 0x224a153c80b10a9 0xcd42a742d98d76)) (q (w 0x1c344188647078e 0xeca16ec5cf0afe 0x15cc08885d5012a 0x178c1e041118b9e) (w 0xf142a4831e8803 0x10a61e183bf059a 0xb342bc87e10775 0x40c0a885610cda))) (q (q (w 0xf1400d44298852 0x15ec11d840a885b 0xd0c23c45498baa 0x16842698547038e) (w 0x4c22e85a50b3e 0x1ef40de82b70072 0x174434684d10a3e 0x99417c85330b56)) (q (w 0x4740a741c7881e 0xd0e2ce8662823b 0x148a22ec27d0ce1 0x2c2291c3c70792) (w 0x2c609080ff06fa 0x2c60588721010d 0x3fe0d0811908b9 0x4861e4833307f1)))))) (q (q (q (q (q (w 0x148c1d6831707f1 0xe0c00b829109a6 0x15e42b68573070a 0x3fe3dc85cf01fe) (w 0xce619c8059010d 0x1a5c146829d10d5 0x5660ac866286fb 0xb0e0e582c308ed)) (q (w 0x198a1fcc3dd0f51 0x2fc30e445d904e 0x120433140bf8bca 0xeb61a283ac8903) (w 0x12022b0c6e3047d 0x11c619e840d08e2 0x198a074c3c501d1 0x5543bb45758d66))) (q (q (w 0x167e29784d08b3b 0x21ba2d0c5df0cc5 0x1a0431145df80d6 0x18d62ef863f0c6a) (w 0xd1e19a8119068d 0x198a14bc297063d 0x75c331435b86b6 0x76e0ed866283af)) (q (w 0x198a23ec47d0cc5 0x11fc331447b88f6 0x105e20b866288ff 0x198a252c4690949) (w 0x11a420e46a78d4e 0x125e24b8662883b 0x198a24ec49d0cc5 0xd54331435386a6)))) (q (q (q (w 0xd661ac866286ab 0xd9a1b1c46906c5 0xd84331436788d2 0xd7e1af866286c3) (w 0x198a0f2c46903c9 0x77c33144998932 0x1ace38c866283bf 0x106a2d4c4690b51)) (q (w 0x1cd4331441b88d2 0x1c363bf86628d77 0x198a38cc7770cc5 0x19e4331471d8f0e) (w 0x1cd63c586628cf3 0x1cba3bbc7bf0cc5 0x1a4c331472f88d2 0x1dfe40686628d27))) (q (q (w 0x198a3c3c80f0cc5 0x20a4331478b8f5e 0x7660ec86628f5f 0x198a37ac6f50cc5) (w 0x129c33145318a62 0x17862f08662894f 0x198a3dec82b0cc5 0x207c33147bf904a)) (q (w 0x1eee3dd86628fc3 0x198a406c8390cc5 0x1fdc331480f9066 0x1dbe3b786628fef) (w 0x198a1bac3750cc5 0x1fec331481f90ae 0x1a2e234868a8ff7 0x198a30ac6150cc5))))) (q (q (q (q (w 0xacc33145b58b6a 0x34606886628567 0xda22e5c4690b95 0x11a42b1436988d2) (w 0x143628686628ac7 0x198a217c42f0cc5 0x1c94331415582aa 0xbbe17786628e4b)) (q (w 0x59a377c6ef0cc5 0x15dc331416788d2 0x209645286628aef 0x1f1a2d7c5af0cc5) (w 0x11a43f247c788d2 0x209e44786628fcb 0x10a3edc7db0cc5 0x6d4331404388d2))) (q (q (w 0x11a645b8662836b 0x198a24fc49f0cc5 0x78433147918f22 0x20a642f866283c3) (w 0x198a415c8430cc5 0x64c331483390c2 0x8a611486628327 0x18b22cec59d0cc5)) (q (w 0x5f436d46638d3e 0x1b6e10d857a8d3f 0x21220a3c04b028d 0xdda41cc5d1081e) (w 0x13ac0e286cb03e6 0x614220484389a2 0x1b8602e86e08883 0x1874424c21b0ff1)))) (q (q (q (w 0x72c3ab48578bca 0x11fc24184d490bf 0x54401c876290c3 0xad429184d3022a) (w 0x30c06486471062 0x173c2b984e90efa 0x1af40a0800a8ec7 0x21ae051847e8283)) (q (w 0xbba437c1bf08fd 0x15e4423488f85be 0x226e0b985ee908f 0x1a0a451c0cb0ba9) (w 0x109c24a48a584a6 0x143c27185b30b2a 0x63c43644278432 0x16ce1cd86448a1f))) (q (q (w 0xa0245bc3c50c85 0x12b610e84ad0a82 0x203a161c27d0585 0x1ebc22e842f013e) (w 0x1ebe241886e8a83 0xa6a437c0070335 0xae41ea429b868a 0x22fe0fb81e4917b)) (q (w 0x18743318537076d 0x102a1dbc62d0bf2 0x8741404537817e 0xe261c485ce9183) (w 0x1a0c3ae84bd06ed 0xfa2461c1cb068a 0xda235cc8c10d72 0x15ac1c2436981de))))))) (q (q (q (q (q (q (w 0x5a420248c58496 0x2d4462864482d3 0xe221c6c38d067a 0xe5434a48c5851e) (w 0x95c26d438f871e 0x42c084851509a6 0x4260c6885f0396 0xb3c18b80cd070d)) (q (w 0x100c19a82690762 0x42e2e785730ada 0x50a12bc2970641 0xc8a134c7a7024a) (w 0x126414642979076 0xc5e03585c2859f 0xc8616f8751077d 0x762201c7210d7d))) (q (q (w 0xd643ed41d98966 0x6140eb802486b3 0x6540f14499882e 0x105c2d784990362) (w 0x1266398819a832b 0x456030811502a1 0x13322e1c0b71001 0x53a1bdc37b07c2)) (q (w 0x1e7c42643e18cde 0x1ca2266c78505ca 0xd7441a466f86a2 0x1ca61a8828c8d2b) (w 0x4ce1e088150265 0x74a398c2e50d65 0x1a8c108883d006a 0x74e284852f0a7a)))) (q (q (q (w 0x15da136c34d04d9 0x14dc30e47518efe 0xf241e3876a8a6f 0x84073836a8793) (w 0x5bc2b4436b800e 0x105c2ac883282df 0x65c0ec86928ab3 0xaac37a86790686)) (q (w 0xa1c37e41d9882e 0x2c0f085b50e06 0x1cd416d82e30b3a 0x105c2ac883308be) (w 0x1dfc38e42e383b2 0x15a620b835f0687 0x187433288ad0c59 0x110c0ca459d8cce))) (q (q (w 0x614441444383c6 0xa1c1818443094e 0x7642b484171066 0x105c0058303113e) (w 0x110e0ec85691066 0x6240ca819d0109 0x21620b86fb094e 0x1ac0de869d020d)) (q (w 0x7fc29381470c72 0xafc23e818b03fa 0x182c042818503ae 0x104234844304ea) (w 0x6ac39a83090f9e 0x2c025804f0352 0x67c14581d90ad2 0x10620b8833046a))))) (q (q (q (q (w 0x105c3b6876f0311 0x66c1c587be809f 0x240d481ab009e 0x105c419823503b2) (w 0x6b2027c2e30082 0x16bc0ed81990306 0x7842da82290902 0x104027800b06be)) (q (w 0x105c419823503b2 0x218c22e404185c6 0x8d402087e1101e 0x10620b81d91066) (w 0x13e3dc853f0b1d 0x216034806309a5 0x41e2ef803b10a1 0x41c0a3c2730c15))) (q (q (w 0x2140de82390c5a 0x82c04981eb09b6 0x18741bc874f041e 0x1b0c12584e50c72) (w 0x1e4a083c04f0ba2 0x9cc33141858472 0x193c21683b0832b 0x9cc0af859d0246)) (q (w 0xe401a819502f2 0x614124801109a6 0x14cc2b8865700ee 0x2d404987b90a7e) (w 0x136c1bc874f041e 0x92c272874b03d6 0x616332861d009e 0x216c0de803b02a1)))) (q (q (q (w 0x6040c2860b10a2 0x83c04981eb09b6 0x139436184e90e96 0x92c2e885cf009e) (w 0x1d3c332861d06f2 0x2c3ee801e830b 0x19ec03880750d2e 0x179427382a506e2)) (q (w 0x2ec32287530fae 0x187420286a3016a 0x136a00fc5cf09d2 0x83c105885103d6) (w 0x139400f81bb00be 0x1d3c30e824b009e 0x5e43f7401f830a 0x65627182dc80eb))) (q (q (w 0x134403281bb03a5 0x53a0ccc0cb080a 0x1df20cec1531012 0x10dc25541a98196) (w 0x45442885228357 0x191c41884e9066a 0x1b440a741ad8b9e 0xc1c02341d3841a)) (q (w 0x10120ebc15507ce 0x182c458816d035a 0x193c13983150c3a 0x54427684c283b7) (w 0x199c305824510ee 0x97417e845a83c3 0x13f443b81e1027a 0x17e433385010daa)))))) (q (q (q (q (q (w 0x182c0a8866d0a7e 0x4bc098800a827b 0x7f6331857a83c3 0x19c427481b90e75) (w 0x17e4316860b0b9e 0x40c0ffc2450cc6 0x494095812f0453 0x71401b873a825f)) (q (w 0x175429a867109d2 0x17e4316860b0b9e 0x1c3a01bc2450cc6 0x106430d8691060e) (w 0x28c04e845d0b42 0x228c322409d814a 0x151427588688147 0x87c0b583ae838b))) (q (q (w 0xa341e283970cca 0x179423f848306fe 0x39406b809f0c16 0x4bc1df8723101e) (w 0x2fc3a2421f86c2 0x187410f8645025e 0xd8409787230f46 0x9763d1888a846b)) (q (w 0x8d41b0812f0e46 0xa961418666846b 0x5b435c866304aa 0x4bc1df83c50c16) (w 0xafe332862d06c2 0x167435c82830cc5 0xfa42c185450c3a 0x4bc1df83c50cca)))) (q (q (q (w 0xa0c235823506c2 0x115216ec361025e 0x1b7c20b85d10aba 0x57c02e80770e1a) (w 0x11ac1ec888b01a6 0xb341df800902c2 0x15ec09783610786 0x1d3c16e866704aa)) (q (w 0x191415f82010c5a 0x87e30e8235043e 0xd8409785e3077d 0x87e10f864b046b) (w 0x8d415fc16d028d 0xc64323421f843e 0x2f411ac40510f6 0x2f60b686450bca))) (q (q (w 0xb2429c82310cc9 0x6cc12a83c507ba 0x17e4141817d0cce 0x182c299856f0b7e) (w 0x208c04d81bf025e 0x18b405380070012 0x75613a81d5043e 0x5840be83730bf1)) (q (w 0x17e412283728593 0xb24080802f04d2 0x24411809b037e 0x402134c60b000e) (w 0x5841228667005a 0x182c06586cf04d2 0x24411809b025e 0xbc395402d800e))))) (q (q (q (q (w 0x4bc016817b0202 0x1c00488230136 0x173c2748639014e 0x187445f81e503ea) (w 0x191410f862d03aa 0xefc1e284fe805b 0x29c09787b90af2 0x208c41a402d805a)) (q (w 0xb409788348137 0x29c00380091046 0x195c4428616805b 0x198a080c7130cba) (w 0x221428a851d054a 0x199a0eac65d0c5a 0x6fc0ea41e584aa 0x29c097802d0e26))) (q (q (w 0xde1f88036805b 0x32c35181bb0421 0x13a40a3824b09ca 0x206432241d58b9e) (w 0x208c0df82bf03aa 0x1c8c38380070012 0x29c01681dd0c3a 0x32c202402d825e)) (q (w 0x75630588b1014f 0x14ec1fb86e10d45 0xf14305857f09d2 0x182c065842083bb) (w 0x7720fac6450c3a 0x191438381f5051e 0xcf415d41dd8c3a 0x1874305856d03ba)))) (q (q (q (w 0xcc41fb41dd8c8a 0x77613981dc83eb 0x9a614f833b0e6d 0x114c12c84eb0f49) (w 0x17e42e586670b62 0x1f3414686d308f2 0x244498269081a 0xd5c19e821f0c5a)) (q (w 0x199a134c12f076a 0xf41ef84490976 0x63408486e50bf2 0x210c361859b0dd6) (w 0x217c28a85d106ee 0x174134865d110a 0x23419e83b50046 0x87c31681cb025e))) (q (q (w 0x1c4c20e886e8213 0x4bc1e18325043e 0x62c37587b4854b 0x17419282a50866) (w 0x1b0c20e865d0786 0x87c09787130ba2 0x168c23684c0854b 0xf5c1ec866704be)) (q (w 0x15bc24d862d078a 0x1ee429982650b8a 0xb341df82a5110a 0x9c410f865d0786) (w 0x40215dc12f0e26 0x9c415d821f025e 0x40609783c3059a 0xaee40e87a70db1)))))))) (q (q (q (q (q (q (q (w 0xaec14f87410659 0x4bc1df83c5054a 0x133c33342a58c5a 0xb3422484590976) (w 0x4241bb83c10906 0x93c2cd82a5067a 0x221428a836b0ba2 0x72c097865d083a)) (q (w 0x9a2084c21f0c5a 0x212c17287130806 0x18b40e5812f0212 0x1a841c44109843e) (w 0x14ec19e80cb080a 0xd5c34b82730c16 0x9c430e835d0c8a 0x544064884e84d3))) (q (q (w 0x18b4305816d02a6 0x1baa0a9c5cf09d2 0xa962e886c310e2 0xa940dd815309b5) (w 0x191404682750c16 0xcf432e884306ba 0x54e10f82690c5a 0x72c08481f108f1)) (q (w 0x14cc2d581530c3a 0x9a4316833d0cba 0xfc409e4109843e 0xa7c3e6824502a7) (w 0x1dc20d83c51036 0x224c425873700ba 0x42422282e50f86 0x241ab82690d2e)))) (q (q (q (w 0x404084c21f025e 0x42414183048203 0x72c28a8663025e 0x87c44281010c3a) (w 0x4bc08487130cba 0x9c40ee41018c5a 0x182a0eec5cf0202 0x187412782731082)) (q (w 0x19ec2f287b90a7e 0x4bc080872304e2 0x9320f8c1dd0212 0x9940cf81f10136) (w 0x7740108657081e 0x40413883c3059a 0x424389865d083a 0x87c0978009000e))) (q (q (w 0x26c29d81d48137 0x191413982710c3a 0x14ec05a82ae8203 0x182c080835d106a) (w 0x26c31c812f04e6 0x426207865c8203 0x2f630580bd0c71 0x26c31c816d0469)) (q (w 0x75630586450196 0xbc3f887c10459 0x24003807d02fa 0x16434f407d81aa) (w 0x2a41ab807d051a 0x187406a80370156 0x4bc04680bd03aa 0xb410f81010136))))) (q (q (q (q (w 0x2444c883480fb 0x26e03e835d025e 0x182c2f280bb10ad 0x2ac01b41d58c3a) (w 0x23404d81d51166 0x87c080862d025e 0xb603e835d005a 0x50a01bc27f0585)) (q (w 0x2ac0bb866707be 0x15ec0fe87ad049e 0x40431687b90a7e 0x84203ec12f005a) (w 0x6840db84df019a 0x15bc0c08279047e 0x86412584e50a66 0x1f43a785b30137))) (q (q (w 0x23410081cb006e 0x1394299856f0c5a 0x1e5410f81010496 0x9d4016407d805a) (w 0x2fc34a8644805b 0x1f40168857016a 0x87c080862d025e 0x1f63fc861c805b)) (q (w 0x4062fc810d076d 0x402086c23702ee 0xc3c3d14101846e 0xd8c05580a9117e) (w 0x1d3c0868101073a 0xd14069823700fa 0x1e4c016864f0c8a 0x1a640b983e880fb)))) (q (q (q (w 0x1262054c02d0bf2 0x21f432b4101882e 0x10340cd410d8c72 0x221414287ed051e) (w 0x166c08681010cba 0x18e42e785d10abe 0x5dc0af805d00ee 0x193c00382730152)) (q (w 0x1f432280d3005a 0x1dc0af407d8ab6 0x436069810182f6 0x26a097c6991061) (w 0xd1c085409b840a 0x3fc19f82570242 0x3fe2e7855f019a 0x3fc140824f10a5))) (q (q (w 0x17405480ab0136 0x5ec139815f0c5a 0x18e43dc853f0af2 0xb4327808d021a) (w 0x1f430e864501a6 0x20c41e2808a80fb 0x4bc055867b00fe 0x1fc045409b805a)) (q (w 0x11ac0aa80ab0cf6 0x15bc272809b006e 0x57c31685330496 0x34c016817b04e6) (w 0x34c080807d0c3a 0x20c40a5807d84ea 0x1f603e811f08d6 0x1e2203fc0e50081)))))) (q (q (q (q (q (w 0x1d42fc408b867a 0x14fc10d807702de 0x179413a861d0f72 0xde4107407580fa) (w 0x5ba04dc2010436 0xb3c33240a98436 0x105c25787330672 0x11fc24085f90906)) (q (w 0x57442b821b0152 0x16ec29781570136 0x18743dc84d10a7e 0x2d407180a1013e) (w 0x1f42f2800900ea 0x202c0ca4075805a 0x17943dc853f1116 0x18e4016864f00fa))) (q (q (w 0x171a03ac79300ea 0x9543da407d849e 0xfec0dc86708137 0xb4138862d0c9e) (w 0x27e03a860b02da 0x10431c850b0cb9 0x804016864f104e 0x107c03a860b02da)) (q (w 0x14c421587bc8153 0x199a071c61501a7 0x9c431680e30e02 0xb43278231042a) (w 0x3540ef80750c16 0x26e04d866681ff 0x184c15e86f50b91 0x177c31c83a10fbe)))) (q (q (q (w 0x5b441480570152 0x26c06a80750c16 0x93c00382710c5a 0x15e01680ff013e) (w 0x27c02b82710cc5 0x13ac248824080af 0x1a6c295858306da 0x199c04d83cb0d6e)) (q (w 0x12a4138862d0aea 0x804016864f011a 0x1d4305816d03be 0x1d34333409b86be) (w 0x39c04d88a101a2 0x77c016864f06be 0x15c03a860b02da 0x12c415b83c88137))) (q (q (w 0x199411284af0aae 0x1adc1f485030cee 0x1914408866d0af2 0x38c10a409f82da) (w 0x15d40da80a10456 0x9c4316880b013e 0xfa435b83c50cce 0x2044336853f0af2)) (q (w 0x15c2f2809b0c8a 0xb432781df02da 0x28a02bc0750c16 0x182c02b861d02da) (w 0xae41e4409b80ea 0x12c41f486b703da 0x19b433b8579095e 0x53c33e81d30a06))))) (q (q (q (q (w 0x7cc120862c813f 0x11fc1e481bf0d4e 0x12c41f284830572 0x15bc33b8579095e) (w 0x1c28085030cda 0x199404d835f0012 0x286016864f0796 0x21442b28115066d)) (q (w 0x2a61e385230a8e 0x2a4068c2b90d09 0x156c179864f07ca 0x2ec2f2867b0142) (w 0xb43278665013e 0x15c30e80750c16 0x15c418874f0136 0x27e03a860b02da))) (q (q (w 0xf14333807d0fed 0x19b42bc83e90d6e 0x1f60b580bb029e 0x1f4050c39b0bc9) (w 0x15c30e809b013e 0x1d4305802d0c9e 0x15dc206850e80af 0x8642f2839b073a)) (q (w 0x9c432b861d0436 0xa0410b84b7087e 0x160c2bc85450b16 0x99c131869907d2) (w 0x1f624b84a9049e 0x199c03e85e30fed 0x134203ec74d074e 0x26e30e83790fea)))) (q (q (q (w 0x53a04fc1e1101d 0x13dc00786ab006a 0x1bb42c185450a12 0x1ea430e85e507d2) (w 0x2d407780df078a 0xd6c40783bf0e46 0x4ec1f4400f82da 0x19b427a857901ee)) (q (w 0x2ec2e381630a06 0x1e82054c16d0436 0xa3c33383db1162 0x1c9c1c885810c72) (w 0xe6c06f867b0e9e 0x17e405485e50dae 0x5b400781030252 0xd6c138861d0292))) (q (q (w 0x19ec078400f828e 0x27c391827104e6 0xb41ad800f03c2 0x3c13881da801f) (w 0x7c305409f8c72 0x1d4c1a981930153 0x1f404f8271030a 0x1f615f800f0c9e)) (q (w 0x26c10d80a10e9d 0x9c430e807d016a 0x182c15f801e813f 0x9c403e839b01b6) (w 0x22ac259866481c7 0x11fc0c584830b2e 0x102c27281bf041e 0x38c2f2821b0496))))))) (q (q (q (q (q (q (w 0x187403e838d016a 0x102a04fc09f04e2 0x76a071c4d50f5e 0x3e04f8639001e) (w 0x179430588b102d1 0x27c00780e101da 0xe0a007c07d016a 0xcf4173832f051e)) (q (w 0x92c2b580450c8a 0x1c4011407d86b6 0x1c84195402385ce 0x49c022807d0cd2) (w 0x2413882750046 0x4b4114407185ce 0xb04193407d8046 0xb9c22b829d013f))) (q (q (w 0x1c417380090086 0x1c6138807d024e 0x1f61aa87210b81 0x38606586cd0a79) (w 0xb9c22987c50fd1 0x3b601180450096 0x3c62f588790c1d 0x3b420c85410845)) (q (w 0x3de03880230262 0x20bc2f687e70c21 0x134427581270206 0x3b403880230262) (w 0x42e42f862c81ff 0x42c31588a50bed 0x49c08180f701fe 0x3b6011813101da)))) (q (q (q (w 0x84207bc1270489 0x4b407b40ff839a 0x4b430540f78046 0x126c076410b8046) (w 0xcac03e8023008a 0x12c17387fb008a 0x19c203ec0ed0046 0x38441786110dfe)) (q (w 0x1c14369833d0b52 0xa3c33581030012 0x191408580f7065e 0x11417380ed0e36) (w 0x8c098807d00e2 0x188412c867080fb 0x228c41785ed0c22 0x4c4093810300fa))) (q (q (w 0x1c6c322810b01ee 0x8c02282e701da 0x1dec30d407180e2 0x12c022832b00e2) (w 0x2a011c2e70046 0x164a038c0231096 0x1a141fa833503e6 0x1f60b6864709aa)) (q (w 0xefa070c16d0c1d 0x160c2de40ed86b6 0x42e15587e281ef 0x26615a82fb0131) (w 0x874257846f0419 0x4561f881fe821b 0x48629a82050ba9 0x1efa094c84d00e1))))) (q (q (q (q (w 0x5b4300412f882e 0x4ee0e388388263 0x18720a3c295052d 0xbdc321414b8f1e) (w 0x173c2af8333063e 0x576142864e82af 0x16420b1c4d709e1 0x6843714169832e)) (q (w 0x134427582410ce2 0x5be20b802482d7 0x11d20bbc4d70aa5 0xe3c273417b8a22) (w 0x64e17087cc830b 0x21aa0cac7a7111d 0x1f941c8419786be 0x2241858080838f))) (q (q (w 0x1cc014867b02c2 0x106438640819116 0x7561d287a683a7 0x14ea0edc6d70f4d) (w 0x4941de40818102 0x186400541dd86ba 0x754122808103ba 0x227407041d5848a)) (q (w 0x776122835d024a 0x2c0f0c2e10cf5 0x7542ec808103ba 0x7860f085d883bb) (w 0x76c0a181f70365 0x2c055835d1166 0x1764040816103c2 0x77424984b9048a)))) (q (q (q (w 0x50e040824503aa 0x396072812b0d29 0x50c07280810015 0x1241cc87cc8257) (w 0x1260b080db02be 0x179402880b51091 0x1e9c16080828367 0x14c30e81b301da)) (q (w 0x1242dc827500de 0x1260a181610256 0x5c406d883f02bd 0x58407280810092) (w 0x4b400540498286 0x2040a180e50092 0x21cc07185fa8093 0x13cc067861d02e6))) (q (q (w 0x57403480630006 0xa3c052808d1056 0x5ea001c5cf0abe 0x2cc24184a503ce) (w 0x217c341824f04be 0x92c2d680030396 0xe042f88717083e 0x3d444d80490102)) (q (w 0x5c41ca861d0206 0x1a0a001c0a50722 0xc0c217872f04be 0xcac33a841901f2) (w 0xe6c00180af0d2e 0x187439c8395051a 0x226c0a4815b04ea 0x294081817101b6)))))) (q (q (q (q (q (w 0x572001c049026a 0x16841c8807f051e 0x14bc01b406386be 0x157c031803789d6) (w 0x17400585cf09a2 0x4040af861d0be2 0x2040b0800304ea 0x5c406d889b0092)) (q (w 0x20dc1a584788007 0x11dc296818d081a 0x5cc128827b0bee 0x1344125852f0b5a) (w 0x217c0e5868310fe 0x11942fb40638206 0x132c12780699042 0x1fc12f806880ff))) (q (q (w 0xb04146830908a6 0x18c1ca81d7010e 0x187444d80490826 0xfc026810304ea) (w 0xc037815f0096 0xe0b0817101b6 0x57a025c3951115 0x1dc04081610d7a)) (q (w 0x1a5c023837c80c7 0x222a023c063105a 0x5840a0406381b6 0x1a602c80510102) (w 0x189a01bc03709a1 0xac01b862307e6 0x4fc45f88b3067a 0xc34005811f0156)))) (q (q (q (w 0x1a41e2876502aa 0x9d430e80811116 0x12c023806300a2 0xe00180590092) (w 0x222a023c7390519 0xe29d80030cf6 0xa024c10310fd 0xa741464003857e)) (q (w 0x92404284da8097 0x15ec12a82390c7e 0x41a031c1c90382 0x15ec034c24f0fee) (w 0x82c0aa8063083e 0x48c13a800308ee 0x1cc0bc80eb02be 0x5aa031c59f031e))) (q (q (w 0x18c081800d04f2 0x5e4075815f1006 0x9d430e800b00e6 0x1974168863880c7) (w 0x173c2b981030766 0x1cc0bc815f1006 0x3ac1558391067a 0x3ac0af81230c9e)) (q (w 0x1c2203fc07302f2 0x1cb4410865b02aa 0x19543a6885f0346 0xc03f86370c9a) (w 0x5e40af81030246 0x1fe07580731006 0xc0aa806902d5 0x205c3e54069801a))))) (q (q (q (q (w 0x1a443f841b033e 0xc326874d0cb6 0xaac0e3804080d3 0x18c13a807f00d2) (w 0x5e40af81030246 0x2c07580731006 0x18e13a861d04e6 0x18b2034c45f0e31)) (q (w 0x18e03a827300c6 0x14c03781790161 0x14e031805101b6 0x18e02683b905e1) (w 0x1ff2037c0030ee5 0x1600285cd0552 0x1ce26c855505ad 0x84203fc1ad0cfd))) (q (q (w 0x95436d40818396 0x8440df84708107 0x20c2052c18f0b4e 0x12f42bd40ab885a) (w 0x2be112883109aa 0x13942b5810d0709 0x1d8c3af40b18cee 0x26432340b38f36)) (q (w 0x101401a80131062 0x173c2b683850baa 0x144c291409990f6 0x15b418882b50536) (w 0x33e2e788310c8e 0x1840a8803d028d 0xc7419a88b504de 0x324284856b0aba)))) (q (q (q (w 0x92c2e888310c8e 0x18614a887d09a2 0x11cc0e583450c4d 0x32c04040db88ea) (w 0x38e016800a8103 0x193a030c0610cad 0x19cc31840b38166 0xab2072c6530c42)) (q (w 0x4943cb40eb850e 0x3561b081df01aa 0x3d620a84e10b11 0x64207cc80709b5) (w 0x10e42438251095a 0x16542a784db0a32 0x5427084d309ae 0xb5c00b871e821b))) (q (q (w 0x8f42c3854b09be 0x15340c0411f837a 0x4ae42d8524824b 0x19fc0f5809303a2) (w 0x4fe0a48276826b 0x18b432784fb0c71 0x139c06786448283 0xfec33f80b500ba)) (q (w 0x504067c315083e 0x50e0b6864f0c5a 0x1fa20a3c5df0c71 0xba437d87350f0e) (w 0x15c20b87750016 0x208409a800080af 0x219402b865d0eae 0x50c100841f0c5a)))))))))) (q (q (q (q (w 0x502000c64f0282 0x5b40008057803e 0x43c086811e8003 0x10142e7855f0226) (w 0x55c2ef84d10a3e 0xf441fb411f87fa 0x138c44641358666 0x6020adc2210287)) (q (w 0x15fc44641718442 0x137c0b887ad0a86 0x89a0b8c0b90b86 0x47c31f417382b6) (w 0x116a08fc7b90af2 0x201c29c84bf07a2 0x151408f8255090a 0x47e3dc85c509a2))) (q (q (w 0x19431f884f01f1 0x13442a2811f00d6 0x47e26f851a81f3 0x177c29985ab01f1) (w 0x18cc19087cc81f3 0x604244860482f3 0x201426f85890822 0x18cc19e800b001a)) (q (w 0x43c1f8828307be 0x111420f81030226 0x42ef802d0292 0x5ee31c86650c5a) (w 0xe9c20f80f90cc9 0x5ec3168001088a 0x213c1f740f98c72 0x8d42ef80c900fa)))) (w 0xbdc64500fb 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1117019715812147231),(1,1761313),(2,8634116677870652866695),(7,14429937778),(12,7674746346958362968204),(13,1139531660124422176),(14,127008760782983),(15,1117006519255433247),(16,8523413693780991590534),(17,14698537099),(18,1044962122311057576),(19,113811735502881),(21,8707921659766699933834),(22,1794195),(24,6198826668279202939014),(27,63225878470689),(32,1058472920454709362),(33,8080637785666051260531),(35,968390482211733654),(36,698121168120897578),(37,968390482010407111),(39,136351656149024),(40,87421711728779),(41,14429708445),(43,9150566947545499828255),(45,1139523418150305933),(48,8486020235697599021087),(49,1053958324973297819),(51,222853085496267777941774155791),(52,9335174026811630264434),(55,119860928593953),(56,1058466873409659014),(57,32039854976035745423245318),(58,1302675),(62,36573769570990171533606943),(63,3357663238224984932383),(64,93695994163116321102151711),(65,562982392705581081),(66,213860313350159),(69,1666456670857748530),(71,68726725247035),(76,47830903545878),(77,126456051466262),(78,69521315270104604231188594),(79,113813011112134),(80,16711868440),(81,963800558974787610),(82,886458763679773548575596142614),(83,391843406298734606),(84,1117006519256465440),(85,139096341544992),(86,968389382498607239),(87,68727597170713),(88,15532703508846111809558),(89,981847946524098591),(94,117661569892504),(95,100065759387671),(98,11437373171306787553299),(103,69823103552755339480006687),(104,66525889896504),(105,76473745609606683595956338),(106,8080498149338524049522),(108,720663361889706119),(109,916141522391061676920597569591),(110,8523364152535823220878),(112,138549069316129),(113,14697971846),(114,5801393134317497750423480742182943),(116,8458391237142673787398800298926106),(117,963883583713894534),(118,990912328974418034),(120,9297870667658014490654),(121,9187397369902893514886),(122,4206335084793312657414),(123,28991684639),(124,614089292400774581653329936415),(125,1121480429989380235),(126,6107160605),(127,11437499269896189689875),(128,932332544376119446),(131,1117019165250994208),(132,128650578813027),(133,1044962121572868231),(134,164715775311167592703229707789873711300618),(136,409868250168680467),(138,12483543196),(142,389297983337219435691833900675521799405574),(143,164378196393990),(144,18136064266755552825303066),(146,68725718450228),(148,1058466873409667279),(149,168777115385871),(151,71032915243979706371031154),(152,102265185058849),(153,66499000662538279307149450),(154,1585335793613381664),(155,136903090692231),(157,37480943641132247355310118),(158,623969538125568019539123453966),(159,12483739679),(160,981897980946939935),(161,1585335793613176864),(162,104576326557677776622018591),(163,113251845398554),(165,102266796138547),(167,1288047087694594070),(168,1288047087694594062),(169,623978000680317485920161103886),(170,995415378846400626),(171,43435876941838),(172,9335174026812032729202),(173,12987070821279480414233),(174,12323479003402854776846),(177,25993897478173524536410118),(178,1441184320109928477),(179,579422134970316159343226077299),(180,1040455773166428295),(181,270248416926449670),(183,8671014676762847412338),(184,2535496812815502463638672098082826),(185,871547571016345064091253375008),(187,179771359182854),(188,581898317464849825274986209434),(189,64681995920859095219044383),(192,3309620),(194,1040449725315358862),(201,8080597252170094690443),(202,71032472544650382047158386),(203,1098996516981465202),(204,4206249493862887456799),(205,1040455772025569414),(206,14943150779228091572246),(212,517963990765592607),(213,1693419988130259017),(214,3357663236024418164759),(215,1139539913509404845),(216,1058470170803470504),(218,1139547609687761010),(226,130870426101180830799183904),(233,76171477274750968814780530),(236,1058472920454586482),(242,16911933499),(250,193528072994848),(252,1139531664017686696),(253,8670987641972487307402),(281,1121530463137374361),(282,391856600438267926),(290,10604478497),(291,12322888959833724805134),(292,56628540162062),(293,420),(302,16711778337),(304,558479892791328796),(306,58830449360938),(310,76472712452329716728627372),(321,1139531116342124698),(324,127007486189710),(338,3947868972741711618066),(339,96716242429103264021815302),(343,43432857034774),(344,1035945575999725770),(345,1017933924591100018),(354,128657693171867),(357,1049453073125277836),(361,1139547610627408053),(362,92487031332919954129707026),(364,1058470171944542394),(375,990912328974811250),(383,113813212414094),(386,138542424932394),(395,2914918868503589281818),(401,1504245711217672206),(404,114363102445703),(416,13208386729564038815799),(417,76171477279255119137489010),(422,139103053611165),(423,103375628089504463476916294),(426,120410819158130),(428,1121520566324584562),(429,120410953375858),(435,963886882650996851),(436,8043748803868984664179),(442,8338910223695174844530),(443,63779392602162),(444,15436529703),(445,1139540462392541341),(449,188022327492678),(451,188022327394326),(452,47834259308566),(470,12765664863547799822410),(486,12322888959833657655327),(490,37480131907821365445066780),(496,2213861508018545573910),(498,23622975520),(500,23623073824),(501,1139539913039519898),(504,102265185861659),(506,4026990623),(508,1121517817948725405),(509,409860003831472142),(510,193519348686880),(511,123623216985036756824997898),(512,120410080493600),(513,1040453024387555530),(514,17594266599438),(515,68727597850680),(516,188030649032774),(517,30790016974870),(521,119857237147681),(523,129208120270962),(525,15436898419),(526,15705333875),(531,7505377955900374533739094030622775),(532,66196436616743308373516302),(544,1139547610358931637),(554,12323460982407812431886),(557,59930497876020),(558,1017933926738837618),(565,1277985),(571,11437499272096421175334),(573,134155586912370),(575,134154512908402),(581,13651153627726985224245),(586,921139219441970303187357696050),(587,139104933027954),(590,139104664330354),(591,1139531664151781490),(612,1139547609620979900),(614,9298217483321558556807),(616,432),(617,213856219643910),(618,8121122872),(621,3178548),(622,513443896517615634),(623,222652312666118),(624,224851335921670),(625,3350580),(626,3449143),(627,1040449725315334286),(628,3514655),(629,3547451),(631,3318031),(636,3186971),(643,8633787858466026315806),(644,3547423),(646,8080642278820318175346),(650,58827899101234),(651,459396852295720966),(654,68723436568618),(655,3547439),(656,513440047824265234),(660,3039585),(662,129207784136843),(663,3547447),(664,1139547610090455154),(665,416),(666,32989308665882),(667,819738700904071218),(669,1294369),(670,10551929453568162258970),(672,8338914727845095194738),(676,2176968032515577339926),(678,222659493994568),(680,3318099),(684,1139539913844940914),(686,3481935),(687,3514703),(688,94902890714779852763906054),(689,71032472508611135775236211),(691,3187027),(694,3514711),(695,3416379),(696,3416411),(697,3514715),(701,4026990624),(702,1040445325658235015),(704,8389066781),(706,19260997664),(710,3449191),(713,57731206152244),(716,3416427),(717,3481963),(720,8486470661086043594866),(722,68177036410932),(723,13208332681419566997559),(725,3416435),(726,3449203),(727,1058473471284396146),(729,16711360598),(736,1053963273782313099),(742,127007553347719),(743,428),(744,424),(745,32438948806682),(746,17594266632214),(747,1139544861848600780),(748,10604445729),(749,136351656902713),(751,43432857034778),(752,1139547610761625714),(753,1810464),(761,8634112154473641828406),(762,517972787932479526),(774,1116994974383554617),(786,837756402579759239),(793,1058466873409249419),(794,76170370343981555338436634),(797,1139544861982433437),(800,13892731023),(803,655392),(804,1712160),(815,1117021362931564587),(820,66499000698567076326113426),(822,3383583),(823,120410953392282),(826,129206509478030),(829,14430077081),(832,562999985160060959),(833,517946946456313882),(834,8121024568),(835,1058460275534192779),(836,46184589230132),(837,138546586214456),(838,3481959),(839,8388870173),(840,1058466873409683663),(843,14228791503),(850,1396182411850997810),(852,1396182408629731366),(854,1139544860908814445),(855,139104596893867),(856,990912328639144093),(857,986406529451376754),(858,563013731270230048),(861,1017933926604423282),(863,1040449725382910154),(864,1139531116141191322),(866,4612231017208178212896),(867,1139544860908757149),(868,1139544861982810317),(869,1414189110893436978),(871,1288072926284996630),(873,139103053766856),(878,129206173802669),(882,28588510363654),(883,481913750316793862),(884,837748151007264798),(885,1360145915297710094),(886,136349642858551),(887,9335174026808475754610),(888,1630362445917470779),(889,1135026963468754974),(891,1612345298024710199),(892,1058466322848465038),(897,1062978719843827884),(898,1139531116342493384),(901,1121523315238363338),(904,8707921672962785788108),(905,1058466323049865370),(906,126456119214201),(907,8486470663288824971398),(908,1139547610761887858),(911,1504245711217672223),(913,120410617782426),(914,8634067138824910782578),(916,986406530055766216),(920,8670956121173276180594),(923,1058466322915647686),(924,118211594494102),(925,10551803340134145040398),(926,5801393134317497642352485331558432),(927,8389353552),(929,1058466322848489614),(930,986372986628210710),(931,68725584314442),(932,9335174026261874442440),(933,1396242340536852530),(934,8389353504),(935,16644489273),(936,9335174021863693795442),(937,1040449725517127830),(938,1139539913509298381),(939,58827831918618),(940,126457662332999),(941,1819512527466618890),(942,517964540790104090),(944,1040449725516931207),(947,114363102478471),(948,1058466873409265803),(950,1121523315976364201),(951,1121520564311597170),(952,1044962122311327955),(954,1040455772629557383),(955,1139547609620996210),(956,8671005660219488985293),(958,63228026216470),(960,1135036313882042570),(961,1135036313881903306),(965,990912325082046578),(966,2957364),(968,8670956121169920614514),(970,1302582),(972,8671010166567827783815),(973,3506207),(974,120960977158219),(977,16711778457),(979,121510733349021),(980,16711868620),(981,1121523315976560841),(982,1441220604195176480),(984,828762947891413043),(985,1139547610493149365),(987,1062978719843696715),(988,413),(989,9335174027361318928498),(990,1139547610493157490),(993,1058466322848104590),(995,9335038907277064642675),(996,8707921672962383143112),(997,1058470170803519626),(1000,8671005660219421343883),(1001,513441697225924626),(1002,14832722120),(1003,1117019716349255887),(1004,119857371365409),(1007,16644751565),(1012,1067469673812541582),(1013,1121530463137489065),(1017,139104597410001),(1023,14020088505352482938909),(1026,1842004685268148230),(1027,1441220608355901472),(1029,1441184319908610073),(1030,1049459124130234482),(1031,986406526230118514),(1033,32039412254177976394047494),(1034,120960977551507),(1039,9335174026812368273522),(1040,58827899101210),(1041,98416425255046),(1042,1139547610090717298),(1045,1058472916428152946),(1048,753696),(1049,129208120082546),(1051,265740968203010054),(1054,11437373169657520111647),(1057,517972786523103285),(1058,224308761436232),(1059,27650662432),(1061,1058466873409659027),(1066,265740967397777414),(1068,11437499273196134129702),(1069,222653185146895),(1070,950361788171845811),(1071,517972784979566618),(1072,945853786403782712),(1074,119859249930267),(1075,1139544861982818365),(1078,13208409245362749341734),(1080,28589382844431),(1081,1116992773615460380),(1082,26038706231),(1084,68724845707293),(1088,111829881506892948957519927),(1090,15704997931),(1091,708177872841491411418101317646),(1092,927843788423381007),(1094,1837662170402906144),(1096,16912711773),(1098,8671005666816961405067),(1099,9298140900131283918875),(1100,118209782145162),(1101,102265050841121),(1107,819742001720664094),(1108,76170997623369657875005612),(1111,13824679951),(1112,13825720335),(1115,14831714336),(1116,463914196288331787),(1117,968387731620216967),(1118,307040867477038960052183597084),(1120,1441218405239021600),(1121,37783175023969513712836634),(1122,109407246106646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xd0a0c8c5590001 0x6440bd841706b6 0x3e4000841f0cca 0xad41a740f98c5a) (w 0x136c0c085670a9a 0x20c4111856d079e 0x95432383f50f36 0x16bc296880c82f7)) (q (w 0x76422e82131046 0x18e2020c4170082 0x32c05840f981f2 0x178c32481288163) (w 0x4ba07cc00101f2 0x105c35d83551056 0x3e60b680f88253 0x1c204fc29f013d))) (q (q (w 0x64c39441918f4e 0x1eb20c9c127077e 0x56e29f857902b6 0x43c32e810d0dd5) (w 0xabc1fe81570226 0x147c20f806b0bbe 0x18e43dc857909a2 0x5b407c86650c5a)) (q (w 0x1b9c0648404821b 0x16940c0844910b6 0x205400d82cd0446 0xa92046c08d0972) (w 0x38a0abc2230a2e 0x43400080230eea 0x1d120d9c0f9083a 0x32c29e81c78206)))) (q (q (q (w 0x7562e784e90c3e 0x75412580b10c39 0x43eb86450366 0x5b408680f9083a) (w 0xd6c44c87528163 0x4840b2410d8046 0x1ee429f810504a6 0x71e0e385d48367)) (q (w 0x7562f7868f0c61 0x75e3c585c10015 0x7663dc884701d9 0x19a439d83c50b09) (w 0x524035802d0bf2 0x18e20eec63903b7 0x1b3c31c407d80fa 0x2d41f485830a12))) (q (q (w 0x75c1e287a70e72 0x75e1ad876103ba 0x3e420f807d0c8a 0x18b433280b10002) (w 0x164c342407d82da 0x1f603e813e83bb 0x8c04685cd0015 0x17742be800a811b)) (q (w 0x18c40ea80af0f16 0xcc41e282fb011a 0x14cc32388310b32 0x18ac08686450046) (w 0x6c0ab865c811b 0x3240618201083e 0x55c0bd86608037 0x22f2057c201083e))))) (q (q (q (q (w 0x1a140b287ad06de 0x32400d80af09aa 0xf1417d81c70186 0x1ee432388310a7e) (w 0x191407c808d074e 0x199403e8001021a 0x354005401b8162 0x6c2ec8245004e)) (q (w 0x1f401180b10292 0x183405540018002 0x9e10e80aa8037 0x542000c001027d) (w 0x9540e2407d90aa 0x13443168667110a 0x2be45d8714811b 0x1912058c201020d))) (q (q (w 0x2ce38a83690166 0x5442a81bb02a1 0x2304354854904a2 0x2cc30e81cb043a) (w 0x13a43dc853f0cca 0x412584e50b9e 0x30c17b8812802b 0x2ce008875d028a)) (q (w 0x5631680150281 0x58a030c0610c89 0x1f4089810f1016 0x3415788b10bbe) (w 0x14fc0a482010e2a 0x18e42e784e90f72 0x18e403081070702 0xb6431686650002)))) (q (q (q (w 0x35600080150836 0xeec19e88430b49 0x99422382cd05f2 0x454442840f07be) (w 0x166425c86570cba 0x40a4862d0a66 0x189a00ac01501aa 0x6ac34440d58e9a)) (q (w 0x20c41e883cf0cae 0x199c3328485100e 0x43dc853f0b76 0xe426f4015802a) (w 0x17540a882650022 0x12540e7823b0472 0x94427181810b6e 0x92c2d685cf09d2))) (q (q (w 0x188c14783288023 0xb3432283cd0706 0xefc1e080ed067a 0xfa432383c50662) (w 0x1ee42bc86290e2a 0x6c2e7856d0abe 0x18c4000862f002a 0x1354111807c8037)) (q (w 0xe0c15a83d506de 0x53406483bf067a 0xfa43a283c505f6 0xe9c0ec86450c8e) (w 0x13a43dc8579020a 0x6c33285cf0ada 0x6e00a88650206 0xe640780ef0e29)))))) (q (q (q (q (q (w 0x14d203ec01b028d 0x11ec0df844d10ce 0xa3419e849d08fe 0xcb414782a10706) (w 0xf1419887790ece 0x2bc32283e907ca 0x173c2b687b90af2 0x17405740f98e2a)) (q (w 0x4362e784e902a2 0xdd40df87570cb9 0x1c07c8419021a 0x13a40a8805d0e2a) (w 0x18b4332807d0b9e 0x3e600d8001002a 0x1f607c801f00f9 0x3e6322853d0c39))) (q (q (w 0x222057c0af0c69 0xf94198817d0052 0x17f405786450e7a 0x1740a4871501fa) (w 0x1ee42bc865307f6 0x18b433285cf09d2 0xa603e80010036 0x1fe329807f0c7d)) (q (w 0x22402c802f0519 0x5f403f8697010e 0x19142fe85e9072a 0x188407281b30176) (w 0x175402e84e90052 0x1f432983fb0b9e 0x2a014c62d0036 0xd6c04e802f815a)))) (q (q (q (w 0xd6c01740598046 0xb5203ec2b30046 0x216c3ab88210a4a 0x134017814680ff) (w 0x203c39c809d0e0a 0x1742ea80b506b6 0xbe2e784e902a2 0x1be4382828f0811)) (q (w 0x173c2b682e50e86 0x1972043c64500ba 0x30c0a3808700fe 0x13a40a8802f0c8a) (w 0x199c10085cf0baa 0x6c00a80010c5a 0xb7c20c402f8052 0xd6c2a082ef008e))) (q (q (w 0x19142f383df072a 0x6cc06580bb0bf6 0x11a03fc0b50c3e 0x19a416f844d06f6) (w 0x10643698705049e 0x203c39c809d1182 0x3e41ad861d0a82 0xa40a4862d00fe)) (q (w 0x2d43dc853f002a 0x173c274815100ba 0x6c000802f0baa 0x10640ca867a808f) (w 0x17a41ad85410e72 0x32c05d85fd0c8a 0x11c31886210366 0x401785d5016a))))) (q (q (q (q (w 0x6e014801b002a 0xa630f81210af5 0x14d42bd80930fa5 0x35400d402f8baa) (w 0x1c5400686e4808f 0x43c328857b0446 0x1fe12a81170226 0x21e0e8812b02a1)) (q (w 0x11c12a807f005d 0x54100801b0002 0xe4317402f80ae 0xe0c1498124808f) (w 0xfa41e283bf067a 0x173c2b685790c52 0x18bc3dc853f100e 0x40c02386450206))) (q (q (w 0x400a802f0036 0x203c02c8888808f 0x201c438405780ba 0x191406187b90a7e) (w 0x17540a880b500ae 0x6c2e784e9008e 0x18bc0a4802f002a 0xf403940478002)) (q (w 0xf6123832305ea 0x2c1ec82eb03a5 0x3b407780390bf6 0xd6c286880f0d66) (w 0x32401e40398206 0x18f404c8295029a 0xf632c85cf0abe 0x111401e82e50801)))) (q (q (q (w 0xf60878103074e 0x80401e865f0389 0x41401c84d10c8a 0x5ea01ec4b904aa) (w 0xe401e8645074e 0x5400084b9020a 0xe600d8047005e 0x15e412081e902e5)) (q (w 0xf84280866d0ade 0xc5a01ec255029e 0x1e9c14782ef059a 0x1c5c39c83910c4a) (w 0xc5401e80b5101e 0xf61ad81490402 0x65c1e284830d69 0x106400587310d22))) (q (q (w 0x18f4011807d015a 0xf61ad8255007a 0x14d411180930a41 0xf42bd80578baa) (w 0x1f4a01ec2550402 0x15ec2ea85350186 0x95401c803d0c8a 0x540008201008e)) (q (w 0x19a01cc02f0036 0x4e42058405012e 0x2d430884b907da 0x1064398866f0c46) (w 0x150440780ed0e46 0xe9c00d800106b6 0xe43068015005e 0x25c26e403d8206))))))) (q (q (q (q (q (q (w 0x1914065857b0816 0x18343088015007a 0x11e2ea803d8072 0x160417783dd0bdd) (w 0x2ec2ee867b05be 0x42a08419008e 0x1844017801b002a 0xf405180390c1a)) (q (w 0x2a01ec0390c22 0x1e4440780df01ae 0x48420c88730206 0x15ec30e85410366) (w 0xad41c1404784aa 0xefc1ff833d108a 0x191c3a283c5029a 0x15e4081811307d2))) (q (q (w 0x1ee42e7856d09d2 0x15ec2ed80470c8a 0xbc01c803d04aa 0x600080150036) (w 0x4014812100ad 0xe401e82550af6 0x12a000c0150036 0x56195832d05b6)) (q (w 0x200dc58502a1 0x1284146400182da 0xbe3d882408053 0x18b430e82550d05) (w 0x168201cc8650cce 0x2014446403d81ce 0x12e03487a8808f 0x1ea4259845f0d91)))) (q (q (q (w 0xb7c02d831280af 0xe5c3d486d308be 0xa3202cc7b30662 0x544081839707d6) (w 0x10a407b83510a12 0x40a0806b00b2 0x15e000814100ae 0x64c02a817f0595)) (q (w 0xb436981690016 0x1d2420e839b0662 0x40a4843d0da6 0x11401f803080ab) (w 0xb840c983c102fe 0x1db40b481490016 0xd7400086d30e92 0x10f402a84290282))) (q (q (w 0x10740a0806b0736 0x6a018c00100ae 0x5241e283df07e2 0x9ac0bf80188037) (w 0x1d2402d84630996 0x10a200cc3310312 0xe5c36980190ee2 0x10743b680310f66)) (q (w 0x5241cd806b00ae 0x54a00cc0010282 0x4f2018c3c50f4e 0xba01fc3f11122) (w 0x544280856f096a 0x64c0bc88990206 0x11140a48031007e 0x1ac3338255087a))))) (q (q (q (q (w 0x1e041e0402f8856 0x2c175852d0063 0x4016802f02d2 0xfc1fc8632805f) (w 0x524016800b00d6 0xbc000810b088a 0xbe0a080190c5a 0x5c201fc16901c5)) (q (w 0x19b40ad4055816e 0x179401980550d9e 0xe6c20e8667007e 0x5040008019005e) (w 0xb7c3d140198c5a 0x52401680bd0086 0x50400085df0206 0xb843a4402f8032))) (q (q (w 0x10c0b3839f07be 0x40c01680bd07e2 0x11a01fc5df0292 0x10e33382350192) (w 0x177c3dc8579007e 0x400c802f0c8a 0x6631c862d0282 0x20ca017c04103ad)) (q (w 0x1db43b781b105be 0x11407d403f882e 0x34c1e08133042a 0x7e41818231093e) (w 0x6d43a483a30312 0x5243dd86d30e4a 0x424b87eb007e 0xa1c00d85d68083)))) (q (q (q (w 0xfc24b806b0082 0x80404640418002 0xbc0008041007e 0x18e40a0862d0032) (w 0x179405c82a68033 0x14fc1cd85df055e 0x18431680010f72 0xf02017c6390032)) (q (w 0x40c02182cd0036 0x1ee42bc815108aa 0x6e2e7855f09d2 0x203c39180ef01e5) (w 0x1c7a01fc35b0292 0xf7414782ef059a 0x49c44c87a90722 0x544282855d03b6))) (q (q (w 0xd6c01e803f0206 0x191201ec62d00d6 0x1ac316803d0036 0x50401780190002) (w 0x6e09f80198c72 0xa8c38f86d30f39 0xe4c06e402f851e 0xfe3ef8832807b)) (q (w 0x7bc38988370091 0x11d40c6833d0692 0x13942d6808108f2 0x32c0e5824b0816) (w 0x24c0f580868083 0x1d5c41085d509d2 0x5dc14c40438b9e 0x11606580c70182)))))) (q (q (q (q (q (w 0x92401d84df0eb5 0x11e06080c7029a 0x190419888b71095 0x1ab2024c6f90e6e) (w 0xeac1bb84490906 0x14cc2cc83c50752 0x15e1a2874680ab 0x3d406680a50711)) (q (w 0xa542d388b9018a 0x13442978445031e 0xf202cc24b0b1a 0xf4c3ff403d872e) (w 0x14c442e882480b7 0x19e3ac86f680c3 0x3d2039c0e90eb9 0x11643db407d819a))) (q (q (w 0x206001864480ff 0x1f203cc0790fa1 0x1a4203ec5a71172 0x105a043c2d90116) (w 0xbb2044c40d1102 0x22e3e5819b01d6 0x1a92046c0010c15 0x72c26886570a5e)) (q (w 0xdc31640978c5a 0x25e04b86648133 0x36423f812300dd 0x11ac3a5800b037e) (w 0x1354297848300ea 0x5d42f2816109a2 0x1e410e820100df 0x25c04680270006)))) (q (q (q (w 0x28e058809d8cca 0x18e404d80c500f9 0x14bc2c6865706f2 0x80431684d10496) (w 0x28c040807d843a 0x19942228097013a 0x18b40f2804e812f 0x27604b804f8402)) (q (w 0x874100868b00dd 0x27404b800300f2 0x1a2c03e406f811a 0x27410e8081088a) (w 0x1be332806f012e 0x8f40af805d0491 0x2d4066816b0206 0x63c354820f00fb))) (q (q (w 0x25e10e84d10a5e 0xae42a8873f069d 0x25c2c98181056e 0x13542b6848d091e) (w 0x8742e78685080e 0x1f4105409d84aa 0x9fc268852f041e 0x28e3aa87a880fb)) (q (w 0x296025877702a9 0x1a63bc830700d1 0x9da056c6750f45 0x46426940af8402) (w 0x31443a8073001a 0xde4327800b08ee 0x191403c80750c5a 0x106c16c87550f52))))) (q (q (q (q (w 0x134429785330402 0x1ec005400d80de 0x1d40fa8687002a 0x560258393078a) (w 0xcbc196844d0fe5 0x2c37b807b051e 0x5403c80750cae 0x3424b8159081a)) (q (w 0x1ee42bc8201015e 0x36037824b0b1a 0x191406280cd09a5 0x22e410d85e50736) (w 0x52c23b821110ea 0x195c31683790c72 0x56268852f0402 0x1914033c0670cad))) (q (q (w 0x540ac840d014a 0x92c2c68201001a 0x9fc23b400d80de 0x14bc100862d06f2) (w 0x97200ac00d09a2 0xc037801500d2 0x10340334069801a 0x204034801502b2)) (q (w 0x804125858d001a 0x1e04038400d80de 0x182a00ac2e5099a 0x3410082d90072) (w 0x6c30540398836 0x40c08040398072 0x84434185e5016a 0x199c1bc82550106)))) (q (q (q (w 0x18b40e5800d0402 0x46a033c4d10a5e 0x244047805b0796 0x1a0c10c84f908b6) (w 0x21d410881351172 0xde431c82550f5a 0x52403386670cae 0x15e42e2852f0072)) (q (w 0x1ee426881cb0a7e 0x3422282010c5a 0x23c0cf807e8073 0x45c379851d0e8e) (w 0x2043ec83451186 0xe202dc1cb01c2 0x1a0432740398132 0x1bdc147804880cf))) (q (q (w 0x163416c840d0cae 0x1642d940498496 0x20c32b86390bca 0xe400680490cce) (w 0x193a024c06f0c5a 0x124034c6670e9a 0x1ce29d8049801a 0x2040b0818f00f9)) (q (w 0x196c02c863e80f3 0x179403b80ac80b3 0x1cc037804902ea 0x95403c865680df) (w 0x1cc037862d00b2 0x1240408039001a 0x18c402b8626801b 0x334270888c8073)))))))) (q (q (q (q (q (q (q (w 0x2ac3334049818a 0x1994316821d0d8a 0x1ec2b140578132 0x15ec12881dc80b3) (w 0x344323406f843a 0x107c037c21d00de 0x1ce332862d001a 0x15c0398003007d)) (q (w 0x15e3d4803f801a 0xaa039c3e30d8d 0xf6c16f84cb0ed2 0x86c2f2402b88be) (w 0x1e8c31681cb0a6e 0xac02b82010c8a 0x1ea2015c03f015e 0xc040d7405788be))) (q (q (w 0x15c381844f0e22 0x2fc3be40578146 0x117c100864f0f46 0x1e6322803f0e06) (w 0xc0421e80290d5d 0x6bc0d8802508a2 0x1e40c3818308c2 0xfc006820100ae)) (q (w 0x178c26240258056 0xa625187a908be 0x120c262826d098d 0x117c31681cb08ea) (w 0x16b401487a9050e 0xa6206803f0496 0x131426387d50db9 0xa1c0e584750906)))) (q (q (q (w 0x16b423087a90c5a 0x103401f824b0052 0x18b4044864e8053 0x9400680290c8a) (w 0xa612585ad0056 0x3444d80890825 0x1cc12e40578102 0x16b406d40738946)) (q (w 0x118431d40798496 0x1e424182330312 0x15c03981750bca 0x103412585ad0056) (w 0x204006803f004a 0x119c38140258052 0x16c04487d88053 0xae12585ad0102))) (q (q (w 0x4c202bc02500d1 0xae012800d0056 0x57c19780b51189 0x1d7401c8103059a) (w 0x189c1e583450dd2 0x2040b083150c62 0x15c01580370292 0x14a41f2402b804a)) (q (w 0x1afc2018331010e 0x104322403785ca 0x103431681cb006e 0xde006802b05b2) (w 0xdc305805901c5 0x17e2015c02b0046 0x6c30580530d1e 0xde012802b0cce))))) (q (q (q (q (w 0x6dc0d080490421 0x134428e85790a5e 0xdc32286390f72 0x9431681cb0cce) (w 0x1a2012c0990056 0xfc20b881f002a 0xae0128201001a 0x199c3d682190285)) (q (w 0x14fc2bc862d0c72 0x9440f802b0f72 0xae100800d007e 0x241ac81fb0519) (w 0x61c1458028806f 0x4bc1ba81e306ca 0x207c00a87ab006e 0x4b40184039882e))) (q (q (w 0x60c014403185d6 0xb7c146843d02de 0x207c09480310f96 0x61c4544029882e) (w 0xdd41b281e30516 0x22a018c417025e 0x105c01880070012 0x1c0148276800f)) (q (w 0x207c01580030072 0x94100800d007e 0x1e08486568007 0x2162004c0030cb9) (w 0x195c0e58515031e 0x1344297862d0012 0x1f1c36987488013 0x1b4c3608748801b)))) (q (q (q (w 0xa60378664804b 0x154418402b883e 0x10743d580250c9e 0xd9c14140258206) (w 0x1541d640318992 0x1914018864f05a2 0x1d4012863900a6 0x40c12782530bf2)) (q (w 0x19740d1885f0a2a 0x72c2e785730056 0x18b405780030012 0x72c0d183048013) (w 0xc31680090cba 0x7dc16940098132 0xc100853100c2 0x9c33240258012))) (q (q (w 0x199413e8096804f 0x584040860b0cae 0x9e000862d004e 0x9c20f80290c59) (w 0xa2c18187e88053 0xa241a685d7098a 0xa441c1402b80ee 0x7044308593067a)) (q (w 0x20413e86cb037e 0x18e426884eb0d0a 0x13542b684830056 0x19943a7860b0b9e) (w 0xc014865d08d6 0x9c20f80010c5a 0x1692013c0090402 0x178412786cb0382)))))) (q (q (q (q (q (w 0x1664378845905f2 0x1344299826509d6 0x94206865d0346 0x2400184b9004e) (w 0x9602780098c5a 0x18b4333809d0cc9 0x9404081610c16 0x1912000c0010012)) (q (w 0x1b41cd8013070e 0xa94042803509de 0x8140de818109b6 0x17940e081c90406) (w 0x20842bd856d0a3e 0x173c26880830a3a 0x199c32e888504aa 0xc00080090c5a))) (q (q (w 0x2600486668003 0x158405a818d041d 0x364005803300a2 0x11ac29d810300ea) (w 0x2412a882104fe 0x68c0b081750bca 0x1344275852f0cba 0x600080030c5a)) (q (w 0x10ea001c1c304c1 0xc10540098f1a 0xe268852f0af6 0x232009c0010c39) (w 0x1e52009c01304ea 0x51432740258002 0x1f2c2b882cd0c16 0x1ea432288950a66)))) (q (q (q (w 0x106c16c80130eaa 0x1ea432240278c5a 0x1742ea80b30cea 0x13a444388970ca6) (w 0x14cc2e780670ae2 0xa62228013062a 0x9c305841b05b2 0x113415840278c5a)) (q (w 0x64402587190ea2 0x191c16383c50662 0x62411787bd1062 0x9c09b81150dde) (w 0x9e00982770882 0x4dc015c02301c5 0x1e8c39e40318026 0x17433a87a90c8a))) (q (q (w 0x173c03384e9110e 0x9dc01880130c16 0x1b4a013c0270c5a 0xce1728071013e) (w 0xd63d482db0e15 0x182c01cc0cf0c9d 0x9dc09b80330c5a 0x1c201fc0270026)) (q (w 0x4c13b81370bc6 0x10401f80288083 0x2a014c60b0c5a 0x1dbc01b81b105d2) (w 0xa420b876d0f56 0x4c13b8137004e 0x38a013c60b02da 0x8c13b8013026e))))) (q (q (q (q (w 0x219400882428053 0x15bc442865d000e 0x9c00984a90a66 0x18b2008c0290c5a) (w 0xa4305801100ce 0x221443285d28023 0x18b420c8531037e 0x1972014c0130062)) (q (w 0x19c01488970086 0x9dc00080310c5a 0x463058011004e 0xa631680310071) (w 0x1974021802b10c9 0x4dc00080290c5a 0x9dc01380110026 0x94305816d0c16))) (q (q (w 0x400d85fe8023 0x6430540018022 0x14ec01280010022 0x4611b8001804a) (w 0x9c40004013834e 0x6e13980008033 0x472012c6b10001 0x440cc40278022)) (q (w 0x600780008053 0xa007c011008d 0x17cc23c40038022 0x460608093012a) (w 0xae305801f020d 0x182c1bc874f1079 0x139401580810c3a 0x3c0a8402b8496)))) (q (q (q (w 0x8640c0400f880a 0x1914065883d033a 0x1d543e1864f0f52 0x1394007805d1162) (w 0x106c2e7824b09d2 0x195c30e860b0056 0x1b9a018c44506f2 0x15ec00880c704b6)) (q (w 0x4ec21380030136 0x17442fa85ab0d1a 0xc4003865d0a66 0x182c30e865706f2) (w 0xe01584a90972 0x460e182190415 0x1e0c166811110e1 0x22c400a86750c9e))) (q (q (w 0x182c222800f00ba 0x3c003886c801f 0x13a434684e50022 0xde42e785d10496) (w 0x106c001861d0cae 0xe29d802b0952 0x121410e85bb095d 0x5615b8044801f)) (q (w 0x4e01d811f0025 0x1f22015c0c101fd 0x1ea41c982db0fd2 0x54402e801f072e) (w 0x173c274853d0c8a 0x106c0a888b10206 0x173c27480030206 0x1092018c61d0c16))))))) (q (q (q (q (q (w 0x1a3400386f7002a 0x17c32b818f0ba2 0x40c2ef85d502a2 0x173c2748003000f) (w 0x73437340158062 0x924004848508ea 0xadc12585ad0916 0x1a341a0818f0bea)) (q (w 0x9407840378ba2 0x134162806305e2 0x5c10740258662 0x13940048037114e) (w 0xadc12585ad0916 0x1a341a0818f0bea 0x9419640378ba2 0x112a012c32f05fe))) (q (q (w 0x94301831b0372 0x141c2cd803700ba 0x17d414785d10c1e 0x54303818f0c12) (w 0x17d200ac0310006 0x142400340258276 0x5c26f400789a2 0x874354820f039a)) (q (w 0x14bc00881810012 0xadc01281a509a2 0x17d4125858d0682 0x1c3038609031e) (w 0xc400180150972 0x139c31c40038c3a 0x175429e80b50c8a 0x1344284806b00ba)))) (q (q (q (w 0x2601e87d6800f 0x3400ac77d0c9d 0x24322801f0f56 0x1c0a6805d083a) (w 0x83a006c8af0006 0x7401040178376 0x440c040098012 0x14bc0de81a509be)) (q (w 0x147c20280c70182 0xbc0ae401189a2 0x1a14332401d851e 0x7421884350736) (w 0x62c10386390bca 0x2ec2e7855f0022 0x134428481510206 0x101406586450012))) (q (q (w 0xc006865d083a 0xca006c61d0c16 0xfac33d40118f32 0x40c2f281ad0c9e) (w 0x2ec06585df0c8a 0x182c00684050c72 0x7e0538644803b 0x8620280bb0141)) (q (w 0x193a00ec8b10039 0x7c02e80110352 0xc00680350c8a 0x72006c01d0c16) (w 0x5a006c00d0152 0x4637684d10a5e 0x1912006c00d0c39 0x199200bc0a70042))))) (q (q (q (w 0x5c3dc8667001e 0x6f2007c60b001a 0x22c400740138026 0x11e41048012801f) (w 0x243a9840d067a 0x32c06381510c8a 0x147c2d680b50182 0x1344125840509d2)) (q (w 0x7a009c4450b9e 0x4e009841d0012 0x3c01e81850021 0x1912008c05d0006) (w 0x5343e18011002a 0x4c02e80070206 0x9a008c003001e 0xcc40c588790056))) (q (q (w 0x2c15485cd0866 0x13a41d38023005a 0x2e268852f0b9e 0x193c0cd83451189) (w 0x19140a6800b000a 0x4420e8009000e 0x199c009805d00ca 0x182c001800d001e)) (q (w 0x182c0b680190c3a 0x600080038036 0x191430e80290c15 0x14ec00180190002) (w 0x36 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h23 h24 h32 h48 h55 h59 h61 h95 h96 h97 h108 h112 h120
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u32 (R u24 (R u23 Z1184 23) 24) 32)
  have u20 := (R u32 (R u24 (R u23 Z1187 23) 24) 32)
  have u8 := (R u32 (R u24 (R u23 Z1190 23) 24) 32)
  have u56 := (R u32 (R u24 (R u23 Z1191 23) 24) 32)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u72 := (R (R (R Z3914 u8 8) u56 56) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1341,(R u63 Z2402 63),Z3965⟩,⟨(R (R u72 Z400 72) u88 88),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2964 u123 123) u125 125),(R (R u72 Z400 72) u88 88)⟩,⟨Z612,(R u98 Z1936 98),Z3462,Z612⟩,⟨(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50),Z2170,Z3763,(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1406 32),Z2610,Z4049⟩,⟨(R u65 Z447 65),Z1779,Z3003,(R u65 Z447 65)⟩,⟨Z646,(R Z1983 u55 55),Z3553,Z646⟩,⟨(R u23 Z1037 23),(R (R u108 Z2270 108) u112 112),Z3813,(R u23 Z1037 23)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1470 u31 31) u61 61),(R (R Z2696 u114 114) u120 120),Z4118⟩,⟨Z524,(R u108 (R u98 Z1836 98) 108),(R (R Z3200 u61 61) u64 64),Z524⟩,⟨Z719,Z2067,Z3616,Z719⟩,⟨Z1236,(R (R Z2326 u111 111) u125 125),Z3866,Z1236⟩⟩,⟨⟨Z315,(R Z1525 u22 22),Z2788,Z4161⟩,⟨Z548,Z1887,Z3327,Z548⟩,⟨Z777,Z2109,Z3688,Z777⟩,⟨Z1280,Z2374,Z3929,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1355,(R (R u48 Z2459 48) u64 64),Z3976⟩,⟨(R (R u72 Z404 72) u88 88),(R u98 Z1736 98),Z2969,(R (R u72 Z404 72) u88 88)⟩,⟨Z624,(R u98 Z1943 98),Z3467,Z624⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2196 u59 59),Z3774,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u72 Z172 72),Z1423,Z2623,Z4059⟩,⟨Z455,Z1791,Z3071,Z455⟩,⟨Z654,(R Z2006 u111 111),Z3572,Z654⟩,⟨Z1059,Z2283,Z3830,Z1059⟩⟩,⟨⟨(R u65 Z233 65),Z1478,(R (R Z2724 u55 55) u61 61),Z4122⟩,⟨Z530,(R u108 (R u98 Z1840 98) 108),(R (R Z3226 u125 125) u128 128),Z530⟩,⟨Z724,Z2080,Z3632,Z724⟩,⟨Z1247,(R u48 Z2331 48),Z3875,Z1247⟩⟩,⟨⟨(R u23 Z319 23),Z1545,Z2912,(R u23 Z319 23)⟩,⟨Z555,Z1894,Z3337,Z555⟩,⟨(R u32 Z783 32),(R Z2115 u97 97),Z3704,(R u32 Z783 32)⟩,⟨(R u18 Z1290 18),(R Z2378 u112 112),Z3939,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1367 u31 31) u59 59),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4034⟩,⟨(R u1 Z417 1),Z1751,(R Z2989 u50 50),(R u1 Z417 1)⟩,⟨Z631,(R u98 Z1950 98),Z3493,Z631⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z2222 u111 111) u123 123),Z3792,(R (R Z941 u17 17) u20 20)⟩⟩,⟨⟨(R Z191 u66 66),Z1430,(R (R Z2645 u119 119) u123 123),Z4064⟩,⟨(R Z509 u66 66),(R Z1796 u97 97),(R (R (R Z3096 u44 44) u59 59) u64 64),(R Z509 u66 66)⟩,⟨Z664,Z2011,Z3582,Z664⟩,⟨(R u82 Z1109 82),(R Z2300 u61 61),Z3841,(R u82 Z1109 82)⟩⟩,⟨⟨Z244,(R u32 Z1501 32),(R (R Z2748 u119 119) u125 125),Z4131⟩,⟨Z536,Z1866,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z536⟩,⟨(R Z748 u31 31),Z2091,Z3642,(R Z748 u31 31)⟩,⟨(R Z1259 u17 17),(R u48 Z2343 48),Z3883,(R Z1259 u17 17)⟩⟩,⟨⟨(R u72 Z330 72),(R u127 (R u95 Z1592 95) 127),Z2932,(R u72 Z330 72)⟩,⟨Z559,(R Z1903 u97 97),Z3424,Z559⟩,⟨(R u48 Z790 48),(R u108 (R u98 Z2145 98) 108),Z3735,(R u48 Z790 48)⟩,⟨(R u18 Z1305 18),(R u63 (R u48 Z2388 48) 63),Z3949,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 Z1395 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4044⟩,⟨(R u1 Z424 1),(R Z1768 u33 33),Z2994,(R u1 Z424 1)⟩,⟨Z638,Z1965,Z3500,Z638⟩,⟨(R (R Z964 u81 81) u87 87),(R u108 Z2258 108),Z3803,(R (R Z964 u81 81) u87 87)⟩⟩,⟨⟨(R u1 Z207 1),Z1452,(R (R (R Z2670 u20 20) u50 50) u56 56),(R (R Z4110 u56 56) u120 120)⟩,⟨Z517,(R u34 Z1811 34),Z3177,Z517⟩,⟨Z671,(R u72 Z2041 72),Z3596,Z671⟩,⟨(R u24 (R u23 Z1132 23) 24),Z2320,Z3854,(R u24 (R u23 Z1132 23) 24)⟩⟩,⟨⟨(R u72 Z288 72),Z1510,Z2753,Z4156⟩,⟨Z543,Z1880,Z3321,Z543⟩,⟨(R u95 Z758 95),Z2100,Z3670,(R u95 Z758 95)⟩,⟨Z1268,Z2362,Z3919,Z1268⟩⟩,⟨⟨Z341,(R u32 (R u24 Z1617 24) 32),(R (R Z2938 u59 59) u61 61),Z341⟩,⟨(R Z590 u44 44),(R u34 Z1911 34),Z3441,(R Z590 u44 44)⟩,⟨(R u72 Z805 72),(R u108 (R u98 Z2154 98) 108),Z3758,(R u72 Z805 72)⟩,⟨(R u82 Z1323 82),(R u63 Z2396 63),(R (R Z3957 u56 56) u120 120),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1343,(R u48 Z2450 48),Z3969⟩,⟨(R u72 Z401 72),(R u34 Z1720 34),Z2965,(R u72 Z401 72)⟩,⟨Z618,(R u98 Z1937 98),Z3463,Z618⟩,⟨(R u82 Z906 82),(R (R Z2191 u44 44) u59 59),Z3764,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1407 32),(R (R Z2615 u55 55) u59 59),Z4053⟩,⟨(R u65 Z449 65),Z1780,Z3004,(R u65 Z449 65)⟩,⟨Z648,(R Z1984 u55 55),Z3559,Z648⟩,⟨(R u23 Z1038 23),(R (R u108 Z2271 108) u112 112),Z3816,(R u23 Z1038 23)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1471 u31 31) u61 61),(R (R Z2699 u114 114) u120 120),Z4119⟩,⟨Z525,(R u98 Z1837 98),(R (R Z3201 u61 61) u64 64),Z525⟩,⟨Z720,Z2074,Z3618,Z720⟩,⟨Z1239,(R (R Z2328 u111 111) u125 125),Z3868,Z1239⟩⟩,⟨⟨(R u23 Z316 23),Z1533,Z2799,(R (R Z4162 u56 56) u120 120)⟩,⟨Z550,Z1888,Z3328,Z550⟩,⟨Z778,(R Z2111 u97 97),Z3689,Z778⟩,⟨(R Z1282 u81 81),Z2375,Z3930,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1363 u31 31) u59 59),(R (R u48 (R Z2460 u44 44) 48) u64 64),(R (R Z3977 u56 56) u120 120)⟩,⟨(R (R u72 Z405 72) u88 88),(R u98 Z1739 98),Z2972,(R (R u72 Z405 72) u88 88)⟩,⟨Z626,(R u98 Z1944 98),Z3488,Z626⟩,⟨Z917,(R u108 Z2198 108),Z3784,Z917⟩⟩,⟨⟨Z175,Z1424,Z2624,Z4060⟩,⟨Z486,Z1792,(R (R (R Z3092 u44 44) u59 59) u64 64),Z486⟩,⟨Z657,(R (R Z2008 u111 111) u119 119),Z3575,Z657⟩,⟨Z1069,Z2285,Z3835,Z1069⟩⟩,⟨⟨(R u65 Z237 65),(R u95 Z1484 95),(R (R Z2726 u55 55) u61 61),Z4123⟩,⟨Z531,(R u98 Z1841 98),(R (R Z3227 u125 125) u128 128),Z531⟩,⟨Z729,Z2083,Z3635,Z729⟩,⟨Z1248,(R u48 Z2332 48),Z3880,Z1248⟩⟩,⟨⟨(R u23 Z320 23),Z1546,Z2920,(R u23 Z320 23)⟩,⟨Z556,Z1898,Z3339,Z556⟩,⟨(R u48 Z784 48),(R u34 Z2122 34),Z3719,(R u48 Z784 48)⟩,⟨(R u18 Z1293 18),(R Z2379 u112 112),Z3940,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1381,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4038⟩,⟨(R u1 Z420 1),Z1754,(R Z2990 u50 50),(R u1 Z420 1)⟩,⟨Z632,Z1955,Z3495,Z632⟩,⟨Z951,(R u108 Z2252 108),Z3794,Z951⟩⟩,⟨⟨Z194,Z1440,(R (R Z2646 u119 119) u123 123),Z4103⟩,⟨(R Z510 u66 66),Z1799,(R u108 Z3111 108),(R Z510 u66 66)⟩,⟨Z665,(R u48 Z2013 48),Z3589,Z665⟩,⟨(R u82 Z1119 82),(R Z2302 u61 61),Z3847,(R u82 Z1119 82)⟩⟩,⟨⟨(R u72 Z275 72),(R u32 Z1503 32),(R (R Z2750 u119 119) u125 125),Z4132⟩,⟨Z539,Z1867,Z3317,Z539⟩,⟨(R Z749 u31 31),Z2093,Z3644,(R Z749 u31 31)⟩,⟨(R Z1260 u17 17),(R u48 Z2345 48),Z3884,(R Z1260 u17 17)⟩⟩,⟨⟨(R u72 Z331 72),(R u127 (R u95 Z1595 95) 127),(R (R Z2933 u59 59) u61 61),(R u72 Z331 72)⟩,⟨Z560,Z1905,Z3427,Z560⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z2148 98),Z3739,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u18 Z1306 18),(R u63 (R u48 Z2390 48) 63),Z3950,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 Z1400 32),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4045⟩,⟨(R u65 Z440 65),(R Z1769 u33 33),Z2995,(R u65 Z440 65)⟩,⟨Z640,Z1971,Z3524,Z640⟩,⟨(R u82 Z1000 82),(R u108 Z2259 108),Z3806,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1453,(R (R (R Z2673 u20 20) u50 50) u56 56),Z4111⟩,⟨Z518,(R u98 Z1826 98),Z3195,Z518⟩,⟨Z690,(R u72 Z2044 72),Z3602,Z690⟩,⟨(R u24 (R u23 Z1135 23) 24),(R (R Z2323 u111 111) u125 125),Z3858,(R u24 (R u23 Z1135 23) 24)⟩⟩,⟨⟨(R u72 Z289 72),(R u32 Z1512 32),(R (R (R Z2776 u22 22) u50 50) u56 56),Z4157⟩,⟨Z545,Z1881,Z3323,Z545⟩,⟨(R u95 Z764 95),Z2102,Z3680,(R u95 Z764 95)⟩,⟨Z1271,Z2363,Z3923,Z1271⟩⟩,⟨⟨Z344,(R u32 Z1618 32),(R (R Z2959 u123 123) u125 125),Z344⟩,⟨(R u108 Z598 108),(R u34 Z1916 34),Z3445,(R u108 Z598 108)⟩,⟨(R u72 Z808 72),(R u108 (R u98 Z2157 98) 108),Z3759,(R u72 Z808 72)⟩,⟨(R u82 Z1331 82),(R u63 Z2398 63),Z3959,(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1344,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3971⟩,⟨(R (R u72 Z402 72) u88 88),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2966,(R (R u72 Z402 72) u88 88)⟩,⟨Z621,(R u98 Z1938 98),Z3464,Z621⟩,⟨(R u82 Z907 82),(R (R Z2193 u44 44) u59 59),Z3765,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1413 32),(R (R Z2616 u55 55) u59 59),Z4054⟩,⟨(R u65 Z450 65),Z1789,(R Z3015 u114 114),(R u65 Z450 65)⟩,⟨Z651,Z1997,Z3560,Z651⟩,⟨(R u23 Z1039 23),(R (R u108 Z2275 108) u112 112),Z3817,(R u23 Z1039 23)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1473 u31 31) u61 61),Z2700,(R (R Z4120 u56 56) u120 120)⟩,⟨Z528,(R u98 Z1838 98),(R (R Z3224 u125 125) u128 128),Z528⟩,⟨Z721,Z2076,Z3619,Z721⟩,⟨Z1242,Z2329,Z3873,Z1242⟩⟩,⟨⟨(R u23 Z317 23),Z1535,(R (R Z2802 u114 114) u120 120),(R (R Z4163 u56 56) u120 120)⟩,⟨Z551,Z1892,Z3333,Z551⟩,⟨(R u32 Z780 32),(R Z2112 u97 97),Z3691,(R u32 Z780 32)⟩,⟨(R Z1283 u81 81),(R Z2376 u112 112),(R (R Z3936 u56 56) u120 120),(R Z1283 u81 81)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1364 u31 31) u59 59),Z2488,Z3979⟩,⟨Z406,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2977,Z406⟩,⟨Z628,(R u98 Z1948 98),Z3489,Z628⟩,⟨(R u23 Z934 23),(R u108 Z2200 108),Z3787,(R u23 Z934 23)⟩⟩,⟨⟨(R u72 Z184 72),Z1428,(R (R Z2641 u119 119) u123 123),(R (R Z4061 u56 56) u120 120)⟩,⟨Z497,(R Z1794 u97 97),(R (R Z3093 u59 59) u64 64),Z497⟩,⟨Z659,(R (R Z2009 u111 111) u119 119),Z3577,Z659⟩,⟨(R (R Z1070 u81 81) u87 87),(R Z2297 u61 61),Z3837,(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1498 u125 125),Z2732,Z4127⟩,⟨Z532,Z1852,(R Z3228 u125 125),Z532⟩,⟨Z735,(R Z2088 u33 33),Z3639,Z735⟩,⟨Z1251,(R u48 Z2333 48),Z3881,Z1251⟩⟩,⟨⟨(R Z322 u8 8),(R Z1547 u96 96),Z2921,(R Z322 u8 8)⟩,⟨Z557,(R Z1900 u97 97),Z3341,Z557⟩,⟨(R u48 (R u32 Z787 32) 48),(R u34 Z2125 34),Z3722,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u18 Z1297 18),(R Z2381 u112 112),Z3944,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1391 u123 123),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4039⟩,⟨(R u1 Z421 1),Z1763,(R Z2991 u50 50),(R u1 Z421 1)⟩,⟨Z633,Z1958,Z3496,Z633⟩,⟨Z952,(R u108 Z2253 108),Z3800,Z952⟩⟩,⟨⟨(R u1 Z205 1),(R Z1441 u96 96),Z2647,Z4104⟩,⟨Z512,(R u34 Z1800 34),(R u108 Z3117 108),Z512⟩,⟨Z669,(R u48 Z2016 48),Z3591,Z669⟩,⟨(R u82 Z1120 82),Z2307,Z3848,(R u82 Z1120 82)⟩⟩,⟨⟨(R u72 Z277 72),(R u32 Z1504 32),(R Z2751 u125 125),Z4153⟩,⟨Z541,(R Z1875 u33 33),Z3318,Z541⟩,⟨(R u95 Z753 95),Z2096,Z3665,(R u95 Z753 95)⟩,⟨Z1264,Z2354,Z3885,Z1264⟩⟩,⟨⟨(R u72 Z333 72),(R u127 (R u95 Z1598 95) 127),(R (R Z2934 u59 59) u61 61),(R u72 Z333 72)⟩,⟨Z565,(R u34 Z1906 34),Z3434,Z565⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z2151 98),Z3745,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u82 Z1316 82),(R u63 (R u48 Z2392 48) 63),Z3951,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u32 Z1401 32),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4046 u56 56) u120 120)⟩,⟨(R u65 Z443 65),Z1777,Z2997,(R u65 Z443 65)⟩,⟨Z643,(R Z1979 u55 55),Z3540,Z643⟩,⟨(R u82 Z1012 82),(R u108 Z2265 108),Z3809,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1464,Z2681,Z4112⟩,⟨Z519,(R u108 (R u98 Z1827 98) 108),Z3196,Z519⟩,⟨Z695,Z2064,Z3613,Z695⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2324 u111 111),Z3860,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨Z300,(R u32 Z1513 32),(R (R (R Z2779 u22 22) u50 50) u56 56),(R (R Z4158 u56 56) u120 120)⟩,⟨Z546,Z1882,Z3324,Z546⟩,⟨(R u95 Z767 95),Z2103,Z3684,(R u95 Z767 95)⟩,⟨Z1273,Z2364,Z3924,Z1273⟩⟩,⟨⟨(R Z352 u87 87),(R u32 (R u24 Z1620 24) 32),(R (R Z2960 u123 123) u125 125),(R Z352 u87 87)⟩,⟨(R u108 Z600 108),(R u34 Z1924 34),Z3452,(R u108 Z600 108)⟩,⟨(R u72 Z814 72),(R u108 (R u98 Z2158 98) 108),Z3760,(R u72 Z814 72)⟩,⟨(R u82 Z1332 82),(R u63 Z2399 63),Z3960,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1349,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3975⟩,⟨(R (R u72 Z403 72) u88 88),(R u98 Z1735 98),Z2968,(R (R u72 Z403 72) u88 88)⟩,⟨Z622,(R u98 Z1942 98),Z3465,Z622⟩,⟨(R u82 Z910 82),(R (R Z2195 u44 44) u59 59),Z3773,(R u82 Z910 82)⟩⟩,⟨⟨Z139,(R Z1418 u20 20),(R (R Z2620 u55 55) u59 59),Z4055⟩,⟨(R u65 Z452 65),Z1790,(R Z3017 u114 114),(R u65 Z452 65)⟩,⟨Z653,(R (R Z2005 u111 111) u119 119),Z3561,Z653⟩,⟨(R (R Z1048 u17 17) u22 22),Z2276,Z3823,(R (R Z1048 u17 17) u22 22)⟩⟩,⟨⟨(R u65 Z232 65),(R u95 Z1474 95),(R (R Z2722 u55 55) u61 61),Z4121⟩,⟨Z529,(R u108 (R u98 Z1839 98) 108),(R (R Z3225 u125 125) u128 128),Z529⟩,⟨Z722,Z2077,Z3620,Z722⟩,⟨Z1245,(R u48 Z2330 48),Z3874,Z1245⟩⟩,⟨⟨Z318,Z1536,(R (R Z2805 u114 114) u120 120),(R (R Z4164 u56 56) u120 120)⟩,⟨Z554,Z1893,Z3335,Z554⟩,⟨(R u48 Z781 48),(R Z2114 u97 97),Z3697,(R u48 Z781 48)⟩,⟨Z1288,(R Z2377 u112 112),Z3938,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1366 u31 31) u59 59),Z2499,Z3980⟩,⟨(R u1 Z411 1),Z1746,Z2978,(R u1 Z411 1)⟩,⟨Z630,(R u98 Z1949 98),Z3491,Z630⟩,⟨(R u23 Z935 23),(R u108 Z2205 108),Z3789,(R u23 Z935 23)⟩⟩,⟨⟨(R u72 Z185 72),Z1429,(R (R Z2642 u119 119) u123 123),Z4063⟩,⟨Z498,(R Z1795 u97 97),(R (R (R Z3094 u44 44) u59 59) u64 64),Z498⟩,⟨Z663,(R (R Z2010 u111 111) u119 119),Z3579,Z663⟩,⟨(R u82 Z1107 82),(R Z2299 u61 61),Z3840,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1500,(R (R Z2747 u119 119) u125 125),(R (R Z4129 u56 56) u120 120)⟩,⟨Z534,Z1854,(R Z3229 u128 128),Z534⟩,⟨(R Z747 u31 31),(R Z2089 u33 33),Z3641,(R Z747 u31 31)⟩,⟨Z1254,(R u48 Z2341 48),Z3882,Z1254⟩⟩,⟨⟨(R u72 Z328 72),(R Z1548 u96 96),Z2922,(R u72 Z328 72)⟩,⟨Z558,(R Z1901 u97 97),Z3388,Z558⟩,⟨(R u32 Z789 32),(R u34 Z2134 34),Z3733,(R u32 Z789 32)⟩,⟨(R u18 Z1303 18),(R u63 (R u48 Z2385 48) 63),Z3945,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1394,Z2525,Z4040⟩,⟨(R u1 Z423 1),Z1764,Z2992,(R u1 Z423 1)⟩,⟨Z634,Z1959,Z3498,Z634⟩,⟨Z963,(R u108 Z2257 108),Z3801,Z963⟩⟩,⟨⟨(R u1 Z206 1),Z1447,Z2655,Z4108⟩,⟨Z513,(R u34 Z1802 34),(R (R Z3119 u123 123) u128 128),Z513⟩,⟨Z670,(R (R Z2034 u8 8) u56 56),Z3595,Z670⟩,⟨(R u24 (R u23 Z1130 23) 24),Z2311,Z3849,(R u24 (R u23 Z1130 23) 24)⟩⟩,⟨⟨(R u72 Z287 72),Z1506,(R (R Z2752 u119 119) u125 125),(R (R Z4154 u56 56) u120 120)⟩,⟨Z542,(R Z1877 u33 33),Z3319,Z542⟩,⟨(R u95 Z756 95),Z2097,Z3668,(R u95 Z756 95)⟩,⟨Z1265,Z2361,Z3886,Z1265⟩⟩,⟨⟨(R u72 Z335 72),(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R Z2935 u59 59) u61 61),(R u72 Z335 72)⟩,⟨(R Z588 u44 44),(R u34 Z1910 34),Z3439,(R Z588 u44 44)⟩,⟨Z804,(R u98 Z2152 98),Z3756,Z804⟩,⟨(R u82 Z1319 82),(R u63 Z2394 63),Z3956,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1404,Z2594,Z4048⟩,⟨(R u65 Z446 65),Z1778,Z2998,(R u65 Z446 65)⟩,⟨Z645,(R Z1982 u55 55),Z3543,Z645⟩,⟨Z1023,(R u108 Z2269 108),Z3810,Z1023⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1469 u31 31) u61 61),Z2682,Z4113⟩,⟨Z522,(R u98 Z1828 98),(R (R Z3199 u61 61) u64 64),Z522⟩,⟨Z718,Z2065,Z3614,Z718⟩,⟨Z1235,(R (R Z2325 u111 111) u125 125),Z3861,Z1235⟩⟩,⟨⟨(R u23 Z314 23),(R u32 Z1516 32),Z2787,Z4160⟩,⟨Z547,Z1886,Z3325,Z547⟩,⟨(R Z772 u111 111),Z2106,Z3686,(R Z772 u111 111)⟩,⟨Z1277,Z2365,Z3928,Z1277⟩⟩,⟨⟨(R u72 Z383 72),(R u32 (R u24 Z1623 24) 32),(R (R Z2961 u123 123) u125 125),(R u72 Z383 72)⟩,⟨(R u108 Z606 108),(R u98 Z1932 98),Z3460,(R u108 Z606 108)⟩,⟨(R (R Z826 u96 96) u112 112),(R u98 Z2160 98),Z3762,(R (R Z826 u96 96) u112 112)⟩,⟨(R u82 Z1334 82),(R u63 Z2401 63),Z3964,(R u82 Z1334 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
