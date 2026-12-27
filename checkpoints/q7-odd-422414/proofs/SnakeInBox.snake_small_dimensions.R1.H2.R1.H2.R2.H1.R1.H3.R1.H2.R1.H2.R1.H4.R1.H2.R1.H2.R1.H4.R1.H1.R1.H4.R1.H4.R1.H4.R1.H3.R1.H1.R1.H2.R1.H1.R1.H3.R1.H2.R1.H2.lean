import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2574920 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11812552846) (lf 1540279456911474710) (lf 3359031)) (node (lf 1302671) (lf 31339772715033) (lf 1585320401323098192) (lf 3424633)) (node (lf 120407194820747) (lf 139101174472877) (lf 24562761830) (lf 133051511095326)) (node (lf 1417379) (lf 14698504331) (lf 1711436585662906428) (lf 1785923))) (node (node (lf 4764852231) (lf 1466419) (lf 123709622395033) (lf 3522881)) (node (lf 10403111059) (lf 136901614297241) (lf 893029) (lf 9664380944)) (node (lf 1302559) (lf 12953526449) (lf 134156727894194) (lf 15435874339)) (node (lf 12282290311) (lf 14966939791) (lf 17249050873) (lf 15033172054))) (node (node (lf 900812294115631238) (lf 8929061900174174208146) (lf 999919527894007962) (lf 3277149)) (node (lf 47832447049751) (lf 103916399648939) (lf 127558852821158) (lf 123155503644696)) (node (lf 15100797085) (lf 1679561) (lf 139104664576181) (lf 15369420854)) (node (lf 15637815465) (lf 14027399313) (lf 3514795) (lf 15033213024))) (node (node (lf 1171471) (lf 1396146674501828630) (lf 139103322218709) (lf 3285391)) (node (lf 7969822186296669536392) (lf 68723570860061) (lf 15839543498) (lf 10469900316)) (node (lf 1008893188419813520) (lf 5973352521) (lf 13872496542763149099064) (lf 136351925076026)) (node (lf 3020251149) (lf 7852433491) (lf 3440927) (lf 15435956326)))) (node (node (node (lf 1597575) (lf 35737416605713) (lf 53332287348821) (lf 3522871)) (node (lf 14026940553) (lf 66524816023605) (lf 1585320401323098192) (lf 3219847)) (node (lf 6862900449933387776138) (lf 9298023808193998979228) (lf 7584161873) (lf 12215148598)) (node (lf 1876137) (lf 6241787981) (lf 141304224719037) (lf 1876035))) (node (node (lf 13355786375) (lf 102816619602099) (lf 1008925627771322520) (lf 3227973)) (node (lf 14161240211) (lf 106115288604825) (lf 1941733) (lf 133050571571216)) (node (lf 157232243326990) (lf 1597507) (lf 68727597867123) (lf 16241279011)) (node (lf 8486322021408760414342) (lf 122059750981774) (lf 17249018049) (lf 917590))) (node (node (lf 1812062219) (lf 7852204085) (lf 68725987057693) (lf 3440993)) (node (lf 87421443301511) (lf 103366643826858) (lf 1908841) (lf 136349643374616)) (node (lf 12953313425) (lf 1876173) (lf 9298276040563618513076) (lf 136351656640566)) (node (lf 1342096881098178570) (lf 63227757764691) (lf 3244303) (lf 133055940280416))) (node (node (lf 9731956875) (lf 101717107957911) (lf 139103322218653) (lf 3359091)) (node (lf 32437673615371) (lf 106115557187765) (lf 129757540335786) (lf 10940039198)) (node (lf 319523) (lf 99135754527527676485877768) (lf 136905641238713) (lf 12885606464)) (node (lf 7315365933) (lf 7852499029) (lf 3178789) (lf 16241279088)))) (node (node (node (lf 1335443) (lf 62126769446953) (lf 66526426882073) (lf 3506491)) (node (lf 1812111379) (lf 106115288719541) (lf 1859683) (lf 3506557)) (node (lf 1286173) (lf 175926223011896) (lf 13577312604388730732592) (lf 1335363)) (node (lf 1026919682631073954) (lf 14832738507) (lf 139104127525053) (lf 917571))) (node (node (lf 11208417415) (lf 133603213615283) (lf 121510733439131) (lf 3342663)) (node (lf 99516339658901) (lf 9150418326558640242840) (lf 7047274535) (lf 10939990040)) (node (lf 10671546511) (lf 1630403) (lf 68727597867061) (lf 102266795671606)) (node (lf 3288670217) (lf 62128917192781) (lf 3187075) (lf 15034171488))) (node (node (lf 13624270987) (lf 12685058227) (lf 123709890977997) (lf 3539297)) (node (lf 100615985488007) (lf 1548349) (lf 136904835915977) (lf 102265050841116)) (node (lf 12953297049) (lf 56629748359175) (lf 2039929) (lf 13087752250)) (node (lf 12550774955) (lf 120410819158163) (lf 3424537) (lf 15436914790))) (node (node (lf 10671497359) (lf 101167352037526) (lf 9298167940976408625308) (lf 3506547)) (node (lf 102814874558611) (lf 103916399665309) (lf 68727060930605) (lf 10603749406)) (node (lf 1368227) (lf 14564335817) (lf 1153058410180837560) (lf 15369502784)) (node (lf 12685025453) (lf 14832804051) (lf 3326245) (lf 138554706460786)))) (node (node (node (lf 1006706695) (lf 12953460905) (lf 53332287234073) (lf 3408193)) (node (lf 10134659219) (lf 106115288719513) (lf 8929260084949279064226) (lf 100065222246416)) (node (lf 12684861595) (lf 106115557171377) (lf 1666395641519816754) (lf 1785891)) (node (lf 11342766215) (lf 15906611405) (lf 1153060608667254972) (lf 16643981379))) (node (node (lf 22541666230281) (lf 133602945163411) (lf 120410684874907) (lf 3424599)) (node (lf 30238650343447) (lf 1414163272303001642) (lf 128108608643271) (lf 10201096216)) (node (lf 999886538786652302) (lf 11953940565911115726914) (lf 139104933028083) (lf 12214517814)) (node (lf 11342766217) (lf 62128917192721) (lf 3326211) (lf 1785968))) (node (node (lf 7453250302387237781643) (lf 16443220149) (lf 121510733455517) (lf 3342691)) (node (lf 10330573011789929414664) (lf 68723839311931) (lf 15906660555) (lf 14631010332)) (node (lf 15101075613) (lf 15503777927) (lf 66527500640313) (lf 15369453626)) (node (lf 1400971) (lf 1089987672217763986) (lf 3391773) (lf 16242221170))) (node (node (lf 1171595) (lf 66524279136309) (lf 14967070879) (lf 3342709)) (node (lf 120409073885339) (lf 139100906021021) (lf 16980484269) (lf 123155906297886)) (node (lf 368681) (lf 14698520779) (lf 68727329366109) (lf 136352327729216)) (node (lf 11879669903) (lf 16443449557) (lf 3244331) (lf 11879669903))))) (node (node (node (node (lf 1138823) (lf 11812520078) (lf 1540279456911376406) (lf 3408183)) (node (lf 1187857) (lf 66524279136297) (lf 193520556802136) (lf 3449251)) (node (lf 120409073901723) (lf 139101174472861) (lf 7584194665) (lf 136350046027806)) (node (lf 1482915) (lf 1663115) (lf 1711436585126035516) (lf 1786051))) (node (node (lf 2617434119) (lf 32439284441139) (lf 136904298930329) (lf 3547567)) (node (lf 12013723795) (lf 106115288703129) (lf 958565) (lf 14630912016)) (node (lf 1288046537603203086) (lf 17248559289) (lf 134156727763122) (lf 15436374118)) (node (lf 15503646887) (lf 14966907023) (lf 17249050849) (lf 827478))) (node (node (lf 1138699) (lf 1482805) (lf 1810525) (lf 3318163)) (node (lf 84023517438318590189256710) (lf 103916399648923) (lf 1044962122311188646) (lf 126454038577176)) (node (lf 10671562897) (lf 1745097) (lf 134706483601589) (lf 126456051843126)) (node (lf 15637881001) (lf 15101206673) (lf 3547567) (lf 15369764960))) (node (node (lf 17043571204107) (lf 1396146674501730326) (lf 123709890928797) (lf 3375473)) (node (lf 1269787) (lf 35738221912093) (lf 15839543466) (lf 133051376877596)) (node (lf 1008911880251736208) (lf 7047094345) (lf 1693419987324829752) (lf 138550948364346)) (node (lf 7315234859) (lf 6241853525) (lf 3473695) (lf 133056342933606)))) (node (node (node (lf 1204363) (lf 62126769446957) (lf 53332287348809) (lf 3359035)) (node (lf 14027202705) (lf 66524816023593) (lf 141302345474265) (lf 3375485)) (node (lf 8043492070650799079562) (lf 1581121) (lf 7584161841) (lf 12483584058)) (node (lf 1482925) (lf 5436448781) (lf 141304224653501) (lf 1876163))) (node (node (lf 10134610055) (lf 100617462112403) (lf 122610379350227) (lf 3260741)) (node (lf 14161436819) (lf 136902151184553) (lf 2007269) (lf 136349106503696)) (node (lf 10671579287) (lf 581699) (lf 66528306159701) (lf 16241680498)) (node (lf 1384489) (lf 122059750949006) (lf 17248821441) (lf 16241279062))) (node (node (lf 2885902347) (lf 4094074901) (lf 12839366271999003951132) (lf 3473761)) (node (lf 100615985504407) (lf 103366643826842) (lf 66528037642343) (lf 86871887822876)) (node (lf 15100797073) (lf 1876181) (lf 9150688575524852891828) (lf 138550679928886)) (node (lf 12550774955) (lf 63227757748243) (lf 3457297) (lf 136354475212896))) (node (node (lf 9731956871) (lf 100617327796375) (lf 139103053717661) (lf 3391859)) (node (lf 10404224881745549475850) (lf 106115557187757) (lf 15168258218) (lf 100066161770526)) (node (lf 352291) (lf 14027399367) (lf 141303956185273) (lf 14631305280)) (node (lf 11879686315) (lf 6241820693) (lf 3195173) (lf 16643981424)))) (node (node (node (lf 1597587) (lf 62126769446929) (lf 66526963769429) (lf 3522875)) (node (lf 5570224147) (lf 101717107974297) (lf 13060754226330580041762) (lf 3539325)) (node (lf 51129237069845) (lf 175926223011888) (lf 1990771) (lf 1597603)) (node (lf 1368103) (lf 15906480331) (lf 1153060609204256988) (lf 1597552))) (node (node (lf 13355901063) (lf 133602810945683) (lf 121510733373595) (lf 3424585)) (node (lf 954862087519248530) (lf 9150449853405299277976) (lf 57731273252903) (lf 100065759117336)) (node (lf 14966579351) (lf 1663171) (lf 112434528969722038816768052) (lf 105565330604086)) (node (lf 7046766601) (lf 53331750395921) (lf 3195139) (lf 1785957))) (node (node (lf 11476885643) (lf 16443154611) (lf 139103322218715) (lf 3162467)) (node (lf 711652314142883974) (lf 35738222026805) (lf 136904835915945) (lf 105563585773596)) (node (lf 15100780697) (lf 12027736542807803314182) (lf 66528306077785) (lf 12482953274)) (node (lf 11611234443) (lf 133604958691475) (lf 3490073) (lf 917605))) (node (node (lf 1187983) (lf 100617260679318) (lf 15101321435) (lf 3539315)) (node (lf 120407060603027) (lf 139100906021045) (lf 13429734148748914294828) (lf 13087522846)) (node (lf 1400995) (lf 15638077641) (lf 1121530463204868280) (lf 126456722931776)) (node (lf 15906250925) (lf 16443416787) (lf 3211559) (lf 15906250925)))) (node (node (node (lf 2617319431) (lf 11879653521) (lf 66526963769369) (lf 3440961)) (node (lf 10403094675) (lf 136902151184567) (lf 1876069) (lf 102264245534736)) (node (lf 14832345243) (lf 12953559217) (lf 1666395641519685682) (lf 1786019)) (node (lf 15503532199) (lf 15906480269) (lf 1139544861982818492) (lf 16644595832))) (node (node (lf 40133852274697) (lf 133603213598867) (lf 999920078253867210) (lf 3490135)) (node (lf 47830836387863) (lf 1414163272303001626) (lf 128108608643239) (lf 13087473688)) (node (lf 10671595673) (lf 1646787) (lf 136905641320661) (lf 14631223350)) (node (lf 15637749927) (lf 15101206733) (lf 3350935) (lf 16242131058))) (node (node (lf 42333143965709) (lf 9002857885867424759956) (lf 139103053766861) (lf 3309933)) (node (lf 10330573028832560988180) (lf 68723570860085) (lf 15906660523) (lf 123155772080156)) (node (lf 12953264273) (lf 1035937878814244998) (lf 1693419988130267224) (lf 126456320278586)) (node (lf 12550758539) (lf 1089990970752647314) (lf 3490077) (lf 16643981413))) (node (node (lf 10671480967) (lf 35737953558569) (lf 1826975) (lf 3252619)) (node (lf 102815008776339) (lf 106115557138589) (lf 15906480301) (lf 15369224222)) (node (lf 434221) (lf 1679563) (lf 68727329235005) (lf 138551351017536)) (node (lf 11879637135) (lf 16443482325) (lf 3309867) (lf 11879637135))))) (node (node (node (node (lf 1204359) (lf 11409866894) (lf 1540278906820018198) (lf 3424567)) (node (lf 10035389090457605750792) (lf 66524279136281) (lf 193520556802128) (lf 3539321)) (node (lf 120409073868947) (lf 7084401006900703232156) (lf 7584194641) (lf 138549069316126)) (node (lf 1417385) (lf 14698504331) (lf 141304224719085) (lf 15033172035))) (node (node (lf 4764917767) (lf 63225878470707) (lf 136903761928345) (lf 3178821)) (node (lf 14161207443) (lf 136902151184565) (lf 1876195) (lf 126453501706256)) (node (lf 157232243359766) (lf 17248559281) (lf 133605831098546) (lf 917539)) (node (lf 15503515783) (lf 122059750981830) (lf 17249050817) (lf 1876054))) (node (node (lf 1006739467) (lf 3825639475) (lf 68725987057749) (lf 3375457)) (node (lf 87421443301523) (lf 102816351084699) (lf 127558852591782) (lf 10201464856)) (node (lf 12953313433) (lf 1876169) (lf 139104933028021) (lf 12214730806)) (node (lf 15637749897) (lf 1008921229187940496) (lf 3383707) (lf 126458870415456))) (node (node (lf 1215980696489771014) (lf 1396146124410372118) (lf 139103322218701) (lf 3457393)) (node (lf 32437673631771) (lf 68723839311917) (lf 129757540335786) (lf 136349911810076)) (node (lf 1008911880251703440) (lf 5436416009) (lf 141303956283625) (lf 12885450816)) (node (lf 4094042157) (lf 7852466261) (lf 3490079) (lf 136354877866086)))) (node (node (node (lf 1335435) (lf 62125695672337) (lf 66526963769431) (lf 3391803)) (node (lf 1204243) (lf 66524816023577) (lf 17248821457) (lf 3391869)) (node (lf 8043618171440365453450) (lf 35738222010417) (lf 7583965233) (lf 12885426211)) (node (lf 1876141) (lf 7315628109) (lf 139104664527069) (lf 15435874371))) (node (node (lf 11208351879) (lf 133602945179827) (lf 122610379350219) (lf 3293509)) (node (lf 1220629) (lf 136901614182553) (lf 1892455) (lf 85772107743256)) (node (lf 10671579279) (lf 680003) (lf 68727329415221) (lf 16644333688)) (node (lf 3825541159) (lf 122059348295822) (lf 1157563659344150720) (lf 16643981398))) (node (node (lf 10403045515) (lf 7852236853) (lf 12839492372788570325020) (lf 3490145)) (node (lf 100615582834823) (lf 103366643761306) (lf 66528037642313) (lf 10940022812)) (node (lf 15101075615) (lf 1026937276964864194) (lf 9298262528114529304756) (lf 105565599039546)) (node (lf 11611234443) (lf 12470386349580669698066) (lf 3326231) (lf 138553498501216))) (node (node (lf 9731956871) (lf 101167352135846) (lf 139103053652125) (lf 3424627)) (node (lf 102815008792731) (lf 106115557187741) (lf 1941613) (lf 102265185058846)) (node (lf 417827) (lf 14564270279) (lf 1153058410180968664) (lf 123158187999296)) (node (lf 12684992683) (lf 7852433429) (lf 3227941) (lf 16912449648)))) (node (node (node (lf 873787397950750854) (lf 12953460909) (lf 53332287332377) (lf 3350935)) (node (lf 3422773267) (lf 136901614297269) (lf 13060808269526108487714) (lf 3383707)) (node (lf 10478164998020038606868) (lf 175926222979120) (lf 64329148424243) (lf 704547)) (node (lf 10847144904496058220550) (lf 14832771277) (lf 1153060609204256956) (lf 16241279043))) (node (node (lf 13356032135) (lf 102816619585683) (lf 122610245066955) (lf 3342675)) (node (lf 1237015) (lf 1531963) (lf 6913024071) (lf 102264782405656)) (node (lf 87421577519247) (lf 1728707) (lf 112434676543674628493180980) (lf 12214362166)) (node (lf 11879653543) (lf 62128917192777) (lf 3227907) (lf 1876186))) (node (node (lf 13624369291) (lf 12685090997) (lf 123709890977949) (lf 3260771)) (node (lf 819738705199775878) (lf 35738222026797) (lf 1049465172316979368) (lf 13087506460)) (node (lf 12953297041) (lf 15503794375) (lf 66528306077753) (lf 14631256122)) (node (lf 12550758539) (lf 133605361344659) (lf 3522841) (lf 1876080))) (node (node (lf 10671480971) (lf 1515577) (lf 1843423) (lf 3277173)) (node (lf 102814874558603) (lf 103916399599773) (lf 13429788191944442740780) (lf 10603905054)) (node (lf 1466531) (lf 15638143177) (lf 1153058409375531192) (lf 12885819456)) (node (lf 15906349229) (lf 14295916693) (lf 3309863) (lf 15906349229)))) (node (node (node (lf 1543626759) (lf 12953460881) (lf 123709622493337) (lf 3473729)) (node (lf 12013707411) (lf 101717107875993) (lf 827491) (lf 105562780467216)) (node (lf 14832345237) (lf 141300197728433) (lf 1666395090623021106) (lf 15033720928)) (node (lf 100616656707719) (lf 14027415751) (lf 2105567) (lf 16912449603))) (node (node (lf 9740205152083120300038) (lf 6863008549520194945170) (lf 999920078253867162) (lf 3539287)) (node (lf 47832447000599) (lf 1414163272302936090) (lf 127008828350631) (lf 10201251864)) (node (lf 10671595665) (lf 1679555) (lf 136905641320629) (lf 123157516910646)) (node (lf 12416589993) (lf 14027432081) (lf 3449251) (lf 16644784248))) (node (node (lf 112709673787531) (lf 1499191) (lf 121510733389981) (lf 3342701)) (node (lf 10330573028832560988168) (lf 33539064438813) (lf 15906463915) (lf 15369207836)) (node (lf 15101075609) (lf 1646665) (lf 1693419988130267192) (lf 12483166266)) (node (lf 1417261) (lf 1744981) (lf 3359007) (lf 16644874360))) (node (node (lf 10671480967) (lf 35737953558553) (lf 1843297) (lf 3375481)) (node (lf 120407194820755) (lf 139101174472885) (lf 1135037413527748780) (lf 126454441230366)) (node (lf 10773348927599370633250) (lf 14698520779) (lf 1711436585663037532) (lf 704579)) (node (lf 11476983951) (lf 48934106587159) (lf 3326251) (lf 11476983951))))) (node (node (node (node (lf 1335431) (lf 1450033) (lf 1777753) (lf 3506487)) (node (lf 114910844559501) (lf 35737953542169) (lf 193520556769360) (lf 3187075)) (node (lf 120409073868939) (lf 9298010295745849426076) (lf 7584194609) (lf 12214255651)) (node (lf 1482921) (lf 1679437) (lf 141304224719069) (lf 15033983072))) (node (node (lf 4765048839) (lf 92487031319405306755432466) (lf 1117015867454554312) (lf 3195205)) (node (lf 12013756563) (lf 136901614280857) (lf 1908965) (lf 9664593936)) (node (lf 157232243359758) (lf 1153027620096901296) (lf 2007157) (lf 1335408)) (node (lf 127005875298439) (lf 114362766901390) (lf 17249018081) (lf 15435874390))) (node (node (lf 2885787659) (lf 3825639445) (lf 68725987057741) (lf 3408225)) (node (lf 100615582834835) (lf 846779546229620890) (lf 127008761233574) (lf 133051108442136)) (node (lf 15100797081) (lf 1745101) (lf 136905641074869) (lf 133053121708086)) (node (lf 1400875) (lf 1728595) (lf 3211529) (lf 15033303136))) (node (node (lf 9731956875) (lf 101717107957927) (lf 123709890863261) (lf 3482023)) (node (lf 32437673615379) (lf 68723839311901) (lf 15839346858) (lf 138548935098396)) (node (lf 1008911880117485712) (lf 7047159881) (lf 141303956283577) (lf 13087801408)) (node (lf 3288702989) (lf 5973385237) (lf 3522847) (lf 138553901154406)))) (node (node (node (lf 1597579) (lf 35737416572945) (lf 53332287348761) (lf 3440955)) (node (lf 1543675923) (lf 66524279021593) (lf 9445746397716005191888) (lf 3416479)) (node (lf 8043618172539877081226) (lf 1441187618913452080) (lf 62129722695729) (lf 12886237248)) (node (lf 1876149) (lf 14027432139) (lf 139104664527037) (lf 15436636262))) (node (node (lf 13355835527) (lf 102816485367955) (lf 121510733439179) (lf 3342661)) (node (lf 15944596496403) (lf 7084382990303170461848) (lf 7047274567) (lf 86871619387416)) (node (lf 14966579355) (lf 811075) (lf 68727597867093) (lf 16912769148)) (node (lf 3825606697) (lf 1712209) (lf 3162371) (lf 16912449622))) (node (node (lf 11476787339) (lf 12416622771) (lf 123709890978005) (lf 3514795)) (node (lf 100615985488019) (lf 102816283967642) (lf 66528037642281) (lf 100066027552796)) (node (lf 10537345169) (lf 1630279) (lf 9298276040562678857908) (lf 12482797626)) (node (lf 1417387) (lf 133605361361107) (lf 3375385) (lf 15435874405))) (node (node (lf 10671497359) (lf 101167352135830) (lf 8265136760400524181660) (lf 3473779)) (node (lf 120407194837147) (lf 139101174472891) (lf 68727060930637) (lf 105563719991326)) (node (lf 811043) (lf 15638012103) (lf 1153058410180968632) (lf 12885729344)) (node (lf 15906218155) (lf 14564368595) (lf 3309861) (lf 136355683172466)))) (node (node (node (lf 1105927) (lf 11879686289) (lf 66526963769417) (lf 3375425)) (node (lf 5570256915) (lf 106115288719529) (lf 16309346531) (lf 85771570872336)) (node (lf 10478164998020038606860) (lf 1441187618913452080) (lf 1666395641519816786) (lf 1335382)) (node (lf 12282306727) (lf 15906513101) (lf 1153060609204125884) (lf 16241942642))) (node (node (lf 7305658333200028598407) (lf 133603213631667) (lf 122610245066907) (lf 3359063)) (node (lf 17044108140563) (lf 33539064487963) (lf 6912794663) (lf 105563317338136)) (node (lf 122606218043535) (lf 1859779) (lf 112434676557187076642734132) (lf 13087719478)) (node (lf 12416524455) (lf 53331750363153) (lf 3293443) (lf 15436824678))) (node (node (lf 13624500363) (lf 16443187381) (lf 139103053766869) (lf 3309923)) (node (lf 819742003734659206) (lf 35738222026781) (lf 1117020815994978472) (lf 10469687324)) (node (lf 15100780689) (lf 13490512007) (lf 66528305946681) (lf 123157785346106)) (node (lf 1532075) (lf 981901281160872082) (lf 3244315) (lf 16241279077))) (node (node (lf 10671480971) (lf 35737953558581) (lf 1827035) (lf 3309941)) (node (lf 120407060603019) (lf 139100906021037) (lf 16980484301) (lf 14631026718)) (node (lf 1859747) (lf 15638012041) (lf 2072701) (lf 133053792796736)) (node (lf 11879669927) (lf 14832836821) (lf 3326247) (lf 11879669927)))) (node (node (node (lf 2617368583) (lf 864788446778294416) (lf 136903762026649) (lf 3506497)) (node (lf 14161191059) (lf 136901614297257) (lf 860261) (lf 9664225296)) (node (lf 8117414155484147122316) (lf 17248559293) (lf 134156727894226) (lf 1876003)) (node (lf 127005875314855) (lf 13624729743) (lf 2097374) (lf 1785942))) (node (node (lf 84122371432583) (lf 8929043885775664726162) (lf 999920078253801626) (lf 3244381)) (node (lf 47830836371463) (lf 1414162721943142426) (lf 127558852821190) (lf 14630977560)) (node (lf 12953313437) (lf 1745091) (lf 139104664576213) (lf 12214640694)) (node (lf 11879653513) (lf 15101206729) (lf 3482023) (lf 16913219708))) (node (node (lf 918828891648401546) (lf 1396146674501828646) (lf 139103053766813) (lf 3162479)) (node (lf 10268893333) (lf 68723570860077) (lf 15235375275) (lf 126454307012636)) (node (lf 864778000343957648) (lf 5436416071) (lf 1693419988130136120) (lf 133053390143546)) (node (lf 3288703019) (lf 6241820755) (lf 3408159) (lf 16913309820))) (node (node (lf 1171591) (lf 66524816023607) (lf 53332555800657) (lf 3408249)) (node (lf 102815008776331) (lf 106115557073053) (lf 925799) (lf 10604118046)) (node (lf 1384611) (lf 1794251) (lf 1711436585663037500) (lf 1597526)) (node (lf 11812552870) (lf 1540279456911474758) (lf 3309875) (lf 11812552870))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a9227ac4a109e9 0xd323f9c4ff00e6 0xdac1d447f586e2 0x1fe62ce87f7875a) (w 0x185c2eec6950bb9 0x1b0a3fec1250ff7 0x1fec18947ff8836 0x106c3624801824a)) (q (w 0xb2a401c7eb0f8e 0xef41d448058142 0x1674404c073100f 0x18862e186209017) (w 0x1ffc3e2480d862a 0x170430f47ff8fca 0x1a02407c5e5062a 0x204e30d88118d06))) (q (q (w 0x1f1240ac497097d 0x1a0c324481789fe 0x206624386818d02 0x13fc37e481b8abe) (w 0x207e265855a903b 0x19f2410c5dd0c89 0x208424348238d2a 0x182e34a860a904b)) (q (w 0x20a615e88278c8a 0x20ae3f083b90d49 0x5f431686430bdd 0x642417c339105b) (w 0x20940924831839e 0x205e40b87c69067 0x20d60b9817709c5 0x131c25f81bb1061)))) (q (q (q (w 0x1e9a418c4ab06aa 0x1504418883789fe 0xdec1a684e30f52 0x20d427084ab0a7e) (w 0x208c300453f8b0a 0x20c61bf843a9047 0x1ea429f8497106d 0xccc19b84e08a7f)) (q (w 0x14fe2c2853f106b 0x135a41cc27504dd 0xe3c3fa483b8376 0x68c262483d8756) (w 0xef41e0834c907f 0x31c11c826e877b 0x171432284869083 0x1f92421c637075e))) (q (q (w 0x179a3f2c7eb09fe 0x75c10245e78b86 0x3340d08270908b 0x212627f87b6908f) (w 0x8dc164484b8f72 0x1d6c27f875c909b 0x21461dc8486909f 0x1dd4429c4ff0ee5)) (q (w 0x214e24b885290ab 0x131241ec83d0759 0x8ec00a4857834a 0xf0c1d5485982ea) (w 0x217613f825e90b7 0x153a42fc2d9061d 0xb6c2bf486184ae 0x2e409448638a62))))) (q (q (q (q (w 0x219e127823c90cb 0x4a2434c60b0c2d 0xdfc36c486b8bc2 0x21be0d184c090db) (w 0x21c618987fb0251 0x191a439c2a30321 0x121443ac68d0d1e 0x1dfc38b801490ef)) (q (w 0x21ee327864c90f3 0x21fe242887d8c3e 0x12122dec5bd0c09 0x1a3c30c48819042) (w 0x1a3c30648838d1a 0x52442c5df0c1b 0x1f3238dc7830e36 0x21fc189488788be))) (q (q (w 0x1d9c387801490ff 0x1c743c380148e1f 0x1d4438580148e3b 0x11441df834c8e17) (w 0x1194230834c8ea3 0x1196154887288c3 0xd32439c87d0625 0x4c08448898776)) (q (w 0xcd421d488b801e 0x1a54300488d8666 0x2246409855e911f 0x181a449c88f0c2d) (w 0x179413188958b82 0x12a42558592912f 0x18e634186389133 0x2276201889b8bc2)))) (q (q (q (w 0x19f431bc6950c6d 0x22862de85e0913f 0x228e2f2889504c9 0x1c2639b87090029) (w 0x1eb2452c1cd0401 0x229e3b4873904fe 0xd32454c1a304e5 0x10343a4445b88b6)) (q (w 0x22b639e88ab8e72 0x1a32457c6370c89 0x17042f248b18d1e 0x1db413f87ca8bcb) (w 0x193424248b38e7a 0x1cbc23245c18b82 0x193617582ef0fbe 0x64245ac0810401))) (q (q (w 0xce238bc7a50e2e 0x5d416448b78c4a 0x12ac2ca48b982e6 0x22e423288bb8952) (w 0x1f7c397819088cb 0xa8c15484650e5f 0x5f42dd85f088cb 0xce4123882c8b77)) (q (w 0x17c603c8204848f 0x134102482d83aa 0x22f61c0843e9173 0xbac19381eb0591) (w 0x23062558520917f 0xbbc16548c3894a 0x231e02982c8918b 0x4e2464c1d703fd)))))) (q (q (q (q (q (w 0x233607f88cb80ea 0x4e2467c1d709cd 0x180a468c08108f6 0x125c27148d38c1a) (w 0x235e2d2859e91ab 0x149246cc4750b3d 0x1a0c43548db892e 0x11ec2cf46058c0a)) (q (w 0x2376198835a90d7 0x1e4a46fc89d0251 0x812470c78f09fe 0xd6c02b88e38346) (w 0x239603c83ab0752 0x239e16c82d70dcd 0x23a63ad82d70dbd 0x23ae37182d70ebd))) (q (q (w 0x131a476c1d50409 0x4a2477c331066e 0x12ac28f48f1901e 0x75410048f3894a) (w 0x73c27d84e491eb 0x86410144e586f6 0x39436f48f7832e 0x15ba47cc75b0dfa)) (q (w 0x9ba47dc4a70956 0xf1247ec0c7046a 0xeac1d68371071e 0x16fe2df8664871f) (w 0x139a332c05509cd 0x13f247fc1ed03ea 0xf12480c4a9072e 0xeaa481c343068e)))) (q (q (q (w 0x62c158490586b2 0x1a0c33642b1830a 0x1a54334466d8c1e 0x1a5644183108cd3) (w 0xb2a483c3af0755 0x19fa484c24f04aa 0x21a415d467f9162 0x1a1c2d7490b8622)) (q (w 0x5f400085e9121b 0x244620d855e921f 0x19aa489c5290e05 0x244c382466b8d1e) (w 0x16c42d780009227 0x16c61b588dc8b5f 0x17162e2860104c1 0x146a300c0330755))) (q (q (w 0x234c13249158a52 0x208c2b148d38572 0x16c41d4482384c6 0xfc423845b1875a) (w 0x9f413f86c888e3 0x246643482bc922f 0x24422e1c5c30c25 0x2d409c4613850a)) (q (w 0x129424c491184c6 0x182c345449982ee 0x14c02a84ea9237 0x247e1bf83ac923b) (w 0x2486027805109d5 0x802491c6810ac5 0x9fc377492583ae 0x24a6112851c924f))))) (q (q (q (q (w 0x10ec22dc45708b5 0x24b612985969257 0x24be0f681f10401 0xaea498c1b50401) (w 0xfec2cc4933844a 0xccc19a8440926b 0x1d462278750926f 0x98a49cc2ef0b2d)) (q (w 0x12341d5493b8326 0x24fe1428778927b 0x1b4a4a0c4510699 0x2041d4494385c2) (w 0x251e246859e928b 0x15324a4c18b043d 0x252e2b6857504ae 0x157a4a0c44f1281))) (q (q (w 0x13524a6c5290822 0x253e2b685710386 0x22224a8c1d90409 0x2041d64889877e) (w 0x1aec358801492a7 0x448686248d63 0x5fc00a490d8672 0x15b4255894a82ff)) (q (w 0x255611b82729297 0x120a4abc237059d 0xfec28f487390e6 0x256e1e7843d12b3) (w 0x165a4aec37f0749 0x70c2b8495f88a6 0x81c10049618ada 0x2596410848292c7)))) (q (q (q (w 0x14924b3c0bb0249 0x12f424c4969846e 0x25b6115826e92d7 0xa3e01c828f01b9) (w 0xaf24b7c4970a3d 0x18141304971910a 0x25ce17383108c0b 0x121a448c8910621)) (q (w 0xd32457c403115e 0xb2220ec421083a 0x49a210c25304b2 0x3940924825904a) (w 0x106c40c856292eb 0x24c410244cb8996 0x16ac2d183089033 0x15402683a89263))) (q (q (w 0x25e627b84e092ef 0x8dc290497b86f6 0x25fe1c184ea92fb 0xb3244ac8950c75) (w 0x2284130498185a2 0x4a24c1c1251143 0x261e20089859136 0x30444ec89d0249)) (q (w 0x1a3c32384829313 0xa74138468d8d1a 0x18bc19c419d833a 0x220e44185828c5f) (w 0x15f24c5c3af0909 0x16ac2cf487590ea 0x263e2d4859e931b 0x18ea4c8c0bd115d))))))) (q (q (q (q (q (q (w 0x51c06a463b8c9e 0x209e41384849327 0xe92304c6230c11 0xe924cac34f075e) (w 0x100a4cbc3a9005e 0x265c1ad4999895e 0x2084093435b874a 0x26761dc84849337)) (q (w 0x49243bc8770b05 0x1a1c312499f8182 0x9c2312c3390ca6 0x18e420049a1837a) (w 0x29413749a38c92 0x269e0cf84c0934b 0x8b429049a989a6 0x169c2cf49ab8a7a))) (q (q (w 0x18a63148338935b 0x131a4d7c359098d 0xb2a41dc4bf1076 0x168c2cf49b184b2) (w 0x26d60dd84d49367 0x26de29e822d0a45 0x10ea316c62d0671 0x94c2a749b986fa)) (q (w 0x156a4ddc51f0a4a 0x11dc2cf49bd8d02 0x27060838440937f 0xf124e1c0c104c1) (w 0x12341d4407180e2 0x271e1688326938b 0xeb24e4c44f1061 0x38c16749cb89be)))) (q (q (q (w 0x9bc018826c939b 0x274614d8570939f 0x25aa24cc3370931 0x5d4120496b8662) (w 0xf5e19a83d68483 0x15322a5c4ab0a95 0x5d411f454d8956 0xf6619a83d8847f)) (q (w 0x6a21edc33507b5 0x12ac2a441a982e2 0x8f60ba823c8a93 0x153a430c4ab10c1) (w 0x129c26a454f8956 0x135e25384d689ab 0x219a27ec4a909f9 0x11ec4a2486782ea))) (q (q (w 0x254e23d8952928b 0x14d20e4c16b0391 0x128c29b45358946 0x14ce25185328a6f) (w 0x13ca113c16d044d 0xcb41e644f38942 0x6560b48194879b 0x124a1a9c32b06a5)) (q (w 0x5bc24a449382de 0x125603a895082df 0x20c20cec0cd0339 0x1934232483188ee) (w 0x193600788e488cb 0x22dbc5b70001 0x16cc00045b98b72 0x62da80008b67))))) (q (q (q (q (w 0x5f22dac5e902f9 0x17b40be45e98bd6 0x5f62f7817c8bd7 0xce22f6c6270671) (w 0x18cc1b443398c56 0x140632f850086d3 0x17422ecc68f0bb1 0x1a0c1b445d18d06)) (q (w 0x172e33385ca86d3 0x176a2e9c64f0ba5 0x188c2ea45db8c9e 0x17be34386528bab) (w 0x16ca280c6870a01 0x1a242f445b38d12 0x17b634485ec8bd3 0x17aa000c67b0001))) (q (q (w 0x19ec31445eb8cf6 0x189e33086548c47 0x16da19cc6610671 0x190c31645b78c86) (w 0x173630a85cc8c53 0x17f22fbc6150bed 0x18542dc45fd8c2a 0x5c60b880148b73)) (q (w 0x520c1c1830029 0x5cc00a417782ee 0x5d60ba801482e7 0x520c0c1810029) (w 0x1ba400a46158e22 0x18b639180148c57 0x52319c72b0029 0x1b3400a46438e4e)))) (q (q (q (w 0x5639680148c9f 0x642003c0070321 0x440c8400d801a 0x64638981908023) (w 0x5ba249c32f0925 0x1274249416f865e 0x5be24e816e8927 0x18520bbc33702ed)) (q (w 0x1e2c0c8449d8652 0x18562d1895e8323 0x18b2315c6f30c55 0x1e5c319462d8f1e) (w 0x190e3c986428c67 0x52327c6d50c9d 0xc32640158f36 0x194e02986648c9b))) (q (q (w 0x5d232ac60d0575 0xc4232fc00d000e 0x2ac290466185ae 0x16dc2ff466587ae) (w 0xd6e1bc835a8bff 0x256232ac6550bbd 0xfcc292466787e2 0x204c2b1467b8a42)) (q (w 0x140864683862a 0x8e4067826e8d0f 0x1a3e11088388d13 0x1572366c275138d) (w 0x11d44d646e98a06 0x1c4e3fd83108e23 0x13f2391c4ed09c1 0x1cae275872783de)))))) (q (q (q (q (q (w 0x2f4200472d89c2 0x20e601681709027 0x239620880bb130d 0x256627986290cb5) (w 0x157a4afc37f087d 0x20ba28ac2610a2a 0x1cb24e3c4f109de 0x11b41a6472d86fe)) (q (w 0x125c4dd446b88d6 0x274e24b84e088db 0x156c2b182490a69 0x275e2a0852093ab) (w 0x2766311863f0899 0x120a346c68d0b01 0x276e188887d90fa 0x13024eec5f50329))) (q (q (w 0xb321b7c4c706de 0x268c24149df85de 0x278622484829347 0xb3c1668251047d) (w 0x2796440812493c7 0x279e2a082310a41 0x27a60ed80f50599 0x27ae21f80a907b1)) (q (w 0x217a4f6c0a704dd 0x15724f7c2110516 0xf1c1ff450f8a1e 0x27ce0e884fc93e3) (w 0x13824fac63713e1 0x9b24f9c4eb13e6 0x11641a649f7846e 0xe64393445988ba)))) (q (q (q (w 0x722393c4e109d6 0x167a2f5c5eb0bf2 0xb8443b45f98b42 0x93c12049f98892) (w 0x121a4fdc27304e2 0x101c2b849fd880e 0x280626884be93ff 0x107e212841f0699)) (q (w 0x1fd61fb83950fe9 0xc424f5c9eb0875 0x3cc21e4a0385b2 0x281e16c8312940b) (w 0x6521bec37d12f1 0x29c11f49798be6 0x22ba504c2c9059a 0x8d41394a0b8176))) (q (q (w 0x283e14a8570941b 0x1382508c2590a99 0x14f45074a138932 0x285634a8580941f) (w 0x285e11b81d10591 0x10ea50cc0b90249 0xd3250dc3990726 0x8dc1654a1d872a)) (q (w 0x14f41188522943f 0x1896312816e9443 0xc9a332c6650a3d 0x17bc2da4a2385d6) (w 0xd1c4f54a2582de 0x27aa513c72d0e4e 0x20c2514c83107de 0xde44f54a2b87de))))) (q (q (q (q (w 0x28b627c859486f3 0xfee1fd83f31061 0x289a409c40f1025 0x94c4d84a2786fe) (w 0x28c622c843e945f 0x10041ff802506a5 0x156c281857c804b 0x13c1d443538a52)) (q (w 0x28d61c184eb1467 0xe92515c3f71455 0x20441a94a3786aa 0x120432386491162) (w 0x158c285831486a7 0x120c28288749473 0x120a1a9c52906a6 0xd0c23746818d02))) (q (q (w 0x82c10885ba90eb 0x28f606081289477 0x14ca51fc3d30699 0x9341f286290cee) (w 0x14ce1c183a887cb 0x15f2520c53b0a3d 0x11021f2c58307ca 0x201a521c3d5020a)) (q (w 0x2034328480786f6 0x8ee11d82ce901b 0x160a522c86104dd 0x18a433b4a478a0a) (w 0x292e11085209493 0x241a526c40d090d 0xd641d64a4f869e 0x294e0d389ae94a3)))) (q (q (q (w 0x1312502c3d51409 0x295e0d38a5586b2 0x15d24dec9bd090d 0x280252cc4d3055a) (w 0xe5c1a64a0186aa 0x2246294889094b7 0x23621bcc45106f1 0x2e430244518b46)) (q (w 0x297e2a0859694bb 0x1a32530c3f90a99 0x14bc4e3468d8892 0x125c41d4a638a62) (w 0x153c0c584fc9077 0x2940b845858b0a 0x291c2424a658062 0x1d0c1bf8a5094cf))) (q (q (w 0x1d1439d859d09fe 0x29ae27f874294d3 0x59a536c2070405 0x7642734a6f8116) (w 0x1d0c27f874494e3 0xa34406848694e7 0x29d60ea82cc901b 0x29de38481010e75)) (q (w 0x79c1c583e7048d 0x79e08b8115035e 0x1d1a123c4ed09cd 0x112443943e78a46) (w 0xa343a44a7985ce 0x29f60eb82ce94f7 0x13aa53fc2d70625 0x171c01e4a81892e)))))))) (q (q (q (q (q (q (q (w 0xf840d983890bda 0x374243848306c6 0x21ec20085630abe 0x187c31b88110ba2) (w 0xa3418a86170c36 0x103c39f87350e92 0x874101403d8e72 0xd8e17085828367)) (q (w 0x1ce22e3c08114d9 0x3f439d45d1881e 0x17462e886b28bdb 0x2042f68a6914ed) (w 0x29a643d88508bdb 0x29b626684cf138d 0xf9a441c883140d 0x1a341f3c5270a52))) (q (q (w 0x28c165873105c2 0x16943a5831f014a 0x22ac09f86cf0e92 0x17b409c85ab0e7a) (w 0x29de2d480810b3a 0x20ec2db83510e85 0xda406c834f015e 0x29b40be835d0076)) (q (w 0x14c42788a630e8e 0x1a342c1852f0a52 0x1cfc38387350e82 0xa3c32388b10c92) (w 0xee424486510baa 0x4fc36784490e8a 0x51435985a50e96 0x1d240a48699016a)))) (q (q (q (w 0x4e42d5873d1156 0x2042ce85ed0b52 0x10c53a873105c2 0x1b3c18f8a770e12) (w 0x17b42d2874b027e 0x10e01882028077 0x17b409c83250076 0x29aa01dc0810b3a)) (q (w 0x7ac10f81c1098a 0xc401d82050406 0x16742f681390066 0x20e3a280830102) (w 0x17b409c8033120d 0xc4a057c0810b3a 0x171c01d873305ce 0x1a6409e86cf0062))) (q (q (w 0x121c32886210106 0x324359840f015e 0x16742f681390e72 0x168401e40af8102) (w 0x20c2e380af0e96 0x5c01d8733016a 0x4e406486b30062 0x5e040859d0bda)) (q (w 0xcc00b893d0e79 0x2042ce85ed0272 0x28c1f3855e802f 0x1ce406a8411014a) (w 0x186c40880170272 0x169c3a4828d062e 0x1d1410981470d66 0x1d2c173814b0d32))))) (q (q (q (q (w 0x1b3c01d87330b46 0x2042ce85ed0282 0x20e0ed82ce807b 0xea4057c37f0e75) (w 0xeb206cc0810b3a 0x1ce4457834f015e 0x17b409c80b5015f 0xf439e80810b3a)) (q (w 0x17420bec0d9075e 0x112443f428f818a 0x4ec34c86cf0426 0x271c2c143178286) (w 0xc4418981af050e 0x194432386211162 0x1cfc3838735090a 0xf439e83170d66))) (q (q (w 0x1cea1a8c03b0e66 0x17b42ce8443117a 0x106420a835086d3 0x1cf43a283170d66) (w 0xc5e01d8733007a 0xb4416c8a750e61 0xa3c3848369062e 0x16742f6813902fa)) (q (w 0x5c01d87330102 0x3641d7803d0e7a 0x168445580ae802f 0x3641d780170e96) (w 0x16742f68139016a 0x5e01e873d0102 0xee24283af132d 0xf607380e90b71)))) (q (q (q (w 0x2be16c8919140d 0xd3206cc1d70599 0xc420bec46708c6 0x2022143c2d3050e) (w 0x944167428f86f6 0x1c221a8c2cd062f 0xda63a08011001a 0x25721f3c5290a2d)) (q (w 0xdb439d841588ee 0x11dc39d441986e2 0xe92233c59f08c7 0x1c1b4448988c6) (w 0x14be07182bc86d3 0x171e1fc83ef0a3d 0x1cea244c37b0911 0x1064244834d1456))) (q (q (w 0x80a244c7370e82 0x5c43545d180d6 0x1cfe24b85c68bdb 0x134054807f0e11) (w 0xdfc418843f107a 0x12243fa84771456 0x122639d87370e82 0xf5a3fac0790759)) (q (w 0x12f4102480987de 0x764275848910d7 0x1e43a284ff0e86 0x20640d482049157) (w 0x21ae43584ea915f 0x812455c3831155 0x144c4b548bd806a 0x202c1098698920f)))))) (q (q (q (q (q (w 0x1ccc36782e710e6 0x110c22e87450e96 0x109c4f585a10b52 0x11f4233859d080e) (w 0x1cec515834d06fe 0x109e39b87410832 0x274c38483d51435 0x1d1427f874306b2)) (q (w 0xdfc515834d084e 0x10643a087370e76 0x119c2ce88ab0912 0x11b41ea873a8833) (w 0x169c2d187410e7e 0x13fc3a183590e12 0x119c20c873d0e8a 0x28a2213c8ab0912))) (q (q (w 0x122c213873b06fe 0x119c2ce84190e7a 0x10fc054843a8833 0x119e05d88de884f) (w 0x2242244c19b0981 0x2041d5448b85b2 0x202e11882c88e7f 0xda2455ca4913a9)) (q (w 0x125c39543698e82 0x154c2be472b93a6 0x27560cd81fe91bf 0x286e16680a70591) (w 0x208a514c2250a31 0x12fc26384c90326 0x298e48c83129493 0x7c4535c2510611)))) (q (q (q (w 0x29de051817494db 0x110421f83f11439 0x8f21b5c36b143b 0x2a0e292851f04a6) (w 0x9c2542c1d513c5 0x5c41024a878346 0xccc4a94a8982e6 0xdac1d44a8b8662)) (q (w 0xdfc275436b875a 0x16541cc846e951b 0x19b428d4a8f8b2e 0x2a4647d87dc8cdb) (w 0x97a1cac3950789 0xbc2634a93844a 0x29409c4a95805a 0x71c1234a9781fa))) (q (q (w 0xf641f8843e848f 0x2c06a43d99382 0x34453b49c18006 0x15fa54cc27104da) (w 0xe64238467f8cfe 0x2a6e273843f0882 0xae254ec0a50a45 0x8f216dc22305b6)) (q (w 0xe4412884e90582 0xe4627b85930b2a 0x165421782c109d1 0x10d42cf44e98b26) (w 0x167c2158596886b 0x219c21a84eb0582 0xd341ba86650ade 0x147c0558391066a))))) (q (q (q (q (w 0x171c2d085390a42 0x8f427486648723 0x171c1c8818f0952 0x14e4290851f0156) (w 0xbdc2ca43918b42 0x93c253865f09f2 0x15c44b0856d10ce 0xcd405583910b42)) (q (w 0xe4629c85210a3e 0x13a6271839309d5 0x1b822c9c0c10801 0x2a7e3ae86ff01ca) (w 0x171c2cf84770cc9 0x5d454a82009543 0x7d427582cd00aa 0x7444a784e303e6))) (q (q (w 0x219c4b0824f0cbe 0xcd429080ab0ae2 0x147c550856d094e 0x2a9606086049547) (w 0xd0c28f84350cc9 0x219c0e884eb1546 0x25842b8824f0cbe 0x2ac550856d094e)) (q (w 0x10d6290851f066a 0x219e354821d0eed 0x1f6400680070c65 0x86410a800692c3) (w 0x86410a865e9543 0x34003870a9547 0x5c40ff4aa78eb2 0x644006800702e6)))) (q (q (q (w 0x7fc02688389553 0x4455348398402 0x2aae07f82cc954f 0x2aa2556ca1b1071) (w 0x2ab41664aa98022 0x18aa557c1cb155b 0x4437d8007001a 0x19fc2ae4ab18df6)) (q (w 0x34008870e8cff 0x2182559c771000e 0x4e2430c5210cf6 0x60a55ac0c501f6) (w 0x157a55bc07500f6 0x3fc38746818d02 0x2ac2204ab981f6 0x2af61ac80369577))) (q (q (w 0x130255fc497098d 0x9541644ac1892e 0x6f40db81fe9587 0x2b1e17b8a08958b) (w 0x8122a5c9350a95 0x13e42714935839e 0xb32565c1cf1593 0x2b0a566c1cb125e)) (q (w 0x152c2a44ac3849e 0x132e1dc84ca8a93 0x9ca2a5c07b0271 0x11243df4acf8342) (w 0x8bc1634ad18db2 0x85410c801105d2 0x75c275422f83f2 0x2b5656887b095a7))))))) (q (q (q (q (q (q (w 0x2a5456bc1a50405 0x10e015804295b3 0x9c41368adb94ee 0x15c41ba89b495bb) (w 0x26d42ba4adf8ade 0x2b7c2a683f90686 0xe1407b843e87f3 0x7bc0f981fe936b)) (q (w 0x14f40cd8ab095c3 0x1222571c4970a3e 0x14f45588ae589a6 0x11dc51a4ae7892e) (w 0xd1c1cb8665146b 0x2ba61c189d3092e 0xe4411689a91561 0x18ac1c18ae90e56))) (q (q (w 0x125c57385210156 0xdec51f49a986b2 0x7bc0e989d30c56 0xd6437d86f31352) (w 0xf4c31541d386aa 0x13ac2748383069a 0x125c37d86f303a6 0x13020e9c35506b2)) (q (w 0x13ec5718ab109a6 0x14f41a6837b13a6 0x1bcc0e9851f0a76 0x74e1aa84970df6) (w 0xf5a27dc3d50ded 0x26ec27d862b146a 0xdec4e9839709ee 0x13ee24b86fb068e)))) (q (q (q (w 0x26a61c181d909d5 0x28d624b83d30c56 0x199c51a88310ded 0xd540e984fb069a) (w 0x125c37d86f306b2 0xf541c2862a83a7 0x28d62b5827089f7 0x150426b83410e55)) (q (w 0x2ac0d2862a947f 0x14f4571c51f0a42 0x2b9c51f8ae295cf 0x6ec0f784dd1562) (w 0x74c40a8497098e 0x13ec37b4a3f83b2 0x150c2a089bb034a 0x131c37d8ae715c6))) (q (q (w 0x274c0ec81d3092e 0x73c55844fb947e 0x125c26381bb09f6 0x18aa27dc1d3102a) (w 0x74c26381a50706 0x28fe24b84fb09d6 0x20ee1a1853b1075 0x20ec4dd84d10699)) (q (w 0x8cc28f8ab109f2 0x6ec37d86f30156 0x138c0e98815098e 0x28fc24b84fb09d2) (w 0x2ac427c854e9077 0x62c2a084fc947f 0x19ec1a684d1147e 0x138c274883b0a42))))) (q (q (q (q (w 0x205426381bb09f6 0x1bec379849703a6 0x13ee1bf83a883a7 0x1fc22784270c55) (w 0x25741d6888900f2 0xdfc23a86fb0de6 0xf0c03983a88df7 0x1ac53b483b88ea)) (q (w 0x2576101827104da 0x28fe3b084110d69 0x2b8e3a484110d65 0x52573c37309ad) (w 0xda358c6b10822 0xde03d80d10342 0x1b0620684110d81 0x1b04364840f0f95))) (q (q (w 0x1e8420d86bc95d3 0x3f4080817095d7 0x2ba457587ac95db 0x2bc6129826c95df) (w 0x2bce363840f0f91 0x2bd610a8301064d 0x90257bc04f03fd 0x2be6138826d0146)) (q (w 0x17a57bcaf70405 0x74c380405f8736 0x7040dd82028737 0x129c214856c95f7) (w 0x2bf61a284ab0696 0x29da57fca8b02e1 0x2c0616582cd03aa 0x2c0e221843d15a9)))) (q (q (q (w 0x96a582c1d70841 0x160405682210a4e 0x183445881150576 0x21fa056c2e10bb2) (w 0xd1c214487f85ae 0xcd45324b078682 0x1b063608aea94cb 0x2a5a32fc0110cbd)) (q (w 0x169457a447988f2 0x26ee47989ba952f 0x2872505c40f1415 0x23ec56f4a1d926e) (w 0xd6e1a0835a95bf 0xdaa4e3c4a1138d 0x64432f436b88ee 0x27462d489d08cbf))) (q (q (w 0x2a124e4c4751391 0x11dc1ad4a858016 0x289e23b8a2686b7 0x19600085c900c9) (w 0x14822e4c759154d 0x27ea553c67b0a9e 0x140844aeb8342 0xdfc41d4af58006)) (q (w 0x1a1e00186869613 0xc9a585c37f06d5 0x2c3e5548b0d8522 0x2c4614b82911551) (w 0x2c4e00780130e1d 0x1eba58ac0cf12d9 0x2c5e36b87a113f2 0x2b7a58cc02b04e1)))))) (q (q (q (q (q (w 0x7340c04b1b8346 0x2c4c11682391566 0x2c4e58d8270839b 0x135a58dc0531071) (w 0x1a321b7c4c106de 0x5c2346c2e10a52 0x2a2254cca990342 0x18aa58ec0cf01a2)) (q (w 0x29da58fc07f00f2 0x1fc3004b218066 0x2c8e53b826c8c03 0x13a627184e909f9) (w 0x34592c0111511 0x85410c81911542 0x3400880149543 0x1db2593c7dd000e))) (q (q (w 0x33c4f64b298b4e 0x2cae1c185b093db 0x27b44684b2d8006 0x2a2c0408a99163a) (w 0x2cbe1c0836a93db 0x1eba598c14d0f91 0x42a599c7ab0a52 0x11cc21f4b358142)) (q (w 0xbac1748aa8966f 0x2cee11b88609673 0x1c006801102ed 0x8a432f4b3d894a) (w 0x2d060088170967f 0x288a5a1c191001a 0x7dc1934a23842a 0xfd41f9825a968b)))) (q (q (q (w 0x2d1e294874887eb 0x42a5a4c219064d 0x2d2e50d82cd00aa 0x2aee0828abb0595) (w 0x2ab2528c07f14a1 0xcf44f94b4d83ae 0xe9a4f9c3370666 0x11025a7c901097a)) (q (w 0xbd41664b5188ee 0x8125a9c2cf167e 0x2841674b5580d6 0x2d66019827096af) (w 0x8dc4fb803104dd 0x2d76026862a96b7 0x2c625afc4331695 0xd5c1d34b19805a))) (q (q (w 0xb3c026892e86af 0x2d8e0d0820496c3 0xb225b0cb610591 0xac5ae4b65846a) (w 0x13a40f984e296bb 0x2da60e0836e96cf 0x2cfa5b5c1a304d9 0x2db61378271033e)) (q (w 0x15d25b7c21913a9 0x134c2bac56f14c2 0x75c5b74a618556 0x104405e882296e3) (w 0x8941304823850a 0x2b0c5628b3c96e7 0xa5414f8b3c96eb 0x2db4590826c96ef))))) (q (q (q (q (w 0x130426388ef0386 0x26c44be4b21833e 0xf1c33682be9363 0x19b621f843b01c6) (w 0x5ca5bcc1cb1435 0x9b25bdc011000e 0x39436c4b7d8456 0x2e0629c856e96ff)) (q (w 0x16525c1c2ef0591 0x2e435e4b8585de 0x1c38e4b878182 0x1ce25c4c00d0022) (w 0x2e1e5c386b30176 0x18b25c4c7c31711 0x1f440068011000e 0x258600889609717))) (q (q (w 0x28625c6c0c104c5 0x3044514b8f81ca 0x9b40668a769147 0x2b260e88ac89723) (w 0x25f659d856712f9 0x2cee5ba81f103fd 0x15fa5c9c27d0621 0x196429385bb09e2)) (q (w 0x5be248816f0a42 0xae415d804b0391 0x8e454e826e972b 0x2a7653b8a9c972f) (w 0x82c2bf891b1729 0x27fa48dc2d90a0e 0x27fe2c084830a4e 0x15b625584a70ad9)))) (q (q (q (w 0x99e164826703fd 0xcdc19a833f1375 0x2e6611b8522867f 0x13ea5c2c5a51709) (w 0x18410144fb88ee 0x2e762ee81249737 0x2032570c1a315c1 0x1af43d087ad15de)) (q (w 0x6660cc8202901b 0xea25cfca070ed1 0x14c4512406980d2 0x111431445318a52) (w 0x2e861bf879e944b 0x1d4c0eb8b671559 0x15dc3bf82d105b2 0x138c2c58aac9747))) (q (q (w 0x14a43124ba583ae 0x158c2ae8413082e 0x2e9e0a88aee8c4b 0x2ab25d4c4ff0f51) (w 0x138c2748b6703ea 0x185c5034bab83ae 0x111c222862e975b 0x2ec6513879e975f)) (q (w 0x2ece2bb84910a26 0x15745ca85271495 0x185c305850309e2 0x13a2525c61b1022) (w 0x2e5415c81dd038e 0x5bc1458a4a976b 0x2a9c29382430afe 0x22c45da82210a42))))))))) (q (q (q (q (q (q (q (q (w 0x124430b86190c16 0x29da0b7c2d90aee 0x9b406684e903b2 0x68c54386bd03ba) (w 0x229c14682890b76 0x1e8c42f89ef04ea 0x1e9c248877f0e2a 0x124c32c85770616)) (q (w 0x169c3d687a91752 0x2ecc0b787aa8517 0x19642fe87150f46 0x1eb43d48ba90926) (w 0x2eac3a9828b0b4e 0x5be2bb84910efe 0x1304272819b0e2d 0x19ec2b2853d069a))) (q (q (w 0x8845d987ab0a42 0x1dfc3d28bb51402 0x17f42bb87a70922 0xa2e5d484930cb2) (w 0x16b242fc4471449 0xc2c30b860b0516 0x281c145c2d90aee 0x62c274416f82de)) (q (w 0x2ac15c823d038e 0x27be290851f0442 0x2eaa0b7c16f0ea5 0x292e2488a258efe) (w 0x9c20b7c16f0aee 0x2ede0d38bb3819a 0x14c4144850f10c5 0x1eb410582111476)))) (q (q (q (w 0x1e8c14585a70f52 0x2ea424986590e2a 0x204430c88b102de 0x28943a942898c36) (w 0x15dc24882890517 0x924122891a8513 0x1e8c3d48a3b0622 0xa2416c85fd0e2a)) (q (w 0x2ea4249865902de 0x5be2bb84910516 0x26ba122c51315f1 0x6145904289834a) (w 0xa2e0d1836f15ee 0x68c0218af710f1 0x68c5b44043950e 0xc52145c28b10de))) (q (q (w 0x28c136450f914e 0x7040e18043150e 0x124443781a306de 0x10e2d08ba90f4e) (w 0x104c20b838d0c51 0x14c62828487090a 0x8c5ca81790329 0x223c5b982251526)) (q (w 0x71c4bf41798c16 0x88405582b910f2 0x14fc48dc5210a3e 0x124414481790f56) (w 0x10c45387390f4e 0x5bc3d785a10616 0x124c32c85fd0bee 0xc5430b860b1752))))) (q (q (q (q (w 0x16841858043114e 0x14d229fc16f0f5e 0x15740c984131526 0x6ac267836f0ac6) (w 0x14fc16a82d30b76 0x185c30d888f1022 0x124438a87a3062a 0x1e843d687a90f4e)) (q (w 0x10c45387390b46 0x5bc3d785a10616 0x124c31386750cb2 0x8c0ca41ab9752) (w 0x185c447885d04c2 0x28ec16982230622 0x19642fb81ab0422 0x2ea438a87a30926))) (q (q (w 0x229c39c87ad0f52 0x1ebc2d0830b0086 0x2112021c75302de 0x217443c8193152a) (w 0xb34447822100aa 0x162c30b8a1b0592 0x229c27584e3062a 0x1e9414581d70e72)) (q (w 0xc2c5d487a70922 0x5bc3d785a10f5a 0x81c5d241ab8086 0x1ebc248877f0356) (w 0x1442021c04302de 0xdba0b7c6250762 0x16a40d5c4c115f6 0x1c9c213879e8423)))) (q (q (q (w 0x844490839f10f2 0xa242d2859d098e 0xa2e2488ba90f4e 0x21e429fc3d50f3d) (w 0x2a9c0c584e903b2 0x97c3d582210a4a 0x64c0d187391526 0xa2444785a90516)) (q (w 0x1e9c02187690b4a 0x14922fbc4911752 0x89443c87ab0a7e 0x13a45da81d90442) (w 0x9e42dd81dd05be 0xa2c0d187390506 0x196414485fd0bee 0x1c543d1860b0926))) (q (q (w 0x1eb45d487a70922 0x1da42d287af0b52 0x13bc312428b8086 0x237c240416f82de) (w 0x1334284850310be 0x1df4249865702de 0x16ac3d08ba90f46 0x1ebc2d487ad0f52)) (q (w 0x191402187690b4a 0xa2c345867d0cc6 0x14c41dc851082df 0x84426480730d42) (w 0x12443d1877d0982 0x16ac3d08ba90f4e 0x198c32285a90f5a 0xed428844818f52)))))) (q (q (q (q (q (w 0x160c2bf885f0aaa 0x16ea16fc2df09e2 0x1202277c28304f2 0x1ce45d487a70346) (w 0x195c32c82df09de 0x1c543d1877d0926 0x1ebc2d587a11752 0x16a43d687a90b4a)) (q (w 0x1a2c33180430ed2 0x292a0b7c16f0516 0x1d4c02187690b4a 0xe0c43c416f82de) (w 0x148428f872b0156 0x18942938b33070e 0x12443d1877d0aba 0x16ac3d08ba90f4e))) (q (q (w 0x16a43d685a50f5e 0x1206396879e85bf 0x83435084ef851e 0x218c16f81af0b76) (w 0x1d4c145867d0d16 0x124c32c8bab0512 0x1c543d185070a16 0x1e9c248859d0efe)) (q (w 0x1ea42d287af1752 0x10c3b485a90f5a 0x764274404382de 0x9b457c8a770316) (w 0x28d42b2856b1236 0x1e9c43781a30512 0x1dfc5d5875309fe 0xc4c30b860b0b42)))) (q (q (q (w 0x5be2d087af1746 0x29da106c1d516c1 0x2bdc543826d005e 0xdbc0e081c315f6) (w 0xa2e43781a3098e 0x1da43bf816f106e 0x13b45d084e082df 0x149c4f78bb085bf)) (q (w 0x1ebc3a982df0afe 0x186445886170c16 0x1dfc5d58ba30626 0x2cca16fc5a10f5e) (w 0x14fe3a9852713de 0x271c27181c705b5 0x133426784ed07c6 0x15742bf85810abe))) (q (q (w 0x182c45888110a7e 0xc3c30b86190c36 0x1df45d58ba30ea6 0x1eb439c877f0e2a) (w 0x14d216dc57705be 0x13d4168817b02f2 0xfa4221838d0b36 0x17ec32d86770a4e)) (q (w 0x14c42ae84850bea 0x13b427f85030a0a 0x138c0eb875302f3 0x185c3d1877d09da) (w 0x187c43d861b1022 0x1ebc2d187a1062a 0x1eac110867a82f7 0x13ec3cf43e9869a))))) (q (q (q (q (w 0xebc1dc86a100e6 0xfa412f44cd8a22 0x12fc0c983551526 0x1e9426684c90982) (w 0x16fc30b888f0efe 0x13fc3d383150c3a 0x162c50d887887d3 0x75c27584e30706)) (q (w 0x25ec14483e90ea6 0x168c3d084ff0f4e 0x229c16d87af02f6 0x5bc39c82df0f5a) (w 0x3e44af416f8ed2 0x20c41e3851682f7 0x12143cf84430af2 0x187c43d80430a0a))) (q (q (w 0x2d409242db940e 0x38c07789fb0dea 0x1b5c1bf843f084e 0x160c22184490f3e) (w 0x281c30c88b105b6 0x17742ce875305b2 0x29f216fc7ab0cd2 0x8d450683e98142)) (q (w 0x211403f807902ee 0x1e9c0d182de899b 0x1ba42bf42df89fe 0x186c267c8b11022) (w 0x9d4187c30f0c32 0x2ccc28c822104da 0xb7c3d085a70f5a 0x19a402187af05b2)))) (q (q (q (w 0x1eac27f87a70346 0xa7459e42df8ea6 0xae4110826d0526 0x7760ee82d503c6) (w 0x121432d838d09e9 0x17c227ac5050a62 0x2e44543453183b2 0x188429ac31504ea)) (q (w 0x20340ee84f50ca2 0x1dfc3d1877d0a0a 0x1e843d684cd0ea6 0x13fc3d381a30a62) (w 0x5dc063827283bb 0x20fc28c83590442 0x203424384c90aa6 0x1eb40d180430a22))) (q (q (w 0x21ec30e85bf0f42 0x137c1d444f58c3e 0xee4350807311c6 0x14d22aac59d075e) (w 0x7742aa880d09ea 0x168c2d087a10a62 0x1eac26682df0aee 0x13fc3d384970346)) (q (w 0x776334860b0efe 0x160c22188310f3d 0xb6c50386191162 0x2ccc3d685a70f42) (w 0x89428e8519078e 0x1ebc3d5804305b2 0x21ec4fe80e085b7 0x29f430f81bf013a))))))) (q (q (q (q (q (q (w 0x38c1898b75043e 0xb440f880b5170e 0x286c09481270772 0x1cc0bb86f50d42) (w 0x14c4030807f0102 0x75c0b7884503fe 0x5ec36b409d8ed2 0x167422184490f3e)) (q (w 0xeac03986a082f7 0xb7e2ce83af0772 0x286c36b89e902ed 0x188418982d105ce) (w 0x5ec16f84850ca2 0x1da404e896b034a 0x5bc27f87a7092e 0xb4418744f583ae))) (q (q (w 0x2ccc28c82210592 0x1e842d387ad114e 0xb6c3a981d709ea 0x17743b480430f5e) (w 0x125c3d587390cd2 0xb6e0b784ff0f4e 0xc3e24385530a21 0x81427ac1c7057d)) (q (w 0x1cc20d80c301d2 0x1a842b185cd0b72 0xed41dc85090c5e 0x24c295830f0762) (w 0x147428c81930046 0x8945b98a9302f2 0x10c38a87a30efa 0x15dc334860b111e)))) (q (q (q (w 0x16843d685a30f42 0xbdc17987168047 0x66c42e82210592 0x1d4c0eb809d0326) (w 0x20442df887b0046 0xc5430d861d0c3e 0x16843d087ad114e 0x125c3d582db0b46)) (q (w 0x223c2ee84ff0f4e 0x1da40b781dd0e72 0x1eac5998a288047 0x2a1c2988b228127) (w 0x1e9c04ecbb70346 0x2e7a061c77f09fe 0x5e63d780230c2e 0x1b5c1ac80f502ed))) (q (q (w 0xb9c16f82cd1436 0x5ec189848505a2 0x5ee0eb84ff0f4e 0x169c28781a30999) (w 0x13fc3d3817b0f42 0x191430b816f0ed2 0x5e43a987af0046 0xa3406186bc82df)) (q (w 0x1da418a8275114e 0x16843d680230c2e 0x1684240402382de 0x5be25e89ca8187) (w 0xa3c10182010186 0x167427f87a700e6 0x8c10986a1040e 0x8cc29040c38ed2))))) (q (q (q (q (w 0x19fc26f85271666 0x1ebc2d682d91076 0x75c3a987ad0ed2 0x147420983cc82f3) (w 0x180c43d866b090e 0x5ee54982250c0e 0x5ec3d5823313ad 0x168c3d0808d0086)) (q (w 0x28ec31a817902de 0x21e43a987170486 0x7640e78739114e 0x68c0d2819b03ae) (w 0x1cc10182010326 0x13fc286850b0f4e 0x167438a87a30a0e 0x8c10986a1040e))) (q (q (w 0x8e06187ad0ed2 0x802046c6950afd 0x5e649080c383b2 0x11243cf8a050dad) (w 0x2df457c417b8886 0xb6e03388f483bb 0x229216fcaf712b9 0x1694277430f80ce)) (q (w 0x14421e6c59d0046 0x131c264839f0e46 0x15f2108c2110982 0x88429085270dd2) (w 0x14fc2c0441384be 0x16a43d685a50f5e 0x54436b44818046 0xa1435e848105c2)))) (q (q (q (w 0x204410881930826 0x18242e185bf1162 0x194432586470c92 0x21e45d8817b090a) (w 0x16943d7859d0512 0x16a414587390f5a 0xf3435083b90efe 0x16ac3d084ff0f4e)) (q (w 0x1d4c0bc82b50046 0x8c2d2877f1756 0xdbc0fb8b668423 0x13fc3d382110432) (w 0x84601185a50b52 0x1cc0d9816f0401 0x2ce4556416f8b3a 0x8420d9c1d716e2))) (q (q (w 0x7720b7c02302de 0x110c33641dd9622 0x19c443d84850f3e 0x77439c8093044a) (w 0x73c26f807f02ee 0x7fc57b8203038e 0x1e84021859d0f4a 0x16a43d68b330b56)) (q (w 0x7763a985a50f56 0x764209c0790401 0x15644e385108903 0x12142438445082e) (w 0x21ec549828304f2 0x19bc33886090b7e 0x68c39c80930ce6 0x1c543be81dd0326)))))) (q (q (q (q (q (w 0x1eb42d287af0086 0x1d4c24b87ab0b52 0xee43d2877f0366 0x5bc35085ab0f42) (w 0x109a021c2110046 0xc94011409386fe 0x147a021c8370086 0x15f429385210156)) (q (w 0x5ec24286471162 0x141c14488791762 0x81c0bc87af0b3a 0x1e841e686a10772) (w 0x8c2d280430b56 0x2c5c5d389bc82df 0x1e84283850d0a16 0x81c0d987530b56))) (q (q (w 0x125c59987a50efe 0x5bc2d285a90f5a 0x8e41b80430046 0x1fc021c1a10405) (w 0x10e58c804282df 0x1ea20bdc37f132d 0xe041d440238046 0x1e7c01189be8367)) (q (w 0x84607485ae83bb 0x139a13cc49715c9 0x19ec1eb428386f6 0x64c13243cd8a4a) (w 0xd6e1dd835a882f 0xde6239834706f1 0x80c0e3819311a5 0x9f413043bb8402)))) (q (q (q (w 0x741b0890c888b 0xe2c02283ed011e 0x49424184850b02 0x1a2c08b8115024e) (w 0x182c2ed85e510f6 0x39422482bb0c22 0x110c4ce404585c2 0x80c1d184c6811f)) (q (w 0xe2e444848e822b 0x124a1f0c3e10a6d 0x94449643ed8cb2 0x13be07184f4899b) (w 0x13d630b860b1265 0xe563fb83950751 0x1472108c0e70421 0x19e4249851907c2))) (q (q (w 0xf862da85bb0bde 0x8f21c8c4970721 0x2e1c37a423d8156 0x142e0e784e68927) (w 0x143e0f581f309cd 0x2a1c1368af715b5 0x94c1fc45118346 0x9542ca452b95be)) (q (w 0x2bdc56e453584ae 0x14fe0e189a68a6f 0x143a2a9c19715f1 0x14a4373455580a2) (w 0x9fc18845598dc6 0x15e613f86ce8acb 0x157a113c5ff044d 0x157e33e83110af6))))) (q (q (q (q (w 0x15ee17882f506d1 0x47a2bec4770f79 0x184438405f80be 0x16744df87b8823f) (w 0x340b882728b17 0x2cfc0c88011000e 0x16e603f82048b5f 0x1daa2ddc4770f7d)) (q (w 0x175c07545bf88ee 0x13fc37040018002 0x1ec22e6c6df01d7 0x1fec09345d788ee) (w 0x22c42ce89fe8bb7 0x17be2ee86450bbe 0x17c6195832d0809 0x81c03081930405))) (q (q (w 0x5b404a82268bef 0x5b603f8ad6812b 0x83e13d820f0629 0x74e37f81d31039) (w 0x89e06088a1133d 0x171630b80c10b89 0x3822fdc0791031 0x2a440445ff880e)) (q (w 0xb3453582ce8c3b 0x75c5aa462583ae 0x18d60d28a548c4f 0xb3c0ff8221082d) (w 0x192e2068482882f 0x1312020c3770081 0xdd4214437789a6 0xfde2b8856f07ee)))) (q (q (q (w 0x72c32bc2170401 0x245c53d86b28cb3 0x245c49f86b68cb7 0x2e1c05e86ae8cc7) (w 0x86c0cb82028cdb 0x65c4d082028437 0x6440068b7a8cdf 0x151415385708ceb)) (q (w 0x13dc14146778b3a 0x44006810a8507 0xbdc1798b888cf3 0x1a5647987d88cff) (w 0x139a350c7d912c1 0x5c413646b3870a 0x1ba6003800d0d7b 0xd241a5846f1131))) (q (q (w 0x134085434b8b3a 0x19d433c82ce8217 0x103413f89da88df 0x1c560cf8af88cf3) (w 0x127e251849f0ab5 0x1cea251c8510ee9 0x12fa391c79f0182 0x2af225fc3370662)) (q (w 0xfc066806d034e 0x11be32f846e807f 0x43e0018005021d 0x1af2374c65f0dd1) (w 0x11ec37b46bd82ea 0x31c315473988ee 0xa9c29e85708eff 0xbd41788ab08f3f)))))))) (q (q (q (q (q (q (q (w 0x15e62bc86e48f43 0xda61b4827f164d 0x3400380110c9d 0x1c00886428f47) (w 0x1e0441747af801a 0x15ba406c7b30e32 0x10b42cc482f8a7a 0x20de0f58674885b)) (q (w 0x49a42ec1450e01 0x441e6485f81ca 0x197c1e648638cbe 0x94412c852090f3) (w 0x64400886e884b3 0x195607286548dd3 0x21e21fbc3f70b2d 0x1c6a43cc011167a))) (q (q (w 0x2296008800d000e 0x67c2698b8115f1 0x1f543d748a78b3a 0x22963da88a48f5f) (w 0x274a469c6751705 0x25d246fca8103de 0xbec45248f38176 0xac4aa42fb85fe)) (q (w 0x245e48084e691eb 0x1c5248dcae70755 0x1c5a04715830e 0x28b2490c00d0322) (w 0x20f2496c5a50602 0x1524496483d8666 0x15262d2830109f2 0x25b241ec83d0759)))) (q (q (q (w 0xfe457c492d818e 0x11436e43f991f6 0x1cbc24d871f0f12 0x126e110865f0b92) (w 0x1b622e4c15b0d55 0x70426046ab92ea 0x13aa397c19f0e3f 0x1b743d1478982e6)) (q (w 0x1b1420787a88f47 0x1a5c1dc86e0927f 0x1ab420786d692bb 0x25b6268842892c3) (w 0x2d724bdc081163d 0x85c1874997826a 0x19b612e866c861f 0x1cfa48fc477123d))) (q (q (w 0x62c2a4473f88f6 0x201605188048a93 0x26c24d3c18714c1 0x1454e49af8452) (w 0xd6e19e835a9363 0x229a4acc4a112b1 0x24dc51848a7853e 0x271e5af82cc937b)) (q (w 0x22aa295c8fb0a55 0x2844cb48ab893e 0x269e2d489a6932f 0x229a4d8c0131361) (w 0x33c0b948a7830e 0xc8c2cf49cb81a2 0x234e32f88d28647 0x1d4a4edc3350a3d))))) (q (q (q (q (w 0xba459349e9947e 0xba435049ef85d6 0x17c43be49fd85d6 0x27fe0fa84e88be3) (w 0x5d2464c1971191 0x68c1b74a05846a 0x1d4c2068756944b 0x75c4f98aac8ea7)) (q (w 0x1264513884a93e7 0x28b605180d29453 0x1b1437f88f30dc1 0x68c47785109463) (w 0x28fe2138632946b 0x1bf2525c0791659 0x1d6c36186df11e6 0x28c43ae4a558f4e))) (q (q (w 0x23cc3814a318f52 0x1eb436487610dca 0x1fb427f87e68d93 0x154e0c3855294c3) (w 0xbfe17f8215064d 0xb84535c0e50575 0x207640e86fe94f7 0x2e2254ec2fd1619)) (q (w 0x2af638b8b27081a 0x1edc0948061123d 0x282c328834f0bce 0x1a9441580bb10a2) (w 0x1e9c36186fd0f8a 0x18458547a789fe 0x259c09480e30f72 0x20c256bc0bb0faa)))) (q (q (q (w 0x2e2a56dc3c70886 0x1fdc1e24add89fe 0x1edc1be837f09f6 0x19442f3812700c2) (w 0x1f1447c86a510a2 0x1a9624c84ff0dfa 0x1fac3d4840d0f8d 0x1d4e3a9876091f3)) (q (w 0x27ca56fcb7f0ded 0xc7e2d2831f064a 0x2be613681f70591 0x2be218fc31f0b3d) (w 0xc942cf4af9967e 0x167c2d28a289623 0x8e424081749453 0x28a42d2833f0086))) (q (q (w 0x156a58bc59f1622 0x178440886391332 0x149c36287e115ae 0x2e5c42081d30f4e) (w 0x103424086bd13da 0xcfc58880430b56 0x9bc05a85a51452 0x1f942cf8023162e)) (q (w 0xc3c24d8ab08ab7 0xc3e11c822d02ea 0x2954364881f1461 0x194432485e71022) (w 0x2842938b030906 0x2bbc0698b97014a 0xc3c137815b0b56 0x5540a482df032e)))))) (q (q (q (q (q (w 0x10c514833f0ab6 0x167c2d2831f1622 0xc3e03380c285bf 0x167c2d582df102d) (w 0x23bc192851085bf 0xb7e2cf82df0346 0xb7a18fc17309d1 0x16b42cf42df8646)) (q (w 0xea40f989008647 0xe0c03c820109ce 0x13fc316449b83b2 0x11f4191455b8c86) (w 0x1c9c213462d85be 0x2ac4fd46c986fe 0x2a2c544481f84e6 0x266603781669083))) (q (q (w 0xb34165823502e5 0x1dfe065877e93db 0x28a607d80ed0c9d 0x10fc1e384431345) (w 0x23a443949a38882 0x772518c44308be 0x3f43dc4a55881a 0x2c4624c897e95af)) (q (w 0x16427b80870789 0x1e410083a90fee 0x11f40ec838309ce 0x2caa58bc62d010f) (w 0x2c5e58b8b1f809a 0x2c860eb8235059d 0x1cc2d8837f0f6d 0x11f406380cf0f4e)))) (q (q (q (w 0xf5435247a789fe 0xdac5a8845f00e6 0x2344424837f084e 0x1f44470847d0f4e) (w 0x28e2352cb2109fe 0x194432486211022 0x143428486828f4f 0x1a92341c7a7090e)) (q (w 0x2c5c316855b14aa 0x156c08288488d4b 0x1fca3d3c6a5162e 0x20c42d88a310426) (w 0x2a452a884906fe 0x13fc3b986a50ab6 0x1e9c16f862d162e 0x1e9e13a86828d4b))) (q (q (w 0x21c32180cf11a1 0x87a3f9c6a50c5a 0x28e640c8a318a1e 0x190a58bc1010f71) (w 0x1a943f98b1715ae 0x1a9459086428fe7 0x2c5e35287b895af 0x1842418a9f1335)) (q (w 0x10fc1b5844308be 0x4c3ea8b1706fe 0x1bfc0438ad70c86 0x23e431686a50fe6) (w 0x2c7c043c6a508fa 0x120c030899a95af 0x20c449584430fee 0x2a447c8b1706fe))))) (q (q (q (q (w 0x11f456b86430026 0x1fcc37f87d50c5a 0x1f9404380e30d4a 0x3ec07f8014810f) (w 0x1a9602b8a328c5b 0xb3c275833302e9 0x5e23f9cb2103ae 0x7fa0bcc1d916ce)) (q (w 0x29d44f6499b832e 0x269605589a493db 0x28ce3bd84490da5 0x14923c4c88d0f11) (w 0xaea53ac0a70152 0x187c30883110d1e 0x246648c8a7e8d1f 0xfee1fd81190c29))) (q (q (w 0xf62420c0811081 0xe921ecc00b020e 0x27aa56bc3310666 0xaca1c9c3470726) (w 0x5d435e82730196 0xace0c1817f02e2 0x1c52299c0770a65 0xe041ec453f8a7e)) (q (w 0x124e336849287b3 0xc7a336cb4b09d5 0x5fc1b7431f8302 0x5dc18f471582e2) (w 0x62415788fa863f 0x3fc32149eb831e 0x7544574b1781f6 0xcd40098a82963f)))) (q (q (q (w 0xe5c2704a83866e 0x198e33187329647 0x253a595c2851491 0x225c092494f8ada) (w 0x21d61a08874912f 0x1c4e16b871312e9 0x197a599c65b0629 0xb3416582310396)) (q (w 0x17460d285d09683 0x287c02980f102e5 0x66c1bb4b55909a 0x2d760ea817286ef) (w 0xc4410382d11559 0x266409c4b5f862a 0x287c029884c9333 0x2da617b8a1696c3))) (q (q (w 0x9cc13a82211215 0x9ba485c1a3150e 0x2dee2d78b3f1586 0x9ac0ba802b0409) (w 0xac5b14b81846a 0x2e262f3812496c7 0x276a5c5ca3d0e01 0x124c37549db866e)) (q (w 0xd45ac4493970e 0x199429e886296b3 0x226e44d840490c7 0x1d6e36f82e10eb5) (w 0x6a25c8c88b126d 0xa9455441a9805a 0x75c33642ab8556 0x9d410385108cdb))))))) (q (q (q (q (q (q (w 0x15c25cac3130622 0x29fa5cfc29515e2 0x1fa22edc0e50bb6 0x6f42a94a7f8426) (w 0x2e8e04583a89743 0x2e961d384df098d 0x2e9e001800b01a5 0x25e1ef80971219)) (q (w 0xfae1f580911219 0x492486c4770f75 0x24605b80db0122 0x31606480c50c65) (w 0x1a8258dc00b1635 0x2cc43bb4ba98526 0x24e62d289389663 0x10525d5c14b0e01))) (q (q (w 0x2e921b6c37106da 0x10b21b8c1f903ee 0x167427c850f03e2 0x2e960d08844885b) (w 0x10025d8c93d11b1 0x1e40ba4bb58c6e 0x8d45ab4bb98b72 0x2eee5b180d296af)) (q (w 0x2cfc0ff85550409 0x5c22aac1d504d6 0x9c413781a1046a 0x2b3440c800c977b) (w 0x2ca43bc4bbf83aa 0x131a594c411081e 0x22c1e24bc18346 0x2f1607282269787)))) (q (q (q (w 0x2c925e3c8950805 0x2822592c00d000e 0x78c15e4bc99586 0x196c33141e383d2) (w 0x198e050870e83d3 0x1d520d9c0770365 0x2b0c2b846ab8d56 0x2d7e0eb8b5e9797)) (q (w 0x195a5e6c221044d 0xa5c5a44657839e 0x2be41934b498b3a 0x2be62ce8a231692) (w 0x2d425e7c18f05d2 0x8545564bd186fe 0x20ba556c1cb05d6 0x10dc1eb482f854a))) (q (q (w 0xb2c292867b0152 0x27ca21bc23104b2 0x14960fa8ac903e6 0x1c7e0cd871f13a9) (w 0x6a610081a903fd 0x2f4e1a683550829 0x16e211fc0ab047d 0xe842754bd5834a)) (q (w 0x66603f819897af 0xfc421880a907ad 0x248e49189e087e3 0x2f6617a82f11551) (w 0x21825edc37f0ed5 0x169c11c868910a6 0x1a2623d859f0eea 0x4345d8803512a9))))) (q (q (q (q (w 0x1a2438780d10272 0x1a2623d837f0706 0x1a2423d89c50b3d 0x2cb41c1872a8d13) (w 0x3440b3870f100e 0x11ec09c80cb019e 0x91c15e48078d12 0x2ae2123c2e106c6)) (q (w 0x91c3a68955006a 0x194432385c31162 0xeb41d7812b090a 0x2f6c071847b0752) (w 0x1db451988070da6 0x1daa095c77b0d12 0x237c480424781de 0x2cb4299838313a6))) (q (q (w 0x4e406780d10e1e 0x4ae23d812b048e 0x91e204840b0c5d 0x243a205c2d71231) (w 0x6c400c81e50496 0x37418a809101b6 0xedc45b41b18252 0x2c4432141e58766)) (q (w 0x6840d18a1b109a 0xbdc3d7424b83ae 0x92e0cb824b05e6 0x2cfc3d7825504dd) (w 0x24ba1d9c1970faa 0x185c2ee812700c2 0x1bfc137827512e6 0x68407182c3162e)))) (q (q (q (w 0xbac3ba824b0fda 0x92e1d982f50dc2 0x255c161c49909c5 0xecc0fa81ed0496) (w 0x1e4c4f641f58346 0x190a125c1f50342 0x68412580a712fe 0x7d442681a30932)) (q (w 0x7d40e582c90396 0x190c0eb8b648767 0x1f541d98b3f118e 0x68412581f5032e) (w 0x25545438b1083eb 0x1eba125c1d503ea 0x9540ff8ac503e2 0x92e12581d503ea))) (q (q (w 0x1e4c102804d13d9 0x7d40ea824b0006 0x7d403f88448497 0x9cc12582350c86) (w 0x6c418841f583ea 0x190c58b80828363 0x20e0fa80cf01a2 0x2bdc1028067043d)) (q (w 0x92e3fe8310819f 0x8145b1804d0c85 0x20043ba43b383ea 0x20e4592820705d2) (w 0xb443ea8793125e 0x190c02680e30dfe 0xb3c1d981970342 0x7d45ab80b50106)))))) (q (q (q (q (q (w 0x1dd443886fe8107 0x1841038aa300ea 0x9ac10281ff1702 0x1e4c16880830452) (w 0x7d45ab80b50faa 0x8140268b808107 0xb2416683b384d6 0x75c0fa87930106)) (q (w 0x100c39186f68107 0xede5c5874683eb 0xb7e2ce85a905bd 0x163422f861502c1) (w 0x221453d45338b22 0x18561128b8f0b23 0x18be2ce8b39161d 0x99a344c291179d))) (q (q (w 0x288c10a81cb05d6 0x22545b942678b3a 0x104405e82eb8806 0x2dcc4498a028f27) (w 0xdd61ba84d48ffb 0x1eea400c89b0249 0x3043d548079616 0x21860aa86a890a7)) (q (w 0x224e3f184ff0fd1 0xeda44ac37f0fed 0x6d442248b78102 0x18ca463c1d70402) (w 0x29c08548df97aa 0x76e0ed8aaa8217 0x2466060889b1479 0x11c621f84710881)))) (q (q (q (w 0x5d4199817715a5 0x9ac4224973846a 0x9a64b982691632 0x1f1a03bc07711d9) (w 0x9ac41648ed927e 0x2db4295426984d2 0x8dc32f829f04e2 0x2bf2295c2690452)) (q (w 0x197a416c8fb0542 0x167417788bb1692 0x1f4249fc2670452 0x20c2528a2509fe) (w 0x16741938af90432 0x25fe59e84e892e7 0x8a44bf82191335 0x24fc13389730582))) (q (q (w 0x25ce0eb84e28583 0xa5c32f8b3d0952 0xb0613382290582 0x154414d8a910a55) (w 0x1674133893f0582 0x1a240cb86e88583 0xb04136859d117e 0x1a260508b208a57)) (q (w 0x75416781070f69 0x9bc136868902e2 0xb04295878b139e 0x1e2e27f87d48a57) (w 0x1294253886f0fa2 0x19d418c82c8917f 0xa5c14882670c5e 0x99e160852b117e))))) (q (q (q (q (w 0x9b45b581f70585 0x150429a8a9d04a6 0x1ba2160c59d0b2a 0x149c34042c3952e) (w 0xa6457782c304ea 0x166422182c10586 0x167445d8b490b2a 0x147c21586648533)) (q (w 0xa5c29b42c18cce 0x14da161c219032e 0x8640cb8297106a 0x2aa418c86e88857) (w 0xc6423b834a8633 0xc0418182fd0856 0x276c29b42998532 0x8640cb82970aa6))) (q (q (w 0xc042c782fd0632 0xdbc2ad43018952 0x340c88b3d02e2 0x2122006c0070022) (w 0x2d8c29984db06de 0x2a7410e8b49019a 0xa6418082710266 0xa4413684cd04ce)) (q (w 0x14c435e43198b3a 0xc661488b7d0632 0x1af406685330f71 0x2a7410e83190a62) (w 0xa64138813316fa 0x1674148826d099a 0xc6447788e08633 0xcdc19984ea8633)))) (q (q (q (w 0x96c2c6805e8697 0x9bc0b080a10132 0x1af41158b15125a 0x150424c89a880bf) (w 0x58204cc59d0b2e 0x163412d811d01be 0x26613781330132 0x68c04c822d1621)) (q (w 0x6840fb834b00be 0x167454e821d0632 0x12a45a4800d0522 0x13e414c82670602) (w 0x494381400d8532 0x36006857c80bf 0xa5c2a9833f0a6d 0x2b7204cc219032e))) (q (q (w 0x37e25387d510de 0x8540d181cf03fd 0x23fa08ec4771096 0x2542115c92f0742) (w 0x7dc27442978346 0x2c4c5868499001a 0x2a1c1298251045a 0x4742ce827104de)) (q (w 0x162a14cc2910bae 0x11dc3db431989fe 0x11dc3aa43198632 0x60c03c8296867f) (w 0x68c4778b7d108e 0xd5a295c2910632 0xdc21abc4d715ce 0x274426884291206)))))))))) (q (q (q (q (w 0x20fc26384df06ae 0x34c5dd8b190066 0x2dac1298b7d030e 0x87414c81330a56) (w 0xc640d188ef0a22 0x20b437441338522 0x4cc08e859d0536 0x26423b88a48523)) (q (w 0x175c08e8267001a 0x544069400d8266 0x10c13881370026 0x10ac1618301060e) (w 0x2d2410c819711ee 0x4cc006829b0522 0x19d2006c267023a 0x100a021c1b71212))) (q (q (w 0x292a04cc40f017a 0x11ec5458b1d052e 0x22c4bb411d8102 0x46c4e341339636) (w 0x16945c189df099a 0xb7c2cf413785de 0xcc419983ac84cf 0xa662c889748523)) (q (w 0x3214dc0730755 0x9c2006c26708ea 0x10c139426784d2 0x7b411b89b1172e) (w 0x2e640548a1f12ae 0xd4019895484d3 0xbd45bb85ac8587 0x21341678b3505f2)))) (q (q (w 0xeb448f83cd09be 0xc11b80d10056 0x2b3c1618b5b000a 0xb0c49e42df846e) (w 0xb447a42c385be 0x2012161c00d0586 0xb3a16fcb5703da 0xc060ea82371172)) (q (w 0x13402989630625 0x1bda1abc617060f 0xb441ab85dd024a 0x41c07f80e316c2) (w 0xd5e05a81070ed6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(6,1581239),(8,1026919682631073939),(10,1116972981198831736),(11,141299459285046),(17,2105430),(18,103375185313602399407587400),(27,891813342204723335),(29,12987507738068535484508),(30,123615100291544634567647238),(31,1040432129505370247),(32,1049431081818857606),(33,68915671633577930871070874),(34,2535548817783202240660741470543901),(47,10552654589738923278358),(50,19948530483311984024567814),(52,999913480042717323),(56,8265082709507608666255),(59,102815478571147),(65,12550856816),(67,9150621010532305518689),(70,4612208495362153349176),(71,1585388572453380113),(72,86448526675474818955157523),(73,122060556427411),(74,282270278373146871828672757766),(75,16617236416925606785221221818539524102),(76,12618009843414642122777),(78,1040438178900009113),(86,8458230325794783856397525666996250),(87,4611978784841981575194),(97,11812323467),(98,8928940288138948984946),(103,7084324436910139555979),(108,12617998490),(111,8449626699892155318440),(117,10469826588),(133,8043586647342552670351),(135,981886983952621703),(138,1040455773703241894),(142,12282224791),(143,5276061572045281157142),(149,76171292618133205289123904),(153,999905780307206283),(155,76472048338016765945921694),(182,15503589511),(183,12282364039),(184,873790146729820294),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(188,16913285259),(189,122060489228423),(190,8412728729037172129949),(191,873791246241448070),(192,873793445264703622),(193,873797843311214726),(200,107214464712872),(202,1324114368224616454),(204,11812544647),(206,100616656593031),(212,1035927981665894568),(213,1117019716348854414),(216,29233222134314316329596799643072931737703702249482),(217,999919527759437963),(228,163830185680906),(230,601696894284350885131875041344),(233,16308748318),(237,103366643671179),(238,86),(241,1414190210337841178),(242,117269494288329120636485649),(243,25942769225122153660684405521167855167062856146970),(244,1116998272919207993),(250,103371201177208931308200006),(262,102816283992203),(263,1441187618577784849),(264,117570471193471488694116358),(269,100616656527502),(275,3209985700644520189978),(277,14966825133),(279,68915893003516762278486159),(285,1094477525197996179),(286,950361788171845811),(287,1089987120515678387),(288,1089973376486105234),(290,6863017558368784269427),(291,123314123386405015691821122),(293,2398346976348290105366),(300,133605830926517),(307,842274297670426790),(308,73753441141035734158958730),(316,136905507004585),(321,16980222122),(323,1441187618846318617),(324,15503999111),(325,1117019716349083831),(327,14899847313),(328,14899765390),(331,127005875093643),(332,4611951758295274070038),(333,122059750949009),(341,9187505475537685840044),(344,1116994424628682904),(345,614076899472173896322188918918),(352,1099011914909606109),(353,9482720950654502101127),(365,102816149545099),(367,842273747243294867),(373,284752808613717738307371589654),(381,981890834323800221),(383,1153027619828375709),(384,1094477526070509707),(387,1441237102238375996),(391,11812348043),(395,851283146058317978),(396,1884383),(399,1135013768524284038),(401,1135043460573413568),(412,14794739153262386675778),(415,14966800442),(421,1597610),(424,102816485294234),(425,37783396492999085485949016),(427,73449327933586772866556043),(429,126458938482893),(433,14020088505352482938909),(436,74960116241692341310070841),(437,8412701696993644462222),(438,14698619081),(439,1117019716348870822),(442,128108541452456),(443,136904701427881),(444,133056008249549),(446,139103389311181),(453,633894217187867487858660638914),(455,8265141263449455722638),(456,1139547611231740086),(457,8929291606847666217165),(458,8265141265648747413646),(461,127004197142558),(473,58639802157850231854817431),(475,86447125146319662665621518),(477,53197975208609034126376982),(478,1026937277300359313),(486,1094498968896159890),(491,119860996235410),(492,1089993170312716427),(493,133055538421906),(496,503638508511097501600358499547805483597858),(498,517249969341432039186687935647780430217282),(499,13651153631026661310546),(500,102816283811987),(501,16617236399593237087901235419493253126),(502,27381252195),(504,14832787611),(506,7859263338288086687922),(507,633901773859782876218007158936),(508,5192920855579188991261568262398132),(509,9335065931624010195099),(517,2398342468351354445850),(521,11812552843),(522,14698545350),(523,93698650895144331652816918),(524,14564114486),(526,8412728726838417309849),(527,9187505488733100589209),(528,134702725243050),(531,999920078253801619),(534,1139533315969523885),(538,9445854496203233575094),(539,1094498969231777973),(546,11437274089915626496022),(552,2072801),(556,8412710713539151020189),(557,9335079443522806939842),(560,9335079445721964413122),(561,14966767670),(562,77378373740823565755949180),(563,3247018808625449869326),(565,9335079443521531822237),(566,76171477315283916290687186),(567,564566551271195428713596698780),(568,623989487837070846992120512666),(572,986404327542382734),(576,1441931),(580,127558852821161),(581,37783396492985339442847800),(585,100066162573335),(586,11141374091),(588,16242229475),(589,16913252491),(590,80273610948675),(591,206716307021912),(593,12987372572352199524369),(607,15571148995),(613,36574175471427282584936465),(615,1042471548207216034318083653688),(618,128108541313192),(619,136355079848104),(626,15168282797),(628,138553633112234),(631,1414224301640867890),(633,1639371844329504812),(634,11843327642267988451354),(637,14698545294),(638,138554371571884),(640,26106265702),(645,15839346861),(647,13557440685),(650,7626953570371634206016490371997718),(658,130307296026797),(663,1414215499172503594),(664,1360011),(671,8929264587446643253417),(676,1139547061408506029),(677,999886538786652295),(678,1135041812513849524),(679,1135043461982617780),(681,1089973376754573481),(682,68915671624574579705569419),(684,9298248970029465772060),(685,126453636219014),(687,1020159311048953521966351392824),(690,1441218405574606903),(694,140754200338648),(698,77380550735878780488188084),(700,9150404801458388541468),(701,6973711533059362496566),(706,9482743481300378353868),(713,12617969311018801094687),(727,68915671624575129729958038),(728,1035949973643051142),(729,14499438098204019736582),(730,14315123789751604543522),(731,14942159955973048975366),(732,11409866887),(733,16913260668),(734,3449143),(735,14966849600),(736,235851754471504),(737,3547451),(738,11843201539279130345503),(739,133605831155925),(740,1116998820728602640),(741,3481873),(742,15436316700),(744,127005405356167),(745,3514649),(746,3547417),(748,3416349),(749,2398342468350616248334),(750,3383583),(754,3514655),(755,3547423),(756,14499591230488700059682),(757,30225064149931420949954570),(758,12215115830),(759,710652846410155876390106005564),(760,22951780374),(763,3288653839),(764,16980582622),(765,11409891467),(766,3350827),(767,6789090952341407989849),(768,122059750563975),(770,2066283061724846407694),(772,3547447),(773,3383611),(774,3416379),(777,13872496542762679066649),(778,37783174879836731571675161),(782,119861331779739),(784,3547457),(785,14647165200672710262850),(786,9298023807093950349466),(787,102815478456455),(788,14942313105852063088706),(789,711649014735487006),(790,9150427321111833264248),(793,1089951383434608754),(794,15571148935),(795,3383639),(796,3449175),(797,3514711),(801,80273610948720),(805,1585333595798208599),(806,999913479908810891),(807,702641815480746012),(809,15838961803),(810,10588701346725873573917),(811,11611021454),(812,102815948218510),(813,1116992773347090489),(815,1026919683100868776),(816,1441187618846343197),(817,7084247865269100265536),(818,1099011914909565140),(819,133605831188693),(820,3383667),(821,3416435),(822,8338910209402127761564),(823,100616656568462),(826,1026919682631098536),(827,9335174020214291865753),(828,36573585126071831024336951),(829,133605831123122),(831,9335061411529963667552),(832,4464634536726975152184),(833,4464621025927824416824),(835,981886983818403975),(836,102816619356307),(838,37783396492990288788676637),(839,129361814882671981649944602),(842,15369650290),(848,1089970077414260850),(850,122059750727819),(853,10552519497145680912406),(856,74959009283906837427200087),(857,129757070311563),(862,7158165463545855164550),(864,123155503849561),(868,1135031365811265683),(870,1153027619290587193),(884,8412544060560386654376),(893,1013430325970452510),(900,819735405792378934),(901,837749804301860922),(903,864771402066083904),(904,2040033),(905,2398342472748662759446),(906,74961924229789240857280646),(907,98967590600790),(909,119856566452358),(910,1008886590141939808),(911,127008761004201),(913,119858981494807),(915,138553633513674),(917,1135040712263958730),(918,138553633497292),(919,1040455771018895529),(924,1826846),(927,13960265887),(936,8412728729038447321282),(937,1117015865373171770),(941,8486340029207381065789),(959,6752197464743073595422),(964,559616001257534287984670621830),(965,1876071),(969,299616249334424700353090347033),(975,9445854495651665453209),(976,6973711525362110013470),(977,810742502202245148),(979,6825840304956363178049),(983,98967590600816),(1010,16644882552),(1017,8338770595062685450374),(1018,122059348295819),(1019,122059348320398),(1020,141300801806478),(1021,2629919),(1022,37783174906860530037088278),(1023,9150621011629736509529),(1024,3210102802479893921814),(1025,1117015863091658841),(1026,103366643605651),(1027,8929251059053427277938),(1028,119861331779730),(1029,1094478076094881962),(1030,65889556564314830814937128),(1031,157784281120816),(1032,3449209),(1033,12618009843415447429145),(1034,133606233923782),(1035,15436873824),(1036,11409891470),(1037,4464634536726706651192),(1038,15436333086),(1039,8929174493463661822102),(1040,2892063),(1041,4464580488031405129753),(1042,3579064711049407315982),(1043,173179591688272),(1044,1589803657770385434),(1045,1035907085978312785),(1046,1153058409174270135),(1047,9445854495652739293365),(1048,14765744338),(1049,3579064711049407315990),(1051,1026919682966642856),(1052,873795096142897298),(1053,15101149329),(1054,8412715216040072102030),(1055,127558852591799),(1056,87420973432966),(1057,188580270710872),(1058,12550717582),(1059,101167351931015),(1061,1884378),(1062,1094478076094898346),(1063,15436562490),(1064,1585329197751664657),(1065,1089933785677684759),(1066,15436611648),(1067,127558852591751),(1068,8965991420966902775942),(1069,1013431975237787790),(1070,1089977222964330526),(1071,1288061931101593614),(1072,1089977223232765968),(1073,616567590220394196610464448680),(1074,1288059732078305294),(1075,1089968424253653008),(1076,2629947),(1077,1040442577953046670),(1078,13624377372),(1080,2398346971950243561486),(1081,3579082729848245289008),(1082,1008927827197239452),(1083,4612172460519632535612),(1084,8966144560396730990760),(1085,3514721),(1086,176478126571608),(1087,29319845686888028321480733),(1088,157786428899408),(1089,37782916774043986845720624),(1090,2580767),(1091,8265136760946588352608),(1092,1026944424327389378),(1093,878304192523108507),(1094,122060556427459),(1095,3383607),(1096,37783396492985339442855992),(1097,16242229362),(1098,122060489171086),(1099,2066283055127776673814),(1100,140754468774108),(1101,1292580927314640918),(1102,3247018808625449877526),(1103,3088727),(1104,1292563883072307222),(1105,10588822941716789379103),(1106,119858848432296),(1107,76473745609628124609700009),(1108,127005875388566),(1109,62476231120297846563851675032787419202),(1110,1117015865104736310),(1111,1035927981263011974),(1112,3416445),(1113,9150593972441799458873),(1114,11812552863),(1115,86447125146311416328413198),(1117,140754468774076),(1118,109412816633991),(1119,1876151),(1120,133606032556210),(1121,16309330098),(1122,1139516821147631770),(1123,12550742158),(1124,102816619561129),(1125,999886538786652299),(1126,999901932284985483),(1127,15839346875),(1128,10671571094),(1129,76472970675220451356410024),(1130,133606502359210),(1131,16980361409),(1132,2097377),(1133,133606166642866),(1134,126457260597382),(1135,8929264556657632952434),(1136,1884355),(1137,127005875323022),(1138,4464503924087350042638),(1139,1134992872366907451),(1140,8486340029205837258813),(1141,8929061886975671803965),(1142,123155503775833),(1143,15503745190),(1144,2398328957551734079502),(1145,10551929455767118389273),(1148,136354475147353),(1149,140754200338616),(1150,842274297670213779),(1151,13557538989),(1152,138554371612844),(1153,123159598211216),(1154,1040453573673074823),(1155,124807925784691),(1156,102816753819802),(1157,69822218266651494795665434),(1158,16242172018),(1159,2028404384168011861222355525255174),(1160,767589925606682630207989800998),(1161,9298275992726473170974),(1162,13651153631026661179442),(1163,1135022018619867306),(1164,3210102802481504575502),(1165,9150634521332194541710),(1166,15167873163),(1167,14698463374),(1168,1026919682631073959),(1169,37783396443450692887576605),(1170,12550799502),(1171,7084261359569871495198),(1172,13651108582383788974135),(1173,626466576841461225469628711106),(1174,828762948898070675),(1175,12684992654),(1176,9482639867718797721756),(1177,11585073225236054728730),(1178,11611193486),(1179,122060489121946),(1180,1139544860908855483),(1181,1396207697464320022),(1184,8412728729038447247554),(1185,7084252354570109820987),(1186,13960298655),(1187,15101313233),(1188,864790646137094288),(1189,77380550735878780488450260),(1190,113643639274792352479641625),(1191,9445854496202361077960),(1192,11141234827),(1193,13557612703),(1195,1094477526070542490),(1196,33853944717761840547381292),(1197,8966135555399117086874),(1198,702640713217220636),(1199,122060556427418),(1200,702645111263797276),(1202,157786428899416),(1203,1288077324264357913),(1204,1094498968359362743),(1205,133056142303399),(1206,75264229494203688565768344),(1207,134156727935186),(1208,1292566082363932698),(1209,15839543483),(1210,1288061931101593622),(1212,1765467131706925062),(1213,9799065630),(1214,77682782163752040904728759),(1216,102815746965565),(1217,2066283061724846440470),(1218,188568324718606),(1219,3247018815222519611406),(1220,3247018808627060531226),(1221,193528073035868),(1222,15101313217),(1223,16711925953),(1224,29319698144468883112124441),(1225,8301854575722788700294),(1226,122059347337287),(1227,85222285762590),(1228,554664240067104857491466551446),(1230,1585329197751697425),(1231,1288077325875011610),(1232,824256049930616982),(1233,549711573584510956456020467734),(1234,116010826260627),(1235,9298280542513239957673),(1236,1851531),(1237,1121529913046130869),(1238,16711950558),(1239,8966135536155247419546),(1241,16980386014),(1242,999920078253432971),(1243,1121529911972389045),(1244,999920078253867213),(1245,9298276039463033012434),(1246,68916963058801972490772634),(1247,2097371),(1248,100065759912075),(1249,11437373169657520209951),(1252,123709756711122),(1253,7158160953350030549130),(1254,102816283967515),(1257,133606502359242),(1258,127005405561001),(1259,1139544311555596466),(1260,307039356319737415769300418588),(1262,1819510327235371014),(1264,1585335794821431325),(1265,8929066404872709161106),(1266,3579082725447916797974),(1267,1139544311555645621),(1268,1116994972370542650),(1269,9445854487953473454232),(1271,9150454359204419666040),(1272,1540347076943732806),(1273,138551083098288),(1274,1860102650487038022),(1275,1094477526137757862),(1276,4612172460518827057181),(1277,8929061901822569136274),(1278,8929093430319905046642),(1279,1135037413393408170),(1280,136904701657289),(1281,1441220604597854264),(1282,7158178974346951868550),(1283,1441220604597854256),(1284,8929070911221921120426),(1285,3579060207452397232153),(1286,842273746773524627),(1287,9445854495651665469621),(1288,1135041812513849533),(1289,133056746537162),(1290,4612208486566060326968),(1291,1094478076094898349),(1292,1288059732078313497),(1293,103366643761299),(1294,68916963058805820916039834),(1295,1094478076094898330),(1296,1121529911972421813),(1298,1117019716348993704),(1299,138554707296475),(1300,6899798441129537486876),(1301,14698619093),(1302,806231204919697542),(1303,134702725243034),(1304,909832689724752016),(1306,127005942538416),(1307,1040453573673566409),(1308,7453349394225302732942),(1309,123616834470152191827386402),(1310,1288077325875011598),(1311,599230082514666456780905693298),(1312,1121529913046376658),(1313,8966117539350199099539),(1314,76171477324280667164786838),(1315,14020088508101262188604),(1316,571996609764109550677930729494),(1317,15436857483),(1318,1585333595798167632),(1319,122055320805447),(1320,127008492830855),(1321,127008761110663),(1322,8120967257),(1323,127558852468871),(1324,9445854489054595588249),(1325,8744783628215627874498),(1326,2066283061724846432270),(1327,9445872510050443428021),(1328,16913318012),(1329,2398346977998698528794),(1330,116009685147786),(1331,114860939934229745460019260),(1332,1932106369059192849),(1333,11584825526706189361181),(1334,9298023808193931911324),(1335,8265082702908995371160),(1336,15839346827),(1337,15436529718),(1338,133605830647955),(1339,873796744135131270),(1340,4612122915974116933661),(1341,11585118260681968443421),(1342,12550815898),(1343,1089933786348920849),(1344,133606166577322),(1345,133603750527158),(1346,1089973926375932043),(1347,127005942538390),(1348,873778601589293190),(1349,1597599),(1350,15168397482),(1351,633901773675225360191439995036),(1353,11437499272096421175334),(1354,127008760782983),(1356,7158165463546727645322),(1357,623989487837070845890461401242),(1359,837756402579406875),(1360,1026926829993599118),(1362,3209985700644520189966),(1363,9298276039463032750258),(1364,1026919682899542184),(1366,106665581437101),(1367,873801694353686701),(1368,810742502202261534),(1369,864790096045736000),(1370,8191196629278802469006),(1371,873797844183695503),(1373,8191340768108727459987),(1374,9150593965844059193433),(1375,133606166544550),(1376,133606233923750),(1377,102816753819818),(1378,12416532649),(1379,76473487157030168680571050),(1380,139103389049005),(1381,16980394157),(1382,102815948292238),(1384,1135026963334570077),(1385,15168258235),(1386,1135030266030686301),(1387,14899871939),(1388,127008761053319),(1389,14697603155),(1391,981871590654828571),(1392,130307631538349),(1393,9150404799260976144438),(1394,136904701657257),(1395,136355079921832),(1396,1117015863091470423),(1397,8929061901821495361671),(1398,8080547694432385982598),(1399,136354475475033),(1400,1103483076057931942),(1401,8929233021562488823895),(1402,837756402579759239),(1403,11812520075),(1405,15637749902),(1407,752188558744305798),(1408,7158183480143924879494),(1409,76170591776981236353024093),(1410,16443203765),(1411,123159866613912),(1412,15101288593),(1413,1026941124584095886),(1421,106664440324235),(1422,7158160946752423837834),(1423,8486344547101800751238),(1424,102816619380883),(1425,124258841370826),(1426,8412589094906856013966),(1427,1116991675178483832),(1428,9482491193949271097369),(1429,571996609764109550677863374870),(1431,8412701692592913498251),(1432,1089958528649265216),(1433,11807033199947460124720),(1434,8043492070650799120522),(1435,1013430877135913114),(1436,8412584596256037666984),(1437,8375673092610463187110),(1438,124806650757288),(1439,8412557571359201657000),(1440,8966144543904526303386),(1441,8412526040113757872262),(1442,9445602263833815376039),(1443,9150404784419448447030),(1445,65893947393870761792094364),(1446,106665245892784),(1447,623993417178062015559204397198),(1448,120410617757850),(1449,68915671624569631903293594),(1450,73449401725068868234485894),(1452,109413756493959),(1454,873801143523885190),(1455,1441258545936343096),(1456,1094478076094898315),(1457,100616723685511),(1459,138553633153194),(1460,1139544308938367149),(1461,127005942538418),(1463,127006546411689),(1464,127006546550953),(1465,11437499272096421175318),(1466,1022419932166848682),(1468,103366643785875),(1469,68915671624570731549229206),(1470,828762948898177171),(1471,981870484633411611),(1474,1139544861982597307),(1475,100065758928919),(1476,238046348001302),(1478,11437373169657520111647),(1480,8191340764260302307484),(1481,1441187618913443865),(1482,11806956645352944967740),(1485,11812519951),(1486,227051231723542),(1487,9445854480806043885734),(1488,1089973376687415465),(1489,999910179830112398),(1490,102816619282567),(1491,86871620378763),(1492,73146838206245638688153714),(1493,1089994814613504030),(1494,1855551770315939888),(1495,123315045737123898500644930),(1496,123709957914766),(1497,828762947891437703),(1498,1860035030454779926),(1499,1040432681274515591),(1500,7158142938402234974351),(1502,7158178974896976216202),(1503,8412557569708256247947),(1504,127008761233591),(1505,1008921229187940529),(1506,26296313544650701335158813),(1507,1400667868462891030),(1508,8929070911222122463402),(1509,77380440032882043422941354),(1510,6604326222345617530906),(1512,14698561690),(1513,69823878784447326981816514),(1514,15503540359),(1515,124259780608143),(1516,8412566580757278294173),(1517,13624672320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574920,get4 s2574920 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574920 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14844d784ab1685 0xeb42d8819f097a 0x255c0f6804f00ae 0x2d8411b830106ae) (w 0x10c59e88c08603 0x6dc11b895703da 0x16244be41ed84aa 0x2cf21abc2370a42)) (q (w 0x6dc12a8357041a 0x2d84180827304de 0x24bc59e4255846e 0x9a413981b704ae) (w 0x8dc13784a502ee 0x177409386f68603 0xc443b543718c2e 0x3ec180806106e2))) (q (q (w 0xb440f680e3020a 0x9bc12a817704ea 0x2cf45bc823704e6 0x12940bb826904ae) (w 0x9cc13781b704aa 0x29d40b84269846e 0x25a41ab8335143e 0x8dc139826f04d2)) (q (w 0xcd44b4426984aa 0x2134402817302ee 0xd5c53289f68603 0x1a240bb435792d2) (w 0x954134830106ae 0x287a12ac00d0586 0x8dc137827303da 0x95612a859e83db)))) (q (q (q (w 0x18ca134c18b158d 0x9b2161c105020e 0x201409c426784ce 0xc065da86168273) (w 0x28a21abc0cd0efd 0x14e428f437181fe 0x10ae149892c8853 0x6ca266c00f1635)) (q (w 0x16a441741b388ee 0x148623d854a8a23 0xf621c9c3990725 0x14944b9439988ee) (w 0x6460c88b2487b3 0x1e4a0b5c16b0bd5 0xb141d94525850a 0x4ce00781328767))) (q (q (w 0x2efa04bc32d012d 0x11d45d8452b81fe 0x14d62a880868a67 0x14aa29bc4770d91) (w 0x11cc4c6452b80ea 0x152e064854a8afb 0xb2c49c83f10a45 0xbcc59e42cb85de)) (q (w 0x1fc48d458985ee 0xd6442b816d0382 0x1baa2c6c59d0b17 0x81c5cd458f924e) (w 0x1fdc52d83a88b23 0x175e05d86be8b2b 0x234a2f5c2fd14bd 0x1afa317c2ef1176))))) (q (q (q (q (w 0x1b262438689881e 0x26823bfcb670401 0x163c3814793836a 0x20be13f8a028b1f) (w 0x1d8a0adc15b0d45 0xb9e47386d105ce 0x15ca3b1cbb90409 0x220a41ac29515e2)) (q (w 0x7643b1484985b2 0x2dac0d180c714ee 0x3f4387484d950e 0x20a424248578202) (w 0x1db417081c71053 0x110c3a8877b040a 0x1fdc49583af006a 0xdfc27d891f1062))) (q (q (w 0x20423d87710ece 0x1b4c081874d01c6 0x2f423fbcbd101de 0x247a3fbc7f710ae) (w 0x1c3c468886f8066 0x220e3fb808108f2 0xeb445cc35910a9 0x11ec42b87f70872)) (q (w 0x2cbc44144398102 0x2043b887670872 0x10ac42386bc8873 0xd457f442b8526) (w 0x28e23fbc84501f6 0x1e4c10f48478102 0x340458847039e 0x1f9c46b8772908f)))) (q (q (q (w 0x170c15e875b11d2 0x1d6e3e284870ca2 0x80c266803502e5 0x17fa3b9c081116a) (w 0x1d6c0c381bd0166 0x123410f81671206 0x213c23d89bf064a 0x38c086808b075e)) (q (w 0x8140e389350052 0x1fdc4708773006a 0x2a42ad80330102 0x50448183d68053) (w 0x2642059c0a901de 0x5143e386c511da 0x1b842058775029a 0x2cc01484ff0e8a))) (q (q (w 0xe74045884703ba 0x81c1a780e3075e 0x1fdc42788e10ee6 0xd410281c70066) (w 0xa604080a90ab6 0x21542cd80af14c1 0x137409f811907e6 0x13ec1d4868707ae)) (q (w 0xfc410281c70052 0x1fdc2ad884f006a 0x81c071808108f6 0x292c47080a90ee6) (w 0x4f4059402988f6 0x1cfc4a98383021a 0x2040548029123e 0xb6411287f08053)))))) (q (q (q (q (q (w 0x10d2059c2bd057e 0x33a08cc53d1356 0x77c0b540cf83b2 0x59e15d82b90096) (w 0x77e357828d0e05 0xb220f3c36103cd 0x1182085c2cd0216 0xd8623486dd0daa)) (q (w 0x24ca1f8cb7f0ea9 0x177c3068b730d9a 0x1daa205c5e10b7a 0x99a230c6bf04fa) (w 0x13fc36f419f833e 0x1c0c20886ae88d3 0x1b3c00686d28bff 0x2eda343c285051a))) (q (q (w 0x79c24146cd8542 0x19141898311090a 0x177c2ee85d90c2e 0x1a1c35641e785ae) (w 0xd2e0eb834a8d0f 0x125c53a473f96be 0x1dce43d808e8eb7 0xdb6515836d0699)) (q (w 0x1f1624385090ac5 0xfaa42bc06114b9 0x216453e436586ca 0x2166030891887d7) (w 0x102405c2e91015 0xa845d94041838a 0x220e00685be838b 0x23063b580e31615)))) (q (q (q (w 0x33435b840f1066 0x1db43b38771016a 0x189c4fd48d3801a 0xf0c4698855034e) (w 0x220c03683ab075e 0x1c3c45c800d0e1e 0xda0d3c00d0ed2 0x1bbc45c83ab0112)) (q (w 0x1c3c441806d034e 0x241442a4037801a 0x1b43b683c30113 0x15ca0d3c00d1106) (w 0x10343bc82a10a76 0x67426a800d080e 0x3459486b7007e 0x24aa1e1c59f090e))) (q (q (w 0x1484086837f079e 0x1dc4068813d0256 0x34387806d0ece 0xfc42a412b84aa) (w 0x1d3436988f30d6e 0x1daa290c00d0dde 0x11644184627801a 0x148431383cf1173)) (q (w 0xf0c32885e70256 0x1dc41d783c1077a 0x1c3c44182550ece 0xdc0d38089001a) (w 0x1c3c03687691106 0x22e457a4037801a 0x2261a18b0b079e 0x2152095c00d17b5))))) (q (q (q (q (w 0x61c0e082411582 0x69c2158836834f 0x18442f289670d6e 0x1d9c3b88221057e) (w 0x71c03f82030e9a 0x3438781a10b72 0xf0e006821e834f 0xf0c0de8b6b10a9)) (q (w 0x73c03f8203034e 0x3438781a10b72 0x3444238944834f 0x1c3c03f81a10406) (w 0x69c37743c3801a 0x4ae095800d0786 0x343b387711181 0x34387807f0256))) (q (q (w 0x69e03f8ba48257 0x1da401b812b0e1e 0x15ac1334037801a 0xf0e20683fe8257) (w 0xf3e38088330f91 0x2292290c28d0d05 0xd2441685a10e5a 0x68449a8007167a)) (q (w 0x2a640b2462780fe 0x3431381bd0436 0x80c00180050012 0x1802313c07f0342) (w 0x15bc2ce838f0116 0x94c1388203106a 0x189c14a8b5904da 0xdd2129c07f0342)))) (q (q (q (w 0x167426f8b9f14a6 0x87c0458601074e 0x1fc10185b9001a 0xa545ac8271030e) (w 0x1fc0d089350342 0x6840e282530c4e 0x94e0028aea838b 0x1a720e2c7110389)) (q (w 0x5ea1bac76d0946 0x2940f6417b88ee 0x8dc4b483cd0152 0xe3e1c18a7083db) (w 0x128e05280a117a1 0x189e0018079163d 0x1cc34ec4fb0db1 0xb9c1038aae8d6f))) (q (q (w 0x1da6188831505a2 0x20b627f81a30dbd 0x9b241ac6e104ce 0x9c2423c6e1105a) (w 0x1b544238a77105a 0x211e00580050dc2 0x81c0d084cd0d79 0xaec30586170626)) (q (w 0x1b5413782710442 0x1b442d486d305ce 0x38c42385a1106a 0x9ae13582049107) (w 0x2bb44b08ad50905 0x21ec09286cb0196 0xc1c30b861f0bba 0x14c026826b04da))))))) (q (q (q (q (q (q (w 0x169c36d86d50c9e 0x20d42d486d305ce 0x2d407188470b42 0x34457a40539106) (w 0x14e41a888300a6 0x169c2ce8a9b0db1 0x13e028804f0b42 0x16402e84710db1)) (q (w 0x16742d3804f0b42 0x81202cc1d900a6 0x1b8402c8057105a 0x10fa027c053009e) (w 0x1b6430f83850ee6 0x13c34b8213140e 0x1b442d086e70dc2 0x1b6c3698053106a))) (q (q (w 0x13e2ce85a70b52 0x211c02781c50c9d 0x110c436843e809f 0x1b6c2ce84850db2) (w 0x281c30f887b0b4e 0x16a436985a10dce 0x14e09082b515ea 0xebc4ae806d0d39)) (q (w 0x14e2d386db00a6 0x166221886d084d 0xb64533805d8b3a 0x187c43d86191162) (w 0x1b9c2d486d3140e 0x16842d386db0dc2 0x14e029864f0db2 0x30402e850d13c9)))) (q (q (q (w 0x1b842d386db0dae 0x17636c804f0d9e 0x174071886d0881 0x17636c859d07aa) (w 0x1b9c16c80730775 0x8942d486d30b42 0x1b602786cf0dc6 0x1b4135c0c103b9)) (q (w 0x81c02786cf00ba 0x1b4c37082130d2e 0x1744234405d8b52 0x84c34b805d0c9e) (w 0x1b4c3708053040e 0x38c48840538b52 0x223c30582bd00bb 0x1ab413e83110c2e))) (q (q (w 0x8040c981c70286 0x84c34b806f0406 0x1b3c370859d040e 0x168437382d9009e) (w 0x14c36585a90da6 0x71c02e80ae80db 0x167410182010326 0x185c447804f0d9e)) (q (w 0x1b4c2d086e7140e 0x22c35b405d8b52 0x50c356827d00ba 0x1b3c2d486d300de) (w 0x16436c405d809e 0x167402e8697133a 0x21ec37085a70db6 0x16843738a070c3e))))) (q (q (q (q (w 0x26202cc5a90da6 0x1ab44a986d7069e 0x1b9c50386170c6e 0x2064518820080bb) (w 0x50c07180af038e 0x1674436805d0a96 0x168437385a70db6 0x193c03d85a90da6)) (q (w 0x14c365806d00b2 0x21f2029c04f0d9e 0x29416883111606 0x25844cc859d100a) (w 0x1b6c00283710b42 0x1b3c356827d0b3a 0x16a42d386d3009e 0x1640408ab480b3))) (q (q (w 0x16602986d10b3a 0x1762d485a702c5 0x16a40398acd0c49 0x14c368805d0b42) (w 0x12f4274405d80b2 0x22bc32c83ab108a 0x16741d7895d00e6 0x75c2d386db0b42)) (q (w 0x1b3c13589e480db 0x13c2d386db00da 0x174071810515aa 0x169c00280590d96) (w 0x13e02986d10b42 0x193c02cc1d717a9 0x11a402986d1009e 0x16436f404f8dc2)))) (q (q (q (w 0xe0c027405389fe 0x1fd425e853080bb 0x167427f86df02f2 0x13c036c6e10b42) (w 0xb6c34b404f80ba 0x280c10382130da2 0x168437386e1062a 0x13c13a85a90da6)) (q (w 0xebc034895c80bb 0x17430f887b090a 0x1762d386db0b3a 0x1a602781d71585) (w 0x16a415781bd0331 0x21ec01d406f809e 0xab43d187690c3e 0x167436a81c500de))) (q (q (w 0x9d436986db0b42 0x16a42d38069009e 0x193c47f8b788077 0x286a037c05d0076) (w 0x193c037830903ae 0x16a42d080690076 0x21ec533403b80ba 0xc4430c861f1162)) (q (w 0x1b9c37085a70db6 0x1b4c173804f04ea 0xee2d0803b0b52 0x15ac57a86350051) (w 0x109c327843f0876 0x167401d844315a2 0x1b6c03685a1009e 0x1b432780530b4e)))))) (q (q (q (q (q (w 0xec2218ad1084e 0x1b842d386db0b3a 0x2522014c86d0b42 0x12f44d4403b830e) (w 0xeb427f86df0a62 0x1b841c180790b3a 0x1761a78858809f 0x1a627f858d0dbd)) (q (w 0x147c21e85871375 0x29d42ce83d512b6 0x1be01486d900db 0x1b7c0ccc1a50355) (w 0x1bc327807f01d6 0x662037c029009e 0x70c1b740eb952a 0x125c03741998982))) (q (q (w 0xab6206868280df 0x2b52037c06f08d1 0xb6e2ce8443084e 0x157a183c0cd0c9d) (w 0xdc631e86370c42 0x8a037c06f0dc1 0x8e01486e5081a 0x186430d82d1099d)) (q (w 0xe160eb8b5f1436 0x185c1fe86691229 0x1b4450182250ffa 0x1b543678579070a) (w 0x1b9c37085590da6 0x168c36b806f0dc6 0x1b9401186db0b56 0x2f4436c40238052)))) (q (q (q (w 0x2834139881f014e 0x8c063806f105a 0x1b5c20886ad0dc2 0x193a011c0290dca) (w 0x13c370802300d2 0xb9c44840238052 0x1a0c36d85a30dce 0xa4372806f0dc6)) (q (w 0xe1432740698046 0x168c373855900a6 0x13c36a86830db6 0x8c01486e500de) (w 0x14e36986e100d2 0x1b5447e83071779 0x3341294069809e 0x31c54385cc860f))) (q (q (w 0x15e403483070c9e 0x1b9402982750d0e 0x1b4c037804f0052 0xdfc16d864e80a7) (w 0x13c1a98ad50b1a 0x17342d586db0dc2 0x1b9c01180290dca 0x14c03786e30b4a)) (q (w 0x27244448bd28047 0x289c2488517078e 0x138a014c51306f2 0x143443b404f93fe) (w 0x75418b40538a0e 0x20da034cb010a56 0x1ec0ba406f849e 0x29f45908495108a))))) (q (q (q (q (w 0x9cc3c9806e818f 0x8b41e6406f9532 0x1be0fb806e85b7 0x125c3ad891d0219) (w 0x7de05e81dc821b 0x27ca18bc0790029 0xde60eb804f16ce 0x126402c82c30f75)) (q (w 0xe9a161c1d7059a 0x194c4a8890112d6 0x2f540bb804d00aa 0x2dc44fe8a1b059a) (w 0x12640eb8797155a 0x214c3a3438586f2 0xff607d86328777 0x2282208c3590c65))) (q (q (w 0x10ee05c8a19050a 0x28fa21ec47b11ad 0x11a623b837f02f6 0x75c55a88df1125) (w 0x4ec475808103b6 0x11c616881450eee 0xb4409e81db11d5 0x133e018884483b7)) (q (w 0x76c10f84f9071d 0x80440c88d70eee 0x1a0a03ac1d900ea 0x68c3f7865b0d82) (w 0x5043e488930bf2 0x81423887e911d6 0x18cc0d2889283b7 0x8140ed80d901f6)))) (q (q (q (w 0x1a0a03ac07505a2 0x17e43f7828d0836 0x76e47581410f92 0x75c06c812d00e9) (w 0x1b1c3f482d103b6 0x235c3bb407588e2 0xadc04a407580ea 0x984024824d0032)) (q (w 0x2194309812501ba 0x106c3ca80b9050a 0x342908776812b 0x182440880950e8e) (w 0x194432485e70baa 0x1a0a04ac41b090e 0x76e13a80b994aa 0x167c3bb858d109a))) (q (q (w 0x17e43f78797001a 0x9363f484ff0fc6 0x1eea238c40d0f55 0x267c1e380e317a2) (w 0x9fc34144f98b26 0x1d1c23888d70eee 0x1fbc04a86c7049a 0x1b1a04ac7e90bf2)) (q (w 0x100c3a380bb049a 0x19f42f3863709f2 0xf7420688ab0d0a 0xd3c1aa834d0f56) (w 0x1aa4039828f0756 0xee41da83b10a12 0x1f643ca8095075e 0x17e43f785770f2e)))))))) (q (q (q (q (q (q (q (w 0x2563f484ff0fc6 0x1c0404a84510f91 0x4dc504407580ea 0x4de00681d715a6) (w 0x18cc53b80fb14f9 0x1ec267424d8f2e 0x1f64034424d849a 0x93407f80030f2e)) (q (w 0x184103887080d3 0x3446388c90eee 0x29f44f182d10aaa 0x2c05a87d901b2) (w 0x25ac3fa41d583aa 0x247402a804d108a 0x156034870103aa 0x1a6018802b1089))) (q (q (w 0x1a43198a7707d1 0x15ba02ac79700aa 0x16740eb8ac30842 0x29ec442885e80d3) (w 0x1794429897483ab 0x68c15e87470c22 0xb841008203038e 0x1d7c3f8889301ca)) (q (w 0x25d2126c7010dc6 0x71c2ee88e30776 0xb8418980af0c2e 0x22221ddc20701ca) (w 0x20c427d87c907ea 0x2b422187bb0892 0x25d414c85df0442 0xc8418d874710a6)))) (q (q (q (w 0xeec3bb800d1542 0x1e5c3ec824d1126 0x1b8c38080e50fe2 0x1e451f424d8ebe) (w 0x1eec23b837f00fe 0xc6c35080ad0886 0x1ddc10c82150642 0x1b8c17082070626)) (q (w 0xefc50e40ad8fe2 0x11dc1bf87c90152 0x1eec224883108d2 0x1b8c3f887d90886) (w 0x21401c86c68637 0x1414283815d02d6 0x160c3e481e1008e 0x1f5c18d899d022e))) (q (q (w 0x197201cc6e30fe2 0x16c0e484f30bfa 0x45c2c181e1008e 0x18cc01c87e8808f) (w 0x176403980790d52 0x19142f185cb1162 0x185c05681ff005a 0x183415e81c70bba)) (q (w 0x217c17080e50bbe 0x75400687470446 0x1c043f886e300c2 0x1cc53f86a88073) (w 0x185c01c87770626 0x934030885f0bba 0x1d7c37182e10e02 0x22c402340398fe2))))) (q (q (q (q (w 0x121459840478bb2 0x13ec3dd405b8626 0x38c40340858102 0x16a056c7970fb2) (w 0x2bb202dc6190c8e 0x71c585820517aa 0x16c30682bd0f76 0x20405687970fb2)) (q (w 0x11e40808410822f 0x1eec4188b0b123e 0x2141d781170886 0x1f6410384ff0fc6) (w 0x1fc437182e10f2e 0x2b405740858102 0x52c3bb86a90426 0x16a08bc081029a))) (q (q (w 0x182c306868b148e 0x112405682bd00a6 0x8040e381170f92 0xb8404087e9010a) (w 0xe43f8875f0dc6 0xdfc1ac8a128073 0x16e03f810f123e 0x21607980f70c65)) (q (w 0xe2087c2a704b5 0x49c380411782b2 0x45a0e4c0610102 0x243a0eac577056a) (w 0x82400e8063016e 0x1aa40938125050e 0x54c0ab87010d8e 0x1e5439480390282)))) (q (q (q (w 0xc440d782b50fae 0x184430585e50c2e 0x1ddc05782d9057a 0x16a00ec57703aa) (w 0x11a431980ef1202 0x11dc4da8427087e 0x15dc22187bb06fe 0x18e429812480b7)) (q (w 0x179c031813f0e01 0x16c05bc4850ca2 0x20a20eac00d0e8e 0x75437182e10892) (w 0x85443387e90772 0xc2c00e87c9056a 0x21ec3458a6683ab 0x78615e86110c16))) (q (q (w 0x1b8c05b83b910c1 0x743e481e105c2 0x257a05bc00d0e8e 0x1b8c3dd8477010a) (w 0x1f2405b84430892 0x1fa40ea816d003a 0x73c02d40859126 0x1fa402984490dc6)) (q (w 0x18442f281c90402 0x2bc16c8207057a 0x743e480850eee 0x2dac3a34085856a) (w 0x1514058810e815f 0x9fc13e87ef0d8e 0xfc149884c8163 0x2ec06086c70e8e)))))) (q (q (q (q (q (w 0x2c4057403f8f2e 0xafc18a822104ea 0x177c2ee860d0c2e 0x13fc3f1803f024a) (w 0x1d423d87010f56 0xad453182d111d6 0x1ddc3f480850fe2 0xfe103821f0d42)) (q (w 0x298c03a842d0f75 0x2143f88777040e 0x136c2cc403f807e 0xd541d1846b040a) (w 0x13fc3f18489098a 0xb4447580750b3a 0xad43cb87d914c6 0x81c3f480850fe2))) (q (q (w 0xfc0da81c10eee 0x1b1c031885c807f 0x206c32882850bce 0x15143f7847110a2) (w 0x1d1c2d285970a4e 0x85435082fd001a 0xee404287f10432 0xfc18588670fd2)) (q (w 0x11ec03a82bc815f 0x343a380630e02 0x170c2f380850fe2 0x2bc221899d0ca2) (w 0xc2c43387e90f92 0x11d446b40af807e 0x2143f8803f015e 0x2a1c14e8ba8807f)))) (q (q (q (w 0x2ec06086c70e8e 0x2f5c10040af816a 0x75c00e875e8163 0x73c471401d838e) (w 0x30405780610e8e 0x1f2409083cf104a 0x43e12788a8816f 0x1b1c20d85f90fdd)) (q (w 0x280c3af41b5921a 0x75613f879716be 0x24341dc829b0d51 0x68c50641e1875e) (w 0x6840d185348413 0x9361778b4c8447 0x13aa12dc061116d 0x1eea143c95312d6))) (q (q (w 0x204102828706fe 0xff201fc03f038e 0x13fc3f188d117aa 0x15446681d70fd2) (w 0x204056429b921a 0xfe14d875f007e 0xa1443d88110f89 0xaf43f786110c1e)) (q (w 0x6d403a85f90e8e 0x224c3f881a30fd2 0x75c3af80ad010a 0x22d40e386c7121a) (w 0x2b601f80810406 0x298a0dac90d0b3d 0x1fa403a87770426 0x22d40e38039028a))))) (q (q (q (q (w 0x1aa414d875f0276 0x2b4486803f0286 0x764062403981c6 0x2b401f88b511a2) (w 0x18440340398072 0xe43cb87d9076e 0x2543f8403f8f56 0x1aa203ac085057a)) (q (w 0xdfc039843f011e 0x24343cb87d91616 0x19143f487bb010b 0x1eaa01fc03f0bba) (w 0x84c478808f815e 0x73c3f480730d52 0x80c0ff827500c2 0x340d18a350eee))) (q (q (w 0x224c01c8701007e 0x110c41887ba807f 0x1d43af4095933a 0x1cc1008925038e) (w 0x2a43f480950d52 0x177432285df0c1a 0x29c454874700c6 0x13340b686330142)) (q (w 0x224c01f80e3121a 0x1eaa01fc0390e02 0xe4380847d016e 0x18e3f484ff0fc6) (w 0x1eac10b80af1139 0x7841dc834f0d52 0xfc01c870100c6 0x18e3f484ff0fc6)))) (q (q (q (w 0x1a4c10b80af1711 0x11fc1f286a90f56 0x14141d883b50772 0xe438087d70f2a) (w 0x1fbc2fc87f1007e 0x1f8c486806308e2 0x16a03ac7e909fe 0x2141bf80f90a1e)) (q (w 0x112432287bb0dc6 0x1c0409289e50bba 0x17e43f8803f0072 0x243403184710fde) (w 0x213202dc0750fd2 0x73c3a38bd50542 0x1eac57980af0182 0x18c23887ef00b6))) (q (q (w 0x1e5c3f484ff0fc6 0x16e01c870108fa 0x1eec031c37f0a1d 0x23c3f14075807e) (w 0x1d401c870109fe 0x47c3bb40858fd2 0x9443508219118e 0x75c06c82cf05a2)) (q (w 0xfc10380390e02 0x21403a805b01c6 0x117c27e84e6810b 0x2c2c21f81f908ba) (w 0x39437187bb06fe 0x1f6403a80850ebe 0xe4380890d0f2e 0xe602d80e3007e))))))) (q (q (q (q (q (q (w 0x19142018a4f090d 0xfe2f085dd0c72 0xe43e4890d1359 0xe408b87c880b7) (w 0x38c00e820480eb 0x1f6448f8b0b12d6 0x7601c87c90f2e 0x68c22084a3103d)) (q (w 0x1e412d80e30c66 0x185c2ee801d0392 0x162c3548213140e 0x1f241bf8b09144e) (w 0x1fc43af87ab0072 0x16c48680750eee 0x24344d987bb0fd2 0x1f2200ec0390f92))) (q (q (w 0x16e48680391366 0x64c10f8b8d1755 0x249442288c7125e 0x185c2ee888f04b6) (w 0x169c3f781d504fe 0xe43e48747036a 0xe143bb87f10f56 0x2dd201cc01d00b6)) (q (w 0x2cec543407583e2 0x243402a80390346 0x7402d837903ae 0x7402d83790586) (w 0x5341778136803b 0x7600e88928073 0x7fc5b580750591 0x8d43b140558346)))) (q (q (q (w 0x340eb81a30ece 0x2d8c48e870e80b7 0x22a453e80550142 0x16e00681d700b6) (w 0x28c203ac04d0cc5 0x2b140d181ff001a 0x238c028806716d6 0x1daa028c00d0e1e)) (q (w 0x144052806797a2 0x22a400688e300ea 0x764251870e80a3 0x1dac00688a900a2) (w 0x1401b4051801a 0x19a028c0510006 0x3402880a70156 0x62c067803680cf))) (q (q (w 0x68c0338241030e 0x16e006805b00a2 0x7fc56c81c30399 0x19e0d1800d146a) (w 0x20dc55981f311a9 0x125c11680670382 0x68c00687711582 0x2154028c05b00a2)) (q (w 0x19e55f801c80b7 0xb1431785410595 0xbbc45d8043036e 0x20442b040438b4a) (w 0x262444b85e10966 0x1e3c29386f30246 0x131c1658061025a 0x9d402182c50406))))) (q (q (q (q (w 0x3c358879b0662 0xcdc19a84290012 0x119435d80bd0026 0xbbc2d283270aee) (w 0x34126873703ba 0x202c32f407581c6 0x25ea042c2c9158a 0x2314030822114ba)) (q (w 0x21402180750406 0x22ec2bb84650d76 0x1694177832704ea 0x93400687370026) (w 0x88411386f28087 0x2d04164814501c6 0x9d40c281cb0562 0x10a4021800d0e6e))) (q (q (w 0xc9c1268337066a 0x169417788bb03ba 0x18bc0eb880a8087 0x16940218219042a) (w 0x240c3fb83aa8087 0x10cc096812f151e 0x247401c8ad3026e 0xbbc06c811b0b4a)) (q (w 0x21d41e240399272 0x12f41cc83a711b2 0x2f543b1817503f6 0x136424c834b03ae) (w 0x46c1648a1b0072 0x24e427b80d903ae 0x87402182ef170a 0x8643178b050b4a)))) (q (q (q (w 0x75c5e440398b4a 0x10c01c8327001a 0x9a201cc5a505de 0x3402180390396) (w 0x10e42886a28073 0x49203ac88f0b9d 0x12fc3c740858816 0x25608287bc811f)) (q (w 0x2f5400a81070f79 0x21ec56a898a815b 0x187c17983ab0f96 0xc4c1b48035028e) (w 0x3b423d8103040a 0x25ec10381f10c5a 0x25409288390e06 0x1de4168879b01c6))) (q (q (w 0x1c0a01ac9ef03d2 0x2be03080810252 0x223c1318035059d 0xc4c12886170bba) (w 0x24bc1038193164e 0x1de41688201040a 0x105a01ac74913de 0x25443885bd040e)) (q (w 0x2bc00a87030bc2 0x18403c808100fe 0x1de41688749006a 0x254590403593de) (w 0x2de03c807f002a 0x29f4071862d00bd 0x2cfc18986170bba 0x81449782070342)))))) (q (q (q (q (q (w 0x1de401a80b70402 0xd63ee82d113de 0xb1a02fc8e30fc9 0x1fc00a8095046a) (w 0x2de01a805f00f2 0x1f9201ac0350599 0x7ec05688af17aa 0xd404a8839016e)) (q (w 0xc5c10240ad8f36 0xd404a80ad0b72 0x21c41688a1a806b 0x8bc3bc820700c2) (w 0x543ee809503fe 0x20438185fb00fe 0x3043d640ad9032 0x2a1c062c749016f))) (q (q (w 0x2b1405680b50fca 0x2b640c80810e06 0x99430385e5015d 0x1c0c1678221016e) (w 0x5404a81930102 0x1d242fd881900fe 0xd2056c0ad032e 0x1c0c057c7ad0182)) (q (w 0x8d453b874911a2 0x140058095059e 0x602005c0ad0f36 0x7c4497841300fe) (w 0x1e6c1a882cd164e 0x31204ac00b015a 0x7c401a80b516f6 0x2c41c80ad0fba)))) (q (q (q (w 0x2b405740358f36 0x2b402f8748815b 0xd4164876303f6 0x1e6c00580951072) (w 0x1c0c08187bc8017 0x2c9a005c0950016 0xd61a882cd05ee 0x7202fc1d70015)) (q (w 0x150c4b740958476 0x9dc0b340ad88da 0x72057c1af044a 0x125c08c40b791aa) (w 0x33e116801c818b 0x72076c2310039 0x14f400e40f98466 0x45e2a0801c820f))) (q (q (w 0x7208cc5230039 0x144c2a6411b892e 0x4b629c801c8247 0xf6a097c3d30039) (w 0xf5400e41378a26 0x59e11b801c829b 0x720d7c53b0039 0x144c24c41b58472)) (q (w 0x726289894a8387 0x720e6c9b70039 0x199c00e41d5902a 0x7ee33d801c83c3) (w 0x7210bc9d30039 0x283c00e422d8cca 0x8ce521801c8463 0x289a11bc5c70039))))) (q (q (q (q (w 0x144c4fd42398a26 0x90621a801c8477 0x2a12126c72b0039 0x144c50842518a26) (w 0xa6e553801c84b7 0x269a158c9d70039 0x288400e42bd8a26 0xb1650b801c8587)) (q (w 0x72163c9e70039 0xe4400e42cb879a 0xc2e540801c85df 0x7213cc2790039) (w 0x144c50441d383a6 0x96612c801c862f 0x152218dc51307f1 0x25bc00e43218a26))) (q (q (w 0xe462898552870b 0x207a1c9c5130725 0x144c29f43b18a26 0xe662898398876b) (w 0x721dbcb550039 0x2a0c00e43bb96d2 0xf364ab801c877f 0x721e7c5131741)) (q (w 0x218c00e43d390f2 0xf6e21b801c87ab 0x721eec5110039 0xb0400e425584aa) (w 0xf9628985748583 0x721f4c51313c5 0x144c13443f59186 0xfe6520801c84d3)))) (q (q (q (w 0x2ca1fec5eb0039 0xb6c00e40b38a26 0x102e3ad801c85b7 0x94a086c10d0039) (w 0x144c18342538a26 0xfae1f5801c860f 0x7211fc513047d 0x22400e41ed83da)) (q (w 0x1b6036801c8113 0x72143c513050d 0x1e7c00e441191b6 0x2b6056801c8827) (w 0x15ca00ec0c50039 0x223c5b940c5880e 0x10343de44178c2e 0x46c160441b8f62))) (q (q (w 0x184585873a8583 0x124c09288f101c6 0x84c59986170bba 0x7a40a087450dd6) (w 0x1cdc3a081590e66 0x1cea210c1570d32 0x169c3a58b470052 0x1d0433488d90b46)) (q (w 0x15fa014ca730e6e 0x10a616c8a070a0e 0x1cc439f815303d1 0x1d2c3998b470852) (w 0x1d142d185ab0b4e 0x167c014868b0c2e 0x5f41c5402988ea 0x90423a8a01035e))))))))) (q (q (q (q (q (q (q (q (w 0x106427f87430236 0x169c01487370e82 0x54c21040298e8a 0x1d0a014c02902fb) (w 0x1d1427f83790236 0x90608d8378835f 0x1ec21b0c3610b35 0x30a210c87b0086)) (q (w 0x1c22061c183156e 0x642214c0f301ee 0x135c047442d95f6 0x3fc128408f8676) (w 0xb5616a83e084a3 0x83c1898a07081a 0x21ec3358617090e 0x8943038603111e))) (q (q (w 0x1ec0d28204841f 0x21ec24187b080f7 0x2dd407d8a9887c3 0xa2c0eb80c7092a) (w 0x68c2cf88ef0b42 0x2040d540c788f6 0x10ce04088448357 0x2acc1b486830f5d)) (q (w 0xd4401a867f157a 0xe42d085a31436 0x1a0c593403581f6 0xbcc33f8ab30f5e) (w 0x2ad409c8aef03d2 0x168c07d803503fa 0x5c201ac0390b42 0x66c0d28035011e)))) (q (q (q (w 0x12b42cf85a10866 0xd6063825108f6 0x2a2459e80fb06a1 0x231c128807b16ce) (w 0x20454581d7124a 0x272c1048b5c811f 0x68c0d388e300ee 0xd404780811516)) (q (w 0xd0c26881c8806b 0xb9c4a1877a80ef 0xb5c1b087de811f 0x12ac1a282d105b2) (w 0x169c47d40c78952 0x6240c7827506d2 0x108c2b64139831a 0x1f420b8c5a713d6))) (q (q (w 0x129c252878b0982 0x12a42528972834f 0x97c11083f48393 0x159430b888f1526) (w 0x64c0e48759018e 0x6245598139034e 0x5c43ee818d031e 0x129406f40c784ba)) (q (w 0x6240c780c70e82 0x129439640c7831a 0x117c18240df8692 0xfd411e86948273) (w 0x9fc1564171831e 0x22ec09c8898834f 0x1d0209cc18d031e 0x62455988bf034e))))) (q (q (q (q (w 0x31c3e1818d031e 0x4e42d087dd0faa 0x1ed2063c7b50f4a 0x72406380df81be) (w 0x25d209cc43d018f 0xb4418186dd0caa 0x3040b888bb044a 0x343a081391562)) (q (w 0x31c2d2862f0eb2 0x6240c7818d0e2e 0x16ac46c40c781be 0x222c22a888c81bf) (w 0xd5c0e285fe8273 0xe6409b41718c56 0x227c2b1418984aa 0x1c0c0ef84c90802))) (q (q (w 0x34c0b881c514ae 0x2941e380b5174e 0x207437a800d0dde 0x2944bd829682e3) (w 0x5c60b88357103a 0x294069802b123d 0x5dc0b98a8c831b 0x29419a818d019a)) (q (w 0x5962998164831b 0x20ec18a8aef0601 0xb6c13684df04ea 0x59410d8007019e) (w 0x80c5b18935040e 0x34c0e2802b03ba 0x299400683c7016a 0x6340528137006e)))) (q (q (q (w 0x29dc1654007818e 0x4dc00380cd02ee 0x1e0528335031a 0xe9c481808b061d) (w 0x11d403c80a507ae 0xde0038383000e 0xdc3fa8383000d 0xe043fa4037800e)) (q (w 0x1e003803708ee 0xdac20280611309 0xe041a783c7066a 0xde063843103ba) (w 0xdc21f80e31001 0xe0423b834f078e 0x1c0b880b503ba 0x1aac5ae83cc806f))) (q (q (w 0x179c09280e3029e 0xf1c1a784050c7a 0x53e19a813703ba 0x77444d81530d55) (w 0x54e1e384750312 0x240c32683a3052d 0x23740a781530686 0x2d401b83d70686)) (q (w 0xcc069834f02e2 0xf4a01bc007014a 0x60c0c0817f026e 0xcc19a8037029f) (w 0x2a3406380a5000e 0xcc01b817302ee 0x1e0528335000e 0x29406b802b10dd)))))) (q (q (q (q (q (w 0xb9c3a6402b800e 0x19c4254037811e 0xcc01581370062 0x1e00380a501ae) (w 0x251a015c5a3063d 0x35e003808f88f6 0x11ec30080a51325 0x193206bc0d7000e)) (q (w 0xacc0d983d70686 0x29419a88d90b4e 0x35c068800d08f6 0x23e003808f000e) (w 0x205a068c11d000d 0xcc1bf813700ce 0x34405280d50062 0x210c20040d7811e))) (q (q (w 0x77406a8aef0c02 0x11ec05283c7016a 0x23e068808f000e 0x54e06383ef1079) (w 0x191431b88130d7d 0x23c4a786c9002e 0xebc033834307e6 0xeac0a9813707ae)) (q (w 0xc403e803306fe 0xf1c06b81dd01aa 0x344003847b014a 0xdfc1c1814e802f) (w 0x5c06480a5066a 0xdaa00bc0c7000e 0x2040638017066a 0x11ec1d64031800e)))) (q (q (q (w 0xc40038135002e 0x1f4019884080fb 0x1c05280310202 0xc2c0ec81728063) (w 0x4dc1eb834311ba 0x5c05283350066 0x4c41d640318062 0x1c23d80170062)) (q (w 0x5e063834c800f 0x2222018c0c708b5 0x31c20e407d818e 0x460638010811f) (w 0x107a064c0c708b1 0x31c50e40d5818e 0x4c6063836a81af 0x24aa09ac0c70cbd))) (q (q (w 0x31c3a84137818e 0x54e063822e829f 0x2d4a0b2c0c71551 0x31c59c4171818e) (w 0x63606385ae8313 0x19d20c7c0c708dd 0x31c37441b3818e 0x7a606389bc8393)) (q (w 0x64210dc0c71281 0x31c1e94191818e 0x8f606382aa845f 0x2f62128c0c707a9) (w 0x31c41b425f818e 0xaae06383bc852f 0x1652156c0c71241 0x31c58542b3818e))))) (q (q (q (q (w 0xb6e063838a8597 0x222037c0c700dd 0x31c1b64089818e 0x2b606380ac8603) (w 0x1c4a063c0c70859 0xd9406e43058182 0x244a187c38901b6 0x1914334851911ae)) (q (w 0x11dc2758491131e 0x3437586ed044a 0x110c325837f0616 0x263c38181dd084e) (w 0x11dc1bf815d0df2 0x170437c43458102 0x105437d8607075e 0x1494142834f04c2))) (q (q (w 0x8941a286af0926 0x77421384430dda 0x34375837f0616 0x11dc4c780810e06) (w 0x2aec0a98188868b 0x11dc1a28b71020a 0x21ac48f415386fe 0x1d8a0a9c37f02a6)) (q (w 0x3042f843458976 0xcbc1f343498efa 0xadc4e1434d865a 0xade13e8b9312ce) (w 0x24a21abc44313c9 0x13aa1b0c32d065e 0xdfc06b836589de 0xcb419583c281af)))) (q (q (q (w 0xdae2fc837886d3 0xdb63c884ff0f19 0x2b2438f82ad06dd 0x9040eb82ef058e) (w 0xd2437842418236 0x1c53b8410858f 0x46c14489a911a2 0xe665e887808717)) (q (w 0xa244d4849d0816 0x1e021dec36d0236 0x26a424e83bd029a 0xef61b6811b0512) (w 0x1e021b0c67106c2 0x14741108a7d020a 0x19c412e836d0482 0xd843a7832d065e))) (q (q (w 0x21142c48b4e8787 0xe3c4d483830bf6 0xf0c24e8079041a 0x2f5428e82210592) (w 0xd843a781d70482 0x974196832f0ce2 0xa1c163420d86da 0x76403c8383040a)) (q (w 0x1e02143c20d0c76 0xb1e03f8359123e 0xdb416382870939 0x234407e8780850f) (w 0xd242f886f1016a 0xa1c106c20d0c76 0x26a4144849c850f 0xdb4143811b041a))))))) (q (q (q (q (q (q (w 0xa1e27f8790841b 0x1e42145c11b0515 0xffc31b864510a2 0x4ec34f86b9081e) (w 0x1df4196832b027a 0x29bc35242c78f0a 0x238c58e80cb15ee 0x11ec04088a90346)) (q (w 0x1cd400682c70652 0x32e143878d041a 0x1e6435c82a1150d 0xffc1b480b5081e) (w 0xcb4195877d0be2 0x1d3a143c20d0e6a 0x40c44a84fb01ae 0x11ec04088d10f02))) (q (q (w 0x18ec14381c3023a 0x147433986710b86 0xcb419780cb0442 0x1e141de820d0e6a) (w 0x40e16b8a6a8197 0x34409280e317a1 0x18ec14340d1816a 0xcbc110851d0ce2)) (q (w 0xdb43c283bd065a 0xc542c88128858f 0xa1a194c6210bce 0x2d413a83290c7a) (w 0x1bc416388a916d6 0x1e1400687650196 0xdb410687350346 0xe62143c8d90197)))) (q (q (q (w 0x127445480ab014e 0x16342f88531016a 0x13fc31d878d0346 0x1e643ce834d0ce2) (w 0xa1c2d385a30f22 0x32c1de820d0e6a 0x138c0fe83aa8197 0xd041a1822d0b0a)) (q (w 0x16742d384d715ce 0x46c03381d50376 0x1dfa033c4750b3e 0x46c033830b073e) (w 0xdec00b41bb88a2 0x85c033833106aa 0x6cc063848883ab 0x123c01580f9039e))) (q (q (w 0x11d41cf8359073a 0x75411b81fb03c2 0xcc408d821700ae 0x932015c1bb00ce) (w 0xac26e8451068e 0x7f415940578376 0x1374033833108ea 0x19e02b81bb0056)) (q (w 0x31e0c384d30a9d 0x1304063825106dd 0x7bc02b8067045a 0x46c0dd84510056) (w 0x134c14f83e48057 0x19e407812680af 0x2602063c0830eb9 0x9b413883130766))))) (q (q (q (q (w 0x19c2ee82750c2e 0x7fc0308207024e 0x23bc02881d7108a 0x151c00b40f98346) (w 0xdfc591817a8377 0x109c08441d58e5a 0xd440c841e1887e 0x7be0eb88c7159a)) (q (w 0x80435f827510ad 0x7ee0e7815105fe 0xc9c17d83030579 0x13fc3db81fb047a) (w 0x89404287b915be 0x73c0b241fb8b52 0x9e408d801d0162 0x8364b8812482cb))) (q (q (w 0x1ee427f82790f6d 0x8bc1d088c6842f 0x8b61ed8ad307b2 0x1d143f5882f0eb9) (w 0xe1211bc7ed0eea 0x2da056c0ad022e 0x16740b281cf03e6 0xbc417a822e816f)) (q (w 0x103c2434165876e 0x8f65be824483e7 0x267c03080e303dd 0x74418b424d947a) (w 0x11dc46b41d185ea 0xb1e4cf87a8850f 0x29ec17dc6110bca 0x1b8437f82870fda)))) (q (q (q (w 0x414079875d044a 0x40a143c0e301fa 0x38c143877505f6 0x3cc37080fd0dfe) (w 0x1d14082875d044a 0x1840318200850f 0x73c30b85dd10be 0x95c0db82ad0cc2)) (q (w 0x1dd4137827304ea 0x29c0508119001a 0x4143ae86ff0152 0x18e07980fd0dc2) (w 0x1840dbc1e7024d 0x110c22882b30f8e 0xdfc418845709c2 0x18c0e184770a6e))) (q (q (w 0x1c94009800d0eea 0x1bfc05480e30fa6 0x1b84082875d01fa 0x177a031c0cb01e6) (w 0x3044cf820d008e 0x1fb435382e10f52 0x1bfc07184531612 0x1d1437081050eba)) (q (w 0x2a4418844300c6 0x23e2023c0fd01e6 0x19143ba8483131e 0x1f4c39285dd03ce) (w 0x11c16380cb0f8e 0x1d1423b88310886 0x1bfc05480e300c6 0x1b84082875d01fa)))))) (q (q (q (q (q (w 0x18e205804781e6 0x29c05088a9050d 0x2f44023c063008e 0x167a0f3c14d00c7) (w 0x12143e3428780da 0x1f8203ec3af00fa 0x124425a81930986 0x38428e82650082)) (q (w 0xd3c203866b0b7a 0x24644c385df0bc2 0x79c00280c1147a 0x1bfc3d4809f078e) (w 0x106052804711a2 0x101c47685a705b5 0x1b1447289870fd6 0x9d4552409f8f52))) (q (q (w 0x11dc009809f0082 0x1bfc06083d1078e 0x1ea4052804711a2 0x27e03982ca8083) (w 0xd3c322807d0749 0x10bc51e89190bba 0xf1c23b80410886 0x29446886ff0f52)) (q (w 0x4c02383d1013e 0x1f623b843e8083 0x10404fc0610595 0x27a020c0470026) (w 0x1f1a163c0470026 0x114c3708a9f036e 0xdfc393844308be 0x31c3ba81c30126)))) (q (q (q (w 0x1c9400688a90106 0x2ac23b81e70fa6 0x29402388d10dfe 0x102041c0cb058e) (w 0x1d140f3875d044a 0x2ac0238a7d0106 0xb2c02e84148083 0x1060208062808f)) (q (w 0x1764ba88850205 0x1982031c59d00ed 0x1043dc4077882e 0x296205838a8107) (w 0x28f203bc27d00ed 0x16da081c5650ff6 0x32c4ec41b78196 0xb1e065862283cf))) (q (q (w 0x18a217dc0cb0671 0x32c2d942ff8196 0xf6065803c8607 0x2eba195c0cb12b1) (w 0x32c022432d8196 0x8460658210808b 0x6c2000c0cb0001 0x32c12341b18196)) (q (w 0x79606581e4848f 0xc3a032c0cb00c9 0x1e432140cb8196 0xcbe23b8894861f) (w 0x74216dc47505b5 0x16841fb41d18316 0x35e23b80d68673 0xd0600683cf043d))))) (q (q (q (q (w 0x3c155832502c5 0x167c08080f70752 0x11dc1c08079099a 0x3dc099890281ef) (w 0x11dc1c080790752 0x1e41d4859f091a 0x267a07bc4770702 0x4c2080c0c11136)) (q (w 0xe04007807901ee 0x1cf44ce86988263 0xebc44041338e8a 0x1e22023c047147a) (w 0x5dc09884770126 0x24e23b84270262 0x2022065c2850195 0x8c40e68295134a))) (q (q (w 0x1e447181c2839b 0x952118c1d91352 0x9fc28a42ab8b76 0x15c403181ba8687) (w 0x18e2ce80d5054e 0x94c13980cf0321 0x1fc42289350cde 0x1fc29940d58342)) (q (w 0xaea019c0d50066 0xc4a025c2b90096 0x6400040d589ea 0x602480dd0122) (w 0x5ec00cc37f0125 0x6ee1df81728123 0x131a139c29102e5 0x2f443c142a78662)))) (q (q (q (w 0x180c30682bf01c6 0x11ec31580c104ca 0x71c153819304e6 0x8940b9833502ee) (w 0x6ee38587090376 0x5cc0dd81fd11dd 0x1cda0ddc1dd04ba 0xcc40bb81bb1782)) (q (w 0x2d4132417382e6 0x156c0eb81728377 0x11cc09c893682e7 0x223422f8b908273) (w 0xa9e0ec86b284e7 0xaee0f581f10599 0x10ea087c10f150d 0x21a42b24331844a))) (q (q (w 0xa7c0cf43359266 0x15e2ce8057114e 0x67e12b824f0231 0xa5a127c0730cad) (w 0x95e1018205037a 0x121c1af8021012d 0x12406082eb0b26 0x21ec31d8227154a)) (q (w 0x89e11289c30c0e 0x91c201835f090d 0x992175c447065a 0x17744478a3d003e) (w 0x1824130432d8182 0xd26112826484c3 0x1dac3df8a790f61 0x11dc35f434d8db2)))))))) (q (q (q (q (q (q (w 0xda605b822e86c3 0x1ec41b0840f03b9 0x28bc2b8436188ee 0x2f2a1b6c59d1212) (w 0xe062ce81d7160a 0x79a1b0c47506c1 0x1a0c3dc41e78712 0x144146c28d0707)) (q (w 0xe141468854870b 0x1ec43de8361001a 0x196c1c1428d88ee 0xa1439d438586c2) (w 0x7cc1c482268733 0x2dcc303887b07c2 0x1c643d9873b0eaa 0x451e41f38dee))) (q (q (w 0x179c2ea8449133e 0x253429486850d02 0x1bdc38c873b0f7e 0x7cc15a876b0072) (w 0xd8424983850732 0x11ec3de828d03ba 0x18f20f9c4770f62 0x46c524422784c2)) (q (w 0xd841c187bc84c3 0x208a1c1c28d0cb6 0x32a1c2c4af096e 0x37413184830036) (w 0x3a42ea86090c8a 0x2624505863d0c6e 0xe143db401b8132 0x1d5400d834f04c2)))) (q (q (q (w 0x1cec38c87b30dee 0x7741b084930732 0xa340f987bd08f6 0x37608d822c8197) (w 0xd3c11082270131 0x46c13083db0536 0xd844258285017a 0x1cec3de81dd03e6)) (q (w 0xe0c3b58039051a 0x120a065c7b10196 0x191406d80010226 0x18f431b85e70baa) (w 0x2644c484670036 0x11dc0654001850a 0x100200dc6bf08ea 0x20442de86390686))) (q (q (w 0x6a065c5e10133 0x7ac5b1401b88ee 0x28d45b580a301a6 0x16740e640a3950e) (w 0x4b417b833881b7 0x34c11d41138036 0x2daa096c2ad0022 0x4840e6c10f145a)) (q (w 0x212c00d8295038a 0x48400d81c5025a 0x7ae14f8390825b 0x28a096c01b025a) (w 0x70c56541f38242 0x7cc096422783e6 0x6c2ce82270636 0x1ee20f9c12d0316))))) (q (q (q (q (w 0x1ec424388f10a1a 0xca412b865100c2 0x9d40c583610346 0x77405d822780a2) (w 0x11d409681f31096 0x6d42b48118825b 0x261c0c084c5078e 0x95c03080790746)) (q (w 0xd8405181a311de 0x77400d81c50242 0x6c10b80db045e 0x4b40ee80bb1096) (w 0x179430b81b0825b 0x181c44780e90ba6 0x9f41128b731306 0x1ecc3b5873b0eaa))) (q (q (w 0x740f9c0bb0e32 0x6c1b081dd025a 0x24ec194422d8b3a 0x884222841884c3) (w 0xf1c0cf81190ae2 0x16742de86390802 0x67e00d810706c2 0x118415b80750361)) (q (w 0x1c643d9873b0eaa 0x2ec09489670092 0x21540cf861b0bc2 0x4b40f980bb045a) (w 0xda2024c36103ba 0x212c00d8075842e 0x77409681f30092 0xa540e6404986c2)))) (q (q (q (w 0x632096c01b038a 0x15c0c6c01101a6 0x15e00d81c5025a 0x28a096c2df01a5) (w 0x77405d8121044e 0x1fca02bc12100ae 0x9bc5d380d30142 0x6c0e282950452)) (q (w 0x65c0e440a38386 0xa7c0c640bb84ce 0x6c0e280a30176 0xf62051c0570242) (w 0x12402b80a30386 0x118439f405788ea 0x9342ee86170ed6 0x12400d83810832))) (q (q (w 0xde2051c05703ba 0x2ee59e818f05f2 0x2ec1bb83a31031 0x28c05dc1d7062e) (w 0x48402b80490036 0xe84463819081a7 0x70c02480a315a6 0x17bc09440a381a6)) (q (w 0x24bc56a87bf00c2 0x9a418b82d105ea 0x62c5c3801b0396 0x62c0c287b1055e) (w 0x11d402b80490146 0x22a4096822e80af 0x85c0b380db038a 0x25b42b740a38036)))))) (q (q (q (q (w 0x38c1b6890907de 0x100431e85e712ce 0x167408382c3078e 0x2e1c0ee801b06c2) (w 0x41e029887281a7 0x12405180d306d1 0x48400d8057042e 0xaac08387b88147)) (q (w 0x215440b8ad505a2 0x8bc0b282c50776 0x7b406d81c5066e 0x34e00d821706c2) (w 0xb0c53e861d0701 0x9f45e640db81da 0x21540d780e30592 0x44c0d482bb03e2))) (q (q (w 0x36c11782af0396 0x85c02480d303ba 0x11d4051801b00ae 0x15e01080648093) (w 0x12639c84770091 0xce2051c13d15a9 0x6c152854505fa 0x86410a88a481a7)) (q (w 0x1bdc39d875503f6 0x124c00d803901a6 0xa044bc40d3801a 0x99407480e70606) (w 0x181c419832d16e6 0x214421083b90c8a 0x185436c81550d46 0x1ec438c81dd044a)))) (q (q (q (w 0xd1206dc00d0e76 0xde417482c91436 0x36c3aa81d700d2 0x124c25683610f72) (w 0x1e0c37b801b001a 0x1a602480d30f7e 0x85455681fb0ea9 0x1e0c39d8069114a)) (q (w 0x6c06982bd0dee 0x126024800d0926 0x6c034c59d0039 0x2dc00d40d38092) (w 0x12410b80d3045e 0x212c23b847b0036 0x8540d4401b88ee 0x6a024c00d039e))) (q (q (w 0x6e23b86bf08ea 0x17d205bc0cb0499 0x2ba065c195036e 0xf2057cb73061a) (w 0x281c06a8617065a 0x34e16c82251476 0x1d4c3b087a70489 0x3e450289cc81b7)) (w 0x31c06d805903ae 0x23bc02882310856 0x2cc01b0346 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,164713282907293163062530234141672109973526),(3,1728663),(5,136351992594552),(6,1581239),(8,98967590600851),(10,1116972981198831736),(11,116561924391106),(12,14765744262),(13,1826968),(14,1153058409308135538),(17,17248256028),(18,103375185313602399407587400),(20,123707273224246),(21,127008694288498),(24,1139532216458084546),(25,15100993671),(26,1040434329803808883),(27,1135012671697158205),(28,16980123835),(29,105565264421008),(30,15089702383366206349318),(31,86748618551282849632935958),(32,14698045552),(33,12987489691782712402008),(34,309515236545769524621889232925),(35,36391551553390032390419511282147516430),(36,126456790622376),(37,1414163272303001611),(39,138553633251498),(40,15503646784),(41,4612194978517769224241),(42,8523418181985845526698),(43,2619590790750765441034),(44,5030609577711838081323990195322911),(45,12886401088),(46,2398342469450127876118),(47,16644530296),(49,5111783784083479315654305146675315),(50,1254459670602641915910),(51,2398328957551734112270),(52,1121523315775021170),(54,9482743470853809397874),(55,480376050129892520996306567306),(56,8265082709507608666255),(58,9187519002831456993394),(59,34759015656392787545497622),(61,127005002817671),(62,120960977551514),(65,1204336),(66,5192774756586970865239860940324886),(67,9150621010532305518689),(68,542282119665065496410315612274),(70,4612208495362153349176),(71,1013429226861772953),(72,14765744336),(73,120960977551494),(74,842266599142613106),(75,2028471242300489109506482273075206),(76,1042382087327481035551121268758),(78,1040438178900009113),(79,120409543622671),(81,9298167939323583930461),(82,1040438177221992562),(86,1117019715275235442),(87,6369444173131288404391620107444246),(88,124259780657322),(89,777502511240898437642916806682),(91,3793110212132233764031128632811542),(92,544997683828891704),(93,41376907157611100958349564128447938675),(97,7158151948899554836614),(98,1121530463204606041),(100,995415927595483293),(101,30829084315358019092299782),(103,100617462112370),(104,1288149902233362463),(105,4560672553392917500983468777805583707694972959),(106,34759015660898587941142554),(107,94909015754472937713262642),(108,12617998490),(110,1040454124100345970),(111,1843393),(117,136354945843335),(118,102816485367922),(123,14698111115),(128,3210102802481504575514),(129,36573216069578322816000014),(133,65893393987035604224016527),(134,8523377649037631250546),(135,127005875413142),(138,1040455773703241894),(139,139104664068210),(140,134154512908402),(141,15504007282),(142,12282224791),(143,5276061572045281157142),(145,1135041810500321395),(149,9482747978299580276902),(151,117112149532786),(152,1794187),(153,12987516734273277886518),(154,98968060395688),(155,76472749431397803013767362),(156,1013430325769355422),(166,120410684416114),(167,1013431426891784386),(169,8523382156486488776734),(173,119859720691728),(181,3689583026114675408906),(182,15503589511),(183,12282364039),(184,6899906535768945041562),(185,94018043199622),(186,873796743799586950),(187,124804368777350),(188,16913285259),(189,14698545287),(190,1117016414861107254),(191,873791246241448070),(192,873793445264703622),(193,873797843311214726),(196,869298644482130088),(199,65893357062023359596052636),(200,98967590600846),(202,1324114368224616454),(204,1117019716349010086),(206,100616656593031),(211,4464621025927757307959),(213,1117019716348854431),(217,98967590625448),(218,100617327632498),(219,1823976541990764550),(221,1396198901304148006),(225,15436898419),(226,16711606407),(232,842273197487530099),(233,10604134430),(234,138553633497223),(237,833232459101118529),(238,86),(239,9150296712868308394014),(240,549711876443371380334518304906),(241,1414190210337841178),(242,14315123814493300858897),(243,37480390175749196596445212),(244,8191340768109532520602),(245,1121498574078943347),(247,12550619278),(250,103371201177208931308200006),(251,3691192343),(260,1040434330541932691),(262,2213875024314985824278),(263,232728334395966783526618104489197469296749364254097425),(264,14351832620417824284678),(267,136903828775026),(269,1013431426891710658),(273,999899733798363233),(277,14966825133),(279,981883686357368946),(280,12282060915),(281,8191340768108660023410),(283,96723363845181756778397808),(284,138553633497203),(285,6863013045421294633075),(286,6863017558367844589683),(287,950359589014364275),(288,127006143856754),(291,15052993577442018517068),(293,2398346976348290105366),(294,1288132303604080671),(295,1417361),(296,75263971181233261386203250),(297,837770146072289395),(298,122058341539954),(299,101716906524814),(300,124257498996850),(301,1135041810500395123),(303,851283145722757277),(304,130877657247374073879846934),(307,102816686727334),(308,9334894774494520754291),(309,3691241495),(313,9335052420823920361630),(316,136904701190258),(321,16980222122),(323,9150602996136212062322),(324,15503999111),(325,1117019714201510002),(327,14899847313),(328,14899765390),(331,98967926169768),(332,4611951758295274070038),(339,15839486091),(342,98967590600871),(344,1139534962686836850),(345,8744756606617393840270),(352,1099005317638496370),(355,1787984033285242952),(357,120409543622798),(362,33798608172834084725638244826812549374981865537570),(365,9445746396616225095874),(371,1135009371148263485),(373,8276094731445308154166524626264086),(375,1139547610426032242),(381,1805998431794724936),(383,1824012830304206920),(384,120411087536322),(386,26296534919090934823247901),(387,837770146273615987),(389,127007150391410),(391,80273946493040),(395,6936818044912748806259),(396,1884383),(399,1135013768524284038),(400,1139547058120007795),(401,1135043460573413568),(405,4132561611054912176172),(406,15237402448291596328967),(407,14698487950),(408,36574249060222102396944409),(410,36574249087246450819522586),(415,14966800442),(416,6863013051470084964467),(420,11437499272096353927190),(421,1597627),(422,76170591758956942238351408),(424,102816485294234),(425,37783396492999085485949016),(427,8153897773726022451222),(429,126458938482893),(433,14020088505352482938909),(434,11585573202866460909618),(436,75264155671195295690326130),(437,136904366080187),(439,1117019716348870822),(440,103670001262959567227592760),(442,12987516739770835992640),(443,136904701427881),(444,16913285307),(446,139103389311181),(448,1121518917258797237),(453,1040438177222049906),(455,1933451),(457,1067475172176011379),(458,8265141265648747413646),(461,127004197142558),(472,7785363769252576936051),(474,8523413677836462268531),(479,107214867447922),(494,1121523863517569138),(496,1932167400074739800),(500,6899902032168378056819),(501,7158178958401281769586),(502,27381252195),(504,981886983817388059),(508,1121520566325100658),(509,9335065931624010195099),(510,9445872497404247711858),(517,127003996086386),(521,9445854480805909438578),(525,1117015867520655447),(532,8080493645739030790198),(533,873798945171775626),(540,120409409445952),(552,2072801),(561,14966767670),(576,1441931),(580,127558852821161),(581,37783396492985339442847800),(585,100066162573335),(589,16913252491),(591,206716307021912),(593,14698078355),(613,36574175471427282584936465),(618,128108541313192),(626,15168282797),(628,138553633112234),(637,14698545294),(638,138554371571884),(640,26106265702),(645,15839346861),(647,13557440685),(663,1414215499172503594),(666,8486502173637977514081),(667,138553633497235),(685,126453636219014),(690,1441218405574606903),(701,6973711533059362496566),(702,15101288641),(709,136354945810567),(711,9150449851754554531870),(713,12617969311018801094687),(728,1035949973643051142),(730,14315123789751604543522),(732,11409866887),(734,3449143),(735,14966849600),(737,3547451),(738,11843201539279130345503),(740,1116998820728602640),(747,981868287489204247),(749,2398342468350616248334),(750,3383583),(754,3514655),(755,3547423),(756,14499591230488700059682),(758,12215115830),(763,3288653839),(764,16980582622),(770,2066283061724846407694),(772,3547447),(773,3383611),(774,3416379),(784,3547457),(787,126456388042891),(789,711649014735487006),(795,3383639),(796,3449175),(797,3514711),(805,1585333595798208599),(811,11611021454),(820,3383667),(821,3416435),(822,8338910209402127761564),(827,9335174020214291865753),(828,36573585126071831024336951),(833,4464621025927824416824),(835,702645112874147868),(836,981868288160768087),(838,37783396492990288788676637),(839,129361814882671981649944602),(853,10552519497145680912406),(862,7158165463545855164550),(870,1121523313090437255),(904,2040033),(906,74961924229789240857280646),(909,119856566452358),(910,1008886590141939808),(913,119858981494807),(915,138553633513674),(918,138553633497292),(919,1040455771018895529),(924,1826846),(927,175934410334264),(945,873796745410429074),(976,6973711525362110013470),(1010,16644882552),(1020,141300801806478),(1022,37783174906860530037088278),(1023,9150621011629736509529),(1025,1117015863091658841),(1030,65889556564314830814937128),(1032,3449209),(1035,15436873824),(1036,11409891470),(1038,15436333086),(1040,2892063),(1043,173179591688272),(1045,1035907085978312785),(1047,11806479223652350386231),(1048,14765744338),(1049,3579064711049407315990),(1053,15101149329),(1055,127558852591799),(1056,87420973432966),(1058,12550717582),(1060,4612172457769041354800),(1061,1884378),(1062,8523269561548874653830),(1063,15436562490),(1064,1585329197751664657),(1066,15436611648),(1069,1013431975237787790),(1071,1288061931101593614),(1077,1040442577953046670),(1085,3514721),(1087,29319845686888028321480733),(1091,8265136760946588352608),(1095,3383607),(1105,10588822941716789379103),(1106,119858848432296),(1108,127005875388566),(1110,1117015865104736310),(1111,1035927981263011974),(1112,3416445),(1113,9150593972441799458873),(1114,11812552863),(1118,109412816633991),(1125,999886538786652299),(1127,15839346875),(1128,10671571094),(1131,16980361409),(1134,126457260597382),(1136,1884355),(1137,127005875323022),(1143,15503745190),(1144,2398328957551734079502),(1148,136354475147353),(1155,124807925784691),(1157,69822218266651494795665434),(1163,1135022018619867306),(1166,15167873163),(1167,14698463374),(1169,37783396443450692887576605),(1170,12550799502),(1175,12684992654),(1176,9482639867718797721756),(1177,11585073225236054728730),(1186,13960298655),(1193,13557612703),(1202,157786428899416),(1210,1288061931101593622),(1219,3247018815222519611406),(1220,3247018808627060531226),(1222,15101313217),(1223,16711925953),(1226,122059347337287),(1227,85222285762590),(1230,1585329197751697425),(1231,1288077325875011610),(1233,549711573584510956456020467734),(1236,1851531),(1244,999920078253867213),(1248,100065759912075),(1258,127005405561001),(1262,1819510327235371014),(1264,1585335794821431325),(1268,1116994972370542650),(1272,1540347076943732806),(1274,1860102650487038022),(1276,4612172460518827057181),(1280,136904701657289),(1281,1441220604597854264),(1283,1441220604597854256),(1290,4612208486566060326968),(1293,103366643761299),(1298,1117019716348993704),(1306,127005942538416),(1307,1040453573673566409),(1309,123616834470152191827386402),(1310,1288077325875011598),(1314,76171477324280667164786838),(1318,1585333595798167632),(1320,127008492830855),(1322,8120967257),(1324,9445854489054595588249),(1328,16913318012),(1332,1932106369059192849),(1334,9298023808193931911324),(1337,15436529718),(1341,11585118260681968443421),(1342,12550815898),(1347,127005942538390),(1348,873778601589293190),(1349,1597599),(1362,3209985700644520189966),(1366,106665581437101),(1369,864790096045736000),(1377,102816753819818),(1378,12416532649),(1381,16980394157),(1384,1135026963334570077),(1385,15168258235),(1386,1135030266030686301),(1387,14899871939),(1389,14697603155),(1391,981871590654828571),(1392,130307631538349),(1393,9150404799260976144438),(1394,136904701657257),(1396,1117015863091470423),(1410,16443203765),(1411,123159866613912),(1422,7158160946752423837834),(1429,571996609764109550677863374870),(1433,11807033199947460124720),(1434,8043492070650799120522),(1435,1013430877135913114),(1438,124806650757288),(1442,9445602263833815376039),(1445,65893947393870761792094364),(1448,120410617757850),(1457,100616723685511),(1459,138553633153194),(1461,127005942538418),(1463,127006546411689),(1464,127006546550953),(1465,11437499272096421175318),(1466,1022419932166848682),(1482,11806956645352944967740),(1486,227051231723542),(1489,999910179830112398),(1494,1855551770315939888),(1505,1008921229187940529),(1506,26296313544650701335158813),(1507,1400667868462891030),(1512,14698561690),(1514,15503540359),(1515,124259780608143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574920 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1cec3b580c1016d 0x1d540eb800b081a 0x16602c81dd08ee 0x142a05bc0990f79) (w 0x95c59e83a115c2 0x2134215829d0332 0x68c477801b0462 0x36e1da8a24818f)) (q (w 0xad400d8307018d 0x3e620d81dc818f 0x1dac083c1a70f71 0x77423b873b0f7a) (w 0x11dc3d88059018e 0x1b34477884c80b3 0x31e00d82a10346 0x7fc10283a10a1d))) (q (q (w 0x2d9c0584113839e 0x8ac05d40b19596 0xcfc0eb8381062e 0x2ee23b847b080e) (w 0x190417182e50899 0x143417d880d0626 0x1ee413b827b0712 0x120c24383c906be)) (q (w 0x164c0fa876b0e7e 0x18e430b86450f66 0x1cec12685e10bba 0x11dc23d80bb0eaa) (w 0x11dc3d880c703ba 0x31c23140bb80b2 0xe1c0698246825b 0x90c33b80630f7e)))) (q (q (q (w 0x1ecc38c84070036 0xb4c10740638f06 0x1a8c10383b90626 0x28f403086570402) (w 0x181c44785e50c2e 0x73c089819304ca 0x1ecc3dc8063114a 0x304112876b0e32)) (q (w 0x16742038a59025a 0x77423b84ad0036 0x170c0578a0680c7 0x15a09ec6210c12) (w 0x7d442880e701d2 0x18ec43d8125147a 0xc4a02bc0c10bca 0x9dc13d8a0705aa))) (q (q (w 0x18443388b73015e 0x1ee402b861f0c0e 0x8943b587190f66 0x12b4031812d0182) (w 0x7742a8847708f6 0x11dc05d87b1018e 0x1a0c37f405780b2 0x15e02b873880b3)) (q (w 0x4c199817309d5 0x2be060834880c7 0x2c2031c00900c5 0x163c02c40b1839e) (w 0xc6202cc6ef0e06 0xe9a02bc47500ae 0x42c5a5886b122e 0x2dc40a8818f05d2))))) (q (q (q (q (w 0xe41a581d7155a 0x3e205dc0570036 0x229402184070cee 0x85410e87bf0c8a) (w 0x21414c85dd0432 0x16741f886d90d56 0x89439187b10036 0x15c006873b0eaa)) (q (w 0x6c05d87b902a2 0x57423b812100ae 0x812021c0570036 0x2bc0e3819317ae) (w 0x178430685bd057e 0x29cc4cf82250bbe 0x340ee83f1109e 0x54402181c300ae))) (q (q (w 0x21623b801b00ae 0x2140e1803906f1 0x51437b80570086 0xe623b801b00ae) (w 0x68c14980cf04d9 0xc12021c0390036 0x1cec36c87bd04fe 0x74042c1dd00af)) (q (w 0x16fc2ce80430eaa 0x9d404e401d8072 0x1b84372840d0d06 0x68c47785bf03ba) (w 0x2d45ce40bb8036 0xb5c5ca890b0c2e 0x9d442640c78db6 0x106c4858683019a)))) (q (q (q (w 0x2ec16b87b90f7a 0x23bc3aa80c703ba 0x6c2df83f10346 0xa5c0da87628177) (w 0xa8410b8b6b146a 0x6c0d188ef0176 0x1d5205dc01d0072 0x1d405d85bf010a)) (q (w 0x764258039003a 0x8ba03ac257150d 0x68c02180390226 0xa740ce884c8087) (w 0x6c0d188ef0086 0x182413040439096 0x2ee08b82c0810b 0x66c24481c10229))) (q (q (w 0xe408d80b1045e 0xd7c01380968163 0x100c2c98263090e 0x111c074888f10f6) (w 0x92c30b861f06e2 0x9fc16c882f0cf2 0x31e08387bc812f 0x192c1af83df03cd)) (q (w 0x19442018593090e 0x9fc04b80850c7a 0x1c8c3aa87bd0836 0x1c643d987b10e76) (w 0x7408881dd0ed6 0xe4034401d8086 0x10e01c821706d2 0x74a00ec84b003a)))))) (q (q (q (q (q (w 0xff200ec01d0072 0x1a601c859d0176 0x9642748b4506dd 0x61c01c859d0236) (w 0x1a400d82a30316 0x56a034c0b1003a 0x106c3dc88330772 0xfc40ee801b0e46)) (q (w 0x1a440b801d001a 0x74c00e801b02a2 0x10e02180698072 0x104c1ee842509a9) (w 0x16740218049045e 0x7401c8069042e 0xe406e847b0036 0x3c031401b9096))) (q (q (w 0x11dc00d401d866e 0x127c3ed401b88ea 0x68c08780748073 0x12616b83348087) (w 0x238a031c01b0b3d 0x20ec06d807309be 0x1c6c0ed823c80d3 0xd0203ac07f00f2)) (q (w 0x1d44718203039e 0x2e8a03ac1a30f72 0x1cc471820309be 0x1ec40d180db00ea) (w 0x157203ac01b0f7a 0x8842818b6b04ea 0x22c440885190afe 0x185c30c861b0cd2)))) (q (q (q (w 0x84c16c8529140e 0x114424886a30f7e 0x1ef43dc80db00d2 0x772034c75500ea) (w 0x1ec439d8075834e 0x21603487bd0f72 0x185c447872316e5 0x1cec3dc8213062a)) (q (w 0x7740ab8056812f 0x1cec13f80970d46 0x1a404287550f7a 0x23bc14540578ed6) (w 0xc3a034c0570346 0x1d43d8408580fe 0x1cec3de87b90056 0x15e3b5805700d2))) (q (q (w 0xec411d80a717a1 0x5da034c1a31152 0x1a42c580978946 0x29e00d813101b6) (w 0x6c52840b180ae 0x1841e380468177 0x324079832f0882 0x774060805d0dca)) (q (w 0x2ec00a80930886 0x1d843a487cb044a 0x6c098837f0f36 0x2660608098802b) (w 0x1cdc0188061065d 0x1d2c22f86cf10be 0x264398874506a6 0x192c32886490bce))))) (q (q (q (q (w 0x26622181dd081a 0x264066c0bb0125 0x221c36d409986fe 0x7740608bc50ffa) (w 0x22cc11280bb0126 0x5404c87570e7a 0x5602b837f0162 0x5cc0a6840b17a1)) (q (w 0x5408d830b0512 0x5602b837f0262 0x26544c4405b80b6 0x3044d180e31066) (w 0x16c39981dd081a 0xdfc00a876d0ef2 0x78200ac01b00ae 0x168c16d8b3707f6))) (q (q (w 0x4c41bf813908a6 0x53c51b405b8036 0x33404cc01b0436 0x15c00a813906fe) (w 0xf041d240158242 0x24a02bc01b06aa 0x8f435e40b18192 0x277405740cd8346)) (q (w 0x3a4447832d036e 0x89418980d50c2e 0x36e00a884e819f 0x27c206ec0151095) (w 0x4dc1a781dd11f2 0x104042832f123e 0x2f0a07cc01b06fe 0x5ec03f816f065e)))) (q (q (q (w 0x6c0e1837d0a6a 0x18f42e180d6820f 0x21407c832f09f6 0x29cc11280750082) (w 0x1f944278273020e 0x37440b801b0386 0x16d206bc0150242 0x4c42ad41078422)) (q (w 0x70c06e853703aa 0x38206bc0d7002a 0xc0402d408f811e 0x542288a6080b7) (w 0x115400c40e181ae 0x156c29b884a8033 0x9fc53980330936 0x6c3f285770386))) (q (q (w 0x18fc072844a821f 0xd9c19582c703c6 0x182c408855d0a06 0x185c30d84a1071a) (w 0x280c50a808d07c6 0x213c16c810f0916 0x11f407087e50a52 0x5442a801501ae)) (q (w 0x6c1118270811b 0x110c1d7809081af 0x16a048c64b149a 0x34406b405b86b6) (w 0x69c3418a7304ea 0x19142f3863701f2 0x205c048840d0ca2 0x48413981dd00b6))))))) (q (q (q (q (q (q (w 0x6c06e80150fca 0xc8a02dc01514c2 0x34600d805b0aee 0x13ac0508b6302ed) (w 0x8342f281c70d1e 0x1c5e880e3024a 0x1e1bf8131016a 0x6c09280e31345)) (q (w 0x27e071809e8143 0x6d42278a450231 0x1c18f8093029a 0x1e1bf81310066) (w 0x774081809f133d 0x29cc41786170bba 0x23843f280d1000e 0x16c2bb82d901ba))) (q (q (w 0x1e046801501b6 0x1e003801510a9 0xfc202dc01b0bf1 0x5a4065408d82b2) (w 0x6c4dc409f835a 0x39c04f8264816b 0x28204fc22516e6 0xf1c01240a19042)) (q (w 0x7a45e8863106ba 0x2fc071803d0d9e 0x18dc094812710be 0x24432886450bce) (w 0x1c1c0ee84ad06fe 0x11f400688ad0e92 0x1a343a540258036 0x42405486cf026e)))) (q (q (q (w 0xb2c19783590852 0x94030837f123e 0x3439b8749115a 0x6c23e81310242) (w 0xe2417f89dc804b 0x120c1e4835f004e 0x261c01c8403090e 0x261c56d84828073)) (q (w 0x267428081e4807b 0x24c22185c9090a 0xf457484090176 0x19141bf80910fb6) (w 0x11f42568a3d0bba 0xf601281dd0182 0xebc07183570125 0x247c27d82cb06b2))) (q (q (w 0xf4030829106fe 0x6c0ee80250182 0xdfc04c8830804b 0x178431c8401078e) (w 0x124c57186cf12ea 0x1cdc39e815d02fa 0x17a201ec121001a 0x17cc49986db05ba)) (q (w 0x2d440ca80e301e6 0x261c20183c7004e 0x18e42ef860d0182 0x16f405781ad02d2) (w 0x8945528a3d0bc2 0xd945a840278f82 0x146c28c83c70922 0x155c01340a986fe))))) (q (q (q (q (w 0x92409887cb0e3a 0x262013c225154a 0x24c05480270272 0x177c306866b0176) (w 0x8942568121147a 0x183453d402786fe 0x3242ef87cd0db6 0x24c4cf80990062)) (q (w 0xb2c197835901c6 0x9c0308291123e 0x9401e822506fe 0x5ca012c01b03ba) (w 0x46c1858289050e 0x6c098802506fe 0x24420680a0804b 0x15f43ab402786fe))) (q (q (w 0x1d8439880c1004e 0x9600681dd004a 0x191405781ad0071 0x177440885bd0c72) (w 0x30451e86050bc2 0x29a43034039844a 0x39c074809f00ca 0x845e38264807b)) (q (w 0x3439d4021803e 0xfc01e899e80cb 0xe403080210e32 0x106c00d82250182) (w 0x11f40ee80650f72 0x943aa8025095a 0xe601280648043 0x11f43558ad512c9)))) (q (q (q (w 0x41a78b2a807b 0x1ef438c87b30d7e 0x30401e81510182 0x77401c88d70236) (w 0x106c00d8021004a 0x623e802503ba 0x8600680df0e79 0x57435f808d0661)) (q (w 0x401087bd0f62 0x860128755004a 0xac01280010f61 0x6c4c78021004a) (w 0x861518b3c8003 0x6c1d688bd115d 0x7740608026804b 0x4539898f0fca))) (q (q (w 0x205c425801b001a 0x22446e40018002 0xa44197891f002e 0x6c46b40278036) (w 0xf1c22180468073 0x6c4c68000807b 0xfe52a83528003 0xcec56b80710521)) (q (w 0x82023c01b067a 0xae416883270552 0xc8404886510b86 0x1bb42fc81dd0e06) (w 0x18ac0a981c70b4a 0x4098837f0176 0xe941b984c30036 0xd540fc81fd02c2)))))) (q (q (q (q (q (w 0x117c018832f00ae 0x2ec315809302a6 0x89437c84ff0dfa 0xdfc09880010dda) (w 0x110c01f40218036 0x1bf4381816d0126 0x18c27f85a9064a 0x1be41bf80210e0a)) (q (w 0x437b80010dfe 0x1cb41cb89448043 0x24a01fc37f09c2 0xdfc04080bb072a) (w 0xe401f81c30036 0x19601080578292 0x99429681ad02d5 0x12c2c084f116e6))) (q (q (w 0xb841b180bd0572 0x1b6411287bf0d7e 0x181c30886910f66 0x1d540ee868907c2) (w 0x19401c87b915a2 0x12e010813f028a 0x8402580570f61 0x8402386f28043)) (q (w 0x6c4c740218002 0x1b9434384ca808f 0x12e34b86ad0dbe 0x27e414285031245) (w 0x12c3f387ff0d86 0x7dc131404b89fe 0x248c32884b10c12 0x200c3f0828513c2)))) (q (q (q (w 0x1f9436286e10fda 0x13fc415804a80af 0x12e3f2884f00ae 0x5e407580a5063d) (w 0x4fc02583bf0236 0x340e981450292 0x263c01c80210002 0x4341c5404b8036)) (q (w 0x205c46b811b007e 0x12c37c8787027e 0x8600d80210002 0xeaa01fc3af104d) (w 0x6c1d6404b8036 0x19600d823280af 0x4da038c01b051d 0x6c2d840898036))) (q (q (w 0x21e00d8086811b 0x232a04fc01b0725 0x6c12a40a18036 0x2a600d82b2814b) (w 0xdaa05fc01b0b15 0x6c0f040cb8036 0x6e00d885a81a3 0x2641bf813101a1)) (q (w 0x5dc38a40d186fe 0x42f686ea81af 0x606f8021001a 0x2072010c87b0121) (w 0x215206dc001000e 0xd3c4fa40dd8002 0xcbc48f86450112 0x1ee4206837f0122))))) (q (q (q (q (w 0x2a2c40b807503ba 0x1f9406d808101ba 0x187c010884a80eb 0x77406e81a7046e) (w 0x205c12e80750002 0x3bc16540218fca 0x14ba03ac0811516 0xdfc1658025038e)) (q (w 0xfe27d803f0113 0x212a048c4510041 0x159430b860b0112 0x2384040814105ce) (w 0x974000884f10aa 0x1f9401080db0122 0x41a044c05b0043 0x2bc4cf801f02d2))) (q (q (w 0xdfc058401f947a 0x75439380928123 0x37e42580b186fe 0xf2070c1c30112) (w 0xb2c5e8807d00c2 0x28ec175403d86fe 0x191413b8a0700a6 0x177412586390c2e)) (q (w 0xf407181250bc2 0x1c843e7826b03ba 0x40203ec2d909fe 0x3241a780b5078e) (w 0x9c0ee80e30212 0x214165832f123e 0xefc098807d0082 0x298407081d304ba)))) (q (q (q (w 0x37440b884b0112 0x1c440104027909e 0x11240114027804e 0x212c0408075007e) (w 0x213c42a8a6105b2 0x2240008063102e 0x9c070825d077e 0xf2010c0210e22)) (q (w 0x2ca013c99f01c6 0xf42ef80e30c1a 0x1dec38287cd004e 0x2bc2fb8a06807f) (w 0x17942de8617147a 0x1d6308860f0c16 0x1bba03ec5c50621 0x103402c40858872))) (q (q (w 0xb2a02cc7030df2 0x164040884101fa 0xdfc00e80bb03ba 0x31c3d840598262) (w 0x5402c876b03ba 0x166000825d0042 0x1bdc1bf80bb0031 0x2b7c02486ca8033)) (q (w 0x1bb4377801901a2 0x401080150e06 0x264049401980b2 0x2cca024c37f017e) (w 0x1a6c05b82130c36 0x27a435a814b017a 0x1d3412e81dd028e 0x64024875d0002)))))))) (q (q (q (q (q (q (q (w 0x1daa044c02100b2 0x2f403b40998092 0x5040a386bf0db2 0x6404480990092) (w 0x77402c80010042 0x4c42086f28033 0x5400c8009001e 0x2702004c0010042)) (q (w 0x247410f80a10286 0xac405581750186 0x6ac0cd82ad015a 0xe6c08d80eb1596) (w 0x841df8001002a 0xaa007c00904ba 0x3ac2d680d700da 0xefc08d806302f2))) (q (q (w 0x3c010800904ba 0x3e02d80098002 0x1d5c00e80270dd9 0xdc28683128027) (w 0x185c32280f3090a 0x4c37685dd007a 0x1d5c000874d003a 0x5607e88d08027)) (q (w 0xf402280f30045 0x66386876f0dde 0xae4029860b1759 0xae200cc01905b2) (w 0x1db437c82d900ea 0x89400e803f0032 0x128c22180150026 0x71c18f80930082)))) (q (q (q (w 0x41bf84e70176 0xa9c031801d001e 0x13f400cc1dd0042 0x27c00c4023801e) (w 0x82c00f40198046 0x281c13d86f70f72 0x16f430b87b31406 0x1844307860b0bca)) (q (w 0x1dac3df82d90572 0x1d54112800f0002 0x28c351401f83ba 0x281c28382130b06) (w 0xae430586170d16 0x1efc041876b05b2 0x6cc18f8243003e 0x13a45728289038e))) (q (q (w 0x7400780090002 0x643aa82250042 0xf2c02980ce803f 0x19cc069851d05d6) (w 0x9dc13d863d0ca2 0x1c64391807d027a 0x7743dc87b30dee 0x8e16c822504ba)) (q (w 0x1efc3d88491095a 0x12f402540278ed6 0x81440c821f0116 0x137c0138081116a) (w 0x840078001003e 0xae1c780190eaa 0x12f41e2808b0405 0x254c04089450ff2))))) (q (q (q (q (w 0x13843aa802700c6 0x6401080010056 0x7a015c00f09fa 0x8400080271352) (w 0x7e00780190eaa 0x1c6401180d307d9 0x1ee43d987bf0f62 0x4ec1a6402383ba)) (q (w 0x48c2b98407160e 0x81c10f803b037a 0x138425c84bd0406 0x2a44a980710002) (w 0xdec1a3833d0102 0x640078009003e 0x1b4a00cc0210056 0x89401e804501e6))) (q (q (w 0x1dbc3b6877b010a 0x3c000874d0e1a 0x641bf80bb0302 0x7e0988021003a) (w 0x1b9a009c00f0025 0xf406080f300ba 0xb6402940278e0a 0x1a4a013c0271092)) (q (w 0xb640608583027a 0x9c3e087cd0df2 0x110c00f8013044a 0x60404981dd0082) (w 0x143c05d84ed116a 0x4c41bf801d09ce 0x640e7800f0042 0x4c000876a8027)))) (q (q (q (w 0x9e0098754803f 0x89403e82770045 0x1efc37b82d903ba 0x4c013801f095a) (w 0x2342011c021001e 0x185c071888f0376 0x81c0c98a0701aa 0x1efc45a820505b2)) (q (w 0x9c11280230102 0x3c0e78013003e 0x3e00487110032 0x5a009c12f07f1) (w 0xc7c009825109ca 0x2c413c82891352 0xbbc009c11b1402 0x97400483bf002f))) (q (q (w 0x21fa004c021001e 0x112402988490a0a 0x21c40b400f85b2 0x17b408e82530033) (w 0x29ca00fc00901b6 0x1c0e940218012 0x16e200fc01f0002 0x140d0816f00de)) (q (w 0x17b408e80190006 0xe004801d003e 0x77a002c0090bd9 0x1be405c8275013a) (w 0x1bfc38186f30dde 0x400380090dd6 0x47402140198006 0x640408005003f)))))) (q (q (q (q (q (w 0x70c06f40038006 0x2a2200cc00300b6 0x2040988b1d002a 0xdfc42540159516) (w 0x8400181c5011a 0x9bc2b381188047 0xc7c0da84a3029a 0x18c02d81c5003a)) (q (w 0x6401080791096 0x1c6a00cc0230006 0x3c3a5402380f2 0xcbc04880310d9e) (w 0x3e1bf80930e6e 0x188422f8a070e95 0x84c2ed86510d9e 0x18403986990266))) (q (q (w 0x2ec0498443001e 0x3e39e874506fe 0x1cea013c05b0005 0x1ccc39886eb001e) (w 0x3e00c80090002 0x76414b82950199 0x23bc0f588e30406 0x25c034402b8346)) (q (w 0x175c47840318472 0x440e781ff040e 0x18402881a30046 0xa540ee80310dee) (w 0x1e406682750542 0x23bc0f581c50056 0xc00c800f0346 0x16002800f804e)))) (q (q (q (w 0x20400281c50055 0x160018019001e 0x640028737002d 0x4a007c0090006) (w 0x3c0d1805b11de 0xe0018019000a 0x212a002c0db0e22 0x840018033002a)) (q (w 0x34439d4005800a 0x1cdc00180050052 0x2600485ed0012 0x1c14580a70ded) (w 0x240d188ef0002 0x60018711000a 0x140008081003d 0x1fc0bb40018012))) (q (q (w 0xdfc012806515a6 0x29400081d70c4e 0x41bf8ad30386 0x1607680008007) (w 0x2003c2f30001 0x75c000400985e2 0x4e0828000801f 0x200ac0ff0001)) (q (w 0x3ec000401781ea 0x7e17680008033 0x2010c0f10001 0xb3400040238592) (w 0x9e17c8000804b 0x2014c2cf0001 0x8d4000402b8396 0xce17a80008063))))) (q (q (q (q (w 0x201bc8cf0001 0x286c000403d812a 0x1064228000807f 0x2021cac30001) (w 0x2d2c000404582e2 0x12e0c480008093 0x2029cb750001 0x63c00040598f42)) (q (w 0x19618b800080bb 0x2034c66d0001 0x29f4000406d81b2 0x1c612f800080df) (w 0x203ac57b0001 0x2940004077955a 0x1f6492800080f3 0x203fc2670001))) (q (q (w 0x2b4c000408387d2 0x21e1348000810b 0x2044c10b0001 0xfac000408b960a) (w 0x2460958000811b 0x2049c2090001 0x154000405f80be 0x2561a8800080ab)) (q (w 0x2005c00b0001 0x32c0004035806a 0x2661208000812f 0x204ec1ef0001) (w 0x744000409f849a 0x28640c81908003 0x28e14f819700fd 0x60a001c0031095)))) (q (q (q (w 0x1fa052c0170042 0xac0fe81b3052a 0x120404640a78146 0xb604e81ff005a) (w 0x2360df81b903fd 0x2a601980090559 0x25404180770021 0x46007800316de)) (q (w 0x1daa03bc08f02bd 0x1cec37b80838206 0x17c5e881dd05a2 0x8fc036809d00c2) (w 0x44007806f012a 0x940f8802c8023 0x1d8a016c011001e 0xf401681350336))) (q (q (w 0x3c008806f000a 0xc7402540058006 0x47c559401196de 0x240608207040a) (w 0xcc03880a900b2 0x212004c2d100ea 0xdfc00980f702ee 0xc7c0138064805b)) (q (w 0x5e01080170306 0x284010c07302c5 0x21c01c8017000e 0x3c0018bd5000a) (w 0x1d8c4838056804f 0x8c01f80890092 0x1dc013402380d2 0x2340bf8b350136))))))) (q (q (q (q (q (w 0x1740268073158a 0x21c14180070142 0xb400b80230072 0x3c002800317aa) (w 0x18c00885ac800f 0x7c401d8930804f 0xce10281ff00e6 0x1f4497801b043d)) (q (w 0x184041873a8037 0xcc0cd89070036 0x9c03180110dee 0xb44003804f03ba) (w 0x2c01680170046 0x3c002800317aa 0x28d2002c0030132 0x68c51281990e5e))) (q (q (w 0x1540188762800f 0x1400381a3001e 0x8fc5e840058006 0x1e00780950052) (w 0xdd2004c01f0011 0x18dc31086450626 0x15cc20381f50c7a 0xdc27e834704b6)) (q (w 0x27541a7839f040e 0x24029837709a6 0x42d3807305a2 0x11c031809d00da) (w 0x140ee805b012e 0x6003800f0006 0x1bdc39d88a3013d 0x29b40ff81dd0326)))) (q (q (q (w 0x11c037806d0442 0x1c007800500b6 0x93c0b140018002 0x5c03285a70612) (w 0x1402d804700c6 0x60a003c001001e 0x1f2004c01301ee 0x18c2d380470042)) (q (w 0x12ec062834c8017 0x81c10f80730082 0x18c2d38047012e 0x22c021800b00b6) (w 0x61c0078003000a 0x1c00480a50316 0x7c403240018002 0xddc023821f0076))) (q (q (w 0x8140ff806b005e 0x140078001034a 0x600180990006 0x1bc036804514d9) (w 0x16c05181ff001a 0x1fc14a8257014e 0x400180050346 0xbc048883e800f)) (q (w 0x265c049862b00c6 0x1c071804d00ce 0x81c030827500a2 0xa5412b80a703fe) (w 0x40d1800500fe 0x24bc01240018006 0x1ec0c040058102 0x6400a80030056))))) (q (w 0xd401580050002 0x264000c0030002 0x403c40038006 0x1d0006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h45 h55 h59 h80 h87 h95 h103 h107 h117 h120 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574920 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3572⟩,⟨(R u103 (R u87 Z346 87) 103),Z1402,(R (R Z2456 u47 47) u64 64),Z3860⟩,⟨Z659,Z1541,(R u55 (R (R (R Z2829 u23 23) u39 39) u53 53) 55),Z3978⟩,⟨(R u82 Z902 82),(R u103 Z1893 103),(R (R Z3200 u61 61) u64 64),(R Z4083 u45 45)⟩⟩,⟨⟨(R u1 Z101 1),Z1235,Z2267,Z3619⟩,⟨(R u65 Z443 65),Z1430,(R u34 (R u18 Z2560 18) 34),(R Z3907 u107 107)⟩,⟨Z724,(R u80 Z1649 80),(R (R Z2960 u123 123) u125 125),Z4005⟩,⟨(R u87 Z960 87),(R u103 Z1999 103),(R u127 Z3291 127),(R Z4115 u107 107)⟩⟩,⟨⟨(R Z190 u66 66),Z1286,(R Z2328 u125 125),Z3746⟩,⟨Z531,Z1478,(R (R Z2642 u119 119) u123 123),Z3931⟩,⟨(R u80 Z807 80),(R u98 Z1735 98),Z2998,Z4043⟩,⟨(R u82 Z1009 82),(R u103 Z2044 103),Z3337,Z4133⟩⟩,⟨⟨Z300,(R (R Z1364 u31 31) u59 59),Z2367,Z3823⟩,⟨Z615,Z1510,(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z3957 u120 120)⟩,⟨(R u80 Z825 80),(R u34 Z1810 34),(R Z3095 u59 59),Z4063⟩,⟨(R u18 Z1082 18),(R u34 Z2125 34),Z3463,(R Z4154 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1196,Z2224,Z3579⟩,⟨(R u80 Z397 80),Z1407,(R (R Z2461 u16 16) u64 64),Z3868⟩,⟨Z665,Z1552,(R u55 Z2865 55),Z3984⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),Z3216,Z4088⟩⟩,⟨⟨(R u65 Z118 65),Z1262,(R Z2271 u107 107),Z3635⟩,⟨(R u65 Z450 65),Z1437,(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1659,Z2966,Z4011⟩,⟨Z967,(R (R u103 Z2008 103) u119 119),(R u127 Z3297 127),(R (R Z4120 u107 107) u120 120)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1303 18),Z2345,Z3760⟩,⟨Z543,(R (R Z1495 u95 95) u125 125),Z2647,Z3938⟩,⟨(R u80 Z811 80),(R u98 Z1740 98),Z3013,Z4048⟩,⟨(R (R Z1046 u23 23) u53 53),Z2067,Z3385,Z4138⟩⟩,⟨⟨(R u103 Z330 103),Z1370,Z2371,Z3833⟩,⟨Z632,Z1527,(R (R u117 Z2751 117) u125 125),Z3962⟩,⟨(R u18 (R u1 Z833 1) 18),Z1824,Z3112,(R Z4068 u107 107)⟩,⟨(R u18 Z1094 18),(R u34 Z2134 34),Z3488,(R Z4162 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1200,Z2233,Z3595⟩,⟨(R u1 Z411 1),Z1421,Z2488,Z3878⟩,⟨Z671,(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z2885 u64 64),Z3991⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1936 98),Z3223,(R Z4095 u120 120)⟩⟩,⟨⟨(R u65 Z128 65),Z1268,Z2309,Z3651⟩,⟨Z497,Z1444,(R u55 Z2601 55),Z3921⟩,⟨(R u80 Z755 80),(R u98 (R u65 Z1689 65) 98),Z2978,Z4034⟩,⟨(R u18 Z982 18),Z2025,Z3318,(R Z4124 u45 45)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1319 82),Z2357,Z3764⟩,⟨Z555,Z1500,Z2681,Z3945⟩,⟨(R u80 Z815 80),Z1756,Z3071,Z4052⟩,⟨(R u117 Z1058 117),Z2097,Z3434,Z4142⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z1392 u95 95) u123 123),Z2381,Z3840⟩,⟨Z650,Z1532,Z2768,Z3967⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),(R Z3120 u123 123),Z4072⟩,⟨(R u82 Z1113 82),(R u98 Z2148 98),Z3496,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u87 Z1213 87),Z2241,Z3615⟩,⟨(R u65 Z434 65),Z1426,Z2538,Z3901⟩,⟨(R u80 Z700 80),Z1643,(R (R Z2934 u59 59) u61 61),(R Z3997 u45 45)⟩,⟨(R u87 Z949 87),(R u98 Z1948 98),(R Z3227 u125 125),Z4099⟩⟩,⟨⟨Z158,Z1277,Z2320,Z3719⟩,⟨Z518,(R (R Z1469 u31 31) u61 61),Z2623,Z3926⟩,⟨(R Z776 u95 95),(R u34 (R Z1729 u2 2) 34),Z2992,(R Z4039 u107 107)⟩,⟨(R u82 Z999 82),Z2031,Z3327,(R (R Z4129 u45 45) u120 120)⟩⟩,⟨⟨Z244,(R u82 Z1332 82),Z2362,Z3774⟩,⟨(R Z587 u16 16),Z1504,(R u117 Z2732 117),(R Z3951 u45 45)⟩,⟨(R u80 Z819 80),(R u103 Z1791 103),Z3091,Z4058⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z2114 u107 107),Z3452,Z4148⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z1398,(R u127 Z2424 127),Z3849⟩,⟨Z654,Z1536,(R u117 Z2788 117),Z3972⟩,⟨(R u18 Z890 18),(R u103 Z1880 103),Z3194,Z4077⟩,⟨(R u87 Z1158 87),(R u98 Z2157 98),Z3521,(R u87 Z1158 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3574⟩,⟨Z353,Z1403,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3861⟩,⟨Z660,Z1542,(R u55 Z2860 55),Z3979⟩,⟨(R u82 Z903 82),(R u117 (R u103 Z1894 103) 117),(R (R Z3201 u61 61) u64 64),(R Z4084 u45 45)⟩⟩,⟨⟨(R u1 Z102 1),Z1236,Z2268,Z3620⟩,⟨(R u65 Z446 65),Z1432,(R u34 (R u18 Z2561 18) 34),(R Z3908 u45 45)⟩,⟨(R (R Z746 u16 16) u47 47),(R u80 Z1651 80),(R (R Z2961 u123 123) u125 125),Z4006⟩,⟨(R u87 Z961 87),(R u103 Z2002 103),(R u127 Z3293 127),(R Z4116 u107 107)⟩⟩,⟨⟨Z194,Z1288,Z2329,Z3756⟩,⟨Z534,Z1479,(R Z2643 u119 119),Z3934⟩,⟨(R u80 Z808 80),(R u98 Z1736 98),Z3001,Z4044⟩,⟨(R u82 Z1011 82),(R u103 Z2046 103),Z3339,Z4134⟩⟩,⟨⟨Z302,(R (R Z1366 u31 31) u59 59),Z2368,Z3826⟩,⟨Z618,Z1514,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3958⟩,⟨(R u80 Z827 80),(R u34 Z1811 34),(R (R Z3096 u59 59) u64 64),Z4064⟩,⟨(R u18 Z1083 18),(R u34 Z2128 34),Z3464,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1197,Z2228,Z3589⟩,⟨(R u80 Z399 80),Z1412,Z2473,Z3873⟩,⟨Z666,Z1606,(R u55 Z2866 55),Z3986⟩,⟨(R u82 Z910 82),(R u34 Z1918 34),Z3218,Z4090⟩⟩,⟨⟨(R u65 Z125 65),Z1264,Z2303,Z3637⟩,⟨(R u65 Z452 65),Z1438,(R u98 (R u82 Z2587 82) 98),Z3916⟩,⟨(R u80 Z751 80),(R u34 (R u1 Z1663 1) 34),Z2968,Z4012⟩,⟨Z970,(R (R u103 Z2009 103) u119 119),(R u127 Z3300 127),(R Z4121 u107 107)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1305 18),(R Z2351 u45 45),Z3761⟩,⟨Z544,(R (R Z1496 u95 95) u125 125),Z2652,Z3940⟩,⟨(R u80 Z812 80),(R u98 Z1742 98),Z3015,Z4049⟩,⟨(R u87 Z1051 87),Z2080,Z3395,Z4139⟩⟩,⟨⟨(R u87 Z332 87),Z1381,Z2374,Z3835⟩,⟨(R Z643 u45 45),Z1528,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3964⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),Z3115,(R Z4069 u45 45)⟩,⟨(R u82 Z1103 82),(R u34 Z2135 34),Z3489,(R Z4163 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1202,Z2235,Z3596⟩,⟨(R u1 Z421 1),Z1423,(R Z2511 u53 53),Z3879⟩,⟨Z678,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2912,Z3992⟩,⟨Z917,(R u98 Z1937 98),(R Z3224 u125 125),(R Z4096 u120 120)⟩⟩,⟨⟨(R u65 Z129 65),Z1271,Z2311,Z3654⟩,⟨(R Z510 u66 66),Z1446,Z2604,Z3923⟩,⟨(R u80 Z757 80),(R u98 (R u65 Z1692 65) 98),Z2989,Z4035⟩,⟨(R u18 Z986 18),Z2026,Z3319,(R Z4125 u45 45)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1323 82),Z2358,Z3765⟩,⟨(R Z560 u107 107),Z1501,Z2682,Z3946⟩,⟨(R u80 Z816 80),(R Z1769 u39 39),Z3085,(R Z4054 u107 107)⟩,⟨(R u117 Z1059 117),Z2100,Z3437,(R Z4145 u120 120)⟩⟩,⟨⟨(R u103 (R u87 Z336 87) 103),(R (R Z1393 u95 95) u123 123),(R u127 Z2411 127),Z3841⟩,⟨Z651,Z1533,(R Z2776 u53 53),Z3968⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),(R Z3121 u123 123),Z4073⟩,⟨(R u82 Z1115 82),(R u98 Z2151 98),Z3500,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u87 Z1214 87),Z2242,Z3616⟩,⟨(R u65 Z437 65),Z1427,Z2541,Z3902⟩,⟨(R u80 Z701 80),(R u80 Z1646 80),(R (R Z2935 u59 59) u61 61),(R Z3998 u45 45)⟩,⟨(R u87 Z950 87),(R u98 Z1950 98),(R Z3228 u125 125),Z4100⟩⟩,⟨⟨Z159,Z1280,(R Z2323 u125 125),Z3722⟩,⟨Z519,(R (R Z1470 u31 31) u61 61),Z2624,Z3927⟩,⟨(R u80 Z804 80),(R u98 Z1730 98),Z2994,(R Z4040 u45 45)⟩,⟨(R u82 Z1000 82),(R u103 Z2039 103),Z3328,(R Z4130 u45 45)⟩⟩,⟨⟨Z262,Z1337,Z2363,Z3816⟩,⟨(R Z588 u16 16),Z1507,(R u117 Z2733 117),Z3952⟩,⟨(R u80 Z820 80),(R Z1796 u107 107),(R (R Z3092 u59 59) u64 64),Z4059⟩,⟨(R u117 Z1069 117),(R Z2116 u107 107),Z3456,Z4149⟩⟩,⟨⟨(R u87 Z343 87),Z1399,(R u127 (R u103 Z2428 103) 127),Z3854⟩,⟨Z656,Z1538,(R u117 Z2789 117),Z3974⟩,⟨(R u18 Z894 18),(R u117 (R u103 Z1881 103) 117),Z3196,Z4078⟩,⟨(R u87 Z1161 87),(R u98 Z2160 98),Z3524,(R u87 Z1161 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3575⟩,⟨(R Z378 u16 16),Z1404,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3864⟩,⟨Z663,Z1547,(R u55 Z2862 55),Z3980⟩,⟨(R u82 Z906 82),(R u117 Z1898 117),Z3214,Z4085⟩⟩,⟨⟨(R u1 Z103 1),Z1248,Z2269,Z3632⟩,⟨(R u65 Z447 65),Z1433,(R u98 (R u82 Z2577 82) 98),Z3912⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u80 Z1652 80),(R (R Z2964 u123 123) u125 125),(R Z4009 u120 120)⟩,⟨(R u87 Z962 87),(R (R u103 Z2005 103) u119 119),(R u127 Z3294 127),(R Z4117 u107 107)⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1290 18),Z2341,Z3758⟩,⟨Z539,Z1490,(R (R Z2645 u119 119) u123 123),(R Z3936 u120 120)⟩,⟨(R u80 Z809 80),(R u98 Z1737 98),Z3004,(R Z4046 u120 120)⟩,⟨(R u82 Z1012 82),(R Z2063 u120 120),Z3341,Z4135⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R (R Z1367 u31 31) u59 59),Z2369,Z3829⟩,⟨Z621,Z1515,(R (R u117 Z2749 117) u119 119),Z3959⟩,⟨(R u80 Z828 80),(R u34 Z1812 34),Z3108,Z4065⟩,⟨(R u18 Z1087 18),(R u34 Z2131 34),Z3465,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1198,Z2229,Z3591⟩,⟨Z406,Z1413,(R u80 Z2481 80),Z3874⟩,⟨Z669,Z1617,(R u55 Z2869 55),Z3987⟩,⟨(R u82 Z912 82),(R u34 Z1922 34),Z3220,Z4091⟩⟩,⟨⟨(R u65 Z126 65),Z1265,Z2304,Z3639⟩,⟨Z459,Z1440,Z2594,Z3918⟩,⟨(R u80 Z752 80),(R u34 (R u1 Z1668 1) 34),Z2972,Z4014⟩,⟨(R u18 Z972 18),(R (R u103 Z2010 103) u119 119),(R Z3316 u120 120),(R Z4122 u107 107)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1306 18),(R Z2354 u45 45),Z3762⟩,⟨Z546,(R (R Z1497 u95 95) u125 125),Z2664,Z3942⟩,⟨(R u80 Z813 80),(R u98 (R Z1745 u66 66) 98),Z3016,Z4050⟩,⟨(R u87 Z1052 87),(R Z2086 u45 45),Z3430,Z4140⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z1389 u95 95) u123 123),Z2375,Z3837⟩,⟨Z647,Z1529,Z2753,Z3965⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),(R Z3118 u123 123),Z4070⟩,⟨(R u82 Z1107 82),(R u34 Z2137 34),Z3491,(R Z4164 u120 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u87 Z1210 87),Z2236,Z3613⟩,⟨(R u1 Z423 1),Z1424,(R Z2513 u53 53),Z3881⟩,⟨(R Z694 u16 16),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2922,(R Z3995 u107 107)⟩,⟨(R Z940 u23 23),(R u98 Z1942 98),(R Z3225 u125 125),Z4097⟩⟩,⟨⟨(R u65 Z130 65),Z1273,Z2313,Z3706⟩,⟨Z512,Z1447,(R u55 Z2606 55),Z3924⟩,⟨Z761,(R u98 (R u65 Z1694 65) 98),Z2990,Z4036⟩,⟨(R u82 Z997 82),Z2028,Z3321,(R Z4126 u45 45)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1325 82),Z2359,Z3771⟩,⟨(R Z562 u107 107),Z1502,(R Z2696 u120 120),Z3948⟩,⟨(R u80 Z817 80),(R u103 Z1778 103),Z3086,(R Z4055 u45 45)⟩,⟨(R u87 Z1063 87),Z2109,Z3439,(R Z4146 u120 120)⟩⟩,⟨⟨(R u87 Z340 87),Z1394,(R u127 (R u103 Z2416 103) 127),Z3847⟩,⟨Z652,Z1534,(R Z2778 u53 53),(R Z3970 u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),(R Z3122 u123 123),(R Z4075 u120 120)⟩,⟨(R u82 Z1120 82),(R u98 Z2152 98),Z3505,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u87 Z1216 87),Z2262,Z3617⟩,⟨(R u65 Z440 65),Z1428,(R u34 (R u18 Z2551 18) 34),Z3903⟩,⟨(R u80 Z710 80),Z1647,(R (R Z2938 u59 59) u61 61),Z4000⟩,⟨Z951,(R u103 Z1985 103),(R u127 Z3251 127),Z4101⟩⟩,⟨⟨(R Z164 u2 2),Z1282,(R Z2325 u125 125),Z3724⟩,⟨Z522,(R (R Z1471 u31 31) u61 61),Z2636,(R Z3929 u107 107)⟩,⟨(R u80 Z805 80),(R u98 Z1731 98),Z2995,Z4041⟩,⟨(R u82 Z1007 82),(R u103 Z2041 103),Z3333,(R Z4131 u45 45)⟩⟩,⟨⟨Z277,Z1341,Z2364,Z3817⟩,⟨(R Z590 u16 16),Z1508,(R u117 Z2736 117),Z3954⟩,⟨(R u80 Z822 80),Z1799,(R (R Z3093 u59 59) u64 64),(R Z4061 u120 120)⟩,⟨Z1076,Z2117,Z3460,Z4150⟩⟩,⟨⟨(R u103 Z344 103),Z1400,Z2435,Z3858⟩,⟨Z657,Z1539,(R Z2805 u120 120),Z3975⟩,⟨(R u18 (R Z900 u2 2) 18),(R u117 Z1886 117),(R (R Z3198 u61 61) u64 64),(R Z4081 u107 107)⟩,⟨(R u87 Z1167 87),Z2174,Z3525,(R u87 Z1167 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1182,Z2223,Z3578⟩,⟨Z395,Z1406,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3866⟩,⟨Z664,Z1551,(R u55 Z2863 55),Z3983⟩,⟨(R u82 Z907 82),Z1905,Z3215,Z4086⟩⟩,⟨⟨(R u1 Z104 1),Z1260,(R Z2270 u107 107),Z3633⟩,⟨(R u65 Z449 65),Z1436,(R u98 (R u82 Z2583 82) 98),(R Z3914 u120 120)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z1654 u95 95),Z2965,(R Z4010 u120 120)⟩,⟨Z963,(R (R u103 Z2007 103) u119 119),(R u127 Z3296 127),(R Z4118 u107 107)⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1302 18),Z2343,Z3759⟩,⟨Z541,(R Z1494 u95 95),(R (R Z2646 u119 119) u123 123),Z3937⟩,⟨(R u80 Z810 80),(R u98 Z1739 98),Z3007,Z4047⟩,⟨Z1023,Z2064,Z3352,(R Z4137 u120 120)⟩⟩,⟨⟨(R u87 Z329 87),Z1369,Z2370,Z3830⟩,⟨Z630,Z1516,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3960⟩,⟨(R u80 Z829 80),(R u34 Z1813 34),Z3110,Z4066⟩,⟨(R u18 Z1088 18),(R u34 Z2132 34),Z3467,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1199,Z2230,Z3593⟩,⟨(R u1 Z408 1),Z1414,Z2482,Z3875⟩,⟨Z670,(R (R Z1628 u31 31) u64 64),Z2872,Z3988⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),Z3221,Z4092⟩⟩,⟨⟨(R u65 Z127 65),Z1267,Z2307,Z3641⟩,⟨Z460,Z1441,(R u55 Z2600 55),Z3919⟩,⟨(R u80 Z754 80),(R u34 (R u1 Z1669 1) 34),Z2977,Z4016⟩,⟨(R u18 Z981 18),Z2011,Z3317,(R Z4123 u107 107)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1316 82),Z2356,Z3763⟩,⟨Z550,(R (R Z1499 u95 95) u125 125),Z2665,Z3944⟩,⟨(R u80 Z814 80),Z1746,Z3017,Z4051⟩,⟨(R u117 (R u87 Z1053 87) 117),Z2096,Z3432,Z4141⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z1390 u95 95) u123 123),Z2377,Z3839⟩,⟨Z648,Z1530,Z2767,Z3966⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),(R Z3119 u123 123),Z4071⟩,⟨(R u82 Z1109 82),(R u98 Z2145 98),Z3495,Z4165⟩⟩⟩,⟨⟨⟨Z88,(R u87 Z1211 87),Z2240,Z3614⟩,⟨(R u1 Z424 1),Z1425,(R u117 Z2525 117),Z3896⟩,⟨(R Z695 u16 16),(R (R Z1632 u16 16) u64 64),(R (R Z2933 u59 59) u61 61),(R Z3996 u107 107)⟩,⟨(R u87 Z948 87),(R u98 Z1943 98),(R Z3226 u125 125),Z4098⟩⟩,⟨⟨Z139,Z1274,Z2315,Z3716⟩,⟨Z513,Z1453,(R u55 Z2613 55),Z3925⟩,⟨Z768,(R u98 (R u65 Z1695 65) 98),Z2991,Z4037⟩,⟨(R u82 Z998 82),Z2029,Z3325,(R Z4127 u45 45)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1329 82),Z2361,Z3773⟩,⟨(R Z564 u107 107),Z1503,(R Z2699 u120 120),(R Z3950 u107 107)⟩,⟨(R u80 Z818 80),(R u103 Z1779 103),Z3087,Z4056⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z2112 u107 107),Z3445,Z4147⟩⟩,⟨⟨(R u103 Z341 103),Z1395,(R u127 (R u103 Z2422 103) 127),Z3848⟩,⟨Z653,Z1535,(R u117 Z2787 117),(R Z3971 u45 45)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),Z3177,Z4076⟩,⟨(R u87 Z1156 87),(R u98 Z2154 98),Z3506,(R u87 Z1156 87)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1234 u120 120),Z2265,Z3618⟩,⟨(R u65 Z441 65),Z1429,(R u34 (R u18 Z2557 18) 34),Z3904⟩,⟨Z722,(R u80 Z1648 80),(R (R Z2959 u123 123) u125 125),Z4002⟩,⟨Z952,(R u103 Z1997 103),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),(R (R Z4114 u45 45) u107 107)⟩⟩,⟨⟨Z172,Z1285,(R Z2326 u125 125),Z3745⟩,⟨Z530,(R (R Z1473 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),(R Z3930 u45 45)⟩,⟨(R u80 Z806 80),(R u98 Z1732 98),Z2997,Z4042⟩,⟨(R u82 Z1008 82),(R u103 Z2042 103),Z3335,(R Z4132 u45 45)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1363 u31 31) u59 59),Z2365,Z3818⟩,⟨(R u80 Z592 80),Z1509,(R u117 Z2745 117),Z3955⟩,⟨(R u80 Z824 80),(R u34 Z1800 34),(R (R Z3094 u59 59) u64 64),Z4062⟩,⟨(R u18 Z1077 18),(R u34 Z2122 34),Z3462,Z4152⟩⟩,⟨⟨(R u103 (R u87 Z345 87) 103),Z1401,Z2446,Z3859⟩,⟨Z658,Z1540,(R u63 (R u55 Z2811 55) 63),(R Z3977 u120 120)⟩,⟨(R u82 Z901 82),(R u117 (R u103 Z1892 103) 117),(R (R Z3199 u61 61) u64 64),(R Z4082 u107 107)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3560,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
