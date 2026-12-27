import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 103916399648939) (lf 108807456308923179341512744) (lf 131953878499386)) (node (lf 1286173) (lf 14564270279) (lf 549502383035138098) (lf 16644014200)) (node (lf 58827026554891) (lf 133605361361107) (lf 909375) (lf 58827026554891)) (node (lf 102816619602099) (lf 68725718605853) (lf 131951596797976) (lf 102816619602099))) (node (node (lf 114910844559503) (lf 68723839311901) (lf 130307900137643) (lf 1876035)) (node (lf 35736342732825) (lf 6241787981) (lf 2040051) (lf 35736342732825)) (node (lf 15906250925) (lf 52232641470487) (lf 3350935) (lf 15906250925)) (node (lf 16443187381) (lf 6510338139) (lf 128653330300956) (lf 16443187381))) (node (node (lf 945853788618670228) (lf 4228309039) (lf 132507057873069) (lf 131956025983066)) (node (lf 1482925) (lf 13624729743) (lf 576527280542253112) (lf 1482925)) (node (lf 96768768655502) (lf 123709622509781) (lf 3211625) (lf 96768768655502)) (node (lf 31339772813337) (lf 106993846205060452603936802) (lf 119858445107246) (lf 31339772813337))) (node (node (lf 972861642219094152) (lf 1679561) (lf 4722875450107926020144) (lf 16644874360)) (node (lf 1384489) (lf 16175079633) (lf 8255135803) (lf 1384489)) (node (lf 132503030849705) (lf 9150593986187843141784) (lf 128652524994576) (lf 132503030849705)) (node (lf 106115288703129) (lf 495452590436827174) (lf 15369420854) (lf 106115288703129)))) (node (node (node (lf 95118293082253) (lf 103366643826842) (lf 136905372803273) (lf 117660629778496)) (node (lf 990878240020267148) (lf 15638077641) (lf 16309313747) (lf 990878240020267148)) (node (lf 129205167055019) (lf 16309248211) (lf 8658067569) (lf 129205167055019)) (node (lf 12550856883) (lf 68725718556701) (lf 10469269532) (lf 12550856883))) (node (node (lf 936845489248256140) (lf 106115557187741) (lf 1062978719843958954) (lf 15369683030)) (node (lf 53330676293661) (lf 15906480331) (lf 1990887) (lf 53330676293661)) (node (lf 61026184060971) (lf 423386749323493398) (lf 3326245) (lf 61026184060971)) (node (lf 31339772698647) (lf 53332555800657) (lf 10469998620) (lf 31339772698647))) (node (node (lf 1237015) (lf 4722659250934311747632) (lf 7584211051) (lf 15369764960)) (node (lf 1368103) (lf 13557612686) (lf 16712016057) (lf 1368103)) (node (lf 35737416622121) (lf 123709622509721) (lf 3219847) (lf 35737416622121)) (node (lf 66524816023607) (lf 133056612303075) (lf 126455514972206) (lf 66524816023607))) (node (node (lf 1269787) (lf 1876173) (lf 132507057660081) (lf 133056342933606)) (node (lf 12416524455) (lf 123709085556881) (lf 4722929499901061333084) (lf 12416524455)) (node (lf 132504104607917) (lf 4501428942933745877018) (lf 9664692240) (lf 132504104607917)) (node (lf 136902151184537) (lf 15638257863) (lf 133053121708086) (lf 136902151184537)))) (node (node (node (lf 1171471) (lf 1548349) (lf 8855486620552901755048) (lf 126456722931776)) (node (lf 10403111055) (lf 15638012041) (lf 68727597867123) (lf 10403111055)) (node (lf 4094042157) (lf 16443416787) (lf 8658034785) (lf 4094042157)) (node (lf 4094074931) (lf 121510733455517) (lf 105563585773596) (lf 4094074931))) (node (node (lf 1269909) (lf 106115557073053) (lf 1941613) (lf 133055269191766)) (node (lf 53330676293649) (lf 14027432077) (lf 1892535) (lf 53330676293649)) (node (lf 4058562945784431853582) (lf 972895731106496662) (lf 3195205) (lf 4058562945784431853582)) (node (lf 279253416822489110) (lf 4722803383716452892704) (lf 14630469667) (lf 279253416822489110))) (node (node (lf 12282175639) (lf 106115557171377) (lf 7449960495) (lf 133055940280416)) (node (lf 56628540203047) (lf 62127843385361) (lf 8389615723) (lf 56628540203047)) (node (lf 62126769446957) (lf 136903762026649) (lf 100065222246416) (lf 62126769446957)) (node (lf 66524816023605) (lf 958565) (lf 136351119769646) (lf 66524816023605))) (node (node (lf 14698127515) (lf 56630687883271) (lf 132506990543024) (lf 133056611369066)) (node (lf 15637815465) (lf 132505178546321) (lf 1056891) (lf 15637815465)) (node (lf 132503030800529) (lf 121510733373595) (lf 102264782405656) (lf 132503030800529)) (node (lf 9150418326558640242840) (lf 127008828350631) (lf 12482797626) (lf 9150418326558640242840)))) (node (node (node (lf 1187857) (lf 68723570860077) (lf 4501501009324950700074) (lf 136352327729216)) (node (lf 1261710) (lf 15772262603) (lf 134706483601589) (lf 1261710)) (node (lf 12684992683) (lf 16443482325) (lf 8657838145) (lf 12684992683)) (node (lf 12685058227) (lf 1008927827197329564) (lf 123155772080156) (lf 12685058227))) (node (node (lf 1728663) (lf 4362592311) (lf 68727060930637) (lf 14630559834)) (node (lf 10773348927599370633250) (lf 8707854109071898132620) (lf 66528306077753) (lf 10773348927599370633250)) (node (lf 97318524477583) (lf 66526426882073) (lf 3318163) (lf 97318524477583)) (node (lf 12282388647) (lf 15101296848) (lf 102266258800686) (lf 12282388647))) (node (node (lf 1253401) (lf 12953551024) (lf 62129856716849) (lf 15705350250)) (node (lf 127005875364007) (lf 14027432081) (lf 8255332443) (lf 127005875364007)) (node (lf 106114751783085) (lf 136903761928345) (lf 119856431841296) (lf 106114751783085)) (node (lf 106115288719529) (lf 2007269) (lf 12214362166) (lf 106115288719529))) (node (node (lf 1532059) (lf 1646665) (lf 67627817787443) (lf 136355548954736)) (node (lf 1400875) (lf 63227757764691) (lf 1007727) (lf 1400875)) (node (lf 1466419) (lf 120410617757850) (lf 123155503644696) (lf 1466419)) (node (lf 4501284810151336230954) (lf 66527500755017) (lf 12483076154) (lf 4501284810151336230954))))) (node (node (node (node (lf 110512261177481) (lf 103916399583387) (lf 136905372803303) (lf 133053390143546)) (node (lf 103914386186381) (lf 15638012103) (lf 16443662563) (lf 103914386186381)) (node (lf 102816082665643) (lf 14698586323) (lf 778303) (lf 102816082665643)) (node (lf 12550840499) (lf 68725987057749) (lf 133051108442136) (lf 12550840499))) (node (node (lf 114910844559497) (lf 95507501207548606221221916) (lf 129207851638955) (lf 119861129461846)) (node (lf 53328528777241) (lf 7315529805) (lf 2040039) (lf 53328528777241)) (node (lf 12684992653) (lf 52232641372183) (lf 3178789) (lf 12684992653)) (node (lf 12685058197) (lf 6510338135) (lf 131951865233436) (lf 12685058197))) (node (node (lf 10537345173) (lf 1581121) (lf 132507057627309) (lf 133055537627226)) (node (lf 1876141) (lf 13960298694) (lf 576527279736946744) (lf 1876141)) (node (lf 96218677297294) (lf 119311441764505) (lf 3244397) (lf 96218677297294)) (node (lf 66524279136309) (lf 133606435250403) (lf 123156980039726) (lf 66524279136309))) (node (node (lf 972878684850667668) (lf 1745097) (lf 4722875450107657584688) (lf 1876092)) (node (lf 3825606697) (lf 15101206673) (lf 68727732084797) (lf 3825606697)) (node (lf 106114751783057) (lf 1794139) (lf 131951059927056) (lf 106114751783057)) (node (lf 136902151184565) (lf 15638257891) (lf 126456051843126) (lf 136902151184565)))) (node (node (node (lf 112711552868493) (lf 103366643761306) (lf 136905372803241) (lf 119859653066816)) (node (lf 990895282651873428) (lf 14027399305) (lf 16309313715) (lf 990895282651873428)) (node (lf 102266259734699) (lf 1744981) (lf 8658067553) (lf 102266259734699)) (node (lf 16308986035) (lf 123709890978005) (lf 95667980976156) (lf 16308986035))) (node (node (lf 936845489248256136) (lf 103916399665309) (lf 129758144315562) (lf 126458199326806)) (node (lf 35736342700049) (lf 13758980237) (lf 1990871) (lf 35736342700049)) (node (lf 61026184060967) (lf 14564384967) (lf 3277107) (lf 61026184060967)) (node (lf 279253966913945638) (lf 4722803383716721393744) (lf 11677319203) (lf 279253966913945638))) (node (node (lf 47832447000599) (lf 4722659250934311747616) (lf 7584211047) (lf 126458870415456)) (node (lf 30239724216359) (lf 1712209) (lf 16711884985) (lf 30239724216359)) (node (lf 35737416622097) (lf 119311441666201) (lf 83572547584016) (lf 35737416622097)) (node (lf 31339772715033) (lf 827491) (lf 128654538260526) (lf 31339772715033))) (node (node (lf 50031738724379) (lf 1876181) (lf 132506789224625) (lf 136354877866086)) (node (lf 15637749927) (lf 132505178579089) (lf 4722929499901061333052) (lf 15637749927)) (node (lf 132503030833297) (lf 4501428942933745811482) (lf 85772107743256) (lf 132503030833297)) (node (lf 7084382990303170461848) (lf 15638257831) (lf 136351656640566) (lf 7084382990303170461848)))) (node (node (node (lf 11745239183) (lf 35738222026781) (lf 9150634525732254580904) (lf 128655746220096)) (node (lf 10335993998) (lf 8560262142083443769480) (lf 66528306159669) (lf 10335993998)) (node (lf 7315267629) (lf 14832836821) (lf 8658034753) (lf 7315267629)) (node (lf 7852171315) (lf 121510733389981) (lf 10469531676) (lf 7852171315))) (node (node (lf 1466517) (lf 851282596235411612) (lf 68727060930667) (lf 136353804124246)) (node (lf 352291) (lf 15906611405) (lf 1761463) (lf 352291)) (node (lf 4058562945784431820814) (lf 1777753) (lf 3227973) (lf 4058562945784431820814)) (node (lf 12416639155) (lf 123709890961617) (lf 1876003) (lf 12416639155))) (node (node (lf 14429659287) (lf 106115490054320) (lf 7449927727) (lf 136354475212896)) (node (lf 56628540137479) (lf 62128917192721) (lf 8389615707) (lf 56628540137479)) (node (lf 62125695672337) (lf 136904298930377) (lf 102264245534736) (lf 62125695672337)) (node (lf 66524816023593) (lf 1876195) (lf 11677958190) (lf 66524816023593))) (node (node (lf 12550643867) (lf 15503794375) (lf 132506722107568) (lf 136355146301546)) (node (lf 12416524425) (lf 132506252353681) (lf 1056879) (lf 12416524425)) (node (lf 132504104607889) (lf 120960977617098) (lf 105563317338136) (lf 132504104607889)) (node (lf 9150449853405433495704) (lf 1044962122311188646) (lf 117660227125306) (lf 9150449853405433495704)))) (node (node (node (lf 97316511015053) (lf 68723570860061) (lf 4501501008774590709802) (lf 12885917760)) (node (lf 1228942) (lf 129207314784459) (lf 1117027414004498612) (lf 1228942)) (node (lf 15906218155) (lf 14832803989) (lf 3162371) (lf 15906218155)) (node (lf 16443154611) (lf 1008927827197264028) (lf 10469810204) (lf 16443154611))) (node (node (lf 1466523) (lf 4362592303) (lf 68727060930605) (lf 15369715802)) (node (lf 1417385) (lf 14027415751) (lf 66527500640313) (lf 1417385)) (node (lf 96218744414351) (lf 66526963769429) (lf 3162467) (lf 96218744414351)) (node (lf 828762948696850582) (lf 15101264080) (lf 105564793733166) (lf 828762948696850582))) (node (node (lf 101715094462601) (lf 12953518256) (lf 62129722695761) (lf 16108003440)) (node (lf 100067236446375) (lf 15101206729) (lf 8255332411) (lf 100067236446375)) (node (lf 132503030849709) (lf 9150593986187843240136) (lf 123154966773776) (lf 132503030849709)) (node (lf 106115288719513) (lf 1892455) (lf 117659958689846) (lf 106115288719513))) (node (node (lf 1794203) (lf 5973352521) (lf 549502933931933778) (lf 16107143280)) (node (lf 58827026571307) (lf 63228026216531) (lf 1007711) (lf 58827026571307)) (node (lf 63225610018867) (lf 1810525) (lf 15369175064) (lf 63225610018867)) (node (lf 4501284810151336230938) (lf 66527500754985) (lf 15369453626) (lf 4501284810151336230938))))) (node (node (node (node (lf 109962438246537) (lf 846779546229620890) (lf 132506789404873) (lf 136351925076026)) (node (lf 121508719730843) (lf 13490512009) (lf 16443662547) (lf 121508719730843)) (node (lf 129204361732267) (lf 16309199059) (lf 576527829895462974) (lf 129204361732267)) (node (lf 133603213615283) (lf 68725987057741) (lf 136349643374616) (lf 133603213615283))) (node (node (lf 792713258540826760) (lf 106115557187765) (lf 129758144512202) (lf 123159664394326)) (node (lf 35736342732817) (lf 14027432139) (lf 2040023) (lf 35736342732817)) (node (lf 15906349229) (lf 423386749323591750) (lf 3260709) (lf 15906349229)) (node (lf 16443220149) (lf 6376087639) (lf 133051376877596) (lf 16443220149))) (node (node (lf 12147990677) (lf 35738356260921) (lf 1067481769849749676) (lf 136354072559706)) (node (lf 1876149) (lf 13960298638) (lf 16712114409) (lf 1876149)) (node (lf 1450033) (lf 123709622509769) (lf 3252619) (lf 1450033)) (node (lf 35737953558569) (lf 128658297356515) (lf 11677769774) (lf 35737953558569))) (node (node (lf 972878684850667656) (lf 1876169) (lf 132507057856721) (lf 128658296356966)) (node (lf 7046897705) (lf 16174948497) (lf 68727731888189) (lf 7046897705)) (node (lf 132504104607919) (lf 52233044189211) (lf 133050571571216) (lf 132504104607919)) (node (lf 106115288604825) (lf 128108608643271) (lf 128655075131446) (lf 106115288604825)))) (node (node (node (lf 112161729937549) (lf 846779546229620890) (lf 132506789159081) (lf 123158187999296)) (node (lf 990895282651873420) (lf 15638143177) (lf 1099011914909499570) (lf 990895282651873420)) (node (lf 128654538801323) (lf 14564368595) (lf 8658067521) (lf 128654538801323)) (node (lf 1482805) (lf 123709890977997) (lf 100066027552796) (lf 1482805))) (node (node (lf 936845489248239752) (lf 103916399599773) (lf 1062978719843958954) (lf 128657222615126)) (node (lf 53328528744465) (lf 14832771277) (lf 1990839) (lf 53328528744465)) (node (lf 61026049810471) (lf 14564384919) (lf 3326269) (lf 61026049810471)) (node (lf 279253966913945622) (lf 4722803383716721393696) (lf 12214255651) (lf 279253966913945622))) (node (node (lf 1253527) (lf 4722659250934311682080) (lf 7584210991) (lf 128657893703776)) (node (lf 56628540153895) (lf 62127843418129) (lf 1121530463204868280) (lf 56628540153895)) (node (lf 62126769446959) (lf 136904298930389) (lf 85771570872336) (lf 62126769446959)) (node (lf 66524279136297) (lf 860261) (lf 131953073193006) (lf 66524279136297))) (node (node (lf 1286299) (lf 125358554317000) (lf 132506990739664) (lf 15436054630)) (node (lf 12416589993) (lf 132506252353737) (lf 4722929499901061201980) (lf 12416589993)) (node (lf 106114751733905) (lf 4501428942383386017818) (lf 95667712540696) (lf 106114751733905)) (node (lf 9150449853405433594024) (lf 15504007367) (lf 12214829110) (lf 9150449853405433594024)))) (node (node (node (lf 1187983) (lf 68723839311931) (lf 1925227) (lf 131954281152576)) (node (lf 10335993998) (lf 1663051) (lf 68727597867093) (lf 10335993998)) (node (lf 7315365933) (lf 16443449557) (lf 8657969249) (lf 7315365933)) (node (lf 4094107701) (lf 123709890928797) (lf 117658213859356) (lf 4094107701))) (node (node (lf 1269911) (lf 864795044384964764) (lf 68726792478797) (lf 14362312790)) (node (lf 417827) (lf 14832738445) (lf 1117025763931635894) (lf 417827)) (node (lf 4058562945234340462606) (lf 66526963769431) (lf 3293509) (lf 4058562945234340462606)) (node (lf 12416639143) (lf 123709823844560) (lf 16643981347) (lf 12416639143))) (node (node (lf 1499287) (lf 106115490054320) (lf 1974385) (lf 15033401440)) (node (lf 100617059377319) (lf 15101206733) (lf 8389615675) (lf 100617059377319)) (node (lf 62126769446953) (lf 123709622395033) (lf 105562780467216) (lf 62126769446953)) (node (lf 66524816023577) (lf 1908965) (lf 102266795671606) (lf 66524816023577))) (node (node (lf 14698127515) (lf 15503909063) (lf 1085497268139327664) (lf 15704490090)) (node (lf 15637881001) (lf 8855446076609772716176) (lf 1056863) (lf 15637881001)) (node (lf 7084346957107568115856) (lf 120960977617050) (lf 117657945423896) (lf 7084346957107568115856)) (node (lf 1531963) (lf 1908841) (lf 119859250413626) (lf 1531963)))) (node (node (node (lf 97316511015049) (lf 68723839311925) (lf 130307900334283) (lf 14362001475)) (node (lf 10335993998) (lf 15772377291) (lf 1103514964915290292) (lf 10335993998)) (node (lf 12685025453) (lf 9003002018649834406036) (lf 3285391) (lf 12685025453)) (node (lf 12685090997) (lf 995415378645057692) (lf 15369207836) (lf 12685090997))) (node (node (lf 1728667) (lf 4228341815) (lf 110016382146554406048989228) (lf 126458467762266)) (node (lf 1482921) (lf 14027415695) (lf 576527280542384216) (lf 1482921)) (node (lf 96768768688294) (lf 66526963769417) (lf 3309923) (lf 96768768688294)) (node (lf 1515577) (lf 1859683) (lf 11677491246) (lf 1515577))) (node (node (lf 119309428007061) (lf 811075) (lf 4722875450107926216784) (lf 16242221170)) (node (lf 126455515512999) (lf 16174948553) (lf 8255266907) (lf 126455515512999)) (node (lf 106114751783081) (lf 9150593986187843240088) (lf 15369109520) (lf 106114751783081)) (node (lf 136902151184567) (lf 495453140528414790) (lf 119858981978166) (lf 136902151184567))) (node (node (lf 14698373275) (lf 7047094345) (lf 549502933931933746) (lf 136355683172466)) (node (lf 32438747488267) (lf 120410953392339) (lf 1007679) (lf 32438747488267)) (node (lf 63225878470707) (lf 68725987057755) (lf 126454038577176) (lf 63225878470707)) (node (lf 4501284810151336165402) (lf 66528037642313) (lf 126456320278586) (lf 4501284810151336165402))))) (node (node (node (node (lf 109962438312073) (lf 103366643826858) (lf 132506789404841) (lf 12483264570)) (node (lf 846763051944411276) (lf 14564335817) (lf 16443662515) (lf 846763051944411276)) (node (lf 129205167038635) (lf 14698602707) (lf 8658067577) (lf 129205167038635)) (node (lf 16308936883) (lf 68725987057693) (lf 10201563160) (lf 16308936883))) (node (node (lf 936828446616682632) (lf 106115557187757) (lf 129758144512170) (lf 14362124374)) (node (lf 53328528777233) (lf 14832738507) (lf 2039991) (lf 53328528777233)) (node (lf 1433647) (lf 423386749323591702) (lf 3309861) (lf 1433647)) (node (lf 1499191) (lf 1843297) (lf 136349911810076) (lf 1499191))) (node (node (lf 117108525703317) (lf 35738222010417) (lf 1080994217999302828) (lf 14630748250)) (node (lf 125356406571176) (lf 13960265870) (lf 16712016089) (lf 125356406571176)) (node (lf 35737416622125) (lf 136904298930391) (lf 3187075) (lf 35737416622125)) (node (lf 35737953558553) (lf 133056343867619) (lf 15369355310) (lf 35737953558553))) (node (node (lf 972878684850651272) (lf 1745101) (lf 132507057856689) (lf 131956831289446)) (node (lf 11879653543) (lf 132506252353741) (lf 68727329366077) (lf 11879653543)) (node (lf 106114751766673) (lf 4501428942933745877066) (lf 136349106503696) (lf 106114751766673)) (node (lf 136902151184553) (lf 128108608643239) (lf 131953610063926) (lf 136902151184553)))) (node (node (node (lf 112161730035853) (lf 102816283967642) (lf 9150666052579048063144) (lf 15369502784)) (node (lf 990895282651824268) (lf 14564270217) (lf 2007157) (lf 990895282651824268)) (node (lf 128655344107691) (lf 14832804051) (lf 8658034801) (lf 128655344107691)) (node (lf 3825639475) (lf 123709890977949) (lf 102265050841116) (lf 3825639475))) (node (node (lf 1237141) (lf 106115557138589) (lf 129207784521898) (lf 131955757547606)) (node (lf 53330676293657) (lf 15906513101) (lf 1892567) (lf 53330676293657)) (node (lf 4058562945784431853606) (lf 14430134471) (lf 3350935) (lf 4058562945784431853606)) (node (lf 279253966913847318) (lf 4722803383716721328160) (lf 14362001443) (lf 279253966913847318))) (node (node (lf 14429659287) (lf 4722659250934043246624) (lf 7449960551) (lf 131956428636256)) (node (lf 30239724199943) (lf 62128917192777) (lf 8389615731) (lf 30239724199943)) (node (lf 62125695688721) (lf 123709622493337) (lf 95667175669776) (lf 62125695688721)) (node (lf 66524279136281) (lf 893029) (lf 133052584837166) (lf 66524279136281))) (node (node (lf 12550643867) (lf 1630279) (lf 132506990739632) (lf 131957099724906)) (node (lf 11879653513) (lf 123709085524113) (lf 4722929499900524331068) (lf 11879653513)) (node (lf 132504104607913) (lf 121510733439179) (lf 100065759117336) (lf 132504104607913)) (node (lf 9150449853405433594008) (lf 15504007335) (lf 105565599039546) (lf 9150449853405433594008)))) (node (node (node (lf 1433743) (lf 68723570860085) (lf 4501501009324950700106) (lf 133053792796736)) (node (lf 1261718) (lf 14698520779) (lf 68727597867061) (lf 1261718)) (node (lf 11879686315) (lf 14564368533) (lf 8657969217) (lf 11879686315)) (node (lf 12416622771) (lf 123709890863261) (lf 119857237147676) (lf 12416622771))) (node (node (lf 1466519) (lf 4362592315) (lf 68726792478765) (lf 123159932829786)) (node (lf 811043) (lf 15906480269) (lf 2039929) (lf 811043)) (node (lf 97318524510351) (lf 53332287348761) (lf 3342661) (lf 97318524510351)) (node (lf 12416639127) (lf 15101296856) (lf 100067235512366) (lf 12416639127))) (node (node (lf 1761431) (lf 12953551032) (lf 62129856946257) (lf 15436914790)) (node (lf 127005338443943) (lf 16174948557) (lf 8255332459) (lf 127005338443943)) (node (lf 62126769446929) (lf 136904298930329) (lf 117657408552976) (lf 62126769446929)) (node (lf 106115288719541) (lf 1941733) (lf 105565330604086) (lf 106115288719541))) (node (node (lf 120409073885339) (lf 126458200129735) (lf 1990771) (lf 133057014022256)) (node (lf 15637749897) (lf 1728595) (lf 1056831) (lf 15637749897)) (node (lf 8855234388183685070992) (lf 120960977551514) (lf 119856968712216) (lf 8855234388183685070992)) (node (lf 33539064487979) (lf 66528037642343) (lf 123157785346106) (lf 33539064487979)))) (node (node (node (lf 114908697059465) (lf 68723839311917) (lf 130307900334251) (lf 14630469699)) (node (lf 18143888220177) (lf 128657491853515) (lf 1117027413064843444) (lf 18143888220177)) (node (lf 11879686285) (lf 1761367) (lf 3293443) (lf 11879686285)) (node (lf 12416622741) (lf 1008927826794610844) (lf 126454307012636) (lf 12416622741))) (node (node (lf 1728691) (lf 4228341807) (lf 132507057873101) (lf 128657491050586)) (node (lf 1876137) (lf 14027382927) (lf 576527280542384184) (lf 1876137)) (node (lf 96768768688270) (lf 66526963769369) (lf 3342691) (lf 96768768688270)) (node (lf 35737953558581) (lf 63229100089443) (lf 117659421818926) (lf 35737953558581))) (node (node (lf 828746454143238280) (lf 11953940565911115726914) (lf 4722875450107926216752) (lf 16643981413)) (node (lf 126456052383911) (lf 14027399313) (lf 8255266875) (lf 126456052383911)) (node (lf 97318524493969) (lf 9150562459341049888920) (lf 126453501706256) (lf 97318524493969)) (node (lf 136901614297241) (lf 495453140528414758) (lf 123157516910646) (lf 136901614297241))) (node (node (lf 14698373275) (lf 14027399367) (lf 549502933931802674) (lf 16241361010)) (node (lf 58827831894059) (lf 14430150867) (lf 909407) (lf 58827831894059)) (node (lf 11289920815357093109794) (lf 53332555816989) (lf 128653061865496) (lf 11289920815357093109794)) (node (lf 4501284809600976371738) (lf 66528037642281) (lf 128655343566906) (lf 4501284809600976371738))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0e0a781570b75 0x1a0c2a7814d0aa9 0x1a16143826c8d07 0x1a1e164827f0589) (w 0x1722344c68308c5 0x1732345c667089a 0x1a2e345844b08a6 0x15f2346c14b049d)) (q (w 0xcfc2c0468f867e 0xb12348c6790c9e 0x1a3c325469385b2 0x55c127468f8cd6) (w 0x1a5e1a5826c8d2b 0x16da34cc3f70979 0x157a34dc23b0472 0x6aa34ec66705a6))) (q (q (w 0xdca34fc2390392 0xa9434246a1853a 0xec2352c2c70d47 0x34409746a78162) (w 0x1aae0a6824e8d53 0x262356c2130b45 0x12f2357c09b006a 0x2b41d846b187ea)) (q (w 0x8fc2dd46b385a6 0x137426f85f48d6b 0x8dc11c85d48d6f 0x112422786668d73) (w 0xe841d186228d77 0x18941d286368d7b 0x1a9416446bd8d7a 0x1a261fb86888d4b)))) (q (q (q (w 0x16e235fc0ff0261 0x157a360c23b046e 0x922361c55704ea 0x68424f46c5842a) (w 0x8fc0a6812e8343 0x1b261fb84c28d8f 0xb5c13646cb8a0e 0xa742d046cd84fe)) (q (w 0xb8423646cf8b2e 0xee418686a28da3 0x1b4e1bb8375076e 0xeea36ac1e1018d) (w 0xb841dd46d786aa 0x1b6e029809a8db3 0x16fc36ec053012d 0x14402985da8dbf))) (q (q (w 0x5c04c46e1812e 0xd2402980608dc7 0x1b9e00b85b68dcb 0x96a374c2370499) (w 0xbb41dd46eb82de 0x17d426986068ddb 0x1bc628686548ddf 0x18d2379c6dd0d79)) (q (w 0x8ca37ac647074a 0x148429b46f7823a 0x9b237cc52904be 0x9d416146fb85b6) (w 0x1bee1c686fa8dfb 0x1b5237fc12104b1 0xd0c34b46d583ca 0x1a5e06c813c8687))))) (q (q (q (q (w 0x25a380c0170b81 0x5c2e14703809a 0x1c1e18383788e0b 0x1822384c1bd035d) (w 0x16fa385c60d0746 0x1c3638283a3002e 0x183c387c2d504d9 0x176c1d285dc8e23)) (q (w 0x18a41d2863a8e27 0x19541d086468e2b 0x1c6626086528e2f 0x17a38dc17d0361) (w 0x18ca38ec1db00a2 0x1c7e30485db0392 0x177c2ed83350bd5 0x18340e486528e43))) (q (q (w 0x5c04e47238bbe 0x1c9e0ae80c68e4b 0x17cc31485bf044a 0x5640634729823a) (w 0x1b52395c6630ba6 0x1cb62ea85e1044e 0x16e2397c017027d 0x175436a824102b2)) (q (w 0x133c27647318bf6 0x5fc28e852a8e67 0x5742e9417f8a4a 0x18a4063451d8e56) (w 0x14ae33180c68a4b 0x1cae2f682410a39 0x148605c85210a51 0x1c0a294c03906e9)))) (q (q (q (w 0x1cde2f7873580f2 0x17ca39cc117040d 0x4f239dc5f70746 0x9042dd473d8212) (w 0x1d060b282548e7f 0x25a3a1c3c3084d 0x141c30c474580f6 0xbec1b447478a1a)) (q (w 0x1d2e170867a8e93 0x1d3628585070ca5 0x16023a7c16904b1 0x9b23a8c5870a12) (w 0x1d4e1dc82c3054e 0x1adc2ff84e10c7d 0x1d5616a87528d6f 0x1d5e033802f00c9))) (q (q (w 0x1c743acc031012d 0x84c2d4471d80a2 0x133c282475b842a 0x169410986028ebb) (w 0x162c11085d28ebf 0x1ec1d2860a8ec3 0x1b3423947638c12 0x11bc14484128d9b)) (q (w 0x112c337476588e2 0x6041034767889e 0x9ac1ad4769844a 0xa34239476b84ca) (w 0x11442e6476d850e 0x11242e5476f8cde 0x17423b7c76f089a 0x19323b8c5bf066a)))))) (q (q (q (q (q (w 0x1dd62e1877388a2 0x166432a83810c6d 0xf5c15784468eef 0x1dee24884c08ef3) (w 0x19423bec04b035d 0x13404d477f8ef6 0x1e0e00b86ae8f03 0x7f23c2c2210495)) (q (w 0x1e2610d878781fe 0x7be0f980bd03dd 0x7ce05d80c103e1 0xf14246848f0e31) (w 0x1dfc32484f50952 0xe401b85790672 0x194c0de84f5009a 0x13d434647198746))) (q (q (w 0xce4260477f8a06 0x1ec38c80968f17 0xc7c1d186bd0caa 0x81c01d820a8e33) (w 0x1e3e0be81fa8f1b 0x13ec23e47918436 0x193432583bf0f27 0x1e5632986550922)) (q (w 0x193c3cbc4330831 0x81c07c810d02ca 0x193427f84fb04a2 0x10cc237864e8f33) (w 0x3d4275879b8862 0x964108819d03e2 0x13ec27a81f30f32 0x1244326864b077e)))) (q (q (q (w 0x17dc0bc86530caa 0x1944257879502fa 0x189425985df0956 0x1ce412c47998e32) (w 0x17dc3cc86d5044e 0x19243ca817902fa 0x194425985df095e 0x1b5638c86250956)) (q (w 0x1ce627f84fb0f2d 0x924110806f0b31 0x514104850309ea 0x1e6436285f68f33) (w 0x3b40f68197033a 0x6f428184f5028a 0x1e6631284b30c1a 0x10c43cd80f50ec9))) (q (q (w 0x13ec39c84190c9e 0x8d239cc64909fe 0x6740f680bb00de 0x1ce23cdc207041e) (w 0x5f42fb879b01f2 0x1b543cc879502f2 0x177c3258651077e 0x193425984af0956)) (q (w 0x1b5638c86250caa 0x111239cc07d012d 0x3d4239846f055e 0xfdc22e4795817e) (w 0x1e6e00b81408f33 0x16543ad80a90495 0x1c2c03e80710e76 0x6f428184f50d7a))))) (q (q (q (q (w 0x7ba3cec6d50e32 0x7be3ce84b30db6 0x1c0400a877f0ab1 0x15623cec3a10c16) (w 0x182c00a879d0162 0x1b541d081bd00f6 0x2c434641ef83de 0x13d4385870d0aae)) (q (w 0x1b5438c81bd0a06 0x1e760f78099002a 0x1e743cfc057012d 0x34431e41ef83de) (w 0x2c43bf479d8bba 0xb041a183308eff 0xc1c0278379052e 0xd0e19f84c0809f))) (q (q (w 0x11f23d0c43309d1 0x1e9627d87a382fa 0xcc23d3c17908f9 0xa5c160839f0626) (w 0x1ec183837906ea 0x1e404b47a980ae 0xefc3d285f50f57 0x177431e86430922)) (q (w 0x1b541d087a90c7e 0x15c25584af0966 0x1eb603680968f53 0xa4a3d4c0570f52) (w 0x6740f880f301ea 0x34136835d010e 0xa5c16082bd0722 0xbc0f9837906ea)))) (q (q (q (w 0x5404b81b70072 0x674119429380f6 0x9640a281308f5f 0x83c39d80ff0f5e) (w 0x6dc01b81f3021a 0x5c008850309fe 0x1c0c149870d0c5a 0x1af438c862900f6)) (q (w 0x1af403d809703de 0x15c04e41b78f52 0xa4e27a84c083df 0xb5c3d4c3d70889) (w 0x19a23d8c47308de 0x18c23d9c4af0956 0x1ed63d9862b0952 0x1aba3dbc21b03f9))) (q (q (w 0x67410441b7836e 0x15c3a247b9832e 0x1ef638b86350f77 0x19120dbc719036e) (w 0x6dc31987bf8f76 0x6de38c86d50742 0x1c439d87910b29 0x140c27d806900fa)) (q (w 0x86c27746d58d7a 0x176c36a80988e33 0x128425386310c6a 0x170a36ac1b7094a) (w 0x1e4606480d10282 0x1c6a3e0c503035e 0x1e342e185f701a2 0x1f04128811702b2))))))) (q (q (q (q (q (q (w 0x19442bc80c70096 0xe8c32485df0c96 0x7a40f181e70daa 0x128c25381bd0a06) (w 0x26236ac1b70942 0x13d436285f700fa 0xe8c0de81450a06 0x1f0419183e08f87)) (q (w 0x19441df87c30f22 0x195432685df0c96 0x129c0de84ff0746 0x1c2c35e84a10946) (w 0xc8e0db84a50daa 0x1e4605787810ae9 0x1f43e0c0370411 0x92c10882150be6))) (q (q (w 0x189431a809b0f22 0x13d436a870b0646 0x129435e81bd0a06 0x3e409a4323836e) (w 0x140c27f82270f1a 0x1e4607f81348dab 0x79c06386d50e76 0x155c3bf870b03c6)) (q (w 0x18b42ed80d1002a 0x13fc31586250c52 0x128c25381bd0a06 0x1b56252870d0022) (w 0x1f0e28184ff0f21 0x4323e2c5030355 0x1f1e104820f0232 0x1f0c2fb87c502f2)))) (q (q (q (w 0x177c32580d100f6 0x49c36a83a30c9a 0x1af419180110e1a 0x6dc25384a3094a) (w 0x1f43e341b7837a 0x1f1a191c31f0d7a 0x151c28d46d580f2 0x40405c80010a46)) (q (w 0xfd425f40fb81f6 0x1f0c36a85f68203 0x146e0bc81270022 0x1f1630c84a50e15) (w 0x83a3e4c0150aa5 0x182a3e4c7c900f2 0x83c03e87cb84b6 0x1cea3e6c0f902f2))) (q (q (w 0x1f3e1d085f50f76 0x5143e4877f0f9a 0x1f0c09a813301f2 0x440db850309fe) (w 0x146e28d83a102f2 0x19c40be86d50bfd 0x146e0bc81270a36 0x12342ba848f0685)) (q (w 0xf1403d83090e06 0x13d41d186330c52 0x1dfe25586bd0942 0x193436a87910bed) (w 0x13fc0bc851b0efe 0x49c1ed80110a06 0x1dfe15e84728a37 0x146e281851b0355))))) (q (q (q (q (w 0x1ec02783430ad9 0x171c2e985d10922 0x129425580170b9e 0x1c141d0870d0e02) (w 0x146e27a851b009f 0x146c06884f5009d 0x11fc19081ac809f 0x17da28dc50309f6)) (q (w 0xc8e0bc817d0646 0x194c24880170a36 0x12bc25186510c4a 0x13c32a864b0952) (w 0x17cc00b86d48f23 0x1eec31e46d58746 0x1f261d087c3895e 0xa4c19f87030ae9))) (q (q (w 0x18cc35e83a300f6 0xe8c3e4862b0946 0x18ca149c04f0f22 0x18d431584910946) (w 0x124433647c98f6a 0x1f2425284af0cd6 0x1e441d187b50526 0x1eec2ee404f809e)) (q (w 0xe8402782938966 0x1f3602a80968f23 0x1af42ed87d180f6 0x13c1d187910fa7) (w 0x12cc3e886bc8f23 0x13e02787910bbe 0x1ec23b87cd0969 0x1e4625b83db0d7a)))) (q (q (q (w 0x1f5638181cf0af1 0x1e4432884ad0bbe 0x18923c8c6bd00f6 0x177c38681270646) (w 0xc8e2508651094e 0x128432883bf08fa 0x193427d87910ca6 0x13ec19084808f23)) (q (w 0xc8c2ef80d10362 0xefc2488653094e 0x1c34312864d0a06 0x177c3ea86528643) (w 0x1f5625684a10647 0x1f5432883210f21 0xc8a190c6bd00f6 0xc8432584b10946))) (q (q (w 0x4ca190c6bd00f6 0x1c14068825b028a 0x177c008850309fe 0x1c8c257864b0966) (w 0x195419084b3094a 0x1f3a190c04f036e 0xc8e190807d0f4a 0x3bc382c28f0009)) (q (w 0x96c018805f00c6 0x182c2bb8091002a 0xc841d081b70646 0x1e7c02781cf0392) (w 0x12dc1ed84b5077e 0x1c0a048c477034e 0x1af42ba832380f6 0x73c04887c30e47)))))) (q (q (q (q (q (w 0xc841d183a1009e 0x19ac25786328123 0x128c252862a8f23 0x1e9c36a47918f22) (w 0x1e441df84fb0f4a 0x1e9e19083a30122 0xe843d384a50f7d 0x4ca048c0910642)) (q (w 0x72430947a78296 0x1eec31f47c38ce6 0x12443de47cf8c5a 0x1ef431987bf0f7b) (w 0x1efe20587b08f7b 0x17cc0cc8227018e 0x3fc12a862f0daa 0x4cc09a8145029e))) (q (q (w 0x440db850309fe 0x542ab870d0c52 0x6de19083a3094a 0x155c0db87a70f89) (w 0x1e44386801501a2 0x2443de84b7094a 0x1f3c008850309fe 0x24619083a10746)) (q (w 0x6de25084a50c61 0x6dc33e84ab0c65 0x12ac3dd8642836f 0x2440db81cf0e46) (w 0xc841d183a1009e 0x2462568630809f 0x12ac2f446d58bb6 0x1cca36ac6d50966)))) (q (q (q (w 0xa4c3e9470d8436 0xc841d083a3009e 0x9fe13f8276809f 0x6da149c0710131) (w 0x6bc0d881cf02fa 0xd0e0e783428643 0x13b2391c04f0131 0x1ec39147a78922)) (q (w 0x13ba3dec6bd0e47 0x14a404e47c58866 0x71c0d7452980f6 0x9fc16247cf8a06) (w 0x3e40fe427f8592 0x1f560e3877c8fa7 0x26a3ebc117021d 0x1f5c0a047d980aa))) (q (q (w 0xc3c1cf47d78286 0x1f760bc81ac8fb7 0x16123efc145049d 0x106a3f0c1c70392) (w 0x19b433f87e3877e 0x8cc12a47e58cea 0x181407f85d08fcf 0x16dc0e485ba8fd3)) (q (w 0x1fb603e83748fd7 0x1b6c3f7c3430aed 0x124425985dd09ea 0xe8432184a50c8a) (w 0x12443c947f18956 0x17dc03c81ee8fe7 0x19441df84910f4a 0x19342ef86530c96))))) (q (q (q (q (w 0x13c39187170fe2 0x12ac25784a50966 0x844276404f8f7a 0x1c8e06881ae83df) (w 0x9b23dec1cf0981 0xb0c22387f185ba 0xddc19782fd0566 0x5f40ff42fd86f2)) (q (w 0x4d2197c50309f6 0x86c27647f581a2 0x1fde27d84f5070e 0x25a3fcc29d0e0d) (w 0xa743fdc3790072 0x1a43cf86bd0ffb 0xcbe07c804f065e 0x1fee14e807d0ff5))) (q (q (w 0xe8c02786bd0be6 0x1ec197879f0fff 0x1bce37987ee9003 0x19142fa849100f2) (w 0x1ffc25288010e2e 0xcbe1d084f5065e 0x1fbe35e84b30bb9 0x109408d807b05f9)) (q (w 0x1784400c3c7053a 0x1fba401c4b3095e 0x20161d0832f00f6 0x201402a87250215) (w 0x12c41e384250236 0x1ffc2ed829d03ea 0xcbc3f788030c52 0xe8c1d0804f08ee)))) (q (q (q (w 0x200e1848378865f 0x1652402c04f053a 0x1f4038873b0f6e 0x18d4318880500d2) (w 0xcbc07c850309f6 0x197440047b78746 0xf6c02787b70956 0x1ede1d1832f0f6a)) (q (w 0x200635e84ab0c85 0xcbe1d0832f0f6e 0x197414e83c7085d 0x1cec38c85948f6f) (w 0xdcc03e807106f6 0x10ac244843106f2 0x12ac31a829d085e 0x1ed41ed88010f6e))) (q (q (w 0xe8402784fb09ea 0x176a39dc32f0746 0xf6c25887c90f46 0xa7421783bd078e) (w 0x13c27d86290ffe 0x1cec23b832f0746 0x1ede1e983c68f47 0x1edc3ffc29d085d)) (q (w 0xcbc02787a3095e 0x165a197c73b08ee 0x1e42fa87f700da 0xe8425286450922) (w 0x1fde1c384e88f47 0x191424887a30de5 0x1af438b87ef094a 0x13d41d0873b065e)))))))) (q (q (q (q (q (q (q (w 0x1ddc3868598865f 0x13d403c85f700da 0x124402b80970caa 0x129425586530ca2) (w 0xcbe19786550d7a 0xcba35ec43109d5 0x46c17e46f380f6 0x1edc14e842f084a)) (q (w 0x146a17ec4af0956 0x1ff4027451b8922 0xde2027c6f3065e 0x724127432f8072) (w 0x13d4109824a8de7 0x42409f47178a06 0x1e8e0be81aa8e77 0x13323f7c2d308c5))) (q (q (w 0x12942ed48018522 0x12841e34805894e 0x12c41e348078946 0x1e40854809895a) (w 0x202e04b809b002e 0x1c1a406c14f0261 0x344099470780fe 0x20460be81ac901f)) (q (w 0x4fa409c049035d 0x37a40ac119023a 0x205e09f814301ce 0x20663c883bf036d) (w 0x6aa40dc40508d9 0x13fc098481d82f2 0x1f4107481f8a06 0x208e218846c9043)))) (q (q (q (w 0x1912412c07b0de9 0xe2c37d482780f6 0x20a61db83bb0df7 0xde2415c2e10769) (w 0xa3c016482d853a 0x140c27a8694905f 0x17340a585628d2b 0x20ce19c84c29063)) (q (w 0x20d6093814d1061 0x1b22418c6831061 0xf41bb483789ea 0x185241dc3731073) (w 0x20f6218843308da 0x118241fc1cf0c31 0xb6c38848418866 0x210e1c6826c8e23))) (q (q (w 0x1642422c38d06e5 0xfdc25f48478436 0x212e189826c9093 0xeda426c0170589) (w 0x3c4209484f861e 0x9b2428c46d08e2 0x11c2429c341068a 0xd4c136485585c2)) (q (w 0x2166140826c90af 0x183c13082670ea9 0xeea42dc09b0582 0x182442d885d90a6) (w 0xaf4307860b074a 0x214c198485b8136 0x216c1b8809690bf 0x216e04d82bd0772))))) (q (q (q (q (w 0xc1e1d083070c15 0x13a242dc85b009d 0xc0c38848618862 0x13c42d83730586) (w 0x219638882c290c7 0x18241d0860d05fe 0x218c305885b074a 0x217c16a82c285ff)) (q (w 0xe84304860d05fe 0x183c431860b074a 0xc3c42f42ff90b6 0x13c156860f0e22) (w 0x218e42d82c305fe 0xe94305838b10c9 0xbfc43186090e16 0xe2c42142ff90b6))) (q (q (w 0x219624884be90c7 0x17ba433c32b0775 0x21a6108821b0412 0xbfc4338763012d) (w 0xbfc15f809a90cf 0xc1c1bc42ff90ce 0xe84305885b00f6 0xbfe17f870b0c1a)) (q (w 0x117a183c0d107bd 0x13d4231485b87ee 0x514231486789fe 0x21b602b82fe90d7) (w 0x21a427747638ec6 0xeec146883d006e 0x184c17f84fb09ea 0x1c4430d837b053a)))) (q (q (q (w 0x183c14b838b04da 0xdd4385838f0b22 0x18241d2860b0ec6 0xaf404c470b90da) (w 0xe438547118772 0xe417f470b85fe 0xe94305807b06f2 0xbfe385886d0c12)) (q (w 0x1c3a385c43308b9 0x13fc35f470f85b6 0x49437f47638a06 0x5c16446ff8ef2) (w 0x20f617082c28ef3 0x21a612d819d04b1 0x127a183c3f7060d 0x8a41ce449f834a))) (q (q (w 0xc1e27f830690db 0x96412b80ed03e1 0x21c6176826c90df 0x21ce1dd82ad076d) (w 0x21d6130826706be 0x4ca43bc3f708c5 0x20da43cc557029e 0x1be405c487b8672)) (q (w 0x13fc27a88768df3 0x96c08e825690ef 0x1e1e3c3862c90fb 0x21fe1dc8287076d) (w 0x220643e80f102ed 0x220e2f983a50be9 0x2216311806b0b29 0x221e31583a50c79)))))) (q (q (q (q (q (w 0x22262df83a50b81 0x222e2ba83a50aed 0x13d4219838109dd 0xe94320488d89f6) (w 0xf4c1e2488f8c5e 0x2fc001826c878b 0x142c28c861a8007 0xe64133839a9123)) (q (w 0xe6e16983b08733 0xb0a449c4a10ba1 0x5fc05c4895853a 0xeb20bfc19308f2) (w 0xfc43db419386f6 0x11e617483b887e3 0xe8444bc50b0a09 0x12ac25783c69133))) (q (q (w 0x226e2708748878f 0x92a3c2c50d0f09 0xacc222489d8a26 0x227e03e8208888b) (w 0x83a450c5170a09 0x1f41bc88a38846 0x229e0b7846e914b 0x13442248433082d)) (q (w 0xa1614280069153 0x22ae1aa834f04d9 0x22b60a283f508e5 0x22be0ea824f0986) (w 0x21c242bc34d10ad 0x484222487185ce 0x81a458c47308da 0xb2459c19b034a)))) (q (q (q (w 0x5ec37c48b5800e 0x134c1be836a916f 0x22ee34585049173 0x15b245ec015058d) (w 0x174a45fc3510096 0xcfc1d648c18a0e 0x23161be83ac9187 0x13a2463c16d04b5)) (q (w 0xe1c1d648c986fa 0x23361be85d29197 0x97a467c22904ad 0x135428245378a6e) (w 0x234e34c85cc91a3 0x173434583f707b9 0x123c21888c887bb 0x172246ac5d309a6))) (q (q (w 0x134c28243dd87ba 0x174c1be83aa91af 0x1734345879891b3 0x1dc416588d891b7) (w 0x236625082770586 0x236a46ec1cf0985 0x174446c85c3107a 0x9dc16182cb0942)) (q (w 0x172421884ab1112 0xc641db48d98b82 0x1ec1bc48db862a 0x8f428248d991b2) (w 0x234e46985c891bf 0x23542e183b505c2 0x123c2e084a10ba2 0x170a46ac319062a))))) (q (q (q (q (w 0xc6446a8771076e 0x235625084ab062a 0xec470c037012d 0x107446a848d11c7) (w 0x1ac0fd48d591b2 0xb2c22e48e58436 0x236414e88d491cf 0x236616583aa91ab)) (q (w 0x1ef2474c1bd097d 0x6f412d48eb8672 0x23be07a825a91db 0x16e2478c16f08e6) (w 0x23742b648df91be 0x235625488d491bb 0x224e46a88c11125 0xb0a46ac0150a9d))) (q (q (w 0xaa425588f384ee 0x171c449826d055e 0xe841b348938952 0x23de03e85b891eb) (w 0xd9a47cc48f0d31 0x1dc41d648fb852a 0x14ce299825e91fb 0x23fe15482af11e5)) (q (w 0xa54269837d11e9 0x111c08d842f0ba6 0x239c1da48f58b8e 0xc3c2e088f50b86) (w 0x23fc1368301061a 0x171c2e6868b07ee 0x224c24482f70862 0x230425584a90b92)))) (q (q (q (w 0x9b21dac4a10ba2 0x224c1da843f060a 0x8f447b43058b8e 0x224e14c88f2876b) (w 0x2112473c26d0e1e 0x14d412f48458536 0x236646c88f28a6b 0x143c25e48f58532)) (q (w 0x2c446a48f787ee 0x23fe036858a91ab 0x1b7e18f80a90dbe 0x16ea480c5110755) (w 0x1ac1b54903849e 0x134c45d490589c2 0x24261708850920f 0xbd2485c23d0b71))) (q (q (w 0xbd647982c9002a 0x1b02486c0a70759 0xe2c2e1490f80fa 0x16fc44483a30d42) (w 0x240646689009223 0x11bc489c169018d 0x1cd446f4915914e 0x237e26983390ada)) (q (w 0x1e404b804d11b9 0xee418983ba91bb 0x8f446e85b8922f 0x12842e884ad0b6e) (w 0x16dc26988df0a0a 0x174c25585bf095a 0x17442e683f70d16 0x1a8246ec5c90942))))))) (q (q (q (q (q (q (w 0x242446e48df8716 0xc142e388df0b82 0x62c24648dd8942 0x83c03488b89213) (w 0x9bc17a82950846 0x24241de848b07ba 0x12b42db823d0b72 0x12ac25085d104ce)) (q (w 0x174c48388dd0b86 0xf76114820885eb 0x3d412a490780de 0x1dc416589009213) (w 0x12ac2e888dd0b86 0x171c18284a110a2 0xdec46c42f585ea 0x170c3b886a1053a))) (q (q (w 0x170425584a111ba 0x12ac47342f585ea 0x23762e382f511b3 0x23ca466c8cd11e9) (w 0x170414d8373055a 0x23742e18771119a 0x12ac2e382f504da 0x244447342f58942)) (q (w 0x239a466c5c7009e 0x233417a85c711b6 0x24543f548db8956 0x126425e84c107ea) (w 0x173442882a504da 0x236c2e1877111f2 0xbd42478483084a 0x12b42e483050b8e)))) (q (q (q (w 0x12ac46684a10ba2 0xbd625085d11182 0xbd2241c40308d9 0x243c2dd42f58952) (w 0x12661da85b703ba 0x1a2246dc1c7049d 0x1272344c2cb05c6 0xf6424d449d87b2)) (q (w 0x6861ec81a08937 0x1042207c3d5081d 0xf5c223441187aa 0x104e1ea8412888f) (w 0x127a418c2431061 0x9041da449f8632 0x10061e68400876b 0xf0221ec3cf0879))) (q (q (w 0x76c39640b7816e 0xd0e28883428783 0x1aca396c3a11171 0x8dc36246b38a2a) (w 0x1cc60ed87308d8b 0xc8245cc5150735 0x13543c44321847a 0x226626988988f13)) (q (w 0x5fa46ec395076d 0x8f40d8417f87a2 0x2ce05980fa87a3 0xeb207dc4d306cd) (w 0xe8446243678a32 0x1d561308754918b 0x2473c50d0eb9 0x148c05c40018a3e))))) (q (q (q (q (w 0x2e629380b88a3f 0x14ea12fc53104bd 0x152412f45238a8e 0x149e2a2853284bf) (w 0x14d2000c5390001 0x14bc29645318a72 0xf2c12e80b68a5b 0x9761e983c8816f)) (q (w 0x1b121e4c3d9093d 0x8fc3c443cb8a1a 0x2d605a817e893f 0x23120bfc44d0d8d) (w 0x9a43aa452f8a16 0x14d61d2889a8a67 0x9b4187830d076d 0x236229cc2f50b8e))) (q (q (w 0x12a42e3853904ce 0x117421985d28a73 0x14e42e5844f07ee 0x14e417085cc8a73) (w 0x104c23945398596 0x1ea409080bb0a77 0x16da2a3c8510a8b 0x152611e85bb03ba)) (q (w 0x1be2362c44f0a09 0xfec37c427b84f6 0xf43e343f987f2 0x1ba610a86e88d8f) (w 0x23ca3aac04b064d 0x1bc0454789852e 0x14e42e4489b8452 0x9b448b84a10ba2)))) (q (q (q (w 0x12842e888c10b8e 0xab415388f28a73 0xee2460c4ab0a72 0x14e629c88c105aa) (w 0x1412460c0690131 0xa7c16148d98ede 0x11cc09087a891eb 0x75412548f988da)) (q (w 0x243e10f85209203 0x432488c39708f1 0x2456104820f044e 0x11c248cc2210499) (w 0x784489491b8fbe 0x171c12b825903ca 0x247e20188b0923b 0x14e2490c4d111b1))) (q (q (w 0xb841dc45398952 0x16ec3b084ec9247 0xaf4460836a924b 0x249e2e08425052a) (w 0x249c466805710bd 0xc3c37f84250576 0x117421985cb0f6e 0x170426c82cb0d16)) (q (w 0xdec29c85cf0716 0x171c13685d30b9a 0x1a2c2e683f70d12 0xaee2e882e10b92) (w 0xaec2e3891704d9 0x5dc39a81f28577 0x9642dc80ed05c6 0x1ccc108821b04ae)))))) (q (q (q (q (q (w 0xaec258858b06f6 0xe542e885d30922 0x14e42e785c704da 0x13641ca837b124a) (w 0x1744248838b0b82 0x9b42e985390b9e 0x171c13689170b8e 0x6f43c5856c8d13)) (q (w 0x13640f78257123a 0x1a6c3c241ef8922 0x7bc2dd87eb014a 0x153c25784b10b7e) (w 0x17042c5837b05e6 0x6f412b41ef8ba6 0x1a240f7891690bf 0xe2c1ca85d10576))) (q (q (w 0x14e42e785c704da 0x25c01b891483df 0x249c034806b0b72 0xbec26c86ff06d2) (w 0x173c2e084a50b7e 0x236421889268577 0x16ec3b0869b09de 0x13642c585d30576)) (q (w 0xdec25385cf0b82 0xe2c1ca87b7122e 0x7bc29c85c704da 0x222215dc1ef0946) (w 0x9b41c582bb094a 0x31a0f7c1ef0b8e 0x171c15dc1e303ce 0x1d8617089168d13)))) (q (q (q (w 0x7be2e3826d03de 0x1522466c14511d9 0xda22a4c5b90d82 0x884276492580d6) (w 0x249e24884d90702 0x854494c06f0b71 0x24b608d84469257 0xeda497c425085e)) (q (w 0x124446941ef83de 0x24ce26c85049263 0x1ef42db84b111a5 0xccc2e885d30922) (w 0x9b40f7834f0ada 0x234e29c85cf0b8e 0x1b2249ac3810ba5 0x12442e9493783aa))) (q (q (w 0x171c3b0826c9273 0x24c42e9476191a6 0x24ee14e837691a7 0x105a49ec49111ed) (w 0x10cc2754417877e 0x1c361c0870c927f 0x1be24a0c06906d9 0x96a37cc43b0872)) (q (w 0x21ae0de84b910d6 0x96c12b811d02ed 0x12f443584c29287 0x5a4113825890d7) (w 0x1d841a681ee928b 0x174a0f7c5c704da 0xa744974761899e 0x251e220846e925f))))) (q (q (q (q (w 0x95a446c2211119 0x3bc0bb494983b6 0x76c12b825b023a 0x171c063494b8e3a) (w 0x253e0548366929b 0x13a2200c0e50801 0x38c25f49518922 0x16ea4a9c3ff08c6)) (q (w 0x10f236fc6df123a 0x4562748733022a 0x45221ec4af10a1 0x96208ac5270a86) (w 0x7844a6452782e6 0x11c4144846e8a87 0x255e1e1842492ab 0x171c136830105e9))) (q (q (w 0x12f420084c092b3 0x109212fc25f0a82 0x1722200c43f0536 0x1b7c1d745418952) (w 0x257624887a092b7 0x1024afc4a90b9d 0x20e442249618086 0xee2422c38d0536)) (q (w 0xfc363496390e2 0x109408384468d8f 0x41c1054965885e 0xd041db4967844e) (w 0x101447c496992c6 0x6f4261496b84c2 0xe4c1c8826c92db 0x25be0b9825a8723)))) (q (q (q (w 0x16ec2a7856d03d2 0x25c605480a70146 0x109421782b31259 0x25ce21f8424925b) (w 0x9b24bac40904d9 0x96a4bbc35906a2 0xab4342497983d2 0x10fc23646858626)) (q (w 0x25f6076894c92f7 0x127203ac07506e9 0x2c41d7497f834a 0x45c0ba49818b76) (w 0x98c13381ee9307 0x261e1658472930b 0x25aa4bdc87112f5 0xab41364989850e))) (q (q (w 0x13a416588229317 0x26361be84d30756 0x11b4239844112f9 0x263e113825492fb) (w 0x20ea4c8c0150131 0x10fc1364993925a 0xd641a8846d132b 0x2b4169856d0b9a)) (q (w 0x15c04d49978b8e 0x153c4cdc0151333 0x1c44c8499d815a 0x28c056858b0a9e) (w 0xc9617d8324933f 0x16ec00a892b0131 0x265c12b858b0a9e 0xeb41d5821112e2))))))))) (q (q (q (q (q (q (q (q (w 0xccc236843109de 0x9b445f83269257 0x172c495828705ae 0xbec3ae844f0d16) (w 0x172426783330b8e 0x1e2413648bf8b7e 0x15b4165835906a2 0x171c1d6899f0756)) (q (w 0xa0447943518666 0xc3435043598586 0x22fc1a885c09257 0x129426384cb0b6e) (w 0x170c2e984a3094e 0xa5c41d43518b9e 0x265e08d810a917f 0xc4618c83110d41))) (q (q (w 0xeba3aac3370ea9 0x264a4d0c2d3014e 0x1a2c49949a3853a 0x66c0d28208934b) (w 0x5bc266894d00f2 0x123c266419b8d12 0x16ec12784e9037a 0x1b3408581450336)) (q (w 0x98c20484310882 0x23cc212842f0586 0x171c40388fb0b8e 0x16fc4d282fb09b2) (w 0x269e2e984a3094a 0x1104366819b0215 0x10bc16182630812 0x23ec2e388f3084a)))) (q (q (q (w 0x12942e388070946 0x23543c0856c8337 0x269c0cd85bb015e 0xbec26c84a3134a) (w 0x120cdc4a50b7e 0x7a4033825b01de 0x2b42c5856d008e 0x26042a783af12e2)) (q (w 0xb5c16e854f04da 0x66c16589a505ca 0x24ca0cdc5c70946 0x17240cd85cb089e) (w 0x1274266419b8946 0x24bc1cf822b12fa 0x1fc1bc803f0412 0x98c141883b0216))) (q (q (w 0x46c47982c304c2 0xe7e14e842f084a 0x235416f82770591 0x15b44bc85bb0d06) (w 0xeac1d78145066e 0xb2c25285bf08c2 0x10c4251868b0b9a 0x171c403829d084a)) (q (w 0x1b361c8837685bf 0xc4426686891301 0xb74232854f04da 0xb2c15782df05ca) (w 0x1094217811b073e 0x201c25284a3053a 0xd440cd85c10b8e 0x17220cdc5c30b9e))))) (q (q (q (q (w 0x172c26b82df8d8a 0x66e251819b0b9e 0xc4624886b11319 0x25421a8c3131255) (w 0xa644b9439f899e 0x46c383810a8d63 0x1c1e14e8425085e 0x20e614e88390d41)) (q (w 0x174a47dc4910e65 0x234c38385c10622 0x24ae2e383c7095e 0x1742430c8610ba5) (w 0x170c2e7819b1256 0x6540e686f89257 0x124427684e9097e 0x16ac2de85c50ba6))) (q (q (w 0xcec19e84b30b6e 0x12bc2e485cd07ee 0x136438385c092a3 0x1c1e2e383c712a2) (w 0x45410882a312b5 0x16f42e284ed09d2 0x17442e9849108aa 0x15b419d833d082a)) (q (w 0x17444958707067e 0x1d842e185cf0336 0x1e9c2e941158b9e 0x26742b686df0422) (w 0xa8e25788d3075a 0x3361fd80cd07bd 0x11f421b8435116d 0x174c26b849109d2)))) (q (q (q (w 0xa8c19e833b019a 0x17241df84d7089e 0x16ac25985b7095e 0x4542e585c50b7a) (w 0x173c0cd85d10b86 0xeac22b84e8819b 0x14142e981158922 0x1dc42e785d10b9a)) (q (w 0xa8e2e1819b019a 0xb2c1fa886108d9 0xa8c49c83ab097a 0x3343b885cf0ba2) (w 0x173c3b085c30336 0x66e14a82c4819b 0x212a151c1dd04ad 0x1f440143fb854e))) (q (q (w 0xa7445d84d50b72 0x24842e544358b82 0x115e14c8692886f 0x15b22d5c2a908d9) (w 0xb0a349c0ad009a 0xb5c3f846df8532 0xb7420488f88e0f 0x984449476184da)) (q (w 0x170414a80fa8f4f 0x1fc614f86fc81f7 0x1b162e584d10d89 0x95a2a2c2a90a89) (w 0x16ac47c4803834a 0x15162a288509097 0x101c453486191e6 0x22de0c5820e9127)))))) (q (q (q (q (q (w 0x5140de825b0fd5 0x1fae219845f0986 0x1fac2e588d70869 0x17242e6868b07ee) (w 0x10944ac80fa886b 0xc1417b84890d62 0xb2c43040fb85ea 0x10d42e380fb0756)) (q (w 0x12843b885d10ba6 0x3ee25684a90956 0x33425584a111f9 0x1a4c04b43058b86) (w 0x16ec4aa81730a9e 0x29c47f448991aa 0x255424481730a9e 0x2472244c8d50b76))) (q (q (w 0x29c2b6858b045e 0x253400a854f015a 0x16ec47884890882 0xc1435782dd11aa) (w 0x17442e9843501f6 0x12a425584a10ee2 0xc162e180cd095a 0x130c2dd846711d9)) (q (w 0xeb416388d50912 0xc1447c83f50506 0x10d407d826105ba 0x1dc425484ad0ba6) (w 0x12842e885c30956 0x59c2a140cd819a 0xc1600e800481f7 0x17041bd883911b1)))) (q (q (q (w 0x133c2e180cd06fa 0x20e221ac5d30b9e 0x150e066848986f6 0x3341be84890b81) (w 0x124425e46938b86 0x133c25782de8fd7 0x21862df85cb0ba6 0xec425e827d04bd)) (q (w 0xc0e181837484bf 0x11541ed849104bd 0x170c0668383070a 0x128c2e885c50b7a) (w 0xb7c2e784350ba6 0x174c34985cb099e 0x128c16f425f8b9e 0x218418f825f0ee2))) (q (q (w 0x133c2e186930b96 0x1d212fc5d30b9e 0x12a412f40758612 0x17242a186c484bf) (w 0x174c1be85c104be 0x10212fc0cd0b86 0x39c06d404180da 0x10d625385b685bf)) (q (w 0x267c2b680710e05 0x162c1be85c104be 0x170c06685d3070e 0x97e17d8326819b) (w 0x16fa07dc0fb0ad9 0x1b404a4543864a 0x16f614088bc812b 0x1c3c1dd891103de))))) (q (q (q (q (w 0x171606685c7130a 0x3344c2870f0771 0x12443de45cb8b8e 0x174436485cc8d27) (w 0x253411780868d8b 0x1b404b802f11e2 0x51400689030f7b 0x1b1423684730882)) (q (w 0x1a4c2e784a90b92 0x1b43e685b7039e 0xa3419985d30b8a 0x215c455856d0ba2) (w 0xeec140838f11ea 0x1c3c2e5839703de 0x21862e380cd130a 0x11b4220800d0f79))) (q (q (w 0x173c25485c90d8a 0x1f342db81cf0d26 0x218405585bb00da 0xa042e8856d11ea) (w 0xccc42b88ab051a 0x171c4c2870f0776 0x7bc2e2854f0ba6 0x3342e5838f072e)) (q (w 0x174442889308b8b 0x2614387834704ea 0x150c19985c7019a 0x98429982b304de) (w 0xeec1dc8333073a 0x171c06689850e1e 0x150e2e285d30b82 0xa04161829d11b1)))) (q (q (q (w 0x2614387838d03de 0x150c26785c7019a 0x261438783b90ba6 0x23e22e5c5c7019a) (w 0x7bc1468281112a 0x1a4e2e389850e1e 0x1a4c362c38d117d 0xeec2a180cd0b96)) (q (w 0x171c06689850e1e 0x1c3c1ce83b88a87 0x9842e285c7130a 0x3342a185cf0a72) (w 0xb0c14e84368b8b 0x261438782810d26 0x14e413085d30b8e 0x171406685430b9e))) (q (q (w 0x171c4c2870f0776 0xe3441d40cd819a 0x150e14088f4886f 0x16e22e2c50b0ba5) (w 0xacc23645cb844a 0x1240d6469384da 0x17162e280cc8f7b 0xacc430c48306b1)) (q (w 0xd1c1dc88bb854e 0x141c2e885c710ae 0x33428485cd05c2 0xb841dd85c50b86) (w 0x3342e985090b9a 0x215a066c5c50b86 0x8f421a45c585aa 0x234e11284358b72))))))) (q (q (q (q (q (q (w 0x8a42c583871219 0x23560b6854f086a 0x253246cc0a70b15 0x13dc12d811d11aa) (w 0x33446983330ba6 0x23561c384ec91a7 0x234e2e188d304ad 0x9640b386b30a9d)) (q (w 0x1a240f482270ada 0x173406688d30a92 0x26a469c3330b86 0x23fe2db88fd80a2) (w 0x240e2c583870e65 0x16dc25886990b91 0x13dc11485b9047a 0x33427b84911206))) (q (q (w 0x1fbc2a749038422 0x16e4112894d02da 0x17242db83f7047a 0x240c2e784a9095a) (w 0x514066850109ee 0x95c199825b023a 0xf7a3f7c5d10b86 0x1fbc2e64903877a)) (q (w 0xdec02e808e8fdf 0xb4c35983ab0ada 0x25340b3811f0a9e 0x1ace27b877a80bb) (w 0x16dc11e89070b71 0x13dc02e81d7032e 0x33412c80ed0666 0x33427b84c280bb)))) (q (q (q (w 0x153a486c1bd0666 0xeb405380a301f6 0x3b402e858b070e 0xccc06684f704b2) (w 0x8f40ec85b680bb 0x8a411885b9129a 0x13dc47d40fb833a 0x248600a809a923b)) (q (w 0x173c48683f70a81 0x3ec2c58387123a 0x1fbc066805d0422 0x174c2e688d30ba2) (w 0x125437c405d8b86 0x23fc2b64541892e 0x253411e85ca8fdf 0x133425380f10b6e))) (q (q (w 0x172e12b825b023a 0x8f400a80a30fdd 0x89411785b90b16 0xb4c2a7816d129a) (w 0x47427b83ad0756 0x1fbe066825704b6 0x1c4469c7cd0b6d 0x162c11485b9047a)) (q (w 0x23fe1be83870b82 0x10d41d7822911b1 0x25340b6854f05a6 0x47427b85cb034a) (w 0x10d6066825704b6 0x26c077801d1285 0x15b402985cb80ca 0x10d42e88771067e))))) (q (q (q (q (w 0x96c12b88ff0fde 0xeb221ac5cd019a 0x10d42e9477189ee 0x162a02ec05d0b86) (w 0x16dc051823d1252 0x25340f081d70ada 0x153c00a81670132 0x3b41d683ab05a6)) (q (w 0x10d606684f704b2 0x15262a482270d11 0x544a681230051 0xb2c2a7856d03ca) (w 0xeb41d580a70146 0x9440ce80fb0b16 0x3ee06684f7086a 0x1a2424c811f0119))) (q (q (w 0x47c00d8176886b 0x3b40388293011a 0x23fc2e0858b04b2 0x3ec1bd837d070e) (w 0xeba046c5cd019a 0x15b42a782d3015a 0x13dc34481e902ce 0x1cd42dc40fb819a)) (q (w 0x15b40ed85b7047a 0x162a24cc5d1067e 0xdf41c385c1086a 0x152412c80fb06f6) (w 0x1734066808d0932 0x1762e185d300ba 0xd9a046c37d0bd9 0x3e409840fb86fa)))) (q (q (q (w 0xd9e1c38366886b 0x17aa24cc44d0dcd 0x14c2b747ef83aa 0x23fe084820e91b3) (w 0x2362486c33f0a5d 0xe9c2f58721067e 0xff41ff86f891b3 0x210622488409253)) (q (w 0x15c2b783370bb5 0x55c126492b809a 0x24e626a85d49263 0x9324a8c4d10f89) (w 0x8741254959829a 0x52428f495b83a2 0xe541364147828e 0xdfc4a74149872e))) (q (q (w 0x25ce2f080c692e3 0xb7a4bec499058d 0x179c23981398272 0x179412e844907e6) (w 0x178c22986e685bf 0x11b409c841d07e6 0x179a4c0c2c308e6 0x178a4c0c9810932)) (q (w 0x112422785e71312 0xa1c35289810bca 0x1784131828d0502 0x178c25482de9303) (w 0xb7e16385e5089e 0xccc25e84910bd9 0x100c2f583f509e6 0x179c22785e305be)))))) (q (q (q (q (q (w 0x12a42f485e50892 0xb7e2f2844f0bc6 0x15424c6c4c708d9 0xb1c1d680ad002a) (w 0x25dc2ef856f06fa 0x17b44c6843f10ae 0x13fc27983330bc2 0x13cc464498d85be)) (q (w 0x177a464c49109f2 0x17b418988c90772 0x1784218843f04da 0x23262f482df1302) (w 0x17a427983330fd5 0x17ac464846d07ea 0x1772464c5ed131a 0x232616f88c9112a))) (q (q (w 0x58423980eb0279 0x1084246818712e6 0x12844288441083a 0xa641368315061a) (w 0x23244c085e10586 0x178c22985b705be 0x17720c3c8c90952 0x179a046c351011a)) (q (w 0x175a0c3c18712fa 0x13fc27981650d4e 0x3ac20942df8596 0x108423784c707d6) (w 0x1de416f8141027e 0xb842ef8333002e 0x26040c382e50aa2 0x17b418885ea85bf)))) (q (q (q (w 0x17a427f84f30946 0x16dc22985e30952 0xb842ef833305be 0xb5c13683510bba) (w 0xb7e2f08981030e 0x13cc199808d0755 0x1a940c382cb09fe 0x178416f85e70932)) (q (w 0x26417d8940811b 0x2342ef88530bb6 0xa5425485dd0bd2 0x1a94164826706a2) (w 0x179c22584990bc6 0x13fc27c85e105be 0xb7e22685b6811b 0x16dc1b1829f0ef1))) (q (q (w 0x11242f382d708a2 0xc460c3808d0bca 0xc5603d804d0139 0x12bc18a84a306c1) (w 0x113c2f184510dce 0x61c22485e705c2 0x179418885dd1302 0xc942f4408d811a)) (q (w 0xc4619285dc830f 0x13fc19984a9030d 0xccc192418784de 0x176c27f808d04de) (w 0x10fc4038850862b 0x112c2f386b105ae 0x1092192c5e10bc6 0x20ec18843eb87da))))) (q (q (q (q (w 0x128c1dc835a8623 0xa6413383eb0566 0x2344c0832504ea 0x255c18885e887d7) (w 0x176c1f58685055e 0x178414c832504ea 0x9bc4c084ff0666 0xc542ee4311811a)) (q (w 0x2604188826d06a2 0x23419585e90bc2 0x9dc195808c8623 0x2344c083110952) (w 0xc5621b826c8623 0xc34192c07b06e9 0x1784136831307d7 0xa5c18a44379302))) (q (q (w 0x178421b831584ce 0xc4c42144379302 0xa5c1f5826c8933 0xfae41d85e11302) (w 0xc4c342891f06b5 0x26042f0843707d6 0x178c13a84490bce 0x23418885e5089e)) (q (w 0x9d40c385da86b7 0xc442f2844f0bc6 0x2361ad85dd011a 0x61e1a6897b10ad) (w 0xb1a188c06f0131 0x12404b435b802e 0x10de03e86e287d7 0x1a9e1e2848d0969)))) (q (q (q (w 0x26a421c2a5053d 0x98c1b048c9802e 0xb8c1dc435d86ba 0x247e0f2825a86c3) (w 0x78412b494182da 0x8224c0c22f12fb 0xa9c42c498d8316 0x22aa42cc2c5058e)) (q (w 0x12bc390499d9222 0x8bc12b47218946 0x8c41178972933f 0x23cc2528412934b) (w 0x22d24d3c3e90506 0xa4601680f70522 0x4f2075c0eb01bd 0x8944b949a981ae))) (q (q (w 0x48c00649ab844e 0x17a2044c0890116 0x1ac24f49ad8952 0x7840f28972893f) (w 0x26c60648132935f 0x21024d9c2dd0585 0x3e420d49b5829e 0x26de0cc82348837)) (q (w 0xc3c4c549b9823a 0x43a187c37906ee 0x1f5c40b80df0176 0x210e42182c69317) (w 0x6c24ddc4910685 0x13d446d49bd8192 0xb942ac49bf8a06 0x27060a6814b0c82)))))))) (q (q (q (q (q (q (q (w 0x109234ac0ab0d29 0x93a4cbc42f132e 0x53c2a949c38e3e 0xf7e1fa83de938b) (w 0x7e24e3c1450dd1 0x10d421549c981fe 0x272e19c88f6886b 0x9da4e6c0d10c95)) (q (w 0x2ac4df49cf85ba 0xeec1ca870e937f 0xd5c4e9c3b713a3 0x1c3c1dd49d5809e) (w 0x1340278063008e 0x1c3c1cb83b8808f 0x13c023834f1156 0x165c0528918808f))) (q (q (w 0x26fc2bb8647008e 0xe9438a850309ea 0x26fe00a87809233 0x26fc445804b0f9d) (w 0x1f3e1d289190ab2 0xac16380f70509 0x223c00a89bf08e6 0x52c0a689c10ab2)) (q (w 0xae1d287cf028a 0x3de1dd891710b1 0xa1600a82e306c2 0x1a342ac47cf809e) (w 0x72427a87150f9e 0x34444384a30c8a 0xae28183a50056 0x2ac2cb80470aed)))) (q (q (q (w 0x1f3c2ac802b014a 0x111a015c3a50e2a 0x42c21389970532 0x201c3f986449233) (w 0x3fc31f8919077a 0x191c093817d103e 0x221c0e7887a8fe7 0x190c25084a90c8a)) (q (w 0x31c0b7888f0fe6 0x5141d287150022 0x267c44586af1106 0x47438a80470452) (w 0xac305825704b6 0x1c12023c3a50e26 0x8cc02f8063017a 0x13404b80790062))) (q (q (w 0x96c08e87150f9e 0x218443a47f384ae 0x245c1ce82a70566 0x5dc17083bb0772) (w 0x1f3c0278233017a 0x31a40fc11d0e2a 0x49c40f48618e2a 0x12a43bd8642903f)) (q (w 0x73c43dc837110e 0xd6248cc3a509ea 0x171442b83b9054e 0xccc48c86450946) (w 0x27061d28715009e 0x133432283391231 0xeec1db870f0632 0x3c40b7888f1382))))) (q (q (q (q (w 0x207c11288610c8e 0x47402387f31116 0xac305825704b6 0xe9438a804f0e26) (w 0xec4d881ba8057 0x140c00887cd00aa 0x52c3e5404789fe 0x15404d8047028a)) (q (w 0x1c543e785590056 0x1b2c447402b874a 0x96409287650c8e 0x11e32288870e2a) (w 0x11c0b48837111d 0x75c44588610672 0x221c0de81db03b2 0xe9401584a70c8a))) (q (q (w 0xbfc0528716808f 0x156401581bd008e 0x165c03c8883002a 0x15404b809b00da) (w 0x223a023c4b1074a 0x1c5e16582e1136a 0x156402784f50772 0x190a3e5c7150f9e)) (q (w 0x20dc44384a912ba 0x269a27dc4fb09ea 0x3d41368753054e 0x13ec44788b1051a) (w 0x132c34283130c8a 0x1c540de804f0666 0x18fc32387cb06f6 0x13ec38b83ba89f7)))) (q (q (q (w 0x13c27a863f0c8e 0x13ee38a87cf0ab2 0x5ec25f892908c1 0x12a4321851b0922) (w 0x13fc27a8877110e 0xe9430f85b10c72 0x344409809a82f7 0x128c4968887057a)) (q (w 0x53c0bd8645100e 0xb84387888f0616 0x156402785030596 0xe9432387150f9e) (w 0xe9427a887a8a37 0x1c5e27a877a8c73 0x190c254880f110d 0xe9427f85030e2e))) (q (q (w 0x1db44ca47178666 0x1c5c0a287cb88e2 0x19140088639111e 0x245c19984cb10b2) (w 0x6f4027851b0776 0x146e1d286470e2a 0x223c185814f02f5 0xb2c170870f0c8a)) (q (w 0x146c1db83b90996 0x1c4c0de804f0c8e 0xe9438a87cf0ab2 0xac1d2804709f6) (w 0x11e2e283b88057 0x13ee027817b876e 0x9da141c28304ed 0x1c04357451b8502)))))) (q (q (q (q (q (w 0x11b2015c02b074a 0xaa421746398812 0x1cfc2eb4701884e 0x27342ef469b8d36) (w 0x1cfe03780968e2f 0x19ea3f9c441084d 0x58c30b48138a2e 0x1cd42fd481f8aca)) (q (w 0x8f42ee4861818e 0x90448548778bea 0xf0411f85b690f7 0x1c32441c1db10f6) (w 0x12a42f488878922 0x17b409e84f701be 0x7a41e085eb0b1a 0x76c0f281190462))) (q (q (w 0xf0612c82271106 0x37c25488fb0c05 0x18142c78381027a 0x21dc1e0823d0c0e) (w 0x8c408c88830646 0x7a40ed84f7044e 0xf0612c821103ca 0xf044b9823d10c1)) (q (w 0xf060f281e103b6 0x26ac11382411299 0x26bc0ac85b690c3 0x21de0ed823d047e) (w 0x1e404981370f19 0x21dc3988251009a 0x45c3c640938782 0x26ba485c94d1107)))) (q (q (q (w 0x24c48582411106 0xf0412888770e62 0x24e0f281e103b6 0x11fa1e0c1030f19) (w 0xe044a8447f85f6 0x6cc10347318442 0x242e30780c690ef 0x1cde2eb823d0e6d)) (q (w 0x1cda48cc0df0279 0x1e410447378126 0x269e0288096932b 0x221c30b49b18e6e) (w 0x17bc2c8860b095a 0x26c403c806d00f6 0x1cdc0ef861909ee 0xbec23d41df8126))) (q (q (w 0x26c607480de8e6f 0x17ba4dac3350c11 0x49410346b58d6a 0x41c40481b3084e) (w 0x27061c0891c8367 0x81a4e6c3f71205 0x77c30d49d7833a 0x65c4eb40938126)) (q (w 0x8dc03c85d483bf 0x275e38180930472 0x27661be837f0b51 0x1d9247ec8fd13ad) (w 0x23f24ebc0c30882 0x1e436048fd802e 0x24e47e80930e06 0x1e447ec5fb018d))))) (q (q (q (q (w 0x162c051856c93b7 0x140c27e836893bb 0x1ad636086b486d3 0x175a360c87108e5) (w 0x1ae635c85ef047a 0x8f411f86e71331 0x26c409e49df8966 0x180c3bd86069363)) (q (w 0xcfc0de84f70956 0x277c2b884a50c0a 0x12ac30149e18126 0x18140de84c10922) (w 0x181c27b84a513be 0x12bc2fe49e393be 0x9640a2846307ee 0x279628084f7033a))) (q (q (w 0x96411980850f3d 0xb2c4f281f102ba 0x24c0f983b70776 0x175443d84a50c0a) (w 0x2164ef84b30d72 0x8cc4f2c06d0f3d 0x7cc0f8815d04b2 0x175443d8093094a)) (q (w 0x279e25986b913be 0x9640b280850c01 0x175443d89e7033a 0x12cc35c89e30666) (w 0x2164ef89e10bee 0xe5c1dc82b1011d 0x1e7e03c879e90f7 0x7744b982410d11)))) (q (q (q (w 0x1772344c1e703c6 0x177a4efc5c10482 0x191a4f0c5c30482 0x278e4ec8597070e) (w 0x12442b249e7875a 0x13dc26049e98ad2 0x1ace19f86b293d7 0x174c2e889c10b9d)) (q (w 0x21cc1ce49ed8b16 0x1e7c04249ef876e 0x17b44e085e8810b 0x27b4120858d0bd6) (w 0x27c64ee83ac9383 0x27ce2ed82410b7d 0x1f021b4c2fb06d1 0x140c3b849f5806a))) (q (q (w 0x229c36485e68ee3 0x1234254841f0bc6 0x130424788b7122a 0x8440de84f71382) (w 0x26ac07a8229006e 0x1a242f583390072 0x1e404b89f5044e 0x27cc049856f0d36)) (q (w 0x12342f449c1810a 0xdec1e48423123a 0x1fb41bc820f122a 0xe42f589c113be) (w 0x89c01b85ed0d12 0x1e404b89f50422 0xcdc4f844238d36 0x24c2b6850309ee))))))) (q (q (q (q (q (w 0x904037808513e6 0xe7443f46898846 0xed4037853904c2 0x108c12084f7130a) (w 0x14e41b485ce8a73 0x904034808513e6 0x278421183b513be 0x277c2c589350d12)) (q (w 0x108c12083b500de 0xe7443f805c86d3 0x107c1308263114e 0x123c48a848d05ea) (w 0x3d44f684c1116e 0x17444a680390672 0x8a41138225006e 0x25c4fa82110a92))) (q (q (w 0x6f434d850309ee 0x9042b6808513e6 0xd8c1b480930846 0x247424685ce85eb) (w 0x1fb4452837b0792 0x17442e98039122a 0x27d41088549006e 0xda417a85c1012e)) (q (w 0xbd634d84230482 0xdc1bc829d1229 0xda634d80970072 0xfdc28084f708c5) (w 0x177c13189ee876b 0xb2c16988f306b2 0x12842f185eb076a 0xabc3d343b58952)))) (q (q (q (w 0x108e3db8965084a 0x108c25188fb0bd5 0xe042f383b50bd2 0x26ac2c6855102de) (w 0x1cac0a2821109ee 0xfb449643b5844a 0x27bc16183b906b2 0x5bc02e89850e1e)) (q (w 0xed412085c7129a 0x277c28184f7002a 0x96c11282270f3e 0x21821dac69b05ea) (w 0xed2211c69b044a 0x245401b869b120e 0xdc1b4869b0f82 0x24ac3b843b5812e))) (q (q (w 0x27c1b489df0702 0xe7229cc04d0ade 0x1c441dd82a70626 0x163429c85508a93) (w 0x15244f0805d0482 0x1cac0b7816d057a 0x2641da83690a06 0x108c34d82250452)) (q (w 0x95c17a869b04b6 0x1e404b82f50d36 0xda6112825685eb 0x2621dac0ef00bd) (w 0xad4006442380f2 0x95a045c0870116 0x1526112853983be 0xe72344c109085d))))) (q (q (q (q (w 0x1dda34dc26104c6 0x1a6c43f471193c6 0x1cae26583b68d37 0xbd617a80170845) (w 0x9b2211c1e704b5 0x1fca3b8c2e905de 0xa8413d4777820a 0x117408880e3032a)) (q (w 0x142422f84eb09d2 0x9ee226846281c7 0x1176131887112d5 0x2492231c40308dd) (w 0x229617d886189c2 0x236a240c2fb0901 0xbc413648b78a32 0x236e284870a85e3))) (q (q (w 0x3ee1d3804f01f5 0x117a48ac44d0a09 0xa741624925829e 0x195428886809257) (w 0x1bc4306474d8e9a 0x2bc45b46f19122 0x22de04980629123 0x12cc2e883390b7d)) (q (w 0x24d62db856d094e 0x259611f823d1192 0x25ae2b784b30ae9 0x26624e0c0551191) (w 0x277e4e085db002e 0x27862f583390add 0x277c4f0805512c9 0x24d611e823f126a)))) (q (q (q (w 0x129c4b2c6e70d5d 0x24d611e823f126a 0x277e06181250ec9 0x27b619a83390af1) (w 0x27b42c283370ca5 0x189419f857493e3 0x27e60ec825a93ef 0x182a399c37b0e65)) (q (w 0x27dc319470d8e1a 0xdfc43049f193e2 0x193419b857e90c3 0x160c19b865093f7) (w 0x4f406c876493fb 0x27fe05d8119024a 0x4740d180ef1299 0x22dc032825704b6))) (q (q (w 0xccc35a85b700a2 0x26d430c40658126 0x1ae430684a70966 0x23644008004936b) (w 0x68c0d288b700ce 0x24c19985df12e6 0x1443ac88b69003 0x5640b188010eb3)) (w 0x26d412b825b02ba 0x8dc0fa833300ca 0x24d4049823d047e 0xcb))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994135250550790),(1,954875282531164297),(21,119861129502807),(32,945853788819996820),(35,1121521666642116825),(39,1835103),(46,8855446067811665559598),(50,123151275515963),(58,133605428519069),(66,14429921343),(68,8117486213078185050256),(69,6936750477172697890960),(70,119309226336310),(72,117660026028118),(73,12416393279),(74,10537320590),(89,264949393987766175309473579014),(90,4538425995178212163624),(91,194620672491619),(92,14905419600110310195234),(102,95663820357678),(113,11419342045014585244566313304051625199407806750754),(117,128108541165735),(123,1026944424931360910),(125,4612122917624928018464),(128,1049409090042626104),(138,174245343525708220499559552772610842132568),(156,100067437764751),(163,117269494144196338226946082),(164,1026944424931295389),(189,136904500322524),(191,4169256927072885227558),(195,75264524660127665212891353),(201,8154037394664548139040),(205,13959807051),(208,136355885252793),(217,8670996638175283568813),(219,8053997654),(239,102816753819818),(247,8301953677456122576942),(249,1116994424628682904),(302,16242262243),(303,4243174525351855054870),(317,4722875446807511826479),(319,126458200146062),(321,128108541427911),(322,15302664337),(328,8597119583838369095820),(329,14698127502),(337,136902151209143),(349,1121521664494346412),(367,819750797277257782),(376,8892357580805304320145),(378,12550848575),(382,1058471271456235674),(383,12885680192),(385,120960977641626),(386,900817243528618121),(387,36574175471427834958241839),(391,8412701700842472407194),(392,12550643854),(394,1026944424797118664),(400,3173105723295177842710),(401,1794201),(402,14765744338),(407,120410080493719),(417,544999333096251417),(424,129207314882773),(428,1035947225669828810),(429,13960265903),(430,1117015867454570648),(432,15101296785),(435,37782510954694209209368605),(436,106115422945461),(456,1026942225773822109),(460,123160135155868),(461,38689795628729638756548625),(463,4722929499351238410332),(474,6789199049178161004692),(480,103366643802285),(482,15705358563),(483,15302680791),(484,136355885326525),(485,562985691509096496),(488,265742617940377622),(494,869297544366366874),(495,1049399193229869094),(501,1261591),(504,133056142303399),(508,20106703344301110340738612848971055138),(509,1026942225639629000),(512,1085496717980950733),(519,1117024664621465768),(520,1080992019110232232),(521,1117020816129196200),(523,36876480744838482845556810),(525,6309335972843526832202),(529,136902151110825),(538,584378730387581885042152300558),(539,14698373295),(542,74962293209725407650775240),(546,1067481769849888940),(547,131957301805228),(555,129206374768782),(558,8892384612849704247497),(561,1121528814205984944),(572,123709823754385),(575,4501528034769931788338),(576,4501523521824455581746),(577,1121528814205984976),(580,15772377181),(588,8412728729038447386824),(589,136355885498548),(590,134706416484532),(591,4612167953619255418909),(637,136904500281439),(653,126458401571015),(654,869293696008290350),(655,14315123789751604543522),(656,15089887040847405711394),(657,3187043),(658,963869287847886934),(659,132504104698001),(660,14765744270),(661,98967590600828),(662,3350845),(663,563003285842886688),(664,14942313105852063088706),(665,123709286883526),(666,4243165518152532975642),(667,15052993570294320398402),(668,869298094726357162),(669,74962293182692813763379368),(672,20771641895413477735266988153133924386),(673,8634058130525808853193),(674,614091105900292577526392905928),(675,614091105900292577526392914120),(676,106115422920874),(725,1085495067505434827),(734,119310971904145),(738,1121521666642092241),(741,594276507972513694028794110102),(796,1121528814205796553),(833,864786795631353905),(834,125359158403281),(835,13557637262),(836,1058470170803527855),(837,131956831797359),(838,38688024583651682209234961),(839,9150621011629736509529),(840,9150666047626010296409),(841,72846340947973834312122568),(842,4169392038360845066257),(843,1040432131049119914),(844,4722911482203815600216),(845,123709689503900),(846,8855473062466563088465),(847,544971292731129894),(848,129207382008018),(849,1026940026280878283),(850,1026940026280788110),(851,614092012594657280801826586802),(852,33249260347934903160397866),(853,38689795484596856347287584),(854,8855139778499468304443),(855,142),(856,132506923581645),(857,37783396492990287110930457),(858,105565599940671),(859,128657491705979),(860,105565600006207),(861,131956831281259),(862,8744333220418295857212),(863,33249407921889691860066318),(864,8892375604000980631728),(865,896295497529737232),(866,15101288653),(867,128657021952174),(868,4722911480553876947000),(869,4612231016111619637304),(870,8412701696994047139994),(871,914316493377454108),(872,132506990739681),(873,1026944424864342170),(874,7651115062),(875,123709018415257),(876,16175079640),(877,14429659278),(878,14429667481),(879,129206576586950),(880,84672663699510),(881,1433754),(882,1013428123927216264),(883,100065155137582),(884,4722929468561154244640),(885,132504104665257),(886,132506252411081),(887,119859250683962),(888,15033958529),(889,38690090632502035633012768),(890,119861129740383),(891,851282596235452572),(892,20771479616325677961960456857401491490),(893,1026944424931451089),(894,127008023118026),(895,131957301846209),(896,129207784546474),(897,1261721),(898,119308287082633),(899,132506453704913),(900,833200019615301654),(901,38690238422653799192395856),(902,4422040701261388174613406011580445),(903,125359426797777),(904,123159933321309),(905,981902378725531702),(906,125908712865887),(907,8486511180284925698087),(908,38690238463185095320100893),(909,4243030392569378160662),(910,106115154256008),(911,9150548936445525671993),(912,1040454671439437878),(913,3800308533151081553942),(914,11745312918),(915,8412584591307564245164),(916,64684652643872754857623598),(917,136904298954937),(918,563003285842771994),(919,11812593834),(920,38690238422652148850892829),(921,8154037410059187544124),(922,1532057),(923,4501528034770401583191),(924,14698373270),(925,1058448728581857422),(926,1058448728581857446),(927,12550643862),(928,1085473625686343855),(929,1094504467595583658),(930,1794198),(931,136352327803005),(932,36876480672772091640733722),(933,123709084893296),(934,16644833409),(935,132504104698029),(936,131951596937240),(937,8412728724089906725062),(938,3579091736498885025817),(939,118759605084296),(940,118759537975359),(941,85766269542459),(942,4722929496052367867966),(943,8929061886975671803965),(944,9187564044875716001996),(945,3948031106177258872846),(946,74962293209726508034556072),(947,131957099716711),(948,869297544702107818),(949,1117018616703426774),(950,132505715417264),(951,131957100232815),(952,1026944424327389329),(953,1053965465556877359),(954,1053965469784858720),(955,1085496717980590253),(956,13557612719),(957,4722929499351238246456),(958,3210012722792375828505),(959,1085495067169652879),(960,1253518),(961,175),(962,4611978786491785805853),(963,4746613722466715639444347703123994),(964,8486488679886492377288),(965,4722911482202070384665),(966,12617998506),(967,36876480528639309231087642),(968,8053899350),(969,522480785271021618),(970,8892384587557446713513),(971,37783433377478385054007338),(972,38690090848701209583083600),(973,11812593830),(974,8486484158686758821927),(975,1761467),(976,38690238463189494776291420),(977,4243030392569445408806),(978,4280162592940209168439),(979,1058472370632261837),(980,130307833036972),(981,1532054),(982,1286294),(983,851282596570955932),(984,1085496168627437740),(985,14429339750),(986,7651246166),(987,16242229475),(988,102816753819802),(989,1794263),(990,680077632351952946),(991,9187564044872226013353),(992,103366643630231),(993,9150639008432972570679),(994,38690238463187845106073660),(995,1053945129088696474),(996,117655596744790),(997,72846451628436077546176688),(998,1499290),(999,15302008927),(1000,1794231),(1001,6309335946452093329434),(1002,3210026236889792823321),(1003,1053944579131490446),(1004,1499278),(1005,1008927826727501980),(1006,806178421918326806),(1007,6530723898583773806624),(1008,1116976274834137143),(1009,36876480744837932821069866),(1010,599233709660632296195675996202),(1011,58337533813962576928014492),(1012,9150422825756194070571),(1013,4722929499351238377560),(1014,120960977617083),(1015,9150404751430072582169),(1016,8634116677871190278348),(1017,1085496717980573866),(1018,33249260347934903093248014),(1019,38690238463189494440665117),(1020,129207314866330),(1021,15772377275),(1022,15772377242),(1023,129207784661162),(1025,134703127920821),(1026,16710811702),(1027,16711975139),(1028,15302680759),(1029,11544125590),(1030,34156212967058508525740046),(1031,33249260347934903160397838),(1032,4243030392569445408790),(1033,131950053392449),(1034,103915594293390),(1035,1035927981598785678),(1036,65977879126102),(1037,1085497268072218825),(1038,806178421918326822),(1039,8929021365024385925136),(1040,120409074057386),(1041,132506722107501),(1042,117658147061855),(1043,136349844701274),(1044,125359426855128),(1045,132506252443864),(1046,129207314825370),(1047,8006823787225169404044),(1048,1080959577744744497),(1049,4722911475605000618009),(1050,1080943079768596527),(1051,4464621029226829250616),(1052,15772385499),(1053,14765744330),(1054,132506252296390),(1055,9150449786876590481433),(1056,4722929494952654798896),(1057,1053962173196845198),(1058,129207717552333),(1059,7084252354570109820987),(1060,4722911482203815600184),(1061,1085496168627699915),(1062,13960298671),(1063,123709555384531),(1064,74962293209726508034818248),(1065,1026944424662982860),(1066,132506990682288),(1067,1121521666642092236),(1068,8412710712440444813454),(1069,38690090848701209583083568),(1070,1026944424528707788),(1071,12953550905),(1072,3579091738697908314141),(1073,1026944424931451080),(1074,4722929499351238377528),(1075,508963938873507888),(1076,12953493680),(1077,477883545255005487320376475728),(1078,66801195268999683409158331),(1079,9150454358654328406168),(1080,1085492869623087313),(1081,15101264077),(1082,1117016417008984216),(1083,846779546699489450),(1084,4340792216068984735397028978540558),(1085,1013422628717961364),(1086,12953518253),(1087,15101296841),(1088,72544146228911994165379216),(1089,103366643818669),(1090,8043744272225300602907),(1091,38690238458685343916318749),(1092,981902378188660782),(1093,981902376712265752),(1094,37783101309055213106634781),(1095,1080983771698561119),(1096,3578961118363983937561),(1097,1085497268072095913),(1098,129207314809030),(1099,4612235518061576962110),(1100,563010433071145022),(1101,990898033444233364),(1102,4464404833902378024992),(1103,120409141239986),(1104,4501514521222471753790),(1105,8670992143371883397274),(1106,34760085716187645504610333),(1107,1085497268139204777),(1108,563012083009732682),(1109,1026944424662892697),(1110,132505110650929),(1111,4888575736226486026452122395213849),(1112,8892384613399460028624),(1113,134702725243050),(1114,62871522110316104501043340),(1116,4169401061505165950993),(1117,75264524597069023152832717),(1118,13960265873),(1119,14765744333),(1120,1163291),(1121,38690090776634818377809945),(1122,4722929486155488100384),(1123,106115221495953),(1124,1433750),(1125,38690238350587407785787421),(1126,12952477745),(1127,106115422945437),(1128,4722929493302514794555),(1129,95667846823982),(1130,38690238463189493702164509),(1131,4722929493302515032126),(1133,4612194985665601798224),(1134,123709555384477),(1135,1058469622188777682),(1136,1466522),(1137,179),(1138,37783433278372801751171101),(1139,4612203992863983804478),(1140,833236307928842344),(1141,4722911482202070376473),(1142,12953452601),(1143,128106058088617),(1144,132505111371945),(1145,1035945575999684808),(1146,1053962173532438726),(1147,544999334170386520),(1148,1085496168627699916),(1149,4722929499351238279228),(1150,837768498281513018),(1151,1058448728716075162),(1152,38690090632502035968426009),(1153,1022377595532795942),(1154,3468402267055859392541),(1155,106115422896285),(1156,1049444828667314345),(1157,864790096045736000),(1158,4612231007314720849945),(1159,1012672734756945604285477224482),(1160,123708816728209),(1161,8892357570357997478056),(1162,4722915984152900124719),(1163,15101239504),(1164,8486322025807343861928),(1165,596758433233332586776451547168),(1166,4612231017210392862780),(1167,106114684625049),(1168,1228945),(1169,16175079644),(1170,38689795687284131567624209),(1171,38690238458685343916367901),(1172,20771641885508748347590385332159676450),(1173,129207314808974),(1174,1080993118353596618),(1175,1080993118353580236),(1176,38689795484596856615600145),(1177,4722884457306241327166),(1178,83568856916027),(1179,38690090848697359949897753),(1180,837769594638655542),(1181,129207382007962),(1182,4612231017211802476632),(1183,38690238463189494776291388),(1184,106114214731921),(1185,8855306451275415355536),(1186,132504104689837),(1187,1085496718383251629),(1188,106115490046105),(1189,8855306450725659418768),(1190,810743601982406702),(1191,3579091739248066830365),(1192,4722929494952654897212),(1193,38690090862213657866666025),(1194,132506990485680),(1195,1094504467595583690),(1196,38689795484596856615723040),(1197,38690238458657854179418144),(1198,316950433490470860305430569052),(1199,127005270884398),(1200,7748434238013682426006),(1201,1085492869623152852),(1202,12214255662),(1203,1058452027854921882),(1204,1085492869623152855),(1205,83568655515672),(1206,833236307928744024),(1207,132504104665233),(1208,3579091738698311016477),(1209,819754099772031030),(1210,9187564044325960188108),(1211,1121521666105114777),(1212,136902151110809),(1213,72846451646456524242059469),(1214,106115490029721),(1215,134706416484541),(1216,106115020071065),(1217,7084346957107501006992),(1218,1013427025824710702),(1219,132506721845329),(1220,1085496168560664777),(1221,8634112156677162000526),(1222,133603280773274),(1223,869297544769175725),(1224,1261713),(1225,1080993118353580234),(1226,12617998514),(1227,1058470170803519662),(1228,1761422),(1229,1761425),(1230,8412728726835262857361),(1231,106115221594269),(1232,38689795628729639024959505),(1233,131957167767771),(1234,7121294492848293650486),(1235,12282183833),(1236,1040428282691272873),(1237,7121294495598012334134),(1238,127005807755318),(1239,7121276478450052571190),(1240,8486335539904828006570),(1241,132504708784326),(1243,864795044317855900),(1244,864795044317896860),(1245,4612231017210728341529),(1246,752135226322731030),(1247,1253521),(1248,1499311),(1249,41210408780411559450621062945066844192),(1250,6862837375892594237487),(1251,6530723931569323991072),(1252,36876185380734129878220847),(1253,4464634545523806363673),(1254,8375366807148838051878),(1255,1085493968396492999),(1256,1026944424931426461),(1257,125359426830493),(1258,1121521662078165087),(1259,74962293205222904917500072),(1260,85768417288283),(1261,810742502202236986),(1262,6420169582762187407393),(1263,74962293182682366792278184),(1264,9150404799260976144438),(1265,119857237205085),(1266,1761437),(1267,65892213129662372327915552),(1268,1089950282781990928),(1269,544999332492337208),(1270,1008889887535603799),(1271,1013429777423040668),(1272,1117015867252736089),(1273,963870387493060671),(1274,12617998487),(1275,8265105198913141022806),(1276,106115154444457),(1277,8634085116382599127127),(1278,8929233021562488823895),(1279,614091105678746976315996758189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58c400c28b0009 0x22de12d875702ba 0xeea35cc7590d71 0x1ae604986b9116e) (w 0x1c74136828b0775 0x171c2db898510e6 0xccc03286b90d6a 0x8f411f84f703ea)) (q (w 0x22ac3764065926a 0xa7c34346b984c2 0x7a412b468784c2 0x22de32c80c68eb3) (w 0x182246cc1e703c6 0x22ca49ac5db0472 0x5a44b949b58212 0x5b44b94a0182de))) (q (q (w 0xe3c3694a0382ce 0xee41a0870e940b 0x28262288504940f 0x126235fc4510d7d) (w 0xf4c4034a0b868a 0x20261e98808900f 0xaa1e3c3d3078d 0xc644bf402b863e)) (q (w 0x11161eb844492ff 0x1c824d7c1db135d 0x27b44fb47218962 0x27de28686e893db) (w 0x18e2506c5091081 0x141c47d463985ba 0x2546284895091f7 0x2392507c3a504bd)))) (q (q (q (w 0x13c02e48e589a6 0x256e283895a80bb 0x14ca0d9c0c30365 0x141c3bd453384ce) (w 0x10f6252843c9423 0x21624aec4d712b9 0x2a41b348598626 0x275e05d89d686cf)) (q (w 0x14123dfc0bb0f7d 0x9843c44a138a0e 0x249e28389268f13 0x13b24a9c50f12a5) (w 0xf3c37c4a158a1a 0x240628889008df3 0xeba1d2c3a506d9 0xf344944a178742))) (q (q (w 0xf3e1e785409253 0x23422a0c23b0261 0xf341fc4a19846e 0xfe62898936879b) (w 0x236a398c5170e61 0x14441d849378892 0x224611c88909437 0x45250ec23b0d55)) (q (w 0x143c435411589fe 0x246e289891a90d7 0xeb2457c513115d 0xe8c3aa4a1f8742) (w 0x2576287895c8eab 0x21624b8c3a112e1 0x133c5094a218d0a 0x1ba628c86e89427))))) (q (q (q (q (w 0x2862480c0af1201 0x145c50e4a198a1a 0x4562798114943b 0x122e1f7848b0f6d) (w 0x2852511c371053d 0x26b42f14a258442 0x8f411f86e6935b 0x1b9e1c088fa847b)) (q (w 0x22a11ec23d0d5d 0x22e117804500da 0xee2513c37b06e9 0x31a514c3bb1442) (w 0x11cc23883d5024a 0x96443481d91457 0x28b6165823d04b6 0x6f40ee84c30ba1))) (q (q (w 0x13dc4654a2f89ee 0x104a518c5d30a06 0x75c0634a33894e 0x9843d44a3583b2) (w 0x28ce06c8a328f53 0x185a51bc21b11f5 0x19427b84ad0fd6 0x28b411b861b047a)) (q (w 0x8dc516861907ea 0x1fae11e8987094e 0x1c32020c0450081 0x1042c887cd00f6) (w 0x6e4485861b0922 0x1ddc02a84f701aa 0x185c0fa86b51012 0x8f42538619095a)))) (q (q (q (w 0x7d435a879b046e 0x10401e87248083 0x8f402a81f50d6a 0x43c08d87648083) (w 0x5c0a0813f01aa 0x1ad430784b1094e 0x8dc020823d03ea 0x21344e787788083)) (q (w 0x7640eb894c808b 0x24c4ee83b08373 0x19428184f704b6 0x170c11f80410fd6) (w 0x96411881b88e1b 0xf5c23747eb84b6 0x21a4020480987aa 0x11bc4aa8a32930f))) (q (q (w 0x8f408c8125027a 0x9644048987018e 0x10411e89f90082 0x21d417681ee92ab) (w 0x2140ec81dd1456 0x96c12c88690126 0x10411e823f09ee 0x12c406e42ed92aa)) (q (w 0xbb43864987817a 0x8f411f89550fd6 0x1ea420940418082 0x13f427b88d485db) (w 0x1ea603687cc8e1b 0x8f213bc68704ed 0x4ec04d47eb894e 0x5c09f81f50d6a)))))) (q (q (q (q (q (w 0x6ea09dc1f50d6a 0x18441fb813b12da 0x186403284f70962 0x1fac02086150076) (w 0x164209dc237047a 0x15409d48d58146 0x15411e413b847a 0x25b6258823c92ab)) (q (w 0x25540fa87250d69 0x13dc364413b8276 0x96c09d46b580ca 0x273e1fd83b892ab) (w 0x277633683f70d01 0x8f43cd81b512a9 0x10435a85cc836b 0x8fc3f581b50ba2))) (q (q (w 0x10402e813a8d6b 0x257a020c1b5047e 0x7bc43f837b123a 0x24c042821110ea) (w 0x1724020825b04b2 0x174409d84f70d6a 0x174c11f87eb036a 0x109a020c23f036a)) (q (w 0x23b402040858216 0x45c08540418276 0x6e412b413b8e86 0x8f40328a2e836b) (w 0x1ad611f82370b76 0x13b42e3837b12c5 0x129c2e785d10922 0x95c2e98211095a)))) (q (q (q (w 0x6e427e84f7130a 0x16ec11e804102d2 0x28c23f5c23f046e 0x1fac2e180a700ca) (w 0x5bc4a6899f0b16 0x153c11e81690372 0x10411b85bb02e6 0x39c0dd454f847e)) (q (w 0x1543e689430076 0x10451080150d6a 0xfdc2e382370b76 0x172411e84a70ba2) (w 0x8fc2a785cd12da 0x21ac16583bb0772 0x8dc2dd80650a02 0x8f425385d107ee))) (q (q (w 0x153c2e6896d0b92 0x8dc2dd805d047e 0x23ea020c23f0a9e 0x4c04d406586f6) (w 0x1044e0823c81cf 0x8de17d83a48083 0x8f62138701088d 0x8fe33483f70cf9)) (q (w 0x6ea1d2c1590e4d 0x75c1d244478076 0x31a2a7c6570c22 0x75c0ee85bb8cc2) (w 0x18d22e1c0ed02b2 0xb0a35ac6310922 0xcfc4f547278656 0x89c11280c68fd7))))) (q (q (q (q (w 0xd406e81ba91db 0x8940eb825692ab 0x25b61e98a3492bf 0x198432e84910cc5) (w 0x31a510c0c71383 0x6040634a2b87a6 0x263e0ac898e8303 0x19da516c9510ce5)) (q (w 0x1992517c67b0922 0xe043224a3192ba 0x27842ed4a338b4e 0x28d6084878c93c3) (w 0x268251cc07706ed 0x82a4d0c50309ee 0x28ee1078181045a 0x81611480730409))) (q (q (w 0x283a51ec9f10759 0xd41074a3f8672 0x8f409084269483 0xbb617687b09487) (w 0x26a2513c2f7144d 0xa744794a4582ba 0x292626984ec948f 0x292e12d80ef0ead)) (q (w 0x1df2522c1091489 0x10d42bf477d839e 0x1e7c0a785710ec6 0x4400a85810a96) (w 0x140c2bd82c510a2 0x21342b686fd09fe 0xd1442983fb0566 0x12dc1d9857b1116)))) (q (q (q (w 0xfdc2198924886b 0x542b685810a96 0x15f4163835b1162 0x15fc27f85070af6) (w 0x12a42c14763912a 0x24962bf837b12ba 0x15ec37d84af1115 0x128c2c24a4d809e)) (q (w 0x225422e8581124a 0xe34136858704e6 0x2934257888b0716 0x13a492c04f0af6) (w 0x8844984a4d8776 0xa343b185849263 0x249452688570502 0xe342bd838b04da))) (q (q (w 0x222a3b1c04f0b0e 0x2932527c763094a 0x293c0278585086a 0x29449844358ec6) (w 0x15b23b1c50309ea 0xfdc433814f0f06 0x152c44584a50b0a 0xb8417186fb0b02)) (q (w 0x24942be84350596 0x289221ac04f0af6 0x15ec06348678922 0x7f602081fc924b) (w 0x24c622984510cc9 0x293e06680410b71 0x180c2fe84d7082d 0x10435f441788a2))))))) (q (q (q (q (q (q (w 0x272220bc4170d7f 0x136c3c749c98082 0x90406887a28f1f 0x294e40480c694a3) (w 0x29560258337141d 0x295e26d84d70bfd 0x29662ea80ff0bc9 0x230a52dc5110a09)) (q (w 0x13c32885830a22 0x29c051854a9187 0x36006808e94bb 0x31a3d1c0410f45) (w 0x195c0634a5f8c92 0x298e027850494c3 0x7ea532c2e508e5 0x5341244a678082))) (q (q (w 0x207640e820694d3 0x1df2535c0f9025d 0x114c2824a6d81a2 0x1d76027875c94df) (w 0x7e145801f0009 0x1a0e41a86830c29 0x96241ac16304b1 0x1ad425f4a7182ce)) (q (w 0x232602888c894e7 0x243a53ac3830a61 0x1f0404b421d843a 0x1e32487c06f0f83) (w 0xe0c29b4a77824a 0xe1453a4a79870a 0x29d638f824a870b 0x148253dc0130621)))) (q (q (q (w 0x26420e1c1cd0386 0x12e42754a7d80de 0x1dc49d44b988be 0x29fe03687029277) (w 0x1652540c0130131 0x8441148951070e 0x2a16114890e9507 0x27da543c6b508f9)) (q (w 0x1044684a89828a 0x2a2e020824a91a3 0xeea546c2150a1a 0x11243cb4a8f9156) (w 0xbcc238479789aa 0x2a4e21885571523 0x2a560b0815b0a49 0x10aa54bc0410a09))) (q (q (w 0x10aa54cc43f0532 0xeea54dc43f0536 0x128c38f4a9d85c6 0x26764ce8a9c953f) (w 0x2a861db83950ee1 0x128438f4aa38776 0x2a9e286824a954b 0x2aa6199837b1055)) (q (w 0x7ec555c0690dc5 0x85426a804103f7 0x1f4a556c63102fa 0x10404c881700d2) (w 0x17cc54686088fa7 0x2abe53f8594902f 0x155c05580a50aea 0x205c3e98ab18026))))) (q (q (q (q (w 0x17cc304821509aa 0x13404a4817954a 0x205e2548816812b 0x18242ed8aad0be5) (w 0x2ace0e48a8c955b 0x149240bc8171559 0x7942924aad8462 0x260412c825b0462)) (q (w 0x2ade16a8788956b 0x2ab255cc0c90279 0x2aee12c88690846 0x26040ae81590a49) (w 0x8bc5564ab5956a 0x6ac08c8ab8955b 0x96412d81bd0f5e 0x2af6254862a9573))) (q (q (w 0x1f4a531c50914c5 0x17cc25484d5002e 0x86c04585948fa7 0x14940b185f30fa6) (w 0x1f4e40b815d02b2 0xf4255fc21b12a1 0x1492560c0c90092 0x86c0fd4ac38116)) (q (w 0x13540208ac30b2a 0x205c0ae815902c6 0x176c3e9863102fa 0xe0431141fb8be6) (w 0x1e6e074879a8fa7 0x8cc08c84a91361 0x96c3cd8aac9363 0x21a44d8879b84b2)))) (q (q (q (w 0x205c0fd825b04b2 0x1043cd8ab89363 0x26c42f9863102fa 0x7ee2ed881703f6) (w 0x14923cdc2d51155 0x95c0ae8159032e 0x22ac1db419784b2 0x26c623b87b4902f)) (q (w 0x1c16031870500bd 0x18aa55cc19d0346 0x128c3154ac38896 0x2b1e227862a958b) (w 0x1b02080c71f0201 0xd341db44098812 0xc5c04746c192c6 0x1e3e020878e9593))) (q (q (w 0xedc1dc834f0ee1 0x2b360be8a669597 0x18d2567c50f1091 0x5344fb41fb83f6) (w 0x16fc229879095a3 0x8545534ad3896e 0x2a9e2f980410c6a 0x155c56ac0150129)) (q (w 0x2bc05885950aea 0x1c7c3128aa70152 0x2b4c50c4aa78c12 0x7ec2f9804f154e) (w 0xee2553c6090c6a 0x143431986b50e66 0x18c417086350c12 0x18bc31584a90946)))))) (q (q (q (q (q (w 0x1cce2df844d08a6 0xbcc48b87cb0775 0x5340a5862f0aae 0xf2c3e5c629028a) (w 0x18d43048aa70b7e 0x2b5e38f85f303f6 0x1db456cc2b304d9 0x258c1dd8adb88e2)) (q (w 0x52c2ab82f3122e 0x5fc31783cb028a 0x3fc31a862901a2 0x2b644b1417f8c5a) (w 0x11741798471122e 0x5340a5862f0aae 0x5fc31583cb028a 0x176c314871f15ae))) (q (q (w 0x18d43048aa70b7e 0x4ba0bfc5f303f6 0x1d8c2ca4ad78082 0x18a454e89d50aae) (w 0x286436c862f06ae 0xf2c0e3857506ae 0x1d8e2ed87cb0c6a 0xad4148c29108e9)) (q (w 0xee442b83570566 0x18bc2ab82f30776 0x18a40a2814d0296 0x2b5c0688790856b) (w 0x1d8c31680ff056a 0x2a9c399817f096e 0x16fc2ed8609042a 0x5fe2f9863503f6)))) (q (q (q (w 0x1e8a15ac4531579 0x1040fc412b8256 0x2992399c17d03f3 0x13540fe476382e6) (w 0x10415a85048f97 0x17cc26a81fb0b7e 0x18d4312850b009e 0x1341a1857493ab)) (q (w 0x6f43d14a19812e 0x7fc108812d04ae 0x10450c80690f1e 0x18c40be862509aa) (w 0x141431a86330d6a 0x16fc2ed804113aa 0x5fc2f984d503f6 0x18d4312850b009e))) (q (q (w 0x7fe0f18256825b 0x5a455689d58a4a 0x18aa50ccabb02de 0x135402084a314de) (w 0x29be312850b009e 0x4b2504c0411411 0x7ec2df85f314de 0xad4468412d8c6a)) (q (w 0x13bc411862e91a3 0xa34254862b106e 0x1c3c13683bb0666 0x21d40e78089072a) (w 0x2644017804d0aea 0x188c44288d106ca 0x18cc28384d50c52 0x23421b2c069012e))))) (q (q (q (q (w 0xf3c31748238a0e 0x6bc2ba81cd0d72 0x16bc314861d0642 0x13bc27682790082) (w 0x1ed4068850709aa 0xe341c5826d08ee 0x1241b286d306f6 0x18cc3148069012e)) (q (w 0x4cc46681ae84f3 0x26404b80110092 0x18d441186328643 0xd962f981fb0b7e) (w 0x275c17088f10a49 0x5140a788690c5e 0x4cc00886ae879f 0x18ac06885f30082))) (q (q (w 0x4b42ab83cf0bb6 0x1f3c0fd85bf02fe 0x12a41b282b50c52 0x1c221b2c1fb0b7e) (w 0x51404d825b0092 0xf3e09a812f0022 0x10413c83650f0d 0x4b42f984d50bb6)) (q (w 0x9e631a81fb0b7e 0x34409781f70355 0xad402084a90c56 0x5142ed885f0b7e) (w 0x17cc13c821104b2 0x1bb20fbc1fb02fe 0x1041e7427990ae 0x215c1dd42b581fe)))) (q (q (q (w 0x215a1e7c70f06cb 0x1c261dc83bb072e 0x12d20fbc4a103ed 0x1941dc478787b6) (w 0x18c4226862f05c2 0x135402085050c6a 0xc82411c6350a0e 0x208c53384ff00d2)) (q (w 0x5f431a84d50082 0x2dc3c943218c62 0x7e407e80010a7a 0x13540be85af0c3a) (w 0x13544e440018c62 0x441140fd82fa 0x1e1c07e8321019e 0x1ad431a85db0c62))) (q (q (w 0x1ef43d640018c66 0x84410d885f0b2a 0x5f431a80410002 0x1bfa000c5db0c62) (w 0x1c0442b83bb05c2 0x7e407c8629084e 0xad4316863509aa 0x5f41ed87b701a2)) (q (w 0x456985db0c62 0x4b42f985bf03ee 0x456281fb02fe 0x17cc0bf812d03ee) (w 0x1182067c1fb0b7e 0x2dc284847d09ce 0x210431487090596 0x344065851f0a46)))))))) (q (q (q (q (q (q (q (w 0x18bc16585090f46 0x5140de8a190e12 0x85c12c82570b2a 0x33c108821b0432) (w 0x18c40be800115a6 0x13540bf812d03ee 0x16bc31486270c6a 0x7ec2df85db0be6)) (q (w 0x2dc249847c8003 0xee2065c53d0172 0xc4c56d40cf85e6 0x4b60b4862e81fb) (w 0x1e3a0bfc2e108e5 0x12b400041f78422 0x1b84036859483f7 0x240412585750152))) (q (q (w 0x189428c81a70082 0x18d400085f3042a 0x1c437042178c66 0xdf41c386230b2a) (w 0xc8610a88fa856b 0x7ec31882b511f5 0x18cc10b81d50aea 0x8543128001034e)) (q (w 0x10aa10bc5f30c6a 0x25d215ac1170242 0x124e23884730886 0x1492175c2eb05e1) (w 0x1e5a0b5c17102d6 0x129c10b42f1877e 0x9ea10bc6090002 0x18cc31584e787ee)))) (q (q (q (w 0x75446485748a3f 0x85428680410496 0x431986090be6 0x13aa29ec5bf0c6a) (w 0x27dc0a2814b1526 0x7ec35a8ad10c5e 0x85428684d5042e 0x18cc30485f30c6a)) (q (w 0x249c2ca41fb8a7a 0x425381fa8a7b 0x1b8642b83b683f7 0xba442b478785d2) (w 0x1e1e3c383b88f27 0x69c31988fb0da9 0xdec2f98635042a 0x85c17083b90002))) (q (q (w 0x22ec42b47978c12 0x1b6417083b90f2e 0x15d23cbc2170c52 0x23ec04847ad8156) (w 0x430485f3042a 0xe5443887088123 0x1f6655887d88f7b 0x1e1c1ab87ad0aad)) (q (w 0x147a3d6c3b70c52 0xee416585170962 0x18bc00087d90b7e 0x85c0fd87ad0f2e) (w 0x1f642df814d0c12 0x18bc0fd86090002 0xdec04841fb8f2e 0x40fd84a70c66))))) (q (q (q (q (w 0x2f455c40918c6a 0x169424885a883f7 0x1aec3b38664842f 0x1344269863e8a3f) (w 0x1e5e26786428ecf 0x17723d6c1030f61 0x12450747d98a5e 0x210638883ac9047)) (q (w 0x8d242fc40714c9 0x2216104820f0232 0x29222a0c14b0a81 0x134c3cb48bb86fa) (w 0x134426786708f2f 0x82c4db820e9193 0x136433f48cd8212 0x19e23cbc7970c8e))) (q (q (w 0xebc1d682d3066a 0x25d61c389a091a3 0x193a4d0c4d10bd9 0x1fbc2b749c98a12) (w 0x20fc2b947ef8fc2 0x41c3f9483f8fc2 0x203e229880e93af 0x81a355c1c90d55)) (q (w 0x19740634a19821a 0x159c0e485509493 0x2996126824b0296 0x156250bc37d142d) (w 0x18c2533c56906fa 0x13e423f4a6f899e 0x2a4e26a864688ff 0x1802553c3350a5d)))) (q (q (q (w 0x2a4a558c67b09aa 0x1fa43394a9389c2 0x2ae61998a0e8fd3 0x217a355c5130d55) (w 0x24a413d417182e2 0x2a4058854c90bf 0x191c26e86749577 0xc6c03047678ece)) (q (w 0x134c3204abd8626 0x8ac2924ac58cf6 0x2b5e11d824c95a7 0x18fa240c17d0901) (w 0x11ba56cc67506fa 0x45c0634adb824a 0x18c426b862c95bb 0x2b8626b867495bf))) (q (q (w 0x181a571c4d50bfd 0x19ea572c4df09a2 0x179228ac5150a16 0x15a2573c5d509be) (w 0x3040bb4ae9829e 0x27143004aeb817a 0x1bbe54986ee938b 0x19fa549c3d70109)) (q (w 0x180a576c4db09aa 0x2bb65768607099e 0x18f2577c4d30ab1 0x2bbc2b44af189a6) (w 0x2bce1138a7095df 0x2bd626c84e10c05 0x2bd42fa84db0c85 0x2bde03787b895eb)))))) (q (q (q (q (q (w 0x2be62ee84e10ba9 0x31a57dc65b018d 0x2b42ab4afd8c76 0x15740634aff8aea) (w 0x15ac056854c9603 0xe1c2d34a5d94ba 0x19ec1c385a29607 0x59c0b98afa960b)) (q (w 0x2c0e5818680960f 0x28f2584c16d0845 0x7643754a3d8e22 0x2c3619b857c9617) (w 0x168a587ca131491 0x82a588c5810146 0x28c2ce420b80de 0x13b2589c0c7124a))) (q (q (w 0x13b631a86330d6a 0x2b8a58ac16704a5 0xa744cb4ae395ca 0x2c66258868a962f) (w 0x23264648ae10cfd 0x2b865728ae30ce9 0x1efa571c14f1419 0x2c3c2dd4ae582de)) (q (w 0x284c33b4b0f8a56 0x23dc2cf4b1b8cf6 0x181c07f8674963b 0x1fa41788678963f) (w 0x1a0433e866b0ce6 0x2c6c33c42f18c0a 0x158c4f488f69637 0x1ec234ec5670d3a)))) (q (q (q (w 0x2ec0b78b21880e 0x26041188afa9647 0x113442f8460964b 0x245648a867890bf) (w 0xfdc169814f04f5 0x288435e808484f7 0x844118816f0a56 0x1f9a35ec25704b6)) (q (w 0x1f9e05e80bb02da 0x19a43328491127d 0x31a593c6670cda 0x133c2954b2982da) (w 0x2cb62ce80c69657 0xec434e82d31609 0x298c31a469d875a 0xe9c34e83350c5e))) (q (q (w 0x89412a4a63896e 0xddc3ed8378960b 0xa6e14d89928fb7 0x2ca24c9c2271629) (w 0x95c12d8225044e 0x2ca64678b158b3a 0x1af251ec3a71479 0x1edc5768127133e)) (q (w 0x49c58b8a3c8d7b 0x1af4597ca5d0f6e 0x12b425884b3094e 0x2cc654b88fc8d7b) (w 0x95c12d823102de 0x1f92599caed133e 0x20ec1c38295163e 0x23e41fa84bd042e))))) (q (q (q (q (w 0xdec58182cb0f12 0x2bb451e83ad0762 0x29741d389f11262 0x12cc2538b33042f) (w 0x12b425886bd1262 0x160419b862e8d7b 0x153416985a28f13 0x27ee4fd862c8fcb)) (q (w 0x28f61d888cb0fc9 0x28f42b4839b0cf5 0xe6e52e83a713e2 0x1a4419f827b0a95) (w 0x129c34e89150d1e 0x2bb435e83a70962 0x9ee3d48a5d095a 0x154c2c789750c01))) (q (q (w 0x1ea413d80410c0e 0xe1c47d427b8d7a 0x66402a81ba8d23 0x96c06e81670466) (w 0x1ea43f384b104ae 0x1bda13dc12704f6 0x1ea412b825b03f6 0x374223469d80a2)) (q (w 0x1a743d487e70962 0x49c13d8051012e 0x5a456d825881bb 0xa4145800684f7) (w 0x1045094025804a 0x180c35986048517 0x111e02085710c0e 0x1d3a10bcb2f042d)))) (q (q (q (w 0x12c410b469d8462 0x76c0ee84ad0f52 0x1ea41cd421781ba 0x7740ed84b3042e) (w 0x15449040dd81ba 0xa9c51140dd81ba 0xe6e0938682842f 0x2392341c16d160d)) (q (w 0x99422e46b38082 0x1af632b83a488bb 0x25ea37bc3a110c1 0x304045474f84d2) (w 0x1f9e0f28a4a8117 0x216a3fbc50b0fed 0x8ec346485b8a1e 0x1c6626a87188d1b))) (q (q (w 0x25523b2c8090ec9 0x137c504403b8076 0x1026131840889bf 0x1aaa407c241101d) (w 0x136424046ab8482 0x136628884c08903 0x12fa430c23b0491 0x8e437948e58a0e)) (q (w 0x124e0618492922b 0x234245dc50b1175 0xe8412f43a38746 0xe864648b2684bf) (w 0x217a3f1c44f0fc5 0x99435c485f8a0e 0x204602088108d73 0x45242dc44b10b5))))))) (q (q (q (q (q (q (w 0x144c48a411589f2 0x3f640480fc91a3 0x1f8a14dc4010535 0xf5c063440189ae) (w 0x1fda3b4c769084e 0x14ac5108b2d0866 0x1f8e46488b715f6 0x19e43178a2f0f15)) (q (w 0x1f43e647f78b02 0x2206440825a922b 0x3744aac0790f99 0x25ee08d80c681bb) (w 0xccc4f880510b95 0x2b42b845cb84b6 0x76c2e54a098aa6 0x5b44fc45cb93e2))) (q (q (w 0x288e14585f693f3 0xf72276c38109d9 0x136c2b84a3d80ee 0x12c43254a4b8b06) (w 0x2c1e219885a95b7 0x193c32985cb11ed 0x194c32886550922 0x172e06e812715b6)) (q (w 0x297a3aec75d0ca9 0x257e585894512be 0x192c22980410eb9 0x194406e895f0bee) (w 0x3762e584b101ba 0x24f42d186e70c81 0x2c1c2bf43a18742 0xce42be85810b97)))) (q (q (q (w 0x28cc51643a18742 0x202a1d0c3a10cf2 0xe8411e875d80aa 0x290a1d0c2110f6e) (w 0xe044a886710eba 0xe842d286770c86 0x24540a282110f6e 0x1d76165886a8743)) (q (w 0x27741368339122e 0xe8434085870cf6 0x89c11480bf0d36 0x245412b825b1286) (w 0x37443a81270d16 0xce42e5857c8743 0x284a2e5c7f70ef6 0x16ec57e8381123a))) (q (q (w 0x1dee1088227165a 0x9640bb811710ed 0x76434589150ef6 0x49c1d087a903ae) (w 0x20ce4ee88328ef7 0x21de34085870cf6 0x19dc19c823f0985 0x1dec2c1891d8cfa)) (q (w 0xe861d081bd10ee 0x233c10884ed0b29 0x188c31a879704ae 0x75c0d9852489db) (w 0x2c1c31684ed03b2 0x155c315862f029e 0x24541d086350c66 0xe8648b835e8367))))) (q (q (q (q (w 0x12c40d944ed8776 0x18b20d9c1271296 0x18d4315862f160e 0x21de3d482328ef7) (w 0x95c12d811d15d6 0xbc2467c1270366 0x27122e5c1270b96 0x172c3bd428b8516)) (q (w 0x1a2c46781bd0516 0x6cc09382f11296 0x20ce41985868b97 0x1fdc17885cb0c6a) (w 0x252c0d988cf037a 0x45c52145cb824e 0x464213417782ee 0x1bfc0bb82590f5e))) (q (q (w 0x7644a5869b09da 0x5de0bb82588dff 0x16ec0208a130a55 0x1bfc0bb823111fa) (w 0x1edc0d980dd0b96 0x75c0ec81270d16 0x2c1c2ff4177919e 0x1dec4198a970bfa)) (q (w 0x2ba22e5c1270d16 0x2bb417885cb0516 0x268c093868b0fee 0x6cc093894b02ee) (w 0x5de46781bd0f6e 0x5dc2c1891d0c61 0x49c4a588cf037a 0x6ce10d86e682ef)))) (q (q (q (w 0x2bf20bbc4b102ed 0x292429585bb0dce 0x8a41128b150517 0xbc64c982570422) (w 0x28842dd878b0a49 0x6f40eb85cb924a 0x24544fc82f10dff 0x96a178c17715e6)) (q (w 0x76c38e809b003a 0xec3e6401d80a2 0x16a201dc9f9024e 0xec0bb477b80d6) (w 0x17d41c0858e8077 0x28cc45286048f17 0x12c401d47f78c8a 0x20ce5768b308077))) (q (q (w 0x9645388683089a 0x48c00a80248d07 0x1a0c1288833004b 0xbc44fc803b03ae) (w 0x2bea452c177003a 0x944452844d004a 0xbc401d81d70d06 0x960bb89f9003a)) (q (w 0x8a4112828b1659 0xee37f82570422 0x1ae438e801d0009 0x245401d401d9616) (w 0xee00e8b0b128a 0x6f40eb81690b95 0x74585825704b2 0x21da0bbc0dd004a)))))) (q (q (q (q (q (w 0x6ea145c25b023a 0x1a020ddc199130e 0x13b2178c5a70fee 0xa2c4cf869b05c2) (w 0x9401d8177003a 0x1db41d0403b81ba 0x7412886d905c2 0xec0bb80dd004a)) (q (w 0x284c4ee40258fa2 0x2b241db403b8986 0x76441940dd872a 0x89c11285ba82ef) (w 0x89c1128a488517 0xee4351883a8743 0xd3c4b145cb8932 0x129c0124683876e))) (q (q (w 0x1bfe57a8504804b 0x21d41dd854309d9 0xeec41788b48a87 0x1fde092823c8e3b) (w 0x20be2cf806b0c79 0x1702012c4ad0049 0x173c2e9858b0dce 0x18cc1d185668dcf)) (q (w 0x2c1c32543a38ca6 0x21de32a864f0c9a 0x1fae51087eb1249 0x1944327893d0c95) (w 0x4243b448a58caa 0x17cc19a85f68ed3 0xcd4561862e916b 0x21065768a631082)))) (q (q (q (w 0x18dc2fb88870b31 0x210642086550ca2 0x17242b684911395 0x17342e885d30b7e) (w 0xec11f45c98b9e 0x1c34531403b8986 0x297c5968a210a56 0x23241088225044e)) (q (w 0x25d42c745cd8a3e 0x181c30085f70aa6 0x288c328470d8082 0x17343868a630caa) (w 0x8f22e6c51f1192 0xbc2443c2270212 0xbc6319867d1346 0x2884295893f15f5))) (q (q (w 0x8441128227116e 0x89c4a648cf9192 0x17da47eca4f044a 0x19a2223c041088e) (w 0x19b248ac671089e 0x18b248ec675089e 0xbb43b2493d958e 0x2c3c3f58a5e85db)) (q (w 0x6f40eb85c30a3e 0x5743db82570ed2 0x221c467476982b2 0x1edc0ae8769119f) (w 0x147c3f58b0e8ed3 0x6f40ec8a5f0b76 0x96412d8227110e 0x1da63db876910d2))))) (q (q (q (q (w 0x89444387e314bd 0x96c12b898f02ba 0x1743db876903b6 0x14743658afa8ed3) (w 0x170c0ac854f13e2 0x25240de81d701da 0x1da4114825704b2 0x9402e82430962)) (q (w 0x20cc2258afa8ed3 0x57412181d70a9e 0x297443b47e382b2 0x28c1d145cd8b9a) (w 0x194c58185a70b0a 0x268c42043a38b9a 0x1edc38688a514ba 0x1f8c12b83a305e2))) (q (q (w 0x58c0ae81450f6e 0x1440fd42f193e2 0xbc40ed82570466 0x1460b181590962) (w 0x1a043398b030f89 0x147c58d803b0ca6 0x84457687b7084e 0x27c42238119024a)) (q (w 0x6f40ed81190d2e 0x21a412c825b0466 0x23dc35e403b80a2 0x8bc57d85bb1442) (w 0xec4f887e304ae 0x146258815902ba 0x288435e833511ed 0x26045928a5f0b76)))) (q (q (q (w 0x12c40288949156a 0x14601d815d02b2 0x2bec258844b14c1 0x96c11881d902ee) (w 0xec028886904b2 0xee012805d0ed2 0x1b2a028c0250b91 0x249457d85250672)) (q (w 0x75c2e1854f0a3a 0x5741218257037a 0x1440ae88cf02b2 0x14625880250f6e) (w 0x1f9c1aa85cb0dcd 0x171c2e8898511fa 0x95c108803b004a 0x2c1c45b403b83b6))) (q (q (w 0x5143db86bd110e 0x474112815d15f6 0xec0ae828b0962 0x76c12b82250a3a) (w 0xee3d4802500a2 0x7640dc896d119d 0xec12c825b044e 0x1e0c527403b804a)) (q (w 0x19a01dc03b004a 0x6d2028c3bb1002 0x21a4529405d91fa 0x176585805d02ca) (w 0x251412c89ff149d 0xec02e80c302d2 0xb442984025804a 0x195419a86348077))))))))) (q (q (q (q (q (q (q (q (w 0x96256802480bb 0x19e33e84cf0d01 0x288425f83f714c1 0xe24274417795f6) (w 0xb3401d41b5892a 0x4dc162403b8172 0x86c03241b98856 0x38e37c80e280cb)) (q (w 0x920edc1d7133d 0xcd452f40258966 0x193a0fdc5250b76 0xb3633c862f066a) (w 0x19aa168c8b50c09 0x1552178c6790896 0x29dc11e4389815a 0x2421d1c109084e))) (q (q (w 0x125619a84478966 0x82204ec0150139 0xe242b9451d8312 0x164437b860a8713) (w 0x624107454f8bde 0xec422c824e8b87 0x138432044598a0a 0x64c35044e18c02)) (q (w 0x172602a87248327 0x172e30284d50d01 0x17361d6837d1239 0x14120ddc7b90375) (w 0x24f428245cd8b9a 0x27aa2e6c5cd066a 0x181c24888bb048a 0x91602085ef0c06)))) (q (q (q (w 0xf3234bc52f0c0d 0x256c25e84eb0226 0xe0c248821513ee 0x1041d883ad0542) (w 0x58406a813c8227 0x182c089864681ab 0x17d431e85b10c3e 0x29bc31a41138c86)) (q (w 0xf3638382c28543 0x17d22d8c07313cd 0x1732122c041048a 0x944aa82451192) (w 0x44e4648112848b 0x9408984b30489 0x944aa849512aa 0x18c2089c7cd00f6))) (q (q (w 0x188c03986090a7a 0x12cc2d8805d066a 0x1fc3e683a7004a 0x1b44f340738f9a) (w 0x1cc01284950f9a 0x125401e8192848b 0x940898073048a 0x152a039c4ad0f9a)) (q (w 0x153a089c0b1015e 0x64e30b860b05f6 0x2a405880150a99 0xd4036809b0326) (w 0x111c012807300f2 0x1ce3e6802500f2 0x1ca030c03100c1 0x1552039c7d1095a))))) (q (q (q (q (w 0x64e55d8591014e 0x186411d80670a09 0x19ac2e88453004a 0x9162e484ad00e6) (w 0x111e14e830f1129 0x2a4a24ac46910d1 0x1a6229ec3d30186 0xc0a2a7c4f51382)) (q (w 0x6cc412430380f6 0x1b403c85950be6 0x1543188623012e 0x12b4253802b0c66) (w 0x212a2d8c4b30fa2 0x151a2a2c54507aa 0x212a2a3c8f907aa 0xd6414e8545051a))) (q (q (w 0x17361dc804e8b93 0x17461ea83d708d9 0x13a2f9c14b15ad 0x153c32d461f876e) (w 0x1c2c33f454f8cae 0x1a8614c88528d33 0xd1c1a2866104d9 0x30c0bb86608d7b)) (q (w 0x236a0bbc0c5017e 0x198432b865907ee 0x1b2e27f865b0cc6 0xa0444a89890b91) (w 0x1c2e1fd83ba8dcf 0x2272386c3450775 0x1f43e047698142 0x1f46052854a8f8b)))) (q (q (q (w 0x198c2ce82210ed1 0x13c1c784990a06 0x151c0bb84988ed3 0x151e027838d09ea) (w 0x10bc47881370a75 0xdc42a3892d132e 0x26c04b82ff00fa 0x12ac257832d0ed2)) (q (w 0xe3435e81cf078e 0x13c1a484350682 0x151e43183b88a77 0x15323b4c0110d7d) (w 0x1d4a2a6c0a10156 0x13c1dd89170656 0x73c2e881768657 0xeec1dc8349086a))) (q (q (w 0x9a433085e10fe2 0x16c402784f50656 0x85c16241778956 0x1f442b542178132) (w 0x158c05585808fa3 0x1a8635087268fc7 0x20dc32b4727809e 0x15ec57d84af039e)) (q (w 0x30c33085e10ba2 0xd2439380c5017e 0x16c40278a4d0666 0x14ec1dc417782ee) (w 0x13c526832b0bc2 0x13b20bbc1770b62 0x16c4000804f0e6a 0x13a195c1770056)))))) (q (q (q (q (q (w 0x123229dc32b0a8e 0xd641b7837111c2 0xee41ec83d30952 0x257432e4547809e) (w 0x24bc32d86590a8e 0x198413483d30ba2 0x5dc1dc866306f6 0x14ec195804f149a)) (q (w 0xcae027870d02ef 0x83c17f80f90a81 0x25c3e0803710da 0x222400880790aae) (w 0xa041ad82c70f9e 0xcac000887f0776 0x9842d8804f09fe 0xac0bb826504c6))) (q (q (w 0x14ee3ef8472858f 0x1506418854d049d 0x93a2a3c11f001d 0x1b9c36c470d8fde) (w 0xcac1638177009e 0xd6c00a85408dcf 0x140c27a82810d4a 0x1b9c0bb826504c6)) (q (w 0xeec163804f071e 0x16c43f7804f086a 0x13c2e686d70a83 0x68412b45cd82ee) (w 0x25c01b86a70792 0xd6444a836f06e2 0xbfc526887f0502 0x16c402784a90b9a)))) (q (q (q (w 0xcac163817704c6 0x36c074825a8343 0x97425a83f30272 0xa04352889506b6) (w 0x150417f8a4d051a 0x5dc13282630b62 0xee40d0832b058e 0x13c0bb86d7009e)) (q (w 0x5de2e8876081d3 0x68603e86c706f1 0xfec163c4a311e5 0xd4c1a387150657) (w 0x3a402783bb0772 0x105c11a89f486df 0x53c21980971286 0x1964331855d03de))) (q (q (w 0xdc406280bf0186 0x5400b865b052a 0x5dc47988630022 0x128425184cb042e) (w 0x13d41b7838d071e 0xd4c1a383b9122e 0x5de02780e90776 0x5dc1b784a3148d)) (q (w 0x3a41dd834706a6 0x3cc00f40e9809e 0x14c36d86e500c6 0x5de074804f0766) (w 0xd04429854f0d79 0xb8425782d50666 0x237210bc0e9009e 0x1cc444585951156))))) (q (q (q (q (w 0x188c38a804f0d2a 0xc5c44d436f8056 0xdec1c083b70b2a 0x1e7c300441792ba) (w 0x199c1df8a2f0f4a 0x19dc2f386790cde 0x13c07482e10b62 0x1ecc518866c8a83)) (q (w 0x187c257837b0a82 0x1a622a7c4ab042e 0x3a416584ff09ea 0x1a6600b898a8b9b) (w 0xefc183895d0bd9 0xc1e1fb85b10b9a 0x19c433a81cf10c9 0x153c1fb83070bca))) (q (q (w 0x5dc21a85410b62 0x13d43c189850636 0x187c1bd86cb0e1e 0xb8425582cb042e) (w 0x5de074804f095e 0x19cc2b38ae30d01 0x1c3c3c1898502ee 0xb8416584f50d96)) (q (w 0x150402780e905c6 0xdba0bbc4ab095e 0x85e2d887130392 0x1ed410b841705fd) (w 0x4311863305aa 0xb84447862d0b62 0x1c5438782e30aae 0x1bd4074802b009e)))) (q (q (q (w 0x1bd4219879902ee 0x18cc16584ff09ea 0x13c170888f0c5a 0x85e074802b02ee) (w 0x52427d4307894a 0xdbe02780e905b6 0x78c0f388830a49 0x2544108825704b2)) (q (w 0x188c1c0888d05fe 0x13c170888f0c5a 0x16542d8800101d2 0xac10b871506de) (w 0xac1838635060e 0x8443e285fa842f 0x9640f987ae860f 0x12940bb436f84b6))) (q (q (w 0x105e32d826c82ef 0x13d44a88719060d 0x1964331859d0866 0xb8416d84170df6) (w 0xdec156838b071e 0xc1e10b80e9009e 0x105c1838303042d 0x3a416a82db05c2)) (q (w 0x12c4084435809e 0x187c181835e8a83 0x3a402782db02ee 0x85a0bbc307042e) (w 0x1a520bbc1770646 0x7ac2664303838e 0x31405f83d907aa 0x16c41d9838b0e1e))))))) (q (q (q (q (q (q (w 0x13c1218177042e 0xc0c2bd41eb81d2 0x7ac27d85e10aba 0x3a42d882e3086a) (w 0x16720f5c04f02ee 0x196433185fb157e 0xdec1d9838f1052 0x13c21a821701d2)) (q (w 0xd3438780e88607 0xa4a1a6c177009e 0x9642e38233002e 0x30c0628145029e) (w 0x19642ae8663141a 0x10d418183b7069a 0xb2c0f582ff05c6 0x7ae027821701d2))) (q (q (w 0x26415e80170341 0x7ac10b807d01d2 0xd5c18383b68343 0x5de02781770342) (w 0xedc49682bd1331 0x3a402782e102ee 0x13c07482d510a6 0x8f402b880a8343)) (q (w 0x5dc1e381a10186 0x15e074804f05c2 0x6862d8802b0002 0x24bc1e988631075) (w 0xb540bb81a1053a 0x3a402782db05c2 0x7bc07c880c8343 0xdc0088017041e)))) (q (q (q (w 0x13d403c80970132 0xb6c16a84ff0a06 0x6841718557111e 0x15c074804f05c2) (w 0xf4c187402b8056 0xac03e829d125e 0xb5417082db0342 0xae0bb80e9009e)) (q (w 0x1f42027c7350001 0xac28240578a9a 0x5de41f85d681d3 0x68628785070cf5) (w 0x19e20f5c77b0c8d 0xeba0f7c5070a12 0x8bc0ff42178056 0xc0e015890485ff))) (q (q (w 0xc1e30980af0afd 0x522187c02b0759 0x2ac2ad434d8dda 0x11c2089c1130af2) (w 0x5bc21143ad9512 0x10d60158a96875f 0x13d615682b310a1 0xeea27dc02b112d)) (q (w 0x46408544ff85de 0x142428686148a07 0x153e0d086808a0b 0x2a2a183c3070c99) (w 0x2a42cb42138426 0xe2430645b18c16 0x5a423a43898226 0x173635686148b8f))))) (q (q (q (q (w 0x1d1c34085130c35 0x187e11d89588a27 0x13a20f7c1ef0a9d 0x2c822a7c4330a12) (w 0x62c3e346958176 0x83607c820c8d4b 0x186a353c7ef10c1 0x1e32282c5051026)) (q (w 0x1952356c24b0422 0x12fa28ac5151392 0xac52d40b5816a 0x1b1e0b789128d7b) (w 0xdaa1d8c02b0761 0xac1d5436b8056 0xca601583288757 0xdb2193c02b064d))) (q (q (w 0xac473436d8056 0x1b9601588b88d97 0x24ca373c02b1425 0xac06646f58056) (w 0xd9e0158366819b 0x253a389c02b1435 0xac46b47158056 0x137e01584de8e33)) (q (w 0x1d22393c02b1141 0xac37f47318056 0x1d1e01588ca8dff 0x1ca012c02b0049) (w 0xac22c40738056 0xae015824488b3 0x19fa122c06906d9 0xaa414f47498a16)))) (q (q (q (w 0x1d86170847111e6 0x1dee17083530775 0x1c2e170865d0e15 0xb8442b84c70b55) (w 0x16ac385882a8b57 0x1294251877b11e6 0x332385c2e10cba 0x183a3bdc80902ca)) (q (w 0xc0a331c6630a1a 0x9bc19447998702 0xca606887d484df 0x124a221c4430b8d) (w 0x1284385449382d2 0x3b422284748b8f 0x11ac26644458176 0x1b04385c3bb12fe))) (q (q (w 0x171c23b825704b6 0xd4c43186c08f4b 0x1bb443147a58f4a 0x1e963d284cb0d82) (w 0x1e943e7c2e10ba1 0x1f46264846e8f4b 0x4f23eac1870999 0x142429547df81d6)) (q (w 0x79c0f187eb95f6 0x4f425180de8fe3 0x202e284867e81bf 0x1694406c387042d) (w 0x20964fb867e9027 0xeea414c0ab0d19 0x1dc51d483381fa 0x20fe1c38a24906f)))))) (q (q (q (q (q (w 0x2b42b280351321 0x2922420c04d0b06 0x25a430c1e503c2 0x9bc16148659082) (w 0x29c00a856484df 0x219404d806d0b4a 0x94404348419082 0x142407448658036)) (q (w 0x21de28780e890db 0x3a243fc0150d5d 0x3f41dc488395da 0x8a421a8602910f) (w 0x2224045886e9113 0x6841c78797004a 0x1974384867d08aa 0x2104328887f0772))) (q (q (w 0x11341ad80cc8343 0x52414081a10a02 0x2104328865d0772 0x11343c180cc8343) (w 0x203c3d948898a02 0x19f428780250bd2 0x19444cc83470022 0x1e0c2e7814f1082)) (q (w 0x1bfa3d9c87f0aca 0xc5c44d808900e2 0x19f443a835f0a1e 0x197434288410ca2) (w 0x21fc44481a1050e 0x10ac33846ff8f66 0x21042e286509117 0x180a446c65d0342)))) (q (q (q (w 0x1bfc18b80411136 0xa1c3d9888d06be 0x68632e81a10d0a 0x19440d089230ced) (w 0x5bc07e435f9082 0x1bfc0458a488dff 0x19dc34e835f0766 0x21fc42086510342)) (q (w 0xd7e3cb80e88343 0x274a3d9c4a70049 0x2104328865d0342 0x194432e82848343) (w 0x169404f85651082 0x17a0d0c5830342 0x95c0d18005009a 0x5a40b788611492))) (q (q (w 0x22ac159847102e6 0x1ae432e83bb0772 0xb840d088410ca2 0x19f2002c8410ca2) (w 0x1433b81e910ee 0x182142c1a10126 0x197400f82d51156 0x194404d80970342)) (q (w 0x33216ac0bb1082 0xfec142844d109a 0x19741dd86d70772 0x1433b88410ca2) (w 0x2bb416a81a10126 0x222a142c0bb0742 0x1a8c33b867f141a 0xb2c00f8061069e))))) (q (q (q (q (w 0x51404b80bb0cba 0x26c0d081170242 0x18600288410ca2 0x1b5c1dc886306bd) (w 0x5642e7844d00c2 0x194432e828504b2 0x19f428780931082 0x1433b81a103d2)) (q (w 0x1643e81a1009a 0x1d5a030c04d0341 0x24e1dd87e7003e 0x29240d1830500bd) (w 0x3bc018805e822f 0x25c0498355022e 0x96c12b80610136 0x2104328800510c2))) (q (q (w 0xb6c36b40058342 0x197405285a50292 0x1430b88410ca2 0x1e5a030c9bf0aca) (w 0xeda049c8c9108a 0x197408bc3b90f36 0x18603088410ca2 0x8ec3018a7b0b9d)) (q (w 0xd454041a18082 0x160c055856501ce 0xa16002861700c2 0xbcc06780fd0699) (w 0xa142e7814d0cee 0x2104328865d028a 0x2842d280ab0aca 0x1430b80610b06)))) (q (q (q (w 0xdc1068130850b 0x1bc188873f0022 0x9241e582110c06 0x159405085a50342) (w 0x143403085830156 0x13fa106c0050c2e 0xe540a487710b7a 0x159442086510cba)) (q (w 0x160c05085a50156 0xb56002861700c2 0x113433e81d50419 0x33c1db867710ae) (w 0x1944488865d05aa 0x169405585651082 0x185c03085830142 0x19fa106c67f000a))) (q (q (w 0x180c2f481c70796 0x3340738a7b00aa 0x16940d08285041a 0x160c05585650142) (w 0x16002861700c2 0x187a030c23b0e4d 0xcfc0db41a18442 0xa16251867c841b)) (q (w 0x113403042d5866a 0xa1c140889480c3 0x4460888520850f 0xb221a7c1891481) (w 0x15417a42c99086 0x1fb2286c0410bde 0x28fc30c43018602 0x143628680968b7b)))))))) (q (q (q (q (q (q (q (w 0x143230fc04b147d 0x143602085ef00f2 0x1b5e08e81230059 0x144c28286630b55) (w 0xd4c1a382c70de2 0x198c289885705ce 0x141436c85050de2 0x120c3d342c78de2)) (q (w 0x120e31c870704da 0x175a282c807084d 0x5da289c5730096 0x1dc41dc41778fde) (w 0x18e616380e88b57 0x1ab2331caf10cd9 0x1c6431146ad8212 0x1c9e28380e88de3))) (q (q (w 0x85a3b8c4ad1549 0x18a41c885950152 0x1e6e28c826306f6 0x14923f7c4b1153d) (w 0x4f44d483e7128e 0x15d21f3c109152a 0x29404f860912fa 0x18cc28380249083)) (q (w 0x5cc31a825b03ba 0xeea0eec0910002 0x189417980cf0dfe 0x16540f285750146) (w 0x21a412d82290a4a 0x7740b98af30a4e 0xbcc41980ce8dff 0x182405786251067)))) (q (q (q (w 0x1cd40ee48438dfe 0x210e42188618aea 0x210c0b5822b121d 0x1cd42ba416b83ba) (w 0x8ae31280af03bb 0x5ac2ca80a110c1 0x920b5c6ff0c12 0x69c31a8509100a)) (q (w 0x5ac31780010dff 0xb2c185885e900b 0x16bc34d84ed04da 0x21d431986290c3a) (w 0x6340b5862f0c6a 0x21a40b185bf028a 0x1f1412b81e303c2 0x2192421c805044a))) (q (q (w 0x21a4421831100de 0x20141128257033e 0x28c57b85948623 0x7842ba83110c4a) (w 0xc46402822504ae 0x3cc00782e30059 0x28c312842310ea 0x15d412c82290b2a)) (q (w 0x14940b6825b03ca 0x3ce4028af30622 0x182404880a103b9 0x844353431181e6) (w 0x215c0a689f50b7e 0x244455185bf00aa 0x18a453d899d0e7e 0x244163816b0c5e))))) (q (q (q (q (w 0xc442ca80f30c12 0x3cc04886090456 0x155c0538aae81e7 0x5ae079862515fe) (w 0x94292850f0259 0x1bfc31740258c66 0x7bc3d9412d9616 0x15d400e822b894e)) (q (w 0x4b45568595013e 0x760b580f30aae 0xa8c0ec81d70049 0x7600e825904ae) (w 0x2b7404f820b0b29 0x18a40f481e30aea 0x7400080f30aae 0x9612c825701da))) (q (q (w 0x9400e804f10dd 0x21040458594804b 0x960798557004a 0x8a42ca809f03b9) (w 0x155c00e8001004a 0x524341401d81e6 0x2ac0ee40258d72 0x155c00e80910c12)) (q (w 0x269c000401d81e6 0xc3a027c06d0e6a 0x270c30440f386f6 0x5ae50e8608825b) (w 0x11ca0ebc22d15a5 0x13c2ba41d9880e 0x82e113878c83bb 0x89c292422d8206)))) (q (q (q (w 0x134443642a3844a 0x1a9e00e89c28623 0x1bfe46382a304ad 0x1c62402c2a101d1) (w 0x1f431186350a12 0x442df844d0132 0x203a420c9f30002 0x16fc2ed8609029a)) (q (w 0x53642080010dfe 0x21e237fc5090c69 0x176c0688841029a 0x5362df844d13e6) (w 0x27cc420c4cf01d1 0x12a431885bf089a 0x18d437f814d0c56 0x16540e381dc829b))) (q (q (w 0x9b4139889483bb 0x21861aa84fe9087 0x3a2432c14504b1 0x16fc226886d93e6) (w 0x201243cc6350a12 0x176c068862b0952 0x14242df844d13e6 0x27cc097488b8c6a)) (q (w 0x223644585bf089a 0x6f44f9881d0bb5 0x3e44458001029a 0x1ce240ec865111a) (w 0x134c31181af0092 0x18d40de89f30bb6 0x1ce643c814d0002 0x18ac25486e70c61)))))) (q (q (q (q (q (w 0x108c319873901a2 0x440e82510546 0x16fc22689f30bb6 0x6f40b58635029a) (w 0x53600e85bf029a 0x93c0aa81510169 0x74250863307ee 0x3a40d5862b0c62)) (q (w 0x1dc40fa862b0896 0x42ed86310952 0x2d63048935058e 0x24620a8c8070479) (w 0x2ec3c6811d0fde 0x53422a810902a2 0xf7a0a8c71f0002 0x55626687911032))) (q (q (w 0x9f41c287090c49 0x117c2ca80b90596 0x91c110821f08c2 0x55424787a109d6) (w 0x54431684490866 0x18a430e85af0c4e 0x72438f81bd058e 0x18242ed81bf038a)) (q (w 0x2d423b82a10c6a 0xdec14b8a388173 0x1d1c18786230b2a 0xd5c4bb8625118a) (w 0x431a80b90666 0x1c7c1638629003a 0x18242ed81c70aea 0x54622480e88173)))) (q (q (q (w 0x5420aac44b01d1 0x74356862d15be 0x182405a84770172 0x40a682c7126a) (w 0x2e617a8000816b 0x18b422483110c69 0x112c4e641518172 0x12a4315823d036e)) (q (w 0x8b4084845508ee 0x405a814d02a2 0x8f452287b682d7 0x6ae11681090546) (w 0xf6c1de87c908f9 0x115411e820702f2 0x8f43db822d0212 0x424318822d0542))) (q (q (w 0x5340a8816b0356 0x2d605a800108aa 0x42409e87290f19 0x40a6812703ea) (w 0x18d20a8c0b50192 0x2e4074416b89a2 0x137405cc4490dfe 0x544316807d0c46)) (q (w 0x65c10441ab8002 0x65e0a680010356 0x4f407c88190831 0x18d421984d10892) (w 0x2d406481510c5a 0x49c0cb8729096e 0x6ae00081f5029a 0x216c49b81530075))))) (q (q (q (q (w 0xd84315855707ee 0xdec35a84970952 0x254427581b50c4a 0x10cc0d586331506) (w 0x1654070850909a2 0x84411482a30c6a 0x189c0a8862d032e 0xee000861d0b5e)) (q (w 0x290a05cc16b0171 0x42409e8455100e 0x2d405c862d0192 0x1ab205ac001029a) (w 0x2e431680b50e3e 0xec16389350c12 0xee00e8001029a 0x4b205ac3db0f21))) (q (q (w 0x2e60a28165126a 0x1e34151871f11c9 0x38625b800107ea 0x10bc23482bd0e75) (w 0x2e20a6c109084e 0x18bc28384b7003a 0x53423940b98076 0x42405c89a901c2)) (q (w 0x2e601d862f0002 0x3862378a770f61 0x5140b288d10c11 0xec31785db003a) (w 0x54638f84be829b 0x26a407082a30201 0x18bc000814d0f1a 0x18d428384b70076)))) (q (q (q (w 0x54625b81508203 0x54e15188e90e81 0x40631a80b90201 0x74304871f0f09) (w 0x54c0a8416b896e 0x53434a87b107ea 0x1ad405c81010206 0x18bc00080b50a0e)) (q (w 0x54205ac6350076 0x12dc25a40b987ea 0x22442ba4101816a 0x1f54266862512ee) (w 0x109c0ef88b308ce 0x2a540a286290e02 0x54e49e80e8829b 0x18bc0a981090299))) (q (q (w 0xaf4217414d8c66 0x1f7c09f87bf08e6 0xec31781979232 0x6ac08481528357) (w 0xb1c49a8609029a 0xa8401d80010bb6 0x5360808633016a 0x1efc15d82a304a9)) (q (w 0x59431481090206 0x18cc0a68165032e 0xec31780010202 0x1fc3e940b5816a) (w 0x18242ca88ff142a 0x84415181d70332 0x18d415086b50f1a 0xf9c2518633017a))))))) (q (q (q (q (q (w 0x42401d862f0f6e 0x2d600080b504ba 0xec31783e308d9 0x2a1c31941018f6e) (w 0x107c10384a302f2 0x9743db83bd0c62 0x1362081c0010542 0x15d44f8814d839e)) (q (w 0x18941c385951302 0xb843128217096e 0x18d400e86b50a0e 0x40c08087910596) (w 0xf6c01d862f0bb6 0x224c29241018f6e 0x4043c68107083e 0x9743db803b0c5e))) (q (q (w 0x141c27541018002 0x128c21886330d6a 0x40410882a31126 0x1edc01d862f0002) (w 0x2272080c2a10c6a 0x13c4f641038392 0x176c0e4862509b2 0x165435a81010c12)) (q (w 0xbcc3468556809f 0x20fc0274153803a 0xec31781530c4a 0xa8431a80b50b7e) (w 0x18242ed81c9058e 0x2e2027c6b50202 0x1ad4027853b058e 0x27cc00e86330e3e)))) (q (q (q (w 0xb1c01d862f016a 0x772027c1010c12 0x74126824f0442 0x1edc251804e8173) (w 0x40605a886c809f 0x188a0a9c3911275 0xb2c00e8153142e 0x18a431a82e10c4a)) (q (w 0x1144316800105ba 0x18bc05a85bf0202 0x20342ca41018076 0xb2c00e86350202) (w 0xec31782e10c4a 0x1ad40a841018542 0x2d44f9880482a3 0xa8c0c1899482a7))) (q (q (w 0x11b4090816f0a4a 0x401d862f08e6 0x2d44f986a68243 0x18ac09084a30c12) (w 0x11cc0a2815308a6 0x2d42df803b0c5e 0xfd40a841018202 0x18bc08084030c66)) (q (w 0xfd453941218076 0x9540de84030c66 0x18bc08084070546 0x95a0a8c0010076) (w 0x18920a9c0010f72 0x1cb41b584bd1552 0xa74311815300d2 0xa8c1fa8425052a))))) (q (q (q (w 0x100c31986b50c6a 0x101c0b485250542 0x404090815108ce 0x401d862f009e) (w 0x40622880e8809f 0x27cc150804f0c5a 0x2012027c0b50b7e 0x27cc027862b08a6)) (q (w 0x2752027c0b50b7e 0x18cc4a283af0546 0x18d405ac2c70a0e 0xec3178001009e) (w 0x742058a74809f 0xec3178635016a 0x1e12090c6090002 0x16543048635003a))) (q (q (w 0x13c090877103ae 0x23ba090c2110002 0xa8c01d862f02de 0x417a80010242) (w 0x5460b585948243 0xaec08484a905d9 0x1d041e0878d01ea 0x18a449a89f302ca)) (q (w 0x4027803b0c5e 0x48412c41538242 0x824037815082d7 0x54c09086350002) (w 0x2a3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,117660227911766),(1,954875282531164297),(2,16241279009),(6,66498447197157976588845200),(14,14362001441),(15,114910240563337),(18,1085492869622636697),(21,9150620989089882570849),(29,117659958911062),(32,516155),(34,1085493968396435631),(35,1121521666642116825),(39,133055269748822),(40,68010047175517434285293712),(43,702645114417717281),(46,1008923972597653593),(48,67077793128495),(50,8154023897061214609437),(51,136355683197048),(57,9150620989088137683041),(58,133605428519069),(66,8707921672960638042284),(68,8117486213078185050256),(69,106115020071056),(70,119309226336310),(72,117660630597718),(73,133056008134779),(74,10537345166),(78,10335994001),(89,264949393987766175309473579014),(90,8892294516661256429654),(91,194620672491619),(92,529877027052443789524046635056),(101,549916578125628597215060713394414268252194),(102,11677450286),(103,132506252443793),(106,1085468127255675049),(110,1013427026764472460),(111,9187298300608306823336),(112,8892384613396708196522),(113,766339072268365679193342763348224099478623042353416699938),(115,11745280145),(116,70376932360254),(117,128108541165735),(121,995365892903338016),(123,1026944424931360910),(125,4612122917624928018464),(126,1085489020795486384),(128,576527829693874223),(129,4464404833902378016800),(136,123616354679158742884614178),(137,1008889889078911009),(138,309521584070648515997811310680),(139,125359426863257),(144,1049456373606563926),(149,34760712756848120325087279),(150,5030567478077582940749641271345184),(156,100067437764751),(157,73450951463264431780536494),(163,117269494144196338226946082),(164,1026944424931295389),(166,4464634536726706446361),(168,70427825063806893074358358),(169,1049456373136015423),(170,576527830096863294),(181,8597146614783995674710),(184,132506654679185),(187,1116998272919207993),(189,136904500322524),(191,132506722246832),(192,8412557571359201657000),(195,75264524660127665212891353),(201,864776900026572833),(205,13959807051),(208,38690238422629056153649181),(217,4612231017210325721117),(219,8053997654),(220,8707921663066107158703),(221,57128644883333045166489750),(225,123617129618052973334986786),(236,1085494517749383337),(237,106115154485405),(239,102816753819818),(245,981870488995717147),(247,16644964481),(249,1116994424628682904),(251,851243555451494426),(252,549472143847866410),(253,74961665921321318558793817),(254,549472143847800858),(255,136902151209141),(258,869297544366473373),(261,106115422855338),(262,513463689807577113),(265,4722659249284775673885),(267,576514084792041504),(270,123617277192009961460531234),(277,16107708599),(278,106115422871725),(283,4501523517975896342554),(286,1080993118353195178),(287,9150675058121249792105),(290,698125018559299658),(302,16242262243),(303,4243188036150737166358),(311,936859779073761302),(315,8634112174271495725198),(316,9187564041576979726537),(317,132506721984685),(319,126458200146062),(321,128108541427911),(322,133056410091634),(323,129207314882761),(325,9150454359204419666040),(328,72846488431829688402452620),(329,14698127502),(333,129207784661197),(337,7896075762192170156118),(346,129206173704365),(349,1121521664494346412),(355,1572993),(356,128657491804302),(358,9150666047630171045977),(360,9150593984536695742522),(362,8929264525868018638935),(367,819750797277257782),(373,1085492868750647441),(374,74962293200719305290121384),(376,1117024664419237999),(378,12550848575),(382,1058471271456235674),(383,136902151151773),(384,1094495670428672187),(385,414381198463688733),(386,900817243528618121),(387,8634085138375918829601),(391,576514084792107040),(394,1026944424797118664),(400,4612231017210392879163),(401,1794201),(402,14765744338),(403,48384350765078),(404,31133049881313591041581081),(405,75264044981723106704490696),(407,120410080493719),(417,544999333096251417),(422,8892357587952935305373),(423,102816619511959),(424,129207314882773),(428,1035947225669828810),(429,13960265903),(430,1117015867454570648),(431,1089990965181923390),(432,15101296785),(434,1121521666642018508),(435,563003285641371677),(436,106115422945461),(437,549489738181591066),(438,549489187821797402),(439,74960522097089058780184728),(450,122408351372412926619615298),(452,1008911879848984609),(460,123160135155868),(461,1080969473349263407),(463,4722929499351238410332),(464,8929093430319905046642),(465,1080993118353318063),(466,1026926829993599151),(469,576514084792107088),(470,72846488431801645016768544),(471,136905372475561),(472,576514084523606048),(474,6789199049178161004692),(482,15705358563),(483,1859799),(484,136355885326525),(485,562985691509096496),(486,1085492868750590150),(487,1121521666642051276),(488,265742617940377622),(494,869297544366366874),(501,1261591),(504,133056142303399),(508,4464621029226359300121),(509,1026942225639629000),(512,517972787932512298),(516,9187564041576979701936),(519,1117024664621465768),(520,1080992019110232232),(521,1117020816129196200),(523,1080980472493310064),(525,6309335972843526832202),(529,136902151110825),(538,70376932360251),(539,14698373295),(542,8892393618398818992328),(545,8892375593004522021037),(546,72846414752964527391187113),(547,8670996655768476369050),(555,129206374768782),(556,2596450520792732915868402887098400),(558,1085496168560730313),(561,1121528814205984944),(572,123709823754385),(575,4280162600086766542898),(576,4243192539750297198647),(577,75264524664632914107613396),(580,15772377181),(581,15235178663),(585,9187564032779745763501),(586,1085497816351514805),(588,8412728729038447386824),(589,136355885498548),(590,134706416484532),(591,4612167953619255418909),(604,21270183535853054186399651973841756208),(620,544999333096521784),(623,70375925309487),(624,1080983769819603056),(627,38690090848697359412887599),(630,9150598488137800417432),(634,74962293182703810289180872),(637,563017031013376062),(639,123709555286161),(641,103916332499115),(642,136905037275306),(646,12885426239),(649,7084369463005371957271),(650,16107962497),(653,126458401571015),(654,103366643867802),(655,131957100691567),(656,15089887040847405711394),(657,3187043),(658,963869287847886934),(659,132504104698001),(660,14765744270),(661,98967590600828),(662,3350845),(663,563003285842886688),(664,14942313105852063088706),(665,15101173958),(666,4243165518152532975642),(667,15052993570294320398402),(668,869298094726357162),(670,129207985717422),(672,4243142982560129671193),(673,74962034905763282190729368),(674,74962293200719307437859016),(675,112162065580173),(676,106115422920874),(678,702640711069343769),(679,4612235521361185693788),(725,1026944424864284817),(728,8043645193034236903457),(733,1116991675178483832),(734,614076292168051130902690078742),(737,102816619511962),(738,1121521666642092241),(739,136905372737650),(740,74962293182698862218494160),(741,136351925100664),(742,8855301932278463569979),(744,16175112400),(761,4722659249833927507985),(783,4464630029828477083673),(796,105561304449086),(817,126458467934310),(833,1085492869623152793),(834,125359158403281),(835,128657491828878),(836,1058470170803527855),(837,131956831797359),(838,4722659247634904252433),(839,9150621011629736509529),(840,4612231017210728382493),(841,72846340947973834312122568),(843,6862625694617493258272),(844,1053968769125630127),(845,123709689503900),(846,132504104575133),(847,544971292731129894),(848,8670996659068152242384),(849,1026940026280878283),(850,1094503364862263450),(852,33249260347934903160397866),(853,4464621008333423632416),(854,581888342203132635405441499168),(855,142),(856,132506923581645),(857,562999985160208413),(859,128657491705979),(860,132506252288153),(861,131956831281259),(862,549505682375450686),(863,481917598943272974),(864,1121528813669064924),(865,896295497529737232),(866,15101288653),(867,1085492867475341489),(868,4722911480553876947000),(869,563013182722416702),(870,8412701696994047139994),(871,914316493377454108),(872,132506990739681),(873,1026944424864342170),(874,7651115062),(875,936852637952909448),(876,16175079640),(877,14429659278),(878,14429667481),(879,129206576586950),(880,1121521666642116812),(881,1433754),(882,508960090112655377),(883,563016481593212990),(884,4612122903329330561056),(885,132504104665257),(886,132506252411081),(887,14631256187),(888,65894352951990316872417342),(889,38690090632502035633012768),(890,576523981604741182),(891,436899197137412125),(892,2535581007851665260734022372622370),(893,1026944424931451089),(894,127008023118026),(897,1261721),(898,6789158507985220305040),(899,132506453704913),(900,1121521666642018461),(901,5050919227134362721644771410378929),(902,614073271218727776875710906400),(903,125359426797777),(904,123159933321309),(905,544988887132012576),(906,436899747295928349),(907,8486511180284925698087),(908,576529479162880062),(909,4243030392569378160662),(910,68009751991583457846370444),(911,9150548936445525671993),(912,127008626122806),(913,3800308533151081553942),(914,11745312918),(915,563017031751680062),(917,136904298954937),(919,11812593834),(920,4501523518525920698394),(921,4501523500931586908202),(922,1532057),(923,4501528034770401583191),(925,1058448728581857422),(926,1058448728581857446),(927,12550643862),(928,1085473625686343855),(929,1094504467595583658),(930,1794198),(931,4722929486155286315037),(932,133049564938337),(933,123709084893296),(934,16644833409),(935,8892389116998885998797),(936,131951596937240),(937,8412728724089906725062),(938,436896998114123801),(939,118759605084296),(940,136902151209113),(941,85766269542459),(942,63173495063074510966947928),(943,8929061886975671803965),(944,596757829582516451991780655280),(945,132506721984657),(946,9150670557827942449320),(947,15705260155),(948,644073574545883183),(949,1117018616703426774),(950,132505715417264),(951,131957100232815),(953,1053965465556877359),(954,1053965469784858720),(955,1085496717980590253),(956,13557612719),(957,1085493417230188590),(958,4464503913093844484121),(959,1085495067169652879),(960,1253518),(961,175),(962,4611978786491785805853),(963,1121521666642116753),(964,8855401009271242760281),(965,8043618171438351753274),(966,12617998506),(967,517946946456313882),(969,9187505493132019638417),(970,8892384587557446713513),(971,16242131067),(972,562999986166915101),(973,547235693948927766053132042305),(974,8486484158686758821927),(975,1761467),(977,517946396499173414),(978,1121528813467689153),(979,1058472370632261837),(980,1499293),(981,1532054),(982,72846414752945833545949355),(983,851282596570955932),(985,12953510016),(986,7651246166),(987,16242229475),(989,1794263),(990,9187564041576979865757),(991,1121528814071316649),(992,12617998490),(993,9150639008432972570679),(994,14698381499),(995,1053945129088696474),(997,562982942729912346),(998,1499290),(999,16175112417),(1000,1121528814205608112),(1002,616567892931504986278508372152),(1003,1053944579131490446),(1004,65893172346843405939556384),(1005,8265127745504016564378),(1006,806178421918326806),(1007,8597218666330316988586),(1008,1116976274834137143),(1009,8855121781696299016225),(1010,8855139796093801996316),(1011,118760209195161),(1012,9150639005139001606187),(1013,1080962878159519873),(1014,120960977617083),(1016,9187559518733214253185),(1017,1085496717980573866),(1018,33249260347934903093248014),(1019,8855504637700055998634),(1020,129207314866330),(1021,15772377275),(1022,15772377242),(1023,129207784661162),(1024,114910240571529),(1025,134703127920821),(1027,2040035),(1028,16175112368),(1029,133049564938353),(1031,463901001410535438),(1032,517946396499173398),(1033,599210131844018519090729189408),(1034,103915594293390),(1035,1026944424864219289),(1037,1085497268072218825),(1039,8929021365024385925136),(1040,120409074057386),(1041,680106771759169623),(1042,8928737577771030937632),(1043,136349844701274),(1044,4722659247634904195089),(1045,132506252443864),(1046,129207314825370),(1047,8486484144393913065499),(1048,1080959577744744497),(1049,132506252083345),(1050,106115489980561),(1051,68916852234211894783967389),(1052,15772385499),(1053,14765744330),(1054,132506252296390),(1056,576529479498580030),(1057,71032915325062643619332300),(1058,129207717552333),(1059,7084252354570109820987),(1060,4722911482203815600184),(1061,1085496168627699915),(1062,13960298671),(1063,123709555384531),(1064,74962293209726508034818248),(1065,1026944424662982860),(1066,132506990682288),(1067,1121521666642092236),(1068,1026942225639669902),(1070,1026944424528707788),(1071,20771641885501191638727450233615540258),(1072,123708548259985),(1073,1026944424931451080),(1075,37783433413509929845137437),(1076,12953493680),(1077,58335135417438933403500624),(1079,9150454358654328406168),(1080,1085492869623087313),(1081,15101264077),(1082,1117016417008984216),(1083,549505682576883774),(1085,1013422628717961364),(1086,12953518253),(1087,145),(1088,8855486600208983638160),(1089,1089973372995878974),(1090,7084391996402779259034),(1091,1085491219818741936),(1092,925807),(1097,1085497268072095913),(1100,563010433071145022),(1102,4464404833902378024992),(1103,120409141239986),(1105,8670992143371883397274),(1107,1085497268139204777),(1108,563012083009732682),(1109,1026944424662892697),(1110,132505110650929),(1111,596749967542681671561671606297),(1112,8892384613399460028624),(1115,1053941280395296874),(1118,13960265873),(1119,14765744333),(1120,1163291),(1121,73148276912643758413807648),(1124,16242262139),(1126,71031476294353117611524250),(1128,544971292731113504),(1129,95667846823982),(1130,7084252339176946802713),(1132,9187532497135450030186),(1133,4612194985665601798224),(1135,1058469622188777682),(1136,1466522),(1137,179),(1141,4722911482202070376473),(1142,1026926830597660840),(1145,1035945575999684808),(1146,1053962173532438726),(1147,544999334170386520),(1149,563016481593065532),(1151,1058448728716075162),(1152,4464548950739855573017),(1153,1022377595532795942),(1155,106115422896285),(1156,1049444828667314345),(1157,864790096045736000),(1158,4612231007314720849945),(1159,12617998493),(1160,123708816728209),(1162,1089999768120082543),(1163,15101239504),(1164,8486322025807343861928),(1165,596758433233301061579059953696),(1167,106114684625049),(1168,1228945),(1169,16175079644),(1170,810742502202212376),(1171,4612231017210325770269),(1172,2535600816102142132265419658395682),(1173,129207314808974),(1175,1080993118353580236),(1176,128658296397871),(1179,563012083009781840),(1180,837769594638655542),(1184,106114214731921),(1185,8855306451275415355536),(1186,132504104689837),(1187,1085496718383251629),(1193,4464634545524276068393),(1195,1094504467595583690),(1198,4612231017211802509404),(1200,7748434238013682426006),(1201,1085492869623152852),(1202,12214255662),(1203,1058452027854921882),(1204,1085492869623152855),(1205,83568655515672),(1207,132504104665233),(1208,436899197540114461),(1209,819754099772031030),(1211,1121521666105114777),(1212,136902151110809),(1213,1067478468093370536),(1214,106115490029721),(1215,134706416558269),(1216,106115020071065),(1217,7084346957107501006992),(1222,133603280773274),(1224,1261713),(1229,1761425),(1231,106115221594269),(1232,100063813394486),(1233,131957167767771),(1234,7121294492848293650486),(1236,1040428282691272873),(1237,7121294495598012334134),(1238,100063209373750),(1239,869296444452053046),(1240,16308289622),(1241,132504708784326),(1242,1103511113872875695),(1243,864795044317855900),(1244,864795044317896860),(1245,4612231017210728341529),(1246,752135226322731030),(1247,1253521),(1251,6530723931569323991072),(1255,8412728726838685819080),(1256,1026944424931426461),(1257,125359426830493),(1259,1085496717980688557),(1260,85768417288283),(1261,810742502202236986),(1263,74962293182682366792278184),(1264,9150548930945954291766),(1265,119857237205085),(1266,1761437),(1268,1089950282781990928),(1271,1013429777423040668),(1272,1117015867252736089),(1273,963870387493060671),(1274,12617998487),(1275,562985691509030944),(1277,8634085150470546735193),(1278,8929233021562488823895),(1280,8892199938323725557814),(1281,7121262966551994310710),(1282,1026944424796725402),(1283,1026944424864325847),(1284,6862873421734660751393),(1285,8412728729038447386839),(1286,563012083009585200),(1287,517963990832963606),(1288,563016481593032760),(1292,8633923006042299809964),(1294,508942495779250208),(1295,4722803382617142657056),(1296,9150675030637351862389),(1299,120406858768467),(1300,125359426764942),(1301,124806650757288),(1303,1090003059340124272),(1306,129205234262191),(1307,4612231017210392829981),(1310,986394433817034909),(1315,8671005662968670716104),(1316,1089970077414260850),(1317,1089973374606598168),(1320,4243215040154167599151),(1322,4243188036150669795353),(1323,128655343706227),(1324,8633913996085943459883),(1326,702645114417979425),(1327,1008905284121591904),(1328,1035926881885814886),(1330,5030488235405966308936566201245728),(1331,981863890114289680),(1332,38689795484596856615796783),(1333,6309281903255759478822),(1334,36573806464468972835561497),(1336,106115489964177),(1340,123315045737123898500644930),(1342,12550643857),(1343,1286297),(1344,11745312913),(1346,12953542813),(1350,562985691509096480),(1351,1026944424058912921),(1352,1085497267669303441),(1356,132506923409578),(1357,1085496717511073962),(1358,15101264017),(1360,8412728726288996737169),(1363,4612231007314721300512),(1365,1433627),(1368,131953878589552),(1369,4612230989720387510304),(1371,1035951624051933389),(1372,977344347165614102),(1373,702640713217089569),(1374,995412625906122888),(1376,752184154858643506),(1378,131956026073200),(1381,1026944424863801489),(1382,4501523500931586908186),(1383,544999334170386488),(1384,4612194960923368480800),(1386,10537345169),(1388,1053962166686457949),(1390,1026919682966642856),(1392,15704998011),(1394,1121528814071455913),(1395,1053944579600900150),(1398,16241868923),(1399,119856432111632),(1401,106115422855313),(1404,981886985562972214),(1405,1080962878159519856),(1406,981883686357368922),(1408,810742502202146832),(1410,869297544769216688),(1412,136902151053457),(1413,132504104657065),(1414,8486186877131357364311),(1416,8855139800492855271457),(1417,54408008319310178454085665),(1419,1058470171944370350),(1420,131953677680751),(1422,69518990556991509095972892),(1423,1053944575707963435),(1425,1085496168560468137),(1428,869297544768921628),(1429,810742502201974899),(1430,810742502202245148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1243c2873f0b29 0x740a88179035a 0x54c00086350bb6 0x54638f86090c66) (w 0x1284027416b82d6 0x1aa20b5c16b032f 0x3e43da819988a6 0x6162928185040e)) (q (w 0x11dc2ed815102d2 0x401d862f009e 0x3c40a281530242 0x4b2090c19702d6) (w 0x65c09080cd02ca 0x740a9816b028a 0xec3178635016a 0x234431941218002))) (q (q (w 0x740b286090942 0x13c01d862f0bb6 0xa8c0c2412d828a 0x11dc2ed816f02d2) (w 0x401d862f009e 0x4b42df89f3028a 0x54405c860882a3 0x176c0a2812d13e6)) (q (w 0xec3178635016a 0x1e6c18040b98002 0xbac17986250de2 0x2d431484730596) (w 0x62c027412d8aae 0x742f941518002 0x1dc1ee8609025a 0x85c27283870b2a)))) (q (q (q (w 0x134c31184730596 0x2d4027801d01d2 0x401d862f0c6a 0x114c12080b90242) (w 0x5fc31240b58bb6 0xec3178151016a 0x13c4d880b90242 0x2d63d680e0809f)) (q (w 0x48405a81090e5d 0x16fc05c803b0c5e 0x17b2000c001009e 0x175201dc5eb0a0e) (w 0xa7a027c04105ea 0xb0a05ac8f3054e 0x107447940b9854e 0x201c1e983c510a2))) (q (q (w 0x3b456e40e1878e 0x1d1a076c25904ae 0x142c2f641218a16 0x54610a81fc825b) (w 0x1b8a07dc0fb0bd9 0xc0a0a9c2fb048a 0x21f4163416b86fe 0x15403c8724830b)) (q (w 0x18140e485ee832f 0xd541fd83608357 0x218424c41b5953a 0xb120e2ca9d1596) (w 0x6d40ebc2e3002a 0x8241e48374836b 0x7762508487090a 0x26a210fc4c904a9))))) (q (q (q (q (w 0x10fc241424582c2 0x9f619a830e848f 0x92c14bc1c90509 0xa5e14b824e8497) (w 0x141c33b85c70cf9 0x3c016429f8a12 0xa863af824c805b 0xa8e0b4816f1491)) (q (w 0x7542f484a70cf9 0xb7634280fc857b 0xbae1878a27064d 0xc062c384cf0b05) (w 0xc0e0a489110dc1 0x3a4188c23b0a19 0x1e243274327858e 0xdfe084842686eb))) (q (q (w 0xe462fe84d50cd9 0x3821e0c16304b5 0xa6416b83cd07da 0x38613082670d62) (w 0x69c02082f50b71 0x1eca1e4c7830482 0x1cc42df43dd89ee 0x174c1c084fd0966)) (q (w 0x1bc2c584ad0b9e 0x16dc034807d0b82 0xf2446980410b72 0x13c1ee831087bf) (w 0xc463c183c907be 0x141c29543c981d2 0x19fa1efc5bb07bb 0x76c1ef429f853e)))) (q (q (q (w 0x3f41fd81690d36 0x1b641dc83590b92 0x1ecc3a682e10ba2 0x8ac25984a70962) (w 0xa2a07ec22b1616 0x19ca0edc22507ba 0x128c339422b8de6 0xf7625286728517)) (q (w 0x13621f3c3d712f5 0x12844644403866a 0x5b40f282528833 0x120e133874e88bf) (w 0xb1a204c2650811 0x1e9416344858fe2 0x6661208198890f 0x682039c51100e5))) (q (q (w 0x202416e41a18a2e 0x123e2e888b085bb 0x13d224bc4530fe9 0x3d4222449984c2) (w 0x38613480e0888b 0x299226ec50f09cd 0x146422c423b8476 0x90c163824c88b3)) (q (w 0x121624281ee89cb 0xb1a039c4b700e5 0x143c36441db83b6 0x906120849689cf) (w 0xe7a24bc2690931 0x143431c439f8a0e 0x13d64d085e48933 0xa2a0eec1dd0919)))))) (q (q (q (q (q (w 0x10dc3b3428b866a 0x2b8403e87c715c2 0x134434044378ece 0x1cbc066448d8ce6) (w 0x218c16e86ec89fb 0x145e03e86d28a23 0x146632285070c8d 0x14ee0ac881504b1)) (q (w 0xa4609181250521 0x5a412c812508e1 0x181428386068aaf 0x7ac28385a68aeb) (w 0x168a2d7c51900d6 0x17da2dcc5a90a12 0x17b22ddc65509aa 0x6ac2ea45bf89a6))) (q (q (w 0x163c11086068357 0x16fc3ce45c18eb6 0x10ba2dfc66301a2 0x2a722e4c42507ce) (w 0x1a6c17181d7139e 0x176e2e880248ba7 0x17ce2ea84db0bd1 0x186a304c9390bd9)) (q (w 0x1a14349461d89aa 0x3f400046238626 0x2942ad40918122 0x64e0c985990c1a) (w 0x18962c384d50ae1 0x189e2c784d50b51 0x2812314c4a115d9 0xbbc181407780ee)))) (q (q (q (w 0x214c55043038e12 0x1aca319c91110ba 0x112c32b463582fa 0xa2423584108c73) (w 0x180422485fe8513 0x184c11585e48823 0xdae035836a8457 0xe0b680030059)) (q (w 0x762016c339115d 0x2c742d3416d82de 0x3f417a41d98b46 0x1a4e258858c85eb) (w 0x13cc13880d307c1 0x194c058856681a7 0xf860f1836884e3 0x13a2123c267048d))) (q (q (w 0x2a42b944e98a16 0x16622b5c56b0af2 0xefc2fe46958142 0xa1c13646a78bfe) (w 0x5241dc428786a2 0x1aa602680e686a3 0x3a235ac61d0bdd 0x17bc28682c70c3a)) (q (w 0xb8c170839a8a1b 0x184422984988c3b 0x12440be847e8933 0x1b8626986bc8d93) (w 0x1b62378c3350e25 0x103e2078413051a 0x1bce2cf89270cd9 0xb842cf85db0af9))))) (q (q (q (q (w 0x1bfe34583268bb7 0x1c062bb84d30b0d 0xa741a78203065d 0x27d425688c90f2e) (w 0xcbe03f85c28407 0x1cc32a84cf0ca1 0x8d403384b1071e 0xddc28e81bb094e)) (q (w 0xcbc084810701fa 0x23243cb829d0406 0x12b43cb807f095a 0x20b2033c4ad15da) (w 0x19d2101c039006a 0xacc23a42358a16 0xcd4273432f855a 0x11d6257859e869f))) (q (q (w 0x12ec07145c38896 0xe7a071c1d103a6 0x163a0e8c3ab08b6 0x16442908b290432) (w 0x116c275821d032a 0x11542c4859b0fca 0x4420e9c0e5037a 0x4462758461032a)) (q (w 0x10ec494818f0195 0xe140e981110866 0x12f407283fd14f2 0x164c2c4859b11ee) (w 0x133c28783830922 0x3f40e1858c831f 0x4442c8843b0387 0xea453c80e312a6)))) (q (q (q (w 0x16242cd818f067a 0x1244267850f0b26 0x70c2c841118706 0x166c2c785c10432) (w 0x1b3c41d418f8b12 0xdec08884490387 0x143c260411193b2 0x11d20e9c5a70922)) (q (w 0x74c19a85951092 0x124428787110222 0x32a088c5990b4e 0x21241ff89290322) (w 0x1244267850f097e 0x7d411140cb8876 0x32c0718195031e 0x10e429b85310a5a))) (q (q (w 0x166c47d839f0876 0x12442a785930b12 0xcf42ca85c3099e 0x16642d383350676) (w 0x74425e40cb8222 0x143c2cc81110196 0x1652065c5a70922 0x2dc23d82f9095e)) (q (w 0x10ec49485210a7e 0x166c47d839f032a 0x12442a785930b12 0x210a071c0e5099e) (w 0x11ec17b88df0e1e 0x39636289a3077a 0x143c26080e30979 0x11540ec849111ee))))))) (q (q (q (q (q (q (w 0x165a071c5a70922 0x213c38740e581ca 0x14d42c741118b3a 0x5c04c806900f2) (w 0x1c3c08888df0b2e 0x11342c585a10b3a 0x153c19985c30b2a 0x169c26780cb0922)) (q (w 0x32c19983bb01c6 0x133c28780e901c6 0x1b9c2d340e38b4e 0x167436480e48223) (w 0x1a4c2ca8491099e 0x112c2cf84550b1e 0x109a072c4490b42 0x133c39b418f8fee))) (q (q (w 0x70c2cb41918922 0x28d40c783bd0322 0x170c2ca80e50212 0x1134224858b0b42) (w 0x32c071837b0222 0x192a065c5a708aa 0x129400040e3961a 0x15e43be865281cb)) (q (w 0x10741f941118bbe 0x1014139881b0586 0x70e54c826d0323 0x117424783e90ea5) (w 0xb8448b83b90386 0x4409c880f0cd2 0xb8436c83b910b2 0x4e62f481450cba)))) (q (q (q (w 0x233447f848b13ad 0x1e5c576807f0e7a 0x102c461867c83a3 0x76601b87aa83a7) (w 0x866464882d0f2d 0x22aa10ec4530f69 0x1fec3cb40938126 0x113418880e91192)) (q (w 0x3b2111c6770b9e 0x202c11141ff83fe 0x241c2d242238cee 0x1e5c1e442f98146) (w 0xb2c0e98472867b 0xc3a0e9c651042e 0xf24328821d13fa 0x8762e787350f2e))) (q (q (w 0x8741c1c37d0cfd 0x20f210ec6430ca2 0x206c13983858842 0x19a40ff84af09da) (w 0x444078225021a 0x21640a282a30272 0xb841dc83bb05ba 0x3f42f485cf0cba)) (q (w 0xa8e11189450e6a 0xa8c32882f90439 0x87639a858303b2 0x194417c838703a5) (w 0x28f42d287350b06 0x8241d0816f0cfe 0x74e111821d03b2 0xbf4203840d148d))))) (q (q (q (q (w 0x74c0bf82e10f8e 0x197410483a102de 0x74e10e822303b2 0x23240ecc1010ce1) (w 0x1f40e942238622 0xa7c32841d3843a 0x74e0e9821d8e92 0x155c0858139110d)) (q (w 0x113433b82e10db2 0x3a42e781d301fa 0x4e63cb8311043a 0x19a4251827d0cf9) (w 0x19fc1be83c908a6 0x87432187970b9e 0x4e600281390ca2 0xcf422984af0cd1))) (q (q (w 0x8742e781390c62 0xc443a488828273 0x1ae4431868283a7 0xe3413c88628547) (w 0x87411142798d82 0xbe603d87fc8447 0x1d241e441398272 0x173c09c822285fb)) (q (w 0xa74079883a8273 0x20e40ec40f39192 0xc44079830f06f6 0x185c05782c70b9e) (w 0xf22079c33f0272 0x3cc2c141d9858e 0x17a4194866881e7 0xc4425384a3036e)))) (q (q (q (w 0x19f409c86170b9e 0x762079c58301e6 0x27f410641b78272 0xe0c18783a70b06) (w 0x185c2c180af058e 0x3ce07986430272 0x185c0ecc1c70579 0x2ac2e782c70d1a)) (q (w 0x4e430b85830aca 0xb1c188824e841b 0x88e09c8617000a 0x194415ec8870db1) (w 0xbcc111814501e6 0x3ce10680f30ca2 0x173c0798a1d0ced 0x76409c8617000a))) (q (q (w 0x3ce09c86170b06 0x3c41f289830851 0xfec3a98623087e 0x1ae448b88ab05ba) (w 0x4e40da82e10776 0x114433884530cd2 0x3cc2e7844d0cee 0x47c0ba41d98cba)) (q (w 0xa6423882b9080e 0x20ac455843f0906 0x19a417081b503b2 0x113422986710cee) (w 0x4e42e7865d08a2 0x1974151417581e6 0x5d40db879701e6 0xe3c0d085a483b3)))))) (q (q (q (q (q (w 0x76433b8797000a 0x19fc2e781390c2e 0x24c1db8175036e 0x19740798175036e) (w 0x5d653f80f28127 0x16920d0c32301e5 0x8541108603121e 0x93409c86170422)) (q (w 0xb1c0ba8812836f 0x4e404980050ca2 0x6da049c67f0596 0xb1c30b80050622) (w 0x540cd41b78272 0x159439a86030f32 0x68432181b70296 0x185c2e781750b4a))) (q (q (w 0x19fc04980f30272 0x1e4079c6e30127 0x52e12686168273 0x185a0bac8c90791) (w 0x8741e4419b93ee 0x6de1f787768343 0x52e0a281650295 0x84410a82590c2d)) (q (w 0x3da0ecc4d503fa 0x52416d820d802e 0x29240cf887b001a 0x20d42d2815902ba) (w 0x84410d825904ae 0x88e049865d0f96 0x185a126c2e11451 0x1354111815182a2)))) (q (q (q (w 0xa7403883768447 0x85c1bd837d0c86 0x28343388813043a 0x59440f867705a6) (w 0x194410e8093028a 0x5440ec82430446 0xc440a5415189aa 0xa5c2f4414b8126)) (q (w 0x54433f41d98962 0x424111860282a3 0x180a10bc09301f2 0x24c18886ad151a) (w 0x20b2111c1c9000a 0xa5e3cb88c9007e 0x74c084807f041e 0x24c17e88c90f2e))) (q (q (w 0x1de41f8842e80ff 0xa740b5864283a7 0x5c0a181d3052a 0x14a4321416b8126) (w 0xb5438a897106f6 0x59425786170c62 0x245422480170cee 0x1fc049816b0ce2)) (q (w 0x5ae002882480ff 0x185c0b1808b0749 0x514049865d02d6 0x54407c807f0b4a) (w 0x1a4079407f800a 0x1fe09c860300fe 0x3e40028aab02a1 0x4e430180930e5e))))) (q (q (q (q (w 0x4f203fc07f01e7 0x3ac3bf4139836e 0x3ae39e873b0d12 0x50a0b5c2731365) (w 0x14ec10b823d07de 0x194433f80931182 0x50e049801700fe 0x185c25882230bd1)) (q (w 0x19f4287867f0286 0x19f20a1c6770946 0x28d404941b78446 0x874111861683a7) (w 0x17a40e983a10cfe 0x128c25882450cfa 0x74e0a180930212 0x92a0adc15b0271))) (q (q (w 0xb1c10880050622 0x88e25885e90c2e 0x8bc524840702fd 0x59403f86510d3a) (w 0x8f60a180930446 0x8f611e81d30465 0x21a411e810502b5 0x50c049822302ca)) (q (w 0x36412585e882b7 0x8740028311027a 0x1694301867f0436 0x56c0e982590c2e) (w 0x144436940d98126 0x85c034806b0c86 0x50c32e867f01b2 0x74c301807f0ca2)))) (q (q (q (w 0x23040a840d98b4a 0x1404980f9026e 0xa8430b413d8c06 0x3640a28165058e) (w 0x50c00280930622 0x5940cd40d983a6 0xb741a64151828a 0x3408281388337)) (q (w 0xedc133831705e6 0x19740cd89630772 0x1fc32881430126 0x19fc0a880d902b6) (w 0x74c30180050126 0x143c14240d98286 0x1124464831101d2 0x19c404981650cee))) (q (q (w 0x76206cc0f301b2 0x3cc0a280050622 0x36606c8617058e 0x1fc328829f02e9) (w 0x8fc3c9856481e7 0x197450688db02ae 0xb2c06c807f0ca2 0x19f41ab8582820b)) (q (w 0xc4412788d1038e 0xb1c03f8651000a 0xb6c32841398486 0x4e430b414380fe) (w 0x1bb43b6814502ca 0x4e6049807f0ca2 0x139a0a8c3a315d9 0xeec2c18333039e)))))))) (q (q (q (q (q (q (q (w 0x19dc1b2867d151e 0x197413081430272 0x364334807f0ca2 0x1edc0a880928273) (w 0x25a425a414381b2 0x6843cb88630286 0x1fc328865d096e 0x4e407981a701b2)) (q (w 0x18a408487fe8273 0x3cc06c87b70f2e 0x68409c867d0126 0xb0c42e828281e7) (w 0x11c43ef843f0842 0x24c32e816502fe 0x19441708915034e 0x3cc225867700fe))) (q (q (w 0x213209cc0d90cd2 0x19dc17080930842 0x1fc32886690896 0x11c20a1c0d9122a) (w 0x19441708143027a 0x19a4225867700fe 0x52c238413d81b2 0x194417084f3000a)) (q (w 0x3cc225867700fe 0x1f7a0a1c0d90cd2 0x271c239414b88ce 0xb8404981a70296) (w 0x112c33b807f0ca2 0x50c27980d90cd2 0x185c33f8215027a 0x1430180f30272)))) (q (q (q (w 0x77c3ea81b6827b 0x3ac0b08a49136a 0x4241bf89d70296 0x24c32e867f027a) (w 0x245427981a70f6e 0x19a4079844b0cee 0x185c03f865101b2 0xfe42c140eb8272)) (q (w 0x197442b88ab0cfa 0x364334807f0ca2 0x3ac2f480fd0c2e 0x55433b40f38666) (w 0xdc423483b88273 0x60441b88ff03a2 0x4241d1844101aa 0x1e5c576837f0d12))) (q (q (w 0x1944049865d1192 0x3f406c87b700fe 0x194206ac0eb0bd2 0x832084c07f0772) (w 0x24c03f86510cba 0xe8c30141098212 0x4140ab867113ee 0x112c07982e90aca)) (q (w 0x194400280930cee 0x3643db866900fe 0x3ac2f480fd0c2e 0x42417081090cfe) (w 0x194436c807f0ca2 0x364334813900fe 0x3ac2f480fd058e 0x1a82002c0d50622))))) (q (q (q (q (w 0x1344393407f8af6 0x15fc22783110b0e 0x12bc1a385850afa 0x35625580048127) (w 0x15ec387807f0125 0xe041b5407f8682 0x8e417a85728127 0xc7c4b580410ae2)) (q (w 0x36603f86d88083 0x2a72075ca4b01d1 0x53c26e40f380fe 0x15f43db83a30ada) (w 0x12442a7857f095e 0x161c2c080050602 0xedc1bd80d90956 0x3cc2a583bb0596))) (q (q (w 0x3ce252807f0b0a 0x15f422584ab01d5 0x143c0798041095e 0x12942c280d90b02) (w 0x36603689908083 0x15aa075c4a90009 0x3ce089824301b2 0x161a082c4a10009)) (q (w 0x1e3c00241098a16 0x42608485788273 0x179a088c7170221 0x95a09ec5810096) (w 0x171c23b825b0e16 0x19341ab82c703d2 0x19341ab83b7046a 0x12c0004143846a)))) (q (q (q (w 0x199406884a507a2 0x5f40a184a30afe 0xb1c07e85e50b8e 0x50e33782350c9a) (w 0x50c3f48507163d 0xda20a1c1270bfe 0xebc4a288b711b2 0x50c33a85070ce6)) (q (w 0x19d20a1c2c70cde 0x2c7a0a1c1430a12 0x50c07f85f70a16 0x31405f83de8297) (w 0xf7c0ed8538829f 0x25a4159847102de 0x25140a7885310e2 0xb1c1a3834103de))) (q (q (w 0x1524163415181f2 0x5bc222825a82ab 0x7bc4a2815507be 0x2bf20abc3b3058e) (w 0x24940258487141e 0x3f42e383af1402 0x2fc195415b858e 0x96c0c2815b0fd6)) (q (w 0xb1c07e80010666 0x55c1a983570766 0x55c26580f902a2 0xb1c0ab83e101f2) (w 0x5bc3ca415781f2 0xb1c0f7894507be 0x12c3918a6082b7 0x251449289730946)))))) (q (q (q (q (q (w 0xd5c16380fd09ee 0x6063ee820682eb 0x3f427b85e7027a 0x6020cdc1bd058e) (w 0x14242f685870096 0x5d43f582270336 0x6f40ad835703ce 0x544000815509ee)) (q (w 0x54607c82c701fa 0x248c3f580bf008d 0x61407c815702aa 0x5bc1ef404782a2) (w 0x96c0c2804703de 0x3e4163815502a2 0x133414483ba808f 0xb1c12b825b12fe))) (q (q (w 0x55602386d882a3 0x5444bf80f10999 0x82c242825b04ae 0x55e0f782c70946) (w 0x56e2b485090ac5 0x3f42f685090bcd 0x55c1db4175858e 0x5540f784a101f2)) (q (w 0xccc36c4047808e 0x72c06980b282ab 0x13dc02581af0382 0x34407f85f10bf2) (w 0x15c41ab86d88167 0x3fc2fe85750166 0x171c25186a701ca 0x2c7c2ba85090c02)))) (q (q (q (w 0xb1c07e804714b2 0x14aa023c14301fe 0xf84059ca5f0a16 0x1d341638945075e) (w 0x11e023814b0a2a 0x34e325850b0cd9 0x3962c385070b09 0x177a07fc2250165)) (q (w 0x89c07f412d825a 0x295432340ff858e 0x128450780048287 0xb1c07e812c8297) (w 0x60612b82c6825b 0x199a0cdc5090b0d 0xea0d0c66d0a12 0x181a01dc2c701fa))) (q (q (w 0x1d320dbc5f70a16 0x1cca0e0c2c715ca 0x11c08281cb89e2 0x6dc108812d0e9a) (w 0x34a0e8c1c101fe 0x9540a284a30332 0xb1c0e8874d03c6 0x87a0e9c12d008e)) (q (w 0x1d3420580b302d2 0x7660e981d1058e 0xf9c528878d036d 0x5a412a846f037a) (w 0x34c00281c10166 0x74c0ec84a30942 0x1d3409682c703a2 0x21a44ef83de8383))))) (q (q (q (q (w 0xf6c163891f12f2 0x7c40f9879483a3 0x21520e9c2c701fa 0x79c0e58973024a) (w 0x11c07e81d30b8e 0x67416382110382 0x74e25287608397 0x9e42ba83db0812)) (q (w 0x7040e585750bf6 0x72e163825b03a2 0x26403e868703a5 0x26ac06881350022) (w 0x3f427b84f303ce 0x7040e5825b07b6 0x5fa09ac2c7008e 0x96c09a81db01ea))) (q (q (w 0x70416381cb044e 0x19b4283866a826b 0x89c0ed8b230397 0x128c53041d1858e) (w 0x89c11281d1075e 0x1ccc2f141d1858e 0x13c42e384a30bfa 0x84402382c701fa)) (q (w 0x74e0e0813503a2 0x7f20ecc2e10579 0x13c41b782a30b5e 0x77e2ba82c701fa) (w 0x77c117823107bd 0x74c0e58b231012 0x11c163813503a2 0xb1a09ac2110382)))) (q (q (q (w 0x4d609a81d184b2 0x4414a82e10589 0x167c0e9c6bf0f32 0x19942fe8257045e) (w 0x5bc53081e30cda 0x128c09a814502d2 0x1e741b482c70382 0x298432b81e304f2)) (q (w 0x704251816902de 0x77e163813501fa 0x8bc2ea81d30b19 0x78c3ce8257044a) (w 0x179450085ed04f2 0x5140ef80d10bc2 0x3f40e084a3026a 0x13dc279812f058e))) (q (q (w 0x4be0238135028a 0x74e33a85070ce5 0x5a40b781db1431 0x238c09382c7026a) (w 0x1da442c41df825e 0x15d417086d90772 0x4bc0a781d303be 0x70409a814502d2)) (q (w 0x11dc25a412f858e 0x19d4284866e826b 0x74e28486408383 0x3f409e804b0335) (w 0x6820cdc175058e 0x12720efc0d10946 0xedc26683950942 0x1714163825b01e2))))))) (q (q (q (q (q (q (w 0x49c4a180bf0e12 0x7bc17f80190a2a 0x1c3a078c2c7025e 0x1c2412c811f01ba) (w 0x3c424280c30462 0x4bc28a81ef058e 0x7bc395851481bb 0x127c32040f1825e)) (q (w 0x40cd826e823f 0xd1c1a983b307f6 0x7bc16380fd0666 0x7f2105c12f0a2a) (w 0x18020fec60703d6 0x16e40e08509023e 0x7f408fc12f01ba 0x89c108804709e2))) (q (q (w 0x4bc06e82c7090a 0x145410583bb0df6 0x30c16381ef03d2 0x706078812f090a) (w 0x3c424280c30df5 0x7f609785150776 0x191c00085350209 0x47c252860703d6)) (q (w 0x30c07e820b03fa 0x7a4078837b090a 0xb1c09780dd03de 0x30c0e081ff040e) (w 0x7bc47182c7090a 0xecc19540f1825e 0x2fc28a81ef068e 0x49c09780f11286)))) (q (q (q (w 0x55a08fc2c70032 0x7bc08f810d0942 0x37412b82330a2a 0x3c44a180bd030a) (w 0xb1c00c8127025e 0x98413183ce81bb 0x7bc28a80bf01ba 0x49c09780f11286)) (q (w 0x2fc0bd82c70032 0xb1c00c80f11286 0x4bc28a81ef024e 0x2fc06187ea8033) (w 0x6640d040dd818a 0x5d40f780470946 0x121412d8145025e 0x542023c12f058e))) (q (q (w 0xb8c38e40f18946 0x29c40b381e90246 0x56c1638047030a 0x4bc28a81ef0032) (w 0xb1c00c815b1612 0x181a00cc12f03de 0x191a023c6010a12 0x77c1e8411f83a6)) (q (w 0x4140cd817502fa 0x2a7426488808247 0x1332097c127058e 0x1c3c0838319090a) (w 0x3741db83bb02ae 0x66c55c8019025e 0x3f42528001000a 0x11c250811f058e))))) (q (q (q (q (w 0x3f425280010246 0xe2c1e74047858e 0x11c06e817b071a 0x1b642638186808f) (w 0x6402381078f9e 0xf7c0f88184808f 0x4cc008824c8247 0x13dc2798869028a)) (q (w 0x11c0f780c5058e 0x4ce58282c6825f 0x54616381731521 0xaf20abc1731065) (w 0x13b20adc46508ce 0x21a423483bb0502 0x5ee16383f3095e 0x5f42ba8225040d))) (q (q (w 0x6b401d82c702f2 0x13dc42e80010096 0xb1a0c2c2c701fa 0x3140c24187892a) (w 0x14620c2c1870076 0xccc1868a0f06e6 0x258c4b483b70002 0x70a0c3c2c701fa)) (q (w 0x6406283130766 0x66424a83ba8333 0x10740c281a9030e 0x32406282c702f6) (w 0xec06881cb01ca 0x6421f8047025e 0x56c0bd40e582b6 0x6406480e5083e)))) (q (q (q (w 0x4bc01d80d10396 0x3440e580eb008e 0x396023812f0076 0x12bc434846b09d9) (w 0xec06881cb080a 0x39436882c7008e 0x48c02381ef025e 0x39602382c701fa)) (q (w 0x394163816f03b1 0xf7a023c04703de 0xb1c4a281db12fa 0x16bc09d813881cb) (w 0x25f44c088690422 0x3942ba803b024e 0x640f782a31126 0x224c1ef8047058e))) (q (q (w 0x215201dc1ef058e 0x7bc163803b02d2 0x396061814e8077 0x1f9c234886907bd) (w 0x39445582c7151e 0x4be0b7891e8247 0xec21f84410245 0x7bc023801901ca)) (q (w 0xf7c0f080508077 0x9b40a8831b058e 0x39409186831156 0x9ec16386b9025e) (w 0x6435c84130906 0x11c0f7812f0076 0x8c400403b858e 0x25e43f383bb0eae)))))) (q (q (q (q (q (w 0x11c01d81e906ae 0x78c4014023858e 0x142c31b403b858e 0x5a44a340478c8e) (w 0xebc05940e5858e 0x48e1638023034a 0xb1c0f381e30165 0x5bc01d80b28273)) (q (w 0x1314072813904aa 0x48c01182c70032 0xee00c84c501ca 0x34427b871b036d) (w 0x3fc0c04123825a 0x201c09388a7010a 0x6401182c70272 0xa1c5078046810b))) (q (q (w 0xf5c4bb81090096 0x400280e1010a 0x133419984a50942 0xec09c801901fa) (w 0xee01182c7025a 0x18c0844047898e 0x1240c0804b0346 0x8c0914085825a)) (q (w 0x119c535850481c3 0x2140708133028a 0x128425280050002 0xec20580b3008e) (w 0x4e425180d301a2 0x6407e84f709e6 0xee01182c7025a 0x6412a81190fe5)))) (q (q (q (w 0x240c163803b02d2 0x34407283f509e6 0x11040b4846301a6 0xb1c09680190076) (w 0x13cc48140478046 0x6dc3d18004810b 0x6f404289d70942 0xfd406980d1008e)) (q (w 0x5a422080e508c6 0x64163812d0076 0x1d3401185150046 0x7643a640198046) (w 0x6406681ef02ca 0x25e4011c2c709ee 0x68c028403b858e 0x14543f583570eb2))) (q (q (w 0x5940ae815902c6 0x6406681e90076 0xee01182c709ee 0x8c25080f1076d) (w 0x12c199814a808f 0x8c28a83470002 0x1460ba82c701fa 0x215c0288315023d)) (q (w 0x1214023835301ba 0x59428a815d02b2 0xb1c27b8019019a 0x3340b287510046) (w 0xec16384f70032 0x3f421180de8077 0xb1c27b8019019a 0xaea01dc03b0046))))) (q (q (q (q (w 0x8c12d82590232 0xb1c0b288090076 0x8e27b8019019a 0x742023c25b058d) (w 0x8c02384850232 0x4dc35740238076 0x6406680230076 0x8e074801989ee)) (q (w 0xd84134826b0739 0x134c340403b8ba6 0x62c46440478c8a 0x73437c4051886e) (w 0x2ce00c8718810b 0x34e2bf84d10b0d 0x29a206ec0f30ae5 0xac400640df8032))) (q (q (w 0x360cf819d011e 0x10d2070c1b30b41 0x1d0c00240e58032 0x3c600c884081d3) (w 0x1207fc4ad0009 0x62c00241098786 0x48e23b825c823f 0x922096c019049d)) (q (w 0x641d841338032 0x4ee00c830e8273 0x130a0a5c0190981 0x6425f414f8032) (w 0x56e184800482a3 0x13aa0bac01909dd 0x11dc24d417b8032 0x61623b87b68303)))) (q (q (q (w 0x1bd20c3c01911d5 0x255c002418b8032 0x1d603a80048333 0x120cdc019143d) (w 0x11dc4f4419d931a 0x69623b8a2e8343 0x137a0d4c4771441 0x6434641b78032)) (q (w 0x70e23b8aec8383 0xf22015c0190055 0x6438641cb8032 0x7463528004839b) (w 0x84a0e9c0191051 0x6411d41db8032 0x78e00c827c83bf 0x1e5a0f3c01905d5))) (q (q (w 0x11dc46441ef88ee 0x160ee800483fb 0xd7a0eec4770be5 0x8aa0ffc01908ee) (w 0x11dc10c42078032 0x83623b82968417 0x12e2080c0190201 0x173430040198032)) (q (w 0x105c31c826c8427 0x85e28f85c90532 0x25c00a806d0325 0x1c4409d42198136) (w 0x2ee05d87948437 0x3320a8c49102a1 0x33210ec50108a2 0x147c011421f8622))))))))) (q (q (q (q (q (q (q (q (w 0x89e1bd813a8447 0x8ae027808d0045 0x5ea11ac76f0045 0x11e42a8417b8862) (w 0xe1c51b4239813e 0x28c191856e8477 0x13c07885ec847b 0x13c01140f1811a)) (q (w 0x2c244d28258847f 0x502121c0af0bae 0x57e06b815f0026 0x17b449b83f71359) (w 0xfdc2f181990bca 0x179c1ab85eb10d6 0x15bc16582af054a 0x258c199808d01e2))) (q (q (w 0x178443982390772 0x17b20ccc58d04ce 0x179a11cc04f0166 0x96c4b7816305be) (w 0x2c00a8028848b 0x9140f089af1406 0x154419185dd0472 0x177c051856f014e)) (q (w 0x154416c858d0332 0x16340cc85df014e 0x26bc12282388017 0x66619185dd02ce) (w 0x179a124c44d09f9 0x464011824905ca 0x66412d8259135e 0xc8c2ee84d3009e)))) (q (q (q (w 0x16c49041998bda 0x96c12c89af0dae 0x914011405b8332 0x13c02d8167135e) (w 0x17b419185dd09a6 0x2ce05985dc80b7 0x17b4027836f0fda 0xedc2d5808d061a)) (q (w 0x28c2ef85e10f0e 0x59e2c6805b0ade 0x58c0c6885f0b6d 0x17ac0b381451406) (w 0x1e1c18585e70596 0x177c2d580cf0772 0x16b402d856f0146 0x16342f685e10bb2))) (q (q (w 0x15bc40b85de80b7 0x16c2a8809f014e 0x2e005858d0bc2 0x2c2ef823d0731) (w 0x71401d405b8b1a 0x59e02d85e1019f 0x3c406a810510e9 0x6660b3805b10e6)) (q (w 0x16c2f082e306c9 0xbbc00141c58332 0xec001c8630716 0x21a40e281f303e2) (w 0x16c00585e104b6 0x217a0b3c19902ce 0xe7418589170596 0x2c2f685d90b5a))))) (q (q (q (q (w 0x179c0a2819900b6 0x16dc501818d02e6 0x6362f5816702c6 0x151c1478015004d) (w 0x63443184ff05de 0x66402d800b0bc2 0x84357418d82ce 0x6640b3818d06ca)) (q (w 0x15ba0b3c05b0bc2 0x59c2a8809f0f02 0x234059418d8b1a 0x178454783bb071a) (w 0x27c2b785ed009e 0x2c02d81670aa2 0x13455e40b38b1a 0x1f9c00f836313de))) (q (q (w 0x17840598685031a 0x59c2a8809f0ade 0x7e2c6800b00b6 0x16c00f86fb0bb9) (w 0x2e2f0800b0166 0x178405480cf0bbd 0x2842b780a50aa2 0x2e2c6800b0bae)) (q (w 0x1dc2ee401f94fe 0x1784115860909a6 0x274a02dc00b0bda 0x16e02d800b0bc2) (w 0x16dc059c44d0045 0x13c27385e302be 0x6f42f589e513e2 0x8a430489a504b6)))) (q (q (q (w 0x1544501824310de 0x177c05785d7015a 0x2c00f856f00b6 0x57e304823e819f) (w 0x3d406787630bcd 0x90c437825b134a 0x2b42eb85511406 0x2c02d85df015e)) (q (w 0x962067c01f0ade 0x2c05785d7045e 0x59e067801f0ade 0x17ac2f6804f0dc1) (w 0x113400580cf05fe 0x5cc2f381630b6e 0x2bc2eb80ad0aa2 0x177c0b3801f0ade))) (q (q (w 0xa4c00d8086809f 0x13c2ee401b80e2 0x8bc4cf819f0036 0x2b40b385d70aa2) (w 0x15bc00585df015e 0x2812005c0cf003e 0x16c005401b80e2 0x177403b815e8017)) (q (w 0xeda00fc5e10472 0xb6c42e404f940e 0x13e0278149072e 0x16e04685e113a1) (w 0x7c02d808d076d 0x1c242e289d2803f 0x1de1fa814e80b7 0x8a046c2710c31)))))) (q (q (q (q (q (w 0x28242fb40cf88a6 0x15ec056855c82cf 0x2bc34a418d8c92 0x66446a860c8333) (w 0x27c2bb419981ba 0x16620e2c5590b2e 0x29742ad8579013e 0x2c040538b2c8457)) (q (w 0x163c05385528473 0x8fe26d80b2847b 0x192c30880a90b3d 0x159c05285a68487) (w 0x9262488186848b 0x92e30086f70b45 0x15e2126c1c70381 0xcdc090424f8492))) (q (q (w 0x1704423861a8243 0xf4c368821684bb 0xf5c1ea826b04ca 0x8c131c0c5017e) (w 0x30c05f80c51656 0xb2c0c6813884df 0xf5c1ea846d0ec6 0x85c01142718c92)) (q (w 0x9bc324833704e2 0x128c135826507a6 0x2fc06281051656 0x13340f4857b0186) (w 0x8a137c3d907aa 0xa540a942719656 0x449785c90c76 0x12c425780cd0cb2)))) (q (q (q (w 0x98c226844901d6 0x2fc13483d309f2 0x19620a9c455018a 0x134c268863b125e) (w 0x14ac13483d30046 0x115406280c3017e 0x1f3c32d415382a6 0x1dea0a9c31102a6)) (q (w 0x9941e9821708a6 0x2fc0618a6104d6 0x1ba42fd4263818a 0x2024066814506fe) (w 0x113c10b84530cb2 0xf5c135826507a6 0x298429581530c92 0x9f606280bf0186))) (q (q (w 0x128c0828b2b0046 0xa0e06280bf0186 0xf4c49788990c75 0x14ac0a9864904d2) (w 0x9a606180bf018a 0x192409c833304dd 0x30c252852502a6 0xa0c30780bf018a)) (q (w 0x22a414a88f284df 0x196c1348659077e 0x314530852b04ca 0x174416580c3017e) (w 0x183c131826f0596 0x41425184a50506 0x13a40ca808484d3 0xea419d8acf11f6))))) (q (q (q (q (w 0x16cc59581a911ee 0x30c05f852b0c42 0x196c1678661018a 0x54c32482cb0ba2) (w 0x19642688876810b 0x7ec297863b148e 0x994530808501aa 0x31406180bf0a56)) (q (w 0x174432d82690cc2 0x2160a986490596 0x14920cac27101d5 0x2cac35e426f8de2) (w 0x192406a826e8507 0x2fc134866102a6 0x192414180c3018a 0x2fc134866102a6))) (q (q (w 0x1782137c0c3018a 0x1b9c2954085810a 0x2fc06180c50cc2 0x3ac07f80848507) (w 0x216134826f0506 0x268c08a837d0c75 0x3ac257865903f6 0xf4c32d82170892)) (q (w 0x54c324826b04ca 0x31406180bf0a56 0x7ec38941158cc2 0xb2c05f80c3018a) (w 0xf5c1ea811508da 0x9be0a986490cc2 0x314131827d1215 0x9f604280c3017e)))) (q (q (q (w 0x21413e84af04dd 0x2a1429e408584d2 0x59411c821d0cb2 0x30c05f80c502e6) (w 0x9a640481530c92 0x15ec58080210129 0xd9c05780b10b3a 0x11b440482691216)) (q (w 0xf5c1ea811503f6 0x2fc29581530c92 0x8604280c50186 0x11b405882e51601) (w 0x31413182171216 0x30c05f826507a6 0x19241eb83d504d6 0x82058c08502a6))) (q (q (w 0x8605884a3095e 0x31406180bf0329 0x29fc0c640b18042 0x192440481730472) (w 0x31406180bf02a6 0x1b843244115810a 0x30c0a980210a56 0x63633080c5017e)) (q (w 0x29fc2bd81cf069d 0x3f42f081530c92 0x298429281150cb6 0x31405f80c30162) (w 0xc8c58941158cc2 0x3140c6863b022a 0x54c32480c3017e 0x1340314115810a))))))) (q (q (q (q (q (q (w 0x15ec03981ed0086 0x242c05480af0b3a 0x2fc062876b022a 0x2140a986490186) (w 0x2794042c0b10cc2 0x14c4ed80968163 0x2c42ce8387146e 0x17840d483430af6)) (q (w 0x198404284b301aa 0x2fc29581530c92 0x412042c0c50186 0x2fc062808504e2) (w 0x8618880210186 0x33a042c22904b1 0x20c427240b18622 0x30e0fe81ca817f))) (q (q (w 0x1a02062c4d10045 0x17042f7405d80ba 0x8408b40cf84ba 0x45e3778022822b) (w 0x88a0a9c68b0045 0x19c0e5418d8622 0x7b60108632832b 0xbb20fdc1c30045)) (q (w 0x10f210bc765087e 0x149c006808f056e 0x9840f8822f033e 0x8425280fd03e6) (w 0x2ec21f88a6801b 0x31a047c0f502de 0x23c00681e10d3a 0x84063400d8042)))) (q (q (q (w 0x95411882168177 0x5a44cf80ba833f 0x1bac25284af033e 0x102c063400d801a) (w 0x4d447984931096 0xb5c07e826704c2 0x87444c40c78042 0x297c45b8afd0a56)) (q (w 0xaa4238816502d2 0x13a20cfc31105ae 0x6a4295843106fa 0x110c2368a5f15fa) (w 0x128c0cf82c307d2 0xb5c0fe80c702da 0x4142a288f2818f 0x67e16b826101d6))) (q (q (w 0x31e0cf88bf018d 0xf8c515816908dd 0x23c12d419f9126 0x201c0cf86c70eca) (w 0x84063843f0d62 0x31e3ec85ec811f 0x23c11785270115 0xe4c05a400d801a)) (q (w 0xacc13082ad087a 0xfa41e6408f8042 0x11b41538267011e 0x23e01082b3055a) (w 0x109440383e310a1 0xab4153846d011e 0x84130800d0566 0x84136400d90e6))))) (q (q (q (q (w 0x2d601086a2811f 0x214a0cfc0210ea5 0x8445541a98042 0x85e010896883e7) (w 0x1c1a111c0210df5 0x841fd425d8042 0x99601088ec84c7 0x111a133c0210d99)) (q (w 0x8443142698042 0x526010814884d7 0x92136c0210575 0x8442e40258042) (w 0x6d601081b484df 0x145a076c02101d9 0x8431142718042 0xa0e010830284fb))) (q (q (w 0x3da123c021048d 0x841a840f78042 0xa2601082a2850b 0xa1a13cc02104f1) (w 0x843c342878042 0xa4e01086c0851f 0x1ef214bc02106c9 0x84001429f8042)) (q (w 0x13e010804e8007 0x274a00dc0210035 0x8402d42a18042 0x860108a0a80b7) (w 0x95c0a282110031 0x31200cc1bd04b6 0x42458b40c5889e 0x5860b081408547)))) (q (q (q (w 0x23a152c26b1055 0x582047c2730532 0x1f40e1416181ae 0x7bc0fe87f903de) (w 0x16a400d865484e7 0x2b82153c0a1015e 0x186c54280710ffa 0xc29542a9854e)) (q (w 0x9c45798225071a 0xa740eb40038f8a 0x19542b4800315c2 0xaa42d480a3013e) (w 0x2bba001c2a70c36 0x2a142d4809f0076 0x2bba138c0030dde 0x28405585a914fa))) (q (q (w 0xc37782710c36 0x16a4542861a84e3 0x9c432a80a3015e 0x1bfa001c0030dde) (w 0x49c0a94271824e 0x536248814c854f 0x18aa154c6290395 0xc440ff42ad81c6)) (q (w 0x1e341df841a83ff 0xc440d6419d833a 0x3ac416851e835b 0x1ec1888ab10046) (w 0x228c00242b182b6 0x56c1bc82b1023e 0x3ac1e242b380f6 0xac408f82b3000a)))))) (q (q (q (q (q (w 0x1802002c07b02b6 0x332158c66f036e 0x20b401b82b10e4a 0xac6188803f00f6) (w 0x20b411ac3110469 0x24241f942b380f6 0x57406b81410582 0x199c28f819c81af)) (q (w 0x35e337829501ae 0x8044d480c50ccd 0x8b457d815d01ae 0x8341bc867b0566) (w 0x48c33782b10306 0x1401f807b105a 0x1ec39240c58622 0x1dbc19340d7806e))) (q (q (w 0x83406280d7019a 0x1ec01f8005105a 0x6dc33740c58622 0x48e4de87d681af) (w 0x50618886bb0045 0x6140a089a30cdd 0x50600280670962 0x35a0aec0390e89)) (q (w 0x33403d815d105a 0x48a066c3110c02 0x20b439280170092 0x5f4066807b02ba) (w 0x33618880050c02 0x33606681410bcd 0x199c25188fb0cf1 0x20b4002866f0802)))) (q (q (q (w 0xde414a87ed06f6 0x83c07c821102ba 0x1ec06282090cf6 0x1c9405f4005819a) (w 0x316075868a817f 0x1a2a066c3550291 0x12c40c580d78f06 0xc44002864101fe)) (q (w 0x1427080e48247 0x18d407541418c02 0x1432081410d16 0x1e43c1867b0c02) (w 0x179c381806d0b46 0x71c0e941238246 0x3163c180c48283 0x16043d487550bcd))) (q (q (w 0x31431782fb0246 0xa820a4c0050c82 0x4f400286411572 0x314091806d0f9a) (w 0x4f631781490c9e 0x75c45e8917011d 0x23e345876f05c6 0x39c04741499502)) (q (w 0x27201ac149006a 0x97c125804900f2 0x48c01a864f06ea 0x1904062862f05f6) (w 0x2c6201ac13d000a 0x2fc30a408f832e 0x23c109831101fa 0x158c04f80fd00aa))))) (q (q (q (q (w 0xd42d181230b02 0x71c0ed408f827a 0x6f40fb8256817f 0x1ac05f86151022) (w 0x1ae2f38563013e 0x19e43c184a30d15 0x23c2f3867b0492 0x48c2c080c50c5e)) (q (w 0x69c025806a811f 0x12c400b827e80d7 0x179c1b682951632 0x1a403c860100d6) (w 0x4f42d18035011e 0x14320862f05f6 0x31427c81230b02 0x1e0c257868a806b))) (q (q (w 0xc445364035806a 0x14562802280d7 0x40a002c311006a 0x33408a40238622) (w 0xc440a940358542 0x2fe1888130811f 0x1392066c3110259 0xc4409940e78622)) (q (w 0x45618881ae8207 0x1b2a096c3110361 0xc4444e41318622 0x4f6188891a8267) (w 0x24020a4c311115d 0xc443be41538622 0x62e188845882bb 0x13ea0cbc3110399)))) (q (q (q (w 0xc44103419d8622 0x32e18880ca835f 0x442080c3110201 0xc4406f41118622) (w 0xb6188802c81bf 0x7ea059c3110165 0xc4411f41b18622 0x45e1888116836f)) (q (w 0x6b20e6c311054d 0xa7c14941ad82f2 0x76e07e836e83a7 0x19ca0fbc9310395) (w 0x179430985ff1566 0x295c0e541fb8cea 0xb2c03b84728403 0x88c1dd40778272))) (q (q (w 0x3dc1dc4207876e 0x242109c74b041b 0x2b42be4223895e 0x21a405d423f8abe) (w 0x11cc07a81f08497 0x3d60b2825b10d2 0x3f402c817103e1 0x5cc4b788690946)) (q (w 0x5c610f844d000a 0x264417280830051 0x1a2c0b98527002a 0xa44007417182e2) (w 0x5cc29384570052 0x2c442d0801505ca 0x874051805902e2 0x3e3c1821f089a)))))))) (q (q (q (q (q (q (w 0x16400780d90331 0x6840c3400f874e 0x2c040b784230ace 0x3ac4f2808b0002) (w 0x8fc07e800b0d3a 0x3c1c48a5d0ac6 0x1e0c10f844d08a6 0x3e1d38059015a)) (q (w 0x161c2bb86c902cd 0x108c10180850b0a 0x2ec04b80eb02de 0x22c036869d0002) (w 0xe9c2c0857d13ca 0x113407e800b001e 0x16610f8a7f08a6 0x3c02c8a7f0afd))) (q (q (w 0x11f202cc783043a 0xef4084817d0342 0x14ea042c7f309f2 0x2142b0821d002e) (w 0x5a412c81190ace 0x2b6397821c810b 0x2b42d0815101d1 0x21405385a70b52)) (q (w 0x8f409281190eca 0x9ec4a2825907ea 0x7840f4823902d2 0x4bc07e800b037a) (w 0x1c12042c05914ba 0x8e40d18a5d009a 0x21412d825702d2 0x21602c8a5d025e)))) (q (q (q (w 0x158a056c783043d 0x168a06cc0851112 0x21406c80a71112 0x13410c405980b2) (w 0xe9c02c800f01ba 0x87c226800480b3 0x13e411b40858f06 0x13404e806901d6)) (q (w 0xe9c00780dd0b62 0x5416282951256 0xb9445e8275003a 0x5404a8059010a) (w 0xe9c00780dd00b2 0x36610a8132813b 0x72a06ec00f0395 0x7d40d840e984e6))) (q (q (w 0x27944cd8a5c8213 0x4ce0208578825f 0x166404f899b0ab5 0x546097813313ca) (w 0x59e2a9809f0b1d 0x9ba0b8c1b101a9 0x167c17082750dbe 0x9ba0d0c5a30b42)) (q (w 0x158c36182e10a66 0x114c02781a1013e 0x49c18f844d043a 0x5bc37e840e8343) (w 0xd141a3827d04c6 0xb8436c8217057a 0x158c04f85a2837b 0x4cc0d0817083e3))))) (q (q (q (q (w 0x5c643f8151025e 0x6862b4809f0b51 0x159a0b8c79f02e1 0x32a101c5a7013e) (w 0x76c0b281f1146e 0x3540d084a50406 0x87c3cf804f02ce 0xdec097813302e2)) (q (w 0x32a10bc151076e 0x7c406a81c50366 0xee407a81a10042 0xd1c101879f02ce) (w 0x4bc09980fd009e 0x5440b8821f042e 0x85c196809a8043 0x158404f85a082cf))) (q (q (w 0x51409b8a0d0856 0x7c40b381a103b6 0xb2c17380b5055e 0xd041a381a90042) (w 0x4bc099804f042e 0x5c410f879f02a2 0x1ebc08c813e8043 0x20d40b1801303da)) (q (w 0x87c3cf80210782 0x168a010c15102e2 0x2a7205ac5a90196 0x32409640cb8692) (w 0x247c0f283b4825b 0xc12018c0310176 0x68c031805f0696 0x14c36d886904ae)))) (q (q (q (w 0x17e01081e1017a 0x95c12d811d0061 0x23a018c6dd00a6 0x18e12c816902b2) (w 0x181c3c5895d0bfd 0x109c091878f0c0a 0x94409281190eca 0x29fc05d80630422)) (q (w 0x12bc1e3879f0f76 0x79413986dd00d2 0x35402f803103d2 0x8601080fd0016) (w 0x1642018c50301d9 0x17e02b8555013e 0x1b6a031c6b70395 0x840cc8193002a))) (q (q (w 0x2c410f406993ca 0xa40778006811f 0x17c0204007804e 0xd2402f807e804f) (w 0x8401340418042 0x279402083ba8043 0xf415f8330804f 0x8402986db012e)) (q (w 0x1a401389e50082 0x6a415580068043 0x540eb83bb068a 0x8403482e30196) (w 0x44407821e800f 0x9e1f2842c8043 0x1adc01ec07b11c1 0x22da020c43700a2)))))) (q (q (q (q (q (w 0xc8c35b40519282 0x2a453f85a080a7 0x17e1d38613060e 0x17c117823100a1) (w 0x58c0b9823480a3 0x2445b81e104a6 0x17c028845f0082 0x10c03680868013)) (q (w 0x15fa004c0510012 0x26020800901ba 0x10400480590395 0x28c4df857e8013) (w 0x242d080a70ac2 0x4ec1918ad88013 0xa2c31640438012 0x67433a4051895e))) (q (q (w 0x87a029c1f500a6 0x10c02889310d32 0x10e02981f501fa 0x10e02187350bfd) (w 0x146004852f0ce9 0x2b840e540538c7e 0xe9c25289fa80bf 0x10c2bf833f0ce6)) (q (w 0x1fe0d6843680d3 0x58c33786e50ac1 0x952043c00902ca 0x27e116826504da) (w 0x46408d87d10e81 0x1efc04f8919021e 0x128c04380c30a3e 0x27e03480fd020a)))) (q (q (q (w 0x199427380770cdd 0x10c2bf81cf010e 0x27c33980fd0bca 0x1de257800900d2) (w 0x179402187550afd 0xbdc192408781fa 0x89c03b862d010e 0x14e02980690012)) (q (w 0x27ec2bf833f07b9 0x14e1d380530086 0x10640e584a31261 0x142029c053043e) (w 0x15fc0298673067e 0x124403a40518086 0x19d409d834306f6 0x179400480510c7e))) (q (q (w 0x14c339833f01fa 0x1462d080430afe 0x1fa034c49109b1 0xe1c33a4075839e) (w 0x19cc19f813b00a2 0x24021857f00a6 0x6bc456814e8087 0xb2c25b80430012)) (q (w 0x240c5866f0272 0x69c0fe80430c26 0x54c271840280a3 0x452029c1cb03aa) (w 0xb4434b40778192 0x112c2f1407f8bea 0x1fc2fb40878bce 0x27e559865480ff))))) (q (q (q (q (w 0x28e2b980250b21 0x2f62fb82d10a5d 0x183205cc0b911e9 0xeb2064c619154e) (w 0x32e248821502f6 0x88a06ec4af05a1 0x942d340ef866a 0x33c011410f8b0a)) (q (w 0x46e0b582a48047 0x52208ec2f10395 0x5140ec412385c2 0x4ce1c78838825f) (w 0x32a09bc37b0641 0x176c3254139899e 0x52624481e2827f 0x9aa0a7c0250b0d))) (q (q (w 0x19120a8c3b709fe 0x54e23e86470922 0x19142bb89bb0c8d 0xb84012854282b3) (w 0x19540d9859882c7 0x5a6143820682cf 0x544147835304d5 0x874004877482a3)) (q (w 0x10e021864c8013 0x72a0b8c0b10bc5 0x2adc0b44087810e 0x51401080f682d3) (w 0x16c15e83b901ea 0x123a010c2e101fa 0x9e41dc84ed051a 0xb8414481bd040e)))) (q (q (q (w 0x74c027816281eb 0x3dc1608358809f 0x6f436c83b90172 0xf421b40b985c2) (w 0x3de377803d85f2 0xbe43c1821d0085 0x167a0b1c0f70396 0x5ee31e85fd0d66)) (q (w 0x27940cd8a7f0559 0xdf42fe817d02f6 0x19aa0bdc63d0c96 0x5ec08287b503c6) (w 0x19b4325863d06fa 0x5ee3c1821f08a6 0x59429d81610495 0x340444161802e))) (q (w 0x264404b835d005e 0xdec4f1806d14fe 0x128c323805d0336 0x97c0ac400d895e) (w 0x29fc04b89f10092 0x17c09100da 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(1,68177975582745),(2,1966192),(3,1761313),(4,1053965469784858657),(5,12214255649),(6,596756922666759273188057423904),(7,61029405171737),(12,477882638597570294942603771961),(13,15101288605),(14,14362001441),(15,123707273224246),(16,72846082535895627020951607),(17,58035302232925687024902176),(18,132506251927705),(19,71335294376443485124878506),(21,1117019163707261025),(22,72845455022299458979495961),(23,5030592244737567328718760908169271),(24,869296994744909995),(26,15100780697),(29,123709689135249),(30,1794171),(32,1917051),(33,128657894416490),(34,1085493968396435631),(35,136354072584312),(39,1085496168158019741),(40,579392512634829883031243128887),(41,37783396470472290584764441),(43,702645114417717281),(44,79172287078433),(45,16711950493),(47,15704997998),(48,67077793128495),(49,128657491705966),(50,8154023897061214609437),(51,1499259),(52,4612231017210728611896),(53,4464575984431777832985),(57,126456119107681),(58,8633630235774381400086),(59,91812979466262),(63,74961665939354409704570912),(66,1966191),(67,1080990366620926006),(69,106115020071056),(70,9150593972439249518625),(71,11677941863),(72,14362820694),(73,4612235507614672707613),(74,10537345166),(78,8671010151717977989153),(79,67704310442866373810380832),(81,8892344059001573703704),(86,46),(88,8188125231),(89,8188207151),(90,1117024659453141020),(91,194620672491619),(92,8892384612299747049665),(93,12081004712),(94,614085967227491237387712282656),(95,495422350444281870),(97,15704416366),(98,16107061359),(99,8043600124601765904416),(100,614085966415559759875256352800),(101,4888575735319828703875573628756000),(102,35737886392352),(103,105565599793213),(105,128653062004760),(106,1761394),(107,16108011631),(108,4612230989720387518496),(110,9150625515231645474874),(111,508942496047759407),(112,579403091104753956401936293947),(113,8486511163792654278743),(114,8188182587),(115,35738154827808),(116,14429347950),(117,1892466),(118,106115490021547),(119,1040433776624935001),(120,119309226369078),(121,1008889883777048600),(122,1085496168158027969),(123,1523835),(125,55009703870691876067000352),(126,1581239),(127,1499250),(128,8188157999),(129,35738154893360),(130,2039922),(131,136905372819681),(132,7718420539),(135,9150670551773245308952),(136,614087780985137541250898649135),(137,1008889889078911009),(138,30790016876566),(139,14631256174),(141,8892371098751683199178),(142,1117024664419254392),(143,12550824050),(144,4612122915422146371609),(145,72846082211598514860064793),(149,34760712756848120325087279),(150,91812912316438),(151,16175079473),(152,68727195156545),(153,129207717552285),(154,1117019165787865203),(155,8154023897061214658619),(156,596749967690404270427043487776),(157,53332488683552),(158,72846488431799445993488416),(159,8892366527523834789912),(160,292764215503167505),(161,65891032479494859290763289),(163,117269494144196338226946082),(164,8670956069488847151136),(165,66528238829624),(166,37783396492990288788643865),(167,1085491215791521816),(168,136904298946705),(169,74961444146025529231491122),(170,16175079513),(171,132506252222609),(173,14698569842),(174,544983387358937113),(175,102266796097590),(176,132506654875823),(177,123160000733370),(179,67705601827569014437273659),(180,1058472371370549462),(181,132506654949577),(182,1085494517749522601),(184,1035927978041065519),(186,563017030879117372),(187,1116998272919207993),(189,69521499751073180222414880),(191,132506722246832),(192,136355884990579),(194,15436898419),(195,544999332425162777),(198,131957100691578),(199,1080993118353334442),(200,8892389116447989244070),(201,1008911880117420065),(202,1499246),(203,9150404799259365212192),(204,1008911880117485601),(205,436899747497443360),(207,1013426478351188166),(210,1080930438875078768),(213,9150449853955188408377),(216,12483190894),(217,4612231017210325721117),(218,15100747921),(219,63229502382127),(220,8707921663066107158703),(221,57128644883333045166489750),(222,132506252402881),(224,292764765259038737),(225,12483256435),(229,999534),(230,131956831371311),(232,1053945128820097138),(236,16175079600),(238,837769594504372278),(239,74960116079503923604742176),(243,66194370657973198062354454),(245,981870488995717147),(247,14630740083),(249,123709622419609),(251,128658296487983),(252,549472143847866410),(253,74962034757126900153139232),(254,15704481907),(255,14630674542),(256,128655343640686),(258,869297544366473373),(261,115459056689267),(262,15101198478),(265,123704588599408),(268,123158188441633),(269,8265123215509063139360),(271,1425454),(277,1008892088639684641),(285,4612231017210728374301),(287,8486186900221437157409),(288,463901001343385614),(289,8486511185786510819361),(290,9150287701274698194977),(291,1121528814138736845),(292,4612231017210057252889),(294,2398324453402418028561),(295,554643081393226736274107981879),(302,16174973137),(305,121510599155912),(307,986399382491603098),(308,1058466322378703002),(312,1080990367292014639),(315,8634112174271495725198),(318,1085495068377948360),(319,126458200146062),(321,136904298438801),(322,123709018407069),(323,129207314882764),(324,132506252435609),(331,136904298856652),(333,129207784661197),(337,8671010166566418759794),(340,16711630958),(346,129206173704365),(350,132506252345520),(356,128657491804302),(358,9150666047630171045977),(380,1925339),(407,1085495068377850032),(429,13960265903),(430,1117015867454570648),(450,8892398125847408066731),(452,1008911879848984609),(456,126456320450662),(460,123160135155868),(461,1080969473349263407),(485,562985691509096496),(501,1261591),(520,1080992565912526906),(529,136902151110825),(558,1085496168560730313),(575,4280162600086766542898),(576,4243192539750297198647),(582,136355146326136),(587,1117025214175879373),(588,1035933475599286319),(627,544997684231733304),(630,9150598488137800417432),(634,128655075270710),(646,105565599416384),(649,7084369463005371957271),(653,126458401571015),(654,103366643867802),(657,3187043),(659,132504104698001),(672,4243142982560129671193),(678,702640711069343769),(683,132505111371949),(733,123157785567328),(734,614076292168051130902690078742),(735,8486484158688973414439),(741,136351925100664),(772,102266796204086),(782,1013424828008767535),(783,4464630029828477083673),(786,102264782938136),(787,102265051373596),(788,16711630971),(817,126458467934310),(837,131956831797359),(839,9150621011629736509529),(840,4612231017210728382493),(845,123709689503900),(847,544971292731129894),(852,11745304721),(853,4464621008333423632416),(857,562999985160208413),(858,105565599522880),(860,132506252288153),(868,309521584070639497802768932919),(874,7651115062),(876,16175079640),(878,14429667481),(884,4612122903329330561056),(887,14631256187),(889,69518990556990958601986113),(896,119856968982552),(897,1261721),(904,123159933321309),(912,127008626122806),(914,11745312918),(922,1532057),(942,63173495063074510966947928),(951,131957100232815),(953,1053965465556877359),(961,175),(966,12617998506),(967,517946946456313882),(975,1761467),(979,1058472370632261837),(980,1499293),(992,12617998490),(993,9150639008432972570679),(995,1053945129088696474),(1003,1053944579131490446),(1005,8265127745504016564378),(1008,1116976274834137143),(1009,8855121781696299016225),(1020,129207314866330),(1022,15772377242),(1031,463901001410535438),(1040,120409074057386),(1041,680106771759169623),(1043,136349844701274),(1047,8486484144393913065499),(1053,14765744330),(1058,129207717552333),(1075,37783433413509929845137437),(1076,12953493680),(1087,145),(1090,7084391996402779259034),(1092,925807),(1097,1085497268072095913),(1103,120409141239986),(1153,1022377595532795942),(1158,4612231007314720849945),(1159,12617998493),(1163,15101239504),(1168,1228945),(1176,128658296397871),(1200,7748434238013682426006),(1202,12214255662),(1203,1058452027854921882),(1224,1261713),(1241,132504708784326),(1243,864795044317855900),(1244,864795044317896860),(1264,9150548930945954291766),(1265,119857237205085),(1272,1117015867252736089),(1275,562985691509030944),(1288,563016481593032760),(1294,508942495779250208),(1323,128655343706227),(1326,702645114417979425),(1328,1035926881885814886),(1331,981863890114289680),(1343,1286297),(1344,11745312913),(1346,12953542813),(1350,562985691509096480),(1357,1085496717511073962),(1363,4612231007314721300512),(1368,131953878589552),(1369,4612230989720387510304),(1373,702640713217089569),(1376,752184154858643506),(1378,131956026073200),(1382,4501523500931586908186),(1384,4612194960923368480800),(1386,10537345169),(1392,15704998011),(1395,1053944579600900150),(1399,119856432111632),(1404,981886985562972214),(1419,1058470171944370350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573322 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x17d4322823b0b2d 0x1acc55385a680bb 0xbc02e80bd02fa 0x12bc0b1800d0122) (w 0x166453f8578801b 0x195432981b30492 0x128c00685f70c6e 0x5ec07584af0122)) (q (w 0x3dc0e58163010a 0xbe04281ca801b 0x2be402ec783011d 0x340b180fd0bc6) (w 0xdf4390819a810b 0x58c2ee85df0bda 0x3604280fd001a 0xc601880c10215))) (q (q (w 0x5f40f7848102a5 0x226257868e810b 0x161a047c07b0ff1 0x20bc56640bd8286) (w 0x12e02580748183 0xe7203ac08913e1 0xee43d381f30042 0xb840de86d9122e)) (q (w 0xe740458a608043 0xee43d3816f0042 0x6f40ec8557122e 0x860ab82f905c2) (w 0xa5a044c0f50171 0x22205cc2e1048e 0xd405a40f7820e 0x19ec0c381b30b02)))) (q (q (q (w 0x180433c81a50c82 0x1e0c10f81ff089a 0x3ac17c84af0122 0x24609380da806b) (w 0x43205ac1270215 0x49c34540db824e 0x4e009821e820f 0x1dba00bc017043d)) (q (w 0x1f5c10f410b824e 0x50e392821e821b 0x87a0a9c35b043d 0x6e410f4045808a) (w 0x5660938b1682af 0x1f1a0b1c1270375 0x49c0e84165824e 0x5ee540821e82df))) (q (q (w 0xa8a0c5c6a9043d 0x58410f419d824e 0x26093800882c3 0x72018c1270061) (w 0x240c0ac401d800e 0x2b40838116824f 0x20c11941a185f2 0x21a40148471024a)) (q (w 0x264417281730a4e 0x1bbc02e4029802a 0x29fc2cf408385f2 0x192c2af823f014e) (w 0x68400680290106 0x29e06b81ca8107 0x10c228803d0395 0x11440318083015a))))) (q (q (q (q (w 0xf60418043015a 0xf407582f903fd 0x164411892080c7 0x1c320864f059a) (w 0x3ac17c800d003a 0x2b4031844d007a 0x49601480588107 0x29fc12741738bee)) (q (w 0x7409286530caa 0x59c31b4125801a 0xa402c81678ca6 0x18c0418173024a) (w 0xf4075800d05f2 0x72a014c03d0946 0xa4004804309ae 0xf2014c00d015a))) (q (q (w 0x32014c02901d6 0x3601480fd0016 0x3f42f1845312c9 0x17c17c81168053) (w 0x18e25180f6807b 0x20e01e88890c01 0xf406b80350019 0x434024812c806b)) (q (w 0xd408580170136 0x128c01e808302fa 0xd601e80d7018a 0x8601a80210019) (w 0x98c0cf843f004d 0x1b6435c81f304fa 0x9e17089170772 0x244013819109d9)))) (q (q (q (w 0xb840b0816d0062 0x8400680fd095e 0x38433a4021806a 0x13c31f85ff0ce6) (w 0x2240b080f508a2 0x3401e80350042 0x840758088804f 0x18c01a800d004e)) (q (w 0x17b2010c00d006a 0x175407883b700ca 0x114c0af40278b1a 0x3f401085e312ca) (w 0xc401380ea8063 0x3407e8021003e 0x128c01080fd0bd6 0x524000400d8062))) (q (q (w 0x29fc55d402181aa 0x9e05780f30316 0x2b2018c00d0a19 0x34308803108a6) (w 0xd6058866c8063 0xd455980b10bf9 0x1bba01ac031015a 0x69c01a81c30042)) (q (w 0x8404f85f68043 0x2b5412140218062 0x3cc0e5805908a6 0x840188027015e) (w 0x56c4b0403d801a 0x1a7c08a81790092 0x189c06880710392 0xf40e183910dde)))))) (q (q (q (q (q (w 0x2a405780f3004e 0x64a013c0210062 0x13e0c5803d94fe 0x44c0cc806d02f5) (w 0x16ec058860d009e 0x3401080270c96 0x9e02e866a8043 0x832010c0210b96)) (q (w 0xe72027c2e1002e 0xee448b8497050e 0x1ad2031c2e10db2 0x6c0114065801a) (w 0xd403286ef001a 0x49c37740238042 0xe4455880d107ee 0xd60568107014e))) (q (q (w 0x20e056800d0931 0x24609f80ab0abd 0x18c1068081002a 0xe9c041805d05c2) (w 0x17601080350046 0x6c31280a10c4d 0x17437780650512 0x6e0108023006a)) (q (w 0x8e00d85cb023a 0xd632280930b4d 0x2c4011804f0041 0x6c2e5801b0cd6) (w 0x1502010c2a90037 0x18a40534023838e 0x55c238405d8036 0x19621f82d70532)))) (q (q (q (w 0x11614e808f0089 0x8540fc81290dd1 0x1844325866d02fa 0x3405684530bfa) (w 0x414010801b0c52 0x25407940838036 0x3c00a86110486 0x2b4010805908a6)) (q (w 0x192a010c083001a 0x2b431480210162 0x19414b40218036 0x6c02e802105c2) (w 0x181c229813080bb 0x19600685fd0bde 0x1940e584530181 0x6140ac805b019e))) (q (q (w 0x8402e8629001a 0x6e00d81050036 0x860a7861f0c8d 0x1762d480a50ad1) (w 0x18142f786ab0c01 0x1852032c00d015a 0x2b426d800d0166 0x4ac072408380ca)) (q (w 0x2b40e484db019a 0x25604180650127 0x20c04a80610cf1 0x19603284db015a) (w 0x20e05680b30c01 0x190404ac3bd02b1 0x11340d2847f08fa 0x70c041817d0212))))) (q (q (q (q (w 0x196032801d015a 0x19430281b70cf1 0x5ac1334065815a 0x182c2c8829d00e2) (w 0x430d8aa70476 0x1940d3860d095e 0x3400d86190bde 0xa74143811a8107)) (q (w 0x61c051409f908a 0x124404f860b0366 0x12bc00080a38c36 0x69c2f786190106) (w 0x20e032800d0036 0x17dc06e80690c0d 0x34034c6050356 0x1c60388266814f))) (q (q (w 0x2a6c19782b50169 0x209c13487db07ca 0x5640b580711076 0x27da038c363053a) (w 0x212054c523028e 0x2a340df80a9016e 0x1a04257800100e2 0x29c04985b50cbe)) (q (w 0x6c1ed8415034e 0x1c6056808300ca 0x15c421f81f30db1 0x43038249027a) (w 0x6c0d384af05c2 0x20c0e4806500e2 0x33c0f5878e810b 0x409c800d0042)))) (q (q (q (w 0x21425782e1013e 0x20c032801b034e 0x1acc087408580e2 0x432286810046) (w 0x18140be84af013e 0x69c0418071010a 0x6c2011c0650036 0x1c600685f7013a)) (q (w 0x1b2423e80950c6d 0x7404e86550922 0x1c408484db02fa 0x3400d8023015a) (w 0x20c04e86528107 0x3400d80710212 0xccc50840718046 0x18140d586d90c0e))) (q (q (w 0x194038800d034e 0x8400a805c8107 0x8600e84550426 0x8424881550295) (w 0x7405181c9013e 0x940bb83ca8043 0x8340a28015048a 0x186434082e103b2)) (q (w 0x8c03880830042 0x3400d81a700ca 0x6c251801b01d6 0x8603d81428037) (w 0x802011c0bd0ca9 0xf41c440258036 0x432009c013007b 0x5f400b809b1582))))))) (q (q (q (q (q (q (w 0x9600d80250822 0x295c012810b0395 0x1dc08640258036 0x34009809b0092) (w 0x3ac0c640138036 0x9600d802515c2 0x1262b080a50b41 0x17a02ec145032d)) (q (w 0x62c046405f8036 0x4e00981c90fc2 0x6c02f89310159 0x4e006801280cb) (w 0x6c30984510159 0x1a2038c00d00be 0x1a60068065034e 0x19d433987c301b1))) (q (q (w 0x1c403480ad08a2 0x1a602f801b001a 0x3c02c818b0ae5 0x1a400480130c1a) (w 0x26006805f0036 0x2600480eb00c9 0x22007c45103f5 0x3c009c025009e)) (q (w 0x6c02f800d034e 0x13b40da8048801f 0x114430982e1050a 0x117400780070026) (w 0x19400d800d0012 0x194251805f004a 0x26a007c0870013 0x3c009c055002e)))) (q (q (q (w 0x244b2400f8386 0x82012c4b10037 0x12c4005402180aa 0x6c00780fe8093) (w 0x13e13b82c8801f 0x13a007c025001d 0x114007404f8966 0x1cc01a8680808b)) (q (w 0x9fc036829502ce 0x1fc02a8143002e 0x12cc00d8067008a 0x146c1dd40358036) (w 0xd417081530966 0x13a007c01b001e 0x5c00d800f0042 0x6c07f801b094e))) (q (q (w 0xb84106400f804a 0x3c009800a802f 0x2b442f6400f8012 0x175c2ea800b0bce) (w 0x4e007800d0012 0x3c00980670399 0x3c00481708027 0x6c00486088037)) (q (w 0x19b2010c1950037 0x192c17080ff0196 0x114c2fe866b00e6 0x19c009800f0042) (w 0x86200dc0310036 0x1ea4031402180aa 0x2c009800d0042 0x3c0fb80090036))))) (q (q (q (q (w 0x2400d800b00ce 0x175c0ee80608027 0x4a00dc009001a 0x4dc2f640218962) (w 0x342eb829d1076 0x31c00485eb0baa 0x242f5801301de 0x67407d85dc804b)) (q (w 0x342eb800f004a 0x242f5801301de 0x3601080090bbe 0x2b9c2f28101001d) (w 0x36010800d0012 0x3c400d86d90bcd 0x3ac004800d001e 0x12400984b10026))) (q (q (w 0x5c2006c0090026 0x24314800f0946 0x2600684a7001a 0x1852006c0b30009) (w 0xfac0f3400f8fc6 0x6e0c180088027 0x22010c2250011 0x1f40044025823e)) (q (w 0xd603780088063 0x22022c0790011 0x82400440498452 0x1661078008809f) (w 0x2202fc7350011 0x1f04004406192ce 0x19e3cf800880cb 0x22034c2050011)))) (q (q (q (w 0x58c004406d8a3a 0x1c6487800880df 0x22039c8850011 0x5940044077950a) (w 0x1ee0b7800880f3 0x2203ec78d0011 0x2084004407f913e 0x260c480088107)) (q (w 0x16342f6822101cd 0x177a00fc5d7003e 0x17ac2f6858d0d22 0x21e0c7807c810b) (w 0x10a046c0c90c15 0x23430d40438202 0x1be0378072811b 0x1ba039c03103fd))) (q (q (w 0x7fa037c0550f52 0x25606180938ffa 0x25203cc03700f1 0x17c03a407380e6) (w 0x299a03ac9e30276 0x27c40bb813b0382 0x114c03a899114fe 0x166203ac001011a)) (q (w 0x15e453f871110ce 0x177c32986550492 0x13e4251808d00ea 0x1d600080ad00e6) (w 0xdf40cd805f01c5 0x1d431e864b0cda 0x2b403984530ffa 0x14203ac0670002)))))) (q (q (q (q (q (w 0x128c3e18673066a 0x1d449887730bca 0x1cc22880670002 0xac3254051815a) (w 0x1cc22984a70962 0xae0228051015a 0xf604c80150079 0x15f2015c02b008a)) (q (w 0x19b4335868f029a 0x3a422980290c96 0x1b7405684a5095e 0x612014c0450056) (w 0x98414d826907da 0x972028c29d0fb6 0x2ec0c0816d063a 0x6e00d803f0066))) (q (q (w 0x224c21881750045 0x84401080850176 0x1134002801b009e 0x2b4251835d03fe) (w 0x7bc03080fd0002 0x1dc02887110732 0x6e01587030052 0x18f432580e30335)) (q (w 0x1c0c00d81ff08a6 0x405680510e22 0xac03b80fd0052 0x7f402180ac8037) (w 0x6e022802b0036 0x12404580ed00d1 0x264401b804d0456 0x11400d802b012e)))) (q (q (q (w 0x21c22089b68037 0x8e02c807d084e 0x18f2014c08f03fd 0x114c33586110de6) (w 0x12bc04784a50052 0x9342be4029815a 0x128c2f186110abe 0x16f4305402b815a)) (q (w 0x5fa019c5730a26 0x1f401189b907c6 0xfa41c2402380b2 0x174170817f08e2) (w 0xac09a80330046 0x114c22680050ffa 0x2b401480010126 0xca011c01b1322))) (q (q (w 0x19c108800103be 0x8c038805b0266 0x8e00d8991015a 0x8c004806f00d9) (w 0x8e0618009815a 0x15fc2b081410bc9 0x2b401184510c26 0xb2014c9910012)) (q (w 0x15fc316867305c2 0x8c228810b0c26 0x2401484b3094e 0x2602f801b015a) (w 0x108c0838145017d 0x6c05684a30172 0x13b4170800c8047 0xbe4105869b0046))))) (q (q (q (q (w 0x8402c80bb01f2 0x1940338039006e 0x44056806100ee 0x1e400d80970132) (w 0x3602f8097015a 0x16c2be854d0c21 0x17c4c8801b0946 0x3e402a800b0482)) (q (w 0x4404b803700b2 0x2b400680090132 0xe6c22680be8043 0x1084236400f801e) (w 0x13b4140828d1366 0x8400782e10db2 0xdc02c80f900be 0x44003801b015a))) (q (q (w 0x3400480970132 0x1e404b40099322 0x2602280ad0012 0x24075400d820a) (w 0x194c035864a801f 0x12c069401b8af2 0xa0c2cb4021891a 0x28405584d315de)) (q (w 0x13b2001c7010006 0x1c02b869b05e6 0x1fc08c80da800f 0x57400040238106) (w 0x3430c857301aa 0x175c007861101a2 0xa6056800901fe 0xbe41388a1d1589)))) (q (q (q (w 0x3c0068177015a 0xae014800901fe 0x198c380806b008d 0x2b4033800105f2) (w 0x2407f800f001a 0x19b4486863c805b 0xcc091864a8067 0xac056833900d6)) (q (w 0x9c03382f90002 0x3c0068029005a 0x15f2013c00901fe 0x2b401680270162) (w 0x4bc00f4027801e 0x114c36a80530bbe 0x15bc2f185eb0bda 0x34056802b004e))) (q (q (w 0xa400480ff001e 0x7da013c041003f 0x2b40078027003e 0xf401a8198803f) (w 0xc0a88056804f 0x7c013802900b6 0x1c042df815c8007 0x2b417c802b808e)) (q (w 0x2407f800b003a 0x104001800f003e 0x15c0a8803a8007 0x7c013802900b6) (w 0xe001802e8067 0x2040a2880f0121 0xb8415e8011002a 0xbe40018017000e)))))))) (q (q (q (q (w 0x2407f800b015a 0x7c01383a70052 0x8a001c033001e 0xc00480ad004a) (w 0x1c401d80568007 0xc00f80270052 0x187415e80048007 0x84408180df028a)) (q (w 0x9c01981770006 0x2b407f801f0052 0x8400040038012 0x3401680d501fa) (w 0x5a2002c0030012 0xac003c00901d6 0x3ac00680670002 0xc00480fd015a))) (q (q (w 0x3f400980008023 0x6c10d80310006 0x19c00089f1001e 0x1dc07e80ad001a) (w 0x1ec05640138006 0x18c0e640098012 0x3c0018077015a 0x1140044015801a)) (q (w 0x1400980150013 0x409085ec800b 0x16342b785df00ce 0xc07e8077000a) (w 0x13b41fb875c8003 0x1c031869b0bce 0x178c229800100ee 0x27842f5800f015a)))) (q (q (w 0x1400180fd001a 0x64273400780ce 0x13d404485e70866 0x17ac4f080070bca) (w 0x114c03385ed001a 0x14000800f0bc6 0x600180fd015a 0x2b4088887f14b9)) (q (w 0x3f40008077003a 0x16006800f0006 0x2c00280110029 0x2400180fd0002) (w 0xbe 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h69 h73 h79 h80 h95 h103 h123 h125 h126 h128 h143
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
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
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1478,Z2670,Z4061⟩,⟨Z671,(R u98 Z1827 98),(R (R Z2938 u59 59) u185 185),(R Z4167 u126 126)⟩,⟨Z1039,Z2096,(R u63 Z3245 63),Z1039⟩,⟨Z1262,Z2339,Z3936,Z1262⟩⟩,⟨⟨Z389,Z1516,Z2736,Z4088⟩,⟨Z789,(R u34 Z1916 34),(R u127 (R u123 Z3045 123) 127),Z789⟩,⟨(R u82 Z1115 82),Z2183,Z3328,(R u82 Z1115 82)⟩,⟨(R u82 Z1329 82),(R u63 Z2385 63),Z3956,(R u82 Z1329 82)⟩⟩,⟨⟨(R u73 Z455 73),(R u63 Z1571 63),Z2783,Z4129⟩,⟨(R u82 Z910 82),(R u103 Z1997 103),(R (R Z3094 u59 59) u188 188),(R u82 Z910 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2250,Z3794,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1397,Z2511,Z4024,Z1397⟩⟩,⟨⟨(R Z613 u80 80),(R u98 Z1735 98),(R Z2883 u184 184),Z4150⟩,⟨Z970,(R u103 Z2045 103),(R u63 Z3140 63),Z970⟩,⟨Z1215,Z2274,Z3913,Z1215⟩,⟨Z1432,(R (R Z2620 u59 59) u179 179),Z4043,Z1432⟩⟩⟩,⟨⟨⟨Z287,(R (R Z1496 u95 95) u125 125),Z2690,Z4068⟩,⟨(R Z719 u80 80),(R u98 Z1837 98),(R u123 Z2952 123),(R Z719 u80 80)⟩,⟨Z1064,(R u73 Z2109 73),(R u63 Z3266 63),Z1064⟩,⟨(R u73 Z1273 73),Z2348,Z3941,(R u73 Z1273 73)⟩⟩,⟨⟨(R Z403 u80 80),Z1529,(R Z2749 u119 119),Z4117⟩,⟨Z793,(R u98 Z1937 98),(R u127 (R u123 Z3055 123) 127),Z793⟩,⟨Z1133,(R (R Z2195 u59 59) u171 171),Z3496,Z1133⟩,⟨Z1349,Z2446,(R Z3960 u126 126),Z1349⟩⟩,⟨⟨Z512,(R Z1628 u160 160),(R u63 Z2808 63),Z4134⟩,⟨Z917,(R (R (R u103 Z2010 103) u111 111) u119 119),(R u123 Z3106 123),Z917⟩,⟨Z1187,Z2256,Z3868,Z1187⟩,⟨Z1401,(R (R Z2539 u81 81) u97 97),Z4028,Z1401⟩⟩,⟨⟨Z618,(R u98 Z1740 98),Z2901,Z4155⟩,⟨(R u82 Z998 82),Z2052,(R Z3198 u190 190),(R u82 Z998 82)⟩,⟨Z1223,(R Z2299 u173 173),(R Z3917 u126 126),Z1223⟩,⟨Z1439,(R u123 Z2628 123),Z4047,Z1439⟩⟩⟩,⟨⟨⟨Z300,Z1500,Z2696,Z4073⟩,⟨(R u79 Z761 79),(R u98 Z1841 98),Z2966,(R u79 Z761 79)⟩,⟨(R u18 Z1087 18),(R u98 Z2151 98),(R u63 Z3270 63),(R u18 Z1087 18)⟩,⟨(R u18 Z1293 18),Z2362,Z3946,(R u18 Z1293 18)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1540,Z2753,Z4121⟩,⟨Z797,(R u98 Z1944 98),(R u127 (R u123 Z3062 123) 127),Z797⟩,⟨(R Z1153 u151 151),(R Z2218 u111 111),Z3633,(R Z1153 u151 151)⟩,⟨(R (R Z1367 u59 59) u155 155),(R Z2460 u176 176),Z3997,(R (R Z1367 u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z544 79),Z1643,(R u63 Z2821 63),Z4138⟩,⟨Z935,Z2030,(R u63 Z3126 63),Z935⟩,⟨Z1197,Z2265,Z3901,Z1197⟩,⟨Z1407,(R u34 (R u18 Z2561 18) 34),Z4032,Z1407⟩⟩,⟨⟨(R u79 Z648 79),Z1766,(R (R Z2909 u119 119) u128 128),Z4159⟩,⟨(R u82 Z1009 82),Z2056,(R u63 Z3232 63),(R u82 Z1009 82)⟩,⟨Z1227,Z2311,Z3924,Z1227⟩,⟨Z1444,Z2636,Z4051,Z1444⟩⟩⟩,⟨⟨⟨Z353,Z1509,(R Z2722 u181 181),Z4077⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u103 Z1881 103),Z3001,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),(R u63 Z3274 63),(R u82 Z1107 82)⟩,⟨(R u82 Z1319 82),(R Z2378 u126 126),Z3952,(R u82 Z1319 82)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u63 Z1560 63),Z2767,Z4125⟩,⟨(R u18 (R Z900 u2 2) 18),Z1955,Z3086,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1161,Z2233,Z3756,Z1161⟩,⟨(R u123 Z1382 123),(R (R (R Z2485 u80 80) u111 111) u128 128),Z4018,(R u123 Z1382 123)⟩⟩,⟨⟨Z565,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2869,Z4144⟩,⟨Z961,(R u103 Z2041 103),(R u63 Z3136 63),Z961⟩,⟨Z1210,Z2269,Z3908,Z1210⟩,⟨Z1425,(R u98 (R u82 Z2587 82) 98),Z4036,Z1425⟩⟩,⟨⟨(R u79 (R u73 Z656 73) 79),Z1799,Z2919,Z4163⟩,⟨Z1023,Z2067,(R u63 Z3238 63),Z1023⟩,⟨Z1235,(R (R Z2328 u111 111) u125 125),Z3931,Z1235⟩,⟨(R Z1469 u157 157),Z2655,Z4057,(R Z1469 u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z1481,Z2678,Z4062⟩,⟨Z705,(R u98 Z1828 98),(R u123 Z2940 123),Z705⟩,⟨Z1051,(R u73 Z2097 73),(R u63 Z3246 63),Z1051⟩,⟨(R u73 Z1267 73),Z2341,Z3937,(R u73 Z1267 73)⟩⟩,⟨⟨Z398,Z1521,Z2745,Z4114⟩,⟨Z790,(R u34 Z1917 34),(R u127 (R u123 Z3049 123) 127),Z790⟩,⟨(R u82 Z1119 82),Z2188,Z3488,(R u82 Z1119 82)⟩,⟨(R u82 Z1331 82),(R u63 Z2388 63),Z3957,(R u82 Z1331 82)⟩⟩,⟨⟨(R u73 Z486 73),Z1606,Z2795,Z4130⟩,⟨(R u82 Z912 82),(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R Z3096 u59 59) u188 188),(R u82 Z912 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2253,Z3813,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1398,Z2525,Z4025,Z1398⟩⟩,⟨⟨(R Z614 u80 80),(R u98 Z1736 98),(R Z2884 u184 184),(R Z4152 u126 126)⟩,⟨(R u18 Z981 18),(R u103 Z2046 103),Z3184,(R u18 Z981 18)⟩,⟨Z1216,Z2276,Z3914,Z1216⟩,⟨Z1433,(R u123 Z2622 123),Z4044,Z1433⟩⟩⟩,⟨⟨⟨Z289,(R (R Z1497 u95 95) u125 125),Z2691,Z4069⟩,⟨(R Z720 u80 80),(R u98 Z1838 98),(R u123 Z2953 123),(R Z720 u80 80)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2117,(R u63 Z3267 63),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u73 Z1280 73),Z2356,Z3943,(R u73 Z1280 73)⟩⟩,⟨⟨(R Z404 u80 80),Z1532,(R (R Z2750 u119 119) u125 125),Z4118⟩,⟨Z794,(R u98 Z1938 98),(R u127 (R u123 Z3056 123) 127),Z794⟩,⟨Z1136,(R u123 Z2204 123),Z3559,Z1136⟩,⟨(R (R Z1363 u59 59) u155 155),(R Z2456 u176 176),Z3981,(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨Z522,(R Z1629 u160 160),(R u63 Z2811 63),Z4135⟩,⟨Z922,Z2011,(R u123 Z3107 123),Z922⟩,⟨Z1190,Z2258,Z3895,Z1190⟩,⟨Z1402,(R u34 (R u18 Z2551 18) 34),Z4029,Z1402⟩⟩,⟨⟨Z628,(R u98 Z1742 98),Z2904,Z4156⟩,⟨(R u82 Z1000 82),Z2053,(R Z3199 u190 190),(R u82 Z1000 82)⟩,⟨Z1224,(R Z2300 u173 173),Z3918,Z1224⟩,⟨Z1441,(R u123 Z2629 123),Z4048,Z1441⟩⟩⟩,⟨⟨⟨(R u79 Z334 79),Z1503,Z2697,Z4074⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1850,Z2969,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u18 Z1089 18),(R u98 Z2154 98),(R u63 Z3271 63),(R u18 Z1089 18)⟩,⟨(R u18 Z1297 18),Z2364,Z3947,(R u18 Z1297 18)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R Z1551 u126 126),Z2755,Z4122⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),(R u127 (R u123 Z3063 123) 127),(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1154 u151 151),Z2223,Z3635,(R Z1154 u151 151)⟩,⟨(R u123 Z1371 123),Z2472,Z4002,(R u123 Z1371 123)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z1653 u80 80) u95 95),(R u63 Z2824 63),Z4139⟩,⟨Z937,Z2031,(R u63 Z3127 63),Z937⟩,⟨Z1198,Z2266,Z3902,Z1198⟩,⟨Z1412,(R u98 (R u82 Z2577 82) 98),(R Z4033 u126 126),Z1412⟩⟩,⟨⟨(R u73 Z650 73),(R u103 Z1778 103),(R (R Z2910 u119 119) u128 128),Z4160⟩,⟨(R u82 Z1010 82),Z2057,(R u63 Z3234 63),(R u82 Z1010 82)⟩,⟨Z1228,(R (R Z2323 u111 111) u125 125),Z3925,Z1228⟩,⟨Z1445,(R Z2643 u119 119),Z4054,Z1445⟩⟩⟩,⟨⟨⟨Z382,Z1510,(R Z2726 u181 181),(R Z4078 u126 126)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1886,(R Z3013 u126 126),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R u98 Z2161 98),Z3317,(R u82 Z1109 82)⟩,⟨(R u82 Z1323 82),(R Z2379 u126 126),Z3953,(R u82 Z1323 82)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u63 Z1562 63),Z2768,Z4126⟩,⟨(R u82 Z906 82),(R u103 Z1985 103),Z3091,(R u82 Z906 82)⟩,⟨Z1167,Z2235,Z3765,Z1167⟩,⟨(R Z1388 u95 95),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4019,(R Z1388 u95 95)⟩⟩,⟨⟨Z599,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2871,Z4146⟩,⟨(R (R Z964 u67 67) u81 81),(R u103 Z2042 103),(R u63 Z3137 63),(R (R Z964 u67 67) u81 81)⟩,⟨Z1212,Z2270,Z3909,Z1212⟩,⟨Z1426,Z2594,Z4039,Z1426⟩⟩,⟨⟨(R u79 (R u73 Z657 73) 79),(R u34 Z1810 34),(R (R Z2933 u59 59) u185 185),(R Z4164 u126 126)⟩,⟨Z1027,Z2076,(R u63 Z3239 63),Z1027⟩,⟨Z1239,Z2329,Z3933,Z1239⟩,⟨(R Z1470 u157 157),Z2656,Z4058,(R Z1470 u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z1494 u95 95),Z2679,Z4063⟩,⟨Z707,(R u98 Z1829 98),(R u123 Z2941 123),Z707⟩,⟨Z1053,(R u73 Z2100 73),(R (R u63 (R Z3247 u59 59) 63) u191 191),Z1053⟩,⟨Z1268,Z2343,Z3938,Z1268⟩⟩,⟨⟨(R Z400 u80 80),Z1527,(R (R Z2747 u119 119) u125 125),Z4115⟩,⟨Z791,(R u98 Z1932 98),(R u127 (R u123 Z3050 123) 127),Z791⟩,⟨(R u82 Z1120 82),(R (R Z2191 u59 59) u171 171),Z3493,(R u82 Z1120 82)⟩,⟨(R u82 Z1332 82),(R u63 Z2394 63),Z3958,(R u82 Z1332 82)⟩⟩,⟨⟨(R u73 Z491 73),Z1607,(R Z2804 u126 126),Z4131⟩,⟨(R u82 Z914 82),(R (R (R u103 Z2008 103) u111 111) u119 119),(R u123 Z3099 123),(R u82 Z914 82)⟩,⟨Z1182,Z2254,Z3854,Z1182⟩,⟨Z1399,(R (R Z2537 u81 81) u97 97),Z4026,Z1399⟩⟩,⟨⟨(R Z616 u80 80),(R u98 Z1737 98),Z2897,Z4153⟩,⟨(R u18 Z985 18),(R u103 Z2047 103),Z3187,(R u18 Z985 18)⟩,⟨Z1217,Z2280,Z3915,Z1217⟩,⟨Z1437,Z2623,Z4045,Z1437⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z1498 u125 125),Z2692,Z4070⟩,⟨(R Z721 u80 80),(R u98 Z1839 98),(R Z2963 u125 125),(R Z721 u80 80)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2145 98),(R u63 Z3268 63),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1288,Z2357,Z3944,Z1288⟩⟩,⟨⟨(R Z405 u80 80),Z1534,(R Z2751 u125 125),Z4119⟩,⟨Z795,(R u98 Z1942 98),(R u127 (R u123 Z3057 123) 127),Z795⟩,⟨Z1142,(R u123 Z2206 123),Z3604,Z1142⟩,⟨(R (R Z1364 u59 59) u155 155),(R Z2458 u176 176),Z3983,(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨(R u79 (R u73 Z539 73) 79),(R Z1630 u160 160),(R u63 Z2815 63),Z4136⟩,⟨Z926,Z2027,(R Z3123 u128 128),Z926⟩,⟨Z1191,Z2261,Z3896,Z1191⟩,⟨Z1403,(R u34 (R u18 Z2557 18) 34),Z4030,Z1403⟩⟩,⟨⟨(R u79 (R u73 Z645 73) 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2906 u119 119) u128 128),(R Z4157 u126 126)⟩,⟨(R u82 Z1007 82),Z2054,(R Z3200 u190 190),(R u82 Z1007 82)⟩,⟨Z1225,(R Z2302 u173 173),Z3922,Z1225⟩,⟨Z1442,(R u123 Z2634 123),(R Z4049 u126 126),Z1442⟩⟩⟩,⟨⟨⟨(R u103 (R u79 Z335 79) 103),Z1504,Z2700,Z4075⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1852,Z2977,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u18 Z1094 18),(R u98 Z2157 98),(R u63 Z3272 63),(R u18 Z1094 18)⟩,⟨(R u18 Z1299 18),Z2368,Z3950,(R u18 Z1299 18)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R Z1552 u126 126),Z2761,(R Z4123 u126 126)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1949 98),(R u123 Z3068 123),(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1155 u151 151),Z2229,Z3639,(R Z1155 u151 151)⟩,⟨(R u123 Z1376 123),(R (R Z2482 u111 111) u128 128),Z4013,(R u123 Z1376 123)⟩⟩,⟨⟨(R u79 (R u73 Z550 73) 79),(R (R Z1654 u95 95) u128 128),Z2859,(R Z4140 u126 126)⟩,⟨Z948,(R u103 Z2039 103),(R u63 Z3128 63),Z948⟩,⟨Z1200,Z2267,Z3903,Z1200⟩,⟨Z1413,(R u98 (R u82 Z2583 82) 98),Z4034,Z1413⟩⟩,⟨⟨(R u73 Z651 73),(R u103 Z1789 103),(R Z2911 u128 128),(R Z4161 u126 126)⟩,⟨(R u82 Z1011 82),Z2063,(R u63 Z3235 63),(R u82 Z1011 82)⟩,⟨Z1229,(R (R Z2325 u111 111) u125 125),Z3929,Z1229⟩,⟨Z1447,Z2647,Z4055,Z1447⟩⟩⟩,⟨⟨⟨Z385,Z1513,Z2732,Z4081⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u103 Z1892 103),(R Z3016 u126 126),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),Z2166,Z3324,(R u82 Z1113 82)⟩,⟨(R u82 Z1325 82),(R Z2380 u126 126),Z3954,(R u82 Z1325 82)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u63 Z1566 63),Z2776,Z4127⟩,⟨(R u82 Z907 82),(R u103 Z1988 103),(R (R Z3092 u59 59) u188 188),(R u82 Z907 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2240,Z3773,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1394,Z2488,Z4020,Z1394⟩⟩,⟨⟨Z607,(R u34 (R u1 Z1669 1) 34),(R Z2880 u184 184),Z4148⟩,⟨(R (R Z966 u67 67) u81 81),(R u103 Z2043 103),(R u63 Z3138 63),(R (R Z966 u67 67) u81 81)⟩,⟨Z1213,Z2272,Z3911,Z1213⟩,⟨Z1427,(R (R Z2615 u59 59) u179 179),Z4040,Z1427⟩⟩,⟨⟨(R u79 Z660 79),(R u34 Z1811 34),(R (R Z2934 u59 59) u185 185),Z4165⟩,⟨Z1037,Z2091,(R u63 Z3240 63),Z1037⟩,⟨Z1248,Z2332,Z3934,Z1248⟩,⟨(R Z1471 u157 157),Z2664,Z4059,(R Z1471 u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1495 u95 95) u125 125),Z2680,(R Z4064 u126 126)⟩,⟨(R Z718 u80 80),(R u98 Z1836 98),(R u123 Z2942 123),(R Z718 u80 80)⟩,⟨Z1058,(R u73 Z2103 73),(R u63 Z3265 63),Z1058⟩,⟨(R u73 Z1271 73),Z2345,(R Z3939 u126 126),(R u73 Z1271 73)⟩⟩,⟨⟨(R Z401 u80 80),Z1528,(R (R Z2748 u119 119) u125 125),Z4116⟩,⟨Z792,(R u98 Z1936 98),(R u127 (R u123 Z3051 123) 127),Z792⟩,⟨Z1129,(R (R Z2193 u59 59) u171 171),Z3495,Z1129⟩,⟨Z1341,Z2435,Z3959,Z1341⟩⟩,⟨⟨Z498,Z1617,(R Z2805 u126 126),(R Z4132 u126 126)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R (R u103 Z2009 103) u111 111) u119 119),(R u123 Z3105 123),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1184,Z2255,Z3866,Z1184⟩,⟨Z1400,(R (R Z2538 u81 81) u97 97),Z4027,Z1400⟩⟩,⟨⟨(R Z617 u80 80),(R u98 Z1739 98),Z2898,Z4154⟩,⟨(R u82 Z997 82),Z2051,Z3195,(R u82 Z997 82)⟩,⟨Z1222,(R Z2297 u173 173),Z3916,Z1222⟩,⟨Z1438,Z2624,Z4046,Z1438⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1499 u95 95) u125 125),Z2695,Z4072⟩,⟨(R Z723 u80 80),(R u98 Z1840 98),Z2965,(R Z723 u80 80)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2148 98),(R u63 Z3269 63),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u18 Z1290 18),Z2359,Z3945,(R u18 Z1290 18)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1538,(R (R Z2752 u119 119) u125 125),Z4120⟩,⟨Z796,(R u98 Z1943 98),(R u127 (R u123 Z3061 123) 127),Z796⟩,⟨(R Z1151 u151 151),(R u123 Z2210 123),Z3613,(R Z1151 u151 151)⟩,⟨(R (R Z1366 u59 59) u155 155),(R Z2459 u176 176),Z3995,(R (R Z1366 u59 59) u155 155)⟩⟩,⟨⟨(R u73 Z542 73),(R Z1631 u160 160),(R u63 Z2817 63),Z4137⟩,⟨Z934,Z2028,(R u63 Z3125 63),Z934⟩,⟨Z1192,Z2262,Z3900,Z1192⟩,⟨Z1404,(R u34 (R u18 Z2560 18) 34),Z4031,Z1404⟩⟩,⟨⟨(R u79 Z647 79),Z1746,(R (R Z2907 u119 119) u128 128),Z4158⟩,⟨(R u82 Z1008 82),Z2055,(R Z3201 u190 190),(R u82 Z1008 82)⟩,⟨Z1226,Z2307,Z3923,Z1226⟩,⟨Z1443,(R u123 Z2635 123),Z4050,Z1443⟩⟩⟩,⟨⟨⟨(R u103 (R u79 Z346 79) 103),Z1507,(R Z2721 u181 181),Z4076⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u103 Z1880 103),Z2978,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R u98 Z2158 98),(R u63 Z3273 63),(R u82 Z1103 82)⟩,⟨(R u82 Z1316 82),Z2370,Z3951,(R u82 Z1316 82)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u63 Z1557 63),Z2762,Z4124⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1950 98),Z3071,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1158,Z2230,Z3641,Z1158⟩,⟨(R u123 Z1377 123),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4017,(R u123 Z1377 123)⟩⟩,⟨⟨(R u79 (R u73 Z551 73) 79),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2862,Z4142⟩,⟨Z950,(R u103 Z2040 103),(R u63 Z3135 63),Z950⟩,⟨Z1202,Z2268,Z3907,Z1202⟩,⟨Z1421,(R u98 (R u82 Z2586 82) 98),Z4035,Z1421⟩⟩,⟨⟨Z654,(R (R Z1796 u67 67) u97 97),Z2912,Z4162⟩,⟨(R u82 Z1012 82),Z2064,(R u63 Z3236 63),(R u82 Z1012 82)⟩,⟨Z1231,(R (R Z2326 u111 111) u125 125),Z3930,Z1231⟩,⟨Z1452,Z2652,Z4056,Z1452⟩⟩⟩,⟨⟨⟨Z386,Z1515,Z2733,Z4083⟩,⟨Z788,(R (R Z1903 u69 69) u97 97),(R Z3017 u126 126),Z788⟩,⟨(R u82 Z1114 82),Z2170,Z3325,(R u82 Z1114 82)⟩,⟨(R u82 Z1328 82),(R Z2381 u126 126),Z3955,(R u82 Z1328 82)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u63 Z1568 63),Z2782,Z4128⟩,⟨(R u82 Z909 82),(R u103 Z1991 103),(R (R Z3093 u59 59) u188 188),(R u82 Z909 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2242,Z3774,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1395,Z2499,Z4023,Z1395⟩⟩,⟨⟨(R Z612 u80 80),(R u34 (R Z1729 u2 2) 34),(R Z2881 u184 184),Z4149⟩,⟨(R (R Z967 u67 67) u81 81),(R u103 Z2044 103),(R u63 Z3139 63),(R (R Z967 u67 67) u81 81)⟩,⟨Z1214,Z2273,Z3912,Z1214⟩,⟨Z1430,(R (R Z2616 u59 59) u179 179),Z4041,Z1430⟩⟩,⟨⟨(R u73 Z663 73),(R u98 Z1826 98),(R (R Z2935 u59 59) u185 185),(R Z4166 u126 126)⟩,⟨Z1038,(R u73 Z2094 73),(R u63 Z3244 63),Z1038⟩,⟨(R Z1260 u9 9),Z2333,Z3935,(R Z1260 u9 9)⟩,⟨(R Z1473 u157 157),Z2665,Z4060,(R Z1473 u157 157)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
