import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2076578 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 100065759117336) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53328528793629) (lf 175926222979104) (lf 1908841)) (node (node (lf 918828892453707914) (lf 1335386) (lf 918828892453707914) (lf 918828892453707914)) (lf 1384489) (lf 128656686547147) (lf 134706483585203)) (node (node (lf 12013756563) (lf 13825065027) (lf 12013756563) (lf 12013756563)) (lf 62125695688721) (lf 47834460741651) (lf 3522841)) (node (lf 7969822186296669536392) (lf 101167352135846) (lf 136903762026649) (lf 3277145))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (lf 88521357631641) (lf 1876173) (lf 8855486620552901755048)) (node (node (lf 96216999387275) (lf 11677679662) (lf 96216999387275) (lf 96216999387275)) (lf 32438747504683) (lf 14027432077) (lf 9150688575524852891828)) (node (node (lf 17044108140551) (lf 131955220676686) (lf 17044108140551) (lf 17044108140551)) (lf 132504104607913) (lf 6241820693) (lf 3211559)) (node (lf 50029859659787) (lf 101717107974297) (lf 53332555817037) (lf 3506535))) (node (node (node (lf 900803498022609030) (lf 136349911810076) (lf 900803498022609030) (lf 900803498022609030)) (lf 1400995) (lf 127008023044231) (lf 1941613)) (node (node (lf 7600842271574581174410) (lf 12214640694) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 3020251149) (lf 13893198023) (lf 942139)) (node (node (lf 100615985504407) (lf 15704342618) (lf 100615985504407) (lf 100615985504407)) (lf 133603213631667) (lf 1540279456911376406) (lf 3350935)) (node (lf 10478164982626875817996) (lf 9150449853405433594024) (lf 12986944727638820388896) (lf 3375481))) (node (node (node (lf 11476885643) (lf 133051511095326) (lf 11476885643) (lf 11476885643)) (lf 56628540203047) (lf 13490512009) (lf 1657386792259289136)) (node (node (lf 7674638256168252850312) (lf 128655343566906) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1360113478899384334) (lf 62128917192721) (lf 3449251)) (node (node (lf 1253401) (lf 16644874360) (lf 1253401) (lf 1253401)) (lf 1515701) (lf 53332287348809) (lf 3375433)) (node (lf 1288047087694594070) (lf 1581243) (lf 1941733) (lf 105562780467216)))) (node (node (node (node (lf 1204363) (lf 113259898847256) (lf 1204363) (lf 1204363)) (lf 35736342749201) (lf 12953460897) (lf 66528037642313)) (node (node (lf 25840603766799) (lf 15704809578) (lf 25840603766799) (lf 25840603766799)) (lf 11879653543) (lf 6241755211) (lf 134156727763122)) (node (node (lf 1220629) (lf 15435874371) (lf 1220629) (lf 1220629)) (lf 106114751783085) (lf 102158438020455122562727954) (lf 3522845)) (node (lf 17044376608787) (lf 1515577) (lf 1117012018828214424) (lf 3375457))) (node (node (node (lf 13355835527) (lf 105563585773596) (lf 13355835527) (lf 13355835527)) (lf 106113677910161) (lf 47834058006599) (lf 7315742819)) (node (node (lf 113809185431687) (lf 126455514972206) (lf 113809185431687) (lf 113809185431687)) (lf 102816082665643) (lf 8707854109071898132620) (lf 1693419988130267192)) (node (node (lf 30238650327059) (lf 14362083414) (lf 30238650327059) (lf 30238650327059)) (lf 8855301943827497320616) (lf 16443416787) (lf 3440943)) (node (lf 87421711769739) (lf 136902151184567) (lf 53332555702301) (lf 3309933))) (node (node (node (lf 1812062219) (lf 102265185058846) (lf 1812062219) (lf 1812062219)) (lf 10773348927599370633250) (lf 1035945575462789254) (lf 132507057873069)) (node (node (lf 18143082831881) (lf 131953610063926) (lf 18143082831881) (lf 18143082831881)) (lf 1417387) (lf 1712209) (lf 16443613405)) (node (node (lf 118209782161559) (lf 827488) (lf 118209782161559) (lf 118209782161559)) (lf 8929043885775664726162) (lf 119311441748119) (lf 3473729)) (node (lf 121506572230805) (lf 1531963) (lf 1859683) (lf 3539321))) (node (node (node (lf 1155085) (lf 12214255651) (lf 1155085) (lf 1155085)) (lf 96218610196615) (lf 15638143177) (lf 132506789224625)) (node (node (lf 1812127763) (lf 12885450816) (lf 1812127763) (lf 1812127763)) (lf 97318524477583) (lf 114912858284177) (lf 3383707)) (node (node (lf 84122774184073) (lf 136354877866086) (lf 84122774184073) (lf 84122774184073)) (lf 16443154581) (lf 66526426882073) (lf 3359055)) (node (lf 88521357615255) (lf 1532077) (lf 1612345848116297798) (lf 9664413712)))) (node (node (node (node (lf 1105927) (lf 15369175064) (lf 1105927) (lf 1105927)) (lf 53328528777241) (lf 680003) (lf 136904835915977)) (node (node (lf 43432789794827) (lf 16643981347) (lf 43432789794827) (lf 43432789794827)) (lf 12416589993) (lf 7315628109) (lf 16712114419)) (node (node (lf 99516339658901) (lf 16643981379) (lf 99516339658901) (lf 99516339658901)) (lf 97318524493969) (lf 117661972979858) (lf 3473695)) (node (lf 32437539397651) (lf 66524816023607) (lf 51133398212635) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 10469720092) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 725166411895472272) (lf 56630687883271) (lf 130307900334251)) (node (node (lf 113810124955787) (lf 136351119769646) (lf 113810124955787) (lf 113810124955787)) (lf 129204227498123) (lf 1504246261309063182) (lf 136904835801273)) (node (node (lf 47830836371463) (lf 128657222615126) (lf 47830836371463) (lf 47830836371463)) (lf 32439284441139) (lf 14564368533) (lf 3309875)) (node (lf 102815008776339) (lf 106115288703129) (lf 121510263619740) (lf 3441009))) (node (node (node (lf 5033385995) (lf 117658348077086) (lf 5033385995) (lf 5033385995)) (lf 1417385) (lf 5973352521) (lf 16175177901)) (node (node (lf 97317584773261) (lf 12482797626) (lf 97317584773261) (lf 97317584773261)) (lf 1417357) (lf 62127843434569) (lf 16376496348)) (node (node (lf 118209782210711) (lf 16107044960) (lf 118209782210711) (lf 118209782210711)) (lf 7852171315) (lf 14430134471) (lf 3178821)) (node (lf 10805813389) (lf 1414162721943142426) (lf 1089997568963535010) (lf 3383707))) (node (node (node (lf 9887797121271134789642) (lf 12885426211) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 127004935774343) (lf 1663051) (lf 132506722107568)) (node (node (lf 5570453523) (lf 12885688384) (lf 5570453523) (lf 5570453523)) (lf 96768768655502) (lf 1080978823360118984) (lf 3293453)) (node (node (lf 101715631349911) (lf 133057014022256) (lf 101715631349911) (lf 101715631349911)) (lf 1396146674501828646) (lf 66526963769369) (lf 3539279)) (node (lf 10671579287) (lf 12953428125) (lf 128108608643239) (lf 128652524994576)))) (node (node (node (node (lf 2617368583) (lf 133051108442136) (lf 2617368583) (lf 2617368583)) (lf 35736342700049) (lf 1679561) (lf 136905372803241)) (node (node (lf 43433863667727) (lf 105564793733166) (lf 43433863667727) (lf 43433863667727)) (lf 15637881001) (lf 15906480331) (lf 16443662517)) (node (node (lf 954862087519248530) (lf 13825253454) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030849681) (lf 6241853525) (lf 3227941)) (node (lf 50031738724379) (lf 66524279119897) (lf 6107521051) (lf 3342691))) (node (node (node (lf 92918464454791) (lf 126454307012636) (lf 92918464454791) (lf 92918464454791)) (lf 352291) (lf 127008023060679) (lf 129758144512170)) (node (node (lf 113811198697607) (lf 113261912113206) (lf 113811198697607) (lf 113811198697607)) (lf 129205167022219) (lf 14027448523) (lf 136904768684216)) (node (node (lf 87421443301523) (lf 786522) (lf 87421443301523) (lf 87421443301523)) (lf 133602945179827) (lf 9003002018649834406036) (lf 3473719)) (node (lf 837756402579759242) (lf 136902151184553) (lf 14362984606) (lf 3539313))) (node (node (node (lf 13624254603) (lf 15369224222) (lf 13624254603) (lf 13624254603)) (lf 1876141) (lf 99135754527527676485877768) (lf 62129454063665)) (node (node (lf 6493974569610265067656) (lf 12483035194) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941189349415) (lf 62128917192781) (lf 3227907)) (node (node (lf 7896026205551489900690) (lf 15705350250) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 12416622771) (lf 972895731106496662) (lf 3293509)) (node (lf 8117288054694580748428) (lf 102816283967642) (lf 893029) (lf 10939924496))) (node (node (node (lf 95118293082253) (lf 13825761358) (lf 95118293082253) (lf 95118293082253)) (lf 127005875298439) (lf 99740291233316286277107722) (lf 7718330419)) (node (node (lf 14161191059) (lf 128655746220096) (lf 14161191059) (lf 14161191059)) (lf 62125695688749) (lf 1080978823225868432) (lf 3211543)) (node (lf 119309428072601) (lf 101717107957927) (lf 119311441764505) (lf 3473751)) (node (lf 1318945) (lf 1417373) (lf 127558852821158) (lf 85772107743256))))) (node (node (node (node (node (lf 1138823) (lf 102264782405656) (lf 1138823) (lf 1138823)) (lf 18144022437905) (lf 175926222913568) (lf 66528037642343)) (node (node (lf 918828892453732493) (lf 1335392) (lf 918828892453732493) (lf 918828892453732493)) (lf 2751782921) (lf 113263389532298) (lf 133605898215603)) (node (node (lf 14161240211) (lf 14362001475) (lf 14161240211) (lf 14161240211)) (lf 62126769446957) (lf 63228026216531) (lf 3244315)) (node (lf 7969822190145161576584) (lf 101167352135830) (lf 136903761928345) (lf 3359067))) (node (node (node (lf 13355786375) (lf 95667980976156) (lf 13355786375) (lf 13355786375)) (lf 88521357631633) (lf 1876181) (lf 9150634525732254580904)) (node (node (lf 113809185431691) (lf 11677728814) (lf 113809185431691) (lf 113809185431691)) (lf 32438747488267) (lf 15906611405) (lf 2039929)) (node (node (lf 30238650343447) (lf 133054732320846) (lf 30238650343447) (lf 30238650343447)) (lf 132503030800529) (lf 7852433429) (lf 3309863)) (node (lf 50031738740763) (lf 136901614297269) (lf 53332555816989) (lf 3539303))) (node (node (node (lf 900812294115631238) (lf 10940039198) (lf 900812294115631238) (lf 900812294115631238)) (lf 1466531) (lf 1035945575865450695) (lf 13429720636300764741676)) (node (node (lf 7600842271574581174406) (lf 15369420854) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 7315234859) (lf 13893197967) (lf 876635)) (node (node (lf 118208171548823) (lf 16107044954) (lf 118208171548823) (lf 118208171548823)) (lf 133602945163411) (lf 1540278906820018198) (lf 3375425)) (node (lf 10805813403) (lf 9150449853405433594008) (lf 1585320401323098144) (lf 3424633))) (node (node (node (lf 13624369291) (lf 136350046027806) (lf 13624369291) (lf 13624369291)) (lf 56628540137479) (lf 14564335817) (lf 132507057856721)) (node (node (lf 7674638256168252833928) (lf 131953878499386) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1360112928808026126) (lf 132505178595533) (lf 3482023)) (node (node (lf 48930482233367) (lf 128658296356966) (lf 48930482233367) (lf 48930482233367)) (lf 16443187381) (lf 66526963769431) (lf 3490121)) (node (lf 1288047087694594062) (lf 12550840477) (lf 2007269) (lf 9664225296)))) (node (node (node (node (lf 1335435) (lf 117657945423896) (lf 1335435) (lf 1335435)) (lf 53328528793617) (lf 106115221553312) (lf 136905372803303)) (node (node (lf 43432789811215) (lf 16107462768) (lf 43432789811215) (lf 43432789811215)) (lf 12416524455) (lf 7315497035) (lf 133605831098546)) (node (node (lf 15944596496403) (lf 15704342595) (lf 15944596496403) (lf 15944596496403)) (lf 97318524526737) (lf 133605092925651) (lf 3359007)) (node (lf 17044376608779) (lf 35737953558581) (lf 6241869907) (lf 3440993))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (lf 88521223381137) (lf 56630687899719) (lf 7315742795)) (node (node (lf 96217938927759) (lf 128654538260526) (lf 96217938927759) (lf 96217938927759)) (lf 96218878664843) (lf 1695823) (lf 1693419988130136120)) (node (node (lf 47830836371475) (lf 14362124374) (lf 47830836371475) (lf 47830836371475)) (lf 8855234388183685070992) (lf 14295916693) (lf 3457327)) (node (lf 102815008792731) (lf 101717107875993) (lf 12839352759550854397980) (lf 3342701))) (node (node (node (lf 2885804043) (lf 105563719991326) (lf 2885804043) (lf 2885804043)) (lf 1384611) (lf 1646665) (lf 15906726093)) (node (node (lf 82209907429036952849072140) (lf 133053121708086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906218155) (lf 53331750412365) (lf 2007277)) (node (node (lf 100615985488019) (lf 1876064) (lf 100615985488019) (lf 100615985488019)) (lf 8929061900174174208146) (lf 14564384967) (lf 3506497)) (node (lf 10537361549) (lf 3959840811) (lf 106994141370980030466244642) (lf 3187075))) (node (node (node (lf 15944059559947) (lf 12215148598) (lf 15944059559947) (lf 15944059559947)) (lf 127005338443943) (lf 14564270217) (lf 132506990739664)) (node (node (lf 3422740499) (lf 113262583201856) (lf 3422740499) (lf 3422740499)) (lf 792729753094504590) (lf 132505178595473) (lf 3227913)) (node (node (lf 101715094462613) (lf 131957099724906) (lf 101715094462613) (lf 101715094462613)) (lf 1499191) (lf 66526963769429) (lf 3440975)) (node (lf 10805829787) (lf 1532061) (lf 1612345848116297766) (lf 9664462864)))) (node (node (node (node (lf 2617319431) (lf 126454038577176) (lf 2617319431) (lf 2617319431)) (lf 35736342732817) (lf 811075) (lf 136904835915945)) (node (node (lf 43433863536651) (lf 16644333688) (lf 43433863536651) (lf 43433863536651)) (lf 11879653513) (lf 6241755149) (lf 136905641320661)) (node (node (lf 117108525703317) (lf 117661569302606) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 133055135768722) (lf 3490079)) (node (lf 50029725442067) (lf 66524279136297) (lf 6241869851) (lf 3539297))) (node (node (node (lf 1122313) (lf 10469769244) (lf 1122313) (lf 1122313)) (lf 864779649745649816) (lf 98531217821732469624815622) (lf 130307900137643)) (node (node (lf 113811198697611) (lf 102266795671606) (lf 113811198697611) (lf 113811198697611)) (lf 102816082649227) (lf 1504246261309030414) (lf 136905574121688)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (lf 32439284424723) (lf 16443482325) (lf 3326259)) (node (lf 102815008776331) (lf 136902151184565) (lf 1761487) (lf 3457393))) (node (node (node (lf 9597722763) (lf 10603937822) (lf 9597722763) (lf 9597722763)) (lf 1482921) (lf 5436416009) (lf 15906480301)) (node (node (lf 114909770817677) (lf 113262180548666) (lf 114909770817677) (lf 114909770817677)) (lf 1941677) (lf 62128917192783) (lf 3162371)) (node (node (lf 118209782145159) (lf 16241279072) (lf 118209782145159) (lf 118209782145159)) (lf 3825639445) (lf 14430134423) (lf 3195205)) (node (lf 14832378013) (lf 12550824107) (lf 1089999767986790562) (lf 83572547584016))) (node (node (node (lf 86321394720907) (lf 12886237248) (lf 86321394720907) (lf 86321394720907)) (lf 100617059360903) (lf 50033081294923) (lf 1085497268139327664)) (node (node (lf 10134659219) (lf 12885729344) (lf 10134659219) (lf 10134659219)) (lf 96218677297294) (lf 941365585509941392) (lf 3244303)) (node (node (lf 119307817394327) (lf 136355548954736) (lf 119307817394327) (lf 119307817394327)) (lf 1396146674501828630) (lf 66526426767385) (lf 3342675)) (node (lf 10671579279) (lf 1581229) (lf 128108608413863) (lf 131951059927056)))) (node (node (node (node (lf 2617434119) (lf 136349643374616) (lf 2617434119) (lf 2617434119)) (lf 53328528744465) (lf 1745097) (lf 132506789159081)) (node (node (lf 81605370651179753903570950) (lf 11677491246) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 15637749897) (lf 13758980237) (lf 134706483601589)) (node (node (lf 954862087519273109) (lf 15369617486) (lf 954862087519273109) (lf 954862087519273109)) (lf 106114751766673) (lf 7852466261) (lf 3309861)) (node (lf 32437673615379) (lf 66524816023577) (lf 12765561280206010400794) (lf 3359079))) (node (node (node (lf 92919001325703) (lf 128653330300956) (lf 92919001325703) (lf 92919001325703)) (lf 417827) (lf 127007083520135) (lf 129758144315562)) (node (node (lf 113811198828687) (lf 117659958689846) (lf 113811198828687) (lf 113811198828687)) (lf 6862972516324592599178) (lf 114912858300559) (lf 1121530463204868280)) (node (node (lf 100615582834835) (lf 827482) (lf 100615582834835) (lf 100615582834835)) (lf 133603213615283) (lf 1761367) (lf 3506487)) (node (lf 837756402512576650) (lf 136902151184537) (lf 53332555800609) (lf 3309941))) (node (node (node (lf 10403045515) (lf 126454441230366) (lf 10403045515) (lf 10403045515)) (lf 1876149) (lf 14027399367) (lf 1657386792527921232)) (node (node (lf 7674566190327676371080) (lf 12483076154) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941189316623) (lf 53331750395921) (lf 3293443)) (node (node (lf 7896026202252887867526) (lf 16241279077) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1482931) (lf 1777753) (lf 3342661)) (node (lf 1302559) (lf 12953542837) (lf 958565) (lf 95667175669776))) (node (node (node (lf 112710479126669) (lf 14362001443) (lf 112710479126669) (lf 112710479126669)) (lf 6715398561535624495238) (lf 129206509478091) (lf 7718199347)) (node (node (lf 10403111059) (lf 131954281152576) (lf 10403111059) (lf 10403111059)) (lf 35737416622121) (lf 1728595) (lf 3375385)) (node (lf 6789122479188201341064) (lf 101717107957911) (lf 136903762043081) (lf 3490135)) (node (lf 18144022470681) (lf 864793395117523100) (lf 1044962122311188646) (lf 86871619387416))))) (node (node (node (node (node (lf 1204359) (lf 105563317338136) (lf 1204359) (lf 1204359)) (lf 35736342749209) (lf 1441187618644951072) (lf 62129454243913)) (node (node (lf 1171471) (lf 1876131) (lf 1171471) (lf 1171471)) (lf 3825606697) (lf 128656552321162) (lf 134156727894226)) (node (node (lf 14161436819) (lf 737347) (lf 14161436819) (lf 14161436819)) (lf 62126769446953) (lf 50033618214931) (lf 3375389)) (node (lf 7969822190145161560200) (lf 101167352037526) (lf 1117012018962530504) (lf 3244381))) (node (node (node (lf 10134610055) (lf 100066027552796) (lf 10134610055) (lf 10134610055)) (lf 88521357598865) (lf 125358554317000) (lf 9150666052578913616040)) (node (node (lf 87420906365063) (lf 11677769774) (lf 87420906365063) (lf 87420906365063)) (lf 58827831894059) (lf 14832738445) (lf 66527500640313)) (node (node (lf 47830836387863) (lf 136353267253326) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607889) (lf 14564368595) (lf 3309867)) (node (lf 85232590957988797898440714) (lf 106115288719529) (lf 51133398229021) (lf 3178861))) (node (node (node (lf 900812294652502150) (lf 95668115193886) (lf 900812294652502150) (lf 900812294652502150)) (lf 1859747) (lf 963883583378350214) (lf 16175177963)) (node (node (lf 7600842271574514024582) (lf 126456051843126) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 7315267629) (lf 13893165199) (lf 876603)) (node (node (lf 100615582834823) (lf 16241279066) (lf 100615582834823) (lf 100615582834823)) (lf 133603213598867) (lf 14564384979) (lf 3408193)) (node (lf 86322065875085) (lf 9150449853405433495704) (lf 1585320401323032608) (lf 3449251))) (node (node (node (lf 13624500363) (lf 11677319203) (lf 13624500363) (lf 13624500363)) (lf 88859811120682653817520134) (lf 15638077641) (lf 132507057856689)) (node (node (lf 1543675923) (lf 133053390143546) (lf 1543675923) (lf 1543675923)) (lf 97318524510375) (lf 114912858316945) (lf 3514795)) (node (node (lf 84628054252200188107210772) (lf 131956831289446) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1482901) (lf 53332287348761) (lf 3162443)) (node (lf 1288047087694561294) (lf 1532085) (lf 1892455) (lf 113259361976336)))) (node (node (node (node (lf 1335443) (lf 10201284632) (lf 1335443) (lf 1335443)) (lf 53330676293663) (lf 581699) (lf 132506789404873)) (node (node (lf 43433863553039) (lf 16241279011) (lf 43433863553039) (lf 43433863553039)) (lf 11342766217) (lf 6241787981) (lf 2007157)) (node (node (lf 29139004497941) (lf 16107044931) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849709) (lf 133604958691475) (lf 3408159)) (node (lf 32437673631771) (lf 66524279136309) (lf 51133398278171) (lf 3473761))) (node (node (node (lf 13355901063) (lf 113260167282716) (lf 13355901063) (lf 13355901063)) (lf 106113677893785) (lf 56630687948871) (lf 59930564976683)) (node (node (lf 113811198713999) (lf 131953073193006) (lf 113811198713999) (lf 113811198713999)) (lf 129204361732267) (lf 43435743043599) (lf 1693419987324829752)) (node (node (lf 47832446984211) (lf 15369683030) (lf 47832446984211) (lf 47832446984211)) (lf 8855301943827363070096) (lf 14832836821) (lf 3506479)) (node (lf 102814874558611) (lf 136901614297257) (lf 14832803997) (lf 3285391))) (node (node (node (lf 5033287691) (lf 10603749406) (lf 5033287691) (lf 5033287691)) (lf 1417379) (lf 5436416071) (lf 15906726061)) (node (node (lf 82209907429036952849072136) (lf 136351656640566) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450157) (lf 62127843434573) (lf 2007261)) (node (node (lf 118209782145171) (lf 15435874400) (lf 118209782145171) (lf 118209782145171)) (lf 1482805) (lf 14564384919) (lf 3522881)) (node (lf 14832345243) (lf 3959840795) (lf 133606435250403) (lf 3219847))) (node (node (node (lf 24740957921293) (lf 12482723875) (lf 24740957921293) (lf 24740957921293)) (lf 100616656707719) (lf 15638012041) (lf 132506990739632)) (node (node (lf 5570224147) (lf 117660629778496) (lf 5570224147) (lf 5570224147)) (lf 96768768688294) (lf 132505178579089) (lf 3326217)) (node (node (lf 119307280507029) (lf 133056611369066) (lf 119307280507029) (lf 119307280507029)) (lf 31339772698647) (lf 66526426865689) (lf 3457359)) (node (lf 10805829783) (lf 12953493661) (lf 1612345848116068390) (lf 15369109520)))) (node (node (node (node (lf 4764803079) (lf 128653061865496) (lf 4764803079) (lf 4764803079)) (lf 53328528777233) (lf 696397) (lf 128108608430249)) (node (node (lf 25840603750407) (lf 100067235512366) (lf 25840603750407) (lf 25840603750407)) (lf 15637815465) (lf 14027432139) (lf 136905641320629)) (node (node (lf 117110136316053) (lf 13825163342) (lf 117110136316053) (lf 117110136316053)) (lf 106114751783057) (lf 1744981) (lf 3522847)) (node (lf 32437539397643) (lf 66524279136281) (lf 6107586635) (lf 3162467))) (node (node (node (lf 9740205152083657170950) (lf 10469810204) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 864779649745649808) (lf 127007486189767) (lf 129207851638955)) (node (node (lf 96217938911367) (lf 105565330604086) (lf 96217938911367) (lf 96217938911367)) (lf 129205167055019) (lf 1504245711217672206) (lf 136905574121656)) (node (node (lf 47832446984199) (lf 133055269191766) (lf 47832446984199) (lf 47832446984199)) (lf 92487031319405306755432466) (lf 14832803989) (lf 3359031)) (node (lf 711654513434574986) (lf 136901614280857) (lf 1761439) (lf 3482023))) (node (node (node (lf 10403029131) (lf 10603986974) (lf 10403029131) (lf 10403029131)) (lf 1876137) (lf 7047159881) (lf 8855504637150434525356)) (node (node (lf 97317584773257) (lf 117660227125306) (lf 97317584773257) (lf 97317584773257)) (lf 15906218125) (lf 53331750412305) (lf 3187075)) (node (node (lf 6715326495144419672198) (lf 16643981408) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7852204085) (lf 118211661586583) (lf 3227973)) (node (lf 14832345237) (lf 12550824091) (lf 827491) (lf 85771570872336))) (node (node (node (lf 95117487743115) (lf 1335363) (lf 95117487743115) (lf 95117487743115)) (lf 127005875364007) (lf 58829979639883) (lf 1990771)) (node (node (lf 10403094675) (lf 15369502784) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 1080978823360118928) (lf 3457297)) (node (node (lf 101715631349909) (lf 136355683172466) (lf 101715631349909) (lf 101715631349909)) (lf 1396146674501730326) (lf 103972048106303450790821912) (lf 3359063)) (node (lf 10671546511) (lf 1581213) (lf 127008828350631) (lf 133050571571216)))) (node (node (node (node (lf 4764917767) (lf 86871887822876) (lf 4764917767) (lf 4764917767)) (lf 53330676293657) (lf 1876169) (lf 136904835670185)) (node (node (lf 81605370723237347941498886) (lf 113261375242286) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 8560118009301034123400) (lf 14832771277) (lf 16712114389)) (node (node (lf 1237015) (lf 126457662455886) (lf 1237015) (lf 1237015)) (lf 132503030833297) (lf 5973385237) (lf 3326245)) (node (lf 50029859659795) (lf 66524279021593) (lf 1810525) (lf 3424615))) (node (node (node (lf 92919001391241) (lf 131951865233436) (lf 92919001391241) (lf 92919001391241)) (lf 811043) (lf 127008023109831) (lf 1062978719843958954)) (node (node (lf 6420178585566483398790) (lf 12214550582) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8633859947400709554314) (lf 14027448519) (lf 942187)) (node (node (lf 118207768879251) (lf 1876058) (lf 118207768879251) (lf 118207768879251)) (lf 133602810945683) (lf 1540279456911474758) (lf 3522871)) (node (lf 1286173) (lf 136901614182553) (lf 53332555735073) (lf 3342709))) (node (node (node (lf 11476787339) (lf 128653464518686) (lf 11476787339) (lf 11476787339)) (lf 1026919682631073954) (lf 14564270279) (lf 1657386792527921200)) (node (node (lf 7674638247921714299016) (lf 15369453626) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1360113478899417126) (lf 62128917192777) (lf 3326211)) (node (node (lf 7896026205551489900678) (lf 16242221170) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12148170901) (lf 53332287348821) (lf 3211591)) (node (lf 17044242358287) (lf 12953542829) (lf 1876195) (lf 100065222246416))) (node (node (node (lf 112711552868493) (lf 14362632278) (lf 112711552868493) (lf 112711552868493)) (lf 8486285992611741450374) (lf 129206375243915) (lf 134706483716307)) (node (node (lf 12013723795) (lf 133053792796736) (lf 12013723795) (lf 12013723795)) (lf 35737416622097) (lf 50033618231379) (lf 3424537)) (node (lf 7969714099905612644488) (lf 101717107859607) (lf 119311441666201) (lf 3539287)) (node (lf 18144022470673) (lf 1581121) (lf 127558852591782) (lf 10939990040))))) (node (node (node (node (node (lf 1335431) (lf 10201096216) (lf 1335431) (lf 1335431)) (lf 53328528793625) (lf 12953526449) (lf 66527500755017)) (node (node (lf 43431850270727) (lf 15704342563) (lf 43431850270727) (lf 43431850270727)) (lf 7046832169) (lf 1679437) (lf 134156727894194)) (node (node (lf 7748434236364146507923) (lf 786499) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446929) (lf 63227757748243) (lf 3391773)) (node (lf 1269787) (lf 100617260679318) (lf 977398781112287384) (lf 3318163))) (node (node (node (lf 11208351879) (lf 102265050841116) (lf 11208351879) (lf 11208351879)) (lf 106113677910169) (lf 1630279) (lf 1925227)) (node (node (lf 96216999387271) (lf 15369355310) (lf 96216999387271) (lf 96216999387271)) (lf 90068884532266470469812234) (lf 15906480269) (lf 1693419988130267224)) (node (node (lf 47832447000599) (lf 14362034262) (lf 47832447000599) (lf 47832447000599)) (lf 7084346957107568115856) (lf 14832804051) (lf 3359023)) (node (lf 87421711769747) (lf 106115288719513) (lf 53332555767837) (lf 3244397))) (node (node (node (lf 1138699) (lf 100066161770526) (lf 1138699) (lf 1138699)) (lf 434221) (lf 1035941177416278150) (lf 132507057873101)) (node (node (lf 1187857) (lf 128655075131446) (lf 1187857) (lf 1187857)) (lf 11879686315) (lf 936862535504150670) (lf 745531)) (node (node (lf 118207768879239) (lf 16643981402) (lf 118207768879239) (lf 118207768879239)) (lf 6863008549520194945170) (lf 119311441748167) (lf 3440961)) (node (lf 10537361557) (lf 9150449853405299277976) (lf 1585320401054597152) (lf 3506553))) (node (node (node (lf 7453250302387237781643) (lf 11678277678) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 100617059377319) (lf 14027399305) (lf 132507057660081)) (node (node (lf 3422724115) (lf 136351925076026) (lf 3422724115) (lf 3422724115)) (lf 97318524510351) (lf 132505178595529) (lf 3547567)) (node (node (lf 84628054252200188107210760) (lf 133056342933606) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 2007221) (lf 66526426882121) (lf 3342667)) (node (lf 1288046537603203086) (lf 12550774941) (lf 57731273252903) (lf 117657408552976)))) (node (node (node (node (lf 89070240874630) (lf 10201333784) (lf 89070240874630) (lf 89070240874630)) (lf 35736342732825) (lf 614467) (lf 132506789404841)) (node (node (lf 25840603750411) (lf 16241680498) (lf 25840603750411) (lf 25840603750411)) (lf 15637749927) (lf 5436448781) (lf 13724904574675183108148)) (node (node (lf 86321931657363) (lf 16241279043) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 133605092909203) (lf 3440927)) (node (lf 50029859676187) (lf 35737953558553) (lf 6241869899) (lf 3490145))) (node (node (node (lf 13356032135) (lf 117658213859356) (lf 13356032135) (lf 13356032135)) (lf 106113677861009) (lf 56630151012359) (lf 130307900334283)) (node (node (lf 96217938911371) (lf 133052584837166) (lf 96217938911371) (lf 96217938911371)) (lf 129205167038635) (lf 1504246261309063238) (lf 136905641238745)) (node (node (lf 30238650327047) (lf 126458199326806) (lf 30238650327047) (lf 30238650327047)) (lf 1466419) (lf 16443449557) (lf 3522863)) (node (lf 102814874558603) (lf 136901614297241) (lf 14832738461) (lf 3375473))) (node (node (node (lf 2885902347) (lf 113260301500446) (lf 2885902347) (lf 2885902347)) (lf 1482915) (lf 5973286983) (lf 16175177933)) (node (node (lf 88520417992841) (lf 105565599039546) (lf 88520417992841) (lf 88520417992841)) (lf 15906250925) (lf 53331750412361) (lf 1941725)) (node (node (lf 100615985488007) (lf 15704342624) (lf 100615985488007) (lf 100615985488007)) (lf 3557187605) (lf 119311441649815) (lf 3547567)) (node (lf 10805813397) (lf 3959775259) (lf 1053968771944571042) (lf 3416479))) (node (node (node (lf 9887797121270329483274) (lf 12483584058) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 127005875314855) (lf 8560262142083443769480) (lf 132506990543024)) (node (node (lf 3422773267) (lf 12885639232) (lf 3422773267) (lf 3422773267)) (lf 96768768688270) (lf 132505178546321) (lf 3244301)) (node (node (lf 88520954929289) (lf 136355146301546) (lf 88520954929289) (lf 88520954929289)) (lf 11437233557518980268054) (lf 66526963769417) (lf 3490127)) (node (lf 10805829775) (lf 1581237) (lf 1612345298024710182) (lf 126453501706256)))) (node (node (node (node (lf 1543626759) (lf 131951596797976) (lf 1543626759) (lf 1543626759)) (lf 53330676293661) (lf 11953940565911115726914) (lf 136905372803273)) (node (node (lf 43432789794823) (lf 102266258800686) (lf 43432789794823) (lf 43432789794823)) (lf 12416524425) (lf 14832738507) (lf 16443662549)) (node (node (lf 954862087250813074) (lf 13825212494) (lf 954862087250813074) (lf 954862087250813074)) (lf 132504104607919) (lf 6241820755) (lf 3178789)) (node (lf 50029725442059) (lf 66524816023605) (lf 6107586587) (lf 3309923))) (node (node (node (lf 84122371432583) (lf 15369207836) (lf 84122371432583) (lf 84122371432583)) (lf 319523) (lf 113812943986823) (lf 129758144512202)) (node (node (lf 113810124955783) (lf 12214362166) (lf 113810124955783) (lf 113810124955783)) (lf 129204361715851) (lf 114912858300615) (lf 136905573990584)) (node (node (lf 84023517546404981246148614) (lf 136353804124246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 102816619602099) (lf 16443416725) (lf 3424567)) (node (lf 837756402579759250) (lf 106115288604825) (lf 1695903) (lf 3506545))) (node (node (node (lf 11476770955) (lf 10604027934) (lf 11476770955) (lf 11476770955)) (lf 1482925) (lf 5973286921) (lf 1974385)) (node (node (lf 114910844559497) (lf 12482986042) (lf 114910844559497) (lf 114910844559497)) (lf 1433647) (lf 62127843434513) (lf 3195139)) (node (node (lf 7895918115861830975622) (lf 15704342629) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 7852171285) (lf 14430036119) (lf 3260741)) (node (lf 14832345229) (lf 12550758555) (lf 860261) (lf 86871082516496))) (node (node (node (lf 112710479093899) (lf 13825064995) (lf 112710479093899) (lf 112710479093899)) (lf 127005338427527) (lf 50033081278475) (lf 7852679219)) (node (node (lf 12013707411) (lf 126456722931776) (lf 12013707411) (lf 12013707411)) (lf 35737416622125) (lf 1080978823360086160) (lf 3490065)) (node (lf 101715094446217) (lf 1396146124410372118) (lf 136903762043093) (lf 3424599)) (node (lf 720663361889681550) (lf 1482909) (lf 127558852821190) (lf 136349106503696)))) (node (node (node (node (lf 4765048839) (lf 10469269532) (lf 4765048839) (lf 4765048839)) (lf 53330676293649) (lf 1745101) (lf 9150666052579048063144)) (node (node (lf 87420906365067) (lf 117659421818926) (lf 87420906365067) (lf 87420906365067)) (lf 1400875) (lf 15906513101) (lf 16712114357)) (node (node (lf 17044108140563) (lf 128656685744206) (lf 17044108140563) (lf 17044108140563)) (lf 106114751733905) (lf 7852499029) (lf 3162407)) (node (lf 32437673615371) (lf 106115288719541) (lf 53332555817045) (lf 3457383))) (node (node (node (lf 110511187435657) (lf 133051376877596) (lf 110511187435657) (lf 110511187435657)) (lf 1368227) (lf 127007486173319) (lf 129207784521898)) (node (node (lf 7600770206283894702214) (lf 12214599734) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8633913990596238000266) (lf 14027448463) (lf 942171)) (node (node (lf 87421443301511) (lf 15435874394) (lf 87421443301511) (lf 87421443301511)) (lf 102816619585683) (lf 1540279456911474710) (lf 3391803)) (node (lf 10478164982626875818004) (lf 7084382990303170461848) (lf 1585320401323098192) (lf 3252619))) (node (node (node (lf 13624270987) (lf 131951999451166) (lf 13624270987) (lf 13624270987)) (lf 1368103) (lf 15638012103) (lf 1657386792527724592)) (node (node (lf 7674638256168252850316) (lf 126456320278586) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1360113478899417102) (lf 53331750363153) (lf 3350935)) (node (node (lf 7896026205551422750854) (lf 16643981413) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16443154611) (lf 66526426882133) (lf 3342663)) (node (lf 10551681742394114621454) (lf 12953542813) (lf 1908965) (lf 102264245534736))) (node (node (node (lf 774704907479523466) (lf 737315) (lf 774704907479523466) (lf 774704907479523466)) (lf 8486322021408760414342) (lf 129206509461643) (lf 134706483716275)) (node (node (lf 14161207443) (lf 136352327729216) (lf 14161207443) (lf 14161207443)) (lf 62126769446959) (lf 63227757764691) (lf 3490073)) (node (lf 7969822190145161576596) (lf 100617327796375) (lf 136903762043033) (lf 3211609)) (node (lf 35736342749213) (lf 175926222979120) (lf 127008761233574) (lf 95667712540696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25de3f583011145 0x22622ecc5d90c85 0x1f824bcc301060e 0x25e64bc87db05fe) (w 0x10924bdc4d3095d 0x1f443cd497d88c6 0x1c2a4c0c74312ff 0x26163a189838fa2)) (q (w 0x1f14394498783c2 0x180c4aa47298f3a 0x1f443a14989929a 0x26364c284029317) (w 0x25cc4a88571102d 0x1d36373874c931f 0x26463ce87c50e1d 0x1c4c20286e50e95))) (q (q (w 0x26563e287c29327 0x266635489978e8e 0x1f143d8499b880a 0x267e330899d8f86) (w 0x17da4d0c4630b11 0x15f421249a38b9a 0x26963e887268afb 0x1e2a4d3c9830f81)) (q (w 0x171c4d4c7c30f8a 0x171a4d6c6ab1357 0x180c35349af841a 0x26ce4c187889363) (w 0x1e224dac7d10f81 0x25fc3e049b78fa2 0x180c4d885e91373 0x1d643c3871a9377)))) (q (q (q (w 0x1e7a4dec4170492 0xa2c1c149bf8dc6 0x1c9a4e1c3871383 0x26d439a47279316) (w 0x26d614786249317 0x10924e2c7d10f5d 0x1c524e3c4e509d2 0x272e0f189c98dce)) (q (w 0x1c644e6c7bf0f4d 0x1d524e7c2490c86 0x273620b8643139a 0xbca37bc7910ded) (w 0x98416e49d1856a 0x13844cf89b093a7 0xe0a4cfc603060e 0x9cc1c249d58682))) (q (q (w 0x19f431b49d7828a 0x276e17f840493b3 0x27764a185a31079 0x277e39587b50e21) (w 0xe0a4f0c13b0705 0x1b1446b49e3823a 0x68c0f149e58d86 0xb7a4f4c20d13cf)) (q (w 0x211442489eb854a 0x83410487ea93db 0x168c110882e93df 0x158c2b889271016) (w 0x27c60fc85c70b8a 0x10142e386a50cc1 0x27ce3a187890f5e 0x27d61218345001d))))) (q (q (q (q (w 0x27de493843d127d 0x1e6a4fcc39106e1 0x27f632d89fb938a 0x27fe356899d0cb9) (w 0x2806177805f0c75 0x1ba4501c7430801 0x81c09181e48dd3 0x281e1ac8346940b)) (q (w 0x1ae2504c6450cd5 0x1a443444a0b8afe 0x100c4c281e4941b 0x28461d8825c941f) (w 0x284e1fa83eb119d 0x5ea50ac87d001d 0x1e443c74a178756 0x171450dc74b1433))) (q (q (w 0x287e3da876c943b 0x1cb43b7c7910edd 0x288e1f7825c9443 0x171239bc6e10e6d) (w 0x77e0ef8a259366 0x1cfa3c1c7d10f05 0xfac46c473f8f9e 0x2206440800e944f)) (q (w 0x28a646b81ad035e 0x3a50eca1d0805 0x220c007487390e6 0x21be437800e9107) (w 0x15f2508c3b71421 0x286c201457d8af2 0x228405d89149457 0x22040588914945b)))) (q (q (q (w 0x1cae371872a8163 0x6da517c74905c2 0x3a0dbc1b90012 0x1cd20dcc425110a) (w 0x262c1ba48858fa2 0x28ce4cb86aa9463 0xdd451ac8850e85 0x28e6372873a946f)) (q (w 0x1b4251dc71306ea 0x1dda51ec5e10bc6 0x29063878a3f8f8a 0x1f443ba4a438a82) (w 0x1c3a523c7c1148b 0x28e41bb4a498e6e 0x3ec0af4a4b8e26 0x21ae435800e949b))) (q (q (w 0x1daa373c6e70e5d 0xe4449b472f947e 0xe1a527c8ed1176 0x158c4664a5184ea) (w 0x1e22529c8bf1176 0x1b943894a55948a 0x295e147825c8e27 0x22fc478839112a9)) (q (w 0x1b943c785c494b3 0x296e05d82ee8dcb 0x21f6496887d04b9 0x1c7252ec751082d) (w 0x1ada36fc2490dbe 0x198447d471d8d22 0x178c34a8a5694bf 0x295e11f86b70d72)))))) (q (q (q (q (q (w 0x1774530c5e30d0d 0xb844d2878894c7 0x6c44404a658b8a 0xad41764a678366) (w 0x29ae15a863a94d3 0x18e2536c6910d0d 0x28bc2014a6f8b9a 0x29ce3e8876894e3)) (q (w 0x1e742f64a758f12 0x29e634886b294ef 0x12cc53dca1f0e21 0x1b863708a7694fb) (w 0x17f253bc64f0cdd 0x1de253fc26b0c1e 0x75408c4a81937e 0x7920eac3650a6a))) (q (q (w 0x1b1c4a04a839486 0x227a542c9e511c2 0x1daa541c8451506 0x9d42fe4a878f8a) (w 0x2a2e4c981e49513 0x3a546c9fb0cc1 0x72408c4a8f90ce 0x3a07ac0f50a6a)) (q (w 0xd7408c41c990f2 0x20cc0c789388a6b 0x17742f1868490f3 0x2a4e15982ee9523) (w 0x2a5617089df03c9 0x19c213ec23f04f9 0x11943114a97851e 0x1ad254cc66f0cda)))) (q (q (q (w 0xe0a54dc5df0bc6 0x19c254ec13b067e 0x1eca54fc46308d2 0x158c4584aa18dc6) (w 0xb4c31d4aa3913e 0x107c27c4aa58592 0x94c1e14aa78836 0xbf420243c3878a)) (q (w 0x15c02e80d8878b 0x2aae14883269553 0x2ab645e8261127d 0x1c5c557c7cb0da5) (w 0x1aa2558c2490002 0x2943f44ab38c02 0x15c43554ab594ce 0x2ae62988118956f))) (q (q (w 0x100a55dc46b0085 0x255ec2df0e4e 0x3a369c6d50da6 0x1ab236ac14f0296) (w 0xafa4c5c3751316 0xe4440d4abf858e 0xe4444c4ac1871e 0x139c2124ac3912a)) (q (w 0x2b1e1ca86aa958b 0x17ba55bc395156d 0x17742e84ac984c2 0x1b8c39c45d1848a) (w 0xa7c32086389597 0x17402f863e959b 0x2b461c88404959f 0x1da2569c6450c71))))) (q (q (q (q (w 0x1b8c3a449c5938a 0x2b5634686d08dc7 0x1eca56bc2b505dd 0x1ece20286e38dc6) (w 0x13e256cc6450da1 0xe444254adb8c8a 0x2b7e51a837295bb 0x190456a4ae18802)) (q (w 0xb2416682ee95c7 0x2b9e14482ee95cb 0xd1a3cfcacb0f3d 0x11ac14e4acb86b6) (w 0x2bae30085e895d3 0xa723b2c7cb0ec9 0x23ea14ec46108be 0xbf43f94aed8ce2))) (q (q (w 0xb5c17f8aef915a 0x2bbe4bc8aee95e3 0x23fa579ca450f5d 0x1f143ce4af5872a) (w 0x28c651886a895ef 0x188a57cc52d0849 0x2bee335866f052a 0xf1a57ec2cd07f5)) (q (w 0x149c2124aff84a2 0x2c0e2b486aa9603 0xdd2582c32f07b1 0x1882583c5ed0f3e) (w 0x2c2635986b70532 0x9f2585c2950d71 0xe1c586c3830516 0x1ff63fe800e961f)))) (q (q (q (w 0x1982588c3610815 0x2abc3a84b138f62 0x3a557c4170002 0x1724343424b8496) (w 0x2c5e1a08386962b 0x1b4258cc34107b1 0x6644174b1b8a5e 0xe3c3ff4b1d924e)) (q (w 0x9844094b1f912a 0x173e2ee85ce9643 0x170a591c45d0889 0x13842e34b259456) (w 0x2ca636388a0964f 0x2cb60d98b2b912e 0x972597c7910f6d 0xe1c1b082af0516))) (q (q (w 0x2cc61a083d90706 0x170a599c5330d09 0x15ec3594b358aca 0xa6435b4b378c3a) (w 0x28d42024b398d66 0x22644588ac306e6 0x2243ee4a35912a 0x1b1c4a14b3b912a)) (q (w 0x784520853e967b 0x5340a9800e967f 0x2d0e4d985c29683 0x4940f04b4583c2) (w 0x2d261a0868a968f 0x2d2e2398477155d 0x7925a6c5cd0d09 0x9725a7c3731492))))))) (q (q (q (q (q (q (w 0x2ce4368836105a6 0x28cc2004b518d6e 0x2d4e30586709467 0x2d562a08a550b8d) (w 0x2aba5abc1a303c1 0x19c25acc50509fa 0x26cc2e34b5b8c02 0x13545afc1e316bb)) (q (w 0x6340f04b618116 0x15c44d586ac96c7 0x159452149ab8c06 0xbca5b2cb47024a) (w 0x2cbc3c74ae795ce 0x2da61a0868696cf 0x2dae30284dd0cb5 0x1a125b6c64d04b9))) (q (q (w 0x106c2888b6f8d96 0x2dc62e68639088a 0x9745b9c6490c49 0x2dca5bac69b0d26) (w 0xce41bc825d0d6e 0x2dd434286870a4a 0x225a5b9c28f084a 0x2cc65988b758d8e)) (q (w 0x229c43385110aa6 0xd7c5b64b779142 0x106c5bb86850d16 0x17fc147827b16e6) (w 0x173445388670bee 0x1a1434b842496db 0x2db45b885510872 0x18e423f847d00c6)))) (q (q (q (w 0x242e688a70c7e 0xae434d834696db 0x17345b686850d16 0x1ffa5b8c00910ce) (w 0x47409185590af2 0xcbc39d837296e7 0x14bc37f86890f22 0x15c41ca855902ce)) (q (w 0x21145b987ff02aa 0xcbc34446ff912a 0xc9434d8a3516ef 0x1924338825d05ea) (w 0x219c26484d3115a 0x288a51ac6a3114e 0x1d412e4a23954a 0x1a24318869b00ce))) (q (q (w 0x1b3c29c40758d16 0x15e42ac81690d2e 0x111c01980090dfe 0xf4511416996e2) (w 0x1f6c44c87ff0dff 0x5a4105820d040e 0x229c43388450b72 0x1bec0b341699146)) (q (w 0x7dc3ba81f90fa2 0xe54093809f0a82 0x243ff815b0082 0x16d444f8033112a) (w 0x27c11281f68083 0x171c53a84ae8df7 0x188c08e8a3496f3 0x13543ed803d0df6))))) (q (q (q (q (w 0x1a8c55188a716f2 0x22a42da889f085a 0xdcc51c877a946b 0xcbc5bdc5411473) (w 0x288c03a811d1586 0x219c04f803d0df6 0x16d444f8895114e 0xa4c205889880eb)) (q (w 0x1d43ed8043043e 0x10b40208a3503f2 0x5a42da889f1546 0x22745b888a91146) (w 0x2a9450840418d46 0xd8c1ac8688946b 0xa5c0228a350782 0x1a8c45388670082))) (q (q (w 0x170c2d188228083 0x19c3ed878900e6 0x1cd4042808b0fa2 0x18c41978373169e) (w 0x14bc10386850d12 0x48c2ac88a30ab6 0xdcc3468b7696fb 0x1e443e0873b0d56)) (q (w 0x15043ba877b0fa2 0x2df444f842d0ad2 0x2442281550246 0x1ffc1ca8b711152) (w 0x3440334b77912a 0x7dc3ed86710c62 0x132426a88ad0d0a 0x25ec3468601010a)))) (q (q (q (w 0x2adc35684b5095e 0x1f443e287c10ed6 0x49c2a087750eee 0x56c451842d0ad2) (w 0xe545bb85b5113e 0x2dc445480090ffe 0x1c140df40d1912a 0x168c0f0870b0fa2)) (q (w 0x4240898823031e 0x61408988228213 0x1c2a0adc1f90402 0x1c160f086e98dd2) (w 0x2b0c5bec823031e 0x614117822b1132 0x13c2084c15b0212 0x199e06c80db0cce))) (q (q (w 0x214344832f169d 0x1cc0ec86670a66 0x22641068b7d083e 0xe240b58171146a) (w 0x225445388670212 0x29ec0f241099146 0x22c26a820b0962 0x228c2ac81090fb6)) (q (w 0x225444e8b730af2 0x34402088450b72 0x22745b884471142 0x28d4089817a82d7) (w 0x87c10a88991046 0x1f6c26a8b7903f2 0x228c45388670df6 0x2dfe32288ac96fb)))))) (q (q (q (q (q (w 0x1ddc3e2876b12f6 0x2a8c5be811d0a82 0x16d444f88a3085a 0x111c02080d102d6) (w 0x228444e8b711152 0x180c5bf40418d46 0x1f443e086ad01a3 0x15a409385410eea)) (q (w 0xe542da889f085a 0x2dc445487ff16ee 0x16d40b4416b912a 0x16642c781de82d3) (w 0x1f6c04584d50416 0x15645b981690212 0x16d42bc88451146 0x22840b58041112a))) (q (q (w 0x42644e8b71088e 0x16e20b4ca4906e5 0x1edc5b541df8212 0x19c43b188ad0f22) (w 0x133c14d829308b2 0x2d2c27980430c0e 0x47409681350df6 0x107c45288651136)) (q (w 0x228c44e842d0a2a 0x87c44c40338066 0xa4c5aa89f10816 0x1f6c02184d5052e) (w 0x1dd43e8878900ea 0x225432080330a82 0x111c450816b0082 0x22a444e889f085a)))) (q (q (q (w 0x77c4518aa316e2 0x2262019c6a30212 0x85c45680e1064a 0x16fc2e186030992) (w 0x168c3c487a10bd2 0x208c3e887910b92 0x1cc3ba877b0c7e 0x474333854100ae)) (q (w 0x10b411286fb013e 0x12ca03ac8a3113a 0x1dac22c85c70192 0x1f443e287610f12) (w 0x172c2f4879b0f3a 0x1b6c30387870f2e 0x4b409a80011696 0x208a064c4d5085a))) (q (q (w 0x854096c89907ea 0x13540648b55043e 0x2a8c01980750fb6 0x227c21681df1146) (w 0x1a8c020816b0212 0x19d445288651136 0x11c28a841f0c4e 0x111c44e88a9112a)) (q (w 0x972019c8a116e2 0x2ce458483590c92 0xe241b940418d6e 0x1e842f486010d6a) (w 0x15043bd87910e76 0x1ffa03ac32f112a 0x10b403a8581024e 0x1042ad8577113e))))) (q (q (q (q (w 0x1a4c34286890b92 0x22a444a88a710ce 0x1d401988b080eb 0x131a019cb71113a) (w 0x2d5454184c9010a 0x228c2d9889f0b6e 0x1e4c4e48b468193 0x132441185c7031e)) (q (w 0x28c03384c700e6 0x81c45085b3113e 0x4262db88451146 0x1dd40f085970a7d) (w 0x1e243a787d10e2a 0x77e099816b8f26 0x1f6c0ef8b2716fd 0x16043ff82070212))) (q (q (w 0x1a2431880410ab6 0x229c43386930d0a 0x16dc42288a31142 0x22b2084c5b3113e) (w 0x131c26484eb1356 0x211445182070146 0x290450244598b6e 0x131c5ac80850a7e)) (q (w 0x1d8609984c909b6 0x1d843b1c1df0b8d 0x10ac21884590fb6 0x226c1ca82070192) (w 0x228402388a510ca 0x16dc42281331146 0x196a22cc5b3113e 0x22b43c78603165e)))) (q (q (q (w 0x131c26484eb0b8e 0x1d8645188a90146 0x21429f8a4103c9 0x132426d84c716b2) (w 0x10c43b087db0ec6 0x219444d80c90856 0x22a40238641114a 0x211409988a31142)) (q (w 0x3262d9889f0b6e 0x44c26380d702f5 0x208c0518a350816 0x83410087db1132) (w 0x1ffc06481f90416 0x4244588aa308b2 0x16cc45488a710ce 0x57c45185b7108a))) (q (q (w 0xcc2d985b70892 0xce5b888950012 0x16043ff82070ec5 0x1a4c34480410ab6) (w 0x782064c8a710ce 0x80409640d796ba 0x2a8c06b8109841a 0x4cc45188a10192)) (q (w 0x16cc44f85b7108a 0x16cc22484c70992 0x16c0c38b71112a 0x10434440c98066) (w 0x196a096c6930aee 0x22b4301842b89a6 0x1c2c3e887af0c8a 0x1bfc33344318c82)))))))) (q (q (q (q (q (q (q (w 0x81c3ed88990ffe 0x7840fc820b041a 0x2dcc09688b10862 0x219c2da88451146) (w 0x2274454841f114e 0x4cc52181e088b3 0x21140d488228ccf 0x16e20d4c2070422)) (q (w 0x2cb442246ff83b6 0x3442f447638dfe 0x11643b140d18f42 0x16c02a8187112a) (w 0x2dc406484470066 0x1a4c5a6812c8067 0x229c4338b308193 0xae458c412d9142))) (q (q (w 0x78408e812c88b3 0x10c442288970346 0x228445185b508b2 0x1562096c5b3113a) (w 0x1dde3ff81490af2 0x22a4223812d040e 0x16d442285b30066 0x229c06488b11146)) (q (w 0x183c2fc412d90ce 0x1a5c3424a4384de 0x171a541c5cd1493 0xd045ba4b2d899e) (w 0x14bc598c689165f 0x2d76450811d0ab2 0x1a225b8c43103c1 0x2d745b84b738d2e)))) (q (q (q (w 0x227445185b5108a 0x1dda5aec1870b66 0x111c0968b5d0352 0x16cc45180c91162) (w 0x2a0c45488a710ce 0xc7c205412d8066 0x2d7610088228eef 0x2dc63cb85cb0bd1)) (q (w 0xce01984591655 0x1ffc0d4812501ad 0x1a24020855b0b02 0x61c45388670d26) (w 0x1d8456d41a9908a 0x2a8c084841f0c82 0x228c26481a91162 0x227c2db84c7108a))) (q (q (w 0xd0459541a980b6 0x6a43b147618d12 0x2a0c09684490066 0x4b63178a488067) (w 0x18c41ec40338066 0x6a659589f50d16 0x3c0d4810116e5 0x208a019c8670066)) (q (w 0x1d8e2d181a987d6 0xd0444a81df0b86 0x2284422820716ea 0x1d8403a4adb8b6e) (w 0x228c3ff8adb113a 0x227c020855b0b02 0x219c34980c90d12 0xe245194041914e))))) (q (q (q (q (w 0x9b444c8381041a 0x2a940da825d07be 0x1a241ec868d0d36 0x219c5a483410c62) (w 0x21140028003114e 0x3261d5838480eb 0x288e511876184da 0x1d6450807516e9)) (q (w 0x208a0efc1df0b85 0x834100889907be 0x2ca444b876303be 0x228c5518075112a) (w 0x16dc44f88a1108a 0x226256dc8b10b66 0x81c10687ff1446 0x228c2da8845114e))) (q (q (w 0x288e43380031682 0x22c27880dd0fb5 0x78c32482cf05aa 0xce40d1843104ba) (w 0x1d8458b8387112e 0x1ffc011802f0052 0x1d42ad85710ab2 0x229c4338b411446)) (q (w 0x22740198003083e 0x228c45085b5108a 0x170c5b3865a80eb 0x22b43b1860309a6) (w 0x56a218c6410c8a 0x22642bc8037146a 0x82c10687ff0fb6 0x21144538867040e)))) (q (q (q (w 0x225a0adc8a30b6a 0x202218c6c70862 0xc8c06e80e10456 0x22b43ed864904ba) (w 0x171426484d309aa 0x229c43387630676 0x281c08a81809447 0x1e443c78a23068e)) (q (w 0x1a1434485c901a2 0x109c01180290d2e 0x15c43ff81470ab2 0x1d40ad84310ab6) (w 0x107c43388a11146 0x227401980050006 0x1a6c552825c80eb 0xd0458b868904da))) (q (q (w 0x56e3ad8416822b 0x5fc3ff469b8996 0x1b5408a8b748eb7 0x229c43388a10b72) (w 0x97208ac8950006 0x29401b80e10646 0x1ffc45687db0c92 0x49c26484d309aa)) (q (w 0x1dec3c785410b7e 0x10c406881f90f22 0xcec21688a710ce 0x1a242e48acb0ec6) (w 0x22842dc86970d0a 0x227444f800510ce 0x2d742e140d186d6 0x2a8c06881148863)))))) (q (q (q (q (q (w 0x2b6c03a88a31162 0x22a401980411162 0x18fa019ca83025a 0x5243ff40418b92) (w 0x3464db873480eb 0x27f42f441158b86 0x198e33186b2825b 0x1b56093821d16a9)) (q (w 0x1cd630184d30259 0x27d23bdc7910ef5 0x284420549fd8572 0x26c44ce865a9423) (w 0x267645488ad0c06 0x267239ec74f0e79 0x16fa4cec8ad09a6 0xdda511c65b16ce))) (q (q (w 0x134c32f4a358e7a 0x16cc22484c69507 0x2ca62ad85c295b7 0xe041c1802b04f9) (w 0x2d061a088949657 0xcc5aec64b0849 0x2bcc29e4033914e 0x2bce269842d0cb6)) (q (w 0x1d425b9c13303c1 0x1d4620b87950f96 0xcc453850b16b9 0x1d643c387ba96ef) (w 0xd545bec4170d1e 0x196c35386ad09b2 0x180c3d787c116d6 0xd044e0825c96d7)))) (q (q (q (w 0x1b1c44b83e5162e 0x14fc08e8133112a 0x19345b587d10eea 0x2bcc44e85b7108a) (w 0x2c244588aa30c06 0x145429285291142 0x2ddc44f864b084a 0x229c45288671136)) (q (w 0xcc27d86410cea 0x17a2579c8ad1152 0xa441c24b6b8c06 0x2bce57988a296ef) (w 0x1f6c3ff83251421 0x83410582071132 0x2846453886703f2 0x1ae2579c64515e5))) (q (q (w 0x2dfe30985f90516 0x184c5c0c26f0bf1 0x1a5419c86869707 0x14942938b50970b) (w 0xcc3258691084a 0x105a5a8c867114e 0x229c5ae47558eaa 0x17e40178444970f)) (q (w 0x17fa5c5c5f71713 0x26d42ff4b8d887e 0x27f45ba49b58bee 0x1734260843f0c7e) (w 0x134c300865a971f 0x1a1c5c7889d1716 0x1f443d78b870a52 0x227c551853d0eea))))) (q (q (q (q (w 0xcc27d86410aa2 0x2d444da8427115a 0x22844538af30b9a 0x182c35940339146) (w 0xce322803295e7 0x1b425a8c6910d09 0x48c06b4b878d22 0x15fc100818f0ffe)) (q (w 0x16bc58488230ab6 0x2e3e4538691170e 0x2e3c44a86911661 0x211444e88a109a6) (w 0xcc2da85b31146 0x2cc645688a7084a 0x1b6c302878716e1 0x141400b800116b2))) (q (q (w 0x12cc29e854108ee 0x1e843b4877512f6 0x1e3c3c487910fa2 0x1816269842d0b7e) (w 0x1a225b8c28f0c41 0x16fa5c7c6950672 0x2b6a5c8c54114aa 0xaec44e800300ba)) (q (w 0x228445183d30c0a 0x1274552855b0c76 0x1a24584859d092e 0x2cc444f8691170e) (w 0x229443388651136 0x22a401986270cea 0x22b44538425090e 0x2cc63ac84168c0b)))) (q (q (q (w 0x2e4e34685c90d09 0x1f14589c2c51625 0x26743d287c30c86 0x1e5434687cb0d4e) (w 0x226c2e485cb0d0a 0x189c33a88a510ca 0x22b426988a90c06 0x2e562ce86d08c87)) (q (w 0x1a343e887890b7e 0x180c2f489bb0f36 0x26ee45684d31152 0x16fc4d8859d15a9) (w 0x26ea56ac7890f82 0x2e5e44e842d0c86 0x15ac5ccc2c51399 0x2b5432d86610ade))) (q (q (w 0x180c452889b0f5e 0x2e6e4d486a695ab 0x2c5c5cecac30801 0x7843c8811d0e96) (w 0x16fc0c782010f1e 0xf843b188231132 0x190c2f5825f07d6 0x225c3cd870b0c06)) (q (w 0x134c56a87d10d8e 0x190e45688a90c4e 0x3c23e82b90c75 0x109c2ac8147027a) (w 0x1e1c3cb85cb0bd2 0x15ac3ff84170eb2 0x190c2ad85710ade 0x219444d86c7112e))))))) (q (q (q (q (q (q (w 0x180c33a88a510ce 0x134c56a87d10f36 0x189c4548487115a 0x228c422889d1142) (w 0x190e45885b50b66 0x10c23acc3d30d11 0x1f143c583eb0ec6 0x1d6434686a70f86)) (q (w 0x11ec422863b16ea 0x2a8c5cb86030b6e 0x22c445684871152 0x18144518643113e) (w 0x228401988a7084a 0x1816276866e8863 0x2a94335861904b9 0x1a2424b849d06b6))) (q (q (w 0x1712321c691170e 0x1d6604584b114ea 0x190a3e1c3af13a9 0x229c212803310ce) (w 0x6a444b46438862 0x12c25cbc1a3031e 0x2e862e28b9f8b1e 0x1f443da87890eda)) (q (w 0x78c385c70b0e22 0x2114105808b172e 0x13f45a5476d8b6a 0x14f4303801b0a0a) (w 0x1dd42f485ef095e 0x1e443e887a10ed2 0x16fc5c8878f0f12 0x278c56144fd885a)))) (q (q (q (w 0x87c5198b550712 0xfd4346867f1132 0x13f42d188230da2 0x1db444f8aa3085a) (w 0x18dc45187db0b92 0x125424e84ed113a 0x22c457d84c909c6 0x2294432889b0c86)) (q (w 0x229c21288a90066 0x1f6a218c8a10862 0x8341058899064a 0x9741f48b748a0b) (w 0x2e1c296835b1672 0x1a2401988a710ce 0xdca303c4310d26 0x181c45046438266))) (q (q (w 0x1da65ce88988c0f 0x120a3b6c1130a71 0x1dd631c863700ca 0x1f464548b6b1159) (w 0x2264561839b00e9 0x25ec543879c80eb 0x26ea3cec8ad0fa2 0x22a421686850b92)) (q (w 0x226c5ca84fc9377 0x1e6a4f1c8a510ca 0x278c450479b936e 0x2a8c4dd8afb0992) (w 0x22a4453889d1146 0x1a142e4889f1162 0x77c5978894936f 0x16742d688230402))))) (q (q (q (q (w 0x21144518aa30da2 0x1a244db85b71142 0x227c01984310c0e 0x15624dbc4310d2e) (w 0x1f440f08427023a 0x1e443a787a10e2a 0x8042e2878f0f26 0x2e5c2ce852d1046)) (q (w 0x22b426986d10b5a 0x14141288a988e2b 0x1da2282c8a71422 0x1b1c44b83e10682) (w 0x17143c787910e96 0x132428286d10b3a 0x229c344871515f6 0x172434b88451162))) (q (q (w 0x228c44e88a10eea 0x181c4db85b50b66 0x10c60198431083e 0x19416483d30575) (w 0x181e2ce85be8a0b 0x171a38ac42d12f5 0x141434547698992 0x173431b886714de)) (q (w 0x19aa218c4310066 0x97c2f545058c16 0x1e461cd8a328f1f 0x1012433c08b03c5) (w 0xac1c049b7871e 0x29f40f149bb8706 0x22c3ed4a7d8116 0x2cbe1d486b6950f)))) (q (q (q (w 0x173a29ac0f70a69 0x90c1a545cf848a 0x9ee11f827a8697 0x174a350c5e30d41) (w 0x90c1a445d3848a 0xaee12082ba8693 0xaf215fc241057d 0x8fc13f42bd8482)) (q (w 0xd1e121834684ff 0x187a32ac5e10ca9 0x177c310461f8bbe 0x18962ef86248c43) (w 0x281a311c5df0c45 0xff45774a078486 0x2afe1208abe95df 0x10ca347c5db0d1d))) (q (q (w 0x103c23c4433881a 0xa9e11c82a688f3 0x142219ac23b0669 0x8dc13245098822) (w 0x8f611e85ca84cb 0x2b2a2e5c1450ec1 0x103c5a547618486 0x2d2e2088b589597)) (q (w 0x13f236ac5650da9 0x1b6c00044fd8ac6 0x1b7636e80008db7 0x236bc6d70001) (w 0x1c5c12440018db2 0x1c5e38c82488db3 0x105a124c71b0491 0x1d5c20b47198ea6)))))) (q (q (q (q (q (w 0x1c1e3e78706882f 0x1bd237ec7c50df9 0x1d3c38046f58f6a 0x1c263a787088e03) (w 0x1c7a38dc7cb0f29 0x1f3436b471f8f96 0x1c663e687188daf 0x2375c7bf0dd5)) (q (w 0x1efc38b40018f7e 0x1d3e3df87548e2f 0x1bc220bc7ad082d 0x1e1c36d46f18f0e) (w 0x1d4e3c38b308db7 0x1cca376c7410dd9 0x1d0436e47338e82 0x8fe11f800e8dbb))) (q (q (w 0x3a127c24f001d 0x9040074245848a 0x90e121800e8483 0x3a126c24d001d) (w 0x210c007474190ea 0x1d5e447800e8eab 0x3a3c3c88b001d 0x224c00747959042)) (q (w 0x1ed6444800e8f5b 0x972007c7d9001d 0x2c12e4007800e 0x36006825c8017) (w 0x8f62ea84130479 0x2d8212ec5dd0ba5 0x81c5b245d38416 0x159c2af87528bab)))) (q (q (q (w 0x159e1bd8a068abf 0x90a3dfc029088d 0x19ba3e2c00b000e 0x3fc58747cb8946) (w 0xb2415e47cd800a 0x1d3420147cf87b2 0x100c371865e8fb3 0x210e36d87309043)) (q (w 0x21d63558a470a7d 0xdca444c9950d59 0x63c5b9488b8e7a 0x224e3278afa911f) (w 0x1a2a523c5271665 0x78a598c6870a52 0x2d6625a8b3394f6 0x1b7232ac2d30ca9))) (q (q (w 0x2d860f281310256 0x9125b2c69315e5 0x197a5cac14f0296 0x2e8e26b8b9d9542) (w 0x14425d2c0ff0a21 0x1b743cc4ba7820a 0x2eae17a84029753 0x10145d6c9970d59)) (q (w 0x19ac17a8601175f 0x1c5474bb18cde 0x1a225d9c00b001a 0x2ede1978bb589f6) (w 0x2c5c1c1826f078d 0x2cce59984b09773 0x2c525ddc08b09ae 0x52c1c14b15865e))))) (q (q (q (q (w 0x13ec29f4bbd8686 0x2f062208a8e977f 0x2cfa5e1c2890701 0x10bc2594bc5824a) (w 0x1d342004087810e 0x21d60938874978f 0x271632d89c5095d 0x21125e4c6490cdd)) (q (w 0xe6c3ad4bcb83c2 0x1d6e44c838900ea 0x14fa5e6c9b51151 0x9c11f4bcf824e) (w 0x21d61ca887497a3 0x1df25e9c6450ee9 0x10b45e64bd5978e 0xcaa5e6c8a7084e))) (q (q (w 0x1b42195c40b059a 0x1b8c33046558caa 0x4143e64bd7880a 0x1b441b386a08f9b) (w 0x2f6624b86368d43 0x22a457d84c913c5 0x229c2e485cd0cfa 0x278e21880331162)) (q (w 0x2c925d9c8a71765 0xb345d94bdb842e 0x2bec24e8ad897bb 0x2f325efc5cd0cfa) (w 0x14f421688a90b9a 0x26d25f0c43109f6 0x29bc2e682b91782 0x10c42878033114e)))) (q (q (q (w 0xf840ea875a9783 0x180c34686ad0da2 0x143c5e088a91362 0x29144ca8be1113e) (w 0x134c2df87890f16 0x10c401988b1115a 0x183c34c8bb28eb7 0xabc57d866b15b2)) (q (w 0x18dc31c8495092e 0x2f8e01988a70eea 0x19f45ef8b0115b1 0x10c43b1875b17c6) (w 0x1b0c44b88ab0066 0x228444e88a70d8e 0x97c2fc475b915e 0x28642df4be58c02))) (q (q (w 0x228c35f875a97cf 0x16bc212475b9142 0x1afc4504be98b5a 0x12b43c1859a97d7) (w 0x260c4bf81e30fa2 0x211456a8109172e 0x2f0426988a90b6a 0xcc44e88b1115a)) (q (w 0x142c212848709f6 0x2fb645388ab0862 0x8f45f68bdf17c5 0x109424387530f2e) (w 0x22ac01984310a16 0x229c36386c3112e 0x2a8c450889b114a 0x22bc458856b0ade))))))))) (q (q (q (q (q (q (q (q (w 0x1b0c4554bed97d6 0x2dd25f8c03317df 0x142c3b64b758ec6 0x2dd45f6476d8d2e) (w 0x1d6e45088a30eb6 0xb141aa8285139d 0x180c51186ad0cc2 0x2f0445489cf9362)) (q (w 0x14942128585090e 0x1b0c44b88ab0862 0x265435f88af0d8e 0x16fc3c6878b1542) (w 0x22c443288a5114e 0x228c45684d30ab6 0x32613780c897db 0x22744518b7517d9))) (q (q (w 0x2c6e2968b1a97db 0x22ac5f18bdf0861 0x109436386c3112e 0x1afc4578bf11636) (w 0x22843ad8bed114e 0x2fb610e84008eb7 0x2fc621c860d0bed 0x28462da8a111089)) (q (w 0x2fc25f9c4190ee9 0xec45d94bf58b9a 0x116c3354bf7876e 0x11943364bf988be) (w 0x101444c4bfb8cde 0x2ffe327842497fb 0x1a3a600c5cd0c6d 0x1a12601c6ad06aa)))) (q (q (q (w 0x1a9a602c6970a16 0x1a643434c039806 0xe12604c339180f 0x5c36e4c0b84de) (w 0x303625984af009a 0x14f42a080ed0a11 0x14246068772981f 0x3b629e854101da)) (q (w 0x2eca284c4271345 0xfcc20583ef063e 0x85c10a88990fb6 0x1e142d547db83f2) (w 0x13423c45ab8e9e 0x36a3a7c4b3095e 0x2fdc3ff47858936 0x85c10887db1132))) (q (q (w 0x4740a18bca8fb7 0x19842488b988287 0x170a5ccc6030cb6 0x2fde2008bcb9436) (w 0x1d9a608cbc70f25 0xe0a606c74f181a 0x11c42584c138756 0x17fc22f85f8982b)) (q (w 0x30660998ae0982f 0x2fec34c861b17b9 0x22b43228ad91412 0x28225eec4c909a6) (w 0x276456c4aeb95d6 0x24455749d98c8a 0x307627e88a89837 0x16fa4f1c9e317c5))))) (q (q (q (q (w 0x1e2c2578c1f8b1e 0x14f43bc8a3f143e 0x17242e68c1c9843 0x226c45287750ec6) (w 0x307645084ab10ca 0x9c454789fd16d9 0x305c19d83451766 0x2a3e21885cd0d16)) (q (w 0x10b43018b930259 0x22b454788a9133a 0x307432086450c9a 0x4b6218841917ba) (w 0x2b6433e8bf317c5 0x301c006499d8c8a 0x1dd4288864d020a 0x2f3430a84190836))) (q (q (w 0x10b445485cd1346 0x22b42698c21084e 0x229c09684fb133a 0x2a8c44f88b10956) (w 0x1afc45786c7112e 0x4b645086c31156 0x106c547c3eb0b61 0x125c3ba4b6d8832)) (q (w 0x278a5c9c5cd1802 0x278e45084ab16da 0x1e245228b6d17c1 0x278c45684d30b7e) (w 0x22bc455812d0b3a 0x1b1c35f86c3112e 0x4b644f8aa31142 0x22b24f1c35b0691)))) (q (q (q (w 0x300a5e6c4d31412 0x1eac3de85d9082a 0xb1414283550dbe 0x265433089b10d5a) (w 0x288c3c6878b1542 0x782142c6030b7e 0x11a45044355944a 0x18a43ce4bdd88c6)) (q (w 0x22941428a230c56 0x22a430184d310ca 0x26546014629915a 0x2e643a987b10f76) (w 0x180c14285a10b3e 0x8f42398750850b 0x134c3018735138a 0x1d464cc84008e6b))) (q (q (w 0x208c44c8ac30402 0x1b4434683eb07c2 0x176457b8b128f3b 0xcec34347b18fa2) (w 0x19345d987d18d32 0x10e44d187750c2a 0x50a30ac4190b9a 0x6a20a1c5930b76)) (q (w 0x28640a185c50fb6 0x196c3dc87b71392 0x1b1c44b86410c9a 0x50e3ce86c31156) (w 0x47403a8a871515 0x22642ac82f50646 0x2fe45fd8bb31422 0x1a641f483e117ba)))))) (q (q (q (q (q (w 0x19144ce8ad90862 0x8ca03ac8b10956 0xf843ce8bb31826 0x1a0434c83e907d6) (w 0x154c45486d10c06 0x10c45e080330eb6 0x22b42da88451162 0x225c0a481428353)) (q (w 0x50e2b887ff0d8e 0x1f6c1068a131045 0x1edc50c87630b8a 0x225c320864d0cb6) (w 0x134c36188ab0d8e 0x1b4433e87748b77 0x16d442285590b76 0x22bc36188ab0832))) (q (q (w 0x16ee25588a10d7e 0x2c5c1c1828b1765 0x1e7434c83e90cfe 0x1cd432086d10eea) (w 0x15ac0a185bb084e 0x22a430182850ab6 0x6a420c844b0c2a 0x211403a88ad09a6)) (q (w 0x219444d88a50b6a 0x1b1c44b88b10956 0x1afc45786c31156 0x109203ac12d1142) (w 0x10c45f1850b17be 0x1ec20a1c645114e 0x1d4c3cb87a9047a 0x15bc2b584870e6a)))) (q (q (q (w 0x22a431484250c06 0x229c2188bc10a16 0x225c458889b114a 0x22bc36188ab0d8e) (w 0x6a645684d30d7e 0x1e0c0f184ad0b35 0x134c2438ad51306 0x2e4c45684251152)) (q (w 0x4245cb84fb0a16 0x10c401981430352 0x225c45884ab114e 0x22ac35f88af0d8e) (w 0x1d42ce88a10d86 0x2db409685b5108a 0x2284363889700ea 0x120c004851080eb))) (q (q (w 0x50e216853c825b 0x27520d4c3410701 0x3cc08c42858712 0x2eca225c183030a) (w 0x1d445144ad87d2 0x166e017827a80eb 0x17da2ddc64f0da1 0x306a2cdc5f90b36)) (q (w 0x15dc21246158996 0x18442fb46298af6 0x17dc22e8b8a8e6b 0x160c2c084248eb7) (w 0x1e0e1dd840a8ec7 0x1e76296849d12f9 0x1d9a3d4c3bb0d71 0xcfc1c347b18dba))))) (q (q (q (q (w 0x14a42f985588fb7 0x52435c86b7070a 0xe8c35b4865875e 0x22ae1d686b8914b) (w 0xa4435c497d8c26 0x266632286190cda 0x28224cec03d0305 0x49c44a49c58c02)) (q (w 0x1b9626486e49423 0x2a1e1fb83f91765 0x2b0e35885f10709 0x19c256ac4c91799) (w 0x152c2fb4b138992 0x22be5f588ae96db 0x11743ad85470861 0x22922a3c9a30b9a))) (q (q (w 0x2e4c5c348a58d2a 0x171a019c6110066 0x48c0f04b999436 0x2f3650c85c69783) (w 0x2f7e34a833b0d11 0x10041c489d5163d 0x1b1c44b83e11132 0x8442e187930e9a)) (q (w 0x15242ce85af1046 0x10c43ff8b871142 0x18a42bd857f0c96 0x1d42ad88a3114e) (w 0x26fc2f44823915e 0x14f434387790b92 0x1494288842d020a 0xcc21888a909f6)))) (q (q (q (w 0x156c255860108d2 0x2842019c89f0d22 0x1a242c187ff0682 0x162c5c884fb0862) (w 0x156c3638c21112e 0x151c56a88a9085a 0x1a4445184ab0066 0x208c44f88af00ea)) (q (w 0x14fa019cbef1142 0x22145228373176e 0x22822a3c4010e86 0x1ec423c40338066) (w 0x13400b84150a02 0x25ec25980ed0a7a 0x2e443c48a73148a 0x362026c4d30b7e))) (q (q (w 0x2a3c5c347b180f2 0x12b61b084ac9047 0x2ce445086c7112e 0x22bc01986910d6e) (w 0x2e9c343403380ea 0xa5431040758d0a 0x275623d84249153 0x2c22508c2cb0575)) (q (w 0x109256ac41b0d3a 0xeec5fe4b1f8d3a 0xc743374ba78712 0x15945e74bb78c92) (w 0x78c0c58b60979f 0x2f865b3865e96c3 0x19145ee8b1b0b09 0x2fae118840a97c7))))))) (q (q (q (q (q (q (w 0x16c24d4c9a90b85 0x4cc0f24bfd8836 0x271626489c49837 0x17f257cc49715f1) (w 0x4745df4c1d8c02 0x2b162718ac4977f 0x19145ee8b1b0849 0x2b6429384309843)) (q (w 0x308c2e78a469847 0x138c3318425170e 0x1acc30b8af3114e 0x107c2c244e38d22) (w 0x4cc5ab4c238832 0x309e1a283d8984b 0x1502580c4971601 0x1f0c3ff4c29884e))) (q (q (w 0x1d4c3dd47c3912a 0x1a245b98b409857 0x1b1c44b84fb0b2e 0x4cc09287c29683) (w 0x225c5a0853f023a 0x1e4c4e486910d8e 0x1f0e2e18789148a 0x225408e82850d55)) (q (w 0x2d045b981e10d1a 0x21142d9889f0b2e 0x228436388970b6e 0x12b2142c033113a) (w 0xd0458b83830516 0x14fc08e8133112a 0x22c43638897050a 0x272452289950f86)))) (q (q (q (w 0x170c3c987890f16 0x22842db8845113e 0x22742d98285915e 0x2b542d844ad8066) (w 0x18ec5378a8708f6 0x2ecc32682c9170e 0x1ffc35b8b39076a 0x156c55185650d22)) (q (w 0x16cc44f88a7095a 0x228c4578033113a 0x10c2256c8a117de 0x2f7458d83430a22) (w 0x4741d786b70706 0x2d1c0f088950ffe 0x227c3488b9716e6 0x228a3e1c6451142))) (q (q (w 0xcc44e85b3050a 0xbd43a18ba6850b 0x1ffc33786b71306 0x159427186910f86) (w 0x1914142855b1546 0x16dc42285b3113e 0x228c4578033113a 0x4244508bef095a)) (q (w 0xcc44e85b7108a 0x2d9c2e340339146 0x158c2e341098cb6 0x12b613c8b8c850b) (w 0x138e13c843f0bf9 0x1f0e2fb84691369 0x1a823ffcb9b0b8d 0x1ae2350c41f0c9e))))) (q (q (q (q (w 0x22763098897877a 0x228239ac4350e69 0xce451803316ea 0x1982453c4c901ad) (w 0x138459388af96ce 0x2a1e281853e9163 0x1ada551c5030a79 0x48c5a74b418d3e)) (q (w 0x2dd639e837496cf 0x2e362708be1164d 0x8fa5cbca590d51 0x173a5cdc02b01fe) (w 0x2e9e15a82f104ee 0x2f762d183eb1049 0x18ea5f0c6c3118d 0x85c45f4bef856e))) (q (q (w 0x30be1cd88cc985b 0x1712618c5711001 0xad41ec4c338f26 0x30de2e6863e986b) (w 0x22fa44acad71129 0xae41ec4c39842a 0x15c41cd8bf69877 0x30fe39382de987b)) (q (w 0x31060cd819f0db9 0x310e17b82fb0db1 0x29da622c5a317b5 0xbec1244a7789da) (w 0xd6c1ec424985ee 0x34005886a988f 0x1a12435c0071186 0xbc2297c52f0a4a)))) (q (q (q (w 0x9ac2fe4c49814e 0x31362e6852e9897 0xbba627c23502f5 0x14942884c51861a) (w 0x2b9c13f82f298a7 0xbc455f82f298ab 0x315e18c82f0957f 0x2e9262cc26b0bf1)) (q (w 0x12642414ba58a4a 0x17aa62dc63f0c72 0x29d42584c5d9302 0x30ae6158c0294eb) (w 0x102a435c8c310d5 0x318618f8c5f876e 0x318e45e86c71165 0x2ebe17f8603175d))) (q (q (w 0x1092632c28f04fd 0x1734626875b08d2 0xcec34a868698cf 0x31ae114840a98d3) (w 0x19ba636c26b05d9 0xedc4354c6f859a 0x63c0f14c718762 0xd443dd868e98e7)) (q (w 0x31de10a881c98eb 0x1b9c63cc25f05c1 0x31f64fd85ea98f7 0x17fc300825f1315) (w 0xc3454c4c7f8bee 0x12542794c8184a2 0x28de51b84049907 0xd1a642c0fd0485)))))) (q (q (q (q (q (w 0x321e345868506be 0xbca644c2750709 0x28da645c241047e 0xa3c13d4a37871e) (w 0x1fa2646c5f70bfe 0xbfc17e894309d6 0x324610e880c991f 0x1faa649c2130805)) (q (w 0xbfc17e895109d6 0x325e21c8c8c992b 0x18da64cc4410bfd 0x2582508c63f1422) (w 0xbfc51b4c9b9536 0xa7c37382dc993b 0x26de17f89b6993f 0x17fa393c72705b9))) (q (q (w 0x2852650c0270052 0x2532651c14f0296 0x1a244a94ca584c2 0x2d6e2648b5a994f) (w 0x9f2654c63b1281 0x11742244cab8be6 0x1ac0368ab08893 0x64c08581be80d7)) (q (w 0x64e3488b6880db 0xd6c31e83d3068d 0x18f632586d1092e 0x41431e862900e9) (w 0x14bc34886870d0a 0x17844118346995b 0x18f42978cad04b6 0x1a443438685020a)))) (q (q (q (w 0x177c1f487c484b7 0x2ce43598a0706b2 0x1a14082825b0d6e 0x18fa12dc6910d0e) (w 0x1f5a24cc6390932 0x1f9231ec08d0132 0x32b631e884f0112 0x422657c42d0965)) (q (w 0x329445f410989a6 0x134c53a85c69963 0x32d6099853e9967 0x23c4425820b0fc1) (w 0x213c0c6882c996f 0x48c5454cb991a6 0x32f614886b49977 0x323265fc6490c71))) (q (q (w 0x33062418003088a 0x23aa661c4d30961 0x196c32e84d305fe 0x331e10b881c998b) (w 0x10b438a86e10ed5 0x23ac04c884a8dc3 0x2c00387569993 0xc240034ccb92ba)) (q (w 0xc243e24ccd861e 0x1c4374ccf861e 0xbb2668c8dd0016 0x2c0038241047e) (w 0xbb402d8bd099a7 0x346684bd185de 0x334e0068cd299a3 0x2164003800b0ea9))))) (q (q (q (q (w 0x21ca66ac859001a 0x23d4003800b001a 0x9cc0a2838699af 0x2bc05a887299b3) (w 0xaac05a824099b7 0xaae18682ed05e2 0x16d4476856311e1 0x26a64d486aa99bb)) (q (w 0x337e0d881b310e5 0xf02670c2c907b1 0x338e145835906f2 0x1112672c43f0061) (w 0x17342ff4ce7982e 0x23dc21688ec99d3 0x33b62e685f899d7 0x33be148828b05d9))) (q (q (w 0x1442678c97f0bd5 0xb4c3684cf38a4e 0x33de2d886d099eb 0x178c21084230bc2) (w 0x33ee3288c8099f3 0xab467ec64d0c71 0x34065398c1499ff 0x340e148828b05d5)) (q (w 0x341626a84e11241 0x341e42085710ff1 0x34264a385711019 0x342e10d84e11355) (w 0x343646c85a3104d 0x19b2687ca730961 0x11d42584d118c8a 0x2ac057800e9a27)))) (q (q (q (w 0x2b2c2584d15816a 0x345e13983869597 0x34661d983b9000d 0x346e2ad84d50b8d) (w 0x36407084a10101 0x60c55c817a9a3b 0x347e09f803b1573 0x18fa690c2b518b5)) (q (w 0x15945c84d23856a 0x2ba62348ae89723 0x102a692c2b519dd 0x9dc1784d278772) (w 0x9a46244d299942 0x9a405382ea9a57 0xac1784d2d8622 0x34c66428d2f804a))) (q (q (w 0x2dc2699c3850702 0x2dc635a86b708d2 0x4e22b80130069 0x13da69ac69d0d6d) (w 0x13ca27ac4f50832 0xb3c17644f7883e 0x134c2e24d378596 0xbc402e82be9a73)) (q (w 0xa2c1288cef1a77 0x180c32e4d3d8522 0x33526a0c2ff1a7f 0x12ba6a1c31d0646) (w 0x171a397c53d0e5e 0x1afc4294d459456 0x5401a4d4790c2 0x3342e384b308ae)))))))) (q (q (q (q (q (q (q (w 0xd9c56c401589aa 0x115e305866c806b 0x214a6a4c6c310b9 0x35364248d4b8d8e) (w 0x35244294d4f87d2 0x21826a9c6451aa3 0xa443394d558d7a 0x21743488d549aaf)) (q (w 0x21726aac9991672 0x356e5048d598d7a 0x28642e185a310a5 0x207410e84010e96) (w 0xef41f5884b0ff6 0x186435a83890772 0x19146ac4d5d8ab6 0x13246ad4d5990c2))) (q (q (w 0x356e3a58a190b8e 0x85c20182f50cd9 0x356a6afc3eb103a 0x35646af83eb198e) (w 0x357434888610ab6 0xf844254cc78c32 0x355442a8cc71ab3 0x2182663c3e519aa)) (q (w 0x331c6a64d558d82 0x356e2778424998f 0x3576234845d1345 0x126434589fd1a99) (w 0x192c6004d5f8b9a 0x184c2fc4d6188f6 0x27f436388489ac7 0x214c3aa847f0c7e)))) (q (q (q (w 0x29242e68b310a1a 0x10fc21a8d61084a 0x120a21ac5cd10b2 0x41403284351abe) (w 0xb3466a450d800a 0xe12524c60f0cde 0xd1c52486250532 0x107c24a80750d32)) (q (w 0xb401786330906 0x1d5421d84411716 0x173421a80650a1a 0x13842b18b788a1b) (w 0x1f5c4258855043e 0x125424d80dd07c2 0x183c14a885f0906 0x8c66a88511716))) (q (q (w 0xabc220843b1942 0x1734286833b13ea 0x218c21a884f084e 0x1442286c06508e2) (w 0x1d52524c445000a 0x29226afc4410a1e 0x1a2c5988d5f17e6 0x173431980650a1a)) (q (w 0x2884170450d886a 0x10e40968b6e9443 0x126431c84350836 0x1112096c5cd0a1a) (w 0x10942418003180a 0x21642868499025a 0x3012096c4350b9a 0x300442c8b5d0b9a))))) (q (q (q (q (w 0x1334615450d825a 0x2a843e0865b09a2 0x15a429e8779148a 0x13ec29581810ff6) (w 0x217c31286850532 0x145462686450d2e 0x1804011802d16ba 0x14344288b8b088a)) (q (w 0x19d442b884d10b2 0x10d442784270b9a 0x4b4600864110c6 0x143617a80dc89a3) (w 0x292617182dd195a 0x18f425984d510a9 0x166a31ec0dd0fae 0x18f41448cd51812))) (q (q (w 0x2114524872d0ede 0x109c56782b700ae 0xa7c60082cb109e 0x117c22d812d0c7e) (w 0x305c12f843508c2 0x21d202bc5cd09a2 0x3e40c087fb0ad2 0xd1434584fb1736)) (q (w 0x9bc13588471422 0xb2c34c8cd50516 0x1a342e6863f1802 0x214402b875500ea) (w 0x10e421d8461182e 0x4b4268841b08ba 0x29ba02bc5cd10c6 0x2e0c66a864d0592)))) (q (q (q (w 0x1a4412d86870672 0x335202bc0570b9a 0xadc1588c8d1812 0x17342ff828f0006) (w 0xaea096c0571346 0x41419d875504ee 0x95c34c86850d0e 0x4b402b85cd0bfe)) (q (w 0x33541578d4c825b 0x17342ff828f025a 0x3532096c0571346 0x335434c86870676) (w 0x268c2ff828f0c9a 0x1734096863900ae 0x4b603181ba80af 0x10d62b18569101d))) (q (q (w 0x10d440d856512a9 0x24a42b8880a8877 0x1a04082834a88bf 0x117c49b44d186be) (w 0x1594489443b8876 0x174176463d9012 0xe0407e834a80bb 0x51c0c14845870a)) (q (w 0xadc50048758076 0x17602e82f09403 0xbc2508c05710c1 0x2f02524c295051e) (w 0x343da4b6f83f6 0xecc4ac8d190016 0x9ac6694bc18772 0x1aca5f9c5dd0b9e)))))) (q (q (q (q (q (w 0x178c21185df0b0e 0x87c42a4d19883a 0x21aa4f7c9ef0fae 0x1b7218dc31b063e) (w 0x28726afc15b011e 0x1ec1fd4d61842e 0x11a423681849acb 0x107c2c34d678c46)) (q (w 0x15245d24d698832 0x2e960a88ca28a93 0x32da638c3a718e1 0x8bc63049ef93de) (w 0x117e21a845e9947 0x1f12009c2830025 0x19dc63a4283801a 0x1f1612c8cfa8cef))) (q (q (w 0x345a63ac2ad18a1 0x15e43b64cb782a6 0x1db62118ad48af3 0x347a56aca9b16e1) (w 0x15dc4324b7184a6 0x1f603e8d6490cb 0x30606080030185 0x30e0ac800502b9)) (q (w 0x32020acc5ad0af1 0x145b8415d84b2 0x2dc610e8c3c8af3 0x10b426a808d0965) (w 0x4379809c987b 0x320646e8cd0813b 0x2e22668c6451191 0x13ca5c4c9a30b9a)))) (q (q (q (w 0x33ee338866d093e 0x345e01785f318c9 0x347e3ea84d51059 0x19415fc2cb057d) (w 0x17415f46338c66 0xe7c66942bf85da 0xe8c1c14d65874a 0x35b621685ec9ad7)) (q (w 0x8f26b7c25f05e1 0x12542414d718f32 0x35d61ad83829ae7 0x10846bbc5e10ee9) (w 0x19b26bdc5dd1af3 0x2a626bec5df0bc2 0x1ad26bfc27504ce 0x1a4456a4d818d22))) (q (q (w 0x361613a8ad49b07 0x361e0a58343070d 0x20a26c2cd850709 0x305c3124d898422) (w 0x168c3f44d8b8bf2 0x363e52380749b1b 0x18e431b80650575 0x19416382ba9b23)) (q (w 0x1b42032ca6f1802 0x1e3c1c24d938cfe 0x36561b386b48f1f 0x365e3f584d7122d) (w 0x2c6ccc00d1915 0xc26184830f199a 0x1c005800d0f59 0x17fa6cec9611b37))))) (q (q (q (q (w 0x174431c4ce799ce 0x24e454389289b3f 0x3ec0da4da192a6 0x20625380809b47) (w 0x19b26d2c1490705 0x17746b24da78c62 0x2c00682449acb 0xa0a6d4c5dd000e)) (q (w 0x3411f4dab866e 0x36be30186a89b5b 0x6fc085810d00d5 0x62436e406b8382) (w 0xc64177410b8316 0x36ce05382f29b63 0xe126dac4710c75 0xac1c14db7805a))) (q (q (w 0xe0a6dcc3410352 0x36ee015826d1b56 0x36f62e784410bf9 0x36fe01380250709) (w 0x119623284630d71 0x2b926e0c437098d 0xe0a6e1c3d900b6 0x5341c14dc581f6)) (q (w 0x372613a83809b8f 0xe0c1c2826f1b55 0x37361378ce69b97 0x262a076c42d01d9) (w 0x262e1ca8569024e 0x373e1b08cef1b51 0x37461d183ad1b51 0x1ada6e9c36716d1)))) (q (q (q (w 0x28bc1ff4dd5877e 0x2c00687fc9baf 0x1ff640880071022 0x3400580070f69) (w 0x99c1c2481192b2 0x1c1204dd98756 0x16cc48a4ddb801a 0x2c00381c89bbb)) (q (w 0x19b20e4c91b001a 0xb826efc6b50d96 0x29d42e047298e52 0x20c22e0c08d08ea) (w 0x78c4f38a75831a 0x378e35e88e49bc3 0x20426f2c60b0b35 0x1b046404de78d7a))) (q (q (w 0xa0c5368ccb07c2 0x1a8c64d800d1b52 0x1aea6f4c3ef07e6 0x1b044b64deb8ec6) (w 0x378c4704ded8d8a 0x360468883e11bda 0x378e6f483210c32 0x1f7c46985a30b81)) (q (w 0x238441388d911ae 0x37a627684248b83 0x379a53ac1a314e9 0x3400387570c8a) (w 0x17841418a6d0016 0xecc1dc86511b52 0x2b4c5e04de79bc6 0x37b65368ccb0d7a))))))) (q (q (q (q (q (q (w 0xee46d482430482 0x37b26f7cde30766 0xea41e48a070576 0x378c1d983b91b52) (w 0xf8446e4ded85ae 0xecc6f780071bda 0x34426f6cde30772 0x332c35e8bc1080e)) (q (w 0x177c1f08a0714da 0x36a41d48ded0016 0x281e6f183b30772 0x108c21083f519ed) (w 0x379c503800d0bc6 0x281e6f183b30772 0x2ecc18b8d7d19a5 0x378c1dc83b3140e))) (q (q (w 0x4cc091880a940f 0x2c1e1308b069767 0x2202503c3f3140d 0x1c3ca88830b46) (w 0x220a5e0c00b001a 0x33de005800d000e 0x379e10a82110fa5 0x6660cc81a31039)) (q (w 0x23526f6c18f104d 0x37be4018849024a 0x2ecc40081251175 0x98409188129767) (w 0x231c68988b89be3 0x80c10387ea9a27 0xb7c4ef89e68407 0x33de4a58cf69be7)))) (q (q (q (w 0x2a526fac00d1995 0x2246f94df784c2 0x233413089689bf3 0x234c26a85c09bf7) (w 0x170641387df042a 0x12d26fec4eb0ce1 0x38062168dff8132 0x3502701c13306e9)) (q (w 0x2c523d9c2ff0f66 0x1aa44fc85eb0d1a 0x2c564ca873715ee 0x17aa67ec2af19f9) (w 0xb34176479f8f3e 0x381e17f84029c0b 0x260c4a88e098e86 0xe3c10284009c17))) (q (q (w 0x36ee6dd83849c1b 0x383e09e81470481 0x24e2708c099122d 0x2245454e138d8e) (w 0x1ccc3de4e1585fa 0x178c2ef86b28e67 0x2bc44bc88fa9c2f 0x2bc6148832892f3)) (q (w 0x37c06d82930651 0xed41de81c88653 0x386e1a086889c33 0x2b7e1c78adf136d) (w 0x25ba6d8c0ab1b61 0x1b1c36188e7056a 0x2bfe12b8afe9c3b 0x78270fc6c7124d))))) (q (q (q (q (w 0x9d469b4e219306 0xb5416780de9a6f 0x388e13482f085ab 0x2fb26fcc2a51bf1) (w 0xe6c5f64e258e9a 0x1ab44cb83fe9c4f 0x38a635f8926932f 0x17417880a713e9)) (q (w 0x38b602582a69c57 0x38be185831110f9 0x38b616e8e2d05c1 0x362a596c56f1659) (w 0x1b7a718c5f91492 0xbe617c8393071a 0x10921c6c2b31b85 0x9842f54393982e))) (q (q (w 0x38ce08e81e09b87 0x24ba71ac3e90015 0x12444e64e378b9a 0x38e615b82ee939b) (w 0xbba549c0a11525 0x32846734e3b8166 0x2e413982f09c7b 0x390630586b49c7f)) (q (w 0x358e2e6826b1ac5 0x390e189830d10f9 0x191c722c47b0c75 0x4e40d381f69c8f) (w 0x1a2c59885108273 0x392604282f0834f 0x1112725cd3b18d9 0x4bc3694e4d88b6)))) (q (q (q (w 0x1d8c5b284249c9f 0x2d965a984ed09de 0x17fa728c60f1a21 0x2aca729c2f1098a) (w 0x119c3384e558d1a 0x13844944e5788da 0x387e70f88d49cb3 0x2aea72dc56b02b5)) (q (w 0xd940bf817b0042 0x9c6324abb86c2 0x39764c181e298cb 0x397e4c183cd03c1) (w 0x3832730c98517d9 0x192c2e74e638e86 0x397c3a14e658ec6 0x39a632284569ccf))) (q (q (w 0x193c30c87630d71 0x168c6b04e6b877a 0x39be10b89289cdb 0x34f614c8d111a79) (w 0x26aa62fc22718bd 0x184c6c04e7189a6 0x39d62db89129ce7 0x37f273bc4ed0ee9)) (q (w 0x128c2124e798c02 0x2aca73dc66f153e 0xdb40f24ab3932a 0x8f414385ea9cfb) (w 0x1b7436987990db2 0xb74171808f012a 0x4a4727428784c2 0x1e6639582e28db3)))))) (q (q (q (q (q (w 0x1e5c727c23d0bd5 0x79e36c81e69cff 0xb72740c56f0b7d 0xccc1e5828705ee) (w 0x22144bf89f90662 0x1b143608743134a 0xa1e130820d0802 0x96a198c69d1589)) (q (w 0x745d443338b9a 0x762f585ed047a 0xf2e04a808f0db5 0x20ba082c105068d) (w 0x191433745ed87ea 0x173434b83929753 0x3a0e5d988508727 0xb7a73dc52d1cf5))) (q (q (w 0x173467349df93be 0x1c643bf85749d0b 0x356e2768d5a8eff 0x4744d28c790709) (w 0x31e62018a0f0e86 0x3a1e191831d10f9 0x34c2744c07901bd 0x9d4644838100ba)) (q (w 0x34f61898d3c9a63 0xfea699c05d1a65 0x168c4934e8b84a6 0x360423488a89d1b) (w 0x180435c48a98e3a 0xa645c04e8f8ab6 0x3a462e68c089703 0x1a3a1c9c64b0725)))) (q (q (q (w 0x146e35486ad0a36 0x183630684ef0ce1 0x19742ce8641170d 0x36042ad8601164a) (w 0x11742fe4e938e3a 0x160c35c4e958b0e 0x1c72308c3af0c22 0xd841c04e978ab6)) (q (w 0xa643364e9986b6 0x305660a863a9d37 0xca274ec09913cd 0x17c43ba4e9f859a) (w 0x3a861c884008be3 0x2092751c2fd1649 0x210c19a4ea58722 0x2b4617e8ad09087))) (q (q (w 0x306c2e384d5109d 0x1d0c3a589831432 0x2c11f83869d4f 0x3aa66d5800d000e) (w 0x17142b184d51249 0x183c6fe4eab8b86 0x3ab64428a029bfb 0x2a4337808101b9)) (q (w 0x1c0c0d24eaf89d6 0x223c4a341a58002 0x1d0c5d580dc8e07 0x260c264805b00aa) (w 0x5140f083550f5a 0x218c0fc811d02de 0x2322758c187044a 0x150a759c86b0c32))))) (q (q (q (q (w 0xca75ac40d0822 0x21412f82db05e2 0x3bc42142db85ea 0x2243f440ef8476) (w 0x291461484c69d6f 0x100c5078743010a 0x4cc0b48b729853 0x3ae62ad8b2482d3)) (q (w 0x2b9a59fc58b167d 0x2245074ebb8166 0x3afe2168ac89d7b 0x96a6d9c2b51b65) (w 0x1d8c35b4ec18d06 0xb4c16684569d87 0x15842678b549d8b 0x2e417944298852))) (q (q (w 0x3af617e8ebc9d8f 0x20f42b18b43111d 0x2243ea4ec992e6 0x31ca765c88f1836) (w 0x2cec45e85c31366 0x1fda59dca53104a 0x3aae75585c30ac6 0xa164208d1f0509)) (q (w 0x1fca766c46d0085 0x341668287e509a6 0x33da5a2c18f1689 0xa7c0204ecf8c26) (w 0x380417185ef08e2 0x17f2020c261085a 0xb6c60d4e018c26 0x136e26d8aae9da3)))) (q (q (q (w 0x251a068c0d106e5 0x3b562e18ed38ac6 0x2b8276bcc3d127d 0x161a76cc38f024e) (w 0x1adc35a852d08d2 0x250c720893e9db7 0x186419186709dbb 0xc2c1774edf89d6)) (q (w 0x90a771c2a91dc3 0x30bc4004ee5814e 0x2bd44024c2f9582 0x49c3fd4ac19582) (w 0x32fa57ac53b1766 0x2640f24cbf855e 0xc4413382f09dcf 0x99c5bb82f09dd3))) (w 0x376e0058dda9dd7 0x3bb634f83b50d6d 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1188999232510689289),(10,3925385817382702699704222881551757502893400078),(14,487303293079916755378264737578398718771210),(25,1425454),(26,132506923532469),(32,487339850825477463171564712908468257021966),(38,1271296301560332348942882221340195510901293090),(43,1094503917570736158),(46,96768768655499),(50,73450951463264431780536494),(53,3166841946425577551089311086220187494791651334),(54,85837127803393394184757267),(58,1099011914909532372),(62,7564029863616033464461),(64,1067447680156934282),(67,12322888955985366491143),(78,1582191371073917348503010435743750),(88,5866722219609308217422),(96,927837191354318991),(97,963870386419859607),(100,1040432130579177622),(104,1589801458478759958),(107,29319698112917294823981078),(118,3813882065134531181969828853543102339344777250),(119,282270278373146871828672757766),(122,121508115734677),(130,950361788171845811),(132,34156139369260888915304480),(133,123615100178952994481725446),(138,1400672816600907808),(150,914332989542064274),(156,5903674262249740066958),(161,12618036865563303231567),(172,1094492921246490777),(173,15052993570294320398402),(174,9150670557827942441133),(180,26296202859679909463449626),(181,106691061284777037918363670),(201,1121529913046163639),(204,711654509138894875),(210,1825580289944514897476308764278790),(211,1094498968627724434),(212,1094477526137757862),(219,102265185861787),(220,7822338331537795268742),(228,927840490828922958),(234,14832279698),(239,240188176272918695816242397215),(243,7890565457472276351061643988418570),(257,79167052046361),(286,194621209395299),(287,91819019944070),(288,94018043199622),(289,98416089710726),(290,124804368777350),(292,122105197422654854925770786),(293,92918531571846),(294,95117554827398),(295,99515601338502),(301,1121529913650462902),(302,16242262243),(306,10847144912192706764806),(317,819750800968704134),(318,1035923583082487942),(319,1035927981128999046),(321,1026919683100868776),(322,7140022261010309280721860789796892),(323,1349335297463591631180592896369165423851356191),(334,7416487435123968778406),(339,10994736881380184383498),(341,8892118868581690892434),(349,837765199746654346),(350,1053937981860438154),(351,8744810635517526139046),(362,8744693534779314937998),(365,3288653839),(380,8295805143538884275084386078416930),(388,8412584591307564245134),(397,7121262966551994310710),(404,4868293345967603203088656224075916),(405,72542670448848202592682128),(408,9187582063122516156623),(409,1121529913650503862),(410,11289920815357093109778),(419,837769598330101906),(420,1089971177462849682),(421,1089973376486105234),(426,29319845686869884500394006),(454,842270998598623371),(457,74055672636498179599925414),(481,1116998273120780440),(482,11806208971939372072977),(485,122406174417886809864421391),(523,14794739153262386675778),(532,3579060206902842753046),(533,13577312604388730871887),(536,8966176081197418266670),(537,12027736550504451858438),(538,83571004612695),(541,136353804386393),(548,1035947225669755014),(549,534854176828936409132123234440),(555,1121528814205984944),(556,8966176068551893532811),(559,117657945710681),(562,136903225057464),(572,12175328519691929477130),(588,129207784546474),(598,1040455772629557383),(616,134704335896755),(621,136129065361747252246513225262754831613958),(625,1044962121035997319),(634,131955422773392),(635,959381633421082768),(638,1349335297463611990350640413746811213680492578),(642,1121528814205984976),(644,1094503917638443079),(646,7674498634683864121393),(653,113652751966364216383176756),(663,133605831155925),(666,116560246309013),(675,4949509608749678336012163389587478),(676,14564352151),(687,122408203798455938494070850),(691,837771247530205330),(700,55616823422433217888854151),(702,1026940026482163865),(717,8560329705972183711912),(725,247616118703174372530829410332),(733,134156593627341),(736,4746593934771483100679847805403183),(741,100616656593031),(743,15705358563),(744,16242229475),(745,3579064710499651502097),(746,3579060201952221806617),(748,1639370194860736556),(758,117660696887324),(760,71335294376443485393354919),(770,1085497266327126161),(771,1585388571379564624),(774,1085494517279621265),(776,1121523314298642585),(778,1115169303443433507736411460740919381498912774),(783,1117024664621465768),(784,1080992019110232232),(785,1117020816129196200),(786,1117024664621220008),(788,1121521666105204940),(793,130305752514731),(798,7896134288640320413774),(801,11437373169657520209951),(810,1099010266179010764),(817,9187577559523492823249),(819,26599578080272879938953242),(827,222109201236019),(839,1675403390463148084),(845,1010189298781407367250928271426),(848,1117025764669882573),(873,14351864145614343323654),(874,29319661219450040407744537),(875,14499438098204019736582),(876,117570471175457090184601610),(877,14942159955973048975366),(878,15089733908562725388294),(879,15089887040847405711394),(880,279805884750272098667825020966),(881,3023169),(882,1932159145617358880),(883,3547439),(884,157784281120800),(885,3252489),(886,3350793),(888,3318029),(890,3481873),(891,3514641),(893,5866758253904959512715),(894,3449113),(895,14362984479),(896,3547417),(897,708176660299664045347721961501),(898,2398328948755641090070),(899,3416349),(900,3547421),(901,86744006635571494795870222),(905,3514655),(906,100949475365906288218857546),(907,14647165183078376472610),(908,14499591248083033849922),(909,3187043),(910,136905506881720),(911,3186983),(915,1445681871819456550),(916,1616818657659502606),(917,3481903),(919,26599578134329822517215302),(921,3055923),(922,1121523315976560841),(923,3449143),(926,3547447),(927,3416379),(928,80273610948675),(934,3547457),(935,827043686533867342118183862342),(936,4464634540573453647904),(937,14942313105852063088706),(938,711649014735487006),(939,1089951383434608754),(940,240188175867049786649616834577),(941,8560329705974532849870),(944,102266796662930),(945,1121521666105114777),(946,3187019),(948,1585381974309797920),(950,1121528264047395029),(951,3514703),(954,1062978719843991756),(955,869295894494970001),(957,3514711),(959,2434136767347830231678982132613144),(961,1121502421899804825),(962,62871706699349633019265160),(963,1080944184179867760),(967,108205650081569638412247138),(968,4464634531777360429081),(970,702641815480746012),(972,1914055682974597134),(973,2941281),(974,125359158403281),(975,1400676665629884454),(980,1121523865061171353),(982,1116972981198831736),(984,53199119357155448965939336),(985,299615645646426766220542205984),(986,1053922586415644778),(991,1035941177416278159),(993,74962256293719262833090758),(994,1117025214175502509),(997,1085489020191482032),(998,1035943925054292115),(999,8633918497494601515146),(1000,133605830910133),(1004,238048629882912),(1005,842273746773524627),(1022,810742502202212376),(1023,36574286156395326617550880),(1032,1053941280395296874),(1040,4169450593402942259232),(1041,9187573053173408563387),(1057,2312358120432819174024336059219974),(1058,8929061902373466046630),(1074,9187518998433074962585),(1075,10551893412126692425745),(1077,819754099772031030),(1079,837749804301860922),(1081,864771402066083904),(1082,65289927187896921448718471),(1084,85768349671451),(1086,963869287847886934),(1088,80273610948698),(1089,80273610948704),(1090,3383607),(1092,1896081970556502072),(1093,1950089428668399638),(1095,86441553801710807428620317),(1097,74962293182703809416765640),(1098,71031291804394930120867886),(1099,1121523865060974745),(1102,1121523315305160857),(1106,1121529912375042229),(1107,63169953139549035506647062),(1108,9187573055373639614641),(1109,1121523865061089449),(1111,1589832797848731696),(1112,34155991763778151360233489),(1211,783705507583754289),(1212,8855301942176215605295),(1213,12322934001327489499206),(1214,1121523315305275561),(1215,3383655),(1216,2941249),(1217,3383583),(1218,2629919),(1219,1445673074652561430),(1220,1117019159009239136),(1221,4464580488031405129753),(1222,157784281055264),(1223,1117024659184681049),(1224,2941215),(1225,1292568830941724704),(1226,3449209),(1227,4464580488581832179760),(1228,1121528814138753193),(1229,36574286156377732283760672),(1230,65288783422205408773849233),(1231,299616552525258935523852427281),(1232,1117012018828288152),(1233,1094503917638443206),(1234,3383599),(1235,3088671),(1236,36574286124867380446691360),(1237,299615645461932312132019552281),(1238,36574286124865180886564896),(1239,12986944725439260139551),(1240,13872496542763753201752),(1241,2892063),(1242,74962256293719262832951494),(1243,96718234826095207838384153),(1244,3088743),(1245,101167352135815),(1246,2028448957264014187371642338213922),(1247,3481959),(1248,824256599686439062),(1249,100617260703894),(1250,132506922590289),(1251,1026937277300465809),(1252,3547423),(1253,1950076232918056974),(1254,269902968788200383292715319340),(1255,34349391979108191297809778255867320902750264983586),(1256,1058448728514674830),(1257,11142297321521979711530),(1258,8670996651920655474888),(1259,828762948495417479),(1260,8966203116540420317386),(1261,11806425149669892284448),(1262,1080949679992873053),(1263,1292559484488859662),(1264,828762948696744083),(1265,133053122240658),(1266,1523819),(1267,10551947470165694996494),(1268,86441775180659589822799886),(1269,11142315338119512449038),(1270,747772005199160331514836926478),(1271,105563720646689),(1272,106393368057717874364260432),(1273,1020099166546597742856454406176),(1274,1094477525801844870),(1275,932354531118497878),(1276,11437526296992653131814),(1277,3023207),(1278,8966176068551625236614),(1279,36574175493949131160223792),(1280,1062978716488294539),(1281,226503757856800),(1282,10551974489564368805902),(1283,16712081601),(1284,132506923630800),(1285,1121523864993988761),(1286,136905506832562),(1287,2398292919958622093326),(1288,1058472916629209118),(1289,10536615994),(1290,963850593868234838),(1291,55314591967526261657600136),(1292,3514721),(1293,2892097),(1294,3579082725450198679584),(1295,3481935),(1296,1508732266602610702),(1297,34156139369260889183813712),(1298,1292586425543950368),(1299,10536878138),(1300,707150362641645626),(1301,194068164771872),(1302,716150961873731630),(1303,1445681871819423758),(1304,36574286156372784414244886),(1305,4464634531777360625696),(1306,1950088878576943126),(1307,19647073926779507122053142),(1308,1544765462205054998),(1309,1292563883072208918),(1310,1876188),(1311,3449175),(1312,2810143),(1313,1085494518957400233),(1314,3383639),(1315,133605831188693),(1316,128104850071694),(1317,1292563332980850710),(1318,7896026205551691227270),(1319,9150548936445525671993),(1320,1040432131183337622),(1321,1117010367546597430),(1322,2892119),(1323,9187573042176412975271),(1324,1116998272918749241),(1325,932341891634380959),(1326,14315123807345938333762),(1327,111230030706449573086756912),(1328,133606032556210),(1329,16309330098),(1330,240188175866910160218164035598),(1331,842260551895662682),(1332,1058448728581857446),(1333,1062978718233223343),(1334,136905506963634),(1335,1094504467595583658),(1336,2398292928205429145614),(1337,3383631),(1338,85765866643483),(1339,132504909906065),(1340,136905507012824),(1341,2744607),(1342,24181431293125797785845777),(1343,1085494517078286505),(1344,2941271),(1345,13577312604388260962352),(1346,1917114),(1347,12618090910408166268950),(1348,1044962120432017583),(1349,19647110820264355939139598),(1350,1616854395612954672),(1351,121510263619771),(1352,16309330130),(1353,842269899086766219),(1354,14508844000472858901004302),(1355,1085481871218122919),(1356,74962293209726508034556072),(1357,16711983288),(1358,842274297670213779),(1359,132505715417264),(1360,3481969),(1361,12618090910408166268998),(1362,15772237997),(1363,131955691233424),(1364,6494024117452704669832),(1365,7084382987553988771984),(1366,1035927975893524519),(1367,2028448957264014187361744988487686),(1368,2028404384168011861222355525255174),(1369,1896143544348737592),(1370,6899798441129872670736),(1371,13872496542762679066649),(1372,455616342022563348727372857480),(1373,54710092195759845534777488),(1374,2398292928205697581070),(1375,8633913992245169733770),(1376,1116998270905163831),(1377,75264229494205337832972438),(1378,1085492868750647503),(1379,13872496542762075086873),(1380,13208332681418425950255),(1381,454633859402228370675813027716574434410502),(1382,129207783759915),(1383,129207784038539),(1384,96718529974000387191210001),(1385,132506923581610),(1386,9187577558973266985127),(1387,1058448728581857422),(1388,134156593750236),(1389,69520909405732027682111622),(1390,7084261359569871495198),(1391,279794095952431733781381193750),(1392,2398328961401299927062),(1393,14764908653),(1394,11745468558),(1395,96218677321870),(1396,8006792252681929171110),(1397,108207753244613107694452806),(1398,8560226104488653357120),(1399,1080959577744744497),(1400,8855301948225745174700),(1401,1121530463808970968),(1402,6715326495140123959319),(1403,3449191),(1404,1026942225639629000),(1405,74962293209726508034818248),(1406,864793395117564060),(1407,1116998273120706712),(1408,1026942225236975816),(1409,13872496542762007986201),(1410,102815746965555),(1411,31435871654542306642878486),(1412,75264635363109006095352008),(1413,1121515066820534441),(1414,69519986937908557633470598),(1415,8486326530506415587462),(1416,106115020226720),(1417,132506721845329),(1418,8539496118570289373311757392994342),(1419,1094477526070509718),(1420,1094477526070542490),(1421,15839469781),(1422,963856087936098331),(1423,1121531012692148424),(1424,8486186851289478258712),(1425,977398780709625990),(1426,3579082729848245190688),(1427,12987016787981636993041),(1428,1585386372356341792),(1429,8486331036855090659496),(1430,12987052816778052313120),(1431,1121530462130938039),(1432,133605831123122),(1433,24181431311140196295327758),(1434,12986944727638752886809),(1435,1121530462063894697),(1436,136905573990569),(1437,337595668526287600406963181068752372629535),(1438,16107044923),(1439,230284353616495751679690620950),(1440,136903694680245),(1441,1292586425544015904),(1442,240188176272918665578061996054),(1443,10551929440923711389721),(1444,1094498968359362743),(1445,2028466291749516060052333485178886),(1446,1099011915513651410),(1447,16926990841650492131688462),(1448,136905506963666),(1449,1121528813870252208),(1450,29319698144468883111936022),(1451,10551947470165694996502),(1452,23879015370781403396653070),(1453,132502963167313),(1454,1067482319605629128),(1455,29319698112917294823981070),(1456,8296213655892576140887563882962958),(1457,10551803340134145040406),(1458,616567590700032066020191707281),(1459,16926990841650492131713038),(1460,1099011914909311159),(1461,13208413754460270772294),(1462,1044962122311344343),(1463,10551785325185745502233),(1464,544988887400325145),(1465,10551929453568162258970),(1466,1950089428668301334),(1467,824256049930616982),(1468,29319698112943136233275424),(1469,26599578080273431238426646),(1470,289712427268365160154757873716),(1471,1121523315976634537),(1472,1040455771153162409),(1473,1121523315976364201),(1474,1121529913046130869),(1475,136905507045596),(1476,73450914556265487358607560),(1477,8560329705974331457736),(1478,34156139337730741036646417),(1479,1121529911972389045),(1480,29319845718421472788291606),(1481,8966180598543021744334),(1482,1022417731398590602),(1483,931005870027791519697861410912),(1484,1445708812606111776),(1485,116009685147786),(1486,1914091971287842864),(1487,12322843926036474355726),(1488,871610736541923756916582121486),(1489,15680241428789941633041),(1490,824246153117778006),(1491,68613440138143526198296711),(1492,132506923434160),(1493,175933739245600),(1494,1445722007819452472),(1495,299615645461891771489036132384),(1496,596758433233301074223644999712),(1497,963870386016215063),(1498,134156727500883),(1499,1085496716772614289),(1500,41210997066852412905024768521708699798),(1501,34155069322960886986653713),(1502,1094475876803010707),(1503,1540347081171599447),(1504,8412526040113757782109),(1505,828762948696940713),(1506,26599578134303431016529945),(1507,238048629948448),(1508,1085496716772638893),(1509,1445708812874612768),(1510,1932097572362125344),(1511,12618009843415447429145),(1512,792729753094414482),(1513,1085496717980844236),(1514,188570606698528),(1515,34155991687204313848217632),(1516,1062978719844114637),(1517,3579082729848245190685),(1518,6899901992032109551670),(1519,1121529911972421813),(1520,128655075008566),(1521,1117025214511390934),(1522,127008760471591),(1523,1932097572630626384),(1524,125359158263965),(1525,58337459990945389100597392),(1526,1441205211435040793),(1527,1062978718233125003),(1528,1085494518957662409),(1529,70730536080009972552138919),(1530,8966203116541158547657),(1531,3579082729848245256224),(1532,132506990485703),(1533,132506990485680),(1534,121509726724252),(1535,1085497817626738888),(1536,1094504467595583690),(1537,113652751966364216383438932),(1538,133605831139541),(1539,133605830860978),(1540,133605830877365),(1541,1040432681274646678),(1542,454634856302932895936409607748017654521874),(1543,846853145309220565352855535686),(1544,194068164837408),(1545,824256599686324374),(1546,100954013859463703286112270),(1547,127008761258150),(1548,26296534905579585849786399),(1549,10551929453568162258958),(1550,127006881923177),(1551,12986944727089064575051),(1552,1085496718115152076),(1553,136354006221005),(1554,86441553801713007995387935),(1555,1094477525197996179),(1556,34564126849350144040628122741062754326),(1557,62476170255734852596722090179832643650),(1558,819690869933482013),(1559,1116992773347090489),(1560,6715299456500600873014),(1561,1945608371512672288),(1562,1058448728716075162),(1563,1094503917571096746),(1564,819684821210210321),(1565,1058448728715903115),(1566,100949106403997718168330257),(1567,1445681871819456526),(1568,123615100291544634567647238),(1569,117269494144196338226946082),(1570,3579078226248617820189),(1571,102816485294234),(1572,792729752825897095),(1573,1044962120431952041),(1574,1094503917571219669),(1575,3894678253593903689401101198688392),(1576,1085463729074946190),(1577,119311374639250),(1578,8486322025257252274310),(1579,1085463728604979342),(1580,1044962122311000233),(1581,1058470171071824010),(1582,1445712661903589414),(1583,869291496448450713),(1584,869287647553724561),(1585,12483739702),(1586,1049465169229701263),(1587,601709892008019875145216278732),(1588,1121529913046163637),(1589,869295894964723857),(1590,1040428282691272873),(1591,132506990543021),(1592,869296444452053046),(1593,10551947455322220896270),(1594,1085496714558021774),(1595,5829873742162616893457),(1596,455617245211560238652647006222),(1597,1950150451093954574),(1598,1661885444017373222),(1599,571996609764109550677930729494),(1600,837768498281513018),(1601,941365585442832528),(1602,98416425255046),(1603,8966135548799832473746),(1604,1040432681274695830),(1605,788210208669253766),(1606,8523413684433464967302),(1607,7711671317415843995695),(1608,684600475714592801),(1609,1441187618107924497),(1610,7711671320714378879023),(1611,69823804979450584575099014),(1612,1040455773166289031),(1613,15369437304),(1614,279794095952418218034696757270),(1615,1950152650117210150),(1616,127008760782983),(1617,106114214731921),(1618,1035880694544719911),(1619,1098993769745629280),(1620,1062960574143217754),(1621,8597079050343285055622),(1622,927828394320977935),(1623,12322888959833724805134),(1624,1035927976296177703),(1625,34155733468823776722681870),(1626,12617969311018801094687),(1627,968374537145409671),(1628,7600896314770914394139),(1629,160949132097932079029763121166),(1630,1121530463204548777),(1631,1085496717980688557),(1632,4685796232026425186603036470329518),(1633,12322934001327489499150),(1634,911186135677808726171221499951),(1635,1121528809910419486),(1636,7600923336362504347663),(1637,8929034874177625145458),(1638,8412584591307564245127),(1639,68915892971992665942253714),(1640,1067482316517802038),(1641,8412526042313250930856),(1642,810742502202261534),(1643,864790096045736000),(1644,824256600088977543),(1645,7084337941660231131200),(1646,864778547750445120),(1647,7084391984856363483200),(1648,102816283992218),(1649,1116998273120755879),(1650,69823103782471361639809159),(1651,8523413693231168536710),(1652,1094503917571063974),(1653,8486466149785069477952),(1654,1094503917638443174),(1655,101716571013289),(1656,1860043827621675046),(1657,121510397894802),(1658,16376365229),(1659,98967590600800),(1660,1876124),(1661,8892375591904674709648),(1662,129207784399021),(1663,129207784300717),(1664,1860098251903590414),(1665,833262149740863630),(1666,1080977169931051089),(1667,9150287705671201398812),(1668,1116976276981891161),(1669,36574175471427282584936465),(1670,837755298839748666),(1671,1860030631871332366),(1672,132506923630768),(1673,827014676003959742973000204302),(1674,788217355763310608),(1675,128106460790951),(1676,136904567341208),(1677,12987485162342279544849),(1678,435806883542358030672054009992),(1679,7600761199081552486428),(1680,8670987641421523443850),(1681,1058470170803527855),(1682,1058448729185837225),(1683,1121502421899878560),(1684,1040455770549117063),(1685,792729753027223687),(1686,788223404620783751),(1687,96768768532615),(1688,1040432681274704047),(1689,828762948562706598),(1690,136903694917816),(1691,1067480117562171565),(1692,12987016787981905813536),(1693,70729023428980979902275750),(1694,1085469777194246313),(1695,13577348635934797389872),(1696,111225640025577860217970735),(1697,8892141388778314014750),(1698,3579064711051689197600),(1699,16241639454),(1700,128653464395806),(1701,10603683870),(1702,12483543070),(1703,11611127838),(1704,15704768542),(1705,132507057242142),(1706,133051510644766),(1707,8892393620597372297385),(1708,102814940921886),(1709,1085492868750647441),(1710,1094503917571219657),(1711,136126905203972540194209550650157849239558),(1712,3579082725450198679581),(1713,9187573052624927580329),(1714,68613661539609205741576364),(1715,614088687900872197106937569428),(1716,119311374590104),(1717,1121496924677357718),(1718,13208337187767973437478),(1719,96768768458791),(1720,224308023345251),(1721,114912791191690),(1722,101167352160406),(1723,1058471821681737932),(1724,129207986045134),(1725,15772459214),(1726,16175112368),(1727,614091105974070521880817033383),(1728,136905507012792),(1729,9187573055373639614631),(1730,75264635363083714307678358),(1731,1094475325906346131),(1732,7084252339176946802713),(1733,9150666051479267508390),(1734,648571678896660496),(1735,1099011914909589718),(1736,8707921672960638042284),(1737,1094504467058622643),(1738,136904768422069),(1739,927820695659610193),(1740,564555066033151200969620537478),(1741,9150611980242568675448),(1742,1116991675178483832),(1743,1090000867968204970),(1744,12618662935181344309270),(1745,711654513434615946),(1746,968375087236792473),(1747,8892389116999019921579),(1748,124806650757288),(1749,8412557571359201657000),(1750,68915413320611904489603206),(1751,13872496542763753201720),(1752,1085463728873529489),(1753,8670811983992216232071),(1754,129758144053323),(1755,896317493198766215),(1756,1094477526137757831),(1757,68915671629080378624622727),(1758,8634121186418619629703),(1759,101167351849095),(1760,7674777890850203615367),(1761,13208337187768711438383),(1762,828762948696760467),(1763,968375087236792467),(1764,1040432681274720431),(1765,69823878640316744065187990),(1766,69823804974949733793865862),(1767,1022418831984132266),(1768,1121521114201645228),(1769,1094498966815826101),(1770,616567892008974100318041473176),(1771,2398328957552807952398),(1772,824254950418882710),(1773,1026919682631098536),(1774,14429143118),(1775,1121528813937164464),(1776,10552240204141474078734),(1777,136905372475576),(1778,75264524642109965081100456),(1779,684626314707345437),(1780,8892357580805304287377),(1781,75264635327079107953885337),(1782,6862891406993494630427),(1783,7896044219949998620695),(1784,69518842685763405895426071),(1785,225322920576877649162462814222),(1786,8929251051358054056050),(1787,255032272593907155633241767950),(1788,264946673646399610962649014289),(1789,9150620988537844391975),(1790,8892371088853192482961),(1791,12322780866295170981919),(1792,1121523314097201318),(1793,11437373169657520111647),(1794,96218878656678),(1795,1441214007527989280),(1796,1855545173246074912),(1797,10589512015000772141088),(1798,1441187618577702937),(1799,968367938397724810),(1800,927794302950825999),(1801,786491),(1802,19647110815760756311769105),(1803,16711983320),(1804,9187406391946964574286),(1805,1099011913835569335),(1806,1116988926331912283),(1807,14362820694),(1808,1860004240370647062),(1809,792729753027199111),(1810,1950111969327906841),(1811,1441218407722131481),(1812,14362239062),(1813,73449143430113391803678865),(1814,747805852612901954708832616486),(1815,7896017208799139078230),(1816,74962256293718159898493070),(1817,1288112508703596570),(1818,1026923531458642059),(1819,8966176090544206037078),(1820,1058442681200525451),(1821,932341891634380939),(1822,8523413693231168536719),(1823,932345739992227975),(1824,1121530463808970936),(1825,8892294512816187367510),(1826,1062978718568915114),(1827,1085496716705767594),(1828,96768768655375),(1829,579425760714622238660811366566),(1830,963885233048445062),(1831,108211921663782136115421222),(1832,1085496718316142761),(1833,8523413689380864647334),(1834,1693488165703065656),(1835,132504641470601),(1836,963832448436281361),(1837,1010195645752699359689353789506),(1838,1860004240370647054),(1839,15237276345301798739990),(1840,1292586423731814425),(1841,1855518784295788569),(1842,75264377063654878309195929),(1843,11843075435739241242646),(1844,1121528814138876080),(1845,9187564046524983091353),(1846,3579078221850571309085),(1847,963817603619627037),(1848,299615645461932311582263738393),(1849,1121529913381683369),(1850,117658415185998),(1851,72846488553454369957855377),(1852,1085481321462112361),(1853,8892357585753643548848),(1854,86440299278989811010232334),(1855,122114716163302961300955174),(1856,12987052816778924785737),(1857,7896026205551489368087),(1858,73450914551752541345202310),(1859,8892294512816187121750),(1860,62870636653085369849487502),(1861,864793394580627612),(1862,963823652813062173),(1863,136901546549337),(1864,1094503917570941109),(1865,7464543301732411287757424284794912),(1866,70126220910809327057813656),(1867,136905506619481),(1868,12282405030),(1869,1085497264984948905),(1870,86441553765684210439553055),(1871,4868293345967713892560297736126604),(1872,1441218405574565920),(1873,29319845722916824535007249),(1874,6715317470896962609180),(1875,53339451898466473756697213432303329294),(1876,68915671624575129729958038),(1877,871584748658430950584980529184),(1878,170978420654112),(1879,4888573274855399165251401295134855),(1880,2765541518064240964020976565245039610006569025),(1881,75264229273503114548084790),(1882,188022327369750),(1883,648567827518971919),(1884,8006323827735697686560),(1885,932341341543014539),(1886,2398288416358994722833),(1887,108202661326189092844003375),(1888,9187573052623585460403),(1889,9187577552374452387993),(1890,136905372786861),(1891,932341341542989959),(1892,337599987989777729290160972541189662441503),(1893,5801155427461321985286155127750687),(1894,1049431081818857606),(1895,9187528014426208043104),(1896,86441406083639731611238431),(1897,1116946039942357079),(1898,106394622148047674742071328),(1899,827013463056335586910334738449),(1900,3210026233041166532633),(1901,9187577548526832779416),(1902,9187577528179021889626),(1903,1121528812259319953),(1904,788225053955334286),(1905,842269349196734606),(1906,6604722588596890099850),(1907,10551893420373096783894),(1908,824254950418817166),(1909,824254950418858126),(1910,136903694655641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076578,get4 s2076578 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076578 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bbe4a086bd1289 0xd2429a80fd0301 0xef459c871d0d3a 0x23f2778ceed007a) (w 0xfa41414ef38d7e 0xfac11a8ef11deb 0x156c70b8eed0b6e 0x3be634880749def)) (q (w 0x3bc67768ef10505 0x2dcc77dc10b02b5 0x1d0c6a2898309ba 0x100c2d385a9012a) (w 0x250c17f8b25141e 0xf941418efd9dbe 0x24f4418813307d2 0x22f449d887f120a))) (q (q (w 0x385c7784eff8066 0x39163258e449de3 0x1d430985cf0ec6 0x16042d986911b02) (w 0xbfc4b84f019536 0x3c1659286bf1e07 0x168c783c6bf107d 0x3b7c7808f051e13)) (q (w 0x3bc40bc8a9b0506 0x3bfc1f483e507a6 0x3bdc0fc83eb046a 0x2182782c5b70066) (w 0xbfc42f4f0b8d7e 0x168c1f48b25198e 0x3c1442983eb103a 0x3bdc2db803303f2)))) (q (q (q (w 0x223c2d18b429e0b 0x23bc1f588291687 0x3c360fc884b116a 0x3bde2db8ef71e0a) (w 0x1c74782c6bf12a5 0x36041f48ece9e1f 0x3c3c2ad8da10676 0x28fc1bb8261129a)) (q (w 0x5a438783890e6e 0xfac4198879111e 0x215449c88bf0266 0x16cc0fc832f1dee) (w 0x19ba6d0c5b70066 0xe244a186b70d96 0x100417a82ff191e 0x13642e24ecf8806))) (q (q (w 0x56c76f85a91286 0x2541ec86dd1bb6 0x306c0c3818b0312 0x1d2c4c18a1916e6) (w 0x24144188ecf0e86 0x385c45e893b10fe 0x2ce46d4418987d2 0x6d277bc69114da)) (q (w 0x25b2787c00d0016 0x18e4788c6bf0d86 0x2ce444e86cb0ba2 0x3bb42db83d71e1e) (w 0x18da789c3e91c2e 0x4640c049d593aa 0xaf4001800902be 0x1b2c2e8861d13aa))))) (q (q (q (q (w 0x2ce444e86b90d3a 0xf646ed803d077a 0xfa40c48ef71e26 0x3bb401985b70b66) (w 0x15742b0855b1c2e 0xfa477b8f0a8313 0x3bb42db818910a6 0x3bdc77941898ab6)) (q (w 0x3bb40c488ef07d2 0x3b7c4a845618ab6 0xfa42018cf705fe 0x20cc44789830e86) (w 0x21544788939117e 0x3bb42db80330ac2 0x113477d45618ab6 0x171c04a84ff0b52))) (q (q (w 0x306c65a85410b86 0x260c5228a1916e6 0x251409987430e96 0x21fc48288311d9e) (w 0x3c42767c8bd1276 0x1b2c2e8861d13aa 0x2ce444e86b90d3a 0x3c4c1ec8ddb077a)) (q (w 0x3bdc70b80331d9e 0x2c92767c3e507d2 0x168c42f8efb85fe 0x214c40e8cc71e27) (w 0x7e47868ecf1e2b 0x3b3e1f485b70066 0x3b3c78bcf051271 0x15841f283e91dee)))) (q (q (q (w 0x16dc6d083eb046a 0x38244a14ecf83f2 0x3c3c5b98edf1306 0x376a704c5b7030e) (w 0x4cc70483d91dfa 0x24ec43f89051062 0x100a704c033117a 0x28fc3a18a871e06)) (q (w 0x4cc5b9870f1306 0x23245ee8efa950f 0x3c3c76f8f01150e 0xfa42db83d9030e) (w 0x232277eca9b07ca 0x1e4c17f89c91836 0x167404285c3164a 0x192c23d8b8715b6))) (q (q (w 0x1d8c2e7800509ca 0x3604344861318a6 0x160c2d9869114da 0x2322781cedf1536) (w 0x63c5928a8705fe 0x3b7c7818f070b46 0xcc7048efd1bb6 0x3c5454d83e507d2)) (q (w 0x16dc01981f91e1a 0x382a543c17907d2 0x20cc67b888f1dbe 0x21544788939117e) (w 0xfa41f28ecf150e 0x16dc11a85610066 0x2a1e0fc8da107d6 0x3c5a6d0c6bf12e1)))))) (q (q (q (q (q (w 0x1af44a04e0b8682 0x3c445ae89d49d9f 0x3bf64be861d0ba2 0x18e4781cf111ddd) (w 0x36ac4be85d11e1b 0x2a6c1f483d30d96 0xebc2ad86b70682 0x25f46cf8eee9e2b)) (q (w 0xfa41e986cb1b56 0xd041d78a9b0d6e 0x3bbc36589d49b3f 0x372c76f85d115aa) (w 0x16041c283e91b56 0x2a6c6cf81730b06 0xd042db8235075e 0xd0454d8efc9ddf))) (q (q (w 0xebc35b869d0d72 0x3bf41f48daa9dfb 0x1d8a77ec3af1536 0x3c444ea8f198c96) (w 0xd0454d8dcb0ba2 0xebc77e85810b06 0x3bbc77e817307d2 0x8fa4eaca8707d6)) (q (w 0x3bb435c828f1c6a 0xe0c1c089bb02e6 0xebc54d8a9d13aa 0xf9467b49d5950e) (w 0x1afc49a4a8787d2 0xf4c31d4eef8682 0x1c743b1864b08f6 0x1afc36189351262)))) (q (q (q (w 0x11ee2d98927125a 0x24c277ec6e30cb9 0xfa47784f1b8d86 0x1be278ec47b02f2) (w 0x3c7278fc1370dae 0x249c1f582351dde 0x3bbe2d989d50b6e 0x170c1308cf10f11)) (q (w 0x17242ad8601125e 0x29b438e8d810666 0x1afc36189351262 0x249c2d188bb0066) (w 0xfa443e4f1d8b66 0x20bc78e83b5077a 0x16cc49481f907d6 0x1ae41478e349e43))) (q (q (w 0x26ec0b98a151dda 0xebc54e83830702 0x27544968eef1e42 0xe4460c49d58b66) (w 0x214c4a388bd11de 0x164c08a4c1983f2 0x158c1c8816906e6 0x27f461b41158266)) (q (w 0x17342ff84c1087e 0x1cdc1bb825f1bf6 0x25bc42087030e1e 0x1afc361811512ea) (w 0xa0a777c32f0266 0x2ea4790c31d0646 0xcec70388c909d6 0x1afc36188cb118e))))) (q (q (q (q (w 0x168c2e187930e9a 0x3bbc4618a53104a 0x158c5a148cb8b66 0x23fc41488b51ddf) (w 0x217a465c8cb1e47 0x276c35682f51cf2 0x1e2c3a68995080a 0xe442d185c30f26)) (q (w 0x211c431881d0ac6 0xfac11a88cb1096 0x16dc01981f91832 0xf1260cc32f13aa) (w 0xbf43ec4f258712 0x25cc322896e9e4f 0x3cae35f89749e53 0x3cb63f986450fe1))) (q (q (w 0x30a2797cef311dd 0x17440698dcb023a 0x250c31f806705fe 0x1af44a0864508fe) (w 0xeac2e588810146 0xfa41ea83d31b56 0x251449e833f03f2 0xcc1a089470ac6)) (q (w 0x3cc623f863a81a7 0x172c44086bd1282 0x34c1f483d31b56 0xd0419f893d128a) (w 0x11fc2e5824281a7 0x3cce31c863b1b52 0x17444e48e331b95 0x11fc2e1863f0f26)))) (q (q (q (w 0x1d5c2d1818f0572 0x172c35f8e33907e 0xcfc1f48dab0756 0x17841a08f2b0ac6) (w 0x3cd41e98f329e6b 0x7e40698f1107d2 0x3cbc1a08337067e 0x30641a083eb046a)) (q (w 0xd046a385b713aa 0x2e32069c5b71832 0x251c3f489430ac6 0x13ac5d84b8d8c82) (w 0x23242d18ec89833 0x146464ec9907a 0x173460081a70982 0x3b2442f4f118b66))) (q (q (w 0x3be1a880ee9d93 0x260c4ca8b730d56 0x2a2c3a18747011e 0xe4409982ff13b6) (w 0x272476884049e67 0x109c60e4ed18e9a 0x1df43e485410d5a 0x97c130893f1da2)) (q (w 0x158c1c88ead1c06 0x251c45e88ef0266 0x17243e84c1d90a6 0x25a46fd8d9d0bd6) (w 0x3c44300831d0646 0x3b247948a091752 0x1d0c264896f1c0e 0x260c1aa86c315ee))))))) (q (q (q (q (q (q (w 0x1c0c2d1818f0e1e 0x218c4208f2b0266 0x1c0e01985b7119a 0x2545228eb51e65) (w 0x276c5458743022a 0x4cc1c8856305fe 0x20ec3228ec8822b 0x2d0c35f86c3022a)) (q (w 0x381c4644ead8ac6 0x1e4c463874d0c8a 0x20942d185c30d86 0x20f2756c5631d5a) (w 0x2d0c60c86bf022a 0x2ea208ac5630722 0x3b242758bab9756 0x1e4c463874d1c0e))) (q (q (w 0x20942d185c30d86 0x158c2db8ead022a 0xbd473c8ec8822b 0x265420289db0d5a) (w 0x170c3c9878b0e9a 0x211c40e83910b46 0xf243818563022a 0x212a08ac0330b6e)) (q (w 0x8d460e81151e46 0x16dc01981f907d6 0x3512381c0d313aa 0x11fc614cc290992) (w 0xe0c4dd811d1102 0x39e62db8853153a 0x3ab61d583a11d51 0xbfc73c8ec982e2)))) (q (q (q (w 0x7e432686451286 0x39e62b1893d0066 0x9bc768c3e51c69 0x26ec0d388810b9e) (w 0x24f42d98a9d0702 0xfa435e89451d92 0x24f473c8ec99282 0x3c8e15c8f309cf3)) (q (w 0x3cc654e89bb1101 0xeac1d083e91d51 0x3c8c79881711e67 0x24f473c8ec9127a) (w 0x34c4ea894711de 0x3ac41ec41718e06 0x18c42e687cd0706 0x366c3438e1b0756))) (q (q (w 0xfa44b083e50d96 0x1f34361896e8f9b 0x1f3642085a31e56 0xeac2e58a9d0f59) (w 0x25bc79183e91b36 0x25843e683e50d86 0x39e675683828f9b 0x20ea5a2c5a31689)) (q (w 0x158c5a28ead8d86 0x30a2764cd491d63 0x1e5441e847f05fe 0x2072795c645168a) (w 0x3b243228f2b1e26 0x39e408e81450276 0xcc2db85e107d2 0x4ec3ca4ec98ac6))))) (q (q (q (q (w 0x20de41b8e79028a 0xfa4789c6c31021 0x4741c183ab0742 0x2da44ae4eb19d62) (w 0x1afc73c85dd0bc6 0xfa441b8b45023a 0x3cae2b18eb11e46 0x3cc60a2813b0495)) (q (w 0x3c8c1f48e7919aa 0x21641f286c310ba 0x7e43e68ec91e56 0xfa473c47cd8b6e) (w 0x158c5a2811d1e57 0x23d442588ff1052 0x5c41f582350f9a 0x16dc0fc80d30e06))) (q (q (w 0x1b0c4a740d393aa 0xbd464a8ba902e3 0x1d0c4ed840512a2 0x8ac419888f1306) (w 0x29640998e150fd6 0x1c0e47881f9117e 0x2ea23e6c3c9144d 0xbfc4a84f378646)) (q (w 0x253c32284031e73 0x7844c186c30e86 0xcc1f48e79023a 0x3cc467b4f3b9296) (w 0x253c79183e91cf2 0x382c79d83e50d86 0x24e438187cd10f2 0x34c4a5885511e2)))) (q (q (q (w 0x27542db803303f2 0x15ac2b784da81a7 0x78c2e185c50342 0x4bc09489831432) (w 0x2b4470a87430e96 0xfac11a44db8112 0x27e45f2865c8e07 0x1d242e688851542)) (q (w 0x1ecc4ed892f0e86 0x1904322893305fe 0x15bc26c8aae97cb 0x171404781290ad6) (w 0x286463981e10b86 0x276c3a1874b1306 0x3aba798c18f0b46 0x4479889331d0e))) (q (q (w 0xf45f28f2313ea 0x240c197833b0506 0x249c43d892d1256 0x16cc41785b710a2) (w 0x38dc343401187d2 0x191449986cb0f66 0x38825f2c5b30c82 0x276c7988743025e)) (q (w 0x16c401a4e21831e 0x2bec74384190836 0x388449984eb1752 0x24c40088be51e22) (w 0x20bc35f89350d86 0x22ec52787030456 0x24b4495890303f2 0x214449b88ed10f6)))))) (q (q (q (q (q (w 0x27540698929124e 0x462d985b70066 0x14324eac5b70e05 0x1d0c0e0840300d2) (w 0x260c26480a30e0e 0x7841aa8a150e1a 0x4740b781450276 0x20bc0c785a303f2)) (q (w 0x16dc42889270456 0x24d41a08f2b0b66 0x249c00889d50d7e 0x34c496892911da) (w 0x1af449140118b66 0x39cc2e740d3923e 0x180470c86b482df 0x2a8432f8cc509a6))) (q (q (w 0x143617f84030e92 0x275630c83230cd9 0x1af45f2c95d1be9 0x18e271bc8111beb) (w 0x3512739cda91bb6 0x16e2757c2ff09a6 0x3cc629d8f118022 0x16043098e6500e9)) (q (w 0xa0c1de8b391b02 0x39962f086910676 0x3cee4b886bf1285 0x1b2c28682831cd6) (w 0x143632085e107ca 0x245479ec6bf1245 0xcc169850c9e7f 0x3d0635f88ee8a1b)))) (q (q (q (w 0xb4c732850d1e5d 0x1b0c48f450d8a76 0x156c59c4f43922a 0x1fa41418ea39d46) (w 0x3a8c4084f45927a 0x1d8c59c4ea38fe2 0x18ec2ee8da9092e 0x3d1e5c3869104b6)) (q (w 0x3a8e7a286c31d45 0x23bc7a2c6c311f1 0x16747a38ea31e93 0xf943488b8707a6) (w 0x18ec68087429d47 0xbf404683d30806 0x340648a87e909aa 0x25e478385a31649))) (q (q (w 0x125444e85050ab6 0x18e424185d11b52 0x3c0c68083d30c76 0xfa475183490012) (w 0x3cbc019850d07ca 0xcc28683e91d46 0x100c32f88fa8a1b 0x1e4c3c6874d1542)) (q (w 0x186468289790b8e 0x2ce41de855b0d6a 0x178432086cb1bb6 0x100c52f4ea38066) (w 0x1d345508d0512f2 0x1e4c3c686010c32 0x156c0bc85c30d6a 0x2e1c77b8da90b3a))))) (q (q (q (q (w 0xcc0fc869114da 0xbf40468abc82f3 0x3d2e48a87e914bf 0x1fd27a6c4c91751) (w 0x3d2c79e8a5f0d7e 0x3a8c0bc8f2f0066 0xf941ec83e9053e 0x88400881f90a1a)) (q (w 0x5e6798822503d6 0x39941e98f4702e1 0x14ec78289390676 0xa7c52f450d9272) (w 0x1fac1f4850d07b2 0x8940bc88f1122e 0x440fc8f3103d6 0x39ac4ea41798066))) (q (q (w 0x3aac2d182848a1b 0x13545cc8ad0850b 0x251c45e87e90ac6 0x1fdc1c887dc9733) (w 0x39ae51582849ccb 0x1f941428a1b15a1 0x3a8e45c8925122a 0x100c20082fd1cc9)) (q (w 0x2e6414287930e9a 0x376a755c0331d46 0x18fc2fb87d1051e 0x11c421385cd0bfe) (w 0x12cc47e88f911ee 0x1afc3618c3d0962 0x1354046878914e6 0x23ac47787e1050a)))) (q (q (q (w 0xcc1f48eab11ea 0x126460b8cc09d57 0x9844a685cd186e 0x254c4a7829f04be) (w 0x1afc36182df05c2 0xbf40468743134a 0x22fc52c87eb078a 0x3aac4788939122e)) (q (w 0x7e42dc8221044a 0x5e4019853b0022 0x134c5ce871082f3 0x26460d4b9d85fe) (w 0xc8c5ad85c69983 0x19c46608d4296b7 0x1ab42e386010992 0x1d2c4c189951432))) (q (q (w 0xe4420087430e8e 0xbfc5414cc18ac6 0x198474785c69507 0x1d243a58aa11432) (w 0x3a3e17f84d30806 0x2c755c23f0701 0x5146dd4f4b800e 0x31e26ddc3af1536)) (q (w 0x2343f04f4f85fe 0x1b9c20182e111d6 0x25e42e387930e9a 0x156c2c18cfb1a0a) (w 0xa0c144828f0d72 0xebc54d803307d2 0xd0478b825f066e 0x7b41128383070a)))))))) (q (q (q (q (q (q (q (w 0x440fc83af1e62 0x39ac5c64cfb82f2 0x2e36322803312f2 0x18e42ee8dcb0ba1) (w 0xfa41e98f03171a 0x3cba5c6c3830682 0x382c1c18b8d0682 0x89467c8f330706)) (q (w 0x7e42dc822103da 0x33ec0bc853b0022 0x1d5c35e87b482f3 0x1ece3d9891c971b) (w 0x33ee26988af1a71 0x250a705c5370a69 0x276a735c83d031e 0xf62798cd391436))) (q (q (w 0xb827a8c2831bb6 0x1b9c4e483c51cfa 0x156273ec2fd0e9a 0xe4426d4f53888e) (w 0x249c2d18a1c89b7 0xbf42dc8221105e 0x23b448987e709aa 0xcc0bc801103f2)) (q (w 0x135473e8c329eab 0x256c35f893a9867 0x113c2ba8781082e 0x171c20784890a32) (w 0x1dc43c984b10966 0x1c0a20bc4d51cfa 0x1c0e7aa85758b6a 0x16aa3c0c59303c5)))) (q (q (q (w 0x2a0c6684f559276 0x19043b887b91a26 0x2e7e3b88b9e99a3 0x1e065cf89c90f01) (w 0x5e438185751251 0x3cf679e8ddc8e07 0x386638e83e91c31 0x25aa79ec57f1e7a)) (q (w 0x2f027abc9430d86 0x19842e28601112e 0x1d243a58aa11432 0x225e26982ff0806) (w 0x2f066ed8f0f07b1 0x186479d88971e5d 0x3bdc5e083bd1416 0x3bb479e83e91de2))) (q (q (w 0x7e42dc857f19f2 0x3ce279dc2250456 0x252c54384030a1a 0x21e40f189830e86) (w 0x245c42a809910aa 0x8ac0fc8f3b11e2 0x132c72d4f39844a 0x2cb42e285c30216)) (q (w 0x1d2c4c18a1903c6 0x18ac23c4e5b8e86 0x2a0c6618d390922 0x16a42d3815a8923) (w 0x3d0c7a685c48c57 0x7243a583231432 0x24841f483e50802 0x20b42d183911c42))))) (q (q (q (q (w 0x249448088771232 0x245c42788b911d6 0x89411581f91bba 0x2466756883090ef) (w 0x24ec35489a718e5 0x242a4d3c5db0bae 0x32a279dc9050d86 0x11c42c886410c5a)) (q (w 0x78c6618a831a72 0x260c5398aa11432 0x1d0c3a4874b053e 0x26417f8403157a) (w 0x18b626589bc8b23 0xd4c28e82f7099e 0x100420185c50b86 0x1c1c3a18789037e))) (q (q (w 0x31cc140870d1306 0x251c6ce85a3031e 0x24444af88911082 0x15ac52e48918132) (w 0x1b642e285c30996 0x207c41881a10b26 0x257e596882b106a 0x241436e862b1cb5)) (q (w 0x269c639818b10fe 0x2cb4074812f12be 0x260c50c81e303ca 0xe4420087430e96) (w 0x147417b862c92bf 0x2cb42e285c306a6 0x1e240df84010806 0x1c344c187070e86)))) (q (q (q (w 0x168c639818f0502 0x22dc45e882510d6 0x22444af88c110d2 0x3d3442e43538132) (w 0x28646a186c30b8a 0x1004798874b10be 0x214c40e83910b46 0xd4e1a9884710c6)) (q (w 0x171447d84c91e6d 0x260c47c87891a72 0x335c63985a30d86 0x20a44258cc911de) (w 0xcc1f483e506a6 0x26437481e286a7 0x215452c8939031e 0x21dc1a988f11066))) (q (q (w 0x8ac1128f390b72 0x440fc80330e06 0xa3c1f38daa8c5b 0x5245058235070a) (w 0x4448985b51b4a 0x18b41d78a9b02f2 0x224611085b890ef 0xe142d1825f14c9)) (q (w 0x20bc0f68927134f 0x23417e8891046a 0x24a447687e709aa 0x21dc2ba83af03f2) (w 0x18b40bc80110066 0x15d41128f108aeb 0x17cc289855890ef 0x60401b827d10ca)))))) (q (q (q (q (q (w 0x1adc1c2828f1c16 0x15fc0a48a0b0682 0x15d411588771b4a 0x144e31683af153a) (w 0x3ccc3c98c7b0709 0x224411a81ed13e2 0x1f9c26a808d05fa 0x23b4494892d0c5a)) (q (w 0x444898513126e 0xb820bcc1790066 0x1d0c72d89a50036 0x15d604c8403141e) (w 0x6c2f9c6dd0c55 0xb8459680e90316 0x260c4d28a1903c6 0x100c50787430e96))) (q (q (w 0x8942dc48778132 0x5e60088179137b 0x29963c98b9f0b89 0xd047954c7b9e4e) (w 0x377435f89231953 0x8ac67c81491a87 0xc741918d9c9cb7 0x25cc794866f07ca)) (q (w 0x1b0c2e28d390992 0x168c63989830f12 0x2644aa89471082 0x5246544f118066) (w 0xa3c6888ece9e57 0x39e46d583ab070a 0xbd417f894307d2 0x241441889450aea)))) (q (q (q (w 0x15d667c893b10fe 0x1b0c4b88d1112d9 0xe1414782890d7e 0x164473c8dab0756) (w 0x15d667c857507d2 0x1094223852b0ab1 0x19c42be84ef0302 0x172c1c28dcb051e)) (q (w 0x39e46d5803d0756 0xbfc4a183e90d42 0x2414418887705ea 0x15d42ce893b10fe) (w 0x3c240a48cf91e56 0x33e479581490aea 0x3c447958f1709df 0x3caa295c03319f2))) (q (q (w 0x2a5c1c2457599f2 0x39e2350c3ab0646 0x15d478548779b56 0x7e472d852b10a6) (w 0x5e42da85130022 0x144e381822b0c5a 0x132447d82f51791 0x171469c82e111f2)) (q (w 0x1e2473c825f0d86 0x260c1a08b170e56 0x31cc2d188fd0e22 0x212c66488ef0d7e) (w 0x23d447888eb1052 0x524381822b0a26 0x18b401981790b6a 0x3af2008c1f90022))))) (q (q (q (q (w 0x22f43f481798266 0x22436387de8a27 0xbf44c6452b8066 0x15d645987df1836) (w 0xcc289852b0d8e 0x1b1c46c45139c3e 0x144a316c9390a57 0x446a6801103f2)) (q (w 0x191428247038b6e 0x18046e14a9789d6 0x1acc46f8bc98b92 0x1a44199825b15ee) (w 0x2394387855b150a 0x209c35f888f1686 0x250a6e1c8b311ae 0xbd417f8c8f1752))) (q (q (w 0x260c54287430806 0x22f4418813316c6 0x18b40198dc30d8e 0x8ac6a68e5b9c3e) (w 0x440fc85b70e06 0x76c65685749d9f 0x30f419988de8aeb 0x2a1435f8a7311ca)) (q (w 0x235c2d185c50f12 0x1f7c26a8221104e 0x7e446c88d31092 0x3c464bf8ebe9e13) (w 0x96c3a1893f0b92 0x20c44a28c930666 0x1b1c3608a85122a 0x1b1c3f44f3385fa)))) (q (q (q (w 0x3cce0198f331e6f 0x209426a82fd1cd9 0x3ccc45c88bd0fba 0x3c2401985b90442) (w 0xcc70f8ecf0dfe 0x387c7848e130022 0x440198ecf0dfe 0x9845108cae9e13)) (q (w 0x17142ae869a9443 0xe2c36f862b0b86 0x283c20082f705f6 0x10a44c187430f12) (w 0x209c04c81331836 0x212443688d111b6 0x24722aec8b311a6 0x96c1c486b51792))) (q (q (w 0x248c20086910666 0x1b0457b8743123e 0x2d8c38789830d8a 0xccc41c469b905a) (w 0x26441d883f0082 0x199c74b896c9793 0x1c3c57b842d0082 0x306c3888a1f0e56)) (q (w 0x2d944b140418132 0x1d8a4b6c96b12da 0x259c5d4871d09da 0x39a44b8496792ca) (w 0x25b44b3c9670666 0x2a6c5e4818d0082 0x100417a82ff0712 0x1cac50f8743141e))))))) (q (q (q (q (q (q (w 0x1c3c388898315ee 0x26460d86c50d82 0x331a020c1330d36 0xbfc34dc85f1a9e) (w 0x216c2e48ebe92db 0x21844bf833304b6 0x100c360885d0e86 0x104427896d0d8a)) (q (w 0x2ea42648cae8083 0x1b1436088c712ce 0xbfc1c488c91186 0x1d0c201840105ea) (w 0x78c3888983143e 0x211c4128099031a 0x7e42ae80411172 0x1576112822b0066))) (q (q (w 0x157445f804111b1 0x894115803303f2 0x4470f8ecf1e12 0x1fa41c88e148083) (w 0x3a843fb455d928e 0x306c4c187431d7a 0x259e0ed8cad0266 0x294c2e983cf14bd)) (q (w 0x259c45f88b90fba 0x15d670f81f90aea 0x21542b18ea715a1 0x259e65688630fae) (w 0x1b1c4738ad10fbd 0x2e6414287930e9a 0x259c110862d1d46 0x311445e4b6583f2)))) (q (q (q (w 0x294c11082fd104a 0x2d9445f88470fba 0x387c01987030aea 0x209a2bac0410022) (w 0x1b1c381c8e71dde 0x2d963168033183a 0x318a5e4c6c71179 0x2fda5b2ce1f16ca)) (q (w 0x168c657c5630722 0x218c42a884710a6 0x89470f8b65103a 0x7e402085750456) (w 0x1b1c47740418022 0x440208575919e 0xce41fc8da88083 0xe141c18075051e))) (q (q (w 0x1c746c081730b02 0xebc35f88e50d22 0x2d962db823511ae 0x1bfe00880410dfe) (w 0x7b441389a711ad 0x21224d3c1f90442 0x135404689a70dfe 0x1f7c17e8b6511a6)) (q (w 0x4402083af0066 0x1d8c7238ad48dff 0x2b0c19c83fb0592 0x160403a83850706) (w 0x1c743488d8102e6 0x235c35f8a8511ca 0x100a0b9c3af1536 0x5cc2dc4ac38e96))))) (q (q (q (q (w 0x4437f822b044a 0x1b1c75b41738082 0xebc63c46ff8066 0x353e17e8f3696cb) (w 0xcc0fc86ff16ca 0x20ea37fc1730082 0x180400e4a97952e 0x1a446c08e931dba)) (q (w 0xb7415286c1128a 0x474095838504be 0x26944bf8aa116c6 0x100c3a187491306) (w 0x2a1200ec90510fe 0x323c4a182a59752 0xcc5b2c2f505fe 0x31e4047801c991f))) (q (q (w 0x1b1c0198831191e 0x7e437f822b003b 0x1041d780111c3e 0x33d414146ff82e6) (w 0x76c37f85b8991f 0x156c30088b08dff 0x352a458c71d1b02 0x156c5e64e698b6e)) (q (w 0x135438e8ac31d2f 0x24543f4894505fa 0x39a40fc86c70d82 0x1040b986ff075e) (w 0x3a3c34d4ea38066 0x39a47518225109e 0xcc0fc81730dfe 0x443168041075e)))) (q (q (q (w 0x1a6e25c866e82e7 0x1bfe3228c0100ca 0xfe4193c295064d 0x238c2648ba91412) (w 0x1e4c59389af150a 0xcc3ef82351e4e 0x1e3a734c1f903b6 0x2ec446f86010712)) (q (w 0x13ac37f86451412 0x1e5c703823d11c6 0x27244bf81e30796 0x2a143c987890e9a) (w 0x239408e812b13ca 0x1afc0c78b450b86 0x39a411588271a1a 0x21b446888d70ac6))) (q (q (w 0x387c01981f911ce 0x1bfe0b980410022 0x39723c7c5631889 0x100c55e8743079e) (w 0x353e6a786c71d6e 0x1dcc315844d181d 0x4c4095808f0dba 0x28645b181e3135e)) (q (w 0x1d0c3a58983148a 0x2f6c20185a70d82 0x21fc4828563031a 0x1b1c4a388311276) (w 0x303e3638b648ee7 0x1bfc6a7822b0ee6 0x4470f803303f2 0x1bfe008862d02e6)))))) (q (q (q (q (q (w 0x39764908ba9123d 0x39a641e8ba91075 0x176e2ed85d70d4d 0x1bfe0ed86ff0b71) (w 0x1bfc00885b71a99 0x1f9417e8c449d47 0x884112882d122a 0x3116492884f0ac6)) (q (w 0x1e4c4d3874d1e49 0xa1417e84d5011a 0x88411288d70fbe 0x269e62281f91092) (w 0x1fdc3ea878f0fd1 0x251c73688408f1f 0x1d3464988309d4f 0x3a9c4f887930d8e))) (q (q (w 0x224411a878f09aa 0x1bfc75189a7188a 0xcc70f804102e6 0x2714615478f8022) (w 0x3abc59685c710be 0x16a42d389951432 0x217436087470e96 0x1b142b18403164a)) (q (w 0x2074431884d10ae 0x7e43c7822b044a 0x1bfc75189a7188a 0xcc70f804102e6) (w 0x26f479b45a78022 0x3a8c4d385a705fa 0x1040088e1f0066 0x4431686ff02e6)))) (q (q (q (w 0x5ce144866c8083 0x173461b84c10bfd 0x4402085748983 0x2ea45fd8c828083) (w 0x32022d3c6450c76 0x1a447768b3907f2 0x30cc73e8b9e8dff 0x135463d478f89aa)) (q (w 0x7e446988d70fbe 0x215e2da85b3195a 0x3bda448c6c71bb9 0xfe459c89a78506) (w 0x1a8c61984170d22 0x334460a44179c2e 0x2724463829f143e 0x3a746fc8df30e22))) (q (q (w 0x13547768417117a 0x224479b816105fa 0x16d42d98cad0a76 0xbc65544178afe) (w 0xe14268828f0ab2 0xebc6d28a0b0d6e 0xcc2bf84170292 0x2b444c289e8882f)) (q (w 0x22e44928ddd0fca 0x26f62da85b3195a 0x12244f8c56b1ea9 0x1e4c2588b2d135e) (w 0x24146198e7d0ee2 0x122626a8947117a 0x1c400986eb0ddd 0x32c17085c50926))))) (q (q (q (q (w 0x1bd43958789019a 0x1c444c182a30542 0x68c74e8df30ba6 0x3cdc17e84d50912) (w 0x16d42d98cad137a 0x97c1c483848027 0x1d0c17083c500e3 0x33638889830e56)) (q (w 0x37743f289e905fa 0xa862da85b3195a 0x17144d7849313e1 0x1bdc50c80cb165a) (w 0x251c561890509aa 0x33474e448985fa 0x1012066c2fd0912 0x3cda038c2e100e2))) (q (q (w 0x4c0a482a1019a 0x7e40b08857082e 0x4401985b3195a 0x1042da8235037a) (w 0x238a009c0110c5a 0x34e447084c91756 0x1d0c3c486c30b8a 0x2646868c731306)) (q (w 0x33646988d7104e 0x2512150c0991121 0x10041c486c10e3a 0x37844c1857f0e86) (w 0x105e01986c70542 0x70415184cb00dd 0x1bc431583d10b8a 0x369412486df065e)))) (q (q (q (w 0xbdc17d8389072e 0x257c2018401117a 0x24144188b2d031a 0x251c6ee893b10fe) (w 0x1d0c386873f0e0e 0xa846f089830f12 0x9265d488c680df 0x33420b86c700dd)) (q (w 0x16cc008803303f2 0x4c11580c70082 0x1c2009c0110c5a 0x1c444c1872b0e86) (w 0x440098d4c8543 0x442ba80410b6a 0x249c09988bc8023 0xbf41068c788027))) (q (q (w 0x9bc0d440418112 0x22f4009855c8547 0x4c75e4417841a 0x1c4c6394489841a) (w 0x83441284939586 0x22424481790abb 0xfac106803305fa 0xfa44cc8e728913)) (q (w 0x1b0c3f88f2d1dda 0x156c3a18e070fe6 0x1f547658b431306 0x12243f487ed0fba) (w 0x12261f5820d0066 0xf141c4847b1e39 0x22463989830e86 0x12243f38927105e))))))))) (q (q (q (q (q (q (q (q (w 0xf161f5820d0066 0x244c3f281791171 0x168c59d447b841a 0x8340bc4489904a) (w 0x20bc2d184da82f3 0x240c495887b126e 0x1f520bcc20d02f2 0x5e43f387f71dde)) (q (w 0x11ec1e284170912 0x5e61f5820d0066 0xf161d780410065 0x105e4938493105d) (w 0x137c315898d16c1 0x251c76a8563135e 0x24ec43f89051062 0xcc04482fd041a))) (q (q (w 0xfa4791883688f7 0x20fc1a08ec91d62 0x124c35f820d1082 0x3c9c3c982fd08f6) (w 0x105c10680330112 0xcc17e8089078a 0x314c70d43c5841a 0x1fd420bc6910e3a)) (q (w 0x1fa41d78a9d0d7e 0x1afc65487f488f7 0x1fdc2b18b45023a 0x1fa43f687d508f6) (w 0x16e410683c50fce 0x5e60ed83eb02f2 0x39ca1e2c8af0b89 0x11ee3228ba9063a)))) (q (q (q (w 0x83426dc2ff141d 0x1bae4c681e289bf 0x2cfa377c31d1d11 0xf946d446f18b26) (w 0x8344c68b728def 0x20de5508e928fdb 0x15862ad8ef10ac1 0xf942b08eff1c11)) (q (w 0x215e49e820d07d2 0x158477f83e51781 0x24f410681db07d2 0x77a457c9431dbe) (w 0x2dcc2c983e90ac2 0x2d0a4c6c20d131a 0xbfc4c649bd8ab6 0x2cfc0ef49e98066))) (q (q (w 0x1cdc1bb832f0312 0x4cc1068b730e1e 0x13ac3618e688313 0xbd40c4818f1cd6) (w 0x39020efc9e9131a 0xb546d483b50d3e 0x13ac76f8de50a0a 0x1fb40c78e6b1072)) (q (w 0x27a40ef82db04c2 0x214019801110ae 0x3b7c1f2847a83bf 0x158477d88c909d6) (w 0x168c36188c707d2 0x77c46188bd104a 0x3c3a0efc20d0066 0x22ba3f6c3e907ca))))) (q (q (q (q (w 0x137e099803309be 0x215e41e8a971071 0x136e106813309b5 0xddc14f81871609) (w 0x4cc01982e30312 0x1c44395870f0e6e 0x15820c4c20d1836 0x98442b8b4307d2)) (q (w 0x137c36184db0312 0xfac10681df0066 0x924464418982f2 0x157417a82ff0d86) (w 0x260c3c485c50992 0x22f441285a318e6 0x83401981df0312 0x21f20c4c17907d6))) (q (q (w 0x39ca0efceed1672 0x192c49983e513aa 0x77c2ad87631df6 0x24d4498869107d2) (w 0x24b410686bf0d86 0x624493882f0b46 0x6260bc803307d6 0x5ae0b586f10b85)) (q (w 0x4520efc4eb1751 0x76c0198c1d1196 0xf947434115841a 0x13ac36189311752) (w 0x293c4178e211266 0x21ec49388bb126e 0xfac08a89031256 0x5e410680330312)))) (q (q (q (w 0x69a08ac1db0b72 0x6261a08db9048a 0x3c3a124cf1507b1 0x17443b1897d1dda) (w 0xfa4791863f0c96 0x6d403080631536 0x76c78183af153a 0xf643b18d9e80c7)) (q (w 0x220479182b90c96 0x36ec1d78a9b153a 0xae412444db87d2 0x136c35f87571c66) (w 0x18c78183e91b76 0xebc54d8a9d041a 0x926714893480c7 0x2a741f5841700c5))) (q (q (w 0x36a031c115075e 0x76c3f640db8992 0xf541c0441799f2 0x105c01e80d90512) (w 0x2a740da80a300aa 0xfa4787441783b6 0x76c1d58cf90742 0x5e408a83eb082e)) (q (w 0x14c429a44178022 0x26ec26dc18302f6 0x376a26fc037028a 0xf641f285cf04de) (w 0xd040d481a708b2 0x1afc3ab455d87d2 0x30a22b0c1891102 0x372c2b182ff023a)))))) (q (q (q (q (q (w 0x3cd42e889471286 0x11fc32283d90c7e 0x9247818f230572 0x137c2b083e90aba) (w 0x33e41068033153a 0xa0c5e044df87d6 0xe842b0c3e90abb 0x105c67c84df0756)) (q (w 0x76c008806307d6 0x76c2dc811502f2 0xf941f48f5080c7 0x5e61af8282822b) (w 0x26ec1c2802109b5 0x12ac2dc4417828a 0x6ea031c1db00c6 0x1bba26fc003000a))) (q (q (w 0x2c0dd46ef89d6 0x3a7c06f46f1801a 0x1fb603c876309ca 0x4b427282d50951) (w 0x44c08780f5084a 0x1fb40c1817f007e 0x76c26f8a4d00f2 0x12a207ac6ef1536)) (q (w 0x1d8c2e1859d05a6 0x43c3c4817f0ab6 0x12fc0f181bb1306 0x3d404280a30986) (w 0x29340c3820d00f2 0x1e654d81db09be 0x6ec27280a30651 0x60c08781c50ec6)))) (q (q (q (w 0x1bc476f803d02f6 0x76c26f8a4d00f2 0x73451e40799536 0x1e41de86f081eb) (w 0x3d41fb83f903b6 0x57a03cc20d0a26 0xfc30e8183000e 0x1ae435b869d084a)) (q (w 0x1b04437403f8ec6 0x283405180a90eae 0x107c03d85110652 0xfe0ed8347007e) (w 0x1d8c5f4807b03b1 0x3401e81850b06 0x34d201fc03f021e 0x13a427284250ec6))) (q (q (w 0x3b7c23d8a8480f7 0xfe1fb807b007e 0x29b403dc6c10ead 0x34141800b000e) (w 0xfc1de8c811b52 0x144c03c83f907ee 0x1b1c49e403f841a 0x16e401f807991ba)) (q (w 0xfe03181db0022 0x1d8c21286170d71 0x71630c86b881eb 0x10920e6c10113c1) (w 0xc9c33542d58226 0xa0c59543278cde 0xebc54d86110c3a 0x1396088817a8653))))) (q (q (q (q (w 0x1ae435b8329163d 0xebc54d87631dda 0x1c7414788448653 0x47445344e98d72) (w 0xd2c137838315b6 0x13a42ad8f01108a 0x137c0c38a9b0de2 0x6ec02d8061025a)) (q (w 0x1860ed83af039a 0x21140058007047d 0x4b654d871d09d2 0x36020ddc2831e95) (w 0xe0c1c2834b051e 0x92c03b81d902da 0x2a6c09681bb0b96 0x5ea03bc5af075e))) (q (q (w 0x4ec0068385051a 0x18403bc077021e 0xfe4194841907ee 0x16e41d78a9b041a) (w 0xfc03181db0022 0x1861218eaa807f 0x1de1d78a9b00ed 0x18c01f820d1cb5)) (q (w 0x124a096c1db0b72 0x235c41382fd0112 0x3cda0b6c20d0fbe 0xebc019816d0082) (w 0x238c17a81de82db 0x1c742ad8efb164a 0x343454286bf11ca 0x5b400e820d11ae)))) (q (q (q (w 0x16e41d7820d0066 0x387c0ed803f025a 0x158c0b5401d80c6 0x22cc46b88e70266) (w 0x399c570403f841a 0x1b1c4a38391080a 0x2f240998c0f041a 0x16e470f8033007e)) (q (w 0x1e4c2e1403f83b6 0xa840f18f270b26 0x834044816b023a 0x13746af412d8ac6) (w 0x4ac4c18d4503c6 0x167c2d085930262 0x100c592816b0e86 0x2344436820d0066))) (q (q (w 0x4ae2b188d711b6 0x11ea098c20d02d5 0x2c94542859d006a 0x4ac47184eb0d42) (w 0x834019812d0fbe 0x158c098811d11ba 0x13ac152412b91ae 0xbfc17e88e30fbe)) (q (w 0xcc473812b05ea 0x4b636389468257 0x14f43008509127d 0x147c28b86a71362) (w 0x351426c84dd1eaa 0x1d0c3a38a45132a 0x1b044a28403164a 0x158c10686c51282))))))) (q (q (q (q (q (q (w 0x4446b34131920a 0xc8c03283891ce6 0x28244a28c19063a 0x2a1436086451752) (w 0x6f4098894309d6 0x8340198d4f0ee6 0xcc5b2893d0ac6 0x44095812d0d8e)) (q (w 0x18c00e803f1c3e 0xfe1918326803b 0x760ed801d0b71 0x18e35f8e191245) (w 0x44600e85b31e79 0x250c1de86191415 0xfac1f485910aba 0x385c10681db1dda))) (q (q (w 0x272c5cf412b8afe 0x39cc1648ad28263 0x186430586450ba2 0x3bb438e89711e06) (w 0x4da0b6c6bf1c2e 0x1d7c37c843304c2 0x113c20686dd0dae 0x166400d8b25096a)) (q (w 0xb840d0819d0b26 0x260c4d28a7303c6 0x2af450787430472 0x8340b0812b0806) (w 0x4ae01980990a76 0x310c300871b1c9d 0x10041c4838b1416 0x1c3c4c18af70e86)))) (q (q (q (w 0xc223413784c2 0x39da0e6c4830ab2 0x3c0c2e88ba90c8a 0x16cc505871d0c16) (w 0xfac2b042398afe 0x1fa47768239077a 0x15fc70b81db1286 0x4ac17e82ff05ea)) (q (w 0x8e6019801d0222 0x36a420c864d1045 0x96c59c8b090eda 0x25ac77686910666) (w 0x282a152ce1712e2 0x4520b6c57f02da 0x1d0c4c181e3030e 0x5b41c483bd0802))) (q (q (w 0x83409582ff0472 0x26400e857f1c2e 0x1092088c0330222 0x37ec170412b82b2) (w 0x1d0c14f89a514de 0x16442018abd1e52 0x16cc4928099041a 0x25d4361896f0066)) (q (w 0x44400e89470d7e 0x8e61f5835282db 0x76c0b682fd0fee 0x16cc492820d0066) (w 0x3c7a0b6c01d0222 0x3cac4ba43278036 0x25844a3816d0d7e 0x36a088c01d0222))))) (q (q (q (q (w 0x70401e85c500d2 0x20b42ae818f0b46 0x32b41f583e907ca 0x1c1c48d81db010a) (w 0x10143a58a190e8a 0x20b2034c20d0722 0x260c0348c7307d6 0xe4410684050e86)) (q (w 0x10041308c5c80d3 0x18042e485cd123a 0x13b43228d110eea 0xbf472e89210fca) (w 0x248c03482f505fe 0xe447a186c30d7e 0x246c6a14069841a 0x267206dc1490b66))) (q (q (w 0x36c45c416d8756 0x1a62d98ddd00d2 0x180438c856b0d59 0x132c49f85fd0eba) (w 0x97c13084270866 0x14417184b50962 0x3a409781a5009e 0x28640f181e5165a)) (q (w 0x260c4d28a73132a 0x6f43a187470e96 0x22f41c8895f0802 0x83449d887f120a) (w 0x1a404c83c90a76 0xcc008801d0222 0x8341f5895e80a3 0x67419340db8132)))) (q (q (q (w 0x26940f182e10342 0x100c50787431306 0xbf411c87dc833b 0x36c43488b7033a) (w 0x8340ed816100a2 0x26435185b30a76 0x4400e811100d2 0x191468040518066)) (q (w 0xfa478184ef1cf2 0x24f44a18f2b07d6 0x16440a486a30b66 0x44088806900a2) (w 0x36e1068033003a 0x3cac3fa83ab0081 0xfa467c84ef10ee 0x52406d86bf07d6))) (q (q (w 0x444351806900a2 0x16cc10680330022 0xfe46f04041803a 0x36a41308dd7026e) (w 0x96c49f8389077a 0x2514199871d1dda 0x22f44f28a850d82 0x21fc49d88d7041a)) (q (w 0x15fc0198ddd0132 0x84655855880a3 0xe140c184d1051e 0xebc5058da50d6e) (w 0x15fc028814900d3 0x15fc37f4051928e 0x1afc06688e711ca 0x36e2d9820d0d8e)))))) (q (q (q (q (q (w 0x1a60a4857f00d1 0x4461d083391b49 0xcc00880db00a1 0x3642028c041003a) (w 0x24fc32285cd07f2 0x1644143895f1286 0x1b0404c8391128a 0x24ec43f8905117a)) (q (w 0x2a1410688d71bba 0x3d3453240db8066 0x3204471874d0646 0xfe41fb85910802) (w 0x2643c783910fbe 0x1b1c46980cd1166 0x8340198a8501b6 0x103c5ac40db8b66))) (q (q (w 0x2fec6f44137881a 0xbf43228ba90fbe 0x16440ce88e305ea 0x26435f88e502b2) (w 0x234446988d7019a 0x8340b088dd10da 0x2a141b585b30a76 0x2af41e781e2819b)) (q (w 0x13b409541598542 0x2ea45fd87e900de 0x19140ac82f505fa 0x251404c85911286) (w 0x1b1c360893d1bba 0x36c0a48a85019a 0x7402080510d46 0x37f200ec033041a)))) (q (q (q (w 0xe8459540418646 0x1f32028c253066e 0x2ea44a8406f803a 0x33617a8c9505fe) (w 0x22fc08e83411825 0x1d0c4c1888f03c2 0x21e40668a870806 0x254c4a7806f1066)) (q (w 0xcc49c86bf0d86 0x76c2dc801d1252 0x7fc3e6883280df 0x2e1a037c01d00de) (w 0x17346e640cd9e32 0x74037862c81b7 0x252c2868a8680df 0x1a4459c8a868257))) (q (q (w 0x31cc41941598afe 0x10143a183eb1306 0x26449c815914b2 0x17e20acc5b3122e) (w 0x32620cec2990516 0x20ca0d0c5cd04e2 0xcc0ac81ff144e 0x24e435f895311b2)) (q (w 0x6120acc01d00de 0xf414c834503aa 0x1a5c543868915b2 0x2fec2be84250a16) (w 0x1fac3228d1114ee 0xbd417f82fd12a2 0x3cac0ac41a59296 0x1b0c4a9894f034a))))) (q (q (q (q (w 0xcc00888d90d7e 0x7403789391296 0x7600e89390d8e 0x2454037c5b710a5) (w 0x85c10f87d482b3 0x191454188e2834b 0x160c57c42398c82 0xa862678e80850f)) (q (w 0x1ada0e2c3bd0389 0x1812193c3b50d2a 0x291407643378c8e 0x9846b640ed94e6) (w 0xe442b186ac8697 0xf3e5f088bc8717 0x24fa219cf1b124d 0xe2c4b444938696))) (q (q (w 0x14dc0bf44df8696 0xebc3b180f50d6e 0x135451040f594ee 0x316a277c7d7195a) (w 0x1d3453245099b52 0x144e10f808d0806 0x16462018a1b1a71 0x19bc10b84c91439)) (q (w 0x376c00585088c0b 0x3a9442045098b6e 0x22f41c889468c23 0x22e41c889248d43) (w 0x21ac1c88d9c8ddf 0x218c1de871c8de3 0x1afc2ad856310c2 0x207410b85a3164a)))) (q (q (q (w 0x1bc67c88510aba 0x3a5c3a546f98b6e 0x134c10b8403112e 0x1bfe0ac89431062) (w 0x18c10b855b1df5 0x3bda031c921105a 0x85c3ea883f1de2 0xa9426988970a26)) (q (w 0xa9635f86c319f2 0x172441c8f110f11 0x134c12d83330b7e 0x85c41e883b107e) (w 0x18c152855b164a 0xa92031c6bf0d86 0x20b441d883f019a 0x1afc031859d0b46))) (q (q (w 0x225a031ccf90d86 0x2f7410b80cd9d72 0x1c6646488b9104a 0x20bc10b85a30199) (w 0x1c6403189131266 0xfa437c8cf90dfe 0x3aba031c3eb07ca 0x20c44a382170ac6)) (q (w 0x3360ac89271286 0x85c37fc5631649 0x16fa38cc82d124a 0x134c2b183ff1436) (w 0x1c6e41e88410c22 0x158c50c8d3912e5 0x85c2018b250e96 0x2a0a38cc7190e36)))))))) (q (q (q (q (w 0x265455086ab15c6 0x158c1ff87470e92 0x168c420882d0c22 0x1c6638c859d13ba) (w 0x293c10b85a31e61 0x1c644898933105e 0xf9437c8063019a 0x218a031c3e907d6)) (q (w 0x331c10b85a30dfe 0x16dc0378851103a 0x4540038a66819b 0x1fa237fc3e907ca) (w 0x1bfc28681c51a36 0x85c201874b1432 0x331c1f581591062 0x29b45c6471b87d2))) (q (q (w 0xa0c0058007001a 0x3c1a3abc5091b52 0x1d5c30c83bd1b02 0x1d761f483eb07ca) (w 0x2c942ad81c50ead 0xf943ae82170b46 0x331c67c871b07d2 0x259a38dc3eb07d2)) (q (w 0x213c43182171982 0x1d764288847103a 0xc8c26485130fa9 0x20ec68885091412) (w 0x158c4cb86010d86 0x20c4420882d0c22 0x158c5ad838a8ebf 0x22f44a386ff1732)))) (q (q (q (w 0x3ca433746ff82b2 0x13246cd86c30646 0xa1459285c50ac6 0x265450c86ff0b46) (w 0x85c20187470e96 0xfa41f583e50ebe 0xfc33742858cae 0x24c42e286450992)) (q (w 0xffc3a586c31432 0x293c43e85a3042e 0x33e41428927105e 0x18c066871b0eba) (w 0xfac1f2801d0066 0x3bdc6d0403f87d2 0x2592031c55b1de2 0x96c19985c91d7e))) (w 0x3d5c3c4897112fe 0x232403185c30d7e 0x27744a1883d042e 0xc7)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,105564794527897),(9,963870381855465495),(10,3925385817382702699704222881551757502893400078),(14,864786796234940447),(25,1425454),(26,132506923532469),(31,4340911080680540522287471545294896),(32,1085494517682217105),(38,1271296301560332348942882221340195510901293090),(40,8486344547654174097561),(43,1094503917570736158),(46,96768768655499),(48,828762946549137542),(49,186345845294214959731760552926608869196493639979114543),(50,73450951463264431780536494),(52,75263565208732508915761305),(53,3166841946425577551089311086220187494791651334),(54,85837127803393394184757267),(55,13892272158),(56,6491118844266153468700924303376398),(58,1099011914909532372),(59,41376379723343264748579309127770259609),(60,1876154),(61,1089951383434608699),(62,7564029863616033464461),(64,1067447680156934282),(67,12322888955985366491143),(78,1582191371073917348503010435743750),(88,5866722219609308217422),(96,927837191354318991),(97,963870386419859607),(100,1040432130579177622),(104,1589801458478759958),(105,133056612122702),(107,29319698112917294823981078),(109,601709892007956818701038461062),(118,562165413741641321675455296180960576946210),(119,289712426013869455805281026054),(122,5050916747323725507941713218551953),(130,950361788171845811),(132,34156139369260888915304480),(133,123615100178952994481725446),(136,1094492919233421465),(138,125356876300442),(149,9187564019032159035488),(150,16643981371),(152,230284353321311817703318831118),(155,2914887322415409610766),(156,5903674262249740066958),(161,12618036865563303231567),(172,6040436766),(173,15052993570294320398402),(174,9150670557827942441133),(180,26296202859679909463449626),(181,29319808829440770737168406),(182,65288746528717261354746001),(183,9187573052074903404713),(184,15704260699),(185,1085497268139008167),(188,1103507265045233832),(196,73450139590326567721648266),(201,1121529913046163639),(204,711654509138894875),(206,127008761127081),(208,8966176092743296950407),(210,702640713217089569),(211,1094498968627724434),(212,1094477526137757862),(219,102265185861787),(220,7822338331537795268742),(221,68915560944110687472648338),(226,1121528812863299737),(228,927840490828922958),(230,4665489063924366846437587418677398),(234,14832279698),(239,1085496716705530001),(243,7890565457472276351061643988418570),(257,79167052046361),(284,7464513588753690514310373552111663),(286,194621209395299),(287,91819019944070),(288,94018043199622),(289,98416089710726),(290,124804368777350),(292,16242098262),(293,92918531571846),(294,95117554827398),(295,99515601338502),(301,1121529913650462902),(302,16242262243),(306,10847144912192706764806),(317,819750800968704134),(318,1035923583082487942),(319,1035927981128999046),(321,1026919683100868776),(323,9187505490932996333721),(334,7416487435123968778406),(336,12987052816778924777545),(337,8966158054153451397289),(338,1526545167755977995674228754156528328883112788587708809263),(339,10994736881380184383498),(341,8892118868581690892434),(349,837765199746654346),(350,1053937981860438154),(351,8744810635517526139046),(362,8412634141897239240853),(365,3288653839),(380,8295805143538884275084386078416930),(388,8412584591307564245134),(397,7121262966551994310710),(403,1121529912375025817),(404,9187397383648332578969),(405,72542670448848202592682128),(408,9187582063122516156623),(409,1121529913650503862),(410,11289920815357093109778),(411,1085496716571312273),(419,837769598330101906),(420,1089971177462849682),(421,108202698242195238399959087),(425,2765572829193405282940955101450993174038831136),(426,29319845686869884500394006),(453,113643491624268673533354039),(454,842270998598623371),(457,74055672636498179599925414),(481,1116998273120780440),(482,34155991763780352531103776),(485,122406174417886809864421391),(487,15704965174),(523,6789226065828324253831),(532,3579060206902842753046),(533,13577312604388730871887),(536,8966176081197418266670),(537,15705227350),(538,83571004612695),(541,136353804386393),(548,1035947225669755014),(549,534854176828936409132123234440),(555,1121528814205984944),(556,8966176068551893532811),(559,117657945710681),(562,136903225057464),(572,12175328519691929477130),(573,72846451628431127596040337),(580,337595668526287600406963181068202616815647),(584,33618463044437783661710049189722194465779211157514),(585,886434585200288257137426489391),(588,129207784546474),(598,1040455772629557383),(608,8966176092742760087718),(616,134704335896755),(621,55617192357313042611093640),(623,511844167832509889593563765195959699955759),(625,1044962121035997319),(626,55617266144289887205113992),(628,75263602102221206694822057),(631,280418925516692073875905071036444250071070),(634,131955422773392),(635,959381633421082768),(638,1349335297463611990350640413746811213680492578),(642,1121528814205984976),(644,8670996634326120333471),(646,9187564041573221212305),(649,240187873635594878045594705937),(653,113652751966364216383176756),(661,12483035227),(663,133605831155925),(666,116560246309013),(675,4949509608749678336012163389587478),(676,14564352151),(686,68915671611059932532818076),(687,122408203798455938494070850),(688,8412557569709195903132),(691,837771247530205330),(698,12886425664),(700,55616823422433217888854151),(702,1026940026482163865),(712,34155733486838174628315168),(717,8560329705972183711912),(723,8892389102701946159248),(725,247616118703174372530829410332),(733,134156593627341),(736,4746593934771483100679847805403183),(741,100616656593031),(743,15705358563),(744,16242229475),(745,3579064710499651502097),(746,3579060201952221806617),(748,1639370194860736556),(749,206716307021912),(758,117660696887324),(760,71335294376443485393354919),(761,16617317571321613030285861654378921990),(770,596758432052601369314199994397),(771,1585388571379564624),(774,1085494517279621265),(776,9150404801458388541468),(778,1115169303443433507736411460740919381498912774),(783,1117024664621465768),(784,1080992019110232232),(785,1117020816129196200),(786,1117024664621220008),(788,1121521666105204940),(789,123314123386407213708361757),(790,1523808),(793,130305752514731),(798,7896134288640320413774),(801,11437373169657520209951),(810,1099010266179010764),(817,9187577559523492823249),(819,26599578080272879938953242),(827,222109201236019),(839,1675403390463148084),(845,1085497266461565104),(848,1116992769186340921),(873,14351864145614343323654),(874,29319661219450040407744537),(875,14499438098204019736582),(876,117570471175457090184601610),(877,14942159955973048975366),(878,15089733908562725388294),(879,15089887040847405711394),(880,279805884750272098667825020966),(881,3023169),(882,1932159145617358880),(883,3547439),(884,157784281120800),(885,2398292919958622126094),(886,3350793),(887,9150512902143969075257),(888,74960116241692341310070841),(890,3481873),(891,124807120519336),(892,291316103651970565709431472830503574700062),(893,5866758253904959512715),(894,3449113),(895,2305136713789346096412495470064619636703227033333574926366),(896,3547417),(897,41209840783785283336580440055691345951),(898,2398328948755641090070),(899,3416349),(900,3547421),(901,86744006635571494795870222),(905,3514655),(906,100949475365906288218857546),(907,14647165183078376472610),(908,337599989004071538910084753733556197785647),(910,136905506881720),(911,3186983),(915,1445681871819456550),(916,1616818657659502606),(917,3481903),(919,26599578134329822517215302),(921,3055923),(922,1121523315976560841),(923,3449143),(926,3547447),(927,3416379),(928,80273610948675),(934,3547457),(935,827043686533867342118183862342),(936,4464634540573453647904),(937,14942313105852063088706),(938,711649014735487006),(939,9187505468389987778719),(940,240188175867049786649616834577),(941,8560329705974532849870),(942,2765620472380536568518641394848953588469063710),(944,102266796662930),(945,1121521666105114777),(946,3187019),(948,1585381974309797920),(950,1121528264047395029),(951,3514703),(954,1062978719843991756),(955,869295894494970001),(957,3514711),(959,2434136767347830231678982132613144),(960,28110882973792946496987150),(961,1121502421899804825),(962,62871706699349633019265160),(963,1080944184179867760),(968,4464634531777360429081),(970,702641815480746012),(972,1914055682974597134),(973,2941281),(974,125359158403281),(975,1400676665629884454),(980,1121523865061171353),(982,1116972981198831736),(984,53199119357155448965939336),(985,38219483354810329236405962346682769440),(986,1053922586415644778),(991,1035941177416278159),(993,74962256293719262833090758),(994,1117025214175502509),(997,1085489020191482032),(999,8633918497494601515146),(1000,133605830910133),(1004,238048629882912),(1005,842273746773524627),(1022,810742502202212376),(1023,36574286156395326617550880),(1032,1053941280395296874),(1040,4169450593402942259232),(1041,9187573053173408563387),(1051,8620640649140556501922417608097824),(1057,2312358120432819174024336059219974),(1058,8929061902373466046630),(1074,9187518998433074962585),(1075,10551893412126692425745),(1079,837749804301860922),(1081,864771402066083904),(1082,65289927187896921448718471),(1083,68915671624570731414888598),(1084,85768349671451),(1086,963869287847886934),(1088,80273610948698),(1089,80273610948704),(1090,3383607),(1092,1896081970556502072),(1093,1950089428668399638),(1095,86441553801710807428620317),(1096,14429044795),(1097,74962293182703809416765640),(1098,71031291804394930120867886),(1102,1121523315305160857),(1106,1121529912375042229),(1108,9187573055373639614641),(1109,1121523865061089449),(1112,616567588596571744834670559249),(1164,15704752156),(1206,9187190153185897865246),(1211,783705507583754289),(1212,8855301942176215605295),(1213,12322934001327489499206),(1214,1121523315305275561),(1215,3383655),(1216,2941249),(1217,3383583),(1218,2629919),(1219,1445673074652561430),(1220,1117019159009239136),(1221,4464580488031405129753),(1223,1117024659184681049),(1224,2941215),(1225,1292568830941724704),(1226,3449209),(1227,4464580488581832179760),(1228,1121528814138753193),(1229,36574286156377732283760672),(1231,299616552525258935523852427281),(1232,1117012018828288152),(1233,1094503917638443206),(1234,3383599),(1235,75264598415569963344822440),(1236,36574286124867380446691360),(1237,299615645461932312132019552281),(1238,36574286124865180886564896),(1239,12986944725439260139551),(1241,2892063),(1242,74962256293719262832951494),(1243,96718234826095207838384153),(1244,3088743),(1245,101167352135815),(1246,537295296858679958885143666717),(1247,3481959),(1248,824256599686439062),(1249,100617260703894),(1250,132506922590289),(1251,1026937277300465809),(1252,3547423),(1254,269902968788200383292715319340),(1255,34349391979108191297809778255867320902750264983586),(1256,1058448728514674830),(1257,11142297321521979711530),(1258,1121528814205477009),(1259,828762948495417479),(1260,8966203116540420317386),(1261,11806425149669892284448),(1262,1080949679992873053),(1263,1292559484488859662),(1265,133053122240658),(1267,10551947470165694996494),(1269,11142315338119512449038),(1270,747772005199160331514836926478),(1271,105563720646689),(1273,1020099166546597742856454406176),(1274,1094477525801844870),(1275,932354531118497878),(1276,11437526296992653131814),(1277,3023207),(1278,8966176068551625236614),(1279,36574175493949131160223792),(1280,1062978716488294539),(1281,226503757856800),(1282,10551974489564368805902),(1283,16712081601),(1284,132506923630800),(1285,1121523864993988761),(1286,136905506832562),(1287,2398292919958622093326),(1288,1058472916629209118),(1289,10536615994),(1290,963850593868234838),(1291,55314591967526261657600136),(1292,3514721),(1294,3579082725450198679584),(1295,3481935),(1296,255041945181199821217651351566),(1297,34156139369260889183813712),(1298,1292586425543950368),(1299,10536878138),(1300,707150362641645626),(1301,194068164771872),(1302,716150961873731630),(1303,1445681871819423758),(1304,36574286156372784414244886),(1305,4464634531777360625696),(1306,1950088878576943126),(1307,19647073926779507122053142),(1308,1544765462205054998),(1309,1292563883072208918),(1310,1876188),(1311,3449175),(1312,2810143),(1313,1085494518957400233),(1314,3383639),(1315,133605831188693),(1316,128104850071694),(1317,1292563332980850710),(1319,9150548936445525671993),(1320,1040432131183337622),(1321,1117010367546597430),(1322,2892119),(1323,9187573042176412975271),(1324,1116998272918749241),(1325,932341891634380959),(1326,14315123807345938333762),(1327,2914878323463230324753),(1328,133606032556210),(1329,16309330098),(1331,842260551895662682),(1332,1058448728581857446),(1333,1062978718233223343),(1334,136905506963634),(1335,1094504467595583658),(1336,2398292928205429145614),(1337,3383631),(1338,85765866643483),(1339,132504909906065),(1340,136905507012824),(1341,2744607),(1342,24181431293125797785845777),(1343,1085494517078286505),(1344,2941271),(1345,111225344855148633803726895),(1346,1917114),(1347,12550733920),(1348,1044962120432017583),(1349,19647110820264355939139598),(1350,1616854395612954672),(1351,121510263619771),(1352,16309330130),(1353,842269899086766219),(1354,14508844000472858901004302),(1356,74962293209726508034556072),(1357,16711983288),(1358,842274297670213779),(1359,132505715417264),(1360,3481969),(1361,12618090910408166268998),(1362,15772237997),(1363,131955691233424),(1364,6494024117452704669832),(1365,7084382987553988771984),(1366,1035927975893524519),(1367,2028448957264014187361744988487686),(1368,2028404384168011861222355525255174),(1369,1896143544348737592),(1370,6899798441129872670736),(1371,13872496542762679066649),(1372,455616342022563348727372857480),(1373,54710092195759845534777488),(1374,2398292928205697581070),(1375,8633913992245169733770),(1376,1116998270905163831),(1378,1085492868750647503),(1379,13872496542762075086873),(1380,13208332681418425950255),(1381,454633859402228370675813027716574434410502),(1382,129207783759915),(1383,129207784038539),(1385,132506923581610),(1386,9187577558973266985127),(1387,1058448728581857422),(1388,134156593750236),(1390,7084261359569871495198),(1391,279794095952431733781381193750),(1392,2398328961401299927062),(1394,11745468558),(1395,96218677321870),(1396,8006792252681929171110),(1397,108207753244613107694452806),(1398,8560226104488653357120),(1399,1080959577744744497),(1400,8855301948225745174700),(1401,1121530463808970968),(1402,6715326495140123959319),(1403,3449191),(1404,1026942225639629000),(1405,74962293209726508034818248),(1406,864793395117564060),(1407,1116998273120706712),(1408,1026942225236975816),(1409,13872496542762007986201),(1410,102815746965555),(1411,31435871654542306642878486),(1412,75264635363109006095352008),(1413,1121515066820534441),(1414,69519986937908557633470598),(1415,8486326530506415587462),(1416,106115020226720),(1417,132506721845329),(1418,8539496118570289373311757392994342),(1419,1094477526070509718),(1420,1094477526070542490),(1421,15839469781),(1422,963856087936098331),(1424,8486186851289478258712),(1425,977398780709625990),(1426,3579082729848245190688),(1427,12987016787981636993041),(1428,1585386372356341792),(1429,8486331036855090659496),(1430,12987052816778052313120),(1431,1121530462130938039),(1432,133605831123122),(1433,24181431311140196295327758),(1434,12986944727638752886809),(1435,1121530462063894697),(1436,136905573990569),(1438,16107044923),(1440,136903694680245),(1441,240187873930778806523334483997),(1442,29319808829410534100279318),(1443,10551929440923711389721),(1444,1094498968359362743),(1445,2028466291749516060052333485178886),(1446,1099011915513651410),(1447,16926990841650492131688462),(1448,136905506963666),(1449,1121528813870252208),(1450,29319698144468883111936022),(1451,10551947470165694996502),(1454,1067482319605629128),(1455,29319698112917294823981070),(1457,10551803340134145040406),(1459,16926990841650492131713038),(1460,1099011914909311159),(1461,13208413754460270772294),(1462,1044962122311344343),(1463,10551785325185745502233),(1464,544988887400325145),(1465,10551929453568162258970),(1466,1950089428668301334),(1467,824256049930616982),(1468,29319698112943136233275424),(1469,26599578080273431238426646),(1470,289712427268365160154757873716),(1471,1121523315976634537),(1472,1040455771153162409),(1473,1121523315976364201),(1474,1121529913046130869),(1475,136905507045596),(1476,73450914556265487358607560),(1477,8560329705974331457736),(1479,1121529911972389045),(1480,29319845718421472788291606),(1481,8966180598543021744334),(1482,1022417731398590602),(1483,931005870027791519697861410912),(1485,116009685147786),(1486,86744597007952393015926831),(1488,871610736541923756916582121486),(1489,15680241428789941633041),(1490,824246153117778006),(1491,68613440138143526198296711),(1492,132506923434160),(1494,1445722007819452472),(1495,299615645461891771489036132384),(1496,596758433233301074223644999712),(1497,963870386016215063),(1498,134156727500883),(1499,1085496716772614289),(1500,41210997066852412905024768521708699798),(1501,34155069322960886986653713),(1502,1094475876803010707),(1503,1540347081171599447),(1505,828762948696940713),(1506,26599578134303431016529945),(1507,238048629948448),(1509,1445708812874612768),(1510,1932097572362125344),(1511,12618009843415447429145),(1512,792729753094414482),(1513,1085496717980844236),(1514,188570606698528),(1515,34155991687204313848217632),(1516,1062978719844114637),(1517,3579082729848245190685),(1518,6899901992032109551670),(1519,1121529911972421813),(1520,128655075008566),(1521,1117025214511390934),(1522,1089970077414260850),(1523,1932097572630626384),(1524,125359158263965),(1525,58337459990945389100597392),(1526,1441205211435040793),(1527,1062978718233125003),(1528,1085494518957662409),(1529,70730536080009972552138919),(1530,8966203116541158547657),(1531,3579082729848245256224),(1532,132506990485703),(1533,132506990485680),(1534,121509726724252),(1535,1085497817626738888),(1536,1094504467595583690),(1537,113652751966364216383438932),(1538,133605831139541),(1539,133605830860978),(1540,133605830877365),(1541,1040432681274646678),(1542,454634856302932895936409607748017654521874),(1544,194068164837408),(1547,127008761258150),(1549,10551929453568162258958),(1551,12986944727089064575051),(1552,1085496718115152076),(1553,136354006221005),(1554,86441553801713007995387935),(1555,1094477525197996179),(1557,62476170255734852596722090179832643650),(1558,819690869933482013),(1559,1116992773347090489),(1560,6715299456500600873014),(1562,1058448728716075162),(1564,819684821210210321),(1565,1058448728715903115),(1566,100949106403997718168330257),(1567,1445681871819456526),(1568,123615100291544634567647238),(1571,102816485294234),(1572,792729752825897095),(1573,1044962120431952041),(1574,1094503917571219669),(1575,3894678253593903689401101198688392),(1576,1085463729074946190),(1577,119311374639250),(1578,8486322025257252274310),(1579,1085463728604979342),(1580,1044962122311000233),(1581,1058470171071824010),(1583,869291496448450713),(1584,869287647553724561),(1585,12483739702),(1586,1049465169229701263),(1587,601709892008019875145216278732),(1588,1121529913046163637),(1589,869295894964723857),(1590,1040428282691272873),(1591,132506990543021),(1592,869296444452053046),(1593,10551947455322220896270),(1594,1085496714558021774),(1595,5829873742162616893457),(1598,1661885444017373222),(1599,571996609764109550677930729494),(1600,837768498281513018),(1602,98416425255046),(1603,8966135548799832473746),(1604,1040432681274695830),(1605,788210208669253766),(1606,8523413684433464967302),(1607,9003038049643661779112),(1608,684600475714592801),(1611,69823804979450584575099014),(1613,15369437304),(1614,279794095952418218034696757270),(1615,1950152650117210150),(1616,127008760782983),(1617,106114214731921),(1618,1035880694544719911),(1619,1098993769745629280),(1620,8966144543354501931158),(1622,927828394320977935),(1623,36573585126071831024295968),(1624,1035927976296177703),(1625,34155733468823776722681870),(1626,12617969311018801094687),(1627,968374537145409671),(1628,7600896314770914394139),(1629,160949132097932079029763121166),(1630,1121530463204548777),(1631,1085496717980688557),(1633,12322934001327489499150),(1634,911186135677808726171221499951),(1635,1121528809910419486),(1636,7600923336362504347663),(1637,8929034874177625145458),(1638,8412584591307564245127),(1639,68915892971992665942253714),(1641,8412526042313250930856),(1642,810742502202261534),(1643,864790096045736000),(1644,824256600088977543),(1645,7084337941660231131200),(1646,864778547750445120),(1647,7084391984856363483200),(1648,102816283992218),(1649,1116998273120755879),(1650,69823103782471361639809159),(1651,8523413693231168536710),(1652,1094503917571063974),(1653,8486466149785069477952),(1654,1094503917638443174),(1655,101716571013289),(1656,1860043827621675046),(1657,121510397894802),(1658,16376365229),(1659,98967590600800),(1660,1876124),(1661,34155991763780352463994912),(1662,129207784399021),(1663,129207784300717),(1665,833262149740863630),(1666,1080977169931051089),(1667,9150287705671201398812),(1668,1116976276981891161),(1669,36574175471427282584936465),(1670,837755298839748666),(1671,1860030631871332366),(1672,132506923630768),(1673,827014676003959742973000204302),(1674,788217355763310608),(1675,128106460790951),(1676,136904567341208),(1678,435806883542358030672054009992),(1679,7600761199081552486428),(1680,8670987641421523443850),(1681,1058470170803527855),(1682,1058448729185837225),(1683,1121502421899878560),(1684,1040455770549117063),(1685,792729753027223687),(1686,788223404620783751),(1687,96768768532615),(1688,1040432681274704047),(1689,828762948562706598),(1691,1067480117562171565),(1692,12987016787981905813536),(1693,70729023428980979902275750),(1694,1085469777194246313),(1695,13577348635934797389872),(1696,111225640025577860217970735),(1698,3579064711051689197600),(1699,16241639454),(1700,128653464395806),(1701,10603683870),(1702,12483543070),(1704,15704768542),(1705,132507057242142),(1706,133051510644766),(1707,8892393620597372297385),(1708,102814940921886),(1709,1085492868750647441),(1710,1094503917571219657),(1712,3579082725450198679581),(1713,9187573052624927580329),(1714,68613661539609205741576364),(1716,119311374590104),(1717,1121496924677357718),(1719,96768768458791),(1720,224308023345251),(1721,114912791191690),(1722,101167352160406),(1723,1058471821681737932),(1724,129207986045134),(1725,15772459214),(1726,16175112368),(1727,614091105974070521880817033383),(1728,136905507012792),(1729,9187573055373639614631),(1730,75264635363083714307678358),(1731,1094475325906346131),(1732,7084252339176946802713),(1733,9150666051479267508390),(1734,648571678896660496),(1735,1099011914909589718),(1736,8707921672960638042284),(1737,1094504467058622643),(1738,136904768422069),(1739,927820695659610193),(1740,564555066033151200969620537478),(1741,9150611980242568675448),(1742,1116991675178483832),(1745,711654513434615946),(1746,968375087236792473),(1747,8892389116999019921579),(1748,124806650757288),(1749,8412557571359201657000),(1750,68915413320611904489603206),(1751,13872496542763753201720),(1752,1085463728873529489),(1753,8670811983992216232071),(1754,129758144053323),(1755,896317493198766215),(1756,1094477526137757831),(1758,8634121186418619629703),(1759,101167351849095),(1760,7674777890850203615367),(1761,41375994347649111740733434897285513247),(1762,828762948696760467),(1763,968375087236792467),(1764,1040432681274720431),(1765,69823878640316744065187990),(1767,1022418831984132266),(1768,1121521114201645228),(1769,1094498966815826101),(1770,616567892008974100318041473176),(1771,2398328957552807952398),(1772,824254950418882710),(1773,1026919682631098536),(1774,14429143118),(1775,1121528813937164464),(1776,10552240204141474078734),(1777,136905372475576),(1779,684626314707345437),(1781,75264635327079107953885337),(1782,6862891406993494630427),(1783,7896044219949998620695),(1784,69518842685763405895426071),(1786,1089970077414260843),(1787,255032272593907155633241767950),(1789,9150620988537844391975),(1791,12322780866295170981919),(1792,1121523314097201318),(1793,11437373169657520111647),(1794,96218878656678),(1795,1441214007527989280),(1797,134702188167317),(1798,1441187618577702937),(1799,968367938397724810),(1800,927794302950825999),(1801,786491),(1802,19647110815760756311769105),(1803,16711983320),(1805,1099011913835569335),(1806,1116988926331912283),(1807,14362820694),(1809,792729753027199111),(1810,1950111969327906841),(1811,1441218407722131481),(1812,14362239062),(1813,73449143430113391803678865),(1814,747805852612901954708832616486),(1815,7896017208799139078230),(1816,74962256293718159898493070),(1818,1026923531458642059),(1819,1089999764765114536),(1820,1058442681200525451),(1821,932341891634380939),(1822,8523413693231168536719),(1823,932345739992227975),(1825,8892294512816187367510),(1826,129206509478058),(1827,1085496716705767594),(1828,96768768655375),(1829,579425760714622238660811366566),(1830,963885233048445062),(1832,1085496718316142761),(1833,8523413689380864647334),(1834,1693488165703065656),(1835,132504641470601),(1836,963832448436281361),(1838,7674773372950952099918),(1839,15237276345301798739990),(1840,1292586423731814425),(1841,1855518784295788569),(1842,9150404794861318774800),(1844,7674638253967014707228),(1846,3579078221850571309085),(1847,963817603619627037),(1848,299615645461932311582263738393),(1849,8707921674059747000488),(1850,117658415185998),(1852,68915671624574030218207382),(1853,8892357585753643548848),(1855,122114716163302961300955174),(1857,7896026205551489368087),(1858,73450914551752541345202310),(1861,864793394580627612),(1862,963823652813062173),(1863,616549754321222703099085709344),(1864,1094503917570941109),(1866,70126220910809327057813656),(1868,12282405030),(1869,1085497264984948905),(1870,86441553765684210439553055),(1872,1441218405574565920),(1876,68915671624575129729958038),(1878,128653330178076),(1879,34155733468823776118824992),(1881,75264229273503114548084790),(1882,188022327369750),(1883,648567827518971919),(1885,932341341543014539),(1886,2398288416358994722833),(1887,108202661326189092844003375),(1888,9187573052623585460403),(1889,9187577552374452387993),(1890,136905372786861),(1891,932341341542989959),(1894,1049431081818857606),(1896,125356876300427),(1897,1116946039942357079),(1899,827013463056335586910334738449),(1900,3210026233041166532633),(1901,9187577548526832779416),(1904,788225053955334286),(1905,842269349196734606),(1906,6604722588596890099850),(1907,10551893420373096783894),(1908,824254950418817166),(1909,824254950418858126),(1910,136903694655641),(1913,133053792608320),(1914,1026923531458732200),(1915,9187573042176144588972),(1916,1121529913046384852),(1918,1445717610041507888),(1921,1982698),(1922,16241131611),(1925,133051510906910),(1926,133056746504362),(1927,68915413320611903885770907),(1929,1053941280395296859),(1931,1982560),(1936,8892357563211104788625),(1937,1062978718568767627),(1940,1117023007769755754),(1943,16241918016),(1944,279803768724178326555694850080),(1947,9664159760),(1949,1916995),(1951,16242032718),(1952,12885844032),(1953,15705161806),(1954,128655746097216),(1955,5050921701503652777108331113562265),(1956,15705047104),(1958,132506923171921),(1959,455617246982524230922429259790),(1961,569517707998579937309006938246),(1963,16108044400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076578 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ca066c56317ed 0x24844ee8063195e 0x24cc41e85b7042e 0xbfc577885f1192) (w 0x18641de8dde80c7 0x35f44b68757050b 0x2ea46a4471b85ea 0x1d743eb806f09d6)) (q (w 0x168c10b80cc8ebb 0x245441689250dde 0x265450c86fe819b 0x85c20087470e96) (w 0x1bfe1f588310d42 0x1b0c2e384c91cd1 0x1d7e200874b1432 0x2c003800d0f29))) (q (q (w 0x20e42e484fc8ee7 0x191472884c90eea 0x20d4361883b1cd2 0x20e23c7c82b103e) (w 0x20ec3978e51085a 0x16f4361858b0b1e 0x29dc3af87730f1e 0x210430887d50ac6)) (q (w 0xbd46be82fd05fe 0x14c0404611819a 0x14e33780e301c2 0x3444728860109bd) (w 0x25bc4bf89950103 0x171436187890f16 0x1fdc01e80530992 0x137e52985631b36)))) (q (q (q (w 0x2061c8808112dd 0x18043de85151805 0x2f8c68886df0896 0x1f741e78397007a) (w 0x2044608869119a 0x265420083890de2 0x1b0c35f874d12fe 0x170c3c987890f16)) (q (w 0x184410b85a309be 0xbdc1f480cd0dfe 0x1d742db8d7d05f6 0xf941f582f505fa) (w 0x1d2c37280528103 0x85c2d18401007a 0x20bc527887d0fce 0x18c38d8081124e))) (q (q (w 0xfa401f82f505fa 0x7401983e507d6 0x20dc472403f8022 0x18e20186bf0e92) (w 0x237c3008a8d1d7d 0x96c1998d810b92 0x22cc54286bf11ca 0x134c1de808191ae)) (q (w 0x173411c8d90819b 0x1afc46f8a8511ca 0x265c3a486031542 0x239c1c8856307fe) (w 0xfe41fb8c81019a 0x3cc2066c8d71166 0x1c6410b80810712 0x134c06688271a1a))))) (q (q (q (q (w 0x20646b88d311c6 0xb4c4138d0d0c09 0x144a066c3f9059a 0x34345ed423989aa) (w 0xfdc2ad82f7904e 0x237428687571dda 0x181a17dc8d7019a 0x1a3436884df8992)) (q (w 0x2a1435586451412 0x1d2c30089951432 0x158c1ff89970e8e 0x1f7c17d88e70722) (w 0x235c45980810472 0xd2a040c5b711a6 0x132430085c50f36 0x19bc33688df042e))) (q (q (w 0xb4c76288271a1a 0x1d8c7768c8107f2 0x2fda142c8dd050a 0xbee4138d0d042e) (w 0x172426484fd11bd 0x19146c88ba91ca2 0x236c468886d150a 0x2b64542450d91ae)) (q (w 0x237a289ca330d1a 0x163c728872f085a 0x144c2de8a850b16 0xfdc640850d0b3a) (w 0xe442b182fb07f2 0x1f7c53b828511ce 0xbd417f82fd11c6 0x16dc46988d70102)))) (q (q (q (w 0xfc70f88491166 0xa9201fc01d0066 0x214c2bf896d198e 0x2062da85b3109e) (w 0xd4c3eb82fd0471 0xfa440e82170102 0x213c42983e507d6 0x7401985b50b66)) (q (w 0x7401f85b51092 0x217c747884e807f 0xeac4b68cc70df2 0x20640e821719aa) (w 0x217c191803d00a5 0x132426a84d30fae 0x168c50c81590b8e 0x85c2018b250e96))) (q (q (w 0x13ac2dc4285903a 0x217c3eb803d00a6 0xa1417a82ff05fa 0x335404088630ac6) (w 0xfa41f583e510a2 0xe1414684da8103 0x33e47548e790756 0xfac1f480810282)) (q (w 0x4400e803307ca 0x85c0314081807e 0xfe4066882711c6 0x7cc06c4063875e) (w 0xa2401e807d00ee 0x18c1fd82830652 0x235c46e82390fbe 0x4401985b711a6)))))) (q (q (q (q (q (w 0xebc1c1835b070a 0x7404088490282 0x3d43ef4063807e 0xbd417f82fd11c6) (w 0x21240a088dd00c6 0x4400e8033007e 0xfdc64040638102 0x1bec125407787f2)) (q (w 0xe0c0bd80f7038e 0x1dc1d585cb007a 0x50411c87df05ee 0x1f646b85b711a6) (w 0x9f432285f11a21 0xe241c28417150a 0x33646b807705f6 0xfec0bd8a9f05a9))) (q (q (w 0x9441d5803d02da 0x1f7c53b80cd04a6 0xbd417f82fd11c6 0x18c473856300fa) (w 0x237442485b70282 0x7401980811c3e 0x3c2a031c03f0022 0x214c1f48e790682)) (q (w 0x16d40a4884910b2 0xfe01f801d00c6 0x352a031c6c702b1 0x20b203ec03f003a) (w 0x145c29e4081842e 0x19843d78a4501da 0x158c2698603009a 0x3d43f4404d885a)))) (q (q (q (w 0x3361d786a31936 0x2a6c365864b1d85 0x18ec1438b8681eb 0xe2414f80f50e3a) (w 0x1d3437383ff05ba 0x24fc1308ebf0f46 0x251412d83330b92 0x2a140ac88bd127a)) (q (w 0xf2401986c70d82 0x2be45528282838f 0x1c745c3828f0b06 0xd6c4a280f51b02) (w 0x2a6c36386c1150a 0x5041d783850706 0x22f20e3c3c9038e 0xb246c842398926))) (q (q (w 0x85c5e3427d8c72 0x8e41c488310f46 0x10943b186b70b5a 0xcdc3488b870c02) (w 0x19146888bfb08ae 0x24f44a187e9128a 0x1b1c3608a8502b2 0xbf417f82f50792)) (q (w 0x1b1c06689428473 0xbfc17e82390282 0xf2470f81c705ea 0x41434340cd8066) (w 0x16b41fd41058d0a 0x2b641298251038f 0x10942e686971532 0x191419b827d17f6))))) (q (q (q (q (w 0x24f44a187e9128a 0xbf436386c1150a 0xcc1e482f505fe 0x7401f807d019a) (w 0x260475f42398022 0x56435088bd07fe 0x19fc0ea8ad8850b 0x5045de838302fe)) (q (w 0x2a641668508850f 0xa1414383ab0742 0x9f42e485cd127e 0xa1649e864517c6) (w 0xa0c08285cb01b5 0x1b2c418868707ee 0x3abc13e821705a6 0x250c026893f0b9a))) (q (q (w 0x251c4a28563050a 0x56443f8905127a 0x1b1436386c1150a 0x1f42db80cd0472) (w 0x4400e80331c3e 0x9f2026c03f0792 0x1c7407a889d0ba2 0x16d46a5407d8afe)) (q (w 0xfe01f801d009a 0x384a026c6011a21 0x4ac3f540cd807e 0x4ae17f82fd12a2) (w 0x3d43d18c9f1e8d 0x17241de82611d7e 0x96c54383e9129a 0x1b0c4a783e50666)))) (q (q (q (w 0x16d4494812b1e2e 0x22fc2db89171272 0x18646c0412b9146 0x33409588d88473) (w 0x4ae01f801d10aa 0x2c1a142c1711271 0x25340c1842d023a 0x2a1c14c8e51007a)) (q (w 0x24a45f18d110c02 0xbf44a887eb050a 0xa1e48b82f505fe 0x18dc20c849515f5) (w 0x1d341ff42a58eea 0xa9632282a485ab 0xd2c2e4898912a2 0x253416a87a31d7e))) (q (q (w 0xa1c49489171296 0x2822143c5b50b6e 0xabc6ed84950c1e 0x19145698c010eea) (w 0x112a16ac5cd0fa2 0x107c611829b033a 0x1dd41f48ddb07d6 0x17343e8894b14de)) (q (w 0x339c09f818285ef 0x33dc147829b033a 0xbdc325864d18ce 0x1f442db85b51296) (w 0x1b2c03a42f78b9a 0x2e2420c841b0eea 0x1afc4a985cd05ee 0xa1c49c85b70b6a))))))) (q (q (q (q (q (q (w 0xa1445188d9117e 0x2154008812b14b2 0x4ae01f80cd003a 0x24e44a58ca91e09) (w 0x33446c812b0282 0x7600e803f10aa 0x4fc2a084271919 0xa340c1403f823a)) (q (w 0x4ae2fc875b019b 0x233a143c01d1e91 0x742ba42f78d8e 0x129407187e085f7) (w 0xa6c14a8b87093a 0x360407a8763187a 0x1e841de8b390ede 0x17241f48ebf1b52))) (q (q (w 0x23f41f2825b0d22 0x23b445a88f50d7e 0x23bc2db88eb0b6a 0x132c0498b4a81eb) (w 0x4d415085bf096a 0x14f42a0858b0b2a 0x1e82049c77b1432 0x1b841a5858f17ce)) (q (w 0x4d613084d30c06 0x3afc3d0876f0125 0x4d447d82a50b92 0x23d407a88ff19ba) (w 0x23b445a887111e6 0x23ac67588f711de 0x4417d85b50b6e 0xa1c00e889911e2)))) (q (q (q (w 0x4d6509882881eb 0x23bc35f833311f9 0xca61f5882885f7 0x9c4003434b8b46) (w 0x109c64685ff07d2 0x4aa049c76f0126 0xbe4330412b833a 0x4ac2cd42f98d5a)) (q (w 0x1a345c986d08257 0x180451186a70c82 0x1e24522803f0256 0x17342db85b50b7e) (w 0x134c04987c70696 0x173416a87d111f6 0x23fc66e86bf11fa 0x23d4008857505f6))) (q (q (w 0x2264478887111e6 0x23ac2da88ed116a 0xa1c00e88ef0b6e 0x804194403f81ea) (w 0x23fc2b1816b0127 0x8044de8b3881eb 0x284c1f4882919ae 0x23bc45a83e50d22)) (q (w 0x233c47e80f5119e 0x4cc47786c70d7e 0x3d645a884b11e2 0x1dbc50c8c1f1985) (w 0xbe46b8412b89a6 0x1f1c3d087b70bd6 0x134c35f82610256 0x79c52e412b8c06))))) (q (q (q (q (w 0x330c23984770b32 0x196a0f3c7130ede 0x1cb43db82e3159a 0x4ac2b5856f03ce) (w 0xa9447d84d30c06 0x23cc47a825b11fe 0x23dc13088e910e2 0x23f44758627116a)) (q (w 0x335a152c8ef0d7e 0x1a4459c82d587d2 0x79217cc57f07ca 0x307c25840938126) (w 0x17aa17dca190ede 0x2ea430082f50e52 0xbd402643299412 0x1cb43d082e10bd6))) (q (q (w 0x23ec19484c905f6 0x98443888f30256 0x4bc565404d8c4e 0xca404984c90252) (w 0x1c4c3b781e711f6 0x984474887111e6 0x24e2e486c7119e 0x18043018d1111f5)) (q (w 0x1e8417085eb05ea 0x15ac2b780930e5a 0x172417c88ff009a 0x1afc46788fd054a) (w 0x23ac66488ef0d8e 0x23c407a88ed0b66 0x22d447b82611096 0x7444c803f1e92)))) (q (q (q (w 0x19bc18e87e0809b 0xdda049c4c909aa 0x27f424c40f5865e 0x1544212868b0257) (w 0x335c0d08c8d0872 0x233c6028cfd0fa2 0x173447a86c70b72 0xfc7a088fd11de)) (q (w 0x686143804d003a 0x79e0b582010269 0x23f419988ff0ac6 0x4cc47786bf0d8e) (w 0x68445a85b311da 0xfc42588f1050e 0x2aba01fc04d003a 0x186456a404d89fe))) (q (q (w 0xebc1c086b51656 0x23f400e8f408343 0x19fc35a42a5803a 0x1b1c65488ce85f3) (w 0x23d40a082fb91de 0xfc152853b0b72 0x52417d4329803a 0x23d4152832911da)) (q (w 0xb5217dc01d007e 0x1a440d042d58756 0xca610088288343 0x23b41c1811d03cd) (w 0x23bc36388cf0682 0x23fc2b182d503cf 0x233c02883410342 0x23bc4258f2f0d8e)))))) (q (q (q (q (q (w 0xbec2d985b711da 0x14600e803f11e2 0x372c54e83f90231 0x5240348eed02fe) (w 0x1a61d788650afe 0x2d120d0c5a31051 0x160403a42d58402 0x3cbc2e6871d0d22)) (q (w 0xa1c47a8069075e 0x14401f801d0022 0x23ec32880928023 0x16cc0f3406989a6) (w 0xbda049c5b71096 0x24c1d58cd719fa 0x23b42b188ef1d22 0xbec15285cd0b66))) (q (q (w 0x14400888ff050e 0x4600e88f1007e 0xa5400ec2c71bb5 0x1460c681e2807f) (w 0x24e23a818f1775 0x79e141800d034d 0x20c404c82011bc1 0xa1e46b891510a6)) (q (w 0xa9646f8c3d0fbd 0x237c4718daf11cd 0xfcc1f78da885f7 0x2c8c20d844a8697) (w 0xa5414485fd088a 0xfbc1a585790526 0xd4e11385b50816 0x102c20bc3210695)))) (q (q (q (w 0x11cc1db834a88e7 0x168c5128c7288e7 0xa5414485f888ef 0x1f52249c3b70816) (w 0x251a26dc2010416 0x5f227fc96f0d86 0x1b0c49f450d8056 0xf84542451392c6)) (q (w 0x69a2dec0110af3 0x16d40f345cb8506 0x17c61ad8c0683cf 0x18162a9854502fd) (w 0x247a303cc73050d 0x79a308c8d313d6 0x1b1446c41e79b52 0x5041c246a1929e))) (q (q (w 0x6ee00681ba8d6b 0x136e26d8c770fad 0x1b7e46980991091 0x102c19582890709) (w 0x1b861d382270282 0xfd41f78cf90a11 0x9f2378c40b059a 0x14246d486f98bc2)) (q (w 0x1bfe2b189248df7 0x16f4322847304f9 0x3cdc3ef44738022 0xfd41a984928e33) (w 0x22f4510893e86a7 0x22cc51088de8927 0x1c6404684930d8e 0x18e03188d28927))))) (q (q (q (q (w 0x318468283530926 0x76c2da86f11c3e 0x1ea249c40b05ea 0x1c006800b020a) (w 0x320413e85e10d96 0xb34630807b8696 0x1bc600883ef0816 0x20746f0870b1061)) (q (w 0x3552385ccad09b6 0x211c277885b00ae 0x17f43d48dfa89df 0x171c213855b0ac6) (w 0x287c3c482e10966 0x1c6e38889830e56 0x387c38d805109dd 0xb044e644ef995a))) (q (q (w 0x32c16f85c50583 0x1e242b7856b0cbe 0x174c55086f50e56 0x1fa44a387111306) (w 0x378409b89431276 0x282c6a5818d08ee 0xbd4313870b09de 0x32b41fa84db1a0a)) (q (w 0x102c14482950926 0x13be23b88d6826f 0x341409b88271092 0x124c65683f509b6) (w 0x360437f85c6826f 0x260c4918e1f0f12 0x11dc0f186c11bba 0x234c427882d1972)))) (q (q (q (w 0x136c6568295026e 0x124c378832b1a0a 0xcc239840b0b7a 0x253209bc01107ea) (w 0x16d41a98e1f1442 0x1fac04688bf05ea 0xb341f78cf718c2 0xb82195c9170816)) (q (w 0x109c39585fd194a 0x7f40f18a7d0e22 0x2341958855031a 0xa541448d970fd6) (w 0x33dc4a8883318c2 0x4dc48b88bf11b2 0xbd416683f507de 0x4401984730816))) (q (q (w 0xcae1008b62826f 0x24fc38882610f31 0x21221a9c8bd050e 0x32b4363882708ee) (w 0x13241a5860f06a6 0x169c6888ba9053e 0x191413e8409195a 0x8b42de803303f2)) (q (w 0x4409b8227045e 0x340828cca86a7 0xd2c13e85e10d96 0x52204c3ef07e6) (w 0x16e200ac62b0dda 0x11ce0088137044e 0x124e6f08607104d 0x1714596856b0581)))))))) (q (q (q (q (q (q (q (w 0x32c16f865f0ba6 0x1bd43958789128e 0x1f4180818d1542 0x20c420487111306) (w 0x24ec48289150fd2 0x1b1c3608de11286 0x1f668280330c4e 0x353403e84ef104d)) (q (w 0x8b40fc85bd08e6 0x34140198227195a 0x4409b822f06a6 0x6342388bba80fb) (w 0x1f603e862c8197 0xedc2de83f300f5 0x1f6008807d0762 0x18fc3c380cb001d))) (q (q (w 0x1c006800b0ee6 0x36a46c885e11bb6 0x32e64081c919aa 0xf6c2848da91af1) (w 0x441f0807c826f 0x36a46bc855c80fb 0x316c6bc8dda8583 0xf7409b43539b52)) (q (w 0xb341ad86fa826f 0x89c0a0840b0706 0xd2c13e43b1874e 0x1be414144098c8a) (w 0x7f441944739b52 0x4420485bc89df 0x1f41d885b88813 0x11ca2e9c0110b7a)))) (q (q (q (w 0xb342e98da506b6 0x4403e83a70b7a 0xd6c1f980ca8c0f 0x8b411785d31b4a) (w 0x1024303840b03f2 0x16f403e83b1074e 0xf7416040cb8022 0x32c1ef813707b6)) (q (w 0x1b82065c0110b7a 0x4de6518c5f0642 0xec63ea84770fd1 0x102641e84771285) (w 0xa1c6f08d0d0b89 0xb8439687131432 0x35341d884090602 0x34443168cad1a0a))) (q (q (w 0xa3c20581f9045a 0x5241c2825f0512 0x328c1d385bd0b72 0x1f401980cb026e) (w 0x1f600883e10022 0x1ea065c2011685 0x2a1400883f307de 0x11da03dc01107c2)) (q (w 0x22c209bc4e10112 0x1fa44a282878602 0x370c36386c11286 0xfd426d80331a9a) (w 0x281c2db8ca3076e 0x16cc70f801100f6 0x57c0c0430180fa 0x2b64001800903aa))))) (q (q (q (q (w 0x174431d86970576 0x9f414d84b9158a 0x2f8c7288d111752 0x9442db85b30c8a) (w 0xc8454281d584aa 0x1f4008807b076e 0x1c0c24443b18602 0x35a204ce1f0d8e)) (q (w 0x1fa40c6856309c2 0x20c44a18013128e 0xec46a6840911ae 0x136c2d98e1f0602) (w 0x4403d8ca307ea 0x1ba180c07d0b6e 0x1f9a1d8c5b71e16 0xc02204c933026e))) (q (q (w 0x752180c01107c2 0x7561db832107c2 0x281c0ea83e10d41 0x254c260894e83ab) (w 0xa7c4a686bf0d86 0x2a5416f825f04c2 0x1c4439581331272 0x24a42db885516e6)) (q (w 0x7544a889770b66 0x21e441981fd0112 0xc0445f88550fd6 0xcc03e85b707ea) (w 0x1ee008807b1946 0x16dc0eac3e11a99 0xfcc1f781ba8603 0x13061fa8cf90913)))) (q (q (q (w 0x16f6008807b074e 0x20bc4288409124d 0x132423b4409913e 0x1f7c4138ba90112) (w 0x2ea22e9c6c7150a 0x260c54287890ed2 0x251c75b85631bc2 0x136c18085d311ae)) (q (w 0xf8450385b707ea 0xc8401983e11c3e 0x16f4651807d0b66 0xa1c47145d38022) (w 0x1afc36388e50fbe 0x2c9c4d98de0850f 0x250c3f48eb70c0f 0x13a42ad828711ae))) (q (q (w 0xfd41f084db04a6 0x238a143cca3074e 0x1b1c3ef8827026e 0x3adc2b18606826f) (w 0x235c4a189470fd2 0xf842db84db026e 0xfd46518301050e 0x4403d85bd0b6e)) (q (w 0x1024019807d0ba6 0x16f465184db0ba6 0xfd403e85b70b66 0xf84295407b8022) (w 0x4603d80111272 0x1ee40b821d11f5 0x1f635f86c711c9 0x4de10682071009)))))) (q (q (q (q (q (w 0xa1e40686c71005 0x1f446b86c11289 0x83410e87fa80fb 0x203435f88188603) (w 0x16f65b68b7e8813 0x5ae092856502d5 0x212c402813711da 0x16cc16b801111de)) (q (w 0x346d485ca8ba7 0x2c00388808b97 0x1b1c49f4607801a 0x360442246a191be) (w 0x2102370c26f0c26 0x1222376c947168a 0x180c35046f19816 0x180450489a31286))) (q (q (w 0x170c28b85a91856 0x132403e8a850d82 0x26543c48427089a 0x260c2ea80d7178a) (w 0x235c195818d0e1e 0x5ac482893b1062 0xa1a2eac2870dda 0x10ec70f85d5024a)) (q (w 0x1bb636188148bab 0xf842ea46f9901a 0xf4416c865c8bab 0xcbc2e486410bd6) (w 0x3b6c34286d10c02 0x2a843488d81141a 0x1f427d873f15ee 0x2f14386870f0e22)))) (q (q (q (w 0x235c4a1818d0656 0x44143816b1062 0x20320c6c5b305ae 0x6346f781250d8e) (w 0x16cc16b80110d42 0x13a4370855b1c3e 0x33e41f083ef0912 0xfd42ea83a91bc6)) (q (w 0x75416b80110b66 0x81c10087f8831b 0x1fec108881c85b3 0xfd40c682d985b2) (w 0x6362e982d70022 0xcae40485711249 0x22021e8c89111a5 0x1c1a987b50d86))) (q (q (w 0xe941f9800d0016 0xf422e9ccf9073e 0x154c34245d587c2 0x183c1c288450b9e) (w 0x19c45d486cb051e 0x134c4ee83210cde 0x1e242e185c70992 0x175404c84931306)) (q (w 0x174c24483ef07c2 0x2052249c5b919f2 0x19bc5d48f290ae2 0x1324269898f0642) (w 0x342404c86c308ee 0x12242498d070656 0x33e416b80110ba6 0xa3c6c0807c8927))))) (q (q (q (q (w 0x1224274854d070a 0x124c1d483e107de 0xb640ea85b919f2 0x181a244c2d70022) (w 0x15c44734493927a 0x1fdc2b887d28ba7 0x170c2e2832b09aa 0x12261fa84888bab)) (q (w 0x233a303c3f919ad 0x279c47e811d162e 0x1e4c4e486bf03ca 0x13242698aec8df7) (w 0x171c37d88ee8dff 0xa6447f85710dfe 0x20141d682910516 0x1bee16b8011026e))) (q (q (w 0x23ac37d83610c0d 0x634244884b1992 0x23bc4f38a128c0f 0x1b0c2d546fb9392) (w 0x186c47c84250a2a 0xc8c37f8ba914ee 0x135426788fb0fc2 0x170c26484cb09a6)) (q (w 0x23a447a88eb0b8e 0x44425813711e6 0x23fc38e8f2e899f 0x1e4c267855b0ae2) (w 0xfe41fb8cd70df6 0x332440281bd0c0e 0x634244884b026e 0x23ba267c2d70022)))) (q (q (q (w 0x4dc034860788ee 0x23ba034c2d70022 0x1b1447c461b98e6 0xf9447d8035119e) (w 0x171c2e184d30b3a 0x20a430d89830f12 0x446648137099e 0x122442588eb05ae)) (q (w 0xe8c5a0461b831a 0x156c2b888ff0df7 0x63424488050c36 0x14a30dc2d70022) (w 0x1f8419186ff0536 0x132426984d511f6 0x1a430d8cd70c0e 0x4dc26788290466))) (q (q (w 0x122442588eb1992 0x14e16b8011031a 0x3440886bd1995 0xfcc034c50903ce) (w 0xfbc0c6c3f519f2 0x122676b87e883cf 0x1bc470f82a50d8e 0xa92267ca7307c2)) (q (w 0x16dc2da85c101b6 0x24fc21385fc8b83 0x1b1c3f48c3d0a82 0xa544228e1f0b82) (w 0x7b40a7840b0512 0x95412984cf023a 0x79c1f083a507ea 0x1e245228a730b6a))))))) (q (q (q (q (q (q (w 0x8a6114877683db 0x7b60f383a503da 0x133e2db81db00c5 0x171c26a8d8d1a3d) (w 0xfd426781ed0baa 0x79c1d2822907c2 0x7b616b80110b6e 0x24bc2d1808700d5)) (q (w 0x24ac46a8b1d0fce 0x202c417887b1206 0x1ac36382a480d7 0x1ae53982d70022) (w 0x29cc0358489124d 0x1e4c3c4870900c6 0x378c3708d050b8e 0xfd4140825303da))) (q (q (w 0x79c1d2822907c2 0x18e0ed85b50b6e 0x18c2ad84e90875 0x79c12983a507c2) (w 0x18e16b80110b6a 0x379c3fc821b0fa9 0x1ff4108877280d7 0xe7c1fa8cf907e6)) (q (w 0x130403182d70022 0xfd4114806a810f 0x440318087074a 0xfa417b406385ae) (w 0x335c1f282f6810f 0x14c03188ef010e 0x2c5c5df8e1a810f 0x1b1c5228ef3119e)))) (q (q (q (w 0x171c4d687890d1a 0x1b1c50941e791da 0x1bfc0f382111052 0xa44145829911fe) (w 0x16dc4758389075a 0x44402856511de 0x16d403188ed05ae 0x1162043c08700a6)) (q (w 0x23e46dc818919be 0x16d436386c3119e 0x23bc7798bbd11de 0x14e0298063010e) (w 0x263a031c5d31005 0x170c2e2832b09a6 0x82c10d87fa810f 0x1f5c10387d283cf))) (q (q (w 0x2343f441e783ce 0xa0c53641ed922a 0x14bc30e8586854b 0x364217bcd810e3a) (w 0x9458b439f8c8a 0x5340a982448913 0x133e2ef85f68983 0x17063c484d51a1d)) (q (w 0x36b22e9c2b90c7d 0x1a122eac00b000e 0xfcc14146078a92 0x1b7c0d189148c37) (w 0x1af60f281e10132 0x181e34886070e39 0x1b8646986c71229 0x2cf447146f189a6))))) (q (q (q (q (w 0x1c0e68688d68dff 0x1c2e413818f11ad 0x11ce595833908e5 0x235a386c10f02f5) (w 0x20c238dc8e10d86 0x17e2394cb6316ae 0x1cbe137872d852a 0x24ca39fc4c91799)) (q (w 0x23523abc8170aca 0x1123aec8030aca 0x11606c80df08ce 0x2bd2233c2d712f1) (w 0xfac03b475f86d6 0x4e6110813880ef 0x2aea2dec6130b79 0x35f454c477384a6))) (q (q (w 0xe4e2f183928eef 0x3af2274c3ad09d1 0x82470a47878412 0x24e0fe80928f1f) (w 0x39ea0fec25309d1 0x80423b44e99afa 0x13de20d84f688ef 0x52e0a7814b0481)) (q (w 0x1e564a18d3f128d 0x1e663f485a30fa9 0x1f2165c2cb1bb5 0x1b045f2479b87c2) (w 0x1ebe3638d088f53 0x23623dbc3fd00a5 0xf6c6ce47bd8d82 0x1ef44a947cd87ba)))) (q (q (q (w 0x1f5675a89028f7b 0x1fb649885691029 0x362a3fec26714d1 0x158c46c481984ea) (w 0x395c021481f91aa 0x1fac27788548087 0x7ec41944db89b6 0xe941878d3089df)) (q (w 0x20de3018108906b 0x2caa41cc9ed10b9 0x1edc31648459786 0x34ec17648578066) (w 0x24cc2b1895090cb 0x207c473486b92e6 0x2246187840a90e3 0x376a44bc20b164d))) (q (q (w 0xd0c6e348a38552 0x22be0508e38914f 0x212a458c39b175d 0x8ca180c1370602) (w 0x230e07080dd00e6 0x37607081d101b9 0x74666d821f1a29 0x231e467821d1005)) (q (w 0x232e1a08b0d162d 0x235619f8b0d0fb5 0x3c3c1338d030351 0xf641f283e900b6) (w 0x2af2472c3410566 0x6d2479c3d9053e 0x1c9c20148fd87d6 0x21bc36388808e4f)))))) (q (q (q (q (q (w 0x43c115817a90df 0xca6194884a9237 0x249c41785a31a71 0x142e2858688923f) (w 0x257e15a833f07b1 0x178c3ed82671bb5 0x258e5a48b6901fe 0x20720d0c1a111dd)) (q (w 0xca44b3c217041a 0x21cc10687548653 0x25de106857492db 0x1eb24bcc12d11cd) (w 0x10924c0c1b10366 0x99c17648939126 0x19240ae498d8626 0x1174230818082bb))) (q (q (w 0x118667588ea88bb 0x192608081030d15 0x1f4a25dc4bb0905 0x35324cbc21f043a) (w 0x8543f0497792ee 0x23d20d2c1a51052 0x13242cc859041a 0x22c43fd404d8a0e)) (q (w 0xa44451450790be 0x142a451c2f105e6 0x143c345450b8d2e 0xf1a4d8c343133b) (w 0x90c03083870282 0x186127824b047e 0x90e2ef85e10cd5 0x26f64ed82ff145d)))) (q (q (q (w 0xbb2267c4cf0f85 0x1d7c74147c385ea 0x272e13089f88ebf 0x6460c881950da5) (w 0x22b446489cb12c9 0x22b61598c54832b 0x22d24e5cac11169 0x212c66488f71bee)) (q (w 0x203c1018854939b 0x83447741e783ce 0x1fa410f88ee8407 0x80e101885293c3) (w 0x279642981ff1061 0x20a440281fb1095 0x279e10287f883f7 0x31fa4f4cc9111dd))) (q (q (w 0x48c4c349eb872a 0x17746bb49879c1a 0x2342e085c493db 0x8643f545c189aa) (w 0x9024cbc997101e 0x24e24f8c0a70686 0x289443349fd8406 0xc742494a1389aa)) (q (w 0x12743e5431d8646 0x12742518afa8f97 0x1407e8f529437 0x22ae30c88aa9443) (w 0x159a511c50f068d 0x385c584456781fa 0x1a1c1d98a22944b 0xece59786b70d0a))))) (q (q (q (q (w 0x288e1dc8b0b1a4d 0x2fb24f3c1ff13cd 0xc3c6934a2f8712 0x24542698942949b) (w 0x22461db889094a7 0x8b41f683f11b52 0x20cc0ff885494cb 0x1a2a194c32911e2)) (q (w 0x2a1253ecc8701fa 0xb247024a8d8792 0x376413a88191b52 0x206600881110292) (w 0x17da54bca3b03c1 0x17742ef8a910aa2 0x2a7618c8bfa9533 0x5f6087813d02f9))) (q (q (w 0x16c255dc64517f5 0x2e4c2e684a3180a 0x2b2e20c8bfc9587 0x2b3642784d310bd) (w 0x57418c8e8b0eed 0x3945584ad18c8a 0x6fc1cb80970122 0x272438484011bc2)) (q (w 0x1e4c18283030e9a 0x134c69c8d6106aa 0x1c640088ad11286 0x29d45b88a13101a) (w 0x251c477883110a6 0x241449d887f122a 0x16d41e4859d0d8e 0x10ac4a143059586)))) (q (q (q (w 0x1e3455086c7122a 0xa0c1ae8181010e 0x338c300846d0aa6 0x268c5a68687051e) (w 0x190432686c9182e 0x2e4c2e68bf50872 0x27b42d684250b3a 0x2a3470983050b5e)) (q (w 0x3424189801086bb 0xfdc1fc8b250926 0x17621cbcabb05ea 0x78c2458c410f56) (w 0x17ac21782db1986 0x19043ba85c90bd2 0x25fc55083030856 0x1e3467d89c914e6))) (q (q (w 0x34e430187930f12 0x24fc42983971286 0x21fc48a894711de 0x10941ae86c7120a) (w 0xc142d785ad13da 0x189c2ce8e130b6a 0x85c4184303951a 0xbfc1ff435d91de)) (q (w 0x122e3228a9c872f 0xc0c2da89771c25 0x159c50643038792 0x1b8c66245678aa6) (w 0x2c040e645ad93b6 0xd847398aa5092e 0x2b2c5618a250c8a 0x1a4459c8e170e3a))))))))) (q (q (q (q (q (q (q (q (w 0x1b266088d38839b 0x1b1c48a88ef1286 0x1eae38e83891c26 0x3bb43d583011c25) (w 0x2fa430b83f9134e 0x16d42b38a8d039a 0x1c7470b86b31672 0xf242ce83030d22)) (q (w 0x159e78984928607 0x142c1f78a21068d 0x286c30bc5b10a4e 0xc0c1e48a8d1586) (w 0x39ca3d5cacb19f2 0x328c32083ef07e6 0x48c550880d0856 0x34e41aa87e90f1a))) (q (q (w 0x8042698a751426 0x214c45e893f0c06 0x251c49c88311286 0x2b0c67c86c7122a) (w 0x1eac2ce85b5151a 0x397c44547ab8606 0xc0c1fa87aa9117 0x173c41a834a8f57)) (q (w 0xc5c3e585b1148e 0xcc3db8284934f 0x1edc49c49a7934e 0xa3c69980330d8e) (w 0xc941a58d11074a 0x2bec2d8877509ee 0x269c5618a1b0c8a 0xe0a4d3cacb19f2)))) (q (q (q (w 0xe9c0888dd90c36 0xe7455841118292 0x26ac04882c50732 0x378432d811f0242) (w 0x4444e48aa1050e 0xd543c9878d19f6 0x34e453a86030066 0x24fc3db820109a6)) (q (w 0x24e4418894310a6 0x24ec43f8915128e 0x2a3456186c7120a 0xf242ce8cf9134e) (w 0xfd43d585b50606 0xd2c1d943998606 0xc0c1cc86911672 0x20447543038792))) (q (q (w 0x2b2c5618a1a8103 0xe7636189588733 0x26ac49f8d5d1509 0x24e41828a8c874f) (w 0xc162da83290d8e 0xe9a1d9cc2f0809 0xbd4274894309a6 0xe6c3c9874d080a)) (q (w 0x24e4101880d0b86 0x1b1c48a894711de 0xc142d78be90afa 0x15142da8a910f3a) (w 0xc0c2ad83c90b3a 0x30842d78398860b 0x24fc24389ce874f 0x21fc49d8ac30b62))))) (q (q (q (q (w 0x26543c68aa10c4e 0x245426985bf0f16 0x250c1fa89390b3a 0x24f44a38a8d074e) (w 0x14b42ad83050d8e 0x134c03d43058606 0x1ee2e185bf0102 0xbd42d8849d09d1)) (q (w 0x156c4188211164a 0x203429689390b3a 0x23bc18183050afe 0x22f474c83fa8103) (w 0xe241c78aa51b06 0x1ec3c9874d17da 0x156c1e488ef0102 0x1b1c49c857f101a))) (q (q (w 0x2b0c29685b1092e 0xc0c182859d151a 0x10bc0c881be80f7 0x1d9438b874f021a) (w 0xb142ec87a50f4e 0x2a84300842b19f6 0x1e346c0870914e6 0xa041dc87930f12)) (q (w 0x250c24984d31a72 0x1ec50383f307de 0x2034418893f0422 0x24ec43f89151272) (w 0x16c424386c7120a 0x15fc296859d1586 0x2a343138303060a 0x16bc4f68be880f7)))) (q (q (q (w 0xc142bd8a8d00f6 0x83c40e407b8606 0x2060fd89e70ff6 0x213a0c8c18f16dd) (w 0x29c20fdc82d18e6 0x11d42e0430384c2 0x10be26a8758860b 0x1f822bdc2771891)) (q (w 0xc1647588f9060a 0x2c5a2e0c9f50f9d 0x375a32dc27902a6 0x6b4122474f985e) (w 0x9bc2a98b168eb3 0x9ac70047659c36 0x110413b85fe8f57 0x8745e589b6934f))) (q (q (w 0x23ac49088b91012 0x6bc3ac49cf922e 0x374413783808eb3 0x28ac18249e78682) (w 0xf9c00543058b8a 0x205c0918ee693db 0x34e2546c8c910be 0x82c2174a919432)) (q (w 0x2a761598240885f 0x2ac6251849714d5 0x386a56ac3911629 0x232256dc5270a66) (w 0x3752571c96504c2 0x149c2998bdf1672 0x1e4c1c78e248a67 0x156c2bf85c31006)))))) (q (q (q (q (q (w 0x236441382170b3a 0x2bd636488e295db 0x234c46e859d0732 0x1ec46c8827042e) (w 0x14b451087609603 0x2c042d885270a16 0xe445428acb1586 0x1ec47388b3119e)) (q (w 0x1f7c24580108ec3 0x17142e184d500c6 0xbd4202874b1432 0x2bd4245c8d91576) (w 0x2fa42da8849041a 0x167446783910ec2 0x22cc54288d311ba 0x1d8603d88d911ce))) (q (q (w 0x185a510c6df08ed 0x2b2c46e8399074e 0x1ec54287611586 0x25fc36d8e7e8c2f) (w 0x24404b82db0252 0x11dc1aa8cfb0f12 0x238c26986031a72 0x21240c782010c2e)) (q (w 0x209c56188df0b6a 0x235c43686750b3a 0x2a1431388d111a6 0x1ec46c88e71166) (w 0x82c2cc8a1286ab 0xfd41aa442f885e 0x1b945d443558ec2 0x100416686178e96)))) (q (q (q (w 0x28941c4836107f6 0x209c57682170e3a 0x1a4446c859d1596 0xd8438e46e5919e) (w 0xfe43148b371b52 0x237437285af17d2 0xccc12d86911166 0x65c08681be8dcb)) (q (w 0x1e943d386d30e2e 0x17ac16285d904c6 0x36043008cfb0212 0x25fc03682810772) (w 0x1e241a582110e12 0x16fc40184870f26 0x28942ad857f0c52 0x23742ce8acb104e))) (q (q (w 0x234446d88d710da 0x134c46f85c90d22 0xfd446c8a0711c6 0xd5412d83330dca) (w 0x234c4598a850c4e 0xe7449e410d80f6 0xb1651d8ee6832f 0xb521aac6fd0e8d)) (q (w 0x2024195839d8246 0x25c09486dc8b7f 0x31cc0f0815b0122 0x260c0c7856b0ade) (w 0x221c4ab885d129e 0xbd420286c30e86 0x127425187cb1762 0x185204bc391090e))))) (q (q (q (q (w 0xa842e2812f0252 0x260c50c81e118e6 0x10040c787430e96 0x221c4ab885d129e) (w 0x25c2d885150d86 0xe442ce8f3b0b6a 0xca47a284ff1d5a 0x1fa204bcf430b6a)) (q (w 0x17141a684d5063a 0x1eec4ca8a190a36 0x10143a987470e96 0xbd4300856f0ad6) (w 0x128c3e5866b1762 0x24142ce8487093a 0x1744fa415b9276 0x44220831d0543))) (q (q (w 0x135468485590fd2 0x17142e1825f023a 0x221450c89f906e6 0xe4449c87430e96) (w 0x100419d832f128e 0x16c4293850b0a5a 0x23bc49c839102b6 0xca47a18097128e)) (q (w 0x43433a859d0b6a 0x1b0c364896a812f 0x3d1427f839102e2 0xe44364415b8652) (w 0x251c47789431272 0x16d47a1815b0652 0xf3c2ce809702b7 0x20ec10b88f8812f)))) (q (q (q (w 0x2b2c44941718d86 0x30142d8849d032e 0x16740ad80970b9e 0x180c56a4097879e) (w 0x48c162415b8e8e 0xb161308ad4832f 0x276c4a689890e8e 0x22ba1a6c3911e62)) (q (w 0x29ac27b84830632 0x7ea28ac64515f6 0xbb404282f51326 0x27e20fdc2b513a2) (w 0x180c0fd825f0f3e 0x172419785151242 0x2ac42d88a470a16 0x247442785bf0022))) (q (q (w 0x249441686ef1172 0x16d45658917122a 0x17c06c41fb99f2 0x8cc14d848300b2) (w 0xf4c0088d110c76 0x142c28a8f210582 0x16c427b83e507d2 0x2b2c322839915f6)) (q (w 0x156202cccf90b6a 0x97c08e89d10f7e 0x1d0c44289f906e6 0xb021ccc3910802) (w 0x1fdc77182ef0622 0x63c23b8a13010a 0x25cc431895509a6 0xcec1cc89471082))))))) (q (q (q (q (q (q (w 0x149c285852d065e 0x167415a8ab10b62 0x205a160c5b51596 0x254442f898f073a) (w 0x25521ccc943107a 0x2b041cc834d1e62 0x167416080330022 0xbd444a42c18b6a)) (q (w 0x11dc67d80850132 0x232442384d30c06 0x233441288bf118a 0x7ec02c82c1117a) (w 0x2b0c086859d0b6a 0x16d419441fb812e 0x22620fdc1fb0583 0xbd4042809915ae))) (q (q (w 0x180c2698cfb08ee 0x16d402c884b11f6 0x20a447588ef0b3a 0xb0447888ff11ee) (w 0x25c561810d03f6 0x4341f0810d07d6 0x125c251863680b3 0x22a204bcc050b62)) (q (w 0x24c42a41fb8522 0x20cc4a789510fd6 0x14b429940939272 0x2c9418288ee8583) (w 0x1ae233806b1a0a 0xa0c30c8d571b01 0xc1628285cf14da 0x273c071806b0125)))) (q (q (q (w 0x36042ad8af1052e 0xcc34886131672 0x36a4152406b8466 0x173c3d5806a854b) (w 0x2ce42a2854b0d0a 0x1274252855d060a 0x16c436783e507d2 0x16d4348859d0582)) (q (w 0x2ce42b0406b99f2 0x1ac2bf8eed0583 0x1a4408685b519f2 0x1514506406b80b2) (w 0x15741e98b39060b 0xf941f484970c76 0x16d434885b10d9e 0x14b45ef82c0869b))) (q (q (w 0x17742da834d0a4e 0x1a44086806b04b6 0xfac08683e100b2 0x1b345b44059821a) (w 0xd842ae406b8b9e 0x932086c30d1b92 0x157471a83c7114e 0x183c086801107ca)) (q (w 0x1f2c449866b0cb6 0x12742da8adb0682 0x13044da410d8946 0x9d44728b170aae) (w 0x1b343b242c18b6a 0xd045dc434d9c6a 0xe640a681b48733 0xb041f2834d0b82))))) (q (q (q (q (w 0x33e42da865b1032 0x16c4086806b1596 0x2a1456d8cf91596 0x1ae54283eb00b2) (w 0x2b442648a210065 0x212446e864515f6 0xb6c678410d904e 0x180c23b878919f6)) (q (w 0x43447184d31a72 0x172446f8a130fbe 0x25c5658ac3031e 0x235c035859d104e) (w 0x212410688e711a6 0x1ec46788d90b6a 0x18c3008108821b 0x20644d1864111c6))) (q (q (w 0x16421c8b9317ea 0xb0603d88d911a6 0x5246d286830ab1 0x1dd41c4839b1006) (w 0x191424583a717f2 0x234c46e80590b3a 0x16d4424820d11ce 0x3b9216dc07b11b2)) (q (w 0x97c1c382f10686 0x1dd426085c90bd6 0x10ac01986411402 0x25fc55082f505fe) (w 0x1e243c68cfb0fbe 0x238c69c8603085e 0x2fa416088df05b6 0x2124106810d0b5e)))) (q (q (q (w 0x239c46785b511b2 0x167446e88d711a6 0x436035805900f6 0x232a160c9851c0d) (w 0x15742608b1704da 0x2ac431d83e50572 0x2b0c2d884a3092e 0xfa456d8cf9012e)) (q (w 0x4341f585b500b2 0x3594699406b80d6 0x191418b87c51afe 0xbd412f8d32821b) (w 0x26ac33085eb0712 0x43447184d30c06 0x25c56185c911be 0x2a843c4897f11a6))) (q (q (w 0x81c03185c30f1a 0x14c01981111006 0x212446e83fd11ce 0x1b0c47088d90b6a) (w 0x1ec02c806b11ae 0xf8403583f50b3a 0x2294640406b80d6 0xfe45f48629166e)) (q (w 0x43646e86910b5e 0x28043ce84c10399 0x1ac02c83191752 0x11ca088c645012e) (w 0x11dc2648bb71ba2 0x275408880330dbe 0x209c46b88dd0c8a 0x43456188d9012e)))))) (q (q (q (q (q (w 0x16d4424805900d6 0x2e3c1fd409780f6 0x289457c8545154a 0x63c50987df012e) (w 0x2b2c561884912ce 0x43441385b511b2 0x235c46988cf150a 0x16403d859d11ba)) (q (w 0xe0a04bc06b0d22 0xfa46e8871d0a92 0x1a440c983411c36 0x130450085ce821b) (w 0x361441a830f0c0e 0xfbc1f980331902 0x18a446c84a30f6e 0x25c1d48a07165e))) (q (q (w 0x1ac348810d11ba 0x90202cc07b00b2 0x1ae1c38cb7029a 0x36ac03dc3610705) (w 0x33bc1c240979d52 0xca086c09704ce 0x28d43d141119146 0x2ecc3af88468327)) (q (w 0xb6e0178db6839b 0x150a1a6c6931671 0x2dd43be43999482 0xe9e013827e873b) (w 0xea61768c6505dd 0x119e0f08b571bd9 0x792239c08b03c9 0x97c54a448b8112)))) (q (q (q (w 0x76603981d8893b 0xefa251c69d15e5 0x193c22b44a586c6 0x132c2d085c488af) (w 0x146e53d8cc28a2b 0x14ce04489df03c9 0xd564ed835502c9 0x3a400d804f0db9)) (q (w 0x3b9c0f182e105be 0xb8604c8983134a 0x2d4a2a4c65118dd 0x1c22b0c505059e) (w 0x30ea038c74d0dce 0x264375456b8366 0xe3c200456f85fe 0xd5c26c8b7c8b5f))) (q (q (w 0x171c2e186090a3e 0x265450c86ad0d56 0x276c1aa87470e96 0x1ccc19a43558736) (w 0x19046da44d98d1e 0x12ee24a84ba8a3f 0x2f942dfce510ba1 0x13ac1f283e90eea)) (q (w 0x25c43228ba909da 0xbd417e82ff0fea 0x20fa276c07d1e06 0x15c42e145c187d6) (w 0x181e1f4807c8bb3 0x2742304c3e500f9 0x291429f461584e6 0x196e27d8e1a8c53))))) (q (q (q (q (w 0x1a3e19f80fb07b1 0xacc5728ae70015 0x196e346865a8d27 0xeb41c146c98a7e) (w 0x14e02988f08d9b 0x2732369c3a10705 0x140c65346df8246 0x264088450389f6)) (q (w 0x17f44a64111810a 0x19c2372c427085a 0x2dea384c619197a 0x1d8c0e24717884e) (w 0x68c0c781348e67 0x1a7c1b086b6826b 0xb3416880e28ebf 0x387c1f2887c8ec3))) (q (q (w 0x2c0038d988ecb 0x376a3d2cc750f3f 0x1adc1b08b390592 0xef41da8dda8f4f) (w 0x186414886708f6f 0x49c1ce853e8f77 0x49c45a439d84c2 0x30bc4e547bf900a)) (q (w 0x12c453d88668f97 0x2dfc4cc825c9033 0x72241ac61914f2 0x2bcc34f88351d8a) (w 0x193c39a81b8907b 0x36a4006800b000e 0x20f456285610a0a 0x128c41a85e30d3e)))) (q (q (q (w 0x1a7c71b41b995e6 0x1ae435986510f76 0x128e53c8a090cd6 0x2b4c3da8a6d1be9) (w 0x2c00382831bb6 0x18641218da9001a 0x128e3af85490946 0x141666b83e90ae9)) (q (w 0x28642e28a870c59 0x27bc28284010e96 0x141625184eb0992 0x1da2b0ca870f79) (w 0x157234fc3f90f52 0xfec20182f51afa 0x181c27589ef19ae 0x17143c9874d0d3e))) (q (q (w 0x1c7427589ef0992 0x14141c4871d0ac2 0x100447845058946 0x344453c8f028ac3) (w 0x1a7430c86bb0522 0x128c2828255158a 0x1ca423388d68a0b 0x14163af850488cf)) (q (w 0x261a198c5e30661 0x23c445f880f10f2 0x158420081a08c0f 0xcc433186d08ac3) (w 0xcc625185050b3a 0x128e3a684010ae9 0x1dd2282c5b70661 0x18f2331c637092a)))))))) (q (q (q (q (q (q (w 0x1d2c50c85c307a2 0xfa42ce89170802 0x2024416820f0da2 0x1adc1c483af07f2) (w 0x22ac37d81c90ca2 0x234c65f80d287a3 0x1a442e889230d82 0x22ac37d81c907a2)) (q (w 0x34e0dc850511d6 0x1b820e4c25b1e7d 0xf461b08da907d2 0x7242e889990e3a) (w 0x34e0dc850501a6 0x1a1c12d83410dc1 0x81451b41b98d22 0x6e479f41c98246))) (q (q (w 0xa641e845059e86 0x14142e8871d14f2 0x3cfc2e681b887a3 0x7820dcc3d11e86) (w 0xf460ff808f0db2 0x34ca282c205130d 0x1a761d6863d84ce 0x1a7e5c5845b0bed)) (q (w 0x14fa360c6ef11d5 0x17e236cc569024a 0x1bbe6c58e3d1492 0xbc237dc2ad1dc1) (w 0x8145a343098612 0x1cd61028bc68e53 0x1ea61a08dc50311 0x1eee1b3835b0d11)))) (q (q (q (w 0x19ba3dec64114d5 0x1714494483589d6 0x844494483d8992 0x224e41783b71016) (w 0x387a44ace6f11d9 0xf7c449489987b6 0x226443e831f0816 0x224e0fc8e1f07ba)) (q (w 0xf8c3494895912a 0x7dc09c813f142a 0x214400881ab0156 0x24a410e820d1016) (w 0x387c4768895105e 0x6ae0fc892d1126 0x87c47682150bd9 0x6ae0d589290fce))) (q (q (w 0x7de01d8145142d 0x19c210ac0ad0b71 0x19642e345ed8c1e 0x1d0c3c486ad080a) (w 0x19663878983132a 0x20ba449c3611b29 0x1da244ac5a307d6 0x1d9453c87090ab6)) (q (w 0x1d960d583e90d22 0x21f2222c0290889 0x161a44cc3db07ba 0x129435c48a58022) (w 0xccc21944a58d66 0x276c04c8c3e8d67 0xf8447648a785fe 0x1e4c3a689db1153))))) (q (q (q (q (w 0x4421d84d30b8e 0x6ac2db89131252 0x7341aa48ab913e 0x24a4008843b1016) (w 0x227c49b89031256 0x22ac1f088ed0356 0xd5670f86b30cea 0xd541ca80111015)) (q (w 0xd5635989371176 0x1ace135872d18d9 0xd5415a8cfd10fa 0x387c21985cd0be2) (w 0x97c3e18d3e86ab 0x1d1c3a48ad51542 0x23b452786030802 0x190412d83e1126e))) (q (q (w 0x22ec0d582b50c72 0x1cb61aa892f1c3e 0x293c3018e5917ad 0xc1c47681ab126e) (w 0x1cb421947c391da 0xbbc1d382ec8e5b 0x387a455c2cd074f 0xb3443e48e187ca)) (q (w 0xa546c087c2929f 0x1f9c4a78cef061e 0xad449788e11c5e 0x387c1aa872d0b9e) (w 0x56e0ad84008f87 0x360c4768a4f126e 0x195c45d81ab07c2 0xbb4145825f125e)))) (q (q (q (w 0x173c15a87c3074e 0x1cb61aa8e1f0e5a 0x22a43e1c2ff0391 0x387c42880111016) (w 0x3cc2470c89f1176 0x22560d5838f112a 0x225447682291131 0x44046880b0fce)) (q (w 0x16dc48989271252 0x98470f88e1113e 0x387a114c89f1176 0x91c19a489587c2) (w 0x26944428e2d06e2 0x91e17f89db0e86 0x91a19ac7630e39 0x29c2123c7250e62))) (q (q (w 0x9840d588ed05fe 0xf84398c89f1176 0x922114c2291c3e 0x8a444cc92f06aa) (w 0x238627085c48453 0x23841f58e8d105d 0x286470f87e71252 0x8a41c489db0e96)) (q (w 0x26a470c1ab113e 0x437983eb123e 0xdc4025801701d6 0x98439882dd06ea) (w 0x22ec481887b1132 0x22144d282ff07fa 0x276c3a58a190e86 0x6ac44f82290712)))))) (q (q (q (w 0x387c0ed88e1018e 0x1b0c12340019252 0x4a449383cb0d7e 0x21ec130873106ea) (w 0x387c1e488bb1206 0x276c3a1888507fa 0x6ac44f82290712 0x1afc1aa8934802f)) (q (w 0x44288017125e 0x670f88a9124e 0x24d200bc4d30b8d 0x671480010e5a) (w 0x1112025caa7098d 0x17b417885fb08b6 0x266a04dc60f04d6 0x19bc33582f50c02))) (w 0x3ae74685c4818f 0x1c22114cab30e8d 0x123cb390f3a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,117659958911062),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1425561),(9,963870381855465495),(10,17678366104435189346673272208154565777410110947572537050144782),(11,12987016787981637378080),(14,1026919682966642856),(25,1425454),(26,132506923532469),(31,1049464069583937707),(32,1085494517682217105),(33,8892123369431062618246),(34,435805674616520401644369838214),(37,72543408422209337580191886),(38,19109680895795185690677187267669344262),(40,10551803340134145040398),(41,105565397712943),(43,1094503917570736158),(44,133605495595214),(46,96768768655499),(48,74960485190077466081837190),(49,9150422813660022513722),(50,73450951463264431780536494),(52,1026919682631073951),(53,64986515114354248252702858),(54,85837127803393394184757267),(55,13892272158),(56,1072111387911702669827462397966),(58,1099011914909532372),(59,11275575354),(60,1876154),(61,100617462104214),(62,1982650),(64,864778000343957537),(67,871584749913088801011032358944),(73,72544182964758759248494671),(75,8412557571358731862166),(77,596756922740528242234702028969),(78,1582191371073917348503010435743750),(88,5866722219609308217422),(96,927837191354318991),(97,963870386419859607),(99,596758433233301089616807788576),(100,1040432130579177622),(101,29319808829440772280672285),(102,65288783422209257534333078),(104,1589801458478759958),(105,9187564045424666345550),(107,29319698112917294823981078),(109,601709892007956818701038461062),(110,7674638254518985408648),(117,106393367769447363286138909),(118,562165413741641321675455296180960576946210),(119,289712426013869455805281026054),(122,1396214294466838550),(130,9003105606937009897652),(132,34156139369260888915304480),(133,123615100178952994481725446),(134,68915671624572380950904982),(136,564557182022306435738145906703),(138,125356876300442),(149,73450914529229594131062918),(150,16643981371),(152,230284353321311817703318831118),(154,864741160529420315),(155,864774697848676383),(156,716158662683549838),(161,12618036865563303231567),(165,824252750724522122),(172,6040436766),(173,4928925149332817701202931799605280),(174,9150670557278186627245),(180,26296202859679909463449626),(181,3579078225696647274521),(182,65288746528717261354746001),(183,9187573052074903404713),(184,8633941003392942563361),(185,1085497268139008167),(188,1103507265045233832),(190,65289927079803932852248712),(196,73450139590326567721648266),(198,106114953052319),(200,10551947467966604615705),(201,1616822506151526422),(202,6288141257870824840332470433357874),(203,195611453197918226425913270297),(204,711654509138894875),(206,127008761127081),(208,864776896872423488),(210,864776900026572833),(211,1094498968627724434),(212,1094477526137757862),(213,14362001441),(219,102265185861787),(220,136903694860366),(221,8412544060560386654376),(226,1121528812863299737),(227,8154420252865851719852),(228,2398324453952576544793),(230,963870386419859479),(232,58034896418080613427060769),(234,12953305118),(236,66496823744058005491163275),(239,1085496716705530001),(243,86871620321313),(246,927820694115704847),(251,6752269527285920596103),(253,9187573055373639557289),(254,1121515066954801321),(257,864777996384026657),(266,963866538129105039),(276,1445783581611687992),(284,1121529914052772009),(286,194621209395299),(287,91819019944070),(288,94018043199622),(289,16175112400),(290,124804368777350),(291,9187577559522888884393),(292,16242098262),(293,92918531571846),(294,95117554827398),(295,99515601338502),(301,1121529913650462902),(302,16242262243),(306,10847144912192706764806),(317,819750800968704134),(318,1062978719843827886),(319,1035927981128999046),(321,1026919683100868776),(322,1917024),(323,12483493912),(334,7416487435123968778406),(336,73449143430113391803678854),(337,8966158054153451397289),(338,9187573048773214306472),(339,10994736881380184383498),(341,8892118868581690892434),(349,837765199746654346),(350,1053937981860438154),(351,8744810635517526139046),(352,1292595219824762912),(354,1042418959786412277015595376687),(357,1067478468093370536),(362,3579078226246335963158),(364,711654513232846881),(365,109413756493959),(368,8377647825138995449960361045000223),(379,75264598406561664846864536),(380,9187573050975391776947),(381,931005871798895159290219675704),(384,864778000075071521),(385,31132238179530654429216782),(386,1121529912442413234),(388,8412584591307429953678),(397,7121262966551994310710),(398,1085466478122246234),(403,1121529912375025817),(404,105563720744993),(405,9150512885652569923662),(408,9187564034978701901982),(409,1121529913650503862),(410,9187573048774825017497),(411,1085496716571312273),(419,837769598330101906),(420,1089971177462849682),(421,15235293352),(422,1121529912375287977),(425,8670897555134318182538),(430,864776896872398881),(453,113643491624268673533354039),(454,842270998598623371),(457,9039999101135031689382),(459,1441214007528063023),(460,1292580927314640918),(462,255042247670922653255986438169),(463,8892389113697733558444),(467,8486322025807343861928),(468,8597218666330316988586),(472,16242040862),(473,96723215973969593341706272),(481,1116998273120780440),(482,34155991763780352531103776),(487,15704965174),(488,529526884168629542562048714466003387629583),(516,16241590296),(523,132506386440369),(532,3579060206902842753046),(533,13577312604388730871887),(535,3579082731498452017169),(536,8966176081197418266670),(537,15705227350),(538,83571004612695),(541,136353804386393),(548,1035947225669755014),(549,534854176828936409132123234440),(555,1121528813870227632),(556,8966176068551893532811),(558,7416487435122425118868),(559,117657945710681),(560,8486466157489234174016),(562,136903225057464),(563,10552375365456609140758),(569,10551893412126692392977),(571,3579078221848289452046),(572,12175328519691929477130),(573,72846451628431127596040337),(580,8965959893569615552647),(581,10551749296938616537105),(584,33618463044437783661710049189722194465779211157514),(585,98967590600794),(588,129207784546474),(590,50474424068028620913950734),(593,1950164204250398752),(594,75264192533143952200892568),(598,1040455772629557383),(605,114912589373578),(608,1022435325195247754),(615,9150666051479267909830),(616,134704335896755),(620,35365286459710967164330002),(621,86871888756769),(623,1585388578895831128),(625,1044962121035997319),(626,55617266144289887205113992),(628,1085489020795486384),(630,1089933786348920879),(631,702614320642777113),(634,131955422773392),(635,117112015798416),(638,1349335297463611990350640413746811213680492578),(639,16644915320),(641,9002812801486598889555),(642,292764214429433881),(643,39880044870635198900265773264640671774),(644,8670996634326120333471),(645,133605092925618),(646,65288156192370657376403591),(649,15705358438),(650,12986944727088460570656),(653,10588940058398791647246),(655,129204025663563),(661,12483035227),(663,133605831155925),(665,14508844018487257410486289),(666,116560246309013),(675,4949509608749678336012163389587478),(676,16174940333),(686,68915671611059932532818076),(687,122408203798455938494070850),(688,11806780984070716719136),(691,128654941454504),(693,1058448728715944075),(695,34155069282436736744677402),(698,12886425664),(700,1917121),(701,1040428282691068039),(702,1026940026482163865),(712,34155733486838174628315168),(717,8560329705972183711912),(723,8892389102701946159248),(725,247616118703174372530829410332),(726,34231515393912578560979619022712987680),(727,1441187618577711129),(733,134156593627341),(734,1121523315976626345),(735,8929309628393470689449),(736,133053457252380),(741,8966144558197707735208),(743,15705358563),(744,16242229475),(745,1058470170803527819),(746,1026919682631073959),(748,12987052816778924392473),(749,206716307021912),(758,1085494517749383337),(760,16309305525),(761,16617317571321613030285861654378921990),(770,7933050312382290796692),(771,58035154658990141858906143),(772,1982645),(774,1085494517279621265),(776,747786513489713412628992614414),(778,8670811988390866698375),(779,97025189413160195239673888),(781,1026926829993615528),(783,1117024664621465768),(784,1080992019110232232),(785,1117020816129196200),(786,1117024664621220008),(788,1860035030454779926),(789,123314123386407213708361757),(790,1523808),(793,130305752514731),(798,828762948562706601),(801,11437373169657520209951),(804,133605830647955),(810,1099010266179010764),(812,710614156725252678529719926816),(813,1094477526070108243),(817,1062978719844016334),(819,26599578080272879938953242),(827,222109201236019),(839,842273747041968275),(841,8412557569709665534091),(845,1085497266461565104),(846,1121496924341788841),(847,8560329705974331482318),(848,15436562534),(857,1040455770481967273),(858,828762947891486873),(862,708163969013848060646545154070),(864,9150512907648506642489),(868,846824436014648203379881992214),(870,1121496924475957398),(873,824258249557745814),(874,29319661219450040407744537),(875,14499438098204019736582),(876,12618117929806504124441),(877,14942159955973048975366),(878,15089733908562725388294),(879,2564866122406528203164744232391660862410317849),(880,13825949774),(881,3023169),(882,8560036900521772703815),(883,3547439),(884,157784281120800),(885,2398292919958622126094),(886,128653061742616),(887,614090803558139187331616596134),(888,927843785403801681),(890,3481873),(891,124807120519336),(892,15704719384),(893,1058442131310518414),(894,3449113),(895,16107651184),(896,3547417),(897,102265051127866),(898,2398328948755641090070),(899,3416349),(901,837755296490446875),(902,55616491367525793297227912),(905,3514655),(906,100949475365906288218857546),(907,60147306544628731920924694),(908,12483428368),(909,15704997946),(910,136905506881720),(911,3186983),(915,2398292928205697630240),(916,10551929459065653248025),(917,3481903),(919,1040455771018895529),(921,9187564041575570153625),(922,1950094376537677849),(923,3449143),(926,3547447),(927,1932159145617326112),(928,80273610948675),(934,3547457),(935,614073271218444040752331014158),(936,4464634540573453647904),(937,14942313105852063088706),(938,711649014735487006),(939,8855401009271242760281),(940,1022419930287661190),(941,8560329705974532849870),(942,7896044216647773003834),(943,16711876789),(944,936843840987472008),(945,1121521666105114777),(946,7140024748076088025791356428099670),(948,1585381974309797920),(950,1121528264047395029),(951,3514703),(953,6678473543791827665040),(954,1062978719843991756),(955,9150670557827942449320),(957,3514711),(959,2434136767347830231678982132613144),(960,28110882973792946496987150),(961,1121502421899804825),(962,62871706699349633019265160),(963,292759816382890001),(967,2398328957001978265617),(968,4464634531777360429081),(970,111230326070529735120338992),(972,702640713217318928),(973,1982657),(974,125359158403281),(975,8412526041763293757582),(978,72846451628415734097707150),(979,1121530462936432811),(980,73450139590326567721721994),(981,1121523314097250473),(982,1116972981198831736),(983,1116976276981882939),(984,53199119357155448965939336),(985,38219483354810329236405962346682769440),(986,1053922586415644778),(987,9187505471138766872729),(989,16309174453),(990,1058456975657263213),(991,7084369463005371957271),(993,34154552728566677006180377),(994,1117025214175502509),(997,1116998272919207993),(998,1116998823010697336),(999,8633918497494601515146),(1000,133605830910133),(1002,188030850195478),(1004,238048629882912),(1005,842273746773524627),(1014,8634040080387332194393),(1022,8670811988390934077609),(1023,36574286156395326617550880),(1032,1053941280395296874),(1036,198094285300860488051325018126),(1039,963872582959571002),(1040,4169450593402942259232),(1041,9187573053173408563387),(1050,1085497266461343889),(1051,299615645646426783814875996192),(1052,747786512751789650465547075598),(1054,12987471713116921446432),(1057,2312358120432819174024336059219974),(1058,8486331036855090684078),(1067,106115355828398),(1068,1031429878388105249),(1074,8633913992795529773222),(1075,10551893412126692425745),(1077,1117024663345430617),(1079,102264380407942),(1080,1117010367815032890),(1081,864771402066083904),(1082,65289927187896921448718471),(1083,68915671624570731414888598),(1084,85768349671451),(1086,963869287847886934),(1088,80273610948698),(1089,80273610948704),(1090,3383607),(1092,1896081970556502072),(1093,1072180897788982561040507330582),(1095,86441553801710807428620317),(1096,869290946692645017),(1097,16712007861),(1098,14362878038),(1099,12987016787981636984849),(1102,1121523315305160857),(1105,68915671633582329186009230),(1106,977398781112287406),(1107,279798327561762288056119066655),(1109,8486322025257453830312),(1110,69520134529876093897367686),(1111,1058442681200550027),(1112,299615645461891771488432029721),(1121,4219216619733198953004432920502408),(1123,7084387477404552478753),(1125,73450729886136376067539078),(1130,69520134534379144305860742),(1138,601707774764319385980985639051),(1145,463043377573595008880301309966),(1150,842260002139947146),(1164,15704752156),(1165,55616380669045303061651592),(1199,8670811988390866796691),(1201,4929185139109147290962479818301587),(1206,58034269170230913495998497),(1211,864793393640513569),(1212,16644522104),(1213,12322934001327489499206),(1214,1121523315305275561),(1215,3383655),(1216,9150427321111833264248),(1217,3383583),(1218,2629919),(1220,1117019159009239136),(1221,4464580488031405129753),(1222,1085468127255675049),(1224,2941215),(1226,3449209),(1227,83572547919905),(1230,1094498968694833299),(1231,299616552525258935523852427281),(1232,1117012018828288152),(1233,1094503917638443206),(1234,3383599),(1235,1040455773166362759),(1236,36574286124867380446691360),(1237,299615645461932312132019552281),(1238,36574286124865180886564896),(1239,12986944725439260139551),(1240,1094498968694874259),(1241,2892063),(1242,74962256293719262832951494),(1243,96718234826095207838384153),(1244,3088743),(1245,101167352135815),(1246,34154552733070276633559054),(1247,3481959),(1248,824256599686439062),(1249,100617260703894),(1250,132506922590289),(1251,1026937277300465809),(1252,3547423),(1255,4868288394207741119363356211920943),(1256,1058448728514674830),(1257,11142297321521979711530),(1259,828762948495417479),(1260,8966203116540420317386),(1261,11806425149669892284448),(1262,1080949679992873053),(1264,864770299802632225),(1265,133053122240658),(1266,711654509071835169),(1267,616567590331079147607972741289),(1268,864774697849143329),(1269,571996609764109550677863374870),(1270,8412557569709195894923),(1271,105563720646689),(1272,601694174053664785226502627466),(1273,1020099166546597742856454406176),(1274,1094477525801844870),(1275,932354531118497878),(1277,3023207),(1278,105563720204321),(1279,36574175493949131160223792),(1280,1062978716488294539),(1281,226503757856800),(1282,10551974489564368805902),(1283,16712081601),(1284,132506923630800),(1285,1121523864993988761),(1286,136905506832562),(1287,2398292919958622093326),(1288,1058472916629209118),(1292,3514721),(1293,74962293182703810289180872),(1294,3579082725450198679584),(1295,3481935),(1297,1121515067424448672),(1299,10536878138),(1300,707150362641645626),(1301,194068164771872),(1302,716150961873731630),(1303,1441253592094220313),(1304,36574286156372784414244886),(1305,4464634531777360625696),(1306,1950088878576943126),(1307,19647073926779507122053142),(1308,1544765462205054998),(1310,1876188),(1311,3449175),(1313,1085494518957400233),(1314,3383639),(1316,128104850071694),(1317,1292563332980850710),(1318,1121502421832769696),(1319,9150548936445525671993),(1320,1040432131183337622),(1321,1080977166776877137),(1322,2892119),(1323,9187573042176412975271),(1324,1116998272918749241),(1325,932341891634380959),(1326,14315123807345938333762),(1327,2914878323463230324753),(1328,133606032556210),(1329,16309330098),(1330,1022423230030520473),(1331,842260551895662682),(1332,1058448728581857446),(1333,1062978718233223343),(1334,136905506963634),(1335,1094504467595583658),(1336,2398292928205429145614),(1337,3383631),(1338,85765866643483),(1339,132504909906065),(1340,136905507012824),(1342,8966135548799832473751),(1343,1085494517078286505),(1344,2941271),(1345,111225344855148633803726895),(1346,1917114),(1348,1044962120432017583),(1349,19647110820264355939139598),(1350,5801363412875189371982506428325920),(1351,121510263619771),(1352,15827815375333176762400),(1353,842269899086766219),(1355,16926990787607296603275286),(1356,133606166798551),(1357,16711983288),(1358,842269349062525062),(1359,132505715417264),(1360,3481969),(1361,12618090910408166268998),(1362,15772237997),(1364,6494024117452704669832),(1365,7084382987553988771984),(1366,1035927975893524519),(1367,2028448957264014187361744988487686),(1368,1058467422225785007),(1370,6899798441129872670736),(1371,13872496542762679066649),(1372,455616342022563348727372857480),(1374,2398292928205697581070),(1375,8633913992245169733770),(1378,1085492868750647503),(1379,13872496542762075086873),(1380,13208332681418425950255),(1381,14832705692),(1382,8855364983771751915550),(1383,129207784038539),(1385,132506923581610),(1387,1058448728581857422),(1388,134156593750236),(1390,7084261359569871495198),(1391,279794095952431733781381193750),(1392,2398328961401299927062),(1393,8855473083357954695207),(1394,11745468558),(1395,96218677321870),(1396,8006792252681929171110),(1397,108207753244613107694452806),(1399,1080959577744744497),(1400,8855301948225745174700),(1403,3449191),(1404,1026942225639629000),(1405,74962293209726508034818248),(1406,864793395117564060),(1407,1116998273120706712),(1409,13872496542762007986201),(1410,102815746965555),(1411,31435871654542306642878486),(1415,8486326530506415587462),(1416,106115020226720),(1417,132506721845329),(1419,1094477526070509718),(1420,1094477526070542490),(1421,15839469781),(1424,8486186851289478258712),(1426,3579082729848245190688),(1427,12987016787981636993041),(1428,1585386372356341792),(1429,8486331036855090659496),(1430,12987052816778052313120),(1432,133605831123122),(1433,24181431311140196295327758),(1434,12986944727638752886809),(1435,1121530462063894697),(1436,136905573990569),(1438,16107044923),(1440,136903694680245),(1444,1094498968359362743),(1446,1099011915513651410),(1447,16926990841650492131688462),(1448,136905506963666),(1450,29319698144468883111936022),(1454,1067482319605629128),(1455,29319698112917294823981070),(1459,16926990841650492131713038),(1460,1099011914909311159),(1461,13208413754460270772294),(1464,544988887400325145),(1465,10551929453568162258970),(1467,824256049930616982),(1468,29319698112943136233275424),(1470,289712427268365160154757873716),(1471,1121523315976634537),(1472,1040455771153162409),(1473,1121523315976364201),(1474,1121529913046130869),(1475,136905507045596),(1476,73450914556265487358607560),(1480,29319845718421472788291606),(1482,1022417731398590602),(1483,931005870027791519697861410912),(1485,116009685147786),(1486,86744597007952393015926831),(1488,871610736541923756916582121486),(1489,15680241428789941633041),(1490,824246153117778006),(1491,68613440138143526198296711),(1492,132506923434160),(1494,1445722007819452472),(1495,299615645461891771489036132384),(1496,596758433233301074223644999712),(1498,134156727500883),(1499,1085496716772614289),(1502,1094475876803010707),(1507,238048629948448),(1511,12618009843415447429145),(1512,792729753094414482),(1513,1085496717980844236),(1514,188570606698528),(1515,34155991687204313848217632),(1516,1062978719844114637),(1517,3579082729848245190685),(1518,6899901992032109551670),(1520,128655075008566),(1521,1117025214511390934),(1522,1089970077414260850),(1524,125359158263965),(1525,58337459990945389100597392),(1527,1062978718233125003),(1528,1085494518957662409),(1529,70730536080009972552138919),(1535,1085497817626738888),(1536,1094504467595583690),(1538,133605831139541),(1539,133605830860978),(1540,133605830877365),(1542,454634856302932895936409607748017654521874),(1544,194068164837408),(1547,127008761258150),(1549,10551929453568162258958),(1552,1085496718115152076),(1553,136354006221005),(1554,86441553801713007995387935),(1555,1094477525197996179),(1558,819690869933482013),(1559,1116992773347090489),(1560,6715299456500600873014),(1562,1058448728716075162),(1564,819684821210210321),(1571,102816485294234),(1573,1044962120431952041),(1574,1094503917571219669),(1575,3894678253593903689401101198688392),(1576,1085463729074946190),(1577,119311374639250),(1578,8486322025257252274310),(1579,1085463728604979342),(1580,1044962122311000233),(1581,1058470171071824010),(1583,869291496448450713),(1585,12483739702),(1588,1121529913046163637),(1589,869295894964723857),(1590,1040428282691272873),(1592,869296444452053046),(1593,10551947455322220896270),(1598,1661885444017373222),(1599,571996609764109550677930729494),(1602,98416425255046),(1603,8966135548799832473746),(1604,1040432681274695830),(1605,788210208669253766),(1607,9003038049643661779112),(1611,69823804979450584575099014),(1614,279794095952418218034696757270),(1616,127008760782983),(1617,106114214731921),(1622,927828394320977935),(1624,1035927976296177703),(1625,34155733468823776722681870),(1626,12617969311018801094687),(1627,968374537145409671),(1629,160949132097932079029763121166),(1631,1085496717980688557),(1635,1121528809910419486),(1636,7600923336362504347663),(1638,8412584591307564245127),(1639,68915892971992665942253714),(1641,8412526042313250930856),(1642,810742502202261534),(1643,864790096045736000),(1644,824256600088977543),(1648,102816283992218),(1649,1116998273120755879),(1650,69823103782471361639809159),(1651,8523413693231168536710),(1652,1094503917571063974),(1654,1094503917638443174),(1655,101716571013289),(1657,121510397894802),(1658,16376365229),(1660,1876124),(1662,129207784399021),(1663,129207784300717),(1665,833262149740863630),(1666,1080977169931051089),(1668,1116976276981891161),(1669,36574175471427282584936465),(1670,837755298839748666),(1672,132506923630768),(1673,827014676003959742973000204302),(1675,128106460790951),(1676,136904567341208),(1678,435806883542358030672054009992),(1680,8670987641421523443850),(1681,1058470170803527855),(1682,1058448729185837225),(1684,1040455770549117063),(1685,792729753027223687),(1686,788223404620783751),(1687,96768768532615),(1689,828762948562706598),(1691,1067480117562171565),(1692,12987016787981905813536),(1694,1085469777194246313),(1695,13577348635934797389872),(1696,111225640025577860217970735),(1698,3579064711051689197600),(1699,16241639454),(1702,12483543070),(1704,15704768542),(1705,132507057242142),(1708,102814940921886),(1709,1085492868750647441),(1710,1094503917571219657),(1713,9187573052624927580329),(1716,119311374590104),(1717,1121496924677357718),(1719,96768768458791),(1721,114912791191690),(1722,101167352160406),(1725,15772459214),(1726,16175112368),(1728,136905507012792),(1729,9187573055373639614631),(1731,1094475325906346131),(1732,7084252339176946802713),(1733,9150666051479267508390),(1735,1099011914909589718),(1736,8707921672960638042284),(1737,1094504467058622643),(1739,927820695659610193),(1742,1116991675178483832),(1745,711654513434615946),(1747,8892389116999019921579),(1748,124806650757288),(1749,8412557571359201657000),(1751,13872496542763753201720),(1752,1085463728873529489),(1753,8670811983992216232071),(1756,1094477526137757831),(1758,8634121186418619629703),(1759,101167351849095),(1760,7674777890850203615367),(1764,1040432681274720431),(1765,69823878640316744065187990),(1767,1022418831984132266),(1768,1121521114201645228),(1769,1094498966815826101),(1772,824254950418882710),(1773,1026919682631098536),(1774,14429143118),(1776,10552240204141474078734),(1781,75264635327079107953885337),(1784,69518842685763405895426071),(1789,9150620988537844391975),(1791,12322780866295170981919),(1793,11437373169657520111647),(1795,1441214007527989280),(1797,134702188167317),(1799,968367938397724810),(1800,927794302950825999),(1801,786491),(1803,16711983320),(1805,1099011913835569335),(1806,1116988926331912283),(1807,14362820694),(1809,792729753027199111),(1811,1441218407722131481),(1813,73449143430113391803678865),(1816,74962256293718159898493070),(1821,932341891634380939),(1823,932345739992227975),(1825,8892294512816187367510),(1826,129206509478058),(1827,1085496716705767594),(1828,96768768655375),(1829,579425760714622238660811366566),(1830,963885233048445062),(1832,1085496718316142761),(1833,8523413689380864647334),(1834,1693488165703065656),(1838,7674773372950952099918),(1840,1292586423731814425),(1841,1855518784295788569),(1842,9150404794861318774800),(1846,3579078221850571309085),(1848,299615645461932311582263738393),(1849,8707921674059747000488),(1850,117658415185998),(1858,73450914551752541345202310),(1864,1094503917570941109),(1866,70126220910809327057813656),(1869,1085497264984948905),(1870,86441553765684210439553055),(1872,1441218405574565920),(1876,68915671624575129729958038),(1879,34155733468823776118824992),(1881,75264229273503114548084790),(1882,188022327369750),(1883,648567827518971919),(1885,932341341543014539),(1887,108202661326189092844003375),(1888,9187573052623585460403),(1890,136905372786861),(1891,932341341542989959),(1894,1049431081818857606),(1896,125356876300427),(1897,1116946039942357079),(1900,3210026233041166532633),(1901,9187577548526832779416),(1905,842269349196734606),(1907,10551893420373096783894),(1908,824254950418817166),(1909,824254950418858126),(1910,136903694655641),(1914,1026923531458732200),(1915,9187573042176144588972),(1916,1121529913046384852),(1918,1445717610041507888),(1921,1982698),(1926,133056746504362),(1937,1062978718568767627),(1943,16241918016),(1944,279803768724178326555694850080),(1949,1916995),(1951,16242032718),(1953,15705161806),(1956,15705047104),(1958,132506923171921),(1959,455617246982524230922429259790),(1963,16108044400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076578 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe244948c110ec9 0x23b40d586191b02 0x794097810a86ab 0x2b6421943cb83c6) (w 0x111600089330867 0x1674367883d0cdd 0x10043a58a19088a 0x9240d58355149e)) (q (w 0xf94721889511da 0xd5600089331c3e 0x293c33682290801 0x1a3434886cb126e) (w 0xf9443e8e4306aa 0x449981ab1c3e 0x8a644a88ed0492 0xbf42e28ab70029))) (q (q (w 0x1f9c494808d165a 0x265437a8a191226 0x13245628d5b14e6 0x1d0c3a387490e96) (w 0x1b2c200882f018e 0x6ac481892b07d6 0x24dc527868d125a 0x24cc45d86910d2e)) (q (w 0x23b470f82490002 0xa04114889f112a 0x445b8880a802b 0x24cc219859d1252) (w 0xd5644a88ed0002 0x24dc30c87651251 0x10043a58a1906aa 0x92444a88ed0356)))) (q (q (q (w 0x6ae70f80011266 0x6ac1c48239149d 0x4499887d002a 0xf9411488950492) (w 0x356c33940019c3e 0x387c1f48000802b 0x19b454f8bfe8003 0x29e434482910a4a)) (q (w 0x6ae34886191b02 0x171a114c08b1031 0x140460642398aca 0x2914076853d082a) (w 0x1e2436386c514e6 0x29aa076c42d0b8e 0x173462d42498c8a 0x2e6c2e78b4886ab))) (q (q (w 0xacc15a81a904ea 0x10ce4f288ee882b 0x2a8c2a0801310a5 0x239c1c888ce888b) (w 0x23fc0ff88408a03 0x250c0d188e283ff 0x4de09b88f08347 0x17ee12886510eed)) (q (w 0x31b2049c093122d 0x308406946738626 0x13e623184f881a7 0x248c2b185b31269) (w 0x2ec2362c97509a6 0x1b8c54146f38c8a 0x11fc15b863e8dc7 0x2a5c1e68ae08deb))))) (q (q (q (q (w 0x18aa384c123071e 0x1e12227c4b3089e 0x1b8c7034495892a 0x2ea414a8a088dc7) (w 0x1cc603180168e5b 0x1d965f286bf0925 0x32ea3c2c3e11e5d 0x11c43de4819871e)) (q (w 0xa244e847bd8cbe 0x1b1241ec2b505de 0x170c59486cb0d76 0x34443c4863912e2) (w 0x31b414789830ba2 0x168c23b8c7319de 0xfac1f4883f0aba 0x254c4a2895d05da))) (q (q (w 0x76c03e8f03056a 0x138423b85c08d77 0xc4c18889710fea 0x1f44a9894517ca) (w 0x83403e86bb07d2 0x11de03e83e512a6 0x20f430483e90f3d 0x3c0c4ae8477010a)) (q (w 0x168c2c8447780fa 0x31b441f897105ea 0x87c2e883eb0ce6 0x2ec3fa8f3f1a42) (w 0x251441e80ab015e 0x1f478182b512a6 0x1f41f487648b23 0x21842c886bb87ca)))) (q (q (q (w 0x20fa23bc07d08ee 0x1cb426483eb1cda 0x3c0c03e83e917ca 0xcc2768953128a) (w 0x13b4515459188ee 0x3cfa362c4770066 0x25c44a984d30762 0x1b142e286090b22)) (q (w 0xfac41f85a3042e 0x16464a9894500fa 0xcc2d184ed1439 0x1644106894508ee) (w 0x394557460992a6 0x23c04a848f0a3a 0x31cc0f081c1037e 0x1d1422889830e0e))) (q (q (w 0x8342018b250e86 0x2234304818f0b46 0x13b44a2895b121e 0x254c2c884770066) (w 0x1f43c2807d0b82 0x6fe2b889a881cb 0xc340e0c3e50ec9 0x20c2228c07d0626)) (q (w 0x24e410b847787d6 0x123e03e80e50d7e 0x1e12276c21308ed 0x3482247c07d091e) (w 0x2b40508c6d0ba2 0x147641e82b50622 0x18fc56784c31a41 0x20f415a8c6d0ba2)))))) (q (q (q (q (q (w 0x3c0c1f283e90eca 0x37ac3ca459180fa 0x170631c86410d96 0x24f42e8893f0932) (w 0x16cc0094609856a 0x283c08e8c890d8b 0x20f404280bb1a8e 0x100c3a48aa10c12)) (q (w 0xa5424783e11e5e 0x33bc2c882f508a2 0xad41f283e90eca 0x1f478180e50d7e) (w 0x135c3de84b08c13 0x2a843048f3f0f7b 0x250c3a1874914e6 0x164417a84510806))) (q (q (w 0x20f4042851d0fd2 0x3cbc1f283e90eca 0x39435f848f07c2 0x1f2228c07d1e06) (w 0xc1c4a1448f8d76 0x3cbc28e8d110fd2 0xbb41f0848f051e 0xad407286bf05ea)) (q (w 0x120a2c8c07d1e06 0x18fc56788530176 0x22f42e881c90932 0xbb43fe8c6d04be) (w 0x102415a80e50d7e 0x3c0c41e859108a2 0x29cc3de460980fa 0x1aee3a48aa10e86)))) (q (q (q (w 0x20640c3895f1179 0x2e46a3888103c6 0xb5c79f8a2d0166 0x86441e80850b22) (w 0x1f4781851d0fd2 0x114420480e50d7e 0x16443a186bb1306 0x14743f4883d010a)) (q (w 0xc4c4a1807d1e06 0x100c07286bf0c12 0x1afc28e87e90432 0x102403e8f0301ca) (w 0x1e14247859108a2 0xde413d445180fa 0x2d9a1bcc0270516 0x1b145a7451d840a))) (q (q (w 0x351c06289fd117a 0x1afc3cd808508a2 0x27a449c459181ca 0x249a35dc0110c13) (w 0x102409386c58b6a 0x4407286bf117a 0x10143a1888506e6 0x3cbc17f88bd0d76)) (q (w 0x250c2c880330f36 0x123c14882991a22 0x39435f8f0308a2 0xd641a480050012) (w 0x2f5a1a4c32f0712 0x135c49f87858c06 0x1fa479f85fd0432 0x1afc05280b70052))))) (q (q (q (q (w 0x1e6c79782ff01ca 0x197a052c4510066 0x1c426b86410f72 0x17c35d87e90c76) (w 0x18405882b9013e 0xcc78182ff014a 0x1e6c797808508a2 0x39435f894700fa)) (q (w 0x296688894280c3 0xa641d5840900c2 0x3c0c24783ad0522 0xde41c480e50d7e) (w 0xdec03e833f08a2 0xb0c6a040618692 0x1c8c3928265054e 0x78c16f804f0db6))) (q (q (w 0x48408f8983134a 0x1c454587430f72 0x250c17f89db137a 0xa4414c89471a22) (w 0x24143138281075a 0x8141b5838910fe 0x3c0c204848f00e3 0xcc07286bf0792)) (q (w 0x1e6c797808508a2 0x351c1a4837b00fa 0xeac247406180c2 0x250a030c34900c2) (w 0x17c31d86451e9e 0xfac4f28dbf1102 0xcc07286bf1e06 0x1e6c797808508a2)))) (q (q (q (w 0x351c030807d067e 0x1d2210cc07d07a6 0x191420189431746 0x18ec27682fd0c82) (w 0x2c404f805f0fd2 0x1afc781807d1102 0x3cbc228803301ca 0xf4c10c8dbf0f36)) (q (w 0x27e030807d067e 0xe3c28e40b193c6 0x604067817e8433 0x251c1c88590819f) (w 0x31472280cf0ec6 0x2407e80f7017a 0x86420480b1000a 0x114449e8f031a8e))) (q (q (w 0xcbc3cd8f2f010a 0x1afc04f88bd00c2 0x3b64362406181ca 0xcbc79780110812) (w 0x1e6c35d809f117a 0x18407286bf08a2 0x27e008840880c3 0x18603e83d300c1)) (q (w 0x1e6c07286bf13f9 0x2f626684788163 0x260c0f1818711e5 0x2c4062ce070e86) (w 0x1144019807d05fe 0x1843cd8f2f010a 0x17c25d42a79a8e 0x2af417a8e508587))))))) (q (q (q (q (q (q (w 0x18ec31b829f0ba2 0xcc247872d0586 0x1e6c797808508a2 0x250c16fcf030c8a) (w 0x2c407286bf054e 0xa9e16081e28163 0x42062c2ff0189 0x147c32f42c188a2)) (q (w 0x2dc79f84d70962 0x2ad41eb8a731542 0x23cc3a1874914ce 0xb7c4a182ff1c0e) (w 0x18405882c10c12 0x1f4042879b1e5e 0xcc07286bf1e06 0x1cb44a1406188a2))) (q (q (w 0x1afc0ed81588163 0x197c4a140b781ca 0x11c431d86410c8a 0x39435f8f030962) (w 0xd26269893885bf 0xb7c264872d1286 0x1d245398aa1016e 0xf5c78184030e86)) (q (w 0x123c1f08f2f0c12 0x2de03e80e50d7e 0xbfc4a185bf15a5 0x12e46b9437985ea) (w 0x3c0c322872d0c76 0x109c0f4803086f7 0x120c2578039092a 0x11c42db8f3f03da)))) (q (q (q (w 0x18432f86410c76 0x2a843a18a73016e 0x100c1bd89430e92 0x3c0c228803306f2) (w 0xf5c1f08f2f0c12 0x1afc533848f04e2 0x3cfa01cc07d01ca 0x39435f85b70692)) (q (w 0xf5c1bd89430072 0x39435f807d091e 0x18fc1d884828073 0xe42e88f0d0c96) (w 0x3c0c03e83d703b6 0x249a01cc4510022 0x16d449c84d30472 0x100c3a58a1902b2))) (q (q (w 0x2de0ed86bf05fe 0x17443f4831d1ca1 0x1bc0ac866314be 0x114401980e50d7e) (w 0x1f41f08f2f07ca 0x3c0c247872d0c8a 0x102430480b71286 0xe41ec829f0022)) (q (w 0x39435f8f030ad6 0x3cbc0ed84510066 0x2c201cc07d07c2 0x15942e384c909a6) (w 0x5642da8939124e 0x1824201874b1432 0xf4c1bc81db0812 0x1f41f08f2f0072))))) (q (q (q (q (w 0x1afc2288033091e 0x11440088f0301ca 0x19ec5228bce8073 0x1be4db8adf0e86) (w 0x3cfa058c12315bd 0x2242fe84b1096e 0x1fa426485d108e2 0xc743968ad30c76)) (q (w 0x39435f8f030c8a 0xe46a384510066 0x37fa05bc289052a 0x2dc2138943017a) (w 0x13c49f82df0bfa 0x78c3b38261053e 0x2641708a71157a 0x21fc4828f030c4e))) (q (q (w 0x22f46a384510066 0x123c144829507ca 0x2a843a18a731306 0xfac4f284030e92) (w 0xe407286bf00fa 0x13e3cd8f2f05ea 0xddc3ca8a0b0025 0x18e420486790c82)) (q (w 0x7242f7829f15a6 0x179413089d30ba2 0x22f46a384510066 0x269424782950522) (w 0x2a843a1897f110a 0xfac4f284030e92 0xe407286bf00fa 0x3c0c3cd8f2f05ea)))) (q (q (q (w 0xe4444e8946816f 0x19ec76c86430812 0x4cc22285430ab6 0x2dc49f89f7087a) (w 0x123c45e8d47084e 0x100c3a18a45110a 0x1afc03e83eb13ca 0x3cbc17a803901ca)) (q (w 0x2de0278f3f0f36 0x10247228ad30b81 0x9844e981c9053e 0x2dc2fe85d1127e) (w 0x2694550804f1e7e 0xa2420187430e92 0x123c4f28291052a 0x3c0c03e82f507d6))) (q (q (w 0x351c2288033127a 0x22f43cd8f2f0072 0xdd2027c0e50d7e 0x351c04f8123071e) (w 0x9843cd8f2f0072 0x1afc45e84510066 0x48c04f40b781ca 0x22f401c8d4708a2)) (q (w 0x122a04fc0e50d7e 0x77c79f40bd8412 0x8143e18ee71286 0x2f43f482c10812) (w 0x2dc39d8713013e 0x3cbc01c8d471e06 0xcc130804f0f36 0x39435f88bd08a2)))))) (q (q (q (q (q (w 0x180430180a4813f 0x297408583d0814b 0x18ac1e585a9012a 0xfac22a89831062) (w 0x24ec4ed8bd70e86 0x146417f887f120a 0x251c44e81c0816f 0x2dc1c783910812)) (q (w 0x1144019807d07d2 0xe41018f2f1a8e 0x156c07286bf0f36 0x2f63a68e06816f) (w 0x24fc05b85c50f26 0x80c22880331e5e 0x39435f879b0072 0x249c009806e816f))) (q (q (w 0x134c0088ddd0812 0x3cbc6a384510066 0x1e6c01c8203117a 0x3512037c0e50d7e) (w 0xe4101806f016e 0xcc3cd8f2f05fe 0x1afc45e809f08a2 0x39435f893901ca)) (q (w 0x250c728848e80df 0x3c0c04f893f00de 0x13e02780e50d7e 0xa9a037c3e90925) (w 0x2641f588310316 0x1d9c2488938813f 0x1e4c3b8809f0dba 0x48448287d90f72)))) (q (q (q (w 0xbfc04c8a0f023e 0xcc3cd8f2f040a 0x351c03e887f08a2 0x1afc16084090072) (w 0x12f4461409f81ca 0xa5c14c85fd1d6e 0x372c137829100e2 0x174c32685d1012e)) (q (w 0xf2415c847f0c76 0xcc07286bf127a 0x1f4027806108a2 0xe46a382c10812) (w 0x2de781879b1e5e 0x1f6c14b8ce51101 0x24f4128826f1b96 0xcfc13688808217))) (q (q (w 0x47e1d686cd070a 0x47c6d58d6b1d51 0xd84754411f927a 0x22c449f810b1b96) (w 0x81449e811f128e 0x24e4493856507d2 0x18407286bf1bba 0xb04204807d009e)) (q (w 0x1e6c79780391a8e 0x3cfc05b84510066 0x2f43be4061813e 0x123426e804d0a7e) (w 0x159408e8b350b8e 0x21fc482893b1456 0x1afc102893905fe 0x249c5078095011e))))) (q (q (q (q (w 0x27c0308ddd023a 0xcc07286bf05fe 0xb04204820508a2 0x1e6c79780391a8e) (w 0xfa43968764809b 0x1f42b285c70992 0xb0420482051e06 0x1e6c79780391a8e)) (q (w 0x39435f804d1286 0x23e396806e80c3 0x1f41f280611271 0x260c3c480e50d7e) (w 0xb04204820503ca 0x1e6c79780391a8e 0x20d41f2831c80c3 0x22404c87e91e7e))) (q (q (w 0x351c228803300fa 0x1344a186450072 0x25678180e50d7e 0x283c15c83791da1) (w 0x249c0a9814d1102 0xcc49e811d00c2 0x81403e804f08a2 0xe46a382c10812)) (q (w 0x39435f879b1e5e 0x372a04fc0951e06 0x17441f48ea900e2 0x16cc1f2808f0cc6) (w 0x1144019893d0792 0xb04204807d009e 0x1e6c79780391a8e 0x1afc02689430c8a)))) (q (q (q (w 0x27c04a8f0301ca 0x249c0928060809b 0xb042048095009a 0xe46a380e50d7e) (w 0x4cc1cc8c1a8073 0x13e3ce84e8809b 0xa0a030c10910a9 0x81c4094071861a)) (q (w 0x4da03ec85b129a 0x203c42a808f840a 0xd0401c40958602 0x25340b58812813f) (w 0x2de49f885b125e 0x762030c06110bd 0x7e419489ef035e 0x42e42c894a81cb))) (q (q (w 0x47e6828d9712a1 0x48642d85330fdd 0x4de00885b302ad 0x55e54d83af1a31) (w 0x34ca0c5c5b300b1 0x7061878267074a 0x33e466984070375 0xfcc1fa83ef0382)) (q (w 0x72619c80388383 0x193454241d98702 0x7a62da8e7483bf 0x200a0f6c35b0da5) (w 0x70442b42a79356 0xa3c68841c187c2 0xa8e1d682a28583 0xb7e528838d1b45)))))))) (q (q (q (q (q (q (q (w 0x22c0198ee30fb9 0x376a170c0850132 0x150218ec28b06c2 0xd262b2833f824e) (w 0x21921bcc54f0891 0x2c5a1bdccd304ce 0x12221ccc02f005a 0xb243474027804e)) (q (w 0xf462b48a328763 0xc74203cda914c1 0xa2c1a08b190592 0x2c0c402440986c2) (w 0x26543a1840111fe 0xe1a21ec70f1306 0x10261a083830812 0x35ba222c65b0db1))) (q (q (w 0x158c2e144498622 0x11e604f838088a3 0xbf44b580150fe1 0x224181401585fe) (w 0x1864338408985fa 0x9b41d684788607 0x24c43f6853e8913 0x21740c781e08917)) (q (w 0x291424585b51282 0x83c20087431306 0xeac40a83eb1076 0x9bc4b781a90712) (w 0x47416488110546 0x23e478183d70812 0x154c0d3448f89f6 0x1f3c00484090923)))) (q (q (q (w 0xf942478f030b9e 0x1694036448f87ae 0x1c7c3838a5d0dae 0x1d142b685730e42) (w 0x1014519801904ca 0x54107872711e6 0xfac36586971076 0xa4414c8941102a)) (q (w 0x25bc0d483890756 0x173c2f282a304de 0x123c70d8b490d1a 0x255c1b58f0311f2) (w 0xcc4858959110e 0xf5c3e78047053e 0xf9416488110502 0x53c3da401587c2))) (q (q (w 0x260c0f0885d0366 0x47434784010e86 0xa2c40a8b17041e 0x2c640c383890756) (w 0x12445a4406d9e06 0x9bc34782a38b9e 0x20ec03681a90706 0xfa41f588f91022)) (q (w 0xf94781801507c2 0x99c1f48810802b 0x541f28f030352 0x6cc0d788e480db) (w 0xb7c6e7448f9e06 0x19240d681b10b9e 0xb3440842df9e06 0x9c1398d0305d6))))) (q (q (q (q (w 0x1b424782df0f6a 0xf944ac8f0307ae 0x13ec245406d802a 0x1d0c3468a451c36) (w 0x8143f684011466 0x1ac47c896f102a 0xe941d683ab10ba 0x20440a58389063a)) (q (w 0x47415482b3082a 0x5403684091632 0x561f289591e06 0x9d434783b10579) (w 0x2e6c5a485cf048a 0x1774768406b9e06 0x376a036c26f00d6 0x1b43438dd30bc6))) (q (q (w 0xe0c16481a904de 0x241518f031b72 0x36e40d4838300d6 0x524119406d9e06) (w 0x173c3f481a701b2 0xa24146826f0f0e 0x239400588ef0066 0x24f41f283e107d2)) (q (w 0x28a402d805510a6 0x240368b1914ce 0x6a41c1811d00d6 0x1b0c1e48f031b72) (w 0x10cc3824055802a 0xf84035c85311de 0x61c1e48a671452 0x10f422288fe80db)))) (q (q (q (w 0x335c40288ed075a 0x260c51f87430802 0xa8e1c481e10e1e 0x29144ca86c90d55) (w 0x218c3a187470ad2 0x214442583ad0802 0x20415187fb19aa 0x3c0c1c483e107d2)) (q (w 0x5140a783eb00aa 0xd840c3806d02a6 0x543618f031632 0x1b608e80550712) (w 0x20614884071145 0x53e0408ba7034d 0x1b2151c5e10595 0xb240a742bd87ae))) (q (q (w 0x54c15e83610f9e 0x3c0c0018005004e 0x53e036805506fa 0xa6454484c50b71) (w 0x17742e78da91146 0xacc1208963029a 0xb2402a836106fa 0x5360368f03029e)) (q (w 0xa4414b8aa90fd1 0x214c24988ef0f1e 0x8cc0a680330f9e 0x4741c480150d86) (w 0xb241eb805506c2 0x5361f583e100da 0xf420a7c4071bb5 0x1be44778947041e)))))) (q (q (q (q (q (w 0xf843468831124e 0x18a43a142bd87d6 0x251c10784010ad2 0x20c449386f911de) (w 0xaf470d84fb0597 0xf841f5814d02a2 0x4741c480150d86 0xb240a783ab075a)) (q (w 0x154781806d06c2 0x1be1b0806e80db 0x1ba0a6c011078d 0x2c5c14580150d86) (w 0x2a14781806d00aa 0x8145ea853e802b 0x5c41ae4055824a 0xf841428a8507d6))) (q (q (w 0x584047406d950a 0x23e0c58d8e80df 0x1cca0a8c00511a9 0x81440c417184aa) (w 0x13e6be804e840b 0x11ea121c24315f5 0x76c35e42df8e5a 0xc7620c8a1a85d7)) (q (w 0x222069ca0701a5 0x81c0b540898412 0xdf61fe85ac82d7 0x2da04dc3130135) (w 0xb41bc407d80fa 0x4de2db8136816f 0x2e0a18ec4210639 0x385c3d3437993ce)))) (q (q (q (w 0xec60578692874b 0x1a220d5c2550355 0x205427d8b030d1a 0x25bc29d8f030916) (w 0x1aac00c80ee84ab 0x660248e030c86 0x24fa024c0b91c45 0x10b47ab858b14fe)) (q (w 0xd2400b85c3084e 0x1d2c5228a19179e 0x15941c784010e86 0xa147a186f91e92) (w 0xf842db83cf029e 0x3c0c1f283d907d2 0xbca077c06d002a 0x173c122827707ae))) (q (q (w 0x6c40d981f3034e 0x3be781853b01de 0xd4429180e709b1 0xe54563816506e6) (w 0x1cf43808569024e 0x39e52287c10efa 0x2ce21e8c6c30f69 0x101e348868918a6)) (q (w 0x1d1c522899504aa 0xe3c20088110e86 0xf847a483e907ca 0x49c29d806d1e06) (w 0x1b0c37c8015079e 0x2ed416542558362 0xe3c1f58f03057a 0x541e786f91e92))))) (q (q (q (q (w 0xfa41f28007080e 0x95449e8a6707c2 0x49c29d8f030362 0x95637c8015079e) (w 0x7c078834f1085 0x14fc0b283750faa 0x221452286fd0a82 0x1d0c3a3823b0aca)) (q (w 0xe3c2008ed9050a 0x1f3c02383e11e92 0x1be41e7812704aa 0x1b47818675002a) (w 0x7e07783c90a76 0x3be0d883d114cd 0xf9405a8ae70acd 0xf640d980ef07d2))) (q (q (w 0x5a0d9c3d701e3 0x1d2c27f85631432 0x8ee2018d811eae 0x20452483131e92) (w 0x6cc1f281150612 0x173c5d3827705ea 0x1b400280b5034e 0xa147818a630552)) (q (w 0x14ec07885b71e86 0xc4c14a823a8367 0xbd417382e50102 0x206154806d1e06) (w 0x171c3008b131ead 0x265450c838b002e 0x158c20087470e96 0x184c2e7423b8722)))) (q (q (q (w 0x29b43db816e84ab 0x3d24040823b09fe 0x3bc1f2811507c2 0x298c1428f430366) (w 0x3c415482b30b6e 0xf3c00f806d1e06 0x2a1400f8011002a 0x984301898a803f)) (q (w 0x1562b480548103 0x2ce4077c3e90ded 0x2a147818a6d0d22 0x45630980ee81e3) (w 0x3bc14583bd1d29 0x173c29281151b02 0x3c0c27f8a6d01e2 0x792078ca850a76))) (q (q (w 0x283427f416f8a36 0x19b2078cf0301e2 0xfa46d4860f0626 0x2b7442341b38c9e) (w 0xaf660880168477 0x223c165c3910dd1 0xb941f5883a85cb 0x541e78a8500da)) (q (w 0x354407885791e92 0xa12172c6c3003e 0x11dc54242e78ac6 0xb9c00c430985ca) (w 0x1f242008743110a 0xe441728905178e 0x3d2400a83cf01e2 0xf2400f8d510af2))))))) (q (q (q (q (q (q (w 0x3c0c33a806d150a 0x641658c1a8033 0x3d2400a83cf01e2 0x1b400f8d510af2) (w 0xb9418481bd00d6 0x3d241c88d510266 0x7c2bc80f1079e 0x1b42004019802a)) (q (w 0x168c48285f2803f 0x24414285c3165a 0x4a409785b31e86 0x260c50c81e103c6) (w 0x1b400f87430e96 0x7e00a80190002 0x7c4ab86c31275 0x392200fc015079e))) (q (q (w 0x27cc259806b85ea 0x134c3888983143e 0xa4c11a81828123 0xbc4179801d0622) (w 0x2440f180850222 0xa1421281b31eae 0x4421384390bea 0x47409185590df2)) (q (w 0x173c2d98f430e0a 0x1b4344868b0d32 0x640008a630a16 0x76c0de83fd1e06) (w 0x156c5428015079e 0x2924625401f803e 0x3162048c55101de 0x322c1c6855d1492)))) (q (q (q (w 0xcc04889a7180e 0x2142d98f430132 0x76c531806d03c6 0x4781850f150a) (w 0x1b437480150032 0x280a048c01f037a 0x9a411f40f180da 0xbbc178814f0566)) (q (w 0x2b1433841118f8a 0x44401980991e86 0x1aa430086031eae 0xbd42008747132a) (w 0x1a8c531850b00da 0x1a346038513150a 0x6400085cf0d0e 0x4a60428f03002a))) (q (q (w 0x1f1408883130ab9 0x16cc7a180990066 0x265435486031eae 0x21409484050e8e) (w 0x1b4078898303c6 0x76c0de86a314c6 0x144c00f850f150a 0x173c343868d180e)) (q (w 0x5400c80010122 0x1b0c43f401f9e06 0xf3a00fc01f110e 0x1d42048c0150722) (w 0x16d46a840f18c06 0x5400c8001003e 0xfac48c401f8122 0x3d2200fc01f150a))))) (q (q (q (q (w 0x446542809187c2 0x151453c401f803e 0x29b450685cf022a 0x400f8a8509fe) (w 0x7e78180150032 0x2641c78e611409 0xa147a18d510df2 0xcc2d985b50022)) (q (w 0x541e780190002 0x4a654283e11e92 0x154433686cb0d11 0x4be53f83130c1e) (w 0x134c00b844f1a71 0x1d2c50c874314e6 0x171426480c68367 0x1a1c315868d0d96))) (q (q (w 0x4bc27f85cf165a 0xf2c0d98f570356 0xf847a483cf00da 0x61c09483d9029e) (w 0xa1478183e907ca 0x241443f85b31e86 0x16d46a8818f1276 0x246400a80190002)) (q (w 0x260c00f8a8507d6 0x31e3a58a190e86 0x22c1ba84490fd1 0xf3c063808503ba) (w 0x61c09483d9029e 0x3d0c78183e907ca 0x16d46a8818f0b66 0x246400a80190002)))) (q (q (q (w 0x221400f8a8507d6 0x15fc77b401f8e86 0xe441c784ff0df2 0xf3c00c80011e06) (w 0x3d241f283e9002a 0x100200cca8507c2 0x3d240368019003e 0x354200cca8507c2)) (q (w 0x164368401f80ae 0x1662f185e112ba 0xe0c1c0811d0939 0x541a08a8480db) (w 0xd4c6bd800a802b 0x1c740278b86818f 0x4be6ad80be8253 0x4a616682d30251))) (q (q (w 0x4a42e886391e06 0x4a676282c905a6 0x13cc02283f90465 0x19bc20f841b04a2) (w 0x19bc6b980030586 0x4a41d782d10c76 0xb2416982cd0382 0x19b435881c10662)) (q (w 0x53e16982cd0252 0x10b44a682391025 0x24a4075882e8357 0x29cc50c84af0356) (w 0x2de2075c7430e96 0x201423088ed0aca 0x88c075840111e2 0xc02285b503f2)))))) (q (q (q (q (q (w 0x7042558d7309e6 0x1324238841f0836 0x96412880d30586 0x53c20f838905a2) (w 0xb4c31d82cd0cde 0x3b1409483af0592 0x3ae46388d8808b 0x61c1ea81e31071)) (q (w 0x1b5a033c48100ce 0x184439084b5081e 0xbfc11b801b04ca 0x78c0d180e9137a) (w 0x260c4d28a7305d6 0xb64277880e8037 0x21542ec886281d3 0x2e1c3288cc68253))) (q (q (w 0x215469c812910be 0x212c5178d808253 0x212421583e10c02 0xb4c66386c710be) (w 0x1e4c3a68b870c82 0x216a0a7c78d1542 0x213c0308603003e 0x211a030c85f10c6)) (q (w 0x389c55b884b0382 0x1820d5c6d10d1a 0x15c40d586411aa6 0x1d344ca814f10c6) (w 0x213c09487930f16 0x214c42a881d0b46 0x16cc3fd885505b2 0x20f2030c18b0b6a)))) (q (q (q (w 0x31a094cd21159e 0x6ae2e6814f99fe 0x193c4fa850b0849 0x10e422082bf00ba) (w 0xc4c53f826b0cda 0xfc33541b38c1e 0x126432386630cde 0x15620eecbd3007f)) (q (w 0x48c45e42238052 0x5542ac4233901a 0xbc4518180846f 0x51c2ac80230052) (w 0x200c1cd88e68047 0xc041ef82d8805f 0x316414a82a084b3 0x5cc2fc426584d6))) (q (q (w 0xfa432782830c1e 0x15c415e80908543 0x3d5c7a183cf072a 0x325a15fc6f909fe) (w 0x4ac06384250252 0x2a6460285b319fa 0x133c2ac412b8682 0x195421286810872)) (q (w 0xafa165ca990316 0x1092168c3410b66 0x4ac1688bf10542 0x16d412c8a99180a) (w 0x1a1435785588257 0x151434086b684b3 0x17dc1ee83bf04b2 0x55454c85bd0506))))) (q (q (q (q (w 0x9662da83450682 0x4ac12c855116a1 0x99454c8ef48257 0x4ae09582598022) (w 0x1d0c1ee85af11e1 0x21e407481e11306 0x220c54c828313da 0x9644078123068a)) (q (w 0x4ac42a8341117e 0xf8407242658b6a 0x62c2da80331dce 0x39415986b281cb) (w 0xe541b9873b0e26 0x48c13285bd12aa 0x220c12c880f022e 0x4ac42a8917117e))) (q (q (w 0xcbc60285b50b66 0x1ba072c3450682 0x644773883307e2 0x1be42a880f0246) (w 0xdbc1c783dd11e1 0x48c037870f0e6e 0x24e448b88bf101e 0x292c773406f90aa)) (q (w 0x45e0918207065e 0x1c4c0c883e71059 0x45c48a80f50e76 0x17fc12f85b30246) (w 0xa7c1aa8be081eb 0x22f4388872b05c6 0x31cc1f38824822f 0x22e445e82e1022e)))) (q (q (q (w 0xd042d9820701ea 0x1fe207ac5ff04be 0x45e1f382d918e6 0xb8c14f83550dd9) (w 0x26408b87110e56 0xc07a880d1012 0x2a64138828300de 0xcc22085ff04be)) (q (w 0xd0407289a70022 0x7c2d985b5065e 0xfa42ea406f8b6a 0x15442fb85ff051e) (w 0x1be54c806f0d16 0x704528814d0705 0x6ac326827c81cb 0x17fc14785d50032))) (q (q (w 0x16cc34585510bee 0x323a07ac06f1532 0x13441a385ff04de 0x2a640c5850f0aa2) (w 0xb2a08bc0f500de 0x194c3268d8b06fe 0x52095c2510ca2 0x1a4409582c914de)) (q (w 0xe142ab85fe8257 0x4ac141819d04de 0x1a1407a8a99180a 0x18c659412b822e) (w 0x251a0a6c8d311c6 0x1b1c6318b67072a 0x53446c4191850e 0x2fc07181f90322))))))))) (q (q (q (q (q (q (q (q (w 0x2924238849b010a 0xa546c886631802 0xe4c02b860f0536 0xa0c14d8181150a) (w 0x15e2fc8691065e 0x9446c5803f1509 0x305c212869100ae 0xa0c1f983c0807f)) (q (w 0x17fc2a5803f0532 0x30142da85b30bf2 0x3dc00480051532 0x1bc0958c8701fa) (w 0x45c342869101ea 0x67430d8ce2807f 0x15240978ae480af 0x5ca097c28304f6))) (q (q (w 0x1094327812f0c1e 0xd54542412f97e2 0x536128826b0576 0x30bc20089851bc1) (w 0x35447a4871b019e 0x2b941948085017e 0x26d42a5805707e6 0x33fc165841907f2)) (q (w 0x4bc0a6828304f6 0x30142d98691007e 0x142da86851532 0x321c07e80f70012) (w 0x3d403781170256 0x15e15683a6807f 0x267408c406f818e 0x126c31b40f59c16)))) (q (q (q (w 0x134c37f40f7894e 0x378438581e2822f 0x143c1a2868a8257 0x5361448b76825f) (w 0x5ce0028009017d 0x6460e083c70375 0x67600881491bb1 0xa0a0ddc54503f9)) (q (w 0x7f65368b8705a6 0x2e5a12cc55314f9 0x9964a889551312 0x24444a385150efd) (w 0x9ee2eb86a508aa 0x22ca11dc23b10c5 0x36bc49242838a02 0x29d411442a1923a))) (q (q (w 0x11c436388530fd2 0x7e468286cb0c6e 0x33fc06388911946 0x342406b42298022) (w 0x45c53a86c70466 0x8a408bc2d900c2 0x16d454281050dc2 0x8bc0bf42298b66)) (q (w 0x1ffc3ef855b00c6 0x180c269842f0402 0x237c4718d0d104e 0x3d4114884911ae) (w 0x1a343708259180a 0x16cc2da803f020a 0x8a61fa822911ce 0xbec1008a910f8d))))) (q (q (q (q (w 0x235c4718d0d104e 0xedc0a742599092 0x45c12c414f8022 0x53c1fa81178b6a) (w 0x1a3437082290712 0x16cc01f8a85020a 0x8a670e8946829f 0x251a12cc4a30f91)) (q (w 0x1a8436382cb9b5e 0xb2e165893e85a3 0x1bfc12c82d105f5 0x15d41c88c6285a3) (w 0x1a341688283025a 0x16d40a78977020a 0x20da096c62d007e 0x53e48a89431a12))) (q (q (w 0x18c30182590d59 0x1b1c47188cf005e 0x26aa031c1c1029e 0x18c350414f8736) (w 0x18e0e0862d0602 0x25e212ccb9d1d39 0x1934063819d00c6 0x16cc0ee87750c82)) (q (w 0x88c77540638b6a 0x32dc0a985890d02 0x11f4063824b033a 0x1b4431b827d0592) (w 0x18c20c84990c96 0x30140c5812d1362 0x16454281dd007e 0x7f2031c5b30cea)))) (q (q (q (w 0x18c5a8825b0376 0x19d402c818b150a 0x151459c40638b66 0x62c3488b5103fa) (w 0x4b62d9867500b2 0x25cc47f80b11035 0x1b8c3d940b1919a 0x20146648b6682a7)) (q (w 0x22140ca41bb916a 0x6ec20081530e86 0x1f2c03086070162 0x77409480110066) (w 0xcbc2d9867500b2 0xfc0968b690d0e 0xfac19486d10c82 0x18c0c583e10b6a))) (q (q (w 0xf3c04c82188163 0x54e0dd86f91e86 0x1be41e7812315c1 0x1f2c0308f49032b) (w 0x8d20ddc5b50652 0x33bc0c0817f007a 0x46405881bb0022 0xf8419783eb07a6)) (q (w 0x30142da868716d2 0x154c0968063025e 0x6ee09480188163 0x1a042d980630022) (w 0x229c15041fd8162 0x265450c808713ba 0x21e20087470e96 0x23ec09a84d31665)))))) (q (q (q (q (q (w 0x21c47788eb1992 0x640ee863708e2 0x1f2c34686cb0c0e 0x18e400c40878652) (w 0xcc3658087053e 0x16d41f080610376 0x18c2d9867500b2 0x23ea043c03f025a)) (q (w 0x23dc47f88051ce2 0x342a0ddc8f111d6 0x1fec42f87d7072a 0x215442d884710c6) (w 0x7f41f580868433 0x21e058868100c6 0x1a0404389c1162d 0x21e03185530162))) (q (q (w 0x193c6ad845b09e5 0x42058c66d0ce2 0xf841e983c319de 0x2d24345812d03fb) (w 0x112a111c063010e 0xf841888293046a 0x9f6008805d07d6 0xb4634589f500c5)) (q (w 0xbbc22580a10469 0xa2414683eb07c2 0x51c16882b304fa 0x21c60285b50022) (w 0x54a0a3c22300c6 0x1b2c03083290c72 0xcbc2d983eb07a6 0xcc1f087cb0b6a)))) (q (q (q (w 0x2d24342868b04fb 0x51c0968063010e 0xacc1e982f28567 0x51c0aa802b004a) (w 0x2d24345812f0b6a 0x6fa097c063010e 0x65447f88050342 0x18419487cb0c0e)) (q (w 0x16d409483eb07c2 0x1a34345832f0b66 0x4b40318b490d0a 0x1a14345827d010e) (w 0x21c09680631692 0x11740118446828f 0x51c00883eb01ea 0x1a14111812f0ab2))) (q (q (w 0x16401f8c05010e 0x8e03185b30cea 0xbbc14680a1189d 0xc44627408785da) (w 0x9a4168412f8526 0x16d409782ed010e 0xfac07a83e10a9a 0x1a140fe83d3180a)) (q (w 0x8c2a2868b1692 0x6ea043c063025a 0x1f2c234866b032a 0x16cc2c489a100c2) (w 0x4207ac5b50652 0x1b2c31c80f5010e 0x30141f583e107a6 0x2d24342812d007e))))) (q (q (q (q (w 0x1514345832f00c6 0x141c43140238046 0xfa40638018807f 0x16403180231dea) (w 0x3bc011c5b30cea 0x18e2e6806e80b3 0x21e2da80e900c1 0x31e01183f31b51)) (q (w 0x2a12074c2d3170d 0xb3403140f580b2 0x36a42d9801101ea 0x81440740638046) (w 0x17ec08b86e081eb 0x193436882cd0d1a 0x3a42d985cf07f2 0x173454241178316))) (q (q (w 0x3a43e58117025b 0x31c03180231b52 0x164316818b00b2 0x17345008b2a80c7) (w 0x13040ef82cd150a 0x2bfc67a867f0706 0x294208bc18b01d2 0x440c58d371b26)) (q (w 0x5d43b0412f8292 0x8fc05f810702ee 0xb345728a010586 0x6dc1c18cb7070e) (w 0xfe4326867f0cfa 0x4bc2e78cf5154a 0x18c08b80110292 0x16cc6d48059018e)))) (q (q (q (w 0x166011818b0b6a 0x13041c389f105d9 0xc4401182671dd2 0xc44695406380b2) (w 0x45e14e8446818f 0x45c2ac8ae90b11 0x2d7a08bc5b30786 0x12a4264862d12ee)) (q (w 0x15f40c381cb1a9a 0x43c0be81070ab6 0x16d408b803d0456 0xc441788085018e) (w 0x15d47318286822f 0x35340f2898318c6 0x45c08e813d012a 0x1b441fd867f0d2e))) (q (q (w 0x18c431a8085170e 0x62c17682f1056a 0x17342da82510bba 0x31c125850f00c6) (w 0x16418888af0046 0x1c244d588e6822f 0x18b43e586ff050e 0x1a842ba8c63012a)) (q (w 0x4f609e891a825f 0x1bfc37084d3025d 0x4f41fd412f8c5a 0x9442d98d4d025e) (w 0x97c063824b0b6a 0xa2c6c08d11051a 0x8c2e68117051e 0x16418888af00c6))))))) (q (q (q (q (q (q (w 0x2154659885e825f 0x134c4164147909e 0x170c52989dd0b46 0x26543c482650b8e) (w 0x51c0f1870f1306 0x106422385590ab6 0x1b2c53584710906 0xca40c38da30d1a)) (q (w 0x2141f58c270d12 0x4bc56b82b513ea 0xa2c1478d811a22 0x17342da85b3022e) (w 0x31c125850f00c6 0x16418888af0046 0x19c431883a880c7 0x15dc1a641178cde))) (q (q (w 0x8ec3c28862825f 0x2cdc5ae41479096 0x5263488b87025e 0x2b3442f8307028e) (w 0x2154425885b0fae 0x1642ee818b0b66 0x16d44f780230b9a 0x17740c5814882ab)) (q (w 0x56a0a4c0590046 0x1fdc3f78e6504be 0xbd418382ed0fba 0x1e04217415b9042) (w 0x24844a187f30116 0x10ba0adc15b12a2 0x1f8409a808b0262 0x56c47888ef11d6)))) (q (q (q (w 0x173436886410c62 0x1fcc73280f08263 0x219a078c7f70fde 0x4d616582a10b26) (w 0x1f2c360816104f5 0x171c2e28519026a 0x2a8450c82650cc2 0x1d243a58983132a)) (q (w 0xc1c20187430e8e 0x27741f588e2826b 0x24844a1842f0d8e 0x3c6078813512a2) (w 0x15d421783eb0341 0x23c447788eb0fc2 0x524098868d01e2 0x17340c585b30a76))) (q (q (w 0x5542da89ef0046 0xa440d440f180c6 0xbe2098c2670ffa 0x374434e8381052a) (w 0x251a09ac26704a2 0x55649f880d029e 0x27bc01185cd0d8e 0x16cc08f8b3d0b6a)) (q (w 0x237c15388e282b7 0x15d40ad88e7005e 0x674098862d026a 0x1642d9811f01e2) (w 0x18c4f780230b9a 0x18c474d40f18b6a 0xc4c133898d1a66 0x156c3ff8228823f))))) (q (q (q (q (w 0x2b644ec868d0ab2 0x18b42da89ef0316 0x19b469780290c02 0xad43188635017e) (w 0x16cc176805d05e2 0x3c418982c10b6a 0x1324031802300b2 0xc4c08f81170292)) (q (w 0x8c2e6805901e2 0x203c658819680c7 0x1f92078c917117e 0x22e448e88eb0112) (w 0x1fdc16287ee8113 0x100452f87470fba 0x9840918a3082b7 0x22d447b880511fe))) (q (q (w 0x2263e5808902b6 0x224427815b1095 0x1f2c04a85a7053e 0x2246ad872c8113) (w 0x180456c868d0d2e 0x17740c585b31a22 0x4401185cd00b2 0x2262da80630066)) (q (w 0xe040adc67f15b1 0x62c688828f0532 0x22604480590046 0xa442e6815b1089) (w 0x37c461889ac82b7 0x5863a78a8b1bf6 0x58445a86df1009 0x5863e5809501e2)))) (q (q (q (w 0x212c42d82610e9d 0x2b643468161108e 0xbd41918cad02b6 0x1640c585b30112) (w 0xcc00880230b9a 0x2260a485b500c6 0x56e33782950cd5 0x16404484c90e59)) (q (w 0xbfc07a88be8113 0x3d642a88f112a2 0x22c20b0ce1110a9 0x248440489250656) (w 0xbfc0a34175923a 0x215442d8acd10be 0x3cc42c9856e828f 0x2a320bbc4d302aa))) (q (q (w 0x3c40ba81770dd2 0x5243e581bb028e 0xcc01185cd0b66 0x16d40318011012a) (w 0x61c20440f18112 0x1ba477381e3023a 0x25cc363839b11c6 0x51e04c8943102e)) (q (w 0x1b44017864104b1 0xe24036867f0682 0xbfc269815502ee 0x16cc0ba8099028e) (w 0x14c2da80950316 0x5841a080c4805f 0x16cc01789510c5a 0x4404a80230b9a)))))) (q (q (q (q (q (w 0xcc07880530112 0xbe0a485b500c6 0x217c3fd814f10c5 0xbc42a885b159a) (w 0x8c2e685b30292 0x14c0448011012a 0x16d4031803301e2 0x21406e8cac805f)) (q (w 0x10043a1801f0036 0x1954368849f07f6 0xcac2e3401b8bca 0x2145398a190966) (w 0x100406c87430e96 0x14e41fd8073039e 0x19c405884c909ee 0x110412580470036))) (q (q (w 0x14c2fe84270a96 0xeb414c8297050a 0xd0c1bd80330712 0x2c5c1c2867f0d06) (w 0x62c2d9814d070e 0xdac14082510bba 0x8c01785cf04de 0x16d402c819d012a)) (q (w 0x20241cd89248037 0x19047ab86e306fa 0x19fc14280530da2 0xa6402e83810066) (w 0x17f4300860f052a 0x15342ab84c112fa 0x67413780950036 0x16d402c818b0b66)))) (q (q (q (w 0x6e011802f0b9e 0x2a1200fc54b14f1 0x11d40b74047805e 0x18e47d88050246) (w 0x174636813d0481 0x254188857b007a 0x9ac2da89ef0652 0x1ce715801880db)) (q (w 0x173c02c826b008e 0x2ae2044c023005e 0xe4415e40c5846a 0xa1427f83cf1eae) (w 0x60206ecf431e92 0x3742ad8875039e 0x2fc0b9803b018a 0x31b41788e0f0112))) (q (q (w 0x6c2da85b300ba 0xbc2e7806d04d6 0x8d2044c02300b2 0x152c0c18181039e) (w 0xa4c18885fd0aae 0x9ac2da8089052a 0x8c01785cf00b2 0xfac15f80928113)) (q (w 0x1b4023801b0b6a 0x8c02c802f0b9e 0x1ca036c5b30112 0x173c13580470622) (w 0x1b40118059005e 0x36f44fa801880db 0x1b4148829900ba 0x173c02c826b008e))))) (q (q (q (q (w 0x1eaa036c023005e 0x1640368613003e 0x7e011802f0b9e 0x22d4477806311f1) (w 0x81437c40639096 0x1f643b8406d85fe 0xbfc03688bd1a26 0x1ce1f5806080db)) (q (w 0x18c2d984d300da 0x3d5c2da809501ea 0x440198047005e 0x812031c01b003e) (w 0x23ac490880905fe 0x16cc031884f1172 0x7c01980110036 0x26403940638b6a))) (q (q (w 0x18c2d98f4300db 0x11c00f80110066 0x44036401f805e 0x177400f81b30066) (w 0x16401780230b9e 0x6cc0088072808f 0x8c2e785dd003e 0x19a031c059005e)) (q (w 0x260c4d283d30106 0x19fc4fa87430b76 0x17f400c83b30882 0xbd414882891b02) (w 0x441f580950c1e 0x3040c582510036 0x7c0d985b50b66 0xbc01185cf0bba)))) (q (q (q (w 0xd1411b406780b2 0x2a7c13880190d06 0x193c05884250bfa 0x19c338866d09ee) (w 0x442da860f0b66 0x177400f81b30036 0x8c02c802f0b9e 0x1f2c197815280cf)) (q (w 0x29dc212812f0a16 0x3d2403383230c1a 0x6c2d9804700c6 0x6cc00880950066) (w 0x8c2e785dd003e 0x2a142da8059005e 0x16cc0178f43005e 0x2faa00fc5790037))) (q (q (w 0xfd434b82991ab6 0x16d43968ad91a22 0xc8401185dd0316 0xbe00f801b00b2) (w 0x1e2435385c712a9 0x4ac3878983132a 0xa42ac855b1a9a 0x292470780bf010a)) (q (w 0x2804346867d0c02 0x191456c8d110b4e 0x281c0c585b307c2 0x16d45328ca309b6) (w 0x70400881170992 0xbc011801f0b9a 0xa600d80590642 0x9442e78bf31c95)))))))) (q (q (q (w 0x17bc4c8812a805f 0x1b8438c86a10116 0x109c14e825f1a9a 0x1a5c2be8559084a) (w 0x1fc36884a90cfa 0xadc31886351c1e 0x9442ee85c90316 0x328c27a8a6509b6)) (q (w 0x173401485b50b66 0xc3c1db83e1005e 0x6c01180590022 0x11bc2a9845c808f) (w 0x109408c857d0d12 0x2804285864b0d96 0x9a40b980bf068e 0xbb4177828f051a))) (q (q (w 0x13d41f0802f008e 0x328c1db830f14ca 0x17742da85b30022 0x6c0e080590046) (w 0x2e8468440478052 0x260c50f8789002e 0x18e269812b0e22 0x1e2400b87af0e61)) (w 0x679306 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362787926),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1425561),(9,963870381855465495),(10,16309371063),(11,12987016787981637378080),(12,1917106),(13,133605092753588),(14,1026919682966642856),(15,133606368010420),(17,133605831139508),(19,1094477526070321287),(20,133606837772468),(23,70730536107033769406750889),(25,1425454),(26,132506923532469),(28,242),(31,41210936038872263856670920674419933214),(32,1085494517682217105),(33,8892123369431062618246),(34,9187564045424464945325),(35,133605092655257),(36,932341891634372743),(37,72543408422209337580191886),(38,26297162157928485549760526),(39,132505983983792),(40,10551803340134145040398),(41,105565397712943),(42,36573216146142265327476761),(43,71032878224385271357874344),(44,133605092655272),(46,96768768655499),(48,1094492917421244446),(49,41209840783801906878301927989666111502),(50,73450951463264431780536494),(51,710652542813497789493159780384),(52,1026919682631073951),(53,96218407903247),(55,581901339299634882848509780136),(56,72846193157825370428661928),(58,1099011914909532372),(59,11275575354),(60,1876154),(61,100617462104214),(62,1035945572643831910),(64,36574175471421784959868953),(67,1094492917421244449),(71,134156727894237),(72,15705006144),(74,105563720712225),(75,8412557571358731862166),(77,72846304045474638944657577),(78,1582191371073917348503010435743750),(79,12550856883),(82,8670762414705407221850),(91,126458401448087),(94,1950120765420855328),(97,963870386419859607),(98,31905204307911225325734336770589458568),(99,96218610016391),(100,1040432130579177622),(101,29319808829440772280672285),(102,65288783422209257534333078),(103,65288783350142316842197135),(104,1589801458478759958),(105,9187564045425471750222),(107,29319698112917294823981078),(109,601709892007956818701038461062),(114,74961924036126762446684310),(115,849263441162063704976221536281),(116,136905506914477),(117,864793393237540897),(118,1271282688770091462077457424766480533688680471),(119,15235244200),(123,129207784546445),(130,9003105606937009897652),(132,34156139369260888915304480),(133,125906967576609),(134,68915671624572380950904982),(136,1916992),(138,1121524415823896763),(143,8892389114247288053929),(144,4665345441417391235791046412861462),(148,8670987641421523443881),(150,133606166782138),(152,8966176068551893704873),(154,9187573048223659843753),(155,932340790511943814),(156,716158662683549838),(161,12618036865563303231567),(164,1121529913650372788),(165,824252750724522122),(168,8486344547653704138899),(171,136904567341239),(172,6040436766),(173,132506990543017),(174,9150670557278186627245),(180,26296202859679909463449626),(181,436899197472727065),(182,65288746528717261354746001),(184,1121528812057993369),(185,927828394523099279),(188,1103507265045233832),(196,73450139590326567721648266),(197,16309264599),(198,106114953052319),(200,74961813355662319786721432),(201,1616822506151526422),(204,711654509138894875),(208,864776896872423488),(209,1080966172666748955),(210,864776900026572833),(211,1094498968627724434),(212,1094477526137757862),(213,73450914551748141553934504),(219,102265185861787),(220,136903694860366),(224,1581239),(226,1121528812863299737),(227,8154420252865851719852),(228,12282405043),(230,963870386419859479),(232,58034896418080613427060769),(234,12953305118),(236,101167352160422),(238,8892389114799929802932),(243,86871620321313),(244,10671013966),(246,100617461899414),(251,6752269527285920596103),(253,9187573055373639557289),(255,9150449837458353037343),(257,864777996384026657),(266,963866538129105039),(268,614090803521047510010643480606),(281,819738701105192983),(284,12986944724889504055321),(286,194621209395299),(287,91819019944070),(288,94018043199622),(289,9150670557827942711496),(290,124804368777350),(291,9187577559522888884393),(292,1085496716370075823),(293,92918531571846),(294,95117554827398),(295,99515601338502),(298,1121524965713928361),(301,1121529913650462902),(302,16242262243),(319,1035927981128999046),(321,9150449853955188408377),(322,1917024),(323,12483493912),(337,130304208887976),(338,9187573048773214306472),(341,8892118868581690892434),(349,837765199746654346),(362,3579078226246335963158),(365,109413756493959),(367,8892389114798721630353),(379,75264598406561664846864536),(385,1121528812326486185),(386,1121529912442413234),(397,7121262966551994310710),(398,1117025214175879373),(403,1121529912375025817),(404,105563720744993),(409,1121529913650503862),(410,9187573048774825017497),(411,1085496716571312273),(415,12617969311017995788313),(419,837769598330101906),(420,12618009843414642122777),(421,15235293352),(426,8966176092742692978826),(430,864776896872398881),(444,75264598429064819509657769),(459,1441214007528063023),(460,1094484123408851079),(462,255042247670922653255986438169),(463,8892389113697733558444),(466,136905573990571),(467,8486322025807343861928),(468,8597218666330316988586),(472,8412557569709665673355),(482,34155991763780352531103776),(487,15704965174),(516,1094477526070411414),(523,132506386440369),(532,3579060206902842753046),(536,8966176081197418266670),(538,83571004612695),(541,136353804386393),(552,12987052816778924843040),(555,1121528813870227632),(556,8966176068551893532811),(558,7416487435122425118868),(559,117657945710681),(560,8486466157489234174016),(562,136903225057464),(563,10552375365456609140758),(569,10551893412126692392977),(572,102816686727334),(580,1121499123834757255),(585,98967590600794),(586,7564079388915934544008),(594,75264192533143952200892568),(598,1040455772629557383),(621,86871888756769),(623,1585388578895831128),(625,1044962121035997319),(626,55617266144289887205113992),(636,1080983221607956624),(638,1349335297463611990350640413746811213680492578),(639,16644915320),(641,9002812801486598889555),(642,292764214429433881),(644,8670996634326120333471),(646,65288156192370657376403591),(661,12483035227),(663,133605831155925),(665,14508844018487257410486289),(666,116560246309013),(675,4949509608749678336012163389587478),(686,68915671611059932532818076),(687,122408203798455938494070850),(688,11806780984070716719136),(693,1058448728715944075),(698,12886425664),(700,1917121),(717,8560329705972183711912),(725,247616118703174372530829410332),(741,8966144558197707735208),(743,15705358563),(744,16242229475),(746,1026919682631073959),(749,206716307021912),(758,1085494517749383337),(760,16309305525),(765,1117025214175510701),(770,7933050312382290796692),(772,105563317551137),(778,8670811988390866698375),(779,97025189413160195239673888),(783,1117024664621465768),(784,1080992019110232232),(785,1117020816129196200),(786,1117024664621220008),(790,1523808),(793,130305752514731),(798,828762948562706601),(804,133605830647955),(812,710614156725252678529719926816),(817,1062978719844016334),(819,26599578080272879938953242),(825,1085494515534741673),(827,222109201236019),(839,842273747041968275),(845,1085497266461565104),(846,1121496924341788841),(847,8560329705974331482318),(848,15436562534),(857,1040455770481967273),(858,828762947891486873),(874,29319661219450040407744537),(876,12618117929806504124441),(880,13825949774),(882,8560036900521772703815),(883,3547439),(885,2398292919958622126094),(887,614090803558139187331616596134),(888,927843785403801681),(889,596758131001846170566351323168),(890,1058470171138973835),(892,15704719384),(893,1058442131310518414),(895,16107651184),(896,3547417),(897,102265051127866),(898,2398328948755641090070),(902,55616491367525793297227912),(906,100949475365906288218857546),(907,60147306544628731920924694),(908,12483428368),(910,136905506881720),(916,10551929459065653248025),(918,132506923434153),(919,1040455771018895529),(922,1950094376537677849),(923,3449143),(926,3547447),(927,1932159145617326112),(928,80273610948675),(934,3547457),(937,14942313105852063088706),(938,711649014735487006),(939,8855401009271242760281),(940,1022419930287661190),(941,8560329705974532849870),(942,7896044216647773003834),(943,16711876789),(945,1121521666105114777),(948,1585381974309797920),(950,1121528264047395029),(951,3514703),(953,6678473543791827665040),(954,1062978719843991756),(955,9150670557827942449320),(957,3514711),(961,1121502421899804825),(967,2398328957001978265617),(968,4464634531777360429081),(972,702640713217318928),(974,125359158403281),(975,8412526041763293757582),(978,72846451628415734097707150),(980,73450139590326567721721994),(981,1121523314097250473),(982,1116972981198831736),(984,53199119357155448965939336),(987,9187505471138766872729),(989,16309174453),(991,7084369463005371957271),(994,1117025214175502509),(997,1116998272919207993),(998,1116998823010697336),(1000,133605830910133),(1002,188030850195478),(1022,8670811988390934077609),(1039,963872582959571002),(1040,4169450593402942259232),(1041,9187573053173408563387),(1050,1085497266461343889),(1054,1058448728514699406),(1074,8633913992795529773222),(1077,1117024663345430617),(1079,102264380407942),(1080,1117010367815032890),(1081,864771402066083904),(1083,68915671624570731414888598),(1089,80273610948704),(1090,3383607),(1092,1896081970556502072),(1093,1072180897788982561040507330582),(1095,86441553801710807428620317),(1096,869290946692645017),(1097,16712007861),(1099,12987016787981636984849),(1105,68915671633582329186009230),(1106,977398781112287406),(1109,8486322025257453830312),(1110,69520134529876093897367686),(1111,1058442681200550027),(1112,299615645461891771488432029721),(1125,73450729886136376067539078),(1138,601707774764319385980985639051),(1150,842260002139947146),(1206,58034269170230913495998497),(1211,864793393640513569),(1212,16644522104),(1213,12322934001327489499206),(1215,3383655),(1216,9150427321111833264248),(1217,3383583),(1220,1117019159009239136),(1221,4464580488031405129753),(1226,3449209),(1227,83572547919905),(1231,299616552525258935523852427281),(1233,1094503917638443206),(1239,12986944725439260139551),(1241,2892063),(1242,74962256293719262832951494),(1244,3088743),(1245,101167352135815),(1247,3481959),(1249,100617260703894),(1250,132506922590289),(1251,1026937277300465809),(1252,3547423),(1255,4868288394207741119363356211920943),(1256,1058448728514674830),(1257,11142297321521979711530),(1259,828762948495417479),(1261,11806425149669892284448),(1264,864770299802632225),(1268,864774697849143329),(1269,571996609764109550677863374870),(1271,105563720646689),(1274,1094477525801844870),(1277,3023207),(1279,36574175493949131160223792),(1283,16712081601),(1284,132506923630800),(1286,136905506832562),(1287,2398292919958622093326),(1288,1058472916629209118),(1292,3514721),(1295,3481935),(1297,1121515067424448672),(1299,10536878138),(1305,4464634531777360625696),(1306,1950088878576943126),(1307,19647073926779507122053142),(1308,1544765462205054998),(1310,1876188),(1311,3449175),(1313,1085494518957400233),(1314,3383639),(1316,128104850071694),(1317,1292563332980850710),(1318,1121502421832769696),(1322,2892119),(1323,9187573042176412975271),(1324,1116998272918749241),(1325,932341891634380959),(1329,16309330098),(1332,1058448728581857446),(1333,1062978718233223343),(1335,1094504467595583658),(1337,3383631),(1338,85765866643483),(1340,136905507012824),(1343,1085494517078286505),(1344,2941271),(1345,111225344855148633803726895),(1346,1917114),(1351,121510263619771),(1353,842269899086766219),(1355,16926990787607296603275286),(1358,842269349062525062),(1359,132505715417264),(1360,3481969),(1362,15772237997),(1365,7084382987553988771984),(1366,1035927975893524519),(1368,1058467422225785007),(1375,8633913992245169733770),(1378,1085492868750647503),(1379,13872496542762075086873),(1380,13208332681418425950255),(1381,14832705692),(1383,129207784038539),(1385,132506923581610),(1387,1058448728581857422),(1388,134156593750236),(1392,2398328961401299927062),(1393,8855473083357954695207),(1394,11745468558),(1395,96218677321870),(1397,108207753244613107694452806),(1399,1080959577744744497),(1400,8855301948225745174700),(1403,3449191),(1404,1026942225639629000),(1406,864793395117564060),(1407,1116998273120706712),(1409,13872496542762007986201),(1410,102815746965555),(1411,31435871654542306642878486),(1415,8486326530506415587462),(1416,106115020226720),(1419,1094477526070509718),(1420,1094477526070542490),(1421,15839469781),(1424,8486186851289478258712),(1426,3579082729848245190688),(1427,12987016787981636993041),(1432,133605831123122),(1434,12986944727638752886809),(1436,136905573990569),(1440,136903694680245),(1444,1094498968359362743),(1446,1099011915513651410),(1448,136905506963666),(1450,29319698144468883111936022),(1461,13208413754460270772294),(1464,544988887400325145),(1465,10551929453568162258970),(1468,29319698112943136233275424),(1470,289712427268365160154757873716),(1471,1121523315976634537),(1472,1040455771153162409),(1474,1121529913046130869),(1475,136905507045596),(1476,73450914556265487358607560),(1480,29319845718421472788291606),(1482,1022417731398590602),(1490,824246153117778006),(1492,132506923434160),(1494,1445722007819452472),(1495,299615645461891771489036132384),(1496,596758433233301074223644999712),(1499,1085496716772614289),(1502,1094475876803010707),(1511,12618009843415447429145),(1512,792729753094414482),(1513,1085496717980844236),(1516,1062978719844114637),(1517,3579082729848245190685),(1518,6899901992032109551670),(1521,1117025214511390934),(1524,125359158263965),(1527,1062978718233125003),(1529,70730536080009972552138919),(1536,1094504467595583690),(1539,133605830860978),(1540,133605830877365),(1549,10551929453568162258958),(1552,1085496718115152076),(1553,136354006221005),(1554,86441553801713007995387935),(1555,1094477525197996179),(1558,819690869933482013),(1559,1116992773347090489),(1562,1058448728716075162),(1564,819684821210210321),(1571,102816485294234),(1574,1094503917571219669),(1576,1085463729074946190),(1577,119311374639250),(1578,8486322025257252274310),(1579,1085463728604979342),(1580,1044962122311000233),(1583,869291496448450713),(1585,12483739702),(1588,1121529913046163637),(1589,869295894964723857),(1590,1040428282691272873),(1592,869296444452053046),(1598,1661885444017373222),(1599,571996609764109550677930729494),(1602,98416425255046),(1603,8966135548799832473746),(1604,1040432681274695830),(1605,788210208669253766),(1614,279794095952418218034696757270),(1616,127008760782983),(1617,106114214731921),(1626,12617969311018801094687),(1631,1085496717980688557),(1638,8412584591307564245127),(1639,68915892971992665942253714),(1641,8412526042313250930856),(1642,810742502202261534),(1644,824256600088977543),(1648,102816283992218),(1651,8523413693231168536710),(1652,1094503917571063974),(1654,1094503917638443174),(1655,101716571013289),(1657,121510397894802),(1662,129207784399021),(1663,129207784300717),(1669,36574175471427282584936465),(1672,132506923630768),(1675,128106460790951),(1678,435806883542358030672054009992),(1680,8670987641421523443850),(1681,1058470170803527855),(1682,1058448729185837225),(1684,1040455770549117063),(1686,788223404620783751),(1687,96768768532615),(1694,1085469777194246313),(1695,13577348635934797389872),(1702,12483543070),(1704,15704768542),(1708,102814940921886),(1709,1085492868750647441),(1710,1094503917571219657),(1713,9187573052624927580329),(1716,119311374590104),(1721,114912791191690),(1722,101167352160406),(1725,15772459214),(1728,136905507012792),(1729,9187573055373639614631),(1731,1094475325906346131),(1732,7084252339176946802713),(1733,9150666051479267508390),(1742,1116991675178483832),(1747,8892389116999019921579),(1748,124806650757288),(1752,1085463728873529489),(1753,8670811983992216232071),(1756,1094477526137757831),(1759,101167351849095),(1760,7674777890850203615367),(1764,1040432681274720431),(1767,1022418831984132266),(1768,1121521114201645228),(1772,824254950418882710),(1773,1026919682631098536),(1791,12322780866295170981919),(1793,11437373169657520111647),(1795,1441214007527989280),(1797,134702188167317),(1801,786491),(1803,16711983320),(1805,1099011913835569335),(1806,1116988926331912283),(1807,14362820694),(1811,1441218407722131481),(1816,74962256293718159898493070),(1821,932341891634380939),(1823,932345739992227975),(1827,1085496716705767594),(1830,963885233048445062),(1833,8523413689380864647334),(1834,1693488165703065656),(1838,7674773372950952099918),(1848,299615645461932311582263738393),(1849,8707921674059747000488),(1858,73450914551752541345202310),(1864,1094503917570941109),(1872,1441218405574565920),(1879,34155733468823776118824992),(1881,75264229273503114548084790),(1882,188022327369750),(1885,932341341543014539),(1887,108202661326189092844003375),(1888,9187573052623585460403),(1891,932341341542989959),(1894,1049431081818857606),(1897,1116946039942357079),(1900,3210026233041166532633),(1901,9187577548526832779416),(1909,824254950418858126),(1910,136903694655641),(1916,1121529913046384852),(1918,1445717610041507888),(1921,1982698),(1937,1062978718568767627),(1949,1916995),(1956,15705047104),(1958,132506923171921),(1963,16108044400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076578 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119c08d811d020d 0x1b4433f80670d2e 0x18c04282ef0c62 0x22bc063824b0a1e) (w 0x6dc37f86e10c5a 0xfd40fc823100c2 0x11c0c585b30816 0xf8418781490052)) (q (w 0x16d402c801b0046 0x1b84031862c8047 0xfd404380610dfe 0x8c14582f1010a) (w 0x1642d9830f07c2 0x6c0a48029008e 0x18b404c80628047 0x21c03086ff0dc2))) (q (q (w 0xfd401480470b66 0x8c00d80330292 0x6e00f801b07c2 0x14aa00fc3951ce1) (w 0x1a641ad868701de 0x8e49c801b04a6 0x6c1ad83050ebd 0x11e1f7801a8053)) (q (w 0x1a241b083650c09 0x1a6402cc01b06b6 0x602033c01b00c7 0x6a036c5450aa6) (w 0xd9403640738f76 0x6c1b0801b00e6 0x162033c06701aa 0x11c2da8067046a)))) (q (q (q (w 0x18a02cc01b0d32 0x11c00d85b5046a 0x93c15b801880c7 0x1b4067803705de) (w 0xd942a285530a1e 0x6c1ad868906c2 0x1a6403180590022 0x29d447340598036)) (q (w 0xa1c2ba8b710a0a 0x1b1c119406398c6 0x29d43a1898303c2 0xf9403187030ac2) (w 0xca4011801b0f96 0x16403080470b6a 0x8e00d83f70052 0x6c19c855300f5))) (q (q (w 0x1a6434440298046 0x6c01183390052 0x8e18980708037 0x18fa014c3ed09b5) (w 0x2e42023c6370546 0x3a441994059824e 0x18612988930c42 0xa92031ca810a85)) (q (w 0x10742c18eed077a 0x49c4cb854680cf 0xa1c631857501c6 0xa441fd81d303ae) (w 0x1a4415283ad0772 0x1b61b083890072 0x1c603683f90b61 0x20cc47882130fd5))))) (q (q (q (q (w 0x134c4754073834a 0x4b4047407f91f6 0x19a041c0390d22 0x1064565833507f2) (w 0x156c0658c6280cf 0x6c70f8b39026a 0x4746ba40878072 0x156c06582d518c6)) (q (w 0x21c2e58eed076a 0x19c5f48827154a 0x35340b582870022 0x234c2db88d711b2) (w 0x20c46f85cf085a 0x23c46e801b1c3e 0x2c92041c0390d22 0xbd418c88cf00e6))) (q (q (w 0x2364310804f140e 0x160c4528d8117d2 0x3bb41da855b0a5a 0x173446e801b0b3a) (w 0xe4348808f150a 0xd8476d408984a6 0x22401c86910036 0x16dc37880588127)) (q (w 0x5ac6e88d4d18c6 0x387c2ce82871db6 0x16601c808f0036 0xfec6a682270f05) (w 0x445f48827010e 0x7ec46c80590b06 0xa9459c824711c6 0x235c2e68aa50126)))) (q (q (q (w 0x1a4404788dd150a 0x4202cc0830072 0xebc03b8afd074e 0x1d8c19a8b390776) (w 0x18d424b88dd0112 0x1a440478a850b9a 0x1db2041c03900b2 0xd2c2d883bf008a)) (q (w 0x173459c85cb00ee 0x1163488edb06c2 0x2be43ce846b00e1 0x3b6c3ae80450a5a) (w 0x125c542808311b2 0x2374348808f00b2 0x11601c801b1c3e 0x19c235806d1db5))) (q (q (w 0x6c70f8be907f2 0x23c2ee879d0ab6 0x2f6a02cc0390d22 0xfbc027857505ea) (w 0x2a1401c859d00c2 0x26cc44b404f8ab6 0x1c6426d8d4d00a2 0x328c4a18c5f010a)) (q (w 0xfec12381fb1492 0x1edc6c0804f0926 0x161c452863b154a 0x2b2c41886cf092e) (w 0x156c29680590b62 0x2a142e685dd0036 0x24e401c8691011e 0x1002027c0450d8e)))))) (q (q (q (q (q (w 0x16c41ae876d0c2e 0x15d424b83f9059a 0xd841a5863b0926 0x17342ce86cf074a) (w 0x1b1c49c808f150a 0xe243488b39008a 0x11601c804f0e3a 0x13e0fc889113dd)) (q (w 0x96a028c3130605 0x1dbc38a4059970a 0x4fc05a803080cf 0x11a4322806080db) (w 0x1d7c1ad88930032 0x64c2f54061970e 0x1a84631812704c2 0x68a038c32f050e))) (q (q (w 0x353404a87291c0e 0x150421686e10b6e 0x1e843a689c90ef6 0x250a03bc2870f46) (w 0x26bc0b58793017a 0x9426384c90c5a 0x16dc09b8d4d012a 0x1dc2f4842d0dc2)) (q (w 0x19142ad82870d42 0x4740e080530686 0xcc0388385016e 0x283414a863105da) (w 0x149417b85c90c5e 0x1d8c30084690b0e 0x6c70f8b870c96 0x2ce4309828f0d62)))) (q (q (q (w 0x28f40748061054a 0x1c601c8691008a 0x17bc2db86e5122d 0x98404a821d00ee) (w 0x318c2ba8ed9024e 0x283419782870d42 0x19142ad801b1c3e 0x1a4459c864b0ec6)) (q (w 0xcc2e48ced0772 0xeb412d863105da 0x3604148828b170e 0x3a403082a500e2) (w 0x1de01c8045147a 0xa1c350839d18c5 0xbb4019807709f6 0xeb4676825b0c62))) (q (q (w 0x36041c482910516 0x2e1c325876300e2 0x2ce42ad801b1c3e 0x28f40748061054a) (w 0x2a1401c8691008a 0x87470980ea808b 0x50a038c575050e 0x25e203bc01714aa)) (q (w 0x344374083808a 0x2daa043c00b000e 0x218a044cd3f13f6 0x18f2049c7fb0736) (w 0x13c0f340998626 0xc2c1888cd4809f 0x63c0cc88268163 0x2ce205bca7511ae))))) (q (q (q (q (w 0x100440240bd8d22 0x20341c788ee8183 0x35605e82a4819f 0x9bc0d482990bf9) (w 0x12d42ca804c81bb 0x3ae09988cc81c7 0xe6c41281c11051 0x7b43cf40f1872a)) (q (w 0x3c43fc40f595ca 0x385c1b082a481e3 0x1922083c71d017a 0x2e046c541178b9a) (w 0x203c10b88048237 0x83c41941238ff2 0x4b64fa8c348257 0x2f4a083c0e9020d))) (q (q (w 0xe2097c64517b2 0xa6c76641358036 0x31346ae8424827b 0x51e01b850c8287) (w 0x5260e085b70129 0x14a0a6c1c10ae9 0x53e01980538382 0x53c0a9c0b90c29)) (q (w 0x5360e0814d10e6 0x5360a681c11e91 0x53e0e085b713dd 0x1faa0aac5630a79) (w 0x1fa43eb87d302d6 0x5401c41618fce 0x2bfc1b08190802b 0x177c12e8db901ba)))) (q (q (q (w 0x70421f84e3095a 0x1e3c0ac40dd8022 0x33a401c41598fd2 0x5413c843f02df) (w 0x33841f381b482eb 0xd041d1800702ef 0x12240ab80391b72 0xfa0bec0050006)) (q (w 0x2bbc09081610a66 0xcc14f86310cda 0x23f458c403f8876 0xf1c4e1811d007e) (w 0x141a081a70006 0x440be8aff1556 0x36e41b08db90382 0x53c00a815302ea))) (q (q (w 0xc002814d0b6e 0x139c3178dc0807f 0x69c311861f0eee 0xfc57f82991556) (w 0xe40138db90682 0x54c008817502fa 0x140e085b7002a 0xa641b083c6804f)) (q (w 0x72c57880de807f 0x2c6433581b50386 0x70426386350c5e 0x36e405480050006) (w 0x2542090c5b70732 0x250a0a9c955175e 0x30442f893302d6 0x171c3c9874d13b6))))))) (q (q (q (q (q (q (w 0x1324275807d02a6 0x10ec2e7803f0242 0xe2457f81a70292 0x36e41a085b70022) (w 0xc002814d0382 0xfe01c8033004e 0x9e421f816f01b9 0x36cc00a403f807e)) (q (w 0x9e013803f04e6 0x5da01fcdb90071 0x27c00180050b6e 0x122401f83a3000e) (w 0x55c013403f804e 0x16cc022803f807e 0x37639f874a8183 0x1ec2090c3a109c9))) (q (q (w 0x10dc2c24153859a 0x7dc0b680310226 0x4840a9800704da 0x16cc2db83290216) (w 0x7e40a780a9006e 0xc60a280c10382 0xe6c14389d70021 0x71a01bc0830712)) (q (w 0x19fc5628ad90592 0x26ec16d84c70672 0x6c01f81c11b7e 0x2a6322863b0c6e) (w 0x42e15d811f1ce5 0xd8408582c70bf5 0x18dc31d8c010152 0xc00d803f0c8a)))) (q (q (q (w 0x2ec2054c0390182 0x2edc008814f0876 0x140a680c102ba 0xce44dd410b8006) (w 0x194085411386c2 0x2ea408980870f4a 0x2a426184b90e5a 0x1e404180370c8a)) (q (w 0xe400d803f029a 0x19600a80050006 0x180430184e30d41 0x21e04180650dfe) (w 0x276a018c0310291 0x2a61cd8569175a 0x101401982f51c7d 0x1ab43e4874d13b6))) (q (q (w 0xc43168e1f0ac6 0x15d4043801b006e 0x70401c86ff0106 0x16cc013403180ca) (w 0x1022013c0c10062 0x69c018c10301fe 0x1e7a01bc3411692 0x270c08187bb15ca)) (q (w 0x18d434783d902a2 0x9c23f84c3048a 0x6c01b85cd14c6 0x1572032c3410032) (w 0x6b41b189c3154a 0xd0453187a901f6 0x218a043c0090036 0x206c060c94702d6))))) (q (q (q (q (w 0x203a07dc93712aa 0xe6c078880d05aa 0x10ec07d8a330126 0x24e04a868d0d22) (w 0x24a078c45f0f21 0x4ec019805307d6 0x21c2048c35023a 0x642db81c11c36)) (q (w 0xc400d80650682 0x14e08688ca8063 0x6bc02988e5026d 0x3c8c15c845905a6) (w 0xdc2e68031048a 0x16dc00d8a630032 0xc601c80270682 0x99c029c3610019))) (q (q (w 0x298c15683870706 0x2c3a032c3430032 0xc4022802701ca 0x19415d825104ae) (w 0x90401c80310686 0xa2c0294065804e 0x193453183870706 0x21bc1a180190c76)) (q (w 0x14e013803100ca 0x130c1b080f5078d 0xe1c1c18b0f0516 0xc402280270382) (w 0x6453185cd00a6 0xc4013886f0686 0x19344e1800c80a7 0x6402986391812)))) (q (q (q (w 0x194437834314c6 0x14e01c80270062 0x1a84300826f19d9 0xa1c21d88b10152) (w 0x6c0088e1f012a 0x5401c80450b6e 0x70401885750106 0x191437f80658066)) (q (w 0x302437a8637008e 0x5423f80390062 0x13ac379404780a6 0x22c40b586ff02b2) (w 0x4414381250736 0x16dc6a684ab0066 0x6c70f862d0ac6 0x27fa043c0830072))) (q (q (w 0xce430183830712 0x1904322800b0dfe 0xbbc31d82f5059e 0x21c0598eeb056e) (w 0x18b470f89770ac6 0x173435085b70036 0x15d403c847f008e 0x14c01c80150106)) (q (w 0x34fa023c0310382 0x172417a825f18fa 0xadc37a82ef05e6 0x3c2029c6030166) (w 0x1a2414380938d1a 0x21bc07e80ff0276 0x9c3208053012b 0xe400d8083008e)))))) (q (q (q (q (q (w 0x16dc3168977010e 0x70401880150aea 0x70404a857480a7 0x2fba04ac0830072) (w 0x14c04a80a988fe 0xe400d8047004e 0x16dc3168977010e 0x70401880150aea)) (q (w 0x47c34c800c80a7 0x321407f868b0d12 0x1f1432280a910de 0x1a8404380530dfe) (w 0x15d40238045004e 0x25dc00a803900f2 0x16dc0e080310c5a 0x300400e869a80a7))) (q (q (w 0x17343228ad31486 0x11fc04a40879d22 0x6c02380271802 0x16dc0e0862d12ee) (w 0xc401c801500a6 0x99c3978e52804f 0x9c32685cb00ca 0x173474880870dfe)) (q (w 0xc403c801b00a6 0x22b2013c0150072 0x38c2018c0030166 0xe12023cca104ee) (w 0x362a029c2790236 0x1892032c5f90532 0x1172043c46d0536 0x2afa04ac41b0a6a)))) (q (q (q (w 0x69a054c245016a 0x158c2a040e58672 0x944e840f1885a 0x15a419f40f58056) (w 0x944147886481f7 0x19cc3078da681fb 0x322204dc3130136 0xf6c196410b8282)) (q (w 0x373a086c2cd04a6 0x9d41768dc9059a 0x46e07e86708227 0x1c208fcb0506ed) (w 0xff4090c12307d6 0x49612d80388247 0x22e3fb808b1249 0x217c431808110b5))) (q (q (w 0x22f2040c7fb108e 0x49c464413782d6 0x4dc4234145902e 0x10b426a8b54826f) (w 0x53667680388293 0x53e59387990b85 0x2d420a8c5e302f1 0xe20a9cd8104aa)) (q (w 0x1a6401c41578d16 0x576506803882b3 0x5863d1832f1469 0x25520b6c32518d5) (w 0x29aa0bac8410402 0x45c62a86cb0986 0xe400c80270d12 0x4060808103000a))))) (q (q (q (q (w 0x21405d81e510c5 0x2b941f28d9c822f 0xbb412f811e82ef 0x404507873705ea) (w 0x45c3d688630e1e 0x21405980bb0172 0x1f3447f88cd02ee 0x309c01c40bb804e)) (q (w 0x1eb4080c101022f 0x47e5738ebb0172 0x2b9471d80b90499 0x47c6238d9d059a) (w 0x3ac49b41778202 0x2ec08e85b3012e 0xb346ce83e302ea 0x4045e8811f12c2))) (q (q (w 0x16dc431409782ee 0xfa46ce4097812e 0x190453584fe8177 0x25cc10484d71042) (w 0x333c01187f711fe 0xbb4050805f05ea 0x309c04b892505e6 0x311c1d8886307b2)) (q (w 0x292c239405f92c2 0x4cc00d89368143 0xcbc49282090142 0x311c1d8886307b2) (w 0x1fdc12f88cd12c2 0xc13f82891526 0x17e04b805f1632 0x17c050c3e111fd)))) (q (q (q (w 0xbb413480ba80bf 0x16644a340eb988e 0x1fdc0f184d70962 0x34b44c18a730116) (w 0x100c4b98d9d0e86 0x3ac17a8023059a 0x218c04b892512c2 0x3672011cc4707b2)) (q (w 0x8241f387f71a5a 0x311c47f802303fe 0x2b92011c3e110c6 0x2b9c6ce408b816a) (w 0x27d401180b50116 0xe41ec8c4700be 0x17e62380ba8047 0x38a045c33b0071))) (q (q (w 0x1c4449b8a1f085a 0x251c46681e30036 0x1ff404289690ba2 0x3bc188883d18da) (w 0x61c15a8097124a 0x1cb205dc86303fe 0x38e12480ef1ae6 0x17a05dc3e10175)) (q (w 0xa540a6405f856a 0x17c0118c6d04d6 0x8243754023856a 0xbd40868ccd11fe) (w 0x218c05f817317a2 0x61c04b8961010a 0x1fdc15a802300b6 0x3ae05a898080bf)))))))) (q (q (q (q (q (q (q (w 0x1eb40d680bb1a41 0x25c02d805f014e 0x17e01180eb056a 0x25c02d80e31a41) (w 0x13fc02f8023056a 0x644fa8f0280b7 0x16e2004c009000a 0x25e00d805f804e)) (q (w 0x1b1c46783e901a9 0x23fc402832711de 0x23d42ad85630aca 0x29e00d88ed11e2) (w 0x22d405380cb11dd 0x20a442588f1012e 0xcda04bc01b11da 0x19943ba40a78632))) (q (q (w 0x3b042888047083e 0x9dc0d38c8719da 0x173400d80051a52 0x1dd433282ee808f) (w 0x107c15b8acf136a 0xcf403a824f0836 0x17346bd81ab06be 0x6c7428d1704d6)) (q (w 0x32fc30785ca8177 0x38e2e6801b0be2 0x41a075c2890bd9 0x1a4477c808f0a5e) (w 0x49c38b41018036 0xe2414586f90bfa 0x54c30983bd0ab6 0x1a0c1e780ef017a)))) (q (q (q (w 0xd04000832f0202 0x6e00d8019008a 0x6e00d85cf0201 0x1e7a080c2150021) (w 0x262086c3110616 0x29bc01c40998756 0x7a40938808823f 0x1a5401c41538022)) (q (w 0x5d6343803882e7 0xe20bbc6850071 0x173401c41798d12 0x6064fa803882fb) (w 0xe20c5c6910071 0xd1401c418f8d2e 0x64e52b80388323 0xe20cacb170071))) (q (q (w 0x2ef401c41979346 0x67621880388333 0xe20d1cb310071 0x1d401c41a59046) (w 0x6a6297803880eb 0xe20d6cc690071 0x301c01c41af9712 0x6de70d80388367)) (q (w 0xe20ddcd810071 0x3a4401c41bf8fa2 0x69e0d380388387 0xe20e3c3330071) (w 0x62401c41cb9ac6 0x41608280388313 0xe20e7c5f10071 0x2d3401c40db81b6))))) (q (q (q (q (w 0x75e6c1803883a7 0xe20efc1fb0071 0x2c6401c41e186f2 0x79e2e5803883c7) (w 0xe20f4cef90071 0xd5401c41f794f2 0x7f63dd803883f7 0xe2047c08f0071)) (q (w 0x3a401c41ff8cea 0x35606a803881d3 0xe202cc0590071 0x6ac01c406180c2) (w 0x2f605e80388357 0xe2098c1310071 0x50c01c40e581ca 0x41e08380388287))) (q (q (w 0xe2096c12d0071 0x361c01c4037806e 0x8267428038840b 0xe204bc0970071) (w 0x2ec01c4047808e 0x38e07180388177 0x20a00dc01b0071 0x315201ccc630722)) (q (w 0x83e00180af056e 0x84e1a38bf3034d 0x2de210aced31271 0xf8445a421789a6) (w 0x20941f58c628447 0x200445f82110453 0x31ac1f7831a8457 0x1f72118c3f318e2)))) (q (q (q (w 0x8ae11582311872 0x211a118c201117d 0x30b445a82310456 0x47c54242298452) (w 0xfa4022422b8bf6 0x207c06588488463 0x441388d711b2 0xb2411540cb86d6)) (q (w 0x8c432882cd07d2 0x344420b839e8457 0xa601489ee8463 0x8ce008810118ad) (w 0x3e441820b001d 0x23c2095c21d0255 0x8de090812b1b12 0x55a090c0110241))) (q (q (w 0xda4705811901f2 0xbfc77e40f98a6e 0x106c0d741199c0e 0x8ee2db884682af) (w 0x2bc05a81d11105 0x1c13b82aa83a3 0x9146734005800a 0x16d405a80af05d2)) (q (w 0x9dc17942478b6e 0x115c2124249816a 0x2a3c03c424f8b0a 0x1e62108423147a) (w 0x27bc051896d1105 0x3d431986d08147 0x12c24280111d8e 0xb401580030186)))))) (q (q (q (q (q (w 0x33cc013815f004a 0x3fc2888529083e 0x3d62e781ce8097 0xc4c334801d0bfa) (w 0x131c0088d2f1d8e 0xb40158003090a 0x12c56c8079004a 0x33cc013815f0186)) (q (w 0x3fc2888529083e 0x8ce01582328097 0x1b4212ac35b0345 0x4408682550c62) (w 0x18942fe80f500f2 0x31c763810d1dda 0x12c11980111a5e 0x33cc288841b0a52))) (q (q (w 0xac016802518a6 0x9c07f815f0186 0x1d52012c5b300f2 0x150c000400f801e) (w 0x13ec08e84270aaa 0x962db80248057 0x334a016c3e1050d 0x32025c07907e2)) (q (w 0x1e4005400d80f2 0x1e03c80068017 0x2b12061c0791841 0x1e466940ff80f2) (w 0x8ce03c887682bf 0xb7a12ac0790ab9 0x1e46ed425980f2 0x97603c850884b7)))) (q (q (q (w 0x228a034c07900d1 0x1e43d2426580f2 0x9be03c8d5a84db 0x79a138c0790f3d) (w 0x1e41d841e780f2 0x7603c801c84e7 0x34a13bc079138d 0x1e42ea40d380f2)) (q (w 0x35603c80d484f3 0x50a0eec07903b9 0x1e4071414380f2 0x43603c810c81c7) (w 0x93a002c0790009 0x4542e7407980f2 0x93e3618904822b 0x9ee48181330fa9))) (q (q (w 0x24120aac1551205 0xf8c13c427d8d8e 0xa064e8883d15ca 0xa04008816b100d) (w 0x223c04288d11056 0x1044206804d184a 0x2724482824f1216 0x240c0998eb50efa)) (q (w 0x12c00842818b66 0x201c1f683250082 0x81c47487e31056 0xa04106820b0402) (w 0x12e09a85b88083 0x106483804103b6 0x8064688c251209 0x241a13ec27d11a1))))) (q (q (q (q (w 0x16dc42642818416 0x53214bc0410527 0x38c12e869f01d6 0x1044268297039e) (w 0x93c485817d197e 0x802020c27d026a 0x1034026808513a2 0x274413e40e38822)) (q (w 0x2b414087e281d7 0x380c12f80e301d6 0x1f543be89c90e7a 0x240c2db884d0266) (w 0x12bc4e285e881d7 0x8063bc8a1f137e 0x104c207840d0faa 0x80212ec0411212))) (q (q (w 0x806209840f081a 0x2444776805104d9 0x9b62ad89070ac6 0x12d43b58af715d5) (w 0x104c207826d010a 0x103420882010a7a 0x101410f890684db 0xc5c18c88e90fc6)) (q (w 0x17a43008d1105ea 0x1dc43b5874d15ee 0x201c13684c9095e 0x3ac480825d024e) (w 0x104c207840d1206 0x3ae09a80411212 0x3a84483820d0525 0x12ac72380d31222)))) (q (q (q (w 0x9f41f088e90e9a 0x103420985ef0f46 0x2424075889b04c2 0x1cb4077420d8082) (w 0x83448084af0992 0x1e843b7840f15a6 0x104c13085ef04fa 0x2424075889b081a)) (q (w 0x20d43f1420d8082 0x12bc474890105fa 0xbd45d484c907c2 0x1914106829f05ba) (w 0x1e84373876f04fa 0x226c13085ef0f46 0x104c207840d01d6 0x1f8a075c0411212))) (q (q (w 0xf8441a88e905fa 0x1b9c4e982f50c8a 0x103413085ef0f46 0x83602089090826) (w 0x13c02685b31205 0x296c04280ad109a 0x10442068ad7074e 0x13615a804106d6)) (q (w 0x23a41c880d31221 0x136723804d062e 0x12ac106889b056a 0x1354483420d81d6) (w 0x1e843f1876f095e 0x18041d485e90632 0xdac209840f081a 0x87e15a80411212))))))) (q (q (q (q (q (q (w 0x17bc1b681350fa9 0x1324257876b15ee 0x1034100821f1412 0x24240758413081e) (w 0xbd47a642018082 0x1b9c3b789d3095e 0x9842f787a30f42 0x83448082011136)) (q (w 0x2424209840f081a 0x49c403420d8082 0x4d400889030faa 0xe3c0b688e8843f) (w 0x21343f18011100e 0x103c25a8dff011a 0x17bc3d0876f0712 0x1034209889b04c2))) (q (q (w 0x23a2020c0411212 0x34c488839107c2 0x83414f89011c8e 0x2402020c0eb0082) (w 0xa7c0208201009a 0x3cec13e80eb041a 0x24042d981548083 0x1044207840d12f6)) (q (w 0x29144838911121a 0x2b22026c04114e6 0x87a046c413081a 0x226c04687a10ef6) (w 0x2340e38908811b 0x236127890b06d6 0x2dac3d1874d072d 0x1044868413081a)))) (q (q (q (w 0xa2c06640d38722 0x58c0a6859b100e 0x1aa435586010ab6 0x47419781750d1a) (w 0x5f41b5837506e2 0x33639b899503f2 0x60c1b98163100d 0x74c0ba802b065e)) (q (w 0x1aa4356868d0ab6 0xdac4ca8737147e 0x180404381f902fa 0x97c0b7814d00ca) (w 0xbfc1ff8747019a 0x5f41c88041121a 0x226c48880d31212 0x1343a1402b9216))) (q (q (w 0x24441c8802b080a 0x243447482ff011a 0xae44d824f0082 0x190408f82af04b5) (w 0x6b430086130cba 0x25ec483404d82fa 0x2363d080878ede 0xae13e83e10055)) (q (w 0x274410580ad0fc5 0x11400d890701c6 0x2dac2f7891104be 0x1df43bc89c9137e) (w 0x240c2db884d04f6 0xac209840d0b66 0x336020890d1212 0x114488808d16d5))))) (q (q (q (q (w 0x2424209840f081a 0x3344808041121a 0x103c2068086811b 0x3344808041121a) (w 0x1d040d8812c810f 0x9ec426820f016a 0x21425a876b147e 0xac1b5840f13a2)) (q (w 0x4d404680cd1202 0x21c3d085ef04be 0x3cec484840d0826 0x1acc13c8d8a810f) (w 0xad40e381bf19fa 0xdac13e808d82fa 0x21c79d802b0082 0x10618982f08057))) (q (q (w 0x30c2e781a900e9 0x2b62043c1f70316 0x270a066ca0909be 0xf946d4856b172a) (w 0x27c1f480370b72 0x9c00a86c711a2 0x4d4482802b116e 0x101403581e48057)) (q (w 0x23c2035c74d1392 0x9ac02040d387c2 0x274441e827e8083 0x2b94623827081c7) (w 0x15a075c2b5107a 0x29240dd405784a2 0x11e40f081d682ab 0x58e022865704a2)))) (q (q (q (w 0x5b6147828b0375 0x32720b7c6130299 0xcc0d6c8bd155a 0x22f440681271a4a) (w 0xee41d683bd11de 0x5b40b781bb037f 0x4d449380450036 0x49c0b0817883c3)) (q (w 0x2ab440685250bd6 0x249c0198011114a 0x172445e893f026a 0x6fc0b186af024a) (w 0x180409a892702de 0x78414a8a690c3a 0x354022801b02da 0x19c206ac25104a6))) (q (q (w 0x1cec17a8a190ed2 0x33c0938375146e 0x159447788bd155a 0xeb40dd40cf901a) (w 0x186409a8927019e 0x228406a8943140e 0x1d6c25e85ec819f 0x5f40cb828916fe)) (q (w 0x58630c8135029a 0x33e49c8011019d 0x250c06781610035 0x1eac04340cf81aa) (w 0x5c440686d5084e 0x22f4264849f1272 0xc4c34e80510cda 0x281c30c88ef019e)))))) (q (q (q (q (q (w 0x4d449380d51286 0x7142c0826e810f 0x24e450389e913c2 0x36425084f0819f) (w 0x16dc0558311007a 0x2244232820313c2 0x33c49c81f9077a 0xf405580e0819f)) (q (w 0x24e410189e10622 0x7e45268609019e 0x86c49c40cf810e 0xee4205831f0fd2) (w 0x33c008880d0c12 0x6ea043c08703f2 0xee420580cf852a 0xfac02240d583f2))) (q (q (w 0x2fa06ac0d5046e 0x34bc0e881010146 0x3cc008805d05e2 0xa6c14a81850306) (w 0x4d451181930d72 0x3541de81f904a2 0x2b413b80e08147 0x12c0278311007a)) (q (w 0x552027c01103f2 0x4402783bd0156 0x2fe06a80a30b02 0x7e40e881f50e19) (w 0xadc10940d98022 0x4e41348a9d1916 0x94c09a82f115ce 0x4f40dd40e184a2)))) (q (q (q (w 0x1a7407080b501b2 0x13c1de80bf00e6 0x16040fc8011149a 0xef406780d50146) (w 0x7cc096404f81aa 0x7cc08b823e80e7 0x2b5c53482b5016a 0x8940708d1c8147)) (q (w 0x2fe128803d0156 0xfea067c2670d69 0x7bc125817b021e 0x317c051806d03ea) (w 0xa541478a490886 0x2f40dd85830536 0x94c09a81cb041e 0x4406785b704a2))) (q (q (w 0x45407e40a3877a 0x6ec2c08075052a 0xef409a80bd0316 0x28e00880a3019f) (w 0x552067c0cf0021 0x11206ac011077a 0x12fc02881d714d2 0x28c02583bd01aa)) (q (w 0x14600880cf0396 0x72c028831303bd 0x112028c011019e 0x6a40f440a387c2) (w 0x34459a40cf826a 0x20143df88b50342 0x3b6459040d191e2 0x10043a1888506e2))))) (q (q (q (q (w 0x22fc5ee85c281ab 0x10043a58a1901aa 0x67402283eb01a2 0xe241d68cef0002) (w 0x156c051804f010e 0x4d40288d690286 0x6c58d86310836 0x14940ae832f019e)) (q (w 0x3b6475940d1817a 0x9441298119102e 0x16dc4e740d58c02 0x23ec04b81a10212) (w 0x27c00080d511e2 0x28c027804507d6 0x57419786410ab6 0xbb40ce81bb0c02))) (q (q (w 0x50c0ef80d103ae 0x4d40288d690186 0x6c0678b1b0c62 0x34620d80bd0a4a) (w 0x16dc4df8ebf1cb9 0x5ac1ba885f0e72 0x259457188c9028a 0x57206ac81712a2)) (q (w 0x14fc1b984fb065e 0x54a06cca45110a 0x49c2db88131d7e 0x4d400080d9039a) (w 0x22e2079c97f05ae 0x2004541816b0476 0x1d2455080f3117e 0x69432089db0e86)))) (q (q (q (w 0x3ce09a8001008a 0x1e242db807f0b8d 0x22d40b580d91096 0x3cc47888050f7e) (w 0x4d400085c901aa 0xcc692804480ff 0x6ec1c483ad00fe 0x3442c3846308d2)) (q (w 0x189c061814303be 0x156c6b480cf0036 0x13c0438135017a 0x85a027c0a300a2) (w 0x173a028c0770b2a 0xdc04f81890ad6 0x17f203bc199026a 0x150404284271492))) (q (q (w 0x1e244e48a451836 0x1fe099826b0f26 0xac2d0859f16f9 0x1ce05a80728147) (w 0x79c41e84c30251 0x4d40e78d2319fa 0x53472a8174817b 0xcbc12f801902fa)) (q (w 0x1cdc4ca837306ea 0x1ee0e4807a8187 0x2d02068c12f0069 0xad41f481e71b9e) (w 0x16d4027801b017a 0x846e7818281ab 0x27441f481eb03e2 0x387405e802301c6))))))))) (q (q (q (q (q (q (q (w 0x35427f805b1036 0x15942b1855b0106 0x862f285b50002 0x5d403a80bb02ad) (w 0x339c13581ab02b2 0x16dc0be80bd008e 0x158c4b484ff0b6a 0x8e01085b50002)) (q (w 0xb34037405b8036 0x204c776806f80d2 0x8c027805b038e 0x16dc2ad85650042) (w 0x1ba010c5b50002 0x8e0e385b7009e 0xd642f4850300c5 0x172435b8601024e))) (q (q (w 0x1640b984a5101e 0x16d400088bf1dda 0x25342168023009e 0x6c2da8001038e) (w 0x1e5c243855e8047 0x189c2e4823d0eea 0x6cc08640598056 0x1d406f803d02a2)) (q (w 0x1dd420f80f7092a 0x16d42db86370cc6 0xf605586fb044a 0x18b43468ab10da1) (w 0x2dac4bf87c10d52 0x16e4a689551312 0x16d402d80a710d5 0x1be535862c80c7)))) (q (q (q (w 0x253421680630906 0x16401e817d041e 0x255400089490b6e 0x21aa01ec5b50876) (w 0x36c421682f50112 0x5f4318894d05de 0x2ac4aa85b50b92 0x2f431640598c82)) (q (w 0xa1401e805900c7 0xa1201ec5b50002 0x90c435405980c6 0x35cc241841900b6) (w 0x10b403785b70b6a 0xc1c044405b929a 0x16c320864510d6 0x5f4107894d085a))) (q (q (w 0xf43f580590b92 0x8c4aa8a59050a 0x401088f10ab6 0x1292010c1ff0b6a) (w 0x2c1c3008023809e 0x23c41c7894d085a 0x445f880f024e 0x134142403d8b6a)) (q (w 0x13630589510106 0x276c04183eb0255 0x1341c787b90e9a 0x1294305895105fe) (w 0x23c4407803d009e 0x10d4019855b117e 0x84008843b0002 0x1674083403d8b6a))))) (q (q (q (q (w 0x13617f84d3078a 0x20c00d80ef0249 0x180402687570c32 0x421d84350ab6) (w 0x48440280230b6a 0x4421d803d0aca 0x42ad80210066 0x16dc0dc40218b6a)) (q (w 0x245c2b185b7124a 0x42db855b0042 0xb3402b40218b6a 0x21c249801b038e) (w 0x251c40680111dda 0x8449c85630aca 0x6e2ad85b50002 0x3aa010c0d103b9))) (q (q (w 0x306c5b98085030e 0xf613a82048047 0x28a026c13500bd 0x1e2435585c306a2) (w 0x1c3c4c1844d132a 0x2dcc33380d702d2 0xac27e40578266 0x16e01585aa80b3)) (q (w 0x3b202fc02b0ea5 0xac04e40638056 0x1be0ed80b68057 0x36a017c253005d) (w 0x4341784085826a 0x1c005800e810f 0xbcc148801c800f 0x25dc316400b85e2)))) (q (q (q (w 0x76131802a801f 0xae2648a190471 0x10ea02dc48d00b5 0x23a044c135008a) (w 0x41c0c5808f81de 0x156c0278089013b 0x1d2a044c1350876 0x19147508bb10056)) (q (w 0x29e03d83c68057 0xb5408e89c30706 0x22442883eb105e 0x387c04f89270382) (w 0x1ec13c40b7826a 0xfa45d281951386 0x27c05b80150ad6 0x47a03dc1351c3e))) (q (q (w 0x21413c864d0562 0xc09a81c30412 0x7041cd85748007 0xf443740858106) (w 0x52c75780530066 0xc01081fb0dfe 0x16dc370801502fa 0x1642c78b788007)) (q (w 0x2ec42e480538992 0x39c437f86450042 0x236c00186a1085a 0x5436386e110da) (w 0x70404285750b6e 0x224026808300f6 0x13240318b5480b3 0x39c437f86451762)))))) (q (q (q (q (q (w 0x5400186a1085a 0x245447788d70736 0x1ec0e0805910fe 0x7fc02685b70106) (w 0x270c05340038112 0x15ac0be8b9500ee 0x27c0e0801500b3 0x16200ac135006e)) (q (w 0x4d401b809f0382 0x13400a800280b3 0x1e4c3a68e268007 0x19145d884c90472) (w 0x13ec0db40158736 0x1f2436c8b030d1a 0x18e1cd87350efa 0x4d401e80e50355))) (q (q (w 0x4d404d817d0b6e 0x4d40be86ef0b6e 0x74a03bc2750b6e 0xe6c02a84fb0126) (w 0x18c02c885480ab 0x255409a89290c5a 0xa1400181c111e2 0x70403840038006)) (q (w 0x6bc20d807480c7 0x1c62db813502fa 0x8dc1f580630005 0x2842001c1c10006) (w 0x7202ac13500aa 0x306c4c5819f0336 0x6b43018d0b16e6 0x250c43f88d70cb2)))) (q (q (q (w 0x318c6a6802b02d6 0x734255805500fa 0x30bc04181ff0096 0x22400181350002) (w 0x1a84061878a803b 0x49c37f801f002e 0x16dc3708c630056 0x2246178083003a)) (q (w 0x5e09a80030002 0x2dcc1a483cd1471 0x30c4f5870f084e 0x761ca812702fa) (w 0x7e3e4888b0f81 0xae11583170461 0xac02ac6030dfd 0x7c3568601014a))) (q (q (w 0x5ac46b801d00fa 0x49c044813503aa 0x5f463f401d872a 0x3c421386a1003f) (w 0xae1ca81270692 0x148433b84cb00bd 0x8e42e185db158e 0x1e243e0816506e6)) (q (w 0x1df452287010e7a 0x16dc37084290056 0x318c0938395003a 0x22400b80830aea) (w 0x2a1409a80030002 0x760be8020802f 0x34443bb84bf1491 0x28a02fc6451752))))) (q (q (q (q (w 0x176c581835708a6 0x1f040b281670b86 0x1df452287010f12 0x18e093834916aa) (w 0xcc05680b115ad 0xca03ac0810432 0x250c32c8baf0046 0x7c03e807502d6)) (q (w 0x541a483e5084e 0x734060813701ce 0x40ff80890096 0x30bc00b83c9026a) (w 0x3abc4b940158006 0x249405e80210066 0x25cc1f282588047 0x1b5402887f70992))) (q (q (w 0x5f44b4842d0292 0x233449281270046 0x8e09a8001128e 0x840198eaf1191) (w 0x2ec203ac8b9017a 0x39c4464864500a6 0x17240be88c5085a 0x21a446088b900ea)) (q (w 0x2dc2029c1350002 0x14c0738bcf0b16 0x22409a80010792 0x109c00f893e80a7) (w 0x49c073834901e2 0x8c0298915117a 0x7fc04480150b6e 0x5c1e481350002)))) (q (q (q (w 0x2b8200ac003185e 0xf3c00c8127065e 0xc61781350002 0xf844774015802a) (w 0x46ac816b0047 0x5400b81350006 0x7c1f0846080a7 0x49c1ca8063084e)) (q (w 0x8c09a80010446 0x2840ff80530b6e 0x2240018017002a 0x5c00a80908047) (w 0x179c44440158046 0x21545b98a970e1e 0x253421689170b6e 0x14fc2138597003e))) (q (q (w 0xa1436380e701f6 0x22fc09383951272 0x7fc044801512aa 0x5609a80030002) (w 0x210447f83df0105 0x5e00a821d0422 0x1c406680550d41 0x2b1c356868d0c02)) (q (w 0xac52287890f82 0xe546a685b70dc2 0xf841f58236803f 0x8a40448017003e) (w 0x81c09a80030002 0x5410e8111002a 0x34c513812a8007 0xc49c862d0d8e))))))) (q (q (q (q (q (q (w 0xfac4014003802a 0x203416a87f90d8e 0x73200ac0030112 0x16e400a8135004e) (w 0xc3fd8135101e 0x5402c8286802b 0x23401940178006 0x8440b8eaf050e)) (q (w 0x48c407808902fa 0x542db8809100a 0x2ec200fc0170006 0x205c3228ea101ba) (w 0x7c409842d00a2 0x4d4405881b0112 0x20244028123101e 0x200400a880d0b6e))) (q (q (w 0xb400b87cb0006 0xe00186f90006 0x56035825f06e9 0x62c074808f0089) (w 0x23c03040178006 0x79c0018173008a 0x4d4001804f002e 0x2a942618ae48007)) (q (w 0x7e189811a802f 0x40458886fb04e1 0xc4488135062a 0xfc400680068043) (w 0x7e4448802909b6 0xe840ec40078006 0x239a006c00304ea 0xa011c8b30196)))) (q (q (q (w 0x4cc38240298132 0x1bc013803918c6 0x12c09a8e1f012e 0x5639e8014804f) (w 0xae02084c514fd 0x9ac62c82951ca5 0x4d40be8cff03ce 0x32d42c68450805b)) (q (w 0x15c00a877d0f26 0x239c14188710266 0x236445988cf11b6 0x387c001801103fe) (w 0x63c07f4033826a 0x17c017801f020a 0x4d43e281e70626 0x1343638032803f))) (q (q (w 0x113428b805a805f 0x150465a85c708a2 0xe4400a877d0f26 0x22f40098947042a) (w 0xbc477893b1272 0x4d470f80030022 0x560268027037a 0x13c1fb83f903cd)) (q (w 0x3c09a8027002a 0x561f7800f9a9a 0x12c00a802d0af1 0x9e00780030022) (w 0xfc4116889103cd 0x2c44572815e805b 0x1c44883150202 0xc008813503f2))))) (q (q (q (q (w 0xc00f8010800f 0x3c01381c10096 0x8bc010401f802a 0x35c27087e90222) (w 0x1b1c00982151286 0x387c1fe80030022 0x8c037801f000e 0x18b409a800f0382)) (q (w 0x4409a8015005a 0x3c0ea800f0006 0xaac0f34007808a 0x9d40068029007a) (w 0x74542400f826a 0x73a009c0070b6e 0x2a00aca8502fa 0x194054805d048e))) (q (q (w 0x1dc13a810b007a 0x9ac104401d8006 0x2a1409a81ab008e 0x440098015003a) (w 0x4e00385b70006 0x56001814103d9 0xc742d8852703f9 0x3d41fb8013006a)) (q (w 0x1f141fd401d8026 0x7400980030022 0xa345f18864803f 0x92c087817b02fe) (w 0x38405a80af03ea 0x79c01483131a7a 0x88400881350f8a 0x7400f8003000e)))) (q (q (q (w 0x26e45b5401d8026 0xe4301842d0d5a 0x20c37086a10dfe 0x17240e7401f8aea) (w 0x4c2db8e1f003e 0x5400d801d026a 0x19c3d04015800e 0x172431d8b6b08e2)) (q (w 0x33fc156864d085a 0x1b8454286a10dfe 0x387c00180110106 0x4c00385b7026a) (w 0x1a43168021803a 0xc00881411bb2 0x2fa011c015000e 0x83c38c80ab021a))) (q (q (w 0x1a8437f81e7133e 0x842ba8083150a 0x41434680030022 0x7400d801f0b92) (w 0x387c00385b70026 0x18b400a8023026a 0x22440c683ef0027 0x1c00982270022)) (q (w 0x902003c0450006 0x2c089813b0166 0x27c01f8479032a 0x4d413a800d006e) (w 0xfa412a400b8006 0x1c01583e5001b 0x4e00180110096 0x1a00ac3e5000d)))))) (q (q (q (q (q (w 0x404043400d801a 0x6e0018011026a 0x13fc2b1807f029d 0x6c6a88f57079e) (w 0x23409a800104d6 0x44003804b0016 0xca400980150006 0x79a000c015001a)) (q (w 0x361f1813507ce 0x600383eb0001 0x5ec54f853100f1 0x10c0f781f50306) (w 0xaa41868db118a2 0x4d41e081e7000a 0xc008800f000e 0x17b405a8e4c800b))) (q (q (w 0x14020831314fe 0x4409a8015000b 0x3e00085b70006 0x92412681b1022d) (w 0x9cc09a81e70552 0xc0a080c88027 0x6041e982488037 0x9ac377817d0032)) (q (w 0x3c00a82730026 0x1c0018011026a 0x12000c0010b6e 0x16dc0018011026a) (w 0x27407780ce800b 0x1c000800f809e 0x6d411980308003 0x30d40bc8103004a)))) (q (q (q (w 0x73c04585cf06ce 0x66001825304ae 0x4d401b80170b9d 0x4d40f382a91156) (w 0x4c42e740178032 0x5e200ec135006e 0x60453581030d96 0x2e4261824b025a)) (q (w 0x7401885cf107a 0x1b2c0ad401f802e 0x6440d1817501fe 0xc418980490496) (w 0x13e46e04021803a 0x308c0d48585090a 0x940bb80f9030a 0xec1488235018a))) (q (q (w 0x92c02480b9018e 0x1c05e804b026a 0x8400480030022 0x74018801f017a) (w 0x440258019002e 0x5e00080070006 0x1dcc1b28c53028d 0x7ac1798179048a)) (q (w 0xd9c0d881f303e2 0x173c2b58c35056a 0xc09a81cf0116 0x78c0d882448033) (w 0x4d401b809f19b2 0x79c15488ab0006 0x8600c8273026a 0x8e2e780731079))))) (q (q (q (q (w 0x8400c82730495 0xc00880070002 0x2f40044025802e 0x6401082730046) (w 0x440038001002e 0x25422140098006 0x9a401d826500da 0x69c012813f016a)) (q (w 0x9cc01080230012 0x4d400b85b70032 0x400380030022 0x4b2000c007001e) (w 0x173c41e80b90eb2 0x1c1f580008013 0x10040078a588003 0x44003800b11e2))) (q (q (w 0x260c3a180010006 0x24a44198329111e 0x22fc42a8939026a 0x44003804b0016) (w 0x1c1f580010006 0x3e05e82848017 0x1c0018011003e 0x5e000800b0096)) (q (w 0x3a006c00d000d 0x3400e80310012 0x44025800b002e 0x2600080070006) (w 0xc00880150025 0xa12005c009000e 0x13c00d8005011a 0xc008800b04a6)))) (q (w 0x160008009000e 0xc00880070042 0x8c007400b8012 0x1400c82730002) (w 0x240018011000e 0x383e10016 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h55 h59 h61 h94 h95 h97 h109 h112 h119 h123 h125 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2076578 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3923,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z781,(R (R (R Z1629 u30 30) u31 31) u64 64),Z2647⟩,⟨⟨(R Z298 u66 66),(R Z3998 u109 109),(R Z298 u66 66),(R Z298 u66 66)⟩,Z970,(R (R Z1899 u97 97) u109 109),Z2948⟩,⟨⟨(R u65 Z449 65),Z4079,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1192,Z2068,Z3439⟩,⟨Z615,(R (R Z1389 u95 95) u123 123),Z2265,Z3729⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3942,(R u65 Z117 65),(R u65 Z117 65)⟩,Z804,(R u98 Z1740 98),Z2696⟩,⟨⟨Z329,(R Z4024 u109 109),Z329,Z329⟩,Z1025,(R u98 Z1944 98),Z3015⟩,⟨⟨Z517,Z4110,Z517,Z517⟩,Z1226,(R u34 Z2135 34),Z3500⟩,⟨Z633,Z1423,Z2331,Z3791⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3959,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 (R u65 Z862 65) 82),Z1792,Z2753⟩,⟨⟨Z350,Z4042,Z350,Z350⟩,(R u18 Z1082 18),(R u111 Z1995 111),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z544,(R Z4128 u109 109),Z544,Z544⟩,Z1274,(R (R Z2195 u47 47) u59 59),Z3613⟩,⟨(R Z695 u30 30),Z1442,(R Z2457 u47 47),Z3858⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3978,(R u65 Z237 65),(R u65 Z237 65)⟩,Z935,(R u98 Z1829 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z404,Z4060,Z404,Z404⟩,(R (R Z1154 u31 31) u55 55),Z2031,Z3333⟩,⟨⟨Z565,Z4150,Z565,Z565⟩,(R u94 (R u82 Z1325 82) 94),Z2228,Z3652⟩,⟨(R (R Z747 u31 31) u47 47),(R u126 (R u94 Z1530 94) 126),(R u98 (R u82 Z2586 82) 98),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3928,(R u65 Z28 65),(R u65 Z28 65)⟩,Z785,(R u94 Z1646 94),Z2664⟩,⟨⟨Z308,Z4008,Z308,Z308⟩,(R u82 Z997 82),(R u34 Z1910 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z459,Z4091,Z459,Z459⟩,Z1210,Z2089,Z3458⟩,⟨Z619,Z1394,(R Z2275 u112 112),Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3946,(R u65 Z127 65),(R u65 Z127 65)⟩,Z811,Z1751,(R u61 Z2705 61)⟩,⟨⟨Z333,Z4028,Z333,Z333⟩,Z1051,Z1955,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z524,(R Z4115 u112 112),Z524,Z524⟩,Z1230,(R u98 Z2151 98),Z3539⟩,⟨Z646,Z1427,Z2344,Z3816⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3965,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 (R Z900 u2 2) 18),(R Z1796 u97 97),Z2783⟩,⟨⟨Z358,Z4046,Z358,Z358⟩,(R u94 (R u82 Z1107 82) 94),Z2011,(R u126 Z3220 126)⟩,⟨⟨Z548,(R Z4133 u112 112),Z548,Z548⟩,Z1285,Z2200,Z3617⟩,⟨Z704,Z1447,Z2488,Z3864⟩⟩,⟨⟨⟨Z247,Z3983,Z247,Z247⟩,Z949,(R u98 Z1839 98),Z2904⟩,⟨⟨(R u1 Z417 1),Z4065,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1161,Z2044,Z3341⟩,⟨⟨Z593,Z4156,Z593,Z593⟩,(R u82 Z1334 82),Z2233,Z3680⟩,⟨Z751,(R u126 (R u94 Z1535 94) 126),(R (R Z2615 u55 55) u59 59),(R Z3908 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3933,Z88,Z88⟩,Z790,(R u34 (R u1 Z1668 1) 34),Z2681⟩,⟨⟨Z315,Z4013,Z315,Z315⟩,(R u82 Z1007 82),(R u34 Z1922 34),(R u126 Z2992 126)⟩,⟨⟨Z497,Z4099,Z497,Z497⟩,Z1214,(R (R Z2112 u97 97) u109 109),Z3464⟩,⟨Z624,Z1401,Z2285,Z3763⟩⟩,⟨⟨⟨Z139,(R Z3951 u109 109),Z139,Z139⟩,(R Z825 u112 112),Z1766,Z2733⟩,⟨⟨Z341,Z4032,Z341,Z341⟩,Z1059,(R (R Z1982 u47 47) u55 55),Z3117⟩,⟨⟨Z530,Z4119,Z530,Z530⟩,Z1236,(R u98 Z2158 98),Z3560⟩,⟨Z656,Z1432,(R (R Z2377 u109 109) u112 112),Z3828⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3970,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z906 82),(R u34 Z1810 34),(R u126 Z2794 126)⟩,⟨⟨Z393,Z4051,Z393,Z393⟩,(R u94 (R u82 Z1119 82) 94),Z2017,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z557,(R Z4137 u112 112),Z557,Z557⟩,(R u18 Z1297 18),(R u111 Z2207 111),Z3632⟩,⟨(R u94 Z711 94),(R (R Z1468 u30 30) u31 31),(R Z2538 u97 97),Z3881⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3987,(R Z272 u2 2),(R Z272 u2 2)⟩,Z953,Z1852,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z426 1),(R Z4070 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1180 u95 95) u119 119),(R Z2058 u112 112),Z3378⟩,⟨⟨Z597,Z4162,Z597,Z597⟩,(R (R Z1363 u31 31) u59 59),Z2242,Z3688⟩,⟨(R u111 Z763 111),(R u94 Z1540 94),Z2624,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3937,(R u1 Z100 1),(R u1 Z100 1)⟩,Z794,(R u98 Z1735 98),Z2691⟩,⟨⟨Z320,Z4019,Z320,Z320⟩,(R u82 Z1011 82),(R u98 Z1937 98),(R u126 Z2998 126)⟩,⟨⟨(R Z510 u66 66),Z4106,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1218,(R u34 Z2128 34),Z3491⟩,⟨Z628,Z1410,(R u61 Z2296 61),Z3774⟩⟩,⟨⟨⟨Z173,Z3955,Z173,Z173⟩,(R u18 (R u1 Z836 1) 18),Z1780,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z345,Z4038,Z345,Z345⟩,Z1069,(R u111 Z1986 111),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z539,(R (R Z4124 u109 109) u112 112),Z539,Z539⟩,Z1265,Z2166,Z3577⟩,⟨(R Z668 u109 109),Z1438,(R (R u111 (R Z2430 u109 109) 111) u112 112),Z3832⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3974,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z912 82),Z1824,Z2878⟩,⟨⟨Z400,(R Z4056 u112 112),Z400,Z400⟩,Z1130,Z2025,Z3321⟩,⟨⟨Z561,Z4144,Z561,Z561⟩,(R u82 Z1316 82),(R Z2220 u123 123),Z3639⟩,⟨Z719,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3899⟩⟩,⟨⟨⟨Z287,Z3994,Z287,Z287⟩,Z963,Z1877,(R u61 Z2930 61)⟩,⟨⟨(R u65 Z441 65),Z4074,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1186,(R Z2063 u112 112),Z3424⟩,⟨Z610,Z1369,Z2253,Z3721⟩,⟨Z777,(R u126 (R u94 Z1546 94) 126),(R (R Z2642 u119 119) u123 123),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3924,(R u65 Z24 65),(R u65 Z24 65)⟩,Z782,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2652⟩,⟨⟨(R Z299 u66 66),(R Z4000 u112 112),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z973 18),(R (R Z1900 u97 97) u109 109),Z2958⟩,⟨⟨(R u65 Z450 65),Z4081,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1197,Z2076,Z3445⟩,⟨Z616,(R (R Z1390 u95 95) u123 123),Z2269,Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3943,(R u65 Z118 65),(R u65 Z118 65)⟩,Z805,(R u98 Z1742 98),Z2697⟩,⟨⟨Z330,(R Z4025 u112 112),Z330,Z330⟩,Z1037,(R u98 Z1948 98),Z3071⟩,⟨⟨Z518,Z4111,Z518,Z518⟩,Z1227,(R u34 Z2137 34),Z3505⟩,⟨Z634,Z1424,Z2333,Z3792⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3962,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 (R u65 Z864 65) 82),(R Z1793 u97 97),(R Z2778 u62 62)⟩,⟨⟨Z351,Z4043,Z351,Z351⟩,(R u18 Z1083 18),(R u111 Z1999 111),(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z545,(R Z4129 u109 109),Z545,Z545⟩,Z1277,(R (R Z2196 u47 47) u59 59),Z3614⟩,⟨(R u94 Z700 94),Z1443,(R (R Z2458 u47 47) u64 64),Z3860⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3979,(R u65 Z238 65),(R u65 Z238 65)⟩,Z937,(R u98 Z1836 98),Z2897⟩,⟨⟨Z405,Z4061,Z405,Z405⟩,(R (R Z1155 u31 31) u55 55),Z2040,Z3335⟩,⟨⟨Z572,Z4153,Z572,Z572⟩,(R u82 Z1329 82),Z2229,Z3658⟩,⟨(R (R Z748 u31 31) u47 47),(R u94 Z1532 94),(R u98 (R u82 Z2587 82) 98),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3929,(R u65 Z29 65),(R u65 Z29 65)⟩,Z786,(R (R Z1657 u95 95) u128 128),Z2678⟩,⟨⟨Z309,Z4010,Z309,Z309⟩,(R u82 Z998 82),(R u34 Z1911 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z460,Z4093,Z460,Z460⟩,Z1211,Z2093,Z3460⟩,⟨Z620,Z1395,(R u61 Z2282 61),Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3947,(R u65 Z128 65),(R u65 Z128 65)⟩,Z814,Z1754,(R u61 Z2708 61)⟩,⟨⟨Z334,Z4029,Z334,Z334⟩,Z1052,Z1958,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z525,Z4116,Z525,Z525⟩,Z1231,(R u98 Z2152 98),Z3540⟩,⟨Z647,Z1428,(R Z2354 u62 62),Z3817⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3966,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z901 82),Z1799,(R u126 Z2787 126)⟩,⟨⟨Z377,Z4047,Z377,Z377⟩,(R u82 Z1109 82),Z2013,(R u126 (R u94 Z3221 94) 126)⟩,⟨⟨Z550,(R Z4134 u112 112),Z550,Z550⟩,Z1286,(R u111 Z2201 111),Z3618⟩,⟨(R u94 Z705 94),(R u61 Z1465 61),Z2513,Z3866⟩⟩,⟨⟨⟨Z249,Z3984,Z249,Z249⟩,Z950,(R u98 Z1840 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4067,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1176 u95 95),Z2047,Z3353⟩,⟨⟨Z594,Z4158,Z594,Z594⟩,Z1341,Z2235,Z3683⟩,⟨(R u111 Z754 111),(R u126 (R u94 Z1536 94) 126),(R (R Z2616 u55 55) u59 59),(R Z3909 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3934,(R u1 Z91 1),(R u1 Z91 1)⟩,Z791,(R u34 (R u1 Z1669 1) 34),Z2682⟩,⟨⟨Z316,Z4014,Z316,Z316⟩,(R u82 Z1008 82),(R u34 Z1923 34),Z2994⟩,⟨⟨Z498,Z4103,Z498,Z498⟩,Z1215,(R (R Z2115 u97 97) u109 109),Z3465⟩,⟨Z625,Z1403,(R u61 Z2286 61),Z3764⟩⟩,⟨⟨⟨Z141,(R Z3952 u112 112),Z141,Z141⟩,(R Z826 u112 112),Z1770,Z2736⟩,⟨⟨Z342,Z4034,Z342,Z342⟩,Z1063,(R (R Z1983 u47 47) u55 55),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z531,Z4120,Z531,Z531⟩,Z1247,(R u98 Z2160 98),Z3561⟩,⟨Z658,Z1433,(R u127 (R u111 Z2425 111) 127),Z3829⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3971 u109 109),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z907 82),(R u34 Z1812 34),(R u126 Z2799 126)⟩,⟨⟨Z394,Z4053,Z394,Z394⟩,(R u94 (R u82 Z1120 82) 94),Z2019,Z3317⟩,⟨⟨Z558,(R Z4138 u112 112),Z558,Z558⟩,(R u18 Z1302 18),(R u111 Z2209 111),Z3633⟩,⟨(R u94 Z713 94),(R u94 Z1478 94),(R Z2539 u97 97),Z3895⟩⟩,⟨⟨⟨Z275,Z3988,Z275,Z275⟩,Z960,Z1854,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4071,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1181 u95 95) u119 119),(R Z2059 u112 112),Z3385⟩,⟨⟨Z598,Z4163,Z598,Z598⟩,(R (R Z1364 u31 31) u59 59),Z2243,Z3706⟩,⟨(R u111 Z765 111),(R u126 (R u94 Z1541 94) 126),Z2630,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3938,(R u1 Z102 1),(R u1 Z102 1)⟩,Z795,(R u98 Z1736 98),Z2692⟩,⟨⟨Z322,Z4020,Z322,Z322⟩,(R u82 Z1012 82),(R u98 Z1938 98),Z3001⟩,⟨⟨(R Z511 u66 66),Z4107,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1222,(R u34 Z2131 34),Z3495⟩,⟨Z630,Z1413,(R Z2298 u47 47),Z3784⟩⟩,⟨⟨⟨Z175,Z3956,Z175,Z175⟩,(R u18 (R u1 Z838 1) 18),Z1782,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z346,Z4039,Z346,Z346⟩,Z1070,Z1988,(R Z3123 u128 128)⟩,⟨⟨Z541,(R Z4125 u109 109),Z541,Z541⟩,Z1268,Z2170,Z3578⟩,⟨(R Z670 u109 109),Z1439,Z2448,Z3848⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3975,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z914 82),(R u98 Z1826 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z401,Z4057,Z401,Z401⟩,Z1135,Z2026,Z3325⟩,⟨⟨Z562,Z4147,Z562,Z562⟩,(R u94 (R u82 Z1319 82) 94),Z2223,Z3641⟩,⟨Z724,(R u94 Z1527 94),(R u34 (R u18 Z2561 18) 34),Z3900⟩⟩,⟨⟨⟨Z288,Z3995,Z288,Z288⟩,Z964,Z1881,(R u61 Z2931 61)⟩,⟨⟨(R u65 Z443 65),Z4075,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1187,Z2064,Z3432⟩,⟨Z612,Z1370,Z2257,Z3722⟩,⟨Z778,(R u94 Z1547 94),(R Z2643 u119 119),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3925,(R u65 Z25 65),(R u65 Z25 65)⟩,Z783,(R (R Z1631 u31 31) u64 64),Z2653⟩,⟨⟨Z300,Z4004,Z300,Z300⟩,(R u18 Z981 18),(R (R Z1903 u97 97) u109 109),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z452 65),(R Z4083 u109 109),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1200,Z2077,Z3451⟩,⟨Z617,(R (R Z1392 u95 95) u123 123),(R Z2270 u112 112),Z3745⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3944,(R u65 Z125 65),(R u65 Z125 65)⟩,Z808,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2699⟩,⟨⟨Z331,Z4026,Z331,Z331⟩,Z1038,(R u98 Z1949 98),Z3091⟩,⟨⟨Z519,Z4112,Z519,Z519⟩,Z1228,(R u98 Z2145 98),Z3524⟩,⟨Z643,Z1425,Z2338,Z3810⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3963,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 (R u65 Z866 65) 82),(R Z1794 u97 97),(R u126 Z2781 126)⟩,⟨⟨Z352,Z4044,Z352,Z352⟩,(R u18 Z1089 18),(R u111 Z2002 111),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z546,(R Z4130 u109 109),Z546,Z546⟩,Z1280,(R u111 Z2197 111),Z3615⟩,⟨Z702,Z1445,(R (R Z2459 u47 47) u64 64),Z3861⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3981,(R u65 Z239 65),(R u65 Z239 65)⟩,Z941,(R u98 Z1837 98),Z2898⟩,⟨⟨(R u1 Z408 1),Z4062,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1156,Z2041,Z3337⟩,⟨⟨Z588,Z4154,Z588,Z588⟩,(R u94 (R u82 Z1331 82) 94),Z2230,Z3661⟩,⟨(R (R Z749 u31 31) u47 47),(R u126 (R u94 Z1533 94) 126),Z2594,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3930 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,Z787,(R u34 (R u1 Z1663 1) 34),Z2679⟩,⟨⟨Z310,Z4011,Z310,Z310⟩,(R u82 Z999 82),(R u34 Z1916 34),Z2965⟩,⟨⟨Z471,Z4095,Z471,Z471⟩,Z1212,Z2100,Z3462⟩,⟨Z621,Z1398,Z2283,Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3949,(R u65 Z129 65),(R u65 Z129 65)⟩,Z815,Z1763,Z2710⟩,⟨⟨Z336,Z4030,Z336,Z336⟩,Z1053,Z1971,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z528,Z4117,Z528,Z528⟩,Z1234,(R u98 Z2154 98),Z3542⟩,⟨Z650,Z1429,(R u126 Z2374 126),Z3823⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3967,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z902 82),(R u34 Z1800 34),(R u126 Z2788 126)⟩,⟨⟨Z378,Z4048,Z378,Z378⟩,(R u94 (R u82 Z1113 82) 94),Z2014,(R u126 (R u94 Z3222 94) 126)⟩,⟨⟨Z554,(R Z4135 u112 112),Z554,Z554⟩,Z1288,(R u111 Z2203 111),Z3619⟩,⟨(R u94 Z707 94),(R u61 Z1466 61),Z2525,Z3868⟩⟩,⟨⟨⟨Z261,Z3985,Z261,Z261⟩,Z951,(R u98 Z1841 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4068,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1177 u95 95) u119 119),Z2053,Z3359⟩,⟨⟨Z595,Z4159,Z595,Z595⟩,Z1349,Z2239,Z3684⟩,⟨(R u111 Z757 111),(R u94 Z1538 94),(R (R Z2619 u55 55) u59 59),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3935,(R u1 Z92 1),(R u1 Z92 1)⟩,Z792,(R u34 Z1723 34),Z2683⟩,⟨⟨Z317,Z4017,Z317,Z317⟩,(R u82 Z1009 82),(R u98 Z1932 98),Z2995⟩,⟨⟨Z501,(R Z4104 u109 109),Z501,Z501⟩,Z1216,Z2117,Z3467⟩,⟨Z626,Z1404,(R u61 Z2293 61),Z3765⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3953,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z827 u112 112),Z1778,Z2745⟩,⟨⟨Z343,Z4035,Z343,Z343⟩,Z1064,(R (R Z1984 u47 47) u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z532,Z4121,Z532,Z532⟩,Z1260,(R u98 Z2161 98),Z3572⟩,⟨(R Z666 u109 109),Z1436,(R u127 (R u111 Z2427 111) 127),Z3830⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3972 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z909 82),(R u34 Z1813 34),Z2802⟩,⟨⟨Z396,Z4054,Z396,Z396⟩,(R u82 Z1121 82),Z2020,Z3318⟩,⟨⟨Z559,(R Z4139 u112 112),Z559,Z559⟩,(R u18 Z1303 18),Z2211,Z3635⟩,⟨(R u94 Z716 94),(R u94 Z1479 94),(R u34 (R u18 Z2551 18) 34),Z3896⟩⟩,⟨⟨⟨Z276,Z3991,Z276,Z276⟩,Z961,Z1866,Z2912⟩,⟨⟨(R u65 Z437 65),Z4072,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1182,(R Z2061 u112 112),Z3395⟩,⟨⟨Z603,Z4165,Z603,Z603⟩,(R (R Z1366 u31 31) u59 59),Z2247,Z3716⟩,⟨(R u111 Z768 111),(R u126 (R u94 Z1542 94) 126),Z2636,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3940,(R u1 Z103 1),(R u1 Z103 1)⟩,Z796,(R u98 Z1737 98),Z2693⟩,⟨⟨Z323,Z4022,Z323,Z323⟩,Z1021,(R u98 Z1942 98),(R u126 Z3003 126)⟩,⟨⟨Z512,Z4108,Z512,Z512⟩,Z1224,(R u34 Z2132 34),Z3496⟩,⟨Z631,Z1414,Z2329,Z3787⟩⟩,⟨⟨⟨Z184,Z3957,Z184,Z184⟩,(R u18 (R u1 Z840 1) 18),Z1789,(R Z2751 u125 125)⟩,⟨⟨Z347,(R Z4040 u109 109),Z347,Z347⟩,Z1072,(R u111 Z1989 111),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z542,(R Z4126 u109 109),Z542,Z542⟩,Z1271,(R (R Z2191 u47 47) u59 59),Z3579⟩,⟨Z671,Z1440,Z2450,Z3849⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3976,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z402,Z4058,Z402,Z402⟩,(R (R Z1151 u31 31) u55 55),Z2028,Z3327⟩,⟨⟨Z563,Z4148,Z563,Z563⟩,(R u82 Z1322 82),Z2224,Z3644⟩,⟨Z735,(R u94 Z1528 94),(R u98 (R u82 Z2577 82) 98),Z3901⟩⟩,⟨⟨⟨Z289,Z3996,Z289,Z289⟩,Z966,Z1888,Z2946⟩,⟨⟨(R u65 Z446 65),Z4076,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1190,Z2065,Z3434⟩,⟨Z613,Z1375,Z2258,Z3724⟩,⟨Z779,Z1606,(R (R Z2645 u119 119) u123 123),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3926,(R u65 Z26 65),(R u65 Z26 65)⟩,Z784,(R u94 Z1643 94),Z2655⟩,⟨⟨Z307,Z4007,Z307,Z307⟩,(R u18 Z983 18),Z1905,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z455,(R Z4085 u112 112),Z455,Z455⟩,Z1202,Z2080,Z3452⟩,⟨Z618,(R (R Z1393 u95 95) u123 123),(R Z2271 u112 112),Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3945,(R u65 Z126 65),(R u65 Z126 65)⟩,Z809,Z1746,Z2700⟩,⟨⟨Z332,Z4027,Z332,Z332⟩,Z1048,(R u98 Z1950 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z522,(R Z4114 u109 109),Z522,Z522⟩,Z1229,(R u98 Z2148 98),Z3536⟩,⟨Z645,Z1426,Z2342,Z3813⟩⟩,⟨⟨⟨Z194,Z3964,Z194,Z194⟩,(R u18 Z894 18),(R Z1795 u97 97),Z2782⟩,⟨⟨Z353,Z4045,Z353,Z353⟩,(R u82 Z1103 82),(R Z2007 u119 119),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z547,(R Z4131 u109 109),Z547,Z547⟩,Z1282,Z2198,Z3616⟩,⟨(R u94 Z703 94),Z1446,(R (R Z2460 u47 47) u64 64),Z3863⟩⟩,⟨⟨⟨Z244,Z3982,Z244,Z244⟩,Z948,(R u98 Z1838 98),Z2901⟩,⟨⟨(R u1 Z414 1),Z4063,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1158,Z2043,Z3339⟩,⟨⟨Z590,Z4155,Z590,Z590⟩,(R u94 (R u82 Z1332 82) 94),Z2231,Z3670⟩,⟨(R (R Z750 u31 31) u47 47),(R u94 Z1534 94),Z2604,Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3931 u112 112),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z789,(R u34 (R u1 Z1666 1) 34),Z2680⟩,⟨⟨Z314,Z4012,Z314,Z314⟩,(R u82 Z1000 82),(R u34 Z1918 34),(R Z2990 u62 62)⟩,⟨⟨Z486,Z4097,Z486,Z486⟩,Z1213,Z2106,Z3463⟩,⟨Z622,Z1400,(R u61 Z2284 61),Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3950,(R u65 Z130 65),(R u65 Z130 65)⟩,Z820,Z1765,Z2732⟩,⟨⟨Z340,Z4031,Z340,Z340⟩,Z1058,(R (R Z1979 u47 47) u55 55),Z3111⟩,⟨⟨Z529,Z4118,Z529,Z529⟩,Z1235,(R u98 Z2157 98),Z3543⟩,⟨Z652,Z1430,(R u126 Z2375 126),Z3826⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3969,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z903 82),(R u34 Z1801 34),(R u126 Z2793 126)⟩,⟨⟨Z384,Z4050,Z384,Z384⟩,(R u82 Z1115 82),Z2016,(R u126 (R u94 Z3223 94) 126)⟩,⟨⟨Z555,(R Z4136 u112 112),Z555,Z555⟩,(R u18 Z1296 18),Z2205,Z3620⟩,⟨(R u94 Z709 94),(R u61 Z1467 61),(R Z2537 u97 97),Z3875⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3986,(R Z270 u2 2),(R Z270 u2 2)⟩,Z952,Z1850,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),(R Z4069 u109 109),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1179 u95 95) u119 119),Z2056,Z3375⟩,⟨⟨Z596,Z4160,Z596,Z596⟩,(R Z1362 u31 31),Z2240,Z3686⟩,⟨(R u111 Z759 111),(R u126 (R u94 Z1539 94) 126),(R (R Z2620 u55 55) u59 59),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3936,(R u1 Z99 1),(R u1 Z99 1)⟩,Z793,(R u34 (R Z1729 u2 2) 34),Z2690⟩,⟨⟨Z318,Z4018,Z318,Z318⟩,(R u82 Z1010 82),(R u98 Z1936 98),(R u126 Z2997 126)⟩,⟨⟨(R Z509 u66 66),(R Z4105 u112 112),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1217,(R u34 Z2122 34),Z3488⟩,⟨Z627,Z1407,(R u61 Z2295 61),Z3773⟩⟩,⟨⟨⟨Z172,Z3954,Z172,Z172⟩,(R u18 (R u1 Z833 1) 18),Z1779,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z344,Z4036,Z344,Z344⟩,Z1065,Z1985,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z536,Z4122,Z536,Z536⟩,Z1262,(R u98 Z2163 98),Z3575⟩,⟨(R Z667 u109 109),Z1437,(R u127 (R u111 Z2428 111) 127),Z3831⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3973,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z910 82),(R u34 Z1814 34),Z2859⟩,⟨⟨Z398,(R Z4055 u109 109),Z398,Z398⟩,Z1129,Z2021,Z3319⟩,⟨⟨Z560,Z4143,Z560,Z560⟩,(R u18 Z1308 18),(R u111 Z2214 111),Z3637⟩,⟨(R u94 Z717 94),(R u94 Z1481 94),(R u34 (R u18 Z2557 18) 34),Z3897⟩⟩,⟨⟨⟨Z282,Z3993,Z282,Z282⟩,Z962,Z1867,(R u61 Z2919 61)⟩,⟨⟨(R u65 Z440 65),Z4073,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1184,(R Z2062 u112 112),Z3397⟩,⟨Z605,(R (R Z1367 u31 31) u59 59),Z2252,Z3719⟩,⟨(R Z771 u95 95),(R u126 (R u94 Z1545 94) 126),(R (R Z2641 u119 119) u123 123),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3941,(R u1 Z104 1),(R u1 Z104 1)⟩,Z797,(R u98 Z1739 98),Z2695⟩,⟨⟨Z328,Z4023,Z328,Z328⟩,Z1023,(R u98 Z1943 98),(R u126 Z3004 126)⟩,⟨⟨Z513,Z4109,Z513,Z513⟩,Z1225,(R u34 Z2134 34),Z3498⟩,⟨Z632,Z1421,Z2330,Z3789⟩⟩,⟨⟨⟨Z185,Z3958,Z185,Z185⟩,(R u82 (R u65 Z859 65) 82),Z1791,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z348,(R Z4041 u112 112),Z348,Z348⟩,Z1074,(R u111 Z1993 111),(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z543,(R Z4127 u109 109),Z543,Z543⟩,Z1273,(R (R Z2193 u47 47) u59 59),Z3591⟩,⟨(R Z694 u30 30),Z1441,(R (R Z2456 u47 47) u64 64),Z3854⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3977,(R u65 Z233 65),(R u65 Z233 65)⟩,Z917,(R u98 Z1828 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z403,Z4059,Z403,Z403⟩,(R (R Z1153 u31 31) u55 55),Z2029,Z3328⟩,⟨⟨Z564,Z4149,Z564,Z564⟩,(R u82 Z1323 82),Z2226,Z3651⟩,⟨(R Z746 u47 47),(R u94 Z1529 94),(R u98 (R u82 Z2583 82) 98),Z3902⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z3997 u109 109),(R Z294 u66 66),(R Z294 u66 66)⟩,Z967,Z1894,Z2947⟩,⟨⟨(R u65 Z447 65),Z4077,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1191,Z2067,Z3437⟩,⟨Z614,Z1381,Z2259,Z3726⟩,⟨Z780,(R (R (R Z1628 u30 30) u31 31) u64 64),(R (R Z2646 u119 119) u123 123),Z3922⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
