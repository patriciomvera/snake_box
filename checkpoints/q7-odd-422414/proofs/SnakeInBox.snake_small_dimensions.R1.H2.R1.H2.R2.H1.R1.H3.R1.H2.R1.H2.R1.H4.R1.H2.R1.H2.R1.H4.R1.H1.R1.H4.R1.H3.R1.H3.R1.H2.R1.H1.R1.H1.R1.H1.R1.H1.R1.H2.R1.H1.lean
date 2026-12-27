import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 132503030833297) (lf 12617996333166656798742) (lf 3227973)) (node (lf 5570256915) (lf 9150449853405433495704) (lf 106993846205060452603936802) (lf 3375485)) (node (lf 6862900449933387776138) (lf 1630279) (lf 139104396091565) (lf 12483584058)) (node (lf 127005875314855) (lf 13893198023) (lf 16980541628) (lf 136354475212896))) (node (node (lf 13355835527) (lf 1482805) (lf 66526963769429) (lf 3408215)) (node (lf 30238247673875) (lf 35738222026797) (lf 1612345848116068390) (lf 16107307024)) (node (lf 10671579287) (lf 127007486173319) (lf 134706483716275) (lf 14631157850)) (node (lf 11879653543) (lf 16175079569) (lf 3326211) (lf 11879653543))) (node (node (lf 11476787339) (lf 1499191) (lf 14698496154) (lf 3514795)) (node (lf 7896026205551489900678) (lf 7084401006900703232156) (lf 136904835915977) (lf 10604478492)) (node (lf 123705863954577) (lf 58829174317131) (lf 139104933028083) (lf 119859250413626)) (node (lf 129204361715851) (lf 133605092925651) (lf 3260709) (lf 129204361715851))) (node (node (lf 113811198713999) (lf 35737953558553) (lf 6510338139) (lf 3482023)) (node (lf 32437539397643) (lf 11806492703664302850080) (lf 129758144512170) (lf 1294403)) (node (lf 368681) (lf 1053955576194228362) (lf 13872528070710125068344) (lf 138551351017536)) (node (lf 12684992653) (lf 6241853525) (lf 3522871) (lf 12684992653)))) (node (node (node (lf 1204363) (lf 1466419) (lf 118211594469526) (lf 3162439)) (node (lf 10403111059) (lf 1414163272303001626) (lf 128658297348258) (lf 3539325)) (node (lf 1286173) (lf 56630687948871) (lf 1135039063399170220) (lf 14631067738)) (node (lf 127005875298439) (lf 16174932173) (lf 1056863) (lf 138553901154406))) (node (node (lf 84122371432583) (lf 3825639445) (lf 66526426767385) (lf 3539287)) (node (lf 47832446984199) (lf 68723570860061) (lf 127008828350631) (lf 11678187544)) (node (lf 35736342732825) (lf 1035945575462789254) (lf 134156727763122) (lf 15704899690)) (node (lf 15637881001) (lf 1080987069563076752) (lf 3482023) (lf 15637881001))) (node (node (lf 13624500363) (lf 1396146674501828630) (lf 53332555817037) (lf 3424615)) (node (lf 48932092846101) (lf 1581215) (lf 1080992019110232232) (lf 105563585773596)) (node (lf 123705863938193) (lf 58829979607051) (lf 139104664576181) (lf 128655343566906)) (node (lf 8633913990596238000266) (lf 133605361377491) (lf 3260711) (lf 8633913990596238000266))) (node (node (lf 113811198697607) (lf 66524816023577) (lf 6376087631) (lf 3539315)) (node (lf 10404224881745549475850) (lf 581699) (lf 1941613) (lf 15033679968)) (node (lf 1482915) (lf 7315497035) (lf 136905574121656) (lf 123159127523406)) (node (lf 11745452199) (lf 14295916693) (lf 3506491) (lf 11745452199)))) (node (node (node (lf 1006706695) (lf 92487031319405306755432466) (lf 118211594469526) (lf 3359055)) (node (lf 14161240211) (lf 103916399648939) (lf 860261) (lf 3441023)) (node (lf 720662262378037388) (lf 98531217821732469624815622) (lf 132506990739632) (lf 16912449571)) (node (lf 3288670247) (lf 13893181585) (lf 8658067521) (lf 16644964472))) (node (node (lf 1138699) (lf 12148170901) (lf 12765570287955625001034) (lf 3490139)) (node (lf 118208171548823) (lf 139100906021045) (lf 127008761233574) (lf 113259898847256)) (node (lf 35736342700049) (lf 7047159881) (lf 66528306159701) (lf 16912859260)) (node (lf 58827831877675) (lf 63228026216531) (lf 3277077) (lf 58827831877675))) (node (node (lf 1171471) (lf 12416639143) (lf 68725718605853) (lf 3309929)) (node (lf 720660063086346376) (lf 1499311) (lf 59930565173323) (lf 16107405340)) (node (lf 319523) (lf 129207314784459) (lf 136905641074869) (lf 117660629778496)) (node (lf 3288702989) (lf 981902380739747986) (lf 3211569) (lf 3288702989))) (node (node (lf 11879456905) (lf 136901614297241) (lf 12987084341976450695256) (lf 3342709)) (node (lf 120407060603027) (lf 630857) (lf 13429720636300764741676) (lf 1966238)) (node (lf 98967590600866) (lf 13758980237) (lf 68727329366109) (lf 133054732320846)) (node (lf 1369121227708629008) (lf 52232775721043) (lf 3408193) (lf 1369121227708629008)))) (node (node (node (lf 4764917767) (lf 133603213631667) (lf 66526963769431) (lf 3162451)) (node (lf 99516339658901) (lf 12550758555) (lf 57731273482311) (lf 10604380176)) (node (lf 846764701413179532) (lf 118210990497927) (lf 1666395641519816754) (lf 12886327360)) (node (lf 3825606697) (lf 16175079629) (lf 3162371) (lf 3825606697))) (node (node (lf 2885902347) (lf 16443187381) (lf 120410684874907) (lf 3375457)) (node (lf 118208171532423) (lf 139101174472877) (lf 13282196222757233557544) (lf 16107372568)) (node (lf 88521357631641) (lf 13490512009) (lf 68727597867061) (lf 16107618358)) (node (lf 129204361732267) (lf 102157552558725185994768402) (lf 3522845) (lf 129204361732267))) (node (node (lf 87420906365063) (lf 100617327796375) (lf 53332555702301) (lf 3539307)) (node (lf 828750302635262088) (lf 35738222010401) (lf 1630361895557480490) (lf 1425566)) (node (lf 1368227) (lf 129206509461643) (lf 2039929) (lf 128655746220096)) (node (lf 11611234445) (lf 1744981) (lf 3359031) (lf 11611234445))) (node (node (lf 1812127763) (lf 136902151184537) (lf 12987084341976316444704) (lf 3424633)) (node (lf 120407194820755) (lf 1679561) (lf 132507057873069) (lf 1425443)) (node (lf 10846928731713944436742) (lf 1504253957890457670) (lf 14020102025498287898684) (lf 133055269191766)) (node (lf 97318524493969) (lf 47834326425623) (lf 3522881) (lf 97318524493969))))) (node (node (node (node (lf 1138823) (lf 132504104607913) (lf 12617996332616565440534) (lf 3260741)) (node (lf 5570453523) (lf 33539064487979) (lf 106994141352965631956762658) (lf 3391869)) (node (lf 8043618172539944263826) (lf 47834058006599) (lf 139104127393965) (lf 12885426211)) (node (lf 127004935774343) (lf 113813078204559) (lf 16980476092) (lf 15704342629))) (node (node (lf 11208417415) (lf 3825639475) (lf 66526426865689) (lf 3424599)) (node (lf 30238247673863) (lf 35738222026781) (lf 1612345298024710182) (lf 85772107743256)) (node (lf 10671546511) (lf 127008023044231) (lf 133605898215603) (lf 15033811040)) (node (lf 12416524455) (lf 1080987069697327304) (lf 3350935) (lf 12416524455))) (node (node (lf 13624270987) (lf 31339772796967) (lf 120410617757850) (lf 3539297)) (node (lf 7896026205551422750854) (lf 9298023808194401697964) (lf 136904835915945) (lf 10940022812)) (node (lf 123708011454623) (lf 58829979639883) (lf 136905641320661) (lf 123157785346106)) (node (lf 129205167022219) (lf 118211795902611) (lf 3309861) (lf 129205167022219))) (node (node (lf 113810124955787) (lf 66524816023607) (lf 6510338135) (lf 3359091)) (node (lf 50031738724379) (lf 12953559201) (lf 1062978719843958954) (lf 13825720398)) (node (lf 434217) (lf 1053962173263995018) (lf 13872528070709319761976) (lf 14630469699)) (node (lf 15906349229) (lf 5973385237) (lf 3359035) (lf 15906349229)))) (node (node (node (lf 1335435) (lf 63225878470707) (lf 14430126230) (lf 3211591)) (node (lf 12013723795) (lf 1414163272302936090) (lf 133056343859362) (lf 3359103)) (node (lf 85837127663781805736280084) (lf 47834057990151) (lf 16175177961) (lf 15435874339)) (node (lf 6715398561535624495238) (lf 13893214353) (lf 25636634718) (lf 16108044394))) (node (node (lf 92919001391241) (lf 7852204085) (lf 1794139) (lf 3359067)) (node (lf 10256777027746147745798) (lf 68723839311925) (lf 127558852821190) (lf 100065759117336)) (node (lf 35736342732817) (lf 1646665) (lf 133605831098546) (lf 1966254)) (node (lf 15637749897) (lf 1728595) (lf 3547567) (lf 15637749897))) (node (node (lf 7453250302387237781643) (lf 1396146674501730326) (lf 68725987057755) (lf 3457383)) (node (lf 88520954929301) (lf 1532087) (lf 1117020816129196200) (lf 113260167282716)) (node (lf 123708011454621) (lf 99740291233316286277107722) (lf 134706483601589) (lf 16107651130)) (node (lf 1417261) (lf 120410953375891) (lf 3309863) (lf 1417261))) (node (node (lf 113811198828687) (lf 136901614297269) (lf 6376054863) (lf 3178869)) (node (lf 10404368996933625331722) (lf 614467) (lf 68726792478797) (lf 1294437)) (node (lf 1417385) (lf 7315628109) (lf 16712106168) (lf 126457662455886)) (node (lf 792729753094504590) (lf 16443416725) (lf 3522875) (lf 792729753094504590)))) (node (node (node (lf 1543626759) (lf 133602945179827) (lf 53332287348821) (lf 3408207)) (node (lf 14161436819) (lf 103916399583387) (lf 893029) (lf 3473791)) (node (lf 846764701413228692) (lf 118211393167559) (lf 1990771) (lf 16912769148)) (node (lf 3825541159) (lf 16175079631) (lf 8658034785) (lf 16913399932))) (node (node (lf 1812062219) (lf 16443154611) (lf 12765570287955625000986) (lf 3244381)) (node (lf 118207768879239) (lf 139100906021037) (lf 1908841) (lf 117657945423896)) (node (lf 53328528744465) (lf 12101532535098123534344) (lf 66528306159669) (lf 105565330604086)) (node (lf 58827831861259) (lf 50033618214931) (lf 3162391) (lf 58827831861259))) (node (node (lf 43431850270731) (lf 12416639127) (lf 68725987057749) (lf 3342697)) (node (lf 828750302635278484) (lf 1499295) (lf 1630362445917470794) (lf 138548935098396)) (node (lf 352291) (lf 120410282221707) (lf 1117027414004367540) (lf 119859653066816)) (node (lf 7315365933) (lf 1089988771796639890) (lf 3162419) (lf 7315365933))) (node (node (lf 11879587985) (lf 136902151184565) (lf 106390194929471084095537184) (lf 3252619)) (node (lf 102814874558603) (lf 696393) (lf 13429788191944442740780) (lf 16241639538)) (node (lf 1368103) (lf 1941709) (lf 14020102025498824900700) (lf 138552290541646)) (node (lf 106114751783085) (lf 48934106587159) (lf 3440961) (lf 106114751783085)))) (node (node (node (lf 10134560903) (lf 133602945163411) (lf 53332287348761) (lf 3277139)) (node (lf 117108525703317) (lf 102816351084699) (lf 57731273252903) (lf 11678122000)) (node (lf 88521357615255) (lf 127007083520135) (lf 1666395641519685682) (lf 1425475)) (node (lf 7046832169) (lf 16174915729) (lf 3187075) (lf 7046832169))) (node (node (lf 10403029131) (lf 16443220149) (lf 14698561738) (lf 3408225)) (node (lf 118209782210711) (lf 139101174472861) (lf 136905372803303) (lf 133051108442136)) (node (lf 123705863954589) (lf 1908937) (lf 112434528969722038816768052) (lf 136351656640566)) (node (lf 129205167038635) (lf 102158438002440724053245970) (lf 3178789) (lf 129205167038635))) (node (node (lf 96216999387271) (lf 1515577) (lf 68725987057693) (lf 3309933)) (node (lf 1269787) (lf 11806492703664571351088) (lf 130307900334283) (lf 12215107638)) (node (lf 1400995) (lf 129207314768011) (lf 66528306077785) (lf 16107700288)) (node (lf 15906218155) (lf 5973385299) (lf 3408183) (lf 15906218155))) (node (node (lf 3422740499) (lf 136901614182553) (lf 1843360) (lf 3449251)) (node (lf 120407194820747) (lf 1745097) (lf 139104127639757) (lf 1425571)) (node (lf 10847144904496058220550) (lf 1504253957890457614) (lf 139104664527037) (lf 138552827412566)) (node (lf 132503030849705) (lf 12617996333166656897094) (lf 3547567) (lf 132503030849705))))) (node (node (node (node (lf 1204359) (lf 132503030800529) (lf 118211661586583) (lf 3293509)) (node (lf 12013707411) (lf 32439015923739) (lf 106994141370980030466244642) (lf 3416479)) (node (lf 8043618172539944263818) (lf 56630151028807) (lf 1080994218401956012) (lf 13825761358)) (node (lf 127005875364007) (lf 113813011087502) (lf 139104597409980) (lf 1966181))) (node (node (lf 13355901063) (lf 7852171315) (lf 66526963769417) (lf 3473751)) (node (lf 47832447000599) (lf 68723839311931) (lf 128108608643271) (lf 10604445720)) (node (lf 720663361889681550) (lf 963883583378350214) (lf 134156727894226) (lf 1425509)) (node (lf 15637749927) (lf 1008919579920498832) (lf 3416479) (lf 15637749927))) (node (node (lf 11476885643) (lf 31339772698647) (lf 120410617757850) (lf 3162467)) (node (lf 1253401) (lf 1581239) (lf 136905372803273) (lf 11678220316)) (node (lf 88521223381137) (lf 50033081278475) (lf 136905641320629) (lf 12483076154)) (node (lf 6862972516324592599178) (lf 133605361361107) (lf 3326245) (lf 6862972516324592599178))) (node (node (lf 113811198697611) (lf 66524279136281) (lf 6510338127) (lf 3391859)) (node (lf 50031738707987) (lf 12953526433) (lf 129758144315562) (lf 14362591318)) (node (lf 10773348927599370633250) (lf 1679437) (lf 136905641238713) (lf 1966147)) (node (lf 15906218125) (lf 7852499029) (lf 3391803) (lf 15906218125)))) (node (node (node (lf 1335443) (lf 63225610002451) (lf 118211594469526) (lf 3424585)) (node (lf 14161207443) (lf 1414162721943142426) (lf 133056612294818) (lf 3383707)) (node (lf 85837127663781805736280076) (lf 56630151012359) (lf 16175177905) (lf 1966115)) (node (lf 8486322021408760414342) (lf 15101190345) (lf 8658067577) (lf 138554169589866))) (node (node (lf 110511187435657) (lf 12416622771) (lf 51133398278219) (lf 3391835)) (node (lf 118207768879251) (lf 68723839311917) (lf 127558852821158) (lf 102264782405656)) (node (lf 53328528777233) (lf 5973286983) (lf 2007157) (lf 16241770610)) (node (lf 8560118009301034123400) (lf 50033618231379) (lf 3383707) (lf 8560118009301034123400))) (node (node (lf 86321394720907) (lf 1396146124410372118) (lf 53332555816989) (lf 3506535)) (node (lf 84122774184073) (lf 1532079) (lf 1117024664621220008) (lf 117658213859356)) (node (lf 123708011454617) (lf 120410416455883) (lf 139104933028053) (lf 138550948364346)) (node (lf 3288703019) (lf 133605092909203) (lf 3244331) (lf 3288703019))) (node (node (lf 7600770206283894702214) (lf 136902151184567) (lf 1843297) (lf 3277173)) (node (lf 120407194837147) (lf 680003) (lf 68726792478765) (lf 15436333158)) (node (lf 1482921) (lf 1679563) (lf 16712007864) (lf 128656685744206)) (node (lf 1450033) (lf 134154714497172) (lf 3350935) (lf 1450033)))) (node (node (node (lf 4764852231) (lf 133603213615283) (lf 66526426882133) (lf 3457359)) (node (lf 10182981059645284720658) (lf 12550824107) (lf 958565) (lf 3506559)) (node (lf 846764701413228684) (lf 127007486189767) (lf 64329148555347) (lf 12215238710)) (node (lf 2751782921) (lf 15101190289) (lf 8658034753) (lf 2751782921))) (node (node (lf 2885804043) (lf 12685090997) (lf 12765570287955624935450) (lf 3342685)) (node (lf 118209782161559) (lf 139100906021021) (lf 66527500755017) (lf 119856968712216)) (node (lf 53330676293657) (lf 1646791) (lf 68727329415221) (lf 113261912113206)) (node (lf 10994520700901422022666) (lf 63227757748243) (lf 3277083) (lf 10994520700901422022666))) (node (node (lf 96216999387275) (lf 101717107859607) (lf 53332555767837) (lf 3391851)) (node (lf 828746454143238280) (lf 1433759) (lf 1630362445917470762) (lf 1294371)) (node (lf 417827) (lf 129207314800843) (lf 1135041812513849524) (lf 123158187999296)) (node (lf 11879686315) (lf 1089990970819895442) (lf 3277107) (lf 11879686315))) (node (node (lf 6493974569610265067656) (lf 136901614280857) (lf 12987084341976450695200) (lf 3375481)) (node (lf 120407060603019) (lf 696397) (lf 139104396091627) (lf 16644292728)) (node (lf 56628540153895) (lf 1679501) (lf 14020102025498824900668) (lf 123159664394326)) (node (lf 97318524526737) (lf 52232775720983) (lf 3473729) (lf 97318524526737)))) (node (node (node (lf 11208302727) (lf 133603213598867) (lf 66526426882121) (lf 3342675)) (node (lf 954862087519248530) (lf 1548349) (lf 1612345848116297798) (lf 102264245534736)) (node (lf 10805829787) (lf 127008023109831) (lf 1666395090623021106) (lf 13825851470)) (node (lf 7046897705) (lf 16175079625) (lf 3260675) (lf 7046897705))) (node (node (lf 13624254603) (lf 16443154581) (lf 120410617757850) (lf 3440993)) (node (lf 6715326495144419672198) (lf 139100905971869) (lf 132506789404873) (lf 136349643374616)) (node (lf 106113677910169) (lf 1663051) (lf 112434676543674628493180980) (lf 105565599039546)) (node (lf 129204227498123) (lf 102158438020455122562727954) (lf 3195173) (lf 129204227498123))) (node (node (lf 113809185431687) (lf 35737953558581) (lf 68725718491165) (lf 3342701)) (node (lf 32437539397651) (lf 11806492703664571351072) (lf 130307900137643) (lf 12483543098)) (node (lf 1466531) (lf 1053962173398221003) (lf 13872528070710125199448) (lf 133053792796736)) (node (lf 12685025453) (lf 6241820755) (lf 3424567) (lf 12685025453))) (node (node (lf 5570224147) (lf 7084382990303170461848) (lf 1859683) (lf 3187075)) (node (lf 120409073901723) (lf 1745101) (lf 139104127639725) (lf 12215148598)) (node (lf 96218610196615) (lf 1504253957890424846) (lf 16980541676) (lf 16107913306)) (node (lf 132503030849681) (lf 103366625961301253300994070) (lf 3178821) (lf 132503030849681))))) (node (node (node (node (lf 1335431) (lf 8855301943827363070096) (lf 14430126278) (lf 3342661)) (node (lf 14161191059) (lf 1414163272303001642) (lf 133606435250403) (lf 3506557)) (node (lf 8043618172539877081226) (lf 56630687899719) (lf 1135037413930401964) (lf 14630469667)) (node (lf 127005338427527) (lf 15101190349) (lf 139104597409980) (lf 16108011622))) (node (node (lf 13356032135) (lf 4094107701) (lf 66526963769369) (lf 3490135)) (node (lf 47832446984211) (lf 68723570860077) (lf 128108608643239) (lf 10939990040)) (node (lf 1318945) (lf 1035941177416278150) (lf 134156727894194) (lf 15436464230)) (node (lf 12416589993) (lf 1080977173958426768) (lf 3449251) (lf 12416589993))) (node (node (lf 13624369291) (lf 1396146674501828646) (lf 53332555817045) (lf 3309923)) (node (lf 31338296188951) (lf 1581231) (lf 136905372803241) (lf 102265050841116)) (node (lf 123705863938201) (lf 58829174300683) (lf 139104664576213) (lf 126456320278586)) (node (lf 8633913991695816810658) (lf 133604958691475) (lf 3162407) (lf 8633913991695816810658))) (node (node (lf 113810124955783) (lf 66524816023605) (lf 6376087639) (lf 3424627)) (node (lf 50031738707979) (lf 106115557171361) (lf 129207784521898) (lf 14631026778)) (node (lf 1417379) (lf 6241755211) (lf 16712106216) (lf 117661569302606)) (node (lf 11879702699) (lf 16443416787) (lf 3440955) (lf 11879702699)))) (node (node (node (lf 89070240874630) (lf 92487031301390908245950482) (lf 14430027926) (lf 3244363)) (node (lf 12013756563) (lf 12685107379) (lf 827491) (lf 3408255)) (node (lf 88521223397525) (lf 98531217785703672605851654) (lf 16175145137) (lf 16241680498)) (node (lf 1384489) (lf 16174932169) (lf 8658067553) (lf 16242311282))) (node (node (lf 900812294115631238) (lf 12685058227) (lf 51133398278171) (lf 3440987)) (node (lf 87421443301511) (lf 68723839311901) (lf 127558852591782) (lf 105563317338136)) (node (lf 53330676293661) (lf 7047028807) (lf 68727597867123) (lf 16644423800)) (node (lf 1400875) (lf 63228026200147) (lf 3457297) (lf 1400875))) (node (node (lf 918828891648401546) (lf 12416639155) (lf 68725718605901) (lf 3211625)) (node (lf 101715631349911) (lf 1532063) (lf 1925227) (lf 123155772080156)) (node (lf 8265006124671624773776) (lf 129206509478091) (lf 139104933028021) (lf 113262583201856)) (node (lf 7315234859) (lf 133605361344659) (lf 3309867) (lf 7315234859))) (node (node (lf 10035244966473436872712) (lf 136901614297257) (lf 53332555800609) (lf 3309941)) (node (lf 102814874558611) (lf 811075) (lf 59930564993069) (lf 15704768618)) (node (lf 1482925) (lf 15906480331) (lf 2072701) (lf 16107814990)) (node (lf 35737416572945) (lf 1761367) (lf 3375425) (lf 35737416572945)))) (node (node (node (lf 2617434119) (lf 133602810945683) (lf 53332287348809) (lf 3490127)) (node (lf 86321931657363) (lf 12550824091) (lf 1892455) (lf 3539327)) (node (lf 846763051944411276) (lf 127008023060679) (lf 1666395641519816786) (lf 12483674170)) (node (lf 7046766631) (lf 16174932113) (lf 8657838145) (lf 7046766631))) (node (node (lf 5033287691) (lf 12416622741) (lf 12765570287405265141786) (lf 3318163)) (node (lf 118208171532435) (lf 139101174472885) (lf 13282128667113555558440) (lf 123155503644696)) (node (lf 53330676293649) (lf 15638012103) (lf 68727597867093) (lf 117659958689846)) (node (lf 10994736873683535806474) (lf 63228026183699) (lf 3293467) (lf 10994736873683535806474))) (node (node (lf 113809185431691) (lf 12282388631) (lf 68725987057741) (lf 3457387)) (node (lf 828750302635278472) (lf 864793395251757214) (lf 1630362445917274154) (lf 1335454)) (node (lf 811043) (lf 120410416439435) (lf 1135043461982617780) (lf 126456722931776)) (node (lf 12684992683) (lf 1089990970954113170) (lf 3326259) (lf 12684992683))) (node (node (lf 5570207763) (lf 136902151184553) (lf 12987084341976450662432) (lf 3408249)) (node (lf 120409073885339) (lf 11953940565911115726914) (lf 132507057873101) (lf 16912728188)) (node (lf 56628540137479) (lf 1695823) (lf 14020102025498824769596) (lf 16107880534)) (node (lf 132503030849709) (lf 52232641470487) (lf 3506497) (lf 132503030849709)))) (node (node (node (lf 10134610055) (lf 6863008549520194945170) (lf 66526426882073) (lf 3359063)) (node (lf 1237015) (lf 35738222026805) (lf 1612345848116297766) (lf 113259361976336)) (node (lf 10805829783) (lf 118211393151111) (lf 134706483716307) (lf 14362722390)) (node (lf 7046766601) (lf 16174882961) (lf 3293443) (lf 7046766601))) (node (node (lf 10403045515) (lf 9002857885867424759956) (lf 14698561690) (lf 3490145)) (node (lf 7896026205551489900690) (lf 139100905906333) (lf 132506789404841) (lf 138548666662936)) (node (lf 123705863954585) (lf 50033081294923) (lf 112434676557187076642734132) (lf 113262180548666)) (node (lf 129205167055019) (lf 120410953392339) (lf 3227941) (lf 129205167055019))) (node (node (lf 113810124972175) (lf 35737953558569) (lf 105181121517887267174711324) (lf 3285391)) (node (lf 50029725442067) (lf 11806492703664571285536) (lf 129758144512202) (lf 12886196288)) (node (lf 1859747) (lf 981897982156300426) (lf 13872528070710125199416) (lf 136352327729216)) (node (lf 15906250925) (lf 7852433491) (lf 3506487) (lf 15906250925))) (node (node (lf 3422773267) (lf 9150449853405433594008) (lf 63229100089443) (lf 3219847)) (node (lf 120409073868939) (lf 14228750536) (lf 139104396091597) (lf 12482723875)) (node (lf 127005338443943) (lf 12322848423038629232654) (lf 139104597409980) (lf 16107962464)) (node (lf 132504104607917) (lf 12617996333166656897046) (lf 3195205) (lf 132504104607917))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe123cac3c9080d 0x1a342f74797866a 0x17e62d585f88f33 0x17cc3cdc67b0cf1) (w 0x1e7e24384aa8f3b 0x1e8633c867b0c79 0x1a2c2c547a388ee 0x1a3433a47a58b5a)) (q (w 0x1ea6346868a8f4f 0x11dc3d5c58b0c72 0x1ebe34685e28f5b 0x192a3d8c13708ed) (w 0x1ece25185a98b52 0x162c3d4c7a90ce9 0x1e9e3d385d88f6b 0x13323dbc3550875))) (q (q (w 0xe4417f47b9834a 0x1a542c5438b8716 0x1eee18083848723 0x6fe36c81bf0db9) (w 0x1b9a3dec0b3081d 0x3a3dfc6e908c2 0x174a3e0c15d043a 0x98c12345d38cfa)) (q (w 0x1f1615282da8f87 0x103a3e3c2390aad 0xe2417f47c9866a 0x1f36116821e8f97) (w 0x1b623e7c7af0bdd 0x1ba23e8c2c9058e 0x16b434047d3828e 0x1f5e320863e8fab)))) (q (q (q (w 0x1b7a3ecc6610c29 0x185a3edc6e90b2e 0x169c2ee46178c82 0x1a0c34285f08b4f) (w 0x1f7623386e68bbb 0x1f7e07880f5001d 0x18e43f0c68d0c55 0x179634285e48fc7)) (q (w 0x1f7e38087df0e81 0x3bc0798709001d 0x1a02077c7df01ee 0x1c0400740f38fc2) (w 0x16c432f85c08e03 0x162a04ac09502ca 0xd3422045b18d22 0x119423587748e13))) (q (q (w 0x1da403587228eeb 0x1d9c035871e8fbf 0x40a3efc7df08c6 0xbfa081c1050012) (w 0x11ac3724105870e 0x1a342ec47e58dc6 0x1f9e3ce85608bb3 0x92c3f4c5d90bdd)) (q (w 0x1fb633d86228fd7 0x19d43f7c68d0c3d 0x1bf637e800e8fe3 0x18e23f9c4a30dd9) (w 0x1a1434147f58fde 0x1fe62fe82f68fef 0x1712389c71302e1 0x15aa2d1c1650b46))))) (q (q (q (q (w 0x118c37445c58a82 0x1ff620283848ff7 0x149a3ffc08f001d 0x121c27048018a82) (w 0x201623184749007 0x18e4403c68d0c21 0x202e342862c9013 0x203636f85950de9)) (q (w 0x203e3b983930f25 0x12ba408c5410acd 0x1892409c17f097e 0x96c2b548158b52) (w 0x1f763ee86e4902f 0x1b4a40cc3570875 0x1a2a369c2a50546 0x1e662c582df0f32))) (q (q (w 0x206e36282af0e61 0x3a40ec6fb001d 0x1fec37247058e0a 0x207e23f86ee8ff7) (w 0xf0c20548218de6 0x144419d84ca9047 0x1a5632086948997 0x209602384e50919)) (q (w 0x209e38f84190e5d 0x20a60eb81e309c9 0x20ae17d82fd0751 0x9fe140816d04fd) (w 0x198a140c67b0ccd 0x177416e46678d1a 0x20be2ee8576905b 0x176a418c3bf05fd)))) (q (q (q (w 0x198a419c6650d0a 0x1e8423c47d58faa 0xb743e7828888f3 0x20d633e85988f43) (w 0x1bd241bc4270ac1 0x1a1433248398a5e 0x15841fa82489077 0x16b42d286750bb6)) (q (w 0xfd62c486630cca 0xfc412487a70ac1 0x16241fa851b07ee 0xfd641c86f687e3) (w 0xfde2cd85990001 0x158a194c3350651 0xe122ccc24b0f4e 0x98c35e43298652))) (q (q (w 0x98c38c459b84c2 0xe3c17f45a58e2a 0x16ae2d585ea8cc7 0x109c23c8265106d) (w 0x122e0af848a88f3 0x199614487af0d01 0x1e9e022804709cd 0xe12332c6650aed)) (q (w 0x14bc1f8483786aa 0x20f627a84e09073 0x20fe37484650dc5 0x1e82420c52d0af9) (w 0x16023d0c5890546 0x15f2421c52d053a 0x82c3d0484589ea 0x211e13186de8f43)))))) (q (q (q (q (q (w 0x92236bc6d7001d 0x2102424c2dd0fd2 0x1602420c51709d2 0x198432b484b8a5a) (w 0x160c11d857c8caf 0x213e1058288909b 0x1952428c4e90af9 0xf9c1e946558d0a)) (q (w 0x2156286850490a7 0x134a42bc5ab050d 0x19f430c485989d2 0x207242dc5fd0c33) (w 0x1d7a033c06700d6 0xb5438c485d84ca 0xf24222485f8dbe 0x218e33d864890c3))) (q (q (w 0xbfa432c31d0709 0xaa436448678626 0x8c013840890d3 0x21ae044840a8813) (w 0x1042103c16f040d 0xcd417f486d863e 0x1552437c40f06da 0x21c62b3856d0472)) (q (w 0x21ce3ab847f0eb1 0x134a43ac381080d 0x47c23d48419082 0x21e6296856690ef) (w 0x132243dc22d04f9 0x21f62b3856b0352 0x41243fc18b0959 0x1a9c0074105871a)))) (q (q (q (w 0x16b434085788d4f 0x441a85fc8b5b 0xe7417f45fd85ee 0x1c74235871e906b) (w 0x1ddc235876e9103 0x22162d582889107 0x119e38f84670e41 0x221e38a82610d51)) (q (w 0x222638e84650e45 0x1102445c3c90815 0xf1421f488d86a2 0x159c0d4856a911f) (w 0x22462c087308353 0x1582254c4a90915 0x14bc3d4c58b0f52 0x22563d584729127))) (q (q (w 0x162c218880b0d1d 0x11842c7844b112f 0xcfc1a285fc9133 0xcec19a84ae868b) (w 0x22760f1857c9137 0x10fc21d804706c1 0x164415782dc86c3 0x16543f382dc913f)) (q (w 0x11ec0a483a68fcf 0x1472450c2fd05f6 0x18aa451c4d9050a 0x1572452c4310b5a) (w 0x12ac29284b30a5a 0x22a61018510914f 0x1004455c7f508ed 0xecc1d685fc915b))))) (q (q (q (q (w 0x22c6349858a915f 0x20d2325c64b0cc2 0xefc1af48358732 0x112c21a48b385fe) (w 0x5c427c84cc916b 0xde245bc54b0a86 0x1b12404c4771012 0x13d439848b98136)) (q (w 0x22f627c81709177 0x15ac0d4887d045a 0x163445d872a917f 0x230625f84ac9177) (w 0x45c36248c38302 0x15cc2ba8451053a 0x162c34a8626918b 0x231e347858a8d2b))) (q (q (w 0x1cc415ac2b50d89 0x2244464c44b089a 0x27c06948918896 0x112c44a48cb8d52) (w 0x1a0c342868e919b 0x181c17b48cf8b16 0x234606986a88c0f 0x100412d80c7024e)) (q (w 0x18ec310856108e6 0x15cc34186850cee 0x151c1f587310896 0x1a042ba44738a5a) (w 0x60c46046218d1a 0x12b20c1c1710a12 0x5ac45b84ab004e 0x14942a585470306)))) (q (q (q (w 0x1caa31dc2fd090e 0x234e39188c18726 0x2ee20580bb0db1 0x1aa2325c64b0939) (w 0x22f443e48d5816a 0x15aa45ec2150352 0x22f645e88d78f9a 0x150c294840b0116)) (q (w 0xb742ee857891b3 0x1c622eec2a5026a 0x8c41f648db8fa2 0x177438b48dd843e) (w 0x112c16482cf0e32 0x99439584f50e62 0x13a436c80b10d52 0x1b622eec40b0e2a))) (q (q (w 0x177439748df8162 0x1c8405d86fb11b2 0x142c2b340bb91a6 0x23662a1887d0bbb) (w 0x1c64470c2a50e2d 0x238e36c87d1059e 0x18fc32086870af2 0x1cc4225868788e2)) (q (w 0x209c274872b09ea 0x2ec23388d311b2 0x12cc2b340bb8e42 0x19ec32488d3893a) (w 0x14a246cc58b0d22 0x239637d8543117e 0x16b2473c6410c4d 0x1c6438b868b054a))))))) (q (q (q (q (q (q (w 0x1b643e882cf0b16 0x1cc422584690b5b 0x23a6274872b09ea 0x1f02475c2d30db1) (w 0x114436248ed8386 0x1b6423d85ad0276 0x11a427485470e62 0x221434b48ef8e3a)) (q (w 0x162c2d6842f054a 0x189c16783fb0e2e 0xe4427a86410e62 0x1b643e887190e56) (w 0x13a447785290412 0x1c9c38e830908d2 0x1a2c15286208c4f 0x1c8a310c58b0e32))) (q (q (w 0x101c38f88e90c4e 0x1c8405d871d064e 0x23be09f86d8910b 0x22e41f648f188f6) (w 0x1aa2479c4511173 0x2214478c41f11e2 0x239447487230e5e 0x1c7419384070e3e)) (q (w 0x1a5a05dc7210176 0x162c14688858b56 0x2ee21d80ba91cb 0xc9c0458359001d) (w 0x93247ac4070816 0x1c54239849b07f2 0x86c045855d0862 0x3c33b85db0c56)))) (q (q (q (w 0x1a041ac86850d1a 0x23a42b9871d0d06 0xcf427486fb0896 0x1cbc29582090a5a) (w 0x14942a387310a86 0xb3c36c467789b6 0x113c00988ae91d3 0x10041fd837f096a)) (q (w 0x188c30a855d0ae6 0x19ec33086750d02 0x1a2c34886930d1a 0xd7c018858b0612) (w 0x19dc39188c10e3a 0x13a439286f90e36 0x1cbc296833d05fa 0x1cc439087270a86))) (q (q (w 0x113e26d85250a8e 0x114434686810ae5 0x45c2c586c50d16 0x142404781e303ca) (w 0x1bec1ac8393001e 0x231233bc73109d2 0xd7c01e8047119e 0x113c41387230cee)) (q (w 0xbf4274872108ce 0x1cc41f5852d0a56 0x136c29285430a8e 0x1ffc21f444f8e3e) (w 0x14ac47a844f06b6 0x2ee05d84db0df6 0x1a5c227c5fb0bc1 0x9942f0c58b0492))))) (q (q (q (q (w 0x942054677814a 0x1eac23848f7880e 0x189a47dc44b11f3 0x119c47d87231182) (w 0x2ec39088f70e3e 0x150c37d88bc8c4f 0x23f4138856a91fb 0x106c2a186a90a52)) (q (w 0x23dc38f8005104e 0x23c439748fd8176 0x23c247fc54311e3 0x1bec47f8529117a) (w 0x2ec47b871f000a 0x189c47588fd0e46 0x8bc475821e8c4f 0x1437d8581051e))) (q (q (w 0x1cc405d85470a52 0xaa4144428f8c4e 0x22f621d828e8c4f 0x1c5c10f82c50c41) (w 0x1cc444086fb052e 0x14b42a5854711ee 0xd54292852b111e 0x13a414788bd09b6)) (q (w 0x87a05dc0bb000a 0x23b428481711186 0x1c52147c48703b6 0x9640c542c5849a) (w 0x96624388b7095a 0x12b412b81730589 0x9640b58509097e 0x231434186850bb6)))) (q (q (q (w 0xa3c273803d008e 0x102c04f808b001e 0x1bec31d82fd09d2 0x8241f5854b0a5a) (w 0x14942a387310a56 0x3a12cc0bb090e 0xc940c583590436 0x22dc27384ab095a)) (q (w 0xa3e243816b03b6 0x27c344844f0499 0x209c22584730ae6 0x6041c987150e46) (w 0x12b4180832502e6 0x14240b884bf0956 0x96438f8467051e 0x18ec17e84e90e42))) (q (q (w 0x8242a5852d0df6 0x1cc42a1872f0a56 0x2ec24385250a8e 0x10ec02387fe84b3) (w 0x18ec2958259111e 0x2ee37d80bb090e 0x14942948487117d 0x2ec45d872f0a86)) (q (w 0xc9c20340bb8df6 0x13dc395425991ee 0x2ee05d828f85fe 0xb16362813b0db1) (w 0x21f2239c37305fd 0x23422edc2ff07ce 0x13a434340c7818e 0x209c225858f08c2)))))) (q (q (q (q (q (w 0xf041f385dd0c43 0x13d427b873105fe 0x18ee39180bb0e56 0x18ec39083c5051d) (w 0x1a541fd428f8176 0x2ec1b985da8c77 0xbfc1f385dc8d07 0x1a0e05d868309ee)) (q (w 0x1a1e20f88ef0d51 0x1a4433d862307f6 0x11ec38e83090b16 0xf04233871f0726) (w 0x1cac27b82ff078a 0xa3c341872f1176 0xa3e39380bb0756 0x15b2311c24f0ad5))) (q (q (w 0x1a0e26184ad0346 0x12b2344c1c509cd 0xbda34ac4c30302 0x9c19246018c02) (w 0x12c23ffc4ab095a 0x159a3dcc4ab0f72 0xd7c34448b78976 0xc940c584b08d13)) (q (w 0x84c10a86890006 0x121c3ff84bf02e2 0xe4c31087228d13 0x22dc34484f50e62) (w 0xf041f387210a4e 0x13e427b82ff078a 0x121c05d86fb0e56 0xf9c2b340bb851e)))) (q (q (q (w 0xa1a147c4bb05fe 0x221c16e462191c6 0x22ee2a0857c8d13 0x1a6c45ec13711b5) (w 0x230e1a8843a917f 0x4dc34d48c58e42 0x23f640d871891e3 0x127247fc2cf0e2d)) (q (w 0x1fd4238490188fa 0x181417b49038802 0x14ac1198556920b 0x1ed42b149078a4a) (w 0x1c74184864a8f6b 0x24262d282dc8c97 0x11c2485c13511b5 0x18e4225858f08d2))) (q (q (w 0x12e2486c68b0d1a 0x243e24e84a3032e 0x18dc3238651090a 0x105c20982f70c0a) (w 0x1a4433d8649121a 0x96438f83090b16 0x1c9437c871b0b1e 0x15641b284cf0a26)) (q (w 0xe2438e84690e4e 0x1c8a302c2ff0e56 0xbfc302890d8732 0x2b435446058e56) (w 0x1caa488c4270816 0x209c47c47cb8f96 0x112c3e582591227 0x1cbc2c6872308c2))))) (q (q (q (q (w 0x1cac17f83990c0a 0x169409b82dc8c0b 0x1b643e882d30e32 0x162c345868d0bde) (w 0x160c34d8593053a 0x20d41cd87231112 0x1cc445d872f0712 0x1cac17f80bb0c0a)) (q (w 0xecc1d683448c0b 0xde41fd84b5002e 0x184430f849d0946 0x18e4320868d0c9a) (w 0x164c23889030c7e 0x216c17b43458612 0xbfc30288c4875b 0x70c12b88d68767))) (q (q (w 0x22c47a800f09ca 0x181637d840b11ee 0x1c6230fc54310f9 0x188438b464d85be) (w 0x188610481af052a 0x1c643e5c81705b9 0x1c5240bc7d111c6 0x15ac12d824f0492)) (q (w 0xcf421888cd07e6 0x17a4315862109ca 0x18e4320868d0bbe 0x1a6c45e84750c7e) (w 0x187c1048543072e 0x2ec21584670e3e 0xcf41bc424f8896 0x17ac30a862109ca)))) (q (q (q (w 0x1a5c34985fb0cc2 0x93c38e83090b16 0x10ac23387270e3e 0x1904318424f8176) (w 0x1cc42c7824e87e7 0x93e39180bb1176 0x236a2efc3930c95 0x22ec39885df0b22)) (q (w 0x93c2b3887d0966 0x10ac302871f08ce 0x149423e87270176 0x93e1d985430a52) (w 0x3c46b80ff0889 0x15ac045825311ea 0x235a129c40b11ee 0x111414a808f0c46))) (q (q (w 0x23a438b45df89ca 0x15ac172847a8c0b 0x163c2c887230e32 0x1c74184888111b2) (w 0x94c38f85df06aa 0x162a129c7270df6 0x239438b45df910a 0x11140d780db0536)) (q (w 0x1cc230fc20909ca 0x93c39088bb04a6 0x149423e85290176 0x137a127c3b30a86) (w 0x148448988f711ea 0x112c12780bb0df6 0x94e1d985470e62 0x1c54354813708f1)))))))) (q (q (q (q (q (q (q (w 0x1f4416980b10e32 0x1cac1cb869b0db2 0x244c225872f0816 0x1cc4225852d049e) (w 0xd1223cc3b30a8e 0x1c7412c871f104e 0x94c295847d08f2 0x1c9437c871b0896)) (q (w 0x1cc4127872f0e4e 0x31a129c3b30a8e 0x1584200825b013e 0x1a3433086750c4a) (w 0x20243088615024e 0x1c7c413830906f2 0xcf41aa871d04b2 0x1cbc12987210876))) (q (q (w 0xfac2968727049e 0x230412c40c78766 0x169444f86c484a7 0x1f44169813b0e32) (w 0x1a2c34685ef0db2 0x1c8c23d858b024e 0x1cc4127872f018e 0x10fa063c3b30a8e)) (q (w 0x118436c87210242 0x148643b86d888f3 0x11e620584790e46 0x11e423387b71101) (w 0x1c62063c0c708f3 0x1f4447182d31212 0x23ac38a46158db2 0x1812315c6770c4b)))) (q (q (q (w 0x26c1f6460581c6 0x10d430288b88c63 0x1884272833d11e6 0x17ec34285eb0c5a) (w 0x162c35486970d1e 0xecc29482090c56 0x2ec12780c70e5e 0x177c144462b8e3e)) (q (w 0x18b62be87308bbf 0x18ae06380bb0c56 0x3c27281c311b9 0x23dc045825711ea) (w 0x2ec37d862b0816 0x70e06385290766 0x43c08e82970201 0x11ec21f808506b6))) (q (q (w 0x22e2087c3ed0876 0x1a3431c847108b6 0xde448586110d52 0xc2430f833d1012) (w 0x1c8c413871f0e4e 0x1c7412c862d021e 0x2ec0e187210f6e 0x31c294824f0766)) (q (w 0x1241af40c788f2 0x2352087c4e109be 0x70e38c85a504d2 0x163439885470af9) (w 0x11e6225862c852f 0x1c9437c871b068a 0x1cbc14b80c6868b 0x31e05d83b3049e))))) (q (q (q (q (w 0x1ffa127c30906f1 0x71447b816b099a 0x10fc047829b001e 0x21fa14bc04906be) (w 0x71410d816b099a 0xa5c19087c1001e 0x149417e85430f72 0x71214bc0490a56)) (q (w 0x1b62148c29103ae 0xece21f847b023a 0xa5c1c9804906be 0xbfa14bc6fb05fa) (w 0x137c14bc29706da 0x2ec0638803090e 0xa6c14687168c23 0x8240d7888f01b6))) (q (q (w 0x209c259855c8537 0xa6a30fc72f0ffe 0x187c33c867b0bce 0x223c047800f11ee) (w 0x150c295852d0df6 0xbf4024835f0a4a 0x238c2bb429b8e46 0x178c34686810bcf)) (q (w 0x101a2f1c44b0c42 0x178c390462b863a 0x151c398829b06aa 0x1494295852d1006) (w 0x31c05d848709be 0x1cc214dc6110e46 0xd4439085830bc6 0x1844391829b05fe)))) (q (q (q (w 0x12414885250a5a 0x200c243852b09be 0xa6e37d80bb018e 0x163c39785410e61) (w 0xa6c14b87230b26 0x121c401852509be 0x1882063c0bb018e 0x162c34b85fb0bd6)) (q (w 0x12414885850e62 0x1bec29184e109be 0x31c17f83e70176 0x49c484872e8523) (w 0x11ec2b388e305a6 0x12cc3e887190db2 0x19ec2f78649093a 0x162c34586910d1a))) (q (q (w 0x1c7214bc7270612 0x1c7c14b829b9182 0x11f417f83e708ce 0xa44293857d0e62) (w 0x31c05d82ff07ce 0x57c244429188ce 0x62e0ac818a852f 0x712244c15f0919)) (q (w 0x56c0e341c582b6 0x7260ad81c8838f 0x87a0c6c1590319 0x5743e6421f82ba) (w 0x18e0318066891b 0x12da033c153036d 0x125429e41b78922 0xc461748310896f)))))) (q (q (q (q (q (w 0x12e2175c2eb0695 0x125429f434b8922 0x12e624a853a8923 0x83a108c1550421) (w 0x5440bc415582aa 0x83e24984f282f3 0xef2278c49309e1 0xbb41dc43bd85da)) (q (w 0xeee17683ba8773 0x5ea0dac1530369 0xba4187417b82a2 0xc3e0ab848285d3) (w 0x1212240c1570901 0x1f7c3fd448382ae 0x13ce0568822890b 0x2092291c4611169))) (q (q (w 0x118c456453b82be 0xbb617688ae8a7b 0x20c1c0070305 0x1684000453f8b3e) (w 0x62ce80008b0b 0x5922cec5bb02c9 0x16fc0b2459f8b7a 0x16ee2e081648b43)) (q (w 0xbda0b2c5c302c9 0x180c17b45bd8bfe 0xcce306833285ef 0xcca2c5c6970b15) (w 0x19842d743338cf6 0x16e62fd85b88b5f 0x18222dfc67d0c89 0x19f42d945c18cfa)))) (q (q (q (w 0x170e33e85c68b67 0x16f22cfc67f0b3d 0x19cc2d045bd8cfe 0x171e33986008b43) (w 0x22e4c65f0b91 0x197c2dd40018cbe 0xbde32f82f68b77 0x14fa2dbc6370b6d)) (q (w 0x18dc482453f8c6e 0x175e2f685d68bc7 0x3a2c2c5ed0b09 0x5a4007415982b2) (w 0x57e0af800e82d3 0x3a0adc15b001d 0x59c007415d82ba 0x17ae387800e82cf))) (q (q (w 0x5c2007c6c3001d 0x2c0b84007800e 0x3600681708017 0x12020b8c2ef061d) (w 0xbbc241430f85de 0x5c6247817085df 0xbba187c48f061d 0x1dd424242ef891e)) (q (w 0x120e1b988548903 0x14ea242c5910f89 0x205424e453b808a 0xc2423e80a50806) (w 0x1c7408786a90e2a 0xe4c259827904da 0x1cac38c85670ad6 0xa442c685910e5e))))) (q (q (q (q (w 0x1c7c1e284670756 0x15f439887270782 0x2ec06382ff07ce 0x107420a85e28523) (w 0xe64395441587f6 0x1232148c291083b 0x12c42b58189052a 0x149c1c983210f72)) (q (w 0xf1c1f3835f02b6 0xdb402482ff078a 0x121c26f80c71006 0x93a0c4c2910176) (w 0xe4c38e824f8686 0x17b607186268523 0x6242fdc2970a49 0x1f64148872a8bff))) (q (q (w 0x1c7c23386019162 0x1cc42c687270e42 0x151c2a1872f04a6 0x62439482ff0bfe) (w 0x624300872884a7 0x1c9c17f83c10e3e 0x1c6417185808bff 0xb8e2c685950e62)) (q (w 0x1c64228814b0d89 0xd0c40585910862 0x15f438e86130e62 0x176c2ee83930522) (w 0x11ec2ff82e30e5e 0x62439487210e4e 0x119c38f83e70756 0x52e17f82530782)))) (q (q (q (w 0x52c1e288c106c1 0x5720a5c18905fe 0xb72129c00b000e 0x10740a542918546) (w 0x176e07186c48297 0x17fe1e880930a4d 0x17ba300c4ff0af9 0x29431246038f4a)) (q (w 0xd4c220460987fe 0x15843f883fe8c1b 0x149c1f3852a8c23 0x1cc42c6872e8c27) (w 0x6d2310c5470a86 0xfdc21b862781ca 0x178c3fc82ed0b9e 0xc0c27684eb006a))) (q (q (w 0xdec26984d90616 0x1f6432b83f306f2 0x1c6c39288b10722 0xbb61a1847d0df2) (w 0x32c12b88770179 0x21423d840b11ee 0x195c42c857c810b 0x1c7c17688b10e62)) (q (w 0x11f41ec83ed010a 0x1852042c5290686 0x49c39887a50bde 0x148420540cb88f6) (w 0x32c39742578e3e 0x214065c5470a86 0x1ca41bb83610e42 0x21614d818905fe))))))) (q (q (q (q (q (q (w 0xbfc04280cb0a49 0x173c31383f6810b 0x73c1b585e30ff2 0x10dc01a830b0606) (w 0xde426984d90862 0x1f6432b83f306f6 0x1c6c39288b10722 0x1412065c3430df2)) (q (w 0x15f42c082ed83c6 0x14fc06f82c48a43 0x10dc323830b0066 0xfcc0b8837b06f2) (w 0x22c41c880cb0fb2 0x1c741a186f90e36 0xf6424b87290a26 0x1c84460847b0e3e))) (q (q (w 0x2141d583c50782 0xce0c4814b05fe 0x11a41e083610e41 0x10fa042c71d1102) (w 0x18ac23386d9023a 0xf141e084668197 0x37c065847a81bf 0x52c0c48033010a)) (q (w 0xab42d1403385fe 0x15e40798434810b 0x32e154845101c6 0x17f206fc543116d) (w 0x18aa079c30b0606 0x11f426941898782 0xce20e8032858b 0x238230ac60305c1)))) (q (q (q (w 0x161430e46278596 0x34003881c8c6f 0xeac294463f8016 0x36c1d5843e8a53) (w 0x1884171847a8c83 0xbfc39580df0e5e 0xce20e814b0066 0xb720a5c30106f1)) (q (w 0x29430842e38bf2 0x9cc13b863e883b 0x188630182dc8c23 0x1ee432383010829) (w 0x239c28b847d061e 0x125c46383911076 0x139c0ed8508882b 0x2342324c4df0c8b))) (q (q (w 0x1c6412d81c304d2 0x197e0a186d88c97 0x194a20ec2650839 0x189c38a46618b0a) (w 0x9a4297841d0fce 0x160414e86208c4f 0x19de31387310ce7 0x19d416e88430ac1)) (q (w 0x182431487ef0bf2 0x1aa413486270e62 0x197c38c868711de 0x196a304c1270762) (w 0x95a313c4f10bc6 0x95e019872d0c12 0x206c44f8451105d 0x14bc36c813b0d8a))))) (q (q (q (q (w 0x182613481270ade 0x1cc412b83e70ce5 0x1aa413481270c12 0xbfc32f871911de) (w 0x19da12bc0330e5a 0x95c23d460984d2 0x22440e42578e5e 0x11c314c40b11ee)) (q (w 0xefc339c43b087e 0x1aa420f86088cef 0xf9c32f871911de 0x1cb417f83b30756) (w 0xece23d81270066 0xbfc1d986770e3d 0x95e12b87210e5e 0xa6e39084690535))) (q (q (w 0xa6c46086771101 0x207212bc2ff04ae 0x17b214dc0fb01f2 0xb7410585ef0f5e) (w 0x1c6438b8715110e 0xb3c16988e30d8a 0x49c09d813f0286 0x11ec019872d0db2)) (q (w 0x18fa2f6c7210767 0x160427e8609846a 0x15340d4856b0afa 0x19e42f687308cf3) (w 0xbb22f6c2ff04ae 0x15342be85810bba 0xbfc12b83b30e62 0x1482176c7210bda)))) (q (q (q (w 0xb4c34443b38a9a 0x1c6436c88e3027e 0x49c3d285ef0cbe 0x11ec33c85ed8e62) (w 0x17b233dc2ff04ae 0x1c6416e829d0b02 0x15ac2f7825b05ca 0x19ec1b083e70f4a)) (q (w 0xbb412b847b024e 0x15342be42e585fe 0xb9646082e485db 0xeac2f6c33d0875) (w 0x1fb430b840306f2 0x192233dc5b10722 0xa4c0e2464986aa 0x19f6296856a8527))) (q (q (w 0x220423486770e41 0xb9446082ff0e3a 0x14b4297862c85cb 0x19fe11d85828c5b) (w 0x15f42c1823b0aa5 0x1a1e1d584068d0b 0xb7a344c4310602 0x14440f6839b11e2)) (q (w 0xa7415d87190d17 0x11342c186c50d1b 0x17e423884ff0e42 0x1a3e1c887d70b16) (w 0x178c0b8830707f5 0x14940b285bf0756 0x6c423e82670b3a 0xaec26b84d30e32)))))) (q (q (q (q (q (w 0x160436284e90e2e 0x112422684791122 0x1cb437c871b0e4a 0xbfc1ec854708e2) (w 0x1574259819d0d1e 0x1fb43cd86550fae 0x16c446383910f52 0x1c8438e87290686)) (q (w 0xd14393468f8e5a 0x1cbc23e84870a3e 0x137a1a2c0c70176 0x1a4e087869186da) (w 0x1cbc34780bb068a 0x1c7c39687210e3a 0xfec07280f2868b 0x149410483ab0512))) (q (q (w 0xbfc0d9847d0c26 0x1c5c14e84d709a6 0x22442c084e909fe 0x1c9422483e508f2) (w 0xd0c29686f90e36 0x134c0e7820e81e7 0x3cc238468f89b2 0x16ac3f686550fae)) (q (w 0x162c2d888c70722 0x211439440f38e62 0x1c7c1a2852d01e6 0x1cb439887210e3a) (w 0x13fc3468582868b 0xb12346c44d0d8a 0xf0423c852509d2 0x11c434682ff0a8e)))) (q (q (q (w 0x19543eb855d0966 0x231c1c885f90f36 0xb161a1858b0b62 0x17dc34d87d70f61) (w 0x18fc25f868b0736 0xa7415d82bf0e32 0x13fc23c85830a92 0xb8a345c44d0d8a)) (q (w 0x1aa432c813504d2 0x11f404d84d30e32 0xfb4274829d0576 0xf0423c85810a4a) (w 0x1b1434582ff0a8e 0x1a241bc42e3889a 0x11c431c88070fc2 0xeee1d683ba87db))) (q (q (w 0x2112162c2c50e59 0xf0417f86910a3e 0xb1439480bb018e 0x17ea162c72d0e5e) (w 0xbfc1a183c105c6 0x11e442284ff0e52 0x1ca41a183ec8bf7 0x180417f83c1018e)) (q (w 0xd14162852d0bf6 0x1c8438e872f0e56 0x160a162c72d0e62 0x1e42c243459192) (w 0xd0c26b84370072 0xc2c224860700f3 0xfec1ff84310606 0x231c3f6880b0caa))))) (q (q (q (q (w 0x1ca41ec83430b62 0x13a427f84f505fe 0xfb637c871b0e4a 0x96c13488cb07fd) (w 0x1c642d887a90fda 0x160c36283eb0576 0x113423c86850c5a 0x1cbc1d883ed0a26)) (q (w 0x225a1f6c7230e3a 0xfb447c45fb8686 0xfb6391871f0e56 0x192a00ac0150621) (w 0x160c1f587a90576 0xc4623c86850c5a 0x1f0c25981730959 0x1c6438b820b0ac6))) (q (q (w 0x1f4416787150b4a 0x12aa300c6d905a6 0x1804393414b8296 0xd0c27484d308fe) (w 0x180628984cf0912 0x1b1439785130621 0x18043944311889a 0x1e6c32a831109ea)) (q (w 0x162c2d888c7089e 0x1c74391872b0e5e 0x6740db431187da 0x14541f6c7a90aba) (w 0x14562d8879b08fe 0xb4c38b820b0e29 0x1c8c18888f88c03 0x11fc26943118e62)))) (q (q (q (w 0x13a427a87290686 0x1c8c18882c48cb3 0xb7438c42c58e42 0xfac14e82bb0c96) (w 0x1cbc23c86850b06 0x52188c44d0d8a 0x134c1bd837908fe 0x1cac27a87290686)) (q (w 0x195430b831109d2 0x162c46383910bf2 0x11bc2de860b0a26 0x209c38d87250892) (w 0x1cbc2108419084a 0x1a26058840a8c97 0xdf406d80510249 0x103c1d583010866))) (q (q (w 0x1a4636c80b10d12 0x1a5e1d586890db1 0x1a4438e46c38bf6 0x231c40584270d52) (w 0x1472348c3910c2e 0x192c34846fb88fa 0x1cbc41387210e3a 0x137c19e84308c97)) (q (w 0x31c24383ab0e1f 0x209c34887208eeb 0xf0431846918e5e 0x6ac06b46318a8e) (w 0xb7412d868d0386 0x11e42a4863f053a 0x160c15d8719057e 0x180c22686c509fe))))))))) (q (q (q (q (q (q (q (q (w 0x1b14395863105fe 0x1cb4348846f089a 0x209c21386a90c96 0x1c843978723058a) (w 0x80431f41ab8e62 0x10da102c205058b 0x182c00a46039146 0x10942de837b06f2)) (q (w 0x1a3609a86a88c97 0xf52348c13505b9 0x1ec62078407011a 0x43c24587c1862e) (w 0x6ac27a82f905f6 0x1f16413846d0e62 0x144c3e2852f0bcd 0x1f1639788c70fee))) (q (q (w 0x15cc2bb81d309e1 0x1cac1bb87c483a7 0x49c23a44f18e52 0xc5c25e84aa8f8b) (w 0x1f1436184f08f9b 0x10ac41384270d52 0x11c439783910fae 0x1f02278c3910fae)) (q (w 0x4f447e47c185f6 0x2d40c5413d8272 0x1ca41a1864a8f8b 0x1c6c39284f50cb2) (w 0x112c39884470892 0x4e436c47df8832 0x1b1422587310622 0x1aa42378827089a)))) (q (q (q (w 0x19543ef872f084e 0x162c46386170bf2 0x13c439785130722 0x49c23b43118e56) (w 0x1c9c3e687df8356 0xddc27a86590912 0x1cc4289842b08da 0x1a1232cc3910fae)) (q (w 0x49c0d587f185f6 0xddc23b873108da 0x1f5c289842b0cb2 0x1e439446598722) (w 0x1be438d84e909ea 0x1e43f887de80f3 0xfec18583030c0e 0x196438f83b107fe))) (q (q (w 0x239c1f987d70caa 0x1c6c3928391118e 0x144c215846d06ee 0x112c39884470892) (w 0x1e6188872b09e2 0x103a188c0b5081d 0xbe408744f1862e 0x1f7e24387cc8cb3)) (q (w 0xf0417f839b117d 0xcec28847f1818e 0x1b64058840e900f 0x11d43f883351013) (w 0x1ca439683910fae 0x1cac21386a90d86 0x1b0e3978079104e 0xde23f8c7df0175))))) (q (q (q (q (w 0x1ef200ac37b002a 0x19643ba48158646 0x23e232cc42b090e 0x4c1bf46c38d86) (w 0x4923bac30b0802 0x36c36c81390162 0xdec0288697086e 0x231c1c8880b0c2e)) (q (w 0x1cac27a87290686 0x1134362844b0e62 0x137a34bc4270d52 0x3940aa480b890e) (w 0x5940e6828b050e 0xb7416f826704c6 0x63c2c585f90b56 0xaf438b87190c7e))) (q (q (w 0xd1414e82bf0576 0x1b1437c86970b06 0x11bc2258731089a 0x17542f18079104e) (w 0x1c94397842505ee 0x1b0c22384490e36 0x158c11584b682ab 0x99e1e08524831f)) (q (w 0x134c23e87cd05c5 0x13a43f887290686 0x12ba145c44b0e62 0x169418b82e38302) (w 0x18fc3d482ff097e 0xaec15e852d0a8e 0xa2c2c18479057e 0x113436288c70caa)))) (q (q (q (w 0x1cbc22587310d16 0x1cac0aa80790e5a 0x151c133428b8d86 0x63e0c7855c84cf) (w 0x1aa40a2802d01ad 0x96c38c81c304d2 0x63c24c83788387 0xbfc19582f70cda)) (q (w 0xa5c1a184d304ce 0x13a427a84ff0e52 0x1124396871b0e4a 0x1e6c2258731088e) (w 0x185c46386550b62 0x1a6a2eac7270722 0x49c09b81ab0386 0x11dc38c846d0e5e))) (q (q (w 0x11e415d852d0f52 0xe443eb85d50b06 0x1cbc1bb872b0516 0x1cc422686c50856) (w 0x55403c86c30896 0xcac079861e8357 0x11f40b886470bc6 0x13d4394834309a6)) (q (w 0xddc38d872509d2 0x112c39884470892 0x1c7c39587270e5a 0x1e436181550356) (w 0x231c32a85b10f36 0x169419a82e281e7 0x18fc3d482ff097e 0xaec15e852d0a8e)))))) (q (q (q (q (q (w 0x3cc2c18479057e 0x1cb4345844d0d8a 0x1cac393844b0e62 0x1cbc03c86c302aa) (w 0x13d426b872880f3 0x10b41bc40f389d2 0xe443f6861707f6 0x1c7c03c83090b62)) (q (w 0x1e60aa86c30356 0x149a0aac317095d 0x13fc1b041ab8a92 0xa2e1bb81c389ea) (w 0x654008824502f1 0xccc1be84a10ac6 0x1c942e482f7096a 0x463cd88630e36))) (q (q (w 0x178c0b282ad11b5 0x15d40ce84b5044e 0xef429788930aba 0x1cc422b80110c36) (w 0x1c6c39284e90516 0x1fdc3cd87210df2 0xeac1c88617118e 0xfec200807d07ba)) (q (w 0x5e618485b10fda 0xe920cac36706f1 0xbec17e8511040a 0x8ec2ae84b30d0a) (w 0x1cbc2c1857d0a5a 0xdc0098584840b 0x1f4009c37d06f2 0xc24413840107f6)))) (q (q (q (w 0x181c38d86f90e3e 0x1cc4297855d096a 0x186c1de8513040a 0x1f40bc81950022) (w 0x185c1fd840107ba 0x16c41c887ed0f36 0xddc38d87250612 0x1c7c03c846d0e5e)) (q (w 0x12dc3d44011904e 0x63c0db8163033a 0x16f42f1864f0cde 0x12aa0b1c5b10f36) (w 0xbfc1fd84bd0602 0xef20bcc3d907ba 0x89e1fd840100fa 0xcac17f83c50515))) (q (q (w 0x15bc38d872502c6 0x1892122c72d09fe 0xd1c29f828b814e 0x6dc23e865109a6) (w 0x64180819d0956 0xfec3d4855d097a 0xf741f282ff07fe 0x1c6c12283d905e6)) (q (w 0x1e6c3f687270df2 0x13a446386550b62 0x67627a872909fe 0x4a122c12f11b5) (w 0xc0c1fd8401076a 0x117c31986350b8e 0x674289848902f2 0x1c8437c871b0e4a))))) (q (q (q (q (w 0x185c2d887ed0e4e 0x91427f84f50ade 0x5e61c887d708ee 0x12ac33584b3031d) (w 0x11f439381710b7e 0xed43308514831f 0x1b640768124833b 0x6741ff809f055b)) (q (w 0xc040288035031e 0xdec3ba80f309a6 0xbc417a8367032a 0x1ca412286c502f2) (w 0x1be438d856f09ea 0x16c43cd87ed0e42 0x13a430b88c70caa 0xe443eb8477024e))) (q (q (w 0xef4009861c806b 0x3ce1fd840100fa 0x121c39485ed09a5 0x16c43cd83ab114e) (w 0x1cb439088c70caa 0x12f43cf41798602 0xd1c269419d8176 0xa2c2c2819d0e52)) (q (w 0x191c0b8817907fe 0xc0c18585e30c0e 0x1c9439680f30602 0x1fb439386f90e36) (w 0x185c46386550b62 0x15d20cec4e90722 0x114c0ce852f11c6 0x1cbc01a873108ae)))) (q (q (q (w 0x44413871f00f2 0xd627488c70fee 0xfb20cec30301e5 0xab2171c5b10f36) (w 0xab604f812700a2 0x1ca41a3828b0b09 0xab41bd833d1016 0xb8c2b8817907fe)) (q (w 0x89c362830b08ee 0x191c30c845b02e2 0x181c3fc81630c9e 0x1c9c39285bd0bc6) (w 0x674390872d0fae 0x16c43f683910c2e 0xffa0b1c71b0df2 0xc04156818f02f2))) (q (q (w 0x654362847706f6 0x115c22c836b06ce 0x1fb4393872102c6 0x1f5c30b85b10f36) (w 0x193c17141638722 0xab41be41718b7a 0x5c418184770802 0x116c22b852f0d8a)) (q (w 0x58c28982050e62 0x1cbc1bb871b0e4a 0x1c7c03c872108da 0x1e6c3f68011104e) (w 0xe443eb86170b62 0x68431f4163806a 0x144415f82bd095e 0x15742c183010966))))))) (q (q (q (q (q (q (w 0xf94362873107f6 0x58c22a845307ba 0x16c43f6879b006a 0x1c9c413871f0e5e) (w 0xcac17b40118022 0x89c1d5861b018e 0x1cb438d872507f6 0xbfc1e280c6806b)) (q (w 0x5e6076843e82c7 0x13840ea82cf0389 0xeac1ad851708fa 0x1b64076843f0882) (w 0x3c440e418f8a22 0x171c319845e832b 0x89e1d58524833b 0xa2e28b847d0955))) (q (q (w 0xee2008c0110e55 0xb8e28c85170106 0xbc61e487df018d 0x10ec21f835b0c51) (w 0x13dc1a884de85e7 0xc8c20484ae85eb 0x10fc1ad80f1103a 0x19dc34243038876)) (q (w 0x13dc418430b89ea 0x20720c7c18f0606 0x10ec22083cb01ea 0x122425583230607) (w 0xcbc1bc833d031e 0x5c42ae832b0966 0x1c6c39285130a5e 0x185c2d8879b0502)))) (q (q (q (w 0x18a20b8c4970722 0xd8421d843f06a6 0x5c439683c905e2 0x1c84008872f06ee) (w 0x1b14229845700f2 0xdc175417188b6 0x11fc01bc37d06f2 0x183c30c82e30932)) (q (w 0x157425a85c70ff2 0xa0438d87250a5e 0xe4430b85b10f36 0x19ca0c7c45308ae) (w 0x63c39342eb8792 0x1cb41f7872f02e2 0x1e4390801105d6 0x91423b41718e56))) (q (q (w 0x134c2988341033a 0x1f34393847f0a2e 0xeac1df82ff0656 0x13fc394848906c2) (w 0x1c9410284e909ea 0x11b439783770e36 0x16c43cd82810022 0xe443eb88c70caa)) (q (w 0x1e439081710e62 0x1cb20b8c72b0a26 0x440b8872105d6 0x2054181417180f2) (w 0x1c94393864b067a 0x1aa421083ef0e36 0xf2c40e418f884e 0x8161ad82f30f7a))))) (q (q (q (q (w 0x103c10280b30605 0x11fc39480370602 0x1c942e3860f031e 0x1aa421284210e36) (w 0x1b1422b8721084e 0xa0430b82e308b6 0x1fe430c85b10722 0x1c6c39284570a5e)) (q (w 0x63e210842507de 0x122427f87cd05fd 0x1cac178c30b0d0a 0x63c39887270cee) (w 0x44289872f02e2 0x10fa181c0790e42 0xf9c0eb835b0526 0x1a142c184df09c2))) (q (q (w 0x1cc439584f5108a 0x103a149c4970916 0x156c46f849d0602 0x13fc1b083ab0a2e) (w 0x144c39786770d0a 0x134a199c72908fe 0x1c821b3c36b06ce 0x16c414088630666)) (q (w 0x1cc418182930e56 0x441bb8513031e 0x109c35480790e42 0xbac396872f02e2) (w 0x4603c87210022 0x14c2c2417191f2 0x63e33b82f080a7 0x1c5c154820b0cc9)))) (q (q (q (w 0x36c07a80ff0d8a 0x2d41ad8715088a 0x244420588f7103a 0xa4e29784270d52) (w 0xc3c0e987d505c5 0x1fe4323865b0c32 0xc5c40441d38bc6 0xefc0e9836505fe)) (q (w 0x1c6c39284cf0526 0x1c842108419084a 0x125c29784270d52 0xb8c268801483a7) (w 0x16f43fc860b0c32 0x1fdc30b857309d6 0x16c446383910502 0x1c9424b81d30e52))) (q (q (w 0x108420c84250e36 0x81200ac72d0a5e 0xf2c459881d0632 0xd4421386a90526) (w 0x13a41bb84df06b6 0xb8a0e9c52f0ae6 0x11fc2758205875a 0x1fdc2b981d30e52)) (q (w 0x122c2d888c70502 0x1cb429780150e4e 0x1094390871b0e4a 0x4417584210832) (w 0x5c403c8721104e 0x20c31b40118e5e 0x5dc28b851905c6 0x127425180310ab6)))))) (q (q (q (q (q (w 0x2d4180881d0e2a 0x2444205840711ee 0x108420c86f90e36 0x134a00ac4270d52) (w 0x181c2ce834109de 0x5d4018858507ee 0x2cc38a881d041a 0xc04186840f016a)) (q (w 0x156c299849d093e 0xeac1e585170a3a 0x1be438d8725002a 0x1aa43908421084a) (w 0x63c393847f084e 0x231c43182810caa 0x1cb418587290b62 0x1c843978171104e))) (q (q (w 0xbac008873100f2 0x5c403c8721104e 0x5607a88608023 0x492008c0110e55) (w 0x1a6c05780ed00b2 0x4bc09b86a90d8a 0x1c6436c81271216 0x11427340318fa2)) (q (w 0xcdc25640598882 0xc8c20740798962 0x2be2f782e08107 0x2d605980ad1039) (w 0x5c6220809107a5 0x63e17e83511186 0xbec00888350e45 0x836008890c83a7)))) (q (q (q (w 0x1c8c10681d304ad 0xa943cc40118022 0xd7c00483d083a7 0x95e3cf8726841b) (w 0xa4e1ce839905c9 0x18fa171c4ff0d09 0x210c16e42f18566 0x4439543038f52)) (q (w 0x11041a8828e8023 0x1f5c402428f887e 0xa2436285e908b6 0x82c14780db01da) (w 0x1b12185c2d30e2a 0x14422d812501da 0x1f5c04f837d08ea 0x22c41c8867b0fb2))) (q (q (w 0x238c18543338612 0x4436c83330e4e 0x1b141d581788617 0x22543f6845b07f6) (w 0x21c20bcc3090b62 0xdf6262834185f6 0x1cb4398830b0022 0x1442185c6d911fe)) (q (w 0xd4426d83a500e6 0x12ec3ff811d0882 0x4e422d86c4875b 0x106c3eb86a908ea) (w 0xeb439381790722 0x1b64391801106ee 0x4209cc3ef0e62 0xc2c09c84c50682))))) (q (q (q (q (w 0x4e639587230022 0xcf420182ad06fd 0x1b1421f84410756 0x1c64018812f0536) (w 0x1fb43ec86d90fa2 0x5e618485b11162 0xc414d8341051d 0x440bc87270976)) (q (w 0x1c8c09c872b0db2 0x13840d782868273 0x1c5c38a84e90416 0x238c16782d30b5a) (w 0x5e646385e50db2 0x1734033428f8916 0x9740e682ad8b42 0xb7416f80390332))) (q (q (w 0x17942fc82870512 0x1c5410588c70b16 0x238c16782d30e2e 0x1be439287d10e32) (w 0x1cc426786d90e5a 0xd0605c80828617 0xd6c459833710e1 0x110433b840f06a2)) (q (w 0x1aa414d80b105e6 0xc2c36c890b0062 0x11d2018c01106ee 0xc438f40b18f56) (w 0x15b2018c7230272 0x77431f8139834e 0x12ec2c185110a9e 0x21e2179c4f5108a)))) (q (q (q (w 0xeac17f851b0982 0x1b12185c43f111a 0x36c07682890546 0xa042f286790616) (w 0x1c5410585b1118e 0x1c6416782d30e2e 0xc2e00886d90fa2 0x201c45481ed0c99)) (q (w 0x75c17f863f098a 0x15342a7829d06a2 0x21142c184df09c2 0xa8c144437f89ea) (w 0x1c6438b87150416 0xeb616482cf05a6 0x162c2fc837f0e55 0x1c84396830b0916))) (q (q (w 0xbcc395430b8022 0xad40e242f38022 0x13841ad81d7048a 0x1cac27a858309be) (w 0x1c8418582f30916 0xc639087230062 0x6841b685070a21 0xa6c0c5844102d6)) (q (w 0x12ac25682d3004e 0x44122c72b0976 0xa24320851c8537 0xb4c38b87150416) (w 0xad636c88e3059e 0xcf428b857109a5 0x3b421f84410756 0xad2185c45b0d8a)))))))) (q (q (q (q (q (q (w 0x16c446382810bca 0x1c8414d872708fe 0x1cb439887290db2 0x62a14dc0310912) (w 0xb3c30042b5804e 0xeac19e884086ff 0x12aa1dec43f0882 0x1caa15ac4ad056a)) (q (w 0x1a0c15a83dd8976 0x1b121f2c01105a6 0xef406d80ed075a 0x231c14085e50caa) (w 0xf94393847f0b62 0x1c8439484890e5a 0xc601886d90536 0x14b42c585f9102d))) (q (q (w 0x231c3fb88e30aee 0xf9634182b48537 0x21c21f6c52d0f95 0x102625d88b707ce) (w 0x1a0c2b682510569 0xb141d24251895a 0x137a162c511034e 0x131417f442189ee)) (q (w 0x115602281c4884b 0x1166229841308e1 0x15da14cc29908a9 0x10ea1f6c2a507da) (w 0x20a42c1417182e2 0x13ec17f445589fa 0x115414c84e688bf 0xa9416e42998882)))) (q (q (q (w 0xf2c078843e88ab 0x126615282de88f3 0x942250c3e706c1 0xac42c044b58976) (w 0xcec43842b18a9e 0xa4c39544b785f6 0x145a018c03109df 0x147228ac5b10502)) (q (w 0x133c24b830f06fe 0xcfc2f18647051e 0x1c942d888990502 0x104c20b83b10e36) (w 0x1cb4018844b11f2 0xa3e39187310db2 0x147435483ab0d11 0xdfc14d847d1216))) (q (q (w 0x16c414086d902f2 0x44018844b0e5a 0xa3c38f87310e46 0x13f415f858282f3) (w 0xa6e1798178851f 0x13d426381390a21 0xbce2a7863e8273 0x1a321bfc4f50d25)) (q (w 0x184431f871904f6 0x15c634687188a63 0x1caa2d0c28f0d89 0x5e414d848b06fe) (w 0xa4c018842b06ee 0xbec17e82e482f3 0x5e60bc872a8527 0xc1401c84eb0bf9))))) (q (q (q (q (w 0x127426c84d3061a 0x1cac25d872708fe 0xfcc43186550a46 0x16c446383af076e) (w 0x1c6c39285fb0722 0xd0c39680110df2 0x12cc018844b0e52 0x13a4162872a8537)) (q (w 0xbf429685510ae6 0x21c42b3856d05f6 0x441bb87a50d02 0x1cc414d80310896) (w 0x18fa14dc1790e46 0x42162c2bd057e 0xedc2c243af87ba 0x181c38b86030366))) (q (q (w 0x1c942248447068a 0x13a426c86f90e36 0x1a1c2fd45ad89a6 0xc34182871f0b5a) (w 0x11fc24e83010612 0xa0432a83af0e4e 0x16c446383f310c6 0x1ca41a1872d0722)) (q (w 0xa6c391803102f2 0x1a4438c43058966 0x1c54138826d0d52 0x96c28c82830416) (w 0x1c5c2b3856d0a5a 0x134c26c84e9068a 0x19540a5872708fe 0x231c2f786170502)))) (q (q (q (w 0x1cb43d283910b62 0x5e439483430912 0x4414d87230062 0x185c0a5429b860a) (w 0x1ca41a184890722 0x52e182803102f2 0x173c2db860501d1 0x14b428c8285036a)) (q (w 0x13640e780390ace 0x19541db843509a6 0x231c2fd83f30502 0x1c9c23f83910b62) (w 0x44182829b0296 0x5e439483430e5a 0x1602018c4ef0062 0x3a622686c5058a))) (q (q (w 0x161a0a5c44d0b41 0xa042d84179858a 0xa6e4168576836b 0x1c6420d813508ed) (w 0x9b6138826d0d52 0x1c8a182c45901e5 0xcb41bc430d91f6 0x148c1ed80810776)) (q (w 0x1ca41a185fb09d6 0x14b42b984e90cb2 0x1a0430b83f30ace 0x1c6c39287a50722) (w 0x44018851306ee 0xebc18687230896 0xa5c11385fa861b 0x9d42b842278e52)))))) (q (q (q (q (q (w 0x176a196c63f0c22 0x6ec0ec8717022a 0xcb406d84e51052 0x10c419e8475024e) (w 0x31c05d83ab0866 0x6a439584c5044e 0x112c00880310ad6 0xfcc3d286390e46)) (q (w 0x766398830d0722 0x31c1d5851f0e1d 0x17ec1d58258818f 0x1cac26280c70e52) (w 0x764296857309d2 0x112c008803106ee 0x1e94340871f0e46 0x1cc4186839107e6))) (q (q (w 0x89e29685e683b3 0x1e9434081d90ace 0x1c8c398844b0022 0x104c19f85e283b3) (w 0xeac1fd8431082e 0x133c17785250c8e 0x93a177c47d0a26 0x31a186c3910c2e)) (q (w 0x15cc274872b098a 0xc3439482ef0a5a 0xfcc4318309093a 0x16c4393868111ce) (w 0x12cc1d787a50722 0x44018871b0e4a 0x42063c7230896 0x1a0406382270ace)))) (q (q (q (w 0x764391844b0f4a 0xbac39040c78e62 0xbd20ecc031018e 0x1c9c0b183091202) (w 0x58e25984bb098a 0x31c39080110e56 0x1c7c2d888630062 0x29c009422783b2)) (q (w 0x181c35482710e2a 0x105c209841b06ca 0xf141fd840305fe 0x1c942b585250756) (w 0x1c8c00886f90e36 0xc2401880c70e42 0x15cc26883788027 0xc2424e80130a5a))) (q (q (w 0x12ec2628727052e 0x12cc11387290e56 0x1e9434087310022 0x218c1c888e70c2e) (w 0x7660ec871f0b62 0x89e180830904ad 0x14b42bb88e30e61 0x1e9434081d90ace)) (q (w 0xcca0ecc7310022 0x1aa42ba86d9027a 0xde420d846f09a2 0x144c37c871b01e6) (w 0x127439484530d02 0x4c39187310a5a 0x58c14b84b30612 0x12ec39385b110c6))))) (q (q (q (w 0x239c0ec82eb0e3e 0x1c843d283910c2e 0x1cac2628031018e 0x105c2e340138022) (w 0x89c01b80350c1e 0x144c38d8725099e 0x10ec1b68360806b 0x5ac15a851f006f)) (q (w 0x11dc18485310e4e 0xddc37c871b060a 0x9b42a287210a26 0x92c0538210827b) (w 0xaac2d18191048e 0x72c17082dd054a 0x9ec13c863f0e32 0x11bc30386a90bae))) (q (q (w 0x1c5409e84170836 0x1be438d872504da 0x1e9431c85ef0a26 0x159c2a285b10b4e) (w 0x4c01a856d04b6 0x114c22b82eb0e3e 0xe4430b88e70e62 0x31c008872103b2)) (w 0x9c0310e46 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,702641815480746012),(8,1116988373690204239),(9,9298167915132247326799),(10,8966104026352293486731),(24,1089966775925981263),(25,133605763907758),(27,128657559011534),(41,1012658830855501803807421095942),(44,1058470171944501387),(49,113810124980367),(51,1342130966025822218),(60,127008761258150),(65,127008022642823),(66,1012672734756945604285477224482),(74,2028448950009426134912252296470546),(87,15200693613226860347424),(88,576514084926357536),(90,968369587665166474),(93,1094505017351143598),(101,316950432973840415854866948125),(111,1121529914053157077),(116,76473560885451966210875483),(119,707150362641645626),(121,3813882065134348640283395988509286263723409442),(129,981886983952629915),(130,15101231311),(135,8707921672962785788108),(156,1139547611097555113),(165,76473228844061388218015835),(170,1044962121573015718),(172,91819019944070),(173,94018043199622),(174,98416089710726),(175,124804368777350),(178,14905419600110310195234),(179,95117554827398),(180,99515601338502),(184,1089991520709935306),(188,9335151509360161915037),(189,1324114368224616454),(193,623993417178057513059625566343),(196,1094501717474189519),(197,819750800968704134),(198,1035927981128999046),(199,1090000317138518221),(202,8080457616942011859078),(206,2515266406971510306941989988876316),(212,16712106153),(213,1139544311555596466),(218,24898437214),(219,1621353597059530792),(223,129204093173818),(225,9335137999114055860430),(226,837765199746654346),(227,1053944579064430763),(228,1053944578930204810),(233,38690238337060664039047200),(258,503637179181652529255754080857739783372866),(259,8855301946026721869968),(262,65894353330339971014951115),(263,1639378441399271468),(264,11289920815357093109778),(271,837769598330101906),(290,623997044066219351484789014687),(295,100949254004975754705297487),(296,1121523866068074670),(297,810746350761476242),(300,1035946125889749192),(307,1139544311555875029),(319,1116998273120780440),(320,3449203),(325,111834198644043773251575890),(327,139103992914077),(328,96718788228419618752167965),(329,123709353738368),(331,15705358563),(332,9335110971468977619118),(333,316950433268979299540374323232),(342,262473513392650549699564290058),(344,139104932552885),(346,8560329705972183711912),(354,1139514621251879069),(369,9335169527061702934733),(370,1013422079767593088),(372,12027736546106405347334),(373,133605361377454),(374,139104932954325),(376,9334903784443024359592),(377,9335174032306101125288),(378,1085496717980950733),(379,14794739153262386675778),(385,6490997509518503701202938517454880),(389,503678055052076747761843985121332245045341),(391,194620672491619),(392,118210789040281),(404,8486466158039661658246),(416,127008022716551),(418,76473265796096880548749403),(421,1621361843598065704),(432,1053962723422486732),(435,1630361895557636173),(446,1135044011537342665),(447,9335137998015014060238),(453,14228775057),(456,28723642462),(470,11585338992043653046298),(473,9335174029561348923596),(476,12470404365078758055954),(478,916185046192895401651203825762),(494,136904835915950),(498,9187523510829667762350),(502,7708108006273132604969962017611808),(504,299616552599009877521965965362),(505,3514715),(506,1135043456143368307),(507,14351864145614343323654),(516,9298280542513911357651),(522,1520415186962817106571511853606216649854713179204422828098),(526,2596448045819238029366478682644505),(528,1085496717980836042),(530,1121528814004502732),(551,3547447),(554,96718788498638895130804256),(559,1139541013624946888),(563,119861130149983),(569,15906537672),(572,120410952933523),(576,123159664779359),(577,130307832815788),(578,11806479192865622130736),(580,16242262243),(581,16242229475),(582,837771247731761298),(584,13724936103172250435636),(588,96718788498638895130738720),(592,9039958558841304105164),(596,133056142303399),(602,1121528813870399662),(603,138555177189577),(604,13724918087124272185396),(613,9150670557827942449320),(631,15100919936),(632,127008023060630),(633,118211795427475),(650,4722888963654916227154),(656,1139544862251368652),(660,134156727500883),(669,1090000867430719627),(670,38689205292383033905905686),(671,14942159955973048975366),(706,15089733908562725388294),(709,28992077918),(716,316949223900419807795522879510),(717,1116976274834137143),(718,14315123789751604543522),(719,14499591230488700059682),(721,15089887040847405711394),(722,864791195691196473),(724,3481959),(725,3547451),(726,2268364312648779157644852073799253228896760648434318901254),(727,3481873),(728,28186771550),(729,3186967),(731,3318043),(732,3547421),(733,14794739135668052885538),(736,3187015),(737,3186983),(738,139104933011640),(745,3186995),(748,3383607),(750,136905574195437),(751,4722789854223926706202),(752,4722789852024635015190),(753,14942313105852063088706),(754,3416379),(757,1089951383434608754),(764,3547457),(767,73753441132045579415355603),(771,15052993570294320398402),(772,851282046076944552),(774,120410281820299),(776,1121502422503899308),(777,133605831123122),(778,4722789856972504432672),(779,3514703),(784,4722789856972772933664),(785,136905573720243),(787,269902968788159846498022473772),(788,968389380283785354),(789,127008023134415),(790,1062945177692184691),(792,9335146994218279608473),(797,4722789869618968805446),(799,98967724851368),(802,76171182140359338062610634),(804,76171182131347190535807180),(806,96721149902591346377883680),(810,3416427),(811,3481963),(815,123708011561121),(817,132505379922124),(819,3383667),(827,120410953392302),(828,1139547610694721710),(830,16711614581),(831,139104664518837),(833,136904701657257),(834,1139547061408858324),(836,118211594150041),(839,110025605586145804856950858),(841,1062978719844090062),(842,1121523315976364201),(851,684627416971264024),(873,1134992872366907451),(875,86871217619078),(893,1666456664415027250),(894,819735405792378934),(896,837749804301860922),(898,927821796849270862),(900,120410416455834),(905,1135006073687965820),(970,133605361377478),(971,113813011112078),(972,4722789856972772868128),(973,3449209),(974,3088705),(975,1094503917638443206),(976,2332712332674627857776404397793306),(977,13909421545661928243232),(978,27717009502),(979,129207784136843),(980,4722911482202540408888),(982,576514084926324768),(983,3383611),(984,1089990971021230278),(985,1914086473058533414),(986,4722911475605470642232),(987,129207314825423),(988,9150666051479267770566),(989,113813010628679),(990,118210788794503),(991,123159933337695),(992,1089998118048161993),(993,11437526296992653131814),(994,64986183027920525952475270),(995,1135043461982617785),(996,14430052502),(998,1085494518957662409),(999,2629947),(1000,193),(1001,725166411962589280),(1002,3121523),(1003,3514721),(1005,123158188507265),(1006,119861130018911),(1008,3383643),(1009,2892123),(1010,117661569892447),(1011,36574286084320138514333728),(1012,2629943),(1013,1445686270402805782),(1014,3449175),(1015,3383639),(1017,13208904671558330007590),(1018,2892119),(1019,3416445),(1020,14315123807345938333762),(1021,123159664902239),(1022,7933050325029493072014),(1023,8560329705974331457736),(1024,1139547611231699122),(1025,1094504467595583658),(1027,132506990485680),(1028,118210788966553),(1029,1094504467595583690),(1030,136352328040577),(1031,138553565610062),(1032,139104933011688),(1033,1085494517078286505),(1034,127008022667399),(1036,120410617798795),(1038,95667310641286),(1039,1053929181941653603),(1040,1089999763288154211),(1043,1117010367009792089),(1044,129206173802669),(1045,131956429463696),(1048,986406530055766216),(1049,3039543),(1050,16175079636),(1051,1058466322848465038),(1052,309521584070567438007627341874),(1053,3416435),(1054,1139543212648317098),(1055,123159128031327),(1058,139104597450987),(1059,864777997994369079),(1060,316932297315487608762469187606),(1061,16980082805),(1062,16980476085),(1063,11585073225236054728730),(1064,16980541549),(1065,1103514963975757970),(1067,1950091627960090666),(1070,9150449786876590481433),(1071,1572928),(1072,1094495120404332698),(1073,3449191),(1074,1040449725315760270),(1075,968390482010407111),(1076,7084252354570109820987),(1077,118211594117267),(1078,968389382498336903),(1079,118211728728214),(1080,1135044011537268948),(1081,8634112159971199967296),(1082,118211594543307),(1083,15100797079),(1085,7084382990303103352984),(1086,1121530463741853896),(1088,117661570023519),(1089,131955758317663),(1092,123159128162399),(1093,133605361377430),(1097,38690238458685344117882936),(1098,4722803383716721393696),(1100,563003285842837578),(1101,15503794342),(1102,139104597024941),(1103,11806479192865420607517),(1104,1080987619922919581),(1106,2596457946921700691196017059119164),(1108,1085497268139204777),(1109,12655042948649678733344),(1112,28455207006),(1115,136905574195431),(1117,139104933011692),(1118,95664021446673),(1123,27918336094),(1127,25569525854),(1129,13208990287230585815110),(1138,4722789853673566847002),(1139,3514711),(1141,1499310),(1142,8966176068551625236614),(1147,14430126215),(1155,9298276039463033012434),(1159,891425031574011810672575840326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15fa01ac25b0ad9 0x8d417840c78a02 0x16040f18608827b 0x15040d4856b1176) (w 0x4600880310026 0x42009c5ff0a49 0x1040e2401189de 0x58e18e84aa8063)) (q (w 0x5c20ecc0630db1 0x76c0e24227869a 0x7c42cf85d084af 0x9b633c82fe83e3) (w 0x2072177c3e705fd 0x124202bc05d00ae 0x17628b851d044a 0x172112c54d05fd))) (q (q (w 0x178c3368647061e 0xf9c3db42f185ee 0x15b413883e485ef 0xecc17f427187ba) (w 0x89e17e8226860b 0x94426084bb060a 0xbb417f42518912 0xfec00c82e885db)) (q (w 0x13ec34242e987fe 0x15c415430d85fe 0xc7431587b10786 0x103c05a86a880af) (w 0xd3c21040b5884e 0xfec0ec87ba861f 0x1edc22083ab0122 0xc3e2432d86aa)))) (q (q (q (w 0x109c05a840f0d52 0xcfe29785768667 0xd3e15c82b70c7d 0xa2e1fd83010515) (w 0xebe2f1866f0971 0x14921d9c3010c75 0xe2433143b78a86 0xf0e1e6840a8777)) (q (w 0x2c445e83970d35 0x1cac39180110e3a 0xf7627a880687b7 0x1572201c4bb02c5) (w 0x12fc19944218f46 0xcce18e81630962 0xcb221ac3210709 0x1c8c23b86390fde))) (q (q (w 0x712196c0110e3a 0x122c26f84e709f2 0x1c7c1968827116e 0x3dc07a83bf05ee) (w 0xe241c7844105fe 0x116c36287b706aa 0x1c8c1ed844b0e42 0x11da07bc0110e3a)) (q (w 0x1eb439144598c72 0x100c199872e8973 0x1c7c33b83ba8667 0x1c8c1ed844b0e42) (w 0x134639880110e3a 0x10fa25ac4890969 0xc841d58819032a 0x157425984ab0516))))) (q (q (q (q (w 0x1c8422d86c50f46 0x1fbc008871d0896 0xf6c29784590cce 0x134425a872f0e46) (w 0x1cac39880f70912 0x82c42440f78e5a 0x6ce0d984d8832b 0x10fc39583bf0cc5)) (q (w 0x1b640768441069a 0x4438e845b0d8a 0xf6c398844b0e42 0x20ec185428b8e46) (w 0x1ca423f88c70caa 0x1b14076844106aa 0xf6c225872108b6 0xc2e008871d0e46))) (q (q (w 0x1c9c07b8245104d 0xd54244828b0616 0x1cb436c80ed0882 0x112c390845b0d8a) (w 0x1c7439183db0e62 0x198c39540f78022 0x110421f834d078a 0x1b62122c0110e3a)) (q (w 0x1b1407b824501da 0x1cc4225845b0e42 0x18aa07bc3db0e46 0x91618e840f011a) (w 0x12fc28881a1095d 0x68627a8583058a 0x1b62145c3e70c55 0xd640e2405f80be)))) (q (q (q (w 0x52c1a284df09c2 0xd6405a430b89ea 0x15c33c83850e5e 0x1c8c18e87b10342) (w 0x2d6185872a80af 0x1b1402b81a18916 0xf6c3918721089a 0x15aa02bc0110e3a)) (q (w 0x694011818b04aa 0x1ec420783e70f72 0x1f0425884ab0666 0x5e212ac31d0c56) (w 0xcce2a681a90bba 0x1cbc21388090d51 0xe241c782ff0666 0xcce390844d0d8a))) (q (q (w 0x156c28b842d0d1d 0x178c328865b121e 0xccc180849d0662 0x195441d88630e56) (w 0x1c9c23f88c70b62 0x15c394848904aa 0x1c6c392871f0972 0x3dc2b780110e3a)) (q (w 0x1c8439684470892 0x157202bc72307b6 0x3a43f7852d0cea 0x170425981a505d2) (w 0x136c3fc84b10956 0x1c9418686850656 0xec422384490e36 0x95639784970e5a)))))) (q (q (q (q (q (w 0x1ee426d862d0829 0x1c6c392825505f6 0xec439183db0892 0x133c390872d00ae) (w 0x95639780f70022 0x52c1a2803109c9 0xc427d826c8063 0x9b2018c723070a)) (q (w 0xbc4195803106da 0x15bc38d87250ab2 0xf6c223844901ee 0x4438e84cf0e46) (w 0x17041744031892e 0x9541c2426d8ff2 0x1c74186882b00be 0x1fbc136832b01ee))) (q (q (w 0xf6c2248447092e 0xc4392871b0022 0x15c1d886390cce 0x1c8c23b872d0e42) (w 0xa7415d864c8063 0xec41d9803080bf 0xc6390872d00ae 0x14442fc81ed00bd)) (q (w 0xb1428b84bf0cd2 0x211423e85830a5a 0x1b14018830b09ea 0xec439183db089a) (w 0x1c74390872d00ae 0x1c740d080f70022 0x1c8c1ed80f70022 0x22ac1fd40318e42)))) (q (q (q (w 0x17e25d84ab0602 0x5e20d0c2fd05c5 0x12c425581810a16 0x157429687d10b4a) (w 0x9b4180832f0ac6 0x18f43f7879b07f6 0x1c6c39284770c72 0x1cac02f872f092e)) (q (w 0x111c22480f70022 0x1c8c1ed844d0d8a 0x1c8439680570762 0x161202fc0310912) (w 0x1ec30385ad0692 0xfec28e8019060e 0xfcc32a883b07fe 0x11fc1c888c711ce))) (q (q (w 0xc4394805f0e4e 0x3dc37c871b0e4a 0x1c8c1ed84470892 0x1c8439680570762) (w 0x130c13d856c8033 0x52c17980e88063 0x17c244827080bf 0x17e39183db0062)) (q (w 0x3dc00880b50e39 0x17203dc3db0e46 0x1ca423f88c71076 0x17c393848b00f6) (w 0x106c2f186a90cde 0x6420c8827082e 0x111c02b83ef0762 0x1c6c39287210892))))) (q (q (q (q (w 0x3dc2b783db0e46 0x7c04140198e5a 0x11041c2803f103a 0xc743db83550796) (w 0xe1202bc0110e3a 0xd34384881d007e 0x91420782ff0046 0x58c258833b0cee)) (q (w 0x6418e80570912 0x209a02bc0110e3a 0xd5419681710cf2 0x64008871d0e46) (w 0x17602b871f01ee 0x17e0ec80f90db1 0x17425c8251104d 0x6407b872300ae))) (q (q (w 0xa6202bc0110e3a 0x64008871d06aa 0x17602b848b01ee 0x15f203dc8190c51) (w 0xe14296833508e6 0x1ec1d584390a2e 0xeb436c407b8cee 0x1ec38f8417033a)) (q (w 0x15bc391871b0e4a 0x179425c83e10856 0xef402f80db06ce 0x20ec07b847f0caa) (w 0x17439483db118e 0x6439680570e4e 0x3a200cc0110e3a 0x1caa02bc5410352)))) (q (q (q (w 0x109c35486310776 0x1c7402b872f104e 0x1b1400c80f70022 0x1c8c1ed8721089a) (w 0xbac00c40578972 0x78c160405780ae 0xb1413a8279027a 0x6a42b586a90b02)) (q (w 0x209c20d85411176 0x6402b84b90e3e 0x1caa00cc72301ee 0x1c7445e869b072e) (w 0x6639180190022 0x1f9a02bc3571039 0x144c1be405d8a5e 0x1c74149810480bf))) (q (q (w 0x842008c0190022 0x13fc11240198ba6 0x131c1a785830b02 0x153c2bf407b898a) (w 0x22a40ff834f0c7e 0x18442b640b58a22 0x1c6403d80b50a02 0x1cac2c9872f0b2e)) (q (w 0x1ee391858f0e62 0x164405ac65f0e31 0x1cc403d847b0022 0x15242bf40e98022) (w 0x1534285857c81ef 0x20d42a68567106a 0x1cbc2ca80b4827b 0x3a4395847b027a))))))) (q (q (q (q (q (q (w 0x15b2008c01100f6 0xdc4027407b84ee 0x3a624387b8816b 0x52e011808d02b1) (w 0xf8c11480770129 0x10cc0cc81d10192 0xb7416f810d0216 0x18e42fc85b90fc2)) (q (w 0x111203bc2a30c86 0x2561e584110706 0x139a064c2690e75 0x10e41c2410b890e) (w 0x103a086c86d063e 0xb5438a4171863e 0x676032838482f3 0x12a20e8c37309c9))) (q (q (w 0x24421d41d98a26 0xaf42c042118882 0x176152805c844b 0x8a640584870c89) (w 0x94610a85450a4d 0x44408981e1009d 0x9561e5886a809f 0x1fea096c12d0d81)) (q (w 0x95421f4269880e 0x1112136c3cb04ab 0x1efc36b840b0112 0x1fec41f8269063e) (w 0x9c63df883f1032 0x9c41ab82550dad 0x1fec134831f0f7e 0x82c28c4255907e)))) (q (q (q (w 0xefc1dd883e84d3 0x1bc43fd87bf04aa 0x7740c681ea84ab 0x103a138c2c102d6) (w 0x1662149c4070296 0x12ac25884b302e6 0x5ac0fb84ca8533 0xb161b683a48577)) (q (w 0xb7e2c482611091 0x22c0ae42e38546 0x1494119821e85d3 0x13b42ba42eb8a56) (w 0xbce3f582dc85e3 0x14aa183c3c90a55 0xc2e1e485250466 0xf24185821f0a55))) (q (q (w 0x16242cd82f28617 0xc3605c817085e7 0x62a18fc2d504a9 0xcb625584b1034a) (w 0x1c8a198c31f0e41 0xcc618f833108c2 0x1c8a16fc20b05bd 0x95c26f4333863e)) (q (w 0xc7c38e425789ce 0x12c21a2c33308ca 0x18c12a4349863a 0x48e091825480c7) (w 0xd121a7c2c910bd 0x254240406380c6 0xd14198806301f2 0x272031c12304aa))))) (q (q (q (q (w 0x1a9c34480d3077e 0x1e8204ac25b04c2 0xc2c2f58095025e 0x1c04007815f02d2) (w 0x43438e400f8dfa 0xccc232831f001e 0x3b406d82cf05a6 0x217c198812501f6)) (q (w 0x1c7c12a80630592 0x3e1998463063e 0xccc231831f0e3d 0x3ec3fe8444812b) (w 0x1c7405c881d06ae 0xc7c12a800f012a 0x18c19984650662 0x49405b871e801f))) (q (q (w 0x954031800f01f2 0xccc2318331063e 0x18e18e832c801f 0x95205cc20b0a35) (w 0x146a076c00f023a 0x47c00740f99076 0x82c123400f84aa 0x11041e58056821b)) (q (w 0x11840b887210816 0x3b418f800f0e46 0x15e19b840e801f 0x6a411a82e704f9) (w 0x3c44440ed8ad6 0x20e2007c095063e 0x12ec25640958416 0x49623d800e8247)))) (q (q (q (w 0x119a0b8c20b05c5 0x139a12ac7dd05aa 0x1382169c4e106de 0xc9419642e389f2) (w 0x2ea173c35f0006 0x12340dd84e1059a 0x6a42b5822d04a6 0xcec29385250126)) (q (w 0x215c2c540bb8ace 0x2c36b41bb854a 0x141a18fc00d000e 0x1d42198c51106e6) (w 0x12b2199c7570612 0x13f42704345890e 0x13d428843678372 0xdc61a1837886df))) (q (q (w 0xc7a1bec52d0a51 0x7dc18f438383b6 0x6e417143ad83f6 0xef607a84408767) (w 0x2112145c28b0775 0x1b621edc4f50cfe 0xf8e280880703ee 0x10fa208c4bb0a21)) (q (w 0x1b41af80050202 0x20a425381eb0086 0xafc15981d705c6 0xe642c181dd0a22) (w 0x20d42a682bb07ce 0x1b628086d90afa 0xd0c1c8861706f5 0xa4c372437b88d2)))))) (q (q (q (q (q (w 0x7ac02583010762 0xfcc0288379086e 0xd0c1c8837b0c2e 0x40c1ae846901c6) (w 0x1b437783610dce 0xf9c2a686f3101a 0x20d41cc857d0a8e 0xafc36081e103ae)) (q (w 0x1b8c15c82b30dba 0x14042c181dd0db2 0x98406c86a48097 0xb4400186db005e) (w 0x1104108809d0202 0x1b9c12d816b02de 0x1f5c16e8475089a 0xbf42c583910bf2))) (q (q (w 0xe940a782c50b2e 0x1b64025800f0dd2 0x1a6409582b3053a 0xae436f82bf0d82) (w 0xbe28083e30b06 0xa2c37284190841 0x15f437a84cb0a5a 0x1ba4007838905da)) (q (w 0x12e28884b30726 0x38c23a80771129 0x165c0254051889a 0x4ac01783930dd2) (w 0x1b040ee816b0d32 0x160c15c86df057e 0x142017c50107c6 0x165c09786eb0daa)))) (q (q (q (w 0x10fc02381008097 0x1a9427980518876 0x108420c84270dca 0x14b437a85110966) (w 0x1b9c176857d07ce 0xbfc09785970096 0xe841cd800f0dd2 0x1b7436086df005e)) (q (w 0xacc15f81dd0572 0xbe28083e30b06 0x1462025c54f0acd 0x101c372406d836a) (w 0xcd420d85150756 0x1bb417f87ad1042 0x4d428884ad09fe 0x20d400786e90b2e))) (q (q (w 0x1bcc24486df0d4a 0x68c13b827b034e 0x15b429685410a9a 0xc7c26381390352) (w 0x208403640778562 0x12b436d86ed0416 0x15b424481a304de 0x1bcc29684c70272)) (q (w 0x1b603b86dd0a82 0x1b42cb807b0dbd 0x6a4236800f098e 0x20d42a681a880db) (w 0x1602036c06d0dd2 0x15fa03bc54f046a 0x1dc2b5407b89ea 0x1b6036831f0a9e))))) (q (q (q (q (w 0x1b9a03bc3ad0db1 0xe7c17f409d8686 0x2ec31185268203 0x112c37341a389b6) (w 0x87c0048256836b 0xc7c0c0c18102fe 0x1494295854511da 0x5fc36c426f890e)) (q (w 0xc7a158c31f0517 0xc3c37842bf8d06 0x70436c430f890e 0xd641bdc4e706bb) (w 0xe2624383c70dae 0xc7c25f81810959 0x139c11481db11da 0x1b020c0c4871016))) (q (q (w 0x32c0f281e3022e 0x79637b84e90a12 0x152c2a383810301 0xbfc30983890a4a) (w 0x121c1908315061e 0xc562058324861f 0xc7c0e2817f00f2 0x5fe024830f090e)) (q (w 0x6e415a83370629 0x86c045817f02d6 0x121c0028093042e 0xb440e2417f861e) (w 0xdb41af432182d6 0x1b6219bc30f0092 0xc841c4c31f0372 0xf14292854b043e)))) (q (q (q (w 0xc6c19b835105fe 0x124243817f0dae 0x141e8417f852a 0xf3436b4295864a) (w 0xd4414a43218646 0xf3c36b433785fe 0xcdc17c831b021e 0x5fc29586130642)) (q (w 0xc3c24384dd0092 0xf3c1ad86d6821f 0xac2106c20d02ff 0x14ac483823309fa) (w 0xc6c03c820d0a4a 0x138418782fb062e 0x8ce243810f05a6 0xac6002808b0629))) (q (q (w 0x1ffc0b582e30999 0xac436b83230306 0xf14292854b0a8e 0x184c270830f06b6) (w 0x43c169823305fe 0x86415a42b1890e 0x13340f286dd059a 0x184c270831f05c6)) (q (w 0x163424382d305fe 0x12b20f2c6f50dee 0x5ac28484bf0516 0x14942a583eb03ca) (w 0x11c19283c104ce 0x1b9c1af84690006 0xb4c11982ff0562 0x121c19e810f09c2)))))))) (q (q (q (q (q (q (q (w 0x602087c30f0dc6 0xf0413385250a96 0x60624382fd0c26 0x796243810f06f5) (w 0xc840c0845f120d 0x43c40584870646 0xa5427d89068303 0x8a2119c48705fe)) (q (w 0x99e17e880b0a16 0x99c145c4f50de1 0x7940c087ff0466 0x43c405830f090e) (w 0x152c2a381828467 0x60e17e83c50a4a 0x60c17f82f50de1 0x202c0ed830f064a))) (q (q (w 0x8cc243810f09ce 0x218402281808307 0x43c27382330306 0x23c2214181890e) (w 0x1072047c3cf0a56 0xa2c4054183883e 0x61416582568467 0x1a9420f841d0db6)) (q (w 0xeac0a5808701aa 0x1bdc48387c70b1a 0x23c009852d0466 0x1b943f281e50dae) (w 0xc5c18d833900f2 0x1bd4087818105f6 0xafa009c30f090e 0x83440584e703b6)))) (q (q (q (w 0xc3c24382f90636 0x21e00985450a86 0xb4c40584c30705 0x21c17f83370ffe) (w 0x150c18784870642 0x9ba043c0130a8a 0xc7c26184ad004e 0x4c243880b03b6)) (q (w 0x9c10d86d6811f 0x23a087c4ad056a 0x150c17f82d306da 0x23e24380130a8a) (w 0x5ac08783b30de1 0x23c26082bf090e 0x121c2a280870a56 0x84c05d40878026))) (q (q (w 0x43e243808f8a4e 0x149c0498623043d 0x2ea0c0c4870a4a 0x149c08781810432) (w 0x21e0098487010e 0x6f427081a309cd 0x43e2438013010e 0xbfc03c81850db1)) (q (w 0x6f4169810f0a86 0x21c1098695063e 0xf9203cc4870026 0xb4c17f84c1059a) (w 0x150c2a2821f11da 0x21c0048003090e 0x1e405d80790026 0x832009c013090e))))) (q (q (q (q (w 0x139c16982ff062e 0x14ac0438003061e 0xd7424380130c26 0x12f417f4013810e) (w 0xbe4114407989ee 0x21e2a48079099a 0x84c29386130a8a 0x6f4405832d063e)) (q (w 0x69400180490382 0x4c3cf84870962 0x24c0c386d6821f 0x9442928527038a) (w 0x61c0e241818a8a 0x149c04982150dae 0x152c04341a38a4a 0x137418f81810346))) (q (q (w 0x121c25881a503b6 0x21e08780130f3e 0x6f60c282cb0389 0x112c36087d30225) (w 0x79621b843101c6 0x34c374814d0dbd 0x15742af841904c6 0x1a940f2862f0f36)) (q (w 0x1b9c37287dd0306 0x1b5c0bf83cd0122 0x1b6c36c8187037e 0xeac0a5858d037a) (w 0x8f42a489070dee 0x14b42a5823b0472 0x5bc0c081a30dea 0x1e7c25984870962)))) (q (q (q (w 0x202c19e810f0026 0x12c40d28389010e 0x21e009879f090e 0x121c043828b09c1) (w 0x614166821e821f 0x149c0a6c6d902de 0x69426682fb0aae 0x5bc009879f0962)) (q (w 0x138408782d30a12 0x184a0bfc487010e 0x5fc26082ff029a 0x4c258879f0a12) (w 0x121c04382d309c2 0x29414c414d821e 0x1ba4352841904ca 0x8c00e839301aa))) (q (q (w 0x1b6c258832d05ce 0x11c08b401d8dca 0x740c386d7007a 0x1b9c3ee80cb0d82) (w 0x149436e83c1078a 0x854117822d0462 0x184c2a5858d0426 0xb8c03c86f5063e)) (q (w 0x1bdc0a684bb097a 0x1e7c25881a5021e 0x139c19e82d30026 0x121c04384e109d2) (w 0xc7c10b8612803b 0x12c40d282e300f2 0x21c27080130f3e 0x3a203cc01d090e)))))) (q (q (q (q (q (w 0xbfa065c2fb0a86 0x13f406589070982 0x24c10b8525063e 0x4c3cf84b1034a) (w 0x121c04382d309c2 0x155a00ec079003a 0x1422065c31f09fa 0x1304065816f0a92)) (q (w 0x74293861305fe 0x21c27082d300f2 0x4c3cf84b1034a 0x1ecc4584013890e) (w 0xcec266401d88fe 0x106420f86b680f3 0x1af420d8780810f 0x109c3524087810e))) (q (q (w 0xbec17e83a68197 0x4e00986f281ab 0x3a634c81370dd1 0x362087c36d03a1) (w 0xfbc12a40d98132 0x5fe0ef8482829b 0x1b7a05ac03d0169 0x164424c40e981d2)) (q (w 0x60e00682528303 0x93a0c2c58d067d 0x12541d741a388d2 0x5c60948170837b) (w 0xa6a0dfc58d1125 0x1406041d18b22 0x16440e94005817e 0x3062c881ba817f)))) (q (q (q (w 0x6ee30985570a4d 0x127a0e9c2af03a1 0x76c0e441e588fe 0xca20edc4dd0092) (w 0x19436b40498092 0xb4c284420d80d2 0x340af421389c2 0x56210ac0070016)) (q (w 0xf9c2aa4219801a 0x1e4c297878e8453 0x8c60348434845b 0x1462119c3c911ed) (w 0x1f540c2423d9076 0x16344678184849f 0x10cc1be857684a3 0xe443d283f30d02))) (q (q (w 0x95e18486e284a7 0x922079c30901e5 0x22742c042678416 0x34003815a84df) (w 0x2c00387048517 0x15ec288400d801a 0x131c2b642958ad2 0xa6e27f85828533)) (q (w 0x13142b5854d05fe 0xb1c31f42b18ada 0xac415b82b9056b 0x80c2638294856f) (w 0xad2101c2b1056e 0x80c13b82730a02 0x9dc13982b4852b 0x159406342738406))))) (q (q (q (q (w 0xae40ff82030a22 0x1b020ffc29504e6 0x11a4371420381c6 0x9de19a879484e7) (w 0xa1c144803900cd 0x64c115816480cf 0x9ac05e4193892a 0x8ae004800304ea)) (q (w 0x87a05cc3b10171 0x98c30a426b8012 0x9d413d800c852b 0x21615580848563) (w 0xaae22b84530c0d 0x8420bdc01702f5 0x199c10242b586aa 0xade13a856a840b))) (q (q (w 0x147215cc12708f5 0xd4427242bf8772 0x12ec2b642cb89ee 0xb9e06f883485c7) (w 0x11ea17cc4bf06dd 0x15040d44147828e 0xc561ef8490861f 0xa6218bc5c30b39)) (q (w 0x14b4422429984f6 0xc862a085808637 0xd2a192c2d50dc9 0xcb624f84a3065e) (w 0xeea192c3250e3d 0xc5428e432f8a9a 0x77c27243158a32 0xe6c08041df83aa)))) (q (q (q (w 0xcde23f851c8203 0x11ea107c369041d 0x7bc17043398276 0x32435542e184be) (w 0x217435740c98b36 0x294352433f8b36 0xa2e005828a8697 0x1bda15bc54f056d)) (q (w 0xabc3c941b5836a 0x8242ef435d8da2 0x1b6c131862086bf 0x9d410a43698dea) (w 0x21604282aa86f7 0x158a155c20b0bbd 0xdf62cb82630832 0x14721c1c3090945))) (q (q (w 0x4421c4c20b0762 0x14fa0f0c2c303c2 0xa2a072c0e501ce 0x4b434c40e783aa) (w 0x75609a86a4825b 0x4ce34c81330d49 0x58a0c1c1831001 0x1c10c407980f2)) (q (w 0x140c25042198016 0xeb62c085830aa6 0x8321d7c15b09cd 0x5440c9406b80d6) (w 0x83623483708327 0x14821b8c4930c4d 0x165414a43b98a8e 0x3ce23580f2852b))))))) (q (q (q (q (q (q (w 0x1bb20e7c1cf050d 0x4b4374425784ae 0xf1e1e48258825b 0x58c1a481a500f1) (w 0x6961e4843a80f3 0x1dfa1e7c4f105fd 0xf8e3c887770832 0x1b7a101c2030dcd)) (q (w 0x4bc36041d583aa 0xec419b43e58dbe 0x1e942f78302866f 0xcce199874e8607) (w 0xfae3b0845b0d91 0x23aa20ac2d50021 0xb042c0441b85a2 0x9cc373426f84de))) (q (q (w 0x10761ad843a84e7 0x414210c3c10815 0x86c1e6852a885b 0x10ce43a843a8437) (w 0x10d60078105077e 0x14140b781e30759 0x5be1b083bf0d0a 0x9621d6c3530875)) (q (w 0x3ec3064445877e 0x11162228834889b 0x914149815f0691 0xeb41b04245863a) (w 0x1c7423487208527 0x107620e8360875b 0x412229c1270249 0x16240ca41898312)))) (q (q (q (w 0x1a141b9816e832b 0xc8c01184b082df 0x22436b40838106 0x23dc205843f083a) (w 0x3c1cc8835077e 0x5ba191c6f10fca 0xe4c378416f906a 0xc8c20ec00f0733)) (q (w 0xc8c20e82728647 0xf24219803684e7 0xd2e1a586e48647 0xe4c1c383b90209) (w 0x107608e82728773 0xd743f344338882 0x217c09d8127045a 0x115e00782730286))) (q (q (w 0x9ca1d6c2d50759 0x46c21f44598592 0xd8222fc2730816 0x1dca230c2fd078a) (w 0x5a40dd446388d6 0x32444f415d82ba 0x106c0078127027e 0xb54139416984e6)) (q (w 0xd740e840338066 0x2dc1e141bb845a 0x11440dd40b784e6 0x6ee36887930efa) (w 0x6ea0aec15f02b9 0x6ee36886a10256 0x10fa05bc0b702b9 0x98c1a7415d883a))))) (q (q (q (q (w 0xeb61d68272883b 0x1e4c1ae822d0aed 0x9cc16a888088cb 0x118e231877a88cf) (w 0x11a6366846b0d95 0x12063bc846b0ee1 0x1cd2241c2cf04e5 0x124620d873708d6)) (q (w 0x1266358846b0d65 0x149a186c30d04e5 0x127e2b581a910f6 0x11ac05281710e7d) (w 0x102a250c491064a 0xd0413944a990ee 0x12d609f847a8683 0xafa25cc273001e))) (q (q (w 0x16142f7861d0cce 0x38416e87630e0e 0xa8c05080a301c6 0x162410581710f42) (w 0xf0412c414d829a 0x154413e856c82e3 0xafe45b86830976 0x12f62a080ed0641)) (q (w 0x153407685dd0b0d 0x3c23d841b106a 0xe4c0dd879081db 0x6ee00783ad072a) (w 0x10b20c4c189001d 0xeb4007827310ee 0x9cc09d81ba885b 0x106c06280c9001e)))) (q (q (q (w 0x316007842d08f6 0xe4c139813f0d71 0x31423d800f075a 0x316007845910be) (w 0x5320ddc3b9001d 0x1e1c368874b08fe 0x106c3c787390f16 0x4ec09383ad0726)) (q (w 0x1e820a6c00f04e6 0x1aac35d86a301c6 0x120c0a686ad0d6a 0x6ec244807907b2) (w 0x12e406483ad0726 0x4ec093841b018a 0xeb4082800f04e6 0xd3c007847b001e))) (q (q (w 0x18a03cc25504e6 0x106c0c4848905aa 0x3161d6830d04e6 0x21f41f384a904e5) (w 0x4141c9838d018a 0x9541d68079001e 0x20d41df803680f3 0x5360078079018b)) (q (w 0x1e41e48293016d 0x2840518052816f 0x7bc0cf82f300de 0x181c32881b7032e) (w 0x108c2af845d0bc6 0x115c11684650852 0x17d43fb879b0b5e 0x1ae40b485f10be6)))))) (q (q (q (q (q (w 0x1d943c286d106ba 0x1dbc39c87910e1a 0x4ec0938589029a 0x106c139813f0192) (w 0x3c1a080b7092e 0x14c06286a080a7 0x3c13980790282 0x1e411980b680a7)) (q (w 0x3c1ce844480df 0x17bc22e82048143 0x11fc214842303a6 0x1e1c22b822d02d2) (w 0x1e1436886b90f1e 0x14c05087910eca 0x49c1f780790856 0x9cc09f80c90276))) (q (q (w 0x14e037841b001e 0x1e402980c50f15 0x117a029c125001e 0x1e4c41a8125077e) (w 0xd3c03c800f00a6 0xb54172405384e6 0xf241df816e80df 0x1e40078053006e)) (q (w 0x14c21a807880a7 0xe9c15f82fe80a7 0x102c08d843d06da 0x12e421a841b04b2) (w 0x9cc23d814108b2 0x10cc23d40a1801e 0x2841df82ff06da 0x1e41918489096e)))) (q (q (q (w 0x9ca050c00f00a6 0x15b2051c00f10ee 0x59c13e83410992 0x15f411d82c102d6) (w 0xdcc22680fd0b06 0x1f2443783050882 0xdc06a83cb0146 0x4ec0a080a101da)) (q (w 0x10d425c845908f6 0x9cc20d800f00a6 0x14e233803780f2 0x14c007838d0065) (w 0x1ce420e82728067 0x28620d800f0726 0x28404a82cf0e95 0x9cc40780330f1e))) (q (q (w 0x1e4401b877706ee 0x14c1c9841b0e72 0x3f43a54033801e 0xf9c1f8843f0416) (w 0x1484050878f0a5a 0x1ce417f80330376 0x9cc20d87770f22 0xe4c1c3803700f2)) (q (w 0xce0078053071a 0xd743c780a505bd 0x106c39c86b90e96 0x3c139813b024e) (w 0x20d2029c037064a 0x220c03c800f08c2 0x114c0ca4095806e 0x98415280950902))))) (q (q (q (q (w 0x1264231873f014a 0xdc192846b0922 0x4141e2815c812b 0x1e6092800f00f2) (w 0x1e4007839300a5 0x9cc1a78125012a 0x1202029c273059e 0x11a442f84a1097a)) (q (w 0x9cc20d813b0286 0x126400780530066 0xde007847b006e 0xe1c1c9838d0609) (w 0xda019c00f0066 0xce02980330906 0x3c019813f0249 0x1284240403384e6))) (q (q (w 0xce4007403788d2 0xdcc26f405384e6 0xf0417f886f00f3 0x1f242058033090e) (w 0xeb413b83c68067 0x10fc0908032812b 0xeb413983c9012a 0xce13982d51102)) (q (w 0x117c22083bf10dd 0x9cc092811d023e 0x217c01b8498812b 0x9cc16482cf012a) (w 0x12d401983ad00a6 0x1ba019c00f04e6 0xe341c382730b12 0x1cca007c00f0066)))) (q (q (q (w 0x3c1b44033867e 0x8400f840e806f 0x14e09986e88043 0x1da43a781370d3d) (w 0x3c1af825280df 0x2860078414812b 0x402051c00f017d 0x38c04a40b781be)) (q (w 0x129429240958552 0x90c25140bf8ace 0x460078010818b 0x1ba206ac3190f79) (w 0x22c29540e387ca 0x1b02076c40b05d6 0x3f636f86a50252 0x1c72082c2cd0021))) (q (q (w 0x4ac34c411b859a 0x274377411d8d82 0x47e27a8582813b 0xfea090c2150305) (w 0x3c23b4125801e 0x4ae00784308253 0x11c2099c00f08e9 0x3c2004141801e)) (q (w 0x53600783fe8287 0xff20aec00f086d 0x3c1bc4167801e 0x5be00788a482d3) (w 0x17820c1c00f037d 0x3c3d24189801e 0x67e00787a8832b 0x16c20dbc00f0b15))))))))) (q (q (q (q (q (q (q (q (w 0x3c46341bb801e 0x74e0078390837f 0x23920f7c00f1161 0x3c3d64205801e) (w 0x30600780c0845b 0x2c200ec00f0039 0x3c12840b1801e 0x94600785de8477)) (q (w 0x1e62129c00f0529 0x3c1554255801e 0x9ce00787b484b3 0x15f2007c00f0605) (w 0xd2c36d42778bba 0x1bdc2c886de84fb 0x7dc00842938142 0xaae0f58010852b))) (q (q (w 0x8412242c183da 0xb260268110848b 0xb3e37982d50e59 0x15b42b584c505dd) (w 0xb7e1b683a285ab 0x1042172c54d116d 0x1f5c0a042ef89f2 0x5062c9841903a6)) (q (w 0xbb2179c7f7037d 0x42181c39f0736 0x75c145430d83f6 0x6a62b582350352) (w 0x72400180650091 0x7f40084049838e 0xce0648032838f 0x11ea064c0a10de1)))) (q (q (q (w 0x28440641498292 0xc6625d87fe8393 0x2840e4813d0fb5 0x122209ec2930192) (w 0x131c40886830272 0x10440fb871c8273 0x153c09c800d0a02 0x4e617283bb116e)) (q (w 0x17ba057c195015d 0x1b3a0e4c2dd032a 0x4f43aa87430522 0x9de197827683ef) (w 0x1c7208dc11b0e7d 0x6ea149c27705a2 0x1d9a168c5190502 0xc0404f83f9081a))) (q (q (w 0x12cc12d849d0312 0x6ec43185670ad6 0x70c2be42e58756 0x147429682e48387) (w 0xa043b5820b0a32 0x4e414987350376 0x1dc408d813d04ee 0xacc10f411b84ee)) (q (w 0xadc1588093018e 0x150424f85250a4e 0x24e13b82930b8a 0x24c3b8847f0235) (w 0x9dc3b584cf052e 0x21143b640938272 0x952063c2770126 0x20d408081ed00de))))) (q (q (q (q (w 0x75c00684c706de 0x153c2a68583053a 0x4f43a7883d018e 0x9dc049876d09ea) (w 0x3445d848a801b 0x9dc049876d09ea 0xcd4255400d8272 0x114404a406f8ffe)) (q (w 0x25607c81be8127 0x7ba04bc0970221 0x90c19640c78cae 0x46e30b81d281f3) (w 0x181a09cc2f30af1 0x68a0ebc413082e 0xa9409c41a38236 0x87e09e81be8273))) (q (q (w 0x812063c0c709b1 0x1fa422a42058416 0xefc1e7429384ce 0xb2c41842b18816) (w 0xbdc42242b38816 0xd5402c42cb8776 0xb9645083a280b3 0x16e02d817d03d5)) (q (w 0x1ba20bec47f05a1 0xf9c1ea41d583aa 0xbce0da86e885a3 0x3a216fc33b05bd) (w 0x1222191c12700ea 0xcb61a4886506b2 0x1bb4410823d043d 0x6e4008421f8de6)))) (q (q (q (w 0x50e05281428373 0x44211ec36d0709 0x5f43ae432f81b6 0x5f609e87590eae) (w 0x3208ec11d0dbd 0x1f4409e400d83fe 0xce62c8845483ff 0xab202dc1f900b5)) (q (w 0x164414942ad82a6 0xb9617d82e48527 0x4e2007c595001d 0xbf417241398b22) (w 0xcfe42386da85cb 0x11ca1a0c8130021 0x147c203434b8f2e 0xa9e15382f0869f))) (q (q (w 0x46205fc543017d 0xee08381030076 0x712081c1e10225 0x874295411984d6) (w 0xfc08341c5879a 0x78617980b0807f 0xe9210ec33f0de9 0x144427f8101066a)) (q (w 0xc840f188ba84d7 0xbc6131833883c7 0x1d320f0c1e10dd1 0xabe36986c7055e) (w 0x44a112c5490449 0xc24092403b8076 0x561ad80148227 0x14aa047c545011d)))))) (q (q (q (q (q (w 0x10fc174808902be 0xf2447b835b0816 0x7341564089834a 0x49614482870072) (w 0x1d6a174c06b0021 0x34209ec13d015e 0xbe211bc0d7046e 0x107c35241fb83f6)) (q (w 0xdcc20842f98dea 0xc3c11a812086bb 0x8b2090c3210b8a 0x154008430f8832) (w 0x49c23d80e28643 0x186030801086bf 0x672090c1e30241 0x14bc05c41e386b2))) (q (q (w 0x50622581408173 0x1bb437383370ddd 0xde60ce801086d3 0x38a0b6c16d040d) (w 0x1bd2103c11d072a 0xd3c3e643878142 0x37c45b82ff066a 0x85409140df86ba)) (q (w 0x8f417f42198432 0x5c617d8170869f 0x4aa18ec31d069d 0xf0418e434f8fc6) (w 0x1294076438d8c56 0x12940e240ed880e 0x92a076c40701da 0x107c0a1439184ca)))) (q (q (q (w 0x8fe13a823e8287 0x9d625d839300dd 0xb3c1c981711069 0x46e08d820c82e3) (w 0x8ec12c842f0129 0x1fe204ac52f0416 0xb3a106c4470892 0x164c0944307860e)) (q (w 0xe7629582ce8737 0xb3a1cfc461059d 0x121436e43a58786 0x1a921d3c6df0dee) (w 0x492098c6990262 0xeb60cc820b04ba 0x1bd21dcc803059d 0xf2416740cb8196))) (q (q (w 0x85e10b82ce8787 0x12221e3c487059d 0x147c16743c98a26 0xb6e0ff82da87b3) (w 0x4a21eac51307a9 0x151c167412983fe 0xfbe0ff856087cb 0xb3a1f8c1ff0abd)) (q (w 0xf1416743c18782 0xf4e28983d2878b 0xb3a1ebc51307ad 0x7fc2b943cd879a) (w 0xfee0ff857487f3 0x15da099c1ff0265 0x150c16743fd83fe 0xb760ff82dc87ff))))) (q (q (q (q (w 0x214a200c5130a75 0x144c245440d8a26 0x10760ff853c882b 0x5ba20fc51310e1) (w 0x7fc0c4416f83fe 0x108e45d82ce8313 0x1ec2216c5130d09 0x7fc0ca442f8a26)) (q (w 0x67e0ff819e832b 0x6da218c631059d 0x7fc0dd41b783fe 0x6fe0ff81be8377) (w 0x7ba0e9c1ff03a5 0x144c25b41ef83fe 0x63e289818e8867 0xb3a0d0c5130341))) (q (q (w 0x2ec167430b8616 0x8b60ff822c8177 0xb3a00ec1ff0039 0x7fc05842338466) (w 0x6ae0d582ce8163 0x942175c2eb059d 0x222c167425183fe 0x9560ff8254886b)) (q (w 0xda085c10b059d 0x7fc170403783fe 0x9660ff825885c3 0xb3a139c1ff04e5) (w 0x694167421b8436 0xb3c0ff8092834b 0x102628984088127 0xb3a057c1ff015d)))) (q (q (q (w 0x144c11444379022 0x8160ff82048453 0xb3a148c1ff0521 0x7fc0634345868a) (w 0x68e0ff81a2818f 0x5f205bc0b7059d 0xb9c167417d8a26 0x89e289822685cf)) (q (w 0xcb210fc513043d 0x144c168432d8a26 0xa9e0ff82a685a3 0xb3a05fc0bf059d) (w 0x22416743b7876e 0x89611282ce8113 0x722047c08f059d 0x7fc0f041c983fe))) (q (q (w 0x5600a82ce83c3 0xb3a0e2c1c5059d 0x484167438d871a 0x108621082ce8243) (w 0xb3a06fc0df059d 0x7fc18740ed81da 0x46e0ff811a861f 0x2521f6c1ff07d9)) (q (w 0x3dc167409583fe 0x7fe13081c881ef 0x2e0fc81f50015 0x7e62f785d904cd) (w 0x99e3a4801d0e8d 0x5f6399820b02f9 0x6ea167c20b0311 0x2241b044458fda))))))) (q (q (q (q (q (q (w 0x2260d283c306da 0xb0a0bcc1790db5 0xa7408f41dd83ba 0x17c43fb83fa8587) (w 0x2c622580b086c3 0x3a2017c0a1005d 0x3e418a436d8142 0x16ec2d1866d0ca6)) (q (w 0xb7207cc25d04be 0xfc613183f10f3a 0x111e2fb87d70265 0x5ee124817b048d) (w 0xe120e3c1c701d1 0x1a603481eb03b6 0xc2c183808b0869 0x91e23e88d28117))) (q (q (w 0xe22124c4f50845 0x2e2183c10d1066 0x98c16e40b9849e 0x6dc2fc82da849f) (w 0x17e02f831885b7 0xc2e15788690ec1 0x1bd420c84450299 0xd3c09943198dca)) (q (w 0xcb444d838c869f 0x226c1e282fe865b 0x12c441b823d0792 0xd8c1c2438d803e) (w 0xf4023811086c7 0x11e0a282c8807b 0x4cc1f582af0391 0x96c067810303ee)))) (q (q (q (w 0x6a42b5848d047e 0x159c28781eb059a 0x8c00280e90022 0x1f5c00680c3003e) (w 0xddc0db85f903a6 0x40c13c82d48207 0x103400283850872 0xf4c17d83a907d2)) (q (w 0x9400f823d0732 0x1620d808d0186 0x5ac02d82cd0091 0xe5c00885670992) (w 0xf4c20682fb000a 0x30c012801f106e 0x1bc2002c41b011a 0x1600283c50776))) (q (q (w 0x74c47383e30299 0xeac04f832500b7 0x1d54187875e8207 0xf141dd81028267) (w 0x1a2081c399000a 0x15f40bf8011059a 0x7b412a8132828b 0x12615d804903d6)) (q (w 0x1cf2034c17f00d1 0x45c099c30b055e 0x12415d829d016a 0xe1401182cd00d2) (w 0x514008801f004a 0xf4c20683e91056 0x20dc01183250206 0x7c01283850872))))) (q (q (q (q (w 0x1420d808d0186 0x1263e8839901d2 0x14024839700b5 0xe6419283ab013e) (w 0x126027812c800b 0x94011838d0009 0x1620d808d0186 0xd8a024c1270091)) (q (w 0x13e00f80250006 0x941c2833d069d 0xb340838049003e 0x1ba40da86e70022) (w 0x1bc41c9804f108a 0x106c06180030756 0xf441f383e905fa 0xc62024c08d000a))) (q (q (w 0x1b9c44c86f70242 0xe1419e809f0dd2 0x1241ca801f004a 0x234061800507ae) (w 0xe2a002c3ab0836 0x1aa012c0050782 0x1b5a024c011011a 0x2cc024838506b2)) (q (w 0x1260028405011a 0x13e1ec84db0af9 0xcc0f581ed0279 0x6ac11780f68067) (w 0x76c0f381ad0516 0x9fc02783670066 0xf041dd8437058e 0x6c012805303c2)))) (q (q (q (w 0xbfc19d83850046 0xf04202801f047a 0x2f400882cd000a 0x6e046841b0092) (w 0x1a9436e82610525 0xb1c36f86db0dee 0x2114029809f059a 0x20ac008808d05a2)) (q (w 0x101400d842f0836 0x78c008401b800a 0x6c05986d7004b 0x6e0028405011a) (w 0x6c019c3970de1 0x56c0af84e68037 0x20dc1aa801f004a 0x14202808d0036))) (q (q (w 0x23400f86d68037 0xde40028405070a 0x1bc200fc005080a 0x7c1a682ff071e) (w 0x1bda00fc005077e 0x195444c84d310a2 0xba41c24025837e 0xb4440f8025067a)) (q (w 0x9637386ef0756 0x1bc401283c10775 0x14202808d0dda 0x96374801f0036) (w 0x52c122889b0639 0x88c14280188093 0x92c126807f041a 0xfcc227815d0256)))))) (q (q (q (q (q (w 0x11f40e981b7018e 0xcf4195833b02c6 0xcb4432831d02e6 0x1ba437086eb0756) (w 0x12417483c10dce 0x7c046809f0782 0x6c377841b0db6 0x1bda00cc005004a)) (q (w 0x3a436f821d0526 0xb343e886dd0afa 0x1bc420183970a16 0xd24255802300c6) (w 0x9400c82d10792 0x106c046809f0db6 0x7c00d8005080a 0x49c01e80e2800b))) (q (q (w 0x161cc80048033 0x6e09487f502cd 0x1d2002c0a10009 0x2941c8401f8642) (w 0x12cc25786ec8047 0x9cc0b983010936 0x1a9413280230286 0x74c47381b7089e)) (q (w 0x8e2ac86e505f2 0x602012c0a10dc1 0xf61528339075a 0xfc2024c2c3049d) (w 0x47c259829d0636 0x1eda027c4f50a22 0x16a40f740538786 0x18e1ff856a80b7)))) (q (q (q (w 0x42034c3c5076d 0xd5403c406b830e 0x4c436f40798c92 0x2361e3808280ff) (w 0x42052c421079d 0xf1c05282d30382 0x62c0b58118816b 0xe741a2821703d2)) (q (w 0xf340e2821b01da 0xb4c04680b502b6 0x1c2a046c3c7014a 0x2960a881570706) (w 0x55205ac4190735 0x2b420540bd80ae 0x3de3e8875a81db 0xce2081c1f90521))) (q (q (w 0xe92083c44b088e 0x940004117815a 0x466012853e8003 0x6f2094c02507ed) (w 0x941b8412b804a 0x3ce01280f2825b 0x75a072c02501c9 0x94042413d804a)) (q (w 0x21341388582804b 0xb3421d83bf0696 0x106c02282c701ea 0x194001835710ca) (w 0x99c12c86da810b 0x1cca0a1c30102e6 0x7b412a873d04b2 0x105402c814303d6))))) (q (q (q (q (w 0x21409980db033a 0x1141638207059a 0x1941ab88650836 0xd5c0d280f501f6) (w 0xe62042c3570882 0xf1405f414381f6 0x51607d86f0817f 0xeec05f84090875)) (q (w 0x214194819d028a 0x2fe1ab800300ca 0xc141b982270845 0x1943cb80bf04ee) (w 0x1ba205fc08506ae 0x34c13e80870036 0xfa42c0826f046a 0xe5c1dd814f07ce))) (q (q (w 0xc0421d83ab0de2 0x30c07f8357033a 0xb1c10380030012 0x2fc0a180f501f6) (w 0x6e20d8085064a 0x1b7a0a1c41d0dd1 0x6c099821d0392 0x81c07f841b017e)) (q (w 0x6e07a80fb058e 0x34c13e80870285 0x8d40b6839500e6 0x10ec2c0826f07d2) (w 0x14340ef85670a12 0xdcc1a581eb05ee 0x139408584a503b2 0xb1c103801b00b2)))) (q (q (q (w 0xca4192819d0602 0x3d4022835700ca 0x2407d80c301fe 0x1104042841b0006) (w 0xeba001c01106ae 0xc0af8003056a 0x16c0f240038422 0x1661a381b28037)) (q (w 0x16e14380390511 0xbaa032c1290b39 0x7f41b74073878e 0x21e20d8178810b) (w 0x86205fc0f10885 0x30e45b82990aa2 0x1b5410e818301e5 0x5040e9861711ce))) (q (q (w 0x40407440d38832 0xb8c11c88b681e3 0x213c3e7824e81e7 0x7d40f980e881eb) (w 0x2cc014823681f7 0x3ee07d801081ff 0x3a2085c37500e9 0x2843e8812708f6)) (q (w 0x7540a480fc8253 0x2843e881290052 0x69c07d80068053 0xbfc08580ff01ae) (w 0x34404d802101aa 0x38c0ea80290166 0xae409387d101d2 0xf2c05f40078142)))))))) (q (q (q (q (q (q (q (w 0x841de86d68043 0x863e880e3000e 0xa63e8847901c5 0x1d4059c00b0021) (w 0x26404d82ff005a 0x13400c804306a6 0x1c09380290dae 0x1f4407480e303aa)) (q (w 0x2640ee40198042 0x860268047022a 0x6605082b90031 0xb3a014c20304b1) (w 0xf52021c25905b2 0x25e17e8375012e 0x199c34082f30309 0xeac105852f0a36))) (q (q (w 0x2fe152840b011a 0x101403982a50129 0x1b740ea80bf015a 0x1bdc0bc80190dce) (w 0x30a04ac7d10142 0xdcc17f83a309f2 0x40404d8046817f 0x104066832281a3)) (q (w 0xe8c08780470042 0x49c349840101a2 0x3a4071804d03aa 0x2b420286d700e6) (w 0x106c04a86f5017e 0xcd400383270032 0x28415c87d103aa 0x25c04883d48043)))) (q (q (q (w 0x23420483a305fa 0x25437a80210816 0xc9c07181d5024e 0x6420d8335000e) (w 0x8605082b90fa2 0x1b9c010811b0ddd 0xc0405086e30032 0xc410a86928043)) (q (w 0x10615b80bf051e 0x10b416b808505c9 0x10434983c7094a 0x1b8c180811b0dde) (w 0xcd400383270dce 0x1f440ea80e301d2 0x10600c80a10572 0x1041b984f50745))) (q (q (w 0xc0420d811b0dde 0x28400c86e70dc6 0x8615c83350042 0x10a020c3c1080d) (w 0x49c207809f065e 0x404020c09b0082 0x1340ea831102f2 0x10e3e880e901c6)) (q (w 0xfc02282c105b5 0xee01d8111053a 0x26406680b3003d 0x1340ea81270076) (w 0x92c0b980e901c6 0x5e404f86f504c6 0x36200fc1b7089e 0x2e00580710456))))) (q (q (q (q (w 0xd0c0c683b90ddd 0x36c022815d03d6 0x3341d1811106e6 0x2c03a802b005a) (w 0x1b8c0ea812700aa 0x4407480e3009a 0x1b9c0e983f3003e 0x1b5c02181d50622)) (q (w 0xeac20786dd000e 0x28415c8407085e 0x10400c80210fa2 0x38c00386d7009a) (w 0xc440bc86dd01d2 0x28415c81d50042 0x2b420740078fa2 0xae40ea8021000e))) (q (q (w 0x217a003c7d10142 0x1e003800b8fa2 0x2843e8803301d1 0x51c08e4019800e) (w 0x1c00c839500fe 0x101a003c0a10fa2 0x4140034005800a 0x6605086ee800f)) (q (w 0xc7a00fc2a503fd 0x17bc01e402187b6 0xae0df85e5032a 0x5ea016c2a5006d) (w 0xb437b4033862e 0x16041f28834805b 0xf9c21f403b853a 0x6841ee82ff108a)))) (q (q (q (w 0x17dc3eb80b4807b 0x441188002807f 0x6c4143400386aa 0x10e1cb80e88083) (w 0x11609582a70b45 0x11e02481950bdd 0x1360d884ed09a9 0xa0c26a820f018d)) (q (w 0x168c32e8671062a 0x6ec140829f0542 0x66c0c8801a80ab 0x11fc0e480af00aa) (w 0x1c61b082dc8037 0x9aa039c867081d 0xa6c20782ff00ae 0x94c12781ed053a))) (q (q (w 0x15e23681950bde 0x1d624a849307f5 0x14203fc3e51089 0x261e18009002a) (w 0x563a080b10e99 0x102a028c409087d 0xb8a042c8b70452 0x13d4181408d84b6)) (q (w 0x1e0c015878c8123 0x25e119815e812b 0x1ca04cc4090f6d 0x1617f8313000a) (w 0x1e9a039c3cb01d9 0x10ec22083ab0df6 0x205403986d706b6 0xaa433e83fc80e7)))))) (q (q (q (q (q (w 0x26e0ca868108b6 0x1bb440f83f504d1 0xa404940ad8dba 0xa636082a90dce) (w 0x42049c1e90021 0x7ec00840b38766 0x2fe00383248023 0x31e23e8389078d)) (q (w 0x5d415080e502c9 0xa1c146822102ee 0x17643d78077021a 0x3a402485ef009e) (w 0x1b5416583970dce 0x13e10586df0dd6 0x36c02481c70079 0xdfc0ca82050bde))) (q (q (w 0x105427081af009e 0x1b7c37686f50dba 0x13d412087d1043a 0x1fc078403d8de2) (w 0xf40ca85ef0092 0x1f4436f86f50de2 0x74405c80be807b 0x1bdc15286e705e6)) (q (w 0x7242378182809f 0x1b7437b82a50476 0x90410e803d0dbe 0x1de3e886e90dea) (w 0x1f5c02980b50649 0x87437a83390bee 0x10c3e886df0dba 0x41a029c7d10dd2)))) (q (q (q (w 0x1b7c37486e7043a 0x1b7437b80530086 0x34a029c7d10de2 0x1064089819f07be) (w 0x74c0e488e7017e 0xa9403b80530dc6 0x1b7c10e803d0dee 0x1b7437486f50dda)) (q (w 0xf605087d10482 0x14e20c831b033d 0xb436f80470de1 0x9043e886df0dba) (w 0xe840a38130808f 0xae4023407786be 0xf61c380a1007a 0x1462023c7d10dbd))) (q (q (w 0x1b7203fc495091e 0x51c35240b58142 0xcf427484e28173 0x30444c8139035e) (w 0xec436f86e905e6 0x82c37b80bf0dce 0x34601586f6819b 0x82c0dd828100fe)) (q (w 0x2ee12380ba81ab 0x361bb800d0ded 0x32413b84cf01a9 0x28400586dd007a) (w 0x17bc22583ec81af 0x32206cc1950d02 0xeea006c03d001a 0x11c19c825b00c6))))) (q (q (q (q (w 0x3240ca85ef001a 0x28405a80d7007a 0x4b43d781ce801b 0xcf4274816e81af) (w 0x15b206dc4e709c2 0xdb2072c063084a 0x3243e8800d072e 0x1ea006c0c90726)) (q (w 0xc34073829d0a9e 0xbb40d783dd050e 0x1ee17a84f5107a 0x1ec068c0d10dbd) (w 0x6ec2d5828100fe 0x82c20a84cf036e 0x32401e87d10dba 0x139c19e816881cf))) (q (q (w 0x185c36f80c1035e 0x82c04881d30dee 0x1b7407486e30612 0x1f4407380bf0dda) (w 0x105400680c9007a 0x1d4c05887608123 0x2c606a87d10eaa 0x2441bf84cf0dba)) (q (w 0x39e00680c9082a 0xdfc07380cd0db9 0x3406487d10122 0x25a048c0a1082a) (w 0x260458009022e 0x96c13d83390e25 0x23c05982f501ca 0x95c062408f8492)))) (q (q (q (w 0x97c12e81250dda 0xa94051833900ea 0xc94047847d0dee 0x1a042f784cf0012) (w 0x218c0db85ab032a 0x2c00680b50376 0x32405082410492 0x1a92004c091007a)) (q (w 0x2d400486f7003e 0x32405082490016 0x1b9a004c091007a 0x1b7437b86e901b2) (w 0x28400481210016 0x16d2004c03d0122 0x29c05480eb0002 0x16ac0c4825100b6))) (q (q (w 0xffc0804001836e 0x6ec43182410176 0x1bb407486e30612 0x2440508009017e) (w 0x3401e80c90fa2 0x1ee03d837e8013 0x4ec35f813303fd 0x1bdc23d87d1027e)) (q (w 0x82c03f807b0056 0x6ec2d58281016a 0x3401e84cf036e 0x2c06484150012) (w 0xbd416a839c8057 0x11f412b87f280f7 0x494104824300f6 0x1d40cc825b04ba))))))) (q (q (q (q (q (w 0x1bdc15280a30672 0x1a042f78249099e 0x218c0db85ab032a 0x2d40b883250376) (w 0x2401580a1008e 0x3601e80c9001a 0x1bdc00f80b90051 0x241248047001a)) (q (w 0xac06480a1016a 0xae4004400d807a 0x5440194009801a 0x434150829f0322) (w 0x6dc22781c9015e 0x82c0dd828100fe 0x1bd41fa804e801b 0x47c15e831e803f))) (q (q (w 0x1ca014c02f0022 0x1742f780cb0cce 0xa437b801f05e2 0x1b7c12086f5067e) (w 0x12200fc6e90416 0x106402e86f7007e 0x6bc05e82b28053 0x1ebc3e1828702e6)) (q (w 0x17bc04f82030bb2 0xa8c148810301ea 0xa4192801f0d82 0x1b7c12086f5067e) (w 0x1bda00fc6e90416 0x2fc20c80530306 0x1bd419f86e9003e 0x44010401f8482)))) (q (q (q (w 0xdac06b4021805e 0x7442f783e10852 0xbc4152805d00e2 0x1a9401086f707ea) (w 0x82c37a84cf028e 0x5ec0b080668043 0x5c08c85cb0b9e 0x3742ec87af0f86)) (q (w 0x40c07a85ef01c2 0x8436082a30522 0x1b5437a8497099e 0x1b7c00f80770416) (w 0x90437a833f0dba 0x28406487d10012 0x240508012803f 0x12c10c401f803e))) (q (q (w 0x1bc425d802f0022 0x460508009003e 0x137c04982df0959 0x4403c82130a12) (w 0x1e9c0ac40218012 0x17c013805104da 0x12ec09180990956 0x24008801f0042)) (q (w 0x1e9c041815a8043 0xb4c0c784410422 0x86004802106a2 0x4426787d101a1) (w 0xa0436e820b00fe 0xdec2b540278376 0x75428c852d0062 0x28436e80270416))))) (q (q (w 0x24010847d0fa2 0x8600f81bb0502 0x133c3e880d50eb5 0xa605080110e96) (w 0x2fc06680c70dcd 0x6ec14080a10057 0x4401080090fa2 0xaa018c029016a)) (w 0x243e881bb0502 0xa405a80a10022 0x57 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825632284031550256575039469273116),(1,129208120205519),(2,118211728761036),(3,1761313),(4,129208052826167),(5,64),(6,34760380742478040651980832),(7,9334597485234819104800),(8,139103993020471),(9,129208119705714),(10,9298140900129472200736),(12,1917034),(13,4036603680928788252924302813378536114420465696),(14,517972787932479526),(15,136355213951031),(16,71032657030095070412300343),(17,963857191877419063),(18,2535548817784198423395765091368994),(19,8670807471043316736032),(20,8855495603555316195360),(21,72544220155518569753239607),(22,76171477040524195906674720),(23,16980517037),(24,72544220155500976627671095),(26,16712007737),(27,9150404802557900193824),(29,1139543211976310845),(32,11585037196439035723821),(33,8892339563656874541089),(34,306084846928036256627459973148713239285882166704406562),(35,1294400),(38,13356005718149585920045),(42,4036603680928788252923396045226849947414233122),(43,344405802678605759242586750658257581695008),(44,13355924648407215857675),(45,1414163272303001611),(47,623997044324473768516387455091),(48,13892722831),(49,136903493353586),(50,247603725516224686323537100806),(52,1121520566727778418),(53,15503515783),(54,1139547611097039006),(55,1044962122311319758),(59,8892344059007882240033),(63,203417369485362),(66,623997044324473762466791342195),(67,54),(68,120410953334898),(69,8338914727845095194738),(70,136905372786745),(74,623992506203507668607664840736),(77,9187307279764779655197),(78,1053962170175971403),(80,159),(81,562985691509030944),(82,1612415116274950179),(86,7505115550092952816782716517113911),(87,35737886392352),(88,5111721883150107655294679595278368),(90,1523770),(91,1121528813869736050),(95,704545),(96,562985691509047338),(97,9187564043225441599641),(100,240),(101,1116979579207819353),(105,337592013149259568437031938214121844670543),(108,75260244393928289509924896),(109,581900129045392941349270601788),(111,9187564043225575850098),(113,1008911880251736097),(114,1121528812058116210),(116,1008911880251637793),(119,707150362641645626),(121,136905372786869),(123,1966144),(124,33801217365467661710456948560858443338369357676578),(125,1008903634921177121),(128,16174973073),(130,187),(141,58829979639878),(145,1121528813870399654),(153,1135012671697158205),(158,15052993577442018517068),(163,15100780697),(178,14905419600110310195234),(190,579425458704555253046377447483),(196,30790016974870),(201,1819518574713471015),(202,413),(207,66528238829624),(209,481941791085092943),(219,432),(220,15772000427),(221,420),(223,416),(225,9335151512111961227470),(228,35738154893344),(234,1008911880251703329),(239,129206173704365),(248,30225064172449968842620944),(270,1116998272919257145),(271,70730646814507710773354546),(274,139100368904306),(278,6510280736),(295,11806461178467179749408),(296,32989308665882),(300,517946946456313882),(314,9187564043226314449110),(320,3449203),(330,16174686381),(331,15705358563),(333,139104395829436),(341,96768433111182),(342,32040223802813787805122570),(344,1040451924875903126),(348,1843233),(351,616566985868164850988013240472),(354,1008919579853389968),(368,11806208971389213605905),(369,136905372786872),(371,1121528813870391410),(375,9187564045425672847533),(377,1135030266030702685),(387,284755831075917288663650066470),(399,98967590600862),(402,1753174),(408,9298244509318241452204),(409,8486466157489234174016),(411,111829881547431942942285874),(412,11806479192865622130720),(416,132506654916777),(430,1121528813870227632),(431,105563720744993),(436,916146359718113004726369574962),(438,123158188392481),(446,113643491624268673533354039),(451,2031736),(463,1053962723623813234),(467,96723363592976877230686256),(484,15705333875),(503,1693419988130136120),(508,1711436585663037532),(516,9298280541963484291187),(520,1121528814205984944),(527,1135044010866016371),(536,9335020892325443477618),(537,138555176853619),(551,3547447),(718,14315123789751604543522),(725,3547451),(729,3186967),(731,3318043),(810,3416427),(830,16711614581),(993,11437526296992653131814),(1000,193),(1039,1053929181941653603),(1050,16175079636),(1061,16980082805),(1073,3449191),(1081,8634112159971199967296),(1115,136905574195431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x8400884cf0161 0x30c20f4021816a 0x28401040338976 0x28401981d48043) (w 0xc400887d10042 0x22010c01f0012 0x28401340038006 0xa414a82ee804f)) (q (w 0xa60108009003e 0xe412e825f0559 0xa9406082510002 0x28437b86d50dd6) (w 0x4bc21580bf099e 0x28437440318416 0x4407b80b50062 0xc601480210396))) (q (q (w 0x10cc10082c503bd 0xc018803385de 0x840088009003e 0x129c01a83068007) (w 0xaac0b980db08fa 0xbcc1d88061054a 0x1b9c07486f701f6 0x2d405081b9017e)) (q (w 0x7c00487d10016 0xc01480210022 0xcc001802a8053 0x2400f80210052) (w 0x4c01382b90022 0xe1a001c0a10012 0x260ca85ef049e 0xed40cb817700c9)))) (q (q (q (w 0x147429a801d093a 0x5f4199804d00b2 0x1d843a7875910e6 0x218c12087030eae) (w 0x82c03f81bf0caa 0x2b2008c1bb0502 0x28410e40138142 0x125c00682410fa2)) (q (w 0x105c2098044803f 0x86192822d027a 0x8b42d984190155 0x5c00482a10b3a) (w 0x6240db844f0f86 0xe5c0e140178416 0x5c05f80e906d2 0x5d428e83ab00fa))) (q (q (w 0x1bb4296853308fe 0x1b5437786e9043e 0x90410e81890dd6 0x113c3e181bb0502) (w 0x1bd400180c9036e 0x2d4105800b0fa2 0xdf425984ac802f 0x1ba41e4801f017e)) (q (w 0x1f0c0b981950cea 0x1bd400181b7089e 0x109c11640278416 0x2c0138017026a) (w 0x28437a86e9016a 0xa74425821e802f 0x1f440018009003e 0xae405a820b0016))))) (q (q (q (q (w 0x622004c0a1002e 0x27404f84d70506 0x14371808900ae 0x1b0419284e90862) (w 0x106406585830536 0x3c32a829d0546 0x1bd412081bf006e 0x1b74374821d0dde)) (q (w 0x2c3e880030482 0x1605080090192 0x46c37683010681 0x4041cf86e70346) (w 0xe5c11286e3063e 0x6405f80e301d2 0xbc00180050142 0x1600480c90fa2))) (q (q (w 0x24005803b006d 0x2840648241000a 0xd7c0a380228013 0x1f4405080070dea) (w 0x3aa002c0050012 0x28403640098102 0x160648005005e 0x11fc02a804101f1)) (q (w 0x195443181b70b56 0xa04105807f037e 0x4a007c25f0376 0xc00281bb0502) (w 0x17bc19c86f68027 0x3c3c44017832a 0x2428e400f8e22 0x1bb440f80d90136)))) (q (q (q (w 0x7340b285b70dd2 0x30412c805b02a6 0x97c00782a50146 0x25400b825b04ba) (w 0x15640db85ab0dbe 0x6ec140820b00fe 0x34388801a8013 0x19540ca85ef0672)) (q (w 0xa04105807f037e 0x284004400f8376 0xc00287d1016a 0x16dc07540098026) (w 0x400e82590326 0x29402c8309054a 0x14743718011076a 0x4241cb804d0a32))) (q (q (w 0x38c074847f066e 0x1f4405086f70dda 0x6405f80070192 0x6ec14088630012) (w 0xc00281bf0caa 0x2b2000c0b50416 0x87a004c003000a 0x1564007825b0cfa)) (q (w 0x2c04a87d10012 0x6ec14080b50416 0xae40508003000a 0x18c41a40018002) (w 0x904016400984b6 0xd94010400f800a 0x97c37380e50116 0xce406c825b04ba)))))) (q (q (q (q (q (w 0x1b5437486eb0dde 0x11c00785590dee 0x17bc00082970482 0xc00281950d02) (w 0xce2008c0c9016a 0x11c00786f70012 0x6542f780010022 0x28406480b5000a)) (q (w 0x4603481008013 0x1b8c0cf853701a5 0x1bd410e83970832 0x3a437b86ed0dd2) (w 0x32405080bf0482 0x4e3e88009000a 0x1b9a008c01101d1 0xe5c37180110346))) (q (q (w 0x2fc14b80e90dda 0x3243e880a10032 0x4c00480030002 0x415c80088003) (w 0x28400786dc8003 0x72c19840098016 0x66c1f7853903e2 0x4dc1be84190966)) (q (w 0x7b405f81950cea 0x3c03b86e8801f 0x1b5437586f7074e 0x1f44120821d0dea) (w 0x1406481950bde 0x28400580090006 0x3e05b836c8013 0xac421e838100dd)))) (q (q (q (w 0x27c20480ef06ba 0x2bc125813303da 0x12ac00587d10392 0x140db844f0976) (w 0xc1e4812302e6 0x10ac00480010192 0x143a18015011a 0xc1e4812300d6)) (q (w 0x4600080090192 0x125c008808d0019 0x2400080c90016 0x284021805e801b) (w 0x1f441e4800d000e 0x2400080050006 0xb8401240078192 0x1a7427483f9082e))) (q (q (w 0x2dc208852d064a 0x2bc0f688b701be 0x4064822d0392 0x1a042f7800b0012) (w 0x1d343a286ff032a 0x243a1808d000a 0x3600380c90002 0x2c19c80a10ded)) (q (w 0x3400281950bde 0x40648009011a 0x43e88007001e 0x212003c0090192) (w 0x20d407982bf019e 0xf2423d827505c6 0x1c00482410fa2 0x32400180050002))))) (q (w 0x324000800905ce 0x828087000e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h23 h55 h56 h59 h61 h95 h97 h104 h108 h110 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1224,(R Z2195 u59 59),Z3635⟩,⟨(R u1 Z424 1),Z1445,Z2511,Z3873⟩,⟨Z665,Z1746,Z2794,Z3986⟩,⟨Z952,(R u104 Z1985 104),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4139⟩⟩,⟨⟨(R u65 Z127 65),Z1288,Z2235,Z3718⟩,⟨Z515,Z1502,(R (R Z2619 u55 55) u59 59),(R Z3914 u56 56)⟩,⟨(R u95 Z762 95),Z1791,Z2947,(R Z4024 u23 23)⟩,⟨(R u82 Z997 82),(R u104 Z2057 104),Z3327,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1341,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3763⟩,⟨Z563,Z1547,Z2681,(R Z3940 u15 15)⟩,⟨Z812,Z1855,Z2992,Z4055⟩,⟨Z1065,Z2093,Z3493,Z1065⟩⟩,⟨⟨Z336,Z1400,(R u63 Z2385 63),Z3830⟩,⟨Z626,(R Z1631 u31 31),(R (R Z2748 u119 119) u125 125),(R Z3967 u15 15)⟩,⟨(R u18 Z890 18),(R Z1901 u97 97),(R Z3094 u59 59),Z4078⟩,⟨(R u82 Z1119 82),(R u34 Z2128 34),Z3579,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1235,(R (R Z2218 u108 108) u111 111),Z3642⟩,⟨(R u65 Z443 65),(R (R Z1470 u31 31) u61 61),(R (R Z2537 u97 97) u114 114),Z3879⟩,⟨Z671,Z1763,(R Z2805 u114 114),Z3998⟩,⟨Z963,(R u104 Z2040 104),(R u63 Z3235 63),Z4157⟩⟩,⟨⟨Z172,(R u18 Z1302 18),Z2243,Z3724⟩,⟨Z532,Z1510,Z2636,(R Z3922 u23 23)⟩,⟨Z789,(R Z1796 u97 97),(R (R Z2961 u123 123) u125 125),(R Z4029 u23 23)⟩,⟨(R u82 Z1011 82),(R u104 Z2063 104),Z3335,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1364 u31 31) u59 59),Z2331,Z3787⟩,⟨Z581,(R u127 (R u95 Z1589 95) 127),(R Z2696 u114 114),Z3946⟩,⟨Z818,Z1872,Z2998,Z4060⟩,⟨Z1074,Z2102,Z3503,Z1074⟩⟩,⟨⟨Z345,Z1413,(R u63 Z2396 63),Z3841⟩,⟨(R Z639 u15 15),(R u34 (R u1 Z1663 1) 34),Z2753,(R Z3972 u15 15)⟩,⟨(R u82 Z903 82),(R u34 Z1911 34),(R (R Z3119 u123 123) u128 128),Z4105⟩,⟨(R u95 Z1166 95),(R u98 Z2152 98),Z3595,(R u95 Z1166 95)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1260,(R (R Z2222 u111 111) u123 123),Z3680⟩,⟨(R u65 Z450 65),Z1478,(R u34 (R u18 Z2557 18) 34),Z3883⟩,⟨(R Z719 u110 110),Z1770,(R (R Z2907 u119 119) u128 128),Z4015⟩,⟨(R u18 Z971 18),(R u104 Z2044 104),(R u63 Z3268 63),(R Z4163 u56 56)⟩⟩,⟨⟨Z194,(R u82 Z1322 82),(R Z2297 u61 61),Z3739⟩,⟨Z545,Z1533,(R (R Z2646 u119 119) u123 123),Z3928⟩,⟨Z794,(R u34 Z1813 34),Z2968,(R Z4033 u23 23)⟩,⟨Z1032,Z2076,Z3417,Z1032⟩⟩,⟨⟨Z300,(R u95 Z1372 95),Z2339,Z3799⟩,⟨(R Z613 u108 108),(R u127 (R u95 Z1597 95) 127),Z2706,(R Z3957 u56 56)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,Z3007,Z4068⟩,⟨(R u18 Z1088 18),(R Z2112 u97 97),Z3546,(R u18 Z1088 18)⟩⟩,⟨⟨(R u104 Z398 104),Z1430,(R Z2456 u40 40),Z3849⟩,⟨Z651,(R u34 Z1719 34),(R Z2776 u56 56),(R (R Z3977 u15 15) u56 56)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1938 98),Z3194,Z4111⟩,⟨(R (R Z1205 u23 23) u56 56),Z2171,Z3615,(R (R Z1205 u23 23) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1274,Z2229,Z3697⟩,⟨Z497,(R u95 Z1487 95),Z2597,(R Z3897 u15 15)⟩,⟨(R Z723 u110 110),Z1781,(R (R Z2934 u59 59) u61 61),(R Z4019 u23 23)⟩,⟨(R u18 Z981 18),(R u104 Z2051 104),Z3317,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1329 82),Z2320,Z3758⟩,⟨Z556,Z1541,(R Z2673 u56 56),(R Z3936 u56 56)⟩,⟨Z804,(R u98 Z1829 98),Z2978,(R Z4046 u56 56)⟩,⟨Z1053,Z2086,Z3458,Z1053⟩⟩,⟨⟨Z331,Z1381,Z2344,Z3809⟩,⟨(R Z617 u108 108),Z1618,(R (R Z2726 u55 55) u61 61),(R (R Z3963 u15 15) u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1894,Z3071,Z4074⟩,⟨(R u82 Z1108 82),Z2117,Z3572,(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1439,(R Z2461 u40 40),Z3860⟩,⟨Z657,(R u98 Z1735 98),Z2783,(R Z3981 u23 23)⟩,⟨(R Z938 u23 23),(R (R Z1979 u40 40) u55 55),(R Z3201 u61 61),Z4121⟩,⟨Z1214,Z2185,Z3619,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1226,(R Z2196 u59 59),Z3637⟩,⟨(R u1 Z426 1),Z1452,Z2512,Z3874⟩,⟨Z667,Z1751,Z2799,Z3987⟩,⟨Z953,Z1997,(R (R (R Z3227 u110 110) u125 125) u128 128),Z4143⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1290 18),Z2239,Z3719⟩,⟨Z520,Z1503,(R (R Z2620 u55 55) u59 59),Z3918⟩,⟨(R u95 Z767 95),Z1792,Z2958,(R Z4025 u23 23)⟩,⟨(R u82 Z998 82),(R u104 Z2058 104),Z3328,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1343,(R (R Z2327 u110 110) u125 125),Z3764⟩,⟨Z564,Z1548,Z2682,Z3942⟩,⟨Z813,Z1866,Z2994,Z4056⟩,⟨Z1069,Z2094,Z3495,Z1069⟩⟩,⟨⟨Z341,Z1401,(R u63 Z2388 63),Z3833⟩,⟨Z628,(R u95 Z1635 95),(R Z2749 u119 119),(R Z3969 u15 15)⟩,⟨(R u18 Z891 18),(R Z1903 u97 97),(R Z3096 u59 59),Z4083⟩,⟨(R u82 Z1120 82),(R u34 Z2132 34),Z3589,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1248,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3644⟩,⟨(R u65 Z446 65),(R (R Z1471 u31 31) u61 61),(R (R Z2538 u97 97) u114 114),Z3880⟩,⟨Z694,Z1764,(R u104 Z2897 104),Z4005⟩,⟨Z964,(R u104 Z2041 104),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4158 u56 56)⟩⟩,⟨⟨Z184,(R u18 Z1303 18),Z2276,Z3733⟩,⟨(R Z534 u15 15),Z1513,(R (R Z2641 u119 119) u123 123),Z3923⟩,⟨Z791,Z1799,(R (R Z2964 u123 123) u125 125),(R (R Z4030 u23 23) u56 56)⟩,⟨(R u82 Z1012 82),Z2064,Z3339,(R u82 Z1012 82)⟩⟩,⟨⟨Z244,(R (R Z1366 u31 31) u59 59),Z2332,Z3789⟩,⟨Z592,(R u127 (R u95 Z1592 95) 127),(R Z2697 u114 114),Z3949⟩,⟨Z819,Z1877,Z3001,(R Z4061 u56 56)⟩,⟨Z1076,Z2103,Z3505,Z1076⟩⟩,⟨⟨Z346,Z1424,(R u63 Z2399 63),Z3842⟩,⟨(R Z640 u15 15),(R u34 (R u1 Z1666 1) 34),Z2761,(R Z3973 u15 15)⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4108⟩,⟨(R Z1178 u119 119),(R u98 Z2163 98),Z3596,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1265,Z2224,Z3682⟩,⟨(R u65 Z452 65),Z1481,(R u34 (R u18 Z2560 18) 34),Z3884⟩,⟨(R Z720 u110 110),Z1777,Z2912,Z4016⟩,⟨(R u18 Z972 18),(R u104 Z2045 104),(R u63 Z3270 63),(R Z4164 u56 56)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1323 82),(R Z2299 u61 61),Z3745⟩,⟨Z547,Z1535,Z2647,Z3929⟩,⟨Z795,(R Z1824 u40 40),Z2969,Z4035⟩,⟨Z1043,Z2077,Z3422,Z1043⟩⟩,⟨⟨Z304,(R u95 Z1373 95),Z2341,Z3800⟩,⟨(R Z614 u108 108),(R u127 (R u95 Z1598 95) 127),(R (R Z2721 u55 55) u61 61),Z3960⟩,⟨(R u18 (R u1 Z836 1) 18),Z1887,(R Z3015 u114 114),Z4069⟩,⟨(R u18 Z1094 18),(R Z2114 u97 97),Z3553,(R u18 Z1094 18)⟩⟩,⟨⟨(R u104 Z399 104),Z1433,Z2458,Z3854⟩,⟨Z652,(R u34 Z1720 34),(R Z2779 u56 56),(R Z3978 u15 15)⟩,⟨Z917,(R u104 (R u98 Z1943 98) 104),(R Z3198 u61 61),Z4113⟩,⟨Z1210,Z2174,Z3616,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1277,Z2230,Z3703⟩,⟨Z498,Z1490,Z2604,(R Z3900 u23 23)⟩,⟨Z751,Z1782,(R (R Z2935 u59 59) u61 61),(R Z4020 u23 23)⟩,⟨(R u18 Z983 18),(R u104 Z2053 104),Z3318,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1332 82),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3759⟩,⟨Z557,Z1542,Z2678,Z3937⟩,⟨Z807,(R u104 (R u98 Z1837 98) 104),Z2989,Z4048⟩,⟨Z1058,Z2088,Z3488,Z1058⟩⟩,⟨⟨Z332,Z1394,Z2345,Z3816⟩,⟨Z618,(R Z1628 u31 31),Z2732,(R Z3964 u15 15)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1898,Z3085,(R Z4075 u56 56)⟩,⟨(R u82 Z1109 82),(R u34 Z2119 34),Z3574,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z420 1),Z1440,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3861⟩,⟨Z659,(R u98 Z1736 98),Z2787,(R Z3982 u23 23)⟩,⟨(R Z940 u23 23),(R (R Z1982 u40 40) u55 55),Z3221,Z4123⟩,⟨Z1215,(R Z2191 u59 59),Z3620,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1227,Z2211,Z3639⟩,⟨(R u65 Z440 65),Z1464,Z2513,Z3875⟩,⟨Z668,Z1752,(R Z2802 u114 114),Z3994⟩,⟨Z961,(R (R Z2010 u111 111) u119 119),(R (R Z3228 u110 110) u125 125),(R Z4145 u56 56)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1297 18),Z2240,Z3721⟩,⟨Z522,Z1504,Z2623,(R Z3919 u15 15)⟩,⟨(R Z772 u111 111),(R Z1794 u97 97),(R (R Z2959 u123 123) u125 125),(R Z4026 u23 23)⟩,⟨(R u82 Z1000 82),(R u104 Z2059 104),Z3331,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1349,(R (R Z2328 u111 111) u125 125),Z3765⟩,⟨Z565,(R u127 (R u95 Z1586 95) 127),Z2690,(R Z3943 u23 23)⟩,⟨Z814,Z1867,Z2995,Z4057⟩,⟨Z1070,Z2096,Z3496,Z1070⟩⟩,⟨⟨Z342,Z1404,(R u63 Z2390 63),Z3835⟩,⟨Z637,(R u95 Z1638 95),(R (R Z2750 u119 119) u125 125),(R Z3970 u15 15)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,Z3112,(R Z4095 u56 56)⟩,⟨(R u82 Z1121 82),(R u34 Z2134 34),Z3591,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1251,(R (R Z2220 u108 108) u123 123),Z3654⟩,⟨(R u65 Z447 65),(R (R Z1473 u31 31) u61 61),(R (R Z2539 u97 97) u114 114),Z3881⟩,⟨Z695,Z1765,(R u104 Z2901 104),(R Z4009 u56 56)⟩,⟨Z967,(R u104 Z2042 104),(R u63 Z3265 63),Z4161⟩⟩,⟨⟨Z185,(R u82 Z1316 82),Z2281,Z3735⟩,⟨Z542,Z1515,(R (R Z2642 u119 119) u123 123),Z3924⟩,⟨Z792,(R u34 Z1801 34),Z2965,(R Z4031 u23 23)⟩,⟨Z1021,Z2065,Z3341,Z1021⟩⟩,⟨⟨Z275,(R (R Z1367 u31 31) u59 59),Z2333,Z3791⟩,⟨Z593,(R u127 (R u95 Z1594 95) 127),(R Z2699 u114 114),Z3950⟩,⟨Z822,Z1880,Z3003,Z4064⟩,⟨(R u18 Z1077 18),Z2106,Z3521,(R u18 Z1077 18)⟩⟩,⟨⟨Z348,Z1427,Z2435,Z3847⟩,⟨Z648,(R u34 (R u1 Z1668 1) 34),Z2762,(R Z3975 u15 15)⟩,⟨(R u82 Z907 82),(R u104 (R u98 Z1932 98) 104),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4109⟩,⟨Z1182,(R (R Z2166 u108 108) u110 110),Z3613,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1268,Z2226,Z3684⟩,⟨(R Z483 u2 2),(R u95 Z1484 95),(R u34 (R u18 Z2561 18) 34),Z3885⟩,⟨(R Z721 u110 110),Z1778,Z2920,(R Z4017 u23 23)⟩,⟨(R u18 Z973 18),(R u104 Z2046 104),(R u63 Z3271 63),(R u18 Z973 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1325 82),(R Z2300 u61 61),Z3749⟩,⟨Z548,Z1536,Z2655,Z3930⟩,⟨Z796,(R u104 (R u98 Z1826 98) 104),Z2972,Z4038⟩,⟨(R Z1044 u23 23),Z2080,Z3446,(R Z1044 u23 23)⟩⟩,⟨⟨Z329,Z1375,Z2342,Z3803⟩,⟨(R Z615 u108 108),(R u127 (R u95 Z1599 95) 127),(R (R Z2722 u55 55) u61 61),(R Z3961 u15 15)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1892,(R Z3016 u114 114),Z4070⟩,⟨(R u82 Z1103 82),(R Z2115 u97 97),Z3559,(R u82 Z1103 82)⟩⟩,⟨⟨Z400,Z1436,(R Z2459 u40 40),Z3858⟩,⟨Z653,(R u34 Z1723 34),Z2781,(R Z3979 u15 15)⟩,⟨Z926,(R u104 (R u98 Z1944 98) 104),(R Z3199 u61 61),Z4115⟩,⟨Z1211,Z2177,Z3617,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1280,Z2231,Z3706⟩,⟨(R Z510 u66 66),Z1500,(R (R Z2615 u55 55) u59 59),Z3902⟩,⟨(R u95 Z753 95),Z1789,(R (R Z2938 u59 59) u61 61),(R Z4022 u23 23)⟩,⟨(R u18 Z985 18),(R u104 Z2054 104),Z3323,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1334 82),(R (R Z2324 u110 110) u111 111),Z3760⟩,⟨Z559,Z1545,Z2679,Z3938⟩,⟨Z809,Z1852,Z2990,Z4050⟩,⟨Z1059,Z2089,Z3489,Z1059⟩⟩,⟨⟨Z333,Z1395,Z2349,Z3817⟩,⟨Z624,(R Z1629 u31 31),Z2736,(R Z3965 u15 15)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1899 u97 97),(R Z3092 u59 59),Z4076⟩,⟨(R u82 Z1113 82),(R u34 Z2122 34),Z3575,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1441,Z2488,Z3866⟩,⟨Z660,(R u98 Z1739 98),Z2788,Z3984⟩,⟨Z949,(R (R Z1983 u40 40) u55 55),(R (R (R Z3224 u110 110) u125 125) u128 128),(R Z4129 u56 56)⟩,⟨Z1218,Z2192,Z3632,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1234,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3641⟩,⟨(R u65 Z441 65),(R (R Z1469 u31 31) u61 61),Z2525,Z3878⟩,⟨Z670,Z1754,(R Z2804 u114 114),Z3997⟩,⟨Z962,(R u104 Z2039 104),(R (R Z3229 u110 110) u128 128),(R Z4154 u56 56)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1299 18),Z2242,Z3722⟩,⟨Z528,Z1509,Z2624,Z3921⟩,⟨Z777,(R Z1795 u97 97),(R (R Z2960 u123 123) u125 125),(R Z4028 u23 23)⟩,⟨(R u82 Z1007 82),(R u104 Z2060 104),Z3333,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1363 u31 31) u59 59),Z2330,Z3773⟩,⟨Z571,(R u127 (R u95 Z1588 95) 127),Z2691,Z3945⟩,⟨Z816,Z1868,Z2997,Z4059⟩,⟨Z1071,Z2100,Z3498,Z1071⟩⟩,⟨⟨Z344,Z1407,(R u63 Z2394 63),Z3837⟩,⟨Z638,Z1644,(R (R Z2752 u119 119) u125 125),(R Z3971 u15 15)⟩,⟨(R u82 Z902 82),(R u34 Z1910 34),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4103⟩,⟨(R u95 Z1157 95),(R u98 Z2151 98),Z3593,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1259,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3665⟩,⟨(R u65 Z449 65),(R u95 Z1474 95),(R u34 (R u18 Z2551 18) 34),Z3882⟩,⟨Z698,Z1769,(R u104 Z2904 104),Z4012⟩,⟨Z970,(R u104 Z2043 104),(R u63 Z3267 63),(R Z4162 u56 56)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1319 82),Z2283,Z3737⟩,⟨Z543,Z1516,(R (R Z2645 u119 119) u123 123),Z3925⟩,⟨Z793,(R u34 Z1802 34),Z2966,(R Z4032 u23 23)⟩,⟨Z1023,Z2070,Z3395,Z1023⟩⟩,⟨⟨(R Z296 u66 66),(R u95 Z1368 95),Z2337,Z3794⟩,⟨Z597,(R u127 (R u95 Z1595 95) 127),Z2700,Z3952⟩,⟨Z827,Z1881,Z3004,Z4067⟩,⟨(R u18 Z1083 18),Z2109,Z3524,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z378 u40 40),Z1429,Z2448,Z3848⟩,⟨Z650,(R u34 (R u1 Z1669 1) 34),Z2763,(R Z3976 u15 15)⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),Z3177,(R Z4110 u56 56)⟩,⟨Z1199,Z2170,Z3614,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1271,Z2228,Z3686⟩,⟨Z486,(R u95 Z1485 95),Z2594,Z3886⟩,⟨(R Z722 u110 110),Z1780,(R (R Z2933 u59 59) u61 61),(R Z4018 u23 23)⟩,⟨(R u18 Z974 18),(R u104 Z2047 104),(R u63 Z3274 63),(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1328 82),(R Z2302 u61 61),Z3756⟩,⟨Z551,Z1539,(R Z2670 u56 56),Z3931⟩,⟨Z797,(R u98 Z1828 98),Z2977,Z4039⟩,⟨(R Z1046 u23 23),Z2083,Z3447,(R Z1046 u23 23)⟩⟩,⟨⟨Z330,(R u95 Z1379 95),Z2343,Z3806⟩,⟨(R Z616 u108 108),(R u95 Z1600 95),(R (R Z2724 u55 55) u61 61),(R Z3962 u15 15)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1893,(R Z3017 u114 114),Z4073⟩,⟨(R u82 Z1107 82),(R Z2116 u97 97),Z3561,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z415 1),Z1438,(R Z2460 u40 40),Z3859⟩,⟨Z654,(R u34 (R Z1729 u2 2) 34),Z2782,(R Z3980 u15 15)⟩,⟨Z937,Z1958,(R Z3200 u61 61),(R Z4120 u56 56)⟩,⟨Z1212,Z2183,Z3618,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1282,Z2233,Z3716⟩,⟨Z512,Z1501,(R (R Z2616 u55 55) u59 59),Z3906⟩,⟨(R u95 Z756 95),Z1790,Z2946,(R Z4023 u23 23)⟩,⟨(R u18 Z986 18),(R u104 Z2056 104),Z3325,(R u18 Z986 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1337,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3762⟩,⟨Z561,Z1546,Z2680,Z3939⟩,⟨Z810,Z1854,Z2991,Z4053⟩,⟨Z1064,Z2091,Z3491,Z1064⟩⟩,⟨⟨Z335,Z1399,Z2354,Z3823⟩,⟨Z625,(R Z1630 u31 31),(R (R Z2747 u119 119) u125 125),(R Z3966 u15 15)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1900 u97 97),(R Z3093 u59 59),Z4077⟩,⟨(R u82 Z1115 82),(R u34 Z2125 34),Z3578,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1443,Z2499,Z3868⟩,⟨Z664,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2793,Z3985⟩,⟨Z950,(R Z1984 u55 55),(R (R Z3225 u125 125) u128 128),(R Z4137 u56 56)⟩,⟨Z1223,(R Z2193 u59 59),Z3633,Z1223⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
