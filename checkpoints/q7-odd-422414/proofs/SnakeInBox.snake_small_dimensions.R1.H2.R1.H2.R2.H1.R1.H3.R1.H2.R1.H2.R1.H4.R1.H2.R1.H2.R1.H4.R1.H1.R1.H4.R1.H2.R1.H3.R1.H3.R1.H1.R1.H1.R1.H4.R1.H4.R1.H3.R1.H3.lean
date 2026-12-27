import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16912449571) (lf 155655) (lf 155655)) (lf 1400875) (lf 114363102478534) (lf 138554908754100)) (node (node (lf 2080497675) (lf 133057014022256) (lf 2080497675) (lf 2080497675)) (lf 92484965266054652776169490) (lf 1761367) (lf 3162407)) (node (lf 118209782161559) (lf 846779546229620890) (lf 6376054815) (lf 3457383)) (node (lf 87421577519247) (lf 963883583378350214) (lf 129207784521898) (lf 10939990040))) (node (node (node (lf 13355786375) (lf 119859250413626) (lf 13355786375) (lf 13355786375)) (lf 7315234859) (lf 132505178595529) (lf 139104597409980)) (node (lf 44533509398537) (lf 4094074931) (lf 1745049) (lf 3211577)) (node (lf 32437673615379) (lf 103916399665309) (lf 827491) (lf 3482023)) (node (lf 10805829777) (lf 1663051) (lf 130307900154029) (lf 10940022812))) (node (node (node (lf 1006739467) (lf 128656685744206) (lf 1006739467) (lf 1006739467)) (lf 3288653839) (lf 63228026200147) (lf 3260675)) (node (lf 12013707411) (lf 12282290327) (lf 120960977551514) (lf 3293509)) (node (lf 120407194820747) (lf 401441) (lf 127558852821158) (lf 3375485)) (node (lf 1384611) (lf 129206509461643) (lf 132506990543024) (lf 100066161770526))) (node (node (node (lf 15944059559947) (lf 14630715482) (lf 15944059559947) (lf 15944059559947)) (lf 3288670225) (lf 1089990970954121427) (lf 3244315)) (node (lf 30238650343447) (lf 33539064487979) (lf 121510733455517) (lf 3473751)) (node (lf 8117414157133615939732) (lf 56630151028807) (lf 132506789159081) (lf 10939924496)) (node (lf 127004935774343) (lf 13758980237) (lf 133605831098546) (lf 13825064995)))) (node (node (node (node (lf 1335431) (lf 113261912113206) (lf 1335431) (lf 1335431)) (lf 3959775243) (lf 113813011087502) (lf 1693423836756607080)) (node (node (lf 43432789794823) (lf 138554706460786) (lf 43432789794823) (lf 43432789794823)) (lf 133602945179827) (lf 1540282755446259734) (lf 3244331)) (node (lf 7895918115861830975622) (lf 4094124061) (lf 14832771233) (lf 3342697)) (node (lf 18144022470673) (lf 5436416071) (lf 62129722712109) (lf 113259898847256))) (node (node (node (lf 11208417415) (lf 131953878499386) (lf 11208417415) (lf 11208417415)) (lf 11879686315) (lf 132505178595473) (lf 1056863)) (node (lf 7674566190327676371080) (lf 12685058227) (lf 51133398278219) (lf 3506491)) (node (lf 50031738740763) (lf 139100906021021) (lf 1892455) (lf 3424627)) (node (lf 10805780625) (lf 58829979607051) (lf 1080994218401956012) (lf 113260167282716))) (node (node (node (lf 5033287691) (lf 138552290541646) (lf 5033287691) (lf 5033287691)) (lf 166029477330958) (lf 63227757748243) (lf 3449251)) (node (lf 14161207443) (lf 450601) (lf 51133398294557) (lf 3244363)) (node (lf 8043618172539944263826) (lf 614467) (lf 66528037642343) (lf 3539325)) (node (lf 1482921) (lf 1053962173263995018) (lf 64329148555315) (lf 119857371365406))) (node (node (node (lf 95118293082253) (lf 16107044965) (lf 95118293082253) (lf 95118293082253)) (lf 132503030800529) (lf 1744981) (lf 3408159)) (node (lf 47830836371475) (lf 1414163272303001642) (lf 16980353237) (lf 3440987)) (node (lf 18144022454295) (lf 56630151012359) (lf 59930564976683) (lf 117657408552976)) (node (lf 1384489) (lf 15906611405) (lf 66528306159669) (lf 14630469667)))) (node (node (node (node (lf 89070240874630) (lf 126456051843126) (lf 89070240874630) (lf 89070240874630)) (lf 90068884532266470469812234) (lf 62127843434569) (lf 68726792364093)) (node (lf 113809185431687) (lf 133602945163411) (lf 14430036119) (lf 3457327)) (node (lf 720660063086346376) (lf 33539064438813) (lf 63229100089443) (lf 3539307)) (node (lf 2214830105) (lf 1646791) (lf 110016382146554406048989228) (lf 126454038577176))) (node (node (node (lf 84122371432583) (lf 14630469699) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 16174948553) (lf 1056893)) (node (lf 7674638256168252833928) (lf 3691405351) (lf 12765570287955624935450) (lf 3408193)) (node (lf 102814874558611) (lf 1135011022429913260) (lf 1612345848116297798) (lf 3342709)) (node (lf 417827) (lf 120410416455883) (lf 62129722695729) (lf 126454307012636))) (node (node (node (lf 10403029131) (lf 128657222615126) (lf 10403029131) (lf 10403029131)) (lf 7583703085) (lf 133605092925651) (lf 3383707)) (node (lf 7748434236364146507923) (lf 8120623129) (lf 68725718491165) (lf 3490127)) (node (lf 51129505521691) (lf 827477) (lf 66527500754985) (lf 3441023)) (node (lf 3691323431) (lf 7315497035) (lf 1666395641519685682) (lf 131951999451166))) (node (node (node (lf 918828892453707914) (lf 128658296356966) (lf 918828892453707914) (lf 918828892453707914)) (lf 32439284441139) (lf 1745107) (lf 3522847)) (node (lf 47832447049751) (lf 12685107379) (lf 16980353181) (lf 3318163)) (node (lf 52228882915343) (lf 127007486189767) (lf 1630361895557480490) (lf 128652524994576)) (node (lf 7046832169) (lf 1695823) (lf 68727597867061) (lf 15704342563)))) (node (node (node (node (lf 2617434119) (lf 12214796342) (lf 2617434119) (lf 2617434119)) (lf 837764100167843978) (lf 14027448525) (lf 14020102025498287898684)) (node (lf 711647915559436422) (lf 8929043885775664726162) (lf 14430150809) (lf 3277107)) (node (lf 50029859676187) (lf 8389107765) (lf 133606435250403) (lf 3285391)) (node (lf 88521357631641) (lf 15638077641) (lf 132507057873101) (lf 10201530392))) (node (node (node (lf 110511187435657) (lf 117661569302606) (lf 110511187435657) (lf 110511187435657)) (lf 15906349229) (lf 8855378520966094717072) (lf 3162371)) (node (lf 5570224147) (lf 1396146124410372118) (lf 120410684874907) (lf 3547567)) (node (lf 120409073885339) (lf 1499295) (lf 128108608643271) (lf 3449251)) (node (lf 1466531) (lf 120410282221707) (lf 13577380161131920359472) (lf 10469965852))) (node (node (node (lf 13624270987) (lf 138552827412566) (lf 13624270987) (lf 13624270987)) (lf 925745) (lf 133605361377491) (lf 3457297)) (node (lf 954862087519273109) (lf 991273) (lf 14832853197) (lf 3342675)) (node (lf 103914654638235) (lf 1745101) (lf 108807751456828358694338600) (lf 83572547584016)) (node (lf 6912532487) (lf 7315496973) (lf 134156727894226) (lf 12214255651))) (node (node (node (lf 43431850270727) (lf 138553901154406) (lf 43431850270727) (lf 43431850270727)) (lf 32439284424723) (lf 1810645) (lf 3227941)) (node (lf 87421443301523) (lf 103916399648923) (lf 6376087639) (lf 3309923)) (node (lf 10551960965571011592206) (lf 127008023109831) (lf 129758144512202) (lf 138548129792016)) (node (lf 15637749927) (lf 12322848423588720590862) (lf 139104664576213) (lf 16241279011))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16912769148) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3959791659) (lf 936862535504150670) (lf 134706416484532)) (node (node (lf 43432789794827) (lf 16107110512) (lf 43432789794827) (lf 43432789794827)) (lf 92487031301390908245950482) (lf 47834326425623) (lf 3211559)) (node (lf 118208171532435) (lf 1548349) (lf 6375989279) (lf 3178857)) (node (lf 720663361889681550) (lf 1035941177416278150) (lf 1941613) (lf 100065759117336))) (node (node (node (lf 10134610055) (lf 12483076154) (lf 10134610055) (lf 10134610055)) (lf 4094042157) (lf 114912858284177) (lf 139104597278908)) (node (lf 82208726765350394861289480) (lf 499765) (lf 1646745) (lf 3359035)) (node (lf 50029859659795) (lf 139100906021045) (lf 860261) (lf 3539313)) (node (lf 88521223381137) (lf 50033081294923) (lf 139104396091597) (lf 100066027552796))) (node (node (node (lf 2885787659) (lf 131955220676686) (lf 2885787659) (lf 2885787659)) (lf 2886000655) (lf 63227623530515) (lf 3293443)) (node (lf 14161191059) (lf 100617260679318) (lf 120410617757850) (lf 3342661)) (node (lf 120409073868947) (lf 1056817) (lf 127558852591782) (lf 3391869)) (node (lf 1417379) (lf 129207314768011) (lf 132506722107568) (lf 102265185058846))) (node (node (node (lf 24740957921293) (lf 138553095848026) (lf 24740957921293) (lf 24740957921293)) (lf 7583703081) (lf 981902380739747986) (lf 3375389)) (node (lf 47830836387863) (lf 33539064487963) (lf 139103053766861) (lf 3490135)) (node (lf 8117414157133615939724) (lf 56630687899719) (lf 128108541313192) (lf 100065222246416)) (node (lf 127005875298439) (lf 14832771277) (lf 2007157) (lf 13825761358)))) (node (node (node (node (lf 1204363) (lf 117659958689846) (lf 1204363) (lf 1204363)) (lf 7181131819) (lf 1712209) (lf 2072701)) (node (node (lf 5301723143) (lf 16912449656) (lf 5301723143) (lf 5301723143)) (lf 133603213615283) (lf 12617996332616565440534) (lf 3309867)) (node (lf 1253401) (lf 8389107771) (lf 1712289) (lf 3359083)) (node (lf 2214846493) (lf 7047028807) (lf 68726792478765) (lf 117657945423896))) (node (node (node (lf 13356032135) (lf 12483231802) (lf 13356032135) (lf 13356032135)) (lf 12684992683) (lf 16174948557) (lf 25636634718)) (node (lf 7674638247921714299016) (lf 16443154611) (lf 50033349713947) (lf 3522875)) (node (lf 85232590957988797898440714) (lf 139100905971869) (lf 57731273482311) (lf 3539315)) (node (lf 725166411895472272) (lf 99739700883462732043010058) (lf 1135037413930401964) (lf 117658213859356))) (node (node (node (lf 2885902347) (lf 119861129461846) (lf 2885902347) (lf 2885902347)) (lf 166029074677774) (lf 102157552558725185994768402) (lf 3482023)) (node (lf 12013756563) (lf 450585) (lf 68725718605901) (lf 3342667)) (node (lf 8043618172539944263818) (lf 680003) (lf 62129454243913) (lf 3359103)) (node (lf 1482925) (lf 1679437) (lf 64329148424243) (lf 10604027934))) (node (node (node (lf 112710479126669) (lf 16241279077) (lf 112710479126669) (lf 112710479126669)) (lf 97318323159184) (lf 6241820755) (lf 3440927)) (node (lf 47832446984211) (lf 1414163272303001626) (lf 14832803997) (lf 3490139)) (node (lf 18144022454287) (lf 56630687883271) (lf 1630362445917470794) (lf 119856431841296)) (node (lf 3288670247) (lf 14832738445) (lf 68727329415253) (lf 14631067738)))) (node (node (node (node (lf 1543626759) (lf 128655075131446) (lf 1543626759) (lf 1543626759)) (lf 129205167038635) (lf 44535523123217) (lf 14020102025498824900700)) (node (lf 113810124972175) (lf 133603213598867) (lf 118211661586583) (lf 3506479)) (node (lf 1269787) (lf 68723570860077) (lf 106993846205060452603936802) (lf 3178861)) (node (lf 2214830097) (lf 15638012103) (lf 110016824868412175078228012) (lf 128653061865496))) (node (node (node (lf 92918464454791) (lf 16107044931) (lf 92918464454791) (lf 92918464454791)) (lf 11879686285) (lf 14027399313) (lf 8658034801)) (node (lf 1204243) (lf 3691405335) (lf 12765570287405265141786) (lf 3440961)) (node (lf 120407060603027) (lf 1135011022027194524) (lf 1612345848116297766) (lf 3252619)) (node (lf 811043) (lf 129206509478091) (lf 13577380161132188991568) (lf 128653330300956))) (node (node (node (lf 13624254603) (lf 131955757547606) (lf 13624254603) (lf 13624254603)) (lf 401449) (lf 118211795902611) (lf 3522823)) (node (lf 10182981059645284720658) (lf 434201) (lf 12839352759550854397980) (lf 3539279)) (node (lf 85835946946058649289785356) (lf 11953940565911115726914) (lf 66528037642313) (lf 3473791)) (node (lf 6912548903) (lf 6241787981) (lf 1666395090623021106) (lf 133051511095326))) (node (node (node (lf 1171471) (lf 131956831289446) (lf 1171471) (lf 1171471)) (lf 63225610018867) (lf 14832804051) (lf 3293473)) (node (lf 47832446984199) (lf 12685107371) (lf 139103053717661) (lf 3514795)) (node (lf 10551960966121102983190) (lf 113812943986823) (lf 130307900334283) (lf 131951059927056)) (node (lf 860201) (lf 43435743043599) (lf 112434528969722038816768052) (lf 15704809578)))) (node (node (node (node (lf 4764917767) (lf 138550679928886) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 132505178595533) (lf 139104664527069)) (node (lf 927820697673220230) (lf 8929061900174174208146) (lf 1761481) (lf 3309875)) (node (lf 32437539397651) (lf 4094009373) (lf 128658297348258) (lf 3375473)) (node (lf 10805829789) (lf 1908937) (lf 132507057873069) (lf 138548666662936))) (node (node (node (lf 900812294115631238) (lf 119860592590926) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906218125) (lf 1728595) (lf 3187075)) (node (lf 3422773267) (lf 12282388647) (lf 120960977617098) (lf 3178821)) (node (lf 102815008776339) (lf 12483739806) (lf 128108608643239) (lf 3539321)) (node (lf 1859747) (lf 129206375243915) (lf 132507057856721) (lf 138548935098396))) (node (node (node (lf 11476885643) (lf 14630559834) (lf 11476885643) (lf 11476885643)) (lf 7583703057) (lf 120410953375891) (lf 3227925)) (node (lf 1237015) (lf 991257) (lf 16980353243) (lf 3359063)) (node (lf 103914386186389) (lf 14228750536) (lf 108807751488355205353373736) (lf 85771570872336)) (node (lf 56628540137479) (lf 14027432139) (lf 134156727894194) (lf 12215148598))) (node (node (node (lf 2080514063) (lf 131957099724906) (lf 2080514063) (lf 2080514063)) (lf 63225878470707) (lf 2007253) (lf 3260709)) (node (lf 100615582834835) (lf 103916399583387) (lf 6376087631) (lf 3342691)) (node (lf 88521357615247) (lf 118211393151111) (lf 129758144512170) (lf 85772107743256)) (node (lf 11879653513) (lf 12322848423038629232654) (lf 139104664576181) (lf 16241680498))))) (node (node (node (node (node (lf 1138823) (lf 102266795671606) (lf 1138823) (lf 1138823)) (lf 7181017131) (lf 114363102478478) (lf 138554908508340)) (node (node (lf 5301723147) (lf 138554572243056) (lf 5301723147) (lf 5301723147)) (lf 92487031319405306755432466) (lf 1540282755446358086) (lf 3309863)) (node (lf 118209782145171) (lf 4094124085) (lf 1810641) (lf 3260777)) (node (lf 1318945) (lf 1035945575462789254) (lf 68727060930667) (lf 102264782405656))) (node (node (node (lf 11208351879) (lf 126456320278586) (lf 11208351879) (lf 11208351879)) (lf 7315267629) (lf 16174948559) (lf 139104060407996)) (node (lf 97316511015049) (lf 958517) (lf 117661972889752) (lf 3391803)) (node (lf 32437673615371) (lf 103916399599773) (lf 893029) (lf 3359091)) (node (lf 10805813401) (lf 58829979639883) (lf 139104396091565) (lf 102265050841116))) (node (node (node (lf 1812062219) (lf 133054732320846) (lf 1812062219) (lf 1812062219)) (lf 166029477363750) (lf 63228026216531) (lf 3326211)) (node (lf 10403111059) (lf 450613) (lf 1810525) (lf 3211591)) (node (lf 120409073868939) (lf 1441222253529661472) (lf 127008761233574) (lf 3416479)) (node (lf 1482915) (lf 981897982156300426) (lf 1085497268139327664) (lf 113260301500446))) (node (node (node (lf 9887797121270329483274) (lf 15435874405) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7583703057) (lf 1089988771796639890) (lf 3391773)) (node (lf 47832447000599) (lf 33539064422427) (lf 121510733389981) (lf 3359067)) (node (lf 8117414155484147122316) (lf 56630687948871) (lf 131957033337000) (lf 102264245534736)) (node (lf 819747502366670982) (lf 15906513101) (lf 68727597867123) (lf 14362001443)))) (node (node (node (node (lf 1335435) (lf 119858981978166) (lf 1335435) (lf 1335435)) (lf 7181000715) (lf 62127843434573) (lf 68727329366109)) (node (lf 5301854223) (lf 102816619585683) (lf 14430134471) (lf 3359023)) (node (lf 1677910037) (lf 33539064504349) (lf 14765654176) (lf 3391851)) (node (lf 2214846489) (lf 7047094345) (lf 68727060930637) (lf 119856968712216))) (node (node (node (lf 7305658333200028598407) (lf 138550948364346) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611234445) (lf 14027432081) (lf 8658067577)) (node (lf 7674638256168252850316) (lf 16443220149) (lf 12765570287955625001034) (lf 3350935)) (node (lf 87421711769747) (lf 139100905906333) (lf 57731273252903) (lf 3277173)) (node (lf 319523) (lf 99740291179273090748661770) (lf 1135039063399170220) (lf 119857237147676))) (node (node (node (lf 5033385995) (lf 14362124374) (lf 5033385995) (lf 5033385995)) (lf 1450033) (lf 102158438002440724053245970) (lf 3514795)) (node (lf 14161240211) (lf 991287) (lf 68725718605853) (lf 3359055)) (node (lf 1286173) (lf 811075) (lf 62129454243881) (lf 3383707)) (node (lf 98967590600866) (lf 5436448843) (lf 1666395641519816786) (lf 126454441230366))) (node (node (node (lf 774704907479523466) (lf 983141) (lf 774704907479523466) (lf 774704907479523466)) (lf 131953275011240) (lf 7852433491) (lf 3473695)) (node (lf 30238650327047) (lf 1414163272302936090) (lf 16980353229) (lf 3178845)) (node (lf 18144022421519) (lf 98530627489893313900199942) (lf 1630362445917470762) (lf 9664503824)) (node (lf 335911) (lf 15906480269) (lf 68727329415221) (lf 15435874339)))) (node (node (node (node (lf 2617368583) (lf 131953610063926) (lf 2617368583) (lf 2617368583)) (lf 129204227498123) (lf 62127843434513) (lf 14020102025498824900668)) (node (lf 113810124955787) (lf 6863008549520194945170) (lf 118211594469526) (lf 3522863)) (node (lf 17044376608787) (lf 68723570860061) (lf 106994141352965631956762658) (lf 3244397)) (node (lf 2214797329) (lf 13490512009) (lf 110016824881924623227781164) (lf 131951596797976))) (node (node (node (lf 92919001325703) (lf 16241279043) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 132505178546321) (lf 1056889)) (node (lf 1812127763) (lf 3691307031) (lf 121510733439179) (lf 3473729)) (node (lf 102814874558603) (lf 1532087) (lf 1612345848116068390) (lf 3375481)) (node (lf 1368227) (lf 113813212455051) (lf 13577380161132188991536) (lf 131951865233436))) (node (node (node (lf 10403045515) (lf 133055269191766) (lf 10403045515) (lf 10403045515)) (lf 7583703081) (lf 133605361361107) (lf 3293449)) (node (lf 86321931657363) (lf 991285) (lf 12839492372788570325020) (lf 3342673)) (node (lf 85837127663781805736280084) (lf 1679561) (lf 66528037642281) (lf 3506559)) (node (lf 3691307015) (lf 7315529805) (lf 134706483716307) (lf 10604183582))) (node (node (node (lf 17043571204107) (lf 133056342933606) (lf 17043571204107) (lf 17043571204107)) (lf 63225878454323) (lf 16443416787) (lf 3178789)) (node (lf 84022336846697872777953286) (lf 12685107355) (lf 139103053652125) (lf 3162467)) (node (lf 10551960966121102983182) (lf 127008023060679) (lf 130307900137643) (lf 133050571571216)) (node (lf 11879653543) (lf 12322848423588720623686) (lf 112434676543674628493180980) (lf 16107044899)))) (node (node (node (node (lf 4765048839) (lf 113262180548666) (lf 4765048839) (lf 4765048839)) (lf 3288703019) (lf 114912858316945) (lf 139104664395965)) (node (lf 1187857) (lf 1482805) (lf 1761433) (lf 3424567)) (node (lf 32437539397643) (lf 8389107757) (lf 133056343859362) (lf 3441009)) (node (lf 88521357598865) (lf 1646729) (lf 139104127639757) (lf 86871887822876))) (node (node (node (lf 900812294652502150) (lf 13825253454) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288686631) (lf 50033618231379) (lf 3195139)) (node (lf 5570256915) (lf 12282388631) (lf 990912328639266970) (lf 3227973)) (node (lf 120407194820755) (lf 499761) (lf 127008828350631) (lf 3187075)) (node (lf 368681) (lf 129207314800843) (lf 132506990739664) (lf 10603487262))) (node (node (node (lf 13624369291) (lf 126458467762266) (lf 13624369291) (lf 13624369291)) (lf 3288702993) (lf 133605092909203) (lf 3211543)) (node (lf 47830433718291) (lf 11511308763640348606488) (lf 14832853149) (lf 3408215)) (node (lf 6936696433977169445004) (lf 1630279) (lf 132506789404873) (lf 86871082516496)) (node (lf 88859811120682653817520134) (lf 14832738507) (lf 134156727763122) (lf 12482723875))) (node (node (node (lf 43432789811215) (lf 15704457322) (lf 43432789811215) (lf 43432789811215)) (lf 63225610002451) (lf 16443482325) (lf 3309861)) (node (lf 118207768879251) (lf 12550824091) (lf 6376087583) (lf 3359079)) (node (lf 10805829787) (lf 127007486173319) (lf 1062978719843958954) (lf 86871619387416)) (node (lf 15637815465) (lf 114912858300615) (lf 134706483601589) (lf 983075))))) (node (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 114363102445710) (lf 8121131113)) (node (node (lf 2080497671) (lf 16241328242) (lf 2080497671) (lf 2080497671)) (lf 100617462112403) (lf 1540282755446358038) (lf 3162411)) (node (lf 118209782145159) (lf 4094124077) (lf 1810593) (lf 3309929)) (node (lf 18144022470681) (lf 1646665) (lf 62129722712141) (lf 10201096216))) (node (node (node (lf 13355835527) (lf 128655343566906) (lf 13355835527) (lf 13355835527)) (lf 7315365933) (lf 14027448465) (lf 1139544861982818492)) (node (lf 97317584773263) (lf 7852236853) (lf 1794139) (lf 3473723)) (node (lf 50029859659787) (lf 139100906021037) (lf 958565) (lf 3391859)) (node (lf 10805813393) (lf 50033081278475) (lf 139104127393965) (lf 10469531676))) (node (node (node (lf 2885804043) (lf 13825409102) (lf 2885804043) (lf 2885804043)) (lf 166029477363726) (lf 50033618214931) (lf 3350935)) (node (lf 12013723795) (lf 8120623157) (lf 68725718605909) (lf 3342663)) (node (lf 6862900449933387776138) (lf 581699) (lf 1908841) (lf 3441021)) (node (lf 1417385) (lf 1053955576194228362) (lf 1990771) (lf 117658348077086))) (node (node (node (lf 86321394720907) (lf 15704342629) (lf 86321394720907) (lf 86321394720907)) (lf 132503030833297) (lf 1089990970819895442) (lf 3359007)) (node (lf 30238650327059) (lf 32439015923739) (lf 139103053766813) (lf 3391835)) (node (lf 1302559) (lf 47834057990151) (lf 1925227) (lf 113259361976336)) (node (lf 1035920284480454790) (lf 14027432077) (lf 66528306159701) (lf 14362632278)))) (node (node (node (node (lf 1335443) (lf 12214640694) (lf 1335443) (lf 1335443)) (lf 58827831861259) (lf 44535523155985) (lf 68727329366077)) (node (lf 113809185431691) (lf 133603213631667) (lf 14430134423) (lf 3408175)) (node (lf 10268876937) (lf 68723570860085) (lf 1859683) (lf 3457387)) (node (lf 2214846481) (lf 14027399367) (lf 68727060930605) (lf 10201374744))) (node (node (node (lf 9740205152083657170950) (lf 14362001475) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15906218155) (lf 132505178579089) (lf 8658067569)) (node (lf 7674638256168252850312) (lf 1499191) (lf 12765570287955625000986) (lf 3375425)) (node (lf 120407194837147) (lf 851282596235411612) (lf 56631493189671) (lf 3309941)) (node (lf 352291) (lf 99740291233316286277107722) (lf 1974385) (lf 10469810204))) (node (node (node (lf 5033517067) (lf 126458199326806) (lf 5033517067) (lf 5033517067)) (lf 401453) (lf 120410953392339) (lf 3547567)) (node (lf 14161436819) (lf 8120623145) (lf 68725718556701) (lf 3457359)) (node (lf 33537319477275) (lf 827469) (lf 66527500755017) (lf 3408255)) (node (lf 1368103) (lf 6241755211) (lf 1666395641519816754) (lf 128653464518686))) (node (node (node (lf 918828891648401546) (lf 16912449637) (lf 918828891648401546) (lf 918828891648401546)) (lf 1466419) (lf 7852499029) (lf 3490079)) (node (lf 47830836371463) (lf 1414162721943142426) (lf 14832738461) (lf 3244381)) (node (lf 17044242358287) (lf 118211393167559) (lf 1630362445917274154) (lf 126453501706256)) (node (lf 401449) (lf 8707854109071898132620) (lf 68727597867093) (lf 15436374118)))) (node (node (node (node (lf 4764852231) (lf 133053121708086) (lf 4764852231) (lf 4764852231)) (lf 129205167022219) (lf 12396576851988690042896) (lf 14020102025498824769596)) (node (lf 113810124955783) (lf 8929061901273753084066) (lf 1761493) (lf 3162419)) (node (lf 32437673631771) (lf 4094074909) (lf 106994141370980030466244642) (lf 3342701)) (node (lf 10625473221738958618640) (lf 1712329) (lf 139104396091627) (lf 133051108442136))) (node (node (node (lf 92919001391241) (lf 983107) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 16174948497) (lf 1056881)) (node (lf 3422740499) (lf 30239992635415) (lf 121510733373595) (lf 3522881)) (node (lf 120407060603019) (lf 1532063) (lf 1612345298024710182) (lf 3424633)) (node (lf 1400995) (lf 129207314784459) (lf 13577380161132188794928) (lf 133051376877596))) (node (node (node (lf 11476787339) (lf 14362280022) (lf 11476787339) (lf 11476787339)) (lf 401425) (lf 120410819158163) (lf 3244301)) (node (lf 954862087250813074) (lf 335897) (lf 14832853205) (lf 3277139)) (node (lf 85837127663781805736280076) (lf 1745097) (lf 108807456308923179341512744) (lf 3539327)) (node (lf 6912663591) (lf 7315628109) (lf 133605898215603) (lf 138549069316126))) (node (node (node (lf 17043571204103) (lf 15436021862) (lf 17043571204103) (lf 17043571204103)) (lf 63225475784723) (lf 14295916693) (lf 3195173)) (node (lf 84023517546404981246148614) (lf 103916399648939) (lf 9298154428528259072156) (lf 3260771)) (node (lf 10551960966121102950414) (lf 127007083520135) (lf 129207851638955) (lf 9664659472)) (node (lf 11342766217) (lf 12322848423588720623630) (lf 112434676557187076642734132) (lf 16107462768)))) (node (node (node (node (lf 79187223900077411688054791) (lf 117660227125306) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 4094009387) (lf 14027448521) (lf 139104597410012)) (node (lf 26939175854093) (lf 434227) (lf 14430052505) (lf 3522871)) (node (lf 50031738724379) (lf 8389107741) (lf 133056612294818) (lf 3457393)) (node (lf 10805829785) (lf 15638012041) (lf 139104127639725) (lf 10469269532))) (node (node (node (lf 1138699) (lf 126457662455886) (lf 1138699) (lf 1138699)) (lf 3288686607) (lf 63227757764691) (lf 3227907)) (node (lf 5570453523) (lf 100617327796375) (lf 120960977617050) (lf 3260741)) (node (lf 102815008776331) (lf 499745) (lf 127558852821190) (lf 3219847)) (node (lf 10773348927599370633250) (lf 120410416439435) (lf 132506990739632) (lf 10940039198))) (node (node (node (lf 13624500363) (lf 131956025983066) (lf 13624500363) (lf 13624500363)) (lf 7583703085) (lf 133605361344659) (lf 3277079)) (node (lf 17044108140551) (lf 1531963) (lf 139103053766869) (lf 3424599)) (node (lf 8117288054694580748428) (lf 47834058006599) (lf 132506789404841) (lf 9663963152)) (node (lf 127005875314855) (lf 15906480331) (lf 1099011914909499570) (lf 12483584058))) (node (node (node (lf 5301739535) (lf 138554169589866) (lf 5301739535) (lf 5301739535)) (lf 63225878437907) (lf 16443416725) (lf 3326245)) (node (lf 100615582834823) (lf 102816351084699) (lf 6376054863) (lf 3424615)) (node (lf 10805829775) (lf 127008023044231) (lf 129758144315562) (lf 10200834072)) (node (lf 1044931881915957384) (lf 113813078204559) (lf 139104664330421) (lf 1335416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14ca446c5250b25 0xd6a447c1ad0366 0xe3c2024891872e 0xd7429848938812) (w 0x225e12c85b8912b 0x1bf244cc07b048d 0x1d3433346fd8e9a 0x1aba44ec6af1137)) (q (w 0x22741a2489f8e9a 0x228e09481729143 0x1ada452c41d0809 0x1ce433546b78c9e) (w 0x1ce439b48a78dfe 0x1c72359c6b31153 0x14fa39bc7370e72 0x127c1ad48ab8a32))) (q (q (w 0x22b63a6868c893f 0x2092457c5490c11 0x18aa458c85d0252 0x22d632688b38eaa) (w 0x22e60bb88b78cde 0x22ee328874b0c55 0x1d3435148bd8e6a 0x1b04378867c8d47)) (q (w 0x1c0245fc353037e 0x230629b87018c96 0x1a3245ec8bd115d 0xef425d468d913e) (w 0x23160fc85649187 0x101c448c3db1121 0x23263a6871a918f 0x152431585b90e96)))) (q (q (q (w 0x1074211835a9197 0xed61da835a8847 0x5d4338c64f0ce1 0x233631587570252) (w 0x164c33c87330e29 0x75c1224593837e 0x2346456871a919f 0x234e34887210cd9)) (q (w 0x101a46ac3090f69 0x4a40ba48d786ba 0x231e463840891b3 0x91a44bc549112d) (w 0x23763e188db8416 0x237e0dc82930021 0x1a5a470c427080d 0xa0c33a86978e7a))) (q (q (w 0x234c0ba48e3837e 0x239e35186ae91cb 0x196a474c5970b79 0x224232bc6570e66) (w 0x12fc286865b88e2 0x1ccc35e48eb8982 0x134e26983530dde 0x5da377c5970af1)) (q (w 0x42476c345113a 0x19443a048ef8fce 0x23c639086ce8ca3 0x1a4c368c6f30da1) (w 0x1926324869c8d27 0x1f22328c6510ccd 0x1d34372466789f2 0x1b9632686a88d3b))))) (q (q (q (q (w 0x19a4479c7450d49 0x1b9637286ea91eb 0x1d023f5c7eb0021 0x13e442c48f78d3a) (w 0x200c00848f990c6 0x1f7e3ef80109007 0x100247dc41f06b5 0x136447d48fd86f2)) (q (w 0x1d463a8862a91f7 0xd6c27684190a19 0xd6a47fc4a30942 0x1302480c4ed09d2) (w 0x127a481c4e30762 0x192c348449f8932 0x241e35a8249120b 0x522484c8ad0e81))) (q (q (w 0xd6a0a4c14b0016 0x140442c414b8832 0x140441c490b8fae 0x13fc3e3490d8f8a) (w 0xbaa486c90d0a06 0x224425d490f84de 0x1b7a488c4db0a1a 0x19ae33586df8e72)) (q (w 0x1d3436d49138912 0x1f6e3ed80108db7 0x18ac34887210ea5 0x1a5248ac2490d23) (w 0xb3442b46958c9e 0x138c1ad49179016 0x246e3a287429233 0x19da326c64d0cdd)))) (q (q (q (w 0x19be0df86a10e7e 0x1a8640488ff1035 0xd4a3f3c7e70399 0x191c33f491d8d76) (w 0xefc2604647837e 0x247e19b88048cff 0xd12490c5190af5 0x1d143734907920e)) (q (w 0x1f5a491c6dd0dcf 0x18d43ea49258c5a 0x24a631a8856924f 0x24ae42484251109) (w 0x150a496c5a30b81 0x16404c492f8abe 0xd6a498c4070802 0x24ce286840107ba))) (q (q (w 0x1f1a49ac91302ed 0x13f442546678cce 0x12ea333c6670a02 0xc243dd4937877e) (w 0x227c3a549398616 0xc7c3a5c62b068a 0x1f5427e8860913f 0x24f62a485349277)) (q (w 0x24fe3ea8503108d 0x25063ea850110ad 0xb76436866f05b9 0x1f3a337c7e30021) (w 0x250e3e987e38a22 0x251612488d302ed 0x170a0f3c1b503cd 0x158a4a3c1f503f2)))))) (q (q (q (q (q (w 0x25262e085bf0732 0x170a3aac6f30ea9 0x1c7a4a5c3970736 0x15fc28f494d8c96) (w 0x8e42bf494f80ba 0x1d3438549518456 0x25561be840692a7 0x255e18a820b05d9)) (q (w 0x1ca24acc8d10b69 0x232438547298e72 0x1d34392470b8b6a 0x130c1ee83c68e4b) (w 0x75c42e474d897e 0x1cf431c495b901a 0x6fc001867512bb 0x2586102820d12bf))) (q (q (w 0x1c9a4b1c5e50fa9 0x1c9439a47278e8a 0x2596105824a8e4b 0x21f24b3c39d0075) (w 0x258c3eb4969859a 0x91c346834492c7 0x18a412b830b0d1b 0x18ec31c800292d7)) (q (w 0x18ee1c783848c73 0x10124b6c5e50ba1 0x1a3a31dc4090c76 0xb343cc496f8e8a) (w 0x239c17649718596 0x25ce105882a91cf 0x1aaa4bac42106b5 0x179430b464f8c9e)))) (q (q (q (w 0x25de0eb85368d57 0x1d0228ec1bb0a39 0x1742c049798d46 0xef4204497b80b6) (w 0x15c02c858092fb 0x260612d85b892ff 0x1b324c1c5970af5 0x23262dc86cd9192)) (q (w 0x187a325c64b0d69 0x192c38f49858bc6 0x261e18186228c97 0x21824c4c5970c3d) (w 0x137c48c498b859a 0x180a4c6c4bb1233 0x160c4c2498f88f6 0x50c25f49858b9a))) (q (q (w 0x1c3e390870e9323 0xab430f49938d4e 0x9ec17549958c4a 0x2666105856e932f) (w 0x82c2b7899305d9 0x26763a2870c9337 0x101a4cfc47508c9 0x193c17449a18842)) (q (w 0x26962ae85bc9347 0x1c32468c8d1048d 0x11f4312470d92de 0x269e2f2884892df) (w 0x23e647c813d1005 0x130a47dc4d711f5 0x95c3b949a9877a 0x161430c49ab84b2))))) (q (q (q (q (w 0x26be36d871a935b 0xd6a4d8c371080d 0x26ce24a836f092e 0xe0e24a83910705) (w 0x16da4dac4590985 0x1ce437f49b78b0a 0x1ce64ac82488dff 0x13024acc3790811)) (q (w 0x15420249b989b2 0x26f626c835a9377 0x12524dfc4d90975 0xd6a4e0c0290056) (w 0xf8c1cb89c388f2 0x271e1b78400938b 0x158a4e4c3dd097d 0x272e2de85c103fa))) (q (q (w 0xd6a4e6c47b06b5 0xcba4e7c4970936 0xdec24a49d18462 0x27560cd850c93a7) (w 0x275e1ad8479097d 0xd6a4ecc39106b5 0x135c4de49db88e6 0x26164c2856a937b)) (q (w 0x52a4eec70f0add 0x242430c414b883e 0x18a41058585048e 0x277e48282469213) (w 0x424f0c4250801 0x257435d47818f02 0x257a35dc3530006 0x424aec27104f2)))) (q (q (q (w 0x10c41ad41c18382 0xd541ac84a493c7 0x279e1cb850c93cb 0x187a4f4c3030c49) (w 0x47c3d549eb88f6 0x11f42ec49ed9096 0x27c622a84bf13df 0x188a4f9c3bd0801)) (q (w 0xe4424a49f589b6 0x27e603d876293ef 0x51a4e4c9c90985 0x5ca17cc0cb05f2) (w 0x17824fdc50101c6 0x1b9c3a749fd851e 0x280631584ad13ff 0x280e1d183a70d75))) (q (q (w 0x28161cc838f0a85 0x12fc25d805d078d 0x15c417385d2940f 0x28262c2856a85cf) (w 0x282e01083950079 0x2836223843d0d75 0x1c843a9c7530c55 0x128c250835a941f)) (q (w 0x9342a385c29423 0x278e21589e29427 0x28561d281190961 0x5ca45ac8b50dd5) (w 0xde424a4a17822e 0x101c01289309433 0x26ee02e89ba9437 0x1b2a3a7c74f0c55))))))) (q (q (q (q (q (q (w 0xc1d686450d5a 0x287e2ce8578943b 0x1b3a510c28f0bb5 0x288e1fd86cf941e) (w 0x5ca512c8b702e5 0x289e07889139226 0x77c514c55f0a81 0x18ac3aa86e29457)) (q (w 0x228a516c4890eab 0x1d143a74a2f916e 0x184c519c7431463 0x1b0e3618352946b) (w 0x7342d681e11451 0x1c7e507871e83c3 0x1bcc3714a0f8b66 0x28a60788a2c8dc7))) (q (q (w 0x1d5a516c21711bd 0x28de31582ef0c9e 0x26234fc6b90d3d 0x9c2004a398352) (w 0x28f62128a3b880a 0xe1251fc69f0571 0x1212520c4011476 0x5ca2d9c5b3135e)) (q (w 0x152429849af81e2 0x1af635e83529487 0x29162a0802b0701 0xdf42a24a478a7e) (w 0x14fc46285449493 0x1a9651886a4918b 0x1b742424a3185da 0xbba3a1c7430e8a)))) (q (q (q (w 0xecc52042ef8252 0x29361ad814b1497 0xd4a4dfc3b7137d 0xaac30246c18d82) (w 0x1baa527c5d90bc2 0x51426146eb8de6 0x1a9635282ea8de7 0xf12528c4df0c3d)) (q (w 0x294e2bd857900be 0x17e452ac4e90c3d 0x18ac4ff84ae94af 0x296623c850c93ff) (w 0x187a52dc4d71185 0xd941fa4a5d9202 0xbdc115821894bf 0x298e03e817494c3))) (q (q (w 0xa6a28dc1bb0a35 0x6d40f2429b8372 0x147e0dd851e83cb 0x86214cc1b90531) (w 0x6e414b4219836e 0xa560dc8294852f 0x22ba530c1b914c1 0x148c2ab48af8c66)) (q (w 0x17d629385f48aaf 0xeb21d7c349075d 0xd241d543ad8692 0x8460d782108757) (w 0x156a2acc5230ab1 0x149c2fb455b8a46 0x17ce29385f28bef 0xa0a142c1b10509))))) (q (q (q (q (w 0x6c414042838362 0x165629285948503 0x112a2c8c5250b21 0xd2c226444b8696) (w 0x7760d681dc889b 0x14521b6c34706d9 0x6cc28945158366 0x145e0d985168a27)) (q (w 0x242a451c4fd1145 0x6c447148f991f2 0xb763fe82dc91c7 0x253a50ec3491439) (w 0x6bc4b0494f8376 0xd261a48a0292c3 0x227a501c34b1419 0x240f0489f8c62))) (q (q (w 0x190e321800283c3 0xa322c6450005 0x18fc001463d8c7a 0xe32080028c7f) (w 0x6fa00fc653003d 0x19dc0df46418cea 0x19d633c81be8ca7 0x6fa33bc67b037d)) (q (w 0x1afc1a941bf8cfa 0x18ae3ab862a86a7 0x1962332c7450cc9 0x1ae400f46598e42) (w 0x19e639e86f4803f 0x1a1a33dc73d0d01 0x1cfc31e467d8e7a 0x194e39f86528c7b)))) (q (q (q (w 0x19d231fc7330c7d 0x1ccc35e46758e66 0x1a1e38c86f68d03 0xa35cc7190e09) (w 0x1c6433b40038e32 0xd4e38c83528cef 0x19ca32ac6f10ca9 0x1bc432146738de2)) (q (w 0x1af637886c08c87 0x42322c6ad0c89 0x71400841b5836a 0x6ee0dd8010838b) (w 0x420dbc1b70021 0x70c00841b98372 0x1ab63df80108387 0x4235fc7ef0021))) (q (q (w 0x1fdc00846c18ff6 0x1bd63d080108de3 0x4237bc7ff0021 0x1d8400847058fe6) (w 0x2600481cc8023 0x732006c00d0399 0xd3428a400f801e 0x144e1a68512839b)) (q (w 0x73228ac34d0a2d 0x148428941cd8a42 0x145629085148a27 0x225a28bc501135d) (w 0x16c4a747198c66 0x1cce2808a288e43 0xfea39ec35d0801 0x23c4259848b02de)))))) (q (q (q (q (q (w 0x1d443a986e70dbe 0x78c14a473f8e9e 0x6e41bf84628e8b 0xe9452f4757819e) (w 0x71c2b185c28ec3 0x272c2b1c5ab046a 0x16d419e86148f43 0x1d4c3a7894d1236)) (q (w 0x3400481b88f7f 0x118c06785da8fdf 0x1fde1f485c08fe7 0x22fa3fdc5a31395) (w 0x1aba3ffc54f0aa2 0x1c7c2db48979176 0x253e32585b68e3f 0xbaa4d7c6430d35))) (q (q (w 0x45c1754a0d8616 0x290252fc3091453 0x11cc4f74a658762 0x176c23a85e093df) (w 0x29a613285b694cf 0x1004535c0590791 0x8d42d54a6d880e 0x16a22d5c5bd0b86)) (q (w 0x29c63118a6f8472 0xc743234a5594aa 0x186447b84b094e7 0x23de18a84cd023e) (w 0x29d61b3835f0d75 0x29de185864b0689 0x186250ac4cd1429 0x1b3c1fb4a79863e)))) (q (q (q (w 0x29ee0d3850c8d9f 0xd1253ec4ef085a 0x10ec2ee494f929e 0x2a061af8a0294ff) (w 0x27ea541c207117d 0x7dc01d4a858232 0x7de45a84b08077 0x9aa38fc5850e3d)) (q (w 0x1704312855f0462 0x125245ac5a30b7a 0xdfc24a4a8788ba 0x1e41b483f89513) (w 0x141c2840680f3 0x2a2e1e4836980b2 0x1604546c22f0b59 0xd22548c579151f))) (q (q (w 0x294a549c36706be 0x1c3c3704a958b2e 0xd9428884850ad6 0x235a370c445074a) (w 0x22dc53148d780e6 0x2a5e205850c916f 0x2a662c7858d117d 0x12fa538ca710c3d)) (q (w 0xef45484a9b8226 0x2a7e185874a953b 0x2a8608c84cd095d 0x180a551c2ad0c49) (w 0x1ca43744aa5855a 0x2aa60138494954f 0x1892500c3a51401 0x15e2552c61f154a))))) (q (q (q (q (w 0x8842ca4aab87ba 0x7cc2ab4aad8ad6 0x13cc27a835a8aaf 0x1c5a557c62509eb) (w 0x11e44f54ab18c8e 0x164255acaa51567 0x157429f45918e2a 0xe3c2de4ab786ea)) (q (w 0xe642df4ab98726 0x14645274abb8b82 0x122400983fa957b 0x14642bc4abf86ce) (w 0x17d615285f49583 0x150a561c4510bb1 0x17e45614ac583be 0x17d62fa86089587))) (q (q (w 0x281a563c5fb0bb5 0x6fa564c5970b46 0x155c3044acb85b2 0x173405f844a8aaf) (w 0xedc2bc444b8b9e 0x41c5444acd8b32 0x2b3e32387089513 0x150a568c61b0b79)) (q (w 0xdd42ae89f70582 0x2b561e184c095a7 0x2b5e260805b0b01 0xe4c2a04ad98786) (w 0xab43024adb8a8a 0x2b041ee8a5295bb 0xe6c4744adf8a32 0x3342324ae1872e)))) (q (q (q (w 0xedc4df8ae38982 0x1432572c35909b2 0xe6c2d54ae793c6 0x1774089890e95d3) (w 0x6141a2490f897e 0x2bb61c888aa95d7 0x2bbe1e2800b08c5 0x2a62578c3650909)) (q (w 0x185c2f885ef05b2 0x125c5734af38c32 0xd542ae85aa95eb 0x2be628985cc95ef) (w 0x2bee1f283591549 0x2c06683c70981 0x260257eca0708ca 0x9344a54981882a))) (q (q (w 0x2c0610082e895ff 0x2c0e27284e106b5 0x15e42c083e91519 0x2c1601581e4951b) (w 0x130421d83a11309 0x2c1429f4985897e 0x3a42454b058a82 0x16642bc4b078892)) (q (w 0x168402d82189613 0x291a2d0c5790b02 0x16f2585c53f0722 0x2b8c25d4b0d8b32) (w 0x167c4a8862495c7 0x2c3e2ce835a92a3 0xd12588c133097d 0xedc50f4b138616)))))))) (q (q (q (q (q (q (q (w 0x167c1938624943f 0x1d4439485cc962b 0x2c661968624962f 0x15ea53bca770b71) (w 0x278c4744b1b8a1e 0x2bc62228af0963b 0x2bc2586c9e31619 0x117c2f047558eaa)) (q (w 0x2bde1cb8af6963f 0x12ea590c2390c45 0xd6a591c3e907be 0x1c042984b2587c6) (w 0x2ca62d28620964f 0x19023f9c7f30bb1 0x2cb628a8b2b8cf2 0x12b4597c3a10e79))) (q (q (w 0x1a7636d869d090a 0x14fa36dc59906b5 0xe445204b3186f2 0x11c44614b338802) (w 0x2cde1798218966b 0xd6a59cc3b115c5 0x8bc10c4b3b8766 0x11f423a88c2967b)) (q (w 0x2d061318646967f 0x13025a1c3591671 0x9cc2e74b459606 0x167455245ed8bda) (w 0x15c2024b4786b6 0x2d2e1e085811693 0x100259ac4791669 0xecc5844b4d86e2)))) (q (q (q (w 0x2d0612f8b409613 0x1a725a7c0f102ed 0xa7c471469d888a 0x2d4e1d0840496a3) (w 0x17ca5aac02503c9 0x270a397c6bd0e5e 0xe6c4624b5787ba 0x2d6e06584be96b3)) (q (w 0x130a5aec3c10809 0x22925afc45f0286 0xf7c2de48a58766 0x2d8e246840096c3) (w 0x25d25b2c3b30801 0x10844e349758836 0x292e1aa8a4a96cf 0x2b845b4cab306b5))) (q (q (w 0x29ac2034b6b8b2e 0x228a535c37911fa 0xf7c2b14b6d81e2 0x2d865b085aa8ac7) (w 0x276a2b1c5631395 0x1a641404b6f87ba 0x29260f18a4896e3 0x119a588c45f1621)) (q (w 0x2d6429f4b7388e2 0xd642d18aa496b3 0x2dde18482ec96eb 0xd6a5bcc1f503c9) (w 0xf945374b7b87ca 0x10025bec6230c3e 0xd642d44b7f87be 0xdf40f1892e9703))))) (q (q (q (q (w 0x2e0e1b98406925f 0x12125c2c445090d 0x1b941764b87888a 0x2ce626c8b388dcb) (w 0x29b25a3c901168d 0x2b845364b898722 0x2a625c5c3550722 0x1ba5c6c5f10bde)) (q (w 0x1464462406f87c2 0x2e3e184874a87c3 0x16025c8c2db1031 0xc7c40d4b938a32) (w 0x102420e83c8972b 0x2e6618a8618972f 0x274c1bd8471118d 0x154c2aa8a989737))) (q (q (w 0x2e760c987a28aab 0x185a5cfc64b136d 0x19025d0c319054a 0x2c4a5d1c24f04a6) (w 0x190a5d2c30b11ce 0xd6a5d3c123024e 0x24b2275c4ef09d6 0x94c0df492d885e)) (q (w 0x2e543d14ba9849e 0x2de25cac4ef09da 0x11c42ec4b79804a 0x2eb628c8bab88f6) (w 0x238a5d7c2a90c45 0x33425d4bb1817e 0x38c49a4bb38982 0x12cc4918484926b)))) (q (q (q (w 0x2ed6213850c9247 0x282a5dbca7d1421 0x282e05480ad03f6 0x2ee611882350c49) (w 0x2a3e5608519151d 0x2eb4585839b06b5 0x8c42e04bbb8a32 0x2efe08f8956977b)) (q (w 0x2f0608c84fd02e9 0x240c5e1c37106b5 0x2f1618a879c9207 0xc544ab89791359) (w 0xdec048840692af 0x25e648c84be86f7 0x26125e3c1cf0491 0x12f24c2c99d0e4e))) (q (q (w 0x100420489c500aa 0x8cc0364bc9877e 0x8ce210840080db 0x150a5e5c397080d) (w 0x91a5e6c39b1436 0x82c4684bcf8d2a 0x239c1a248d1936e 0x2f4606381b891cf)) (q (w 0x130c26084731649 0x17641558294964b 0x196c2034bd38bc2 0x2f562c586148cb7) (w 0x17825ebc4590bc1 0x2f6622c85d90556 0x17825edc21f12bd 0x2f7622c8bd9052a)))))) (q (q (q (q (q (w 0x2c4a4ebc9c913ad 0x7925cfc265173e 0x2f7e29f854503f2 0x2f8618481930689) (w 0x275a5f1c47113a5 0x2cf42bc4be593ee 0x1c342b74b3d8b02 0x2f9e1cd85428e1b)) (q (w 0x2c925f4c3790a89 0x2c962048405071e 0x257a5f5c37917bd 0x17325f6c1d903a6) (w 0x160c2bf4bef8a22 0x2fce33e864097e3 0x9122e8c7270ba1 0x196c50c4bf58d2a))) (q (q (w 0x231a32dc37912b2 0x257a5fbc471091a 0x1f7a1a6c34d0a42 0xc543da4bf98616) (w 0x94013854497f7 0x12541ba89d697fb 0x30064a5835a97ff 0x1302601c2571625)) (q (w 0x16da602c12f09ce 0x11cc2604c078816 0x302e3798c0988ca 0x2682606c40b16a5) (w 0xe4c203437386e6 0x9124d0c4210b56 0xc3c1744c0f839e 0x13bc286427184e2)))) (q (q (q (w 0xc3e2508a110296 0x262a608cb570a19 0xdc45f34c1389f2 0x169e2d3862497cf) (w 0x199c60983391019 0xdc44804c1389f2 0x141e0863a982b 0x30661c98384982f)) (q (w 0x28421c2c3910709 0x18c4af4c1b8832 0xf7c2c0406180c2 0x2343ae40638af6) (w 0x1ec3b34c1d80fe 0xfe260fcc1d0f8a 0x10542dc4c2186ca 0x1a46348824a9847))) (q (q (w 0x121a612c08d1171 0xedc4dc4c2781e2 0x1f1408b87a89373 0x45c3da4c29903a) (w 0x15ea615c8290fa2 0x268c3154c2d8b36 0x1f7a617c30b1347 0x30c6007800d0012)) (q (w 0x3c004800d0d59 0xb61be802c9867 0x151261acadb0701 0x14642a04c378a32) (w 0x11ce23984629873 0x187a4b7c96f0c05 0x167c2bd4b219642 0x18064b786009877))))) (q (q (q (q (w 0x16fa4b7c9e30b85 0x1bec0e64c3d8b2e 0xe941fa4c3f8c8e 0x310e1d283f69883) (w 0xd6a622c45d0705 0xf7c4e7445388a6 0x31264d38844988f 0x280a625c5111021)) (q (w 0x16a2501c3a70746 0x178c53f4c4d87d2 0xd541ab84f694ff 0x16143e74c4f93ce) (w 0x1884626862298a3 0x10b4219835a989b 0xf0c09b84c0885b 0x314e2a485b48867))) (q (q (w 0xe3c4a34c5584b2 0x315e2b085410a7e 0x2a8e2cb8aa31311 0x278a62cc9010c49) (w 0x1b3a4f5c90113d6 0x27aa367c4fb074a 0x51a218c5a50862 0x165c31049eb80ba)) (q (w 0x31761d284b098b7 0x283a62fc139097d 0x188a507c62f0b0a 0x82c2b64c618656) (w 0x2bb61cd8aec98c7 0x77c14a800b1679 0x13343a1861298cb 0x1f2433381650f3a)))) (q (q (q (w 0x10ec3e3845f019a 0x319e5a586ac8e87 0x178c30282ad0e85 0x319c22f80c30fe6) (w 0xf942ce87d7149e 0x18cc2c183e907da 0x2c241d987d11582 0x1d0e3ea851906b2)) (q (w 0x319e3ce830302c9 0x30cc2af8c650a81 0x1604547822f145a 0xd6a516c5191582) (w 0xdf41b88743175a 0x8623a1c35d06f2 0xd645274c6580be 0x2ffc56f83c50c4a))) (q (q (w 0x8ac58283930702 0x32c0638c65038e 0x146400380cf0522 0x31a602f85750e86) (w 0x18942e082311865 0x71c10c4c6b8abe 0x17ec635856518db 0xf6c3ab8a4f0fe6)) (q (w 0x15d456f83c506b2 0x1ab41bb837f148e 0x14643a1805f18d2 0xba40b28bc498d7) (w 0x1d3c51b88f30226 0x31b4619822d0456 0x11fc2fc87d70c5a 0x27bc22a85d90bfa))))))) (q (q (q (q (q (q (w 0x243463583b706b6 0x31a4356837f06ee 0x1f543a185190f86 0x8b6137805f0402) (w 0x14641db89f106b5 0x1d5c3128a4e978b 0x2f1456f83c506b2 0xbdc46f82ff06ee)) (q (w 0x15d43a18519045a 0x1c231422d80be 0x117435642f78702 0xedc17b42ff86fe) (w 0x117c356475786b6 0x1d5c1aa837714a6 0x8b42f08a6705fe 0x1d0c28c857500be))) (q (q (w 0x117c1e186ac845b 0x1a4c124475795de 0x307412c83fb0d27 0xe844bf80530156) (w 0xf145ad86ac95df 0x1f4461981f515de 0xaac2cb859f0c36 0x1d5c2ec85e1149e)) (q (w 0xe5456d890d039e 0xd5c1c7837506ee 0x15ec3a187c506ba 0xdde28c822d00c6) (w 0x32c0638bff0701 0x30b42b2438f800e 0xdfc0f08a47038e 0x17f42fc838f0d5a)))) (q (q (q (w 0x1d0c1e184550bb2 0xddc1ad8a670af6 0xe3e28c822d00c6 0x184c30a84cd18cd) (w 0x11fc31688bb0e82 0x2b0c2ec87d70bc6 0x14c02e838108a2 0x1f241e284fb000a)) (q (w 0xddc1ad89ef071e 0x8b42bd80630b06 0x1f543a187c50a32 0x17642fe8a2c845b) (w 0xd6453384511586 0x123452743778a32 0xddc1ad859d071f 0x2b043a180050702))) (q (q (w 0x293a1cac519045a 0xdfc17f8377161e 0xbfe1168ac10a32 0xd6c17b859d149d) (w 0xe5417f8bad0a32 0xdde1168ac10e86 0x17642fe85f903c1 0x16ca0f0c35908aa)) (q (w 0x10ec055875d082a 0x1594527863303fa 0xfb41f2859d0fa2 0x840f0835b159a) (w 0x291c1c0854717fa 0x1f141ae87c7121a 0x8bc2c187d50e86 0x146411685811582))))) (q (q (q (q (w 0x16c17f402186ee 0x16041bb8021136a 0x861c88519045a 0x7862cc855d06b5) (w 0x7842b28355151d 0x176c533822d8bf6 0x2b045ef8c330512 0x7e4002805f042a)) (q (w 0x8445585190a8a 0x176c1458218842b 0xa2c2fe822c8517 0x7e411785751866) (w 0x8445585190a8a 0xcd410c422d842a 0xbfe16687d48517 0x72c14583778f82))) (q (q (w 0x1d14356428b842a 0x181223fc0cf072b 0x11fc2d9c5db14ce 0x30cc3058213042a) (w 0x14642a281f90516 0x2f7a23fc0211156 0x15141ca80070522 0x12b42628624872b)) (q (w 0x1f4431988b30dd6 0x8ac1168ac10742 0x117433387d50876 0x117c3e4847f0fae) (w 0x84c10a83950bc2 0x15140fc828b1866 0x17f601088ab0a32 0x1f02218c4310b81)))) (q (q (q (w 0x1ab40f18613859a 0x1f5c3ea84310bfa 0x84c1ca85e108fe 0x8b41458c330452) (w 0x14642a281f9042a 0x2d6210ac0211156 0x8542bd80210b2e 0x96c39c422d8a32)) (q (w 0xf04055875d183e 0x22ac2a3839512fe 0x16040108545039e 0x146410a857b0b06) (w 0xb1c1678bf28517 0x91412480470422 0x96c2da87230d2a 0x2f7c5fe80ab0eba))) (q (q (w 0xa2c16f828f0f82 0xe641cf86050bb6 0x1ef43ea856506ae 0x73c2a385670f96) (w 0x84455854503f2 0x1f5c3e8862f0b06 0x8ec11a821b0396 0x15ec11680630b5a)) (q (w 0x7820fcc519042a 0x8445581f9175a 0x8628c82150af6 0x1d4a0fcc3bd0809) (w 0x7da10ac5111182 0x52c20241f7823e 0xa2e1aa8a10845b 0xa3e2128437183d)))))) (q (q (q (q (q (w 0x2682163c0210fa5 0xce43e142cf86aa 0x13744754395866a 0xf6c1f2857e8733) (w 0x10c60468808873f 0x273223fc5ff06b5 0x271462c862307ca 0x126c4de45db872e)) (q (w 0x186e2408c128bfb 0x2942037c05300dd 0x18c458947398bf2 0x1d1631789b68e87) (w 0x1aaa3abc00f0fdd 0x18bc4d646ab8c5a 0x23062808c268fdf 0x1d824d0c4f91709))) (q (q (w 0x13f4550476189f6 0x26de2818a62935b 0x23624e6c4fb1429 0x13ec57848d989fa) (w 0x28b62808b06942b 0x2e2a528c1871509 0x14045a74a63872e 0xd360d9834c950b)) (q (w 0x1cba550c63318a9 0x13ec3aa472f8a4e 0x255e31789568eab 0x22f2577c637173d) (w 0x13fc55f48bd8c66 0x29961aa8a64957f 0x2a6253bc62f14ed 0x13e44914a998a4a)))) (q (q (q (w 0x155629185549247 0x2e32578c6311741 0x6b45f64b078a4a 0x1ffe29187fe961f) (w 0x1cfa49ac5011269 0x18b43df473f8a06 0x2c4e27c8b868f7f 0x300a5a7c6311749)) (q (w 0x13ec5004b5b8c62 0x2a7e3188a9e9403 0x1b825c2c631185d 0x18bc46846e189fe) (w 0x1a7627c869c91a3 0x51a554c0231551 0x29125c3c005000e 0x14ca522c8ab0a32))) (q (q (w 0xef45924b8b8a22 0x14d61b28534971b 0x21e25cfc6fb0a29 0x15925d0c84906ca) (w 0x222a2a0c54115b6 0x15e25d2c8790a92 0x15625e2c57b18ca 0x25c1b94acf959e)) (q (w 0x15ec03185ac97db 0xcbe197862297ff 0x24006800f0ded 0x304e61a85449807) (w 0x307642a85e510b1 0x1c2613c3a50ae1 0x11142e6407187da 0x16943008b28985f))))) (q (q (q (q (w 0x30ce27789ce9653 0x24006800f0375 0x315600781b4986b 0x2cca632c5e51031) (w 0x11642ec4c678a16 0x31ae09c84c098d3 0x1bca3f7c31f0fdd 0x15435646f38786)) (q (w 0x31be300862098db 0x31c624a83911385 0x31346378b810c05 0x8e0118c6c8c07) (w 0x1aaa5c0c25b0eb9 0x185a519c62d1466 0x1bac3a084af14fe 0x1f1253fc8b31176))) (q (q (w 0x843e74c6d86ca 0x1822639c7d30043 0x26d263ac62d0aaa 0x240263bc05b00be) (w 0x3c3c04c798936 0x233263dc009001a 0x240db48cd80fa 0x75c4044c7d801e)) (q (w 0x45c3d64c7f907e 0x320e0ba88d91903 0x1c36105870d11b5 0x2112640c1291901) (w 0x3843c54c8580fe 0x82c4094c8781e2 0x4a43ce4c89900a 0x13f43e24c8b823e)))) (q (q (q (w 0x38c40f4c8d89f6 0x202a647c7850f86 0x3246643878301c6 0x310e4098c431011) (w 0x324e12388d311b1 0x2fd43154c9580f6 0x20640eb887697eb 0x326621485c2992f)) (q (w 0x2d5a64dc45917c9 0x116425f89b50736 0x327e3178752993b 0x924122804717b5) (w 0x30ee1098c3a9943 0xae2651c2590689 0xfb42d6427984f2 0x3296046894487db))) (q (q (w 0x236c40981d710e1 0x18d44414ca78492 0x16146314ca98c6e 0x32b62778a109957) (w 0x2b405481fb04d9 0x1e440c687cc995f 0x32ce23d84a49963 0x5d2372c6e50961)) (q (w 0x186265ac12900f6 0x27644f04cb78c62 0x32e61058c9493b3 0x2cb62f285f11659) (w 0x842539c31914e5 0x32ee1228249008e 0x18542f285f1187d 0x91c00a81dc8be3))))))))) (q (q (q (q (q (q (q (q (w 0x181c30a4c3f848a 0x19ec61f4cbd8b6a 0x2444aa4c3f8c82 0x2d4e0398b52997f) (w 0x15b2660c73d0a61 0xef45d94cc38e1e 0x331e2058a3a998b 0x1012664c3bd1475)) (q (w 0x18e2665c08f077e 0x19d42c84ccd824a 0x19d608b87aa8b23 0x333e3b484370b81) (w 0xd5c4ec4cd18b06 0x15fa4ecc4251482 0x33562cc8cd38766 0x335e2cc83b70afd))) (q (q (w 0x336648683bd0ccd 0x62c3b48bb70f55 0x336e0c6878b031e 0x118e2f08a6708c5) (w 0x15a630c85690961 0x2ce266ec41914c9 0x3b431c4b3986b2 0x30f62af8c3c99bf)) (q (w 0x2842670c9b71071 0x33843b44ce387ca 0x3396251890099c3 0x17da673c5db0a19) (w 0x136c333446d88da 0x1434250842c99d3 0x33b613d86a499d7 0x2a7a188c3110c81)))) (q (q (q (w 0x143c6314cef84b2 0x14dc1c5855a99e3 0x2b345dd455b8a66 0xfa41ad4cf38a32) (w 0x33de2e0894b19eb 0x10dc67cca5915ce 0x92c0b782b899f7 0x33360908ccc99fb)) (q (w 0x39c66f4cff8c82 0x268e10589a299bf 0x174a680c5150a6d 0x144c236c5cf08da) (w 0x190432386790e62 0x34162c48c629a07 0x6fc28985e90b9d 0x16c59e4d078df2))) (q (q (w 0x20e41de8b93164a 0x342628c8073011a 0x342e04380810c85 0x188a686c2030489) (w 0xe342ac4d0f8bf2 0x88c11385b70b6a 0x34462cb85c08ab3 0x95c4298769086e)) (q (w 0x1432689c24d04b2 0x345e0d08d15886e 0x1e2a68ccaed06b5 0x10dc53d4d1b9422) (w 0x347e64887c69a3b 0x2ad267bc47919ed 0x338e26d850d19c6 0x245a690c8d3048d))))) (q (q (q (q (w 0xe943724d238672 0x348e69187c69a4b 0x349e4bf805b1649 0xce43e34d298b02) (w 0x8a411a857e9a57 0x34b66778852846b 0x2d42697c20b05d1 0x34c617682e90176)) (q (w 0x1464563c289158d 0x34d621a89a49a67 0x1652558cab10b29 0x318c2b88d3787a2) (w 0xb643518d309a73 0x34ee10583450d5e 0xba4176811b11c5 0x1a9c3878d389a7b))) (q (q (w 0x143c3d587171a7a 0xa74563832b0c8e 0x245c15787e5109a 0x171c40f820b0c16) (w 0xe0401981fe9a73 0x170c64c8543140a 0x170a0efc55f03be 0x276a0ffc55d086a)) (q (w 0x177431086230b46 0x1f9c14485fb1a72 0x7fc2d7891703be 0x168c2fc835a83bf) (w 0x1eac27a86250c46 0x3492144c3030612 0x187c42589ed098a 0x20e41ad85f90e72)))) (q (q (q (w 0x3164214842f065a 0xa240ef85a50b82 0x77e0ff881f0416 0x100a144c2590e95) (w 0x1c5c2ca43818742 0x318c2b8864707a2 0x10d669a8aae885f 0x14443a7899d0ae1)) (q (w 0x276e384855a8e73 0x82c11e8b2d0a65 0x151c30a85e51a62 0x10dc2e085c30b06) (w 0x93c37f88530ed2 0x93412c825704a6 0x2a7c3a887410c9e 0x213442788bb0c56))) (q (q (w 0x18c448b82af0fca 0x27b642b881f0616 0x342c34d82d50505 0x228c46c82eb016e) (w 0x226c2e3830b0252 0x27c468c4a058d46 0x2b3468481750226 0x20bc44d8a051096)) (q (w 0x1464157881f0fca 0x281648b83390f8e 0x7fc5d586db0b81 0x2d6c1268769086e) (w 0x207c50286af0e86 0x215c40f8d2d0a32 0x95c66746db93da 0x160c2c58d3b049a)))))) (q (q (q (q (q (w 0x18c448b82af109a 0x318a502c81f0616 0x93c38787410be2 0x2d3c35386a304a6) (w 0x82c185863105da 0x69422a84a48be3 0x1eac58188eb097e 0x1f1c09481171096)) (q (w 0x28142f881130672 0x2144144885315ee 0x1f9442685c70db6 0x207c1858631122e) (w 0x21644f6852910ae 0x95c66886148d4f 0x22ec54f8741049a 0x1a9c60e8cef10a6))) (q (q (w 0x207c42c830b0c62 0x1bf466046a790ae 0x1d0c53b86af0816 0x2a7412c85490a1e) (w 0x213c66e89d910a6 0x349c59e46db90b2 0x199c36d85191726 0x207c19c8cd9121a)) (q (w 0x1b6e3538857122e 0x33742128ae90f41 0x245c19c890d0cce 0x1d0c3258aa08dfb) (w 0x1bf442982590b0a 0x215c42c881f109e 0x192e36d88510d4e 0x1da437ec4dd14f5)))) (q (q (q (w 0x45c212896b0f56 0x1f1c486866702e2 0x213450285f10672 0x82c2e389170fca) (w 0x5c469545f1903e 0x214c12c868d169e 0x82c32585290be2 0x18c448b86db10a2)) (q (w 0x215c40f88590616 0xce433345f18d4e 0x1b6e0d48cf88c97 0x2ce43d0c2db1a35) (w 0x245c19c890d0cce 0x17c642b86a70be2 0x10e2353c08d11b1 0x279c5db85970b3a))) (q (q (w 0x69431288ff0a1a 0xb6c3d5878b09e2 0x18d41a283030612 0x23fc5db8ce08873) (w 0xb6c3d5878b034a 0x10e242cc635171e 0x18d42f88d13112e 0x22ea21cc81f10ae)) (q (w 0x342c5d4496b8c6a 0x9fc46c885913b3 0x22cc51b864d04ea 0x18d43f2884d105e) (w 0x23fa3f2c1290416 0x20e43d5878b034e 0x2343b4830905b6 0x18d46498c95068a))))) (q (q (q (q (w 0x15862b0835a90b3 0x146c5638bab0fce 0x170c49681df0b4a 0x214c3b484370b82) (w 0x96412b8253049e 0x1f9442a8859049a 0x1abc40f820b122e 0x215c21c885112d6)) (q (w 0x225a0efcd230be2 0x339a21cc8570c6a 0xb6c3d5878b034a 0x18d41a283030612) (w 0x1da449687a08fcb 0x93412c825710a6 0x212c26d84390fca 0x17c440f885703be))) (q (q (w 0x10e618487aa83bf 0x215631a833d18a5 0x21660ef864b122d 0x16f45dc81fd0fcd) (w 0xce448684250b82 0x189430f82ad122e 0x175455242ad89b6 0x336459f88c30af2)) (q (w 0xbb23f3c90d0c3e 0x214410588db02e2 0x189418187c70fce 0x1abc45686a30672) (w 0xab44298259068a 0x216426d86250606 0x18a42f88917103e 0x2d4c2b7417183be)))) (q (q (q (w 0x22b44a988db055b 0x1f9e10587e50d5e 0x17c42d187a110ad 0x69421c47a182e2) (w 0x1adc3c5834511fe 0x964550872305b6 0x27cc59a8bc28873 0x102c3f388510b3a)) (q (w 0x1f9435a894d0b6e 0x18a440f8439109e 0x5c42c1885703be 0x9642f8885909b6) (w 0x24320b8c7a110a6 0x245c0b884398672 0x6a4675417183be 0x17c666d8d2283bf))) (q (q (w 0x1fc123417182e2 0x1f9616687a28f43 0x150a142c9af0509 0x157c64c47e786ba) (w 0x18fc330812a909f 0x5dc469824a8257 0xd1c1a5848a8cc3 0x6c405d828490b3)) (q (w 0x225e03d88ec850b 0x1902469c36512ed 0x95c44b48ed858a 0x25ae0398a84912f) (w 0x1f024d7c07b0eb5 0x2e443c144318862 0x4aa502c97113db 0x3943be4a778fd2))))))) (q (q (q (q (q (q (w 0x5da53dc4811922 0x2ba60718aaf811a 0x334a596c00d18f9 0xf3c50e4b4f8b3a) (w 0x24560eb891496a7 0x2e3e13382690ead 0x2e46441859710f9 0x2ee60eb83650429)) (q (w 0x307612b807f0d19 0x31f63bb82cd0ec5 0x2212649c34504ae 0x217a64ac7b5063e) (w 0x3082660c7b50232 0x2892349c1d70d26 0x1a92614cc251852 0x8fc46c4ccf84de))) (q (q (w 0x22cc54f8a310c9a 0x1822668c1290616 0x91a669c5270a46 0x3c440642e585ca) (w 0x48c35d484b9096 0x2440f1802c99b7 0x58a016c03101fe 0xaac3ab406980d2)) (q (w 0x3386094880482c7 0x1a2675c06b02bd 0x95c65c4069865a 0x25ce4b9887c9973) (w 0x1cba07bc65d01ed 0x9a4427465d871a 0x2e8c33d81dc8e5f 0x213e3188cd08cf7)))) (q (q (q (w 0x14d2144c6370511 0xd9429b453583ae 0x3426023864299a3 0x344e42085851085) (w 0x211a3f2c7e50f71 0x1bc268dc809059a 0x348e0068009001e 0x1fd44348833117d)) (q (w 0x349603980ac917f 0x8de198823702bd 0x12ba177c20b05dd 0xcc622289a102d2) (w 0xea609383a90965 0x7f4693c2291659 0x34b60eb8b8a9a57 0x32d63e28cb50ecd))) (q (q (w 0x118a5c0cb810fa1 0x82c43d4d398eae 0x23443b94d3b9052 0x23463b287710ef2) (w 0x34f640e808d0f85 0x34fe421825b0ecd 0x1df233ac675103d 0x30d469c4d418d4e)) (q (w 0x38c3cc4d39801e 0x35161b288729a87 0x351e43081291055 0x2cf26a4c07b0ec9) (w 0x165c5e24d4b877a 0x25fe4bf8c169a9b 0x218a29ec53d0929 0x6ea60bc82d0252))))) (q (q (q (q (w 0x12f26a7c105020e 0x32d441d4d51826e 0xde45ac4cb5903a 0x20b4105887e9aa7) (w 0x340048c549aab 0x31561bc88c6801b 0x23f42e083df14d9 0x286c5f44d5786f2)) (q (w 0x1e9408c88209ab3 0x35762c28a349ab7 0x91a2c0c1b70b01 0x1fc42348e591ca) (w 0x32143ba4d5f8eee 0x1c611d8070990b 0x8a11dc23b07d9 0xabc53d40238302))) (q (q (w 0xfb627f8c208303 0x260253dc4fb1881 0x13f41d449818c6e 0x30862818ca48753) (w 0x2952620c63318a5 0x148c56744e989d2 0x2b3e0e58b2894ab 0x2ba22c8c5250b21)) (q (w 0x14045134ae989fe 0x20c64188a76944f 0x2ac244bc18f112d 0x6f42ac4a778a4a) (w 0x15660d8895c837b 0x2ee24aec5031849 0x13ec5114ab189fe 0x22de28188b69447)))) (q (q (q (w 0x2bca198c4f90661 0x31401144f98c6e 0x2bce27d8c5c8047 0x1c7a274c5f909d1) (w 0x13ec466471f8c5e 0x23365b98aa889f7 0x285a554cc6d0f99 0x29642524b2981c6)) (q (w 0x208426687a496e7 0x30960c48bc09773 0x61e3e881870f69 0x314e286889115c5) (w 0x217262ec4a115cd 0x31b624489a106ca 0x2dca652c4db1569 0x10541f64b899712))) (q (q (w 0x27964f28b889ac3 0x14325c4c23917fd 0x1cdc4574d6389b6 0xc5b847379882) (w 0x35962f2879a96e3 0x1e543e88b290f69 0x1e52594c8531052 0x22a43044187830e)) (q (w 0x1524611871d1acf 0x1b1e363836c8e3b 0x273a5dccbb90d55 0x35ae22c8d69937e) (w 0x28a26b6c4590975 0x10946ac4a29862a 0x1ec5e04d5986f2 0x35be41087a50eca)))))) (q (q (q (q (q (w 0x238c341800103b9 0x318a000c1b10ca6 0x7ac00085210a4a 0xbb412582230542) (w 0x241410588db05de 0x19a433688f3133a 0x23743e740018252 0x44c4bc8c8083d7)) (q (w 0x1d7438e87c48ca7 0x1a0e3e887d50f9a 0x2ffa38ec4db1185 0xb6c3c04d71836e) (w 0x35ce12c82448f03 0x1f426baca730d85 0x4dc5a24d778672 0x19e03380ac9af3))) (q (q (w 0x4425aec08f16b9 0x3a6bdc0d50346 0x13d403481610656 0x3e06a80370072) (w 0x12fa034c4510bb9 0x259c0884d7d89ce 0x6fc0098d0892cf 0x35fe27387b89a13)) (q (w 0x18ea58fc291163d 0xc141414d81877a 0x6c40d985d29b07 0x2d2602f8b489b0b) (w 0x2b3a6c3c7fb06b5 0x36266a689830456 0x10041aa83df1395 0x106c6c34d8b94da)))) (q (q (q (w 0x83c1764d8d86b2 0x260c1158d4c9b1f 0xaae1558bae9b23 0x238a5d7c9750801) (w 0xef42c04d93843a 0x17402a863a9b2b 0x32c06685e09b2f 0x332e2148cca9b33)) (q (w 0xcba6cdc1051935 0xce45c3432f9642 0x1f3c28088509643 0x214c4ab87aa90a3) (w 0x19d62808675103e 0x18a465585850e15 0x1f24281883a8e17 0xb6c3be4957991a))) (q (q (w 0x32ae28081a5191b 0x36762868bab0295 0x2baa6cfc47108c9 0x261447583090d62) (w 0x1ac63148b870f3a 0xd6a4c2ca111919 0x2e1a575c14b1706 0x135c4f88d9d1956)) (q (w 0x329453785da9b3b 0x1f5c3588cab0a1a 0x36743e989430e16 0x1f342a48aeb09ae) (w 0x2504486851b19ba 0x14043e8825910a2 0x1c2c27487d68d63 0x147c2a384190296))))) (q (q (q (q (w 0x15142a189550a1e 0x96435881e306fa 0x14041ca890d0fa2 0x1ac619c885102e2) (w 0x1c2e51e83b11309 0xce44a0890d0d62 0x2a5a358c1710a02 0x331a38cc7191956)) (q (w 0x151c2b885b90742 0x1f345fe85430a1e 0x9428086290e32 0x1c2c3e84025804e) (w 0x2f843ce84dd004a 0x22b44ce86af0e36 0x1d7412b81eb0d1e 0x82c35880730122))) (q (q (w 0x2504486862910a2 0x5c428083950672 0x28ec59a814a804b 0xce44868025077a) (w 0x9e508877c804b 0x92347c5011309 0x5645904025866a 0x1d3459186251222)) (q (w 0x126c4e789bd0c0a 0x31a44e989fd092e 0x41c002845917b2 0xec451d46b1804a) (w 0x126c5f1814b06b6 0x210a385c025020e 0x1a0c281883f0e6e 0x178c49f86291356)))) (q (q (q (w 0x2e1c0d3815913ea 0xf941ef850d0982 0x273c1ac8aa50b06 0x1ac401284db0e16) (w 0x96439b46838a36 0x210c62488490b0a 0x1c6664685031082 0x1cde3e68503107d)) (q (w 0x1cdc49f849d0e31 0x1d360c687888e33 0x94341870b0e31 0x210a341c51b0d62) (w 0x1a0a358c7d10a06 0x273a341c339066a 0x9451e870b8762 0x1df428187888e33))) (q (q (w 0x59609c8164915b 0x127445682db127d 0x1a0c38c8025115b 0x147c2a246838672) (w 0x78c544837f08b2 0x1682341c0250d06 0x14744e789b9076e 0xcd401286831ad6)) (q (w 0xb0c19a829a8b43 0x86214dc5650392 0x1c662e0857f046a 0xa6c0f089e3066a) (w 0x113c24d89cf076e 0x78c544837f0a86 0x41c3418d6b0b42 0x960038005004a)))))))) (q (q (q (q (q (q (q (w 0xb6c3c6429b8c96 0x1a0e64684fd0b43 0x94488c49d1276 0x119c4e940258536) (w 0x233214dc00717c6 0xce40124467800e 0x10945b289ce804b 0x242649c8908919b)) (q (w 0x100a4a1c9391a5d 0x115402a814b070a 0xe161df89370982 0x137403989091215) (w 0xe1431d84c509b6 0x1f443568259077e 0xcd40b88501072a 0x146c58f802510a2))) (q (q (w 0x26a21c2c4390672 0x14040dd802308be 0x9419a81711a96 0x9450881088047) (w 0x8c005809519ba 0x8e1c280251b02 0x6ec5d988fb1665 0xef401283351a96)) (q (w 0x79c1614109870a 0x175c26d85ad038e 0x15c26184c10afe 0x8c0848d9712fe) (w 0x946c083bd19ba 0x1782011c439070a 0x24da02bc459057a 0x15c4d981b909b2)))) (q (q (q (w 0x11642f08b1f004a 0x1ab4281866e80af 0x15c15e83828213 0x15e22c80250bc2) (w 0x79e3eb85031091 0x116402b8d690a35 0x13f43f540238046 0x17e403440578d5a)) (q (w 0xaf602c840680d3 0xe163c684fd0ef9 0x8e01189110c95 0x10640a584511365) (w 0x8e19c80228807 0x114647785010d59 0x175e42985010fa1 0x243459c868f1281))) (q (q (w 0x8c19a81710cce 0x24dc4cf8a708c77 0x199c4868b3919d2 0x514605464b8016) (w 0x3024261466f8016 0x1bdc08087808d1f 0x6d431d82c3004a 0x26ca3c0c0250372)) (q (w 0x116c5d983830762 0x9426d8781020a 0x114c4d947818c76 0x244431d44538936) (w 0x1d1a3c0c7810fd7 0x23be2a486291ace 0x23bc30a833517f1 0x200c2c286290bca))))) (q (q (q (q (w 0x1bdc01287050de2 0x8c01286c10d7e 0xec422946bf8f02 0x1e042fe8bb28f03) (w 0x1afc082845b0706 0x1a0a35fc63b004a 0x24ec35f863b093a 0x365408446838d7e)) (q (w 0xe0c38e8a9c8213 0x424082845b137e 0x18ec011851d004a 0xcd459e41098d06) (w 0x15c08284530766 0x94341810912ae 0x15e31d80230a3a 0x130422780550459))) (q (q (w 0x136c1df8109926e 0x8b631d8057115a 0x15c1df81090c75 0x13644e7863a8213) (w 0xee425d41098212 0x123e24789cf0773 0x2102341c5031089 0x1f4a281c7cf0a06)) (q (w 0x123c31d46838d06 0x1c94457448f80ae 0x10ec49f85e517de 0x18ec012848f0706) (w 0x1a0c11681e70d62 0x42439b85030046 0x2b5a084c63b0bfa 0x42401183c30a3a)))) (q (q (q (w 0xf0c1168a8d00ae 0x15c011851d0212 0x10644e740238fd6 0x8e44c789f480af) (w 0x42626d8ab50396 0x79e1ac83df15c5 0x8b642b84ff108d 0x3232011c3390045)) (q (w 0xcd411cc1710a02 0x10945328a111282 0x361a1c1c6670046 0x123e21284970936) (w 0x140e4f0848d0975 0x109424d85070ac6 0x141c281463b891e 0x140e011863b077a))) (q (q (w 0x109428185fd0a19 0xe0c48880230706 0x22b421c80238672 0x1302011c3390046) (w 0x8e21c1c3bf1376 0x11445d983b11422 0xcd401289410706 0xe5211cc667121a)) (q (w 0xcd412c86750e1a 0xe8403985d70b0a 0x27cc200840710a2 0x1374485835b06e2) (w 0x131426d84d909ae 0x8c48686670472 0xdc466c82328873 0x136426b835b15ee)))))) (q (q (q (q (q (w 0x199c21c823909b6 0x8e619c8023121a 0x147c0dd8d4f150d 0x29c19c8d588873) (w 0x10e44628af51aae 0x273c5ab83b116ca 0xde420380590936 0x8e4011802511fa)) (q (w 0x10e445682388873 0xee61dc8a068473 0x243211cc3390471 0x8e4212842b139e) (w 0x136657d89ce8873 0x273a281c8ad1219 0x14043b4463b87b6 0x19d62eb825b1702))) (q (q (w 0x1d0c341c5010f85 0x1a0c40f46b182e2 0x8e402b85028d07 0x9e0ca80268d7f) (w 0x13040dd85830e41 0x336454e85b71766 0x2bbc35a8851129a 0x14043ae80270d62)) (q (w 0xcd412c868302e2 0x1afc33385d71216 0x10e420580250c52 0x8e42818419084e) (w 0x1ac628282388d07 0x1ad62c18303129d 0x231422883fd1765 0x10e4012851f0c96)))) (q (q (q (w 0x8e4281841f0046 0x1ac434186bf0cce 0x27d435a861e8047 0x1d740138023167e) (w 0x52c12c81710a02 0x1afc33385d7066a 0x102c31486b10d06 0x140c20c84270872)) (q (w 0x19d43a240238472 0x143c2b589530e36 0x23e41d08585163e 0x12ec42884e908a2) (w 0x115452d8937097e 0x199c2eb814b11f6 0x109c20c80230d7e 0x102c01284390a06))) (q (q (w 0x184a011c3390472 0x12ea012c0230a02 0x9e281870b16c6 0x960118025122d) (w 0x15c01382399282 0xefc33740278a06 0x9e013823880af 0x8c3e084fd1019)) (q (w 0x127416883848473 0x8e649d82390cce 0xecc4e74027804e 0x272c2cc89ce870b) (w 0x10e624d838511fa 0x52a0c0c1811a3d 0x1146212841909d2 0x94013c5fd004d))))) (q (q (q (q (w 0x29aa012c0271282 0x2a32013c8fd07ba 0x13f64f78a4f16de 0x27b2012c0250471) (w 0x127411cc9710046 0x125c6b58b468a03 0xd6422a8a068a07 0x184e0cf8a048baf)) (q (w 0x26f401280230a1a 0x18a65088a04804b 0x35c2325c49d1409 0x186c48b46678386) (w 0x9601280230a02 0x2b5230dc1bb0ccd 0x128c50246678282 0x20aa012c0250046))) (q (q (w 0x13fc404466f866e 0x2052011c0231016 0x13fe40487631302 0x4ee09d813f0de1) (w 0x205409fc2cd1105 0x1a0e1ed83c68ceb 0x222a358c2cd1035 0xb3401146b5859a)) (q (w 0x8e280822d0a02 0x8c11c8c1b0049 0x9616587948047 0x26f42eb422d902a) (w 0x14061db89ce8473 0x1e9235fc3e50af1 0x22ea38ec7850322 0x18bc44147258046)))) (q (q (q (w 0x62c3ad47378c5a 0x4a42574769831e 0xb6c3c447818046 0x202e0118a9e8fd7) (w 0x207e3e4818b0f59 0x1dea428c18b0f65 0xc5437248ad831a 0x1b961d28023023e)) (q (w 0x22ee0118ccf14fd 0x322c45d48ef823e 0x75c34848bb8616 0xf8c3fb46918046) (w 0x23be18a88ee8fef 0x281247ccc510fa1 0x242e24e89098672 0x22ee31884c51176))) (q (q (w 0x127445d85a110c1 0xb6c3ca48bb9866 0x62c456490d9106 0x24461d28a08915b) (w 0x222c49dc2db0f35 0x1d9a45dc8bb093a 0x211a49fc7c5031e 0x18d443049418c6a)) (q (w 0x254e2cb8aba929f 0x22ea4aac2d50c81 0x8c3a548bb98f2 0x18c431a888a92af) (w 0x261616d878492ff 0x143c488498f9056 0x26ce19a8a049223 0x22b43be81910f39))))))) (q (q (q (q (q (q (w 0x27be16688049373 0x9343b28d2502e9 0x18ac3a588b70ce2 0x27bc19c87c30232) (w 0x8c3d2831f103a 0x1d2c24e871c8e97 0x20b427b83e307d6 0x22ec41585071176)) (q (w 0x26ca27bc49712fe 0x1eea27bc4f7093a 0x12744dc45078316 0x1d2e166880c8e3b) (w 0x218445d8821066a 0x26b43e244f789ee 0x26b43e748b78f52 0x12b445b83a50f66))) (q (q (w 0x23434848b78046 0x1dbc0eb87629177 0x27f657b84ea93eb 0x26da27bcc3309ed) (w 0x75c40a4a65831e 0x22ec3e84a6f90e6 0x1d4245dc873102a 0x31e427b47518046)) (q (w 0x1e740c9875c89ef 0x27fe01189fe94ff 0x29fa543c59718b1 0x312442347698ed2) (w 0x5ce011817294ff 0x12120bbc02302ed 0x8c0ba44858046 0x5e6011817882eb)))) (q (q (q (w 0x12ba258c0230961 0x8c25644af8046 0x12260118488895b 0x121a245c0230915) (w 0x8c25944878046 0xfde01183f68967 0xfd21fcc02307f1 0x8c1fd43f58046)) (q (w 0x22e601188b887f7 0x227a4a2c0231289 0x8c50b489f8046 0x1efe01187be942f) (w 0x1d3a315c0230c55 0x8c459474f8046 0x1d4e01187529167 0x289251bc023146d))) (q (q (w 0x8c47b4a258046 0x1e6011807891ef 0x7da54bc0231709 0x8c50741f78046) (w 0x8560118214941f 0x22f254fc023162d 0x8c62148bd8046 0x28d60118a34954b)) (q (w 0x28ca55dc0231905 0x8c3524a338046 0x2b560118c9e8d4b 0x268a2b4c0230ad1) (w 0x8c38f49a38046 0x2b5e0118cee8e3f 0x2fd239cc0230e71 0x8c48a4aeb8046))))) (q (q (q (q (w 0x1a4e0118692922b 0x2162518c0231461 0x8c44b48598046 0x213e011884e912f) (w 0x33b2144c0230511 0x8c4724aef8046 0x2bee0118d5c91cb 0x198258bc0231969)) (q (w 0x8c63646618046 0x2ca60118b289643 0x232a5b1c0231851 0x8c48948cb8046) (w 0x28be0118a2e9227 0x244a011c023155d 0x1b8c2444aaf81c6 0x32440c087c096df))) (q (q (w 0x2e1619b81aa8303 0x8d62cd82350b81 0x122a2cdc66b0915 0x1ec0bb4bd986ca) (w 0x2f8444e817497c7 0x45c0ba489d822e 0x2fd6690817697df 0x1aee23580bd0d75)) (q (w 0x2f6a5fcc1ed0489 0x2d4025801903da 0x5dc0ba8249048e 0x2f6e15186710d2a) (w 0x2ef2604c45b1431 0x1d0c4464bbd8b4a 0x7cc52a488d8416 0x2fe65fc8c3e94ab)))) (q (q (q (w 0x302e35b8bdb0689 0x82432182c5037d 0x91c0e881d50406 0x18aa614c6950492) (w 0x150c43a4c438ce2 0x308c1fc81cf0a5a 0x1dd412d8c850492 0x19cc0df452d908a)) (q (w 0x21d62788ce68ce7 0xc2c392874109f1 0x32b43db4c498c62 0x221a628c7750326) (w 0x1f4c19c8817059a 0x31b65db87b70316 0x246c3a74c5198a2 0x57c08780b09907))) (q (q (w 0xd742964c9180d6 0x23c44c083f90a8e 0x1c943a9871b120a 0x18d44408845190a) (w 0x2844443842b0832 0x614628850d0816 0x221a296cc6d0eea 0x14b43cbc79705b6)) (q (w 0x31461058a368a5b 0x31b61cb839113e5 0x12ca44cc25b1131 0x1b341fb4c858dce) (w 0x7360e68c26993f 0x361a652c44513fd 0xd642158b0d0abe 0x158458e4cab86aa)))))) (q (q (q (q (q (w 0x32d63718b128ac3 0x21f2663c4450965 0xf741e24ccf8a22 0x2ac0298070878b) (w 0x22d41ad4071880a 0x125c24d8d871202 0x2ae4bf8ca9084a 0x221a66cc6351055)) (q (w 0x30545364ce78c6a 0x231c0bf81aa982b 0xe5c286839106ae 0x33a6251897f09b6) (w 0x592676c63510f9 0x35c3868cd90652 0x9ac04c81c9000e 0x35e039824d12fe))) (q (q (w 0x33b20b2c6351805 0x128c67489d501ae 0xd5c463894b09b6 0xe841c889f30b06) (w 0x16f42d2806f077e 0x32a44bf83970736 0xe446548baf14c6 0x6aa037c97f06ae)) (q (w 0x2844203815902f6 0x11ec31184250a1a 0xd6c23889791232 0x35e4bf806f0762) (w 0x28440ac817d0355 0x25fc23d86230a1a 0x11c44bc80d707fa 0x25fc037891906b6)))) (q (q (q (w 0x59206bcca90762 0x5660e181c1038a 0x136c51e83831766 0x25fc06b8ca9084a) (w 0x5ee31a879881af 0x188c1948171126a 0xd6c508847b0356 0x2ac04a88b5124e)) (q (w 0x2404286818500e6 0x5f6212806f12fe 0x1e6449a817f0fa9 0x18d40c280730942) (w 0x69403685c0838b 0xd6c25285a307de 0x71442b406d9202 0x29040be806d0c6a))) (q (q (w 0x10144f0835d0156 0x1bc4bf89010a1a 0x264c697406d884a 0x716335848682fb) (w 0x32a2036c06d1951 0x1b44bf83b316d6 0xe0c6c68a8a8707 0x2ac4bf8ca9084a)) (q (w 0xfbe03680d700de 0x249c0cd86350f71 0x2e121fec11f0252 0x19ae4bf86230652) (w 0x336422283fd1245 0x266a386c66b02e2 0x33b442bccd907fa 0x188c1818a570b06))))) (q (q (q (q (w 0x101c1ae870d19ce 0x32a42128a5900b2 0x35c4a783590792 0x1b41d084a10706) (w 0x11ec23c897f0156 0x339c2ee862305e2 0x101c52c835d0e1a 0x32a44a78059084a)) (q (w 0x11c425083830792 0x25fc1ac847b08f2 0x1b41d080d70156 0x32a445a897e80b3) (w 0x12942128a1116ae 0x1b403780ab1952 0x315202cc05907de 0x168c2e084a5014e))) (q (q (w 0x2da2036c35506b2 0x29c463406f934a 0xd6c0ff83910157 0x12ec1d0899a81af) (w 0x2abc0bd41ff8b06 0x194c0ff8a6d06ba 0xc0c191817119b2 0xd5c23d84710c46)) (q (w 0x1bc2d2816501ae 0x1b44e78b6b19da 0x25fc65489270e5e 0x6a40d381a1030a) (w 0x3362036c0590a1a 0xc0c6768ab303fe 0x25e4089847b0c46 0x123c63383690792)))) (q (q (q (w 0xd645b5806d0a1a 0x32a44bf847106ae 0xcc134807081af 0xc8c0ac81650122) (w 0x16941e480d71322 0x2acc1b48b6b0c46 0xd5c1ac847b08e2 0x123c6338059034e)) (q (w 0x1b42868ca912fe 0xe44055894a8067 0x32a42478033094a 0x16428681a912fe) (w 0x109c02c403380da 0x1b6531890080b3 0x25fc02c803309b6 0x1664a080339952))) (q (q (w 0x2c2c038c63510ed 0xcc2c185bb0dc2 0x2dac67680591252 0x253c55a842b12fe) (w 0x125c5b5851f140e 0x10ac282803312fe 0x2ae4f1847119ce 0xbc42b5817d19b1)) (q (w 0x17741378bab0a1e 0x160c4a78303074a 0x295c6768a070c46 0x2b9c5b5847b08e2) (w 0x10ac28580590156 0x2ae019897f0a0a 0x193c66c83fd05d5 0x143c2b5871105e2)))))))))) (q (q (q (q (q (q (w 0xe940558a591756 0x1640198a07129e 0xc0c52b858319da 0x177413784790c46) (w 0x25fc1ac8b6b08f6 0x39440c40d788e2 0x19aa072c6350f32 0x1c42af85c304d2)) (q (w 0x169419186e102ca 0x336455a86230b06 0x1b7437384b307fa 0x2ac52c84a108f6) (w 0x11146768059074a 0x125c49480d719ce 0x11c45b58a07129e 0x25fc019847906b2))) (q (q (w 0xc0c19a885682b3 0x11ec55a86230b06 0x33b41d280ab14b2 0x56425089a101ca) (w 0x339c24b892900b2 0x2dac503894f01ae 0x25fc019847908e2 0xb343bb405986b2)) (q (w 0x89c11082ec81af 0x273c1cd8b0a81cb 0x136c57e415986b6 0x2ad426284ac82f7) (w 0x111436e85830dce 0x253c1d28a150dc2 0x273c038892902f6 0x33b4019894112fe)))) (q (q (q (w 0x5f62768b7482f7 0x2dac0bd851f02b1 0x164019897f02fa 0x14a46c3417b99ce) (w 0xe6c055805912fe 0x157c5de81648343 0x265405581a100e2 0x2ac2de897f0c4a)) (q (w 0x23468b892680e3 0x59601989411abe 0x68602c8aff06b5 0x38c5fa833512e5) (w 0x28443cc89cf1252 0x7fc19c892683ff 0x6140b286290342 0x1c42d180ab0a1a))) (q (q (w 0x2cb2038c63512fe 0x2a8c2af86250462 0x165c4748d111242 0x2ac0388ae11b0e) (w 0x1c60bd897f00b2 0x82c493833719b1 0x1a541248245011a 0x9340e7856b0e22)) (q (w 0x252c2a185830a1e 0x164055806f02b2 0x253c1d283910736 0x2b842768ced09b6) (w 0x25044bf80711202 0x2b443f940338066 0x2b841cd80330a36 0x1c448084db18f2))))) (q (q (q (q (w 0x25fc055805902f6 0x166216850c8067 0x2ba2037c3391029 0xcc6544071831a) (w 0x2ae4f185bc8067 0x1ee20accaa7095d 0x169458c41658232 0x68603d817482f7)) (q (w 0x329c41289151009 0x8c622284ae83ff 0x1c92134c0331171 0xf6c52942f18066) (w 0x2b2430f43698af2 0x20466f81728707 0x1c9438d43ef8316 0x96442143fd8b72))) (q (q (w 0x12be1b1853088f3 0x23ba298c0e3090d 0xcc51b456b899a 0x187e019874e8b77) (w 0x1c9c30f46298dce 0x194e01988b28c6b 0x122a335c18d13f5 0x320c30a46dd8dc6)) (q (w 0x1c360198a9e8dc3 0x1ea2388c6e30ca5 0x120c1fd48578316 0x1d3a477c6d102f2) (w 0xea466d45d18ba2 0x1b9c26584c70966 0x1d3c500836706be 0x2a7a1d4c3a50e7e)))) (q (q (q (w 0x15c2491c5270a42 0xea2493c1af0366 0x111439f8923068e 0xe943a7899d124e) (w 0x5e41f9848a8753 0xcc4ab43f38966 0x248e47887528e7f 0x33aa493c9dd0ea5)) (q (w 0x13ac62e492989de 0x3fc08849358516 0x19343294035806a 0x170a4a0c17301ff) (w 0x1c3c3a9494b8abe 0x161431786e0929f 0x25fe0cf88fe8dc3 0x2f0a48ac0331229))) (q (q (w 0x108c20284070762 0x277667281de9327 0x24d24f0c58310a9 0xac42ad4935834a) (w 0x249e1d28926942b 0x31aa51ecc4302e9 0xcdc0c04a41876e 0x2a2e019862a94c7)) (q (w 0x12ca492c9250fa9 0x1b7c4604aa7874a 0x1862374c4450dd2 0x6144ab4aaf9906) (w 0x4c103895e95a3 0x28940ba82ed008e 0x1d3c47988b30c9a 0x2ba663c8ab492bf)))))) (q (q (q (q (q (w 0x1b0a3b0c9230ec1 0x28c257fc411081a 0x1cfa58cc11f0612 0x2dbc4594b698612) (w 0xcc3a84b8586ca 0x2abe1858aae9787 0x25525fac5e51469 0x9761a2825d04c2)) (q (w 0x1014203839116ad 0xe46288887284c3 0x12fa281c49b0a05 0x1bc24aac4bb13d6) (w 0x1bc2098c131026a 0x227a09ac105020e 0x253c2b849eb8316 0x122442587c8929f))) (q (q (w 0xb344154c679626 0x1e8c18f895698d7 0xbfa63cc0330d42 0x31e663c80330e66) (w 0x7060e181c104d9 0x9b621384a31821 0x329e0ef84a31379 0x31e43718c670a59)) (q (w 0x31e624e80331166 0x2c3410c85390af9 0x304161457d84ce 0x3ec1248111039e) (w 0x7043158c790d2a 0xcc12681710afa 0x7061ae849d1582 0x70419a8c79122d)))) (q (q (q (w 0x292c5608b6506ba 0x329c136824d07e2 0x12742138a59176e 0x1cc0ef8a1107d2) (w 0x24c052808f0122 0x1ebc5ed879c814b 0x1a5412481ad0f4e 0x218c5e087d68383)) (q (w 0x19c44ab81c1063e 0x1f020e0c0330c56 0x1a5446e82cd066a 0xcc3ea87cf0c56) (w 0x1e9419a87e48afb 0x18ac34a88db0316 0x62c3dc48dd8066 0x70446e885097b7))) (q (q (w 0x93447f80a50afa 0x24c0398bb7194e 0x2961368427080a 0x70642f81291051) (w 0x253a136ca3f0c55 0xc2c370457d8066 0x237601989a290a3 0x28a24d1c27b146d)) (q (w 0xcc57548f591ea 0x185423785f29453 0x1c943a0830b155e 0x1894115857a8be7) (w 0x28de18281be8457 0x5d251fcc4311b1 0xb14164830719fe 0x22e44ab867101da))))) (w 0x621c0330c56 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910599196686),(1,14794586003383372562438),(4,98967590600839),(6,98967590600871),(7,626446022704158281875865084041),(8,657604719695413264),(15,130868802688602808906743815),(16,1094501713648107550),(17,1288072926284996630),(18,131951596798007),(19,70730683838633239379574991),(22,8523328107792261324935),(25,129),(26,6752269527285920596103),(29,900811744359817350),(43,8929210537655454359691),(44,120960507445393),(48,16616688715103144019930474951534026758),(49,129207784546474),(51,62870636594536924620898443),(52,1139544310817661106),(54,1139543211708727503),(55,131952066560054),(56,1288077327485624345),(60,12322888955985366491143),(82,932342440383422609),(85,132506990739668),(107,9664126992),(114,1414190210337841178),(123,118477903405421912725274630),(127,287),(132,139104463052973),(149,1825580289944514897476308764278790),(152,8855279414832968810608),(154,8855405529915917942896),(157,8855279415932480438384),(159,16107044919),(164,981886983952629915),(165,14228791503),(172,1670886045396910106),(177,134702188298408),(178,702627518674624539),(184,14362820694),(185,1288047087694594070),(186,1288047087694594062),(187,1288047087694561294),(188,1288046537603203086),(189,1139543211641249949),(190,139104463233229),(192,963870386419859479),(195,8855148809893817745441),(208,1288047087694594065),(218,91819019944070),(219,94018043199622),(220,98416089710726),(221,124804368777350),(222,911232676960712175905661231149),(223,14905419600110310195234),(224,8855419042361449373723),(225,95117554827398),(226,157785757728790),(230,896375582583990803756034416682),(238,10847144912192706764806),(239,14765203601),(240,8892398125847945208020),(242,100066833784966),(243,8929291605748087439565),(245,91282533294887394091450382),(251,4722780864068108902429),(252,1058466322915647630),(255,747786514375157185347024453646),(264,10994736881380184383498),(266,4722884455657577693222),(268,102266125508746),(277,9335115480016877224109),(278,131953610391664),(280,12765664863547799822362),(281,1085481323207401670),(282,1085496716772851885),(283,5111711970866114490478215791067284),(284,8966171582546465898696),(285,138554573168781),(302,7870367246532081557994390608412689),(304,121509995208846),(308,17594266599438),(310,576490992228941846),(312,11585118260682304167978),(316,11437247068317056942099),(320,11289668611578937106450),(321,11289920813158069854226),(322,282270278373146871828672757766),(324,7583793184),(325,1646745),(327,132505178193935),(330,837769598330101906),(331,1089973376620331187),(332,1089971177462849682),(333,8929206034605582499975),(341,139102986346675),(342,109415461452963107158966287),(350,936862535571259531),(355,1058472916629209118),(359,9298244509316563935374),(366,4427461800660425834520),(370,11142108172536653242382),(371,7505387856700126030729720984199195),(375,11585037213481465954335),(376,413),(379,65894353330339971014918343),(380,6973675491067398676618),(383,10603651102),(391,113810192179353),(392,960671695881713977011655163933),(407,9335151500564874297500),(408,856757874586225719177164103711),(420,2028466290842674116885172300431366),(422,29922832695026112912244742),(425,14794739153262386675778),(436,8707921672962785812686),(438,12027664488512367419398),(441,1085481323139809415),(443,12215107614),(445,968388282986668167),(448,936862535235256395),(449,76473561187221736735260878),(450,129207046365387),(455,9298253512118309126343),(456,8855473046524315656291),(458,12281397278),(460,120407261946010),(463,129206643695786),(468,316950433232153379682829066271),(469,12175256455500821782538),(470,12175328513094859710474),(471,12175328519691929477130),(474,954876934080757899),(476,8634067138824709456011),(482,995415378242396298),(496,8966198612941531054278),(502,12322888959833724805134),(503,7890565457472276351061644189843471),(505,57496048109911269118111202800784588822),(506,1504246261309063238),(507,1504246261309063182),(508,1504246261309030414),(509,1504245711217672206),(510,576522881690370096),(513,1094492920978464918),(529,116562259992721),(534,14228791441),(535,4036603679599397980529884507149926254457978914),(536,927841589400092687),(537,1058466873409249419),(538,76473450484245341574242449),(540,1085496717242663119),(549,916177787583101432530488442964),(550,12470512451469814947858),(552,1139544312092696783),(553,968387733029568659),(561,8966135553199758000274),(563,1089990971020664967),(566,921139219441970303187357696050),(569,995415378779332754),(572,131955220398129),(575,1139545409590984885),(578,188022327492678),(579,188022327492630),(580,188022327394326),(581,1540278906820018198),(583,1139543212312682703),(591,14430077081),(598,1558296054712647754),(599,13208337187768711700553),(600,1558296054712582170),(601,1558295504352788506),(617,247616118703174372530829410332),(620,1139543761397407953),(628,9335147007963584700620),(629,14832697501),(634,139103053611165),(635,1094496220117393614),(636,63140865400599605772963154063977316386),(637,38688983890906357032017937),(638,76171292834334579202171080),(639,111230030769542853118722102),(640,129207314866379),(641,139103993290967),(643,1134992876326101023),(649,194620672491619),(650,194621209395299),(651,10551929453568162258970),(653,15705358563),(654,16242229475),(655,16242262243),(662,16241279009),(664,1540278906819698713),(666,13208337187767973437495),(670,8523418197380820164758),(672,1080990919329906854),(682,2535600816102142132265419658395682),(683,931039717589282765553613455432),(684,2028404386284037923462673126735878),(685,891425031574052344718489354278),(688,9335137998014074421417),(689,76171219020333936612565192),(692,63145347830456800377835441619514777626),(693,8965694149300729634845),(702,58830449360938),(704,8670987639219748421766),(712,277331515939561726010775109666),(713,2515288693821595256373964144181282),(714,13429788193594314162220),(717,1292580927314640918),(720,119856968966234),(723,1139531665762648237),(725,9298244509318241714380),(729,1135040711928217778),(733,32438948806682),(744,576524531696025650),(747,8966171583096624423118),(749,16980254908),(758,13651153627726985224245),(760,14362001441),(761,921066079466777105720622407732),(762,931043344366755122988932989012),(763,13724936103172250435636),(766,14832853207),(768,1103514965451964596),(769,76473487395749536770457772),(777,12215132319),(781,9298240006262598221958),(783,416),(788,347),(789,3539072),(794,371),(796,14351864145614343323654),(797,14430118091),(798,14499438098204019736582),(799,14647012050793696149510),(800,14315123789751604543522),(801,14942159955973048975366),(802,15089733908562725388294),(803,15089887040847405711394),(804,3449143),(805,1761462),(806,3514655),(807,3547451),(808,3121439),(809,428),(810,3318025),(811,2269453),(812,3481873),(813,1040449725315334286),(814,2434178864865653283477311055216692),(816,1549697656571709014030),(818,3416349),(819,1058466873409265803),(821,1288077324264357913),(823,10671292474),(824,3547423),(825,10662668463157113323554),(826,16107618416),(827,14794739135668052885538),(828,3187043),(829,2069053383902744706177133699153926),(830,3186987),(831,990912328437547147),(832,14647165200672710262850),(833,1053957225595887754),(835,3285347),(838,4722636725238385344526),(839,8929210537655118545042),(840,576517380843585550),(841,31133049948876931300982798),(842,3547439),(843,3186995),(846,124829265653053476420935767),(847,3547447),(848,6715335502891617730614),(849,3383611),(850,576493741612089370),(851,10551947481162623221791),(853,14020088512500852293692),(854,711649014735487006),(856,138550679928953),(857,3088705),(858,16912449591),(859,3547457),(860,3285353),(861,16617236416925606785221221818539524102),(862,14942313105852063088706),(863,1058470171273437386),(864,1089951383434608754),(865,15052993570294320398402),(867,15052930516600733884422),(870,3023183),(871,4722848418062922276878),(872,3514703),(877,1085481871217991825),(878,1932092074401251350),(879,3449175),(880,563013732679901244),(881,3514711),(882,309517351981630540618521722909),(883,3416411),(884,12802558351145194414111),(885,3514715),(887,1139543212648317130),(888,1080944184179867760),(889,1058466323049701515),(890,702641815480746012),(891,80273610948728),(894,120410483171473),(895,3449191),(896,3481959),(898,1053922586415644778),(901,120410953343179),(902,63779392733266),(903,3481963),(904,343),(908,72846488553444473883279498),(910,118208104464417),(911,563012083009585200),(912,1090000867430719627),(914,3383424),(915,3416435),(916,3449203),(919,1085494517682217105),(921,576508585757302815),(923,16107184253),(924,4722884455657577725994),(926,114363102478407),(927,4026925088),(929,1441220604195110944),(930,13577366650333239574576),(933,119858982232154),(934,927825091356794911),(935,3408000),(936,3440768),(937,3473536),(938,4722884453457749270607),(939,98968060395688),(944,38689574294820702671994959),(948,86871888756769),(960,12765561280206010277919),(971,16241590386),(976,1360130521396756497),(991,4612231017761558331496),(1005,819735405792378934),(1007,837749804301860922),(1009,8633787858466026315806),(1010,12215091228),(1011,127558852329543),(1013,113259899199566),(1015,14020088508102268911645),(1017,9003105606939157643476),(1019,132505983885488),(1021,9335137995265026924744),(1023,2454431560583041301546289728946210),(1025,1134987379708313724),(1029,68723436552224),(1039,981871590655082529),(1048,539769060099315557196938428422),(1061,8043744286519219970071),(1063,562999985160060959),(1064,563013732679901243),(1066,13577348635934797389885),(1067,927827290380050463),(1068,188022327369750),(1082,139100838690973),(1094,7383589410300383433029353017270304),(1095,196819561537571),(1096,14228791499),(1097,113813011112078),(1098,1612398074985767010),(1099,576493739732811793),(1100,1360149212691685393),(1101,3383583),(1102,316930483483928229463072055310),(1103,68722698223645),(1104,1292603465826435104),(1105,10551947470165694996502),(1106,1058459725644046478),(1107,2941215),(1108,3449209),(1109,1094503917638443206),(1110,85772107784223),(1111,1693419988130340967),(1112,8486484160886587252763),(1113,3506304),(1114,76473450461721297466007696),(1115,7018293141067373108565363972071506),(1116,576478346570022926),(1117,594280738806936855076787576874),(1118,66528239034471),(1119,594245071879327059109264850984),(1120,1540278906819895327),(1121,1058466873409683663),(1122,1080990919330169030),(1123,116562125701262),(1124,12359895052267089952816),(1125,4722911480553876881456),(1126,1085496717242654918),(1127,1360143716006101034),(1128,5111761502068101214180215605035022),(1129,13208332681419566997559),(1130,1080949679992578107),(1131,114363101405199),(1132,10551947470165694996494),(1133,1360145915297792014),(1134,58827899101234),(1135,1094477525801844870),(1136,113812742217870),(1137,282280554095039643588122443794),(1138,1771076599854733148174),(1139,38687840102695747849551898),(1140,1139543212648366288),(1141,120960977207450),(1142,14315123791400871985186),(1143,8701861847966236941350088009269262),(1144,3481935),(1145,3416379),(1146,10588994080701652656157),(1147,38690238400125353480118301),(1148,8855491084563197567006),(1149,121510733422799),(1150,1040449725382910154),(1151,139102113759385),(1152,16980353224),(1153,76473081472792229632860314),(1154,3481903),(1155,4722636725238116909070),(1156,1302680),(1157,1761439),(1158,16107372656),(1159,777500098112323837167787278395),(1160,109416162059945487457017935),(1161,3210048738393644548118),(1162,56628540211214),(1163,14362787926),(1164,139103053766856),(1165,3416445),(1166,14315123807345938333762),(1167,100066228912182),(1168,1094504467595583658),(1169,2744448),(1170,138549069357086),(1171,4722852930459380867114),(1172,7563885732483294199953),(1173,1135022013384884302),(1174,1139543210634641553),(1175,8892371088853662244999),(1176,7674777888648294695046),(1177,7822356349788219818144),(1178,16174522521),(1179,990912328639307915),(1180,138548934582331),(1181,138548666663033),(1182,13208413754460270542886),(1183,927828394321231905),(1184,17594266632214),(1185,11585690271164783878194),(1186,1771058585456223633422),(1187,132505111175335),(1188,1085497268004847784),(1189,1085494517749383337),(1190,3481969),(1191,576519582752784426),(1192,1139539913106604205),(1193,1139543212648112304),(1194,66499000698567076326113426),(1195,70372771102752),(1196,1040449725315760270),(1197,1035947773277192231),(1198,576504185160458262),(1199,11693206324639258850398830625206598190873434079250),(1200,264949393987766173110248816646),(1201,1134993975368638494),(1202,1360145915297710094),(1203,50780788071051228687237254),(1204,15704342583),(1205,10552181672741024563231),(1206,13651153631026661179442),(1207,132506722140336),(1208,1245239),(1209,128655343681579),(1210,132505379938511),(1211,1612345298024710199),(1212,1139531116342476954),(1213,129207784136843),(1214,1058466322848465038),(1215,139102113751193),(1216,1657386792259280913),(1217,1139543212648317098),(1218,102264782921786),(1219,139104597278781),(1220,1139544862318485724),(1221,14630469687),(1222,1139531116342493384),(1223,12483493946),(1224,990912328639144083),(1225,8523382166934332252302),(1226,139104060407989),(1227,11585073225236054728730),(1228,1630362445917274171),(1229,3984978645767349035034),(1230,3416427),(1231,1103514963975757970),(1232,1540294300586926102),(1233,4722884429266077171738),(1234,1085497268072218825),(1235,9298086821201158496334),(1236,1058466323049865370),(1237,16107307057),(1238,12765709898993713274909),(1239,702640708787601423),(1240,1040445877025054862),(1241,1532056),(1242,1094495120404332698),(1243,10551893412126692425745),(1244,86871888822305),(1245,114363102093451),(1246,14832853192),(1247,129207314825421),(1248,118211594215559),(1249,14832730312),(1250,1810641),(1251,968388282987135177),(1252,120410617782426),(1253,1085497268005109960),(1254,104576695564619044209549341),(1255,1761484),(1256,851282596235452572),(1257,968389382498336903),(1258,120960239001757),(1259,120410617741466),(1260,247607957051781775102520213519),(1261,1010267275345448851108805279782),(1262,16979796113),(1263,233649442471950),(1264,13577871057889954422845),(1265,16174973137),(1266,70730204191756627444236440),(1267,14765596832),(1268,139104060407869),(1269,68722698215453),(1270,12215058486),(1271,102266796187706),(1272,1094498968963555482),(1273,1058466322915647686),(1274,1035927979517337616),(1275,118211594494102),(1276,819734300642762767),(1277,10551929440923711389721),(1278,9298244509318174711965),(1279,576511335945879578),(1280,4722848418613416312911),(1281,2028466291749516073564784185065478),(1282,1491096),(1283,8634067138824709456076),(1284,13356005721448725102666),(1285,62871485144761566481203340),(1286,1414199006430904346),(1287,563012083009781840),(1288,1671321),(1289,132505110650929),(1290,7302553858654636807933865796984872),(1291,10551803340134145040406),(1292,1040449725517127830),(1293,7674777888648898789520),(1294,262466865186225991416331452422),(1295,1139539913509396685),(1296,1099011914909311159),(1297,4722776353871411855374),(1298,576478346570055702),(1299,3210048751038095417370),(1300,3221569574),(1301,1085494518957400233),(1302,12618090908207934595091),(1303,4722776342873476685846),(1304,576493741612023834),(1305,563016481593065532),(1306,576529479565672540),(1307,122105197404644304371384354),(1308,5940563244597837381766),(1309,114363102478471),(1310,576478346570055694),(1311,4722776342873476685838),(1312,8670960626971792859293),(1313,13208413754460270772294),(1314,73450914556265487358607560),(1315,8560329705974331457736),(1316,1040455772629557383),(1317,8671005660219488985293),(1318,8671005660219757420744),(1319,1135040711928479954),(1320,10551947485558790660121),(1321,8707921672962785788108),(1322,36271648864101102147436578),(1323,139104530301141),(1324,14295892128),(1325,1058466323251216591),(1326,139104597409992),(1327,1414162721943052317),(1328,103915862712458),(1329,963873136809541655),(1330,1288072926217846801),(1331,133605831123122),(1332,13577380161132188794897),(1333,70730683825120790760251596),(1334,8634058125577939419334),(1335,1080990366620844071),(1336,9335151511563212128460),(1337,15089999657227509891106),(1338,16617114724944771795730637837180223498),(1339,307042983687456028022492430370),(1340,14020102025498287898653),(1341,12322906976431257542726),(1342,13758603409),(1343,1135040160829710414),(1344,16617195862012035674647215093927985158),(1345,145657470096019569166547312004427082432546),(1346,10551929453568162258958),(1347,1139543212648104124),(1348,1040449725516931207),(1349,432),(1350,9298240006267967611082),(1351,76171292834334579537576138),(1352,9298240006267967471818),(1353,2028466291749552967052931537059858),(1354,76473450479738995181469900),(1355,68723436568618),(1356,2535581007851665260734022372622370),(1357,120960977616923),(1358,76171182131347190535807180),(1359,576524531696156754),(1360,1657391190910009447),(1361,1139543212648267957),(1362,827014676003959742973000204302),(1363,12765628834200420999194),(1364,8486430102296889712670),(1365,1062978719844114637),(1366,7383693401798483610300883088785451),(1367,576529479028670523),(1368,38689869460746877604061239),(1369,16980476117),(1370,139104463192284),(1371,1085494518957662409),(1372,132506990485703),(1373,86446239585456102966550542),(1374,9298253517067185193170),(1375,12619077196526933065735),(1376,1094504467595583690),(1377,1139544311555875029),(1378,1044962120432017577),(1379,1139544311555612853),(1380,76473450488742895968469198),(1381,14905514202091300945954),(1382,1085496717980950733),(1383,1139543762806472877),(1384,88519276462128),(1385,8892371093253520957623),(1386,28455182449),(1387,68727060520992),(1388,1058470172011749515),(1389,127008761258150),(1390,138554908508349),(1391,73450951463264434129682638),(1392,139104396075209),(1393,8929215044004330766538),(1394,1090000317138518221),(1395,132505916833952),(1396,139104463192279),(1397,70371965747238),(1398,133606435250377),(1399,4722884429816101527578),(1400,208915598639157),(1401,12765628834750780792858),(1402,132505916858528),(1403,1135039612953878729),(1404,111838699131638170830815314),(1405,4722929496602325114972),(1406,599233709292125307270466224332),(1407,123314603015258981840576578),(1408,1414224295265525810),(1409,121510733349021),(1410,1044962122311057576),(1411,2535600817311215543840439949131810),(1412,1085496717980852429),(1413,1044962122311319758),(1414,1085496718383546573),(1415,255045873673483131460744527882),(1416,1094495670428213395),(1417,1540294300586926150),(1418,1139539913106481325),(1419,708167596529302829302429630496),(1420,576510784042254365),(1421,129758144053347),(1422,1139543212648366292),(1423,1094498968963309715),(1424,103371644061172647355605014),(1425,130306826453197),(1426,986402131404865678),(1427,1914087023150121030),(1428,5801363422547628973613459480379424),(1429,13097638680886774136866),(1430,98967590625448),(1431,114363101438023),(1432,1044962122311327951),(1433,1035945575999725770),(1434,129207314849999),(1435,103915392950410),(1436,1089991520709894349),(1437,1058462474557808840),(1438,1058470170803519626),(1439,1103511116020621519),(1440,15089945614031377539106),(1441,8929215044004330725581),(1442,986399382491603098),(1443,1139543762404016328),(1444,114363102224523),(1445,1058470171206344843),(1446,1040445877025063113),(1447,1139539912234213546),(1448,34458075451054093767082002),(1449,262471398731836522570574807046),(1450,100066833784975),(1451,14832722120),(1452,131956899332294),(1453,1441220604194979857),(1454,1058460275534078091),(1455,1094495119531794579),(1456,9298244509318241714379),(1457,510087517066062512720043040790),(1458,1058460275534569670),(1459,1085485721589465289),(1460,32438814507037),(1461,139104396075212),(1462,86441553801713007995387935),(1463,235851083202582),(1464,1338782651207984607975840436797446),(1465,963884682889658520),(1466,1139543762806735053),(1467,1414162721406165018),(1468,100067437764751),(1469,130306356682952),(1470,9335151511563212128465),(1471,1067467474789310662),(1472,1080950781651591198),(1473,936862535436583047),(1474,576517382991372310),(1475,837756402579759239),(1476,76171182140359338062487722),(1477,13208386729564038815782),(1478,1058466322848104590),(1479,1085466478256726161),(1480,1139541005906608234),(1481,1094503917571096746),(1482,995408229805039670),(1483,579421832554398342737652990090),(1484,114852675792881974466011165),(1485,968387729405624455),(1486,819740897712545809),(1487,224308023345251),(1488,9298194954321929101383),(1489,1747451634491203618),(1490,1135033558256984169),(1491,122407096840658888262115334),(1492,1819509228529131554),(1493,16309305557),(1494,133606435250389),(1495,1085484072322023622),(1496,282280555164959807612756787240),(1497,120960977551507),(1498,120960171901073),(1499,10537345169),(1500,7707855447465569746147547103592506),(1501,8966176092743230144716),(1502,1139543210836074669),(1503,11585118287072999202845),(1504,10551947455322220896270),(1505,420),(1506,1062978719843827884),(1507,166037463367694),(1508,986403781008212107),(1509,113812943978638),(1510,69823140860635135085887632),(1511,238047488983054),(1512,98416425255046),(1513,8966135548799832473746),(1514,114852675792886373519163437),(1515,1094498968963571890),(1516,12618036865013211848726),(1517,85769960300575),(1518,73450582456316567458594962),(1519,1040455772025569414),(1520,11806492700365230940177),(1521,1288047087694561297),(1522,986406529988247702),(1523,127007486189734),(1524,1040455773166624934),(1525,8523413693780991590534),(1526,1085481323139948679),(1527,10551803340134145040398),(1528,129206173646957),(1529,11031603344631304355874),(1530,4722929499351238410332),(1531,118211661652110),(1532,6125540270295956658547411164413986),(1533,8855139785649448001595),(1534,127008760782983),(1535,9298240006267967209642),(1536,132505379897520),(1537,98967590600824),(1538,1139531115805270173),(1539,13577744960948678787120),(1540,8523382168583599734931),(1541,8782600301256811027694468970307598),(1542,113808983597131),(1543,166037463367722),(1544,114362834026656),(1545,8523413693231168536710),(1546,626468390562241052337866662092),(1547,9298140900131283918875),(1548,1049465171377447046),(1549,14027448473),(1550,4722722300228375150609),(1551,113260302041103),(1552,2914801757321091604502),(1553,111225898279992691517685777),(1554,10551947454772330766350),(1555,13355924648408021327914),(1556,8782530966338483356790588807725070),(1557,8855274911783164182555),(1558,1085496717980573866),(1559,13651113095330339184727),(1560,837768498281513018),(1561,14832820381),(1562,124806650757288),(1563,1094503917571063974),(1564,1094503917638443174),(1565,1139539913509134509),(1566,9335137998015349260457),(1567,50180425894264476946820392258879422498),(1568,13577348635934797389872),(1569,2028404386284037909946376149786638),(1570,73450730012249808406995078),(1571,15906562251),(1572,2535600816101810032318700660940834),(1573,8486321992267675230262),(1574,9335151511563211866284),(1575,1135026966354985116),(1576,576519580135342106),(1577,8929215044004330766496),(1578,1040449725651345550),(1579,1085494518957547689),(1580,139104060244156),(1581,1139544862318485692),(1582,132505916407961),(1583,990912328639144093),(1584,1139544860908757149),(1585,1630362445917470779),(1586,819723859510845494),(1587,846816881224395310870028804166),(1588,1099011914909573335),(1589,12482723895),(1590,129207314800841),(1591,1139543762470928564),(1592,995413729243398294),(1593,1040418382992457758),(1594,62476251402708055010567875212901515298),(1595,1094495120404078731),(1597,810742502202212376),(1598,12214992912),(1599,1035941176207327271),(1600,981870484633411611),(1601,3121280),(1602,1878051077896093722),(1603,963853886832238615),(1604,1053944579600334891),(1605,711654509138894875),(1606,86871620132894),(1607,7896044219949998620695),(1608,4462645157823652441288706662539409),(1609,11806735941479722090528),(1610,1135039057962598461),(1611,126456051990567),(1612,1085495067438088337),(1613,1094495120403939478),(1614,1094502817254269082),(1615,1661872248267030542),(1616,411077715929231053555777610326019267510278),(1617,1441222257086529568),(1618,4722884447410435317786),(1619,14698094737),(1621,1139543212648145065),(1622,14832345241),(1623,72543223797119520225738892),(1624,1035914785915191329),(1625,134704537338008),(1626,1932107468168159302),(1627,1711436585126035516),(1628,3948013091777675517969),(1629,91284894117785883143143462),(1630,7708226811946787259666526789664816),(1631,1040445877024596103),(1632,8855419025868774957083),(1633,1914089222441812010),(1634,1058466873409659027),(1635,12765664862997775466522),(1636,1058466322915647623),(1637,1085487920612253835),(1638,117570471193471488694116358),(1639,1053908291220725859),(1640,13208332681419566997542),(1641,206716776947813),(1642,1085496716705767594),(1643,1085496717511073962),(1646,1035948325181448397),(1647,117570471175457090184601610),(1648,6863008500583537827867),(1649,1139543761329848473),(1656,1630427866926506043),(1657,73451135930705171090948302),(1658,130306960687304),(1659,132505983910064),(1660,132505111232672),(1661,132502963617937),(1662,767614100285683726121861111835),(1664,108211921663782136048042022),(1665,4125806661722910743014263376384913609589063714),(1666,13355951674954057474093),(1667,549957784193497929607120731413282958934050),(1668,16616688715104353277841031299877453839),(1669,14942159955973921456143),(1670,1360119526280503334),(1671,1139544311153205436),(1672,1139543212648169648),(1673,8855491110951476633678),(1674,132505916407953),(1675,132505916399761),(1676,1094503917571178700),(1677,13825917006),(1678,132505916383377),(1681,1080962878159519856),(1683,98967926169768),(1684,8670987648569691422859),(1685,128105185681579),(1686,13208386729564038815799),(1687,1414189110893436978),(1688,6368958896100940945218756199923752),(1689,9335147005214604058805),(1690,1085497268072161425),(1691,13429788193594314154028),(1692,8966099522201434030248),(1693,1080992565912535083),(1694,927843788423381007),(1695,1080977169930895409),(1696,708149460649332364503163338776),(1697,684613119896707095),(1698,8855473044873370263623),(1699,981886981401468955),(1700,837748699420680207),(1701,8670987648569691291786),(1702,9335137998015013798060),(1703,1022435325195247754),(1704,8117553796212875042955),(1705,1080990919330291919),(1706,1135035761441079339),(1707,596757829619378413292138127536),(1709,8043618171433854951451),(1712,100949475365900790123339790),(1713,139102919458976),(1714,9297843626821280489496),(1717,133606435152087),(1718,1094495670428688586),(1719,708167595791297950662873317407),(1721,166033839439910),(1722,2535548813854562320350263904632866),(1723,131953677172766),(1724,986399382491603083),(1725,5792966772361025167496),(1726,1139531116342124698),(1727,1139532216457429020),(1729,92487031332919954129707026),(1730,203417369329699),(1731,9335137995265295384776),(1732,9335142504913780359354),(1733,72846414743955678869184710),(1734,9335137995264959815880),(1735,11585037196439035527179),(1736,9335137998015013822650),(1737,2312442299146564760276648040136722),(1738,71032730817082908377956486),(1739,8486466158036507517062),(1740,133605830647955),(1741,8966104026351018393747),(1743,133055269986450)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x337c17583050c81 0x33344764c7982de 0x193c2ac8c79144a 0x224476c0330c56) (w 0x310c18382c90106 0xcc39286af068a 0x246459f89889887 0x34a259fc42112ea)) (q (w 0x327c2db4c79877a 0x32a60708a2e993f 0x7f668881fd11d1 0x301a66cc3bd1125) (w 0x6942864c0784ca 0xe744e14cdb89e2 0x93461e439d8222 0x12842518b469387))) (q (q (w 0x26c621189b0987b 0x2f8a672c08d07f5 0x271467b4be3831e 0x2e160198b8499cf) (w 0x1d124aec03312b9 0x23e42da474584b2 0x169a47cc7d10fae 0x225a193c4ed064e)) (q (w 0x21e43d8876f063e 0x32541a245a78066 0x33ae12c888499d3 0x1f32676c2890fa1) (w 0x22a43a84cef811a 0x1eec5f787d699ef 0x40ba4cff905a 0x10541fc40018252)))) (q (q (q (w 0x29561c68a549a3f 0x21b40df8d0b1171 0x216414f81ef0362 0x93c1a182db01c6) (w 0x6de06581b68687 0x101a42cc0051b2d 0x285a690c40907b6 0x1b428648f591ea)) (q (w 0x1212036c4251ac6 0x1d343e24d258876 0x2d0e2718b428e9b 0x314a694c3651a49) (w 0x11ee6b1847b09b2 0x2f5c22c853d0a35 0x17e422a85dc8a7b 0x2c361ac8b0c98a7))) (q (q (w 0x13a2616c2131859 0x138c5ba44e986b2 0x18de31b8ca296eb 0x24a2651c4f113a9) (w 0xfa40f34929834e 0xee649b83b883cf 0x292372c4cd0dc9 0x61c59440a58352)) (q (w 0x10e62128438926f 0x26c244ec18b1139 0x18bc57d49b186ae 0x232e31988ca95f7) (w 0x324235dc34b0d75 0x12046334b298346 0x32460198ce898cf 0x1012446c2211119))))) (q (q (q (q (w 0xd12674c4270126 0x18b45fa4d598066 0x18c63188aae97eb 0x5d226cc50509b1) (w 0x141603d82571142 0x2a121f7c3ef02e9 0x12fa450c12b008a 0x315217ac2f50c3a)) (q (w 0x1012557cbeb17fa 0x2f525bdc89316f6 0x311c2604bd58626 0x281a574c4db15d2) (w 0x2b9c215847116d6 0x36c0bb4c479ac6 0x357e03f87729abb 0x35826b3c64d126d))) (q (q (w 0x34ac2de4d619246 0x18c2cc83690b82 0x8de11b816086d3 0x1f1441d81291039) (w 0x2a9e0948aa69a57 0x2aee55d8d5b02e9 0x2a526adcc6b1009 0x234421436986d2)) (q (w 0x3f40684d698fa2 0x1e9418f882c81fb 0x17ec63049399272 0x117c14985dc98c3) (w 0x35c61b284848527 0x313c2138c1119d1 0x313e1df8d789823 0x210a674c49b1395)))) (q (q (q (w 0x3c43e64d459a8a 0x10ec2434d799022 0x204462088189b03 0x26ac4ab4d97902a) (w 0x2bc411286409b3b 0x36861a281ef0c32 0x368e3be82db0fa9 0xdbc4ba82bd16cd)) (q (w 0x4e609c8398857b 0x369625189bd0a19 0x26826d3ca7d139d 0x246c30f47118e22) (w 0x36ae18f8a329b53 0x36b63ea87d70f3a 0x187c4798bbf0729 0x843eb879d0f92))) (q (q (w 0x24042758dad0fa6 0x861bb84c5137a 0x1f3c39287410fdd 0x18bc275879d098a) (w 0x1fbe48087d70fa2 0x1e743eb84c51b55 0x1f4c48087d509d6 0x143c5938752977f)) (q (w 0xfb403f875c964f 0x29e26d6c40b086e 0x36b43ce89cb0b06 0x1c943a0875311e2) (w 0x24943e284f70f8e 0x1f5c01087cd177e 0x131427589bd1202 0x296467a89ca8f8f)))))) (q (q (q (q (q (w 0x1f1e01087c7084a 0x1e743eb84c514f1 0x272c2c1892509d6 0x320c28489010042) (w 0x14263e38901124a 0x143c3e081d70a65 0x13f43e183350a92 0x26f43e4856b0faa)) (q (w 0x843e684eb0f3a 0x1f4431787530e02 0x2efc28489010fae 0xfb2010c5090fde) (w 0x1a4a27ec5491192 0x204a317c07f04b6 0xcc652469392d2 0x1fbe01987528f8f))) (q (q (w 0x1fba0fbc03303ed 0xe941fb48c98e02 0xd942888a42924b 0x46464587a494b3) (w 0x269253ccc811042 0xc243d44bbf8b4a 0x23be32688ee9903 0x2a7a641c20b1461)) (q (w 0x295c2b04c8b8a26 0x63c3b145618b2e 0x33d60c7876a994b 0x302a670cce11019) (w 0xcc4d58773031e 0x20ce3fa88691066 0x1ec26d6c6370ce9 0x36be3da87b9117a)))) (q (q (q (w 0x1f543e888af0f99 0x1d444548daf0316 0x1f440c587b49b5f 0x1f940c583769b63) (w 0x22ee01988ba9b67 0x187c32988ef1909 0x29a2477c08d074a 0x9642db4a69882a)) (q (w 0x36d658689ce990b 0x36de3cc89dd0eed 0x31126dcc1910326 0xb6c3bd4c45800e) (w 0x2e8c68686409b77 0x1a42686c2c50592 0x9e26dec209010a 0x2cbc242427981d6))) (q (q (w 0x1d4437386df0966 0x7b42994b2f8e9e 0x167c1154dbf83e6 0x63450887588457) (w 0x14646cc459f8eba 0x13ce2798d0e9b83 0x138c1ee88fd09ed 0x13da271c5a30c4a)) (q (w 0x2b4c0f24a6b94d6 0x188c53584591382 0x150c4a38c350bf6 0xdd42ae8ab7177e) (w 0x176c271835b16d6 0x209c288882489c7 0x176e62588128a87 0xd6a4a3cb7516d5))))) (q (q (q (q (w 0x27524e0cb3518da 0xcc49149d589d6 0x34440fe826a9247 0x29ae345821083fb) (w 0x2b4e08980ff02e9 0xcc315867117dd 0x312e07f8178977f 0x2a562cb8aab1529)) (q (w 0x2aae3b9818f0fa1 0x1d62636cca50f81 0x6340c78ca5926a 0x111437487809a1f) (w 0x34665d68d188dd3 0x302a44ac5471129 0x1f4c3ba8dc380f6 0x95c6e14dc5906a))) (q (q (w 0x13746cf84be9b87 0x21ac617884c9b3f 0x2136293852110b6 0x1f42617ccf50f91) (w 0x1f5267ac77300f6 0x2baa6e3c799031a 0x2cf26e4c201049a 0x370c3154dcb8766)) (q (w 0x373e54b88849b9b 0x1f440e0866b0f29 0x111407181c49ba3 0x217c3e887951ba2) (w 0x37564ba8d8a9ba7 0x15fa4e9c10713a5 0x26e25a4c3c11692 0x29e40ac4dd78946)))) (q (q (q (w 0x566137828d12da 0x43c068843b165d 0x207c53c81490162 0x375c50889bd07d6) (w 0x61401983350522 0x3ec213871d0be2 0x2cbe4dc8769014a 0x56406883350291)) (q (w 0x207c0588445021e 0x26f41f5846117b6 0x6146eb8a110942 0x3ec213871d0be2) (w 0x26e44ee8507014a 0x2cbc29684c50ed2 0x43e3b489b903be 0x2ba0acc18b0de9))) (q (q (w 0x109c0488031014a 0x2b402984048063 0xc40ac808f014a 0x26e40c28427021e) (w 0xfac508410f8ed2 0x74c583415983be 0xfb449e8aa10822 0x1ec46d787b506ca)) (q (w 0x1e9c3cf8ac11396 0x74e3a98701129a 0x49c6728abf1501 0x1ecc45b8af3074a) (w 0x1bac198852d03a6 0x23432986d10dc6 0x1ea43cf87af0066 0x74e4dc8bdb0946))))))) (q (q (q (q (q (q (w 0x1ea43ce810f1b65 0x118614f8d0687d7 0x1eb43d589bf093d 0x2a7c21d8441087e) (w 0x155432386fb0a26 0x28cc5fa82a30b1e 0x18cc3d3879f0f5e 0x36ec2f28afb0f66)) (q (w 0x22f4319860903e6 0x1ee43198cf70bca 0x1e9419a87a28deb 0x1d6c132880b059a) (w 0x1d6a3d5c1850352 0x18440ef850d180e 0x18cc392871b098a 0x131c2aa46118f56))) (q (q (w 0x182457282d50f5a 0x18543d98a11093a 0x1e9c3cf86110dc2 0x1c943a087350b8e) (w 0x1ee42f286f50c66 0x15ea308c7b91b76 0x306c28646f59712 0x2f7c2498bd28f57)) (q (w 0x2d540148b9a8927 0x2d5a45bcbe917d6 0xde4200802715da 0x2afe4e28a8189ee) (w 0xecc11ac2350431 0x286257dc41b19aa 0x2540dd845d0206 0x322a583cc55012e)))) (q (q (q (w 0x190c1a486f90bd6 0x308a1a4c3a7074a 0x309c3f845eb8d9a 0x17ca366c1af0366) (w 0x2a5c5a085c90e62 0x1c3c2c282710ada 0x1b84315864f15aa 0x19742da45f38616)) (q (w 0x15b454b85f30b92 0x2b54387894d04e2 0x1b84237862b0c9e 0x161431883d30616) (w 0x17cc1c68a828be7 0x1c7c2da82c907a6 0x1b842378ad5129a 0xf4e2c286310616))) (q (q (w 0xf4a2f9c0130911 0x21b441b87fd04b2 0x20ac43e85af0e6e 0xf4c4b9827087a7) (w 0x16bc39b862b0c9e 0x1dc66642719056 0x280203bc17702e6 0x31721e9c4c7087a)) (q (w 0x352a318c28b137a 0x1c3c156465d98f2 0x1aba156c7531172 0x10dc36d473785e2) (w 0x96412b88810eea 0x371236dc797049a 0x21ac3fc89dd0672 0x1dd636d87970066))))) (q (q (q (q (w 0xc405280670d81 0x342c42280b3084e 0x37146058073011a 0x1edc0d283390fa6) (w 0x222418e831f037e 0x205c36d89570eea 0x221c16c82d5059a 0x1e5c43588350ff2)) (q (w 0x19e29680330c56 0x14b60ef80a519cd 0x18e2017c02f0145 0xb2432083ef022a) (w 0x289405c84b28147 0xfbe45986eb0246 0x7f60fe8bbd159d 0x2a1a2c9c3d50b25))) (q (q (w 0xcc51846c192a6 0x111c07483f28db7 0x106620c8b6487e7 0x347a3bac3550ff5) (w 0x4a40bc45eb8bd6 0x9dc22185d28f2f 0x1c4c38a86390d02 0x7c42d8859514ee)) (q (w 0xe2c0248017044a 0x1a545c5824b15d6 0x1c9c3a987010c56 0x14444a783d10e9e) (w 0x110e450817284ef 0x53e0a8814f0d55 0x5465a38d651179 0x293a2cac7990b8e)))) (q (q (q (w 0x2cda340c60b164e 0x18944a8857f1692 0x1a043cd89010b3a 0x1e442a4859500ce) (w 0x2d9447e835d091a 0x125c4e7849b0766 0x16563c487990c66 0x176452e848d16fd)) (q (w 0x52c4e788bd0bc6 0x1e5424d851b092e 0x1e443cc8789091e 0xe2411e893c891f) (w 0x7bc10e81bf0d7a 0x16d42b782a50bde 0x15242c288bd141e 0xf2c3c787870efe))) (q (q (w 0x1c3c38087250e36 0x1e643c9862d0ea6 0x1e52340c9cf0742 0x126c1ef86811396) (w 0x125c3c4814b139e 0x1a06247879b0f22 0x1a042008497071d 0x125c3c4814b091e)) (q (w 0x1cf4521438f8a36 0x52c31987530e02 0x123e3cc84970f12 0x15b4151821f0ffd) (w 0x1d0438786090c2a 0x1c943a9846b0e6a 0x17943168bf5153e 0x36344e5879b0b06)))))) (q (q (q (q (q (w 0x1e641e587870efe 0x1e6a340c7910a22 0x17941ee83df156a 0x1a043ca88bd091e) (w 0x1e441c780670a22 0x52c4e787990936 0xe3e3c984970f12 0x2de405383391261)) (q (w 0x354c5f48d5715ea 0xde42e3851f08ce 0x23f41d88c5507ba 0x1e2424b814b071e) (w 0x302c3be4467939e 0x2bd4126818502fe 0x1e3c3c3877f1aae 0x18ac62a807307ba))) (q (q (w 0x52c1c788fd0762 0x5fe4e78789092e 0x17540c28d5d1431 0x1df43cd8a5d1266) (w 0x2d642878b071412 0x19c4387817f0f2a 0x1e4c24d862b0ea6 0x1cc1ef83a106f2)) (q (w 0x52c1c788fd18aa 0x19c4e78789092e 0x1e520bfc03308ce 0x52c0bf84390b2a) (w 0x2a820bfc4970f12 0x18cc2c187250e36 0x17bc57f438f8f32 0x1e6c53988bd07fa)))) (q (q (q (w 0x1e1c3bf83030c4a 0x9642a486330f1e 0x1df40c7875888cf 0x6142868339085a) (w 0x18ac35b8467068a 0xe3c12c8a0505b2 0x13dc3cc8633092e 0x1e446b5817f07e2)) (q (w 0x1e640a88066868b 0x1e4424b849b068a 0xd162cc8ce882a3 0x273c0a8879513c6) (w 0xb343c14151892e 0x24841148bc5066a 0x1e121c7c5990a32 0x1cec35b89b30e86))) (q (q (w 0x1e6c2f2862d0c12 0x6141c78067168e 0x151c3cc849b15ea 0x16642e0824d161a) (w 0x54424b89e3139e 0x179467b8608871f 0x1e6c55f862d00ce 0x151c1c78901137a)) (q (w 0x1e644e7849b161a 0x36ac033438f82a2 0xfa43cd877b15be 0x131448084eb137a) (w 0x110433c8af888cf 0x179411385550c82 0x2fd42638d748883 0x1e1c3bf82a30882))))) (q (q (q (q (w 0x18cc3a887290f1e 0x1182220c55303e6 0x131c2c785550d7a 0x1dfc22086170c2a) (w 0x1d042f2878f0f0e 0x18cc3a887290e4a 0x2d62220c55303e6 0x10ec24685cd0a1e)) (q (w 0x1824220878d137e 0x1c943a887350e52 0x273c1e580670bca 0x18cc0a885290ace) (w 0x11061c787950f32 0x11041f0848d1579 0x54424b849b0c16 0xeec59b438f871e))) (q (q (w 0x14642bc89210456 0x1e6c5a3859d0c4a 0x5442338497071e 0x273c3cc817f07e2) (w 0x116448741518936 0x1e542c180aa8457 0x182437086150a8e 0x179411580668157)) (q (w 0x1e6424b80ab0bc6 0x193c24d89bd0f0a 0x1c943a087350c56 0xc2c0a887931366) (w 0x25e2055c9b30f0a 0x8ae24d8ae908b2 0x369c3ca8a690eb1 0x18943bd85830b46)))) (q (q (q (w 0x1c6c64183030612 0x5fc3c989cf0e4a 0x26f40a889b30f0a 0x1e6c11581130936) (w 0x29ea055c0330156 0x23143a9835d11e2 0x8ae2d78633082a 0x19c450283391a81)) (q (w 0x1df21c7c0330c56 0xfdc3ac807d1212 0x614286840b085a 0x125c3a988f1071e) (w 0x1e341d289b30f0a 0x5443c9817f0156 0xe3e019849b1202 0x30743bd8da70eb1))) (q (q (w 0x1e4c0bf820b0dca 0xc2c3cc862d02a2 0x1e344d987850777 0x6141c7879b0156) (w 0xc54519444195ea 0x13ac540877b00ce 0x126c4f18441098a 0x26cc3c28799092e)) (q (w 0x11061c7879b0156 0x1d4c115870f1221 0x1dec6d387590c5a 0x11043ca858511ee) (w 0xe941c7879b0c5a 0x26cc3c280ab0f1a 0x5443c987990936 0x179437040ab82fe)))))))) (q (q (q (q (q (q (q (w 0x1b0c5a08c408457 0x104438d82a50bde 0x16145078725117a 0xf2c3c787870efe) (w 0x5440bf8793139e 0x1e443cc85490c66 0x29f4197438f8156 0x26045108ac70eb2)) (q (w 0x22f438d8a050bc6 0xe3c3cd89010e4a 0x146c0bf89cf0936 0x1e542a4863302a2) (w 0xe3e05587910f32 0xc0c2868b4115a1 0xc9c62684d90d86 0x290c3cd83611202))) (q (q (w 0xa942f185e50bce 0x1dfc3a888bd0dfe 0xf2c24d878f0f0e 0x1e54319817f139e) (w 0xe3c03385110f32 0x5443c980ab0f22 0x1b0c6828646864f 0x179c3878a4306c2)) (q (w 0x1d4c37f82a51b7e 0xc9c3c28751117a 0x18cc1c780670a22 0x1e3c3c3877f0f2a) (w 0x5443c989cf0796 0x1e64055879102fe 0xc2c2358616864f 0x2f542e782750ffe)))) (q (q (q (w 0x1cd43a087290c12 0x17943928751153e 0x14443ba879b0c5a 0xf2c3c3877f00ce) (w 0x33a21b0c7990f22 0x18b418586150b06 0x1d04193849713c6 0x2ac3c2862d0e4a)) (q (w 0x6141dd438f8f32 0x31a43c684f715ea 0xfc43cd838f0bc6 0x278c3c283610a36) (w 0x5fc0558327092e 0x1dd44e781510f26 0xc9c4f180ab139e 0xaf2055c9b3092e))) (q (q (w 0x63c405415186ae 0x2acc252417f84ca 0x1d6215ec59715c2 0x69c3be803309f6) (w 0x266a193c1851946 0x2acc31185830606 0x2ac15e8793074a 0xc9c3c6877b023e)) (q (w 0x240423883830f1a 0x2ac5b984a51966 0xb545d843618f12 0x12cc663897105b2) (w 0x193c37582eb043a 0x22cc1848b1912ae 0x1dec08f80330c56 0x1e643c78185064e))))) (q (q (q (q (w 0x1e341d280ab0f16 0xe0e3148af2864f 0x1314278877b023e 0x1e4c3c683270a1a) (w 0x2c2c2c18cf0864f 0x1c3c6b88791134a 0xcc45987530dc6 0xc9c26d8a070876)) (q (w 0x1e4c1b083550736 0x1e24055878b057a 0x30dc03342bd8f2a 0x34840358a0a864f) (w 0x2f5c0334361883a 0x1d8c03e8808871f 0x1ddc03e88468737 0x1f0416887d48777))) (q (q (w 0x136c60a441d8efa 0x22e408b8d488883 0x118645c89af144a 0x24140e881ef0491) (w 0x1b462344678cda 0x384055448f89b6 0x1cc2038c1e89b3 0x155626d84be89f7)) (q (w 0x10122bcc42519f1 0x17840334595884a 0x8e611c80668bc3 0xbaa2f3c7291a05) (w 0x19a2f7c30d04ea 0x2343cb462995be 0x136626c8c868c57 0x19a316c4150c5d)))) (q (q (q (w 0x13b4220462f988a 0x23546d889568883 0x16e2319c0331052 0x77a340c4110682) (w 0x128c3b480218042 0x1a0238ac9b90dcb 0xcc392871b0aa6 0xb6454c8cbc8d03)) (q (w 0xd0439dc03305aa 0x1a0419f84f9098e 0xfac392871b0e82 0x36c43cf87a70f5e) (w 0x369440f80330316 0x2f6c4ee842d0a0e 0x1da40c284a10e2a 0xa2c01044f99372))) (q (q (w 0x170405281d28043 0x2d5c50883cb07d2 0x17c414581df098a 0x18c424e87bb103e) (w 0x61438a818b13ba 0x1da427c84371372 0x34c32b806483a7 0x10f41128041013e)) (q (w 0x55c0aa861915e2 0xc7c26689ad12ae 0x1b9c39287410cc6 0x19345288bc10e9e) (w 0x46451280e91166 0x23451e40418066 0x213c40e40658066 0x19404fc8491076)))))) (q (q (q (q (q (w 0x5560c7876e81a7 0x1642145c03307f9 0x6343ac43e9844a 0x63c3be43fd8eba) (w 0x2a7a1fec3fd032a 0x13e601984450bca 0x28d230cc1291419 0x132e01984cb0b1a)) (q (w 0x163609383a70965 0xfda1f9c12307e5 0x2c0c6a843f79526 0x90c1364657877e) (w 0x9b601989a304f6 0x1c564fa807f18fd 0x19a392cd5f1085 0x17ec033445988b2))) (q (q (w 0x17662ec80668bf7 0x19a2eec5dd00cd 0x146403345df8bbe 0x1cf646f80668a33) (w 0x19a28fc5c70a3d 0x171c14c45d58baa 0x17e62fc80668533 0x19a304c0330c11)) (q (w 0x171c232445588aa 0x117e22f806688cb 0x16da22ec45d00cd 0xcc2da45b78066) (w 0x185601986148b6b 0xa5a30bc0330c2d 0xa4403342978b8e 0x16e601985b88523)))) (q (q (q (w 0x19a390c5c70e41 0x171c4cf474f936a 0x14762e3851c8ea3 0x19a3a9c9f100cd) (w 0x295c033478b949e 0x1cce01987328f2f 0x19a274c4e900cd 0x2b0c03347a7957a)) (q (w 0x1f4e45580668f6f 0x17d22abc0330aad 0x299c03345f58066 0x1fee56080668ff3) (w 0x19a3ffc5c715f9 0x171c5714817921e 0x1fce3f98066906b 0x2b92422cb5f00cd))) (q (q (w 0xcc3aa486b8b8e 0x22062e38ab48eab 0x19a1f0c3e100cd 0x2eb403348879756) (w 0x228658880669113 0x19a346c0330d19 0x2a3c03348ab97ba 0x22e60198be09167)) (q (w 0x180246fcbbb00cd 0xcc36746018b8e 0x85601982148d9f 0x19a478caed00cd) (w 0x291403345b38b66 0x24262e38ace91ef 0x180a487c5c718dd 0x2f4c03346038b8e))))) (q (q (q (q (w 0x248663b80669223 0x19a352c0330d49 0x326c0334931993a 0x253e0198a229267) (w 0x15a24a8c5c719c5 0x34cc03345698066 0x255e563806692a7 0x2ce2231c46300cd)) (q (w 0xcc0de49818b8e 0x266e5c98066837b 0x334a39cc0330e71 0xcc44b499f8066) (w 0x268e0198ab0912f 0x2bba483c033120d 0x35ac03349a58066 0x26be0198b98935b))) (q (q (w 0x19a4d9c03316c5 0x1a403349b5963e 0x26fe2e38d8880d3 0x79a4f8c033145d) (w 0x171c5ba41e78b8e 0xa6e2e3829a9403 0x19a201c40300cd 0x171c0844a0b9b36)) (q (w 0x15e2e380568213 0x19a506cd9900cd 0xcc34844f789ee 0x175e2eb80668d23) (w 0x27fa507cd6d00cd 0xcc2b549ff8066 0x171c53f456b80ce 0x5f62e3817c9443)))) (q (q (q (w 0x19a511c0331815 0xcc0ff4a259a72 0x2276019889c83ff 0x32a24afc03312bd) (w 0xcc6494a2f8066 0x28d661c80669463 0x327a12ec03304b9 0xcc1d44a3d8066)) (q (w 0x249e01989268753 0x23e23b0c0330ec1 0x171c5a148f98066 0x11ee2e3847a948b) (w 0x30f229ec53d00cd 0xcc2e84a4f8b8e 0x294662980668ba3 0x141252bc0331ac1))) (q (q (w 0x171c34745058066 0x15862b080668d1f 0x367252ecc6100cd 0xcc58c4a678066) (w 0x13f601984fc94f7 0x3142534c03314d1 0xcc51f4a7f8066 0xa4e1498066947f)) (q (w 0x36f2540c0331b41 0x2afc0334a838066 0x138e2718066951f 0x3732279c4f300cd) (w 0xcc6414a938066 0x2a7e6e080669533 0x7f2558cd1900cd 0x171c42641fd8b8e))))))) (q (q (q (q (q (q (w 0x124e2498066909b 0x372255ac5c71b3d 0xcc6e14abd8066 0x2b060198c84957f) (w 0x19a1a4c0330691 0xcc1e9445188a2 0x171e2e3894687a7 0xfba156c0330559)) (q (w 0xcc47343ef8066 0x17ae01985ea91cf 0x32f213bc03304ed 0x33cc03349478066) (w 0xce019846080cf 0xe0a230c8d51051 0x15a41764383899a 0x15a608f84cd062a))) (q (q (w 0x189431185a308fd 0x1fbc2888cc288ff 0x2b0e34a8a8a91ab 0x249e40e89271041) (w 0x9d469782a70ba1 0x2e2a153ca8b0c9e 0x29542da4ac78a92 0x34b44024a558b6e)) (q (w 0x29fa567c827104a 0x47c3e34ad184f6 0x2b7e100857c95ab 0x2b8e50384710ffd) (w 0x1e0c572c9dd0ec5 0x2022574c1910326 0xf941ef8a690802 0x5f444088150b06)))) (q (q (q (w 0x28444ee89010ec6 0xd74178871b0946 0x245c32986e31626 0x298c1efc64b101a) (w 0x203432986e31342 0x54a531c64b122e 0xb4c16b810d00c2 0x298c4028309023e)) (q (w 0x198c40387d9101e 0x2c4c00d8ae905e2 0xf7c3c180dd0f46 0x203432986e31342) (w 0x2052030c64b122e 0xc2426282891a2e 0x1843b1891f15aa 0x268457483df0302))) (q (q (w 0x203448b86530dc6 0x20d2030c7a30c96 0x1e0a06ec4bb08e2 0x220416d81e71422) (w 0x18426d864b1032 0x2b9c63a881480c3 0x1aac30a84c5099e 0x12840cf831f05aa)) (q (w 0x1e8c40387d9140a 0x319417887350e82 0x436030881b1032 0x160c40a842b0b89) (w 0x27ac30a824d0b62 0x28145088547063e 0x3194304810d0f82 0xbc439a87411032))))) (q (q (q (q (w 0x1863d180611036 0x18e46668d8f0a25 0x163c2ab410d8cf2 0x185408687030c82) (w 0xc74115410d8616 0x1ae433b85130aae 0x43414086990d0e 0xe2c4b6870d0a56)) (q (w 0x201c3ec880f0906 0x193c5e187290e82 0x1cd430481f31516 0x3bc16a85e505e2) (w 0x2144402410d81d2 0x24d462f8813102a 0x319c242886b0876 0x29cc5194153922e))) (q (q (w 0x121c21f86c309a6 0x54c1c5810d1342 0x284448b84eb0796 0x1f64407849d0946) (w 0x1f04030814d100e 0x18240f986530dc6 0x28142f282f10e6a 0x2494406410d9032)) (q (w 0x204c1cd840b0da2 0x336c32986a112a2 0x69452789dd0f56 0x43440d84f1140a) (w 0x2202086c0610f82 0x13ac50889d507ca 0x53608680610946 0x197c25684c706a5)))) (q (q (q (w 0x6c05b80f50692 0x11144d08b1312da 0x59c40387d9101e 0xf2c24e89170216) (w 0x194c37586e31422 0x1eac4048bc30e52 0x154c45e84a309d6 0x53440d8c650c12)) (q (w 0x20540cd82f10e6a 0x20640868061126a 0x57c061846481eb 0x3d4406812f097a) (w 0x13ac4ea83db07ce 0x12742518a110942 0x186030810d0336 0x3d60cd812f0731))) (q (q (w 0x283a030c0611409 0x6443d1410d8c76 0x2b92097c78309e2 0x236a097c12f0326) (w 0x13c43d1414d849a 0x2774502412f825e 0x2a9216bcc6d02a7 0x1b4440887fb00fe)) (q (w 0x203414586530a92 0x206460283e504ca 0x22440308a11102a 0x1a8449a84a10816) (w 0x6543c1850d12fe 0x4bc305818505ae 0x1d8c5ce81530ec6 0x1fec408412f82a6)))))) (q (q (q (q (q (w 0x2014030856a832b 0x329c406881b066e 0x62c3e081910f06 0x1e8c0c98763025e) (w 0xb5e4948a108323 0x28421a4cbb70321 0x15240ca435380d6 0x206438f828b1026)) (q (w 0x2244205826507ca 0x20540308a110942 0x206c0c289350a1a 0xd243b18191025e) (w 0x4bc6568190825f 0x10ec2ec412f940a 0x6565db89ec8323 0x283a1a4c9e71965))) (q (q (w 0x1fec552439b876e 0x194c52b86d11022 0x202403f80f5101a 0x1eac20583db07ca) (w 0x13bc4ea8815122e 0x28442518935093a 0x1d8c0cd8061140a 0x69418740f5832a)) (q (w 0x2a4a1edca050337 0x4bc40387d9101e 0x6543b180f50f82 0x6566dc87b881eb) (w 0x14ca1efc07b1229 0x3c44a044839192 0x12b618489a48943 0x1cb43848a1508d9)))) (q (q (q (w 0xb1416486770c8e 0x1ee408f8860897b 0x13ae126873e89a7 0x464032452b8fee) (w 0x9b462545538316 0x155e19c812e84db 0x19040e882550491 0x1ee22d8c16d19be)) (q (w 0x5da0c9c7770326 0x31c49941c5838a 0x31e455838f141a 0x19231dc9ad0a35) (w 0x4bc07a87a3022e 0x1c5ef465f900a 0x10fc237870c8cc7 0xe361c684ae887f))) (q (q (w 0xa5a257cab715c5 0x1b7432942a98552 0x8c626682308d43 0x233a35cc58511a9) (w 0x88410846dd84b2 0x1c2626e8c5e8e07 0x2eba12dc25b07bd 0x16da0a8c151076a)) (q (w 0x20cc54543b58816 0x1c7e26e87aa87bf 0x35623c1c43b0d41 0x355444c47f79356) (w 0xd743504807910a 0x11ce25a8472906b 0x231a428c25716d1 0x2f3a248c4910932))))) (q (q (q (q (w 0x1c565148a8b0e2a 0x237431c830d0621 0x2b4413d811d0236 0xfe208dc1d103aa) (w 0x4cc0b0411d87ee 0x2c24558430d9606 0x2cd45d743118a32 0x23321fbc379077a)) (q (w 0x165c440489186f2 0x233649183fa9157 0xd1c5e186df0909 0x146432e43478696) (w 0x197624b8aae8697 0x19a20cc419139d 0x349c68840678622 0x146451589531306))) (q (q (w 0x23f64e288fc923f 0x248e1bc8497118d 0x127441b82db0f0d 0x17021a3c347105e) (w 0x18c21581e1157a 0x2224478835b07c2 0xc9c28c87d3039e 0x14640318ab08857)) (q (w 0x6d41e088f68f0f 0x71c2a085650056 0x2ac22b2c5190b5a 0x123417b45ad8b3a) (w 0x1e5c529835505ef 0x123628c842b0b5a 0x17823e9c3711675 0x18a4246862514c2)))) (q (q (q (w 0x1e5c3fd805f0fa6 0x1e1c21585190b5a 0x10ac17b87a680bf 0x294c1aa82f780be) (w 0x1fec21585190fa6 0xbda246c519110e 0x2c10c42f79112 0x58c5828463066a)) (q (w 0x22cc4b787f303ea 0xd5456d839306ea 0x15d402f842b0a32 0x22243c3848d045e) (w 0x7d60e4860482c7 0x17c6e5833503ca 0xd6c1f28b4b06fa 0xbdc28c83790fe6))) (q (q (w 0x2224246842b02c6 0x1fcc0fa854083cb 0xbdc584837903ca 0x17c444816306b6) (w 0x5d202fc5190856 0x20e20b1c083024e 0x1dba0f2c7890cd6 0x33220fac83f14ca)) (q (w 0x86654e83bd0d7e 0x51a17bc44f06b5 0x31fa0a3c4c11766 0x369c1fe435599de) (w 0xbdc63843759372 0x10ae0828c0885ef 0x29da246c00717d6 0x15d6112825904a6))))))))) (q (q (q (q (q (q (q (q (w 0x2ac22d6c5190b65 0x181628c85b3943e 0xdfc24a845900bd 0x24cc0db838e8c53) (w 0x2ac4031805f1242 0x36b20dbc5190c52 0x288a35fc2f10d5e 0x9240d682b5101e)) (q (w 0x2414545895d011a 0xd6a3c3c3470fde 0x11a425181df172a 0x152457f84ff08d3) (w 0x203c40886471196 0x7b464b821f059a 0x25341248247035a 0x1afc15187ef120a))) (q (q (w 0xd1c5028d1b04b2 0x104423486bc83db 0xb6446581bf081a 0x365c40c8811044e) (w 0x1fbc4a687d9101e 0xd1c50282a304b2 0x222c56b866e881b 0x10341668a0513ba)) (q (w 0xddc0f6807f18fa 0x346c35f82590f0e 0x22c042863880ff 0xcdc3e84085868e) (w 0x1fe03f86748117 0x196a0f6c33708c1 0x22a206c91701b6 0x1c42208c795031a)))) (q (q (q (w 0x1822234c85301e2 0x2a5455144ff8a9e 0x85e10b89828a9f 0x6b40d98cd10fd9) (w 0xda62a783688cdf 0xc9a2a7c34714e9 0xa6314802906fe 0x32540ba8651196d)) (q (w 0xdfe44287d11b62 0x55c57883d90b21 0x199464a87f506fe 0x22140f786691236) (w 0x226c3578c910f6a 0xdfc11287d102ea 0x5d444d86af1922 0x27743b941578fa2))) (q (q (w 0xf6611f8bee86ff 0x194c31986db0c9a 0x11843da88290fa2 0x50c08986299b62) (w 0x2fba099c133027a 0x9d410e81ef1a12 0x1a9436d86330c9a 0x21a43fa86531282)) (q (w 0x11843da88290fa2 0x7e209ec3471b62 0x146c4e088c307c6 0x32c062838f0c5e) (w 0x7bc69840c5819a 0x50e35b864f1ab2 0xf8e2f18da90c2d 0xf8a317cd7d1109))))) (q (q (q (q (w 0x117c14885dd0616 0x131426d8829110a 0x117c33a8133097e 0xc0417a8adc87c7) (w 0x12fc149857708fa 0xf8c003873d0bc2 0x2c099845f0986 0x143c56f83008527)) (q (w 0xbd430e8adc85eb 0xa4c43d85dd08fa 0xe841f1873d0bc2 0x2c00384c3097e) (w 0xe72149c45f0266 0x35f40d1823709ca 0x23cc4198a5f0f6a 0x1f446b4861f1516))) (q (q (w 0x2f44060826f0266 0x20a406780070016 0x1ed211bc339050e 0xa1e0c281a311ea) (w 0xc343da8db111e9 0x9bc14381110072 0x1c0058bd10182 0x3c08842878fa2)) (q (w 0xa1c0c28db1110a 0x4cc3e880f10046 0x1c0058bd10182 0x44401c89d6801f) (w 0x304099800f033a 0x33c003800b17a2 0x22e43da400f9086 0x2a143e881991356)))) (q (q (q (w 0x1dcc3928967030a 0x194c357864d001e 0xaa414b81c905e2 0x2f440608237102a) (w 0xa4c41480070016 0x8e116800f90a6 0x12fc26e8339126d 0x33c09986530c9a)) (q (w 0x2f92007c023001e 0x33c003800b17a2 0x4cc5f240238266 0x2c5e8800f046f) (w 0x1ce2007c0cf000e 0x26a443d88731a76 0x2a5c3178460850f 0x21ec4148d3b11ba))) (q (q (w 0x4cc00789a904de 0x30ac09e400f819e 0xa5e3848db0827b 0xb1405182270e7d) (w 0x90c12084430ade 0x2a1415c80870102 0x19243f7870f01e2 0x1fd404583471786)) (q (w 0x193416f84a710d2 0xcdc14b408b8ca6 0x22c63888528147 0x2cc4d4887b0146) (w 0x1c0058bd104de 0xa3440a89c91322 0x33c00784c30742 0x3c4134408b8266)))))) (q (q (q (q (q (w 0xbd63e88d690553 0x28c1468815066e 0x3c045802310a6 0x25ac203400f819e) (w 0x1f4438488fb1b62 0x3c45b740238c9a 0x22e42988150fa2 0x2644045835d0045)) (q (w 0x2302011c81510a6 0x1f4437180230876 0x8e19b8853102a 0x22e1b8814b13e5) (w 0x15fc18a864f1601 0x1ed40f388850e56 0x2d141ad89190ba6 0x2c6a5808b0a1e))) (q (q (w 0x115c21d82931052 0x2212045c133096a 0x134273856f0c1e 0x75408d834d0f6a) (w 0x25942e9822303a2 0x2414387872711b6 0x1fbc30f85d1054e 0x21ec69d8ad111ba)) (q (w 0x12d459280730116 0x21a43fa80b30876 0xa4c414827b0266 0x147c33140cf868e) (w 0x130c1ff82931352 0xcd4414411b8266 0x46c2a281cf12ca 0x21ec261807307fe)))) (q (q (q (w 0x26a43f789050a3e 0x185a08dc2930266 0x221449c89430b92 0x20a426284df09c2) (w 0x2b6c4d58c0e83cf 0x23cc0f3835b1326 0x187c2be8741120a 0x46c69d82f10fde)) (q (w 0x130c1d084bf1392 0xcd4149851f10f6 0xa1a0f3c1331352 0xcd40f382930266) (w 0x79e09984c30742 0x25e45818bfb1109 0xd5c1b888c6850f 0x4cc25f811b050e))) (q (q (w 0x189c442411b9052 0xe842b785830c1e 0x33c2e884c10bc6 0xc0c387811b0876) (w 0x34ec46e848d0fde 0x9ec099887b0a3e 0x22a067c2931052 0x33141de89a911fa)) (q (w 0x20a413d8133019e 0x33d41ef408b8526 0x1a82067c3370fa2 0x10ec078826911ae) (w 0x36c416b84108237 0x108c19b87d10236 0x214c06184570266 0x33c19a881508b6))))) (q (q (q (q (w 0x352c69d8a28819f 0x26ac045851d14de 0x33c0058339102a 0xa1e67a811b8526) (w 0xa3643d8ac311b5 0xa345c6811b0131 0x4cc00580071356 0x26614380cf1052)) (q (w 0x24144b289d91451 0x4f208dc3470fde 0x108c05983390dfa 0xa4c06784570132) (w 0x22c1c885d2850f 0x1c9c143881504f6 0x20a421d887b0c3e 0x55a045c293019e))) (q (q (w 0xdc45a28db11856 0x24c28e84c51206 0x352c66289f300e6 0x22c2b383bd171a) (w 0x115c06780990846 0x22e14981330016 0x35f46e7409983ce 0x237423081330116)) (q (w 0x34ec04c881504f6 0x22c4d4887b0526 0x8a04cc8290266 0x8e3298099066a) (w 0x272419a849f0459 0x8c04581330132 0x8c14b82f48047 0x214c19b8335102a)))) (q (q (q (w 0x36c426e81608117 0x30c17a8337030a 0xcd440a88530116 0x22e0118133066e) (w 0x2f9414b80db12b9 0xcdc3e8808b08b6 0x22e01188430266 0x3c404cc3351029)) (q (w 0x257406d823710a6 0xcdc01188430fa2 0xbd404c40a38146 0x214c19480999b62) (w 0x20546d88a848187 0x7246bd8332819f 0x3240618037038e 0x1c43ca8a8b1066))) (q (q (w 0x214c3e8808b1ad2 0x194c32680a308b6 0x33a01bc0231086 0x214c04583350642) (w 0x194c32680a308b6 0x30e0118d690fa2 0x30c69183250131 0x214c0458023006e)) (q (w 0xde19b80a308b6 0x2572045c51110f5 0x210c3ca80e3031a 0x2663e8802310a6) (w 0x1374419835302bd 0x4f454580d5034a 0x4cc05980991ad2 0x1f4414980370046))))))) (q (q (q (q (q (q (w 0x2c09a8be48047 0x266011845b0266 0x8b407e80d50279 0xdc09980b30132) (w 0x8c22d800f0526 0x1cc1a08c28801f 0x8e1a381850306 0x3e007813f00dd)) (q (w 0x1c47f89dd0135 0x15ac44240378016 0x1ed40cf8183006e 0x20a407c800f10be) (w 0xc3c04d4037866e 0x1be0058007176e 0x2660ce80930305 0x1abc45c806f0f69))) (q (q (w 0xcdc0c1882905e2 0x3e404c89ab0ee6 0x7b43fb406f833e 0x2660c2819d0332) (w 0x118401b811f132d 0x2054007885f0f6a 0x187c4798bb71052 0x26419b81830136)) (q (w 0x1c03782f10d5e 0xde19c80f90016 0xfd4037c4a91ae1 0x351432986d10dc6) (w 0x47204cc84310e6 0x1c9404dc6530da2 0x143424e840b10a6 0x25fc4ee819f1086)))) (q (q (q (w 0x131426684c9110a 0x217c43487f50166 0xdc09687b5001e 0x143c2f185de8147) (w 0x221446983150c2e 0x76c68040c393ba 0x104c48e8a030cf2 0x30c3b9872507da)) (q (w 0x21ec2a78a9f10e6 0x12c457983a70746 0x1d0436886eb0e02 0xbc432987ef087a) (w 0x12744298ad513fe 0x21a43fa80b31086 0x334065811310be 0x3c003813b1052))) (q (q (w 0x205401b812d0f6a 0x30e1a380a30672 0x1d041d08bf1135d 0xbc40fb82011a76) (w 0x3c089885f0db6 0x23fc4428829062a 0x1c09d819f0186 0x28c01b812d0f6a)) (q (w 0x28e08181b6806f 0xce440a80370049 0x83c33c81cc806f 0x21ec207854f123a) (w 0x351421e805f0136 0x12242438b8506be 0x210c43487f51342 0x1fbc38786530dc6))))) (q (q (q (q (w 0x214a04dc34710be 0x4c441440c3893a 0xf9c03e815f0136 0x13bc3d5850d1086) (w 0x2cc00387731422 0x30c07880d5001e 0xdc3e882cb0f2a 0x26e1658795176e)) (q (w 0x109c05283530159 0x2edc251803a8193 0xa4400381110586 0x2434003c0fb01aa) (w 0x243201dc09b102a 0x1f4201dc03b034a 0x3c42f8037109e 0x2a4a04dc3351052))) (q (q (w 0x21a43fa80cd868e 0x1dcc067c0370fa2 0x3c6e988531b4e 0x3e619a803b006e) (w 0x293c03e86cf10f5 0x23fc20587731086 0x3e40d28cdb13ba 0x3c42f809b110a)) (q (w 0x26e01d80370fa2 0x6343ca8bb71555 0xdc3e8809b01f3 0x217c24e84688137) (w 0x205401b87d1001e 0x2054012803b0136 0x13b428640258136 0x104442403b939e)))) (q (q (q (w 0x1dcc0c480ce8083 0x1f4401287b503be 0x13b4020409b806e 0x1ed442f8a110796) (w 0x9404d80c303a6 0x10600780370fa2 0x26e1d28aad184d 0x1f4466083350c51)) (q (w 0x30e01b8025001e 0x30c40a84d91281 0x1f446608041030e 0x9601b8025001e) (w 0x258201bc23f0e7d 0xd1c31f4041868e 0xe1a380028187 0x1912067c3470c85))) (q (q (w 0xd1c36140fd868e 0x4461a386388207 0x2e9a08ec3470c79 0xd1c587412d868e) (w 0x4ce1a38c748263 0x342a09ac3471941 0xd1c66f413b868e 0x55e1a38558827b)) (q (w 0x4aa0afc3471999 0xd1c142412b868e 0x61e1a38a228307 0x30a20c4c3471891) (w 0xd1c4af4199868e 0x7361a388ec833b 0x2bfa0edc3471885 0xd1c55f41e7868e)))))) (q (q (q (q (q (w 0x7de1a38b7083db 0x9da03bc34700ed 0xd1c39d420f868e 0x8de1a385b0845b) (w 0x29e213bc89b02e9 0x59c087428582ce 0xa1e0b389b2821f 0xefc204835d0909)) (q (w 0x1b7c02a81710876 0xa3622c83351786 0x1d6c3d7879f0199 0x208c3ee80cc8527) (w 0xa4c5df82978eca 0x1f0c428879c854f 0xa9e0e982a70eba 0x5d416bc2e51ab1))) (q (q (w 0x2a2c32686b70d2a 0xefc59242e58ca6 0x194c1448d6685eb 0x1cc04782a6861b) (w 0xefc26084dd05ea 0x18da187c339066a 0x14143b843218d5e 0x271420243258f9e)) (q (w 0x4dc02a828d12aa 0x2c19a8339061e 0x63c1ca428d877e 0x208c06683948667) (w 0x332c3b283330fba 0xd1e1df85948667 0x25940e78be90d1d 0x2c1a3807300aa)))) (q (q (q (w 0xefc5458695051a 0x2864227815086af 0x225c06d868f06f2 0x165402a80950f9e) (w 0x2c1ab887f0616 0xccc1df828d0a3e 0x5c43c1865686af 0x2b6c3ad801d0032)) (q (w 0x73c08b80cf17d2 0x236c4b2875d1752 0x1d7c01f8073012a 0x2a2c34a8ccb0eda) (w 0x9d413f8113164a 0x1dc418588dd1532 0x147c66583570ef2 0xcce19983bf051a))) (q (q (w 0xde40a884711791 0x54402b833282a3 0x21643474057851a 0xa341df800b0902) (w 0x1d7412b81ea8667 0xd5e687876883d7 0x130449c852b05ed 0xd5c0bb80db189e)) (q (w 0x2a2c326869503d6 0x1cc02a80950ca6 0xccc0b88b671996 0xcd41a383bf00ae) (w 0x1a3c02a859480af 0x15c63c851d02a2 0x15e14683bf0016 0x1dca0a8c14119d9))))) (q (q (q (q (w 0x54408985050512 0x15c144862882a3 0x7ae49c81410226 0x26e421380a50159) (w 0x5040f581850ed2 0x1f52028c05500a2 0x36c43eb87cf0456 0x7ae0878b8d0672)) (q (w 0x7ac04780950ed1 0x33b20f5c057051a 0x22743b9422b9272 0x8ac14488290f6a) (w 0x1cc04780951356 0x24e402881eb00ae 0x7ae08b86da80af 0x146028805705e9))) (q (q (w 0x313c1b783970801 0xefc005868f077e 0xcd40288137051a 0x24641b78bca80a3) (w 0x3164181815080af 0x224c5bd89750846 0x12ec227871d1376 0x14419c83bf00ae)) (q (w 0x3741878055026e 0x246202bc3bf051a 0xc3c02a80571126 0xee2028c051077e) (w 0x145a02bc455138a 0xff20a8c0f10b36 0xbd404a808f0e3e 0x2540478769030a)))) (q (q (q (w 0x71420e422b85ea 0x10ec48b84a30302 0x19fc4de822b00e6 0x130c17a809500a2) (w 0x26f447d89c7077e 0x2dea0e2c3bf0cfe 0x16c1df857f166a 0xd1a115c1c500aa)) (q (w 0x5d2146c1c500aa 0xbd632680f113f2 0x8ac28d80c710b1 0xbde02881c5028a) (w 0x15f436585870755 0x322440280fd18c6 0x1f642ed8813102a 0x187c4ce80f101d2))) (q (q (w 0x1e8c5bb8804861f 0x193c09b81131912 0x1440e281451516 0x1b1c10a43338456) (w 0x2b3c0eb80fd0a96 0x2b4441488250fba 0x209c25687b2868f 0xc3c19980e7068e)) (q (w 0x193437f81750026 0xbdc3298bc31282 0x44c01f84a707e2 0x514115828d026e) (w 0x17ca187c051038a 0x95448b815706d6 0x28a406382230dc6 0x16ec54c86530d22)))))))) (q (q (q (q (q (q (q (w 0x1f4410581d715a2 0x1f2c3e787cd0f86 0x74a111c51b0f82 0x21640e24255826e) (w 0xd7e13e82b88667 0x209c04381d7068e 0x1a7c1368c4b104a 0xe465e186ff1516)) (q (w 0x1ecc12885ef046d 0x7fc3f88867104e 0x39c076816d068e 0x1bfc19984810722) (w 0x2a2c5e186950c9e 0xc3c0978db105ee 0xfc4115828d0446 0x4dc0898051007e))) (q (q (w 0x7fe0e28141028a 0x88e0e2814104a9 0x18d42e9843b14b5 0x31e42bf850f16f6) (w 0x44c568827b0f9e 0xefc02887c100b6 0x5140a087c300aa 0xc2454c422b838a)) (q (w 0x1e743e1822b18e6 0x5040a281370226 0x25020a0c1c503fe 0x44c4c9865305ea) (w 0xefc0ff8959122e 0x88c02881c500aa 0x15420280570282 0x71402d83bf1336)))) (q (q (q (w 0x261c36d405783fe 0x1d440a88c89100a 0x2c4c689190876 0x10241ae88930226) (w 0x256448b81410446 0x14402a83bf03fe 0x15e0e2814500ae 0x201440d83150db5)) (q (w 0x15c2508c890f46 0x88c0a281370226 0x7fc4ac89170282 0x1440e28055077e) (w 0x1441cf89c080a3 0x71402d8055080a 0x33142c04051877e 0x2ecc02881bb00a2))) (q (q (w 0x21bc0ce887e80ab 0x116425f40579002 0x28440c6879a80b7 0x95c3d041418fae) (w 0x5464648b8a828b 0x106c2cc8b4915f5 0x7fe0c38a8a838b 0x24ac111c2610a19)) (q (w 0x67c318422b87e2 0x218c51f87d6833f 0x63c03d8a3e846f 0x206c19a8863105a) (w 0x28fc41642518fae 0x1e6c0c6833510c6 0x2d4212ac7d70a5a 0xa360f78261843a))))) (q (q (q (q (w 0x1cfc1f78a7b0d4a 0xe840d387bb1272 0x95403985950456 0x16bc41682af10de) (w 0x63419a8c1710c6 0x8ae3eb852d0f36 0x63428389350f35 0x1f5c416808d046e)) (q (w 0x1de41158849066a 0x8ae19c82af04a2 0x1cfc18e82d90c81 0x41c5cd423785aa) (w 0x9560d4803084a3 0x9440e9830d14ce 0x25c04882a685eb 0x15cc443409180e6))) (q (q (w 0xdcc02f8a4d1396 0xbd45c684250b2a 0x2441288339170e 0x25e61586288123) (w 0x22bc6b885e30321 0xba402582ea8323 0x1f4407c8db0854f 0x1a94159894081f3)) (q (w 0x36c32d817085eb 0xc4c0728cb685ef 0x33241de805481cb 0xc3e28c8910861b) (w 0x2332107c20f11a9 0x12ac350431386ca 0xcac27a847e862b 0xd1e16982808667)))) (q (q (q (w 0x3da1b9c2d30bed 0x1f9c1fc40f7823a 0x194c14586d10a8e 0xe5629386408723) (w 0x1b6c101820902ad 0x55e545864f05d6 0x2c121cbc13b037d 0x474362439d8a32)) (q (w 0x1eec30887b4823b 0xe8e248865a873f 0x55a1cdcb030735 0xb3419f82c910da) (w 0xefe28d878a82af 0xdd6485849d06e9 0xf2e4dc8ca70ed1 0x2a405681fb0079))) (q (q (w 0x2a64fb835a807b 0x420fdc2711115 0x1dc2008c6ad031e 0x1da2138cc73031e) (w 0x31021efc3fd0336 0x179430443e38682 0xa6614c830087cf 0xfd663e818f06ed)) (q (w 0x93412c8c9910f5 0x7fe12c81fe87f3 0x2e5a1ffcbf70929 0x10060028cbf06fa) (w 0x343410182b105d1 0xcfc0cc80850c82 0x1a541a082c9058a 0x6666c084be810b)))))) (q (q (q (q (q (w 0xebe06186c9075d 0x852207c1231281 0x15f2208c015002e 0xae2209c04b009a) (w 0x2684430441b84f6 0x110e1838bf8883b 0x32c21b4c51906d1 0xe3222dc74d170a)) (q (w 0xe3650180fd173e 0x107636f82cd0839 0x1bc220dc0f10835 0x35e43884469801e) (w 0x206c5b6882c88ff 0x32d4329448590c6 0x6bc0d6824a891b 0x53e0a782308923))) (q (q (w 0x1e8a118c5470c11 0x197c404449581ea 0x93c0a144a181e2 0x145407e86fa8953) (w 0x12b616a8ba28957 0x9aa25ac99f10d9 0x316c21a86010392 0x10d62cb89090d82)) (q (w 0xcb46ac89c31805 0xcae21a83030656 0xa74020801b129d 0x209c6188927074a) (w 0x34444a585830b4a 0x10dc41183f10b82 0x94c0918765049a 0x1944ae80cd030e)))) (q (q (q (w 0x2a2c3ee8823011a 0x24d449c8bb8886b 0x246c21a882d131e 0x19221ac82b0c3e) (w 0x10d621a84c38252 0x2064445830b132d 0x1b8c26283308993 0x187c329850d0dce)) (q (w 0xdd42f88357086e 0xcc60b38435030a 0x369c496899513a1 0x142c4e788b50b46) (w 0x10d657a849709c6 0x1d9449a8da7191d 0x2344ae80cd1576 0x1b34329864d1046))) (q (q (w 0x17c0b3861f133a 0x194c32686a70662 0x143427889fc899b 0x6141ab81d3086e) (w 0x59c198805f099a 0x10dc0d38cf88663 0x1e32266c76b049a 0x59c40f818d126a)) (q (w 0x61c2668aba89b3 0x216c3f4808d019a 0x1364329864d1516 0x36145a943318662) (w 0x11143e380e9198e 0x204043865b02e2 0x1bac39380db00e6 0x194c30f89f1147e))))) (q (q (q (q (w 0x5f45b544cd8252 0x137e09d8aca82fb 0x2a6413f8275060e 0x2a2c51f864f05de) (w 0x207469588471082 0xcc40b3883d0fc2 0x138e4ee876485df 0x20ac16d80cd0f0a)) (q (w 0x286a276c8230fba 0x2fa41bc8d57014e 0x1652277c4251246 0x13d60398cc70742) (w 0x5c430f8a3f0dce 0x1b4276812909de 0x59c0be851f05de 0x2b845ab88fc85df))) (q (q (w 0xcc404f45079156 0x14ae2968784813f 0x1b8c06685310eca 0x3614266854b8ca6) (w 0x111430f8727109a 0xcc42b3889102e2 0x2b9a2a7c2ef013e 0x109424b84ef004e)) (q (w 0x4a427a8a3e804f 0x1c9c4268d850a96 0x5c4222861f0dce 0x27c2a7851f004e) (w 0x2382013c2ef02ce 0x34440fe8539014e 0x27e21289bf11d2 0x97416c8307146d)))) (q (q (q (w 0x222a0fec111019e 0x213c43f425d909e 0x2db403982f685df 0x1aa432688d91146) (w 0xbde09488190992 0x126424f897516c9 0x297461a44c98f36 0x13dc21a44ef82f6)) (q (w 0x4ec34d44f5804e 0x152e15082830a73 0x28fc53f8a9901d2 0xabc27a817113e2) (w 0x59c695881d0fc2 0xcc401383691082 0x2b121b4c3311a36 0xb6c29544f58abe))) (q (q (w 0x1f7441180cd0eca 0x3644543452b9056 0x156629583688a9f 0x153a21aca8f0869) (w 0x108648f85190842 0x17044ca82671449 0x13d453685a3116a 0xc1c16c834c84cf)) (q (w 0x29fc54c857d0542 0x13d63d987b90416 0x13d4184803714f5 0x1cc04084050742) (w 0x3a40778129147e 0xd740b881291226 0x10d4210844104ce 0xde01383690ab2))))))) (q (q (q (w 0xc0c473820b0649 0x22d4126835b09e6 0x5ec512872f1296 0x99c1b880370666) (w 0x156421a81290882 0x9c1b4842102ce 0xcea01bc369084a 0xde01b826782ce)) (q (w 0xcc440e884f1091 0xda62958325806e 0x2a62210c84f0ef1 0x200453f83ef0a96) (w 0x10141d0884f0252 0x1cc65c84210852 0xbbc29482af0002 0xdc192831106d2))) (w 0xc267004e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,72846304009430441044213791),(1,1805962143481282566),(3,6752228993240006811762),(4,98967590600839),(6,98967590600871),(7,131956093378672),(8,5829828732011913723937),(15,130868802688602808906743815),(16,86871687438366),(17,71947690556316422744263195372386787346),(18,16107331696),(20,1058472920454586482),(22,8523328107792261324935),(23,370271081194294296269087961412092477669382),(24,932333094064758919),(25,6862891436128807936022),(26,6752269527285920596103),(29,139102651023520),(30,515043508537341656271311437958),(32,32342455257716895141478406),(40,14698537099),(42,8670960626971927199878),(43,343043508290350041451459899711208093335570),(44,120960507445393),(45,990912328974418034),(47,129208120197234),(48,12214755382),(49,129207784546474),(50,43432857034778),(51,8892389116448727548018),(52,1139528917520367730),(54,139104395845792),(55,103366958025214777568649291),(56,1288077327485624345),(59,963203790936997240536834424849),(60,12322888955985366491143),(63,1080990368232030240),(66,8783060814951904854053788800262162),(69,8855491060922825105507),(72,581894387238306826185109028924),(75,1080966175754780784),(76,594280739692173385789124304976),(77,7383693401798483610300884095459404),(79,626470506330044360476081791091),(81,8671010164365583343730),(82,113811332997265),(84,968390482211733654),(85,14429650968),(97,1787947744971800582),(98,69521315270104604231188594),(99,8338914727845095194738),(100,7637672708778065272974),(102,450378656582459409),(103,1823976541990764550),(105,76170370343981555338436634),(107,9664126992),(110,990912328907702387),(114,114859537981668596111482906),(122,12215099446),(123,212942008510136900825406062598),(124,131951999451169),(126,1841990940500246534),(127,287),(129,1837523629186318408),(132,139102919172211),(134,990912328974868594),(135,932345738648887327),(136,1751918947952836614),(141,2170465433432160301288859185176594),(142,1472695771055865862),(149,222846737750257574251306500102),(150,14942272545964605792262),(151,12214255649),(152,31133529438102815655477258),(153,7626495532557135621407211329585186),(154,50180385232885341968700090921890496518),(156,120409073909917),(157,1823976542863245327),(158,14351814606019314769930),(159,16107044919),(160,1135019266887614497),(161,8782565638935489725668479102959648),(162,166031557738513),(163,66499000662538279307149450),(164,981886983952629915),(165,14228791503),(166,1360184401426079758),(167,7708172341678216737237175869120541),(168,517972787999858726),(169,16980033681),(170,1035907085977788447),(171,265742616799428614),(172,10268844173),(175,14351832620417824284678),(177,10551947481160811274251),(178,702627518674624539),(184,14362820694),(185,1288047087694594070),(186,1288047087694594062),(187,1288047087694561294),(188,1288046537603203086),(189,1139543211641249949),(190,139104396075123),(191,563012079787958289),(192,963870386419859479),(193,34456525915544701768908806),(195,130869909538289826031460366),(196,309521583996802982460778831906),(200,7627032830268672713277070407032911),(201,85771571626017),(202,139098690879521),(204,12618563858742213533718),(205,13892821145),(206,145657469609199642671983077534381105168402),(207,132505849290905),(208,1288047087694594065),(218,91819019944070),(219,1058472920454709362),(220,98416089710726),(221,124804368777350),(222,111234457600773039487164461),(223,14905419600110310195234),(224,8855419042361449373723),(225,95117554827398),(226,1085496716705767610),(230,136122750940485778154724214206602305159174),(233,10604478497),(237,247611886318976968973818789919),(238,10847144912192706764806),(239,14765203601),(240,8892398125847945208020),(242,86446092236734625036361754),(243,15053052125886106181711),(245,270248416054075421),(246,15975330746489054158865),(250,86446682532540587306115098),(251,143617366974359995321851920390),(252,1058466322915647630),(253,9298212957725054083127),(254,53171574250564517535711672885842100230),(255,4169414539314941124622),(263,2515303549404408924402198767779874),(264,10994736881380184383498),(266,517972787932479526),(267,9335137998015013806219),(268,76171182131347190535807111),(273,114363102134414),(277,9298244500518859669618),(278,63145794036039231774377761822608850978),(280,206723823378548),(281,1085481323207401670),(282,72846451538355836916424842),(283,117270416733627991049125920),(284,8634062631926278717554),(285,138554573168781),(296,968387731620216967),(298,113809722318983),(301,508963386432938001),(302,9297699495136637222943),(304,282280554095035138888916336658),(307,12483739679),(308,17594266599438),(310,4243016879569862082582),(312,70730683554865774146175009),(315,1860004240370647054),(316,11437373171306787553299),(320,11289668611578937106450),(321,11289920813158069854226),(322,981886983817388059),(323,7600896313663080882198),(324,7583793184),(325,62129386946608),(326,34458075451054094102650898),(327,132505178193935),(328,100617327632498),(329,702640708854734876),(330,837769598330101906),(331,837748699420688415),(332,465521978768795551508016021619),(333,8043748803866770071667),(339,1414163272303001611),(340,391843406298734606),(341,139102986346675),(342,515045622238861879591110434838),(350,76472232863985052112347160),(355,1058472916629209118),(359,9298244509316563935374),(363,96725207668329622987300878),(366,4427461800660425834520),(370,265738768441663502),(371,7505387856700126030729720984199195),(376,413),(378,2213875031461878554650),(379,343043011513603617277974169946738070388767),(380,6973675491067398676618),(383,10603651102),(390,1058466873409667279),(391,71032915243979706371031154),(392,1085496718316396658),(393,463918595677175822),(394,3357699275819103510550),(400,226506979115040),(403,1058472919313989746),(405,6490997543674864579996104273059872),(407,9335151500564874297500),(408,8892371094901176786975),(409,1139543210299138205),(417,846777282889565315709932871698),(418,8892389115898703249613),(419,11289668611578869784594),(420,1103502869347434648),(421,8671010166567828144242),(422,29922832695026112912244742),(425,86321931624589),(426,69520835506141546326319119),(427,1085454381278830623),(431,11437499269896189689875),(432,62569475050789542951002254),(438,12027664488512367419398),(441,13724936103172250435609),(442,1761313),(443,12215107614),(445,968388282986668167),(447,1139542657388642320),(448,936862535235256395),(449,4612167953620597448730),(450,129207046365387),(454,2194618929131117547133707317349356692469336431889643290630),(455,1017933926738837618),(456,69821590910728050070388750),(458,14315200350945269841954),(459,247603725516224686324409581583),(460,120407261946010),(461,71032472544650382047158386),(462,8671014676762847412338),(463,1135039057962623004),(465,1040449725315358862),(468,37783175096029308653264927),(469,12175256455500821782538),(470,12175328513094859710474),(471,262470491963684835303855570950),(474,1657439569421631536),(476,1053963273782313099),(477,927820696128839695),(479,9298212981920484704370),(482,995415378242396298),(485,120407127719969),(489,4612167953621134778447),(492,86440373038946707107471389),(493,13893025949),(495,113810057855009),(496,8855495628300033245298),(497,13577348635934797389857),(499,1693422187489157224),(500,277331515939561726011110653986),(501,711654508266266652),(502,12322888959833724805134),(503,409868250168680467),(505,856757880895007686586643243027),(506,100066162507809),(507,8892389116448727556303),(508,8634121175418805239857),(509,1504245711217672206),(510,86871620321313),(511,968387732626915470),(512,70730683825116388485349511),(513,968388832742522994),(518,8523328107241766830103),(519,409845160357314579),(520,517972787932028935),(521,58830448975883),(524,129207046365382),(525,93695994163116321102151711),(526,15533140358009966747670),(529,116562259992721),(533,8523382168583600005267),(534,14228791441),(535,4036603679599397980529884507149926254457978914),(536,927841589400092687),(537,1058466873409249419),(540,132506923491535),(543,517967839459205205),(545,50180425894266592825286160888082284578),(549,916177787583101432530488442964),(550,12470512451469814947858),(552,1139539362612633714),(553,968387733029568659),(554,120410819158130),(556,120410953375858),(557,69520835398051855727861782),(558,118211661160562),(559,120410684416114),(560,1080966175620202557),(561,8338910223695174844530),(562,963886882650996851),(563,157783609909262),(564,1080984316354281584),(566,921139219441970303187357696050),(569,995413179554685074),(572,131955220398129),(573,9335156004166716096627),(575,69519949954315977711378519),(577,57181517660198),(578,5801393134317497750423480742182943),(579,188022327492630),(580,188022327394326),(581,1540278906820018198),(582,63228026216518),(583,139104395944096),(584,20267163662),(585,4685796232327918672635962653196402),(586,12214255644),(591,14430077081),(592,7600896327960423030807),(596,8782565638935489725668479438503968),(597,34458297014635613919461382),(598,1747463182584520738),(599,40047740028864455738314098913498964083),(600,1558296054712582170),(601,1558295504352788506),(602,3080293),(606,4126125166683064173642484422404038145540980770),(609,409871000759697439),(612,623994626251401542333050617880),(613,563013732679770189),(614,38385657297625856868470182875286994975),(617,981870488727281691),(620,1085487363003785247),(623,299611714571211952998131580943),(625,1139512970574250000),(628,1139542662825287794),(629,11878760480),(630,1139512964198694943),(631,76473450443706896271777906),(635,995415378846400626),(636,4612231017210795745367),(637,936857584748593167),(638,299615645461887276137289482254),(639,1693419988130259017),(640,129207314866379),(641,139103993290967),(642,270233571908861969),(643,76473450479741743759220851),(644,1085489019654225950),(649,194620672491619),(650,194621209395299),(651,10551929453568162258970),(652,129208120270962),(653,15705358563),(654,15436898419),(655,15705333875),(662,132505043935377),(664,1540278906819698713),(666,13208337187767973437495),(668,1382623779380936719),(670,70730241089731879131857010),(672,1080990919329906854),(673,8634112156672665083962),(681,50033080918045),(682,139102919475354),(683,10670751777),(685,891425031574052344718489354278),(688,9335137998013537263730),(689,76171219020333936612565192),(690,2810220605470248930136399427682732238708031602),(692,940939013525403961419945697309),(698,4575283464424284102690),(700,132505044123808),(702,58830449360938),(710,12765556771658379026443),(712,277331515939561726010775109666),(713,2515288693821595278891962281033762),(714,132505044336782),(719,918821195066122256),(720,119856968966234),(723,76170812840636257952587798),(725,9298244509318241714380),(726,9298217486067720142962),(729,9335110974218226589810),(730,1657386792527921200),(731,1657386792527724592),(732,1657386792259289136),(733,32438948806682),(739,1139543212648259699),(744,63779392602162),(746,134705409843314),(747,8634067138824910782578),(748,134155586912370),(749,8634112154473641828406),(750,134154512908402),(752,124258908258418),(755,4694475664285441633123424192337446827991564322),(757,34155991682703462462791694),(758,13651153627726985224245),(760,14362001441),(762,113652751979878864227467348),(764,139104664330354),(765,139104664068210),(766,14832853207),(769,76473413581726354863652979),(770,1139539913844940914),(772,206716307144808),(776,702630269064978460),(777,12215132319),(778,1711436585663037500),(780,11585118278274758623263),(781,9298240006262598221958),(783,416),(789,10551947481162623213590),(790,4169428079254035685393),(795,175929444237344),(797,1035952723563569266),(800,14315123789751604543522),(803,15089887040847405711394),(804,3449143),(805,1761462),(806,3514655),(807,3547451),(809,428),(810,3318025),(812,3481873),(813,1040449725315334286),(814,1040455773166624950),(816,1549697656571709014030),(819,1058466873409265803),(821,1288077324264357913),(823,1612415116274950179),(824,3547423),(825,10662668463157113323554),(826,16107618416),(827,14794739135668052885538),(828,3187043),(829,2069053383902744706177133699153926),(830,3186987),(832,544997682620997665),(833,1053957225595887754),(835,3285347),(838,270242368740130830),(840,56628540162062),(841,15704965226),(842,3547439),(843,3186995),(846,124829265653053476420935767),(847,3547447),(849,3383611),(850,32989308665882),(853,14020088512500852293692),(856,138550679928953),(857,3088705),(858,16912449591),(859,3547457),(860,4612203994514123972650),(861,2028471242300489109506482273075206),(863,131953609637920),(864,1139543212648005808),(872,3514703),(877,32989308600346),(878,1360149216785522730),(880,563013732679901244),(881,3514711),(882,711654513299431454),(883,3416411),(884,34760011924705550136696863),(885,3514715),(887,1139543212648317130),(888,1080944184179867760),(889,1058466323049701515),(890,9298240006267967348906),(891,80273610948728),(894,120410483171473),(895,3449191),(896,3481959),(897,10994750418568285085706),(898,1053922586415644778),(901,120410953343179),(902,63779392733266),(903,3481963),(904,63228026216470),(906,8486430115494854262826),(908,72846488553444473883279498),(912,1062974317032202355),(914,1080977169931173903),(915,3416435),(916,3449203),(921,47833453879327),(923,321),(926,842271545871089778),(927,4026925088),(929,1441220604195110944),(930,1657393389933256784),(933,119858982232154),(934,927828394858102817),(935,986406529451376754),(937,1017933926604423282),(938,517970588104056911),(939,98968060395688),(944,3948067152569081397327),(954,1139543212312625357),(960,12765561280206010277919),(963,819698566112215071),(965,1135031365140103282),(971,139104060350578),(979,9298217486069867888754),(981,120960171901081),(987,1139534964968824946),(991,4612231017761558331496),(995,517964540790104090),(1005,819735405792378934),(1007,837749804301860922),(1009,8633787858466026315806),(1010,12215091228),(1013,113259899199566),(1015,424),(1020,124259109585010),(1023,579422437386274564424498511987),(1025,1134987379708313724),(1027,747791954910496507633370128401),(1029,68723436552224),(1035,777500097263769101223275757627),(1039,981871590655082529),(1048,539769060099315557196938428422),(1050,109407246106646),(1058,986399381619105906),(1061,8043744286519219970071),(1062,1666451723256750181),(1063,562999985160060959),(1066,13577348635934797389885),(1067,927827290380050463),(1077,1058466323318284403),(1082,139100838690973),(1088,139104060407923),(1094,901317066687058524539715936288),(1095,196819561537571),(1098,1612416773058781282),(1099,32987429388305),(1100,1360149212691685393),(1101,3383583),(1102,2176931990524217401358),(1103,68722698223645),(1104,990912325082046578),(1105,10551947470165694996502),(1106,1058459725644046478),(1107,2941215),(1108,3449209),(1110,85772107784223),(1111,1693419988130340967),(1112,8486484160886587252763),(1115,8523413693780991590568),(1117,72544035498893657992978474),(1118,66528239034471),(1119,594245071879327059109264850984),(1120,1540278906819895327),(1122,1080990919330169030),(1125,544997684231667760),(1127,1360143716006101034),(1128,5111761502068101214180215605035022),(1129,13208332681419566997559),(1130,517973337956999210),(1133,1360145915297792014),(1134,58827899101234),(1135,8671010163818982113394),(1136,113812742217870),(1137,282280554095039643588122443794),(1138,1771076599854733148174),(1139,2213875027614258954266),(1140,1139543212648366288),(1141,120960977207450),(1143,3948013107173992423450),(1145,3416379),(1148,911200040096166688525549699102),(1149,121510733422799),(1151,139102113759385),(1152,16980353224),(1154,3481903),(1155,270242368471695374),(1159,1139540460714754163),(1162,56628540211214),(1163,14362787926),(1164,139103053766856),(1169,127008023109774),(1175,8892371088853662244999),(1176,1049459124130234482),(1177,986406526230118514),(1178,16174522521),(1180,138550948626493),(1181,138548666663033),(1182,13208413754460270542886),(1183,927828394321231905),(1184,17594266632214),(1186,1771058585456223633422),(1187,940945655644524570919362330672),(1188,1085497268004847784),(1192,1139531112986648691),(1194,66499000698567076326113426),(1195,1139534962821079154),(1197,1035947773277192231),(1198,43432857034774),(1201,1134993975368638494),(1202,1360145915297710094),(1204,15704342583),(1206,13651153631026661179442),(1207,132506722140336),(1208,1245239),(1209,128655343681579),(1210,132505379938511),(1211,1612345298024710199),(1212,1139531116342476954),(1213,129207784136843),(1214,1058466322848465038),(1215,139102113751193),(1216,986405980031524979),(1217,1139543212648317098),(1218,102264782921786),(1220,1139544862318485724),(1221,14630469687),(1222,1139531116342493384),(1223,12483493946),(1225,8523382166934332252302),(1228,1630362445917274171),(1230,3416427),(1233,4243233078744013463607),(1235,9298086821201158496334),(1236,1058466323049865370),(1237,16107307057),(1238,129207314866290),(1240,1040445326866129038),(1242,1017933924591100018),(1243,10551893412126692425745),(1244,86871888822305),(1246,14832853192),(1247,9335137998015013798003),(1248,129207314800844),(1252,120410617782426),(1253,1085497268005109960),(1254,104576695564619044209549341),(1255,1761484),(1257,968389382498607239),(1261,1010267275345448851108805279782),(1262,16979796113),(1263,233649442471950),(1264,13577871057889954422845),(1265,16174973137),(1266,70730204191756627444236440),(1267,14765596832),(1268,139104060407869),(1271,102266796187706),(1272,409860003831472150),(1273,1058466322915647686),(1274,1035927979517337616),(1275,118211594494102),(1276,819734300642762767),(1277,10551929440923711389721),(1279,50583642456090),(1280,1139543211574403187),(1282,1491096),(1283,8634067138824709456076),(1284,13356005721448725102666),(1285,8080642278820318175346),(1287,990912328974811250),(1288,1671321),(1289,132505110650929),(1291,10551803340134145040406),(1292,1040449725517127830),(1294,262466865186225991416331452422),(1296,1135020363647705166),(1299,3210048751038095417370),(1300,3221569574),(1301,1085494518957400233),(1302,12618090908207934595091),(1303,3357573164031870754841),(1304,1441251945980854304),(1305,563016481593065532),(1306,1058473471284396146),(1308,5940563244597837381766),(1309,114363102478471),(1310,34156139261164601313984526),(1311,409860003831472142),(1312,8670960626971792859293),(1313,13208413754460270772294),(1314,9335038907277064642675),(1315,8560329705974331457736),(1316,1040455772629557383),(1317,8671005660219488985293),(1319,139103992750195),(1320,1139531116543623282),(1322,7464223873909382567507512227364898),(1324,886401642377635721902182555727),(1325,1058466323251216591),(1326,1139531664151781490),(1327,1414162721943052317),(1332,1657386792527716369),(1333,14905446625006609326090),(1335,1080990366620844071),(1336,9335151511563212128460),(1341,50031738830877),(1342,13758603409),(1343,58827831918618),(1344,7870515857365382719099762496520224),(1345,463914196288331787),(1346,10551929453568162258958),(1347,1139543212648104124),(1348,1040449725516931207),(1349,432),(1350,9298240006267967611082),(1352,9298240006267967471818),(1356,58827899101210),(1357,120960977616923),(1359,1058472916428152946),(1360,1657391190910009447),(1363,104576031409769848825667615),(1364,8486430102296889712670),(1365,1080950781652107297),(1369,16980476117),(1370,8080637760927039635571),(1371,1085494518957662409),(1372,132506990485703),(1373,86446239720617418101612558),(1376,202317723697232),(1379,108203325485551235583762470),(1380,76473450488742895968469198),(1382,1085496717980950733),(1385,85214298890254),(1387,68727060520992),(1388,1058470172011749515),(1389,127008761258150),(1392,139104396075209),(1394,1139510771550961680),(1401,12765628834750780792858),(1402,132505916858528),(1403,1135039612953878729),(1410,1044962122311057576),(1412,1085496717980852429),(1417,1540294300586926150),(1418,1139539913106481325),(1419,708167596529302829302429630496),(1421,129758144053347),(1422,1139543212648366292),(1424,103371644061172647355605014),(1425,130306826453197),(1428,544756488992145071750031548561),(1429,13097638680886774136866),(1430,98967590625448),(1432,1044962122311327951),(1433,1035945575999725770),(1438,1058470170803519626),(1439,9335137998014544224463),(1440,15089945614031377539106),(1446,1040445877025063113),(1447,1139539912234213546),(1452,131956899332294),(1453,1441220604194979857),(1454,1058460275534078091),(1456,9298244509318241714379),(1458,1058460275534569670),(1460,32438814507037),(1461,139104396075212),(1462,86441553801713007995387935),(1465,963884682889658520),(1470,9335151511563212128465),(1472,1080950781651591198),(1473,936862535436583047),(1474,56630687948822),(1478,1058466322848104590),(1479,1085466478256726161),(1480,1139541005906608234),(1488,9298194954321929101383),(1489,1747451634491203618),(1490,1135033558256984169),(1492,1819509228529131554),(1497,120960977551507),(1498,120960171901073),(1499,10537345169),(1505,420),(1506,1062978719843827884),(1507,166037463367694),(1510,69823140860635135085887632),(1512,98416425255046),(1516,12618036865013211848726),(1517,85769960300575),(1519,1040455772025569414),(1521,157232243326993),(1523,127007486189734),(1524,1040455773166624934),(1525,8523413693780991590534),(1526,1085481323139948679),(1527,10551803340134145040398),(1529,11031603344631304355874),(1532,6125540270295956658547411164413986),(1534,127008760782983),(1535,9298240006267967209642),(1536,132505379897520),(1537,98967590600824),(1542,113808983597131),(1544,76170370348470869838495889),(1545,8523413693231168536710),(1547,9298140900131283918875),(1548,1049465171377447046),(1551,113260302041103),(1552,2914801757321091604502),(1554,10551947454772330766350),(1558,1085496717980688557),(1559,981871589849776161),(1561,14832820381),(1565,1139539913509134509),(1567,50180425894264476946820392258879422498),(1568,13577348635934797389872),(1579,1085494518957547689),(1581,1139544862318485692),(1586,819723859510845494),(1587,103371201177208933120139334),(1589,12482723895),(1593,1040418382992457758),(1597,810742502202212376),(1598,12214992912),(1600,927827290380279867),(1604,1053944579600334891),(1606,86871620132894),(1607,7896044219949998620695),(1611,126456051990567),(1612,1085495067438088337),(1617,139102180860061),(1618,1085453831522942992),(1619,14698094737),(1621,1139543212648145065),(1623,72543223797119520225738892),(1624,1035914785915191329),(1625,134704537338008),(1628,3948013091777675517969),(1629,91284894117785883143143462),(1631,1040445877024596103),(1635,12765664862997775466522),(1636,1058466322915647623),(1639,1053908291220725859),(1643,1085496717511073962),(1644,1058466322848489614),(1645,139102180843673),(1646,1035948325181448397),(1648,8043618185727237677083),(1650,1504245711217672223),(1653,138554572242993),(1658,1080950781652107279),(1660,132505111232672),(1661,132502963617937),(1662,767614100285683726121861111835),(1663,708177871660773688811612012558),(1665,4125806661722910743014263376384913609589063714),(1670,117276946786431952537042978),(1673,8855491110951476633678),(1674,132505916407953),(1677,13825917006),(1678,132505916383377),(1682,188030649032774),(1684,1540347077950365775),(1685,8043708259925788049435),(1686,13208386729564038815799),(1690,1085497268072161425),(1691,13429788193594314154028),(1693,1080992565912535083),(1694,927843788423381007),(1695,1080977169930895409),(1697,684613119896707095),(1698,8855473096552094556231),(1699,981886981401468955),(1702,9335137998015013798060),(1703,1022435325195247754),(1705,1080990919330291919),(1706,1135035761441079339),(1708,175925887369248),(1709,12483739706),(1713,139102919458976),(1716,1080977170870697999),(1719,708167595791297950662873317407),(1720,1540287703248683087),(1721,166033839439910),(1723,131953677172766),(1726,1139531116342124698),(1727,1139532216457429020),(1728,188030649032726),(1729,92487031332919954129707026),(1730,203417369329699),(1731,9335137995265295384776),(1733,72846414743955678869184710),(1736,9335137998015013822650),(1737,2312442299146564760276648040136722),(1738,71032730817082908377956486),(1745,10604445726),(1747,14429692049),(1754,132506923630807),(1755,139096274173968),(1757,85772108505116),(1759,196819494387753),(1763,86871620124705),(1768,708174246064032567532456902743),(1770,72846414743955679137620166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2592013c09f00d9 0x151420381cf00e6 0xb6c296878c806f 0x216c3f480cd0ed6) (w 0xcc4000883b10c2 0x1d0c35986088003 0x17042de824d0a8e 0x22a4304409f8bca)) (q (w 0x185429f87470a8e 0xbbe2f285830ae6 0x22a43a18a130c11 0x18543a487470d6e) (w 0x1794185809f0b06 0x1d3449a8856813f 0x614036432582ce 0xda60008331064a))) (q (q (w 0x8ca210c9350f09 0xc2c1b88d3505de 0x371c3cd89e516e6 0x6341b48421126a) (w 0xd5c2148375030a 0xcc4192810f02ce 0x24d44f242338002 0x10a41ba81850622)) (q (w 0x8cc0b38357021e 0x8ce1988001064a 0x14343c284c50dd1 0x17c40c2818d0a5a) (w 0xd5c21484d906ea 0x4bc198832502ce 0x2792119c0010466 0x8cc214805f0a5a)))) (q (q (q (w 0xdd41ab8331064a 0x60008167030a 0x21d2119c3ad07dd 0x5bc0ff42ef834e) (w 0x20a4188c06512ba 0xcc641187dd103a 0x369c0f243698002 0x18dc6408c1f13ba)) (q (w 0x2a2c51f864d0d6e 0x212409481670ca6 0xda42618843109e 0x369c1a443698002) (w 0x29a43b581a713ba 0x13c431286230b06 0xc0c185828510c6 0x217c410863700ca))) (q (q (w 0xbc438d8a8b0d6e 0xd2600083691076 0x24e21b4c0cd0ec9 0x263c4ee81a90192) (w 0x18dc14b81ff00e6 0x1f744118a8b0d6e 0xd240008829075b 0x82c0d88bf8886b)) (q (w 0xb54183884d14fe 0x18dc32d8259099a 0x1a54393807301b6 0x187c51f89f10d6e) (w 0xabc1f885291516 0x69c5da44418252 0x25c67a84c389e2 0x213c4428167147e))))) (q (q (q (q (w 0x1ddc17787b8899b 0x18dc03d83030612 0x2a2c51f825d0d6e 0xd2421a84cd0882) (w 0x66c2d0425d8002 0x1adc31b83090f5a 0x110642f88611516 0xd24000843504ba)) (q (w 0x13ce0398a3e84bb 0x13d612e80010ce9 0x9945b483db0f71 0x54c3bb43db9056) (w 0xbde41582f707b6 0xbda1edc3790831 0xd2412e84f513de 0x5c45b6806085ef))) (q (q (w 0x28fc33880731246 0x9741a482f71516 0x10663a5886085ef 0x3e212ec25d05ee) (w 0x97400082f782ce 0x33c1b38b1289eb 0xfcc2c685130df2 0x1b8c37583a909f2)) (q (w 0x2a2c329882d0ce2 0x20ac3b2878513ba 0xd9e22287dd103a 0x144c27c843f09a9) (w 0x44407e86ed0df6 0x163431580ef0753 0x24fc3bb83f3154e 0x1b8c54586710a52)))) (q (q (q (w 0x59c30f87271b0a 0x194c37584b3079e 0xdd42f887c7088a 0x2edc6e343f38252) (w 0xea226ac16717b6 0x3a412388db009e 0x964388816d01de 0x36141e783f309aa)) (q (w 0x1a5437587270966 0x2a2c329861f0f8e 0xd9c09484450316 0x17c40c7818d09ea) (w 0xd9e294825d06ea 0xea66178bb70f19 0x59c1b383f3903e 0x28721b3c25d031a))) (q (q (w 0x3a446d8247009e 0x964388816d01de 0x1a5437584b3079e 0x111454586530f8e) (w 0x1bc2027c3750be2 0x32401683cf811e 0x61455580250f2a 0x2c401c88c4805b)) (q (w 0x1234287835306ba 0x2774052882d09f2 0x20ac3b28785084e 0x43c1ba85f1030a) (w 0x1c9c6c2804e814b 0x17c422283f10c3e 0xb4052812906ea 0x6341b38167021e)))))) (q (q (q (q (q (w 0x13e000825d031e 0x2963b28bb70f09 0xfac052812904d9 0x59c027812f01e2) (w 0x6340c5818f0be2 0xd9c1f8825d06ea 0x59c12e818d07e6 0x3c44918170809f)) (q (w 0x2c651f89f100e6 0x1dda12ec9dd0ecd 0x222c3dc82ef1972 0x9b6181830b0612) (w 0x1abc351897305d9 0x4a443e826d0c6e 0xd4e266882884db 0xd9e0008349075a))) (q (q (w 0x238c53f87f1072d 0x148c29285b4872f 0x5c40748397075b 0xc1c039871b1246) (w 0xbc44f882d505b2 0x9b4144825905ca 0x17c1a983670252 0xd24157804f0002)) (q (w 0xd4e1058bf884db 0x413684411041 0x13c02f426d8692 0x2c6058881886cf) (w 0x6721f5c4f31245 0x1e8c4f8830901d2 0x203c3ec80f51026 0x4a416682d505b2)))) (q (q (q (w 0x10d405883eb02e2 0x1064136834906ce 0x2940e940b184da 0x2c40c6818f02ce) (w 0x371c5db877684db 0x9c45db87928693 0x9c60c6816703a6 0x24fc18589dd1091)) (q (w 0x9c44778a990e9a 0x17c4136812900be 0x2c4027816706ea 0x6340b381d30752) (w 0x13c402c426d8162 0x66c3c2427189d2 0xfce0cd83fc87d7 0x1c121efc16707bd))) (q (q (w 0x1e4c064808f000e 0xf402983c8800f 0x3241b0840506e2 0x1c46d807311c2) (w 0x32fc12c8a8b0d2a 0xb41f583df084e 0x74c0c2800106ce 0x2c40c6804f02ce)) (q (w 0x59c1f9403d84da 0x23e16681fa80a7 0x74c0c2805304e2 0xd9c17b812f02ce) (w 0x13c058826d007a 0x307c5f740018002 0xf6545867102ce 0x5d4027c23f0db5))))) (q (q (q (q (w 0x57c256880a80a7 0x21c41e87e11092 0x13c40540b1811a 0x202c358404f8616) (w 0x9b6067868a83f7 0x1ff4138c0cd0eed 0x2240e6436190da 0x9a412f82630106)) (q (w 0x1ff440c888303b6 0x57c256408990da 0x257403282e501de 0x25ec4984367811a) (w 0xe3c15f8bd1146a 0xafe28c81b70052 0xef42cb8b3f0e31 0x246418643df80a2))) (q (q (w 0x1c8411a43f3967e 0x7844f18acd19ae 0x36d424b89cf0982 0x23413b41e18bfa) (w 0x44c18586370d5e 0x17f428184c11116 0x20ac28081e11106 0x20b20f0c001108e)) (q (w 0x137426d89391466 0xa2404b4235898a 0x106616d80aa84ef 0x7860f08435893a) (w 0xd844ae8ca71a85 0x25ba220c171108e 0x136c2ae893909d6 0x125e4de84d709ba)))) (q (q (q (w 0x323c3b281a911d5 0x1944ae80cd0226 0x12b63ee882302ce 0x784220881d046a) (w 0x11c460042358002 0xb94089824d097e 0x1faa266c08d00ca 0x95c44e87a9126a)) (q (w 0x59c14784370ece 0x171c04f884889ab 0x8d424b84cd09aa 0x40f0886b0882) (w 0x1ed40078ab48883 0xb94089811704b2 0x11040f0808d00ca 0x21220f0c2350002))) (q (q (w 0x1d9c1818c8105de 0x210c066828915ae 0x8d40f0883d0fc2 0x27743ad41e18882) (w 0x78415f8066846b 0x11cc3d342ef8002 0x110628c84d7151a 0x15042b281c71789)) (q (w 0xedc0f1832715b6 0x26d415f8b3d0c36 0x110456c83278a32 0xafc4da82ef0c0a) (w 0xafe0f085190002 0x1d4c22a8a9f061d 0x31c03342ef8a32 0x45c4a040678a32))))))) (q (q (q (q (q (q (w 0xc3e04482cd0f46 0xc3c239c2cd01e9 0x12840338d5b0112 0xafc28c80c702e2) (w 0xafc68d800103c2 0x26f447d8b4c80cf 0xf6c4c089c08113 0xdf421283e103c3)) (q (w 0x2241868055083e 0x19e0008067077a 0x22628c85b3064d 0x6140b38d1506ad) (w 0x160c12c8a3c857f 0x220420583a1011a 0x358c07c874d01ba 0xafc1ba818512a2))) (q (q (w 0x19c0b383cb09ba 0x63c2cf430d8002 0x19c1ba886b02ce 0x77c3c2430f8002) (w 0x9d4099432789ba 0x17942e7843f07b7 0x2f0c39482f10e6a 0x80412c824687c3)) (q (w 0xf84287857b011a 0x1d0434a86150b06 0x179451982f11516 0x1e6c3ca877f0616) (w 0xafc0c685f11b8e 0x59c00083cb09ba 0x77a1f0c06706ea 0xf843a6441f89ba)))) (q (q (q (w 0xc341878327083e 0x19c0b383cb031a 0xc3600081e10002 0x10cc15f808907e9) (w 0x59c03383cb09ba 0xbbc02c830d0002 0xafc21981850112 0x59c03383cb09ba)) (q (w 0x1c3202cc30d0002 0xfc1a68111072a 0x78c0da8253049e 0x3bc161873f1b0a) (w 0xc0c39480db01d2 0x2f0c143829d0556 0x11d40b8832f0c46 0x10ec000844f08ae))) (q (q (w 0x1ffc55b835a807f 0x45008a07007e 0x304a01fc0590a3e 0xd6c0068009089e) (w 0x5ec50384af0666 0x2a62006c51f1402 0x15bc089858313d2 0x2ecc22b83a112f2)) (q (w 0xdc1b8891906b6 0x25cc0f687770852 0x20ac3fe886d148a 0x10ac545869510fa) (w 0x14428f8a490dee 0x9d41a182dc806f 0x202c0f788dd049e 0x267401b888b0616))))) (q (q (q (q (w 0x5c4329861f0dc6 0x292437b80b30856 0x4028851f055e 0xde02c887d1056) (w 0x19e598855f116d 0x734183820705d1 0x2a1409280150592 0x19c0b8841b0a2e)) (q (w 0x9ec32686490c9e 0x20643298bc31516 0x1ff4415887d006e 0x5602c851f10da) (w 0x4ec09a868503b9 0x10ac0da4037810e 0x19e524805117d2 0xde17280370e7d))) (q (q (w 0xb5401b867b0235 0x110a044c20b05b2 0x21b43fe882b12e6 0x353c50c417b8546) (w 0x776028845900ce 0x1444da8a490ded 0x45c18482f483c7 0xee40dd878a850f)) (q (w 0xe3a155c5d71142 0x22841dc81b90376 0xfe216ec45909ce 0x3ec01b82c30a76) (w 0x1c1405989b50522 0x1e4c0668771197e 0xabc02885290fe2 0x29fa01bca8b0d2a)))) (q (q (q (w 0x2240d8849102de 0xb6c16c82d5006e 0x2a2c34a82af0a52 0x1fd201bc0ef01d2) (w 0x205a07dc1ad1ae6 0x37c4ae430d88aa 0xb4c4058ba9019e 0x24d400687991116)) (q (w 0x49409087b909ba 0x20ac4238065022e 0x147c515886d0ffa 0x136c006803e81bf) (w 0x16428f8a2b0002 0x24d408b87ba801b 0x2884416879b00ca 0x1cd430482db0bca))) (q (q (w 0x10d4523854705e2 0x147c06f800d15ee 0x220a006c00100b2 0x21b43fe88470622) (w 0x307c0ef8788807f 0x37e0b3817712ba 0xb5c248815f1745 0x77c0f242d382ea)) (q (w 0xb4c60f816f011a 0x12d416a80df01de 0x136c21a817105b6 0xbc439a86af02ce) (w 0x2a2c34a86530c9a 0x40068331007e 0x5dc058894083bf 0x2122058c6530c9a)))))) (q (q (q (q (q (w 0x59c6b4808d15ae 0x22400c8964861f 0x48412c886910f6 0xc3c0ba82d70922) (w 0xfc19881df0162 0x1abc3268695001a 0x14a417886531516 0xb0a006c059055e)) (q (w 0xbe408280198a7a 0x2c8c16e862512aa 0x16c5038a890772 0x62044c4db08b2) (w 0x1e2c4aa8d4f0522 0x17f42eb83b90556 0x1e6200cc4591512 0xd8403880b193ba))) (q (q (w 0x12b440e4071908e 0xb4c6538c1e83bf 0xb5407781df057a 0x12d403882db01be) (w 0x1abc39a864d0d2a 0x59c17886531516 0x278c2d7817109b6 0x136c2eb81670112)) (q (w 0x1c6000800d00b2 0x9644d589dd0f29 0xaf64ee81e48557 0xb9460f816f011a) (w 0x193416d80df0556 0x59c329803f0662 0x224038800109b6 0x59c000800d00b2)))) (q (q (q (w 0x329c01e829280e3 0x26f40ef84a5126a 0x59c00c8af70472 0x34ec18581428033) (w 0x964675824f10d2 0x64198830f05ca 0xabc02c80711516 0x358a006c001001a)) (q (w 0x136c247847b16fa 0xafc57b89bc8033 0x37409b8682807b 0xe7c26e850d0732) (w 0x61400c83750316 0x1640008019007a 0x22038c00d030a 0x1894196815b006a))) (q (q (w 0x129409b83e50022 0x29741cc842d06b6 0xdd40c28d6313ce 0x260e984dd1142) (w 0x102c2168c1f11a1 0x61407c850d04b2 0x175c00482bf031e 0x3403881d309ba)) (q (w 0x2602c81670002 0x267416d89990f25 0x284430f801509da 0x19c06e83a1148a) (w 0x22042c180590a3e 0x3600084db0012 0xc0c31281090b51 0x3423484db0512))))) (q (q (q (q (w 0x40288067148a 0x2402c851f1492 0x151c1f3893a801b 0x4639a85ab1422) (w 0xec42528a390b29 0x5201ac05106b2 0x143401a82f10022 0x2bdc03389bd084a)) (q (w 0x16428f8a49001a 0x460b380010012 0xa5c56b88070ef1 0x1bf200aca8b0d2a) (w 0xa2449c8015084e 0x1445248469001a 0x164004851f0002 0x16143bc400d8022))) (q (q (w 0x102c2138ac10ee2 0x13740c780118a1a 0x6401e8469021e 0x14428f8a49030a) (w 0x16400682f10e36 0x264a006c0090002 0xa445288c01014e 0x28440d58cbf0376)) (q (w 0x109402881470762 0x6ea00ac48f09b6 0x5445084ef125e 0xca00ac4db00a2) (w 0x31ec01b89350352 0xbc439a84b505b6 0x123c21281dd02e2 0x70c4ab8a2b03c6)))) (q (q (q (w 0x544da8a490fbe 0x144006816700b2 0x263a00ac0010012 0x28441ad8cb3061a) (w 0x14449c81470762 0xce545864f137a 0x44c33581a10eb1 0x1bf42528455097e)) (q (w 0x194c3268033126a 0x26f421281dd02e2 0x3402c801515ee 0x5600481670002) (w 0x1bf425283711799 0x2b4c06840338336 0xaec03981b50baa 0x26c465f8b590582))) (q (q (w 0x6ac06c837117ce 0x29c4508835b0bf6 0x13a401981470762 0x16426d84511ac6) (w 0x240b381dd00a2 0xce00a8001001a 0x24e400a816704ed 0xc2c25440358066)) (q (w 0x21a44428d3b1016 0x2fe201bca8b1052 0xc1c43788011aaa 0x5ec16d83eb15ae) (w 0xdc31b82590546 0xbc454586af0d2a 0x16401a82af0a52 0xcc00a800d0012)))))))) (q (q (q (q (q (q (q (w 0xce2288d62802b 0xcc178871b0021 0x63401684dd030a 0x43c26e82bf031e) (w 0x59c004800d002a 0x59c19d80590002 0xa7c05b819c8003 0x297c50b880f0fb2)) (q (w 0x1f940f78117050e 0x194c32689390e7e 0x2842004ca8b0c9e 0x1440a381ab0762) (w 0x463858a0e801b 0xff200ac08f0ce9 0xb60c2819b176a 0x26fa019c30903d5))) (q (q (w 0x130201ac0010a3a 0xde08981171afe 0x21c443287ed06a5 0x19e2f288bc807b) (w 0x9d4038c1310235 0x2a6446e81250242 0x21f43fe886d12e6 0x15b469b857c8113)) (q (w 0x1c5c398846d05c2 0x1ca418283070c8e 0x1554430408f9786 0x9d40ce81130252) (w 0x1c342e7843b04fe 0x2f0c39487fd10da 0x81c112856c814f 0x23c39f80898112)))) (q (q (q (w 0x16bc3fe886d1b7e 0x1bfc43b887d0a22 0x20ac445817d1786 0x23e000861f133a) (w 0x1ddc0b880e300ed 0x19040d389cf0f32 0x102c2a6850d19b6 0x160c2ce85b70b6a)) (q (w 0xcf43dc84f10c4a 0xc0c1848305060e 0xa2441587fd10da 0x194c32682f10e36) (w 0x4c02480ce80ef 0xb844a081750afa 0x1cc4236827f05c6 0xc141838647037e))) (q (q (w 0x2f0c39486530c9a 0xe8401b88608093 0x11bc0ce82e70f02 0x11b41b9827f0b96) (w 0x2d044ee87310f32 0x29c13282a50eee 0x21b46df80490e7e 0x194c375888b0ffa)) (q (w 0x14445e187290dfe 0x187c4ce807710fa 0x20ac445808f1106 0x1e4201bc00110ee) (w 0x24ea024c7b1126a 0xca03bc939126a 0x24d43dd8cff047e 0x1dc39f82db0f36))))) (q (q (q (q (w 0x20b40b386530c9a 0x284201ac037006a 0x24d403e8abb1402 0x10943ba8a1080fb) (w 0x27743b2807d103a 0x1f64c786530c9a 0x1f2047c9dd06d1 0x69c036407d8002)) (q (w 0x29e3bd87890eb2 0x1ec0538cdb0469 0xcf4172808d051e 0x29e184816705b6) (w 0x1ebc288820b085d 0x3763d987b10f3e 0x29e03e80a7006d 0x37406fc3d90065))) (q (q (w 0x194c32685af049e 0x37616c82d50e7e 0x13c468e82571949 0x29c39f82db01ba) (w 0x430f899d00fa 0x15a03ec035006e 0x1eec08b8a5f04fe 0xb6c16c879b126a)) (q (w 0x2a2c327807705aa 0xdc01a807d105a 0x16e41138592806b 0xb5416c833d1882) (w 0x99427140578a92 0x1e4203bc73f131e 0x1e543c7877f00ae 0x1ebc02b407d85b6)))) (q (q (q (w 0x1f2053c4610f3e 0xbc438d8567149e 0x37612c879480fb 0x99411a410985b6) (w 0x193406f410f8f6a 0x293c08440df8ca6 0xd401b807d0e7e 0x178c45e407d8002)) (q (w 0x310427885830c4e 0x4263ca87911b76 0x1ebc4ee80cd0eb5 0xcf4084811b8f3e) (w 0xbc438d830305b6 0x66c09481f48243 0x1f1a09bc85d13ba 0x70442f819b0132))) (q (q (w 0x2642a485b88133 0x102c24e8171026e 0x4840d28cdb0032 0x1c6c16d833d0212) (w 0xc0c329864d05e2 0x37c08741098612 0x96404c410f8e7e 0x64205849d02e2)) (q (w 0x37408781a519b6 0x1f4084873f05b6 0x401a803709da 0xbc438d80568033) (w 0x2004437887900fb 0xdc1448567110a 0xd400c88850002 0x19440384168133)))))) (q (q (q (q (q (w 0x1b540af85870712 0x191c3208c410b72 0xbc438d82d9067a 0x20044378a8b0d2a) (w 0xc1400e887f110a 0x290c563882d060e 0x1bfc43c887f0a22 0x26414488851786)) (q (w 0x400c8885174a 0x9c200cc035006e 0x213c43084dd1a3a 0x20ac40580df0f72) (w 0xfa200ec86d0ffa 0x28cc30a82d909a2 0x24d449c87a50e7e 0x16bc30587dd131e))) (q (q (w 0x7416a85e50e82 0xd600c82f10ace 0x16fc2c88547111d 0x160c11283d70092) (w 0x9340f780df05b6 0xc2c4058a330c2a 0x742f282d5006a 0xbc45e187410dfe)) (q (w 0x159c2d780190002 0x187c4ce8088803b 0x21f4185880b0a22 0x6400088771056) (w 0x162c33b4035803a 0xa0449c86990c2a 0x263c16682d9126a 0x2fc3ee88230c16)))) (q (q (q (w 0x1d0439482d50b9e 0x150c1788bc30e1a 0x40a01bc5e5104e 0x191c0b884ff087e) (w 0x1dfc3c880ab0a22 0x22617887350f26 0x3da04cc2310b89 0x1d6c09283ed00f2)) (q (w 0x2d4024879f0f52 0xa3c1348bef02ea 0x1b44326800102ce 0x10dc212840b0ca6) (w 0x8940448099126a 0x18542c1852507ae 0x7bc16682d505b6 0x28cc39a8741049a))) (q (q (w 0xc2c2f282f11016 0x400e8035006e 0x2b5c415401d8032 0x22f441440359106) (w 0x164201bc5e5104a 0xb540f78ad70fea 0x18541128a3307ae 0x179418582f10e82)) (q (w 0x22fa03cc80b006a 0x144438684ff08d6 0x89403c858510e6 0x7bc16a861507ae) (w 0x202c51987350e82 0xdc18585e505e2 0x64000801d006a 0x7665585608033))))) (q (q (q (q (w 0x189201ac935131d 0x1dc01bc30313c2 0x13c401a81c100f3 0x20ac41282f10e36) (w 0x22660b82850002 0x347404cc0cd0ed5 0xa22055c85b0fd2 0xbc438d856700ae)) (q (w 0x10b44f38b7281bb 0x13c44ee8da7034e 0x374274809901bf 0x216c27880ab10be) (w 0x4a4430885d0fd2 0x460b82850112 0x3440e40898032 0xb6c3c28d7113ba))) (q (q (w 0x123c21d845902e2 0x59c01a855509b6 0x1b8c412882b0032 0x1e2006c0010ca6) (w 0x3401ac82909b6 0x20b441282f10e36 0x101a006c0011056 0x46c3bd407992ea)) (q (w 0x1e3c3bf80cc8133 0x45c04c40ab8eb2 0x37c0d280aa8133 0x14c422a80990732) (w 0x10ec00c845902e2 0x194c37181130aaa 0x2660448113001a 0x2ae189816f1709)))) (q (q (q (w 0x21241d884a306b5 0x5c4298879b0156 0x16c21d84550742 0x1eec26e84bf0982) (w 0x194c371809910f2 0x4044800d022e 0x323a044c1130032 0x1b5c22684810a5a)) (q (w 0x12c4259800308d6 0x10a420283a107de 0x68469e80810eca 0x1cc37587dd02ce) (w 0x194c32681750026 0x240401b40999282 0x20b441280770936 0x26441482f10e36))) (q (q (w 0x323a03bc82b1042 0x208c0b38077011e 0x644a0882d0fba 0x211a03bc0010112) (w 0x7145b5408f80ca 0x3761b78d868133 0x146c3db89751baa 0x40e04780998132)) (q (w 0x250406680e31b6d 0x21b4081810982e2 0x17ec06c41038ffa 0x41403480d10bba) (w 0x52437b829108ba 0x109c6d3837b16ba 0x59c066877713ba 0x40c01f87fd10da))))))) (q (q (q (q (q (q (w 0xc240d387b880d3 0x32e4473803b0eee 0x1a443e897308a2 0x220c430803f04b2) (w 0x1ff443681090206 0x1e44ba80dc8077 0x126451f8073011e 0x5c44308a2f0f32)) (q (w 0xec40c894101e2 0x97c0e640699116 0x23e0ed808304c6 0x2d3c10082b30b75) (w 0x36c1ff836f06b6 0x3444b986dc81a3 0x1a4441808f108e 0x1cc3cc81710932))) (q (q (w 0x28bc34a80f101da 0x20645458941147e 0x21dc44588610076 0x64000886d0ffa) (w 0x272a01dc0770112 0x262457085f913c6 0x1c2034c4f70b2e 0x2041828307016e)) (q (w 0x5d41058a9914fe 0x20fc420883d0fc2 0x194c4a080650c9a 0x193415e8b1680e3) (w 0x1c4034865300ca 0x27743b7406982ce 0xe4c27d40d18f22 0x10943cb88e91b0e)))) (q (q (q (w 0xe4c4e540d98b2e 0x10a4474840701bb 0x366039859701b2 0x24d410580330525) (w 0x170a019c7710eb2 0x2c60c8463171e 0x1dd420283c9000a 0x255c01984291b16)) (q (w 0x68403980d90a36 0x250432680e302ea 0x1a404c81710ca6 0x400c826702ce) (w 0x2e03a81fc800b 0x1a62cb80dd11d1 0x20fc41e87e100ad 0x59c6b480650c6e))) (q (q (w 0x1d6178871b0d5e 0x1c42b380ff02ea 0x1dc01d80050002 0x2c12e40718112) (w 0x26641e87e103ca 0x36620183850809 0x29f467a40dd80e6 0x25e24d835b012e)) (q (w 0xc1418380370079 0x126c480828904b2 0x37428d87b7012e 0x1a54178871b055e) (w 0xdfa04bc0db1516 0x1fd44348dd10016 0x13c405340ff82ce 0xa240688309006e))))) (q (q (q (q (w 0x1abc2b380ff0342 0x38c00982f10e36 0x5d404b817101d2 0x25040b386530c9a) (w 0xe5c2928aa0806f 0xc1418382d9007a 0x3fc01ec28904b2 0x25c0b880e9006e)) (q (w 0x193434a81750026 0x2a2c4a086af0e36 0x59c15782f10ca6 0xec00280190002) (w 0x16038808900ee 0x5d4166815313f1 0x22400286530c9a 0x3f436c40058076))) (q (q (w 0x3243cd4037889a 0x1de449c82db034e 0x21bc06980cd0512 0x218c51f80731002) (w 0x1dc01d822b110a 0x1c600280190112 0x13dc0478af51109 0x28fc400886f1092)) (q (w 0xe41ad408f90c6 0x108c05680af00d6 0x1de424c81a3011e 0x5c43dd800b0f36) (w 0xa1c07380e1049a 0x1c440d81fb090a 0x1cc00986af0c9a 0x28fc17886531282)))) (q (q (q (w 0x14437880110c6 0x1dc04480190076 0x17e45c18d86800b 0x26d42ec87df0073) (w 0xf7c202851b0972 0x34f43b280510852 0x5d403981670342 0x3144e987de8077)) (q (w 0xd2035c05108b2 0x194c38d864d0076 0x20b4412800d05e2 0x1404480011056) (w 0x2b244e5400d8032 0x11644fb8919021a 0x36c0ba8c1f057a 0x194c4a080650c9a))) (q (q (w 0x6e41c7403582ce 0x26d4028845913a6 0x2a6434d8d828077 0x21f4038c13b14fe) (w 0xe40dc40778ffa 0xd7469285e10bb2 0x1cc0198429080e 0x1b8c07181750342)) (q (w 0x5c432989410c9a 0xf7c28d89b50076 0xfa019c03500a2 0x19340ba856700ea) (w 0x27a435240358ca6 0xf1c1c78b2304de 0x17448c80350a36 0x24cc22c89f7131a)))))) (q (q (q (q (q (w 0xea01cc94101b6 0x17401c89d30376 0x24cc4fb80c5131a 0x1cc4a080db08b2) (w 0xe6329864d02ea 0x34201dc0b10775 0x1dca02ec9b71ae2 0x281c4aa819114fa)) (q (w 0x26dc02e80d10876 0x136c28d80e302ce 0x146c4da803b0132 0xbc439a86af006a) (w 0x19340ba80130dc6 0x5c407480e30ca6 0xd64a080330072 0x25f44c6835d1a49))) (q (q (w 0x194c37183bd19b2 0x1da01dc17100e6 0x1c443d405d855e 0xec02e803d0fea) (w 0xe40b880e9006a 0x1c6c326869502ea 0xbc43298a8b1282 0xb0a019c2af0066)) (q (w 0x29fc401826f0056 0x101c28d887f136a 0x1de4028842903f2 0x1cc04681a11092) (w 0x314401402b82ea 0x14422c893313a6 0x2c6538778806b 0x5c407180e90f36)))) (q (q (q (w 0x4c015830f006a 0x193406d817500e6 0xbc432989410d5e 0xcc445886f1002) (w 0x22400c8001001a 0xedc28d400d800a 0x11640638a0f0152 0x5c43cc84e70932)) (q (w 0xa1c07880e10f72 0x2b92015c0db1032 0x3a440787d90016 0x192c0b881810a2e) (w 0x140b38d5b0056 0x4c17886af0032 0x2504329864d02ea 0x2e0448001001a))) (q (q (w 0x27dc28d839b093d 0x5c43cd8459018e 0xa1c07880e10f76 0x36c005882d1036) (w 0x64000800d1282 0x2702002c0050112 0xd144e7400b99ba 0xfc427b8af50a16)) (q (w 0x228c44d8320801b 0x3401f402b8616 0x3600c83f10002 0xa32019c2f51031) (w 0x18641768743016e 0x19a444d88f30d5e 0x186a01ac1290616 0x10141e083b308a6))))) (q (q (q (q (w 0x5d403982510806 0x220c01580db006a 0x6400688470872 0x4a401982af10da) (w 0x182c415830b10c2 0x3a4130400d800a 0x250436d86a503de 0xabc00681711016)) (q (w 0x218418581290066 0x1400c886d1056 0x208c68e8368801b 0xa14198802b8fba) (w 0x1e3201ac3f109ee 0x4a401cc2db093a 0x4044c74035806a 0x7fc03980d90077))) (q (q (w 0x208c3ee84390382 0xf60b380351a56 0x10e401fcad70381 0x59c01a8d2b007a) (w 0x140068065006b 0x3740ba403d8032 0x194c4a0864d01b6 0x238a02ec035103a)) (q (w 0x93c05b829f10b6 0x2504352884f04a6 0xc2c01a82af1016 0x34002803d00ba) (w 0xb3467040358032 0xd40068065007b 0xecc201840480bb 0x3843c2849906b6)))) (q (q (q (w 0x36c1ff836f100a 0x2dc02380f680e3 0x1a9436d82db0fb2 0x346c038830b059a) (w 0x5d4039801300ba 0x194c326803d1282 0x640028481006a 0x24d44c24035801a)) (q (w 0x1f7441184de807b 0x6fc1318236808f 0x5dc077812d0222 0x194c3268171008e) (w 0x49c3ee882305aa 0xc7439f405d8246 0x17403ac25f00e3 0xa14410803d0382))) (q (q (w 0x1e3449a803e80bb 0x174094803f85b6 0x1401a800d050a 0x24d42968d6e80bb) (w 0x20a403a804680ef 0x323c032881d00ee 0x19340ba82d502ce 0x5c44a080e90ca6)) (q (w 0x3402e8175009e 0x1401a86530c9a 0x9946d38764801b 0xac0e085851882) (w 0x209441582851866 0xae178871b104e 0xfbc25984c7006d 0x1bac04183a515e6))))))))) (q (q (q (q (q (q (q (q (w 0x194c32681750026 0x158c2ca40359282 0x11e2c28aa0806f 0x100c01b804f9052) (w 0x1cc01a881d0936 0xac4a0817501b6 0xbc4329871b0c9a 0x20ac4128821104e)) (q (w 0x1430580010fba 0xae2408019001a 0xd6094803910c1 0xa7c141853902e9) (w 0x1a9432681b1016e 0xc2c01a86531282 0x6415780050056 0x79c49a8828806b))) (q (q (w 0xf402381c08073 0xbc4415871b050a 0x1e9407e8038807b 0x1d841c1816307a6) (w 0x27ec3c287dd1046 0x109416780368073 0xe440e804f006f 0x5d407480ef00e6)) (q (w 0x2084413803d1282 0x1c6c0b8882b104a 0x182c329864d05e2 0x4a401f88608073) (w 0xc2c4058053050a 0xd4329864d0072 0xd600680050002 0xe667081291315)))) (q (q (q (w 0x1a4c015830b1532 0xae01a800d000a 0x2401c851701e9 0x1a4c01581711ab6) (w 0x3401a86530c9a 0x24ca004c0050c16 0xc7c540400d8076 0x1304088812b098a)) (q (w 0xe8402680b501de 0x1abc25380ab170a 0xae08982f10e82 0x13743ef89390121) (w 0xef44d484c108be 0x9543b2403580a2 0x10ec29880cd0f0a 0x26d43a987df0f16))) (q (q (w 0x207402880350a36 0x44c00681710056 0x6400480050c16 0x1b8c41287dd1046) (w 0x34f2006c0010ca6 0xae039893300d6 0x4ec0888ba9046d 0x3a401ac2d50102)) (q (w 0x36c009802b02e2 0x1934006894102ea 0x2400c80050ca6 0x20ac3ee882302ce) (w 0x1341d7400d8002 0xae1f683fb079a 0x1bdc27083c3077d 0x40408384190f72))))) (q (q (q (q (w 0x282c499874f00b6 0xaa01cc11308b2 0x25cc254402b81de 0xe840558847077a) (w 0x21dc3dc84dd0982 0x5c408982af10da 0x45c01c8a8b1016 0x185201dc60b0616)) (q (w 0xd9a01ec5270a4a 0xf45e186ff0cde 0xfe18582f10e82 0x1d9c2168b291421) (w 0x12fc421845502fe 0x1ea43c484dd126a 0x1d4c6c0878a808f 0x9a40398b8d0a36))) (q (q (w 0x13e32986e30c16 0x13c0b780ef05a5 0xb6c01e803f008e 0x193434a803b05aa) (w 0x2a2c12686af0e82 0x5c440582f10ca6 0x408981170072 0xc2c00480190c16)) (q (w 0xe3a01cc005001a 0x23cc175826f0c76 0x23400888468077 0xec33481750bfa) (w 0xf447140118616 0xb5405b803b843a 0x1a9436d81ef0e82 0x4440582f11282)))) (q (q (q (w 0xea008c30b055e 0x7bc3a080e9053e 0xbc44a086a50db6 0xe400881711016) (w 0x4157800d0616 0x3600480050032 0xdc00a40119ab6 0x2e140398847171a)) (q (w 0x21dc40c80f1150a 0x5c4329864d0c16 0x4002800d0c96 0x45c3f284730012) (w 0x2600680110226 0x250416a80b71b25 0xcc17a86a50db6 0x7bc3a0803d0012))) (q (q (w 0x44185880b05e2 0x1600c8005001a 0x59c0b48b211a55 0xdd432986e30be2) (w 0x21843aa88468013 0x361ba85f110ee 0x5543d88bb71961 0x14008c1670316)) (q (w 0x19c43140198002 0x30bc3c6885f13ba 0x643aa803389b2 0x341ba818d0be2) (w 0xe6000800502ce 0x131c2a483db0f7d 0x210c4d3884912da 0xc944ee84450f8e)))))) (q (q (q (q (q (w 0x207441d883f0fc2 0x3401c874d127e 0xbc439a85f10012 0xdd40b38bc30e52) (w 0x13e2004c001000a 0x305c24682490a5e 0x208441489dd04b2 0x17c421087650f0a)) (q (w 0x5ac0c6818f06ea 0x19c60b400d850a 0x30bc3c6885f13ba 0x351c006812909b2) (w 0x2a2c34a818d1162 0x36002800102ce 0x59c5ed819b1b8d 0x59c01688ac8073))) (q (q (w 0x1f1c26281850f56 0x4401983750be2 0x4004800d0072 0x260028167031a) (w 0x17c4189816d1709 0x46037800d86ea 0x1cd44ff843d0be9 0x44343872d05e2)) (q (w 0xdd42f886530dc6 0x361d2800c8023 0xce20583410b71 0xe6457860d07c5) (w 0x59c0e9818f0691 0xb54098403b800a 0x96455082490b1e 0x1e1441489dd182e)))) (q (q (q (w 0x48c41184210eca 0x63c0b58129024e 0x640b381d3031a 0x2a2c34a82f10e36) (w 0xfb201fc03b000a 0xe9c0b680ef071a 0x1b44337800d170a 0x111c5e186ff0ca6)) (q (w 0xc92023c3750be2 0x12d41d080471666 0x347426289ff0962 0x59c0e98357086e) (w 0x194c37582f10e6a 0x2774416404f86ea 0x1432029c7650f0a 0x15240c284f10066))) (q (q (w 0x3400885148067 0xcc4248ba11486 0xdd42f880f90a92 0xbc438d816703a6) (w 0xbda006cbc30dfe 0x2400c803f009e 0x27fa008c001000a 0x194c37584b1008e)) (q (w 0x24fc5db81e4808f 0x59c0e9804700b7 0x6401f86530c9a 0x400283750012) (w 0xbc439a871b0072 0x2401f804f001a 0x1400c803b0022 0x215401e40478002))))) (q (q (q (q (w 0x44023803d8a4a 0xbc43a0871b001a 0x6401d803f009e 0x3600080050012) (w 0x5040978a4b000d 0x5e4078825911b6 0x109c01880c900e6 0x14c01987790f36)) (q (w 0x63c2f8818501f2 0x1c6c0b381d3031a 0x1a54329864d05e2 0xfc02783751516) (w 0x1400480190076 0x322003c00d0002 0x2aac0128031079e 0xdd42f881851ba2))) (q (q (w 0x1ccc471401183a6 0x62407282d506c6 0x111c05282d90c32 0x193c178874113fe) (w 0x1bfc2a4888f1516 0x63c2f880391786 0xbc439a871b031a 0x1c008803d06ea)) (q (w 0xec01f804f001a 0x640b3800903a6 0x193417887410e36 0x600080050ca6) (w 0x1c6c34080390311 0xea2003c2f10e6a 0x59c0e9818d0002 0x5a40cc4001800a)))) (q (q (q (w 0x13741ba85f10226 0xe8469484ba8013 0xd94244816d0626 0x194c37183750be2) (w 0x64004805b09ba 0xdd432986e30c9a 0x400281670796 0x59c1e584dd005a)) (q (w 0x61a000c001000a 0x1b02002c6950922 0x36444c18d4d0452 0x157462b839c8013) (w 0x4602f8812801b 0x3200cc3b711bd 0x2b341ad400d8a32 0x12aa012c51905de))) (q (q (w 0x4741b6402d8366 0xc607880ed01ce 0x21c13e82730081 0x2f0c32482690572) (w 0xae414f81828073 0xee02281d7010e 0x12c10e80cf14d5 0x3b40b78691122a)) (q (w 0xec0bb403d81ce 0xee338869f02e6 0xfe3c282d11055 0xfcc2cb8ab913e5) (w 0x26b40054045967e 0xb410487148017 0x14d4241836b1a7e 0x2f0c37f8549127a))))))) (q (q (q (q (q (q (w 0x2a2c34f81d704f2 0x284079801e808f 0x234c1f68915005a 0x351439287731506) (w 0x1a7c0eb82791086 0x211c3168776803f 0x1b44545801f008e 0x7e5e186ff0ca6)) (q (w 0x2bd2016c3750be1 0x1a4203404789ee 0x2812027c4290126 0x16e03f805392fe) (w 0x22040a580df003d 0x102c56085831566 0xb40ca8ca309e2 0x20ac2b382af00b6))) (q (q (w 0x220c43b80010faa 0x7e16682f10e36 0xae44bb827b0a29 0x19e408880f3002e) (w 0x8240168d0d04f2 0x9646b98ad70492 0x1bfc00f888b192e 0x2a2c5e186950d3e)) (q (w 0x1ff44158567055e 0xb34441887710da 0x1e5c2a38b1c802f 0x24287851d0a66) (w 0x21dc2d785671722 0x9343098cfa8013 0x7e185880b1462 0x67c4238c110325)))) (q (q (q (w 0x9e44b88085126a 0x222c00f8185005a 0x1a7c32786ff0012 0xbc45458bc30d5e) (w 0x1f5441582af192e 0xb3443687fd0002 0x21c09a4009802e 0x16e157833a802f)) (q (w 0x17629385210b9d 0xef410c8a8d00a9 0x1f4456b87d680ab 0x36c075802280cf) (w 0x24d43724023805a 0xb1418385e680d3 0x2b5c1448bc30592 0xb343fe886d1106))) (q (q (w 0x14a42b38c6b04f6 0x11242e9406b8012 0x19e40ea8513019e 0x8c0df86410572) (w 0xba415381130406 0x1a7c32787290d4a 0x2f0c19f82c9058a 0x1ff4436827b1516)) (q (w 0x1ac01682cd1056 0x164294856705fe 0x5f444540238012 0x1abc16687d5003e) (w 0x1641578c6b05e2 0xae2035c0230012 0x20b2037c0f303aa 0x1bac41087a5029e))))) (q (q (q (q (w 0x67c49a8a4f0e82 0x8c01f82f10ca6 0x1643e1882b005a 0x134a01fc06b0012) (w 0xb340ab819f126a 0x1a7c037897106ee 0x2402c82af1516 0x9ec035802d0046)) (q (w 0x28c2494023807e 0xfe28c8029036e 0x24035c60500bd 0xa542d6406f8046) (w 0x157422f8b050392 0x146417780250f4e 0x199c00c8b3c804b 0x943d3845f0882))) (q (q (w 0xfc02f834b05de 0x146402c82c700de 0x2601182af0012 0x21ca00cc2590b69) (w 0x44b140238116 0xfe0d780fa804b 0x58423b80d508c9 0x295202cc4e71afa)) (q (w 0xbc4162831d0e36 0x1be16682590512 0x277468d814501ad 0x2a2c34a82af12fe) (w 0xabc349820b140a 0x1d602d800918d6 0x5600482af002a 0x67c3dc856910c1)))) (q (q (q (w 0xabc3498799126a 0xb3416580150012 0x193c17887410d6a 0x1d432986eb1516) (w 0x184004c05b18d6 0x16e2128222802b 0x1d657b85090a19 0x2b5c03bc07d0d7d)) (q (w 0x4bc40a88191022 0x2440287d9101e 0x1f414440838ace 0x1ef43e587cd15ae) (w 0x43e887d50f86 0x1f604185670672 0x40e9819b1b45 0x1f6041833900fa))) (q (q (w 0x1f0456b80531035 0x24402812f102a 0x336c3ce40538002 0x232c5b48da30816) (w 0x1f0c3e6825900ce 0xce400087d10faa 0x26e2041c05300cf 0x152447c803311fe)) (q (w 0x1f443ea87cd04b2 0xce4178871b030a 0x403e80530106 0x1f5449a8c8c8067) (w 0x14b43ae40538002 0xb6c6ac877d04ae 0x1f54029879d0612 0x417886af0f86)))))) (q (q (q (q (q (w 0x15bc2c189ca80a7 0xca03eca3b0742 0x184c02d408380a6 0x4c2042c0830066) (w 0x2cc12382490412 0x1f6c12b8305060e 0x24c04a87631462 0x1abc34a808500e6)) (q (w 0x201404182f11516 0x2160048811101e 0x2d6c1818a871035 0x206a044c7631462) (w 0x1abc044804f003e 0x1f200fcbed05e2 0x7c6448813084a 0x187c042899d17da))) (q (q (w 0x20c0198009100a 0x368a00fc0830672 0x42128a4b1422 0x13e00f83750066) (w 0x7c02780090aad 0x15e4039814c809f 0x43e187cf00b6 0x2a2c34a81850066)) (q (w 0x4bc19c801f009e 0x223200fc009003e 0x181c00c828b07aa 0x1bec38b85130b9e) (w 0x1ca461f864705c2 0xb64357871b0d2a 0x2a2c5e18305060e 0xce12c828905e2)))) (q (q (q (w 0x400f8027058d 0x9c04f87d6804f 0xb1c01987d1084a 0x1f0c3de87cb0ace) (w 0x2400f85290faa 0xc14221404f8002 0x96454582890d2a 0x1ef429487d100fb)) (q (w 0x14c3e7820b0f96 0x1f0c004801f009e 0x130c4dc404f8002 0x14e0c288ff07fa) (w 0x185451984c70265 0x1f5c012830b05aa 0x1d040f087c900a6 0x1f0c3ea82f10e6a))) (q (q (w 0x7c163804f0f7a 0x1d0435540258002 0x1f24262830b0d3a 0x9c0f0850d0fae) (w 0xb1c01287d1084a 0x43e187d5003e 0x96027802d030a 0x23e418586070dc1)) (q (w 0x1f4412c80530fae 0xbc438d87c30faa 0x402780250f9e 0x10940368074804f) (w 0x13c0c28025004e 0x33e200fc01f0002 0x2da4212824d0c26 0x1e8c1848289102a))))) (q (q (q (q (w 0x7c004880501ea 0x7c2ab801f0672 0xc24144401f8012 0x1012012c0f50f46) (w 0x9440a402796c2 0x52012c009100a 0x344c3df40158672 0x152452c8a211092)) (q (w 0x92027c7ef0e02 0xcc639405380ce 0x1ef4294807d0416 0x243ea87c30f96) (w 0xce401240338002 0x46bb80530066 0x17ac3ae4025804a 0x14e4ee8da28067))) (q (q (w 0x1c3eb40678002 0x1f0c01287d500ce 0x7c3e287cb0f7a 0xca003c0010f9a) (w 0x96400387c5183e 0xb455487cd0a92 0x400f87d5004a 0x65c2c78672800f)) (q (w 0x8b416d8947099e 0xc2c0c482d905aa 0x1d0412c80530fae 0x1f5417886810e36) (w 0x1f2c3de87c3004a 0x27400f80010f8a 0xe444828bc68067 0x2e040038c1f0fde)))) (q (q (q (w 0x1f14019875d082a 0x4bc19c801f0002 0x35da003c009004a 0x24012812f0002) (w 0x9649a8007800e 0xce06580c102b9 0x9600080251b45 0x1cfc12b80210eb9)) (q (w 0x368c00087c30612 0x8600080250f3a 0x840008069000d 0x15d2000c0011b46) (w 0x54000402185aa 0x9619c8000802b 0x4003819f1409 0x2fc5ec817080a7))) (q (q (w 0x184c4718047016e 0x1b8c10e81ef05aa 0x47c329873f0d4a 0xc24029880d14f6) (w 0x206440880f50f46 0x24402880f1012 0x540008007003e 0x47c54c4007804a)) (q (w 0x203400880f50f46 0x3d43d1830900a6 0x1c00a8009100a 0x242ab80010672) (w 0x1e16f80018002 0x220c43b86b91115 0x4619180008013 0x200ac2130001)))))))) (q (q (q (q (w 0xc04000401f8e7a 0x11e1948000804b 0xa02029c0070421 0xcd40004067800e) (w 0x1b619b800080d3 0x203ac2fd0001 0xbec000407d85e6 0x21642280008107)) (q (w 0x2044cb150001 0x1c65d408b8de6 0x2460038830811f 0x2049cc3b0001) (w 0x4e40004095985a 0x26600381f6812f 0x204ec0070e05 0x85c000409f9482))) (q (q (w 0x614c80008143 0xf2051c007068d 0x1c01d403d800e 0x2e42ed85d2800f) (w 0x173201dc0e7016e 0x2962ed881b18ca 0x206a053cccf10ed 0x212a054c8110d72)) (q (w 0x194c4a086eb198e 0x225420340ab922e 0x3562013c511004e 0x3d43d1881b063e) (w 0x212c08c8494815b 0x245c1348175150a 0x2022057c6530c9a 0x204c3d1881b139a)))) (w 0x2052058c80d01ea 0x54c8130152 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,56826228947471803238989939),(1,1805962143481282566),(2,15975330754185635553294),(3,130870426294833414276374550),(4,76171182108770911302541354),(5,1058472370967797874),(6,8892389116447519326322),(7,131956093378672),(8,16980091061),(10,15772000427),(11,411077715827796721407591144832127819989007),(12,202317723697256),(14,1139543212647850098),(15,98415552807026),(16,4575337525763365019682),(17,8855491124144945102947),(18,103366039781530),(19,59488064575352934304170806822050816103),(20,1058472920454586482),(21,30510028758989411291672900727860142936095195283470),(22,704545),(23,370271081194294296269087961412092477669382),(24,193140409412957761349448032266),(25,6936782004019558244492),(26,2535600812170365878114905330147334),(27,9298244509318107488398),(28,19109822904840388575423500195379535894),(29,916146359717950851494646571027),(30,32040334496783530580992023),(31,20268843043),(32,32342455257716895141478406),(34,1139543212648259791),(35,16980091037),(36,1085493960878817304),(39,41875550224947928927269833718874562647),(40,14698537099),(41,1342130966025822218),(42,9298240006267967594703),(43,7464233779847732975262146411077666),(44,5131991912145547659635698408038515),(45,132505043992718),(46,203417369485362),(47,129208120197234),(48,12214755382),(49,129207784546474),(50,43432857034778),(51,1378131176279400466),(52,183),(53,139103993389170),(54,159),(55,37783101313562658608529440),(56,68722698330144),(58,1466523),(59,39880531579141044709390619766081994784),(60,1085484072321990798),(62,1548459),(63,1080990368232030240),(65,12684976283),(66,120410080436338),(68,139103993299117),(69,129207314825355),(71,11143175551486863441958),(72,65889777709046191922167814),(73,139103993348269),(74,132506923581613),(75,14698152093),(76,16322417255883433553510406),(77,7383693401798483610300884095459404),(78,1342132619454013450),(79,1058466873409642653),(80,1139543212648317067),(81,1378131176212078610),(82,916151800031929279537000103990),(83,1053968764695896163),(84,623994323983120690773282439210),(85,539806541374907979988367302682),(86,11807051214339392798752),(87,8043744286515327655950),(88,856730678146176996344949293087),(97,1787947744971800582),(100,7637672708778065272974),(102,450378656582459409),(103,1823976541990764550),(107,9664126992),(122,12215099446),(123,212942008510136900825406062598),(124,131951999451169),(126,1841990940500246534),(136,1751918947952836614),(150,14942272545964605792262),(151,12214255649),(152,31133529438102815655477258),(154,50180385232885341968700090921890496518),(157,1823976542863245327),(158,14351814606019314769930),(159,16107044919),(165,14228791503),(168,517972787999858726),(170,1035907085977788447),(172,10268844173),(178,702627518674624539),(186,1288047087694594062),(195,130869909538289826031460366),(205,13892821145),(208,1288047087694594065),(221,124804368777350),(222,111234457600773039487164461),(223,14905419600110310195234),(233,10604478497),(246,15975330746489054158865),(252,1058466322915647630),(255,4169414539314941124622),(263,2515303549404408924402198767779874),(266,517972787932479526),(273,114363102134414),(281,6693457639999320171120349900070922),(285,138554573168781),(301,508963386432938001),(308,17594266599438),(310,1346594981489491974),(324,7583793184),(327,132505178193935),(333,8043748803866770071667),(340,391843406298734606),(341,139104327442456),(342,515045622238861879591110434838),(355,1058472916629209118),(376,413),(383,10603651102),(392,4169414564054086975519),(394,3357699275819103510550),(402,1085480765128712223),(405,6490997543674864579996104273059872),(422,29922832695026112912244742),(426,69520835506141546326319119),(427,1085454381278830623),(431,11437499269896189689875),(442,1761313),(443,12215107614),(448,936862535235256395),(455,1017933926738837618),(463,1135039057962623004),(465,1040449725315358862),(469,12175256455500821782538),(470,202317723639856),(474,1657439569421631536),(482,995415378242396298),(485,120407127719969),(503,409868250168680467),(506,100066162507809),(507,8892389116448727556303),(512,70730683825116388485349511),(518,8523328107241766830103),(519,409845160357314579),(520,517972787932028935),(521,58830448975883),(526,15533140358009966747670),(536,927841589400092687),(549,916177787583101432530488442964),(554,120410819158130),(556,120410953375858),(557,69520835398051855727861782),(563,157783609909262),(572,131955220398129),(575,69519949954315977711378519),(579,188022327492630),(581,1540278906820018198),(584,20267163662),(591,14430077081),(606,4126125166683064173642484422404038145540980770),(612,623994626251401542333050617880),(613,563013732679770189),(638,299615645461887276137289482254),(639,1693419988130259017),(642,270233571908861969),(643,76473450479741743759220851),(649,194620672491619),(650,194621209395299),(651,10551929453568162258970),(652,129208120270962),(654,15436898419),(655,15705333875),(662,132505043935377),(672,1080990919329906854),(681,50033080918045),(685,891425031574052344718489354278),(702,58830449360938),(723,76170812840636257952587798),(744,63779392602162),(749,8634112154473641828406),(758,13651153627726985224245),(769,76473413581726354863652979),(776,702630269064978460),(778,1711436585663037500),(783,416),(795,175929444237344),(800,14315123789751604543522),(803,15089887040847405711394),(804,3449143),(806,3514655),(809,428),(810,3318025),(812,3481873),(813,1040449725315334286),(814,1040455773166624950),(816,1549697656571709014030),(824,3547423),(826,16107618416),(830,3186987),(838,270242368740130830),(840,56628540162062),(841,15704965226),(842,3547439),(843,3186995),(847,3547447),(858,16912449591),(859,3547457),(861,2028471242300489109506482273075206),(863,131953609637920),(864,1139543212648005808),(872,3514703),(881,3514711),(883,3416411),(887,1139543212648317130),(888,1080944184179867760),(890,9298240006267967348906),(896,3481959),(902,63779392733266),(903,3481963),(904,63228026216470),(915,3416435),(916,3449203),(923,321),(927,4026925088),(930,1657393389933256784),(937,1017933926604423282),(939,98968060395688),(963,819698566112215071),(1009,8633787858466026315806),(1010,12215091228),(1015,424),(1020,124259109585010),(1050,109407246106646),(1062,1666451723256750181),(1099,32987429388305),(1100,1360149212691685393),(1103,68722698223645),(1106,1058459725644046478),(1107,2941215),(1117,72544035498893657992978474),(1120,1540278906819895327),(1125,544997684231667760),(1127,1360143716006101034),(1130,517973337956999210),(1136,113812742217870),(1138,1771076599854733148174),(1154,3481903),(1155,270242368471695374),(1159,1139540460714754163),(1162,56628540211214),(1163,14362787926),(1178,16174522521),(1183,927828394321231905),(1184,17594266632214),(1186,1771058585456223633422),(1188,1085497268004847784),(1197,1035947773277192231),(1198,43432857034774),(1204,15704342583),(1208,1245239),(1210,132505379938511),(1211,1612345298024710199),(1216,986405980031524979),(1217,1139543212648317098),(1230,3416427),(1233,4243233078744013463607),(1236,1058466323049865370),(1237,16107307057),(1238,129207314866290),(1246,14832853192),(1252,120410617782426),(1255,1761484),(1261,1010267275345448851108805279782),(1262,16979796113),(1263,233649442471950),(1274,1035927979517337616),(1276,819734300642762767),(1282,1491096),(1284,13356005721448725102666),(1288,1671321),(1292,1040449725517127830),(1299,3210048751038095417370),(1300,3221569574),(1302,12618090908207934595091),(1305,563016481593065532),(1313,13208413754460270772294),(1317,8671005660219488985293),(1325,1058466323251216591),(1335,1080990366620844071),(1346,10551929453568162258958),(1347,1139543212648104124),(1349,432),(1352,9298240006267967471818),(1357,120960977616923),(1372,132506990485703),(1376,202317723697232),(1379,108203325485551235583762470),(1382,1085496717980950733),(1403,1135039612953878729),(1412,1085496717980852429),(1421,129758144053347),(1429,13097638680886774136866),(1430,98967590625448),(1458,1058460275534569670),(1474,56630687948822),(1478,1058466322848104590),(1489,1747451634491203618),(1490,1135033558256984169),(1492,1819509228529131554),(1499,10537345169),(1505,420),(1519,1040455772025569414),(1521,157232243326993),(1524,1040455773166624934),(1525,8523413693780991590534),(1529,11031603344631304355874),(1534,127008760782983),(1535,9298240006267967209642),(1537,98967590600824),(1542,113808983597131),(1551,113260302041103),(1552,2914801757321091604502),(1554,10551947454772330766350),(1568,13577348635934797389872),(1581,1139544862318485692),(1586,819723859510845494),(1587,103371201177208933120139334),(1598,12214992912),(1611,126456051990567),(1612,1085495067438088337),(1619,14698094737),(1623,72543223797119520225738892),(1624,1035914785915191329),(1636,1058466322915647623),(1643,1085496717511073962),(1650,1504245711217672223),(1658,1080950781652107279),(1662,767614100285683726121861111835),(1665,4125806661722910743014263376384913609589063714),(1677,13825917006),(1686,13208386729564038815799),(1698,8855473096552094556231),(1705,1080990919330291919),(1716,1080977170870697999),(1721,166033839439910),(1738,71032730817082908377956486),(1763,86871620124705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x116a05bc7370159 0x552060c02d176e 0x3c4060893f170a 0x3060e9812f005a) (w 0x250204bc0970795 0x194c32681750026 0x1b8c63389168027 0x96c3bb40c58ca6)) (q (w 0x34b2063c7d510ee 0x206c43c887f174a 0xb3403b88108197 0x35cc01f83ad192e) (w 0x2414178871b04b2 0x182c10080778fde 0x32ba068c6750ace 0x102c0398cb102b2))) (q (q (w 0x9645608247119e 0x54100890f0b06 0x1fbc48282f10e36 0x34403e812f030a) (w 0x8bc30140d18cea 0x346068807d121e 0x29bc4fa889906ed 0x26ac3f78a29120a)) (q (w 0xd52068c20101a2 0x9646b98247119e 0x34c45d884281a7 0x1fbc03f8905025e) (w 0x8ca06ac51d00aa 0x1794365813b0996 0x256c32381bf0102 0xc641d68247192e)))) (q (q (q (w 0x1dc12c8d73063a 0xbc438d86bf007e 0xfc433a87ef120a 0x256a06cc37700fe) (w 0x9646b988cf08fe 0x4bc01687ef120a 0x35406c80dd8cea 0x159c00a8b2d03d2)) (q (w 0xb3405440158402 0x54004c6930012 0x5d200ac0d10402 0x1dc33a403d807a) (w 0x2a62b3860b00ef 0x5a01ec03d04d1 0x9640ff82a30486 0x2cc0f4867500ba))) (q (q (w 0x4049826f0eae 0x6bc35f8303004a 0xddc39389050152 0x5428e861f0fde) (w 0x1760f98018802f 0x24e10d8583037e 0x2cc0678603121e 0x7fc00080870102)) (q (w 0xfc18182a3075a 0xbc438d86bf04b2 0xddc33a87ef120a 0xfd200bc015002e) (w 0x5c054ca0513ba 0x15ec0498bfe802f 0x102049c259075a 0x24065858500ba))))) (q (q (q (q (w 0x2cc09d80930d26 0xeb40c38001010e 0x96401f83030546 0x1c6c48287010d7e) (w 0xbc43f78a8b06ee 0x19d400b80150a3a 0x401980248013 0xe7c2bd86f50476)) (q (w 0x60c2851d0316 0x1cc6e380c9018d 0x960c289151882 0x94019c2cd10ed) (w 0xbc438d858504b2 0x268c0278846804b 0x1a4c06580250066 0xddc0c58001073e))) (q (q (w 0x24016812f0cea 0x5400b87ef0e02 0x265f9808e8003 0x2fcc04e4015843e) (w 0x4b40df40178442 0x1544a0831d10ba 0x233c06982b510f2 0xb1416482891452)) (q (w 0x9641d681ff010e 0x241401f82f10e36 0x96405640258fde 0x17633e8052809f) (w 0x2ea439f831d011d 0xfbc061813b0d12 0x229442f8a910742 0x35a4043808100aa)))) (q (q (q (w 0x22142b3803d00e6 0x1f443fa80cd0ee6 0x24e3f7890510d2 0x260c2cb807d121d) (w 0x325a03ec0010a3a 0x10243f0409d859a 0xd7429183a1041e 0x144410a81510afa)) (q (w 0x1a44039808d12d2 0x5442918040815b 0xf401d80ed04a6 0x194c3268269122a) (w 0x6bc5e182c50e52 0x21b405384bc8167 0x8fc39f82cd043e 0x16bc05681af0166))) (q (q (w 0x2f0c39487ef0e02 0x2b6305809d0066 0x243c18180210e7d 0x23542be858307a2) (w 0x8f400240218c16 0x28c2e740c78486 0xc07b85e90d32 0xec00d83650082)) (q (w 0x8fc64c82691012 0x1d8c5e18729049a 0x204c10687d903da 0x14cc2a885470a6e) (w 0x176c545880f018e 0x28e40887ef0e02 0x1cc064c429080d 0x28c3c381871012)))))) (q (q (q (q (q (w 0x84063853706ba 0x206440981ed0ec6 0x1f6440788110bb6 0x1fbc3808a8b015a) (w 0x86000807d06ee 0x194c32684910079 0x346a01ec7ef120a 0x2ea4038407d811a)) (q (w 0xfbc29b813b069a 0x101420383a106ba 0x7a45c6842910c2 0x300c4238777058a) (w 0x1ec166886d0ffa 0x1cc043808d0102 0x840eb86b5007a 0x428e80950ace))) (q (q (w 0xddc01987ef0e02 0x33944d48d1a80e3 0x14bc096804d101a 0x203c3ec81d90262) (w 0x92c0258052809b 0x17442e7843b009a 0x2e8c33e869700ce 0x1405a824f1752)) (q (w 0x1f642b3826902ea 0x1b443268a8b101e 0x1ca43f789050ca6 0xe841f740059786) (w 0x2e34214880d080a 0x21c2188035009b 0x1d8c16a800500e6 0x206c40c8c65019a)))) (q (q (q (w 0x1f6440788110f82 0x19e010800100e2 0x7c410680fd13b5 0x2454348803b01da) (w 0x14cc5e1872904d2 0x1c63f7870103ae 0x1cc04680c9108d 0x25dc038877706ba)) (q (w 0x1ff4053887d019a 0x1c042d782cd10da 0xddc01980718fde 0x18541eb86ba812b) (w 0x2fc04c82a11466 0x76400d82148133 0x9a40ba84130132 0x173c3a086530c9a))) (q (q (w 0x1cd427f8bc30e52 0xdc218409985e2 0x3194409809900e6 0x29440d85db1032) (w 0x1f6440788110f82 0x19c5e18729012a 0x156a010c0210002 0x101a01bc53303e6)) (q (w 0x9a033c073051e 0x1cc21889f90852 0x28e1a08914804f 0x2e34203835d0189) (w 0x1cc04683250852 0x4bc1ba83570146 0x122053c0010042 0x29c024c18b031a))))) (q (q (q (q (w 0xda053c0210002 0x16bc4b48511059a 0x9f4051813b0e0e 0x3c40eb82b90362) (w 0x1fbc380802d025e 0x29c0248bc30c92 0x61bb80210002 0x182c2b3823f00ed)) (q (w 0x2814031849e8043 0x14740108a290402 0x862b3803d03ae 0xde01f886d0269) (w 0xae405d86bf04b2 0x3c428b82cd0592 0x21c01089170cea 0x414e803d03ae))) (q (q (w 0x1fbc48286530c9a 0xcc2b38bc30c92 0x18e0e58bfe8043 0x24a03bc51d0049) (w 0x21cc329864d03ae 0x84031820100ee 0x86000829d0a3a 0x35ca02ec05d0c81)) (q (w 0x96414482c9002a 0x1f2c3e687d103ae 0x414e80210f7a 0x1842b387ef120a) (w 0x861c58030802b 0xe46968215041a 0x35cc19e83f1075a 0x19d401f82c90d26)))) (q (q (q (w 0xbc438d86bf00fe 0x75c3f78701120a 0xc44018803880ef 0x148c10681af0a9a) (w 0x1fbc3808d2d0716 0x172018c1d7042a 0xeb410f80310102 0xfc1648d730166)) (q (w 0xbc438d82590512 0xc60eb87ef120a 0x174a01cc0770065 0x10413e82b90172) (w 0x9646b989150822 0x1f8c0eb8d2d0a9a 0x1f2c3e687d10f9e 0x1c04482829d0072))) (q (q (w 0x2f0c39486490fde 0x102c1c0857c8073 0x290c465824306ba 0x1cc3f78701158e) (w 0x7fc12c84311032 0x1f0440a85db1026 0xe43ec880f1022 0x28a200ac001002a)) (q (w 0x277c3f7403983ae 0x12c136805280bb 0xc7443680088097 0x6bc39f82cd0592) (w 0x1fbc48281d70072 0xd7a03bc5670d6a 0x19c03e407f81ce 0x1fc1a6853706ba))))))) (q (q (q (q (q (q (w 0x20403b8253049e 0x414e803d010e 0x1c040eb8567002a 0xcc5e186490fde) (w 0x93401c407786ee 0x444c186c10402 0x428e803300ee 0x1a2c0474077802a)) (q (w 0x27e4026813a811f 0x145d480730862 0xa7440d8c65016e 0x203c3ec80150002) (w 0x1603b88110f82 0x1cc2188ab900f1 0x9342ff8247150e 0x165c3608c5b0402))) (q (q (w 0x241400280111306 0x428e80770fde 0x25400a4005802a 0xec0984011800a) (w 0x924134820d040a 0x1ca43f7890500ba 0x1c04013404d9786 0x9e40987c10fde)) (q (w 0x20640528c650131 0x2f0c394881b004e 0x1f04408880f0fb2 0x852013c8130bb6) (w 0xe841ae8571018e 0x27e42148405080e 0xa7402680730862 0x203c3f7870f1516)))) (q (q (q (w 0x204c2ed87c11022 0x4c400d8536809b 0x5d401d8413019e 0x1c04329864d04d2) (w 0x6e5e187290fde 0x90411f820f0a6d 0x1341278ba90036 0x176c40980270c16)) (q (w 0x1f6440788110f82 0x143f787010022 0x16000829d002a 0x23419284290445) (w 0xd5c024891500e6 0x140978377030a 0x441a080048023 0x80406a80dc8023))) (q (q (w 0x14000851d00c6 0x5600280a90022 0x62c6588bb70c21 0x1f3443c815510e6) (w 0x1a4a00dc0050022 0x1fc04382c90082 0x45e18649053a 0x6c48a803903ae)) (q (w 0x1c6c1d68005025e 0x1f12000c01505e2 0x268c5048745181a 0x43e787e30fae) (w 0x1c3c178871b01f2 0x1cc01680110fde 0x4bc00a801b122a 0x2a40028341000a))))) (q (q (q (q (w 0xd43bb4001800a 0x1603d875f0eda 0x148401a852d0f31 0x101c1ae89770366) (w 0x4c35a80050852 0x1c042b3803d00e6 0x250407380e10fde 0x1f8401a88468023)) (q (w 0x39c0088849107a 0xcc01e89410026 0x159c000811300ca 0x273c055401186ee) (w 0x1cc0fc84050742 0x1934584842902ea 0x33432988090ec6 0x1f6440787c100ca))) (q (q (w 0x4089851d0022 0xb2418c80168023 0x21cc144806f004a 0x159c3f6886510f2) (w 0xc7412c808e802b 0xfc35f86750276 0x1fbc48285670d6a 0x19340ba894101ce)) (q (w 0x540eb81130ca6 0x44c28e81750102 0x44329864d0002 0xb2418e8008802b) (w 0x75c162863704b2 0x1f2c3e687d70fa2 0x1abc2b380150f7a 0x443f7890505e2)))) (q (q (q (w 0x2402788148013 0x2600882f10d5e 0x2ae4203807300b9 0x11f4126835b12ea) (w 0x1b0425b83dd078a 0x80404186250c42 0x260c2cb80a10dde 0xad409a40118a3a)) (q (w 0x96400ac2c9058a 0x1fb443288730c6e 0x9641648036802f 0x19d435f82c5059a) (w 0x1abc009801703ae 0x39c3f7890505e2 0x44c00480111282 0x2603082ff0002))) (q (q (w 0x8c4bb80210a65 0x75c3f787010fea 0x1dbc29687908023 0xbc4357883f002e) (w 0x4c03287ef120a 0x384329864d0342 0x1c4009c1131282 0x1ca408989410076)) (q (w 0x5e00080091786 0x5c00882c50061 0x5d401d80810026 0x408980651282) (w 0x2f0c39486530c9a 0x603083770012 0x210c23c80150511 0x39c48b865b107a)))))) (q (q (q (q (q (w 0x1cc4a0851701b6 0xfc338808d010e 0x4d2004ca8b0d2a 0xa241648259075a) (w 0x2a2c34a82f10e36 0x21c03f82b9053e 0x2a2c34a803f0d3e 0xeac1ae83148023)) (q (w 0x15b41d083d10812 0x4e30f899d0afa 0xbc438d83b50559 0x4c162834c802b) (w 0x20403980c30d92 0x90c0b7808d010e 0x2f4243401383a2 0x90c00a85890026))) (q (q (w 0x194c37180110482 0x5bc5458695007e 0x56388885e8023 0x354c48b80110ce9) (w 0x4600080090a3e 0x5e38381bd037d 0x44349401b825a 0x2ea4122401180fa)) (q (w 0xb34164886d0082 0x89c1564021858a 0x245c3bb80130852 0x90c5f482cd0e7e) (w 0x4ec01081cf0482 0x2a2c34a807b010e 0x2182009c16f0a3e 0x11c0d18be900b2)))) (q (q (q (w 0x73c166897118fa 0x48c08a807f0fca 0x1a7c03d81130026 0x1032009c51f1516) (w 0x2a2c33889410a2e 0x6c40d68cfc8043 0x1cc0108013035e 0x1a4c545869f0d2a)) (q (w 0x46000801100fa 0x2ea2009cbfd17d5 0x33c12c82c510d2 0x39c1258249041a) (w 0x1a54248826901da 0x8e13482b51516 0x8c43d886703fd 0x8e54586950922))) (q (q (w 0x112a012c2b50491 0x20f438986d70136 0xd34293834f06a2 0x834020813d0006) (w 0x94c15a824b058a 0x16bc3058025049e 0x26745e187290046 0x124407680e70c3e)) (q (w 0x9a40788a8b0d2a 0x3344ee87708007 0x196a011c8670f26 0x245c01180030026) (w 0x36c07080f10922 0x147c54582690d2a 0x1841bb80010022 0x464ae8d1a8007))))) (q (q (q (q (w 0x1ca43fe886d1a05 0x94c16682c50566 0x182c3c38bc3049e 0x442948d1b0ace) (w 0x4e00182ff0002 0x2302011c2a9122d 0xeb400b813b0892 0x1b8c34a871b007e)) (q (w 0x2a2c17882c9058a 0x5e12c82890ca6 0x9a454586950049 0x25c2013c67504b2) (w 0x9c03980318746 0xbfc00080030a0e 0xbfc01180278026 0x5e1668016806f))) (q (q (w 0x429480370cea 0xde013891705fe 0xb34430832b02c9 0x11454589410d6e) (w 0x9c48b80f1006e 0x400182ff0026 0x144c2f6400380c2 0x4e09686f91752)) (q (w 0x346c3c38259027d 0x80458d85ce804f 0x183c02e82490562 0x1bc12c82890b06) (w 0x2f0c3948a8b0d2a 0x9c3de87d70fa2 0x9e00080030a52 0x924125821d0095)))) (q (q (q (w 0x92c15b85d2806f 0x272428782010876 0x2a2c34a8acd19ae 0x25c201ccbc30e52) (w 0x218201cc039093e 0x1ad4166886d0026 0x9424881130072 0x193434a872902ea)) (q (w 0x194c5458bc301da 0x8c2b3852904d2 0xbfc01380030002 0x2e8a009c2ff00fa) (w 0x1041254027858a 0x21f443682c5056a 0x9412980ed01ce 0xb34545869504d2))) (q (q (w 0x4e17f801300fa 0x10ec2e982b7006d 0x245c6a98a190a1e 0x3c40768175007e) (w 0x1a5439480db01ce 0x2a2c5e182690c9a 0x8a012c5670ca6 0x8e012851f1aa6)) (q (w 0x1cc00080310025 0x245c00b8014804b 0x44c0b78b8d004a 0x8c03985290012) (w 0x238200ac0010026 0x14400786f106fa 0x2f7c2228834801f 0x33d4007840110be)))))))) (q (q (q (q (q (q (w 0x2448b816f002e 0x1cc00a851f1aa6 0x400985290046 0x127c2f28798801f) (w 0x25d42878b650e1a 0x132421d847117d6 0xfdc1bc8a190536 0x36c07080f1122e)) (q (w 0xc009800f04d2 0x9c44f40158002 0x1fa443180910222 0x245c516848b088a) (w 0x2e34012835d109a 0x1ca4089816f00ce 0x194c5e180210dc6 0x40018013001e))) (q (q (w 0x54043808100e6 0x1de42968970802b 0x11c454d8a26802f 0x101c4de835b06ba) (w 0x1cc2128af71302 0x197448b80f104d2 0x103c00240218a3e 0x5c4b881a90ed6)) (q (w 0x21c03d802100b6 0xc007826900e6 0x147c32e891701e2 0xddc0008013002a) (w 0xe06687628003 0xd2000c00100c1 0xd940154005810e 0x64434400f816a)))) (q (q (q (w 0x103a009c5230a4a 0x1a4000401581d2 0x1e6465387768003 0x40c28096802f) (w 0x4bc0788bc3083a 0xddc0348001005a 0x1ac000c06d00d2 0x400882c68033)) (q (w 0x8e0038a8a8043 0x152012c5530f45 0x1a450240278a32 0xb60dd8d948057) (w 0x2a2c4ae8007107d 0x401140078002 0xa4045801e8047 0x428c8459071e))) (q (q (w 0x1d4c03a87f8803f 0x2b34006835a8053 0x3600085190052 0x21cc54288a712ed) (w 0xa63e88d691a8a 0x145410e82c51655 0x2a1423386611842 0x29bc434802901e2)) (q (w 0x1f446b487f51086 0x139404f40298002 0x245c07880068063 0xd60f68762800f) (w 0x211a010c0f10041 0x9641668c971842 0x741358948806f 0xac4ee80010b2e))))) (q (q (q (q (w 0xdc014401d8032 0x4005402981e2 0x105427e400b8032 0x20443b188151012) (w 0x2c60f80291032 0x22400c801d0556 0x27744d684db122e 0x159c015810b0002)) (q (w 0x15040e38bfe8017 0x241c34681cf0402 0x10c43d18259063e 0x8440d80f5102a) (w 0x7c48b800d004e 0x3600580010a32 0xaa00cc45514b5 0x95c00b401d893a))) (q (q (w 0x169c0eb82cd128a 0xa449a8ca7183e 0x5e015810b01e2 0x225c28286d3001d) (w 0xc7c653876303da 0x204421888090f46 0x1f64407881b01ea 0x3e253802b002e)) (q (w 0x640a58cc90059 0x3c1de8051010a 0x2c006801d122e 0x1a005c5670002) (w 0x4005805f003a 0x3d40128808800f 0x1e0058007101a 0x95c006c09d1289)))) (q (q (q (w 0x2842007cc7d00f6 0x17c01584271496 0x1ec06b40178002 0x17c00b89ab001a) (w 0x3c400580070002 0x3a006c01d122e 0x245c078800d0a5a 0x2c02f802b003a)) (q (w 0xba006c0070002 0x76402983870086 0x92432a867d150e 0x24140df8641102a) (w 0xc5c16c80570cb2 0x1c8c33683030636 0x7b4612850511ca 0x27743b189f904ae))) (q (q (w 0x159c015810b0c16 0x204440c880f0fb2 0x3e07a87a30232 0x95c35f852d0ec5) (w 0x3c40d80b7063e 0x3440680f50f46 0x4005805f000e 0x1e03483770056)) (q (w 0x74c01580311421 0x17c060400b800e 0x1c00080690016 0x40cd802a8003) (w 0x1a41bb800703a6 0x21c00d80088003 0x7fc1648861058a 0x4c35f8529059a)))))) (q (q (q (w 0x241401f82f10e36 0xca003c6750fde 0x203c00140098046 0x1ec63e40038fb2) (w 0x7448b80f104d2 0x2774001802b13ba 0x2f8c63e40038056 0x2e329864d01e2)) (q (w 0x2c3ec880f0069 0xdda005ca8b122e 0x329c01540038006 0x42006c01d0016) (w 0xac00380f10a5a 0x1e00e8917001a 0x2c412c852d0ce9 0x187c3738007016e))) (q (q (w 0x3400180010056 0x22000c01d0016 0x54002400781e2 0x203c40c880d1036) (w 0x245c05780070fb2 0xc000800d003a 0x2edc0e9400186ee 0x41fa802b0002)) (w 0x6d00d2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h28 h32 h55 h59 h61 h95 h96 h97 h108 h112 h114 h124
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4015,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1023,(R (R Z2005 u111 111) u119 119),(R (R Z3013 u114 114) u124 124)⟩,⟨⟨(R u23 Z314 23),Z4162,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1256,Z2170,Z3498⟩,⟨Z548,(R Z1498 u125 125),(R u63 Z2401 63),Z3789⟩,⟨Z761,(R Z1794 u97 97),(R (R Z2752 u119 119) u125 125),Z3921⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4055,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1083 18),Z2043,(R (R Z3225 u125 125) u128 128)⟩,⟨Z372,(R u18 Z1293 18),(R u112 (R u108 Z2262 108) 112),Z3582⟩,⟨Z630,Z1532,(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨(R u112 Z812 112),Z1852,Z2789,Z3942⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4109,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u23 Z1135 23),Z2070,Z3323⟩,⟨(R u65 Z440 65),(R u95 Z1384 95),(R (R Z2326 u111 111) u125 125),Z3639⟩,⟨Z659,(R u32 (R u28 Z1623 28) 32),(R (R Z2642 u119 119) u123 123),Z3873⟩,⟨(R u82 Z901 82),Z1894,(R (R Z2909 u119 119) u128 128),Z3964⟩⟩,⟨⟨⟨Z249,(R Z4131 u124 124),Z249,Z249⟩,(R u32 Z1199 32),(R Z2111 u97 97),Z3445⟩,⟨Z518,Z1452,Z2362,Z3721⟩,⟨Z720,Z1752,Z2692,Z3899⟩,⟨Z953,(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4038,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u23 Z1037 23),(R (R Z2010 u111 111) u119 119),(R (R Z3092 u44 44) u59 59)⟩,⟨⟨Z318,Z4166,Z318,Z318⟩,Z1265,(R (R Z2195 u44 44) u59 59),Z3521⟩,⟨Z560,(R u32 Z1503 32),(R u112 Z2476 112),Z3800⟩,⟨Z779,(R u34 Z1800 34),Z2757,Z3928⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4061,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1103 82),Z2047,(R u63 Z3235 63)⟩,⟨Z401,(R u82 Z1319 82),Z2281,Z3595⟩,⟨Z634,Z1536,Z2594,Z3837⟩,⟨(R u112 Z821 112),Z1872,(R Z2802 u114 114),Z3949⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4113,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2080,Z3333⟩,⟨(R u65 Z447 65),(R u32 (R u28 Z1399 28) 32),Z2336,Z3665⟩,⟨Z667,(R u34 (R u1 Z1666 1) 34),Z2652,Z3879⟩,⟨(R u82 Z907 82),(R Z1903 u97 97),Z2921,Z3971⟩⟩,⟨⟨⟨Z287,Z4145,Z287,Z287⟩,Z1227,Z2117,Z3462⟩,⟨Z525,(R (R Z1469 u31 31) u61 61),(R u112 Z2367 112),Z3737⟩,⟨Z725,Z1765,Z2710,Z3907⟩,⟨Z970,(R u98 Z1948 98),Z2969,Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4044,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1048,Z2017,Z3197⟩,⟨Z333,Z1277,(R u108 Z2205 108),Z3540⟩,⟨(R Z612 u92 92),Z1508,Z2499,Z3809⟩,⟨(R u32 Z789 32),(R u108 (R u98 Z1827 98) 108),Z2776,Z3934⟩⟩,⟨⟨⟨Z172,Z4083,Z172,Z172⟩,(R u82 Z1113 82),(R u112 Z2054 112),(R u63 (R u32 Z3268 32) 63)⟩,⟨Z405,(R u28 Z1343 28),(R Z2300 u61 61),Z3615⟩,⟨Z650,(R Z1548 u96 96),(R (R Z2615 u55 55) u59 59),Z3849⟩,⟨(R u18 (R u1 Z838 1) 18),Z1880,Z2872,Z3955⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4119,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u23 Z1186 23),Z2093,Z3341⟩,⟨Z455,(R u28 Z1404 28),Z2349,Z3686⟩,⟨Z675,(R u34 Z1726 34),Z2656,Z3883⟩,⟨(R u23 Z922 23),(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61),Z3977⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4153,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1236,(R u108 (R u98 Z2145 98) 108),Z3467⟩,⟨Z531,(R u95 Z1474 95),(R u112 Z2371 112),Z3756⟩,⟨Z739,Z1778,(R (R Z2726 u55 55) u61 61),Z3913⟩,⟨(R u18 Z983 18),Z1958,Z2978,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4048 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1070 u87 87),(R u112 Z2039 112),(R Z3201 u61 61)⟩,⟨(R Z347 u87 87),Z1285,(R u108 Z2253 108),Z3559⟩,⟨Z622,(R u32 Z1513 32),Z2525,Z3823⟩,⟨Z804,(R u98 Z1837 98),Z2782,(R Z3938 u124 124)⟩⟩,⟨⟨⟨Z185,Z4103,Z185,Z185⟩,(R u82 Z1120 82),Z2060,Z3317⟩,⟨(R u1 Z421 1),(R (R Z1367 u31 31) u59 59),Z2320,Z3620⟩,⟨Z654,(R u127 (R u95 Z1598 95) 127),Z2623,Z3861⟩,⟨(R u82 (R u65 Z864 65) 82),Z1887,(R Z2884 u55 55),(R Z3959 u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4123,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 (R u23 Z1191 23) 32),Z2102,Z3395⟩,⟨(R Z511 u66 66),(R u32 (R u28 Z1412 28) 32),(R u112 Z2357 112),Z3706⟩,⟨Z700,(R u98 Z1739 98),Z2671,Z3895⟩,⟨(R u23 Z936 23),(R u34 Z1924 34),(R (R Z2959 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨Z307,Z4157,Z307,Z307⟩,Z1247,(R u108 (R u98 Z2154 98) 108),Z3491⟩,⟨Z539,Z1479,(R u63 Z2394 63),Z3773⟩,⟨(R Z750 u31 31),Z1789,(R (R Z2747 u119 119) u125 125),Z3917⟩,⟨(R u82 Z1000 82),(R Z1983 u55 55),Z2997,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4016,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u23 Z1025 23),(R Z2006 u111 111),(R (R Z3015 u114 114) u124 124)⟩,⟨⟨Z315,(R Z4163 u124 124),Z315,Z315⟩,Z1259,Z2185,Z3500⟩,⟨Z551,Z1500,(R u63 Z2402 63),Z3793⟩,⟨(R Z772 u111 111),(R Z1795 u97 97),Z2753,Z3923⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4057,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1087 18),Z2044,(R (R Z3226 u125 125) u128 128)⟩,⟨Z374,(R u28 (R u18 Z1299 18) 28),(R u112 (R u108 Z2267 108) 112),Z3589⟩,⟨Z631,Z1533,(R u34 (R u18 Z2557 18) 34),Z3832⟩,⟨Z814,Z1854,Z2793,Z3944⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4110,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u23 Z1141 23),Z2074,Z3325⟩,⟨(R u65 Z441 65),(R (R Z1391 u92 92) u123 123),(R (R Z2328 u111 111) u125 125),Z3641⟩,⟨Z663,(R u32 (R u28 Z1624 28) 32),(R (R Z2645 u119 119) u123 123),Z3874⟩,⟨(R u82 Z902 82),Z1898,(R (R Z2910 u119 119) u128 128),Z3965⟩⟩,⟨⟨⟨Z261,Z4132,Z261,Z261⟩,(R u32 Z1200 32),(R Z2112 u97 97),Z3451⟩,⟨Z519,Z1453,Z2363,Z3722⟩,⟨Z721,Z1754,(R (R Z2697 u114 114) u124 124),Z3901⟩,⟨Z963,(R u98 Z1942 98),Z2965,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4039,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z1038 23),Z2011,Z3177⟩,⟨⟨(R u23 Z319 23),(R Z4167 u124 124),(R u23 Z319 23),(R u23 Z319 23)⟩,Z1268,(R Z2196 u59 59),Z3524⟩,⟨Z565,(R u32 Z1504 32),(R u112 (R u108 Z2479 108) 112),Z3801⟩,⟨(R u32 Z780 32),(R u34 Z1802 34),Z2762,Z3929⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4063 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1107 82),(R u112 Z2051 112),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z402,(R u82 Z1323 82),Z2294,Z3596⟩,⟨Z643,Z1545,Z2597,Z3841⟩,⟨(R Z824 u96 96),Z1874,(R Z2804 u114 114),Z3950⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4114,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2086,Z3335⟩,⟨(R u65 Z449 65),(R u32 (R u28 Z1400 28) 32),Z2337,Z3670⟩,⟨Z668,(R u34 (R u1 Z1668 1) 34),Z2653,Z3880⟩,⟨(R u82 Z910 82),Z1905,Z2922,Z3973⟩⟩,⟨⟨⟨Z288,Z4147,Z288,Z288⟩,(R (R Z1229 u87 87) u96 96),(R u34 Z2122 34),Z3463⟩,⟨Z528,(R (R Z1470 u31 31) u61 61),(R u112 Z2368 112),Z3739⟩,⟨Z726,Z1766,(R (R Z2721 u55 55) u61 61),Z3908⟩,⟨(R u18 Z971 18),(R u98 Z1949 98),Z2971,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4045,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1058,Z2018,(R Z3198 u61 61)⟩,⟨Z335,Z1280,Z2211,Z3542⟩,⟨Z618,Z1509,Z2511,Z3810⟩,⟨(R u32 Z791 32),(R u98 Z1828 98),Z2778,Z3935⟩⟩,⟨⟨⟨Z173,Z4095,Z173,Z173⟩,(R u82 Z1114 82),(R u112 Z2055 112),(R u63 Z3269 63)⟩,⟨Z406,(R u28 Z1344 28),(R Z2302 u61 61),Z3616⟩,⟨Z651,(R Z1552 u96 96),(R (R Z2616 u55 55) u59 59),Z3854⟩,⟨(R u18 (R u1 Z840 1) 18),Z1881,(R Z2880 u55 55),Z3956⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4120,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 (R u23 Z1187 23) 32),Z2094,Z3349⟩,⟨(R Z483 u2 2),(R u32 (R u28 Z1406 28) 32),(R Z2351 u48 48),Z3688⟩,⟨Z692,(R u34 (R Z1729 u2 2) 34),Z2664,Z3884⟩,⟨(R u23 Z924 23),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61),Z3978⟩⟩,⟨⟨⟨Z300,Z4154,Z300,Z300⟩,Z1239,(R u98 Z2148 98),Z3473⟩,⟨Z532,(R u95 Z1475 95),Z2374,Z3763⟩,⟨(R Z747 u31 31),Z1779,Z2732,Z3914⟩,⟨(R u28 (R u18 Z985 18) 28),Z1971,Z2989,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4049,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,Z2040,Z3220⟩,⟨(R Z349 u87 87),Z1286,(R u112 (R u108 Z2254 108) 112),Z3560⟩,⟨Z624,(R u32 Z1514 32),(R (R Z2537 u97 97) u114 114),Z3826⟩,⟨(R u112 Z807 112),(R u108 (R u98 Z1839 98) 108),Z2783,Z3939⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4104,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1121 82),Z2064,Z3318⟩,⟨(R u1 Z423 1),(R u95 Z1378 95),(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨Z656,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2624,Z3864⟩,⟨(R u82 (R u65 Z866 65) 82),Z1888,Z2897,Z3960⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4125,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u23 Z1192 23),Z2103,Z3415⟩,⟨Z512,(R u32 (R u28 Z1413 28) 32),(R u112 Z2358 112),Z3716⟩,⟨Z703,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2673,Z3896⟩,⟨Z937,(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4158,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1248,(R u108 (R u98 Z2157 98) 108),Z3493⟩,⟨Z541,Z1481,(R u63 Z2396 63),Z3774⟩,⟨Z752,Z1790,(R (R Z2748 u119 119) u125 125),Z3918⟩,⟨(R u82 Z1008 82),(R Z1984 u55 55),Z2998,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4034,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u23 Z1027 23),(R (R Z2008 u111 111) u119 119),(R (R Z3017 u114 114) u124 124)⟩,⟨⟨(R u23 Z316 23),Z4164,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1260,(R (R Z2191 u44 44) u59 59),Z3505⟩,⟨Z554,(R u32 Z1501 32),(R u112 (R u108 Z2472 108) 112),Z3797⟩,⟨Z777,(R Z1796 u97 97),Z2755,Z3924⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4059,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1089 18),(R u112 Z2045 112),(R (R Z3227 u125 125) u128 128)⟩,⟨Z385,(R u28 (R u18 Z1303 18) 28),(R (R u108 Z2273 108) u124 124),Z3591⟩,⟨Z632,Z1534,(R u34 (R u18 Z2560 18) 34),Z3833⟩,⟨(R u112 Z816 112),Z1866,Z2794,Z3945⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4111,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2076,Z3327⟩,⟨(R u65 Z443 65),(R u32 (R u28 Z1395 28) 32),Z2329,Z3644⟩,⟨Z664,(R u32 (R Z1630 u31 31) 32),(R (R Z2646 u119 119) u123 123),Z3875⟩,⟨(R u82 Z903 82),(R Z1900 u97 97),(R Z2911 u128 128),Z3969⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4141,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u32 Z1202 32),(R Z2114 u97 97),Z3452⟩,⟨Z522,Z1455,Z2364,Z3733⟩,⟨Z722,Z1763,(R (R Z2699 u114 114) u124 124),Z3902⟩,⟨(R Z964 u87 87),(R u98 Z1943 98),Z2966,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4040,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u23 Z1039 23),Z2014,Z3194⟩,⟨(R u23 Z320 23),Z1273,(R u108 Z2198 108),Z3536⟩,⟨(R u28 Z568 28),Z1506,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3803⟩,⟨(R u32 Z783 32),(R u34 Z1811 34),Z2767,Z3930⟩⟩,⟨⟨⟨Z139,Z4064,Z139,Z139⟩,(R u82 Z1108 82),(R u112 Z2052 112),(R u63 Z3265 63)⟩,⟨Z403,(R u82 Z1332 82),(R Z2297 u61 61),Z3613⟩,⟨Z645,Z1546,Z2604,Z3847⟩,⟨(R u18 (R u1 Z833 1) 18),Z1875,(R Z2805 u114 114),Z3951⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4116,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1182,Z2088,Z3337⟩,⟨(R u65 Z450 65),(R u32 (R u28 Z1401 28) 32),Z2339,Z3680⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),Z2654,Z3881⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61),Z3975⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4149 u124 124),(R Z294 u66 66),(R Z294 u66 66)⟩,(R (R Z1230 u87 87) u96 96),(R u34 Z2125 34),Z3464⟩,⟨Z529,(R (R Z1471 u31 31) u61 61),(R u112 Z2369 112),Z3742⟩,⟨Z729,Z1768,(R (R Z2722 u55 55) u61 61),Z3910⟩,⟨(R u28 (R u18 Z972 18) 28),(R u98 Z1950 98),Z2972,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4046,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1059,Z2021,(R Z3199 u61 61)⟩,⟨Z341,Z1282,(R (R Z2222 u111 111) u123 123),Z3543⟩,⟨Z619,Z1510,Z2512,Z3813⟩,⟨(R u32 Z794 32),(R u98 Z1829 98),Z2779,Z3936⟩⟩,⟨⟨⟨Z175,Z4097,Z175,Z175⟩,(R u82 Z1115 82),Z2056,(R u63 (R u32 Z3271 32) 63)⟩,⟨(R u1 Z417 1),(R u28 Z1349 28),Z2307,Z3617⟩,⟨Z652,(R u127 (R u95 Z1592 95) 127),(R (R Z2619 u55 55) u59 59),Z3858⟩,⟨(R u82 (R u65 Z859 65) 82),Z1882,(R Z2881 u55 55),Z3957⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4121,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u23 Z1189 23),Z2096,Z3357⟩,⟨Z486,(R u32 (R u28 Z1407 28) 32),(R Z2355 u48 48),Z3696⟩,⟨Z694,(R u98 Z1735 98),Z2665,Z3885⟩,⟨(R u23 Z934 23),(R u34 Z1917 34),Z2946,(R Z3979 u124 124)⟩⟩,⟨⟨⟨Z302,Z4155,Z302,Z302⟩,Z1242,(R u98 Z2151 98),Z3488⟩,⟨Z533,(R u95 Z1476 95),Z2375,Z3765⟩,⟨(R Z748 u31 31),Z1780,Z2736,Z3915⟩,⟨(R u82 Z997 82),(R Z1979 u55 55),Z2990,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4053,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1077 18),Z2041,Z3222⟩,⟨Z353,Z1288,(R u112 (R u108 Z2256 108) 112),Z3575⟩,⟨Z626,(R u32 Z1515 32),(R (R Z2538 u97 97) u114 114),Z3828⟩,⟨Z808,(R u108 (R u98 Z1840 98) 108),Z2787,Z3940⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4106,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u23 Z1130 23),Z2065,Z3319⟩,⟨(R u1 Z424 1),(R u95 Z1379 95),(R Z2324 u111 111),Z3635⟩,⟨Z657,(R u32 (R u28 Z1617 28) 32),Z2636,Z3866⟩,⟨(R u18 Z890 18),Z1892,(R (R Z2906 u119 119) u128 128),Z3961⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4127,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1196 32),Z2106,Z3424⟩,⟨Z516,(R u28 Z1418 28),(R u112 Z2359 112),Z3718⟩,⟨Z718,Z1746,Z2679,Z3897⟩,⟨Z941,(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨Z309,(R Z4160 u124 124),Z309,Z309⟩,Z1251,(R u98 Z2160 98),Z3495⟩,⟨Z542,(R u95 Z1485 95),(R u63 Z2398 63),Z3784⟩,⟨(R u95 Z753 95),Z1791,(R Z2749 u119 119),Z3919⟩,⟨(R u82 Z1009 82),Z1985,Z3001,(R Z4013 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,(R (R Z2009 u111 111) u119 119),(R u28 Z3086 28)⟩,⟨⟨(R u23 Z317 23),(R Z4165 u124 124),(R u23 Z317 23),(R u23 Z317 23)⟩,Z1264,(R (R Z2193 u44 44) u59 59),Z3517⟩,⟨Z558,(R u32 Z1502 32),(R u112 (R u108 Z2474 108) 112),Z3799⟩,⟨Z778,Z1799,Z2756,Z3926⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4060,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1094 18),(R u112 Z2046 112),(R Z3229 u128 128)⟩,⟨Z387,(R u18 Z1306 18),Z2276,Z3594⟩,⟨Z633,Z1535,(R u34 (R u18 Z2561 18) 34),Z3835⟩,⟨(R u112 Z818 112),Z1867,Z2799,Z3947⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4112 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2077,Z3328⟩,⟨(R u65 Z446 65),(R u28 Z1398 28),Z2335,Z3651⟩,⟨Z665,(R u34 (R u1 Z1663 1) 34),Z2647,Z3876⟩,⟨(R u82 Z906 82),(R Z1901 u97 97),Z2912,Z3970⟩⟩,⟨⟨⟨Z275,Z4143,Z275,Z275⟩,Z1224,(R Z2115 u97 97),Z3460⟩,⟨Z524,Z1464,Z2365,Z3735⟩,⟨Z724,Z1764,Z2700,Z3906⟩,⟨(R Z966 u87 87),(R u98 Z1944 98),Z2968,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1043,Z2015,Z3195⟩,⟨Z330,Z1274,(R u108 Z2200 108),Z3538⟩,⟨(R u108 Z606 108),Z1507,Z2488,Z3806⟩,⟨(R u32 Z785 32),(R u98 Z1826 98),Z2768,Z3932⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4081,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1109 82),Z2053,(R u63 Z3266 63)⟩,⟨Z404,Z1341,(R Z2299 u61 61),Z3614⟩,⟨Z648,(R Z1547 u96 96),Z2610,Z3848⟩,⟨(R u18 (R u1 Z836 1) 18),Z1877,Z2859,Z3953⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4118,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 (R u23 Z1184 23) 32),Z2091,Z3339⟩,⟨(R u65 Z452 65),(R u28 Z1403 28),Z2348,Z3684⟩,⟨Z674,(R u34 Z1724 34),Z2655,Z3882⟩,⟨Z917,(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61),Z3976⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4151,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1235,(R u34 Z2134 34),Z3465⟩,⟨Z530,(R (R Z1473 u31 31) u61 61),(R u112 Z2370 112),Z3745⟩,⟨Z735,Z1777,(R (R Z2724 u55 55) u61 61),Z3912⟩,⟨(R u28 (R u18 Z981 18) 28),Z1955,Z2977,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4047,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1069,(R Z2033 u48 48),(R Z3200 u61 61)⟩,⟨Z344,Z1283,(R u112 (R u108 Z2250 108) 112),Z3553⟩,⟨Z621,(R u32 Z1512 32),Z2513,Z3817⟩,⟨(R Z799 u48 48),(R u108 (R u98 Z1836 98) 108),Z2781,Z3937⟩⟩,⟨⟨⟨Z184,(R Z4099 u124 124),Z184,Z184⟩,(R u82 Z1119 82),(R u112 Z2057 112),(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u1 Z420 1),Z1355,Z2311,Z3619⟩,⟨Z653,(R u127 (R u95 Z1595 95) 127),(R (R Z2620 u55 55) u59 59),Z3860⟩,⟨(R u82 (R u65 Z862 65) 82),Z1886,(R Z2883 u55 55),Z3958⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4122 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 (R u23 Z1190 23) 32),Z2097,Z3375⟩,⟨(R Z509 u66 66),(R u32 (R u28 Z1411 28) 32),(R u112 Z2356 112),Z3703⟩,⟨Z695,(R u98 Z1736 98),Z2670,Z3886⟩,⟨(R u23 Z935 23),(R u34 Z1922 34),Z2958,Z3980⟩⟩,⟨⟨⟨Z305,(R Z4156 u124 124),Z305,Z305⟩,Z1245,(R u98 Z2152 98),Z3489⟩,⟨Z536,Z1478,Z2380,Z3771⟩,⟨(R Z749 u31 31),Z1782,Z2745,(R Z3916 u124 124)⟩,⟨(R u82 Z999 82),(R Z1982 u55 55),Z2991,Z4010⟩⟩⟩,⟨⟨⟨⟨Z113,Z4054,Z113,Z113⟩,(R u18 Z1081 18),(R u112 Z2042 112),(R (R Z3224 u125 125) u128 128)⟩,⟨Z356,(R u28 (R u18 Z1290 18) 28),(R u108 Z2258 108),Z3579⟩,⟨Z628,(R u32 Z1516 32),(R (R Z2539 u97 97) u114 114),Z3829⟩,⟨(R u112 Z810 112),(R u98 Z1841 98),Z2788,Z3941⟩⟩,⟨⟨⟨Z194,Z4108,Z194,Z194⟩,(R u23 Z1132 23),Z2067,Z3321⟩,⟨(R u1 Z426 1),Z1381,(R (R Z2325 u111 111) u125 125),Z3637⟩,⟨Z658,(R u32 (R u28 Z1618 28) 32),(R (R Z2641 u119 119) u123 123),Z3868⟩,⟨(R u18 (R Z900 u2 2) 18),Z1893,(R (R Z2907 u119 119) u128 128),Z3962⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4129,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1197 32),Z2109,Z3427⟩,⟨Z517,Z1447,Z2361,Z3719⟩,⟨Z719,Z1751,Z2680,Z3898⟩,⟨Z952,(R u98 Z1937 98),(R Z2963 u125 125),Z3986⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4161,(R u23 Z310 23),(R u23 Z310 23)⟩,Z1254,(R u98 Z2163 98),Z3496⟩,⟨Z546,Z1490,(R u63 Z2399 63),Z3787⟩,⟨(R u95 Z758 95),Z1792,(R (R Z2750 u119 119) u125 125),Z3920⟩,⟨(R Z1021 u92 92),Z1997,Z3010,(R Z4014 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
