import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16107044899) (lf 90119) (lf 90119)) (lf 3691307015) (lf 62127843418129) (lf 68727329366077)) (node (node (lf 43432789794827) (lf 131957099724906) (lf 43432789794827) (lf 43432789794827)) (lf 3959873587) (lf 1761433) (lf 3457327)) (node (lf 47832446984199) (lf 1548349) (lf 106993846205060452603936802) (lf 3457383)) (node (lf 6936696433977169445004) (lf 1646791) (lf 62129722466349) (lf 126453501706256))) (node (node (node (lf 13355786375) (lf 138550679928886) (lf 13355786375) (lf 13355786375)) (lf 15637815465) (lf 14027399313) (lf 8658034801)) (node (lf 10035389081661512728588) (lf 12416622771) (lf 12765570287955625001034) (lf 3522875)) (node (lf 10330428900450345598984) (lf 139100906021037) (lf 128108608643271) (lf 3375473)) (node (lf 88521357615255) (lf 120410416455883) (lf 1135039063399170220) (lf 126454038577176))) (node (node (node (lf 1138699) (lf 16643981379) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 117661972979858) (lf 3383707)) (node (lf 5570256915) (lf 1515577) (lf 68725718491165) (lf 3342663)) (node (lf 50031738740763) (lf 175930450837536) (lf 108807751488355205353373736) (lf 3408249)) (node (lf 10625473221738958618640) (lf 7315529805) (lf 6644457523) (lf 128653330300956))) (node (node (node (lf 13624500363) (lf 138552827412566) (lf 13624500363) (lf 13624500363)) (lf 2886000655) (lf 52232641470487) (lf 3244321)) (node (lf 99516339658901) (lf 1116994424628740264) (lf 16980353181) (lf 3359067)) (node (lf 102815008776331) (lf 98530627489893313900199942) (lf 1630361895557480490) (lf 3441023)) (node (lf 1400995) (lf 43435743043599) (lf 139104933028021) (lf 136350046027806)))) (node (node (node (node (lf 1335431) (lf 16912449571) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 132505178595533) (lf 14020102025498824769596)) (node (node (lf 5301723143) (lf 138554572243056) (lf 5301723143) (lf 5301723143)) (lf 100617462112403) (lf 2040021) (lf 3277107)) (node (lf 118207768879251) (lf 8389107771) (lf 860261) (lf 3309929)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 139104396091627) (lf 138548129792016))) (node (node (node (lf 11208417415) (lf 119859250413626) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 1728595) (lf 3187075)) (node (lf 97317584773261) (lf 16443154581) (lf 121510733439179) (lf 3440961)) (node (lf 6789122479188201341064) (lf 851282596235411612) (lf 127558852591782) (lf 3539313)) (node (lf 720663361889681550) (lf 120410282221707) (lf 1657395039200706640) (lf 138548666662936))) (node (node (node (lf 2885902347) (lf 13825253454) (lf 2885902347) (lf 2885902347)) (lf 7315234829) (lf 7852433491) (lf 3490073)) (node (lf 14161191059) (lf 8120639543) (lf 14832853197) (lf 3440975)) (node (lf 85232590957988797898440714) (lf 811075) (lf 136904835915977) (lf 3539321)) (node (lf 10805829785) (lf 15906480331) (lf 203416228479026) (lf 10603487262))) (node (node (node (lf 112710479126669) (lf 131956025983066) (lf 112710479126669) (lf 112710479126669)) (lf 166029074677774) (lf 1540278906820018198) (lf 3227941)) (node (lf 30238247673875) (lf 1531963) (lf 6376087639) (lf 3490139)) (node (lf 120409073868939) (lf 127008023109831) (lf 129758144512170) (lf 83572547584016)) (node (lf 10773348927599370633250) (lf 12322848423038629232654) (lf 138554908508340) (lf 12482723875)))) (node (node (node (node (lf 89070240874630) (lf 113261912113206) (lf 89070240874630) (lf 89070240874630)) (lf 3825541159) (lf 114912858284177) (lf 139104597278908)) (node (lf 113810124972175) (lf 837768498751226002) (lf 1646745) (lf 3473719)) (node (lf 118209782145171) (lf 4094074909) (lf 57731273482311) (lf 3441003)) (node (lf 18144022454287) (lf 1663051) (lf 139104127639725) (lf 10939990040))) (node (node (node (lf 40133852274697) (lf 131953878499386) (lf 40133852274697) (lf 40133852274697)) (lf 3959775243) (lf 50033618214931) (lf 3293443)) (node (lf 7674638256168252850312) (lf 31339772698647) (lf 120960977617050) (lf 3547567)) (node (lf 50029859676187) (lf 1532063) (lf 62129454243913) (lf 3473779)) (node (lf 2214846493) (lf 129207314768011) (lf 132506990739664) (lf 100066027552796))) (node (node (node (lf 10403029131) (lf 136353267253326) (lf 10403029131) (lf 10403029131)) (lf 11611234445) (lf 14832804051) (lf 3391773)) (node (lf 14161240211) (lf 8120639541) (lf 121510733455517) (lf 3342673)) (node (lf 120407194837147) (lf 1745101) (lf 1117020816129196200) (lf 3391869)) (node (lf 10805813393) (lf 14027432077) (lf 8121131061) (lf 10603749406))) (node (node (node (lf 1171471) (lf 15704342629) (lf 1171471) (lf 1171471)) (lf 131953275011240) (lf 14430134423) (lf 3162407)) (node (lf 30238247673863) (lf 1414163272303001642) (lf 6376054815) (lf 3514795)) (node (lf 8043618172539877081226) (lf 963883583378350214) (lf 129207784521898) (lf 10939924496)) (node (lf 1417385) (lf 936862535504150670) (lf 13872528070710125199416) (lf 14362001443)))) (node (node (node (node (lf 4764852231) (lf 126456051843126) (lf 4764852231) (lf 4764852231)) (lf 12416524455) (lf 16174948557) (lf 25636634718)) (node (lf 927820697673220230) (lf 7852171315) (lf 1794139) (lf 3391803)) (node (lf 7896026202252887867526) (lf 8389107741) (lf 1612345848116297798) (lf 3244397)) (node (lf 10551960966121102983190) (lf 58829979607051) (lf 132507057627309) (lf 113259898847256))) (node (node (node (lf 110511187435657) (lf 14362001475) (lf 110511187435657) (lf 110511187435657)) (lf 90068884532266470469812234) (lf 118211795902611) (lf 3449251)) (node (lf 1812127763) (lf 1396146674501730326) (lf 68725718605909) (lf 3260741)) (node (lf 32437673615379) (lf 175925887434784) (lf 66528037642313) (lf 3309941)) (node (lf 18143888220177) (lf 1679437) (lf 1085497268139327664) (lf 117658213859356))) (node (node (node (lf 11476787339) (lf 126458199326806) (lf 11476787339) (lf 11476787339)) (lf 15906250925) (lf 2007253) (lf 3473695)) (node (lf 29139004497941) (lf 136901614297269) (lf 16980353237) (lf 3424599)) (node (lf 120407060603019) (lf 56630151028807) (lf 58830516477995) (lf 3539325)) (node (lf 352291) (lf 8707854109071898132620) (lf 68727597867093) (lf 10604027934))) (node (node (node (lf 2080514063) (lf 128658296356966) (lf 2080514063) (lf 2080514063)) (lf 32439284441139) (lf 16711868629) (lf 3391789)) (node (lf 47832446984211) (lf 12685107371) (lf 1712289) (lf 3342691)) (node (lf 51129237020685) (lf 5436416071) (lf 62129722712109) (lf 113259361976336)) (node (lf 1368103) (lf 1712209) (lf 16712016057) (lf 15435874339))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16107462768) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6912663591) (lf 12396716465226540220488) (lf 68726792364093)) (node (node (lf 5301723147) (lf 136355146301546) (lf 5301723147) (lf 5301723147)) (lf 3691405331) (lf 16711868617) (lf 3506479)) (node (lf 84022336846697872777953286) (lf 4094124085) (lf 15436898466) (lf 3506535)) (node (lf 8117288054694580748428) (lf 15638012103) (lf 110016382146554406048989228) (lf 128652524994576))) (node (node (node (lf 10134610055) (lf 12482797626) (lf 10134610055) (lf 10134610055)) (lf 12416524425) (lf 132505178546321) (lf 1056889)) (node (lf 114908697059469) (lf 12685058227) (lf 12765570287955625000986) (lf 3350935)) (node (lf 10268876937) (lf 139100906021021) (lf 127558852821190) (lf 3441009)) (node (lf 88521357615247) (lf 129206509478091) (lf 1974385) (lf 128653061865496))) (node (node (node (lf 1812062219) (lf 16912449603) (lf 1812062219) (lf 1812062219)) (lf 4094009387) (lf 119860996235410) (lf 3457297)) (node (lf 5570453523) (lf 3825655861) (lf 12839352759550854397980) (lf 3244363)) (node (lf 50031738707987) (lf 581699) (lf 136905372803303) (lf 3424633)) (node (lf 88521357631641) (lf 7315628109) (lf 203417436569682) (lf 131951865233436))) (node (node (node (lf 15944059559947) (lf 14630559834) (lf 15944059559947) (lf 15944059559947)) (lf 20267221030) (lf 47834326425623) (lf 3293473)) (node (lf 954862087250813074) (lf 1116994424628740248) (lf 139103053717661) (lf 3391835)) (node (lf 120407194820747) (lf 118211393167559) (lf 130307900334283) (lf 3473791)) (node (lf 1466531) (lf 12322848423588720623686) (lf 139104664330421) (lf 138549069316126)))) (node (node (node (node (lf 1204363) (lf 16912769148) (lf 1204363) (lf 1204363)) (lf 127005875298439) (lf 114912858316945) (lf 14020102025498287898684)) (node (node (lf 5301854223) (lf 138555109113976) (lf 5301854223) (lf 5301854223)) (lf 102816619585683) (lf 1745049) (lf 3359031)) (node (lf 87421443301511) (lf 68723570860085) (lf 893029) (lf 3342697)) (node (lf 8117414157133615890572) (lf 1908937) (lf 132507057873101) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 12483076154) (lf 13356032135) (lf 13356032135)) (lf 3959791659) (lf 5839167571) (lf 3195139)) (node (lf 7674566190327676371080) (lf 1499191) (lf 120410684874907) (lf 3473729)) (node (lf 1269787) (lf 1135011022429913260) (lf 127008761233574) (lf 3359091)) (node (lf 1318945) (lf 129207314800843) (lf 1657395039200673872) (lf 86871887822876))) (node (node (node (lf 5033385995) (lf 126457662455886) (lf 5033385995) (lf 5033385995)) (lf 11068532865973856059404) (lf 7852499029) (lf 3522841)) (node (lf 12013723795) (lf 66524279136297) (lf 16980353243) (lf 3457359)) (node (lf 87421711769747) (lf 11953940565911115726914) (lf 136904835915945) (lf 3187075)) (node (lf 10805829777) (lf 13758980237) (lf 2007157) (lf 10940039198))) (node (node (node (lf 774704907479523466) (lf 136354072559706) (lf 774704907479523466) (lf 774704907479523466)) (lf 132503030833297) (lf 1540282755446259734) (lf 3260709)) (node (lf 47830433718291) (lf 33539064487979) (lf 6376087631) (lf 3178845)) (node (lf 6862900449933387776138) (lf 118211393151111) (lf 1062978719843958954) (lf 85771570872336)) (node (lf 1384611) (lf 114912858300615) (lf 2039929) (lf 12483584058)))) (node (node (node (node (lf 1006706695) (lf 117659958689846) (lf 1006706695) (lf 1006706695)) (lf 7046766631) (lf 16174948559) (lf 139104060407996)) (node (lf 113810124955787) (lf 1482805) (lf 2039961) (lf 3506487)) (node (lf 118208171532423) (lf 8389107765) (lf 57731273482279) (lf 3457387)) (node (lf 18144022421519) (lf 50033081294923) (lf 130307900154029) (lf 100065759117336))) (node (node (node (lf 84122371432583) (lf 136351925076026) (lf 84122371432583) (lf 84122371432583)) (lf 7181131819) (lf 5839151123) (lf 3326211)) (node (lf 7674638256168252833928) (lf 30239992635415) (lf 120960977551514) (lf 3178821)) (node (lf 32437539397651) (lf 1499295) (lf 62129454243881) (lf 3506547)) (node (lf 18144022437905) (lf 981897982156300426) (lf 132506990739632) (lf 102265050841116))) (node (node (node (lf 11476770955) (lf 138552290541646) (lf 11476770955) (lf 11476770955)) (lf 15906218155) (lf 16443416787) (lf 3359007)) (node (lf 14161436819) (lf 3825541145) (lf 139103053766861) (lf 3342675)) (node (lf 102814874558611) (lf 14228750536) (lf 1117024664621220008) (lf 3416479)) (node (lf 10805780625) (lf 15906611405) (lf 8389566549) (lf 113260301500446))) (node (node (node (lf 1140973579) (lf 16107044965) (lf 1140973579) (lf 1140973579)) (lf 131953275011216) (lf 14430036119) (lf 3162411)) (node (lf 47832447000599) (lf 1414163272303001626) (lf 6375989279) (lf 3162467)) (node (lf 1286173) (lf 1035941177416278150) (lf 1941613) (lf 100065222246416)) (node (lf 1482921) (lf 114363102478478) (lf 1693423836756607032) (lf 14362632278)))) (node (node (node (node (lf 2617434119) (lf 128655075131446) (lf 2617434119) (lf 2617434119)) (lf 15637749927) (lf 14027432081) (lf 8658067577)) (node (lf 927828394321764490) (lf 4094107701) (lf 51133398278219) (lf 3440955)) (node (lf 1253401) (lf 103916399665309) (lf 1612345848116297766) (lf 3309933)) (node (lf 10551960966121102983182) (lf 99739700883462732043010058) (lf 139104127393965) (lf 117657945423896))) (node (node (node (lf 900812294115631238) (lf 14630469699) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167038635) (lf 120410819158163) (lf 3482023)) (node (lf 3422740499) (lf 1396146124410372118) (lf 68725718605901) (lf 3293509)) (node (lf 50029859659795) (lf 175930450870328) (lf 66528037642281) (lf 3342709)) (node (lf 2214830105) (lf 6241755211) (lf 7852548179) (lf 119857237147676))) (node (node (node (lf 13624270987) (lf 128657222615126) (lf 13624270987) (lf 13624270987)) (lf 12684992653) (lf 1745045) (lf 3490079)) (node (lf 46731190542357) (lf 136901614297257) (lf 14832803997) (lf 3473751)) (node (lf 120409073885339) (lf 56630687948871) (lf 1630362445917470794) (lf 3359103)) (node (lf 417827) (lf 1695823) (lf 68727597867061) (lf 126454441230366))) (node (node (node (lf 43432789811215) (lf 131956831289446) (lf 43432789811215) (lf 43432789811215)) (lf 3691421747) (lf 14430150809) (lf 3359023)) (node (lf 30238650327047) (lf 12685107355) (lf 14765654176) (lf 3359079)) (node (lf 85835946946058649289785356) (lf 7047028807) (lf 68726792478765) (lf 117657408552976)) (node (lf 3691323431) (lf 62127843434573) (lf 136905574121656) (lf 15436374118))))) (node (node (node (node (node (lf 1138823) (lf 16643981347) (lf 1138823) (lf 1138823)) (lf 6912532487) (lf 12396576851988690042896) (lf 14020102025498824900700)) (node (node (lf 2080497671) (lf 138554169589866) (lf 2080497671) (lf 2080497671)) (lf 3959840787) (lf 14430052505) (lf 3522863)) (node (lf 87421443301523) (lf 4094124077) (lf 15705333922) (lf 3178857)) (node (lf 8117414157133615939732) (lf 13490512009) (lf 110016824868412175078228012) (lf 131951059927056))) (node (node (node (lf 11208351879) (lf 113262180548666) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 16174948497) (lf 1056881)) (node (lf 97316511015049) (lf 16443154611) (lf 12765570287955624935450) (lf 3375425)) (node (lf 10805780617) (lf 139100905971869) (lf 127558852821158) (lf 3457393)) (node (lf 10805829787) (lf 113813212455051) (lf 13577380161132188991568) (lf 131951596797976))) (node (node (node (lf 2885804043) (lf 117661569302606) (lf 2885804043) (lf 2885804043)) (lf 7315234859) (lf 1744981) (lf 3277079)) (node (lf 10403094675) (lf 3825655849) (lf 12839492372788570325020) (lf 3342667)) (node (lf 50031738707979) (lf 614467) (lf 132506789404873) (lf 3449251)) (node (lf 10805829789) (lf 14027432139) (lf 203417436569650) (lf 136349911810076))) (node (node (node (lf 24740957921293) (lf 126458467762266) (lf 24740957921293) (lf 24740957921293)) (lf 20267221006) (lf 1540282755446358086) (lf 3326241)) (node (lf 1237015) (lf 1116994424628641944) (lf 139103053652125) (lf 3440987)) (node (lf 120409073901723) (lf 127007486189767) (lf 130307900137643) (lf 3506559)) (node (lf 1859747) (lf 12322848423588720623630) (lf 138555110105268) (lf 12214255651)))) (node (node (node (node (lf 1335435) (lf 102266795671606) (lf 1335435) (lf 1335435)) (lf 819747502366670982) (lf 14027448521) (lf 139104597410012)) (node (lf 113809185431691) (lf 837769598330101922) (lf 16711852185) (lf 3408183)) (node (lf 118209782161559) (lf 68723570860077) (lf 958565) (lf 3359083)) (node (lf 1302559) (lf 1646729) (lf 132507057873069) (lf 86871619387416))) (node (node (node (lf 7305658333200028598407) (lf 126456320278586) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7181017131) (lf 6107603027) (lf 3227907)) (node (lf 7674638247921714299016) (lf 31339772796967) (lf 120960977617098) (lf 3506497)) (node (lf 17044376608787) (lf 1135011022027194524) (lf 1908841) (lf 3391859)) (node (lf 18144022470681) (lf 120410416439435) (lf 132507057856721) (lf 10469269532))) (node (node (node (lf 5033517067) (lf 128656685744206) (lf 5033517067) (lf 5033517067)) (lf 11879686315) (lf 7852433429) (lf 3244315)) (node (lf 14161207443) (lf 66524279136281) (lf 14832853149) (lf 3490127)) (node (lf 87421711769739) (lf 1679561) (lf 136905372803273) (lf 3219847)) (node (lf 88521223381137) (lf 14832771277) (lf 8389599349) (lf 100066161770526))) (node (node (node (lf 918828891648401546) (lf 138553095848026) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030800529) (lf 12617996332616565440534) (lf 3309861)) (node (lf 30238650343447) (lf 33539064487963) (lf 6376087583) (lf 3244381)) (node (lf 8043618172539944263826) (lf 127007486173319) (lf 129758144315562) (lf 86871082516496)) (node (lf 1417379) (lf 113813078204559) (lf 66528306077753) (lf 13825064995)))) (node (node (node (node (lf 1543626759) (lf 119858981978166) (lf 1543626759) (lf 1543626759)) (lf 7046897705) (lf 14027448465) (lf 1139544861982818492)) (node (lf 113810124955783) (lf 3825639475) (lf 16711753881) (lf 3522871)) (node (lf 118209782145159) (lf 4094009373) (lf 57731273252903) (lf 3539307)) (node (lf 17044242358287) (lf 58829979639883) (lf 139104396091597) (lf 102264782405656))) (node (node (node (lf 92918464454791) (lf 138550948364346) (lf 92918464454791) (lf 92918464454791)) (lf 7181000715) (lf 102157552558725185994768402) (lf 3350935)) (node (lf 1204243) (lf 1396146674501828646) (lf 120410617757850) (lf 3195205)) (node (lf 32437539397643) (lf 12483739806) (lf 66527500755017) (lf 3539315)) (node (lf 2214846489) (lf 1053955576194228362) (lf 132506990543024) (lf 10469531676))) (node (node (node (lf 13624254603) (lf 119861129461846) (lf 13624254603) (lf 13624254603)) (lf 12685025453) (lf 14295916693) (lf 3408159)) (node (lf 7748434236364146507923) (lf 8120639529) (lf 121510733389981) (lf 3359063)) (node (lf 120407060603027) (lf 1630279) (lf 1925227) (lf 3441021)) (node (lf 725166411895472272) (lf 14832738445) (lf 8389566517) (lf 117658348077086))) (node (node (node (lf 17043571204103) (lf 16643981413) (lf 17043571204103) (lf 17043571204103)) (lf 131953274978448) (lf 118211594469526) (lf 3244331)) (node (lf 30238650327059) (lf 1414163272302936090) (lf 1810641) (lf 3260771)) (node (lf 33537319477275) (lf 1035945575462789254) (lf 68727060930667) (lf 102264245534736)) (node (lf 1482925) (lf 114363102445710) (lf 1693423836756508728) (lf 14630469667)))) (node (node (node (node (lf 4764917767) (lf 131953610063926) (lf 4764917767) (lf 4764917767)) (lf 12416589993) (lf 132505178579089) (lf 8658067569)) (node (lf 927828394321764486) (lf 7852204085) (lf 52232909905947) (lf 3473723)) (node (lf 31337759301653) (lf 139100906021045) (lf 1612345848116068390) (lf 3342701)) (node (lf 10551960966121102950414) (lf 99740291179273090748661770) (lf 1080994218401956012) (lf 119856968712216))) (node (node (node (lf 900812294652502150) (lf 15435874371) (lf 900812294652502150) (lf 900812294652502150)) (lf 837764100167843978) (lf 120410953375891) (lf 3514795)) (node (lf 5570224147) (lf 12416639143) (lf 68725718605853) (lf 3342661)) (node (lf 32437673615371) (lf 1441222253529727008) (lf 108807456308923179341512744) (lf 3252619)) (node (lf 2214830097) (lf 7315497035) (lf 7852548147) (lf 10469810204))) (node (node (node (lf 11476885643) (lf 131955757547606) (lf 11476885643) (lf 11476885643)) (lf 15906349229) (lf 16443482325) (lf 3522847)) (node (lf 86321931657363) (lf 136901614297241) (lf 16980353229) (lf 3490135)) (node (lf 102815008776339) (lf 47834057990151) (lf 1630362445917470762) (lf 3383707)) (node (lf 811043) (lf 44535523139655) (lf 112434676557187076642734132) (lf 128653464518686))) (node (node (node (lf 5301739535) (lf 136354877866086) (lf 5301739535) (lf 5301739535)) (lf 3959857203) (lf 1761481) (lf 3408175)) (node (lf 47830836371463) (lf 12550758555) (lf 1859683) (lf 3408231)) (node (lf 85837127663781805736280076) (lf 7047094345) (lf 68727060930637) (lf 119856431841296)) (node (lf 6912548903) (lf 62127843434569) (lf 2072701) (lf 15704342563))))) (node (node (node (node (node (lf 1204359) (lf 16644333688) (lf 1204359) (lf 1204359)) (lf 88859811120682653817520134) (lf 14027448525) (lf 14020102025498824900668)) (node (node (lf 43432789794823) (lf 136355548954736) (lf 43432789794823) (lf 43432789794823)) (lf 92484965266054652776169490) (lf 16711868569) (lf 3162419)) (node (lf 100615582834835) (lf 4094124061) (lf 827491) (lf 3260777)) (node (lf 8117414157133615939724) (lf 1712329) (lf 110016824881924623227781164) (lf 136349106503696))) (node (node (node (lf 13355835527) (lf 117660227125306) (lf 13355835527) (lf 13355835527)) (lf 15637749897) (lf 8855378520966094717072) (lf 3162371)) (node (lf 97317584773263) (lf 16443220149) (lf 12765570287405265141786) (lf 3408193)) (node (lf 12416393353) (lf 139100905906333) (lf 1044962122311188646) (lf 3482023)) (node (lf 10805829775) (lf 129207314784459) (lf 1657395039200706664) (lf 136349643374616))) (node (node (node (lf 5033287691) (lf 119860592590926) (lf 5033287691) (lf 5033287691)) (lf 7315365933) (lf 6241820755) (lf 3424537)) (node (lf 12013707411) (lf 3825655833) (lf 14832853205) (lf 3359055)) (node (lf 85232590831888008332066826) (lf 680003) (lf 132506789404841) (lf 3473785)) (node (lf 88521357598865) (lf 14832738507) (lf 203417436438578) (lf 138548935098396))) (node (node (node (lf 95118293082253) (lf 128657491050586) (lf 95118293082253) (lf 95118293082253)) (lf 20267188238) (lf 1540282755446358038) (lf 3178789)) (node (lf 17044108140563) (lf 1116994424494424216) (lf 9298154428528259072156) (lf 3473755)) (node (lf 120409073868947) (lf 113812943986823) (lf 129758144512202) (lf 3539327)) (node (lf 368681) (lf 12322848423588720590862) (lf 136355885252788) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 132505178595529) (lf 139104597409980)) (node (lf 113809185431687) (lf 819754100241744018) (lf 2040009) (lf 3424567)) (node (lf 118208171532435) (lf 68723570860061) (lf 1892455) (lf 3391851)) (node (lf 18144022454295) (lf 15638012041) (lf 139104127639757) (lf 10200834072))) (node (node (node (lf 13745036271623) (lf 128655343566906) (lf 13745036271623) (lf 13745036271623)) (lf 58827831877675) (lf 6107619411) (lf 3260675)) (node (lf 7674638256168252850316) (lf 31339772796951) (lf 990912328639266970) (lf 3522881)) (node (lf 32437673631771) (lf 1532087) (lf 66528037642343) (lf 3424627)) (node (lf 18144022470673) (lf 129206509461643) (lf 132507057856689) (lf 10940022812))) (node (node (node (lf 9597722763) (lf 131955220676686) (lf 9597722763) (lf 9597722763)) (lf 12684992683) (lf 1745107) (lf 3375389)) (node (lf 12013756563) (lf 3825639449) (lf 139103053766869) (lf 3211601)) (node (lf 102815008792731) (lf 1745097) (lf 136905372803241) (lf 3375485)) (node (lf 10805813401) (lf 15906513101) (lf 8121131093) (lf 102265185058846))) (node (node (node (lf 918828892453707914) (lf 15435874405) (lf 918828892453707914) (lf 918828892453707914)) (lf 97318323159184) (lf 14430134471) (lf 3326245)) (node (lf 47830836387863) (lf 33539064422427) (lf 6376054863) (lf 3318163)) (node (lf 8043618172539944263818) (lf 127008023044231) (lf 1062978719843958954) (lf 9663963152)) (node (lf 1482915) (lf 114363102478534) (lf 1693423836756607080) (lf 13825761358)))) (node (node (node (node (lf 2617368583) (lf 12214640694) (lf 2617368583) (lf 2617368583)) (lf 11879653543) (lf 132505178595473) (lf 1056863)) (node (lf 711647915559436422) (lf 4094074931) (lf 1117010369560772760) (lf 3359035)) (node (lf 7895918115861830975622) (lf 8389107757) (lf 56631493189671) (lf 3178861)) (node (lf 52228882915343) (lf 50033081278475) (lf 139104396091565) (lf 10201096216))) (node (node (node (lf 92919001391241) (lf 13825065027) (lf 92919001391241) (lf 92919001391241)) (lf 58827831861259) (lf 120410953392339) (lf 3416479)) (node (lf 1812111379) (lf 1396146674501828630) (lf 1810525) (lf 3227973)) (node (lf 50031738724379) (lf 4094107681) (lf 66527500754985) (lf 3277173)) (node (lf 2214846481) (lf 1053962173263995018) (lf 132506722107568) (lf 113260167282716))) (node (node (node (lf 10403045515) (lf 14362124374) (lf 10403045515) (lf 10403045515)) (lf 11879686285) (lf 1810645) (lf 3440927)) (node (lf 15944596496403) (lf 8120639513) (lf 139103053766813) (lf 3408215)) (node (lf 102814874558603) (lf 47834058006599) (lf 59930564976683) (lf 3473789)) (node (lf 319523) (lf 15906480269) (lf 7852433461) (lf 119857371365406))) (node (node (node (lf 1140973575) (lf 16912449637) (lf 1140973575) (lf 1140973575)) (lf 1466419) (lf 1761493) (lf 3309867)) (node (lf 47830836371475) (lf 1414162721943142426) (lf 1810593) (lf 3309923)) (node (lf 51129505521691) (lf 1646665) (lf 62129722712141) (lf 9664225296)) (node (lf 98967590600866) (lf 113813011087502) (lf 16712114409) (lf 14631067738)))) (node (node (node (node (lf 4765048839) (lf 136351656640566) (lf 4765048839) (lf 4765048839)) (lf 11879653513) (lf 16174948553) (lf 1056893)) (node (lf 1187857) (lf 7852236853) (lf 50033349713947) (lf 3506491)) (node (lf 10330428900450345598996) (lf 103916399599773) (lf 1612345298024710182) (lf 3285391)) (node (lf 10551960965571011592206) (lf 99740291233316286277107722) (lf 1135037413930401964) (lf 10201374744))) (node (node (node (lf 900812294652559497) (lf 16107044931) (lf 900812294652559497) (lf 900812294652559497)) (lf 1053936882281627786) (lf 119861130461395) (lf 3547567)) (node (lf 3422773267) (lf 828762948696850582) (lf 68725718556701) (lf 3211591)) (node (lf 50029859659787) (lf 175930450870304) (lf 108807751456828358694338600) (lf 3375481)) (node (lf 2214797329) (lf 6241787981) (lf 7852417075) (lf 126454307012636))) (node (node (node (lf 13624369291) (lf 136353804124246) (lf 13624369291) (lf 13624369291)) (lf 15906218125) (lf 1761367) (lf 3178785)) (node (lf 117108525670547) (lf 136901614182553) (lf 14832738461) (lf 3539287)) (node (lf 120407194820755) (lf 56630687883271) (lf 1630362445917274154) (lf 3408255)) (node (lf 1368227) (lf 52232104534087) (lf 139104933028053) (lf 131951999451166))) (node (node (node (lf 2080497675) (lf 138553901154406) (lf 2080497675) (lf 2080497675)) (lf 32439284424723) (lf 2040023) (lf 3440943)) (node (lf 47832447049751) (lf 846779546229620890) (lf 7181492323) (lf 3424615)) (node (lf 103914654638235) (lf 14027399367) (lf 68727060930605) (lf 9664503824)) (node (lf 56628540153895) (lf 62127843434513) (lf 68727329366109) (lf 15704809578))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd4a446c50b0b09 0xdfc1f9488f870e 0x1e4132489187ee 0x1bee3ae86fa9127) (w 0x1a94329c75d0ca5 0x225e3a2867e912b 0xcfa44cc75d0d49 0x5040cc489b912a)) (q (w 0x227e02c8096913b 0x1aba450c40b07e5 0x18f435646af8c7e 0x1d0a451c65b0682) (w 0x229e35488a58e8a 0x1c8a454c3410be2 0xd4a455c7430e8a 0x1d7433d4485890a))) (q (q (w 0x22be29785ee915b 0x22c643281411059 0x22ce320875b0c31 0x17ca45ac75d0e7d) (w 0x1d6a3a1c6390e86 0x1bec39f48b78eba 0x22e629788af0a32 0x1c0234bc75d0d2d)) (q (w 0x22ee28f87018c76 0x186445bc8b70e7d 0x22fe39f85f0917b 0x1a2a33dc8990cf5) (w 0xeac25648b5916a 0x230e10d85529183 0xfd4447c3c5111d 0x231e3ae8720918b)))) (q (q (q (w 0x10441a948c98eb6 0xe941a948cb8816 0x233e31f865c919b 0x1614334873d0e31) (w 0x19a610182628b0b 0x186238cc8ad0e41 0x18fc3b348d18eca 0x196232ec65d0c32)) (q (w 0x1f0a32cc6810e4e 0xd541fa48d3860e 0x235e0a0819a91ab 0x16aa462c8c507ed) (w 0x8cc13248d98a5e 0xfd246ec7cf11b7 0x1d2c34348df882a 0x238616482b48d0f))) (q (q (w 0x169a471c3090675 0x22ac2d348e58a76 0x15d429788e78bea 0x1a5c35248e98c36) (w 0x23b62c485b091d7 0x13ec477c44f111d 0x1ada478c4b30962 0x130c1a586ed0e7a)) (q (w 0xcfc44a819c8987 0x23ce3f980108ddb 0x1b32365c7270d95 0x23d634186cd8de2) (w 0x1a9a31cc6390d1d 0xcfc47bc7510ea6 0x23ee27487d691f3 0x1a7a370c75d0dc1))))) (q (q (q (q (w 0x1d4c34c48fd8c7a 0x1ba232ac65511ff 0x1fdc00848fd91fa 0x2406370874e8fef) (w 0x42405c80b0021 0x18d435e47eb8fd6 0xd4a481c66f0696 0xda41f74905881a)) (q (w 0x24162648904920f 0x13ea3b0c7610c31 0x122c1a984dd080e 0x13641a949098922) (w 0xe84259490b89ba 0x11ec242490d89a6 0x13ac2778854890b 0x244631d8680921f))) (q (q (w 0x1d3a489c6ab04ce 0x2c0b64915915a 0x101c1a9416d82de 0x1f8c278886082df) (w 0x1f4c2788844922f 0x13cc27787d49233 0x13a440a49199232 0x1d74345491b9026)) (q (w 0x247e45385f2923b 0xae4490c91d0d49 0x1a4e31e86929247 0x132c27d888f0959) (w 0x1b663a286d8924b 0x24a623589278cae 0x1cfc36ac75d0da9 0x24b631c86569257)))) (q (q (q (w 0x1d8a3f3c7e70021 0x1a0630c86810e4e 0x18fc342492f84ce 0x217a498c2670d0b) (w 0xd4a499c8130592 0xa0415d493589a6 0x24e63a98750926f 0x208231ec63d0cb5)) (q (w 0x7da32dc8111212 0x18d433747f38fe6 0x1cb42e3463583d2 0xeb425946378c6e) (w 0x24ee198880c8cdf 0xbca2c2c58503d1 0x107c485493d8502 0x1b8e3a986e2927f))) (q (q (w 0x188c3f049418dae 0x21fc2a188889287 0x251e311885e928b 0x252642984131111) (w 0x252e42e854310b1 0x1a3a4a6c7010db5 0x16c04b468f912e 0xd4a44bc3f507de)) (q (w 0x253e27d83ef078e 0x1b224a8c9290339 0x23ec3ea46c98e8a 0x13c4276885491f7) (w 0xeb425648fb91f6 0x2556217886492a7 0x255e18483070f8d 0x186419f88990eb5)))))) (q (q (q (q (q (w 0x1efa44cc3190eb7 0x21aa4acc82d060e 0x14724adc7e109da 0x13cc428495d8a5e) (w 0x13c442f495f8fc2 0x228c0ce49618fc2 0x1fbe3f780109147 0x1d924b1c4ff0fb9)) (q (w 0x19740ce47658de2 0xe1c1c585b692cb 0x25a631d872492cf 0x25ae02f856d0a09) (w 0x25b6127825d0ad9 0x1c324b7c5cd0be5 0x25ce39f89718eba 0xbd24bac36d07e9))) (q (q (w 0xb8a4bbc30f0466 0xd02171c2e503e6 0x1cba172c6171226 0x1a6e34d872f8e8a) (w 0x1c32489c3c5076d 0x1caa386c5a7118e 0x25e6352875d8eba 0xb860f881f505c1)) (q (w 0x9ba4bdc5cd0c11 0x23dc19e421d843a 0x21924bec60911ef 0xb924bfc8150406) (w 0x1d7439049818406 0x1cb43a9868c9307 0x261e39f85f4930b 0x17c430289390e81)))) (q (q (q (w 0xcf447582f29313 0x9a434782b49317 0x189a4c6c2810466 0xc333898f8e96) (w 0x8b411a899183d2 0x26562e785f29327 0x1cb24cbc5cd0fc1 0x1d7439f472d8ea6)) (q (w 0x17144c282b69333 0x190439f85f2930b 0x266e30b872b8e56 0x118415b88b50be5) (w 0x118630b899b0b8e 0xea4cdc23304d1 0xb24441403b871a 0x265e4cb87e2933b))) (q (q (w 0x19ee132867b067d 0xa4cfc6170612 0xdd2313c6290c4e 0x17342e3462986fe) (w 0x268e14082f09343 0x22d615c88b50be9 0x18a61fb862907e5 0x19f24d2c4ff0ac1)) (q (w 0x1a6634c89a78ea6 0x1a2c4d4c281056d 0x190619e86a50c82 0x1a2e16382c90f4d) (w 0xc2419e88eb05e9 0x8cc41948eb8c2e 0x26b620783529357 0x147a31fc63f0d41))))) (q (q (q (q (w 0x79428146a18406 0x26be34b874e8a07 0x26c602e805f0ae1 0x15c24d9c3ab07ed) (w 0x11824dac05900b6 0xb241a049b78b9a 0x26ee29785f49373 0x1b1a4dec5890ad1)) (q (w 0x18ec35546c7918e 0x231e2e5860c8c77 0x262e30b83071315 0xd0431dc63b0e49) (w 0x26fe18086108e4b 0x162430649c18b96 0x262e140898a9387 0x24d24e2c2810b91))) (q (q (w 0x271e2568935899e 0xada4e4c4590bcd 0x231a4e5c33d1242 0x12c24e6c5c30ae6) (w 0x1c9c38949cf82ce 0x18324e8c69d0e27 0x157a4e9c613054e 0x274417a49d58466)) (q (w 0x1d4c38749d18abe 0x2766229844093af 0x184a4edc40f07e9 0x18fc17849dd8ae6) (w 0x27862a285b093bf 0x149a38cc71904c9 0x269c38749e383f2 0x269e22e86128e1f)))) (q (q (q (w 0x24124f2c5cd10a5 0xeac25a4905898e 0x27a630b834093cf 0x26ea4f5c5df0c21) (w 0x15d430549bb8c2e 0x27be04a83f693db 0x11d41b1847706a5 0x11d41c0837293e3)) (q (w 0x27ce2ba85a886e7 0xfda4fac7450dfd 0x132425949f786d2 0x27ee02b83f293f3) (w 0x12b24fec4c906a5 0x115c1a949ff8992 0x280e1e683871403 0x12c2502c36307dd))) (q (q (w 0x8842a84a07878e 0xd4a504c5b10b6a 0x11f41a94a0b88b2 0xdac23a4a0d88ee) (w 0x28460e284fa941f 0x284e1a984570961 0xd4a347c68f04c5 0xe041a94a15891e)) (q (w 0x28660d384fa942f 0xfca4fec4c713f9 0x7c41394a1b834e 0x27342ad427384ea) (w 0x273648e872084eb 0x182a50ec40d02dd 0x8cc2ba8265122a 0x244413249158c2e))))))) (q (q (q (q (q (q (w 0x105404883f0943f 0x288e20983ee9443 0x1aca3c8c7910021 0x1ace1a58003131e) (w 0x36c06b8031005e 0x36e0dc811f0242 0x263e13c827f1321 0x289642884eb10d5)) (q (w 0xd4a0f5c1eb0021 0x13ac4084a27883e 0x13ac3ce4a29902a 0xd4424b4a2b8f32) (w 0x13a44224a2d869a 0x7a2517c90f108e 0xe1c27d49039206 0x184a519c4cb1463))) (q (q (w 0x11643064a358602 0x28e622784ac946f 0x28ee42684ef10b5 0x28f63bd84ef0ef1) (w 0x28fe42e84ef109d 0x290641384e91051 0x290e42c84e910c9 0x29163cd84e90f39)) (q (w 0x291e42e84e910d1 0x12ca524c38106e1 0xfba525c4d3074e 0x132c3084a4d8756) (w 0x29461c08474949f 0x294e15b89210681 0x12d252ac0790ee5 0x3bc0cc4a07940e)))) (q (q (q (w 0x22dc2f94a5789e2 0x29662e688b78c32 0x128452dc6e30ebd 0xe5c3594a5d8c32) (w 0x97430643938726 0x12b402f83b494bf 0x24b40ce4a618962 0xc6419e492d856e)) (q (w 0x247c19e4a638c3e 0xf4c2cf491f8c46 0x299e2ba855a94cb 0x8601083850079) (w 0x20821c2c5430b6d 0x122c1a94a698612 0xb5c1a04a6b8922 0x28562448a1494db))) (q (q (w 0x2992513c419144d 0x29962db85b104b2 0x223c1a983cf0ad5 0x4bc0cc4a6f870e) (w 0x29ce1b4847494e3 0x29d61fa8025112d 0x1b124fdc05f13f5 0xc1ce86330d46)) (q (w 0x29e62c7856694ef 0x1a4c36e4a7b8746 0x249c0ce4693856e 0x24a40cc4a7d88ce) (w 0x1b7253fc0ff1253 0x18623b2c6190eca 0x1d4c3af4a818ebe 0x18143a8c6190ea2))))) (q (q (q (q (w 0x1af635e834a8ebf 0x181a541c25f0315 0x1bc436e4a858e9e 0x2a1e31f87668dbb) (w 0x182a544c61905ee 0x1ac434a4a8b935e 0x186415b87670d2b 0x2a3e07982cd151b)) (q (w 0xfba548c1d3012d 0xbca549c3f3004e 0x104c5494a95861e 0x2a660d584fa952f) (w 0x1a5415d4a9b87f2 0xfbc5498374953b 0x22f645e88ae953f 0x1862550c0ff0331))) (q (q (w 0x14bc28c48c99192 0x152c10485249547 0x1ade35b834a8a97 0x148c292802b06e1) (w 0x2a961b6852a86e3 0x230e29188c30a55 0x2a7a553c14105ed 0xe9c4ff4aa98746)) (q (w 0x1aee35d834a93ff 0x146428f82130a81 0x1ba637886e88427 0x1862555c1690969) (w 0x3fc15b4a87950e 0x159c03083b2955b 0x2a1c1794aaf8ad2 0x1b2636486fe950f)))) (q (q (q (w 0x1bfe30c8a5b0945 0x230252dc45709f5 0x150c2d84ab1898e 0x2ad603d819a9567) (w 0xa4255bc2c70681 0x77c106429183c6 0x14160f28504841b 0x8f2147c1e3051d)) (q (w 0x78411f423d83c2 0xa360f1828c847f 0x14f2457c621115d 0xd141cf453d8a12) (w 0xe761a2839c873f 0x8e21cdc3450735 0x142429f423983b2 0x150628485408a7f))) (q (q (w 0xa1a2eec50d0bb9 0x142c2c3428783b6 0x160e28585828b0f 0x81a21ac3470869) (w 0xd0c1b0420783ae 0x14060ee850086c3 0x239244ec4ed1139 0x188445c48e58c42)) (q (w 0x29de1a28a769173 0x264a4b5c1e512d5 0xd141c9499383b2 0xe4e30f8898868b) (w 0xa318c6310005 0x18ac00146338c66 0x18b631680028c57 0x7a2001c62f0005)))))) (q (q (q (q (q (w 0x19ac0f4462f8cce 0x7a633681e88ccf 0xd2a125c6790495 0x1ae41a5466b8d6a) (w 0x19b63b386188697 0x194230cc7630c31 0x1d4c12546518ea6 0x191e3a286468497)) (q (w 0x1922321c7270c85 0x1ac432546498de2 0x19e63a586f28c97 0x19ca338c74b0ce1) (w 0x1d3431546738e96 0x19ae3a6866a8c57 0x1ada316c73d0c59 0x1c7c37a46b18e7a))) (q (q (w 0x1ade38f87068d6b 0x199a001c71f0005 0x1c7c1a546678e3e 0x198e37786628697) (w 0x1aea318c6ef0c61 0x1a8c33246b98dde 0x18ce35186328ccb 0x420efc1df0021)) (q (w 0x79400841ef83de 0x7860f0801083cb 0x420f1c1e30021 0x1f2c00841ed83da) (w 0x1aee3fd80108d47 0x42377c8030021 0x201c00846f18f5e 0x1bd63ff80108de7)))) (q (q (q (w 0x7da008c7710021 0x340fb40098012 0x3e00781f6801b 0x7de28383490a01) (w 0x2a82280c61f11c5 0x188446c470789e2 0x1c9e02e896a8e3f 0xfba39ec94d0a31)) (q (w 0x6541f4474586aa 0x1b6436584a708da 0x2a043b086190dc6 0x7c42a885b68e97) (w 0x28242a8c59f04b2 0x1d4e09b8a948e9b 0x1d8e30c89690b4d 0x1d9e006800903c5))) (q (q (w 0x16d23b8c3070679 0x14dc48147af87a6 0x22cc35247cb8a6a 0x1ffe46485a88ff7) (w 0x119a401c63b0b51 0x125a403c5f31256 0x2a7a44cc4fb0392 0x165450448d98742)) (q (w 0x24ae4a084a691c7 0xfbc4a6c05b076d 0x9642cf496b87ea 0x167254ac5b10b6e) (w 0x2ae63088aa184ba 0x129255dc3170c69 0x12f409b860b1202 0x18cc37c4901861e))))) (q (q (q (q (w 0x2afe0e884fa957b 0xcfa560c4df0836 0x1fec1a048039006 0xd0445385f49587) (w 0x2b1e2d8852d158b 0x1ffa564c22f1205 0x95413747ff8aea 0x16c42da86130a8e)) (q (w 0x10a42584acb8b2a 0xf142564acd8256 0x2b461b78474959f 0x662569c41309f5) (w 0x201a56ac8d10c7a 0x1fec19e480781e6 0x141ba83f495af 0x2b6e1db8ad980b6))) (q (q (w 0x16fc2514add953e 0x182256fc6090ea6 0x173425e831911f2 0x2b86191861091f3) (w 0x15c4571c2530b41 0xa043494ae58ace 0x201e16688068d27 0x2aba573c3570689)) (q (w 0x2af40fb4ae98b12 0x156c38986da957b 0xe541ad84ff08ca 0xeac2594aeb885e) (w 0x22bc4b98a6695db 0x12ca4b9c5cd09fe 0x1c446a4aef82ca 0x2bce1fc84fa95e3)))) (q (q (q (w 0x240a57ac1b314ad 0x230a57bc57f0afa 0xc2448f4af98a0a 0x2ae43064afb85ae) (w 0x12c257ec5df1573 0x4ac2594aff8256 0xe442564b018722 0xeac5724b038852)) (q (w 0x12f409b8ade960b 0x2c1e31d85aa95bf 0x2c1c19f4b098682 0x4c425e84a2960f) (w 0x2c3615386129617 0x1b92153c2a70bcd 0x3140714b0f8e5e 0x184a588c18b030e))) (q (q (w 0x159a153c60d054e 0xe5452e4b13878e 0x14b40fc852494bb 0x2c5614085f511c2) (w 0xd4a29ec2150a79 0x184c272c4e309ca 0x28de22b8a36962f 0x15d43024b19854e)) (q (w 0x2c7627e85c49637 0x2c7e1c1837f0b61 0xe262da83890b65 0xd74235801507d1) (w 0xefc1dd83e29643 0x2c961e483b49647 0x14f62f7853d0be5 0x7da593c2af050d)))))))) (q (q (q (q (q (q (q (w 0xe9c2b34b298dee 0x11c1cf4b2b8b16 0x2b421cfc3e707c6 0x18d43854ad1822a) (w 0x2c6e2e68b1a965b 0x2cbe29583830a49 0x23b2598c2fb0c25 0x1102599c3870716)) (q (w 0x27fc59ac4b301a2 0xd442648b37874e 0x2cee51384fa9673 0x140259ec38b1529) (w 0xc243ad4b3f85aa 0x2d0e1ad84649683 0x176457b82d50675 0x2d1630586090bb6))) (q (q (w 0x2a525a3c4771675 0x170a5a4c34d0a8a 0xd441534b4b83ee 0x16541534b4d879e) (w 0x3441da84b2969f 0x2d4653084410016 0xcf25a9c3ff0b55 0xd4a4e0c8b71382)) (q (w 0x8a4178448d891a 0x1354268835296ab 0x15c41e98ae296af 0xac1064ae38ace) (w 0x2d662ca860c8057 0x12cc214839104e9 0xac29142758962 0x3dc236402b8a4a)))) (q (q (q (w 0x162c2b34b5b8866 0x2d7e2a6835296bb 0x2d86241847906a5 0x15c42c9805d0479) (w 0x152429145938ace 0x148c1c0837096c7 0x123624a848c96cb 0x12b25b3c58b0b61)) (q (w 0x25b43094b35966a 0xc2419e496d8b22 0x2dae184833e96d3 0x17ea5b6c45314c1) (w 0x29e25b7c5e105b2 0xc743084a79874e 0x163c5984b718bc2 0x140c2b74a4b9496))) (q (q (w 0x1d8439785c28adf 0x2dce296851c9663 0x159a5bac24d04dd 0x13f42b44b778a06) (w 0x2dee2cd861296f3 0x2d9a5a1c42f1685 0x1d945a14b67944e 0x2df61c38b488ecb)) (q (w 0x12b25bfc0ed0331 0xd4a5c0c3d30792 0x165c3074b83879a 0x2e1e1c88744970b) (w 0x128256fc30f15bd 0x1b543708465170e 0x2b8c1a88b349713 0x113c59a4b8b960a))))) (q (q (q (q (w 0xd4a5c7c8c1171b 0xda42914b918b16 0xfbc1c08a9e9727 0x2e5e22788c0972b) (w 0xd4a5ccc3a11669 0x94c11e4b9b8746 0xd5427f8518973b 0x117422988c0973f)) (q (w 0x2bf657e83529743 0x2e2a5d1c3511731 0x2d5c2594b8b8756 0xd4c2c782a6974b) (w 0x15c402c83f2974f 0x115c5cb4059875e 0x2ea61b283ee972f 0x1afa5aec3a316b9))) (q (q (w 0x7fc28d4bab8cd6 0xab42f841ff8a6e 0x2eb62df82b68a6f 0x2e225d7c0ff0339) (w 0xe441f94b89885e 0x2ece1aa85189763 0x28025dac0250419 0x1c41f94bb7878e)) (q (w 0x22861d188a09773 0x241c5ddc3c90b61 0xfba5dec4090a86 0x10244d64bbf8746) (w 0x2f062078a04935b 0xd4a554c34d1551 0x16245998bc3946e 0x241c4a683f4978b)))) (q (q (q (w 0x3fc44e494d86d2 0x15461e48550978f 0x28225ddcbbb1529 0x1a2414345518aa2) (w 0x2a961058aa49793 0x2f2e105836d0a51 0x184a5e6c44f0885 0xe2c4614bcf8792)) (q (w 0xd445a74bd18a46 0x2d8e1b28b62969f 0xd4a5e9c2170419 0xf3c5504bd5879e) (w 0x16725ebc6110c1a 0xd9c1fa4bd986a2 0x2f76217846697b7 0x247a5efc42f08c9))) (q (q (w 0x10bc53e4be18b9a 0x23f417a4a7d81de 0x2e662648b9897c7 0x285423f84c91669) (w 0x2e9e4858ba697cb 0x25aa5f3c38112d5 0x2fa61a683811666 0x242a5f5ca030c19)) (q (w 0x1aa5f6c4fb091e 0xf644b6856d00a6 0x14e50a84f70b1e 0xbd25f7c5f70c19) (w 0xf4c2d84bf18c7e 0x2fbc2d84bf386a6 0x113c5304bf58b2a 0x2fe62038a1497ef)))))) (q (q (q (q (q (w 0x1b25fdc4590bd1 0x4dc25143cb8796 0x18bc339823897fb 0x30060a587e697ff) (w 0x2082601c2d7103d 0x102c1db4c058632 0x113c4624c0787ee 0x2bda604ca0f06d6)) (q (w 0x3002605c5390a76 0x18ec4f94c01829a 0x30362e6881e8c77 0x303e16883130679) (w 0x304609d813f0c61 0x304e26f84db06a5 0xcf260ac3c10b0d 0x27aa167c303059e))) (q (q (w 0x343f344e389c6 0x30143d847e7801e 0x2f4a4f5c4df09ba 0xfbc4084bd3804a) (w 0x1f9e00487e6980b 0x184260bc3cf0ad9 0x11c53b4c198546 0x30761d58b8e9837)) (q (w 0x34625980d10959 0x28524a8c0ef12a1 0x2f8260fc48916ce 0x308e16b8c218612) (w 0x24ae217892b1685 0x2506253894108c9 0x29aa612c41509f5 0x87c0104c279582)))) (q (q (q (w 0x2b12010c0ab015e 0x3140c54ac58a5e 0x9542da40c5830e 0x61412d806c9853) (w 0x4dc4bb4c2b8306 0x4c4276819a985b 0x30c61b28352985f 0x14142954c33921a)) (q (w 0x49c111803e986b 0x25dc4d789ec824f 0x23c1fa4223861e 0x24d4258436b86d6) (w 0x30de0fc8266935f 0x9d64eb872d04e9 0x261261ccb3d0aa1 0x15c25749858502))) (q (q (w 0xeb41f783f71406 0x1ae12b806a9877 0x169261ec2810b89 0x103c1f749839306) (w 0x31061c383f4987f 0x14ac29681f91169 0x231c2e148b58a46 0x310e3428264918f)) (q (w 0x1c664f982330e31 0x272e30b82c71395 0xb1c5294c45860e 0x248e491834094a7) (w 0x2e0a065c0cb03c5 0x2e0e25a84b308a2 0xfd2489c91307e9 0x15ec30348ef91de))))) (q (q (q (q (w 0x31261218990988f 0x284a529c61714a5 0x18ec5b54a13940e 0x312e1408a528c77) (w 0x832491c2c71245 0x836291852b0436 0xbd2626c2810569 0x6f419f46998d32)) (q (w 0x113c5074c4f860e 0x314e0df89e898a3 0x284a4e5c2811395 0x2e742b34a5194a2) (w 0x1c3c2af4b9d8ae2 0x31561c585288e1f 0x147a62bc3690a55 0xdfc5c14c5986aa))) (q (q (w 0x83262dc3f707e6 0xeac2b84c5d86d2 0x318621485c898bf 0x2a2a5e6cbcd08e9) (w 0x185c61684bd061e 0x8140fe89909517 0x31440038442985b 0x13fc2e14443941e)) (q (w 0x318e34d85c6941f 0xfc2632c5730ad9 0x19cc3174c678722 0xd0c5d5836098d3) (w 0x31ae34282629757 0xda44fb88ef14e5 0xd24283899091df 0x31be18487ea98db)))) (q (q (q (w 0x31c6352891d0569 0x14aa639c30f0f85 0xd4a63ac025004e 0x8cc4cf4c778716) (w 0x12cc228844098f3 0x3192555caab08a3 0x16a2632c5a90452 0x2c08c4c7b87f2)) (q (w 0x114425a4119800a 0x31f61fc8bb088a3 0x2f824dbc281136d 0xd9c4ed4c7f8632) (w 0x2a541c183f486cf 0x150c29249db881e 0x320e0fc82629903 0x9e613c830b05e1))) (q (q (w 0xc2e30b80f31245 0x23ec0d581c9148a 0x321e0df830a990b 0x42e082810b0fed) (w 0x29ac50e84df09f5 0x24f45204c898916 0x1c40d483310256 0x1a94456869704ce)) (q (w 0x1eec0de8319067e 0x2424436810b1912 0x23ec30b8c870f3a 0x42e64284e9145e) (w 0x13ec53583c707e5 0x285a645c4150122 0x13ec56083f509b6 0xc2c0dd87bb082a))))))) (q (q (q (q (q (q (w 0x1df40488c8b148a 0x13a451788fb0216 0x6fc55b410b990a 0x313c3dd8c89148a) (w 0x1e72185ca2f0c2e 0x13a40798c858916 0xadc1638c84991b 0x1a9448e8281191a)) (q (w 0x1df41988a410616 0x13a447d8415143a 0xb24435430b945e 0x3216163879d0926) (w 0xd94646cbb709f5 0x21aa647c3f307ea 0xcc42498a41136e 0x242c43688fb190a))) (q (q (w 0x3216274830b09f6 0x2454114856d10cd 0xcc4520830f133e 0x267e52388fb00e2) (w 0x291424b81b91566 0x137c1e987bb190a 0x242c1a983ed10da 0x323c048877d129e)) (q (w 0x28bc08582031486 0x115c25b84e911f6 0x3152185c30b09f6 0x7e4185894f86ca) (w 0x28bc08582031486 0x11340188af68617 0x150c08f8121148e 0x218c2e582990bf6)))) (q (q (q (w 0x100a226c83b0fea 0x28457b866b0d9e 0x36c0bc803100e6 0x130425f811f0242) (w 0x20ec3fa8863121e 0x185c226860909d2 0x169c523403189d2 0x17ec039c52d0a86)) (q (w 0x9ec01886070b96 0x13a418c8be110d6 0x1a9c49c80f314a6 0x190c4b486a90c8e) (w 0x185c16383410d56 0x1ce30b80728063 0x285428283a300a5 0x1cc029c52517f2))) (q (q (w 0x23ec0e581c5145e 0xd542df846880e7 0x17cc2fa852d0a52 0x242c5f740a18c2e) (w 0x1cc2b980530a92 0x28bc27480a110d6 0x3cc52981cb038a 0x1aa445286a50daa)) (q (w 0xb1c1a086ab12d2 0x23ec30b81c9148a 0xc443640538356 0x1eec3be8a4500a6) (w 0x6ac0e281cb0392 0x80c0fd8a430616 0x13a447d810b03f2 0x14e19988148063))))) (q (q (q (q (w 0xc627488fb0062 0x21b2039cbf917d9 0xdb461a40a18b9a 0x5e64b38b908217) (w 0x12dc5238c0b0c15 0x176c2ec84fb0b6e 0x17d42f984070a5a 0x1fd4431861714d6)) (q (w 0x28bc484886d1076 0x1a9c3548939114a 0x21b4184833b0617 0xb844848c8b043a) (w 0x28bc30b886b05c6 0xccc01882c109d2 0xc647d83311482 0x267a170cbf909f5))) (q (q (w 0xfcc5ca8ab30376 0x137c1e383d30f76 0x2fe42498a15148a 0x21b417084b7145e) (w 0x13a4517803100e6 0xb8e1408c448063 0xcc448d8a4101e6 0x7143dd81ab0666)) (q (w 0x23ec0e48a4509d2 0x14a018c0310807 0x1604317405381e6 0x36406b85a90c4e) (w 0x48408f8401005e 0x92a017c61701b6 0xc5411680650af2 0x36627f886681af)))) (q (q (q (w 0x92e1f983a51429 0xbc32486ad13d1 0x10441d87f510c6 0x23ec274803100a6) (w 0x1abc4f4402f8372 0xbe0dc802f0e52 0x23ec0498bf90495 0xb5c4354053945e)) (q (w 0xc4274802f00a6 0x115c1c088cc805f 0x104c1fa84fb07e6 0x6a4199811880a7) (w 0x246c0fd8c868373 0x291c01788fb0666 0xc4049840300a6 0x2882017c8fb145e))) (q (q (w 0xbc3be84150042 0x46c0dc805f00a2 0x23ec018809309d2 0xdd2017c403145e) (w 0x10541f9424b8702 0xe945354375945e 0x23ec04983750803 0x10045174375945e)) (q (w 0x11362038a6a8803 0x1e7420083f3145e 0xc404984e9005e 0x1402017ca2f11f6) (w 0x21ac16483090616 0x246c520827310da 0xcc4484849306ea 0x1eec0a681b90666)))))) (q (q (q (q (q (w 0x24c2018053005e 0x13a451788fb0062 0xd0445389ba805f 0x2642018c61705ae) (w 0x1712029c06300ca 0x15342d8406389fe 0x15a41e4857080cb 0x1f4045876c829b)) (q (w 0x1f4c03c87788373 0x11fc48c42738372 0xdd604589648617 0x27e2200c0ff08cd) (w 0x4bc3db4403874e 0x1f0a234c8250fa6 0x130641887df025e 0x24b22c0c58d0ad1))) (q (q (w 0x189444445db81fe 0x19264ef866c8c87 0x34351466b8612 0x27b2356c00f0012) (w 0xc640de84bd11ee 0x183c22e85e68d9f 0xf3c2cf46d58c26 0x179a47bc5b30b6e)) (q (w 0x16442b4490f934e 0x179648785e49237 0x16ca487ca270b6d 0x3c406d492d8b12) (w 0x3c61ca83e281b7 0x137c27d83d10315 0x49e1c68126933f 0x283221cc43906a5)))) (q (q (q (w 0x1d742e349a78792 0x277e0138bcc8b8f 0x20624f6c5cd0f11 0xf4c2ce49f989fe) (w 0xd341a784e69483 0x15d43ee4a439462 0x183c5208610948f 0x2e46638833a9483)) (q (w 0x108620d842106a5 0x1ab25e6c52f0b4d 0x2c9a622c26b04da 0x2462593c2950176) (w 0x2c344e1447588ea 0x242c3094b0d8b12 0x31c62a185b298ab 0xe5446886cd07c9))) (q (q (w 0xc743074c8589d6 0x10645fa4c8b8bc2 0x16243074c8f942a 0x28544858b589923) (w 0x28525acc54d0bee 0x280c2d88c938b2a 0x2fd450a4b5996b2 0x2d665ac8c8e992b)) (q (w 0x12c264bc42306a5 0x1b2428c4c9982b6 0x8941c585528d93 0x8cc2ae42258bf2) (w 0x162c2a283528bf3 0x32761d583f29937 0x22ee27f88bb0c31 0x327e1a78351084d))))) (q (q (q (q (w 0xd4426c859d0c29 0x328e50e83f29943 0x9ca652c34d14d5 0x5e2653c413084a) (w 0x5e647b85fb08b2 0x23da4edc34d13b5 0x6b45bf48f78a9e 0xcbc19987ce96ff)) (q (w 0x32ae2c786129953 0x305a656c4cd11e1 0x22c4084c17878a 0x32c62f18352995f) (w 0x315430883cf1415 0x27f2659c3871406 0x28a44098cb588fa 0xba65bc3db09de))) (q (q (w 0x1541e5402f88be 0x2dae30f8b6a8797 0x1d9a4f9c61d13e5 0x103c0324767801e) (w 0x25ee30d897a80cb 0x2f72200c4f10801 0x13b45854bdd89d2 0x2ad62798ab49617)) (q (w 0x2d0a46bc4ed11ad 0x13c45ad4b4389d6 0x2fa61c38be896b7 0x2eba607c61b181d) (w 0x7746364baf89e2 0x2f363108bcc98db 0x88a3b2c4eb0ec9 0x189431d42238c3a)))) (q (q (q (w 0xb8e0dd82e28c77 0x22f247bc1f111ed 0x186c52c48bd8c42 0x2c862778b2094b3) (w 0x23e246cc34d11b1 0x187c4be48f98c36 0x2bde2858af692fb 0x2502495c4eb1255)) (q (w 0x1424605494189d2 0x29f62768a7c9817 0x1f2a616c1d71859 0x13c44a847cb8a12) (w 0x1b3e31286ce92a3 0x1d2a5f2c48917c9 0x186c3b1474b89e6 0x2b1e3118ac68ec7))) (q (q (w 0x272536c62314d9 0x2f7a04dc09b000a 0x188458d409d89d2 0x2ade3128ab69637) (w 0x2d0252ec4eb14b9 0x187c3354b418c3e 0x2bae2778aea8cd7 0x2b12525c4d31495)) (q (w 0x187438c4ac58c4a 0x2e262748b888e33 0x5aa5efc3070eb5 0x25f265cc005000e) (w 0x2ce450a4cbb8632 0x32fe27f851a997b 0x240a660c3ab18b5 0x1472481c5790aee))))))))) (q (q (q (q (q (q (q (q (w 0xd6c43f4cc386b6 0x14bc4454cc590a6 0x18411e4cc790fe 0x14fa664c5690ace) (w 0x11fc59a4b2d965a 0x15a40a685a09997 0x21e42978882999b 0x3400786f2999f)) (q (w 0x7cc1484cd18012 0x33562e6886099a7 0x1ba01ec38f0079 0x10bc2e1438f87ae) (w 0x165c2f28b8499af 0x336626f8a0c970b 0x24006800f03c9 0x337600781de99b7))) (q (q (w 0x21aa66fc5cd1111 0x2e52670c7c5097a 0x14bc2f84ce389f2 0x339e0ad84b299cb) (w 0x179a674c96913e5 0x2f6652086d517b2 0x45e23f8493022d 0x25ea675c3910969)) (q (w 0x1f4a3a8c61b0ea2 0x302c2f74ced86b6 0xb6c66d4cef8c36 0x29943d242d985b2) (w 0x141429187a10a5e 0x1e6c2778799149a 0x13244fe8a0d0702 0xb6e29685fd09ea)))) (q (q (q (w 0x15bc114869904c9 0xc3c09b89150f46 0x1c43d283310f2a 0x1e3448383f31412) (w 0xf4c26f878b09da 0x291423e8a0d176e 0x13d425b879d1456 0x24c248ac5eb0adf)) (q (w 0x169c3c987290406 0x1e9429785750666 0x1e841fa8a6500e2 0x13c43c6861b0bfa) (w 0x13bc3cc8a4d0f46 0xb6c48a49318f36 0x1d5c4b4861b0b4e 0x1e8c2ba84b71636))) (q (q (w 0x241c1e38a0c85b7 0x123c3d347579406 0x29345be87a505b6 0x132c1a987a906ca) (w 0x1d5c52284c70992 0x24c43d342db9406 0xb6c50a83810716 0x1ea426484c706a6)) (q (w 0x1d5e2648a0d0996 0x15bc3ab847f1489 0x11f4485456f8eae 0x29142b787a9122b) (w 0xc64583456f8eae 0x1e9c2978617037a 0x29143d4847f0f16 0x242c3d284db0ed2))))) (q (q (q (q (w 0x104c50e8415120a 0x1e842b783f9081a 0x32d43cd42db85b6 0xb6c515879909de) (w 0x15be52f861085b7 0x4ac2148c6305ed 0x1bd23abc4b3095a 0x24c6007800d0012)) (q (w 0x2916007800903c1 0x3c00680090fdd 0x212c101881094bf 0x318e09787ba960f) (w 0x236a678c19b11ae 0xaa387c2330e1e 0x8cc4e84cf38a86 0x318e0a08c6293a3))) (q (q (w 0x1e6a67ac281105d 0x206a67bc0ff01da 0x1eaa67cc80d0466 0x1f4a67dc1370282) (w 0x1eca67ec4eb09da 0x3bc4134cff8262 0x204a680c7950f9e 0x340e67b879301de)) (q (w 0x1966132865911ad 0x3400780090d75 0x99447a83e49a0b 0x341e1c8855e91eb) (w 0x19b2684c0790cb1 0x80c43e4c6b98d6 0x105c2db4d0b903e 0x343e30e86189a1b)))) (q (q (q (w 0x3122688c0ff0571 0x344e1338263008a 0x2f325bfc12f16fd 0x8ec48d47258e4a) (w 0xb1c0da833c9237 0x9fe13f82ba9a2b 0x228a1ebc3d70b41 0x80c43c45a180f2)) (q (w 0x345e13388db1036 0x221a68cc5011109 0x17e268dc6250c46 0x87c1384d1d8aea) (w 0x1f6a10fc0af0156 0x2b0a68fc7a1036a 0x116424b4d218592 0x2f8e5f184a49a47))) (q (q (w 0x349612f8259015d 0x349e0a080790335 0x3422694c61f0c15 0x1e43ea4d2b8466) (w 0x160e38d85829a5b 0x8e238dc3131575 0x2aee1318267008a 0x98c1328017040d)) (q (w 0x169c2f68606840f 0x2bb60ad8aec9a5f 0x81e3178671040d 0x19c6190831d0fe5) (w 0xfd261eccd51879 0x23c4ba4d3180e2 0x2ec60388bb09a67 0x34269ac7130ab9)))))) (q (q (q (q (q (w 0xfe45494d378756 0x34ee1d58a929a73 0x25c417a8b010ac1 0xeb41f94b018d2e) (w 0x4f43134d3d811a 0x35062a185fa9a7f 0x1ee26a1c1ab067d 0x34d46874d45825e)) (q (w 0x2fc43364d478aea 0x162c1d3856c97e3 0x24641d588fa9a93 0xb1c246879a9a97) (w 0x1dec61387b89a9b 0x3546249879a9a9f 0x1e6c0db81b11a9d 0x101c46c4d4f836a))) (q (q (w 0x2e661a88b989aa7 0x1fca6aac0fb0c4d 0x24b26abc325064e 0x2ad4422492d8a8e) (w 0x356e1e78a6a9ab3 0x13ea6accd590ef5 0x11242ee4d5d9966 0x177637c81f68893)) (q (w 0x357e4098281104d 0x2cea6b0c4cb11f5 0x116c0c54d638912 0x13ec24584208317) (w 0x359e1408a869acb 0x146c28f837b0a81 0x35a61408b908a83 0x35ae10183090c3e)))) (q (q (q (w 0x2e437c82310c65 0x24f40fb82f10402 0x30f41408c4d1352 0x1a5c3ae87f11072) (w 0x14046b586a5123a 0x218418488130aaa 0x30f6499885f104e 0x16d44b383d306a5)) (q (w 0x1a9434b89a29adb 0x35be11983090a02 0x204c4998c3d10b6 0x354261ec82710c2) (w 0x21846b58d51858e 0x35c62a18c1e9ad7 0x1a5c18489a31025 0x17124d1c5010d4a))) (q (q (w 0x1be40f481f70baa 0x7ec05c86330c62 0xa0462689a90402 0x268c118822b127a) (w 0x1a9448e86970eba 0x1fc442b88390a02 0x35442aa83091026 0x175643088131ad6)) (q (w 0x175442d8d511add 0x209c4308813187a 0xb2c0fd82b48bab 0x9a40ca82ba8597) (w 0x30f609c8d3e9347 0x192269fc0f51aa9 0x137c50a46498466 0x13ea6b5c2e11aab))))) (q (q (q (q (w 0x1a9419d4d6f9aaa 0x35d62ef89ac9ae7 0x11262e284490b91 0x18d433c873b03ee) (w 0x27344704d778c5e 0x23824e6c203179a 0x135c4ee468f8d1e 0x51402588550abe)) (q (w 0x7dc2e885c493bb 0x18c26bcc6f703d2 0x98a6bdc08500fe 0xdf429f4d7d8456) (w 0x14fe12385a90b4e 0x35a26bfc5890b69 0x21726b4c2030c46 0x184c2b98589139a))) (q (q (w 0x360621284fa939b 0x8cc1314d838396 0x1a4448889cd10b6 0x1ee4270828111c2) (w 0x80c6b48301060e 0x8ac3188d78939b 0xbcc17880b90462 0x247434b875d056e)) (q (w 0x215c41c833b0d4a 0x7ec10089cd0fe2 0x35ca6b4c6231722 0x35a411982f10d2e) (w 0x217c49986231abe 0x35a641388130baa 0x19e40fb872b0b89 0x215c34781fb0c5e)))) (q (q (q (w 0x36162e586230fe2 0x1a942d48a9b0681 0x1a46348891d12d2 0x3a454dca6b0f35) (w 0xadc10081e90c62 0x8c434888e10596 0x16242c7885d1b0a 0x216c30986110ae6)) (q (w 0x188c3f888571072 0x2afa4e6c4e1139a 0x27743184d85884a 0x2a3454489d70172) (w 0x27763f888391502 0x23ec51781c515a5 0x157c3a1871095a7 0x172c2b987570722))) (q (q (w 0x21745698a4f0c26 0x1384309471189c2 0x1d5e68187d48e87 0x1672569c1c5039e) (w 0x29ac24b845b1506 0x2b4c27d8a31079e 0x1d0c2b98691056e 0x155431187110b46)) (q (w 0x204c42f84e10466 0x8040fd81e913ba 0x357c4e682330d1e 0xc1418383030f72) (w 0x24cc3118d690602 0x204c41387f110ae 0x35b2347c85f0baa 0x356c58c469188ae))))))) (q (q (q (q (q (q (w 0x1dea388c4cb09f6 0x6ac0df8bed084a 0x175c24e8434939b 0x1b4c0fb85c50b92) (w 0x18c43198d770dee 0x2e411982310456 0x22cc4d4893d05e2 0x7ec48e86970eba)) (q (w 0x2e4435282030402 0x38a21ac2810676 0xf3c06286150bc2 0x124c244899f07a2) (w 0x13840e28d6f142a 0x31618083070f72 0x8cc42c8d7110b5 0x1a5c62682f10406))) (q (q (w 0x273419c86a5123a 0x189442e84930f36 0x1fc442b8839086a 0x204c14085eb0bfa) (w 0x209c19a8d51018a 0x10d634785d51026 0x316a24ec7d50666 0x17562b889b500ba)) (q (w 0x15b22ebc3330fa9 0x2d7a347c24d04b2 0x16662da85b70b32 0x166420ec41d192d) (w 0x1b4e11982f08b33 0x26d6136826b0fe5 0x27824e6c09107e5 0xef42c349dd8846)))) (q (q (q (w 0x151421185b69507 0x2d7e1c38c5495a7 0x18d4142873b0891 0x98c1088047185a) (w 0x24441a0856111b6 0x186435289d70e5a 0x20e427f88b31502 0x2e4611987f110ae)) (q (w 0x2c5a64bc5e11481 0x275c2b04b1793ba 0x15026a8c4ff1502 0x2a6a6adc6350e16) (w 0x209a54dcbe105ae 0x2afa6afc8611682 0xfac4614abf899a 0x23ec5cc8a9a9ad3))) (q (q (w 0xc2421a83331232 0x209c430885f1abe 0x35b604588d69537 0x361e20a81d11add) (w 0x349c045877b108a 0x35aa693c1410336 0x354c50a4d89838a 0x352c5f288fa9b17)) (q (w 0x10d454d8d5f0666 0xbd40cb88da9537 0x1a944568697032f 0x218442d82330612) (w 0xccc4308b6b0faa 0x10d44138a9b1abe 0x24246138d589537 0xb5c3dc879b039e))))) (q (q (q (q (w 0x2f7e311834117be 0x2f7a6acc6231165 0x50431188d10c7a 0x217c6ac86a5104e) (w 0x1fea24ec49d1536 0x35723fdc85f0c46 0xb5c3dc879b039e 0xcfc1a08301060e)) (q (w 0x132c3fd8bdf8c46 0x209c42f849d10aa 0x228450a449d9536 0x22c03c88450ef6) (w 0xccc3ea88d700e2 0x1fee3298435104e 0xbd46acc3070f71 0xccc3ea81411a4e))) (q (q (w 0x1a5c32984350466 0x21543fd885b104e 0x341c59a47fb893a 0x293c30985df0ae6) (w 0x152c6ab4d078996 0x4bc27f87b910b2 0x341c18082f51602 0x32f442d82330a0a)) (q (w 0x1fec26583330faa 0x2a6c413869712e2 0x28523fdc435093a 0xc1c3dc84e11956) (w 0x2fba580c33f0602 0x162450a8c1f09ba 0x209c580862510ba 0x19746934b019536)))) (q (q (q (w 0xc1c06287b90faa 0x209c54d8855067e 0x197624e87fb0d4a 0xfd442c852d173d) (w 0x329c4228ab30b62 0x18f446b80710116 0xbd434e869f0e02 0x175c119818d0282)) (q (w 0x324c42a885b104e 0x2c04312885d086a 0x7445f6469d9536 0x19646848ca70ef6) (w 0xc1c06287b90faa 0x1974312885d0d3a 0x2a6c41388550466 0x1fec3528b0110b6))) (q (q (w 0x1a9419f40c5893a 0xdf459646598ff6 0x98c2d385a90422 0x1a1442e83411722) (w 0x184c38a85731926 0xc0418283031a0e 0x17f43f888570cb2 0x8cc26587210bd6)) (q (w 0x216c4138a9b018a 0x12743fd86a51602 0x1894647885c8cb3 0x127406284cb0cb2) (w 0xccc47d40c59536 0x19660628435093b 0x24643068ba1054d 0x216c11981968cbb)))))) (q (q (q (q (q (w 0x184c18087d50cba 0x1a9445686970666 0x132c3098301067e 0x2a6c21a88270cb2) (w 0x29b20cbc0c50c2e 0x157a32ec7150d5e 0x25c446d869d9762 0x8cc5ef86a5115a)) (q (w 0xccc48c84130d3f 0x217c0628435104e 0x216c32c84cb0ae6 0x1fee0cb8a9b0b12) (w 0xcfc48481cf1ab1 0x1ca416b86af0f36 0x30c2580cbcd0e4a 0x216c2c78a4d172e))) (q (q (w 0x25a42d483f90d3e 0x2c0442c8bdf0d56 0x217c0628617104e 0x196426581970ae6) (w 0x65e3fd885d1536 0x65c34fc3331231 0x28520cbc0c5086a 0xccc48c87fb9732)) (q (w 0x3140cb86591537 0x74c6b240c5886a 0x7140a888f0832f 0x10d46a785d68cb3) (w 0x289c6b740c5818a 0x1a6446d45d789b6 0x33a435546998466 0x5e60bc85b29603)))) (q (q (q (w 0x1ec25c8c07d04c9 0xd542944b9f8592 0x2f7e2a38d0c9763 0x5225f7cc7f0f55) (w 0x11b20a4c62d0c9a 0xfc2647c343068e 0x1e43764c9386aa 0x341e1ad86a08ddb)) (q (w 0x31c2684c2c30c5d 0x2eba686c25d04aa 0x2146084d2780e2 0x356603d89649aaf) (w 0x105c2a7826d0b6d 0x32be65787cc9abf 0x300e3458c030f25 0x1e326b2c7f50291))) (q (q (w 0x363622f8d0301e6 0x3bc6c7c08b0339 0x29160068a449b23 0x364e32b86d917b9) (w 0x16aa5cdcb9b0acd 0xeec53b4d959192 0x24be101892e9b2f 0x22ea6ccc2170055)) (q (w 0x19ea6cdc20306b6 0xb243b94d9d80fa 0x15945924d9f8f0e 0x9b4496406180c2) (w 0x1f0c18c88888acb 0x1f0c0988868925b 0x36863138716964b 0x24f26d1c14115a9))))) (q (q (q (q (w 0x4dc3db4da58602 0x14242f74da7908e 0xb2456b4da98a1a 0x205256bc7e10f9a) (w 0x1aca6d5c85501fe 0x19c0c34dad8276 0x1400381709b5f 0x36c6034818282e3)) (q (w 0x220a6d7c3271b5d 0x188c69049ab9356 0x2f7e1368bde9a43 0x330a6d9c6250eb5) (w 0xd6c28f4cc38406 0x21342ba884e9b6b 0x2e7e5cf87c49b6f 0x36e640882c910a1))) (q (q (w 0x1bba6ddc4d70c25 0x36f60068009001e 0x36fe140842f0b91 0x60a6e0c74f12f5) (w 0x18c2195c32b04b6 0xfc20a1c143028a 0x8cc5534dc380e2 0x37162ca8ab2954f)) (q (w 0x10bc5ee818f0945 0x4fc1cc84a69b8f 0x8841268a449b93 0x37361018cbe9b97) (w 0x373e41882331101 0x1e0c3c487190f09 0x235c3f14dd18eea 0x1c643ef4dd3906a)))) (q (q (q (w 0x209a38cc7cf0fc6 0x35b43c64d459a8a 0x375607787a69adb 0x20ca6ebc35b10f5) (w 0x295a6ecc86b0282 0x1df2234c79908d2 0x376e133884700fa 0x2e726eecdb710a5)) (q (w 0x16246644ddf8756 0x374e6e9886c9bc3 0x378e41a814110d9 0x1e43be81410ee9) (w 0x22226f2c19d0332 0xda45e84de794b2 0x20d411988849bd3 0x37b61e484b29bd7))) (q (q (w 0x36006800919b9 0x14bc4c3c8b3130d 0x37be1b488c499bb 0x184c2f3859b16d9) (w 0xf244b5459b8c22 0x179e1b489070b6a 0x20a25b6ca7518ad 0x2d4a6f8c7b30262)) (q (w 0x14bc6ca48c99192 0x29c444e87ba9b2b 0x37d62ba875e9be7 0x37de10482210a49) (w 0x21426fcc1e10ae1 0xf26fdc78700fa 0x97c1c7403d844e 0xe3e12f83d6844f)))))))) (q (q (q (q (q (q (q (w 0x3c21ebc2ab1b19 0x18945a940f189d6 0x37262768dc89b1b 0x2cb26fec6250681) (w 0x7d45c24b2d8a12 0x176e27885da970b 0x29fa6c8c4ef1b21 0x20ec6b24a7f89e2)) (q (w 0x1bb60db86ec9077 0x1c922d0c1b70b41 0x79c29f47258c4a 0x14fe0ed898e83cf) (w 0x366a1bac4f306e9 0x13a46e3498f89de 0x2d163128b4489d3 0x1ffa6b2c6231371))) (q (q (w 0x9ac2cc47ff8c3a 0x212c4f288ae8b33 0x94c5224d9b909e 0x18445a78cb09b8f) (w 0x93411f4dff926a 0x33b667687da9c03 0x1f1a701ca5b092d 0x29646634e05826e)) (q (w 0x136c0c54e07930e 0x1f7c0d687c28317 0x13ec4478b34835b 0x38262458b3a89b7) (w 0x380a705c4cb1631 0x20e2516ca2d17ce 0x9746664be7991e 0x1efc09b8864991f)))) (q (q (q (w 0x383e26584fa9c1b 0x22ae5e688ab115d 0x2f226f3ce071bcd 0x17343d440038006) (w 0x331403d89509793 0x1f8c3c487a910a6 0x6b43d24e0790c2 0x384645285ee835b)) (q (w 0x384e2978b530e46 0xd8270ac5cf1755 0xffc38c4e178d82 0x9cc3ee876d0fa6) (w 0x386609782f28e33 0x106c5064e1b861e 0x1c6638c87de8837 0x2db61b4841316d9))) (q (q (w 0x318a46ec8dd0fb9 0x1f4a70ec12b135e 0x1f843ed876d1c26 0x11a43e94e138fbe) (w 0x387e26588c088d3 0x388667d8c630fad 0x2b120f0c1e11999 0x1bbc3c88e2385ae)) (q (w 0x1c6c35e4e258d76 0x38a619987de9c4f 0xd4a715c1591749 0x4a2716c363121a) (w 0x3a717c0dd039a 0x13946d78185064a 0x3e06e80370072 0x12c2272c1cd0301))))) (q (q (q (q (w 0xec0944daf89ae 0x76c0ee85c88077 0x38ce47183529c63 0x37844de824f1709) (w 0xd341e48a089c6b 0x38ca71bc96b07de 0xbd271cc3510812 0x1a944e04237846e)) (q (w 0x93c6f049c19166 0xb5c3954e3b937a 0x37ac4d288848e57 0xa9460c49a590fe) (w 0x30664d683ee854b 0x316271ec3ab1bf1 0x15c3144c598df6 0xe84257405f80be))) (q (q (w 0x38fe20b83f48c53 0x2a6a69ec4171a79 0xccc0b84a9b88fe 0x216a0b8ca9b065e) (w 0x285254dc7dd09e2 0x88c3dc4e418742 0x13c46a2882710ba 0xccc6c589188447)) (q (w 0xeac5c18a4c9a8b 0x34742ba870c9c87 0x243457e470d8c2e 0x1c343f18d611a3b) (w 0x1f7c6548e431536 0x15242a184fd09e2 0x14a429580c50a5a 0x5c46a2820b06da)))) (q (q (q (w 0x11fc19783331232 0x13cc4234171893a 0xccc67eccfd0fae 0x5c623f81709a8b) (w 0x6ac0e780310f19 0xb5c4734e4589e2 0x239e705878d0ae6 0x23c418386a71a85)) (q (w 0x185c65c87ab04ea 0x350e536878c84eb 0x1c540d586af14d6 0x28745ed83528e2b) (w 0x382c5508cb297b7 0x1f8c13a8e4509f6 0x2f6c26389630e1a 0x24646a987db0a5e))) (q (q (w 0x13c43ef8a9b12c2 0x9d4105810a84eb 0x13c4654891902e2 0x157a085c333018a) (w 0xd4c2b98a5b0e2a 0xe441d089751412 0x42c54b841306ce 0x8cc0b889611232)) (q (w 0x13c465483331536 0x3914579410b818a 0xe4469c42758e3e 0x13f429685610b56) (w 0x9d43ed8c750a52 0x9c01284f10c2e 0x29ac0d58d42804f 0x2a5c20983a109f6)))))) (q (q (q (q (q (w 0x1eac26680270fbe 0x275c3528721189e 0x1db446e867d115a 0x8cc0858071011e) (w 0x258448c86171536 0x13c4654833302e2 0x2e5c50e4027818a 0x9c1d58a930217)) (q (w 0x1e32013c3331232 0x6ac018827594d6 0xcbc013436789e2 0xd4c1d08a92804f) (w 0x45423e8c51143a 0x22ac427467d804e 0x185c70984f31096 0x5fc52785cb12be))) (q (q (w 0x13ec2598cb903a2 0xa9c2b983cf0792 0x132c33e8a0d06a2 0x1e3238ac02702e2) (w 0x22aa550c7df1c46 0x213c4f288530aea 0x22ae55084f3109a 0x2a863ed84f31095)) (q (w 0x1c6413981b71ba1 0x6ac27d83f90836 0x5c44af84811156 0x6d43cc47199542) (w 0x283426487189157 0x19f601387150cfa 0x1c563ef84f3109d 0x19f6199832f0cf9)))) (q (q (q (w 0x2a5c38cc3a11419 0x25bc4d24a97804e 0x1a943548971114a 0x269630b83910682) (w 0x32e40e8827305c9 0x2cec0d589a50966 0x1e624d2c3510992 0x1f8a579c78d09e6)) (q (w 0x56c0c44bef97de 0xfc66982be8313 0x454003802d024e 0xb40fc89a4805b) (w 0x11bc65c81d10136 0x15445c084b305ae 0xd344af832f1412 0x5c45a78b3b0832))) (q (q (w 0x13241a8848115e6 0x19f454b8027141a 0xdbc61a402d8666 0xb6013802d0416) (w 0x283420183a70b25 0xcbc013802d0a06 0x99c03e89ec807f 0x1a944568d9b0be6)) (q (w 0x185c1a086a9114a 0xafc19782908137 0x49e2a9822503e6 0x16d42b6868f0479) (w 0x49c64d8a27065e 0x10dc23e8a0d074e 0x82c568836f0a52 0x9c08a802d007e))))) (q (q (q (q (w 0x9e0b88007000a 0x13b43ed402d893a 0x13b43f1403f90ca 0x110c67e412790da) (w 0x9e0168115004e 0xb643284eb1095 0x9a0b8c00713bd 0x13ac42740278666)) (q (w 0x13ac3be420b90d2 0x279427580a0844b 0x12764bc89a08143 0x1fba2a9c9570da5) (w 0x214a2c9c6a309e6 0x1fda33ec7e309e6 0x1f7a3f7c6a309da 0xfd23fbc86909da))) (q (q (w 0x13b43c6497980b6 0x13b441449a58f3a 0x23cc27886a293bf 0x216427887da91e7) (w 0x217427887de952f 0xd9c38888e695a3 0x2584297870d122e 0x23ec48c8b990c2e)) (q (w 0x32a44b18a1509e2 0x2e6419780c509e2 0x2b4454b88fb1232 0x358406843679536) (w 0x23cc1b383ab1716 0x246447d8503004e 0x254c4ec8ab886cf 0x23ec48c8b991ac2)))) (q (q (q (w 0x5a4555470d8016 0x17c22848e78016 0xd9c47d800b075a 0x38921b3c919004e) (w 0x1bcc0868791036a 0x73c194410d804e 0xcbc17386111212 0xd9c08682bf1392)) (q (w 0x78c0f781df0d46 0x164c26581eb03da 0x4361b3847f004e 0x3441b983a113e1) (w 0x132c0868111087a 0x27c2086c367004e 0x1c920f1c47d0872 0x256c153857305ae))) (q (q (w 0x6ac1a887f7007e 0x101c24089a509f6 0x44423e890b03c6 0x1fbc23f836719fa) (w 0x4361b38027021a 0x14bc30b8e110ea9 0x181c1978c6e85cf 0x15d430b85cd05ce)) (q (w 0x9c37a86ef1016 0x10e423f86f28873 0x4341b380270d76 0x1a8e1d081e28873) (w 0xdcc3518cb501a1 0x9c21c8111087a 0x25cc01f443986ce 0x13fc55146a38fee))))))) (q (q (q (q (q (q (w 0x219c27687dc8e4b 0x269416b88e88f23 0x1fdc01f83670902 0x10e40868791024e) (w 0x43423f895a821b 0x164a086c3670872 0x387c58244399c7a 0x44421e89ff06e6)) (q (w 0xd9c28180270872 0xcbc5ce4439821a 0x1fbc08881e30746 0x9c086843919fa) (w 0x328a086c3670a06 0x254c259843700ae 0x10e626583ad03c7 0x11c45068b811631))) (q (q (w 0x9742cd47ef8996 0x10dc153859d03ea 0x1fba2cdc4cb14c2 0xd9c08684390616) (w 0x27c60d58e2291d3 0xf3c24084fb15e6 0x132c4af859b054e 0xdcc21b87151542)) (q (w 0x43421c802711d2 0xd9c21c830b06ce 0x78c1b3430b821a 0xd4a0f1c10d075a) (w 0x10e61b38a1d140a 0x10e2173c2e71635 0x131c264810d075a 0xea425641e383c6)))) (q (q (q (w 0x166e2388a0d0873 0x1c844b884ff14cd 0x23a630b85750b4a 0x28163ee84f31099) (w 0x12b43ae8429141d 0x23a42d283910e42 0x15d430b852f0b9a 0x166c1b34aab940a)) (q (w 0x2664457459b821a 0x11fc4af85cd141e 0x166c1b984291333 0x19f438a8367004e) (w 0x78c5508a050616 0xb9e2e682e683c7 0x78e1b38cb503c5 0x132c185c9b10965))) (q (q (w 0x4340f183b10a06 0xec4281830a86e7 0xdcc571810d03c6 0x43428181e30762) (w 0x28744f884fa83c7 0xfc2408477134a 0x256c1b38cfd0fee 0x11f4485830b83c6)) (q (w 0x12dc173437386ce 0x256c1b9830b024e 0x78c3c887f7007e 0x2832185c36708fe) (w 0xc2c02c8373880e 0xd9c08681e319fa 0x2e1c45c40598a06 0x15d44c18a0e821b))))) (q (q (q (q (w 0x272452741e38c2e 0x132c58c81f504ba 0xc2c60e859c8617 0xd9e5cc84cb1632) (w 0x2cd22cdc1630cdd 0x2142337c3510792 0x2f8245cc85f09de 0x1624c1c87f12b2)) (q (w 0x19742fc40598666 0x13c4654878d12c6 0x13ec0d5832f018a 0x2a6c20988fb0996) (w 0x2f144b08b190ae6 0x2a5c2658a1514d6 0x23ec02c841311b2 0x338c6a58c3893e3))) (q (q (w 0x23ec20988d9142a 0x30d602c89f1170f 0x2e544fe8d4b1679 0x23ec20988d909f6) (w 0x1644f88c3511b3 0x11dc23e8e3293e3 0x12b259ec41308fe 0x154461aca2308de)) (q (w 0x104c23f847d09ee 0x13dc61a4c39967a 0x30d602c8c390756 0x104c61a8cb509f5) (w 0x16261ac05913e2 0x32a261cc9f1167a 0x2f824efc32f13be 0xb5c1e984fb0356)))) (q (q (q (w 0x28344ad89a51412 0x104c23f848108fa 0xf4c3a64c51824e 0x1d3671b83631412) (w 0x49c4ef830918a1 0x27c402c8c351872 0x15441c58bba93bf 0x277a4f8cb950756)) (q (w 0x1a7e34f89df8666 0x30d61d481690965 0x2e04214872b141d 0x13cc412472b8c2e) (w 0xb5c5f08bef0612 0x17343954bef8cfa 0x282433e858b140a 0x11f45068af31c66))) (q (q (w 0x11fc4af848108ee 0x1a7c67e8aa100b2 0x13ac414472b93be 0x13ac42949df904a) (w 0xccc3954c3990da 0x1064506869e8e57 0x1e3202cc0590e56 0x31427887cf1846)) (q (w 0xeb44fd84ae8d3f 0xeb44fd84b28e57 0x1a7c1b389169847 0x23cc06883a114d6) (w 0xcbc01389611846 0x13ec0d588fb1232 0x308c06888f298a3 0x9c6288a150742)))))) (q (q (q (q (q (w 0x32a2628c91911f6 0x15d419782230e1e 0x2a6c1c8807115a2 0xd9452683ef07ea) (w 0x131c266891706a6 0x314425b84cb0992 0x88e02c891911f6 0x2c642b9865d0abd)) (q (w 0x8cc34f878d122e 0x352c1d08a9b14d6 0x13c40688ca90722 0x258461180c511e6) (w 0x246447d832f004e 0x1caa32ec4fb0356 0x29c04b800b0882 0x28541e485b707e6))) (q (q (w 0x197455985430912 0x246447d802709f6 0x30fa32ec22300b2 0xd4c5be83651a96) (w 0x197426584c9098e 0x16448c88fb0446 0xccc5b642238666 0x230c5a385e7014e)) (q (w 0x2edc1d08bbf0a0a 0xfd423f847d141a 0x88c02c890706d2 0x164c21e89ce8cbb) (w 0x11bc57c469f986a 0x2be65c082a68e57 0xea42c9815517dd 0x2be434f84b1095a)))) (q (q (q (w 0x9c50684fb0356 0x1204579895f08ee 0x1f3a57cc65d0446 0x2be25b6c82509e6) (w 0x88c23e80590e56 0x2e9c0ac8bee95f3 0xe9c20180d10b26 0x6ac5798af9065e)) (q (w 0x120423b847d141a 0x19744af822309f6 0x10e45304af9804e 0x88c65a8af88873) (w 0x2be6111847f0666 0x213435c822d03d1 0x13ac4ca85d1106e 0x17cc1318ddb03b2))) (q (q (w 0x17d429c853b1b52 0x1de241bc20b0c2e 0x2be46a24225844a 0x13ac3dd4af98cba) (w 0x28448f4bef8f6e 0x2bec5b640a18632 0x2d3c33e85cd065e 0x2d1c0d5847f12be)) (q (w 0x2be42408af3141a 0x32d432e83330446 0x88c32e833319fa 0x1de4279876c8447) (w 0x106450689188cbb 0x283257cc2230826 0x19725a6c47f169a 0x10842e68afb037e))))) (q (q (q (q (w 0x120423b895f15e6 0x2db448c822308fe 0x2d3433e465d865e 0x2464111865d15f7) (w 0x1f3a32ec22309ea 0x3145b58c3589e2 0x209e61a882698a3 0x30d611183730cb9)) (q (w 0x1c9a13ac1bf04e9 0x34425981e50ae6 0x25a46a58b050b52 0x314431d86ab1536) (w 0x314278876d04ea 0x2b4448b832f104e 0x9c30b8c3511f6 0x101c20a8af907f2))) (q (q (w 0x88a628c2230cba 0xc044014c6f89ea 0xfac06848038ae6 0x2bf438688c311e6) (w 0x16457c80270a0a 0x88c32e8407081a 0x31bc6288c3511f6 0x293c401860c804f)) (q (w 0x1db413a80271742 0xcbc50e80c509e2 0x314461a88fb15a2 0x2be41fc861718de) (w 0x88c32e8407082a 0x13cc40840278666 0x190202cc0270f9a 0x1abc1a042238c2e)))) (q (q (q (w 0x19f42e685f30e92 0x6ac5068617169e 0x120457982cd09f6 0x16448c847f12be) (w 0xc3c07687aa84eb 0x164c5b681551352 0xdbc50384390d3e 0x283423e88c30e56)) (q (w 0x24e430387490d2a 0x2bcc16685f30e82 0x15d402c89190902 0x173430b8715140a) (w 0x2e0221cc67d12be 0x9d421c82a70e56 0x283423e84770a0a 0x2f4213ac91908fe))) (q (q (w 0x1d742e184fd1656 0x11bc2e685f30e7e 0x2e9c4ff867d0852 0x11f423b861704ea) (w 0x120457982cd141a 0x16448c847f12be 0x10a42a884ac84eb 0x17cc39f875d141e)) (q (w 0x185c5a7867d0b9a 0x2bcc1668a0d08fa 0x246423f895f0902 0x10e65508a0500b2) (w 0xf7422388491755 0xb9c4cc897306f2 0x28341dc845f1556 0x1bec28d8aa3003e)))))))))) (q (q (q (q (q (w 0x2bcc16689bb0e7e 0x14bc02c89190902 0x3852279ca0509fe 0x283c1ef83790a1a) (w 0x15cc214855b0b4a 0x19f43f782a708ea 0x146c1aa801f09e6 0x25c43ae89691546)) (q (w 0x26ec39f87470df6 0x13fc21c87150a5e 0x11dc22f8617140a 0x2bcc1668a0d0772) (w 0x246423f895f0902 0xf7e13a8aa100b2 0xa045b682fd0299 0x26ec39f875d1342))) (q (q (w 0x2cac33e84290e2a 0xf7c5d389ff0806 0xb3413a8aa10a06 0x11dc23e8a0d15e6) (w 0x11fc4af80590902 0x10a42e342759232 0x28342f989ff0e7e 0x2b3c53043df8c2e)) (q (w 0x11bc5e88aa08873 0x10a448c847f1332 0x289c2828a050e2a 0x9d448c8439086e) (w 0x11d613a891915f6 0x1d24342827304c9 0xb342b685f30452 0x2bcc21083cf0b9a)))) (q (q (q (w 0x11dc506888f12be 0x246430b847f0902 0x16623a827500b2 0xb24140849d0a01) (w 0x9d402c8afa88eb 0xb244db40599232 0x9c27887cd04eb 0x12b423783ee893b)) (q (w 0x204a279c0590e32 0x164e01387cd09e2 0x2e1c2e3cc7512e9 0x171a320c8f30a0a) (w 0x25cc54b45c78a0a 0x23cc3208ad10b8e 0x245c5cc8a1512c2 0x254c27d84f31536))) (q (q (w 0x171e256839100b2 0x9c21a849d104d 0x12744e785c6893b 0x2e6450a8961122e) (w 0x2f422e3c4f300b2 0x2b42320c3811692 0x190454b89f112e6 0x113c59a84970722)) (q (w 0x28544b08a6b0b8e 0x141448b80591732 0x2e3a2e3c4f31536 0x32e2320c0591a96) (w 0x246ff8325063a 0x9429385450a8e 0x2612012c97506da 0x1a2c52789630b96))))) (q (q (q (q (w 0x209c0bf84f107ae 0x164c0138cb9086a 0x23c22c8bda864b 0x326417d81d5149e) (w 0x29ac0128a97064a 0xd9c27d830b0a0a 0x2e6450a86410b8e 0x96258805909e6)) (q (w 0x1a3430888ff1b49 0xb3423082b70b96 0x13c41eb878d0502 0x23cc4e78435104e) (w 0x9c258812b004a 0x308c4b08a6b0b26 0x2e6450a86410b8e 0x225a012c05909e6))) (q (q (w 0x259c1fa8325814e 0x110424b80070702 0xd9c27d8025089e 0x29ac50a86410b8e) (w 0x9602c84f31732 0x245a278c05906e6 0x35a425644f38b9a 0x942098505081a)) (q (w 0x239c47945c780b2 0x239a320c36d07d6 0x1904461465d875a 0x287420685c70876) (w 0x13c401284130a0a 0x2c0c0f145c780b2 0x2b441fc852f11d2 0x245c02c80250826)))) (q (q (w 0x13c454d896109e6 0x2a5c2e3849c83c7 0x13c44b0891703c6 0x25a4632826483c7) (w 0x185c39a87310d0a 0x19044d980710b86 0x104c56883f9093a 0x13c46a580d1004a)) (q (w 0x13f402c88c10852 0x13cc0f18b8b0a06 0x164012841312c2 0x945fc84f1122e) (w 0x1e380b2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,98967590600839),(6,98967590600871),(7,626446022704158281875865084041),(8,657604719695413264),(16,62871485144761566481203340),(18,990912328504688735),(19,1499231),(21,1044962122311057576),(22,1035947774887903327),(23,14630510679),(24,4464621029226828791833),(29,455612715245090992391564951686),(30,128103306305670),(31,1035947771666677855),(41,16616688715103144019930474951534026758),(44,990912328370471007),(47,8486466158036507517062),(48,130305953980587),(49,1666395640982986802),(50,1121528814205788361),(53,797222905616375946),(57,139104932716704),(77,41875550215044409461564030609057431584),(78,188022595969094),(80,5111707024241641313794178700017693),(98,14362820694),(101,98416425255046),(104,120960977551507),(107,15385093523058551136273),(108,1053962166485147738),(109,3122240453370060352856836095339397995703648263),(120,12322906976431257542726),(133,129207314817231),(134,515045622718517796941633175627),(139,1121483178768482438),(140,963870386017198219),(147,1135026963469008991),(161,122407096840672632358789126),(164,1825580289944514897476308764278790),(166,129207784546474),(182,981886983952629915),(183,116562259992776),(184,981902926334255239),(188,76171514199765411257778348),(196,66499000599488434212601996),(197,959370085461631116),(203,14765203601),(214,8855148809893817745441),(220,86871082917903),(239,91819019944070),(240,623994324019996159026714984582),(241,1135028067074555999),(242,124804368777350),(243,911232676960712175905661231149),(244,14905419600110310195234),(245,92918531571846),(246,95117554827398),(247,99515601338502),(251,194620672491619),(255,13208413748962376736809),(259,6125540270295956658545212006924322),(261,1080983771161690207),(262,1040455772025569414),(265,7302553858654636807934968194465862),(270,101716705247376),(271,72543223797119520225738892),(273,28714202090879456077152278),(274,981897978128883728),(275,130302598029450),(283,11585037196439035527179),(284,10994736881380184383498),(286,102266125508746),(287,128654404575370),(293,126458200121478),(313,113260302041103),(314,4612231006214941007927),(316,11585118260682304167978),(319,11437247068317056942099),(323,11289668611578937106450),(326,102266796671155),(327,100067639189650),(328,102266662445202),(338,139102986346675),(339,1139547061006074068),(357,1396182408629731369),(359,11806492700365566509081),(364,1121521114201645228),(365,121506236194840),(368,136903963304096),(369,3505147116621345792022),(370,427872753476173838),(371,37783396483988588099002460),(389,139104865706157),(402,515045625559591130262144147590),(405,5111711970866114490478215791067284),(418,2028466290842674116885172300431366),(421,14794739153262386675778),(432,12027664488512367419398),(435,9335169525960714928335),(437,968388282986668167),(440,8560329705974331457736),(441,14430118095),(442,576504185160458262),(450,1121528813870252208),(452,132506990485680),(455,138554573168781),(457,68725785231389),(461,12175256455500821782538),(462,12175328513094859710474),(463,6775141880085588885621298107613254),(485,111611974123661),(491,711652309847171095),(495,581898015085397581177972785202),(512,1540278906819895327),(513,129207314784410),(525,14430118033),(526,132505379938449),(528,14228791441),(538,117660227911766),(540,8634067138824709480654),(545,981902930159517831),(548,112443752373287389384572978),(550,14027448473),(552,986405979695562898),(560,36574286115857430265389106),(564,5801279234161443803774831741747232),(570,563016479378202679),(578,14430077081),(582,16711778457),(608,8855274911783164182555),(609,247616118703174372530829410332),(621,990912328907784352),(625,1139547609218121885),(626,56825306493165181198278796),(628,104584701383993040281280543),(632,990912328974450783),(633,9298122870339411026015),(640,175930249535544),(641,1884387),(642,1917155),(667,930969599633468175430514532391),(670,931039717589282765553613455432),(671,2028404386284037923462673126735878),(672,891425031574052344718489354278),(677,1121523315976364201),(680,623996742093032377856596467912),(681,11585690271164783878194),(690,9335137998015349203089),(695,139104597278893),(704,1085496717980573866),(705,14905473674646081077292),(706,2515288693821595256373964144181282),(707,13429788193594314162220),(713,117658348150838),(716,1121528812594897041),(717,990912328437588107),(720,4722789852023024173073),(746,8670987648569691422859),(747,1121528813198770333),(749,26296202859679909463449614),(750,224307486441571),(754,1117027413601517748),(755,596757829619378413292138127536),(764,1630362445917470779),(780,28455207006),(787,14351864145614343323654),(788,8117553796213210980506),(789,14499438098204019736582),(790,14647012050793696149510),(791,14315123789751604543522),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,229255959691314),(796,3449143),(797,4612194984014522048544),(798,3514655),(799,3547451),(801,138554572284028),(803,3449113),(804,4722848419710847377458),(805,3547417),(808,3416349),(809,3383583),(810,2580767),(812,120960977199261),(813,6715335502891617730614),(814,986405980031377547),(817,3318049),(818,3350817),(819,14794739135668052885538),(820,166033168457770),(821,563001634427650090),(822,28992077918),(823,1067474072664457421),(824,9335016375533689962582),(825,3186987),(828,3187043),(829,576493740471091214),(832,20335034462),(834,3547439),(835,3186995),(837,136349642858551),(839,129206173704365),(840,132505983910064),(841,1544767111539646486),(842,3547447),(843,3383611),(844,481918149437112334),(845,3039547),(846,109415461452963107158966287),(848,1612345298024710199),(849,4868347823186759079814857201803338),(854,810742502202261534),(855,3547457),(856,14647165200672710262850),(857,2028448957264014187361744988487686),(858,3285347),(859,3285353),(860,14942313105852063088706),(861,1035908187906162790),(862,15052993570294320398402),(867,3023183),(868,1508763056686776390),(869,3481935),(870,3514703),(871,37783101309053011734274065),(873,1414189110893436978),(874,1139547061005811892),(876,3449175),(878,3514711),(880,3383643),(881,3416411),(884,3514715),(886,4722789854222047428625),(887,1080944184179867760),(888,702641815480746012),(889,1116972981198831736),(890,1053922586415644778),(893,3383655),(895,4722789871818260496410),(896,3481959),(899,10551929453568162258970),(903,486447588594638862),(904,1139547059864731801),(905,3481963),(908,120410953343179),(909,15089999657227509891106),(911,1657391190909968464),(914,13208413754460539248710),(915,129757607059595),(917,74962256307231710244397256),(918,3416435),(919,3449203),(926,1544791853705740358),(929,139104060145821),(930,114363102478407),(933,316940156329556390618482655263),(934,41875712501564385193233498910488133839),(936,563016480183779388),(937,11585118278274758623261),(939,7896026205551489368087),(941,70375052902432),(942,3383667),(943,4722929496601989464156),(944,28186771550),(945,4612231016111955312734),(946,576517383259873359),(947,98968060395688),(952,11806492700365767835677),(968,1053962170176192607),(983,1085489020191482032),(997,2454431560583041301546289728946210),(1011,819754099772031030),(1013,837749804301860922),(1017,963869287847886934),(1019,1080983767940464735),(1021,136903896252623),(1023,563012083009699920),(1027,316949224343168704206558650393),(1029,1134987379708313724),(1043,963872585442648122),(1051,4192951198304584141471431591120319278016299046),(1053,539769060099315557196938428422),(1094,13429788191944845393964),(1095,14228791499),(1096,113813011112078),(1097,166029074620433),(1098,2629919),(1099,7674777888648294695046),(1100,74961518347386323484606623),(1101,157788509012000),(1102,10551947470165694996502),(1103,770202407363797126),(1104,1058459725644046478),(1105,38689094467773164385648654),(1106,3449209),(1107,3088705),(1108,4722911482203211235360),(1109,927825091356794911),(1110,3383599),(1111,1693419988130340967),(1112,8486484160886587252763),(1113,27717009502),(1114,571996609764141094017264181270),(1115,576527280542302264),(1116,1117010369157464159),(1117,4722848424660931493926),(1118,544999334170386526),(1119,15200693644017212915768),(1120,1058466873409683663),(1121,9150666051479267770566),(1122,116562125701262),(1123,13651730155007929761874),(1124,4722875446808451604497),(1125,116562259992721),(1126,954876934080757899),(1127,3547423),(1128,28723642462),(1129,1080949679992578107),(1130,114363101986887),(1131,10551947470165694996494),(1132,623994626066929597993777872991),(1133,166033436925966),(1134,11142887365098558701582),(1135,113812742217870),(1136,1396182408629731366),(1137,76473708761179823231574216),(1138,1657391190910009385),(1141,37782437010074333683646490),(1142,1139543212648366288),(1143,1040449725315334286),(1144,120960977207450),(1146,3468348217263261040654),(1147,9298280541963685331113),(1148,563016479981961245),(1149,119861130018911),(1150,2842939),(1151,3416379),(1152,316950432973840415854866948125),(1153,18777556488058129388781529378379333666),(1154,121510733422799),(1155,1040449725382910154),(1156,139102113759385),(1157,16980353224),(1158,1139531116141191322),(1159,132506722140336),(1160,3481903),(1161,70730204160228680669446282),(1162,16980353239),(1163,1135024764445753439),(1164,117661569892447),(1165,1139539913509134509),(1166,3383607),(1167,544999330613231648),(1168,2629943),(1169,4722614201742019207190),(1170,1139531116476776608),(1171,2810143),(1172,28412966809682179250143254),(1173,3800439154584316362778),(1174,1135039057962598461),(1175,576517383460937742),(1176,1053941280395296874),(1177,1117010367546572857),(1178,139103053766856),(1179,1396148323769171990),(1180,3416445),(1181,100066228912182),(1182,1414163272303042586),(1183,139104395960529),(1184,3357699279667662995482),(1185,136350046101534),(1186,9298280537558256320614),(1187,136353804197974),(1188,1135022013384884302),(1189,9187528005075795230806),(1190,70730683825120790760251596),(1191,127007486189734),(1192,3210048738393644539918),(1194,1035947767908458579),(1195,138548934582331),(1196,1035930179346415677),(1197,1117012564959494239),(1198,13208413754460270542886),(1200,1117010365936238687),(1201,1053929181136314398),(1202,4722789838828884639758),(1203,16174882992),(1204,3481969),(1205,8634058125577939419334),(1206,1139539913106604205),(1207,1693423837025083448),(1209,4612231016111888195658),(1211,11585118287070851473434),(1212,936862535571259531),(1213,1711436585998450748),(1214,4612208486565724749856),(1215,1035947773277192231),(1216,3800457151938784657422),(1217,623991299897350923215826255904),(1219,576527279736995896),(1220,316950433453554850310979813432),(1221,28714165183879958476595226),(1222,3947868974941875781646),(1223,4722848424660461805623),(1224,2028404384168011861222355525255174),(1225,264949393987766173110248816646),(1226,1693423836756353080),(1227,1135043456143368222),(1229,1360145915297710094),(1230,1117021357562339383),(1231,923341288442667156),(1232,1666400589724663858),(1233,767614100285683726121861111835),(1234,981871590386688024),(1235,15906562251),(1236,1396148323836420118),(1237,1117021362931564587),(1238,132505379938511),(1239,1139531116342476954),(1240,129207784136843),(1241,1058466322848465038),(1242,8892294512816187121750),(1243,37783396402912796736946231),(1244,1441222257623359520),(1245,13872496541113814605880),(1246,1139543212648317098),(1247,139104597278781),(1248,76472675234545006568472608),(1249,1139544862318485724),(1250,1666385743700254775),(1251,1139531116342493384),(1252,16645005492),(1253,28714202090878904777777174),(1254,936862535503831185),(1255,990912328639144083),(1256,3984978645767349035034),(1257,139104060407989),(1258,1630362445917274171),(1259,3416427),(1260,134704537428114),(1261,9298244509316563935374),(1262,1085497268072161425),(1263,981897980947456058),(1264,1085497268072218825),(1265,1044962122311188519),(1266,1135020363916157006),(1267,1058466323049865370),(1268,175928236245024),(1269,995408229805039670),(1270,1134986279055695888),(1271,932356186828955783),(1272,623996742093014357411175727311),(1273,1657393389933256784),(1274,3449191),(1275,1040449725315760270),(1276,1035927977034801206),(1277,114363102093451),(1278,14832853192),(1279,129207314825421),(1280,14832730312),(1281,1810641),(1283,120410617782426),(1284,9150670557827942711496),(1285,16443343048),(1286,1761484),(1288,120960239001757),(1289,120410617741466),(1290,2040012),(1291,14228750535),(1292,120960239001743),(1293,936862535503847583),(1294,14228791503),(1295,28521611278),(1296,932356186828955793),(1297,132505044336838),(1298,1117012568180719711),(1299,16174973137),(1300,981897980679020598),(1301,981897978665754648),(1302,614088989689740372977409851544),(1303,119861130412127),(1304,14765596832),(1305,139102919401632),(1306,139104060407869),(1307,16980476117),(1308,120960977641674),(1309,1053959974374162527),(1310,963883579619401744),(1311,1080981572138434655),(1312,9335151511563211866284),(1313,1135026966354985116),(1314,98967590625448),(1315,8633787863964255625246),(1316,117661570228358),(1317,1139539913039519931),(1318,1058466322915647686),(1319,139104597270716),(1320,986406529988247702),(1321,3505129099474258567190),(1322,819734300642762767),(1323,10551929440923711389721),(1324,68727597678648),(1325,14295892128),(1326,4722848418613416312911),(1327,927840490828922958),(1328,8634067138824709456076),(1329,1441220603993653277),(1330,9298244509318241820880),(1331,13356005721448725102666),(1332,1135007165749616694),(1333,1671321),(1334,175929980878873),(1335,1058470171474796714),(1336,86441664356061815668711446),(1337,1040449725517127830),(1338,7674777888648898789520),(1339,262466865186225991416331452422),(1340,1139539913509396685),(1341,1139539913509298381),(1342,3357699252176986251278),(1343,3210048751038095417370),(1344,27918336094),(1345,13429788193594314154028),(1346,15200693646216236204092),(1347,4722789854223926706202),(1348,4722789853673566847002),(1349,37782916841614476011069469),(1350,4722789852024635015190),(1351,38690090763120168722120729),(1352,5940563244597837381766),(1353,114363102478471),(1354,9298244509318241714380),(1356,14765654049),(1357,1053959971152937055),(1358,1950088878576943126),(1359,8486466158589753508040),(1361,13208413754460270772294),(1362,1040455772629557383),(1363,11585037213481465954335),(1364,8671005660219488985293),(1366,11437373169657520209951),(1367,8707921672962785788108),(1368,1058466323251216591),(1369,1121528814205984976),(1370,10551893412126692425745),(1371,1441214006856777753),(1372,9335151511563212128460),(1373,11143175551487534530598),(1374,262474119589653374185372729350),(1375,120410483171473),(1376,13758603409),(1377,70375052869664),(1378,544997684231471136),(1379,8892393607397393236000),(1380,145657470096019569166547312004427082432546),(1381,76473450461721297466007696),(1382,120960976576539),(1384,1080981568917209183),(1385,1085494517279621265),(1386,4722789838828884672534),(1387,614073271440088721703009779742),(1388,69521130771167260804972683),(1389,4746653365566915466453483746058440),(1390,579425459663930110651060027592),(1391,7708172398800220013483082117505053),(1392,1139544860908806301),(1393,9298240006267967611082),(1394,9298240006267967471818),(1395,16617195862012337906097615151594356742),(1396,76473450479738995181469900),(1397,3984978661712348241999),(1398,8670960626971927077021),(1399,990912328102273183),(1400,114363101405199),(1402,10551929440373620023313),(1403,2535581007851665260734022372622370),(1406,76473745650166570851860680),(1407,120960977616923),(1408,1445724207446843472),(1410,76171182131347190535807180),(1411,1035941176207327271),(1412,4722875446807511892000),(1413,12765709898993713274909),(1414,1139543212648267957),(1415,3039579),(1416,544757697290793403921059741836),(1417,1062978719844114637),(1418,7626953603621189602768032213958711),(1419,76473450484245341574242449),(1420,139104865845468),(1421,14020088512500718198876),(1422,203424885801010),(1423,132506990485703),(1424,12619077196526933065735),(1425,12322848430735546228806),(1426,8855419025868774957083),(1427,1378133375638200343),(1428,222108463186019),(1429,1085496717980950733),(1430,297137347494716228791800496162),(1431,127008761258150),(1432,576524530555273298),(1433,139104396075209),(1434,990912328907784394),(1435,8670960626972397043917),(1436,129207314858189),(1437,132505916833952),(1438,1139543212312682703),(1439,1441220608355950633),(1440,68725785452576),(1441,1540287703517159503),(1442,517282369375258677201055587897399556145186),(1443,132505916858528),(1445,13652184952591946137682),(1446,139102986625233),(1447,1139547061341618381),(1448,70730278001254219290099916),(1449,13577380161131920351249),(1450,1414224295265525810),(1451,121510733349021),(1452,16980582641),(1453,1540278906014392339),(1454,1085496717980852429),(1455,139104060317884),(1456,16711868620),(1457,1121523315976560841),(1458,1044962122311319758),(1459,1085496718383546573),(1460,11806492736649853075488),(1461,175930249535520),(1463,1139547610493149365),(1464,1139547609687875765),(1465,1612416766616059942),(1466,97318256050320),(1467,129758144544970),(1468,129758144053347),(1469,1139531665762648237),(1470,1135039612953878729),(1471,86441664356074460052430873),(1472,130306826453197),(1473,986403230916870298),(1474,1139547061341356205),(1476,15237947467412210933847),(1477,76171182131347190535864527),(1478,990912328907776202),(1480,166031557738513),(1481,1044962122311327951),(1482,1035945575999725770),(1483,129207314849999),(1484,120410886234317),(1485,8707921672962383143112),(1486,1058470170803519626),(1487,1116992773615460380),(1488,1103511116020621519),(1489,990912328907743437),(1490,986399382491603098),(1491,1139547060938899656),(1492,1040445877025063113),(1494,11437508292489815449622),(1495,10551929453568162258958),(1496,127558852329543),(1497,1612398074985767010),(1498,100066833784975),(1499,14832722120),(1500,114363102478351),(1501,9298244509318241714379),(1502,9187564043225576104141),(1503,1058460275534569670),(1504,1085485721589465289),(1505,139104060276936),(1506,139104396075212),(1507,86441553801713007995387935),(1508,1134990677102207000),(1509,1044962121035997319),(1510,1657391190910009447),(1511,1139531665762771132),(1512,1117024664487215302),(1513,100067437764751),(1514,130306356682952),(1515,9335151511563212128465),(1516,76473708756678421285077164),(1518,188022595969046),(1519,1085494517682217105),(1520,563016477901783072),(1521,232760536037143348928926007322),(1522,16711901386),(1523,1540348726613663766),(1524,1139543211507310793),(1525,139104597410001),(1526,139104932724896),(1527,981897978934190108),(1528,4722789854223926640666),(1529,8892375600151817486536),(1530,9335174030110165172429),(1531,8634067138824910782668),(1532,16711819471),(1533,16913440948),(1534,104575551798932480008347677),(1535,2150183023526277184971203076702218),(1536,6715331001493094449206),(1537,136351656902713),(1538,7674755370651767914550),(1539,579421832554398342737652990090),(1540,968387729405624455),(1541,2535600816102142132265419658395682),(1542,1116992771535577142),(1543,1441220608355901472),(1544,122407096840658888262115334),(1545,14832697501),(1546,13429788193594314203180),(1547,129206643695786),(1548,1085484072322023622),(1549,262466865186225991416331493382),(1550,1058466873409716431),(1551,136905372819688),(1552,563016477834674208),(1554,120960171901073),(1555,10537345169),(1556,1085497266528559277),(1557,544755278406032920444406988938),(1558,255045873673483131460744527882),(1559,10551947455322220896270),(1560,1040448076048335047),(1561,76473081472792229632860314),(1563,20268245006),(1564,1135026966690234463),(1565,986403781008212107),(1566,117570471193471488694116358),(1567,1085481323207401670),(1568,113812943978638),(1569,29058482190),(1570,8892141388778314014750),(1571,114852675792886373519163437),(1572,16616688737389691836617105506075492358),(1573,3505147116621547118614),(1574,1396148323836420134),(1575,1441222253462396945),(1577,1441204111319179281),(1578,139104060244156),(1579,1040455773166624934),(1580,1860096054423994406),(1581,986402131404865678),(1582,8523413693780991590534),(1583,1058470171944542378),(1584,203423811911730),(1585,981870484633411611),(1587,936862535235256395),(1588,11031603344631304355874),(1589,70375052754982),(1590,29922832695026112912244742),(1592,1121528814205984944),(1593,8855139785649448001595),(1594,127008760782983),(1595,15638102220),(1596,4612167955818278551566),(1597,1657439570428305516),(1598,113808983597131),(1599,563016477633151005),(1600,1121528813870399654),(1601,20268245034),(1602,4722848418062922276878),(1603,3505273217411516145681),(1604,113810192179353),(1605,1139547610761617589),(1606,114362834026656),(1607,76171182140359338062487722),(1608,1139544862318485692),(1609,936862535503691847),(1610,1139547611097432272),(1611,76473745650166568704188588),(1612,990912328639144093),(1613,8892398125847945208020),(1614,1058466322915647630),(1615,1080981022584717456),(1616,76473561182725833286451372),(1618,1646745),(1619,132505178193935),(1620,12281397278),(1621,1139539913106628796),(1622,120407261946010),(1623,927841589400092687),(1624,1139545409590984885),(1625,16980254908),(1626,14832853207),(1627,995395579582996534),(1628,837756402579759239),(1629,4612208486565456117789),(1630,136904970035414),(1631,1612347497450889254),(1632,1058466322848104590),(1633,13208337187767973437495),(1634,9298194954321929101383),(1635,9298276032309361516649),(1636,1062978719843827884),(1637,1121517268192886986),(1638,9298240006267967209642),(1639,9150639029324163661929),(1640,1116991675178483832),(1642,1135024761962668118),(1643,1666395640378908759),(1644,14832820381),(1645,124806650757288),(1646,4722911480553876996152),(1647,1135039055613829232),(1648,9150566931049000927325),(1649,1035945575932575905),(1650,113643749955257346237980728),(1651,990912328102273181),(1652,1914098568693375056),(1653,120410617364555),(1654,8486430102296889712670),(1655,62476251402708055010567875212901515298),(1656,708167594684214036332414230542),(1657,9187564043226314096808),(1658,1053944574500069427),(1659,963853886832238615),(1660,1053944579600334891),(1661,711654509138894875),(1662,119860593147999),(1663,6862891406993494630427),(1664,7896044219949998620695),(1665,963870386016215063),(1666,1035926881885814886),(1667,13208332681419566997559),(1668,117269494108169190139822114),(1669,1117019163639873575),(1670,1121528813870096557),(1671,233104854622302),(1672,11437373169657520111647),(1673,50180385245267462592221979176201240582),(1674,11806492700915456532505),(1675,11142887389289425362958),(1676,11807051242930184871992),(1677,16644964481),(1678,5132066196407619980652129329676442),(1679,1035914785915191329),(1680,66526762164256),(1681,1117027412125221016),(1682,8744693534779314937998),(1683,10552181672741024563231),(1684,1711436585126035516),(1685,3948013091777675517969),(1686,963857187447382031),(1687,7708226811946787259666526789664825),(1688,114363102445583),(1689,1040445877024596103),(1690,1914089222441812010),(1691,1058466873409659027),(1693,1058466322915647623),(1694,1085487920612253835),(1695,117570471175457090184601610),(1696,1121530463808970936),(1699,4612194984015730294826),(1700,1085496717511073962),(1701,1058463573800632415),(1702,9187442431183571853367),(1703,117653515804703),(1704,4722848424660931526698),(1706,16711917725),(1707,122407096840658888262115343),(1708,38689094571355955815170065),(1709,487304290122605574901487157182466651111458),(1710,139102986404000),(1711,1121528812259319953),(1713,136905372696736),(1714,175929981067296),(1715,4722789854223926747162),(1717,136903090503837),(1718,708149460649332364503163338776),(1719,136903157612701),(1720,136905372819687),(1721,226507985748024),(1722,9335174032310597722319),(1723,503638508511075218679651362702857299361826),(1724,67133518578305132504567109716080394274),(1725,14942159955973921456143),(1726,166030215585830),(1727,1139543212648169648),(1728,132505916407953),(1729,132505916399761),(1730,132505916383377),(1731,136903090479249),(1732,136903090495645),(1733,1121522765751042255),(1734,1657386792259280913),(1735,10551960991959693385750),(1736,10551929466762301792281),(1737,157786026205206),(1738,4722911480553876996176),(1739,262471398731836522570574807046),(1740,8560329705972183736487),(1742,4722722300228375150609),(1743,1116992772810154000),(1744,13466420430076284846086),(1745,38689094625413994817773590),(1747,8043708243427744768027),(1748,206716776947813),(1749,8043744286519219970071),(1750,136128068440738034159215693611858126782470),(1751,1139531116342124698),(1752,66498483964537087903039633),(1753,62128715694112),(1754,13208332681419566997542),(1755,8855491110951476633678),(1756,1117005969499996217),(1757,1139540462795194525),(1758,1080962878159519856),(1759,13651032017342168522807),(1760,1855551774074306620),(1761,936862535504150543),(1762,9335174030110903369933),(1763,130304208887976),(1764,12765628834200420605963),(1765,128105185681579),(1766,1612347497450889271),(1767,1080992565912535083),(1769,708177872841491411418101317646),(1770,9150269673679834308631),(1771,8855473044873370263623),(1772,9150566947541339070491),(1774,9298240005716868702286),(1775,8670987648569691291786),(1776,9335137998015013798060),(1777,9298140900131283918875),(1778,708167595791243879977809338390),(1779,623996742056120819229735501880),(1780,9150666051479267893455),(1781,1135035761441079339),(1782,1067474072664383642),(1783,1040449725651345550),(1784,8043618171433854951451),(1785,708167594684214036332414230550),(1786,38690238436166247341867100),(1787,1040455771018895529),(1788,8670987639219748421766),(1789,1117005966950203407),(1790,175929444204576),(1791,76473708761173775380611253),(1792,128654740119690),(1793,9150548945242827260056),(1794,9297861642867312123931),(1795,5111736737223424341354503776206880),(1796,132505916407961),(1798,8486484144393913065499),(1799,139102919458976),(1803,15052930516600733884422),(1804,11584825526706189361181),(1805,11585118260681968443421),(1806,76472306623941944652587035),(1808,981871590654828571),(1809,544997684231274521),(1811,2535548813854562320350263904632866),(1812,131953677172766),(1813,986399382491603083),(1814,76472638732920062094139546),(1815,55616380669045303061651592),(1816,24830951459),(1817,76473708761179823500034248),(1818,9335169526511544582330),(1819,614091105900292572028834799814),(1820,76473708761179823164465352),(1821,9335137998015013822650),(1823,1085481322938507406),(1824,136903896195275),(1825,8670956116774760267930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0449e869b0b91 0x209c0b589b109fa 0x5fc17d812b0b26 0x12cc21486110602) (w 0x104c1b3416b81a2 0x78c02c802509e2 0x352c0b588c085f7 0xbec1708afd0bbe)) (q (w 0x101c2788a1d03c6 0x1640128413081a 0xf245e985b4804b 0x241c62b8def129a) (w 0x1f34276881480b3 0xd54350416b804e 0x16401f8e3709fe 0xb342f9873f0df6))) (q (q (w 0x185c2408477134a 0x5ac67e88fb004e 0x943c8895b0b9a 0x43435141e38a0a) (w 0x13fc3fb85cd19fa 0x23ec0f18de9007e 0x943c8895b19fa 0x14dc031410d8a0a)) (q (w 0x1bec3ae88a50a36 0x13fc2d287210e46 0x37a42ba803f0a5e 0x4341fc84130fee) (w 0x23ec30b87910a0a 0x256c2e6816b19fa 0xe8c506410d804a 0x28242c58a0c83c7)))) (q (q (q (w 0xbee23e81e3120e 0x257224ec1e3120d 0x1cfc1aa86fb0406 0x23ec0f188af07de) (w 0x127401f8cfd02d6 0x33f447d82fb0fee 0x49c086895b0b9a 0x283447d410d804a)) (q (w 0x5ae164816a89db 0x33f4086840709d9 0x9447d847f004a 0x141402c8de8821b) (w 0x13b61e48b1880b3 0x2a8c1aa896b07de 0x1fdc4dd873f0df6 0x16401f84ff167a))) (q (q (w 0x23ec013847702d6 0x256c3c8810d19fa 0x9447d847f004a 0x9467e88fb06e6) (w 0x11dc23e8ba682d7 0x4340b584f188fe 0x1d5a012c02511f6 0x32d4012410d87ae)) (q (w 0x253c46c8ad082d7 0xae430281f90aea 0x1d243a086951272 0x29341668a9b0be6) (w 0x29ac1c082db021a 0x12dc013861709ee 0x241426589170b26 0x131c26483531232))))) (q (q (q (q (w 0x132c279816b004a 0x2582279c16b004a 0x5ac26484f3142a 0x2df44f8416b804a) (w 0x2532279c381149a 0x1d3429bc907078e 0x23ec01284130b27 0xfa2d2c16b19fa)) (q (w 0x16943fb8de905ce 0x256c25b87910a0a 0x33f423e890b024e 0xfe0b5802511f6) (w 0xf1c1e989071411 0x9447d8413141a 0x2b8a093c16b19fa 0x2834012890b078e))) (q (q (w 0xfc093849d0a06 0x5ac47d8cfd08fa 0x2622012c02509ea 0x11fc012403f8c2e) (w 0x2942012c16b11f6 0x151c13781ed02be 0xf241d48bbb0b6a 0x834239846f095a)) (q (w 0x9427d81cb004e 0x49e5068b4f0a0a 0x2b1a0b5c1a50049 0x9c40f879305ae) (w 0x72c6fd898c85cf 0x12764198883004a 0xf24173868b158e 0x7e40b584b30662)))) (q (q (q (w 0x1204093836f0a56 0x141401284fb0356 0x31e44064127941a 0xdbe4c1887c85cf) (w 0x206a2d2c16b0965 0x6ac013882105ce 0x49c2a885a485cf 0x49e5068b4f09f6)) (q (w 0x20443b9807d05cd 0xb9e01281cb004e 0x16963df8c7f10fd 0x171e395816b14a1) (w 0x1bd440589730d75 0xe441d486ef0de6 0x6ac101809a8753 0x127204dc0250396))) (q (q (w 0x1a2c1b7809b1a16 0x7140d5802705ce 0x942e38331004a 0xffc31d409b8902) (w 0x204440d8773101a 0x247a173c81d1042 0x7140d58cdf125a 0x6946f6436f804a)) (q (w 0x2834012809b1632 0x12bc5e883a88137 0x11c40d08473135e 0x9404d810f0226) (w 0x13ec0938a0d0a0a 0x2860508c388137 0x13ec0d58595158d 0x49e4c588248227)))))) (q (q (q (q (q (w 0xee429281f9106d 0xb435288ad0a0a 0x22942fa852d1376 0x44c10589e90d52) (w 0x28340e28bef0142 0x289430b81cb0356 0x9c04d8a290d16 0xb601284fb0902)) (q (w 0x20d2000c00101b5 0x255c18c809b8662 0x6f43b440db804a 0x6860dd80a08227) (w 0x940d284031419 0x2821d4c02d09f6 0x28a42408a2b059a 0x2fbc5d38a25004e))) (q (q (w 0x9427d81ab038a 0xb61d4802d08ee 0x2860138cb71021 0x2fba1d4c4eb10cd) (w 0x242c50684df0342 0xb6c65a8a25059a 0xb601680a10902 0x31fa0d0c3a91099)) (q (w 0x174448143a98356 0x14e42f989950b52 0x2c2445289690a76 0x314c1ff86a90d56) (w 0x210c43b878910a6 0xdbc1d488851012 0x940e581ab0c2e 0x127613d88e088e3)))) (q (q (q (w 0x1f0462983ff1601 0x1f1c3db876b0f16 0x262c41a44eb8f86 0x27f444c80248b8f) (w 0x214a302c02d145e 0xd445fb464189de 0xb451789fd0c0a 0x204409387b68c0b)) (q (w 0x594601843509de 0x6ac0e284b10256 0x9c27d8a6b089e 0x2ce41a98a2f004a) (w 0xb451789fd0c0a 0x6ec0df876a805b 0x7246018a62824f 0x181601280270356))) (q (q (w 0x1efc2ba852f007d 0x25f418c892d0f82 0x154450d403f8b9a 0xdba33ec025005a) (w 0x1642d2867d158a 0x7140e48c0308ee 0xb401280270356 0x2884048802086df)) (q (w 0x49c01f4021804a 0x12dc27383d50042 0x6ec562402185b6 0x843e3888910fe) (w 0x304c16d80271806 0x120402c8593176e 0x9c1b78a5b09f6 0x1645044021805a))))) (q (q (q (q (w 0x24e4305857308ee 0x181436786a7110e 0x33843c3868b0632 0x7140e481cb0f8a) (w 0x21ac01680250c2e 0x220c4458027103e 0xcc4419403f8042 0x1f142ba8a8b06df)) (q (w 0x13ec2c98c13110e 0x21ac4458883007e 0x8601680250042 0x1c43528c5907e1) (w 0x185c10189810682 0x13fc2768027103a 0x13ec0d5888110f6 0x1ae406b81e8807f))) (q (q (w 0x14e429d89950ba2 0x1efc41e87f90f02 0x17cc4dd8da90bea 0xd0435386a9114a) (w 0x388c43c40d78c2e 0x264a06bc0d70f46 0x146c074827b0a66 0x13fc4918263056a)) (q (w 0x1e1c43e8d0b0002 0x21d444187a70f8a 0x191c40f88051082 0x35c456891d0df6) (w 0xfc1a086a50d52 0x1641dc8b3d1806 0x28340d581c50396 0x242c27d848108ee)))) (q (q (q (w 0xb401280270c2e 0x44c3c540018042 0x1e140df87a48043 0x1e2465d876a807f) (w 0xf4c5cd405993da 0x283450c8503005a 0x941f9890708ee 0x6000802d03c6)) (q (w 0xfc206bc1ed03c1 0x12b4259846f0346 0x1c644fe84fb004a 0x92000c001005a) (w 0x9c21a802d8662 0x4089c02f01d3 0x78e198843483c3 0x125c227816b0961))) (q (q (w 0x9427d81c90002 0xbd2000c1e113fa 0xc1c1198d9d1b4e 0x78623e800082d7) (w 0xbc012802703c6 0x24b466f860889db 0x1643c3453b9112 0x35e0f280d680b3)) (q (w 0x1eda2c9c64110c1 0x2c1a2e8c7b909de 0x1e6464381f90a52 0xcc421a84ef1022) (w 0x72c51e838b0702 0x401280270392 0x95c037452983c2 0x2092037c0ab0162))))))) (q (q (q (q (q (q (w 0x28427785f5936e 0x124451884351806 0x9401385930662 0x14a40f088b90002) (w 0x13b400085291466 0x36e06d8be08143 0xd3c1c081a71189 0x14a601280a10002)) (q (w 0x1692302c0f314a5 0x132c27945a59376 0x13b4000834f1676 0x13ce29481e10142) (w 0x229429385a50a75 0x1a9c35481f91272 0x1414093834105ca 0x231452680710122))) (q (q (w 0x9430b838b0702 0x2842768001069e 0x13b426684b709e6 0x3cc171836e85cb) (w 0xb9442f881f0f8a 0x78401280271806 0x13ec16d84ed099a 0xd9c27642e58a52)) (q (w 0x28627981e10142 0x4050849105c9 0x204c27788108003 0x13bc3cd40a1804e) (w 0x25dc40641e18f32 0x2072172c81b0f62 0xd9e40887731b1a 0x13bc07982e31049)))) (q (q (q (w 0x13b60508027086a 0x11fc2e881e10662 0x940e481c50002 0x16c41108b7489e7) (w 0x1812293c5b50ad2 0x11fc08945298356 0x85c47b453b8002 0x85e67985430a4a)) (q (w 0x11fc2798e411669 0x14ec00084f70912 0x16964fe84fa89e7 0x14ec00084f3091e) (w 0x277a279c4f50003 0x1a9434b816b0662 0x6ac0e28bef1aca 0x185c2128b47044a))) (q (q (w 0x28a45178001004a 0x314a0b5ca25004e 0x14ee00083f91602 0xb3423b8421044a) (w 0x9c5148a2f0002 0x18142408a2a8c0b 0x82c5128a2f1872 0x5ae0d084f302d6)) (q (w 0x1aa448e88a51629 0x20d0c6170d4a 0x13cc517820b969a 0x5ae517847f02d6) (w 0x14ec441803110f1 0xfe430b8b09198e 0x9c08d8c030002 0xdcc0004031837e))))) (q (q (q (q (w 0x44e089816b06e7 0x5760ae81610ddd 0xcfc16383190f15 0x27cc39486af13d2) (w 0x58600083f90c2e 0x2d1a0b5c4f90001 0x13e6000841f13fa 0x1f0c3c281bd1975)) (q (w 0x12dc26384cd0842 0x5440c346058002 0xfc5f08301125a 0x11dc506842107a2) (w 0xb2466f86050902 0x9c27c881d110e 0x5ac0898001004a 0x222420c8a0c89f3))) (q (q (w 0x13aa27cc00109f2 0x72c0e481c50752 0x220a1d4c5a3004a 0x6ac17383a902c2) (w 0x7240e280271806 0xcc42d180250396 0x1d1a173c4f9004a 0x185c2e685f319d2)) (q (w 0x1e9a1d4c00107f2 0x300c1d487870a76 0x17344414605804e 0x13ac02c8cbb0a76) (w 0x121416d8c03024e 0xf3426384cd0842 0x44c0008027096e 0x20ba02cc4f90b46)))) (q (q (q (w 0xb6e013881b08ea 0x9c23ac4811805 0x131c1d482da898f 0xea61e283b485b7) (w 0x18ea1dac8f10225 0x1e1c41987c5037a 0x5940a882db1106 0x10a421b8421076a)) (q (w 0xfe401280590872 0x13e417381130002 0x41c389fc80b3 0x11c43d442db8226) (w 0x940e281c90f8e 0x9c41082c90b46 0x314c0d0803085cf 0x1ea423b84210f12))) (q (q (w 0x222c16480010902 0x141441a80271042 0xed2018c4f900b2 0xb6c173803102ca) (w 0x222c27c8113004a 0x132c5a6403180b2 0xdcc08980010062 0x113c21c403188fe)) (q (w 0xb6c0898001144e 0x1a2c29d8a3c80b3 0x940e481cb03c2 0x9d405041a18142) (w 0x10d427788250062 0x9c0d083b502ca 0x28ec16d8113004a 0xc402c8a3f1172)))))) (q (q (q (q (q (w 0x16a42b982a68343 0x327c62986ab12d2 0x72c0f0868b147a 0xfe401286170392) (w 0x164c02c8a3f0142 0xb6c01880010342 0x16422784da80b3 0xc408980010872)) (q (w 0xb2440e405985b6 0x68601380010826 0x26dc13ac3311061 0xf6c01289490342) (w 0x2074443803110ba 0x402c8413004e 0xa040b28830854f 0x172c2298461135e))) (q (q (w 0xd4c1538ab90342 0x9c42e8887103a 0xb6c0188113004a 0x1642068413080e) (w 0x26dc41741658002 0x402c84150c0a 0x9c018843502ca 0x6f40b041a18592)) (q (w 0x14ea153c7690f16 0x181440d42e78d16 0x16420a80270342 0x101c53581650002) (w 0x1e9a0d0c00100b2 0x9c40f816505ce 0x10540d087871106 0x101c535800100b2)))) (q (q (q (w 0x312a0b2c0590002 0x20d420a8789037e 0x10d407980590002 0x9c0b288210062) (w 0x101c53581650f52 0x9419880590002 0x2ae422c8a1c82cb 0x164203841302ca)) (q (w 0x272a02cc00105b6 0x1e94418892d01e6 0x7140d58027103a 0xa9c3d14165804a) (w 0x58467a85288343 0x9c01884350342 0x58601281c50356 0x58440d863b1019))) (q (q (w 0x6ac00083f9004e 0x1f1c07982e282c3 0x58441087a9106a 0x10d401281c502ca) (w 0x105420980270062 0x54426683b482c3 0x13b411187b70356 0x209407982c70612)) (q (w 0x9405081e10b26 0xc421a84ef0226 0x24141704165804e 0x5940b080008343) (w 0x1640d0811282c3 0xcc40b281610002 0x13b42e84161804a 0x78401281c502cb))))) (q (q (q (q (w 0x12ac5f240318062 0x421c803111e2 0x44c0b084cb00b2 0x104c2068afc8063) (w 0x132c02c8001080e 0xb401841138226 0x16424981610226 0x13bc16685f48063)) (q (w 0x2842c984351172 0x6fc1124059804e 0x423b8be10842 0x9c51482cd145e) (w 0x28ac5128c390612 0x286517847f13be 0x23ac41980db0f65 0x20842e387c681b7))) (q (q (w 0x15b4093822901b6 0x28344478421079e 0x23c4095815108ee 0xc4000802502d6) (w 0x300c02c84f30142 0x300c1ef4059804e 0xa043d385cd0062 0x1ea43ca80270f26)) (q (w 0x166050805903c2 0x164018847f1979 0x16601283310142 0x9c017843506e6) (w 0x2861b689b2804f 0x166c06880d7012a 0xeac582850313fa 0x101c0188025004e)))) (q (q (q (w 0x402c840d0826 0x12045174027805a 0x1204013402d804e 0xc459c8a6a80b3) (w 0x11340168059004e 0x159a013c001004e 0xd2455e402d879e 0x35e105802680b3)) (q (w 0x406b83871215 0x44e51780db804e 0x35e01384cb01ad 0x9c26586590049) (w 0x35c0b281e082c3 0x44c0b080250662 0x120465e871081af 0x9408980d70392))) (q (q (w 0x3a2012c031004e 0x94085802f01b6 0x82000c0010062 0x6ec3d94021824e) (w 0x186c44440258f2a 0x381443640278c42 0x186c30e8886805f 0x6dc0d8876a8063)) (q (w 0x40a084a281af 0x1e740dd87ba81b7 0x1f5c0d887ba81d3 0x44e0da878a8217) (w 0x409b830f17c5 0x1a041344127872a 0x1eba0b0c0010406 0xf4c5044165879a)))))))) (q (q (q (q (q (q (q (w 0x1a3c0b2416b879a 0x291c3ef4165878e 0x44e0d881128343 0x1de20f0c39514cd) (w 0x2142105c7d3036e 0x188c43542238c46 0xa9e2c48388844b 0x222a16dcc030681)) (q (w 0x782170c61f0c46 0x6ec3d541e189fa 0x1f1a171c1130f1a 0x187c43642e78362) (w 0x1e04101877286e7 0x1e940768d8e876b 0xf36000881d0fbe 0x2ad21efc61f0c85))) (q (q (w 0x80c40e440d836e 0x6f43b6443990f6 0x437f44538f56 0x11c62c48c5488c3) (w 0x66206bc0d708a5 0x40ce41998002 0x114e0008464833b 0x67a0cdc0010335)) (q (w 0x4252419f8002 0x128e00084a288cb 0x11aa250c0010941 0x4236446b8002) (w 0x119e000846688db 0xf92252c001094d 0x41f343e58002 0xf8e00083e287cf)))) (q (q (q (w 0x25921f4c00107d1 0x445144a78002 0xe4e0008392898f 0x29c2275c00114b1) (w 0x454644ed8002 0x13ce0008a8e89df 0x22da27cc0011165 0x43b145298002)) (q (w 0x164e000866c8a77 0x2a022cdc0010ec1 0x446845c78002 0x17d600086188ba3) (w 0x201a1cfc001073d 0x454446058002 0x18660008ad48c2f 0x240231dc00115bd))) (q (q (w 0x459146418002 0x191e0008b408c87 0x2ff232cc0010cd5 0x445d466b8002) (w 0x19f60008b308cdb 0x23d2340c0011179 0x43af468d8002 0x1a6e0008cf08d2f)) (q (w 0x2a1a34fc0010ea1 0x45bf46a38002 0x1aee0008d208d57 0x351a367c0011a1d) (w 0x432446f58002 0x1bee00087fe8c93 0x354237fc0010eb5 0x4635470d8002))))) (q (q (q (q (w 0x1c660008ad68e2b 0x2fc2391c001125d 0x437647298002 0x168600085a08ddb) (w 0x36ca395c0011ab1 0x46b347418002 0x1d360008de68e8f 0x37d23a8c00119b9)) (q (w 0x446447578002 0x1d760008df28eb7 0x261a3afc0011bc9 0x45f347618002) (w 0x1e460008ac28ec7 0x24a23d7c0011b29 0x46d147ef8002 0x1ffe0008d8e8fef))) (q (q (w 0x2a7a000c0011381 0x1fba401c3d31566 0x1b7423547ef81de 0x340c08687cc900f) (w 0x202e30f8860821b 0x331443f873d08a5 0x104c7208b948e7b 0x187c3d4482788fe)) (q (w 0xd6c36483e8906f 0x20f630f88528d93 0x16d2447c42908d9 0x1f8a2c6c58d0d1e) (w 0x249c236468f8c3e 0x10642d68aae9133 0x19ae47e866a9147 0x22760cc889d19fd)))) (q (q (q (w 0x672456cd2d0ef5 0xe8448348b380f6 0x241c2058b60916f 0x8e01181708817) (w 0x66a0b8c4191b89 0x22560978c4f112a 0x1ace22380c10d65 0x312245cc21104c5)) (q (w 0x2e4024801b0422 0x6740cd826704ca 0x6e14d88cf0d0a 0x30a205cc43d14e5) (w 0x9641c248bb8b2e 0x2dac44648bd9566 0x854596488d8466 0x232645c82069183))) (q (q (w 0x1abc1a0801b067d 0x47c05b819891a3 0xc0c19d40b781ce 0x8c431881e90586) (w 0x9940fd82010456 0x39e357868504ce 0x67c08fc8cf0b25 0x198e33181e891b3)) (q (w 0x2d12470c4e11ab9 0x164c27c86af0e9e 0x171a473c61f0612 0x13e46b948e99272) (w 0x23ce2c7856c91d7 0xcfa47ac2330c2d 0xe8c47948f78632 0xe1c1c08a4c91e7)))))) (q (q (q (q (q (w 0x23f648983f691f7 0x22f2480c6c707c9 0x10bc23049038826 0x244e36e809c88c3) (w 0x1f8248bc42f0949 0x13fc441491996b2 0x3bc6c98a56923f 0x24a624987a9036a)) (q (w 0x150c60f850516c9 0x124c23f8e07125f 0xd5403889509293 0x2eca4a6ca2307e6) (w 0x1c436d88c50e02 0x251453e8bdd09fe 0x22145dd83730a5a 0x25244a683a31c82))) (q (q (w 0x6ac0e287e301de 0x12242d18d6f1582 0x124c41b847f1016 0xf7c1708a150832) (w 0xdcc09889288db7 0x11fc405894d1c82 0x6ec1ef8a150832 0x124c41b86db0f8e)) (q (w 0xbc04d492985c2 0x3904494868f0db6 0xa644c9402f85c2 0x170c2e481fd01d6) (w 0x1cbc28d856117ba 0xd7c38087130db2 0x12944a086e70dca 0x251421784ff005e)))) (q (q (q (w 0x22145dd83730a5a 0x168c1c883a31c82 0x124c41b847f1016 0x210c1708a150832) (w 0x2fea017c3df10ee 0x87413785fb03e6 0x2a7c2a18903070a 0x11fc27b8d83005e)) (q (w 0xb8450a8419091e 0xbe494868f07be 0xbc59d83c71005 0x1064244848f08fe) (w 0xbe1ef82e1142a 0x1cf427f85671109 0x10bc43f85030a5a 0xf4c1b98ab30b62))) (q (q (w 0x11fc405848f13fa 0xf7c1708a150832 0x2a4137409b805e 0x16d41ec854f04ae) (w 0x285420c84fb0b62 0xdca054c3df05c2 0x162c4428aeb17ca 0x202c43f80a90ae6)) (q (w 0x26c017883d08fe 0x24bc1ef82e1142a 0xbc170847f07be 0x2a66d085868137) (w 0x156c2b08245008a 0x1b3436e89d71642 0x1b2421987030dfa 0x16c4296873d0a32))))) (q (q (q (q (w 0xee42d1888509fe 0xe4441e88431012 0xf245598cc510fe 0xf7c50a84190136) (w 0xbc170847f1016 0x1a3c6c1852683fb 0x2ce41b9892b0262 0x2acc43f850303fa)) (q (w 0x26c1c883c9176e 0x1b6c3e3802f107a 0x106423f880b091e 0x187c1ef82e1142a) (w 0x2b402a8226805f 0x272430a409b87e6 0x7f613781f51176 0x16542da85b10a8e))) (q (q (w 0x11f4719890b06a6 0x11fc68d841308ee 0x188c419421d805e 0x21742178868844f) (w 0xcc40ea42578c4a 0xd4c5598aa885c3 0x2b721b9c065135a 0xe142db85950a9a)) (q (w 0x346a1efcd7f0b6a 0x69c0ea44f7891e 0x13ec1c0834f118a 0x124401784cb070e) (w 0x149e31188828a33 0x1c3c11383230311 0x25c0f9800701c6 0x38e038802f04de)))) (q (q (q (w 0x149a0c4c62319a1 0x124428c8a1101c6 0x23144b3848f0996 0xe045268573069e) (w 0x165c1e583ad0722 0xbc1c3838b0b62 0x13dc60c8be909ee 0x38e017834f0702)) (q (w 0xfd40bf81a303a9 0x184420984fb14d6 0x113c4d7893508b2 0xbc07183a106a6) (w 0x5fc0d281d48347 0x116430884fb14d6 0x26bc0d183eb005e 0x38c49a8353089e))) (q (q (w 0x346a0bfc3a1005e 0x5fe1d0817f142a 0x87449a8b8d138d 0x5fe0bf802f01c6) (w 0x7b40f581ef0311 0x69631187a68347 0x184419180c512a2 0xd4c535845903aa)) (q (w 0x8740498acb1286 0x242c27d81ab00e2 0x75620980e3005e 0x1e9c4a881a70fc1) (w 0x188c0d580710916 0x73c03585b48797 0xd4c24b859507b2 0xf2c42f406b9216))))))) (q (q (q (q (q (q (w 0x2a7c0ea806b0c46 0xfcc5118355043a 0x38c017890b09f6 0x5c41a9406b8826) (w 0x7562098489153e 0x7521e5c92708cd 0x1ac017821d01c6 0x25440d387de80d7)) (q (w 0xfbc1f9835500e2 0x189442e87a50356 0x1224249816f17da 0x874017806b1a36) (w 0x74054406b81c6 0xf0c116823501d6 0x15845ee809d0942 0x1c4c36e86e90ab6))) (q (q (w 0x2a621787310e66 0x2f141a984891a35 0x1ac071802f0746 0x69c71c8ada834f) (w 0x8740178d1b0826 0x756035817f01c6 0xbc0718bb717e9 0xf6603581d5142a)) (q (w 0x20042fe80a9118d 0x13fc2178881107e 0x21a443d87a51102 0x28541e483d910ba) (w 0x8740178bb7034e 0x1ac1c8817f01c6 0x5bc0ea84930c4a 0x2a60ea80e30912)))) (q (q (q (w 0x250c0e286230f89 0xb820eac1370282 0xbc30882e18646 0x10bc0ea894087b3) (w 0xd541ec80c5044e 0x16c20983f514b6 0x69c1db8d1b044a 0x116422b84890916)) (q (w 0xe440bf821d06a2 0x7f42da43eb80d6 0x346c2d88547005e 0x104c5358bb70792) (w 0x38c10e8d1b092e 0x7f61f580a900d6 0x1f0a28cc6251061 0x4dc4a0454d8c4a))) (q (q (w 0x18944344587885e 0x1b2631287de8d1f 0x25042a681411422 0x5ba2c3c42f0b0e) (w 0x14620b7c3eb01c6 0xd5417080c50b0e 0x184c28285f70a46 0x5c41e4868f0c1a)) (q (w 0x2edc27d81a7142a 0x2a40fe849302de 0x38c0bf806b0722 0x1e92035c02f043a) (w 0x243434740a98c4a 0x38e017812b0262 0x1a3a0b7c62510b9 0x23141d0807114fa))))) (q (q (q (q (w 0x5bc3f7835507de 0x153436480a901c6 0x11fc2448a1502e2 0x7440e581ab005e) (w 0x5fe03584fb03a6 0x16d424b80a71bdd 0x69e1a683510b2a 0x23120fec9e11785)) (q (w 0x2b4c1c0821d814e 0xe444e842e186a6 0x6921f5c573095a 0xfac4b583550fde) (w 0xc7406282271c3a 0x116422786110602 0x165c0c482e1069e 0x28345e2852703fa))) (q (q (w 0x346c4a18bdf034e 0x72c0d5802f02fe 0x1ac27d81d303a2 0x28dc1f5822682ff) (w 0x116430883010a4e 0x2b641db89af0256 0x5fc27d8b3d19c6 0x113c1a78351178a)) (q (w 0x26a0d2cd1b005e 0x624047803504da 0x6944e7831d0346 0x2f143088597076e) (w 0x11642278a3715b2 0x1ac0e8834f06a2 0x346c0178b3d19c6 0x259a01ac17f09f6)))) (q (q (q (w 0xd424b8381043a 0x74c0178d1b167a 0xd60bf806b09f6 0x10a412b8e410959) (w 0x295c32b86d908ce 0x2a40b780e301de 0x32541a9854d0d92 0xd423f848f0912)) (q (w 0x6ac0e581d103a6 0xd6017806b09f6 0x242a035c41500d5 0xd4265809b97d2) (w 0xd4a071c02f00d6 0x136426e80e309ee 0xd6035802f006a 0x88a035ca150a4d))) (q (q (w 0x21f2071c035142a 0x2d940bfc623142a 0xd42b985ad15d6 0x2f1403580e3128e) (w 0x89458c8419005e 0x12245e2850514c2 0x13d401a802f08ee 0x68e513844f0832)) (q (w 0x188c3d380f3103d 0x16dc13683d8834b 0x2bac0c4817f0a8e 0x18442b98597063a) (w 0x12940ea82271632 0x122c22c86d70dc6 0x38c1ca81a314b6 0x11dc4a3842f00d6)))))) (q (q (q (q (q (w 0x113c5e28a61044a 0xbc01a845706a2 0x7544e841898912 0x15cc180832f044e) (w 0x296c22c8b190c22 0x69403583950346 0x38c0c4848b17ba 0x29841128477128e)) (q (w 0xd422b844f178a 0x1ae1a88489005e 0xd4c506838b16c9 0x6262658b5081c7) (w 0x1b8c58c84b70941 0x2bac21786d70ae6 0x62411283951686 0xbc506817f128e))) (q (q (w 0x5fe29380350446 0x38a0c4c4dd169d 0x6245e2817f0a0a 0x1ae0358035005e) (w 0x13745fa40e3942a 0x1ac0d1802f01c6 0x38e312887a80d7 0x5fe0e5842109f5)) (q (w 0x18940d1c3331039 0x2a407780f30d92 0x346c23f816f0926 0x6d41e641a580d6) (w 0x2a4198832f0d92 0x119c36f88cf0926 0x1ac68d847f02de 0x69411985190c4a)))) (q (q (q (w 0x346c23f816f085e 0x6d46c841a780d6 0x5fc5c887848397 0x69c31281cb0d92) (w 0x119c36f8685119e 0x11fc0b7842f034a 0xd4c26e84930152 0x1ac27b8d1b0912)) (q (w 0x137466541a5805e 0x122427b8353005e 0x189a0d3c06b1a36 0x1b6436687171642) (w 0x4d433f8683182a 0x236c34682410266 0x373c19486990e1e 0x5bc01785fd0a32))) (q (q (w 0x20042aa8d1b08fe 0xc04035854d107e 0x28444e986130662 0x69c1c883c50792) (w 0x1e140d2868f00fa 0xd4c01784dd02fe 0x1ac68d848909ee 0x249c0cc41338c4a)) (q (w 0x12cc214812b08ce 0x38a09ac3c91702 0x170c27f80e38a46 0x1c36b8a490e5a) (w 0xd4214844108ce 0x17dc2e585550a0a 0x3bc0da81350c1a 0x4cc36484930152))))) (q (q (q (q (w 0x694347847f02de 0x13dc244835309ba 0x69e0358d1b005e 0x1fbc1aa835b01c5) (w 0x17dc0d38a070256 0x6d409a860d0a0a 0x5bc09986c901de 0x137424980a908fe)) (q (w 0x13dc68d848906a6 0x1ac0d2868f0aaa 0x189442740e3805e 0x22c53e4035806a) (w 0xb1c0d14133836a 0x189436f86af0672 0x2f7407981a2826b 0x1b240bf803f026a))) (q (q (w 0x2ce4180868f0266 0x1894440858f0c26 0x124c054847f02de 0x346c244835309ba) (w 0xd4071802f09ee 0x10bc236402f80d6 0xfe51385b0806b 0x1f12035cb0f0945)) (q (w 0x1e40cd40a98262 0x20b4391880c81c7 0x10bc25141339a2e 0x5be27c86a4826b) (w 0x69e01781a5867a 0x7563ae889d1051 0x2aba0fec1bf0f21 0x184a10ec567078a)))) (q (q (q (w 0x165c4de8165049e 0x3b40da892282cb 0xdc41bf85228447 0x89e4b485f4844b) (w 0x174212bc0ef08cd 0x6d452b42e18dba 0xdc636e846c8673 0x171a1bfc1b10f6d)) (q (w 0x37246d643b78c6e 0x1b8c25d84b9094a 0x171c52e835d06ae 0x19f21abc3950e96) (w 0x15821e6c50d0a0e 0xd5a1ecc1d903ba 0x10bc3a583cd0686 0xe542e389d707b2))) (q (q (w 0x67c1f0846c86af 0xcc43ea43cd894a 0x6f418c86fe87b3 0x1ee44858861005e) (w 0xfae212877b1826 0x128e3ea88ad0335 0x353c1ecc3d90189 0x146626f8db089ef)) (q (w 0x149e6528c131c11 0x18f42a6c02f0ba1 0x18ba2d6c1990b0f 0x16da31bcd3f058a) (w 0x309c3cd467f8a8e 0x1a3638985f48d07 0x15d430e84f91509 0xc5418886368d1f))))))))) (q (q (q (q (q (q (q (q (w 0x4c43a086190f22 0xc463cd8c270f72 0x242218ac2830575 0x24cc56246378392) (w 0x88c3cd849310be 0x10d401783310faa 0x88e409820309ee 0x1e443dc82c70d05)) (q (w 0x1a0e40984f70726 0xe846184699805e 0x1b2646583f307ea 0x215c3c882c70621) (w 0x204c27b88390fe2 0xc4601781e30faa 0xd441a78b9715f9 0x1aec42f46d7899e))) (q (q (w 0x215436486d70db7 0x22c03f88450622 0x168c40984f700e2 0x78c3ea822310b2) (w 0x164a111c69910c2 0x215c111831191a2 0x1f5427b88390fe2 0xc42111c02f03c6)) (q (w 0x1f540178223115a 0x20e43f8885703c6 0x124448541e389ee 0x1e42188c1970447) (w 0x7d464b46998c4a 0x1b5e2b98bcc8d93 0x242c26c8545121d 0x149e0e785268dcf)))) (q (q (q (w 0x17ac49984f9117d 0x1c0e15685408dfb 0x315420e826f054d 0x16c429688a88e1f) (w 0x217c499870f0e2f 0xbc27b87f30bc2 0x183c309845d0b96 0x11760f1885d0b12)) (q (w 0x23b4387c58916bd 0x1cc628285030a8e 0x10d43f9831d08b9 0x128e09584a288bb) (w 0xb2401784f70f21 0x35c442f47339026 0x14140f1885d0e66 0x109442e47338a06))) (q (q (w 0x2bbc251473d83c6 0x2162251c4f70966 0x8a40b0826913c6 0xe5442d85711146) (w 0x107c1f584a310aa 0xe44422877b00fa 0x1f41f283e706aa 0x233c366873d0ef6)) (q (w 0x21142c985d10d0a 0x78c42e8813086a 0x217420983f90e66 0x2d5c57643eb83c6) (w 0x8ec110845c883f 0x10d44de8d7f11da 0x117639981e310ba 0xf62251ccd50df9))))) (q (q (q (q (w 0x1a0c3bd807d11a2 0x20e43f8885707b3 0x164c22e886109ee 0x123222ec3eb108a) (w 0x1cf65b88c8b07a6 0x7e442c894b0a49 0x1dec03e82670e46 0xb1c3cd873d136a)) (q (w 0x13dc35d879110be 0x1cf62c9868510ba 0xe5452e85bb0ab5 0x37fc3088855096e) (w 0xd4c37e831d0bc6 0x19fc2a2885f0fe6 0x165c6e688591296 0x16d429685730b2a))) (q (q (w 0x204c21a873d0b6e 0xfac39981e310ba 0x17d4389870110b6 0x218222ec84508ba) (w 0x21142c9845d07b2 0x13dc41c87f110ae 0x17a46a08b9487b3 0x217c160826f03e6)) (q (w 0x13dc35d87910d06 0x16c412c83d91026 0xfac0f1885d0b6e 0x2a545dd835110c2) (w 0x15541f581e310ba 0x1e446a6885e84b3 0x13dc12c85950d76 0x78c42e85b11026)))) (q (q (q (w 0x35343c8425987d6 0x1ccc5ae881309ee 0x216c0f1885d07b2 0x204c27b86db04b2) (w 0x3354338860e84b3 0x117627b87170b96 0xc742f186e70c21 0x4322dbc5970fe6)) (q (w 0x16dc25145bb8662 0x10d4499845d0b5e 0x217c2a3852d07d6 0x78c42e82590a86) (w 0x11742ca84a28b5f 0x217c2d783531266 0x10d42a385450a86 0x14b41f581e310ba))) (q (q (w 0x34c439141e384b2 0x1c0428e83551026 0x96429683d90bea 0x78c42c88130406) (w 0x12920f1c02f07d6 0x1b642004259872a 0x182a1ecc42f0dca 0x6ac37f43eb91d2)) (q (w 0x541178990886b 0x18640cd82f5008a 0x171c47f85d10c7a 0x128e48a8b1888bb) (w 0x1af228ec6a514d9 0x1bfa2a2c3fd07f6 0x16de18385af805e 0xd6c2f1c8070ba1)))))) (q (q (q (q (q (w 0xfae18483ea8bd3 0x2eda305c5cd0d2d 0xe061f983f50702 0x1dc2338c4ff10f5) (w 0x45437746838362 0xbc2e341158222 0x1b960d883928db7 0x1f02346c68d0ac1)) (q (w 0x36ac3eb46fd8362 0x20ca39ec09d08d6 0xbc3c8474b8592 0x7b40f582708ebb) (w 0x10542488c8c83d7 0x65c24889fc83db 0x174436e873c84e3 0x23e23bdc481005e))) (q (q (w 0x14842b5479b8362 0x15ae1358b67047a 0x4a40fc80c7057d 0x1dec342810704ce) (w 0x3142b581eb0b26 0x7ae1aa8481005e 0x2e6c197877b0e65 0x2aa45df835503d6)) (q (w 0x296c248827103da 0x29ac1e98481082a 0x2340478071032e 0x1f02052c091014a) (w 0x22143ee88830f36 0x6c3d541eb90ce 0x99c0eb87b50f7a 0x30bc3f1401b8d0a)))) (q (q (q (w 0x1e4400d831910da 0xbc2c988cf0dfe 0x1f8c2ab860a8037 0x10bc27484a10fc2) (w 0x99400d810b09ee 0x174434286e30dba 0xbc0f585930b8e 0x6c43e241eb896e)) (q (w 0x242405281ea8ad7 0x124c2408c2704e2 0x2960488071032e 0x13dc37186dd09d1) (w 0x6c2e385d10216 0x6e25b8481005e 0x1f8c3d5831911d5 0x24405282c10036))) (q (q (w 0x309c138890900e2 0x10541f98197005e 0x504418401b83da 0x2a742c940a590d2) (w 0x7b6140861683d7 0x11aa2e3c6551c35 0x24845b4446b8d26 0x162c1b946179352)) (q (w 0x184c127856886e7 0xbcc181862e8cab 0x3422349c1951a7e 0x1a4c30c84ef187a) (w 0xbc2c9863f0a7e 0x24d45d089c28d27 0x1752207c40f135a 0x24042d445d58756))))) (q (q (q (q (w 0x35fc11088ec8e67 0x1dee1d588908443 0x13ea3cdc1c51461 0x28023f7c4e1039e) (w 0x2e9a3f8c129071a 0x285a3f9c48b0922 0x1232401c5fb0bbe 0xae2405cc8b0b1e)) (q (w 0x280c3484813858e 0x1f7c5a9876c8d23 0x20f65608a14906f 0x1f7c3f181a10b4d) (w 0x2b4128823e90ab 0x13741908b7a847f 0x18e03187c084a3 0x17a62f4895508cd))) (q (q (w 0x1f6a42cc92d067d 0x47c46b485b8116 0x217e1ff83e6823f 0x289a430c37d1181) (w 0x22766a0838508b2 0xfd202fc00500bd 0x13b2451c3f7078a 0x26c27d44ed8b8e)) (q (w 0x1f4a04dc4131c1e 0x1a9419e45c79156 0x2e8a454c02f0ca6 0x10dc4d748ab89a6) (w 0x2d3426d48ad869e 0x2d9a22cce0f08b2 0x8ec2c044db86a2 0x134e2698b4e8b03)))) (q (q (q (w 0xcfa45fc61f16d1 0x138450848c18c4a 0x14660e88518918f 0x49a1e9c3d30cdd) (w 0x189447b4127897a 0x235e30d896e8cdf 0xbea00dc1d30035 0xd340b542fb8826)) (q (w 0x22560d8889482d7 0x1fca30bc61f0c2d 0x18743ab47f38926 0x1ebe31087ae8eaf) (w 0x1cf2359c3470d65 0xbc42c473d88be 0x2236122888c90b3 0x1c5a013c0270e99))) (q (q (w 0x188c00047178c46 0x188e20a89cc8003 0x1d4219fc02f067d 0x186c305474d8c42) (w 0xfae30f83ea8c17 0x9a27ac4f51699 0x226c0cd40278bd6 0x10c5d7461f80f2)) (q (w 0xb243e647518292 0x23a6284851a9137 0x23ae4488bd507e5 0x12ca186c30d188d) (w 0x128e26584a3134e 0x10642278bc514c1 0x1e1220cce0f1676 0x16c5c148f780fa))))))) (q (q (q (q (q (q (w 0x372c2d8405b80ae 0x5342c5821d0b6a 0xcae1958184843b 0x23e63ca82d71065) (w 0x2092480c2cd0a51 0x24363e988470282 0x66a12cc14104b1 0x1f8234dc69b1be2)) (q (w 0x1d2c406490f9136 0x207416488868e97 0x1f6c67287e09247 0x24a610e8ae8924f) (w 0x22fa495c63d0335 0x22c427492d8592 0x42406a492f8fbe 0x1ecc18c88348213))) (q (q (w 0x14743d4493392ae 0x250e1ad84529283 0x290c20a8c8d0c45 0x251e1d68e2a8c47) (w 0x213a4a4c47d1411 0x3fc3ed494b9bae 0x280c5f9494d9032 0x2f3440f494f88ae)) (q (w 0x1f824a8c81d1032 0x2f024a9c78d05ae 0x255e1b189ad12f2 0x32b24adc32305c5) (w 0x1734347495d82b6 0x169624885a492bf 0x282a4b0cac11419 0x253a4b2c4e11462)))) (q (q (q (w 0x5bc46049678a86 0xc64017849305c6 0x1f7c3f18c130f56 0x1a7a0b7c90b12ce) (w 0x1f8c3d589678632 0x242c25b816f0fc2 0x124c171416f9826 0x12dc4b387e092d7)) (q (w 0x304c3d5890b0fc6 0x25c623f81e292df 0x1f4a4b9c42f0c09 0x2edc3ea8765172a) (w 0x27f43eb847f1406 0xbc4b7816f0fb6 0x25be12a8b8482df 0x25d640d89b91105))) (q (q (w 0x1c924bbc39507c9 0x33ec3d9472586b6 0x4c663188290262 0x1ca24bcc3070f6d) (w 0x6dc3be497d8466 0x1f5c67680349303 0x1e140db88d0806b 0x2004439883f005e)) (q (w 0x1f7c0d887c2907f 0x26161ff85a89307 0x1e1a4c3c4db1419 0x6ec0de87a70622) (w 0x4dc18387289313 0x263616b878a9317 0xb0c1628d7d0c5d 0x9fe07c827e9323))))) (q (q (q (q (w 0x265610a82110a35 0x1da22c8c5910ca9 0x19563b681b514d6 0x8721b9c35106e5) (w 0xab4280421d9656 0x13e432487150d4a 0x20b24ccc3090466 0x206a4d2c82f09fe)) (q (w 0x8cc33449a793f2 0x26de2698bc4936b 0x23ee5cb88fb06a5 0x2efa4dcc02f0b25) (w 0x304c50849bb8812 0xfa636683e89383 0x8866bf822104dd 0x2ba24e1c3331805))) (q (q (w 0x37324e5c5891626 0x6dc3ef49cd8a5e 0x149c3b449d18f0a 0x36a4efc1b5036e) (w 0x1a7a06dc42f07b2 0x14b45d943d9861e 0x10bc0a084a493c3 0x89e11385aa93c7)) (q (w 0x8fa4f4c07911a1 0xc643df423f9c02 0x335c42b49ed90fe 0x215e286850710c6) (w 0x249a4c0c9810fad 0x1e43ef4927932e 0x6d43f049f18f0a 0x27a42c949f98f4e)))) (q (q (q (w 0x281632c88889403 0x1f7c05283390f49 0x283e2a18bca9417 0x3072508c6dd08cd) (w 0x2547218cb916ae 0x1524197836d1366 0x11fc55285051796 0x251418084e2812b)) (q (w 0x2254323861f0f86 0x1f7c3c280a513e2 0x138e29682271062 0x2874271822713a1) (w 0x14b4287802f082a 0x25419783331796 0xf2a04ac3f9141e 0x1e94505842f01de))) (q (q (w 0x28521e5c8690fbe 0x2a942828095177e 0x20f43af409586da 0x153430c863d0262) (w 0x378c52b44e3805e 0x2daa3afc7a90fc6 0x2edc5e749458d5e 0xc04549848f142a)) (q (w 0x191c3af86ff17f2 0x314017854d0c7a 0x138c3e7475f8926 0x138e249875f1a02) (w 0x138c0d58d6b05c5 0x138e23f83330926 0xcbc27180951b15 0x1204171409588fe)))))) (q (q (q (q (q (w 0x1d7e24882e289c7 0xa2c4d0813100d5 0xcbc0b6406b84ee 0x10bc091806b01aa) (w 0x10fc2b5810b0166 0x122c24989fd07aa 0x13dc0d5875f14d6 0x6c083841509c6)) (q (w 0x35c171831105ce 0x35c1718197096e 0x3560d886f080d7 0x23c019801b0161) (w 0x1541f94033882a 0x354046801b015e 0x6ac20a806b0066 0x29aa02ac0d705c6))) (q (q (w 0x2f72035c19707aa 0x6ac2d287bb05c2 0x35c31287b7082a 0x1543d880ff0226) (w 0x14a2047c7b70f56 0xcec38d86bd0bb2 0x169c29c84f90d4a 0x35e2058c4f90e42)) (q (w 0x27fc24240d5852a 0x10b421587bb0f72 0x1be40fb867d0852 0xa6c2bf8c0b0c6a) (w 0x1eb43de869f0c16 0x1d5c3e086210f6a 0x17bc10a898d0b9a 0x173434086210be6)))) (q (q (q (w 0x48e27c873e820f 0x41e3e28621020e 0x1aec3d9832f0f61 0x13ea0b6c1ab0c8e) (w 0x1c8425b860318f6 0x5b60b6862109f2 0xb443dd84b91815 0x120427585ef1672)) (q (w 0x1a3c30387c114d6 0x1cfc3da87ad02da 0x41c31084f90e9e 0x13aa083c7c50b9a) (w 0x41e3e28107131a 0x13ea0b6cc8f0ad1 0x336c640428b889a 0xa460442e1801a))) (q (q (w 0xa662b8c5d176a 0xf561b488a306a5 0x1bdc2e981f70cf9 0xe5c1ca8631068a) (w 0x11363638b52887f 0x15d42ae85bd0cb1 0xc2434786cf0e26 0x16941be8ac88b4b)) (q (w 0x1bec2d382c5077e 0x1abc36789690a02 0xc24347844b0b26 0x2104402857507d6) (w 0x220c2d1803110ea 0x26ac13c437d9066 0xc42c9863f06fa 0x30f2018c8330b46))))) (q (q (q (q (w 0x1d60ce819900ea 0x25940c580671941 0x138427d8ac10842 0x32944fe8e0880cf) (w 0x358c2648a148317 0xdf62ea8dde84f3 0x17d425387130d39 0x132626b8ce687d7)) (q (w 0x1a422d2c2d30f21 0x12922e9c1970036 0x1ba409d8619017a 0x22ec5c245d98ba2) (w 0xf042c242218442 0x18603086128b0b 0x11c2301c2cd0571 0x3dc1e642a7854e))) (q (q (w 0x101c5df43cd8862 0x69417684ee8863 0x20d2c02f0c32 0xd34471461985ae) (w 0x18960d988b2869b 0x67a226c44d10bd 0x1d440cc46918282 0x5dc0ba897a8d3b)) (q (w 0x2e9c5e4868082eb 0x241c3d081778f4e 0x11dc506847d0746 0x2a8a363c79908fe) (w 0x18842fa87010e8a 0x1e9c23b8799143a 0x90c3e546cf88fe 0x17bc303855d0536)))) (q (q (q (w 0x111c39f874f0e26 0x182c33e84f90bea 0x15cc2e6861b09d6 0x1e3c71c8a090f52) (w 0x13fc3d383b90f2e 0x2c643d446f18f42 0x1b3c2e683c70792 0x13fc37887a50d02)) (q (w 0x11fc3d3847d0f42 0x11dc3cc8a1d141a 0xccc44b46cf8f46 0x179c5a38bd3014e) (w 0x14140118de918ae 0x37bc1e3836908fe 0x287436789070742 0xf1e506879908ee))) (q (q (w 0xf1c17d86c70f49 0x11dc23f8799143a 0x11dc23e817685f7 0x25220bbc47f0f42) (w 0x5dc3d28a270b16 0x5de23b8a0d08fe 0x173430d81230bdd 0x1e9c23e8ba70f52)) (q (w 0x283426d852d08fe 0x19e45a5412388ee 0x91c605862f085a 0x12e471343c78b9a) (w 0x1e3c14d83c70c16 0x166c397879f0f2e 0xf1e29c82150c42 0x15fc60586b901a9)))))))) (q (q (q (q (q (q (q (w 0xf1c30486070972 0x17343cf87970f1e 0x166c39784f90e9e 0x35629c82150c42) (w 0x11bc2e184fd17a1 0x3543ce89ff0852 0x166c39f872f0bde 0xee42e684eb09f2)) (q (w 0x5dc2878555141a 0x1e9423f87a70c42 0x2e9c3d440d58246 0x11f423f847701aa) (w 0x18444ad800081ab 0x14a43d485cb1216 0x256c308412389d6 0x5de29480010b96))) (q (q (w 0xcc40178c030245 0x11fc3d3847d065e 0x1e942b9803e8247 0x17bc34786070a5a) (w 0x11fc3d384770b9a 0x1e8c27c874f0e7e 0x48c3ca830901aa 0xf1e23f84a2807f)) (q (w 0x25843d289850ed1 0x184c3c585730b2a 0x1c844be8301060e 0xbec3d18a0d09f2) (w 0x27f406a81230f2a 0x1ea41e3812b08fa 0x3c201fc02f007e 0x230c2fa83550d96)))) (q (q (q (w 0x3c62d1862107fe 0x460183331ad9 0xbc2c988cf0f4e 0xcec4e1878c878f) (w 0xf943b4830100f6 0x13ec1fc84211966 0x1abc36583c70356 0x11dc23f85930bea)) (q (w 0x1e741ca81230f2a 0x3543d182fb007e 0xf1e017847d1216 0x36743c589610ed1) (w 0x1e8c17d8233024e 0x11fc3d3861b01aa 0x1e7409187950612 0x6ac1e387a9007e))) (q (q (w 0xf643c54127968e 0x11f409384b71826 0x48c3ca847f0f4e 0x782093c3c70f52) (w 0x186c2fa80f10e26 0x19043c589610ed2 0x186c09387a50aea 0x1e741ca83c70f52)) (q (w 0x11f40918795007e 0x3543d1847f0f4e 0x10d427d403f85f6 0x94452084f50602) (w 0x172c2e687a91216 0x1884506847d0d02 0x1e8423f87a70f4a 0x1572078c0d5007e))))) (q (q (q (q (w 0x1af431a8579045e 0x173c3898aa306b2 0x17d44fa829d132a 0x1e542cd87610d02) (w 0x188429784ff01e2 0x1e7c3cb878f0f4a 0x3543d18a0d0772 0x1e9c01f87a105f6)) (q (w 0x111c30440f188fe 0x171413e87cb0612 0x1d3c39785ef061a 0x13e42cd867d0e7e) (w 0xd343d4861b0b9a 0xee43cb878f09fe 0x28343ca87a70f42 0x11fc01f80d50f46))) (q (q (w 0xfe23b80f1144e 0x186c1978c030a51 0xf1c01f87a70f52 0xf1c3d485cd08fe) (w 0x1e9a01fc47f0f4e 0xd3c4ab40d58b9a 0x187418786a281e3 0x49e27e8dbe8247)) (q (w 0xa040f68acd076d 0x1dcc03d881083c3 0x1e94079881c84a3 0x26c2658418853b) (w 0xc36076803e85f7 0x1e521acc35518cd 0x104c1f9439581da 0xf666cc8524878f)))) (q (q (q (w 0xf9a20cc72f1aed 0x22c348442d9762 0xc361868cf6886b 0x111e23f8bdd03c5) (w 0x1bfa23ec92b0ba1 0xbc41888d31306 0x14e41fe85aa8947 0x136e01784f90e42)) (q (w 0xb4416a8af71a5d 0x65a27ac02f0676 0x11f22c5cca502de 0x209223ec02f0116) (w 0x1e022c9c8530c8e 0x14043e7460b836e 0xbc19d461b8fc6 0x89e01782268677))) (q (q (w 0x18763b681b50ed1 0x18740df81b70f19 0x188666788808c3b 0xbc21785cd0cf9) (w 0x190c1de86968c83 0x21c31986c5073e 0x1b341f183e7008e 0x1a5a1cfc02f0ba2)) (q (w 0x174601784bb0afa 0x4fe09f83970949 0x7aa1cbc13b0799 0xbc0f6828104c2) (w 0xed403e8b0683d7 0x190e47b884e879b 0x17ca1a0c02f0681 0xbc2f745f3805e)))))) (q (q (q (q (q (w 0x17c601785f08bdf 0x169a2d4c02f0b51 0xbc30345a7805e 0x182601786088c0f) (w 0x16aa19ec02f0679 0xbc25345ab805e 0x131e01784c6894f 0x13ca277c02f09dd)) (q (w 0xbc27c44f3805e 0x14a6017852889f3 0x166a29ec02f0a79 0xbc2fa459b805e) (w 0x1a460178a5c8beb 0x18ea302c02f0c09 0xbc3b2463b805e 0xb3e01782ce8d2f))) (q (q (w 0x313a33dc02f0cf5 0xbc45a46c7805e 0x1bc60178c848d9f 0x19f2336c02f0cd9) (w 0xbc351467d805e 0x1bee0178d148d47 0x79a324c02f0c91 0xbc38641e7805e)) (q (w 0x1c3601787148dff 0x1c8a38ac02f0e31 0xbc1ba4719805e 0x1c8e017872886eb) (w 0x1bb2394c02f1b39 0xbc2d046ed805e 0x1cae017872a8b43 0x1d1a3a2c02f131d)))) (q (q (q (w 0xbc3ad4747805e 0x1d5e01787608ea3 0x5823adc02f0fed 0xbc16d4161805e) (w 0x1d7e01788d085b7 0x39a230c02f08c1 0xbc09940e7805e 0x7f601781fc8267)) (q (w 0x2252341c02f0d05 0xbc0f64761805e 0x1176017845c83db 0x1cca3b2c02f0ee1) (w 0xbc1ab4733805e 0x1a36017868c86af 0x23622f4c02f0bd1 0xbc2f14771805e))) (q (q (w 0x1e4601788368bc7 0xeda3dac02f10a9 0xbc30f43b7805e 0x1ee6017898a8c3f) (w 0x23d23e5c02f1309 0xbc48047f7805e 0x47e017811e906f 0x25d242ac02f12e5)) (q (w 0xbc2d24895805e 0x225e0178a008b4b 0x249a45ac02f12f9 0xbc4f448d1805e) (w 0x2c601780b091b3 0x266221fc02f087d 0xbc1f548e3805e 0x176601785d887d7))))) (q (q (q (q (w 0x5da226c02f0899 0xbc6974177805e 0xbe01781e091eb 0x1a920f0c8d31061) (w 0x17342f848d389f2 0x240616381a691ef 0x1d72335c66b0ea5 0x165465847539806)) (q (w 0x34d22cac6130c22 0x20b2493c5f509fe 0x17e2495c82f0cda 0x25263ed87dd12c6) (w 0x9f4369829f076d 0x32fa14fc9b90c7e 0x21842d346d38a5e 0x373440648618b52))) (q (q (w 0x11224abc82f105a 0xa04277495b8e6e 0x1e9440e82c712cb 0x25d614087f692e7) (w 0x11824bec087033d 0x259c4104985826e 0x12dc23f881f122a 0x11d427549678f62)) (q (w 0x44104475903e 0xfc0dd8c0308ea 0x207c4b387b10902 0x300c000447588fe) (w 0x262e51c8b3492cf 0x1dca4c7c351166d 0x6ec0de87930622 0xf243e58c049333)))) (q (q (q (w 0x2c6440e8573079e 0xc4448587730312 0x1c84249849114d6 0x1b7404e835509f2) (w 0x11d440a81e30a9a 0x1b745ee85bb0793 0x11d40f188150a9a 0x474029817a8b77)) (q (w 0x4dc3b282cf05a6 0x205c2dd880d060e 0x193c352880f0fca 0x27400e899909f2) (w 0xf243c980eb0f62 0x20542a686dd17ba 0x2072029c47503c6 0xc1c25b87411b06))) (q (q (w 0x14c3b9893b130a 0x2f744cc83c9021a 0x20540f1854d0dba 0x1e4a029c7b108ea) (w 0x2c6430c83d314d6 0x14c2658475103e 0x476180833e821b 0x43450a83d30c26)) (q (w 0x262c25588f10356 0x13e435280530996 0xc042d7417b88ea 0x249430981ab059f) (w 0x5ec50a848907a6 0x5ee23a80530996 0x1e4c3d881bb0219 0x132c58c83d314d6))))))) (q (q (q (w 0x14e0bd805308ea 0x1e4c3d881bb0725 0x43602988210926 0x12fc59d8cef1039) (w 0xb444bd8607096e 0x300c24581c90632 0x1d3c3d8880f0fca 0x13ac60684f90e7e)) (q (w 0x14c410810d103e 0x207c60184ea821b 0x43437287cc82f7 0x14e3d880531042) (w 0x189c61e823703ed 0x15fc29e410d8cf2 0x181c08687050c5e 0xc5c4af410d8612))) (q (w 0x1adc33381f70a7a 0x43414386890d6a 0xdec4d0867d0a22 0x203c3f2881708c6) (w 0x18fc2cd872f0e9e 0x1cfc2f782151372 0x13ac16885cd09f2 0x86c0f701fa))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139531660124422176),(1,1338782651207984607975840436797446),(4,98967590600839),(6,98967590600871),(7,626446022704158281875865084041),(8,657604719695413264),(13,113811332997265),(16,85772108693537),(17,119861197004935),(18,837755302798901281),(19,1135039062928728120),(20,8523413693780991590568),(21,1044962122311057576),(22,1058470171273437386),(23,8117553744526231134250),(24,74962034730071763123576887),(25,932333094064758919),(26,846820508149536193736406712342),(29,455612715245090992391564951686),(30,128103306305670),(31,14429650968),(41,12215091254),(42,7637776292119451017247),(44,32040297801453765893636102),(45,986403230782185611),(47,1035945575932190859),(48,9335043406478376927403),(49,111834272093205015187308572),(50,1121528814205788361),(51,76473413581726353521352849),(53,10268844173),(55,515044717463179285298995609736),(57,139104932716704),(58,7890565457472423925014783756255249),(71,47758325767883441664434204),(74,136903090692231),(77,139104395845792),(78,188022595969094),(80,8671010166567827783815),(82,8855419042361449373723),(84,9150287688078612226075),(88,20771641885508445931559944650437754914),(91,86448526531346436739768339),(92,8523382168583599734931),(98,14362820694),(101,98416425255046),(104,120960977551507),(106,1116976278861160472),(107,86871888756769),(108,1053962166485147738),(109,3394610784961363894303),(113,1288047087694594065),(115,1072086299601865644138536517646),(116,981870490875019297),(120,1085485721589457035),(131,1116978477884383260),(132,64987511238522682488291475),(133,981871590655082529),(134,450647957696245295266570428439),(137,85772107784223),(138,8855405529915917942896),(139,1121483178768482438),(140,963870386017198219),(142,21476384800),(143,409860003831472142),(145,4612194957624229470234),(147,13651612981694099316791),(152,8043618172539943247899),(153,11142887389289694806030),(154,1558296054712688666),(159,12765556771658379026443),(161,122407096840672632358789126),(164,1825580289944514897476308764278790),(166,129207784546474),(174,8855279415932480438384),(176,56628540162062),(178,9335137998015013953709),(181,1117025214175879373),(182,9298240006267967348906),(183,121509457936414),(184,1139547611097522381),(186,14020088512495348850715),(187,76472675500277729441292344),(188,76171514199765411257778348),(189,1116992773347582006),(191,120960507437201),(196,139104865886413),(197,132505849299097),(203,14765203601),(204,1288047087694594070),(205,1288047087694594062),(206,1288047087694561294),(207,1288046537603203086),(208,8855491084563197567006),(209,131952066560054),(210,2176968032515577339926),(211,4026990624),(214,8855148809893817745441),(220,86871082917903),(229,1288077327485624345),(234,86446239720617418101612566),(239,91819019944070),(240,1080966175620202557),(241,14362787926),(242,124804368777350),(243,111234457600773039487164461),(244,14905419600110310195234),(245,265742616329633807),(246,32439284351002),(247,99515601338502),(251,194620672491619),(254,3758301201),(255,13208413748962376736809),(259,6125540270295956658545212006924322),(261,927828394321231905),(262,1040455772025569414),(265,7302553858654636807934968194465862),(267,76171514199766513923932342),(270,8892389113699075989684),(271,72543223797119520225738892),(272,9335169526511544434832),(273,16980353177),(274,8560329705974331482318),(275,7584153680),(284,10994736881380184383498),(286,102266125508746),(287,70729835063185730297741448),(293,126458200121478),(296,7600878292668978028559),(299,1540278906819698713),(300,104576031409769848825667615),(312,14698094737),(313,113260302041103),(314,131952066560058),(316,136905372688544),(319,11437373171306787553299),(325,120960171901081),(326,102266796671155),(327,100067639189650),(328,102266662445202),(334,8855256894083166822423),(335,58829375496245),(338,139102986346675),(339,1139543212648005808),(357,1396182408629731369),(359,1548320),(364,1121521114201645228),(365,1441288232415461408),(368,9187564043223227007144),(369,86871888822305),(370,777497073694674804765800972314),(371,1134992876326101023),(381,139104395944096),(389,139104865706157),(390,83566574952471),(392,16979796113),(394,1396146123604934675),(402,515045625559591130262144147590),(405,623988277582909994478114914452),(412,1288077324264357913),(413,21475328056),(414,175925887434784),(415,21475328032),(416,21475295264),(418,2028466290842674116885172300431366),(421,14794739153262386675778),(422,9335169526511208890573),(427,4612167953621134729247),(428,936862531476611143),(432,12027664488512367419398),(435,111230030769542853118722102),(437,968388282986668167),(439,136350113136698),(440,1932092074401251350),(441,9187564045424532250829),(442,43432857034774),(446,1058470171944542394),(447,927827290380050463),(448,121509995208846),(450,1121528813870252208),(452,132506990485680),(455,138554573168781),(457,8388870173),(458,6862873374452841963543),(459,856757880895007686586643243027),(461,12175256455500821782538),(462,12175328513094859710474),(463,170160459416566384387424135450638334287890),(468,1053957225595887754),(474,1035927979517337616),(475,7785300018),(483,132505044336782),(485,72543592795050290157846615),(486,8486430115494854189071),(489,130306826485965),(490,8523364152535823220878),(491,711652309847171095),(492,1044962122311057585),(495,626472924402985975673557475504),(497,1504246261309063238),(498,1504246261309063182),(499,1504246261309030414),(500,1932087675817869326),(501,515045622238861879591110434838),(512,1540278906819895327),(513,129207314784410),(517,9187518998432672465041),(518,1288072926217846801),(519,9335137998014544224463),(524,573056111362946665226179782618938014498850),(525,14430118033),(526,132505379938449),(527,8670956116774760177821),(528,14228791441),(534,100953866267494516076961806),(536,129206509478086),(538,10551947481162623213590),(540,1080990366620844071),(543,1393935426731063538870501657262182734351187974),(545,981902930159517831),(547,1540367973972926486),(548,112443752373287389384572978),(550,4169432578455012253710),(552,986405979695562898),(553,188022327492678),(556,1139545410664882336),(558,1193225992035504769351963476334033625973735442),(560,50583642497050),(562,1558296054712582170),(563,188022327492630),(564,5801279234161443803774831741747232),(565,3210048753238729482262),(566,1540278906820018198),(568,1139543212648104124),(574,43432857034778),(578,14430077081),(582,16711778457),(590,1396182408629755942),(592,1558296054712647754),(593,1080966175754780784),(594,1558295504352788506),(595,17594266599438),(608,8855274911783164182555),(609,247616118703174372530829410332),(611,252219173399347214),(612,1139531115805499549),(617,1139547061341610189),(621,66528037429321),(625,118208104464417),(626,56825306493165181198278796),(628,104584701383993040281280543),(629,8389599288),(630,37781108803955435071840278),(631,30790016974870),(632,16980467927),(633,544983387359035417),(634,517290348698313165347014244998052210769954),(635,14362001441),(636,413),(640,175930249535544),(641,1884387),(642,1917155),(652,923324245609709713),(654,226507515756569),(659,16174522521),(660,8121122872),(667,70730683838633239379574991),(669,563016481458978920),(671,2028404386284037923462673126735878),(672,891425031574052344718489354278),(674,123314603015258981840576578),(677,1121523315976364201),(678,428),(680,623996742093032377856596467912),(681,11585690271164783878194),(690,9335137998015349203089),(693,1116978477548183583),(695,139104597278893),(704,1085496717980688557),(705,14905473674646081077292),(706,2515288693821595278891962281033762),(707,287),(709,86871687438366),(710,1085496716772851885),(712,1139539913509404845),(713,1135020368277913632),(714,9335137989766931775669),(716,1121528812594897041),(717,420),(720,30788406132753),(722,2751725593),(723,202317723697256),(724,202317723697232),(725,202317723664464),(726,17594266632214),(727,491552),(731,3959685149),(739,927828394858102817),(744,563013732679770189),(745,132505043935377),(746,1058470171944542347),(747,1121528813198770333),(748,409868250168680467),(749,26296202859679909463449614),(750,224307486441571),(753,5839044630),(754,1117027413601517748),(755,596757829619378413292138127536),(756,12618608894184235065366),(759,206716307144808),(760,1693419988130267192),(761,206716307144760),(762,424),(764,1630362445917470779),(769,11437526291493953937430),(770,4464634531228745654297),(771,1711436585663037500),(772,1711436585662906428),(773,1035907085977788447),(779,4611951761595419590678),(780,1139531660124225561),(781,11807051216545395441694),(782,86871620321313),(783,270233571908861969),(784,9150666053128802877545),(785,76170370348470869838495889),(786,10551893411576533925905),(787,14351864145614343323654),(788,8117553796213210980506),(789,14499438098204019736582),(790,14647012050793696149510),(791,14315123789751604543522),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,139102113751193),(796,3449143),(797,114860719424487787185266717),(798,3514655),(799,3547451),(800,563016480452206679),(801,1080977169931173903),(803,8389091360),(804,58827899101234),(805,3547417),(808,3416349),(809,3383583),(810,918821195066122256),(812,68723436568618),(813,6715335502891617730614),(814,986405980031377547),(817,10662668463157113323554),(818,3350817),(819,14794739135668052885538),(820,166033168457770),(821,37782326473739374294351901),(822,58830784872486),(823,1441220607818858525),(824,1080990361923182691),(825,3186987),(828,3187043),(829,32988167667726),(830,7785431122),(831,1085494517749383337),(832,66528239034471),(833,1441184320109928477),(834,3547439),(835,3186995),(837,136349642858551),(838,58830449360938),(839,563013732679901244),(840,481935743771099215),(841,1115127104275570395223909618900013957127421958),(842,3547447),(843,56630956449871),(844,7583760416),(845,86446239720617418101612558),(846,26125345419253054536899987026500122338348176130054),(847,68727597662268),(848,1612345298024710199),(849,32989308665882),(853,10551803352778528759833),(854,810742502202261534),(855,3547457),(856,14647165200672710262850),(857,2028471242300489109506482273075206),(860,14942313105852063088706),(861,8120623136),(862,15052993570294320398402),(867,175925820104721),(868,9335174029561348718773),(869,3481935),(870,3514703),(871,69823804902845401987997718),(873,13208413754460539248678),(874,1139547061005811892),(875,1657454963121332327),(876,3449175),(877,416),(878,3514711),(880,3383643),(881,3416411),(883,1139543212379840688),(884,3514715),(886,32987429388305),(887,1080944184179867760),(888,481935193277063182),(889,1116972981198831736),(890,563012083009732650),(893,1441184869798633497),(894,1053928081825472543),(895,58830784905258),(896,3481959),(897,59822521210098784730594229708680224808),(899,10551929453568162258970),(902,344102),(903,1139543212648177852),(904,1139547059864731801),(905,3481963),(906,9150404802557564420126),(907,72846488431799449416040480),(908,6912663566),(909,15089999657227509891106),(911,1657391190909968464),(913,32989308600346),(914,108203325476540737525571663),(915,129757607059595),(916,355817358729936913),(917,355801964828868625),(918,3416435),(919,3449203),(920,1139543212111134889),(921,4169450593403881996302),(926,12618554831202262114374),(928,7583793184),(929,139104060145821),(930,481941790816591927),(931,32989308706842),(933,1116994974383554617),(934,66528037625912),(936,62129386938385),(937,136351656902688),(939,8121024568),(941,409860003831472150),(942,458784),(943,130869909619354619324129294),(944,265729422391386126),(945,188030850195478),(946,1441184320109936669),(947,98968060395688),(952,17044175241230),(957,1058466322848489614),(968,111230030553349177599451166),(973,120959769239709),(983,66528037625936),(986,111230473644551597720403998),(988,50031738830877),(997,1657386792527716369),(1011,819754099772031030),(1013,837749804301860922),(1015,139102180843673),(1016,66800678634040638034854036),(1017,16980467865),(1019,58827831918618),(1021,136903896252623),(1023,1288072926284996630),(1025,9335174025161289031864),(1027,235851083202582),(1029,9335174026809415475353),(1033,1396146123604959254),(1043,1121528813803233487),(1051,66528238559257),(1053,539769060099315557196938428422),(1054,16711393425),(1055,15975961310915394265102),(1066,4464634533428104454169),(1067,203424282624101),(1068,11807051246232075632672),(1069,1035914782559559695),(1071,12322933991431280402446),(1072,7464223873909382567510261274869794),(1094,110024055992072573796311072),(1095,1540347076876484630),(1096,113813011112078),(1097,166029074620433),(1098,11807033228536776048672),(1099,3689646071011162185745),(1100,1292580927314640918),(1101,819742001720664094),(1102,1121528813870055600),(1103,770202407363797126),(1104,1058459725644046478),(1105,113813212414094),(1106,3449209),(1107,3088705),(1108,157783945576480),(1109,1139531116610969805),(1110,1139531116678127770),(1111,1693419988130340967),(1112,8486484160886587252763),(1113,10551893412126692392977),(1114,58827899101210),(1115,8523382168583667310797),(1116,166030081343529),(1117,1139543210836074669),(1118,1121528813870252205),(1119,1441220604195176480),(1120,175929444237344),(1121,9150666051479267770566),(1122,116562125701262),(1123,139102180860061),(1124,6125540270296067348021251699720226),(1125,116562259992721),(1126,954876934080757899),(1127,3547423),(1128,931007081019862663705383075870),(1129,321),(1130,114363101986887),(1131,206716575621176),(1132,130869909619354619324129297),(1133,166033436925966),(1134,11142887365098558701582),(1135,113812742217870),(1136,139100838690973),(1137,68726657867831),(1138,1657391190910009385),(1139,2535600816101810032318700660940834),(1140,1612345298226266150),(1141,1067469673812541582),(1142,1139543212648366288),(1143,1040449725315334286),(1144,120960977207450),(1145,1139539912234213546),(1146,940945655644524570919362330681),(1147,1693422187489067064),(1148,1116994972370288697),(1149,129207314800844),(1150,8634058125027579117706),(1151,3416379),(1152,32989040082969),(1153,1121528813870244013),(1154,121510733422799),(1155,1040449725382910154),(1156,139102113759385),(1157,16980353224),(1158,8043708259925788049435),(1159,1116992773749678110),(1160,3481903),(1161,235851351777350),(1162,16980353239),(1163,1558295504688332826),(1164,1139543207480066078),(1165,1139539913509134509),(1166,3383607),(1167,1117021358502240355),(1168,2629943),(1169,1117024661197946937),(1171,59380809392170),(1172,76473450479738995181469876),(1173,8634112156669644849190),(1174,11806479223651947700256),(1175,1080977170870697999),(1176,1053941280395296874),(1177,138550948626493),(1178,139103053766856),(1179,1396148323769171990),(1180,3416445),(1182,1414163272303042586),(1183,139104395960529),(1184,15201252107413974097952),(1185,1540287703248683087),(1186,238052656504864),(1187,986402131270672523),(1188,109416420787265219343114270),(1189,8855473096552094556231),(1190,8486322015906839584791),(1191,132506722214088),(1192,111230326070596810631381046),(1193,1116979579207491614),(1194,1035947767908458579),(1195,108207494967665988297621562),(1196,1035930179346415677),(1197,120906233110589793607516210),(1198,120409073909917),(1199,563016481458970684),(1200,14429692049),(1201,1053929181136314398),(1202,32439351566358),(1203,76473708666577839018942496),(1204,3481969),(1205,136899802136609),(1206,1139539913106604205),(1207,1139547061341266093),(1208,16711598166),(1209,8855256894083166593046),(1210,58827831959578),(1211,12322906976431257542670),(1212,927827290380279867),(1214,10551893411576601034759),(1215,1035947773277192231),(1216,981871589849776161),(1217,1080950782457413665),(1219,132506923630807),(1220,1139547053219913757),(1221,120960977649866),(1222,702645112874147868),(1223,1058466873409716429),(1224,960732748074450556284108587042),(1225,264949393987766173110248816646),(1226,1612345298024603689),(1227,1135043456143368222),(1229,1360145915297710094),(1230,1117021357562339383),(1231,923341288442667156),(1232,1666400589724663858),(1233,767614100285683726121861111835),(1234,1053968769124950074),(1235,1053968768856514614),(1236,1396148323836420118),(1237,1117021362931564587),(1238,132505379938511),(1239,1139531116342476954),(1240,129207784136843),(1242,1360145918250672183),(1243,1139547061341741275),(1244,432),(1245,1085496716705767622),(1246,1139543212648317098),(1247,139104597278781),(1248,114362632364189),(1250,1666385743700254775),(1251,1139531116342493384),(1252,16645005492),(1253,76473450479738995382894798),(1254,13208413754460539248695),(1255,990912328639144083),(1256,1080950781652107297),(1257,139104060407989),(1258,1630362445917274171),(1259,3416427),(1260,134704537428114),(1261,9298244509316563935374),(1262,1085497268072161425),(1263,1085453831523016735),(1264,1612416773058781282),(1265,12765556774406822780959),(1266,1135020363916157006),(1267,1058466323049865370),(1269,995408229805039670),(1270,1135033560404377661),(1271,932356186828955783),(1272,1080950781652107279),(1273,1657393389933256784),(1274,3449191),(1275,1040449725315760270),(1276,1116979579208007713),(1277,114363102093451),(1278,14832853192),(1281,1810641),(1282,9298239938636793921578),(1283,120410617782426),(1286,1761484),(1288,235851083300886),(1289,120410617741466),(1290,2040012),(1294,14228791503),(1295,28521611278),(1299,16174973137),(1302,614088989689740372977409851544),(1304,14765596832),(1306,139104060407869),(1313,1135026966354985116),(1314,98967590625448),(1317,1139539913039519931),(1318,1058466322915647686),(1319,139104597270716),(1320,986406529988247702),(1322,819734300642762767),(1325,14295892128),(1327,927840490828922958),(1329,1441220603993653277),(1330,9298244509318241820880),(1331,13356005721448725102666),(1332,1135007165749616694),(1333,1671321),(1335,1058470171474796714),(1337,1040449725517127830),(1338,7674777888648898789520),(1339,262466865186225991416331452422),(1340,1139539913509396685),(1341,1139539913509298381),(1342,3357699252176986251278),(1343,3210048751038095417370),(1345,13429788193594314154028),(1352,5940563244597837381766),(1354,9298244509318241714380),(1356,14765654049),(1361,13208413754460270772294),(1362,1040455772629557383),(1363,11585037213481465954335),(1364,8671005660219488985293),(1366,11437373169657520209951),(1368,1058466323251216591),(1369,1121528814205984976),(1371,1441214006856777753),(1373,11143175551487534530598),(1375,120410483171473),(1376,13758603409),(1392,1139544860908806301),(1393,9298240006267967611082),(1394,9298240006267967471818),(1395,16617195862012337906097615151594356742),(1400,114363101405199),(1402,10551929440373620023313),(1406,76473745650166570851860680),(1407,120960977616923),(1410,76171182131347190535807180),(1411,1035941176207327271),(1413,12765709898993713274909),(1414,1139543212648267957),(1416,544757697290793403921059741836),(1419,76473450484245341574242449),(1420,139104865845468),(1421,14020088512500718198876),(1422,203424885801010),(1423,132506990485703),(1426,8855419025868774957083),(1427,1378133375638200343),(1428,222108463186019),(1429,1085496717980950733),(1431,127008761258150),(1433,139104396075209),(1436,129207314858189),(1437,132505916833952),(1439,1441220608355950633),(1443,132505916858528),(1450,1414224295265525810),(1451,121510733349021),(1452,16980582641),(1453,1540278906014392339),(1454,1085496717980852429),(1456,16711868620),(1457,1121523315976560841),(1461,175930249535520),(1463,1139547610493149365),(1464,1139547609687875765),(1465,1612416766616059942),(1466,97318256050320),(1467,129758144544970),(1468,129758144053347),(1470,1135039612953878729),(1474,1139547061341356205),(1476,15237947467412210933847),(1477,76171182131347190535864527),(1480,166031557738513),(1481,1044962122311327951),(1483,129207314849999),(1484,120410886234317),(1485,8707921672962383143112),(1486,1058470170803519626),(1487,1116992773615460380),(1490,986399382491603098),(1492,1040445877025063113),(1494,11437508292489815449622),(1495,10551929453568162258958),(1496,127558852329543),(1499,14832722120),(1500,114363102478351),(1501,9298244509318241714379),(1502,9187564043225576104141),(1503,1058460275534569670),(1504,1085485721589465289),(1506,139104396075212),(1507,86441553801713007995387935),(1510,1657391190910009447),(1511,1139531665762771132),(1515,9335151511563212128465),(1516,76473708756678421285077164),(1518,188022595969046),(1520,563016477901783072),(1524,1139543211507310793),(1525,139104597410001),(1526,139104932724896),(1532,16711819471),(1535,2150183023526277184971203076702218),(1536,6715331001493094449206),(1537,136351656902713),(1539,579421832554398342737652990090),(1542,1116992771535577142),(1543,1441220608355901472),(1544,122407096840658888262115334),(1545,14832697501),(1547,129206643695786),(1548,1085484072322023622),(1549,262466865186225991416331493382),(1552,563016477834674208),(1554,120960171901073),(1555,10537345169),(1557,544755278406032920444406988938),(1558,255045873673483131460744527882),(1559,10551947455322220896270),(1561,76473081472792229632860314),(1563,20268245006),(1565,986403781008212107),(1566,117570471193471488694116358),(1567,1085481323207401670),(1568,113812943978638),(1569,29058482190),(1570,8892141388778314014750),(1574,1396148323836420134),(1578,139104060244156),(1579,1040455773166624934),(1581,986402131404865678),(1582,8523413693780991590534),(1583,1058470171944542378),(1584,203423811911730),(1587,936862535235256395),(1588,11031603344631304355874),(1590,29922832695026112912244742),(1592,1121528814205984944),(1593,8855139785649448001595),(1594,127008760782983),(1595,15638102220),(1598,113808983597131),(1600,1121528813870399654),(1601,20268245034),(1604,113810192179353),(1605,1139547610761617589),(1608,1139544862318485692),(1609,936862535503691847),(1612,990912328639144093),(1613,8892398125847945208020),(1614,1058466322915647630),(1615,1080981022584717456),(1619,132505178193935),(1620,12281397278),(1621,1139539913106628796),(1622,120407261946010),(1623,927841589400092687),(1626,14832853207),(1630,136904970035414),(1632,1058466322848104590),(1633,13208337187767973437495),(1635,9298276032309361516649),(1636,1062978719843827884),(1638,9298240006267967209642),(1640,1116991675178483832),(1644,14832820381),(1647,1135039055613829232),(1653,120410617364555),(1654,8486430102296889712670),(1655,62476251402708055010567875212901515298),(1657,9187564043226314096808),(1660,1053944579600334891),(1661,711654509138894875),(1664,7896044219949998620695),(1665,963870386016215063),(1666,1035926881885814886),(1667,13208332681419566997559),(1669,1117019163639873575),(1670,1121528813870096557),(1672,11437373169657520111647),(1673,50180385245267462592221979176201240582),(1676,11807051242930184871992),(1678,5132066196407619980652129329676442),(1679,1035914785915191329),(1681,1117027412125221016),(1682,8744693534779314937998),(1683,10552181672741024563231),(1684,1711436585126035516),(1685,3948013091777675517969),(1689,1040445877024596103),(1691,1058466873409659027),(1693,1058466322915647623),(1694,1085487920612253835),(1695,117570471175457090184601610),(1700,1085496717511073962),(1706,16711917725),(1707,122407096840658888262115343),(1709,487304290122605574901487157182466651111458),(1711,1121528812259319953),(1713,136905372696736),(1714,175929981067296),(1719,136903157612701),(1720,136905372819687),(1722,9335174032310597722319),(1723,503638508511075218679651362702857299361826),(1724,67133518578305132504567109716080394274),(1725,14942159955973921456143),(1727,1139543212648169648),(1728,132505916407953),(1729,132505916399761),(1730,132505916383377),(1731,136903090479249),(1732,136903090495645),(1739,262471398731836522570574807046),(1743,1116992772810154000),(1749,8043744286519219970071),(1751,1139531116342124698),(1754,13208332681419566997542),(1755,8855491110951476633678),(1756,1117005969499996217),(1757,1139540462795194525),(1758,1080962878159519856),(1759,13651032017342168522807),(1760,1855551774074306620),(1761,936862535504150543),(1763,130304208887976),(1766,1612347497450889271),(1767,1080992565912535083),(1769,708177872841491411418101317646),(1770,9150269673679834308631),(1772,9150566947541339070491),(1774,9298240005716868702286),(1775,8670987648569691291786),(1776,9335137998015013798060),(1777,9298140900131283918875),(1780,9150666051479267893455),(1781,1135035761441079339),(1787,1040455771018895529),(1788,8670987639219748421766),(1790,175929444204576),(1793,9150548945242827260056),(1798,8486484144393913065499),(1799,139102919458976),(1803,15052930516600733884422),(1804,11584825526706189361181),(1808,981871590654828571),(1812,131953677172766),(1814,76472638732920062094139546),(1815,55616380669045303061651592),(1816,24830951459),(1818,9335169526511544582330),(1821,9335137998015013822650),(1823,1085481322938507406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203411bc3090d1d 0x149c64c881b103a 0x1cf42298b390852 0x1c6c34f428783c6) (w 0x119c21586bd0986 0xa1c1bd810d17ba 0x29ac0f18c130772 0x1f9440b84810922)) (q (w 0x1f340298173101e 0x17bc10a854d0dba 0x13ac2e684f90e7e 0x4362f584eb1806) (w 0x189409586291021 0x10a441e877315ea 0x1b745ee8467102a 0x137c3c9854d0c7a))) (q (q (w 0x285424981e31a06 0x14c086881f08fe 0xe9447e410d8f9a 0x22ac5fc8bbf07e2) (w 0x129c1aa807104a2 0x20f450a87cd0bc6 0x78c029810d1042 0x340c3b981b308fe)) (q (w 0x14c3e6847f107a 0x4ac19c42878f26 0x2f7421488150962 0x153431e86dd04ae) (w 0x13843e681e31a06 0x14c08688210f26 0x207c270896685a7 0x25843b981b3050e)))) (q (q (q (w 0x14c086882105a6 0x2052143c7930f9a 0x9441fc86cd12ee 0x153432d87111036) (w 0x1fcc188828b0fde 0x13841438493039e 0x14c3e6810d1042 0xf3c2498b18821b)) (q (w 0x12446098a6b1382 0xd2a128c10d00a6 0x10fc32284a10972 0x268400e80bb0206) (w 0x205c2178bdd013a 0x46c0c6880f0fca 0x29ac1dc848103c6 0x1cbc2a686e90dba))) (q (q (w 0x304c14588110b36 0x17bc29c86810922 0x1cfc1288821181a 0x149c40e81c509f2) (w 0x124c40f810d00a6 0x60c06484408207 0x40c40a8151095e 0x304c4e083c507a2)) (q (w 0x12042488a6b0916 0x40e029810d038a 0x714128c1511959 0x13c051806c850f) (w 0x60c0c281a904b6 0x2b9c4f78810809f 0x4ac60089170722 0x7407280eb009e))))) (q (q (q (q (w 0x1ba4229846706aa 0x78c2a6842f0dba 0xd44222847708b6 0x20543c987e5102e) (w 0x71427d8103050e 0x33e2027c10d00a6 0x6fc3948229182e 0x2f7436c859a80db)) (q (w 0xd4c03687928147 0x20440bf87730f36 0x53c27d804f143a 0x43402981c50206) (w 0xaa430a8a6881d7 0x3ac180899f1622 0xf3c081814f101a 0x1e6c027835307a2))) (q (q (w 0x43402981c509f6 0xcc4180806c81d7 0x1dcc40880eb030e 0xd4c0bf8a1d07a2) (w 0x7143cd84fb009e 0x40c3c98053021a 0x35bc0bd8820809f 0x40c0278a0309c2)) (q (w 0x13e029810d038a 0x29aa029c8d30675 0x1a4535406d8a32 0x40e5188d2281d7) (w 0x43635389390c0d 0xc8c3f783cf0c25 0x5ee4d582f0829f 0x17120bfc07d0e31)))) (q (q (q (w 0x17dc2b74187855a 0x184c12a85b30996 0xbea12dc5970996 0xa1e3a581a70356) (w 0x1abc4d582c90675 0x26e4140863f05e2 0x96c5c283210602 0xc8418082ab050e)) (q (w 0x96c4db825b170a 0xa1e4c487c484b7 0xd4c1c5896f0b71 0x165c501845709ba) (w 0xaa60fa89c90ade 0xb4e0fa83210da9 0x6ac6b1893f17d9 0x165c3a142a98552))) (q (q (w 0x7c46794327864e 0xe2e03c87188697 0x1cdc38587030891 0xb0c16286670c6a) (w 0x1fa41dcc75d074b 0x9042fe85a31056 0x166c39789f50552 0xe9415688e8878b)) (q (w 0x172c2e281db0eba 0x168c1e283210c1e 0xaa42cb82410bfa 0xf162cd872f13ea) (w 0x253a0b2c1651789 0x2134032c5f700ca 0x5fc3c143c98b2e 0x183c2ef83c90b32)))))) (q (q (q (q (q (w 0x13fc4d283210c26 0x5942f58597078a 0xc040d3417f8a06 0x165c5c282d30e96) (w 0xf2624381e2878b 0xf3e432869112aa 0x1e841e780651095 0x183c25b875d058e)) (q (w 0x20b443c83210c26 0xaac1e2816502fe 0x140c12d82a90b2e 0x5fe183874680cb) (w 0xe92190ce0d0f7e 0x8a443189bd01b2 0xbc4164813703b2 0x168c1838765127a))) (q (q (w 0x140c15482410bfa 0x26e431f86af0502 0xc842cd872f13ea 0x36612d832700ca) (w 0x18a1e2c4ff0f81 0x165c30785cb02ca 0xb241e283a480c7 0xc0412781a7137a)) (q (w 0x3643d687bd00c6 0x166c4fa872f0642 0x168c28180650502 0xc9c15482410bfa) (w 0x2c741a5406384b6 0x165c3078b850b96 0xd4c26c860c80cb 0x14142e28c170b96)))) (q (q (q (w 0x3662cd872f09fa 0x26f44d582c9034d 0x22ec178838901b2 0xc046868255049e) (w 0xaac174828100ca 0x18fc03182a90b2e 0x1962cd872f1372 0x2acc686870f0a09)) (q (w 0x183206cc5970696 0x22942f885cb0dce 0x20cc3a5833d0d52 0x21aa0b2c5b30a5a) (w 0x1940b2424f826e 0x2e14169830104aa 0x165c155806301b2 0x93c3e240638552))) (q (q (w 0x3660f5877080cb 0x1e620b2c333009d 0x173c250878f068a 0x3e408080f30a12) (w 0x28c3ab85290dd2 0x6a2127c42f0a9a 0x1bc055811900a2 0x1bc048824e80df)) (q (w 0x17ac70183770556 0x28546018287071a 0x13dc01082e30356 0xb8c21081650556) (w 0x242c0748a0d0042 0x12dc26c84cb09ba 0x2ae111806f89c2 0x1f12074c2010575))))) (q (q (q (q (w 0x19f208cc787037a 0x7b20b2c42b0896 0xa8c1464145828a 0x93e2e686048447) (w 0x35da12ac72f0b35 0xb2419e425b860a 0xaa621783b68547 0x249a09ac4bd0269)) (q (w 0x91411c42d38aea 0xc9e2668c988643 0x30621a2c30100a5 0x16a2078c0f1119a) (w 0x1a64418434b87f2 0xdc61b8854c86ef 0x1a621c4cdeb1125 0x23121c6c7df121e))) (q (q (w 0x8721e2c47308f6 0xf34621421d96ba 0x180a1e6c70d1372 0x11bc12543cf81e6) (w 0x10fe158875c87a3 0x112e41c80ff0ec5 0x612237cbbd16c1 0x3062239cb5702aa)) (q (w 0x11d61b483ab172e 0x9541a383491389 0xda44dd8a0c8917 0x2f145de8b188943) (w 0x122c41144ab8b12 0x1ddc18887968917 0x1842257c1b7036a 0x19f435d85cb0156)))) (q (q (q (w 0x130e42083470692 0xd1c1a485cd0cf9 0x210c1a284c28693 0x130e42082c90692) (w 0x166c36c847f0895 0x112e26183310fa2 0x122a261c24317fd 0x10c4506444b8896)) (q (w 0x122e19987d08863 0x386226cc4cf15f9 0x280c48344df860e 0xda423b88c48a23) (w 0x153436e84528a33 0x1d721a1c3470686 0x21043cb834785ae 0xd0c41c847f0902))) (q (q (w 0x203c257848a88a7 0x11fc420444b8896 0x114c22588430692 0xd241a188388693) (w 0xd2607784c68687 0x53c27d8527084d 0x138451883111212 0x109e4548198829f)) (q (w 0xce63cc83391089 0x1036425840d0f01 0x2c141d5802d1a75 0x112e21e8a50805b) (w 0x1872229c85b160d 0xdaa245c2e312c2 0x44405c436b882e 0x4460038c5d0173))))))) (q (q (q (q (q (q (w 0x1a944608923034d 0x36e434c44af89f2 0x205c3af44c7909e 0x22c13381d7087e) (w 0x17d448889b906ea 0x27ac1a945398686 0x11162228491032e 0x1ebc297854506ce)) (q (w 0x1aec40b88190c6a 0x75c1088d0b0486 0x24444b4826704ca 0x131c257829b0bea) (w 0xd9e1a186991806 0xfec1fe84450d71 0x91c16a87af03d2 0x205c4a8881f1032))) (q (q (w 0xa6c2fa89690fca 0xdba1fec3431806 0x300c188888b0c8e 0x1f46cf83fd0d76) (w 0x1a6429c890f06ce 0x189a1b3c4c7095e 0x20e1a180890106 0x221a044c3310fbd)) (q (w 0xff640e836f8d76 0xcc40f0436786ce 0x78c07288ee888b 0x1e940da80888923) (w 0x6746ab81988113 0x14d42f7453d8686 0x15be4e58b0c8a6b 0x75c0ee8db50ff1)))) (q (q (q (w 0x15be2b789288b33 0x66c32986a510b1 0x18c42c145b38fbe 0x541de80470492) (w 0x11940be8d29017a 0x194449c81991616 0x1a9435386530dc2 0x128a0bec343097a)) (q (w 0x5560aa815f02ce 0x6b40d782710f09 0x29420afc7c30fbe 0x1a42724115822a) (w 0x1a7c16e888680d3 0xc2425b84d50fe2 0x36bc0e688890656 0x23fc41f84df0f86))) (q (q (w 0x1f7c49786db1372 0x32c063827702aa 0x20c406980070016 0x1f0a0b3c3330512) (w 0x6b60d581cd09da 0x11cc3e1815f09d9 0x9dc0d681290072 0x1c00580cb018e)) (q (w 0x3c09441ad8fbe 0x6b40d5815f1112 0x5543ef80ff0ffe 0x1c00580cb018e) (w 0x4a401c8a12801f 0x31c0aa800f038e 0x34c003800b0196 0x1b1c3e1400f909e))))) (q (q (q (q (w 0x6ac5d787df0386 0x3c3c286430076 0x13e42a686a50c7a 0x88c14681f30542) (w 0x32c0638167103a 0x217441880070016 0xee0658a50801f 0x55406980070016)) (q (w 0x21ec6e786fe8197 0x57a069c9e71102 0x3fc2534129864e 0x6b63ef892f02cf) (w 0x24140af8d2707e9 0x6be31e87df064e 0x20743ef80ff100d 0xd540d7422390ba))) (q (q (w 0x207442e89cf0446 0x6bc2148400835f 0x217440e87df0dba 0x287452641af8662) (w 0x18fc5aa422386ca 0x222439a856d061e 0x24d42e487c307a6 0x88c27e8ba506a6)) (q (w 0x10a4418800b1bbe 0x88e0aa84a90876 0x22042fa891111b5 0x316c03882230493) (w 0x20c414081550952 0x1414003820c8513 0x55425a83ed13ce 0x266c1978830851b)))) (q (q (q (w 0xfb4146852b03f2 0x141444084b500e2 0x5544f385f51222 0x154c2de8608851b) (w 0x133c26888891266 0x2cba150c831096e 0x23fc15083531906 0x1b6c346874f1222)) (q (w 0x281c6e784f90bea 0x220425a83910962 0x5544f3832f0a0a 0xa840aa80d28543) (w 0x55425a8391065e 0x2d5c639888881a7 0xd9446242a1935e 0x12c414682a1069e))) (q (q (w 0x2222146c83102aa 0x157c2b986010c2a 0xedc25985cb0722 0x1c4c14684290512) (w 0x192408885f50602 0x55444085051b9e 0x88a088c8310502 0x34dc1d589e70a22)) (q (w 0x20c414081550222 0x27c441f89b88223 0xdc2111c3310fbe 0x10a407f84a715e2) (w 0x57c03680888513 0x232c19887df0512 0x2174064843b02aa 0x88c197881d087a)))))) (q (q (q (q (q (w 0x377c6e7870c80db 0x207408885030872 0x226036800b0666 0x22404b422393e2) (w 0x2c00382491982 0x88c036883102aa 0xccc55f84a28113 0x1b421d80891196)) (q (w 0x44433885c88447 0x1cb4111881d0502 0x20c421488810db6 0x13042d9411180da) (w 0x30cc1b28ba502be 0x293403880910a06 0x4441d58cc11bbe 0x10ec03680891196))) (q (q (w 0x34c036c1550016 0x1b46d78a048113 0xa0432481e102aa 0x22046e78089103a) (w 0x20c40aa806d13ce 0x34e5ab84b08113 0x4464438cdf0be5 0x1534044832f035d)) (q (w 0xcc437d87de835f 0x13e4352881d0602 0x281c19784850f4a 0x6bc03681550112) (w 0x88c01d82fe8447 0x21ec27f868d0452 0x12d41c881af18ba 0x22042828089065e)))) (q (q (q (w 0x2c003806d13ce 0x4a40d6403b82aa 0xcc4197881d0076 0x13340c2406d90ba) (w 0x6b419881ab02be 0x207442e806d0192 0xec0aa8331065e 0x4a4072837480db)) (q (w 0x1f7c036843d14a2 0xec42781550662 0x2260aa8a5080db 0x3fc064c32f1039) (w 0xdd4072808910ba 0xcc401d884f0fbe 0x22419881288113 0x57c0d680c88113))) (q (q (w 0x4a642e83230193 0x6b640e815f175d 0x38bc16082df0221 0xdc0f881f3065a) (w 0x13e439f80cd0252 0x72c3d289b9107e 0x21743ef806d125e 0x153431e8089087a)) (q (w 0x6b201bc03b109e 0x2174036832f0636 0x153431e8089087a 0x33601d892f0fbe) (w 0x3346de831f0191 0x2174036803b006e 0xde1988089087a 0x1e9407781b506e9))))) (q (q (q (q (w 0x32c42e800f00db 0x1f7c01b803b109e 0x22627f8880801f 0xec42e806d109d) (w 0x3ac0c1406d8fbe 0x3740e784cd107e 0x1b449784a31372 0x1f7c01b803b02aa)) (q (w 0x55400581148077 0x34a036c03b087a 0x1f0c16688870906 0x1e9407686ab09de) (w 0xa042a6863d0fbe 0x37425140c9903a 0x55403680c90212 0x10f400780371062))) (q (q (w 0x1c4073400f8076 0xd0c0d5803b8352 0xd0c01d89b880db 0x2d443988010392) (w 0x3c08280371062 0xee00781a302aa 0x1d72007c333001d 0x112c42e40c9858e)) (q (w 0x3c4b980e5053a 0xdc41881550076 0x309c6448098801f 0x220201dc00b000e) (w 0x6a2065c84f12ee 0x1f0a048c1c70122 0x13e435286c70076 0x1e1419881a91062)))) (q (q (q (w 0xee0e481050122 0x6ac0e18445067d 0x78409b893c8123 0x207400788690f86) (w 0x1b6c47f8c271062 0x24419881a90132 0x1c01d84f90d4a 0xee19981050016)) (q (w 0x1b741f1849b1285 0x21ec4a5854d0d9a 0x7843a34091909e 0x52c4188333103a) (w 0x1c01d812b02ba 0xec14e89728077 0x32204cc85d0666 0x26408781a90356))) (q (q (w 0x207401d87a50296 0x4dc3a3403b8666 0x21a417487c303c2 0x266199881d001e) (w 0xec03880e71371 0x2d4199881d0132 0x9d41a188731002 0x26610183ce8077)) (q (w 0x105400d80eb015d 0x34e0e78c88819b 0xcbc082c6471061 0x43e1a188968213) (w 0xec3ef88731002 0xf2c42e89610f0a 0x446197803b001e 0x1fcc03d86f11101)))))))) (q (q (q (q (q (q (q (w 0x24241fc8785109e 0x4440e787ef0622 0x3c43481091112 0x2742084c03b0fbe) (w 0x4460da87a5184e 0x42601d87df0212 0x217408ac0ff0145 0x1f7c00788690902)) (q (w 0x4a6084881d0076 0x13ec203872b109d 0xc340d98a0d19b2 0x1e943c28109103a) (w 0x4de01d87df0252 0x22241278d55110d 0x1e94084881d09c2 0x4dc42e842f0252))) (q (q (w 0x30aa0a5c00f10d2 0x101c50e812b01be 0x213c46784fb15ea 0x29f45ee807b0dbe) (w 0x6cc09b885d0296 0x3c434800b0f0a 0x1f7c094830d0f4a 0x37e084881d0076)) (q (w 0xec3ef830d0145 0x21a40948109103a 0x258442e4137801e 0x1e1206fc0df026e) (w 0x1e9416381d10b42 0x2074094830d01be 0x37e01d87df0212 0x2f7436f86af0681)))) (q (q (q (w 0x37c59285ac8213 0x260c007803b0fbe 0x2172094c03b01be 0x4a407f830d0902) (w 0x412094c03b0fbe 0xcbc01d88891306 0x41606f8129103a 0x2c944c181e10c3d)) (q (w 0xc443c2800f01be 0xec3ef80ef0f4a 0x4a440e832f020a 0x3c3ef8b250b5a) (w 0x4de01d80df1306 0x52e50684dd09f5 0x221c16b81770945 0xec06f847f122a))) (q (q (w 0x1e9409b885d020a 0xee09b885d0902 0x18b206fc3431325 0xd0c31841058686) (w 0x5561a18632826f 0x189a0aec3430d61 0xd0c31541778686 0x68e1a18c108307)) (q (w 0x33ba0d4c3431859 0xd0c68941ad8686 0x70e1a18d7a835f 0x14fa0e3c3431a7d) (w 0xd0c61e42238686 0x5261a181488493 0x1d7a0a1c3430285 0xd0c473424f8686))))) (q (q (q (q (w 0x39e1a180e684eb 0x1a4a144c34308b9 0xd0c2a2428d8686 0xa861a188d8853b) (w 0xa058c3430161 0xd0c03a40038686 0xb761a1869c80eb 0xe7a16fc34309e9)) (q (w 0x194c0cd431b8686 0x4c60c68130863f 0x358a02ac18d00a9 0x6cc08443278bae) (w 0x6ce17782648213 0x1a14177c19b067e 0x15344dc863d0d5e 0xcb60db8ca88657))) (q (q (w 0x1fa4415810f1951 0xcb669e8775065a 0x11421a1c3ad078d 0x15c4cd81f918ae) (w 0x1a14005834300e2 0x3c21cfc3ad1372 0x11441b48a73086e 0x24c3ee86ed01ca)) (q (w 0x221418483c700ae 0xeb4282800b073e 0x1c446d439f865a 0x316c4dc86850797) (w 0x1e0c18488b50256 0xeb469e839f0f12 0x113c61d432d865a 0xcb2078c36901e2)))) (q (q (q (w 0x1142196c0f10cba 0xeb4005845f00be 0xf3e4ef80d6873f 0x251c1e9c9330b5d) (w 0x26e434288dd079e 0x2f0469e80710126 0xeb4196839f018a 0xf1a196c32f0686)) (q (w 0x140c078845100ae 0xeb4005832d0baa 0xcb63a087de81e3 0x1d043c2439f82c6) (w 0xe7e1cf812b0c3e 0x58c07887410945 0x6c05743ed9266 0x6ac06b82e3082a))) (q (q (w 0x15c028816307da 0x124c4af87e080a3 0x57c17187e30fba 0x2be02a8cc10666) (w 0x2bc046809301ad 0x24cc19640af81e2 0x1f0c3b08784865b 0x24c19687411062)) (q (w 0x2bc0788071011a 0x316a049c93300a2 0x14404980af875a 0x24e1c383ee80a3) (w 0x11441d6894706c6 0x1440ac83ad0016 0x38b40494051865e 0x114425988ad126a)))))) (q (q (q (q (q (w 0x24e02883ad0016 0x3c649a83631881 0x232c62a8301073d 0x27ec44888eb135a) (w 0x3c4256843709c6 0x5640288333075a 0xeb44c5809300ae 0xcb44488934865b)) (q (w 0x1441d6809300ae 0x3fc44c870680a3 0x1f8c33787aa8127 0x20bc4968882865b) (w 0x16a1b1c8851036 0x2bc1d683ef070e 0x14259851107a2 0x11441d684b5075a))) (q (q (w 0x175202dc3ad0016 0x15c1a140af8a06 0x15dc1cd434380b6 0x5542fc868d0d8a) (w 0x206c40e8cf9101a 0x3fc07b87e5134e 0x184a1cfc6db13ae 0x20842b9830101e2)) (q (w 0xb9440685f905ea 0x4ac4d3881b19f2 0x26e431f805702b2 0x16c0b486db13ae) (w 0x19b2078c0af00a2 0x80c0aa85311c2e 0x20c441687e912ae 0x5fc3e042e592ea)))) (q (q (q (w 0x3c407a82e5105e 0x66c00a839f03c6 0x166c2d6863d13ea 0x10424c83db0a9a) (w 0x2bc1a181590256 0x3c6028805b02d2 0x1f343ee89750f9d 0x17e02f805a82ff)) (q (w 0x214101831505c9 0x3643b8882d105e 0x166c4fa89b90d2a 0xb940c9813285cb) (w 0x26e4342805f08be 0xd0c0bf80f1009e 0x14402083db015e 0x16c0b181690256))) (q (q (w 0x1e420a87748083 0x5a4095877103d6 0x78c02780ff07e6 0x15c1d6804113ee) (w 0x271a02fc05100b6 0x17543f184fd18c2 0x166c3ee81230e5e 0x1eac3e789750502)) (q (w 0x13c1a1815f00be 0x58c0b481590256 0x16c02b83ad1122 0x10a4558405f80a2) (w 0x13f447582550b92 0xa043ee85d50ada 0x1f3402e812b12ea 0x1f3c02b83ad00a2))))) (q (q (q (q (w 0x2be02d816902c6 0x33e440689bf0e45 0x24d421489d90126 0x2244095800b138e) (w 0x2bc02f83f706aa 0xeb402089f703c6 0x16c0b4805100ae 0x2084187872281e3)) (q (w 0x48e67c87b1101a 0x3c409180ff0b59 0x17c0b481590256 0x1044fb81e3015e) (w 0x14402d8057075a 0x1462c3819a8083 0xfcc0208c1711f5 0xeb402d805d00ae))) (q (q (w 0x10469b8df88083 0x15e068804103ca 0x202443b82891109 0x29ac0da87a880b7) (w 0x16fc508405d8fc6 0x3cc41b84ef0a9a 0x2eb42f9405f859a 0xe0427d40af8592)) (q (w 0x1c8428985a681e3 0x62a091c4f90e1a 0x254c280415f8392 0x18ba0b4c4f90d4a) (w 0x16bc3ae831705aa 0x5fe27c86a5181e 0x20943e781cb0f29 0x79621783708397)))) (q (q (q (w 0xbca01ac0350fa9 0x260a0f5c2f10092 0x16b2088c7df0222 0x52212ac6a3055e) (w 0x10c09080b70026 0x2de0bb862e8027 0x48669d83ab00ad 0x18fc4d4833705e1)) (q (w 0xa042cd89b90c72 0xd6c1f4854c8293 0xb3624f83708513 0x19fa172c4870f19) (w 0x3b41ba426d84da 0x1b34296842c85eb 0x88a187c54d044e 0xbcc391822b0462))) (q (q (w 0x1afa111c9b90c7e 0x41c3e141838306 0xf1447742f38f8e 0xe7e2e685ee8687) (w 0xcdc16288750445 0x120424542238592 0xf16240861c875b 0xf46171827101ad)) (q (w 0xfca1f4c5cb0a51 0xb2427543ed9196 0xc244708788880f 0x6fc19d87750602) (w 0x300c01084f90d4a 0x6ac240847f007e 0x6fc3ba40218666 0x1f1434f87c6837f))))))) (q (q (q (q (q (q (w 0x12dc66c89330376 0x11fc0d5814b1532 0x52e20d8481007e 0x38843a340218042) (w 0x1ecc0d887ce8837 0xc6018888a885b 0x2592094c1290ddd 0xf1221bc747066e)) (q (w 0xbfa010c0210296 0x6dc487414b851e 0xcc41d6428f9b3e 0x93c4dc40218042) (w 0x34cc1b68c06875b 0xab41784005800a 0x20c31789910456 0xb14161833701ce))) (q (q (w 0x4ec2d643c58d0a 0x5c00c866c887b 0x124025868c888b 0x12e18489008093) (w 0x80c68385c10575 0x11765ee886a8897 0x4e3838013175d 0x119a22fc3051191)) (q (w 0x229431c86d9015e 0xa042178828815f 0x1b64057845c88cb 0x11ce07f893688bb) (w 0x28a245c00f0ddd 0x12a6432849b929a 0x9a2256c9130a99 0x4d2134c1d903ae)))) (q (q (q (w 0xc2438a413582ea 0x7cc13741758fc6 0xa9c6488b170bca 0x47425ac589170a) (w 0x133e045824e8983 0x13464dc87e91056 0x11f226ac8f909d5 0x134626884e38282)) (q (w 0x1b8c36e84b709d1 0x109436d854d09f6 0x6ac01084f7079e 0x133a268c18d09a2) (w 0x133e4dc88630fea 0x42c0da85270f39 0x134426784e5831a 0x245c7188d96899f))) (q (q (w 0x314217846101ee 0x1c403f808511de 0x47c374872d01ca 0x5042a686db0eb6) (w 0x6260c48bc489a3 0x70c0f482d50eb9 0x22d4142827d060a 0x26e408f863f154e)) (q (w 0x20944868851109a 0x133c0c688490fda 0x1e54188877489d3 0x20cc27c851d021e) (w 0x29d2276c82b0fd2 0x315c1b485e7014e 0xf1a27ac4130a32 0x14a603889170722))))) (q (q (q (q (w 0x31436d811f0dc6 0x26c276814109ea 0x6340c4850509d2 0x21446b2881089d3) (w 0x2ccc5db85108a7f 0x133c2c944ab8956 0x1dd42e987948a23 0x153436e810f04ae)) (q (w 0x215c71884d104af 0x31421786db0e5a 0x144426785550942 0x14dc59d44a189d2) (w 0x13d6209847709ea 0x95c0a08529023d 0x1b8c39688571c62 0x13d4062842f0db6))) (q (q (w 0x63428884a10a0a 0x13ac41a425789d2 0x237a250c8330e96 0x35fc1108521014e) (w 0x8862098e3511da 0x2efa274c6471115 0x1ea423d8485135a 0x4c4499842688f7)) (q (w 0x886110809a884f 0xfd40fc80711335 0x174c3ce44f58a56 0x13e4087877d0a3a) (w 0x211c43588630fea 0x17ba12bc4cf04ae 0x16c42968b6b114e 0x22942f745118b9a)))) (q (q (q (w 0x181c29187550a5a 0x14862e685730ac6 0x15cc30389450eb1 0x14462e683090a22) (w 0x6342e3852706fd 0xdfc0d5809a86ff 0x1e52294c257099e 0x148461f452b8a4e)) (q (w 0x380c184836513ba 0x149c4fc87a9145a 0x6ac0da85290a56 0x6341e784170042) (w 0x95c267837f00aa 0x1e5425b80da8a43 0x6ac0da85d309f6 0x105c272802109ee))) (q (q (w 0x133c1bf818d079e 0x36e12b8521009e 0x18ba12bc39d0bb1 0x744470439d838e) (w 0xdd40ca83ac899f 0x1fa4412852188fa 0x258419c45299056 0x23044bc82730622)) (q (w 0x26e408f863d0d5e 0x214c0a0818d0a9a 0x14a4271884f0c8e 0x258408144e381b6) (w 0x1f2c3be81d10622 0x138430986110ae6 0xc04184813110da 0x21a441488c108fa)))))) (q (q (q (q (q (w 0x13e439089b90d5e 0x40e06d84e3108e 0x20ac098c10f0ee9 0x33449944e38fd2) (w 0x1c447c831103a6 0x230427183ad0d32 0x1fa441589b90d5e 0x14ae08180db1062)) (q (w 0x1fdc11981db1191 0x1344168830510ae 0x3946fe88c111de 0x1abc342872d00e2) (w 0x26e436d811f0eb6 0x50415583db0a1e 0x13840e88c2489a3 0x47c25189f10a6f))) (q (q (w 0x15163238889031a 0xc1c3c384cf0f89 0x1abc46080790602 0x13444dc811f09d2) (w 0x36c081852b0a8a 0x1df416b81fc89a3 0x1eec06984cf0f3a 0xc04184830710da)) (q (w 0x21ac4dc86af1182 0x36c29584d110d2 0xda421841fd8206 0x3145e3804e8863) (w 0x47c46780710a32 0x7f4081852b1372 0x21ac35d88148207 0x10da081c1fd0206)))) (q (q (q (w 0xd7404e411f81fe 0x4fc0fb86f7026e 0x1ba41ab8641072e 0x153441a88cf0dba) (w 0x1dd43ca83111372 0x10bc3f488251066 0x19040b284c4813b 0x55437586f903ee)) (q (w 0x10d407e81fd82ee 0x1e1c1cb8259027e 0x26e4467850f0416 0x1b6c3968e310dba) (w 0x1ba425283bb031a 0x13dc230842f0a9a 0x27e209fc1410042 0x9660c6856b184e))) (q (q (w 0x99446d804d03f9 0x28c0c980fd01ee 0x38c41dd813f04b2 0x1a14374872d094a) (w 0x26e42a686db08c2 0x2740a0842f0362 0x8427b81b7036a 0x1e7204ec50f0206)) (q (w 0x42e0858981184e 0x40c0da818d013a 0x9940268a76813b 0x64c07e80f711b6) (w 0x1ba425283bb0146 0x26e42a684610d0a 0x3f601084f7085e 0xd5405980391185))))) (q (q (q (q (w 0x190425684fd01d6 0x1054188801b106a 0x6ac41987750f2a 0x6e02a802109ee) (w 0x1b6c3968e3101f9 0x8427b842f07b6 0x6d404e801b0282 0x6e06d8103036e)) (q (w 0x334019808d0251 0x6ac4e889830f4a 0x1dd461387948067 0x2340a080d8811b) (w 0x13c07f8033011e 0x13dc06d818d0036 0x840da81b1036e 0x42c04e83db0206))) (q (q (w 0x6e0c68103036a 0xce284850b0b4d 0x214a046c2331191 0x19da047c08b0c8e) (w 0x43c3c3409d826e 0x482059c875100a 0x185a06cc40f126a 0x3fc05740db81fe)) (q (w 0x1c9c2c6823c815f 0x326c5138b2b1a92 0x261c23b8a0d0966 0xe9c50640eb996a) (w 0x1a94045831e81fb 0x222c09583091182 0x221c65a84f10966 0x214441980fd01d6)))) (q (q (q (w 0x1a7c41a40eb8036 0x12dc26684cb1266 0x12cc095847c8207 0x6a085c8250206) (w 0x11f44294121996a 0x120401f82d71842 0x484259812b09e2 0x3f400d80eb0216)) (q (w 0x9c46ea40eb8036 0x31442880b306ea 0x1dd40e988f08167 0xdd4087812b1a02) (w 0x1fa4415818d08fa 0x3ac05988250206 0x22c19540fd8036 0x1e6416b83488207))) (q (q (w 0x1de43b087b70a4e 0x42e0c68ca7084a 0x42c4db851110a5 0x31405980fd0206) (w 0x3f2059c01b01d6 0x133c42940eb8206 0x191c3bc830112f2 0x1fb4427810f0e82)) (q (w 0x2cc07e80eb1092 0x2e7c06d87c68167 0xc443b540db8f62 0x27f44828ba881d7) (w 0x10c45cc88fa81fb 0x2ce00d80b30217 0x4861b2841107dd 0x6ac0c68d81079d))))))))) (q (q (q (q (q (q (q (q (w 0x22c2b987328253 0x262c58c83f90722 0x1c4470781110b8e 0x133409480210356) (w 0x6c059818d07a2 0x6340db8654827f 0x6c05980211672 0x13340cb879483fb)) (q (w 0x96613e81ac847b 0x1cfc2e685c502ca 0x5962cd872f09f2 0x15a4045822904c9) (w 0x181c2b9816509fa 0x13e44dc874f0d0a 0x1e3c18485cd0d3e 0x13dc4fc87a90f4a))) (q (q (w 0xf442668129036a 0x2cc010818d0036 0xc7e266819682cb 0x8f418f81650b8d) (w 0xf440da813f03fa 0x2ce00d80b3031a 0x13c14789650ee9 0x6c08580b2827f)) (q (w 0x15cc51a88b48167 0xe444d7855f0256 0x24d41a980d10876 0x1e1c20b84f506ca) (w 0x21d445589ab0542 0x1a144418833100a 0x2a9437980b91372 0x275c27480410a0a)))) (q (q (q (w 0x2cc419801b0db6 0x2e4c2a3802881a3 0xc1411782f082cb 0x4f400b82c5051a) (w 0x11cc3838baf155a 0x18e431f8165018a 0x166c4dc82810c7a 0x220c068881f0a9a)) (q (w 0x141443a88051066 0x2e40ef40178166 0x2e6552804118ae 0xda424283950d9d) (w 0x95434140d1916e 0x13e4352812f060e 0x59607d819c827b 0x21420efc1d704c5))) (q (q (w 0x7f643a88050a42 0x120400082d7007d 0x65c3cc403f8996 0x6340ce837504e6) (w 0x22c0cb8338833b 0x6741778273032a 0x634265803f0c32 0x153431e84f90d4a)) (q (w 0x14a40fe89b90d0a 0x23c177403f8036 0x18f43428529007e 0x13e42a689b90d4a) (w 0x11645eb8e0e807f 0x27f2047c4cb05f6 0xea20cbc12916fa 0x13ec656898b02b2))))) (q (q (q (q (w 0x23940584159899a 0x564179419d87f6 0x6ac04780210362 0x2cc00d808f032e) (w 0x1e8a0acc03f0356 0x13b44eb861913aa 0x22ac53586db002e 0x141405c898b0722)) (q (w 0x56458c85730166 0x16720fec01b0996 0x1d0418086130616 0x22ac0fe848b0996) (w 0x2a9400d80410172 0x7f60ac80b30a0a 0x29ac296839f1281 0xf1a117c73f152a))) (q (q (w 0xd441d084971522 0x8bc00b423d8082 0x104c27d823d09f2 0x7f45be80b913fa) (w 0x5640598505154a 0x1e2200bc18d0036 0x1a1427186470712 0x105455f40b99372)) (q (w 0x7f43a089330172 0x6c0208aa50916 0x5c05981590a0a 0x1e0c2ba8788802f) (w 0x13ec1fc84150b52 0x122c02a84cd036e 0x2a940d5808f032e 0x13e439080410a0a)))) (q (q (q (w 0x56400d80b3002e 0x1563a58000802f 0x176a05cc0011065 0x2e4140846b15e2) (w 0x29ac0628c03061a 0x104c2698a0d009e 0x5c00d84cb007e 0x132c02a88328173)) (q (w 0x2e7a02ac0170036 0x4f40d28c0301a6 0x31402a804f01fe 0xfc28280b91bd2) (w 0x4a02ac0b3002e 0x1d2432b87950c96 0x17cc05780ff0a4e 0x173406289330632))) (q (q (w 0x1d2c41a80d117c2 0x141424c87e91066 0x154059804f0826 0x4e00b803f0036) (w 0xc3415b89210679 0x4bc53f40af9806 0x3141f780db06aa 0x2bc53584810742)) (q (w 0x4c14084131266 0xfc00d8055009e 0x250444540af802e 0xc3415b8617123a) (w 0xa0405785271806 0x5c02a804f0026 0x2be00b804e8027 0x2e602a80170941)))))) (q (q (q (q (q (w 0xc649182c90061 0x2bc07f80b9034a 0x14140098de9018a 0x2cc02a803f002e) (w 0x259413887948027 0x23c0278031027e 0x6340db81b50356 0x13c01084f701fe)) (q (w 0x6ac0478197002e 0x4e00d80b30026 0x6ac0698c250c39 0x6e2818e34802f) (w 0x172c017403f8026 0x1565ae8bc4805f 0x278c07b83bb1835 0x232057c01508c2))) (q (q (w 0x23643c886f0ff2 0x1a0205cc6bb1031 0xaac25040d18b9a 0x4f60d4870c81b7) (w 0xbac2ae8a830d19 0x18d438e873b0892 0x166c3978303060a 0x201443a89950b5e)) (q (w 0x21f444184ff0b46 0x222c0c4859b13ea 0x1b6c4eb875d1066 0x3bc03a413f8026) (w 0x28343d38787018a 0x13ec3f7862f03a2 0x16a42d383f90a66 0x138430985730b1e)))) (q (q (q (w 0xc1c18183050f8a 0x20cc40288750602 0x18f427c87210e82 0x11c09b40758a9a) (w 0x16b40cd868d002a 0x112414282ed05d6 0xc1431a81e90e76 0x1cbc2a6863d0606)) (q (w 0x26542d781598b36 0x166c4fa880510ea 0x1d4441875d09fe 0x20cc445813f110e) (w 0x1e8203ac01310fa 0x1ea209fc7bf0a4e 0x65e4998527068e 0xfe03a803f0b5e))) (q (q (w 0x1ec34d84d314d5 0xd34535407b8a4e 0x1dd403d88250826 0x1ee2a6863d0622) (w 0x1ee03d88f90eb9 0x4c647c83110261 0x26a03dc01300f5 0x1e2c3cc876903a2)) (q (w 0x6943f780ea834b 0xcac0458ca700f2 0x1d74183818d05ae 0x1ee2d7807b00ea) (w 0x4bc26f828500b5 0xb543d485270f8e 0x65c0d382d105ae 0x1ec41a89b90c7e))))) (q (q (q (q (w 0x161201fc075007e 0xb545e685ab048e 0x4c202dc52f05a2 0xfc1bb87e91056) (w 0x1e3c02d87a080f7 0x1fcc16b87a50f3e 0x37f40f040eb8aaa 0x4bc2708000825f)) (q (w 0x1c8407584f90d4a 0xfc03a85af09f2 0x172c34040018026 0x2f3427085730c2a) (w 0x3ae3d287a1131a 0x1ef4188810f0ed5 0xc0416b80eb0f5a 0x1032097c4f90e42))) (q (q (w 0x219418880d30282 0x34c04884608263 0x4c438f80a510d2 0x23c1fc8481018a) (w 0x3ac09781cf0fde 0x18f427c872105ae 0x24618383010a9a 0x1d72033c1d100cd)) (q (w 0x1ec00085af0122 0x6009803f00ea 0x13e4390805b004d 0x2224404887710fe) (w 0x4c03a87410aaa 0x1ee01f80011112 0xde423e83890809 0x16ac36882490aee)))) (q (q (q (w 0xb5431a862f179a 0x26e434284f90e42 0x2214444880910ee 0x20d41828303003e) (w 0x13fc55186d3004e 0x166c4fa887f110a 0x331c03d87411112 0x1d400980011112)) (q (w 0x191c4194001807e 0xfe26a8000803f 0x17f401f852707a5 0x43238001003e) (w 0x1d6086833c807f 0x20b403dc6811061 0xfc00f86470b9a 0x184a000c0010026))) (q (q (w 0x26b41fa401f8dae 0x7e180801e807f 0x2463d083110f01 0xf1a075c3170b5d) (w 0x43620989db0aa2 0x4be03f817702fd 0x4c6286850b0c0d 0x6340c785e91219)) (q (w 0x842a686dd09ee 0x21ac34b885082ff 0x65e01084f710fa 0x1efc0d2cc271a3d) (w 0x69e0c681b10c16 0x21b20e7c0130002 0x1e74434831101a2 0x1a5c0e8c4e51302))))))) (q (q (q (q (q (q (w 0x840da84f7039e 0x4c000818d032e 0x14bc12c853a83c3 0x279442989a10972) (w 0xc442178461109e 0x211c42587ed06fe 0x7842e3820b104a 0x1cfc27b817f032e)) (q (w 0x6342cd872f09f2 0x5fe00980010042 0x12b413385170c81 0x1e5441483111bc6) (w 0x6dc01084f70eea 0x378a0cbc191036a 0x1e74434831101a2 0x65c0a084e51302))) (q (q (w 0x1a140da88b11bb2 0x4009818d1372 0x15ac06989f881a3 0x5c0894141831a) (w 0x12dc0d5828b031a 0x74401084f708c2 0x5fc0688141034e 0x40c681b50026)) (q (w 0x22bc2ff8bcc81a3 0x506168833a8227 0x20d20bfc5270f51 0x65e3ba87950622) (w 0x138427d83f90b55 0x9d20d3c52f0356 0x1cfc39084db0226 0xe444c5411389f2)))) (q (q (q (w 0x222a0c9c1930512 0x7460d589f90e22 0xbec1e881a70221 0x1720f0c1ab0122) (w 0x4443928885131e 0x214c173818b099a 0x7440f0887f0f52 0x6dc27b81ab031a)) (q (w 0x13e439080d1036a 0x4010859b13ea 0x223c258405d8026 0x8427b812b031e) (w 0xa74347831a831f 0x2040aa842b0b7e 0x18f40cf897d08da 0x64c2a686dd16b6))) (q (q (w 0xd6c443818f0d46 0x214418484cd0316 0x21f4419856b13f2 0x6ac0c68875100a) (w 0x1b74068849909ee 0x4c00080210a9a 0x694305408180ba 0x4420c5c18d07a2)) (q (w 0x1ec18481310226 0x13e43a784f70b32 0x4a4010859b13ea 0x40c683d1099a) (w 0x1742e6801301a2 0x213a03dc1cf0102 0x17340e7807b0d02 0x6341e884cd0252))))) (q (q (q (q (w 0x20402e80d10002 0x1e2461387a880bb 0x13e439081d103c2 0x2e64535407b87a2) (w 0x1e0a040c02113f2 0x30944e88775046e 0x17f45c580810b9a 0x840d5850300f6)) (q (w 0x4a402e83d1099a 0x4c0c683d1099a 0x34400081b5036e 0x2fac2ef841c8003) (w 0x1072009c58911da 0x2dbc679405d88f2 0x150c45e826d05c2 0x107423c822480f7))) (q (q (w 0x93a03dc54300f6 0x1d1a040c68504d2 0x2224418881d0612 0xb141a040a5814a) (w 0x21e043816481a3 0x26f46f0824d054d 0xcac41241139c76 0x4c282807a8253)) (q (w 0x196443f40138a86 0x1ff437a880880f7 0x1dd2098c1d903ba 0x11e41ea4165907a) (w 0x21b42e6886a831f 0x253c4c741938b8a 0x19aa0cfc48d092a 0x1f0c444842f097a)))) (q (q (q (w 0x172c1db41a590d2 0x74602f8794839f 0x7860fc852d1761 0x1bfa0d9c1910365) (w 0x60c1b041fd8722 0x3ee07f80fb01ea 0x214141827b01bd 0x166c31c84a70576)) (q (w 0x1c341af80de8307 0x24ac299828304f6 0x20ac10189570576 0x18e4417880d105a) (w 0x1c62105c59b13ea 0x1646df4225832a 0x50c59440598202 0x2eec1f7422f9b7e))) (q (q (w 0x20b4350852d06aa 0x293211bc9a512ae 0x103c06c8589163e 0xa7c24f82f681b3) (w 0x8f64dc863f04fa 0x2c0b183b108a1 0xa046df81928017 0x63e241818e82c7)) (q (w 0x1e720c9c1f70b91 0x1a32124c78b0c76 0x1cbc2e4842919d6 0x9cc38c424d8b36) (w 0x20942978cc284ab 0x966418882d1066 0x9a641486971049 0x5ba136ccd9168d)))))) (q (q (q (q (q (w 0xc9c6b182791486 0xa2e1b98a1484fb 0x20ca14fc27311b9 0xade06281d183a2) (w 0xaa427582af17b9 0x20d441988290b9a 0x13da157c54d0dba 0x1f44bb42d18042)) (q (w 0x1d343ef42e187fe 0x448787db0fc2 0x1f8a00dc01b0556 0x243c00d82e789d6) (w 0xb24013401b8556 0x6e000801a804f 0x139a176c5030225 0x13ec52d816b11f6))) (q (q (w 0x6ec048416b8826 0x18dc12c42ef837a 0x166c4fa8281056e 0xb440108203056a) (w 0xb244dc86950d76 0xfa430842598036 0xcec3df830109c2 0x1a94164825905de)) (q (w 0x96617686bb09f2 0x31340b185130ead 0x166c34a872f04d2 0x96401341639372) (w 0x57c0b58162804f 0x6c62687950a4e 0xb2401382590356 0x26e434a80990406)))) (q (q (q (w 0x14a00dc6bb05a2 0x6c416887f0612 0xb6a00dc2590592 0x2c62013c3670c6e) (w 0x13841fc85a90ae6 0xaac0138287118e 0x1a9444380010fc2 0x9e00d84f90e42)) (q (w 0x9fc0bb8101126d 0xcec11882d11322 0xc2468582630c8e 0x1a1434a80271116) (w 0xaac27c89b90d4a 0x6c43a88051066 0x21443118118804f 0x1a2c1e2852702be))) (q (q (w 0x6ac168805304fe 0xbb444583090c8e 0x342c4dc86950c7e 0x43f088330556) (w 0x9c00d8875100a 0x140c53d8b608037 0x26604281ae804f 0x9fc0ec8101035d)) (q (w 0x46610186690576 0xaac19a416385d6 0x19a402284c282d7 0x9663f4882d0e32) (w 0xc1408c87f91aed 0x1a6414d82590502 0x13e4352874101a2 0x1cbc4dc86950d0a))))) (q (q (q (q (w 0x141c2e241198b36 0x2ec04e42db8a1a 0x540ec82430472 0x313415a82b9008a) (w 0x27610187190cd2 0x313418181fb1aed 0x20b43fc8281060a 0xcea176c33b013a)) (q (w 0x29ec50a42ef813a 0xc2e2c78a1485ef 0xd6c1f183910ace 0x1cc168882d104a) (w 0x1ce0d58bed07f2 0x285430e8ac105c5 0xb0c12c431b8926 0x20c41bb874101a2))) (q (q (w 0x1a1427c86a51056 0x4644b842599372 0x1cbc16d85eb0556 0x124c3d2431f8b36) (w 0xc7c21c8c4d058e 0x155415582590502 0x6c4dc86950bfa 0x15343668072863f)) (q (w 0x1ce18f85030036 0x9fc15d801502ed 0x35dc31782030e32 0x7ac17881d90456) (w 0xbb419b82c50586 0xbb614082db05a2 0x17ac2aa831f00e6 0x1a1427c86a50bfa)))) (q (q (q (w 0x1cbc4dc863f0d2a 0x15a039c01b0b36 0xb61d5802d15c6 0x374c03f80850519) (w 0x34418287e31012 0x13e435288c10c8e 0x1f7a146c9b9119e 0x1f8a052c28d014a)) (q (w 0xf243d4428d8c8e 0xaac3238ab70232 0xb6c27c86a50bd6 0xc7e140859b0e5e) (w 0x1a1427c86a505d9 0x1cbc4dc863f0d2a 0x3e403643398b36 0x64a19dc2d101ca))) (q (q (w 0x18bc0bb86f90866 0x6dc0b241938c6a 0x47a0b2c7cf085a 0x47e16887e31bc6) (w 0x106c00bcd55002d 0xcf60b2811f0612 0x29ba1a0c0211979 0xd1e41e8d6f193e)) (q (w 0x9fc08081eb02ed 0x22fc1a4c9910576 0x200421c81e30612 0xaac18f847f1112) (w 0x1a5434284f90d4a 0xa0416d89b90c7e 0x15542cd872f04b2 0xd212cc01b00e6)))))))) (q (q (q (q (q (q (w 0x24341e280f90272 0x1964029874703b2 0xa04176833d0612 0x15541a0885702ca) (w 0x13e435280730bd6 0x26e431f86950d0a 0x166c397854d0dba 0x96416880210036)) (q (w 0x1ce2498794806b 0x20b41778139858e 0x1a5434284f90d4a 0x124c3d0434d9372) (w 0x13bc15d82c70406 0x1d1c0ec812b0676 0xb6c19c83090cb2 0x96401a834d0502))) (q (q (w 0x26e42cd86950e5e 0xd600d85eb0aaa 0x512012c4930049 0x9fc08081770462) (w 0xb1c3d4848703c6 0x80c62682bb1322 0xaac404887f10da 0xb6c4dc86950d0a)) (q (w 0x5162cd872f0502 0x19a414d82c502c5 0x1a5434285af0eba 0x204c3ca41639372) (w 0x1dd434a85d3061a 0x1f3c101810f1372 0x8c63f4882b105a 0x8c412cc6470289)))) (q (q (q (w 0xdf400d803500aa 0x8414542318a06 0xce61c987b2861b 0x12c124434d906a) (w 0x15343a7863f0dd2 0x51424984f91372 0xdf41188d89069a 0xd4186850300aa)) (q (w 0x20c4c8404b8036 0x80c1448c4d04fe 0x191c429880910fe 0x1a54342828105b6) (w 0x1562cd872f1372 0x20e4168d071049 0xc6413889010f29 0x2d6c45982dd0eea))) (q (q (w 0x26e446780ff010e 0x12643f4854d0dba 0x8c64998900810f 0x1f3c0e481c50f2a) (w 0x21e41a8279010e 0x7240e282310f51 0x21c34b88288393 0x209423f81e306b6)) (q (w 0xd408982ab105a 0x21e00d804b0a06 0xe440b5800b1739 0xaac23f81e300aa) (w 0x21c28180350226 0x21c12c801b0096 0xd400d85030226 0x156134882c8017))))) (q (q (q (q (w 0x383419d82030575 0x215c4dc86950836 0xa04010859b0e5e 0x76419387470256) (w 0xa040a283090cb2 0x12c281856f00aa 0x2c0d5827905a2 0x15a005c01b006a)) (q (w 0x162c06b401b81fa 0x7b2025c527006b 0x7a413081370086 0xc0c62682cb01ce) (w 0x1a5408080f9060a 0x26e427782d100a6 0x1f243ec86990502 0x1f8444d87df0f9e))) (q (q (w 0x1aec41940558556 0xb0c1828418810f 0x191c3a0859b058a 0x201443a88870d32) (w 0x155404382810d76 0x39a07ec00b0a1e 0x1b409581ed04c2 0x3e462682db03ae)) (q (w 0x13bc34a872f01ca 0xa0416889b90b36 0x24cc12882ae80db 0x15415b80530fe6) (w 0x840d5800b0166 0x39e16480fd05a2 0x39a0a2c6af0a01 0x2cc02a82c900da)))) (q (q (q (w 0x1722073c0fd0016 0x8040fb81370866 0x7a431782bb0cf2 0x7ac095822b0676) (w 0x18fc39786a305e2 0xcdc16282c30d2a 0xa0403689b90b36 0x39c419880510ea)) (q (w 0x155402a80fd05a2 0x15600580b30a1e 0x1aec32381891115 0x3a2073c055010e) (w 0xb2c6bc40e98202 0x19340a38173050e 0x8ac0748105026e 0x1a8c17881eb03b2))) (q (q (w 0x10cc2e58c910602 0xb6c2e481270b8a 0x166c34a863f0e5e 0xb4428785551372) (w 0x3f608984fd0502 0x20d2089c22b0325 0x1ba441487b3026a 0x57c29387f30e9e)) (q (w 0x15415b84f90a9a 0x1f3c41982d10042 0x4d6073800b0166 0x15400580b301f9) (w 0x1f8a07ec13501ce 0x51e4dc806d028a 0x88c0af852700c9 0x51c345890f0592)))))) (q (w 0x26e434a80e901fa 0x15400580b30556 0x4d414080e705a2 0x196246878c80ab) (w 0x1cbc2e284650cf9 0xb38b36 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,143617366974359995321851920390),(2,70730683825116388485349511),(4,98967590600839),(5,129208052826167),(6,98967590600871),(7,131956093378672),(8,657604719695413264),(9,9335174030110903353489),(11,1121510117273215009),(13,8671010166567828275334),(15,111230510447905627165220925),(16,1761313),(17,119861197004935),(18,1121498572266094625),(19,9335174026812301435087),(20,8523413693780991590568),(21,1044962122311057576),(22,9298240006267967594703),(23,9039895508436184916010),(24,623996742056138865518175526967),(25,24696987749),(26,711654513299431454),(27,1080984319642722416),(29,16107331696),(30,128103306305670),(31,1085484072321990798),(32,14698537099),(36,58830448975883),(37,1085454381882810398),(39,1490998),(40,17594266632206),(41,491576),(42,136355213951031),(43,8670960626971927199878),(44,503635517382964187017044257030771962953738),(45,61147003124512628533347503399548428322),(46,1121528812796518545),(47,66526292402201),(48,9335043406478376927403),(49,139104395567159),(50,1121508468004732952),(51,9335133493863080239249),(52,61964384938171274156474513),(53,10268844173),(54,716104780103475233),(55,139103053217825),(57,136901680381976),(58,4612208495361817772064),(61,9298194897142962077738),(64,1950113616380551182),(65,886434588963856399786253434935),(67,1116994966062030880),(68,1080992560946405475),(70,6125867125758188055376654693204012),(71,139103926182048),(72,1139537156407230480),(73,26297162157928485549760538),(74,136903090692231),(76,50180385232885341673543176344058347535),(77,139104395845792),(78,93702893330992471053107255),(80,8671010166567827783815),(81,6107619350),(82,41875550185327805291736016402724085792),(84,9150287688078612226075),(85,16980353057),(87,470968409935437682643994448301546373570575),(88,2535600816102105216254875384741922),(89,8043618149446307209271),(91,247603725516224686323537100806),(92,1035927977974349856),(98,14362820694),(100,3691249689),(101,827016490425814930981164548110),(102,7637672708778065272974),(104,175925551767584),(105,13892821145),(106,1116976278861160472),(107,86871888756769),(108,1139543212648259791),(109,1135043458021933111),(111,32342455257716895141478406),(113,1288047087694594065),(116,1396163716932059143),(117,8388976672),(120,114363102134414),(125,193140409412957761349448032266),(129,43434668982303),(130,1787947744971800582),(131,1116978477884383260),(132,27506272381920262427426833),(133,129208120205519),(134,76171477306278366437564558),(135,450378656582459409),(136,131951999451169),(137,33798407441624474924892645851312157443293867753478),(138,50033617985567),(139,1121483178768482438),(140,38219077714048012243487651422303346720),(142,21476384800),(143,623987673119901088173938630689),(144,1040445326933696657),(145,508966138433789994),(147,13651612981694099316791),(148,7600896270782127398926),(151,2535600812170365878114905330147334),(152,138554169499683),(153,11142887389289694806030),(155,1823976541990764550),(156,1121498565689417783),(158,31133529438102815856803850),(159,1085493960878817304),(160,175929981108277),(161,14942272559708702466054),(162,238052656504888),(163,9297424756317645709342),(164,265742617403465750),(165,56826413423925238221193362),(166,129207784546474),(167,1139513520800637081),(170,1841990940500246534),(172,168799994583187696835446522879174825476127),(174,1787984033285242952),(176,56628540162062),(177,3800479686979620364320),(178,1121498572400312353),(179,391843406298734606),(180,9150296712872334942238),(181,12483543095),(182,9298240006267967348906),(183,121509457936414),(184,1139547611097522381),(186,76171477040524195503800350),(187,1751918947952836614),(188,76171514199765411257778348),(189,777501306705948881646967545906),(190,3579439764158967585178246059538173872339894287),(191,1135039607785619480),(193,2170465432222902431273703849582614),(195,13651113085981738590247),(197,1035948317663830047),(199,1121523315238363278),(203,837737704304345104),(204,1288047087694594070),(205,1288047087694594062),(206,61147023406922232258791382398603296802),(207,75264524660127664608821401),(208,8855491084563197567006),(209,14942272545964605792262),(210,623994323392491575557365391410),(211,111230510164178850640879649),(212,31133529438102815655477258),(214,7626495532557135621407211329585186),(215,6125535306748698934758688518455302),(217,11142108172535646642203),(220,86871082917903),(223,837748699420696601),(225,1823976542863245327),(227,14351814606019314769930),(228,76169189549684017462698016),(229,86445796998760756637524026),(231,16442343474),(232,9150422813659351171127),(234,86446239720617418101612566),(239,20267221027),(240,127000640020519),(241,14362787926),(242,50033618108438),(243,111234457600773039487164461),(244,14905419600110310195234),(245,1414163272303001611),(246,32439284351002),(247,99515601338502),(251,194620672491619),(254,111607611711530),(255,13208413748962376736809),(259,6125540270295956658545212006924322),(261,579425458483194322510716289046),(262,1040455772025569414),(265,7302553858654636807934968194465862),(267,76171514199766513923932342),(270,1085496717980836020),(271,72543223797119520225738892),(272,76473708761182573554163898),(274,463901000269520919),(275,7584153680),(279,61478944993037620485479035282076688390),(283,487326225001291244468896443627861640167479),(284,10994736881380184383498),(286,3948013100575580659754),(287,70729835063185730297741448),(293,126458200121478),(294,8080367517457847828522),(295,15975330746489054158862),(298,927828394321436727),(299,6693457639999320171120349900070922),(301,4125806661722728191423704295343737118507991074),(310,132505580863645),(313,113260302041103),(314,309521583996802982460778831906),(316,136905372688544),(318,9298280541958719127582),(319,11437373171306787553299),(324,463918595677175822),(325,1121528814138736847),(326,1134993971475644446),(327,9150404802563201769505),(328,102266662445202),(334,15053052125886106181711),(335,91282533384974787184558110),(336,15975330746489054158865),(337,1441218405239021600),(338,139102986346675),(339,1139543212648005808),(340,63777782030386),(347,9150548933144977293367),(358,3357699275819103510550),(359,1548320),(360,704545),(361,563012083009773610),(364,1121521114201645228),(365,24831107122),(367,63145794518837056316774199828863746082),(368,12322934006825852985361),(369,86871888822305),(370,1121514515318685720),(371,1134993975636590622),(374,33800793909955061446555442012062886084564572626977),(375,96725503910641402393329719),(377,1135043461646614556),(378,355814609279770649),(379,1139547610694828239),(381,139104395944096),(389,139104932962539),(391,8523143421719732674574),(392,16979796113),(394,1396146123604934675),(397,16711401505),(399,5111783783779882391813240555757600),(400,10994750418568285085706),(402,515045625559591130262144147590),(403,136905372205213),(405,32437740757006),(406,96723363439837994205577246),(412,837755300986961952),(413,8782677069860999714217159731453975),(414,623997043475815432740699299873),(415,21475328032),(416,136904970035233),(417,1040449725315358862),(418,1548344),(419,616566683784283896070628704413),(420,3501638996484675094176444622403042786213675042),(421,202324166189164),(428,936862531476611143),(432,12027664488512367419398),(433,792357796619918102712984354848),(435,9150666050928169631776),(437,1085485721588998279),(439,1117024656499859488),(440,47834259308566),(441,9187564045424532250829),(442,43432857034774),(443,1080966169043075104),(446,1058470171944542394),(447,1085480765128712223),(448,121509995208846),(450,1121528813870252208),(453,56628540071953),(454,9150666024536668110878),(455,138554573168781),(457,8388870173),(461,12175256455500821782538),(462,2028377149487147582856308617043978),(466,4126125166683064166212123992908129399002726434),(470,450378656582459406),(474,1035927979517337616),(475,7785300018),(476,4126125166683064166212123992908128298752819232),(483,132505044336782),(484,136901412724822),(485,166035853238331),(486,1035941176207867946),(487,1085454381278830623),(488,120407127719969),(491,711652309847171095),(492,1044962122311057585),(495,626472924402985975673557475504),(498,1504246261309063182),(499,1504246261309030414),(501,515045622238861879591110434838),(502,954876934013198478),(510,1117024661197946912),(512,1540278906819895327),(513,129207314784410),(515,8389599287),(517,9187518998432672465041),(525,8043492070644423024695),(527,8670956116774760177821),(528,14228791441),(531,623987673119892043589476409366),(536,129208120172751),(539,265742616799428630),(540,1080990366620844071),(542,409845160357314579),(543,30239187271703),(545,981902930159517831),(546,58830784421895),(547,1540367973972926486),(548,112443752373287389384572978),(549,886458763679773548575596142614),(550,4169432578455012253710),(552,986405979695562898),(553,69520835506141546326319119),(558,15533275522623636693014),(559,50180425894266592825299672786744459298),(563,188022327492630),(564,5801279234161443803774831741747232),(566,1540278906820018198),(567,1121528813870309583),(568,1139543212648104124),(570,8892389116448727556303),(573,623994626251401542333050617880),(574,43432857034778),(578,14430077081),(581,1080984316354281584),(582,16711778457),(584,8523328107241766830103),(589,8486322015906839617623),(590,1396182408629755942),(593,1080966175754780784),(595,17594266599438),(596,8486484158691322675287),(597,9335137998015349579983),(599,1117024661197520928),(602,76473708761182573554008221),(608,792358098851404558508993257504),(611,9150666037732418633760),(612,1139531115805499549),(620,626472924366164547869290889416),(621,66528037429321),(625,837748699420688415),(626,1085487363003785247),(629,8389599288),(631,30790016974870),(633,544983387359035417),(636,413),(641,1884387),(642,1917155),(648,8892267460978094333984),(654,226507515756569),(656,450403395728310303),(659,16174522521),(660,927843781712281631),(666,1693419988130259017),(667,139102113734801),(668,100060859990047),(669,563016481458978920),(670,122414291183437625738649622),(671,11807033213143613030432),(672,891425031574052344718489354278),(677,1121523315976364201),(678,428),(690,9335137998015349203089),(704,1085496717980688557),(709,86871687438366),(712,1139539913509404845),(714,9335137989766931775669),(717,420),(722,2751725593),(723,202317723697256),(724,202317723697232),(726,17594266632214),(727,491552),(731,3959685149),(744,563013732679770189),(745,132505043935377),(748,409868250168680467),(750,224307486441571),(760,1693419988130267192),(761,206716307144760),(762,424),(771,1711436585663037500),(772,1711436585662906428),(773,1035907085977788447),(781,11807051216545395441694),(782,86871620321313),(784,9150666053128802877545),(791,14315123789751604543522),(794,15089887040847405711394),(796,3449143),(798,3514655),(799,3547451),(801,1080977169931173903),(803,8389091360),(804,58827899101234),(809,3383583),(812,68723436568618),(817,10662668463157113323554),(818,3350817),(819,14794739135668052885538),(820,166033168457770),(822,58830784872486),(825,3186987),(829,32988167667726),(830,7785431122),(832,66528239034471),(834,3547439),(835,3186995),(837,136349642858551),(838,58830449360938),(839,563013732679901244),(842,3547447),(844,7583760416),(847,68727597662268),(848,1612345298024710199),(854,810742502202261534),(855,3547457),(857,2028471242300489109506482273075206),(861,8120623136),(868,9335174029561348718773),(869,3481935),(870,3514703),(873,13208413754460539248678),(874,1139547061005811892),(877,416),(878,3514711),(881,3416411),(884,3514715),(887,1080944184179867760),(894,1053928081825472543),(895,58830784905258),(896,3481959),(899,10551929453568162258970),(902,344102),(905,3481963),(906,9150404802557564420126),(907,72846488431799449416040480),(908,6912663566),(909,15089999657227509891106),(914,108203325476540737525571663),(918,3416435),(919,3449203),(920,1139543212111134889),(926,12618554831202262114374),(928,7583793184),(930,481941790816591927),(931,32989308706842),(933,1116994974383554617),(934,66528037625912),(936,62129386938385),(937,136351656902688),(942,458784),(947,98968060395688),(957,1058466322848489614),(968,111230030553349177599451166),(983,66528037625936),(986,111230473644551597720403998),(988,50031738830877),(997,1657386792527716369),(1011,819754099772031030),(1013,837749804301860922),(1015,139102180843673),(1021,136903896252623),(1025,9335174025161289031864),(1029,9335174026809415475353),(1043,1121528813803233487),(1053,539769060099315557196938428422),(1054,16711393425),(1055,15975961310915394265102),(1066,4464634533428104454169),(1067,203424282624101),(1071,12322933991431280402446),(1072,7464223873909382567510261274869794),(1094,110024055992072573796311072),(1096,113813011112078),(1097,166029074620433),(1098,11807033228536776048672),(1101,819742001720664094),(1102,1121528813870055600),(1103,770202407363797126),(1104,1058459725644046478),(1105,113813212414094),(1109,1139531116610969805),(1111,1693419988130340967),(1114,58827899101210),(1116,166030081343529),(1118,1121528813870252205),(1120,175929444237344),(1123,139102180860061),(1125,116562259992721),(1127,3547423),(1128,931007081019862663705383075870),(1130,114363101986887),(1131,206716575621176),(1133,166033436925966),(1135,113812742217870),(1136,139100838690973),(1137,68726657867831),(1138,1657391190910009385),(1141,1067469673812541582),(1143,1040449725315334286),(1144,120960977207450),(1145,1139539912234213546),(1146,940945655644524570919362330681),(1147,1693422187489067064),(1153,1121528813870244013),(1156,139102113759385),(1157,16980353224),(1159,1116992773749678110),(1160,3481903),(1163,1558295504688332826),(1164,1139543207480066078),(1165,1139539913509134509),(1167,1117021358502240355),(1169,1117024661197946937),(1171,59380809392170),(1175,1080977170870697999),(1176,1053941280395296874),(1177,138550948626493),(1178,139103053766856),(1180,3416445),(1188,109416420787265219343114270),(1190,8486322015906839584791),(1191,132506722214088),(1193,1116979579207491614),(1194,1035947767908458579),(1195,108207494967665988297621562),(1196,1035930179346415677),(1197,120906233110589793607516210),(1198,120409073909917),(1199,563016481458970684),(1201,1053929181136314398),(1204,3481969),(1205,136899802136609),(1206,1139539913106604205),(1210,58827831959578),(1212,927827290380279867),(1215,1035947773277192231),(1216,981871589849776161),(1224,960732748074450556284108587042),(1226,1612345298024603689),(1227,1135043456143368222),(1230,1117021357562339383),(1233,767614100285683726121861111835),(1234,1053968769124950074),(1235,1053968768856514614),(1238,132505379938511),(1240,129207784136843),(1242,1360145918250672183),(1243,1139547061341741275),(1244,432),(1246,1139543212648317098),(1254,13208413754460539248695),(1257,139104060407989),(1259,3416427),(1262,1085497268072161425),(1264,1612416773058781282),(1265,12765556774406822780959),(1270,1135033560404377661),(1272,1080950781652107279),(1273,1657393389933256784),(1274,3449191),(1276,1116979579208007713),(1278,14832853192),(1286,1761484),(1290,2040012),(1294,14228791503),(1295,28521611278),(1304,14765596832),(1314,98967590625448),(1317,1139539913039519931),(1319,139104597270716),(1322,819734300642762767),(1327,927840490828922958),(1329,1441220603993653277),(1330,9298244509318241820880),(1331,13356005721448725102666),(1333,1671321),(1337,1040449725517127830),(1340,1139539913509396685),(1341,1139539913509298381),(1343,3210048751038095417370),(1361,13208413754460270772294),(1364,8671005660219488985293),(1369,1121528814205984976),(1371,1441214006856777753),(1373,11143175551487534530598),(1392,1139544860908806301),(1394,9298240006267967471818),(1406,76473745650166570851860680),(1407,120960977616923),(1411,1035941176207327271),(1421,14020088512500718198876),(1427,1378133375638200343),(1437,132505916833952),(1439,1441220608355950633),(1452,16980582641),(1453,1540278906014392339),(1454,1085496717980852429),(1456,16711868620),(1457,1121523315976560841),(1461,175930249535520),(1463,1139547610493149365),(1464,1139547609687875765),(1465,1612416766616059942),(1466,97318256050320),(1467,129758144544970),(1468,129758144053347),(1470,1135039612953878729),(1476,15237947467412210933847),(1480,166031557738513),(1481,1044962122311327951),(1484,120410886234317),(1485,8707921672962383143112),(1487,1116992773615460380),(1495,10551929453568162258958),(1500,114363102478351),(1501,9298244509318241714379),(1503,1058460275534569670),(1506,139104396075212),(1510,1657391190910009447),(1511,1139531665762771132),(1516,76473708756678421285077164),(1518,188022595969046),(1524,1139543211507310793),(1525,139104597410001),(1526,139104932724896),(1537,136351656902713),(1542,1116992771535577142),(1547,129206643695786),(1555,10537345169),(1559,10551947455322220896270),(1563,20268245006),(1570,8892141388778314014750),(1579,1040455773166624934),(1582,8523413693780991590534),(1583,1058470171944542378),(1587,936862535235256395),(1588,11031603344631304355874),(1590,29922832695026112912244742),(1592,1121528814205984944),(1594,127008760782983),(1595,15638102220),(1598,113808983597131),(1600,1121528813870399654),(1605,1139547610761617589),(1608,1139544862318485692),(1609,936862535503691847),(1614,1058466322915647630),(1619,132505178193935),(1621,1139539913106628796),(1623,927841589400092687),(1632,1058466322848104590),(1635,9298276032309361516649),(1636,1062978719843827884),(1638,9298240006267967209642),(1640,1116991675178483832),(1654,8486430102296889712670),(1657,9187564043226314096808),(1661,711654509138894875),(1666,1035926881885814886),(1669,1117019163639873575),(1670,1121528813870096557),(1672,11437373169657520111647),(1676,11807051242930184871992),(1678,5132066196407619980652129329676442),(1679,1035914785915191329),(1682,8744693534779314937998),(1685,3948013091777675517969),(1709,487304290122605574901487157182466651111458),(1711,1121528812259319953),(1713,136905372696736),(1714,175929981067296),(1719,136903157612701),(1720,136905372819687),(1722,9335174032310597722319),(1723,503638508511075218679651362702857299361826),(1729,132505916399761),(1730,132505916383377),(1731,136903090479249),(1732,136903090495645),(1743,1116992772810154000),(1749,8043744286519219970071),(1751,1139531116342124698),(1755,8855491110951476633678),(1757,1139540462795194525),(1758,1080962878159519856),(1759,13651032017342168522807),(1760,1855551774074306620),(1761,936862535504150543),(1763,130304208887976),(1766,1612347497450889271),(1769,708177872841491411418101317646),(1774,9298240005716868702286),(1777,9298140900131283918875),(1780,9150666051479267893455),(1781,1135035761441079339),(1787,1040455771018895529),(1790,175929444204576),(1808,981871590654828571),(1812,131953677172766),(1816,24830951459),(1823,1085481322938507406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242a073ca791429 0x163c66440fd8a92 0x3f40154135942a 0xae09a81f10b22) (w 0xca207ec30b13a5 0x100c655816b02a2 0x15426580fd142a 0x25b41d38a1482a3)) (q (w 0x54602a84cb02a2 0x1520afca1500a9 0x2cc0f1418988fe 0x18342e5815109fa) (w 0xac0af84dd0b1e 0x624155800b00aa 0x2ce5b081e28057 0x166c39782db0149))) (q (q (w 0x296140802b0556 0x1d0406882c304b5 0x202444481518d32 0x44a0afc28105b6) (w 0xb1417881eb03b2 0xb6c0a383370586 0x1a5431f872f01d2 0xa0416889b90b36)) (q (w 0x2aec30081868227 0x1a14397867310c2 0x26e42cd862f0e42 0x1d0416182c509f2) (w 0x20ac41888350d32 0x2c28785550fd2 0x61e01580550bd6 0x1520c4c47f0ff5)))) (q (q (q (w 0x4243ca41398272 0x109c41e80d30eea 0x20a401580ff0272 0x15423f81e30312) (w 0x36243e741098556 0x20c43a081091266 0x292084c0550056 0x29608480550312)) (q (w 0x362449987410349 0xac0848281014a 0x1540c4847f03c6 0x362401240a58556) (w 0x634089410982ca 0x15540528109067a 0x1540c4802b0a1e 0x1540058d710016))) (q (q (w 0x99c0f083e6814b 0x1c6c2ee81868273 0x1a940688741062e 0x20ac418883509f2) (w 0x2c28785550fd2 0x191c0af41878056 0x13e42cd86a50e5e 0x17ac2878555030e)) (q (w 0x35c402a802b0016 0x26020afc0550016 0x106c1a38127107a 0x196439783090452) (w 0xa040d5859b023e 0xb4402a81650682 0x29601580a502be 0x9441e81bf00e5))))) (q (q (q (q (w 0x1554052818d0226 0x154015800b0a1e 0x2c02a8d7102be 0xae1a784d88017) (w 0x265a02ac08910f5 0x2dac3f140738002 0x1a94151817a8113 0x2c4dc863f09f2)) (q (w 0x24240e840a58502 0x42616881ab0212 0x1bf40db883d0f05 0xa0c4ad41138fba) (w 0x111408fc0df0cce 0xb0c13382630486 0x80c29785331182 0x255c417883106ee))) (q (q (w 0x1fa4415882d134a 0x1a1427c86a50556 0x166c39789f51372 0x4641e441278016) (w 0xb6c15588810f46 0x166c093872f0502 0x2adc44185eb0016 0x13e435288810d76)) (q (w 0x36ec4bf41198016 0x7a410085730286 0x1a64068826310c2 0x26d443d80b912b2) (w 0x77c1808303060a 0x46411989750c92 0xaac093828105b6 0x1a1427c87210d4a)))) (q (q (q (w 0x17f42cd872f1372 0x172414c867c8173 0x3e4131846301be 0x80c35085330202) (w 0x255c41788310416 0xaac415882d134a 0x1cbc4fa89b90d0a 0xbba080c00b0b36)) (q (w 0x1a9443c82ed0592 0x18fc34a868509f2 0x2c2cd872f1372 0x2e416881010bfa) (w 0x4ac19d894c8233 0x25d44da814903be 0xa0416d81190466 0xaac05c82d10202))) (q (q (w 0x166c39789b90d0a 0x1c41f888248173 0xd541c883e107f2 0x1a8453389f304ce) (w 0x20bc41888350406 0x13e4390882d134a 0x166c4fa89b90d0a 0x2e400586db13ae)) (q (w 0x220418f83628203 0x2c27c86a50556 0x1ea08cc1010172 0x1ee1408233136a) (w 0xc24101834905a1 0x221443c8119028a 0xa0416d807b0ffa 0x18fc39780b90202)))))) (q (q (q (q (q (w 0x26e42cd86850d2a 0x24d457e40b98016 0x156402c41019156 0x10dc48b804d01f2) (w 0x36fc2a686e903da 0x1cbc168842f1c62 0x7640ef404d8b36 0x37f4249874a80b3)) (q (w 0x46627c86a51062 0x49e2ba831710c1 0x20c455b81190f29 0x46627c86a50556) (w 0x293a0a1c9351a39 0x2202017c4cb005e 0xb6c27c86a502a2 0x1642cd872f0502))) (q (q (w 0x183a0a8c9b90d0a 0x15cc0bb80c1039e 0x18bc43082010086 0x3446fe826311b6) (w 0xb6c27c87210d4a 0x1a1402c859b0e5e 0xc044ba82331372 0xa0432483050606)) (q (w 0x22541b7815f8d76 0x59627c86a50556 0x21a41fc86430195 0xbc4638d8900ce) (w 0x57c18083070f86 0x17ac0a882330c92 0x2e428785fd02ca 0x5ac005854d0d9a)))) (q (q (q (w 0x2212017c1190502 0x124c3d440678c8e 0x22246fe8ab70062 0xbc03382330cb2) (w 0x1a9415581190502 0x1102017c00b09f2 0x36bc0c2845501ba 0x111c15b40cb89ae)) (q (w 0x1dd40cb831101e6 0x424414882505c2 0xaac4178831011e 0x6ac2a686dd0d9a) (w 0x17f401782d10042 0x7ec05b40dd8016 0x98c181830501f2 0x132021c0430292))) (q (q (w 0x166c3978867045e 0x10c46d404d85a2 0x13411989750c92 0xb6c0d58685011e) (w 0xa04074859b0e5e 0xb4400589b90d2a 0x2e4287805901ba 0x10e01789b90d0a)) (q (w 0x960d58d6f0049 0x2c6c47283bf0161 0xfe401288330e96 0x20c441a89f30aea) (w 0x1c84155882b105e 0x10c01784f90e9e 0x2c4dc868500b2 0xb1c24987a2804b))))) (q (q (q (q (w 0x1a941558d190062 0x94021800b09f2 0x6cc19d87e28063 0x192447181490256) (w 0xbc018823312ea 0x26e434280590086 0x1cbc012828105b6 0x1c8443040258b36)) (q (w 0x1d0427c82c3062e 0xf92017c6bb0d32 0x1f2c03e83ff0aae 0x13846c240319722) (w 0x1ee45c8876d0f56 0xbec04d87d70fa6 0x1a943428d650356 0x1f7411984f91372))) (q (q (w 0x400587cf0fc2 0xcdc3244043804a 0x612026c06d0502 0x13840e28b3b08b6) (w 0xc04183812b0f8a 0x9402180a512ea 0x2c35d88831066 0x360c0df879480fb)) (q (w 0x65a047c4e10a4e 0x23c3d981bb037a 0x1b6036808f8bfa 0xb24012804300fa) (w 0x2e402688828173 0x2c021807d011e 0x8b43344043804a 0x168c4d283b8809b)))) (q (q (q (w 0x1fa42f585fd004a 0x166c39789f51056 0x10c4dc8685009a 0x1f6005882f105a) (w 0x33cc1ec82191139 0x141405cc5430a4a 0x121c0b181e281bb 0x1a1415589b50f46)) (q (w 0x1cbc14082db1372 0x372079c2c70b36 0x94021800b0556 0x4fc183864881bb) (w 0x1d7416380f310f2 0x94005807d0502 0x5c450a407d8086 0x1f6021802500fa))) (q (q (w 0x94021806d0635 0x984099406d80fa 0x4ac0ec833b0576 0x1b419b874705e2) (w 0x1cbc42b808f0502 0x166c34286950c7e 0x8400582ab1372 0x9417d80430636)) (q (w 0x10e06e807d0356 0xd8c03d806d81b6 0x1a1427c86a50556 0x1f600580431372) (w 0xb0c047c2c51ab5 0x20b4101804d0eba 0x1fa4415882f134a 0x26e434280250b46))))))) (q (q (q (q (q (q (w 0x36e005859b13ea 0x221443c80f30289 0x1f42f580db00f6 0x2c02189b90d0a) (w 0x9b427981e280fb 0x24cc44581c902fe 0x9415580a50612 0x8da052c2810086)) (q (w 0xaac4d280830826 0x10c2cd89f5004a 0x20e03e82d10016 0x26440f5827f02ed) (w 0x21e40a283090406 0x3a403d87fd110a 0xb44041828105b6 0x1a5431f872f00fa))) (q (q (w 0x10c4dc859b0d0a 0x2dcc5dd407b8016 0x26b401f83f306aa 0xaac0008174807f) (w 0x1f600087cf0086 0x1f603e80a5010d 0x4164814700d9 0x220a036c07d0086)) (q (w 0x1b4419888b11c6 0x85a036c00b0086 0x1ec02180250a0a 0x2e005806d0556) (w 0xd440154025809e 0x69c03988ae8057 0xeac3eb891719f6 0x1c843f082d10722)))) (q (q (q (w 0x43ed84f90e7e 0x3c2021c54d0dd2 0x5bc27d406d8826 0x1c8402d407b96fa) (w 0x13e4257869900b7 0x1a6427c805a80fb 0x1f643ed86470e82 0x1f7c3f087cf0f92)) (q (w 0x942aa83330002 0x20e199802480b7 0x43e7804316ed 0x1f843ed8bcd0ae6) (w 0x13e439080010fbe 0x1eaa021c08300b6 0x16dc4a983f90fde 0x1f6c34c828d0f5e))) (q (q (w 0x43ef87e10f9e 0x21e1fc835880b7 0x296012833300b5 0x1ed40d3890905c5) (w 0x1f7c3f087db0a5e 0xccc27c87210356 0x40218025014a 0x149c28e878c8087)) (q (w 0x29627c80010fc2 0x2943d58307067d 0x427c86a50f9e 0x941998043014b) (w 0x3760b487e281b7 0x104c04d8aa914d6 0x6ac02180010f9e 0x3a604180db0042))))) (q (q (q (q (w 0x1f3c3ee83cb00d9 0x1a140d580430002 0xccc06d80e91372 0x2232021c00b009e) (w 0x17b42d382270782 0x1be438e81f70b8a 0x1cbc103863505d6 0xb5435287210d0a)) (q (w 0x26e42cd8303060a 0x36e3a0869909f2 0x1f8a074c2210085 0x1f7c20980e90a22) (w 0x1f243ec855501b6 0x10c28787e10f9e 0x117a079c0010016 0x1d0434c86850606))) (q (q (w 0x143c3ef81099372 0x1f7411987d90f92 0x2c02180f3014a 0xb8a052c0010f9e) (w 0x6ac484861d0a6e 0x1a7c25c81ac81e7 0x1cc18481410c0e 0x42c3eb80f30fc6)) (q (w 0x13e4352873f0e9e 0x2943e487cf0fc2 0x370208cc0010086 0x1f5c25b83091712) (w 0x3a408584fb0fc6 0x10c08c87df0826 0x6ac00087cf0fc2 0x1a3a074c0a505a2)))) (q (q (q (w 0x1ed430d83090bda 0x1f843ef80f30fc6 0x13e439086a50f9e 0x405280e90fba) (w 0x104c04d807a8233 0x2940d580e90232 0x9419980430002 0x22845b080c48087)) (q (w 0x1e42d68789015e 0x20246f1886d00e2 0x191c371863d1ba6 0x10c1ed86db0a9a) (w 0x1ee281837d0aaa 0x24d43bd8121012d 0x15e02083ab00ae 0xe8c479840b113d))) (q (q (w 0x1e7204bcb61031e 0x16941c8878d13c6 0x23cc6bb856d091a 0x218411482eb0ae6) (w 0x1a1442b80590212 0xc14371872d0e42 0x1b6c27c89b90606 0x17ac00587410d32)) (q (w 0x15c2fe850f0aaa 0xcd404a8097018a 0xbdc02140a58086 0x361c49940e98a06) (w 0x26e415085af0eea 0x10c3f4882b0f9e 0xa34074807b0233 0x75203dc0e90232)))))) (q (q (q (q (q (w 0x65c31e8d8701de 0x1f3c087854d09c6 0x11fc06287e91056 0x45c15f40e98086) (w 0x4d416c8dbd0412 0x1bbc14883af12da 0x3f407480a50076 0x2542fe80571216)) (q (w 0x10c03d848f066a 0x2541d5801a814b 0x2ba00dc043066a 0xeb42d686db0dc6) (w 0x202443b8de310da 0x29408c828d0c8e 0x11fc062855507b6 0x6e03d801b0086))) (q (q (w 0x6c00bc01712d5 0x1ce4224401b8086 0x21403f81c30006 0xeb4396829b00f7) (w 0x1fac05a86db0e82 0x1fa441589a506ee 0x122c00d85eb0016 0x10419a8043012a)) (q (w 0xd4c1c18802814b 0x232c1f683f50742 0x8cc05a813c815f 0x2bc3c180110efe) (w 0x1c403c807f011a 0x1a1418183050582 0x26e43a086990656 0x10404a848b0016)))) (q (q (q (w 0x10c00d802b066a 0x1eaa008c5fd014a 0x252418385731b76 0x444eb83010f9e) (w 0x122c00d86db0e82 0x10419a8043012a 0x23614d81268023 0x8cc27f88b902b1)) (q (w 0xfca052c9b90d0a 0x28744858353179e 0x16424483ad00e2 0x1c8434283010066) (w 0x123c27c89b90e82 0x361c25140af8086 0x1044348d2b0f0a 0x20c401d88810dde))) (q (q (w 0x6c0218335012a 0x21fc43b80a48077 0x1d0434c813100ce 0x6c02185eb0c8e) (w 0x19e01d80af0232 0x2dac0198deb0211 0x1c84342811900b2 0x143c27c89b90d4a)) (q (w 0x2c01d80af00ce 0x143c008403b8036 0x1f24005828d0212 0x1f7411987df0fb2) (w 0x4601d87cf0036 0x1cb40d482850b91 0x15e41cc823d085e 0x1bfc06286db0e1a))))) (q (q (q (q (w 0x1f6c23f8963124e 0x8cc3ef87d90086 0x1f5c3e7801b0fba 0x422008c03b0022) (w 0x443ec87c90a1e 0x1f7411987df0016 0x5c01d87cf0036 0x2d745b040118086)) (q (w 0x29445a401b8a06 0x21dc6f1887f0eba 0xee02185eb1012 0x320429182bd1005) (w 0x150c06c88ab0a0a 0xdcc5e2406788de 0x34346ba8614814b 0x152c0068597117a))) (q (q (w 0x253c05285051902 0x150c5b7806717d2 0x2eec1f9400d88de 0x2eec5dc867a80cf) (w 0x9ba057c5430812 0x37dc1e380a7814e 0xe140068bbb0a0a 0x209c2a189031ae2)) (q (w 0x228a074c41304f2 0xf7c50a824b064a 0x26e209809b08fe 0x10c008801b0515) (w 0x1dd441e83388037 0x1fa44158835021e 0x25400880e90136 0x2212077c043066a)))) (q (q (q (w 0x3a404d86470076 0x10c19a80950022 0x358a00dc0ef0036 0x14146fb83c7014e) (w 0xe140068bbb14ca 0x6c2a189031ae2 0x442098043066a 0x26c3528088801b)) (q (w 0x1f3c04a80e909f2 0x10c19a8011001a 0x8cc18480ae8037 0x2d643ee859f0fc6) (w 0x6c4818d711566 0x10c209800d0f9e 0xccc02180170022 0x8cc06d400d804a))) (q (q (w 0x36dc29d40118212 0x1c04297872510a6 0x254c3a6401b8bea 0x25a400f403b8fc2) (w 0xa342fa84cb0e82 0x1f843ed87cf0fbe 0x14a43e7401f8002 0x39c14f4043801a)) (q (w 0x9cc021832b0112 0x17d44888503107a 0x3400f84f90d4a 0xc1c29087aa803f) (w 0x10c3a0803312f2 0x244400f84a300b2 0x7e00685f512d2 0x10c00682730655)))))))) (q (q (q (q (q (q (q (w 0x11f44bc87408113 0x22441e8e210946 0x7c02d800d0086 0x99c28a885e803f) (w 0x20f4139876d0f22 0x1f7c3a083070f56 0x10c00f87db0fa6 0x17d44b489110d96)) (q (w 0x94199800d00b6 0x2fb42448420803f 0x16e41e87411266 0x1f643e4850f0021) (w 0x400587e10f9e 0x38a400f80250666 0x1e2a008c0250002 0x9cc41e805b03a6))) (q (q (w 0x342d2821104ce 0x35dc34c85f51222 0xc1c182823305d6 0x191c01981090606) (w 0x2c02180590e82 0x25a42f5801f0a1e 0x166c39785f51222 0x7e01283330022)) (q (w 0x24bc251883d107d 0xccc00689b90fbe 0x460128011003e 0x1a0200fc44d0ed9) (w 0x1f8401d831100e6 0x7a012c0010fb6 0x14bc01287d304e6 0x441688ced0fb6)))) (q (q (q (w 0x7e000800d0fc2 0xb8c4a9834511c1 0x198a012c1ab0622 0x23d425f81c10afe) (w 0x2cfc0a082df05ae 0x1f8c30d830904ea 0x1a94390874f004a 0x443f084f909b6)) (q (w 0x1f4c3ec87c90f9e 0x9604f800d0002 0x17d41878911186d 0x1db41ff801f04e6) (w 0x3400087d3004a 0x4714401f8106 0x2e00f800b009e 0x187200fc83d12d5))) (q (q (w 0x7c008800b0926 0x2e04180110016 0x31c0c040118a4e 0x254c3ae401f819e) (w 0x1f3a008c0010022 0x43d580010b6e 0x12c00540118022 0x372012c0110002)) (q (w 0x18741718d8509c2 0x43e78011004a 0x4624980018016 0x9ca012c47f0001) (w 0x342348129107a 0x40c000854d0c7a 0x442a6863d0396 0x3601280c5001a))))) (q (q (q (q (w 0x1f3c1468b590015 0x2005c00d0002 0x6041800b0636 0xb4c445400b85d2) (w 0x267447b400d90fa 0x206c44188850c42 0x221a008c4f90e7e 0x7f4228400d801a)) (q (w 0x96000803710f6 0x201bc2d30fc5 0x8ec0004043863a 0x16e0ad80008097) (w 0x2039c1570001 0xbfc000408382a6 0x25619180008113 0x204dc00b0471))) (q (q (w 0xcc4000409f865e 0x2be17e8000814f 0x2062c2f90001 0x2dc400040c79496) (w 0x36e0058b26819f 0x2aea06ecc8b0001 0x2c41d40e78016 0x3be20f800081d3)) (q (w 0x207ec91b0001 0x202c00041038b02 0x45e4ae80008213 0xa08ccae10001) (w 0x2c19040038016 0x49e0a780008243 0x2094c4c90001 0x2c03d40018296)))) (q (q (q (w 0x4a426b80608017 0x269c2e44061812a 0x1ee07a80bb017a 0x269c4108c0d0b85) (w 0x4a648f887c8177 0x4c640c82d31041 0x36aa099c6bb0f99 0x15342d686e9122e)) (q (w 0x1c14109413583c6 0x79209ec1c701f6 0x20c0f7414186aa 0x27841fa407380e6) (w 0x1f72041c4ff00ce 0x1f8201bc7db006e 0x4c440e41338266 0xdc3ef41319036))) (q (q (w 0x1f8c53187aa806f 0xf420a2c7e11136 0x542d64117822e 0x51e2a6863d0336) (w 0x153436e873d03c5 0x21f41c587868293 0x331c6e6414b8fc2 0x53e410887f110a)) (q (w 0x342c164807d1031 0x98c02c86990066 0x17d448884f90e42 0x15542fe822900fb) (w 0x1ac10f415187fa 0x19a41fc80711a3e 0x1b542b985a904ca 0x13e4390804b0452)))))) (q (q (q (q (q (w 0x13c0d585f51222 0x3442035c151018a 0x54e3ef84391246 0x544168804f00d6) (w 0x2f62035c59b0c72 0x1ac06286d504a6 0x224c079838c80d7 0xf343868911076a)) (q (w 0x1ae114806b0bea 0x98c132866908a5 0x17d4488804f02a3 0x95a0abc503005a) (w 0x173436281c30ba2 0x25fc31a81e900fe 0xc4c01982651a16 0x16403e8263062e))) (q (q (w 0x244427c8721095e 0xd9c1ed83fd0bea 0x126c4bf4159871a 0x17d448882630cd2) (w 0x5640adc04f05a2 0x12c522820f02ae 0x4c2025c2290aaa 0x566008800d0d76)) (q (w 0x1e0468f8c2713d9 0x53c44982d312be 0x440068037004a 0x842fa87011222) (w 0x12c0ac815b02b2 0x66a006c06b0452 0x1f41fe4025844a 0x129a01bc5550bfa)))) (q (q (q (w 0x98404c4025804a 0xb6c34c83ad0536 0x1d9c05a820f07fa 0x22400080fd04ee) (w 0xdc0ec84af0602 0x17d41c6872d1222 0xde00685030db6 0x7a4025c2150b4d)) (q (w 0x1b54035c2410ae6 0x1fc05a813717b2 0xcc1d68001010a 0x1a6402c83010536) (w 0x244427c8721095e 0xdc1c683fd0bea 0xc441474037801a 0x6d404882ef1806))) (q (q (w 0xbba03ec04f036e 0x1f43ed87e11136 0x166c35289110c72 0x1f602784f90bea) (w 0x2660d580ab11e1 0x57e16880ff08b9 0x57c3ed89cd0fc1 0x1c0431c815300fa)) (q (w 0x13c04c85f50b36 0x333201bc03705a2 0x1ae019856900d6 0x53c2ba804b01bd) (w 0x70c035801102b2 0x93c0008085016a 0x164180829b0066 0x244438084af0d32))))) (q (q (q (q (w 0x17d44dc838d0e42 0xdc006850309f2 0x7c044404b87fa 0x15a40b6838f0002) (w 0x1ae13b8088803f 0x140c0d8801f05e5 0x243c468401f8356 0x27e4066814a8133)) (q (w 0x6ac38c8bcd00e2 0x219425d80b0819b 0x62c1648b1b11ca 0x1b6c49c80cd10fa) (w 0x13e439085750066 0x1d1400d88508163 0x212c164819c8037 0x27cc058801b10fa))) (q (q (w 0xbcc008814f0aea 0xcc04c81b1003e 0xb44027815300b2 0x244438086390096) (w 0x17d42cd87210e7e 0x36006803709f2 0x33045b084a903c5 0x140c334815114f6)) (q (w 0x405a81ae8037 0xde1148261003f 0x1a9400680d10036 0x1d0434c829b0602) (w 0x26e4127808500e2 0xcc2fa891100b2 0x2a00dc4f90e42 0x169c091851516b6)))) (q (q (q (w 0x244413184f90e42 0x3dc29e404b8bea 0x12c12381e90352 0xa6c2fa891104c6) (w 0x93c03f87410d32 0x13e439080331372 0x1f9c0f1820f006e 0x330407e8b61102a)) (q (w 0x6c40c881114f6 0x14e41278071010a 0x17f400685eb0a06 0x153436e863d1372) (w 0x244402c86db0e5a 0x1a6414d83010bea 0x13e439080330e82 0x12e63480e68037))) (q (q (w 0x19a406880998486 0x6c3ed87cd0406 0x244402c86a50aaa 0x1d0434c829b0bea) (w 0x6e27c87210066 0x50c4658039047d 0x78c254802b0082 0x5443d08781090e)) (q (w 0x1c408782290cd2 0x244402c89b9049e 0x2adc39080330bea 0x79a015c4f90d4a) (w 0x6bc38481e90406 0xac00080b5026e 0x1a9400685eb01a2 0x1d0434c829b0602))))))) (q (q (q (q (q (q (w 0x93c03f80850036 0x17d448880591372 0xae27c87210066 0x205411480bf0499) (w 0x1ec21e80010b5a 0x269c40d800b016a 0x342f5824f0056 0x1b6c39689b90bfa)) (q (w 0xc042fa891100b2 0xcc3a086990536 0x2e00d84f90e42 0x3441148445003d) (w 0x1f7410186690e32 0x6c00587db0f9a 0x164180829b0066 0x1c8448887410d32))) (q (q (w 0x2e27c85f50d4a 0x6e1228c690241 0xb0c00fc1af0b5d 0x83c07f8d11087a) (w 0x21a45b08dbd03c6 0x21453d8cc101fa 0x18e40128071125e 0x17d42cd863d1222)) (q (w 0x200400685030a9a 0x21ec40e87df10e6 0xee2015c00b0872 0x1cb44888701009a) (w 0x15444086db0bea 0x21cc40e887b0056 0x17ac2fe800b1002 0x68c0f4400b801a)))) (q (q (q (w 0x16b418b802b90ca 0x54421f887f005a 0x3443a0870d0cd2 0x21434c82c30d4a) (w 0x13e43908033075a 0xe62fa891100b2 0xb0c1d68085006e 0x16406880330602)) (q (w 0x1a9428187410d32 0x17d448884f90e42 0x19cc04d4037809e 0xc4c31780450163) (w 0x3441318267062e 0x1f343f182030e82 0xdc3e487d90fb6 0x13e42fa86a51222))) (q (q (w 0x23443f40378aaa 0x2d4000408d90f2 0x19a4066c1af0452 0xb0c042808d0406) (w 0x344019824f0602 0x26e43a0869900b2 0x244427c87210d4a 0x21c65740f78bea)) (q (w 0x299c130866d00e2 0x4c440d83ad13e6 0x205c40c8821134e 0x1b6c4eb80f70fca) (w 0x1f4a043c4f90e42 0x99c1c880f79b86 0x299c1aa83f907ba 0x80c4b1866d13e6))))) (q (q (q (q (w 0x1f6c3e687dd0fc6 0x275c3908911010e 0xdc36d84f90bea 0xb0c15a40378bd6) (w 0xc5c073408784f6 0x176408286750b5e 0x22844348ae50722 0x24bc042807f005a)) (q (w 0x22242aa802500e2 0x1f7c400810f0f0a 0xb62fa891110e6 0x2204026808f0eb9) (w 0x21c016808f80aa 0x18f448887010c72 0x10e42a685f50b36 0x2004439881d10f6))) (q (q (w 0x17ac281800b006e 0x20f43df400b801a 0x44a01bc203076a 0xb14141808501be) (w 0x21c13182bb04ce 0x6dc01980371a22 0x13c16880ff0362 0x17d448884f90e42)) (q (w 0x2a01bc59b0c72 0x1b52005c00d0636 0x364de8589018a 0x19a207ec00b0a06) (w 0xe92089c5f51222 0x1aec12188750252 0x44c0ec875d0b5e 0x1cbc2fa87010b46)))) (q (q (q (w 0x1aec43e41218b36 0x50e2fe81210247 0x249c2b982cf0da9 0x53e13080808297) (w 0x93c40880711c7d 0x53c28f83550a72 0x206c15087730296 0x1f9440b8819134e)) (q (w 0x17d438089b90286 0xc04114806a8287 0x1c54101814b056a 0x1f343f087dd1136) (w 0x166c31c81430fb6 0x2f12035c00b01fa 0x357c42640fd843a 0xe920a1c7831262))) (q (q (w 0x13fc6e6804d0a12 0x22c03c81430eba 0x168c33481d90e32 0x17d438089110bd6) (w 0x1e820a1c59b0e5e 0xbd407f814b8792 0x1e046af884b06ea 0x1fe44378d050542)) (q (w 0x26e42fe80630286 0x3f448c8143809e 0x2c281806b0bd6 0x3f635d888a80d7) (w 0x962a6863d0049 0x176428f80eb18d9 0xfcc1fa839106aa 0x83c660841710d6)))))) (q (q (q (q (q (w 0x33444288787010e 0x22c03f80790d76 0x3f40128071010a 0x140c081806b0406) (w 0x18e42fa87010016 0x101c43f40eb8b36 0x1ac075815190fa 0x205c04040eb8266)) (q (w 0xe442ec40819372 0x330420b881507e6 0x1c40428caf025e 0x207c08787730102) (w 0x1f9440b87cd1042 0x3ae035800b01d6 0x8d4116839d0305 0x221427f81ff0e1a))) (q (q (w 0x17d4380880910ee 0x166c31c8203093a 0x4bc28485f082bf 0x13e439f807b0592) (w 0x2142e6859b0e5e 0x105c46a4163804a 0xad40ed816282cb 0x18e40af82c90572)) (q (w 0x21420afc2030b36 0xd54038808b1c7e 0x43c35087190f0e 0x57c43a88050252) (w 0x544094c5f50e02 0x15ec02380b682bf 0x584493868d088a 0x37c00c8718808f)))) (q (q (q (w 0x171424e8283008e 0x258c10181ff0d42 0x265c3f087dd0fc6 0x57c3e487d90fb6) (w 0x1cbc31c85f50e02 0xf0c35940198b36 0xc14b869f0c0e 0x7433640038186)) (q (w 0x66c0248003040a 0x1d3c2a6863d094e 0x14d42cd872f0b8a 0x32ba001c4f90e7e) (w 0x206c0018071021a 0x20844d3881f181a 0x205c40c87cd0176 0x166c39780190fca))) (q (q (w 0xe035800b01d6 0xaec00ec0ff0165 0x1262cd86390406 0xdec1b082151a21) (w 0x80c350851b0a82 0x2ee1b880b2816f 0x30e0388ca707e9 0x2dc28382c5003d)) (q (w 0x70c0aa87090d82 0x1fc04285eb0b46 0xa0c012808b1222 0x7415c804904f6) (w 0x166c31c85f50e02 0x7e02481db0406 0x129c5d780ed0295 0x1e02075c54d0c7a))))) (q (q (q (q (w 0x22c03c884b1abe 0x7c68280eb021b 0x2c001821d0206 0x1c643ed401f8a06) (w 0x1c3418080cc8297 0x13e43528087067e 0x166c31c85f51222 0x33610787d90f92)) (q (w 0x80c08186ad002a 0x2c00f87db0296 0x1dc3b6415f8a06 0x5e203bcd5f019a) (w 0xb0403b8273188a 0x18e40a5815f0572 0x1ab4101854f0b36 0x140c081801f0fb6))) (q (q (w 0x7e005800300d6 0x17043c181650175 0x1c2436080b709fe 0x76c14181c302aa) (w 0xfc1a8801d0092 0x17d438085eb0b46 0x1c4101859b0c72 0x1e403f808b010a)) (q (w 0x265406f8046807f 0xae415d80bf052a 0x19b41bd813d0b5a 0x21243f684ff1b9a) (w 0x1fc01f884d10a6 0x80c01280850116 0x17d438085eb0b46 0x3ac023c59b0c72)))) (q (q (q (w 0x1c092803c80ef 0x97c6928001015a 0x19c2da825d1b8e 0x1e04682841704d6) (w 0x22c03c810d1096 0x1e023807700e2 0x17d43808ca70105 0xf603887db0fba)) (q (w 0x156c2b9805d0b71 0x33b462283e103c6 0x1c6401e82730fa6 0x258c6e686a10a5a) (w 0x1c4c00387db0fba 0x1ac00f85f50e02 0x202003c00b0006 0x43c3b98d5f195e))) (q (q (w 0x205c3f281030fce 0x105c041401f8f9a 0x2040388caf14aa 0x17d4380801f1036) (w 0xc00388190f9a 0xe005850300d6 0x33041fa83550291 0x1c4045837f082e)) (q (w 0x13c01083cf0e32 0x4fa003c00b0006 0x1c00fc1b1036a 0x1502003c0030016) (w 0x267427f82c9132a 0x24125405d8b46 0x105c6af806307ea 0xf3c1bf805d007e))))))))) (q (q (q (q (q (q (q (q (w 0x1c404581c30e12 0xaec0ed82830e32 0x3fc01082030572 0x17d438082d1009e) (w 0x1c00f859b0c72 0xb9a003c0030016 0x140c3f0800d1136 0x245ac827c8013)) (q (w 0x37c38640098356 0x7fc44d82b901f2 0x17d438087d9093a 0x19b41af859b0c72) (w 0x1c4036400d8406 0x1f743a287d30e32 0x13c00387db0012 0x2c00181ab05a2))) (q (q (w 0x1d4c0a684848007 0x80c281870d0452 0x16443a81ae800f 0xaec05f84af0013) (w 0x3fc38386bb01a2 0x80c042800703c6 0x18f40018293004a 0x244427c86a50a9a)) (q (w 0x48c2cd86390bea 0x115c63b85fa800f 0x2d840f18d110582 0x33c2cd86390406) (w 0x4243d0400b8bc2 0x163c005887b156e 0x1a94001800701ba 0x7d4666400789f2)))) (q (q (q (w 0x8628180388017 0x153431e82030059 0x2c114802110f6 0x1e0018503000e) (w 0x98a010c0b10c5d 0x1d046fe82c50132 0x1f6c3ef8203005b 0xa4c00387c90fb2)) (q (w 0x244427c86a50006 0x1e02785550bea 0x8d401fc37b01f5 0xcc0c18dcd0cda) (w 0xb1444a826307b6 0xd9c1fe8dfd00b2 0x1c8435280430d92 0x17d4380891109f2))) (q (q (w 0x3ec0c1405d8406 0x8d40ec85330a42 0x1c046e6837b0a12 0x19e101866d0bea) (w 0x1ae008815906de 0x90c033807f0041 0xb1413187190066 0x1a943a08dfd00b2)) (q (w 0x17d448884f90e42 0x21cc04740218406 0x1ac2f580211002 0x2444149820300ba) (w 0x21f202ec5f50e02 0xb24180808d0d92 0x1fe443d87411bfa 0x13e439086a500ba))))) (q (q (q (q (w 0xaec05e85c880bb 0x1c6422280df0506 0x80c6e6853304c6 0x1f6c3ef87dd12c6) (w 0x2444149805d0fb2 0x1cbc31c85f50e02 0x319c346405d8b36 0x1ebc130835507f2)) (q (w 0x17d438086d31546 0x324c336406780e2 0x299c0a783f90722 0x1b24410813113e6) (w 0x1c46578067103e 0x206c3a083ad0602 0x20643e6881d134e 0x1c02e87e5102e))) (q (q (w 0x17d44dc87210e26 0x17d2003c00309f2 0x3304015405d943e 0x1c418b884b0332) (w 0x18f410081fb087e 0x1c3402e85af0a72 0x1fe400182930a9a 0xae43f87db10de)) (q (w 0x53424680c90f41 0xae281802b0452 0xc015858901b9 0x19e0a8802b800e) (w 0x2dd42e584230e2d 0x16241538c9108e2 0xb240338043137a 0x7cc281802b10fa)))) (q (q (q (w 0x222015c0070006 0x5340248277023a 0x1a9428181130452 0x12a024c02b09f2) (w 0x1aec162831710ea 0x44c0ec875d0b5e 0x3f42fa89110406 0x3d418a40678aaa)) (q (w 0xa4c024806680d7 0x192024c02b0006 0x1d7411482c7029a 0x12401585030226) (w 0x44a024c0490266 0x1244de80658452 0xae00385030056 0x13a024c67701cd))) (q (q (w 0x7ec1ce402b8056 0x99c253822d046a 0x19e2fa891100ba 0x70c0348b5b0165) (w 0xc5c3d081e901c2 0xb1c16287bf0602 0xd543ae83930b5e 0x212c3c0841707ea)) (q (w 0x19c038808b00f2 0x1fe42a686dd0526 0xc00c887f10de 0xac43c87db000e) (w 0x1de1c080ce80d3 0x212c3c084170246 0x19c038808b00f2 0x1a443787f90526)))))) (q (q (q (q (q (w 0x1c00187db10f2 0x90c19f40678056 0x1c2c05b84ff0136 0x4140aa86750d82) (w 0x168c03580850116 0x1140ec85eb0406 0x1d7416382e4808b 0xf467681e300d3)) (q (w 0x1c6402287dd0cda 0x1c0427c86a50226 0x80c2cd86390bea 0x1c015801900ce) (w 0x17f45ac81208033 0xac00380670032 0x8b403d81a88033 0x17413384a7046a))) (q (q (w 0x166c39785f51222 0x15840a7866c807b 0xfcc1fa839106aa 0x1c46578a55082e) (w 0x1c4c4dc8293007a 0x1f3440c88170bea 0xac00c881b134e 0x1392003c003000e)) (q (w 0xdfc1c88cc1122e 0x64404586e90ae2 0x1c642a6822900e2 0xb44281801f0226) (w 0xae0d5827c8033 0xac487809d00a5 0x17d42cd89110c72 0x155402780190fb6)))) (q (q (q (w 0x105c0784019800e 0x1c64038808b06fe 0x7e0d583cf003e 0x258c006802b0fc1) (w 0xb4400f87db0fba 0x36003804f0032 0x10c0558a310b29 0x1c0d58003001a)) (q (w 0x8a40ab815a801b 0x1c00185030016 0xc4468f400b801a 0x1f200cc7db0c16) (w 0xa940a6806f091a 0x10c2aa85030112 0x194003800b0006 0x1c0058019009e))) (q (q (w 0xdc61381068017 0x182c43d81b11a3e 0x3400587db10fe 0x37c008401f800e) (w 0x1ac0428037058a 0x166c31c82931a22 0x44c101800305a2 0x1c027801f0e32)) (q (w 0x2c27c87210066 0x31f43e94011801a 0x1f8c3a28a6713e6 0x44400887dd12c6) (w 0x17d438984f90e42 0x1c6403882d1001a 0x1c027800b003e 0x1f8403581368023))))) (q (q (q (q (w 0x142429981e906be 0x19b411a86d300b2 0x1f41318dcd009a 0x64364820302a6) (w 0x1c0431c80110086 0x2c2fa859b1222 0x1c168804f001a 0x142001c0030526)) (q (w 0x2e00180078256 0xcfa006c9550125 0x1cc3df89ed02fa 0xd5400681e306d6) (w 0x105c64e83f510ca 0x2c03880790f02 0x21fc3fc85a30aaa 0xc095847d1096))) (q (q (w 0x434203887c8017 0x21fc0058d05000e 0x1e00185030206 0x1dbc3bf812f0f0d) (w 0x174c3d3400b80f2 0x1a840ee8507025e 0x2c20b83f506aa 0x51c5ae801d01fa)) (q (w 0x17d4380802500e2 0x362d680f501da 0x1fb4097848710a1 0x3442988490f32) (w 0x3fc07680f503c6 0x1c01285ad028e 0x140c001812b08fa 0x245c50681e2800f)))) (q (q (q (w 0x15c462f83910fae 0x140c5ae80030256 0x512006c7db00ca 0xa2402d81e316c2) (w 0x5342b883910766 0xc4d881610452 0x1f4c27c86a50a06 0x1f6c2a686e9001a)) (q (w 0x112c2364011800e 0x762c583d68033 0x1f4c3ed8ced0032 0x2bc0a68b608033) (w 0x640f181330a06 0x343e980110372 0x1b7437487010c72 0x1c2a685f50b36))) (q (q (w 0x283409a40078006 0x1c464e83f30722 0x18f45ae84170336 0x43c2a688110ee6) (w 0x1f9440b87cd08fa 0xc0958503000e 0x344189801a800f 0x21ec3a0802f0072)) (q (w 0x15543fc886f10fe 0x2e6a006c4f90d4a 0x2d8423c83a311d6 0xc5c02440118906) (w 0x3f402c84af0386 0x17d448885550022 0x66c03885ad01ea 0x153431e870703c6))))))) (q (q (q (q (q (q (w 0x6ba008c2030256 0x1fb404388c101a2 0x80c008892f1092 0x66c07a807f001a) (w 0x140c23e85ad028e 0x153431e80030256 0x17d448884f90d4a 0x36003859b0c72)) (q (w 0x230406883170095 0x1f8c3ef8203010e 0x343e487d90fb6 0x244427c86a50aaa) (w 0x1c2cd86390bea 0x2bc4de4007809e 0xac40d7400d8a06 0x37f446080d10586))) (q (q (w 0x1fe4437887b0023 0x1aec06880088033 0x80c01384af010e 0x13e435281470032) (w 0x166c31c85f51222 0x16b407f81e301ea 0xc0958007001a 0x2304121809a8013)) (q (w 0x1fb40e1867704c6 0x1fc0048b07125e 0x1a9448880f50336 0x13e42fa85ad0c7a) (w 0x4ac23e800d0a9a 0x2600385550006 0xb43ef8d651231 0x1a944888639010e)))) (q (q (q (w 0x155427c85f50b36 0x1f6c10187d90f92 0x1e02780070012 0x3734336853101f5) (w 0x1a8401f851a8013 0x17d4380880100aa 0xfc336400d8406 0x6e42687ed1b9a)) (q (w 0x643c085d30f41 0x244427c86a51096 0x38c0a3847d0bea 0x16b4076854d0c7a) (w 0x11c09440198256 0x4ac2d6807b0032 0xc003859b0e5e 0x340438020803f))) (q (q (w 0x1fc00c8203003e 0x11f42d6819b00f6 0x153431e80030256 0x1c2cd872f0c72) (w 0x7e20983f48033 0x33b40f180690265 0xd5438c8071003e 0x1f6c10187dd0cda)) (q (w 0xf841fc80f6803f 0x299c4f987190722 0x19b41aa801f0fbe 0x1f744b187e30406) (w 0x13e439080190fb6 0x6600385f50e26 0x105c09080770285 0x1dba00fc5fd0f06))))) (q (q (q (q (w 0xdec1fa80fb082e 0x7c6e6866d06aa 0x7e10185f50e02 0x2200dc2030035) (w 0x21c01640098406 0x3402c800910e2 0x244101801b003e 0x66c076807100fe)) (q (w 0x4ac2d680e308fa 0x233c34284f90d4a 0x166c4fa89b90d2a 0x1d7410a811e8013) (w 0x373439784450d76 0x1c34116859b13ea 0x26e434a8203010e 0x80c4dc868504ce))) (q (q (w 0x1f243ec87dd12c6 0x642fe80090fb6 0xe02780070006 0x23bc4248011109d) (w 0x1c1c07280f503c6 0x22c04280710b5a 0x16446784f90d4a 0x6ba003c9b90d0a)) (q (w 0x1a943a080d10066 0x26e434284f90e42 0x360c78de88013 0xaec15c82950011) (w 0x16434a808500d6 0xb32008c9b90d0a 0xef41fb839b06aa 0x275c346855d0722)))) (q (q (q (w 0xd2c1f540198db6 0x13ba00dc4f90e42 0x64636827b0586 0x1fc03881050d86) (w 0x9840ca808b010a 0x304233401983f6 0x98400d85790032 0x1642a686dd0022)) (q (w 0x460ca89b90d0a 0x40400dc0a310d1 0x78c00883fd16c6 0x6540388505001a) (w 0x7a2008c003000e 0x1eda00fc70903ce 0x4b4423800100c2 0x7c0e1853d016a))) (q (q (w 0x34416183010d92 0x131c6fe86bb0e82 0x1a940458849109e 0x16446784f90e42) (w 0x65409589b90d0a 0x219c0d1801e8003 0x3445b181010586 0x22546fe86bb0e82)) (q (w 0x34008888110e2 0x143c02c80070002 0x21403885050006 0x1a1427c87210d4a) (w 0x37c13140019372 0x21c16482c510ea 0x91c1f540118572 0x78c3c38019082e)))))) (q (q (q (q (q (w 0x98462b86bb0b5e 0x1e4042801103f2 0x2e44dc86950d0a 0x21aa008c1950a0a) (w 0x2540e68c570196 0x7e4164868b1b3e 0x4b403584ef173e 0x65400880bf0276)) (q (w 0x26e434a80790256 0x1242008c5050172 0x26e446785ad0e0e 0x76c0eb89a28033) (w 0x1c400c801103b2 0x464dc86950d0a 0x8604586bb10a1 0x2e401080111129))) (q (q (w 0xc27c86a50002 0x31d462e40018a0a 0x10fc133400d801a 0x129c4dc86850023) (w 0x1db2000c001004b 0x2adc018878d0622 0x1a1427c87210d4a 0x1f742a686cd1372)) (q (w 0x1f5a013c0010fbe 0x2d8c08080110146 0x1f4c00687d5071a 0x1a142828003004e) (w 0x4ca013c0011372 0xc013802b8172 0xa013c0010a0a 0xae00085050056)))) (q (q (q (w 0x1a9455b83110f19 0xc613987df09f2 0xde000802b004e 0x5415880f90011) (w 0x10bc451835508da 0x1e3416187d7091a 0x2adc6fe8b630202 0xdc00687d5071a)) (q (w 0x9c038802b0fbe 0x13e42a686a50dba 0x141400180010f92 0x1aec48c4001809e) (w 0xb41568d768013 0x1a94342872f0486 0x166c02e82c50586 0x1d7427c89b90e82))) (q (q (w 0x15542fe850f0d76 0xc00087d90f92 0xc200ac0090fbe 0x15a013c0150012) (w 0x10fc051402b8142 0x1a140c7802d0faa 0x26e41c682c30d4a 0xac3eb875d09f2)) (q (w 0x1f7c00a8071004e 0x15543e487d90012 0x12d2004c0030002 0x194c61787b7012a) (w 0x14e429f88470d4a 0x40048003136e 0x10c2b28a5e802b 0x22c13989dd08e2))))) (q (q (q (q (w 0x18c0048003002a 0x305a00ac0010b12 0x1cc41c38353018a 0x4c5f5826f0bbe) (w 0x5405c8c711566 0xc00080630b12 0x5601280088027 0x52013c16703c5)) (q (w 0x211a018c0090042 0x1e6429e848d018e 0xb1416382c3003e 0x1d0439088cf032a) (w 0x13e44dc80070d32 0x1fb442485eb0a1e 0xc400a892f0116 0x2400180010026))) (q (q (w 0x25c06380228027 0x1002011c18f16c2 0xcc00f81c30866 0x1b74342872100b2) (w 0x26e427c82c50586 0x7e34c87410a9a 0xac00f811510d1 0x78c052802700e2)) (q (w 0x428785eb0046 0x8e00980090006 0xd0c1fe868b0d31 0x4255802500e2) (w 0x8c00980090006 0x7e35d801e804f 0xc287801507fa 0x9c0f180230012)))) (q (q (q (w 0x21ac26080a8802b 0x26e42d686af1aca 0x78c07f801501b2 0x240098023004e) (w 0x602780030002 0xab41148b790b89 0x15cc300805d04ce 0x1a1401786990e82)) (q (w 0x262cd872f1372 0x943e487e30fbe 0x4e00180010a1e 0x150c064819f0f19) (w 0x545ee87d6802b 0x563ea854d0dba 0x1a1400980690022 0x4601280031372))) (q (q (w 0x44009c4070fc1 0x4600080250fc6 0x70c15680c1076d 0xb0c30081e9005a) (w 0x1abc342857f058a 0x1c01786990e82 0x2124287892f1372 0x214c6b8808b0fda)) (q (w 0x155400880010116 0x8e00880210006 0xe34139883d0659 0x44dc86af125e) (w 0x1f5400e8014804f 0x9c001827300d2 0x1f8c00980110046 0xba008c0010046)))))))) (q (w 0x24bc3f688531bba 0xc28780250116 0x9200ac0110002 0xc00a82170042) (w 0x5600885050002 0x143c3ef81a1005d 0x4400ec7c90006 0x8600a80010fc6))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139100436021280),(1,126456052301856),(2,70730683825116388485349511),(3,594281041037927835190467706895),(4,581869601565415244423500136462),(5,614061785426884893659357110278),(6,8855477611153751400630),(7,131956093378672),(8,8670897556232889360416),(9,1116979577395535902),(10,7600878300365626540063),(11,136903090487329),(12,571990866776265128279267336218),(13,1080983764853252118),(14,594281947732756468052869251102),(15,34155917931747717232713743),(16,8855364996969984876576),(20,8523413693780991590568),(22,53175245398903426822932585592702386208),(23,37783101313562658608529440),(26,711654513299431454),(29,9150296712871529996318),(32,14698537099),(39,1490998),(47,66526292402201),(54,132505043992718),(58,4612208495361817772064),(79,183),(83,159),(85,16980353057),(97,1085481322938613775),(105,13892821145),(106,1116976278861160472),(107,86871888756769),(109,168229104672791),(116,65889777709046191922167814),(119,1058466322848481437),(121,139102113742881),(133,129208120205519),(139,120407261954081),(140,139104597278877),(147,139098959618201),(156,100956448811631300309540878),(160,109407514583062),(174,1787984033285242952),(199,1121523315238363278),(241,14362787926),(262,1040455772025569414),(267,76171514199766513923932342),(298,927828394321436727),(313,113260302041103),(334,15053052125886106181711),(340,63777782030386),(360,704545),(367,63145794518837056316774199828863746082),(369,86871888822305),(371,1134993975636590622),(392,16979796113),(397,16711401505),(403,136905372205213),(406,96723363439837994205577246),(417,1040449725315358862),(457,8388870173),(475,7785300018),(536,129208120172751),(542,409845160357314579),(545,981902930159517831),(558,15533275522623636693014),(563,188022327492630),(566,1540278906820018198),(567,1121528813870309583),(570,8892389116448727556303),(573,623994626251401542333050617880),(578,14430077081),(595,17594266599438),(621,66528037429321),(629,8389599288),(636,413),(642,1917155),(659,16174522521),(678,428),(717,420),(724,202317723697232),(745,132505043935377),(761,206716307144760),(772,1711436585662906428),(818,3350817),(830,7785431122),(832,66528239034471),(834,3547439),(835,3186995),(844,7583760416),(855,3547457),(870,3514703),(878,3514711),(887,1080944184179867760),(907,72846488431799449416040480),(919,3449203),(936,62129386938385),(937,136351656902688),(968,111230030553349177599451166),(1054,16711393425),(1066,4464634533428104454169),(1096,113813011112078),(1120,175929444237344),(1131,206716575621176),(1135,113812742217870),(1159,1116992773749678110),(1193,1116979579207491614),(1227,1135043456143368222),(1238,132505379938511),(1244,432),(1272,1080950781652107279),(1278,14832853192),(1337,1040449725517127830),(1343,3210048751038095417370),(1407,120960977616923),(1453,1540278906014392339),(1470,1135039612953878729),(1481,1044962122311327951),(1484,120410886234317),(1503,1058460275534569670),(1579,1040455773166624934),(1582,8523413693780991590534),(1632,1058466322848104590),(1719,136903157612701),(1720,136905372819687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521676 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x84009c2170025 0x1f8c00885050006 0x99a008c0150002 0x13f421485c90566) (w 0x3fc0f1800d14e6 0x129c342872f01ca 0x1d4a00ac9b90b36 0xc008818f0686)) (q (w 0x7c00d402180e2 0x654660802103c6 0x1c428780070256 0x6e0018011002a) (w 0x3c377836d11bd 0x504106400f8082 0x27c4007800510d2 0x1c0f18195003e))) (q (q (w 0x1c400d8505001a 0xc008850f002a 0x19f424280d4800b 0x31744d684fd177e) (w 0x110c23d8429089e 0x11d41b4846f14e6 0x39407680ff03c6 0x40088005094e)) (q (w 0xe4c07440078006 0x2d6c236842f10da 0x3304010835503c6 0x1b7409581950186) (w 0x44002854d0032 0x1fc03880030002 0x1d4a003c007010a 0xa2006c7890ba6)))) (q (q (q (w 0x3e62b8b930436 0xd542278aff14fd 0x2e641fa89fd06a6 0x129c038841316fa) (w 0x141400781e301fe 0x1df421e800a802b 0x1b4006875303a6 0x1c40428079002a)) (q (w 0x40028217094e 0x141400781e301fe 0x160018011000e 0x2407780711121) (w 0x1abc3e4850f065a 0xc00087e31372 0x1f7c00883ab000a 0xab41544007800a))) (q (q (w 0x1a641898601005a 0x1a14357802f1182 0x1f5400387d71372 0x4428787df0862) (w 0x43f187d90f92 0x1e2aa80050006 0x26001810b0021 0x2e00884310005)) (q (w 0x1c5c2b9831900e9 0x149c3d587e1121e 0x265c3f088550f1a 0x2c3ea84131ae2) (w 0x4400380090fae 0x1400180010fc6 0x143f1801d000f 0x1c28280130002))))) (q (q (q (q (w 0x400180050fc6 0x45a000c09f009e 0x2001c0010356 0x166c001845d0636) (w 0x4168804f01fe 0x2ac08c4003813e 0x13ac2f987e30b96 0xb8a002c4f90e7e)) (q (w 0xfe409c4007806a 0x20f46b782730f22 0x153436681ab000e 0x13e439089b90d0a) (w 0x2600187d30002 0xc6430484bf05bd 0x1eac18887e3132e 0x1abc3e482e301ae))) (q (q (w 0x13e43a787211372 0x2e00187e10002 0x17c3c6812705cd 0x2c0d5804f121e) (w 0xb4400187e109b6 0x254c46b400d8002 0x15f42d4400f8fc2 0x1994330815d053a)) (q (w 0xedc06d84668023 0x1a1c008842b09d6 0x1c842a686dd0cbe 0x27c006401189f2) (w 0xc3ef87d30012 0x400180068013 0x5c3f1800f01a6 0x13e439f800901e6)))) (q (q (q (w 0x13a004c0010006 0x1c41e809f04aa 0x265c00881c0801b 0x2c18881730fc6) (w 0x136c08d87910ea2 0x343f0803b0a5e 0x13e439087d90fa6 0x1f6c00082d10fbe)) (q (w 0x1f82005c0030012 0x3cc00b89970d02 0x1f7c00487db0016 0x12004c0030002) (w 0xc9c29387e112a6 0x40d58009000e 0xa70006 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h24 h32 h55 h57 h59 h61 h95 h96 h97 h108 h112 h114
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4009,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u23 Z934 23),Z2027,Z3195⟩,⟨⟨Z315,Z4158,Z315,Z315⟩,(R u57 Z1248 57),(R u112 (R u108 Z2256 108) 112),Z3540⟩,⟨Z532,Z1500,Z2511,Z3789⟩,⟨Z718,(R u108 (R u98 Z1827 98) 108),Z2769,Z3912⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4049,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1009 82),(R u112 Z2055 112),(R u63 Z3269 63)⟩,⟨(R Z377 u24 24),(R u82 Z1316 82),(R Z2297 u61 61),Z3596⟩,⟨(R Z590 u44 44),Z1535,Z2623,Z3826⟩,⟨Z751,Z1880,(R Z2805 u114 114),Z3934⟩⟩,⟨⟨⟨Z194,Z4099,Z194,Z194⟩,Z1076,(R (R Z2114 u97 97) u121 121),Z3341⟩,⟨(R u1 Z424 1),Z1394,Z2349,Z3651⟩,⟨Z634,(R u32 (R (R Z1631 u24 24) u31 31) 32),Z2673,Z3859⟩,⟨(R Z799 u48 48),(R u34 Z1917 34),(R u57 Z2932 57),Z3956⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4123,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u23 Z1141 23),Z2183,Z3471⟩,⟨Z497,(R Z1442 u96 96),(R u112 Z2371 112),Z3733⟩,⟨Z658,Z1768,(R (R Z2726 u55 55) u61 61),Z3883⟩,⟨(R u82 (R u65 Z862 65) 82),Z1971,Z3004,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4015,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,Z2040,(R Z3200 u61 61)⟩,⟨⟨(R u23 Z319 23),Z4164,(R u23 Z319 23),(R u23 Z319 23)⟩,Z1264,(R u112 (R u108 Z2261 108) 112),Z3559⟩,⟨Z542,(R u32 Z1504 32),(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨Z722,(R u98 Z1837 98),Z2781,Z3917⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4055,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,Z2064,Z3318⟩,⟨Z393,(R u82 Z1334 82),Z2307,Z3616⟩,⟨Z612,(R Z1547 u96 96),(R (R Z2645 u119 119) u123 123),Z3832⟩,⟨(R Z772 u111 111),Z1887,(R (R Z2883 u24 24) u55 55),Z3939⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4106,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1095 18),(R u34 Z2125 34),Z3437⟩,⟨(R u65 Z441 65),(R u32 Z1401 32),(R u112 Z2357 112),Z3683⟩,⟨Z643,(R u34 (R u1 Z1669 1) 34),Z2681,Z3864⟩,⟨(R u112 Z810 112),(R u98 Z1937 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3961⟩⟩,⟨⟨⟨Z288,Z4129,Z288,Z288⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R Z2194 u44 44) u59 59),Z3491⟩,⟨Z515,Z1447,(R u63 Z2394 63),Z3739⟩,⟨Z664,Z1789,(R (R Z2748 u119 119) u125 125),Z3895⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1984 u55 55),(R (R Z3016 u114 114) u121 121),Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4038,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z972 18),Z2044,(R (R Z3226 u125 125) u128 128)⟩,⟨Z335,(R Z1286 u121 121),(R u112 (R u108 Z2267 108) 112),Z3577⟩,⟨Z554,(R u32 Z1512 32),Z2597,Z3805⟩,⟨Z726,Z1852,Z2788,Z3921⟩⟩,⟨⟨⟨Z159,Z4061,Z159,Z159⟩,(R u23 Z1037 23),Z2077,Z3325⟩,⟨Z404,Z1349,(R (R Z2325 u111 111) u125 125),Z3620⟩,⟨Z622,(R u127 (R u95 Z1595 95) 127),Z2653,Z3839⟩,⟨(R u32 Z780 32),Z1898,(R (R Z2906 u119 119) u128 128),Z3944⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4112,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1108 82),(R u98 Z2148 98),Z3452⟩,⟨(R u65 Z450 65),(R u32 Z1407 32),Z2362,Z3696⟩,⟨Z648,(R u98 Z1739 98),(R Z2697 u114 114),Z3874⟩,⟨(R u112 Z818 112),(R u98 Z1944 98),(R u57 Z2969 57),Z3967⟩⟩,⟨⟨⟨Z300,Z4143,Z300,Z300⟩,(R (R Z1230 u87 87) u96 96),(R u108 Z2200 108),Z3498⟩,⟨Z520,(R (R Z1469 u31 31) u61 61),(R u63 Z2401 63),Z3763⟩,⟨Z670,(R Z1794 u97 97),(R (R Z2752 u119 119) u125 125),Z3899⟩,⟨(R u82 Z906 82),(R Z2006 u111 111),(R Z3093 u59 59),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4044,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z998 82),(R u112 Z2051 112),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z349 u87 87),(R u18 Z1297 18),Z2276,Z3591⟩,⟨Z562,(R u32 Z1516 32),(R (R Z2615 u55 55) u59 59),Z3813⟩,⟨(R Z747 u31 31),Z1872,Z2795,Z3928⟩⟩,⟨⟨⟨Z185,Z4081,Z185,Z185⟩,Z1048,Z2094,Z3333⟩,⟨(R u1 Z417 1),(R (R Z1366 u31 31) u59 59),Z2335,Z3637⟩,⟨Z630,(R u32 (R (R Z1627 u24 24) u31 31) 32),Z2664,Z3848⟩,⟨Z788,Z1905,(R Z2911 u128 128),Z3950⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4118,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1115 82),(R u108 (R u98 Z2157 98) 108),Z3464⟩,⟨Z471,Z1424,(R u112 Z2367 112),Z3719⟩,⟨Z653,Z1752,Z2719,Z3879⟩,⟨(R u18 (R u1 Z836 1) 18),Z1955,Z2977,Z3973⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4153,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1236,(R u108 Z2252 108),Z3528⟩,⟨Z528,(R u95 Z1475 95),(R u112 (R u108 Z2479 108) 112),Z3774⟩,⟨Z689,(R u34 Z1800 34),Z2757,Z3906⟩,⟨Z917,Z2011,(R u108 Z3117 108),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4010,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u23 Z935 23),(R Z2032 u48 48),Z3197⟩,⟨⟨(R u23 Z316 23),Z4160,(R u23 Z316 23),(R u23 Z316 23)⟩,(R u57 Z1251 57),(R u108 Z2257 108),Z3542⟩,⟨Z533,(R u32 Z1501 32),(R (R (R Z2538 u97 97) u114 114) u121 121),Z3791⟩,⟨Z719,(R u98 Z1828 98),Z2776,Z3913⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4051,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1010 82),Z2056,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z383,(R u82 Z1319 82),(R Z2299 u61 61),Z3613⟩,⟨(R u108 Z606 108),Z1536,(R (R Z2641 u119 119) u123 123),Z3828⟩,⟨Z752,Z1881,Z2859,Z3935⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4101,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1081 18),(R (R Z2115 u97 97) u121 121),Z3395⟩,⟨(R u1 Z426 1),(R u32 Z1395 32),(R Z2351 u48 48),Z3665⟩,⟨Z637,(R u34 (R u1 Z1663 1) 34),Z2678,Z3860⟩,⟨Z804,(R u34 Z1922 34),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3957⟩⟩,⟨⟨⟨Z249,Z4125,Z249,Z249⟩,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),Z2185,Z3473⟩,⟨(R Z509 u66 66),(R Z1443 u96 96),Z2374,Z3735⟩,⟨Z659,Z1777,Z2732,Z3884⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1979 u55 55),Z3010,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4016,(R u65 Z28 65),(R u65 Z28 65)⟩,Z963,Z2041,(R Z3201 u61 61)⟩,⟨⟨(R u23 Z320 23),Z4167,(R u23 Z320 23),(R u23 Z320 23)⟩,Z1273,(R u112 (R u108 Z2262 108) 112),Z3572⟩,⟨Z543,Z1507,(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨Z723,(R u108 (R u98 Z1839 98) 108),Z2782,Z3918⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4057,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u23 Z1025 23),(R u57 Z2067 57),Z3319⟩,⟨Z401,Z1341,Z2320,Z3617⟩,⟨Z618,(R Z1548 u96 96),(R (R Z2646 u119 119) u123 123),Z3833⟩,⟨Z777,Z1892,(R (R Z2884 u24 24) u55 55),Z3940⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4108,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1100 u24 24),(R u34 Z2134 34),Z3439⟩,⟨(R u65 Z446 65),Z1403,(R u112 Z2358 112),Z3684⟩,⟨Z645,(R u34 (R Z1729 u2 2) 34),Z2682,Z3866⟩,⟨(R u112 Z812 112),(R u98 Z1938 98),Z2965,Z3962⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4131,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1224,(R (R Z2195 u44 44) u59 59),Z3493⟩,⟨Z516,Z1452,(R u63 Z2396 63),Z3742⟩,⟨Z665,Z1790,(R Z2749 u119 119),Z3896⟩,⟨(R u82 Z901 82),Z1985,Z3071,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4039,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z974 18),(R u112 Z2045 112),(R (R Z3227 u125 125) u128 128)⟩,⟨Z341,Z1288,(R u112 (R u108 Z2268 108) 112),Z3578⟩,⟨Z556,(R u32 Z1513 32),Z2598,Z3806⟩,⟨Z729,Z1854,Z2789,Z3923⟩⟩,⟨⟨⟨Z172,Z4063,Z172,Z172⟩,(R u23 Z1038 23),(R u57 Z2080 57),Z3327⟩,⟨Z405,Z1355,(R (R Z2326 u111 111) u125 125),Z3632⟩,⟨Z624,(R u127 (R u95 Z1598 95) 127),Z2654,Z3840⟩,⟨Z782,(R Z1900 u97 97),(R (R Z2907 u119 119) u128 128),Z3945⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4113,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1109 82),(R u98 Z2151 98),Z3460⟩,⟨(R u65 Z452 65),(R u32 Z1411 32),Z2363,Z3706⟩,⟨Z650,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114),Z3875⟩,⟨(R u112 Z821 112),(R u98 Z1948 98),(R u57 Z2971 57),Z3969⟩⟩,⟨⟨⟨(R u23 Z303 23),Z4145,(R u23 Z303 23),(R u23 Z303 23)⟩,(R (R Z1232 u87 87) u96 96),(R u108 Z2205 108),Z3517⟩,⟨Z522,(R (R Z1470 u31 31) u61 61),(R u63 Z2402 63),Z3765⟩,⟨Z671,(R Z1795 u97 97),Z2753,Z3901⟩,⟨(R u82 Z907 82),(R (R Z2008 u111 111) u119 119),(R (R Z3094 u44 44) u59 59),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4045,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1000 82),(R u112 Z2052 112),(R u63 Z3265 63)⟩,⟨(R Z350 u87 87),(R u18 Z1299 18),Z2281,Z3593⟩,⟨Z565,Z1532,(R (R Z2616 u55 55) u59 59),Z3816⟩,⟨(R Z748 u31 31),Z1874,Z2799,Z3929⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4083,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1058,Z2097,Z3335⟩,⟨(R u1 Z420 1),(R (R Z1367 u31 31) u59 59),Z2337,Z3639⟩,⟨Z631,(R u32 (R (R Z1628 u24 24) u31 31) 32),Z2665,Z3849⟩,⟨(R u32 Z789 32),(R u34 Z1910 34),(R u57 Z2920 57),Z3951⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4119,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1119 82),(R u108 (R u98 Z2158 98) 108),Z3465⟩,⟨Z472,Z1429,(R u112 Z2368 112),Z3721⟩,⟨Z654,Z1763,(R (R Z2721 u55 55) u61 61),Z3880⟩,⟨(R u18 (R u1 Z838 1) 18),Z1958,Z2978,Z3975⟩⟩,⟨⟨⟨Z309,Z4154,Z309,Z309⟩,(R u57 Z1239 57),(R u108 Z2253 108),Z3536⟩,⟨Z529,(R u95 Z1476 95),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3784⟩,⟨Z692,(R u34 Z1802 34),Z2762,Z3907⟩,⟨(R u23 Z922 23),Z2014,(R (R Z3119 u123 123) u128 128),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4013,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u23 Z936 23),(R Z2033 u48 48),(R Z3198 u61 61)⟩,⟨⟨(R u23 Z317 23),Z4161,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u57 Z1254 57),(R u108 Z2258 108),Z3543⟩,⟨Z539,(R u32 Z1502 32),(R (R (R Z2539 u97 97) u114 114) u121 121),Z3793⟩,⟨Z720,(R u98 Z1829 98),Z2778,Z3914⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4053,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),(R u112 Z2057 112),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z385,(R u82 Z1323 82),(R Z2300 u61 61),Z3614⟩,⟨(R u108 Z609 108),Z1545,(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨(R u95 Z753 95),Z1882,(R Z2880 u55 55),Z3936⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4103,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1083 18),Z2117,Z3427⟩,⟨(R u65 Z437 65),(R u32 Z1399 32),(R Z2355 u48 48),Z3670⟩,⟨Z638,(R u34 (R u1 Z1666 1) 34),Z2679,Z3861⟩,⟨(R u112 Z807 112),(R u98 Z1932 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3959⟩⟩,⟨⟨⟨Z261,Z4127,Z261,Z261⟩,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),(R (R Z2191 u44 44) u59 59),Z3475⟩,⟨Z512,(R Z1445 u96 96),Z2375,Z3737⟩,⟨Z660,Z1778,Z2736,Z3885⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1982 u55 55),(R (R Z3013 u114 114) u121 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4034,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z964 u87 87),(R u112 Z2042 112),(R (R Z3224 u125 125) u128 128)⟩,⟨Z330,(R Z1283 u121 121),(R u108 Z2265 108),Z3574⟩,⟨Z548,Z1509,(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨Z724,(R u108 (R u98 Z1840 98) 108),Z2783,Z3919⟩⟩,⟨⟨⟨Z139,Z4059,Z139,Z139⟩,(R u23 Z1027 23),(R u57 Z2070 57),Z3321⟩,⟨Z402,Z1343,(R (R Z2323 u111 111) u125 125),Z3618⟩,⟨Z619,(R Z1552 u96 96),Z2647,Z3835⟩,⟨Z778,Z1893,Z2897,Z3941⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4109,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1103 82),(R u34 Z2137 34),Z3445⟩,⟨(R u65 Z447 65),Z1404,(R u112 Z2359 112),Z3686⟩,⟨Z646,(R u98 Z1735 98),Z2690,Z3868⟩,⟨Z814,(R u98 Z1942 98),(R u57 Z2966 57),Z3964⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4132,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1227,(R Z2196 u59 59),Z3495⟩,⟨Z518,Z1453,(R u63 Z2398 63),Z3745⟩,⟨Z667,Z1791,(R (R Z2750 u119 119) u125 125),Z3897⟩,⟨(R u82 Z902 82),Z1997,Z3086,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4040,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z985 18),(R u112 Z2046 112),(R Z3229 u128 128)⟩,⟨Z344,(R u18 Z1290 18),(R u108 Z2269 108),Z3579⟩,⟨Z558,(R u32 Z1514 32),Z2604,Z3809⟩,⟨Z735,Z1866,Z2793,Z3924⟩⟩,⟨⟨⟨Z173,Z4064,Z173,Z173⟩,(R u23 Z1039 23),Z2086,Z3328⟩,⟨Z406,(R (R Z1363 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3633⟩,⟨Z626,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2655,Z3841⟩,⟨(R u32 Z783 32),(R Z1901 u97 97),(R (R Z2909 u119 119) u128 128),Z3947⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4114,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1113 82),(R u98 Z2152 98),Z3462⟩,⟨Z455,(R u32 Z1412 32),Z2364,Z3716⟩,⟨Z651,Z1746,Z2700,Z3876⟩,⟨(R Z824 u96 96),(R u98 Z1949 98),(R u57 Z2972 57),Z3970⟩⟩,⟨⟨⟨Z305,Z4149,Z305,Z305⟩,(R (R Z1233 u87 87) u96 96),(R (R Z2222 u111 111) u123 123),Z3521⟩,⟨Z524,(R (R Z1471 u31 31) u61 61),(R u112 (R u108 Z2472 108) 112),Z3771⟩,⟨Z674,(R Z1796 u97 97),Z2755,Z3902⟩,⟨(R u82 Z910 82),(R (R Z2009 u111 111) u119 119),(R (R Z3096 u44 44) u59 59),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4046,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1007 82),Z2053,(R u63 Z3266 63)⟩,⟨(R Z351 u87 87),(R u18 Z1303 18),Z2289,Z3594⟩,⟨Z568,Z1533,(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨(R Z749 u31 31),Z1875,(R Z2802 u114 114),Z3930⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4091,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1070 u87 87),Z2103,Z3337⟩,⟨(R u1 Z421 1),(R u95 Z1372 95),Z2339,Z3641⟩,⟨Z632,(R u32 (R Z1629 u31 31) 32),Z2670,Z3854⟩,⟨(R u32 Z791 32),(R u34 Z1911 34),(R u57 Z2921 57),Z3953⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4120,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1120 82),(R u98 Z2160 98),Z3467⟩,⟨Z486,Z1430,(R u112 Z2369 112),Z3722⟩,⟨Z656,Z1764,(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨(R u18 (R u1 Z840 1) 18),Z1959,Z2991,Z3976⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4156,(R u23 Z310 23),(R u23 Z310 23)⟩,(R u57 Z1242 57),(R u112 (R u108 Z2254 108) 112),Z3538⟩,⟨Z530,(R u95 Z1487 95),Z2488,Z3786⟩,⟨Z695,(R u34 Z1811 34),Z2767,Z3908⟩,⟨(R u23 Z924 23),Z2017,Z3177,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,Z941,(R u112 Z2039 112),(R Z3199 u61 61)⟩,⟨⟨Z318,Z4163,Z318,Z318⟩,Z1256,(R u108 Z2259 108),Z3553⟩,⟨Z541,(R u32 Z1503 32),(R u34 (R u18 Z2551 18) 34),Z3797⟩,⟨Z721,(R u108 (R u98 Z1836 98) 108),Z2779,Z3916⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4054,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1012 82),Z2060,Z3317⟩,⟨Z387,(R u82 Z1332 82),(R Z2302 u61 61),Z3615⟩,⟨(R u108 Z611 108),Z1546,(R Z2643 u119 119),Z3830⟩,⟨(R u95 Z758 95),Z1886,(R (R Z2881 u24 24) u55 55),Z3938⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4104,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1094 18),(R u34 Z2122 34),Z3434⟩,⟨(R u65 Z440 65),(R u32 Z1400 32),(R u112 Z2356 112),Z3680⟩,⟨Z640,(R u34 (R u1 Z1668 1) 34),Z2680,Z3862⟩,⟨Z808,(R u98 Z1936 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3960⟩⟩,⟨⟨⟨Z287,Z4128,Z287,Z287⟩,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),(R (R Z2193 u44 44) u59 59),Z3488⟩,⟨Z513,(R Z1446 u96 96),Z2380,Z3738⟩,⟨Z663,Z1779,(R (R Z2747 u119 119) u125 125),Z3886⟩,⟨(R u18 Z890 18),(R Z1983 u55 55),(R (R Z3015 u114 114) u121 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,Z2043,(R (R Z3225 u125 125) u128 128)⟩,⟨Z333,(R Z1285 u121 121),(R u112 (R u108 Z2266 108) 112),Z3575⟩,⟨Z551,Z1510,Z2594,Z3803⟩,⟨Z725,(R u98 Z1841 98),Z2787,Z3920⟩⟩,⟨⟨⟨Z146,Z4060,Z146,Z146⟩,Z1032,(R u57 Z2076 57),Z3323⟩,⟨Z403,Z1344,(R Z2324 u111 111),Z3619⟩,⟨Z621,(R u127 (R u95 Z1592 95) 127),Z2652,Z3837⟩,⟨Z779,Z1894,Z2898,Z3942⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4110,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1107 82),(R u108 (R u98 Z2145 98) 108),Z3451⟩,⟨(R u65 Z449 65),(R u32 Z1406 32),Z2361,Z3690⟩,⟨Z647,(R u98 Z1736 98),Z2691,Z3873⟩,⟨(R u112 Z816 112),(R u98 Z1943 98),(R u57 Z2968 57),Z3965⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4141,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1229 u87 87) u96 96),(R u108 Z2198 108),Z3496⟩,⟨Z519,Z1455,(R u63 Z2399 63),Z3756⟩,⟨Z668,Z1792,(R Z2751 u125 125),Z3898⟩,⟨(R u82 Z903 82),(R (R Z2005 u111 111) u119 119),(R (R Z3092 u44 44) u59 59),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4042,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z997 82),Z2047,(R u63 Z3235 63)⟩,⟨(R Z347 u87 87),(R u18 Z1293 18),(R u108 Z2273 108),Z3589⟩,⟨Z560,(R u32 Z1515 32),Z2610,Z3810⟩,⟨Z739,Z1867,Z2794,Z3926⟩⟩,⟨⟨⟨Z184,Z4079,Z184,Z184⟩,Z1043,Z2091,Z3331⟩,⟨(R u1 Z411 1),(R (R Z1364 u31 31) u59 59),Z2329,Z3635⟩,⟨Z628,(R u32 Z1618 32),Z2656,Z3847⟩,⟨(R u32 Z785 32),(R Z1903 u97 97),(R (R Z2910 u119 119) u128 128),Z3949⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4116,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1114 82),(R u108 (R u98 Z2154 98) 108),Z3463⟩,⟨Z460,(R u32 Z1413 32),Z2365,Z3718⟩,⟨Z652,Z1751,Z2710,Z3877⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1950 98),(R u57 Z2975 57),Z3971⟩⟩,⟨⟨⟨(R u23 Z306 23),Z4151,(R u23 Z306 23),(R u23 Z306 23)⟩,Z1235,(R u112 (R u108 Z2250 108) 112),Z3524⟩,⟨Z525,(R (R Z1473 u31 31) u61 61),(R u112 (R u108 Z2474 108) 112),Z3773⟩,⟨Z675,Z1799,Z2756,Z3904⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2010 u111 111) u119 119),(R u108 Z3111 108),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4048,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1008 82),(R u112 Z2054 112),(R u63 (R u32 Z3268 32) 63)⟩,⟨Z353,(R u18 Z1306 18),Z2294,Z3595⟩,⟨(R Z588 u44 44),Z1534,(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨(R Z750 u31 31),Z1877,(R Z2804 u114 114),Z3932⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4095,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1072 u87 87),(R (R Z2111 u97 97) u121 121),Z3339⟩,⟨(R u1 Z423 1),(R Z1391 u123 123),Z2348,Z3644⟩,⟨Z633,(R u32 (R (R Z1630 u24 24) u31 31) 32),Z2671,Z3858⟩,⟨(R u32 Z794 32),(R u34 Z1916 34),(R u57 Z2922 57),Z3955⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4122,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1121 82),Z2170,Z3469⟩,⟨Z492,Z1440,(R u112 Z2370 112),Z3724⟩,⟨Z657,Z1766,(R (R Z2724 u55 55) u61 61),Z3882⟩,⟨(R u82 (R u65 Z859 65) 82),Z1969,Z3003,Z3977⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4157,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1247,(R u112 (R u108 Z2255 108) 112),Z3539⟩,⟨Z531,(R Z1498 u125 125),(R u57 Z2499 57),Z3787⟩,⟨Z700,(R u98 Z1826 98),Z2768,Z3910⟩,⟨Z926,Z2021,Z3194,Z4008⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
