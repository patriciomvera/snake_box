import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2400952 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 936862535504150670) (lf 13825064976) (lf 9518817198302440800262)) (node (lf 10403111055) (lf 120960373571738) (lf 128654538260526) (lf 10403111055)) (node (lf 62126769446959) (lf 132507057873069) (lf 133055269191766) (lf 62126769446959)) (node (lf 1630403) (lf 576527280542384216) (lf 1630403) (lf 1630403))) (node (node (lf 11208417415) (lf 1728595) (lf 13825064984) (lf 11208417415)) (node (lf 1876141) (lf 1777873) (lf 136351656640566) (lf 1876141)) (node (lf 16443154611) (lf 7449927759) (lf 136355146301546) (lf 16443154611)) (node (lf 56630687948871) (lf 4722929499901061333084) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 43433863553039) (lf 16443482325) (lf 14362001436) (lf 43433863553039)) (node (lf 15637749927) (lf 495453140528185382) (lf 13825065024) (lf 15637749927)) (node (lf 35737953558553) (lf 549502933931933746) (lf 35737953558553) (lf 35737953558553)) (node (lf 15638077641) (lf 1007711) (lf 15638077641) (lf 15638077641))) (node (node (lf 14228553877) (lf 14430134423) (lf 15436374118) (lf 14228553877)) (node (lf 15906349229) (lf 4501501009324950700106) (lf 16241942642) (lf 15906349229)) (node (lf 12685050028) (lf 136905641074869) (lf 12685050028) (lf 12685050028)) (node (lf 6241787981) (lf 3350935) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 1597575) (lf 1712209) (lf 16107044880) (lf 1597575)) (node (lf 1368227) (lf 1810525) (lf 138550143057966) (lf 1368227)) (node (lf 62126769446929) (lf 139104396091565) (lf 15705350250) (lf 62126769446929)) (node (lf 11953940565911115726914) (lf 16712114409) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 11275411590) (lf 16309199059) (lf 15704342552) (lf 11275411590)) (node (lf 56628540203047) (lf 106994141370980030466244642) (lf 1597498) (lf 56628540203047)) (node (lf 12685058197) (lf 132507057856721) (lf 138554572243056) (lf 12685058197)) (node (lf 118210990497927) (lf 139104664527069) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 11745222791) (lf 52232641470487) (lf 16107044892) (lf 11745222791)) (node (lf 58827831894059) (lf 1044962122311188646) (lf 15704342592) (lf 58827831894059)) (node (lf 136901614297257) (lf 16443662547) (lf 136901614297257) (lf 136901614297257)) (node (lf 1663051) (lf 778303) (lf 1663051) (lf 1663051))) (node (node (lf 14429642899) (lf 66526426882073) (lf 16644333688) (lf 14429642899)) (node (lf 4058562945784431853606) (lf 130307900334283) (lf 117661569302606) (lf 4058562945784431853606)) (node (lf 4228341815) (lf 2040051) (lf 4228341815) (lf 4228341815)) (node (lf 14832771277) (lf 3318163) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 1335443) (lf 14027448525) (lf 229400) (lf 1335443)) (node (lf 10773348927599370633250) (lf 16980353237) (lf 13087719478) (lf 10773348927599370633250)) (node (lf 131953275011240) (lf 9298240007367613317292) (lf 16913309820) (lf 131953275011240)) (node (lf 1679561) (lf 1121530463204868280) (lf 1679561) (lf 1679561))) (node (node (lf 11476787339) (lf 16309182611) (lf 16912449560) (lf 11476787339)) (node (lf 127005875364007) (lf 8929278099347788546210) (lf 1876026) (lf 127005875364007)) (node (lf 279253966913945638) (lf 132506990739664) (lf 279253966913945638) (lf 279253966913945638)) (node (lf 8486430125394151096454) (lf 139104597409980) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 927837190347636870) (lf 423386199232135190) (lf 11678277678) (lf 927837190347636870)) (node (lf 1053937981860438178) (lf 132506789404873) (lf 16912449600) (lf 1053937981860438178)) (node (lf 4501284810151336165402) (lf 68727597867123) (lf 4501284810151336165402) (lf 4501284810151336165402)) (node (lf 15772262603) (lf 8658067521) (lf 15772262603) (lf 15772262603))) (node (node (lf 963870385950048390) (lf 16711885013) (lf 11677466670) (lf 963870385950048390)) (node (lf 97318524510351) (lf 129758144512170) (lf 131955220676686) (lf 97318524510351)) (node (lf 4722659250934311747632) (lf 1990887) (lf 4722659250934311747632) (lf 4722659250934311747632)) (node (lf 1695823) (lf 196624) (lf 1695823) (lf 1695823)))) (node (node (node (lf 9597689991) (lf 16174948559) (lf 475160) (lf 9597689991)) (node (lf 1417385) (lf 6376054863) (lf 126456051843126) (lf 1417385)) (node (lf 819754100241744018) (lf 7584210991) (lf 136354877866086) (lf 819754100241744018)) (node (lf 1876173) (lf 8255332459) (lf 1876173) (lf 1876173))) (node (node (lf 13624500363) (lf 14832804051) (lf 475164) (lf 13624500363)) (node (lf 8486322021408760414342) (lf 1908965) (lf 16241279034) (lf 8486322021408760414342)) (node (lf 12282388647) (lf 1085497268139327664) (lf 12282388647) (lf 12282388647)) (node (lf 14027399367) (lf 1056879) (lf 14027399367) (lf 14027399367))) (node (node (lf 14161436819) (lf 14564384967) (lf 1335360) (lf 14161436819)) (node (lf 12684992683) (lf 8855486620552901755048) (lf 1876163) (lf 12684992683)) (node (lf 35738222026781) (lf 139104664576213) (lf 35738222026781) (lf 35738222026781)) (node (lf 129206509461643) (lf 3162371) (lf 129206509461643) (lf 129206509461643))) (node (node (lf 1269899) (lf 14832787611) (lf 117659421818926) (lf 1269899)) (node (lf 96768768655502) (lf 68727060930667) (lf 15369683030) (lf 96768768655502)) (node (lf 581699) (lf 1892535) (lf 581699) (lf 581699)) (node (lf 114912858300615) (lf 12214255632) (lf 114912858300615) (lf 114912858300615))))) (node (node (node (node (lf 1138823) (lf 114363102478478) (lf 14362001424) (lf 1138823)) (node (lf 10335993998) (lf 14765670554) (lf 131953073193006) (lf 10335993998)) (node (lf 62125695688721) (lf 139104127639757) (lf 136353804124246) (lf 62125695688721)) (node (lf 1663171) (lf 576527280542384184) (lf 1663171) (lf 1663171))) (node (node (lf 13355901063) (lf 63227757764691) (lf 14362001432) (lf 13355901063)) (node (lf 1876149) (lf 14765719760) (lf 138550679928886) (lf 1876149)) (node (lf 12685090997) (lf 7449927727) (lf 138554169589866) (lf 12685090997)) (node (lf 118211393167559) (lf 4722929499901061333052) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 11745222795) (lf 9003002018649834406036) (lf 1875996) (lf 11745222795)) (node (lf 12416589993) (lf 15638257891) (lf 14362001472) (lf 12416589993)) (node (lf 66524816023607) (lf 549502933931802674) (lf 66524816023607) (lf 66524816023607)) (node (lf 14027399305) (lf 1007679) (lf 14027399305) (lf 14027399305))) (node (node (lf 1237015) (lf 14430036119) (lf 15704809578) (lf 1237015)) (node (lf 1433647) (lf 4501501009324950700074) (lf 16643981379) (lf 1433647)) (node (lf 4362592315) (lf 9298276040563618513076) (lf 4362592315) (lf 4362592315)) (node (lf 14027432139) (lf 3178821) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 1204363) (lf 44535523155985) (lf 16241278992) (lf 1204363)) (node (lf 1400995) (lf 1810645) (lf 12214288438) (lf 1400995)) (node (lf 132503030849709) (lf 139104127393965) (lf 16108003440) (lf 132503030849709)) (node (lf 1646787) (lf 16712114393) (lf 1646787) (lf 1646787))) (node (node (lf 13423149193) (lf 14295916691) (lf 16107044888) (lf 13423149193)) (node (lf 100617059377319) (lf 133606435250403) (lf 13825065018) (lf 100617059377319)) (node (lf 16443220149) (lf 132507057856689) (lf 136355683172466) (lf 16443220149)) (node (lf 127008023109831) (lf 139104664527037) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 13892706439) (lf 423386749323591750) (lf 16241279004) (lf 13892706439)) (node (lf 129204361732267) (lf 1908841) (lf 16107044928) (lf 129204361732267)) (node (lf 33539064422427) (lf 16309313747) (lf 33539064422427) (lf 33539064422427)) (node (lf 12175328511995280900106) (lf 576527829895462974) (lf 12175328511995280900106) (lf 12175328511995280900106))) (node (node (lf 12282159239) (lf 14564384981) (lf 16912769148) (lf 12282159239)) (node (lf 4058562945784431853582) (lf 130307900137643) (lf 15369617486) (lf 4058562945784431853582)) (node (lf 4228341807) (lf 2040039) (lf 4228341807) (lf 4228341807)) (node (lf 15906513101) (lf 3309923) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 1597587) (lf 132505178595533) (lf 1335320) (lf 1597587)) (node (lf 1384611) (lf 16980353229) (lf 113261912113206) (lf 1384611)) (node (lf 1466419) (lf 7584211051) (lf 128658296356966) (lf 1466419)) (node (lf 1745097) (lf 8389615731) (lf 1745097) (lf 1745097))) (node (node (lf 13624270987) (lf 8929188018558074372242) (lf 1335324) (lf 13624270987)) (node (lf 127005338427527) (lf 827491) (lf 15435874362) (lf 127005338427527)) (node (lf 279253966913945622) (lf 132506990739632) (lf 279253966913945622) (lf 279253966913945622)) (node (lf 8486466154191170060422) (lf 139104597278908) (lf 8486466154191170060422) (lf 8486466154191170060422))) (node (node (lf 14161207443) (lf 119311441748167) (lf 12215148598) (lf 14161207443)) (node (lf 1053936882281627786) (lf 132506789404841) (lf 13826023502) (lf 1053936882281627786)) (node (lf 4501275802401721630746) (lf 68727597867093) (lf 4501275802401721630746) (lf 4501275802401721630746)) (node (lf 13758980235) (lf 8658034801) (lf 13758980235) (lf 13758980235))) (node (node (lf 48932092846103) (lf 16711885001) (lf 11677491246) (lf 48932092846103)) (node (lf 97318524477583) (lf 129758144315562) (lf 133054732320846) (lf 97318524477583)) (node (lf 576496490592567352) (lf 1990871) (lf 576496490592567352) (lf 576496490592567352)) (node (lf 4058707078566841499718) (lf 229392) (lf 4058707078566841499718) (lf 4058707078566841499718)))) (node (node (node (lf 11208302727) (lf 16174948557) (lf 524312) (lf 11208302727)) (node (lf 1482921) (lf 14832836817) (lf 128655075131446) (lf 1482921)) (node (lf 1089970077883973778) (lf 7449960551) (lf 138553901154406) (lf 1089970077883973778)) (node (lf 1876181) (lf 8255332411) (lf 1876181) (lf 1876181))) (node (node (lf 11543879818) (lf 16443416787) (lf 524316) (lf 11543879818)) (node (lf 8486322024707295297670) (lf 1941733) (lf 16643981370) (lf 8486322024707295297670)) (node (lf 12282290327) (lf 1990771) (lf 12282290327) (lf 12282290327)) (node (lf 14564270279) (lf 1056863) (lf 14564270279) (lf 14564270279))) (node (node (lf 7748434236364146507923) (lf 119311441649815) (lf 1597603) (lf 7748434236364146507923)) (node (lf 15906218155) (lf 9150634525732254580904) (lf 15436636262) (lf 15906218155)) (node (lf 68723839311931) (lf 139104664576181) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772246155) (lf 3326211) (lf 15772246155) (lf 15772246155))) (node (node (lf 1269911) (lf 14832722075) (lf 11677769774) (lf 1269911)) (node (lf 96218677297294) (lf 68727060930637) (lf 126458199326806) (lf 96218677297294)) (node (lf 614467) (lf 1761463) (lf 614467) (lf 614467)) (node (lf 114912858300559) (lf 475152) (lf 114912858300559) (lf 114912858300559))))) (node (node (node (node (lf 1204359) (lf 114363102445710) (lf 1875984) (lf 1204359)) (node (lf 417827) (lf 14765605018) (lf 133052584837166) (lf 417827)) (node (lf 35737416605713) (lf 139104127639725) (lf 138552827412566) (lf 35737416605713)) (node (lf 1728707) (lf 576527280542253112) (lf 1728707) (lf 1728707))) (node (node (lf 13356032135) (lf 63227757748243) (lf 1875992) (lf 13356032135)) (node (lf 1026919682631073954) (lf 1859683) (lf 524346) (lf 1026919682631073954)) (node (lf 12416622741) (lf 7449731119) (lf 133057014022256) (lf 12416622741)) (node (lf 127007486189767) (lf 4722929499901061201980) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 13892706443) (lf 1761367) (lf 15435874332) (lf 13892706443)) (node (lf 15637815465) (lf 15638257831) (lf 1876032) (lf 15637815465)) (node (lf 66524279136281) (lf 549502383035138098) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638143177) (lf 909407) (lf 15638143177) (lf 15638143177))) (node (node (lf 47832447000599) (lf 972895731106496662) (lf 16107462768) (lf 47832447000599)) (node (lf 26941189349415) (lf 4501501009324950503466) (lf 16644595832) (lf 26941189349415)) (node (lf 4362592311) (lf 9150688575524852891828) (lf 4362592311) (lf 4362592311)) (node (lf 14832738507) (lf 3293509) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 1335435) (lf 44535523123217) (lf 16643981328) (lf 1335435)) (node (lf 1466531) (lf 1810637) (lf 12214337590) (lf 1466531)) (node (lf 132503030849705) (lf 8855504637150434525356) (lf 16242221170) (lf 132503030849705)) (node (lf 1679555) (lf 16712114361) (lf 1679555) (lf 1679555))) (node (node (lf 5033287691) (lf 16309215443) (lf 16241279000) (lf 5033287691)) (node (lf 96218610196615) (lf 8634112179769926238370) (lf 14362001466) (lf 96218610196615)) (node (lf 16443154581) (lf 132507057660081) (lf 138554706460786) (lf 16443154581)) (node (lf 118211393151111) (lf 139104127525053) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 113811198697607) (lf 423386749323591702) (lf 16643981340) (lf 113811198697607)) (node (lf 129204361715851) (lf 66528037642343) (lf 16241279040) (lf 129204361715851)) (node (lf 4501284810151336230954) (lf 1099011914909499570) (lf 4501284810151336230954) (lf 4501284810151336230954)) (node (lf 13893214411) (lf 8658067577) (lf 13893214411) (lf 13893214411))) (node (node (lf 14429642887) (lf 14564384969) (lf 100067235512366) (lf 14429642887)) (node (lf 4058562945784431820814) (lf 129207851638955) (lf 126457662455886) (lf 4058562945784431820814)) (node (lf 4228309039) (lf 2040023) (lf 4228309039) (lf 4228309039)) (node (lf 15906611405) (lf 3342709) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 873787397950750854) (lf 14027448521) (lf 11677319192) (lf 873787397950750854)) (node (lf 1417379) (lf 16980353237) (lf 117659958689846) (lf 1417379)) (node (lf 63225878470707) (lf 7584211047) (lf 131956831289446) (lf 63225878470707)) (node (lf 1876169) (lf 8389615723) (lf 1876169) (lf 1876169))) (node (node (lf 11476885643) (lf 1744981) (lf 11677319196) (lf 11476885643)) (node (lf 6715398561535624495238) (lf 958565) (lf 15704342586) (lf 6715398561535624495238)) (node (lf 279253966913847318) (lf 132506990543024) (lf 279253966913847318) (lf 279253966913847318)) (node (lf 8486466157489704943750) (lf 139104060407996) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 12013756563) (lf 14564384979) (lf 475171) (lf 12013756563)) (node (lf 1053937981793255562) (lf 136905372803273) (lf 14362001475) (lf 1053937981793255562)) (node (lf 4501284809600976371738) (lf 112434676557187076642734132) (lf 4501284809600976371738) (lf 4501284809600976371738)) (node (lf 15772278987) (lf 8658034753) (lf 15772278987) (lf 15772278987))) (node (node (lf 1269787) (lf 1117012018962530504) (lf 13087653934) (lf 1269787)) (node (lf 96768768688294) (lf 129207784521898) (lf 136353267253326) (lf 96768768688294)) (node (lf 576496490592567344) (lf 1990839) (lf 576496490592567344) (lf 576496490592567344)) (node (lf 4058707078566841466894) (lf 1335312) (lf 4058707078566841466894) (lf 4058707078566841466894)))) (node (node (node (lf 11208351879) (lf 16174948553) (lf 548888) (lf 11208351879)) (node (lf 1876137) (lf 1810649) (lf 131953610063926) (lf 1876137)) (node (lf 7852171315) (lf 7449960527) (lf 131957099724906) (lf 7852171315)) (node (lf 1026937276964864194) (lf 8255266875) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 1171471) (lf 14832836821) (lf 1597468) (lf 1171471)) (node (lf 11879653543) (lf 2007269) (lf 16912449594) (lf 11879653543)) (node (lf 828762948696850582) (lf 67627817787443) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15638012103) (lf 1056831) (lf 15638012103) (lf 15638012103))) (node (node (lf 117110136283283) (lf 14430134471) (lf 13825761358) (lf 117110136283283)) (node (lf 12685025453) (lf 9150666052578913616040) (lf 15705071722) (lf 12685025453)) (node (lf 68723570860061) (lf 139104933028053) (lf 68723570860061) (lf 68723570860061)) (node (lf 8634004080183119200394) (lf 3350935) (lf 8634004080183119200394) (lf 8634004080183119200394))) (node (node (lf 1269903) (lf 14161633435) (lf 15369355310) (lf 1269903)) (node (lf 1450033) (lf 139104396091627) (lf 128657222615126) (lf 1450033)) (node (lf 680003) (lf 1117025763931635894) (lf 680003) (lf 680003)) (node (lf 113813078204559) (lf 524304) (lf 113813078204559) (lf 113813078204559))))) (node (node (node (node (lf 1335431) (lf 113813011087502) (lf 15704342544) (lf 1335431)) (node (lf 811043) (lf 14094516378) (lf 136351119769646) (lf 811043)) (node (lf 35737416572945) (lf 139104396091597) (lf 15436914790) (lf 35737416572945)) (node (lf 1859779) (lf 576527279736946744) (lf 1859779) (lf 1859779))) (node (node (lf 7305658333200028598407) (lf 14430150867) (lf 15435874328) (lf 7305658333200028598407)) (node (lf 1368103) (lf 63229100089443) (lf 548922) (lf 1368103)) (node (lf 16443187381) (lf 1974385) (lf 136355548954736) (lf 16443187381)) (node (lf 113812943986823) (lf 4722929499900524331068) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 113811198697611) (lf 48934106587207) (lf 15704342556) (lf 113811198697611)) (node (lf 1400875) (lf 15503777959) (lf 15435874368) (lf 1400875)) (node (lf 66524816023577) (lf 16443662563) (lf 66524816023577) (lf 66524816023577)) (node (lf 8560262142083443769480) (lf 909375) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 12282159251) (lf 1777753) (lf 16241680498) (lf 12282159251)) (node (lf 61026184060967) (lf 4501501008774590709802) (lf 16913031292) (lf 61026184060967)) (node (lf 4362592303) (lf 9298262528114529304756) (lf 4362592303) (lf 4362592303)) (node (lf 15906480331) (lf 3342667) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 1597579) (lf 62127843434513) (lf 16912449552) (lf 1597579)) (node (lf 1859747) (lf 2072797) (lf 12214362166) (lf 1859747)) (node (lf 97318457409704) (lf 9298226494919463764140) (lf 16644874360) (lf 97318457409704)) (node (lf 1745091) (lf 136905641238745) (lf 1745091) (lf 1745091))) (node (node (lf 10403045515) (lf 14430134419) (lf 16643981336) (lf 10403045515)) (node (lf 100617059360903) (lf 8929260084949279064226) (lf 827450) (lf 100617059360903)) (node (lf 1499191) (lf 132506789224625) (lf 138555109113976) (lf 1499191)) (node (lf 127007486173319) (lf 139104597410012) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 13892968591) (lf 423386749323493398) (lf 16912449564) (lf 13892968591)) (node (lf 783720904639398026) (lf 136905372803303) (lf 16643981376) (lf 783720904639398026)) (node (lf 4501284810151336230938) (lf 2007157) (lf 4501284810151336230938) (lf 4501284810151336230938)) (node (lf 129206509478091) (lf 8658067569) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 14429905047) (lf 16711885015) (lf 11677417518) (lf 14429905047)) (node (lf 4058562945234340462606) (lf 129758144512202) (lf 128656685744206) (lf 4058562945234340462606)) (node (lf 292768064666533936) (lf 2039991) (lf 292768064666533936) (lf 292768064666533936)) (node (lf 8707854109071898132620) (lf 3187075) (lf 8707854109071898132620) (lf 8707854109071898132620)))) (node (node (node (lf 1105927) (lf 132505178595529) (lf 12214255640) (lf 1105927)) (node (lf 1482915) (lf 16980353229) (lf 15369420854) (lf 1482915)) (node (lf 100617462112403) (lf 7584211023) (lf 133056342933606) (lf 100617462112403)) (node (lf 1745101) (lf 8389615675) (lf 1745101) (lf 1745101))) (node (node (lf 13624369291) (lf 14564368595) (lf 12214255644) (lf 13624369291)) (node (lf 8486285992611741450374) (lf 1876195) (lf 16107044922) (lf 8486285992611741450374)) (node (lf 279253416822489110) (lf 132506722107568) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 1646665) (lf 1056891) (lf 1646665) (lf 1646665))) (node (node (lf 14161240211) (lf 119311441748119) (lf 1335354) (lf 14161240211)) (node (lf 11879686315) (lf 136905372803241) (lf 14362894422) (lf 11879686315)) (node (lf 1548349) (lf 139104933028083) (lf 1548349) (lf 1548349)) (node (lf 13893197963) (lf 8657969217) (lf 13893197963) (lf 13893197963))) (node (node (lf 1269907) (lf 14832787659) (lf 113261375242286) (lf 1269907)) (node (lf 96768768688270) (lf 1941613) (lf 138552290541646) (lf 96768768688270)) (node (lf 576496490592534576) (lf 1892567) (lf 576496490592534576) (lf 576496490592534576)) (node (lf 4058707078016750108686) (lf 11677319184) (lf 4058707078016750108686) (lf 4058707078016750108686)))) (node (node (node (lf 13355835527) (lf 1080978823360118984) (lf 1597464) (lf 13355835527)) (node (lf 1482925) (lf 1810641) (lf 133053121708086) (lf 1482925)) (node (lf 12685058227) (lf 7449960495) (lf 133056611369066) (lf 12685058227)) (node (lf 1630279) (lf 2072701) (lf 1630279) (lf 1630279))) (node (node (lf 43431850270731) (lf 16443449557) (lf 13825064988) (lf 43431850270731)) (node (lf 12416524455) (lf 495453140528414790) (lf 1597504) (lf 12416524455)) (node (lf 1515577) (lf 549502933931933778) (lf 1515577) (lf 1515577)) (node (lf 14564335817) (lf 1007727) (lf 14564335817) (lf 14564335817))) (node (node (lf 12080816274) (lf 118211661586583) (lf 14362632278) (lf 12080816274)) (node (lf 15906250925) (lf 1925227) (lf 16107724912) (lf 15906250925)) (node (lf 68723839311901) (lf 139104933028021) (lf 68723839311901) (lf 68723839311901)) (node (lf 6241755211) (lf 3326245) (lf 6241755211) (lf 6241755211))) (node (node (lf 1237135) (lf 14765670602) (lf 126455514972206) (lf 1237135)) (node (lf 35737416622097) (lf 132507057873101) (lf 131955757547606) (lf 35737416622097)) (node (lf 811075) (lf 70926621122649) (lf 811075) (lf 811075)) (node (lf 114363102478534) (lf 1597456) (lf 114363102478534) (lf 114363102478534))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c6081810908e1 0x14c41fb810107f9 0x14ce18b81f28a63 0x14d618a831709d9) (w 0x80a29bc1bf0339 0x11fa29cc2070372 0x120a29dc5150632 0x14ee29d83150646)) (q (w 0x5da29ec0ff02ed 0xb341c0453f8212 0x59c0b2846c8a83 0x15160a381768a87) (w 0x4c22a3c3150795 0x9fa2a4c1650286 0x61c177454b83aa 0x78c29b454d8306))) (q (q (w 0x4040bb454f840a 0x154e0ac84488aa3 0x122a2aac2310029 0x14522abc16302ca) (w 0x81a2acc3130636 0x324075454f8a9e 0x59c0b1846e8ab7 0x157e03780828abb)) (q (w 0xe1a2b0c15b02e1 0x84c0ce4563859a 0x5ca2b2c1b90362 0xa3c268456782b6) (w 0x15ae17e83308ad3 0xbba2b6c2190661 0x117c00a456f85fa 0x13c249457189ae)))) (q (q (q (w 0x58c0ba457388da 0x11ac27380148aeb 0x12fc22c80148aef 0x12a422b80148af3) (w 0xa3410a819c88af 0xa5c14a819c8af7 0x15fe0eb84c08afb 0x160614981cd0509)) (q (w 0x13042c1c2110339 0x1e400a4585898a 0x135c22f858780ee 0x61413f45898532) (w 0xaf41d7458b8306 0x114c00a458d8576 0x13c04144538922 0x1646145819c8b1f))) (q (q (w 0xe922c9c04f01ed 0x117c05245958726 0xaf41d8445f89f2 0x11ac05245978576) (w 0xf741ef446b8a22 0x14c14140918122 0x1304022857887bb 0x16660b6847087bf)) (q (w 0x166e260848d009e 0x166c0b381650ae5 0xf441e684ce8b37 0x167e1ea85028b3b) (w 0x168627b82190a51 0x168e1e983d7099d 0x137a2d2c1810365 0x9fa2d3c4db062a))))) (q (q (q (q (w 0x2c407d45a983ae 0x56c0ac844e8b57 0x16be1c983ca8b5b 0x16c625981590889) (w 0x16ce22581590971 0x16d621a815f0911 0x522dbc3250981 0xf7a2dcc45108ea)) (q (w 0x13ea2c4c58900ee 0x52274c4e90642 0xcda22ec4d308ba 0x22405b45658aca) (w 0xccc0e082da816f 0xc5428e45bb866a 0x71419b45bd8636 0xc7c24145bf837e))) (q (q (w 0xc4c24045c18a3a 0xac22e0c5c10632 0x170e007803705e6 0x171606c80e105e5) (w 0x171e15d81eb0621 0x8122e4c3510709 0x57c0b945cb835e 0xf241dd853c8b9b)) (q (w 0x174613483848b9f 0x43a0a7c115029d 0x61413245d38186 0xbe41d045d58302) (w 0xf0408a83408baf 0x17660d682068683 0x522edc2f905c9 0xc3a2eec06d00d2)))) (q (q (q (w 0xccc10985df8576 0xeec2b145e1866e 0x17960ae81508bc7 0x179e1e483bb02ed) (w 0xf241e280c901dd 0xf661f783d881df 0xf041a182490265 0x72417042498792)) (q (w 0x17a60af817487df 0x17ae24a83750a01 0x17ac1bd8373093d 0xf1407f80ea8bd7) (w 0x5742ca45ed8792 0x17c60dc85a48bdf 0x1c4103820306f2 0x17ce001800b03ae))) (q (q (w 0x17d603580670029 0x20a2fbc2f9074d 0x8c10245f38be6 0x17ee1a783a28bf3) (w 0xf7603b83dd0105 0x4d22f9c0790be5 0x17c410145fd828a 0x17fe0eb85f1840e)) (q (w 0x15d2300c0d701a5 0x55c0b946038776 0x3ec30080f88c0b 0xf241dd85668c03) (w 0x4ca303c1410acf 0x3f40bb46098226 0x22404580fa8c17 0x10ba300c6010c1b)))))) (q (q (q (q (q (w 0xb9a307c1410286 0x3242434611854e 0x50c23846138976 0xe4143461588da) (w 0x18660a283848c2f 0xc4430dc2170339 0x97411381ed03fe 0x176230ec287050a)) (q (w 0xadc15745d9809e 0xdc17a461f811e 0xcb407c4621806a 0x171e06d80cf0b8e) (w 0xbba311c1d5040d 0x18722e3c2f50b8e 0x75417a82ef01b6 0x18761bb83730c3e))) (q (q (w 0x1896018803305e9 0x189e08a83510491 0xbc2314c14302ed 0x31c07d462b85fa) (w 0xf040988155014e 0x9407c462d8792 0x18c60ac81728c5f 0x4c2319c3c90776)) (q (w 0x55c1d94635822a 0x18e617e83ae8c6f 0x33c1d680350509 0xd121d6c2f505de) (w 0xda4157463b822a 0xde4157463d86d6 0x161c143463f86ea 0x190e12e81a90c83)))) (q (q (q (w 0x191613c82610105 0x71a323c23f06c9 0x45409946498596 0x3be05480ee8c97) (w 0x19361da812b075d 0x193e06d80df01ed 0xed406c80dd01ed 0x2f407b464f8c9e)) (q (w 0x2f401080b88ca3 0x3ea329c0f701f6 0x16e232ac601006a 0xb9232bc0150c1a) (w 0x8a413f46598192 0xd241d7465b8522 0x67414981eb04fe 0x47c08c465d8cb6))) (q (q (w 0x197e1ba83b3069a 0xd32330c23b0465 0x812331c371055a 0xcb41864665842e) (w 0x19a605382c88ccf 0xb9e1e283c105cd 0xed2335c15702e9 0x614143466d8482)) (q (w 0xa2c2bd466f8306 0x19c610c82a28af7 0x19ce025804f0b71 0x115a33ac1d5050d) (w 0xeec29f467780ee 0xcdc265453f8792 0x11c2081c1030596 0x3fc2044679809e))))) (q (q (q (q (w 0x9a41c3467b8906 0x38c080867a8cfb 0x19ee298867a8cff 0x194267836d0985) (w 0xf240988137028a 0x15c03c85788263 0xbd2340c27f050a 0x8c404c861f019e)) (q (w 0x16241ef80b7050e 0x694101804f008a 0xa2c146819d042a 0x131425f80250d02) (w 0xa6426081d508b2 0x164434046838986 0x7fc02582150422 0x12fc0ea8683040e))) (q (q (w 0x130c14c84c1098a 0x67410a81fe8d07 0x12fc340828b051a 0x130c14c84c1098a) (w 0x3a606480e88d0b 0x1304342804b040d 0x132a342c4c30532 0x1a1e17b82f90662)) (q (w 0xd4413485410995 0x2f426684cf0bc2 0x2dc118836f0132 0xeec02783df0176) (w 0xa3c2b482870d06 0x106c0d284c7037a 0xa14145828d033a 0x116434280250b0e)))) (q (q (q (w 0xa6426084c5097e 0x67410a82030986 0x161c142828b051a 0x130c14c84c1004a) (w 0x131422c84bf0d0a 0x1a1629880ec8bc3 0xf14238853101d1 0x4ac05240e98792)) (q (w 0x134432783af076a 0x116426282f705f2 0x34c08880f68d13 0x1a360a284ce8d17) (w 0x1344121815d0bf5 0x1a2c04f864f00be 0x132c07480ad0d12 0x85410c82a1033a))) (q (q (w 0x12fc1e083bb040a 0x13240538459098a 0x13040e681d70d06 0x9ec01280050532) (w 0x129421d85e104fa 0x17e01084c30106 0x2e4329809901a5 0xa7c10282c70176)) (q (w 0x20c02980670506 0x12fc02f8587002a 0x17840eb868308b2 0x17e26182990982) (w 0xcdc074c6850995 0x2ec05a82c5017a 0x29c22c83c9078a 0x19e4025804f007a))))))) (q (q (q (q (q (q (w 0xa64260805f03f6 0xb9a05dc5e10986 0x131c25282a70192 0x2ec1ba8379099a) (w 0x19e40e486830992 0xa64260805f0bc2 0x84041405f8986 0x7340ce40bb8096)) (q (w 0x20a173c26b04da 0xdec02f45e184fa 0x12fc10a85848bf7 0xa340ce45858982) (w 0x1a16146827e8d07 0x80a344c15d0875 0x12c1ef468b809e 0x45409843df8982))) (q (q (w 0x1a3e26684a50836 0x442348c0770105 0xdcc3474693813e 0x29c02f85fb091a) (w 0x2a4316847080bf 0x12940a281150262 0x123404180750836 0x133c1b984cd06f6)) (q (w 0x4c61bb84c706da 0x5841da85db09a1 0x132c04c809b061a 0x9c10a82190056) (w 0x13141e283c1040a 0x132423880c900be 0x31416d402b894a 0x17922edc331066a)))) (q (q (q (w 0xb922f2c3c90782 0x179426883af05ee 0x7e40ce82a3047e 0x11c4064802b034e) (w 0x73425284c90c02 0x161c13d843b03aa 0x20c2608075006e 0xf0409884c30532)) (q (w 0x116426284bf078a 0x672015c1c900be 0x582098c26b04da 0x86419a45fb81ba) (w 0x1a3e139819c8c5b 0x123234ac13104c9 0x198c09e84cd022a 0x16c030812d024a))) (q (q (w 0x3240ae814d0226 0x131425f83c90782 0x15a4264805f08b2 0x9ec0ea84a50876) (w 0x9dc1ef86790516 0x131a030c1f10056 0x6740e282c90c22 0x155411584cd0562)) (q (w 0x11641e283c10506 0x7f401981c900be 0xf7c02581d50992 0x734151807d03e2) (w 0x7ec03084bf098a 0x16414140618056 0x18406484a4825b 0xac0ea84c90cf2))))) (q (q (q (q (w 0x15560f2828280c3 0xcc41d0c2f70741 0x5141c182cd0996 0xa242b4841b06a2) (w 0x6c414181b9037a 0xeec12e801f0b0e 0xac22c84bf0782 0xdcc266837b091a)) (q (w 0xddc263836d099e 0x18426082990986 0x79413b86948363 0x184403e82828c23) (w 0x87405480e88cc7 0x78c024819d08e2 0x89c11782a30af2 0x6c4308866304aa))) (q (q (w 0xdec1bb848d098e 0x18426082990986 0xf14015803d0066 0xae26284bf0792) (w 0x70c340807d004d 0x4c40ce82a3050a 0xac02f84c5097e 0x11c402080ee804f)) (q (w 0x1f403c84a50c02 0x7ac17783fd0992 0x1234263861f0b0a 0xddc12a82a3050a) (w 0x89c02f84bf06f6 0x89c013802b045a 0xf7a013c02b04fe 0x7fc10385850456)))) (q (q (q (w 0xa6413f80618982 0x9e01580270986 0xd441a181150949 0xdb4266848d099e) (w 0x1a54110822d06f6 0x12fc1e08569051a 0x7fa074c027098a 0xa64260828b0b0a)) (q (w 0xac01380e90986 0x3a606485e4804f 0x40a077c28b0d05 0xf1407682c101fa) (w 0x190c07740ed8792 0x131425f82990986 0x40e013802b08b2 0x131c24680a901d9))) (q (q (w 0x3b60cf81ab06f6 0x132a0d5c15d0949 0xbbc19884c905f2 0x187c0d583a705ee) (w 0x8c40ce81bd034a 0xa1c145828d0876 0xff407685890ad2 0xeec34583df08e2)) (q (w 0xa2426284bf0782 0x1304101801f007a 0x3b6013802b0206 0x1304101801f0d01) (w 0xa8c12c84c30532 0x3b6013802b01da 0x132432a80e908e1 0x17c22c839f0b8e)))))) (q (q (q (q (q (w 0x3e2074c4a500ea 0xc3404d83ad0222 0xebc1d980e102c2 0x8a430f80e909a2) (w 0x10ec10882190476 0x13042c283df035e 0x130c14c868100f2 0x9fc142825d00ae)) (q (w 0x17c22c84c5097e 0xae07680270056 0x6e401581e90b21 0x9c26284bf01da) (w 0xae0ed8286804f 0x12fc2ee806d0b0e 0x3a6013826108b2 0x1292076c1d503fd))) (q (q (w 0x12342b483510682 0xa9c1b684cf06f6 0xdcc2668377098e 0x132403685870506) (w 0x98422c84bf01d2 0x1ec01340e9804e 0x6ac34383a68207 0xeec03f8205037a)) (q (w 0x9c0ea84c90782 0x6742c285690512 0xa6426081cd0516 0xa0c21d84c5097e) (w 0x40e07484c30206 0x1294300865908e1 0x81410c84cb05f2 0x72402f83c50782)))) (q (q (q (w 0x8c1ef81d50992 0x17d4081805300e2 0x130c14c84c103ae 0x9c07484bf08b2) (w 0xecc070830c80bf 0x864268823b075e 0x8c102805f0b0a 0x14c13b807107be)) (q (w 0x7340eb85f50206 0x116426284bf03aa 0x130c14c84c1004e 0x8c030405f81d2) (w 0xa6402f868104fe 0x18601380e90986 0x9c02983df0405 0x1304030828b0b0a))) (q (q (w 0x17c07484c30532 0x20401182008207 0x40c14341ab8b0e 0x18414585850356) (w 0x13040138459097e 0x17c07484c30532 0x17e10a8582804f 0x6041438081040d)) (q (w 0xf241e2855a80c3 0x3a602782068103 0x52081c21903fd 0xf8a0d5c41f0826) (w 0x6c60c4800107b2 0x672049c0930029 0xa6427541c3843a 0xa642b8425989f2))))) (q (q (q (q (w 0x8fc1d7425d88ba 0x100c14c84008583 0x11dc14c84788683 0x13fc14c84f08687) (w 0xd5e1ab83ae875b 0x1860c1818500c1 0x15d2156c2b70559 0xa3c1d943d982b2)) (q (w 0xf8e2aa828687bf 0xabe1b98377055d 0xa0c13f803703b9 0x11661e885cc8827) (w 0xc3a2aac3d502e5 0xf5c1e5430f83da 0x3f416583368ab7 0x160e0a38177070e))) (q (q (w 0x70a2c3c2710d1d 0x37c18741c38436 0x3ea187c3370662 0xbc10145898ca2) (w 0x14c40bb45c7806e 0x177618182ee8b9b 0x76c17a45e5839e 0x190e031824e8beb)) (q (w 0xf3424182fd0911 0xb2c15f465187a6 0x2de05e80b68cb3 0xf2a331c3210795) (w 0xb3415f4679872e 0x1a0623f84830a76 0xa8a343c0450105 0x1144320468f843e)))) (q (q (q (w 0x6840f9464188ea 0x1a5e10c84770642 0x11c234cc4590869 0x5a433c45838b06) (w 0x9a420a467988de 0x1a761a186788d37 0xd6414180550699 0xc8434e84890522)) (q (w 0x7540ed8477002a 0xba41ba837308da 0x11fc23a84510c82 0x1a040d084768c83) (w 0x80c00f81fe8d3b 0x186613486188d3f 0xc84350c6790911 0x75423b834308fe))) (q (q (w 0x11b41ac824104fe 0x1a7a351c37306ea 0x16d42aa46a58432 0x1aa60ae846e8d4f) (w 0x1aa41d3839708dd 0x196c1448489086a 0xc4232dc2f704fe 0xa2c08c865f013e)) (q (w 0xdd40cb847d08a2 0x19e42364451869a 0x114417e86a08cbf 0x75423b83430642) (w 0x11b4351865b05d2 0x1904002837506e6 0x121a174c37108fe 0xba6174865106d2)))))))) (q (q (q (q (q (q (q (w 0x6ce0ff869f0365 0x11c2228c26f0545 0x79c13f46418aba 0xba40ce865183da) (w 0x92a174c47d08ea 0x7ac151465b8342 0x8a40ce467983da 0xd0c34d865a8d43)) (q (w 0x79c0f581b308ee 0x121c23c847f08ea 0x88423a847d0d42 0xda41b9837105d2) (w 0x196e0b4846e85d3 0xf3c244857d06ad 0x6ca1abc47508fa 0x1a8e0ce805f039e))) (q (q (w 0x622342c1d10d09 0xf4c1c0418987ca 0x196419843e5859a 0x1aa60d082be8cb3) (w 0xeba340c1a10d01 0x1a0423f46ab8522 0x1ab6145854a8d03 0x1224357c3590d55)) (q (w 0xdd432f46b1879a 0xc8417486ab0912 0x197e356847f08ee 0x1a72359c1c30bb5) (w 0x9fc15281e90366 0x11fc23a81d105de 0x7a413f42a588f2 0x67415285db03c6)))) (q (q (q (w 0xba423a847d0cbe 0xa961b4848706e6 0x11f41a186ad0d45 0x1a6c2a0465f88ea) (w 0x121c23c847f0906 0x197c152834f06d2 0x82434b469d86e6 0x11fc23e869d0bb6)) (q (w 0xbbc0e4836908f2 0xdcc32f82a5068e 0x1acc24142a585d2 0x121c15283d30d62) (w 0xba423a847d06d2 0xb3c19842a586e2 0x197e0a38554868f 0xd5e1ab83d3090d))) (q (q (w 0xab230fc1870c3d 0x23408d42ad811e 0x2d604480b48237 0xd9a1b2c2bd06c9) (w 0x23c1584367857a 0x6d60c081b48563 0x342067c08b019d 0x22c06940d18116)) (q (w 0x8ce0c2823281a7 0xd8a05cc0890171 0x23408c4363857a 0x35604580d48233) (w 0x772186c2bb0619 0xae416c41dd8306 0xb7615c82dc85b3 0xb6a188c2bb0621))))) (q (q (q (q (w 0x11433942db8572 0x19860c286608ce7 0x18f2323c2bd0c8d 0x23c31f463d811e) (w 0xabe04782ae8c7f 0x72a32dc16d0cb5 0xad41aa417b82f6 0x21e04382a88397)) (q (w 0x1582154c2bb0ccd 0x1834329435582c6 0x17ce02285f28ac3 0x170a306c66f0c39) (w 0x5a409b45c3811e 0x18460c186108c3b 0x16ba2b2c1810ac9 0xf6c000465387a2))) (q (q (w 0x6261f481888003 0x52000c3e10001 0x25c00a40898112 0x23e0478014812f) (w 0x52045c08b0029 0x25400a408d811a 0xf6e2308014812b 0x521f0c4670029)) (q (w 0x10cc00a43e988ca 0x118623480148867 0x52231c4630029 0x1c052401587ea) (w 0x3600680a4800f 0x292008c0110149 0x5fc04340a588b6 0xadc15840878566)))) (q (q (q (w 0xace0c3863c8563 0xaba1fac1870c7d 0x61c04742af830e 0x29626c80a4811f) (w 0xf6a154c1eb0551 0x13841f043db89b6 0xfa626f83e887c3 0x1182219c43d0865)) (q (w 0x1374231443d89ca 0x561ff801488b7 0x170a1aac3d106a9 0x150c23843ff806a) (w 0x11f423a86a088c3 0x7441774463854a 0xba4231834b08cb 0xc6c1e542a5854a))) (q (q (w 0x26416d833685d3 0x176c1a5c5df01be 0x119e0a3863288c7 0x11a60b986370911) (w 0x10522e1c15b0ae9 0x9d415146378cbe 0x86c1ab84828c7b 0x7340d9435783d6)) (q (w 0x18542e684708c7f 0x121c1ba82190906 0x19430445cd86d2 0x185411f8415069a) (w 0x11e415685cd0546 0x104c1b4848706e6 0xa2c114865b054a 0x11b423a847d033a)))))) (q (q (q (q (q (w 0xf5423845cd86ea 0xda424385cd0c13 0x196e18385da8b9b 0xf341e984890906) (w 0xda4243847d06ae 0xe541e543578b9a 0x84432e83430912 0xc6c23e847503c6)) (q (w 0x11841b982a50902 0xd5c146863d06ea 0xdcc1b485cd032e 0x17041e542a588fe) (w 0x173618e83ca86af 0xcc419b80df0bbd 0xecc070830c8bbf 0x5d2333c6ab0cbb))) (q (q (w 0x11c234bc5310b6a 0x182c19a469d8aea 0x4400385b88c17 0x18c423746a1801a) (w 0x5cc0ad846e8d63 0x78c13f46b3828e 0x1ade11886728d6b 0xa9235cc3d708e1)) (q (w 0xa9c19f42a586e2 0x1aa618d86a88d77 0x164623a847d0b21 0xc4235ec23b0765) (w 0x1b0617a86bf81b6 0xc5c1e546c385de 0x1b1e00e80888d8b 0x158a364c1470b91)))) (q (q (q (w 0x1b242344563828e 0xd441f24469828e 0x1b36110824a8d97 0xd5a170c2a705c1) (w 0x152c367c4810732 0x1a3e2c8868e8da3 0x1a3c0fc807b0d29 0x674113827f0506)) (q (w 0x1644151847508fa 0x1b4e1cc83ca8d2b 0x92c186819f0c45 0x12241ef83af01c2) (w 0x19cc23885310bd2 0x88411d822b086a 0x11e434d868f0da2 0x11d423e819d0d2a))) (q (q (w 0x120c15284850b22 0x171c34f85b88bd3 0x17a4243468f84fa 0x16d431b45e98c82) (w 0x55c31b4695873e 0x1a5424482fd076a 0x19c423a841308e2 0x9a423446378b22)) (q (w 0x18dc11d8471082a 0x121423a847d033a 0x11c2234c591054a 0xdec30a84350d62) (w 0x121c2f4846908f2 0xe6c1e544698c82 0x181630283de8bd3 0x11c40a386b30912))))) (q (q (q (q (w 0x1904234823f082a 0x121c23a847d033a 0x11c4233846e88d3 0x14fa233c435082a) (w 0x119c2344637828e 0xd442444467890e 0x1a560af865e88d3 0x118234dc6c50905)) (q (w 0xeba230c46706de 0x1ac61ae865d8cba 0x9fa359c35d075d 0x9440f982210392) (w 0xc840d0841500ca 0x9c4151820908ee 0xdbc236836b08fe 0x1b0a362c36d08f2))) (q (q (w 0x188406746c383aa 0xc340ea828505ea 0xd741d983af01c2 0x19c429d85af0912) (w 0x11841b582b30d8a 0x9c42c882a5090a 0x11d423e819d08ce 0x16be2e6848088c3)) (q (w 0x14fa2e6c36d0685 0x11b420a84710282 0x19c424183f706de 0x119c13884610b9a) (w 0x11f423a819d0b22 0x118609583b487ef 0xebc1da812b06c9 0x173623e86a08b23)))) (q (q (q (w 0xb02310c0dd0769 0x1a862c882c1847a 0xcc2362c3770bb5 0xcca368c1bd0372) (w 0xbba36ac3350382 0x77c0f946d78556 0xbfc23241df83c2 0x7cc016817a83c3)) (q (w 0xd442eb402d83ea 0x11961cd846e82f7 0x175e0df81c50ad5 0x1b6614280570465) (w 0x65c14681d10d0a 0xa242f784348db7 0x11c22f7c48706a2 0xa8c13384150d92))) (q (q (w 0x121c23e84750386 0x119c2f7869b0326 0x16bc24484850db6 0x160c20a45ef88de) (w 0x11d40e182a304ce 0xa940c9848708fa 0x3f434e45838d36 0xa941d382f70daa)) (q (w 0x160c21a815d0512 0x1a7623784890bde 0xfac04383710d01 0xe9417d83530312) (w 0x120c1ab82df074e 0xa2421a815d0d3a 0x121c239847b0b06 0xcec23784790912))))))) (q (q (q (q (q (q (w 0x21e2f782a5036e 0xdd430a845908e1 0x1a5c2384189890e 0x121c30a8698836f) (w 0xe4c238848506ea 0x120a043c489010e 0x35c01d41b7836e 0xbcc19a82ef07fe)) (q (w 0x74417f828503de 0x874151403b8436 0x11d401d84670262 0xe4c043869b08fa) (w 0xfda01dc489090a 0x7be151821d0436 0x12141c9803b0b5d 0x16d42ca403b8912))) (q (q (w 0xd44238803b0512 0xdcc2438489090a 0xb442ef403b810e 0xc1c36740878322) (w 0x121401d85910606 0x1052179c3f7032e 0x11c42988177028e 0x77414242fb890e)) (q (w 0x104c119800b00ae 0xbf417d848286a7 0x7c423a859106a6 0xbcc0c981910076) (w 0x121423283ca85f7 0x9b40f78483062e 0xec14782f305f6 0xbee09f838685e7)))) (q (q (q (w 0x11fc24082d10ad5 0x8741e58321063a 0xb4617982a50076 0x1204168839d08dd) (w 0xa9401d81ef0bae 0xdd430a41ef85e6 0x121c238853102ee 0x7be0f7848305e6)) (q (w 0x7ba168c67b02ed 0x11fa01dc03b051e 0x7be01d866306d6 0xbbc17a81ed0d7d) (w 0x121423281ee83db 0x8f40f4853683df 0xe9e17f833085e7 0xed21f5c6d904fd))) (q (q (w 0x17721ffc3050b8a 0x35c087446583a2 0x64c0cb83f688cf 0x1054032846c88df) (w 0x82419b41498292 0xe9e0e183a688e7 0x67223dc0e10765 0xc241d841e983d2)) (q (w 0xec1b481ee8a6f 0x7be14782a28077 0x1b0c0f6819707d5 0x152c11b83ea83db) (w 0x1704167847e8b07 0x6ca2d7c4810636 0x152a2e2c1ff0376 0x7341f545dd846e))))) (q (q (q (q (w 0x185606d80ce8bdf 0xcfc1a2811d0395 0x24608380908397 0x41e120823b0a95) (w 0x672331c6b10339 0xba2340c57d0d66 0x7540f646978732 0xc0401880ce83db)) (q (w 0x1a6617782f50406 0x1a6e0ce83030b21 0x7fa2eec23d0bb9 0x15c347469d834a) (w 0x7542a582850d1f 0x16561a885948d63 0x80a359c1d505dd 0x79c19846bf83b2))) (q (q (w 0x186e109861a8d93 0x67410b82d50bbd 0x175c160819c8d9f 0x79c1a546d985fa) (w 0x1b2636485de8697 0xe021a5c34b0bb5 0x8ac14146dd86a2 0x65c18385908dbf)) (q (w 0x1b8e03b86728dc3 0x9fa05ac0bd0169 0x1a3e0e685810d1e 0x80c12986e30501) (w 0x4c414681cd03fe 0xec23b846f00be 0xd5a372c47508fa 0x177a373c1ff03aa)))) (q (q (q (w 0xfdc0e281bb01da 0x11d423e846f00be 0x17be14685ee8dd3 0x11bc37281b70dd2) (w 0x6de19d803b08ee 0x8140ff807f0c21 0x11dc237805f0346 0xfdc23a847d0076)) (q (w 0x7b41ab4611851a 0xa8c308833b0c3e 0x11d423e846f00be 0xe4c0db803b08ee) (w 0x69437343578912 0xfdc244839306ae 0x17c0db82a3051a 0x11dc23a847d08de))) (q (q (w 0x75434c43578076 0x1a661b586cf0c3e 0x1b9619d847d08ea 0x7540ff83a10da1) (w 0x11d423e846f00be 0xe021d0c3510726 0xa9c15f833f048e 0xc3c23f82cb0636)) (q (w 0xd441d08481010e 0x184423c86e5090e 0xa2414683f706ae 0x11bc02f81b70546) (w 0x11d423e803b08ee 0x6220dbc4890726 0x121421a848906d2 0xa341f54189836e)))))) (q (q (q (q (q (w 0x1a6a0dbc58704de 0x16bc1e542478afa 0xc1c19882cf0d46 0x17c139858704de) (w 0x62423a847d08de 0xf7a1abc03b08ee 0xc3404f80e106ca 0xe0614785870b22)) (q (w 0x9fc12986e30401 0xe040e6858107d6 0x62414786b10546 0x11d423e846f00be) (w 0x11fa1c0c03b08ee 0xf2c05e831b0592 0x7140dd85bf021e 0x1a3c2c883f70612))) (q (q (w 0xac41cc838106ae 0x1ac424082a3090a 0x11bc02f8189051e 0xec23b847508fa) (w 0x1b8c35b8282817b 0x2f415281bb040a 0x17c0c4828f0546 0x11f401d847708de)) (q (w 0xe2c1d7403b88ea 0x62608a861c817b 0xbf40ce82370825 0xf442384357860e) (w 0x120c2fd83388703 0xd7c1c7847107ae 0xfac0f383b5075e 0x161c1378271054a)))) (q (q (q (w 0xa3c23e847504e6 0xce601d83810912 0x11d415283570d41 0x121a1abc28f08fa) (w 0xec19c83a18c12 0x9c40f183ea886b 0x120a237c58704de 0x11bc243835707a6)) (q (w 0xa3c21a81bf054a 0x11f423a83810912 0x8442c342a58076 0xa9423e84750672) (w 0x1222152c03b0742 0xa8c14783398702 0xea1abc2a50076 0x1ae424143398672))) (q (q (w 0x94221ac03b0703 0x88409185cd0292 0x11fc20983910342 0x18e423c83090652) (w 0xdb4340836b07be 0x70c10d821d06ba 0x11d419c828f086a 0xd5c23b82a508fa)) (q (w 0x1a620a4c03b0742 0x12241e7848306d2 0xa8c147828b051a 0xe0219cc47d08ea) (w 0x19c219cc3390432 0x12242418357851e 0xce424383cd07a6 0xee01d82a50292))))) (q (q (q (q (w 0xc1c1d7838f0661 0xa961de85948293 0x122a19cc0c705c5 0x51c2504381872e) (w 0x10d608481748743 0x114a237c3950bed 0x11f624b8011001a 0x2d2240c2950769)) (q (w 0x24205ac01d01e6 0x1c23e4091820a 0x11f61908492820b 0x170a162c2c501e9) (w 0x2e407d458181fe 0x47c1d945af8b12 0x160e0ea85828b9b 0x9fa2fbc23d0d05))) (q (q (w 0x3d2304c28500ae 0xe9c2c3461181a6 0x8dc14143a784e2 0x13c102461d847a) (w 0xab41a6837c8d07 0x41624b8104855b 0xed2347c2c70171 0x1c234cc0dd01be)) (q (w 0x2e2131c02304c6 0xaac360469b8182 0x37419a46b18dae 0xd2411d83648d6f) (w 0xf241dd81728d73 0xb8e06482e28d83 0x7fa36bc57d0505 0x42c2dd46e3842e)))) (q (q (q (w 0x3242f646e58132 0x1a4603486908dcf 0xeec374c14102e5 0x7a2375c1590792) (w 0x6e414382850472 0x2e404c80d28373 0x16bc01a86010b5e 0x1bb608485c283d3)) (q (w 0xf241dd860f02e5 0x22c04480fa8ddf 0x6040c180e88de3 0x1bd607f83d88de7) (w 0x185617a861505dd 0x1bde21180690355 0x19ce33985cf0029 0x6e610381b90405))) (q (q (w 0x11ba37cc1d505e9 0x4042ba46fb82be 0x1bfe07e85c28dfb 0x1472380c0c90299) (w 0x12dc20484830dce 0x1dc02980828813 0xc00580708dcf 0x1c1611c82328e07)) (q (w 0x1992383c15f0aa9 0x6f41024665834e 0x1b5a384c2170bbe 0x19bc0c982910d7a) (w 0x1af610b85a48523 0x172a2fec0650bf9 0x3fc0ba470b8096 0x1c3e1e086ba8e1b))))))))) (q (q (q (q (q (q (q (q (w 0x169233ec3bb0cf9 0x6ec2d24711837a 0x5041e484588e27 0xf241dd85448e2b) (w 0x1c5e16a83308a8b 0x1c6617881e705e9 0x123238dc1a103e9 0xbc22a1c5430b32)) (q (w 0xf5c29445998602 0x3400383e08e3b 0x1c22b471f8a1a 0x1b1a390c4b1001a) (w 0x1b1e07b80f5005e 0x1c00680110af1 0x1242bc4723898a 0x12340b484a48e4b))) (q (q (w 0x10c02480968e4f 0x1c9602187248e53 0x1cae238816b0949 0x1cb626381a10985) (w 0x2fe06180bf01e9 0xa1c1f1804f03b9 0x19b633683648e5f 0x180223dc47b075d)) (q (w 0x1b92398c0fb0196 0xc1417846e58612 0x19b41b147338196 0x19b603c867686c7) (w 0x1cd605083010b75 0x1c8639084b10021 0xcda395c55d0e55 0x155c39347378386)))) (q (q (q (w 0x1c9e17e83328aaf 0x77239cc12307bd 0x102a1f1c28707c6 0xe1239dc40f06a2) (w 0xdc41564385877a 0x1cfe05980f88e7b 0x16623a0c57d0769 0x30c19940cb8196)) (q (w 0x62c0e180868b33 0x118431c40878326 0xb3c199446185fa 0x1d0e0e182a2859f) (w 0x80a3a2c329075d 0x9a420c474783aa 0x9a423c47498976 0x10541b7837b090e))) (q (q (w 0xdec261446d88da 0x9a420b474b891a 0x9a4267474d8942 0x106c0b481630e96) (w 0xdbc246474b82c6 0x5a60b481630e96 0x10f216ec1c105b9 0x13023a5c1ab04d2)) (q (w 0x65c10f474f8e36 0x3a426047518326 0x1dc03c80888ea7 0x3e401880f48eab) (w 0x31406080f88063 0x1c260c887088183 0xaca158c1870561 0xadc1fa42b3856e))))) (q (q (q (q (w 0xabe15b82ae87eb 0x1a3a06fc0df0551 0xf442e142a9804a 0x1a3e10b87168b87) (w 0x11ba2cac3cd0b29 0x284372446f879e 0xb8e1ce82e28dcb 0x17223abc58b0825)) (q (w 0xdb436243cd879a 0x1b161eb86ec8b93 0x1cd2148c19b0521 0x64431f46ed8132) (w 0xe961e883a48c7f 0xd4a075c16701d5 0x9c40db43538b16 0x1cd60b38550836f))) (q (q (w 0xb8a305c3d50c15 0xf442c042e3863e 0x1cd61eb87348b03 0x12f43acc15f0749) (w 0x1d7614482a48eb7 0x3a43afc1d50c01 0x1d8e0ea81b88ec3 0xe43b2c0db01a5)) (q (w 0x13c34580f705d6 0x3d401887648ecf 0x3c00985788ecb 0x1f42b482848ed3) (w 0x1cac06981dd01ee 0x20a3b5c163073e 0x10c07b80350276 0xc1c3b5872b0aae)))) (q (q (q (w 0xcd43b283090ece 0xb6a3b3c72b0412 0x1cac05580b106de 0x5742ca42db8aae) (w 0xa241ba843b099a 0x71416a8743099e 0x2bc3b482db0326 0x155c19b83350eca)) (q (w 0x134439584c50412 0x133216dc1630ece 0xef436ec3750dba 0xbf4268855702d2) (w 0x58c16d8209066a 0xdbc0b184cf0596 0x133a16dc55708e6 0xbf4268836f0dba))) (q (q (w 0xef419b83350596 0x11ce2ab816302d2 0x4c02d805d0e6d 0x1c8c194807700ce) (w 0x131405581390b76 0xfd4065837908e6 0x58c2ab836f0e56 0xf4027874e80bb)) (q (w 0xf1c02e80f90157 0x131c39582db0792 0x155c1bd84c306f2 0x2ac041405d82c6) (w 0x130c02e805780ae 0xf1c1bc837b098e 0x1cac16d81630792 0x15a02ec55700ce)))))) (q (q (q (q (q (w 0x19c39583c9078e 0xdec2618379098e 0x20a02bc1630aae 0xb6c02b80770e5e) (w 0x155c033800b0e56 0x190c041405780ba 0x131c0b483c90342 0xd42af84c30162)) (q (w 0x3dc07c80af0af2 0x1cac02b87250aae 0x1af4074405d82c6 0x17426040ab8d16) (w 0xd401c855f0156 0x3dc05880af0af2 0x1cac02b872501f2 0x93a02bc55702c6))) (q (q (w 0xaec199405d8792 0x68428d41398572 0xdbc2ab42db89ee 0x190e38d84c288e7) (w 0x1d5235ec0390be1 0xf0c0a946dd8ed2 0xd43b4808c82a7 0x1c9407c80f7015e)) (q (w 0x2bc36e408d80aa 0xf0e0b185570e56 0xb341e182fb0279 0x5a41de8379098e) (w 0x15c265808d099e 0x58c2ab872b08e6 0x15e401a86c6811b 0x23403580670ed2)))) (q (q (q (w 0x2360b1872b0aae 0x1740cf81a10ea5 0x3dc0588039098e 0x130c392857901f2) (w 0x18c035806f00ce 0x58c395855702d2 0xbee04680830163 0x190a1e1c3790aad)) (q (w 0xf241e384c706f6 0x163c260820f0aae 0xff41e181630e56 0x23405882fb007a) (w 0x15e02b81630996 0xbc41778039019d 0x2c60258664811b 0x5ae0b5816308e1))) (q (q (w 0x83e033806b0de1 0x14e217dc04d0bf1 0x1c6418845f983aa 0x26c349431185e2) (w 0x1a4e19380570c87 0x1a64363c1610765 0xf941a884d10ad2 0x5a426384cd099e)) (q (w 0xdd41bc805702c6 0x1bc236ec55706de 0x1a4c36e47198022 0x131c2a084ce8d27) (w 0xde40b18169077a 0x1a4c1a7855706de 0x34008843c8d27 0x17c236ec50f000e))))) (q (q (q (q (w 0x6e20ecc00303b2 0x5a402e45f183ae 0x155c2af84c30342 0x1760b183c3098e) (w 0x17602e80630105 0x132c0b580ab0982 0x155c2af83c30d26 0x1742bf471b82c6)) (q (w 0x155c38d8083041e 0x1760b1876902d6 0x5ac2bfc0770de1 0x1e402e81630ed2) (w 0x1b3402d405d80ba 0x130c09281a100ee 0x45c1bd84c1027a 0x1c9402780f300ce))) (q (q (w 0x155c0b483c900ba 0x42c39183c3098e 0x5ac34984cb021a 0x54a02dc16300ae) (w 0xe1409f813d0226 0x31c0b4815d06a2 0x10ec03a84cd01f6 0x20c0b1836f099e)) (q (w 0x155c057837500d6 0x17602d816b0092 0x118417e827b05dd 0x42c391805d09a2) (w 0x15c34984cb021a 0x20c1fa860102c6 0x5ac0248003015e 0x15e2ab805b00d6)))) (q (q (q (w 0x14da02dc57d0765 0x144202ec30906c6 0x45e287850d06a2 0x49629483510a49) (w 0x54e026862f040d 0xe4415181c105b1 0x5a63a6849482c7 0x5ae2e2818103fd)) (q (w 0xf321c2c15f08dd 0x9a41f243c384d2 0x3ac0648418879b 0x10541f8841b01fe) (w 0x10a41e2803d009e 0x106c0af843487cb 0xf94384842b07e2 0x10441e483bb03aa))) (q (q (w 0x107c212828b033a 0xf961478431051a 0xfc420d815f0e19 0xeec1f2868b082a) (w 0xa3c21884110792 0xd443ac841087cb 0xf041b9842d0836 0x15ec1f24435885e)) (q (w 0x10d21f2c41f084a 0x1bba20fc42306da 0x107c218443582be 0xf942108299051e) (w 0x1b437b43e58512 0x1c22d441f848a 0x10ee2848011001a 0x11be00880070115))))))) (q (q (q (q (q (q (w 0x44006800708b9 0x15c0a8453789d6 0xc8c18f851282a3 0x18be320803a8b8b) (w 0xb8a320c2a70d51 0x15c38042e3854e 0x32418f82e48d27 0xe6c0a742e5873a)) (q (w 0xe6c1cc84b4829f 0x18d602b86348733 0xc00e80d301ed 0x4400383da8d53) (w 0x1c7a366c507001a 0x15c1e546ef8022 0x19fc29884ca8def 0xf5c1ea85268cff))) (q (q (w 0x68419081f48e03 0x1c6e1e884c283eb 0x180238fc1d50c11 0x75434f4725809a) (w 0x1d360eb82028e5f 0x1a923a7c0fd0b85 0x15c0b9475383aa 0x1da60ad83d10ecf)) (q (w 0x117e086810b08bd 0x108a3b5c025040d 0x12b43b4876d8282 0x1da23b7c4c3092a) (w 0x84431f47718286 0x1dd605380f48ee7 0x108a2f7c1970bdd 0xb4c39347778dd2)))) (q (q (q (w 0x7600e869a85a7 0xa8a34dc0c70ee9 0xb5439b477580be 0x1de605386348e6f) (w 0x5ba0a7c057029d 0x15c07e84230282 0x12b42208159092a 0x26c05c477b8986)) (q (w 0x3843b286a902c2 0x125402b87768efb 0x130c256844102b2 0xeac1c483328eef) (w 0xebc31c877c8757 0x1d0a1d5c36b0756 0xeac1d9835d0716 0xf541eb850309fe))) (q (q (w 0x1dbc28284d709f2 0xe2e3bb877b0986 0x14121d5c1590ecd 0xe2e1c5876f051e) (w 0x100a27cc39b0a01 0x39c31a476781fe 0x53602b814c81cf 0xcd22a4c0a90a91)) (q (w 0x86419b476f85fa 0x1dee0ac84408eef 0x11e43b3805702dd 0x12b4261876d0ef6) (w 0x6e21c5c38b092a 0x1db617a8625006a 0x13fa2cac15b0b29 0x15c2f446fd8dfa))))) (q (q (q (q (w 0x1ace17e86b28bd3 0x49e09381230761 0x100a0f0c1e10d01 0x51c21143b18212) (w 0xf4402b81730807 0x130c256850502b6 0x35c376477d8a06 0x1df2376c08d05e2)) (q (w 0x15d23bec38b06de 0x18b23bdc3d50ef6 0xc5427484ff05fa 0xba427d44e989f6) (w 0x13fc230845e85d3 0x117e27d831509d2 0x1b9423081610769 0x117c1e544e985fa))) (q (q (w 0xf5402b8379051e 0x14041cd85030986 0x12b41c5877d06ea 0x13f41bc82e888bf) (w 0xdd4280839b08be 0xf541c584ad00ae 0x1dea174c4c30a06 0x140c17484790ece)) (q (w 0xe2c1b784c3095a 0xde414784e885d3 0x8ec209445f8716 0xebc37085910ce2) (w 0x135c22f828f0d42 0x1d4222fc38b06ea 0x9fc0b0864f03f6 0x1644151812b0476)))) (q (q (q (w 0xa3c35083b5075e 0x1df41c5837508be 0x19c4376841288bf 0x1a8437083f50d72) (w 0xe2c26b837506f2 0xa3c1da83af0256 0xa3c1da81570dfa 0x130c256845f08f2)) (q (w 0x4ae17483bb0efa 0x86433883ef02d5 0x1d54394808287df 0x1d940b080af0276) (w 0x8dc1ef82a3065a 0x104c1a9822b0476 0xc2427e82a707de 0xf1426b82fd060e))) (q (q (w 0xa3c09582f70782 0xde427d83750a02 0x8ae1c5877d05d2 0x13fc1d8840302ed) (w 0x130c25680570456 0x8ae28182e90776 0xde428082e309f5 0x12b417e84fd06ea)) (q (w 0x1df409582f70716 0x1542095c22b08f2 0x11e409584ff0806 0x12b402b85030456) (w 0xdbc17483bb0986 0x16f4289412b8716 0x13439f422b8ab2 0x38406e82ce85c7)))))) (q (q (q (q (q (w 0xba602680fa859f 0xec6192832309d9 0xe8630783a1082d 0xfbe307868d0835) (w 0x100e052800d08dd 0x1bba22fc1430aa1 0x1041fe446f8a1a 0x59c2bc43fd8982)) (q (w 0x57c29444798b72 0xe6c27944d78892 0x13ee309852089d3 0x117a280c15907e5) (w 0x50c36e445f87aa 0x88c0d84551820a 0x88e1cd84a48363 0x10ea06bc0d70805))) (q (q (w 0x147a21dc721073a 0x15661cc84b9073a 0x148216cc09b05b1 0x12d22dcc4bb073a) (w 0xe5425e45bd872e 0xe7424d4395873a 0xe5c23546138916 0xe5c296462d8e42)) (q (w 0xe4c25c468d8736 0xcd2346c68d097a 0xe542de42138426 0x14741ce84b68b7b) (w 0x23617e808c8ddb 0x148a377c62503b1 0x144a1cac3950b7a 0xd9a2dec4b3073a)))) (q (q (q (w 0x8ec3ab42418482 0xecc1da83650616 0xd9e0ea86148617 0x7541bd81d90c29) (w 0x13e425641d986f2 0x1bf604582f489f3 0x19fa1c9c39308d5 0x15c0aa467f81c6)) (q (w 0x21e0ca808682ab 0x18fa0fac29903e9 0x6343b9463f831a 0x14f60b3853c831b) (w 0x199a2ddc1390b75 0x27c02e4295852a 0x199e1ce869280bb 0x117a349c1930e6d))) (q (q (w 0x4e42b2416d82da 0x15960b2862888bf 0xa52314c0570c95 0x62c349429586b2) (w 0x15961ea85648c97 0xfa42bb817b07c1 0x100a0bdc43d08b6 0x41c3a840db81b6)) (q (w 0xf7c32383650546 0xe6c1fd4365851e 0xe6c20c46938816 0x106239bc42d0e53) (w 0x12b239fc429073a 0x9a421447498e92 0xa3c2c644fd89fa 0xc601886108ecb))))) (q (q (q (q (w 0x122423f846d0d95 0x11b62428483090e 0x14d428a832109e1 0x12cc1a883cc88ff) (w 0x12b425e84b9096e 0xc6c28b43cd8832 0xc6c28d44838a3e 0xc8427b44ad8a46)) (q (w 0x12d418d84b28a3f 0x184618e84ec8a6b 0x1d5228fc51f0a35 0xc542594767815e) (w 0xe6c2374773896e 0xe6c259477b8e42 0xe6c25b477d8a2e 0xe7427e477f8a4a))) (q (q (w 0x9fa27ec7490b72 0x22c1884781851e 0x1cd60a387348623 0x1e0e2bc83e90356) (w 0x6ae2bc81470355 0x1e160eb80790509 0x12aa3c3c6f30de1 0x1dc2bc44e989d2)) (q (w 0x17d606685f48f13 0x157a3c5c3750ab1 0x19c2c7455f8086 0x131c18d84c88f1b) (w 0xf6c18d845a8f1f 0x5dc07e845e8f23 0x196e32d819c8f27 0x23431580d900b9)))) (q (q (q (w 0x66c0c9834a811b 0x12cc19084aa8f2b 0x48609085cc8f2f 0x144a2e6c72d0981) (w 0x24c21d46118c22 0x15c33b443b812a 0x1bf62c586fc8cef 0x184418d832109dd)) (q (w 0x1cb609181608c23 0x161a0d8c2250361 0xeec37a4799839a 0x10840ac865e8deb) (w 0xa6427a84ab087e 0x1e6e1e480270256 0x16b4301479d86de 0x14842a284288c07))) (q (q (w 0x1e862a284188f3f 0x151421847a38976 0xf6422647a58a5e 0x1bd420847a78776) (w 0x1e8c3d3854507e2 0x121c2a284148deb 0x4f220ac67b0dea 0x3840b0811f0246)) (q (w 0x8fc3ca82c107be 0x814151802504ea 0x2c4352821904f6 0x9c1b781d9082a) (w 0xfd4035804b0106 0xd920ecc79d06f2 0x7b4088809b02c2 0x1cc430081d50d4a)))))))) (q (q (q (q (q (q (q (w 0xdd40ec80af01f2 0xc3ce804b07ea 0x56c0a841d986de 0x18540d7861e86cb) (w 0x105600181d50c46 0x113a37ac0af0e49 0x1e9a392c4bd0c66 0x103425d848701fe)) (q (w 0x1e8e33d85e68f3b 0x10e20ecc37b03b1 0x12ea3adc3c10eb6 0x1606206852f0b02) (w 0x1e1a3d3c0790d0d 0x16b41d24787809e 0x15f4151475b8eb6 0x14fc28083fa8f53))) (q (q (w 0x51c33e450182e6 0xa1c38282848cfb 0x27c070830a8e0b 0x104c1138591061a) (w 0xa40e3430b851e 0x74e0e9827e8053 0x1d6a387c2210e1d 0x99c365475b8782)) (q (w 0x6040c181fe8d97 0xeec08b85408f57 0x38432383de8a83 0x27e14786a1013e) (w 0x1a8404f85830619 0x1062070c5ef051e 0x14c42a2841107b2 0x1bc2186c0270776)))) (q (q (q (w 0x17cc186804f07ba 0xc36147858b03b2 0xfa22c1c0770dbd 0x17c2c1843d061a) (w 0xdd40ec80e10546 0x1e141bd858d0b16 0x972070c36f051e 0xc36304870500f2)) (q (w 0xa642a2c5450841 0x9c1a081090256 0x13d2323c0e1075a 0x38432385030532) (w 0xf82070c37b06de 0xfa421e83db0d96 0x32407545038aee 0xf343cf846d0193))) (q (q (w 0x9c20485310f3a 0x1dc1ee878d007a 0x76409783c50a06 0xdd430f80e103da) (w 0x1d2c2f140eb8f0a 0x15c421e83db0356 0x7ec1ee41ab87d2 0x3ac15181ab0c12)) (q (w 0x5ea075c1d90f0a 0x1a9a0bdc3c10776 0xf240a383cd0192 0x20425d40c9878a) (w 0x19ec3cf80c9090e 0x20c01e802707ca 0x7b403380770f1a 0x3ac1ba861f01c2))))) (q (q (q (q (w 0x1e40eb87048103 0x7b40ec808102f6 0xa241ba861f01c2 0x18f2040c37b01d6) (w 0x13d2064c19103c6 0x42409582990a8a 0x2041a083ad004e 0x1552040c36f06f6)) (q (w 0xeec28040e18b62 0x9b432d40eb8792 0xae4364417b84d6 0xae423141ab8696) (w 0x9bc0bd41ed8bbe 0x174c09e417b8432 0x16413a85bf016e 0x1fc141861d0466))) (q (q (w 0x27c102868300fa 0xa3c1b786710e26 0x2041ba821903b2 0x6ac0e286c8813f) (w 0x1d6a05bc16b03aa 0x10f42bb83e106a2 0x13ec2f684868357 0xf4095867d081a)) (q (w 0xb2c38887090d06 0x6340ec830f03da 0x2dc013867107ca 0x20410c809f06de) (w 0x754055861483db 0xae40f641fb8c3e 0x7642f981fb0bbe 0x2041ba818d0432)))) (q (q (q (w 0xcc204fc37b013e 0xd4a0f6c2b90576 0x1b8436c8413046e 0xa3c2c5836f06ea) (w 0x7ee04f82590102 0x10fa1a5c79506a5 0xa6427b84f50e0e 0x3cc09e812b027e)) (q (w 0x67402880590b7e 0x1dc2c183dd0506 0xd2c0ed825d00ce 0xdbc0fd82590792) (w 0x7641ba830d0b16 0x16604f8081004e 0xc3402c81970191 0x27c1b7837503b2))) (q (q (w 0x1a5421f4059853a 0xa6427b84f50842 0x19e1e480270256 0x326007801304b9) (w 0xa3c033c36f00cd 0x16604f80590546 0x55c07d870d0685 0x1e404182910276)) (q (w 0xc3412e80330072 0xd041e483bb0b06 0x1640e1828b004e 0xdd40ec80c904b2) (w 0x27c033809f0102 0x171c140405986f6 0x171c142406783ae 0x60c3cc408183ae)))))) (q (q (q (q (q (w 0x32602286be813f 0x1a82079c1d30ead 0x4ee137813103d6 0x1620e9c22700bd) (w 0x1ad4209405986f2 0x164433c830a83b3 0x1a8412a865083b7 0x76a0fdc36d0262)) (q (w 0x60c17341db8386 0x141c2a0850a84b3 0x149409286ba84bb 0xa461e085150a3a) (w 0x672173c2ff0261 0x9bc136850f09ca 0x113c37584bc85ff 0xc3613b82008617))) (q (q (w 0x146a070c0e10a31 0x122a1a1c4450e0e 0x128c1a5c3f90d8a 0x135c2aa43cd893a) (w 0x10262f180270792 0x102422686330975 0xf241e683ef01c2 0x12da070c02700b2)) (q (w 0x3ac01384490c66 0x7b4173860a879b 0x10241a142e78792 0x4c411686848687) (w 0x91e135858d048e 0x19440fd85c901c1 0xdcc13387570332 0x38612a858b06ee)))) (q (q (q (w 0x99c1e482e70685 0x91c34282ff004e 0xddc135858b01c2 0x16401383a104aa) (w 0x1444383844281c3 0xa7407042558792 0x112429f83f281c3 0x102607082a285cf)) (q (w 0x110c0af81170749 0x9c1e084638a22 0x114c375841e88db 0x4c2ea84570866) (w 0x11b40ce8009001e 0xa2c1b9802700b2 0x3842048289051a 0x1d5a070c0e103de))) (q (q (w 0x1e6a204c1970452 0x1bac25540e181c2 0x11b614c84f6883f 0x128c0a1853f081d) (w 0xe8422c448780b2 0x1134280c0590792 0x7a42c745038a5e 0x13c34181ad04b6)) (q (w 0x18dc01341e980b2 0xfca12dc425080a 0xf0439d840f0eb2 0x6b40368264880b) (w 0xc4604a8310835b 0xa24077837308c5 0xf040f782a3004e 0x802231c0e10f56))))) (q (q (q (q (w 0x9fc142825300fa 0x3843d582590bee 0xcdc285420188c6 0x2740f4825b021e) (w 0x91c15c83770142 0x51414e802704aa 0x8042878497084a 0x3843d5805908c6)) (q (w 0x11d40818782828b 0x4c0c186f309ca 0x3840048181001e 0x144438a844283d3) (w 0x7bc0f480ef092e 0x164151802707ca 0x180c3d0858083d3 0x2dc32a83f70cf6))) (q (q (w 0x8141b885a5004a 0x9c1dd828300fa 0x8dc07085dd032e 0x8060f4814504ea) (w 0x15dc04b86270e41 0x114c04a85710126 0xe84385858307c2 0x8dc0338059004e)) (q (w 0x8040f4814504ea 0x19e07087ab01de 0xf2403380b70685 0xe840f4814504ce) (w 0x19e0708059004e 0x10bc22686eb0975 0x16401380670942 0x25c0d782ac80cf)))) (q (q (q (w 0x1f40b08205023e 0x197436b83b30612 0xb0411b823f0b06 0x1e1413a81970bba) (w 0x164033828f0b16 0x19e0f4814501c2 0x7a4033819b04e9 0x6f43c94067828a)) (q (w 0x3862348484816f 0x47e02c83a10bcd 0x12242da80e10749 0xe42b0811f01fe) (w 0x1ec03f81ab050e 0xf04034806d04c2 0x6aa08fc059080a 0x51614480430092))) (q (q (w 0x1641d085cf01c1 0x8bc32281450706 0xeec202811f04ca 0x38602c83a10512) (w 0xb2c1b981bd0a06 0x6aa08fc37704da 0x1ec03f85610c2e 0x164034806d04c2)) (q (w 0x6a404441e986e6 0x20c13280790caa 0x9b40c586910c8a 0x51411783e28113) (w 0x7a4044807d0086 0xc3c3d183730512 0xe840f78195023e 0xa8c1bb8059004e))))))) (q (q (q (q (q (q (w 0x6aa044c06704da 0x1b4130807b0056 0x992015c37300d2 0x1f413c86f10352) (w 0x1a6136818b00ee 0x12411780b704c9 0x17d40348083028a 0x9b40c983c90776)) (q (w 0x1a602c83a106ee 0x1b603c827b0c29 0x6a400c864901c1 0x1b4041862500a2) (w 0xac1b982af06ee 0x9c15182890112 0x146033826d03de 0x14a2036c6370249))) (q (q (w 0x1a4036875b0c6e 0xdcc157840500a2 0xa241f280890056 0x9b40f780270546) (w 0x9c0f7850300ce 0xc42015c06704da 0x14fc1a04051811e 0x1a602c80270742)) (q (w 0xeb2036c46d0a09 0xa6421f40898a7e 0x1b428080b78882 0x1812070c0270056) (w 0xf241dd87570692 0xeb208fc28f0322 0x62c08f80690db2 0x9c1d081950322)))) (q (q (q (w 0xbf4044411f80b2 0x64408f86a106a6 0x9c1d083410326 0x3840f7828f00b2) (w 0x1552015c02b00ce 0x140417340898792 0x47e2e7848881c3 0x1fc13282770545)) (q (w 0x68c13681ff040a 0x1b02092c0670056 0x51602c80270742 0x57c2da85cf07e5) (w 0xe84384804f028a 0xac1478059004e 0x8c4049414580ce 0x1f41808287021e))) (q (q (w 0x6940de86d108be 0x3b43a380c90d16 0x2c40c9818b03aa 0x103a064c0670056) (w 0x1c240a2804f023e 0xe8401580670192 0x3261478059004e 0x16401383a10111)) (q (w 0x9c31b84d68113 0x224013815f07e6 0x22614780c907ca 0x103c29481090f49) (w 0xa3c01380c90112 0x14bc21a844c8113 0x9c14780890942 0x8c4339408980b2))))) (q (q (q (q (w 0x153c025807d0506 0x2243c282a30376 0x19c0ca81930316 0x16401383a10056) (w 0x1a0c04382d08113 0xf241dd81a501da 0x9c1d0802b00ce 0x2241be828f00b2)) (q (w 0xb42043c12500b2 0xeec16480b50b7e 0x16401383a10792 0x6ec2a782b1038a) (w 0xdf40c581950326 0xa8c0dd80ed0d06 0xac0338089010e 0x1ba2015c059024a))) (q (q (w 0xa64249406782be 0x108a043c059092a 0x1162044c4210532 0xda401540b58282) (w 0x1b403380868193 0xf94147836d016e 0x9c01583c90776 0xe2c14c841e80cf)) (q (w 0x22408fc08700b2 0x19c2288125816e 0x1b3a033c0270056 0x264154414583da) (w 0x16bc0c8c60101a6 0x1640278683034e 0xac1b5836d0be6 0x5143d141a380ce)))) (q (q (q (w 0xa3c146828b0f56 0x69e013802b00ce 0x126c21b86fb0939 0xeec0d381410946) (w 0xf94144802700b2 0xa3414587ab028a 0x5160158067051e 0x169413d80230b1d)) (q (w 0x514341868b0346 0xac1b5836d00ce 0x7543458614828b 0xdb42f982b3028a) (w 0xb820a2c0670056 0x141c285846b05f2 0x7b4284850d0b1a 0x27c051809d0142))) (q (q (w 0xf141b583eb0392 0x114403380c90782 0xac0a282a304e2 0x68c0ea83ea8347) (w 0x51422882a304e2 0xae01580c900ce 0xbfa033c3c10eb1 0x99c135813104ba)) (q (w 0xac10c83770422 0xa542c6805e8193 0x51601582190422 0x1042030c0610ba9) (w 0x14fc0ba814102be 0x68e08483c90776 0x19e14480670885 0x89c0e182910a4d)))))) (q (q (q (w 0xa7c2c581d90442 0x69e1bb83730056 0x141c033870f03b1 0x1424288850d022e) (w 0xdcc1bb81a709b2 0x382033c0270056 0x19c19380590742 0x121c29740e1804e)) (q (w 0x19e013806701c2 0x8b4113813b03b5 0xa3c2c5858d03b2 0x3ba033c02b00ce) (w 0xac10a829b00c2 0x1e142c183e880c3 0x6740988227035a 0x85410c821109be))) (q (q (w 0x52070c0610056 0x9c0d683a10a7e 0xdcc07080590192 0x6742c182270f0a) (w 0xac10a82110b16 0x99200ac06700c2 0x7e400a81fb00f6 0x674113827f0506)) (w 0x84403083730b16 0x560158067042a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1117021365750915167),(14,1049465169229701263),(19,778304),(20,70125667467947571359842438),(21,1704031),(22,817073675299523509712891510854),(24,1053939081573400742),(29,95663820357678),(40,76171182131329593450250374),(43,516155),(44,1499231),(45,9335151504963860447420),(46,9335169527061702738093),(47,1026937277300465858),(51,1117021364878426207),(52,1117010369157406815),(54,1135024767666978911),(64,120960239394955),(67,117661569376310),(68,117661569376280),(69,873792345753075846),(70,76473708765689471985008814),(71,124804368777350),(72,123616354697173141394046993),(73,873791246241448070),(74,873793445264703622),(75,873797843311214726),(79,1121521666105139403),(82,107214464712872),(85,72846267097939447437975686),(88,132505044328583),(90,4611978786491718672409),(91,117661569376284),(92,1035927981128999046),(93,113810661916807),(94,1139547610761887961),(95,101716571013289),(96,128104850071694),(101,1085496717980590253),(103,95669055742090),(104,128654538801323),(105,128654404575370),(106,128654538793098),(107,1026919682966642856),(109,1067478468093370536),(111,130307833077937),(115,34760712756848120325087279),(116,113813011087535),(117,62128782843960),(118,129206576603334),(119,125359158264002),(121,1053963273178300555),(129,132505044336838),(130,819754099772031030),(131,134705946730703),(140,100067639189650),(141,133052988022930),(143,7896134257302091046937),(144,139102986346675),(146,117661569376321),(147,139104060121269),(149,1753174),(150,120958292803731),(152,1026940026482163906),(156,16175112368),(162,76473524262208391119126623),(164,76473745654662473696542925),(166,549472143847866410),(167,517946946456313882),(168,549472143847800858),(169,932356185352691847),(170,549471593488007194),(177,616567892894588973535077007528),(180,1117010367546597430),(181,8486479672687237652682),(182,544997681681326127),(189,626470506145563414439608836290),(196,517946396431925270),(198,126458200187085),(200,70729503071348494047494282),(209,4612194977416445616145),(216,19109680895795185690677187267669344262),(217,69521130771167260737863874),(218,1035945575865442438),(219,9187568545176070209730),(220,8412647653798116016270),(225,1085492868750647490),(229,921064870430277027198275321938),(233,8412683687543944372418),(238,1053955576194228362),(239,4058707085713667104838),(240,5132066196709925290091024949510338),(246,16175112400),(247,16980312272),(250,463918595744325646),(263,7158160955548516860042),(265,1085497266461581488),(273,8255332416),(277,131957100691567),(281,1089988771796639890),(288,1135041812513923252),(292,35063091947850996377903154),(301,125902202478687),(305,109413622014098),(338,4612231017210392862780),(340,109413622153383),(343,1859799),(344,16242262243),(345,2040035),(352,139104060383445),(354,1049465718582927530),(359,1121528813870096557),(361,9335137998015349260457),(364,1080992019110232245),(365,9298194954321929101383),(366,1117024664621293736),(369,1040445325188653191),(370,486447588594638895),(372,932341341542989959),(377,1026942225639678146),(381,936862533691826311),(389,9297717511734572802073),(390,8154411254464099434638),(391,76171219020335037466517712),(412,6309335972843594014818),(419,1121528814205984976),(421,819723859242000438),(425,73148646153821141134328012),(426,562985691509096496),(427,139104395919567),(433,9150688575525389566132),(434,4612235493320014774298),(435,1058470171138965642),(448,100063947743286),(450,4612194984015327404061),(453,14362787926),(457,9297969755651815989363),(458,16913350779),(460,15704481907),(464,136351656190009),(467,75264524660127665212825794),(469,576496490391207965),(470,1080981572138434655),(472,126457662529583),(481,4612231017210057261081),(486,131947771207736),(492,576496490391142429),(493,1035908187906162790),(494,14765154446),(495,16980541628),(496,1089951383434608754),(500,1080944184179867760),(501,1089992070465749194),(503,16643465271),(506,1859767),(510,113253993013263),(511,1139539913106604205),(513,1026919682631098536),(516,1094503367077175502),(521,8634067133876638679234),(522,8929282591398986629255),(537,80273610948636),(541,70729318594884612563976315),(542,1116972981198831736),(553,819735405792378934),(555,80273610948666),(556,562985691710423069),(557,1053922586415644778),(558,927821796849270862),(560,1139543212648267957),(562,139103993348301),(563,97318457401512),(565,1135006073687965820),(567,1089970077414260850),(569,2039871),(572,783706608773414975),(573,139104597278893),(574,927841586246377526),(575,131956832059503),(576,139104060350652),(577,1089999768120082543),(598,1135035764393869423),(628,133054732394574),(636,133055269265494),(637,1117021362126258219),(638,1117021364810637401),(655,1135033563760001135),(665,4169387543009098809414),(666,128658296397882),(667,927840490828922958),(668,113813011112078),(669,131956831797359),(670,576496490189807633),(673,12215238719),(675,4722915984153504366654),(676,4464575972337149952047),(677,129207381934287),(678,15839617219),(679,68916778559838786648817806),(680,74960116241692341310070841),(681,1080925487582650427),(682,544971293200973880),(683,1491007),(684,16242262139),(685,4501514521222471753790),(686,11677474879),(687,968374536943911051),(689,38690090848697359949897753),(690,66524816007216),(691,563002184586190904),(692,14832074816),(693,1139543212648366288),(694,132506990739663),(695,1139543212648317130),(697,819733752497750062),(698,576496490458341424),(699,1134987379708313724),(700,80273610948672),(701,1026942225102790850),(702,1139536064882999490),(703,7158124915755777605766),(705,14765695123),(706,116562258935872),(707,1121521666105114818),(708,96218677321870),(709,1802435),(710,16980418780),(711,113811198787734),(713,113811266068650),(714,4612231017210392879163),(715,16980418748),(716,1085497268139139241),(717,100065155334207),(718,16644055165),(719,1117010363989803073),(720,1135022013384884302),(721,16644055153),(722,1035945575462789254),(723,131956831969391),(724,120960373612683),(725,1040432130981970062),(726,138542827675707),(727,8486322025257252274310),(728,126450682830909),(729,133048557903933),(731,113257147269167),(732,136355146326136),(733,9150670557827942449320),(734,128658296496230),(735,132505715417264),(736,131957100232815),(737,68723839295536),(738,128658296397871),(739,114363102093451),(741,1040445877024571527),(742,1035945575864393792),(744,4722911482202070384665),(747,1139543212648243401),(748,968387732895555719),(749,74962293209726508034818248),(750,129207180632271),(752,116012101058702),(754,1139539913509298381),(756,576523981604765755),(757,7651115062),(759,133055269953741),(760,8412647649397385052299),(764,129206509445262),(765,12685050033),(766,4464503913093844484121),(767,8486466158035635101830),(768,1053938531213361290),(771,4612113896130075877401),(772,14765605011),(774,9298217484420801749146),(775,136343804387383),(776,128658297176175),(777,128655075270710),(778,1058470170803421322),(780,4722911482202070376473),(781,8892357580805304344770),(783,16242229475),(784,1139540462862213293),(785,129206509420686),(788,517946396499173398),(789,1139543212648317098),(790,1135006073687965819),(791,11677712430),(792,4722659250934244638749),(794,517946396499173414),(796,1139544862318485724),(797,4501523521823851372599),(799,1035945575999725773),(800,4243233079294843084879),(801,16107610289),(805,1121528813668868272),(806,139104060407989),(807,1139531663749259406),(809,4612203992863983804478),(810,1053938531213467790),(811,7157994304219489812526),(812,72846488431793401230016582),(814,9335151511563212128460),(815,544971293200973849),(816,1103514963975757970),(817,5132066196407620016681475903127746),(818,1085481323139809415),(819,481918149437308975),(820,1044962122311188519),(821,851250702679785520),(822,10402971706),(823,1597594),(824,132505916866767),(826,129206710821018),(827,85221413273663),(831,16106528815),(832,76473745632148872733720770),(833,114363102445743),(835,113809789468811),(836,68723772203067),(837,114363102478511),(838,16913416315),(839,1121528814205788361),(841,16241352720),(843,4722884455657577889854),(844,139102986313901),(845,96768767647783),(846,1040445877025063113),(847,114363102478471),(849,581901340111435754874072531138),(850,132505044336775),(852,8633868956249298886791),(853,139104597410005),(854,129206912172239),(855,139104530301141),(856,76171292834334579537576138),(857,1139543212648317135),(859,1085497266528559277),(860,136355885244596),(862,69521130766643865874161798),(865,9298240006267967496396),(866,563012080190840849),(867,1139544860908748972),(868,9298244509318241714379),(870,1035926881885814886),(872,132506990485703),(873,4722884457307113766974),(874,132506990485680),(875,9335079437474217869466),(876,76473450479740094625972418),(877,133056679297229),(878,1116991675178483832),(880,9335169527061703000269),(881,1085481323207401670),(882,9335169526511208620205),(883,14161174670),(886,131957099815024),(887,8671005666816961405067),(888,7158124910807975280774),(889,13893132463),(890,8634008572235994972295),(891,576527829895462971),(892,129207784562858),(894,71032730821583759226257542),(895,797207511177895995),(896,136355549028417),(897,117659959222411),(898,1089988771125084306),(904,1049465171377447046),(906,4612113896129807228953),(907,1121528814205796553),(908,4624869764775942602002249773301894),(909,117656402239574),(910,1135039056150757441),(911,129207381909651),(913,98967590600768),(914,1134975282194161720),(915,1139543212648366256),(916,8255332376),(917,1425471),(918,12685090988),(919,129206576603271),(920,788225053686874250),(921,1139539913509036205),(922,544997681681260569),(923,16241352728),(924,139104596992181),(926,5030641769895663112414069523923122),(927,15704481816),(928,9335115476166841483452),(929,8892357585203820658882),(930,9335151512112900833489),(931,129206576603278),(932,136353803870266),(934,114363101986955),(935,97315168198715),(936,131955691233486),(937,132506923425927),(938,106663836344454),(939,1053963273178300620),(942,8154023897061214642236),(943,7637866373458519244938),(944,7637843855460382392458),(945,8670996649171003588750),(946,2072805),(947,873798944769237147),(948,68723839295544),(949,932356184748441735),(950,71032804635584404366311563),(951,1139543212648169648),(952,563016478237351991),(953,131956831281210),(954,8412706208291061620930),(955,132506722099376),(956,752164363649351735),(957,1089970077414260859),(958,133056343007334),(959,133057014095984),(960,16980263114),(962,14765645963),(963,932341339932147846),(964,85221413273664),(965,15704973435),(966,932345739924947091),(967,128658296397888),(968,8634112134683976319087),(971,126457662529594),(979,13892763787),(980,9335079440773289672898),(981,13960339651)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2400952,get4 s2400952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2400952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54287825b0a15 0x5601580670432 0x127422480b50855 0x18602c83c90a52) (w 0x19e1f8860707f5 0x67200ac36d0029 0xaa05ac50b09be 0x49401340c9853e)) (q (w 0x9a08bc01501c3 0x1274224842b0e2a 0xac2d0821900b2 0x9a092c11703e2) (w 0xac10c849d0286 0x45425b413b80b2 0x4ec292834f0492 0x127409281450cba))) (q (q (w 0x16427f852709be 0x86410880c9002a 0x3aa064c02b022e 0x19431440eb8742) (w 0x3240758026824b 0x68c03340c980b2 0x10c2033c0590696 0x18403384a30616)) (q (w 0x12aa030c21900b2 0x21c044806d0c0e 0x16400a838b0532 0x54030802a802b) (w 0x47c0134015804e 0x8543314061816e 0x163401582110432 0x45c147858b0192)))) (q (q (q (w 0xe842b34015802a 0x116421c406780b2 0x1641d083c900ce 0x9c02c83a10e4a) (w 0x2241b6806080cf 0x1ab2030c06706da 0x61c15b86a30452 0xdcc0ea86c30d62)) (q (w 0x85410c8211002a 0x188a033c02b00c2 0x1824028804b035e 0xadc30f80ef0f0a) (w 0x19c0ea86c3030e 0x85410c8211002a 0xbba028c02b00c2 0x70a030c2b70576))) (q (q (w 0x162c015863906b2 0x14400a828f0b1a 0xeb41b4806880cf 0x582033c37300ce) (w 0xbf404683630dca 0x54028863908c2 0x1a41e6802680d3 0xabc1bb8051051e)) (q (w 0x164013836d0742 0x1052013c0e100ce 0x25c012811101f2 0x1f40b086230136) (w 0x17c083822907be 0xffc2c587850b1a 0xa3c304828504fe 0x144013821903aa))))) (q (q (q (q (w 0xf2c00ac02b002a 0xae1f7848c804f 0x1322028c74f0669 0x131a02cc4c1063a) (w 0x1bda033c4c10642 0xf442654069802a 0xf5427a406d879e 0x1c0426540878982)) (q (w 0xbf436a40898b46 0x32604d8160816f 0x1342070c5530995 0x3ae2ce852f07aa) (w 0x134208bc385096d 0x1d02036c06d0e3a 0x148208fc59705fa 0x92a09dc4f5063a))) (q (q (w 0x541274145802a 0x69e00a82508347 0x7ca0d4c0150499 0x540fb41ab802a) (w 0x76600a8652835b 0xb20edc0150a65 0x540ef402d802a 0x7a600a85e883bf)) (q (w 0x1a5a01dc0150075 0x5436941f3802a 0x7e600a862e83ef 0x151a0fdc0150ab5) (w 0x5242c34015802a 0x14b41e884cc8403 0x8be13981ee845b 0x80428684e10f51)))) (q (q (q (w 0x1384286822f0afa 0x1cb41c84201845a 0xecc1948309045f 0x8742be835d075e) (w 0x138428681c304e2 0x131a100c22d0402 0x8b61dc85cd057e 0x6a2118c71b0a09)) (q (w 0x7b404f424780ca 0x926137821902d6 0x92e25183d10919 0x93620d83d10861) (w 0x93e28d83d1098d 0x94628883d10989 0x94e27383d1097d 0x68a12ac0650345))) (q (q (w 0x1042074259833e 0x1061fe83d109ee 0x130212dc58b0e85 0x69a12ec4f707a2) (w 0xda410042618442 0x9961e885228403 0x69a135c1c90355 0x6d4014426d8342)) (q (w 0x7c00c81c68053 0x7e110826c8033 0xa8a0dac1a104a9 0xe9c1c8426d81de) (w 0x3d400e80f684ef 0x87410d8680803b 0x9e61bc849e81eb 0x9a142c3090d6d)))))) (q (q (q (q (q (w 0x59c0fd428b8632 0x7ee241802682cf 0x3b20b3c31902cd 0x161a146c1bf0376) (w 0x138428682ef0606 0x6b2148c36b0c3e 0x15c25242958392 0xa6e1db833e8533)) (q (w 0x27e128809f01d5 0x9bc04f836b0365 0x94c2c3821b04e6 0x27e036825101d6) (w 0x8040dbc33b036d 0x1b412880eb04a6 0x148c1538658853b 0xb6c28d82010772))) (q (q (w 0x86c14e81e7068e 0x1b412882530b0e 0x27c075826f0462 0x9bc100833b0db6) (w 0x94407582530b0e 0xcec36d409f80da 0x161c1378201053b 0x1b412880eb04a6)) (q (w 0xafe3738232855b 0x2bc24680650311 0x1dc3008579014e 0xf44252828100f2) (w 0x1b24165822c8313 0x10423882bf0312 0x8c4138833b007a 0x9cc077824d04de)))) (q (q (q (w 0x94412985870436 0xab426484c7054e 0x1b4100809f07a2 0xee414a404181d6) (w 0x1b412e8201036e 0x1734020825104a6 0x27c1e880eb04de 0x161c2f780eb06d6)) (q (w 0xcec128825304de 0x106075806d0402 0x26c061824104ed 0xbd40788466813f) (w 0x94c04f81d50e8e 0xdac30f8777061e 0x80419d82510ce2 0x1b4020821901d6))) (q (q (w 0x62416a80ee8313 0x1b412882530ce2 0x9320c4c04101d6 0xf4425e41b780ca) (w 0x6dc0d3422d894a 0x7c12742418496 0x6dc0c4825d06d6 0x8c4075836f0496)) (q (w 0xa1c03a8154803f 0xedc17a80c7003e 0x8b408a836b0c3e 0x80419d836f0496) (w 0x71a00fc0eb00da 0x6e05c801b0552 0x43c07d82eb003d 0xdbc180809f0036))))) (q (q (q (q (w 0x3bc16a87170c96 0x944151836b04a6 0x1b402082010676 0x994264401b81d6) (w 0x8c418782cb0c82 0xdac127818904ba 0x10410082510546 0xa200fc0eb00da)) (q (w 0xb543258019013e 0xdac00f801b01de 0xcec12882530546 0x104075806d0402) (w 0x7d412740198312 0x8240c4825d0462 0x64075836b007a 0x100c1b082768037))) (q (q (w 0x32c07d810d065e 0x29c054803b01f2 0x4543148137027e 0x94c00c81c3077a) (w 0x187c127801b04a2 0x1b4100833b06d6 0x3ac1b7824b036e 0x93a00dc22d0462)) (q (w 0x1c6200fc1a106d6 0x902006c00d000e 0x3bc3ab822106de 0x86c0c4823101d6) (w 0x641288253043a 0x3ac00f801b00da 0xdb40c4825d0462 0x5ec1ab401981d6)))) (q (q (q (w 0x22410c81ed0f56 0x6e00c837706da 0x7e25d83d50949 0xa626683d50a55) (w 0x10600c83570111 0x1b62c283d70169 0x34c00180470d79 0x4440a9404781a2)) (q (w 0x8640f6409f8136 0xb5c061833681a3 0x33c04f816081d7 0xecc30482f50116) (w 0xd7437781d5060a 0x85403686630d02 0xa8c0c6858b0b1a 0xdac00c81f1051e))) (q (q (w 0x106020801b0566 0x1b616b80eb0721 0x10600c83570081 0x1b1a04fc2730111) (w 0xa0c087809b0d72 0x153c2df807d009e 0xc240c581950326 0x6ec04f81c50662)) (q (w 0x6414781bf04e6 0xf5426440cf8082 0xf5439140eb8a42 0x1f410241378dba) (w 0x67411b86d70432 0x33c0688041039a 0x180203ec1830032 0xb9404b803b004a))))))) (q (q (q (q (q (q (w 0x3ac2c1801f02c2 0xecc16082f7077a 0x7f41388019047e 0x674160830900fa) (w 0x33c02080d10afa 0x7340c181c90032 0x161a00fc1d503ae 0x7c044828f0b1a)) (q (w 0x640208183039a 0x1f61b483ea803f 0x224067c28f04e2 0x7c00c80410036) (w 0x10400d80ce81a3 0x4da00dc01f0032 0x182404a8093012e 0xa3c35287ab0102))) (q (q (w 0x7c068801b0432 0xf542bc401b8032 0x12fc0ce401f887a 0x10605a83d7098a) (w 0x13fa049c2a70535 0x130a04ac4c307ae 0x1b643ab40978b3e 0x136c2c340cf846e)) (q (w 0x34626383d50a32 0x240078013003d 0xd341fa873c803f 0x106c032848c82ab) (w 0x10bc03284a082f7 0x33a0bdc17b07aa 0x66c0c78197047a 0xaa067c01b0032)))) (q (q (q (w 0xa3c1a9402b8742 0x6c00c81310313 0x28409b418b803e 0x1b8209bc0a3013a) (w 0xf54246418d852e 0x1b640c541b78942 0x6400f8137031a 0x62400c418b819e)) (q (w 0x62c13780cf0036 0xa5c15081488313 0x5260c581890032 0xae41c7857d0c71) (w 0x52417e856b0a9a 0x62c13982a10032 0x33c1b982748293 0x7140a4833b0402))) (q (q (w 0x14641ea84c6819f 0xa8406783308313 0x6d41b880d0819f 0x6dc00d808704ce) (w 0x7c09b8131012e 0x3460a4833b0402 0x52419d8201085e 0x64067830706ea)) (q (w 0xdd406841318292 0xc1c09883d50836 0x33e0a48019019e 0x34626383d70a29) (w 0x10414b81e70179 0x640448271013e 0xa5c137807d019e 0x27c04482710082))))) (q (q (q (q (w 0x13c2020c019019e 0x1f600d84c107ae 0x1d4204fc35f0e71 0x2f602082a30036) (w 0x68405e826b07d5 0xdb41b480d1012a 0xee4151820906d6 0x6414780890082)) (q (w 0x1d0c1d483308113 0x2561ae83890386 0x18ac39382c30b75 0x58406c80990d32) (w 0x1d5c17e84610902 0x9fc3a182a303c6 0x6400f8137051e 0x104a05ec0410036))) (q (q (w 0x6c10d829f0c72 0x22411080bd012a 0x1040f780190082 0x25600c87650032) (w 0x6404a81830f01 0xca40f740958442 0xd7411783de819f 0x33c147858b0e86)) (q (w 0x6402082bb0612 0xd7435540cf8112 0x4c62a684dc81a3 0x3441d782bd04b5) (w 0x2240208019051e 0x67c33440cf819e 0xac0bd81a7026a 0x2541bc83bd036e)))) (q (q (q (w 0x2440b740d1819e 0x10340e5807307da 0x21408e84cf085e 0x69c0a2834506fe) (w 0x6841538093056a 0x2541cf83bd076e 0x622039c019019e 0xac4194807301a2)) (q (w 0xebc04b815701d6 0x8ec11383df0c72 0x2f41518743046a 0x4dc00f833b051e) (w 0x640208089019e 0x6c204874280e7 0x1040448137003e 0xa3c06780730052))) (q (q (w 0xa3c3a140858032 0x21417e86af0123 0x4dc00f80730052 0x640208089019e) (w 0xa617e81e0803f 0xecc09187450721 0xa8a039c35f0546 0x6427584d301ea)) (q (w 0x1f400d80870082 0x3fc0b74085803e 0xec19c80be8113 0x14dc1c8813f0112) (w 0x21417b83090652 0x13b42778157054e 0xdac20086390766 0xa8c3a1807306ba)))))) (q (q (q (q (q (w 0x13041de83b9076e 0x134c27580870402 0x10400f807d0036 0x6600c828f0032) (w 0x6e0fc85c5004d 0x6a00fc019004d 0x10600c859b009e 0x441ee83a900d9)) (q (w 0x7cc22d401183da 0x1b203ec3e107b6 0x1994003819d06ba 0x11e403e400783da) (w 0x75c00880070de2 0x18fc1b480190406 0x102003c2fd06da 0xdbc1b480070ab2))) (q (q (w 0x6a003c2fd06d6 0x34c2ac80410b5e 0xdbc1b480190aae 0x1d32008c2fd06d6) (w 0x1784121401b808a 0x16c10281290046 0x1a7c025819d0afa 0x1c1af80110162)) (q (w 0x6c1b6863f03da 0x1a3c340400786d6 0x4418480068023 0x7b41b5836d0c7e) (w 0x16641c840078f56 0x15343a0401185ae 0x150c01d404185fa 0x1e10c80068077)))) (q (q (q (w 0x18441d880cb08ed 0x13040b28026808b 0x64003836f0926 0x49c16a839080db) (w 0x134c00885370052 0x1c9a008c2fd09d6 0xd7c29b82d7021a 0x11dc15980450022)) (q (w 0x1c03686110762 0xda4274401186d6 0xbc2003c011000e 0xd7402f40118566) (w 0xba2014c2a30766 0x50c2aa40458166 0x1f618f802680db 0x2161bb82590715))) (q (q (w 0x5a4042829f0409 0xddc13d808300c6 0x2160f281dd06d6 0x12342a181d90945) (w 0x13c2b9831f051e 0x7940ee81f1010a 0x21624d8371093e 0x21401987030105)) (q (w 0x6e4019c37704f6 0x1d82042c491092e 0x13c2c780bb0046 0x30416e40878006) (w 0x2261b582c9065e 0x1232049c04f0ebd 0x122c21b801907b2 0x25602780f901fa))))) (q (q (q (q (w 0x13c04a80250c45 0x1aa406f864c812b 0x1804056864f020a 0x1b1424640978006) (w 0x128c10c83f9093a 0x81c341827b012e 0xc2458601004a 0x21e04a804f010e)) (q (w 0x13c2d782c701f5 0x25401c8190812b 0x25e02782050406 0x2c01a82630d0d) (w 0x21c02780950322 0xf7404280b8815b 0x114c30080990eaa 0x81c248803901a6))) (q (q (w 0xe6043804f015a 0x75c229803307b9 0x2b410380390b5e 0x188a019c087009e) (w 0xcc043804f012a 0x33403b84528073 0x1d8c04380330072 0xcc0278491092e)) (q (w 0x6401586308067 0x126419081e88073 0x127c1b48038810b 0x15c2468019010a) (w 0x2141b58038810b 0x122c24680570926 0x1292019c033086e 0x16ea01cc4bb0286)))) (q (q (q (w 0x952042c0990612 0x1b64003408784d2 0x2b6147868c812b 0x2c60a1836b0a55) (w 0x186c2be81070c71 0x7543b640b9842e 0x119415783ea817b 0x15aa05fc19703a2)) (q (w 0x1862060c76f018a 0x4c2062c3b7067a 0x169c3c8831b05fa 0x14ec01340cb87b6) (w 0x33e0b28298819b 0x163c2e387670c01 0x83a068c04f0de6 0x13c37980d10036))) (q (q (w 0x1b0a00dc04f0e8e 0x3461ba83790c3e 0x34e10c8211073e 0x1bcc107857f0b1d) (w 0x12d2075c6f5009e 0x6c10c80d3022e 0xa64395855700ae 0x4ac0cf826081a7)) (q (w 0x157c074828100c6 0x1cac03c81d70f4e 0x155c07582890aae 0x86406840eb8e56) (w 0x34c075801b0422 0x6e1cf872b0aae 0x6e00d80570871 0x198408880c907bd)))))))) (q (q (q (q (q (q (q (w 0x24c147827f0ea6 0xdec07c86010e62 0xdd40278005015e 0x163c02b84bd0cee) (w 0x16ac1bd85a48127 0xdc01a80e90a72 0x13c2c780930006 0x1ac1bc85fe806b)) (q (w 0x1bc02786f3041e 0x1cac2ab801b006a 0x16a00dc0570956 0x36a01ac19306ba) (w 0xe7426440378576 0x99c0d4405b894a 0x32600480ca8127 0x3ca01ac19b0069))) (q (q (w 0x7b418740cb8b52 0x34e0f685da81a3 0x3206dc7ab0365 0xf4c1c3400d814a) (w 0x3a60be81b0814b 0x322075c3d5004d 0x63c01a40c9801e 0x3ce1e98014806b)) (q (w 0x7a05ec00f0179 0xd3c0aa40f58532 0x156207fc2210ba2 0x3fc0d4410586d2) (w 0x5040328559076e 0x16e43c586130e7e 0x91408284fd0012 0x5540c3834c81ff)))) (q (q (q (w 0xd6c03b843a820b 0x156408282830196 0x32e1ca828f0b16 0x88439f84fd048d) (w 0x1e2c30982450196 0x16c2ac836901fe 0x32c1b9838a8197 0x12ea065c5590f16)) (q (w 0x122a07fc419028e 0x57c25e40398072 0x1462082c5ad0872 0xbd2083c4f50642) (w 0x1e2201bc2ef006e 0xbec2f0411780f2 0x180208ec04f0406 0x13c37385790176))) (q (q (w 0x9f43b586008177 0x13c37385790176 0x2cc3c780268177 0xa6400c805b0c02) (w 0x15ec2a54123809e 0x131425f81230e8e 0x15ec04b4123809e 0x131425f86750506)) (q (w 0x45c2bc878d022e 0x188c05d40978246 0x1b9c2bc858f0046 0x1b0a05dc097009e) (w 0x26c30f816107be 0x84408882290476 0x131425f875300be 0x9407c86010e62))))) (q (q (q (q (w 0x9f408e8207035e 0x13c08b8079012e 0x942f880ba804b 0x9602784c5097e) (w 0x25e2658315098d 0x99c0d180650e6d 0x122c1cd849e8177 0x2ee0d080bb0223)) (q (w 0xe2c2ac81d509d2 0xdac3be836f06da 0x274050877a822f 0x2ec1c5411d8146) (w 0xdac3be836f06da 0xe6c25482f28177 0x17740b5829107d6 0xdb41b5868d0ab2))) (q (q (w 0x13a208bc11d022e 0x2fa05dc1170176 0x2fe2ac868d0526 0x45e254839b09c1) (w 0x2b404f807302c5 0x1a3404d835f06d6 0xc140b040738176 0x7040ce8681006a)) (q (w 0x1a342ac80ad0546 0x45c05f80bb023a 0x2b41da403580e6 0x1cc3bd830501b2) (w 0xa8a04dc68d0ab2 0xefc0d58209015a 0x75427481a10392 0xe6c266409f8ab2)))) (q (q (q (w 0x26c00840bf894a 0x1a342ac877b060a 0xe341d9401180e6 0x4434680990e5a) (w 0xbba008c68d051e 0x1a342ac83a9013e 0x1cc04f83ea80e7 0xdb41ae877d09f2)) (q (w 0x441c8836b0566 0x4605d868d006a 0x134201ac3810945 0xe5c2544073872e) (w 0xda4008409989ce 0x26e16680a48023 0x141a04fc24904d9 0xc8421040a5862a))) (q (q (w 0x12dc18984b48177 0x49e08682d28247 0x4a62ee828d0339 0x43e3b780c1021d) (w 0x3d209ac3710ab1 0x1cc252413780ce 0x131c19180f480e7 0x4f41ba811a81eb)) (q (w 0x4f63a9878a8237 0xeca09fc0030de9 0x1a4c11d81090cd6 0x6c056805f0a96) (w 0x1dfc05f814983e2 0x4f4004801906ea 0x4f63c5872f0f16 0x4f609e83750d19)))))) (q (q (q (q (q (w 0x1e2c09e81d500c1 0x22c056860880c3 0x1842ac811703aa 0xde430f406186ea) (w 0xdd42ac81d505ea 0xddc382406180c2 0x75c00585f9005e 0x2e40a4877e8017)) (q (w 0x187c005857d0102 0x1a3408e80bf017a 0x18400780190ab2 0x1a425d400b86ea) (w 0x18607e8574805f 0x1842c9813b005d 0x31c2dc8019099e 0xbe25d814b09f6))) (q (q (w 0x127a030c0110a55 0x51c0a0852b06de 0x112c0af81730103 0x10b426680190a5a) (w 0x2fe02b84b8815b 0x14f205ec0bd06cd 0x20424284cd0032 0x206266842d0816)) (q (w 0xbf43b78621021d 0x43c142805c822f 0x81c1768088821f 0x6bc05980450b96) (w 0x1492022c04d05c6 0x5d42664015802a 0x2fc056404d81fa 0xe5c1b284cc8113)))) (q (q (q (w 0x13605f804c815b 0x3aa020c0b70081 0x2b425c40b3817e 0x7542ec40ad818e) (w 0x3ae0d286e2816f 0x22408ec28f08c1 0x4f62d981728277 0x9e400c80bf0162)) (q (w 0x2fc00f40b1899a 0x64c2eb8090828f 0x5260a184cc8123 0x13341db80bf0279) (w 0x9c0308149028e 0x1c42030c0bf0032 0x1a7c07887770c1a 0x143417581ff0406))) (q (q (w 0xc8427982190102 0x1d428b83150a4a 0x14b40588483015a 0x43409d80d6815b) (w 0x20428680ad066a 0xc8427982190906 0x2c428b83150a4a 0xee40268334815b)) (q (w 0x149419084f30432 0x2c428b8061062a 0x76195801c809b 0x4bc00e86ff066d) (w 0xc8427982190102 0x2c428b83150a4a 0x56c056804d0772 0x12e403084cd0a5a))))) (q (q (q (q (w 0x1184060846e803b 0x86400e828f0e66 0xc54190852509e6 0x145c04080610906) (w 0x34a00ec0b10c3e 0x13617e809106de 0x1384286821903f6 0x2c00c80b1017e)) (q (w 0x2c00a801d093e 0x640588517017e 0x133200ac01d093e 0x5427983210166) (w 0xdbc29580b10a2e 0x582030c01d093e 0x1842ac811f08c2 0x143410e86e50afa))) (q (q (w 0xdbc058808109c2 0x87a040c01d093e 0x156436d8081002a 0x24600e849f06f6) (w 0x64c1f581c903b5 0xdec104828f0122 0x13cc28b85eb0342 0x2c40408525002a)) (q (w 0x2fc013801d093e 0x5427983210032 0x149200ac0b10a2e 0x14ac133842d0ac6) (w 0xa3c1b782a3009a 0x143400a80610ab2 0x64058851709c2 0x22400e849f099a)))) (q (q (q (w 0x18d434d814c802b 0xda400a401d822a 0x18d4072814c804f 0xdcc00a404d822a) (w 0x20605d842680c3 0x48408c80550259 0x5202ac0cb051e 0x40c269408986e2)) (q (w 0x162a048c1810306 0x6403440ad851e 0x2c600c81e880d3 0x52059c3750029) (w 0x640bb40bb8556 0x30600c8170817f 0x8ca06bc2290029 0x641d140e58676))) (q (q (w 0x40e00c817281e3 0x52086c33b0c3d 0x641ec40158d5e 0x48600c81f68233) (w 0x1a3202ec33b00b9 0xcec046412d8676 0x4ee19d8414811b 0x44209ec0190755)) (q (w 0x6414541118676 0x33600c80cc828f 0x1f2087c33b021d 0x2940ce40198032) (w 0x11fc01b81cf016a 0x33c00f40378456 0x2961cc801e80fb 0x2d6255831d0969))))))) (q (q (q (q (q (q (w 0x212078c2f701e1 0xa3c1da80dd0112 0x4820a4c0270612 0x4c1b581310192) (w 0x1f6008807c8193 0xbcc01d8325000d 0x1f436a83310216 0x4bc064857d05aa)) (q (w 0x52406783090142 0x7c41c7800680fb 0x18ac00f86110666 0x37406c8011021a) (w 0x1f41da847b059e 0x1f60a480cf0612 0x32625280390205 0x13ec26485490a25))) (q (q (w 0x32408a814d0cce 0x1b94046803b0732 0x55c067812f021a 0x2360a4807d00ba) (w 0x13ec0a1804d0181 0x534067812f0076 0x72026c399022a 0x1f402e815701ba)) (q (w 0x50c017401d8292 0x53c0a6804d003a 0xe6403e805d02ae 0xea00ec149022a) (w 0x742648667058a 0x3640ab812f022a 0x374184808d0666 0x3240a4807d00ba)))) (q (q (q (w 0x1740ab80cf025e 0xbc200ec14900fa 0xc2419980d90586 0x17406e801d011a) (w 0x10fa00ec14900fa 0xc1c109402f827a 0x184426d85070b0e 0x1e289831d000e)) (q (w 0x131c0a0836f0931 0x1c07e83c7017e 0x1e213822b098e 0x134201dc317096d) (w 0x13aa026c1050d12 0xadc19080370ada 0xaec15c819b032a 0x27405086cd09b2))) (q (q (w 0xe4c00f80378146 0x28c1c9801e80bb 0xdc03ec0a1013a 0x125a01bc02706d6) (w 0x1d9401b408d819e 0x142201bc36f011a 0xc5c18984eb0d86 0x1f41938199056e)) (q (w 0xdc079850e80fb 0x1f404486cd0c5a 0x1f605180a1013a 0x28c059837900b9) (w 0x12c202ec0a1013a 0x174391855106aa 0x28404e846b006e 0x142c09c80fd0146))))) (q (q (q (q (w 0x15c258403780fa 0xa8a01bc765006e 0x414252405d861a 0x17c02e404d809a) (w 0x1f601b8185044e 0x23601b818503a5 0x1c0c3b180210c01 0x13c0c2807b00e2)) (q (w 0x8601b8053011a 0xdc0c280d700bd 0x2360c2876280bf 0x27601b807b00fe) (w 0x86404e85c10149 0x17c0f8801b0042 0x17e02980708043 0x95c12f807f00f9))) (q (q (w 0x8c049805c80e3 0x1c41c5805f0096 0x86010822100c6 0x8e4011c0e50165) (w 0x8403780530546 0x17411b802280bb 0x8e010806f00a6 0x2c0f8801b003d)) (q (w 0x23202fc5c100bb 0x86402f4071806e 0x6142ff86f080bf 0x1ec038805f06f2) (w 0x1ac037802300fe 0x1832010c0530042 0xdc2be4023806e 0x17e01b858680a7)))) (q (q (q (w 0x15ea037c0370e85 0xdc30d4071806e 0x1f601b80ee80f7 0xa2006c0370019) (w 0xdc05c4029806e 0x23601b809480ff 0x1dd2049c037013d 0xdc05e4095806e)) (q (w 0x27e01b8128813b 0x3f40ab80370081 0xde0a180bf00da 0x5f40bf839b0c75) (w 0x514134841c8083 0x138c043841c8143 0x18426a8179004e 0x272020c4a70082))) (q (q (w 0x175c03740a38176 0x19c2037c193051e 0x28426a40a580fa 0x123c0be817906f6) (w 0x123c1b784e30082 0x38c06640418082 0x2e602b84b68143 0xa9205dc0630345)) (q (w 0x15bc05ec4bd009a 0x6ac01681c903be 0xb7c00d83c700ae 0x82c10680e8805b) (w 0x6c00083e7005a 0x10402b84af08aa 0x12f4026875c8003 0x6b40e4856f04fe)))))) (q (q (q (q (q (w 0xf1c1108001007e 0x51411280570036 0x2bc32a836f0976 0x122c041866d002e) (w 0xa642ae8057019e 0x12cc0d0810d0176 0x602b83fb0036 0x15c144828f0179)) (q (w 0x5c14a8608802f 0x10c22b84730976 0xf1c000803d0092 0x12cc0d082990aba) (w 0x26a000c0570036 0xa6402b84bb01fe 0x405c84b308e6 0xdec245400180ae))) (q (q (w 0x1d2200bc0cf00ae 0x4ac000836f00ae 0x33c02b848b002e 0x33c02b848b0166) (w 0x33c02b848b06f2 0x184400bc01f0003 0x7e1bc81108037 0x5a016c0010265)) (q (w 0x8ac00b403d8646 0x1060a0813c807f 0x2fa021c00100d9 0x408140578002) (w 0x20e000855480db 0x3ca04dc0010bf9 0x40a340b98002 0x2f6000865e8177)))) (q (q (q (w 0xda00cc0010031 0x405040378002 0x1be056806e8003 0x1e43d38021050d) (w 0xc4c223402183ae 0x2861cc801680f3 0x132425a87710a41 0x5a05fc5230936)) (q (w 0x1c7c37e40c1872a 0x1824010808f0042 0x33600880168193 0x15a067c6e301b5) (w 0x30c00640d781fa 0x190c006c0f90236 0x3e400280030e62 0x147a061c0af0092))) (q (q (w 0x5c03387970b86 0xde43a9811d025a 0x1400680c30166 0x3e407e80030e62) (w 0xe03580af0092 0x1639781d50191 0xfa2006c0250981 0x7e2024c45d062e)) (q (w 0x132c18c8317001a 0x1ae30a80d4801b 0xc4c18e809109bd 0x22c0c1806a8123) (w 0x1bcc269406b811e 0x10ca035c06b0116 0x19bc03a815102ba 0x31c05685770132))))) (q (q (q (q (w 0x5a03ac08b08ae 0xc64058408b825a 0xb6032802c811f 0x5a032c19f010d) (w 0x16e400b40af8626 0x60c03a82f48187 0x11f424c40758026 0x146418d8520818f)) (q (w 0x1e603c844881ab 0x13da06cc0f703f1 0x12ac27a84930ee2 0x3c402840db8982) (w 0x15a028c35102b6 0x21c20d40dd8212 0x1fc0298004810f 0x14e07580a4800b))) (q (q (w 0x1c603e80710d39 0x58203ec10d0d65 0x47408f85fb010a 0xa242ca406f80de) (w 0x2961118016810b 0xfea03dc07b0409 0x6f406940e581ba 0x7e2069c2fd0ad6)) (q (w 0x1b4406740e9827e 0x18417e800500fe 0xc8421f40cf83aa 0x3be3c7801681d7) (w 0x5a02ac0550729 0xec25540f18222 0x149c18b84f48077 0x126419180b081e7)))) (q (q (q (w 0xd6067803481ef 0x1d2067c10d0139 0x3b203ac009001e 0x1fc00282fd0da2) (w 0x1b0c0f5868a800b 0x1fe0ea809d05de 0x1be405b807700d5 0x7c40108023013a)) (q (w 0x1ae07584448047 0x24c15182d501a1 0x7e2049c2190492 0x38c29d409d81f6) (w 0x13e02781f8816f 0x7e2068c58903f1 0x163c0fc40eb8de6 0x3e610781f881db))) (q (q (w 0x7e207dc15303f1 0x2ac0fc40fd8d06 0x40e071813a8157 0x7e2019c03303f1) (w 0x940fc41098e66 0x42e0718116804b 0x7e2087c0e3021d 0x1e1c0fc4045808a)) (q (w 0x45e32a81f8822b 0x7e2018c03103f1 0x49c0fc40038006 0x28e07180a28237) (w 0x1d2067c0e3019d 0xf424c4075830e 0x38e09e844c807b 0x3f208ec0e10085))))))))) (q (q (q (q (q (q (w 0x4f422740d381a6 0x414021411f8286 0x1e5c10c80d2820b 0x1122069c0170ee6) (w 0x25c0a18315027a 0x4842d880428243 0x34c00b806f012e 0x864085409780ea)) (q (w 0x5c14780b70762 0x940334097812e 0x2de04b8017020a 0x12cc26387710a35) (w 0x25c00b80b70646 0xe2c2e68086812f 0x4bc1118061004a 0x2de07284b6810f))) (q (q (w 0x3840ac80dd07e5 0x21c0a180b700da 0x26c20d4087812e 0x88c05480610716) (w 0x159204dc12f098e 0x25c043809b0cfe 0x21c03a806e810f 0x21c0828072810f)) (q (w 0xac0714073812e 0x133c25d812f010f 0x25e066807380e6 0xe4204dc1410249) (w 0xd74396816105b2 0xa8c0148095042a 0xa3c23f85e500be 0x42403a8073012e)))) (q (q (q (w 0x40398027021a 0x11fa014c0730022 0x434014809700fe 0x232014c073004e) (w 0x17e03a81f10bca 0x2ac177832d01f5 0x13c0ea80230e8e 0xa4086805f0047)) (q (w 0x33c039802700e6 0x4da014c073004e 0x4601480730022 0xdb41c5809b0101) (w 0x4bc00880970f2e 0x1cc013802900e6 0x322014c3770023 0x1160ea804500e2))) (q (q (w 0xee00880170076 0xec39480c50059 0xa41c584bb0072 0x340584029825e) (w 0xb60a1802e801b 0x3cc01683170239 0xa400680b1008a 0x124058400d8022)) (q (w 0x3c00984a9022a 0xdc004c00d0012 0x20a006c4a50976 0xe4006800f809a) (w 0x3609784bb094a 0xe7c391856908c1 0x4e08d8037003a 0xe2c01583c30835))))) (q (q (q (q (w 0x10c09784d106ee 0x240088013009a 0x2407184ce8013 0x24267860f001a) (w 0x12940b684b68013 0x132a006c0090976 0x4e0068009011e 0xe6c02b80e700d1)) (q (w 0x4c00680090286 0x4c05d85268027 0x36006839b0012 0xa740ea809f00a5) (w 0x2942db801386ee 0xa600680090022 0x2c425d80370115 0x36a016c029001a))) (q (q (w 0x40a017c325025e 0x864087403b8096 0xdc009802e8087 0xa400680090022) (w 0x4c27a4029805a 0x4401683250052 0x2603a800d0012 0xdac00480890021)) (q (w 0x1dc07640098022 0x10a40208446801b 0x4e00480a08023 0xe6426580af0991) (w 0x10403c40298012 0x10aa017c429005b 0xa40178313005a 0xa600480130246)))) (q (q (q (w 0x2e4259402d804e 0x2402a84bb0112 0x12dc014802d025e 0xde004803e805f) (w 0xe740a180dd080d 0xdc02d85b90dda 0x222017c02f0012 0xa6016802f0052)) (q (w 0x3b2016c09109b9 0x162017c04f022e 0x9600480a5004a 0x16c012808901dd) (w 0x16c26480190012 0x1941c540378012 0x8641bb80fd0832 0x12ec0098535016a))) (q (q (w 0x4e0048029025e 0xa400e87790061 0xdc0a180130012 0x21c01b814301ae) (w 0x4e0098037025e 0x3f403d80df0029 0x364068809d0552 0x4bc02780eb008e)) (q (w 0x184044801d0012 0x4c044801b0052 0x4e097800900aa 0x4c01b85490b79) (w 0x5600480cb0226 0x5c00a80090269 0x12d200ac0090186 0xdc00a831f0022)))))) (q (q (q (q (q (w 0x334008c0090026 0x29c031802e8027 0x171400486350c52 0x2401386110a6a) (w 0x50421440158022 0x1e3c003831b002a 0x1e00980110012 0x1e003836b0021)) (q (w 0x352008c0090182 0x1e3c00384ad0ee2 0x1c04980090a6a 0x240088611005a) (w 0xc7c05f40138052 0x12ec01c800e802b 0x3e003812f094a 0x1c268811f0a5d))) (q (q (w 0xac3b4401b801e 0x4bc007801b004a 0x4bc00a80130112 0xdac00480070022) (w 0x2cc01940078026 0x1c0194009800e 0x46115805d001f 0x3c2009c379001d)) (q (w 0x3432b4015800e 0x3ac027802101f2 0x440078003001b 0x4603e80038026) (w 0x44006c0e90019 0x8c0014011801e 0x3c0068011021a 0xe009800f0166)))) (q (q (q (w 0x12742508735082d 0x360018007091a 0xc006800b0001 0xc003803c8003) (w 0x184c0888034801b 0x400680070922 0x2c07a8002801b 0x1740064011801a)) (q (w 0x10c028851a8027 0x12cc28c82190166 0x400180130646 0x6008800d0016) (w 0xc00085c50025 0x123408881668003 0x127400180a3000e 0x41bc8001000e))) (q (q (w 0x32404284a28017 0xc01d81d5000a 0x1284248848b091a 0x400180a3000e) (w 0xde400040058016 0x640014005800a 0x1400386130936 0x3da000c00106f2)) (q (w 0x122c001802706d6 0x41b78001000e 0x10dc08081188003 0x1c246848b093a) (w 0x2c407f80b68007 0x16000847f014a 0x14000847f0199 0x2ca004c0030012))))) (q (q (q (w 0x11fc0668009000a 0x3c1bc80058002 0xe00283790006 0x160568099002d) (w 0x260008007018d 0x2e00383790919 0x7c1cc806f0259 0xe0018007002e)) (q (w 0x1c24983250065 0x2c033400d8002 0x56405e400b8002 0x43cb806b0102) (w 0x341bc80030016 0xde4083400b8006 0xc00680010016 0xc1b780148007))) (q (q (w 0x2c1b780088017 0x1b2001c00306d6 0x123421b81590056 0x2ca004c0070916) (w 0x9a004c0090006 0x12001c0090006 0x426984db0642 0xc24883790006)) (w 0xe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h79 h80 h93 h95 h109 h111 h112 h123 h125 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2400952 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z2006 u111 111),(R Z3906 u72 72),(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z761 79),(R (R u109 Z2324 109) u111 111),Z4029,(R u79 Z761 79)⟩,⟨Z1191,Z2783,Z4121,Z1191⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z3092 u59 59) u188 188),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u65 Z128 65),Z2064,(R Z3928 u76 76),(R u65 Z128 65)⟩,⟨(R u82 Z912 82),(R u112 (R u80 Z2479 80) 112),Z4048,(R u82 Z912 82)⟩,⟨(R u82 Z1323 82),(R u63 Z2823 63),Z4160,(R u82 Z1323 82)⟩,⟨Z1763,(R Z3198 u190 190),Z1763,Z1763⟩⟩,⟨⟨Z310,(R u98 Z2160 98),(R Z3950 u78 78),Z310⟩,⟨(R u82 Z1000 82),(R (R Z2619 u59 59) u179 179),(R Z4067 u96 96),(R u82 Z1000 82)⟩,⟨Z1400,(R (R Z2934 u59 59) u185 185),Z1400,Z1400⟩,⟨(R u98 Z1837 98),(R u63 Z3239 63),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R u123 Z2212 123),Z4006,(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R u82 Z1120 82),(R Z2721 u181 181),Z4098,(R u82 Z1120 82)⟩,⟨(R (R (R Z1547 u78 78) u93 93) u96 96),Z3007,(R (R (R Z1547 u78 78) u93 93) u96 96),(R (R (R Z1547 u78 78) u93 93) u96 96)⟩,⟨(R u34 Z1916 34),Z3613,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2011,(R Z3914 u72 72),(R u65 Z27 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2329,Z4033,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1202,Z2794,Z4144,Z1202⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u123 Z3099 123),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u109 Z2096 109),(R Z3935 u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨Z935,Z2513,(R Z4052 u93 93),Z935⟩,⟨(R u82 Z1331 82),Z2897,Z4164,(R u82 Z1331 82)⟩,⟨Z1781,Z3220,Z1781,Z1781⟩⟩,⟨⟨(R u79 Z343 79),Z2183,(R Z3957 u78 78),(R u79 Z343 79)⟩,⟨Z1038,(R Z2643 u119 119),(R Z4074 u96 96),Z1038⟩,⟨Z1429,(R u123 Z2941 123),Z1429,Z1429⟩,⟨Z1852,(R u63 Z3246 63),Z1852,Z1852⟩⟩,⟨⟨(R u79 Z551 79),Z2233,Z4014,(R u79 Z551 79)⟩,⟨(R Z1151 u151 151),Z2732,Z4103,(R Z1151 u151 151)⟩,⟨(R u63 Z1566 63),(R u127 (R u123 Z3045 123) 127),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u98 Z1942 98),Z3756,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u112 Z2039 112),(R (R Z3918 u76 76) u78 78),(R u65 Z31 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z2361 109),Z4037,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1234 u72 72) u96 96),Z2805,Z4152,(R (R Z1234 u72 72) u96 96)⟩,⟨(R u98 Z1735 98),(R Z3123 u128 128),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z232 65),(R u109 Z2109 109),(R Z3939 u76 76),(R u65 Z232 65)⟩,⟨Z961,Z2539,(R Z4058 u93 93),Z961⟩,⟨(R (R Z1363 u59 59) u155 155),(R (R Z2906 u119 119) u128 128),(R (R Z1363 u59 59) u155 155),(R (R Z1363 u59 59) u155 155)⟩,⟨Z1795,(R (R Z3225 u125 125) u128 128),Z1795,Z1795⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z2196 u59 59) u171 171),Z3982,(R Z349 u72 72)⟩,⟨(R Z1071 u93 93),Z2679,(R Z4078 u96 96),(R Z1071 u93 93)⟩,⟨(R Z1471 u157 157),Z2966,(R Z1471 u157 157),(R Z1471 u157 157)⟩,⟨(R u109 Z1886 109),(R u63 Z3268 63),(R u109 Z1886 109),(R u109 Z1886 109)⟩⟩,⟨⟨(R Z562 u76 76),(R u112 Z2261 112),(R Z4019 u96 96),(R Z562 u76 76)⟩,⟨Z1158,(R (R Z2748 u119 119) u125 125),Z4110,Z1158⟩,⟨(R Z1628 u160 160),(R u127 (R u123 Z3055 123) 127),(R Z1628 u160 160),(R Z1628 u160 160)⟩,⟨Z1958,(R (R Z3895 u72 72) u76 76),Z1958,Z1958⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u112 Z2045 112),(R (R Z3924 u76 76) u93 93),(R u65 Z115 65)⟩,⟨(R u82 Z906 82),(R u63 Z2399 63),Z4044,(R u82 Z906 82)⟩,⟨(R Z1282 u93 93),(R u63 Z2815 63),Z4156,(R Z1282 u93 93)⟩,⟨(R u98 Z1740 98),(R u63 Z3135 63),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z2148 98),(R (R Z3945 u78 78) u93 93),(R u65 Z239 65)⟩,⟨Z967,(R u98 (R u82 Z2583 82) 98),(R Z4062 u93 93),Z967⟩,⟨(R u123 Z1382 123),(R Z2911 u128 128),(R u123 Z1382 123),(R u123 Z1382 123)⟩,⟨(R u98 Z1826 98),(R u63 Z3234 63),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u65 Z452 65),(R u123 Z2204 123),(R Z3988 u96 96),(R u65 Z452 65)⟩,⟨(R u82 Z1107 82),Z2696,Z4090,(R u82 Z1107 82)⟩,⟨Z1503,Z2997,Z1503,Z1503⟩,⟨Z1894,Z3317,Z1894,Z1894⟩⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R u109 Z2309 109),Z4023,(R u109 (R u79 Z659 79) 109)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2755,Z4117,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R u127 (R u123 Z3062 123) 127),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨Z1985,(R Z3901 u72 72),Z1985,Z1985⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2008 u111 111) u119 119),(R Z3907 u72 72),(R u65 Z24 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u109 Z2325 109) u111 111) u125 125),Z4030,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1192,Z2787,Z4122,Z1192⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z3093 u59 59) u188 188),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u65 Z129 65),Z2067,(R Z3929 u76 76),(R u65 Z129 65)⟩,⟨(R u82 Z914 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4049,(R u82 Z914 82)⟩,⟨(R u82 Z1325 82),(R u63 Z2824 63),Z4161,(R u82 Z1325 82)⟩,⟨Z1777,(R Z3199 u190 190),Z1777,Z1777⟩⟩,⟨⟨(R u79 Z340 79),Z2166,(R Z3954 u78 78),(R u79 Z340 79)⟩,⟨(R u82 Z1007 82),(R u123 Z2622 123),(R Z4068 u96 96),(R u82 Z1007 82)⟩,⟨Z1401,(R (R Z2935 u59 59) u185 185),Z1401,Z1401⟩,⟨(R u98 Z1838 98),(R u63 Z3240 63),(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨Z512,(R u123 Z2216 123),Z4008,Z512⟩,⟨Z1129,(R Z2722 u181 181),Z4099,Z1129⟩,⟨(R u63 Z1557 63),Z3013,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u98 Z1932 98),Z3632,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2015,(R Z3915 u72 72),(R u65 Z28 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u112 (R u109 Z2356 109) 112),(R Z4034 u93 93),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1212,Z2799,Z4146,Z1212⟩,⟨(R u98 Z1730 98),(R u123 Z3100 123),(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R u109 Z2097 109),(R Z3936 u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨Z948,Z2525,(R Z4053 u93 93),Z948⟩,⟨(R u82 Z1332 82),Z2898,Z4165,(R u82 Z1332 82)⟩,⟨Z1789,Z3221,Z1789,Z1789⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z2191 u59 59) u171 171),(R Z3958 u78 78),(R u79 Z344 79)⟩,⟨Z1053,Z2647,(R Z4075 u96 96),Z1053⟩,⟨Z1455,(R u123 Z2952 123),Z1455,Z1455⟩,⟨(R Z1877 u45 45),(R (R u63 (R Z3247 u59 59) 63) u191 191),(R Z1877 u45 45),(R Z1877 u45 45)⟩⟩,⟨⟨(R u79 Z555 79),(R u112 Z2250 112),Z4016,(R u79 Z555 79)⟩,⟨(R Z1153 u151 151),Z2736,Z4107,(R Z1153 u151 151)⟩,⟨(R u63 Z1568 63),(R u127 (R u123 Z3049 123) 127),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u98 Z1943 98),Z3773,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2040,(R Z3921 u76 76),(R u65 Z32 65)⟩,⟨(R u82 Z901 82),(R u109 Z2363 109),Z4038,(R u82 Z901 82)⟩,⟨Z1235,(R u63 Z2808 63),Z4153,Z1235⟩,⟨(R u98 Z1736 98),(R u63 Z3125 63),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z233 65),Z2114,(R Z3942 u78 78),(R u65 Z233 65)⟩,⟨Z962,(R u34 (R u18 Z2551 18) 34),(R Z4059 u93 93),Z962⟩,⟨(R (R Z1364 u59 59) u155 155),(R (R Z2907 u119 119) u128 128),(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩,⟨Z1796,(R (R Z3226 u125 125) u128 128),Z1796,Z1796⟩⟩,⟨⟨(R u65 Z447 65),Z2198,Z3984,(R u65 Z447 65)⟩,⟨(R Z1074 u93 93),Z2680,Z4080,(R Z1074 u93 93)⟩,⟨(R Z1472 u157 157),Z2977,(R Z1472 u157 157),(R Z1472 u157 157)⟩,⟨(R u109 Z1887 109),(R u63 Z3269 63),(R u109 Z1887 109),(R u109 Z1887 109)⟩⟩,⟨⟨Z575,(R u112 Z2266 112),Z4020,Z575⟩,⟨Z1161,(R (R Z2750 u119 119) u125 125),Z4111,Z1161⟩,⟨(R (R Z1629 u16 16) u160 160),(R u127 (R u123 Z3056 123) 127),(R (R Z1629 u16 16) u160 160),(R (R Z1629 u16 16) u160 160)⟩,⟨(R Z1979 u167 167),(R (R Z3896 u72 72) u78 78),(R Z1979 u167 167),(R Z1979 u167 167)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u112 Z2051 112),(R (R Z3925 u76 76) u96 96),(R u65 Z117 65)⟩,⟨(R u82 Z907 82),(R u112 Z2472 112),Z4045,(R u82 Z907 82)⟩,⟨(R Z1286 u93 93),(R u63 Z2817 63),Z4157,(R Z1286 u93 93)⟩,⟨(R u98 Z1742 98),(R u63 Z3137 63),(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R u98 Z2151 98),(R (R Z3946 u78 78) u96 96),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨Z969,(R u98 (R u82 Z2586 82) 98),(R Z4063 u93 93),Z969⟩,⟨(R u123 Z1387 123),Z2912,(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨(R u98 Z1827 98),(R u63 Z3235 63),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z455,Z2205,Z3992,Z455⟩,⟨(R u82 Z1109 82),Z2697,Z4092,(R u82 Z1109 82)⟩,⟨Z1504,Z2998,Z1504,Z1504⟩,⟨(R u109 Z1898 109),Z3327,(R u109 Z1898 109),(R u109 Z1898 109)⟩⟩,⟨⟨(R u80 (R u79 Z751 79) 80),(R u109 Z2311 109),Z4026,(R u80 (R u79 Z751 79) 80)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2767,Z4118,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R u127 (R u123 Z3063 123) 127),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨Z1988,(R (R Z3902 u72 72) u93 93),Z1988,Z1988⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2009 u111 111) u119 119),(R Z3911 u72 72),(R u65 Z25 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u109 Z2326 109) u111 111) u125 125),Z4031,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1196,Z2788,Z4123,Z1196⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z3094 u59 59) u188 188),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u65 Z130 65),Z2080,(R Z3933 u76 76),(R u65 Z130 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2488,(R (R Z4050 u93 93) u96 96),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1328 82),(R u63 Z2826 63),Z4162,(R u82 Z1328 82)⟩,⟨Z1778,(R Z3200 u190 190),Z1778,Z1778⟩⟩,⟨⟨(R u79 Z341 79),Z2170,(R Z3955 u78 78),(R u79 Z341 79)⟩,⟨(R u82 Z1009 82),(R u123 Z2629 123),(R Z4072 u96 96),(R u82 Z1009 82)⟩,⟨Z1404,(R (R Z2938 u59 59) u185 185),Z1404,Z1404⟩,⟨(R u98 Z1839 98),(R u63 Z3244 63),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z522,(R Z2218 u111 111),Z4010,Z522⟩,⟨Z1130,(R Z2724 u181 181),Z4100,Z1130⟩,⟨(R u63 Z1560 63),Z3015,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u98 Z1936 98),Z3639,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2018,(R Z3916 u72 72),(R u65 Z29 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u112 (R u109 Z2357 109) 112),(R Z4035 u96 96),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1215,Z2802,Z4148,Z1215⟩,⟨(R u98 Z1731 98),(R u123 Z3101 123),(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨(R u1 Z207 1),(R u109 Z2102 109),(R Z3937 u76 76),(R u1 Z207 1)⟩,⟨Z949,Z2537,(R Z4054 u93 93),Z949⟩,⟨(R u82 Z1334 82),Z2901,Z4166,(R u82 Z1334 82)⟩,⟨Z1790,Z3223,Z1790,Z1790⟩⟩,⟨⟨Z345,(R (R Z2193 u59 59) u171 171),(R Z3959 u78 78),Z345⟩,⟨Z1065,Z2652,(R Z4076 u96 96),Z1065⟩,⟨(R Z1469 u157 157),(R Z2963 u125 125),(R Z1469 u157 157),(R Z1469 u157 157)⟩,⟨(R u109 Z1880 109),(R u63 Z3265 63),(R u109 Z1880 109),(R u109 Z1880 109)⟩⟩,⟨⟨(R u79 Z556 79),(R u112 Z2254 112),Z4017,(R u79 Z556 79)⟩,⟨(R Z1154 u151 151),Z2745,Z4108,(R Z1154 u151 151)⟩,⟨(R u63 Z1571 63),(R u127 (R u123 Z3050 123) 127),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u98 Z1948 98),Z3849,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u112 Z2042 112),(R Z3922 u76 76),(R (R u65 Z34 65) u66 66)⟩,⟨(R u82 Z902 82),(R u112 Z2367 112),Z4039,(R u82 Z902 82)⟩,⟨Z1248,(R u63 Z2811 63),Z4154,Z1248⟩,⟨(R u98 Z1737 98),(R u63 Z3126 63),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u65 Z237 65),Z2117,(R Z3943 u78 78),(R u65 Z237 65)⟩,⟨Z964,(R u34 (R u18 Z2561 18) 34),(R Z4060 u93 93),Z964⟩,⟨(R (R Z1366 u59 59) u155 155),(R (R Z2909 u119 119) u128 128),(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩,⟨Z1798,(R (R Z3227 u125 125) u128 128),Z1798,Z1798⟩⟩,⟨⟨(R u65 Z449 65),(R u123 Z2199 123),(R Z3985 u93 93),(R u65 Z449 65)⟩,⟨(R Z1075 u93 93),Z2690,Z4081,(R Z1075 u93 93)⟩,⟨(R Z1473 u157 157),Z2991,(R Z1473 u157 157),(R Z1473 u157 157)⟩,⟨(R u109 Z1892 109),(R u63 Z3271 63),(R u109 Z1892 109),(R u109 Z1892 109)⟩⟩,⟨⟨Z618,(R Z2273 u76 76),Z4021,Z618⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2752 u119 119) u125 125),Z4112,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1630 u16 16) u160 160),(R u127 (R u123 Z3057 123) 127),(R (R Z1630 u16 16) u160 160),(R (R Z1630 u16 16) u160 160)⟩,⟨(R Z1983 u167 167),(R Z3899 u72 72),(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u112 Z2054 112),(R Z3926 u76 76),(R u65 Z126 65)⟩,⟨(R u82 Z909 82),(R u112 (R u80 Z2474 80) 112),Z4046,(R u82 Z909 82)⟩,⟨(R u18 Z1297 18),(R u63 Z2820 63),Z4158,(R u18 Z1297 18)⟩,⟨(R u98 (R Z1745 u66 66) 98),(R u63 Z3139 63),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨Z300,(R u98 Z2154 98),(R Z3948 u78 78),Z300⟩,⟨(R u82 Z997 82),(R u98 (R u82 Z2587 82) 98),(R Z4064 u93 93),(R u82 Z997 82)⟩,⟨(R Z1388 u95 95),Z2919,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u98 Z1828 98),(R u63 Z3236 63),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z495,(R u123 Z2210 123),Z3994,Z495⟩,⟨(R u82 Z1113 82),Z2699,Z4094,(R u82 Z1113 82)⟩,⟨Z1510,Z3003,Z1510,Z1510⟩,⟨Z1901,Z3328,Z1901,Z1901⟩⟩,⟨⟨(R u80 (R u79 Z752 79) 80),(R u109 Z2320 109),Z4027,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1182,Z2781,Z4119,Z1182⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u123 Z3068 123),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨Z1997,(R (R Z3903 u72 72) u96 96),Z1997,Z1997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2010 u111 111) u119 119),(R Z3913 u72 72),(R u65 Z26 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z4032,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1199,Z2793,Z4142,Z1199⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z3096 u59 59) u188 188),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨Z139,(R u109 Z2091 109),(R Z3934 u76 76),Z139⟩,⟨Z917,Z2499,(R Z4051 u93 93),Z917⟩,⟨(R u82 Z1329 82),Z2859,Z4163,(R u82 Z1329 82)⟩,⟨Z1779,(R Z3201 u190 190),Z1779,Z1779⟩⟩,⟨⟨Z342,Z2172,(R Z3956 u78 78),Z342⟩,⟨Z1023,(R u123 Z2640 123),(R Z4073 u96 96),Z1023⟩,⟨Z1413,(R u123 Z2940 123),Z1413,Z1413⟩,⟨Z1850,(R u63 Z3245 63),Z1850,Z1850⟩⟩,⟨⟨(R u79 Z550 79),Z2223,Z4012,(R u79 Z550 79)⟩,⟨Z1136,(R Z2726 u181 181),Z4102,Z1136⟩,⟨(R u63 Z1562 63),Z3016,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u98 Z1937 98),Z3670,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2021,(R Z3917 u72 72),(R u65 Z30 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u112 (R u109 Z2358 109) 112),Z4036,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1229 u72 72) u96 96),Z2804,Z4150,(R (R Z1229 u72 72) u96 96)⟩,⟨(R u98 Z1732 98),Z3111,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨(R u65 Z231 65),(R u109 Z2103 109),(R Z3938 u76 76),(R u65 Z231 65)⟩,⟨Z960,Z2538,(R Z4057 u93 93),Z960⟩,⟨Z1341,Z2904,Z4167,Z1341⟩,⟨Z1791,(R (R Z3224 u125 125) u128 128),Z1791,Z1791⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z2195 u59 59) u171 171),(R Z3960 u78 78),(R u79 Z346 79)⟩,⟨(R Z1070 u93 93),Z2678,(R Z4077 u96 96),(R Z1070 u93 93)⟩,⟨(R Z1470 u157 157),Z2965,(R Z1470 u157 157),(R Z1470 u157 157)⟩,⟨Z1881,(R u63 Z3266 63),Z1881,Z1881⟩⟩,⟨⟨(R u79 Z557 79),(R u112 Z2255 112),(R Z4018 u93 93),(R u79 Z557 79)⟩,⟨(R Z1155 u151 151),(R (R Z2747 u119 119) u125 125),Z4109,(R Z1155 u151 151)⟩,⟨(R (R Z1627 u16 16) u160 160),(R u127 (R u123 Z3051 123) 127),(R (R Z1627 u16 16) u160 160),(R (R Z1627 u16 16) u160 160)⟩,⟨Z1955,Z3866,Z1955,Z1955⟩⟩⟩,⟨⟨⟨Z88,Z2043,(R Z3923 u76 76),Z88⟩,⟨(R u82 Z903 82),(R u112 Z2369 112),Z4043,(R u82 Z903 82)⟩,⟨Z1264,(R u63 Z2814 63),Z4155,Z1264⟩,⟨(R u98 Z1739 98),(R u63 Z3128 63),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z2145 98),(R Z3944 u78 78),(R u65 Z238 65)⟩,⟨Z966,(R u98 (R u82 Z2577 82) 98),(R Z4061 u93 93),Z966⟩,⟨(R (R Z1367 u59 59) u155 155),(R (R Z2910 u119 119) u128 128),(R (R Z1367 u59 59) u155 155),(R (R Z1367 u59 59) u155 155)⟩,⟨Z1799,(R u63 Z3232 63),Z1799,Z1799⟩⟩,⟨⟨(R u65 Z450 65),Z2200,(R Z3986 u93 93),(R u65 Z450 65)⟩,⟨(R u82 Z1103 82),Z2691,Z4082,(R u82 Z1103 82)⟩,⟨Z1500,Z2992,Z1500,Z1500⟩,⟨(R u109 Z1893 109),(R u63 Z3273 63),(R u109 Z1893 109),(R u109 Z1893 109)⟩⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R u109 Z2307 109),Z4022,(R u109 (R u79 Z657 79) 109)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2753,Z4113,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1631 u16 16) u160 160),(R u127 (R u123 Z3061 123) 127),(R (R Z1631 u16 16) u160 160),(R (R Z1631 u16 16) u160 160)⟩,⟨(R Z1984 u167 167),(R Z3900 u72 72),(R Z1984 u167 167),(R Z1984 u167 167)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2060 u72 72),(R Z3927 u76 76),(R u65 Z127 65)⟩,⟨(R u82 Z910 82),(R u112 (R u80 Z2476 80) 112),Z4047,(R u82 Z910 82)⟩,⟨(R u82 Z1319 82),(R u63 Z2821 63),Z4159,(R u82 Z1319 82)⟩,⟨Z1746,Z3177,Z1746,Z1746⟩⟩,⟨⟨Z304,(R u98 Z2157 98),(R Z3949 u78 78),Z304⟩,⟨(R u82 Z998 82),(R (R Z2615 u59 59) u179 179),(R Z4066 u96 96),(R u82 Z998 82)⟩,⟨Z1394,(R (R Z2933 u59 59) u185 185),Z1394,Z1394⟩,⟨(R u98 Z1836 98),(R u63 Z3238 63),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),Z2211,Z3996,(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨(R u82 Z1115 82),Z2700,Z4096,(R u82 Z1115 82)⟩,⟨Z1516,Z3004,Z1516,Z1516⟩,⟨(R u34 Z1910 34),Z3496,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R (R u109 Z2323 109) u111 111) u125 125),Z4028,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1190,Z2782,Z4120,Z1190⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3083,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨(R (R Z2005 u111 111) u119 119),(R Z3905 u72 72),(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
