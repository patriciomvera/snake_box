import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2576148 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13087752250) (lf 90119) (lf 90119)) (lf 6862972516324592599178) (lf 62127843434573) (lf 2040049)) (node (node (lf 927837191354310794) (lf 15436914790) (lf 927837191354310794) (lf 927837191354310794)) (lf 133603213631667) (lf 972895731106496662) (lf 3547567)) (node (lf 1269787) (lf 1531963) (lf 1843409) (lf 3375485)) (node (lf 1008911880117485712) (lf 1630279) (lf 62129454063665) (lf 117658348077086))) (node (node (node (lf 92919001391241) (lf 12885729344) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 132505178595473) (lf 3514795)) (node (node (lf 14161191059) (lf 16241361010) (lf 14161191059) (lf 14161191059)) (lf 12685058227) (lf 66526963769369) (lf 3293523)) (node (lf 10671579283) (lf 35738222026781) (lf 1612345848116068390) (lf 133050571571216)) (node (lf 1876137) (lf 7047028745) (lf 63228563054643) (lf 12886237248))) (node (node (node (lf 15944059559947) (lf 15436636262) (lf 15944059559947) (lf 15944059559947)) (lf 1450033) (lf 14430134419) (lf 3522847)) (node (lf 30238650343447) (lf 100617327796375) (lf 8265118743802991411352) (lf 3162467)) (node (lf 17044242358287) (lf 1441187618913452080) (lf 66528037642313) (lf 10201374744)) (node (lf 127005875364007) (lf 13893197963) (lf 136905641320661) (lf 1335420))) (node (node (node (lf 43432789794823) (lf 136353267253326) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849705) (lf 14564368533) (lf 3522863)) (node (lf 100615985488019) (lf 35737953443865) (lf 15101305045) (lf 3457393)) (node (lf 15100797081) (lf 1630403) (lf 15235375275) (lf 123155772080156)) (node (lf 15637815465) (lf 14832738445) (lf 136905641107641) (lf 102266795671606)))) (node (node (node (node (lf 1204363) (lf 12483076154) (lf 1204363) (lf 1204363)) (lf 3020251149) (lf 62127843434513) (lf 1974465)) (node (node (lf 11879456911) (lf 16242221170) (lf 11879456911) (lf 11879456911)) (lf 8929043885775664726162) (lf 53332287348821) (lf 3293509)) (node (lf 32437673615379) (lf 3959840811) (lf 8929260084949279064226) (lf 83572547584016)) (node (lf 811043) (lf 127007486189767) (lf 1657386792259289136) (lf 126454441230366))) (node (node (node (lf 5033287691) (lf 133053792796736) (lf 5033287691) (lf 5033287691)) (lf 26941189316623) (lf 8855446076609906966728) (lf 3490065)) (node (lf 12013756563) (lf 12416622741) (lf 119311441764505) (lf 3473751)) (node (lf 12550627475) (lf 68723839311925) (lf 127008828350631) (lf 86871619387416)) (node (lf 1026919682631073954) (lf 13490512009) (lf 133605898215603) (lf 13825064995))) (node (node (node (lf 95118293082253) (lf 16241942642) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688745) (lf 1744981) (lf 3260709)) (node (lf 30238650327059) (lf 101167352037526) (lf 14832722075) (lf 3424615)) (node (lf 1288046537603203086) (lf 1441187618913452080) (lf 108807751488355205353373736) (lf 133051108442136)) (node (lf 1035927981531652258) (lf 7315497035) (lf 1117027413064843444) (lf 11677491246))) (node (node (node (lf 113809185431691) (lf 126458199326806) (lf 113809185431691) (lf 113809185431691)) (lf 132503030833297) (lf 48934106488855) (lf 3359031)) (node (lf 819742003801809042) (lf 101717107974297) (lf 14832738461) (lf 3178869)) (node (lf 10537345169) (lf 696397) (lf 129757540335786) (lf 133051376877596)) (node (lf 1400875) (lf 1504246261309063238) (lf 1024059) (lf 113261912113206)))) (node (node (node (node (lf 1597587) (lf 133053390143546) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 123709085573325) (lf 3187075)) (node (node (lf 1204243) (lf 131956831289446) (lf 1204243) (lf 1204243)) (lf 7852171315) (lf 53332287348761) (lf 3342667)) (node (lf 102815008792731) (lf 102816351084699) (lf 958565) (lf 100065222246416)) (node (lf 1859747) (lf 1035941177416278210) (lf 16175145137) (lf 10604216350))) (node (node (node (lf 11476770955) (lf 13826023502) (lf 11476770955) (lf 11476770955)) (lf 1360112928808026126) (lf 12470512450370236071954) (lf 3244315)) (node (lf 15944596496403) (lf 1499191) (lf 136903762043081) (lf 3318163)) (node (lf 33537051025429) (lf 106115557187765) (lf 127558852591782) (lf 100065759117336)) (node (lf 56628540153895) (lf 15638012041) (lf 133605831098546) (lf 1876131))) (node (node (node (lf 1171471) (lf 1597564) (lf 1171471) (lf 1171471)) (lf 62126769446957) (lf 6241853525) (lf 3162411)) (node (lf 47830836371463) (lf 31339772813337) (lf 14765605018) (lf 3178857)) (node (lf 87421577519247) (lf 1581245) (lf 136904835915945) (lf 10940022812)) (node (lf 7046832169) (lf 5436448781) (lf 66527500640313) (lf 123156980039726))) (node (node (node (lf 96217938911371) (lf 14362312790) (lf 96217938911371) (lf 96217938911371)) (lf 63225610018867) (lf 1540278906820018198) (lf 3522871)) (node (lf 1253401) (lf 136902151184567) (lf 1585320401323098192) (lf 3424633)) (node (lf 15100780689) (lf 1745091) (lf 68727060930605) (lf 10940039198)) (node (lf 96218878664843) (lf 114912858300559) (lf 8389566557) (lf 15369420854)))) (node (node (node (node (lf 2617368583) (lf 13087801408) (lf 2617368583) (lf 2617368583)) (lf 15906218155) (lf 132505178595529) (lf 3326211)) (node (node (lf 5570224147) (lf 133057014022256) (lf 5570224147) (lf 5570224147)) (lf 4094074901) (lf 53332287332377) (lf 3490127)) (node (lf 102814874558603) (lf 102816283967642) (lf 2007269) (lf 113259361976336)) (node (lf 1417379) (lf 5973352521) (lf 7852679251) (lf 12215148598))) (node (node (node (lf 11476885643) (lf 15033983072) (lf 11476885643) (lf 11476885643)) (lf 792729753094504590) (lf 16309199059) (lf 3408159)) (node (lf 954862087519273109) (lf 1396146674501730326) (lf 136904298930377) (lf 3473761)) (node (lf 12684861589) (lf 103916399599773) (lf 62129454243913) (lf 13087473688)) (node (lf 88859811120682653817520134) (lf 1679563) (lf 68727597867093) (lf 16241279011))) (node (node (node (lf 25840603750411) (lf 15369617486) (lf 25840603750411) (lf 25840603750411)) (lf 97318524526737) (lf 14832804051) (lf 3359023)) (node (lf 118207768879251) (lf 31339772715033) (lf 68725987057749) (lf 3244397)) (node (lf 12953313437) (lf 581699) (lf 9150666052578913616040) (lf 105563585773596)) (node (lf 12416524455) (lf 15906480331) (lf 1693419987324829752) (lf 131953073193006))) (node (node (node (lf 783713206245908618) (lf 133055940280416) (lf 783713206245908618) (lf 783713206245908618)) (lf 133602945179827) (lf 118211661586583) (lf 3440961)) (node (lf 10268893321) (lf 136901614280857) (lf 15101305049) (lf 3187075)) (node (lf 15101075609) (lf 1745101) (lf 15906480301) (lf 105563719991326)) (node (lf 102816082649227) (lf 114363102445710) (lf 8389369917) (lf 136351656640566))))) (node (node (node (node (node (lf 155659) (lf 113262180548666) (lf 155659) (lf 155659)) (lf 1417261) (lf 53331750412361) (lf 2040033)) (node (node (lf 1187857) (lf 16107044965) (lf 1187857) (lf 1187857)) (lf 133602945163411) (lf 118761685827734) (lf 3178821)) (node (lf 17044376608787) (lf 4094124083) (lf 1859683) (lf 3391869)) (node (lf 319523) (lf 47834058006599) (lf 1657386792527921232) (lf 123155906297886))) (node (node (node (lf 109962438246537) (lf 15369502784) (lf 109962438246537) (lf 109962438246537)) (lf 15906218125) (lf 123709085556881) (lf 3547567)) (node (node (lf 10403111059) (lf 16644014200) (lf 10403111059) (lf 10403111059)) (lf 12148170901) (lf 66526426767385) (lf 3342675)) (node (lf 102815008776331) (lf 68723839311931) (lf 1612345298024710182) (lf 136349106503696)) (node (lf 1482925) (lf 14027399367) (lf 134706483716307) (lf 548899))) (node (node (node (lf 24740957921293) (lf 16107044931) (lf 24740957921293) (lf 24740957921293)) (lf 35737416622125) (lf 133605092909203) (lf 3178789)) (node (lf 47830836387863) (lf 101167352135846) (lf 9150593986187708924056) (lf 3309923)) (node (lf 157232243359766) (lf 175926223011896) (lf 66528037642281) (lf 15369175064)) (node (lf 819750800968704162) (lf 1663115) (lf 136905641320629) (lf 100067235512366))) (node (node (node (lf 43433863667727) (lf 13825441870) (lf 43433863667727) (lf 43433863667727)) (lf 106114751783057) (lf 16443482325) (lf 3277107)) (node (lf 118208171532435) (lf 66524816023593) (lf 15101305037) (lf 3482023)) (node (lf 12953313425) (lf 1663171) (lf 15839543498) (lf 15369207836)) (node (lf 15637881001) (lf 15906480269) (lf 16712016089) (lf 105565330604086)))) (node (node (node (node (lf 1335435) (lf 15369453626) (lf 1335435) (lf 1335435)) (lf 7315234859) (lf 62128917192781) (lf 1843393)) (node (node (lf 14026940559) (lf 16644874360) (lf 14026940559) (lf 14026940559)) (lf 8929061900174174208146) (lf 66526426882133) (lf 3342661)) (node (lf 32437673615371) (lf 3959840795) (lf 827491) (lf 85771570872336)) (node (lf 1368227) (lf 127008023060679) (lf 16175177961) (lf 131951999451166))) (node (node (node (lf 2885902347) (lf 136352327729216) (lf 2885902347) (lf 2885902347)) (lf 1360113478899417126) (lf 8855446076609772716176) (lf 3522833)) (node (lf 14161240211) (lf 16443187381) (lf 123709622509769) (lf 3490135)) (node (lf 12550627467) (lf 35738221912093) (lf 127558852821190) (lf 10200834072)) (node (lf 1368103) (lf 14564335817) (lf 134156727894226) (lf 13825761358))) (node (node (node (lf 112711552966797) (lf 16643981379) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622097) (lf 5973385299) (lf 3309861)) (node (lf 47830836371475) (lf 100617260679318) (lf 14161633435) (lf 3457383)) (node (lf 10671579287) (lf 12953559225) (lf 132506789404873) (lf 136349643374616)) (node (lf 3825541159) (lf 5167996941) (lf 2039929) (lf 13087653934))) (node (node (node (lf 96217938927759) (lf 131955757547606) (lf 96217938927759) (lf 96217938927759)) (lf 132503030800529) (lf 1540279456911474758) (lf 3424567)) (node (lf 963857191877664914) (lf 136901614297269) (lf 1008927826794610844) (lf 3342709)) (node (lf 12953297049) (lf 11953940565911115726914) (lf 15168258218) (lf 136349911810076)) (node (lf 25841543503883) (lf 1504246261309063182) (lf 942139) (lf 117659958689846)))) (node (node (node (node (lf 106663500726410) (lf 136351925076026) (lf 106663500726410) (lf 106663500726410)) (lf 7315234829) (lf 132505178595533) (lf 3227907)) (node (node (lf 1543675923) (lf 133056342933606) (lf 1543675923) (lf 1543675923)) (lf 4094107701) (lf 66526426882121) (lf 3359055)) (node (lf 10671595675) (lf 103366643826858) (lf 1876195) (lf 102264245534736)) (node (lf 827437) (lf 1035945575462789314) (lf 16174948529) (lf 11677319203))) (node (node (node (lf 10403045515) (lf 14362001475) (lf 10403045515) (lf 10403045515)) (lf 97318524477583) (lf 14430150867) (lf 3391773)) (node (lf 29139004497941) (lf 31339772698647) (lf 119311441666201) (lf 3375457)) (node (lf 51129237069837) (lf 106115557187757) (lf 127008761233574) (lf 102264782405656)) (node (lf 30239724199943) (lf 1663051) (lf 2007157) (lf 15436374118))) (node (node (node (lf 25840603766799) (lf 117661569302606) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446953) (lf 5973385237) (lf 3244331)) (node (lf 47832447049751) (lf 35737953558569) (lf 120960373571738) (lf 3211625)) (node (lf 87421510402190) (lf 1581241) (lf 136904835670185) (lf 95667980976156)) (node (lf 7046897705) (lf 7315628109) (lf 1693419988130267224) (lf 11677769774))) (node (node (node (lf 113810124955787) (lf 15369764960) (lf 113810124955787) (lf 113810124955787)) (lf 32439150206995) (lf 119311441748167) (lf 3350935)) (node (lf 10330428896601853558792) (lf 101717107875993) (lf 193520556802136) (lf 3449251)) (node (lf 15101075613) (lf 1679561) (lf 13429788191944442740780) (lf 95668115193886)) (node (lf 11745468587) (lf 113813078204559) (lf 8389566525) (lf 126456051843126)))) (node (node (node (node (lf 2617434119) (lf 113262583201856) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 114912858284177) (lf 3350935)) (node (node (lf 3422773267) (lf 136355548954736) (lf 3422773267) (lf 3422773267)) (lf 7852236853) (lf 66526426865689) (lf 3539279)) (node (lf 10537361547) (lf 1548349) (lf 1892455) (lf 123154966773776)) (node (lf 1482915) (lf 7047094345) (lf 7852679219) (lf 12482723875))) (node (node (node (lf 13624369291) (lf 827459) (lf 13624369291) (lf 13624369291)) (lf 96768768688270) (lf 14295916691) (lf 3440927)) (node (lf 1237015) (lf 1396146124410372118) (lf 136904298930329) (lf 3490145)) (node (lf 14832607389) (lf 864795044384964764) (lf 62129454243881) (lf 113259898847256)) (node (lf 100617059377319) (lf 13758980235) (lf 66528305913909) (lf 16241680498))) (node (node (node (lf 43432789794827) (lf 126457662455886) (lf 43432789794827) (lf 43432789794827)) (lf 132503030849709) (lf 16443416787) (lf 3440943)) (node (lf 100615985504407) (lf 66524279136281) (lf 68725987057741) (lf 3285391)) (node (lf 15100797085) (lf 614467) (lf 15906660555) (lf 10469531676)) (node (lf 11342766217) (lf 14832771277) (lf 16712114409) (lf 133052584837166))) (node (node (node (lf 927828394321764490) (lf 136354475212896) (lf 927828394321764490) (lf 927828394321764490)) (lf 133603213615283) (lf 118761685926086) (lf 3473729)) (node (lf 14563877013) (lf 136902151184537) (lf 15101305049) (lf 3219847)) (node (lf 15101075601) (lf 1876173) (lf 132507057627309) (lf 10603749406)) (node (lf 12550791339) (lf 113813011087502) (lf 68727329235005) (lf 12214829110))))) (node (node (node (node (node (lf 548875) (lf 117660227125306) (lf 548875) (lf 548875)) (lf 3288703019) (lf 62128917192783) (lf 2040001)) (node (node (lf 10035389090457605750796) (lf 16108003440) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 133603213598867) (lf 118211594469526) (lf 3227973)) (node (lf 17044376608779) (lf 4094124075) (lf 13060808269526108487714) (lf 3416479)) (node (lf 352291) (lf 56630687948871) (lf 1657386792527921200) (lf 10604027934))) (node (node (node (lf 1138699) (lf 126456722931776) (lf 1138699) (lf 1138699)) (lf 8707709976289488486540) (lf 132505178579089) (lf 3383707)) (node (lf 12013723795) (lf 16443154611) (lf 123709622509781) (lf 3359063)) (node (lf 10671579275) (lf 68723570860061) (lf 128108608643271) (lf 9664692240)) (node (lf 1876141) (lf 14564270279) (lf 134706483716275) (lf 1335363))) (node (node (node (lf 42333143965709) (lf 16107724912) (lf 42333143965709) (lf 42333143965709)) (lf 62125695688749) (lf 16309182611) (lf 3195173)) (node (lf 30238247673863) (lf 101167352135830) (lf 14832787659) (lf 3342691)) (node (lf 157232243359758) (lf 175926223011888) (lf 108807456308923179341512744) (lf 126454038577176)) (node (lf 1035923583082487970) (lf 5436448843) (lf 134706483601589) (lf 102266258800686))) (node (node (node (lf 87420906365067) (lf 123159664394326) (lf 87420906365067) (lf 87420906365067)) (lf 132504104607919) (lf 1761367) (lf 3309875)) (node (lf 118209782145171) (lf 66524816023577) (lf 15101304989) (lf 3506545)) (node (lf 15100797073) (lf 1728707) (lf 15839543466) (lf 126454307012636)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 1121530463204868280) (lf 12214362166)))) (node (node (node (node (lf 1597579) (lf 126456320278586) (lf 1597579) (lf 1597579)) (lf 4094042157) (lf 62128917192777) (lf 136355549806784)) (node (node (lf 14027202705) (lf 1015909) (lf 14027202705) (lf 14027202705)) (lf 3825639475) (lf 53332287348809) (lf 3162443)) (node (lf 10404224881745549475850) (lf 3959775259) (lf 860261) (lf 86871082516496)) (node (lf 1400995) (lf 127008023109831) (lf 16175177937) (lf 133051511095326))) (node (node (node (lf 5033385995) (lf 12885917760) (lf 5033385995) (lf 5033385995)) (lf 1360113478899417102) (lf 1728595) (lf 3424537)) (node (lf 14161436819) (lf 12685058197) (lf 136904298930391) (lf 3539287)) (node (lf 6862900449933387776138) (lf 68723839311917) (lf 127558852821158) (lf 10939990040)) (node (lf 30239724216359) (lf 15638077641) (lf 134156727894194) (lf 14362632278))) (node (node (node (lf 774704907479523466) (lf 16644595832) (lf 774704907479523466) (lf 774704907479523466)) (lf 62126769446959) (lf 6241820755) (lf 3326245)) (node (lf 47832446984211) (lf 1515577) (lf 14765670602) (lf 3506535)) (node (lf 10671579279) (lf 12953559225) (lf 132506789404841) (lf 10201563160)) (node (lf 3825606697) (lf 6241787981) (lf 66528306077785) (lf 113261375242286))) (node (node (node (lf 113810124972175) (lf 133055269191766) (lf 113810124972175) (lf 113810124972175)) (lf 8855301943827363070096) (lf 1540279456911474710) (lf 3473719)) (node (lf 963870386017198226) (lf 106115288719529) (lf 1843297) (lf 3252619)) (node (lf 15100780697) (lf 1646787) (lf 1941613) (lf 10469998620)) (node (lf 10994520700901422022666) (lf 1504246261309030414) (lf 207816020082746) (lf 123157516910646)))) (node (node (node (node (lf 1006706695) (lf 12483264570) (lf 1006706695) (lf 1006706695)) (lf 11879686315) (lf 114912858316945) (lf 3285391)) (node (node (lf 1812111379) (lf 136354877866086) (lf 1812111379) (lf 1812111379)) (lf 3825639445) (lf 66526426882073) (lf 3440975)) (node (lf 102814874558611) (lf 103366643826842) (lf 1908965) (lf 105562780467216)) (node (lf 10773348927599370633250) (lf 1646665) (lf 1085497268139327664) (lf 11678277678))) (node (node (node (lf 11476787339) (lf 14362894422) (lf 11476787339) (lf 11476787339)) (lf 96218744414351) (lf 133605092925651) (lf 3522845)) (node (lf 46731190542357) (lf 1396146674501828646) (lf 136903762043033) (lf 3408225)) (node (lf 10478164998020038606868) (lf 106115557187741) (lf 1908841) (lf 105563317338136)) (node (lf 56628540203047) (lf 1486229663507824650) (lf 68727597867123) (lf 16107044899))) (node (node (node (lf 43432789811215) (lf 123159127523406) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446929) (lf 7852499029) (lf 3309867)) (node (lf 87421443301523) (lf 35737953558553) (lf 14094516378) (lf 3309929)) (node (lf 10671595673) (lf 1581233) (lf 8855486620552901755048) (lf 100066027552796)) (node (lf 7046766601) (lf 14027432139) (lf 1693419988130267192) (lf 15369355310))) (node (node (node (lf 113811198697611) (lf 126458870415456) (lf 113811198697611) (lf 113811198697611)) (lf 92487031319405306755432466) (lf 119311441748119) (lf 3375425)) (node (lf 10330573028832560988180) (lf 136901614297257) (lf 193520556802128) (lf 3506553)) (node (lf 12953264273) (lf 1745097) (lf 16175177933) (lf 100066161770526)) (node (lf 12550774955) (lf 114363102478534) (lf 8389501021) (lf 131953610063926)))) (node (node (node (node (lf 13745036271623) (lf 117660629778496) (lf 13745036271623) (lf 13745036271623)) (lf 15906250925) (lf 132506252353743) (lf 3449251)) (node (node (lf 5570453523) (lf 16107143280) (lf 5570453523) (lf 5570453523)) (lf 93091568025198314593337364) (lf 66526963769417) (lf 3162451)) (node (lf 12550643867) (lf 35738222026805) (lf 1612345848116297798) (lf 126453501706256)) (node (lf 1417385) (lf 7047159881) (lf 64329148424243) (lf 12483584058))) (node (node (node (lf 13624500363) (lf 1876163) (lf 13624500363) (lf 13624500363)) (lf 96768768655502) (lf 133604958691475) (lf 3473695)) (node (lf 17044108140563) (lf 101717107957927) (lf 136903761928345) (lf 3514795)) (node (lf 121508719730837) (lf 1581121) (lf 66527500755017) (lf 117657945423896)) (node (lf 127005338443943) (lf 1695947) (lf 112434528969722038816768052) (lf 16644333688))) (node (node (node (lf 43433863536651) (lf 131955220676686) (lf 43433863536651) (lf 43433863536651)) (lf 106114751783081) (lf 14832836821) (lf 3457327)) (node (lf 118208171548823) (lf 35737953542169) (lf 68725987057693) (lf 3375473)) (node (lf 10671562897) (lf 680003) (lf 15906660523) (lf 13087506460)) (node (lf 15637749927) (lf 15906513101) (lf 16712114393) (lf 136351119769646))) (node (node (node (lf 927837190414786698) (lf 15033401440) (lf 927837190414786698) (lf 927837190414786698)) (lf 133602810945683) (lf 972895731106496662) (lf 3506497)) (node (lf 119309428007061) (lf 136901614182553) (lf 1843421) (lf 3309947)) (node (lf 1008911880251736216) (lf 1876181) (lf 1080994217999302828) (lf 13087522846)) (node (lf 11745452171) (lf 1712209) (lf 68726792364093) (lf 105565599039546))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123157785346106) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094009387) (lf 53331750412305) (lf 1974497)) (node (node (lf 10035389090457605750792) (lf 16241279077) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 6863008549520194945170) (lf 1777753) (lf 3260741)) (node (lf 32437673631771) (lf 4094124059) (lf 16309346531) (lf 3383707)) (node (lf 417827) (lf 118211393167559) (lf 1657386792527724592) (lf 15369224222))) (node (node (node (lf 1812062219) (lf 131954281152576) (lf 1812062219) (lf 1812062219)) (lf 1433647) (lf 132505178546321) (lf 3457297)) (node (lf 14161207443) (lf 12685090997) (lf 136903762043093) (lf 3424599)) (node (lf 12550660251) (lf 35738221977629) (lf 128108608643239) (lf 85772107743256)) (node (lf 1876149) (lf 15638012103) (lf 134706483585203) (lf 1597603))) (node (node (node (lf 112711552835723) (lf 16241279043) (lf 112711552835723) (lf 112711552835723)) (lf 35737416622121) (lf 8929188018558074372242) (lf 3227941)) (node (lf 47832447000599) (lf 828762948696850582) (lf 14832787611) (lf 3359079)) (node (lf 157232243326990) (lf 175926222979120) (lf 108807751456828358694338600) (lf 131951596797976)) (node (lf 1035927981128999074) (lf 6241755211) (lf 1103514964915290292) (lf 105564793733166))) (node (node (node (lf 96216999387275) (lf 15369683030) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849681) (lf 48934106587159) (lf 3391797)) (node (lf 118209782210711) (lf 106115288719541) (lf 14832803997) (lf 3539313)) (node (lf 15101075615) (lf 1859779) (lf 15839346858) (lf 131951865233436)) (node (lf 8560118009301034123400) (lf 1695823) (lf 1024115) (lf 13087719478)))) (node (node (node (node (lf 1335443) (lf 131953878499386) (lf 1335443) (lf 1335443)) (lf 3288702989) (lf 62128917192721) (lf 3162371)) (node (node (lf 7674638247921714299016) (lf 1876092) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094074931) (lf 66526963769431) (lf 3244363)) (node (lf 87421711769747) (lf 103916399583387) (lf 893029) (lf 95667175669776)) (node (lf 1466531) (lf 963883583378350274) (lf 16175177905) (lf 136350046027806))) (node (node (node (lf 5033517067) (lf 13825065027) (lf 5033517067) (lf 5033517067)) (lf 1360113478899384334) (lf 47834460741651) (lf 3522841)) (node (lf 7748434236364146507923) (lf 16443220149) (lf 123709622509721) (lf 3244381)) (node (lf 1286173) (lf 68723839311901) (lf 1044962122311188646) (lf 95667712540696)) (node (lf 56628003282983) (lf 15638143177) (lf 134156727763122) (lf 15033720928))) (node (node (node (lf 918828892453707914) (lf 1015875) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688721) (lf 7852433491) (lf 3162407)) (node (lf 30238650327047) (lf 35737953558581) (lf 14765670554) (lf 3539303)) (node (lf 10671546511) (lf 12953559217) (lf 136904835915977) (lf 86871887822876)) (node (lf 3288670217) (lf 7315529805) (lf 66528305946681) (lf 117659421818926))) (node (node (node (lf 113811198713999) (lf 136353804124246) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 1540279456911376406) (lf 3506487)) (node (lf 963870386419851410) (lf 106115288719513) (lf 53332555800657) (lf 3375481)) (node (lf 12953297041) (lf 1679555) (lf 68727060930637) (lf 10603487262)) (node (lf 102816082665643) (lf 1504245711217672206) (lf 8389566573) (lf 12214640694)))) (node (node (node (node (lf 1543626759) (lf 12885450816) (lf 1543626759) (lf 1543626759)) (lf 12684992683) (lf 123709085573321) (lf 3293443)) (node (node (lf 1812127763) (lf 15436054630) (lf 1812127763) (lf 1812127763)) (lf 7852204085) (lf 66526963769429) (lf 3457359)) (node (lf 10537361555) (lf 103366643761306) (lf 1941733) (lf 9664225296)) (node (lf 1384611) (lf 7047028807) (lf 1990771) (lf 12214255651))) (node (node (node (lf 13624270987) (lf 15033172035) (lf 13624270987) (lf 13624270987)) (lf 96768768688294) (lf 118211795902611) (lf 3359007)) (node (lf 954862087519248530) (lf 1396146674501828630) (lf 136903762026649) (lf 3440993)) (node (lf 10478164998020038606860) (lf 103916399665309) (lf 66528037642343) (lf 10201096216)) (node (lf 56628540137479) (lf 13893214411) (lf 66528306159669) (lf 16107462768))) (node (node (node (lf 43433863553039) (lf 13825253454) (lf 43433863553039) (lf 43433863553039)) (lf 106114751783085) (lf 14564368595) (lf 3326251)) (node (lf 100615582834835) (lf 66524816023607) (lf 1810525) (lf 3342697)) (node (lf 10671595665) (lf 1597507) (lf 9150634525732254580904) (lf 102265050841116)) (node (lf 11879653543) (lf 14832738507) (lf 1693419988130136120) (lf 126455514972206))) (node (node (node (lf 113811198828687) (lf 131956428636256) (lf 113811198828687) (lf 113811198828687)) (lf 102816619602099) (lf 119311441649815) (lf 3408193)) (node (lf 10330573028832560988168) (lf 136901614297241) (lf 193520556769360) (lf 3539321)) (node (lf 15100747921) (lf 1876169) (lf 16175177901) (lf 102265185058846)) (node (lf 11611234443) (lf 114363102478478) (lf 8389500989) (lf 133053121708086)))) (node (node (node (node (lf 40133852274697) (lf 123158187999296) (lf 40133852274697) (lf 40133852274697)) (lf 12684992653) (lf 123709085573265) (lf 3482023)) (node (node (lf 12013707411) (lf 136355683172466) (lf 12013707411) (lf 12013707411)) (lf 12416622771) (lf 53332287234073) (lf 3277139)) (node (lf 102815008776339) (lf 35738222026797) (lf 1612345848116297766) (lf 131951059927056)) (node (lf 1482921) (lf 5973286921) (lf 7718199347) (lf 12885426211))) (node (node (node (lf 7453250302387237781643) (lf 15435874371) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96218677297294) (lf 16309215443) (lf 3490079)) (node (lf 30238247673875) (lf 101717107957911) (lf 9150593986187843240136) (lf 3539297)) (node (lf 1302559) (lf 35738222010417) (lf 66527500754985) (lf 123155503644696)) (node (lf 127005875314855) (lf 13893197963) (lf 112434676543674628493180980) (lf 1015843))) (node (node (node (lf 25840603750407) (lf 133054732320846) (lf 25840603750407) (lf 25840603750407)) (lf 97318524493969) (lf 16443449557) (lf 3506479)) (node (lf 118209782161559) (lf 66524816023605) (lf 12839492372788570325020) (lf 3441009)) (node (lf 12953313433) (lf 811075) (lf 15906463915) (lf 113260167282716)) (node (lf 12416589993) (lf 15906611405) (lf 16712114361) (lf 11677958190))) (node (node (node (lf 927837191354318991) (lf 15435874405) (lf 927837191354318991) (lf 927837191354318991)) (lf 102816619585683) (lf 118761685926038) (lf 3522881)) (node (lf 7969822186296669536392) (lf 9150449853405299277976) (lf 1843417) (lf 3342715)) (node (lf 1008911880251736208) (lf 1026937276964864194) (lf 1974385) (lf 113260301500446)) (node (lf 12550758539) (lf 53331750412365) (lf 14020088509751603462204) (lf 12482797626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f42452c43f08f5 0x15ca453c71b049e 0x9543e348a98a1e 0x93438a48ab849e) (w 0xfa2455c8ab0e1e 0xeac1bf48ad880a 0xfec1d183f6915f 0x22ce45585889163)) (q (w 0x1b1a45ac0530459 0x1c1c31b48b78e0e 0x50c45dc6751173 0x196e379865a917b) (w 0x22fe43a853710f5 0x1d1a460c7070ce9 0x230e44d88770942 0xc52462c03500f1))) (q (q (w 0x188c33f48c78146 0x18ea465c3471193 0x19f2466c6c90de6 0x233e31f83470c42) (w 0x19e4468c6f30de1 0x23561d584c291a7 0xdfa46bc5070a55 0x1c1c32c44b38966)) (q (w 0x236e45c86ee91b3 0x1bc446ec6f30d6d 0x175c470c4f711bf 0x239629b85d291c7) (w 0x51c473c8b90d65 0x1bba475c4f711d3 0x1bc42eb48ed8e0e 0x239c27b46f18c3a)))) (q (q (q (w 0x23c645b86ee91df 0x23ce29b88e50a3a 0x23d63c5840f0e19 0x65434486b10c95) (w 0x1b2a47cc36b11ef 0x23bc0a148fb8c3e 0x1966460865891fb 0x1332460c8ed0cd1)) (q (w 0x7742ac48ff877a 0x240e21f84cc9203 0x1b72482c3d5115d 0x106c1bf49078e0e) (w 0xa0c1624909882a 0x188c320490b81ae 0x243637686d88c83 0x243e0ca85730c8e))) (q (q (w 0xdac2b9890d0d09 0x18a635e86288ae7 0x7ec11f490d8dca 0x244e0da822a9223) (w 0x1b7248ac2810589 0xa04189491791b2 0x246e12683469233 0x247632e86e30c79)) (q (w 0x1dda48fc38107f5 0xb12490c77303f6 0x6ac16549238176 0x103c27b49258a46) (w 0x24a609084ce924f 0x4a459c5371165 0x54a495c18f050a 0xb5c15a492d81ce))))) (q (q (q (q (w 0x11fc22f85aa925f 0xaac2e44931886a 0xe8c1d584829267 0x24de48e8144926b) (w 0xa1a49cc0c1028d 0xef43af493b853e 0x187c32e822e927b 0x25060a3863d127f)) (q (w 0x51a4a1c1c10a59 0x4a4a2c3451176 0x4a4a3c8350f5a 0x1f0c3f3879900e2) (w 0x252e35e86ba9293 0x253e27a894d8cfa 0x1b8c34b4951868a 0x255635e869892a7))) (q (q (w 0x187433549578cbe 0x256647384f48c3b 0x1e7408b811b0025 0x4a4adc11d1002) (w 0x4a4aec7c110a2 0x4a3d0c8190f42 0x4a3d7c7af1072 0xdfa3cec8010f3a)) (q (w 0xe341fa495f882e 0x257e271895e92c3 0xd12259c4a90965 0x187c32e4963929a) (w 0x24fe49f867a8cbb 0x4b2208c41106fd 0x4a4b2c00d0022 0x13323d8c37f0f62)))) (q (q (q (w 0x19a24b3c36306ca 0x234c2eb49698e0e 0x25ae4b4867491a7 0x1884337496d8572) (w 0x25c631f82b912df 0x18ec4b9c6f30d4d 0x1a924bbc46f12eb 0x25ee37789798e0e)) (q (w 0x18de2c489070c6d 0x1b9a483c61d0c75 0x19fc4bec5890c46 0x18fc4b782ba8cff) (w 0x1f9c3cc801292ff 0x188e31186608f33 0x8ea4c0c9730d29 0x704165498383e2))) (q (q (w 0x1fac24787f8930b 0x25e435949878fda 0x262e27a846f1313 0x18fa381c7050e05) (w 0xb5c43d463f8c42 0x13d24c6c7ed103e 0x198a310c6210d76 0x185632482750c2a)) (q (w 0x192643387ad0351 0x6a2331c68306d5 0x19323d6c88f0f82 0x23da30dc1950c36) (w 0x8fa326c36b052a 0x2a415e80130066 0xaf60f783170626 0x13423e0c69307d9)))))) (q (q (q (q (q (w 0x4ac18b4867877e 0x263e28c85ac91ef 0xe418949918a26 0x23643594993862a) (w 0x49c0a94995845e 0x2666220847e932f 0xb2a4cdc0730f41 0x8da4cec18b031e)) (q (w 0x1c40a9499f83f6 0x266c40d49a18246 0xd841b284849337 0x1f0631287c09347) (w 0x1aca4d2c1fb0acd 0x269e27a87c18f82 0x4a4d4c07702a5 0x141c2b249ab8152))) (q (q (w 0x26be49f8344935b 0x1acc4d8c7070d25 0x26d64a9863c9367 0x23ec35449b787da) (w 0x196e32d866a9373 0x1dcc3e689b7028d 0xfd401b80788cd7 0xd841c949b787f2)) (q (w 0x26f64bb81469377 0x13324dfc6f30d29 0x70411f49c1877e 0xc8c190876c9387) (w 0x271e0fc823e938b 0x27263a9832f0fbd 0x272e1b083670a65 0x4a4e6c8cf028d)))) (q (q (q (w 0x4a4e7c7950f96 0x4a4cec9a3133a 0x2da3d5c8310f56 0x14642d542a38546) (w 0x7e411d49d18a26 0x104c2bd859493a7 0x7160c581c48af7 0x275619882770625)) (q (w 0x275e06b827f0589 0x1f724ecc61f0dc1 0x159a4edc7cf091e 0x15f24eec2170442) (w 0x10aa4efc51707ba 0xd1a215c37506f2 0x10b426a49e18496 0x279648b858493c7))) (q (q (w 0x11f24f3c13b0675 0xa9c18a49e98966 0x19d41a149eb853e 0x27be32d823093db) (w 0x190c4f8c6f90c1d 0x17524f9c195000e 0x12842eb49f58a6a 0x27e60d5852293ef)) (q (w 0x27ee11686590689 0x183e308860f000d 0x1762308c3a31375 0xfda4ddc2b91182) (w 0x27b2308c3fb0c22 0x13aa312c6690c4a 0xb5c3a5466988b2 0xb5c3e349ed85aa))))) (q (q (q (q (w 0x49c26749fd8f86 0x280620c837e93ff 0x148a4fbc2db13ed 0x144c2844a03836a) (w 0xec2b545098322 0xfea503c039140b 0xdc2b54a09877a 0x187c33d4a0b806a)) (q (w 0x28361a3861f8dc2 0x1352507c2d70ef1 0xada508c1290882 0x28561a18a1392d6) (w 0x8ea50bc129099d 0x8ea50cc2170436 0x10e42664a1b83ae 0x245e48b822c943b))) (q (q (w 0x135250fc1270631 0x1a72510c36306ca 0x288e341869d8df2 0x257a346c6f90d19) (w 0x1dc4e7495f89c2 0x289e1de84d4944b 0x9343ec824b0e3d 0xb6c4154a29844e)) (q (w 0x28b61c4852a9457 0x12ac517c3870905 0x28ce21f84d49463 0x1b2227dc4fb08fd) (w 0x27941174a358de6 0x28de1c683fa93cb 0xdfa51cc4e309a1 0x138c2664a3b89c6)))) (q (q (q (w 0xc961928758947b 0x11fc51fc45d06fd 0xfda49ac3db126a 0xe1c1fa4a4180ee) (w 0x13ee27d84ce9487 0x133a476c8ed0d25 0x68c1364a4587ae 0x1294255837e948f)) (q (w 0xdfc22e84ce9493 0x29362708a3a9497 0x1352527c4950bad 0x105c2084a518786) (w 0x105e48b85868823 0x198248bc07707f5 0x7640e2466192fa 0x4a4bec2cb058a))) (q (q (w 0xada396c7390e5a 0x27c43414a538c3a 0x7c00e836b000e 0x3d407b80b50162) (w 0x2c615785c8803f 0xc6205ac1970025 0xe941c741978502 0x29564b184f293e3)) (q (w 0x11fa52bc6bd0dc9 0x118c2d54a59887e 0x297621c84cf14b7 0x104452fc3bd07e9) (w 0x141c3eb83850f9a 0x29861c087d50f96 0x11fa531c49109e5 0x652532c485074a))))))) (q (q (q (q (q (q (w 0xa442cd86158c2a 0x50c4ba846c8523 0x84e10988f894cf 0x135c0a188e709e5) (w 0x291652284d494d3 0x16c2535c0c30285 0x14a42844a6d8502 0xeb41d1853094df)) (q (w 0x29ce28385aa94e3 0x29d615b8907028d 0xd0a53bc32f0685 0x49c18a48d391a6) (w 0x29ee2b0831894f3 0x13c253ec12709aa 0x262427b4a7f9366 0xabc1894a8188de))) (q (q (w 0x23bc0a24a83854a 0x2a1e0838142950b 0x14dc25088e10bb1 0x30c248897691c3) (w 0xe342424a8994d6 0x286e50d823e9517 0x2a3601d803307ed 0x1aea547c8ab068d)) (q (w 0xa042d64a5794ae 0x14e420685829523 0x179c21f87da881b 0x2a561e1856a9527) (w 0x13dc54bc9b307d1 0x25be4b786aa9533 0x50c54dc907056d 0x1a9c46e84f2953b)))) (q (q (q (w 0x34c54fc46f11bb 0x11b44ba81469543 0x2a9620285829547 0x34c4bbc9770285) (w 0x2aa60ff8196954f 0x2aae0df854d0a59 0x1f7a556c40309ed 0x101c3874aaf8bd2)) (q (w 0x2ace2f487c49563 0x2ad62798a570b05 0x50a345c68b06d5 0x135c2794ab78202) (w 0x2aee0bb870e9573 0x51a55ecaaf0f89 0x31c5404abf81a6 0x2b0e35984f49583))) (q (q (w 0x24aa355c6bd0d55 0x102455d4ac583fe 0x4c0958ab29577 0x1e543e580a9158f) (w 0x133423187df0b5e 0xf040094ac989aa 0x11ec23f8391014a 0xf0c4d584ce9597)) (q (w 0x16ac2d884631357 0x2b242ad87cb0f2a 0x1afc4648a769593 0x1f1c4fe8753159b) (w 0x2b3e0af815509e6 0x19c2568c4051531 0x2b0439746718d02 0x2b342794ac1896e))))) (q (q (q (q (w 0x2b4e4e488d2959b 0x18ec55c8ab7099d 0x1a9c38386f30d66 0x1a96069846f0d4a) (w 0x2b3c39780c7153d 0x1dcc09384cf09ae 0x11ea352c7c30d4a 0x101427a46a78722)) (q (w 0xe4e1c983f4953f 0x161a55bc8e70289 0x7141614acf880a 0x2b5e0cf81c495ab) (w 0xf642664ad98586 0x2b241bf8adb87be 0x13d2564c7d50f96 0x1ae427a4add881e))) (q (q (w 0x50a370c6e10dc6 0x1e545634adf81a6 0xf7c1ec84d1088a 0x2b2421c837f0fbe) (w 0x1cba563c7d50f96 0x1be43414ac982ee 0xdfa341c36b0d82 0x14dc28e4ae18872)) (q (w 0x2b960ef82c895c7 0x2b9e35b897308d9 0x14b2574c2ed0585 0xdaa575c551037e) (w 0x1acc27946858d0a 0x14aa577c70715db 0x24042994af1871e 0xedc1c949018a56)))) (q (q (q (w 0x28f61dc8a3c95e7 0x4a57ac1dd0aa9 0x17a43e2812b0252 0x1f2c1bf8a450f2a) (w 0x9e42d74af78faa 0x2bdc3ef4af98b86 0x121406f84c295ef 0x1a241b544c388f6)) (q (w 0x2bee1dc84cc8d13 0x16ac2d882a50b91 0x2bfe172834295fb 0x13d2580c8df0ba5) (w 0x2c161f58b039366 0x2c1e1d9840700aa 0x1a5c371863d0289 0x2c2e02a83ed1613))) (q (q (w 0x13da511ca2306d5 0x1a4c45647c18f82 0x4ac26a4b0d8e0e 0x159c01c84d4961f) (w 0x11fc0528acb0026 0xc445594acb894e 0x2c462b384d50623 0x13d2560c4871581)) (q (w 0x49c2678b1389ae 0xb3415b80d30ee6 0xa043e18ac10bca 0x14742f485350f8a) (w 0x1af4359866d0d9a 0x1a5c34c87070dc6 0xe1420288ad0d26 0x2c441d983bd0f9a)))))) (q (q (q (q (q (w 0x1f7c13785ab0a06 0x2b2c3e785c10b5e 0x180c30087d10fb2 0x1f5c56387cb0f2a) (w 0x1a5e57b85c10b5e 0x2a0253fca7f1159 0x34c15b4ac18186 0x1f1414087c31597)) (q (w 0x239258ac26f0bd2 0x2a62476c8ad11da 0xb945694b1787fa 0x2bbc3634ad3892a) (w 0x2bbe0d582c28d8f 0x2c663eb8ae30fb1 0x19b44fe8b150ee5 0x1f143718281024e))) (q (q (w 0xe1458c85e90d96 0x1f7c26788ff0f9a 0x1f5c303860b09c2 0x1b2e2d585030b5e) (w 0x2c563e683bd1621 0x17a43e282810d49 0x1f7c58a86a5870a 0x16bc36587d113b6)) (q (w 0x1a5c3ee8af7158e 0x2aca365c7cf0fae 0x2c644fe850314da 0x1af437786cd0baa) (w 0xfa434986990e0e 0x1a4e3eb87d90a6e 0x1c3c397817115a5 0x1f1c34984091576)))) (q (q (q (w 0x1f7c303860b0fb2 0x1652349c7d7070a 0x67410d8557162e 0x1f14189811d0676) (w 0x1a942d885e90ac2 0x1a5c3ee8ac70faa 0x1f5c1c283b30fbe 0x276c47687d90c12)) (q (w 0x1f341c286930fa2 0x133426788ff0766 0x1b2c2d985c508c6 0x1f5c34b87dd15ee) (w 0x26fc36446938f9e 0x1a6647f86a68d2f 0x1a9c22e89ab0999 0x1f2c57b86930f2a))) (q (q (w 0x2c443ef46a58b5e 0x16bc56386a5077a 0x117c23186988d4b 0x2bdc3e586930d4a) (w 0x1a6627088fe8d27 0x1f341c2840514fd 0x133c1d983bd09ae 0x17bc47246a589aa)) (q (w 0x13c435d86bd0dea 0xe1445646bb956a 0x1f7c18884ce8d7b 0xc462d585b108c6) (w 0xc44364c3b906fd 0x141c2b187cb0faa 0xc465638693135a 0x234a349c38d08f5))))) (q (q (q (q (w 0x1540a246cb85ca 0x1c1e1c083ec8deb 0x14223cac2d5068d 0x27c151450986ce) (w 0x23b61b08a6e8547 0x70a145c18f0515 0x62c0e441c38316 0x171e28c85c68393)) (q (w 0xa221c7c361071d 0x6341004289831e 0x111e1b284468403 0xe420e3c18b038d) (w 0x63c143439186c2 0x24ce28c8932850f 0x24122e4c5190b91 0x14542aa490586c6))) (q (q (w 0x156628a85588aab 0x155a2bec5170af9 0x63c49d45578a2a 0x26ae0398a249277) (w 0x2c24dfc36113e1 0x14342a240b188c6 0x16fe28885be8a8b 0x7b21dac35b0769)) (q (w 0x14342a341ed830a 0x152628685488a8f 0x9d22dec5110b79 0xd742184275830e) (w 0x6e60c181b88863 0x24d20c4c1890a09 0x144414845059346 0xaf60cc82bc8523)))) (q (q (q (w 0x1a30bc617000d 0x184c00346198c32 0x184e3218194800f 0x652321c6450329) (w 0x192c0ca46458c8e 0xa76333829c832b 0x17b21b5c68706d5 0x1bfc2f646478dfa)) (q (w 0x18ce38286328bdb 0x18b214ec7050539 0x1b8c313462d8de6 0x18ae340862a8c4f) (w 0x18d2317c6810c5d 0x1be436046358d02 0x193e37c864e8c97 0x190a328c6f90ca1))) (q (q (w 0x1bb400346438df6 0x19163768644800f 0xdaa333c6ed0d09 0x1ac4350436b8db6) (w 0x185e35886168d03 0x195a342c6b10d11 0x19cc30c46578ce6 0x62e0c580128c33)) (q (w 0x4a0cdc19b0025 0x63400941918322 0x63e0c78012831b 0x4a0ccc1990025) (w 0x1dc400946738f4a 0x1a263d980128d0f 0x4a350c7bb0025 0x1d4400946b18f6e)))))))) (q (q (q (q (q (q (q (w 0x4e3de80128d83 0x6a2005c00b0351 0x1e9c0d4400f801e 0x142c1af81888353) (w 0x2c628c80b08313 0x19ca0c8c3670321 0x20f40d4450b86ae 0x19ce3be86868353)) (q (w 0x1a82343c8410d11 0x211435846899092 0x1ac63ae86c08d43 0xa42009c84d0025) (w 0x26e428e4291830e 0x1f543e58ae08d83 0x122c34246db8622 0xd44e7448b8926))) (q (q (w 0x108c45946e387ee 0x1b0c0c4442387fa 0x1cbc0bb804c8ddb 0x11ac211849507ca) (w 0x1aac36f811d03ea 0x17a43668a350f8a 0x180c3ec87dd1632 0xe43eb860b0c0e)) (q (w 0x140c2b384e309a2 0x29843ef83b90ac6 0x10fc1dc87cf0ac6 0xde4188842d158e) (w 0xee4570404d8db6 0x108e18887d50f96 0x13456385070ac6 0x138e15f893a809b)))) (q (q (q (w 0xd0a36fc00b031d 0xb941a346f38642 0x14f429f88f88df3 0x14fe053897c8a7b) (w 0xd1437dc61f0b0d 0x199630b86648dfb 0x1bfe2eb897b08d9 0x296a382c671056d)) (q (w 0x116c2d8475188b2 0x2c241f747718b5a 0x1e9e0a287728f4b 0x51c06880cb0c31) (w 0x1ede196861a8f67 0x1eee45589c90689 0x1ef6005800f139d 0xb12420cb0907d5))) (q (q (w 0x1f12422c28301c2 0xd0c3a98323023a 0x10b426748b394ee 0x30c535846d0202) (w 0x1bfe06386fe926b 0x15ac49dc2190af9 0x120a512c56313e3 0x31c2364a5b8176)) (q (w 0x1bfe16d86fe94c3 0x2a8a537c6850da9 0x151253fc4950186 0x273a55dc6430da6) (w 0x12543784ad3806e 0x2b861de84d08de3 0x175257bc12709a1 0x187446882b70b36))))) (q (q (q (q (w 0x11fc05189ce9613 0x1334267803b1623 0x2c5e1c08a08962b 0x1f7a58dca8d139d) (w 0x13458ec7db0bce 0xadc2ce85d6963f 0x8e01180fe9643 0x1cbc3b9805514fd)) (q (w 0x23e253fc17902ce 0x273a47cc5710ade 0x1342591c1250242 0xecc2664b258202) (w 0xef45124b27885a 0x19fe33f8346944b 0x1cba29fc0ad0a7d 0x5b43e388ab0df2))) (q (q (w 0x13da37cc17102e6 0x1ef2594c67d1296 0x262423547bd8faa 0x2cb60e985449657) (w 0x141c1c5854b0a55 0x1a0634086c2965f 0x158a598c50715f9 0xa5c2df4b338a0e)) (q (w 0x186214bc5d30bb2 0xfb41f48029002e 0x11bc04c84308b7f 0x16fc3514b3588d6) (w 0x11ac23780990862 0xc441ca836a8133 0x11ac59a842d0d3e 0xdae3ed87c90fa6)))) (q (q (q (w 0x1a7e2e98b2d0bad 0x137a596c117139d 0x158a26fc6670d5e 0xed2357c5750772) (w 0x2cde1f683e90052 0x2c5259cc40509ed 0x186c36b4b15887e 0x28cc08d84ea9677)) (q (w 0xd0c4a684f2967b 0x2cc41ba8310967f 0xdd459e4b418faa 0x10fc18883c306e6) (w 0x2d0e08d8a32967b 0x13425a2c12b14a1 0x2d260958b478786 0x134a010c02103cd))) (q (q (w 0x1a420f3c12b0786 0x16fe59b84d38b7e 0xfaa151c2a301fd 0x7fc4e74b4b8766) (w 0x273a5a6c5070ad6 0x11143e28b4d0786 0x2d363ef8b410bd2 0x15f25a7c5f30685)) (q (w 0x15ac563821906e6 0x2c725a8c5071666 0xe42b54b4d969a 0x2d561e184d116a7) (w 0x2d5e1e1812509a1 0x2d6629983a70a59 0x13ca2d3c5a70629 0xdd42e44ae795ce)))))) (q (q (q (q (q (w 0x16bc2b08a830622 0x1f0a5adc28114da 0x49c3b98b5b154e 0xe1426784cd0202) (w 0x2c745a68abd0fae 0x2b62553c7cf13b6 0xc5255ec5c91266 0x16bc27580b1023a)) (q (w 0xc44140837306ea 0x13b43ef85e90f8a 0x55c5588a9895b3 0x2ac455087729563) (w 0x135c56c87c3070a 0x1f3c4ed8b4d0fae 0x13ac08e84d50766 0x2c74188837306ea))) (q (q (w 0x17a43e284ed154e 0xabc2e44aa18fbe 0xc5418c85610b5a 0x13ca553c28109a2) (w 0x4743a98ab189ba 0x27f45a785d695b3 0x1bbc35688c90f8e 0x1af43ec860912f2)) (q (w 0x1f742688aa70766 0x1aa44a98b1d0872 0x1f7c2f487c515b2 0x10b423589730d6e) (w 0x2d343eb83851542 0x1adc55c89db0f9e 0x2a84216846b12e6 0x1f3c5a687d7070a)))) (q (q (q (w 0x2ec2424aa193b6 0xa841444aa78702 0x2d6e18c8b4d862e 0x1f7c45c86b315b1) (w 0xe9424280bb0286 0x40458a84870622 0x10fc26781270ee6 0x2a8458e8aaf0f8a)) (q (w 0x2d7e4ac814296bb 0x2d862b0892b0631 0x2bf4275811d1466 0xc4459e837306ea) (w 0x10fc27687d50f96 0x2d9616d88e096c7 0x2c725b3c3c31465 0x2d7455787c516c6))) (q (q (w 0x46418b4aa19542 0x2ac2234aaf83fe 0xe042954b5d89a2 0x2da61c2846a96c7) (w 0x2bfa3ddc7bb0f8d 0x1f1c3dd8ac91392 0x2b2646b87d68f77 0x1eea5b5c1f50af9)) (q (w 0x181c3e846f98df2 0x131459847bb9542 0x158a5b6c7d516a2 0xc5a5b5c56b16d6) (w 0x273a5b7c33303ea 0xdd43ea8b31088a 0x15bc2c14b719692 0x11ac2458b738802))))) (q (q (q (q (w 0x62457e86c3085a 0xe1429b8b190a06 0x1f4c3ea8b710fae 0x17a43e287cf0f92) (w 0x179c3ed804d06ea 0x19d445b89790fbe 0x1f6437c867b13b2 0x1f7455087d10f76)) (q (w 0xdac2dc88e496e3 0x6243618b730916 0x1f5c1c285371632 0x23444ec8b7116da) (w 0x19e433d8979116e 0x1f243e986f90cea 0x1341ba87cf0fba 0x1f443ef85e70fb6))) (q (q (w 0x1be63dd87d91542 0x10b41c28b410fad 0x1542048a7f0cd6 0x1dcc397870f0186) (w 0x1be40b3817902f6 0x179c3ed87bb0fb2 0x1f443ee83e70f9e 0x2c52335c7df1542)) (q (w 0x19ac58e804d0956 0x1f4427e8aa10fa2 0xa04161404d9542 0x1be626e84f48cd7) (w 0x1eee27484e706fd 0x158c2b583df1275 0x1a3634686629277 0xe141e38a7f966e)))) (q (q (q (w 0x114420286bd091a 0x2c6653785469543 0x1c1a5b6c1c30a59 0x2dc60a9848300a2) (w 0x158a482c4571209 0x129c1bf4b758aea 0xe41004b778962 0x158c2b5857916f3)) (q (w 0x136424484f096f7 0x14ac1d28af096fb 0x12f425b837e96ff 0x2e0634883b4896f) (w 0x22be22e83db115d 0xd0a5aecb5d0999 0x74458c4b838646 0x2c662c18587073a))) (q (q (w 0xd125c2c117099d 0x37c0be4b878646 0xc5c05482889713 0x18643484b8b8626) (w 0x2e3e02a89cc971b 0x171a5c8c27f0595 0xdd458f4b93855e 0x2a3e54787c6963f)) (q (w 0xe945bf84730621 0x2dfe3e588d70a0e 0x2e5618883a708f5 0x2e5e14081f50625) (w 0x2d425cac43f1729 0x16c2211c54f0846 0x3040a14b99888a 0x2e761ed837e9737))))))) (q (q (q (q (q (q (w 0xc425cfc2810629 0x2c74026843f0962 0x147428185629743 0xe1423586a911f6) (w 0x10b41dc8b330fae 0xebc1888ac70db6 0x1f3c58e84870a6a 0x49c3524ba39742)) (q (w 0x12f43978ac10ee6 0x1a32560c4870622 0xf1c2fa8b37081a 0x1adc35e84f116fa) (w 0x1aa44b9895313b2 0x1f14560842d08d6 0x1f243e984050bd2 0x1f5c1c284870fa2))) (q (q (w 0x2c740268ba316fe 0x1a365d087cf07ce 0x1a34560c6010fb1 0x2df404c468d809a) (w 0x1a3634687de96ff 0xd0a5d0c127062d 0xe145644ba38652 0x12343334ac98702)) (q (w 0x2b2459b836b0d1e 0x2e962cb87c90fa6 0x2b245d284ef06d5 0x10bc26944ef8b2e) (w 0x25e41b58b3708d6 0x2ad4359856f1362 0x1e4c3e484f11316 0x1b845b944d3880a)))) (q (q (q (w 0x1a0c0c446e194fe 0x28d436e851d16e6 0x122437086951362 0x1f5c1c284d3091a) (w 0x1f4c2bf84050846 0x14d43ef85970f92 0x2dfa269cb950f9e 0x26c44bc894b1542)) (q (w 0xe142c186dd0dca 0x101426987d70bea 0x1f3c30087d90846 0x1f243e98535172a) (w 0x108e3ef85970f26 0x24ac5198b610b61 0x2c5421f8b3d1622 0x2e341da44d38f96))) (q (q (w 0xa400b8369085e 0x22b41f6809908d6 0x262c35989b112f2 0xc5a00bc40509e2) (w 0x22cc0fa802993ba 0xbe417e87c70f7a 0x1f7c2f28605059a 0x13542d1893a8d07)) (q (w 0x1f1c19f88b309a2 0x1a0c2d985ff0c0a 0x23244ec87030b0e 0x1f7c35f86b90d6a) (w 0xecc2b784f50afe 0x10143e988ad14fe 0x12443978489091a 0x1e4c2cb8ac9002e))))) (q (q (q (q (w 0x1f1426987cf0f92 0x1f4421187df0bd2 0x2c0c0268b1d0d1a 0x13456087d1080a) (w 0x10345a887d6802f 0x27644568a7f0766 0x15fc3e487d312a6 0x19ac3e1440d880a)) (q (w 0x6ac30d82cd059e 0x14ec29182510686 0x161c58c81890f8e 0x1b7436186050b06) (w 0x26c43458685146a 0xdac277848d0d2a 0x1014206867b0d52 0x172c3c987c90fa6))) (q (q (w 0x17e42f487c50b2e 0x2b2426d84d90bea 0x5c26b8b150f9e 0x1f4434684230fbe) (w 0x1345608b1d009a 0x10361408ad4802f 0x5a211c64b0c25 0x2d7200bc04d0c06)) (q (w 0x136512893b06f2 0xe4a269c38d0a55 0x23fa277c3f5074a 0x26ac3d3468d88ae) (w 0x2c8c3d346e180a2 0x11ac21684d50202 0xfd41fb838100a2 0x1ef610c82008f4f)))) (q (q (q (w 0x23fa459c069139d 0x29824d5c46308b6 0x2b743874a618922 0x51408287b29543) (w 0x1361de804c9583 0x1342564ca570b0d 0xd41fb4b038f76 0x2c561e0856b1623)) (q (w 0xfd2346c45d0d19 0xedc5ba4b198712 0x13440558b1a9647 0x247a58dc3bd11fe) (w 0x404055846b0dc2 0xef447f84d1085a 0x237e46f84f28dc3 0x28cc094812b139d))) (q (q (w 0x2a3a48fc5e90f8a 0x168c2f28605059a 0x106c275811d0d4a 0x22bc36d8375075a) (w 0x1b843d3893b07b6 0x1f643e887d50f96 0x1f341de8b510fae 0xef448f87cf002e)) (q (w 0x19044bc85e90f8a 0x1f7c35f86b31192 0x1a9658e80170f9a 0xdfa370c3870621) (w 0x1a9427947a7887a 0x16aa352c7dd0fa2 0xf5c51f491f887e 0x1f341de8b50951f)))))) (q (q (q (q (q (w 0x2d4658e8b37802e 0xdd459e8b2d09d5 0xc4447f84d506e6 0x1f34596c43f077a) (w 0xdaa59ecb1d002e 0xff420583f50702 0x23942f785b9156a 0x1acc35b897911a2)) (q (w 0x22ca1b5c3bd0a6e 0x13541fb870f088a 0x13c456c83fd081e 0xef42f487c506d6) (w 0x1f642cb80170f9a 0x2d4459e87cf0fae 0x1a9458e87d10fbe 0x16cc4fe85d686d7))) (q (q (w 0x1a960958aa88b73 0x1c3e17b89d7139e 0x1a1416782d30329 0x17dc2b8856f0686) (w 0x4742d384d48faf 0x16cc2ff831b1392 0xe9c1fa45a78fbe 0x14d42c183fd0726)) (q (w 0x1f0c3eb85a70d06 0x1cbc30287c70e1e 0x1f3c24684890922 0x17a43e28b2d077a) (w 0x1ad446489d90e06 0x1f4c3e586bf0d72 0x5c3e687930f92 0x1f7c3ee84870fb2)))) (q (q (q (w 0x1f4458e836b166e 0x1a0e1e083f68b4f 0x11fa35ac8b3139e 0x11ea387c44301ca) (w 0x106c35a46e18dc2 0xfdc20a86da8837 0x10561de88b30836 0x106e222812909a9)) (q (w 0xef420d84151541 0x169c3ec85e90f8a 0x1f343e88b1d0fbe 0x2a4c3704415802e) (w 0x1f3424385cb13b6 0x2c741b58415002e 0xc421b5c7df0fa2 0xe241bf841588ae))) (q (q (w 0x1f2c28388d71646 0xedc1fa45a78faa 0x1e4e2098a008d6b 0xdfc2b384130dc5) (w 0x10d43ea87cb158e 0x290a371c6e10886 0x110c23f47c58832 0x1f5e1b98af28fa7)) (q (w 0x1afa3ecc4390b55 0x18043ee48b39196 0x10d418847dd86d6 0x232e3ea87cb06fe) (w 0x28061b98379097d 0x290e2e584571681 0x290c25f854b0b4d 0x5c3e6836b163a))))) (q (q (q (q (w 0x169e3ee85cb167a 0x13bc00b83bd0f99 0x5c3e687cb0b4e 0x105425f45a7967a) (w 0x2c7459e85a70832 0x172c00b87cd06d6 0xedc46544158fba 0x2b4c1fa44bf8dc6)) (q (w 0x12fc20c838707f2 0x5c3e686e10886 0xdfc21e89ce897f 0x1f2c2838b23162a) (w 0xe4a188c3110faa 0xc463e58311077a 0x1f3418884130db5 0xb2c2dc4311802e))) (q (q (w 0x152c51645a78b5e 0xa1418c45b98a0e 0x5c52f87cc8db7 0x16bc49982c48dc3) (w 0x2abc49546e38502 0xd0c2d3831b1392 0x1f2c37189fd0392 0x10b455987c70b96)) (q (w 0xe04237846b0176 0xdd43ef85b90dc2 0x25e400b87cd0832 0x1adc46488d10c12) (w 0x1f3c27986bf0d66 0x12fc18885cb13b6 0xdac58e87d1082a 0x123c27b41c98fba)))) (q (q (q (w 0xdae2228b848623 0x105600b8ae10f99 0x1d4c20a811d1565 0x135c3e887df09ba) (w 0x29c34941c98392 0x240220ac38d0906 0x13da25fc52b075e 0xf741bf45a79602)) (q (w 0x249c52b85888b73 0x14dc2c446e1881e 0x104427e8b1a8dc7 0x5c3e681c9163e) (w 0x11ea00bc7cb0faa 0x29d20e4c43f070e 0x2b2449347538182 0x7842ac47cb881e))) (q (q (w 0x141c48047cd875e 0x1f56053818a8f9f 0x1f76309865103d9 0x494465c4d7168d) (w 0x273e0ff83169393 0x1fdc4edc5e70ff5 0x10b423687eb087e 0x54c05d83c309aa)) (q (w 0x13cc3598979024a 0xc5c3f049fd9392 0xc14521c31b145b 0x1c44125822d068a) (w 0x1440328949006a 0x1afc464862313fa 0x1e6409289c909e6 0x1f0c4a4823a9393))))))))) (q (q (q (q (q (q (q (q (w 0x8ea4fec241049a 0x159a549c5670b1e 0x22cc27b4aa183fa 0x2ace0fc83169167) (w 0x83c1e884530c99 0x4de09b8135039a 0x290a107c56d0acd 0x27221e8c345170e)) (q (w 0x114e2768465130e 0x1fec10786fb07a1 0x92c22986010fea 0x19361d9820e88a7) (w 0x27644a9858707d6 0x17a409387e08df7 0xf440f4822c9487 0x1f8a55ac8c90c46))) (q (q (w 0x93c12587f50c12 0x2b4e26b84d0958f 0xf42229c40708a5 0x1fd420486fb0cf6) (w 0x114c3f686070ff6 0x2401b80350066 0x89c02883e700fa 0x13521e8cac70106)) (q (w 0x179c3fb83bd088a 0x1bee27e84d088a7 0x1fec56cca4308a5 0x2bce3f480730f32) (w 0x137456643d187a2 0x1cc43aa82e5159b 0x1fec3fc815d02ae 0x181c30087ed130e)))) (q (q (q (w 0x7a45164b0188ca 0xd14116831b0642 0x13dc35f88c90c46 0x55c39887550922) (w 0x1fd4126840502ba 0x1943cc81211602 0x1c44028806d0fd2 0x16bc3fb4a2d87a2)) (q (w 0x28b40b287ec9603 0x29521e8c3d10e22 0x1b6a516c32f09ba 0x290c3f087f703f6) (w 0x1fec58dc5e90bce 0xf4458ec7c31292 0x2c7e0b1871087a3 0x1fec0418b1b00f9))) (q (q (w 0x1f8c58f800907ce 0x2b1c3e54b1f87a2 0xdc01a8711041e 0x2c7c4a4879900ca) (w 0x1fd42328605130e 0x1f8c30587ed0c12 0x1f821e8caf307a2 0x252618d8323062a)) (q (w 0x89c0418ad900f9 0xfcc26a4ad98012 0x1fe21f9c441090a 0x29dc3008af385ca) (w 0x1afc12688c90fea 0xcbc26e84f314aa 0x58c39887550fc6 0x2b64388815d02ae))))) (q (q (q (q (w 0x12843984ad98ff6 0x2c7e302815f0ff2 0x1fac07184871331 0x266256ccad907a2) (w 0x2b643f680e309fe 0x161a1e8c3d10fd6 0xdc3f4820f0812 0x2ad437344ff80e6)) (q (w 0x594388803509fe 0x1fd4126814d0f32 0x182c30387e30ff6 0x13d227fc3d100a2) (w 0x2ad655a86bf15a6 0x1fea569c0dd0e61 0xcc01b8051156a 0x1cc3f48407158e))) (q (q (w 0x19438884ff0fda 0x1f2a56cc3d10f32 0x18243fa820f163e 0x1c445638ad90fc6) (w 0x1e640328037006a 0x83e1e884ff0fda 0x2c721e8c1fb0631 0xc841a2420f841e)) (q (w 0x1f2e01c818c89ff 0x2b4a521ca430ff5 0x13b43fc89870942 0x2b66283856a95a7) (w 0x15062a0854311f1 0x150e2d985b51601 0xc5447cc5e90fc1 0x54c3fd8351014a)))) (q (q (q (w 0x23e2580c20f1486 0xd445808799139e 0x175a580ca430ff6 0x125405380a50a86) (w 0x23440a987eb01da 0x1fe417283490cf2 0x9540b087310c06 0x59438886070fea)) (q (w 0x2c043f187fb065e 0x83c521815b0eaa 0x2c762b785868a87 0x1f8458fc1ff0631) (w 0x74137861904e6 0x150405980f3053a 0x1a2c2c385890b9a 0x2c7400f84a30936))) (q (q (w 0x2ec3f787970fca 0x276433c862d0cee 0x1fe417283490cf6 0x9540b087310c06) (w 0x59438886070fea 0x2c043f187fb065e 0x1e64012815b0eaa 0x290c0a9854301c6)) (q (w 0x1a0c3f4401d841e 0x38c3cc801d0812 0x14043fa87110a86 0x290c0a9860702ca) (w 0x135c494401d841e 0x290c0a980a7003f 0x7c27940b3841e 0x124423789790d66)))))) (q (q (q (q (q (w 0x29c07187310fd6 0x2ec1df879901aa 0x743f68a4302a6 0x83c1fb83f90702) (w 0x3ce1de83f6803f 0x2c043f18a431291 0x290c22989c884e7 0x743f68b010fc6)) (q (w 0x1cc424887ea853b 0x23e21a4c0d501c6 0x9344fe87c303f2 0x13d435f88c9068a) (w 0x1f8c00e87ed0f32 0x135c43344539602 0x114c3fa449b9486 0x1fb41a48ad30c02))) (q (q (w 0x290c1078153003a 0xc8c4e787e088a7 0x1e6424d84530636 0x290c0a9829d0692) (w 0x1fb458087e3041e 0x1fec00f83fd003a 0x93458d87c2803f 0x9cc58087e314aa)) (q (w 0xd243fd80b3014a 0x1fb41078a4302a6 0x2bfc3fc429d803a 0x232414e87f50c02) (w 0x2cc13984f30d7e 0x2941a487310ff6 0x83c521815301aa 0x743f68b010fc6)))) (q (q (q (w 0x54c56989c88167 0x2cc00e87ed041e 0x83e58087e31486 0x27243cc88cb08a5) (w 0x2c043f18a430166 0x83c30087f5080a 0x743f6801f0fd2 0x15c55a420f8ff6)) (q (w 0x7e420387c3158e 0x55c18b8711007a 0xcbc19187550fc2 0x1e64107831b0ff6) (w 0x1fb400f87e90166 0x290c58087e3003a 0x12841728b3e803b 0x2ce32c822c803f))) (q (q (w 0x184a107c2df1745 0x652139c243048e 0x135214ec243048e 0xc6c1a24323824e) (w 0x114e15083188693 0x2c3cc449b862e 0x16aa251c7f1001e 0xc5a2a0c45f08ae)) (q (w 0x141c2a0454383f6 0x252612d823a9197 0x35609080d502a5 0x8fa4e4c07507f5) (w 0x28ea4e7ca1b038e 0x2ac26649fd88ba 0x30c4de4a3b89a2 0x26ce4d983ea937b))))) (q (q (q (q (w 0x1482521c2850629 0x1aea478c5d911e2 0x141c4f846bb8a6e 0x6f411b49f19666) (w 0xc5c0548312956b 0x28c5468798958f 0xfa41e4858295a7 0x1b7436689550802)) (q (w 0x12d439f43c9916e 0x13522c1c2d5131a 0x10641fa498d8146 0x11ec3ea84828833) (w 0x14d40d589ba95ff 0x8b2580c52b0a66 0x8ba58dc1e90c46 0x291452546618cc2))) (q (q (w 0x38c09081529497 0x2cb6150833a963b 0xb0418c4b378436 0x25b64b68346967b) (w 0x2e725a0c0a5031d 0x2d1e26a84d108b2 0xa941434b518746 0x120a5b0c5b10b56)) (q (w 0xe42482c3f9120a 0x2dd6242847f074a 0x10fc2d84b7f8882 0x16ac15285b0970b) (w 0x81c4f94b8d887e 0x2e3414385b0972b 0x7e45ad4b9d887e 0x2e960e082c89747)))) (q (q (q (w 0x2e9e0c6818b047d 0x245e1b08363122d 0x177622f85dd0b91 0x70a4b6c2d512d9) (w 0x70e295853303ba 0x15f22c1c5830fd9 0x1ef42b14ba987be 0x38c39647bd8ad6)) (q (w 0x2eb61c685329757 0x2d461fd8b5107ed 0x15aa5d7c38b06fd 0x19443094bb1877a) (w 0x145426988809767 0x9343ca4bb58a26 0x28dc4828a8a8f2b 0x19641154905871a))) (q (q (w 0x19d44b482b48cb3 0x864111803e976f 0x2eee110857c9773 0x121423f838b1495) (w 0xe2c2414a4b9346 0x2efe18d89fa977b 0x10de21b845d08fd 0x2f0609080a702a5)) (q (w 0x13425e1c0e1128d 0x2f16587844708b2 0xc52076c00901d9 0x2dec2684bc786a2) (w 0xb0a5bdca251276 0x2f2e1648bc99682 0x21d2223c459088d 0x29c2d74bcd836a))))))) (q (q (q (q (q (q (w 0x10402189f2979f 0x15941ec856a8083 0x203c2f4889c8087 0x2f462f4886287b3) (w 0x2f4e02b80630e19 0x2f4c3bf80530e31 0x2f5e1c283ec97ab 0x1fb25ecc4090b11)) (q (w 0x26cc27b4bcd979a 0x26f25edc4051367 0x34c2364bdd870a 0x28e61dc8a3897bf) (w 0x200c3bf81070ebd 0x1e2c083876697c3 0x17a443e4be3901e 0x15925f3c80717cb))) (q (q (w 0x34c53a4be98aee 0x2fb620283ea97d7 0x10c2b28bbb062d 0x2fbe49d84d09777) (w 0x2fc640d80630ef1 0x20a232ac6170ca9 0x1a22131c72104c6 0x1b7a5f9c8890016)) (q (w 0x1e725fac25d04ae 0x8da5fbc80b0016 0x6a4005818d0316 0x8dc019818a97f3) (w 0x3c5fb4bfb8476 0x2ff6091831697ef 0x2fe25ffcac717f5 0x2ffc18b4bf9801e)))) (q (q (q (w 0x1e1c5fc81ef17ff 0x2c3394c018efa 0x300e3c3800f0f0e 0x208c005800f0f41) (w 0x16b43b88932980b 0x302603887a0980f 0x135246fc8df0bad 0x2d641c74c0b815a)) (q (w 0x20941c2881c981b 0x3046283852c981f 0x8da609c2a70625 0xc5a60ac1df03b2) (w 0x304a60bc1ef1432 0x103c42e429f853e 0x17842d74c13880e 0x26c41f545e188fe))) (q (q (w 0x306e2218b749833 0xc5a60ec0e71339 0x28e45244c1f829a 0x308e03e81529843) (w 0xe143f44c259682 0x30a61c287f2984f 0x262a615c1fb0ad5 0x3a423f498b8922)) (q (w 0x30be10c8c02985b 0x30c62f481f50eed 0x8740ce81a31801 0x7cc5f44c018442) (w 0xf0c08d84d09867 0x159401e8562986b 0x30e601c8314986f 0x30ee15282af1506))))) (q (q (q (q (w 0xfa261ec0690ce5 0x4b261fc46b1302 0x109c1bf4c418076 0x310e08e84ce884f) (w 0x235a622c5e90eed 0x1ef2623c3af074a 0x6fc0de82870012 0x170c5628c031893)) (q (w 0x141c3be85ab0b62 0x290c1268bbe9897 0x19cc3de87730156 0x2c543bc81bd00a2) (w 0x181429683dd07ee 0xedc2a8878b1666 0x170c1bf8c031646 0x141c3c3877d0b82))) (q (q (w 0x141c1ee8b14989b 0xf044f883c11666 0x16b430080ad0ce6 0x7a41c48507189a) (w 0x19cc1db87a6989b 0x313410c81f71666 0x1e9e1c487870efa 0xf041bf843d0ce5)) (q (w 0x1df43d3856b0086 0x10f61c485070f0e 0x300c3d3c5510a59 0xedc59985791896) (w 0x17042e1837f0086 0x1e1c3be843d0b56 0x19ca21ec3890a0e 0xf7457e8445162a)))) (q (q (q (w 0x1e1c1bc83b71666 0x31242964c4b8a0e 0x8645628c030a9a 0x1df4599856b13e2) (w 0x10e447f4c498a0e 0x10f4625837f0ea2 0x141c3c3877d0712 0x312e525838e887b)) (q (w 0x300c10081bd16b2 0xf421e85070f0e 0x2db41d38c4a989b 0x294626819d03e6) (w 0x2b413e82830152 0x19cc21e85070f0e 0xf43be892b007a 0x313e2218672989b))) (q (q (w 0x31342d884450ce5 0x19ca626c507007a 0x8ba628c4450786 0x314457e4c5392ae) (w 0x3156283878706ea 0x19cc05480a51895 0x1dc421e83c30872 0x31340218c5506fe)) (q (w 0x312e283877d0f0e 0x10d42d585c51891 0x2bf428383790ee2 0x312c2838787189e) (w 0x313621e838e9893 0x313451980391891 0x31262838c4b0ad6 0x8ac5ea8241011d)))))) (q (q (q (q (q (w 0x181c3c14c4d8462 0xfb420484070f16 0x2f4e047870d17a6 0x31563bb85e90f21) (w 0x141c625856b03fe 0x315e2228afc9897 0x19ca37fc4950dfd 0x31241ba8c4b18ae)) (q (w 0x27c2624c5070f0e 0x31241b98c510c02 0x2ccc2a88c2e9897 0xdfc3648af10086) (w 0x1e1c3be8c4f1896 0x170c2e0843d0a0e 0x24ac6224c2f9892 0x141c3be8c2f0b62))) (q (q (w 0x2b43394c2f8f22 0x30bc625c5ab0b5a 0x7dc54a4c2f8a0e 0x3112627c507185e) (w 0x30dc2be8043158a 0x141c3be8c4f0c02 0x2b166248c2f0f22 0x76c5e989571899)) (q (w 0x300c4ef877303ae 0x7a410c81fd0062 0x15aa018c1ab0efe 0x141c56285b118a2) (w 0x10f41c0803097a7 0x14b401e8b331416 0x2f4c0fb8c030aa2 0x2b142d685c3185e)))) (q (q (q (w 0x312430085071892 0x15d42a5837e8063 0x15641b989f0887b 0x1dc42e18ac5887a) (w 0x70c60182790b5a 0xf40fe81f71666 0x14cc0ee87870efa 0x7de01888d70a0e)) (q (w 0x2b122e1c5c31895 0x300c2e18c4b0b8a 0x1e1c3be82190abe 0x235c283853303ba) (w 0xc522afc1f70062 0x157c59982010996 0x1e1c2e28afd055e 0x68c2e18c4b054a))) (q (q (w 0x24820fbc50703ee 0x1e440fb82270bd2 0x7dc6188c0283ef 0x235c283853303ba) (w 0xa0c0e141f78062 0x7dc3c842a58ce6 0x704600828683ef 0x93c4f242af8346)) (q (w 0xf04047870d17aa 0x235c29a82a51416 0x15ac01885330356 0x141c0fb85650ada) (w 0x17242d682af0ee6 0x15641ba83ad0762 0xc446b853303ba 0x88c10e81a30f16))))) (q (q (q (q (w 0x7dc2b280430afa 0x17043ec42a58a0e 0xc446b854f06fe 0x1e1c28381f70086) (w 0x235c2c582a50efa 0x141c0fb85650062 0x300c13e8770854b 0x1e1c3be8be9087a)) (q (w 0xc446b853303ba 0xa9428381f70aca 0xdd42e087ce84fb 0x2bf42a7837e855f) (w 0x1df405685ab055e 0x10c01888d70f0e 0x9f4152850703ee 0x17240d1857c854b))) (q (q (w 0x16b43b8837f0a9e 0x1594021827d054a 0x141c01888d703ee 0xfda018c7870efa) (w 0x1cca0fbc41f00de 0x156213ec813092a 0x125439f42a5875a 0x124443d42af891e)) (q (w 0x1cf21d8c2af0e96 0x21bc21ec8650942 0x1244429455f8762 0x26744a3458b8e76) (w 0x170e055847e8b83 0x171623d83a70d4d 0x1dce3a4849110f1 0xa2a3ecc035046d)))) (q (q (q (w 0xa2e16482c3014a 0x1e323ecc7d90479 0x47c2e040318062 0x2196073892d0246) (w 0x2a3401c85930475 0x24861c28a808b27 0xc5418b81f91681 0x2b1626b84ce93cb)) (q (w 0x1b7427885f50b0d 0x13c25e9c9b10d66 0x195c3484c018bea 0xbc617c3b503da) (w 0x1afc311822d0bd2 0x161c2b785711802 0x195c0c981ec8adf 0xed434786910cce))) (q (q (w 0x2df4278802f09b6 0x188c4a5822d0bd2 0xe0c2b786e70dca 0x2f4c1f583ed06b6) (w 0x18c3f44193880a 0xc8619089508adf 0x1f52333c4ab13f9 0x118c5c946e586ca)) (q (w 0x254628a8af48fab 0x10f24fec0e71785 0xd8c54742af855e 0x2a3e0368c3c887b) (w 0x1b7a37dc1210df5 0xcf42c146df801e 0x2bd64e88afc8b07 0x14f257eca21168d)))))))) (q (q (q (q (q (q (q (w 0x6a436f453d8a1a 0x2d1e0048ba28dbf 0xe14203805707d9 0x2e4e0588a4296fb) (w 0x16b25d1c80b17ed 0x7da5e1c7710b92 0xe3c46b41f7877a 0x2fde1de8b5097a7)) (q (w 0x300643184070e49 0x30f638584070ebd 0x312600680110f41 0xb12625c3850a41) (w 0xe1461f4c4d8542 0x218c1c28896989f 0x30140f8819898a3 0x7c662482790506))) (q (q (w 0x1562624c03917f5 0x228a62bc52d16b2 0x142262cc8970a6e 0x2cec2a34c5b8b52) (w 0x2cee0c58bca8a8f 0x317638d840910a9 0x317e2b280430af9 0x4a630c00f174d)) (q (w 0x318e445800b001e 0x1842606cc0d0a65 0x7cc11b4c658782 0x13e1f1804e98cf) (w 0xb121f1c03300f5 0xa046034c6981be 0x22242da888e98d7 0x16d45f94c6d9116)))) (q (q (q (w 0x2c007801312ba 0x24340434c6d98da 0x2c0078190921b 0x9dc36f4c6f8a26) (w 0x31ce007818a98e3 0x217a22dc45b0b8d 0xfd263ac7210812 0xc52277c4ef06c2)) (q (w 0x2ffa605c1291816 0xdbc5b54c7783f6 0x186263cc36706c6 0x134263dc1050206) (w 0xce418b4c7d823a 0x99c11d4c7f98e2 0x31fe63f83189903 0x19ca641c0a30631))) (q (q (w 0xe9451f4c858066 0x28fe23f84851346 0x171a643c38508e1 0x317a644c28104ee) (w 0x282c4884c8b8666 0x317c10e8564991b 0x3246127870c991f 0x1352649c0a30ce5)) (q (w 0x3941624c958766 0x32660e082c2992f 0x31c264dc42d1589 0x327616282c9037e) (w 0x1e3264fc1bf1819 0x97455a4ca18bce 0x32960948bfa9947 0x262653c3850efd))))) (q (q (q (q (w 0xd841c94099870a 0xc21c9c3bd14be 0x7ec6514ca98bce 0x125406389ba9957) (w 0x305463749bb85b6 0xbd46374cad853e 0xf45194caf85d6 0x3c3964cb18072)) (q (w 0x632659c7430016 0x31bc5e14cb5801e 0x1fa2178c2f105da 0x152265bc85b036a) (w 0x15c42f4a6f94de 0x34c060873c9973 0x2c00787ae8e7b 0x1ddc06188049977))) (q (q (w 0x30c3f54cbd8e66 0x1d1239ec73d0e62 0x32ea3f5c1b50182 0x3c3434cbb90e6) (w 0x2fca65fc8810016 0x6d44a04bf3801e 0x8b44ab83ea9983 0x1fe40da889492af)) (q (w 0x291451f84ce9987 0xebc4524cc5887e 0xeac45243af874e 0xefc2e243a38746) (w 0x16bc29280a5031e 0x10f42318751114a 0x331451983af06fe 0x10fc2678a451442)))) (q (q (q (w 0x2a7c03188e88b8b 0x331e12583448ea3 0xe14664c06307dd 0x333606982b89997) (w 0xc62667cb4108fd 0x4ac0ff856b18b6 0x201c28d8c5b961e 0x2f62668c3c317ca)) (q (w 0x15845364a0d941a 0x4a420d84450632 0x31ac2ef8a9099a7 0xb9c5cb82f08bbf) (w 0x86c11b4cd5869a 0x9341a24cd7995a 0x1b6c2b085b099b3 0x336e094841b088a))) (q (q (w 0x179c43c87af1256 0x2f944038cd110fa 0x163c64747af9072 0x2f3c16248398aca) (w 0x2d045e74be58506 0x334606c818c979f 0x250266ec06310a9 0x18c0a34cdf80c6)) (q (w 0x21f42f3887899c3 0x92c02989cc99c7 0x28a4455882699cb 0xd941b88af49453) (w 0xa042d74ce786ce 0xb54509879499d3 0x33ae052847e9427 0x14c0a24ced815a)))))) (q (q (q (q (q (w 0x33c62f4880499df 0x1a12679c5e710d9 0xca43db4cf589b2 0x33de1428b988f6f) (w 0x1a2a67cccf310e1 0x317a26cc4db09b2 0x30ec3724cfb83d2 0x29b448a866b1786)) (q (w 0x30ee6358a910502 0x33d224ec49d1559 0x2f245d24aad89b6 0x7840f18bc98fb2) (w 0x250e4a181c118ae 0x1ef2570c11d15c1 0x28c1e84cf5877a 0x33fe095819099fb))) (q (q (w 0x27642c385f509e9 0x340633e894b0cf6 0x285a47bc1ff11ed 0x1a43414d03888a) (w 0x33c667888709a0b 0x15ca683c1290db5 0x7f411d457387a6 0x274e03389d29a13)) (q (w 0x260a685c7d91795 0x1d411d498380ce 0x28ea687c1fd1a1b 0x141c6064d11877a) (w 0x34561d98bec9a27 0x316a2acc55915e1 0x336c4a34d178786 0x20d667888351256)))) (q (q (q (w 0xf0c18c85a90ad5 0x20d40ff812b168a 0xefc372483599e2 0x21c441a8cf299b7) (w 0x3466085860e906b 0x1e9e28381bd0f4d 0x159a68dc0390259 0x159a68ec575076e)) (q (w 0x2f6268fc5750772 0x6ac15d4d2184aa 0x34960d5892e9a47 0x27d2693c0cf0c1d) (w 0xc2c0a149f58b66 0xc0c5294d299172 0x2382181c1430c76 0xe5c2a448e1880a))) (q (q (w 0x34621cbc51f0a46 0x277c58a45498212 0x3260648d2694a7 0x1e021cbc189072d) (w 0x24741164d198e7a 0x282c01c8b509a4f 0x7cc2b34d2b8ad6 0x85410e85669a5b)) (q (w 0x109621284269a5f 0x2e62213c1c11791 0xdc6974b998506 0x34c616b83429793) (w 0x234a13ac66504e9 0x17ec2eb46658be2 0x128a2fdc6ef0686 0x2512699c3370672))))) (q (q (q (q (w 0x241c6664d3580a2 0x34de08e8c7e920f 0x13d4247840710c1 0x85c19d4d3989e6) (w 0x43269dc3150632 0x16f2086c0070c62 0x1bac1e785ff0bce 0xb3c14e861b0d0a)) (q (w 0xc622dec24305a6 0x179c3b446318256 0x51c48e82308dd7 0x34f62f3889e923b) (w 0x11c269fc8bb0289 0x5a6a0c35906ba 0x8f400b4d4383f6 0x90402881ab0452))) (q (q (w 0x61c04d82748453 0x3516488801684eb 0x2bb645c848715d9 0x2b7a6a3cbfb002d) (w 0x286a6a4c0d31536 0x14c4a24d4b80ea 0x353e2bc85669a9b 0x1d7a6a8c1910ad5)) (q (w 0xe145014d53865e 0x191e34286469aab 0x4326abcc17002d 0xc626acc05b00c2) (w 0x356e0fd8317165a 0xe0c24684031501 0x3576095895c8707 0x35326a7c1f51a9d)))) (q (q (q (w 0x9bc6914d4d8496 0x1c8a691c319046e 0x34e669c84f3091e 0x30f63b58c3d0621) (w 0x13744518c010621 0x1c7a61ecd39187a 0x34e66098719080a 0x357e4ae85e70d11)) (q (w 0x2cb26b0c5510a61 0x179c3c84d638442 0x32226b3c78d1acb 0x34f44514d6988c6) (w 0x35b612c823a9ad7 0x1dd26b7c0c71425 0x2bcc398456f8ade 0x28ac39a4af393da))) (q (q (w 0x31c39449ed93da 0x2fa2515c4650e7a 0x179c3a64be983ea 0x35ce2f387489ae3) (w 0x1d326bac0c319c1 0x6ec11e4d779ae6 0x179c3d64d7984be 0x6a40058cb49af7)) (q (w 0x9a413586de996b 0x35fe4e888889afb 0x27ea5f9c88917e5 0x1c426c0c24b00ae) (w 0x2b3a6c1c72305ae 0xf0c2b34acf849a 0x2b3c52b8a9e9b0b 0x1d9c197889c94af))))))) (q (q (q (q (q (q (w 0x2a7c4a6891a9b0f 0x362e2f3887c9b13 0x2f5a6c6c5e9100d 0x2cfa629c1b518a6) (w 0xa426c7c48f05ae 0x26c45be409d813a 0xac32a81ec9b23 0xa2e0df828a8cab)) (q (w 0x1446288850d0ba5 0x6ac6c9c2cd0591 0x14aa6cac22f068e 0x3332295c36706c2) (w 0x36661a38d9792d6 0x2d7a332c5f90cc9 0x246c6c34d9b87fa 0x13743b44d9d8686))) (q (q (w 0xba413c8c689b3f 0x2ae64a58ab89b43 0x159a4f7c9ef0575 0x8926d1c9dd0afa) (w 0x12602481f50aee 0x2664d889790131 0x1762112c1b51895 0x300a625c2d7091e)) (q (w 0x21826d2c339066e 0x318a6d3c7e905ae 0x1ef2251c4a305ae 0x36a61b3800d06c6) (w 0xaea2a9c55306fd 0x1ff26d5c31304de 0x85465a4dad8bd2 0x36be0838144842b)))) (q (q (q (w 0x31a2648cc910f15 0x1dda151c0df0546 0x200a6d8c80300c6 0x17a43d64db397a2) (w 0x17a44504db59746 0x179c4084db78bd6 0x105a6dccdb7102a 0x1e4220bc1e90ada)) (q (w 0x41c3854ca99952 0x2f8e5f1824f0e26 0x36ee1b183c30169 0x3aa6dec0ef01fd) (w 0x10144774dbf814a 0xe144484dc19aea 0x1cec25088609b87 0x371e25088129b8b))) (q (q (w 0x372656c82191665 0x372e3a684a11145 0x1e426e3cdc70e65 0x51a6e6c74d1aea) (w 0x373e061816f17aa 0x1cca6e8c5e91005 0x37342f487771aea 0x29aa6e9c6bf0c82)) (q (w 0x2a1a5f0c73b17c2 0x13743b54dd58186 0x37662f487569baf 0x376e3af84dd10c5) (w 0x1d9a6eec5e90e25 0x1d226efc89d09ba 0x21c26f0c7330bd6 0x228a6f1c74d0922))))) (q (q (q (q (w 0x30c448c4dd79bae 0x2fca618c5e70f1a 0x37344314de58bce 0x10144614dcd90e2) (w 0x13b427984f51b8a 0x37166d6882c9187 0x37626f3c0eb0589 0x37442038ddd02de)) (q (w 0x2f826e8c4dd09ee 0x374c078877f1b9e 0x2f8635f864101e2 0x256c2684dcf9ba2) (w 0x373c26b85e9077a 0x24d26e7c4dd1bb2 0x1acc4bc86bf0c82 0x2f84279493589ee))) (q (q (w 0x2c5c2374be19b9e 0x14427986b312f2 0x1afc32080c3028e 0x31145f08dcf09e6) (w 0x3704304889c962f 0xcc4ae4be190c6 0xef40798a3b09a2 0x2d4249ac93507fa)) (q (w 0x51c1de810100a2 0x13cc35f864114d6 0x30c5f0893509ae 0x2c5c44788510f22) (w 0x2f5469c88ea926b 0x217c6e08898962f 0x2e4c5e74c458922 0x379c00481291a06)))) (q (q (q (w 0x24d25c9c281058a 0x370440749358922 0x282c6324bcf9006 0x373e2838c3a9b83) (w 0x2e4a6e8c333172d 0x1814673828119aa 0x2e4e0788465126a 0x2f72622c5e71889)) (q (w 0x18246224bdd80c6 0x379a622c49117c2 0x31c464e8331118e 0x33fa6e9c51318de) (w 0x374c1998b6f1816 0x63c1894dd3877a 0x31bc5b781f50256 0x374c173834d1816))) (q (q (w 0xef40268c790a12 0x11940788c450c12 0x2f3a1a6cb93126a 0x12445f086090bd2) (w 0x2e4e6df82c2926b 0x26325e7c1bf0592 0xbb416280eb0a7e 0x13542d4893a931b)) (q (w 0xff452f4be189a2 0x40454488fd0702 0xef45e7898d17c2 0x30c248846501e2) (w 0x89c49a860905da 0xa2c28448fd869a 0x1824026428b833e 0x23f41458465188a)))))) (q (q (q (q (q (w 0x3aa145c34d05da 0x3c4140891519a6 0xa2c1a682ed08ca 0x6fc5c98c9c91fb) (w 0x6840ce804d0a12 0xbb423280f10c12 0xa2c1a688fd188a 0x24c41608b84809b)) (q (w 0x27442838c571662 0x239c461428b887e 0x133408084d70286 0x2d02461cbe1069b) (w 0x2dd405d88c30786 0x1352461c28b15aa 0x10fc461434d869a 0x182441a860519ce))) (q (q (w 0xd4c02680f1044e 0x23f60268cf09187 0xb245a08cb118bd 0x6740df850715d2) (w 0x36ec1a6493185da 0x24c45ba80bb01ca 0x23f421f860519ce 0x230e07888c30c12)) (q (w 0x2d0405d8d9b1519 0x4040e28ad50592 0x24c64d5893291fb 0xafc0cc85051519) (w 0x31bc49885af0506 0x24ec67388fd05ce 0x28cc302828b09ae 0x274430483bd11fe)))) (q (q (q (w 0x26ac2e4428b887e 0x23f64ef85668b93 0x2f940c88cb1151a 0x23fc519893b0b92) (w 0x181449ac43f077a 0xa2c0cf819d05da 0x89c461860919e2 0x17a442848c3809a)) (q (w 0xb9c178498d9002 0x26ae1a8899285e3 0x181461d8c970322 0xa046e882f1106a) (w 0x2ba6072819085e3 0x230e02682f11185 0x1c825c9cde50f59 0x228a5e7c85f080e))) (q (q (w 0x31164098c3b8bd2 0x33c644e85e71131 0x13cc27b84051bb5 0x18c5e88db09b37) (w 0x2f6a6e8c22f1b7f 0x179c4314bdb80c6 0x25826ecc85f1ba7 0x12fc152869319b6)) (q (w 0x146c1c68bb509a6 0xef45bd42a598ae 0x134e4618db8897f 0x23aa5bdc16f1bb5) (w 0x214c475c063080a 0x30e40cd4cdb90d6 0x275613b89d50662 0x31bc61cc12b16dd))))) (q (q (q (q (w 0x7fc6454de595d2 0x315c160818b1326 0x39463c89d51bca 0x2dbc6378bba9917) (w 0x379e0ff812b1bcb 0x9fc0c58c391725 0x268c16282c904ee 0x5140808b6e9873)) (q (w 0x101427b86bf0c82 0x2e4c6ec806319e2 0x20d46458c3905ce 0x230c26986090c0a) (w 0xcc6f24c39809a 0x27541e081ff146e 0xa94072836715d2 0x235452f42a5906a))) (q (q (w 0xe34545848308ae 0x181461c82a5106a 0x134c02680f109da 0x28140cc42a58c12) (w 0x2e4c63c8b6f03ea 0x115a46ac27708af 0x39446a8ad505ce 0x134c02680bb19b6)) (q (w 0x182415288c30a12 0x7141644457844e 0x2daa502c227038b 0x33c45ed83b31a9e) (w 0x28141738dd91726 0x230c28484d308ae 0x2e4a22bc609054a 0x9fc46a4a0584ee)))) (q (q (q (w 0x2ec246ac50915aa 0x23541738b9303ea 0x1824152850908ae 0xa9626988c3044e) (w 0x19040a380631bb1 0x5bc6788d9b0d7e 0x23f44b04457962e 0x2d422b83c103fe)) (q (w 0x32744e580bb01ca 0xbb40d0819d037e 0x9fc68b85c091ab 0xbb422b80bb058a) (w 0x1824026883511aa 0x115e46184d3054a 0x31e462f81ff0169 0x23f6284819d01ca))) (q (q (w 0x9fc2e083bf18b5 0x235422b88fd058a 0xa941768609106a 0x13626988c3009a) (w 0x3062152c5e710e1 0x120a22bc6b3080e 0x34f46e544d3871a 0x128446180f10c0a)) (q (w 0x7fc2b5404d809a 0x2c0d48c729187 0x23f60268c5491ab 0xc4c16280a30f95) (w 0x1df41408351062a 0x1e4447e8ca10f97 0xccc6184ae9809a 0x2ba417382ed1806)))))))))) (q (q (q (q (w 0x13647e804d0f22 0x23f639985e90e99 0x11dc4df4ae9809a 0xdcc6d0855888ef) (w 0x277c2be800b162a 0x156628b850719ce 0x30dc2ac83c31b91 0x18242838c570316)) (q (w 0x327a2acc90b19ce 0x6742838c3714a6 0x294c06f82c894a7 0x339c59d8559037e) (w 0x2ba430486051216 0x5d457445599b72 0x6ac5f18dd094a7 0x188c32082c9028a))) (q (q (w 0x13dc58b86bf0176 0x71606f81c4962b 0x2c5258bc16b15d1 0x319258acbd51a72) (w 0x2f840968bdb8066 0x242c56a83bd0516 0x18241138b17162a 0x1342145c55915d2)) (q (w 0x231401985671752 0x2d41e089350c22 0x242c145819f033a 0x15643048ae9162a) (w 0x2c5c3028ce7044e 0x18462478c448517 0x123c0e2c1c51069 0x76c1514935988a)))) (q (q (q (w 0x37c23f82c9086a 0xa8c30888348547 0x2c5c1458487126a 0x15643028ae9044e) (w 0xa2e62a8a531b72 0x13414582ef11f9 0xa8e12786e08517 0x156602686050e95)) (q (w 0x275c33586a50315 0x34f4302884d05de 0xa2c2ac86051146 0xc5408a872c8ab3) (w 0xcd46b982811326 0x373c14541158516 0x1d346b985590b96 0x13408a4611809a))) (q (q (w 0xec4363851e822b 0x67c5e182f10a06 0xa04335840d0356 0x1c9c26e8d7309da) (w 0x18243a38537022a 0xa2c11386110e8a 0x1343a685590b96 0xccc5cb8d72822b)) (w 0x45417382ed1966 0x456026874d0516 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(5,1026919682631073931),(7,1026919682631073939),(9,136349240868984),(11,1425454),(14,12215115830),(15,4464548965583463874585),(16,70124486732194071539032209),(17,534850550051423518200377278608),(20,909829940677263514),(24,127004197142558),(32,16616688715103144019930474951534026758),(33,15168282794),(36,72844717449823021520101521),(38,7121267458051624263705),(39,1067447680156934282),(76,68623707732133345900019043124610875426),(78,4316911943906366947368),(88,136355885326525),(89,1445681871819456526),(90,106663970488458),(100,117570471175457090184601610),(106,87421443268750),(118,963870386017198219),(121,13960339598),(134,163425615864559321056148537350),(138,7121267458055315660847),(155,25942769225122153660684405521167855167062856146970),(196,23757471843),(197,106663836270730),(198,106664104706186),(199,106664641577098),(200,15234908298),(201,2535581004225035443403865492676622),(202,14905419600110310195234),(203,1094477526070542490),(204,106664238923914),(205,106664775794826),(212,107214464712872),(220,10847144912192706764806),(225,1040455772025569454),(226,69520023853914703256559702),(227,126456052383911),(228,1094493471136932041),(243,120960373448843),(246,1342104577746755594),(248,601696894284350887331099902016),(251,123708951093393),(256,837765199746654346),(263,1441220608355999797),(265,18112759891526742782501742838389424141),(266,1026919682966642856),(274,108202698242195238399959087),(276,3288653839),(305,8929021365024385925136),(313,117269494144196338226946082),(314,282270278373146871828672757766),(318,9150422813659485626426),(323,837769598330101906),(324,1089971177462849682),(325,7121280982598495772719),(328,4316799350066922192914),(331,931043344219167655751412547668),(334,122105197422654854925770786),(335,102816753819818),(337,4169432588351825109009),(338,14362239062),(343,1008923974476701785),(350,58639839069356077190865069),(385,18438295717155610424459286),(392,1585333595798167632),(400,29319845686888028321480733),(401,115462278439071),(402,7084252354570109820987),(420,175934544551984),(422,5030631856400677745807964028264470),(437,133605428011155),(449,436896997912944662),(455,117661570236615),(456,126457663258823),(457,1035945575999725768),(459,7302553929377092452842147573727270),(465,133605092892873),(471,133606300901577),(474,181424519471114),(484,13245271208861257801798),(488,102816284008602),(492,16107651184),(497,927828395059970191),(505,7933032281490435760271),(518,73450729886136926427529384),(520,8412728724089973891266),(522,1040450275608486035),(523,71635164107590728847581198),(524,1085481323207401670),(525,133604220297363),(529,13097638680886774136866),(530,8892357580805304238225),(531,8523269561548874842287),(533,1080987070167130256),(536,1522279351851835410),(539,995413729444282515),(542,1026942225639629000),(547,1089992620221554834),(553,851283146058317978),(555,13023838208638473871374),(557,134706416476340),(571,119310837670039),(581,122408203798455938494070850),(589,102816485294234),(590,1585333595798102089),(593,74960116241692341310070841),(601,8412692696941886718105),(603,9187505488733100589209),(607,1080988169275916462),(609,614085967264501865862003212471),(617,1040450275608486038),(620,123315045737123898500644930),(623,307039356319737415769300418588),(625,837771247530205330),(631,8486479672687237652682),(637,1013428127752470678),(639,1441187618846277661),(642,8412710711340798976150),(644,16242229475),(645,9799024707),(648,206716307021912),(661,15571148995),(670,2454431560583041301546289728946210),(671,1035943925054292115),(672,133605831155925),(673,103366643802266),(674,13282160193960348811304),(675,2434149150677748454006948261855266),(676,117570471193471488694116358),(681,75264229480686291741327529),(682,1080992019110232232),(683,1117020816129196200),(684,7121267458053168177199),(687,1117015867252736089),(695,7600878300365559554063),(697,307042076661126502511570075692),(701,8892375592454766067885),(702,131957301805228),(705,67707852753721205614714937),(709,7896134288640320413774),(713,8892262984868540039307),(723,4464634540575601393744),(732,8744783628215627874498),(734,19083155613149738475282599925326104287671187353715767102529570),(735,6774522901905032740218755923238930),(736,824241204979908694),(737,972895727415115923),(738,1094502817858248858),(739,134706416484532),(740,136355885211828),(750,16443449524),(751,1094498966815842487),(752,75264598357019869989716118),(758,224308694499386),(765,1020159311048953521966351392824),(775,14351864145614343323654),(777,14315123789751604543522),(778,2312442300355490579888528234397714),(779,14942159955973048975366),(780,15089733908562725388294),(781,15089887040847405711394),(782,3449143),(783,3023169),(784,235851754471504),(785,3547439),(786,170978420686904),(787,3481873),(788,3514641),(789,3547409),(790,3449113),(791,3547417),(792,102816283967627),(793,3416349),(794,3547421),(795,1292595222442278960),(799,3514655),(800,3547423),(801,14499591230488700059682),(802,14647165183078376472610),(803,307043587818360484003345612858),(804,963869287847886934),(805,3187043),(806,11409399883),(807,3186983),(808,3186987),(810,163425616233561760373644869638),(811,3350827),(812,1445681871819456550),(813,2548015),(814,3481903),(816,34155991687194967395319822),(817,14315123807345938333762),(818,4612231005115496538168),(819,8412728729038313152706),(820,1008927826727501980),(821,1094477526137757862),(824,3547447),(825,86871217618974),(831,4169432579004432842800),(832,2908499),(833,114363101986955),(834,14942313105852063088706),(835,126453636218982),(836,133050705985650),(837,15052993570294320398402),(838,14564368591),(841,1040450275608510671),(843,2941263),(844,123709354033359),(846,3187027),(847,931039717331005828323848421448),(848,131951194357872),(850,133603213631627),(851,69521204589670402503540930),(853,3514711),(855,16175087821),(856,85771705991196),(858,114363102503110),(861,309521583996816496009782427728),(862,100949475365906288218857546),(864,1544791853705740358),(868,1026937276897755330),(869,4464634531777360658457),(877,1094477525197996179),(879,1026919683100868776),(881,13577348635934461657136),(882,116009685147786),(885,133051376967708),(886,27112915043),(888,15532703509395867631641),(889,1441187618846343197),(890,1288072926217846801),(892,1585335794821365789),(893,123708615418003),(894,4169450593402942357552),(895,4464634531228745654297),(897,3416445),(898,1950089428668399638),(899,1504311682318065678),(903,1094493471136735379),(918,83572682735640),(926,963870386016215063),(936,34155733486838173420216342),(937,2066283061724846432270),(952,133605831123122),(953,8929233021562488823895),(969,8892357580805304344770),(970,11806425149669825175577),(972,100065357152310),(974,102264380407866),(976,105562915291200),(978,2914918868503522131982),(979,1121529913381609641),(981,113259496685646),(982,98967590600828),(983,15033229408),(984,7822338331541016559754),(985,1012721393541574235948121702410),(987,123617277192009961460531234),(989,1026942224498704541),(990,1017924578943811722),(992,3579064711052628901902),(994,1085485721589465289),(997,73449364827075471920578590),(998,1117024664621359281),(999,74962367014717751138255046),(1001,1094493471136465043),(1002,134706416558269),(1003,8486466158589753532610),(1004,96768768655499),(1006,247605539200120032794440384522),(1013,69518842685763405895426071),(1050,1753174),(1052,15168053418),(1056,2951834876848101343246),(1058,1094475876803010707),(1074,7932942225441410891862),(1075,120960171851915),(1106,133605160050886),(1107,8264925050529462878257),(1108,1639378441399271468),(1109,864786795631353905),(1110,12322934001327489499206),(1111,1026942225639678146),(1112,113813011112078),(1113,3579064711051689263152),(1114,11142049619144025038865),(1115,3383655),(1116,3383583),(1117,2629919),(1118,176473696845846),(1119,9150621011627119288416),(1120,3088695),(1121,124258371461259),(1122,783720354011021455),(1123,846779546229465235),(1124,3547457),(1125,133606166700245),(1126,2941215),(1127,157784281120816),(1128,3449209),(1129,4464634531777360658488),(1130,1026919682631073959),(1131,133606233923782),(1132,3383599),(1133,3088671),(1134,188572754477144),(1135,4464634536726975152184),(1136,36574175471427284128694297),(1137,4464634536726706651192),(1138,13872496542763753201752),(1139,2892063),(1140,194065882857486),(1141,34155733468823774910734358),(1142,133056142303399),(1143,157786428866640),(1144,36573843430029008950460454),(1145,36574286196931022469922886),(1146,8855148803293056737310),(1147,12617998475),(1148,102266796220470),(1149,3481959),(1150,12483493912),(1151,14765670607),(1152,74962256293719262832951494),(1153,133605428486346),(1154,8523422700980246069390),(1155,10588822942266880737311),(1156,8412670175645416308881),(1157,1094475876802961555),(1158,13614057440757258764296),(1159,307042076661049923723839471650),(1160,102816082608270),(1161,11142297321521979711530),(1162,1094477526137757846),(1163,113812541137055),(1164,1094478076094898346),(1165,1441214007528063023),(1166,1734183115005848895502),(1167,134156727894231),(1168,31133418919791602235465750),(1169,101167352135703),(1170,108205613165563492789141574),(1171,1585329197751664657),(1172,120960373219475),(1173,1094481374629748874),(1174,968374535870169230),(1175,11437526296992653131814),(1176,136355885211833),(1177,136355885252793),(1179,166578092195854),(1180,1288059732078305294),(1181,131956563747018),(1182,111610899841052),(1183,1445681871819423758),(1184,1771099121151404851214),(1185,74962256293718161173700783),(1186,2398346971950243561486),(1187,117657543196758),(1188,1085463729074946190),(1189,3514721),(1190,2892097),(1191,176478126571600),(1192,1080992019110232231),(1193,3481935),(1194,3514703),(1195,24181431311148993462222862),(1196,157786428899408),(1197,10537361466),(1198,9799024764),(1199,8412728729037776216258),(1200,1040449725382910154),(1201,194068164870192),(1202,878304192523108507),(1203,1802435),(1204,3383607),(1205,2629943),(1206,2398324453952576495638),(1207,2810167),(1208,1292563883072208918),(1209,3449175),(1210,2810143),(1211,3247018808625449877526),(1212,3383639),(1213,3088727),(1214,1035928531555958934),(1215,1292563332980850710),(1216,2810191),(1217,792729753295659147),(1218,1040432131183337622),(1219,9150593984536427307062),(1220,2892119),(1221,29319845718421472788291606),(1222,1597626),(1223,133606032556210),(1224,16309330098),(1225,103366643826827),(1226,1589797059895279630),(1227,102815008735374),(1228,118761685434515),(1229,7084265876919165763648),(1230,968374535266123914),(1231,102816149790886),(1232,842269348257251467),(1233,14430003350),(1234,129755929600175),(1235,3579082725451138383886),(1236,932341340804694166),(1237,106115422896267),(1238,133606502359210),(1239,2398346971951317434382),(1240,3383631),(1241,3579064711052628934670),(1242,2744607),(1243,7674777888649368551568),(1244,2941271),(1245,4464580488031405129753),(1246,3247018808625449869326),(1247,119311374598343),(1248,120960373612683),(1249,1040432130981970062),(1250,85766269542459),(1251,842269348726947979),(1252,932356186829086859),(1253,15503745190),(1254,2398328957551734079502),(1255,1035927981598785678),(1256,16309330130),(1257,842269899086766219),(1258,7158205998144008134802),(1259,842274297670213779),(1260,3481969),(1261,12214755382),(1262,13557538989),(1263,131957301846188),(1264,1441187618644942865),(1265,13557252179),(1266,7158183480145334190231),(1267,995401083450196140),(1268,564565645425489045818807885974),(1269,102816753819802),(1270,1116998270905163831),(1271,16624574905800796888285198),(1272,1094506666350182602),(1273,2028404384168011861222355525255174),(1274,1693488165703065656),(1275,13872496542762679066649),(1276,1612380482732572742),(1277,2398346971951317467150),(1278,824246153117778006),(1279,120960373448863),(1280,1117015867454570701),(1281,13208332681418425950255),(1282,8929066405423069102248),(1283,15167873163),(1284,13893157006),(1285,15167774859),(1286,34155991682700714220847121),(1287,7084261359569871495198),(1288,118211057508499),(1289,34154552728568326877552662),(1290,2398346976349900914710),(1291,120960373448851),(1292,103915594293390),(1293,96218677321870),(1294,133605428469962),(1295,102816283967647),(1296,1597594),(1297,12507342888122402275394),(1298,131956563632332),(1299,14094557338),(1300,8855301942176215605295),(1301,6715326495140123959319),(1302,4612122915974116933661),(1303,972895730905194646),(1304,1013428127551529110),(1305,133605092835482),(1306,3449191),(1307,1040449725315760270),(1308,15101173914),(1309,14765605011),(1310,15101214925),(1311,8412710711340798935190),(1312,936862535503962271),(1313,1094478076094660755),(1314,14094540954),(1315,8855301946026721869968),(1316,8412728726839155589314),(1317,8523422700980447428758),(1318,1026944424931295426),(1319,13872496542762007986201),(1320,14094123147),(1322,3579082729848245289008),(1323,34156139337732942140547119),(1324,133605160050838),(1325,118761685827607),(1326,133605831123098),(1327,13960339654),(1328,12618009843415447429145),(1329,1585320401323089945),(1330,118211594494102),(1331,3247018815222519644182),(1332,8153897778124068962326),(1333,1288077324264357913),(1334,1094498968359362743),(1335,2434166482744992868098160277864488),(1336,127007620407462),(1337,134156727935186),(1338,2066283061724846407694),(1339,1441220604597829661),(1340,103366643826847),(1341,1022428728394137754),(1342,1022432576684834975),(1343,6774572421017909044438524787998786),(1344,3579064714900986707990),(1345,134702725243050),(1346,3579064711049407315982),(1347,1288061931101593622),(1348,3579060201952221806617),(1349,1040449725517127830),(1350,114363102093451),(1351,932325396946477086),(1352,1099011914909311159),(1353,1085478572616138894),(1354,15167996043),(1355,1589814654229102662),(1356,3579064711052628934726),(1357,1292563883072307222),(1358,2066283061724846440470),(1359,1585329197751697487),(1360,129755929501835),(1361,3247018815222519611406),(1362,13577312604388730871887),(1363,118211593429015),(1364,1094477526070411403),(1365,1085494518957400233),(1366,122408351372412926619615298),(1367,103366643654795),(1368,1585335794821431325),(1369,846779546028163211),(1370,1040428282691272873),(1371,194065882890254),(1372,235860076011608),(1373,2271889873848535090615370251567138),(1374,74962440756647601322213550),(1375,1288077325875011598),(1376,1012721393541574235948121825294),(1377,226505905635408),(1378,14094123101),(1379,103366643761299),(1380,1589832798117167152),(1381,11437373169657520209951),(1382,4612122915974116999197),(1383,111225344855148633803726895),(1384,4169401058206027432006),(1385,7674777879852000403510),(1386,8486331036855090659496),(1387,126455985324199),(1388,133606166577322),(1389,15906521293),(1390,1585329197751697425),(1391,1288077325875011610),(1392,120960172122269),(1393,13208413754460270772294),(1394,824256049930616982),(1395,3579082729849721864214),(1397,1121523315976364201),(1398,157794482004060),(1399,101167352135719),(1400,70126220951341723301773506),(1401,1116992773347090489),(1402,1117026313418997970),(1403,120959836577951),(1404,1121529911972389045),(1405,14765670605),(1406,1026935627563204762),(1407,7969961822627082592394),(1408,571996609764109550677930729494),(1409,8412625134700467560602),(1410,3579082725451138416654),(1411,7489814993672769626129),(1412,127243907144476693860114454),(1413,2951834874649078087697),(1414,15237519564973598654534),(1415,115462278439051),(1416,936862535503929483),(1417,193528878342224),(1420,1040445877025063113),(1421,1950152650117210126),(1422,118208171499662),(1423,102816283836555),(1424,7626953570371634206016490371997718),(1425,132506319446221),(1426,14765604891),(1427,14764630091),(1428,176478126538832),(1429,1589819052812550214),(1430,864795044317855900),(1431,1094507216106086601),(1432,9150679562278284198098),(1433,133606502359242),(1434,103375628089503363965288518),(1435,864795044317896860),(1436,1585329197751664719),(1437,873799495061749898),(1438,6899906535768877908119),(1439,3579082729848245289016),(1440,106664641618058),(1441,1094492920508293259),(1442,14094393483),(1443,8929066404873044705419),(1444,14765482123),(1445,1504313881341321230),(1446,73146911988722182323912850),(1447,1441220608087564344),(1448,8412647653798116016270),(1449,124258371199115),(1450,15168405643),(1451,14765252747),(1452,127008761258150),(1453,8929066404872709161106),(1454,1089992070465749194),(1455,3579082725447916797974),(1456,8966135548799832473746),(1457,127558852821063),(1458,36574175471427284195794969),(1459,133605092442251),(1460,12618036865563303231567),(1461,1080988169074720955),(1462,8560329705972183711912),(1463,106115422855322),(1464,827009236169709322316370542671),(1465,13577366650333038239821),(1466,1035946125889749142),(1467,9187505488733838868674),(1468,837765199746654363),(1469,7600927832817521107022),(1470,100949106403997718168330257),(1471,1035946125620854931),(1472,224305472954378),(1473,1441220604597854264),(1474,133605831139506),(1475,1441220604597854256),(1476,67707778863162673264296087),(1477,8929070911221921120426),(1478,133605831139509),(1479,23878683266346477934526481),(1480,842273746773524627),(1481,133052987965608),(1482,16616688737389691836617105506075492358),(1484,133605830877331),(1485,1288059732078313497),(1486,8966135551548611543186),(1487,1094478076094898330),(1488,103366643761311),(1489,837768498281513018),(1490,1040432681274695830),(1491,873794544776364170),(1492,131957301944492),(1493,7932816107608877383704),(1494,1040455773166624934),(1495,69823878766432928203858114),(1496,15168299178),(1497,11031603344631304355874),(1498,125908511481958),(1499,1445686270402904102),(1500,8744666513181148037259),(1501,1080988167933608090),(1502,1040450275608436886),(1503,6973162020229423120398),(1504,116009148244110),(1505,1117026313418735794),(1506,73147908202978552159813771),(1507,106115422896282),(1508,97318390063243),(1509,873799495061913738),(1510,8486511180284925698087),(1511,8929151952371149709393),(1512,13825065019),(1513,8966162581944348033224),(1514,927828394320977935),(1515,12322888959833724805134),(1516,13577312602188029493265),(1517,1035945575932190859),(1518,31133086873890275574669337),(1519,12617969311018801094687),(1520,1094506664403820698),(1522,1099011912090706067),(1523,15033909344),(1524,132506319282349),(1525,3209985700644520189966),(1526,12322934001327489499150),(1527,131956563591322),(1528,7600923336362504347663),(1529,1089970077414260850),(1530,564559297937638673671957897362),(1531,1026934527514329230),(1532,8412526042313250930856),(1533,7158129430352400441490),(1534,846779545692659851),(1535,7158183480145401471146),(1536,927820696397815889),(1537,810742502202261534),(1538,864790096045736000),(1539,1117026313418776754),(1540,7084337941660231131200),(1541,111063292403859),(1542,1040455773099507878),(1543,8486466149785069477952),(1544,133606233923750),(1545,1080977166776803345),(1546,101716571013289),(1547,842269349196808334),(1549,8966153565948462940307),(1550,968374535870103690),(1551,846779545692659855),(1552,8412728726839155507354),(1553,62266099893248066636087434),(1554,510089935692546074918104727690),(1555,7600878270131204579382),(1556,8486321976872633163830),(1557,124258371461295),(1558,65289927304997658451706002),(1559,2804242901064694980618),(1561,132506319184045),(1562,14765236363),(1563,15839543435),(1565,16643981371),(1566,106394622638975222121504855),(1567,26599578134329822517215302),(1568,7490215850328657715346),(1569,120960373448861),(1570,16644522104),(1571,133606166700233),(1572,7158129430351393734795),(1573,113643491624268673533354039),(1574,851281496925184150),(1575,31133086873891927057096778),(1576,1035941172315086919),(1577,255041945181199821217651351566),(1578,12483543070),(1579,9150666051479267508390),(1580,1117019159747502185),(1582,8265069165717538734161),(1583,131956563345578),(1584,564559297458000805908477755530),(1585,1116991675178483832),(1586,1035945575932084363),(1587,96768768712870),(1588,968375087236792473),(1589,9150679559526753444023),(1590,9150675030637351862389),(1591,124806650757288),(1592,8412557571359201657000),(1594,8929151952371149840465),(1595,873801694353686703),(1596,16107724987),(1597,123615100178952994481725446),(1598,120959836577949),(1599,68915671624569631903293594),(1600,1085463728873414798),(1601,842270998262898835),(1602,711653963074756638),(1603,12618036865013211848726),(1604,1103498469489172659),(1606,1017916331868340363),(1607,131956563386538),(1608,8855148803289835233310),(1609,711653963410259998),(1610,14094123083),(1611,968375087236792467),(1612,1040432681274720431),(1613,10335526995),(1614,69823878640316744065187990),(1617,1040437628540108969),(1618,7158178970498392998043),(1619,7600770183740147687454),(1620,15503441950),(1621,1040437629345456297),(1622,8375664084311025746090),(1623,1121521114201645228),(1624,133605092581515),(1626,1026919682631098536),(1627,8486430115490425069607),(1628,8929151935873978343439),(1629,1008905284121591904),(1630,7896044219949998620695),(1631,1035926881885814886),(1632,31131869213123432016953358),(1633,9150620988537844391975),(1634,1094500068206264470),(1635,1441187618913378321),(1636,12322780866295170981919),(1637,100949106358957323512569887),(1638,11437373169657520111647),(1639,7969961829224152457354),(1640,7932973744041330139274),(1641,1094477526070608019),(1642,8965986917367678427314),(1643,68613513974664914764382374),(1644,1441214007528095791),(1646,8265069139324829949967),(1647,2914801762269296582678),(1648,1288072927291629590),(1649,16242180192),(1650,2398328957001978265617),(1651,16644989123),(1652,1099011913835569335),(1653,972895731106341011),(1654,118761685672083),(1655,1288055334031802385),(1657,133055269281878),(1658,1017927327722881162),(1659,133605830910099),(1660,16242098262),(1661,131956563345451),(1662,842270998598443155),(1663,124807120380050),(1664,11843372707403870634032),(1665,133605428256915),(1666,114363102011531),(1667,133603213525139),(1668,96768768458891),(1669,7158165463547868733606),(1670,932341891634380939),(1671,113811266068619),(1672,14765645971),(1673,1094501717407023270),(1674,12323339334091253866510),(1675,15436570763),(1676,7896026205551489368087),(1677,6862958997828122402962),(1678,132505044361386),(1679,16174915754),(1680,13577312602188029632529),(1681,767579348133044891700750114838),(1682,11437733493362508881970),(1683,1292559484488859662),(1684,1860019085119840278),(1685,8412733224940352323723),(1686,129755929501869),(1687,13557440685),(1688,1441218405574606903),(1689,6973711533059362496566),(1690,5276061572045281157142),(1691,8412557571358597644445),(1692,1080977169931051089),(1693,7084391996402779259034),(1695,176473696845838),(1696,188022327369750),(1697,12550758446),(1698,102815478431790),(1699,7158129427602614665262),(1700,3209985700644520189978),(1701,932341341543014539),(1702,2398346971400487747601),(1704,111062084108426),(1705,7600761188634916823101),(1706,108202661326189092844003375),(1707,842268248410013742),(1708,1602473784304346536324238242103311),(1709,7084391993653597536410),(1710,102814740267132),(1711,16241541258),(1712,1121523314097201318),(1713,1067458677488115868),(1714,10604142622),(1715,16241639454),(1716,1103503417291497651),(1717,16644980856),(1718,788225053955334286),(1719,34155364430346315352104985),(1720,10201489432),(1721,133051108532248),(1722,10551929466763308425241),(1723,16241590296),(1724,824254950418817166),(1725,98967590600819),(1726,8892357563211104788625),(1727,15369650290),(1728,2914878330610391531537),(1729,9150404794861318774800),(1730,15839084683),(1731,1080949679992610877),(1732,34155733486838174628380719),(1733,15033327712),(1734,123157785583712),(1735,36573585126071831024336951),(1736,124825391341386644368777233),(1737,100616455241785),(1738,792372905794208187097280798734),(1739,11843201539279130247199),(1740,26296534905579585715617823),(1742,11806997156850951454767),(1743,8928926761944420720733),(1745,1080976074312491178),(1746,6973711525362110013470),(1747,9150512902143969075257),(1748,13087752366),(1749,93698687838172068329078806),(1750,105565599539264),(1751,1288061931101593614),(1752,7600896314764337471503),(1753,13825949774),(1754,102266662387880),(1755,1982523),(1756,1982650),(1757,13624483986),(1758,4381530368342877983098899113590920),(1759,7600896314763599142927),(1760,1035952173472145547),(1761,8855473044873370263623),(1762,12886425664),(1763,9150422813660022513722),(1764,133606166577325),(1765,1116976278793887833),(1766,86446092236737928538062895),(1767,1117026313754337463),(1769,13825368142),(1770,10551929455767118389273),(1771,1116978477548707933),(1773,927827291655610446),(1774,102264246083600),(1775,1080949679992873053),(1776,133053390454808),(1777,963853891463290969),(1779,8855306452925085450379)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576148,get4 s2576148 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576148 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9e0df81e10a59 0x31e44ea8de71675 0x45430482ef13ae 0x111c5a242f18516) (w 0x37c59d83b19692 0x6840df8c9d1396 0x275c6e782f1033a 0xbbc2ac85cb0516)) (q (w 0x6342b542f1822a 0x1b1e49b822c8c23 0x19a6268866909a9 0x2df4080885f077a) (w 0x1acc32089b1028a 0x137402984f30d7e 0x179c3b488930e42 0x364435946e189da))) (q (q (w 0x1c9461e8863126b 0x172c24786e1112e 0xee449d8b5c8dc3 0x26ac59d493786f2) (w 0x275c2e5828119ce 0x7fc59d49ab85de 0x294e63c8c5f13ab 0x10c51286e10389)) (q (w 0x9dc0b58b9303ea 0x142430482ef15aa 0x156408a82f11356 0x294a0e2c2270516) (w 0x712370c9d7033a 0x26ac28486e102ea 0x156414582f10c12 0x43208ac11505de)))) (q (q (q (w 0x359a0e2c02b012e 0x13439482ef0f96 0x564026c1150516 0x1ccc2488804822b) (w 0x2272177c5e90517 0x3722151c7250546 0x145c49686df0076 0x6fc59d8c371416)) (q (w 0x39c16282c904f2 0x64a178c507108a 0x203c401824f00ae 0xfb20c9c5e90e26) (w 0x218c29a805716c6 0x26c40c987250546 0x12fc69c8c3d0d66 0x20d42af8507044e))) (q (q (w 0x13430484ed05e2 0x64e08a860519ce 0x203420784dd0d75 0x1c4c3ab880f1026) (w 0x316415142f18bd2 0x45430282f1113a 0x296208ac6090326 0x454243855f01ce)) (q (w 0x36e4302804d09da 0x1340af804d02c6 0x4944e88cc4822b 0xd4c08a4193887e) (w 0x1c8c02b8860822b 0x12fe65c87208547 0x13a2acc07302a5 0x89c514404f8446))))) (q (q (q (q (w 0x5460a88c848447 0x1712370c0dd1755 0x9644c145c58a2a 0x260e1588a2a8f97) (w 0x1f5a432c46510c9 0x29446347d786de 0x26ae1428cd2918f 0xec2024c2690091)) (q (w 0xa9c62643b18012 0x151e286854693a3 0x2c0a2b9c50f0ae5 0xb5c2de4a299442) (w 0x54605181508b7b 0x1222c9c0750b25 0xec46dc40498672 0x24de35789368763))) (q (q (w 0x2f1a515c5e712b9 0x335414082c50296 0x31e44ea4a538502 0xd4418a831704fe) (w 0x2b56070818c93ab 0x49c08a860913a9 0x28124eac04d022a 0xbb4093831516de)) (q (w 0x45452989d50696 0x86465a404d809a 0x8660268ce2822b 0x200a176cca70f11) (w 0x1dda1a5c80d070a 0xe1443049d58bd6 0x294e4a98bd6940b 0x318a574c27d1009)))) (q (q (q (w 0x2fca581c3330662 0x2f5a58ac3330662 0x35044194b178812 0x2d8e1108c5e96bb) (w 0x2c007818b1819 0xa8c58b4b6f8352 0x6ec4cf42a38e46 0x2e4e13f818e962f)) (q (w 0x201a5cbc1c118ad 0x2ffa402c805091e 0x5a5d5c1fb18f2 0x37543b34b97972e) (w 0x109a5f1c7470f16 0x5c60cc1c11396 0x30de51d86889863 0x1e2261cc07518c9))) (q (q (w 0x20343a287651baa 0x2f8c407486990d2 0x37543c7486b90d6 0x21bc3a588130ed6) (w 0x21f424788708ed7 0x31362f3889c97c7 0x130a62dc5e71145 0x1c92261c36106e2)) (q (w 0x29243534c7382f6 0x21f263cc43f147a 0x32ea3efc7df009a 0x32163248c63091e) (w 0x2a025d1cd791745 0x201c4018385080a 0x327e40288129917 0x325a10cc60b0431)))))) (q (q (q (q (q (w 0x86400b4ca184fe 0x329e051818c8433 0x245448c83151326 0xd4c10c828119ce) (w 0x1346c6421986a2 0x182c3ef8219002e 0xd441aa8baa809b 0x130a10cc04d0c12)) (q (w 0xd32261c36d06ca 0x36e21a6c43f0786 0x2fec5f047df8432 0xa0c0c781fd0786) (w 0x339c1aa804d0c12 0x1b9426a49158fbe 0x322c4ad8d0f077a 0x2ec40a880d05e2))) (q (q (w 0x343c59d42f1906a 0x2a042d98c5117ca 0x1c9462c840f0b4e 0x339c02682f10bd2) (w 0x20d4161848f0fbe 0xd5448a82c50176 0xf6410c86090c16 0x86462282190c12)) (q (w 0x343c1a6879085e3 0xd343bb45a78bd2 0x39c59d85a71a1e 0x2ec1788c69192e) (w 0x8643048915058a 0x1f7c6738355009a 0x63c3e58db485e3 0x21aa1a6c28304f2)))) (q (q (q (w 0x2344434876b11ca 0x13cc35f86b70c82 0x29c05185b3158a 0x18242af80eb17ca) (w 0xd3416281750c16 0x5bc0b18d0b0376 0xd543ef8ce705e2 0x3422075c04d0432)) (q (w 0x325c59d85a780ce 0x342c0dd834d01d6 0xd543ef8ce705e2 0x325a075c219009a) (w 0x3ac5f342f18506 0x109a075c2190c16 0x1340e089cb06aa 0x63462f404d81d6))) (q (q (w 0x866072899881d7 0xb1a026c3530099 0xb1e49885c915ae 0xd36276804d0c19) (w 0xd4e13f80e512f9 0x1702213c4630b5d 0x31ac59d45c981be 0x28ea3b5cce70322)) (q (w 0x31923e5c3bd1276 0x245c5d347df80d2 0x18c60fc863090d3 0x2efa435c3c31789) (w 0xc6418a88e583d2 0x21ae004886a922b 0xc5c18a827f0319 0x196632c834492fb))))) (q (q (q (q (w 0x134421684d715cd 0x232448d4ad789aa 0x2efe2f5882895cf 0x121c247847f1069) (w 0x4844fe899c97c3 0x27f60fe8a94933b 0xc622e4c5c90e59 0x31a60fd8be584fe)) (q (w 0x28840c7818d0631 0x66c07882fe98d7 0x130c2e48b3b016a 0x1c449644c388ca) (w 0xaa407e82fe8b93 0x1c3c16580af0376 0x394141844305e2 0xaa6095801281fb))) (q (q (w 0x2c42496c38510bd 0x19c640403d807a 0xd4e1a984c29623 0xc642b58363031d) (w 0x224a645cc6903f6 0x63c5e1492d925a 0x130a64bc1910336 0x6ec11b40fd81fa)) (q (w 0x2acc4be44c384c2 0x322c0fd8a949567 0x37c1e1872c952b 0x8642508be109aa) (w 0x32ce243848f106a 0x3fe1d283a901fd 0x206a1d4caa90ed5 0x2c46744c0f981e)))) (q (q (q (w 0xa041d48315088a 0x16bc23189328163 0x31aa65cc283108a 0x36e42678b490a7e) (w 0x179c00f87489977 0x35c2378dcd181e 0xcea669c0bb15aa 0x85c05789d1027a)) (q (w 0x373209ec27f0632 0x19044bc8cd319e6 0x2b5427986bf0d66 0x4f406b855f01ae) (w 0xef418d827f0632 0x13544be835318d6 0x5c6dc8a21168a 0x1342768cbb09ae))) (q (q (w 0x31442f3892c827b 0x237423583810832 0x28a41a98cf9091e 0x15ac275851703fe) (w 0x10b426284590ac6 0x13465d84d7027a 0xd343578db909da 0x14246dc8a950a12)) (q (w 0xea40588d02827b 0x16bc2318abc8163 0x13541e18c970506 0xd4e09e8a21099e) (w 0xd2a1d4c79307e9 0xea21a5cc510bd2 0xe041a58dc10a26 0x13cc359897908d6))))))) (q (q (q (q (q (q (w 0xf0c24784d109ae 0x10fc21c8c97106a 0x2376510842d088a 0x11bc23189331245) (w 0xa0c1a589790b5e 0x3f464b88350d66 0x135c1e183bd09e6 0x133c26a8cb306a6)) (q (w 0x13b402680b111ba 0x2c609e8a21069a 0x3f641684dd0eb1 0x281c09ec1291abd) (w 0xd4e6dc85090162 0x2672308c9670c21 0x16c246ec465024a 0x1332491c0a90156))) (q (q (w 0x11ac279842d09ae 0x18ec45c89730d66 0xa7c206492d828a 0x264c4ee833b033e) (w 0x1dac01d80390232 0xe454941198502 0x3152206c03b0066 0x3154496876b9b7e)) (q (w 0x20d4632848f0696 0x1a9c2c680f2925b 0x1334275837508ba 0x159c2ba892d087e) (w 0xcc01c81250236 0x5c6d48c970076 0x404276804d0232 0x4661a9834d0162)))) (q (q (q (w 0x113421883cd1445 0x13cc27b839b06ba 0x1acc28885d308d6 0x18ec45c88d112e6) (w 0xd2c62a876b028a 0x20d42d98017058e 0x16bc5f082c716ea 0x28c05581290242)) (q (w 0x40408c80910152 0x4661a985970162 0x15dc47183fd0b29 0xdd4637855704b6) (w 0xb3415589330376 0xb141658be10b66 0x28c05589230b5e 0x10346738c970152))) (q (q (w 0xd3405883530232 0x4662108d048163 0xaae1de8afd14bd 0x21a2163c1250ab1) (w 0x4ac5e2434d80ee 0xd8c1fa43538012 0xd8423d43cd86c2 0x36c17f43f586ca)) (q (w 0x62c0c78b3b0596 0x2dfa17fc19b016a 0x4ac268440d81ca 0x2a3426843bb8776) (w 0x93449f444d877e 0x1cc34145119236 0x2bfc0c88bac8b1b 0x285a20ac38d082a))))) (q (q (q (q (w 0x9342c246838882 0x21a61e184cc8d4f 0xd4a471c4330821 0x95433f492d877e) (w 0x24fe0b8874e8cff 0x10524c1c9831a31 0x1f4a20ac9610782 0x66407547d381c6)) (q (w 0x62c05a8c5681d7 0x24a622289289327 0x2eba075c19101d5 0x273a4cec8a507ea) (w 0x9543894a2383f2 0xd940088b609527 0x145c2b14a9586ce 0x4945284abd8a26))) (q (q (w 0x27b64f687e294a3 0x2fc44128cc10fc5 0x1543924aff8ef2 0x30416a8b8e96ff) (w 0x1ff4399871304aa 0x2e3e0b9816d02e2 0x2c02549c1571525 0x115c27a4b0185b6)) (q (w 0x2ebe203805708af 0x2f1620389590de9 0x2a7a271c0a509c5 0x3043a84c6b9296) (w 0x32ee29b8d209967 0x50a660c2670479 0x10143c54cd392e2 0x5ac0744cd58efe)))) (q (q (q (w 0x1acc694870499b7 0x2bcc1a347058d7e 0x33c66a9886299d3 0x33ce3a382d50fe9) (w 0x33e638e81b50e21 0x109a616cceb1859 0x6f46b0442788b2 0x34260608ce099d7)) (q (w 0x2ffa685c1f90319 0x343e1a182410636 0x346644881b50fe9 0x338269ec0c112d9) (w 0x954506497192e2 0x15c3304a0d8a6e 0x209c38a82230812 0x353e06089709a83))) (q (q (w 0x353a687cd0f068d 0xb6c4b84d53836a 0x22ec66c4d618182 0xb2c072818c9acf) (w 0x364611d80169b1b 0x1dd26cdcabf0f19 0x11aa4c1c73d1306 0x6d44f746c18d82)) (q (w 0x36a621684709b43 0x337a6dfc97508e1 0x1540a34dc1836a 0x25126e7c6411b9b) (w 0x1a2a6e8c05504aa 0x319a6eac499093e 0x34fc27f4dd984b2 0x1a41fc44ff820e)))))) (q (q (q (q (q (w 0x13d41e985869bcb 0x379e20586b30dba 0x21a6f4c06307d9 0xf542144087881e) (w 0x37ae4da8bec8853 0x14c693cd27028d 0x6c0e58b949bdb 0x8bc11680970056)) (q (w 0x19043118147028a 0xac30c4b958526 0x8bc11680970036 0x22e446c8ce1028a) (w 0xbcc0104def80c6 0x2dd2010c1bf0a9a 0x2ca44f042f38a7e 0x151e0e985468a9b))) (q (q (w 0xd122fec5fd1141 0x2e564648347172a 0x2f407a80950285 0x23243118d94812b) (w 0x37c66218db89b2b 0x312258fc123163d 0x7ec50d4c498012 0x2ca62028b289be7)) (q (w 0x1b1a6fac3b916ed 0xecc2b381e9164a 0xc342f64b258ada 0x19046f7822d028a) (w 0x161c37386dd0c46 0xfac3dc8847164a 0x1f0620287c0964b 0x33626fbc1650f19)))) (q (q (q (w 0x131449d4df9865e 0xeac1d28a5e9bf7 0x22d612788b48757 0x37f641482411a69) (w 0x320a6ffc075031d 0x254c1f64c8384fe 0x2f2411f4e018d52 0x7e41608c71046e)) (q (w 0x380e058882a9793 0x7e460b8a1b0015 0x381617a82c49437 0x14ca22bc40708ad) (w 0x15dc5dd4e078382 0x38c3d04e098aca 0x383659b823a9c17 0x522707c2e90589))) (q (q (w 0x5dc3914e119b7e 0x338400b4e138e96 0x385e11780169c2b 0x1f8a630c00b18c1) (w 0x27b270cc735018e 0x28c3d049ed95e6 0x373e6e7869a9c37 0xfba295c52b15e1)) (q (w 0x25cc4a98471164e 0x2afc069863b0c7a 0x20042f5884895e3 0x369e6d3881a9c3b) (w 0x35b270fc2550b0d 0x1144874d6d83e6 0x161c149832b0396 0x246c1a2822f010a))))) (q (q (q (q (w 0x188c31586dd1bf2 0x11634d89b11192 0x13da195c8cf0289 0x1acc2ec83470b02) (w 0x18ec45c88d10cea 0x18ae6238bd28b03 0x7bc199825717fd 0x87610e89ac84af)) (q (w 0x93448d80630165 0x14438385308167 0x6f455a823f03c2 0x1c1e0e382368667) (w 0x265a467c24d1a79 0x1144109490f8176 0x13d404281d50742 0x21c49386610b0e))) (q (q (w 0x252c314840f1bce 0x8bc46c86dd0cbe 0x2b41444087849e 0x84e0fd8d0e83ab) (w 0x2aea1d0c94b15b9 0x9bc69241d183a2 0x2ffe3db83429577 0x31245fd811f00f5)) (q (w 0xcdc5fc4d0f8476 0x51c3ba4d258672 0x1224246868a9c43 0x110421f82889c47) (w 0x389e24884f69c4b 0x16fa714c5eb0fc1 0x2642358369085e 0x13dc35989b112f2)))) (q (q (q (w 0xa644f94099870a 0x3d40e78015041a 0x51c07b8347012a 0xfe41d2843c839f) (w 0x3104267420d87ee 0x73c1a14299899a 0x8fc033826c839f 0xd0a1b4c1f90fb2)) (q (w 0xb5c3fe442f917a 0x366c3fb45bf9026 0x136302804c917b 0x27ce58f81ff1699) (w 0x2ad2115c24d0455 0x112c2184b4d84c2 0x2b3a225c46f08e2 0x2414436461f8c3e))) (q (q (w 0x310644480bb01a6 0x27ea6cdc1770e41 0xd12715c6c7060e 0xc141868d3f9a7e) (w 0x322716c0631c56 0x9347164e2f80b6 0x34ae1de8d2a9c63 0x38ac0a283051acd)) (q (w 0x180c44f4e33849a 0x187e30f8cd89c6b 0x22c271bc23f002d 0x2e5435f4e39877a) (w 0x38ee031824d153e 0x38f616a80c11399 0x1e3271fc0771179 0x1a6c5924e4182c2)))))))) (q (q (q (q (q (q (q (w 0x211c3dc8063172a 0x7a43634b25910e 0x390e48a83130202 0x1fe212879300fd) (w 0x40418d8d670289 0x245612689151c86 0xbc1e38209185d 0x2ff2617c3eb010a)) (q (w 0x167c37f4bfd83fe 0xbc1da46ff8b36 0x332420080b30d22 0xb5415c40b39bde) (w 0x26c40598de88803 0x2ce12683470cea 0x72c10382930fb9 0x349c4a08945139a))) (q (q (w 0xba413b82c49acf 0x34c6df8abe85d3 0x37be5eb88629bd3 0xb0414085091919) (w 0x32241bc857c991b 0x154423b85e50ace 0x6742618c8d19d6 0x1d401b81f9057e)) (q (w 0x1f6410d836886f3 0x180400682c11566 0xda6026803306f2 0x8dc1bcc25b0dbd) (w 0x21423ecc2770986 0x63c14086890bce 0x18647114ab384fe 0x1c741978d4c9913)))) (q (q (q (w 0x323641288970eca 0x21aa4e3c073138d 0xa04073886b8246 0x33c44a24ceb9566) (w 0xd12721c77f1036 0x20b2722c8271b0e 0x1de2723c89d049a 0x2324320834519c2)) (q (w 0x33844da8cc89c93 0x9dc22d88689c97 0x116e1408d691566 0xb040fc8369047d) (w 0x154c63f43699566 0x139c23a85e50a2a 0x13442748b0f06a6 0x11d60198037001a))) (q (q (w 0x116c23a8b8906a5 0x181430182bf0502 0xd4e5598ceb006e 0x14c409585091775) (w 0x154468b447588ee 0x21da23bc51518fe 0xfac2a9cd3918ba 0x2f547218e490d36)) (q (w 0xeb421448698446 0x23c07c817c8853 0xfc1d988690852 0x11dc59b8b2d043e) (w 0x180405d83170636 0x180c1a98369002e 0x4ac5598ceb0c0a 0x11d42f240f99566))))) (q (q (q (q (w 0xb0415f828101f2 0x7fc22d86011566 0x7fc55940f99566 0xcc110831682fb) (w 0x14942a883fb0dbe 0xf042b388c30a12 0x9dc140851502fa 0xec20bec0f91566)) (q (w 0x230c2848531071a 0x2acc16082810782 0x20b207cc17d01f2 0x7ec2b2417d8bce) (w 0xd9c1b1856a843f 0xafe13c8e0e84ef 0x1e42160c3850f81 0xd4e40a876d1b5e))) (q (q (w 0x20341b4c5e9112d 0xf361e688308853 0x151a22dc259002d 0x27ac65a439b8736) (w 0x31c237447583b2 0x2e422a8c49108ef 0x2a40c647c1837e 0x31240468a8c90d3)) (q (w 0xd841b183fa811b 0xfec1ea83f89567 0x229c4a0878287ab 0x3e416448a790ee) (w 0x33ae3d788749713 0x263a663c8c9198d 0x65c10b847518de 0x76615381d90502)))) (q (q (q (w 0xb1435281910252 0x2e7a153c2810596 0x1a940c882a70252 0xa9e14082c50bbe) (w 0x6340c8836514d9 0x177c372866a88eb 0x26ac0c845df94da 0xa9e35282a70bbe)) (q (w 0xb1416581d9173d 0xc3c65241d98502 0x177e09586888597 0x177a335c0631229) (w 0x2edc48d45df8252 0x245624784f28dcb 0xb0a4c7c0631729 0xe145784a6d9712))) (q (q (w 0x2e26463815295e3 0x4525cfc0631239 0x1ffc08641158a2e 0x9c00a81310f36) (w 0x25407b80f5060e 0x19043178343028e 0x299c23686ad1192 0x37944db40158186)) (q (w 0x86135802081eb 0x105207bc00d1891 0x6a4630413187ea 0x74628681d08353) (w 0x286a046c00d0119 0x244f9426b8246 0xcfe19f85bc87eb 0x2c220ac1fb0475)))))) (q (q (q (q (q (w 0x3469540b18b96 0xbce07282f28b7b 0x3822135c07104d5 0x92c69f49b783f6) (w 0x2742eb49f380a6 0x18c00b409d88da 0x299e1258dec9437 0x525dbc48f11bd)) (q (w 0x37ac0a34015892a 0x283e50787749893 0xb7c630c24303a1 0xd0c4a689149a57) (w 0x321a4a6c7790f06 0xe146f44c8781a6 0x9c00c82749a73 0x2b7c6668acb064e))) (q (q (w 0x19043388343157e 0xb6c46f40199192 0x22c42dc83f6864f 0x2b2e0d58a6c8b73) (w 0x1ac25bfcb7f0f21 0x392a69fc95d1562 0xdc57e4d69870a 0xd2c28e4afd8066)) (q (w 0xb944094de5916e 0xa142d84deb8e66 0x75c5724e098886 0x383e146827495cb) (w 0x1f82507ca0f0f1d 0xb5c44d45bf8b7e 0x3172721c7f5104e 0xe8262ec3eb17da)))) (q (q (q (w 0xd1437e867d0bea 0x33743c143a184aa 0x1e2c031885c99bb 0x238616d88e09c93) (w 0x27143ab832f1029 0xde613083789c9b 0x13526ffcdff047d 0x2872223c4d1088e)) (q (w 0x297c1de841112be 0x158c08a856a943b 0x7fc6d18aae822b 0x4843d04da38782) (w 0x25bc2384e4f824a 0x370c42e4e518576 0x1fcc06987889b87 0x262e063898a9ca7))) (q (q (w 0x1fea5dfcbbf0ff9 0xd2c36048f991f2 0x31c3a246c18852 0x39565b4846d0fe6) (w 0x16aa72bc43f147d 0xbbc3a645ab9bf6 0x298c279855302d2 0x3794359883509ea)) (q (w 0x1ebc27585ab0a06 0xdcc30084d70c06 0x297c214853506ea 0xebc41a83a7075a) (w 0x2f2a177c54f1b72 0x377439243a794a2 0xebe4f18470875b 0x16ae44685e91011))))) (q (q (q (q (w 0x10a2177c5db05dd 0x176e28185070a3a 0x1ebe41384051035 0xd2c41a84b11149) (w 0x278e6dc838111ae 0x5a528c3c31685 0x2d0e028876b139e 0x22745e5c405134d)) (q (w 0x2f2c4074ddd97ce 0x2f2e5f38ddd0bd2 0x8a41a285f70b0d 0xecc49d85030a46) (w 0x26c445b89d9115a 0x1afc35986b91192 0x203c3fe8405153e 0x50a6eec4d7102a))) (q (q (w 0x44c1a38c550566 0x148c26a82290202 0xecc49d85030b46 0x19044d888b7115a) (w 0x2a7c35f86b31192 0x37742f4889d105a 0x26245314de589ae 0x27c07f88fd0aa2)) (q (w 0x131407585b11682 0x141c4f888350786 0x379421488d7133a 0x180c5f384eb1796) (w 0x135c6dc85e50c0a 0xdd41b9836d0c02 0x36cc17789e306ee 0x262c20283d8813f)))) (q (q (q (w 0x12c447e8be7106a 0x135c04f84bd0972 0x36cc17789e30c02 0xecc02883ee813f) (w 0x315408984d502a6 0x11ac05d80c3085a 0x1acc4d8897908de 0x12c427988fd106a)) (q (w 0x148a07fc487097a 0x24ec28185a515de 0x26c445b88ad0766 0x227420284f50d66) (w 0x135c6dc8ddd0bd2 0x2cea25cc04d0c02 0x141c4f88b990786 0x17945e584b90852))) (q (q (w 0x36e45f384eb01fe 0xdcc1b6860109ae 0x36cc17789e306ea 0x3aa04fc09f11f2) (w 0x168c51381170236 0x27c1d58a250bca 0xdd4177860309d6 0x18046dc836d06e6)) (q (w 0xe9c68d8566813f 0x67c0ce82870afa 0x16bc2aa89510152 0x19a421c84630bca) (w 0x144c3dd850706fe 0x3fe1de893b06ce 0x10fc5198ca708fd 0xf6c3eb8567007a))))))) (q (q (q (q (q (q (w 0x141c1b380ff07be 0x13ca07fc3bd1276 0x3ac0908c55156e 0x1445198101151a) (w 0x121c457820d09de 0xd9c289850701fe 0x135c6dc83bd1276 0x3fe5f3809f0c02)) (q (w 0xbbe4168e470641 0x24c30782950c25 0x50c02d8061026a 0x16ac62a8353020e) (w 0x17a43b687bf109e 0x23e44228b3a8127 0x4d60ae88fd05aa 0x18d42d383430126))) (q (q (w 0x1afc39288c90c82 0x90412a825304a2 0x39341908017153e 0x1db4302882d05de) (w 0x17a4428888f0f76 0x101404f84d71b72 0x36cc5f3860107b2 0x169c09a409381fe)) (q (w 0xe8412080170e26 0x18143fe83451bf2 0x205440083d91b72 0x15c41228586826b) (w 0x1d5c2028134852b 0xf6454f86bf1192 0xbbe30287fc826b 0x205409a832194ee)))) (q (q (q (w 0x2a7c35f88c90eae 0x3934177413587b2 0x1840a34135826a 0x41408180c90c2e) (w 0x2d7c7178144820b 0xb3c0ca8613020a 0x32f41a58a80820b 0xbc448588350516)) (q (w 0x41447c8c1901d6 0x94400b87130b4e 0xd0c1d0824104a6 0x1ff472683451c76) (w 0x190409a8c550c0a 0x36e454f86bf1192 0x2f9c1ec84050b56 0x1ffc3cd88011b66))) (q (q (w 0x202c3dd8757102a 0x135c07f80931002 0xe4a049c09f0c02 0x2a7c27a886307fa) (w 0x39341a1867d1296 0x138c3028a3f105a 0x10e42318a730b5e 0xf6426b8db909d6)) (q (w 0xb345f387bb0c02 0x223c4c68a4d0126 0x28c05485e081ff 0x10fc6588a3301d6) (w 0x41659983930ace 0x1bcc09ac6051059 0x17a454f86bf1192 0xf6c0828db3059a))))) (q (q (q (q (w 0x24c07f83b907be 0x1eec526876d17ce 0x18041ec84d71b72 0x3fe2f4888f131a) (w 0x23e405e82f711f9 0x16c03080c90c2e 0x315205ec14516be 0x184c39280bd02ae)) (q (w 0xc7c12a8253032a 0xd0c1a38307063a 0x17a43df884f0b56 0x19044648405059a) (w 0xf6409a8a9f0d7e 0x135c2758be70bd2 0x27c1ba83730c02 0x20d205ecdb301fe))) (q (q (w 0x3261c0834b114a 0x322205ec6030179 0x42408580d10816 0x5140a384f509e6) (w 0x19d433e88b91296 0x9540378724820b 0x42648d8347002e 0x2fac5318d290d65)) (q (w 0xbec47c88fd1306 0x414084882d009a 0x1efc42785ab027e 0x20d402882cd0bd2) (w 0x289c222895c820b 0x41462a811300e6 0x7243018be709d6 0x2f41de83ab1162)))) (q (q (q (w 0x3fc1b98375013e 0xf6426b8db90bd2 0x1114075409f8c02 0x2f64c68073144e) (w 0xfb441a84b10191 0x2a7c35989b117ae 0x14405e8db3080a 0x3fe28d83d91b72)) (q (w 0x1afc4648a93068d 0x4160ac87fd153e 0x4160828e391005 0x1acc4f183b31619) (w 0x10a454f854f13e2 0x41405e80ff1b66 0x36e427487bb0226 0x263430083d909ae))) (q (q (w 0xb345f3809f1016 0x232419040ff8126 0x36cc54f81058d7e 0x4840754109902a) (w 0x36e40848073017a 0x13d205ec98d07b2 0x135c07983fd020a 0xb345f3809f102a)) (q (w 0x1d5c05e81090126 0x18041ec84d701fe 0x24c1668be7013e 0x32f44748a62817b) (w 0x325462440ff906a 0x10fc0e48db312b6 0x28fc05d84b11b72 0x135c6dc80ff087e)))))) (q (q (q (q (q (w 0x2f462a860107b2 0x26343dd84e917ce 0x3fe47e809f1016 0x184048810d16bd) (w 0x1e7405d840500b6 0x7245288a3f1b66 0x135c6dc84b1087e 0x1ffc3cd860107b2)) (q (w 0x4bc5f380bd18aa 0x202c4c687bb09d2 0x9c0e7405b813e 0x2324320862f14d6) (w 0x32f41458a630d7e 0x23f407f805b106a 0xb343ff879b0b56 0x18143fe8be718aa))) (q (q (w 0x27c26b8093017a 0x94c04d861481ff 0xd0c1a382b70652 0x3ca04dc8c90ce2) (w 0x2a7c27a880307fa 0x190404d81428213 0x20d406981090d7e 0x36e42cb805100b6)) (q (w 0xb3440a879b0b56 0x18143fe8be718aa 0x135c30083d9017a 0x80c17b88f9013e) (w 0x3fc17c82fd1b6a 0x2ec72b405b8126 0x26e55f8147106a 0x5c401806f0e25)))) (q (q (q (w 0x246c54f8add0212 0x26c45c86750d66 0x3fc17b88f900b6 0x36e427486050ffa) (w 0x202c30083d909ae 0x24c05e8c55059a 0xc8202dc09f17ce 0x24c16688150cea)) (q (w 0x3fe04f805b0eae 0x26c41a83b91465 0x26e0a28101157e 0x331447c82f71979) (w 0x51c08080bb0136 0x31544058db9028a 0x22e404f8093017a 0x414084409b81fe))) (q (q (w 0x16c3ab809b00a2 0x135c5f38093059a 0x27c40a860107b2 0x1014407405b8c06) (w 0x6840d28db48127 0x28241a5409b834e 0x1acc4bc846b0702 0x27e54284f700a2)) (q (w 0xf9402580470259 0x2f9c09f809f07fa 0x28ec2bc8db91b92 0x134408084cd085a) (w 0x662023c3b900b6 0x11c62a804b824a 0x121c02d8a3b09a2 0xee425d84b5106a))))) (q (q (q (q (w 0x11e04d898d096e 0x31541ec8405013d 0x7f40928db31a3e 0x133421688351872) (w 0xee402d84d10202 0x2d46da8db90f4e 0x28ec6da8be7131a 0x380204fc05b0772)) (q (w 0xd2c3b58b69080a 0x2b6407984291b66 0x2d409280390066 0x26346dc860107b2) (w 0x10b42688a3b106a 0x5c02d83b9099a 0x3fe5bc8566817b 0x134404f80bd07ba))) (q (q (w 0x121c02d80471b6a 0xee425d8be7096a 0x11e04d898d096e 0x27e02d80ff09a1) (w 0x158c02d8a3b0321 0xf7404f856703fa 0xf6204fc3b90346 0x25e435986011672)) (q (w 0x1334216842916d2 0x2f66d9805b0772 0x12f405e85e317a5 0x20d46dc84bb17ce) (w 0x263425b8487096a 0x11340cd40bd8136 0x11c04f8a3b017a 0x263402d84b70772)))) (q (q (q (w 0x2c9c5b440478136 0x18ac214409f8d7a 0x1acc4d88979013e 0x16c6dc8db31672) (w 0xf642f18465090e 0x27e3018be70c02 0x27c1d5868d0981 0x11e23280470c06)) (q (w 0x11c41a8df51205 0x26c4c6805b1b72 0x28c0c885b0808f 0xf0c23f84cf1682) (w 0x64204fc903087e 0x63c2d840bd8786 0xf0c6dc898d017a 0x2a243018be6817b))) (q (q (w 0x263404f883511fa 0x3240908c550202 0x133c05e89230a0e 0x36e402383bd00b6) (w 0x3fc17b890a81ff 0x2f9a07fcdb9017a 0x180c5a183d91892 0xef46d983b30c02)) (q (w 0x20d462a88f901a6 0x16c4c68047013e 0x141c2b080ff1b72 0x133c05e81211246) (w 0x3aa05ecdb900b6 0x2f422283c30c02 0x1db205ec98d1b72 0x4163ab80ff8bd2))))))))) (q (q (q (q (q (q (q (q (w 0x44c09286b31a7d 0x2a242358c5512f2 0x133451d8101085a 0x20d424880bd09a2) (w 0x16c4c68047013e 0x180c47e8be71b72 0x2b64503818c8213 0x1e4c075410b8a0e)) (q (w 0x42c0648bdb14be 0x13442668a3b0872 0xe0405e809b0193 0x2634023809f0212) (w 0x322084cdb900b6 0x11c04f809b0702 0x2f46dc805b131a 0x27c5ed80ea8193))) (q (q (w 0x28ec268898d008e 0x4b66dc80bd00b6 0x4b2097c19b1b69 0x26346dc810b0c02) (w 0x16c05e8a3b09a2 0x26340858db8825b 0x16c05e8a3b09a2 0x1dac0698e108217)) (q (w 0xd6c456419598aa 0xf24244895514fe 0x176c36083950d9a 0x14d42aa83d9080a) (w 0x180c2f2860117ce 0x11c04f88350b56 0x36cc21680c9131a 0x168c281810b025a)))) (q (q (q (w 0x36e402d80bd099a 0xf1c1ad8a7e8407 0x664097425187d2 0x28ec05ac98d016a) (w 0x15aa097c05b017a 0xe408482f90406 0x2f402d84d1025e 0x13445a9812e84a7)) (q (w 0x8e212ac0bd00b6 0x71c0ca80171a5e 0x95410182f711f2 0x20d404d82530016) (w 0x36e44c68047013e 0x10b408080c90212 0x494085812d099a 0x134409780330072))) (q (q (w 0x36f2005c0bd00b6 0x17940ee81e50586 0x15ac17e85a30b52 0xe4005819f016e) (w 0x10e40978c35024a 0x27c26884cd1476 0x36e402d898d008e 0x2242005c109017a)) (q (w 0x394a023c85d18a6 0x11b42358bdf184e 0x136202dc46b05da 0x2de27984f70806) (w 0x11fa05ec399026d 0x2b41e840c99926 0x15c1278c528213 0x2094371882a8217))))) (q (q (q (q (w 0x150c00b412d904e 0x4de2048e1e825f 0xd1a0cac24d0b0d 0x7ec13b41dd9a02) (w 0xe7c486858883cb 0x4cc0424203873a 0x103c314894b15ba 0x8e628389228267)) (q (w 0x94e21a84a908fd 0xdc43b88541199d 0x294c31e4255886a 0x9de6e6840700aa) (w 0xa2e34683ab06fd 0x12cc25483b70751 0x289a161c4d3071a 0x206c4cd84450242))) (q (q (w 0xbc67278a3285df 0xd4299823500f9 0xbc46078ad90a0e 0x1444d383e70702) (w 0x207c38a840709ae 0xbc41d9845685e3 0x207c26b80510e2a 0x24ac53e85b085e3)) (q (w 0xbe63d084451b8a 0x19640c82f100ca 0x16a459682210ad1 0x17a43fe8b1f17fa) (w 0x134403284e5105a 0xbbc01a803709aa 0x1960a6881905f2 0xeac54281010555)))) (q (q (q (w 0xbbe52f83fd090e 0x7a43f181970015 0x276445a8abf025a 0x1afc35c86230c82) (w 0x106427a88270446 0xef426882ab09ae 0x207452f83fd0e2a 0x287440f82ef114a)) (q (w 0x13ca096c8231032 0x1904359814708ce 0x135c1f7869b1362 0x10b426a84cf0766) (w 0xcc08b87a08557 0xbbe49583d0822f 0x20641f380811b5a 0xbc64168a271036))) (q (q (w 0x45c03284d5006e 0xbee0288de885f3 0x1f8c7018aa90015 0x11943bc8c0f05f6) (w 0x380a17ec81f0a36 0x37a43f182a70016 0x1d400b812d0702 0x139440f82fd00d2)) (q (w 0x10b422287a1186a 0x1de4028811705f2 0x371208bc51b00ca 0xe046f487e3054e) (w 0x1a403a8017025a 0x146c032877900a2 0x4b601b84d5085a 0xed44a983c517ad)))))) (q (q (q (q (q (w 0x41c6d787a50c7a 0x32c06886190d22 0x1e7c40b81071c22 0x1f8a17cc7590ef2) (w 0xbe43fe81971bd2 0x10b4096881b181e 0x9401a803709aa 0x1194032877900a2)) (q (w 0xbc208bc1170a36 0x19408b87a1088a 0x1e840948dc4822f 0x45e08b812d8066) (w 0x11142d882851b89 0x20942838a0b0f42 0xbbc6e24117822e 0x28cc51380370102))) (q (q (w 0x45c40e843f025a 0xa2032c81900ca 0x24ec1ef857d0aba 0x158c20b856a8053) (w 0x4b61e089c8822f 0xbc64658c4706fd 0x1c8417cc0531729 0xbe217ec8470f1a)) (q (w 0xcbc3b242f98496 0x123c235431d912e 0x20243ff8b94863f 0x29541168307030a) (w 0x1afc32081450c46 0xc144f9432189e6 0x38ac3c7430d861a 0x197c4a589151026)))) (q (q (q (w 0xc343c74353845a 0x1dda1b8c7231026 0x123c52a8321060a 0x1bda182c35306e2) (w 0xb9424a85d915ce 0xd4e1de8abc8643 0xa2157c2af0d95 0x11e421985670752)) (q (w 0x2c3c5a481ff0256 0xef455e800d125a 0x15ac641819086e3 0x1354053818c8727) (w 0xdc41c9830f1442 0x357a187c2a7077a 0x23dc18788c7054e 0x368c596430f861e))) (q (q (w 0xf7c4b0807500fe 0xc5c5fb83190442 0xb1c21985670a12 0x2d240ff88c30256) (w 0x134006892d161e 0x2f9203fc3bd157a 0xb1e2b581910252 0x338a1b8c7c10a11)) (q (w 0x35ac55584e50162 0xdc449b8b6b0676 0x2b44e8800f1c0a 0x13444be818d0882) (w 0x2af40268a2109aa 0xc3c03f82c703ea 0x1fc09e82a7077a 0x36e403fc2a7061e))))) (q (q (q (q (w 0x16bc49882c4827b 0x1fc163c00b088a 0x632187c13d0506 0x2c09e830f19ce) (w 0x6445d8430f80fe 0xdc414182c686e3 0x1fc6dc807f061e 0xcc56c8c64858f)) (q (w 0xefc48184d10072 0x176c2e685fe861f 0x25e445b870308d6 0x204c40a86750cee) (w 0x41472684ff068a 0x2f9c50e84e50702 0x31541d6824b060a 0x159c21688350ada))) (q (q (w 0x19400b84d5198a 0x1cc03a8033006a 0x34005805100d2 0xc162de84d7077e) (w 0xfdc63284c70a09 0x16f4283830517ee 0x3403f804d061e 0x2af409e82c7077e)) (q (w 0x2a8209ec2c7077e 0xf42b342c78782 0x28c513403d8782 0x1fc05a4305814e) (w 0x359a05ac13d060a 0x31545338185061a 0x14403980650496 0x1f7c6328017075a)))) (q (q (q (w 0x16f428380251872 0x962d583bd157a 0x257c186cb5f17cd 0x31540808a8d07fa) (w 0x135c01280e71466 0x2ec03f804d061e 0x341de8abd027a 0x9603f8db9016a)) (q (w 0x5a03fc0751445 0x24ac37540b580e2 0x135c68186ea827b 0xf4400b430f8eda) (w 0xc5418d8cd90727 0x18143ac86010ece 0x13d435f88c9027a 0x1db43b0875d061e))) (q (q (w 0x4f607f87570c06 0x179c3b4893d0835 0x180c3b0813d080a 0x1d5c3b686010ece) (w 0x3fc3ab812901fe 0x2b6468b40ff8d62 0x179c082876903fe 0xf0c07f413d8eda)) (q (w 0x4f207fc0ff027a 0x67c523413d8786 0xe7e2bb8566861f 0xbea1d0c5e70ed9) (w 0x164429642fb8702 0x111452e8af4874f 0x3fe07f83ab9246 0x315a1e0c241133d))))))) (q (q (q (q (q (q (w 0x1ac21edc52d03c6 0x71a07fc13d01fe 0x1ac20edc1db0162 0xf96082813d0836) (w 0xf942b08d070d61 0x3fe07f813d020a 0x4f635f88c9169d 0x237a1f2cbb709e6)) (q (w 0x17ea09ec4f3027a 0x102e35689791192 0x3fe07f83a10ed1 0x29321d0cb291235) (w 0x2d8c2b244178712 0x70c23c8b608833 0x9ac0fc845288af 0xf541bf445393ca))) (q (q (w 0x21ea1eac38d176a 0x119e3f6873f1376 0x2eaa254c55b0a5d 0x10660fd8419191e) (w 0x12de0fd85df062d 0x10642848cab162a 0x49c1fa8c248973 0x12ee4248163009a)) (q (w 0x12ec51380ad0d11 0x12ee026812707ea 0x6cc02086270109 0x250416c82d10c7a) (w 0x1d24060875319c2 0x1ee40b981790ed2 0x1343fb8887108e 0x135c583404180a6)))) (q (q (q (w 0x10443c84cf09aa 0x93c513885f18ea 0x2443c6826f0fb6 0x12ec39080ad0152) (w 0x5ce30488988083 0x338442f40418082 0x19bc31f80c1144e 0x227a0d9c0c1056e)) (q (w 0x6cc25ec2db0c0a 0x2b402081750e92 0x1343fb87db0152 0x10625d878d04de) (w 0x1440318bf710bd 0x1fdc42488890ea6 0x1fdc3ed84bd009a 0x13425d878d04de))) (q (q (w 0x12f62478ab08367 0x22d436381330cbd 0x5cc099c053049e 0x1c843b48b5b03d2) (w 0x1e34026817502d6 0x6cc3a4817910f2 0x10602084bb0fb6 0x3045cd82db1535)) (q (w 0x33bc4738adc82e7 0x5cc3a481750e42 0x21e444c889f09ba 0x182c30486051142) (w 0x104080811d0ed2 0x1f6c13784bb0f1a 0x2f1a020c04d0fee 0x2b72020c0410bbe))))) (q (q (q (q (w 0x25620b9c24f132a 0x177c5fb41b387fa 0x12ee42f88491112 0x1a22260c5bd19e9) (w 0x134c06c8a0900d2 0x121c247886d071a 0x1046dc44c7913e 0x13661de8c368083)) (q (w 0x135c1fe885f089a 0x252c27984f71672 0xb943ed891b0cfa 0x13be25080411052) (w 0x228227fc6651141 0x237c00f852d8be6 0x1d2417284a109fe 0x17b227fc0411052))) (q (q (w 0x17dc108852f8c36 0x1fdc012885f14ae 0x1e5466c82e105ba 0x180444c82119236) (w 0x1ee427986bf1192 0x10441487db110e 0x8422a0c00b0602 0x20a43ed88870f72)) (q (w 0x180444c42118082 0xc0446482110a9f 0x1f2c34442118016 0x217c0988d050a12) (w 0xff43008899153e 0x21b410886bf09ea 0x13b42a084870ee6 0x4c627f889f0e92)))) (q (q (q (w 0x14ba108c5f91141 0x196430f85f50416 0xb7453681ab0422 0x221c3dc82cd05c2) (w 0x20a4126800b0602 0x9442f87db0082 0xb860ee88a08423 0x1f6c0208829049a)) (q (w 0x9442f8211080a 0x180444f42118a9e 0x2e6a2a0c4ff0a5f 0x2bdc268878d0202) (w 0x126424f86468a9f 0x2b3c59c81dd07a6 0x9344438847080a 0x7763ed80411052))) (q (q (w 0x77442f83bd0a9d 0x19f445c89d91296 0x22643ca86750cf6 0x8443fb82d50a82) (w 0x4c426b800b0602 0x1d243ed84ff113e 0x21a098c0411052 0xb5416e87f71596)) (q (w 0x221c42387b9059a 0x21e02088290fb6 0x26c43138c2f0459 0x362433a867b11b2) (w 0x2c180808713c2 0x1d2402b84ef113e 0x1f6c02088290496 0x21e0988721081e)))))) (q (q (q (q (q (w 0x943fb82d505c1 0x21c42f80411052 0x1c841258749081e 0x1f6c02088290262) (w 0xb94250854c810f 0x135c2a7800a83bb 0x22e40ee84f5113e 0x278433e894b0cea)) (q (w 0x1f6c020882905aa 0x6d41c688928423 0x1442a8822f10da 0xff452f80f30702) (w 0x19d446c89790422 0xef43fb82d513c2 0x92c3a4885f004a 0x10441481310e42))) (q (q (w 0x77429742118fb6 0x1044148721080e 0x21c44c82110fb6 0xea2043c7490262) (w 0x4c61ba83890952 0x21c0eec60710f1 0xb861728e348423 0x49c6dc43899052)) (q (w 0x8b43c6805117ee 0x15b42b381e9116a 0x23644ec83bd032a 0xe244f086750cf6) (w 0x212444482111132 0x1f6c125808710f2 0x10441487490e42 0x195c6db81ec8713)))) (q (q (q (w 0xf2c10483b50d22 0x8b41f58085005e 0x19ec46c89b10c4e 0x20a412589e10cea) (w 0x12fc17087db0082 0x21c43c838910be 0x20a43a487210fb6 0xb843a440858082)) (q (w 0x21c43c80411052 0x224c20b84d88413 0x8bc3c681b50b1a 0x297c3fb80511c7a) (w 0x2124444802501e6 0xff4125808710f2 0x278433a88d9010a 0x10441487490412))) (q (q (w 0x2262104c7210fb6 0x2141048c750c0e 0x296a042c08710f2 0x21b41c081011842) (w 0x35d467080b3028a 0x222442387b900c6 0x246c33a88b91092 0x21e43ed82111132)) (q (w 0x1044148749010e 0x21c43c80851bee 0x14471e878c8167 0x9407987f702ca) (w 0x934059885f083e 0x21e43ed82111132 0x1044148749010e 0x180c43c4085810a))))) (q (q (q (q (w 0x214172889f010e 0x21602088290e92 0x20a43ed824b1b35 0x1952043c0850082) (w 0x27ec4d7801b012e 0x6542fb894513e6 0x31d2059c053052a 0xbf437380b309b2)) (q (w 0x221c42387b90e42 0x228402088290fb6 0x21c30388991b6e 0x5dc09f8db91692) (w 0x13f40428e41010a 0x135c26e8b24810f 0x211c3dc84051c76 0x9340438879110e))) (q (q (w 0x2ce3ed80411052 0x11042168de910d9 0x2a1a104c381144e 0x131c02885811882) (w 0x227c2848e3305ae 0x204400584c1020e 0x21e404287db1112 0x1fdc0208829010e)) (q (w 0x846059885f004a 0xa5610880b30975 0x177c344820914bd 0xa5402880690116) (w 0x217c01287f70422 0x5a4042408b8166 0xb0a045c08b0ed2 0x135c26c40b381b2)))) (q (q (q (w 0x8260438879122a 0x20443fb80491939 0xd1c5c382cd05ae 0x1da410486bf1192) (w 0x20a443c848f145a 0x1a24059886d0082 0x212404280870232 0x2ce44f88a11112)) (q (w 0x2fac5db8db70521 0x2cc4368243048e 0x172c43c87db12c2 0x135c0798051077a) (w 0x943fb82d709b2 0xc1404880411052 0x226404381190d12 0x5a433440b38116))) (q (q (w 0x1ef459185df02d3 0x4641de80b30a12 0x22c44c8085010e 0x21404381688167) (w 0xd0c2e784f282d3 0x1c0c33a86b30bfe 0x18e445c84dd065e 0x40408e81450ed2)) (q (w 0x21e42b1856d02d2 0x18c0208829010e 0x1abc3ed80b310be 0x228404588990a12) (w 0x27a443641699b72 0x132c3d28381070a 0x21442488890202 0x1abc44987db00c6)))))))) (q (q (q (q (q (q (w 0xecc04588990a12 0x332c4c08b688423 0x18c1c2848f0556 0xffc29e851c8523) (w 0x2dc27a8189092e 0x127430d8aad0c96 0x90c123829d04e6 0x23244c786b3041e)) (q (w 0x1ee41f7869b1362 0x21c43c8887108e 0x1f6c03180411052 0xaae2208688852b) (w 0xe041f786970529 0x21b425982ab08fa 0xecc1e182110522 0x212444488a102d2))) (q (q (w 0x18c042808710f2 0x224c3ed80b310be 0x22c44c85090d5e 0xe14247846e82d3) (w 0x1a241e188c28423 0x36e4108886d01b2 0x2ec670863b12e6 0x214449850902d2)) (q (w 0x2cc42f808710f2 0x7442ea41698fb6 0xd1c296828f0486 0x1ee416b8a750686) (w 0x5a428d80630116 0x127433a863b11a2 0x1f6c67088b90d66 0x21c059885f10f2)))) (q (q (q (w 0x1a22147c0411052 0x1fdc06b80df0762 0x35e04280bb051e 0x1da42938d9314ed) (w 0x9a40248be90b2a 0x36e41748bf30aee 0x1fdc33a80211142 0x1f6c670828f1172)) (q (w 0x226404280411052 0x5a4059885f0116 0xf0c34440b381ae 0x165429385671722) (w 0x15dc1348be903ea 0x846dc82e917e6 0x199409e428f810a 0x7fc68f413d85ae))) (q (q (w 0x10cc1c5868906fe 0x121c23f84830882 0x22244508db9027a 0x20a404388791092) (w 0x1fdc069886d0082 0x22c44c80d7051e 0x111a059c1690166 0x1acc08089b11696)) (q (w 0x21b424784f7150a 0x21c43c84330876 0x2124444842507fa 0x2cc210885f00c6) (w 0x35e3ed808b1132 0x133c1d984d71609 0x1374561413d89aa 0x4740a287691172))))) (q (q (q (q (w 0x36e406b813d0202 0x108442f80631142 0x21e43ed80b307fa 0x2ce0458899010e) (w 0xecc3598b130999 0x4040a288411172 0x2cc29740d7827a 0x712045c08b1132)) (q (w 0x25144f989fb0036 0x13d426e85f9135e 0x14c12582f90d7e 0x1ee418088a10037) (w 0x21e43ed8887108e 0x1c8404380411052 0x2ce6dc83fd0116 0x15cc26f820b0265))) (q (q (w 0x80c22885f507a6 0x103c4938add032a 0x6a099c0530496 0x1c843dc88a11b6e) (w 0x20a404388790116 0x211c44387db0082 0x4c451486688037 0x2a34284852511da)) (q (w 0x1e468f856b0ace 0x3cc1de8a5f118a 0x4cc44c801b179e 0x1ee417c86bf0dce) (w 0x21244448887108e 0x10441488790fb6 0x22c390813f010e 0x5543b4401b8166)))) (q (q (q (w 0x1e340ae80848117 0xcbc04540b38036 0x21402088290117 0x212098c01b0f1a) (w 0x4ce00d878d02aa 0x2cc35f8cc70e41 0x4cc3b484dd09ea 0x20a404388790fb6)) (q (w 0x22c45083fd0082 0x10441480851142 0x227a042c01b0f1a 0x1104300886d0412) (w 0x3cc0a68689144e 0x2b745e788990b1a 0xd1433e894b09ea 0x1f6c05987210496))) (q (q (w 0x6c3c680411052 0x1da426e8131010a 0x228404388790266 0xe742e88a6e8037) (w 0x17f42c3404183a6 0x37f458b40858dba 0xc6c5e4804d1be6 0x22242a183d116b6)) (q (w 0x6c0fc80090176 0x22e1a28828810f 0x33f2059c2671131 0x6c42486891682) (w 0x114c043878c8263 0x4c400d88491112 0xb6c15c40878bbe 0x21c6db88108263)))))) (q (q (q (q (q (w 0x904132808a8267 0x5a624a84768117 0xb12045c08b0035 0x11a41f6419585ee) (w 0xd1404284f4838b 0x36e2042c6750d66 0x97c5f941d38a86 0x2042101c01b04b2)) (q (w 0x6c42482131706 0x7045c8420985ae 0xa3e0e080b084b3 0x38fa148c4b90035) (w 0x36e214ac01b00a2 0x289a155c6090522 0x345a161c02503aa 0x2b40ea86890382))) (q (q (w 0xb0c42f8405027a 0x14411b83d10542 0x31dc20a81fb194a 0xb8600d88491b72) (w 0xbf649782d70c49 0x6ac147826f0fee 0x329418d823707a2 0x6c4248c7703f6)) (q (w 0x2264300889f1b72 0xa3e155882905c2 0x6c5e784050165 0x17d431040b387ce) (w 0xd1437e88a10cfa 0x20c13382631132 0xc6c14782410036 0x67c198826c84c7)))) (q (q (q (w 0x34544d242ab8436 0x1bf4042856d1362 0x9746f9882900a2 0x6c2bf82ab17e6) (w 0x98c10d831b0482 0x13d2042c28f0166 0x252c19b88a11b3e 0x22c130867d17e6)) (q (w 0x6c05980851132 0x216147821b0636 0x177c1e882a10585 0x12dc00d808510be) (w 0x774042cdb90036 0x7840eb85308117 0x80c2ef849a8167 0x9b20eec01b03f6))) (q (q (w 0x26c40ee8c750666 0xc6c10d83450cea 0x6c42f81fb096e 0xa4441488990482) (w 0x14c20eec08b1b72 0x134c11984ad0f9a 0x21c0ee838d120a 0x21443c88891b72)) (q (w 0x776045886d0036 0x10640fd88ed046d 0x4ce0998db90906 0x6c042887909f2) (w 0x80e04581dd10da 0x77443681330035 0xeec344408b8116 0x29241018db90d06))))) (q (q (w 0x21e404588891092 0x293a045c86d010a 0x1c843a481370bde 0x22f442f816502c2) (w 0x21443c8051052a 0x37da099c7f705ae 0x28640d5826d199a 0x4cc20a89111be6)) (q (w 0x22e44b488d113b2 0xb5c33a86790cf6 0x1fdc301889f0412 0x2264045808510f2) (w 0x6c25c88291142 0x8b9b72 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14647012050793696149510),(5,2039994),(7,1026919682631073939),(9,136349240868984),(10,460550267830307604527801688089),(11,1425454),(12,71946777681974904421364665488796540957),(13,16241770610),(14,12215115830),(15,4464548965583463874585),(16,8892371075658583056529),(17,534850550051423518200377278608),(18,1695927),(20,8855504630001863975066),(24,127004197142558),(30,129756332417163),(32,277330306792439746886575341625),(33,15168282794),(34,455997149047937053395895111328681188007950),(35,39881505337821465389931389586980069390),(36,1085470326144606353),(37,873793446137258130),(38,1581239),(39,130302598029450),(45,846820507706706249576388157522),(50,133603548848192),(63,8486434621845811880075),(66,16241279073),(67,133053457555570),(69,8929305122592269975666),(70,932341340536184971),(73,8855274878243026100282),(74,86448526675474818955157523),(76,18943588268311194510422012578941386775),(77,1876154),(78,511841506800300719987525046715560516452374),(79,1094495670227361986),(88,126456119107681),(89,127006882013353),(90,87420772114478),(91,1010265462141132823407404638274),(94,3166841946426044148030950735741819418986127386),(100,65289927304984464110731294),(106,87421443268750),(107,7748069404107633582094),(117,131954415648906),(118,963870386017198219),(121,13960339598),(122,7674777888649368551563),(123,96768768565387),(124,1121499123834839191),(126,864776896872423488),(127,1277980),(130,12483526684),(132,950362337457684627),(133,279805581928444819058503049233),(134,163425615864559321056148537350),(138,124258371403944),(139,68311761801783068609339406),(140,132505043869835),(150,113812742463627),(151,103366643630126),(152,11437526291493953937430),(154,16711123008),(158,7748326118632310038542),(168,85222285762590),(180,12618117929805699014681),(185,34155733486820580630077454),(190,12885844032),(196,23757471843),(197,106663836270730),(198,106664104706186),(199,106664641577098),(200,15234908298),(201,1094492917622554763),(202,1121496924475826326),(203,1094477526070542490),(204,106664238923914),(205,106664775794826),(212,8412526041763293757582),(217,157793945133148),(220,10847144912192706764806),(225,1040455772025569454),(226,100948589850123809736286222),(227,126456052383911),(228,1094493471136932041),(231,29233222134314316329596799643072931737703702249482),(232,277330306866150144393750085666),(233,133053524861082),(234,1089987120515678387),(236,1094477526070411414),(237,1035919732711039073),(242,13087760559),(243,120960373448843),(246,1342104577746755594),(248,601696894284350887331099902016),(251,123708951093393),(256,837765199746654346),(262,8412710712440176369806),(263,1441220608355999797),(264,103367622153040725921095702),(265,11806790008317904691256),(266,1026919682966642856),(268,118761685704851),(270,1094501714923724970),(271,129757540212911),(273,1080969473349263407),(274,108202698242195238399959087),(276,3288653839),(277,11142342363015744405542),(284,133606166192275),(296,826974172819597133426425659462),(297,1094492921246458006),(298,1094498968695120010),(299,873804443132747949),(300,8523238035801190350995),(309,8412557569709665673355),(313,117269494144196338226946082),(314,282270278373146871828672757766),(315,31133418915283601272782865),(318,9150422813659485626426),(323,837769598330101906),(324,1089971177462849682),(325,1026940025945292994),(331,931043344219167655751412547668),(332,8117513250619136376978),(334,122105197422654854925770786),(335,102816753819818),(337,55500299371676765250809424672625123375),(338,14362239062),(339,16308986039),(340,1116995522328150136),(343,554661820739554943554306932761),(350,58639839069356077190865069),(351,1094475326912929942),(352,34155954870290006558760974),(353,1089984921358196890),(355,129756265046155),(357,7158187983745028841627),(371,1040455771018895529),(372,842273747780182166),(374,8486430102296889712670),(375,8965991420966634471562),(376,8966158076695654531266),(377,8486470661088258408595),(380,1072086299601892661338254336017),(381,7342448203917374709791),(382,4464404832802530803750),(383,74960559017599352578392202),(385,18438295717155610424459286),(386,13892771987),(390,67706708501589802000531478),(391,1080969475833340048),(392,1585333595798167632),(398,1035913683047817277),(399,12618117935304398225478),(400,36574175475925385258328089),(401,115462278439071),(402,7084252354570109820987),(403,36574286124867380446683161),(405,2398328957551734112270),(409,100953829121806994521063503),(415,284361177655804617240852458975203837999482091549876258),(420,175934544551984),(421,1035941176475836487),(422,932341340804628618),(425,1876175),(436,15435874363),(437,133605428011155),(440,113810863177866),(444,8892357563211104788655),(449,436896997912944662),(455,117661570236615),(456,126457663258823),(457,102816283836462),(459,7302553929377092452842147573727270),(461,297137347494756763937762803746),(463,132504708554922),(464,34155733468823776118898735),(465,133605092892873),(467,1085494518957351078),(468,72846193301955953345216706),(469,136355751149715),(470,12483428368),(471,12618482758210296528918),(472,16242098315),(474,181424519471114),(480,102816082608177),(484,13245271208861257801798),(486,13960241230),(488,102816284008602),(490,571993285735001815661434486886),(492,16107651184),(493,9150666051479267647654),(497,927828395059970191),(498,309521583406471141107037642808),(505,7933032281490435760271),(506,8929066404871970963595),(512,11437274089914821189654),(517,103670001262959567227592760),(518,1035946125621125267),(520,8412728724089973891266),(522,102816149790862),(524,131956563468463),(525,133604220297363),(529,13097638680886774136866),(531,133605495578802),(532,15436562534),(533,1080987070167130256),(535,2398346976348290105366),(536,1522279351851835410),(539,995413729444282515),(542,1026942225639629000),(547,1089988771125084306),(549,103375628089502813068115986),(550,120960239394955),(553,564559297716255215792646447243),(555,4929197530297747504654026863206546),(557,97318390079534),(563,614085966046746482738434072614),(570,8965959893569951121546),(581,122408203798455938494070850),(589,102816485294234),(590,1585333595798102089),(593,74960116241692341310070841),(601,8412692696941886718105),(603,1089974476467462258),(606,12987070844371909402653),(608,1026944973747470510),(609,1085468127255675049),(617,1040450275608486038),(625,102266997989527),(637,1013428127752470678),(642,8412710711340798976150),(644,16242229475),(645,9799024707),(648,4169256925423617753102),(661,8560329705974331457736),(671,1035943925054292115),(673,103366643802266),(674,13282160193960348811304),(675,297137347494716231541116469282),(676,117570471193471488694116358),(680,12618009843414642122777),(681,1080987069696835665),(683,1117020816129196200),(684,932332544376094859),(687,1117015867252736089),(695,7600878300365559554063),(701,8892375592454766067885),(702,131957301805228),(705,67707852753721205614714937),(709,7896134288640320413774),(713,1085481321395085451),(725,1523813),(732,71637267482341324170477710),(734,125359493865611),(735,9150449853955188408377),(736,824241204979908694),(737,972895727415115923),(738,133606300901530),(739,134706416484532),(740,7932924206644854997131),(750,16443449524),(775,14351864145614343323654),(776,1017934475621974154),(777,14315123789751604543522),(778,2312442300355490579888528234397714),(780,15089733908562725388294),(781,15089887040847405711394),(782,3449143),(783,34156139337725794375401519),(785,3547439),(790,3449113),(791,3547417),(792,102816284008587),(793,3416349),(795,1292595222442278960),(799,3514655),(800,3547423),(801,14499591230488700059682),(802,14647165183078376472610),(804,963869287847886934),(806,11409399883),(807,3186983),(808,3186987),(811,3350827),(812,2398346971951317467174),(813,2548015),(814,3481903),(816,34155991687194967395319822),(817,14315123807345938333762),(818,4612231005115496538168),(819,8412728729038313152706),(820,1008918480274292890),(821,56523849616824347482513439),(824,3547447),(825,86871217618974),(831,4169432579004432842769),(832,2908499),(833,120960708993171),(834,14942313105852063088706),(835,126453636218982),(837,15052993570294320398402),(841,1040450275608510671),(844,123709354033359),(846,3187027),(847,931039717331005828323848421448),(848,131951194357872),(850,133603213631627),(851,13577312604388730609711),(853,3514711),(855,16175087821),(858,114363102503110),(861,309521583996816496009782427728),(868,1026937276897755330),(877,1094477525197996179),(879,1026919683100868776),(880,968361341193633816),(882,34154552733074675485499430),(886,27112915043),(888,15532703509395867631641),(889,1441187618846343197),(890,1288072926217846801),(892,1585335794821365789),(893,123708615418003),(895,4464630027627306311705),(898,13023667059206975119382),(899,8486322025807343861928),(903,1094493471136735379),(918,83572682735640),(926,963870386016215063),(936,34155733486838173420216342),(949,927843788423290895),(969,8892357580805304344770),(970,11806425149669825175577),(972,100065357152310),(974,102264380407866),(976,105562915291200),(978,2914918868503522131982),(981,113259496685646),(982,98967590600828),(983,8855365002463449587776),(984,7822338331541016559754),(985,1012721393541574235948121702410),(987,123617277192009961460531234),(989,1026942224498704541),(990,1017924578943811722),(994,1085485721589465289),(997,131956563632275),(999,74962367014717751138255046),(1001,1094493471136538771),(1002,134706416558269),(1004,596756014607177867081553363110),(1006,247605539200120032794440384522),(1013,69518842685763405895426071),(1026,8265105217604838694970),(1050,1753174),(1052,15168053418),(1056,2951834876848101343246),(1074,968376736504078478),(1075,120960171851915),(1076,873796745477447818),(1077,1089988770118492299),(1106,133605160050886),(1107,39881383564149585715570954143646531598),(1108,1639378441399271468),(1109,864786795631353905),(1110,12322934001327489499206),(1111,1026942225639678146),(1113,3579064711051689263152),(1115,3383655),(1116,3383583),(1117,2629919),(1119,9150621011627119288416),(1120,3088695),(1121,124258371461259),(1122,783720354011021455),(1123,103366643605651),(1124,3547457),(1126,2941215),(1127,34154552728566677006180377),(1128,3449209),(1129,4464634531777360658488),(1130,1026919682631073959),(1132,3383599),(1133,3088671),(1134,118209782210715),(1135,4464634536726975152184),(1136,36574175471427284128686105),(1137,68917073721256964645314754),(1138,6973639411135840378894),(1139,2892063),(1141,34155733468823774910734358),(1143,157786428866640),(1144,36573843430029008950460454),(1145,36574286196931022469922886),(1146,8855148803293056737310),(1148,12483739702),(1149,3481959),(1150,12483493912),(1151,14765670607),(1152,74962256293719262832951494),(1153,133605428486346),(1155,10588822942266880737311),(1156,8412670175645416308881),(1157,1094475876802961555),(1159,102815008669719),(1160,102816082608270),(1161,11142297321521979711530),(1162,1585333595798208599),(1163,113812541137055),(1164,1094478076094898346),(1165,1441214007528063023),(1166,1734183115005848895502),(1167,134156727894231),(1168,31133418919791602235465750),(1169,133605830647955),(1170,108205613165563492789141574),(1171,1585329197751664657),(1172,133605428027539),(1173,1094481374629748874),(1175,11437526296992653131814),(1177,136355885252793),(1178,106691504047167206748184593),(1180,1288059732078305294),(1181,131956563747018),(1183,1013396787307986972),(1184,1771099121151404851214),(1185,74962256293718161173700783),(1186,2398346971950243561486),(1187,117657543196758),(1188,1085463729074946190),(1189,3514721),(1190,4543735167950094162212434165039134),(1191,176478126571600),(1193,3481935),(1194,3514703),(1195,24181431311148993462222862),(1196,157786428899408),(1198,9799024764),(1199,8412728729037776216258),(1200,1040449725382910154),(1201,194068164870192),(1202,878304192523108507),(1203,1802435),(1204,3383607),(1205,2629943),(1206,2398324453952576495638),(1207,2810167),(1208,23878351220449002249248790),(1209,3449175),(1210,2810143),(1211,3247018808625449877526),(1212,3383639),(1213,3088727),(1214,7158183480145871061130),(1215,1292563332980850710),(1217,963870386419859479),(1218,1040432131183337622),(1219,9150593984536427307062),(1220,2892119),(1222,1597626),(1223,8782530970267750569991162705494047),(1224,16309330098),(1225,74962256293718161173397642),(1227,102815008735374),(1228,118761685434515),(1232,842269348257251467),(1233,14430003350),(1234,129755929600175),(1236,932341340804694166),(1237,133603213631635),(1238,133606502359210),(1239,2398346971951317434382),(1240,3383631),(1241,3579064711052628934670),(1242,2744607),(1243,1017916331868397722),(1244,2941271),(1246,3247018808625449869326),(1247,119311374598343),(1248,120960373612683),(1249,1040432130981970062),(1250,85766269542459),(1251,7637794315864481456267),(1253,15503745190),(1254,2398328957551734079502),(1255,1035927981598785678),(1256,103916131229846),(1257,842269899086766219),(1258,102265185525790),(1259,842274297670213779),(1260,3481969),(1261,12214755382),(1262,13557538989),(1263,131957301846188),(1264,1441187618644942865),(1266,7158183480145334190231),(1267,995401083450196140),(1269,102816753819802),(1270,1116998272919207993),(1271,16624574905800796888285198),(1273,2398346971400487780369),(1274,1693488165703065656),(1275,13872496542762679066649),(1276,1612380482732572742),(1277,2398346971951317467150),(1278,15168037003),(1279,120960373448863),(1280,1117015867454570701),(1281,13208332681418425950255),(1282,9150512868060786516039),(1283,15167873163),(1284,13893157006),(1285,15167774859),(1286,36574175471417387584520209),(1287,9150449851754554531870),(1288,118211057508499),(1289,34154552728568326877552662),(1290,2398346976349900914710),(1291,120960373448851),(1292,103915594293390),(1293,95662813470735),(1295,102816283967647),(1296,1597594),(1298,131956563632332),(1299,14094557338),(1301,9799024755),(1302,4612122915974116933661),(1303,972895730905194646),(1304,1013428127551529110),(1305,133605092835482),(1306,3449191),(1307,1040449725315760270),(1308,15101173914),(1309,14765605011),(1310,15101214925),(1311,8412710711340798935190),(1312,936862535503962271),(1313,1094478076094660755),(1314,14094540954),(1316,8412728726839155589314),(1317,8523422700980447428758),(1318,1026944424931295426),(1320,133605092466827),(1323,34156139337732942140547119),(1324,133605160050838),(1326,133605831123098),(1327,13960339654),(1328,12618009843415447429145),(1329,1585320401323089945),(1330,118211594494102),(1332,8153897778124068962326),(1333,1288077324264357913),(1334,1121499123901980838),(1336,127007620407462),(1338,2066283061724846407694),(1339,1441220604597829661),(1340,103366643826847),(1341,1022428728394137754),(1344,3579064714900986707990),(1345,134702725243050),(1346,3579064711049407315982),(1347,1288061931101593622),(1349,1040449725517127830),(1350,114363102093451),(1351,932325396946477086),(1352,1099011914909311159),(1354,133603750527158),(1355,1589814654229102662),(1356,3579064711052628934726),(1358,2066283061724846440470),(1359,1585329197751697487),(1361,3247018815222519611406),(1362,13577312604388730871887),(1363,118211593429015),(1366,122408351372412926619615298),(1367,103366643654795),(1368,1585335794821431325),(1369,13893132430),(1370,1040428282691272873),(1372,235860076011608),(1373,11437787561850562945079),(1375,1288077325875011598),(1376,1012721393541574235948121825294),(1378,14094123101),(1379,103366643761299),(1380,1589832798117167152),(1382,4612122915974116999197),(1384,4169401058206027432006),(1385,7674777879852000403510),(1386,7158160953350030549130),(1387,7453178213453494149142),(1388,133606166577322),(1389,15906521293),(1390,1585329197751697425),(1391,1288077325875011610),(1392,120960172122269),(1393,13208413754460270772294),(1394,100617193595030),(1395,1950120765420929071),(1396,9150548933144977547322),(1397,1121523315976364201),(1398,157794482004060),(1400,66494720499940390758244366),(1401,1116992773347090489),(1402,1117026313418997970),(1403,120959836577951),(1404,1121529911972389045),(1405,14765670605),(1406,1026935627428520075),(1407,4665464298171224442130085615886358),(1408,571996609764109550677863374870),(1409,9150454359204419666040),(1412,127243907144476693860114454),(1413,2951834874649078087697),(1415,115462278439051),(1416,1085463728873414795),(1420,1040445877025063113),(1421,1950152650117210126),(1422,118208171499662),(1423,102816283877515),(1424,7626953570371634206016490371997718),(1425,132506319446221),(1429,1589819052812550214),(1430,864795044317855900),(1431,1094507216106086601),(1432,9150679562278284198098),(1434,103375628089503363965288518),(1435,864795044317896860),(1436,1585329197751664719),(1437,873799495061749898),(1438,6899906535768877908119),(1439,3579082729848245289016),(1440,106664641618058),(1442,14094393483),(1443,8929066404873044705419),(1444,14765482123),(1446,1085494515534741673),(1448,8412647653798116016270),(1450,15168405643),(1451,14765252747),(1452,127008761258150),(1453,8929066404872709161106),(1454,188030850195478),(1455,3579082725447916797974),(1456,8966135548799832473746),(1458,36574175471427284195794969),(1459,133605092442251),(1461,1080988169074720955),(1462,8560329705972183711912),(1463,571997215260455925765106925736),(1464,827009236169709322316370542671),(1465,13577366650333038239821),(1466,1035946125889749142),(1467,9187505488733838868674),(1469,7600927832817521107022),(1470,100949106403997718168330257),(1471,711647914283884559),(1472,224305472954378),(1474,133605831139506),(1476,6936818032266620067982),(1477,8929070911221921120426),(1478,133605831139509),(1479,557129238521819793298523873311),(1481,873801144329461898),(1482,8782530966338704686193726175043598),(1483,74962256293718160435380270),(1484,133605830877331),(1486,8966135551548611543186),(1487,2914797255920890142742),(1488,103366643761311),(1489,460569009612024922585177374778),(1490,1040432681274695830),(1491,873794544776364170),(1492,131957301944492),(1494,1040455773166624934),(1495,3579082724901046837265),(1496,15168299178),(1497,11031603344631304355874),(1499,4464634536726975143992),(1500,8744666513181148037259),(1501,1080988167933608090),(1502,1040450275608436886),(1503,133053793386560),(1504,116009148244110),(1505,1117026313418735794),(1506,3579082724898160984081),(1508,564557181948514960797456326795),(1510,8486511180284925698087),(1512,13825065019),(1513,8966162581944348033224),(1514,927828394320977935),(1515,12322888959833724805134),(1516,13577312602188029493265),(1518,31133086873890275574669337),(1520,945838393240854617),(1521,1008923972597653593),(1523,15033909344),(1524,132506319282349),(1525,3209985700644520189966),(1526,12322934001327489499150),(1527,131956563591322),(1528,7600923336362504347663),(1530,564559297937638673671957897362),(1531,1026934527514329230),(1532,8412526042313250930856),(1533,7158129430352400441490),(1535,1012731670813146649329471389730),(1536,927820696397815889),(1537,810742502202261534),(1538,864790096045736000),(1539,1117026313418776754),(1540,7084337941660231131200),(1541,111063292403859),(1542,1040455773099507878),(1543,8486466157489234174016),(1544,133606233923750),(1545,1080977166776803345),(1546,101716571013289),(1547,842269349196808334),(1548,1040432681274704047),(1549,8966153565948462940307),(1550,968374535870103690),(1551,846779545692659855),(1553,62266099893248066636087434),(1556,8486321976872633163830),(1557,124258371461295),(1558,65289927304997659861041304),(1560,1040432681274703918),(1561,132506319184045),(1562,14765236363),(1565,16643981371),(1566,106394622638975222121504855),(1567,26599578134329822517215302),(1569,120960373448861),(1570,16644522104),(1572,34155733428288628411514894),(1573,113643491624268673533354039),(1574,16107069552),(1575,31133086873891927057096778),(1576,1035941172315086919),(1577,255041945181199821217651351566),(1578,12483543070),(1579,9150666051479267508390),(1580,1117019159747502185),(1581,16643981427),(1582,827011653689239581708784320526),(1583,131956563345578),(1584,2271889873847502041422045460684834),(1585,1116991675178483832),(1586,1035945575932084363),(1587,96768768712870),(1588,842273747377537171),(1589,1932106369059225679),(1590,9150675030637351862389),(1591,124806650757288),(1592,8412557571359201657000),(1593,123708011151376),(1595,873801694353686703),(1596,601708380740051380517559926978),(1597,123615100178952994481725446),(1598,120959836577949),(1599,68915671624569631903293594),(1600,1085463728873414798),(1602,74961665921321318558793817),(1603,103366957998188231465033759),(1605,8338770595064094867594),(1606,569510452266649154075951882262),(1608,8855148803289835233310),(1611,1117026311270973578),(1612,1040432681274720431),(1613,10335526995),(1615,9150593984536695742522),(1616,968376736571383955),(1617,1040437628540108969),(1618,7158178970498392998043),(1620,15503441950),(1621,1040437629345456297),(1622,8375664084311025746090),(1623,1121521114201645228),(1624,133605092581515),(1625,279803768724178321057532600345),(1626,1026919682631098536),(1627,8486430115490425069607),(1628,74962366929137810325889171),(1629,111225640025575109828288529),(1630,7896044219949998620695),(1631,1035926881885814886),(1632,1085463728604979342),(1633,9150620988537844391975),(1634,1094500068206264470),(1636,12322780866295170981919),(1638,11437373169657520111647),(1640,7932973744041330139274),(1641,2066283055127776673814),(1642,8855364983771751915550),(1643,68613513974664914764382374),(1644,1441214007528095791),(1645,7121262954456024277138),(1646,8265069173412978876431),(1647,2914801762269296582678),(1648,1288072927291629590),(1650,2398328957001978265617),(1651,16644989123),(1652,11807033199947460124720),(1653,15436873824),(1654,118761685672083),(1656,927827290380312637),(1657,8855256894083166642233),(1659,133605830910099),(1660,8486322008206566809616),(1661,131956563345451),(1663,124807120380050),(1668,10551893424772149927961),(1669,873801143792525458),(1670,932341891634380939),(1671,510089935987702996093879148688),(1672,14765645971),(1673,1094501717407023270),(1675,15436570763),(1676,8855473083357954695207),(1678,132505044361386),(1679,16174915754),(1680,13577312602188029632529),(1681,767579348133044891700750114838),(1682,68915745429563624255717533),(1683,1771099123350428106766),(1685,20106845326120700079711506580979965986),(1686,129755929501869),(1687,13557440685),(1688,1441218405574606903),(1689,6973711533059362496566),(1690,5276061572045281157142),(1691,8412557571358597644445),(1692,31133049957884130555584526),(1693,7084391996402779259034),(1694,2398324453952576544793),(1696,594269252609454745176567570470),(1697,12550758446),(1698,102815478431790),(1699,7158129427602614665262),(1700,3209985700644520189978),(1701,932341341543014539),(1702,2398346971400487747601),(1703,23878351220449002249248793),(1704,111062084108426),(1705,31132754692872166214721561),(1706,108202661326189092844003375),(1707,842268248410013742),(1708,1602473784304346536324238242103311),(1709,7084391993653597536410),(1710,102814740267132),(1712,36572920876629999223037977),(1713,1067458677488115868),(1714,10604142622),(1716,31133049944370582357532694),(1717,16644980856),(1718,96218878451854),(1719,34155364430346315352104985),(1720,10201489432),(1721,133051108532248),(1722,10551929466763308425241),(1723,16241590296),(1724,824254950418817166),(1725,98967590600819),(1726,8892357563211104788625),(1727,15369650290),(1728,2914878330610391531537),(1729,9150404794861318774800),(1730,15839084683),(1731,1080949679992610877),(1733,15033327712),(1734,64986920965243517267132554),(1735,36573585126071831024336951),(1736,96768432914478),(1737,100616455241785),(1738,130872972157190267312922638),(1739,11843201539279130247199),(1740,26296534905579585715617823),(1742,11806997156850951454767),(1744,31131869222130632009891854),(1746,6973711525362110013470),(1747,9150512907648506642489),(1748,1540347076876484630),(1749,93698687838172068329078806),(1752,7600896314764337471503),(1753,13825949774),(1754,102266662387880),(1756,1982650),(1757,13624483986),(1759,1292580927314640918),(1760,31132754688364718296653846),(1761,8855473096552094556231),(1762,12886425664),(1763,9150422813660022513722),(1764,133606166577325),(1765,1116976278793887833),(1766,1288072926217814033),(1767,1508749307958968337),(1768,34155069282443883503075345),(1769,13825368142),(1770,123314123386405014953541657),(1771,1116978477548707933),(1772,96218878623889),(1773,927827291655610446),(1775,1080949679992873053),(1776,133053390454808),(1777,963853891463290969),(1779,1855545175393804336),(1780,3210102802481504575502),(1781,9150422813657874776121),(1782,1771099123350428106769),(1783,100952906554882888905129998),(1784,133055672631453),(1785,102816082632846),(1788,11806479219254303776797),(1791,62569069307998211073687698),(1795,1040455772025577647),(1796,1094498968694907027),(1797,7932964730244871307328),(1798,58035413017002614572941454),(1799,282270278373169389826809610246),(1801,1117016410699268112),(1802,1288125156241432598),(1803,1360182748199043086),(1804,7084369463005371957271),(1805,864776350740856896),(1806,16241942714),(1808,10552357352159087607822),(1809,123314123386405015691821122),(1810,968389930576674995),(1811,1585320400987488281),(1812,102266796138550),(1814,2914878330060702867487),(1816,4169319980767008645151),(1819,93469629595694),(1825,9150666030035837517881),(1826,11806997176648268120112),(1827,1080969472007086127),(1828,8855364983772758269967),(1829,2914918868504595914774),(1830,102265050898493),(1832,26297162157928486757777430),(1834,846820506821127387566534443087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576148 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e92099c21b1959 0x21c04581c119ae 0x6c6dc841903f6 0x181c00d8db9096e) (w 0x36e2043c08510f2 0x21c284801b0832 0x6e04288790c0e 0x96c64c829f1809)) (q (w 0x13441187d9169a 0xc4a042c1c1046e 0x70411b8c990266 0x31c410d82bc810f) (w 0x206411b882303be 0x22e02681fb0382 0x10246e689b50665 0x2cec0338bc90e2a))) (q (q (w 0x1de40458ba50176 0x9fc6ff8c091036 0x70448888231032 0x1340fd8085104e) (w 0x28c50387a0810b 0x2144c283d1010e 0x386a042c04d03f6 0x163c136408b8066)) (q (w 0x8dc02685671a5e 0x19c64c8c150382 0x1343d089c3006e 0x289c044807a8267) (w 0x4cc00480e1014e 0x7044e182370116 0x1352044c985009a 0x36345138c0d0ac2)))) (q (q (q (w 0x1e8405180a70382 0x2614044881903fa 0x78c0f84089809a 0x7040268c19046e) (w 0x85410e8c048117 0x304413c808b03c2 0x2240e0804d1046 0x1343e38085177e)) (q (w 0x306413c8378810b 0x11cc51e40899932 0x1d0c39c8a490d6a 0x1ce439d84110e76) (w 0x31e2045c4a50e86 0xf9c3a187390956 0x2cc2045cd770116 0x1d0c6b987cf08e6))) (q (q (w 0x22c25284ab095a 0xc62045c74d0c0e 0x7e40ad89e51c1a 0x4ce4d080710246) (w 0x22c39687d31aed 0x4ce39c8133026f 0x2dc20eeca3316b5 0x10240ee8d950d36)) (q (w 0x53c03980350e76 0x1cd41268051006e 0x7720a7c1230012 0x1141f541dd8012) (w 0xefc39d840900ae 0x1d0439581dd0766 0x181c3a38735049a 0x53c43281ff0e4e))))) (q (q (q (q (w 0x48c0b2870902b6 0x22c099872f026e 0x3782022c6070e8e 0x4ce092804516ce) (w 0x4cc3708a591bc1 0xbba022c08b008a 0x9040fd8b45194a 0x19d466c8345002e)) (q (w 0x296405d81431172 0x1d1c0458739087e 0x11439487350c0e 0x1cb2099cd7711fa) (w 0x4de38782810c62 0x5c09b8c2d07a1 0x2ec1d9873b1c96 0x29345198381070e))) (q (q (w 0x1d0c452843f14b2 0x23f402287290e72 0x4cc6bb808b0202 0xcbc2728726808b) (w 0x11639a874d008a 0x11439c809f1aed 0x13c2022c60b0116 0x2e1400d408b952e)) (q (w 0x4de178809e8267 0x53e391805510c1 0x1c6c43b810b10a9 0x154c3e888750fda) (w 0x7a430e8daa83bb 0x6d40a3891d0c76 0x21dc29b846683c7 0x7c643d8bcd10ea)))) (q (q (q (w 0x1fd20fcc8eb1b85 0x2a02101c747018e 0x111a104c385080e 0x229a10ec1271816) (w 0x2f3438d80d300a6 0x734117425d8fda 0x18ec30e81ad199a 0x11a0d6c63d0cba)) (q (w 0xf9c3fa871f00ae 0x260c0608044808f 0x98620e83f6839b 0x1684131c5b10035) (w 0x1dd2136c42d0a06 0x11c42e428f82ce 0x42e204810a808f 0x49c3c7429190c6))) (q (q (w 0x1e3a14ac1010286 0xa7e0288077028e 0x19d445c82950631 0x90463183450542) (w 0x20ac18d823b1432 0x90469142959606 0x18ec09489450c3a 0x1dc14f80130f1e)) (q (w 0x1fe414a805100ea 0x94581882b0636 0x4a41544295862e 0xb0c18c4295852a) (w 0x4c09486db033e 0x34c14a429f9a96 0x1e3c3838a8b10de 0x318c3fc89a90436)))))) (q (q (q (q (q (w 0x126c13f8b41015a 0x240948ac70632 0x66214ac29f109a 0xc5c631821b1a1a) (w 0xa5414f884d0936 0x21ba14ac2950552 0x374414fc0d31466 0xde4391882b1136)) (q (w 0x8dc033803717ea 0xa54430884d047e 0xc5c18d83190db6 0x222c24d826b0f1e) (w 0x3732033c1970ff2 0x9bc430829f12fe 0x126c135878f0632 0xdc0d587f91116))) (q (q (w 0x75c4e987230476 0xa540338197038e 0x35ac42683191256 0x19c2838d6a80cf) (w 0x126c63189b703f6 0x30446b541c783f6 0x19c55a81bd03c2 0x4a033c1fb038e)) (q (w 0x71e03380330252 0x27ba11dcc1b0035 0x61e0c281870306 0xa564078ae31019) (w 0x373214fc25b18cd 0x6a150c40712b2 0x18c41842a9935a 0x10fc00d42ab8efa)))) (q (q (q (w 0x9e613c801a857b 0x6a13dc27b0035 0x16bc00d42e18b5a 0xe26283801a8667) (w 0x6a1cec5970b8d 0x165c14443bb9256 0xf2e21a801a8513 0x6a1e9c4390035)) (q (w 0x110c00d43ed888a 0xa06140801a882f 0x6a142c2850035 0x28cc00d42838506) (w 0x107e2cb8508883b 0x6a212ca5d0035 0x2be400d443595ea 0x10fe598801a8873))) (q (q (w 0x6a221cb2f0035 0x1c3c00d4445914a 0x106e20d801a88a3 0x6a0e4c1c90035) (w 0x2e7400d436b86d6 0x11a65c6801a88cf 0x1f52239c597168d 0x290c00d44778b2e)) (q (w 0x1266603801a88fb 0x6a24fcbc30035 0x247c00d44a597a6 0x12ae2cb8c6c8953) (w 0x6a256ca910035 0x339c00d44b79232 0x12ee5b0801a8973 0x6a25fccb10035))))) (q (q (q (q (w 0xe8c00d44c78b8a 0x132e662801a8747 0x6a266c9ab0035 0x2b6400d44d999ee) (w 0x13be485801a89bf 0x6a278c5971715 0x165c6dc44f99b92 0x141e63c801a89ff)) (q (w 0x6a1d8c5970761 0x32e400d41938326 0x14965cc801a8a13 0x6a296cc970035) (w 0x240c00d452f9246 0x150654a801a8a7b 0x21aa2a6c9290035 0x165c6f8454f8b2e))) (q (q (w 0x65e0cb801a8aab 0xfd22aecc110035 0xa9c00d43f58b2e 0x11d623a801a854f) (w 0x2d6a0ecc1d90035 0x264400d45658b2e 0x111e2cb84468ad3 0x6a04fc09f0035)) (q (w 0x382400d457194a2 0x15e62cb8e1c8ae7 0x6a11cc2390035 0x19400d42f185e2) (w 0x115e22b801a80cb 0x6a177c2ef0035 0x1a9400d425584aa 0x163652c801a8b03)))) (q (q (q (w 0x752129c2530035 0xeac00d41d58b2e 0x74e2cb81d28757 0x6a161c5970585) (w 0x344c00d40898112 0x109e213801a8b23 0x87209bc1370035 0xafc00d421d8b2e)) (q (w 0xafe4558e168037 0x10622cbcd830e29 0x48c5fd819104ca 0x16860f281fb023e) (w 0x9ac655841f05dd 0x79412b851318de 0x9ae0fd85a10936 0xbba2d0cdcb10f9))) (q (q (w 0x168e0fd81e50aca 0x291427d843709d5 0x2e221bc6830276 0x3ec2308139055a) (w 0x11f420b847f015e 0x1e62057c0e3050a 0x31a400e40b9983a 0x10da05cc1270172)) (q (w 0x38c1e88543015a 0x2e415885a3024e 0x35fc22940b9824e 0x11cc4d0800d057a) (w 0x2e609380b90b92 0x3ee09084411495 0x4e603881fd139d 0x1e2c3c188f50b0d))))))) (q (q (q (q (q (q (w 0x5264bf8148855b 0xe6e2c3839b0b09 0x10de6ba849111dd 0x73e3f189ed039d) (w 0x373a229c1710e21 0xecc15e83eb1306 0x276c2728c7d1886 0x56c3ba805511f2)) (q (w 0x5b430387f50812 0x11861c4841880ab 0x139402a8ae10fd1 0x198202ac45311f2) (w 0x6be124853b035e 0x1c1a124c24b18a5 0x132a0f7c19d03de 0x119c099852f014a))) (q (q (w 0xaf45a2879888a7 0x1fc42298133050a 0xe9422f86c888cf 0x2a4242858d0666) (w 0x133c01d87990146 0xaf43f887e70a7a 0x23e420d8cfe874b 0xe94233843d083a)) (q (w 0x1aec3f9443d8fe2 0x101426b87fb05e2 0x1fa43f386670fda 0x1fc41d28373090e) (w 0x1fd421e84b10ff2 0x9c30481ce887b 0x2ec3988143028e 0xf5c2658b770966)))) (q (q (q (w 0x1f943cb87ef0992 0x1afc31786411192 0x1fc433387ed09e6 0xe9426b84870fce) (w 0x73e21e801d0eea 0x73c20d8b0f0321 0x73e23382bd11f2 0x64405d80e31c41)) (q (w 0x119c26483bf0996 0x1fb427986bf0c82 0x121c3f387f10cce 0x1440e783a509ae) (w 0x644090877487af 0x10740808a8d028a 0x119c106805107ae 0x13cc35f8641115e))) (q (q (w 0x1f9c3f886670fda 0x73c1d284d7090e 0xff45af8774839f 0x4043cc8ad3024a) (w 0x29343f68a27060a 0xaf43f887e70392 0x163405d83a509ae 0x2d1447c41c9839e)) (q (w 0x73c2c680a30f32 0xbbc47c420d857a 0x38c3ba8e4b0f86 0x10741d983c30322) (w 0xe0423387e7041a 0x73c2c680bb088a 0x1a7a0e4c1c90fd2 0x145429541cf8daa))))) (q (q (q (q (w 0x48c239420d86ee 0xf5e289820c874b 0x2dba21ec58b10a9 0xf5c17a82eb195e) (w 0x2b1c11a8b8888bf 0x47c24d4467823e 0xe9441c8ba718de 0x245c0fd84151be6)) (q (w 0x96468543a580ee 0x7044e189c715aa 0xe961d28077122e 0x2684076c15f01d9) (w 0x244423380ea88fb 0x11f4132834f03ca 0x83220ac415009a 0xe946558bf918de))) (q (q (w 0x307a106c34f0662 0x8341358c0d046a 0x1792106c3a5082a 0xe3c3068375073a) (w 0x784059815b137e 0x126c6ad8c6f06f2 0x64408f8cad07a2 0x1c41d283d7181a)) (q (w 0x2ce0fd820d046e 0x78611981e518ed 0x34940f28d0f1ab5 0x8d411983d703c2) (w 0xe9403580b3037a 0x49c6ad40b3841a 0x48c0f28ba6837b 0xcdc0de41e1823e)))) (q (q (q (w 0x6a415787428467 0x37cc60284ab18c6 0x8cc19d815b02aa 0x4440e942338636) (w 0x83405981bd0466 0x23540f0849a8223 0xf5c0fd89111be6 0x2ce00b80b3074a)) (q (w 0x6f609081250f39 0x74e72683251059 0x7b20f0c5f31b1d 0x180c251420d8416) (w 0x8ce0d281a1034e 0x6940d381a11af5 0x144c28c84a904d7 0x6d42ae8880855f))) (q (q (w 0x87c49780170356 0x35ec4b4856904de 0x14542898d310cea 0x6940d08c050a2e) (w 0x18c42c4325834e 0x87c1de8beb002e 0x144c6bd856904de 0x69c0d281a10a2e)) (q (w 0x139463e815b1806 0x1eb4192832f0ec6 0x8cc301888b0136 0xabc3248c050562) (w 0x8ce0d081a7034a 0x14642898d7b0959 0x1fc40d081a7034a 0x69c0d08db50466)))))) (q (q (q (q (q (w 0x243c3c34233834a 0xe1402880631ca2 0x32fc1268c53036a 0x10b43f88017080a) (w 0x2164252864904de 0x15a46bf84ad043e 0x35ec04d8a250952 0xdec28c83770a26)) (q (w 0x68460285170a2a 0x8cc43981a5034e 0x27f45b642af910a 0x2b43d8809b095a) (w 0x6841bb85691afe 0x20f41be837b0a32 0x69c6bd85130a2a 0x11aa192c1a50342))) (q (q (w 0x222c642892f12de 0x216430081b5070a 0x87c1a98649002e 0x26c25687f10952) (w 0x15a46bf826f085a 0xabc1928cbf04d6 0x301428b85190a26 0x8cc0d281a70342)) (q (w 0x10146278cbe8137 0x321442c83d70766 0x38941a985630c92 0x35ec2b48d7f085a) (w 0x13428b85130c0a 0x6940d084ed0136 0x26c3048885034e 0x68430588728343)))) (q (q (q (w 0x13944b3409b8136 0x6341b841a192ca 0x29c1b28073034b 0x8ce0b6874e834f) (w 0xd22135c97b0bb1 0x29c07742af8482 0x2f8c45140ef804a 0x74c72687fc864b)) (q (w 0x51c64882ac83a7 0x1afc35c864113b2 0x15b40d588a709ea 0x13442b38a7109ae) (w 0xd457e841f002e 0xef42de812d0066 0x297c1fe8a0900a2 0x6346a8412d8136))) (q (q (w 0x297c1d48909025a 0x2ec15e8433077a 0x3bc23c80a706ca 0x10441fc412d8136) (w 0xab604d83650866 0x297a198c60701d5 0x15aa1a4c0ef08f2 0x6340c8834907e2)) (q (w 0x11e450480a706ca 0xd94471434981de 0xd2423c80f50136 0xab207ac0ef025a) (w 0x4b41a480f500ea 0x2fda077c0ef08f2 0x3bc0d3809b06ca 0x3d409281a481eb))))) (q (q (q (q (w 0x3be07780a706ca 0xc9207ac04d19b5 0x4b62ea85d90b6a 0x12ca0d3c09b06fd) (w 0x26c28242ad8136 0xd3e04d84108693 0x24021a9c09b1491 0x26c21f43778136)) (q (w 0x3e04d800e86f7 0x22ba1bec09b16ed 0x26c3dd437f8136 0xe9604d8b50873b) (w 0x292a1ebc09b0dbd 0x26c4af43f18136 0x104604d879287f3 0x31fa20ac09b18e1))) (q (q (w 0x26c51f443f8136 0x11f604d84ca88cf 0x141a251c09b1969 0x26c1d444a58136) (w 0x12ae04d8d7c8753 0x6a2256c09b1499 0x26c69b41a98136 0x12ce04d8d248963)) (q (w 0x242210ac09b0429 0x26c2de44c98136 0x13ee04d88d48997 0x16e2282c09b0fb1) (w 0x26c1bc45078136 0x144e04d8bf686f3 0x1302178c09b05e1 0x26c14544c18136)))) (q (q (q (w 0x4de04d81368517 0x3ea044c09b0111 0x26c22940fb8136 0x26e04d866688a7) (w 0xd0a098c0c70261 0x180450745158bf2 0x1e2c33a82b10a2a 0x1e3a28ac779049a)) (q (w 0x1e0448a85178c02 0x1466126878b0d66 0x146415e80c9144d 0x121c125870d0232) (w 0x9343c586b309e6 0x2ffc34540c98efe 0x91c3808675067e 0xcfc24b8516867f))) (q (q (w 0x13cc1cc80c907fe 0x1e143b7851509ea 0x9343c586b30ef6 0x34c5ae40c98ef2) (w 0x3bc269433f9066 0xdf61be83998d26 0x212a269c5e90ffd 0x118c09b45158c02)) (q (w 0x110c35784a9034e 0x179c42741378712 0x157455d82e08887 0x312c2eb85350b66) (w 0x1ab44bc86710dde 0x20dc16b848f08d6 0x180430388171096 0xe241ae83590c12)))))))) (q (q (q (q (q (q (q (w 0x118e1ab81371066 0x12a639b8161106d 0x134a231c44308c5 0x163406c850b168a) (w 0x121c2508737057a 0x181c41b86011096 0x101c38b4517909e 0x126c2ca808b0956)) (q (w 0x15842ad882f0632 0x107451383a3086a 0x135c1ce84e7098e 0xd6c1ac8c43023a) (w 0x1d6c26982bd06ae 0x180428b884f159a 0x181c41b8609102e 0xd041e087c88117))) (q (q (w 0x17cc0d581b50ffe 0xd7c1ac85230bd2 0x232447d86ef0bae 0x11ac35686a912f2) (w 0x179c0458833091e 0x212c41b884f05ae 0x18243008607102e 0x118c41f835d06b2)) (q (w 0x14408085128117 0xd5c1ac8de90286 0x1ab432080d306ba 0xd063bd80d316ba) (w 0xe763ff85e9109d 0xd261a480bb16bd 0x1ffa1d1c00b1095 0xd6450143c18bd6)))) (q (q (q (w 0xe64417446386be 0xd6c1ac8cc9067e 0x118c41f89791362 0x49c28944ab916e) (w 0x180c41b88ad105e 0x188c4aa822f00a2 0x6d423186cf0d9a 0x1f241ab835b06b2)) (q (w 0x142a263c08b1086 0x49c5dd84d903fe 0x22c263883f0712 0x18c2028956898f) (w 0x2eec28981e9105e 0x139e421835706b6 0x37e424384ab0ce9 0x139c08e875b145a))) (q (q (w 0x210c1268603106e 0x12ae1c4884f0116 0x70c040838d1065 0x12ac0288a0b1bd2) (w 0x205c158835d06b2 0x110c3e483890ef6 0x205c1268443098e 0x20604588430f92)) (q (w 0xb3c16982070fb9 0x188c4898347068a 0x20fc23186cf1192 0x143d1883b0102) (w 0x210c40b824d0602 0x1b3a002c7c90116 0xd7c1ac8ae315ce 0x20616b808b1086))))) (q (q (q (q (w 0x17542c285ef109d 0xd16425808b1086 0x6ac0ce8cfb0455 0xd1429a855d16da) (w 0x19ec46c88d113b2 0xe241a386750cf2 0x212c16b8081107e 0x205c12682b1000a)) (q (w 0x110c3e4808b1086 0x106c587850a800b 0x213c2f383bd057a 0x1f2c265850a8103) (w 0x23ec231883f0712 0xd64247846b0d52 0x20da1a2c08b06ba 0x212c1a2838d8c16))) (q (q (w 0x179c04088330c0a 0x20600287c9109e 0x30fc24786051095 0xd741ad8359080a) (w 0x2044178833071a 0xd16002808b1086 0xe245a2825506f5 0x1a5451a8463107e)) (q (w 0xaf43058837115a 0xd64302884f0bce 0xd14045884306b6 0x1f240028081105e) (w 0x123c254877a800b 0xd64235833f02d2 0x1302040c83306ba 0x141ce42558712)))) (q (q (q (w 0xd741ac831e800b 0x142c05185c2863f 0xd5c1ce807f05de 0x17721a2c0050562) (w 0xeec05583331506 0x1fc0fd82ef0a16 0x1fe00282b106ae 0xccc2d988f30745)) (q (w 0x20fc1af83590152 0x1fc243808b1086 0x105c5138417068a 0x2b6c163850a80ff) (w 0xd14145807f057a 0x144a03fc00506ae 0x2a6002807706ae 0x212c57189b90101))) (q (q (w 0x210c1af83590016 0x20fc05481270116 0x1fc419834100fe 0x141de8c2a80ff) (w 0x1fe03f841f0782 0xcfc040c1650ef5 0x1b3c46482128153 0x205c42582d715c6)) (q (w 0xd5c1ac860b0c06 0x14045884306be 0xacc10940ab907e 0x181402888171892) (w 0x1dec00283571222 0xd6c456869b1192 0x6ac1ac808b1086 0x28d457185231096)))))) (q (q (q (q (q (w 0x2ac41b88ad0d2a 0xd7c1ad83590172 0x22c421883f000a 0x2ae1ce807f105e) (w 0x20dc20480a90e2d 0x255435588ad07d2 0x22c421835b06b2 0x2a6055807f105e)) (q (w 0x4e4285811f05dd 0x1a544b9833f0ef6 0xd6c488805107de 0x20bc00282b106ae) (w 0x6ac055839d00fe 0xd7c05486cd0a46 0x213c2f3883f06b2 0x8e41f68a2680ff))) (q (q (w 0x22c230839c8153 0x1603f8443000a 0x1fe1c4846108a5 0x1f941c485250a15) (w 0x1604269408b800a 0x143f2884f0116 0x2ae1c489428117 0x65c25b82af17f5)) (q (w 0x17a43ff81fb099a 0x213c57186cf1192 0x181c42186031096 0x205c1af835706b2) (w 0x20fc00287e5009a 0x20438b42138116 0x162441784091992 0x22dc4aa86dd004a)))) (q (q (q (w 0xd6457185370d9a 0x93441f835f06b6 0x143f2804d102e 0x180c42540818f92) (w 0x20604582130102 0x20604086071085 0x22e00282a70fc9 0x101461f848f0745)) (q (w 0x84e1ae835b06b2 0x22c1098025105d 0x20441b80050fca 0x452045c8431066) (w 0x1494575850b0786 0x1f9415e84390712 0x2a1c3ad4115800a 0x16042b8877b0ffe))) (q (q (w 0x2dd428580bb01ce 0x143f2840d057a 0x1a6c32083e70116 0xd6c0408837115a) (w 0x22c08a83591086 0x12fc1e184de822b 0x20fc1c485250a16 0x28d408a884b15c6)) (q (w 0xd6c1ac88ad0d2a 0x20dc00287e506be 0x45604588430102 0x84e26b83fd0691) (w 0x142c0a28aed08a1 0x84c0798a8d00a2 0x135c08088dd0ef6 0x143f288ff144e))))) (q (q (q (q (w 0x22c15e8081106e 0x1dea045c115105e 0x40446e8a8d0426 0x1f941df89c1083a) (w 0xaf40408837000a 0xa2e64087c8822b 0x2f1438b87a500c6 0xd6c1ac81010066)) (q (w 0x20441b877b0116 0x1c5c725828a855f 0x107405d80370542 0xd643bd82af08fa) (w 0x22c040883706b6 0x45608a882f097e 0xa620c9c0e70325 0x45426b8c3503ce))) (q (q (w 0x143f280090326 0x103208ac50b057a 0x4542928389004a 0xbfa08ac0050fca) (w 0xd5c300854d16ae 0x22c00287e5009a 0xc7c4c489148327 0x64c26b851503cf)) (q (w 0x20cc0458081106e 0x18040454193822a 0xa662bb8d2c8517 0xa642b584c318dd) (w 0x205c205884e8533 0x123c00287e5009a 0x1f92150c31f03ce 0xb3404480050162)))) (q (q (q (w 0x454419808b0542 0x143f28081106e 0x3444226850a800b 0x143e48cc9105e) (w 0x254c35984f707fa 0xc7c26b86a912f2 0xd6c1ac848f03ce 0x64c3bd81151066)) (q (w 0x212a002c081106e 0x1622180050516 0x2061cc837f12c1 0x79464581290315) (w 0x29ac429408b93fa 0x16dc0e841158e76 0x16820c9c5d90bae 0x11ec06c838b095a))) (q (q (w 0x4a4341844107e2 0x13fa0f3c48710a2 0x1592014c5670052 0x13fc145c12b03fe) (w 0xa42a58531167a 0xf7c0d3838b0906 0x2d145a485670866 0x28ac0ff812b0786)) (q (w 0x179c243885109fe 0x5c659887c8053 0x35c43c883d1095a 0x38c5a0838b189a) (w 0x11ec3fd860101b2 0x8640f383f109ae 0x2409486830882 0x13fc1cc88630052))))))) (q (q (q (q (q (q (w 0xa624385e710a2 0x79e23c8a270721 0x179c150c44112b9 0xa424381e708f6) (w 0xe041d98e4a83cf 0x38c23d84d50f22 0x28944318a2b0882 0x121c05d81e706e6)) (q (w 0x13fc20f8419002e 0x11fa0f3c5e70052 0x179c0f382a1090e 0xa86094895c83cf) (w 0x79e2f384ff03ce 0x316a157c2d512e1 0xabc41686051ac2 0x3640718d710f22))) (q (q (w 0x110451388630176 0x119c2f384ff0252 0x1abc2f38897036a 0x11043418029083e) (w 0x33b41e842af89fe 0x28ac09482af002e 0x1fec24384ff03ce 0x4ac2b241e78bce)) (q (w 0x79c004828a855f 0x345c4ae41e789fe 0x13fc01485e70517 0xa624381e70432) (w 0x35720f3c2470c35 0xace2f384ff0252 0xb9418c80f918b5 0x37c4ae8d7103fe)))) (q (q (q (w 0xacc2f3804d105a 0x3e627f82cd1942 0x2572163c1ff0319 0x8842b3831f8786) (w 0xc5c162804d165a 0xb3465080f9058e 0x13fc15985e710a2 0x12c40df828a867f)) (q (w 0x3e416482c7067e 0x179c42882cd1942 0x2cfc43e40f989fe 0x2abc26b84e50636) (w 0x6fe026882d1692 0xbcc22080e507e1 0x179c0df80e592ba 0xacc27f80250052))) (q (q (w 0x159a014c0f9044e 0xc6427f83171ac6 0xa407281ff0786 0x89c15984ff009a) (w 0x2ea2014c5e7004a 0x2694268829913ba 0xc7c0fd849b0a86 0xacc014801718d2)) (q (w 0x1a0a014c5e709fe 0x159405281d508ce 0xa427f83190936 0xf0c27f82a10772) (w 0xa415740e58bce 0x257427f80e51422 0x13fc0728a110bce 0x3e621981a681cb))))) (q (q (q (q (w 0x179c4288a110319 0x6fe27f80e503fe 0x6ac0da8533112d 0x18c48e8e4b0702) (w 0x3344233428b8182 0x1a0c220828b0e9a 0xa43fd885112ba 0x7ec00b81ff03d2)) (q (w 0x15841dc83b309fe 0x6fc1de886301ca 0x3ec5ba40298bce 0x3940ff895d0882) (w 0x1e4427f81bf077a 0x257207dc5e70052 0x1e4407d81bf81c6 0x13fc07281ff0052))) (q (q (w 0x2e9c50d40298bce 0x39602887ab0ce6 0x37cc60b849b0351 0xef420e40fb83f6) (w 0x119c4d180f88517 0x33340138e0e81f3 0x19c456f8abf0576 0x1f9a14cc0050c82)) (q (w 0x308a150c77d157e 0x384087800902ae 0xabe1c4849e821f 0xaf404f8a3d06a5) (w 0x15744fa82e08567 0xae413781ab0712 0xb1e30e88d1056e 0x268c0d382f11779)))) (q (q (q (w 0xb841e5847e85c3 0x4ca170c9a305e2 0x268c25f847d10d2 0x10e1c482e10086) (w 0x2662170c0bb1b51 0x3ea178c0d9096a 0x2afc56f80510202 0x74614d81d085e7)) (q (w 0xec5dd429b8486 0xee0ff84df0712 0x98a18fc12907b1 0xf6400883bb14f6) (w 0x2418f83ed09aa 0xcfe46085d6863f 0x297a18fcc4d063d 0x10a17dc51305f6))) (q (q (w 0x6d4098434181c6 0x34c445d8abe868b 0xd5e06c847e8693 0x1a1acc0050915) (w 0x1430c4007800a 0xd7600287b286b7 0x198a1afc0050d09 0x14345437f800a)) (q (w 0xe36002860e8717 0x2ab21cec00518f5 0x142a443a3800a 0x436002810c8783) (w 0x2b0213ac00504e9 0x146ac43cb800a 0xf7e0028b9487a3 0x388a205c0051ba9)))))) (q (q (q (q (q (w 0x1404c4417800a 0x6600280188133 0x2f2219c005131d 0x1405b40bd800a) (w 0x1060028040816f 0x1a82002c00505f1 0xbe618f82bd168a 0x10207ac00901e9)) (q (w 0x4fc0e640418a1a 0xbfe02682fe839b 0x2f7221cc3e718b9 0x2e408844438922) (w 0x11362ab857a8223 0x5fa228ca310959 0xfdc00684c906aa 0x1d407b81250236))) (q (q (w 0x23421540f7877e 0x1d42c983f701ee 0x1d41fb8501077e 0x36fc56f408d877e) (w 0x25343c740f781a6 0x2341d2411b941e 0x1d61df800d00ea 0x1fd43f68add0e21)) (q (w 0x5c12e8782811b 0xd56006851284bb 0x132a1d2c4fd10cd 0x13440068081083e) (w 0x5ca040c3bf083a 0x1e2c3868789036a 0x182406441738eea 0x1b3c45b8623045e)))) (q (q (q (w 0xea43c883810a46 0x1e0c3c48173036a 0x2452064c0170eea 0x18043fc89871656) (w 0x10441d482fb0702 0x132c28180c9106a 0x135c22c803509be 0x111c26a842d09a2)) (q (w 0x1cc1d280810012 0x1d41aa805100d2 0x5ce00683bf004a 0x6ce17d81b3157d) (w 0x234207824f1591 0x5cc0d987110fea 0x3242b68835002e 0x159c26f84cb0a06))) (q (q (w 0x134426b8459006a 0x2422384d5085a 0x1a403983a50102 0x9403a835500a2) (w 0xbea0b9c00d077e 0x5cc3f6825d0822 0x132c26f85030192 0x111c21684d708b2)) (q (w 0x20441a84d509a2 0x1a401a8073074a 0x24006835500a2 0xd603a8025077e) (w 0x1c6c5e680530291 0x277c08c8c550426 0x9bc14380bb0346 0xaf434c842708ce))))) (q (q (q (q (w 0x141c1ee81c90a7a 0x159c0798c65083e 0xefc004800d0996 0x40403a8017004a) (w 0x49409580330072 0x4944ea4053806a 0xe426f80350256 0x1a61df803500a6)) (q (w 0xefc029803909bd 0x135c1864075806a 0x3dc21688ff0d32 0xe04095810101a6) (w 0x1a41fb83fd07f6 0x159c2838a37106a 0xd401983bf0072 0x1d4714800d00a6))) (q (q (w 0xd601280350256 0x64401a8d110c21 0x82201cca3b006a 0x2ec0a340538132) (w 0x1d615e84ce80d3 0x26ca040c57308a5 0x34bc22640c980ae 0xf41008601033a)) (q (w 0x104c2ba8d1d12c2 0x82201ec3b706e6 0x31c07bc8711bc6 0x92208cc8710e9a) (w 0x2c192414980ae 0x26c435984f702e7 0x342c01f41b389da 0x2bdc33483e112ba)))) (q (q (q (w 0xfe06a8851024e 0x17ac02984ed02e5 0xfa41d9803f102a 0x5541c284ed0f7e) (w 0x57c4168149002e 0xfe43884070232 0x135c4cb82e113fd 0x6cc4b986b309ea)) (q (w 0x101c01f86951362 0x2b1201fc871070a 0x6cc35984f50212 0x1c45eb895d1362) (w 0x5c01f8051029a 0x101c0af882d0292 0x9da01fc11910e2 0x21c401f879101a6))) (q (q (w 0x10643008324807f 0x1acc20f801709ee 0x26c40d981d9000a 0x2f5c05d81010d36) (w 0x1e445bf82771616 0x20c27687bf111a 0x21c41c2851b080e 0xfc3fd804d105a)) (q (w 0x6544eb818e80a7 0x1d34192854f05ee 0x26c43598e2709ee 0xa9c276887110a2) (w 0x2f5c02889968213 0x1fec43884070212 0x2572084c053007e 0x1440a98121024a))))))))) (q (q (q (q (q (q (q (q (w 0x2ec08481b317ae 0x4660298871080e 0x36c19281090015 0x14c08c80f70412) (w 0x13b4438803f0ff6 0x14e16b8b20807f 0x20e0418c011165 0x2ba207bc24d0865)) (q (w 0x1384479893309de 0x40408384cf1026 0x16cc1d5850307da 0xa0c28189248213) (w 0x27e411f41198a4a 0x5260fe89fd0a06 0x252c2368c9b09e5 0x53633a867d12f2))) (q (q (w 0x12ea0b9c3bd0071 0x7ec0e141958712 0x7ee2a0818c8367 0x802104c5790319) (w 0x8240fd8e0709f2 0x6341b183610322 0x7ec515847483f7 0x6441b081b28403)) (q (w 0x6ce0fd8201031a 0x26f20fdc40501ad 0x3682100c3850922 0x268c13180bb04de) (w 0x197c31f82a1128e 0xd940c882ab0462 0xf9c00b8799036a 0x11d41b281e90646)))) (q (q (q (w 0x6440c683630f7a 0x6ce0d986871456 0x2dac21083231189 0xdbc1b283cd1566) (w 0x20c40c883630f7a 0x6320d9c18d0366 0x6cc0c681e5131a 0x6860d08a208367)) (q (w 0x2ea20f2c1fd1b09 0xf0c09280711772 0x1cca038cb5703ca 0x7f64098dc7064e) (w 0x826120829d1861 0x2d02022c0450e7d 0x196c15c42499442 0xa0e1c48b6c84c7))) (q (q (w 0xa760c8818f093d 0x8f411f81df0429 0x3be077847a83bf 0x5a06cc0d90475) (w 0x99c00b42159622 0x8f61248a1e8477 0x8fe0c884ff08a5 0x1e003868f0769)) (q (w 0x5a124c1630e11 0x95c00b426784b6 0xaec137826c84af 0x2a02136c1b51aaa) (w 0x17cc5db40998132 0xa861728665003e 0x5a155c2c70d6d 0xbcc70a40fb81f6))))) (q (q (q (q (w 0x25cc029846c85c3 0x5a029c8d10c3a 0x10b455142f388c2 0x2cd434e837e85ef) (w 0xc364a4801685f7 0x15aa193cc2b002d 0x4600883630366 0x8c20f7c25b03dd)) (q (w 0x245212dc1850306 0x34c47c43558d6e 0xd964bc805a86c7 0x12621b7c907157d) (w 0xe3c1c4804309c6 0x7040448e0716b2 0x10c41a40898712 0x9f21bfc0bb01a6))) (q (q (w 0x62c5d6427d82da 0x7044e580aa8317 0xe960b48734871f 0xea61ff84db09e9) (w 0x186c1dac40b016d 0x73a16ec3a905ba 0x127448a85f10746 0x8c20e7c6bf0dee)) (q (w 0x193c1c681b90056 0x91c13980d10196 0x10cc1078ce1028a 0x73c46486230c82) (w 0xac404480171b62 0x1e6c404851b027e 0x73e40a857f1026 0xd8c33282c706a9)))) (q (q (q (w 0x20540e787e10b7e 0x13fc09b8835193e 0x73e40388131002 0xf7c1d9869b17d9) (w 0x4fc6d8824d022e 0x45e202879b1012 0x20d41bf82ab0621 0x2ac03f87e10b7e)) (q (w 0x203c2028117002e 0x20044098807039e 0xdea03fc4ff0712 0xf0421280d105ee) (w 0x2452055c3890202 0x1acc1af869f08aa 0x22e420183ff11a2 0x2ac0a28a850c76))) (q (q (w 0x82413986430da6 0x18c28d82cd05be 0x45e1218247091e 0xe544688545052d) (w 0x184c0d386790b76 0xd0c46986d10dd2 0x40418380ab084a 0x1efc25c83890a36)) (q (w 0x7441a140ab8bd2 0x234433a85d70bb2 0x2a1431d88b90806 0x90c08b80ab028a) (w 0x17a471687bf048e 0x5c031848f0b56 0x1fc28d8c3b0112 0x20d41c486af0afe)))))) (q (q (q (q (q (w 0x2ae27f84b9026e 0x18ec698830715bd 0x45e16b82c70cf2 0x2ac1b18c3b11f2) (w 0x13fc25c8137106a 0x38c41ec40ab80fe 0x1fc27f838f002e 0x1c1459c41378156)) (q (w 0x123c47c83d905ae 0x114c41a83631876 0x13fc1c480ab026e 0x5a03fcbe700fe) (w 0x1fc6d940898112 0x14e069805280ff 0x13fc26f80a90365 0x371403f83bd006a))) (q (q (w 0x74a054c60700ff 0x13141bd40ab971e 0x4de1c484e11276 0x73e1c4852501d5) (w 0x684054813716aa 0x13fc1c4813f00fe 0xf4c11c81948153 0x19e20cac389084a)) (q (w 0x82669881d1858e 0x203c3f085bf0156 0x822055c8031026 0x30ec0e988f905ae) (w 0x82408b80548413 0xd8c30380ab1876 0x2a41c48453106a 0x2c62054c07f09fe)))) (q (q (q (w 0xef40b984ad07f2 0x4fc03f81a10152 0x143c552407f9b8a 0x125c05b40a98a1a) (w 0x2ae1d4849d0716 0x2de0c781910265 0x20d2067c0cf028d 0x8ac3da411788fa)) (q (w 0xfc392418f8306 0x8266c087248343 0x8e6058860710f9 0x30d44ae42739146) (w 0x1db430684e506d6 0x41c27f807f04e6 0x34c08b4297902a 0x23e416b8a150176))) (q (q (w 0xc2c18382971146 0x45e27f8101102a 0xaca14bc303085d 0x27f40d942f789fa) (w 0xecc281856b0a4a 0x20d41c287a515c6 0x51431d8a3505ee 0x2572181c0251b66)) (q (w 0x2b8c0a485030a4a 0x2ec00d874c8293 0x1b3c320814314d6 0x36d441a83850292) (w 0x2dfc6b68d7905ee 0x5c306830300a2 0x36cc11c889d1c62 0x12e440a88971146))))) (q (q (q (q (w 0x13fc03f813f004a 0x135c04f4149822e 0x27e59c8a9f090e 0x5ce48a84d702e5) (w 0x41435f88c90de5 0x14f426b84e909e6 0x12bc156887d0772 0x20d43a6858d090e)) (q (w 0xa5c05d80d30182 0x228c42887fb05ae 0x13fc08b8149102a 0x10341e1879c822f) (w 0x2c45f34149883a 0x1bb214bc8130473 0x11bc14a8b7306b2 0x18f44b98a3513b2))) (q (q (w 0x203429b88090c76 0xf4408483328607 0x794072809107da 0x35b46da857d04f2) (w 0x373402883ad1af2 0x181c1ec8303028e 0x204c3cd813f0972 0x20d41a58803101a)) (q (w 0x40451c80250292 0xecc4b983ae81cb 0x5c6708d690c76 0xd2c401880d01ca) (w 0x940808149106a 0x1e7428189fc81cb 0x4264068119052a 0xfbc016835d1701)))) (q (q (q (w 0x1b341e4864112aa 0xf6429b81090d9e 0x200c406879b0c0e 0x4040a488350696) (w 0xb40034119804a 0x1e5eb83ef078a 0x1a6c00281770759 0x34408c8017000e)) (q (w 0x2ec04b8141197a 0x20d41a5829701ca 0x202409f81010292 0x200c40688130f36) (w 0x2c4409402d804a 0x74c6f5842e8163 0x119c27280bb01be 0x2c45f382b3147a))) (q (q (w 0x45c01684b9057a 0xf62058c07f09fe 0x200c0a186070606 0x42206fc0250696) (w 0x27cc38940e58c0e 0x5c0b6817703a6 0x39631d8a3501ca 0x5c00d8d6d1745)) (q (w 0x1bd4028876b075a 0x2ec65e80e5028a 0x20d41a5829701be 0x94401802d0162) (w 0x13fc08b807f1026 0x344003401b827e 0x45c2f4801a800f 0xb606c823e8037))))))) (q (q (q (q (q (q (w 0x23f40fe85f3003d 0x1f844098807005a 0x181c14a401f89ae 0x34c41c08675116e) (w 0x139404d81d3088a 0x140c1e1828b003e 0x1fc229841d00ea 0x204c40084ff022e)) (q (w 0x7e080801b0fc2 0x26e33281e111bd 0x20d44098807193e 0x540b688fc8163) (w 0x5627284cf085a 0x6dc225839d0d45 0x25a42898ccd0696 0x6433a80510d5a))) (q (q (w 0x1d5c69883490206 0x34c058801503a6 0x45c080801f106a 0x204c3cd880109fe) (w 0x16fc3f0807f101a 0x24429640158036 0xcb40d885710c2a 0x334c54e81d30652)) (q (w 0x20244008117085e 0x16fc3f0880d0f36 0x1fc00d84ff002a 0x14f427487568033) (w 0xab440383b9159a 0x16343998487095e 0x13fc00c80bb0182 0x16fc3f08801022e)))) (q (q (q (w 0x9f404e40198036 0xcb40d888d112e6 0x10bc669863b03a6 0x2c40698adf1a92) (w 0x16fc00a8019106a 0x45c409880d0fc2 0x45c2f4807f0036 0xab451781a6802b)) (q (w 0x50c0808ad68033 0x5600a8dc48037 0x7e15e8a650949 0x33a048c0931005) (w 0x2c00a406180c2 0x1341c484528127 0x2c627f837e813b 0xe244fe83ab01d5))) (q (q (w 0xc2415d40cf8c12 0x6ac60640df8462 0x1341c4845301be 0x182404840df802e) (w 0x201c04e88350622 0x197435980df1026 0x18ec31e88b90c3a 0x33c00b8ce100c6)) (q (w 0x2c427f84b90c16 0x13447c800b1b66 0x2c60c8818a813b 0xf5200dc8e70035) (w 0x2acc28d8399094e 0x13fc12a809c81bf 0x13fc25c80ce813b 0x6a04ec00b013a))))) (q (q (q (q (w 0x6e1de8173091e 0x29d431d859d0de1 0xb6c0698abf1546 0xdb41b08376819f) (w 0x1abc0d340e586ce 0x6a081c389032a 0xb447e410981a6 0x10a41ec8c4511c2)) (q (w 0x11f407f886301ea 0x27409f804d0516 0x2b44431402d8016 0x2b5c00d83b318a2) (w 0x20d40058325188a 0x34c44e8101013a 0x17ac080802d106a 0x33aa016c1070bd2))) (q (q (w 0xb447c40f5813a 0x1b32016c04d01ea 0xab428e8afb1572 0x12145f088fd0702) (w 0xaf405d80c10b1a 0x23fa07ac00b188a 0xe046d98a5f0426 0x28d43598ae3013e)) (q (w 0x3d40a1863b1172 0x10a41ec8c59188a 0x114c15e83670a06 0x41e005809d009a) (w 0x3114108801b1b65 0x27441a800b0852 0x34c56f863b12e6 0x2746758107106a)))) (q (q (q (w 0x17ac2f4802d11f2 0x9d2016c609009a 0x17c15d82b9051a 0x3d2013c027036a) (w 0x20d427f84530a06 0x203407ac80101a6 0x201c02687e1013a 0x2f845344107805a)) (q (w 0x14f43ce81010146 0x6c41a828b057a 0x41c27f83bd006a 0xb40058813100e) (w 0x13407a87e08147 0x20344078537100e 0xb40058813013a 0x147c114858881eb))) (q (q (w 0x140c0fd88b713b2 0x114c15e86b30d72 0x201c0268801013e 0x203429b80a31006) (w 0xb40058813013a 0x20d464f8920820f 0x24407a84ff020e 0x14dc40380a31006)) (q (w 0x204c04e880d101e 0x62016c02d0016 0x69c1c382ad01de 0x50c01381468033) (w 0xb2048c6410ce2 0x42016c60b0c12 0x107c3de400d801a 0x144c547806f07da)))))) (q (q (q (q (q (w 0x4601a83bd144e 0x2a7c1c280a904a1 0x1be2468489080a 0x2409283c3088d) (w 0x28e2208356813b 0x2a635686710689 0x3be1a2896f02d1 0x158c51283dd1481)) (q (w 0x8ba07ac3bd0982 0x1d9402b824f036a 0x41e3af87670e16 0x26208bc2d10c35) (w 0xb462a4099870a 0x31145b288fc8233 0x103c1d6413f8852 0x57c0b183d9027e))) (q (q (w 0x31c155413f8232 0xb6c609883509ee 0xeb407a84530942 0x57c0b18c4511fa) (w 0x13409f80310712 0x2f9c005802d09fe 0x4fe4ea803081eb 0x1cea07ac60901e9)) (q (w 0x4620a0ca611caa 0x264a08cc0f502ce 0x6ec00b41438322 0x62e0f980168293) (w 0x1e203ec22700f9 0x8dc00b4079844e 0x6de13280168363 0x5a0ddc1c1002d)))) (q (q (q (w 0x8d400b406b80d6 0x1de03b80168383 0x5a0f0c25f002d 0x89c29f41e59432) (w 0x7f61138b6c83e7 0x5a109c9a5002d 0x11cc00b4229974e 0x70e11381c28463)) (q (w 0x5a11acab5002d 0x32b400b42379866 0x9466528016847f 0x13020fbc1f7002d) (w 0x130c00b4255844e 0x9964fe801684bf 0x5a0d4c1a9002d 0x12cc00b42759bb2))) (q (q (w 0x87e10f801684f3 0x5a13ecb4d002d 0xb2c00b428d8c62 0xa5e64c8016852b) (w 0x5a155c505002d 0xde400b42ad9bfe 0xc0e11384568597 0x5a183ccc1002d)) (q (w 0x106400b42ef85de 0x96612c80168613 0x5a0eec22703b9 0x21c00b406780ce) (w 0x71e0e38016810f 0xafa14fc29f002d 0x7bc00b42bf844e 0x4e609c801683df))))) (q (q (q (q (w 0x5a185c34d002d 0x44400b40b98172 0x22e04580168223 0xf2087c227021d) (w 0x89c12e403d844e 0x1c6038801684bb 0x5a0efc1df002d 0x89c14140179946)) (q (w 0xa0e0398c64844f 0x23e2006c3670019 0xa3a07ac0f5009a 0x13401680f50232) (w 0x3d64a58172805b 0x466016801518a9 0x1832147c02d1b89 0x94c00c4329805a))) (q (q (w 0x1bcc07a867c8033 0x74a07ac2d70eda 0x484185425382ae 0x48601a80770a26) (w 0x26a0dec1bd0515 0x6f4145c835100a 0x6f627f82d7102a 0xf43e280f90a79)) (q (w 0xf601a83bd037e 0x4446489e10759 0x3d40b981130d7e 0x6f42f4803d106a) (w 0x5427f898d0242 0xb5c1948119005a 0x38c2964011851e 0x41201ec00d08fa)))) (q (q (q (w 0x52c0898be1159a 0x205427f82bd007a 0x3d616b828a807b 0x280a01ec1390079) (w 0x25a445b82b9154e 0xcb40f340f9836a 0x34c41a3820f0156 0xf407c86750d66)) (q (w 0x3d422982bd0a06 0x464158879b102a 0x16ac27f828f05ae 0xf621480111b66) (w 0x13fc0df82bd16e9 0x55c027859481eb 0x76c478808f0a6a 0x8ec03583070356))) (q (q (w 0x314404c83ad07fa 0x3d441a8325007e 0x10a46d984ff0272 0xeb2027c5e90f7e) (w 0x34c44f081d302ae 0xaf428180f90cea 0xb5c158802d08a6 0x25e417d408f89fe)) (q (w 0x363c469867508aa 0x100c12982d71a62 0x314404c83ad07fe 0x23c41a8325007e) (w 0xf42f487bf009e 0x13fc2d58db30852 0x464158802d0022 0x2f9c14782d70652)))))))) (q (q (q (q (q (q (q (w 0x113c34084308023 0x11ac2eb8189019a 0x1aac3778d5508de 0x19b4337896911f6) (w 0xfe05e84f4807b 0xe92008c0111889 0x1254135404f981e 0x2834389408f82d2)) (q (w 0x266406880f1006 0x3cc1d683fd0cfd 0x2f6147807703ee 0x20d2047c385011d) (w 0x2f46d9808f05ee 0xf640b0853711fa 0xa3c16b898d09fe 0x114400f408f8c0e))) (q (q (w 0xae441a80bb0566 0x34c433a89690262 0x5840ad88fd03a6 0xa3c16b808f036a) (w 0xb427f898d0852 0x2c62281190022 0xef449d80388023 0x10624480408073)) (q (w 0xe2402183410605 0x2f61d5852c811f 0xeac0a140cd8712 0xe2413280cc81eb) (w 0xf641d08db2819b 0xb5c5f38835091e 0x23c1c4828f04aa 0xc41588541019a)))) (q (q (q (w 0xb4008807f09fe 0xa1c157408f988a 0x152c1f681fd033e 0xe240ca810306f6) (w 0x23c081c541019a 0x23e158801109fe 0xfb409b8b570a59 0x23c0ca810306f6)) (q (w 0x1504016807f0062 0x4627f82b10022 0x1fe0d585350ab9 0xe6a008c00b0021) (w 0x4945f7408f8ada 0x348438441038786 0xdf41b980de820b 0x44e00888f881bf))) (q (q (w 0x36c6ca4119804a 0x4960b08dea8243 0x4de1f685090a99 0x4e6016800b0c19) (w 0x352049c09318a9 0x720a5c15d00fa 0x39c02140118022 0x204c092809882d3)) (q (w 0x4962f581190272 0x200c4068cbb0e25 0x24a0cac1191026 0x4dc2964093805a) (w 0x13fc008800d00e2 0x24a008c00b0126 0xa3c092813902ca 0x15c09040718126))))) (q (q (q (q (w 0x26438986e71bd6 0x203c4098803032a 0x88c08980930232 0x2f4204cc02d0022) (w 0xa3c0b280990232 0x7a090c1390126 0xc84082412581ce 0x276415181610a6e)) (q (w 0x46433a867b1362 0x4144e28cd8820b 0xda400880930272 0x20d414780990242) (w 0x1c40b2815b024a 0x46409c80930226 0x59404c85e9113a 0x2c0498139051e))) (q (q (w 0x5409f4011931a 0x40c0e74015805a 0x5427f80110712 0x39400580110226) (w 0xed2008c00b0022 0x7cc22340158752 0x12f4416402d89aa 0x3112038c82b103e)) (q (w 0x4430381130472 0x4408c80888133 0x22627f80990226 0x55c1d6824b0105) (w 0x23f462282e50542 0x157c044828f17ce 0x5a441a811902aa 0x24c27f80990226)))) (q (q (q (w 0x281c1e186688107 0x20c1c486af05fe 0x4404c84ff026e 0x4430380930226) (w 0x68444b400b8016 0x2e4c6800a8023 0x107c18440838602 0x345c17740898016)) (q (w 0x4a407540938016 0x2c0448d170126 0x26613d800a8113 0x2a072c3370015) (w 0x7fc005410383ea 0x44e6a1800a820b 0x2a08cc3bb0015 0x4a400541218256))) (q (q (w 0x47608e800a824b 0x2a093c1270015 0x47c00541238246 0x4a619a800a823f) (w 0x2a095c3130015 0xc540054137862e 0x4fe18c800a8273 0x2a0adc08303d9)) (q (w 0xa1400541698502 0x68613f800a832b 0x2a0dec3390015 0x106c00541bf9692) (w 0x74e109800a839f 0x2a0edca170015 0x8c400541e79776 0x7ce5d0800a83db)))))) (q (q (q (q (q (w 0x2a0facd450015 0x27ac00541f79aae 0x7fe20a800a83fb 0x2a107c43f0015) (w 0x231c0054213968a 0x8e6605800a8463 0x2a129cd170015 0x1334005423f847e)) (q (w 0x99626c800a84ab 0x432128c2510015 0x124005410d8106 0x9ae6d2800a8093) (w 0x2a13dc97d0015 0x31f4005427f9a76 0xa16461800a8503 0x2a0cbc1970015))) (q (q (w 0x4bc005428789e2 0xa2e58f800a825f 0x2a147c3930015 0x2bdc00542a38962) (w 0x9e613c800a855f 0x2a159cd330015 0x95c005421f843e 0xb961fa800a84af)) (q (w 0x2a177c3230015 0xa3400542a7854e 0xa5614a800a851b 0x2a17bca6d0015) (w 0x76400542ab8556 0xbee2b2800a83b3 0x2a180c0830c29 0x2fa40054303864e)))) (q (q (q (w 0xba6174800a860f 0x2a185ca790015 0x15cc00543138cd6 0xc5e2c0800a862b) (w 0x2a184c3090015 0x19c005425984b2 0x21e043800a80cf 0x2a18cc49b0015)) (q (w 0x71c005421d843a 0xc8650f800a838f 0x8320f1c1e30015 0x7bc005420d8106) (w 0x2be057800a83df 0x2a05cc0b90015 0x2cc00541118222 0xbce179800a8167))) (q (q (w 0x2a045c08b0015 0x284400543239726 0xca64cb800a864f 0xa6207dc0fb0015) (w 0xec00542998106 0xbe617c800a8077 0x2a170c2e10015 0x20c013400b847a)) (q (w 0x20e0418090804f 0xc4424783650d65 0x53c69c88608123 0x2462a98091112a) (w 0x20604084690539 0x52617a814905ed 0x1e3c44a8c8710c1 0x20d402d8987091e))))) (q (q (q (q (w 0x4fc2c7829480b7 0x53e20f821f0256 0x2b40ed860913cd 0x8f609782fb0632) (w 0x53c11e858f04a1 0x2240f7841f043e 0x66c19d414f8226 0x49414a81b7043f)) (q (w 0x4ac09f828d023a 0xb2c6a38092836f 0x53c0db8099032a 0x24e089808903de) (w 0x4643e801110c5 0x65c155841f0115 0x4aa045c113051e 0x94413381ff043e))) (q (q (w 0xa8c0458121024a 0x224026811304be 0x1bc59c40898126 0x128c17582f680df) (w 0x22e0a4818b0382 0x3ec14780b50645 0x26656a81528127 0x364471b81d70351)) (q (w 0x369a05ac31903ee 0x19c4666829900c2 0x494075406181a6 0x13e027882a8257) (w 0x53e0f0845b03fd 0x6560de80e509f5 0xc6417d8257001d 0x44c007c089002e)))) (q (q (q (w 0x183427e84ce802f 0x44c00b831903aa 0x78411a4017851e 0x22400b82f2832f) (w 0x6a66cb8342802f 0x20d40be83490235 0x14a42428ac513b6 0xf5c14f82370c0e)) (q (w 0x14405680a50636 0x4bc18c82fb001e 0x9f403380fb051e 0x19e0898089002e) (w 0x90471b8d351809 0x65413580e501a6 0xc6c15981bd04f2 0x46e16b836e81cb))) (q (q (w 0x6f408c821502fd 0x4dc18c813f07ae 0x1824303811304fa 0x19e044801700ce) (w 0x49409081910605 0x2220bfc067077a 0x19c09081250286 0x8ec03d82288287)) (q (w 0x19c092812104a2 0x19e0bf81130286 0x2e5c1ed82e71861 0x28e42be41438376) (w 0x2d0401b81d30c1a 0x4dc10d8c6f15ca 0x1340d8814f061e 0x50c0fa8113010e))))))) (w 0xf8c04480670376 0x21c0a781a1055a 0x6ec08981f50362 0xde04480670286))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,130869909614858166656557073),(3,454634357781584769180290890491044569432078),(5,765699358163394698),(6,195),(7,58640023514270567865671726),(8,8486511197884494512252),(9,136349240868984),(10,123323420671525002857275417),(11,9150666031135349489710),(12,64987400675173820775186546),(13,7637497035402818871318),(14,12215115830),(15,69521536631061529446498418),(16,8892371075658583056529),(17,534850550051423518200377278608),(18,1695927),(19,6287829258592844106737360927113231),(20,1761395),(22,69521130744132465612185647),(24,127004197142558),(26,1695883),(27,1117024662003630126),(28,16107978959),(29,131956898619506),(30,423331371335533432464977019207046794764335),(31,3925317732327529427855651474731282295419019290),(32,33853797202363193859080249),(33,127008022642802),(34,118207701319704),(35,39881505337842623694847602782835703855),(36,132502762266769),(37,873793446137258130),(38,1581239),(39,56829527426903962384450532925260693559),(41,1042382087327481035551121268767),(42,123707273224246),(45,56829527426906984994210541569772888146),(48,589416584438462400497975442789624952700959),(50,105562713768000),(51,1116999372430884910),(52,157240296464398),(53,87420906364974),(55,911230266709099974320362020943),(56,106394622720059802797998109),(58,120960708722802),(59,113810124955694),(60,711647915559436335),(62,927820697673220143),(63,127001244278823),(64,74961739712808910276608114),(65,130870426294833415283007510),(66,127005874454574),(68,15436628014),(69,1121496924005982254),(70,106394327572149129712468022),(71,61149295034321960945753504327458455586),(72,22655951781149819036706499508468009764238188273695),(73,873798943695388718),(74,86448526675474818955157523),(76,58639654529843450459832458),(77,309521583406453126157295878199),(78,117658415620211),(79,106393405099800069938094159),(81,118761685459091),(84,103669853607938883508887577),(85,123323420671536547930841167),(87,968361341395034226),(88,8523364149786171293834),(89,8523359626942741372974),(90,93468824289326),(91,968380582311575666),(92,14429708334),(94,1117016965422071922),(100,29319698112943136233086993),(102,1117019714200944686),(103,299616249371394747493473525774),(106,87421443268750),(107,7748069404107633582094),(108,8486470661086244921458),(111,9187518998432672399502),(114,3894690640248368037284082166194222),(117,131954415648906),(118,7896075758342000271499),(119,36573806464473370882072601),(121,13960339598),(122,74962256293718161173332082),(123,1072090229865248066186581917727),(124,1022603459960624828984276213807),(125,10335928366),(126,864776896872423488),(127,1277980),(129,1417387),(130,1400971),(131,6125881981042496839604277747245084),(132,7637497035402819067935),(133,34155954825249060334985233),(134,1254504712646430900230),(135,7600882804521855770671),(136,9150625486642531426350),(137,1400878),(138,86446092236734625036361754),(139,1012665177384107977171185975321),(140,106664641511538),(141,36573216069575572896079886),(142,1286299),(143,10671579283),(144,1269899),(145,10671579275),(146,1269907),(147,1302683),(148,12953559197),(149,131954415722634),(150,931005871208527255603281461304),(151,12617728046),(152,11437526309087280939033),(153,124259243802738),(154,16711123008),(155,12617859226),(156,12617924762),(158,7748326118632310038542),(159,11946770586),(160,56829162284100301369451494536578220087),(164,136901479964718),(165,7600774714831592833071),(166,11843503302996367433750),(168,85222285762590),(173,163830185680906),(180,12282388594),(185,1585380876408856663),(190,12885844032),(195,247723820377620494),(196,23757471843),(197,11611234350),(198,106664104706186),(199,11142914320168420458531),(200,15234908298),(201,511804786755282129721090455014657052999714),(203,1040424983753531438),(204,106664238923914),(205,106664775794826),(210,113812473790602),(211,116561924391106),(212,26296534923594534450675743),(214,86743637538542289527496718),(215,4169428075403597389838),(216,96768433111086),(217,11476811914),(220,10847144912192706764806),(221,127005875298350),(223,1802379),(225,1040455772025569327),(226,100948589850123809736286222),(227,136349039394862),(228,118209714733110),(230,8301854571868054609943),(231,13557194866),(232,97024819964834275916177430),(234,950359589014364275),(236,100615649935474),(237,14765670547),(238,4868347825001918953385699486392367),(239,833264898251276334),(241,56823313798890575488008206),(242,103915459821614),(243,131956563329178),(246,819739803905843246),(248,5030631862445970836595770831593519),(249,12617859231),(252,326709291727396306575629199508018422865942),(253,7748141471047520346126),(254,12416622746),(256,31133418915283601272807438),(257,8855256894083166822423),(260,43525904654477038975311914),(262,163834547757066),(263,824252201572737178),(264,103367622153040725921095702),(265,1720459),(268,118761685704851),(270,963881383549460595),(273,1080969473349263407),(274,108202698242195238399959087),(275,8560329681781987885103),(277,11142342363015744405542),(280,12617703571),(281,1013396787844857884),(284,13557530771),(287,1022418831782789166),(292,869282149457657872),(297,1884299),(298,12282126450),(300,1040432129304059950),(301,166029410197518),(302,4868347825001033401583770371022895),(304,1085491219147604110),(305,1364621477110136854),(306,15167807602),(307,132503030833198),(310,7261870192064704909931283600498710),(313,1117025214175567996),(314,95118897061934),(315,31133418915283601272782865),(317,873801694085070986),(319,864790096448290970),(320,14765605021),(321,1035945575932223627),(322,15168258187),(323,846776797584769139),(324,819754100241612915),(325,11946680459),(327,11946639406),(328,510068777055412806015280078865),(331,1040432681274720302),(333,19442231328228242143259605249863049250),(336,37783396411920547626623001),(338,14362239062),(339,1499250),(340,129757875617906),(341,8892154900677513232430),(343,14765605023),(350,14430134386),(351,91280983579209279060885518),(352,34155954870290006558760974),(353,932344090925940851),(355,127247965455200005283831830),(366,479138343840596640478417246265181223534617),(368,10551929466763845296150),(370,819742553691742323),(372,100617461899414),(374,8486430102296889712670),(375,14094516383),(376,136903627317395),(377,131956898414638),(379,136901547188390),(380,131955824672880),(381,819748601005752435),(382,4464404832802530803750),(383,9150458859503632924810),(384,282280554021248159845097685010),(386,13892771987),(387,16175087789),(388,16107978798),(389,12617924767),(390,1085462629361762350),(392,1585333595798167632),(393,6567549840433564999711),(394,124259243548786),(395,12282060914),(396,12148097178),(398,1035913683047817277),(399,16107331696),(400,11946770591),(401,106664910282890),(402,1117015867252506713),(403,14430060691),(404,10671538318),(405,2398328957551734112270),(408,123708078440586),(415,1400686012351053880),(418,93696215596118192817561625),(420,36573216069578322816000014),(423,1013426478418354370),(425,1013429227600052418),(429,1841990940500246534),(439,3209985700643714883598),(440,113810863177866),(449,436896997912944662),(452,15504007282),(453,1837523629186318408),(456,126457663258823),(459,7302553929377092452842147573727270),(461,61146921975065661993044060364001869858),(463,132504708554922),(465,14942425704640249831496),(467,1085494518957351078),(469,136354609651826),(472,14362435699),(485,123623216985037856336748558),(489,14295916658),(491,98968060395688),(498,309521583406471141107037642808),(504,1040449725516693654),(505,7933032281490435760271),(512,11437274089914821189654),(517,15052993577442018426905),(523,15052993577442018517068),(527,15436898419),(529,13097638680886774136866),(530,124259109388402),(538,1117016966630621298),(539,29319661219454987001913369),(540,100953570727747032017616910),(542,8265105228602035347534),(545,31133418915283602346598425),(559,75264155630656302309892268),(571,134705007009907),(574,118207835979890),(606,12987070844371909402653),(648,4169256925423617753102),(649,113812473856142),(662,1116999370014802034),(675,297137347494716231541116469282),(680,12618009843414642122777),(681,1080987069696835665),(682,120960373203059),(684,932332544376094859),(687,1117015867252736089),(695,7600878300365559554063),(705,67707852753721205614714937),(710,118761685434482),(712,1040449175492542578),(715,9150449851753615007760),(736,824241204979908694),(777,14315123789751604543522),(781,15089887040847405711394),(782,3449143),(783,34156139337725794375401519),(785,3547439),(790,3449113),(793,3416349),(795,1292595222442278960),(800,3547423),(802,14647165183078376472610),(806,11409399883),(807,3186983),(808,3186987),(811,3350827),(812,2398346971951317467174),(814,3481903),(818,4612231005115496538168),(824,3547447),(825,86871217618974),(844,123709354033359),(851,13577312604388730609711),(853,3514711),(855,16175087821),(882,34154552733074675485499430),(892,1585335794821365789),(893,123708615418003),(895,4464630027627306311705),(926,963870386016215063),(936,34155733486838173420216342),(970,11806425149669825175577),(982,98967590600828),(983,8855365002463449587776),(987,123617277192009961460531234),(997,131956563632275),(1013,69518842685763405895426071),(1050,1753174),(1056,2951834876848101343246),(1108,1639378441399271468),(1115,3383655),(1116,3383583),(1119,9150621011627119288416),(1124,3547457),(1126,2941215),(1127,34154552728566677006180377),(1128,3449209),(1132,3383599),(1133,3088671),(1136,36574175471427284128686105),(1138,6973639411135840378894),(1141,34155733468823774910734358),(1162,1585333595798208599),(1165,1441214007528063023),(1166,1734183115005848895502),(1171,1585329197751664657),(1178,106691504047167206748184593),(1180,1288059732078305294),(1183,1013396787307986972),(1184,1771099121151404851214),(1186,2398346971950243561486),(1189,3514721),(1191,176478126571600),(1193,3481935),(1194,3514703),(1198,9799024764),(1201,194068164870192),(1204,3383607),(1205,2629943),(1206,2398324453952576495638),(1208,23878351220449002249248790),(1209,3449175),(1210,2810143),(1211,3247018808625449877526),(1212,3383639),(1217,963870386419859479),(1219,9150593984536427307062),(1239,2398346971951317434382),(1240,3383631),(1241,3579064711052628934670),(1246,3247018808625449869326),(1254,2398328957551734079502),(1256,103916131229846),(1260,3481969),(1261,12214755382),(1262,13557538989),(1270,1116998272919207993),(1273,2398346971400487780369),(1275,13872496542762679066649),(1277,2398346971951317467150),(1280,1117015867454570701),(1281,13208332681418425950255),(1282,9150512868060786516039),(1284,13893157006),(1287,9150449851754554531870),(1289,34154552728568326877552662),(1299,14094557338),(1306,3449191),(1308,15101173914),(1314,14094540954),(1323,34156139337732942140547119),(1327,13960339654),(1329,1585320401323089945),(1339,1441220604597829661),(1344,3579064714900986707990),(1356,3579064711052628934726),(1359,1585329197751697487),(1361,3247018815222519611406),(1368,1585335794821431325),(1375,1288077325875011598),(1382,4612122915974116999197),(1386,7158160953350030549130),(1387,7453178213453494149142),(1391,1288077325875011610),(1400,66494720499940390758244366),(1401,1116992773347090489),(1407,4665464298171224442130085615886358),(1408,571996609764109550677863374870),(1412,127243907144476693860114454),(1421,1950152650117210126),(1422,118208171499662),(1425,132506319446221),(1435,864795044317896860),(1436,1585329197751664719),(1440,106664641618058),(1469,7600927832817521107022),(1470,100949106403997718168330257),(1487,2914797255920890142742),(1492,131957301944492),(1495,3579082724901046837265),(1496,15168299178),(1497,11031603344631304355874),(1504,116009148244110),(1510,8486511180284925698087),(1514,927828394320977935),(1516,13577312602188029493265),(1518,31133086873890275574669337),(1521,1008923972597653593),(1525,3209985700644520189966),(1526,12322934001327489499150),(1528,7600923336362504347663),(1535,1012731670813146649329471389730),(1536,927820696397815889),(1543,8486466157489234174016),(1556,8486321976872633163830),(1566,106394622638975222121504855),(1572,34155733428288628411514894),(1573,113643491624268673533354039),(1574,16107069552),(1576,1035941172315086919),(1577,255041945181199821217651351566),(1579,9150666051479267508390),(1581,16643981427),(1583,131956563345578),(1584,2271889873847502041422045460684834),(1589,1932106369059225679),(1593,123708011151376),(1606,569510452266649154075951882262),(1620,15503441950),(1625,279803768724178321057532600345),(1627,8486430115490425069607),(1633,9150620988537844391975),(1642,8855364983771751915550),(1644,1441214007528095791),(1646,8265069173412978876431),(1647,2914801762269296582678),(1648,1288072927291629590),(1650,2398328957001978265617),(1652,11807033199947460124720),(1653,15436873824),(1656,927827290380312637),(1657,8855256894083166642233),(1660,8486322008206566809616),(1668,10551893424772149927961),(1672,14765645971),(1676,8855473083357954695207),(1679,16174915754),(1683,1771099123350428106766),(1685,20106845326120700079711506580979965986),(1694,2398324453952576544793),(1696,594269252609454745176567570470),(1702,2398346971400487747601),(1703,23878351220449002249248793),(1705,31132754692872166214721561),(1706,108202661326189092844003375),(1714,10604142622),(1719,34155364430346315352104985),(1720,10201489432),(1722,10551929466763308425241),(1731,1080949679992610877),(1733,15033327712),(1737,100616455241785),(1738,130872972157190267312922638),(1740,26296534905579585715617823),(1742,11806997156850951454767),(1747,9150512907648506642489),(1757,13624483986),(1760,31132754688364718296653846),(1761,8855473096552094556231),(1769,13825368142),(1771,1116978477548707933),(1773,927827291655610446),(1775,1080949679992873053),(1777,963853891463290969),(1779,1855545175393804336),(1782,1771099123350428106769),(1783,100952906554882888905129998),(1788,11806479219254303776797),(1797,7932964730244871307328),(1801,1117016410699268112),(1804,7084369463005371957271),(1825,9150666030035837517881),(1826,11806997176648268120112),(1827,1080969472007086127),(1828,8855364983772758269967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576148 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x99c14b823f074d 0x6ec08981b10556 0xde0448067006e 0x179c3fd8beb0f21) (w 0x149c22e85e5059a 0xf5c072827509d6 0xb0c03d8309032e 0x29141f88477106a)) (q (w 0x9bc0ea8051099e 0x4dc05a8603014a 0xc6417d813f03da 0x44c0448037001e) (w 0x664302833a801f 0x4740928121050e 0x19e0078113006e 0x19c09281210335))) (q (q (w 0x180404482f3001e 0x83c59b400f806e 0x6c4026828f025e 0xbac0ef808b0292) (w 0x22401b81bb05ee 0x9643394067801e 0x404019832b02a2 0x144166808500ce)) (q (w 0x77c04581b10482 0x6ec01b82f705d6 0x4da007c089001e 0x5f2019c07703ca) (w 0x444179403785fa 0x3c08f804a80cf 0x22400b80670097 0x4f44314017801e)))) (q (q (q (w 0x1ac2a985e710fa 0x3ec30181d500a2 0x68c0c58033051e 0x12c00b80b90166) (w 0x22400780b90166 0x182400bc08905e6 0xc6c13780368067 0x68c143828f003a)) (q (w 0x62c13381b10356 0xc340e380b90166 0xcc05c80b30316 0x224059804b0c02) (w 0xce00b800f0172 0x5c01986010199 0x12c04940178112 0x5c00780b90166))) (q (q (w 0x3e00b82a70112 0x1c9200bc41f0071 0x31343fd88970522 0xce01482a50bce) (w 0xde14483510271 0x218a025c16f0065 0x35c43c888970886 0x120441a81f10bce)) (q (w 0x13ac22e83750722 0x5d402581db148a 0x4e40ea82310066 0x5c019835102f6) (w 0x5e3028037001e 0xae017802b1081 0xbe1058bb30419 0x225c43180d31b81))))) (q (q (q (q (w 0xe43fd8e470f22 0x107c01482a50bce 0x37ba00bc017001e 0x18f40f489531762) (w 0x34c0da8abf123a 0x20b408d8c5a8067 0xde2f38029054a 0x144031851310c5)) (q (w 0x18042f3800f006e 0x3c0da80378c12 0x276c3c885e7112e 0x218a00bc0170bce) (w 0xe406981e9173e 0x179c01482a50632 0x179c44b81b5006e 0x1e44007841f002e))) (q (q (w 0x5e2f387fb0bce 0xca01bc26d08e1 0x297c50483fd00a2 0x167c238838118a2) (w 0x18ec30e89730576 0x1fec06981b515be 0xa415288970f22 0x40420f800f0bce)) (q (w 0x1b740374017802e 0x1e7a019c9551296 0x159a025c185031e 0x3182033c3c3020a) (w 0x226c2eb85d50926 0x273448d859b04e2 0x18ec46880d317d6 0x1ae55f88b90cea)))) (q (q (q (w 0x23ac62483c70815 0x40ad406f9966 0x184c32786510372 0x349c0e582df040e) (w 0x666f89cd128a 0xaa03bc5e70269 0x1b6401788a9079e 0xb3c10386450736)) (q (w 0x391c48d8cd9045a 0x197433a888d10c6 0x6b42f38c4d13b2 0x2afc0c3863d1172) (w 0x20d2015c33d01a6 0x1dc015802f8052 0xae007851b0b96 0x218c6c583251671))) (q (q (w 0x161c0f4864c80ef 0x93c2048ded07d6 0x20b4431807718e6 0x31344ec89530d66) (w 0x2afc31e88b90bce 0x3c014883501a6 0x1aa03bc0170056 0x316c3df887105ae)) (q (w 0xac03b85e70052 0x32a400b851b001e 0x1254067402b802e 0xac304817c80d7) (w 0x124c1388c6080ef 0x14c5f589cd1612 0x61c31d8c5b05ae 0xa441a80d3157e)))))) (q (q (q (q (q (w 0x18042bf851b001e 0x32a4015801700ee 0x18c6e9402b802e 0xcfa015c00f0056) (w 0x14e098849505b6 0xae00b802b1951 0x7a4103808f0acd 0x246c11682d7059e)) (q (w 0x1efc4168e4719b2 0x21f40bc8d7080ef 0x181462d801b00d6 0x276432e867500ee) (w 0x3c55f863d1172 0x34c1de8c4d0a36 0x1ae01485e710e2 0x144289812512b9))) (q (q (w 0x179c01483b100d6 0x316a035c0170056 0x180441a887d0212 0x1de2f380290c0e) (w 0x1aa038c0710eb1 0x4a015c02b00ee 0x32a2009c0350036 0x1d5200bc0170056)) (q (w 0x13741d984d70502 0x1afc34d8bed153e 0x5e00b89da8057 0x19c09b82211751) (w 0x19e0df8121020a 0x218c41683230625 0x5c026800f0bce 0x5f2035c067189a)))) (q (q (q (w 0x1ac6b24077809a 0x19040348d9480d7 0x1ee0b88cf080d3 0x90c12382dd17fd) (w 0x19d43598085802a 0x226300806a810f 0x23442e98d2b0bad 0x51c551863b0b32)) (q (w 0xf2a045c0630706 0xb341c5812d11b6 0x149c0d382c90892 0xffc2ca85350a96) (w 0xecc4d983fd0806 0x1241cf8d1f0eda 0x1eb408183070aee 0x30c6b8802105d2))) (q (q (w 0x92c392808b0176 0x1dc031851b0482 0x22343df88350afe 0xa42f38be310fa) (w 0x4b2024cc5b001e 0x165429a85271b26 0x1eb4183857704d2 0xff4600802105d2)) (q (w 0x2ec06183111ae2 0x1a400086bf0dee 0x1efc446887d0092 0x146c15885e718b6) (w 0xa441a807700c6 0x5c0358089001e 0x66e9806b0c0e 0x8667089750421))))) (q (q (q (q (w 0x2240358273002d 0xe1400340018002 0x179c0004007812e 0x4ac28940019aca) (w 0x1a9c4414049806a 0xc72034c50d0a1e 0x94000406b82e2 0x63417d4001802e)) (q (w 0x1f45a08152802f 0x12445404077801e 0x1cd470c87af0113 0x22e232881f181e) (w 0x19f45e68c6b196d 0xc8447281388127 0x33640498658812f 0x5343ca4093849a))) (q (q (w 0x1d346f180a5818e 0x11940be85e710fa 0x3c00b831f02ba 0x41728001003a) (w 0x38c0a9402f805e 0xb94007807d002e 0x4ec2aa40b38002 0x3540a98181014e)) (q (w 0x1dc03e80170272 0x41728001001e 0x4093802f805e 0x38422f82c4814f) (w 0x9ec4ae813f042e 0x179c01480670646 0x378a05ac0a70002 0xe141d98a9902ba)))) (q (q (q (w 0x21c40168011080a 0xa4431887d112e 0x3c05a85e7189a 0x409380a70002) (w 0x37c03980b0805b 0x29e1d8801680e7 0x1ce000802d00e6 0x2c60568051012d)) (q (w 0x289c4168e470092 0x1cc000800f0bce 0x37e43934073805a 0x367416a874d0e8e) (w 0x29e01480a6816b 0x1cc20f87cb0059 0x940008127014e 0x240a5402d805a))) (q (q (w 0x382c1f98b1c8013 0xbc0008035002e 0xc841118b1a80e7 0x2b4028806d0d7e) (w 0x3c513851302e6 0xbc01a80170002 0xb44158073106a 0x2c4289402d903e)) (q (w 0x934000800f144e 0x3c01a8017063e 0x4093802f005a 0xc840288098802f) (w 0xa404e8323012e 0x179c7238001001e 0x5e0be8017001e 0x8b418d81e903e5))))))) (q (q (q (q (q (q (w 0xb6464862319b2 0x5e0008127002d 0xbe65b84010e75 0x64a039c601002d) (w 0x33a44b482430dde 0x1bfc1c1814d056e 0x1fec43187bf018e 0x179c62d8d71105a)) (q (w 0x20d42bf809993da 0x1cc00b80290abe 0x3c00080a70012 0x314407740ad8a36) (w 0x179c62d8d710132 0x20d4056857f003a 0x1cc00b80290abe 0x3c00080a70012))) (q (q (w 0x300406440099b16 0x1ce19288630e4a 0x38408789d104fd 0x3c17f832304f6) (w 0x4014809d0c02 0x8a004c009002e 0x1804500819f03fa 0x604275833b06e6)) (q (w 0x10ec05089dd0276 0x344411c806d0882 0x144c5138305077a 0x2400b8001014e) (w 0x5c0128008802f 0x5e1c280368013 0x2600081270011 0x13400081630165)))) (q (q (q (w 0x179c039887c8047 0x1f45e082ef0766 0x29c01182e502c6 0x18140078001009a) (w 0x8e00081270012 0x872036c3bd064d 0xa401183bd06a2 0x1562004c0010012)) (q (w 0x2ca011c04d01da 0xa6004800102ca 0x86430380670b81 0x11941a9802901ce) (w 0xa60048a390002 0x19e00081650011 0x179c416820910c5 0x4e409f831b03d2))) (q (q (w 0x274007806700ee 0x1bea014c0010052 0x29c0048001077a 0x9601480250052) (w 0x9400481670001 0x1c5408588268013 0x20d43f1881b104a 0x40938008804b)) (q (w 0x10c18a80e88003 0x15bc0a340098712 0x11bc356864100c2 0x16440e181ab0702) (w 0x400783890062 0x354c4124029906a 0x10e3bc87e31036 0x1866848cb7119d))))) (q (q (q (q (w 0xba021c0430e69 0x27344b4856f00c6 0x19e48d824d0cea 0x10da039c001054d) (w 0x207c40d87350f5e 0x254566810c80ef 0x1cec21e8863022a 0x337445c862d0f52)) (q (w 0x19e402c805f00c6 0x93448d89cd0cea 0x22e404340599306 0x22743fa8abf139a) (w 0x21743a388830f6a 0x20d402c8e4910ee 0x23c15440599306 0x7a4103829313b2))) (q (q (w 0x349c4a2863d0306 0x40318ce119be 0x17e007824d0a36 0x1f639d82d50fd1) (w 0x16403e805f19e5 0x20d4018800f00ee 0x180400080091306 0xb1c31d40598b96)) (q (w 0x1f8c40d882b05c2 0xa203bc0010062 0x244c180590abe 0xb1c3fa40298002) (w 0x273431d824d1136 0x4007806319c2 0x21840e8891a80b3 0x1dc02c885d0fd2)))) (q (q (q (w 0x1660008031001e 0xa430189ed0c0e 0x400488351306 0x2f3401587fa8053) (w 0x232403185110fd6 0x1843f440779236 0x19d445c80770e76 0x1e0a030c0671236)) (q (w 0x252c030877f013e 0xa4021891b0cfa 0x18600082f9001e 0x135c07e811d00e9) (w 0x1f8c40d87351966 0xbe40078779103e 0x1acc04f40678002 0x338466f88b9179a))) (q (q (w 0x160a03ac001001e 0x2ec15e858d03f6 0x18c126800100ea 0x1f400082f9001e) (w 0x1ca416a877480ef 0x1840338077011f 0x186c00a40618052 0x2bfc48e86b3040a)) (q (w 0xb4406081b51172 0x2094021893905b2 0x206c39a882d17e2 0x1e7c410881f0fc6) (w 0x21444b40678ef2 0x2f340da874510fe 0x19d403189cd12e2 0x1de67088b90d66)))))) (q (q (q (q (q (w 0x1fb439880850ff5 0x1acc12d80770fde 0x18f445c865d0cea 0x1de03189cd19c2) (w 0x121c08e8acd0e4d 0x1cfc3a6858d08fa 0x72405d80010182 0x21600780770002)) (q (w 0x1b1436b89f7072d 0x19d41a187b70be6 0x25a412386cf0dee 0x30415c8d3d0106) (w 0x1fa465b885b10c6 0x215c3d488550e76 0x15fc0078001010a 0xae44b48086810b))) (q (q (w 0x140c099409592da 0xad415e826f01f2 0x1dbc000808712d2 0x3c0da87910f0a) (w 0x5402e835a810f 0x19f446c894b045e 0x31404383470cea 0x1e440da8095017e)) (q (w 0x1dfc3c187750f12 0x2143b787850e52 0x18045794015801e 0xa40338061002a) (w 0x17e45314015801e 0x218c04181a90d7e 0x1cec3f48cb710b6 0x3c000807710aa)))) (q (q (q (w 0x1e440da809480c3 0x1dfc3c187750f12 0x1843b787850e52 0x5c3a24061801e) (w 0x25cc30e800f05aa 0x110c3f94077946a 0x18ec03b87ed0e62 0x1f4047800f19c2)) (q (w 0x5441a898300c2 0x56014800f00ce 0x194c180800302b5 0x81430e86450576) (w 0x6d457f863b123a 0xb640e682d11a12 0x1cd45f888250086 0x1e7c41087e31036))) (q (q (w 0xe00780010ef2 0x1fec02a8a770ea9 0x6d40358cf88087 0x19d41a1804312e2) (w 0x10e6708ce51172 0x10c0e681c90e79 0xd0a021c001001e 0x25a438c867500f6)) (q (w 0x32dc0e682b919ca 0xc00780430fd2 0x24fa021c029002a 0x25a4386867514ee) (w 0x3c4b682b90496 0x7c4c140618f22 0x1e240da80610176 0x402187290eea))))) (q (q (q (q (w 0xa400a8003001e 0x7c3018af2803f 0xe00a80290006 0x1cd441280a9009d) (w 0xe0398002802b 0xaf423e82131c15 0xa6000801f824e 0x7e000801f0005)) (q (w 0x2a041c483810385 0x124470c800f0116 0x1ebc39a801f106a 0x10e40f80010c02) (w 0x1bbc15c807f0bb1 0x154435689790ce2 0x12441c48b010702 0x27b44158015009f))) (q (q (w 0x7c41a8e190086 0x1cd40078001103e 0x10e301801f8fc6 0xe2401d83ab0661) (w 0x3c0148835002a 0x7c3f180030002 0x7c30380431056 0x7e09381d8802b)) (q (w 0x49c1908ad503b1 0xc145800102d2 0x400a804382d2 0x18626b82ae802b) (w 0x11f410981b30015 0x2e09382bd015e 0x4e409f805111c9 0xa033c00f02a6)))) (q (q (q (w 0x6ca035c0010016 0xe2401d81e704ca 0x17d46f1407b8002 0x24c66c861f029a) (w 0x49c00a8835001e 0xc2c18d832103d2 0x98c115407d8006 0x1cfc3f68bcd05aa)) (q (w 0x3c19081e900fa 0x2a0203ec0150006 0x10142488a131852 0x1dc33c80b4810b) (w 0x6d438486e502ae 0x21439887450216 0x1fb203bc835001e 0x9bc03b873f1426))) (q (q (w 0xc007801500fa 0xb5404a407d8176 0x1ed4042cd19113a 0x1fd443b87471106) (w 0x5400780bb00fa 0x1dc0e28b3880fb 0x1afc34d8835080a 0x1de007824d005a)) (q (w 0x1dc39f8d6f0fd9 0x3c126806704de 0x49c1948051106a 0x1ed4101808480cf) (w 0x1fd443b87471106 0x54007807d00ce 0x2172033c003106a 0x1cec3f4843d014a)))))))) (q (q (q (q (q (q (q (w 0x49c03d806710aa 0x1ac41a8015001e 0x400540678006 0x1f6300806680ef) (w 0x89c2968dbb0509 0x109435781a70a96 0xe241d5800f024e 0x26c3a540858002)) (q (w 0x1aac0a040878e9a 0xadc21a866f085a 0xc2c2b0826f084a 0x2b5c1a1831b03e6) (w 0x49c04380c7029a 0xd141c2803c810f 0x1cfc42a887b10ea 0x21c045c001001e))) (q (q (w 0x20d44f680150002 0x1f403580850abe 0x1fea033c00300ce 0x1cc43f687f90542) (w 0x157c41a801500ce 0x25a033c07d00d6 0xae41378cf900ae 0x49c00782b7005e)) (q (w 0x1d140858708805f 0x1ae10180c70e76 0x3d203ec60300cd 0xe2404280878076) (w 0x25ac017408f8002 0x54111806b19d2 0x594007800313da 0x23c000800b106a)))) (q (q (q (w 0x181c001806700fa 0x10c001801d00ce 0xe2401c40038002 0xef40e780ea802b) (w 0xc017c0350002 0x19428940398c02 0x19e0e7852c8087 0xe401a8001077a)) (q (w 0x157c4bb40038006 0x282413081010702 0xe61de88350a26 0x10e00081270085) (w 0x405785590a59 0xef40e781a480d7 0x23e141807d8002 0x21d4049c06303f5))) (q (q (w 0x256007878910b6 0x218444d88eb10f5 0x1cfc4758746812f 0x33744de40998e76) (w 0x2c0416d8381009e 0x41c48031001e 0x1fd447587ec809f 0x25c04c804f0fd2)) (q (w 0x182c41a89830abe 0x181401886090012 0xc0268001001e 0x114049873a8013) (w 0x13e3028002808b 0x61c0d78245022d 0x18c03a8d4f00de 0x2184060800f080a))))) (q (q (q (q (w 0x147c2868537117e 0x406080830d9e 0x140c022800f036a 0xaf410980950102) (w 0xbe40078009009a 0x13c00080030c12 0x1e3c4708782808b 0x114394877f0f12)) (q (w 0xc30482f90012 0x40e4804f0002 0x1542022c003009a 0x18ec4b9849103f2) (w 0x5c43a406f9aea 0x18744b98a3500de 0x5e0078d750c76 0x249c5318b7b0e31))) (q (q (w 0x215421e80830d7e 0x3c00b885d10b6 0x5e00188350002 0x18c3a884d715e1) (w 0x1cec3a387450e7e 0x5e41a800f002e 0xbb43c18cd50111 0x8043f6406f8e52)) (q (w 0x15bc3f487310fe6 0x1804037801700eb 0x1144c18835001e 0x5e0048003009a) (w 0x1acc48a85f113ed 0x225c43a889511a2 0x35d45ee863b1172 0x17c435f891480df)))) (q (q (q (w 0x215443180530106 0x1bc65b885b10c2 0x1cfa029c00f0002 0x1cec3a587450042) (w 0xc026800f00a6 0x1e0c054855080a7 0x1ca417687890f1e 0x1dd2029c00f00a6)) (q (w 0x5c2af805300ea 0x3c02288351306 0x260048003009a 0x26004860b0005) (w 0xc00086090029 0x1b407540178012 0xc0048609006a 0x330c00d8bcc808b))) (q (q (w 0xef40e7801280a7 0x1441b740138002 0x7c443d82db0072 0x3c02980130e7e) (w 0x260c41a80170012 0x1140278003009a 0x19ca009c0030c16 0x5e01a83bd039e)) (q (w 0x4e00480010026 0x20d44c1801b0fd9 0x2400081c90c16 0x4c02787f90eea) (w 0x2c004c003009a 0xe24043400b8002 0x4e00180010c12 0x13740b18baf0e39)))))) (q (q (q (q (q (w 0x6e42d8765112e 0xe1416d803d0689 0x40078ddb1bae 0xd14502846e8073) (w 0x1afc359867112f2 0xecc00d803914c6 0x56400780c715ae 0x157c00188350026)) (q (w 0x24093804f0016 0x26c45be82488037 0x1d1439384bd0d66 0x6c39d874d0e96) (w 0x20d40098159001e 0x24027800b0006 0x21ec16d808a8037 0x20d4009801b0e7e))) (q (q (w 0x4e027800b0abe 0x49c009802300f9 0x59c00580090006 0x72005c0030012) (w 0xc004800b009a 0x4cc10981188007 0x260008389057a 0x337443b824d1281)) (q (w 0x2e3c1881f179a 0x4e40d80fd0ea1 0x36644e68063196d 0x2afc4668a028037) (w 0x1e2c7248dc31122 0xb842028636803b 0x1b3445b80328047 0x81416784228067)))) (q (q (q (w 0x247466f89710312 0x740698abf035a 0x1ed442e8d191106 0x43c588271c92) (w 0x3dc015401d801e 0x1fec3fa856f0fd2 0x1e5c3f787e30fda 0xbc410980b68057)) (q (w 0xe60008003057a 0x1ab4367861d006d 0x303c55f80830c76 0x3c5f8881b104a) (w 0x209201bc0d30002 0xf640d882b0042 0x312c00d829b0bad 0x225416b848f0692))) (q (q (w 0x234403181870706 0x1160698ce10c76 0x8944b8804108dd 0xffc02281b5070a) (w 0x28d402d842d01ae 0x18c670863b12e6 0x10641a80d3001e 0x512022c66507c9)) (q (w 0x1acc32089b1000e 0x7ac4fd404f8d7e 0x116247804480a3 0x2ac2009c013104d) (w 0x39146ef8d87007e 0x17c431403f913a 0x3674034803f1bf2 0x21f2009c00f0026))))) (q (q (q (q (w 0x4c40f88771bf2 0x197433a86b30096 0x18f445c863313b2 0x3c0698adf0c72) (w 0x40408e802b01fe 0x3c000803100f6 0x4e01c88350b96 0x349c62982070a8d)) (q (w 0xe0c0118187128a 0x9340698063080a 0x9c56f4023859e 0x400788b912d2) (w 0x105c279402781a6 0x379c66c85f90f6e 0x20c35f80270cea 0x215c3d488631282))) (q (q (w 0xb4c0118cb710b6 0xdc005824d0036 0x3c00080d3003a 0x3c01588350b96) (w 0x1962005c0130072 0x195c3db8a57041a 0x1b0c362805d0746 0x62462985390a76)) (q (w 0xcc6aa824d044a 0x1dfc66a8791036a 0x1dd43c187890f16 0x2c3b787850ef2) (w 0x401c88350026 0x37e2005c60d001e 0x3aa009c4dd129e 0x2c1de81cf006a)))) (q (q (q (w 0xf0c142400b8002 0x41c482650a5a 0x14b200dc00b0c02 0xc000801d81b2) (w 0x2182011c2530c02 0x1044318da7008a 0x3c0698ceb007a 0x90c0284027906a)) (q (w 0xb7c3db835b0c36 0x13c02280ab05c6 0x1fec01080cb01a2 0x1fe43f487f30ade) (w 0x1e5c3f787e30fda 0x15fc0118835004e 0x2c300801b001e 0x11400e88348043))) (q (q (w 0x283c3c1878f0f22 0x6c12980210ef2 0x2c30080030002 0xef401a80668037) (w 0x400586010036 0x3ac300852c8017 0x40058255062e 0x2f6200dc6030017)) (q (w 0x1c5411182bf00fe 0x5dc4138001001e 0x276432e881b0006 0x206c5f88ce10c7a) (w 0x20d400787e301a6 0x2c30380150012 0x17c721401d8002 0x34c02c82d71b4e))))))) (q (q (q (q (q (w 0x67462f40218036 0x27ec0d581e918ae 0x1d54126832f135e 0x1fec02a87f50ade) (w 0x181c00a801d0042 0x3c1c48009106a 0x2600d800b0002 0x209c29b81771a81)) (q (w 0x1f8c41281b50006 0x2c40d8607001e 0x56004801b1056 0x3cc1a783d30d31) (w 0x2c0008065002a 0x76109852c802b 0x425782bd0146 0x92c70940218006))) (q (q (w 0x32340da811b1282 0x34c0b6817717aa 0x8e007800301e2 0x35344f9869b000d) (w 0xcbc0bb8711000a 0x1fcc2b787e90eaa 0x1e5c3f787fb00aa 0x16001800f0046)) (q (w 0xd40e781b306e1 0x8441a8005077a 0x2c0008009002a 0xcbc11940058036) (w 0x6d40018bd5135e 0x1e007870d0496 0x1a004c001002d 0xc004879102ee)))) (q (q (q (w 0xc43c487790016 0x1cc00287750002 0x1804093807a800b 0xecc0304007800a) (w 0x1a6c35f843909ea 0x103c02b824d005a 0x14042860c8013 0x5740014007800e)) (q (w 0x1dc002400b800a 0x10c0148024802b 0x1c0058005001e 0x1d7c004870a802f) (w 0x3c009800302aa 0x5441a801103ba 0x154c00b800f000a 0x20d2004c0070016))) (q (q (w 0x154c00482f9008e 0x1c00582230002 0x1c2004c02f001e 0x209438a881b126a) (w 0x165c0224013903e 0x30f200bc71b0e46 0x3fc675832f12c6 0x3c00980170496)) (q (w 0x5400888350c02 0x554004800b000e 0x642005c0050006 0x1ac5918123023e) (w 0x180400180dd0032 0x1c004808f0002 0xc0b080050016 0x36c00f4007800a))))) (q (q (q (q (w 0xc0008005000e 0x140ba8002800b 0xec30280bc800f 0x400286090712) (w 0x14dc01985208013 0x1e3c3c582ed036a 0x1dd43c1877f0f12 0x140268009001e)) (q (w 0x1acc37c81068017 0x4e31e88b90cba 0x1dfc3c4810b0f15 0x2f540098abf0e1a) (w 0x1374027808c8027 0x1c443f9875504ee 0x4c3ba87970fd2 0x442a9883504ba))) (q (q (w 0xc0b586010072 0x2f540048005009a 0x7200ac00f000e 0xc00082bd01b2) (w 0x216a000c009002a 0x47421681e3027a 0x4c06980910252 0x1c0ee855317aa)) (q (w 0x24002804d001e 0x1fcc4c382c08027 0x2c00987e90fea 0x77400a8bd50022) (w 0x3c0038001106a 0x18240048005009a 0x14001815f000a 0x3c03c80488003)))) (q (w 0x18240008035000e 0x14001815f000a 0x34001800502f2 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h67 h80 h95 h109 h117 h123 h125 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576148 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4052,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1070,Z2014,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R Z352 u67 67),Z4142,(R Z352 u67 67),(R Z352 u67 67)⟩,Z1274,(R Z2220 u123 123),Z3620⟩,⟨Z618,Z1447,(R u128 (R u80 Z2481 80) 128),Z3873⟩,⟨(R u80 Z829 80),Z1746,Z2878,Z3970⟩⟩,⟨⟨⟨Z184,Z4071,Z184,Z184⟩,(R u82 Z1120 82),Z2047,Z3337⟩,⟨⟨(R u65 Z441 65),(R Z4166 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1319 82),Z2242,Z3704⟩,⟨(R u109 Z657 109),Z1503,(R (R Z2619 u55 55) u59 59),Z3915⟩,⟨(R u82 Z909 82),(R u34 Z1815 34),Z2932,Z3988⟩⟩,⟨⟨⟨Z249,Z4092,Z249,Z249⟩,Z1182,(R u109 Z2103 109),Z3467⟩,⟨Z518,Z1381,Z2271,Z3765⟩,⟨Z735,(R (R Z1628 u31 31) u64 64),Z2664,Z3932⟩,⟨Z961,(R u117 Z1894 117),Z2994,(R Z4016 u126 126)⟩⟩,⟨⟨⟨Z318,Z4112,Z318,Z318⟩,Z1215,(R u98 Z2158 98),Z3543⟩,⟨Z550,Z1411,(R u109 Z2356 109),Z3829⟩,⟨(R u80 Z810 80),(R u98 (R u65 Z1689 65) 98),(R u117 Z2745 117),Z3952⟩,⟨(R u82 Z1009 82),(R u98 Z1949 98),Z3113,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4057,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1082 18),Z2021,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R u80 Z387 80),Z4148,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1285,Z2224,Z3639⟩,⟨Z630,(R u61 Z1465 61),Z2538,Z3895⟩,⟨(R u18 (R u1 Z840 1) 18),Z1778,(R (R Z2884 u55 55) u64 64),Z3975⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4076,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1135,Z2058,Z3397⟩,⟨(R u65 Z449 65),(R u82 Z1328 82),Z2253,Z3721⟩,⟨(R u109 Z663 109),Z1513,Z2636,Z3919⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),Z2958,Z3993⟩⟩,⟨⟨⟨Z287,Z4098,Z287,Z287⟩,Z1189,Z2117,Z3493⟩,⟨Z524,(R (R Z1392 u95 95) u123 123),(R u109 Z2311 109),Z3787⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1632 u16 16) u64 64),Z2673,Z3937⟩,⟨(R Z969 u67 67),(R u34 Z1911 34),(R Z3017 u126 126),Z4020⟩⟩,⟨⟨⟨Z330,Z4118,Z330,Z330⟩,Z1224,Z2179,Z3572⟩,⟨(R Z559 u67 67),Z1423,(R u109 Z2364 109),Z3842⟩,⟨(R u80 Z814 80),(R u34 Z1723 34),(R (R u117 Z2751 117) u125 125),Z3958⟩,⟨Z1023,(R (R Z1979 u47 47) u55 55),(R u63 (R u61 Z3128 61) 63),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4062,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1094 18),Z2039,Z3318⟩,⟨⟨Z406,Z4154,Z406,Z406⟩,(R u18 Z1297 18),Z2230,Z3670⟩,⟨Z647,Z1490,(R u34 (R u18 Z2561 18) 34),Z3901⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1795 u67 67),(R u128 Z2903 128),(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4080,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1155 u31 31) u55 55),(R Z2089 u45 45),Z3445⟩,⟨Z460,Z1341,Z2257,Z3756⟩,⟨Z677,Z1527,(R (R Z2645 u119 119) u123 123),Z3923⟩,⟨Z926,(R u98 Z1841 98),(R (R Z2964 u123 123) u125 125),Z4004⟩⟩,⟨⟨⟨Z300,(R Z4102 u126 126),Z300,Z300⟩,Z1197,(R u34 Z2128 34),Z3517⟩,⟨Z530,Z1397,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3793⟩,⟨Z761,(R u128 (R u80 Z1648 80) 128),Z2682,Z3942⟩,⟨(R u18 Z983 18),(R u34 Z1918 34),Z3091,Z4025⟩⟩,⟨⟨⟨Z340,(R Z4123 u126 126),Z340,Z340⟩,Z1239,(R (R Z2196 u47 47) u59 59),Z3579⟩,⟨Z565,Z1427,(R (R Z2456 u47 47) u64 64),Z3860⟩,⟨(R u80 Z818 80),(R u98 Z1732 98),Z2768,Z3962⟩,⟨Z1052,Z1988,(R u61 Z3183 61),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4066,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1109 82),Z2043,Z3327⟩,⟨⟨(R u1 Z421 1),Z4162,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1305 18),Z2236,Z3686⟩,⟨Z652,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3906⟩,⟨(R u82 Z902 82),(R u34 Z1810 34),(R u61 Z2918 61),Z3984⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4086,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1178 u119 119),(R u109 Z2096 109),Z3462⟩,⟨(R Z511 u66 66),(R (R Z1366 u31 31) u59 59),Z2266,Z3761⟩,⟨(R u80 Z709 80),Z1534,Z2653,Z3927⟩,⟨Z941,(R u117 (R u109 Z1886 109) 117),Z2977,Z4011⟩⟩,⟨⟨⟨Z314,Z4107,Z314,Z314⟩,Z1211,(R u98 Z2148 98),Z3536⟩,⟨Z542,Z1402,Z2341,Z3813⟩,⟨(R u80 Z806 80),(R u34 (R u1 Z1663 1) 34),Z2699,Z3946⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),(R (R Z3096 u59 59) u64 64),Z4030⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4138,(R Z347 u67 67),(R Z347 u67 67)⟩,Z1265,Z2211,Z3616⟩,⟨(R u80 Z596 80),Z1436,(R u128 Z2473 128),Z3866⟩,⟨(R u80 Z822 80),(R u98 Z1739 98),(R u117 Z2789 117),Z3966⟩,⟨Z1063,(R (R Z2009 u111 111) u119 119),(R u61 Z3187 61),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4053,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1076,Z2016,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z353,Z4145,Z353,Z353⟩,Z1277,(R (R Z2221 u111 111) u123 123),Z3632⟩,⟨Z619,(R u61 Z1454 61),Z2488,Z3874⟩,⟨(R u18 (R u1 Z833 1) 18),Z1751,(R (R Z2880 u55 55) u64 64),Z3972⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4072,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u82 Z1121 82),Z2052,Z3339⟩,⟨⟨(R u65 Z443 65),(R Z4167 u126 126),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1322 82),Z2243,Z3706⟩,⟨Z658,Z1504,(R (R Z2620 u55 55) u59 59),Z3916⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),Z2946,Z3989⟩⟩,⟨⟨⟨Z261,Z4095,Z261,Z261⟩,Z1184,Z2106,Z3488⟩,⟨Z519,(R (R Z1389 u95 95) u123 123),Z2275,Z3773⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2665,Z3933⟩,⟨(R Z964 u67 67),(R u117 (R u109 Z1898 109) 117),Z2995,Z4017⟩⟩,⟨⟨⟨Z320,(R Z4113 u126 126),Z320,Z320⟩,Z1216,(R u98 Z2160 98),Z3559⟩,⟨Z551,Z1412,(R u109 Z2357 109),Z3830⟩,⟨(R u80 Z811 80),(R u98 (R u65 Z1692 65) 98),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3954⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),(R u128 Z3114 128),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4058,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1083 18),Z2025,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R u80 Z388 80),Z4150,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1286,Z2226,Z3641⟩,⟨Z632,(R u61 Z1466 61),(R u34 (R u18 Z2551 18) 34),Z3896⟩,⟨(R u82 (R u65 Z859 65) 82),Z1780,(R u128 Z2896 128),Z3977⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4077,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1151 u31 31) u55 55),Z2063,Z3399⟩,⟨(R u65 Z450 65),(R u82 Z1329 82),Z2254,Z3722⟩,⟨(R u109 Z664 109),Z1514,(R (R Z2641 u119 119) u123 123),Z3920⟩,⟨Z917,(R u98 Z1836 98),(R (R Z2959 u123 123) u125 125),Z3994⟩⟩,⟨⟨⟨Z293,Z4099,Z293,Z293⟩,Z1190,(R u34 Z2119 34),Z3495⟩,⟨Z525,(R (R Z1393 u95 95) u123 123),(R u109 Z2320 109),Z3789⟩,⟨(R u80 Z751 80),(R u80 Z1644 80),Z2679,Z3938⟩,⟨(R u18 Z972 18),(R u34 Z1912 34),Z3071,Z4021⟩⟩,⟨⟨⟨Z334,Z4120,Z334,Z334⟩,Z1227,(R (R Z2191 u47 47) u59 59),Z3575⟩,⟨(R Z560 u67 67),Z1424,(R Z2381 u126 126),Z3849⟩,⟨(R u80 Z815 80),(R u34 (R Z1729 u2 2) 34),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3959⟩,⟨Z1026,(R (R Z1982 u47 47) u55 55),(R u63 (R u61 Z3137 61) 63),Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4063,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,(R u18 Z1095 18),Z2040,Z3321⟩,⟨⟨(R u1 Z408 1),Z4155,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1299 18),Z2231,Z3680⟩,⟨(R u109 Z648 109),(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3902⟩,⟨(R u18 Z896 18),(R Z1796 u67 67),(R u128 Z2905 128),Z3981⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4081,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1161,(R u109 Z2091 109),Z3452⟩,⟨Z471,Z1349,Z2258,Z3758⟩,⟨Z680,Z1528,(R (R Z2646 u119 119) u123 123),Z3924⟩,⟨Z934,Z1852,Z2965,Z4006⟩⟩,⟨⟨⟨Z308,Z4103,Z308,Z308⟩,Z1200,(R u34 Z2132 34),Z3521⟩,⟨Z531,Z1399,(R (R u109 Z2327 109) u125 125),Z3794⟩,⟨(R (R Z776 u95 95) u111 111),(R u128 (R u80 Z1651 80) 128),Z2693,Z3943⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),(R (R Z3092 u59 59) u64 64),Z4026⟩⟩,⟨⟨⟨Z341,Z4134,Z341,Z341⟩,Z1241,Z2198,Z3613⟩,⟨(R Z586 u16 16),Z1428,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3861⟩,⟨(R u80 Z819 80),(R u98 Z1735 98),(R Z2778 u53 53),Z3963⟩,⟨(R u117 Z1053 117),Z1997,(R u61 Z3184 61),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4067,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1113 82),Z2044,Z3328⟩,⟨⟨(R u1 Z423 1),Z4163,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1306 18),Z2239,Z3688⟩,⟨(R u109 Z653 109),Z1500,Z2594,Z3909⟩,⟨(R u82 Z903 82),(R u34 Z1811 34),(R u61 Z2919 61),Z3985⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4087,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1179 u95 95) u119 119),(R u109 Z2097 109),Z3463⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),Z2268,Z3762⟩,⟨(R u80 Z713 80),(R Z1552 u126 126),Z2654,Z3928⟩,⟨Z948,(R u109 Z1887 109),Z2981,Z4012⟩⟩,⟨⟨⟨Z315,Z4108,Z315,Z315⟩,Z1212,(R u98 Z2151 98),Z3539⟩,⟨Z544,Z1404,Z2343,Z3823⟩,⟨(R u80 Z807 80),(R u34 (R u1 Z1666 1) 34),(R u117 Z2732 117),Z3947⟩,⟨(R u82 Z999 82),(R u98 Z1942 98),(R u128 Z3108 128),Z4031⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4139,(R Z348 u67 67),(R Z348 u67 67)⟩,Z1268,(R (R Z2217 u111 111) u123 123),Z3617⟩,⟨(R u80 Z604 80),Z1439,(R u80 Z2474 80),Z3868⟩,⟨(R u80 Z823 80),(R u98 Z1740 98),Z2795,Z3967⟩,⟨(R u117 Z1064 117),(R (R Z2010 u111 111) u119 119),Z3196,(R Z4049 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4054,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1077 18),Z2019,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R Z377 u16 16),Z4146,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1280,(R (R Z2222 u111 111) u123 123),Z3635⟩,⟨Z620,(R u61 Z1456 61),(R Z2513 u53 53),Z3875⟩,⟨(R u18 (R u1 Z836 1) 18),Z1763,(R (R Z2881 u55 55) u64 64),Z3973⟩⟩,⟨⟨⟨Z194,Z4073,Z194,Z194⟩,Z1126,Z2053,Z3341⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),Z2250,Z3716⟩,⟨(R u109 Z659 109),Z1510,Z2623,(R Z3917 u126 126)⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),Z2947,Z3991⟩⟩,⟨⟨⟨Z262,Z4096,Z262,Z262⟩,Z1186,(R u109 Z2109 109),Z3489⟩,⟨Z520,(R (R Z1390 u95 95) u123 123),(R u109 Z2307 109),Z3774⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2670,Z3934⟩,⟨(R Z966 u67 67),(R u34 Z1906 34),Z3001,Z4018⟩⟩,⟨⟨⟨Z328,Z4115,Z328,Z328⟩,Z1217,Z2170,Z3560⟩,⟨Z554,Z1413,(R u109 Z2359 109),Z3831⟩,⟨(R u80 Z812 80),(R u98 (R u65 Z1694 65) 98),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3955⟩,⟨(R u82 Z1012 82),Z1955,(R Z3121 u123 123),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4059,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1087 18),Z2028,(R u128 (R Z3316 u126 126) 128)⟩,⟨⟨(R u80 Z399 80),(R Z4151 u126 126),(R u80 Z399 80),(R u80 Z399 80)⟩,(R u18 Z1290 18),Z2228,Z3661⟩,⟨(R Z643 u45 45),(R u61 Z1467 61),(R u34 (R u18 Z2557 18) 34),Z3897⟩,⟨(R u82 (R u65 Z862 65) 82),Z1789,(R u128 Z2899 128),Z3978⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4078 u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1153 u31 31) u55 55),Z2064,Z3434⟩,⟨(R u65 Z452 65),(R u82 Z1331 82),Z2255,Z3724⟩,⟨Z665,Z1515,(R (R Z2642 u119 119) u123 123),Z3921⟩,⟨Z922,(R u98 Z1837 98),(R (R Z2960 u123 123) u125 125),Z3996⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4100,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1191,(R u34 Z2122 34),Z3496⟩,⟨Z528,Z1394,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3791⟩,⟨(R u80 Z752 80),(R u128 Z1645 128),Z2680,(R Z3939 u126 126)⟩,⟨(R u18 Z981 18),(R u34 Z1916 34),Z3085,Z4022⟩⟩,⟨⟨⟨Z335,Z4121,Z335,Z335⟩,Z1234,(R (R Z2193 u47 47) u59 59),Z3577⟩,⟨(R Z562 u67 67),Z1425,Z2435,Z3854⟩,⟨(R u80 Z816 80),(R u98 Z1730 98),Z2753,(R Z3960 u126 126)⟩,⟨(R Z1048 u53 53),(R (R Z1983 u47 47) u55 55),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4064 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1103 82),Z2041,Z3324⟩,⟨⟨(R u1 Z411 1),Z4156,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1302 18),Z2233,Z3683⟩,⟨Z650,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3903⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,(R Z2908 u119 119),Z3982⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4082,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1167,Z2093,Z3458⟩,⟨Z472,(R (R Z1363 u31 31) u59 59),Z2259,Z3759⟩,⟨(R Z694 u16 16),Z1529,Z2647,Z3925⟩,⟨Z935,(R (R Z1877 u45 45) u53 53),Z2966,Z4009⟩⟩,⟨⟨⟨Z309,Z4105,Z309,Z309⟩,Z1202,(R u34 Z2134 34),Z3524⟩,⟨Z539,Z1400,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3799⟩,⟨(R u80 Z804 80),(R u128 (R u80 Z1652 80) 128),Z2696,Z3944⟩,⟨(R u18 Z986 18),(R u98 Z1932 98),(R (R Z3093 u59 59) u64 64),Z4027⟩⟩,⟨⟨⟨Z342,Z4135,Z342,Z342⟩,Z1260,Z2200,Z3614⟩,⟨(R Z588 u16 16),Z1429,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3863⟩,⟨(R u80 Z820 80),(R u98 Z1736 98),(R u117 Z2782 117),Z3964⟩,⟨(R u117 Z1058 117),(R (R Z2005 u111 111) u119 119),(R u61 Z3185 61),Z4046⟩⟩⟩,⟨⟨⟨⟨Z146,Z4068,Z146,Z146⟩,(R u82 Z1115 82),Z2045,Z3333⟩,⟨⟨(R u1 Z426 1),(R Z4164 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1311,Z2240,Z3697⟩,⟨(R u109 Z654 109),Z1501,(R (R Z2615 u55 55) u59 59),Z3912⟩,⟨(R u82 Z906 82),(R u34 Z1813 34),Z2922,Z3986⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4090,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1180 u95 95) u119 119),Z2100,Z3464⟩,⟨Z513,Z1369,Z2269,Z3763⟩,⟨Z716,Z1606,Z2655,Z3929⟩,⟨Z950,(R u117 (R u109 Z1892 109) 117),Z2989,Z4014⟩⟩,⟨⟨⟨Z316,Z4110,Z316,Z316⟩,Z1213,(R u98 Z2154 98),Z3540⟩,⟨Z545,Z1406,Z2345,Z3826⟩,⟨(R u80 Z808 80),(R u34 (R u1 Z1668 1) 34),(R u117 Z2733 117),Z3948⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),(R u128 Z3109 128),Z4032⟩⟩,⟨⟨⟨(R Z349 u67 67),(R Z4140 u126 126),(R Z349 u67 67),(R Z349 u67 67)⟩,Z1271,(R Z2218 u111 111),Z3618⟩,⟨Z607,Z1440,(R u128 (R u80 Z2477 80) 128),Z3871⟩,⟨(R u80 Z826 80),(R u98 Z1742 98),(R Z2805 u126 126),Z3968⟩,⟨(R u117 Z1065 117),Z2011,Z3197,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4056,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1081 18),Z2020,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R Z378 u16 16),Z4147,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1282,Z2223,Z3637⟩,⟨Z621,(R u61 Z1457 61),(R u117 Z2525 117),Z3881⟩,⟨(R u18 (R u1 Z838 1) 18),Z1777,(R (R Z2883 u55 55) u64 64),Z3974⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4075,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1129,Z2056,Z3395⟩,⟨(R u65 Z447 65),(R u82 Z1325 82),Z2252,Z3719⟩,⟨(R u109 Z660 109),Z1512,Z2624,Z3918⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),Z2948,Z3992⟩⟩,⟨⟨⟨Z283,Z4097,Z283,Z283⟩,Z1187,Z2114,Z3491⟩,⟨Z522,(R Z1391 u123 123),(R u109 Z2309 109),Z3784⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2671,Z3936⟩,⟨(R Z967 u67 67),(R u34 Z1910 34),(R Z3016 u126 126),Z4019⟩⟩,⟨⟨⟨Z329,Z4117,Z329,Z329⟩,Z1218,Z2174,Z3564⟩,⟨Z557,Z1421,(R u109 Z2362 109),Z3832⟩,⟨(R u80 Z813 80),(R u98 (R u65 Z1695 65) 98),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3957⟩,⟨Z1021,Z1958,(R u63 (R u61 Z3125 61) 63),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4061,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1088 18),Z2031,Z3317⟩,⟨⟨Z402,(R Z4152 u126 126),Z402,Z402⟩,(R u18 Z1293 18),Z2229,Z3665⟩,⟨Z645,Z1481,(R u34 (R u18 Z2560 18) 34),Z3900⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1794 u67 67),(R u128 Z2900 128),Z3979⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4079,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1154 u31 31) u55 55),Z2068,Z3439⟩,⟨Z455,(R u82 Z1332 82),Z2256,Z3745⟩,⟨Z671,Z1516,(R Z2643 u119 119),Z3922⟩,⟨Z924,(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125),Z4000⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4101 u126 126),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1192,(R u34 Z2125 34),Z3498⟩,⟨Z529,Z1395,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3792⟩,⟨(R u80 Z755 80),(R u80 Z1646 80),Z2681,Z3940⟩,⟨(R u18 Z982 18),(R u34 Z1917 34),Z3087,Z4023⟩⟩,⟨⟨⟨Z336,Z4122,Z336,Z336⟩,Z1235,(R (R Z2195 u47 47) u59 59),Z3578⟩,⟨(R Z564 u67 67),Z1426,Z2446,Z3858⟩,⟨(R u80 Z817 80),(R u98 Z1731 98),Z2767,Z3961⟩,⟨Z1051,(R (R Z1984 u47 47) u55 55),(R u61 Z3182 61),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4065,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1107 82),Z2042,Z3325⟩,⟨⟨(R u1 Z417 1),(R Z4157 u126 126),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1303 18),Z2235,Z3684⟩,⟨(R u109 Z651 109),(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3904⟩,⟨(R u82 Z901 82),(R u34 Z1802 34),Z2912,Z3983⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4085,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1177 u95 95) u119 119),Z2094,Z3460⟩,⟨(R Z510 u66 66),(R (R Z1364 u31 31) u59 59),Z2265,Z3760⟩,⟨(R Z695 u16 16),Z1532,Z2652,Z3926⟩,⟨Z937,(R u117 Z1881 117),Z2969,Z4010⟩⟩,⟨⟨⟨Z310,Z4106,Z310,Z310⟩,Z1210,(R u98 Z2145 98),Z3525⟩,⟨Z541,Z1401,Z2329,Z3800⟩,⟨(R u80 Z805 80),Z1659,Z2697,Z3945⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),(R (R Z3094 u59 59) u64 64),Z4028⟩⟩,⟨⟨⟨Z346,Z4137,Z346,Z346⟩,Z1262,Z2205,Z3615⟩,⟨(R Z590 u16 16),Z1430,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3864⟩,⟨(R u80 Z821 80),(R u98 Z1737 98),(R u117 Z2783 117),Z3965⟩,⟨(R u117 Z1059 117),(R (R Z2008 u111 111) u119 119),(R u61 Z3186 61),Z4047⟩⟩⟩,⟨⟨⟨⟨Z159,Z4070,Z159,Z159⟩,(R u82 Z1119 82),Z2046,Z3335⟩,⟨⟨(R u65 Z440 65),Z4165,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1316 82),Z2241,Z3703⟩,⟨Z656,Z1502,(R (R Z2616 u55 55) u59 59),Z3914⟩,⟨(R u82 Z907 82),(R u34 Z1814 34),(R u61 Z2931 61),Z3987⟩⟩,⟨⟨⟨Z244,Z4091,Z244,Z244⟩,(R (R Z1181 u95 95) u119 119),(R u109 Z2102 109),Z3465⟩,⟨Z515,Z1370,Z2270,Z3764⟩,⟨Z724,Z1617,Z2656,Z3931⟩,⟨Z952,(R u109 Z1893 109),Z2990,(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z317,Z4111,Z317,Z317⟩,Z1214,(R u98 Z2157 98),Z3542⟩,⟨Z548,Z1407,(R Z2354 u45 45),Z3828⟩,⟨(R u80 Z809 80),(R u34 (R u1 Z1669 1) 34),(R u117 Z2736 117),Z3949⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),(R u128 Z3110 128),(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4141,(R Z351 u67 67),(R Z351 u67 67)⟩,Z1273,(R (R Z2219 u111 111) u123 123),Z3619⟩,⟨Z615,Z1446,(R u128 (R u80 Z2480 80) 128),Z3872⟩,⟨(R u80 Z827 80),(R u98 (R Z1745 u66 66) 98),Z2859,Z3969⟩,⟨(R u117 Z1069 117),Z2013,(R Z3203 u64 64),Z4051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
