import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2400306 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 95667980976156) (lf 90119) (lf 90119)) (lf 1360112928808026126) (lf 1080978823225868432) (lf 66528305946681)) (node (node (lf 9961448974183116652550) (lf 117659958689846) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1396146674501730326) (lf 53332287234073) (lf 3522841)) (node (node (lf 119309428007061) (lf 827488) (lf 119309428007061) (lf 119309428007061)) (lf 1728707) (lf 63229100089443) (lf 3440975)) (node (lf 100616656707719) (lf 99740291179273090748661770) (lf 139104396091597) (lf 3228021))) (node (node (node (lf 1543626759) (lf 11677319203) (lf 1543626759) (lf 1543626759)) (lf 7583703081) (lf 133605361377491) (lf 2072795)) (node (node (lf 13892968591) (lf 14631329882) (lf 13892968591) (lf 13892968591)) (lf 3825639449) (lf 51133398278219) (lf 3309863)) (node (node (lf 14698111115) (lf 16643981413) (lf 14698111115) (lf 14698111115)) (lf 1630279) (lf 57731273482279) (lf 3391835)) (node (lf 7046832169) (lf 14027432139) (lf 132507057856689) (lf 3473789))) (node (node (node (lf 900812294652502150) (lf 1335397) (lf 900812294652502150) (lf 900812294652502150)) (lf 3691405331) (lf 14295916693) (lf 1056863)) (node (node (lf 3422773267) (lf 16912449603) (lf 3422773267) (lf 3422773267)) (lf 3422904347) (lf 1810525) (lf 3522871)) (node (node (lf 417827) (lf 136355683172466) (lf 417827) (lf 417827)) (lf 127008023109831) (lf 108807456308923179341512744) (lf 3408231)) (node (lf 7181033515) (lf 114912858300615) (lf 1666395090623021106) (lf 113259361976336))) (node (node (node (lf 13624369291) (lf 13087653934) (lf 13624369291) (lf 13624369291)) (lf 7852236853) (lf 12617996332616565440534) (lf 3326211)) (node (node (lf 117110136316053) (lf 15369683030) (lf 117110136316053) (lf 117110136316053)) (lf 139100905971869) (lf 995415378645057692) (lf 3547567)) (node (lf 1876141) (lf 14564270279) (lf 58830516477995) (lf 3244397)) (node (lf 12684992683) (lf 62128917192783) (lf 112434528969722038816768052) (lf 100065759117336)))) (node (node (node (node (lf 1204359) (lf 113260167282716) (lf 1204359) (lf 1204359)) (lf 96768768688270) (lf 63228026200147) (lf 13872528070710125068344)) (node (node (lf 9731956871) (lf 15369420854) (lf 9731956871) (lf 9731956871)) (lf 101167352135846) (lf 119311441764505) (lf 3375389)) (node (node (lf 1946378259) (lf 16107044960) (lf 1946378259) (lf 1946378259)) (lf 630857) (lf 1035953273856082082) (lf 3162451)) (node (lf 127005338427527) (lf 120410416439435) (lf 1080994217999302828) (lf 3252619))) (node (node (node (lf 4764917767) (lf 1597475) (lf 4764917767) (lf 4764917767)) (lf 132503030849709) (lf 8929206032956583854226) (lf 68727329366109)) (node (node (lf 10035389090457605750792) (lf 1597541) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 8120639513) (lf 12765570287955625001034) (lf 3408175)) (node (node (lf 10478164998020038606860) (lf 15435907174) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 56629748359175) (lf 1612345298024710182) (lf 3244381)) (node (lf 11342766217) (lf 14832771277) (lf 132506990739632) (lf 3408255))) (node (node (node (lf 5033287691) (lf 868387) (lf 5033287691) (lf 5033287691)) (lf 100617462112403) (lf 16443482325) (lf 8658067553)) (node (node (lf 14161191059) (lf 13825212494) (lf 14161191059) (lf 14161191059)) (lf 172626681348122) (lf 53332555816989) (lf 3391803)) (node (lf 1466531) (lf 7896134315035445444742) (lf 132506789404873) (lf 3539303)) (node (lf 95669055742114) (lf 114363102478534) (lf 134706483585203) (lf 9664503824))) (node (node (node (lf 112710479126669) (lf 11677728814) (lf 112710479126669) (lf 112710479126669)) (lf 16443154611) (lf 118761685926086) (lf 3482023)) (node (node (lf 47830433718291) (lf 133055269191766) (lf 47830433718291) (lf 47830433718291)) (lf 175925887434800) (lf 6510338127) (lf 3260741)) (node (lf 30239724216359) (lf 15638077641) (lf 1630361895557480490) (lf 3375473)) (node (lf 11879686285) (lf 53331750395921) (lf 136905641320661) (lf 117657945423896)))) (node (node (node (node (lf 1335435) (lf 10469810204) (lf 1335435) (lf 1335435)) (lf 3288719405) (lf 102157552558725185994768402) (lf 136905641107641)) (node (node (lf 13892722831) (lf 133053121708086) (lf 13892722831) (lf 13892722831)) (lf 12282380454) (lf 136903762026649) (lf 3195173)) (node (node (lf 6107127819) (lf 15435874405) (lf 6107127819) (lf 6107127819)) (lf 1745091) (lf 860261) (lf 3359063)) (node (lf 8486322021408760414342) (lf 5436448843) (lf 62129722695729) (lf 3506553))) (node (node (node (lf 11208351879) (lf 13825761358) (lf 11208351879) (lf 11208351879)) (lf 132503030833297) (lf 7852433491) (lf 14020102025498824900668)) (node (node (lf 14026940559) (lf 868419) (lf 14026940559) (lf 14026940559)) (lf 136901614297257) (lf 12765570287405265141786) (lf 3522863)) (node (node (lf 1286297) (lf 138553901154406) (lf 1286297) (lf 1286297)) (lf 56630687883271) (lf 127558852591782) (lf 3440993)) (node (lf 12416524425) (lf 1695823) (lf 1990771) (lf 3539327))) (node (node (node (lf 9597722763) (lf 16241279011) (lf 9597722763) (lf 9597722763)) (lf 1089970077883973778) (lf 48934106587207) (lf 1056889)) (node (node (lf 945853788618653843) (lf 13825294414) (lf 945853788618653843) (lf 945853788618653843)) (lf 499741) (lf 68725987057741) (lf 3522875)) (node (lf 434221) (lf 5436416071) (lf 136905372803273) (lf 3342697)) (node (lf 3288703019) (lf 113813011087502) (lf 133605898215603) (lf 131951059927056))) (node (node (node (lf 1171471) (lf 11677810734) (lf 1171471) (lf 1171471)) (lf 16443154581) (lf 53332287348821) (lf 3326221)) (node (node (lf 47832446984211) (lf 14630559834) (lf 47832446984211) (lf 47832446984211)) (lf 175930450837552) (lf 53332555800657) (lf 3211591)) (node (lf 56628540203047) (lf 50033081294923) (lf 62129722712109) (lf 3506545)) (node (lf 8707709976289488486540) (lf 132505178595533) (lf 136905641074869) (lf 126454038577176)))) (node (node (node (node (lf 873787397950750854) (lf 131951865233436) (lf 873787397950750854) (lf 873787397950750854)) (lf 62125695688721) (lf 118211795902611) (lf 136905573990584)) (node (node (lf 113811198697611) (lf 13826023502) (lf 113811198697611) (lf 113811198697611)) (lf 3825655833) (lf 1117012018962530456) (lf 3326245)) (node (node (lf 14698127515) (lf 16107044965) (lf 14698127515) (lf 14698127515)) (lf 1745101) (lf 1908965) (lf 3490135)) (node (lf 3825541159) (lf 7315529805) (lf 13577380161132188991536) (lf 3375485))) (node (node (node (lf 13745036271623) (lf 14631067738) (lf 13745036271623) (lf 13745036271623)) (lf 1466419) (lf 7852499029) (lf 16980549853)) (node (node (lf 5570207763) (lf 16241279043) (lf 5570207763) (lf 5570207763)) (lf 1116994424628740264) (lf 120410684874907) (lf 3359031)) (node (node (lf 10470228112) (lf 16912449642) (lf 10470228112) (lf 10470228112)) (lf 118211393167559) (lf 62129454243913) (lf 3539297)) (node (lf 1400875) (lf 12322785372643846045710) (lf 1666395641519816786) (lf 95667175669776))) (node (node (node (lf 10403045515) (lf 16912449571) (lf 10403045515) (lf 10403045515)) (lf 7852171315) (lf 47834326425623) (lf 3162371)) (node (node (lf 10182981059645284720658) (lf 138552290541646) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 8389107741) (lf 121510733455517) (lf 3440961)) (node (lf 1417385) (lf 7047094345) (lf 9150666052578913616040) (lf 3457387)) (node (lf 3288702989) (lf 44535523155985) (lf 66528306159701) (lf 85772107743256))) (node (node (node (lf 43431850270727) (lf 138550143057966) (lf 43431850270727) (lf 43431850270727)) (lf 31339772796951) (lf 66526426882073) (lf 3522833)) (node (node (lf 1253401) (lf 131956025983066) (lf 1253401) (lf 1253401)) (lf 680003) (lf 12987084341976450695248) (lf 3293515)) (node (lf 88859811084653856798556166) (lf 50033081278475) (lf 68727060930605) (lf 3424627)) (node (lf 26941189316623) (lf 132505178595473) (lf 9298276040562678857908) (lf 136349643374616))))) (node (node (node (node (node (lf 155655) (lf 100066027552796) (lf 155655) (lf 155655)) (lf 97318524477583) (lf 1728595) (lf 66527500640313)) (node (node (lf 9961593105863866925062) (lf 119858981978166) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 1396146124410372118) (lf 66526963769369) (lf 3162395)) (node (node (lf 14564139161) (lf 1876064) (lf 14564139161) (lf 14564139161)) (lf 1859779) (lf 106993846205060452603936802) (lf 3457359)) (node (lf 127005875314855) (lf 99740291233316286277107722) (lf 139104396091565) (lf 3277173))) (node (node (node (lf 2617368583) (lf 11678277678) (lf 2617368583) (lf 2617368583)) (lf 7583703057) (lf 120410953375891) (lf 1990875)) (node (node (lf 7600842263877932630150) (lf 786499) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 8120639541) (lf 51133398278171) (lf 3326247)) (node (node (lf 981870491076804746) (lf 16644874360) (lf 981870491076804746) (lf 981870491076804746)) (lf 47834058006599) (lf 1612345848116297798) (lf 3440987)) (node (lf 7046897705) (lf 14832738507) (lf 132507057660081) (lf 3539325))) (node (node (node (lf 1138699) (lf 1876131) (lf 1138699) (lf 1138699)) (lf 7717969971) (lf 14832836821) (lf 25636634718)) (node (node (lf 5570256915) (lf 16913031292) (lf 5570256915) (lf 5570256915)) (lf 172627352502314) (lf 53332555817045) (lf 3211577)) (node (node (lf 811043) (lf 138554706460786) (lf 811043) (lf 811043)) (lf 118211393151111) (lf 108807751456828358694338600) (lf 3424615)) (node (lf 7181000715) (lf 114912858300559) (lf 16443662563) (lf 117657408552976))) (node (node (node (lf 13624500363) (lf 113261375242286) (lf 13624500363) (lf 13624500363)) (lf 12416622771) (lf 119311441748167) (lf 3350935)) (node (node (lf 954862087250813074) (lf 126458199326806) (lf 954862087250813074) (lf 954862087250813074)) (lf 139100905906333) (lf 1135028616360984732) (lf 3178821)) (node (lf 1876149) (lf 15638012103) (lf 1630362445917470794) (lf 3309933)) (node (lf 11611234445) (lf 53331750412305) (lf 112434676543674628493180980) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 117658213859356) (lf 1335431) (lf 1335431)) (lf 96768768655502) (lf 63228026216531) (lf 13872528070709319761976)) (node (node (lf 96216999387271) (lf 126456051843126) (lf 96216999387271) (lf 96216999387271)) (lf 12349530290) (lf 136903762043081) (lf 3490077)) (node (node (lf 1946378251) (lf 16241279072) (lf 1946378251) (lf 1946378251)) (lf 11953940565911115726914) (lf 1089996469384528034) (lf 3277139)) (node (lf 127005875298439) (lf 927853687049044106) (lf 1135037413527748780) (lf 3375481))) (node (node (node (lf 4765048839) (lf 1335363) (lf 4765048839) (lf 4765048839)) (lf 97318524493969) (lf 1744981) (lf 68727329366077)) (node (node (lf 10035389090457605734408) (lf 1876163) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 94300641405253634983526424) (lf 104575551798932480008470554) (lf 3440943)) (node (node (lf 8117414155484147122316) (lf 131956831289446) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 56630687948871) (lf 128108608413863) (lf 3318163)) (node (lf 15637749927) (lf 15906513101) (lf 132506990543024) (lf 3441023))) (node (node (node (lf 2885902347) (lf 1335402) (lf 2885902347) (lf 2885902347)) (lf 133602945179827) (lf 16443416725) (lf 1056893)) (node (node (lf 12013756563) (lf 13825253454) (lf 12013756563) (lf 12013756563)) (lf 1548349) (lf 68725718605853) (lf 3440955)) (node (lf 1859747) (lf 8486430125394151096454) (lf 132506789404841) (lf 3178857)) (node (lf 94569476931722) (lf 936862535504150670) (lf 16309313747) (lf 15369109520))) (node (node (node (lf 112711552868493) (lf 11677769774) (lf 112711552868493) (lf 112711552868493)) (lf 12685090997) (lf 14497276102) (lf 3514795)) (node (node (lf 30238247673863) (lf 136353804124246) (lf 30238247673863) (lf 30238247673863)) (lf 1441222253529727024) (lf 6376087639) (lf 3293509)) (node (lf 56628003282983) (lf 15638143177) (lf 1941613) (lf 3408241)) (node (lf 15906250925) (lf 62128917192777) (lf 136905641320629) (lf 119856968712216)))) (node (node (node (node (lf 1597579) (lf 15369207836) (lf 1597579) (lf 1597579)) (lf 3288719401) (lf 102158438020455122562727954) (lf 136904835801273)) (node (node (lf 113811198713999) (lf 136351656640566) (lf 113811198713999) (lf 113811198713999)) (lf 1515577) (lf 136903761928345) (lf 3227941)) (node (node (lf 10404368996933625331722) (lf 15436914790) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 1679561) (lf 893029) (lf 3408215)) (node (lf 8486322024707295297670) (lf 6241755211) (lf 62129722499121) (lf 3539321))) (node (node (node (lf 13355835527) (lf 14362001443) (lf 13355835527) (lf 13355835527)) (lf 132503030800529) (lf 6241853525) (lf 14020102025498824769596)) (node (node (lf 14027202705) (lf 1597546) (lf 14027202705) (lf 14027202705)) (lf 136901614297241) (lf 121510733439131) (lf 3211569)) (node (node (lf 1286289) (lf 16107044970) (lf 1286289) (lf 1286289)) (lf 98530627489893313900199942) (lf 127008761233574) (lf 3473761)) (node (lf 15637881001) (lf 44535523139655) (lf 64329148555347) (lf 83572547584016))) (node (node (node (lf 10403029131) (lf 16241680498) (lf 10403029131) (lf 10403029131)) (lf 1482805) (lf 48934106587159) (lf 8657969249)) (node (node (lf 1220629) (lf 131955220676686) (lf 1220629) (lf 1220629)) (lf 1024061) (lf 53332555702301) (lf 3350935)) (node (lf 10773348927599370633250) (lf 5973286983) (lf 136905372803241) (lf 3359083)) (node (lf 4094009387) (lf 1712209) (lf 1099011914909499570) (lf 133050571571216))) (node (node (node (lf 25839664226315) (lf 131953073193006) (lf 25839664226315) (lf 25839664226315)) (lf 9002857885867424759956) (lf 53332287348809) (lf 3326223)) (node (node (lf 47832446984199) (lf 15369715802) (lf 47832446984199) (lf 47832446984199)) (lf 1597507) (lf 70925010313297) (lf 3342663)) (node (lf 56628003266567) (lf 58829174317131) (lf 68726792478797) (lf 3539313)) (node (lf 1433647) (lf 114912858316945) (lf 9298276040563618513076) (lf 10201415704)))) (node (node (node (node (lf 1105927) (lf 133051376877596) (lf 1105927) (lf 1105927)) (lf 3288702993) (lf 133605361361107) (lf 1121530463204868280)) (node (node (lf 11745222791) (lf 14362001475) (lf 11745222791) (lf 11745222791)) (lf 8120639543) (lf 1117012018962432152) (lf 3162407)) (node (node (lf 120407060603027) (lf 16108003440) (lf 120407060603027) (lf 120407060603027)) (lf 1876173) (lf 1941733) (lf 3539287)) (node (lf 2751782921) (lf 5436448781) (lf 13577380161132188794928) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 786467) (lf 84122371432583) (lf 84122371432583)) (lf 3691421747) (lf 14564368595) (lf 16980484317)) (node (node (lf 1812127763) (lf 16241942642) (lf 1812127763) (lf 1812127763)) (lf 1116994424494424216) (lf 14698569883) (lf 3408183)) (node (node (lf 1335331) (lf 133057014022256) (lf 1335331) (lf 1335331)) (lf 127007486189767) (lf 62129454243881) (lf 3162467)) (node (lf 3154485291) (lf 12322848423588720623630) (lf 1666395641519816754) (lf 100065222246416))) (node (node (node (lf 11476787339) (lf 16912769148) (lf 11476787339) (lf 11476787339)) (lf 4094107701) (lf 12617996333166656897094) (lf 3187075)) (node (node (lf 117108525670547) (lf 119861129461846) (lf 117108525670547) (lf 117108525670547)) (lf 8389107765) (lf 121510733389981) (lf 3473729)) (node (lf 1482921) (lf 7047159881) (lf 59930565173323) (lf 3506539)) (node (lf 7315267629) (lf 53331750412361) (lf 66528306159669) (lf 10200834072))) (node (node (node (lf 43433863553039) (lf 12214362166) (lf 43433863553039) (lf 43433863553039)) (lf 31339772698647) (lf 66526963769429) (lf 3277077)) (node (node (lf 48932092846101) (lf 133055537627226) (lf 48932092846101) (lf 48932092846101)) (lf 811075) (lf 12987084341976450662480) (lf 3342667)) (node (lf 88859811120682653817520134) (lf 58829174300683) (lf 110016382146554406048989228) (lf 3506547)) (node (lf 1360113478899417126) (lf 132505178579089) (lf 2039929) (lf 138548666662936))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10469531676) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218744414351) (lf 50033618231379) (lf 13872528070710125199448)) (node (node (lf 9731956875) (lf 12214599734) (lf 9731956875) (lf 9731956875)) (lf 101717107957927) (lf 103972048106303450790821912) (lf 3277083)) (node (node (lf 972878684850651272) (lf 15435874400) (lf 972878684850651272) (lf 972878684850651272)) (lf 630851) (lf 106994141352965631956762658) (lf 3490127)) (node (lf 100617059360903) (lf 120410416455883) (lf 132507057627309) (lf 3309941))) (node (node (node (lf 4764852231) (lf 12214255651) (lf 4764852231) (lf 4764852231)) (lf 91882494582086001678942224) (lf 133605092909203) (lf 16913416410)) (node (node (lf 44533509398541) (lf 1597536) (lf 44533509398541) (lf 44533509398541)) (lf 3825541145) (lf 51133398212635) (lf 3244331)) (node (node (lf 1286173) (lf 16912449637) (lf 1286173) (lf 1286173)) (lf 56630151028807) (lf 1612345848116297766) (lf 3473755)) (node (lf 11879653543) (lf 15906480331) (lf 132506789224625) (lf 3359103))) (node (node (node (lf 1812062219) (lf 15435874339) (lf 1812062219) (lf 1812062219)) (lf 7717937171) (lf 16443449557) (lf 8658067577)) (node (node (lf 5570453523) (lf 117661569302606) (lf 5570453523) (lf 5570453523)) (lf 172627352502298) (lf 53332555817037) (lf 3326265)) (node (node (lf 1368227) (lf 138555109113976) (lf 1368227) (lf 1368227)) (lf 127007486173319) (lf 108807751488355205353373736) (lf 3457383)) (node (lf 90068884478223274941366282) (lf 114912858267791) (lf 16443662515) (lf 119856431841296))) (node (node (node (lf 9887797121271134789642) (lf 117659421818926) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12685058227) (lf 118761685926086) (lf 3416479)) (node (node (lf 954862087519248530) (lf 14362165334) (lf 954862087519248530) (lf 954862087519248530)) (lf 138551150149804) (lf 6510338139) (lf 3195205)) (node (lf 1026919682631073954) (lf 13490512009) (lf 1630362445917470762) (lf 3342701)) (node (lf 15906218155) (lf 62127843434513) (lf 112434676557187076642734132) (lf 13087473688)))) (node (node (node (node (lf 1597575) (lf 119857237147676) (lf 1597575) (lf 1597575)) (lf 96218677297294) (lf 50033618214931) (lf 136905641238745)) (node (node (lf 113809185431687) (lf 12214681654) (lf 113809185431687) (lf 113809185431687)) (lf 101167352135846) (lf 119311441666201) (lf 3522845)) (node (node (lf 6107144219) (lf 16643981408) (lf 6107144219) (lf 6107144219)) (lf 1646787) (lf 1876069) (lf 3293523)) (node (lf 6715398561535624495238) (lf 981896882577490058) (lf 1974385) (lf 3424633))) (node (node (node (lf 11208302727) (lf 1597603) (lf 11208302727) (lf 11208302727)) (lf 132503030849705) (lf 5973385299) (lf 68727329235005)) (node (node (lf 97316511015053) (lf 15435874371) (lf 97316511015053) (lf 97316511015053)) (lf 101717107974297) (lf 12765570287955625000986) (lf 3457327)) (node (node (lf 1269903) (lf 133056342933606) (lf 1269903) (lf 1269903)) (lf 47834057990151) (lf 127558852821190) (lf 3375457)) (node (lf 12416589993) (lf 15906611405) (lf 132506722107568) (lf 3473791))) (node (node (node (lf 5033385995) (lf 16107044899) (lf 5033385995) (lf 5033385995)) (lf 133602945163411) (lf 9003002018649834406036) (lf 8658034801)) (node (node (lf 14161240211) (lf 15369617486) (lf 14161240211) (lf 14161240211)) (lf 499765) (lf 68725987057749) (lf 3473723)) (node (lf 368681) (lf 8486466154191170060422) (lf 136904835915977) (lf 3211625)) (node (lf 95668988559498) (lf 114363102478478) (lf 16309313715) (lf 126453501706256))) (node (node (node (lf 112711552966797) (lf 15369355310) (lf 112711552966797) (lf 112711552966797)) (lf 12416622741) (lf 14430126278) (lf 3547567)) (node (node (lf 47830433718279) (lf 138552827412566) (lf 47830433718279) (lf 47830433718279)) (lf 175930450870328) (lf 6376087631) (lf 3342661)) (node (lf 56628540153895) (lf 15638012041) (lf 68727060930667) (lf 3457393)) (node (lf 15906349229) (lf 53331750363153) (lf 139104933028053) (lf 10201333784)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (lf 3288719377) (lf 120410953392339) (lf 136905574121688)) (node (node (lf 11745222795) (lf 138550679928886) (lf 11745222795) (lf 11745222795)) (lf 3825655861) (lf 1117012018962530504) (lf 3260709)) (node (node (lf 10537361555) (lf 868453) (lf 10537361555) (lf 10537361555)) (lf 1745097) (lf 958565) (lf 3424599)) (node (lf 1384489) (lf 7315497035) (lf 62129454063665) (lf 3187075))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (lf 797232803100295312) (lf 7852466261) (lf 14020102025498287898684)) (node (node (lf 7674638247921714299016) (lf 16107044931) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 136901614280857) (lf 14832853195) (lf 3162419)) (node (node (lf 1253521) (lf 16241279082) (lf 1253521) (lf 1253521)) (lf 98531217785703672605851654) (lf 1908841) (lf 3490145)) (node (lf 15637749897) (lf 44535523139599) (lf 64329148555315) (lf 85771570872336))) (node (node (node (lf 11476770955) (lf 16643981347) (lf 11476770955) (lf 11476770955)) (lf 3825639475) (lf 48934106488855) (lf 1056881)) (node (node (lf 15944596496403) (lf 133054732320846) (lf 15944596496403) (lf 15944596496403)) (lf 8389107765) (lf 68725987057693) (lf 3375425)) (node (lf 1417379) (lf 7047028807) (lf 8855486620552901755048) (lf 3391851)) (node (lf 7315234859) (lf 53331750412365) (lf 2007157) (lf 136349106503696))) (node (node (node (lf 43431850270731) (lf 133052584837166) (lf 43431850270731) (lf 43431850270731)) (lf 1499191) (lf 66526963769431) (lf 3375377)) (node (node (lf 10256632912558071889926) (lf 126458467762266) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 581699) (lf 106390194929471084095537232) (lf 3424585)) (node (lf 56628540137479) (lf 58829979623499) (lf 68726792478765) (lf 3359091)) (node (lf 26941189349415) (lf 132505178595529) (lf 9150688575524852891828) (lf 131951596797976)))) (node (node (node (node (lf 1006706695) (lf 136349911810076) (lf 1006706695) (lf 1006706695)) (lf 7583703085) (lf 120410819158163) (lf 136904768684216)) (node (node (lf 13892706439) (lf 14362894422) (lf 13892706439) (lf 13892706439)) (lf 66524279136297) (lf 1117012018828214424) (lf 3211559)) (node (node (lf 120407060603019) (lf 16241279077) (lf 120407060603019) (lf 120407060603019)) (lf 1876181) (lf 2007269) (lf 3211609)) (node (lf 7046766631) (lf 7315628109) (lf 13577380161131920359472) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 1335392) (lf 92918464454791) (lf 92918464454791)) (lf 63225610018867) (lf 14832804051) (lf 16980484285)) (node (node (lf 3422740499) (lf 16643981379) (lf 3422740499) (lf 3422740499)) (lf 4094058539) (lf 14698504347) (lf 3424567)) (node (node (lf 319523) (lf 136355548954736) (lf 319523) (lf 319523)) (lf 113812943986823) (lf 66527500755017) (lf 3342691)) (node (lf 7181017131) (lf 12322848423588720590862) (lf 1666395641519685682) (lf 9664225296))) (node (node (node (lf 13624270987) (lf 100067235512366) (lf 13624270987) (lf 13624270987)) (lf 3825639445) (lf 12617996333166656897046) (lf 3260675)) (node (node (lf 99516339658901) (lf 14362083414) (lf 99516339658901) (lf 99516339658901)) (lf 8389107757) (lf 139103053717661) (lf 3506497)) (node (lf 1876137) (lf 99135754527527676485877768) (lf 59930565173291) (lf 3539307)) (node (lf 7315365933) (lf 62127843434569) (lf 68727329415253) (lf 10939990040))) (node (node (node (lf 43433863536651) (lf 13087719478) (lf 43433863536651) (lf 43433863536651)) (lf 1396146674501828646) (lf 53332287332377) (lf 3162391)) (node (node (lf 48932092846089) (lf 136354072559706) (lf 48932092846089) (lf 48932092846089)) (lf 1630403) (lf 12987084341976316444752) (lf 3359055)) (node (lf 100617059377319) (lf 58829979607051) (lf 110016824868412175078228012) (lf 3539315)) (node (lf 1360113478899417102) (lf 132505178546321) (lf 66528306077785) (lf 10469269532))))) (node (node (node (node (node (lf 1138823) (lf 13087506460) (lf 1138823) (lf 1138823)) (lf 96768768688294) (lf 63227757764691) (lf 13872528070710125199416)) (node (node (lf 96216999387275) (lf 12214640694) (lf 96216999387275) (lf 96216999387275)) (lf 101167352135846) (lf 136903762043093) (lf 3293467)) (node (node (lf 1269787) (lf 868448) (lf 1269787) (lf 1269787)) (lf 696387) (lf 106994141370980030466244642) (lf 3539279)) (node (lf 127005875364007) (lf 113813212455051) (lf 139104127393965) (lf 3342709))) (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (lf 97318524526737) (lf 8929206034056162730178) (lf 2072701)) (node (node (lf 10035244958226898321416) (lf 1876035) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 8120639529) (lf 50033349713947) (lf 3359023)) (node (node (lf 10478164998020038606868) (lf 16913309820) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 56630687899719) (lf 1612345848116068390) (lf 3490139)) (node (lf 12416524455) (lf 13758980237) (lf 132506990739664) (lf 3383707))) (node (node (node (lf 2885804043) (lf 15436374118) (lf 2885804043) (lf 2885804043)) (lf 92487031301390908245950482) (lf 14564368533) (lf 8658067569)) (node (node (lf 12013707411) (lf 119860592590926) (lf 12013707411) (lf 12013707411)) (lf 172627352436762) (lf 68725987057755) (lf 3359035)) (node (lf 1400995) (lf 127008023044231) (lf 136905372803303) (lf 3506535)) (node (lf 96218878664843) (lf 113813078204559) (lf 134706483716307) (lf 9664462864))) (node (node (node (lf 95118293082253) (lf 119858445107246) (lf 95118293082253) (lf 95118293082253)) (lf 12148170901) (lf 14497276114) (lf 3449251)) (node (node (lf 30238247673875) (lf 131955757547606) (lf 30238247673875) (lf 30238247673875)) (lf 4094107697) (lf 6510338135) (lf 3227973)) (node (lf 1368103) (lf 14564335817) (lf 1630362445917274154) (lf 3285391)) (node (lf 12685025453) (lf 62128917192781) (lf 139104933028083) (lf 113259898847256)))) (node (node (node (node (lf 1204363) (lf 10469769244) (lf 1204363) (lf 1204363)) (lf 1450033) (lf 63228026183699) (lf 136905641238713)) (node (node (lf 11745239183) (lf 131953610063926) (lf 11745239183) (lf 11745239183)) (lf 12349530278) (lf 136903762043033) (lf 3178789)) (node (node (lf 6107127827) (lf 16912449632) (lf 6107127827) (lf 6107127827)) (lf 1679555) (lf 827491) (lf 3342675)) (node (lf 8486285992611741450374) (lf 1679437) (lf 62129722695761) (lf 3449251))) (node (node (node (lf 13355786375) (lf 13825064995) (lf 13355786375) (lf 13355786375)) (lf 132503030849681) (lf 6241820755) (lf 14020102025498824900700)) (node (node (lf 11879456911) (lf 15436636262) (lf 11879456911) (lf 11879456911)) (lf 136901614297269) (lf 12765570287955624935450) (lf 3506479)) (node (node (lf 1261710) (lf 136354877866086) (lf 1261710) (lf 1261710)) (lf 56630151012359) (lf 127558852821158) (lf 3408225)) (node (lf 15637815465) (lf 8707854109071898132620) (lf 1085497268139327664) (lf 3506559))) (node (node (node (lf 5033517067) (lf 16107462768) (lf 5033517067) (lf 5033517067)) (lf 819754100241744018) (lf 1761367) (lf 8658034785)) (node (node (lf 14161436819) (lf 126457662455886) (lf 14161436819) (lf 14161436819)) (lf 499757) (lf 53332555767837) (lf 3506491)) (node (lf 434217) (lf 1646665) (lf 136904835915945) (lf 3309929)) (node (lf 1417261) (lf 114363102445710) (lf 16309182643) (lf 9664544784))) (node (node (node (lf 918828891648401546) (lf 126455514972206) (lf 918828891648401546) (lf 918828891648401546)) (lf 16443187381) (lf 1777753) (lf 3383707)) (node (node (lf 47832447000599) (lf 14630518874) (lf 47832447000599) (lf 47832447000599)) (lf 175930450870320) (lf 6376054863) (lf 3162439)) (node (lf 30239724199943) (lf 1663051) (lf 62129722712141) (lf 3482023)) (node (lf 15906218125) (lf 62128917192721) (lf 139104933028021) (lf 10201374744)))) (node (node (node (node (lf 1597587) (lf 10469851164) (lf 1597587) (lf 1597587)) (lf 7583703087) (lf 133605092925651) (lf 136905574121656)) (node (node (lf 13892706443) (lf 13825065027) (lf 13892706443) (lf 13892706443)) (lf 3825655849) (lf 977398781112287384) (lf 3309861)) (node (node (lf 10537361547) (lf 1876074) (lf 10537361547) (lf 10537361547)) (lf 1876169) (lf 1876195) (lf 3473751)) (node (lf 3288670247) (lf 6241787981) (lf 13577380161132188991568) (lf 3219847))) (node (node (node (lf 891803995215036551) (lf 14630469667) (lf 891803995215036551) (lf 891803995215036551)) (lf 1080961228892078224) (lf 5973385237) (lf 16980549869)) (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (lf 833265998702641304) (lf 14698569931) (lf 3309875)) (node (node (lf 10537345169) (lf 16643981418) (lf 10537345169) (lf 10537345169)) (lf 98531217821732469624815622) (lf 66528037642343) (lf 3514795)) (node (lf 8560118009301034123400) (lf 12322848423588720623686) (lf 64329148424243) (lf 10939924496))) (node (node (node (lf 13624254603) (lf 16644333688) (lf 13624254603) (lf 13624254603)) (lf 4094074931) (lf 52232641470535) (lf 1056865)) (node (node (lf 29139004497941) (lf 136353267253326) (lf 29139004497941) (lf 29139004497941)) (lf 8389107757) (lf 105181121517887267174711324) (lf 3408193)) (node (lf 1482915) (lf 5973352521) (lf 9150634525732254580904) (lf 3441003)) (node (lf 4094042157) (lf 62127843434573) (lf 68727597867123) (lf 138548129792016))) (node (node (node (lf 25839664226311) (lf 136351119769646) (lf 25839664226311) (lf 25839664226311)) (lf 31339772796967) (lf 53332287348761) (lf 3490065)) (node (node (lf 10256777027746147745798) (lf 14630600794) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 614467) (lf 12987084341976450695256) (lf 3162443)) (node (lf 88858040197222780681601030) (lf 58829979639883) (lf 68727060930637) (lf 3391859)) (node (lf 26941189349391) (lf 114912858284177) (lf 9298262528114529304756) (lf 133051108442136)))) (node (node (node (node (lf 2617319431) (lf 138548935098396) (lf 2617319431) (lf 2617319431)) (lf 3288670225) (lf 133604958691475) (lf 2072819)) (node (node (lf 113811198697607) (lf 14630469699) (lf 113811198697607) (lf 113811198697607)) (lf 66524279136281) (lf 1794139) (lf 3260711)) (node (node (lf 14698111123) (lf 16242221170) (lf 14698111123) (lf 14698111123)) (lf 1026937276964864194) (lf 1892455) (lf 3359067)) (node (lf 3825606697) (lf 6241755149) (lf 132507057856721) (lf 3441021))) (node (node (node (lf 900812294115631238) (lf 1876003) (lf 900812294115631238) (lf 900812294115631238)) (lf 7717953587) (lf 16443416787) (lf 1139544861982818492)) (node (node (lf 5570224147) (lf 16644595832) (lf 5570224147) (lf 5570224147)) (lf 4093992987) (lf 990912328639266970) (lf 3473719)) (node (node (lf 352291) (lf 138554572243056) (lf 352291) (lf 352291)) (lf 127008023060679) (lf 66527500754985) (lf 3359079)) (node (lf 3154468875) (lf 12322848423038629232654) (lf 13651113095330339110962) (lf 13087408144))) (node (node (node (lf 11476885643) (lf 11677491246) (lf 11476885643) (lf 11476885643)) (lf 7852204085) (lf 12617996333166656798742) (lf 3293443)) (node (node (lf 117108525703317) (lf 14362124374) (lf 117108525703317) (lf 117108525703317)) (lf 8389107741) (lf 139103053652125) (lf 3522881)) (node (lf 1482925) (lf 14027399367) (lf 59930564976683) (lf 3178861)) (node (lf 11879686315) (lf 44535523123217) (lf 68727329415221) (lf 95667712540696))) (node (node (node (lf 43433863536647) (lf 113261912113206) (lf 43433863536647) (lf 43433863536647)) (lf 1396146674501828630) (lf 66526963769417) (lf 3293463)) (node (node (lf 10330573011789929414664) (lf 138553095848026) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1663171) (lf 1859683) (lf 3408207)) (node (lf 127005338443943) (lf 99739700883462732043010058) (lf 110016824881924623227781164) (lf 3178869)) (node (lf 1360113478899384334) (lf 941365585509941392) (lf 66528306077753) (lf 10940022812))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251e3e3821910d1 0x1ee24a4c5130af9 0xeda4a5c223042e 0x148a4a6c3e109d2) (w 0x14924a7c2f505f6 0xc7a4a8c13d0286 0xd7c1e6495386ce 0xc84232495587a2)) (q (w 0x1e9c39f49578a46 0x256e3c786aa92b3 0x14dc486495d8e86 0x120c3f8495f920a) (w 0x258e3d386d492c3 0x24f448484830fe9 0x24c1f983cc92cb 0x1b7e33686de92cf))) (q (q (w 0x2584482496985e2 0x1e3c3c64961925e 0x181c36cc6d912d7 0x123418f496d85e2) (w 0x25be3d386a6891b 0x13ec3c6878f0e61 0x14dc302478d8c12 0x19bc3d2864292e3)) (q (w 0x25d63d3872c92e7 0x1cb44bbc7a70f49 0x25ee27d89798c86 0x1b1a4bec9590f15) (w 0xfbc3e6497f8f4e 0x1cac34b49819256 0xc2c4c1c1530dd6 0x261e3348744930b)))) (q (q (q (w 0x25dc3c549898a52 0x262e4b8864312ef 0xa2a353c9630d4d 0x6ac2ac498d8526) (w 0x26461d08952931f 0x1e9c3b44993879e 0xc7a4cbc7a5132b 0xa2a1f9c3f307ee)) (q (w 0x1e243b043f7849a 0x54c2be86931333 0x15f44cc86e69337 0x1cdc33b457d8616) (w 0x26660b881fa8cef 0xbc24cec96f0ed1 0x132440c499f842e 0x1ebc32149a191f2))) (q (q (w 0x269616888189347 0x13ea4d3c321079d 0x139c46d49a987de 0x13ac47749ab89ca) (w 0xf424d5c9ab11ba 0x7040fe49939326 0x26be301859c935b 0x1cb43b482f109f6)) (q (w 0xd0447a49b18daa 0x1e5435a49b391b6 0x1ad60a982470d1e 0x155a4dac29b04f9) (w 0xbaa4dbc3630a56 0x9bc2fc49b985a6 0x16b41d585a89377 0x26fe0168040937b))))) (q (q (q (q (w 0x27061af836708d5 0x165c39fc9950e7d 0x19142b685370a4e 0xd2c1f8831e9387) (w 0x25fc36a49c586be 0x27262a385a8938f 0x18724e5c1870a5d 0x1e7439749cd891e)) (q (w 0x274627c89cf8f36 0x274e44e88350031 0x275642e80a110fd 0x1cd24ebc66f0f31) (w 0x276e36e89d98e6e 0x1dbc38149dd89f2 0x1c1639b87048e07 0x199c35e49df8d5e))) (q (q (w 0x1e6c3ce86d693c3 0x1c7e3d3871e93c7 0x19ac36749e58e5a 0x279e3ce86c88cd7) (w 0x243a335c66b0e4d 0x195c47749e98c96 0x228441c801893d7 0x27b64ee82ee9073)) (q (w 0x27be42d88c30031 0x20f641e88a50031 0x54c33d87670d29 0xd041e440d981b2) (w 0x1eae3d586428cf7 0x231a246c4890919 0x231a4f8c8670142 0x1ab24f9c839012e)))) (q (q (q (w 0x1b6c0ff89f58cd2 0x20f404b88c893ef 0x13a427788dc93f3 0x2324050886893f7) (w 0x2314050886493fb 0x21a24ffc9fd09ce 0x62500c86509ce 0x23ca421c31f1086)) (q (w 0x23fa501c90309ca 0x1ae2502c90f09ca 0x1b6430446b98f4e 0x1c563c78714940f) (w 0x62388c7a70e21 0x1eb2413c87d104e 0x190c3568a098ede 0x1ac2505c1ff0d5b))) (q (q (w 0x1c5438046b18cda 0x220414d88ea941b 0x28460c38290941f 0x221444084751125) (w 0x2856388872c9427 0x186250bc79d0f35 0xa6c4864a19891e 0x1a4250ec8851437)) (q (w 0x1b0e0a986c30f2e 0x59250fc0a10411 0xc2a41ac8e1106a 0x216c0b24a218dc6) (w 0x198c34c485b924e 0x9744c1466382a6 0x179c30c46998616 0x20f427288389307)))))) (q (q (q (q (q (w 0x28964ed82ee9447 0xa42513c42308cd 0x4ba514c1450292 0xc042364a2b812a) (w 0x2840974a2d85fa 0x273e4e784fc945f 0x62518c9f705dd 0x1e9c37e4a33823e)) (q (w 0x1c8251bc72d146b 0x28e638987218f3a 0x238a51dc5e70c29 0x243251ec8e70a8e) (w 0x1af251fc6570ca2 0xa4c30c46bd92b6 0x290617e834c92b7 0x21e443889c310dd))) (q (q (w 0x1c024e1c87710e6 0x61c10647018f1e 0x24b420588f49487 0xb4c168881e948b) (w 0xbbc4b187a4948f 0x292616f89638c86 0x206a525c2d11029 0xb7c43c4a4d85a2)) (q (w 0xc0c2994a4f9002 0x14dc2934a5185fa 0x248436182aa94a7 0x208c43080188d87) (w 0x28a651480189047 0x20c400c4a55945a 0x140448348319132 0x29664e285ac94af)))) (q (q (q (w 0x296e26f82e30255 0x122452ec41908cd 0x63e0a2818e94bf 0x16ac2d483690aad) (w 0x9a42e2825094c3 0x1ebe39b87ae8b8b 0x298e28c851d0c2d 0x29961b3836b0b59)) (q (w 0xf441b383a10801 0x19a43b64a67879e 0x219423a887694d3 0x243c26588ee94d7) (w 0xc642004a6d901e 0x1e9c3a94a6f862a 0x29c61a283ce8ea7 0x29ce16c81c1058d))) (q (q (w 0xbc253ac21505e1 0x27de320821513ee 0x1de24cec99d0b31 0x1e9c3ba4a778f1e) (w 0x29ee0d6823494f3 0x29f631989e305d9 0x23d216fc4d505be 0xb7a53fc88302e2)) (q (w 0x275c3ba42df8c82 0x90c16c85bb0c66 0x1e2c30547758c82 0x2a062d5893293af) (w 0xbb2541c51b0b15 0x271c1624a858daa 0x115c2944a8785da 0x13b447744578b82))))) (q (q (q (q (w 0x1e5432c4a899192 0x54c002868f1517 0x2a3e2ec8608951b 0x1dda548c4830c11) (w 0x83c2d54a938f3a 0x2a5e0e08200952b 0xbba54cc29b126d 0xb4c353c1fd0d4e)) (q (w 0x1254dc641042a 0x290232cc65b0cb2 0x279c3a0465b86be 0x1dae50b876a953b) (w 0x20f254fc5d70b79 0x196c1e64aa1823e 0x77c0e5465b87a2 0x2a963ce86a89547))) (q (q (w 0xa6c3fc4aa78d92 0x271c1634aa98532 0x190416982ed1557 0x2abe0e08876955b) (w 0xb7a558c29b10b9 0x175c27488090536 0x242c27488d485bf 0x2214274887e9567)) (q (w 0x243427488d6956b 0x2364274890e956f 0x139427488c69573 0xfd418f4a899512) (w 0x2af612182c89577 0x1b4255fc1710401 0xb64319466d8cda 0x2a42368c64109aa)))) (q (q (q (w 0x25fc3cc429f853e 0x2b060dc82c69523 0x16a42d5836907fd 0x232427388c49587) (w 0x2b1e14d82f0958b 0x1bf2564c5370c15 0x19a436d46fd932a 0x19041688a86932b)) (q (w 0x26564ca876c950f 0x22fa565c1311019 0x90c2e04acd8536 0x22942748898959f) (w 0x2b164fd8ac495a3 0x17d24cec99d03f9 0x2a943bb4ad3888a 0x2b563b78758954b))) (q (q (w 0x2b5e0f081e70411 0x2af256cc1a50411 0xb1256dc529153a 0x7042b34add8486) (w 0x1d563ce875495bf 0x13a44184ae18d76 0xfe409c4ae3907a 0x2b9e1fa83ce95cb)) (q (w 0x1d5a574c5010ad1 0x158c3bcc7790f1e 0x19b41614aeb8b72 0x27e427289f295db) (w 0x27ce54483b1013a 0x23d24fcc20f0b59 0x23da577c90509ca 0x2bce4838af189ca))))))) (q (q (q (q (q (q (w 0x2bd648284e9119d 0x1b8c384c7950e11 0x115a57bc30b0822 0x199433387770e86) (w 0x115e10086a90d56 0x1b8c333c7950ded 0x236237bc30b06fe 0x22fc51947778bae)) (q (w 0x2844114a3391fa 0x8543e84af9813a 0x7cc10b8afb90e6 0x2bee4a58afa95fb) (w 0x18d2564c6411591 0x15b42cd4aff8ada 0x2c0e3c787429603 0xa2a4aec95d0a51))) (q (q (w 0xf42582c18f034e 0x1641e64b078682 0x2c2e01a846c9613 0x119c586c443063d) (w 0xf32587c3a91382 0xd41e54b118142 0x2a942e04b138062 0x2c561b08466954b)) (q (w 0x155a58bc15f046d 0x2c662d385ab035e 0xa4258dc34308d9 0x10f418f4b1d8472) (w 0x187413785f6963f 0x14842b24b218c2a 0x1aa43ac859903f6 0x19bc33286690ed2)))) (q (q (q (w 0xb1c36386c90d9a 0x70432082d90ada 0x19a61c283ca8ccb 0x1872337c5d50c29) (w 0x1552363c2930a6a 0x2c8e30a86190366 0x19042ce873f0a4d 0x2c9656a85668e7f)) (q (w 0xa42593c0a107a1 0x1f7400c4b05960a 0x2a2c37147dd8fca 0x2a32371c30b000a) (w 0x185a545c23b0482 0x202a594c2930a6a 0x1f7a595c8db021a 0x18d2596c85d0532))) (q (q (w 0x2cbe320856d0996 0x241a284c5170a11 0x21a2598c8d109d2 0x13da599c86309d2) (w 0x1dc2512c657144a 0x108423347718e6e 0x18540d98618966b 0x2c5658a846c966f)) (q (w 0x182259cc2490515 0x175c4bbc64312ee 0x25e64bc84f69677 0x12a459ec7210f51) (w 0x19242638b3f8c86 0xde43714b4189ca 0xd7c298437186e2 0x281c176437986d2))))) (q (q (q (q (w 0xeb42c54a078ca2 0x15a416085c08b17 0x2d162b685629687 0xbe01783650081) (w 0x151c2d641b18362 0x117c50a84fa86cb 0x103420286e2942b 0x2d1e29a85ac880b)) (q (w 0xbc43058b49841e 0x7ac2c54b4b8552 0x1c922c5c5ad0b4e 0x15a425487590ede) (w 0x161418f472586ee 0x11b23acca650b52 0x131c2574b4d8682 0x2b6656c820c969f))) (q (q (w 0x13da584c0611611 0x1bea5a8c4ad13ca 0x141c086610da6 0x1cd63b887348703) (w 0x54c29d82210b31 0xc2c375872b0d2e 0x18d421a826105ba 0x1dc63b487990c5e)) (q (w 0x2d4e29c83eb0b2d 0x2d5627d8a37076d 0x14ba5abc3e10b2d 0x13ea5acc1830a96) (w 0x6940c74b5b87b6 0x190c3d7871896bb 0x1e7439784f68f5f 0x1ea43214b5f8f36)))) (q (q (q (w 0x2d8e26a897896c3 0x1ea25b2c4c712f1 0x190c3cdc79b0f3a 0xc2a5b3c62f0f53) (w 0x28243a246ed8dda 0x21cc29b85230c86 0x278e4f186348e8b 0x13e2504c2d305da)) (q (w 0x167c30a4b6987a6 0x1e9c39684f896d7 0x131c3d3c6430f4a 0x1e944ba84f496db) (w 0x1c6639b87188f4b 0x1e6e321879b0c69 0x190c164866d0f61 0x2dbe548863492eb))) (q (q (w 0x1ec4360c6e10d81 0xf225b8c64304fe 0xb125b9c3cd0066 0xf8427c4b7585b2) (w 0xf245b9834c96ef 0x2de60998800869b 0x13ea4e8c9d10c69 0x165c3b6876f0e66)) (q (w 0x1db64cb86428e67 0xa3a3b7c5370a45 0x69c30e4997835a 0x14ba5bdc54f0a5e) (w 0x2dfe2a78b7d8306 0x18ba373c6e70615 0xd223b5c5970ed6 0x2e06296852f006a)))))) (q (q (q (q (q (w 0x14ca5c1c3450a65 0x2d824c7c52d131e 0xb1c364c6c90f3a 0x2e162a386148f3b) (w 0x21e25c3c031079d 0x6ac2aa4b898c3e 0x2e362ea86329717 0x15f2375c6eb0615)) (q (w 0x6742a2457d83b6 0x119a5c7c5230a52 0x1e943214b9188de 0x2e4e24886188f4b) (w 0x21ca393c7370e4d 0x1d144374b959316 0x2e5e037812a8e8b 0x11325cacb9510dd))) (q (q (w 0x4c43ef4b9981be 0x1b2636482c49737 0x12b2380c7010e85 0xeda3a1c643167a) (w 0xcac4a64b3d8656 0x2e7e1a08464973b 0x169a548ca910c65 0xaa45034ba18a8e)) (q (w 0x2e9619083bc9747 0x26fa5d3c29905e1 0x52c28449bf8352 0x9460a482508a13) (w 0x64a0c6c1450319 0x14742fa4193828a 0x17de28e85f68beb 0xd22285c14b0a15)))) (q (q (q (w 0xc04214434985fa 0x7260a381c88853 0x109a0e5c1470395 0x5140c844278602) (w 0x26de28c89b68323 0x17ca1a5c2fd0695 0x52412745f38a3a 0x26ee28e89ba849f)) (q (w 0x7322fcc51d0bf1 0xbfc1c641cd828e 0x162628d8588871b 0x26421c5c2ff0715) (w 0x14642aa499185fe 0x156628c85588aab 0x17122abc5190aad 0x25c57c45c58292))) (q (q (w 0x2b4e28e8ad295f3 0x712551c1471545 0x19344b841c5827e 0x1506288854092e3) (w 0xcda2f1c5150bc5 0xbdc1c1433785ea 0xdfe17b837e8707 0x15122a1c5110a85)) (q (w 0x14542f245458a22 0x178628a85e08bcb 0x5da123c141048d 0x144c2bf4177827a) (w 0x15ee289857a8aff 0x1042209c2f90825 0x4f40bd441185f2 0x5e609e817882f7))))) (q (q (q (q (w 0xcca19ac2f50669 0x50c282433385ea 0x140e0a185028a0b 0x296a283c1430a0d) (w 0x193c14f406d80da 0x296e2728b4e853f 0x27124d4c6531351 0x215c51949c585fa)) (q (w 0x1ad60a086b49467 0x2c3a361c8550d85 0xbdc1c04b0f945a 0x28562738a148703) (w 0x2d521b8c2f706e1 0x13945b24b4f89d2 0x101617c840496ab 0x29625a8c4e516a1))) (q (q (w 0x192c5244a5985fa 0x26c632889b09493 0x123b8c64b0ee1 0x1984002465f8cbe) (w 0x1632e80048cc3 0x54a32ec68f02a5 0x1a4c0a9468f8d22 0x1a4e34a81528d23)) (q (w 0xc2a0a9c69702a5 0x1ba418546958dca 0xd7637a835c8617 0x190a34bc7b10c85) (w 0x1e3c1ae46438f5a 0x1a2e39b868a86bb 0x1a0233cc6e10cf1 0x1b8434646818dc2)))) (q (q (q (w 0x1b863ca873a8d1b 0x19f2372c7950ddd 0x1e54341467d8f2a 0x1a6e3ca869a8d07) (w 0x1a52347c7970d1d 0x1e243c046958f2e 0x1a463c486908dd3 0x1a7a373c7890dcd)) (q (w 0x1d9c002469f8ece 0x1a4e3b38692800b 0x19fa185c7670615 0x1cac343467f8e56) (w 0x1bbe39586f88d0f 0x197a37ac72b0e19 0x1cac375465f8e56 0x19c636986708dd7))) (q (q (w 0x1a8a339c6d30ce5 0x1b4c36246a38da6 0x198636986608d8b 0x620a2c1450031) (w 0x52c00c415782ae 0x4ee09d80188297 0x620a3c1470031 0x55400c41498292)) (q (w 0x1b4e415801882ab 0x6237cc8410031 0x214c00c470d908e 0x1cde42780188e57) (w 0x6239dc7ff0031 0x212c00c476790ae 0x663db80188f03 0x592005c00b02c9)))))))) (q (q (q (q (q (q (q (w 0x540b240118022 0x5964168164802b 0x140a282c2fb0a09 0xbec283450385f6) (w 0x141628785048a0f 0x141a281c50f0a05 0xc0c28445078a1e 0x142e28b850a8f13)) (q (w 0x52a3c7c1ab136d 0x20a409d414b8606 0x1b4e17986d28277 0x59237cc8a90df1) (w 0x27ec4ff41659156 0x1c36457870c8f2b 0x1cda395c8bb0e55 0x201c39d4737916e))) (q (q (w 0x1d9e45f87668e77 0x623c0c8b30f01 0x192c4dc40198f7e 0x1eb63248b548f2f) (w 0x16b23d8c3771679 0x2a0c0f581590aae 0x1efe0868b748f6f 0x166431882e70c0d)) (q (w 0x25cc5348a170f16 0xa423ffc64316c2 0x2c0a448078062 0xb4417648298022) (w 0x20b61bb8b3e9057 0x2612420c3ad0b55 0x2c12423c53d0a7e 0x25cc36a484b8012)))) (q (q (q (w 0x214e3b6859a909f 0xa3a42bc2bf0acd 0xe141a648ab82ce 0x26e62c08b18936f) (w 0xf244fdc05d0719 0x7ac54149ff879e 0x190a59ec5a70b5a 0x21c44398b4515aa)) (q (w 0x2d5616e8662967f 0x1e6a5b2c5e91709 0xbba3cdc8730ada 0x165a5bac2d3132a) (w 0x213c1784ba98eda 0x278e4f182ee9757 0x218a5d6c1a10cc5 0x2ebe1b783770cf6))) (q (q (w 0x2ec617886d90c15 0x16ac2d3820f0a6a 0x5400588229767 0x240914bb58022) (w 0x2ee608384b0976f 0x21c25ddc1bd1309 0x151c2c5479b8f36 0x2efe11c898c977b)) (q (w 0x16b42b5820f13c5 0x21ca4f1c5470b4e 0x1d542b14bc18ada 0x214e2b688529787) (w 0x18ca5e2c3850799 0xcbc1de4bc7942e 0x103c1b84bc980f2 0x2f3619083b69797))))) (q (q (q (q (w 0x148c25487270e8d 0xbb25e7c3770656 0x15ac2d54bd1909e 0x292450b820f0c6a) (w 0x2f1c5b04a4996c2 0x1c52083ce978f 0xd341c68bd380ba 0x1efc2db84ac97ab)) (q (w 0x1e644f387210c66 0x43416c897316c2 0x12845e684648b6f 0x3bc22e47bf8806) (w 0x2f66018814497af 0x1d3a5edc5d50b71 0x1bac3b14bdd8dd6 0x1d342a0457b8af6))) (q (q (w 0x2b5438b4bdf8d1e 0xcac280845b0ac6 0xf425f0c40b06ee 0xfc0824be380e2) (w 0x15e42bb898497cb 0x48408f88228af3 0x2fa62b6859697cf 0x258a5f5c40308cd)) (q (w 0x26542ce4bed85a6 0x33c4254bef85e2 0x1c8a5f8c4291097 0xcc2364bf394ee) (w 0x2fde29a85a697eb 0x15a42b181d50afd 0x2ed64368bb497f3 0x25345fdc025066d)))) (q (q (q (w 0x1e925fec3e10776 0x68c2a047a587c2 0x30064bb860517ff 0x11401286610de5) (w 0x25341dd8bfd081e 0x2ff61f084a9095e 0x137626e84df063d 0x2ed2601c6630ec9)) (q (w 0x2d0c2584c058462 0xedc3788bfa980f 0x11fc27886950776 0x1efc2808c0697f7) (w 0x13141bb84f117f6 0x18ba3dfc44f0986 0x252c4d84c098ada 0x120c40087df026e))) (q (q (w 0x302e27c84fb0992 0x54a606c40308c9 0x27646054c0f832e 0x21dc1f089a312e6) (w 0xf8c09a87b89817 0x15242964c1189f2 0x1f7a60ac33f1827 0x268c4ec84831822)) (q (w 0x21c2608c97910ee 0x1c9c53b87550f7e 0x268c3d58b610e0a 0x304443b885f10d6) (w 0x1f7a3dfca6b08de 0xf8c3dc81371696 0x268c4ec84fb07a6 0x1eac36f896b10ee)))))) (q (q (q (q (q (w 0x304426488010d2e 0x1efe3df8c0b10e6 0x20b2605c33f0a59 0xd7c2d34c1797d6) (w 0xda42d44c1986c6 0x305c4384c1b8b56 0x305e4bc8a6b08de 0x1efc43a84c71711)) (q (w 0x97c2f147bf982e 0x5da5c4c6050c16 0x66c00e8c1784f6 0xd741de85270c16) (w 0x1a7c18583db0a7a 0x25ac581885f10d6 0x1bac16e8152803b 0x18c40d1853d04b6))) (q (q (w 0x104c2eb8b3b0c0a 0x21e4268801d0e16 0x217c435856b0c42 0x285c4b588671042) (w 0x10bc4d1870516c2 0x1c5422d845f017e 0xeda0cdc32b0f56 0x19821aec3970726)) (q (w 0xedc3dc804900f2 0x169c1e983fd077a 0x2c6234fc82110be 0x307628f886d07a6) (w 0xedc02480210cc1 0x1a7c60e4c1f877a 0x117c22d80bf183e 0x2084432832b14d6)))) (q (q (q (w 0x14d429e86ed10be 0x188443c85d70c0a 0xd7400e870b0826 0x117c21780bf0336) (w 0x1c544b5870508b6 0x21ac19587ab1346 0x1efc433887710be 0x219a00eca6b10ca)) (q (w 0x2fc209419b8c42 0x1baa209c45b08be 0x25ac600469f87b6 0x188c43a4c018f56) (w 0x1d346004c1d90ce 0x175c5ad8c018d2a 0x3074310887909a2 0x219c43b885f10d6))) (q (q (w 0x742c68a6b0f7e 0x21e200ec9a313b2 0x742668c1d8c42 0x182200ec7bf10ce) (w 0x1d345ffc60517fe 0x1ca426b4c1f8d2a 0xa2c42e44d78dce 0xa4c2de823904f2)) (q (w 0x1ca61f0897a84f3 0x76535801d10e6 0x16ec2dc80c50821 0x18c40ed82ee818b) (w 0x21ac151815305ba 0x1241c142dd9042 0xb721c1c3bd076e 0x181429f853d0dd6))))) (q (q (q (q (w 0x217c4358b3b0bae 0x1eac4b586970dbe 0x13342688b61142e 0x21ac1ed83e11802) (w 0x175c26684d110be 0x21dc311887509f6 0x268c4ec87bf10ce 0xb763df8867183a)) (q (w 0x208a600c3e109f5 0xb4c3184c218846 0x21c42808bfb0ab6 0x11ec227885f10d6) (w 0x1c1406285d709a2 0x2d844d18a77142e 0x175c51087090f56 0x113c42f886b09a2))) (q (q (w 0xb7460e847b08fe 0x1efc433801d10ee 0x16741ce857c803b 0x11aa16ec5370b2e) (w 0xe4c2b1457d8642 0x7443a4bfb873a 0x763df88670c46 0x1d4213cc27908b9)) (q (w 0x2d7c31947bf8cc6 0xbb44ed84f696bf 0x30262eb8c089847 0x14ba00ec01d1821) (w 0x148a608c53306c6 0xb445124bf797ee 0x309e26a84f6984b 0xa2a614c34708d5)))) (q (q (q (w 0x744344c2b8196 0x215e42b84ae803b 0x116a616c56b0b5d 0x18043194c2f8656) (w 0x15de2bb85969863 0x30b2619c33f08d5 0xb4c1764c2d8a6a 0xc4c2a48b3c986b)) (q (w 0x30de33187868a93 0xc7a61cc29305d9 0x185a61dc4db09b2 0xbb431982930baa) (w 0x1ce439786df142e 0x278e4f183d309f2 0x71634886a50389 0x2882348c54713c5))) (q (q (w 0x150a333c3830cce 0x133426886a597ba 0x13e427d81a106b6 0x29a44ec85970b36) (w 0x158a4f1c6431346 0x293c5244c3d8c52 0x2926099880110f2 0x274626a82d913a1)) (q (w 0xf8c3dc84d516f1 0x21cc1e988791492 0x29261f187b907c2 0x67c10d82a10cc5) (w 0x120417782ed0dda 0x4c43dc87df05a6 0x133426888010266 0x292427c84fb09aa))))))) (q (q (q (q (q (q (w 0x268c34b89d90dbe 0x21a4410885f10d6 0xd40c64a4990f2 0x942527c52f0a5a) (w 0x30fe148828f04c6 0x66c5244c418316 0xcfc245846a8337 0x311623786189887)) (q (w 0x311e17689790526 0x2e92624c29305e1 0x2e96097846b00e2 0xffa625c43b1321) (w 0x16a42d381ad180a 0x31362a8831e980b 0x313e2458487063d 0x14b2628c4510b71))) (q (q (w 0x15346054c538a9a 0x14b41b08b809817 0x315e36f8c4898ab 0x124e2498491063d) (w 0x316614582690bed 0x151c5c284491641 0x110c1d489528893 0xc542a88b2092a7)) (q (w 0x3086610846498b7 0xd6c352c1a10d49 0xbba62ec5970b36 0x30f40624c5f85a6) (w 0x30f65c7832b0766 0x31862f782af0c2d 0x16e2631c42f0dd9 0x14b2632c7ab14ee)))) (q (q (q (w 0xc844a64c678a6a 0x31a620184a708ca 0x2ed2635c2af0c31 0x4cc3dc4c6d96f6) (w 0x16dc4008b6d07c6 0x18722dbc4c710ea 0x2dd42ce4b6d8562 0x15b42d9876a96eb)) (q (w 0xddc4398b3f07c2 0x21d40cd84c7105a 0x15cc371476b90e2 0x158c19783250096) (w 0x21bc28085230ad2 0x1d5452d876b0a8e 0x102420787271606 0x20b44d187ab16c2))) (q (q (w 0x74410885f10d6 0x131c438837710ea 0x21ca3b5c5350336 0x18bc2b5856d180a) (w 0xc5418c85d50be2 0x1e6459086150c3a 0x741d8886d12e6 0x1dac0cd84c710e2)) (q (w 0x19822f8c86910f2 0x12c43768045021e 0xc8e012840b0646 0x1dae17082e31769) (w 0x130c191846b10c9 0x21d4410885f10d6 0xd4c5fe43238642 0xc8c41687a50816))))) (q (q (q (q (w 0x25342cb83bb0ade 0x147c2a3887307c2 0xddc00e882110be 0x25cc3b4853510d2) (w 0x21c44d187270e0a 0x198252dc8750336 0x1bb460381c3081e 0x217c43584c50986)) (q (w 0x20b25fec5691042 0xc944328bfd181a 0x148c190832b065e 0x1d5452d886f0a02) (w 0x2d843938b0314ee 0xddc43a89a30f56 0x14d4434819b10e2 0x12bc63484a894b7))) (q (q (w 0x31a62c18c6c980b 0x166c2cb83550d49 0x31a443983e1129a 0x17ec42f886b0ad6) (w 0xf4c5e646a58a3e 0xeea5e6c5a70a5a 0x21cc1f0894d0646 0x18542f786a5179a)) (q (w 0xbb2191c4c3098a 0x175414985bb057a 0x14042b486150c3a 0x29dc3aa832310de) (w 0x1b543b487050e4e 0x25cc4d187ab16c2 0xddc430850b10ea 0x17c4434819b10e2)))) (q (q (q (w 0x21ca191ca5b003a 0x1a946028bcd979a 0x2194619831f071e 0x1c14393840b0812) (w 0x25cc4d1882d0ed2 0x2184285887510da 0x21a40cd887106ee 0x18542f785ed0646)) (q (w 0x17c62f8801d14b6 0x18542ea82c10b75 0x29dc3aa84af0ad2 0x268c3d58b610e4e) (w 0xc8c2f8886f0a02 0xddc43a801d14b6 0x2f2a191c19b10e2 0x16dc0cd45f18812))) (q (q (w 0x1a961698a248b6f 0x200452dc76b0c7d 0x165c26084c90ad6 0x21cc3b483e10f4a) (w 0x18342a3854f12e6 0xc8c237819b0a6a 0x1e9600e85b710f2 0x2ed44a685871799)) (q (w 0x31842968b7f0642 0x744368861189e 0x1e942db88790646 0x315200ec9a30e0a) (w 0x142c3d283230762 0xf4c2d6458790c2 0x25341db88730b6f 0x14bc5278321034a)))))) (q (q (q (q (q (w 0x1c142c3801d0a5a 0x1e94430850b1346 0x741bb8870803b 0x30ba00ec8690336) (w 0x13dc43445878816 0x11bc3d2c9730e5a 0x2ff2191c323129b 0x14041bb832f064a)) (q (w 0xf6c0118bfc9797 0x2f2c1db83bf0a52 0x21c41bb85010646 0x1c9c5818a770eaa) (w 0x268c3d58b610e0a 0x66c434801d10de 0x1ebc2c3401d90ea 0xc8e2f58c6a8337))) (q (q (w 0x1a423d7cb7b149d 0xd9c2a4469185a6 0x2f362c28bb49797 0x13ea602c2b30c31) (w 0x30be15987df08ee 0xbb2619c3e117d1 0x187c5244c6985b6 0x4345bc401d803a)) (q (w 0x2de61a0852c9493 0x12fa027c04f0ded 0x162c59e83a517ce 0xd3237bc86d0b4e) (w 0xcd2635c3c906c2 0x19841c086f30612 0x12b4014804d0176 0xe0622e845b0952)))) (q (q (q (w 0x148a379cbeb0951 0x31b6190886f0a02 0x1192637c3c90cf6 0x31b62018b9f18da) (w 0x31c6637836f1682 0x4c41488b2d1869 0x59c57c8467019e 0x19ec190886f0a4e)) (q (w 0x7443183c9079a 0x218c6388870965b 0x1eac5818535003a 0x106457c4c7190ea) (w 0x89434786b298e7 0x1ace1a1846a844b 0x21c2638cc7110f1 0x15ac2d388730ada))) (q (q (w 0x17544b987990c5e 0x31c643c8c710c2a 0x12a263ac5ed1645 0x31b6637836f18da) (w 0x1bb45da81cf0cc5 0x21cc42e85390562 0x18dc2d3823f0486 0x14d4410885f10d6)) (q (w 0x674204838f0bde 0x14a42dc85bb063e 0x11ac28083210672 0x2de42ea85ed10de) (w 0x31b429a86150c3a 0x21b443088710a16 0x1c9c638801d10c6 0x1eac53b8b031346))))) (q (q (q (q (w 0xc5463a4c7190ea 0x31de21f831e98eb 0x31c463cc3d30f4d 0x63a638c869129a) (w 0xa3c63dc5530a8e 0xfbc15988730c3a 0x24407987b910ba 0x13e423080bb0cb2)) (q (w 0xf241e68b730642 0x74431882110be 0x151c5f4887298fb 0x30bc3d74be98a6a) (w 0x148a5f4cbe90c3a 0x185432c85350662 0x16e42e085d50182 0x9642f24c2f8a02))) (q (q (w 0xc7a63fc5b90b82 0xfc45c283f50bda 0x31fc2ad8c5d10e6 0x30bc4378be910f2) (w 0xc2c3c18c7d07a6 0x21c428583751442 0x217c435886d10c2 0x17ec00e88631042)) (q (w 0x1da4396847108e6 0x29dc581871912e6 0x25e423b87df0f56 0x12a4256804d06de) (w 0x21d420589a30e4e 0x25344348c7110ca 0xe145b48c6e985f 0xc7c29a872d1606)))) (q (q (q (w 0x302c5bc89730f56 0x2e7c20a88710a16 0x21d4436886110ca 0x2f5a62ec01d10c6) (w 0xb4c3cd4bd788ee 0xacc3d74c718a8e 0x88433147af8c3a 0x1bb40eb85df18fb)) (q (w 0x15b41f385990c5e 0x14d42a388730f36 0x11c423b87df0f5e 0x208442f886b08e6) (w 0x1cb43b48be90f32 0x21e44bc887112e6 0x218462e850b0c42 0x219c4a6887510d2))) (q (q (w 0x2cf45e04be9985e 0x2c842ea83190c5e 0x21e4438886d0c2a 0xe241908c209643) (w 0x1acc2808c6f0a46 0x14d43108b209783 0xf4c43a88711782 0x1cb43cc8b0309f2)) (q (w 0x218c43289730f56 0x3142610c867003a 0x83c17789790c56 0x2cfc2b1856b0b56) (w 0x148c19083c906de 0x218c43c8b210a6a 0x1e6436a8501003a 0x1eac53b8b0312e6))))))))) (q (q (q (q (q (q (q (q (w 0x21d44388b610eaa 0x2c860228a8c8c57 0x21bc61086210c55 0x25cc3968b6910ce) (w 0x25344348c2f17d2 0x1754149861a8c57 0x116c014833497d3 0xd04235433588ba)) (q (w 0xe0620583809843 0x11aa617ca6b12f1 0x11bc2354c518672 0x3206359882298bb) (w 0x1c8c4b5898d0c15 0x11b420180cf0952 0x1740188823031a 0x19ec1e78baf08de))) (q (q (w 0x21c431588771842 0xd0429981ab0a6a 0x218c430850b16f2 0x2d3202ec867003a) (w 0x1c8e00e886318e6 0xdbc25484031699 0x1cb438f872307a2 0xf4c433886909ea)) (q (w 0xd044c783f1063e 0x2de402e83690c56 0x21b400e88630a16 0x10545a6405d90c2) (w 0x19ec1b58385063e 0x1c8e43688611842 0x25ac30285d71839 0x1c8c1e984f50e62)))) (q (q (q (w 0x2de429a8c5d00ba 0x18ac43b88690682 0x218c430850b10ea 0x175c319405d803a) (w 0x21a402e8c2e89eb 0x2fac2dc405d8c56 0x11bc63685fd0e47 0x74431886712f2)) (q (w 0x2c0c4d187270a02 0x21dc43787ab14ee 0x17f45e0482390ea 0x11bc5c884030b72) (w 0x74431882312f2 0x1eac53b8b030a02 0x2da443a887710de 0x1592411c9730e5a))) (q (q (w 0x54c2b8859903a2 0x182c29286eb0332 0xfac1f385d90bb6 0x21ac4398b950a6e) (w 0x1da4280882110be 0x1eac58189730f16 0x2e464378b610eaa 0x208e4388823185d)) (q (w 0x208a378c6950de1 0x176315886900ba 0x31f2270c31509c1 0x5b4292462b843a) (w 0x95435a453f8a7e 0x208e1b783cc8d6b 0x17825cac0310319 0x2c325d7c6eb0f0a))))) (q (q (q (q (w 0x170c3d74bc18746 0x11dc3ef8c710c2a 0x218c2378c2110ca 0x1c41e645c3803a) (w 0x21e42e18876983b 0x10d41ba8bae8b87 0x1d545a9862f10ae 0xb543b487990e4e)) (q (w 0x1e6c4b989a316c2 0x188c43388710ada 0x21cc2d8885f10d6 0x170e2e1886f10f2) (w 0x2eba3cdcc370bc1 0x119a61bc261086a 0x30dc3174c6d884a 0x170c3d24c378c6a))) (q (q (w 0x17430f886900ba 0x7461088628b87 0x31c62fd8a6b08de 0x1da42cb83e70ee1) (w 0x21e4438856d12e6 0x11fc410885f10d6 0x1e94638886f0a6e 0x187c2e1887310d2)) (q (w 0xe942d345c380ba 0xfc42a3867b0ee3 0xe1c04b83cc98e3 0x2aee1f88aba98e7) (w 0x2e145cf85c716f1 0x105c2334c7d8a8e 0xfc46398c809907 0xfd42a88b3c98e7)))) (q (q (q (w 0x6b45e64c81863e 0x169c2d68b3d0bd6 0x2f362a38b850c3a 0xd345e986230719) (w 0x255a642cc81062a 0x31cc37984250ab6 0x169c29a862310ce 0x13e41ab8c370ad6)) (q (w 0x1cb42d8885f10d6 0x268c39389730f32 0x31f443787ab1606 0x218c43b846f10e2) (w 0x3202379c38f003a 0x21b437989579906 0x21dc237886110f2 0x255a379c01d10c6))) (q (q (w 0x21b443086f307e2 0x11bc43b801d10c6 0x8c00f80a68de7 0x4343dc866100ca) (w 0x208442f8a490222 0x14d410785270ce2 0x169c2d5840d08a2 0xe942ba84a9095e)) (q (w 0x1bb461b886706de 0xc4c1c789b7069a 0x16c442f886b10c2 0x21bc432847108e6) (w 0x1e643938b03190a 0x25cc4d187ab0cea 0x21b44308871179a 0x21dc23786f310f2)))))) (q (q (q (q (q (w 0x1e9463c801d10c6 0x7e2e1805d10d2 0x7a032c1ad0b59 0xf3a00fc05d0c3e) (w 0x29e1a0867b13f6 0x103618983190929 0x215c400836f1659 0x18bc31a85fd05b2)) (q (w 0x13e41e98b190ad6 0x2c0c2fd886d09ee 0x2d843aa87210f56 0x18be19c89fe892b) (w 0x13e424a83d30626 0x25cc36a872d0f32 0x3084311886710e2 0x1eda24ac01d10c6))) (q (q (w 0x125443c4671874a 0x19d62fd8c2e892b 0x2c62379c7711679 0x125433a46718ce2) (w 0x27fc1b18b3c892b 0x19d61fa83130c46 0x174434894d0929 0x17430f801f0b86)) (q (w 0x1761d18b1e803f 0x1cb4388871f0701 0x1bac3c2438189ee 0x15945a9804e892b) (w 0x190c59f875514d2 0x217c435850116c2 0x21c4439856d003a 0x170e23a84fa809f)))) (q (q (q (w 0x148c3d2c5351679 0xf3c1e68321070a 0x11b41e384be8f6f 0x25361a08c5c90af) (w 0x13ec3028359183d 0x215a4abc72d0f16 0x4640978af90846 0x26a423a89e293f7)) (q (w 0x15b44b9872d07de 0x217c4358873009e 0x100c37b404f90e2 0x1c6427d845b07a6) (w 0x151c4b989a30e5a 0x151c2968321068a 0x1ee402788610a16 0x20044fd88650266))) (q (q (w 0x7443184c109aa 0x1334268887510ce 0x21a443c801f098e 0x12fc1e3812e8def) (w 0x9e429689e38806 0x9e630286090a6a 0x92424d85f30899 0xc7c06d80d10262)) (q (w 0x12dc1c28af9031a 0xf241e7854b0062 0x464436852d0a66 0x12de2a488610a16) (w 0x12dc19089e308b5 0x1e444ec84fb07a6 0x255c3888a7904f2 0x147c37b88770bae))))) (q (q (q (q (w 0x2184285885f10d6 0x4cc3dc804f0b1a 0x20044fd88650232 0x7443184c109aa) (w 0x1334268887510ce 0x21a443c801f098e 0x12de0e1856884f3 0xcc41e4866106de)) (q (w 0x305c59d43318642 0x117c5c78027033a 0x2dc19885290a46 0x1bac57c86a30e9e) (w 0xf4c1f687b70dda 0x1c643aa8b0309f6 0x268c5b087ab0e5a 0x9e4437850112e6))) (q (q (w 0x21c4410885f10d6 0x4cc3dc804f0b1a 0x135440089fb10ca 0x219c00e88630982) (w 0x131c26684d110ea 0x13e4348879003e 0x219402784771735 0x7443184c113f6)) (q (w 0x135440084c710ce 0x13e434801f10f2 0x14c20cec18b1705 0x13a13cc18b068a) (w 0x21e426388670c46 0xf3a027c01f10d2 0xf4c3dc83318122 0x25cc39684fb1352)))) (q (q (q (w 0x1526439801d10c6 0x2d342f9c43b0851 0x152443446099842 0x219400e88630682) (w 0x4ac064846c8a93 0x19ec0538609074e 0x11145cf46a38682 0x167c18f863f087e)) (q (w 0x6ac3b586a307e2 0x142c299852d182a 0x130443688610a92 0x219c2648801009e) (w 0x218c1a08869003e 0x2d322a4c865003a 0xe841c646a3819a 0x152435186088def))) (q (q (w 0x152600e886310ca 0x163c292802b0a45 0x31fc250856317fa 0x21bc31385011722) (w 0x2a4c3aa89a30e4e 0x1e143d58b0316c2 0x21ac43983eb0dd6 0x21a426284c310be)) (q (w 0x1cb427d8871003e 0x163e434804f12e6 0x1d94207802b0cc1 0x301c0e185250a46) (w 0x169c0ea85350afe 0xdbc2c085630ad2 0x208442f83c913fe 0x163443384c50c4e))))))) (q (q (q (q (q (q (w 0x342304c8710a02 0x106406d8239022a 0x12841e68af90b82 0x16042b1831f06de) (w 0x148c29a85a70ad6 0xf4c30483210672 0x1d545498b0309f6 0x2d843d5872d0e4e)) (q (w 0x21c428089731346 0x21842a4886f0b1e 0x2004432887510da 0x13c43488670992) (w 0x152600e8863003e 0x14d430a85d50e45 0x11bc3a2852310ee 0x2c0c5b08a930a02))) (q (q (w 0x31fa2c7c86f0f56 0xac2928537181a 0x1bac37287850666 0x163c19083531442) (w 0x189c42f886b10e6 0x7c26184c5009e 0x11bc00e886510d2 0x2c0c5b08a930a02)) (q (w 0x2fe22c7c86f0f56 0x2e3c2fe85b90942 0xd6c375874f0ec6 0x163462e83210a46) (w 0x1d545498b030b1e 0x21bc2808b610f56 0x21942a48871129a 0x74431885f10d6)))) (q (q (q (w 0x130c262804f0c4e 0x21a400f886710ea 0x14b41b5898e8a93 0x288437283348b1f) (w 0x1c6427d83eb0c13 0x21cc4b989a30e5a 0x1c8e00e885f10d6 0x7ac5da8c610319)) (q (w 0xf4c2d685a7034a 0x116c38a873109f6 0x14b42978321068a 0x175452d43458a8e) (w 0x27fc302854b0b02 0x182419083550a5a 0x1cc4388896b08b6 0x147c42f886b0e5a))) (q (q (w 0x2ee4095474590c6 0x17d44ab82710e3e 0xe9c3b5863f0baa 0x152c18c858106de) (w 0x21ac29689ff0792 0x2184285886710be 0x9c643b858d0a3e 0xdbc3c8c0910799)) (q (w 0x1daa4c7ca490962 0x1dae2d3863f0a96 0x45403780db0255 0x3fa06dcaf9012e) (w 0x37c3ef80ed0072 0x4ac087866101a6 0x18402b84b10086 0x36c1e6836f071a))))) (q (q (q (q (w 0x160c2c0863d063e 0x1ee41f686ed0ed6 0x1c844ab85d5131e 0x1c6c38987110d02) (w 0x9c4190833b08b6 0x21ac436874509f6 0x2004260882110be 0xd1443b858d0992)) (q (w 0x1314261851f0e46 0x102c430850b003e 0x13c2a4887510ce 0xe600e886310d2) (w 0x14b40c1859f14b5 0x18142ea8ab10a66 0x182419083550c16 0x1cc4388896b08b6))) (q (q (w 0x21ac1e984fb0e5a 0xd1443b851f10be 0x147c391803910c6 0x131402784c1003a) (w 0x7c26488010986 0x21d42a4840b10d2 0x76430850b10ce 0x1bb45fe837d0cc1)) (q (w 0x17040148327017a 0x1d54549845d08b6 0x268c5b087190e4e 0x21c400e886f0a02) (w 0x1314410885f10d6 0x102c434801f0986 0x7643388750a92 0x156c2588a491295)))) (q (q (q (w 0x2a4c2cb859d18fe 0x268c5b087690e4e 0x130c313887312e6 0x14d44388869003e) (w 0x218428587af0a8e 0x2a4c63f403990ea 0x21bc438850116c2 0x1bac3ef87850072)) (q (w 0x11d4535847308ee 0x102c00e846f09e2 0x13142618549089e 0x21a442f886b10ce) (w 0x21d40278627003e 0x7e19d8c52803b 0x31fa01cc1a50319 0xeac18f40bd892a))) (q (q (w 0x13c310801c81a7 0x36e1d283c8803b 0x13ec305859505e1 0x25cc4ec896b0daa) (w 0x1672076c9a30f56 0x187c00e40ff8e6a 0x102c22e401d809e 0x9c6205845a809f)) (q (w 0xb4c1a2c5d7140d 0x182633582c68a93 0x258a335c2390511 0xd844ff46818596) (w 0x43425647238626 0x1cd62f786188e63 0x169a3a2c7050eb5 0x723b5c31f075a)))))) (q (q (q (q (q (w 0x14b200ec8690cae 0x197c3c247df8a8e 0x252e30685a69043 0x13ea4abc4450bed) (w 0xb6431a40ff81fe 0x1be1d3806e931f 0x1eea4f1c441097d 0x131c35249fb8266)) (q (w 0x97405c80d88d4b 0x67c0ec80fb086e 0xbbc0948127095a 0x1b7c346871f05da) (w 0x2e616887390e5a 0x7641cd84370d31 0x3660948127033e 0x200a07dc115104d))) (q (q (w 0xaa444941d98262 0xe6e16882ee84bb 0x10de26389dd18bd 0x822346c84f0f2d) (w 0x12e41e846998372 0x281e58d834313bb 0xd0c235843b1325 0x45c07d4a499636)) (q (w 0x26564ca8b0081f7 0x308a52dc48312f1 0x31a2535c4830552 0x97c3194a798546) (w 0x1972558c2db05da 0x317a58fc2110426 0x12aa596c2d31556 0x15fa255c4f913ca)))) (q (q (q (w 0x132461249e58732 0xb3415082ec967f 0x8441098152971f 0x5400888269723) (w 0xf8c3dd4b9b9112 0x2ee61538662973f 0xe601882030071 0x2e6a5e6c4c916a1)) (q (w 0x8bc1044b9b8016 0x2ff6114820897f3 0x2252603c11f025d 0x6441064c0d8c42) (w 0x2a8c1064c1795b2 0x72c1034c1f8416 0x224430f88949847 0x30be117820a984b))) (q (q (w 0xd12629c17f0a5d 0x2841e74c5d8552 0x12c451c845a98d3 0x126418a849a9473) (w 0x125624a8b888933 0x82a24dc8891735 0x14dc5d84b898126 0x25f42934b9b842e)) (q (w 0x25f615485370c16 0x16aa5d8c1ab0321 0x23c5cf4c7383ce 0x29ca4eac85d13aa) (w 0xcec18f4b9f821a 0x287424787ec8677 0x2341e54c798532 0x261c5fb4c7d8686))))) (q (q (q (q (w 0x25fc3cc86d097ef 0xd0c04683ce9907 0x1d5c5818524990b 0xfbc4e78afe990f) (w 0x32262ea861a939f 0x243a645c24304fd 0x8a45304c8d8c42 0x16941044c8f82b2)) (q (w 0x324e35881fc9923 0x243a643c167190d 0x70454d4c95968a 0x32661118b00992f) (w 0xf9457f87a114d2 0x23c3e389fd0c82 0x2ae416c8b310982 0x12fc61d880f0c42))) (q (q (w 0x119c2368361023e 0x26c04a8ae30846 0x28454481f30f2a 0x28723d0c8a51206) (w 0x12740818bb3051e 0x169c5de852b156e 0xc7c1d687a11212 0x190425f8b0f0886)) (q (w 0x229408f862108de 0x119c1b0834b1206 0x254571842308da 0x7cc3ca80a11512) (w 0x190461a47a18136 0x286c30587930dbe 0x190429a8547156e 0x188455c834b08de)))) (q (q (q (w 0x108c233846d06c2 0x1e5404d809515c6 0x1e4e0508a8903e6 0x2ef62d689bd07fd) (w 0xa3a64dc3a107fd 0x1e4c24e8ab50206 0xd2c3b88ba10a56 0xe9418c808f1936)) (q (w 0x119c23683610716 0x1e5404d8ae30846 0x2540508a8903e6 0x1da464c47718f42) (w 0x24241f283b9146a 0x1e841b78b310ee2 0x11b419086211572 0x2b8c3e38a890846))) (q (q (w 0x23c04d80a10f2a 0x1904038809513fa 0x2c2c60f43b983e6 0x2a24603812115c6) (w 0xbba3b8c3b9158a 0x1e5616887939556 0x4bc54484bb0ee1 0x17cc23547718772)) (q (w 0x28d61a18b1b0f43 0x305c0c881590395 0x12f45934c99983e 0x20f464dcc1f006a) (w 0xee40978121023e 0x17c64c4c9d8ee2 0x1bdc1e74c9f982e 0x4e2650cb270def)))))))) (q (q (q (q (q (q (q (w 0x24224b3c10312ce 0x25643c58ac915ca 0x174c48585010a52 0xc7c6278445121a) (w 0x229448183c112ce 0x2bbc19c832102ce 0x32744d587710682 0x2b2623781030526)) (q (w 0x4e400a82270169 0xc641d3849d055e 0xbc56483cd071a 0x5f414584670206) (w 0x327c08a80cb019a 0xd0419c81450a12 0x22944818ca10686 0x4bc64e89ab0ee2))) (q (q (w 0x4e2017c9070772 0x171430b4ac98566 0x1cfc4af8ac90516 0x171610789090aaa) (w 0x38607082ad0209 0x8a409c80110912 0x2bbc01f85c5138a 0xc841a080b30322)) (q (w 0x2704593820915b2 0x2c24030805f07a6 0xbc003800f022e 0x26ac3b8890302ce) (w 0xbe1dc812f193a 0x1716106805f183d 0xbe1dc812f005e 0xee61e78c4b08d5)))) (q (q (q (w 0x1dc61a18b1b164e 0xd2a625c5750c61 0x11b42338c9d86c2 0x2a32652c4231947) (w 0x12ec5854ca783a6 0x23140978007183e 0x13a4544809b09ce 0x17c0974ca9805e)) (q (w 0x13a4603820d1062 0x32ae6548a89005e 0x4e416f848f156d 0xb7e27384e9118a) (w 0x234c1f7822316e9 0x2adc2978ba10a6a 0xe841d283450a16 0x1f9c25f82990716))) (q (q (w 0xb4c16f81311876 0x11bc3e08ab30c82 0x2a2456886211572 0xd841a584e9119a) (w 0x2b8c211846d08ce 0x32ac04a808f025a 0xbc27384e9118a 0x2a243118ca91512)) (q (w 0x48408f8ae285bf 0x265462f4b759512 0x19041f789958446 0x32ac5de88d29957) (w 0x18842958ab91662 0x80c1b087c10696 0x301c2368467011e 0x13a446281450846))))) (q (q (q (q (w 0x2b44544802f09ce 0x2dd45158ca905be 0xe2c25f42df9952 0x127418c84430717) (w 0x61c147852f0c26 0x11b423383610696 0x25404d8a550846 0x231416f8ab5025e)) (q (w 0x142c01784e709d2 0x2b465688a890c46 0x4b45ba8185183d 0x2a2416f8ab50242) (w 0x32a60c3828e977b 0x119c1b081030696 0x26c52a842308da 0x2ef40978ad1012a))) (q (q (w 0x231454482df156a 0xb7e01784e909ce 0x2b460a381450419 0x2ef617e82ff164d) (w 0x2b42655ca2f05bd 0x4845de811f1936 0x326e16f80a11956 0x4e23b8c0a10ee1)) (q (w 0xe9c08181b1016a 0x32641c68aa30516 0xabc51941b18782 0x89c47c801512fa) (w 0x40c09c87eb045e 0x305c10481670516 0x11bc0d8820d15b2 0x2bbc23684670642)))) (q (q (q (w 0x1a8c08a80cb019a 0x4bc32080611072 0x139c46d87710142 0xbc2728c9b11e6) (w 0xfe447c41b185be 0x2c44320813912fa 0x6c459389b30642 0x334233846f022a)) (q (w 0x236c16f80a1025e 0xbc27287eb09ce 0x259c6278a331936 0xa4414581670206) (w 0x32c0668467177a 0x6c441c812f022a 0x23cc27388db0ee2 0x28401784e51936))) (q (q (w 0x2c9c1a08c9f05be 0x4bc47987710362 0x326c46d82df0142 0xe9e01784e709ca) (w 0x1cfa4b3c0b30271 0xfc447e88f90a6e 0x2ef44b3848d091e 0x45c1e989b30642)) (q (w 0x23cc27388db164e 0x59c01784e51936 0x17c104820f041a 0x6c4588812f074e) (w 0x4e239fc2df0142 0x173c1288267020a 0x83408b800f050a 0x2cc01f8341182e)))))) (q (q (q (q (q (w 0x2c9c19c8b110412 0x2b6447987710362 0x28409783a700be 0x236c39f846705be) (w 0xbc27384e51936 0x149c29b88f884cf 0x1b5400889590452 0x4e447e82f1055a)) (q (w 0x99c14582931592 0x8240b3820f0166 0x17c1068ad9182e 0x26cc1a083a7022e) (w 0x6c45938b110642 0x1dc40508641025e 0x326c47984e711b6 0xbe16f802f09ca))) (q (q (w 0xf341a08063182d 0x169430a41b1879e 0xb7e30f8a0484cf 0x14b429981ab0319) (w 0x23e41fc87c4831b 0x7ea1d3c217042a 0x704483473f8382 0x259e63c888492b3)) (q (w 0xd0c58d843b08d5 0x24241fc87c692fb 0x2a82564c217042a 0x1e544074aa18242) (w 0x1e5632081070232 0x2ad263cc4ff0ad1 0x326611c82430522 0x7f4553caa70585)))) (q (q (q (w 0x32ae1a085329937 0x27ba656c3410319 0x1e02657c2d90c42 0x1b344c385290a02) (w 0x14a2657ccaf058a 0x140456d4a9d953a 0x90c6574adb8382 0x27742364caf82e2)) (q (w 0xd04657870c93bb 0x188c39589dd0642 0x2f9c39d8a55104e 0x41c08c8121023e) (w 0x2b6e0b88ada93bb 0xbc272886711ee 0x69c128828a97cf 0x32be61f818f02b6))) (q (q (w 0x26cc1a08be71106 0x41c22783d10642 0x277451184e500c2 0x7ea5f3c5b1005e) (w 0x219c36689f5074e 0xb7a1d3c4e5005e 0x23dc0e083a714e6 0xbc2728867020e)) (q (w 0xf444d9817105bf 0x219c030844f1612 0x27742728117101a 0xa4c54343a7805e) (w 0x59c148828f0472 0x20340838b0905be 0x27741d38883022e 0x2f9c47d84e5005e))))) (q (q (q (q (w 0xbc4ee8a2309ca 0xe9e16c8b2e85bf 0xe9c543c61f121d 0x8e4164897f0f32) (w 0x23bc0838caf160a 0x147c4848117101e 0x288c16f88690382 0x21a21d3c02f13ba)) (q (w 0x2a1a597c02f042e 0x279c55e890b0cca 0x22140b881fb0d52 0x21a408381c1074e) (w 0x27745118117101e 0xb7c4848b2f005e 0x2dba1d3c2df120e 0x19045cf84cb05b2))) (q (q (w 0x32bc56d88848ccb 0xbc43481071216 0x5cc0b58a8c950f 0x3544238527151b) (w 0x261c345812701ae 0x15d42b9890d0fda 0x121c24486cd0d9e 0x119c5cf82d90cca)) (q (w 0x187c20b8a0514da 0xc842158907150e 0xe9c58483d1138a 0x23bc4078b0715de) (w 0x228c480883b10d2 0x10c08b806105be 0x277450181071446 0xb6454840d5805e)))) (q (q (q (w 0x281453685d5173e 0x1424485861f0ba6 0x21a4577864115b6 0x241c40788ef005e) (w 0x2c145168107110a 0x35e2368321005e 0x187c5028c8314e5 0x142447d85d30baa)) (q (w 0x20344418af115b6 0xc8406b84e510ce 0x3345778b0508da 0x35435181150196) (w 0x28b4083802f13ba 0x28b45018a4881ab 0x90c2de40d781aa 0x35450380d6824f))) (q (q (w 0x35e1b783ca81ab 0xb7e17a86f10665 0x220a199c3a90801 0x2a4c2de43a78c42) (w 0x122635881fa8797 0x14263e384e50f89 0x15ce3f684e50fd5 0x199643484e510cd)) (q (w 0x244a351c24304f9 0x1bc628b851916f2 0x220a433c217174d 0x19924eec88509ca) (w 0xee45a64665805e 0x23e21dcc341160e 0x23ea503c90909ca 0x2432511c90b09ca))))))) (q (q (q (q (q (w 0xb0a539c8fd09ca 0xb642808243153a 0x251449b8941155e 0x35606a812e950f) (w 0x2a4646684e91205 0x2a761b5836308d5 0x1fb255ec1311011 0x30fa578c7c7026a)) (q (w 0x2dbe31184bb1616 0x2dd25d3c07b03fd 0x354544812f16de 0xd1c56d8af496df) (w 0x2cc4559846d0642 0x2ccc54486230976 0x2ad45ba8107005e 0x301c06a812f16de))) (q (q (w 0x1fb206ac0d51512 0x234a56dc7e709d2 0x16ba5b7c90909d2 0x119c55b8613161e) (w 0x175c14784bf16de 0xdbc2b5856d0806 0x17042dd820f02ce 0x7f410085690aca)) (q (w 0x1b2c4fa8ad514ee 0x4b403882c30d9a 0x7045488a8901aa 0x2a46169802f1666) (w 0x8e464c80311609 0x140406a802f1522 0x90c5534a9195ea 0xb4c5488ab5157e)))) (q (q (q (w 0x2ccc06a80710382 0x3272548caf5005e 0x2a9e23684670066 0x2cc455c8a911565) (w 0x2a2406a8aa70842 0x32bc0188c3e9523 0x2bd6237857c956b 0x2c3e32082a91735)) (q (w 0x2a4654486211521 0x2dd601880330a65 0x2f9e3e384e90f81 0x2f9c10a864118bd) (w 0x320e0178b33010a 0x320c36a896f1359 0x1c40428be7042a 0x188455c802f1666))) (q (q (w 0x2f9e59880d51512 0x2dd423684210a15 0x2ada641ca2d0066 0x16b42a382d318ba) (w 0x119c23786231566 0x2bc56d8ae30846 0x320c05180b1026a 0x188455c802f17ce)) (q (w 0x2be06a8a891522 0xb4c0e082170d4d 0x19043108b311572 0x2ccc54480d500e2) (w 0x2be0578b6f005e 0x119c2b9846f161d 0x27cc332841914be 0x324c3a440b181aa))))) (q (q (q (q (w 0x1e0464b89ee8ae7 0x27cc00c8af90c42 0x274048809700e2 0x24ea4f9c0d5015e) (w 0x1f4c2c584fd07de 0x140429a891f1216 0x2c0c4ec85290a4e 0x70455f86ab0d5e)) (q (w 0x2bc04880710c82 0x2a260b884c101aa 0x149c2ea8b29150d 0x2c0c36884f504fa) (w 0x1aa43558a1713c2 0x1aae16c82430c82 0x7fc10782191501 0x30ec1d688170d56))) (q (q (w 0x241c3e78939063e 0xbc5448917126a 0x2bc0488a2d00e2 0x1304310862301aa) (w 0xfb457b46ab82e2 0x276454984fd0b82 0x14d463787470e82 0x17744e788730b16)) (q (w 0xe3c400877505b2 0xc7c61d85010486 0x21c443a88790f72 0x21ac42f886910da) (w 0x113c01786410d56 0x3540578091145a 0x13043108623093e 0x2a5449544b5896a)))) (q (q (q (w 0x205416c89cf1936 0x30ec0e08243075a 0x24a4498892d063e 0x1bc4482886f0f9a) (w 0x1c40178641096a 0x188c05b8091145a 0x215c22184c10c42 0xf1419c8321025a)) (q (w 0x119c23780af08da 0x12d606a89f30846 0x14d410785730a45 0x273c447858b0b56) (w 0x14041d6880305b2 0x221418f8c3b0382 0x222c44688951122 0x1904444885d0f76))) (q (q (w 0x2445168071005e 0x110c26086210c46 0xce4190812d10ae 0x11bc057846d078a) (w 0x3544f9842308ce 0x325c49343ad896a 0x30ec43687cb122e 0xeb414781030272)) (w 0x215c23684670672 0x1c401784230c42 0x2bc0488a2d025a 0x1d6c9f301aa))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,11677712430),(15,1121523315976560841),(23,1433695),(28,100067437764751),(39,103367400751576146292432918),(46,8412710709141305884866),(50,1085495067505270953),(54,9334975834338937225364),(55,914325292021031050),(83,8523377664984039940300),(87,14430093407),(88,65894390228282233796223071),(92,58654781710055101314142536607662841882),(94,503638508511097500995821946896978467684418),(98,916177787583101432530488442964),(105,8744783628215627874498),(106,14429569119),(107,936862535235256395),(108,25942769225122153660684405521167855167062856146970),(109,1067467474789310662),(112,7969952807180618113160),(118,38690090848694061817856056),(125,819741454247182390),(127,316946806048821131826755665968),(147,1666395641519685687),(157,80273610948643),(162,873790146729820294),(163,873792345753075846),(164,873796743799586950),(165,124804368777350),(169,14905419600110310195234),(170,873793445264703622),(171,873797843311214726),(178,107214464712872),(187,10846928735012546469894),(188,10847144907794660253702),(189,10847144912192706764806),(198,8523413684433464967302),(199,1035923583082487942),(200,1035927981128999046),(201,1035927981531652230),(205,316947410474823938545774420047),(206,1040455772629557383),(216,532377088673105276788441964678),(226,2150183021712667094620374800023562),(228,11678351531),(229,11544125578),(230,11678343306),(236,100065826226204),(274,2271877479334687806636249575604240),(291,11289920813158069854226),(295,100067639189650),(296,133052988022930),(302,1116992766971658265),(307,9187577559522083479729),(312,103367400751576146292432966),(316,1044962121035997319),(335,13872496542762679066649),(366,33615965075103633936962293803352315611877976113218),(367,247614002861602096447494873094),(389,14794739153262386675778),(401,1121529912375042229),(408,114363102445713),(409,1080985420631179408),(410,6937391252185562137352696987500616),(411,12027736550504451858438),(413,69823878752919380542677186),(418,4612231017210124402744),(420,963883583378350214),(421,1035941177416278150),(422,69521130771167260737863874),(430,12322848430735546228806),(434,1121528813870252208),(440,2028466290842674116885172300431366),(444,127007620407462),(447,12175256455500821782538),(448,11693295535792812055510775241630536066174116446242),(449,6775141880085588885621298107613254),(453,66499000698578074529382538),(454,119860459298954),(461,175930450771997),(467,139100435464246),(470,1035948325248221279),(476,1040456872678252686),(485,1878064824006098994),(505,8412670175645416308881),(507,133603012305043),(514,2028466291749516060052333485178886),(518,136354006221005),(520,12470404365078758055954),(521,6937420966373282454330931436748870),(531,1089990970954121427),(532,1089990970819895442),(539,38690238350587407987507248),(548,623997044361412295409798979800),(555,19109741770262304693154949029712674830),(580,1950085030084952102),(582,8412692696941886718105),(585,9187505488733100589209),(586,4192714342501109059612010883309064809450373186),(588,136354006220952),(589,819754099772031030),(597,2596388618048186549764578194571290),(603,1630361895557480459),(619,2515266406971510306941989988876316),(622,9335079443521531822237),(624,995415378108162204),(634,114852675792889122835365948),(641,194620672491619),(642,194621209362531),(643,194621209395299),(644,119856431882256),(645,16242204866),(671,13208413748962376736809),(672,13282160193960348811304),(673,13282196222757367775272),(674,13282196226605859799080),(676,563016481593032760),(682,1080992019110232232),(683,1117020816129196200),(684,1117024664621220008),(699,111225898334040836526440525),(700,20771479616325677961960456857401491490),(701,2271899778577775247328590166507564),(702,14497275975),(703,13429788193594314162220),(707,846785747288966696202599587919),(708,131957301805228),(709,9298244508218461757648),(711,74962256293719262833090758),(731,132506721845329),(737,106390195037559124554080336),(738,96218408771726),(752,13724918087124272185396),(753,13724936101522781667380),(754,13724936103172250435636),(760,2332724719933924086383570313297926),(761,1089990971155439762),(762,1117027414004367540),(763,1135041812513849524),(764,1135043461982617780),(772,190769294295066),(789,15089945614031377539106),(791,8043748804420351656137),(801,28455207006),(812,14351864145614343323654),(813,8486466158039661658246),(814,14315123789751604543522),(815,14942159955973048975366),(816,15089733908562725388294),(817,15089887040847405711394),(818,14630510638),(819,3724368744495445259213762556098501381221564482),(820,8080610766820489085070),(821,101167352037427),(822,3547451),(823,136904768684149),(824,623996742093014362358575358152),(825,3350799),(826,1135040712935071945),(827,3514641),(828,3547409),(829,1040449725382910154),(830,3186967),(831,3318039),(832,103912439529520),(833,3186971),(835,3318043),(837,3514653),(838,576529478088851504),(839,14499591230488700059682),(840,616566985867723449839643246684),(841,14794739135668052885538),(842,14499591248083033849922),(843,28992077918),(844,96768768458795),(845,3186983),(847,1002761658545695085601533558850),(849,1396179110161997862),(850,4612122919274396975152),(851,4722636725238720970766),(854,20335034462),(856,3547439),(857,118761685901447),(858,282280554205729115229634494482),(860,3383607),(862,2548015),(864,3547447),(865,614054529363309102598229131288),(866,3350841),(867,136903694032953),(868,576512433376870426),(873,80273610948675),(876,3088705),(879,3547457),(880,3187043),(881,2028448957264014187361744988487686),(882,3187015),(883,14647165200672710262850),(884,3252597),(885,14942313105852063088706),(886,15052993570294320398402),(887,3318091),(888,125908511481958),(889,1135039612819472587),(890,3318099),(891,8043712772873949134986),(892,80273610948709),(894,3023183),(896,2941263),(897,3481935),(898,3514703),(900,3187027),(902,1035908187906162790),(904,3383639),(906,3449175),(908,3514711),(911,3383643),(912,3416411),(913,981904029738721481),(914,264948790558054204299589312554),(915,3514715),(916,4722875442960160981071),(917,1089951383434608754),(920,12765570287955625000989),(921,316946806196426611263493832784),(922,1139547609419415733),(923,1080944184179867760),(925,702641815480746012),(927,1360145914559586342),(929,4722789871818260496410),(930,2974031),(937,3383659),(938,3416427),(940,596757225045783636285458874541),(947,1116972981198831736),(949,596757225045801650684908077250),(950,24764219486),(951,13208413754460270772294),(952,1026938926433427591),(955,9298086821201158496334),(956,3039595),(960,80273610948714),(964,1884387),(966,316949224343182218854134317112),(967,136355079839911),(968,114363102478481),(969,576493740873826330),(970,8080372015009959903274),(971,175930249510960),(973,2434178864865468816020628893401122),(974,576512433376804890),(976,8929206034605851328658),(978,1135039611208826985),(979,576514084926357584),(980,25569525854),(981,28186771550),(982,68725987041368),(983,75264192600716640590872729),(984,826976288808761382545797021775),(987,7261726632732959085979889155498082),(991,13318999609771288756258),(1006,684627416971264024),(1007,1121528813870399686),(1023,316950433453554853060027416670),(1027,100617260490887),(1040,13761568335255637671942),(1041,114363101986891),(1043,819735405792378934),(1044,68915929865480813025755282),(1045,175930450837533),(1046,38689574254288856049926223),(1048,927821796849270862),(1050,963869287847886934),(1052,981864992377716826),(1054,80273610948704),(1056,1085489020191482032),(1057,64080595611984007657504902),(1059,20106703344301110340738612848971055138),(1061,1035943925054292115),(1063,21542994014),(1065,38690238422652149052342320),(1067,66499000721098271890817167),(1069,1135006073687965820),(1075,11806492730052514799641),(1109,12349530151),(1187,783705507583754289),(1188,13429788191944845393964),(1189,9187582063123053093072),(1190,127008023109721),(1191,196819561537603),(1192,196819561537571),(1193,1026942225639678146),(1194,113813011112078),(1195,1135041812513890484),(1196,6442836011),(1197,136905573990457),(1198,1364647318519332902),(1199,1117019159009239136),(1200,1117019161626460249),(1201,70375052902448),(1202,1117024659184681049),(1203,977399328853983289),(1204,238052857806896),(1205,3449209),(1206,4722911482203211235376),(1207,3383599),(1208,13872496542763753201752),(1209,27717009502),(1210,576512432705716250),(1211,4722911482202540408888),(1212,576514084926357592),(1213,576514084926324816),(1214,118211795869831),(1215,3383611),(1216,8855473062466563088465),(1217,1139547611231617208),(1218,2028448957264014187371642338213922),(1219,3481959),(1220,1914086473058533414),(1221,38690090862213657397018712),(1222,12282380345),(1223,14020102025498287898653),(1224,1026940026280878283),(1225,68916778559838786648817806),(1226,4722929494952654798865),(1227,100617193595046),(1228,11142297321521979711530),(1229,2515288693821595256373964144181282),(1230,316946806196426584322304458766),(1231,1441222257086496815),(1232,8855419025868775497821),(1233,28723642462),(1234,131951865233469),(1235,114363101986887),(1236,12987016787982040104977),(1237,14631485535),(1238,1360145914559586318),(1239,911162559004888571988586995760),(1240,124523824041332733221929008),(1241,8043712770668483002454),(1242,1396182408629731366),(1243,569518614656042153484305891522),(1244,626472622171585122908373622984),(1245,1135043461982617785),(1246,132506722082992),(1247,109962371203209),(1248,14430118089),(1249,5111781310923741958273034491379750),(1250,72846267160992591470190726),(1251,2629947),(1252,1121528814205984944),(1253,1044962122311065775),(1254,1121523864993988761),(1256,38690238400128653357350941),(1257,963850593868234838),(1258,6715258910908740976686),(1259,15200693644016407478328),(1260,3514721),(1261,2892097),(1262,119858982019126),(1263,2744623),(1264,3449143),(1265,8117553797862142460053),(1266,13429788193594314203180),(1267,3416379),(1268,16912490592),(1269,14630789210),(1270,38689205319407381120516144),(1271,1134987379708313724),(1272,981863339888590894),(1273,14429601887),(1274,3481903),(1275,3505133601425021083662),(1276,132506722107441),(1277,100066094661648),(1278,78621524475950),(1279,981899081869263046),(1280,117659421892654),(1281,15369715807),(1282,138553095848031),(1283,131956025983071),(1284,576529479028670520),(1285,4722789847626051534862),(1286,2810191),(1287,1117010367546572857),(1288,127005875388591),(1289,1117010367546597430),(1290,38689205292383034577305622),(1291,3416445),(1292,1121530462063755417),(1293,136345884762167),(1294,136351656443961),(1295,113811266068650),(1296,14315123807345938333762),(1297,133055537627231),(1298,3579091739248066789424),(1299,120411020517523),(1300,873798942822842502),(1301,11745312907),(1302,1761475),(1303,13892968602),(1304,4722636725238720937998),(1305,9150283194377475915866),(1306,8929206034605582467207),(1307,2892111),(1308,232760233695066539720165605402),(1309,1139547611231748312),(1310,9187528005075795230806),(1311,2031745),(1312,1035945575462789254),(1313,1040432130981970062),(1314,8929260079443331440723),(1315,16912711741),(1316,8412683685343913951367),(1317,126454307012669),(1318,133051376877629),(1319,8560329705972183711912),(1320,15503745190),(1321,13208413754460270542886),(1322,968374534997622918),(1323,63228831621216),(1324,596757225119620152176533700742),(1325,4722911471757179977753),(1326,118761685950611),(1327,118211795427475),(1328,74962293209726508034556072),(1329,16711983288),(1330,132505715417264),(1331,8855414550312466382990),(1332,3481969),(1333,38690090776634818378039321),(1334,1135026963334561885),(1335,131955691233424),(1336,1040445877024571527),(1337,136354072559711),(1338,1441222253261217809),(1339,3449203),(1340,1441222257892335669),(1341,833263249520951440),(1342,4722929496600915443768),(1343,8486484158686758821927),(1345,138554371571884),(1346,226507985748024),(1349,2028404385074964498368057458114566),(1350,17115838850114959986196219847254360074),(1351,113643749955256794804297784),(1353,3416435),(1355,1360145914492403726),(1356,136346555850807),(1357,4612113886233330065422),(1358,15638126793),(1359,13651153631026661179442),(1360,120406926213216),(1361,11879669898),(1362,1364653915589197874),(1363,1035946125889749135),(1364,136349642858551),(1365,176475643133978),(1366,563002183982071834),(1367,1116988373153439787),(1368,14020966718277151326261),(1370,8929260060206710276239),(1373,8892357580805304344770),(1374,113259965956124),(1375,11142297321521912561678),(1376,172634801668122),(1377,8892393606303452627088),(1378,14362984543),(1379,1441222257623359536),(1380,941366128016760879),(1381,119857035821084),(1382,136352528539703),(1383,1666395090623021111),(1384,7158124910807975280774),(1385,1117027414004408500),(1386,3481963),(1387,103915594293390),(1388,96218677321870),(1390,1414193508939915290),(1391,1630362445917274159),(1392,2974007),(1394,1085482423054205080),(1395,1085481323140268174),(1396,13355960682153647882282),(1397,35063092006408789468790858),(1398,238048294354986),(1399,126458467762271),(1400,6442647568),(1401,14630600799),(1402,14429134919),(1405,131953073455153),(1406,131951059410991),(1407,114852675792884724251983932),(1408,111225898334040836727767088),(1409,3449191),(1410,1035928531555958918),(1411,1040449725315760270),(1412,114363102093451),(1413,118211594215559),(1414,8412710712439907877058),(1416,114363102478511),(1417,936862535503896711),(1418,14430126281),(1419,1080963428250878096),(1420,74962293209726508034818248),(1421,118211594543239),(1422,12282282035),(1423,14315123789751940145186),(1424,16616688715104353167133541411229655046),(1425,75264635363109006095352008),(1426,1914089222441615402),(1427,113813011087535),(1429,981902376980627483),(1430,576529475001729050),(1431,62128850198577),(1434,133605361385687),(1435,136905573990569),(1436,101167352160403),(1437,38690238458685344117882936),(1438,1135039612819472588),(1439,3579091738698310877213),(1440,563003285842837578),(1441,916185041101089603360561643547),(1442,13356005721448725102666),(1443,132505111232617),(1444,132505110650929),(1445,931027632500442599685479923737),(1446,127008023134415),(1447,38689205292379186219532358),(1448,38689205310399632647012378),(1449,111225898279994892151955529),(1450,123617277192007761833295906),(1451,111225898279994892219064399),(1452,1085494518957400233),(1453,106390194929471083827028041),(1454,1035925232752582790),(1455,316950433269001833483577524284),(1456,27918336094),(1457,4722929486155689426973),(1458,9187573055923462799573),(1459,4722929496601989464156),(1460,12987449150588899278940),(1461,9187577559523492823249),(1462,1121523865061089449),(1464,4722789852024635015190),(1465,114363102478471),(1466,127008760782983),(1467,106390195001530327535157327),(1468,1044962122311327951),(1469,1121523315976634537),(1470,1044962122311065769),(1471,1121523315976364201),(1472,70126220951341723301773506),(1473,1040455772629418119),(1474,1121530463808970968),(1475,936862535235461255),(1476,932341891634348177),(1477,8855486620552901755047),(1478,14020628948305098539068),(1479,175930450812953),(1480,14905419600110645796898),(1481,1121530461929537689),(1482,819750800968704143),(1483,4462635249165255837419295248351370),(1484,73752592536779443454320793),(1485,38690090848697359949824047),(1486,100949475365906288218857546),(1487,11585118287072999104541),(1488,1121528814205984976),(1489,544999332492312601),(1490,100953275899619967203147855),(1491,11142189231282564939793),(1492,4722875449008146071632),(1493,70375052869680),(1494,123616539322239865447612450),(1495,2434178864865468816033824912195636),(1496,1049465169229701254),(1497,72846488431803298042544184),(1498,810743601982406702),(1499,981870491076739207),(1500,123617129618052973133660194),(1501,17780452892580513814275791073520713762),(1502,13893132463),(1503,12281389107),(1504,8412710712439840768194),(1505,1878060425422848074),(1506,986402681496641678),(1507,4722929496601049923644),(1508,100949106390483070995275783),(1509,1135039612752437449),(1510,38689205305894383349112858),(1511,17780534069267299817583672046115242063),(1512,70375052902456),(1513,69521130771167260804972683),(1514,569518312424587249826945106114),(1515,103366736668787293322403865),(1516,873790146729861258),(1517,1666466560019808338),(1518,13318999627365622546498),(1519,2271889873848535090615370251567138),(1520,2332744531810993868252225357930575),(1521,113813011087375),(1522,534850550051423518200243028102),(1524,1121523865060548665),(1525,14497275987),(1526,70377133555760),(1527,4722875446807511892016),(1528,73148498570860252624249006),(1529,3039579),(1530,118211594018951),(1531,128457260727661745998151750),(1532,1085463728873414798),(1533,1630361895557636173),(1534,1085463729074946190),(1535,7627077366491404415415201427030088),(1536,106390195001530327535124559),(1537,13466573562360965169186),(1538,1121530462130856089),(1539,14698045582),(1540,940873120095347694268727517276),(1541,1121523315976626377),(1542,120408738070582),(1543,122105197364106410166902818),(1544,127008761258150),(1545,1085494518957547718),(1546,1085494518957662409),(1547,8486322025257252274310),(1548,132506990485703),(1549,132506990485680),(1550,114363102478351),(1551,96218408665226),(1552,127008090284239),(1553,792729753228722314),(1554,100063880560694),(1555,106390195055573523063570461),(1556,127008090284167),(1557,101167351947411),(1558,1085481871217631337),(1559,1085463728604979342),(1560,940873120095347681622732800057),(1561,911162559152462534475478999119),(1562,175930451402808),(1563,4237315833064303522959802078134545244209348674),(1564,175934276632636),(1565,8412710713539151020189),(1566,10215804678950112822160356924273177021203743819307332139276236253135757384),(1567,133053189243026),(1568,1089998115698786439),(1569,136904701567177),(1570,136905573728345),(1571,792356889777502008656752508988),(1572,175934276632624),(1573,114852675792886373519163437),(1574,75264524651118265860980930),(1575,9187505488733838868674),(1576,118761685901513),(1577,1044962122311000233),(1578,70126220951343373106135234),(1579,238056683601968),(1580,9298262528113455333559),(1581,76171514204273961640591561),(1582,4612231017210124402713),(1583,175930451402800),(1584,1139547610493149365),(1585,123314123368387317909225538),(1586,4722888963654916227154),(1587,127008761233513),(1588,114363102445743),(1589,69521241478653850850771138),(1590,133605160050835),(1592,9187564043225576104141),(1593,1085497266528559277),(1594,76473745650164372365574357),(1595,9039931532844889342146),(1596,1630427866859126826),(1597,9187564044322335940742),(1598,7933036814230610911367),(1599,921139219441970303187357958226),(1600,623997044324460250020454170818),(1602,968388282986668167),(1603,1634898480936575074),(1604,1121523865061097589),(1605,1396179110161997846),(1606,14697857120),(1607,74962293209726508034547885),(1608,8892380097151891751054),(1610,109417084343102678267330634),(1611,4612167955817473122318),(1615,8486322025256245641350),(1616,8043712770123626561674),(1617,1035946125889749126),(1618,8486488680436113498246),(1619,16616688737389691836617105506075492358),(1620,127005942538415),(1621,1040455773166624934),(1622,69823804979453883109982342),(1623,8929260060206710276230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400306,get4 s2400306 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400306 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d60b8895d157d 0x13f620c844308cd 0x15ce18989c10c5d 0x27742eec24d1609) (w 0x10942368321096a 0x2bc04e8071005e 0x18be577866501aa 0x281c0d681b30b59)) (q (w 0xc7c53980b10576 0x15cc5018a2d189e 0x119c0818249078a 0x2bc04e8b05019e) (w 0x277414789f3005e 0x19945778321096a 0x2c606a83ad00e2 0x4e4158806d0029))) (q (q (w 0x40c0588319093a 0x92406380cf08ce 0x12d44ee8b05051e 0x4b4038802f0642) (w 0x280c4f9809d0122 0xeb42b98aef0cca 0x1702058c0d5015e 0x90c55244b59526)) (q (w 0x33c58289dd157e 0x1894058846d0806 0x1c4017862f1446 0x27cc06a80af013a) (w 0x2bcc33281c115de 0x2a6c50240b1875a 0x2c42808a230c3e 0x142433280710382)))) (q (q (q (w 0x2bbc06a80af0122 0x16aa058c3ad15e6 0x86450383f101b6 0xc7a06dc665041e) (w 0x86406d8a0714ca 0x19945018a2d041e 0x10ec05780910a12 0x36e06a846b08da)) (q (w 0x142a1d6c21518bd 0xd045a685330b96 0x2c60578a2d0162 0x36e057834101b5) (w 0x9d40c684ff159d 0x288c2018341005e 0x25c0a28b4d084a 0x2a4c51680af013a))) (q (q (w 0x59c06d81ff0d52 0x35403886650162 0xa2c14989f681b7 0x2d3406780db13ba) (w 0x2c40a2816700e2 0x1994516809d012e 0x35405780910a12 0x14a42808af281b7)) (q (w 0x9345118aef02ce 0x2c14067846d0642 0x51401780db0326 0x28b404e80970162) (w 0x281a2e5c0d5015e 0x1ac40ff82190b5a 0x11b41e285cb0e92 0x2c140d581a5019e))))) (q (q (q (q (w 0x142406d8193031e 0x244038802f0cca 0x25c058814502ce 0x35451680af013a) (w 0x24cc64b893e81b7 0xbba10cc7d110e6 0x19044b786d5148e 0x296419c8c3b15f6)) (q (w 0x11b40d2885709fa 0x2d340c7815d0356 0x51406d86210846 0x28b404e80970162) (w 0x3540578091025a 0xfbc4e14339805e 0xce40ff88690f72 0x17dc30b8afb0432))) (q (q (w 0x69c0d581a514b2 0xc84582824902ba 0x11b40c9818f09fa 0x188c3108b4d10ae) (w 0x59c0a280db0846 0x25c048809d0162 0x1c40968a2d015e 0x2802057c02f01aa)) (q (w 0x18c2017c0af005e 0x285c16185650b6a 0x1b5436b897f0ea6 0x23b42b68c5f05a6) (w 0x704311862111d2 0x1904273821711ca 0x2c601780af1356 0x3564d582d31919)))) (q (q (q (w 0x4ba06dc0af0162 0x64e038812d820e 0x25bc01781fd058e 0x2cbc17786d512fe) (w 0x36e32080db0162 0x7ec16181670cd5 0x36a10cc6b10cda 0x2c6058802f12b2)) (q (w 0x2bc47384e71211 0xcf457340b18162 0x35605780d481b7 0x241419cc5470a5d) (w 0x9fc0b381711436 0x237405880ef0506 0x278431188a50a16 0x256406a82c30d96))) (q (q (w 0xcf605789ab005e 0x185c30e8445092d 0x2bc5628547003e 0x59c0fd44fd8162) (w 0x18742488c588a13 0x2c42a384fd0c2e 0x2bc4d586210c46 0x172e038812e89fb)) (q (w 0x1f1c10a8a9b0f2a 0x243c0178959026a 0x18be05789ab0c42 0x261c0fd8ac90f6d) (w 0x115c366807113ea 0xa3c11c81670586 0x188456280b10516 0x354017895911ba)))))) (q (q (q (q (q (w 0x188c48589070a02 0x290222bc0af1356 0x115c482466587ea 0x188c452850b09fa) (w 0x1f1a22bc0af1356 0x1fb436a8135075a 0x90c161833d12fe 0x242c01789590c82)) (q (w 0x26ac310890f0c46 0x44a19ec0d5015e 0x1dc09280050d0a 0x1f1c09c8a9b00e6) (w 0x18bc41d88a3093e 0x914310890f155a 0xbb436a897f0586 0xbc4ac80d50c82))) (q (q (w 0x2bc4d586231216 0x14048812e800b 0x25645628aad020e 0x26ac310890f005e) (w 0x115c4864005815e 0x1fb400282930552 0x1619e88850c5e 0xfe41e684bd025d)) (q (w 0x64c59640778122 0x1dc3e182151536 0x23b40588ac50c82 0x139c47281c10c42) (w 0x2bc4d5802f000a 0xbe1e98b46800b 0x1de11d82d50585 0x2c72057c09d14e1)))) (q (q (q (w 0xe8c1c640b182ce 0xcf61b18a4081ab 0x29020f8c1f10021 0x14042dd445786c2) (w 0x18be2a885a689fb 0x190632a82171339 0x1672335c32b0779 0xf84399468587ca)) (q (w 0x194c60046a98ca6 0x1b2e3298b568d57 0xb4c366caed0d2d 0x44005872a8da3) (w 0x16ac4474733923e 0x51c0a282068e93 0x1d4e0b280110016 0x824103805917b1))) (q (q (w 0x1d4e00a87528eeb 0x12ce259843d0851 0x2a0a3cac2290ee9 0x16a42d687b98756) (w 0x71c04d81468f97 0x200611482070416 0x81a42bcc110691 0x323a434c1ad034e)) (q (w 0x26c097486b8b06 0xf8c1f788d290db 0x131c264881e90df 0x2a9c0c380a290e3) (w 0x207424187d890e7 0x23f424187ea90f3 0x267654e855692bb 0xeea4d5c377076d))))) (q (q (q (q (w 0x109465149c386ee 0x23c04a8018939f 0x61414849dd8136 0x2140448a5493e7) (w 0x2806095813893ef 0x4ba501c033025d 0x135447f4a058146 0x1f52503c871101a)) (q (w 0x235250dc8d707c6 0x211c49847778eee 0x14442eb85db10b2 0x29c62eb89349447) (w 0x29b2539c5011115 0x6241054a6d940e 0x2e2a543cb751503 0x2a2630b861906d6))) (q (q (w 0x72a548c31907fd 0x564434820b00b6 0x1662434c1ad034e 0x2a6e10b8a958a6e) (w 0x2a9622d8a0d076d 0x14556c65712f1 0x1962a980649567 0x17bc31f826b0c2d)) (q (w 0x2ae61bb84ae956f 0x25a255fc3fd063d 0x241a54969841e 0x2ea2562c42908d6) (w 0x1a9256dc6470ada 0xdac2ac46a5800a 0x91a571c6130366 0x1a8435b817b029e)))) (q (q (q (w 0xb1c01180c10cbe 0x25fc0fd81fd0586 0x70417586d512de 0x7f402282c6829f) (w 0x53c36a896f12fe 0x15920a7c1c105d6 0x153c29742478382 0x29041d189fe8d43)) (q (w 0x195c4f446b7869a 0x1374171863e93d3 0x195c14c8baa95cf 0x14044c4864295df) (w 0x2bce01a846a9313 0x11e623a84790fd9 0x11e43fc84771219 0x237424187e895ef))) (q (q (w 0x1724067825095f3 0x32442aa45c984d2 0x4840a24b0f86d2 0x2be44754b29823e) (w 0xddc49c4b2d95ee 0x1f9c23b88c4965f 0x2cce52a89d29663 0x2d1e48384770fe5)) (q (w 0x2d5e3fb84771215 0x6c25b7c05b040d 0x2dbc10541b18132 0xcf458783ce96df) (w 0xc4c1c68954961f 0x2f662a987ca9753 0x2f9e23283630c39 0xc7428c84970c29))))))) (q (q (q (q (q (q (w 0x20c2600c3170a3a 0x21fa62cc145177a 0x27b2637c88f07c2 0xc6424b49ed85a2) (w 0xc0c2854c838626 0x12ce06684b28a17 0x2e2a02bc05700dd 0x11e457c406f8a32)) (q (w 0x2be617f8bc088f3 0x317a02ec30100b9 0x191c5804b8b8c96 0x20a600a88289603) (w 0x13d25e0c3f50c5d 0x191c57f44f58c8a 0x13e275804e95ff 0x1ec2435c16110d5))) (q (q (w 0x13b42c347b189da 0x316e18b8c5a8b0f 0x29e2391c3670e45 0x13a43544a798c8a) (w 0x2dde3298b768d53 0xbb254dc64d1535 0x122c5f34c5f8cae 0x28263248a0897cf)) (q (w 0x310263ac31d18e9 0x14545d74c418012 0x30ce3298c32975f 0x6c20cdc4ed0335) (w 0x19544ca41b1800e 0x2a265318a88932b 0x2f62573c16115cd 0x19344c54bd982b2)))) (q (q (q (w 0x2cee3228b3a9317 0x1d62392c4ed0e49 0xc4c4db475982c2 0x29f63258a7c936f) (w 0x10da2bcc5130af1 0x193c535443789ca 0x28e62758a3894d7 0x2ac2255c4e50955)) (q (w 0x345244ab18c96 0x2a3609e8a8c9493 0x2a92423c511108d 0x17645114aa589de) (w 0x21ce01888729447 0x1ffa5e7c4ef179d 0x19445d947ff8c8a 0x1aae27486aa9767))) (q (q (w 0xe025a5c6511695 0x594414438189ca 0x2d4e3298b529053 0x9c25ebc4e717ad) (w 0x122c628427189d6 0x2dde2748b7698a3 0x2cfa604c64d1811 0x192c1d64b3f89ca)) (q (w 0x32360b08c8e875b 0x20b2433c65510cd 0x19244e8482d89da 0x10de32b843693a3) (w 0x2fb2647c0a11941 0x192c3684bed8c96 0x2f862778be08da3 0x2c3a5cdc6551735))))) (q (q (q (q (w 0x193416e4ad995b2 0x1a4632b869085bb 0x258a05cc10d0171 0x1ec1de4b0f85a2) (w 0x3246273832b07c6 0x2612649c185187d 0x14042924c9783ba 0x2ede0038bb69933)) (q (w 0x326e01a852b1761 0x1f5a64ec02b02ed 0x2022650c8d907c6 0x72a658c7b507c6) (w 0x32ce1038b6f03ca 0x149a541c3131505 0x19945934cb58656 0x32c12846659622))) (q (q (w 0x944004818e996f 0x146c2d44cb9851e 0xcac4984cbb8a32 0x18f42d44cbd91b2) (w 0x33061a5846a997f 0x330e0c3817d14c1 0x2a222abca830aad 0x9341484a83830e)) (q (w 0xa2c1348cb6998b 0x2ea45204cb7825e 0x196a664cc8f198f 0x17c3ba4ccb80c6) (w 0x14bc6088558999b 0x24c429b89448ab3 0x334604983ce999f 0x150a0bbc69d02ed)))) (q (q (q (w 0x151c30b47bf8f7e 0x335655a812e99a7 0x51266bc09d01b5 0x232266cc28f030a) (w 0xa2a66dc7c707ca 0xa2266ec61704d2 0x2a0e12585eb1506 0x337e49685371281)) (q (w 0x1d9a670c01515a1 0x248c0058011002a 0x215e42b853299c7 0x2ef466c8c2b145d) (w 0x3451689d299cb 0x23bc02788dc99cf 0x175c4764ce99216 0x16945884ceb91d2))) (q (q (w 0x15a2676c52f10ae 0x10fc2334cef86ee 0x33ce04980b499e3 0x52a67ac40b0b71) (w 0x145c0058011002a 0x33e60c3855899ef 0x17da67dc0150289 0x175c49d45f7887e)) (q (w 0x175c4494cfd927e 0x3406280876e99ff 0x31ae63582fd0791 0x1bb2681c5370c0d) (w 0xd845864d058c56 0x2c36233846d145a 0xda61b483670c39 0x1f2a0bbc68f02ed)))))) (q (q (q (q (q (w 0x61c14445578aae 0x16c03183cc9a0f 0x19143d484f49a13 0x255e4ab861c8f53) (w 0x82c60f806319d9 0x61c42b80a11486 0x33da676c50b1882 0x1892685c2af0562)) (q (w 0x2c3c04d0d8b62 0x343e48b80150022 0x344600a800b028d 0x54008800b1061) (w 0x1de42dd4d13919a 0x1de61218501048e 0x151268ac547149d 0xddc4774d1797ba))) (q (q (w 0x2b8413e4d199192 0x90c2808171048e 0xe542188bdc95c3 0x16ec1aa81a10a8a) (w 0x149429485690b82 0x14040e08ae103f6 0x1afc56a898713ea 0x90c13e86bb1526)) (q (w 0x70444646bb82e2 0x2b8632787a68d7f 0x242c3fb864f14b5 0x132441c4a5b800a) (w 0x20f25eec73b107a 0x346e00880150016 0x82268ec64f12f5 0x347e00380310396)))) (q (q (q (w 0x270e44689c310fd 0x1c3268dc9031a35 0x244c00880150016 0x34860b886a29227) (w 0x5c40fd86bd0d45 0x221448389050382 0x5439946bd9216 0x7f44ef83ba8e67)) (q (w 0x348e11c828a93bf 0x16b2244c4890d2d 0x191c3214d2587f2 0x7ec0238ca69a4f) (w 0xaa45cd404783fe 0x26ee22289ba9737 0xa0a653c21705dd 0x97c0a94d298482))) (q (q (w 0x28fa695c5150332 0x49a696c9e90bde 0x188446d41278816 0x3112698c8ed1a5f) (w 0x146430a4c458baa 0x1440f84d338a3a 0xddc494405b80b6 0x7c61de83bb0656)) (q (w 0x26b444681711251 0x192c3464d3583fe 0x2eae14d8baa8d1b 0x12ba69bc08f17f1) (w 0x2e2c4764d398c12 0x1ce440586df09ba 0x238426084f913da 0x1baa4f6c657113a))))) (q (q (q (q (w 0xaa462f4d3b899a 0x2d5616d8b549a7b 0x16742cc83e7192d 0x15de1f385769a7f) (w 0x350623d847f0dd5 0x178c6a1c62b0f0d 0x182c303847b04c2 0x15bc6a04d4585da)) (q (w 0x190c53485971a3a 0x89c11588348b2f 0x134426686ec8457 0x97c6a185e09a83) (w 0x2d6e23f8b5a9a8f 0x2e0a69dc4d11a75 0xd643024b838312 0x352e09b87c29a93))) (q (q (w 0x7ec0fe802302f5 0x3536013817882f7 0x34fc23d85d90c09 0xb3c1668bb89a7f) (w 0x2ee610b82ef133e 0x353e32e869b02f5 0x25e40bd843912e1 0x1974358847b0d36)) (q (w 0x2ee416786970dda 0xa9c15182ef0382 0x32742924971933e 0x15925dcc5370ede) (w 0x159264ec2bd0b22 0x2641044d5195aa 0x35565ba88569aa7 0x25e26abc4d51015)))) (q (q (q (w 0x30c64b987991862 0xbb45ad86631a82 0x35664b9872d14f2 0x30c64b98c311509) (w 0x35664b986d51ab1 0x1f2a350c17f0d41 0x349a6adc9c903ca 0x20d26aec56d1aa2)) (q (w 0x30e26afc22d0452 0x1e1c2f04c398dbe 0x358e0838a2e9ac3 0x305c0038035191d) (w 0x88c3424c17841a 0x13541f187a6991f 0x1409888dd1016 0x3596462808f0f86))) (q (q (w 0x2fb40dc820f0411 0x144b94d678da2 0x1eb462286329ad3 0xa4c50788dd098e) (w 0x1b543cc864b05da 0x236c169864b1ad2 0x35a436a4d6b8c46 0x192c6b7c2ed1adb)) (q (w 0x157c2574d7185a6 0x14346455f8c6a 0x59c0dc8207041e 0x1ae44bf86a30586) (w 0xb4c32582ed0daa 0x3592346c8e90486 0x1fa40028d670142 0x90c325868d0532)))))))) (q (q (q (q (q (q (q (w 0x1a366b5888111d2 0x144758b2d1a39 0x187c47646b991ba 0xf9c6824d658d1a) (w 0x35ae0188bb09acf 0x17926b9c4c90e61 0x1a6c32e4d758862 0x35e603882089aef)) (q (w 0x23a26bdc5831069 0x1434b4d7d8c3e 0x360614c8d6e9aff 0x360e44081310fd2) (w 0x360c6c2c65711b9 0x35b66b682f09b07 0xa646c28d87841e 0x1341dd4d898fd2))) (q (q (w 0x6e4462897507c6 0x82c10380710142 0x1a8c32e81670cb2 0x1c1407380eb043e) (w 0x268c5b88aef0d82 0x1446e87c30d2e 0x20cc46f889b0266 0x25d2073c2430532)) (q (w 0x39c47440eb8222 0x4c43f48d891aca 0xb341678d851102 0x188459540e79b06) (w 0x359447482430d92 0x1a344768881000a 0x3614073880b05a2 0x255419983cc81cf)))) (q (q (q (w 0x1a365b485aa8667 0x2b72595c8691af5 0x1e9a5b4c7390cda 0x11143ac4d658992) (w 0x334c3e5861d1af7 0x238c44e88e7147a 0x360e10b8bec947b 0x80429481c10a0d)) (q (w 0x19f407b80210052 0x8ec1208b1f0dc2 0x5c413e82810d46 0xa6409a87e88477) (w 0xb4c1d682ed0f86 0xa0632586970dbe 0x311e34b86df188d 0x149429483550a89))) (q (q (w 0x220400282809b13 0xa0647680e710ca 0xa7614e816904f9 0x1b32283c5070a49) (w 0x187c14046cd8382 0x36362c0831e9b17 0x17026c7c5ed1575 0x140c6bac5bb1aea)) (q (w 0x197433186e10f0e 0x364e14b82951b23 0x23a412186cd11c9 0x39c43288811b16) (w 0x365646e8657000a 0xa7c55684390bc5 0x198c3c3823b0906 0x1a8c15e81fb0426))))) (q (q (q (q (w 0x1b044b58b03136a 0x5c434b87ab0d62 0x8ee16682cf0cae 0x104432f81bf01d5) (w 0x16ec2e085d9017e 0x3ae37a8b611526 0x1ae443389e50acd 0x3dc32f80f9009a)) (q (w 0x140c0e089750176 0x19fc370876501d6 0x5bc0a9865d0cc6 0x1b7c36086a3053a) (w 0x2d8434b8b710eaa 0x8ec6c588e90486 0x220441988df1136 0xa0431380e710ca))) (q (q (w 0xb3c46e8657000a 0x283c4758d95059a 0x10d421c8b50809b 0x2fc2de85e51a62) (w 0x6fc15f80210cbe 0x198c0fd81ff0f0e 0xa0c14b82e702a6 0x187c47482430d46)) (q (w 0x1a5c54986b10d82 0x237c44d817116c2 0x195c00286271066 0x17ec16682cf11ba) (w 0xb9c39f8d9281d7 0x8ee12182cf04fa 0x34c214ec1111a5d 0x25d414e865f021e)))) (q (q (q (w 0x1e1c6ba85030382 0x54c32e86630dc2 0x1b0411d816f02d2 0x2d8434b8a930d62) (w 0x3ac30f88e90486 0x189c41988df1136 0xb3c46e8657000a 0x365402685fb059a)) (q (w 0xa0407388651102 0x39e10781fe809b 0x150a075c1bb03f5 0x7742cd859906b2) (w 0x131c618423b83ae 0x237432b800511b6 0x23b4475862305a6 0xa761698a7c8503))) (q (q (w 0xd164758b2d0689 0x237414e81311aad 0xa044748ceb068a 0xa7647588ed05a6) (w 0x350423f8d4912f5 0x1e6431881db0cc6 0x1ea44b98bed0f16 0x237c44d82d30cae)) (q (w 0x23ac46e80051066 0xa8c1408ceb11d2 0x23b4475829d054e 0xabc15888348503) (w 0x1a5438e8484853b 0x16b42c28c4c868b 0xfec55f44858b56 0x1a3233fc4850a87)))))) (q (q (q (q (q (w 0x28244ec868d8ad6 0xa7417682290dba 0x195c002804d0526 0xa0447682d311ba) (w 0x20d423783228d73 0x83c114822d0d4a 0x92c1454323809a 0x8240e388350e3b)) (q (w 0x336404a832317b2 0x131c44e86b907ee 0x2374026862311b6 0xb0a191c28111da) (w 0x9642bd86b98382 0xe6421a8baf02a2 0x25fc50b86350c66 0x1a9436a86d706ae))) (q (q (w 0xb4c32b82ef086e 0x1a3431a4151898e 0x1b5c36e8a1713b2 0x18cc558879a84b3) (w 0xc7c397842b142e 0xf4c1fd83fd09f2 0x8e457643fd8cae 0x18d414581c10f46)) (q (w 0xa4c2d5856b11ca 0x1f0c12c82ed07fa 0x83c10a82130422 0x131c191886502a2) (w 0x237c44d862311b6 0x1444e883311c2 0x23b416988dd0cae 0x1342d882810bf6)))) (q (q (q (w 0x145f642598b1a 0xb0c06086b48647 0x2bfc47240c1858e 0x20d21fec6d7142e) (w 0x27740be8209038e 0x2a0c1fb828f19b2 0x2e2c149820f0446 0x195c44e83fd05da)) (q (w 0x131c12c88e705a6 0x134140862311b6 0x21921fec8ed11ba 0x23b400283fd1b06) (w 0x258a12cc25911ce 0x195c1fec005041e 0x15ee47682d311ba 0x1a3632b8b8d188d))) (q (q (w 0x36241aa8d3b0e9d 0x1a9628089890a4a 0x195c002829317a1 0x1ad647682d311ba) (w 0xbb4346819f0d49 0x1eac36a87991606 0x28f40b38bed12e6 0x23942bd86b5051e)) (q (w 0x1446f889b0b1a 0x23b416988dd0cae 0x23a402682810bf6 0x144b1428184b2) (w 0xb4c46e86570af7 0x14d44e5468d91da 0x238c2808d5c8d4b 0x82c10481870372))))) (q (q (q (q (w 0x83c11187c3011e 0xa0447388e50d1a 0x23b4002804d10ca 0x1b3212cc25911d2) (w 0xb4c32b86b51a46 0x23b400288dd009a 0x25ea12cc25911ca 0x2cb4140cb4b07a6)) (q (w 0x1e2c36a88eb0fd2 0x1446e865712e6 0x1ad628085c08d1b 0x20d2397cb6f1845) (w 0x1a341568ced10d6 0x1cfe02688690c3e 0xbc44bd820f0b6d 0x16ec29a85ff0bfa))) (q (q (w 0x59c47185010a4a 0xa2c1478ca90472 0x1eac36a8a931606 0x187c474897316c2) (w 0x237432b800511ca 0x96439f88eb009a 0x132469745b791ce 0xbb436e89d909f2)) (q (w 0xf4c573880b05a2 0x16a42d58c1b0c1e 0xabc14e8d5f1656 0x13432b889d0526) (w 0x1304165863e8e7f 0x11bc4bc89630f37 0x31842f785a10c32 0x239c32b820f1abe)))) (q (q (q (w 0x35ec41a4881809a 0x14d4630861d0c2e 0x14043d58b030a4a 0x187c0b3817d11d2) (w 0x2204654828f11c6 0x239c2db873f11ca 0x195c002804d113a 0xbc22dbc25911ba)) (q (w 0x195c36a878b1a8a 0x22064b989b08e7f 0x15644eec61f0a15 0x28260268869030e) (w 0x8741668d771771 0xbc417685010442 0x1eac36a873f1606 0x237c471853712e6))) (q (q (w 0x195c02682751066 0x2394504873f91d6 0x189c46e80050526 0x21942db858d04b2) (w 0xfac69f8d7c9413 0x83c507c9631362 0x1da441988df1136 0x28f632b89730f16)) (q (w 0x140404986990181 0x1a741f08bb9118a 0x54c34787c30b2e 0x226c10e822305ce) (w 0x219413a883311be 0xa8c1538537009a 0x1eac58186970cda 0x283c46e8657000a))))))) (q (q (q (q (q (q (w 0xa8c3b4878b147a 0x1cfc29b8973054e 0x20cc46f889b11c6 0x189c46e8657000a) (w 0x32a4026459791d6 0x96450488e50b2e 0x197a2cbc8650b6e 0xdf429285230056)) (q (w 0xaf42b285690b22 0x54c3c38d75048a 0xbb45c782210c56 0x1d545498b0305e2) (w 0x25cc5b087ab0daa 0x188447488db0a02 0x237c44d88e30c3e 0x17ec31386571066))) (q (q (w 0xacc3f4829311ca 0x1a66026829d039e 0x142c53486a50b39 0x1f0c30f86db07de) (w 0x195c107822b05e2 0xfbc4f6422b809a 0x18fc04987c30446 0x30445ba860f10ae)) (q (w 0x78430f850b1396 0x8ac10582071966 0xabc14e8699030e 0x1862115c04d0526) (w 0x31842f7855506d6 0x25e41f38c628d33 0x8fc237866312f6 0x73c2dd8c650c3a)))) (q (q (q (w 0x175429a85390a76 0x5f45448525106a 0x237c44d828f02ce 0x23a4026858d1066) (w 0x1eac5818b611526 0x56c34c46a591c6 0x187c47485010d4a 0x2374002804d11c6)) (q (w 0x23941158ca90b1a 0x13443285b70b2e 0x96446e8657000a 0x165e0d98b7c8457) (w 0x181c30584350bc5 0x178e601857e8b6f 0xbc416782cd054e 0x1a964b986d512c6))) (q (q (w 0x231421583250dcd 0xfec18f87610a46 0x1f0c2bf853507f2 0x8442d485ab1836) (w 0xe54352820f042a 0x140412385690ad6 0x226c2c6861f11d2 0x227441988e111be)) (q (w 0x238c0e088eb0c4e 0x1eac5818b610eaa 0xfee46e8657000a 0x26c41f383eb12e1) (w 0xfec47382170d4b 0x226c4b986d50f16 0x13413a883311be 0x23ac46e8657000a))))) (q (q (q (q (w 0xe542bf43fb91ca 0x1d5412385690db7 0xbc41538d4e8e7f 0x1b5435882cf059a) (w 0x237c4b9869712c6 0x1402682751066 0x70447588dd0cae 0x30e40db47e98a3e)) (q (w 0x13fc123803d0eba 0x14c42b583790692 0x16a42d68d250a5e 0x1a3201ec54b0306) (w 0x1fa410a87c3026a 0x258a0dbc3fb11ca 0x1e2c3524349842e 0x85c32b89730daa))) (q (q (w 0x23ac47281b711ce 0x9d441988df1136 0x96446e8005009a 0x5ac2f141b78456) (w 0x91c2b481fb072a 0x2d84321875513ea 0xb3430f88e90a02 0x20cc46f8963059e)) (q (w 0xde60e0858d0c4e 0xe541fdc7650afd 0x8fc12385690cc6 0x14045b086cd0eaa) (w 0x20cc46f861f11d2 0x84c0e0858d0c4e 0x2d82346c3790422 0x1d9447485010e7e)))) (q (q (q (w 0x1a3416686630c3e 0x7041bc82130422 0x20cc46f88e311ca 0xde62c686270cae) (w 0x1f0c2c1803d1069 0x258c10782151392 0x2394026854718c2 0x2e046c78ae6807b)) (q (w 0x20d42c18ba11832 0x187c2858b7f0a5a 0x318401e82d11016 0x227447083790a8e) (w 0x13446e8657000a 0x85c32b8680807b 0x1a063c38d7486f3 0x1245468663048a))) (q (q (w 0x15a44d681fb0332 0x1d5454989f505e2 0x25cc5b086430daa 0x237c44d88e90a02) (w 0xb3430f81c11066 0x189c4718963059e 0x239447382170bf6 0x85c32b89628093)) (q (w 0x1c41e688c48d1b 0x190435483ab074a 0x11bc31f856b0b12 0x14d42a6861909ba) (w 0x2dfc41a8c610bde 0xb44405861f0a16 0x2274470829d0d1a 0xde402488e50382)))))) (q (q (q (q (q (w 0x195c026803d11ce 0x352a14ec00511ba 0x11bc1b084971352 0xa4c30b861d0bda) (w 0x25bc4ec86d505e2 0x14b40b381fb0d5e 0x237432b80050a5e 0xde601e88e7042e)) (q (w 0xfbc46283310f85 0x1da42ce83d307c2 0x59c29581fb12de 0x1534573860f051e) (w 0x195c44e83790a6a 0x239c10b804d11ba 0x195c3564379807a 0x1dcc62b828e8b13))) (q (q (w 0x59c29785350b32 0xde42b5858903f6 0xb44405861f0a16 0x704024829d0d1a) (w 0xf4473821711ca 0x14026822b036e 0xf612c88dd0cae 0x14045b087550ad1)) (q (w 0x6de04782088093 0xddc56f422b8372 0xa760be828e84b3 0xde60e085090a5d) (w 0x200a284c07b03f9 0x85456345898536 0x1a36114893a8c83 0x13e423a83e311ad)))) (q (q (q (w 0x154c44746a589ee 0xbe423046a98936 0x82c00e473f85ea 0x83c038816703f2) (w 0x1dce04f8a8083f3 0xa5c3e1c21f05e1 0x7b40f389c88fd3 0x13dc23a87d49067)) (q (w 0x32c42e146a58d4a 0x32842e14865903a 0x1a9443284d5128a 0x222c2a3888e8b87) (w 0x23861b6803e91bb 0x21bc3e083e10fa1 0x25c61f187cc90df 0x131c4f6c3e3118d))) (q (q (w 0x2f1a504c4f709f6 0x8cc2d64a0f898e 0x1f8251ec3f90aa6 0x1f1212ecaa904ba) (w 0x446884a7d87c6 0xad430c4a8182ca 0x1db42ce4a838bde 0x282e0b88a0a8edb)) (q (w 0x9c2556c1a5149d 0xfbc4474ab18642 0x247c3994abf8f76 0x1a9426488648e67) (w 0x1f5414d87ba8d4b 0xbbc176821510cb 0x2bb60a2828895bf 0x2cae3eb84c70f89))))) (q (q (q (q (w 0x1d7a5a8c3a907fd 0x133c3764b7d8cb2 0x20b445844d389a6 0xa3a416c2f9113e) (w 0xd442094b8d8306 0x145428886049773 0xa9c1678152978f 0x29d44b186eb0546)) (q (w 0xa4c1474bd187da 0x7fc17881671807 0x30c62a3861c9847 0x30e618182fd0a59) (w 0x12ba623c50b0a5d 0x2d843d387210722 0x213c4cf4c4d898a 0x318e5aa8d4098af))) (q (q (w 0x2612576c14915d9 0x2abc49b4ceb898a 0x33b6003834a955f 0x2eba688c2ad0e39) (w 0x85c5d54d2386b2 0x19541a44d2f8ca2 0x34c612186c88693 0x2504264840b0e85)) (q (w 0x12b269fc8eb103a 0x32d22f8c4af0be2 0xcac2944d4582e2 0x23442b688d29a93) (w 0x16262c4881c9a97 0x338e24d829b19c5 0x2bea6abc2950cc5 0xf6c4bd4d5f826a)))) (q (q (q (w 0x102c2e04d7b88e6 0x195c5874d7d8486 0x20dc44f8984961f 0x22d44c24d8b91e2) (w 0x1f2a6c9c84d1232 0x23da0f6c5a903da 0x197a6cac939098e 0x1b2a6cbc10f0222)) (q (w 0x2a02633c32118ce 0x5c464c4d9983be 0x367623a89769b37 0x24a44998d03126d) (w 0x367e0e089369a07 0x251440e8b9f11f9 0x7044994b9f926e 0x205428082469b43))) (q (q (w 0x369623a89789b47 0x54008800b1071 0x36a6195892a9b4f 0x36ae3f3848311ad) (w 0x1eca6d3c8f31b4d 0x36ac1f187d50906 0x1cd26d6c4f709f2 0x120c4a24daf855e)) (q (w 0x135440e4db18ff6 0x202426a88d89b67 0x13dc2638ca09b6b 0x135440c4db789f6) (w 0x131c6d84db9927e 0x11dc4764dbb9b5a 0x36cc4a24dbd8ff6 0x36de6dd8db69b67))))))))) (q (q (q (q (q (q (q (q (w 0x13e46d583e112c9 0x11dc3f84dbb89ee 0x231c03d87c49b7f 0x25ac21c84949b83) (w 0x14dc4c583eb072e 0x125668e89790f56 0xa3c23680351945 0x23fc4ae8a089b87)) (q (w 0x28266d68db71656 0x12722c7c58f08d5 0x47425f4db78632 0x23541f187d29b8b) (w 0xf061e084be9b8f 0x372649f8b3b1275 0x163e1a086f10b1d 0x163a6e5c1c11271))) (q (q (w 0xd4657458f8a3e 0x24f26e6c84b187e 0x2c67d4dc99b92 0x275a67dc01102ca) (w 0x132440449d792e6 0xd8424e4dcf918e 0x275a1b0c46708da 0xbfc4c94dd18a6e)) (q (w 0x9426e9c341160e 0x33c42fa4dd584d2 0xd40c74cf195a6 0x1db629b876c9baf) (w 0x13f265cccb90515 0x376649d893319fa 0x2c02538c56d14e1 0x18843f54ddb87de)))) (q (q (q (w 0x377e22081049bbb 0x378665084d51961 0x239a6f1c97912f6 0x23e26f2c7f508ee) (w 0xf3c4374de795fe 0x2d1c4724de987a6 0x1f6423b880a968f 0x37b60c5828e9bd7)) (q (w 0x173c1484def95da 0x1f5403d88d69be3 0x37d604b812e9be7 0x34aa33ac61f0ce9) (w 0x4c6734d2b827a 0x13be277866a99cf 0x323a335c4ed1355 0x13946b949ab8caa))) (q (q (w 0x26de18789b6991f 0x267a66ec2af19b9 0x191c2bb499f8caa 0x13a62748b5a8aef) (w 0x298254ac64d1529 0x14443df4a619976 0x178e28985e28f7f 0x1e3252cccbb14b1)) (q (w 0x13ac0f8478d8c9e 0x5360a6823a83e3 0x121211dc1411515 0x58433f448582c2) (w 0x19fe3248a0e89d7 0x339a273c4e70b85 0x193c27445c3802e 0x283e2768ab889d3))))) (q (q (q (q (w 0x2eaa320c6510c81 0x191c4294a8b8ca2 0x13ae11884ea90a7 0x17c2272c4e50cfd) (w 0xf8c1dd44ed89da 0x19fe1f184ee8be3 0x24aa548c3151521 0x226a55cc93d1bb2)) (q (w 0x2d6e17a88b904e2 0x1e865fa80330f41 0x2f32540c1e51501 0x368c40b4bab821a) (w 0x160c2d54bcd9036 0x339e0b3828697eb 0x241a6b9c10d102d 0x43440f4da38ada))) (q (q (w 0x275c59d8cce9bb3 0x243c53687a89677 0x226a6fbc90d1216 0x51442b4df98e7e) (w 0x5940058011002a 0x205408688f49bf7 0x275c59d8cde9bfb 0x155e2ab8a609677)) (q (w 0x23e259dcb3b1b91 0x23b26e4c7ad0c46 0x24c26ffc90f08ea 0x6ac3974e01892a) (w 0x155e3e585570357 0x380e292802b05bd 0x381629d85391309 0x203a703c3ef1655)))) (q (q (q (w 0x2b04104487990f2 0x38262378bea9583 0x25d2705c4251699 0x11d44844e0d8382) (w 0x23f2707c93d11ce 0x59c5294e118992 0x2c42944e138642 0x11ac20183210b82)) (q (w 0x59c64c40b188ce 0x385e28080b09c2b 0x1f7270cc17d16dd 0x2e444b14e1b8552) (w 0x25e46a08d3b16aa 0x212445885789c3b 0x24b46828a948af3 0x29c42bb88511172))) (q (q (w 0x11ec28a85fd0bae 0x15b43ff4a7188fe 0x238c47285370fff 0x337c3ff89349c3f) (w 0x18ac6a08c088fff 0xa2c14982f11a06 0x50c17d850f0472 0x100c3ff85b90b7a)) (q (w 0x29e45388e1f08ce 0x1b5423f847508de 0x25cc3cc878b0ed2 0x18c23ffcb611526) (w 0xb4c5f685d70b26 0x258a538c931125a 0x1bb40a9862b059e 0x25444c584390dd6)))))) (q (q (q (q (q (w 0x2f1c5388537129e 0xa9c15183e707d6 0x25e43c587991606 0x25cc3d58b3b1a3a) (w 0x211c0ed896294e3 0x134426686050c62 0x1ea43c587990546 0x22d442689731676)) (q (w 0xb4c49d8cfd1256 0x30d2538ca71127e 0x33c61f4b3b8c02 0x1ffc4984c098522) (w 0xc843d58b0314a6 0x119c604816708d6 0x29c423a803d08de 0x24ec4c489328fff))) (q (q (w 0x30240b387ff1256 0xf4233846b0642 0x1ffe538846f08ea 0x87453c86231b15) (w 0x134426683eb0442 0x34743d68bed0daa 0x3802538c97312f2 0x16c453888c1124a)) (q (w 0x372449f4a718ffe 0x3122538c7ff14e2 0x59c376828f0c56 0x148c52985770a1e) (w 0x29e429b894f12a2 0xb4c2638afe8aef 0x2c0c2bb88f51252 0x1eac36a87690f32)))) (q (q (q (w 0xc8423f847b12e6 0x11d401e846f08d6 0x294c0b38df08aef 0x15dc49887ab1606) (w 0x119c210846b0642 0x29c42378475007a 0x156c29145778ffe 0x1e6458185fd0c6a)) (q (w 0x2d044b987ab09ca 0x23e416984c71266 0xc842bb893f1256 0x119c23584030842) (w 0x29c42378475007a 0x2ef4568455b8ffe 0x1ffe04781388aef 0x325a042c085025d))) (q (q (w 0x254415382a30a26 0x267c54d83e7129e 0x1b543b489b11606 0x85c4b987ab0692) (w 0x4dc3e64a718a6e 0x12542ec898a9683 0x253c538851308f6 0x1da458183eb1536)) (q (w 0x85c4b987ab0eda 0x29c600e86270a6e 0x85c09989811101 0x220452583489103) (w 0x220600e855b14e2 0x11d4538c4670079 0x47c52a4a9b88de 0x1f4457e8bd09893))))) (q (q (q (q (w 0xe5c4d084c30266 0x22d44268d1d12f2 0x23e44b986d51232 0x4c4587881897a3) (w 0x2f4264bc9651abe 0x156c00e8c970c42 0x4d43fa48819102 0x47c08a89a097a3)) (q (w 0x337e5158880992f 0x33f63948dcf12f1 0x83c5298b0f1029 0xc84106820902ce) (w 0x2641e683cf00c6 0xf4c3d58b0319fa 0x77454a4cfd9a3a 0x1bb4315866312c6))) (q (q (w 0x262c15382a30872 0x14dc4a789511ba2 0x2f1c3d58b030ed2 0x16da4c5c9730f16) (w 0xbc41308d039a86 0x16c4149860705da 0x59c2878c3f051e 0x14dc4a88a530ede)) (q (w 0x2d061118b409a87 0x1b543c58b031a85 0x13e26a1c9730f56 0x4d426489810172) (w 0x24444b0881511ea 0x11ac1908d43108a 0x33f42378475007a 0x2e600781170242)))) (q (q (q (w 0x25e41f383eb1315 0x189c05c49819a3a 0x2e666f88810ab6 0x2a6c2358e131811) (w 0x11d401e8b3318da 0x1eac581898108de 0x1ca451788ce8ab7 0xbc45a088149317)) (q (w 0x1b543938293191e 0x25cc4d1828b11ea 0x2a6c20180cf0846 0x262c23a8961007a) (w 0x2e4440855b0e1a 0x260423a8b328ab7 0xa4c07649818e1a 0x32c0668a9b0516))) (q (q (w 0x2e62ad80b91302 0x1c142378ba51c1d 0x234c43789a31a3a 0x22040978a2f011e) (w 0x294094455b8172 0x25cc5878d650d12 0x1fd409a87d105a2 0x23e44d082d114d6)) (q (w 0x41c08b81211032 0x4a63368ac0814b 0x33464b8a9b12f1 0x2e42ad80a50e6e) (w 0x275c1678846814b 0x1b541548d3d171e 0x360c4a240b992e6 0x14ec29c8cea8ab7))))))) (q (q (q (q (q (q (w 0x26a42ce87a70866 0x25cc3b4872d07de 0x260609987d49103 0x22f442a88fd1102) (w 0xd2416682cf1242 0x24f410b8b0f103a 0x24bc2ad862110ee 0x156e052893d10ee)) (q (w 0xfac21682551a09 0xbb44bc8c4d0d92 0x2c3c0868d65191e 0x25cc36a82d10992) (w 0x4ba216c9a30e4e 0x3812440c55b0132 0x2ddc2ce84c50986 0xb3444088d707c2))) (q (q (w 0x22f442a8963059e 0x25cc3b4872d1242 0x29447e893d125e 0x262e111898092c7) (w 0x23f4216881d12c6 0x24f449088bd10aa 0x11bc0584963814a 0x2b063108db294d7)) (q (w 0x16741ce853909ad 0x25125a0cbed0b36 0x262c5a04c978c42 0x2ddc2198ac1024a) (w 0x220446b83e10e52 0x1cb43b48963093e 0x24bc49088bd12e6 0x156a440c0a5127a)))) (q (q (q (w 0x842304963945e 0x2ddc23884a106e2 0x35ec19584ef173a 0x258c46b83e10e52) (w 0x2dc490885511fa 0x1cb447588810ece 0x268c38c870512e6 0x262e052893d125e)) (q (w 0xf842778071180d 0x1c144c5896311ae 0x24f449788eb1346 0x220605288810ece) (w 0x1c9c4bc8e090959 0x40415d49639346 0xa44068817d04da 0x93421283f718da))) (q (q (w 0x1ca42378ba48203 0x1c1451788d707c2 0x24f42ad88811346 0x45c40e4291814a) (w 0x22f442a88fd085a 0x24f414881211242 0x45440e455b814a 0x248445e8855085a)) (q (w 0x187c4dd488191fa 0x220449e498b8ba6 0x294148855b0ece 0x2942ad8767023e) (w 0x25c4d340a58522 0x1c641e9880904e2 0x11d44d18d1d0336 0x132440a880b1036))))) (q (q (q (q (w 0x156e19588d48523 0x3302405c84f14e9 0xc5621483150876 0x22060a081430b81) (w 0x274a043c08717f1 0x1ad24d3cbdd1b4a 0x75c17646b58816 0x250c4608a2305e2)) (q (w 0x275c4bb86d5098a 0x26ee4b989790f5a 0x213c178820f14b1 0x117c2ad892c909f) (w 0x4c43fb455b809e 0x774252879c94b3 0x140412385690bc6 0x216449882a3054e))) (q (q (w 0x372c4a189bb1b2a 0x13143d68b610eaa 0x3c65749bb92f2 0xc5618a8ca29583) (w 0x2b023e1c2a70f85 0xab40084ac19456 0x82401f8229020a 0x8544d64b41810e)) (q (w 0x2f7609887fa973b 0x21644608a6d0172 0x131426184751983 0x11d44bc87ad0c3e) (w 0x187c4984cdf807a 0x337e3d68cdf19d7 0x187c26284c31981 0x2c12660c7ad12f2)))) (q (q (q (w 0x173e5608a9b0b9e 0x33063d68cc119d5 0xc7a2e7cac10b9e 0x28ac2e749b99372) (w 0x2b061168e188b9f 0x288433e8b4b01e9 0x13c138802906a2 0x2d6c1e98bc719d7)) (q (w 0x206c5a58a5899fb 0x32bc05b8cfd1a0b 0x1c643c586d504ea 0x131426484c31346) (w 0x1cb427d83d309ee 0x350e052803d12e6 0x357e3f98b9d0f65 0x297c09888131371))) (q (q (w 0x160c31e8b9694bf 0x4e418e83191632 0x4bc0488a5f06c2 0x328c0638723145a) (w 0x29544258b0508ce 0x16344dd85cf1a86 0x13dc26484c1014a 0x25cc39684fb07a6)) (q (w 0x373454d4361803a 0x11bc23a803d08d6 0x26ee66f836186c2 0x934425898b18d9) (w 0x26ec52fca5507ee 0x26ee1b087890b9e 0x26ec23a8a5f0079 0xd861b087890b9e)))))) (q (q (q (q (q (w 0x269c5a581310fb9 0xf4c4b9878b0daa 0x2c623eec47512f6 0xf24189831b074a) (w 0x9d467549a793fe 0x341405b8bc707a6 0x13141e98b5b0fba 0x1e2c38c84c30992)) (q (w 0x268c4bc897b0daa 0xf423a80a512e6 0xa9c30547dd8b9e 0x26ee2ed8a230cc6) (w 0xa4c4ce89f905e1 0x33c604828b02fa 0x1b541e98a2f1946 0x29452a897312f6))) (q (q (w 0x26762e783610fba 0x26e618c83f11371 0xa2c3c78293109d 0x11ac20c80cf1812) (w 0x29544ce846f1536 0x1f7605285cf0fba 0x40452a484f9982 0xf423a884e8203)) (q (w 0x173c1b087dd0202 0x9a4132863e86c3 0xcac46345cf84a2 0x14d419e85230792) (w 0xdbc2b588f50b4e 0x70428080490aca 0x23dc581875507a6 0x23d43d58b6112f6)))) (q (q (q (w 0x211a3eec47511f6 0x29e4302863103b6 0x13342eb82d317da 0x25cc3cc878b0daa) (w 0x213e4bd8979072e 0x14941f686eb1a55 0x21c42387c513ae 0x101c2b281b9037a)) (q (w 0x173c2e085bb0ad6 0x20dc478889f0472 0x1eac53b8b0308ea 0x23ec2808b610eaa) (w 0xcac4d388c6933b 0xa1c0b389890642 0x1fac12982ad133a 0x21ac5a58da711ee))) (q (q (w 0xe5c1e9884f11fe 0x25ec36a878b0982 0x20dc44f897312f2 0x2b0423a88fb11ea) (w 0xf43ee801d1072 0x5f41034287814a 0xab4145499d845a 0x267400a89f98492)) (q (w 0x21ac5a581cb0fd6 0x1b543c583d311fe 0x227c4b9897b109e 0x23ec47a88f3106e) (w 0xa1c007803d08ea 0x29401e87dd003a 0x1c8c58c4a2386c2 0xf4c42580b11946))))) (q (q (q (q (w 0x1eac53b8b0312f6 0x15ac6578a6b014a 0x23dc0e085010aca 0x2d845818a770eaa) (w 0x23d4479801d0f56 0xa9c6c54a6b91f6 0x76c23d847f09a2 0x29e43d482ed0c62)) (q (w 0x175c1698bed109e 0x1e6436a8837113e 0x26e4246484f92e6 0x2d6e18a80b10ae6) (w 0x2d6c3f5895d0501 0x213c47f88f70a02 0x1b543c58b0314ee 0x228405289730f56))) (q (q (w 0xa0647d88f511e6 0x2fec54780b90fd5 0xa2c4bc8293055a 0x369c058824908de) (w 0x72c47b899d0a02 0x29dc3aa88ff10d6 0x2d84427878b1606 0x20dc44f89730f56)) (q (w 0x29ac140800f11ea 0xd8405288fb1446 0x387437a8bb88163 0x133453c82131722) (w 0x11d44bd897917da 0x268c38c89730daa 0xa0630f88fe8173 0x20dc478889f0172)))) (q (q (q (w 0xd4429340b98b62 0x20dc44f88471b16 0x86c09b87c4909f 0x83c5b78167109e) (w 0x26741fb8838933b 0x34f414982a70fd6 0x13442668a7905da 0x2fb436a8b0314da)) (q (w 0x25cc3d5897912f6 0x7430f88ff05a6 0x23d401e84750172 0x3040fa884e8173) (w 0x133417682110426 0x23c41698bed14f2 0x1eac58189730daa 0x25ec1cb86970cda))) (q (q (w 0x16c413a828112f2 0x34ec319484f91ea 0x29e41768b910c02 0x1e6436a82d317da) (w 0x213c140847f12e6 0x20dc478889f003a 0xa0451581008503 0x2c61b080b10172)) (q (w 0x1ddc45c88511ab1 0x214470e41018bae 0x30b431843619172 0x175c5af47778c0a) (w 0x250c70b8938909f 0x2ba449c499d9262 0x288e49889431b96 0x12fc535c84b195d)))))))) (q (q (q (q (q (q (q (w 0xd82574c9790982 0x19c415385d7069e 0x14d428c89d70c0a 0xdbc5118a790de6) (w 0x25ec5e383d315d2 0x25cc3c586d5014a 0x740588b610eaa 0xf45138cae86c3)) (q (w 0x2c41b0846f08ea 0x1e3c1e4810086c3 0x16b43bb81cf1966 0x83c15385570b56) (w 0x1b541698bed05da 0x2f1c4bd83d30f32 0x198a080c9730f16 0x24d46a08567037a))) (q (q (w 0x175c1a788b910a2 0x181433882a70c52 0x1bcc29a851913ae 0x29e45e3810106de) (w 0x1b543c5875507a6 0x25cc5b0897912f6 0xf3420a8aba8203 0xa2a20ac3010cb6)) (q (w 0x4041b04629819e 0x108c01e4101814a 0x26419089ef08b6 0x100c49384150792) (w 0x155c0e789ba882b 0x32841ed822f0dda 0x319421c841511b2 0x216449284bf0806)))) (q (q (q (w 0x24c449c85011182 0x268c38c89730f16 0x10561cb83d30982 0x75430289bb07f5) (w 0x1bcc2b185690a6a 0xf4c1cb841506de 0x25ec280878b0eaa 0x24e44b98b6112f2)) (q (w 0x24c442c88c11286 0xd842c68101124a 0x2982080c0a50162 0x2fb4318820f0ad6) (w 0x1b545608b3b05a6 0x289c52a89730f32 0x40423a803d08de 0xd8605280b106c2))) (q (q (w 0xd845818a771339 0x11bc23a803d0f56 0xb4416341018202 0x2c4310810086c3) (w 0xf22058c0b10c46 0x2d8c40b41019576 0x291c3ce81c11b96 0x378c1e98b0887f7)) (q (w 0x74043841592f6 0x41c02f811d07f6 0x27bc5b1873a87f7 0xfee1fd811f0232) (w 0xf42abc1211891 0x29431283fb08ea 0xa4414343fb8162 0xc52143c0b10246))))) (q (q (q (q (w 0x25ec1e982871612 0xa1e058812312f2 0xf4c22d8321134d 0x25ec20588310e32) (w 0x1c34599819b1346 0xa1c08b88390e56 0x4e2143c0a50162 0x21c18e84411682)) (q (w 0x45c214817d12aa 0x32bc030805900be 0x2ccc54d8c3f062a 0xa1c23a803d08de) (w 0x72143c0a50162 0x15ac0508b0f179a 0x16b42d38ba9041e 0xa464d3833d1482))) (q (q (w 0x13242618cfd1035 0xc761cb803d0fba 0x1a94220c9ed0f89 0x7443581cb1a6e) (w 0x1d541e98291063a 0x1b54396878b0e32 0x268c5b0897912f6 0x4e2148c03d12e6)) (q (w 0x28408181cb17f2 0x328c582846710d6 0x334065800f0516 0x9d408a8291022a) (w 0x2dc00783fb014a 0x2c414380cd1536 0xa464b48738850f 0xc7603080590cb5)))) (q (q (q (w 0xa1e1fd8621050d 0xfee4f78117140d 0xfea312ce0d102d 0x2e44bc87ad0c3e) (w 0x367205cc03d08ea 0x3342e985d5131a 0xf43c480b90196 0x189205cc2870162)) (q (w 0x297c58281170472 0x132400e8789020e 0x2e4058810712c6 0x1052140c2870502) (w 0x34446d843fb822e 0x83c1fd8bed10b6 0x2b0404382090f2a 0x2c452a805900be))) (q (q (w 0xa0430f80b9145a 0xa2a02cc0a5050e 0x33463680879316 0x2c405c80590196) (w 0xa1c3118789050e 0x2c62808cee80b3 0x16c40a8861f1289 0x16343ea821519aa)) (q (w 0x23f449088bd014a 0x1d9c042805910ee 0x1643b38a2b00b2 0x5461498ce68173) (w 0x21dc10a8aaf03f9 0x4344b18d3e8503 0x1f54099881d0992 0x23f434b86b10502)))))) (q (q (q (q (q (w 0x177402c812f00e2 0xd4c1b842878172 0x130c2f88bc9077a 0x268c3d3897b0e0a) (w 0x24bc05b892110aa 0x235c3ea83e300b2 0x1c41438a2f011e 0x16447e80b9025e)) (q (w 0x1f541d68c968173 0x25cc36a808510ee 0x28ac02c87670172 0x25e2143c0590ece) (w 0x23ac5968d7b09a6 0x2a9a1fdc921117a 0x84c33183fb0846 0x235c5878b8f0422))) (q (q (w 0x4d4048881d0ff2 0x1ac414087d50266 0x21544b986970daa 0x4bc03880b91242) (w 0xa0602c8877050e 0x11bc2778a270079 0x2e44d1897b0e0a 0x1f541f1892f00e2)) (q (w 0x28bc46b812f011e 0x2e602c82870502 0xbb4140cbbf0589 0x324a143c6dd0d9e) (w 0x12ec09743fb8012 0x2451a44159616 0x189600487a08bbb 0x17442988ae30519)))) (q (q (q (w 0x291c35c428d9956 0x17460908df48a63 0x4aa2bbc0a10aed 0xbfc1e4469781c6) (w 0xbf423246a585fa 0x18e430a46cf8602 0x19c428c86f28eef 0x146428d85a68ce3)) (q (w 0x165e2cb8b8c8f1f 0xe8e33d83a3014d 0x34d22bcc56d0af1 0xe323cac3cd00e2) (w 0x151c62a47a1800e 0x14bc0d28bd88fbb 0x18fa43bcd150a8e 0xe341e848eb96d6))) (q (q (w 0x246c45b831e924f 0x25a64ca87ba92c7 0x23fa4b9c09d025d 0x262e49c88d9141e) (w 0x23da4cacdd911fd 0x32cc2d5499d9bce 0xce019846a934f 0x26ee32286471279)) (q (w 0x4bc23580330695 0x268e00289a293db 0xb6469c4a2393b2 0x7041bb8005021a) (w 0x29062f58b84946b 0x140b886ad0401 0x18641498c348d5b 0xea61d4884094bf))))) (q (q (q (q (w 0x297a420c55316d9 0xa2a52fc6330baa 0x34cc5914aa78566 0x1e9e00287a695c7) (w 0x302574cda31211 0xf8447c4b238532 0x144bc4b3b918e 0x48c676846a92f3)) (q (w 0x323c40449ed93da 0xb445424b41918e 0x138618984e0950b 0xbc25adc21705d5) (w 0x1427b4b5f84ba 0xcde372833689ef 0xd1e1a381890a65 0x2212574cae9121d))) (q (q (w 0x267a5c6c8950f5a 0x1462b4b978daa 0x1d0e00287429753 0x116a3ffc7ff025d) (w 0x1427d445b800a 0x26a600289a889f7 0x12b2257c005095d 0x1425444ad800a)) (q (w 0x13e600284f88953 0x118222fc00508bd 0x1422e4461800a 0x12c600284b088bb) (w 0xeea4d8c0051361 0x141de43bb800a 0xede00283b6877b 0x28921dfc005077d)))) (q (q (q (w 0x145b84a25800a 0x25de002897696e3 0x2d823d5c0050f55 0x143214b61800a) (w 0xe0e00283828c87 0x104a4bac00512e9 0x145e44413800a 0xd76002835c9773)) (q (w 0x2e92348c0050d21 0x144e84ba5800a 0x199e002866693a3 0xcd200ec0050039) (w 0x144bd4335800a 0x1b4600286d092f7 0x2b6a398c0050e61 0x144c44adb800a))) (q (q (w 0x2f260028c649313 0x2bba3c6c0050f19 0x144e14aef800a 0x277e00289de9387) (w 0x1ea25b3c00516cd 0x1436447a9800a 0x2f360028d388d93 0x3472545c0051515)) (q (w 0x145704bed800a 0x30b60028d2695c3 0x157a624c0051ab9 0x14366455f800a) (w 0x214e00288528d9b 0x359262bc0051b05 0x140244c65800a 0x122600284888093))))))) (q (q (q (q (q (w 0x7e2505c0051415 0x1462641f9800a 0x1e76002879c989b 0x36b239fc0050e7d) (w 0x146dd4c93800a 0x2c3e0028b0e992f 0xd22660c0051a5d 0x146984349800a)) (q (w 0x1256002849499ab 0x37da66fc0051ba1 0x142f84ce7800a 0x309e0028c268be3) (w 0x275a504c0051411 0x145b149d7800a 0x33ae0028df896c7 0x213a07fc00501fd))) (q (q (w 0x1402c484f800a 0x202e002880a80b3 0x2922adc0050ab5 0x1439440a5800a) (w 0x3b600280ec8e53 0x10b23b6c0050ed9 0x1405c442d800a 0x151c2c18956800b)) (q (w 0x101205cc9c919a6 0xefc1ec807500f2 0x1d619583770f62 0x7203cc64b1285) (w 0x1c403d83d98412 0x1f7c17e87dc880b 0x255e01a828e8fbb 0x72676c1c11331)))) (q (q (q (w 0x82c00e4cfd8142 0xd3400380d49a0b 0x4345e640d58d6e 0x2f3601881908d6f) (w 0x34761038d6b0411 0x7c61bb81f111c9 0x349e47a84ef11b5 0x23d446d8d451105)) (q (w 0x11f424086ec91b7 0x34be13782b69a57 0x277a698c1330fa5 0x13ea4efc3770382) (w 0x2c445f849db93b6 0x2c46233805d087a 0x1da427c839d0b35 0x31da5f8c3e70e5a))) (q (q (w 0x31de30e86190aa2 0x34e61ea84c509f1 0x4aa54eca9d0aa9 0x6b414e4d3f83de) (w 0x35164ec84fa9a87 0x1b8e21780c30dc5 0x31ca6acc19903f5 0x17b45c24c738b06)) (q (w 0x2e840f583649abb 0x244258ca283d7 0x276e4ed8a749acb 0x35ae0e08b8b1291) (w 0x353a6bdc1a30f7d 0x1ac46114d839ab2 0x1bc1474c238dbe 0xacc235861d06c6))))) (q (q (w 0xb341754d8b891e 0x6fc32f8153052a 0x7f40b4816f0376 0x6fe36f86b103fe) (w 0x2ff2175c3c911a9 0x285c5b043c9812a 0x33360078ccc9b3b 0x185a6d1c1c112e9)) (w 0x7c0d3831f088a 0x2a7c54f0a5e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,74961887142624318423302241),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,1425454),(15,1121523315976560841),(23,132502963167313),(25,118761685377159),(28,100067437764751),(30,1753174),(35,3367548648892260790728930442054176270729756678),(36,4722884455657577725994),(38,14362787926),(39,12618090910408166268950),(43,111611974123661),(44,74961887142613322904313953),(45,584376614251204040031361687691),(46,1026942225236975816),(50,1121528812326559913),(54,9334975834338937225364),(55,1080992019110232231),(58,454635022720153215127120197213664087130129),(59,1414199006162493482),(60,138554706501746),(66,10335953035),(67,74962366951659658565574834),(82,74962256289190918019350625),(83,8523377664984039940300),(87,127007553347719),(88,109412029908202684592807978),(92,616567288468577138173910843565),(94,503638508511097500995821946896978467684418),(96,6368958896100940936211556945182760),(98,916177787583101432530488442964),(105,8744783628215627874498),(106,569519219266552935536223912130),(107,936862535235256395),(108,25942769225122153660684405521167855167062856146970),(109,1085481323139809415),(112,7969952807180618113160),(115,1360184397399375886),(117,1360113478899441702),(118,4722911480553474293816),(125,819741454247182390),(127,38689795660256485415977008),(128,72846193301955953345216706),(147,13651113095329869389879),(148,15975673097583686287386),(150,1163291),(157,80273610948643),(162,873790146729820294),(163,873792345753075846),(164,873796743799586950),(165,124804368777350),(166,911232676960712175905661231149),(167,174243515532930815652669516355605325275170),(168,100617259786279),(169,14905419600110310195234),(170,873793445264703622),(171,873797843311214726),(178,107214464712872),(187,2028374673607142817089751238328326),(188,10847144907794660253702),(189,747804643539490373091471999016),(198,8523413684433464967302),(199,1035923583082487942),(200,1035927981128999046),(201,221199),(205,38689869442725882091987023),(206,1040455772629557383),(213,1049435481946030249),(216,7933036814229268979851),(219,96768768688273),(223,71947061667895796197190565478015320078),(226,2150183021712667094620374800023562),(228,11678351531),(229,11544125578),(230,11678343306),(236,100065826226204),(245,1121528813870252205),(246,1135039612819316912),(248,827013467372878199909706719246),(252,3288653839),(268,130873009199294453656182826),(274,2271877479334687806636249575604240),(277,96768768483371),(285,247607957162471252242194317318),(291,1630362445917470767),(295,100067639189650),(296,133052988022930),(300,13355929156955451023407),(302,136351656902713),(307,9187577559522083479729),(312,12618090910408166268998),(316,1044962121035997319),(320,1414230892335276058),(323,1927641254418939930),(326,40380168722265586348964992461672210598),(328,194075681620024),(334,101167352111273),(335,13872496542762679066649),(366,4103505916690493054526937070523963172245274690),(367,247614002861602096447494873094),(373,8929160991461878939726),(389,14794739153262386675778),(394,73148498570861901555843206),(398,8486466158036507517062),(401,1024048),(408,114363102445713),(409,8855432564711244300430),(410,846849518089030855946956030024),(411,14352026303791855362054),(412,1121528813870399654),(413,69823878752919380542677186),(414,1049465171377447046),(418,2434136767347830231678982132613144),(419,1040455773166362759),(420,7583793199),(421,1035941177416278150),(422,69521130771167260737863874),(430,1504253408134668358),(432,172626144370714),(434,1121528813870252208),(436,136903225057464),(440,2028466290842674116885172300431366),(444,91282459710610469839831087),(447,12175256455500821782538),(448,1427404240209083502869363181046295735891935266),(449,827043686533867342118183862342),(453,66499000698578074529382538),(454,119860459298954),(461,175930450771997),(465,8523391177432659263695),(467,139100435464246),(468,132505983885488),(470,175930249437201),(475,1504246261309063238),(476,1040456872678252686),(477,1504246261309063182),(478,1504246261309030414),(479,1504245711217672206),(480,66499000698579723998519450),(484,1085463729074946187),(485,1878064824006098994),(492,96768432914478),(505,8412670175645416308881),(507,133603012305043),(509,133053189316743),(510,11879317564),(514,792726998207307791),(518,136354006221005),(520,12470404365078758055954),(521,846853145309220565352855535686),(522,986406527102468231),(531,1089990970954121427),(532,1089990970819895442),(534,316946805901247177586335039517),(539,563003285842821168),(544,8043708236831950323793),(548,623997044361412295409798979800),(555,1035947225669755014),(557,1540279456911474758),(558,1540279456911474710),(559,1540279456911376406),(560,1540278906820018198),(572,117657945710681),(578,75264524556531677361733805),(580,576487143736950822),(582,8412692696941886718105),(585,9187505488733100589209),(586,21270163250965454835942612282781663298),(588,136354006220952),(589,819754099772031030),(596,1558296054712647754),(597,316941969902793787345656692762),(598,1558296054712647706),(599,1558296054712582170),(600,1558295504352788506),(601,133055739748507),(602,1878064273109434418),(603,1630361895557480459),(617,123314123386407213708361757),(619,2515266406971510306941989988876316),(622,9335079443521531822237),(624,121510666248348),(626,563013731606028348),(627,7140032177226189398194074076061783),(628,1585333595798102089),(629,9187564032778806075537),(630,57491443542417847953778846112267059206),(631,12322888959833724805134),(634,14020088512500852293692),(635,1585337444088905816),(636,1585337444088905808),(637,1585337444088873040),(638,13651113095330943262770),(641,194620672491619),(642,194621209362531),(643,108211921663782136115421222),(644,11142189231282564972561),(645,1982691),(664,11585690271164783804463),(671,13208413748962376736809),(672,13282160193960348811304),(673,8892357580805304238225),(674,13282196226605859799080),(676,563016481593032760),(679,5050891988524526404999980925862057),(682,1080992019110232232),(683,986406528176316550),(684,9150666051479267508390),(685,846824135369716858559388114966),(687,63145347830456800377835441619514777626),(697,119861197529289),(699,932341339932147846),(700,37783101318056363772248104),(701,8590426160),(702,14497275975),(703,13429788193594314162220),(707,103367400792108542938767439),(708,1116992773615460380),(709,9298244508218461757648),(711,9150666051479267893455),(715,127008761110697),(731,7627107077052457967525339045756980),(737,1597526),(738,96218408771726),(740,16443400371),(741,1261583),(743,9335142502163994271890),(744,14698537099),(750,1089990971021189255),(752,13724918087124272185396),(753,307042983687456028022492430370),(754,13724936103172250435636),(760,12322861933837510909966),(761,1089990971155439762),(762,1117027414004367540),(763,1135041812513841332),(764,1135043461982617780),(772,190769294295066),(786,1089990971020664967),(788,116010826260627),(789,15089945614031377539106),(791,1121528814205796553),(800,1441218404903411729),(801,3473536),(812,14351864145614343323654),(813,8486466158039661658246),(814,14315123789751604543522),(815,14942159955973048975366),(816,15089733908562725388294),(817,15089887040847405711394),(818,72846267097939447437975686),(819,454634856505781752285016908601761049657410),(820,8080610766820489085070),(821,12322906976431257542726),(822,3547451),(823,136904768684149),(824,76171477306276165937881288),(825,3350799),(826,133606837706953),(827,3514641),(828,3547409),(829,1040449725382910154),(830,3186967),(831,100949106403997718168084494),(832,1010270902270517682980094640178),(833,3186971),(834,111225898279992691517685777),(835,3318043),(837,3514653),(838,8929021365028345757808),(839,14499591230488700059682),(840,9187564043219535405148),(841,14794739135668052885538),(842,14499591248083033849922),(843,4462655056206179551408873255616652),(844,626472924366146514227314466984),(845,3186983),(847,1002761658545695085601533558850),(848,1121523315976298665),(849,1396179110161997862),(850,13960339651),(851,4722636725238720970766),(852,75264229273503114548084790),(853,1585329197751664719),(854,4722830383870988599310),(856,3547439),(857,118761685901447),(858,111829881547431942942285874),(859,3394610777814605316125),(860,1414189110893363247),(861,19940752691209069401735408180477222959),(862,73148498408666883961520175),(863,100059182391339),(864,3547447),(865,614054529363309102598229131288),(866,3350841),(867,136903694032953),(868,70372771119130),(869,13577312604388730871887),(870,576519580202450991),(871,14497276099),(872,8389017642),(873,80273610948675),(876,3088705),(877,13429788193594314154028),(879,3547457),(880,3187043),(881,16617236416925606785221221818539524102),(882,3187015),(883,14647165200672710262850),(884,3252597),(885,14942313105852063088706),(886,15052993570294320398402),(887,3318091),(888,125908511481958),(889,1135039612819472587),(890,3318099),(891,8043712772873949134986),(892,80273610948709),(894,3023183),(896,2941263),(897,3481935),(898,3514703),(900,3187027),(902,1035908187906162790),(904,3383639),(906,3449175),(908,3514711),(910,133603012305077),(911,3383643),(912,3416411),(913,119861331747017),(914,32342381650910976496230442),(915,3514715),(916,576522881220673615),(917,1089951383434608754),(919,96768768704678),(920,1558296054712647709),(921,1089970077414260850),(922,1139547609419415733),(923,1080944184179867760),(925,702641815480746012),(927,188022327369750),(929,576511335945879578),(930,2974031),(932,8707800051580771631158),(937,8412526042313250930856),(938,3416427),(940,72846340898429289400500397),(947,1116972981198831736),(949,596757225045801650684908077250),(950,4722911480553876881456),(951,13208413754460270772294),(952,1026938926433427591),(953,1040445325188653191),(954,7158129430352400441490),(955,1139547610493460696),(956,35063092006408789804113967),(960,80273610948714),(964,1884387),(966,4464634536726706651192),(967,16175112400),(968,114363102478481),(969,576493740873826330),(970,747785304637775418065544413231),(971,175930249510960),(973,1139544861981777981),(974,70372771053594),(976,119860459298951),(978,1135039611208826985),(979,70375254491216),(980,563016481593065532),(981,3440768),(982,68725987041368),(983,75264192600716640590872729),(984,100949254004974105169363023),(987,7261726632732959085979889155498082),(988,138554371612844),(991,297137347494716228791800496162),(993,1441222257623244817),(997,1135039612819210412),(1006,75264524642109967430238414),(1007,1121528813870399686),(1012,1441222253194059793),(1023,96217737674904),(1024,8892204438074592379026),(1027,100617260490887),(1029,70372502659089),(1040,13761568335255637671942),(1041,114363101986891),(1043,819735405792378934),(1044,1026919683100868776),(1045,175930450837533),(1046,981855093685608515),(1048,927821796849270862),(1049,1121528813870096557),(1050,963869287847886934),(1052,981864992377716826),(1054,80273610948704),(1056,1121528812863414441),(1057,64080595611984007657504902),(1059,2454431560583041301546289728946210),(1061,1035943925054292115),(1063,316950433453550340663233151036),(1065,563012083009585200),(1067,8523413693231168536710),(1069,1135006073687965820),(1074,1116992772810154000),(1075,1441214006856900633),(1076,12416573609),(1077,9335169526511208620205),(1078,11745312903),(1079,1080977169931051089),(1080,1134992874514653275),(1081,532377693099126095157325324426),(1083,76171514199764864320585902),(1084,1116978479696125980),(1088,203417369329699),(1109,12349530151),(1133,7261672156419722481872720093634607),(1134,9187527987483609186358),(1136,1049431081818857606),(1141,626472924513770026206316077244),(1161,1035926881885814886),(1171,8043712773423704948874),(1187,783705507583754289),(1188,13429788191944845393964),(1189,9187582063123053093072),(1190,127008023109721),(1191,196819561537603),(1192,196819561537571),(1193,1026942225639678146),(1194,113813011112078),(1195,109413756493959),(1196,6442836011),(1197,136905573990457),(1198,9150566928848098377817),(1199,1117019159009239136),(1200,1117019161626460249),(1201,1080980472493310064),(1202,1117024659184681049),(1203,977399328853983289),(1204,55011438017770938809581622),(1205,3449209),(1206,4722911482203211235376),(1207,3383599),(1208,8486150848334338334799),(1209,13892796551),(1210,70372099964954),(1211,576527280542253112),(1212,70375254491224),(1213,70375254458448),(1214,118211795869831),(1215,3383611),(1216,136349978918928),(1217,1139547611231617208),(1218,2028448957264014187371642338213922),(1219,3481959),(1220,4722884455657577693222),(1221,104581381537576550012780570),(1222,12282380345),(1223,14020102025498287898653),(1224,1026940026280878283),(1225,68916778559838786648817806),(1226,1135026963334791195),(1227,100617193595046),(1228,11142297321521979711530),(1229,2515288693821595256373964144181282),(1230,114856808282398596600119356),(1231,175929444204591),(1232,8855419025868775497821),(1233,3506304),(1234,131951865233469),(1235,1085481871218172070),(1236,1585329197751664657),(1237,1657386792259280913),(1238,1360145914559586318),(1239,911162559004888571988586995760),(1240,15200662114420499546160),(1241,8043712770668483002454),(1242,1396182408629731366),(1243,8486488679886492393677),(1244,5132063720829625326864846963671234),(1245,136355549028477),(1246,132506722082992),(1247,109962371203209),(1248,14430118089),(1249,100952906816085069752877070),(1250,72846267160992591470190726),(1251,2629947),(1252,1121528814205984944),(1253,1044962122311065775),(1254,1121523864993988761),(1255,8966153565948462915718),(1256,563009333559427101),(1257,963850593868234838),(1258,6715258910908740976686),(1259,576527279736946744),(1260,3514721),(1261,38689205292379184675807249),(1262,2072803),(1263,32342123342444149682331662),(1264,3449143),(1265,8117553797862142460053),(1266,13429788193594314203180),(1267,3416379),(1268,2064513),(1269,14630789210),(1270,569518312498405750769150296210),(1271,1134987379708313724),(1272,981863339888590894),(1273,100617260753031),(1274,3481903),(1275,968374534997680271),(1276,100617461899411),(1277,100066094661648),(1278,78621524475950),(1279,981899081869263046),(1280,66497856748214234832306316),(1281,13355925639),(1282,7600842269375557877894),(1283,1135026963334570077),(1284,7140032177226632345236223594332257),(1285,4722830383871055749134),(1286,2810191),(1287,12765628834750780792858),(1288,127005875388591),(1289,1117010367546597430),(1290,38689205292383034577305622),(1291,3416445),(1292,1121530462063755417),(1293,9150512881256066981969),(1294,136351656443961),(1295,113811266068650),(1296,14315123807345938333762),(1297,2891904),(1298,436899747295887408),(1299,120411020517523),(1300,873798942822842502),(1301,11745312907),(1302,1761475),(1303,13892968602),(1304,4722636725238720937998),(1305,9150283194377475915866),(1306,37782879880570134352748573),(1307,2892111),(1308,27506309415048039130251290),(1309,1139547611231748312),(1310,1121528812259319953),(1311,2031745),(1312,9187573055923462799541),(1313,1040432130981970062),(1314,8929260079443331440723),(1315,16912711741),(1316,1026938926433157255),(1317,126454307012669),(1318,133051376877629),(1319,8560329705972183711912),(1320,15503745190),(1321,13208413754460270542886),(1322,968374534997622918),(1323,63228831621216),(1324,133051443986456),(1325,1089954680828477532),(1326,118761685950611),(1327,940931153109909575861313175612),(1328,9150670557827942449320),(1329,16711983288),(1330,132505715417264),(1331,8855414550312466382990),(1332,3481969),(1333,8929260075600477274246),(1334,138553096110173),(1335,131955691233424),(1336,14497235030),(1337,8486321992267675230262),(1338,1441222253261217809),(1339,3449203),(1340,175930250043445),(1341,833263249520951440),(1342,8043428987816060264527),(1343,8486484158686758821927),(1344,1067478468093370536),(1345,1139547609419391129),(1346,226507985715229),(1347,1040455770549117063),(1348,9187577558973266985127),(1349,8120623152),(1350,2089335797133173826439968242941962),(1351,113643749955256794804297784),(1352,117112015798416),(1353,3416435),(1354,13577348635934797389872),(1355,1360145914492403726),(1356,136346555850807),(1357,115456841883737),(1358,1080992019110355112),(1359,13651153631026661179442),(1360,120406926213216),(1361,11879669898),(1362,26599578134329822517215302),(1363,136901480038553),(1364,136349642858551),(1365,176475643133978),(1366,70126220951324129169359015),(1367,136351119769643),(1368,12618469225971206258775),(1369,6510313560),(1370,8929260060206710276239),(1371,9335174027362191507637),(1372,916151800548492188689950965810),(1373,8892357580805304344770),(1374,113259965956124),(1375,8855256889684113629238),(1376,1085468127255666827),(1377,8892393606303452627088),(1378,4908912642396202648349303235002568),(1379,1441222257623359536),(1380,941366128016760879),(1381,119857035821084),(1382,136352528539703),(1383,1666395090623021111),(1384,7158124910807975280774),(1385,1117027414004408500),(1386,3481963),(1387,103915594293390),(1388,576949579437753854169768378502),(1389,563012083009781840),(1390,1414193508939915290),(1391,96723215973965199523151919),(1392,66526963794000),(1393,9187577558973267247304),(1394,1085482423054205080),(1395,76473561164692741804105885),(1396,138554572120160),(1397,35063092006408789468790858),(1398,7158165463545855164550),(1399,53330005327897),(1400,6442647568),(1401,118761685573767),(1402,14429134919),(1403,136349643120727),(1404,1026942225639629000),(1405,131953073455153),(1406,131951059410991),(1407,14020088508102268911676),(1408,13577366650333239574576),(1409,3449191),(1410,1035928531555958918),(1411,1040449725315760270),(1412,114363102093451),(1413,118211594215559),(1414,1026942225505468620),(1415,6509953053),(1416,329431551109283873988264730013828929618103),(1417,936862535503896711),(1418,14430126281),(1419,1080963428250878096),(1420,74962293209726508034818248),(1421,118211594543239),(1422,12282282035),(1423,14315123789751940145186),(1424,16616688715104353167133541411229655046),(1425,6368958896100940936206059252809753),(1426,1914089222441615402),(1427,113813011087535),(1428,986394982230483078),(1429,9298140877039728304144),(1430,136353804386393),(1431,1134975281925840971),(1432,7896134288640320413774),(1433,824239005419749462),(1434,133605361385687),(1435,136905573990569),(1436,101167352160403),(1437,8855419053355559501905),(1438,1135039612819472588),(1439,436899197539975197),(1440,104580127104908852632109134),(1441,916185041101089603360561643547),(1442,13356005721448725102666),(1443,117657945587801),(1444,132505110650929),(1445,113650834045464184061886489),(1446,127008023134415),(1447,38689205292379186219532358),(1448,995410430440046736),(1449,13577312604388663763017),(1450,15089999657227509891106),(1451,1089954680358510679),(1452,1085494518957400233),(1453,11806492730052850417711),(1454,1035925232752582790),(1455,11807033199947460640816),(1456,3408000),(1457,576529478290440221),(1458,9187573055923462799573),(1459,576529479565672540),(1460,1589833894407364634),(1461,9187577559523492823249),(1462,1121523865061089449),(1463,96768768655499),(1464,576491542320398358),(1465,114363102478471),(1466,127008760782983),(1467,1585329197751697487),(1468,1044962122311327951),(1469,1121523315976634537),(1470,13466420430076284846086),(1471,1121523315976364201),(1472,70126220951341723301773506),(1473,1040455772629491847),(1474,1121530463808970968),(1475,936862535235461255),(1476,932341891634348177),(1477,21475860528),(1478,1135007167763120182),(1479,175930450812953),(1480,14905419600110645796898),(1481,1121530461929537689),(1482,819750800968704143),(1483,226506979082287),(1484,73752592536779443454320793),(1485,4464621029226359152665),(1486,1360145914492231694),(1487,94909975115774104653725743),(1488,1121528814205984976),(1489,544999332492312601),(1490,12323397936965327913039),(1491,11142189231282564939793),(1492,70376327938095),(1493,4722803382067185467421),(1494,123616539322239865447612450),(1495,297140974714950986839901093940),(1496,1049465169229701254),(1497,8892393607397393498168),(1498,810743601982406702),(1499,119857237680263),(1500,12322888955985366491143),(1501,17780452892580513814275791073520713762),(1502,13893132463),(1503,12281389107),(1504,1121528814205788361),(1505,1878060425422848074),(1506,986402681496641678),(1507,1693423836756484184),(1508,576524531696156754),(1509,1135039612752437449),(1510,1035927981128999055),(1511,2170475350252355925755882562535503),(1512,131951127035928),(1513,69521130771167260804972683),(1514,569518312424587249826945106114),(1515,12618009843415447429145),(1516,1135044011469701289),(1517,1666466560019808338),(1518,138549002207256),(1519,2271889873848535090615370251567138),(1520,284758853980834210783664201807),(1521,113813011087375),(1522,534850550051423518200243028102),(1523,1121514518809747640),(1524,1121523865060548665),(1525,14497275987),(1526,66526963761232),(1527,4722875446807511892016),(1528,15200693639617891115056),(1529,3039579),(1530,1139543210835968173),(1531,128457260727661745998151750),(1532,1085463728873414798),(1533,1630361895557636173),(1534,1085463729074946190),(1535,7627077366491404415415201427030088),(1536,136904567341208),(1537,12282282041),(1538,1121530462130856089),(1539,14698045582),(1540,133055068430502),(1541,1121523315976626377),(1542,120408738070582),(1543,122105197364106410166902818),(1544,127008761258150),(1545,1085494518957547718),(1546,1085494518957662409),(1547,69521278340602505079373966),(1548,132506990485703),(1549,132506990485680),(1550,114363102478351),(1551,96218408665226),(1552,127008090284239),(1553,15975704596936246288398),(1554,100063880560694),(1555,12987084357369814777885),(1556,127008090284167),(1557,101167351947411),(1558,28455182449),(1559,1085463728604979342),(1560,1121528813870317752),(1561,111225787599529900205940815),(1562,175930451402808),(1563,4237315833064303522959802078134545244209348674),(1564,15571148995),(1565,8412710713539151020189),(1566,10215804678950112822160356924273177021203743819307332139276236253135757384),(1567,133053189243026),(1568,133056410607751),(1569,136904701567177),(1570,136901546647641),(1571,133056478109862),(1572,563012083009732650),(1573,114852675792886373519163437),(1574,576514084724908058),(1575,9187505488733838868674),(1576,136903627759817),(1577,1044962122311000233),(1578,70126220951343373106135234),(1579,8389533743),(1580,6457112607209724887118),(1581,9298280542513911234761),(1582,4612231017210124402713),(1583,175928370495544),(1584,1139547610493149365),(1585,2535548817784198423396314847182882),(1586,576514084724932637),(1587,911193692718559914615343013959),(1588,114363102445743),(1589,8486479672687237652682),(1590,133605160050835),(1591,8855364996965891448886),(1592,9187564043225576104141),(1593,1139543210836074669),(1594,9335174029561080512725),(1595,616566985757439349450776002744),(1596,1630427866859126826),(1597,9187564044322335940742),(1598,7933036814230610911367),(1599,921139219441970303187357958226),(1600,623997044324460250020454170818),(1601,119311374590104),(1602,968388282986668167),(1603,1634898480936575074),(1604,1121523865061097589),(1605,1396179110161997846),(1606,9150670557827942441133),(1607,1558298803491717149),(1608,100949106403997718168330257),(1609,871584748658467005222938746972),(1610,109417084343102678267330634),(1611,871584749913088801013112774748),(1612,13208386729564038815782),(1613,128106460790951),(1614,896302744545095595916033155121),(1615,8486322025256245641350),(1616,9298086833846011830353),(1617,1035946125889749126),(1618,8486488680436113498246),(1619,1441222257086529583),(1620,127005942538415),(1621,1040455773166624934),(1622,69823804979453883109982342),(1623,8929260060206710276230),(1624,7600761199081552486428),(1625,130303940485286),(1626,13208337187767973437478),(1627,1103514961962262670),(1628,73148498417721920294600872),(1629,16175112368),(1630,9298194954321929101383),(1631,1139543212446687408),(1632,66528037232687),(1633,614091105974070521880817033383),(1634,133602945056915),(1635,569518312424582741825109966982),(1636,569518312424582728630970433670),(1637,69521130766643865874161798),(1638,873795096478441611),(1639,9298276032309361516649),(1640,936862535235526801),(1641,1121530463808970936),(1642,576523978249003034),(1643,132505044328583),(1644,7158165463547801387146),(1645,927820695659610193),(1646,136904768413877),(1647,4722911480553876947000),(1648,4624869764775942602002249773301894),(1649,9150404814659709632569),(1650,932346290217803914),(1651,76171477310773165004947516),(1652,103372086783084842814472214),(1653,188030850195478),(1654,11142315362309238030383),(1655,13355924648408021327914),(1656,1117027414004392116),(1657,62871780364736984255660168),(1658,13651113095330339184727),(1659,124806650757288),(1660,74962256293718160435437736),(1661,1026919682631073959),(1662,13892706350),(1663,9150404784419448447030),(1664,108203325485551235583762502),(1665,4192714342501109059614731114031178115524730914),(1666,96768164479022),(1667,1040432681274720431),(1668,114363102224523),(1669,1121521114201645228),(1670,16913219699),(1671,98967590600810),(1672,133602945179801),(1673,927840490828922958),(1674,75264524642109965081100456),(1675,2434166482744992868098160277864488),(1676,981897975645864011),(1677,98967590600800),(1678,8597218666330316988586),(1679,792729753228730503),(1680,11437499296285676986415),(1681,2434178864865653283477311055216692),(1682,1085495067438088337),(1683,827013467521006100751174983694),(1684,1396146123604934675),(1685,123314123386405014953541657),(1686,16443154561),(1687,1103483625746530456),(1688,133051443986448),(1689,16711983320),(1690,11142869348493644128270),(1691,132502896590993),(1692,12987084341976249262157),(1693,122408351372412926619615298),(1694,1441218407722090521),(1695,71636972226331059042861204),(1696,123315045737123898500644930),(1697,100617193644201),(1698,1932114615396401232),(1699,2434178864865948503441732438204450),(1700,13208332681419566997542),(1701,1080977168656080974),(1702,10847144907794660253719),(1703,411078048925814595148352666896638757109794),(1704,1914089222441812010),(1705,932341891634380939),(1706,8523413693231168536719),(1707,123616354661145993307029538),(1708,11142090152090762821673),(1709,76171514199765414411894955),(1710,9335174030110903435477),(1711,11142518046831921004558),(1712,15053083660431359901748),(1713,13892968475),(1714,8486470661088258408595),(1715,18777373921608059924081185396179214370),(1716,3383424),(1717,901317066687058518492334882859),(1718,8590393392),(1719,8590426168),(1720,1024056),(1721,85769021251611),(1722,921139219441970303187357696050),(1723,10884029392041627942946),(1724,96768768688143),(1725,297137347494716231541116469282),(1726,13651108582384393183287),(1727,3539072),(1728,70372771160089),(1729,411078048925822023393198867443441444667426),(1730,14362353750),(1731,11879317560),(1732,891425031574052344718489354278),(1733,9187559539076192723097),(1734,76473450488747293545136322),(1735,626472924550663518751311913154),(1736,4125806661722910743014263376384913609589063714),(1737,594245071879327059109264850984),(1738,1135026959979126877),(1739,14942272563556993163270),(1740,1026919682966642856),(1741,108203104088588605979025455),(1742,3121280),(1743,136347495292971),(1744,131948911910955),(1745,576519579531337754),(1747,981883686357368922),(1748,8855473044873370263623),(1749,9150512885652569923662),(1751,1139547609419407541),(1752,9298275989428407902297),(1753,9298275991627162722397),(1754,9298086840441269624910),(1755,1117012018358452376),(1756,9298239962829606887517),(1758,9298122867041077305433),(1759,8486186877131357364311),(1760,8043708236831480209423),(1761,8486470663288825249975),(1762,8117553796212875042955),(1763,8929151952371149709393),(1765,138546786983979),(1766,8929260075601551089838),(1769,69823878775441777262977166),(1770,134706416214162),(1771,1035937327380496551),(1773,111225787599529899735777297),(1774,139098422198296),(1775,7969952822573982228616),(1776,76169927396920719559073873),(1778,8855401009271242760281),(1780,8855328947281171587153),(1781,7895909108658951888924),(1782,127005942538375),(1783,8523269561548874596490),(1785,9150512881256066572303),(1786,13892796555),(1789,571997215260455925765106925736),(1790,1035947771532460059),(1791,1135024762164027481),(1793,487301631484064890391735115939970007236679),(1795,76170370064718250629636177),(1797,1094501717474140307),(1800,9150566911255912357917),(1802,13208620921142909927527),(1805,5608467799828595679289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400306 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c126d2c4c70951 0x1bdc1e84807900e 0x17045f984b08def 0x13e451b85f097e7) (w 0x28342c345f187c6 0x61c2994a0d89de 0x36ee20587429b5b 0x726e4c40b0961)) (q (w 0x2df42bf4dcf99b2 0x440058ce096fb 0x2a4c5a184b099c3 0x140437f87210eaa) (w 0x3240724dd186ee 0x39609c8467020a 0x5403680c908cd 0x10a42334dd9822a))) (q (q (w 0x27a40728dd90c42 0x346e32b8d1a81cb 0xc7c01f8d2d01c9 0x18642a885530d66) (w 0x27a469989830c3a 0x34b468d40e58d9e 0x15446ecc5830c2a 0x203a6f1c9e91782)) (q (w 0xba632b82e905a2 0x6c60d880a1183d 0x29ec68d82af0322 0x378c18f8c710d66) (w 0x1b3c6998abb035a 0x1af26f3ca3f01ca 0x743108b110cae 0x379c63982290c7e)))) (q (q (q (w 0x183c6388293041e 0x378c18f85810b4e 0x34cc55d89e9035a 0x187c51f80e50d9e) (w 0x15446c640e593d2 0x2aec07285ad0b56 0x1b3c4f48a3f1a66 0x195c32a890881cb)) (q (w 0x1af2072c0e51623 0x746e686571592 0x119c23583c50412 0x346c63981e703c2) (w 0x18641498b3704d6 0x28fc6ae861f0bda 0x1af64f480e51622 0x241c48586bb1109))) (q (q (w 0x363648088a3120a 0x379e00e8dcd8cae 0xabc0ab819116de 0x160c2d08d1b0d66) (w 0x163420c843d0c7e 0x2cdc30a86cf0bf6 0x187c2f686190526 0x27a45888a3f1aba)) (q (w 0x39435e8467166f 0x31cc59c8d1a81cb 0x1af658889e90c7e 0x173a6f8cc730469) (w 0xa2c09c84df0d7a 0x169c30686130aa6 0x123c2438c4f1576 0x173e58889e90c3e))))) (q (q (q (q (w 0x58c0ae81611a35 0x28464f812e8d7b 0x2b9c09c4df78ee2 0x173c6fb82351bf3) (w 0x16ac2d3860d0aa6 0x313c55d858118e2 0x122c247848713d2 0x39607286bd1622)) (q (w 0x3942e7c6571149 0x17b430a40e5947e 0x72a6fbc5a51576 0x37da0efc1df1a12) (w 0x2c444f486bd0b9e 0x1cc20efca3f03be 0x102c168810d0c12 0x182632b890b101e))) (q (q (w 0x13044f481b90c3e 0x1c04c8cca8e63 0x12b204cc1c90396 0x137439844ad820e) (w 0x27ac0728d8507ea 0x27a40ef8cbb0b9e 0x195c48247319622 0x160c0f0863e9997)) (q (w 0x357439880991bef 0x32ec2e78abb0bda 0x28fc07289e91622 0xe341a6473183be) (w 0x1a9468485810aa2 0x2c441b285ab0b5a 0x3944f481df0e62 0x195c48341df947e)))) (q (q (q (w 0x3806103801c8e63 0x2b2416389c705d1 0x43450f801d0382 0x346c5738657101e) (w 0x154c30c829304d6 0x99c4f581df0b52 0x173c1f8831f0bda 0x28fc35e83f513d2)) (q (w 0x17b45b582cb0e62 0x1af41fa83f1063e 0xba64f48a3f0b9e 0x130426e81c10c11) (w 0x17b45b5861f0c7e 0x27a42e783f1063e 0x7439886bd07ea 0x77c13382e9143e))) (q (q (w 0x17b44f580e51b0a 0x1af41fa83f1063e 0x77e4f48a3f0b9e 0x16b42c0855117a9) (w 0x99e35285ab06ca 0x27a4639826b1a35 0x183c06a863e85d3 0x1a942a885470b42)) (q (w 0x37642d340d584ce 0x27a407282e901aa 0x182651f81df00ca 0x14044e3c6571215) (w 0x1cc40e08ccb0aca 0x37662d0861c97ab 0xa5c14a85e30ef1 0x195c41d890b110a)))))) (q (q (q (q (q (w 0x8a400e8cb91b9a 0x17542f78d1b039e 0xe3c3988ccb0c32 0xd342a98bd3071a) (w 0x37645e08ba10b4e 0x1a9413386091306 0x27a4313858d03be 0x2c4451f85fb01ca)) (q (w 0xa4c4348de683bf 0x27a431081de8c13 0x1de631089e883bf 0x19651f806505d1) (w 0x260e0ef87790e45 0x29ec30f8203188d 0x160418f844519a6 0x99c2a38ba103d6))) (q (q (w 0x173c3bc834d079a 0x77c4c186bd147e 0x14b25e0c9e901ca 0x27a2623c54713ba) (w 0x195c4424dd98c3e 0x379e14982af0d46 0x346c2c188330c7d 0x59c38d86c11bce)) (q (w 0x271c2a7852f04e2 0x311c1908dd90a16 0x3614237854719a6 0x254c3bc89eb01ca) (w 0x2aec22289e907e2 0x153e0ef85cf0d7a 0x373438dc2991109 0x1fb450f801d1972)))) (q (q (q (w 0x79c2d486130cae 0x5642c18df70c7e 0x17ec2c689e902be 0x2082623c1df088a) (w 0x1c6c6c64de78052 0x1fb450f801d0516 0x18fc13280990cae 0x154c2cf85a51a36)) (q (w 0x17ec2c689e90c2e 0x346c0d68cbe8e37 0x64265fc9e904d6 0x82468d8031055e) (w 0x346a6c6c8691966 0x746e682b1055e 0x18fc2d180991b1a 0x1c6c1498613197e))) (q (q (w 0x254c2fd858d188e 0x2aec22283f10926 0x1af45e0854f0b9e 0x28fc4f480e503be) (w 0x26658889e90c3e 0x18342a98df10c7d 0xfc42c082670b4e 0x1de40ef80e513d2)) (q (w 0xc846b18a388b47 0x271c205846f18d2 0x3a46f34a398c3e 0x29dc027827118fe) (w 0x32fa5e0c40b0e2a 0x15ac31f871b0c26 0x14045e087570ac6 0x10c30f89c7188e))))) (q (q (q (q (w 0x1114248838d0fda 0x189c4c883f10856 0x19441b7846f13d2 0x3946c28b11147e) (w 0x228c665877913d6 0x77c04c8af91076 0x195c35e89071306 0xe3451c85a28087)) (q (w 0x27ac57c804317a6 0x28fc58886bd1b0a 0x260c0ef80e513d2 0x10e04c836f0ef2) (w 0x111c66980651401 0xc7c2498061088a 0x2be42c08057071a 0x1af42a78ba103d6))) (q (q (w 0x77c4f48a3f1622 0x26417f87791306 0x1ae46b940438086 0x15e35c82c511ee) (w 0x18602183f91621 0x186415782931b99 0x28fc68d85fb1742 0x6bc118822f003a)) (q (w 0x18ec31c85ab0b4e 0x1844f4861f0086 0x18fa04ccb110b1a 0x346c696861900ca) (w 0x28f44f485ab0462 0x10c0308099147e 0x2cdc22640659622 0x185430c80d504da)))) (q (q (q (w 0x18f431b8d1b063e 0x378c03285830b02 0x10c04c8a3f147a 0x18435289e90c42) (w 0x2f52032cb110d7a 0x746308a4f15aa 0x9c411785a10e2e 0x313c1908d8504ce)) (q (w 0x160c2c08d1b13fe 0x142c03086a50ad6 0x27ac032846f0d7a 0x27a430f89c70c42) (w 0x2c440218a3f147a 0x115c3d08c6a8133 0x39635289ff189e 0x148c03883211325))) (q (q (w 0x1d5c3588b031a6a 0x2b41e641df8eba 0x77c2b4836f075e 0x99414580e50632) (w 0x7431f85010382 0x18343098ccb1a36 0x83c118822f0a6a 0x2642d585a71742)) (q (w 0x28fc39889c7147a 0x27a430f86210086 0x2c4435e80610d4a 0x2be43c8409980ca) (w 0x1af403287230132 0x27a402180610c42 0x10c32b88c88087 0x15ac5fb871680c3))))))) (q (q (q (q (q (q (w 0x14041958be10b0e 0x1b9c1ef87c680cb 0x12c421784f305f2 0x94c6ba82c1141e) (w 0x8bc11486e91a36 0x7042bf801d0ec2 0x2a4c3358cef037a 0x1d0438287270eaa)) (q (w 0x27a431385230e8e 0x2c442c68a3f0bf6 0x144c280806106ee 0x365c20784b08133) (w 0x15fc3af87630cb2 0x33bc09f81c3037a 0x1d1c3a087270eaa 0x9145f940ad86ee))) (q (q (w 0x6f45be41df881e 0x1e6c50742318386 0x19b43938265858e 0x8c4677875d0eb6) (w 0xf7e1bb862703be 0x1c9453b84390b71 0x288467784090eae 0x44408786590462)) (q (w 0xcbc056895107be 0x144c04c82f5064a 0x2c442c689e90c4e 0x2baa056c50100c2) (w 0x29dc2518c7f0872 0x2402118c5630eae 0x70c13243df8cae 0x43c0ef42658222)))) (q (q (q (w 0x12c411884a883bf 0x19843c386ed0812 0xac192826503be 0x253c4a885250a46) (w 0x1d6c3368b030e4e 0x2b42b1875d0eae 0x169c29a860d0aa6 0x313c1c785810b56)) (q (w 0x189c28080651b0a 0x1af4588846f13d2 0xf7c51f85fb0b9e 0x271a032c06106ee) (w 0x27ac03280ad8c3e 0x27a4398862113d2 0x277462a40659996 0x151c5d08581189e))) (q (q (w 0x28fc02189e900ca 0x1962e786bd1622 0x18403d86570f8d 0x83c4d6873083bf) (w 0x99631089ea8463 0x1cc403089e906ee 0x8c435787050776 0x8c603283d300c2)) (q (w 0xf7e39889df13d5 0x332c4e38a0d13d5 0x27a44e4861f0c42 0xf4c0308b11147e) (w 0x1bfc3aa82588813 0x1844f583770776 0x10242b5873107a6 0x28fc2a184871b0a))))) (q (q (q (q (w 0x11bc35e85cf0462 0x27a431080651622 0x18fc30689bc8813 0xeec3a2856889e7) (w 0x1cc428083770382 0x332c3bc89eb00c2 0x187c1d589c71392 0x27a4118840907fe)) (q (w 0xf4c5888a3f0086 0x332a118c06506ce 0x2a94190832b0fbe 0x11bc30f89c70816) (w 0x28fc2438d8507a6 0x150c31089eb06ee 0x173c35e80650e62 0x10260308b1113d2))) (q (q (w 0x10262048dd90a15 0x346a118c23103be 0x27243508ab70452 0x2c4451f89e90a8e) (w 0x8b455b8d1a8a9f 0x28fc4f485a50452 0x1c0429245a39622 0x81c03881670776)) (q (w 0x19866fb8ad70c7b 0x2dba31ec63d0411 0x6e40e58cef190e 0x27ac1bb86610c7a) (w 0x183439886210a02 0x168c27985a90a6a 0x271c285854f1996 0x10241ff861f0756)))) (q (q (q (w 0x254c1b38231003a 0x173c030806507a6 0x27a451f8b110d7a 0x151c61c40658086) (w 0x102610a87d48463 0x223c65486131395 0x272c00e454f9256 0x1abe31b86148c7b)) (q (w 0x29c2367c6cf1139 0x1b9e205840300ca 0x1b9c056c0ad13d1 0x1dda132c9e904ca) (w 0x1b9e4f48a3f00ca 0x17b44ef854303bd 0x168c00e86150e62 0x169c2d483d3041e))) (q (q (w 0x2c4403289e90dce 0x27ac2e786bd147e 0x2b1421345a38ef2 0x361420c89ec8dcf) (w 0xf4c68d87b105c6 0x31dc31f82e904d6 0x374437383190bda 0x99403280430e62)) (q (w 0x1de44f585cf0d7a 0x151c66585530aa2 0x187c4e38b110b46 0x1b9a174c9e9147e) (w 0x187c37347018bda 0x15442a382e9087a 0x19402189e90b46 0x10e3bc8a3f1622)))))) (q (q (q (q (q (w 0x253c258832f1b2d 0x1c9c3c2852312a2 0x1d5c3ad85e51606 0x271c280856315d6) (w 0x332c21582531bb2 0x154c2a3831f1a36 0x27a431385350aa2 0x17ec2e786bd1622)) (q (w 0xba63988377147e 0xddc280866f15d5 0x28fc0328a3b138e 0xcfc213432f93d2) (w 0x332c6ae852d063e 0xba451d850b065e 0x15ac2c185810e62 0x2c4403289e90086))) (q (q (w 0x173c35e8a3f04ca 0x2e12021c77913d6 0xf4c1ef42e98c6e 0x8a400e81df041e) (w 0x151c30e81ad1a36 0x150c4e48b850bde 0x173c3bc82e91742 0x1944f48a3f1aba)) (q (w 0x1d020efc6bd1622 0xe5c29180991786 0x36143d8832b179e 0x16ac29a84671ba2) (w 0xddc13280650b4e 0x332c398850113d6 0x1de402180ad03be 0x1ec46c240999622)))) (q (q (q (w 0x332c03284671ba2 0x27ac132809907a6 0x10c05681df0e62 0x182430e40998ef2) (w 0x210451f85fb00ca 0x163403280990aa6 0x28fc05685b103be 0x119c6c240999622)) (q (w 0x1d5c58185230656 0x140419785630a6a 0x2642b5873106ee 0x10c05681df1996) (w 0x994032877913d6 0x19661c8b808087 0x5c00c40998a8e 0x15442d640ad8026))) (q (q (w 0x28ec2858b7a83bf 0x17b427542658aa6 0x72174c58315ce 0x10c030432f8d76) (w 0x142c1bc88d08087 0x218c53a86d512de 0x27243e0820f0452 0x10c689858309d6)) (q (w 0x9942a38c391aba 0xa4c5c285e70bde 0x7c42140619862 0x54008800b0b02) (w 0x2aec0f58ba119ee 0x99428e85ef00c2 0x2e146ae85471872 0xcfe35785a680c3))))) (q (q (q (q (w 0x14942b281f505e1 0x2d8436a8b030eaa 0x1d4c5da8d690f56 0x1ccc30c85010526) (w 0x244c18f861f0bda 0x160c2c085a11a1e 0x14d43c780430ad6 0xde619f85530aa2)) (q (w 0x14942dd827705e1 0x1eac36a8b0314ee 0x175457686a91ad2 0x140429a80430c32) (w 0x2c3c0861f0e66 0x1e3c2a98011002a 0xa4c6b643df8b1a 0x154c021891307be))) (q (q (w 0xde42d5820f067e 0x18fc21e846687bf 0x2f4c1c3831f0bda 0x1e3c0aa8097079a) (w 0xf7c639833f0aa2 0x119c06a415586f2 0x2d74310828f1096 0x1743ca44278b56)) (q (w 0x183c06a863f08ce 0x16ac10785510f1e 0x1884021864313ea 0xf1c066812e80bb) (w 0xf3c19e846b08ce 0x17b431c831f075e 0x7a43c7805d0c32 0x27d469a80710aa2)))) (q (q (q (w 0x554213801d0c86 0xf7c639833f0452 0x10c1bc85ab041e 0x5c4280889080bb) (w 0x1fc20aac5270a46 0xcf6482888b15de 0x149c0b881551119 0x48c098833d02ab)) (q (w 0x18841e78321025e 0x2c0c4fa8d3500e2 0x10c00e87ab0c86 0x8a4107833f0a6a) (w 0x17400480070b56 0x48e1bc83df0c3e 0x31cc31080d50515 0x2409182510d66))) (q (q (w 0xcfc1ef861f00ba 0x48e5848df480bb 0x99c226841902ae 0x168413686210c76) (w 0x1e3c2a88581063e 0xcfc02e85ef0c32 0xc84581815482af 0x2441e787ab067a)) (q (w 0x83c0d88235003a 0x1acc0c881570b56 0x154c29a804301aa 0x18841578a8302be) (w 0x1742f7861904d6 0x118202ec61f067e 0x85450540d58816 0x10c38688270032)))))))) (q (q (q (q (q (q (q (w 0x1a94030805c82ab 0x55e0218d6880bb 0x20ac40741b18e5a 0x9b63d3826b8086) (w 0x2aec26e85ed11d5 0x10c6b7433d87ea 0xde628e8d8e867f 0x5521e3c04305d9)) (q (w 0x4c00b82ff17c6 0xcfa0aac00d05fa 0x9b21efc2930596 0xf7c475833d0982) (w 0xde436a86190526 0xf4c02181551ad2 0x1bda0aacd3307f2 0x82c5d88c9b000e))) (q (q (w 0x2ef41bc86150b4a 0x18840aa801d0142 0x9b66fc875282ab 0x31ec01a8007124d) (w 0xf7e0048c3e867b 0xe3432d8a5d14a9 0x109c6fc8010884f 0x1854420833d07be)) (q (w 0xcf630c82b3055e 0xcf44038df91051 0xfd41fc8abb04da 0x34cc30f862107e2) (w 0x18542d28b6b1082 0x55430c82b3055e 0x1f9423b897a84db 0xacc13688a50d9e)))) (q (q (q (w 0x5541e980430c32 0x32e4149880a84db 0x5c5de88610032 0x17bc1bc800d0026) (w 0x187c0aa884104da 0x184021805d07f2 0x55623388c480bb 0x2a12136c4030816)) (q (w 0xa4c57388091ad2 0x226430a86190aa2 0x21046d78d130b06 0x14041368bc8867b) (w 0x235431088d1118e 0x10c19e85d50bce 0x9b6030805d119e 0x17046be840302a9))) (q (q (w 0x90c28087ab14ee 0x187c46888c711aa 0x9b443f88cf0c42 0x186021806100ba) (w 0x5565c0835f0a59 0x148a19eca690c85 0x29a44d74327864e 0x18c2213c6431ada)) (q (w 0x7c41dd444d9b3a 0xf2e1e58b6083e3 0x190a2d1c3f90b55 0x131c27b45cf964a) (w 0x152e2a585ac8c13 0x18de30a8d2f0c39 0x1132337cad50c85 0x81a226c56d0c8e))))) (q (q (q (q (w 0xcea323c209179a 0xfcc1e683cf070a 0x12be26484ae8677 0x2f7a354c2231bb5) (w 0x9dc6c446af8342 0x1af638289a28d77 0x169c107853512d9 0x8542bd47178b56)) (q (w 0x173e1bb85ce8e37 0x12c2392c4c70f4d 0x1d06205873186ee 0x1d16441887f111a) (w 0xdfa31acd9d0c69 0x11cc37643918722 0x1af43d8474788e2 0x1b543c58b4a8d7b))) (q (q (w 0xf741eb86ec8eaf 0x192426a87a687af 0x12be08684ae87bb 0xb443adc0430af5) (w 0x18d616986348ebb 0x1d7e1f483ed1441 0x2982337c66f0ad1 0x2aaa3bbc1590b06)) (q (w 0x25d23bcc26b05a2 0x85c0fd47918486 0x10061b3840083f7 0x22c23cac6210719) (w 0x1e6e17b82fb0ac6 0x18d431884390bc1 0x1e866b4879905a6 0x1fdc4a084931861)))) (q (q (q (w 0x247c14982990536 0x26a447747e59176 0x29dc2dd48078f8a 0x210e1f088529053) (w 0x234446786b51189 0x2412425c8c711aa 0x11dc3d9486194ae 0x35619580d490c7)) (q (w 0x23ec27ec4fd11ed 0x231602189a2913b 0x2272493cde51211 0x15ea44ec5bd0816) (w 0x10a24a7c04315f6 0x85c49f4951887e 0x17cc4a8861892db 0x21bc66d890892a3))) (q (q (w 0x298c1598c009307 0x232451a880e9323 0x29b44778907121e 0x334c24882b69327) (w 0x57c27585e916ca 0xf941de42b782b2 0x13ae1ac8d7a87cb 0x22da38ec2af0e39)) (q (w 0x299424b49af8462 0x11166698c31088a 0x2c2218ec0070639 0x1cba4e3cccd0166) (w 0xf423a9c75302fa 0xf3a4f4c2fd05fe 0x2e1a1d0c3d10742 0x1ba0c7c18f1bae)))))) (q (q (q (q (q (w 0x11d427b452b8a56 0x27b623a84fa93d7 0x172500c5530b59 0x2a0202ec3b1189e) (w 0x85c6d04a0b8a36 0x283e3248c26941b 0x30d251ac0091949 0x19546534a398c96)) (q (w 0x295e0098ccc947f 0x18221e4c1c70791 0x193c02c46098c92 0x193e3298bf080b3) (w 0x162a3e1c6510f85 0x1e3c58c458b8f1e 0xd36352834c94bb 0x194c07f4a6197a6))) (q (q (w 0x55661c815481ff 0x7120b2c16519c1 0x33c23341c5827e 0x1abe28886ae94e3) (w 0x271a15bc231056d 0x28466449c78026 0x2a0e3248b629503 0x2fba322c645109d)) (q (w 0x19343b646558caa 0x13ce2c084f28edb 0x3b2371c2f90dc5 0xa345a640ed8cae) (w 0x213e0ea8d6a851b 0x1c5a380c60d0e01 0x10c17746518ca2 0x1662fd805885df)))) (q (q (q (w 0x2e2326c64d19bd 0x192c31a40b982be 0x192e15786988c6b 0x26e2329c6530e51) (w 0xd041464699861e 0x179e2f38700851b 0x1ee2216c6570859 0xade4e48365056e)) (q (w 0x83c32bca1f0039 0x1c5e1f98c848e03 0x2dd41a08dd308d5 0x34c1e64729995a) (w 0x171c23240d392aa 0xb5e16b8c4a88cb 0xb1a2e3c10d101d 0x7c469347b99b96))) (q (q (w 0x5f60be801c83e3 0x1f421b1c3630a55 0x251c5d3452b80f6 0x15b44e849478f8e) (w 0xf746f5495587c2 0x1cea4dcc97b1b7a 0x1f1a4e8c9ef141e 0x37844bc4a0f842a)) (q (w 0x22745224a8592f6 0x1faa44ec3cb1526 0x13e423b8dbd098e 0x2252522c44f09f6) (w 0x243c4a287fb053e 0x288e5118c96853f 0x2a963eb84370f89 0x265a555cc4f16d9))))) (q (q (q (q (w 0x315c4694997834a 0x2cbc47f4ab791b2 0x223c14d893c958b 0x2bae329893c95af) (w 0x2a9257cc29b1471 0x33ba437c7c710de 0x88c2bd4aa58382 0x235c6d58b9a9613)) (q (w 0x2c4646788d30fce 0x2c6646384c711b1 0x116a592c8470d5d 0xa941784b2f8656) (w 0x1bac37681530c56 0x1b943a54b37868a 0x36a4469474b866a 0x110c4a9876a96c7))) (q (q (w 0x222c07787f08887 0x28023b5cb2f08ba 0xdb40824a01845a 0xe4c17b866686db) (w 0xf6c6a04667876e 0x712597c4f709f6 0xb14161804b03a2 0x3661ab80d883a3)) (q (w 0x149a4a5c94b0c7d 0x18ec2c548ab9156 0x18442e9458b8b4e 0x21c636824d07ee) (w 0x9342128e0b0f12 0x110c224408798da 0x15ac52e44258a8e 0x223456389368893)))) (q (q (q (w 0x1e260218d6c8c23 0x2d82563c0431791 0x2db63908b6b8086 0x36ea5bac3770952) (w 0xeea5bdc10d0086 0xb444044b7d86ee 0x2e1e0e088d09703 0x1e725cdc2150eb9)) (q (w 0xe3c1854ba78382 0x2ed614c87ea9763 0x24325e0ce030a45 0x1e72575c8d715d6) (w 0x273a5e1c10d05a2 0x132422049cf8012 0x11064bc897b1962 0x1f624c0c9811039))) (q (q (w 0x16c462d4bc98552 0x2c7c075865c979b 0x34a2075c295052e 0x66429240f181e2) (w 0xeac1b24bcf8346 0x2aec0ef43ab9392 0x2aa462f41df863e 0x2d9e3248b6697a7)) (q (w 0x25ea539ca731119 0x28460b4bd588ea 0x2f860218d7e97bf 0xce44e481a51a29) (w 0x6d60da88e0834b 0x82a470c2b3051d 0xf8c4bd4be39986 0xcf619e859c97df))))))) (q (q (q (q (q (q (w 0x242448388611929 0x16ac2c2838c97e3 0x237a2c2c00716e6 0x143c478891d19ea) (w 0x22745b048df8a2a 0x24bc4f68904913b 0x2bec6b649ed91c6 0x6140038c1e97e7)) (q (w 0x112c18f409f813e 0x124c08283690c32 0x340c783a11322 0x62c018809f0566) (w 0x238401680350302 0x242462b890e805b 0x85c09989a48063 0x10c5f98d6f1ada))) (q (q (w 0x2a220c0c293003a 0x187c04e83df196e 0x2d1c4bd418f8062 0xf3c11c8da307a6) (w 0x25cc4ab828b020e 0xb404f801d013a 0x27c00e818f0086 0x9e20c0c09f0302)) (q (w 0x188c285418f8a8e 0xa342ee419d833a 0x25ea0c5c18b1852 0xb40218909124e) (w 0x62e0c7819d0316 0x14d46f682930ca9 0x27c00e821704f2 0x6761e980ae831f)))) (q (q (q (w 0x6740c5418f831e 0x12f44b9418b831e 0x361c2c2418f96e6 0xa4c15782b10016) (w 0x10c04e83cf12ae 0xa42005c18f0f1e 0x298c65d84fb0526 0x1acc2378c4f1206)) (q (w 0xfc41e98043001a 0x202c3e3418f8016 0x11dc40587b2833b 0x10c0ce81b109f6) (w 0xf400583f907a6 0x63c016809f003a 0x1ecc169871a8363 0x9e601e84771b7a))) (q (q (w 0x243c56482d30af5 0xec4237826d04f2 0x185a13cc3f90086 0x13741bc863f0b3e) (w 0xc8c40782cb121e 0xfd4564875d0af6 0x6c4149827912f6 0x27c0168c01003a)) (q (w 0x3400583d3031e 0x274533400b8086 0x60435983430016 0x258a016c18b0016) (w 0x25ec10b83d30cd2 0x1774237848b1ada 0x10c359834312fa 0x604016808d0016))))) (q (q (q (q (w 0x6020c7c18b0016 0x35120d8c18b0016 0x267c63e86dd07a6 0x1c18d891b071a) (w 0x25f423784210e2e 0x63c0d886b31636 0x2c021800d0526 0x234524418f805a)) (q (w 0x298a13cc1810363 0x62c0168279031e 0x240c0d8402d8016 0xb604f801d005a) (w 0x1acc1a1800b14cd 0x2c0c0809d005a 0x85c07f400b8316 0x3fe23c8ba2805b))) (q (q (w 0xc8c3d385930c69 0x62e62b801c8303 0x2fb20c7c15b162d 0x13920d8c217084e) (w 0x9e66b789790c02 0x6ce29781b30ab1 0x35fa146c47501d9 0x189c52342919846)) (q (w 0x45c08a87668637 0xd7c2328c1486d3 0x2e1451d8b3d063e 0x32ec1d58c4f16ca) (w 0xce21afc5470462 0x29221faccfb19ee 0x10866558cad172a 0x1f5a213c3a1063d)))) (q (q (q (w 0x315c39b44658446 0x1bc4394447993de 0xd0437884268917 0x12f61ef8856884f) (w 0x12f22c2cdbf1209 0x26c60f44bd830e 0x1bf4342459f8296 0x7844198d1c8cab)) (q (w 0x50c67788488cd3 0x19243924685827e 0x1bf63c387a08c93 0x1594368862b0b6a) (w 0x30b456a856d00ee 0xb4c2268d7f0cda 0x1bf631586fc8e2f 0x1662392c2951471))) (q (q (w 0x1b4438b85b51a46 0x2b5453480770aca 0x10e46bf866d185a 0x18d41cb82d3089a) (w 0xd645dd45b58ada 0x166414b83970b6a 0x30b4534879710a6 0x113421c8d7f0dbe)) (q (w 0x16d62b6863505a6 0x116c46b858f0079 0x1c142b085b3076e 0x8422f45b38e32) (w 0xdfc208865f077a 0x17045a284a10186 0xd6c29c892f0b66 0x22f442a86ed06aa)))))) (q (q (q (q (q (w 0x268c38c87051242 0x2d845498c2d15aa 0x113421c858d1376 0x70c2b6863505a6) (w 0x1efa1aac70f0df6 0xd541848bfb0a02 0x18d46168ad50b2a 0x26ec2b686fd0c56)) (q (w 0x215410e81530b1a 0x235a184c9210442 0xc2456d83d7143e 0x16c41218add0a16) (w 0x18ac37e801d0372 0x16d410782170e2e 0x19b449088bd10aa 0x10e42c689bb1afe))) (q (q (w 0x15b431a82d3089a 0x35fc36f8725126e 0xf2184c58d1376 0x250443989890656) (w 0xa4c4c683f7019e 0x25449787671ade 0x8240b38187030a 0x24dc02181b7040e)) (q (w 0x83c50f88d7057e 0x2432067caaf0372 0x197c01483bd07c6 0x22f442a829502a6) (w 0x67c05d88931242 0x10140b3827d0506 0x83c50f88d7040e 0x1c0c6bf86c11126)))) (q (q (q (w 0xff411541b78c86 0x10c55782bf0faa 0x15ec06781b68457 0x70c0dc80430456) (w 0xb0449b81bd155e 0x2be444840cf857e 0x26c04a872a836f 0xafe31089428457)) (q (w 0x2c921aac8230acd 0x75c21c835907aa 0x25dc4eb897b04c2 0x21446b78a5b1ada) (w 0x120c15480431172 0xb9c060437f8fee 0xf5c51c82be87af 0x2e2c15f43fd923a))) (q (q (w 0xafe0218d7f0dbe 0x250c1698b231471 0xafc10882130c42 0x1b7c49a891d0382) (w 0x21d40218d7f0cda 0x25ea22fc7f7057f 0x198c3758d2b07b6 0x84410982cd1722)) (q (w 0x16ce14c8aef1ade 0x190c56a809106a9 0x168c2b589350382 0xa645d4893b07f2) (w 0x2bba1aac04310ea 0x16cc46a8355041e 0x22e442884c3098a 0xd560218875123a))))) (q (q (q (q (w 0x9f22d9c56b0b45 0x24b4331817104ae 0x84410983650dda 0x27841e983d5041e) (w 0x35bc4a0847d0902 0x25e43d587a715de 0x247445c885106fe 0x21d414c8ba91276)) (q (w 0x35822dac0430fee 0x15ac5aa8b6705b6 0x84c03085a31286 0x2504237847d041e) (w 0x296c4bc8aef1ade 0x2ea449d891d10a2 0x235402188750532 0x1fdc47d83550b6a))) (q (q (w 0x4cc40d42db88be 0x23ec02189790992 0x193c1678b3686ab 0xd246b482a10daa) (w 0x22e442882171752 0x11f40218875123a 0x37522dac4830902 0x197e145861914e2)) (q (w 0x250c32f82931ae1 0x25042da893b04da 0x11bc5ab848311d2 0x117c3fb83b106aa) (w 0x34aa136c2db1122 0x23aa1aac60916aa 0x25ec2f684c108de 0x2fd41e985430f4e)))) (q (q (q (w 0x84c16583551286 0xbc462f8733041e 0x214414982af0562 0x22ec48f891d1172) (w 0x1b544d189d910ea 0x32e21aac0431ad2 0x25041aa87330172 0x276469c858d06fe)) (q (w 0x9b446a80431346 0x117c47d82db1122 0x7d465a46098fee 0x1d342e788e90a8a) (w 0x13cc34a856b1556 0x130c1ed892d0b5e 0x25ec5ac85430982 0x142c49a85ed12f2))) (q (q (w 0x154c420861708de 0x22ec48f891d1172 0x276469c87ab1606 0x25042c680431346) (w 0x13ce43a8213041e 0x94c2f182591269 0x214416584f30c12 0x25041aa864315aa)) (q (w 0x276469c858d06fe 0x9b446a80431346 0x117c47d82db1122 0x84410789430fee) (w 0x1a7a12cc8750426 0x34ac4bc897b0986 0xbb41508b910cc6 0x2144108821304b2))))))))) (q (q (q (q (q (q (q (q (w 0x35a436a891d1172 0x21d44d189d91a72 0x235422f88fb0fee 0x1bb212cc04304da) (w 0x25e44bd84c307b6 0x268c4ec8d391a56 0x844167857a85b7 0x9621aac04310ea)) (q (w 0xa841788c5f16aa 0x35a436a88510cc6 0xd5445c891d05b6 0x9b446a88fb0086) (w 0x35b212cc7f708be 0x16d21bfc213054a 0x96449d865316ae 0x21d413688d506fe))) (q (q (w 0x2aa12cc7f70086 0x25ec07e8d2b073e 0x2ae4d186770f4e 0x25e426182bf11f5) (w 0xfa41f68d2b0dd6 0xd5433181530156 0x22e4428880b0542 0x1f4c10a8043123a)) (q (w 0x120c4ed40ab90ea 0x2ac3fb426d8552 0x202c3e940ab84b2 0x1fdc12c80ab054a) (w 0x2ae485804310ea 0x1c6c3e94259826a 0x966021887504b2 0x68c1ad86031a2d)))) (q (q (q (w 0x2ac0988a4c857f 0x120c07640ab84b2 0x21441738d0284b3 0xe644cd4355923a) (w 0x117e05080aa873f 0x2242279c2a91471 0x35bc149829b1952 0x250c16980790156)) (q (w 0x19740d085b68a8b 0x25ac0eb82d3059a 0x21443d58a8b1ade 0x154e3bf8043123a) (w 0x1caa2d7c3e107b9 0x9ca08ec11b023a 0xb4c3ce4273856a 0x23ea03cc62700f2))) (q (q (w 0x341c44845b58c42 0x16de14980ab0fca 0x180e4a082a914b1 0x1fdc2f780dd04e5) (w 0x37614d82991282 0x35b406e898d1121 0x8a41168733149a 0x8e416580ab041e)) (q (w 0x18416d890a81bb 0xa944a086630c1a 0x214409887f70552 0x23a2139c91d1172) (w 0x18449684670f62 0x151c1bc860d0bce 0x23ec13986071282 0x24d431f86210baa))))) (q (q (q (q (w 0x16ac29a84dd07a6 0x22ec48f85a91836 0x1eac4b589a30e0a 0x198c69587f684e7) (w 0x4ac27d821f01be 0x295c02a890b0fa6 0xf340e583d307f2 0x235422f80d30412)) (q (w 0x18ec47d85cf06ea 0x247445c88510c42 0x15ac05588bb123e 0x27641b789350b06) (w 0x15ac49a85671346 0x3741678a4d04e6 0x25d43ce82cb04ae 0x190c56a80791286))) (q (q (w 0x174154894081a7 0x235409886650fee 0x16dc31088fb0b9e 0x159c1b780d31ada) (w 0x160465989351a3e 0x2934139856b0b06 0x2ac45d891f059e 0x8e43218ad50596)) (q (w 0x1e744ba80dd04ae 0x1412069c0791286 0x159468f81910a3e 0x2ac2b585831966) (w 0x5640d540dd926a 0x34e02180d281bf 0x247445c84830929 0x242c4d48d308357)))) (q (q (q (w 0x16d212bcd690e5a 0x11f42408b37189a 0x22e4428825716ae 0x1b54526890b123a) (w 0x6ac07c893b1ad2 0x24ec496890b1286 0xb3c1668a4d14b2 0x10c06980790f3a)) (q (w 0xf8422a83bc80f3 0x151c0aa41ab8ca6 0x98c508425783d6 0xf4403186f684c7) (w 0x4545d288e884e7 0x4c411588d516ae 0x11bc0558209143e 0xa962be866a8457))) (q (q (w 0x9cc1a0812d00f1 0x6e415288d50142 0x4c45ab88e90456 0x127c264881b126a) (w 0x11bc32187030156 0x16d4021897b0f4e 0x113412f8d6e80f3 0x3504115c62b16aa)) (q (w 0x22e43d3897b06b6 0x1da45808adb0342 0x24d403c89431ad2 0x97e428891d0086) (w 0x356a152c2bd1369 0xcac04143758a8e 0x11ac6a088e90ce6 0x149c1908353004a)))))) (q (q (q (q (q (w 0x22e40f285a90a6a 0x59c23781f3123a 0x6e406980450416 0x20e05580710412) (w 0xc8c16b819f07ad 0x9d41a98baf1472 0x14d412981910a4e 0x20c3e587331a3e)) (q (w 0x6e40b38375125a 0x22e403882090416 0x1e6436a8b03123a 0x24d45b089e71ad2) (w 0x10cc2688bd90bf6 0x24ec05587ab12f6 0x1e9c03c894304be 0x76c1eb40838086))) (q (q (w 0xc8c2ea8631033e 0xabc30c82d31472 0x1c5b7819104ea 0x2ac48e87330396) (w 0x279c6b487990daa 0x2d5a1bac1b916c2 0xc8423588e90262 0x1eac58181670a4e)) (q (w 0x23521ebc46f0086 0x23a222fc32b08be 0x11bc190845f08d6 0xf0c4f1445f925a) (w 0x117c1de88d51576 0x4ac29a83d70416 0x7840f185ab0b52 0x34c083837503ca)))) (q (q (q (w 0x1c0c45d891f0372 0x2f64260846f0c86 0x2ac4bd83dd1036 0x131c47d825f1276) (w 0x10c3d380791286 0xff2041c92d0106 0x175416b86310aba 0xafc0cf86190a4a)) (q (w 0xb4c51c83230526 0x81c323816704ea 0x247445c892d0106 0x35a43cc86d51606) (w 0x24d42378b6113ce 0x25ec21984d117b2 0x97c49d80ab0f56 0x1e44a184c711f6))) (q (q (w 0x34fa041c0430f4e 0x4740f687cb0896 0x151c4e48b85063e 0x316c04183ab150e) (w 0x130423788bb123e 0x2ac12f893b12f6 0x23ec1ee881b0a16 0x1e9c03c8943098e)) (q (w 0xfec02c40838086 0x35a436a8af881a7 0x25042a280d31122 0x2ac03c89430106) (w 0xd402c40798086 0xa4c2358ca9051e 0x2ac5458d6d1122 0x23a403c820f08de))))) (q (q (q (q (w 0x2504021897b08ea 0x167434687328107 0x1cd430e8535035e 0x250a08ec20f0156) (w 0xa4c08e81e19716 0x1e410780831ada 0x1da436a897b08de 0x78203cc0431ad2)) (q (w 0x20e0218d690daa 0x17b44d481df1275 0x19c31f87d31b8e 0x1b409581e903de) (w 0x57c12880cb018e 0x28aa033c8bb123e 0x18fc2d08aed14ae 0x17bc630864b0492))) (q (q (w 0xfec14580670e66 0x2ac14e88bb1952 0xb2c03c8d690e5a 0x25e42608d6d0526) (w 0x20c021857b149a 0x22445778a5880cf 0x15ec52680670107 0x15ec52686030086)) (q (w 0xf5a033c0431ada 0x11bc30e828f0a6a 0x4760558ca9125a 0x32a408e80d31281) (w 0x19c6b682930156 0x20c021857b149a 0x19e021857b149a 0x32a4147818500b1)))) (q (q (q (w 0x34e1ac86ae8107 0x302454d860b01da 0xfec02c851f030e 0x77e2d6893a823b) (w 0xbb40eb82cd0239 0x1eac4b580ab10a2 0x1e40218d690daa 0xa4c041411d80ce)) (q (w 0x20e4a080ab023a 0x37208ec59506a9 0x269c06f8167054a 0x47449d85ab0b5a) (w 0x2ac2a982cd0dc2 0x2b543d589e112d6 0x189c10783d30c86 0x1b54448829b05da))) (q (q (w 0x1e402180831ad2 0xbaa041c94100ce 0xdbc1e983210766 0x11ec130898481bb) (w 0x275c30381d706ae 0x1b543d5896b05da 0x2e243e9411d9ad2 0x24ec1f083ef11aa)) (q (w 0x7861e980ab134e 0xfbc46a8cd10fa5 0x78e1e980ab07c2 0x2354627832b11d1) (w 0x16043a989ff1b5e 0x24ec31085ab0b06 0x24b4293832103c6 0x247c0f08167030e))))))) (q (q (q (q (q (q (w 0x1eac58180ab1176 0x78603c83d30086 0x3742938167134d 0x24b432381b90ace) (w 0x16ac1b2856b126a 0x1eac58180ab1402 0xf4c021864315aa 0x78610781e100f2)) (q (w 0xdbc0f4c5671269 0x24c10483cd0372 0xfbc2c988d50fa6 0x2ac0f0893b07c2) (w 0xf4c021864315aa 0x77a0f0c20f00f2 0x20c0f085350b2a 0x19c107807907a6))) (q (q (w 0x34ec61b89788107 0x86c1f683e902a6 0x282c04982530fa6 0x59c0cb82070416) (w 0x1e6448e88b910a2 0x20c4a180431ad2 0x16ac2b58a010bf6 0xf4c033820f0156)) (q (w 0xc8463441df80f2 0x1eac58181df0a4e 0x14d41b2892d0086 0x1e41e980ab0b5a) (w 0x2aa0efc067041e 0x6e40f441e1811e 0x2b5406e81e10412 0x16ac2b580430c86)))) (q (q (q (w 0xf4c033820f0156 0x37603c81df1b8e 0x149c0b3808f0415 0x14d40ef8dc701ba) (w 0x2c0c1b285ad125a 0x1e41e980430f56 0x3760558067041e 0x2be4448854500b1)) (q (w 0x35a436a80ab0116 0x250404189430086 0x11ec4bc408b81ba 0xfa40a98d3b0dd6) (w 0x29e43e1821b07da 0x1620efcd690daa 0x82c0db8185030e 0x1b54055820f0116))) (q (q (w 0x25040ef87d31ad2 0x19c041894301ba 0x22e448e804300f2 0x151437e408b90a2) (w 0x61c51c8891052a 0x82c0b38527125a 0x23543e983210126 0xfbc2c9859503c6)) (q (w 0x250c045893b07c2 0x2144033820f0106 0x1eac58180ab123a 0x1e40218d690daa) (w 0x151c1e2852c80cf 0x19c485407986ca 0x20e021864280cf 0x2ae335808b8e06))))) (q (q (q (q (w 0x10c6c040dd8642 0x10c2ff8d6e836f 0x78632a83e483bf 0xa420f1cafd1359) (w 0x188c03341e98086 0x7be16c87a883db 0x2e92124c5d70899 0x297a129cc230e0e)) (q (w 0x1314510425f85a6 0x187c03342918986 0x1a8c0fa82c2854b 0x1c1c1de42eb8486) (w 0x1fd4077888e85db 0xcac1f18a1486ab 0x1fb40778ce886eb 0xf0e22c804c8767))) (q (q (w 0x119a06bc32101ad 0x8ec16143c58b92 0xf5e556852e8477 0x20721f2c08f025d) (w 0x273c03343fd8262 0x7ac52083f48897 0x11f60218b5a88bf 0x74219ec0430679)) (q (w 0x7460cf8243052a 0x12561c48c3b1b89 0x293a295c52b11a5 0x16c4128452d8a16) (w 0x92e125806684a3 0x19a2a2c5eb00cd 0x16c42fa45538ba6 0x142e2d8850a8af7)))) (q (q (q (w 0xbc22bec5cd00cd 0x16c421442f18086 0x13ee02184fa8853 0x182a27bc04309ed) (w 0x10c30245b58086 0x173602186068b6f 0x19a20bc41700cd 0x107c033441b8836)) (q (w 0x166e021859a883f 0x18c22ccc0430b31 0x10c27c45d38086 0x179e021863289f3) (w 0x19a2f4c5e900cd 0x10c2ce424d849a 0x17ae2d88ad28b3b 0x2d3a2fac043151d))) (q (q (w 0x10c5b846038086 0x181e5b280668c0b 0x2ffa304c04312ed 0x10c3d5460b8086) (w 0xfde1fb80668c3f 0x3102311c04312e9 0x10c0cd46318b62 0x12ae02184aa8337)) (q (w 0x19a319c043171d 0x10c1c0463b8cea 0x190e02186a68703 0x30fa32ac5b1195d) (w 0x10c4bd465f8b62 0xe6e021839a8ccb 0x12ca335c5b11569 0x10c4c444b38b62)))))) (q (q (q (q (q (w 0x53e021814e8ceb 0x32da33bc0430f4d 0x10c364468d8b62 0x157e021855e8d2b) (w 0x319234fc0430d99 0x10c0a646a78086 0x1260218048829b 0x19a244c0430911)) (q (w 0x10c41646af9a22 0x1b360218bc68d93 0x1e72387c04314e9 0x10c3f447178086) (w 0x139e02184e68e37 0x28c2392c0431925 0x10c66a472b8086 0x1cd62d88cb88e67))) (q (q (w 0x339a3a6c5b119e1 0x10c5d547678b62 0x1e760218a088f1f 0x275a3d0c5b11571) (w 0x10c4c747a78086 0x1eae021880a8f53 0x2922adc5b10ab5 0x10c14340a58086)) (q (w 0x1efe2d88a6a850f 0x3022312c5b10c49 0x16c42ee47c38b62 0xc562d883148bbb) (w 0x1ab2002c0430009 0x10c5af46ad8086 0x1d0e02187428fa7 0xf7a3f2cc6d00cd)))) (q (q (q (w 0x16c405c43df8b62 0x1fa60218d388173 0x6fa3fbc0431845 0x16c437341bf8086) (w 0x17de2d885f68dcf 0x1e42405c0431055 0x10c56f47918086 0x19be021866e9037)) (q (w 0x1af22e7c0430b9d 0x10c4f546bd8086 0x20ae0218a449047 0x254215bc2b700cd) (w 0x16c4425482d8b62 0x214602189b89097 0x2a122f9c5b10be5 0x10c1e548538086))) (q (q (w 0xb5e02182d68797 0x110238ec71d00cd 0x10c51144418086 0x21d60218bc290af) (w 0x368a448c0431611 0x10c59748b98086 0x21e04380669177 0xdfa308c0430c21)) (q (w 0x16c4212437f8086 0x23560218ba6884b 0x672136c04304d9 0x10c4f6419d8086) (w 0x23ae0218ba891d3 0x17c20c0c0430301 0x10c0d845f18086 0x9e602182788363))))) (q (q (q (q (w 0x22762d880431139 0xb6a46fc5b111bd 0x16c41fd42db8086 0x12f62d884bc87f7) (w 0x19a47dcb3500cd 0x10c5f7435f86be 0x1bf602186fc9217 0x1e4a48eccc500cd)) (q (w 0x10c11547938086 0x476021811c8457 0x2f520f0c04303c1 0x10c129491f8086) (w 0x97e021825e84a7 0xeca021c04306e9 0x117c03343758b62 0xece2d8852c80cf))) (q (q (w 0x117e098875d1039 0x4140d48135007d 0x6a614280c70012 0x23e447b81c103f5) (w 0x2a9c24783c4850b 0xdb21e2c2b31432 0x187412881a9018e 0x18fa0d4c2b31b5e)) (q (w 0x14d430783a90cc2 0x241443083d307fe 0x27242d58c1b0b52 0x346415282290b06) (w 0x26aa1b6c621120e 0x19d4483452d92be 0x59c439803d0656 0xfdc1478629120a)))) (q (q (q (w 0x7cc4fe80a11952 0x16c604d8095107a 0x4bc61582930f11 0xa4c3bc880e8cc3) (w 0x41c61581150372 0x1984107812f0412 0x198611187888413 0x243a3bcc2d1067d)) (q (w 0x88c169890906da 0xa4c3e38789067e 0x16c415882af002a 0x82404780a113fa) (w 0xee2104c90303e6 0x278430f436d8142 0x16c6708890c8773 0x2fc2439cdb1121d))) (q (q (w 0x55c3cc492d9a32 0x24ee52a8826926b 0xb1a4a0c46f1505 0x43426582d90abe) (w 0x157e2b685ce8997 0x28aa2e7c3d309f1 0x4a439c4943822e 0x4a651284f7041e)) (q (w 0x5121dcc3b90d45 0x25464368a2d1456 0x18124abc25d0f11 0x14046a849638486) (w 0x11d447e49758106 0x1b9c233497791de 0x17c51581c88dcf 0x2f820e4c1e50396)))))))) (q (q (q (q (q (q (w 0xa6c35141e58d62 0x23f444186c112f3 0x11ac01e497b97c2 0x205c33a8814930b) (w 0x1ae413083ca9313 0x263e5f0866d047e 0x26464868c8f1039 0x220c121829b0c09)) (q (w 0x266e31082a511fa 0x114422a85c1163a 0x11bc190846b007a 0x23d4280864d0ede) (w 0x23e447b850b0366 0x2dac5498083130e 0xa4c31082a511fa 0x115629b8c9888a3))) (q (q (w 0xa1400e8cf911ea 0x59c0d386a31106 0x23dc285829308a2 0x2f8436086b111f2) (w 0xa9447e8083130e 0xa1400e44518c42 0x220a4d1c167030e 0x115447a89a312f2)) (q (w 0x1ac447c88f702ce 0x20c4c38be10d82 0x25e631082a511fa 0x11444bc828f12f5) (w 0x26124bdc621054a 0x11bc22989858642 0x1404326876f0b82 0x2c840df49a7854a)))) (q (q (q (w 0x1ae405d82cf042e 0x173400e85db1172 0x65429a81af01be 0x269c47a85590a5e) (w 0x90c4bd802704f6 0x25e414788831336 0x261c549896b08a2 0x20c5b5861f0cda)) (q (w 0xa9428588fd17c2 0x23dc4788837113e 0x1a3a0cac62111f2 0x6e434e82c3059a) (w 0x1cbc1038179039e 0x23c441b820f032e 0xa945f0866d0486 0x188400e81670a3e))) (q (q (w 0x23c0f087c4837f 0x41c0c9812f13e2 0x188447c801d0642 0x2fc41085e48327) (w 0x16ec2e0843104c2 0x1e44399855d0386 0x23ac0df85990326 0x9c29785330a6a)) (q (w 0x189c351827f02ce 0x23dc41b889f0a16 0x90c0ca85fb11f2 0x20c5348be10d82) (w 0x18841528b6b1526 0x35d405f88208327 0x13ac2cc41bf8b82 0x1c2420841e18b36))))) (q (q (q (q (w 0x2fc228c77f01e6 0x17046ba81bf0862 0x96c0f0855d0b76 0x1e4439981c3037a) (w 0x2a4c0418a690486 0x10c422844eb96d6 0x16ec2e08d75037e 0x70c0de81e10aba)) (q (w 0x2a4c0418a690486 0x6fe27580bb16d6 0xb0c5da82d11595 0x20dc44f8627037e) (w 0x19b412185fb11ee 0xa9414a851f17c2 0x4d43e241bf8c42 0x18840df8bb50446))) (q (q (w 0x4cc4d98dc0837f 0x424061880d08c2 0x16642b8865d0cb2 0x20dc44f81f9008a) (w 0x29a4462871911e2 0x26b2084c3210106 0x1ae412d8109042e 0x19b4358816f1172)) (q (w 0x2f8436082830332 0x6e417382c28213 0x1e420e1c20f040e 0x157416182d10226) (w 0x5e46ba80030002 0x198c341869b0f0e 0x70c2cc85710cba 0x14d4084801d052a)))) (q (q (q (w 0x59c0cc852f0a66 0x147c0c981bf0506 0x23c441b850b0c4e 0x6542fd88f911ee) (w 0x2f8433686c10486 0x2dac549808314d2 0x37a000c621054a 0x366c2aa801d035e)) (q (w 0x185c30c853506d6 0x20c4c3819511ee 0x447a84fd0baa 0x18845b58a930486) (w 0x116401e4003854a 0x37e29a8a9d0a46 0xc8422c846d0079 0x2ec438541098806))) (q (q (w 0x5e601e8411189e 0x3bc3f58135100d 0x424291853902f2 0x21a406f861508de) (w 0x9fc53f80bf003a 0x10c400182930d46 0x140427e85c10baa 0x261c549800111ea)) (q (w 0x20c5b586c113b2 0x9d41218be1118a 0x23c444f88f3054a 0x188447c88f71142) (w 0x18ac3404001832a 0xacc3f582f10c66 0x13f42ea86170526 0x17ec47888370c4e)))))) (q (q (q (q (q (w 0x188447b82a50a02 0xbc464e833e8007 0x135a06fc08315aa 0x19941cb842f09a6) (w 0x73c33188ef1566 0xa1400e829d1b4e 0x11bc2ea8167158e 0xa4c30e8617051e)) (q (w 0x3184001823f01be 0x189c29a853b0a72 0x23e44788837113e 0x14040008883032a) (w 0x1ac40ab86d511ee 0xa945b58a9317c2 0x56c32540038c42 0x23ac0cb817681bf))) (q (q (w 0x1fac0e7863305e2 0xa4c15882b31b4e 0x59c01580df051e 0x261c0018c990a46) (w 0x55c28080830daa 0x23c441b82a50a3e 0x220c0ca88f911ee 0x2032001c6210002)) (q (w 0xb4400e8cb315ce 0x1e2419f88eb041e 0x304430786211142 0x369c14988f90a5e) (w 0xc47a8597055e 0x444182a50a16 0x72084c621032a 0x268c0c3896f172e)))) (q (q (q (w 0x220c47c82930212 0x188400188f50002 0x220c0f289a28213 0x188400188f50002) (w 0x44418109051e 0x1c6446240018c42 0x42609988148007 0x258a0bbc3eb1acd)) (q (w 0x5e63fa888f0532 0xe9a0c9c2431171 0x200c2378ab30992 0x200a0cac895110a) (w 0x65644281951282 0x223a0ccc3131b6d 0x13540f741af8ca6 0xe001804e837f))) (q (q (w 0x11bc449825d0a91 0xb3c5d68788809f 0x176c0ef85ff0dda 0x194c3a441c38bb2) (w 0x11bc442866507a6 0x7860f382e483bf 0x277a0f7cd711129 0x285c2e9420780f6)) (q (w 0x33c16142858dae 0xb96149870e819f 0x18fa208c29b078d 0xb8c1b583670b16) (w 0x57c2f5858315ce 0x187c121882886cf 0x26bc45988af0a02 0x33b4482436b8b1a))))) (q (w 0x2f8433286b1120e 0x83c114801d0766 0x18344a5875907a6 0x17b40ac827508de) (w 0xa9431f85d506d6 0x36b8b06 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980508762),(1,517963990832963606),(2,9150620989089882620001),(5,136903090692231),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,1425454),(15,1121523315976560841),(22,4169432588351825379375),(23,132502963167313),(24,138554572013615),(25,118761685377159),(28,100067437764751),(30,1753174),(33,31133418919791602167889937),(35,3367548648892260790728930442054176270729756678),(36,517972787932512298),(38,14362787926),(39,74961407522773702231875638),(43,11585537148774299090991),(44,1035928528602734689),(45,584376614251204040031361687691),(46,626472924403031012219519860930),(48,1139547611097399374),(50,8560329705974331457736),(51,616566985868173859837609050226),(54,9334975834338937225364),(55,1080992019110232231),(58,454635022720153215127120197213664087130129),(59,1414199006162493482),(60,75264524642109966758838415),(65,424),(66,10335953035),(67,968387731620257906),(69,335),(76,75264524642109967228846280),(79,113811735830663),(82,9150666050926625734753),(83,8523377664984039940300),(85,481935193277063238),(86,107212048482320),(87,127007553347719),(88,109412029908202684592807978),(92,75264524642086874934255731),(94,503638508511097500995821946896978467684418),(96,6368958896100940936211556945182760),(98,916177787583101432530488442964),(103,11585672236971910905883),(105,277330306866190676790396420130),(106,103367400792108542871592982),(107,936862531476611143),(108,3166841946426044148030950735741819418986127386),(109,1085481323139809415),(110,896275155826376783),(111,9335174029561080242357),(112,7969952807180618113160),(114,616563661211444419718603727052),(115,1360184397399375886),(117,960732748074441547984805347362),(118,544997683829080120),(120,1396163716931960851),(125,819741454247182390),(127,7895891077219287007257),(128,72846193301955953345216706),(132,126453568815132),(142,164713947582160565438961515220624677863458),(145,13960339595),(147,13651113095329869389879),(148,52895743920356707201941530),(150,1163291),(157,80273610948643),(162,873790146729820294),(163,873792345753075846),(164,873796743799586950),(165,124804368777350),(166,111234457600773039487164461),(167,18943669410322359421717350540001009698),(168,100617259786279),(169,14905419600110310195234),(170,8560329705974331482318),(171,413),(178,8412526041763293757582),(187,2292159902540046377448017102250018),(188,8855256894083368353814),(189,747804643539490373091471999016),(190,100616656707630),(192,68727060832348),(197,11677966449),(198,8523413684433464967302),(199,131953543487632),(200,1035927981128999046),(201,517972784711065626),(202,119309226704950),(204,136354006147224),(205,4243215057748501389391),(206,79171280109615),(210,75264524664630714949877934),(212,626472923480491126756916535411),(213,100949475338879192359165966),(215,8855256863844986380342),(216,544997683829014575),(217,9150666051479267647654),(218,128102769434758),(219,4026982425),(223,563016481593106461),(225,2454461274771536480859760590602274),(226,262473513392659557448776220682),(228,1941675),(229,11544125578),(230,11678343306),(232,6368961373795883989432396157427758),(236,100065826226204),(239,8707840583977417695286),(240,138551150149809),(241,11142914363603156328462),(242,303),(244,100608535552014),(245,1121528813870252205),(246,1794162),(247,138550679371830),(248,100953792421997814362005518),(252,3288653839),(253,1360149213027319846),(259,32342123342444149682331665),(260,1121496924274450528),(268,130873009199294453656182826),(274,2271877479334687806636249575604240),(277,1012672735236750122826550542370),(280,136905372786883),(285,52174227238944534280821267149520715782),(291,1630362445917470767),(292,4612231017211802509372),(293,100617462112370),(294,100617327632498),(295,100067639189650),(296,98968060182643),(297,4381532843919691729966204306448398),(299,75264524642109967228846253),(300,544997683828817945),(302,136351656902713),(303,14020966784803711983708),(305,1040433231030558895),(306,9335174030110903435433),(307,626472924402985975673557475504),(309,175932330213432),(310,4464548958985185861649),(312,12618090910408166268998),(313,981898531509198990),(316,4612231007314788442172),(320,1414230892335276058),(322,1445724207648178236),(323,235307769757722),(326,544997683829071928),(328,117269494288334069109948482),(334,101167352111273),(335,113648325319781065383968884),(338,2072690),(347,623997044324473744324581007474),(351,277330306792439746886575341625),(363,1711436585663029293),(365,123314123386406114666496025),(366,4103505916690493054526937070523963172245274690),(367,247614002861602096447494873094),(370,175934275969041),(372,626472924402904899882799308945),(373,777520040665260330118545809455),(374,1945599024791339022),(375,21475328048),(376,21475295280),(388,1116961435118608439),(389,14794739153262386675778),(394,69521278376644494291419251),(397,10470006845),(398,1035945575932190859),(401,1024048),(403,13208337187768711700553),(407,28913143082234421342762507590416400439),(408,114363102445713),(409,8855432564711244300430),(410,846849518089030855946956030024),(411,14352026303791855362054),(412,1121528813870399654),(413,571997215002192502084613578894),(414,62129386946608),(415,491576),(418,2434136767347830231678982132613144),(419,1040455773166362759),(420,7583793199),(421,1035941177416278150),(422,8486466158589753508040),(426,8855256894083166822423),(430,1504253408134668358),(431,9187564043225575850098),(432,172626144370714),(433,131957033328807),(434,1121528813870252208),(435,626472622171526557419170930803),(436,1116979029653635192),(437,626472924402994984520737202231),(438,1040456872678252719),(440,2028466290842674116885172300431366),(442,6937123890989139388337624120483895),(444,76473745672688416541237442),(447,3154452505),(448,156547503123621811077211596800599509188642),(449,827043686533867342118183862342),(453,66499000698578074529382538),(454,119860459298954),(456,12175256457150223441930),(461,21475229725),(463,2515288693821595278891962281033762),(464,113813212414094),(465,8523391177432659263695),(467,139100435464246),(468,132505983885488),(469,1121528813870227632),(470,175930249437201),(475,1504246261309063238),(476,63225677144102),(477,1504246261309063182),(478,1504246261309030414),(479,1504245711217672206),(480,66499000698579723998519450),(481,963870381386031127),(482,136903627563161),(483,21475328056),(484,132502896615563),(485,63779392602162),(491,8560329705972183736494),(492,96768432914478),(494,68725986951197),(495,100616455118963),(498,11745312913),(505,8412670175645416308881),(506,75264524642111064458494120),(507,101167351881842),(509,100617059098739),(510,136349710483484),(512,1080983221607956624),(514,792726998207307791),(516,1116971880478548015),(518,136354006221005),(520,175929981108279),(521,846853145309220565352855535686),(522,986406527102468231),(523,118211795902578),(525,120410819158130),(527,117112149532786),(528,571997215260460429914624344232),(530,5111783787106089120697293175537779),(531,571993285735001815661434486886),(532,981901281160478835),(534,34155844189827212159238173),(539,563003285842821168),(544,8043708243432174264408),(545,72846340947973834647601346),(546,75264524642103368145567896),(548,9150670554527931367533),(549,1035946125620830322),(550,563013732679901244),(554,108203325485551235583762470),(555,1035947225669755014),(557,1540279456911474758),(558,1540279456911474710),(559,136349710483504),(562,1134986279256989745),(572,9298239957333793882159),(574,1441214007192518703),(578,75264524556531677361733805),(580,26391433527334),(581,571996610391708742179544744038),(582,8412692696941886718105),(585,9187505488733100589209),(586,564566854351322172346376364171),(588,136354006220952),(589,819754099772031030),(596,1558296054712647754),(597,29319845736436971480891418),(598,1558330689396105298),(599,1558298803491651613),(600,1558295504352788506),(601,121510196109427),(602,1878064273109434418),(603,1630361895557480459),(606,69823804974949733793914995),(613,114860719424487788259270685),(617,123314123386407213708361757),(619,2515266406971510306941989988876316),(622,9335079443521531822237),(624,121510666248348),(626,563013731606028348),(627,871585959134056323021737304151),(628,1585333595798102089),(630,57491443542417847953778846112267059206),(631,12322888959833724805134),(633,175930250043417),(634,14020088512500852293692),(635,193520556802136),(636,193520556802128),(637,193520556769360),(641,194620672491619),(642,194621209362531),(643,108211921663782136115421222),(644,11142189231282564972561),(645,1859699),(661,8855364976076176875535),(662,111230326025496487155851281),(664,11585690271164783804463),(671,13208413748962376736809),(672,13282160193960348811304),(673,8892357580805304238225),(674,136905640812658),(676,563016481593032760),(677,1085494517749383337),(679,616566683452201953300887420982),(681,1099002567986659442),(683,986406528176316550),(684,9150666051479267508390),(685,846820507706404471567714803734),(687,4612194984015260409898),(697,119861197529289),(699,932341339932147846),(700,37783101318056363772248104),(701,1117027411990839411),(702,15235178610),(703,13429788193594314162220),(706,1035911484024758359),(707,103367400792108542938767439),(708,1116992773615460380),(709,132506722214096),(711,9150666051479267893455),(715,127008761110697),(716,1657386792527921200),(717,1657386792527724592),(718,1657386792259289136),(719,1022413333821800586),(721,1085497266461343889),(727,563012082338488349),(728,1117012562409136157),(729,1085481321462112365),(730,1693419987324829752),(731,1693419988130267224),(737,1597526),(738,96218408771726),(739,85768350162971),(740,16443400371),(741,1261583),(742,1693419988130267192),(743,193528073035868),(744,14698537099),(745,1711436585663037500),(750,981902930159394931),(752,13724918087124272185396),(753,307042983687456028022492430370),(754,13724936103172250435636),(755,1711436585662906428),(756,136905641074802),(757,1117027412326383731),(760,3579082724901046591502),(761,981904029939548275),(762,13872496542212319518776),(763,1135041810433212531),(764,1135043461982617780),(769,3579064711052628934726),(770,30790016974870),(771,9187564043225643262066),(772,66528238829624),(773,931039717331005828323848421448),(776,1441288232415084592),(783,420),(785,3355787290),(786,981902925864427635),(788,116010826260627),(789,15089945614031377539106),(791,1121528814205796553),(792,127005875036275),(793,21475270681),(794,8389492828),(795,9187523502580377649304),(797,132505044328562),(798,1044962122311065646),(800,1441218404903411729),(801,270242369075757070),(802,37783396492990289057349692),(803,8486322025807343861928),(804,68725987041360),(806,544997684231733304),(807,1855545175393804336),(808,8892393607397393727544),(809,62128917250127),(810,8486326528305513152627),(811,113811266027566),(812,14351864145614343323654),(813,8486466158039661658246),(814,14315123789751604543522),(815,100616455209075),(816,7583760401),(817,15089887040847405711394),(818,6510280784),(819,55497419007054343473973257905663180870),(820,616566985941785177053134708909),(821,8486326528305513226355),(822,3547451),(823,58830449360938),(824,76171477306276165937881288),(825,3350799),(826,517972787932479526),(827,6510313552),(828,3547409),(829,1040449725382910154),(830,3186967),(831,100949106403997718168084494),(833,3186971),(834,199017712181283),(835,3318043),(837,3514653),(838,1103483076057612403),(840,9187564043219535405148),(841,14794739135668052885538),(842,4026941466),(843,4462655056206179551408873255616652),(844,626472622171585122908306514120),(845,3186983),(847,58827899027503),(848,1121523315976298665),(849,1396179110161997862),(850,13960339651),(851,53332421509149),(852,13577366650333239713809),(853,1585329197751664719),(854,463901001343385614),(855,100617461899378),(856,3547439),(857,118761685901447),(858,111829881547431942942285874),(859,3394610777814605316125),(860,1414189110893363247),(861,59822521210098784730594229708680224808),(862,3948067152569081397327),(863,100059182391339),(864,3547447),(865,614054529363309102598229131288),(866,3350841),(867,136903694032953),(868,119852942090307),(869,13577312604388730871887),(870,206716307021912),(871,14497112150),(872,8389017642),(873,80273610948675),(876,3088705),(877,13429788193594314154028),(879,3547457),(880,3187043),(881,2028471242300489109506482273075206),(882,3187015),(883,569518312498405754068088193139),(884,3252597),(885,14942313105852063088706),(886,15052993570294320398402),(887,3318091),(888,125908511481958),(889,1135039612819472587),(890,3318099),(891,981898531508961418),(892,80273610948709),(894,2535598340524442603880710865821730),(896,113810862383150),(897,3481935),(898,3514703),(900,3187027),(902,1035908187906162790),(903,175925618925585),(904,3383639),(906,3449175),(907,4026875930),(908,3514711),(909,175925551767569),(910,136901480063090),(911,3383643),(912,3416411),(913,119861331747017),(914,106394622638973023098249308),(915,3514715),(916,571997215260460432665081200814),(917,270242369075724302),(919,96768768704678),(920,12765628834200420999194),(921,63225945579546),(922,69520023853918002194219123),(923,1080944184179867760),(925,702641815480746012),(927,188022327369750),(928,104576326629737570555781146),(929,50583642456090),(930,856720401243530424248489656346),(931,123314123386405015691821122),(933,893896075285153764909821575240),(934,1117027412192166003),(937,8412539555311223431340),(938,3416427),(939,15201202598604197003289),(941,491568),(942,393245),(943,117269494288329120636485649),(947,76171477202652686336131132),(949,846820506821127387566534443087),(950,544997684231667760),(951,13208413754460270772294),(952,1026938926433427591),(953,1040445325188653191),(954,7158129430352400441490),(955,9335169526511208628397),(956,458781),(960,80273610948714),(964,458800),(966,4464634536726706651192),(967,436899197540253725),(968,63225609928730),(969,32988570402842),(970,139101912785034),(971,175930249510960),(973,24294293571),(974,871585959134110393705593700449),(976,916151800548483175985420566578),(978,1135039611208826985),(979,66527433523256),(980,1711436585126035485),(981,3758481425),(982,68725987041368),(983,75264192600716640590872729),(984,100949254004974105169363023),(987,7261726632732959085979889155498082),(988,11585690253569443618842),(991,8486452634044760899699),(993,116010759012467),(997,1135039612819210412),(1001,1441288232415461424),(1006,75264524642109967430238414),(1007,1121528813870399686),(1010,118761685409906),(1012,1585320401255915597),(1019,1950159247186976782),(1023,96217737674904),(1024,8892204438074592379026),(1029,21475295261),(1037,11807033199946923212847),(1041,1585333595798208599),(1043,819735405792378934),(1045,106394770266968805148909648),(1046,9187460449436949430387),(1048,927821796849270862),(1049,1121528813870096557),(1050,963869287847886934),(1052,981864992377716826),(1054,80273610948704),(1056,1121528812863414441),(1057,4612194984015663063088),(1059,2454431560583041301546289728946210),(1061,916145150349553544317935140914),(1063,110024055992072573058146347),(1064,9298122869241979609168),(1065,9298086840444423774296),(1067,9150666037730405523548),(1069,1135006073687965820),(1072,126451555524704),(1073,5608458770086332391440),(1074,1116992772810154000),(1075,1441214006856900633),(1077,9335169526511208620205),(1078,11745312903),(1079,76171182054774996719763472),(1080,1134992874514653275),(1081,1135043455740772441),(1082,6107250717),(1083,76171514199764864320585902),(1084,1116978479696125980),(1088,203417369329699),(1096,7583793169),(1102,8486484122404553154610),(1109,13208697519719769235526),(1116,58827227914266),(1117,1010265462141132823407404638274),(1122,428),(1130,58827899002906),(1133,7261672156419722481872720093634607),(1134,9187527987483609186358),(1135,1666451723256750181),(1136,136901479940249),(1140,12987624847057311547472),(1141,7583760431),(1149,120411020517490),(1157,53332220174353),(1161,1035926881885814886),(1166,100616455217266),(1167,66526963753040),(1171,1080981568514555993),(1174,7342856270845740186177087183085664),(1178,381),(1181,968354193495605302),(1185,11745337483),(1187,747768377314694175176274599974),(1188,13429788191944845393964),(1189,626472924403067043765989015740),(1190,127008023109721),(1191,131953073455164),(1192,968370138360529042),(1193,1026942225639678146),(1194,4612194984015663063069),(1195,136351656902704),(1196,6442836011),(1197,136905573990457),(1198,9150566928848098377817),(1199,1117019159009239136),(1200,1117019161626460249),(1202,1117024659184681049),(1203,977399328853983289),(1204,55011438017770938809581622),(1205,3449209),(1206,1135039055814598703),(1207,3383599),(1208,8486150848334338334799),(1209,13892796551),(1210,517973337956999210),(1211,1117012560395837527),(1214,118211795869831),(1215,3383611),(1216,136347495137296),(1217,131955220938833),(1218,14496219207),(1219,3481959),(1220,8486204898674880069660),(1221,104581381537576550012780570),(1222,12282380345),(1223,517972786523054127),(1224,12766263877484558377042),(1225,9298140911128548212783),(1226,1135026963334791195),(1227,12282372265),(1228,11142297321521979711530),(1230,114856808282398596600119356),(1231,175929444204591),(1232,8855419025868775497821),(1233,91282754858511256247394394),(1234,131951865233469),(1236,1585329197751664657),(1237,1657386792259280913),(1238,1360145914559586318),(1239,136904701403248),(1240,15200662114420499546160),(1242,1396182408629731366),(1243,8486488679886492393677),(1246,132506722082992),(1247,109962371203209),(1248,14430118089),(1249,100952906816085069752877070),(1250,72846267160992591470190726),(1251,932341340536184971),(1252,1121528814205984944),(1253,1044962122311065775),(1254,1121523864993988761),(1256,871585955739585187585261838424),(1257,963850593868234838),(1258,6715258910908740976686),(1260,3514721),(1262,2072803),(1263,32342123342444149682331662),(1264,3449143),(1266,13429788193594314203180),(1267,3416379),(1268,13893132430),(1271,1134987379708313724),(1273,100617260753031),(1274,3481903),(1275,968374534997680271),(1276,100617461899411),(1277,100066094661648),(1279,981899081869263046),(1280,1121528812326477993),(1281,13355925639),(1282,7600842269375557877894),(1283,1135026963334570077),(1286,131944684052523),(1287,79171280052271),(1288,127005875388591),(1289,1117010367546597430),(1291,3416445),(1292,1121530462063755417),(1293,9150512881256066981969),(1294,136351656443961),(1296,14315123807345938333762),(1298,436899747295887408),(1299,120411020517523),(1300,873798942822842502),(1301,11745312907),(1302,1761475),(1303,13892968602),(1305,9150283194377475915866),(1306,1035948325248549011),(1307,2892111),(1308,21475860536),(1310,1121528812259319953),(1311,175929444237359),(1313,1040432130981970062),(1315,16912711741),(1316,1026938926433157255),(1317,126454307012669),(1320,15503745190),(1321,13208413754460270542886),(1322,968374534997622918),(1326,9150670557827942711496),(1328,8486466158589753491595),(1329,16711983288),(1330,132505715417264),(1332,3481969),(1334,138553096110173),(1335,131955691233424),(1337,1035927977571672118),(1339,3449203),(1340,175930250043445),(1341,833263249520951440),(1342,8043428987816060264527),(1344,69521278372141446366052486),(1345,68725987016733),(1347,1040455770549117063),(1348,9187577558973266985127),(1349,8120623152),(1350,2089335797133173826439968242941962),(1352,117112015798416),(1353,3416435),(1354,13577348635934797389872),(1355,1360145914492403726),(1356,136346555850807),(1357,115456841883737),(1358,1080992019110355112),(1359,13651153631026661179442),(1360,120406926213216),(1361,11879669898),(1362,13355924648408021327919),(1363,136901480038553),(1364,136349642858551),(1368,12618469225971206258775),(1369,6510313560),(1371,1135039061317763119),(1373,8892357580805304344770),(1374,113259965956124),(1375,8855256889684113629238),(1376,1085468127255666827),(1377,8892393606303452627088),(1378,1135026961186938955),(1379,63779392733266),(1380,941366128016760879),(1382,136352528539703),(1383,1666395090623021111),(1384,7158124910807975280774),(1386,3481963),(1387,1117024661197946937),(1388,576949579437753854169768378502),(1389,563012083009781840),(1390,1414193508939915290),(1392,66526963794000),(1393,9187577558973267247304),(1394,1085482423054205080),(1396,138554572120160),(1397,1117024662808625240),(1399,53330005327897),(1400,6442647568),(1401,118761685573767),(1402,14429134919),(1403,136349643120727),(1404,175930250043447),(1405,131953073455153),(1406,131951059410991),(1407,14020088508102268911676),(1409,3449191),(1410,1035928531555958918),(1411,1040449725315760270),(1413,118211594215559),(1414,1026942225505468620),(1415,6509953053),(1416,614090803521155593099473961007),(1417,936862535503896711),(1418,14430126281),(1420,9298140911124588765262),(1421,118211594543239),(1423,14315123789751940145186),(1427,113813011087535),(1428,986394982230483078),(1429,9298140877039728304144),(1430,136353804386393),(1432,7896134288640320413774),(1433,824239005419749462),(1436,101167352160403),(1437,8855419053355559501905),(1438,1135039612819472588),(1439,436899197539975197),(1440,104580127104908852632109134),(1441,916185041101089603360561643547),(1442,13356005721448725102666),(1443,117657945587801),(1444,132505110650929),(1445,113650834045464184061886489),(1446,127008023134415),(1448,995410430440046736),(1449,13577312604388663763017),(1452,1085494518957400233),(1454,1035925232752582790),(1457,8855473096552094556231),(1460,1589833894407364634),(1461,416),(1462,347),(1463,96768768655499),(1465,114363102478471),(1466,481935743771099215),(1467,1585329197751697487),(1468,1044962122311327951),(1469,517964540790104093),(1470,12322906976431257542670),(1471,1121523315976364201),(1472,113260167282749),(1473,1040455772629491847),(1474,1121530463808970968),(1475,113254932537387),(1477,21475860528),(1478,1135007167763120182),(1480,14905419600110645796898),(1481,1121530461929537689),(1484,73752592536779443454320793),(1485,3154354193),(1486,1360145914492231694),(1487,94909975115774104653725743),(1488,1121528814205984976),(1490,12323397936965327913039),(1497,8892393607397393498168),(1499,119857237680263),(1500,12322888955985366491143),(1502,13893132463),(1503,12281389107),(1504,59485062437019639940397353020015870024),(1506,986402681496641678),(1508,702645112874147868),(1509,1135039612752437449),(1510,9298280541962477576307),(1511,1612345298024603689),(1512,131951127035928),(1513,11807033183451094679607),(1515,12618009843415447429145),(1516,1135044011469701289),(1517,1666466560019808338),(1518,138549002207256),(1519,8486484172436829233322),(1520,432),(1521,614091105974070521880817033358),(1522,534850550051423518200243028102),(1523,1121514518809747640),(1524,1121523865060548665),(1525,14497275987),(1526,66526963761232),(1528,109417084915127452049342538),(1532,1085463728873414798),(1533,1630361895557636173),(1534,1085463729074946190),(1537,12282282041),(1538,1121530462130856089),(1539,14698045582),(1541,1121523315976626377),(1542,120408738070582),(1543,122105197364106410166902818),(1545,1085494518957547718),(1548,132506990485703),(1549,132506990485680),(1550,114363102478351),(1551,96218408665226),(1552,127008090284239),(1554,100063880560694),(1556,127008090284167),(1557,101167351947411),(1559,1085463728604979342),(1560,1121528813870317752),(1561,111225787599529900205940815),(1566,10215804678950112822160356924273177021203743819307332139276236253135757384),(1569,136904701567177),(1570,136901546647641),(1572,563012083009732650),(1575,9187505488733838868674),(1576,136903627759817),(1577,1044962122311000233),(1579,8389533743),(1580,6457112607209724887118),(1582,4612231017210124402713),(1584,1139547610493149365),(1585,2535548817784198423396314847182882),(1587,911193692718559914615343013959),(1588,114363102445743),(1589,8486479672687237652682),(1591,8855364996965891448886),(1592,9187564043225576104141),(1594,9335174029561080512725),(1596,1630427866859126826),(1599,921139219441970303187357958226),(1600,623997044324460250020454170818),(1601,119311374590104),(1604,1121523865061097589),(1605,1396179110161997846),(1606,9150670557827942441133),(1608,100949106403997718168330257),(1612,13208386729564038815782),(1613,128106460790951),(1615,8486322025256245641350),(1616,9298086833846011830353),(1617,1035946125889749126),(1620,127005942538415),(1621,1040455773166624934),(1629,16175112368),(1630,9298194954321929101383),(1632,66528037232687),(1633,614091105974070521880817033383),(1635,569518312424582741825109966982),(1639,9298276032309361516649),(1641,1121530463808970936),(1643,132505044328583),(1644,7158165463547801387146),(1646,136904768413877),(1649,9150404814659709632569),(1650,932346290217803914),(1653,188030850195478),(1654,11142315362309238030383),(1655,13355924648408021327914),(1657,62871780364736984255660168),(1660,74962256293718160435437736),(1661,1026919682631073959),(1662,13892706350),(1663,9150404784419448447030),(1664,108203325485551235583762502),(1666,96768164479022),(1668,114363102224523),(1669,1121521114201645228),(1670,16913219699),(1673,927840490828922958),(1674,75264524642109965081100456),(1678,8597218666330316988586),(1680,11437499296285676986415),(1682,1085495067438088337),(1685,123314123386405014953541657),(1689,16711983320),(1691,132502896590993),(1693,122408351372412926619615298),(1694,1441218407722090521),(1696,123315045737123898500644930),(1697,100617193644201),(1699,2434178864865948503441732438204450),(1700,13208332681419566997542),(1701,1080977168656080974),(1702,10847144907794660253719),(1703,411078048925814595148352666896638757109794),(1705,932341891634380939),(1706,8523413693231168536719),(1707,123616354661145993307029538),(1708,11142090152090762821673),(1710,9335174030110903435477),(1711,11142518046831921004558),(1714,8486470661088258408595),(1722,921139219441970303187357696050),(1723,10884029392041627942946),(1724,96768768688143),(1725,297137347494716231541116469282),(1726,13651108582384393183287),(1729,411078048925822023393198867443441444667426),(1733,9187559539076192723097),(1736,4125806661722910743014263376384913609589063714),(1737,594245071879327059109264850984),(1738,1135026959979126877),(1739,14942272563556993163270),(1740,1026919682966642856),(1741,108203104088588605979025455),(1743,136347495292971),(1744,131948911910955),(1746,12765709902292852555850),(1747,981883686357368922),(1750,1040455772025577647),(1752,9298275989428407902297),(1753,9298275991627162722397),(1754,9298086840441269624910),(1756,9298239962829606887517),(1758,9298122867041077305433),(1761,8486470663288825249975),(1764,12765664862997775466522),(1765,138546786983979),(1767,7158165463545855164462),(1771,1035937327380496551),(1774,139098422198296),(1775,7969952822573982228616),(1780,8855328947281171587153),(1783,8523269561548874596490),(1785,9150512881256066572303),(1789,571997215260455925765106925736),(1790,1035947771532460059),(1791,1135024762164027481),(1792,96768433111086),(1795,76170370064718250629636177),(1802,13208620921142909927527),(1805,5608467799828595679289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400306 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22721d9c9c10dcd 0x9d41d9804d0486 0x8a468a43b38762 0x236a228c1591392) (w 0x14d4026801d024e 0x2c0c53b86e70452 0x187c31785ab0b4e 0x1841d884510766)) (q (w 0x17542f6850b06d6 0x160c15282750c7e 0x22ba1b5c62105c6 0xa4c45488b3065e) (w 0x16ac30c84dd0452 0x5842c686390c5e 0xa940f586c90bf6 0xdac26080610b06))) (q (q (w 0x11ac026432f8c42 0x241405587b10642 0x19dc38188ef120e 0xece03084c10106) (w 0xf4c1d986391709 0xdac3108275065e 0x254c33b88a4865f 0x22921d9c4c107a6)) (q (w 0x1c541ba44599566 0x124c026861f1566 0xcbc2378459189e 0xa941b584c109be) (w 0xcbe310816104ea 0x17ac31f84c108b1 0x160c0af846f06ce 0x31621b3c32f05c6)))) (q (q (q (w 0x29440c6840b16ea 0x5c45088b30d9e 0x9d400682fd0026 0x3064609436b8c42) (w 0x13041b584dc86eb 0x142c1ba836702c2 0x90c1e5436b8b06 0xdac31f85d50816)) (q (w 0x1e321bac58305c6 0x19441e988ef08ea 0x175431083750536 0x160c171836b0c7e) (w 0xdd4233804c86eb 0x15ec21f836704ea 0xdac31f832f02be 0xf2a1bac58305c6))) (q (q (w 0x90c233804d0816 0x15ec21f837511fa 0x9d41b5863f0baa 0xb8c2c1862102be) (w 0x24ba171c367065e 0x1ac43088a8b19da 0x741078be10dbe 0x9d4171886b0eee)) (q (w 0x18fa171c2a5065e 0x57c2bd831f0752 0xcbe2c18c1b02c2 0x30a40da8ddf08cd) (w 0x3240da810486cf 0x119c61483670852 0x1b7c332826a820b 0xf4c082846f17c2))))) (q (q (q (q (w 0x160c3bb85ab0b52 0x9d415c82e30c42 0x6d6152815f02b2 0x2f8436f844104d5) (w 0x11bc4a98a5d0746 0x280c5f2436789c2 0x10f421480c90966 0x13841b3846708d6)) (q (w 0x28b40da81e70c7e 0x160c0b081350e9a 0xae415282e30c42 0x3260ac827502be) (w 0xf4c4058bb31039 0x6d65f086df0cca 0x114c0f3c99111f9 0x9ac64581b508ea))) (q (q (w 0x2dac36f86c10e42 0x160c13a804d17c2 0x32415282e30c42 0xb2c5b484fa8193) (w 0xf4c082832f08de 0xdb42d585a91522 0x160c0b08229191a 0x57c15c82a50c42)) (q (w 0x720dac15904ea 0x6d615281b50326 0x414197c46f0cc9 0x32342d585a907a6) (w 0xae415285830452 0x28a082c15902be 0x7f4210820f00b6 0x1ab416586b11bfa)))) (q (q (q (w 0x740e0869f17c2 0x4bc0388625020a 0x57c09a81b5020e 0x18842c1816102b2) (w 0x90c566850b05c6 0x2a6413a8a1d054a 0x8540fe405b8192 0x21942e58b9c8147)) (q (w 0x41c5f081350d62 0x41612182751172 0x19dc48f85b11039 0x7411485ab07a6) (w 0x2a6402d804d020a 0x160c13a80c9143a 0x16e15282e30c42 0x255a064c7791011))) (q (q (w 0x255a082c275041e 0x14cc19083bd03f2 0x1a8c041870302ce 0x1b0413a825d0a16) (w 0x3220dac3d317c2 0x1ddc2d581b515ca 0xa941718583020a 0x16e13a805b04ba)) (q (w 0x1cca082c1c71aa5 0x23dc40b810d05a2 0x6d615282e30c42 0x14041688cef1019) (w 0x19b456a8dfd0586 0x90c5f080830f22 0x18341d9863e83f3 0x19a40dc81f900c2)))))) (q (q (q (q (q (w 0x18840b081590c8e 0x142c02d845105c6 0x16ac0da8275054a 0x366a0fcc5830b52) (w 0x64c30f8dfd1606 0x16a429a81f9003a 0x16c22882e30c42 0x9d42c182a50a16)) (q (w 0x5c424441f9836a 0x740c981c11bfa 0x18840fc820f0452 0x142c02d845105c6) (w 0x6d413a8583054a 0x1d4435d8d7480b7 0xa5c34986630f06 0x171c47741b5852a))) (q (q (w 0x1b744ec84f883f3 0x9fc6a6827c8573 0x16041f885aa84ff 0xd9e1498a3885c7) (w 0x10321b5cc5710b9 0xdd61f888770cf6 0x125425f811b104d 0x142c1ba89b708c6)) (q (w 0xe141f8810116e6 0x21f4189831909b6 0x16da080c1951112 0x313c4498cff0f4a) (w 0x189c237888910fa 0x12208dc61f12d6 0x46c635836f0d7e 0x7cc080888d1116)))) (q (q (q (w 0x1d3c30541018c4e 0x16dc1ac86eb0237 0x19941cb84cd12d6 0x224c67f8ab30c3e) (w 0x21ec443851f10ee 0x223c313888508de 0xf4c33243758a16 0x223c1ba8101070b)) (q (w 0x4060f9888508de 0xe16442846f0709 0x65433283ef13f5 0x1eda1d1c46f110a) (w 0x151c46e8a730142 0x223c080885d167a 0x2c0c1c2887f0746 0x1eb444186270c3e))) (q (q (w 0x6521d1c46f110a 0x19941f187bb0266 0xe8e1d1888508de 0x1dac2c3840709ad) (w 0x1f7443d88871116 0xf841ed888f0a16 0x654092846f0762 0x1342498397110a)) (q (w 0xea6444887d189e 0x126c14985ef19a5 0x83c1eb8c5305e2 0xd940f585470a16) (w 0x22540ab86d5070a 0x2ac44ff43b38746 0xe141d986210002 0x21f44448c4f009a))))) (q (q (q (q (w 0xe8c1d4887f112a 0x2acc332861f0e2a 0x3921d9c46f110a 0x2b1a1dec889093e) (w 0xc9a210c4070872 0x108426b832786b2 0xecc44583bd14e6 0x1341d183a910fe)) (q (w 0x21f443d8887189e 0xe140ca81251112 0x11bc3328ab3072e 0x187c5818715110a) (w 0x95416b88468747 0x33fc2a485bb0b6e 0x29cc210832709ae 0x21ec41288871116))) (q (q (w 0x2acc1cb8195024a 0x25ac442846f0cca 0x285c30f8a771606 0x956446889316d6) (w 0x1d3c3058c630491 0x16dc1ac81a30dd6 0x221c2668cff0a92 0x2214237887b104a)) (q (w 0xcd2124c893072e 0x29c02682d78816 0xea624f851f10fe 0x15040d081a30f11) (w 0x2afa1d9c51f07c2 0x1ca410180930b56 0x19ec6558427074a 0x21f443f82d7009a)))) (q (q (q (w 0xc4c1e9851f1112 0x1afc0bd43bd8632 0x224c42e87a7054e 0x16ac5d0820f045e) (w 0xecc44787bb0b02 0x1d3c1de83e107c6 0x225437586e50d36 0x221c26384c30522)) (q (w 0x1c5428f850b10f6 0x19941cb83d30c3e 0x1ac423788851566 0x33fc08d417b97c2) (w 0x224c43d88871a76 0x29e31080a68237 0x10e4217874b0c15 0x288437283a88767))) (q (q (w 0x29c02683b309ae 0xe144b58715072e 0x189c559861f0cca 0x21ec443851f08de) (w 0x21fc4428195024a 0x25ac08d43a98b1a 0xea444a8ab30c3e 0x221428f846f0b1a)) (q (w 0x924446411b9126 0x11bc3328ab30a3e 0xe8c30f896b110a 0x1eec09b84988753) (w 0x223c0ca866507de 0xcc21d9c46f110a 0xfbc3dd83b30682 0x11bc33283850746))))))) (q (q (q (q (q (q (w 0xcc6447887f110a 0x29c0268271074d 0x1c5444a811b06a2 0xe141d183a90662) (w 0x11bc43f861f0cca 0x43c16440a7910a 0x54c07a81bd048a 0x223414886eb0cfa)) (q (w 0xc138802906a2 0xa9c151848d009a 0x2094443825d0552 0x1994444887d10f6) (w 0x187c38a84c50986 0xe8c4498b6b13ce 0x220c23788851566 0x18241ac81c28237))) (q (q (w 0x2094443811b0f4e 0x224c262866510f6 0x11bc4428ab30746 0xd6426b411b9106) (w 0x13c12e85f50f4e 0x654092887b110e 0x19941cb861f12d6 0x224c23788851566)) (q (w 0x127c444887d091a 0x952027c3a30236 0x4dc3dd83e3014e 0x654027804d0932) (w 0x11bc332811b093e 0x1792027c3a3110a 0x43c2de869504c2 0x19f407a80a7848a)))) (q (q (q (w 0xd443758a210f0a 0x102c13884c30052 0x1c543328ab30006 0x3e41d3861f14ee) (w 0x13420684970bf6 0x221443d888708de 0x22541c783190626 0x4dc0ca4003809e)) (q (w 0x1a62014c04f0332 0xfb4447887f02f6 0xa43dd83ef07c6 0x2214444846f0cca) (w 0x2f2014c04f0626 0xfb42618a770942 0x1994559861f0cde 0x223443d888714e6))) (q (q (w 0x13ec51b89c2817b 0x122c43f83e300f6 0x142c35f80bd0a3e 0x17ec1c7831910ba) (w 0x126c11981de817b 0xba42c0894b05c2 0x221443e83e1111e 0x13c0ca84df0626)) (q (w 0xb8424d40f587a6 0xba42c0894b147a 0x43e26f831310fa 0x1afc0bd8a730cdd) (w 0x2174027836f111a 0x223435f89748237 0x19ec1d7888b0ad6 0x43c44783eb0236))))) (q (q (q (q (w 0x1a41e980f510fe 0xa423780bd0f76 0x137c0018c0d1106 0x13c42e8895032a) (w 0x22142378665110a 0x31428082488007 0x16dc1ac830b0e16 0x221c332889312d6)) (q (w 0x187c53b887b071e 0x1eb467f8ab3099a 0x1034227846f110a 0xa6001888d009e) (w 0x29ca034c36b0005 0x2f6034800306ea 0x22341ba8c3d1115 0x29dc58180290bf6))) (q (q (w 0x2f45b587550c3e 0xc2c3858d3b0e9e 0x1a4080887f07b6 0x19943d6888310ba) (w 0x11bc55984cd110e 0x13c1c78003110a 0x242c3dd400390f6 0x11bc3b8887f0266)) (q (w 0x65400188851112 0x19944ea812e8053 0xc0f9888508de 0xe0ca802901f6) (w 0x6540018131092d 0xe02783190626 0xa618b851900c9 0x13e43f81af1109)))) (q (q (q (w 0x1fb43f584c916f5 0x29dc30f40698fb2 0x3d61678d90817b 0x2322014c5170051) (w 0x218c3e341019662 0x46e15487aa821f 0xfd209bc07b0fed 0x8a46188b8504de)) (q (w 0x342c6fd417b845a 0xa601482b1055e 0x26604c87dd1799 0x25d20cac93515fd) (w 0x83c3ad41af8ada 0x32ea0efccbb0387 0xcfa124c323041e 0x92442d42558526))) (q (q (w 0x9260b1816102ba 0x13042c583d30ced 0x14740ef82cb0c7e 0x924481851b0a32) (w 0x92614d828c83bf 0x272c130c3fb0149 0x77c48185190a2e 0xa360bb867684df)) (q (w 0x1bc449183211a01 0x11bc4668d3308d6 0x2c0c4818ab316ee 0xb860ef891b0c3e) (w 0xdbc05081330665 0x102c5ba84a9119a 0x1cb426082e1106a 0x204c5b5872102ae)))))) (q (q (q (q (q (w 0x574453883f085a 0x77c48d816102c6 0x338a170c9030a1a 0xf1c1498a6304de) (w 0x1b54170863f0596 0x57428d851d02ae 0x4152816102c6 0x1d0a137c1df122e)) (q (w 0xdf432c8d97081e 0x5ac337865d02a6 0x130401189130a02 0x59c31f89ad0a5e) (w 0xb2c16682cf0d62 0x7043ad8be10912 0x245c137801d042e 0x147428b82a50002))) (q (q (w 0x20fc28d85190a1a 0x5840b1815d114e 0x3502011c1df1236 0x14342b6822b16a6) (w 0x88448188a7107e 0x2e2c48b81df1236 0x77c48d89030302 0x5840ae802310b6)) (q (w 0x55c36a876902c6 0x58c0b0815d1226 0x77c0c5891a84df 0x58c0ae802310b6) (w 0x185c671418b82c2 0x2f84360827d0526 0x58c0b0815d0a3a 0x145c28c852f02ce)))) (q (q (q (w 0x272c44482431112 0x9bc28c85170316 0x131c0f688f28317 0x77c48d8903032a) (w 0x574011885b05a6 0x245c0c5816102c6 0x57615989cc8047 0xbba0b0c59719f1)) (q (w 0x37fc4a2416395f6 0x1f1c59584f88317 0x9be139820c83bf 0x9f653681331655) (w 0x17342da85d70315 0xba6011831e85c3 0x123218bc0231389 0x8c00a431f8046))) (q (q (w 0x460118010802b 0x313a198c0231901 0x8c24943598046 0xdd6011877086d7) (w 0x2aea1c2c0231491 0x8c66143a38046 0xebe0118b0c8753 0x150a1d9c0230d31)) (q (w 0x8c0b243bd8046 0x39601180e482cb 0xfca206c0231b31 0x8c3a943f38046) (w 0x10a60118cfa881f 0x110a02ec02300b9 0x8c19d443d8046 0x109601184248677))))) (q (q (q (q (w 0x2f8a1fac02307e9 0x8c033443f8046 0xdb6011836c80cf 0x351a011c02302f5) (w 0x65419f875b0872 0x704337417b889a 0x65617d82f7003a 0x19ec2d583a5063d)) (q (w 0x35e41df44439842 0x231433787050372 0x114617d82f705ea 0x15ac5458ba11179) (w 0xedc3cd845387a6 0x23145b587050eaa 0x114410782f705ea 0x1e6c0fb845288a3))) (q (q (w 0x1c143aa83bf076e 0xbd44628b6b0cde 0x114400e82fb05ee 0xd6461041f7912e) (w 0x2012229cc7108a3 0x41c0988add05a2 0x1cfc07787e3145e 0x1df43bd866d0e32)) (q (w 0xbe417d82430b82 0x22f41e9806688b3 0x132423a84ab08de 0x2014451889f0f1e) (w 0x4c40c4817f1652 0x28bc3f181070b8a 0xbe417982f701de 0x7dc0ca80a108b2)))) (q (q (q (w 0x624594889e80cf 0xbdc08385c50962 0x1c8451782f905e6 0x284033873f0e26) (w 0x226a033c1f7032a 0x7dc0ca806706da 0xbe417d8ace80cf 0x19e03388b082ff)) (q (w 0x62617c82f71b49 0x20a05ec0bd02fd 0x2734675417f930e 0x14a4291827b0a6a) (w 0x22f43f1861f1606 0xbec17a829b0532 0xbc41498067115a 0x83c5f086df0e2a))) (q (q (w 0x2c0c29185350b52 0x158c2b582f50c3e 0x22c417d808315aa 0x19e17b8067115a) (w 0x2b545a282a51181 0xbdc05e88b10106 0x19e03388b505f6 0x97a05ec1030575)) (q (w 0x2db40c4410388de 0x7b444f82a51182 0x3f417841899146 0x19e436f82230152) (w 0xbdc17a83bf0e0e 0x1ba42f285be8153 0x15fc3b086330582 0x12c43cd856903aa)))))))) (q (q (q (q (q (q (q (w 0xc1417d82f7113e 0x189c0c4830705f2 0x1b7c05486211162 0x2a4c3aa87210e0e) (w 0xbdc17a83bf0dfe 0x217c10a82528153 0x227c21186d31456 0xcc05488c1098e)) (q (w 0x17c4301846f08ce 0x1f8c09987bd07c6 0xbd4097813100e2 0x2a6033887b05ee) (w 0x2c2c01a85f308d5 0x45c08a865f0da6 0x19c43d81890232 0xf8c241860281fb))) (q (q (w 0x1f8c17b82f50152 0x3f409987bd0262 0x217c10a81e88153 0x1c405488970142) (w 0x3f409987bd025e 0x116a054c06710f6 0x23143f1871908ee 0x226c17c82f50262)) (q (w 0x12d45b540a98152 0x2a605488a281fb 0x62417c82fb01f9 0xa4c3bc40fd8472) (w 0x2a440280fd0516 0xefa033c06710f6 0x22409740a98116 0x2acc703893e8113)))) (q (q (q (w 0x55c39684fb0f5a 0x249c1f7810e81fb 0x55c39680fd1056 0x626099881e81fb) (w 0x22520cac0670519 0x84c2f141d59516 0x28120f4c1db042e 0x45400780090266)) (q (w 0x223c57c893c83ef 0x2b5c19f4253927e 0x9ee0ab86d5147e 0x19c03f807d0cb1) (w 0xb6c1bf866280fb 0x1fd4426891900ce 0xa3616782cd1212 0x14f429183530b6d))) (q (q (w 0x12a427883b68577 0xbce09a89828583 0x4f40a18d491089 0xbde2c288e285eb) (w 0x214442983e3021d 0xbee48f88d685f3 0x9aa182c47709f5 0xb6432243078552)) (q (w 0xd4c055436d89aa 0xefe03384f10522 0x163a22cc1330fa1 0xcfa22dcc21091e) (w 0x188449f4461934a 0xf1c0cf80c088c7 0x30636f866d05de 0x24244c183dd08c5))))) (q (q (q (q (w 0x118e09881351032 0x2424493890b0fa1 0x742a78cf88917 0x24fc2cb86d11b42) (w 0x289c28f80010a16 0x7b424f8275146a 0x7944d6448d8472 0x24cc2e58a9683cb)) (q (w 0x124e08f808313ea 0x124c0b383670511 0x449f86d10472 0x1b5400e8da1093e) (w 0x1b4449f428982ae 0xa2444782430c42 0xd9e0f6801d1b42 0xd9e1b3811f145d))) (q (q (w 0x118a249c5011265 0x7dc230446386ce 0x28d41458a110526 0xc12246c367091a) (w 0xa241f289091306 0xd9c08f848d11ce 0x118c3fa81570e5a 0xf962378ba48513)) (q (w 0x260c1aa890b11ce 0x4cc0bc87d11212 0x5e6462870511a6 0xd5657e82990f11) (w 0xa6440581791031 0x118c3fa8289111e 0xd9c08f81570daa 0x1a2406c417983da)))) (q (q (q (w 0x4c44d281628513 0x58e0ab86d5026a 0x24244c189a10ced 0x5e451781350262) (w 0x2684484416382c6 0xd9e0b1811502f2 0x118458782890d4d 0x24244d28ab302ae)) (q (w 0x41c08a881906ce 0x23e448c884d02c6 0x24720b1c06702f2 0xae451c4289830e) (w 0x2efc34a42b9898e 0x118e086880b06cf 0x55c36a8819134a 0x7403887f6891b))) (q (q (w 0x4cc517812f15f6 0x23e45f0848d022a 0xa64405449582f2 0x55c36a8819092f) (w 0x58c3fa8495111e 0x7409983548933 0x223c24c8115145e 0xd560b187f5092a)) (q (w 0x234c0b181330915 0xf94332448b86aa 0x122c09989831212 0x234c08a88c50e0a) (w 0x23e4246835586aa 0x1b5424b43e582f2 0x20640b187f502ae 0x58e1f2888f06aa)))))) (q (q (q (q (q (w 0x135a16ec06705b9 0x19c185435580ce 0xf9603386ea8617 0x1bb2245c0671441) (w 0x19c32c448d80ce 0xe060338380892b 0x211a24bc0671519 0x19c0a7449980ce)) (q (w 0x12860338d3a829f 0x3502023c067008d 0x19c26944a980ce 0x12c60338d968957) (w 0x34aa216c0670859 0x19c1a244b380ce 0x12d60338746868b 0x5da269c0670ebd))) (q (q (w 0x19c06c417780ce 0x135e03388ba81b3 0xafa16dc06705b5 0x19c08e42bf80ce) (w 0x8ee033823a823b 0xafa033c0670521 0x17cc5a642918a22 0x91445c42bf9842)) (q (w 0x13761fd801c89b7 0x1fb226fc2150645 0x350c11b4307860e 0x5660ac8190846f) (w 0x223c44689691129 0x2dbc64d87ca89c3 0x223457c893689d7 0x1ea440744f19272)))) (q (q (q (w 0x385227ecae9121e 0x143630e828f0a6a 0x145e3268af514a5 0x622284c2150a11) (w 0x5fc64c418990ea 0x23b46de804282ff 0x10e47687fb01de 0x86c10f8d570969)) (q (w 0x1d741b9833f0cca 0xf8c42c89251272 0x207c19583b7148e 0x23b41f180430262) (w 0x48466c40438116 0x36f409782b3180e 0x2b1448f8665128a 0x7403888ed1186))) (q (q (w 0x22c64884ef076e 0x23b41958043112a 0x1d7440f404387c6 0x230c3ba408b822e) (w 0x22a007c05f001e 0x112a007c00f041e 0xdec25b405f810e 0x3be09887f48117)) (q (w 0x12e161804b0589 0xb3c4c38a770369 0x20c30f87890a02 0x24cc54583230eb6) (w 0x1972162c84d1232 0x2843e0437b892a 0x157c4d740a1811e 0x93c41885530bf2))))) (q (q (q (q (w 0x20e4102815f13d2 0x63429981cb0f02 0x6e415281ed13de 0xc4417e83010296) (w 0x4b43c8415f828e 0x14cc10281b9025b 0x6340a5814705fa 0x51c17e814b04ea)) (q (w 0x8166d681cc831b 0xbf40a5818d10fa 0x8140af418d828e 0x51c17e814b031a) (w 0x7345de814682bf 0x307a0c6c1471132 0x73413a81cb02b2 0x76c060415982be))) (q (q (w 0x131c16983230c6a 0x6e40ac82a513de 0x1c441c8be10df2 0x29a0acc147114a) (w 0xed41b887850c92 0x11cc23882c107ca 0x8441e87e908ea 0xcac0cd840b01aa)) (q (w 0x1be409d8a5513a6 0x231439387190e0a 0x209a010c61f14ee 0x55c3968021025a) (w 0x1c340c681b902b2 0x8641c807102be 0x14040b38d490b85 0x20c3c08c1f130e)))) (q (q (q (w 0x1c4386818d03da 0x51c0af81cd0042 0x1c5c16c873a8043 0x138a053c1070232) (w 0x22dc25f8ac30266 0x2a8c4f781af014e 0x7b40e486210f02 0xec418783110372)) (q (w 0xbfc180870d031a 0x2a2053c14702be 0xddc45940a98656 0x20e401085c30152) (w 0x1c340c68147014e 0x35ea010c01702be 0x1aac12d80a786b6 0x1b5439682ef05e2))) (q (q (w 0x35629085ba8153 0x4b61d583591709 0x2e62a380b90f95 0x19da09dc2631951) (w 0x1c141ea83bb0726 0x8cc2a54147918a 0x166c0ee80a882b3 0x65c112418d8b3a)) (q (w 0x2a2c4da82cd059e 0x12840a941af8822 0x7960f28906839b 0x81623585f308d9) (w 0x1032119cc1f0039 0x82e105820d035a 0xba2127ca470e65 0x72131ca2d162a))))))) (q (q (q (q (q (q (w 0xc244a242c19a6e 0xc26049801c8603 0x72187c6630919 0x194c3fa4311845e) (w 0x273423789670fce 0x307a1adc2930c3a 0xce0038af30066 0xbe332802f0f4d)) (q (w 0x131435183e5181d 0x175c49c862111ee 0x1b0448a88490bb6 0xdc623d847f17c2) (w 0x31435185210a05 0x1bd41f2873d098a 0x16f2062c1530cc6 0x684062823d17d6))) (q (q (w 0x245442483710b9a 0x2dac54981570f16 0x11fc2378be10d82 0x75c23a88e508f6) (w 0x16542d68932818b 0xf4c10785cd0a6a 0x5c46108928847b 0xfa41ea822511a2)) (q (w 0x6541dc8197023a 0x19dc11e85fd0bb6 0x239419f81d7018a 0x212423a847b0c22) (w 0x1e2c36a8275122a 0x31623785fb02ae 0x7208ec19f1ab1 0x4cc4c141958452)))) (q (q (q (w 0x8a616981b683af 0xbba11ec2cf1b05 0x18b419f4371859e 0xed61548ab30c12) (w 0xd4416b86e500cd 0x2acc332871904e2 0x83c1b24067918a 0x1c24245427187a6)) (q (w 0xd7426683db0826 0x2acc33287150e06 0x7216bc61f0106 0x280400e435197fa) (w 0x74617381d0876f 0x29f20bcc1790e6d 0x194c49543b98336 0xbcc33243bb919e))) (q (q (w 0x104e1f58664881b 0x1b5419181d11471 0x122e5b589e702ae 0x29b427e44b798ae) (w 0x13f61058ca889c7 0x241c0bdc2d302f5 0x24044848519921e 0x26544c5451b9076)) (q (w 0x24dc1f086bc8a3b 0x235c47e893d125e 0x14e61598ca88a43 0x200c4468955111d) (w 0x5ec447453d90fe 0x15064438825111a 0x30213fcd7704fd 0x7045f085438422))))) (q (q (q (q (w 0x7fa2a4c2d30646 0x23520ffc201141a 0x1b34490420185a6 0x61c09d84fc8a97) (w 0x153e154880a89fb 0xa941498a47067d 0x90c0d745539952 0x15563e18a9a835f)) (q (w 0x23f43f5895d18b9 0x15ee4a6803c8abf 0x235c43f8af911b1 0x59c0388a968aff) (w 0x16da1e7c533079e 0x83c29a8b8b0db2 0x14ce2eb85ab0b4e 0x25ac5c58b490b6d))) (q (q (w 0x174c3d1879f0dbe 0x175c16985330ad6 0x2f842a183228a67 0x740c385548b0f) (w 0x23bc1f086530362 0x155646388fd11f2 0x162e11183ef1361 0x11bc23a8c210079)) (q (w 0xf84054859c8b2b 0x13f627e801c8153 0x166e0a984c307c9 0x169e28885130b31) (w 0x13e22d4c6610f8d 0x135a1eac3d509a2 0xf5415086630966 0x75619181d48543)))) (q (q (q (w 0x72054c7690151 0x88413f416182c2 0x2a22d6c2cf059a 0x721b8c6d506e2) (w 0x18c60f45b19b5a 0x24940d745b79486 0xd720d7c89510b2 0x1b2a1cec39d18ce)) (q (w 0x1042288c5110a26 0x6f416145ad8b5a 0x8440e080c08b7b 0x4f40fd884c8183) (w 0x10fe21f801c8b7f 0x150e19182d30a85 0x2f8448c893f1b42 0xcee049833a8b8f))) (q (q (w 0x176656b829b0601 0x328c00280cd0629 0x23f43a088d68bcb 0x17ae0028059020e) (w 0x17c626482d10d6d 0xf4c1a1891f0079 0xecc1c683cd07a2 0x145a06dc00701b6)) (q (w 0x1f0c31481670526 0xd0e1fd8ca3062a 0x2ddc274847b05b9 0xb7628883e10ca6) (w 0x72122c245092d 0x33042d6426f84de 0x222c1218a8b0536 0x1b544958911108a)))))) (q (q (q (q (q (w 0xe3630f89e102ae 0x10ac23f8bfb05bd 0xfcc332891f15c2 0x1f5a16fc3b107a6) (w 0x15d42b243d18086 0x11ac0c543fb837a 0xec01b418b88de 0xaa446c87fb011a)) (q (w 0x1640c585b50ca6 0x11a201bcccf128a 0x3b4170840308de 0x2254121829b0b82) (w 0x1f5c0b38321006e 0x333c2c584550ede 0x251449c893f0a02 0x2c0c0ab878b1262))) (q (q (w 0x12a201bc61f14ee 0x1b6c337403b96a6 0x1e1c6ba82bd0aca 0xb3416786630eca) (w 0x1592046c61f14ee 0x5fa076c1bd03b6 0x1e2404681a1032e 0xe7a0c5c501067e)) (q (w 0xb9c54a859d03ba 0x68629b82a3054e 0xf1a0dec3530919 0x1d8a0edc56b050a) (w 0x83400e41dd87ca 0xd240d088ea841b 0xb8614983c6850b 0x27cc147824b0415)))) (q (q (q (w 0x36c02c420b830a 0x2234398887e8497 0x27c00e439f9106 0x145428985d2813f) (w 0x30c40118a7a8857 0x55412b87dd06ca 0x318468a42578a8e 0xd940ac83f5045e)) (q (w 0x35720acc54703d6 0x5641de8155090e 0x1caa0aac2310a8e 0x17b4174415985a6) (w 0xef628589ca845f 0x1e4c51281bb0b35 0xa5c11082f08377 0xabe1578b3888d3))) (q (q (w 0x113451c853517d1 0x16aa226c2d315b6 0x17dc233447b8392 0x4b61d5812d06b2) (w 0x12fa289c15504ad 0x142c28944bf8982 0x83c14980b88a27 0x5fa28bcb8b1472)) (q (w 0x67c150417f8a6a 0x14041918a3907f6 0x12d412f89248acb 0x1e6436a8ab308de) (w 0xac414e457582ae 0x5562858154853b 0xad44e485830935 0x99461880230c6e))))) (q (q (q (q (w 0x272215ac5470006 0xb4c14985d503b6 0x22546188b850046 0x3b40da40238006) (w 0x24e20edc5010316 0x24c2245c9150916 0x175450c449b8da2 0x1da40c6875a8b37)) (q (w 0x100c5ed418d82ae 0xb122cec46715c6 0x312442c41db83b6 0x50e09f81431092) (w 0x109a01dc22b0075 0x27a428f8c21090e 0x16b62f48b92884f 0x2c1c33d80930801))) (q (q (w 0x110c24e40939842 0x2d34516843b0746 0x114a200cc2114ca 0xe4c371443b8462) (w 0x1afc62488948727 0x110e539888d111e 0x12ca229c403097d 0x11fc209449d8cc6)) (q (w 0x8fc16a869e8827 0x2acc411857a85ab 0x18fa25fc8c513b2 0xf2c2b385d50ad6) (w 0x1d5426084a3094a 0x129c16444a396d6 0x2f84336823f131e 0x125c25884da8593)))) (q (q (q (w 0x15c41be82c902a6 0x221c53989750ad2 0x5ac5b58755104a 0x19da0b5c88b02e6) (w 0x199a0b9c85705e6 0xf845bb832b0a22 0x2f021bec47308e2 0x14dc26284c30826)) (q (w 0x231c46988d70a02 0x187c58188cf1196 0x24fc26588188827 0x281c33b8b771676) (w 0x19b446289d90e4e 0x125e0ab879917c2 0x258216bc7ad05ad 0x1ea2252c46f1842))) (q (q (w 0x31142f344a789aa 0x1e6426a82d91506 0x242c40442d982ae 0x1c92260c7b510f2) (w 0x214c2608db109aa 0x12962528b2c8983 0x175c35180d50b99 0x1d43ea40d58486)) (q (w 0x6160c2801c80eb 0x7204dc09b0039 0x7cc11a422d845a 0x61e0c3801c846b) (w 0x7204ac0950039 0x80c00e408f811e 0x89e113801c8407 0x720e3c1c70039))))))))) (q (q (q (q (q (q (q (q (w 0x7cc3d744db964e 0x17360f986548af7 0x722f6c1f31609 0x2b4400e437586ea) (w 0x17d664f801c8be7 0x19aa2fbcc8d0039 0x2ef400e45f983e6 0x180e435801c8bfb)) (q (w 0x72304c8010039 0x339400e460b945e 0xea61d4801c8c1b 0x72307cbf90039) (w 0x33cc00e461198d2 0x18b6521801c8c4b 0x72317ca810039 0x32a400e463995b2))) (q (q (w 0x192e0f98d148c8b 0x1efa326c1f30e69 0x28ac00e465183e6 0x1966560801c8cab) (w 0x21da330c1f316b9 0x1ffc00e466783e6 0x19ae350801c8cd3 0x721a3c3470039)) (q (w 0x7cc6eb46799a3a 0x1a3e0f98d648d03 0x720b2c1650039 0x284400e43c98792) (w 0x191e323801c8d33 0x7234dc7730039 0x103c00e469d938e 0x1a860f98946881f)))) (q (q (q (w 0x253a356c86d0039 0x7cc0d246b783e6 0x1aee543801c834b 0x72364cbdf0039) (w 0x30bc00e44bd897a 0x167e2cf801c8d97 0x721ebc1f307ad 0x4a400e46cf92a2)) (q (w 0x1b4e5c1801c8253 0x72082c1050039 0x15dc00e42098412 0x1b5e4a1801c8aef) (w 0x722e2c5c50039 0x7cc0fb46d98e5e 0x7de144801c83e7 0x7211bc2370039))) (q (q (w 0x13ac00e400f801e 0x13ae29c801c8513 0x7209dc13b0039 0x28400e40338066) (w 0x986130801c8143 0x721dec3bd0039 0xa7400e45398aa6 0xd0e1a1801c853b)) (q (w 0x722a9c5b70039 0xad400e40938126 0x8e011801c856b 0x7219dc33b0039) (w 0x4c010401d8416 0x15441744021801a 0x153411786188417 0x11dc610804c845f))))) (q (q (q (q (w 0x259427d454d88de 0xd409881331bd2 0x1cb4178820f1a0a 0x83c68242f18daa) (w 0x1b04351878902ce 0x4c455444fb97c2 0x13ee67e84fb0aa3 0x24240ab82f108c1)) (q (w 0x6e438042f18136 0x29b423781288b6f 0x45408f87e5148e 0xdd43058577020e) (w 0x4c4439437599fa 0x9d40d783e317da 0x2f8436081570daa 0x1b6e09987d6835f))) (q (q (w 0x2acc10d83ed0399 0x36ca371c3230cca 0x2a0c1fe46e78262 0x4fc07980468dd3) (w 0x5c44cc828301e2 0xba2376c2bd0dd7 0x1bc6628835918ea 0xb3c37588451b21)) (q (w 0x11a4475825b0486 0x55c36a82170692 0x29dc5f086c10d62 0x143c2dd46eb8c3e) (w 0x5a46c845158a2a 0x90c16786a3059a 0x5a623e8d21108a 0x149c1e585351911)))) (q (q (q (w 0x11ac23383210806 0x11f6247861f1606 0x1fec0b886f5809a 0x219c14989310dd6) (w 0x17ec13a88eb18ae 0x29dc28a81570daa 0x1ada37cc2430c3e 0x24fc169822917a2)) (q (w 0x23bc16c81128dff 0x131c08187ac8e03 0x40e0ab87990daa 0x266412d82970dd9) (w 0x1b04358875b0f12 0x82c30e46ed97c2 0x1fea105c36b0b5a 0x5b433145ad826a))) (q (q (w 0x6dc31986a3059e 0x55c36a82db0532 0x29dc28a8be10d82 0x1fea0b6c2430c3e) (w 0x9fa0dbc32315de 0xb3c1668197027a 0x1b0419f87890d46 0x187c53b851517c2)) (q (w 0xbac3cb41978486 0xb4c36f86c10cda 0x190436d8a4684ff 0x187216dc41115f2) (w 0x1662117c36b045e 0x47c30542eb842e 0x114417f80928b33 0xbfe08386948127)))))) (q (q (q (q (q (w 0xd24234829501e9 0x4cc35b40f591d6 0x1a4234ac2d31032 0x1b5428b4691898e) (w 0xd4c1c1451782ae 0x1f5a1c1c6fb091a 0x2d4c0e646fb826a 0x1e44083860a839b)) (q (w 0x1884383c6c90372 0xb74494470984ea 0x241c499893711a2 0xb760ab87690e5a) (w 0xdea1c6c38d125d 0x5d405f821d059a 0x322c3c4833f027a 0x14545f086c10d46))) (q (q (w 0x11a430f8a770486 0x2aa05fc1570daa 0xa6447e8345064a 0xf8404580bf0c02) (w 0x55c39684130d56 0x16ec2e084310a2a 0x2fec121861f14ee 0xe342808b6b0eaa)) (q (w 0x924290437b84ea 0x3b46c9424986f6 0x234c29f85db09d2 0x2fec124893d058a) (w 0x2c0c0ab872d02e6 0x17042188b6b0eaa 0x9d41c685010b76 0x5ce121861f14ee)))) (q (q (q (w 0x2424464808b017d 0x14042e08173143a 0x29dc13a82dd071a 0x90c5b587550c3e) (w 0x926098881682e7 0x23dc0b6842d0fe6 0x212449988d11252 0x29dc1218515120e)) (q (w 0x75c33242dd8c3e 0x119c216846f1012 0x1454425882f118e 0x1e121bdc61f14ee) (w 0x1346ba847307ca 0x2fec05f8467052a 0x1aac5bb808b08de 0x16ec201843106f6))) (q (q (w 0x1cb413a85010b82 0x14545b5875502ae 0x17ec30f8a770486 0x2ac26181bc86f7) (w 0xf845bb862b0fd2 0x233c1b888f5052a 0xdec42281970776 0x90c28a81570e5a)) (q (w 0xb742fd861f14ee 0x21340ed892a837b 0x14545b587551606 0x76e30f8a770486) (w 0x100c05f896708cd 0x1ad42e0808b009a 0x241446488ef10c2 0x17ec16e81db037a))))) (q (q (q (q (w 0x189c384862102e6 0x1d5430f8a7704ea 0x93a0b9c24316d6 0x114a0dec1070232) (w 0xc020edc5c106de 0x176401b838d01aa 0x55c3c582750f42 0x187c53b8be10d82)) (q (w 0x256c05f40378486 0x1cb4355808b08de 0x17045b5875502ae 0x29dc28085bb0baa) (w 0x73205fc2430c3e 0xfec2b681810bbe 0x14042dd80bf11b2 0x14545b587550ed2))) (q (q (w 0x11a430f8a770486 0x29a05fc1570daa 0xdc414a8c33043a 0x65c1dd88cf1262) (w 0x55c3b48143017e 0x2ee2053c5fb0916 0x89424a84d706ae 0x198c21880c31b26)) (q (w 0x1ccc14a82970cba 0xf542e085bb0116 0x14041698a3901da 0x24ac49f82c511a6) (w 0x1b5401b80a7109a 0x231438281570e5a 0x29dc28a8b6b0eaa 0x6f4305848b0c3e)))) (q (q (q (w 0x18d201bc1730486 0x243c4308bf103b6 0x29dc0de803715d2 0x90c5b587550c3e) (w 0x9d4383403782e6 0x5b45ee408b806e 0x24c446c88ff092e 0x9f40c040a78916)) (q (w 0x1da40a180a70d52 0xdc045848b02ae 0x75c32440a782e6 0x24fc46988f9092e) (w 0xdc045848b014e 0x22c245892d02e6 0x2dac3aa8173006e 0x22e249892a806f))) (q (q (w 0x1cca053c1bd0c15 0x55c36a8411019e 0x2fe1218be10cda 0x1bac0b882930de9) (w 0x24cc49481690fe6 0x1b040ab86d504ea 0xdc53b82430a2a 0x24dc2fd8be10c3e)) (q (w 0x1b544998cc110ce 0x1a8a061c03702ae 0x1a7c0b88ced05ce 0x12c400040cf8486) (w 0x11a40fd815302de 0xb3c067892b01ab 0x64c34f85bf059a 0x90c28a80c30382))))))) (q (q (q (q (q (q (w 0x1b0435881570daa 0xdc30f8a7717c2 0x1be427840c38c4e 0x55c36a82751266) (w 0x126a076c0c3006e 0x5a612181c1019e 0x1b0401b80c301da 0xff201bcbe10d62)) (q (w 0xa6c05f8aa905a2 0x1eca061c51f032e 0x259c3fa83091352 0x308422d842708de) (w 0x158448340ed9816 0x41c03387911b92 0x175430c860b08de 0x3b40268d7d024e))) (q (q (w 0x1cb428582750762 0x1454462872702ae 0xa4c30f8a770486 0x5b628f81970532) (w 0x23243f3842d1579 0x3742354173905e 0x1aac1b8846f03a2 0x37614d872d07c2)) (q (w 0x5cc34289ab15e2 0x2f8433681570ed2 0x90c28a8b6b0eaa 0x65c14c861f14ee) (w 0x123c23341738a6a 0x5cc0b187f5105a 0xa64149827506b6 0x5ce0b6851f032e)))) (q (q (q (w 0x2bc20dec0671191 0x1fd20e6c9ab0d56 0x6f40e68909081a 0x185c30c853508de) (w 0x5cc02681270baa 0x9d4000862102da 0x14540ab87690e5a 0xa4c30f8a770486)) (q (w 0x30c28f81970532 0x4d42324127806e 0x243c46c87fb06e2 0x16bc06e811282db) (w 0x23c05080b70f8e 0x54c1ec86cf0d0e 0x88c0dc81071c02 0x1ccc025820f043a))) (q (q (w 0x5b416983230da2 0x2f8433681570286 0x187c53b82430a2a 0xa5c14c82950536) (w 0x6e41ec40b7832e 0xc8c3688095041e 0x2dc49f81630e6e 0x1cb413a834701da)) (q (w 0x65c14c824302ae 0x343205bc50b0a3e 0x12ac40f40a7814e 0xdc409884730c56) (w 0x23643fd86ab16ee 0x1f1a06ec72d121e 0x23c05082830356 0x38041ec816700e2))))) (q (q (q (q (w 0x1b4410782230372 0x50c05380dd0646 0x1c145f086c102ae 0x29dc1218515118a) (w 0xa6414a829b0c3e 0x25439b40a7832e 0x83c0dc86bb07b2 0x24fc0b183230da2)) (q (w 0x30c05b804d014e 0xdc28f850b04ea 0x16fa053c243024e 0x4c42c440b7827e) (w 0x1b5410b899f0fa6 0x9d413d82d102ae 0x2a2c0998afc81bb 0xb4406e8819127a))) (q (q (w 0x24ca06ec27504f6 0x14540ab86d501ea 0x2dc30f8a770486 0x352076cbe10d62) (w 0x29dc28a81570daa 0x2f8435880b70c3e 0xb3c16681930382 0x3ba06ac2430d3e)) (q (w 0x23e42518ab30a9a 0x142422c40ef8c42 0x242440c80ef11a6 0x1a7c16582d101aa) (w 0x17ec07681c10326 0x1ac428f827501ba 0xdc313824317c2 0x12dc49c4037814e)))) (q (q (q (w 0x29dc12185151266 0x4c40db40d58c3e 0x25b433685310062 0x35412181c10da2) (w 0xde0538be1006e 0x10d42f040a7854a 0xd041d0809281ab 0x10e424c409399fa)) (q (w 0x9643d940dd872e 0x3b609881330f8e 0x118417886d70e6d 0x3be0b1827515ae) (w 0x291a07ac48f1841 0x1e2419f822301da 0x9d407785d90602 0x176447540ed814e))) (q (q (w 0x3b40ab86d504a6 0x2e62076c0a704ea 0x17a426c84910836 0xca429340ef8676) (w 0x15e42c8892902ea 0x5ec26681c50476 0x50c0c0821d0dfa 0x187c5818be10cda)) (q (w 0x1e64169842b0646 0x1b5451c8297052a 0x3c32a411382ae 0x3e053803706ea) (w 0x291c3eb822305dd 0x5da093c131026a 0x18cc5eb8305085e 0x6dc3fd8dbd1566)))))) (q (q (q (q (q (w 0x9d4007804d024e 0x1c640ab872d0daa 0x24fc4928859118a 0x11940db400f814e) (w 0x7b424b81310266 0x236449f8939006e 0x141a007c0a7001e 0x164439e892904ee)) (q (w 0x1bf4315817b0096 0x2f8433681430226 0x10ac191861f1606 0x28e414a879905a6) (w 0x364a089c1570daa 0x86c1ab83e9086a 0x1f4454183dd0bce 0x4c409a88191b72))) (q (q (w 0xa5419182d30f32 0x55c36a8a39052e 0x3c08982290fea 0xdc05380ed0bf6) (w 0x3bc1c18d4a8227 0x205c3f987cf0cca 0x13442c988b31b2a 0x5ec26a84cd098e)) (q (w 0x60444886fd0c56 0x1c1419185fb0286 0x55c3cc842b118a 0x132c4ce40ef85a6) (w 0x57c40c8db90ba2 0x58c32b81310d36 0x2f8433681570f32 0xc8c10788c50e4e)))) (q (q (q (w 0xa5407787f51266 0x3b408982d3067e 0x29c0078229006e 0x7b432488f8824f) (w 0x1fd409381351306 0x8a419f829501de 0x44c07680a7006e 0xdc28d800f05a6)) (q (w 0x3e07685fb014e 0x315c49c8ced1261 0x2f8435886ff042e 0x1992077c00f014e) (w 0x15a402284b10722 0x1342828623096a 0x1bbc370816f04ee 0x197433181fb01ea))) (q (q (w 0x372c4d688d902a6 0xb3c14b8939124a 0x1ac43aa8371059a 0x23ac62b81b70c9e) (w 0x2f845b581430692 0x29c01b827502ae 0x3bc28f80ed0bf6 0x29c37f800f042e)) (q (w 0x29c0078031001e 0x24cc62b8938801f 0x33f42e2860a806f 0x301c3698576814f) (w 0x3da076ccfd0ba2 0x1974017867d08ea 0x2fc54582cf041e 0x2f8436089b5004e))))) (q (q (q (q (w 0x9e00782430c0a 0x3be0b3820f0db1 0x62a07ac9b51516 0x21544978501036a) (w 0x2fc16780f5126e 0x1b0402d86270b1a 0x2dac3aa8b0317c2 0x90c30f8a770a2a)) (q (w 0x3d615280c3001e 0x12c409986210f89 0x5bc0fa81530f22 0x90c3518515027a) (w 0x2f8436087ab059a 0x84c108861f14ee 0xa6c19f80f51516 0x1ff405d802681ef))) (q (q (w 0xb3464581931022 0xbc062848305a2 0xa6c19f80f704d6 0x2f8436081570daa) (w 0x2a2c109820f001e 0x1f454b402781ea 0x9e01382a480fb 0x3d42a887ab1301)) (q (w 0x1f205dc125004e 0x1a7c58f824104ee 0xa545f086b10eb6 0xb4405f82a480fb) (w 0x9e01380bb103a 0x69c11783590889 0x192c1eb858104ca 0x2ee2a3852f034a)))) (q (q (q (w 0x31633282710f11 0x1e2207ac5bd0369 0x1b0402d86a301de 0x922077c00f17c2) (w 0x241c0e887f3161e 0x90c28a8be10cda 0x3de14c861f14ee 0x19b4280808d01e9)) (q (w 0x2dac3aa8b0317c2 0x187c53b82430a2a 0x18846fe40f5852e 0x1fc40988a4b15ba) (w 0x17ec313858d01ea 0x3c0138be10cda 0xf0a089c0ef0532 0x1f6c33a828308fa))) (q (q (w 0x44c09e8881108a 0x3bc149829901ee 0x2f8436082750486 0xa94013861f14ee) (w 0x1a8c1498cd281df 0x14bc1fa81670bde 0x151c02d850b0cd6 0x2f8436080ef054a)) (q (w 0x1f3202dc027001e 0x1eac40581710212 0x1b040ab86d50d46 0x12a077c05b17c2) (w 0x3c4376849505ce 0x3ac23e804d01e6 0x33c14188490fe6 0x1b04358827502e2)))))))) (q (q (q (q (q (q (w 0x90c28a8be10cda 0xa64149861f14ee 0x1a7c0988a4a8097 0xa6402589290fe2) (w 0x16c013824301de 0x277405d40cf854a 0x9d402d80cf135e 0x9e013800f0b1a)) (q (w 0x25140d784fb11b1 0x2fc1698a47121e 0x5a4013800f0b1a 0x55c36a827509e2) (w 0x9c5f086c10d62 0x216407a893080b7 0x6e45ec86468177 0x2ec19186d1041e))) (q (q (w 0x65c42c818a8177 0x1d540ab86d51472 0x29dc121851516d6 0x90c24580bb0c3e) (w 0x9c007858d04ea 0x9fa05dc05b0bf6 0x5a449c89290096 0x1ac4360805b0176)) (q (w 0x1212025c02717c2 0x11ec323405b832a 0x166c1a640bb876e 0x16ac2b583a50ba6) (w 0x33e105831307e2 0x2aca075c04b03d9 0xa7c3d38bed01ba 0x291c16681311b62)))) (q (q (q (w 0x251414d8411059e 0x9d442c890f1262 0x9c0ab878b0daa 0x13940f688fc81bb) (w 0x86c349878301aa 0xa5c09a86e90faa 0x21544868bd3052a 0x10ac57c83231472)) (q (w 0x1b5402580dd05a6 0x1f5a06ec1570f32 0x12cc09986630e36 0xf4c33b8665098a) (w 0x83c09880bb0ff6 0x1e241678a47059a 0x55c36a8275078e 0x23fc487892510b2))) (q (q (w 0x3c02580dd03da 0x36455940ef804e 0x21c44ca875b0d4e 0x1fec0988a47103e) (w 0x243c47f80ef0532 0x55c3448859124a 0x3be02581ed004e 0x1344648b190ae9)) (q (w 0x1824038844b03e2 0x86c36c8d050cc6 0x1ab40ef838f0322 0x1cb409a820b019e) (w 0x10ac0f688c50e0a 0xa5c14a82930f32 0xf4c0ab86d51472 0x504010804b0176))))) (q (q (q (q (w 0x6e438b81070da2 0x3c06e8bd90c8e 0x9c13a8323041e 0x1faa05dc0ef05a6) (w 0x8a405d87ed0206 0x12c06e81ed01de 0x3ac0c488fe8177 0x24c467682150fae)) (q (w 0x2f8435889391b96 0x1fca077c0bb004e 0x1fb2078c8b3019e 0x27a438080cf0206) (w 0x2a5c3418071008a 0x5041208277163e 0x1ac407888d50d3e 0x1e64169842b17c2))) (q (q (w 0xa4c191820f0452 0x55c36a8a39052a 0x241c08188f6808b 0x232408188c6819f) (w 0x1a7c0a0807d01e3 0x28e40758045019e 0x37407782d30856 0x1e6436a804b001e)) (q (w 0x1e9a022c0bb02ae 0x4c46d88bed01a6 0x7541678a47059a 0x243c4a2829b0822) (w 0x147c2c6827510b2 0x3c0ab86d5008a 0x1b9c2f3404b804e 0x1a4a05dc1570f32)))) (q (q (q (w 0x3543ea87830436 0xa5c37480bb026a 0x243442a8bd3052a 0x10ac57c83231472) (w 0x1e6436a804b05a6 0x114061802702ae 0x251432086da8097 0x1b5405f82d3148e)) (q (w 0x2ee025802702ae 0x9c0ab86d505b5 0xf341b7866e817f 0x1b841fc80910a0a) (w 0x206c03e8b1f0afe 0xb4c1918a3900ee 0x2fc490894510aa 0x11428f81c10176))) (q (q (w 0x1b542788be10cda 0x9d4013800f02ae 0x2f14686404b8096 0xdac332809907a6) (w 0x1fec2378039139a 0xa4c14c8c310172 0x9d428b8197121e 0x16344d7851f004e)) (q (w 0x3c28583390a8e 0x36f201cc04b008a 0x83c062835f0262 0x28e43c48a47121e) (w 0x12c022800f067e 0x9c0ab86d50072 0x8b4191885a80ef 0xba41d5820f032a)))))) (q (q (q (w 0x334c5e585e90a8a 0x9c03b82931862 0x3c2c6804b135e 0x1f5a01cc039008a) (w 0x1e24387820f056e 0x1b54333850b1472 0x178c123407782ae 0x1d6c49c8859059e)) (q (w 0xe3c1d5820f0646 0x334c5e585e905d2 0xa4c14a82971862 0x26bc5b5875500ee) (w 0x199c28584ff0b1a 0x114013800f0072 0xf02007c04b04ea 0x181a013c3a3083a))) (q (w 0xf4c1d1882b0922 0xce201cc58d135e 0x602022c14b028a 0x221444a8883098e) (w 0x8ca025c00f111e 0x33f408a8577030a 0x778c16 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980508762),(1,119309226369078),(2,9150620989089882620001),(5,136903090692231),(7,55),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(14,824236806195003438),(15,1121523315976560841),(16,1597611),(17,623997044324473744320486621230),(19,4888605474293738434770538375364755),(20,75264155630656302309892268),(22,4169432588351825379375),(23,8892123343589384847416),(24,138554572013615),(25,118761685311534),(27,138554572095535),(28,479159448357465329638139210568796849578071),(29,4103507276490631332923736871355245996810764322),(30,1753174),(33,76170222400688170847559697),(34,75264524642092370478841990),(35,411077715827796721407849408258558233034758),(36,517972787932512298),(37,138554573013174),(38,14362787926),(39,1080977172481114166),(43,11585537148774299090991),(44,1035928528602734689),(45,75264524556531677361709102),(46,76473745654659724246352066),(47,1035946124077326450),(48,1139547611097399374),(50,8560329705974331457736),(51,284757040333823350210204196942),(52,8043483061249836245016),(54,9334975834338937225364),(55,1080992019110232231),(58,30511612167709800151641673470340260763679257591842),(59,932345738716856366),(60,75264524642109966758838415),(65,424),(66,10335953035),(67,968387731620257906),(68,10335953031),(69,1080990362124550243),(70,492749472769627473792103531762765305020450),(71,9731956782),(73,9187559539625948733486),(74,9597706286),(76,623997044324473768516387455091),(77,9597673518),(79,113811735502894),(80,78620316254224),(81,1360112928807854094),(82,9150666050926625734753),(83,13892894766),(84,8356649896469834682729152039452706),(85,481935193277063238),(86,107212048482320),(87,127007553347719),(88,109412029908202684592807978),(91,166042362306595),(94,1117012017016111272),(96,1072090532355051959719674912815),(100,113260167282744),(103,136903828414570),(107,936862531476611143),(108,386577386038335467288713041540026365878298),(109,42041866001036290308741910213224767585),(111,9335174029561080242357),(112,7969952807180618113160),(114,75264118755188602257924300),(115,1360184397399375886),(118,1040455773435060270),(120,1121516167808131150),(125,819741454247182390),(126,5111761497233430989453811321102423),(127,7895891077219287007257),(128,963883580156223566),(129,136897587060827),(130,932341891499909166),(135,684626314170916880),(141,66523607801873),(142,1360118426701742121),(145,13960339595),(148,42920445679049183611699226),(150,5111783787106089062135653270421619),(155,15975704569998211407889),(157,127005875413038),(162,873790146729820294),(163,53331616178190),(164,873796743799586950),(166,111234457600773039487164461),(167,2312459644814519761401973328699426),(168,100617259786279),(169,14905419600110310195234),(170,76473745654668520271782003),(171,413),(172,562976344854806542),(174,1121523864993980569),(176,9150666051479267631150),(177,16107331696),(178,810742502202130478),(181,38218996562124561088056276913681154087),(187,279804675603033005058632851490),(188,1080984316354281584),(189,37783359595007339110629410),(190,100616656707630),(191,1049401942277414950),(192,68727060832348),(194,100616522227758),(195,127005875298350),(197,60150082125198666234387639804036055074),(198,297139765346468063436345835554),(199,131953543487632),(202,132503030833198),(204,136354006147224),(205,4243215057748501389391),(206,79171280109615),(208,61147003124512628533347503399548428322),(212,626472923480491126756916535411),(216,544997683829014575),(217,9150666051479267647654),(221,9135466943337676582812040841073310082512638459930),(223,563016481593106461),(225,1450044),(227,95119232557102),(228,1941675),(229,11544125578),(234,138550679904304),(236,100065826226204),(238,1643868845209387080),(240,138551150149809),(241,11142914363603156328462),(242,52779779743758),(243,12766263911571834994770),(244,37480722140563735369343010),(245,1121528813870252205),(246,1794162),(247,138550679371830),(249,113260234956847),(251,1040432129102463022),(252,119857237196827),(253,1360149213027319846),(255,1360219032015650830),(256,68726657769498),(257,97317987409966),(258,981902929555505267),(259,32342123342444149682331665),(260,1121496922394984494),(262,93469629595694),(268,130873009199294453656182826),(275,97318390079534),(277,1012672735236750122826550542370),(280,136905372786883),(281,91268995694638),(282,797231703320035375),(283,8855261411430716538926),(286,411078048925831927820281320187855823519778),(290,2332732150293099068549380750761994),(291,1630362445917470767),(293,42041866001036290308741932753682899041),(294,100617327632498),(296,98968060182643),(298,1515580),(299,75264524642109967228846224),(302,136351656902713),(303,14020966784803711983708),(304,74962256289190916744028206),(305,118211728785612),(306,9335174030110903435433),(307,626472924402985975673557475504),(309,175932330213432),(310,4464548958985185861649),(311,8043712770123022581806),(313,981898531509198990),(316,4612231007314788442172),(317,1117024661197520943),(320,1414230892335276058),(322,7464233779847732975262146410962978),(323,235307769757722),(324,623994624923087333194084737070),(326,72541157491529349532721199),(328,4132543599405718667321),(334,136901479964718),(336,58488567363354082089614506812867100697),(338,2072690),(343,136901480063123),(346,626472924403044504870284869678),(348,563003285842821176),(349,113652235457531251960594505),(351,8523377664983972331635),(352,132502560841774),(356,34760565327021163950759978),(362,563013182520991791),(363,309519467896989797946376183878),(364,1121497470674411549),(367,4036719391390498230610412370826687714752520198),(368,21476352060),(369,1139543210769096880),(370,175934275969041),(372,116561924391106),(373,1657386792527921199),(374,1945599024791339022),(377,131955221012561),(378,1612415116274950179),(379,1035945572240769113),(380,5111697120722470868523078734504015),(381,9150512855415328997454),(383,10402365490),(386,1585320400987488281),(387,1441237652867063904),(389,1805998431794724936),(391,247613398103517349159771635746),(392,132503030603822),(394,69521278376644494291419251),(395,8892366588004559020166),(397,10470006845),(398,1035945575932190859),(399,977399330331181209),(401,1024048),(403,13208332681419567013961),(407,14563418192),(408,76171514199754417685233858),(409,8855432564711244300430),(410,846849518089030855946956030024),(411,14352026303791855362054),(412,1121528813870399654),(414,62129386946608),(415,491576),(417,487322569157760366090287051717147150311470),(418,297135835857889432578000748568),(420,7583793199),(421,1035941177416278150),(424,1085462629361762350),(426,307039356319764441765379637276),(428,1121515618656944322),(430,1504253408134668358),(432,172626144370714),(433,131957033328807),(434,1121528813870252208),(435,100609340940314),(436,1116979029653635192),(438,4612231017210728611869),(440,1020098864315165366544085942306),(444,76473745672688416541237442),(446,500954136914040568625366293156229422964815),(447,3154452505),(448,19109802627395240610011181250073182242),(450,118211392684167),(453,66499000698578074529382538),(457,2028471242300452216018334853971974),(461,21475229725),(462,7464753747913861870062463093432397),(463,104580127104923145276407834),(465,1085484072456282306),(467,139100435464246),(468,74962293209700666021568558),(469,1121528813870227632),(470,175930249437201),(471,121510464995532),(473,76473708761179823164465352),(474,563016480385073177),(476,4421921855087796122036992874258511),(477,8855473096551423549528),(478,1044962119424827438),(479,960673812940915499691307376719),(482,136903627563161),(483,21475328056),(484,132502762119214),(485,63779392602162),(487,747785607533317614725862613039),(488,76170222490771708669861967),(490,1585335794821357645),(494,68725986951197),(495,100616455118963),(498,1824012830304206920),(505,954878033860771985),(506,9187564043223227007144),(507,101167351881842),(509,1630371791766306861),(512,9150670555078157000880),(514,792726998207307791),(516,1116971880478548015),(519,824257699667869742),(522,986406527102468231),(523,118211795902578),(527,117112149532786),(528,517967839459205205),(530,623997044324473765766668763251),(531,9187518998432672448654),(532,98967590600871),(533,208915598712892),(534,4169414573953516847133),(539,563003285842821168),(541,1121528813870309583),(542,8892375600152152965314),(543,74962293209700666021363758),(544,8043708243432174264408),(545,76171182108804996162568239),(548,9150670554527931367533),(549,1035946125620830322),(550,96723253020565287906140240),(552,9187518998432672481474),(554,108203325485551235583762470),(555,1035947225669755014),(558,1540279456911474710),(559,136349710483504),(561,1441252492179898397),(572,9298239957333793882159),(573,132505111232683),(580,26391433527334),(582,1837523629186318408),(588,299613227610234533879222730786),(590,2028481147634192031904131111469081),(592,14942425704640249831496),(594,1117006517242740825),(595,1711436585126076445),(596,15053106169082507141192),(598,1558330689396105298),(599,1558298803491651613),(602,15052993577442018517068),(606,69823804974949733793423406),(607,1040445321497026652),(608,871585959134056323022274560097),(617,14315123814493300858897),(621,113813011087406),(622,100614374580270),(623,8388993041),(624,9298239977125405392950),(625,14020660535081382936672),(627,871585959134056323021737304151),(628,1585333595798102089),(629,1121523313090437166),(630,57491443542417847953778846112267059206),(631,12322888959833724805134),(633,175930250043417),(634,14020088512500852293692),(635,193520556802136),(636,193520556802128),(638,127005875093550),(641,194620672491619),(644,1360130521329647633),(645,1859699),(646,886440331730425490280893210727),(648,1657386792058101839),(649,76473745654668520809152627),(652,76166754367771814937755682),(654,104581381537576552160526428),(661,8855364976076176875535),(662,111230326025496487155851281),(665,8892267460978094792792),(668,1040432129706442798),(670,72543150055177021295435830),(672,8855256879240296939574),(673,130870832172767372275736618),(676,4612199487615491555375),(677,206724829847640),(678,8523328107238746955801),(679,175929980854297),(681,8523310093394624233518),(682,614090803558103154135007125594),(683,986406528176316550),(684,9150666051479267508390),(685,846820507706404471567714803734),(687,614084151551090825229540999228),(690,4036914051678322887330164415543740215591190553),(697,119861197529289),(699,932325396476641326),(701,75264192600716640590700591),(702,15235178610),(706,1035911484024758359),(707,37783138170998919197483050),(709,1855549574514221073),(711,9150666051479267893455),(714,1040445321497026649),(715,127008761110697),(716,120410415980590),(718,7505108120034717828284770050531426),(719,1022408384677232686),(721,1085497266461343889),(723,202317723639856),(724,79172421287992),(726,138548196900888),(728,1040455772025577518),(729,1085481321462112365),(730,1693419987324829752),(731,113802742186027),(737,1597526),(738,91269868142638),(739,9298239939739862351919),(740,16443400371),(741,1261583),(742,8486326512911544901679),(743,193528073035868),(744,14698537099),(750,981902930159394931),(754,5030607100018075736856494590550113),(755,1711436585662906428),(756,136905641074802),(757,470992006551942178788814920042119070228567),(758,1035928531555631151),(760,436899196600401949),(761,7157994304219489812526),(762,8486322014260256882734),(763,9150670557827942424622),(764,8486326512912148881455),(766,13893132334),(769,9335169526511208603694),(771,9187564043225643262066),(772,8892204436974610825262),(773,13892796462),(774,932346290217500718),(775,1085460978416599086),(776,114363102445614),(783,420),(786,62871780364720491245666350),(788,116010826260627),(789,15089945614031377539106),(790,1040432130646196270),(791,69521278372141443882991662),(792,127005875036275),(793,21475270681),(795,9187523502580377649304),(796,576949579437753851419110195246),(797,132505044328562),(798,1044962122311065646),(801,270242369075757070),(802,127005942538286),(804,68725987041360),(806,69520023853918001791131695),(807,1855545175393804336),(808,8486452634042076389423),(809,62128917250127),(810,10335903790),(812,1085468126852767790),(813,8486466158039661658246),(815,100616455209075),(816,1035925232282550319),(817,15089887040847405711394),(818,6510280784),(820,85772242976814),(822,3547451),(823,58830449360938),(824,76171477306276165937881288),(825,3350799),(826,517972787932479526),(827,6510313552),(828,8597218666330316947502),(829,1040449725382910154),(831,100949106403997718168084494),(832,1035937326977835055),(837,3514653),(838,1103483076057612403),(839,8486470661088258187311),(840,9187564043219535405147),(842,1080932637562232860),(843,4462655056206179551408873255616652),(844,127005875388462),(846,932330344748769326),(848,91279212552157270794166310),(850,13960339651),(851,53332421509149),(855,100617461899378),(856,3547439),(857,118761685901447),(859,131951059501103),(860,1414189110893363247),(862,3948067152569081397327),(863,100059182391339),(865,614054529363309102598229131288),(866,3350841),(867,136903694032953),(868,8486484172436829192238),(869,1085458779393343534),(870,206716307021912),(871,968365739441537070),(872,8389017642),(873,1040455772629164078),(875,10537230382),(879,3547457),(881,309515236545900130110997282833),(882,3187015),(888,626472924366146531271355498690),(889,1135039612819472587),(891,981898531508961418),(893,138548733771792),(897,3481935),(898,3514703),(902,1035908187906162790),(904,3383639),(907,4026875930),(908,3514711),(910,136901480063090),(911,3383643),(913,119861331747017),(915,3514715),(917,270242369075724302),(923,1080944184179867760),(930,856720401243530424248489656346),(938,3416427),(939,15201202598604197003289),(941,491568),(942,393245),(947,76171477202652686336131132),(950,544997684231667760),(951,13208413754460270772294),(956,458781),(960,80273610948714),(964,458800),(967,436899197540253725),(970,139101912785034),(974,871585959134110393705593700449),(979,66527433523256),(981,3758481425),(982,68725987041368),(988,11585690253569443618842),(993,116010759012467),(1007,1121528813870399686),(1019,1950159247186976782),(1029,21475295261),(1037,11807033199946923212847),(1041,1585333595798208599),(1045,106394770266968805148909648),(1046,9187460449436949430387),(1049,1121528813870096557),(1052,981864992377716826),(1054,80273610948704),(1056,1121528812863414441),(1057,4612194984015663063088),(1063,110024055992072573058146347),(1064,9298122869241979609168),(1065,9298086840444423774296),(1072,126451555524704),(1079,76171182054774996719763472),(1082,6107250717),(1084,1116978479696125980),(1088,203417369329699),(1109,13208697519719769235526),(1116,58827227914266),(1122,428),(1130,58827899002906),(1135,1666451723256750181),(1136,136901479940249),(1140,12987624847057311547472),(1141,7583760431),(1149,120411020517490),(1157,53332220174353),(1166,100616455217266),(1167,66526963753040),(1171,1080981568514555993),(1181,968354193495605302),(1188,13429788191944845393964),(1196,6442836011),(1198,9150566928848098377817),(1199,1117019159009239136),(1207,3383599),(1208,8486150848334338334799),(1209,13892796551),(1210,517973337956999210),(1211,1117012560395837527),(1214,118211795869831),(1215,3383611),(1216,136347495137296),(1217,131955220938833),(1218,14496219207),(1219,3481959),(1220,8486204898674880069660),(1222,12282380345),(1225,9298140911128548212783),(1226,1135026963334791195),(1227,12282372265),(1232,8855419025868775497821),(1233,91282754858511256247394394),(1234,131951865233469),(1236,1585329197751664657),(1238,1360145914559586318),(1246,132506722082992),(1247,109962371203209),(1248,14430118089),(1249,100952906816085069752877070),(1256,871585955739585187585261838424),(1260,3514721),(1263,32342123342444149682331662),(1266,13429788193594314203180),(1268,13893132430),(1271,1134987379708313724),(1275,968374534997680271),(1276,100617461899411),(1277,100066094661648),(1281,13355925639),(1287,79171280052271),(1289,1117010367546597430),(1293,9150512881256066981969),(1298,436899747295887408),(1299,120411020517523),(1300,873798942822842502),(1305,9150283194377475915866),(1306,1035948325248549011),(1308,21475860536),(1311,175929444237359),(1315,16912711741),(1320,15503745190),(1322,968374534997622918),(1328,8486466158589753491595),(1332,3481969),(1334,138553096110173),(1335,131955691233424),(1337,1035927977571672118),(1339,3449203),(1340,175930250043445),(1345,68725987016733),(1348,9187577558973266985127),(1352,117112015798416),(1355,1360145914492403726),(1357,115456841883737),(1358,1080992019110355112),(1359,13651153631026661179442),(1360,120406926213216),(1362,13355924648408021327919),(1363,136901480038553),(1369,6510313560),(1371,1135039061317763119),(1379,63779392733266),(1380,941366128016760879),(1386,3481963),(1392,66526963794000),(1397,1117024662808625240),(1403,136349643120727),(1406,131951059410991),(1409,3449191),(1415,6509953053),(1416,614090803521155593099473961007),(1417,936862535503896711),(1421,118211594543239),(1428,986394982230483078),(1429,9298140877039728304144),(1430,136353804386393),(1432,7896134288640320413774),(1433,824239005419749462),(1439,436899197539975197),(1440,104580127104908852632109134),(1441,916185041101089603360561643547),(1443,117657945587801),(1445,113650834045464184061886489),(1446,127008023134415),(1448,995410430440046736),(1452,1085494518957400233),(1457,8855473096552094556231),(1461,416),(1465,114363102478471),(1467,1585329197751697487),(1468,1044962122311327951),(1470,12322906976431257542670),(1471,1121523315976364201),(1472,113260167282749),(1475,113254932537387),(1478,1135007167763120182),(1480,14905419600110645796898),(1485,3154354193),(1487,94909975115774104653725743),(1490,12323397936965327913039),(1497,8892393607397393498168),(1499,119857237680263),(1503,12281389107),(1508,702645112874147868),(1511,1612345298024603689),(1512,131951127035928),(1516,1135044011469701289),(1520,432),(1523,1121514518809747640),(1526,66526963761232),(1533,1630361895557636173),(1537,12282282041),(1538,1121530462130856089),(1542,120408738070582),(1550,114363102478351),(1552,127008090284239),(1554,100063880560694),(1557,101167351947411),(1560,1121528813870317752),(1569,136904701567177),(1576,136903627759817),(1579,8389533743),(1584,1139547610493149365),(1591,8855364996965891448886),(1596,1630427866859126826),(1599,921139219441970303187357958226),(1601,119311374590104),(1616,9298086833846011830353),(1617,1035946125889749126),(1630,9298194954321929101383),(1635,569518312424582741825109966982),(1641,1121530463808970936),(1643,132505044328583),(1646,136904768413877),(1662,13892706350),(1666,96768164479022),(1668,114363102224523),(1670,16913219699),(1673,927840490828922958),(1682,1085495067438088337),(1694,1441218407722090521),(1700,13208332681419566997542),(1703,411078048925814595148352666896638757109794),(1706,8523413693231168536719),(1711,11142518046831921004558),(1729,411078048925822023393198867443441444667426),(1733,9187559539076192723097),(1737,594245071879327059109264850984),(1743,136347495292971),(1744,131948911910955),(1747,981883686357368922),(1753,9298275991627162722397),(1754,9298086840441269624910),(1761,8486470663288825249975),(1764,12765664862997775466522),(1767,7158165463545855164462),(1774,139098422198296),(1783,8523269561548874596490),(1785,9150512881256066572303),(1792,96768433111086),(1805,5608467799828595679289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400306 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac19082df0c21 0x115429b85230f76 0x222c4468a730b16 0x221c44788851126) (w 0x187c5818157001e 0x1f62fe8b6b0eaa 0x8cc26d838904dd 0x148c0b383210173)) (q (w 0x2184483895f08aa 0x2944848905121a 0x2c0c67e807d013e 0x1b5c03b407d8c3e) (w 0x7b4152804a80ef 0xa940f684e28097 0x2940ab879900ee 0x12e03e804b013e))) (q (q (w 0x19c03ec0ed1105 0x221c442804d1426 0x3c28581610b1e 0x136025851f0762) (w 0xa940f68b8d1105 0x13444288930b2a 0x33f427e800f0096 0x14ec24e404b8096)) (q (w 0x15c429186331352 0xc843f087bb0ade 0x9cc098813312ea 0x10b436488030372) (w 0x221c41280010c42 0x2764539888d111e 0x222c0ab86d5118a 0x13667e861f1606)))) (q (q (q (w 0xc8c0c08bcf0075 0x13444a81ef0ada 0x55c30f87691606 0x2214445888d14e6) (w 0x3c4128887111e 0x1c9c5a18dc88077 0x1d5430f8a77118a 0x1892026c40b16d6)) (q (w 0x4e411383f300d6 0x314403b83190082 0x17f400586f1078a 0xa7467e80df02ca) (w 0x18bc18e860a8083 0x2c310804100d7 0x1d6c2db87168083 0x4bc03b8107148e))) (q (q (w 0x16642f940bb99fa 0x2fe2fe8cfd0ba2 0xec02580410175 0x1502020c2a50077) (w 0x225401d804b0bf6 0x103a020c00f0082 0x172430d40bb820a 0x123c147846700de)) (q (w 0x1a7409c8aa70566 0x4bc2bb80770ae6 0x2c05f8cfd010e 0x10400580bf00d6) (w 0x8da01dc04b0076 0x34140e38d090166 0x4c43f040418466 0x2252035c8030a9a))))) (q (q (q (q (w 0x19a037c8830206 0x147c1d8842d00d6 0x142c03e8887104a 0xf4007888f110a) (w 0x1ae01d804b0126 0x1ac0c380410c59 0x109a020c03b19fa 0xa92035c4510626)) (q (w 0xfbc27040778082 0x1f6007888f0f76 0x17ec03b85411129 0x1de007804b0082) (w 0x4e407181e10255 0x2cc537818f0666 0x8cc2a98d0900aa 0x7dc2e2820d1a0a))) (q (q (w 0x61c1528cfd09d6 0x12c01d804100ee 0x10666386f68077 0x182a025c50b02c1) (w 0xec31080db0bea 0x156007889319fa 0x7bc0df81d904b9 0x3c4498055112a)) (q (w 0x5fa02ac00f110a 0xa4c119861d02ce 0x18468681ef0ba2 0xec1d8800300aa) (w 0x3c67e888b111a 0x72c107828880ab 0x3c44985f703aa 0x33f413981c900de)))) (q (q (q (w 0x15415281ed0d92 0x3c442803b001e 0xc030802280ab 0x200c07d860a80df) (w 0x3b4441840b0f1e 0x308401e88851426 0xec03786d30006 0x142c02a800f0762)) (q (w 0x22142ca87ac80df 0x1a440078893112a 0xa944418895110a 0x3c02a806f03da) (w 0x318421440558076 0x18c05c83510c72 0x27c32d804108ae 0x2952031c03b0c42))) (q (q (w 0xf340b28387055e 0x17424383f100b6 0x17604f803b00c6 0xfc09c831f01c1) (w 0x33f4097869d022e 0x4e201fc5fd05d2 0x72c15681150c1e 0x10a401f860d0aee)) (q (w 0x4bc2b980a702fa 0x27c05f8cfd0076 0x23bc0268906807f 0xdbc18e800510c2) (w 0x27c01e865b0082 0x15cc1d9803e809b 0xec3018cfd009a 0xfe02a809f017e)))))) (q (q (q (q (q (w 0xfc04f80bf1a19 0x174030403f80aa 0x2c14e80bf1a1a 0xec467e85fd007e) (w 0x2ea01fc0550076 0xec32c8011032a 0x10404385f28023 0x1a7409c403b93d2)) (q (w 0x33f409786af0dae 0x27c05f803b0022 0x4602a803f19fa 0x1540088187014d) (w 0x2240998bb68023 0xfe62b82848077 0x4bc2f680cb0b99 0x13612685ec8083))) (q (q (w 0x200c442858b13f5 0x224c13d815705a2 0x156008800f111e 0x70402483d301ad) (w 0x241c10b876d0ede 0x2424486890510c2 0x126008861f1606 0x2454499803f1251)) (q (w 0x1ac405b81570ed2 0x294024403f97c2 0x26b401f405d80aa 0x24457e81fd1b3e) (w 0x2f84358805d00e2 0x1d74407405d8022 0xf4c1f9866515fa 0x46423784b91626)))) (q (q (q (w 0x1acc58d897d07be 0x25cc00680110bba 0x23ac0a881fa80c7 0xc9c0ee89e480df) (w 0x24ac04589750842 0xb4c167823900de 0xe5c0e082c71172 0x11d4411891f0a96)) (q (w 0xfc031803d0092 0x55c3c588c513b2 0x2c0c5f0866d0d62 0x41c04e80110c3e) (w 0x12602e805512e6 0x24dc45c823900dd 0x41c024893d1b3e 0x2f84358805d12e6))) (q (q (w 0x22e2024c0550022 0x4bc2f681070472 0x1c404881e280bb 0xfe01f893680c7) (w 0x18c02a801100ba 0x4401f8be10d62 0x1bc15285c680ef 0x1ac40e088b90472)) (q (w 0x41c01f800f17c2 0x44024807712e6 0x11242b3403f80aa 0x1eaa024cb7306de) (w 0x4cc09887bb04ba 0x36427b4055801e 0x202c264810d0d4e 0x276434582d1161e))))) (q (q (q (q (w 0x1be0ab86d5118a 0x206c03bc1350fc1 0x15440182d10a9e 0x55c36a800f1126) (w 0x1bc40e40558022 0x215447e83690127 0x1602c80051242 0x26b204fc2150fed)) (q (w 0x4bc03880910812 0x24dc24f85d11466 0x2f843588059000a 0x2ce02e8906814f) (w 0x2e60088055014e 0x1f5205dca0f03c9 0x2ea051cd9f0146 0x2e405fc0710122))) (q (q (w 0x29e0088055014e 0x1f543fc821508bd 0xf4c1fc891f060a 0x92a05cc8c513b2) (w 0x29c04e803f0c42 0x2dcc66b867100aa 0xe14008803d0172 0x30e053803f013a)) (q (w 0x30c6cf8049126d 0xe1401e8cd70172 0x1d54053803f013a 0x1222024c01116d6) (w 0x1cc15182cf048a 0x6743ad81c11172 0x241c48087c70176 0xf4c1fc8ac911d2)))) (q (q (q (w 0x2741c28973020e 0x23144ec80a7007e 0x2dca039c0490022 0xa941d980730f2a) (w 0x29c003803f19ae 0x243c1008906807f 0x1cc01f890c80e7 0x444b981070092)) (q (w 0xe64427403f814e 0x16ec2ff82eb067a 0xaf439e87650a06 0x1ac453b8d4f0cc6) (w 0xb3c15386d50ed2 0x55c5f0861f059a 0x12610b834911d6 0x23ac35882cd0479))) (q (q (w 0x1ce10b8be10692 0x19ec1e7836f18f1 0xcd204ec1c10682 0xa1a053c6e50e22) (w 0x4c46af40b98e4e 0x1f5c1b683b50f6a 0x1c404887f7042a 0x1a94514811f025e)) (q (w 0x2f8433286b107a6 0x18c400885950c42 0x30e2e88055007e 0x1c404886b10145) (w 0x30c519812f17c2 0x18c4008849f0ba2 0x19a061c055007e 0x1ac43c589a30a96))))))) (q (q (q (q (q (q (w 0x15645f08157007a 0x165c28f83b10b1e 0x165406180550a16 0xa4c5d940c5807e) (w 0x10042d086290b4a 0xd045bc846d057e 0xfb4053875681a7 0x1fcc13683d309a6)) (q (w 0x205c09981310f9e 0xe0420584c90986 0x441d880d3007a 0x3142ca850b0a3e) (w 0x212448a803f00aa 0x360a053c0c311ee 0x16ac5d9820f0546 0x27e46d381cf0b06))) (q (q (w 0x1fac0e081231072 0x2d2c01e8067106e 0x147c1d8800f01a6 0x31428585970c62) (w 0x2f8435886df0186 0x1e2c2a5866507a6 0x15400880a702ae 0x157a062c03f0b2a)) (q (w 0x19c47f82d30262 0x314536809d007a 0x1e2c3aa83d30a96 0x55c5b586650d62) (w 0x16540538be1097e 0xfc28f80110762 0x172c051409d8186 0x207435883690266)))) (q (q (q (w 0x215447e806f17c2 0x44061809d1242 0x27602a803f0c62 0x4bc1d680910f8d) (w 0x29e5508621121e 0x1f1c10785351a49 0xaa43d587890f4e 0x203c09884a50fda)) (q (w 0x242405388ef10ea 0x2f840e086df00e6 0x2434480883b120e 0x147c008800f013a) (w 0x27602a803f0c62 0x70403940a783da 0x240441d89071212 0x1eac59540c3801e))) (q (q (w 0x28a41fb81330526 0xf4c35280af0246 0xa9425f866514da 0x15401f80110b2a) (w 0x243a01fc0a7013a 0x2f840e082a50a86 0x1560078901120e 0x2f8415285431289)) (q (w 0x15401f89211b3e 0xfe04e8011001e 0x664f783ad0031 0xc8c4ba820f0b65) (w 0x1b544f7870d0032 0x24e200cc1c102ae 0xde431f4055819e 0x10a42c181eb1066))))) (q (q (q (q (w 0xd6420b8466813b 0x1bcc1e640a78662 0x1bcc60e8642815f 0x151c1d583f1041e) (w 0x30647880c0818b 0xe9a069c2d30b0d 0x223410b848902d6 0x3c44784430d7e)) (q (w 0x1c434640d58022 0xa3c0b38a8903fe 0x17440bc88eb0526 0x2f8435880d50016) (w 0x10206bc03f0022 0xa3c0b381ff00e2 0x35400588eb0526 0xfc0088be10d62))) (q (q (w 0x2340f4821881b3 0x2f3c1ca82c90526 0x22c4ba866f0316 0x24ac47c8da11266) (w 0x2dc06b80d91232 0x2dac3588b030eaa 0x442fd8be10c3e 0x22e313803f01aa)) (q (w 0x1ac401b806300b9 0x354005801117c2 0x3092045c08b007e 0x356007888f18ae) (w 0x17206bc08b0022 0x2c23c8037012e 0x35c1528011007e 0x23ac14983f70116)))) (q (q (q (w 0xa94008800f0b8e 0x4ba01bc08b01ae 0x1fdc14980711856 0x1afc039405d91d6) (w 0x3c4128887111e 0x22e00880370a3e 0x53408e855d1291 0x1d8c15582eb0b72)) (q (w 0x1b1429a85d50e9e 0x12d430e861907ca 0x11bc239847108ee 0x2d3401e840b00ce) (w 0x169c149825b105a 0x85c47583490c9e 0x17ec00883b1001e 0x1ac40ab87690a3e))) (q (q (w 0xfc30f8a7717c2 0xf4493806681af 0x18c40c806b0262 0x22dc6d0893310ea) (w 0x147c1d880d71232 0x431082a50c4e 0x445f086b1006e 0x147c00880c3007e)) (q (w 0x315c47f4063806e 0x291c099813101fa 0x1ac01e85d10692 0x2c23c8013012e) (w 0x44018803f006e 0x1a52018c08b00c6 0x23e449f8da110ea 0x18c23c85d10062)))))) (q (q (q (q (q (w 0x4401f808b0016 0x85c02e8be08063 0xc40b1808b0022 0x4cc25388028063) (w 0x8543dd85a30ad6 0x55c1918799041e 0xc1524037912a 0x3c01f83b100c2)) (q (w 0x440078885006e 0x265c11a40378062 0x32c171813900da 0x19441318091018e) (w 0x121c02085cd0bda 0x1840058011078a 0x106152803f0762 0x39433088e11905))) (q (q (w 0x10433283d304ce 0x184237800b0022 0xfc01b86210762 0x10f404e40418062) (w 0x8c419c8b7f18c2 0x1c8c28580410a8e 0xec403082a50c42 0x10601f80370062)) (q (w 0x174400580190f01 0xdc01f8d0d0022 0xb4c35c40198062 0x1fdc10a87d70f9e) (w 0x4bc11c80710122 0x19b400c811f0bda 0x3434005801117c2 0x66020803f006e)))) (q (q (q (w 0x24403c81eb0469 0x514212812f004e 0x2dfc3ef801f1652 0x174400c82310672) (w 0x2c008850b1a1a 0x10401f8031006e 0x29c1f881228033 0x113c04385c31276)) (q (w 0x4c4415401f8016 0x1bc530881f07a6 0x216449288ff13de 0x18ec007801f007a) (w 0x2c020801903da 0x23144ec8031006e 0x304191401f807e 0x7c067810305a6))) (q (q (w 0x7b4008800f17c2 0x44026803f0032 0x6401f80370016 0x9e1188044803f) (w 0x1ce466986df05c9 0xe8c01c87d70bd2 0xb82022c23107f2 0x1ce41698cd30dbe)) (q (w 0xe8c01c80450bd2 0x440138097015e 0x640f680410016 0xf41188547006e) (w 0xfc018801f0876 0x45452383c6804f 0x111c39c80d10dbe 0xe8c01c841f0c0e))))) (q (q (q (q (w 0xa4c158842903d6 0x9c1fb891d049a 0x7c118843b007a 0x10400c81ed0e3a) (w 0x6601f80370062 0xdc00580bf0165 0x2e0088019007e 0x7e1078ac906c9)) (q (w 0x142c19c81670911 0xa4c2f48cd2804f 0xb4c062814f0662 0x7c01382a5121e) (w 0x241c0e0800b0a3e 0xc400c88a51076 0x2e01f8011001e 0x1eea008c43306a9))) (q (q (w 0x13c2c5848300ee 0x3c447889302ae 0x12c13040198016 0xa4c5f340198032) (w 0x18ac63f87890806 0x123418586330f06 0x2fec2ce834f068a 0x221c41285fb14e6)) (q (w 0x113c4468003111e 0x29dc0ab86d50866 0x3c5b587550c3e 0x941a98336803f) (w 0x45be80ab077e 0x113444a801f0a3e 0x231433b86d50e0a 0x221c00c804f02ae)))) (q (q (q (w 0x31bc446887f0006 0x113c007888f0016 0x1f4099853c803f 0x96005800f112a) (w 0x9e44586bd074d 0x19cc19681110101 0x88c0558b7d0e8a 0x6340008621096a)) (q (w 0x2254013851f073a 0x1da43828727089a 0x13c46286770daa 0x223400f803d02ae) (w 0xc43f8c6f0a16 0x3c4128887111e 0x600c85fb0016 0x7e59881311b69))) (q (q (w 0x24c43fd80430df5 0x20540988584804f 0x9c32483dd06fa 0x199433b8305003e) (w 0x1c140ab87690e5a 0x4cc6da4031918a 0xf844c188d90302 0xd743e040378016)) (q (w 0x18ac4c4848d0266 0x143c11f82d10446 0xf2c19f8789069e 0xa4c190834b158e) (w 0x185430e846b0baa 0x29dc23784331102 0x187c33286770e0a 0x2c6518403118a)))))))) (q (q (q (q (q (q (q (w 0x28d42ab86ce8073 0x23c4c18038807f 0xfc18a80cd025e 0x328c54e87c302ce) (w 0x13740058019053a 0x184c23340398002 0x61c322863d0f86 0x142c00c80010072)) (q (w 0x2a9c0d4828e8073 0x2cc400f80418566 0x2c332867708de 0x1e245e781528087) (w 0x18cc210817707ca 0x4d408087e71566 0xdc06f8d13039e 0x10c4c183eb07ce))) (q (q (w 0x20bc46588cf0a02 0x425e829d11a2 0x2c0c0ab86d50a16 0x2c01c803d0c3e) (w 0x1af46ee40438032 0x12f40208b4705ee 0xf84005803d0a16 0x884115404188de)) (q (w 0xc401388430952 0x144418284730082 0xf8417a865316ee 0x1cb43b48b030086) (w 0xf425e81570c3e 0x64005850b0072 0xfc18a40198002 0x2c26e865f030e)))) (q (q (q (w 0x19d40b3865e8073 0x24ac5b18933007f 0xe401e800b0083 0x10e000801902c6) (w 0x10c022c50b0979 0x400c81630072 0x28d41a140018016 0x3c442800b120a)) (q (w 0xa4c04785a88033 0x2c0c00c864509fa 0xe4104890d0c3e 0x16d200cc00f110a) (w 0x4d457b87ed0552 0x2434296895f0f8e 0x232400788850096 0xf40ab878b0ed2))) (q (q (w 0x400589090032 0x2414195803e8087 0x3c442800b1192 0x10c1048045120e) (w 0x22144848019007a 0x6005800f0002 0x85c47586c70679 0x31bc0d888930006)) (q (w 0x3c447800b0002 0x2a7c22a81a08033 0x11ac2378aeb0776 0xd246e186810806) (w 0x8e430f8a771606 0x55c3b485a7131a 0x2f8435880b7042e 0x23ac149828f02ce))))) (q (q (q (q (w 0x6c41f08b80807f 0xfc6f781171b3e 0x7ec615825102b6 0xa3c0388167025e) (w 0xa4c4c686b10fee 0x2c475834917c2 0x85c00c844f0b86 0x464523403f8002)) (q (w 0x56c34080df040a 0x2a408b8b808087 0x74c021851f1bde 0x59c06581fb04a2) (w 0x1c4147828b025e 0xd243fb80b70526 0x2f84358821711d6 0x170c005800102ae))) (q (q (w 0xfc2fd8019089e 0x10e0058b86807f 0x2d02022c7f705d9 0x27642338b770806) (w 0x1b5436e846f0e3e 0x29b45238a3f144a 0x2c42025c2170016 0x2c00082fb05e6)) (q (w 0x1b0a026c03f007a 0x68c12d8477059e 0xd2432981b1067a 0x3c02683e111d6) (w 0x410b803f007a 0x1cc0e08048809b 0x3c46b882f1196 0x21540c640498016)))) (q (q (q (w 0x13e1f082170362 0x4026851f0092 0x7cc128828a8093 0x2c55b8b8101be) (w 0x41a488eb0526 0x14ec36282aa809b 0xcf4182818d096a 0x96c32783e10ca6)) (q (w 0x1da42d388eb0692 0x360a02ec21702ae 0x134167851f0086 0x96c2d380b700ba) (w 0xd244ec87690d62 0x23140ab8be111d6 0xf410b80490bf6 0x64000800f007e))) (q (q (w 0x260c69e8bd0807f 0x11bc08c8bed134a 0xd4097846b040a 0x1b5449e80a50bf2) (w 0x197c005800102ae 0x12600c803f02c6 0x1c44fb8afd0fed 0x15540378818809b)) (q (w 0x1340978557022e 0x6402486310e6e 0x2f840b18919109a 0x1260058001007e) (w 0x4d44d28d3d0fe9 0xf448f89830266 0x24f40ab86d50092 0x364a024c03f0016)))))) (q (q (q (q (q (w 0xf6c3ad84cf0422 0x2acc1c789a51032 0x11bc1ac81190cca 0xdfc319846b040a) (w 0x1fd401a812f0daa 0x362c2e685f902ae 0x2c46988b70002 0x12401f81630cbe)) (q (w 0x56449f404d8032 0x1c44fb862115fa 0x1860b18557025e 0xa1c05a89d90b9d) (w 0x26944d0810700a6 0x2bf44fb8133025e 0x112029c163041e 0x18e46989830a56))) (q (q (w 0x1fc393848109d9 0x41c3958287167e 0x4bc4d288191342 0x14c03189f70266) (w 0xd8c0ae87f5137e 0x18447c82050642 0x1343188c430e6e 0x2134000865f02ce)) (q (w 0x2c46981631232 0x12600c8049007e 0x2c01e81630081 0x142404287d08083) (w 0x1ac446981211b42 0x18c439b800b17c2 0x6400080490082 0x1ada00cc03f02c6)))) (q (q (q (w 0x20640998131051a 0x234c00c88f900de 0x401f884d1232 0x4cc35040198016) (w 0x2324484828f02ce 0x203c00788850016 0xd24358829305a2 0xfe4848be111d6)) (q (w 0x92000c0010032 0x7200cc001054a 0x96052801d8136 0x13f40d980950b3d) (w 0x940c381f70c8a 0x23ec01b832e8083 0x2952024c001054a 0x29b436b801d803a))) (q (q (w 0x12415280370cee 0x126000801900be 0x2ccc20184ad0ca9 0x2cca026c44f1946) (w 0x7dc27e809b012a 0x422780190092 0x20940bd8c248033 0x31bc446891f110e)) (q (w 0xf4000800b001e 0x401280498032 0x1a642be8d54804b 0x2c012818709fa) (w 0x9600080490032 0x11bc00f844d004d 0x199433b8031060a 0x55c01b86d50e5a))))) (q (q (q (q (w 0x94152800b007a 0x52200cc0010032 0x13f434c809b012a 0x61c0fb8a51003f) (w 0x6600080490032 0x85c44184371849 0x2c0078c6f03da 0x2f8409b8ab6804b)) (q (w 0xa94025813310de 0x401281ed0016 0x352012c019042e 0xb2018c0190002) (w 0x11d429b81351306 0xb646b8b11119e 0x11d459681351be5 0x85c19580450cca))) (q (q (w 0x64016804f07c2 0xc4012803d0016 0x2c1528ab6805b 0x2dc02e40318002) (w 0x23145f089d90d62 0xc62fd8031001e 0x64012803d005a 0x3c0218072805b)) (q (w 0x147c00588cb105e 0x26040838360806f 0x26b42848071025e 0x24dc1b8896f12fe) (w 0x85c48f88551b3e 0xdc01e851f07c2 0xc400c802d004a 0x6600c8025007a)))) (q (q (q (w 0x6444780010081 0x1c0264025801e 0xa4c3968dcf0e3e 0xb626382b909f2) (w 0x206408380b9095d 0x260c0478133025e 0xddc49f82d3005a 0x22dc0f688f9054a)) (q (w 0x22aa016c8d302c6 0x28e41ea82b30522 0x1b7c396892708e2 0x55c49f82d7130e) (w 0xa945b1808317c2 0x2464495802d007a 0x4007888f11a6 0x64499800b004a))) (q (q (w 0x223c0b188b7003e 0x277a012c00f0032 0x4cc4c18afd0a56 0x36841bb85f11032) (w 0x234c0f688f91266 0x6400080250016 0x9609080848033 0x1f1c0998135060d)) (q (w 0x2f8453486df0a5a 0x2c464890d0106 0x24041528518805b 0x401685fb1076) (w 0xfa016c0191212 0x7dc00f40318032 0x3c00c8885114a 0x6018802d0002))))))) (q (q (q (q (q (q (w 0x660058a350071 0x1f143da82d108c5 0xc5401a865e803f 0xb6005868f040a) (w 0xb4c27a84a11721 0xa82018c32314f2 0xd61918a390422 0x151c00783bd0569)) (q (w 0xef401140378002 0x42a3800f006e 0x1f84241802e8047 0x3c442889304ba) (w 0x72421f402f8002 0xb0404783110002 0x4d4188802f0002 0x12ec1cf402f8002))) (q (q (w 0x2e9423381070806 0x1c0c393891f007a 0x1eec04188c507c6 0x221443f88930006) (w 0x179201bc00b001e 0x175c07f403f89ba 0x243448787ed05a6 0x243c27987ec8083)) (q (w 0x1b54396879d121a 0xf8c48f40438016 0x12649b88d10f9e 0x79a01fc00b007d) (w 0x215446b892f00ea 0x12423a847312ee 0x110401f803d11be 0x231439380830e06)))) (q (q (q (w 0xfe005861f14ee 0x9ac0fc82d10501 0x4c4310803f101e 0x19b40ab86d5006e) (w 0x72c106404997c2 0x1e00381850136 0x83c700856b0751 0xddc3c481b90ac6)) (q (w 0x23bc48382a90162 0x243448288610fda 0x188400380051192 0xdc00086030092) (w 0x2c0418ad5005e 0x32842998a1a800f 0x4c4596866507a6 0x55c396800109ce))) (q (q (w 0xdc00c803d0016 0x108424c85228093 0xcac27a83fb17f6 0x218448382d314f2) (w 0x23244868905121e 0x6401e80491076 0x55c3cc86d5006e 0x2c0418ad5130e)) (q (w 0x291c01f87668093 0x1c02480430262 0x1e017803702ae 0x223435f80b1074d) (w 0x2b542748031112a 0x20c36a872d0f32 0x21fc445889302ae 0x3c4128887110a))))) (q (q (q (q (w 0xdfc01a402f8016 0x215446b87f9128a 0x153c3f940379242 0x291c08388d5102e) (w 0x1b5402c81330112 0x4d4310803702ae 0x55c36a88c513b2 0x10bc1f240378016)) (q (w 0x179c2dc82bb1722 0xb542eb832305a6 0x15a41b98621121e 0x241443089070382) (w 0x240441d88c9121a 0x261c0ab87990f16 0x187c53b808315aa 0x2e6c40b403f8016))) (q (q (w 0x2e6c40440498f9e 0x2efc161404b8f82 0x14243da82d11016 0x1b5402481c10096) (w 0x2f8433686b102ae 0x37cc05140498016 0x17e4097404d8016 0x16400480490232)) (q (w 0x1ac401f8037009a 0x26003802f17c2 0xf402c85eb126d 0x2c4628727005a) (w 0x241a01bc02f0076 0x23244778861154a 0xfe005808315aa 0x1263f3811b0f81)))) (q (q (q (w 0x122027c3b912e1 0x247c220804f0262 0xfc01b804d08ea 0xb401e8be10d62) (w 0x2c003802f0012 0x200c12e8778800f 0x4d43658133030e 0x26000800f011e)) (q (w 0x29e4266847f061d 0x1b7c10f821b09a2 0x75444a8bed15c2 0x1eec31083e317c2) (w 0x221c442887f1126 0xbe005800f104a 0x191409d80bd144d 0x142c5ac84bd0072))) (q (q (w 0x1c0058009005e 0x43409440098002 0x200c24182d10992 0x221444988830fc2) (w 0x4d409986cb030e 0xbe000800f011e 0x2234055891f1309 0xc3dd888307c6)) (q (w 0x3c442887f1126 0x4ec05e40378016 0x12f432287c308ce 0xdc0c3850b16b2) (w 0x1c0058009005e 0xc460640098002 0x1b5446289d909d2 0x2c43f81570f32)))))) (q (q (q (q (q (w 0x209444388850012 0x16b2017c00f1126 0xc619f81bf0552 0xc60188bc9067d) (w 0x108c0cc83af0715 0x155c0128a29144e 0x36ca012c1350016 0x2cb40208ab30062)) (q (w 0x4cc5238135004a 0x1c01786310c42 0x2b842748010804b 0x51c191839b17da) (w 0x8541f186d50e5a 0x224c3dd815700f6 0x3c443888510fe 0x2a7c65040118016))) (q (q (w 0x26345d284030472 0x11bc54d833f0aae 0x214c523804b007a 0x1cb4005813109ce) (w 0x29dc041870302ae 0x8543e7402f8c3e 0x1c40b387f7152e 0xc6358812f0cbe)) (q (w 0xbc260811903e6 0x2c0ab8be10e5a 0x1f52017c49f0022 0x1884017894509be) (w 0x9424f80110c62 0x243a008c0070012 0x188400887c709be 0x270a008c009004a)))) (q (q (q (w 0x4cc3dd807b07c6 0x20c03787031006 0x221c442887f1106 0x24005800f104a) (w 0x1fbc03740258022 0x120c4ae88790fb6 0x1fac03787d8805f 0x1b341e987570fb6)) (q (w 0x409a802f0cca 0x4409981570f16 0x215404988fc806f 0x4cc01b803f9242) (w 0x256443a40378022 0x4cc01b88ef101e 0xc201bc0110012 0x2c0f98a29022e))) (q (q (w 0x1c01286310012 0x112003cbe1006e 0xc8403d821507c6 0x11d401e846b003e) (w 0x12c23781570daa 0x7e01f800b0882 0x940088009000e 0x1ec05d4007806e)) (q (w 0xdc00388c90f8e 0x197a003c00b0012 0x262e685f9082a 0x14243e288750f69) (w 0xf2008cbe10d62 0x4c43f08305174a 0x3ec09987bb07c6 0x1cb4001800b10fe))))) (q (q (q (q (w 0x20c381800f02ae 0xc14019803c804b 0x1f8409987bb07c6 0x55c39680250262) (w 0x3c442887f0006 0x51432f40258016 0x1ecc33f87f08063 0x67c37140338fce)) (q (w 0x28431983231472 0x1b54005882f1196 0x15943e7403782ae 0xbd448587c90f9a) (w 0x11dc1828ca1006e 0x1c401882090066 0x1374011800b025e 0x2b544c387030daa))) (q (q (w 0x1c0ab872d0106 0x188400c803d0dae 0x9409880230232 0x26f200cc133000e) (w 0x27041ff846b0c26 0x4bc101805b062e 0x18a420c87c3002a 0xe465182af022a)) (q (w 0x137414e80230016 0x4cc0038001004a 0x1e142808c7e802b 0x102c26183e511a2) (w 0x28401b88c707da 0x2acc0278397119e 0x1c40198477060a 0xc41048115025e)))) (q (q (q (w 0x4c409985fb0016 0x1cb401e802509ba 0x237c041870302ae 0x8c00c861f14ee) (w 0x5636b8015000e 0x15a41ca81e90eb5 0x223435f8247011a 0xdfc319803514e6)) (q (w 0x1cb456a81310fc2 0x16340ab80830daa 0x221444388250bf6 0x2c43f8001000e) (w 0x15ea00cc015001e 0x3c00185470a16 0x6b45ec40258002 0x30c4012863704ca))) (q (q (w 0x1c00a80190a8e 0x6600780030002 0x20cc5488b510d2d 0x337402883f503d6) (w 0x151c6218183025e 0x29542e6865f022e 0x2c0f980010266 0xe5c2038354804b)) (q (w 0x156c22e83ed075a 0x4043e08ab30cca 0x231438c86d51196 0xc601e800b02ae) (w 0xce00581f30b99 0xcc099850b04ad 0x1c0008131004a 0x9600a800b0032))))))))) (q (q (q (q (q (q (w 0x3a426280470375 0xdfc319821507da 0xc44638ab30cca 0x20bc08087e70f82) (w 0x55c5f086b10daa 0x187c53b88df007a 0x66c3e240318016 0x27a019c7cd021e)) (q (w 0x2322019c03300f6 0x2f8401e80330062 0x4c40838119005a 0xf7c2fc8167025e) (w 0x9400d86310266 0x49400a801903e6 0xc941c940158016 0x148c2b4825f0056))) (q (q (w 0x223444a85250b72 0x220c085862114e6 0x19e40dc88750e2e 0x186430e85d50a6a) (w 0x1e644c38ad514ee 0x187c10782930daa 0x1d6c19f81570106 0x200c01182d11116)) (q (w 0x2094443887f0006 0x231a00cc00b001e 0xb6403788d90c42 0x6e00588cb105e) (w 0x9600588c91012 0x11bc40a850d102d 0x1884013885305b2 0x9409a80f90016)))) (q (q (q (w 0xf1404189870566 0x1c00a801909d6 0x291c2f380268057 0x30140d485d514da) (w 0x1e64015844108de 0x4d407c800b02ae 0xf145538025051e 0x5400c82b309d6)) (q (w 0xbfc32a4025800e 0x824407883d05a2 0x13745538239004a 0x9600380150032) (w 0xe465180cd0cd1 0x6a013c4dd0016 0x2c40480c90526 0xb04188847a8037))) (q (q (w 0xc14220802b87a6 0x4005806908ee 0xbe2018c1570e5a 0xc431088510056) (w 0x6c01e80010016 0x1c00a8019004e 0x2184294401b804a 0x261c149828f02ce)) (q (w 0xb441958083067e 0x23244078905007a 0x5400c800b004e 0x6600d8025000e) (w 0x6200dc18b102d 0x303200cc0070046 0x2094037888305b2 0xb4419f8293110e))))) (q (q (q (q (w 0x3c00380151006 0x231a011c00f110a 0x2324417880900de 0x9a432640258016) (w 0x442086190516 0x8c3478008804f 0x2052004c00b0032 0x1b5440588110036)) (q (w 0x6e0418ad502ae 0xae48288611a91 0x23244048a8311b1 0x24e465e86748063) (w 0xcac4c440339262 0x2a0c0154035902a 0x300c0b38033006a 0xa4c013846f0062))) (q (q (w 0xf43108a47067e 0x2c04189870012 0x1c00a80190046 0x1634149801a8013) (w 0x9417a85fb0002 0x261c30f8a7711be 0x15a00dc03d0106 0xd4168828b0472)) (q (w 0x2f84336828f02ce 0x6c18d833e804f 0xf401280270526 0x29dc004802d11be) (w 0x1c00c80150c3e 0x95461840098046 0x3c001880305a2 0x1c407340038002)))) (q (q (q (w 0x3374358812f025a 0x2645f081671652 0x2c310850b0672 0x1c31885470032) (w 0x4b200cc0010012 0x4e40aa8a470386 0x151c00583c519ba 0x5400480030002)) (q (w 0x144c686401b800e 0x6400d80010016 0x1c00a80090006 0x131c16982788007) (w 0x7b41528883112a 0xa92003c00f0006 0x1c44240098006 0x7b2003c00f1126))) (q (q (w 0x4c402140158006 0xa9409981570033 0x1200dc003002a 0x2edc50140238076) (w 0x11ac20181e700b2 0x8c220846f08ce 0x9646287270016 0x9ac0fc82d106cd)) (q (w 0x6c0128027901e 0x1c0ab86d5002a 0x1401d8018804b 0x1c0ab80150012) (w 0x8c15284e6800b 0x55c3968015000a 0xf40058003000e 0x6c0134005804a)))))) (q (q (q (q (q (w 0x1c0ab86d5000a 0x8541034005802a 0x1400185388033 0xba002c01b000e) (w 0x7c5cf8ab3026a 0x2c5f0866d1326 0xc152801b14da 0x160028015000e)) (q (w 0x24e43eb8ca10031 0x26543dc400791fe 0x40c6124019948e 0x220c0078003000a) (w 0x6e0078885002a 0x6a00fc3d11261 0x112a00ec003003a 0x2c36b801d03ee))) (q (q (w 0x236200ec01b0006 0x4cc00f402381e2 0xf246e7401f854a 0x83c149840f07ee) (w 0xc38e83231472 0x55c36a80010036 0x7c4874025800a 0x140058023004a)) (q (w 0x7400182a5002a 0x61c3048028803f 0x7400f864503ee 0x1400180010016) (w 0x4cc003401b8036 0x34a003c00b002a 0x55c3cc82d30856 0x74003890e803b)))) (q (q (q (w 0xa9402a80230382 0xc0028015001e 0x1472003c00b0036 0x2c46280250e4e) (w 0xa9400a800714da 0x10ac2a4401b8006 0x24523801900aa 0x55c5f087990cda)) (q (w 0xc00780070036 0x13ba001c015000a 0x2b410783e3080a 0xb4c16085c30eb6) (w 0x20c31087031186 0xc0c00085b1115e 0x21f401082fd001a 0x22940058899001e))) (q (q (w 0x17340f640058006 0x21f40028017001a 0x2742002c00f0006 0x55c70d872d0262) (w 0x22fc29a84750f4e 0x1411880650c42 0xc0c0008a55007a 0x5c009830d001a)) (q (w 0x2294005800f10fa 0x2ac45940058006 0x8416080ad07c6 0x22bc19580051142) (w 0x295401e800b1132 0x340008013002e 0x3c001887d114a 0x230c0e086d0800f))))) (q (q (w 0x17b415282391166 0x5c00680070b9a 0x1e007800310fa 0x70409881350021) (w 0x11d43d38e1b1166 0x16c403288bf0a6a 0x295401e80070462 0xc0c00088a5000a)) (w 0x4c17e830d001a 0x2264007887d002e 0xb0006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h29 h31 h32 h55 h59 h75 h79 h80 h96 h112 h117 h125
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2400306 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3943,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1155 u31 31) u55 55),(R Z2063 u112 112),Z3087⟩,⟨⟨(R Z321 u15 15),Z4039,(R Z321 u15 15),(R Z321 u15 15)⟩,(R (R Z1366 u31 31) u59 59),Z2241,Z3439⟩,⟨⟨Z607,(R Z4133 u112 112),Z607,Z607⟩,(R u98 (R u65 Z1694 65) 98),Z2499,Z3683⟩,⟨Z951,Z1875,Z2793,Z3845⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3981,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1200 32),Z2102,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u79 Z346 79),Z4084,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u32 Z1406 32),Z2281,Z3505⟩,⟨⟨(R u79 Z659 79),Z4149,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1746,Z2598,Z3735⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),Z2898,Z3877⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4003,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u29 Z1247 29),(R u98 Z2152 98),(R u63 Z3235 63)⟩,⟨⟨(R u1 Z423 1),Z4101,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u29 Z1464 29),Z2329,Z3579⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4165,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1789,Z2670,Z3786⟩,⟨(R u29 Z1038 29),Z1985,(R (R Z2938 u59 59) u61 61),Z3906⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4021,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1306 18),(R Z2196 u59 59),Z3327⟩,⟨⟨Z501,Z4117,Z501,Z501⟩,Z1545,(R Z2377 u112 112),Z3620⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),Z2719,Z3813⟩,⟨(R u82 Z1107 82),Z2019,Z2989,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3949,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1179 u95 95) u119 119),Z2070,(R Z3094 u59 59)⟩,⟨⟨(R u79 Z331 79),Z4043,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1389 u95 95) u123 123),Z2253,Z3451⟩,⟨⟨(R u29 Z624 29),(R Z4137 u112 112),(R u29 Z624 29),(R u29 Z624 29)⟩,(R u34 Z1719 34),(R Z2537 u117 117),Z3697⟩,⟨Z962,Z1893,(R Z2802 u117 117),Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3990,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1212,Z2115,Z3194⟩,⟨⟨(R Z378 u16 16),Z4089,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u32 Z1413 32),(R Z2297 u61 61),Z3538⟩,⟨⟨(R Z695 u16 16),(R Z4153 u117 117),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1756,(R (R Z2620 u55 55) u59 59),Z3745⟩,⟨(R u82 Z999 82),(R u98 Z1942 98),(R (R Z2907 u119 119) u128 128),Z3882⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4007 u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1264,(R u98 Z2160 98),(R u63 Z3267 63)⟩,⟨⟨(R u65 Z441 65),(R Z4105 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2333,Z3591⟩,⟨(R u82 (R u65 Z864 65) 82),Z1794,Z2679,Z3792⟩,⟨(R (R Z1071 u93 93) u117 117),(R (R Z2005 u111 111) u119 119),Z2948,Z3910⟩⟩,⟨⟨⟨Z288,(R Z4025 u112 112),Z288,Z288⟩,(R u82 Z1323 82),(R (R Z2220 u75 75) u123 123),Z3335⟩,⟨⟨Z516,Z4121,Z516,Z516⟩,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u63 Z2390 63),Z3637⟩,⟨Z922,(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),Z3826⟩,⟨(R u82 Z1114 82),Z2026,Z2994,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3953,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1184 32),Z2086,Z3113⟩,⟨⟨(R u79 Z335 79),Z4047,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2265,Z3489⟩,⟨⟨(R u29 Z638 29),Z4141,(R u29 Z638 29),(R u29 Z638 29)⟩,(R u98 Z1732 98),(R u34 (R u18 Z2557 18) 34),Z3716⟩,⟨Z967,(R u34 Z1906 34),Z2872,Z3863⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3994,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1224,(R u34 Z2125 34),(R Z3199 u61 61)⟩,⟨⟨(R u80 Z388 80),(R Z4093 u117 117),(R u80 Z388 80),(R u80 Z388 80)⟩,Z1429,(R Z2302 u61 61),Z3543⟩,⟨⟨(R u80 (R u79 Z804 79) 80),Z4157,(R u80 (R u79 Z804 79) 80),(R u80 (R u79 Z804 79) 80)⟩,Z1766,(R (R Z2645 u119 119) u123 123),Z3760⟩,⟨(R u82 Z1010 82),Z1958,Z2912,Z3886⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4011,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1286 u93 93),Z2172,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R Z455 u75 75),(R Z4109 u117 117),(R Z455 u75 75),(R Z455 u75 75)⟩,(R u32 (R u29 Z1503 29) 32),Z2343,Z3596⟩,⟨(R u18 Z894 18),(R u34 Z1800 34),Z2690,Z3800⟩,⟨(R u18 Z1077 18),(R (R Z2010 u111 111) u119 119),Z2958,Z3914⟩⟩,⟨⟨⟨Z300,(R Z4029 u117 117),Z300,Z300⟩,(R u82 Z1334 82),Z2224,Z3380⟩,⟨⟨Z528,Z4125,Z528,Z528⟩,(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2446,Z3644⟩,⟨Z935,Z1854,Z2757,Z3831⟩,⟨Z1126,Z2040,Z3007,Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3957,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1192,Z2094,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z342,Z4080,Z342,Z342⟩,(R u32 Z1400 32),(R Z2272 u112 112),Z3496⟩,⟨⟨(R u79 Z648 79),Z4145,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u98 Z1739 98),(R u98 (R u82 Z2583 82) 98),Z3722⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),(R Z2881 u55 55),Z3873⟩⟩,⟨⟨⟨Z146,Z3998,Z146,Z146⟩,Z1235,(R u34 Z2134 34),(R u125 Z3209 125)⟩,⟨⟨(R u1 Z415 1),Z4097,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1442 u96 96),Z2320,Z3572⟩,⟨⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R Z4161 u117 117),(R (R (R u80 Z829 80) u96 96) u112 112),(R (R (R u80 Z829 80) u96 96) u112 112)⟩,Z1777,Z2653,Z3764⟩,⟨Z1023,(R Z1981 u55 55),(R (R Z2933 u59 59) u61 61),Z3900⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4015,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1297 18),Z2185,Z3317⟩,⟨⟨(R Z483 u2 2),Z4113,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u29 Z1510 29),Z2362,Z3616⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),Z2699,Z3806⟩,⟨(R u18 Z1088 18),Z2015,Z2968,Z3918⟩⟩,⟨⟨⟨Z307,Z4033,Z307,Z307⟩,Z1344,Z2233,Z3399⟩,⟨⟨Z565,Z4129,Z565,Z565⟩,(R u34 (R u1 Z1668 1) 34),(R Z2459 u16 16),Z3668⟩,⟨Z940,Z1867,Z2768,Z3837⟩,⟨Z1135,Z2047,Z3017,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3944,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1161,Z2064,Z3091⟩,⟨⟨(R Z326 u15 15),Z4040,(R Z326 u15 15),(R Z326 u15 15)⟩,(R (R Z1367 u31 31) u59 59),Z2242,Z3441⟩,⟨⟨(R u80 Z610 80),(R Z4134 u112 112),(R u80 Z610 80),(R u80 Z610 80)⟩,(R u98 (R u65 Z1695 65) 98),Z2511,Z3684⟩,⟨Z952,Z1877,Z2794,Z3847⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3982,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1202 32),Z2103,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z349,(R Z4085 u112 112),Z349,Z349⟩,(R u32 Z1407 32),Z2283,Z3506⟩,⟨⟨(R Z669 u93 93),Z4150,(R Z669 u93 93),(R Z669 u93 93)⟩,Z1751,(R (R Z2615 u55 55) u59 59),Z3737⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),Z2901,Z3879⟩⟩,⟨⟨⟨Z194,Z4004,Z194,Z194⟩,(R u29 Z1248 29),(R u98 Z2154 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z424 1),Z4102,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2330,Z3582⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4166,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1790,Z2671,Z3787⟩,⟨(R u29 Z1043 29),Z1988,(R u125 Z2943 125),Z3907⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4022,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1316 82),Z2198,Z3328⟩,⟨⟨(R Z509 u66 66),Z4118,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1546,(R Z2381 u112 112),Z3632⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),(R (R Z2721 u55 55) u61 61),Z3816⟩,⟨(R u82 Z1108 82),Z2020,Z2990,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1180 u95 95) u119 119),Z2076,(R Z3096 u59 59)⟩,⟨⟨Z332,Z4044,Z332,Z332⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2257,Z3456⟩,⟨⟨(R u29 Z626 29),(R Z4138 u112 112),(R u29 Z626 29),(R u29 Z626 29)⟩,(R u34 (R Z1729 u2 2) 34),(R Z2539 u117 117),Z3703⟩,⟨Z963,(R Z1901 u117 117),(R Z2804 u117 117),Z3858⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3991,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1214,Z2117,Z3195⟩,⟨⟨(R Z379 u16 16),Z4090,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1418,Z2298,Z3539⟩,⟨⟨Z722,Z4154,Z722,Z722⟩,Z1763,Z2630,Z3756⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),(R (R Z2909 u119 119) u128 128),Z3883⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4008 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1265,(R u98 Z2163 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u65 Z449 65),Z4106,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1500,Z2339,Z3593⟩,⟨(R u82 (R u65 Z866 65) 82),Z1795,Z2680,Z3793⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z2006 u111 111),(R u125 Z2955 125),Z3911⟩⟩,⟨⟨⟨Z289,Z4026,Z289,Z289⟩,(R u82 Z1325 82),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3337⟩,⟨⟨Z520,Z4122,Z520,Z520⟩,(R u32 (R Z1628 u31 31) 32),(R u63 Z2394 63),Z3639⟩,⟨Z924,(R u98 Z1839 98),Z2753,Z3827⟩,⟨(R u82 Z1115 82),Z2028,Z2995,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3954,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u32 Z1187 32),Z2089,Z3117⟩,⟨⟨Z336,Z4048,Z336,Z336⟩,Z1394,Z2269,Z3491⟩,⟨⟨(R Z640 u15 15),Z4142,(R Z640 u15 15),(R Z640 u15 15)⟩,(R u98 Z1735 98),(R u34 (R u18 Z2560 18) 34),Z3718⟩,⟨Z969,(R u34 Z1910 34),Z2875,Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3995,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1227,(R u34 Z2128 34),(R Z3200 u61 61)⟩,⟨⟨(R u80 Z399 80),(R Z4094 u117 117),(R u80 Z399 80),(R u80 Z399 80)⟩,Z1430,Z2309,Z3546⟩,⟨⟨(R u80 (R u79 Z805 79) 80),(R Z4158 u117 117),(R u80 (R u79 Z805 79) 80),(R u80 (R u79 Z805 79) 80)⟩,Z1768,(R (R Z2646 u119 119) u123 123),Z3761⟩,⟨(R u82 Z1011 82),Z1959,Z2920,Z3895⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4012,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1288,Z2174,(R u63 Z3272 63)⟩,⟨⟨Z459,Z4110,Z459,Z459⟩,(R u32 (R u29 Z1504 29) 32),Z2344,Z3613⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1801 34),Z2691,Z3801⟩,⟨(R u18 Z1081 18),Z2011,(R Z2962 u123 123),Z3915⟩⟩,⟨⟨⟨Z303,Z4030,Z303,Z303⟩,Z1337,Z2228,Z3390⟩,⟨⟨Z532,Z4126,Z532,Z532⟩,Z1659,Z2449,Z3651⟩,⟨Z936,Z1855,Z2761,Z3832⟩,⟨Z1129,Z2041,Z3013,(R Z3935 u117 117)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3958,Z88,Z88⟩,(R u32 Z1196 32),Z2096,(R Z3121 u123 123)⟩,⟨⟨(R u79 Z343 79),Z4081,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u32 Z1401 32),(R Z2274 u112 112),Z3498⟩,⟨⟨Z651,Z4146,Z651,Z651⟩,(R u98 Z1740 98),(R u98 (R u82 Z2586 82) 98),Z3724⟩,⟨(R u18 Z973 18),(R u34 Z1918 34),(R Z2883 u55 55),Z3874⟩⟩,⟨⟨⟨Z172,(R Z3999 u112 112),Z172,Z172⟩,(R u29 Z1236 29),(R u98 Z2145 98),(R u125 Z3211 125)⟩,⟨⟨(R u1 Z417 1),Z4098,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1446 u96 96),(R u125 Z2321 125),Z3574⟩,⟨⟨Z830,Z4162,Z830,Z830⟩,Z1778,Z2654,Z3765⟩,⟨(R u29 Z1025 29),(R Z1982 u55 55),(R (R Z2934 u59 59) u61 61),Z3901⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4016,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1299 18),(R Z2191 u59 59),Z3318⟩,⟨⟨Z492,Z4114,Z492,Z492⟩,(R u32 Z1513 32),Z2364,Z3617⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2706,Z3808⟩,⟨(R u18 Z1089 18),Z2016,Z2969,Z3920⟩⟩,⟨⟨⟨Z310,Z4036,Z310,Z310⟩,Z1349,Z2235,Z3417⟩,⟨⟨Z581,Z4130,Z581,Z581⟩,(R u34 (R u1 Z1669 1) 34),(R Z2460 u16 16),Z3670⟩,⟨Z941,Z1868,Z2776,Z3840⟩,⟨(R (R Z1151 u31 31) u55 55),Z2053,Z3071,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3947,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1167,Z2065,(R Z3092 u59 59)⟩,⟨⟨(R u79 Z328 79),(R Z4041 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1369,Z2247,Z3446⟩,⟨⟨(R Z615 u75 75),(R Z4135 u112 112),(R Z615 u75 75),(R Z615 u75 75)⟩,(R u34 Z1715 34),Z2512,Z3686⟩,⟨Z960,Z1880,Z2795,Z3848⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3983,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1205,Z2106,(R u125 (R (R Z3175 u93 93) u117 117) 125)⟩,⟨⟨Z369,(R Z4086 u112 112),Z369,Z369⟩,(R u32 Z1411 32),Z2285,Z3521⟩,⟨⟨Z671,Z4151,Z671,Z671⟩,Z1752,(R (R Z2616 u55 55) u59 59),Z3738⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),Z2904,Z3880⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4005,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u29 Z1254 29),(R u98 Z2157 98),(R u63 Z3265 63)⟩,⟨⟨(R u1 Z426 1),Z4103,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2331,Z3587⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4167,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1791,Z2673,Z3789⟩,⟨Z1046,Z1991,(R u125 Z2945 125),Z3908⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4023,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1319 82),(R (R Z2217 u111 111) u123 123),Z3331⟩,⟨⟨(R Z510 u66 66),(R Z4119 u117 117),(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1548 u93 93) u96 96),(R u63 Z2385 63),Z3633⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),(R (R Z2722 u55 55) u61 61),Z3817⟩,⟨(R u82 Z1109 82),Z2021,Z2991,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1181 u95 95) u119 119),Z2077,Z3111⟩,⟨⟨Z333,(R Z4045 u117 117),Z333,Z333⟩,(R (R Z1391 u75 75) u123 123),Z2258,Z3458⟩,⟨⟨(R u29 Z628 29),(R Z4139 u112 112),(R u29 Z628 29),(R u29 Z628 29)⟩,(R u98 Z1730 98),Z2541,Z3704⟩,⟨Z964,(R Z1903 u117 117),Z2859,Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3992,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1215,(R u34 Z2119 34),Z3196⟩,⟨⟨Z382,Z4091,Z382,Z382⟩,Z1423,(R Z2299 u61 61),Z3540⟩,⟨⟨(R u80 (R u79 Z752 79) 80),Z4155,(R u80 (R u79 Z752 79) 80),(R u80 (R u79 Z752 79) 80)⟩,Z1764,(R (R Z2641 u119 119) u123 123),Z3758⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),(R (R Z2910 u119 119) u128 128),Z3884⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4009,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1277,Z2166,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z450 65),Z4107,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 (R u29 Z1501 29) 32),Z2341,Z3594⟩,⟨(R u18 Z890 18),Z1796,Z2681,Z3794⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z2008 u111 111) u119 119),(R u125 Z2956 125),Z3912⟩⟩,⟨⟨⟨Z293,Z4027,Z293,Z293⟩,(R u82 Z1328 82),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3339⟩,⟨⟨Z521,Z4123,Z521,Z521⟩,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u63 Z2396 63),Z3641⟩,⟨Z926,(R u98 Z1841 98),Z2755,Z3829⟩,⟨(R u82 Z1120 82),Z2029,Z3003,(R Z3931 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3955,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1190 32),Z2091,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u79 Z340 79),Z4049,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u32 Z1395 32),(R Z2270 u112 112),Z3493⟩,⟨⟨(R u79 Z645 79),(R Z4143 u117 117),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u98 Z1736 98),(R u34 (R u18 Z2561 18) 34),Z3719⟩,⟨Z970,(R u34 Z1911 34),Z2878,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3996,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1229 u96 96),(R u34 Z2131 34),(R Z3201 u61 61)⟩,⟨⟨Z402,Z4095,Z402,Z402⟩,Z1436,(R u125 Z2310 125),Z3553⟩,⟨⟨(R u80 (R u79 Z808 79) 80),(R Z4159 u117 117),(R u80 (R u79 Z808 79) 80),(R u80 (R u79 Z808 79) 80)⟩,Z1769,Z2647,Z3762⟩,⟨(R u82 Z1012 82),Z1962,Z2921,Z3896⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4013,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1290 18),Z2179,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z460,Z4111,Z460,Z460⟩,(R u29 Z1507 29),Z2345,Z3614⟩,⟨(R u82 Z902 82),(R u34 Z1802 34),Z2696,Z3803⟩,⟨(R u18 Z1083 18),Z2013,Z2965,Z3916⟩⟩,⟨⟨⟨Z304,Z4031,Z304,Z304⟩,Z1341,Z2229,Z3392⟩,⟨⟨(R Z533 u15 15),Z4127,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u34 (R u1 Z1663 1) 34),Z2456,Z3654⟩,⟨Z937,Z1860,Z2762,Z3833⟩,⟨Z1130,Z2043,Z3015,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3959,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u32 Z1197 32),Z2097,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u79 Z344 79),Z4082,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1403,(R Z2275 u112 112),Z3500⟩,⟨⟨Z653,Z4147,Z653,Z653⟩,(R u98 Z1742 98),(R u98 (R u82 Z2587 82) 98),Z3726⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R Z2884 u55 55),Z3875⟩⟩,⟨⟨⟨Z173,(R Z4000 u112 112),Z173,Z173⟩,Z1239,(R u98 Z2148 98),(R u125 Z3212 125)⟩,⟨⟨(R u1 Z420 1),Z4099,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u29 Z1452 29),(R u125 Z2322 125),Z3575⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4163,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1779,Z2655,Z3774⟩,⟨(R u29 Z1032 29),(R Z1983 u55 55),(R (R Z2935 u59 59) u61 61),Z3904⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4017,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1302 18),(R Z2193 u59 59),Z3323⟩,⟨⟨Z497,(R Z4115 u112 112),Z497,Z497⟩,(R u32 Z1515 32),Z2374,Z3618⟩,⟨(R u82 Z909 82),Z1824,Z2707,Z3809⟩,⟨(R u18 Z1094 18),Z2017,Z2971,Z3921⟩⟩,⟨⟨⟨Z316,Z4037,Z316,Z316⟩,(R (R Z1363 u31 31) u59 59),Z2236,Z3422⟩,⟨⟨Z585,Z4131,Z585,Z585⟩,(R u98 (R u65 Z1689 65) 98),(R Z2461 u16 16),Z3680⟩,⟨Z948,Z1872,Z2778,Z3841⟩,⟨(R (R Z1153 u31 31) u55 55),Z2056,Z3085,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3948,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1177 u95 95) u119 119),Z2067,(R Z3093 u59 59)⟩,⟨⟨Z329,Z4042,Z329,Z329⟩,(R (R Z1388 u75 75) u95 95),Z2252,Z3447⟩,⟨⟨Z618,(R (R Z4136 u112 112) u117 117),Z618,Z618⟩,(R u34 Z1716 34),Z2513,Z3688⟩,⟨Z961,Z1882,Z2799,Z3849⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3984,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1211,Z2111,Z3177⟩,⟨⟨(R Z374 u16 16),Z4088,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u32 Z1412 32),Z2294,Z3536⟩,⟨⟨(R Z694 u16 16),Z4152,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1754,(R (R Z2619 u55 55) u59 59),Z3739⟩,⟨(R u82 Z998 82),(R u98 Z1938 98),(R (R Z2906 u119 119) u128 128),Z3881⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4006,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1259,(R u98 Z2158 98),(R u63 Z3266 63)⟩,⟨⟨(R u65 Z440 65),Z4104,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2332,Z3589⟩,⟨(R u82 (R u65 Z862 65) 82),Z1792,Z2678,Z3791⟩,⟨Z1052,Z1997,Z2946,(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z287,Z4024,Z287,Z287⟩,(R u82 Z1322 82),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3333⟩,⟨⟨Z515,Z4120,Z515,Z515⟩,(R u32 Z1617 32),(R u63 Z2388 63),Z3635⟩,⟨Z917,(R u98 Z1836 98),(R (R Z2724 u55 55) u61 61),Z3823⟩,⟨(R u82 Z1113 82),Z2025,Z2992,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3952 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1182,Z2083,Z3112⟩,⟨⟨(R u79 Z334 79),Z4046,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2259,Z3488⟩,⟨⟨(R u29 Z637 29),(R Z4140 u112 112),(R u29 Z637 29),(R u29 Z637 29)⟩,(R u98 Z1731 98),(R u34 (R u18 Z2551 18) 34),Z3706⟩,⟨Z966,Z1905,Z2871,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3993,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1218,(R u34 Z2122 34),(R Z3198 u61 61)⟩,⟨⟨(R u80 Z387 80),Z4092,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1424,(R Z2300 u61 61),Z3542⟩,⟨⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),Z4156,(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111)⟩,Z1765,(R (R Z2642 u119 119) u123 123),Z3759⟩,⟨(R u82 Z1009 82),Z1955,(R Z2911 u128 128),Z3885⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4010,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1282 u93 93),Z2170,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z452 65),Z4108,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 (R u29 Z1502 29) 32),Z2342,Z3595⟩,⟨(R u18 Z891 18),Z1799,Z2682,Z3799⟩,⟨Z1076,(R (R Z2009 u111 111) u119 119),(R u125 Z2957 125),(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4028,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1329 82),Z2223,Z3341⟩,⟨⟨Z522,(R Z4124 u112 112),Z522,Z522⟩,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u63 Z2399 63),Z3642⟩,⟨Z934,Z1852,Z2756,Z3830⟩,⟨(R u82 Z1121 82),Z2031,Z3004,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3956 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1191 32),Z2093,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u79 Z341 79),Z4079,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u32 Z1399 32),(R Z2271 u112 112),Z3495⟩,⟨⟨(R u79 Z646 79),(R Z4144 u117 117),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u98 Z1737 98),(R u98 (R u82 Z2577 82) 98),Z3721⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),(R Z2880 u55 55),Z3868⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3997,(R Z139 u75 75),(R Z139 u75 75)⟩,(R Z1234 u96 96),(R u34 Z2132 34),(R u125 Z3208 125)⟩,⟨⟨Z406,Z4096,Z406,Z406⟩,(R Z1441 u96 96),(R u125 Z2319 125),Z3560⟩,⟨⟨(R u80 Z814 80),(R Z4160 u117 117),(R u80 Z814 80),(R u80 Z814 80)⟩,Z1770,Z2652,Z3763⟩,⟨Z1021,(R Z1979 u55 55),Z2922,Z3899⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4014,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1293 18),Z2181,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z471,Z4112,Z471,Z471⟩,(R u29 Z1509 29),Z2354,Z3615⟩,⟨(R u82 Z903 82),(R u34 Z1810 34),Z2697,Z3805⟩,⟨(R u18 Z1087 18),Z2014,Z2966,Z3917⟩⟩,⟨⟨⟨Z306,Z4032,Z306,Z306⟩,Z1343,Z2230,Z3397⟩,⟨⟨(R Z534 u15 15),(R Z4128 u117 117),(R Z534 u15 15),(R Z534 u15 15)⟩,(R u34 (R u1 Z1666 1) 34),(R Z2458 u16 16),Z3661⟩,⟨Z938,Z1866,Z2767,Z3835⟩,⟨Z1132,Z2044,Z3016,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3960,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1199 32),Z2100,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z345,Z4083,Z345,Z345⟩,Z1404,Z2276,Z3503⟩,⟨⟨(R u79 Z657 79),Z4148,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u98 (R Z1745 u66 66) 98),Z2594,Z3733⟩,⟨(R u18 Z981 18),(R u34 Z1923 34),Z2897,Z3876⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4002,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u29 Z1242 29),(R u98 Z2151 98),(R Z3229 u128 128)⟩,⟨⟨(R u1 Z421 1),Z4100,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u29 Z1455 29),(R Z2324 u111 111),Z3577⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4164,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1780,Z2656,Z3784⟩,⟨(R u29 Z1037 29),(R Z1984 u55 55),(R Z2937 u61 61),Z3905⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4020,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1303 18),(R Z2195 u59 59),Z3325⟩,⟨⟨Z498,Z4116,Z498,Z498⟩,(R u32 Z1516 32),Z2375,Z3619⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),Z2710,Z3810⟩,⟨(R u82 Z1103 82),Z2018,Z2972,Z3922⟩⟩,⟨⟨⟨Z319,Z4038,Z319,Z319⟩,(R (R Z1364 u31 31) u59 59),Z2240,Z3428⟩,⟨⟨(R Z587 u16 16),Z4132,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u98 (R u65 Z1692 65) 98),Z2488,Z3682⟩,⟨Z950,Z1874,Z2779,Z3842⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2059 u112 112),Z3086,Z3942⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
