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
private def s2400306 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126458467762266) (lf 90119) (lf 90119)) (lf 170428060852274) (lf 53332555817037) (lf 3408193)) (node (lf 117110136348821) (lf 1646787) (lf 108807751456828358694338600) (lf 3375473)) (node (lf 1876149) (lf 7315628109) (lf 134706483716307) (lf 10201374744)) (node (lf 26941189316623) (lf 6241853525) (lf 1056889) (lf 133052584837166))) (node (node (node (lf 4765048839) (lf 1876074) (lf 4765048839) (lf 4765048839)) (lf 8120639529) (lf 6510338139) (lf 3293515)) (node (lf 14429905031) (lf 56630151012359) (lf 1630362445917470762) (lf 3252619)) (node (lf 100617059360903) (lf 114363102478534) (lf 139104933028053) (lf 10469769244)) (node (lf 7583703087) (lf 52232775721043) (lf 3326221) (lf 138550679928886))) (node (node (node (lf 95118293049483) (lf 16643981418) (lf 95118293049483) (lf 95118293049483)) (lf 1548349) (lf 106994141352965631956762658) (lf 3473755)) (node (lf 1286173) (lf 5973286983) (lf 132507057627309) (lf 3473791)) (node (lf 15637815465) (lf 132505178595533) (lf 136905641238713) (lf 14362001443)) (node (lf 1080961228892078224) (lf 66526426882073) (lf 3227941) (lf 16107044931))) (node (node (lf 10035389090457605734408) (lf 4094107697) (lf 1612345848116297766) (lf 3506535)) (node (lf 1368227) (lf 58829979607051) (lf 132507057660081) (lf 9664544784)) (node (lf 4094042157) (lf 63228026183699) (lf 14020102025498824900668) (lf 16643981347)) (node (lf 4094074931) (lf 1117012018962432152) (lf 3359031) (lf 133054732320846)))) (node (node (node (node (lf 1204359) (lf 136354072559706) (lf 1204359) (lf 1204359)) (lf 12416639143) (lf 68725987057749) (lf 3522881)) (node (lf 1253511) (lf 1745097) (lf 132506789404841) (lf 3482023)) (node (lf 56628003282983) (lf 15906480331) (lf 2007157) (lf 131951596797976)) (node (lf 1360112928808026126) (lf 14564368595) (lf 3162371) (lf 13087719478))) (node (node (node (lf 92918464454791) (lf 16242221170) (lf 92918464454791) (lf 92918464454791)) (lf 136901614297257) (lf 6376087631) (lf 3457359)) (node (lf 48932092846089) (lf 118211393167559) (lf 68727060930667) (lf 3506553)) (node (lf 8486285992611741450374) (lf 1712209) (lf 9298262528114529304756) (lf 10469851164)) (node (lf 3288670225) (lf 1540282755513507910) (lf 3490065) (lf 14362894422))) (node (node (node (lf 918828892453732493) (lf 138554572243056) (lf 918828892453732493) (lf 918828892453732493)) (lf 1024061) (lf 1876069) (lf 3375457)) (node (lf 10478164998020038606860) (lf 7047159881) (lf 1135037413527748780) (lf 85771570872336)) (node (lf 3154485291) (lf 132505178595473) (lf 136905573990584) (lf 786467)) (node (lf 7717953587) (lf 53332287234073) (lf 3162407) (lf 16643981379))) (node (node (lf 3422773267) (lf 175930450870320) (lf 127558852821190) (lf 3342697)) (node (lf 368681) (lf 113813212455051) (lf 132506990543024) (lf 138548129792016)) (node (lf 11879686315) (lf 133605361361107) (lf 16980549853) (lf 100067235512366)) (node (lf 7852204085) (lf 51133398278171) (lf 3506487) (lf 14362083414)))) (node (node (node (node (lf 1335435) (lf 15435874400) (lf 1335435) (lf 1335435)) (lf 3825655861) (lf 68725987057693) (lf 3227973)) (node (lf 14429659271) (lf 1026937276964864194) (lf 136905372803241) (lf 3391859)) (node (lf 56628003266567) (lf 15906611405) (lf 68727329415221) (lf 10940022812)) (node (lf 11812593830) (lf 14832836821) (lf 3293443) (lf 12214599734))) (node (node (node (lf 2885902347) (lf 16913309820) (lf 2885902347) (lf 2885902347)) (lf 1116994424494424216) (lf 106390194929471084095537232) (lf 3424599)) (node (lf 1515673) (lf 127008023109831) (lf 68726792478765) (lf 3391869)) (node (lf 7046766631) (lf 62128917192783) (lf 66528306077753) (lf 138548935098396)) (node (lf 97318524526737) (lf 14564384967) (lf 3522841) (lf 1597536))) (node (node (lf 43433863553039) (lf 8389107765) (lf 958565) (lf 3490145)) (node (lf 1286289) (lf 14564335817) (lf 62129722499121) (lf 100065222246416)) (node (lf 90068884478223274941366282) (lf 1080978823225868432) (lf 2072795) (lf 15435874339)) (node (lf 7717937171) (lf 119311441764505) (lf 3359023) (lf 117661569302606))) (node (node (lf 12013707411) (lf 614467) (lf 127008761233574) (lf 3457387)) (node (lf 1384611) (lf 981896882577490058) (lf 64329148555347) (lf 95667712540696)) (node (lf 12685025453) (lf 8043744303020015894674) (lf 1056863) (lf 117659421818926)) (node (lf 16443154611) (lf 12765570287955625000986) (lf 3359035) (lf 14362165334)))) (node (node (node (node (lf 873787397950750854) (lf 16643981408) (lf 873787397950750854) (lf 873787397950750854)) (lf 66524279136281) (lf 139103053717661) (lf 3162439)) (node (lf 14429905043) (lf 56630687899719) (lf 59930565173323) (lf 3228021)) (node (lf 88859811120682653817520134) (lf 12322848423588720623630) (lf 139104933028083) (lf 13087506460)) (node (lf 26941189365777) (lf 14832803989) (lf 3482023) (lf 12214681654))) (node (node (node (lf 13624254603) (lf 136354877866086) (lf 13624254603) (lf 13624254603)) (lf 172627352502314) (lf 12987084341976316444752) (lf 3211609)) (node (lf 6107144219) (lf 8486430125394151096454) (lf 110016824868412175078228012) (lf 3359103)) (node (lf 11879653543) (lf 53331750395921) (lf 13872528070710125199416) (lf 12215148598)) (node (lf 132503030849681) (lf 53332287348821) (lf 3490077) (lf 15435874371))) (node (node (lf 9961593089371192508422) (lf 139100905906333) (lf 2007269) (lf 3342691)) (node (lf 319523) (lf 58829174317131) (lf 13577380161132188794928) (lf 119856431841296)) (node (lf 95668988559498) (lf 63228026200147) (lf 68727329366109) (lf 16107044899)) (node (lf 1089970077883973778) (lf 136903762026649) (lf 3522863) (lf 15369617486))) (node (node (lf 10182981059645284720658) (lf 1663171) (lf 62129454243881) (lf 3244397)) (node (lf 1482921) (lf 7315497035) (lf 1666395641519816754) (lf 113259898847256)) (node (lf 15906218125) (lf 1744981) (lf 8658067553) (lf 15369355310)) (node (lf 9002857885867424759956) (lf 14698569931) (lf 3506491) (lf 138552827412566))))) (node (node (node (node (node (lf 155655) (lf 14630600794) (lf 155655) (lf 155655)) (lf 170428060852262) (lf 68725987057755) (lf 3440961)) (node (lf 954862087250813074) (lf 1679555) (lf 108807751488355205353373736) (lf 3408241)) (node (lf 1026919682631073954) (lf 6241755149) (lf 16309313747) (lf 15369175064)) (node (lf 1360113478899417126) (lf 7852466261) (lf 8657969249) (lf 136351119769646))) (node (node (node (lf 1368199) (lf 16107044965) (lf 1368199) (lf 1368199)) (lf 8120639513) (lf 6510338135) (lf 3342667)) (node (lf 963870386017157254) (lf 56630687883271) (lf 1630362445917274154) (lf 3375481)) (node (lf 127005875364007) (lf 13960339658) (lf 139104933028021) (lf 10469810204)) (node (lf 62125695688721) (lf 48934106587207) (lf 3211535) (lf 13825065027))) (node (node (node (lf 95118293082253) (lf 16912449642) (lf 95118293082253) (lf 95118293082253)) (lf 499765) (lf 106994141370980030466244642) (lf 3490139)) (node (lf 51131384569883) (lf 7047028807) (lf 139104127393965) (lf 3506559)) (node (lf 15637881001) (lf 114912858316945) (lf 136904835801273) (lf 14362632278)) (node (lf 1466419) (lf 66526963769429) (lf 3260709) (lf 16107724912))) (node (node (lf 114910844559501) (lf 175925887434800) (lf 1612345848116068390) (lf 3539303)) (node (lf 1400995) (lf 99739700883462732043010058) (lf 132506789224625) (lf 131951059927056)) (node (lf 3288702989) (lf 102157552558725185994768402) (lf 14020102025498824769596) (lf 16644333688)) (node (lf 7852171315) (lf 1117012018828214424) (lf 3408183) (lf 136353267253326)))) (node (node (node (node (lf 1335431) (lf 138553095848026) (lf 1335431) (lf 1335431)) (lf 12282388647) (lf 53332555767837) (lf 3547567)) (node (lf 1499289) (lf 1876169) (lf 136904835915977) (lf 3506545)) (node (lf 56628540153895) (lf 13758980237) (lf 68727597867123) (lf 133051108442136)) (node (lf 97318524510375) (lf 14832804051) (lf 3187075) (lf 113261912113206))) (node (node (node (lf 1138699) (lf 16643981413) (lf 1138699) (lf 1138699)) (lf 136901614297241) (lf 6376054863) (lf 3490127)) (node (lf 1261056277933662228) (lf 127007486189767) (lf 62129722712141) (lf 3187075)) (node (lf 8486322021408760414342) (lf 53331750412365) (lf 9298276040562678857908) (lf 131951865233436)) (node (lf 7583703081) (lf 1540282755446358086) (lf 3277077) (lf 14630469699))) (node (node (node (lf 25839664226315) (lf 136355683172466) (lf 25839664226315) (lf 25839664226315)) (lf 8389107765) (lf 827491) (lf 3408225)) (node (lf 14832345229) (lf 14027399367) (lf 1974385) (lf 9663963152)) (node (lf 7181017131) (lf 132505178579089) (lf 1121530463204868280) (lf 1335392)) (node (lf 3691405331) (lf 66526963769369) (lf 3211559) (lf 16644595832))) (node (node (lf 5570256915) (lf 175930450837552) (lf 127558852821158) (lf 3359083)) (node (lf 434217) (lf 120410282221707) (lf 132506722107568) (lf 85772107743256)) (node (lf 12684992683) (lf 120410953375891) (lf 16980484317) (lf 11677491246)) (node (lf 7852236853) (lf 51133398212635) (lf 3522871) (lf 14362124374)))) (node (node (node (node (lf 1597579) (lf 868448) (lf 1597579) (lf 1597579)) (lf 3825655849) (lf 105181121517887267174711324) (lf 3260741)) (node (lf 14429905049) (lf 1630279) (lf 8855486620552901755048) (lf 3424627)) (node (lf 56628540137479) (lf 1695823) (lf 112434528969722038816768052) (lf 95667980976156)) (node (lf 11745444006) (lf 16443449557) (lf 3326211) (lf 12214640694))) (node (node (node (lf 5033385995) (lf 15435907174) (lf 5033385995) (lf 5033385995)) (lf 4094058539) (lf 12987084341976450695256) (lf 3473751)) (node (lf 1777817) (lf 118211393151111) (lf 68727060930637) (lf 3416479)) (node (lf 3825606697) (lf 53331750412305) (lf 66528305946681) (lf 11677319203)) (node (lf 132503030849709) (lf 14430134471) (lf 3162395) (lf 1876035))) (node (node (lf 43433863536651) (lf 8389107757) (lf 1876195) (lf 3514795)) (node (lf 1253521) (lf 15638077641) (lf 62129454063665) (lf 13087408144)) (node (lf 96218878664843) (lf 1728595) (lf 1990875) (lf 15436374118)) (node (lf 92487031301390908245950482) (lf 136903762043081) (lf 3440943) (lf 119860592590926))) (node (node (lf 1466515) (lf 680003) (lf 1908841) (lf 3506539)) (node (lf 1417379) (lf 1679437) (lf 64329148555315) (lf 100065759117336)) (node (lf 11879686285) (lf 8929188018558074372242) (lf 25636634718) (lf 119858445107246)) (node (lf 12685090997) (lf 12765570287955624935450) (lf 3391803) (lf 131955757547606)))) (node (node (node (node (lf 2617319431) (lf 16912449632) (lf 2617319431) (lf 2617319431)) (lf 3825639449) (lf 139103053652125) (lf 3211591)) (node (lf 1499271) (lf 56629748359175) (lf 59930565173291) (lf 3277173)) (node (lf 100617059377319) (lf 12322848423588720590862) (lf 136905641320661) (lf 113260167282716)) (node (lf 3288719401) (lf 16443416725) (lf 3514795) (lf 131953610063926))) (node (node (node (lf 13624500363) (lf 138553901154406) (lf 13624500363) (lf 13624500363)) (lf 172627352502298) (lf 1859683) (lf 3359067)) (node (lf 6107127827) (lf 8486466154191170060422) (lf 110016824881924623227781164) (lf 3383707)) (node (lf 12416524455) (lf 62128917192777) (lf 13872528070710125068344) (lf 1597603)) (node (lf 132503030833297) (lf 53332287348809) (lf 3522845) (lf 15436636262))) (node (node (lf 1187857) (lf 138551150149804) (lf 1892455) (lf 3408231)) (node (lf 352291) (lf 58829979623499) (lf 13577380161131920359472) (lf 9664462864)) (node (lf 1417261) (lf 63228026216531) (lf 68727329366077) (lf 16107462768)) (node (lf 1089971177395601554) (lf 136903761928345) (lf 3211569) (lf 126457662455886))) (node (node (lf 99516339658901) (lf 1728707) (lf 66527500755017) (lf 3309933)) (node (lf 1876137) (lf 6241787981) (lf 1666395641519685682) (lf 117657945423896)) (node (lf 1433647) (lf 5973385299) (lf 1056893) (lf 126455514972206)) (node (lf 1499191) (lf 120960977617098) (lf 3522875) (lf 14630518874))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131956025983066) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 170427993702438) (lf 53332555816989) (lf 3473729)) (node (lf 1253523) (lf 1745091) (lf 136905372803303) (lf 3441009)) (node (lf 1368103) (lf 14027432139) (lf 16309313715) (lf 126454038577176)) (node (lf 1360113478899417102) (lf 5973385237) (lf 1056881) (lf 138550143057966))) (node (node (node (lf 1630343) (lf 16108003440) (lf 1630343) (lf 1630343)) (lf 94300641405253634983526424) (lf 6510338127) (lf 3408207)) (node (lf 1253401) (lf 98530627489893313900199942) (lf 1630361895557480490) (lf 3424633)) (node (lf 127005338427527) (lf 13960339654) (lf 136905641074869) (lf 15369207836)) (node (lf 3288702993) (lf 12617996333166656897094) (lf 3326223) (lf 13826023502))) (node (node (node (lf 112711552966797) (lf 133057014022256) (lf 112711552966797) (lf 112711552966797)) (lf 499757) (lf 1035953273856082082) (lf 3244381)) (node (lf 51131384569877) (lf 5973352521) (lf 1135039063399366828) (lf 3539327)) (node (lf 8560118009301034123400) (lf 132505178595529) (lf 136905574121688) (lf 14630469667)) (node (lf 3691421747) (lf 53332287332377) (lf 3309861) (lf 16241279043))) (node (node (lf 14027202705) (lf 1441222253529727024) (lf 1612345298024710182) (lf 3211625)) (node (lf 1466531) (lf 99740291233316286277107722) (lf 132506990739664) (lf 133050571571216)) (node (lf 7315267629) (lf 120410953392339) (lf 14020102025498287898684) (lf 16912449571)) (node (lf 4094107701) (lf 1794139) (lf 3424567) (lf 138552290541646)))) (node (node (node (node (lf 1597575) (lf 827488) (lf 1597575) (lf 1597575)) (lf 101167352135846) (lf 68725987057741) (lf 3178821)) (node (lf 1761433) (lf 1745101) (lf 136904835915945) (lf 3539313)) (node (lf 30239724199943) (lf 14832771277) (lf 66528306159701) (lf 136349643374616)) (node (lf 96768768688294) (lf 16443416787) (lf 3195139) (lf 117659958689846))) (node (node (node (lf 1812062219) (lf 16644874360) (lf 1812062219) (lf 1812062219)) (lf 136901614280857) (lf 53332555800657) (lf 3162451)) (node (lf 1261056277933662216) (lf 113812943986823) (lf 62129722712109) (lf 3219847)) (node (lf 3288670247) (lf 53331750412361) (lf 2039929) (lf 133051376877596)) (node (lf 7583703057) (lf 119311441748167) (lf 3375385) (lf 14631329882))) (node (node (node (lf 25839664226311) (lf 138554706460786) (lf 25839664226311) (lf 25839664226311)) (lf 8389107757) (lf 860261) (lf 3440993)) (node (lf 990895282651824268) (lf 14564270279) (lf 62129722695761) (lf 10939924496)) (node (lf 7181033515) (lf 132505178546321) (lf 136904768684216) (lf 1876003)) (node (lf 7717969971) (lf 103972048106303450790821912) (lf 3309863) (lf 16912449603))) (node (node (lf 5570453523) (lf 1441222253529727024) (lf 1044962122311188646) (lf 3391851)) (node (lf 434221) (lf 120410416439435) (lf 1085497268139327664) (lf 10200834072)) (node (lf 11611234445) (lf 133605092909203) (lf 16980484285) (lf 13087653934)) (node (lf 12416622771) (lf 50033349713947) (lf 3211577) (lf 15369683030)))) (node (node (node (node (lf 1335443) (lf 16107044960) (lf 1335443) (lf 1335443)) (lf 3825655833) (lf 121510733455517) (lf 3293509)) (node (lf 1499283) (lf 47834058006599) (lf 9150634525732254580904) (lf 3506547)) (node (lf 88858040197222780681601030) (lf 44535523139655) (lf 112434676543674628493180980) (lf 100066027552796)) (node (lf 1450033) (lf 14564368533) (lf 3350935) (lf 15369420854))) (node (node (node (lf 5033517067) (lf 131956831289446) (lf 5033517067) (lf 5033517067)) (lf 4093992987) (lf 12987084341976450695248) (lf 3490135)) (node (lf 1946378259) (lf 127007486173319) (lf 68727060930605) (lf 3441021)) (node (lf 7046832169) (lf 62127843434513) (lf 66527500640313) (lf 11678277678)) (node (lf 97318524493969) (lf 118761685926086) (lf 3277083) (lf 1597541))) (node (node (lf 43433863536647) (lf 8389107741) (lf 1908965) (lf 3539297)) (node (lf 10537345169) (lf 15638143177) (lf 13577380161132188991568) (lf 113259361976336)) (node (lf 95669055742114) (lf 50033618231379) (lf 16913416410) (lf 868387)) (node (lf 133602945179827) (lf 119311441666201) (lf 3457327) (lf 13825212494))) (node (node (lf 1728659) (lf 811075) (lf 66528037642343) (lf 3539307)) (node (lf 1482915) (lf 5436448843) (lf 64329148424243) (lf 10201096216)) (node (lf 15906250925) (lf 8929206032956583854226) (lf 8658067577) (lf 11677728814)) (node (lf 12416622741) (lf 12765570287405265141786) (lf 3440955) (lf 133055269191766)))) (node (node (node (node (lf 2617368583) (lf 15436914790) (lf 2617368583) (lf 2617368583)) (lf 8120639541) (lf 1135028616763703500) (lf 3342663)) (node (lf 1761415) (lf 56630687948871) (lf 59930564976683) (lf 3309941)) (node (lf 127005338443943) (lf 12322848423038629232654) (lf 136905641320629) (lf 117658213859356)) (node (lf 26941189333009) (lf 9003002018649834406036) (lf 3547567) (lf 133053121708086))) (node (node (node (lf 111062084059275) (lf 16107044970) (lf 111062084059275) (lf 111062084059275)) (lf 172627352436762) (lf 63229100089443) (lf 3391835)) (node (lf 6107127819) (lf 1646665) (lf 139104396091597) (lf 3408255)) (node (lf 15637749927) (lf 53331750363153) (lf 13872528070709319761976) (lf 13825064995)) (node (lf 132503030800529) (lf 66526963769431) (lf 3178789) (lf 868419))) (node (node (lf 26939175854089) (lf 138551150149788) (lf 57731273482279) (lf 3424615)) (node (lf 417827) (lf 58829979639883) (lf 132507057856721) (lf 9664503824)) (node (lf 3288703019) (lf 50033618214931) (lf 68727329235005) (lf 16241279011)) (node (lf 1482805) (lf 977398781112287384) (lf 3162419) (lf 13825294414))) (node (node (lf 117108525703317) (lf 1859779) (lf 66527500754985) (lf 3342701)) (node (lf 1482925) (lf 7315529805) (lf 1666395090623021106) (lf 119856968712216)) (node (lf 26941189349415) (lf 6241820755) (lf 8658034801) (lf 11677810734)) (node (lf 31339772796967) (lf 1810525) (lf 3350935) (lf 14630559834))))) (node (node (node (node (node (lf 1138823) (lf 133055537627226) (lf 1138823) (lf 1138823)) (lf 12416639155) (lf 68725718605853) (lf 3506497)) (node (lf 14429659283) (lf 1679561) (lf 132506789404873) (lf 3457393)) (node (lf 30239724216359) (lf 14832738507) (lf 1099011914909499570) (lf 10201415704)) (node (lf 1360113478899384334) (lf 7852499029) (lf 1056865) (lf 12214362166))) (node (node (node (lf 13356032135) (lf 16241279077) (lf 13356032135) (lf 13356032135)) (lf 136901614297269) (lf 6376087639) (lf 3440975)) (node (lf 48932092846101) (lf 98531217821732469624815622) (lf 1941613) (lf 3449251)) (node (lf 6715398561535624495238) (lf 13893189830) (lf 9150688575524852891828) (lf 126454307012636)) (node (lf 7583703085) (lf 1540282755513507922) (lf 3375377) (lf 14362001475))) (node (node (node (lf 918828891648401546) (lf 136355548954736) (lf 918828891648401546) (lf 918828891648401546)) (lf 499741) (lf 1089996469384528034) (lf 3318163)) (node (lf 10478164998020038606868) (lf 7047094345) (lf 1080994217999302828) (lf 83572547584016)) (node (lf 1400875) (lf 114912858284177) (lf 136905574121656) (lf 14631067738)) (node (lf 63225610018867) (lf 66526963769417) (lf 3326245) (lf 16241942642))) (node (node (lf 5570207763) (lf 175930450870328) (lf 128108608413863) (lf 3309929)) (node (lf 1859747) (lf 120410416455883) (lf 132506990739632) (lf 136349106503696)) (node (lf 7315365933) (lf 133605092925651) (lf 16980549869) (lf 16912769148)) (node (lf 3825639445) (lf 51133398278219) (lf 3473719) (lf 119861129461846)))) (node (node (node (node (lf 1204363) (lf 1876064) (lf 1204363) (lf 1204363)) (lf 1515577) (lf 53332555702301) (lf 3195205)) (node (lf 12282175623) (lf 1876181) (lf 136905372803273) (lf 3359091)) (node (lf 56628540203047) (lf 15906513101) (lf 66528306159669) (lf 138548666662936)) (node (lf 11812593834) (lf 14295916693) (lf 3260675) (lf 119858981978166))) (node (node (node (lf 5033287691) (lf 16912449637) (lf 5033287691) (lf 5033287691)) (lf 833265998702641304) (lf 70925010313297) (lf 3359063)) (node (lf 1253525) (lf 127008023060679) (lf 68726792478797) (lf 3375485)) (node (lf 3825541159) (lf 44535523123217) (lf 66528306077785) (lf 136349911810076)) (node (lf 91882494582086001678942224) (lf 14564384979) (lf 3490073) (lf 786499))) (node (node (node (lf 43431850270727) (lf 138555109113976) (lf 43431850270727) (lf 43431850270727)) (lf 8389107741) (lf 893029) (lf 3473761)) (node (lf 1286297) (lf 15638012103) (lf 62129722695729) (lf 95667175669776)) (node (lf 7181000715) (lf 941365585509941392) (lf 2072819) (lf 1876131)) (node (lf 63225610002451) (lf 136903762043093) (lf 3244331) (lf 16913031292))) (node (node (lf 1220755) (lf 581699) (lf 127558852591782) (lf 3441003)) (node (lf 10773348927599370633250) (lf 927853687049044106) (lf 1990771) (lf 10939990040)) (node (lf 15906218155) (lf 8929206034056162730178) (lf 1139544861982818492) (lf 113261375242286)) (node (lf 12685058227) (lf 12765570287955625001034) (lf 3326265) (lf 126458199326806)))) (node (node (node (node (lf 1597587) (lf 16241279072) (lf 1597587) (lf 1597587)) (lf 8120639543) (lf 121510733389981) (lf 3342661)) (node (lf 1761427) (lf 56630151028807) (lf 9150666052578913616040) (lf 3178869)) (node (lf 88859811084653856798556166) (lf 12322848423588720623686) (lf 112434676557187076642734132) (lf 10469531676)) (node (lf 3288719405) (lf 16443482325) (lf 3449251) (lf 126456051843126))) (node (node (node (lf 11476770955) (lf 133056342933606) (lf 11476770955) (lf 11476770955)) (lf 3422904347) (lf 12987084341976450662480) (lf 3539287)) (node (lf 1946378251) (lf 7896134315035445444742) (lf 110016382146554406048989228) (lf 3539325)) (node (lf 7046897705) (lf 62128917192781) (lf 13872528070710125199448) (lf 12214255651)) (node (lf 132503030849705) (lf 1777753) (lf 3375389) (lf 1876163))) (node (node (lf 9961448974183116652550) (lf 139100905971869) (lf 1941733) (lf 3162467)) (node (lf 10470228112) (lf 1663051) (lf 13577380161132188991536) (lf 117657408552976)) (node (lf 94569476931722) (lf 63227757764691) (lf 2072701) (lf 1335402)) (node (lf 819754100241744018) (lf 136903762043033) (lf 3506479) (lf 13825253454))) (node (node (lf 1220629) (lf 1630403) (lf 62129454243913) (lf 3178861)) (node (lf 1417385) (lf 6241755211) (lf 1666395641519816786) (lf 13087473688)) (node (lf 15906349229) (lf 8929206034056095482002) (lf 8658067569) (lf 11677769774)) (node (lf 16443187381) (lf 14832853195) (lf 3473723) (lf 136353804124246)))) (node (node (node (node (lf 4764852231) (lf 868453) (lf 4764852231) (lf 4764852231)) (lf 3825541145) (lf 1135028616360984732) (lf 3162443)) (node (lf 1761463) (lf 47834057990151) (lf 1630362445917470794) (lf 3342709)) (node (lf 127005875314855) (lf 114912858300615) (lf 134706483601589) (lf 119857237147676)) (node (lf 3288719377) (lf 1761367) (lf 3383707) (lf 136351656640566))) (node (node (node (lf 9887797121271134789642) (lf 16241279082) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 172626681348122) (lf 106993846205060452603936802) (lf 3440987)) (node (lf 10404368996933625331722) (lf 5436416071) (lf 139104396091565) (lf 3441023)) (node (lf 12416589993) (lf 62128917192721) (lf 136905641238745) (lf 13825761358)) (node (lf 797232803100295312) (lf 53332287348761) (lf 3195173) (lf 1597546))) (node (node (lf 10035244958226898321416) (lf 138551150084252) (lf 1612345848116297798) (lf 3457383)) (node (lf 811043) (lf 58829174300683) (lf 132507057856689) (lf 126453501706256)) (node (lf 7315234859) (lf 63227757748243) (lf 14020102025498824900700) (lf 16241680498)) (node (lf 3825639475) (lf 1117012018962530456) (lf 3309875) (lf 131955220676686))) (node (node (lf 117110136316053) (lf 11953940565911115726914) (lf 108807456308923179341512744) (lf 3285391)) (node (lf 1876141) (lf 5436448781) (lf 16443662563) (lf 10201333784)) (node (lf 26941189349391) (lf 7852433491) (lf 8658034785) (lf 131953073193006)) (node (lf 1396146674501828646) (lf 53332555817045) (lf 3375425) (lf 15369715802))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214636d81a30ee9 0x1b3a429c44f0971 0xc5a42ac1ad0342 0x117a42bc331084a) (w 0x118242cc26f04ea 0xa4242dc0d901be 0xb2c191485d85a2 0xa4c1da485f864e)) (q (w 0x1a9c2e9486188be 0x204423a88188ba7 0x21961e5870490c7 0x1aec2ff486788ea) (w 0x20541e5870890d3 0x1674304486b908e 0x20e443288108c13 0x21b635386a490cb))) (q (q (w 0x9ac29c86038c06 0x1a94353868490df 0x21c60d6826a8d0b 0x17421eac3d50521) (w 0x1a9c32648738d76 0x193629d84370d4a 0x15ca352c4750a6d 0x1a8a43ac59f0d72)) (q (w 0x1aec32448778d76 0x21ee35d86b890f3 0x10dc43ec5730c92 0x17c635d85f090ff) (w 0x3bc30a86470b89 0x197a441c27f1103 0x221e23288858b32 0x15cc43dc87b0d45)))) (q (q (q (w 0x21a42e848898d4a 0x21de43b85e08ba3 0x2172445c13d092d 0x223e192888d860a) (w 0x224635c86bb0d01 0xd0e1a183470521 0x19e21a3c2e90521 0x9fc25c86110d42)) (q (w 0x16a632985a88973 0x9aa449c10f0305 0x1b0c2b948958342 0x225e123872a8d87) (w 0x1f9a44cc33f086d 0x1fea44dc4210846 0x226e44d87e9084e 0x612447c88f064d))) (q (q (w 0x14d426d489d829a 0x1a041358437113f 0x1b7a450c5ff0c92 0x2002451c6d70562) (w 0x1772452c7e70562 0x3bc0e985bd0d56 0x229e10b81fe8bbb 0x22a616784670929)) (q (w 0x22ae1a082e90641 0x139a456c24904c9 0x135a457c4eb061e 0x12a423a853d0d0a) (w 0xd0414848b18aea 0x75a459c2cb0572 0x17c42ff41ed83da 0x139a45bc239116b))))) (q (q (q (q (w 0x48c23548b9890a 0x22f61eb854c9177 0x22fe35886b30c95 0x1d0c00c48c1886a) (w 0x167c35748c38f52 0x231e3298650918b 0x232e21a88c98c0e 0x18aa314c6890c51)) (q (w 0x23362eb862b8ca6 0x18022cbc5970bc9 0x18ea467c6b10d66 0x2346324863b8d76) (w 0x17ca469c59b0bf1 0x234c32148d58d66 0x235e2bd881a91a7 0x6246cc5870ff5))) (q (q (w 0x623a3c7ad0e8e 0x623e7c7670f9e 0x170a3a5c74b0f62 0x1e407785ab0cfe) (w 0x16ae158832080f3 0xf5235fc6bf0ae5 0x16642ea43d187a2 0x109421587e887ab)) (q (w 0x1dc4211877491b7 0x1d3e3a7801891bb 0x10843ff48df8522 0x108440548e1901e) (w 0x1aec2f048e39036 0x239e301853a91cb 0x80c474c8e50bfd 0x166e2cd85e891d7)))) (q (q (q (w 0x18ba318c6a70c61 0x1ce400c462f8d76 0x1a2436047398f12 0x17562b985d511db) (w 0x189a2ecc59d0bb1 0x85c3fb46278c62 0x1e7a478c78d11df 0x23ce3c8878d077a)) (q (w 0x1ac247ac62f0c91 0x4f408148f78d66 0x23ee10b881891f3 0x1ab42df48fd8f22) (w 0x40a2f6c0ef0bda 0x9fa3a1c7ed0e86 0x1d9c08148ff8c1a 0x16542e347679062))) (q (q (w 0x79c440459581de 0x14642a445c784fe 0x116428e88f89103 0x23e607085490a9a) (w 0x1d1a480c3b3064d 0x9a2481c74b0842 0x23542f149059192 0x18f6359863c920f)) (q (w 0x1fba484c5190a89 0x2062485c7f3090a 0x98a486c5870b02 0x1792487c79111d6) (w 0x83c2a445d38ba6 0x244613b82ba8bcb 0x64a489c12308dd 0xaec01d89158246)))))) (q (q (q (q (q (w 0x200215dc3250646 0x1cc248bc83706b6 0x1ae248cc249048e 0x246e2b9826910d2) (w 0x91c393491d84aa 0x2486123872c923f 0x95638982550f09 0x248e13b827d08e1)) (q (w 0x17b641585ed0449 0x1cd639a876d0031 0x1cfe3d2873f0031 0x332492c43d1025) (w 0x4a2493c41b04b2 0xb4c24a412981c2 0x151a494c4e909ce 0x13aa495c45508b2))) (q (q (w 0x1a1a496c2d105aa 0xef43c1492f8b32 0x101c3fd49318ee2 0xd42499c7211036) (w 0x14ea49ac289051a 0x1aec33549378a16 0x1354342853c9273 0x93c0a6823c8d0b)) (q (w 0x24f60cf826a9277 0x19aa49fc6a70d25 0x4fc0df466b90d2 0x158c467826690d3) (w 0x1a4435985e29283 0x158c462868e9287 0x15c40e6824f09f2 0x2316351853c8d1f)))) (q (q (q (w 0x1a124a2c4570991 0x1a162b884a908ea 0x1fea4a3c5ff04cd 0x16224a4c7d50852) (w 0x142de894b8d56 0x143429d494d81de 0x25461e5853a929f 0x802348c6b30d21)) (q (w 0x254e27c89439286 0xe8410088770a75 0xe862b8894309f6 0x210243bc14d0311) (w 0x17441344943842e 0x15c40cf8249030a 0x162c2c480048ba3 0x162e16589108b13))) (q (q (w 0x196a21cc3cb0871 0x23dc341495591aa 0x255e01283248d07 0x162e193858b0645) (w 0x80c2f0859f128d 0x256e0b4815692b3 0x257610a82170e19 0x92413388b50479)) (q (w 0x5343c1495f8ae2 0x205c21287e092c3 0x1e44212878a92c7 0x206421287e292cb) (w 0x1f94212881a92cf 0x108421287d292d3 0xd1414849499292 0x25b6087818892d7))))) (q (q (q (q (w 0x1bea2cec59d0bf5 0x8644a845fb842a 0x25be2cc85e692a3 0xe824b8c1470479) (w 0x108c3e843a18a16 0x85c13549738faa 0x1a1c2cc860492eb 0x25de48381fe8b33)) (q (w 0x1e924bcc1cd09f9 0x25ca4bdc7b1084a 0xe4c293497391b6 0x99c47482008a4f) (w 0x241e483823892fb 0x17dc4bfc6890ce1 0x5c40c74981894a 0x4e40c7498382d6))) (q (q (w 0x25be4b7865e930b 0x128a4c3c1cd0475 0x1acc3364989829a 0x1cfa4c5c5e30cdb) (w 0x35a4c6c74b084a 0xe341b9498f8692 0x264e1a283249323 0x12924cac4e1098d)) (q (w 0x1a9c3374997887a 0x13dc24f86938d26 0x266e2ce82389333 0x267640884211001) (w 0x267e40984211005 0x18b24d0c21712cd 0x11cc22f462d8d56 0x187e355861e9347)))) (q (q (q (w 0x269613f82e30c1a 0x21c24d3c50b0fc9 0x67c37148718ae2 0x5ec0d089a98efe) (w 0x26a642a89a89357 0x15924d6c1050405 0x11cc2a249af8952 0x26ce25484d89363)) (q (w 0xc9a32ec6a70cb9 0xe4414846a78562 0x26de21e8464936b 0x12524dcc0fd0381) (w 0x26ee27284e90282 0x15142a681f70a51 0x1a3e285868e937b 0x1512480c90107f5))) (q (q (w 0x11cc2a649bf8a12 0x50c24949c1841e 0x15324e1c5450a92 0x54c0e0813f0282) (w 0x128a4e2c1910326 0x1bbc00c49c792fe 0x252c30646ef8dee 0x2532306c27f000a)) (q (w 0x6237bc1c50396 0x2e438e40f181e2 0x43c3c0494b8fce 0x80410181cd106e) (w 0x9ac2ff859f0bc2 0x854378459f8ae2 0x114c22245e18ed2 0x1f742128812888b))))))) (q (q (q (q (q (q (w 0x161c48284329393 0x1a2e329868a920b 0x272e2a281430a91 0x23a610088e904d5) (w 0x21ee2b9887b0a75 0x21f421949cd8a16 0x274631e86bc939f 0x100c4e9c57307de)) (q (w 0x11ba4eac4210af2 0x99a4ebc2d30596 0x1322473c58111ce 0x8dc27e44c98622) (w 0xec41ce49d9894a 0x12a424f49db8766 0x277e24284ea93bb 0x27861d488f5086d))) (q (q (w 0xd561ae83550c19 0x6544f1c47309d5 0x88c135853d13cb 0x13940ba84c893cf) (w 0x1a2432049e989d6 0xb7425283ef0ce2 0x640a981028c83 0xa42338c125023a)) (q (w 0x27ae49684e70982 0x64a4f6c40307e5 0x23442194985930a 0x194c34a48d187e2) (w 0x194234ac64309ee 0x6ac26b46518d16 0x191c2e280ef08f2 0x7ac129827f0c2a)))) (q (q (q (w 0x1abc2af85650706 0xcec26a468b8d02 0x166c31a49ef88ee 0x27c619884d48b37) (w 0x27ce08f848908d5 0x4a24fac32d086d 0x1af42b949f78272 0x27ee20889ce93f3)) (q (w 0x1af24fec403139d 0x15cc358c6b10d66 0x9fa4ffc55f0d7b 0x23b432f46178c2e) (w 0x1dfc23a845f0ae6 0x233e46785648cbf 0x10d2476c24904ce 0x13742a24a018652))) (q (q (w 0x1aec32484349407 0x100c35dc5730d72 0x1ae443c8430940b 0x18d632986348863) (w 0x1ac62b986b10ac9 0x15cc11f859d0d89 0x17ae30585ea8d73 0x21e62b982010d8a)) (q (w 0x8ea503c0250769 0xae41da4a09849e 0xcc421a4a0b940e 0x283e0688712941b) (w 0x284610680230251 0x10da509c8c10ac9 0x135434386890c9e 0x1a1e44885728c9f))))) (q (q (q (q (w 0x1532344c47508bd 0x2246246846b0276 0x123450ac11f08d5 0x1846308827e942f) (w 0x286626a86830abd 0x11a42358027056d 0xad615a84709437 0x222e234888b08e1)) (q (w 0x17ce2f986b313f1 0x12142a246b3847a 0x287e2a78784943b 0x158a510c13d0925) (w 0x24c1f14a238a12 0x185413f43e3876a 0x12e60b284b88c2b 0x117c23281310905))) (q (q (w 0x10c62188572944b 0x190a513c3d90a91 0x22243bf46438ca6 0x197e32f877a9453) (w 0xe72514ca290ef5 0x33c3784a2b80fa 0x17ce2f9823a945b 0x27462b989d107e1)) (q (w 0xed2517c29d062d 0x12142724a318562 0x28d611188e69467 0x111251bc21504d5) (w 0x3940ec444581ce 0x49e070812683b3 0x14a21b8c27b06e1 0x39c223452988b2)))) (q (q (q (w 0xade13b82b6888f 0x5521bac27b06e9 0x38c0ab415581c6 0xdbe13d836e82af) (w 0xdda1b9c27b06e5 0x384095437784f6 0x76e07281da8257 0xae2454c4551151)) (q (w 0x3940eb42b984ee 0x14ae22c852a83af 0xbc20acc0e302b1 0x115c26342f184f2) (w 0xbbe13c82ee898f 0x124a446c2791119 0x115424b449388aa 0x131622b84c4892f))) (q (q (w 0x7b224ac4550929 0x9ec4c841ed81ca 0x149e22c85269323 0x5424adc0e312b5) (w 0x15f4352415181b6 0x11fe226847e8d4b 0xa9a28ac4510a29 0x9c417242a784de)) (q (w 0xb8e13882e285cb 0x120a240c44d0901 0x114428b4483889a 0x144e22885128a2f) (w 0x4520e9c0dd03a5 0x113c25d411581b2 0x12de22784b68977 0x4621b1c27306c5)))))) (q (q (q (q (q (w 0x36408b411981b2 0xa9613782a4822f 0x10fa220c0df0881 0x37c221443f81be) (w 0x11602289268887 0x2652493c57f12a1 0x10844f6495188ae 0x22662c18898932b)) (q (w 0x1772459c2771165 0x1d842f645dd81ba 0x19c607186708bdb 0x278215dc0130575) (w 0x10844fe49ed8846 0xd56139835493fb 0x2472468c42111a1 0xefc4f0491d8af6))) (q (q (w 0x22862c088a093c3 0x12345c57b0d15 0x164c00245918b22 0x16362c680048b27) (w 0x3ba002c58f0009 0x16fc077458f8b7a 0x16fe2e080ee8b7b 0x3ba2e0c5c301dd)) (q (w 0x183c13f40ef8b8a 0x9fe309827e8b87 0x15ca2e2c6c50ae5 0x194c2d745738d82) (w 0x16e632985b88b5f 0x16ea2d8c60b0b61 0x1aac32b45bb8c16 0x183e35586188c17)))) (q (q (q (w 0x17222d9c6ab0b65 0x1ab42c645c98d56 0x16f635685bc8b1b 0x1a622e1c6ad0b85) (w 0x1a842df46138d42 0x184635086108b7f 0x1702002c67f0009 0x19fc13f45c18cfe)) (q (w 0x1866323862084ff 0x18522c8c6470b21 0x17f42d046158c8e 0x16962fe85a48b43) (w 0x164a2f7c5fd0bdd 0x38400c45938bfa 0x3d607a801881c3 0x62073c0e70031))) (q (q (w 0x39400c40e381c6 0x3ce079801881cb 0x622fec7530031 0x1d6c00c46218ebe) (w 0x194e38880188c8f 0x6232bc7630031 0x1b3400c467f8eae 0x2e00581028033)) (q (w 0x40a008c0110205 0x1cec0814015802a 0x110613a84408207 0x110a21fc275087d) (w 0x112c220444384ea 0x10fe225843e8883 0x1d3a221c44b0885 0x9f422246998f6e))))) (q (q (q (q (w 0x111e22984468d43 0x39a355c13d1151 0x1edc08140e784fa 0x1ab618789508207) (w 0x18822fec7bb0bf9 0x1f0c32346218f8e 0x194e38c86528c8f 0x19fa32bc7cb0cad)) (q (w 0x1b4c00c467f8f7e 0x1b062bd88ac8033 0x27f215dc0070575 0xb7451746c58af2) (w 0x3dc24a84ea8d9b 0x2822369c94502ea 0x2c07247118172 0x91c13347198022))) (q (q (w 0x1d3e16e89d28e77 0x220a3a9c2c51105 0x17fa3abc47b08fa 0x1a1c26c475b90ea) (w 0x1d8e11a84a28ebf 0x26ea3dbc2e70645 0x5d44a248a9897a 0x15ca456c4e509d6)) (q (w 0x1df43bf89dd12fe 0x274e129859492a3 0x1ac24fec51b1439 0x1352358c77f0952) (w 0x1d6c1354a098d0e 0x233e4678268945f 0x165251cc07506e1 0x1a0c2b04a3b826a)))) (q (q (q (w 0x9ac301853c8d07 0x540058734947b 0x52c4414a3f8022 0x1ac6358877c9483) (w 0x233a521c48513d1 0x139427584a7032a 0x12a43bf48cf890a 0x291e336849e948b)) (q (w 0x158a3afc4a90ebd 0xa8418d4a4991ee 0xa4c18b404f809e 0xfbc32186609497) (w 0x293616e829d08be 0x13a2527c75b04cd 0x23dc0ca8565094e 0x27e248ec9f9123a))) (q (q (w 0x24441924a499492 0xbc4529c00714a3 0x13d41f84a558646 0x235431e85630e22) (w 0x93c43a89f90d5e 0x292c1da44f58172 0x13da388c35307ce 0x18543334a578a12)) (q (w 0x12dc30a867a94b3 0x16f4332847e896f 0x127c4bf863294b7 0xb7414e843d074a) (w 0x12cc4414a5d86b6 0x12a426a4a5f896a 0x298e124891a94c3 0xfba31fc93f0c7d)))))))) (q (q (q (q (q (q (q (w 0x11cc27246958d2a 0x127c0af84ba94cb 0x1de451f4a67894a 0x29a600f82a6947f) (w 0x29ae198831910ae 0x11fa218c3310861 0x21ec29b847f826e 0x7c2c9861c94db)) (q (w 0xc645358361005a 0xcc41f783f310ae 0x106420d82908c3b 0x29be2ca867c94d7) (w 0xfd2538c1bb147d 0x186c5344a7393b2 0x10b42e18319062e 0x10f45394a75878e))) (q (q (w 0xb742168a750e22 0x1c461cf83ff0802 0x1bc406a88551141 0x10dc20283cb0e26) (w 0xd4c1da4a77886a 0x21d44638a7694f3 0x29de3c183310d86 0x29ee1da807506e9)) (q (w 0x10d419980d30d9d 0x29fe243846894fb 0x29f43784a81855e 0x1e0c36188c70796) (w 0x2a0e25880ee94fb 0x49a53eca7d139d 0x1c443be4a858126 0x18ac321893f0cda)))) (q (q (q (w 0x1ddc36186bf13f2 0xedc53e87830ed6 0x279c37847119262 0xca419986cf01aa) (w 0x1e0c36188c7086e 0x171435f860910da 0x1dfc53e84050e26 0x11a2388c71114ee)) (q (w 0xb2c2724a77855e 0xb4c2734a87859e 0x2344984a8989d2 0x2a2e3c183cb0de2) (w 0x29a618c8a69062d 0x287a545ca8b139d 0x2a2c38887810806 0x14f40f485148e23))) (q (q (w 0xbdc18b4a8d8a6e 0x18c41d44a8f85f6 0x24c43b8829d0d7e 0x2a4e2a887729523) (w 0x1852177c30905dd 0x21b45364a95865a 0x154c3c04a6d8d7e 0x19945364a978ee6)) (q (w 0x142c4fa8a6d8b86 0x2a5c2a88785081a 0x1dcc3c1876b0eee 0x2a4426589310e22) (w 0x1e12548c6c3118e 0x2a442048a978aa2 0x14ea548c7110ee6 0x199423fc53708fe))))) (q (q (q (q (w 0x1914209453b8b86 0xcc443f44138c22 0x24c4548877f0c8b 0x13dc03683629523) (w 0x594134406d89f2 0x87407782530ac2 0xb92129c7330eee 0xb9618d8317005e)) (q (w 0x11f423d861504a5 0x1ddc4e6850b0a6e 0x21b42e286090ed6 0x10344fc88f70d7e) (w 0xcb41988a6d0812 0x1024206876b0eee 0x154c3c084370a16 0x231c38887730f06))) (q (q (w 0x1c443b98a970d86 0xd8e198843684a7 0x15821b5c36b0e69 0x10f453a84990492) (w 0xe7c3b587770efa 0x1b4285840d0786 0x1b0c49f88f70c56 0x23fc31686bf13f2)) (q (w 0x1dac3bb840d0a16 0x2a5c1e183c7073e 0x1dcc548878304a6 0xc0425c406d8e22) (w 0x94e23a84d509b6 0x12e618082f7093d 0x1dcc2a9806d0f01 0x1654334406d8e22)))) (q (q (q (w 0x1b60368a7c8c5b 0x1c4623882cf08d5 0x10ca532ca6508bd 0x21c39a4a6d8822) (w 0x1b43ba40878122 0x1d8e3b183f280db 0xe9253ac4a709d9 0x14cc2b14a7d853a)) (q (w 0x12ce25984d49523 0x2a5e14482cb14f5 0x2a6614482af14f5 0x99a53ac47314e9) (w 0x121c4564a9b8492 0x165434f4487850e 0x2a7e1078266953b 0x105e20b84150521))) (q (q (w 0x158c10785090a8d 0x192c30488f704ce 0x233c19484350caa 0x16fc2e78150919f) (w 0x16fe24288ce82a3 0x173e172861f11fd 0x103430fca590901 0x10dc09a82c90812)) (q (w 0x231c26a84d9086a 0x233e2b986c3125e 0x1c4c3c282551239 0x93c509491d81a2) (w 0x10445074a138822 0x1e1448e83330d9e 0x1b3c198877f0652 0x86c2ca491d8666)))))) (q (q (q (q (q (w 0x99c30b8133034a 0x1bc412483c904d2 0x1c4c06880cf0d9e 0x10dc2088409081a) (w 0x231c304891d086a 0x1dac3bb86c30b8a 0x24763c287750e66 0x11ac2348027024d)) (q (w 0x2a4e549891c9543 0x83c551c3b70a91 0x9aa552c267139e 0x25c39a4aa7841e) (w 0x29c41a74a07940e 0x29c627384e5027e 0xa42554c20f0a8d 0xf3c1484aab891e))) (q (q (w 0xe8c27b4aad87a6 0x2ac62458468955f 0x286a53bc48b14ed 0x2a9a559c469059a) (w 0xf641484aa78c12 0xe5c4de43db87b6 0xe44186885c956b 0xa2424789bc90bb)) (q (w 0xdae1b583b4956f 0xb2430fc1350c3d 0x9a255cc4d509b2 0x89c2a34abb8492) (w 0xdf430b4abd8a46 0x1afc49f84f6957f 0x2b0e23984689583 0xfb41da829310ad)))) (q (q (q (w 0x89c2a44ac586a6 0x2b264488a3e958f 0x281419980d10d9d 0x100c3c084f50e26) (w 0x2816114854c89eb 0x2b2e24980f90a51 0xcc425484f11431 0x1d3c16e877f12a2)) (q (w 0x1df43c08a930806 0xc4257860c89e3 0x129424f82a1052e 0x12143bd843d08be) (w 0x1974336899509e2 0x27e41ac83610c86 0x1ddc3a786c30d7e 0x1e0403687330ed6))) (q (q (w 0x2a4c201877d05ba 0x29c43bf44af88e6 0x14942af84a70952 0x1534144828d0a12) (w 0x21d435789bd0a8a 0x1df403683130ef2 0x1e142578a930806 0x2ec2c944af8eea)) (q (w 0xa541fa8617005a 0x28fa278c01f06b6 0x29ea12bc25704b2 0x1dc412b856f0a42) (w 0xffc202871309e2 0x1ccc3b5877707fa 0x13c614983e50f02 0x10c41ad82c10c39))))) (q (q (q (q (w 0x129c25584f10e9e 0xcc442b84d50632 0x116c242848d0efe 0xb7403687330ed6) (w 0x1a0423984af0eea 0x1b0c321862b10ea 0x14963c08a930efa 0x29cc0a783610b25)) (q (w 0x1ddc20083ff0c2e 0x187625287330ed6 0x1dc430e8a790e9d 0xa4c14e82a1052e) (w 0x14943bd843d08be 0x190c32e893f0cda 0x1e0436186bf13f2 0x1dd4549877d05ba))) (q (q (w 0x2b141f7452588e6 0x12fc564499587e6 0x1354161861e9433 0x1dfc198885709b2) (w 0x1dac3bb84a71432 0x292a30fc45b0a5a 0x286627284690652 0xa4c278813b08d9)) (q (w 0x1dfc19888570632 0x1534291861f1432 0x11b61ff84010a8a 0x83c27c823304cd) (w 0x12942a2854d0a12 0x19b4236877b087a 0x1a043158643127e 0x1b0c35f89f90bfe)))) (q (q (q (w 0x1db4223878110ea 0x1dd4549877d05ba 0x11b6292806d095e 0x2654278ca190efd) (w 0x2a6414882f30c3e 0x190c1ad83590ee2 0x1b0c3a786810c56 0x1e041f2877910ea)) (q (w 0x1df416e876d088e 0x148423687751526 0x1b429285450a46 0x8dc27c44af895e) (w 0xfcc25285450a12 0x27e4321893f0cda 0x1dec21e86c30d7e 0x1b4292846d095e))) (q (q (w 0x2a4c3be82dd0f02 0x12be27a8a9288db 0x15ba27ac2491209 0x129c389825784ae) (w 0x10c426a83fd080a 0x21d43bf86810662 0x11cc29f8485091a 0x1e1423683b71526)) (q (w 0x13c2218c06d095e 0xa4c51f88570986 0x2ab455e8469142e 0x11b403687790eda) (w 0x18ac21884af0f0a 0xc4c559406d8d86 0x1db4223843108da 0x1dfc19484ea895f))))))) (q (q (q (q (q (q (w 0xa4c09c8857062e 0x1b4234846b1542 0x111c361862b095e 0x1df2036c4310eda) (w 0x1dd4549806d05ba 0x10c61ad8a7c80db 0x21d432484330ee9 0x11b4261c3b7095f)) (q (w 0xa8414b861c88db 0x1872278c43d05ba 0xc74232832d003a 0x10f423684f1062e) (w 0x24fc336877d05ba 0x27e431586430cba 0x1b43bd86c30d7e 0x1b63c08a930eea))) (q (q (w 0x2a82236c51d158d 0x9242df44f19122 0x121e16884868a4b 0x10da2dfc4c1147d) (w 0x187e11586f1077e 0x99a42bc33114c1 0x153c48e499584a2 0x2e4507406d80da)) (q (w 0x283e1588468923b 0xfea01ac0351349 0x13944f488ad0612 0xd4c50349a58ef2) (w 0x10f422f4a0787de 0x16ac50cc2930ef6 0x28641da4a4b8642 0x275450cc3531462)))) (q (q (q (w 0x1dba538ca4b05ae 0x1df2539c06d0646 0x11cc036876f14e2 0x29c63c086bf0cba) (w 0x6be0d785bd0bb5 0x1e122edc2b30649 0x12a43be4a7194e2 0x157c25384e50efe)) (q (w 0x151428488750d5e 0x270a538c78514e2 0x28641f74a7d8a42 0x165250cca4b05ae) (w 0x8a430b8a3f02b6 0x7343bf876908ee 0x1ddc2b384e50392 0x148c23987330ed6))) (q (q (w 0xa44098835905e6 0xaa423284f709f2 0x1dec53d843d0526 0x153450785090a42) (w 0x111c50c84730a8a 0x1dbc3bc876d0efa 0x190c53883e500da 0x1afc49f865d0d86)) (q (w 0xa2453e41318f02 0x29c608987689433 0x1aea53ec38d0521 0x130c0988a938652) (w 0x29843bf41318eea 0x13c2530c473090a 0x187e530854d0c3e 0x162423982a308bd))))) (q (q (q (q (w 0x13f428480690a8a 0x145a530c43d09ee 0x2b1627b84fd03c6 0x28741a285210521) (w 0x126455c877f0682 0x1dec30f8785158a 0x1a6c539832914c2 0x111c16d88ff04fe)) (q (w 0x1ddc3bc876d0efa 0x1b43b787330ed6 0x19241dc83bb0a5a 0x24fc32e88750d02) (w 0xcc16b89cf0d7e 0x1b0c32183ef07e2 0x4c43b8878106b6 0x292a019c4c30eea))) (q (q (w 0x192432e82e71402 0x21d435f829108e6 0x1df42238a77141e 0x1db43b88a3106ca) (w 0x1b43b787810ef2 0x29861df83a68263 0x29de24282490d61 0x2ae62a6822b09e1)) (q (w 0x1444563c1ab0b29 0x135c2af861702c2 0x1dfc35884a9066e 0x1bc455c8473090a) (w 0x1ddc1dd83b9077e 0x187c35787330ed6 0x1df443a86490d02 0x111c2a88785139e)))) (q (q (q (w 0x1e043ba876d0262 0x4c601987730986 0xa342af88ad1489 0x1de42a289bd0a12) (w 0xdaa30fc7850efa 0x292c22f82ed0526 0x187a1b5c5db087a 0x1df41b584730aa2)) (q (w 0x197421a83290f02 0x21d435f86490d5e 0x1dcc036876f0ee2 0x273c2ad8aae86d7) (w 0x129c274819504d2 0xc8416b8951093e 0x187c239845f0526 0x10f4036876f0f0a))) (q (q (w 0x197443a86af0bfe 0x27e433686bf127e 0xdac2a887810efa 0x192450087730ef6) (w 0x1dd4019813110ea 0xac419240338986 0x1424107854a8263 0x152e1ad83a686d7)) (q (w 0x1bc22adc931139d 0x1cd2043c3cb010e 0x22fc2b1461f8bb6 0x1bc40038a84917f) (w 0x158a043c3cb010e 0x2343784a458a16 0x5742504a4b8796 0x4bc07784ad09ae)))))) (q (q (q (q (q (w 0x143c29e84610c2a 0x11d419d83370a1a 0x1dac3bb877f1452 0x1a8c340843d0e66) (w 0x19b435f865d10ea 0x186a514c77b13f2 0x2a2c3ba461b8b86 0x69c56340338066)) (q (w 0x11f40858460950b 0x17760ef85dc88fb 0x144a545c2d70645 0x26d2557c6150d3a) (w 0x280409849b5860e 0x151427f8ab8958f 0x1dc41df86f114ee 0x1dbc1db887d158e))) (q (q (w 0x13fe3c2878300da 0x1d8c1c182db155d 0x190c33689ef0abe 0x27e412586810d5e) (w 0x12a435888750d86 0x1ddc2a987730efa 0x1e143bf84ef0ed6 0x144a27fc4ff0ef6)) (q (w 0xe0c55746b1953a 0x21f62b2855f03d6 0x1dd401984ff095d 0x135227fc0330a9e) (w 0x21d42af86810a5e 0x1dfc3be84a91182 0x1b43b781310652 0x230650f852d1262)))) (q (q (q (w 0x1a0426a83370d15 0x1e143be84a910ea 0xf1c399876b0eee 0x12bc460877b08ea) (w 0x13fc3bf87750066 0x139227fc0330a9e 0x12142d5868b8612 0xba419148c18682)) (q (w 0x29de1a0896a943f 0x28745188501141d 0x81c2834a9d890a 0x81e1b3851b0a92) (w 0x187e1a08a1f0c3d 0xa441a2848f1159 0x147409f85be958f 0x153427284eb115a))) (q (q (w 0xbc22dfc485143a 0xa241918a530aa6 0x287c5634ac9958e 0x1de404c82070e6a) (w 0x1e0c54e876d088a 0x1b43b783b70bb6 0xdb424c8860959b 0x1dcc50f861f140e)) (q (w 0x129c27284730aa6 0x1ddc21a82c510fa 0x1abc32484ef0ed6 0x1974361864310ea) (w 0x1df454e877b0d7e 0x1b43b78783076e 0x1cc0f6436d85e6 0x146c0f6c5490a0e))))) (q (q (q (q (w 0x2b341b68ac706ce 0x1db422287850ef2 0x1dbc3c183b7153a 0x81c0f6436d80da) (w 0xd0456383670a36 0x1db454e844506da 0x1e0c036876f0ef2 0x6c02f41ed876e)) (q (w 0x1b3c2c9803f003a 0x1dac48e80bd0172 0x65423185a10e66 0x13a41ae83a308e6) (w 0x12c41f783f309ca 0x21f43b982d70612 0xbcc3db83230c2e 0xeec277876b0eee))) (q (q (w 0x2b243bd87710772 0x169c35786430cba 0x16fc43a86c30d7e 0x1e143bc876d0efa) (w 0x1dbc3c183b703da 0x1dd42578a9300da 0x13aa00dc4ff0066 0x153c00d403f827e)) (q (w 0xd9c53b401b8066 0x1de43b68a310262 0x1d8c16b8a7280bf 0xca44dd84a70aca) (w 0x18f42968779086a 0xc920f6c9f90cda 0x10d40f683290552 0x1df443a86490d5e)))) (q (q (q (w 0x1dbc02f85530ee6 0xc24369405f80da 0x17e02f878483db 0x22b2103c52d0ab5) (w 0x7b44dd435d8d16 0x17e02f820683db 0xa1c19282cf1159 0x130c02f4207868a)) (q (w 0x6c27f80330eea 0x1a7200dc0330a9e 0x27bc01a40338c2a 0x2544336892f0942) (w 0x1ddc21e89f90ae6 0x1dfc254806d0ed6 0xef421b40358efa 0xdb62428a0e80bf))) (q (q (w 0xb9c22f84731159 0x12be19283230526 0x283c2388489010d 0x21e1b687830562) (w 0x10dc29b82c70a75 0x25f21b6c6490d46 0x1da42f08249039a 0x233a261c0cf013e)) (q (w 0x192419f8899077a 0x1dfc01a84a910ea 0xd63be876b0eee 0xe9419483531349) (w 0x1b0c3248635086e 0x11a4149848510ea 0xd43b68447090a 0x130c3b880d10d9e))))))))) (q (q (q (q (q (q (q (q (w 0x1e043b984110e26 0x6c2018409081a 0xea227fc7750f0a 0x1ddc29b853b0586) (w 0xea229dc45b0ed6 0x10dc19483250526 0x18bc29d86a9118e 0x13fc3c1850b06da)) (q (w 0x132c3b5877708b6 0x1dc406886cf006a 0x1dbc20887130986 0x1024206878100da) (w 0x1dd43c2801b0806 0x13fe0a784a486db 0x197421b8329095d 0x10f443a86bf0c92))) (q (q (w 0xd43be836d0ef6 0x130c3b880d10d9e 0x1b43b784110e26 0x102420687810ee6) (w 0x1dd43c2801b0806 0xd41df8a2c806b 0x1c4c3c084c30ee2 0x1dd400d87850822)) (q (w 0x1e1420187730aa6 0xc9201ac01b0eea 0x21d432484370652 0xdd21b6c06d0ede) (w 0x1d451844c38712 0xac41b687748a77 0xdb63b8806d0ede 0x117a2adc30505e1)))) (q (q (q (w 0x187426684610042 0x28a456283e7093e 0x190c3bd8557087a 0x27e4348866d0d86) (w 0x185434e86bf0cba 0x1dac3bb877f0676 0x6c3ba840107fe 0x21d432484370efa)) (q (w 0x127a266c775006a 0x11cc27284a71516 0xca4192829308be 0x1924336865d086e) (w 0x10f443a89f90d7e 0xdb43bd84cd0efa 0x1dbc3ba87730f02 0x8242a4436d80da))) (q (q (w 0x222c09e8023024e 0x11a40438a7b071a 0xac45188a9908e2 0x29c2043c3b70ef2) (w 0x13dc1f3861d013e 0x11cc16485450a12 0x197c22f84650f06 0x10f41db801b0eea)) (q (w 0x1a4433686c30c86 0x1dec35f865d13f2 0x11d453c8ac4899b 0x1a74152802108c2) (w 0xb0447f86150c1e 0x1ddc3bf84cd0526 0x100401a85570ed6 0x1dc43ba801b07fe))))) (q (q (q (q (w 0x1a4421e83b700da 0x1dec35f865d13f2 0x272c5018256899b 0x292c3c142578a42) (w 0xd041a2829104ae 0xff43bc876d064a 0xedc3b984050e26 0x13dc1f38a6684af)) (q (w 0x199c33d8a250a5e 0xa4c22f82c90c2a 0x197426684cb04ae 0x27e435f866d0d22) (w 0x111c043877b087a 0x1db43b8836d0efa 0x1b43b7876b0eee 0xffc20080350aae))) (q (q (w 0x1dd400d87730f02 0x11a416a888a80db 0x1b0c31a83a6810f 0x1e043b9825786b6) (w 0x247442a436d80da 0x136c562849907ea 0x1a04321869109aa 0x1dfc43a86c313f2)) (q (w 0x1dd400d83ff0aae 0x2ae424284730efa 0xf9e3c0876d088e 0x10f44fc86911589) (w 0x1a741f3877b0efa 0xeec1df86150de2 0xedc21683bd1262 0x1b41cf835b06da)))) (q (q (q (w 0x1ddc3b9840107fe 0x155c00d87750ed6 0x2ac200dc781006a 0xc3c148406d8556) (w 0xd42a8801a86db 0x14f4269826a8037 0x231c43685ff086e 0xf9e36186bf10ea)) (q (w 0x226424cc65109b5 0x153c00d44cd867e 0xd6c1d2401b806a 0x14be28588e6806b) (w 0x234c11e45a18492 0x16fe0e1820c8b4f 0xc922f0c2411235 0x2e41f8461d859a))) (q (q (w 0x194629185488c3f 0x139232fc62b0ce5 0x117a345c2910622 0x161c00d46a992de) (w 0x1214234401b8eea 0x1c4e2a989bc8da7 0x14a23b1c53f09c9 0x126421b476d8726)) (q (w 0x1de612785648933 0x382023c30b008d 0x1b42185c02300ea 0x100c27a477f81a2) (w 0x79c033807889eb 0x4cc0b180a7070a 0x9a406480c707e2 0x18242dd863b04ce)))))) (q (q (q (q (q (w 0x19e12386550c92 0x58c17f83850b8d 0x1e606480c70266 0x1e7a053c0cf0e29) (w 0x23437940c78446 0x58e12382688193 0x79e20188cb1575 0x1e7c47983cb0191)) (q (w 0xbfe0a3818e8193 0x26ca1c2c0d10e29 0xf2c4e743f18b32 0x16ee10e89948b33) (w 0x94413381e90ac5 0x65c0cd858e8b8f 0x90c10d82668c77 0x65c0cd80ee90ab))) (q (q (w 0x54008873890c3 0x8842ca487d8f2a 0x233e20288d09197 0x63a43ec00b10f9) (w 0x6cc0c748d18372 0x11a42a9844691a7 0x24762a887a091cf 0x24c64c2812b0325)) (q (w 0x25460c8895b0325 0x1e8245fc50b117d 0x6424b7c79d0a9e 0x47423549958372) (w 0x26ee1c48a38934b 0xf7e1ef828907c1 0x21f2019c0331519 0x11d451e43e18f2a)))) (q (q (q (w 0x4f4095487d8342 0x28960b884e8940f 0xa42514c0b91275 0xf5c37f42ab8556) (w 0x2992516c21511fa 0x19742304a39910a 0x2ad42a24a3d8cde 0x26f456589c29497)) (q (w 0x299618583b4937b 0x206a533c1cd0401 0x6cc4944a718aa2 0x8644a94a7381ee) (w 0x22144d14a798a16 0x80428485e70a8a 0x93c390495392a6 0x268e1fe84150ac6))) (q (q (w 0x28f2546c4e3031d 0x277440d4a3d820a 0xbac04e898c9527 0xbae4a48973012e) (w 0x25242a8824912d1 0x15c410a897c92d3 0x258c0e6896912fb 0x25944b4c9490aa6)) (q (w 0x25cc04686ff013e 0x23a610a88e8931b 0x1d2a475c8eb04d5 0x1cc0724a9d813a) (w 0x28c06983509563 0x119c091894509ce 0x24440c7819102a6 0x23f44874ab58596))))) (q (q (q (q (w 0x138c23581050246 0x6540328935143a 0xa341c48249156a 0xecc1b989111322) (w 0x1ec422382cb0e96 0x76c0fc490f9036 0x4412f808b0162 0x24d40db81b301ae)) (q (w 0x29e440c499180ca 0x281c0e6843d0a8a 0xac437f87911022 0x64455a808d013e) (w 0x107c1cb83991322 0xfec186885d082e 0x204c40b881b121e 0xc8c16585530aa2))) (q (q (w 0x203c3a582ed064e 0x2542487c98d0f62 0x239a011c0070046 0x194498893509c6) (w 0x241a4adc32512b6 0x7343908205049e 0x154c1fb8817019a 0x51c0ab816d1306)) (q (w 0x154440d895b031e 0x2543c8806f0f62 0x243c0078951020a 0x55a037c98d0046) (w 0x2544498812b01ee 0xa4416988e682db 0x1ec4407832500de 0x3c04a816d05ce)))) (q (q (q (w 0x1be4c68023121e 0x51c0c781951575 0x22b440a84a90946 0x179c472897f0bfe) (w 0x206c40b81cd040a 0x119c18f85510aa6 0x2544082816d00de 0x15c416b82e71026)) (q (w 0x243c04a8791001e 0xe82037c98d0046 0x734525881911f6 0x254440b881b08ce) (w 0x154c2a8885d1222 0xc9c19183fb0596 0x2543f4879100de 0x243c007809700ea))) (q (q (w 0x26343d8880f0046 0xc9c2ad832480df 0xc7e258856082db 0x153c284824511c6) (w 0x205c2c485070b1e 0x70c0e681c50396 0x80c100810b0226 0x17fc30088e511ee)) (q (w 0x2674222821504d6 0x204c19382b10766 0x6440c981950076 0x20343d887af0ae2) (w 0x1e4404686ff0e92 0x25c3a5802b013e 0x2634011806f1136 0x26744db88168743))))))) (q (q (q (q (q (q (w 0xc9c14982b10a9e 0x63c40d803b1026 0x9ac13381950492 0x179c47288850bfe) (w 0x1bfc2b882150406 0x1d2c04f8791011a 0x8c037889b012e 0x1be1d08105131a)) (q (w 0x15c4123821512b1 0x108c04e87d08743 0x23a21fbc06f084a 0x23437c855b8ae2) (w 0x10943e88191032a 0x258c0e6806f0846 0x2aea473c9490aa6 0xcfc1f8c1ad07e2))) (q (q (w 0x268449b48e98ae2 0x1392483c57112ce 0xc441868a43140e 0x241c55682eb07f6) (w 0x73410288e50d46 0x25243ec855312c6 0x239c08281fb12f6 0x1f441d783b70aae)) (q (w 0xfdc0378423084a 0x259c1e5890685d7 0xed42338a0a8623 0xa441a78365115a) (w 0x281a483c97b1292 0x241c1468713090a 0x23943518311156e 0x154c4b181cd040a)))) (q (q (q (w 0x7ec4a487d905d6 0x23437c88e7020a 0x109421187d107ee 0x1f7a175c55700de) (w 0x109436a82eb11d2 0x1c6a175c9c900de 0x1f92188c0d10742 0xc444a482eb0aa2)) (q (w 0x108c3e8808d0df2 0x1bc21288e7020a 0xbac04f896485d7 0x1bc21284230fa2) (w 0xdcc18683fa85d7 0x11ac271893506a2 0x154c0c8844700ca 0xc8c16589110246))) (q (q (w 0x1ea446182ed064e 0x108c04f80950136 0x1fca188c2eb00de 0x1fe41f8846b09c6) (w 0x1b5c2a98551088e 0x108c2b889110fe2 0xb2c194801300de 0xc8c0c88065064e)) (q (w 0x156a1fbc2eb05da 0x20a43818795039a 0xecc1fd80d7082e 0x1941fb808d0aa6) (w 0x4c1888191032a 0xbb419383230596 0x25744ac43f785d6 0x88c34247138ae2))))) (q (q (q (q (w 0x1e6437987970f36 0x1a163d0879f0192 0x139c34289190e25 0x154426484171496) (w 0xfec0a9818b01f6 0xec44988a070256 0x2342a982b10766 0xc8c16583290026)) (q (w 0x1a1608282ed064e 0x23bc48c850b1281 0x1fd43fc84110fee 0x154c2a8871d0a9a) (w 0x33c05980b108ce 0x1a143c680a31222 0xc9c19182cb07ee 0x108c2b8800f05da))) (q (q (w 0xfde18882eb00de 0x1a1612481cd12f9 0x1e3434285510ff1 0x230c04286fb0622) (w 0x1bc21187f507ee 0x3840c943118aa6 0x9e4193468581c6 0x25c342471384ee)) (q (w 0xbac38983f70622 0xec49840238046 0xc4619283230562 0x15821fbc4e30a89) (w 0x238c2c882491506 0x153c284810b0226 0x239447b85070406 0x72c2ff8601100e)))) (q (q (q (w 0x9ac0e181c5039a 0x1ff42b882150ab6 0x23437e87ab0e8a 0x200c4ce802b0f1e) (w 0xc9c1d98713088a 0x1d1c04f89310076 0x1f9c175809d012e 0x1bc21184210046)) (q (w 0x8544754445832a 0xec0c9810511cf 0x65422282b1064e 0x1e3c04686fd0ae2) (w 0x27404b8747013e 0x108401184230fce 0x238a222c2eb00de 0x10f412488070a9e))) (q (q (w 0x22142ff846504ce 0x85410185e711ca 0x1e3c04686fd0ae2 0x22941498803020a) (w 0x6440c7803b064e 0xbac04e8747088a 0x8c3f3809f012e 0x8e03784230842)) (q (w 0x11a4238813d024d 0x49e0a6818280df 0x1e42175c14d1025 0xd2436d4445945a) (w 0x238e0d0819f102a 0x8ea474c2ed0e95 0x25c37748ef92ee 0xac423849078df6)))))) (q (q (q (q (q (w 0x24de158806e921f 0x1dd24a4c95508c9 0x25324aac0230342 0x13ea4acc1110212) (w 0x1a0c26b495b839a 0x15342a484730a12 0x25542b888ea8d07 0x1dd404f8791021e)) (q (w 0x23437f82150046 0x239a475c09f0f22 0x1dcc0d086fd021e 0x23ac21080230ae2) (w 0x186c1524963811a 0x12d426c42a584de 0x18142c8892f01de 0x71c0e781130216))) (q (q (w 0x85447388710f02 0xac0d685530ab6 0x1ddc3b587330e6a 0x68c47341c78ae2) (w 0x15c419f81c7021e 0x68e04e80970046 0x43c0e3c1a111cd 0x1e0225ac571039f)) (q (w 0x9542a9897d039a 0x68c25a86cf01a2 0x26bc38341a38046 0x684134860111ee) (w 0x68c37885710492 0x1cd20d1c08d0046 0x240417686ef096a 0x23ac01181a307fa)))) (q (q (q (w 0x258c04e808d012e 0x95618683508347 0x15c43c281cf0e1d 0x68e0d1808d0046) (w 0x12d61e582231161 0xff4254857111d9 0xec4341455b8f42 0x156c1078249064e)) (q (w 0x15c40d084b50f3e 0x10843c782ed1202 0x1bcc3cc87a10952 0x25c046809d0e72) (w 0x68c011876911d6 0x15443c741a3813e 0x27c3c88421096b 0x1a4427d455b8346))) (q (q (w 0x68e2a881a28c37 0x1b62341c5d90305 0x156a367c6db0842 0x1bf20e7c571039e) (w 0x1dca2adc6ff0842 0x73c399c7750842 0x23401181a30ab6 0x73e0e681fe8347)) (q (w 0x114c22a8a0f1039 0x1bc17680e68ed7 0x167a3b9c2b10d4e 0x1dec3cb81a1042a) (w 0x1dcc2a9808d0e0a 0x25c04e8023013e 0x68451b459f8346 0x129433a86090eeb))))) (q (q (q (q (w 0x156c16b8571029a 0x1bc4cf843b011a 0x8c158809f013a 0x68c2cf899d0d4e) (w 0x1e44210878e8347 0x1cce01187328eef 0x27c2cf87770346 0x205421088048347)) (q (w 0x205c21088068b3f 0x23ec210880890e3 0xc94455896a9163 0x287c14848ab8026) (w 0x22ac15882a91166 0x85410148ab8026 0x118c33185eb11d7 0xa4c158899d021e))) (q (q (w 0x156c399809f0eee 0x26024b1c473011a 0x26741208239087a 0x534037856f039a) (w 0x267c223855510e2 0x13741b3838d0716 0xc9c19283b505ae 0x27c3bb802312c6)) (q (w 0x240c45580130e66 0x68c2cf809d012e 0x1534458496391c2 0x2062458c20f0432) (w 0x60a4b3c8090842 0x534367896b833e 0x21c42a788ad0692 0x25de399899f087a)))) (q (q (q (w 0x53419382d70949 0x267421e84650526 0x1ccc2238871141e 0x27404b89030026) (w 0xac42374871933e 0x414087899d12f7 0xd9c223497d8e66 0x26060098a31126e)) (q (w 0xa4c1da836710e1 0xf54146897708ca 0x80c2f3897f110a 0x156c4b188b112fa) (w 0x26044ce8777011a 0x25c48188e11156 0x27c0d1859f013a 0x1740c148718046))) (q (q (w 0x16bc056814d12da 0x80c2f385e907aa 0x8641db8733021e 0x238445583cf12ce) (w 0x27c3bb808d0ab6 0x27404b8903133e 0xec419283490d9e 0x1760d1859f10e2)) (q (w 0x80c29e847312f9 0x19d433785eb10da 0x24dc21d814d094a 0xb5c4cf805d133a) (w 0xec44b383270432 0x22ac43883cf076e 0x1ddc47080230ae2 0x68c2cf8733013e)))))))) (q (q (q (q (q (q (q (w 0x25c481808d0ab6 0xe84395405d813a 0x68c4128709082e 0x9dc02e8901011a) (w 0x8e2056c3270552 0x93c21e81cd1292 0x213c420884b12c2 0x205c28589a28743)) (q (w 0x231c47b84391036 0x86410185e90bc6 0x20e210cc3fd0ae2 0x73411c43a18742) (w 0x20cc41b824f029a 0x2354231877b1076 0x80c2f385e3110a 0x15242a2820f08e6))) (q (q (w 0x83c4a943a18742 0x10f40e6855b8a92 0x1c9c39687290e5e 0xe5c01182190742) (w 0x9dc14988b3082e 0x32c01e42198652 0x3fc1478155083e 0x1a3c1d040cb8046)) (q (w 0x1c3c38386eb087a 0x2b410c87050e16 0x25c04e8773011a 0x15442a98023013e) (w 0x105c1d8829307fa 0xc8c1868291072e 0x240419382770552 0x7244a640ad80ba)))) (q (q (q (w 0x6640ce804d00d2 0x60c0c4893b0472 0x119433185d90b3a 0x53421e824f0da2) (w 0x1e743d087150692 0x1da43cd87970f32 0x2b439b87870f26 0x27c04b809d0ee6)) (q (w 0x105c01582930aa6 0x1544191830d0196 0x17448080230346 0x62619382770552) (w 0x1a40e484b11299 0x19b449d82390942 0x534331865b0b3a 0x22fc21c4199849e))) (q (q (w 0x117c2398a4b0f3e 0x42421e824f0332 0x1e743d087150222 0x1da43cb86f30f32) (w 0x15c43c887870f26 0x66606c83fd0046 0x73453c855b0f05 0x1df43c08785087a)) (q (w 0x20e20cec10f0de2 0x165c21c82010bca 0x8e42fc85f5118e 0x1c9c0a681cd049e) (w 0x1c1441d8833106e 0x15c40ce88110ef6 0xe5c0c481990046 0xac06584170522))))) (q (q (q (q (w 0x25c04e8773011a 0x15442a98023013e 0xaa413b829307fa 0xc3419483270762) (w 0x32e02e89010646 0x1a642fe810f0159 0x1dcc06587350e72 0x27c02e8097013a)) (q (w 0x262c10240ad8046 0x43c21e81cd094a 0x19fc2fe8621029a 0xb5c17687350e72) (w 0x2743b98553015a 0x8c02e809f012e 0x2b6028818680bb 0x25a437c84250dfd))) (q (q (w 0x17404f8965011a 0x32e285853880bb 0x17fc0c3c19f1575 0x17401188dc8313) (w 0x26c04a88c28047 0x1c00780a28333 0x12842798560833b 0x17c449c88f70472)) (q (w 0x2aec12485ff0c02 0x15443fa87f90952 0x30406b41a38aa6 0x16405f805b0433) (w 0x1404585a30b6a 0x1a43c680598b1a 0x8e400e810f005a 0x21cc2f88183047a)))) (q (q (q (w 0x236c2b882690bfe 0x1d04011889b07ca 0x68a186c05d0f4e 0x108c0d087f1029a) (w 0x8c02e889b0ae2 0x226c1248a708347 0x107e02e81a30743 0x10e602e85511135)) (q (w 0x156e02e85531135 0x26cc25183291515 0x8e42fb892f12fe 0x255402e89730ae2) (w 0x8c0a6841f0346 0x156c40b458d8952 0x206c409858d039a 0x68c3c881a30872))) (q (q (w 0x7403480588873 0x8e40c1823d005a 0x226c1f288db030a 0x1d243d7802300ba) (w 0x17fc2f888730872 0x107c0d1895504d2 0x4142df40598ae2 0x17642ce81830472)) (q (w 0x83404d8ab0883f 0x8c17580588873 0x108c40a40598346 0x16602c805d0fe6) (w 0xe820d1c2ad1325 0x121423542ad80ba 0x43c47d88110743 0x1641028201020a)))))) (q (q (q (q (q (w 0x165c2a987b1088e 0xbac15682390bea 0x156e02e889b0046 0x151c2a6839307b9) (w 0x1744b9848500da 0x4140c1458d80b2 0x1636045858c8b3f 0xc8c19383451221)) (q (w 0x2543a582ed0b47 0x25cc02c858d0136 0x226c2a987b1088e 0x7342ad45af80ba) (w 0x17444d8553102e 0x142da80be8ab7 0x1744025804d0182 0x1ebc1f286db01ae))) (q (q (w 0x156c3c8808b0e92 0x7442a8881b12be 0x99c2ff85f10472 0x8c17582ad0ae2) (w 0x17444d8553102e 0x26c04a88e8855b 0x16415683490646 0x1e4402e889b12e6)) (q (w 0x16bc40c42ad8ab6 0x1bfc156820f0446 0xab62ad87910116 0xd2419182ed0331) (w 0x163418687ee8333 0x111c37d82230fee 0x67c12485530f52 0x1640cc86d70ba2)))) (q (q (q (w 0x5342a887f912e6 0x226c15684230fe2 0xc36045802300ba 0x34c2f881890dad) (w 0x1e340e685fb0472 0x154c3fa8571061a 0x92401187f1029a 0x154415684230ff2)) (q (w 0x25aa0c4c05d1136 0x66410686d7020a 0x8e40e181cd0f1a 0x99c2ff88730be2) (w 0x1644b985710312 0x1fc40a685530fea 0x108c3fc82490046 0x17444d8551055a))) (q (q (w 0x22c10c80be8313 0x12c02680050b6a 0x1e340cc86d70ba2 0x17c411c81cd03a2) (w 0x83c133895f0bfe 0x25cc2b882490312 0x1e9c3a0805907ca 0x15443fc85530fea)) (q (w 0xab421187f1029a 0x1602e889b0046 0x8e2011c32913c5 0xbc2025c1c50496) (w 0xb3c4884059860e 0x626166891080bb 0x13920ccc43d09f1 0xa7418d41c5891e))))) (q (q (q (q (w 0xab619a84da8433 0xc1e2c183310c9d 0x27c2186c58306c5 0x266c2e243638b06) (w 0x18822b8c2490ab7 0x163641480110016 0x2c07180e10319 0x16be00a81030022)) (q (w 0x13ac2dac30f1289 0x6cc0c845bf89ce 0x17a638882b68ba3 0x29ca2fbc38b06e1) (w 0xcfc3ef45f9897e 0x101439845fb8666 0xf2c375464f8806 0xf2c37e46638e5e))) (q (q (w 0xb7418b468f9012 0x1b3e16e83188d33 0x202a378c0cd01ad 0x1cce327871f0822) (w 0x1cd63f183330dcd 0x20ea3b4c9a70fc1 0x142c28787650eae 0x10f43cb4773889a)) (q (w 0x1dee39989328eef 0x28823bec1250321 0x1e0e2a3854905aa 0xe4c1448a210a99) (w 0x1d4a294c7830a52 0x58409981e505f6 0x135c2b0855f09aa 0x62c10644d58aee)))) (q (q (q (w 0x4fc09d81908abf 0x1e1623a84d68ea7 0x21c61d28627062d 0x226e0028587139d) (w 0x151a455c491007d 0x22c6291856f03e6 0xa42459c2dd07e5 0x2415c48bf869a)) (q (w 0x282215cc37514f6 0x13d2461c5770952 0x3ac0e944f5800a 0x16442e685df0232) (w 0x8e411e801d00d2 0x21cc2f88183030a 0x3ae0a682650bfe 0x17c40c2802d0479))) (q (q (w 0x99407585ff10e6 0x53425040eb829a 0x1736246846a83a7 0x97612e80fd04bd) (w 0x15ba12fc58711ad 0x28ba2efca6b04b2 0x15ca46bc587042a 0x2992443c43d110e)) (q (w 0xb4c24b48db804e 0xef41e086fe91bb 0x1c341df88188783 0xf2c37d48e18782) (w 0x2a3424948e98fd2 0x23a43fb48fb85a6 0xefc3e8490191c2 0x7c410649038df2))))))) (q (q (q (q (q (q (w 0xed41678a0a9267 0x204c1df87069273 0x1c2c1df88169277 0x83403981d89293) (w 0x254e09e8190929b 0x23ec19249558282 0xbc442f48fb80ba 0x12442df495f850e)) (q (w 0xed4167854c92c7 0xedc2a6890092cb 0x384389873e92cf 0x1e6c198878a92d3) (w 0xa1c14683dc92d7 0x111e13e844692db 0xc2a356c1750d59 0xebc4dd430b84f6))) (q (q (w 0x11e01c804692e7 0x2882264c4570991 0xf04474497788aa 0x23a613c89b48783) (w 0x26ca4bec57b1575 0x5438c49818aee 0x260e1a281c48e33 0x26ba4c6c5751489)) (q (w 0x109c2a549918aee 0x17e607f85f88a97 0x2a5a366c4290d99 0x10a4218499385a2) (w 0x26761458ab68863 0x16ea30ec2d10c39 0x109418345bb8aea 0x267e2c18a0c860f)))) (q (q (q (w 0x25924d0c58704cd 0x108c4f043d387a6 0x23b62bc88ec92cb 0x2aba4d1c28f1431) (w 0x160c42b49a788a2 0xc46003831090af 0x1e0a1f8c58507e1 0x3fc2ef47839256)) (q (w 0x258e07b89628bbf 0x2732444c57d1111 0x10a432049af8aea 0x26ce07f89ea8c83) (w 0x297a4a0c57b1281 0x10840f349b5889e 0x171e2bd85c683cf 0x1d5a4acc0d912b1))) (q (q (w 0x10ac4384757889a 0x1dce286877290e3 0xc324dbc42b1499 0x16044f3430d884a) (w 0x1c6608187189377 0x29824e4c58313dd 0x109c01a49cd8846 0x267e212899e806b)) (q (w 0x61a4b2c58712c9 0x3fc53941878af6 0x1dd62c2877493c3 0x284a3a7c4290e9d) (w 0x161c0f349e38af2 0x279e2bd8a6283cf 0x29722b8c57b0ae1 0x16140e349eb8856))))) (q (q (q (q (w 0x21f62c2887c838f 0x94a47dc98511f5 0x161c29242538afa 0x19e05c80668a4b) (w 0x131a4f7c2471235 0x59c44149f182de 0x283621e84609413 0x281e0138467140d)) (q (w 0x1ba2509c0210229 0x1c6a50cc7e50666 0x55a50fc6c90666 0x2512510c03b02de) (w 0xa742314a2d850e 0x290e0828190946f 0x25340ec80090251 0x115422b84e68013))) (q (q (w 0x291628284468253 0x29363f2829d1075 0x24a252ec56d09cd 0x125252fc1230236) (w 0x48c3c14495945a 0x5b44af8910945b 0x298e01d858a94c3 0x125e2358711092d)) (q (w 0x29c641d8475109d 0x120208ac5cb0229 0x12142a3462d8c5a 0x29e614c835494e7) (w 0x2a0e21c812101c1 0x2a3604a809b0d09 0x2a5e36d83350fa9 0x75428e8a2d0419)))) (q (q (q (w 0x20dc23a884a945b 0x2ad600a8684955f 0x2c00880150cad 0x17a42384ab7905a) (w 0x2aee3898a8c8bd3 0x2b263fd854b0fd1 0x2b2e3fa850b0ff1 0x1292566c4e30645)) (q (w 0x147c2834acf85ba 0x2b461ad84f68a3f 0x2c008801501cd 0x48c24b4ad388a6) (w 0x2b5e00a80e095ab 0xcd637283350fc1 0x2b66424850b1089 0x1a2256dc50b0f3d))) (q (q (w 0x11d429c4add887a 0x2b86542861695bf 0x125a08ac5bd0229 0x12542df4ae38282) (w 0x2b96091820c892b 0x2632573c03b0645 0x153235ec5750d7a 0x8a4569476d8eda)) (q (w 0x13bc2aa4ae9844e 0xe7c04e89068aab 0x25404d86ee920f 0x44005867e95d7) (w 0x38a576c821002a 0x1cfa577c0150016 0x1f6400a80110016 0x74c34984f895e3)))))) (q (q (q (q (w 0x2a82349c1cd087a 0x14642a34af3890a 0x2bde21e880095eb 0x2be63ea82dd0ff5) (w 0x43c0e9898b03fd 0x29624c5c1cd087a 0x4d424182f906fe 0x129427e84f90586)) (q (w 0x262c0c1846108ca 0x22141ea843d029a 0x178c34885e712fe 0x178e08781cd03fe) (w 0x1e622f3c12b0321 0x15fc35d498b829a 0x1c2c2bf859894b3 0x1d2a2ccc005102e))) (q (q (w 0x2bee00880150016 0x236a57ec57f10fd 0x63a46dc007001a 0x1e2a57fc00702ae) (w 0x2bea367c7990d9e 0x2c2fe4afb901e 0x207640e8011002a 0x43c0c185d3039d)) (q (w 0x1e444098811029a 0x542c645d3902e 0x61446683188b1b 0x2c060e18a10919b) (w 0x13f2341c6830b89 0xd242754b0380d6 0x2c1e2bb8572960b 0x9a243ec22310f9)))) (q (q (w 0x148c4864b098342 0xd6c4ad4b0b84be 0x2c362a887e692b7 0x14245514b0f8ff2) (w 0x116422a85449547 0x2c4e36088429623 0xfca517c217145d 0x17ac4534b158b4e)) (w 0x2c662048614962f 0x274a58dc2231341 0xcdc50449d384a2 0x504c4db09ae)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,95),(4,599232499037977971053705937064),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,11677712430),(17,132502963167313),(25,4192714342501109059612010883309064809450373186),(26,12618090910408166268998),(31,1085495067505270953),(34,1139523417277702292),(35,111611974123661),(37,1414199006162493482),(39,100949106390483070995275783),(44,121510666264714),(46,1049465171377447046),(47,106390195037559124554080336),(51,7160007532965710609636540113240093),(54,1121523315976560841),(55,8523413684433464967302),(60,25942769225122153660684405521167855167062856146970),(67,74962256293719262833090758),(83,100065826226204),(86,11142189231282564939793),(99,1116992766971658265),(100,1116992769656299574),(101,113643749973274493660758072),(112,873790146729820294),(113,873792345753075846),(114,873796743799586950),(115,124804368777350),(117,174243515532930815652669516355605325275170),(119,14905419600110310195234),(120,873791246241448070),(121,873793445264703622),(122,873797843311214726),(129,107214464712872),(138,2028374673607142817089751238328326),(139,10847144907794660253702),(140,10847144912192706764806),(147,1360145914559586342),(148,16175112368),(149,1035927981128999046),(152,127008023118031),(168,2150183021712667094620374800023562),(170,11678351531),(171,11544125578),(172,11678343306),(177,175930450771997),(182,119860660584586),(195,175930249437201),(196,1035947225669755014),(204,13651113095330943262770),(206,117659959230603),(209,132505044328583),(215,2271877479334687806636249575604240),(226,1121528814205796553),(227,508936997617057817),(231,1396179110161997862),(233,1630362445917470767),(235,100067639189650),(236,133052988022930),(237,133053122240658),(243,563003285842821168),(246,623996742093014362358575358152),(259,138554640031945),(268,100949106390486919353589774),(297,4103505916690493054526937070523963172245274690),(298,1080985420631179408),(299,4722884448509946953815),(302,16912982172),(303,2064513),(319,14794739153262386675778),(338,247614002861602096447494873094),(339,12027736550504451858438),(341,69823878752919380542677186),(342,111225898279992691517685777),(346,1040455772629418119),(347,963883583378350214),(348,4908912642396202648349303235002568),(349,64685206127272410331078795),(369,12175256455500821782538),(370,6775141880085588885621298107613254),(373,6442836011),(375,130305953980554),(376,119860459298954),(383,11812593707),(387,4169450606599229603919),(389,14161338506),(390,1585329197751664719),(392,7933036814229268979851),(399,114852675792886373519163437),(410,8929151952371149840465),(417,8412670175645416308881),(419,68916594069877852527411339),(426,2028466291749516060052333485178886),(430,1135039612819472587),(433,13577312604388730871887),(437,1121523865060548665),(438,8744783628215627874498),(439,1089990970954121427),(440,981902380739747986),(441,1089988771796639890),(442,1089990970819895442),(443,1089990970954113170),(450,100065289355292),(464,1121528813870399654),(480,117657945710681),(488,8412692696941886718105),(489,1121514518809747640),(490,3481903),(493,9187505488733100589209),(495,136354006220952),(496,819754099772031030),(497,74961333870937287085834423),(499,38690090848694061817856056),(504,563012083009585169),(507,9187577559522083479729),(521,2515266406971510306941989988876316),(523,8412710713539151020189),(527,130873009199294453656182826),(536,103367400792108542938767439),(540,873799495061913738),(543,194620672491619),(544,194621209362531),(545,194621209395299),(546,977399328853983289),(547,1982691),(566,1121529912375042229),(574,13208413748962376736809),(575,7627077366491404415415201427030088),(576,13282196222757367775272),(577,13282196226605859799080),(579,1135039612752437449),(585,1080992019110232232),(586,623996742093045888653330841768),(587,9150666051479267508390),(588,316946806048821131826755665968),(599,886441239347285044675279118434),(601,111225898334040836526440525),(602,139100435464246),(603,2271899778577775247328590166507564),(604,1630361895557636173),(605,13429788193594314162220),(609,1089990971155439762),(610,138554573168812),(611,131957301805228),(612,138554371711148),(614,316946806048821131826755403793),(618,34714767393885933500583382057903757640672481845282),(632,75264192600716640590938286),(634,563003285842886704),(639,1630361895557480459),(649,13724918087124272185396),(650,13724936101522781667380),(651,13724936103172250435636),(655,8966135550450710519986),(658,75264524642054434038988892),(659,1117027414004408500),(660,5111783787408652626005323712725159),(661,1135043461982617780),(663,4612231017210124402744),(669,1040450275608486035),(677,1540294300586934359),(682,16913219699),(685,576512433376870442),(687,6789226075725338370219),(696,68725785378858),(697,28455207006),(708,14351864145614343323654),(709,1035945575932575878),(710,8929251051358054056050),(711,14315123789751604543522),(712,14942159955973048975366),(713,15089733908562725388294),(714,15089887040847405711394),(715,3449143),(716,1089954680828477532),(717,2810167),(718,3547451),(719,1360178899908419626),(720,563016481593032760),(721,8892366589103936454790),(722,3350799),(723,190769294295066),(724,3514641),(725,1040449725382910154),(727,8412526042313250930856),(728,3547417),(729,3186971),(730,138554371612844),(732,3514653),(733,175930250043445),(734,14499591230488700059682),(735,1135039612819210412),(736,14794739135668052885538),(737,14499591248083033849922),(738,28992077918),(739,1711543788650594357),(740,3186983),(742,1121523315976249510),(743,3724368744495445259213762556098501381221564482),(744,132502896615590),(745,73148498408666883961520175),(746,20335034462),(748,3547439),(749,118211460325511),(750,282280554205729115229634494482),(751,76473561164692741804105885),(752,103912439529520),(753,19940752691209069401735408180477222959),(754,136905573990457),(755,8486322025807343845510),(756,8523413693231168536710),(757,3547447),(758,614054529363309102598229131288),(759,3350841),(760,3383611),(761,576512433376870426),(763,995415378779332754),(764,9335169526511208620205),(765,1080977166776803345),(766,1035908187906162790),(769,3088705),(772,3547457),(773,3187043),(774,2028448957264014187361744988487686),(775,3187015),(776,14647165200672710262850),(777,3252597),(778,14942313105852063088706),(779,15052993570294320398402),(780,3318091),(781,1878064824006098994),(782,14564319433),(783,12765570287955625000989),(784,1089951383434608754),(787,2810191),(788,3481935),(789,3514703),(790,2434149150677748454006948261855266),(791,3383639),(792,3449175),(794,3514711),(797,14315123789751940145186),(798,3416411),(799,3039579),(800,32342381650910976496230442),(801,3514715),(802,4722875442960160981071),(803,1080944184179867760),(806,316949224343182218854134317112),(807,1134992874514653275),(808,1139547609419415733),(809,702641815480746012),(811,1116972981198831736),(814,3449191),(815,2974031),(817,9150287705671201398812),(821,2974017),(822,3416427),(824,571997214079711165617330774162),(831,80273610948714),(833,4722789847626051567654),(834,873794544776331398),(835,24764219486),(836,13208413754460270772294),(837,596757225045801650684908077250),(839,9150566928848098377817),(840,3416435),(841,35063092006408789804113967),(842,287236849347507371761057022026),(844,100949253964441708053258310),(848,1884387),(850,13872496542763753201752),(851,127008023109834),(852,1400676665629884486),(853,136355079839911),(854,15906513073),(856,2434178864865468816020628893401122),(857,576512433376804890),(860,576512432705716250),(861,576514084926357584),(862,4612231017210527318076),(863,28186771550),(864,175930249510960),(865,28723642462),(866,68725987041368),(870,100949254004974105169363023),(871,827006212637382408263510179854),(873,1121528813870399686),(887,684627416971264024),(888,8117414152734965366924),(891,2028404385074964498368057458114566),(904,127008761258150),(905,1695939),(908,1026919683100868776),(921,1135026963334570077),(922,9150512881256066981969),(924,819735405792378934),(925,175930450837533),(927,927821796849270862),(929,963869287847886934),(931,981864992377716826),(933,80273610948704),(935,4722848418613416312911),(937,12416573609),(939,2454431560583041301546289728946210),(941,21542994014),(943,38690238422652149052342320),(945,9187582063123053093072),(947,1135006073687965820),(948,9298248997517256466510),(949,125908511481958),(950,76171514217785310546690228),(953,5111736709112615321188628100038700),(954,1441214006856900633),(955,8486321992267675230262),(956,14020102025498287898653),(957,138553096110173),(958,127005405601927),(959,100066094661648),(961,9187577558973266985127),(962,111225898316026438285582384),(987,120410483581133),(999,1134987379708313724),(1038,1035926881885814886),(1064,783705507583754289),(1065,13429788191944845393964),(1066,175930450812953),(1067,111225787599529900205940815),(1068,196819561537603),(1069,196819561537571),(1070,1026942225639678146),(1071,13893189833),(1072,14905419600110645796898),(1073,1117019159009239136),(1074,1117019161626460249),(1075,69518842983037269615321177),(1076,833263249520951440),(1077,1117024659184681049),(1078,3449209),(1079,4722911482203211235376),(1080,26599578134329822517215302),(1081,3383599),(1082,27717009502),(1083,1360145914492403726),(1084,576512433108475954),(1085,4722911482202540408888),(1086,4464621029226359152665),(1087,576514084926324816),(1088,1139547611231617208),(1089,2028448957264014187371642338213922),(1090,3481959),(1091,38689869460746878073749542),(1092,4464634545523806421080),(1093,74962256293719262832951494),(1094,1026940026280878283),(1095,8412692695292820635842),(1096,1121523315976634537),(1097,11142297321521979711530),(1098,1441222257086496815),(1099,131951865233469),(1100,12987016787982040104977),(1101,6510313560),(1102,1360145914559586318),(1103,911162559004888571988586995760),(1104,124523824041332733221929008),(1105,7637848342013284106256),(1106,8043712770668483002454),(1107,1396182408629731366),(1108,626472622171585122908373622984),(1109,1121528812326559913),(1110,1135039612819472588),(1111,132506722082992),(1112,9335174027362191507637),(1113,104576031423286146071388186),(1114,2629947),(1115,176475643199530),(1116,1121528814205984944),(1117,1044962122311065775),(1118,1121523864993988761),(1119,72846193301957052991029393),(1120,9187564043225576104141),(1121,4612194984016132948048),(1122,15200693644016407478328),(1123,3514721),(1124,2892097),(1125,123617129618052973133660194),(1126,232756908816962640674497576974),(1127,38689205305894383349112858),(1128,132502896590993),(1129,132502896615594),(1130,3416379),(1131,436900844592824345),(1132,14630789210),(1133,118761685573767),(1134,1117024664621293736),(1135,64080595611984007657504902),(1136,136349643120727),(1137,941366128016760879),(1138,3383607),(1139,576490992094724121),(1140,1026942225639629000),(1141,170427993604121),(1142,563009333559525432),(1143,2213861520664204460058),(1144,1117010367546572857),(1145,1117010367546597430),(1146,2892119),(1147,3416445),(1148,9187573042176412975271),(1149,70428415458710187276583046),(1150,136351656443961),(1151,14315123807345938333762),(1152,136353804386393),(1153,7896134288640320413774),(1154,3579091739248066789424),(1155,118207701663768),(1156,1139547611231748312),(1157,9187528005075795230806),(1158,2031745),(1159,1040455773166624934),(1160,1035945575462789254),(1161,1044962120432017583),(1162,127005875364010),(1163,8929260079443331440723),(1164,16912711741),(1165,70375052902448),(1166,120408738070582),(1167,126454307012669),(1168,133051376877629),(1169,15503745190),(1170,63228831621216),(1171,13872496542762679066649),(1172,74962293209726508034556072),(1173,16711983288),(1174,132505715417264),(1175,3481969),(1176,1035927981598785670),(1177,1103483076057931942),(1178,131955691233424),(1179,69823804979453883109982342),(1180,70428415467721786926940354),(1181,83569997979735),(1182,1441222253261217809),(1183,3449203),(1184,563013731270230072),(1185,136346555850807),(1186,138554371571884),(1187,226507985748024),(1188,1089954680358510679),(1189,981902376980627483),(1190,1089972277175812262),(1191,113643749955256794804297784),(1192,11745411210),(1193,128104917229737),(1194,15637799081),(1195,13960339591),(1196,2089335797133173826439968242941962),(1197,13651113095329869389879),(1198,136349642858551),(1199,119860660609162),(1200,1116988373153439787),(1201,1135044011469701289),(1202,436896997980028953),(1203,1044952773643403353),(1204,752181411381821518),(1205,8855364996965891448886),(1206,119311374590104),(1207,100063880560694),(1208,172634801668122),(1209,14631510227),(1210,1441222257623359536),(1211,1080992019110232231),(1212,1666395090623021111),(1213,1044962121573064870),(1214,21475860528),(1215,3481963),(1216,13577366650333239574576),(1217,1121528814205788361),(1218,11745444009),(1219,1414193508939915290),(1220,1630362445917274159),(1221,100059182391339),(1222,14020088512500852293692),(1223,1085482423054205080),(1224,14020088508102268911676),(1225,1089990971021205705),(1226,132502896558225),(1227,13355960682153647882282),(1228,35063092006408789468790858),(1229,238048294354986),(1230,9298280542513911234761),(1231,1585329197751697487),(1232,175928370495544),(1233,9335174029561080512725),(1234,1044962122311000233),(1235,297140974714950986839901093940),(1236,131953073455153),(1237,131951059410991),(1238,170435509944375),(1239,4612231017210527285304),(1240,136905573990505),(1241,72846340898429289400500397),(1242,2535581007851665260734022372622370),(1243,2170475350252355925755882562535503),(1244,1080963428250878096),(1245,113650834045464184061886489),(1246,5111783787408652626005325860470984),(1247,136904768684149),(1248,136903694032953),(1249,75264635363109006095352008),(1250,75264487681039784630943883),(1251,1914089222441615402),(1252,13577312604388663763017),(1253,136905573990569),(1254,1540284404713799705),(1255,576514084926357592),(1256,4722789871818260496410),(1257,15089999657227509891106),(1258,563003285842837578),(1259,127007620407462),(1260,916185041101089603360561643547),(1261,9003002018100078502036),(1262,13356005721448725102666),(1263,1121528813870252208),(1264,9150670557827942441133),(1265,4612172460519766753309),(1266,132505110650929),(1267,8389378096),(1268,9298244508218461757648),(1269,284758853980834210783664201807),(1270,4722803380417850900550),(1271,70375052804125),(1272,131957301805227),(1273,1085494518957400233),(1274,106390194929471083827028041),(1275,1035925232752582790),(1276,27918336094),(1277,4722929486155689426973),(1278,9187573055923462799573),(1279,4722929496601989464156),(1280,12987449150588899278940),(1281,9187577559523492823249),(1282,1121523865061089449),(1283,128106460790951),(1284,275381985772571729258547977855994081207600016672489506),(1285,69521204589670402503540930),(1286,13208386729564038815782),(1287,1044962122311327951),(1288,8486331036855090659496),(1289,10847005300604660940839),(1290,1044962122311065769),(1291,1121523315976364201),(1292,9298086833846011830353),(1293,70126220951341723301773506),(1294,1121530463808970968),(1295,7600761199081552486428),(1296,15906463915),(1297,14020628948305098539068),(1298,1085497266528559277),(1299,1121530461929537689),(1300,11585118287072999104541),(1301,73752592536779443454320793),(1302,75264598469595566888624303),(1303,576527279065587760),(1304,1040450275608510671),(1305,1121528814205984976),(1306,544999332492312601),(1307,13208337187767973437478),(1308,128457260727661745998151750),(1309,123616539322239865447612450),(1310,1634898480936575074),(1311,810743601982406702),(1312,17780452892580513814275791073520713762),(1313,11812593703),(1314,1859763),(1315,1878060425422848074),(1316,4722929496601049923644),(1317,76171514204269013838307544),(1318,9298194954321929101383),(1319,70375052902456),(1320,8486466158589753491590),(1321,8486466158589753491595),(1322,69521278372141998269890760),(1323,1666466560019808338),(1324,544988887534764112),(1325,2271889873848535090615370251567138),(1326,1139543212446687408),(1327,614091105974070521880817033383),(1328,8486484176286797348998),(1329,8486466158037581258886),(1330,7969961822627082592394),(1331,170432020283447),(1332,6775131975356348764950071230414920),(1333,9335079443521531822237),(1334,106390195055573523063570461),(1335,13466573562360965169186),(1336,9298276032309361516649),(1337,1121530463808970936),(1338,1085481871217631337),(1339,8892357580805304344770),(1340,17115838912022541379696567684838801414),(1341,8929206035155875692742),(1342,9039931532844889342146),(1343,1085494518957547718),(1344,1085494518957662409),(1345,7158165463547801387146),(1346,15089945614031377539106),(1347,132506990485703),(1348,132506990485680),(1349,13960339531),(1350,106664910250122),(1351,12322848430735546228806),(1352,940873120095347681622732800057),(1353,109417084343102678267330634),(1354,1002761658545695085601533558850),(1355,927820695659610193),(1356,8929264583050610270409),(1357,175930451402808),(1358,118207299010656),(1359,175934276632636),(1360,8560329705972183711912),(1361,136901546647641),(1362,792356889777502008656752508988),(1363,238056683601968),(1364,136905574121529),(1365,75264524651118265860980930),(1366,9187505488733838868674),(1367,9150675058121249792105),(1368,106664641511558),(1369,70126220951343373106135234),(1370,564559297458000805908477722758),(1371,1116991675178483832),(1372,75264192600716640590872729),(1373,113811735830666),(1374,1139547610493149365),(1375,123314123368387317909225538),(1376,4722888963654916227154),(1377,127008761233513),(1378,921139219441970303187357958226),(1379,623997044324460250020454170818),(1380,12618554848791562551384),(1381,9298249001915302977622),(1382,1085495617194115249),(1383,13355924648408021327914),(1384,13651113095330339184727),(1385,124806650757288),(1386,74962256293718160435437736),(1387,564559297457987292910505246854),(1388,9298249016208954138736),(1389,9150404784419448447030),(1390,108203325485551235583762502),(1391,113643749955257346237980728),(1392,2292159898610742275262896285294626),(1393,74962256302728111354945702),(1394,1040432681274720431),(1395,114363102224523),(1396,1121521114201645228),(1397,100615515619352),(1398,98967590600810),(1399,68915929865476964667949194),(1400,927840490828922958),(1401,75264524642109965081100456),(1402,1139547611231748280),(1403,8486484121854260568154),(1404,981897975645864011),(1405,98967590600800),(1406,544988887534731344),(1407,96768768704647),(1408,8486331036854822174771),(1409,13651108582381641228307),(1410,1085495067438088337),(1411,233104854622302),(1412,1441222257086529583),(1413,16443154561),(1414,139102582947926),(1415,117656066408534),(1416,16711983320),(1417,1441290426337656880),(1418,28413151371721600210911258),(1419,1950125162796302374),(1420,1002769214442806694868157005890),(1421,1441218407722090521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400306,get4 s2400306 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400306 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7a259c3370965 0x7ac28a8b1d950a 0x99c29e85390786 0x6c40da8742963f) (w 0x103420486169643 0x7a458e85129647 0x27d61e389f4964b 0x253258cc40d1631)) (q (w 0x49415a4b2789de 0xad61638536824b 0x2b8a594c0d50dad 0x462571c8bb0246) (w 0x4660c18185003a 0x28241e1850d0a6d 0x91412188ca9413 0x232e0d08269112a))) (q (q (w 0x2cae2358955092d 0x2cb62c785c90231 0x273c08c83870d49 0x163c2ec83c30b92) (w 0x232c12285c50c2e 0x88410e8269029a 0x284c2304119912a 0x1282352c4750d12)) (q (w 0x1282465c233099e 0x104438e4a1392fe 0x1abc54889ce965f 0x16545918a9190ea) (w 0x19242dd826713ea 0x2a444a34b3190ea 0x17fc5984a9190ea 0xbb41854b3190ea)))) (q (q (q (w 0x2cd617683229667 0x16fa08ec11d0b99 0x2c1a2e6c8b902de 0x1d0a59bc4a91426) (w 0x2a7a59cc1b70366 0x17ac0e74a9f8c12 0x2cf634f85129677 0x24c4003802702d9)) (q (w 0x6b415640278326 0x51c0ca818e855b 0x81259fc57113ce 0x1443a4b41820a) (w 0x1b1455185629687 0x83c47887e90806 0x17fc357857b04ce 0x1f9c124857b1686))) (q (q (w 0x2d0c2ff4b458aa6 0x15ec5a4c267168f 0x12741f94b4b8492 0x1459f449d8aca) (w 0x2d143c687f5039a 0x2cfc2a787f8967f 0x2d3619b8ae0968b 0x145a5a7c4050c3d)) (q (w 0x17242c74b5186fe 0x2d5625f874296a7 0x17125abc54f0fe9 0x8545a44b59800a) (w 0x2d762c387e896b7 0x6545a3cb4704d5 0x2d86002887896bf 0x2d143fa81cd042a))))) (q (q (q (q (w 0x2d743c680cf0df6 0x17cc2a8894a96c7 0x145a287f5039a 0x91c59f87f90f1a) (w 0x252e5ae8b630e3a 0x95642f82550645 0x2d52500ca0109d1 0x15f456f4b3f8ea6)) (q (w 0x2d1620286ba95bf 0x15345aac3931365 0x1fcc4858a730b7e 0x279a485c7ef0f52) (w 0x34c37d4b638342 0x61c13386d7042a 0x15ec2e286090492 0x17143048aa496cb))) (q (q (w 0x11941618482954b 0x145b24b6788c2 0x1fe44a587710f1a 0x110e221846096cb) (w 0x2d922adc14d0ab5 0x12f41484b698a9e 0x2db62908a7696d7 0x2d4627c8b5109f9)) (q (w 0x1654305869f087e 0x84c1088b6f8b1e 0x7342ad87f096e3 0x1dc43c68b690fea) (w 0x1fa42c380051296 0x1fd40e6887896e7 0x161c002878d16d2 0x81243cc8f10fd2)))) (q (q (q (w 0x153c3fa88f1839a 0x1408785c50bd6 0x2dc25b4c7e90b0e 0x9140ff8261024e) (w 0x2f45864127839a 0x164405d8b0e96e3 0x10fc0a686b916e2 0x1654305869f16a2)) (q (w 0x43408380ef0b1e 0x1a442ec85eb024e 0x1fd40e689f90b8a 0x1fac3d38b690a9e) (w 0x161c00285570e82 0x14b412182450fd2 0x1dc43c68b7310f2 0x1202083cb651296))) (q (q (w 0x59c26c84d7058e 0x100c548412782c2 0x1fa42c380050fce 0x1fe43fb85530492) (w 0x1e3612489408903 0x14be3fb89010a5d 0x1fa43c680cf165d 0x12043fa8acb0a5e)) (q (w 0x14be3fb87f90492 0x21fa3c6cb1910c1 0x165459183c7056a 0x1a8c357856102ca) (w 0x161c35e887513ce 0x1d043f587a70492 0x1fd43fb87e9000a 0x88410e84811596)))))) (q (q (q (q (q (w 0xad63fc87f70a5e 0x120611382290e85 0xf362e186390799 0x13a427584c11555) (w 0x14be1a588be8983 0x129c50044c18982 0x181c47688c70c73 0x83c24082670366)) (q (w 0x1fa42c38005020e 0x21e615a87f90492 0x13d43a183b708d9 0x41c0ca81b3036e) (w 0x23b64b98506917f 0x1d0c47c851d0416 0x6444b1818f02a6 0x21e404a8a83117e))) (q (q (w 0x100c29287a90d42 0x1fa408385530fce 0x21e615a87f9000a 0x12dc45fc14d0471) (w 0xe0c4d380ed03c6 0x23dc2b2856305fa 0x17fc30082c50be2 0x161c13481e709ea)) (q (w 0x1592076c4030492 0x181c47b88c70c72 0x171c35841e38c02 0x192c1bc88f70ac6) (w 0xd2c1a684350522 0x266a1a6c5870652 0x28440a686b70386 0x129c24887f10aca)))) (q (q (q (w 0xd3410784e909d6 0x65c36b81e304ce 0x3b40ca819f0336 0x100c29288790ee2) (w 0x1fac3d385530fce 0x143d487410fda 0x1fe412487e90b0e 0x41c27782b50a5a)) (q (w 0x144f340ed8996 0x8e403485dc83c7 0x26443f84069847a 0x1d0a1a6c60111ee) (w 0x2a0c08d818f02a6 0x65451680950322 0xd34133897d041e 0x1fcc12485870f52))) (q (q (w 0x154c3f3840301da 0x1fe43f48107056a 0xd345b18770869b 0x3b43f987f9000a) (w 0x140ca891a81db 0x9243f48587069b 0x288c55244b78ff2 0x2c6433344f58b0e)) (q (w 0x221c2308b670586 0x83c52742c3887a 0x9243f48587000a 0x4cc16145c78ff2) (w 0x1abc32e826709ea 0x279c43a86bf0bfe 0x171c0c8890b020a 0x1e9c26587f1096e))))) (q (q (q (q (w 0x1fa42c380050fd6 0xad429687f90492 0xb0e3b880ed0fea 0x161c25bc0051235) (w 0x13d63fc82490fd2 0x6422eec4731175 0x10f459b45f18246 0x63c09181470fde)) (q (w 0x1fc427a81950322 0x41c3b882c30fe6 0x3b43fa87f9000a 0x116c580855a81db) (w 0x78c0ca89631216 0x9242c387f30b8e 0x5ec00287e9020e 0x3b43f882b50ff2))) (q (q (w 0x1fe400280ed16c6 0x26ec194887e81db 0x17fc3fb86fb1202 0x1fa42c388750d46) (w 0x10f427e42b5800a 0x41c04582b48587 0x101458644f58fe6 0x99c30388c7086a)) (q (w 0xca42ef871d048e 0x139c2748a890a82 0x89c2408b39167e 0x41c2c387a9041e) (w 0xff4120856e8b8f 0xedc4e7891b0c73 0x2af429184df0a92 0x1fcc2c381951672)))) (q (q (q (w 0x2d543a1464b820e 0x11cc55e854d0a8e 0x10f435f865d08c2 0x153c082811b0fea) (w 0x192c2f881910fde 0x1fcc27a85c70fe2 0x161c00281070f52 0x9aa27ac0ed0fd2)) (q (w 0x161c2ff86a3163e 0x192e2a784468b8f 0x69c1218b530d49 0x9ac133843d0356) (w 0x1afc2ff85c70cba 0x1fac3f7847510ea 0x161c08381fb0e82 0x28245ab45c78fee))) (q (q (w 0x1ac648d88a10676 0x1d043f587a7032a 0x161c43a86a30d02 0x10f417f806890f3) (w 0x9842de85cb0d4a 0x7ec3a087eb034e 0x87411081070ee2 0x1afc32e85c50b3a)) (q (w 0x1ac43f48587000a 0x87434086a310f2 0x171c23a88750442 0x1d043f587a70fde) (w 0x155c3f48587000a 0x192c57145bd8fee 0x16f408384cb0be2 0x1dc427a80ed0fe2))))))) (q (q (q (q (q (q (w 0x117c01085908b7b 0x129426782e108c2 0x2d440e882330942 0x6ac54280ef0d3e) (w 0x1974135826710aa 0x1afc2ff866d0d22 0x1f9c21e887513f2 0x1fbc2a785510fea)) (q (w 0x161c3a087eb0f4e 0x83c3f8852d0aae 0x12040ad822b0df6 0x177426d45c7820e) (w 0x181419f8447125e 0x2c8413586d70a9e 0x6440838587032a 0x83c11385c70246))) (q (q (w 0xb542a445c7820e 0x172e55e85230926 0x21fc4e78337157d 0x15340e483b70b2a) (w 0x11e40ad84f91582 0x1d0c284847308ee 0x41408d878308c2 0x1d043f587a7129a)) (q (w 0x1a443fa81070996 0x1fbc35f865d13f2 0x177407c85ca8bbb 0x1fbc2a787f5087a) (w 0x132c3f48005020e 0x11cc26686d68bbb 0x220457a8b21076e 0x13360ca84cb145a)))) (q (q (q (w 0x70455880650575 0x11c407e8025056e 0x111c4a68a170e22 0x48c2f8820d099a) (w 0x16f43f885c70bba 0x1ea43b884f50996 0x1fa42c38005020e 0x50c50a44cd81da)) (q (w 0x14f41c1851489eb 0x29bc25d45158a72 0x91412182210b7b 0x21d42ff891b04d6) (w 0xde414b86108b8f 0xa4433c845f0fa2 0x12ec23983490696 0x139c2748a890dae))) (q (q (w 0x171c0ca819f032e 0x74c25284a705f2 0x132c2a787f5087a 0x1d043f687eb0f4e) (w 0x5343fb85570f52 0x19744fc866d0fde 0x1fa42c380050d7e 0xcdc19d81188697)) (q (w 0x1fcc0d081199142 0x21d42ff86a30696 0x7ec3a087eb0f4e 0x1fa42c38005020e) (w 0x12ea1a5c7f10fee 0x74c25285c785f2 0x88459645dd8cda 0x1764122824304d6))))) (q (q (q (q (w 0x21d42e2891b0bfe 0x41c0fd87410fd6 0x1fdc3f48587000a 0x5122e2c45b029a) (w 0x74c0148675153e 0x129c4eb82b70876 0x13ac582846b08de 0xa6244811f09ce)) (q (w 0x67c36b80d30569 0x5161a587f10b8a 0x46215ac1a11235 0x161c43a85ff0d46) (w 0x1fc40a287f30342 0x1d043f587a70fee 0x1fa4002810703f6 0x16f208cc4cd01da))) (q (q (w 0x12940c182f90212 0x15cc33683d503a6 0x153c3fa843d13f2 0x1fac48d82450486) (w 0x53426585570e82 0xade33e84ba828b 0x74c252859505f2 0x27e42ad866d0392)) (q (w 0x1fac2a787f5087a 0x53426585570e82 0xd2e0a281970336 0x1fd421e85dd13f1) (w 0x90c2ca854f0cfa 0x5140cd81970696 0x1fac3f787f1029a 0x132c2ab85870e82)))) (q (q (q (w 0x12fc0148742828b 0x6540cf88b90dae 0x41c2428abd1236 0x2db42ef40298fe2) (w 0x12fc5198a871436 0x111c50b84690e86 0xa4123871d0a9e 0x1fb40a28485157a)) (q (w 0x1fa42c380050f52 0x161c2f04029820e 0x1a7c5a841458342 0x25642ca81d10697) (w 0x22740c1812f005e 0x1a441ea826b094a 0x27e42b985ff0cda 0x1e9c3fa843d10ea))) (q (q (w 0x153c0a687410fd6 0x1fbc48d82450486 0x1fcc0d0852d0aae 0x161c48d402f8fe2) (w 0xc8c3e843d58342 0x131c183830f0612 0x29ac1db856f094e 0x148c239848b0a92)) (q (w 0x111c50b8743157a 0xf54123871d0a9e 0xbc3d487ed0902 0x41c01487f3028a) (w 0x51600287e90b0e 0xb341ee88991651 0x151c2a68521076e 0x231c2ff826b041e)))))) (q (q (q (q (q (w 0x4140c185d710e6 0x161c002846b08d2 0xa43f981a10fd2 0xcc419287d0859b) (w 0x21cc34084db0652 0x253408284670306 0x11cc24585df0a82 0x1fa42c387a9059a)) (q (w 0xa43f981a1020e 0x1752166c54f01fa 0x2a9c4a643078b0e 0x11ac23984d70d1a) (w 0x129c1838183020a 0x1c742a78447059a 0x51407e83d5048e 0x6843f8814d005e))) (q (q (w 0x133408c80290fe6 0x1fa42c38005020e 0x19b4252402981da 0x2622017c43d13f2) (w 0x46c4a640ed85ba 0x5342cf846a8233 0xb360288184828b 0x1882183c2170e29)) (q (w 0x6cc42243d58a96 0xef419987e288df 0x1e6a240c433086a 0xeaa263c3e10922) (w 0x6a266c26f04e6 0x65408281810322 0x84c0d4826a8303 0x171601b80cc8b3f)))) (q (q (q (w 0x17560bb81711171 0xa541dd832d13d9 0x10cc1de86e6852b 0x287c02f44818902) (w 0x286402f45dd8e5e 0x12042ee8411109e 0x1e5c242879a80bf 0x1b5419886e28903)) (q (w 0xccc3e945dd8bf6 0x10cc21b84030bc3 0x18162018a488bf7 0xd2424881bd09d5) (w 0x257406386f28c43 0x40c0088aee818f 0x148c11685488d1b 0x1a1e34384da8d4b))) (q (q (w 0xd2358c1391541 0x20a42c646fb8526 0x1b9c10b86d08b1b 0x9a4133819f0ee3) (w 0xbbe01d82ee8fd3 0x1b6243cc0e10419 0x19da47cc6e90806 0x102c30b490b8b12)) (q (w 0x1d3c3de4941881e 0x25323a7c2730f56 0x113429b411f823e 0x12142a6494b88a2) (w 0x9f413b84689313 0x18f417a83f29337 0xfce20089f90d76 0x2c8a4ebc75b1129))))) (q (q (q (q (w 0x39443c4a0193a6 0x21e64b0884081cb 0xad24b0c2c7134d 0x7342f942b58b0a) (w 0x28260878a36934f 0x1f7a50ac29d08c9 0x1cba511c7dd0952 0x85c3f14307860e)) (q (w 0x85c55b4a2d8f16 0x8442ca4a4987c2 0x7341ad84fc949f 0x27be2c389ee94df) (w 0x1ff43a287ab1105 0x208c3e088829523 0x5dc2df48838eb2 0x100c401417789ce))) (q (q (w 0x2f42c84a9f9086 0x2b0c1b145918176 0xd5c3064aa58526 0xe9c53c83a8954f) (w 0x2aae0b4868c94f3 0x210255bc10f1419 0x28a44044abf829a 0x28a6420884f0e5e)) (q (w 0x1d1a561c14d1079 0x2b2e00a80110016 0x2b8e37c83cb0fc5 0x1b1a565c7ff1595) (w 0x2b8c19986e70796 0x1942577c433086a 0xf2c4274af5844e 0x10443974b018e1e)))) (q (q (q (w 0x1c6c20887e4961b 0x10cc2018a18961f 0x10443954b1f886e 0x100c5804b219092) (w 0xefc3fc4b2995de 0x2c344274b2f8e1e 0x2c7e5948b1e961b 0x10d4571833110d5)) (q (w 0xefc3824b298866 0x1f4c02886d89673 0x21b41c38032967f 0x11d4444833b05f6) (w 0xce57e89cf0d7e 0x23e4405868f0bf5 0x1b922fdcaef163e 0x2112577c7e10666))) (q (q (w 0x210a58fc849135e 0x2ccc2d54b53829a 0x222c46e8a311532 0xac43b58a0f010e) (w 0x47a2d5c49708b6 0x1154234411f81f2 0x237658f88469117 0x44081800b15ad)) (q (w 0x231643a88c49533 0x7c40ec4ad788ea 0x1a1e23a8686963f 0x662004c0091421) (w 0x2cce422883d15b2 0x1bf25aac33f1301 0x104450f4b578aa2 0xefc3f94b659432)))))))) (q (q (q (q (q (q (q (w 0x26444024b698e12 0x1fc649d87f096e3 0x1c7637583bf0e39 0x1f8a49dc50b1111) (w 0x81a5b9c6e700a2 0x23448342078a9e 0x2bae0458aea920f 0x1a6210cc42b0431)) (q (w 0x1614156442b8852 0x1a662108b4e855b 0x12ca44ac5851129 0x10944fa44b38aee) (w 0x1e162be8784884b 0x18b2494c1291251 0x113c2de462d889a 0x19362bf864c8b7b))) (q (q (w 0x1bda074c0e9024d 0x3fc260412781ba 0x18162bc86048983 0x179a294c92b0a51) (w 0x108c02f45e781ee 0x108e2138a7880bf 0x22ca212c57f0849 0x160451744278852)) (q (w 0x1bde2bb875e8853 0x1812260c1bb0981 0xccc10c44218842 0x211c59988348c0b) (w 0x1e163c288048ebf 0x233a459c16f0d19 0x12fc27448cf8172 0x28be254881293eb)))) (q (q (q (w 0xfea53cc0b90e61 0x26bc5384b338712 0xa744004b4f918a 0x1e9a5bac3a90a96) (w 0x3842f44b77899a 0x40c0058011002a 0x1c9c05c880096f3 0x23145a78aae96f7)) (q (w 0x125624a8928955f 0x201246ecaaf11b9 0x1fe2557c6c50aa6 0x20ea5a7c81b077a) (w 0x254c24a4b7d8066 0x841524b7f8b7e 0xa141f14b8188c2 0xcfc47c43e384ee))) (q (q (w 0x2e1633187209707 0x4624b8c971031d 0x4f42d5411981f2 0x20222d5ca0f121e) (w 0x20523c2c8010f0a 0x2e1e42387f3077a 0xf8a5c4c4051011 0x6421f1c28104f6)) (q (w 0x11d4065411b8236 0x2c0443586a30e16 0x237443a83cb10ca 0x2e2e11186ee8197) (w 0x1c3c382893b0e15 0x2df249dc2230e12 0x92458d4b8d8f9a 0x32a5c7c8490e12))))) (q (q (q (q (w 0x12a426a493b9276 0x216442d87010e0e 0xf0c4328b0110d6 0x197429a85330796) (w 0x32c49d86810d5e 0x2b5a065c8750d7e 0x135640086fd0446 0x154c26a84031719)) (q (w 0x17fc3518b8f1296 0x32c2778875139e 0x279c2dd8a848197 0x24bc2ff84b30c2e) (w 0x1bb437a8b0710ea 0x2c0443588670e02 0x32c1e583c3078e 0x12ce06786528197))) (q (q (w 0x2c644e988611235 0x11ec29ac9cf1646 0x1d543de89b490cf 0x142c268856090d7) (w 0x20ec41b824913ce 0x2a14122891a9277 0xe1c30a861701de 0x11d442c885b1112)) (q (w 0xcdc19d894b1276 0x1abc32e8221043a 0x237457e89cf0d46 0x246a444c8750d7e) (w 0x14dc2b0875702ca 0x1abc10e840d0812 0x21d446e86bd0d46 0x2b6441a87c10eb2)))) (q (q (q (w 0x22244248249108a 0x22262998a9a843b 0x23761de80930051 0x2a4210ec0cb043a) (w 0x6ac0d385bb0aa6 0x17fc20684090676 0x273c57e86c513ce 0x20bc5be491b90ea)) (q (w 0x874277891b0f9a 0x246c55788489237 0x32e06588dd043a 0x1c2210ec7130d09) (w 0xc943ed48dd81a6 0xea42a582930066 0x18d4194894b16ee 0x1b0c57e86450d46))) (q (q (w 0x154426a403390ea 0x240401485570066 0xce065809f0116 0x1bba065cb1d0a29) (w 0x29411844d58126 0x135407280f101ea 0xc943ef40a587c6 0x2bf4149829d0652)) (q (w 0x18d43f98b870752 0xcc41a86c3013e 0xf8e2ce89708067 0x215446282450ead) (w 0x21d42ff82231636 0x246e06886e689ab 0xcec1bd81df15c1 0x99c4e783f30be6)))))) (q (q (q (q (q (w 0x27bc05c8b450d32 0x21d42ff8247080a 0x22621bdc6c30c86 0x34406786e71202) (w 0xdec39788750c92 0x1d843e4882b1012 0xfce0198847013e 0xfea2f9c1ad1235)) (q (w 0xca435d83fd0766 0xbb42c58323064e 0x1544586469987e6 0xc0423b84129237) (w 0x17cc4f384d909b6 0x267c1c0891b0182 0x1a643f183310c8a 0x192434083f307ca))) (q (q (w 0x20e441587c910ea 0x195a1f9c033108e 0xcc1f985f3812a 0xfce14e87e08067) (w 0x12234cc75b1279 0xd6c16140498682 0x14dc11088668587 0x21b428589af0b76)) (q (w 0x1d6e43a85ff0d7e 0x152c1d483f3106d 0x219e067870a87e7 0x1d7415182bf06a9) (w 0x20dc2a583a9074e 0x21b4200894b0a96 0x1afc4e78afd0c6a 0xa41de802b0d86)))) (q (q (q (w 0x67c44e4355813e 0x24ee067870e9237 0x1d943e6877b09aa 0x153c20083ff077a) (w 0xa41de89cf0d8a 0x13542a7883a89ab 0xa41de84d58d8a 0xa421aac355013e)) (q (w 0x27c01448a99152 0x26be0db811a92e3 0x1b0c31a809507a9 0x2921eac3550052) (w 0xd541ea80a58132 0xf541de897087ab 0xf561aa80a509aa 0xf541de80a50051))) (q (q (w 0x88429e40a586aa 0xd5628787730b2a 0xf5614683411151 0x26ec26ac08b0df9) (w 0x21fc2ff86a30652 0xcc01483bd10ea 0xf1c3c640a5814a 0x1d6c4f385bb0d7a)) (q (w 0x1dce43a85ff0492 0x1fe2052c09f0149 0x1fbc3a087f50eb6 0x2cc23a0c3a716ee) (w 0x142c3b487c50eba 0x1f143ae85348eb7 0x14dc53a85608a6b 0x1e360498b008ed3))))) (q (q (q (q (w 0x1c2c37a86ed0ee5 0x2d4c4cb88428ee7 0x1d02454c83b109a 0x6c1fd8353013e) (w 0x1a8c4a586c30c6a 0x1d064e783fd10ea 0x88428582bd0a69 0x1154462853703da)) (q (w 0x22a42dd835d08e6 0x252c194874105ae 0x1a8c2ff803310fe 0x2944fc866d10ea) (w 0x1c043b945358036 0xa404988651602 0x6c29a83bd0796 0x1aac190875a8a6b))) (q (q (w 0x13ac3b4815b0322 0x99c0ca822116fe 0x1abc2ff824913ce 0x1a8c4a5887f0652) (w 0x52c2ca46ab90ea 0x1d7441f8b230946 0x156428582bd0f8a 0x231429b81ed0442)) (q (w 0xb5c1ae847308aa 0xca42dd894b0d56 0x21fc2ff86a30cda 0x7b643a89f9139e) (w 0x162c191836514ed 0x7b429a455984f6 0x20c42ac41ed8066 0x2dfc0ad83548ab3)))) (q (q (q (w 0x286419681b90c2e 0x2b041c385590fca 0x1d9441783fb06a6 0x20ec421843d0f9a) (w 0xbec1fe88750d46 0x14dc1aa82b68ab3 0x127c252847302be 0xbec2ac82d706ba)) (q (w 0x10f4351866d0652 0x21d44fc89cf10fe 0x1d943e6884d1086 0x132c0f6882f1076) (w 0x7b601980a50a6a 0x15840ca84a71251 0x26bc444824913ce 0x7b443a86af0bfe))) (q (q (w 0xa43c680330a6a 0x2942a881ed077a 0xc82052c0a50aa6 0x178436c41ed94ee) (w 0xd5621e8ace856f 0x212c2a786c5109d 0x1fdc045890104ae 0x95e0528809013e)) (q (w 0xa8c14c835f154d 0x18d417d83a9074e 0x212c361887f139e 0x20e441587c90ec2) (w 0x22c48087f70056 0x29432b8553013e 0x2cd212bc09504ae 0x246445f42a38692))))))) (q (q (q (q (q (q (w 0x147e0ea851e86bf 0xc8229ac0830199 0xed22acc27704f2 0x8c22f0c27b04ee) (w 0x3d407880e50116 0x3d62b4854481e3 0x8c622a845709c9 0x243a043c88b010d)) (q (w 0xac429d8a6501ce 0x47e27a811e8a77 0xbc227ac4a910d5 0xab43cd4657800e) (w 0x2aca355c78b0da2 0x4e44b14741890a 0x1d6e579848508d6 0x1b423b4ca030add))) (q (q (w 0x109c40543f187e2 0x202a3b9c8430fca 0x2dc4401478d94f2 0x15d42bb88468fef) (w 0x1b0e00286c28aeb 0x93c58a4831918e 0x53416e80050172 0x21d60ca81e290d7)) (q (w 0x22262a4820f1535 0x2222445c4911409 0x270a444c5630a12 0x1435d48a99622) (w 0x265e51788148d77 0x20124dac21500d1 0x273a4e1c7d30662 0x33c38149cf800a)))) (q (q (q (w 0x251e12389468e07 0x279e11180cf0dfd 0x9aa132c1a104c9 0x142194a2f818e) (w 0xa9e30782a68867 0x1e424cbc9971035 0x225253ac7a10d8a 0x144eb4a798bfe)) (q (w 0x20d4087879a93af 0x274600289d0954f 0x10da1d2c0050749 0x1444c4437800a) (w 0xfbe00283ee9133 0xea221ac0050869 0x141d543a9800a 0xe9e00283a68757))) (q (q (w 0x22821fac00507e9 0x1418c48a1800a 0xc6e002831a8633 0xc7218bc005062d) (w 0x14482431d800a 0x21ee002887a920b 0x27e235fc0050d7d 0x142b949f9800a)) (q (w 0x1a5600286948ae7 0x29a2172c00505c9 0x1435c4a69800a 0x13e002804e8d73) (w 0x1492547c005151d 0x144f14525800a 0x173e00285ce93c7 0x6a033c00500cd))))) (q (q (q (q (w 0x1443f401b800a 0x15c6002857090ff 0x230a30fc0050c3d 0x1444348c3800a) (w 0x2abe0028ac0910f 0x235a326c0050c99 0x1436748d7800a 0x233600288cc8d9f)) (q (w 0x1af24ffc00513fd 0x1458a46bd800a 0x10a600284289583 0x296256bc00515f9) (w 0x145834a59800a 0x2b860028b3695b3 0x156a24ec0050939 0x1437b455b800a))) (q (q (w 0x2bf60028b628def 0xba583c0051689 0x14341402f800a 0x60600281808d07) (w 0x1332359c0050d65 0x1459444cd800a 0x27be00289ee962b 0x269a15ac0050569)) (q (w 0x145ba49a7800a 0x29b60028a6c963b 0x23122fdc0050bf5 0x144fd48c5800a) (w 0x2ca60028b7693f7 0x29224cc0050931 0x1434c40a5800a 0xfce00283f28d33)))) (q (q (q (w 0x1912019c0050065 0x141f34645800a 0x1a1e002868687cf 0x95a1bdc00506f5) (w 0x12fc3b64005800a 0x95e45c8a73090a 0x6a3b6c57b1099 0x18d41d44b31831e)) (q (w 0x1b4c13b8740966f 0x224e0a688928e83 0x1625a2c1910035 0x1665288323000e) (w 0x1e3a528c0b91581 0x1f9e40087e71412 0x28261e283c90c2d 0x2332560c1f7045d))) (q (q (w 0x1522466c2dd029a 0x13625b1c2271266 0x192434084350602 0x123c53e4b71866e) (w 0x10d253ec54d0a92 0x7025bac32b0802 0x18c0e04b7780ca 0x2df60bc80cc80c7)) (q (w 0x29ca5c3c13f0231 0x1832499c2271266 0x60a306c37d00d6 0x12fc5124b8d825e) (w 0x2e3e2908a1c944b 0x5d6519817513bd 0x2e460a6897d10a5 0x2cb2316c1370c59)))))) (q (q (q (q (q (w 0xc843f04b93971a 0x2e5614983a88643 0x1ae25cbc8f713f1 0xe4c2a34b99829a) (w 0x11ac036813b0522 0x18fc1fa4b9b891a 0x12401e463f89fa 0x18bc1d440498646)) (q (w 0x86431384308753 0x189e09184708433 0x27421a8c06506a1 0xd6c1fa4b9d86b6) (w 0x2e8621e89b6973f 0x12ea541ca830035 0x2c55a490b9216 0x27641fa4ab58022))) (q (q (w 0x189431e866d0d22 0x6a5d1c2dd087a 0x15a412f4ba58622 0x2ea604680d6974f) (w 0x20c0228ab5037d 0x97c5d480cf012e 0x161c57d41bf8bc2 0xa4458581be95f7)) (q (w 0x15342a4848f0922 0x2bea0dfc5e11622 0x2ea625f85451616 0x2eae12f8983091e) (w 0x161c13182470e41 0x2eb6188895084c7 0x21a457d82270256 0x2eac14888c10bb6)))) (q (q (q (w 0x17845888a77027e 0x174a5d7c90d037e 0x6cc00d809f0b0e 0x23041078195175e) (w 0x2c4409f8bab0522 0x153c48681bf0bc2 0x123c5b541bf84be 0x29dc0df84eb09d2)) (q (w 0x178412f890d1622 0x161c2c28814837f 0x174a0dfc1bf16d7 0x179c00d858711c6) (w 0x2bec107822f0122 0x2bec5128171013e 0x14842a489cb03e6 0x2dac4868b8f0a9e))) (q (q (w 0x1e42048c25f037e 0x204440988170bc6 0x161c2e9c80d0f5e 0x6445d7c01b0bcf) (w 0x2bec2ed82270256 0x15bc25f84df09ba 0x151429684cb0716 0x14842a4820f1396)) (q (w 0x2dac4868b8f0a9e 0x1aa45334bb184be 0x204c40b8791087a 0x151423985871022) (w 0xa4c04f8549041e 0x153c0488bb1076a 0x2dac4868521171e 0x2bea048c25f037e))))) (q (q (q (q (w 0x6fe08080fb01fe 0x29dc354c3b10649 0x2440df8b6b079e 0x2ece2c387b08123) (w 0x1512048c90d0122 0x2ed62718a770a42 0x5a45dbcae702ad 0x6fc5d98bb482d3)) (q (w 0x24340b48b6b04be 0x2e42d3861e82d3 0x205c390835b048e 0x51c2a785a78b0e) (w 0x298a30fc3fd04be 0x187a531c157000e 0x2445ae834514d6 0x5a40948bb311b2))) (q (q (w 0x204230fcb6b04be 0x5ac2b74bb58b0e 0x187c5318bb9897e 0x2ecc53b8521171e) (w 0x24412f8b6b0252 0xc8a30fc169121a 0x13a457384bd05e2 0x97c0b4861f16d6)) (q (w 0x187e2c3881282d3 0x98a5ddc18d0035 0x534471823d116a 0x1c8405c818f0036) (w 0x7cc57d85df0b0e 0x139c2488549041e 0x14841fb88d902d2 0x97c5d983410522)))) (q (q (q (w 0x187c48681bf068a 0xa442908a030482 0x2ecc0df83450682 0x169a131c25f121a) (w 0x15bc1fe8a6b029a 0xa442908a030a9e 0xd1412f8bb30682 0x63c00d861f037e)) (q (w 0x2d740b483f704c6 0xa4429088d90122 0x2ecc0df83450682 0x29520b4c25f121a) (w 0x277c27584bd091e 0x7cc57d426389d2 0x15ba1fbc25f144a 0x121426f854100b2))) (q (q (w 0x139202cc263091e 0x2441fb80591752 0x24340b488ab04be 0x169e2c388168a83) (w 0x5345da84a1087a 0x137c2a648b58c3e 0x8442de86929407 0x1d2440b87910426)) (q (w 0x6c00485e70b0e 0x148c57d815b0366 0x187c5da85490a12 0x124452982f105e6) (w 0x260c51984e50646 0x98c2a088811406 0x97c2ab84cb02d2 0x2dac486852d0122))))))))) (q (q (q (q (q (q (q (q (w 0x83c3a98bae82d3 0x97c2a881688a83 0x1a4e2a8825e82d3 0x22ae48688ab07ed) (w 0x11a24c1c61d02d1 0x97a501c4850c96 0x161c3c84a258a9e 0x29561078227039e)) (q (w 0x2bec25f85d50add 0x41431b85eb14aa 0x169c5cd846b006a 0x280c1498a25088e) (w 0x2d741db848514e6 0x217434988d90122 0x29dc1c9825f0682 0x280e0b48bb3037e))) (q (q (w 0x179c52ac2150f21 0x1bfc0c7801b0012 0x5c427385430b0e 0x3dc25f8bb90ade) (w 0x14b4265825f01fa 0x174a5cdc1690726 0x63c00d8a1114aa 0x7bc53185870dfe)) (q (w 0x13742718afb0ade 0x132c12f85470922 0x4fc52e41ef8a5a 0x137612f81f315f6) (w 0x179c114822715f5 0x1384531818f0036 0x83c2a184dd0ade 0x14b42658b9b03de)))) (q (q (q (w 0xe4c1a083db10ba 0xc8c5018bb314ee 0x97c0488169037e 0x2dac12f854f121a) (w 0xc94012818889c3 0x2956318854a8ba7 0x15bc0f7854309b9 0x2954337849f094e)) (q (w 0x153c2d38b9b087a 0x97c446839307b2 0x2dac48682d7076e 0x1a4c46c809116ba) (w 0x5a427088e9176a 0x161c0df88131306 0x2460b480910ba6 0xe5453988ab0de1))) (q (q (w 0x11c14883db0726 0x28cc0ba88e9097a 0x24345b581bf1406 0x9e44c1816904be) (w 0x2daa023c09109c2 0x179a048c0470692 0x28cc2a48227041e 0x6c4868afb0a5a)) (q (w 0x13940a081bb0372 0x11c2b5856909d2 0x132c048825f0a9e 0x22ac2b7416996d6) (w 0x6ec57d8b0b0a92 0x2434310825f09d2 0x2dac023809102d2 0x7d45d8839c8377))))) (q (q (q (q (w 0xa442a2854900b2 0x12f42b6856715f6 0x18845d581bb097e 0x15440238169121a) (w 0x6fc048855904be 0x25fc45a416996d6 0x18cc00d8abd1542 0x98c01a81b909be)) (q (w 0xc94556829316ba 0x129c25f84bd15f6 0x6fc22380910ab2 0x154446c8169076e) (w 0x188412f854f0b4e 0x6ee5b58047121a 0x2ab40c486570645 0x223a0f7c559064a))) (q (q (w 0x19bc32e845f0526 0xe5454584a4872b 0x10f40a681ef051a 0x6e42398bb50036) (w 0x6ec27484e51466 0x11c486861f0b4e 0x156412f854f0aa2 0x5a45b581bf0122)) (q (w 0x11c2c387d4808f 0x129c51c86328123 0x10f414e89eb0862 0x184419786da82d3) (w 0xfd41be842f04e6 0x7745a88237084e 0x6e40d9861315f6 0x53425d801b0cf2)))) (q (q (q (w 0x1a442158acf0296 0x196c31586430cda 0x97c2ab845f0cc2 0x2dac265890d0a5a) (w 0x113c21e809105ba 0x16441b083f48377 0x12ec33b867b0b12 0x2b3c06d814f0296)) (q (w 0x198432d86430cda 0x74431f423785ba 0x52c485432f86c2 0x18e42134395829e) (w 0x1674321839d847a 0xe5456786750ce6 0x109e16e8557065e 0x190449f838709ed))) (q (q (w 0x23fc56783590cde 0x2f405d8589072a 0xa8411b885b084e 0x113c0dd826f052e) (w 0x2dac265825f0aae 0x266211bc43d0122 0x24fc1f48ac5070e 0x20321cac49f0cde)) (q (w 0x53c1ce44278b0e 0x2ec197414f817a 0xfd41ca83ee865f 0x164c34f861706b2) (w 0x8414b814f065e 0x216442d846108be 0x19cc2ce865d0c86 0x8dc24f86750cde)))))) (q (q (q (q (q (w 0x1394239853f0922 0x2ab417984bd09d2 0x155c21e816916ba 0x6fc5b583b704be) (w 0x109c486852d1766 0x169a0a7c09105ba 0x23640a781698a9e 0x97c30f855104be)) (q (w 0x192c559414f976a 0x121451984bd155a 0x2434023825f029e 0x53e5d981bf16d6) (w 0x24402885870db5 0x65444e861e846f 0xd662a888d8865f 0x187c048825f05ba))) (q (q (w 0xcbc2eb862b0632 0xcbe0a783290122 0xe5630f88cd11b1 0xe76048825f0aa2) (w 0x2ed42d3821911b1 0x97c45c854f0aa2 0xca40488b6b121a 0x189433680ec8433)) (q (w 0x24446c82dd0632 0x864253861f0652 0x243429783cf16ba 0xedc0df8bb3065e) (w 0x97c2a8814f16d6 0x15bc29f88ae8433 0xc6432f84a4884f 0x187c21e82dd029a)))) (q (q (q (w 0x2ed434988d90122 0x153c18785a71172 0x97c1978219069e 0xca45b5890d008e) (w 0x2ed210cc14f05a2 0x21c4149829d0da6 0xedc2a785a706b6 0x24341e78b5d0652)) (q (w 0x14bc2a888d905ba 0x2ecc0df814f0c3e 0xcbe0488b6b04be 0xcbe1978a25088d) (w 0x2bea10cc219046e 0x22e408e88b10366 0x2dac486825f090a 0x6dc4588afa885f))) (q (q (w 0x243412f84e30366 0x28f40c844bb96d6 0x63c0a384dd959e 0x187c2a8843d11b2) (w 0x2ed425d84e708e6 0xc3c2d38447085e 0x6c197834f0a9e 0x53c42e82d10432)) (q (w 0x2dac0df8bb30122 0x13720a7c04704be 0x266a10cc2ff087a 0x734477432f890a) (w 0x137645d801a869f 0x1ea2270c5670a89 0x24e42a245438bc2 0x10bc27845d3943a))))) (q (q (q (q (w 0x15a45438a0b090a 0x11c12f85d30ace 0x27c486814f076a 0x53c2a18029088e) (w 0xd6c277835316d6 0x11c5d385d2885f 0x97a278c14f0bc2 0xd64217816982d2)) (q (w 0x53c07a435984be 0x8da07ac25f121a 0x187c29088cd0a5e 0x65425d801b0a8a) (w 0x3d427284e70652 0x24345b5814f04be 0x1a4c46c8bb3037e 0xae615c836e81eb))) (q (q (w 0x6c5ae809f0bcd 0xca427182190d9a 0x29f42b7820f07ee 0x2e8c15c828d0a42) (w 0x132c0a780470c3e 0x14b45d981bf06b2 0x123c239869311b2 0x3d42428bb50922)) (q (w 0x24342a785a716d6 0x148415c421984be 0xe2c2a782b887ef 0x3d424784850432) (w 0x2dac0a7804704be 0x164207ac693121a 0x216c42c83f50542 0x1974321869d08be)))) (q (q (q (w 0x266433786730a2e 0x28942d3843d093e 0x2bec5da837903ba 0x123c24884850522) (w 0x2dac12f855708e6 0x24342968bb3037e 0x266210cc61f05ba 0x169c16e843d137e)) (q (w 0x97c486814f1212 0xa44157836e8543 0xa845da8b8f08d2 0x187c10c8909088e) (w 0x3d425384bf097a 0xd645b5814f04be 0x23645d981bf121a 0x159c50e40f58d26))) (q (q (w 0x65419483948433 0x2bec0d9801b046e 0x148c242854d027e 0x28cc29788b9143a) (w 0x2e3c5d986930432 0x2dac0a7825f121a 0x291c32d41bf837e 0x26dc17d845f0376)) (q (w 0x2e8c5ae86cd053a 0x139427484731272 0x2ecc1ac814f008e 0x187c21e88d905ba) (w 0x3d40b481bf176a 0x2d720ddcb6b0d26 0x11c49c8ba30d9a 0x8665da8bb3029e))))))) (q (q (q (q (q (q (w 0x6c26082370739 0x65425d8afb0a42 0x86427388b10a8a 0x24345b5814f04be) (w 0xd640dd83291766 0x5a40df861f11b2 0x15320ddc69301ea 0x2434296814f0a82)) (q (w 0x53c0dd84911116 0x5a427781bf0996 0x2e820ddcb6b121a 0x1a545ae85091362) (w 0x10f40dd83fd09e2 0xd640a7861f05ba 0x5a40df8bb511b2 0x2dac349890d01ea))) (q (q (w 0xa742e98b5c8377 0x1424337865d08be 0xa844cc849f08e6 0x129c30f82dd087a) (w 0x5a40df8bb50376 0x2ecc34988d901ea 0x2dac0a78047121a 0x266c50d404786b2)) (q (w 0x13aa0a7c48501eb 0x111c4484169891e 0x6a0ddc4911212 0x11c04841bf8bc6) (w 0x111c0a287dc808f 0x1dbc49e85ff10e6 0x22e436a81950366 0x11c57884bf0982)))) (q (q (q (w 0x6ec242899b171e 0x83c50e85190a46 0x1b446f40919312 0x54008800b097a) (w 0x29dc0ba8a3315a6 0x6ec22c85230122 0x28745c784851336 0x24627084e480db)) (q (w 0x1184250817d04d5 0x27e42ff865d0cda 0x16bc51f8b430d7e 0x16342a4843d041e) (w 0x2074148854f0a42 0x12fc25e84df15da 0x11cc1188047094e 0x5160488491091e))) (q (q (w 0x118427c81fd04d5 0x1afc2ff865d127e 0x142407284c71686 0x10f423980470a92) (w 0x2c33f854f0b1a 0x8c42488011002a 0x83c5a3400b8996 0x1244023881d0016)) (q (w 0x51427481950122 0x1524046822e8017 0xba404f82910a42 0x8c4079832314a6) (w 0x2c0488491091e 0xc9404b805c8017 0x1e72005c0910016 0x118c22f810f087a))))) (q (q (q (q (w 0x1e5c46b8704802b 0x543cc405d9022 0x2a00ac463021e 0x276c192400b92ae) (w 0x7d42a8856b04c6 0x123c25e829109be 0x2c29185490462 0x197400a40f38122)) (q (w 0xc9435f805d0526 0x13a40ca8bad0036 0x1642ed812b01e6 0x1a942488473008e) (w 0x15240f98551044e 0x153c048800b0a46 0x561ad83aa8017 0x2e2ac806d0015))) (q (q (w 0x1c8202cc0471685 0x1aec02ec0470e76 0x29ac29087688123 0x2d22079c34514ee) (w 0x11645b64145808e 0x8de02382668433 0x97e10782410289 0x1da407983fd0121)) (q (w 0x17fc2a4820f04be 0x11c3898b430432 0x2e0058b110652 0x2461ad809f0fa1) (w 0x177c38d8b43128d 0x15142a4848f041e 0x2bd457884bf0f4a 0x24455740f39116)))) (q (q (q (w 0x15443ee87d3087a 0x3cc28485190fc2 0x1b400587db008e 0xd4c2e987d08123) (w 0x13e427e8a6f0a12 0x73421e86bf127e 0x153c3ee87d30fc2 0x1e2c3ed87a50aa2)) (q (w 0x11c036800b0122 0x3ce11186f880db 0x97e50d82cb08d1 0x117a150c92f0ae5) (w 0x24bc44f42998532 0xeaa157c573168e 0x2e5c2b043458c6a 0xdbe30d89f886b3))) (q (q (w 0x15ca1cac34909d1 0x100c219439d938e 0x122624484ea885f 0x12ee2a28ac10a99) (w 0xd62263c97f0ae5 0x22021acc4a90aee 0xb9c15544e187b6 0xaae1a18323064a)) (q (w 0x296a278c1ad16a9 0x7f45b34517826a 0x15de31586c28a83 0x13940ca847310dd) (w 0x67c25b45a789d2 0xe7616e839c8ba7 0xfd22ebc4030d75 0x1e2c3cc835b05ba)))))) (q (q (q (q (q (w 0x2e5c2b245db8f1e 0xb8e17a82e28bc7 0xbd61dc83bb0c2d 0x26ea2bbc5770d99) (w 0x1aea2f3c5ff0d46 0x12da308c5790822 0x186e1238613808e 0x187e14e8b370d85)) (q (w 0x178a310c1ad03c5 0x101c39445e38492 0x131c25246259086 0x3dc25f8928898f) (w 0x18e60e686b88c67 0x1ef20c1c1a10305 0x18fe1388275093e 0x178c2b083870a25))) (q (q (w 0x19065a186af0492 0x1c2c42583db1311 0x20a41078215042e 0x23d41d346578f8e) (w 0x197e0d987188cb7 0x1bda330c93f09f1 0xb0c3e8466f8662 0x1f4c3f087dd0fb6)) (q (w 0x19d649288108ce7 0x152a33bc3bf0d8d 0x5233cc80b165e 0x6644014015853a) (w 0x1b5a349c8070333 0x1b0a34ac6df0c3e 0x2da440a46a5808e 0x1b5e59b86a48da7)))) (q (q (q (w 0x13ee27d835b0d25 0x1a4e02389a9096d 0x21221bac38d06e9 0xdd42a447198342) (w 0x2a5c40a43758986 0x111c48744c38bba 0x1f5443587208bbb 0x1dec3fd88131036)) (q (w 0x29cc1ec822e8edf 0x3f4260851b13fa 0x147453944c181ee 0x23b423647a9844e) (w 0x1f0a236c1d50a3a 0x24b41ee47d1865e 0xe4e53989890726 0x16ba42cc3b10311))) (q (q (w 0xc14192411b8236 0x119c4bb4305864e 0x16be1a983a488cf 0x10ca42dc3bd102d) (w 0x1244275486b877a 0xc4c556800a90df 0x21c622b88b28017 0x2a6a440c57914d9)) (q (w 0x1614584488d8af6 0x223e0a988d28b0b 0x2992217c579085d 0x15fc05248918bc2) (w 0x15fe2c18b70814b 0x282a118c23113d1 0x2c44525489f8bc2 0x17862f089389157))))) (q (q (q (q (w 0x97a24cc5830931 0x40c55a425f9336 0x54606d81508207 0x145a457c27b14f9) (w 0xcbc2604517889a 0x22c62bc89fa8983 0x109a2bec57d0d0d 0x9cc3064427897a)) (q (w 0x1a1e58889bc8c1b 0x2e421f3c58707cd 0x14fc1fb415f82be 0x16062c085a687ef) (w 0x2162134c04704d1 0x14b405245a7804a 0x95e07e8256814b 0x172a2bdc57b0bc5))) (q (q (w 0x160c32245cb844e 0xa0e14183d48b07 0xdea1eac51907ed 0x13042da437b8b0e) (w 0x2cc21fbc8b913be 0x13061358895032a 0xdb642f836d0645 0xc7a280c5010769)) (q (w 0x2d4c11e424d849a 0xb3e1678466863f 0x1b8a233c44708e1 0x2144056451980a2) (w 0x12a44f140ad8db6 0x184438e45878662 0x194a2dac87f165e 0x1b6a2f1c7cf1102)))) (q (q (q (w 0x2d944e74645833e 0x13ec48b471d90fe 0x1bf227dc36f0d22 0x10d41df8b2f0806) (w 0x1e82428c39f086e 0x206c427870f124e 0x20c64188b1490b3 0x1f7a440caad1409)) (q (w 0x211a459c7e515fa 0x211a45ac79b042e 0x85c44648d98b06 0x23a60a68ace91bf) (w 0x21f2476c1ad096d 0x1f7c37c87e315c6 0x1d5c28b487d8fb6 0x197e0db865e91df))) (q (q (w 0x3bc542821f04d5 0x242e1e686150c2e 0xe461c8885d0d15 0x173a345c1b710dd) (w 0x173e18b82f704e2 0x10cc21b832d1645 0xc40ae815090df 0x1e20aec23b0472)) (q (w 0x29dc1924079858a 0x91420f42a98552 0x15ba0a4c1970292 0x15ac11847638ec6) (w 0x25d4420423189ca 0x11c5a3490d8f32 0x24960238aae922f 0x18f4493c04713f1)))))))) (q (q (q (q (q (q (q (w 0x2e72494c2dd07de 0x24e605c892d808e 0x1c6a4a3c2dd0631 0x5343ee4975848e) (w 0x260e0cf861a92ef 0x1bf24ccc14d0d65 0x2e0422f499b842a 0x1f8c46c88189353)) (q (w 0x2e412386b291b3 0x287c20282b69363 0x1baa15bc9cf10fe 0x13bc4ce49b78446) (w 0x4dc0978460937b 0x22e418789de937f 0xa4453b8168938f 0x276e4ae89a082d3))) (q (q (w 0x1e624f1c57913fd 0xef443f47778eee 0x27ae0238b5893d3 0xe8445c813915e5) (w 0x27ee52f81908273 0x136a4ffc33310fd 0x19d454942a18542 0x1faa501c8151026)) (q (w 0x112c3fe882715a2 0x13ec4fc47eb88a2 0x484003895089f7 0x205457e881a940b) (w 0x286e34c86da9417 0x2cbc36382490ba5 0x126250fc029077e 0xf0451a44998342)))) (q (q (q (w 0xe3417481ec944b 0x4c49583b5115e 0x1aec268857a946b 0x2bf400d4a3983c6) (w 0x26e607c89b8947b 0xabe0d082af15ad 0x2d244e785330841 0x11ac0a18496947f)) (q (w 0x291e1de83e68287 0x194e04a809b0ca5 0x232644a88c90619 0x2a02525c5571231) (w 0x22b414882cb0a02 0x2ab44fe8a1d1212 0x12141978129138e 0x2a6456983a08597))) (q (q (w 0x242618282908a03 0xfe248803f0a99 0x191a52ac1ad0dd1 0x242252dc7cf15fa) (w 0x17a2484c2b10ed6 0x111c233c467004a 0x299659c881094bb 0x63a233c12308cd)) (q (w 0x15e42eb416b82d6 0x175e34f86408af3 0x12842b88a8509e6 0x2b644bf84a90096) (w 0x9241ac8b590b3a 0x175e54285d68c83 0x135a536c2111119 0x15c432084f312c2))))) (q (q (q (q (w 0x25fc497804b0942 0xe1c5ac859d15b2 0x15ec17d824906b2 0xb1c520404b8952) (w 0x135c10982fb0096 0x2b6449786c10dee 0xd641c38b590c12 0x12e254857b0492)) (q (w 0x190437bc2ff0035 0x1d8402581950342 0x132c2ba882b0f92 0x2d643048a6d1082) (w 0xbfa025c4cb0aea 0x11c43c8235069a 0xd3646f879c846b 0x128a2bac5511099))) (q (q (w 0xcac47746419516 0x7ac0b08387058e 0x2d1c43d88c510fe 0x1f143ae8b490b32) (w 0x1c2c1e58223008e 0x23be130806890f3 0x2d64304897d0ae9 0x26d44464575808e)) (q (w 0x66c2a8884d0492 0x209c0a68575032e 0x2d642ce8609107e 0x1c2c2bac781008e) (w 0x2824196887e92c3 0x90c43085950c2a 0x235c5a481970336 0x25fc32049b5842a)))) (q (q (q (w 0x129c41f814d0ae6 0x275c4228349072a 0x19060238781042a 0x1f84320819511ad) (w 0x1d741ff8401136a 0x11c3c088270f8a 0x26d625383948c83 0x165408781e103fd)) (q (w 0x66c4ef8617106e 0xca41958195032e 0x212c1e283c90b2e 0x1afc35d88d71692) (w 0x1f143ae8879139e 0x8544eb8845104e 0x2906023870b0f02 0x274c4f182511679))) (q (q (w 0x1b41ca884d094e 0xedc1e281950336 0x273c46b8b491096 0x2114413875d0b32) (w 0x11c3c0821513ae 0x201c3208a410fc2 0x1cb2128c9610e16 0x11c4e7840501a2)) (q (w 0x9144854641900e 0x2d0c10d85ff0afe 0x1d740d089d7056a 0x11c3c088270f8a) (w 0xf161e583c9078a 0x28442a48073163d 0x18244f540739312 0x1cc1078b4a9217)))))) (q (q (q (q (q (w 0xd24048803f109a 0xf2c42583c5108a 0xc4c32083b71292 0x9443ce89610e16) (w 0x10bc4e98a08807f 0xff41db876880e7 0x14bc35d887f0a42 0x1cc42689f50652)) (q (w 0x16340ca819b0482 0x89c114826b1342 0x209c3e2875d041e 0x231c3c087c71052) (w 0x11c5a185ff0d86 0x163412b800880e7 0x132c43c884b00e6 0x11c36188c716ea))) (q (q (w 0x9443ce803f0fc2 0x10be3858961100e 0x1fd4241817d146d 0x129c4408665073a) (w 0x20dc27684270b86 0x14bc1fe83ff065a 0x14844e7887f13e6 0x151c1db8447107e)) (q (w 0x209c3e284911116 0x1afc32e87c71052 0x11c36188c716ea 0x66c0ca884b0996) (w 0x3b441f417d8f02 0x5f421781dd0b7a 0x15cc4bf875d0482 0x132c43c884b00e6)))) (q (q (q (w 0x11c36188c716ea 0x9443ce803f0fc2 0x21343858961100e 0x1e040cd8197032a) (w 0x21fc1ff8a9480e7 0x21842ca8a09139e 0x66c03982670436 0x209c3e2875d032e)) (q (w 0x231c5ba8b430bfe 0x201c38587810d86 0x11c01f87e112c2 0xffc196861680e7) (w 0x2dd450489cf10fe 0x12da076c6c3118e 0x11c3c08197048a 0x26844e9807282fb))) (q (q (w 0x1d742ca821b04d6 0x209c0768b430bfe 0x201c023817d0f8a 0x1c2c4b0803f0fc2) (w 0x66c10f8b4680e7 0x160c4a483c484a3 0x1f841288073108a 0x1c2c0238781007e)) (q (w 0x28241818060807f 0x16a435d887f0152 0x15d440340618d86 0x282430a89cf07fe) (w 0x3bc0308339067a 0x1a6410d817d0b2a 0x11c41387c50eba 0x1c2c3c086e5033e))))) (q (q (q (q (w 0x1a643724073807e 0x1c2c01f8073043e 0xfe40b80470f02 0x174c372407381a6) (w 0x1ce023878100e6 0x1cc01f80cf1241 0x1ce1e583e6807f 0x209c3ae82610195)) (q (w 0xcd403088168153 0xfc41387c51576 0x15a406640618dca 0x18400780410106) (w 0x16344a687830a42 0x1e742ca81190b96 0x1d743858215043e 0x9ac265803f104e))) (q (q (w 0x2d0c2ff86e5035a 0x1860c585be8083 0x88c3ce808f0e15 0x88c44640cb842e) (w 0x85c2f8879c82fb 0xfc0f18b49032a 0xc0e42682490eda 0x90c2c781350a29)) (q (w 0x2d2443681610492 0x209c3ae86bf0852 0x7e20b0c697008e 0x9243594335845a) (w 0x201a1e2c5570eda 0x2b943ce44278aa2 0x10be107803f0cae 0x120e425822310cd)))) (q (q (q (w 0x13b63ce8491957a 0x1c2c291807b0669 0x145610b82151096 0x163428a84df09d9) (w 0x70c01f81b70366 0x212c42d853689db 0x7e43fa85090a46 0x1ee239807b0126)) (q (w 0x148c2478a6b0add 0x1ec38582231096 0x1e7410787c71052 0x1e7427684910a2a) (w 0x16344908b470a2a 0xfc0ca81b3036e 0x70c35f886d0482 0x1b4076881680f7))) (q (q (w 0x87c42585950a7e 0x1d74067870b0446 0x1fd210fc8270f8a 0x1b441b85e10d9a) (w 0x121410c853f07aa 0x201c10f85391096 0x20fc2b785510a12 0x13a42398a6b0652)) (q (w 0x1f1c41484e71512 0x1afc43686c30c56 0x1654504870a843f 0x33421b81a900fa) (w 0xd2401b88170dca 0x63c19181570652 0xe7416d87e106da 0x1d742a8856b100e))))))) (q (q (w 0x1f1c41488270f8a 0x20fc25f84a7007e 0x128c36188c705ae 0x248410f84a7107e) (w 0x9040f0807b048a 0xf1442686b90d66 0x212a16dc57312fe 0x168c385800b0446)) (q (w 0x201c1ce87e1019e 0xb6c5a3842f0aa2 0x20fc57f84a305ae 0x87c25384bf097a) (w 0x1f1c41482451242 0x15cc4bf8241007e 0x1ae403d81e10386 0x1ee1e2884d0d66))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,9150620989088540393569),(4,73148498417721920294600872),(5,626472924403031012219519860930),(8,1026919682631073931),(10,12618090917005437362255),(12,657604719695413264),(13,1425454),(17,132502963167313),(19,8486484172436829233322),(20,1753174),(23,4722884455657577725994),(25,74962256289190918019350625),(26,12618090910408166268998),(31,16241770610),(32,189339823411230062629459979919865550608984340504674348),(34,1139523417277702292),(35,129),(36,596749668299977667944694022283),(37,1116961435118608439),(39,12322888955985366491143),(44,413),(46,175932330213432),(47,7140032177226189398194074076061783),(48,76171219011296498371879079),(49,8855378505021028368525),(51,874024357051469338153752739869),(52,6368958896100940936211556945182760),(54,1139547611097399374),(55,8523413684433464967302),(57,544997683828817945),(60,3166841946426044148030950735741819418986127386),(61,8929309569562014203930),(67,9150666051479267909830),(72,9335174030109896532046),(82,1035928528602734689),(83,100065826226204),(84,511824891592419417725439748269650922078257),(86,747768377314694175176274599974),(99,136351656902713),(100,1116992769656299574),(101,1089945334979641401),(112,873790146729820294),(113,873792345753075846),(114,7158165463545855164550),(115,124804368777350),(116,911232676960712175905661231149),(117,174243515532930815652669516355605325275170),(118,1010197761372883686390122430489),(119,14905419600110310195234),(120,9150458859502760444038),(121,927825094242844729),(122,8560329705974331457736),(129,1026919682832433320),(131,14362787926),(138,2028374673607142817089751238328326),(139,10847144907794660253702),(140,1089972277175771305),(141,8412539555311223431340),(142,1121523315976298665),(143,1089998118584770729),(146,1040455772629491847),(147,247607957162471252242194317318),(148,16175112368),(149,1035927981128999046),(152,127008023118031),(156,75264524664630714949877934),(161,9150666051479267647654),(162,491576),(164,1950159806002487341),(167,75264524642109967228846280),(168,262473513392659557448776220682),(170,11678351531),(171,11544125578),(172,11678343306),(174,6368939089060312347606961734664232),(175,110024055992072573058146347),(176,14315763338836540063799),(177,175930450771997),(180,616566985757421332853243265200),(181,103915661418669),(182,119860660584586),(186,1121528813870252205),(187,1135039612819316912),(190,175930250043417),(192,3288653839),(193,1360149213027319846),(195,175930249437201),(196,1035947225669755014),(204,111833681617250121631350834),(206,117659959230603),(209,132505044328583),(215,2271877479334687806636249575604240),(221,9335174030110903435433),(223,28913143082234421342762507590416400439),(226,1121528814205796553),(227,508936997617057817),(231,1396179110161997862),(233,1630362445917470767),(235,100067639189650),(236,133052988022930),(237,133053122240658),(241,1024048),(243,563003285842821168),(246,72846193301955953345216706),(247,616563661211444419718603727052),(259,133606837706953),(268,76473745672688416541237442),(270,932341339932147846),(280,132506722214096),(282,136347495260187),(283,21475328056),(294,14020102025498824892461),(296,70371898630169),(297,4103505916690493054526937070523963172245274690),(298,1080985420496978064),(299,75264561580636857687212205),(302,16912982172),(303,8560329705974331482318),(305,626472924402985975673557475504),(306,11806492730052850417711),(308,21475328048),(319,14794739153262386675778),(321,626472622171585122908306514120),(330,576514084456489033),(332,13208337187768711700553),(336,576522881690370096),(337,1085487920612253835),(338,247614002861602096447494873094),(339,14352026303791855362054),(340,72846193315469501341966530),(341,69823878784447326914625681),(342,1657386792259280913),(343,4722911480553474228271),(346,7583793199),(347,65894057930196373654478936),(348,599232500292505204447992463560),(349,64685206127272410331078795),(353,111829881547431942942285874),(357,9187573055923462791344),(358,11142189231282564972561),(359,131957033328807),(369,12175256457150223441930),(370,827043686533867342118183862342),(373,6442836011),(375,130305953980587),(376,119860459298954),(378,123314123386405015691821122),(383,11812593707),(385,1135040162507464818),(386,13893214406),(387,1116992773615460380),(389,14161338506),(390,1585329197751664719),(392,7933036814229268979851),(395,1504246261309063238),(396,1504246261309063182),(397,1504246261309030414),(398,1504245711217672206),(399,11585690253569443618842),(400,8929160991461878939726),(407,136905372786883),(410,75264635128894884081246356),(417,8412670175645416308881),(418,235851083300934),(419,68916594069877852527411339),(421,1010270902270517682980094640178),(422,11807006178347884421234),(423,4243021383720855978010),(424,1080978823225868465),(426,109412029908202684592807978),(428,563013732679901244),(430,1135039612819472587),(431,11585690271164783804463),(433,13577312604388730871887),(437,1121523865060548665),(438,8744783628215493673154),(439,576524531696025650),(440,981902380739747986),(441,1089988771796639890),(442,9187568539678109270162),(443,1089990970954113170),(445,34155844189827212159238173),(450,100065289355292),(456,72846340947973834647601346),(457,75264524642103368145567896),(458,1085497266461343889),(462,4722852930459380867114),(464,1121528813870399654),(466,1540279456911474758),(467,188022394642514),(468,227055057428550),(469,188022327492678),(480,117657945710681),(486,2434136767347830231678982132613144),(488,8412692696941886718105),(489,1121514518809747640),(493,9187505488733100589209),(495,136354006220952),(496,819754099772031030),(497,1950155407419211802),(499,544997683829080120),(503,1558296054712647754),(504,55011438017770938809581622),(505,103372086837123639960862807),(506,1558295504352788506),(507,623997044398305783554130706577),(521,2515266406971510306941989988876316),(523,8412710713539151020189),(527,130873009199294453656182826),(528,563013731606028348),(529,56826586155609843855182518111602556934),(530,1585333595798102089),(531,139104462192730),(532,8120623152),(533,12322906976431257542726),(536,103367400792108542938767439),(537,1585337444088905816),(538,1585337444088905808),(539,1585337444088873040),(540,873799495061913738),(543,194620672491619),(544,194621209362531),(545,108211921663782136115421222),(546,977399328853983289),(547,1982691),(563,73148535500378296238399663),(566,9187573047676252905653),(567,8929021365028345757808),(574,13208413748962376736809),(575,7627077366491404415415201427030088),(576,9187527987483609186358),(577,1117025759031869497),(579,1135039612752437449),(580,1085494517749383337),(585,1080992019110232232),(586,76171477306276163790143656),(587,9150666051479267508390),(588,4169432588351825379375),(590,63145347830456800377835441619514777626),(599,886441239347285044675279118434),(601,689131016598634524),(602,139100435464246),(603,8590426160),(604,1630361895557636173),(605,9187523502580377649304),(608,1441245347837780024),(609,131955220938833),(610,138554573168812),(611,576519582752784426),(612,138554371711148),(614,22951944259),(618,119859049087000),(622,1044962122311065646),(624,626472924476817982466171535513),(632,13577366650333239713809),(634,37783101318056363772248104),(637,599232500292108834897782300722),(639,1630361895557480459),(640,75264524642111064458494120),(649,13724918087124272185396),(651,277330306866150144393750085666),(652,8855085735304879267855),(655,8966135550450710536373),(658,9187564043219535405148),(659,1117027414004408500),(660,623997044361407791257462669479),(661,1135043461982617780),(663,8892357580805304238225),(666,544757697290793402271456706700),(669,69823436044572409723961478),(672,59822521210098784730594229708680224808),(673,14497112150),(677,1540294300586934359),(682,16913219699),(684,13960339651),(685,576519580202450991),(687,6789226075725338370219),(696,8389017642),(697,3473536),(699,38689574294820702671994959),(700,68725987041360),(701,8389492828),(702,544997684231667760),(703,1855545175393804336),(704,8892393607397393727544),(705,62128917250127),(706,175929444237359),(707,4612194984015663063069),(708,14351864145614343323654),(709,1035945575932575878),(710,1089970077414260850),(711,14315123789751604543522),(712,14942272563556993163270),(713,15089733908562725388294),(714,15089887040847405711394),(715,3449143),(716,1089954680828477532),(717,2810167),(718,3547451),(719,1441222253194059793),(720,563016481593032760),(722,3350799),(723,15436816583),(725,74962330121229603585056975),(727,1540347076943732806),(728,3547417),(729,3186971),(730,76170222544830299038818384),(732,3514653),(733,175930250043445),(734,307042983687456028022492430370),(735,1135039612819210412),(736,14794739135668052885538),(738,8117414163180929843339),(739,13429788193594314154028),(740,3186983),(741,76473745650164369345388712),(742,76171514199765414411894955),(743,55497419007054343473973257905663180870),(744,132502896615590),(746,1121528813870096557),(747,21270183530899178409064793675351334946),(748,3547439),(749,856720401243530424248489656346),(750,1089998117846769830),(751,76473561164692741804105885),(752,8597218685024632193230),(753,871585955739585187585261838424),(754,136905573990457),(755,15201202598604197003289),(756,8523413693231168536710),(757,3547447),(758,614054529363309102598229131288),(759,3350841),(760,127005875372207),(761,1116993322163945592),(763,995415378779332754),(764,9335169526511208620205),(765,7140032177226632345236223594332257),(766,1035908187906162790),(769,3088705),(770,100949106403997718168084494),(772,3547457),(773,3187043),(774,2028471242300489109506482273075206),(775,3187015),(776,68725986951197),(777,491568),(778,14942313105852063088706),(779,15052993570294320398402),(780,3318091),(781,393245),(782,14564319433),(783,576517383058546767),(784,8389533713),(786,1134992875118633051),(787,1040455772025577647),(788,3481935),(789,3514703),(790,297137347494716231541116469282),(791,3383639),(792,3449175),(793,9335169526511208628397),(794,3514711),(796,576523977913352218),(797,14315123789751940145186),(798,3416411),(799,24294293571),(801,3514715),(802,79171280052271),(803,1080944184179867760),(805,2072803),(806,4464634536726706651192),(807,1134992874514653275),(808,1139547609419415733),(809,100615784054812),(813,194069708595282),(814,3449191),(815,8892357563211104788655),(816,1896079222515712050),(817,9150287705671201398812),(821,2974017),(822,3416427),(823,4612194984015663063088),(824,571997214079711165617330774162),(825,916148777569752264777151397938),(826,126451555524704),(827,5608458770086332391440),(828,6937208072123024176724667607556183),(831,80273610948714),(833,576487143736950822),(834,873794544776331398),(835,623997044361407791259610415304),(836,13208413754460270772294),(837,1121528812326477993),(838,1026919682631098536),(839,9150566928848098377817),(840,3416435),(841,131953073455164),(842,69521130482893446225453072),(844,70372502659089),(848,1884387),(850,428),(851,127008023109834),(852,119311441723599),(853,111230030769542853118722102),(854,15906513073),(856,70126220951324129169359015),(857,70372771053594),(860,70372099964954),(861,70375254491216),(862,563016481593065532),(863,3440768),(864,175930249510960),(866,68725987041368),(870,100949254004974105169363023),(871,100952906816085069752877070),(873,1080981568514555993),(875,5906292806),(887,684627416971264024),(888,8117414152734965366924),(891,11811536939),(893,12618469225971206258775),(897,15369216024),(904,127008761258150),(905,1695939),(908,1135039055814598703),(910,76169927396920721639481432),(921,1135026963334570077),(922,9150512881256066981969),(924,819735405792378934),(925,175930450837533),(927,927821796849270862),(928,75264524642109967430238414),(929,963869287847886934),(931,981864992377716826),(933,80273610948704),(935,981855093685608515),(937,12416573609),(939,2454431560583041301546289728946210),(941,76171514199764864320585902),(943,916151800548492188689950965810),(945,626472924403067043765989015740),(947,1135006073687965820),(949,125908511481958),(951,9298140911128548212783),(952,1116992772810154000),(953,104581381537576550012780570),(954,1441214006856900633),(955,1035927977571672118),(956,14020102025498287898653),(957,138553096110173),(958,127005405601927),(959,100066094661648),(961,9187577558973266985127),(962,911198831170329092483483123760),(966,1135026963334791195),(980,9187573055923462529205),(987,120410483581133),(999,1134987379708313724),(1000,136904701403248),(1011,7261672156419722481872720093634607),(1012,96723215973965199523151919),(1013,1666464917665529957),(1016,117657945587801),(1019,114856808282398596600119356),(1038,1035926881885814886),(1048,74962256181087484129321052),(1064,871585958027008468822969213008),(1065,13429788191944845393964),(1066,175930450812953),(1067,111225787599529900205940815),(1068,113648325319781065383968884),(1070,1026942225639678146),(1071,13893189833),(1072,14905419600110645796898),(1073,1117019159009239136),(1074,1117019161626460249),(1075,133051443986456),(1076,833263249520951440),(1077,12987084355170791555159),(1078,3449209),(1079,8276094666767776804783863443873858),(1080,130304208887976),(1081,3383599),(1082,1450109),(1083,1360145914492403726),(1085,576527280542253112),(1086,614090803521155593099473961007),(1087,70375254458448),(1089,594245071879327059109264850984),(1090,3481959),(1091,4722884455657577693222),(1092,940931153109909575861313175612),(1093,1121528812863414441),(1094,21475860536),(1095,132502896615563),(1096,972895730300936330),(1097,11142315362309238030383),(1098,175929444204591),(1099,131951865233469),(1100,1585329197751664657),(1101,6510313560),(1102,1360145914559586318),(1103,8486475169637500305608),(1104,15200662114420499546160),(1105,7637848342013284106256),(1106,8043712770668483002454),(1107,1396182408629731366),(1108,9187577558973267247304),(1109,9298280542513307295960),(1110,1135039612819472588),(1111,75264524628593670587252920),(1112,68725987016733),(1113,1135039061317763119),(1114,1117024661197946937),(1115,176475643199530),(1116,1121528814205984944),(1117,1044962122311065775),(1118,1121523864993988761),(1119,1414189110893363247),(1120,9187564043225576104141),(1121,563012083009781840),(1122,576527279736946744),(1123,3514721),(1124,4169401058206027284527),(1125,896302744545095595916033155121),(1126,32342123342444149682331662),(1127,4722803382067185467421),(1128,132502896590993),(1129,132502896615594),(1130,3416379),(1131,53330005327897),(1132,1117024662808625240),(1133,118761685573767),(1134,131951127035928),(1135,175930250043447),(1136,136349643120727),(1137,941366128016760879),(1138,3383607),(1139,576490992094724121),(1140,13355924648408021327919),(1141,170427993604121),(1142,70376327970833),(1143,6368958896100830242233567026692136),(1144,170432020275238),(1145,1117010367546597430),(1146,2892119),(1147,3416445),(1148,9298140877039728304144),(1149,70428415458710187276583046),(1150,136351656443961),(1151,14315123807345938333762),(1152,136353804386393),(1153,7896134288640320413774),(1154,436899747295887408),(1155,14429536280),(1156,69823399137573463825858662),(1157,321),(1158,11807033199945849847856),(1159,1040455773166624934),(1160,1035945575462789254),(1161,1044962120432017583),(1162,127005875364010),(1163,458800),(1164,16912711741),(1165,1360145914492231694),(1166,120408738070582),(1167,126454307012669),(1168,133051376877629),(1169,15503745190),(1170,63779392733266),(1171,416),(1172,481935743771099215),(1173,16711983288),(1174,517964540790104090),(1175,3481969),(1176,1035927981598785670),(1177,9187564043223428407462),(1178,131955691233424),(1179,69823804979453883109982342),(1180,517964540790104093),(1181,138549002207256),(1182,1441222253261217809),(1183,3449203),(1184,123314123386407213708361757),(1185,136346555850807),(1186,138554371571884),(1187,12322906976431257542670),(1188,1089954680358510679),(1189,1693423836756484184),(1190,1089972277175812262),(1191,113643749955256794804297784),(1192,11745411210),(1193,128104917229737),(1194,15637799081),(1195,13960339591),(1196,2089335797133173826439968242941962),(1197,13651113095329869389879),(1198,136349642858551),(1199,119860660609162),(1201,1135044011469701289),(1202,436896997980028953),(1203,1044952773643403353),(1204,752181411381821518),(1205,8855364996965891448886),(1206,119311374590104),(1207,100063880560694),(1208,1499222),(1209,14631510227),(1210,113260167282749),(1211,113254932537387),(1212,1666395090623021111),(1213,1044962121573064870),(1214,21475860528),(1215,3481963),(1216,13577366650333239574576),(1217,3154354193),(1218,11745444009),(1219,1414193508939915290),(1220,1121528813870317752),(1221,100059182391339),(1222,14020088512500852293692),(1223,1085482423054205080),(1224,14020088508102268911676),(1225,1089990971021205705),(1226,132502896558225),(1227,138554572120160),(1228,576519580202426394),(1229,981868287690743863),(1230,9298280542513911234761),(1231,1585329197751697487),(1232,175928370495544),(1233,9335174029561080512725),(1234,1044962122311000233),(1235,576523978249003034),(1236,59485062437019639940397353020015870024),(1237,131951059410991),(1238,170435509944375),(1239,132503433502889),(1240,70374851428381),(1241,72846340898429289400500397),(1242,1085481321462112365),(1243,702645112874147868),(1244,131953543487632),(1245,113650834045464184061886489),(1246,9298280541962477576307),(1247,1612345298024603689),(1248,136903694032953),(1249,8855419053355559501905),(1250,75264487681039784630943883),(1251,1121528813870227632),(1252,13577312604388663763017),(1253,136905573990569),(1254,1540284404713799705),(1255,70375254491224),(1256,576511335945879578),(1257,15089999657227509891106),(1258,563003285842837578),(1259,70376327938095),(1260,916185041101089603360561643547),(1261,11807033183451094679607),(1262,13356005721448725102666),(1263,1121528813870252208),(1264,9150670557827942441133),(1266,132505110650929),(1267,86319783739449),(1268,576527279267176528),(1269,432),(1270,4722803380417850900550),(1271,6509953053),(1272,131957301805227),(1275,1035925232752582790),(1276,3408000),(1277,74962293209725405503029423),(1278,9187573055923462799573),(1279,576514084523597841),(1280,2535548817784198423396314847182882),(1281,109417084915127452049342538),(1282,12282355847),(1283,128106460790951),(1284,123314123386405014953541657),(1285,138554572013615),(1286,13208386729564038815782),(1287,1044962122311327951),(1288,8486331036855090659496),(1289,1914089222441812010),(1290,13208332681419566997542),(1291,1121523315976364201),(1292,9298086833846011830353),(1293,648588721528438831),(1294,1121530463808970968),(1295,623986462939639828339304898607),(1296,15906463915),(1297,1080977168656080974),(1298,7895891077219287007257),(1299,1121530461929537689),(1300,94909975115774104653725743),(1301,73752592536779443454320793),(1302,1117005969499996217),(1303,11807033199947460640816),(1304,1040450275608510671),(1305,1121528814205984976),(1306,5050926654774266365506549070626955),(1308,576529479364255836),(1309,123616539322239865447612450),(1310,11677966449),(1311,38690238458675448379039804),(1313,11812593703),(1314,1859763),(1315,544997683829071928),(1316,9150404814659709632569),(1317,10470006845),(1318,9298194954321929101383),(1319,123616354661145993307029538),(1320,3394610777814605316125),(1321,8486466158589753491595),(1322,1134986279256989745),(1323,1666466560019808338),(1324,66526963794000),(1325,9298239957333793882159),(1326,1089998117779652774),(1327,614091105974070521880817033383),(1328,8486484176286797348998),(1329,1035945575932330155),(1330,1035911484024758359),(1331,170432020283447),(1332,827042477460455760500823244872),(1333,9335079443521531822237),(1336,9298276032309361516649),(1337,1121530463808970936),(1338,1135007167763120182),(1339,8892357580805304344770),(1340,226506979082287),(1341,8929206035155875692742),(1343,1085494518957547718),(1345,7158165463545855164462),(1346,15089945614031377539106),(1347,132506990485703),(1349,13960339531),(1350,106664910250122),(1351,1504253408134668358),(1352,539769061058762446553242501160),(1356,1026919682631073959),(1358,118207299010656),(1359,1135026959979126877),(1360,8560329705972183711912),(1361,136901546647641),(1362,911193692718559914615343013959),(1363,8855473083357954695207),(1364,136905574121529),(1365,1026919682966642856),(1366,9187505488733838868674),(1368,106664641511558),(1371,108203104088588605979025455),(1372,75264192600716640590872729),(1374,1139547610493149365),(1375,136347495292971),(1377,131948911910955),(1378,921139219441970303187357958226),(1379,623997044324460250020454170818),(1380,12618554848791562551384),(1381,981883686357368922),(1382,1085495617194115249),(1383,13355924648408021327914),(1386,74962256293718160435437736),(1387,66526963761232),(1389,9150404784419448447030),(1390,108203325485551235583762502),(1391,13872496542763753201720),(1392,563012083009732650),(1394,1040432681274720431),(1395,114363102224523),(1396,1121521114201645228),(1397,12282052632),(1399,8929151952371149709393),(1400,927840490828922958),(1401,75264524642109965081100456),(1402,1139547609419407541),(1403,8486484121854260568154),(1404,981897975645864011),(1406,8389533743),(1407,96768768704647),(1408,9298275989428407902297),(1409,13651108582381641228307),(1410,1085495067438088337),(1411,576514084724932637),(1414,9298275991627162722397),(1415,9298086840441269624910),(1416,16711983320),(1417,1441290426337656880),(1419,1950125162796302374),(1420,122408351372412926619615298),(1421,1441218407722090521),(1422,103371644061172647422779471),(1424,9298239962829606887517),(1425,123315045737123898500644930),(1426,2434178864865948503441732438204450),(1427,828762948831068275),(1428,22952984643),(1429,9150666051479267565734),(1430,411078048925814595148352666896638757109794),(1431,9298122867041077305433),(1432,11812552750),(1433,990912329109119178),(1434,120410483581067),(1437,1950121864328568870),(1439,8043708236831480209423),(1440,170435509936178),(1441,3383424),(1442,11812519982),(1443,8590393392),(1444,8590426168),(1445,1024056),(1446,18777373921608059924081185396179214370),(1447,1135024762164027481),(1448,921139219441970303187357696050),(1449,138546786983979),(1451,139098422198296),(1453,70372771160089),(1455,11879317560),(1456,70372502724658),(1457,1121515066753458342),(1463,4125806661722910743014263376384913609589063714),(1465,9150512881256066572303),(1466,12987084341976249262157),(1467,1080978821413699752),(1468,571997215260455925765106925736),(1469,1035947771532460059),(1470,8744747586222053105812),(1471,76171477306276163790168236),(1473,76170370064718250629636177),(1474,1116978479696125980),(1475,1089971727017304233),(1476,9150566911255912357917),(1477,5608467799828595679289),(1478,11142090152090762821673),(1479,9335174030110903435477),(1481,411078048925822023393198867443441444667426),(1482,188029843734615),(1484,576519579531337754),(1487,12765664862997775466522),(1490,7933036814229268684846),(1499,114363102232747),(1501,96768433111086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400306 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bfc095845b0881 0x129c25f81910942 0x1ea0f0c83f007e 0x121412f407b808e) (w 0xec0b6421f82ea 0xec4af42db864e 0xfa1e2c9110b16 0x268c53d43d5831e)) (q (w 0x10ac534829308b6 0x4aa217c3e505ba 0xac42a68753013e 0x27416d8191059e) (w 0x183c1ea842f0fc2 0xf243fa884b11fe 0x33c38589490796 0x1014426872d107e))) (q (q (w 0x1f141f284030802 0x15cc314803f104e 0x21fc35d8381076e 0xb3e21384cb008e) (w 0x274c1ac81e91691 0xb2459181e9950a 0x4d43e286bb10fe 0x2d0c34089811186)) (q (w 0x11c41f82cf109a 0x229a167c75d104e 0x33c39644278466 0x1c2c2a88807080a) (w 0x1aec43f884b0796 0x2f42c9442f808e 0x185c0a3807b0176 0x10ac160801f07aa)))) (q (q (q (w 0x15444038401128e 0xe0441387c50eba 0x15cc314842f00da 0x11c35d887f076e) (w 0x1ee41f82cf108a 0x23ba05dc4850b99 0x14242b0813302ca 0x1524124888d03c6)) (q (w 0x64409581fb044e 0x209c2c68157000e 0x2d0c35785ff007e 0xf560a389f911aa) (w 0x22443fa80cf1291 0x197408284630526 0x6441db80470d7e 0x5bc0a984e708e6))) (q (q (w 0x1cb44b183b707aa 0x211401f887f0c22 0x11c03d884d059e 0xf5601f818f106e) (w 0x5dc2df839b16f9 0x121445c8a1d0522 0x20a44ce83d5138e 0x21fc1fe83b70f8e)) (q (w 0x184439682cf108a 0x11c35d807b109a 0x2d0c2ff88de82ef 0x1fd438580930f3a) (w 0x5dc42583bd0796 0x11c43f807b109a 0x10a4049879c80f7 0xef43fa807b032a))))) (q (q (q (q (w 0x11c43f83cb0e16 0x11bc2c641779096 0x1534239814109b6 0x5060ca803f0ca2) (w 0x504167c97d1099 0x6540bb8b47041e 0x17fc43f83b700f6 0x1ee0238b430d02)) (q (w 0x11c5a185ff059d 0x128c54587e08283 0x5de2b9897f073a 0x148444c81691089) (w 0x10c2b786e515de 0x114066817302f2 0x20a407e81d900e2 0x137c0c740438f8e))) (q (q (w 0x135c0bb8845028e 0x154423984a7100e 0x16342918abd0ade 0x20fc1fe8b430d02) (w 0x223c4224045807e 0x34404a804101ca 0x253409087c7019e 0x2b94020c03f01fa)) (q (w 0xfc08c80450086 0x1ec1948b430c92 0x2d1c10781e50482 0x91449089cf07fa) (w 0x10e0a08047096e 0x1163ce88d710cd 0x11c25b89210086 0x2d1c25b89210906)))) (q (q (q (w 0x24c3fa4043808e 0x1ec2168599077a 0x1634091804080e3 0x212c57a8119129a) (w 0x794120803f00e2 0xedc0a08b47041e 0x12dc12289210086 0x12dc4908045008e)) (q (w 0xb1c28b4041808e 0x11627588448087 0x1c429e83e708e6 0xca402386bf10da) (w 0x1c6020819500f6 0x1c42f880cb0149 0x212c0208195007e 0x2a626980a880e3))) (q (q (w 0x254c082842703c1 0x211427484eb0322 0x584121860b0152 0x1afc2cb886d007e) (w 0x654194857312fe 0x1e7410b82670aae 0x11c0388b430bfe 0x1c6425804100f6)) (q (w 0xca414983150641 0xc943f040a985ae 0x118a065c3290662 0x128c05480e59486) (w 0x20fc41b818f028e 0xfc27489df094e 0x15cc4bf86bf0cba 0x65403d8329008e)))))) (q (q (q (q (q (w 0x586251883e8283 0x63c191814705ae 0x211419884d10fc2 0x15cc4bf803f0282) (w 0x65403d8329008e 0x11cc26980448283 0x1ec19480710282 0x582022c041032a)) (q (w 0x25fc054818f028e 0x13a425380470ae6 0xca40208195007e 0x20dc23980e500f6) (w 0x1afc32e89df09d6 0x65403d8329008e 0x292038c03f0082 0x6441a681210246))) (q (q (w 0x2d0c2ff803f032a 0x11442680711096 0x175a038c0470082 0x22343ce82110606) (w 0x41423188370246 0x134c06582930322 0x2134038884509a2 0x1d740208195008a)) (q (w 0x1afc32e803f104e 0x1ec0238b430bfe 0x11c2b9403f902e 0x10ac022c6290083) (w 0x1ee0238b5a80e3 0x2a602385311691 0x2b942f881d50cbd 0x396304888c8197)))) (q (q (q (w 0x1af20a0c553007d 0x142c1ac4161849e 0x5de14482a882d3 0x23fa0bcc2491111) (w 0xfa0ecc3ff0802 0x7342b841e18a9e 0xa7419989ec84cf 0xb3e47285ac8553)) (q (w 0x8e2181c503088d 0x1ac42354127824e 0xc86067872e862b 0xa82132c04704c9) (w 0x8440ae42a1808e 0xfea0aec133039a 0x1f7a1a6c2ed082e 0x111c550439b8a32))) (q (q (w 0x7560ea803e87ab 0xfa213c51d007d 0x13bc223442b8a0e 0x111e281803e885f) (w 0x9aa237c505007d 0x11c136426b808e 0x10de023843684db 0x14f2219c0470865)) (q (w 0x11c29b4483808e 0x12de02385388923 0xfa1b3c367007d 0x13bc1b9436986d2) (w 0xdde277837686e7 0x159226cc04709b1 0x11c26b44eb808e 0x13b6023856089af))))) (q (q (q (q (w 0x158a21ac0470869 0x13bc0ed4503808e 0x141628d803e83b7 0x149a26dc04709b5) (w 0x11c4a7450789de 0x145e02389ec8a2b 0x29ea28cc04716c1 0x27f401f451b89de)) (q (w 0x149e023887a8a3b 0x1afa23fc04708fd 0x11c35c4537808e 0x14f627789928a73) (w 0x2152033c04700cd 0x81c01f454f808e 0x154e023887e840f 0x1a1a2b0c04711cd))) (q (q (w 0x11c0b1456389de 0x159627788aa82c7 0x14a22b9c047110d 0x11c075452989de) (w 0x15d602386ba81d7 0x156a24ec0470939 0x11c583455b808e 0x3a602380e88b1b)) (q (w 0x1a0a017c047005d 0x11c3a74599808e 0x16a6023894a8b47 0x1aca2d6c0471279) (w 0x11c2cf45c3808e 0xa5602382948b3f 0x269a02fc04700bd 0x13bc2d545cd808e)))) (q (q (q (w 0x2627780088b57 0x17ea2e9c047119d 0x13bc3af45fb808e 0x190602388c48c1f) (w 0x462328c0470ef1 0x11c34c411989de 0xfce27783f28caf 0x12019c0470065)) (q (w 0x13bc08f4005808e 0x147e28f803e823f 0x274232fc047145d 0x13bc12b4665808e) (w 0x1a0e0238b7484af 0xae2343c4ef170d 0x11c39d42b989de 0x1386270803e8d2f))) (q (q (w 0x1fa231cc0470c71 0x11c30f4699808e 0x131e02384c68c3f 0x15da1cec0470739) (w 0x11c4354577808e 0x1a5602386948d63 0xfa359c04710a1 0xfdc01f46b98f52)) (q (w 0xdd6277837487ef 0x16d2339c4ef0ce5 0x11c26045b5808e 0x1aee023871c8983) (w 0x17721b7c04706dd 0x11c12645dd89de 0x11b6236803e849b 0x20c215bc047056d))))))) (q (q (q (q (q (q (w 0x11c4d846bf808e 0x1b9602388ec8d87 0x21ba385c0471731 0x11c486471d808e) (w 0x1cee0238b5e8e5b 0x287a128c04704a1 0x11c4cc474f808e 0x1d7e0238a1a8ebb)) (q (w 0x28e23b4c04713ad 0x11c157476d808e 0x1de60238a3e855f 0x13ee277804709f5) (w 0x3b23c0c4ef0fd5 0x13bc23340ed808e 0xb2e165803e88cf 0x175a3cec04713fd))) (q (q (w 0x13bc52e45d7808e 0x7a602381e88f53 0x27a201fc0cb007d 0x11c0bc40cb808e) (w 0x11e02382a882f3 0x60a154c4ef07a9 0xf564028803029a 0x245a156c8630559)) (q (w 0x91c0a244ef841e 0x1f1e2cb85368f8b 0x206a3f0cb891031 0x2be450147e99602) (w 0x1fd62ba881a8fd7 0x22c2403c0590d5d 0x1f1c1024817876e 0x93c24e823c904f)))) (q (q (q (w 0x4211ec0b9080e 0xe720d8c1b50362 0xf8c32a41b58952 0xf8e4828433032a) (w 0x63a24ec7c7039d 0x20a6353821d0076 0x80a39dc73b0321 0x1cee39d81050f8e)) (q (w 0xe12418c0c7122d 0xe1604f86ab0c36 0x1c2437f83310541 0x245c3408385042a) (w 0x85437c808d00b2 0xe1604684730e76 0x1aae08281cd104d 0x6541c2473b88d6))) (q (q (w 0x8140828191121e 0x1cec0e684850f8e 0xe1604f808d018e 0xe1439dc1cd0a31) (w 0x1f1e1ce878a870b 0x1ab418848378d4e 0x4ac1ce81910f16 0x1c25380f9106e)) (q (w 0x10143c843118f32 0x2e41888107125a 0x1ea2188c78f0e2a 0x10f450947a98246) (w 0x1f6c3ee88378082 0xe7457b84a0907f 0x51c253804112fe 0x92427984ec908b))))) (q (q (q (q (w 0x128421e883b0ae2 0x16402086af12fe 0x51c25388450aa2 0x13ce2538147107e) (w 0x200a15cc2b9113d 0xa341b94845802a 0x1544264894507f6 0x2114425c00f02de)) (q (w 0x18d40b781570052 0x85453348458d4a 0x27c04687990e0e 0x20cc4f585eb108a) (w 0x51c253883f09e6 0xe143cc44f385de 0x2b5241fc42f013e 0xec443884df16c6))) (q (q (w 0x22ec313811f0322 0x5bc0aa842f0246 0x55441f84f2908b 0x2c40fc483f82de) (w 0x76c338819d015e 0x115c41f87a90bd2 0x1c3df84f3085e 0x5542b3856d001e)) (q (w 0x17644f540af82de 0x55c05785548f53 0x99c3cc40af82de 0x55c421884b108a) (w 0x5bc0a380af0aa2 0x2ea057c4f305de 0x1e7a41fc3a10316 0x1abc276426784ce)))) (q (q (q (w 0x11aa426c24900b2 0x142c426406180c2 0x2c5c4f5426784ce 0x99c3d0884f039a) (w 0x18426f8191020a 0x13144258845107e 0xbbc0a384a70aaa 0x5bc0aa84f3085e)) (q (w 0x64426f846a84cf 0x211610b81ce85df 0x27ac404878f0bd6 0x204066484b873a) (w 0x1e2c516849c8103 0x51c253849d9096 0x4141338551015e 0x55421782ef0246))) (q (q (w 0x97a425c4f302de 0x12144ef8a1d155a 0x12f4177818b1096 0x4c279842f08ae) (w 0x99c2b3816f02aa 0x23c43e3878e9097 0x41409189eb0bd6 0x2bc2798147094e)) (q (w 0x99c2a8816f02aa 0xec42778548909b 0x64423885e9032a 0x1c279842f109a) (w 0x99c2b3816f02aa 0x414091849c909b 0x129c425884d1656 0x2bc279842f028e)))))) (q (q (q (q (q (w 0x99c2a8816f02aa 0x99e1ce8808815f 0x2be0b780af02ad 0x101c312839d0e35) (w 0x1adc3048236880f 0x171448c840709d6 0x21c40f984c903ea 0x55c0aa81e10ea6)) (q (w 0x129c0a380af02de 0x210c1ce87e4880f 0x7840a384a7080e 0x1dec2754407815e) (w 0x1c7c12780590d5e 0x7d42e284071016 0x129c3a9887103e6 0x5bc0ab84c902aa))) (q (q (w 0x7d6057814103c2 0x21c424a81d50abd 0x55422b89af007e 0x7560b781e1098a) (w 0x202c360819516fd 0x101c4d682ee880f 0x17ac4bf84a10876 0x1644f580410bfe)) (q (w 0x51c25388030f1e 0x7840b784c502aa 0x2bc0fa81d50282 0x101e3e3879885df) (w 0x4144f585eb0406 0x51c25384df0322 0x5bc0f084c502aa 0xbbc05781f503aa)))) (q (q (q (w 0xe7436087e483eb 0x16fc0ca839d9626 0x51c25385ff03ea 0x2bc0b781e1098a) (w 0x101a0fac05905de 0x7540a384a7042e 0xbbe05781f5041e 0x75417782170f1d)) (q (w 0x2bc0a081f5041e 0x1f8c133884083ab 0x5040a384a703aa 0x1a8423641d5815e) (w 0x242c1ce41f58d72 0x2ec5398195041e 0x5543458871084e 0x13140ea8945061e))) (q (q (w 0x51c05781e102de 0x2aa41ce40bb894e 0x644304819509be 0x129c05d812b13d6) (w 0x109c0ab8007028e 0x554345887103ea 0x13140ea8945061e 0x2bc0a0816f03c2)) (q (w 0x137c554826c8177 0x4ac0c88249032a 0x25fc250843b107e 0x202c4f580410c12) (w 0x109c0fa80bb1006 0xc3c0ea868b10e2 0x5544a284c5000e 0x2bc0a081e102ae))))) (q (q (q (q (w 0x2be0b78147094e 0x5bc4a28341176d 0x229c40440bb815e 0x17d403f8597066a) (w 0x7344b282390dfa 0x1c7c3fd878f048e 0x174c033843480ff 0x1d8440c872f080a)) (q (w 0x23d401a40679056 0x75620283bd0d62 0x1e4405c8247069d 0xd20eac1d511fa) (w 0x7341de88a70b36 0x19c0ea87150e42 0x2cec31b406786b6 0xedc10780350622))) (q (q (w 0x1fc033806d14e6 0x19c401481db0102 0xc4c0a386a70246 0x15ac2b6855103c2) (w 0xdb401b800f0ace 0xa4c194801308ae 0x6440828a21064e 0x55c0578ae70d5a)) (q (w 0x19e0b780bb02aa 0x1c9a03fc6c30e41 0x16340eac7290ae6 0xb3c055407f80fe) (w 0x1c1c10183cb04cf 0x9b642087991026 0x1c1443282670405 0x31c13685730f2e)))) (q (q (q (w 0x33408d807700fa 0x15cc45240778102 0x2c03b807f1006 0x414033858b073e) (w 0xca435682930322 0xdc573832706da 0x55451080070026 0x15b42b584bd02ae)) (q (w 0x115c05d81e10aa2 0x19e057816f028e 0x19c4f8830f176d 0x1b62033c16f015e) (w 0x7ac1b740779132 0x27ac2ce81c9117e 0x73410b851880fb 0x784404878f00ff))) (q (q (w 0xed401440818aa2 0x88424183b70746 0x13f428683531522 0x8340ee81c30332) (w 0x200c0f0843d164e 0x41427782930aa2 0x1a2450684db057e 0x10f423a84ad0956)) (q (w 0x1a1c56a88010f0a 0x2014401842f032a 0x1a440208885125e 0x202429b886d124e) (w 0x283205dc55103c2 0x17c440084751486 0x221440288030176 0x15440f088090082)))))))) (q (q (q (q (q (q (q (w 0x2c0c4ac40bb8102 0x1c2c400802d087a 0x90c07c81c3092e 0x52420f8b27041a) (w 0x1a443fe87ab085e 0x6141ea8105124e 0x53440280810342 0x176440180bb0036)) (q (w 0x2062a881e113d6 0x1a2415f850d1521 0x15f40848adf0956 0x1e141228243087a) (w 0x83c0a182651002 0xf540d081050102 0x200c21780bb0036 0x27ac2ec8609100a))) (q (q (w 0x21b40208885125e 0x15440f088090a6e 0x2ee23a8a0c8103 0x41409183d50035) (w 0x52639d81e08287 0xeac06888a5167d 0x162405a806b0e3e 0xb426b84ad0b1e)) (q (w 0x1ff43a287ab0302 0x10449786a50c6a 0x68444e41558526 0x1c2c45f81e502aa) (w 0x4bc2ce85d9021a 0x5564f585eb040a 0x6340a382610471 0x2fc31c416f832a)))) (q (q (q (w 0x424d8239048e 0x1a7c08b8b510006 0x163c2ca85b30b92 0x8440b784d7095a) (w 0x11c423981550036 0x814082812f08d6 0x10bc2ab845b0292 0x201440187fd0e8a)) (q (w 0x17ac0e680810a5a 0x10449789eb0b3a 0x15440f089270d22 0x124c4aa801a8003) (w 0x152423982d5156e 0x221404088030a8e 0x20040cc85090082 0x249c34881cd0002))) (q (q (w 0x802000c1e10aa2 0x27ac2f58001041e 0xd2a000c1e1039a 0x1bf4135854f150a) (w 0x14242a3820f0456 0x1ff43a285570332 0x200c0f0843d0a5a 0x232c0a240038aa2)) (q (w 0x45e020897f04d6 0xbec1be89410825 0x16543fd889b0aa6 0x6c08c8acb02b6) (w 0x1424082892507aa 0x15342a38b27076e 0xc0e48117041e 0x11cc23c8477157a))))) (q (q (q (q (w 0x1ff43a287ab0aae 0x43c78081100a 0x1642ff8803087a 0x249c34889eb0bb2) (w 0x172a001c55103c2 0x4b408a411781f2 0x56c2a7826b0ed2 0x8a41158acb0dfa)) (q (w 0x8408b8b27041e 0xc506845f020a 0x10f402085ff110a 0x1d140f0845b00b2) (w 0x20440288030ffa 0xe2a880010f1e 0x1da408ac1951689 0x15441078805122e))) (q (q (w 0x21cc53c801a82ab 0x83c0aa81430246 0x2004000878f100a 0x50a0aac5510006) (w 0x2004000878f0f52 0xa20b7c5510006 0x2d8c1db83b10dae 0x5bc2388b270526)) (q (w 0x1e3c001880102aa 0x10bc2a880810002 0x18d4352400183c2 0x20606887268007) (w 0x1c2a0aac33b1699 0x101425a416f839a 0x1e4438a83b71136 0x205c38a418d8f42)))) (q (q (q (w 0x1e6a0c6c791031a 0x10440b041998b06 0x776001854a82c3 0x1e7c0f5c0c70b41) (w 0x28ec48b4265876e 0x2a42988617048a 0x10da054c50d0a1e 0x5c412d42678c92)) (q (w 0x96e5a587a082e3 0x13b2136c0511199 0x8e2167c60111ee 0x83c2d64235846a) (w 0xc3e10b823685df 0xb5416882310add 0x141c25f85df04b2 0x73433042d181fa))) (q (q (w 0x1efc3dd843d0a6e 0x204216ac4cb0fa2 0x154c2ec88131126 0x6cc00d82a913d6) (w 0x1d8c4d98329032a 0x3dc0fd83b70a7e 0x15bc28482d50a42 0xae2154c4bf03c2)) (q (w 0x73427d42d58a7a 0xc4c0fd82d5020e 0x22e40d98af285ab 0x256c3f3431181ee) (w 0x6cc23981070036 0x139432e893f0572 0xb5429b81c509d2 0xaa403683130622)))))) (q (q (q (q (q (w 0x15bc2848521085e 0x96425f81e103f6 0x6fc3dd42a98aa2 0x6cc10787b50f7e) (w 0x714274854914d6 0x14b407f84cb0ad2 0x12fc0f081750b46 0x154415483fd00da)) (q (w 0xa4c28d8106837f 0x204c40880710d9a 0x1042ba86290ff6 0x1b420c83fd03c2) (w 0x7142b48a1c838b 0x15440fd81bf0652 0x15d43d841bf8552 0x7161fe832910ba))) (q (q (w 0x2b2215cc89b0f61 0x2ab429b889b0c62 0x106c0df83b70572 0x3fc0f082a907fa) (w 0xff415c41bf8aa2 0xedc16885070ade 0x6fc12c84bf01fa 0xd6c49489688553)) (q (w 0x1eb43df85431246 0x15440068013002e 0xb465438a7e8573 0x3fc1fe82b914d5) (w 0x12fc21782d10552 0x1464046895c8553 0xdba168c1cd0573 0x15bc284835b039a)))) (q (q (q (w 0xb5625f82590552 0xca43fd83bd0c99 0x154416a82170b02 0x964154856f0a12) (w 0xb4408342d5897e 0xb460df81fb05aa 0xae4083835b06dd 0x14241688809039a)) (q (w 0x15440fd82a90ade 0x9660df8259097e 0x1cb421488931071 0x6544f586090bb2) (w 0x9642fc86330036 0x6fe0f081bf03f6 0x1c7a0c2c19f0309 0x3bc2c48591016a))) (q (q (w 0x81406c812f0b1e 0x246c016804d1652 0x18c449f87710f02 0x79406985d90bd6) (w 0x1c2c2ad89eb0a6e 0x1cba026c1cd03f6 0x2d62ba80cb0fc2 0x6c0d984e90652)) (q (w 0x250c0468107009a 0x56c0fd814911fa 0x7840df8551097e 0x4be3e2871a809b) (w 0x5260fd81951061 0xa4c18d81811061 0x104314810508e2 0x7ec063842f039e))))) (q (q (q (q (w 0x96619489eb0bd6 0x13a412c898f025d 0x6fc25f81490c66 0x7ec02680c703c2) (w 0x5260a9818e809b 0x1ca405c82470b99 0x7840df85511006 0x91c567871e84b3)) (q (w 0x25fc5bd8239087a 0x27ac02086390b3a 0x7142b742a9839a 0x51c154806d0a7e) (w 0x154407f818f02d6 0x10bc0268311037e 0x13a412c81fb03c2 0x2ada0b5c4bf09ce))) (q (q (w 0x5bc29b8b7b0cba 0x139c239816b0036 0x13418881bf0aa2 0x7ec25f81e1085e) (w 0x43c2cc416b84b2 0x6c0b7814d16f6 0x15440b581950366 0x10bc0268311037e)) (q (w 0x9640fd84bf03c2 0x19a42a08b50809b 0x84c2e085950d36 0x23f402e416b8422) (w 0x181c4638434837f 0x1da0e2c81904d6 0x18d44638ac90a96 0x96604b8a9c80ef)))) (q (q (q (w 0x154a154c66708fd 0xae63c883b70652 0x6342a9833f0efd 0x12ba168c3b70f22) (w 0x22b424284810eee 0xae43c582d10f36 0x1e3c2ab85370cba 0xb461db87910d8a)) (q (w 0xccc36880d10319 0xb443c883b70aa6 0x10c41ab841285a3 0x1e1c3c98797074e) (w 0xcb43cd842f0e82 0x3041db83130662 0x41c17d8791031a 0xb563ca8789155a))) (q (q (w 0xf84107852314e5 0x65418a89a504d6 0x277c0ba8485085e 0x1e8402c85ff0572) (w 0x1bec192431185a2 0x41c15c83110002 0x1e843c48795155a 0x18c416882d50f16)) (q (w 0x1e4444d85530a6e 0xf940f74311876e 0xe1c492431b8f2a 0xb1c14c432d86ae) (w 0x1ddc19684130533 0x1e2c18887970636 0x2ab408382d105aa 0x1e543c487870f26))))))) (q (q (q (q (q (q (w 0xbec15c818d0182 0x1e441db85531136 0xb4629b865d0c62 0x12440ef824d0ead) (w 0x104c56d85a109f2 0x1e5c3bb832d0532 0x3043c387370f26 0x154c44d82fb031a)) (q (w 0x19744368791076e 0x249c47b8537127e 0x5a20efc7990f3e 0x1854333847f1402) (w 0x168424882c7026e 0x1cdc3c9840915b6 0xbec3c883b70f0e 0x152c08341698f3e))) (q (q (w 0xaa2126c78b0262 0x1e1c3c98b1915b6 0xdf41d342998f3e 0xaa412684128553) (w 0x18c417d8131020e 0x226c29b85530572 0x1e1c3c983b70aae 0x1e2c3c8818d0182)) (q (w 0x14dc4368298849b 0x132c12687a11136 0x9363c8845b076e 0x226c22d81690f31) (w 0x21b43c883b70aa6 0xf7a0b4c2d10a6e 0x154c19f86d101aa 0xedc3c8879b031a)))) (q (q (q (w 0x1e2c15c82d10262 0x41c01a84b48533 0x1e8412682bf0262 0xb440b482990c62) (w 0x1e2c29b85530572 0x41a01ac791076e 0x1e2406383d103ba 0x1e3c1db82d10f2a)) (q (w 0x149c16380a882d3 0x1cdc3c981690c82 0x1e7c20085530f0e 0xedc3c8889b05a2) (w 0xb1c20940a98f1e 0x99406385150c82 0x63406087870f26 0x154c17d853710da))) (q (q (w 0x1e7c1db87911136 0xf943ca878907a2 0x77a0b4c2d10152 0x3543688333006a) (w 0x6340b4810707be 0xedc2a980a907ca 0x1e2a01ac2d10f22 0x154c3ce83290d52)) (q (w 0x1e441db80d10da2 0x33c1ee40a9831a 0xa34143818d0152 0x115407a4035806a) (w 0x6643c840a98516 0x101449c40d58f16 0x5a637586ff0dfa 0x2dba0c6c93f0a6d))))) (q (q (q (q (w 0x174c3954199848a 0x2a622980a883bf 0x1b6a126c9030fa9 0x88c32b42658cee) (w 0x28740fb85008517 0x7de0db81b31312 0x8a41138ae916f1 0xd1435240a98152)) (q (w 0x1e3c4cd8202844f 0x1e84475870e8533 0x53c3a089bc8553 0xae64038990829f) (w 0x4a415fc1950c25 0x78c0ca8128858f 0xb4610781448253 0x3fc07d81290ecd))) (q (q (w 0xca42ba41298202 0x15bc1fe823105ab 0x115422c82c70482 0x4a6094880f08ae) (w 0xca118c217148d 0x114c45d80a18142 0xb1e094880f08aa 0x1dac416829315b9)) (q (w 0xedc3ec8b110a36 0x203c147889b133e 0x4a441285370cba 0xb5c0688254851f) (w 0xd6c49483ef0fb2 0x19241fe828f0e86 0x1c94493863d00b2 0x3ec3d9874d06f6)))) (q (q (q (w 0x4a441280ff0202 0x1c0a147c80f0892 0x1c9429b8631139a 0x20943d9874d06f6) (w 0x7841ad880f0892 0x2922188c1290002 0x8dc107892b058e 0x15bc12083110fda)) (q (w 0x116402c85ff051e 0x3fc08080fb08ae 0x2084000855103c2 0xd84332428f8252) (w 0x3bc17085890b22 0x10f408484c70b1e 0x11ac1fe801d103a 0x1764082856f113a))) (q (q (w 0x16641208243048a 0x6840a6861313d6 0x4410828f0036 0x112422c845303c2) (w 0x1ecc3a6845708aa 0x209407f810101f6 0x2724591401d8252 0x1d3422484a903d2)) (q (w 0x20940d5880f0f66 0x1db44be88210252 0x1d9c0948825101e 0x40407f80fb003a) (w 0x207402c85ff0d02 0xa3e08080ff01f6 0x1d9c0948a3d1049 0x3fc08080fb003a)))))) (q (q (q (q (q (w 0x83c2a38a48858f 0x11644f585eb03fe 0x41408080ff01f6 0x1e54229845508d6) (w 0xb1c45d8795039a 0x7fe147845508a6 0xae420181410ffd 0x9240948825101e)) (q (w 0x40407d801d0ece 0x7641081ff01fe 0x740bb834703d9 0x3fe08f8ad481f7) (w 0xa4c1a982270051 0x2d3c42741018766 0x1642ff86988253 0xb6c0c941778036))) (q (q (w 0x7453b895683db 0xa3e1b9814083ff 0x6440a4812314c5 0xa3c1b842c7831e) (w 0xa341a882ba851f 0x1a14163828f0512 0x27c04d807504f6 0x1b4c0ef88048623)) (q (w 0x242c134858511c6 0xd4c1b481e11232 0x9ec1a1809f0036 0x74188808b01a2) (w 0x42da8a0a83bf 0x6c0ef837707ca 0x1d404f83290622 0x99a0efc08b01a2)))) (q (q (q (w 0x24d414742678c5e 0x77e04f807503be 0xc4621b88f50749 0xd4c1928293044d) (w 0x8320efc1df12e2 0x344329431b841e 0x16b40558019018a 0x16c432484331342)) (q (w 0xe9431b862f0c12 0x87400d83530526 0x2ac418d8971077e 0x26c1858aeb04f6) (w 0x16b2055c32500ea 0x10dc00c86550c12 0xc6c05583290692 0x2bac558801b077e))) (q (q (w 0x1d413d821d0616 0x2ae0ef89710136 0xe2448080910e9d 0xc4c1948a77086e) (w 0x24600e805b04f6 0x294c480842d0a49 0xa241d286b3165e 0xddc1b8829303c2)) (q (w 0x231c0488b35064a 0xd4c2ff86070c5e 0xe41c786f0818b 0x2cd419183710bee) (w 0x22bc47083a68617 0x18bc00e820f06a6 0xd0404883890c92 0x9a4120830b14ee))))) (q (q (q (q (w 0x16c0cf80c504d6 0x10da02dc01d04f6 0xca41a482650cb6 0x34447c409186a6) (w 0x192421980c58ef6 0x287447083a50c5e 0x784144838d14a6 0x25cc1bb83710526)) (q (w 0xd4c0488b35064a 0x25c404f808b00ea 0x11b2048c0ab03be 0xbb4350800506ee) (w 0x2402185c3271226 0xa4c4888311143a 0xaec19484e30616 0xa3c1448389071a))) (q (q (w 0x26bc44782c70206 0x22c1a9805b0036 0x2ac0ef89710136 0x740488075013e) (w 0x25c41a9822680b7 0x1d7c00d40918526 0x28742a2820f11f6 0x18da055c01d115e)) (q (w 0x20641d3822301ca 0x78440d80ab11c2 0xec1c4838d06ee 0xc141a48a7705da) (w 0x1d2c0488325064e 0x25c40ef805b0dfe 0x9ec045809b013e 0x16e00e807506a6)))) (q (q (q (w 0xfe41b8828d05e1 0x16c03a839f033a 0x2ae48584c08123 0x131c0a282330a31) (w 0x204c37f82150cea 0xe1403740e58f22 0x3ec1b3842f01ca 0x96401d80ab102a)) (q (w 0x244083809d0766 0x9ec3c886ff042a 0x99a037c2d700b6 0x24044ab83a70652) (w 0x1d41a981070146 0x334331409180b6 0x10d4120868f080a 0x17fc3248237086e))) (q (q (w 0xd94178803900b2 0x29dc1a0838f0716 0xc9400e827b0652 0x15d2048c0910766) (w 0xe40f980cd0ef6 0x22bc4e582f1045e 0xe3c1c6838b06ca 0xc941948a770682)) (q (w 0xc4c1d783b300da 0x1bc048805b04f6 0xfe41784091803a 0x67401283050157) (w 0x16c03a80910146 0xc141c488ae8123 0x9ec051802503fe 0x28e00e805b00ea))))))))) (q (q (q (q (q (q (q (q (w 0x28d439c82150ddd 0x2741d783b30a92 0x24410780c70146 0x71a048c05b00ea) (w 0x1ce42fe801b021e 0x191c29d8907043a 0x27402d807504f6 0xdd40f040a3875e)) (q (w 0x275415480e580ea 0x80c14c820f018e 0x1dd438240fb86a6 0x3ee07d810f154e) (w 0x83c06380e50f41 0x1e3c3cd876913aa 0x14dc2cb835301f6 0x6a072c0590bfe))) (q (q (w 0x16c07280fb9262 0xd4441440e5813a 0xc0c507893705a6 0x16c03a80e50262) (w 0xbb4174803b013a 0x24403782d70146 0x1bc0ce80aa80df 0xb9c1b8409180b6)) (q (w 0x1bc04880a3851a 0x30c1fa406f80ea 0x67c321861307de 0x1fec36d87210d4a) (w 0x10b427080b48123 0x294a055c01d0ef6 0xe9c05585750652 0x6c04886a50c6a)))) (q (q (q (w 0xec08382d71262 0x2ac16a40b585e2 0x18d414983a7064a 0x24635282270122) (w 0x24d4271844708d1 0xa4c00d8325031e 0xd4c13d82270122 0x34c06780b1016a)) (q (w 0x22416b835304f6 0xa241bb805b020e 0x28c178803b06e2 0x16e03a806f011a) (w 0x6c06989830031 0x22402d82ed043a 0xbb4259806f00ea 0x1d4037808900b6))) (q (q (w 0x16c080832680b7 0x1be350842a80b7 0x4203ac01d0521 0x745634011803a) (w 0x28e00e8aac8123 0x105a055c01d10b9 0x741ed40b5803a 0x39600e8a768187)) (q (w 0x1a32080c01d14bd 0x741414103803a 0x71e00e852e831f 0x2aaa0efc01d03dd) (w 0x741a141ef803a 0x46e00e811a83e7 0x2a0ffc01d1531 0x741c8400b803a))))) (q (q (q (q (w 0x8be00e82aa844f 0x27ea12cc01d0a01 0x7401f4267803a 0xa0e00e834c807f) (w 0x7da0d8c01d0361 0xe1c592401d803a 0xd6415c81450c26 0xa261d6818883ef)) (q (w 0x9c400d814d098d 0x16c518428d84ea 0xa6604b88288523 0x9d413882ff098d) (w 0x10a451987c88553 0x18fc155c329094e 0x249c315866d062e 0x654138826f0d4a))) (q (q (w 0x5fc15542a98552 0x19b418e83170c7e 0x1a9449384c70c56 0x6c13a827104de) (w 0xa420bfc7a30552 0xaae46082a98146 0x33c10b86970e2d 0x2cc05889890f92)) (q (w 0x254410a89ac8167 0x17ac059819d0dea 0x7ec26686370c12 0x1582059c39f051a) (w 0x2344bd86f5020a 0xa64192819509c6 0x2cc3d382b1013a 0x25e2059c17f051a)))) (q (q (q (w 0x1ef20bfc27304ea 0x6340bf40b38166 0x636442804082ff 0x117c23988bd1651) (w 0x1f2437a85370cba 0x9d41378217042a 0x9ac10780b30f72 0x6544f586090c62)) (q (w 0x197422f847309ce 0x127c253826f0a6e 0x1ef413a804112fe 0x2ce13880b30f72) (w 0x25fc4ee81e10f99 0x9c40bf87bd0082 0x2ce05987c104ea 0x9cc13780030749))) (q (q (w 0x5fe1db81788007 0xc1df808b0de9 0x1e9a001c0b30f0e 0x2cc3c38003013e) (w 0x25c3e740038f5e 0x2e0c424409d813a 0x192421b86c51136 0x188440a40b380b2)) (q (w 0x1cc2137c6db1036 0x10a43d0427181a2 0x6840cd85bc84e7 0x237c423427582ca) (w 0x512146c8490f36 0x1642ff8585116a 0x15402985888533 0xb0424840538006)))))) (q (q (q (q (q (w 0x130a02ac47b08be 0x28543a842b981a6 0x1fba163c0d901be 0xccc13242d394ca) (w 0x1f8a173c5b50d76 0xefc21b42ff8196 0x176111805c8607 0x10b40ec82c100e1)) (q (w 0x34437141d98006 0x21e15880868617 0x1a2188c8970289 0x167413482370266) (w 0x1b4c21940698c12 0x1ea444e431b902a 0x15442b88848863b 0x2b0c04a879b039a))) (q (q (w 0x209a19ac1410036 0xcd40078951020a 0x1e6a19ac141039a 0x20f219ac335012a) (w 0x8542d64343887a 0xd1e10a8696868b 0x1b8c1a2811504d5 0x80c395810501a2)) (q (w 0x2143848215068e 0x27ac2f580590bfe 0x164a101c0950f36 0xc12943458006) (w 0xd1e001841284a7 0x185213fc00304fd 0xc30b434b8006 0xd3e0018588869b)))) (q (q (q (w 0x1d5a1a8c00312b1 0xc07543618006 0xd9e0018b1881d7 0x25021b6c0031645) (w 0xc2c843718006 0xdd6001837a86e7 0xf321bbc0031411 0xc17a437b8006)) (q (w 0x556001815485eb 0x1c7203cc00300f1 0xc07643898006 0xe001812681db) (w 0x2052093c1d10e15 0x22c19487090606 0x1fcc02c8649166a 0xe360cf81e28717))) (q (q (w 0x48c45d8acd0321 0xe3c1c6801a871f 0x16bc141439185da 0xe8401481290526) (w 0x4142ee84710e22 0x67c30d85990e62 0x53435286350722 0xe3c00d81410026)) (q (w 0x8ac4c4439185da 0xedc1de87f11082 0x61c30388c7086e 0x1a9c40983290052) (w 0x6c1c888430646 0xbb40a0842f071e 0x21841dd83668723 0xca413485750aa6))))) (q (q (q (q (w 0xc9c19188a30db6 0x1642ad85ff0392 0x1b2c36e86e10492 0x116c15183910dd2) (w 0x504217838f0036 0xe7c2c5438f85da 0x1bfa1c8c2ed000e 0xe444b8405d80ba)) (q (w 0x7021c7c38f0723 0xad41c541c18d0e 0x6c48c82ed0d4e 0x1c2c5438b871e) (w 0xe2c1c8438f85da 0x48c15f81908717 0xafe48c838b0722 0x217c1c5c05b0505))) (q (q (w 0x154415f82ed0026 0x3de07b812a857f 0x83c0e286bd0fe9 0xe5c1cc856503f2) (w 0x246412e83fd0156 0xd94081828307f6 0x217c07281b709c6 0x3c0ed83230652)) (q (w 0x24c40a985510282 0xbb435382bf0026 0x952081c195000e 0x716176832300ca) (w 0x1cb44508981109d 0x7cc2b1826f051a 0x7141fd83650512 0x27ac02c86090d02)))) (q (q (q (w 0x217c19380070206 0x1a9c0a083230652 0x4c1768551057e 0x15d40df4103832a) (w 0xd9414183fb07fa 0x14a4191832910be 0x182409580f90276 0x64450385bf13d6)) (q (w 0x24c40a98551064e 0x5040098103000e 0x6fe15f82ed0d4e 0x184c11b81ad0ee1) (w 0x213a0e2c9eb0c12 0x71412487a1108a 0x27ac2f58609051a 0x16fc29481bf03e6))) (q (q (w 0x4ac503813b01f2 0x54c0818191020a 0x1c0a085511262 0x1a9c19183270026) (w 0x1e8207cc2bf05da 0x40e3cd879907e2 0x24d412a828f07f5 0x3e41768323001e)) (q (w 0x64450385be837f 0x1841c58048838b 0xafc19381c509c6 0xc8c0a0842f0aa2) (w 0x1c42f80f90b16 0x223c00982ed0546 0x54c0b9803c8093 0xf44c2806280c3))))))) (q (q (q (q (q (q (w 0x2ac599403d80c2 0x2cac2468b7680c7 0x18401e818b08d6 0x3e4003858b0646) (w 0x1241768141085e 0x153406980c6807b 0x34448c8145041e 0x154419181f300c6)) (q (w 0x64419382bf140e 0x6fc00982ed007a 0x16c1fd403d8092 0x16c12a83fa8093) (w 0x26240bb406185da 0x35c04680b1071e 0x394031803d057e 0x217c05a89190646))) (q (q (w 0x4c17680610aa2 0x1e6446f884080c3 0x18402440639086 0xb54505404985da) (w 0xfec2a883fd0646 0xa8c00d82ed00b6 0x1c8201ec03d0092 0x1264cb881b0ca2)) (q (w 0x9c2030c19f0599 0x48c49940ab8d86 0x2d60c68a0c8163 0x11e3fc8b2f008d) (w 0x6940d48a4f05e9 0x186c16c81450aa6 0xccc3b2882f1086 0x1cc414e83171232)))) (q (q (q (w 0x1fe41998047019e 0x22c0234045808a 0x13fa022c0450f42 0x33c384404785be) (w 0x8e4018823a81f3 0x221449f816a8063 0x14dc48b843d048a 0x10a40f186130082)) (q (w 0x5ce3ac8823107a 0x10ac29581b50fa1 0x3f438981d70e7e 0x1f3c0ab867f0e8e) (w 0x39c0a381e10282 0x3f6071828504f6 0x38c13b86ab08e1 0x189c0ac417781ce))) (q (q (w 0x39c0bb878902b3 0x3f20bbc0e304ee 0x9dc073817702b2 0x3dc4a840e381c6) (w 0xb2431640e782ae 0x9ac18681e501ef 0x3f62ff864904d2 0x16fa0acc45d09f1)) (q (w 0x15d20bbc48504ae 0x18ac195831905ee 0x6f4244418b8d4a 0x13640b380fc831b) (w 0xd9c077416789b6 0x6f618e8812836b 0x7ba0dfc9510035 0x6460c88193027e))))) (q (q (q (q (w 0x213a0ebc8d10035 0x16541a6404b8096 0x7be0dc801a83b7 0x7e600388db12a1) (w 0x8e2a980230c81 0x6a11dc1331719 0x34426141b38366 0x976124807a84af)) (q (w 0x9a2137c2451725 0x15740a24271848a 0x9ee111889b0a4e 0x145c31783290bcd) (w 0xca40ca89de8507 0x77458e87d2850b 0xa3e469801a8513 0x191a0aec26102b9))) (q (q (w 0x160c41a42a3866a 0xcec2a942bf8fb6 0x78c0ae888c8593 0x249c46a80590bfe) (w 0x12216acafd059b 0x9240fb40498ef6 0xb7e40d881303ef 0xc5e3a4880d102a)) (q (w 0x15da18cc78d0ee5 0x211c41c88410662 0x1e6a18ec7e31012 0x1e2c38a87990b0e) (w 0x1e640fb879a866b 0x1a21b2c7930e6e 0x5344f5838b832e 0x1a5a1c7c24903c6)))) (q (q (q (w 0x24640a243918446 0xe5e01f81e1041e 0x12421ccc2db1229 0x654239897d0c06) (w 0xe7628584e909ca 0x21b44be89e50921 0x13b435b86b50c12 0x142c124839d094e)) (q (w 0xe661588398873b 0xe8e4f5838b03c5 0xe960d6833f1141 0xedc1de82910051) (w 0xcc407e84da875b 0x21e043829081fb 0xebe226844f09ad 0xec63c888f307cd))) (q (q (w 0xcae195840d0869 0x86c2ca83770711 0x78c139421b8656 0x3f634080fc84e7) (w 0x3f207fc0ff0035 0x6a07ec5ff04e2 0xec4a842718c4e 0x2a9454743b3922a)) (q (w 0x113c1b143018602 0x52c11c4363889a 0x65c0a68068876b 0x3640c18758879b) (w 0x99e133801a87a3 0xe2e0f182490715 0x27ac41188491586 0x22d410b804a87ab)))))) (q (q (q (q (q (w 0x6060c0846487b7 0xf76202824714a1 0xca415980cb0051 0x63c1788323064e) (w 0x94a0c7c0070346 0x160c4cf84250786 0x6a0d1c3630662 0x85c10041ed83da)) (q (w 0x14dc2cb8797039a 0xf1c25c82a48403 0x154c0658a5906f2 0x7ce189832903e6) (w 0x1282129c0450dd1 0x1fa2152c14b0962 0x1c3a049c1290126 0x24c2418223011e))) (q (q (w 0x23e538884f014a 0x2124047807f0f41 0x1fe02c86a3109e 0x131a047c9c906d9) (w 0x2d4411984a10b8e 0x9142ca867d0d3e 0x24e29b893f0486 0x4a60a581650941)) (q (w 0x24c09a812d0169 0x4b621e8145122e 0x8da09ac2c10699 0x6a0a5c4a7059e) (w 0x83c11b41658326 0xace502801a8327 0xb3e228844f09d9 0x277c4c4801d10d1)))) (q (q (q (w 0x121412f821f0e82 0x6e455e8af2843f 0x5d44ef818d04b2 0xf3c5c7418d890a) (w 0x12140c681c704be 0x148403a418d865e 0x71e21788ba8373 0x97e10981ab04d5)) (q (w 0xd64446847306d5 0x13a2178c2491186 0x63410f435980ce 0xdae1fe83fa831b) (w 0x5da0c6c42f0319 0x25f44468195041e 0x2d623980b482ef 0x151208cc2290231))) (q (q (w 0x12fc1f042298bc2 0x7425d822d1172 0x121401a81bb1312 0x14240a588b8845b) (w 0x287400e8249041e 0x7601a87a11312 0x10f4096812902d5 0x207c16688428297)) (q (w 0xde62b8883a859b 0x16434081670c25 0x22a41a98a5682cf 0x52c0b943c3913e) (w 0x1d5457087648297 0x23a06fc0db01be 0xf3c484408f83d2 0xf3e389845b0522))))) (q (q (q (q (w 0xaaa1efc505144d 0xbdc30642ab865e 0x262c57087a085ef 0xf863bb87990f36) (w 0xdda1b5c35306d5 0xf1c16443e78b2a 0x724125855a8593 0x1424253856e8497)) (q (w 0xfa41f5836f0946 0xdbe493866d07fa 0x72403e83ed047d 0x49a03ec9eb0b3a) (w 0x1f4077835106e6 0x20dc25284ad05c2 0x19b439b87930eee 0x1e5c0888109124e))) (q (q (w 0x1afc15c85748213 0xa741b185ce824f 0xeec1dc8331133e 0xffc16489a8847f) (w 0x1f8c21e84750802 0x1f6c3eb87d30fbe 0x1caa164c5370cba 0x267c4e18849047a)) (q (w 0x231c32187330aea 0x1abc4f5859d0d4a 0xa4443242e180b2 0x10443284351876e) (w 0x22c4551850287d3 0x1643578411049e 0xd461a88900849f 0x142c0e78159096d)))) (q (q (q (w 0x48400d4159839a 0x6de0db801a8243 0x6a091c1230035 0xaec00d415382a6) (w 0xfae4e2801a8577 0x6a1f6c17b1571 0x278400d43ef8d0a 0xfd62fc801a87e3)) (q (w 0x6a1fcc5d10035 0x40400d4407951a 0x104e48a801a8203 0x284220bc8fb0035) (w 0x5ec579441982f6 0x260bd80088837 0x27da215c9af0035 0x5ec3ad442d82f6))) (q (q (w 0x47608e801a8863 0x6a21ac88f0035 0x46c00d44378efa 0x111e572801a8237) (w 0x1a4a056c17b0159 0x5ec09c444982f6 0x9e013801a8273 0x6a227c4670035)) (q (w 0x5ec18a4453932a 0xfe01f801a82f7 0x6a18ac3e30035 0xe1400d4125824a) (w 0x6c60d8801a870b 0x6a0a4c1490035 0x70400d421d843a 0x7160e2801a8383)))))))) (q (q (q (q (q (q (w 0x6a058c0b10035 0x39c00d41918322 0x7e60fc801a81cf 0x6a0e3c1c70035) (w 0x46400d4397872e 0xece1d9801a8233 0x6a1ccc3990035 0x7400d422d845a)) (q (w 0x7624780748037 0x6e624581b90a91 0xedc1df8291020d 0x245c082811487c7) (w 0x4564f585eb039e 0x115608a80cf12b9 0xc8222bc0cf1619 0x112c27c44599162))) (q (q (w 0x43c413444b88a2 0x97446e844888a3 0x2fa22ec8490492 0x1b1205fc7fb049e) (w 0x1abc2ff840302fe 0x742a6417f80b2 0x1c3a00ec0c307be 0x42c2ca43df81a6)) (q (w 0x1ec2a781cf048a 0x1642ff80ed042a 0x24fc22589eb0bd6 0x1c3a03dc1cd0a6e) (w 0x1532076c1e311ae 0x135a085c0c30372 0x9e435341b98342 0x8440cc42798552)))) (q (q (q (w 0x6663b482b504be 0x92439580d10891 0x119e20185248893 0x5de02c85ff02ed) (w 0x188c1a682c105c9 0x11a606986e885cb 0xfaa0dac9c90369 0x2e945a280c700ca)) (q (w 0xf140738105011a 0x169c0128a67040a 0x7ec2a8802705b6 0xfae0e689eb0bd6) (w 0x21043ee81a31065 0x1a043248813107a 0x80441c41a380b2 0xdec14b80708403))) (q (q (w 0x1cec29982151012 0x1924164830d0662 0x13f41bf844b00b2 0x73429b893f09f2) (w 0x10f4493866d0972 0xc72164c1fb0402 0x220a118c2c90462 0x11f428784250252)) (q (w 0x8c442381730fbe 0x16432481270972 0xdfc493866d0cba 0x80421e84f909fa) (w 0x73429b893f03f6 0x49c47e873a824f 0x1ca2093c1fb0346 0xdd438381a3819e))))) (q (q (q (q (w 0x1f74419880300f6 0x112c4098755107a 0x8c629b893f039a 0xedc38d82570aa5) (w 0x1cf43e9822906ea 0x14dc49f844b0ce6 0xeec1a5869c8593 0x8a4108810716a2)) (q (w 0x267c1db84b90e76 0xdfc28482c9061a 0x10f427e84f906a6 0x19b402c864903f6) (w 0x24fc0e6844b124e 0x4d2164c52d0a6e 0x2a14341807107fe 0x20041088331133e))) (q (q (w 0x1cec15f87db01fa 0x16432482c90ea2 0x14dc49f81cd0896 0x20d209ac2310a5a) (w 0x19b432e87590296 0x24fc0e6844b124e 0x1114114414b8a6e 0x41c1a985090e76)) (q (w 0x19d416184fd09f2 0x52c09a88110ff6 0x1544093852d0462 0x24fc0fd855707d6) (w 0x6fa093c1cd0a6e 0xdaa09ac03d1682 0x12a0a5c4fd05ae 0xf6c03f820102b2)))) (q (q (q (w 0x16435181fb0c1e 0x14dc49f89eb0bd6 0x179439d407f839a 0x164324830d076e) (w 0x24fc21e84f90a12 0x6d20acc1cd0a6e 0xa94254876d0a22 0x10f427c81590fca)) (q (w 0x112c493866d0d02 0x97c29b893f039a 0x3da0acc0590bfe 0x3f41088857034e) (w 0x1cec15f87db1076 0x16434080df02b2 0x13a07bc52d059a 0x6bc1a78389058a))) (q (q (w 0x16541bf806b1106 0x173410882130b1e 0xcac27e84f9008e 0x10f4124888d0252) (w 0x20d442481730fbe 0x17fc03f80f70eb2 0x1a9431580590c92 0x24fc22589270cda)) (q (w 0x17ac09a82cd0a6e 0x11e09381cd13d6 0x19d4501814b0af5 0x24fc02389971036) (w 0x734493866d0a6e 0x26e40414047824e 0x2d1449a8255019a 0x25c5d2803b006e)))))) (q (q (q (q (q (w 0x8141e280e7020a 0x246406780d1004a 0x51c16d82390482 0x16742f581fb004e) (w 0x11c09381cd13d6 0xb8403d893a804b 0xb3441d87e51016 0x13c4062876c80d7)) (q (w 0x16434080df00d6 0x49c0238025059a 0xb8412b857880d7 0x1ac42487df100a) (w 0x49c0238025059a 0x11c01282cd0fd6 0x96493866d024e 0x4d2023c3431069))) (q (q (w 0x1ae0e689eb0bd6 0x17fc18782350b99 0x7344f5859d00b2 0x734228883280f7) (w 0x73a062c02500ff 0x156c087889304c2 0xdcc00040f7839a 0x97c0c180ef021a)) (q (w 0x91407b8835024f 0x5bc2ad83d10486 0x73422580c5029a 0x17ac2ec80590bfe) (w 0x9429b893f13d6 0x53407b83788253 0x4a406280f7839a 0x27ac2ec85eb004a)))) (q (q (q (w 0x25741238320804b 0x31639d821700f6 0x772094c42f0709 0x256c2848549076e) (w 0x7ec0008129020e 0x1cec1078537127e 0x67209ac025018a 0x1ac2aa414b819e)) (q (w 0x2a141b8873080d7 0x267c07e80cf0776 0x206c3f2870f061a 0x65437b41598c92) (w 0x5640b9c1e30ae2 0x112c02c80df00d6 0x85c29b893f039a 0x1ae39d82150422))) (q (q (w 0x41c03581731091 0x9422d81fb0252 0xf42035c1cd026a 0x33c18340db81b6) (w 0x17fc0d088950cbe 0x7ec14c824700b2 0x10a406889aa8253 0x91c094872b108e)) (q (w 0x20f2094c1fb0532 0x112c02c85ff0332 0x36c29b893f039a 0x49a09ac9eb0bb2) (w 0x24fc22580590bfe 0x27ac2ec80db0a6e 0x914121816f029a 0x3e2093c1cd0ab6))))) (q (q (q (w 0x20141b7889b07c6 0x18418540f98aa2 0x205439580f90fbe 0x156c1208247024e) (w 0x14b409a814d02de 0x176422d81fb0252 0x942ab81cd13d6 0xb54421402580d6)) (q (w 0x24fc0e6844b107a 0x33c07640f98a6e 0x1c642ce835f1416 0x3e40e6814d0ae2) (w 0x9603589eb004a 0xe0c289406b83c2 0xac4182827881f3 0xbec1c38360824f))) (q (w 0x1b6c03986c68253 0x2d12039c0cf01a2 0x10a42f58195135a 0x7ec45a884713d6) (w 0x26b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980508762),(1,6368924221690398223423438432845830),(2,1117019163707097185),(4,69520023853918001791131695),(5,76473745654659724246352066),(8,98967590600843),(10,12618090917005437362255),(12,657604719695413264),(13,623997044324473744320486621230),(14,75264524520495183090098290),(17,8892123343589384847416),(18,16107069495),(19,8486484172436829192238),(20,1753174),(23,517972787932512298),(24,172627352502283),(25,9150666050926625734753),(26,119309226369078),(30,14698537099),(31,8892371076209278074926),(32,424),(33,277330306866190676790396420130),(34,76170222400688170847559697),(35,1080990362124550243),(36,14020660535081382936672),(37,1135043453593198647),(38,139104395567159),(39,12322888955985366491143),(41,14351922699557398528015),(42,113652235457531251960594505),(44,413),(45,1728719),(46,1441237652867063904),(47,871585959134056323021737304151),(48,1360130521329647633),(49,1441290435868147818),(51,1941675),(52,130870426281325365649834026),(53,16980508727),(54,1139547611097399374),(55,1099004767009914994),(56,481935193277063238),(57,707131669534408720),(58,116561924391106),(59,1062218448059880318277002133591),(60,386577386038335467288713041540026365878298),(61,136347159855159),(62,34760565327021163950759978),(63,1035891143327801391),(64,126453568815132),(67,9150666051479267893455),(71,4103507276490631332923736871355245996810764322),(72,76171514199754417685233858),(73,492749472769627473792103531762765305020450),(78,138552894636156),(80,9150666050928773619809),(81,1121515618656944322),(82,1035928528602734689),(83,100065826226204),(84,75264155630656302309892268),(85,1134986829012623402),(86,91279212552157270794166310),(87,15906488491),(88,9187564043223428407342),(89,76171182054740908705538136),(90,1049401942277414950),(93,108203325485551235583762470),(95,5720256068262581312745873019650058),(97,1121515617918664857),(98,16643940407),(99,136351656902713),(100,1116992769656299574),(101,66526963753040),(106,1080977172481114166),(109,166042362306595),(111,16912359459),(112,873790146729820294),(113,1040425531965784198),(114,1085484072456282306),(115,8486322023056081469486),(116,111234457600773039487164461),(117,2312459644814519761401973328699426),(118,1134990675491086384),(119,14905419600110310195234),(120,9150458859502760444038),(121,927825094242844729),(122,8560329705974331457736),(123,767614107554511579233156259887),(124,13724918087124272226356),(125,1035927981262946350),(126,1020098864315165366544085942306),(127,74962256293718160434946094),(128,74962293209700666021568558),(129,9298239977125405392950),(131,14362787926),(132,38218996562124561088056276913681154087),(133,76473745609617679786115225),(138,63225677144110),(139,9335174029561080242357),(140,1121496923871535150),(141,824257699667869742),(142,1121523315976249390),(143,1040455771018829939),(144,100616522227758),(145,127005875298350),(146,1040455772629164078),(147,136904701567183),(148,2454461271749148113324442860748834),(149,1035927981128999046),(150,60150082125198666234387639804036055074),(151,113260167282744),(152,127008023118031),(154,1117024656499859502),(156,75264524664630714949877807),(160,1794162),(161,91282754858511256247394394),(162,491576),(164,96768634216494),(165,117659959271563),(167,623997044324473768516387455091),(168,262473513392659557448776220682),(169,95119232557102),(170,279804675603033005058632851490),(171,11544125578),(174,777461105199692868154357588014),(175,110024055992072573058146347),(176,563016481593106461),(177,21475229725),(178,11409866798),(179,297139765346468063436345835554),(180,8043483061249836245016),(181,33801217365467661710479232388333880489371964375074),(182,119860660584586),(184,138551150149809),(185,8389017646),(186,1121528813870252205),(187,9298280541963483586675),(188,14020966784803711983708),(189,8560329705972183736367),(190,175930250043417),(191,136897587060827),(192,13208332681418425901071),(193,1360149213027319846),(194,1360112928807854094),(195,175930249437201),(196,1035947225669755014),(197,53331616178190),(198,76473745654668520809152627),(199,5132063720829625281828845991698529),(200,101716906524718),(201,21476352060),(209,10268524572),(216,810745249437671470),(217,132503030833198),(219,132503030800430),(220,1657386792527921199),(221,9335174030110903435433),(222,52779779743758),(223,11141201966),(224,72542301482440429887447086),(226,76171218862681559227793454),(227,1044962119424827438),(231,1396179110161997862),(233,1630362445917470767),(234,8486204898674880069660),(235,132502560841774),(236,960673812940915499691307376719),(237,247613398103517349159771635746),(238,63228026224727),(239,75264118755188602257924300),(240,2072690),(241,1024048),(243,563003285842821168),(244,1012672735236750122826550542370),(245,74960116115565710066737240),(246,981898531509157934),(247,132503030603822),(249,4036719391390498230610412370826687714752520198),(250,9187564036076602826866),(251,37783359595007339110629410),(252,118761685311534),(255,98967590600871),(257,16107331696),(259,132505044328562),(268,76473745672688416541237442),(269,58488567363354082089614506812867100697),(270,932325396476641326),(271,75264524642109967228846224),(275,8892375600152152965314),(278,626472924403044504870284869678),(279,8523382166934332653713),(283,21475328056),(285,1360118426701742121),(286,114860719424487788259270685),(287,500954136914040568625366293156229422964815),(293,563013182520991791),(294,963883580156223566),(295,1121497470674411549),(296,3154452505),(297,76170222490771708669861967),(298,1080985420496978064),(300,9187564043223227007144),(301,138550679371830),(302,8389058585),(303,175929444196393),(305,626472924402985975673557475504),(306,684626314170916880),(307,9150670557824788332590),(308,21475328048),(309,21475295280),(310,32342123342444149682331665),(311,411078048925831927820281320187855823519778),(312,1040455772025577518),(313,138550679904304),(314,37480722140563735369343010),(317,563016480385073177),(319,1805998431794724936),(321,849299709194951613374492360729),(322,1121528813869211697),(324,103371644061222677013790807),(325,66523607801873),(326,11807051250635759861872),(327,132502762373166),(328,127008090284239),(330,53332153065545),(336,62129386946608),(337,1080984316354281584),(338,1630371791766306861),(339,14352026303791855362054),(340,9187518998432672481474),(341,1121528813870309583),(342,111230326025496487155851281),(343,544997683829014575),(345,12282028078),(346,7583793199),(347,8043708243432174264408),(348,131955221012561),(349,64685206127272410330783790),(355,1612415116274950179),(357,9187564043225575850098),(358,1134970335129952302),(359,208915598712892),(360,1515580),(361,1035945572240769113),(365,119860660584619),(367,76166754367771814937755682),(368,623994323392716779729332215887),(369,12175256457150223441930),(370,67797402372311843970821542283622080588),(371,5111697120722470868523078734504015),(373,6442836011),(375,175934275969041),(376,96723253020565287906140240),(378,15052993577442018517068),(379,2028471242300452216018334853971974),(383,9150512855415328997454),(384,7464753747913861870062463093432397),(385,1585320400987488281),(386,13893214406),(390,1585329197751664719),(391,175929981108279),(392,131951865233464),(394,3579082729847909629978),(395,1135039055546695776),(396,104581381537576552160526428),(397,12987588809460038893660),(399,11585690253569443618842),(406,517967839459205205),(407,136905372786883),(410,72543150055177021295435830),(418,1841990940500246534),(419,307039356319764441765379637276),(421,1824012830304206920),(422,1837523629186318408),(424,1117006517242740825),(426,109412029908202684592807978),(428,132505111232683),(430,1135039612819472587),(432,299613227610234533879222730786),(433,1657386792058101839),(434,8855256879240296939574),(435,14942425704640249831496),(436,120410819158130),(438,15053106169082507141192),(441,1824007879146037254),(442,4169414573953516847133),(443,15052993577442018426905),(445,297135835857889432578000748568),(453,130870832172767372275736618),(454,8388993041),(455,4612199487615491555375),(456,175929980854297),(457,75264524642103368145567896),(458,1085497266461343889),(459,8892371075657710321710),(460,8523377664983972634670),(461,8855364976076176875535),(462,8892267460978094792792),(464,1121528813870399654),(465,37783138170998919197483050),(466,1855549574514221073),(467,188022394642514),(468,227055057428550),(469,188022327492678),(470,1040445321497026649),(471,202317723639856),(472,74961296842292216738545718),(473,1040443126635085870),(474,1414189110893363245),(480,117657945710681),(481,61481845719324408449308839558192717922),(486,1072090532355051959719674912815),(487,1121523315238363336),(489,1121514518809747640),(490,9298239939739862351919),(493,9298276037810811510839),(494,436899196600401949),(495,138548196900888),(496,76171182108804996162568239),(497,8523328107238746955801),(499,2028481147634192031904131111469081),(500,1711436585126076445),(502,75264192600716640590700591),(503,873778601320824878),(504,9150670557827942424622),(505,103371644007129452095668311),(506,9335169526511208603694),(507,623997044324473744324581007474),(508,132502762340398),(515,106664909946926),(521,127005875322926),(523,70428415458710186940743726),(524,8486331036855090610223),(525,75264524642109965081051183),(527,130873009199294453656182826),(528,563013731606028348),(529,56826586155609843855182518111602556934),(530,1585333595798102089),(531,136905640812658),(533,132503433453614),(534,1035925232282550319),(535,1859699),(536,76171514199764864320585775),(537,193520556802136),(538,132502762119214),(539,127005405274158),(540,873799495061913738),(543,194620672491619),(544,194621209362531),(545,108211921663782136115421222),(547,1040432681274720302),(548,1080932637562232860),(549,203417369485362),(551,69823804974949733793423406),(552,56628540227631),(553,132502292406318),(554,1116979026968633390),(555,9298275989977895280733),(556,9150274180030455881816),(558,1135039055009341487),(563,9187564043219535405147),(564,138548733771792),(566,9187496482082192269426),(567,15235178610),(577,1693419987324829752),(579,1135039612752437449),(587,9150666051479267508390),(588,4169432588351825379375),(602,139100435464246),(604,1630361895557636173),(605,9187523502580377649304),(609,131955220938833),(611,58830449360938),(618,119859049087000),(622,1044962122311065646),(634,37783101318056363772248104),(637,8486484122404553154610),(641,1711436585662906428),(642,136905641074802),(654,9187564043225643262066),(655,8338887703498350567538),(666,544757697290793402271456706700),(667,420),(668,3355787290),(679,21475270681),(681,6510280784),(682,16913219699),(684,13960339651),(685,58827899027503),(696,8389017642),(697,517972787932479526),(698,6510313552),(699,3948067152569081397327),(700,68725987041360),(703,1855545175393804336),(705,62128917250127),(706,175929444237359),(709,1035945575932575878),(710,53332421509149),(711,14315123789751604543522),(714,15089887040847405711394),(716,26391433527334),(718,3547451),(719,175925551767569),(722,3350799),(723,15436816583),(724,206716307021912),(725,74962256293718162583183475),(726,175925618925585),(729,3186971),(730,9298122869241979609168),(732,3514653),(733,175930250043445),(734,307042983687456028022492430370),(736,14794739135668052885538),(737,4026875930),(745,436899197540253725),(746,1121528813870096557),(747,2535598340524442603880710865821730),(748,3547439),(749,856720401243530424248489656346),(753,871585955739585187585261838424),(755,15201202598604197003289),(756,8523413693231168536710),(757,3547447),(758,614054529363309102598229131288),(759,3350841),(761,1116993322163945592),(765,871585959134110393705593700449),(766,1035908187906162790),(770,100949106403997718168084494),(772,3547457),(773,3187043),(776,68725986951197),(777,491568),(780,3318091),(782,14564319433),(783,56630755123279),(788,3481935),(789,3514703),(794,3514711),(797,14315123789751940145186),(800,66527433523256),(801,3514715),(802,79171280052271),(803,1080944184179867760),(805,2072803),(807,1134992874514653275),(811,3758481425),(814,3449191),(821,2974017),(822,3416427),(823,4612194984015663063088),(826,126451555524704),(828,6937208072123024176724667607556183),(831,80273610948714),(839,9150566928848098377817),(842,8486466123397394456592),(843,21475295261),(844,11807033199946923212847),(848,1884387),(850,428),(857,106394770266968805148909648),(865,6107250717),(866,68725987041368),(871,100952906816085069752877070),(873,1080981568514555993),(882,7583793169),(887,684627416971264024),(904,127008761258150),(905,1695939),(922,9150512881256066981969),(924,819735405792378934),(925,7717978167),(927,927821796849270862),(933,80273610948704),(942,58827899002906),(947,1135006073687965820),(948,7583760431),(950,68727060832348),(951,9298140911128548212783),(955,1035927977571672118),(956,4612231007314788442172),(957,138553096110173),(960,1666451723256750181),(961,9187577558973266985127),(966,1135026963334791195),(987,120410483581133),(994,458781),(999,1134987379708313724),(1000,136904701403248),(1016,117657945587801),(1019,114856808282398596600119356),(1051,517973337956999210),(1065,13429788191944845393964),(1068,113648325319781065383968884),(1072,14905419600110645796898),(1073,1117019159009239136),(1082,1450109),(1083,1360145914492403726),(1086,614090803521155593099473961007),(1089,594245071879327059109264850984),(1090,3481959),(1093,1121528812863414441),(1094,21475860536),(1097,11142315362309238030383),(1099,131951865233469),(1100,1585329197751664657),(1101,6510313560),(1102,1360145914559586318),(1112,68725987016733),(1113,1135039061317763119),(1115,176475643199530),(1118,1121523864993988761),(1123,3514721),(1124,4169401058206027284527),(1126,32342123342444149682331662),(1132,1117024662808625240),(1135,175930250043447),(1136,136349643120727),(1137,941366128016760879),(1140,13355924648408021327919),(1145,1117010367546597430),(1152,136353804386393),(1153,7896134288640320413774),(1159,1040455773166624934),(1163,458800),(1164,16912711741),(1166,120408738070582),(1167,126454307012669),(1171,416),(1175,3481969),(1178,131955691233424),(1183,3449203),(1187,12322906976431257542670),(1201,1135044011469701289),(1203,1044952773643403353),(1205,8855364996965891448886),(1206,119311374590104),(1207,100063880560694),(1208,1499222),(1210,113260167282749),(1211,113254932537387),(1214,21475860528),(1215,3481963),(1219,1414193508939915290),(1220,1121528813870317752),(1221,100059182391339),(1222,14020088512500852293692),(1227,138554572120160),(1231,1585329197751697487),(1237,131951059410991),(1242,1085481321462112365),(1243,702645112874147868),(1244,131953543487632),(1245,113650834045464184061886489),(1247,1612345298024603689),(1248,136903694032953),(1251,1121528813870227632),(1254,1540284404713799705),(1260,916185041101089603360561643547),(1261,11807033183451094679607),(1263,1121528813870252208),(1267,86319783739449),(1269,432),(1271,6509953053),(1281,109417084915127452049342538),(1285,138554572013615),(1290,13208332681419566997542),(1291,1121523315976364201),(1292,9298086833846011830353),(1297,1080977168656080974),(1298,7895891077219287007257),(1300,94909975115774104653725743),(1301,73752592536779443454320793),(1314,1859763),(1317,10470006845),(1318,9298194954321929101383),(1321,8486466158589753491595),(1322,1134986279256989745),(1324,66526963794000),(1325,9298239957333793882159),(1328,8486484176286797348998),(1330,1035911484024758359),(1337,1121530463808970936),(1338,1135007167763120182),(1345,7158165463545855164462),(1346,15089945614031377539106),(1359,1135026959979126877),(1374,1139547610493149365),(1375,136347495292971),(1377,131948911910955),(1378,921139219441970303187357958226),(1383,13355924648408021327914),(1387,66526963761232),(1395,114363102224523),(1396,1121521114201645228),(1400,927840490828922958),(1406,8389533743),(1408,9298275989428407902297),(1410,1085495067438088337),(1414,9298275991627162722397),(1415,9298086840441269624910),(1421,1441218407722090521),(1424,9298239962829606887517),(1427,828762948831068275),(1430,411078048925814595148352666896638757109794),(1431,9298122867041077305433),(1432,11812552750),(1442,11812519982),(1449,138546786983979),(1451,139098422198296),(1465,9150512881256066572303),(1469,1035947771532460059),(1474,1116978479696125980),(1477,5608467799828595679289),(1481,411078048925822023393198867443441444667426),(1482,188029843734615),(1487,12765664862997775466522),(1490,7933036814229268684846),(1501,96768433111086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400306 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24620acc3d70521 0x245c0a281ad00e6 0x7ec09a83db0096 0xf6c3b4404b80d6) (w 0x12c02c85ff051a 0x28aa025c06b03f6 0x141420a83d906d2 0xa6c2314073845e)) (q (w 0x13d426788330226 0x7dc20481510006 0x37c3b681a70bae 0x14dc32e89eb0b3a) (w 0x1abc12482cf03c6 0x17fc44682130422 0xf240ed400380b2 0xe0420081a70a9e))) (q (q (w 0x15d42a980ed0e1e 0x2e944058329011a 0x940fd809d0282 0x212412f882f0eca) (w 0x23603580590bfe 0x246437481ad04d1 0x55204ec0cf01a6 0x153c4e6830306fa)) (q (w 0x3b43878b2f1136 0x7ec0468107013a 0x18d402c86490bfe 0x212441787650d4a) (w 0x2954076408d80d6 0x50417080cf01a2 0x1f944248843004a 0x110a046c06b011a)))) (q (q (q (w 0x133c32c883303fa 0x175c54281f70062 0x27ac2ce80df0006 0xb3c0f185370cba) (w 0x223410886af0492 0x220a001c0590bfe 0x69416283390706 0x1b8c45886110a06)) (q (w 0x33c069872b1642 0x8440f182490d5e 0x1642ff888d0426 0x234001825d0e12) (w 0x94035804b0a5a 0x1cc1728a228007 0x1ca438386e10aa6 0x103426887bf153e))) (q (q (w 0x7dc20884090806 0x1db437285d7150a 0x18ac0f1852d01be 0x16435782cf0d4a) (w 0x8f43fb40318492 0x38c3958b21007a 0x80c59880cf086e 0x27ac2ce80590d5e)) (q (w 0x78c0ca86a50c86 0x8440188709107a 0x12c0018249028a 0x1ac046825d004a) (w 0x5042bc880480e7 0x1c2403980d30986 0x9740a282110062 0xc025806b004a))))) (q (q (q (q (w 0x9418b808d0492 0xe025852d00d6 0x2bf442188931075 0x27ac2ec845d0342) (w 0x154a018c00300d6 0x1294016837305c6 0x41c220853905ea 0x1864305810d03fa)) (q (w 0x163c2ca818302b2 0x2d4c44e87e501de 0x9141098843105e 0x176433680fd0486) (w 0x1da457e80ed0afe 0x27ac49380df056a 0x1ac01281fb00b2 0xc422d804b0a5a))) (q (q (w 0x1ac22e80030342 0x1ac0018a0b0006 0x20f457e88428007 0x214092821c804b) (w 0x3140f04031807a 0x7f402988768097 0x184c2ad863b0396 0x14e10889eb0bb2)) (q (w 0x4ec08580a30725 0x106c0bd84bd0376 0x1ae242846b0272 0x1ce2a98285122d) (w 0x68a042c3b502d5 0x204c0ae870713de 0x73422589eb0b3a 0x23610a8537127e)))) (q (q (q (w 0x167421e80930109 0x249c336865d13d6 0x14dc49f81cd0896 0x15445bd40858426) (w 0x1c14067891f130e 0x14b42ab84cb010a 0xc02589eb0b3a 0x81204ec115042a)) (q (w 0x454046809d01b2 0x7844f585eb039a 0x73c1078a72811b 0x11ac12c81050a46) (w 0x1214026842f023a 0x27ac2f5808d03c2 0x1b7a026c04b0006 0x195c34b810f0102))) (q (q (w 0x17ac02c85ff039e 0x1142040c04d13d6 0x33c48f408d839a 0x23441987050ab6) (w 0x1340e68081042a 0x192c035408183c2 0x7ec02680810fa2 0x12e02580030996)) (q (w 0x12c03d84551231 0x17fc0fd806301ee 0x27ac2f585d900b2 0x21441d404d8096) (w 0xb3439d81730eca 0x12c00184cb039a 0x1fa026c04d0a5a 0x17642f5804d01ee)))))) (q (q (q (q (q (w 0x2cc2026c04b13d6 0xc24191406386b2 0x7600e834109d2 0x226a035c04d0281) (w 0x21643208ad70252 0x246412180cf1602 0x213c10b830f048a 0x7ec3b2881b1076)) (q (w 0x12c02c86a30bfe 0x10840a0880880f7 0x6942e0869b01f2 0x84c06984590dce) (w 0x1d8440c89db0422 0xb3c46f81e3111a 0x17fc026807b0492 0x1ba203dc0590d5e))) (q (q (w 0xddc06885950b3e 0xca42ba85530802 0x65406780630e1e 0x245c12289190486) (w 0x1d9402c85ff046e 0x504405881b105e 0x18e0258003009a 0x184c2c680791135)) (q (w 0x2464398864f0f1a 0x18c10a870f019e 0x1d94417881b1016 0x50402580590b6e) (w 0x4ac5a24063809a 0xc03d89630112 0x12c0fd81e3032a 0x5fc37e407f80c6)))) (q (q (q (w 0x18c12e807f0dfe 0x18e026807b0282 0x1ba403580ab1015 0x2d4c41d8893033e) (w 0x12c4f585d91086 0x74383407f80c6 0x5fc37f40818f7e 0xb438980bf003a)) (q (w 0x7f431d88770b66 0x1d742ad80dd0396 0xb3c4f585d90102 0x65412e86af0492) (w 0x2234108820f03c6 0x200a00ec0590bfe 0x1f4a016c81302fe 0x14c040c7d502fe))) (q (q (w 0x74016855b01ba 0x924167888d00d6 0x134001807b00fe 0x18c02c86af0bfe) (w 0x2b5c0218640803b 0x246412180cf1602 0x85c1878273048a 0x7ec3b2881b109e)) (q (w 0x17fc00e845b0996 0x10e025800300b2 0x16435784570a05 0x1a6c0d285c0809b) (w 0x13406980f90dce 0x276c108821308b2 0x78c44688190ec2 0x10c12482cf11be))))) (q (q (q (q (w 0x12c02c86af0bfe 0x1edc2aa4043818a 0x30c2a9814f0652 0x262438783b7117a) (w 0x1cec40d820f042a 0x132c3e8804b02ee 0x74001842f090a 0x33c597404d8086)) (q (w 0x206c0ca80730596 0x51444689171232 0x134021801d0006 0x14e02580590bfe) (w 0x6cc0db81e30ecd 0x109c03a89c7032a 0x262453984870a0a 0x1f440258053041e))) (q (q (w 0x7400184cb0086 0xfdc374404d809a 0x223448b85ad032a 0x1642ff8431085e) (w 0x9142de81d280a7 0x78c30988430eca 0x1d417989c7032a 0x262453984870a0a)) (q (w 0x14c10782110426 0x132c3e889270cda 0x134218842f0876 0x7ec00e804b0006) (w 0xf6428e40038086 0x1f4419480e50d66 0x100c3b6401d8996 0x1e6c3c887a10f1e)))) (q (q (q (w 0x7cc19240438006 0x117c36880210526 0x1ddc1d280bb08ea 0x1e443cf87970f32) (w 0x16400187930f36 0x249c33685370cba 0xbb40f6404b8e26 0xa4c026c1bf064e)) (q (w 0x218c05d845f020a 0x204440c86751026 0x12c1598033102a 0x10a025c5370cba) (w 0x1902021c14103c2 0x1bfc04f82230782 0x5040244053819e 0x164357805303c2))) (q (q (w 0xcc40a881910c6 0x10e02580430566 0x77406380310f1d 0x1e7c08388f30762) (w 0x10bc07f85ab0f36 0x1e3a024c0430006 0xeb40f0814114ea 0x10c02487910f3e)) (q (w 0x22dc13440498006 0x111c06681c30482 0x26e449a81910106 0x65403280d704aa) (w 0x22c0a3803715ce 0x104c0df83b3168a 0x10c0248123012a 0x12607380fa8087))))))) (q (q (q (q (q (q (w 0x153c44c847907cd 0x1b4425584ad08be 0x34441b82930de6 0x1c540a382db019e) (w 0x42a88375004e 0x1e643cd87930e6e 0x17fc35288c70eee 0x14dc32e879700b2)) (q (w 0x1db44df808e8097 0x1e8412d84a903c6 0x14dc340865d0096 0x1e5c3cc877700b2) (w 0x1cdc3c9879b0f22 0x27645cf404b8006 0x14dc49f86a50c86 0x14e1ad89270cda))) (q (q (w 0x22c104896703b9 0x162c01d8165082e 0x154404f802914c2 0x101a031c09b0002) (w 0x19e2035c713007a 0x2cc40ca808b03c6 0xb5c5018a610076 0x19b404f80290b16)) (q (w 0x18c35289270c6a 0x12e025809b00d6 0x14b41b2406383c2 0x18c3d0804b0086) (w 0x52408d40638006 0x141420e853480e7 0x22c105806f01ae 0x5c40d8816500b6)))) (q (q (q (w 0x1cc01d803905d2 0x27c2c58a61001e 0x78403586a108da 0x10c02580630136) (w 0x2b9c03281c0801f 0xe60df8b4502a6 0x1c541f180cf0de5 0x1e3c0bf87a08097)) (q (w 0xdd402581dc80c7 0x552025c7930e6e 0x78c178854f0812 0xc43d086f30eda) (w 0x17fc025878f0002 0xd4217879900b2 0x1cdc3c9879b0f22 0x10c09380290006))) (q (q (w 0xe4209404b801e 0xe6007804b0246 0x12e1548287079d 0x40a037c03903c1) (w 0xc3cd86d1067e 0x1bc1b287a080f7 0xc02180390a5a 0x20c0b880cc8087)) (q (w 0x24d44dc825501ae 0xecc573803700ca 0x2540b28b45037e 0x10c09181e10116) (w 0x3fa007c00f0072 0x11bc2234037885e 0x10e0648ad68073 0x9c0248ae70652))))) (q (q (q (q (w 0x1e7c0078551031e 0x29c06340498006 0x1243d0825b02c2 0xc3c880030f3e) (w 0x153408280b48093 0x96c01e820f037e 0xd4024806d0aaa 0x1e5c3cc800f0626)) (q (w 0x6540e240498006 0xc3cf83f104e6 0x9c16d806700c6 0xc02481e10282) (w 0x9e0018791001e 0x12601a806d0035 0x5b414982830755 0x1c54067814b0de6))) (q (q (w 0x18e3c7835b0ba6 0x154401881eb0f41 0xa43c888f300c6 0x1243cf80350522) (w 0x9c0018313001e 0xeb43624031885e 0xc3cf87a10f22 0x1e3c3d0879108ce)) (q (w 0x9c018814103c2 0x7fa013c00f0006 0x1341478417157a 0x162c53081890076) (w 0xc600785510566 0xc400585a70609 0x14c409400b801e 0xb5c00286750ff6)))) (q (q (q (w 0x27c15980290b16 0x1b2018c02700d6 0x46403585550016 0x3c18987130062) (w 0x6cc039400b804e 0x46007842b0022 0x1c4c530809907dd 0x16c28f80748063)) (q (w 0x27c2c582e9040e 0x1a8403580310022 0x2c389800f0566 0x138c15d400b804e) (w 0x243c38881bf168a 0x48c007842f09ba 0x17fa008c0270016 0xa4c480826b0752))) (q (q (w 0x2d14026808b032a 0x48c0a083990052 0x2c008803f041e 0x642018c027001e) (w 0x4401f80310162 0x3c013800b0246 0x1b4406386568017 0x3e00180d1019e)) (q (w 0x2e42c680790865 0x91c4f78697080a 0x17fc35288c70b72 0x34c379401180b2) (w 0x91c1c88699004f 0xc3cf800f0e2a 0x3e00580590bfe 0x1a2018c0110e5d)))))) (q (q (q (q (q (w 0x78440d82490962 0x162c16b84a3005e 0x2044406814d013e 0x249c33689eb1026) (w 0x3c002802f8006 0x19140de40498016 0x2afc0c286e6809b 0x12404d800e80a7)) (q (w 0xa8417e815e8093 0x10fc27c85310372 0x165411986590cfa 0x1a042ec893f165a) (w 0x90c12282210bfe 0x1da402c89eb0a6e 0x9ba02dc1a1056a 0xad43b485d90486))) (q (q (w 0x3c2031c1a113d6 0x154c1948559012a 0x3c024809b075a 0x26c01e85f3007a) (w 0x7740a14065801e 0x125c4f580290bb2 0x3c217811f010e 0x1a602483ad00ca)) (q (w 0x26ec01481dd09a9 0x18240328069013e 0x1a8c2a9832913d6 0x1241d6800f00b2) (w 0xd440ee897080d3 0x2024008872f019e 0x194034882b0ec2 0x196007804908b6)))) (q (q (q (w 0x1a601e80950e95 0x1b6c0ca84731609 0x88c32b89170c82 0x1c8406783510dfe) (w 0x205403487fb0d86 0x1d24409814d00c6 0xc0328819101a 0x12404d845b0016)) (q (w 0x534031400f801e 0x20343a48813102a 0x2e5419240658006 0x18d419481310052) (w 0x1241d686a50aa6 0x7841c5881a8093 0x203440989eb029a 0xe2c42740698006))) (q (q (w 0x20ac55f89eb03c2 0x2c00180690092 0x61c00c400f801e 0x6544da40198f9e) (w 0x17f400c81e3106e 0x53402c85ff0f9e 0x12601688428033 0x5d42ea82190add)) (q (w 0xc8a034c1ff097e 0x12141a0806b86ba 0x1ce3fe83cc80df 0x12d203ac2490745) (w 0x1e640d085990212 0xc3cd83e11316 0x25433f40798016 0x2c9c0828183029a))))) (q (q (q (q (w 0xf41518769041e 0x176403c81170136 0x1fe007800b13d6 0x142411984fb12e1) (w 0x2c9c08287830306 0x45c3b482b5041e 0x2c4f585d900f2 0x107a041c07f001e)) (q (w 0x1f4107809304ea 0x131c09689bf05f2 0x2b0c41e8047106e 0x20c4118835100a) (w 0x197433680db00fe 0x27ac29b89270bb2 0x3c03c800b0a5a 0x44421140478aae))) (q (q (w 0x18c19b880b165e 0x176431a8afd0306 0x1a9446386b313d6 0x212436986c480fb) (w 0xf43c0807d100a 0x2540458a5b0056 0x940a6809f0052 0x282c2ec893f01b6)) (q (w 0x2c00189eb0a6e 0x9602380790136 0xc3cd8afd12dd 0x2ca023c0250016) (w 0x202c04f80cf165e 0x296c57e803d01a2 0x1e615a89190136 0x2c505800307aa)))) (q (q (q (w 0x254012804703c2 0x262c0314025808e 0xc39b87930f36 0x11e005802508b6) (w 0x3a411d849b10a5 0x19ec11281b909ee 0x17bc23985090cce 0xbd42a685490696)) (q (w 0xedc1dd83b9077e 0x27c014835b03ba 0x15fc1d7820f03ca 0xc0d08769056a) (w 0x1a0422d852d0016 0x24fc4f585d900b2 0x77203ec00f0a6e 0x12c06780290da6))) (q (q (w 0x1f0c56186c30e56 0x40f0855700fa 0x3c0058025008e 0x9422d800b00ca) (w 0x2c03c8a0a804b 0x1122025c047004a 0x20144248ac30d86 0x9452d803d0096)) (q (w 0x9600580470136 0x960128095008d 0x129c06883e90e29 0x6540cf86d1072a) (w 0x1e8402c81e30d5e 0x1b401a81e0808f 0x11c001800f0626 0x9400580030f22)))))))) (q (q (q (q (q (q (q (w 0x25b41158438808f 0x98c0ef8a53085a 0x27c2a983290ab2 0x18741db809b0016) (w 0x11c2a8831300da 0x1a2025c025001e 0xe8450b8abd044e 0x10bc0258485065e)) (q (w 0xc4c03681e10c3a 0x12e0078047004a 0xf404d80190cfd 0x9402385550016) (w 0x660258047012a 0xcbc1d0809501c1 0x10bc2aa803d0032 0x3c01280470136))) (q (q (w 0x33c35940198096 0x4452987310652 0x1d94417880b0f9e 0x504103809f0052) (w 0x11c04d804b0032 0xf635288c7004a 0x5fc124807303c5 0xc4f5803d005a)) (q (w 0x3c00c81410016 0xbba016c047012a 0x141432a8a730c12 0xd24072801d0dd2) (w 0x18240c9403d865e 0x141432a824914e6 0x1ac072801d007a 0x640a0804b0016)))) (q (q (q (w 0xaac014832f090a 0x660078025005a 0x64023809b005d 0x238c4ef401d8016) (w 0x4142cc402d832a 0x29ca017c42f0742 0x3ac048820f0a0a 0x78440d824900de)) (q (w 0x7422d802d005e 0x1ec43a48813029a 0x2c00180250032 0xe041a3400b801e) (w 0xf2c01386d0801f 0x1e7c02c80d5074a 0x6600580030f36 0xca00ec0370141))) (q (q (w 0x2c217844f0566 0xf4a00cc019003a 0x2b1448b8353041e 0x9fc2a7869b150a) (w 0xf0c15e837b069a 0x1cdc29687770972 0x1e6401a879b0f26 0x1642ff8381073e)) (q (w 0x249c3368537127e 0xa9a00ec00b0006 0x1c40ec801f0582 0x7422d8001128e) (w 0x17fc31582f10f42 0x35402c86a50aea 0x1e2c01a87930032 0x1e6c005896b0f32))))) (q (q (q (q (w 0xcd200ec39f0006 0xc3d0807b01a2 0x15dc25a401f8016 0x2f402b40258f2e) (w 0x251c2ed85a5053e 0x154417a81ad00e2 0x116c18081670002 0x190c17887a1004a)) (q (w 0x15d42ff86810c56 0xa402c80d50d4a 0x25ac2178799003a 0x1e4c3cd80350f16) (w 0x14b400580030e6e 0x33c58740018032 0x114234401d9206 0x2992012c83b0e1e))) (q (q (w 0x184411f8727019e 0xc0c00e80250af2 0x1a0432485530aea 0x9e352862b00b2) (w 0x1f943b680d1161d 0xb600583310986 0x240a017c09f0001 0xf600585530116)) (q (w 0xd2c48b89bf01dd 0x226c2a7832d02aa 0x56c069824d0df2 0xcdc016811715e2) (w 0x10f401e84c30676 0x1f7439e87d70fb6 0x10bc000844f0232 0x14dc32e80590bfe)))) (q (q (q (w 0x64005802f0052 0xb4c2bb8b568033 0x10bc227808b0fe2 0xf6198800b0052) (w 0x19bc1b681ab03d1 0xeec01e8027004a 0x160c4cf83630606 0x197400c8331058e)) (q (w 0x16429b86490d02 0x10bc0178029089e 0x187a00cc0010016 0x20d4017c08b0da6) (w 0x27c014800b0fbe 0x113a00cc0010032 0x27c00c803d885e 0x1e42000c00b0002))) (q (q (w 0x120a00cc003013e 0x34c47086ff0446 0x206415688630db6 0x1f540018791006e) (w 0xa402c86a30d02 0x400588150032 0x78c26982f0806f 0x1fec1db85511036)) (q (w 0x19d422f80150c3e 0x2c3ea8811053a 0x1a9431a80590bfe 0xf440985370cba) (w 0x205400c8029006e 0x2c00180010f22 0x1da44e082a08003 0xabc3cf80350342)))))) (q (q (q (q (q (w 0x1e6c005800112d6 0xde04f80198006 0x21f201ec00b12ed 0x2c00082ff0572) (w 0x17b2022c0370052 0x4dc0f283bf048a 0xad42c182af0542 0xc02283310ed2)) (q (w 0x40d080370052 0x18c0a6805a808b 0xc3f1873d0fae 0x1d840b340478016) (w 0x11c19881a1055e 0x116000804508b6 0x3444b3855100ed 0x24593813d0116))) (q (q (w 0x1a944598975022e 0xad43b4820f0016 0x892023c0290002 0x59c17a84790bde) (w 0xcc42c182a10606 0x1da415a81e50afe 0x68402c8681075e 0x116c01e8b928097)) (q (w 0x36c0258047048a 0x1a042ec81e5075e 0x27ac3b482b5118e 0x11429686a500b2) (w 0xc01b80290342 0x1c2200cc0190002 0x34406988971636 0x103c2058882808b)))) (q (q (q (w 0xc6c14a81970392 0x34c309855b0266 0x34444b872b0622 0x20f456180610dc6) (w 0x176402c86490fbe 0xdc005802913d6 0x1da200cc0190002 0xad4123872113ce)) (q (w 0x41406880ac806f 0x1f5440a8117164e 0x11e00187910016 0x2064023845b00c9) (w 0x83c1238721006e 0x27ac3b482b50bb2 0x400c88151416 0x40f0801e8003))) (q (q (w 0x7dc4b74019813e 0x1e6406587930e6e 0x4005800312d6 0xca00fc0190052) (w 0x3ca019c01f0136 0x65448b88d90b06 0x48c04588e1168a 0x64014800b0066)) (q (w 0xbc40124037803e 0x9c18183b7003a 0x17fc32485530aea 0x2c0148059005a) (w 0x400c803703c2 0x54c5748038803b 0x26c2f481bf0826 0x7c01b801d0246))))) (q (q (q (q (w 0x66000800b0032 0x6843c781e712dd 0x2c001896b0282 0x7600c8001013e) (w 0x400581e11165 0x176406d804a803f 0xc35289eb118e 0xcc00fc52d003e)) (q (w 0x9e00c801d0052 0xc4b582af0f3d 0x18a016c0190016 0x1f5c39e8003007a) (w 0x2102019c45b0016 0x9145c9814d0196 0x17642c280db03ca 0x126432a844d0c12))) (q (q (w 0x22c47088c9061a 0xc01680330662 0x74014802708b6 0xa400f80190342) (w 0x11200cc019003a 0x32c4f584c30c12 0x2c423809f0052 0x7600180190f36)) (q (w 0x20d404f802f0051 0x2c001879b0fbe 0x2914223401f8032 0x17a420981530152) (w 0x48c04d809f0c8e 0x80c005801d003e 0x7600180190f36 0x130c4d5839b1199)))) (q (q (q (w 0xb741ee872b01a2 0x504402883d1586 0x400e800b0fbe 0x34c02e40198032) (w 0x182415686db01a2 0x206402089eb125e 0xb7a00ec00b0faa 0x14b43a4880d03c2)) (q (w 0x6440a8001003a 0x40f08a0a803b 0x19ac250401f8032 0x78440d899712fa) (w 0x10ec2098195028e 0x27c2f48b451026 0x1e4400581230136 0x7400080030032))) (q (q (w 0xd9c4304001803e 0x78c2dd8249131a 0x22340cb821a8033 0x71c116401d83c6) (w 0x7e00084850006 0xc00f81c70035 0x8a00dc001090a 0x1e7c06386f30796)) (q (w 0x7e00080030f22 0x7bc000806704cd 0x7bc00f800103ae 0x10a00fc00101a6) (w 0x1e2c3cf86d10666 0x8e00580030f22 0x1bfc124850b1449 0x1bfa013c8191036))))))) (q (q (q (q (q (q (w 0x17ec40c881b02fa 0xb600585ff0c92 0x592017c08b0045 0x1e003812102ae) (w 0x6545dd84a70201 0xb7448b8147093e 0x1fec409822306aa 0x206440886750dfe)) (q (w 0x154400380050faa 0x8c00083f5005e 0x2c020897f003e 0x28641ce8734800f) (w 0x33c48085530652 0x164324800100be 0x8c04f80290016 0xcb41b0845e805f))) (q (q (w 0xa744c682a50972 0x19d440982490b76 0x1f5440c88111036 0x27c014802f0e92) (w 0x16435785ff0046 0x2c020897f110a 0x12d2003c01f000e 0x1e843cc898b06aa)) (q (w 0x1abc4bf84250032 0x16402085ff0c92 0x1e443c587970f3e 0x2c00187370f26) (w 0x213c128801c803f 0x20ac3b087e30e1a 0xce04d80a4805f 0x231c0698551005e)))) (q (q (q (w 0x2c02c85ff0d4a 0x21841be834a805f 0x92428184f700aa 0x206c125850b03c6) (w 0x53425282d90aa2 0x206440886751026 0x1a8c40687490faa 0x25fc44280590d5e)) (q (w 0x2c29b893f0082 0x2c5b98052806f 0xdc01780330073 0x1c00f89eb0bb2) (w 0x1604d8004805f 0x23a4409401f803e 0x25fc3ea87fb0cea 0x1b52019c00b0082))) (q (q (w 0xca01bc6f90516 0x1e003802f003e 0x48c38a80c70f89 0xc069845301a2) (w 0xf1c0ed401f8002 0x69420685bb0812 0x2b5c52c86090352 0xccc4f582730f42)) (q (w 0x1e2c3cf86d10aa2 0xc39b87930f22 0x27c227402f8016 0x7c0178033885e) (w 0xc5200fc0070016 0xf2c12384050172 0x1e7c3c786f30e2a 0x34422981230f22))))) (q (q (q (q (w 0xbe000800301a6 0x7c01780330045 0x2472003c0070016 0x1a9446384250032) (w 0x1e2c02c86af0bfe 0x1e4c3c880070016 0x66001879f0e6e 0x5140b0822307bd)) (q (w 0x7c4db8144803f 0x2404013889b161a 0x34448c80d3013e 0x3a00cc0190aa2) (w 0x58c56b8a59084a 0x17fc324818b03c6 0x164028819f0666 0x1e443c5879f0da2))) (q (q (w 0x3e00580030f26 0xccc50c827b0d8d 0x27c01489010196 0x3c005808b006e) (w 0xe34373400f87ca 0x642a8800f109e 0xe3440d400f800e 0x642a8800f0db6)) (q (w 0xccc367400f800e 0x1c5406886d100a2 0x1e3c02080110c52 0x1cdc3c987910f16) (w 0x3c003800b0006 0x1bb438080108033 0x7e1e5868f170a 0x1bb437e80110dd5)))) (q (q (q (w 0x154c2d483290bce 0x1a8c00080d3003e 0x8e00780d100b2 0x20ac3b080311011) (w 0x3c0688023004f 0x1c8417586c28047 0x1c06880230ff6 0x179c3634023801e)) (q (w 0x240406583290666 0xe404f80370052 0x1c000800b019e 0x176402c80230032) (w 0x22c00f402f93d6 0x9e013800b056e 0x8c00c800f005e 0x66028804c801f))) (q (q (w 0x8c00787d50db6 0x1b22003c00b000e 0x176403086d90d86 0x7442b8400f93d6) (w 0x2b3c1a68347068a 0x1ddc3cc81470972 0x25c39c802b01f6 0x1bcc18183c90052)) (q (w 0x15d40278381019e 0x34436883330aa6 0x1e2c3c987370182 0x16432487970016) (w 0x1044bf86290006 0xc0c0fc80288047 0x1bcc06886d10666 0x1643248023019e)))))) (q (q (q (q (q (w 0xc3c8878b006a 0x1c12011c01b0016 0xae37c86c70c0a 0x78c14e843d0301) (w 0x1c1438380250056 0xa400586ff0df2 0xec43a8b30804b 0x28641fe835307f6)) (q (w 0xefc181889b074e 0x18d402c86490016 0x4145a2402f8d4a 0x78c14e819508ca) (w 0x1f5440886751036 0x22142038025005e 0x27c01480410c52 0x33c00d800b0aa2))) (q (q (w 0x9606880070046 0x8e003809f0045 0x1be437e80150e09 0x1a9431a8288805f) (w 0xefc00a87fa8063 0xbc018824d05a6 0x8c01486a50c6a 0x6c00580cf004a)) (q (w 0x9d43094015800e 0x74c04984a505f2 0x743bb87991316 0x33c37982510a9e) (w 0x1042ff864912fe 0x1cdc29684cb00b2 0x400387910f26 0x54001800b0f16)))) (q (q (q (w 0x121421783ec803b 0x8e0008003006a 0x12ec0dd813f12c5 0x7424289890046) (w 0xd40008007002a 0xefc30f401d8006 0x8e39f86ef0bfa 0x61c17d8357068d)) (q (w 0x154c1f983a7067a 0x1f5c12686d51136 0x16435286350bfe 0x1a52012c0290016) (w 0xc0c015402f84ca 0x9401780510666 0x16432480c101a2 0xa400580410c52))) (q (q (w 0x34400c8264804b 0x943ea88110c3e 0x6604f80290016 0x64068842f043d) (w 0x1c00080cf013e 0x5600a800b003a 0x5e4010829705ed 0x118427b845f094a)) (q (w 0x15443bb87990f42 0x1b0c2e1878f016e 0x14242398b31028e 0x25fc49f85490a9a) (w 0x83c2ff86af110a 0x1640208537032a 0x91c3cb8613028a 0x1e2c01a87150036))))) (q (q (q (q (w 0x2c00187370f26 0x1f942a887d28033 0x1f5c39e824f0022 0x22c00c401d8016) (w 0x72010c007002a 0x2c38d812f041e 0x7bc05784e8803b 0xadc012c32903ae)) (q (w 0x2c0b483bf0606 0xae02c86490002 0x15442da802505cd 0xa4000800b0056) (w 0x5400c809f003a 0x119200ec021000e 0x6545a281050cea 0xa740208613110a))) (q (q (w 0x1c844088029048e 0x64005809f0faa 0x6600e8007002a 0x6200ec12d0e51) (w 0x247200cc0070036 0x1cdc008878f049e 0x91c0a2820f0f26 0xc00380150e2a)) (q (w 0x1f4a00dc0030f22 0x1f5439e871b0022 0x7c400440118016 0x444585490832) (w 0x8604f801a8013 0x1a5c391801d0e4d 0x1044bf80590bfe 0x204433a8a14803b)))) (q (q (q (w 0x1c6c45887e4804b 0x86c408402b8faa 0x187c382844b1076 0x83c106808b0386) (w 0x210c5268572805f 0xa740ea40339076 0x22c401240378e4e 0xbc0828033006e)) (q (w 0x241db802b058e 0x5140cd8197041e 0xa42a889190c26 0x221402c86490042) (w 0x2c29b893f0082 0x1c00a80190036 0x241db8030804b 0x83c00e40098016))) (q (q (w 0xb1c29680010996 0x14dc49f87810022 0x460148041110a 0x83c0088a4b0289) (w 0x9404f80290012 0x6c0038019002a 0x91c16889888013 0x400180350e2a)) (q (w 0x10bc04f814e8023 0x24003800b0aa2 0x6342aa40198002 0x6401080010016) (w 0x1c00a80090022 0x100c1248778800f 0x5040f0878f0f42 0x782004c003000e))))))))) (q (q (q (q (w 0x243c84011800e 0x502004c0030f3e 0x33c0164015800e 0x540f080d100b2) (w 0x140044019800e 0xe4404586fe800b 0x1440c80190e42 0x1600480590bfe)) (q (w 0xe5a00dc19f04d9 0x240008005000e 0x34c00f40058032 0x1dbc0138a291136) (w 0x1dec00589eb0b3a 0x2400381e10032 0x6a002c005002a 0x202c42186e91432))) (q (q (w 0x24643c6831e8013 0x140bf896e8033 0x543c78003000e 0x20ea00dc0030f22) (w 0x27c00d401d84a6 0x8604087e4803f 0x760f080d10039 0x46c04a84351505)) (q (w 0x78c4468195041e 0x6c003801503ea 0x1402c85ff0002 0x9400e881a804b) (w 0x54002800b0042 0x7600f800703c2 0xfc09183f90151 0x4005801f003a)))) (q (q (q (w 0x6e00d8005000e 0x2c00a80d10011 0x92416780748013 0x206a00ec0590d5e) (w 0x840a6801d0012 0x5400181e10092 0x2c00d8007000a 0x9432183188013)) (q (w 0x243bd800b0d4a 0x6e00381e1002a 0x6402482cf071d 0x1abc2ce80111232) (w 0x2400d805913d6 0x5400280070006 0x2c0458022800b 0x4c00b809f0052))) (q (q (w 0x140018789001a 0x178a003c0050f62 0x1645c58649019e 0x1f2c23983bd0c82) (w 0x1c19780f50aa2 0x9f4000809f0052 0x5c0098281001a 0x1ec400580030f12)) (q (w 0x34c0074009800a 0x2e2c3df814d019e 0x1f2c23983bd0c82 0x1c197827101ea) (w 0x1ec4004809f0052 0xa04006827d0002 0x1e2400b801304ee 0x2c00287a50006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u77 := (R u80 (R u79 (R u75 Z751 75) 79) 80)
  have u71 := (R u80 (R u79 (R u75 Z755 75) 79) 80)
  have u95 := (R u80 (R u79 (R u75 Z756 75) 79) 80)
  have u111 := (R u80 (R u79 (R u75 Z757 75) 79) 80)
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
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2400306 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4127,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R (R Z1364 u11 11) u31 31) u59 59),Z2331,Z3615⟩,⟨Z504,(R u98 Z1730 98),Z2671,Z3826⟩,⟨(R u82 Z914 82),(R u34 Z1922 34),Z2946,Z3932⟩,⟨Z1135,(R u34 Z2128 34),(R u63 (R u32 Z3271 32) 63),Z4031⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4144 u117 117),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1412 32),(R u63 Z2385 63),Z3668⟩,⟨(R u75 Z558 75),Z1765,(R (R Z2722 u55 55) u61 61),Z3854⟩,⟨Z960,(R (R Z2005 u111 111) u119 119),Z3003,(R Z3952 u112 112)⟩,⟨(R u32 Z1191 32),Z2171,Z3380,Z4049⟩⟩,⟨⟨⟨Z281,(R Z4160 u117 117),Z281,Z281⟩,Z1500,Z2512,Z3738⟩,⟨Z671,(R u34 Z1801 34),Z2795,Z3884⟩,⟨(R u82 Z1009 82),Z2040,Z3112,Z3995⟩,⟨(R Z1234 u96 96),Z2233,Z3491,Z4095⟩⟩,⟨⟨(R Z379 u16 16),(R u32 Z1617 32),(R (R Z2616 u55 55) u59 59),Z3791⟩,⟨(R u82 (R u65 Z859 65) 82),Z1872,Z2901,(R Z3913 u117 117)⟩,⟨(R u18 Z1087 18),Z2083,(R Z3199 u61 61),Z4013⟩,⟨(R u18 Z1293 18),(R Z2274 u112 112),Z3572,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4131,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u75 Z1375 75),Z2341,Z3619⟩,⟨(R u79 (R u75 Z543 75) 79),(R u98 Z1736 98),Z2680,Z3830⟩,⟨Z924,(R u98 Z1937 98),Z2965,Z3936⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2145 98),Z3317,Z4037⟩⟩,⟨⟨⟨Z173,Z4148,Z173,Z173⟩,Z1429,(R u63 Z2396 63),Z3684⟩,⟨Z585,Z1777,Z2755,Z3863⟩,⟨Z966,Z2011,Z3016,(R Z3956 u117 117)⟩,⟨(R u32 Z1199 32),(R (R Z2195 u11 11) u59 59),Z3397,Z4082⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4164,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 (R u29 Z1504 29) 32),Z2541,Z3758⟩,⟨(R Z695 u16 16),(R u34 Z1813 34),(R Z2804 u117 117),Z3896⟩,⟨(R u29 Z1025 29),Z2047,(R (R Z3120 u123 123) u128 128),(R Z3999 u112 112)⟩,⟨(R u29 Z1242 29),Z2241,Z3498,Z4099⟩⟩,⟨⟨(R u1 Z423 1),(R u32 (R (R Z1630 u16 16) u31 31) 32),(R (R Z2641 u119 119) u123 123),Z3800⟩,⟨(R u18 Z890 18),Z1882,(R (R Z2909 u119 119) u128 128),Z3917⟩,⟨(R u82 Z1103 82),Z2096,(R u125 Z3209 125),Z4017⟩,⟨(R u18 Z1303 18),Z2283,Z3578,(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4135 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1395 32),Z2345,Z3635⟩,⟨(R u75 Z547 75),(R u98 (R Z1745 u66 66) 98),Z2691,Z3835⟩,⟨Z936,(R u98 Z1948 98),Z2972,Z3942⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2154 98),Z3325,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4152,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1446 u96 96),Z2456,Z3719⟩,⟨(R u80 (R u75 Z597 75) 80),Z1789,Z2762,Z3874⟩,⟨(R u18 Z974 18),Z2019,Z3086,Z3960⟩,⟨Z1211,(R u75 Z2205 75),Z3439,(R Z4086 u112 112)⟩⟩,⟨⟨Z310,(R u32 Z1513 32),(R u34 (R u18 Z2561 18) 34),Z3762⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1836 98),Z2875,Z3901⟩,⟨Z1046,(R Z2063 u112 112),(R u127 (R u125 Z3153 125) 127),Z4005⟩,⟨(R u29 Z1254 29),Z2253,Z3536,Z4103⟩⟩,⟨⟨(R u65 Z440 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2646 u119 119) u123 123),Z3806⟩,⟨(R u82 Z901 82),(R Z1903 u117 117),Z2920,Z3922⟩,⟨(R u82 Z1113 82),Z2112,(R u63 Z3235 63),Z4023⟩,⟨(R u82 Z1323 82),(R Z2299 u61 61),Z3589,(R Z4119 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4139 u112 112),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1404,Z2374,Z3642⟩,⟨(R u75 Z554 75),Z1754,Z2706,Z3845⟩,⟨Z941,(R Z1982 u55 55),Z2992,Z3948⟩,⟨Z1185,(R u98 Z2161 98),Z3335,(R Z4045 u117 117)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4156,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R u29 Z1469 29) u31 31) u61 61),(R Z2461 u16 16),Z3726⟩,⟨(R u29 Z628 29),Z1795,Z2778,Z3880⟩,⟨(R u82 Z997 82),Z2026,(R Z3093 u59 59),Z3984⟩,⟨Z1218,Z2224,Z3456,Z4091⟩⟩,⟨⟨(R Z322 u15 15),Z1546,(R u98 (R u82 Z2587 82) 98),Z3774⟩,⟨(R u18 (R u1 Z833 1) 18),Z1855,(R Z2883 u55 55),Z3908⟩,⟨(R (R Z1075 u93 93) u117 117),Z2070,Z3194,Z4009⟩,⟨(R Z1286 u93 93),Z2265,Z3543,Z4107⟩⟩,⟨⟨(R Z483 u2 2),(R u98 (R u65 Z1692 65) 98),Z2654,Z3813⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61),Z3928⟩,⟨(R u82 Z1121 82),Z2117,(R u63 Z3267 63),Z4027⟩,⟨Z1337,(R u125 Z2319 125),Z3595,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4128 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1366 u11 11) u31 31) u59 59),Z2332,Z3616⟩,⟨(R Z509 u66 66),(R u98 Z1731 98),Z2673,Z3827⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1923 34),(R u125 Z2955 125),Z3933⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2131 34),(R u63 Z3272 63),Z4032⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4145,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u32 Z1413 32),(R u63 Z2388 63),Z3670⟩,⟨(R u75 Z562 75),Z1766,(R (R Z2724 u55 55) u61 61),Z3858⟩,⟨Z961,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3004,Z3953⟩,⟨Z1192,Z2172,Z3384,Z4079⟩⟩,⟨⟨⟨Z287,(R Z4161 u117 117),Z287,Z287⟩,(R u32 (R u29 Z1501 29) 32),Z2513,Z3739⟩,⟨Z681,(R u34 Z1802 34),Z2799,Z3885⟩,⟨(R u82 Z1011 82),Z2041,Z3117,Z3996⟩,⟨Z1235,Z2235,Z3493,Z4096⟩⟩,⟨⟨Z395,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R (R Z2619 u55 55) u59 59),Z3792⟩,⟨(R u82 (R u65 Z862 65) 82),Z1874,Z2904,Z3914⟩,⟨(R u18 Z1088 18),Z2086,(R Z3200 u61 61),Z4014⟩,⟨(R u18 Z1297 18),(R Z2275 u112 112),Z3574,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4132,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u75 Z1381 75),Z2342,Z3620⟩,⟨(R u79 (R u75 Z544 75) 79),(R u98 Z1737 98),Z2681,Z3831⟩,⟨Z926,(R u98 Z1938 98),Z2966,Z3937⟩,⟨Z1156,(R u98 Z2148 98),Z3318,Z4038⟩⟩,⟨⟨⟨Z194,Z4149,Z194,Z194⟩,Z1430,(R u63 Z2399 63),Z3686⟩,⟨(R (R Z588 u11 11) u16 16),Z1778,Z2756,Z3866⟩,⟨Z967,Z2013,Z3017,Z3957⟩,⟨(R u32 Z1200 32),(R (R Z2196 u11 11) u59 59),Z3417,Z4083⟩⟩,⟨⟨⟨Z303,Z4165,Z303,Z303⟩,(R u29 Z1507 29),(R u34 (R u18 Z2551 18) 34),Z3759⟩,⟨(R u80 Z712 80),(R u98 Z1826 98),Z2859,Z3898⟩,⟨(R u29 Z1032 29),Z2053,(R Z3121 u123 123),(R Z4000 u112 112)⟩,⟨(R u29 Z1247 29),Z2242,Z3500,Z4100⟩⟩,⟨⟨(R u1 Z424 1),(R u32 (R (R Z1631 u16 16) u31 31) 32),(R (R Z2642 u119 119) u123 123),Z3801⟩,⟨(R u18 Z891 18),Z1887,(R (R Z2910 u119 119) u128 128),Z3918⟩,⟨(R u82 Z1107 82),Z2103,(R u125 Z3211 125),Z4020⟩,⟨(R u18 Z1306 18),Z2285,Z3579,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4136 u112 112) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u32 Z1399 32),Z2354,Z3637⟩,⟨(R u75 Z548 75),Z1746,Z2696,Z3837⟩,⟨Z937,Z1958,Z2989,Z3943⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2157 98),Z3327,Z4042⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4153 u117 117),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u29 Z1452 29),(R Z2458 u16 16),Z3721⟩,⟨(R u80 (R u75 Z598 75) 80),Z1790,Z2767,Z3875⟩,⟨(R u18 Z981 18),Z2020,Z3087,Z3981⟩,⟨Z1212,(R u75 Z2211 75),Z3441,Z4088⟩⟩,⟨⟨Z316,(R u32 Z1515 32),(R u98 (R u82 Z2577 82) 98),Z3763⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1837 98),Z2878,Z3905⟩,⟨Z1052,Z2064,(R u127 (R u125 Z3162 125) 127),Z4006⟩,⟨Z1259,Z2257,Z3539,Z4104⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R u34 (R u1 Z1668 1) 34),Z2647,Z3808⟩,⟨(R u82 Z902 82),Z1905,Z2921,Z3923⟩,⟨(R u82 Z1114 82),Z2114,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4024⟩,⟨(R u82 Z1325 82),(R Z2300 u61 61),Z3591,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4140 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1406 32),Z2375,Z3644⟩,⟨(R u79 (R u75 Z555 75) 79),Z1756,Z2707,Z3847⟩,⟨Z948,(R Z1983 u55 55),Z2994,Z3949⟩,⟨(R u32 Z1187 32),(R u98 Z2163 98),Z3337,Z4046⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4157,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2488,Z3733⟩,⟨(R u29 Z637 29),Z1796,Z2779,Z3881⟩,⟨(R u82 Z998 82),Z2028,(R Z3094 u59 59),Z3992⟩,⟨Z1224,Z2228,Z3458,Z4092⟩⟩,⟨⟨Z353,(R (R Z1548 u93 93) u96 96),Z2594,Z3786⟩,⟨(R u18 (R u1 Z836 1) 18),Z1860,(R Z2884 u55 55),(R Z3909 u112 112)⟩,⟨Z1076,Z2076,Z3195,Z4010⟩,⟨(R Z1287 u93 93),Z2269,Z3546,Z4108⟩⟩,⟨⟨Z497,(R u98 (R u65 Z1694 65) 98),Z2655,Z3816⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61),Z3929⟩,⟨Z1129,(R u34 Z2119 34),(R u63 (R u32 Z3268 32) 63),Z4028⟩,⟨Z1341,(R (R Z2324 u77 77) u111 111),Z3596,(R Z4124 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4129,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R (R Z1367 u11 11) u31 31) u59 59),Z2333,Z3617⟩,⟨(R u79 (R u75 Z539 75) 79),(R u98 Z1732 98),Z2678,Z3828⟩,⟨Z917,(R u98 Z1932 98),(R u125 Z2956 125),Z3934⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2132 34),(R u63 (R u32 Z3273 32) 63),Z4033⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4146,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1418,(R u63 Z2390 63),Z3682⟩,⟨Z565,Z1768,(R (R Z2726 u55 55) u61 61),Z3860⟩,⟨Z962,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3007,Z3954⟩,⟨(R u32 Z1196 32),(R Z2191 u59 59),Z3390,Z4080⟩⟩,⟨⟨⟨Z293,Z4162,Z293,Z293⟩,(R u32 (R u29 Z1502 29) 32),(R Z2537 u117 117),Z3745⟩,⟨Z690,(R u34 Z1810 34),(R Z2801 u117 117),Z3886⟩,⟨Z1021,Z2043,(R (R Z3118 u123 123) u128 128),Z3997⟩,⟨(R u29 Z1236 29),Z2236,Z3495,Z4097⟩⟩,⟨⟨(R u80 Z399 80),(R u32 (R Z1628 u31 31) 32),(R (R Z2620 u55 55) u59 59),Z3794⟩,⟨(R u82 (R u65 Z864 65) 82),Z1877,(R (R Z2906 u119 119) u128 128),Z3915⟩,⟨(R u18 Z1089 18),Z2091,(R Z3201 u61 61),Z4015⟩,⟨(R u18 Z1299 18),Z2276,Z3575,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4133 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1389 u95 95) u123 123),Z2343,Z3632⟩,⟨(R u79 (R u75 Z545 75) 79),(R u98 Z1739 98),Z2682,Z3832⟩,⟨Z934,(R u98 Z1942 98),Z2968,Z3938⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),Z3319,Z4039⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4150,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1436,Z2446,Z3697⟩,⟨(R (R Z590 u11 11) u16 16),Z1779,Z2757,Z3868⟩,⟨(R u18 Z971 18),Z2016,Z3071,Z3958⟩,⟨(R u32 Z1202 32),Z2198,Z3432,Z4084⟩⟩,⟨⟨⟨Z306,Z4166,Z306,Z306⟩,(R u29 Z1509 29),(R u34 (R u18 Z2557 18) 34),Z3760⟩,⟨(R Z722 u77 77),(R u98 Z1827 98),Z2871,Z3899⟩,⟨(R u29 Z1038 29),Z2056,(R (R Z3122 u123 123) u128 128),Z4002⟩,⟨(R u29 Z1248 29),Z2247,Z3505,Z4101⟩⟩,⟨⟨(R u1 Z426 1),(R u32 (R Z1632 u16 16) 32),(R Z2644 u123 123),Z3803⟩,⟨(R u18 Z894 18),Z1893,(R Z2911 u128 128),Z3920⟩,⟨(R u82 Z1108 82),Z2106,(R u125 Z3212 125),Z4021⟩,⟨(R u82 Z1316 82),Z2294,Z3582,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4137 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1400 32),Z2362,Z3639⟩,⟨(R u79 (R u75 Z550 75) 79),Z1751,Z2697,Z3840⟩,⟨Z938,Z1959,Z2990,Z3944⟩,⟨Z1182,(R u98 Z2158 98),Z3328,Z4043⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4154,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u29 Z1455 29),(R Z2459 u16 16),Z3722⟩,⟨(R u29 Z624 29),Z1791,Z2768,Z3876⟩,⟨(R u18 Z983 18),Z2021,Z3091,Z3982⟩,⟨Z1214,(R (R Z2217 u111 111) u123 123),Z3446,Z4089⟩⟩,⟨⟨Z319,(R u32 Z1516 32),(R u98 (R u82 Z2583 82) 98),Z3764⟩,⟨(R u80 Z814 80),(R u98 Z1839 98),(R Z2880 u55 55),Z3906⟩,⟨(R (R Z1071 u93 93) u117 117),Z2065,(R u125 (R (R Z3175 u93 93) u117 117) 125),(R Z4007 u117 117)⟩,⟨Z1265,Z2258,Z3540,(R Z4105 u112 112)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R u34 (R u1 Z1669 1) 34),Z2652,Z3809⟩,⟨(R u82 Z903 82),(R u34 Z1906 34),Z2922,Z3926⟩,⟨(R u82 Z1115 82),Z2115,(R u63 Z3265 63),(R Z4025 u112 112)⟩,⟨(R u82 Z1328 82),(R Z2302 u61 61),Z3593,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4142,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1407 32),(R Z2376 u112 112),Z3651⟩,⟨(R u79 (R u75 Z556 75) 79),Z1763,Z2710,Z3848⟩,⟨Z950,(R Z1984 u55 55),Z2995,Z3950⟩,⟨Z1188,Z2166,Z3339,Z4047⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u77 77),(R Z4158 u117 117),(R (R Z244 u71 71) u77 77),(R (R Z244 u71 71) u77 77)⟩,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2499,Z3735⟩,⟨(R u29 Z638 29),Z1799,Z2793,Z3882⟩,⟨(R u82 Z1000 82),Z2029,(R Z3096 u59 59),Z3993⟩,⟨Z1227,Z2229,Z3488,(R Z4093 u117 117)⟩⟩,⟨⟨Z359,(R (R Z1549 u93 93) u96 96),Z2598,Z3787⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,Z2897,Z3910⟩,⟨(R u18 Z1077 18),Z2077,Z3196,Z4011⟩,⟨Z1288,(R Z2271 u112 112),Z3553,(R Z4109 u117 117)⟩⟩,⟨⟨Z498,(R u98 (R u65 Z1695 65) 98),Z2656,Z3817⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61),Z3930⟩,⟨Z1130,(R u34 Z2122 34),(R u63 Z3269 63),(R Z4029 u117 117)⟩,⟨Z1343,Z2329,Z3613,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4130,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u75 Z1370 75),Z2339,Z3618⟩,⟨(R u75 Z542 75),(R u98 Z1735 98),Z2679,Z3829⟩,⟨Z922,(R u98 Z1936 98),(R Z2962 u123 123),(R Z3935 u117 117)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2134 34),(R u63 (R u32 Z3274 32) 63),Z4036⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4147,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1424,(R u63 Z2394 63),Z3683⟩,⟨Z581,Z1770,Z2753,Z3861⟩,⟨Z964,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3015,Z3955⟩,⟨(R u32 Z1197 32),(R (R Z2193 u11 11) u59 59),Z3392,Z4081⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4163,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 (R u29 Z1503 29) 32),(R Z2539 u117 117),Z3756⟩,⟨(R Z694 u16 16),(R u34 Z1811 34),(R Z2802 u117 117),Z3895⟩,⟨Z1023,Z2044,(R (R Z3119 u123 123) u128 128),Z3998⟩,⟨Z1239,Z2240,Z3496,Z4098⟩⟩,⟨⟨(R u1 Z415 1),(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2630,Z3799⟩,⟨(R u82 (R u65 Z866 65) 82),Z1880,(R (R Z2907 u119 119) u128 128),Z3916⟩,⟨(R u18 Z1094 18),Z2093,(R u125 Z3208 125),Z4016⟩,⟨(R u18 Z1302 18),Z2281,Z3577,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4134 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1394,Z2344,Z3633⟩,⟨(R u75 Z546 75),(R u98 Z1742 98),Z2690,Z3833⟩,⟨Z935,(R u98 Z1943 98),Z2969,Z3939⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2152 98),Z3323,Z4040⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4151,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1441 u96 96),Z2449,Z3716⟩,⟨(R u80 (R u75 Z592 75) 80),Z1780,Z2761,Z3873⟩,⟨(R u18 Z972 18),Z2018,Z3085,Z3959⟩,⟨Z1205,(R u75 Z2200 75),Z3437,(R Z4085 u112 112)⟩⟩,⟨⟨⟨Z307,Z4167,Z307,Z307⟩,(R u29 Z1510 29),(R u34 (R u18 Z2560 18) 34),Z3761⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1828 98),Z2872,Z3900⟩,⟨(R u29 Z1043 29),(R Z2059 u112 112),(R u127 (R u125 Z3151 125) 127),Z4004⟩,⟨Z1251,Z2252,Z3521,Z4102⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R u34 (R u1 Z1663 1) 34),(R (R Z2645 u119 119) u123 123),Z3805⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1901 u117 117),Z2912,Z3921⟩,⟨(R u82 Z1109 82),Z2111,(R Z3229 u128 128),Z4022⟩,⟨(R u82 Z1319 82),(R Z2297 u61 61),Z3587,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4138 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1401 32),Z2364,Z3641⟩,⟨(R u79 (R u75 Z551 75) 79),Z1752,Z2699,Z3842⟩,⟨Z940,(R Z1979 u55 55),Z2991,Z3947⟩,⟨(R u32 Z1184 32),(R u98 Z2160 98),Z3333,Z4044⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4155,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u29 Z1464 29),(R Z2460 u16 16),Z3724⟩,⟨(R u29 Z626 29),Z1794,Z2776,Z3879⟩,⟨(R u18 Z985 18),Z2025,(R Z3092 u59 59),Z3983⟩,⟨Z1215,Z2223,Z3451,Z4090⟩⟩,⟨⟨(R Z321 u15 15),Z1545,(R u98 (R u82 Z2586 82) 98),Z3765⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),Z1852,(R Z2881 u55 55),Z3907⟩,⟨(R (R Z1074 u93 93) u117 117),Z2067,Z3177,(R Z4008 u117 117)⟩,⟨(R Z1282 u93 93),Z2259,Z3542,Z4106⟩⟩,⟨⟨Z459,(R u98 (R u65 Z1689 65) 98),Z2653,Z3810⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61),Z3927⟩,⟨(R u82 Z1120 82),Z2116,(R u63 Z3266 63),Z4026⟩,⟨(R u82 Z1329 82),(R u125 Z2310 125),Z3594,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4143 u117 117),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1411 32),(R Z2381 u112 112),Z3661⟩,⟨(R u79 (R u75 Z557 75) 79),Z1764,(R (R Z2721 u55 55) u61 61),Z3849⟩,⟨Z952,Z1985,Z3001,Z3951⟩,⟨(R u32 Z1190 32),Z2170,Z3341,Z4048⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4159 u117 117),(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2511,Z3737⟩,⟨(R Z640 u15 15),(R u34 Z1800 34),Z2794,Z3883⟩,⟨(R u82 Z1007 82),Z2031,Z3111,Z3994⟩,⟨(R Z1229 u96 96),Z2230,Z3489,(R Z4094 u117 117)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z1550 u93 93) u96 96),(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨(R u18 (R u1 Z840 1) 18),Z1868,Z2898,Z3912⟩,⟨(R u18 Z1083 18),Z2080,(R Z3198 u61 61),Z4012⟩,⟨(R u18 Z1290 18),(R Z2272 u112 112),Z3560,Z4110⟩⟩,⟨⟨Z501,(R u34 (R Z1729 u2 2) 34),Z2670,Z3823⟩,⟨(R u82 Z912 82),(R u34 Z1918 34),(R u125 Z2943 125),(R Z3931 u112 112)⟩,⟨Z1132,(R u34 Z2125 34),(R u63 Z3270 63),Z4030⟩,⟨(R (R Z1363 u31 31) u59 59),Z2330,Z3614,Z4126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
