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
private def s2400259 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16443154611) (lf 2007269) (lf 10201333784)) (node (lf 7674638247921714299016) (lf 1728707) (lf 1666395641519816786) (lf 12214640694)) (node (lf 319523) (lf 1695823) (lf 3227941) (lf 131956831289446)) (node (lf 7315234859) (lf 118761685926086) (lf 3309923) (lf 7315234859))) (node (node (lf 11208302727) (lf 1515577) (lf 62129454243913) (lf 131951865233436)) (node (lf 47830433718291) (lf 56630151012359) (lf 66527500640313) (lf 16107044931)) (node (lf 1876149) (lf 62127843434513) (lf 3522871) (lf 1876149)) (node (lf 1360113478899384334) (lf 136903762043093) (lf 3359091) (lf 1360113478899384334))) (node (node (lf 9597722763) (lf 136901614297241) (lf 15906660523) (lf 786467)) (node (lf 14429642887) (lf 7047094345) (lf 25636634718) (lf 13825441870)) (node (lf 127005875314855) (lf 50033618214931) (lf 3547567) (lf 127005875314855)) (node (lf 7583703085) (lf 68725987057755) (lf 3539325) (lf 7583703085))) (node (node (lf 96216999387271) (lf 8389107741) (lf 1080994217999302828) (lf 113261375242286)) (node (lf 10537361555) (lf 13893197963) (lf 3449251) (lf 1015898)) (node (lf 12416524455) (lf 14295916693) (lf 3424599) (lf 12416524455)) (node (lf 3691405331) (lf 106390194929471084095537232) (lf 9664413712) (lf 3691405331)))) (node (node (node (lf 1597575) (lf 9002857885867424759956) (lf 1612345848116297766) (lf 10201481240)) (node (lf 3422740499) (lf 1646787) (lf 2007157) (lf 136351656640566)) (node (lf 1400995) (lf 12322848423588720590862) (lf 3162407) (lf 16107061360)) (node (lf 7315365933) (lf 1777753) (lf 3457383) (lf 7315365933))) (node (node (lf 13355835527) (lf 8120639543) (lf 108807456308923179341512744) (lf 11677319203)) (node (lf 10256632912558071889926) (lf 113812943986823) (lf 13872528070709319761976) (lf 16643981379)) (node (lf 56628540153895) (lf 53331750363153) (lf 3391803) (lf 56628540153895)) (node (lf 96218744414351) (lf 136903762043033) (lf 3277173) (lf 96218744414351))) (node (node (lf 13624270987) (lf 1116994424494424216) (lf 1859787) (lf 15436374118)) (node (lf 1253401) (lf 15638012103) (lf 1056893) (lf 126458199326806)) (node (lf 127005875298439) (lf 117661905731730) (lf 3260741) (lf 127005875298439)) (node (lf 91882494582086001678942224) (lf 68725987057741) (lf 3441023) (lf 91882494582086001678942224))) (node (node (lf 113811198713999) (lf 4094107697) (lf 13577380161132188991568) (lf 11677769774)) (node (lf 51131384569877) (lf 6241787981) (lf 3383707) (lf 16107044960)) (node (lf 15637815465) (lf 16443416725) (lf 3359067) (lf 15637815465)) (node (lf 98968060313746) (lf 12987084341976316444752) (lf 9664610320) (lf 98968060313746)))) (node (node (node (lf 1335443) (lf 1396146674501730326) (lf 128108608413863) (lf 95667980976156)) (node (lf 12013756563) (lf 1745097) (lf 68727329415221) (lf 14362894422)) (node (lf 1384611) (lf 114363102478478) (lf 3408175) (lf 1015922)) (node (lf 12685025453) (lf 53332287348761) (lf 3342697) (lf 12685025453))) (node (node (lf 900812294115631238) (lf 3825541145) (lf 132506789404841) (lf 1597475)) (node (lf 12282175639) (lf 127007486173319) (lf 136905573990584) (lf 117661569302606)) (node (lf 56628540137479) (lf 132505178595529) (lf 3522875) (lf 56628540137479)) (node (lf 96218677297294) (lf 1117012018828214424) (lf 3375481) (lf 96218677297294))) (node (node (lf 918828891648401546) (lf 172627352436762) (lf 1941613) (lf 1335410)) (node (lf 10330573028832560988180) (lf 15638143177) (lf 8657969249) (lf 14362312790)) (node (lf 8486322024707295297670) (lf 6241853525) (lf 3342663) (lf 8486322024707295297670)) (node (lf 132503030849705) (lf 14832795852) (lf 83572547584016) (lf 132503030849705))) (node (node (lf 11745222791) (lf 175930450837552) (lf 132507057660081) (lf 11677876270)) (node (lf 1269911) (lf 6241755149) (lf 3522841) (lf 15435874405)) (node (lf 10994466657705893576714) (lf 103366625961301253300994070) (lf 3244381) (lf 10994466657705893576714)) (node (lf 4094074931) (lf 1035953273856082082) (lf 10200834072) (lf 4094074931)))) (node (node (node (lf 1543626759) (lf 101167352135846) (lf 127558852591782) (lf 117658213859356)) (node (lf 99516339626131) (lf 1026937276964864194) (lf 134705476960436) (lf 1597536)) (node (lf 1482921) (lf 53331750412365) (lf 3359031) (lf 1482921)) (node (lf 1433647) (lf 66526963769417) (lf 3285391) (lf 1433647))) (node (node (lf 2885804043) (lf 101717107974297) (lf 8855486620552901755048) (lf 14362001443)) (node (lf 12282159251) (lf 8486466154191170060422) (lf 14020102025498824900668) (lf 126457662455886)) (node (lf 100617059377319) (lf 1728595) (lf 3440961) (lf 100617059377319)) (node (lf 3288719377) (lf 12765570287955625000986) (lf 3219847) (lf 3288719377))) (node (node (lf 43433863553039) (lf 499757) (lf 13429788191944442740780) (lf 1335420)) (node (lf 6107144219) (lf 12175202411205714526218) (lf 3187075) (lf 15435874394)) (node (lf 3825606697) (lf 7852433429) (lf 3457359) (lf 3825606697)) (node (lf 797232803100295312) (lf 6376087639) (lf 100065222246416) (lf 797232803100295312))) (node (node (lf 7600842263877932630150) (lf 680003) (lf 132506990543024) (lf 113261912113206)) (node (lf 1286289) (lf 14832771277) (lf 3490077) (lf 933989)) (node (lf 783720904639398026) (lf 119311441748167) (lf 3490145) (lf 783720904639398026)) (node (lf 7852171285) (lf 958565) (lf 13087473688) (lf 7852171285))))) (node (node (node (node (lf 1138823) (lf 12685090997) (lf 1892455) (lf 10201374744)) (node (lf 1204243) (lf 1859779) (lf 1666395641519816754) (lf 126456051843126)) (node (lf 352291) (lf 44535523139599) (lf 3260709) (lf 15435972710)) (node (lf 4094042157) (lf 118761685926038) (lf 3342691) (lf 4094042157))) (node (node (lf 13355786375) (lf 3825655861) (lf 62129454243881) (lf 10469916700)) (node (lf 47832447000599) (lf 56630687883271) (lf 13872528070710125199448) (lf 16107724912)) (node (lf 1026919682631073954) (lf 62128917192781) (lf 3211577) (lf 1026919682631073954)) (node (lf 97318524510375) (lf 119311441764505) (lf 3391859) (lf 97318524510375))) (node (node (lf 13624254603) (lf 136901614280857) (lf 1941707) (lf 1335392)) (node (lf 14429905047) (lf 7047159881) (lf 8658067577) (lf 14362034262)) (node (lf 100617059360903) (lf 118211795902611) (lf 3178821) (lf 100617059360903)) (node (lf 3288670225) (lf 53332555816989) (lf 3359103) (lf 3288670225))) (node (node (lf 113809185431687) (lf 8389107765) (lf 1974385) (lf 117659421818926)) (node (lf 10537361547) (lf 927853687049044106) (lf 3482023) (lf 827488)) (node (lf 11342766217) (lf 14832836821) (lf 3490135) (lf 11342766217)) (node (lf 7717969971) (lf 12987084341976450695256) (lf 9664462864) (lf 7717969971)))) (node (node (node (lf 1204363) (lf 1499191) (lf 1612345848116068390) (lf 136349643374616)) (node (lf 10403111059) (lf 1679555) (lf 68727597867123) (lf 12214829110)) (node (lf 1466531) (lf 114912858267791) (lf 3326247) (lf 136355548954736)) (node (lf 7315234829) (lf 53332287348821) (lf 3539303) (lf 7315234829))) (node (node (lf 11208417415) (lf 66524279136281) (lf 108807751456828358694338600) (lf 11678277678)) (node (lf 10268893331) (lf 127008023060679) (lf 136904835801273) (lf 16644595832)) (node (lf 30239724199943) (lf 62128917192721) (lf 3440955) (lf 30239724199943)) (node (lf 96768768688294) (lf 136903762026649) (lf 3309941) (lf 96768768688294))) (node (node (lf 11476885643) (lf 4094058539) (lf 1859755) (lf 16107044899)) (node (lf 31337759301653) (lf 13490512009) (lf 8658034801) (lf 131955757547606)) (node (lf 6715398561535624495238) (lf 1744981) (lf 3293509) (lf 6715398561535624495238)) (node (lf 97318524526737) (lf 68725987057693) (lf 3473791) (lf 97318524526737))) (node (node (lf 11745222795) (lf 1441222253529727024) (lf 13577380161132188991536) (lf 15369355310)) (node (lf 10478164998020038606868) (lf 7315529805) (lf 3490065) (lf 933984)) (node (lf 1400875) (lf 1761367) (lf 3391835) (lf 1400875)) (node (lf 100067571941522) (lf 1859683) (lf 136349106503696) (lf 100067571941522)))) (node (node (node (lf 1597587) (lf 1396146124410372118) (lf 127008828350631) (lf 100066027552796)) (node (lf 14161240211) (lf 1876169) (lf 112434528969722038816768052) (lf 737347)) (node (lf 1417379) (lf 114363102445710) (lf 3457327) (lf 16644014200)) (node (lf 11879686285) (lf 66526426882073) (lf 3244397) (lf 11879686285))) (node (node (lf 900812294652502150) (lf 8120639529) (lf 136904835915945) (lf 1597603)) (node (lf 14429659287) (lf 127008023044231) (lf 1121530463204868280) (lf 13825163342)) (node (lf 88858040197222780681601030) (lf 132505178595473) (lf 3350935) (lf 88858040197222780681601030)) (node (lf 1450033) (lf 52233044189211) (lf 3424633) (lf 1450033))) (node (node (lf 918828892453707914) (lf 172626681348122) (lf 68727060930637) (lf 16643981347)) (node (lf 14564139161) (lf 1663051) (lf 1056881) (lf 786522)) (node (lf 3288670247) (lf 7852466261) (lf 3162443) (lf 3288670247)) (node (lf 132503030849681) (lf 6510338139) (lf 85771570872336) (lf 132503030849681))) (node (node (lf 13892706439) (lf 1441222253529727024) (lf 132506789224625) (lf 136351119769646)) (node (lf 1237135) (lf 14027432139) (lf 3162395) (lf 15436914790)) (node (lf 96218878664843) (lf 12617996333166656897046) (lf 3318163) (lf 96218878664843)) (node (lf 4094107701) (lf 827491) (lf 10939990040) (lf 4094107701)))) (node (node (node (lf 2617368583) (lf 101167352135830) (lf 127008761233574) (lf 10469720092)) (node (lf 117108525703317) (lf 1630279) (lf 2039929) (lf 1597541)) (node (lf 1876137) (lf 53331750412361) (lf 3408183) (lf 1876137)) (node (lf 26941189349415) (lf 53332287234073) (lf 3375473) (lf 26941189349415))) (node (node (lf 5033287691) (lf 136901614297269) (lf 9150634525732254580904) (lf 14362632278)) (node (lf 14429642899) (lf 5436416071) (lf 14020102025498824769596) (lf 131955220676686)) (node (lf 96218610196615) (lf 50033618231379) (lf 3473729) (lf 96218610196615)) (node (lf 7583703087) (lf 12765570287955624935450) (lf 3375485) (lf 7583703087))) (node (node (lf 9731956875) (lf 499741) (lf 16175177933) (lf 100067235512366)) (node (lf 6107127827) (lf 12175256454401242972170) (lf 3293443) (lf 16107044954)) (node (lf 7046832169) (lf 14564368595) (lf 3490127) (lf 7046832169)) (node (lf 1080961229026328744) (lf 6376087631) (lf 13087408144) (lf 1080961229026328744))) (node (node (lf 1187857) (lf 811075) (lf 132506722107568) (lf 117659958689846)) (node (lf 1253521) (lf 15906513101) (lf 3522845) (lf 16643981413)) (node (lf 1417261) (lf 119311441748119) (lf 3514795) (lf 1417261)) (node (lf 12416622771) (lf 1876195) (lf 113259898847256) (lf 12416622771))))) (node (node (node (node (lf 1204359) (lf 16443187381) (lf 57731273482279) (lf 126454038577176)) (node (lf 5570207763) (lf 630857) (lf 1666395641519685682) (lf 131953610063926)) (node (lf 811043) (lf 12322848423588720623686) (lf 3309861) (lf 136354877866086)) (node (lf 3288702989) (lf 118761685827734) (lf 3359079) (lf 3288702989))) (node (node (lf 10134610055) (lf 3825655849) (lf 66527500755017) (lf 136349911810076)) (node (lf 47832446984211) (lf 98531217785703672605851654) (lf 13872528070710125199416) (lf 933955)) (node (lf 1368103) (lf 53331750395921) (lf 3326265) (lf 1368103)) (node (lf 97318524510351) (lf 136903762043081) (lf 3424627) (lf 97318524510351))) (node (node (lf 10403045515) (lf 136901614182553) (lf 1941675) (lf 1335397)) (node (lf 118209782145159) (lf 14027399367) (lf 8658067569) (lf 14362083414)) (node (lf 127005875364007) (lf 963886882651390098) (lf 3195205) (lf 127005875364007)) (node (lf 7583703081) (lf 68725718605853) (lf 3383707) (lf 7583703081))) (node (node (lf 11745239183) (lf 8389107757) (lf 62129722499121) (lf 11677679662)) (node (lf 85772310036618) (lf 5436448843) (lf 3514795) (lf 1876064)) (node (lf 15637749927) (lf 16443449557) (lf 3539287) (lf 15637749927)) (node (lf 7717937171) (lf 12987084341976450695248) (lf 126453501706256) (lf 7717937171)))) (node (node (node (lf 1335435) (lf 1396146674501828646) (lf 1612345298024710182) (lf 10201563160)) (node (lf 12013723795) (lf 1745091) (lf 66528306159701) (lf 13826023502)) (node (lf 1859747) (lf 113813078204559) (lf 3244331) (lf 16107143280)) (node (lf 11879686315) (lf 53332287348809) (lf 3211625) (lf 11879686315))) (node (node (lf 13355901063) (lf 3825639449) (lf 108807751488355205353373736) (lf 12214255651)) (node (lf 100615582834835) (lf 127008023109831) (lf 136905574121688) (lf 1015875)) (node (lf 56628540203047) (lf 132505178595533) (lf 3473723) (lf 56628540203047)) (node (lf 96768768688270) (lf 136903761928345) (lf 3342709) (lf 96768768688270))) (node (node (lf 13624369291) (lf 172627352502314) (lf 1663147) (lf 16107462768)) (node (lf 48932092846101) (lf 14564335817) (lf 8658034785) (lf 14362230870)) (node (lf 8486285992611741450374) (lf 5973385299) (lf 3342661) (lf 8486285992611741450374)) (node (lf 132503030849709) (lf 68725718491165) (lf 3506559) (lf 132503030849709))) (node (node (lf 13892706443) (lf 175930450870328) (lf 13577380161132188794928) (lf 126455514972206)) (node (lf 10478164998020038606860) (lf 5436448781) (lf 3277077) (lf 16643981408)) (node (lf 3154485291) (lf 48934106587159) (lf 3490139) (lf 3154485291)) (node (lf 1482805) (lf 13060754226330580041762) (lf 9664692240) (lf 1482805)))) (node (node (node (lf 873787397950750854) (lf 101717107957927) (lf 127558852821190) (lf 13087506460)) (node (lf 14161436819) (lf 1745101) (lf 112434676557187076642734132) (lf 1597530)) (node (lf 1482915) (lf 113813011087502) (lf 3522863) (lf 1482915)) (node (lf 15906250925) (lf 66526963769429) (lf 3309933) (lf 15906250925))) (node (node (lf 1138699) (lf 8120639513) (lf 136905372803273) (lf 13825064995)) (node (lf 100615582834823) (lf 7896134315035445444742) (lf 136904768684216) (lf 13825212494)) (node (lf 88859811084653856798556166) (lf 941365585509941392) (lf 3375425) (lf 88859811084653856798556166)) (node (lf 3288719405) (lf 51133398278219) (lf 3449251) (lf 3288719405))) (node (node (lf 1171471) (lf 1548349) (lf 68727060930605) (lf 16644333688)) (node (lf 7969822186296669536392) (lf 50033081294923) (lf 1056865) (lf 827482)) (node (lf 3825541159) (lf 5973385237) (lf 3342667) (lf 3825541159)) (node (lf 132503030833297) (lf 6510338135) (lf 10939924496) (lf 132503030833297))) (node (node (lf 113811198697607) (lf 581699) (lf 132506990739664) (lf 11677958190)) (node (lf 10335993998) (lf 15906480331) (lf 3293467) (lf 16107044965)) (node (lf 11745468587) (lf 12617996333166656798742) (lf 3375457) (lf 11745468587)) (node (lf 3825639445) (lf 860261) (lf 95667712540696) (lf 3825639445)))) (node (node (node (lf 2617434119) (lf 101167352037526) (lf 1908841) (lf 10469769244)) (node (lf 954862087250813074) (lf 47834058006599) (lf 66528306077753) (lf 1876163)) (node (lf 1482925) (lf 62128917192783) (lf 3424567) (lf 1482925)) (node (lf 1360113478899417126) (lf 66526963769369) (lf 3457393) (lf 1360113478899417126))) (node (node (lf 2885902347) (lf 101717107875993) (lf 9150666052578913616040) (lf 737315)) (node (lf 118209782145171) (lf 5973286983) (lf 14020102025498287898684) (lf 13825359950)) (node (lf 127005338443943) (lf 63227757764691) (lf 3506497) (lf 127005338443943)) (node (lf 62125695688721) (lf 53332555817045) (lf 3391869) (lf 62125695688721))) (node (node (lf 96216999387275) (lf 1024061) (lf 16175177901) (lf 11677491246)) (node (lf 6107127819) (lf 13893214411) (lf 3326211) (lf 933978)) (node (lf 7046897705) (lf 14832804051) (lf 3539279) (lf 7046897705)) (node (lf 1080961228892078224) (lf 6376054863) (lf 113259361976336) (lf 1080961228892078224))) (node (node (lf 10035389090457605734408) (lf 1630403) (lf 1085497268139327664) (lf 12214550582)) (node (lf 10470228112) (lf 14027432077) (lf 3178789) (lf 1015909)) (node (lf 3288703019) (lf 119311441649815) (lf 3539297) (lf 3288703019)) (node (lf 12685058227) (lf 1908965) (lf 117657945423896) (lf 12685058227))))) (node (node (node (node (lf 1335431) (lf 16443220149) (lf 1612345848116297798) (lf 131951596797976)) (node (lf 1812127763) (lf 11953940565911115726914) (lf 1666395090623021106) (lf 12214747190)) (node (lf 1368227) (lf 12322848423588720623630) (lf 3326245) (lf 15436054630)) (node (lf 7315267629) (lf 118211594469526) (lf 3424615) (lf 7315267629))) (node (node (lf 11208351879) (lf 3825655833) (lf 66527500754985) (lf 10469998620)) (node (lf 47832446984199) (lf 118211393167559) (lf 13872528070710125068344) (lf 1597554)) (node (lf 56628003282983) (lf 62128917192777) (lf 3359035) (lf 56628003282983)) (node (lf 97318524477583) (lf 119311441666201) (lf 3539315) (lf 97318524477583))) (node (node (lf 11476787339) (lf 833265998702641304) (lf 15906463915) (lf 15435874339)) (node (lf 7896026202252887867526) (lf 14564270279) (lf 8658067553) (lf 14362124374)) (node (lf 127005338427527) (lf 116562394103954) (lf 3227973) (lf 127005338427527)) (node (lf 7583703057) (lf 68725987057749) (lf 3408255) (lf 7583703057))) (node (node (lf 13892722831) (lf 8389107741) (lf 62129454063665) (lf 11677728814)) (node (lf 1286173) (lf 6241755211) (lf 3547567) (lf 15435874400)) (node (lf 12416589993) (lf 16443482325) (lf 3211609) (lf 12416589993)) (node (lf 100617462112403) (lf 12987084341976450662480) (lf 131951059927056) (lf 100617462112403)))) (node (node (node (lf 1597579) (lf 1396146674501828630) (lf 128108608643271) (lf 10940022812)) (node (lf 14161207443) (lf 1679561) (lf 66528306159669) (lf 14362001475)) (node (lf 10773348927599370633250) (lf 114363102478534) (lf 3359023) (lf 16643981426)) (node (lf 15906218155) (lf 66526963769431) (lf 3309929) (lf 15906218155))) (node (node (lf 13356032135) (lf 8120639541) (lf 136905372803303) (lf 12215148598)) (node (lf 118207768879251) (lf 118211393151111) (lf 136905574121656) (lf 1597564)) (node (lf 56628003266567) (lf 114912858316945) (lf 3506491) (lf 56628003266567)) (node (lf 96768768655502) (lf 977398781112287384) (lf 3252619) (lf 96768768655502))) (node (node (lf 13624500363) (lf 172627352502298) (lf 129757540335786) (lf 933923)) (node (lf 48932092846089) (lf 15638077641) (lf 1056889) (lf 136353804124246)) (node (lf 8486322021408760414342) (lf 7852433491) (lf 3162439) (lf 8486322021408760414342)) (node (lf 97318524493969) (lf 105181121517887267174711324) (lf 3539327) (lf 97318524493969))) (node (node (lf 113811198697611) (lf 175930450870320) (lf 13577380161131920359472) (lf 131953073193006)) (node (lf 8117414155484147122316) (lf 7315628109) (lf 3162391) (lf 1015904)) (node (lf 3154468875) (lf 12617996333166656897094) (lf 3539291) (lf 3154468875)) (node (lf 3825639475) (lf 13060808269526108487714) (lf 85772107743256) (lf 3825639475)))) (node (node (node (lf 1105927) (lf 828762948696850582) (lf 127558852821158) (lf 113260167282716)) (node (lf 10182981059645284720658) (lf 1876181) (lf 136905641074869) (lf 786499)) (node (lf 1417385) (lf 1712209) (lf 3211569) (lf 1417385)) (node (lf 15906349229) (lf 53332287332377) (lf 3342701) (lf 15906349229))) (node (node (lf 1812062219) (lf 94300641405253634983526424) (lf 136905372803241) (lf 13825761358)) (node (lf 118209782161559) (lf 8486430125394151096454) (lf 14020102025498824900700) (lf 13825253454)) (node (lf 88859811120682653817520134) (lf 1080978823225868432) (lf 3408193) (lf 88859811120682653817520134)) (node (lf 3288719401) (lf 12765570287955625001034) (lf 3187075) (lf 3288719401))) (node (node (lf 43431850270727) (lf 499765) (lf 13429734148748914294828) (lf 1015843)) (node (lf 1269787) (lf 50033081278475) (lf 3162371) (lf 1876058)) (node (lf 7046766631) (lf 7852499029) (lf 3359055) (lf 7046766631)) (node (lf 132503030800529) (lf 6510338127) (lf 95667175669776) (lf 132503030800529))) (node (node (lf 13892968591) (lf 614467) (lf 132506990739632) (lf 13087719478)) (node (lf 1286297) (lf 13758980237) (lf 3375389) (lf 16108003440)) (node (lf 11745452171) (lf 12617996332616565440534) (lf 3408225) (lf 11745452171)) (node (lf 7852236853) (lf 893029) (lf 100065759117336) (lf 7852236853)))) (node (node (node (lf 4764917767) (lf 100617260679318) (lf 66528037642343) (lf 126454307012636)) (node (lf 1237015) (lf 56630687948871) (lf 66528305946681) (lf 15436636262)) (node (lf 1876141) (lf 53331750412305) (lf 3473719) (lf 1876141)) (node (lf 1360113478899417102) (lf 103972048106303450790821912) (lf 3482023) (lf 1360113478899417102))) (node (node (lf 5033385995) (lf 136901614297257) (lf 1941731) (lf 1335386)) (node (lf 12282159239) (lf 5973352521) (lf 1056863) (lf 136353267253326)) (node (lf 100616656707719) (lf 63228026216531) (lf 3522881) (lf 100616656707719)) (node (lf 3288702993) (lf 53332555817037) (lf 3416479) (lf 3288702993))) (node (node (lf 113809185431691) (lf 8389107765) (lf 132507057627309) (lf 13087653934)) (node (lf 10404368996933625331722) (lf 113813212455051) (lf 3350935) (lf 16643981402)) (node (lf 11879653543) (lf 16443416787) (lf 3359063) (lf 11879653543)) (node (lf 1466419) (lf 53332555800657) (lf 117657408552976) (lf 1466419))) (node (node (lf 14027202705) (lf 1663171) (lf 64329148424243) (lf 12214599734)) (node (lf 1335331) (lf 15906611405) (lf 3195173) (lf 1876092)) (node (lf 4094009387) (lf 118211661586583) (lf 3162467) (lf 4094009387)) (node (lf 12148170901) (lf 1941733) (lf 10201284632) (lf 12148170901))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x175a38ac3f708b1 0xc1238bc1c70376 0x101a38cc31d07ae 0x102238dc27504f6) (w 0xa62204c101020a 0xb14188471d859a 0x17142c2471f862a 0x1b9c20f86ec8e43)) (q (w 0x1c961ce86048e47 0x181a393c5c50a69 0x1ca638586e9073a 0xcbe034832f0621) (w 0x9c429fc4e70a7d 0x1c1439286e68e57 0x16ce2da85b28e4b 0xe9c14c472d8a72))) (q (q (w 0x1cbe2e2850e874f 0x1302398c41f0945 0x15d2274c4e90b86 0x17142e147338b8a) (w 0x1cde26085750e6b 0x1c842d8473987ce 0x149e2e285268e77 0x15cc282473d8aea)) (q (w 0xa1c39fc10f0a96 0x162627185888e83 0x130439ac7350b61 0x1c9c28747318e62) (w 0x1d0e110821a8a1f 0xc4a21ec1650879 0xbcc38e4745804a 0x166a3a4c3130e8f)))) (q (q (q (w 0x16bc2c9474b8b8a 0x43c22c85010e9b 0x11643a685468e9f 0x15ec2754459850e) (w 0x1d36096819c89d7 0x18823a8c1bb04e1 0x13023a9c6db0786 0x96c31047558b9a)) (q (w 0x1d6619583e68eaf 0x1b0a3adc077035d 0x1b4a3aec3d307aa 0x1d763ae86c507b2) (w 0x11ba3a4c7490629 0x9c41f384a18942 0x1d7e29a85750b36 0x1d8636182ad0db1))) (q (q (w 0x8323b1c0c301e9 0x104421d47658452 0xb7c18747678592 0x9741354769865a) (w 0x11ec17d847684d7 0x1db601080328ed7 0x1dbe16282cd0709 0xa622c2c74b0b09)) (q (w 0x1d2e16282b7065a 0x11da3b8c5270a69 0x51420b4773885e 0x16f42df85768eeb) (w 0x1a4431d80148eef 0x15e62bd85788c77 0x1de61f286918a7a 0x156a2acc59f0ab1))))) (q (q (q (q (w 0x138428e455b8af6 0x16f42df853689c3 0x15a62e285688a3b 0x1394297459f8aea) (w 0x1dee2df852889cb 0x1bba272c4e50ad9 0x18fc00a477d8992 0x15a42dd463f8d2a)) (q (w 0x196435780148eff 0x190c34c80148f03 0x13b42cc85028c87 0xc3a04bc097021e) (w 0x172426044ed855a 0xe9e1d183a68a07 0x172633280770d65 0x1e0e31f806d0d65))) (q (q (w 0x684289c4e30a25 0x1b435a453b8a76 0x1dc33347858c86 0xf4c36b47878d6a) (w 0xf4c37047898dca 0x171428c478b8dde 0x1e3639684a68a33 0x8443c7c5190a69)) (q (w 0x15862da85608f23 0x522afc5c50abd 0x1452317c6770c5e 0x51410f451589ce) (w 0x19ec1c786888f27 0x157c2ba47958cfe 0x1e662df85bc8f2f 0x1bb23cdc3a90961)))) (q (q (q (w 0x1e7e33f879d8452 0x43c29185b909fd 0x1e8603b81ac8a47 0x48a3d1c543050d) (w 0x141a32cc6ff0cb2 0x1cfa26fc10f09be 0x18fa283c28703ea 0x9ba37fc64307a6)) (q (w 0x42c10f473f8d22 0x1ac07a47a5820e 0x9f414083868f4f 0x1eae03b80f48f53) (w 0x84c127877b0a35 0x15d42e285568f5b 0x15ae2df856a8aaf 0x1ebe09e84310831))) (q (q (w 0x6c23d8c27d0571 0x96c31347b3828a 0x1c9c2e147b584ba 0x99c393c4c104de) (w 0x1ee612d86228f6f 0x1eee30882670ce9 0x1ef613e82830835 0x8da3dfc41f0815)) (q (w 0x52291c6fb0a46 0x52315c62b0cbe 0x1e963d4865f8f4a 0x18de34686370029) (w 0xe0a3e0c74b08f5 0xe8e1d187c38686 0x10ea0a6c1070299 0x1f1623c8477059e)))))) (q (q (q (q (q (w 0x17323e3c20103d1 0x100425745cd8af6 0xb4423d47c987fa 0x138c2ce47cb859a) (w 0x198c1c7867289c7 0x1bbc1e286d28b3b 0xbec23047cd8c3a 0xa5419b47cf87fe)) (q (w 0x6e413847d18522 0x6e429d82708fa7 0x16d42d2453b897e 0x16862e285a08b4b) (w 0x9b23eac16703b1 0x166a3ebc4bb0a3a 0x16fc28d47d98b42 0x16c4254451b8b46))) (q (q (w 0x1cf639e83e88fb7 0x1f7635a83db0da5 0x13f43efc5b709ad 0x168a3f0c10f0002) (w 0x146c10945a38b7e 0x143c137451b8906 0x12fc0dc825d033e 0x85e0ef82168a1f)) (q (w 0x135e26c84d70001 0xc4a26cc2c50f61 0x122c24247e3805a 0xc5426c83108fcb) (w 0x89c114860a89b3 0x1dc63b882508fcf 0x1f741e983d70d65 0x1fa619882988fbb)))) (q (q (q (w 0x14c23f5c1e304a5 0x27c07a44e789ce 0x1fb6096840c8a63 0xfc608683fb07e1) (w 0x93c3f7c5270b75 0x1f3430e82610976 0x12fc0f1864301c2 0x9423f8c0d70dde)) (q (w 0x8a413847f382d6 0xcac0de846e8feb 0x1fe607b861a8fef 0x121a3fdc1e3090d) (w 0x1e3c10747d98fb2 0x57c0d6478f84da 0x1ffe0f1824e8ffb 0x932400c3310625))) (q (q (w 0xf4c3c1480389ce 0x1f7418080730f0a 0x201e2288474900b 0x1b62404c1b308f5) (w 0x154a405c6e707a6 0x1dc31545538b6e 0x6e42f3480d80e6 0x6640dd880f8cde)) (q (w 0x1c5e38b880e9023 0x86a2c3c5b50b0d 0xc522dac14d02c2 0x114188480f855a) (w 0x20561b182989027 0x77240bc0770621 0xabc1c34819823a 0x207608b82489037))))) (q (q (q (q (w 0x12b425a82050931 0x11bc2c2840a903f 0x5dc0d84585897e 0x208e03b83149043) (w 0x522dac5b5043d 0x150a2f9c5f90be6 0x150e14380010fbe 0x207a088c1110029)) (q (w 0x17d22fcc4ad0802 0xf8a32dc65b044e 0xfc239fc4d50e7e 0x79c10d47df8826) (w 0x130439a84a6904b 0xf8a39ac48b094f 0x15ac2e348278e6e 0xf0426083b71053))) (q (q (w 0x150a415c3d3098e 0x1062416c2d505ae 0x9b2417c2cf058a 0xca3c6c4cf0f1a) (w 0x11ea011c0230596 0x1e5c1f34033885e 0xcec2a142cb86ea 0x107423d433b8682)) (q (w 0x9c425481b30683 0xab41c34543846a 0x1ff63fe81b09063 0xf8a409c04d1025) (w 0x15522cfc3b90b3e 0x416c84dd0a66 0x20ce18e84688aab 0x20d60a08431082d)))) (q (q (q (w 0x158a41bc31b07cd 0xf8a2e6c4c10b9a 0x20e62de85bf0aee 0x209a41dc5c70981) (w 0xf04413483d8796 0x16f42df85c6907f 0x171e25b85bd8982 0x12f22a6c54d050d)) (q (w 0xc5c1f2451d8a3a 0x17142ba83e49083 0xf822e2c4c10b86 0x158a2e1c5c30e66) (w 0x139c2e745638af6 0x12f2129c4c104a6 0x98412787338fde 0x14862a085208fdf))) (q (q (w 0x210e260820f0b9e 0x21161c0802d0705 0x211e1888029061d 0xe02424c261049d) (w 0xf92425c845056e 0x211c15c484d863a 0x3e430842b9861e 0x86c015814c908f)) (q (w 0x59c10e484f8432 0x214e047821a90a3 0xf8a2a3c547050d 0xbc15a48558aea) (w 0x106a42bc415082e 0x20ea21ec415087a 0x944294c5290b7e 0x16fe21784ac84a3))))))) (q (q (q (q (q (q (w 0xae242cc0270625 0x122425d485b85ba 0xe1c05b83b090bb 0x152c143485f8702) (w 0x21860c384588a97 0x10b2431c389104d 0x55e203840d02ae 0x15b2216c5c30981)) (q (w 0x19c19b456d8af6 0x14a6294824e866f 0x170e26088290771 0x128a38cc29f0e31) (w 0xab41c04829883a 0x219e217847490cb 0xc22434c2350f19 0x89c138486b8536))) (q (q (w 0xfc614183f090db 0x1f7a0b1c1630ed9 0x42c0f4476d84fa 0x52e083814a83d3) (w 0xd120a8c10702a1 0x100424c43458502 0xad613e82b48933 0x5e21a3c281068d)) (q (w 0x9fc17141798212 0xd26140834885c7 0x7aa0a7c107029d 0xff43b341eb8216) (w 0xade13e82b68ecf 0x10e23a3c27f0e8d 0xffc230443987fa 0x10ee1fe843a88c3)))) (q (q (q (w 0x20323e3c10b0f8d 0x40c0b847df80da 0x10a61fa842882e3 0xb6216dc27705b5) (w 0xfd421542d984ee 0x12561fc84948857 0x4ca249c3f90925 0xfdc22b41338202)) (q (w 0x4de080813688af 0xa9209ac1010269 0x4141f642a584ea 0xfbe08283ee87db) (w 0x2082057c0af0745 0x13443ac43a380d6 0x1d2e13e874a8eb3 0x1552291c6530a45))) (q (q (w 0xf54165455584ee 0x203613b882c8597 0xcea410c3d3107d 0xf4c2cf433b84f2) (w 0x1f0613e87c08b3f 0x1d7a3dbc4c90f6d 0x136c000475f899e 0x626e800089b7)) (q (w 0x43a26ec4fd021d 0x140408744fd89fe 0x43e282810e89ff 0xa1a280c545050d) (w 0x173c26042878a92 0x13062e584c08a0b 0x13c227cc57b09f1 0x150427d44f18a82))))) (q (q (q (q (w 0x15062db857e89f7 0x13ba2a2c5b70a9d 0x16dc27944ef8b6e 0x14262db850889e7) (w 0x140227ec5b909f9 0x16bc27f45018b72 0x151e2d7854689ff 0x13d2143c599050d)) (q (w 0x15cc26d44f58ae6 0x15262b9854a89b7 0x1492285c5330a15 0x14cc00045258a66) (w 0x41e08380148003 0x5208ac1150029 0x3fc00a410d821a 0x426084801481ff))) (q (q (w 0x52085c10b0029 0x191400a41138226 0x152e32480148a67 0x522a7c6510029) (w 0x183c00a45738c9a 0x15fe32a80148af7 0x48a00ac5d50029 0x340914007800e)) (q (w 0x460088122801b 0xfb2091c6330245 0x9ec1f743ed84f6 0xfb61f983ec87df) (w 0x1d9a1f7c3f307dd 0xa0c086459982ca 0x3fe31880fe821b 0x48a299c69b0a65)))) (q (q (q (w 0x1a7c2a541238d3a 0x153e353854e8a97 0x15ea2b9c6a30ae5 0x1aac2bf457b8c2a) (w 0x562ed80148aff 0x2082135c4c904d5 0xa6c18745af898e 0x16e606c88488b6f)) (q (w 0x172e00680070215 0x1d022e7c25b04d9 0x16d2212c425084e 0x14d2213c005011e) (w 0x14fc13745d589d2 0x99613284de8c1f 0x36425e877f0775 0x9c230ac261078a))) (q (q (w 0x147413746318baa 0x18ce04783448a3b 0x12a2322c0010b05 0x392324c2710e5a) (w 0x6cc307464d800a 0x183e22884790ade 0x1472328c1df0e85 0x11d423d84510366)) (q (w 0x1e6425d451d885e 0x15c15083088cab 0xa863bf83b880af 0x6cc25e845108f1) (w 0x1a6e41d87b70f32 0x98406c82a10975 0x195632a883a8543 0x12400187b10625)))))) (q (q (q (q (q (w 0x16e423f83b88d3b 0x1dec2b5847f8976 0x984274883b0b76 0x28c1b9469f81b2) (w 0x1cb601381068d4f 0x62422b85490b29 0x13f42c684288e87 0x163632283ec8853)) (q (w 0xa823b3c0490c55 0x114c3a042a1878a 0xce41c1445388aa 0x1dfe22e847688ab) (w 0x11fa3dbc25d0e4d 0x109a23fc3c501b2 0x2cc1c14427812a 0xe0404783469043))) (q (q (w 0x62422b482d870a 0x115a41fc4b70976 0x27c1c144578b26 0x212605b83848b27) (w 0x21be17482e70609 0xc1401d80190001 0x15c41e748718612 0xc7439c43cf8a8e)) (q (w 0xc1401d82da8a8f 0xc741f3403b8612 0x11bc177886085b7 0x1642234c41f08d2) (w 0x20e425d457189be 0x15242ca883e8b23 0x106c1648416907f 0x21ce048821a90c3)))) (q (q (q (w 0x21d60e2823304d5 0x20b243bc29f06dd 0x9b243cc2910556 0xce4242487b84ba) (w 0x88424484ae90fb 0x14fc3cc826d0976 0xc5c1f2857d0aee 0x14340b8451d8a3a)) (q (w 0x10bc28e417189fe 0xec2a987a28a1b 0x19d43dd869a8077 0x211a28ec0f90c22) (w 0x147418f85d70796 0xc7433783170cea 0x137a28ec31f0bae 0x15340ac81bf045a))) (q (q (w 0x9741cd826f04da 0x3e407b85d70bea 0xf2c1e383c90c22 0x14fc28e83e507ce) (w 0x19a43aa85050af2 0x19d433386290cba 0x1054017814a8a3b 0x7ec0f44577882e)) (q (w 0x5242ebc21f043a 0xe941c245f5817e 0xe2425842ab8556 0x9b441382210d37) (w 0x211e05d862a8f77 0x21aa43fc8450706 0x21ae07a838500aa 0xa623a3c35b0e8d))))) (q (q (q (q (w 0xe8414c4881886a 0xb1c42b4883874a 0xeac14c4885882a 0xd9c40f43ad875a) (w 0x1c721b3c42f0b7e 0x207a38ec36305f2 0x9ba443c291086a 0x88410b488984ba)) (q (w 0xa44167881e842f 0x223611f84b49117 0x20320ecc18d03b1 0xcfc43b488f814a) (w 0x15d41f1866690ef 0x21da448c38909d2 0x97428645cd8b9a 0x21de12084b08a1b))) (q (q (w 0xf8425b8317100d 0x201e1e085750b76 0x9b2229c42308a5 0xb4c2db489384c6) (w 0x11fe130847e8b6f 0x15a41b785b7076d 0xa622dbc8550abe 0xab420a485588b6)) (q (w 0x154414282a4912b 0xfc04380010aaa 0xdbc1db83b9003e 0x157c2b4828586e6) (w 0x1f0a1f0c3e10aea 0xce443f45518176 0x87c32d887a8aab 0x2ec1c1809501ee)))) (q (q (q (w 0x19b420581250fbe 0xc3c18884ed0536 0x20aa32dc51d0cc2 0x196c16982e10aaa) (w 0x19842aac69f0c22 0x161c27485350a3a 0x19c420e86118a06 0x125e24b84b08cb7)) (q (w 0x7260e484fd0a2d 0x13f615787450709 0x114a28bc65b0ce9 0x16bc308825f0586) (w 0x19bc314865d0cd2 0x2194336834b08ea 0x207c1af851d0cc2 0x12dc22884bb0cd6))) (q (q (w 0x122433884e90b76 0x97e33a8517095a 0x17121a5c35f0531 0x199c448825f062e) (w 0x18c02f862a84bf 0x1e8c2a982d880bf 0x18c17283e480c7 0x147401f865d0cd2)) (q (w 0x13a42ba838b071a 0x15b41db83b9104e 0x198c338833f0eaa 0x1a9a01fc66704be) (w 0x71426f40638722 0xfe01f866484bf 0x13b427e87670625 0x9442342d9855a)))))))) (q (q (q (q (q (q (q (w 0x15a41db8339070e 0xb4c17083e30aea 0x198415684ed0626 0xa92229c3890a3a) (w 0xa961b9836f003e 0x198c27ec33f0b6d 0x1984333838908a6 0xe12229c6710a3a)) (q (w 0x219415682d9011e 0x198c2ce84fc85b3 0xfc333845305b2 0xb66338851d0cc2) (w 0x10b2142c33f0509 0xc52216c3170712 0x1f441a1805f0892 0xab443c882d087a))) (q (q (w 0xf8202fc66b10ca 0x17c331859d067e 0x100c16c8317085a 0x147433086290cba) (w 0x19c4332803f0cce 0x19842aa867480bf 0x14fc28185870a3a 0x15e442086710a0a)) (q (w 0x167441342d98eaa 0x19b420f886305b2 0x19cc333866f00be 0x201a02fc665007e) (w 0x140c27485b31052 0x20fc17583e485b3 0x1e641cc8395096e 0x1d5441d82d90af2)))) (q (q (q (w 0x122c231865d0cd2 0xa9c41642d98cea 0xb6433943e18522 0x199c02f86650ce2) (w 0x122c25d403f807e 0x97e0e0825e80bf 0xd4c2a485ab0925 0xb8418842d983ee)) (q (w 0x12f416c84b686a7 0x13b417a847485b3 0xc3a216c32d085e 0xcb43f4443d85ba) (w 0xa3e147885a8893 0xa12229c16708f5 0xf8c2ba855f0ad2 0x13b61c783e6850b))) (q (q (w 0x1e3a158c2b10629 0x199227ec25d03c6 0xfc33386750782 0x145e0338312807f) (w 0x20c228ec35b068d 0x12d22a9c0930116 0xa622aac433048a 0xbd4187459d85f6)) (q (w 0x12a4233827085eb 0x15e42d9853507ce 0x16de3aa850309d2 0xdba308c33f06e5) (w 0x122c3c6436f867e 0xee2315c25d0c53 0xbfc23a465b81b2 0x135401f42ff8532))))) (q (q (q (q (w 0x10bc20a403f8cce 0x19861b284988cbb 0x12ba103c207095d 0x98425e46698932) (w 0xac04781068cd7 0x19be15783848cdb 0x25a33ac0f90bb1 0x3341aa81f5010a)) (q (w 0x3ac1dc8159030a 0x15a4136826f01da 0x15f42ba853f09f6 0xd54283408584b6) (w 0x3ac0ac818505da 0x384317409781da 0x61611a8688819b 0x22220fac0b30bed))) (q (q (w 0x7d21aac3c10ef2 0x7d63448795073a 0x1d2227dc5d504d5 0x206c157838506b6) (w 0x33607180cc8a0f 0x209a34fc0f90c25 0x8bc44946a7873a 0x6d40db84dc8e8b)) (q (w 0x9743b888888ecf 0x95c116826c8ef3 0x6d40db810e8f1b 0x1e5616e832e8f1f) (w 0x6b22cfc3c30b3d 0x11c40d647df83a6 0x207e0e681ac900f 0x6c2414c06f0629)))) (q (q (q (w 0x5dc416c7fd029e 0x21060e981ae907f 0x11e2423c13d082d 0x8d4314485b888a) (w 0x21fe03b831290c7 0x1922319c35b0c65 0x102a324c1bb083e 0x8d420f84a90e76)) (q (w 0x1cee0b2814e8953 0x1802448c13d0355 0x224e113879f0752 0x83a44bc4890965) (w 0x11cc0d6489983c6 0x227603b87dc9137 0x9c244fc77104dd 0x14741c247918f22))) (q (q (w 0x190a450c2af1036 0x23408548a38182 0x229e060875c914b 0xcbe069832f01f9) (w 0x12ba454c24101f9 0x1c8c454821b0f8e 0x6cc37484390b0a 0x1db4238844e9157)) (q (w 0xa6c09283171156 0xab40a7880b00fe 0x1dbc41181ad0ffa 0x204c026804b0746) (w 0x1f74001800b01c6 0x22ae44e80f50eba 0x1ba444184a90dd9 0x180407e81d30f2a)))))) (q (q (q (q (q (w 0xe0c14d838901a6 0x202c416821b070e 0x154c07080910126 0x1a6437284bf020e) (w 0x22ac07a875d0fba 0x22b644e81ad024a 0xc4c3a3c7470709 0xabc40d8823115f)) (q (w 0xccc25486e8855f 0x180437680fd097e 0xa6c09280af0742 0x1c8c2c2481b8712) (w 0x178c07e81c70752 0x1d2c14c86e90f2a 0x38409283171036 0xa6c1c185531016))) (q (q (w 0x41c0498387054e 0x1a6445586e5055e 0x1d743ee889d01ea 0x206e22683108e47) (w 0x1d7415788ad0e46 0x1c8e372889d0fba 0x6cc0b587790f15 0x35c39181af0362)) (q (w 0x1c8e44e84bf01ea 0x1d7405d83a30c85 0x1bba3bcc723114e 0x14d4136889d84ba) (w 0x12fc11382110a32 0x19fc0598601013e 0x494391875d0186 0xb1c15b47238ef2)))) (q (q (q (w 0x229e1c383830ef3 0x8723f0c17f0fc1 0x41c0d848ab828a 0x9fc41148ad8212) (w 0x30415748b184fa 0x8ec36f42af80ee 0x72c36d80110952 0x34c07e85ff03a6)) (q (w 0x20b40d681250436 0xe2422681b10ffa 0x202c1c383830536 0x154c07080910126) (w 0x3d425f804d0c7e 0xf5436182af00ee 0x1f7439183d30dae 0x1fc06980fc9167))) (q (q (w 0x22d641681ad0436 0x3f425483330db5 0x1d8414d8817097e 0xe2407088b31046) (w 0x1dc07a80930706 0x17fc1ea86c30fba 0x220c36f872307a6 0x86c09280d3065e)) (q (w 0x24c1c188b1043e 0x18fc07a80e10122 0xf5436182af1166 0x1dc39183d30dae) (w 0xf2c39e432f8fba 0x19f436e878b0fd6 0x12fc45a816b065e 0xc5c41182ad01ae))))) (q (q (q (q (w 0x186c04888b3102e 0x24c1c1838901c2 0x3d436b82af0c7e 0xf4c36187dd00ee) (w 0x3f2197c72307aa 0x107c2c244a980fe 0xea419686df0db6 0xa6c45884a9074e)) (q (w 0x208c07183170ec2 0xf4c36b83d50d86 0x6cc0d881250e46 0x3d4197804b035a) (w 0x1f7403b88b3102e 0x7fc06a80fc874f 0x38c005821503d2 0xc4156882d0362))) (q (q (w 0xa9c40b81ad00fe 0x1b5c15788b31046 0x3d4197804b0ffa 0x1b0c1d387dd00ee) (w 0xc639183d507a6 0x734205841f0db5 0x8e429a800d0e42 0x22a407e86df04e2)) (q (w 0x1fc018821b0442 0x20b40d681250366 0x38c02581b10ffa 0xa6c3b082ad065e) (w 0x3d44598823102e 0x1b0c1578077097e 0x1c8c1e986d707aa 0x30c41f40318fba)))) (q (q (q (w 0xabc05d863f00ee 0x1b0c01887dd0dae 0x1fe39183d507a6 0x4940ffc2270f21) (w 0xab4411804f0362 0x1dc25f81b300fe 0x19f405985ff013e 0xc405d863f0186)) (q (w 0x1b5c1ea86c3055e 0x1fe3ee872307a6 0x1dc10ac1770359 0x1b5c157863f00fe) (w 0x1b0c01880bb0fba 0xc639183d507a6 0x1fe06080bb0c7d 0x105420d81650295))) (q (q (w 0x78c32283ee8297 0x10340b780190112 0x6740d08211041a 0x14d439785190e42) (w 0x22609684bf04e2 0x8e612781e30dd5 0x222157c8930cfd 0x178a044c2270372)) (q (w 0x6ec0dc86e90666 0xe9e156841a865f 0x11443c583cb0fdd 0x12a625f81e3089e) (w 0x4640b081e90435 0x19f42c2c5d7029a 0xc5415683f10952 0x186c026804b01ae))))))) (q (q (q (q (q (q (w 0x3c437f83d301c6 0x12a61e986dd0062 0x191601881bb0ccd 0x19fc22887330471) (w 0x9841f88585089e 0xc425f878b0f9a 0x13402580f101ae 0x203c37f80e30c3a)) (q (w 0x8e637f804d0952 0x180407580cb0419 0x14ac1d484f909c2 0x16e43d686ed0a5e) (w 0x1bac3f881e30916 0xe0c06b83c504c2 0x199c09686d301e2 0x187433f86ef0062))) (q (q (w 0x3c401885b51016 0xb040ae87408197 0x7e41ac82ed0316 0xfa410684bb097a) (w 0x16ec20580eb01da 0x162427c857909c2 0x14b4297852b0a4e 0x98436e81e3049e)) (q (w 0x35c25f878b0796 0x4b4349863d0daa 0x19f401883d30cca 0xe2406583d30c36) (w 0x16d41c383830536 0x38404880931016 0xc411c800b0aa6 0x1e2428340cb81e2)))) (q (q (q (w 0x32e07880cb0f52 0x12fc3c840eb81ea 0x1d8c33f812d0c8a 0x27c01886670196) (w 0x19fc0598601044e 0x32c07a80cb0ec6 0x3c61f8844e81db 0x6ec2ff812d03fd)) (q (w 0xf4c01884bf0cca 0x3d4059809f01da 0xf4c33e418b8196 0x1d8c0c580ed03f3) (w 0x168c24240ed8196 0x178c1e985e08317 0x18041e985fe83ff 0x199c1e986648473))) (q (q (w 0xd660f1820c85db 0xfec1fe88950de5 0x12a60dd886c87d3 0x30405d82e10dfd) (w 0x14ae076880b101e 0xbb20fcc1f90cfd 0x1d1c41842ed8062 0xab440783130a56)) (q (w 0x3b607683e91016 0xab440788af1061 0xd6c1bc87488a57 0x1ba41e986da86f3) (w 0x1bac1e986dc8a5b 0x1e741e986de8aa7 0xc4c3b487e88c8b 0xb7c1884665801e))))) (q (q (q (q (w 0xab4153874b0532 0x84216fc00f0cca 0x102c2c58521044e 0xa6c156880b025a) (w 0xbb4065876303f2 0x3ac0598239013e 0xb8418a4665883a 0x2ec37f86650ccf)) (q (w 0x1912332c0eb0182 0x8ae110822b096a 0x191636f83d30dd9 0xc44199808903fd) (w 0x9ec08282ed05c2 0x147c2c4840d0113 0x202c14d812d0422 0xbb41af88650702))) (q (q (w 0x2ec37f82df013e 0x8ac3c480ed0a5a 0x30405982390cca 0x32c3b181f901d6) (w 0x154c245878a820b 0x202c15684188457 0xb7e1768125025a 0x146a28fc2e1101d)) (q (w 0xc540f1829b0112 0x202c170822b0aa6 0x12b432282df0a3e 0x1d8c0fc8665020a) (w 0x2cc11c809f0196 0x3ac06080bb0dfe 0x199a044c0ed0a5a 0x2ec37f808906fa)))) (q (q (q (w 0xe12044c0eb0182 0x1f72065c2d10592 0xa43bc40898112 0x175a075c3870706) (w 0x106a076c585004e 0x1292014c0270052 0x201404441058916 0x8e61d883828457)) (q (w 0x14b419682f508f1 0xb4617681b3037a 0xb4429687cb0531 0x1e243d481b3037a) (w 0x1f7403381ff05da 0x3cc1c2838706b6 0x14d444442d18112 0x4b416881a10e5e))) (q (q (w 0xe1c04a85b503f2 0x3cc02a8031097e 0x1f74176822b00e6 0xb7e3c5880b0112) (w 0x14d417ac1b91111 0x7fc17684bf0e5e 0x1f74044878b00ce 0xecc34984da86fb)) (q (w 0xfe4248824f021e 0x16d425c84bd03be 0x149c3cc81f908a2 0x4b40978127089e) (w 0x5bc0b685350a6e 0xbd40d0810302d6 0xdf40dc850f04ba 0xfc42a982df061a)))))) (q (q (q (q (q (w 0xbb40ff880b0f16 0xc425f822b0106 0x1cc03380f300aa 0x11ba093c0890fba) (w 0x7e429681e30fb2 0xb442a98317065a 0xa6404a843d043e 0xfac086841d0196)) (q (w 0xfa41c2833906b6 0xab4418841b0832 0x1ea425f81270806 0x1f74039806d01e6) (w 0xab416841278112 0xfac3fd412f8fba 0xab4018820b0296 0x1cc41885530672))) (q (q (w 0x14442d180f30fba 0x49c092812f0342 0x4be044805505da 0x7e410d82210a75) (w 0x1544188095025e 0x1b40938107024a 0xbb407987a900e6 0x2243ee806703fe)) (q (w 0xa543348644825f 0x11ec2968461083e 0x202c092840b089e 0x57c0b2816103ce) (w 0xfc40a6811702f2 0xe1c186830b0536 0x4bc0a885b5012a 0x1b409381070062)))) (q (q (q (w 0x1f7407987a900e6 0x11ec29641618112 0x162c28a81a1037a 0x2541c3830b02c2) (w 0x5342da816502be 0xbb40ff812f02a2 0x49403380550062 0x1cc0368127020e)) (q (w 0x22407987a90fba 0x2fc05c863a8063 0xc00580c68113 0x49e04480f4818f) (w 0x87410c80bf1149 0x54609686e6825f 0x105a0b0c2a91001 0xc43ae4179885e))) (q (q (w 0x6f618b83408063 0x1ec20fcc7cb10a9 0x10d423a41ff8592 0xaa614f83088457) (w 0x19fa168c32108dd 0x134416d415182a2 0xb7e268883285b7 0xbb612e88030a09)) (q (w 0x6b40d580450e59 0x1ac03881148617 0xd060698820861b 0xd121bec8610569) (w 0x5d40d843b386ba 0xc7c19586ba8833 0xf041e186268923 0x3ac0a28078897f))))) (q (q (q (q (w 0x18941ce85ee81d7 0x1b7c1ce85fe8a1f 0x146e065843a8a23 0x3f228fc0c30f49) (w 0x1e407a452d81de 0x186c1e586e080f3 0x109438344bf897e 0xfd4245848f0cae)) (q (w 0xb5c16a833a891f 0x12fe25f87cc85af 0xa60148147035d 0xae012802b035d) (w 0x11aa29dc2950669 0x103c1c04553883e 0x162e26a8826881f 0xf0c2c545a38062))) (q (q (w 0x186e0d9872a8b17 0x1df2322c433082d 0x89c318466589aa 0xe4c300466789aa) (w 0xe443764393871e 0x17f2334c3930c16 0x7a2379c6c5073a 0x10e237fc201012a)) (q (w 0x1b3a390c2cf1136 0x1ac2391c6690de6 0x862395c5fb0722 0x1e9431d472d8402) (w 0xe04164884a8e5f 0x18241c886ea8593 0x11e02381aa8e67 0x87410c808d03d1)))) (q (q (q (w 0x11e02381ae8e7b 0x12d4257836503f1 0x5a40b281ae83f3 0x7fc390831282cb) (w 0xff41d784ac82d3 0x7fe1498401052e 0x1006342831d0cf1 0x19b23a3c04300a5)) (q (w 0xdec319466d8502 0x226061808886f7 0x22221c9c3930de5 0x442e546338992) (w 0x8ae198822a8b97 0x184202fc4c300bd 0x5d440f433187b2 0x1bce1d288788c23))) (q (q (w 0x1d123a4c293110d 0x1d8c09347458986 0x1d76268884c824f 0x17d23b0c4d504d9) (w 0xf6c2e645f5800a 0xde6140837887b7 0x1cd22e6c4cb0e61 0x13243eb47318986)) (q (w 0xd561e983548e6b 0x1092283c0090a0d 0x1234247442587ea 0x3ae01380ea891b) (w 0x150a16dc3d705b5 0xf4c142448f899e 0x150e09185ca850b 0xdba031c3d500c5))))))))) (q (q (q (q (q (q (q (q (w 0xe941f0436f87b2 0xf861eb875c87b3 0x12a217ac4c905e9 0x13541aa44a989a6) (w 0x172e26487b686ab 0x1922176c4c905d9 0x1ff40b4464989a6 0x11a6265846882d3)) (q (w 0x212286c4d50a19 0x96c393408581b2 0xc7c02c83088ebb 0x175a3b4c3d5053e) (w 0xc32647798286 0xbc208873a8c9b 0x1b0418f85ec8823 0x174c18f86168efb))) (q (q (w 0x1e2e05c88248f13 0x86a3bfc41d0efd 0x140a641fd83fa 0x11da3c8c73d03d2) (w 0x1c1a1fec3fd07fe 0xe123cec6c1053e 0x4e43e247a5856e 0x12c18547ad828a)) (q (w 0x1ec63c580108617 0x1ede383841f0e25 0x10aa3e2c0690625 0x10bc257442b8ae2) (w 0x30c07687628ae3 0x58603981608f97 0x1f360978143020d 0x1f5e05c80bf1159)))) (q (q (q (w 0x1f662f183210d69 0x86a3eec1e70431 0x1c3a3f4c4af0402 0x22b23f5c703083e) (w 0xdf420d47ef8022 0x1fc605c887286fb 0x1fee00182e109b1 0x1f343eb87f10f55)) (q (w 0x3d2400c8b100ee 0x2243d448038172 0x1b42044c0090c76 0x6aa402c6cd0916) (w 0x1a4040480b82ea 0x209605b821a9043 0x432240c33f0901 0xfec003800d0022))) (q (q (w 0x20b6008810687f7 0x1c22419c35f0931 0x822425c70d0916 0x1a22104c36106be) (w 0x1d4158484d8916 0xb6016821c8563 0x205242ac25f0a99 0xe0c1c387a9058e)) (q (w 0xb3c16684b4902b 0x218605e821a859f 0x16f626185bd00bd 0x198625786610969) (w 0x21b605c80bf0be5 0x21ce00880070211 0x6aa2bbc42f0aed 0x1a9a43cc12502d6))))) (q (q (q (q (w 0xc43758609099a 0x190c1e1863e8d4f 0x133439c48878af6 0x67401c87e09113) (w 0x8d432440398342 0x1f860dd826e8c93 0x1a6a0f0c1e10425 0x132427d469b8912)) (q (w 0x18c6114863089f7 0x2072449c0650fbd 0xf1c2a4481d823a 0x22a611a87609137) (w 0x1532132c26304c9 0x20da457c3c9078e 0xf2444d48378732 0x22ce05a821c9137))) (q (q (w 0x4da45ac2c10945 0x6e0ce819f0036 0x6a09ac01d0269 0x116200dc4dd0a12) (w 0xf041f2413785de 0x22de03781ac88b3 0x6ba45cc3cb0c31 0x191245dc0750286)) (q (w 0x13fc22b413d827a 0x13fe2d6849288af 0x1712168c1c705a1 0x1b1430c83cb063e) (w 0x1942ef803101ee 0x6cc0d646198d62 0x191617685cb02d6 0x14d4358c03109d1)))) (q (q (q (w 0x132445fc26d117b 0xc427d48c184ba 0x4940b581ab0366 0x14642938359049a) (w 0x974264826d0a6a 0x186227dc6cd03c6 0x17f4018864500ee 0x78c26484fb044e)) (q (w 0x116227dc67b0d9a 0x1cea22cc4c50656 0xf0c32d44c5804e 0xd3e1a784948c33) (w 0x21f2284c50909b9 0xc428246458912 0x1cee11388be8cb7 0x6cc43ec8bd04e1))) (q (q (w 0x13ee27d86d0917b 0x230e29a85270ffd 0x172a462c3c30b89 0x3ec2fe48c78376) (w 0xbd413685df044e 0x1324282853f04ba 0x141429f87ba8bfb 0x19ec01885fc8f77)) (q (w 0x13ee36884fb0cc6 0x121a2fec3c10975 0x16b41f68483069e 0xd3e26e84df0a82) (w 0x1cd22a0c16d0339 0x1c8c314466384ba 0x3dc45c46298d9e 0x201431486c50cc6)))))) (q (q (q (q (q (w 0x1b3c368825d0d9a 0xe6445a87388c53 0x12e40c384df115e 0x13a42e585b10b76) (w 0x1a3c12e84d50b7a 0x1b1401886390d8e 0x8bc40286cd0d9e 0x1b4436786290466)) (q (w 0x14042b3839e8c53 0x11ec22f8880873f 0xc42e5445f88f2 0x135442e87ba8a03) (w 0x18e601887268acf 0x864023802b1149 0x159a015c1451156 0x97426a84e90b76))) (q (q (w 0xc436286c30782 0x18ea2b3c6290da2 0x6ec39340ad815a 0x198e09c873c8c53) (w 0x1b7a0fcc1f908ed 0x1fd233dc7130782 0xc7c35f46c38372 0x1b161f183e5071e)) (q (w 0x1e3c2a482eb0979 0x70c13847bb8446 0x1ff23fac2250387 0x6443b947fd80de) (w 0xc6c1654191832e 0x6c20cbc29d071a 0xe3c2f5429d80ea 0x13b2362c6c507c6)))) (q (q (q (w 0x13b2402c6250f12 0x20141e587130efa 0xc742f344ed8d8a 0x1792248c4910bba) (w 0xc7c35946c5863e 0xf8c1f383c1100b 0x19561e0865490bb 0xccc21b81d708f5)) (q (w 0x72e0e581ac83af 0x6163f381850bed 0x6ba440c31f0bc1 0x21ca0e7c1cf0272) (w 0x1762439c123001a 0x6e445ac5eb0452 0x86245cc26f04da 0xf042f048c9820e))) (q (q (w 0xbe419a48cb8bda 0xfe41fa84a285f3 0x494110821c919b 0x12d20d0c1a104e2) (w 0xbac3a148cf885e 0x105225bc4b70976 0xeea3a1c28304fa 0x20ec2e2856b05ca)) (q (w 0x17543a842e5877e 0x232608588c88ea3 0x234626781bb0c61 0x67a314c4d30c51) (w 0x78c29448d382da 0x235e3b4870491ab 0x1c3c1e1833f0b85 0x219a46cc6cf0c4a))))) (q (q (q (q (w 0x91432c48db88b6 0xc6c39c42458486 0xcfc24348dd871a 0x13543ae48df83c6) (w 0x18f434987408ebb 0x37426d48e18daa 0x112446d44db81b6 0x10bc25a83ab075a)) (q (w 0x63443943ab8482 0x236e1c78826831b 0x4400680070c7d 0x17ec1ce86be91c7) (w 0x238e36b88e291cb 0xc7c2f5839d0ba1 0x239e1f183e511ca 0x23a6306839d0e25))) (q (q (w 0x23ae30b83cb0d81 0xf9c1f183c10ef9 0x239c1e088e891db 0x18341c886d091df) (w 0x23be47788ec91e3 0x1b3a479c3910c09 0x229a46bc5eb11ae 0x23d610e8387005e)) (q (w 0x232c370851110b9 0x17a242ec8e711de 0x1c22473c6bd063e 0x1612477c70d0e62) (w 0x23de21385d7005e 0xe12477c8ef0e15 0x1c41648f9855a 0x1f6a416c00d0246)))) (q (q (q (w 0xb1c1d847db89d2 0x1f6a163c383070e 0x158c19843b1883e 0x1fde20f87f691f7) (w 0x213a47ec02f0299 0xe4436547918f22 0xc4c24848ff8c0e 0x5240974901862e)) (q (w 0x122c2e6412f9192 0x2416036852a9207 0x222436c0b110d9 0xf741544089801e) (w 0xb4626982d08553 0xa3a1eec3d30c31 0x8ec3f4428f8516 0xf5e1eb88368c33))) (q (q (w 0x11622a9c4cb0aa5 0x132c3fb445987a6 0xa4e149888a8fd3 0x10aa0fec20303f9) (w 0xfdc22b442b87ea 0x4de1fb813688af 0x117a3e0c3fd0f81 0x131c32a445f823e)) (q (w 0xf561ea84ec8cab 0x2220fcc3fd03f1 0x13341eb40898026 0x13b626385fc87af) (w 0x1b0a149c2cd0525 0x133c31842cd899e 0xf4e1e986548bfb 0x1afa318c4c90f75))))))) (q (q (q (q (q (q (w 0xc7c183465591ae 0x1b0e18f82a8860f 0x1a3a29dc2910a75 0x9d613a86a506de) (w 0x167a0c7c18f10e5 0x1fa436d459f81b2 0x1a3e36c85e10dbe 0x1d523ddc0d90c4d)) (q (w 0x1cc43db47e991f6 0x12fc2de47318fb6 0x1ede37686eb0dde 0xdd4198829f0db1) (w 0xc8619082a88fef 0x1cc63ed87310fd5 0x1fae0a287bd0055 0x23ba41bc06f0ff5))) (q (q (w 0xe3c36847318e62 0xa3442f48738dde 0x30c10d428d84fa 0x108c210874090bf) (w 0x222e19588ca8e83 0x6b2287c50f0c39 0x69418847f38fe6 0x46433141a581e2)) (q (w 0x235e1c484548cc7 0x1c2c365838f0dd1 0xa24140828c8d97 0x85602e8214851b) (w 0x16c4304841f0209 0xe7439288e90e52 0x1822082c73109d2 0x181c30686051206)))) (q (q (q (w 0x1f3a082c105046a 0x6b40788311032a 0x23be0bb82e100de 0x182412e848b07a5) (w 0x4141ce88e90a22 0x1cbe05b872e820b 0x172c24584650971 0x23ee383870304ba)) (q (w 0x43c12f82590e4d 0x17341ab85490a9a 0x23ec20f871b0812 0x8bc1918327119a) (w 0x16c42dd85870466 0x140c3988889104e 0x61c393440989d2 0xf1c25184b9084a))) (q (q (w 0x16c42dd822f0792 0x192c27487310b7a 0x1c2442587010d42 0x13b22e6c70d04ba) (w 0x1732350c3c11072 0x127c43d44098812 0x12ec1e488e0893f 0x21d412e81c107a6)) (q (w 0xe543a2849f0b96 0x13a42dd85350732 0x87c04a85d68383 0x1efc0e08706893f) (w 0xe1414d85030b0e 0xe241c1849f024a 0x4141c78567016e 0xf4c36d41058812))))) (q (q (q (q (w 0x414386884b04ba 0x70645888ac820b 0x2b21e9c06501f9 0xe0c2b340ad816e) (w 0x17ca204c389071e 0x181a045c08b015a 0x1cbc2f940ad81f6 0x45406482488b9b)) (q (w 0xa342e688c90222 0x139c3f9428d86d6 0x1f6c12c84248b9b 0x14d411a88a90f1a) (w 0x231c389471b89d2 0x1cc607c85ea8e5f 0x414385872f0ce5 0xd340f788548e5f))) (q (q (w 0x209c1728529064e 0x36446283dd04da 0x14d412d83c30eba 0x7be3aa856d09d2) (w 0x3dc2f587230eb1 0x1894274857501f2 0x1aa437d86df03de 0x1cbc03787630ca6)) (q (w 0x1d02172c1050e16 0xf8423783bf077a 0x95c17286bf063a 0x1aa4329872704b2) (w 0x13a42cd85750df6 0x41436f870b0e0a 0xb940e3873085cb 0x194c36f81ef0c4a)))) (q (q (q (w 0x41438586fb0d52 0xc9e035876285cb 0x1cbc1a6c0b90f55 0x1c9e08282e50afe) (w 0xed4406801906ed 0xaa438c83e10716 0xc742a388dd053e 0x194c36f87270d7e)) (q (w 0xb942bf80830df6 0x156c27485750d9e 0x1c2c38287550ac6 0x235c1dc43b5820a) (w 0x1c663aa856d104e 0xc742a3838910d5 0x1d542ad834d0d7e 0xb942bf83b5017a))) (q (q (w 0xb96082870b0e5e 0x1b7c0f780e30c49 0xed637d86a90ca6 0xb9238cc0c30e31) (w 0xed6082870b076a 0x194c0f780e10c49 0x1c2c36f86fb0d52 0x41417283b50afe)) (q (w 0xb9614f86bc820b 0x1e921dac5d50fa5 0x1aa61a3829106b6 0x18ea393c05d0fbd) (w 0x9b2397c88711b6 0x1ab424682710306 0x129c29a83bf0e22 0x13a441385af0fb6)))))) (q (q (q (q (q (w 0x9c40d987c0891b 0xb9438145d58baa 0x1822172c33106ea 0x30c2c2473181ee) (w 0xa8c15d833a8e83 0xcc41ba83730c9e 0x1612151c3310e06 0x2334151809f0016)) (q (w 0x22242b185b3077e 0xd43aa8503104e 0x229a19dc567071e 0x2c3a046a98d52) (w 0x1e9a19dc33b0e83 0xefc46682a3013e 0x209c44485630b66 0xe3c01a87550a06))) (q (q (w 0x8cc0e142a38ace 0xcec19382a28387 0xcee39b88ec8547 0x1bc1888807089d) (w 0x1832037c17705c2 0xefc25f871b01ee 0x195c3568827077a 0x2a238dc5af0e0e)) (q (w 0xaec3d184ef091e 0x7e198836f003e 0x2a6311848f0e61 0x30c1c288f70811) (w 0x15446944ef8ace 0x15342a4878f09be 0x1e7411782330626 0xdbc246829b0576)))) (q (q (q (w 0x1c4437e86570d5a 0x14541de83bf062e 0x209c39c85af0ac6 0x12361c787550a0a) (w 0x1416245825d0d41 0xe2401f848d09dd 0x3dc2f944ef8e36 0x16c429a872f091e)) (q (w 0xe3c39c831709d2 0xc5c105801e8d43 0x1a840548083119a 0xf0c1df831704ea) (w 0x14d42d88563077a 0x13a43aa88270e72 0xa8c2b3838f020a 0x153c2828780803f))) (q (q (w 0x146c40482708153 0x127c43081390442 0x2f41a688a7012a 0x13a439c8535062e) (w 0x13bc00f8105051a 0x8842ea42758546 0x25424f88610b32 0xe2420483850686)) (q (w 0x7c14680bd04ea 0x109200fc1050546 0x1d1425184b9030e 0xf1c245825d0b96) (w 0x13a42dd85b10a6a 0x9d639c882705d2 0x1b6431e86930dc2 0xa8e2b3838f0dba))))) (q (q (q (q (w 0x4e60e881390355 0xe641e4823311c1 0x9b425c8187072a 0x172c13a87450b7a) (w 0x18f4349848b04ba 0x1b8427485bb0a6a 0x7e00f86dd0db2 0x16420c3c0f30fad)) (q (w 0x25442942758916 0x128e06186a8878f 0xcea054c0a90c7d 0x1fec246803f0e4e) (w 0x12c02285670546 0x1d04022c01f020a 0x1be03784a28547 0x41400580450546))) (q (q (w 0x1d042b3404587e2 0x159c0378045071e 0xfc40058045071e 0x38425f4045820a) (w 0x7c02280a9104e 0x1024049828c80df 0xe3c1ce85670116 0x7e00f804500de)) (q (w 0x15f2022c8050bc1 0x1c8c198406f8c36 0x1b407a809f0162 0x15643e586cf0caa) (w 0x1c3c28184c10ac2 0x7c339857f0dbe 0x1894391858a8117 0x16c07c80fb0ec6)))) (q (q (q (w 0x7c2bf86df0116 0x1c8c3f4870e80b7 0x1e9c367809f0162 0x1b7c2bf805b064e) (w 0xbd4389405b803e 0x1c6446c408b8ce6 0x3e431283c301b2 0x13a429a808b0bd6)) (q (w 0x2032045c01f0dbe 0xc1c02b8309057a 0x171439c855b077a 0x20c37d86530eaa) (w 0x17ac18f801f0e0a 0x22c1a680650d7e 0x16c05c80f500aa 0x93a02dc01f0dbe))) (q (q (w 0x14f4297826d0ca2 0x22e00287788107 0x702054c0051141 0x27407741c180ee) (w 0x9f413f830e813b 0xa0413e8380851b 0x87c05882488547 0x444083810b1192)) (q (w 0x1b41a94107822a 0x45629f86328217 0x1cd215ec0d70ffd 0x12d425682210912) (w 0x17641688684860f 0x10bc44242d18cf2 0xcee03980f4861f 0x1b8213dc27b0b19)))))))) (q (q (q (q (q (q (q (w 0xc43aa434d8f76 0xe0607c85e286a7 0x21ea08ac1b30229 0x22321f8c4b10442) (w 0x12241f8448d886e 0x90441243f18976 0x13a601885c48947 0x17fa277c031104d)) (q (w 0xc41f1450581ee 0xacc0a3841a87c7 0xace0188750828f 0x3d228dc0310b85) (w 0x10dc23a43d387a6 0xf9e01883e688eb 0xeea2a7c0310eb1 0xc41dc43bb8062))) (q (q (w 0xede01883b68773 0xdd21f2c03107c9 0xc41bb43758062 0xdce018837286ef) (w 0x1d7a1b8c03106e1 0xc418445618062 0xc1601883048613 0x210a2c5c0310e7d)) (q (w 0xc4150458d8062 0x129e01884a68543 0x20ea281c0310a05 0xc426045918062) (w 0x166601888708983 0x11fa129c03104a5 0xc430a447f8062 0x15e01880568b87)))) (q (q (q (w 0x14322e2c03110dd 0xc4435450d8062 0xee018803a8b97 0xfa042c0310109) (w 0xc4152403f8062 0x17560188738854b 0x199a176c03105d9 0xc42e346158062)) (q (w 0x16f601885bc8b8f 0x17f2294c0310a51 0xc444445fd8062 0x18f601888c68c37) (w 0x94232ac0311189 0xc43ae42518062 0x19ce01888d08ccf 0x2352314c0310c51))) (q (q (w 0xc41d846a18062 0x1b3e01887b68763 0x2172382c0310fed 0xc43ed47198062) (w 0x1cbe018883c8e37 0x7a13ac03104e9 0xc41da401f8062 0xb9601882e4876b)) (q (w 0x151a082c0310209 0xc42db45478062 0x7be01881ee8b6f 0x1c42018c03100b5) (w 0x6b401f405b8992 0xdd62b183748e63 0xc3e32e827d061d 0xfa016c02f0059))))) (q (q (q (q (w 0x6bc01f465d80ee 0x53e013814e8e6b 0x13160d584c50359 0x16fc46782051065) (w 0xe5c1cd854c8e6f 0x1cfe34883e68e73 0x8840d9802b007d 0xae13787e104da)) (q (w 0x1f0a0f3c1e710c1 0xbbc2364741817a 0xc8c2ba859b07ca 0x19be062866e8647) (w 0x12d425884350695 0xc641df83e48697 0x32e0658438886b 0x10e611d872d0ae1))) (q (q (w 0xca0aac1550339 0x229a396c867032a 0x1f4a213c005084e 0x11743b9473f8e7e) (w 0x1d5631987148ea3 0x6a215c15d0855 0x14540d0415582aa 0x1ac40f41a18a7e)) (q (w 0x1d763cc85908eb3 0xc22185c00b0615 0x155e18e83e70aae 0x106a3afc3c1076d) (w 0xcfc28d4779828a 0x1e763e6803e8a37 0x3600680070fdd 0x219c14746118c22)))) (q (q (q (w 0xa3e11584490532 0x1d0a3d2c1ab007d 0x1dd401f47b7885e 0x1eee0df84de8eeb) (w 0x10bc3dfc74310ad 0x1f0e19f83768f83 0x18723e5c6650d61 0x22fa3edc6650b9e)) (q (w 0x199413647df8cca 0x1405f85d684db 0x1fbe1c885d48fd3 0x10523f9c2350bf5) (w 0x1302162c857058a 0x138c250441589c6 0x72a250c4c110fa 0x158c1bb41cb82ea))) (q (q (w 0x62e0c5859086ef 0x81a271c33308f1 0x53c0d542038406 0xcac1f2414f835a) (w 0x56e0ad8428840f 0x18e2214c55b06a5 0xf0427447f78372 0x12f63ae84bc900b)) (q (w 0x1d761c5838d0a99 0x123e29a85b1091d 0x201e26383cb09d1 0x96c404c6650c71) (w 0xa8624582a0903f 0xdd614f837506a5 0x1e8a25ec25d0979 0xee2412c3250652)))))) (q (q (q (q (q (w 0x1740ee43b988aa 0x76a02ec0470362 0x115a0edc1130222 0x96c3b842ef85de) (w 0x78c12944558fb6 0x6760dd819c84a7 0x1c823b8c1d11121 0x209e03b88130096)) (q (w 0x20044138763106d 0x209e08c80770476 0xc5240dc0771035 0x11cc0d78411089a) (w 0x21fa239c0771036 0x11cc0d887210822 0x46403b842f104e 0xa3e22d828e88e7))) (q (q (w 0x12f425c83570925 0x124e35885bb04ba 0x150a390c79706e5 0xe442e84797839a) (w 0x1f0e14f87c29037 0x177a17bc2f70e8d 0xd4a1bac5e506ea 0x23fc37445df8cca)) (q (w 0x199438b86388e8f 0x20e61af8346904f 0x12c241dc1bb0e19 0x1ba241cc51d1072) (w 0x7fa248c4910fb2 0x1a8a0ffc7c90482 0x5dc3d947d98f6e 0x22c406187d7106e)))) (q (q (q (w 0x9fc18a47d780ee 0xbcc189483784fa 0x23f442c42f3862a 0xe3c1f1414d829a) (w 0x210e21b847a907b 0x21ea0c7c3ff031d 0x134c3f043ff8992 0xc2e007830a8fc3)) (q (w 0x81a0b9c1730eb1 0x133400f420789a2 0xc8e2688322803f 0xa820e1c4cf0385) (w 0xa3415c42a18986 0xa8c16442b98d3a 0xb263db83aa8547 0x32162c7430589))) (q (q (w 0x40c0b8400d8246 0x25604a83828247 0x56a0b8c2810695 0x132427e415b87ea) (w 0xeae263872e8697 0xaa13ac4c304e9 0x13542db402b89a6 0x6060c087548987)) (q (w 0x9ba266c2690c61 0x126c00f426f8cca 0xec626583b0803f 0x252265c4d10aad) (w 0x132425e408d811a 0x12f62688546812b 0x7ba05ec0bd084d 0x1e8401f41ef89aa))))) (q (q (q (q (w 0x1c7c2ce8310884f 0xc8621483208993 0xe4447883c10bfd 0x10a61b583e707ca) (w 0x21420a7c175029d 0x18f435d415f82be 0x8a438544cf8d82 0x12f438544d18d0a)) (q (w 0x135611483fe89a7 0x17ec35f88e50c91 0x1b0227ec6b90d76 0x56a2a3c6b30782) (w 0x7443cb415b884a 0x97c1188270884b 0xe7c2a4854d021e 0xd8c38e82fe873f))) (q (q (w 0xd8e0e8884285ff 0xea23ac45b08e9 0xb9e18282e704ee 0x22ba02ec17700b9) (w 0x155e1f183e70636 0x93401e817d0245 0x88442f417d849e 0x25e15f80968b3b)) (q (w 0xafe21782ff06cd 0x21f217fc4e50ffd 0x19942c844e58cca 0x146a2b5c56b0b23) (w 0x185a28dc0d90cca 0x6e440f45b784b6 0x192611385fe8c63 0x134e35f84d30dd9)))) (q (q (q (w 0x94606c825b04a1 0x17543c483c30089 0x150426e404589de 0x150611182250ece) (w 0xca0f0c0a503c1 0xa3a17dc77305f6 0x1f9c3b0428f852a 0x171e26385c68d3b)) (q (w 0x196a38ec38f0ba9 0x904459471f8cca 0x1d0e17088288e5f 0x17523aac7ad035d) (w 0x19943f74759863e 0x1e2605f833a8ecf 0xdba20ac41508dd 0x120436347978712))) (q (q (w 0xfe41f986d50df2 0x1b1e38b887c8903 0x50c20c81ff000d 0x59c3e6400780ea) (w 0xc0028009000e 0x1e03a8143035e 0x24003823b0f99 0xa62003c003000a)) (q (w 0x35416784b106d2 0x53417981ff075a 0x1c12080b50012 0xbc09f8149004e) (w 0x1bba010c72f0042 0x1d5a013c6e90c7a 0x22fc43e81bb01f2 0x88401f86650d8e))))))) (q (q (q (q (q (q (w 0x97447885d480eb 0xc4c0ef824f062e 0x1e24016821b01ae 0x139c0108073017e) (w 0xfc01386650cb6 0xb60038075000e 0x1fa2012c0250fc5 0x1d60398313005e)) (q (w 0xff41f3822100dd 0xe2444186e50f92 0xc5c33280090cde 0x178a037c075065a) (w 0x9743fb40d5876a 0x159c1c888f10ba2 0xcbc12e8638827f 0xccc332813f0dde))) (q (q (w 0x53628086ee8293 0x5242ea81ff865e 0x1bc0038021007e 0x1e3328075062e) (w 0xb4010c0c50151 0xe4c4344007800e 0x13a42328094805b 0x46440c406f8a02)) (q (w 0x6ec250861a80eb 0x2e405f857a812b 0x2d605a808a8153 0x15fa0a4c0670a55) (w 0x5e2167c0e301c2 0xa620bcc82d07f6 0x114c25a436985e6 0xfa41b44393886e)))) (q (q (q (w 0x23cc3734369855a 0x57c0fd818c87d3 0x57e0d187cd043e 0x124a0d1c4c71009) (w 0x1a1a12fc25f0b5a 0xc640ad443789aa 0x7dc0c183570582 0x21f4253871b0baa)) (q (w 0x1a9432788bf0d4e 0x18241ce82350cca 0x60e1e0871082b7 0x137c09681f10419) (w 0x6dc019854d0e06 0xc5c18c81b3036a 0x1c3c1cb839b09c2 0x140c2748615117e))) (q (q (w 0x1a94327815b09de 0x89c15987090df2 0x56e33286090ce2 0x9942e3826309fd) (w 0x6dc271871108a2 0x185445f83970366 0x1be432786a709de 0x19c411382b30e12)) (q (w 0x60c0ad86bd0cca 0x188a0adc6090dba 0x199427783c301f2 0x9641cf41838dba) (w 0x1ac411685350646 0x193c0dd82b30c52 0x199433886f90d4a 0x7c61ce839b072e))))) (q (q (q (q (w 0x213c258808d0f8d 0x14fc38f408d919e 0x23411088c084c7 0x1c2419983930e22) (w 0xe74366870f03e2 0x18240c183890e66 0x1532046c15b0d0e 0x13bc2ea83bd0636)) (q (w 0xd4c2bc84350e72 0x6d412c863882b7 0x1c420c1c6650ce2 0x137c116876104ca) (w 0x56c35885350c9e 0x19940c186a50df2 0x182404686bd0dba 0x6dc118887c811b))) (q (q (w 0x1994338808d03e3 0xbc403e408d8c12 0x13a42ea80cf0e72 0x1b7203ec35309d6) (w 0x1ce42a484ef077a 0x43c03e83250652 0xed4116818309be 0x199437c86a50c9e)) (q (w 0x1f633885e90372 0x33e11a839d0e7d 0x1f6046807d0c11 0x1f411883b50bd1) (w 0x19943388609011a 0x23607d807d8dd6 0x19c404687f70bd1 0x13e404b408d8cca)))) (q (q (q (w 0xd4c1d58807117e 0x3dc3dc41838796 0x1d3a03ec08d00fa 0x8d41ff408d85d6) (w 0x8a43f586868463 0x140445f81b30442 0x1c4412e805b00fa 0x996120821a80b7)) (q (w 0xb06396842f0589 0x22aa0fdc1fb0f25 0xf0436e42f18162 0xc6e33284e90e22) (w 0x1ac429a86330e21 0x1f142f443538cca 0x1f418e832b0d7a 0xb642774357862e))) (q (q (w 0xca4192810f1136 0x1a40f685e9037e 0x54c0d581af031e 0x1be4352864f024a) (w 0x1c4433286b10b76 0x11e422883630936 0xc5c1a981b300fa 0xa6c43f418f8636)) (q (w 0x140c2c3818f0816 0x107401987030cca 0xc6c18b807d08f6 0x1f20c7c3530366) (w 0x216c0d641ab80ca 0xd4c0d9807d0356 0xc6c0c788e7062e 0x1a1c02d801e831f)))))) (q (q (q (q (q (w 0x14d403e806109aa 0x1c3c38886650d62 0xe542774061831e 0xc94087889b0a92) (w 0x1d140e181bf0652 0x7a0d5c6b10a6a 0x10dc0e1c143028a 0x1f40d98061035e)) (q (w 0x6ac2f486b10a6a 0xd4c388818f0e1e 0x1a9437c86650636 0x16c12f40618c9e) (w 0x5141ff86870446 0x6bc092840b0e06 0x1af42f4829b00d2 0xcac232846706ae))) (q (q (w 0x1c440308709063a 0x1be432783530366 0x14d4281858700fa 0x16e18d86650d62) (w 0x113c0ca84710f9d 0x18641188170eda 0x130202dc05b0dd5 0x1f62ac80698cca)) (q (w 0xffa0c7c6650e75 0x183c1dd41958a7e 0x9741e285c301b2 0x7b613085bc8357) (w 0x93212fc25d07e1 0x139c16cc35910f2 0x42218dc1e30a42 0x1e8a192c0e301c2)))) (q (q (q (w 0x9321a9c3bd077e 0xd5e0f183590336 0xc221b1c1e305d9 0xc7c16543098aba) (w 0x1bfc1c14393853e 0xe6e3328414872f 0x5640f1822302f9 0x5f60e6880a82b3)) (q (w 0x9ca138c66504e1 0x19941f342738cca 0xeee33283e2873f 0x11b21e2c6650949) (w 0x199423543e38cca 0xfc633284b887cf 0x12ea1f2c66507c9 0x199423744158cca))) (q (q (w 0xb2e33282ca886f 0x140a229c6650b19 0x199423f44658cca 0xf6e33283da88cf) (w 0x1e32042c6650109 0x1994142446b8cca 0x11b633285d4850b 0x14a2237c66509d1)) (q (w 0x199432a44718cca 0x11fe33288cc88f7 0x12da249c6650fa5 0x19943fa44a18cca) (w 0x65e3328196894b 0x1a821eac66507a9 0x19942cf44a78cca 0x12e63328718896f))))) (q (q (q (q (w 0x19aa25dc6650e35 0x19941da44c18cca 0x4163328104876b 0xc2041c6650105) (w 0x199421a40318cca 0x68633281a0886b 0x94a263c6650b9d 0x199445c42538cca)) (q (w 0x13ae332883c89d3 0x10a21bac66506e9 0x19940c544298cca 0xc8633283208317) (w 0x942022c6650089 0x19942ab42518cca 0x13fe33288bc89df 0x4fa0f8c66503e1))) (q (q (w 0x1994067413f8cca 0x35633280d4819f 0x1ba159c6650565 0x199404a406f8cca) (w 0x56e332815a812b 0x60a281c6650eb1 0x199444f41838cca 0x14ae332871c8a53)) (q (w 0x97a0d5c6650355 0x19941c9425f8cca 0x3dc40f86248727 0x2dc1d483968aaf) (w 0xe5e120879b0946 0x1624374877f0815 0x159c0348321053e 0x4940d387b101d6)))) (q (q (q (w 0x87433183c70dce 0x1542f186e51156 0x2e40cc878700ee 0x1de038806b0c86) (w 0x3d43f8822109c9 0x115430e40eb8172 0x1fc4070816b0442 0x6cc07a81ad01ae)) (q (w 0x1f7a075c0b901d6 0x1dc11081ad913a 0x119203bc0eb00ca 0x82441640eb89c2) (w 0x1bba104c347052e 0x15e41cf429791d2 0xd1e28f862e8643 0x20fa22ac0eb0425))) (q (q (w 0x1e9a251c00300d6 0xabc467455d81c6 0x15f22bfc2210f3e 0x162c1dd81b30b9a) (w 0x13fe27f80468b1b 0x1e9c04f80eb0421 0x49427281b30616 0x207c34f44ff89fe)) (q (w 0xe6a168c32705a2 0x89c3038601063a 0x1f2c272859b05a2 0x89c2fd87a70166) (w 0x1e9c059841d09fe 0x27c0f1845485a3 0x17bc3338600864f 0xfd4091825288ab)))))))))) (q (q (q (q (q (w 0x20242cd8757086e 0x12440ee817b0f96 0x6cc0cc845501f6 0xe2410483828247) (w 0x15fc404804504aa 0x6cc09181730e4e 0x157406b804b0616 0x894092832701ea)) (q (w 0x225411082270446 0xd427f8847082e 0x2c10581eb00d6 0x6cc02582d0806b) (w 0x49402381b1074e 0x78c21780eb0426 0x6142f9806b006a 0x2ec04f8147044e))) (q (q (w 0x114a01ac0c30166 0xd604f803503c6 0x3ba023c25d07e1 0xf74312404b8132) (w 0x158c2ef40998dda 0x48e25e868481d7 0x1a2a075c0eb0661 0x1e641f841479182)) (q (w 0x8a413641738a6e 0x1dcc0e6857682f7 0xcfc0c541eb822e 0xb460d987728413) (w 0xc2e31280d90dbd 0x4d610781350419 0x19f2193c0bb1145 0x1a2c1c4867f0b5e)))) (q (q (q (w 0xe9e19f82a48663 0x121423881f70929 0xbea0f2c1e501b6 0x37412941f783a6) (w 0x5960b2800c81bb 0x48e33c81230cfd 0x18042ff83c30a35 0x78c16c44178bde)) (q (w 0x114e12c834e85b3 0xf7222ac4b70c41 0x1cac35a42ff85fe 0x121640d85e287bb) (w 0x5e224ac2350769 0x73446785bf040a 0xcfc03141d183a2 0x8161bb85de80c7))) (q (q (w 0xdde3e0830f0e91 0xff225bc1b31011 0x91a1fec5010366 0x8843ef424781a6) (w 0x146e348827089ff 0x47c08d83fd0cb1 0x31404543fd8242 0x1b5a2bfc1050aef)) (q (w 0x1bdc372806f0782 0x47c08d865907fa 0x71c1f1411b8242 0x8142b3411f8656) (w 0xdfc14d8339013e 0xdfe38b826e8243 0x159a1fec8730e25 0x115436d459f8186))))) (q (q (q (q (w 0x9bc3f0832f0e8e 0xfc19c87b504c6 0x1f5c05880f90186 0x98c3e8834484c7) (w 0x190a131c0c3011e 0x2fc047886d0ece 0xa6c102432f8b3e 0x167c19c809f0626)) (q (w 0xbda22ac26300da 0xc44011808101f2 0xcac00a80670626 0x4442b981db065e) (w 0x98c22a86430226 0x2c404782810fae 0x88410c4023817e 0x3a407c80a88103))) (q (q (w 0x1d8424980d1002a 0x14fc27885750776 0xa6c1b885650abe 0x70401f8339013e) (w 0x2294040859f0722 0x2fc336886d0502 0xed400a40a9811e 0x70401f80a90a2e)) (q (w 0x19b414088a50102 0x124a054c08f017e 0xe7c00a857d0a7e 0x20405483170666) (w 0x21b4452803f0722 0x23c14081c10cda 0x56011859f017e 0x1ec18b813f073d)))) (q (q (q (w 0x1c8c1ef850c8103 0xdc421488f10572 0xc4c1a2829b0522 0x14f42af85790102) (w 0x2a603683390a6a 0xecc02183610a59 0x1b44098311068a 0x5c433483728087)) (q (w 0x157c08d82210672 0xcb4040835b0aea 0x9bc12a80430892 0x1ec0dc80a904e2) (w 0xe7a021c11b0502 0xc5c19984850e42 0x3e4465407b8672 0x157c2ba83bb097e))) (q (w 0xae42df866906e2 0xd1414d829106be 0x27c03d831306f6 0x30c058808f0672) (w 0x5403680230b3e 0xf7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,136903090692231),(6,8412526041763293757582),(8,1026919682631073939),(10,7785458344843744985185),(13,411078048925814595148352666896638757109794),(15,1035928528602734689),(16,118211393020039),(17,1080979922938683543),(18,114363102060679),(19,16106913839),(20,1040455770549117063),(21,11806956645352945360956),(22,7895891077219287007257),(24,9150620989089882620001),(25,1121528813870252208),(26,69823804979436288843079735),(28,3367548648892260790728930442054176270729756678),(29,55497297287835200326191574136708972610),(31,1425454),(33,2687531113191611635872793607937044472200871953),(34,927827294809759832),(35,208915598835820),(37,66497856869814173953056908),(43,12322888955985366491143),(45,114),(46,8855225379884650250379),(47,14020088512500852293692),(48,7637861870959007711399),(49,103367400765086945107173401),(52,424),(55,68727060832348),(58,131953543487632),(59,100617059197024),(60,62266099870727869073277062),(61,7785458344843744649232),(62,335),(63,118207634554970),(65,1927641255895334938),(66,106691393344186966048260125),(68,13087727702),(69,100617059221639),(70,307042076661072441721976324130),(74,544997683829014575),(75,3166841946426044148030950735741819418986127386),(76,12766263877484558377042),(78,4462655056206179551408873255616652),(86,131951127035928),(87,118211795427475),(90,100617059246215),(94,8486470661088258408595),(99,963870386017198219),(101,8855486620552029077654),(102,819741454247182390),(103,4464548958985185861649),(106,79171280109615),(110,517963988618002443),(117,517963990832963606),(118,8486326528305781686415),(120,129757808771242),(127,80273610948643),(130,9150666050926625734753),(131,9150458859502760444038),(132,873792345753075846),(133,13960339595),(134,124804368777350),(135,14905419600110310195234),(138,29059588221),(141,229),(143,1657386792527863825),(144,14161600663),(145,1080977172481114166),(147,824243403734728790),(151,8523269561548874596490),(153,10846928735012546469894),(154,767611684168065468537604784168),(155,37480722217142522764345388),(156,1085468127255675049),(158,1121523315976298665),(163,12214272054),(164,8523422700980246069393),(165,8523413684433464967302),(166,786480),(167,8486322025807343886504),(168,1035927976296177703),(170,411078048925822023393198867443441444667426),(171,7302553858654636807934968194465862),(172,777461104978151795284748148782),(173,123314123386406114666496025),(175,4624869765682710767201965179027594),(176,132505044328583),(177,109962371203209),(178,8597209658031483486350),(180,576949579437753854169768378502),(184,75264524628593670587252920),(185,1445724207648178236),(188,75264524642111064458494120),(189,175929981108279),(190,132502896615590),(192,13430670897469796515883),(193,2535548817783202245163791342084122),(194,136351656902713),(195,873798944769106058),(197,63779392602162),(198,1026919682966642856),(199,4026982425),(200,1121528813870096557),(202,29059162168),(203,436896997912944662),(206,1360149213027319846),(208,15975704609030874193934),(209,68725987041360),(210,71335109796399563205386415),(213,8892267460976081190941),(214,786488),(222,132502963167313),(224,932341339932147846),(225,824254950284402785),(228,2271877479334687806636249575604240),(229,96218878451854),(231,824254950418817166),(232,75264524642111066874454191),(235,1121528812259319953),(236,797232803033186448),(240,1396163716931960851),(242,7545972485668620723706988103090195),(243,968375087236817043),(244,12081062034),(245,75264524664630714949877933),(246,563016481593065501),(247,34155844189827212159238173),(248,3154452505),(250,9150404798711757217846),(251,9187564043224904753297),(252,9187564043773922443440),(253,8523229028602338467990),(254,103916131229846),(255,114912857423919),(257,136904768463029),(258,47834259308566),(259,1585329197751697425),(260,522480784801194034),(266,96768768483467),(267,824250001340702771),(277,1121528814205788361),(280,175930250043417),(284,74961333870937287085457558),(290,1121498023584800892),(291,977382836180254888),(296,6107250717),(297,63225609928730),(303,14020966784803711983708),(306,1121496924475826326),(309,175930249510960),(310,21475328056),(311,21475328048),(312,21475295280),(313,175925887434800),(314,37783396492990289057349692),(317,3763581666092763922438),(322,19109721485375914416294164928947306530),(323,14794739153262386675778),(326,13960339651),(327,75264524628592570807197890),(329,16711819465),(331,136349643407449),(334,932341341542989959),(336,4612231017210325909533),(337,8597218685024632193230),(338,846849518089030855946956030024),(340,12322888959833724805134),(341,1121523315238314134),(343,977399328853983289),(344,1040445326933483655),(345,7583760431),(346,963883583378350214),(347,1035941177416278150),(350,1414215502863499319),(351,75264524642111067210186946),(352,75264524642109967228846253),(354,8560329705974331482318),(355,9150553451042148909206),(356,75264524642111066270523545),(357,3579064714900986707990),(358,1441218404903411729),(359,1116979029653635192),(360,1121528814205984817),(363,2028466291749516073564784185065478),(364,777520042916281053504187334711),(365,1585329197751664719),(367,13577312604388730871887),(369,113263389532298),(370,103371644007116257754800150),(371,6774572423738361095973112252006470),(374,8389017642),(375,33853944758281041174921250),(376,1040432681274695833),(377,113813212414094),(378,175930249437201),(380,995410430440046736),(381,1121528813870227632),(383,284755528844439867557908029466),(386,1504246261309063238),(387,9187523502576551821372),(388,1945599024791339022),(389,136349911810075),(390,873797845257437327),(391,75264524642109967430238414),(397,130872714015390714659536951),(400,235851754438736),(401,1855545175393804336),(402,873792346491412614),(403,118207634554976),(408,14564114486),(411,8855378521515850530959),(413,113809789468807),(416,118211594363033),(419,968354193495605302),(420,14363025554),(421,563013179098456086),(422,10469998619),(423,503638508511097501600358499547805483597858),(425,117269494288334069109948482),(426,563003285842821168),(427,777520040665260330118545809455),(428,1396179110161997862),(433,68727194705962),(435,9187564043226448634072),(436,571993285735001815661434486886),(439,12618090910408166268998),(441,1540279456911474710),(442,69521130482871455388450832),(443,9187564043226314358990),(444,8412692696942356586638),(446,8523413693231168536710),(447,1441283833832013884),(448,10536878096),(457,31133418919791602167889937),(459,136903627563161),(461,62129386946608),(463,193520556769360),(465,11745411211),(467,6937391256114866212516770131591240),(469,68725987016733),(470,9187505488733100589209),(472,544997684231733304),(474,3758481425),(475,1558296054712647754),(476,104580053358461655569883162),(477,193520556802136),(482,1693419988130267192),(483,116010826260627),(487,2515266406971510306941989988876316),(489,788215707032813718),(490,106394622638975222121504855),(491,1585333595798102089),(492,136903627759817),(493,4243215057748501389391),(494,963883580156223566),(496,1585329197751697487),(497,1657386792527724592),(498,193520556802128),(499,1657386792527921200),(500,1035911484024758359),(502,23757373539),(503,23757471843),(504,1711436585663037500),(509,124806650757288),(510,136353804157017),(511,21475860536),(512,8855364996965891448886),(516,945838393240854617),(519,8597223194671640666322),(520,128106460790951),(522,1711436585662906428),(523,702645112471740440),(524,96218878623886),(530,8892357563211104788655),(531,113811266027566),(533,297137347494716231541116469282),(534,9187564043225576104141),(538,1585320401255915597),(539,1657386792259289136),(540,9187564043223428407462),(541,1117020816129196200),(542,114363102503110),(548,8892357580805304344770),(553,503638508511097501600358540081302044213282),(555,33853944681719847509622818),(556,12987070839973862924305),(559,75264524556531677361733805),(560,131957301805228),(562,420),(563,114860719424487788796141597),(564,500916249596007452038377671161135122415682),(565,21475270681),(566,6510280784),(567,6510313552),(568,4026941466),(569,9187564044324550647983),(570,1121528812326723753),(573,53332421509149),(575,206716307021912),(576,24832032869),(578,684626314170916880),(582,1121528812863414441),(583,15201202598604197003289),(584,131955220938833),(585,175925618925585),(586,66523607801873),(587,1121515068766748853),(588,16443408564),(591,116010759012502),(592,63140865388219903148654454255768895554),(593,126456052441227),(594,175925551767569),(595,63225945579546),(596,1441214006856900633),(603,1450044),(604,12987624833859011608673),(605,66527433523256),(606,62128917250127),(607,1278045),(608,1711436585126035485),(609,544997683829080120),(610,8597218666330316988586),(611,21475295261),(612,71637267482341324170477710),(613,4169401058206027399182),(614,34712057819312087065533747433496526225899220492322),(615,131955220398127),(616,1117024661197946937),(617,1117024662808625240),(618,175930250043447),(619,14351864145614343323654),(620,8486466158039661658246),(621,14942272563556993163270),(622,14315123789751604543522),(623,15089887040847405711394),(624,3449143),(625,1085497266461343889),(626,458800),(627,3547451),(628,11807033199946923212847),(629,1585333595798208599),(630,14020088509750865256508),(631,1010265462141132823407404638274),(633,3186971),(634,3318043),(636,3514653),(637,14362787926),(638,614090803521155593099473961007),(639,1515580),(640,1024048),(641,53332220174353),(642,10536828952),(643,8412683685340961161351),(644,10884029392041627942946),(645,3350823),(646,9187564043219535405148),(647,1116978479696125980),(648,1116976276981891161),(649,3481903),(650,3547439),(652,3383607),(653,23689887792),(654,14564352146),(655,968374534997622918),(656,3547447),(657,614054529363309102598229131288),(658,3350841),(659,3383611),(660,32988570402842),(661,66526963753040),(664,10335928343),(665,80273610948709),(669,117112015798416),(671,3547457),(672,960732748074441547984805347362),(673,1026919683100868776),(674,3187015),(675,113256207982670),(676,14942313105852063088706),(677,1035908187906162790),(678,15052993570294320398402),(679,1585329197751664657),(680,118761685950611),(681,13577348635934797389872),(682,1121523315305160857),(683,136349710483504),(684,3481935),(685,3514703),(686,96217804750987),(687,3383639),(688,15200662114420499546160),(689,3514711),(691,1753174),(692,3383643),(693,347),(694,3514715),(696,1121530463808970936),(697,1080944184179867760),(699,118209782341767),(700,3514721),(701,702641815480746012),(703,74962256289208513494114401),(706,8486326528305781686406),(707,3449191),(708,3481959),(709,436899747295887408),(710,52895743920356707201941530),(712,416),(713,118761685925911),(716,8296332496021207130562548075782162),(718,118209782366265),(719,12282159190),(720,3383667),(721,6510313560),(722,3449203),(727,68725987041368),(729,3449209),(730,8486326530506415587462),(731,113260167282749),(732,1414199008578387997),(734,563016481593065532),(735,1121530463808970968),(738,1504253408134668358),(740,78621121822766),(741,100953275899619970961244239),(747,100616455241874),(751,428),(761,684627416971264024),(762,15503646855),(764,136904768684244),(766,8120623152),(776,72846193220876314833387662),(778,53330005327897),(780,1121523862846480534),(781,66526963761232),(788,7583793199),(789,563016481593032760),(791,819735405792378934),(792,3154354193),(793,21475860528),(795,927821796849270862),(797,963850593868234838),(798,8389533743),(799,80273610948698),(801,80273610948704),(802,1666466566462398514),(804,83568923975735),(806,10470252679),(808,100615380738099),(814,13892706350),(815,7158160941804285935750),(816,136904768422068),(817,101167352111273),(819,6509953053),(820,136349643120727),(825,66528037232687),(826,100066094661648),(829,136347495702621),(839,911198831170329051800814698543),(845,136901546647641),(846,11807033183451094679607),(852,8486470661086043586694),(865,100949106403997718168084494),(866,8486150848334338334799),(869,1117024663345430617),(871,136349911613500),(889,136904701567177),(898,103371643597287042329468950),(906,1639378441399271468),(907,131953073455153),(911,432),(913,136353804386393),(914,1117019161626460249),(916,1117024659184681049),(917,7896134288640320413774),(918,1121528813870252205),(920,96768432914478),(922,96768164479022),(923,1121528813870317779),(924,123314123386405014953541657),(926,101167352152230),(928,972895731307700371),(929,113812742463627),(930,175930250043445),(931,1080981568514555993),(932,136905372664009),(933,72846267160992591470190726),(934,11142297321521979711530),(936,1121528813869990061),(937,1080949679992873053),(938,614091105974070521880817033358),(939,131951865233469),(941,113811266068646),(942,123314123386405015691821122),(943,12765709902292852555850),(945,118209782169742),(946,1396182408629731366),(948,100949106403997718168330257),(949,132506722082992),(951,118211527385238),(952,1085494515534741673),(953,1121528814205984944),(954,1044962122311065646),(955,3121505),(956,1040455772025577647),(957,3416379),(958,927820696397815889),(960,80273610948732),(961,657604169670803534),(962,657604169670852686),(965,101167352160403),(967,14905419600110645796898),(968,8486331036855224877224),(969,1040432131183337622),(970,113813212225681),(971,12618550290764498919494),(972,3416445),(974,7158165463545855164462),(978,96768433111086),(979,96217603424395),(980,14430003350),(981,113811198787734),(983,1085494517078286505),(985,1040432130981970062),(986,1278013),(987,136905372786883),(989,123616354638624696366809105),(990,15503745190),(991,8560329705974331457736),(993,103367400792108542871592982),(997,413),(1002,833263249520951440),(1003,113811735830679),(1004,136904701403248),(1005,175932330213432),(1006,828762948898177171),(1007,491576),(1008,175929444237359),(1010,13651153631026661179442),(1012,12282282119),(1014,13208332681418425950255),(1016,101167351947411),(1017,927825094242844729),(1020,10268393500),(1021,1035945575932084363),(1022,932341341543014539),(1023,1414193508939915290),(1024,932346290217803914),(1025,100615649910926),(1027,68725986951197),(1028,491568),(1030,2028466290842674116885172300431366),(1031,1040449725315760270),(1032,131951059410991),(1034,8412710711340798935190),(1038,136351858401432),(1040,62871780364736984255660168),(1041,113813011087535),(1042,117269494288329120636485649),(1043,131953073455164),(1045,563003285842837578),(1047,127007620407462),(1048,1040449725517127830),(1049,16443400372),(1050,1085494518957400233),(1051,13893132430),(1052,136903359135890),(1053,131949717233711),(1056,1085463728604979342),(1058,118761685926023),(1060,972895730301067417),(1062,9150404784419448447030),(1063,8486331036855090659496),(1069,132505111232683),(1073,4612231017210124402713),(1074,1040450275608510671),(1075,1121528814205984976),(1078,100615448510488),(1083,1121530462130856089),(1088,648571678695759951),(1089,9187505488733838868674),(1093,648580475258642513),(1095,136128068501605072126751667837006543773702),(1097,132502896590993),(1099,1121523865061097589),(1100,1396179110161997846),(1101,122408351372412926619615298),(1107,8486470663288824971398),(1109,1040432681274695830),(1112,13893132463),(1114,1116992772810154000),(1115,932341891634380939),(1117,932345739992227975),(1121,1445718706331508762),(1124,7158165463545855164550),(1125,79171347521552),(1127,1121528813870317752),(1135,13651108582384393183287),(1137,98967590600794),(1138,9150512885652569923662),(1141,927827291655610446),(1143,1080990368299081867),(1144,963853891463290969),(1146,69521167673662056447795350),(1148,1040450275608486038),(1150,1035937327380496551),(1152,8855328947281171587153),(1154,8523422700980246069387)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400259,get4 s2400259 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400259 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c040c7d7007d 0x8c2cf80b1013e 0x1ec04780c3002a 0xce404f8204802b) (w 0xfa021c29b0b3e 0x12b4110816901aa 0x1ee08d81710b7e 0xdcc11a81950ac9)) (q (w 0x1bbc03d86690dda 0x1124027835b06be 0xc4c18a82f30666 0x1e1430086430086) (w 0x30c2cf8023002a 0x27c18080b1017e 0x46c04783390502 0x23c1b58348802b))) (q (q (w 0x13ec17083268047 0xd2200ac0150046 0x20ac3c04023811e 0xb8401180c100fe) (w 0x54169808f0672 0x4840798314802b 0x46c14c4015802a 0x10e08d874a8047)) (q (w 0xd9a008c11b0021 0x46c441404f8236 0x1fe08d83ac80f7 0x150a047c11b0a0d) (w 0x46c1bc40a98236 0x35608d844881a3 0xb22074c11b1029 0x46c48240f38236)))) (q (q (q (w 0x44e08d86108223 0x632006c11b0019 0x46c26441218236 0x5c608d8424827f) (w 0xafa0c6c11b051d 0x46c0bc41958236 0x76e08d875482f3 0x57a0a4c11b0291)) (q (w 0x46c0b2415f8236 0x46e08d81d082cb 0x56432801511f1 0x1d7a0e8c42d00f6) (w 0x97a10cc27904ee 0x15ac10c42558712 0x86634b86930d5a 0x97e219823f0cc1))) (q (q (w 0x30606080bb0f01 0x3a61e8835d01d1 0x1c320a7c117029d 0xe7c2d785a31116) (w 0x1e2131c7cb0aea 0x384005800501f2 0x13443ef400b8172 0x1e63e585350fc2)) (q (w 0x8640ad81f109bd 0x181c32586f504ef 0x9e612c82570dd2 0xa061db83df0609) (w 0x40400e888f0265 0x101c20681570846 0x142c2c0858f07de 0xb5414f854d0a92))))) (q (q (q (q (w 0x3dc1ea401d8432 0x55e07d84908267 0x1afa147c3e90d91 0x14ec2fc42998a56) (w 0xe441cf42b98066 0xf2c1308274857f 0xbce3ee873c8593 0x179a17bc7570fbd)) (q (w 0xc4637487470a06 0x172a193c0fb0e8d 0x89c272432f8712 0x13dc04b43459022) (w 0x3dc3ab837e8693 0xd763e5853501f6 0x1ba4248875308dd 0x2ac3d580fb01ee))) (q (q (w 0x1d4c374435d86ba 0x11ea1afc35d01c2 0x1f2c17b86670692 0xd7c37487570b46) (w 0xd7406b80e10c42 0x86436d86f50c96 0xd7611384928693 0x11c20fec1fd0095)) (q (w 0xd7e06c84c70ca2 0x1f2c29a86210eae 0xfc02a81a086c3 0x3e43d580f50e2e) (w 0x1b6c38f836101c2 0xdc611384c686cf 0x1a143e585350c42 0xde61a4860706ce)))) (q (q (q (w 0x1eac01f80f90689 0xd9c342837901c2 0x1d6a1a2c3490c0e 0xd74138803f0366) (w 0x188409280f90bce 0x181c11383710422 0x1f2c29a809f0692 0x2e4342871f0a42)) (q (w 0x11ac13b4345868a 0x11ac3dd815a84ef 0x179c3748615094a 0x192c3e5853501f2) (w 0x1b6c1a486070dea 0xd7610c83450d76 0x1aec1a480f90621 0xcbc2364311868a))) (q (q (w 0xc4407c84910dd2 0x1a1405c85df0ab6 0xd1435d80e106ba 0xc4405c83608623) (w 0x14d41b8432f8db6 0x18841a486070f96 0xc4619786850622 0x11a2000c2190001)) (q (w 0x8641e7432f8432 0xa1e10c8286868b 0x135a1a4c2190a91 0x8642cc435d8432) (w 0xee10c803a86c3 0x226a142c2190509 0x86401c43678432 0x4de10c81368073)))))) (q (q (q (q (q (w 0x12821b8c2190999 0x86426d43798432 0x7be10c81ee86f7 0x1d721bfc2190e71) (w 0x86441243ad8432 0x25e10c80968767 0x56a1dbc21909dd 0x8640c1415b8432)) (q (w 0x86610c83528307 0x20c21a9c22104e1 0xfa1e7c0150a3a 0x71c45a408b8116) (w 0x1c7c29f880904da 0xf7e0a2843887a3 0xa1c00e85a903c9 0xe341c5836d06c2))) (q (q (w 0x11b41d685890b4a 0xb5403484650a56 0x1f43b483050dc2 0xa7c18f86570dfa) (w 0xb5c01d401d8da2 0x81402b83050b8a 0xe4c1c5807d08de 0x1bf414f801d032e)) (q (w 0x7618f86d10cae 0xe7a01dc0e30f69 0xae202bc77d0a36 0x93a03ec42f0236) (w 0x320cbc26d042e 0x8160d7821d02ce 0x93a047c0c5011d 0x9ba01ec24d007a)))) (q (q (q (w 0x14c410940c59186 0x119406b84e1042f 0x4940f1816b04a6 0x42413e841b0352) (w 0x434105814b021a 0x17ca0a5c10904fa 0xa842bd80f7005a 0x18f43ec86ab0916)) (q (w 0x974044836b067e 0x1de401f863f0f02 0x9f4086814b0cee 0x1f0a086c05b0212) (w 0x52e0448585013e 0x152c0a583630c5d 0x1a8c27185da8297 0x67c0d981bb0372))) (q (q (w 0x18fa0cfc83700aa 0x67c31b87810296 0x177c03485630a26 0xfc084816b088a) (w 0x4220a5c05b021a 0x424346814b1162 0x16ac0d181e48297 0xa041a48303101a)) (q (w 0x10d41c7838d0716 0xcfc3e180190c86 0x147c31d829f07b6 0x158c2ad853301fe) (w 0x11942d285df0ada 0x40ad85f28033 0x14c4109813101ee 0x36c06c857b0c86))))) (q (q (q (q (w 0x94c0f180d7006e 0x15d427080190c5e 0x5ac02d87cb08ca 0x152c0a5853301fe) (w 0x631f8055021a 0x6613381831011 0xaa407c831f0bb5 0xbb40f183470c76)) (q (w 0x16c128857b0f02 0x52c0b585df0ab6 0x18fc000810d0a96 0x4c08486990212) (w 0x7cc161842a8003 0x15d4137827105b6 0x101424140378a6a 0x3fe3bb83e481b7))) (q (q (w 0x42617d807b0b7d 0x4363db842f03f1 0xda098c1fb1155 0x52e21b83e30312) (w 0x95c12c81530391 0x60e0bd85fd0eca 0x67e1c2851d070d 0x6bc0d881670241)) (q (w 0x6be449803e82cf 0x11a0e4c3110ae5 0x74c01f40478916 0x1f2c29a827683a7) (w 0xe14068838683cb 0x11b40de84ba81a3 0x7e6290820e837b 0x63a0e6c1cd007d)))) (q (q (q (w 0xf6c37341fb84ba 0x55612c8154841f 0xaa133c25904dd 0x1dc40bc402b84ba) (w 0xe9c2a2821884ef 0x11b42b1836f0576 0x12fa10cc5df0b46 0x1c14359427d81f2)) (q (w 0x9a40ac40eb81d6 0xa06229826e82b3 0x16ba107c20f0da5 0xf6c4404287871e) (w 0x1ae425e87008553 0x14040ac83fe8573 0x16443bd87cb0a6a 0xa82161c63d0577))) (q (q (w 0x59c45542a1867e 0xb5612082f082cf 0xb5e1f084eb0d7d 0x1bea09ac5090269) (w 0x4c40b342db88fe 0x8d42634167828a 0x60e0f1818285e3 0x1a24389825d0ffd)) (q (w 0x2dc24f84088607 0x17fc2888862816f 0x2dc47243058dbe 0x14fc13740b78d7e) (w 0x71c195856086c3 0xe3c00a856686c7 0xdc21b436d8712 0x59c01f4037863a))))))) (q (q (q (q (q (q (w 0x43c1de834882cf 0xfd41fb83e686df 0xc641e483e48727 0x137c1bf83b68633) (w 0xda116c319045a 0x2d42fd40378b36 0x88411a82f31192 0xe3c05b8566816b)) (q (w 0x47402e40b78d7e 0x88405a873d0cc6 0x1aec0a280b70986 0x71409a40b58d7e) (w 0xda05bc25904ae 0x60a133c53504ce 0x60e34586570dfa 0xb7e1fa83f705bd))) (q (q (w 0x232205bc0b702f5 0x192a179c14505e6 0xfa18cc101033a 0x24c35441db83b6) (w 0x3ba1bfc8a70062 0x23c00f409b8136 0xf5c1ca832e811f 0xb7c18e84bd07c2)) (q (w 0x8a433980b681df 0x191c34181e30bfa 0x1f2c29a87010de2 0x17b205bc46509c2) (w 0xe641bc432f803a 0xf040d185af072a 0x2321bcc7cb0b76 0x9a42a984370312)))) (q (q (q (w 0x23620f822f0466 0x5ce228817304d9 0xfa117c3490b29 0x23415941b18362) (w 0x22ec01f42698c52 0x1f43ea88ce8693 0xcc433845b00f6 0x1f521cac7b70e5a)) (q (w 0xc3c01988cf0236 0xce21782c50582 0x14a42c5816d06dd 0x8940e282708583) (w 0x79e11d81e6838b 0x360e581cf0019 0x13e0ca83a5009d 0x42403d88330705))) (q (q (w 0x884086410985f6 0x43631983ff0366 0x198a0e5c3a50e91 0x5cc3b941cf847e) (w 0x46c12e82210912 0xcc434588cf0b7e 0x166c0a5880882e7 0xe841b4414b8f96)) (q (w 0x8fe41b8403002a 0x237a0e8c7b703a1 0xde213dc0a704f6 0x11642f542c58916) (w 0x98c1fe86cb071e 0x166c2ef85790d1e 0x27c16542638f96 0xa7c16f82e68597))))) (q (q (q (q (w 0xe341c5831d07c2 0xb7e06b83b8853f 0xa241468337106d 0x54392428d8516) (w 0xf6411f42e78712 0xc3e1e584c0847f 0x1052148c2910bf1 0xf2c13083ab0d36)) (q (w 0x1b82130c7cb0b76 0x1c8a031c60d00c6 0x36c1e242e785ce 0x36e0f1848b06b2) (w 0xcde38984670dbd 0xfa0bbc177007d 0x50c01f417582ea 0x4ee09d803e8287))) (q (q (w 0xfa038c071007d 0x1ac01f4145828a 0x196032803e80d7 0xfa0d4c1a9007d) (w 0x208c01f41a7834e 0xdbe1d1803e86d3 0xfa1bcc7af007d 0x6642c243998f2a)) (q (w 0xe8e0cc85b48743 0xfa076c19901d9 0x106401f43a59162 0xeae3d5803e874f) (w 0xfa1dbc801007d 0x208401f430d861a 0xf163d9803e8773 0x213a0b4c169007d)))) (q (q (q (w 0x1ff401f43c98332 0xa7614e803e8797 0xfa1ecc1990f21 0x4e401f41a5834a) (w 0xfd6477803e8273 0xfa1fbc7a7007d 0x85401f4187830e 0xf4e1e9803e842b)) (q (w 0x76209ec13d007d 0x44c01f41d98332 0xff6262803e8227 0x2f2202c19911f9) (w 0x1e4c01f40bd8332 0x1026239803e880f 0x209a206c8b7007d 0x17401f44198332))) (q (q (w 0x5c60b8803e80bb 0xfa014c029007d 0x210401f415f82be 0x186030803e8837) (w 0xfa18dc31b007d 0x70c01f417d82fa 0x5960b2803e8387 0xfa16cc2d9007d)) (q (w 0x46c01f441f8b1a 0xd601a803e8237 0xfa0fbc1f7007d 0x128c01f44258e86) (w 0x1de03b803e8853 0xfa0e0c1c1007d 0x53c01f442d8aba 0x2e0cc800a829f)))))) (q (q (q (q (q (w 0xfa03ec07d007d 0xb5401f419987be 0x816102803e85ab 0xfa098c131007d) (w 0x15fc01f427784ee 0x36006803e87bf 0xfa0e7c1cf007d 0xac401f42f385e6)) (q (w 0x2d605a803e8563 0xfa219c577007d 0x3c000403f82e6 0x1b43fd40018012) (w 0xfac46f805a82e7 0x43e1bd810e886b 0x494096865d0e69 0x2dc29081b30eca))) (q (q (w 0x78c105871f0bfa 0x2404394839e816f 0x1cd401780f701f2 0x14d42ba82710366) (w 0x4940d987348873 0x1c7c290835909ca 0x96421081368893 0x35c1d543e387c6)) (q (w 0xf4607d83d088ab 0x1ba43e5843905ed 0x62409b407180e2 0x2de05b805a826f) (w 0x1bbc36080ef0e0d 0x9742ba859b0e1a 0x2dc11487df0f96 0x1c2c10583d0816f)))) (q (q (q (w 0x14d434e871304ba 0x1bb438987cb04ba 0x111c23b40b7816e 0xbc09d83690876) (w 0x27c1d5832502c2 0x109c39a81250422 0x1f7c0d985210f6a 0x8a405b85fd0e3e)) (q (w 0x1b62077c65d074a 0x16c24580db09da 0x14642d087990b66 0x97429a85370a72) (w 0xfbc3f640db89aa 0x137c1ac829b0b06 0x14842c382570626 0xccc03381b5036e))) (q (q (w 0x17f438f84650fbe 0x1c1c1da812d0bda 0x36c11486570dfa 0x36e11480b701de) (w 0xc7c30d80f7052d 0x1f2c29a820b0306 0x1ed402d871f0a42 0x2dc23186c10fbe)) (q (w 0x1f7a05bc0db0452 0x2de05b825d0452 0x97406dc0f90bd9 0x2dc1da87df0f6a) (w 0x2de11481ad0452 0x1c4c37d82bb00b5 0x3ec27440ef816e 0x1f2c29a825d0416))))) (q (q (q (q (w 0x3bc3e585350d3a 0x2dc376871304ba 0x12c432282a2816f 0x29c01c40ef896a) (w 0x1d3410981e10206 0x191c1a7413b825a 0x7cc0f182590276 0x6ec31481c50566)) (q (w 0x148428a87cb0a6a 0x4ee23285a50e3e 0x5861fc83f30905 0x225a077c3a901dd) (w 0xce4205818b083a 0x27c1c283830536 0x161c38f85210426 0x3dc3da418388ca))) (q (q (w 0x564113860d1012 0x139c32e84490576 0x11942d281610e3e 0x1942f6418983c6) (w 0x62e2728449038e 0x56440483e3086d 0x12f41f083510316 0x1c1c38686c1063a)) (q (w 0x5840c482bb0dde 0x15d42cd84e70b4a 0x78c3e5871f08ca 0x149c15e83aa8317) (w 0xffc1a58535013e 0xea40c141ad84ba 0x183409684fb0423 0x12a411087070276)))) (q (q (q (w 0x126c10582b30c7a 0x16940b087cb0a6a 0x106209dc1e308ca 0x1c3412e81fb015a) (w 0x4ee0c580b70276 0x16a00cc0d70031 0x5bc06e413b8276 0x13ec0f080a706ba)) (q (w 0x884113860d0422 0x4b41ac82130a82 0x82c32b87070dc2 0x58438f85210a2a) (w 0x37623285a503c6 0x37e369826101bd 0x14d41e082550b5d 0x60a096c7cb0b76))) (q (q (w 0x37c09686e7055e 0x21c1ae80a709f6 0x66c26e821309e6 0x88c253803d0206) (w 0xbb40da81b70442 0x37428083ff04ba 0x82c0f181610312 0x139c29087cb0a6a)) (q (w 0x2dc23285a50e3e 0x69423c418380b6 0x62e22d832d05ba 0x7e20a7c1cd029d) (w 0x18342b282270146 0xd3417f406380c6 0x18c07b87b50c4e 0x78c37786e1067e)))))))) (q (q (q (q (q (q (q (w 0x94326833a834b 0x58415d86c0804b 0x6de0f184650b4a 0x28e11380a30695) (w 0x137a0f0c24501dd 0x11ac1ac82590252 0x14d40ad8227031e 0x58438f85210f96)) (q (w 0x4a60f184650b4a 0x183407d81e1065d 0x1bbc38386e10252 0x16940b082bb0cae) (w 0x2dc0f18465036e 0x82c09d814f0306 0x140430a860c8253 0x4a6094805a8277))) (q (q (w 0x21c27a812d01bd 0x66c253878f0426 0x884111810302de 0xffc176825d0a02) (w 0x14d40f180dd02c2 0x169438f85210f96 0x29c27d408788ca 0x129c3c780ef06f6)) (q (w 0x84c30082210446 0x7ec1ff825d0a02 0x1bbc369815103c6 0x82c04386410dc6) (w 0x1c7c29087cb0a6a 0x2dc0c184650b4a 0xe0430e40878252 0x21e043805a816f)))) (q (q (q (w 0x95c0a981010269 0x1f7c272835904b2 0x16940b0871f0a42 0xa0206ec1e308ca) (w 0x89411181590ca6 0x58415d80dd0452 0x119429a84e70b4a 0x37e0f187cb0e3e)) (q (w 0x5dc1b780610819 0x100c06f4061809a 0x6cc13940df810e 0x9aa077c53f0636) (w 0x14fc29084e706ae 0x36c3da410184ba 0x37c0bd84d5059a 0xc2a06dc7cb0a6a))) (q (q (w 0xc0c17a85eb01f2 0x14d427380db0e26 0x37c10587cb0e3e 0x149c01e827a81b7) (w 0x40429a80a50b4e 0x9740f183ff0696 0x2961b883e4807b 0x29e053812b0425)) (q (w 0x7741fb80fb018d 0x16ec052826e818f 0x43a052c5350aea 0x29c126824f02da) (w 0x16a053c5190a4e 0x6ec1f340db81b6 0xce420784b281bf 0x120c24382210912))))) (q (q (q (q (w 0x14841f581e31132 0x40623285a50e3e 0x109402e8413089d 0x1760bb83cb05c2) (w 0xa0c13f8001089d 0x18e03186ee8003 0xce403d85930201 0x16940f183eb090e)) (q (w 0xaec370410188ca 0x121c08084fb067e 0x584043820b07d6 0x36c0f184650b4a) (w 0x8842a888388203 0xd406e80230706 0xd6201807b0de6 0x12402680c70e61))) (q (q (w 0x85a024c2e3089a 0xa41be81250352 0x35c3da80f903ba 0x113c0b58253049a) (w 0x40409e80350092 0x82c38f852109ce 0x1184000808701b6 0x1152000c18903c6)) (q (w 0x71c32480c50156 0xa62f081ad04ba 0x14bc2fc85630f2d 0x5ac39a824d0822) (w 0xa6c09e844f03ba 0x112c20981b0806b 0xc44014825d006a 0x13ec02e81a50382)))) (q (q (q (w 0x19741b4823f027e 0xa5406d820b03c6 0xb7415883990516 0x1c32000c0870002) (w 0x56432b86ef04ce 0x139c2d281610576 0x1c7c23281b701ba 0x21c20181e30f96)) (q (w 0x11c2014c0db0936 0x4014403581ae 0x1b6c16186e08003 0x78c23285a502c2) (w 0x71411184528093 0x195c38682b30c52 0x1062026c1e302c2 0x16e412e862101f2))) (q (q (w 0x1694024804d0c7a 0x1c7c232853509ce 0x78c24d84030f96 0x89405380a48093) (w 0xe2c01e838d0446 0xf0412e81e3050a 0x36c0248086807b 0x1432000c0010093)) (q (w 0x854060404d8782 0x46c39b807d0706 0x89c0d9805680bb 0x1ec30682fb03ee) (w 0x1edc02e83890752 0x6cc1b040578dde 0x3dc3b985a70f6a 0xddc031843f086a)))))) (q (q (q (q (q (w 0x82c370805709f6 0x36c000818903c6 0x3bc2be4057810e 0xe241d4839f0c92) (w 0x3e41ca807d062e 0x13ec051850480bb 0x143402684bf00ba 0x1f202ec25d0416)) (q (w 0x12a03ec0fb0752 0x1ec186820305fa 0x46c0d88277072a 0x187406b816b03a6) (w 0x1ffc12682d9024a 0x1464293820d08ce 0x9b42b785c10a6a 0x1f4300822701de))) (q (q (w 0x78c21787b7009e 0x4542d3404b84ba 0xddc21f84350ee6 0x174369804b09f6) (w 0x4043820b00ae 0x5e2025c18901b6 0x1fc46785550486 0x17c401e404f8f6e)) (q (w 0x28c2ff86010c06 0x13ec0f1804f00c6 0x82c18081d1031a 0x36c00087b70806) (w 0xe0a01ec04b010e 0x13e1d480b30e6e 0x183409d81b503c9 0xdda02bc6fd0cae)))) (q (q (q (w 0x15c02784fb086a 0x1b0437084650b4a 0x36c043820b0dde 0xf601e804b0002) (w 0xf43e585350219 0x600080db010e 0xd4a01ec0490311 0x1fc2d388cf0a7e)) (q (w 0x1edc3708063086a 0x26c25f404b83c6 0x13e286804d0bfe 0x168402788df0da5) (w 0x18cc062853501ae 0xfac025825d0146 0x6cc0c984fb032a 0x63414980d503d6))) (q (q (w 0x11743a8819103a2 0x82c01e87b70e5a 0xf6000808701b6 0xa601e80490051) (w 0x17e424c82470ae1 0x1cb43a881d50a76 0x82c01e8029085e 0x45c08e808701b6)) (q (w 0x3ec2f640018002 0x6000805a8053 0x117a01ec1030631 0xf040374049839a) (w 0x1a1433f868b0cfa 0x1d4102404b8002 0x7040a18349074e 0xeac32e80f901c2))))) (q (q (q (q (w 0x193408286ce809f 0x2041d5804f0f6a 0xa7202bc3f50096 0x140a1834902be) (w 0x10b4027405d8006 0x1a2c143867c809f 0x1a24198801509f6 0x59a031c0010cfe)) (q (w 0x197403180758102 0x3407e405780ae 0xfd41db82410476 0x19740258081009e) (w 0x8ec179400d80ae 0xf1439a81770242 0x13e0a287bd039e 0x19fc33e812d0d15))) (q (q (w 0x13a03ec0570002 0x3432e807d000e 0x197403a400d80ae 0x15a416f83aa80af) (w 0x9d427d85bb03ea 0xcc4344828700be 0x1d61e0800104ba 0x1d4183840902c9)) (q (w 0xcc432e800d0782 0x53c33f800104ba 0x402d868b0cfa 0xfc0064075801a) (w 0x1d403180750002 0x1ec24b802280c7 0x1d0401140758396 0x8a03dc1cb00f6)))) (q (q (q (w 0x8ac25784b506ca 0x1364226844302d2 0x20dc089823b00ea 0xee203ac18b000e) (w 0x3f402981d30666 0x38410f8163103a 0xedc0e08091015e 0x34415380230756)) (q (w 0x841d2865d0102 0x8e04083ab00c2 0x194c36f80850c49 0x7c20f83e50df6) (w 0x1b4c150861c80a7 0x6aa03ec6ed0dde 0x1c4c36f8625062e 0x12fc03e801f00a6))) (q (q (w 0x136407082d30f6a 0x35c32e800d0382 0x159c04083ab00c2 0x2041d2805d00c6) (w 0xd0411c405380c6 0xedc1538093052a 0x8406883470046 0x1974006800100a6)) (q (w 0x18c04083ab00c2 0x8c0e780748047 0x16c031800d0cba 0x3402b8062801b) (w 0x1f2c2cd808c801b 0x1a0c31e80790566 0x18b434086850d12 0x9a2011c00d0002))))))) (q (q (q (q (q (q (w 0x1ba437186e70c7a 0x145401e87cb0b36 0x3e413140538e3e 0xcec072808f0ace) (w 0x4140028003017e 0x1cc011800d00a6 0x340118053020a 0x3dc391854e8007)) (q (w 0x189401080f90bd6 0x1b7c37681ef020a 0xf400186fb0e16 0x1c7c28a85df0af2) (w 0xe82001c023001a 0x30c3b183a30122 0x19fc1b186748047 0x1e43e5825b0c26))) (q (q (w 0x3400086850d12 0x17640c283b480a7 0x15e00080f901ee 0x36423d80970775) (w 0x96c33384c70786 0x14d42ef857909f2 0x3ec2fb405d8f96 0x96c17884e900c3)) (q (w 0x434480570c26 0x15e00687cb0a6a 0xb3c031c05d0c49 0xc437d86530dbe) (w 0x6d41774031803e 0x1d1402385bd0466 0x1bbc12e83ff0c66 0x11e32086ed08c6)))) (q (q (q (w 0x16ec29a800d00b6 0x15c00180310f96 0x1d60dc81a08063 0x17ac30581b90aad) (w 0xc5c199852b057e 0x183203cc5df0af2 0x97438985ed092a 0x940cb80f901ee)) (q (w 0x1cc0068313005e 0xc405f833b01ae 0x1c7c27387cb0a6a 0x1e40ff402580ae) (w 0x842b3800d004a 0xe001803100ae 0x37c1cd82eb0301 0x165c1f68483093a))) (q (q (w 0x6c26f824b0b06 0x14d42cd85150b4a 0x119412b82590466 0x18a415987cb0e3e) (w 0x95c0aa401b8376 0x1c7c31482b30a2a 0x6c0e440218376 0xc5c16d803d0216)) (q (w 0x1c7c23685b10a2a 0x34000836d0f96 0x6a012c0030806 0x9437486e30c82) (w 0x100c00680010bea 0x182a012c0530006 0x92c1a780f703e2 0x95c12c86250b4a))))) (q (q (q (q (w 0x18a433384650042 0x194c37681bb0c7a 0x401286fb0e16 0xc02d8403001a) (w 0x92402881fc8043 0x34c07480fd103a 0x24c06a8141087a 0x5241e7849f078e)) (q (w 0x1ea4418835b0222 0xc15680150186 0x15142af82a4802b 0x9c419483b30a6a) (w 0x18340dc8235019e 0x12fc07c80f71196 0x1b84142833f077a 0x3418086570dfa))) (q (q (w 0xdb400a85670806 0x9601080570006 0xb2414387f90609 0x542b3802504ba) (w 0x8402b800306da 0x3dc0168600804b 0x1f4377825d0916 0x8400a8567004a)) (q (w 0x15b4041402580ae 0x2c407b80990616 0xcfc12e828505ce 0x194c37687130cf6) (w 0x542b380250dbe 0x15c01084030602 0x18aa001c05b0006 0x5624582090ca2)))) (q (q (q (w 0x1a14006863d0d15 0x108411740218002 0x81c1cd8715077a 0x3e42f6832b023e) (w 0x1f8419182590f6a 0x1c3441d86e10e0e 0x14d42ef85790dfa 0x9600687cb0b36)) (q (w 0x15cc033802302e5 0x18f428083111022 0x1c0068027004a 0xaca012c0030096) (w 0xb609785730442 0x96432b838d0855 0x18f4236839b03e6 0xc60dd82b30c52))) (q (q (w 0xd5414283271021 0x192c36d870d0782 0x203c18b85670062 0xb4170810b00da) (w 0xa34201849b0602 0x840068027000e 0x200a012c0250006 0x68411080550fe2)) (q (w 0xc4438f81bb0566 0x8400680250172 0xc3c309402180b6 0x1764271845101f2) (w 0x14042dd81b30372 0x433f868b0f96 0x3c2012c021001a 0xcb423a847903b2)))))) (q (q (q (q (q (w 0x19c03d82dd08b6 0x30c04480230742 0x1c006836b03a2 0x15403a40238006) (w 0x24407c88030bda 0x1c7c02e83a30c4e 0x1bf437087810172 0xf62016c0070cae)) (q (w 0x8842f0878b03ae 0x14043ef863f0372 0xb412e8007025a 0x84012802302e6) (w 0x862016c00d0006 0xc0437e86e111e2 0xa6c16540318806 0x38c18a831701ea))) (q (q (w 0x1e0c31f82e10216 0xc5c190404b8602 0x238c17a872d0a7a 0x3e430c85e104be) (w 0x17fc1c8804b0172 0xc4286804d097e 0x34016842f01e6 0x16c0118567000e)) (q (w 0xe0018021004a 0x15b40dc8467016d 0x177c28085bb09ce 0x1b4c37787cb0e3e) (w 0xe006805b0006 0xd8c1ce80610bb1 0x1a1434487cb0246 0x2d2003c0030002)))) (q (q (q (w 0xc441c4829b0996 0x175c02a8383070e 0x2240a28167093e 0xc1b583df0186) (w 0xec407d87f2801b 0xa641c786b90922 0xc35f868d016a 0x86003800d0ace)) (q (w 0x47c28081371011 0xe3407d85eb038e 0x12f429587230716 0x166c16b8021063a) (w 0x159c00187cb0aea 0x2b2010c007001a 0x14ac0388491046a 0xc440e1836f0ae6))) (q (q (w 0x342b380210e16 0x19f2003c003000e 0x1004000868b0346 0xada006c0030002) (w 0x11b41c483850522 0x73c06580c30006 0x340618433000e 0x1b041aa85c88043)) (q (w 0xa6c3d284cb0366 0xe0c1c381750712 0x4c424f80550152 0x840a2804f080e) (w 0x10cc00381cf0006 0x185a010c00d0186 0x19407c87630032 0x124431a86b70d82))))) (q (q (q (q (w 0x340018021063a 0x1cac07b88ea8033 0x183400e80288043 0x3dc1f4401d8e0e) (w 0x68c403829f0c3e 0x11bc15f8021003a 0x1f2c2cd857508da 0x23aa010c5df0ab6)) (q (w 0x1244360806f01f2 0x23c2011c003063a 0x51416a87bd0056 0x14d4011846d0042) (w 0x642b380030f96 0x1aa2003c00d000e 0x10cc06185d7028a 0x5dc39840198006))) (q (q (w 0x8843ce806b0043 0x1c3428083ff0366 0x1f2c29a83110d46 0x1e72003c00d000e) (w 0x71c11085e3042a 0x1bbc28083ff0366 0x1f2c29a80770d32 0x4003867f0dd2)) (q (w 0xae43f2808c800f 0xce41c2838909a6 0x169431488f5080a 0xe4c2ce81df08ca) (w 0xf40dd87cb0b36 0x88410e871f0a2a 0x4ba011c0c30566 0x7a408c80230076)))) (q (q (q (w 0x68402a87630fe2 0x18a438f82210b3a 0x22406180030566 0x1c0dd800d06d6) (w 0x30c202819e8047 0x38c2db40258232 0x94201812f006e 0x2440ce81e902fe)) (q (w 0x87410d8763024a 0x68401e822100aa 0x14540dd82b30c52 0xc00387cb0e3e) (w 0x341b580890186 0xc22006c0230936 0x55c27e40238342 0x159c00180070532))) (q (q (w 0x9642914025801a 0xe6c0ae81f30722 0xacc31484bd012a 0x159c0008025063a) (w 0x9600381bb001a 0x1afc31a86b70035 0x52a00dc0030002 0xc740dd80950ca6)) (q (w 0x1c01284030036 0x1c00184ce8037 0x108c2928236804b 0xe6c15f814b075a) (w 0x7cc191831d097a 0x166c1c982b30c52 0xf401281bb0f96 0x177c38f85790a2a))))))))) (q (q (q (q (q (q (w 0x342b3801b0936 0x1062006c0070002 0x188407c80f704f2 0x1bd435d86db00ba) (w 0xc003800d0c96 0x1e02d8007004e 0xd7a006c0bf0115 0x6e2f085d304b6)) (q (w 0x67c354802f0bad 0x9600180c3017a 0x9e07c83370c49 0x97402f83670f1d) (w 0x8b2014c5010e8a 0xae28083ff036a 0x5140e7817d07f5 0x401f87750332))) (q (q (w 0x6f2016c007085e 0x1a240c285f7073a 0xbe00380010cfe 0x74c003844503b5) (w 0xbc00381af00ca 0xbe00380fb03a6 0x1a2433e82c50d15 0x118c00086810cfe)) (q (w 0x115c1f84031800e 0x122c3a28233037e 0x178c13781ed079a 0x1bb430e86ef0fb6) (w 0x15d42dd83d50c82 0x118c00187cb0a6a 0xdfa01bc7b5000e 0xdc36785670866)))) (q (q (q (w 0x2c407b87b50006 0x8c430040318062 0x15d425c86ed0dde 0x1f2c01bc0030a6a) (w 0x1a2a017c02f0062 0x15d42dd83d70052 0x19e434487cb0a6a 0x431686810cfe)) (q (w 0x18c430b40298006 0x9f427540318bba 0x1f2c2dd8567004e 0x15b4012871f09ce) (w 0x9e01485df0af2 0x16ec29a8047000d 0x4cc01b403b8f96 0x1f2c01480250ace))) (q (q (w 0x9c00185df0af2 0xaa436240278076 0x9e013802e8077 0x96c1e180d9083d) (w 0x19f42fb8613073a 0x106c0a2867f0d12 0x403280fb01f2 0x3fc276402f800e)) (q (w 0x1a2c426825d0782 0x19e42ec867d063e 0xf600180010cfe 0x14ec41782c70569) (w 0x8f441a844108fa 0x5c409c83790862 0x4c4203849f0022 0xdbc17981070172))))) (q (q (q (q (w 0x17d4003800302fa 0x9c017803d028a 0x172014c029004f 0x144428785f10c06) (w 0x1742f7402f873a 0xc5c24785f10bfe 0x3ec017846d08fe 0x3e43e585b1000e)) (q (w 0x194c03186de807b 0x3e401e803f8df6 0x187412d86ce807b 0xda01ec0f9007a) (w 0xde3e5803d01ee 0x1640dc831f0045 0x2c4424801b0536 0x14d41c7802f0ace))) (q (q (w 0x11401883890f96 0x9c01b803f0006 0x53200dc03d0052 0xf400d85e30372) (w 0x10a4317401b804e 0xafc2b385cb0176 0x176418f80f70bee 0xc33c80cd01f2)) (q (w 0x43e585750662 0x51a011c0690ab2 0x159c42288390442 0x3e42ec831f057e) (w 0x8c00280f70bee 0x19e419887cb0aea 0xb400180010cfe 0x17443618604800b)))) (q (q (q (w 0x12ac3b540238bf6 0x10c3b78335070a 0x4409381a70092 0x3841e38343093e) (w 0x6421688a703ce 0xb4001836b0186 0x1c002800d039e 0x151a008c0f90036)) (q (w 0xe4415f85a30076 0x38407a80550046 0xc0c3865f00ee 0x1400680f701f2) (w 0x15643e585750ace 0x4400d802d00d2 0x17fc3e18604800b 0x158c07540278bf6))) (q (q (w 0x1f0c36940298bbe 0xf741478391005f 0x10b404f80270052 0x159c2ef8563000a) (w 0xb400180f70022 0xac34540058036 0x15d407b85f703e2 0x1a0431687cb0a6a)) (q (w 0x400186790cfe 0xbe404e4011800a 0x5e439681910a76 0x50407a86190082) (w 0x175c071842f0556 0x3e4061851f0742 0x9e001800b000e 0xbd4174833d0689)))))) (q (q (q (q (q (w 0x11b417283730652 0x1adc1ee85dd0b46 0x1f2c2ef85630a6a 0xdd2014c5670006) (w 0xafc011402b890a 0xa40158059063e 0x1f2c2ba80e701f2 0x159c00180690ab2)) (q (w 0x1ad401786e68047 0x177c04f85630046 0x159c001800b0742 0xebc2fc4023804e) (w 0x10fc43382930a76 0x8c21780f90066 0x6c00380f7004e 0x8e00280030022))) (q (q (w 0x2841df80390581 0x7c423581b90652 0xa435985a308da 0x18d41ee85fb0bba) (w 0x1f2c38f85150a6a 0x11942d284810ace 0xf6c2f040278006 0x1d2014c5e5090a)) (q (w 0x1ad2014c02900b2 0x1c7c2b38029004e 0x3d407b80d7004a 0x3e43f480ed024a) (w 0x8c00b85f5017e 0x39c00280110016 0x94433e40058006 0x88425a83fd02d6)))) (q (q (q (w 0x96c40487df0366 0x41988613005a 0xc13086c08017 0x4600186b50c2e) (w 0x12fc3da84150039 0x1141c488770912 0x32400187cb0b76 0xb541cb801101f6)) (q (w 0x6c002800b0482 0x96c01a83f68023 0x4403b861d0c86 0x34058826503be) (w 0x4600d80050016 0x64453809307a5 0x5e00680030186 0xc5c0d781d310b5))) (q (q (w 0x105c1c882bf008a 0x1f2c2ba80070006 0x1400580170ace 0x82008c0110036) (w 0x96c03588090366 0x3403b861d0c86 0x4400d80050016 0x19f2005c01b005a)) (q (w 0x184c340862d00ba 0x433f8001000a 0x185c02e86b2801b 0x4600186b50c6a) (w 0x12c41e4820107b1 0x83a00bc007091a 0x4400b83890b46 0x12042b387df0442))))) (q (q (q (w 0x169425f87b5004a 0x6c005800508ca 0x13fc467400b801a 0x4198861304b6) (w 0x12dc084400d800e 0x10bc06186190f6a 0x14005800d000e 0x10fc168400d8036)) (q (w 0xc3da83771012 0x14005800d000e 0x1aba002c05b0036 0x7c3558695025a) (w 0x1433b86990012 0x54357400b8002 0x8d4436869500b6 0xa0c3df841d0976))) (q (w 0x1a641c780030512 0x1c00587b70d56 0x4c004851f0ace 0x40028677001e) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h29 h31 h32 h55 h59 h79 h80 h96 h112 h117 h125
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u53 := (R u117 Z2700 117)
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
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have good : Claims4 f s2400259 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1323 82),(R u98 (R u82 Z2587 82) 98),(R Z3931 u112 112)⟩,⟨Z402,(R u98 (R u65 Z1694 65) 98),(R (R Z2933 u59 59) u61 61),Z4042⟩,⟨(R u18 (R u1 Z833 1) 18),Z1958,Z3491,Z4154⟩,⟨(R u18 Z1083 18),(R (R Z2217 u111 111) u123 123),Z3773,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z117 65),Z1394,Z2653,Z3957⟩,⟨Z516,Z1765,Z3091,Z4095⟩,⟨(R u82 Z914 82),Z2021,Z3579,(R u82 Z914 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2252,Z3833,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z221 65),Z1430,(R u117 Z2733 117),(R Z3999 u112 112)⟩,⟨(R u79 Z556 79),(R u34 Z1811 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4113 u126 126)⟩,⟨Z952,Z2077,Z3620,Z952⟩,⟨(R u32 Z1197 32),Z2332,Z3879,(R u32 Z1197 32)⟩⟩,⟨⟨Z332,(R u29 Z1510 29),(R Z2805 u126 126),Z4022⟩,⟨(R u79 Z645 79),(R u117 Z1894 117),Z3333,(R (R Z4132 u109 109) u126 126)⟩,⟨(R u82 Z998 82),(R u98 Z2152 98),Z3719,(R u82 Z998 82)⟩,⟨(R u29 Z1247 29),Z2456,(R Z3908 u109 109),(R u29 Z1247 29)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1337,(R (R Z2616 u55 55) u59 59),(R Z3937 u121 121)⟩,⟨(R u1 Z420 1),(R u98 Z1730 98),Z2965,Z4048⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1983 u55 55),Z3498,(R Z4162 u121 121)⟩,⟨(R u18 Z1094 18),Z2223,Z3789,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1401 32),Z2670,Z3981⟩,⟨(R Z533 u15 15),Z1779,(R Z3096 u59 59),Z4099⟩,⟨Z926,Z2029,Z3591,Z926⟩,⟨Z1167,Z2259,Z3847,Z1167⟩⟩,⟨⟨(R u65 Z233 65),(R Z1446 u96 96),(R u125 (R u117 Z2743 117) 125),Z4006⟩,⟨Z565,(R u98 Z1828 98),(R u63 (R u32 Z3268 32) 63),Z4118⟩,⟨Z963,(R (R Z2116 u109 109) u121 121),Z3637,Z963⟩,⟨Z1205,Z2343,Z3883,Z1205⟩⟩,⟨⟨Z336,(R u32 Z1617 32),(R Z2880 u55 55),Z4026⟩,⟨Z690,(R u34 Z1916 34),Z3341,(R Z4137 u112 112)⟩,⟨(R u82 Z1009 82),(R u98 Z2163 98),Z3733,(R u82 Z1009 82)⟩,⟨(R (R Z1286 u93 93) u121 121),(R Z2461 u16 16),(R Z3915 u121 121),(R (R Z1286 u93 93) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1366 u31 31) u59 59),Z2630,Z3943⟩,⟨(R u65 Z449 65),(R u98 Z1736 98),Z2972,Z4082⟩,⟨(R u82 Z901 82),(R (R Z2008 u111 111) u119 119),Z3538,(R (R Z4166 u121 121) u126 126)⟩,⟨(R u82 Z1113 82),Z2230,Z3800,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1411 32),Z2680,Z3990⟩,⟨(R u79 Z544 79),Z1791,(R (R Z3120 u123 123) u128 128),Z4103⟩,⟨Z937,Z2043,Z3596,Z937⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2275 u112 112),Z3858,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2753,(R Z4012 u121 121)⟩,⟨(R Z588 u16 16),(R u98 Z1839 98),(R u63 Z3272 63),(R Z4123 u126 126)⟩,⟨Z969,(R u34 Z2128 34),Z3651,Z969⟩,⟨Z1215,(R (R (R Z2376 u109 109) u112 112) u126 126),Z3895,Z1215⟩⟩,⟨⟨(R u79 Z343 79),(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2901,(R Z4031 u121 121)⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 Z1923 34),Z3439,Z4141⟩,⟨(R Z1046 u53 53),Z2192,Z3745,(R Z1046 u53 53)⟩,⟨(R u18 Z1293 18),(R Z2538 u121 121),Z3920,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1389 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z3950⟩,⟨Z491,(R u98 (R Z1745 u66 66) 98),(R (R Z3016 u121 121) u126 126),(R Z4086 u112 112)⟩,⟨(R u82 Z907 82),Z2013,Z3572,(R u82 Z907 82)⟩,⟨Z1129,Z2240,Z3823,Z1129⟩⟩,⟨⟨(R u1 Z206 1),Z1423,Z2696,Z3995⟩,⟨(R u79 Z550 79),Z1796,(R Z3199 u61 61),Z4108⟩,⟨Z948,Z2064,Z3616,Z948⟩,⟨(R u32 Z1190 32),(R Z2299 u61 61),Z3868,(R u32 Z1190 32)⟩⟩,⟨⟨Z310,(R u32 (R u29 Z1502 29) 32),(R Z2778 u53 53),(R Z4016 u126 126)⟩,⟨(R u29 Z628 29),(R Z1875 u53 53),Z3318,(R Z4127 u109 109)⟩,⟨(R u18 Z981 18),(R u34 Z2137 34),Z3684,(R u18 Z981 18)⟩,⟨(R Z1229 u96 96),(R u63 Z2394 63),Z3901,(R Z1229 u96 96)⟩⟩,⟨⟨Z349,(R u34 (R u1 Z1668 1) 34),(R (R Z2909 u119 119) u128 128),Z4038⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1942 98),Z3456,(R Z4147 u121 121)⟩,⟨(R Z1070 u93 93),Z2198,Z3762,(R Z1070 u93 93)⟩,⟨(R u18 Z1308 18),(R u34 (R u18 Z2561 18) 34),Z3927,(R u18 Z1308 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1325 82),Z2594,Z3932⟩,⟨Z406,(R u98 (R u65 Z1695 65) 98),(R (R Z2934 u59 59) u61 61),Z4044⟩,⟨(R u18 (R u1 Z836 1) 18),Z1962,Z3493,(R Z4155 u121 121)⟩,⟨(R u18 Z1087 18),(R (R Z2219 u111 111) u123 123),Z3774,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1395 32),Z2654,(R Z3958 u121 121)⟩,⟨Z522,Z1766,(R Z3092 u59 59),Z4096⟩,⟨(R u82 (R Z916 u66 66) 82),Z2025,Z3582,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1156,Z2253,Z3835,Z1156⟩⟩,⟨⟨(R u65 Z227 65),Z1436,(R u125 (R u117 Z2734 117) 125),(R Z4000 u112 112)⟩,⟨(R u79 Z557 79),(R u34 Z1813 34),(R u63 Z3265 63),(R Z4114 u109 109)⟩,⟨Z960,Z2094,Z3632,Z960⟩,⟨(R u32 Z1199 32),Z2333,Z3880,(R u32 Z1199 32)⟩⟩,⟨⟨Z333,(R u32 Z1513 32),Z2859,Z4023⟩,⟨(R u79 Z646 79),(R Z1900 u109 109),Z3335,(R Z4133 u112 112)⟩,⟨(R u82 Z999 82),(R u98 Z2154 98),Z3722,(R u82 Z999 82)⟩,⟨(R u29 Z1248 29),(R Z2458 u16 16),(R Z3909 u112 112),(R u29 Z1248 29)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1341,(R (R Z2619 u55 55) u59 59),Z3938⟩,⟨(R u65 Z443 65),(R u98 Z1731 98),Z2966,(R Z4049 u126 126)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1991,Z3506,Z4163⟩,⟨(R u18 Z1095 18),Z2224,Z3792,(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1404,Z2671,Z3982⟩,⟨(R u79 Z539 79),Z1780,Z3117,Z4100⟩,⟨Z934,Z2031,Z3593,Z934⟩,⟨(R (R Z1177 u95 95) u119 119),Z2265,Z3848,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),(R u29 Z1452 29),(R u125 (R u117 Z2744 117) 125),Z4009⟩,⟨Z568,(R u98 Z1829 98),(R u63 Z3269 63),Z4120⟩,⟨Z964,Z2117,Z3639,Z964⟩,⟨Z1211,Z2345,Z3884,Z1211⟩⟩,⟨⟨(R u79 Z340 79),(R u32 (R Z1628 u31 31) 32),(R Z2881 u55 55),Z4027⟩,⟨(R Z694 u16 16),(R u34 Z1917 34),Z3397,(R (R Z4138 u112 112) u121 121)⟩,⟨Z1023,Z2170,Z3735,Z1023⟩,⟨(R (R Z1287 u93 93) u121 121),Z2488,Z3916,(R (R Z1287 u93 93) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1367 u31 31) u59 59),Z2636,Z3944⟩,⟨(R u65 Z450 65),(R u98 Z1737 98),Z2989,(R Z4083 u109 109)⟩,⟨(R u82 Z902 82),(R (R Z2009 u111 111) u119 119),Z3540,(R Z4167 u126 126)⟩,⟨(R u82 Z1114 82),Z2233,Z3813,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1412 32),Z2682,Z3992⟩,⟨(R u79 Z545 79),Z1792,(R Z3121 u123 123),(R Z4104 u109 109)⟩,⟨Z938,Z2047,Z3613,Z938⟩,⟨Z1182,Z2280,Z3860,Z1182⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2767,Z4013⟩,⟨(R u80 Z610 80),Z1852,(R u63 (R u32 Z3273 32) 63),(R (R Z4124 u109 109) u112 112)⟩,⟨(R u18 Z971 18),(R u34 Z2131 34),Z3661,(R u18 Z971 18)⟩,⟨Z1218,(R u63 Z2385 63),Z3896,Z1218⟩⟩,⟨⟨(R u79 Z344 79),(R u32 (R Z1632 u16 16) 32),Z2904,Z4032⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1932 98),Z3441,Z4142⟩,⟨Z1052,(R Z2193 u59 59),Z3756,Z1052⟩,⟨(R u18 Z1299 18),(R u34 (R u18 Z2551 18) 34),Z3921,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1390 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),(R Z3951 u109 109)⟩,⟨Z498,Z1746,Z3071,Z4089⟩,⟨(R u82 Z909 82),Z2016,Z3574,(R u82 Z909 82)⟩,⟨Z1130,Z2241,Z3826,Z1130⟩⟩,⟨⟨(R u1 Z207 1),Z1424,Z2697,Z3996⟩,⟨(R u79 Z551 79),(R u34 Z1800 34),(R Z3200 u61 61),Z4110⟩,⟨Z949,Z2065,Z3617,Z949⟩,⟨(R u32 Z1191 32),(R Z2300 u61 61),Z3873,(R u32 Z1191 32)⟩⟩,⟨⟨(R u79 Z328 79),(R u32 (R u29 Z1503 29) 32),(R u117 Z2782 117),Z4017⟩,⟨(R u29 Z637 29),(R Z1877 u53 53),Z3325,(R Z4129 u109 109)⟩,⟨(R u18 Z983 18),(R u98 Z2145 98),Z3686,(R u18 Z983 18)⟩,⟨(R Z1230 u96 96),(R u63 Z2396 63),Z3905,(R Z1230 u96 96)⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1669 1) 34),(R (R Z2910 u119 119) u128 128),Z4039⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1943 98),Z3458,Z4149⟩,⟨Z1076,Z2200,Z3763,Z1076⟩,⟨(R u82 Z1316 82),(R u98 (R u82 Z2577 82) 98),Z3928,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1329 82),Z2598,Z3934⟩,⟨(R u1 Z415 1),(R u34 Z1719 34),(R (R Z2935 u59 59) u61 61),Z4046⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1979 u55 55),Z3495,Z4156⟩,⟨(R u18 Z1088 18),(R (R Z2221 u111 111) u123 123),Z3784,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z125 65),(R u32 Z1399 32),Z2655,Z3959⟩,⟨Z528,Z1769,(R Z3093 u59 59),(R Z4097 u121 121)⟩,⟨Z917,Z2026,Z3587,Z917⟩,⟨Z1158,Z2257,Z3837,Z1158⟩⟩,⟨⟨(R u65 Z231 65),Z1440,(R u125 (R u117 Z2735 117) 125),Z4003⟩,⟨Z558,(R u98 Z1826 98),(R u63 Z3266 63),(R Z4115 u112 112)⟩,⟨Z961,(R Z2112 u109 109),Z3633,Z961⟩,⟨(R u32 Z1200 32),Z2339,Z3881,(R u32 Z1200 32)⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1515 32),Z2875,(R Z4024 u109 109)⟩,⟨(R (R Z669 u93 93) u109 109),(R u34 Z1906 34),Z3337,(R Z4134 u112 112)⟩,⟨(R u82 Z1000 82),(R u98 Z2157 98),Z3724,(R u82 Z1000 82)⟩,⟨(R u29 Z1254 29),(R Z2459 u16 16),Z3912,(R u29 Z1254 29)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1363 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),(R Z3939 u126 126)⟩,⟨(R u65 Z446 65),(R u98 Z1732 98),Z2968,Z4080⟩,⟨(R u82 (R u65 Z866 65) 82),Z1997,Z3521,(R Z4164 u126 126)⟩,⟨(R u82 Z1103 82),Z2228,Z3794,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1406 32),Z2673,Z3983⟩,⟨Z541,Z1789,(R (R Z3118 u123 123) u128 128),(R Z4101 u126 126)⟩,⟨Z935,Z2040,Z3594,Z935⟩,⟨(R (R Z1179 u95 95) u119 119),Z2269,Z3849,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R u29 Z1469 29) u31 31) u61 61),(R u125 (R u117 Z2746 117) 125),Z4010⟩,⟨Z581,(R u98 Z1836 98),(R u63 Z3270 63),(R Z4121 u121 121)⟩,⟨Z966,(R u34 Z2119 34),Z3641,Z966⟩,⟨Z1212,Z2349,Z3885,Z1212⟩⟩,⟨⟨(R u79 Z341 79),(R u32 (R (R Z1629 u16 16) u31 31) 32),(R Z2883 u55 55),Z4028⟩,⟨(R Z695 u16 16),(R u34 Z1918 34),Z3417,(R Z4139 u112 112)⟩,⟨(R u29 Z1025 29),Z2174,Z3739,(R u29 Z1025 29)⟩,⟨Z1288,(R Z2511 u53 53),(R Z3917 u126 126),Z1288⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1369,(R (R Z2641 u119 119) u123 123),Z3948⟩,⟨(R u65 Z452 65),(R u98 Z1739 98),Z2991,(R Z4084 u109 109)⟩,⟨(R u82 Z903 82),(R (R Z2010 u111 111) u119 119),Z3543,(R u82 Z903 82)⟩,⟨(R u82 Z1115 82),Z2235,Z3816,(R u82 Z1115 82)⟩⟩,⟨⟨Z194,(R u32 Z1413 32),Z2690,Z3993⟩,⟨Z546,Z1794,(R (R Z3122 u123 123) u128 128),(R Z4105 u112 112)⟩,⟨Z940,(R Z2059 u112 112),Z3614,Z940⟩,⟨(R u32 Z1184 32),Z2281,Z3861,(R u32 Z1184 32)⟩⟩,⟨⟨Z300,Z1500,Z2768,Z4014⟩,⟨Z615,Z1854,(R u63 (R u32 Z3274 32) 63),(R Z4125 u109 109)⟩,⟨(R u18 Z972 18),(R u34 Z2132 34),Z3670,(R u18 Z972 18)⟩,⟨Z1224,(R u63 Z2388 63),Z3899,Z1224⟩⟩,⟨⟨Z345,(R u34 (R u1 Z1663 1) 34),(R (R Z2906 u119 119) u128 128),(R Z4033 u126 126)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1937 98),Z3447,Z4145⟩,⟨(R u117 Z1053 117),(R Z2195 u59 59),Z3758,(R u117 Z1053 117)⟩,⟨(R u18 Z1302 18),(R u34 (R u18 Z2557 18) 34),Z3922,(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1392 u95 95) u123 123),Z2647,(R Z3952 u112 112)⟩,⟨(R Z509 u66 66),Z1751,Z3086,Z4090⟩,⟨(R u82 Z910 82),Z2019,Z3575,(R u82 Z910 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2242,Z3829,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z211 1),Z1428,Z2699,(R Z3997 u109 109)⟩,⟨Z554,(R u34 Z1801 34),(R Z3201 u61 61),(R Z4111 u121 121)⟩,⟨Z950,Z2067,Z3618,Z950⟩,⟨Z1192,Z2330,Z3874,Z1192⟩⟩,⟨⟨Z329,(R u32 (R u29 Z1504 29) 32),(R u117 Z2783 117),Z4020⟩,⟨(R u29 Z638 29),(R u117 Z1881 117),Z3327,(R (R Z4130 u109 109) u121 121)⟩,⟨(R u18 Z985 18),(R u98 Z2148 98),Z3688,(R u18 Z985 18)⟩,⟨(R Z1234 u96 96),(R u63 Z2399 63),Z3906,(R Z1234 u96 96)⟩⟩,⟨⟨(R Z379 u16 16),(R u98 (R u65 Z1689 65) 98),(R Z2911 u128 128),(R Z4040 u109 109)⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R u98 Z1944 98),Z3488,(R Z4151 u126 126)⟩,⟨(R u18 Z1077 18),Z2205,Z3764,(R u18 Z1077 18)⟩,⟨(R u82 Z1319 82),(R u98 (R u82 Z2583 82) 98),Z3929,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1332 82),(R (R Z2615 u55 55) u59 59),Z3936⟩,⟨(R u1 Z417 1),(R u34 (R Z1729 u2 2) 34),(R (R Z2938 u59 59) u61 61),(R Z4047 u121 121)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1982 u55 55),Z3496,(R Z4157 u126 126)⟩,⟨(R u18 Z1089 18),(R (R Z2222 u111 111) u123 123),Z3787,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1400 32),Z2656,(R Z3960 u126 126)⟩,⟨Z532,Z1777,(R Z3094 u59 59),(R Z4098 u121 121)⟩,⟨Z924,Z2028,Z3589,Z924⟩,⟨Z1161,Z2258,Z3841,Z1161⟩⟩,⟨⟨(R u65 Z232 65),(R Z1441 u96 96),(R u117 Z2736 117),Z4005⟩,⟨Z562,(R u98 Z1827 98),(R u63 Z3267 63),Z4116⟩,⟨Z962,(R (R Z2115 u109 109) u121 121),Z3635,Z962⟩,⟨(R u32 Z1202 32),Z2341,Z3882,(R u32 Z1202 32)⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1516 32),Z2878,(R Z4025 u112 112)⟩,⟨Z671,(R u34 Z1910 34),Z3339,(R Z4135 u112 112)⟩,⟨(R u82 Z1007 82),(R u98 Z2160 98),Z3726,(R u82 Z1007 82)⟩,⟨Z1264,(R Z2460 u16 16),Z3914,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1364 u31 31) u59 59),Z2623,Z3942⟩,⟨(R u65 Z447 65),(R u98 Z1735 98),Z2969,Z4081⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2005 u111 111) u119 119),Z3536,(R Z4165 u121 121)⟩,⟨(R u82 Z1109 82),Z2229,Z3799,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1407 32),Z2678,Z3984⟩,⟨Z542,Z1790,(R (R Z3119 u123 123) u128 128),(R Z4102 u126 126)⟩,⟨Z936,Z2041,Z3595,Z936⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2271 u112 112),Z3854,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R u117 Z2749 117) u119 119),(R Z4011 u121 121)⟩,⟨Z585,(R u98 Z1837 98),(R u63 (R u32 Z3271 32) 63),Z4122⟩,⟨Z967,(R u34 Z2125 34),Z3642,Z967⟩,⟨Z1214,Z2354,Z3886,Z1214⟩⟩,⟨⟨Z342,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R Z2884 u55 55),Z4030⟩,⟨Z722,(R u34 Z1922 34),Z3422,(R (R Z4140 u112 112) u126 126)⟩,⟨(R u29 Z1037 29),(R Z2191 u59 59),Z3741,(R u29 Z1037 29)⟩,⟨(R u18 Z1290 18),(R Z2513 u53 53),Z3918,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨Z88,(R Z1388 u95 95),(R (R Z2642 u119 119) u123 123),Z3949⟩,⟨(R Z483 u2 2),(R u98 Z1742 98),Z3007,(R Z4085 u112 112)⟩,⟨(R u82 Z906 82),Z2011,Z3546,(R u82 Z906 82)⟩,⟨(R u82 Z1120 82),Z2236,Z3817,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1418,Z2691,Z3994⟩,⟨Z548,Z1795,(R Z3198 u61 61),Z4106⟩,⟨Z941,(R Z2063 u112 112),Z3615,Z941⟩,⟨(R u32 Z1187 32),(R Z2297 u61 61),Z3866,(R u32 Z1187 32)⟩⟩,⟨⟨Z307,(R u32 (R u29 Z1501 29) 32),(R Z2776 u53 53),(R Z4015 u126 126)⟩,⟨Z618,Z1867,Z3317,(R Z4126 u109 109)⟩,⟨(R u18 Z974 18),(R u34 Z2134 34),Z3680,(R u18 Z974 18)⟩,⟨Z1227,(R u63 Z2390 63),Z3900,Z1227⟩⟩,⟨⟨(R u79 Z346 79),(R u34 (R u1 Z1666 1) 34),(R (R Z2907 u119 119) u128 128),Z4037⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1938 98),Z3451,Z4146⟩,⟨(R u117 Z1065 117),(R Z2196 u59 59),Z3759,(R u117 Z1065 117)⟩,⟨(R u18 Z1306 18),(R u34 (R u18 Z2560 18) 34),Z3923,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1393 u95 95) u123 123),Z2652,Z3955⟩,⟨Z512,Z1763,Z3087,Z4092⟩,⟨(R u82 Z912 82),Z2020,Z3577,(R u82 Z912 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2247,Z3830,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z212 1),Z1429,(R u125 (R u117 Z2731 117) 125),(R Z3998 u109 109)⟩,⟨(R u79 Z555 79),(R u34 Z1810 34),(R u63 Z3235 63),Z4112⟩,⟨Z951,Z2076,Z3619,Z951⟩,⟨(R u32 Z1196 32),Z2331,Z3875,(R u32 Z1196 32)⟩⟩,⟨⟨Z330,(R u29 Z1507 29),Z2795,Z4021⟩,⟨(R Z640 u15 15),Z1882,Z3328,(R Z4131 u109 109)⟩,⟨(R u82 Z997 82),(R u98 Z2151 98),Z3716,(R u82 Z997 82)⟩,⟨Z1235,Z2446,Z3907,Z1235⟩⟩,⟨⟨(R u80 Z399 80),(R u98 (R u65 Z1692 65) 98),Z2922,(R Z4041 u112 112)⟩,⟨Z830,(R u98 Z1948 98),Z3489,(R Z4152 u126 126)⟩,⟨(R u18 Z1081 18),Z2211,Z3765,(R u18 Z1081 18)⟩,⟨(R u82 Z1322 82),(R u98 (R u82 Z2586 82) 98),(R Z3930 u109 109),(R u82 Z1322 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
