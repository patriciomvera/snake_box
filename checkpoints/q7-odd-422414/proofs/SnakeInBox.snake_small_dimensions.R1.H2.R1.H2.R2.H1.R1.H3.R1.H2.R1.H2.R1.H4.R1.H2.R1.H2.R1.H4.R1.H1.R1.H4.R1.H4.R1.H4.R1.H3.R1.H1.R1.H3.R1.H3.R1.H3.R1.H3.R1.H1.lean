import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s2400952 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16107044899) (lf 90119) (lf 90119)) (lf 62125695688721) (lf 8929206034056162730178) (lf 2072819)) (node (node (lf 13892706443) (lf 133054732320846) (lf 13892706443) (lf 13892706443)) (lf 8120639543) (lf 1117012018962530504) (lf 3309875)) (node (lf 50029725442059) (lf 1876173) (lf 1612345298024710182) (lf 3359079)) (node (lf 7046832169) (lf 14027432139) (lf 13577380161132188794928) (lf 13825064976))) (node (node (node (lf 2617368583) (lf 126455514972206) (lf 2617368583) (lf 2617368583)) (lf 7717953587) (lf 14295916693) (lf 139104664395965)) (node (node (lf 3422724115) (lf 131956025983066) (lf 3422724115) (lf 3422724115)) (lf 3422904347) (lf 14698569883) (lf 3408193)) (node (lf 10335993998) (lf 127008023109831) (lf 66528037642281) (lf 3178861)) (node (lf 3154468875) (lf 12322848423038629232654) (lf 1666395641519816754) (lf 548888))) (node (node (node (lf 11275411590) (lf 133053121708086) (lf 11275411590) (lf 11275411590)) (lf 7852204085) (lf 52232641470487) (lf 3416479)) (node (node (lf 15944596496403) (lf 15435907174) (lf 15944596496403) (lf 15944596496403)) (lf 4094009373) (lf 1135028616763703500) (lf 3342667)) (node (lf 1876137) (lf 7047028745) (lf 59930565173291) (lf 3277173)) (node (lf 7315234829) (lf 62127843418129) (lf 68727597867061) (lf 548892))) (node (node (node (lf 13624500363) (lf 1597546) (lf 13624500363) (lf 13624500363)) (lf 1396146674501828630) (lf 118211594469526) (lf 3260709)) (node (lf 12282159239) (lf 811075) (lf 1089996469384528034) (lf 3473751)) (node (lf 88859811120682653817520134) (lf 120410416455883) (lf 110016382146554406048989228) (lf 3473789)) (node (lf 1360113478899417102) (lf 63228026216531) (lf 66528306077785) (lf 12215148598)))) (node (node (node (node (lf 1138823) (lf 16643981347) (lf 1138823) (lf 1138823)) (lf 7583703081) (lf 8929206034056095482002) (lf 2072701)) (node (node (lf 113811198697607) (lf 14362124374) (lf 113811198697607) (lf 113811198697607)) (lf 3825541145) (lf 50033349713947) (lf 3408183)) (node (lf 14698111123) (lf 47834058006599) (lf 127558852821190) (lf 3506535)) (node (lf 11879653543) (lf 14832771277) (lf 132507057660081) (lf 1875984))) (node (node (node (lf 4765048839) (lf 136351119769646) (lf 4765048839) (lf 4765048839)) (lf 7717937171) (lf 16443482325) (lf 8658067577)) (node (node (lf 3422773267) (lf 15435874405) (lf 3422773267) (lf 3422773267)) (lf 172626681348122) (lf 51133398294557) (lf 3522881)) (node (lf 811043) (lf 8486466157489772093634) (lf 108807751488355205353373736) (lf 3375473)) (node (lf 90068884478223274941366282) (lf 113813078204559) (lf 16443662547) (lf 14630469656))) (node (node (node (lf 2885804043) (lf 13826023502) (lf 2885804043) (lf 2885804043)) (lf 12685058227) (lf 12617996333166656897046) (lf 3547567)) (node (node (lf 12080816274) (lf 138553901154406) (lf 12080816274) (lf 12080816274)) (lf 16912982188) (lf 1576312102422495310) (lf 3457359)) (node (lf 1026919682631073954) (lf 15638012103) (lf 1630362445917470762) (lf 3375481)) (node (lf 15906218155) (lf 132505178595533) (lf 139104933028083) (lf 14630469660))) (node (node (node (lf 24740957921293) (lf 16241942642) (lf 24740957921293) (lf 24740957921293)) (lf 101717107957911) (lf 66526426882121) (lf 3211559)) (node (lf 963870385950048390) (lf 1859779) (lf 893029) (lf 3391835)) (node (lf 100617059360903) (lf 981897982156300482) (lf 132507057627309) (lf 3408255)) (node (lf 97318524510351) (lf 102157552558725185994768402) (lf 13872528070710125199416) (lf 1597603)))) (node (node (node (node (lf 1204363) (lf 100067235512366) (lf 1204363) (lf 1204363)) (lf 97318457409704) (lf 6241853525) (lf 14020102025498824769596)) (node (node (lf 44531361898505) (lf 131955757547606) (lf 44531361898505) (lf 44531361898505)) (lf 136901614297269) (lf 12765561280206010400794) (lf 3522871)) (node (lf 51129237020685) (lf 56630151012359) (lf 127008761233574) (lf 3309929)) (node (lf 11879653513) (lf 8707854109071898132620) (lf 132506990543024) (lf 16241278992))) (node (node (node (lf 13355835527) (lf 113261912113206) (lf 13355835527) (lf 13355835527)) (lf 133602945163411) (lf 1761367) (lf 1056889)) (node (node (lf 10403111059) (lf 16107044965) (lf 10403111059) (lf 10403111059)) (lf 499741) (lf 68725718556701) (lf 3227973)) (node (lf 1859747) (lf 8486466157489704943750) (lf 136904835915977) (lf 3482023)) (node (lf 95668988559498) (lf 114363102445710) (lf 16309182643) (lf 868376))) (node (node (node (lf 10403029131) (lf 14631329882) (lf 10403029131) (lf 10403029131)) (lf 12416622741) (lf 119311441748167) (lf 3424537)) (node (node (lf 30238247673875) (lf 16912449642) (lf 30238247673875) (lf 30238247673875)) (lf 175930450870328) (lf 1777873) (lf 3162451)) (node (lf 30239321546759) (lf 8560262142083443769480) (lf 68727060930667) (lf 3473785)) (node (lf 15906349229) (lf 16174948557) (lf 134706483601589) (lf 868380))) (node (node (node (lf 13691617421) (lf 16913031292) (lf 13691617421) (lf 13691617421)) (lf 101167352135846) (lf 66526426767385) (lf 3391789)) (node (lf 10330428896601853558792) (lf 11953940565911115726914) (lf 1941733) (lf 3539291)) (node (lf 6715398561535624495238) (lf 1679437) (lf 1135037413527748780) (lf 3539327)) (node (lf 96768768688270) (lf 133605092925651) (lf 136905641238713) (lf 14362632278)))) (node (node (node (node (lf 1597587) (lf 117659421818926) (lf 1597587) (lf 1597587)) (lf 1466419) (lf 102762974726248130400632852) (lf 16980549821)) (node (node (lf 10035389090457605750796) (lf 14630559834) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 136351858475176) (lf 121510733439131) (lf 3506491)) (node (lf 10478164998020038557708) (lf 127007486189767) (lf 62129454243881) (lf 3441003)) (node (lf 1400875) (lf 12322848423588720623686) (lf 64329148555347) (lf 286744))) (node (node (node (lf 7305658333200028598407) (lf 15369420854) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3825639475) (lf 52232775721031) (lf 3195139)) (node (node (lf 14161240211) (lf 16643981413) (lf 14161240211) (lf 14161240211)) (lf 8389107757) (lf 14832853197) (lf 3162439)) (node (lf 1417379) (lf 7047028807) (lf 136904835670185) (lf 3424627)) (node (lf 3020251149) (lf 44535523155985) (lf 66528306159701) (lf 16912449560))) (node (node (node (lf 11476787339) (lf 1876163) (lf 11476787339) (lf 11476787339)) (lf 1499191) (lf 118761685926086) (lf 3522845)) (node (node (lf 47832447000599) (lf 136355683172466) (lf 47832447000599) (lf 47832447000599)) (lf 1597507) (lf 106993846205060452603936802) (lf 3391829)) (node (lf 56628003266567) (lf 50033081278475) (lf 68726792478765) (lf 3375485)) (node (lf 26941189349415) (lf 50033618231379) (lf 9150688575524852891828) (lf 16912449564))) (node (node (node (lf 25839664226311) (lf 15369617486) (lf 25839664226311) (lf 25839664226311)) (lf 1515577) (lf 16711885015) (lf 3457327)) (node (lf 1269787) (lf 1679561) (lf 56631493189671) (lf 3514795)) (node (lf 3288670247) (lf 6241787981) (lf 62129722499121) (lf 11677319184)) (node (lf 3288719405) (lf 133604958691475) (lf 136905574121656) (lf 15435874339))))) (node (node (node (node (node (lf 548871) (lf 16107462768) (lf 548871) (lf 548871)) (lf 3288702993) (lf 8043744303020015894674) (lf 2072795)) (node (node (lf 113811198697611) (lf 136353267253326) (lf 113811198697611) (lf 113811198697611)) (lf 66524279136281) (lf 1794139) (lf 3326259)) (node (lf 6107144219) (lf 1876181) (lf 128108608643271) (lf 3408231)) (node (lf 7046897705) (lf 14832738507) (lf 13577380161131920359472) (lf 14362001424))) (node (node (node (lf 4764852231) (lf 11677810734) (lf 4764852231) (lf 4764852231)) (lf 63225475784723) (lf 14832836821) (lf 1139544861982818492)) (node (node (lf 1812127763) (lf 133055537627226) (lf 1812127763) (lf 1812127763)) (lf 172627352502314) (lf 14698504347) (lf 3440961)) (node (lf 319523) (lf 118211393151111) (lf 62129453998121) (lf 3244397)) (node (lf 7181033515) (lf 114912858300615) (lf 1666395641519685682) (lf 1597464))) (node (node (node (lf 13423149193) (lf 136351656640566) (lf 13423149193) (lf 13423149193)) (lf 7852236853) (lf 47834326425623) (lf 3449251)) (node (node (lf 46732801122323) (lf 131956831289446) (lf 46732801122323) (lf 46732801122323)) (lf 8389107741) (lf 6376087639) (lf 3359055)) (node (lf 1482925) (lf 99135754527527676485877768) (lf 59930564976683) (lf 3309941)) (node (lf 90673421238059478307651596) (lf 62127843385361) (lf 66528305913909) (lf 1597468))) (node (node (node (lf 7453250302387237781643) (lf 16107044931) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1396146674501730326) (lf 1777753) (lf 3309861)) (node (lf 14429642887) (lf 1630403) (lf 1876069) (lf 3490135)) (node (lf 100617059377319) (lf 113813212455051) (lf 110016824881924623227781164) (lf 3539325)) (node (lf 1360113478899384334) (lf 50033618214931) (lf 66528306077753) (lf 548899)))) (node (node (node (node (lf 1204359) (lf 16644333688) (lf 1204359) (lf 1204359)) (lf 7583703057) (lf 1744981) (lf 68726792364093)) (node (node (lf 13892968591) (lf 15369683030) (lf 13892968591) (lf 13892968591)) (lf 8120639529) (lf 12765570287955625001034) (lf 3424567)) (node (lf 14698111115) (lf 56630151028807) (lf 127558852821158) (lf 3539303)) (node (lf 12416524455) (lf 15906513101) (lf 132506789224625) (lf 15435874320))) (node (node (node (lf 11208302727) (lf 138550143057966) (lf 11208302727) (lf 11208302727)) (lf 92487031301390908245950482) (lf 14832803989) (lf 8658067569)) (node (node (lf 5570256915) (lf 15436914790) (lf 5570256915) (lf 5570256915)) (lf 1548349) (lf 68725718605901) (lf 3547567)) (node (lf 1368227) (lf 7896134315035445444742) (lf 136905372803303) (lf 3408241)) (node (lf 96218878664843) (lf 114363102478534) (lf 16443662515) (lf 827416))) (node (node (node (lf 5033287691) (lf 14362001475) (lf 5033287691) (lf 5033287691)) (lf 12148170901) (lf 12617969311018801217558) (lf 3383707)) (node (node (lf 14228299922) (lf 16107044970) (lf 14228299922) (lf 14228299922)) (lf 4094107697) (lf 14832836817) (lf 3490127)) (node (lf 1368103) (lf 14564335817) (lf 1630362445917274154) (lf 3408249)) (node (lf 12685025453) (lf 14027448521) (lf 136905641320661) (lf 827420))) (node (node (node (lf 42333143965709) (lf 16643981379) (lf 42333143965709) (lf 42333143965709)) (lf 101717107859607) (lf 48934106505241) (lf 3309863)) (node (lf 31337759301653) (lf 598083) (lf 958565) (lf 3440987)) (node (lf 127005875364007) (lf 927853687049044106) (lf 1135039063399366860) (lf 3441023)) (node (lf 97318524477583) (lf 102158438002440724053245970) (lf 13872528070710125068344) (lf 13825064995)))) (node (node (node (node (lf 1335435) (lf 11677491246) (lf 1335435) (lf 1335435)) (lf 131953275027628) (lf 5973385237) (lf 14020102025498287898684)) (node (node (lf 44533509398543) (lf 133055269191766) (lf 44533509398543) (lf 44533509398543)) (lf 136901614297257) (lf 12765570287405265141786) (lf 3359035)) (node (lf 10478020865789331144716) (lf 56630687883271) (lf 1908841) (lf 3342697)) (node (lf 15637815465) (lf 1695823) (lf 132506722107568) (lf 16643981328))) (node (node (node (lf 11208417415) (lf 117659958689846) (lf 11208417415) (lf 11208417415)) (lf 819754100241744018) (lf 52232775721043) (lf 1056881)) (node (node (lf 12013723795) (lf 16108003440) (lf 12013723795) (lf 12013723795)) (lf 1024061) (lf 68725718491165) (lf 3260741)) (node (lf 434217) (lf 1646665) (lf 136904835915945) (lf 3539313)) (node (lf 1417261) (lf 113813011087502) (lf 1099011914909499570) (lf 16107044888))) (node (node (node (lf 11476770955) (lf 827459) (lf 11476770955) (lf 11476770955)) (lf 16443187381) (lf 119311441748119) (lf 3522841)) (node (node (lf 47830433718291) (lf 133057014022256) (lf 47830433718291) (lf 47830433718291)) (lf 175930450870320) (lf 14765719760) (lf 3277139)) (node (lf 56628540153895) (lf 1663051) (lf 62129722712141) (lf 3539321)) (node (lf 15906218125) (lf 16174948553) (lf 139104933028053) (lf 16107044892))) (node (node (node (lf 1171471) (lf 117661569302606) (lf 1171471) (lf 1171471)) (lf 101167352135830) (lf 14564384981) (lf 3359023)) (node (lf 10330573028832560988180) (lf 1646787) (lf 2007269) (lf 3277149)) (node (lf 8486285992611741450374) (lf 5436448843) (lf 1974385) (lf 196624)) (node (lf 96768768655502) (lf 118211795902611) (lf 136905641107641) (lf 14630469667)))) (node (node (node (node (lf 873787397950750854) (lf 119858445107246) (lf 873787397950750854) (lf 873787397950750854)) (lf 3691421747) (lf 14564368595) (lf 16980484317)) (node (node (lf 10035389090457605750792) (lf 15369715802) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 136351858458792) (lf 14832853195) (lf 3522875)) (node (lf 1269911) (lf 113812943986823) (lf 66527500755017) (lf 3457387)) (node (lf 3154485291) (lf 12322785372643846045710) (lf 64329148555315) (lf 1335320))) (node (node (node (lf 13745036271623) (lf 126456051843126) (lf 13745036271623) (lf 13745036271623)) (lf 3557187605) (lf 52232775720983) (lf 3293443)) (node (node (lf 14161436819) (lf 16644874360) (lf 14161436819) (lf 14161436819)) (lf 8389107741) (lf 16980353243) (lf 3211591)) (node (lf 1482915) (lf 5973352521) (lf 8855486620552901755048) (lf 3473779)) (node (lf 7315234859) (lf 62127843434569) (lf 66528306159669) (lf 1335324))) (node (node (node (lf 13624270987) (lf 15435874371) (lf 13624270987) (lf 13624270987)) (lf 31339772796967) (lf 972895731106496662) (lf 3178789)) (node (node (lf 12282159251) (lf 138554706460786) (lf 12282159251) (lf 12282159251)) (lf 581699) (lf 106994141352965631956762658) (lf 3359063)) (node (lf 56628540137479) (lf 58829174300683) (lf 68727060930637) (lf 3391869)) (node (lf 26941189349391) (lf 63227757764691) (lf 9298262528114529304756) (lf 11677319203))) (node (node (node (lf 43431850270727) (lf 126457662455886) (lf 43431850270727) (lf 43431850270727)) (lf 3825655861) (lf 136903762043081) (lf 3506479)) (node (lf 1946378259) (lf 1745097) (lf 1612345848116297798) (lf 3162467)) (node (lf 3825541159) (lf 7315529805) (lf 62129454063665) (lf 12214255632)) (node (lf 3288719401) (lf 133605361377491) (lf 136905573990584) (lf 15436374118))))) (node (node (node (node (node (lf 548875) (lf 16241279011) (lf 548875) (lf 548875)) (lf 7583703085) (lf 8929188018558074372242) (lf 1990875)) (node (node (lf 11745222791) (lf 138552290541646) (lf 11745222791) (lf 11745222791)) (lf 3825639449) (lf 52233044189267) (lf 3391797)) (node (lf 6107127827) (lf 1026937276964864194) (lf 128108608643239) (lf 3424615)) (node (lf 7046766601) (lf 15906480331) (lf 132507057856721) (lf 14630469648))) (node (node (node (lf 2617434119) (lf 131953073193006) (lf 2617434119) (lf 2617434119)) (lf 3691405331) (lf 16443449557) (lf 1056863)) (node (node (lf 3422740499) (lf 136354072559706) (lf 3422740499) (lf 3422740499)) (lf 172627352502298) (lf 990912328639266970) (lf 3473729)) (node (lf 352291) (lf 127007486173319) (lf 108807456308923179341512744) (lf 3342701)) (node (lf 58827026554891) (lf 114912858300559) (lf 1666395090623021106) (lf 13825064984))) (node (node (node (lf 1138699) (lf 138550679928886) (lf 1138699) (lf 1138699)) (lf 93091568025198314593337364) (lf 52232641372183) (lf 3482023)) (node (node (lf 29139004497941) (lf 133056342933606) (lf 29139004497941) (lf 29139004497941)) (lf 12685050028) (lf 6376087631) (lf 3408207)) (node (lf 1876141) (lf 14027399367) (lf 58830516477995) (lf 3342709)) (node (lf 11879686315) (lf 12396716465226540220488) (lf 112434528969722038816768052) (lf 13825064988))) (node (node (node (lf 1155085) (lf 16107724912) (lf 1155085) (lf 1155085)) (lf 1396146124410372118) (lf 66526426882133) (lf 3326245)) (node (lf 14429905047) (lf 1663171) (lf 827491) (lf 3539287)) (node (lf 127005338443943) (lf 120410282221707) (lf 139104396091597) (lf 3359103)) (node (lf 1360112928808026126) (lf 63227757748243) (lf 66527500640313) (lf 1597475)))) (node (node (node (node (lf 1335431) (lf 16912449571) (lf 1335431) (lf 1335431)) (lf 132503030849709) (lf 6241820755) (lf 14020102025498824900700)) (node (node (lf 927837190347636870) (lf 126458199326806) (lf 927837190347636870) (lf 927837190347636870)) (lf 8120639513) (lf 12765570287955625000986) (lf 3473719)) (node (lf 119857170497674) (lf 56630687948871) (lf 1044962122311188646) (lf 3211625)) (node (lf 15637749927) (lf 15906611405) (lf 132506990739664) (lf 868368))) (node (node (node (lf 10134610055) (lf 12214362166) (lf 10134610055) (lf 10134610055)) (lf 100617462112403) (lf 16443416725) (lf 1056893)) (node (node (lf 5570453523) (lf 868453) (lf 5570453523) (lf 5570453523)) (lf 499765) (lf 51133398229021) (lf 3178821)) (node (lf 1400995) (lf 8486430125394151096454) (lf 132506789404873) (lf 3441009)) (node (lf 95669055742114) (lf 936862535504150670) (lf 16309313747) (lf 1875992))) (node (node (node (lf 2885902347) (lf 14362894422) (lf 2885902347) (lf 2885902347)) (lf 16443154611) (lf 12617996333166656798742) (lf 3457297)) (node (node (lf 14228553877) (lf 16241279082) (lf 14228553877) (lf 14228553877)) (lf 175925887434800) (lf 1810649) (lf 3539279)) (node (lf 30239724216359) (lf 15638077641) (lf 1630361895557480490) (lf 3424633)) (node (lf 11879686285) (lf 132505178595529) (lf 136905641320629) (lf 1875996))) (node (node (node (lf 11543879818) (lf 16644595832) (lf 11543879818) (lf 11543879818)) (lf 100617327796375) (lf 66526426882073) (lf 3424553)) (node (lf 48929945346069) (lf 630851) (lf 1876195) (lf 3473755)) (node (lf 127005338427527) (lf 981896882577490058) (lf 1135039063399366828) (lf 3473791)) (node (lf 96218744414351) (lf 102158438020455122562727954) (lf 13872528070709319761976) (lf 13825761358)))) (node (node (node (node (lf 1597579) (lf 13087653934) (lf 1597579) (lf 1597579)) (lf 131953275027624) (lf 7852499029) (lf 16980549869)) (node (node (lf 44531361882121) (lf 136353804124246) (lf 44531361882121) (lf 44531361882121)) (lf 101717040857256) (lf 121510733439179) (lf 3391803)) (node (lf 10478164998020038606868) (lf 98530627489893313900199942) (lf 66528037642343) (lf 3359083)) (node (lf 12416524425) (lf 52232238784587) (lf 1085497268139327664) (lf 16912449552))) (node (node (node (lf 13355901063) (lf 119858981978166) (lf 13355901063) (lf 13355901063)) (lf 1089970077883973778) (lf 48934106587207) (lf 3162371)) (node (node (lf 14161207443) (lf 16241279077) (lf 14161207443) (lf 14161207443)) (lf 4094074909) (lf 12839492372788570325020) (lf 3293509)) (node (lf 10773348927599370633250) (lf 5436416071) (lf 136905372803273) (lf 3359091)) (node (lf 3288703019) (lf 1712209) (lf 2007157) (lf 16241279000))) (node (node (node (lf 13624254603) (lf 1876035) (lf 13624254603) (lf 13624254603)) (lf 12685058197) (lf 119311441649815) (lf 3375389)) (node (node (lf 30238247673863) (lf 136355548954736) (lf 30238247673863) (lf 30238247673863)) (lf 175930450837552) (lf 1859683) (lf 3293523)) (node (lf 30239724199943) (lf 50033081294923) (lf 62129722712109) (lf 3187075)) (node (lf 8707709976289488486540) (lf 1080978823360118984) (lf 139104933028021) (lf 16241279004))) (node (node (node (lf 25839664226315) (lf 119860592590926) (lf 25839664226315) (lf 25839664226315)) (lf 101167352037526) (lf 136903762043093) (lf 3408175)) (node (lf 10330573028832560988168) (lf 1679555) (lf 1892455) (lf 3318163)) (node (lf 8486322021408760414342) (lf 6241755211) (lf 62129722695761) (lf 229392)) (node (lf 96218677297294) (lf 133605361361107) (lf 136904835801273) (lf 14631067738)))) (node (node (node (node (lf 1105927) (lf 11677769774) (lf 1105927) (lf 1105927)) (lf 63225610018867) (lf 14832804051) (lf 16980484285)) (node (node (lf 10035389090457605734408) (lf 126458467762266) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 4094058539) (lf 121510733373595) (lf 3350935)) (node (lf 1269903) (lf 127008023060679) (lf 66527500754985) (lf 3506539)) (node (lf 58827026571307) (lf 12322848423588720623630) (lf 64329148424243) (lf 11677319192))) (node (node (node (lf 22541666230281) (lf 12214681654) (lf 22541666230281) (lf 22541666230281)) (lf 7852171315) (lf 48934106488855) (lf 3326211)) (node (node (lf 7748434236364146507923) (lf 16912449637) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094074909) (lf 16980353237) (lf 3490121)) (node (lf 1417385) (lf 7047094345) (lf 9150634525732254580904) (lf 3506547)) (node (lf 7315267629) (lf 44535523123217) (lf 68727329415221) (lf 11677319196))) (node (node (node (lf 11476885643) (lf 15436636262) (lf 11476885643) (lf 11476885643)) (lf 31339772698647) (lf 118761685926038) (lf 3195173)) (node (node (lf 14429642899) (lf 138555109113976) (lf 14429642899) (lf 14429642899)) (lf 614467) (lf 106994141370980030466244642) (lf 3408215)) (node (lf 88858040197222780681601030) (lf 58829979607051) (lf 68727060930605) (lf 3416479)) (node (lf 26941189316623) (lf 63228026200147) (lf 9298276040562678857908) (lf 11678277678))) (node (node (node (lf 43433863553039) (lf 13825294414) (lf 43433863553039) (lf 43433863553039)) (lf 3825655849) (lf 16711885013) (lf 3522863)) (node (lf 50029725442067) (lf 1876169) (lf 1612345848116297766) (lf 3309923)) (node (lf 7046766631) (lf 7315628109) (lf 13577380161132188991568) (lf 548880)) (node (lf 3288719377) (lf 120410953375891) (lf 136904768684216) (lf 868387))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241680498) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670225) (lf 8929206032956583854226) (lf 16913416410)) (node (node (lf 13892706439) (lf 119861129461846) (lf 13892706439) (lf 13892706439)) (lf 8120639541) (lf 51133398278219) (lf 3359031)) (node (lf 6107127819) (lf 1630279) (lf 128108608413863) (lf 3457383)) (node (lf 89464347826477860678582280) (lf 13758980237) (lf 132507057856689) (lf 827408))) (node (node (node (lf 4764917767) (lf 133052584837166) (lf 4764917767) (lf 4764917767)) (lf 7717969971) (lf 14564368533) (lf 25636634718)) (node (node (lf 5570224147) (lf 138553095848026) (lf 5570224147) (lf 5570224147)) (lf 172627352436762) (lf 1810525) (lf 3506497)) (node (lf 417827) (lf 127008023044231) (lf 108807751456828358694338600) (lf 3285391)) (node (lf 7181000715) (lf 114912858267791) (lf 16443662563) (lf 14362001432))) (node (node (node (lf 1812062219) (lf 13825065027) (lf 1812062219) (lf 1812062219)) (lf 12416622771) (lf 12617996333166656897094) (lf 3514795)) (node (node (lf 46731190542357) (lf 136354877866086) (lf 46731190542357) (lf 46731190542357)) (lf 16912982196) (lf 6376054863) (lf 3440975)) (node (lf 1876149) (lf 14564270279) (lf 1630362445917470794) (lf 3252619)) (node (lf 12684992683) (lf 14027448525) (lf 112434676557187076642734132) (lf 14362001436))) (node (node (node (lf 15944059559947) (lf 16241279043) (lf 15944059559947) (lf 15944059559947)) (lf 101717107957927) (lf 48934106603545) (lf 3162407)) (node (lf 118209782145159) (lf 1728707) (lf 860261) (lf 3359067)) (node (lf 127005875314855) (lf 120410416439435) (lf 139104396091565) (lf 3383707)) (node (lf 97318524510375) (lf 63228026183699) (lf 13872528070710125199448) (lf 1335363)))) (node (node (node (node (lf 1597575) (lf 16912769148) (lf 1597575) (lf 1597575)) (lf 132503030849705) (lf 7852433491) (lf 14020102025498824900668)) (node (node (lf 44531361898509) (lf 14362165334) (lf 44531361898509) (lf 44531361898509)) (lf 66524279021593) (lf 12765570287955624935450) (lf 3506487)) (node (lf 51129237069845) (lf 47834057990151) (lf 127558852591782) (lf 3228009)) (node (lf 12416589993) (lf 14832738445) (lf 132506990739632) (lf 16107044880))) (node (node (node (lf 11208351879) (lf 13087719478) (lf 11208351879) (lf 11208351879)) (lf 133602945179827) (lf 9003002018649834406036) (lf 8658034801)) (node (node (lf 12013707411) (lf 1876074) (lf 12013707411) (lf 12013707411)) (lf 499757) (lf 68725718605853) (lf 3195205)) (node (lf 1466531) (lf 8486466154191170060422) (lf 132506789404841) (lf 3457393)) (node (lf 94569476931722) (lf 114363102478478) (lf 16309313715) (lf 15435874328))) (node (node (node (lf 9597722763) (lf 14630469699) (lf 9597722763) (lf 9597722763)) (lf 12685090997) (lf 12617996332616565440534) (lf 3522833)) (node (node (lf 1237015) (lf 16643981418) (lf 1237015) (lf 1237015)) (lf 1441222253529727024) (lf 1810641) (lf 3211601)) (node (lf 56628003282983) (lf 15638143177) (lf 1941613) (lf 3449251)) (node (lf 15906250925) (lf 16174948559) (lf 139104664576213) (lf 15435874332))) (node (node (node (lf 13691363466) (lf 16912449603) (lf 13691363466) (lf 13691363466)) (lf 828762948696850582) (lf 66526426865689) (lf 3244331)) (node (lf 48929945329673) (lf 630857) (lf 1908965) (lf 3490139)) (node (lf 127005875298439) (lf 981897982089117834) (lf 1080994217999302828) (lf 3506559)) (node (lf 96768768688294) (lf 120410953392339) (lf 136905641238745) (lf 14362001443)))) (node (node (node (node (lf 1335443) (lf 113261375242286) (lf 1335443) (lf 1335443)) (lf 131953275011240) (lf 7852433429) (lf 16980549853)) (node (node (lf 10035244958226898321416) (lf 138552827412566) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 136351858475188) (lf 14832853203) (lf 3473723)) (node (lf 10478164998020038606860) (lf 118211393167559) (lf 62129454243913) (lf 3391851)) (node (lf 15637881001) (lf 52232104534087) (lf 1990771) (lf 229400))) (node (node (node (lf 13356032135) (lf 12214640694) (lf 13356032135) (lf 13356032135)) (lf 1482805) (lf 48934106587159) (lf 3187075)) (node (node (lf 12013756563) (lf 16242221170) (lf 12013756563) (lf 12013756563)) (lf 8389107765) (lf 14832853205) (lf 3342661)) (node (lf 1384611) (lf 5973286983) (lf 136905372803241) (lf 3391859)) (node (lf 4094009387) (lf 62127843434573) (lf 68727597867123) (lf 16643981336))) (node (node (node (lf 10403045515) (lf 1597541) (lf 10403045515) (lf 10403045515)) (lf 9002857885867424759956) (lf 118211661586583) (lf 3391773)) (node (node (lf 47830433718279) (lf 138554572243056) (lf 47830433718279) (lf 47830433718279)) (lf 1441222253529727024) (lf 63229100089443) (lf 3342675)) (node (lf 56628540203047) (lf 58829979639883) (lf 68726792478797) (lf 3219847)) (node (lf 1433647) (lf 1728595) (lf 136905641074869) (lf 16643981340))) (node (node (node (lf 43431850270731) (lf 13825253454) (lf 43431850270731) (lf 43431850270731)) (lf 100617260679318) (lf 14564384969) (lf 3440943)) (node (lf 10330573028832560971784) (lf 1745091) (lf 57731273252903) (lf 3342687)) (node (lf 1384489) (lf 7315497035) (lf 62129722695729) (lf 1335312)) (node (lf 1450033) (lf 120410819158163) (lf 136905574121688) (lf 1876131)))) (node (node (node (node (lf 1543626759) (lf 15369355310) (lf 1543626759) (lf 1543626759)) (lf 3557187603) (lf 16443416787) (lf 139104664527069)) (node (node (lf 1204243) (lf 14630600794) (lf 1204243) (lf 1204243)) (lf 4093992987) (lf 14698569931) (lf 3375425)) (node (lf 1237135) (lf 118210990497927) (lf 66528037642313) (lf 3539307)) (node (lf 7181017131) (lf 12322848423588720590862) (lf 1666395641519816786) (lf 12214255640))) (node (node (node (lf 40133852274697) (lf 131953610063926) (lf 40133852274697) (lf 40133852274697)) (lf 4094107701) (lf 52232641470535) (lf 3350935)) (node (node (lf 1220629) (lf 16913309820) (lf 1220629) (lf 1220629)) (lf 8389107765) (lf 16980353229) (lf 3260747)) (node (lf 1482921) (lf 7047159881) (lf 9150666052578913616040) (lf 3178869)) (node (lf 7315365933) (lf 62127843434513) (lf 68727597867093) (lf 12214255644))) (node (node (node (lf 13624369291) (lf 868419) (lf 13624369291) (lf 13624369291)) (lf 1396146674501828646) (lf 118761685827734) (lf 3227941)) (node (lf 118209782145171) (lf 680003) (lf 1035953273856082082) (lf 3424599)) (node (lf 88859811084653856798556166) (lf 99739700883462732043010058) (lf 62129722466349) (lf 3441021)) (node (lf 1360113478899417126) (lf 63227623530515) (lf 2039929) (lf 12214255651))) (node (node (node (lf 11745222795) (lf 131955220676686) (lf 11745222795) (lf 11745222795)) (lf 3825655833) (lf 16711885001) (lf 3162419)) (node (lf 1946378251) (lf 1745101) (lf 1612345848116068390) (lf 3342691)) (node (lf 3825606697) (lf 7315496973) (lf 13577380161132188991536) (lf 1597456)) (node (lf 7583703087) (lf 133605092909203) (lf 1121530463204868280) (lf 1335402))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1de246fc3fb08b1 0x13ea470c20b03fe 0x13f2471c2db05c2 0xc12472c1230252) (w 0xd141d748e78696 0x82c3c948e98766 0x23b6470858291d7 0x1a7c380c7670e01)) (q (w 0x23c63a7867691df 0x1aa2479c7670d3d 0x1d3c3a646a98c92 0x1cb247bc6a311eb) (w 0xb523a6c74d0e9e 0x1d9c33948f98416 0x23f628a85e691f7 0x23fe32587650c4d))) (q (q (w 0x1d92480c7670e91 0x1c043a449038ece 0x145447e84fb120b 0x24263b38692920f) (w 0x4d435a86f50cc5 0x1914383490b85e2 0x1d22487c501121b 0x240e47e86271206)) (q (w 0xb54339c8f30ce5 0x240648086869223 0x14fa489c27904e5 0xb41d84915831a) (w 0x24661c088e6922f 0x1d9c394491b8762 0x77a48fc765123b 0x23ec394492182ae)))) (q (q (q (w 0xb52492c1df1247 0x1dbc313492783fe 0x24ae15887d29253 0x7ca496c0cf04e5) (w 0x246c1d9492f8116 0x24c628a88ec9237 0x160a499c1a303c1 0x1d5433f49358bca)) (q (w 0x19fe09a822b0cb6 0x97a49bc0e50241 0x141c29e49398502 0xacc167493b8692) (w 0x24fe12985dc927b 0x25062c9838b0b1d 0x14542f6874d0afd 0xc123a6c6290aa2))) (q (q (w 0x250e1a2832d0792 0x1544450820d0b1d 0x91c11949458a9e 0x2526484869e928f) (w 0x142a4a5c52b0b1d 0x1fc400d494d82d6 0x22c418494f909a 0x1fc00d49519022)) (q (w 0x204441787e112a7 0x21c44a9882a92ab 0x1cc43644953901e 0x1b2a4abc76d0d93) (w 0x19ee33d86cb8df2 0x1a824acc6430d15 0xb4c4adc75b0eba 0x1b9e3b386e692bb))))) (q (q (q (q (w 0x1a524afc6470d31 0x257c37749618eba 0x21443fa801a92bf 0x258e37387588feb) (w 0x259645384c3112d 0x259e40788710035 0x189a4b4c3210755 0x12f4182476b8ed6)) (q (w 0x22c43a496b897e 0x131c443496d9036 0x191433c496f898a 0x25ce35281e312e3) (w 0xc124bac8fb0eb1 0x130c41a4977878e 0x130c44d49799066 0x1fdc00d497b9116))) (q (q (w 0x1a1a4bec3050fef 0x23dc2f5497f8ece 0x260e4bf869e9303 0x191c347498584c6) (w 0x1b7e3a786de8c8f 0x6a4c3c7670db5 0x1db23f0c82f0fc2 0x78c31386790e62)) (q (w 0x19f6324867c8cf3 0x1b7c363498983c6 0x26360d581f09317 0x1d6a4c7c16b04ed) (w 0x6340a449918eba 0x1b6e47986da9327 0x5224cac08b03e1 0xbc23f8c88b0fe2)))) (q (q (q (w 0x203c0a449978d5a 0x18fc332480f917e 0x17344c9463f826a 0x4ac2fd85fd09e6) (w 0x264e1fe845c8ccb 0x2666095812f04ed 0x11824cdc07f0241 0x4824cec2e305ce)) (q (w 0x25cc169499f8116 0x268e084801a9343 0x1ba24d2c7670d85 0x269e36e86e98eba) (w 0xf4426949a9891a 0x174c29a896b060a 0x235a4d5c5fb0bfa 0x22524d6c8c90a56))) (q (q (w 0xf3c46b49af8c62 0x21e44b549b1910a 0x26ce1e783d31092 0x16424dac5c90bed) (w 0x243437049b78aca 0x1a2a4ddc4ff1373 0x9e42fd468b91e2 0x26f6171832e91e3)) (q (w 0x143a4dfc74f0d8d 0x5ac0fa49c182d6 0xebc19780611387 0x22724e2c0830762) (w 0x272646289c787c2 0x272e15982b10fb1 0x189c16988f30ec9 0x1f3a4e6c2c311e7)))))) (q (q (q (q (q (w 0xac43ea49cf8562 0x1ef4161882a93a3 0xb8c174851093a7 0x275e28a84fe93ab) (w 0x1f763ee88150035 0x26664ce89990035 0x1fb642487ed0035 0x11724a1c9430b25)) (q (w 0x4ac0b949d987e6 0x163c1a6853c82e7 0x1be43b749db8b22 0x13bc27985f88edf) (w 0x277e322872e93bb 0x1d2438ac7670e29 0x278e19283b093c3 0x279615d81a3054d))) (q (q (w 0xa5e14c813f052d 0xb5214cc1fd05a9 0x25ce31281fd12e6 0x1cd24f3c74f0e71) (w 0x63c10847358ece 0x27ae4ad82d093d3 0x27be16189ed8c22 0x27c641a81571139)) (q (w 0x1ca24f9c15712e5 0x1d242f649f58e6a 0x27e61da83b093ef 0x1d2a4fdc4f10ae1) (w 0x17a4306874b9322 0x27fe34f82d093fb 0xb44500c9490549 0x794345825e9407)))) (q (q (q (w 0x18d2502c2270346 0x1c32d8a078eaa 0x6740d28a09826a 0x28362dc85ea9417) (w 0x1642507c75d0e6d 0x68c0f24a1183ee 0x1cdc3ae87029427 0x285614088ce8e6f)) (q (w 0xb4a50bc2c305a5 0xacc50cc1e10ce6 0x1a50dc62503fa 0x26f231ac6370c6a) (w 0x26443954637868a 0x287e01a83b0943b 0x17b2510c5b50c1d 0xeba480c2631202))) (q (q (w 0xd9c31bc3b30c6e 0x28964a482d29447 0x98c343864b13fd 0x289e0e281ae8d0f) (w 0x28a634a875d0ce9 0x28ae13f82810f6d 0xb44516c949054d 0x20a2517c6250566)) (q (w 0xf341824a318346 0x1926324869a9467 0x48234dc2bb0c21 0x55c2804a35819e) (w 0x28e6322868c946f 0x7d43498199054d 0xa0416a464b8c96 0x28ee28a85ec8d27))))) (q (q (q (q (w 0x1a92361c91d0d85 0x6640fa46458c8a 0xac4501491d8296 0x19143974a038c4a) (w 0x280a397c2d50c8b 0x89c2d24a3d844e 0x290621285d8947f 0xb44521c98304c1)) (q (w 0x291e398871a948b 0x72c0f84a498d2e 0x6240f84a4b838e 0x1c1e51c8706949b) (w 0x152a51cc2270549 0x1d7438b4a4f8346 0x1522529c68914a3 0x1012524c2a71492))) (q (q (w 0xf341d84a55883e 0x1ce43a7871894af 0xa8a39cc59f0a8e 0x14b42c64a598c92) (w 0x248e49181e094b7 0x1b4252ec54f0b19 0x297e35686d18eaa 0x13ea530c2f107d2)) (q (w 0x16dc4424a638a26 0x229443689a294cb 0x299e1e784d29347 0x29a6043808b0fb9) (w 0x1e3a47cc62511f1 0x17b2535c82503fa 0x7fc5354a6d88da 0x23845354a6f83ae)))) (q (q (q (w 0x28ee3128a3a94d7 0x184a538c14b04c5 0xfdc2524a738aa2 0x21c019812094eb) (w 0xc5c239830494ef 0x117a53cc46108ba 0x117a53dc477062e 0x106c20e84d30746)) (q (w 0x29f653d8a79060a 0x1c142a683970a01 0x19dc32086430e2e 0x135c0d181e50cea) (w 0x19062508120872f 0x1c12321c5510b01 0x62c13946778e9e 0xc841d9471782e6))) (q (q (w 0x2a0602b83ae94ff 0x134a541c4b90609 0xdc2304a85896e 0x108c1824a878066) (w 0x2a2e04583ae9513 0x85a546c3170755 0x64c29e4a8f8286 0xc12548c58d0b22)) (q (w 0x1182549c47308ee 0xd141824a958646 0x2a5e269845f0702 0x2a66131868b03bd) (w 0x116a54dc47f0609 0x153c508445b9526 0x2a7610c82769423 0x116a54fc13d0535))))))) (q (q (q (q (q (q (w 0x117a22dc383092a 0x107418244959526 0x17f412985da9543 0x12dc5414aa38bee) (w 0x2a9e24b845c954b 0x84a4c4c9890ea5 0xa52109c215027a 0x1c1c1314215831e)) (q (w 0x16d42fb470789fe 0x17f2555c5131553 0x65c29d4aad8a26 0x17f2557c5f70bf6) (w 0x6ac10b818f0326 0x152a558c1f303ea 0x47c1d74ab3948e 0x25de1e58976956b))) (q (q (w 0x8040d189230b01 0x21840398a690aa2 0x219430183b310e2 0xeac1da83cf0efe) (w 0x189400a801905c6 0x7844ba8612956f 0x25d631281a30aa2 0xeaa55cc08b0765)) (q (w 0x262451d4abb879e 0x6340b8498982ae 0x262442e89d50a12 0x20bc3d1886d0506) (w 0x1164072846308f2 0xba417187e9133a 0x3c00a80190fba 0x219410083b300e6)))) (q (q (q (w 0x1dfc55c87dd1576 0xb8c42884c3109a 0x262600780150032 0x2af63fa84c3129d) (w 0x6a38bc71704ed 0x26223cdc7a30f36 0x226a4c4c2e505ce 0x98a55fc879098a)) (q (w 0x281c356468b8d16 0xec356c2f1000e 0x3d406380c1007e 0x8945044a0781e6) (w 0x13144524ac18436 0x4dc00d4ac39106 0x1fd426287ec826f 0x2b1e1e98304958b))) (q (q (w 0x2b262fb84f31545 0x2b2e41a84c51061 0x1ea2566c1a31491 0x21ca567c7a5098a) (w 0x2b464b788750986 0x2b4e44584c710f1 0x2b563f684c7129d 0x2b5e42684c71091)) (q (w 0x2b6643e84c7111d 0x2b6e3c184c70f01 0x2b7640b84c71031 0x2b7e44884c710fd) (w 0x2b8644381030f8d 0x26261728ab71311 0x2ade44684c31139 0x2b8e40c84c31035))))) (q (q (q (q (w 0x2b963d384c30f51 0x2b9e408827f0f39 0x18942a884af0c25 0x224426188a095d3) (w 0x137e27684de95d7 0xb4a576c3470655 0x65c2fd4aef9402 0x260c16a4af18bee)) (q (w 0x704485498384c2 0xa1c145841706fe 0x45408b86110c26 0x1a7c32a875905a2) (w 0xdfe11682728383 0x122c579c6e90ed1 0xa3c07a4af58c4e 0xd64356428f807a))) (q (q (w 0xd14287435586aa 0x11e422e4359869a 0x18b416182d095ef 0x18c44c082d095f3) (w 0x15c61c685709303 0x2bee2a682a10b49 0x164a57ec5510a8d 0xf643564aff8a56)) (q (w 0x144c2c943d987c6 0x2c0e2f68b0183ee 0x2a6a582c28d05aa 0xf445634a9b88fa) (w 0x16340e78570958f 0x1cc43764b078b26 0x1534245871b8e36 0x2c2e19084609613)))) (q (q (q (w 0x2a02526ca4d03e9 0x238416a4a8180be 0x98432386e2961b 0x59c297850a8c8f) (w 0x2c460c48172961f 0x1dbe313876f0dc5 0x1da2589c7690c4d 0x189c3adc75b0eba)) (q (w 0xbc258ac60d0ed3 0x256c30946b78d6e 0x2c662c285f6962f 0x184a371c6f90dc5) (w 0xe623adc6270eb6 0x19243b84b1b876a 0x1a4258ec6270552 0x9843b886918d56))) (q (q (w 0xed42be4b1f8c4e 0x116401a845c9643 0xebc01883aa9647 0x2c9e15d82a4964b) (w 0x2ca6591832d08b1 0xcbe1d58b25065d 0x134a595c479155d 0xcc0b94b2d88f2)) (q (w 0x134a597c27104e6 0x2aba598c38d0716 0x2cce1828a9b083e 0x189a59acb1909a5) (w 0x145427d491f923e 0x2ce605a8272966f 0x14cc285818b0bf9 0x2cf60b3850a9677)))))) (q (q (q (q (q (w 0x1ac41784b3f8a66 0x142c01b832a8d63 0xc942884b418a12 0x142448a85109687) (w 0x1a543ae8b12922b 0x17da5a2c2a70d2b 0x18044154b478a56 0x2d2e0c6853a9693)) (q (w 0xbc25a6c5b50c21 0xa3416846b58d6a 0x14040be8528969f 0x11e45944b5189f6) (w 0x297e52f82f096a7 0x24c2377c6f90ddd 0x189c3b287670e52 0xf523b2c8251042))) (q (q (w 0xf3c548476785fe 0x2d5e08187bc96ab 0x1e7234ac6950549 0x26fc3824b59851a) (w 0x26fe1da85828e0b 0x2bce3138af30919 0x11625adc30d0731 0x14ac2c64b5d8642)) (q (w 0x2d860a584fc96bf 0xe644abc9570c4d 0x2d96146898096c7 0xb525b3c03704ed) (w 0xed44984b6984fe 0x137e09884de9263 0x5c211ac12f0469 0xb9c20141718256)))) (q (q (q (w 0x176627985d88807 0x13822edc4f30bb5 0xb8c19844e18262 0xca617183288663) (w 0x101a195c2e30655 0x4b40d6440785ce 0x6be09681ae835b 0x1012200c2e70801)) (q (w 0xb9c204440585ce 0x5d609581748813 0xcb249dc4ef1275 0x4bc119432d85c6) (w 0x24fe279893e8467 0x6c22eec4f30bb9 0xb941b641b1825a 0x15be278856e86db))) (q (q (w 0xda21b5c2e506d5 0xb941b7436985ca 0x2466172891886df 0x14fa29dc4ef0a75) (w 0x13c42b5453f89de 0x15b6278856c8ad7 0x251a29ec4ef0a79 0x2045344947825e)) (q (w 0x29561738a5494d3 0x289a520c4f31481 0xb8c5764a27825a 0x6a609281a895db) (w 0x149247ec62f11f9 0xb741af452589ce 0x149e273852686bf 0x171a294c4e70a51))))) (q (q (q (q (w 0x13ac2e245c789d6 0x8ae093822a8b8b 0x158a0aec12302b9 0x13a42b0456389d2) (w 0xfb616f83ec8ac3 0xfaa1f4c2df07d1 0x48c0b043eb85be 0x57e091815e82c3)) (q (w 0x136a18ac2db0629 0x4a426c44db8252 0x137609484dc89b3 0x268a483c62f120d) (w 0x49c33f49a39016 0x271600a89c48cff 0x282a53cc99d14f1 0xb741aa4a0b824a))) (q (q (w 0x116e172845a86ab 0x26aa1ecc2df07b1 0xb8c4a149ab93ba 0x273631689cc9287) (w 0x2ac253ec99d14f9 0x18ec0034ab180fe 0x18f631e80068c77 0x4d2003c639000d)) (q (w 0x197409a46398cb6 0x197632f81348cb7 0x4d232fc6610269 0x19b40c341358cc6) (w 0x70e33881c2830f 0xbc2122c6850489 0x1acc17846618d5e 0xd0e35e834285e3)))) (q (q (q (w 0x132220cc6d90831 0x1dc431344c98dee 0x189e3b686268cc7 0x70a32bc75d0cad) (w 0x1d7412241c38eba 0x10663ae8418848b 0x61a328c74f0ca1 0x1cc432641878e9e)) (q (w 0xd0e37c83428c9b 0x194a327c6ab0c9d 0x1aac32c46538d56 0x19b63aa86fa8cb3) (w 0x199a338c7550d71 0x1d5c00346678eaa 0x196e3ab865a800f 0x1c3a330c7570cc1))) (q (q (w 0x1d1c32e46858e8e 0x1aae3a386b08cbb 0x197a357c7270d7d 0x1c9c178465f8e4e) (w 0x1ac637a86d485e3 0x1ad231dc6f50c75 0x1a7434146b38dea 0x18f634e863c8d07)) (q (w 0x6a095c12b0035 0x4c400d413b8276 0x4b6096801a8263 0x6a097c12f0035) (w 0x1f9c00d41398272 0x1ad63fd801a8d3b 0x6a35cc8070035 0x1eec00d46bd9006)))))))) (q (q (q (q (q (q (q (w 0x1b56405801a8d7f 0x6a36cc7ff0035 0x340a4401b8eee 0x4e0098148801b) (w 0x52200bc0170291 0xb8426d41498fd2 0x136617084d889b7 0x136a26ec2e109b9)) (q (w 0x139426c44db89ca 0x137627284dc89b3 0x137a37ac8590fed 0x13b427046f785d2) (w 0x1be60c6893a89c3 0x1a72098c2e90261 0x21640a4469d85b2 0x1ad642e86b48293))) (q (q (w 0x1af235cc8690d71 0x1f0c35f46bd90ca 0x1b5643686d48d7f 0x6a36cc8610db1) (w 0x18b449e401b8efe 0x1c3e00489c48df7 0x1aca393c9b909f5 0x2c4a232c46908ca)) (q (w 0xc1c1d544698dd2 0x1d1e1ab8b5a8e63 0x14542be85511691 0x209459988291046) (w 0x1d5637486c48e9f 0x1ef408182bb0d29 0xf3c3a388168eaf 0x14f42c9475d876a)))) (q (q (q (w 0x1db64fd81cf027a 0x40c59347719522 0x1dfe57187568eef 0x1eee41582191036) (w 0x184c412854f16a9 0x2424589875915d2 0x40c15d82a512c2 0x1f9e40f84a70f7a)) (q (w 0x1f9c217824b0191 0x92e05982191046 0x17ec3f3c269128d 0x117459480b30496) (w 0x207c18287bb08e6 0x180441585b31036 0x20ac316881509be 0x1d743b2424b8c02))) (q (q (w 0x206457186270d92 0x20ac31488211036 0x17a23ddc4d3076a 0x15f439688f516b2) (w 0x299c41285150aa2 0x18a41da87bb1652 0x10a4415882909a6 0x16d421285cf0b96)) (q (w 0x207c18288210496 0x17a2125c823102a 0x1d242bf860f0596 0x2c4c47f89df1322) (w 0x1d743a745cf8c4e 0x208c31386c913be 0x207c18283f11032 0x1cb61da8821102a))))) (q (q (q (q (w 0x20aa3a7c6291691 0x1eee300875d8c5a 0x107440d84d30e5a 0x92c1f88ae30836) (w 0x181440a881f060a 0x4c006812e8497 0xa340818a028e5b 0x1e743ab87bd0fd3)) (q (w 0x16cc30082191056 0x1d5e40d881509be 0x2be23fbc2b105a1 0x1aa43ce87bd051a) (w 0x2a5a3fdc8290cc6 0xebc22884570706 0xffc1e38a690762 0x1fec2628ae3102e))) (q (q (w 0x20a43ab86011056 0x92c17f881f102a 0xaec51247579036 0x16443de81f70eee) (w 0x2abc1e884d3071a 0x11e43bf47fb903e 0x180410c882b0ff6 0x92c40a84df0b66)) (q (w 0x2bd226fc7571036 0x150c309477f86ae 0x1b9c4c882a70922 0xb4c34f86a11212) (w 0x16440fb82bb0206 0xe344b587bd1056 0x2abc1e884d3094e 0x208c1258815103e)))) (q (q (q (w 0x1c5c40847fb87ae 0x24a4371844901b2 0x1e7400580b50176 0x11e440c8ae30806) (w 0x137c1eb87fb08c6 0x206c12582ff0eae 0x1d5e1c6859089bf 0x242a26fc7bb09bd)) (q (w 0x104c0dc817f0676 0x15f42bf85e90bce 0x23d408a8117054e 0x1d7c32c864913be) (w 0x154430887630ec2 0x209415d81030a2a 0x129c1c48b070f7a 0x1f6c409881d103e))) (q (q (w 0xcee415882306e2 0xf1c40b84c50ec9 0xcec26983b507a2 0x177409f82370a7a) (w 0x92c17f88210c02 0xb5219dc8290b6a 0x1aa43ce88e1051a 0x208441288fd0ea6)) (q (w 0x1d2c47e441388c6 0x146c28e890a8e97 0x104c10889408ec3 0x177409f81430a7a) (w 0xbfc414833b0c02 0x137c2da881b0496 0x20644ab87468677 0xf1c40b8b29098a)))))) (q (q (q (q (q (w 0x1172209c4d3076a 0x13145718817156a 0xaec308875911fe 0x129c1c183890f7a) (w 0x208440a84131036 0x16d4411881b0496 0x137c19d85c91056 0x1ef4257869a8497)) (q (w 0x11e457188ff0eb2 0xcec2e4882b0496 0x92e26f85b51036 0xcee00580b50e2d) (w 0x92e26f85a90495 0xb4a209c8ff0d3d 0x247c2c0469b8d52 0x1d3e3a788288ecb))) (q (q (w 0x92c3a785c90eb9 0xd84197424b89be 0x92e302824a89bf 0x2a423a7c98b0741) (w 0x269c249475d8aca 0x1ffe02d836c8ff7 0x205a401c3b10756 0x73c4fd480796ba)) (q (w 0x189a405c58d0b26 0x208c4128afd148e 0x11641838b6290b3 0xfd41f88ae29277) (w 0xed44708580927b 0x11a6234848e92af 0xd5c25387bd0206 0x184c4b1848e938b)))) (q (q (q (w 0x258e15d84af0206 0xd5c41285510f7a 0x181440d8a25902e 0x2a5e41186011056) (w 0xc2425781030381 0x23fc36583990f7a 0x204c40e88291252 0x70640c82b30fb6)) (q (w 0x24ea55ac5cb168d 0xed455a81c107e2 0x134458241c189a6 0x20a447f869f0e92) (w 0x7042318a9b0f3a 0x205c1ab89c5152e 0x207c182824b1046 0x206c300882b102a))) (q (q (w 0x15443ad41c18c0a 0x24ee41182bb104a 0x140c2d982190d29 0x24ec1e78abb1016) (w 0x107421484a706a6 0x1ef4081882b0576 0x2a5e0fb82d2938b 0x209435483cf0b22)) (q (w 0x123c2a785510de2 0xaec08189c512c6 0x20ac41184a70f7a 0xacc32282d2938b) (w 0x2c9e470895715eb 0x2c9a599c3f116b9 0x299c4128b278aa2 0x208c4e284d31693))))) (q (q (q (q (w 0xacc5a749c59056 0x180441588ff0d3e 0x271454d879d1052 0x207c182824b0382) (w 0x181440d8601102a 0x131423988068383 0x206c0e0893d15c6 0x207c182824b0c0a)) (q (w 0x247c2be41c1902a 0x24f64ef8580900f 0x151c18384d51229 0x1ca44d287150732) (w 0x27161da88e10b02 0x182425389d30eb5 0x2d3e20982d48eb7 0x100a5aacb1705a5))) (q (q (w 0x73c4f44b5b816a 0x2dae31e86fe96c7 0x205a5b6c7550925 0x2dbe1a9835712d2) (w 0x17b25b8c17f0cfd 0x144c5b9c2d511ee 0x2dd62c8858d03ee 0x1f725bbc19f0cfd)) (q (w 0x1f760098017001a 0x4325bcc0e508bd 0x67c4854b7b8016 0x25842a182a696fb) (w 0x1ef415d8b130eb6 0x129c23487bd0206 0x20ac41187bd0206 0xd5c4e244698c02)))) (q (q (q (w 0xf1c41288170aa2 0x704125881f07a2 0x1d6e300882b1046 0x92c4118b6f0901) (w 0x1d6c26981c105fe 0x7dc34d446988d2 0x1a6e2a785910de2 0x123c3adc4af0f79)) (q (w 0xb4434f86e716ae 0x11a43ce82b3051a 0x11a6300882b1052 0x271611880db04e5) (w 0x208c1e883c71449 0x28960e086011056 0xb4a5abc52b160d 0x1d8c35487790416))) (q (q (w 0x2dbe15d85510c26 0x2d525bfc2191225 0x16342c9854f03ee 0x2dbc4124b558a56) (w 0x1ef415984af16aa 0x11a4512882b1046 0x1d92234c24b0c02 0x29ac47947658aa2)) (q (w 0x206a5aac9d3144b 0x11a62348b6f8c0a 0x3745c0c3ff08c1 0xf1c19083b114d2) (w 0x206c57184c5102e 0x2e1619384609707 0x70423486051705 0x11f455a41c18496))))))) (q (q (q (q (q (q (w 0x7063dd81c08497 0x11a62cf89e70d8d 0x122c3ddc6ef0e11 0x2e0e1ab830d09f6) (w 0x16425c3c41305a1 0x26440fb86130a9e 0xb5a5c4cb13139a 0xec25c5c7630d52)) (q (w 0x16c0048b8d937a 0xcbc5c8c36d171f 0x1ddc2ce848c9727 0x2584374859d8c22) (w 0xaec47f8b130eb2 0x12f430347778206 0x207c18281c1096e 0x25743084b95902a))) (q (q (w 0x16dc25782c312bb 0x2e66017812a972f 0x1c425cdc5b50b3d 0x18f43894b9d8d66) (w 0x1b825d0c525173f 0x135c2238547148e 0x2e8e1f08357061a 0x135c47e89e115f9)) (q (w 0xac45c349e18b6e 0x2384146872e974b 0x2094269879d1262 0x24c6262881714ce) (w 0xa345d2cba50f79 0xac45124ba78f3a 0x2e9c4144a258f7a 0x15742ad890a974f)))) (q (q (q (w 0x2ea64c8860e8abb 0x2eae14682b31301 0x208419084e11229 0x11cc40b893114ce) (w 0x70440d8ae3098a 0x2e5440a881f060a 0x2b72498cba71052 0x89c5214bad9692)) (q (w 0x1ef45ac881115f2 0xfbc22e80cf01ca 0x2d92521c4d3175a 0x2eac3ce4b598586) (w 0x20ac2db8a4308c6 0x2e9c49886031046 0xc140e088271052 0x24c65ca8815103e))) (q (q (w 0x2d02521cb630b19 0x12bc3bb4b638a56 0x16d43ad86108eef 0xacc16882790bf6) (w 0x11f447f869f0eb2 0x24c440a881f060a 0x17ec13c8ba496cb 0x11f45b2882b0ba6)) (q (w 0x24c440a881f060a 0x2e9615988f296cb 0x167625781030b39 0xb545d6c6450b05) (w 0x2ec61ea84d2975f 0x205440f830508fa 0x13ea5d9c931172a 0x2d4c26b8819061a))))) (q (q (q (q (w 0x144c295841f1042 0xb4413c85fd0bf6 0x23fc3b5869f0cee 0x205c4118bb30566) (w 0x205440f830508fa 0x20ac0e088271262 0x2d245b2881b0c06 0x206c30188231056)) (q (w 0x11f45ca84d316ca 0x205440f83051262 0x3940b8850a9693 0x2c8c270852b1676) (w 0xf541f78b2908ba 0x205c56e84c51036 0xc1423e84d30382 0x160a5b2c815103e))) (q (q (w 0x26444ef86111556 0x12bc16986a10d4a 0x2ece3de882b13a6 0x144c5d6cbad05a5) (w 0x2ecc2e985f70562 0xed440d87bd11c2 0x11f4533882509a6 0x208c593882a9767)) (q (w 0x299c41284d30c06 0x2d245b28bb308fa 0x207c1828b951262 0x2ec19d4931902a) (w 0x1182593c4070677 0x144c2c64b498062 0x1f7640f87dc96cb 0x1c921f5ca5f07d5)))) (q (q (q (w 0x2d42034b958c7e 0x15825d9c45f08b2 0x144c52e45618e46 0xd241a2858c976b) (w 0x113400f83a0976f 0xc1c2844bb9861e 0x2ef61c2836a9777 0xfa25dfc6031055)) (q (w 0x2f062d0859f015a 0x117a5c2c0e71709 0xdd42a34bc3860e 0x1a143914bc586fa) (w 0x2f1e03b863c8d0b 0x2f025e4c63f0e25 0xd242854a5f94be 0x2d9427d4bcb8a22))) (q (q (w 0x2f36193845e96cb 0x9ca5e7c69f05a9 0xa2c37d4bd1816e 0xc342234bd38412) (w 0xf4c1e8893097ab 0xd145d94bd789a6 0xc745d94bd985f6 0xacc1684bdb85f6)) (q (w 0xbe4296880a97bb 0x2f861eb85a297bf 0x17e25f1c63f0e89 0x6a25f2c2790b6a) (w 0x2f320d4c65d0cde 0x38c22f466f81c6 0x2f9e1a48aa2979b 0x142c284803702e1)))))) (q (q (q (q (q (w 0x9d4123823497d3 0x3840b78beb84ee 0x246620d891897db 0xc125f7c2790bf1) (w 0x11d41824bf18a6a 0x14c42844bf388f6 0x14241a38b4097eb 0x2fe62148aa297ef)) (q (w 0x239a5fdc52b168e 0x2a8a473c4230712 0xb4a5fec2fb0a6a 0x9ac0b84bff8566) (w 0x117c28680330316 0x175414885f88a1b 0x14d42be88249803 0xd345514c038a26))) (q (q (w 0x23845ff4c0585f6 0x144c2be87330d52 0x301449882ff1546 0x20941da88230aa2) (w 0x2e9c40f8bd709a6 0x15e43094c079056 0x23fc3ac82c3139a 0x15e42a88c028af3)) (q (w 0x208c5518bfd104a 0x1ca43de84a71056 0x12dc25c893111fe 0x207c5d3881b180e) (w 0x1dac4f3859e8af3 0x206c30185789807 0x298e26b8a628af3 0xef4184803f0685)))) (q (q (q (w 0x250431f86b70a26 0x80c10382850962 0x273457c8b8903ee 0x1ef43bc8b550586) (w 0xdc43ed8813103a 0x20ac49488ff0d3e 0x207c54d846309a2 0x11e440c879d102a)) (q (w 0x206c3018579174e 0x15e614885fa8687 0x14cc5c4c2930bf9 0xbec17f8930980f) (w 0xe041c18b2c9813 0x2bd657a85829817 0x303629d813f0bb5 0x1d6c3bf85990c19))) (q (q (w 0x209c47f88590eb2 0x20942a8834306ae 0x207c551852b1046 0x1d6e4158c09174e) (w 0xc1c1868bb31031 0x151c2a78b65181f 0x216433b8a51158e 0x208426b876b1626)) (q (w 0x207c40a882b0eb6 0x208c1ab88270906 0x134a3adcc090686 0x25ac4768859876a) (w 0x1ca440a881f0eb6 0x14ac298882511fe 0xe62476cba70a26 0x1dfc25388591776))))) (q (q (q (q (w 0x209c49486cb07c2 0x208c1a1835711da 0x2cb25ddc81509c2 0x14344b583071636) (w 0x1b2c5dd881917b6 0x1384241881f1252 0xd0c4118357102a 0x2e9c47685fd0eb6)) (q (w 0x2d4434285628a1b 0xcf41bd85750376 0xe6427d85470a9a 0x2c4c365867714a2) (w 0x135c60789290ed6 0x1d6c304850d1042 0x207441183571812 0xd0c2418ba70bbe))) (q (q (w 0xf845ea450d904e 0x1ab2342c76f0aeb 0x1ef43adc1010952 0x111c24980d30612) (w 0x1b8c3778bb90892 0xd5c3bf89290d96 0x20643ce83e11046 0x118c54d847906e2)) (q (w 0x205441383430a1a 0x1f6c409881d103e 0x17342bc4343974e 0x15e628c855c8a1b) (w 0x134a15fc2bf05a1 0x120c0e082f90982 0x70423f834d1812 0xd0c5b78ba70686)))) (q (q (q (w 0x18342a888228edf 0x17dc2da88ff0eb2 0xd0c0e0847f0ede 0x202a3b7c82b174e) (w 0x209456388ed8a6a 0x302440f88150ede 0x2e9c1a181c105f2 0x11fc1a684d28edf)) (q (w 0x2c6e5d383430382 0x9e447f869f1619 0x1dbc2538b1b0bfa 0x2e9c1a181c108fe) (w 0x70423f8bd6961b 0x2c6c58688249637 0x2e9c1a1876f094e 0x16721a1c3430c02))) (q (q (w 0xc84284459d8576 0xeac1a3832e8edf 0x2c6e26b84fa961b 0x245e191891708bd) (w 0x2dbe17d85d3155d 0x5ca5d3c41f0609 0x171a5ddc5370a56 0x2f562cf85a5047a)) (q (w 0x18fa5ebc5d30609 0x11c5044c0f8412 0xbec18b8bb29823 0x305606f8b0a9827) (w 0x1aea60bc5b70c21 0x81460746bb8cc2 0x8e611c867e981f 0x19fe35987430b89))))))))) (q (q (q (q (q (q (q (q (w 0xeaa60cc3831511 0x37c22e4c1b8692 0x163260fc3ff183b 0xf245194c21870a) (w 0xc141e688ec9467 0x2a361e68a8c91db 0xec2611c3ff08b9 0x1ffe19089690ffe)) (q (w 0x202a3b6c3850ed9 0x1db45484c219842 0x200c1a4880a8edb 0x30961e682f90c0a) (w 0x2a82613c76d065d 0xea42524c298706 0x89c5224c2b88c2 0x12941d48120985b))) (q (q (w 0x30c60d3854c985f 0x143a5a1c16f1685 0x101a619c16f064a 0x2d45ae4c358836) (w 0x245261bc32108be 0x2fd261cc509069e 0x4245344bf58632 0x30ee0c4817094d3)) (q (w 0x111a61ec3e10891 0x16dc4c04c3f87c2 0xc5c1ff84589883 0x31161598c409887) (w 0x269c2274c47851a 0x1ddc40d4c498916 0xa9a3bbc7bd1056 0x29a4252495f92be)))) (q (q (q (w 0xd841d583af08a2 0x30244bb8a930972 0x205440f8343102e 0x312e24d83aa94d3) (w 0x25dc498834f1015 0x313640a881f1812 0x142c2b481890421 0x1204295858d0b26)) (q (w 0x313417c84df09c2 0x30244bb8a6916aa 0x205440f8343102e 0x1ef2534c7770b2e) (w 0x25dc26984a71276 0x205c40a881f1812 0x24ee4158a690686 0x116a5aac3191895))) (q (q (w 0xc5c1d883ab023e 0xd0c40b8c0912ee 0x12e44988815103e 0x165c40f8bfc88b7) (w 0x167c21a85e6989b 0x19dc4f388f509f6 0x208428984d70ed6 0x16dc4118bdf160e)) (q (w 0x116c40c8c4d1052 0x134c25c89311276 0x30244bb877714d2 0x205440f8343102e) (w 0xd1c401445b9056 0x25dc26084d30eef 0x207c1a188171812 0x209c0e082f9102a))))) (q (q (q (q (w 0x116c413860508b6 0x24ee10c827088b7 0x17bc31182ab11e5 0x15942c8858d03ee) (w 0x25dc23f8a9b12d6 0x116c40a881f1812 0x2dd2534c343102e 0x25dc231879d051a)) (q (w 0x159440a881f1812 0xd0c40b845b1262 0x1dda534ca691052 0x2894534877785f2) (w 0xd0c40b8c0912ee 0x1232512c815103e 0x24a43778a698206 0x206c609881907c2))) (q (q (w 0x1ef4413896b094e 0x30244bb8a2509a6 0xd0c40b8815103e 0x186c2c6434388b6) (w 0x134c4b58a258a6a 0x116c3008342989b 0x17ea1a1c45b0c06 0x18b41a1445b8baa)) (q (w 0x18cc1a14c4f9056 0x135c3934c51904a 0x2084411830d0aea 0x209c2c685130a56) (w 0x11e40e085651032 0x2054231847f1536 0x187c2fb4c53903e 0x315e29a858d18ab)))) (q (q (q (w 0x207c40a8c531899 0x20a2626c8171036 0xd0c6268c538c62 0xcb2626cc51189e) (w 0xfcc22f823516ce 0x1d1a5b3cb2901ca 0x2d9c40c83e116da 0x93c1ab8103052a)) (q (w 0x188c3de89ab1046 0xed440b85850a6e 0x12f41e981c1104e 0x2b1c2e98b471042) (w 0x174c2fb881f102a 0x314c40f8815158e 0x313c6288c4d09a2 0x8425b3c3431036))) (q (q (w 0x64c2f786230396 0x15942c88b6d8b1a 0x25ac1e38633104a 0x207c40a847f1536) (w 0x314c6278b670686 0x315c4124c4d8686 0x205440f896b0c66 0x313c1a18c4d09a6)) (q (w 0x209240ac34318a6 0xd0c40a83cf0c66 0x14ac284481596ce 0xd0c3168bbe96cf) (w 0xf1c54d4343902a 0x2efe3028aa2902b 0x299a626c63b0e85 0x10942ed4c4f8976)))))) (q (q (q (q (q (w 0x1522628c13f0bf2 0xaec3094c53833e 0xd3c0c9853e98af 0x17042df855c98b3) (w 0xcc05a812a98b7 0x317e191845e98bb 0xb4a630c28d1085 0x19143214c638562)) (q (w 0xafe14382be98cb 0x319e1598a2d17fd 0x31a6156828505a1 0x20e400b80130fc1) (w 0xbc0f58c3a98d7 0x31ae0068c6a9877 0xeca636c20d03e1 0x106c2014c6f8106))) (q (q (w 0x29340ba81f498e3 0x30fc1f089a898e7 0x2a0e2118a829353 0x31d60f98a2703e9) (w 0x211263bc1af03dd 0x142a63cc8410c02 0x22c1d84c7b82ca 0x2d6e20d8b5a98fb)) (q (w 0x15d263fc38106d9 0x15d23a7c30d0e9e 0x111a3fdc3e10ff6 0x13f24d3c493134e) (w 0x20e463548ef91de 0x7fc28a8b7298d7 0x17b448284fe96e7 0x5d2482c28d0a2a)))) (q (q (q (w 0x5940f74c81831a 0x32160e585909907 0x2792643c38d1521 0x52c0fa4c898206) (w 0x2b3615d8acc9917 0x17da5b2c90d16c9 0x30345574bf997f2 0x27d42be4c0d9546)) (q (w 0x1cde39b859e93eb 0x323622c8c5d08bd 0x1444289814b1201 0x89c13049018a12) (w 0x4f410689da991f 0x324e2c581f09923 0x15fc27e81d90a91 0x18944ef890d148e))) (q (q (w 0x190c0d18922992b 0x325e13f89f29247 0x48250dc1a31435 0x291264cc0dd0212) (w 0xac4522c62504fe 0x260e13f89829937 0x117a4c2c98505a9 0x2cc0974c9d986a)) (q (w 0x5d409e81ae993f 0x31cc02e8c7518e6 0x31fe63f83b09943 0x17463a4ca39572) (w 0x246422f4ca583ea 0x2a5455c89198762 0x15643074a958646 0xac413f8686994f))))) (q (q (q (q (w 0xd1c1964ca98c4a 0x32b6230845d1957 0x18944c14caf87fa 0x82c6328bfe9307) (w 0x32c61b584a498cb 0x1a1a659c16b04e9 0x2912343c6251456 0x32d61598a45844e)) (q (w 0x32de096812b03e9 0x32e617182e51571 0x2a5604580e31529 0x2ae265dc1c90b1d) (w 0x62c03081750642 0x32f604581f303e2 0xebc190806118e5 0x9fc4c24cbf8762))) (q (q (w 0x38c06e87f49983 0x14440c681709987 0x2dac26e41718a12 0x68400f80a5044e) (w 0x98c12f85010346 0x25fc38081df03c6 0x189416a869f11f6 0x28a415344dd82ae)) (q (w 0x9fc0fe84dc96d7 0x331606c8ca889bb 0x1442514ca290545 0xc840b84cc78642) (w 0x62c11a82729993 0x332e5f58173027e 0x33360ac814f1411 0x168a667c4d70b3d)))) (q (q (q (w 0x18944c24cd1844e 0xb6c35d8314930b 0x334e30188348d77 0x77a66aca0f0b45) (w 0x89c12f4cd78cfa 0x13bc3b788aa99b3 0x7fc5b44cdb89da 0x29fc48c8b0a96d3)) (q (w 0x114448d49198642 0x19cc0ef4cdd8836 0x337e1b183ae8ce7 0x338617084e51411) (w 0x143a671c3530a99 0x16344594ce58642 0x117a673c4ef09e2 0x33a62c68bb7069e))) (q (q (w 0x33ae1a7834908bd 0xa52676c199145d 0x33be2fd8af1049e 0x74e0e481d300c5) (w 0x118422e80311955 0x332c0178bea9957 0x28a651481e499e3 0x14425e1c4631785)) (q (w 0x1692679c02f0062 0x7f45ff4cf5941e 0x232c50d88d699ef 0xb4a67cc78f104a) (w 0x253a67dc69f1396 0x3a267ec0e101b6 0x48267fc0090022 0x52c49d4d0199fa))))))) (q (q (q (q (q (q (w 0x19f432481df0546 0x9c40708c9e9277 0x31407b4d0384ea 0xc6e18d8a569a0b) (w 0xf3440583490761 0x341e295850a94af 0xa8a684c14b03bd 0x330215bc21b056e)) (q (w 0x7f4685c62501b2 0x3436261878515ca 0xd7a4f1c08713c5 0x1b4c03a85570d5e) (w 0xfb450c85490a9a 0x135444f844b1416 0x144c287850b060e 0x17b462085c10b7e))) (q (q (w 0x213c44c846d0bd6 0x1a7c38a89870986 0x189416a86a311ea 0xfc2ae43ed83fa) (w 0x3cc07a8aeb082e 0x17ec2fc84630a56 0x1fcc44c85b5047a 0x1b3c1e246af909e)) (q (w 0x1d404c855d0cc2 0x3d45038111007e 0x44625984b101e6 0x11ac533855d15d5) (w 0x2b444b7811108c6 0x130c42787f31132 0x1abc30884b1094e 0x2baa088c4c30c4a)))) (q (q (q (w 0xf16289852b0afe 0x44430785b50bf2 0xb0c1f688a50436 0x3644c184c312de) (w 0x1a8c32886a11322 0xb54352864d13be 0x4460fe862504fe 0x228a1e2c6250789)) (q (w 0x89c45143ed8c02 0x3644c184c30c02 0x89408846af95ca 0x3644c186af114e) (w 0x1f243c28ae503fa 0x55c0aa814d156e 0x4462618d0d0296 0xac4357c1fd1341))) (q (q (w 0x48403987850f92 0x189406d8273016e 0x1fd40868a768d9f 0x20d4681814b0d9e) (w 0x130c4288ad10222 0x38406d8abc8223 0x228c2db88a68d9f 0x29de18c896a9343)) (q (w 0x228c686c2271935 0x229c321889e9a1f 0x160c28985f70ba6 0x1a944ef83cf15d6) (w 0xed4088827905aa 0x25dc312878503fa 0x25ec56884c310a2 0x344e1c1836c9a23))))) (q (q (q (q (w 0x68c0f08073075e 0x344426988fb113e 0x7f416a869f15a2 0x44413c86250f0a) (w 0x68c44f4d118986 0x345e0a581df1a2b 0x1a7c47d8d1503c1 0x44413c862505aa)) (q (w 0x3466261878503fa 0x48405b8d1704ed 0x281c06780d9106a 0x226468c807300ea) (w 0x2b943e4884f0fe6 0x1a8c328869f11f6 0x18943c281fd05aa 0xdc4231811104f2))) (q (q (w 0x21444bd8d111536 0x4340904d178986 0x1fcc44c8a07019e 0x346626187c9109e) (w 0x346403a81a503c1 0x345c3fa8087113e 0x34442318a9b06e2 0x2b944288ad112f6)) (q (w 0x1a8c328869f11f6 0x130c3c281fd05aa 0x344608882790c4a 0x290e1e78a430b25) (w 0xc9455e823109c1 0x2144285850f04ee 0x345e14b8ad10d9e 0x8dc31a819b0c71)))) (q (q (q (w 0xa6c04f807500f2 0x62c55e81e303be 0x345c290816f0296 0x290c5758b73156e) (w 0xa5c23685ed0a26 0x23ec47a8d11114a 0x7f416a869f0d46 0x44413c878515ca)) (q (w 0x1fcc44c8ad10c4a 0x4460eb84c3109e 0x2af607c8d15054d 0x160431a855f0c71) (w 0xf0401d80c50182 0x189450380f501e6 0x4841588abc9a23 0x11b42908d11019e))) (q (q (w 0x213c3f98899114a 0x1f240888081008a 0x194434f890915ca 0xb5435289df0d46) (w 0x1e140fe862504f2 0x4d255ecad10986 0x149c0d983411a0a 0xa4414987130026)) (q (w 0x35c41a863d0c76 0x226468880d901a6 0x114261884f0fe6 0x2721a0c5df04f2) (w 0x18f435b806b0782 0x31c06080d71a0b 0x61429180f701ea 0x213c3f988990682)))))) (q (q (q (q (q (w 0xd0613c80450986 0x78c06080791a09 0x148e0c2817d01e2 0x3bc32d82bd0231) (w 0x160404e837d0abe 0x1c34330806b0782 0x11ac21d85230a4e 0x2af42ef834108ce)) (q (w 0x1fcc44c897b09ea 0x1f240888045109e 0x195c34f88fb15ca 0x277c35186510d42) (w 0x9e416a86a50c9a 0x130c3c281fd0c4a 0x1a42aa81c2813b 0x7f4077c2c1033a))) (q (q (w 0xd8c4de83ac8583 0x244bd8a9b08fe 0x3c21a0cad10102 0x25431e81e3004a) (w 0x46408a80a9011e 0x18fc06282bd048a 0x1a8432b869f11f6 0x189416a86a30ca2)) (q (w 0x1104688408f83fa 0x1adc06384670832 0x134c2da84a7011e 0x255c1e083410bee) (w 0x213c3f988990b02 0x2b9402281d710a2 0x1a944ef86a30ca2 0x1a84088889f0582)))) (q (q (q (w 0x1e140fe862505aa 0x281a047c4c30f92 0xd0204ac4410866 0x333c2da85f709a2) (w 0x259404a86011146 0x227c04785530aa2 0x145428c8517114a 0x1fcc44c809d156e)) (q (w 0x4440228851109e 0x1a7c39a8ae50f92 0x9e416a86a30ca2 0x130c3c281fd0c4a) (w 0x2b440eb8a4315d6 0x111421c8a06811f 0x13ec26b889e812b 0x2a6c2f688a4813b))) (q (q (w 0x25944b584d308c6 0xc641b1889f0aa2 0x25ec31283b1075e 0x466568808110a2) (w 0x228c2a8860112c9 0x46455b809d113e 0x160c1da83c1012a 0x290c575808f0afe)) (q (w 0x75c42787f31132 0x1f245688111008a 0x23d434f870115ca 0x1a944ef86a30ca2) (w 0x7f4312827905aa 0xfb2047c4c30f0a 0x154404a8965013a 0x226404ac57f0aa6))))) (q (q (q (q (w 0x1f24022884f0fe6 0x194434f870115ca 0xb5435289df0d46 0x1e140fe862504f2) (w 0x130c44f808f0a26 0xd245c7409d8222 0x2bac1e786370762 0x20400484f5013a)) (q (w 0x2760478ad10222 0x462160c62514d9 0x14ac1e28aeb137e 0x2adc16088a50233) (w 0x277c0478513013a 0xb5435186a511ea 0x2b94088862504f2 0x23e261878503fa))) (q (q (w 0x27628986250231 0x1fcc44c86250129 0x25602284c3109e 0x4661e785351719) (w 0x2adc44f809515d6 0x277c16088a5013a 0x1a9438088f50ca2 0x189416a869f0d46)) (q (w 0x2b4408880810012 0x1e140fe8ae50f92 0x26f204ac5130986 0x754009409d8692) (w 0x187c31085d5078b 0x15418284c10a72 0x10a41d6836300c2 0x25ec1a084d30bf6)))) (q (q (q (w 0x2404e8ad10102 0xb0c2a8860e80ab 0x1cac45385b51322 0x13442c18b6f155e) (w 0x1541da89770796 0x227c08c8aeb0426 0x24428897b0c4a 0x144c3e48ad10102)) (q (w 0x1aa450b88a680ab 0x160c2fd87330ba6 0x18941da897709a2 0x10a4269411990a2) (w 0xd8c1828a9b0bf6 0x14c45758119075e 0xa3445280550a56 0x21444bd8513012a))) (q (q (w 0x2b44088808103ae 0x1e140fe8ae50f92 0x2a6a02ac08f0986 0x25ec2fe84d119be) (w 0x44404084c310a2 0x25602a808f15a2 0xbbc060803b1741 0x281c07980f51a22)) (q (w 0x13d45408a35051e 0x130c42787f31132 0x4662368081008a 0x152c2a3819d19c1) (w 0x314060803b14ba 0xd4c51a80f301ea 0x227c57586371502 0x46455b85150a3a)))))))) (q (q (q (q (q (q (q (w 0x20402280090fe6 0x1543e48ad10222 0x194434f871508da 0x23d416086a513be) (w 0x7f431282d50d46 0x254452828d0f0a 0x8d201dcae50986 0x180431182730492)) (q (w 0x33c06c8965106a 0x255c688854f18b6 0x133c57585210a3e 0x17ac2da803b079e) (w 0x23d432889df0582 0xa3416a86a30d4a 0x23c04a88a508da 0x1f243c28ae503fa))) (q (q (w 0x213c3f988990c4a 0x11400881d70986 0x26f201dcad10222 0x2d7c2404055868e) (w 0x15444de84d315d6 0xbe417f8383070a 0x66444f836d0a96 0x1c54131814b03ea)) (q (w 0xd4c57c869f12fe 0x25e413f80cf075e 0x2b8c1d880350d9e 0x25bc01d896d15a2) (w 0x23e26187c915ca 0x130c3e486011a1d 0x25e4047896515ca 0x1a7a047c0cf0d9e)))) (q (q (q (w 0x3314168814b0c96 0x1f2413f86250562 0x23c09080f915ca 0x2b8c4b784c312da) (w 0x244c16840958076 0x2dc3e482b10c4a 0x48404a8835021a 0x25bc261896d011e)) (q (w 0xbe41b641118076 0x6640fa816b137a 0x44434f8909054e 0x20d408682b10016) (w 0x23c09080f9012a 0x2b8c1d883af0f92 0x130c01d896d15a2 0x2414575408f92de))) (q (q (w 0x186c4528bb708da 0xd1c26985fd0982 0x1c3c55b809d05f6 0x33fc0a5826b02d6) (w 0xd8c030812103ea 0xc1c047800900be 0x25b431283af0762 0x2b4401d8ae312de)) (q (w 0x28ea047cae50986 0xa3423682d511ee 0x145c2bc40958c4a 0xa9430785830442) (w 0x3e4484899113be 0xb0c34f86a10d4a 0x229c16a81211146 0x9e413585b50b96))))) (q (q (q (q (w 0x22942fe85f716de 0x5ac29d8ab7012a 0x52c685883502c6 0x213c3f988990c4a) (w 0xec571896f12da 0xf2c1da8ae50f92 0x21444bb840b09a2 0xf3c575820b12f6)) (q (w 0x130c3c28ad1011e 0x63c26885fc8223 0x7d40e282170326 0x4440f9808f079e) (w 0xec4b68ad115c6 0x188a08cc96f0986 0x153c62d8965058a 0x17ac2c0851f0b6a))) (q (q (w 0x1a9447a89df0582 0xa3423682d50d46 0x4fc0bb8119114a 0x7d40f981c5042e) (w 0x133c575820b0222 0x2b9404783b5079e 0xec571896d0f0a 0x130c44c87f3109e)) (q (w 0xee568896f0c4a 0x23e03380691411 0x44607e80c10229 0x163208cc4d70b41) (w 0xc341cf428f8a6a 0xeb61df85828683 0x198a1f6c63311ad 0x10ee159841994b2)))) (q (q (q (w 0x22dc009800d0d71 0x4b409581ee8883 0x11160a48013001a 0x7c40f780571731) (w 0x111600b84448a47 0x157e24c841d080d 0xb0c2578b8b14e5 0x164c1c589fa8af3)) (q (w 0x21409d464b8b1e 0x21409646cf80fe 0x8340f781f30356 0x24165e5832a8e57) (w 0x244e0c7818b03dd 0x100a4abc41d0805 0x159c648440388be 0x25be042812092cb))) (q (q (w 0x2324bcc4790535 0x26fe655897b82d6 0x285e5958ceb0bed 0x164a521cceb0a79) (w 0x62c0ba4a59958e 0x29760f881ef010a 0x136a536c0d5140d 0xe6237fc63f0dfe)) (q (w 0x1fc00d4ab786ae 0x38c4b74abd810a 0x2b8e578829492df 0xc12575c0e51331) (w 0xc40904b8b87e6 0x2e660468120971b 0x22025c6c0e31719 0x16dc4664ba194ca)))))) (q (q (q (q (q (w 0x1e542db879098b7 0x32ae2db88a29923 0x1302662c4d71075 0x7ca66fc2f905f6) (w 0x7ca670ccf302da 0x2d2a682c02d0066 0x342e2fc85fb069e 0x109417d8b4b0bf9)) (q (w 0x9c25a5cd0b0bb6 0x1640d74d0f83ce 0x62c09e891303e6 0x14542bf4913831e) (w 0x2f7a68ac1ff1a23 0x345e17d82f3158e 0xd5c49486cb0739 0x2b1c2694d19898a))) (q (q (w 0x188c12785f89a37 0xd5c2474d1d8baa 0x348638284fa9a3f 0xcb239bc73709f5) (w 0x348e2038bb30016 0x201e3158551100d 0x65c692c34f0a7d 0x4cc1154d278bea)) (q (w 0x18ec335868102c2 0xa8c15380210152 0x23ec48481df03c2 0x4ce0d182cf0d3e) (w 0x24240f08047054d 0x4cc34f866b91f6 0x19aa099c1a3059e 0x68c2a4466b8346)))) (q (q (q (w 0x34a633d81e28d03 0xb1e16381430591 0xcbc4de83831005 0x34ae4b58a668593) (w 0x243e26b890f0c4d 0x3232624c3e11891 0xd3429f4d2d806e 0x3840b480389a5f)) (q (w 0x2ec11a4d31810a 0xd34649853a9a67 0x1d9e17d87669927 0x34d65fc8aa309a6) (w 0x34de084810b0255 0x253a69cc24d04e1 0xd942524d3b9332 0xd245944d3d8972))) (q (q (w 0x1640f74d3f88b2 0x9c405982349a83 0x15bc3114d4384ea 0x32fa6a2c2ff097a) (w 0x35040f94cbf8106 0x64c0c681f29a83 0x27464983b09a8f 0x295e17c8a569a93)) (q (w 0x352e17c836d11d1 0x1fb26a6c5370c95 0x95a6a7c12b1972 0x184405f82190b6a) (w 0x25844c88115054a 0x13826a8c2bb0cae 0x10c401d44e185d2 0x31761738c5c8077))))) (q (q (q (q (w 0x157a5adc45316b5 0x13c42b8455f8172 0x33f60728cfc8ae3 0x30a260cc2e51831) (w 0x18b45ff4c2985ce 0x190e315864297ff 0xa3a396c0170e59 0x18a460b43cd879a)) (q (w 0x29ce3158a72982f 0x259261ec4c31879 0x13143a34965828a 0x2f661a58bd88e8f) (w 0x2ff22bac4c50ae9 0xd2c3bb4bfd85fa 0xafe31482be8eef 0x3452680c9371a01))) (q (q (w 0xb7c1f54d158c5e 0x2dbe1818b6e87d7 0x19fa5f6c00b17d9 0x1314342467f89d6) (w 0x32f60048cbc8d0b 0x319265fc009197d 0xb9c66e4c658c66 0x342e4ee8d0a99bb)) (q (w 0x240a6a6c13d1a99 0x131c5dc49038c5e 0x137e17c84de9773 0x27b25cbc629172d) (w 0x18ac57a49ed8c5a 0x1576274855c95eb 0x269a3fdc4c50ff5 0x48c66649a78986)))) (q (q (q (w 0x1d862738760999b 0x26fa2bcc6330af1 0x131c5c149bf805e 0x173e31485ce9707) (w 0x2c125bac63116e9 0x5243964b058c62 0x30fe2618c3e8e5b 0x2efa23dc47b1825)) (q (w 0x18b46334bbf8c06 0x33de3168cf698cf 0x1dfa5b4c63316d1 0x130c4d4477f898a) (w 0x1d3e263874e9353 0x2e92651c08b1945 0x18b421d4ba58c5a 0x15e610585788877))) (q (q (w 0x2e8a624c4c31891 0x18cc5b94ba3898e 0x248e315892296e7 0x23ca6a4ca4d1a91) (w 0x7242b74d538562 0x17c24e836c8adf 0x2d260168b48893b 0x27b26aac16917d5)) (q (w 0x4740f84d578586 0x356e26b84fc9ab3 0x242a5bdc00916f5 0x357e2aa8d5d8aa6) (w 0x358601b85071901 0x6ba6b1c02902b9 0x35960f78d410392 0x13fa6b3c2f913f5))))))) (q (q (q (q (q (q (w 0x36c1bf4d69861a 0x35ae69b812086ff 0x5ca6b6c0b70469 0x5ce6a182350016) (w 0x35be27784f10b1d 0x35c6442830d1191 0x9d26b9c32d08bd 0x359c29e4d75805a)) (q (w 0x35de4c88a729acf 0x484139824d1ad9 0x352e6a589bc9adb 0x18431b4d799946) (w 0x35f602e85229af7 0x35fe2858bcb0a7d 0x23726c0c37f002d 0x26f26c1c8c90a2a))) (q (q (w 0x1741d988e9126e 0x10745d848e980c2 0x5725d8c2fb05fe 0x2f242934d858cd2) (w 0x2f2627085088a4f 0xc6a6c3c52b0bf1 0x5a4095431b810e 0x38465b4d899a06)) (q (w 0x327c1384d8b81b6 0x231428a88d89b1b 0x364600b8cb69b1f 0x3400980170da9) (w 0x24142884d939176 0x2f4606d8bd0920b 0x22c6c48d8b133e 0x36c0904d959972)))) (q (q (q (w 0x253c67e899c9b2f 0x16dc44b4d99801e 0x162c5454d9b9126 0x15326cec50b120a) (w 0x16d42d94d9f86ae 0xca40218d309b43 0x34c620f845c8087 0x368e0f986f90761)) (q (w 0x1aea6d2c3e10b3d 0x16dc45f4da788de 0x7526d4c8bb116e 0x4c22b5c56b00de) (w 0x13b40068013002e 0x36b60b58d7e9b57 0x176a6d7c0170255 0xefc4404db1883e))) (q (q (w 0x16dc4694db38f22 0x12bc4524db591ae 0x107c12b4db78fae 0x16dc42144218842) (w 0x135c59b4db99082 0x36f62148c0c9b77 0x306e29d834d1835 0x2c3658682e30755)) (q (w 0x23a6dfc5150bd1 0x45c08a80c1018a 0x29cc50e86429b83 0x370e4ef8642943b) (w 0x1ada6e2c03504e9 0xd1c5444dc7981e 0x2a2622e8461133a 0x17f26bac02f1ae9))))) (q (q (q (q (w 0x16426e4c34d0696 0x11f45638dcb8ad2 0x196c6c24dcd9536 0x37460c98d7e9b9f) (w 0x192a6e9c3e11705 0x37c1394d679ace 0x375e0b582709bab 0x376602c8061075d)) (q (w 0x1da63148769182d 0x36726edc0e51965 0x270c0f98c7500c2 0x2fb40b589050116) (w 0x15443d84d9d89c2 0x184c2a7858d0f66 0x7f416986a11322 0x1e741a487730586))) (q (q (w 0x129c24d8a8b0756 0x12dc18287970c4a 0x1ee425c87a30f5a 0x165c3034ddd8976) (w 0x1a7c4848c889bbf 0xb0c31281fd05a6 0xdb449b8cbe9bc3 0x22c5458383093a)) (q (w 0x1dcc3cb8de10f3a 0x1ec46ee87a915ca 0xec408f845e893b 0x25ac6f0c31708ee) (w 0x2b9424e87b91bc7 0x12763d187ad1bba 0x1894161820b1759 0x1276267849c95cb)))) (q (q (q (w 0x2eb61618a2b13d9 0x1edc169895b182d 0x1e745fc82c303fa 0x1e6c090807f0ee6) (w 0x129c18f834908ae 0x12dc18287970c4a 0x1e8c3d684b91526 0xff424c84bb0f72)) (q (w 0x1e9c56783fb0f6a 0xc7e24e87a5098e 0x12663db85b71759 0x144c3d983bf15c9) (w 0x1dcc24c8aa317fa 0xc7c22f80e50f3e 0xc143cb83fb0f6a 0x2a4c25d87b9096e))) (q (q (w 0x1e8c3d68acf0972 0x12743d284c70f4e 0x9e46ab431f894e 0x12662fb85fd0b6a) (w 0x2eb42db86050f69 0x3943cf84990f6e 0xc7c22c845d0692 0x1e5c1828a930f72)) (q (w 0x12dc25c84bb0f4e 0x12743d28acf098e 0xc7e25387a30f5a 0x1b6224cc08b1b45) (w 0x22bc00b8013001a 0x5c006812c893b 0x4c00687ec92b7 0x374a5d6c879002e)))))) (q (q (q (q (q (w 0x14ac5f44da389ae 0x377626b889c9ba7 0x346a6f2c5d3158d 0x379e2fb85d30c3e) (w 0x55c3408a5304bd 0x2e726f4c22709ae 0x6042948377081e 0x15342d285a10672)) (q (w 0x37a40ef84fd0a02 0x24344b884d70346 0x1a24507868d148e 0x1a260ab822704be) (w 0x2a860078aa11645 0x1c1a5cec07d1101 0x68c41e470782ae 0x240078d2c9bd3))) (q (q (w 0x37ae0d781f09a5b 0x37b60ba8009005e 0x4c00b800d0d69 0x5c2204def9156) (w 0x78433d839c8883 0x5640a78a0a8cf7 0x335e66b86629be3 0x37ce4218157118d)) (q (w 0x237a6fac0ab0b49 0x237a6fbc349069e 0x189a6fcc3450696 0x1cbc68a4dfb8c56) (w 0xa345b9472f83fe 0x1096212893e9bfb 0x33426ffc1ff05a5 0x1a0c3a24cd187c2)))) (q (q (q (w 0x8ae11e822b0b8a 0x54c08c85bd0269 0x67c288863b111a 0x52c01280a3009a) (w 0x33646478a3d0546 0x1fbc44987c7044e 0x23fc263884b1112 0x1a7c4bf89090e6a)) (q (w 0xcc2341c62d05a2 0x48456e8085120a 0x52c06780f90346 0x336464782a50546) (w 0x1a7c4bf890911fe 0xacc1c982d10d06 0x1e9a341c2270c5a 0x224c3418e0184fe))) (q (q (w 0x13cc27785f68d07 0x16402783c49c07 0xc341ab88c0809f 0x23021e2c39f073a) (w 0x78c499883d02ae 0x381e37d88d09c0b 0x382637d83ed059d 0x2c5e37d862d162d)) (q (w 0x382e319863111a9 0x340a706c281169d 0x50c54f4e0f9a82 0x257e4af848e953f) (w 0x1d12708c6911271 0x384e12085c5181e 0x1bfa70ac5971a85 0x1bfe30785b70b82))))) (q (q (q (q (w 0x374270bc51f0d6d 0x5826e8c94d02d6 0x5860ef81e10042 0x35fa70cc02502bd) (w 0x58270dc50b1a8e 0x29820b0c6390cce 0x183a242c485081a 0x358c27e4a6193d6)) (q (w 0x1c043338515166e 0x15dc2a44d638c72 0x291c2a44e1d853a 0x388604181f09c3f) (w 0x31d25d4cba90d41 0x5a40f94e238112 0x31761b38c5c9c4b 0x297a713c69104bd))) (q (q (w 0xd9c1d74a5f8e6a 0x38ae1e885909c53 0x17ec54d847f0a76 0x19742b04e2d8bf2) (w 0x252c0e4864a8ac3 0x154470f8dfa8cbb 0x83c10687f09c5f 0x2a445db83b09c63)) (q (w 0x38d60fb86fa9c67 0x299a71bc3e90b49 0x31044f68463094e 0x38e644986091b36) (w 0x33c71dc0f9133d 0x25fc4848c8f054a 0xdc6514e3d844e 0x38fe0fa8c730012)))) (q (q (q (w 0xeb2720c0f90241 0x52c1324e438416 0x22c56888fe9c8b 0x153c5ba85c49c8f) (w 0x184c20b80ed079e 0x4543a288910c22 0x1f1c31e8ae9095e 0x52c13187a701aa)) (q (w 0x69c10d822503ea 0x2b8451782a50332 0x1fbc42588ff15a2 0x1a7c484897f110e) (w 0xb4435089910cae 0x123a724c2b30c5a 0x1f1a725c6130a86 0x391c7244e4d895e))) (q (q (w 0x18b441982d10d3e 0x165c4198e010566 0x1a0a723c88f0c0a 0x38f4439888f09c2) (w 0xacc31682d10d3e 0x391c4198e011126 0x38f61258ac68d07 0x2d32723c3c709bd)) (q (w 0x180444b4b4d894e 0xbc6404e498d06 0x393e4bb84d29903 0x18e2728c40f0b8d) (w 0x1cc0f84e538cce 0x395e2b387f09cab 0x29625f0c5b517c1 0x180c5704e598a6a)))))))))) (q (w 0x39244498227054a 0x242434188971c93 0x20cc13f82cd0d3e 0x7dc3e382b10f4e) (w 0x1a7c4848e489cb7 0x20cc3d3827f05a2 0x1f1c1588683112e 0x1c93)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019736582),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,80273610948624),(29,14630510679),(33,569517103203583688025312657543),(39,584376614251204040031361687691),(42,1035947225669755014),(71,16616688715103144019930474951534026758),(74,36574175471426185153871897),(78,1049465171377447046),(119,1032476148866230692937556271121),(136,85837127803408787347546131),(140,13651113095330943262770),(149,873790146729820294),(150,873792345753075846),(151,873796743799586950),(152,124804368777350),(153,174243515532930815652669516355605325275170),(154,14905419600110310195234),(155,873791246241448070),(156,873793445264703622),(157,873797843311214726),(164,107214464712872),(174,10846928735012546469894),(175,10847144907794660253702),(176,411078048925814595148352666896638757109794),(184,8523413684433464967302),(185,599232499037977971053705937064),(186,1035927981128999046),(195,127243279689435022388150280),(212,2150183021712667094620374800023562),(214,11678351531),(215,11544125578),(216,11678343306),(224,133604085973038),(225,126034501461787381667807244),(233,8744666513181148037259),(265,16107577518),(266,101717040857265),(277,36272091640008663909163026),(281,100067639189650),(282,133052988022930),(284,282280554205729115229634494482),(290,126034796609696959604080660),(293,1121529914053157077),(327,1121528814205796553),(331,16644513974),(332,1441222253261217809),(347,1414199006162493482),(351,175930250043445),(352,113643491624267574021652505),(355,2064573),(356,4665501444231601647912746288169094),(376,14794739153262386675778),(394,12027664488512367419398),(397,132505044328583),(399,14831837208),(404,1035945575865450695),(405,963883583378350214),(406,1035941177416278150),(407,69521130771167260737863874),(408,1035945575865442438),(413,1035943925054292115),(416,100949106390486919353589774),(417,11677712430),(426,2028466290842674116885172300431366),(428,127007620407462),(431,12175256455500821782538),(436,119860593524939),(437,113263389532298),(438,119860459298954),(439,119860593516682),(447,101167352160403),(459,284758551601769319139853516814),(470,111225898279992691517685777),(482,827013462945659626067772170254),(486,1121528814205788361),(492,2028466291749516060052333485178886),(500,12470404365078758055954),(501,282280555275775397087943393298),(502,138554572284028),(512,1089990970954121427),(513,65894427117316265315844242),(514,1089988771796639890),(515,1089990970819895442),(516,1089990970954113170),(521,21542994014),(524,576512433376870442),(528,7859263338288086687922),(530,1135043461982658745),(541,68725785378858),(544,8929251051358054056050),(546,8412526042313250930856),(557,1139547609419415733),(562,122408203798455938494070850),(564,1508769654561849426),(573,9187568539678377894089),(578,2028476197083329784508317662986258),(586,8412683683694915371158),(588,9150634513636217192623),(590,98967590600810),(612,1837520880809984078),(620,194620672491619),(621,194621209362531),(622,2089323418942223337116358244769809),(623,69521315265630145689002178),(624,1982691),(646,1121529912375042229),(657,7158129430352400441490),(658,13282160193960348811304),(659,2434149150677748454006948261855266),(660,13282196226605859799080),(669,1080992019110232232),(670,1117020816129196200),(671,1117024664621220008),(686,2535581007851665260734022372622370),(687,133055739748507),(688,2271899778577775211286597128749090),(689,13429788193594314162220),(693,623994322876126891871718162570),(694,138554573168812),(695,131957301805227),(696,138554371711148),(698,103367400792108542938767439),(700,37783101309053011734274065),(718,7708172398800220013494627191185437),(738,13724918087124272185396),(739,13724936103172250435636),(743,37783396497502685851615326),(748,1117027414004367540),(749,1135041812513849524),(750,1135043461982617780),(787,28455207006),(794,14351864145614343323654),(795,8486466158039661658246),(796,14315123789751604543522),(797,14942159955973048975366),(798,15089733908562725388294),(799,15089887040847405711394),(800,120410684440718),(801,13577366650333239574576),(802,3023169),(803,1544765462205054998),(804,3547451),(805,1135039612819210412),(806,3481873),(807,3547409),(808,3449113),(809,3547417),(811,3416349),(812,3547421),(813,14499591230488700059682),(814,76171514199765414411894955),(815,14794739135668052885538),(816,14499591248083033849922),(817,28992077918),(818,9187573042176412975271),(819,3186983),(821,15237492523032788721675),(822,3187043),(823,127008090284167),(824,3187015),(825,1445681871819456550),(827,3449191),(828,4722789847626051534862),(829,232756908816962640674497576974),(830,3547439),(831,297140974714950986839901093940),(832,1630362445917470767),(833,963870387560489046),(834,38689869442725882091987023),(835,9150012935513577930774),(836,19940752691209069401735408180477222959),(837,1364621477110136854),(840,3547447),(841,1441222257623359536),(842,576512433376870426),(845,12803125869022425227324),(846,80273610948675),(852,3547457),(853,14647165200672710262850),(854,2028448957264014187361744988487686),(855,4722636724688360972302),(856,3318099),(857,14942313105852063088706),(858,1035908187906162790),(859,15052993570294320398402),(860,1089951383434608754),(861,247614002861602096447494873094),(862,1080944184179867760),(863,80273610948636),(865,3023183),(868,3481935),(869,3514703),(871,873797845257437327),(872,3187027),(874,1116972981198831736),(876,80273610948714),(877,2810177),(879,3449175),(881,3514711),(883,3383643),(884,3416411),(887,3514715),(890,125903880405126),(891,1884387),(892,136355079839911),(893,175930249510960),(895,4237315833064323790512311869682493201234329634),(896,3383655),(898,2941263),(899,31435871654542306642878486),(903,64685206127272410331078795),(906,3383659),(907,8486326530506415587462),(909,2974043),(915,1544791853705740358),(917,8892204438074592379026),(918,1026919683100868776),(919,38690090848700109735526447),(920,114363102478407),(922,3383667),(923,35063091988392191936053318),(924,35063092006408789468790858),(931,100949254004974105169363023),(933,14056963983500848717912),(934,309521583996834513706558095408),(935,284757342233196325944452268046),(938,2842959),(939,1085489020191482032),(941,136128400889713847613745612530154444308486),(942,626472622171585122908373622984),(944,2454431560583041301546289728946210),(946,38690238422652149052342320),(947,131955691233486),(948,4612231017210527318076),(949,28186771550),(950,623996742093014362358575358152),(951,1044962122311327951),(952,623996742093014362358575366344),(955,119861331747017),(959,4722848418613416312911),(973,80273610948632),(989,2941275),(1006,810743601982406702),(1008,819735405792378934),(1011,101716839293074),(1012,4464539957833446432793),(1014,927821796849270862),(1016,963869287847886934),(1018,981864992377716826),(1019,175930450837533),(1021,284757342233196325944452268058),(1023,8523377664984039940300),(1025,981899081869263046),(1027,4612194984016132948048),(1029,1135039612819472588),(1031,1135006073687965820),(1034,9187505488733436240066),(1068,14765719633),(1135,1094495120471548102),(1136,11677868081),(1137,196819561537603),(1138,196819561537571),(1139,1026942225639678146),(1140,69520872404140442883547270),(1141,136347495833649),(1142,623997044324460250020454170818),(1143,1445712661903589414),(1144,136905573990457),(1145,70375052902448),(1146,3449209),(1147,3088705),(1148,1441214009541328913),(1149,3383599),(1150,13872496542763753201752),(1151,27717009502),(1152,4685796227187843842207020426387478),(1153,4464634545523806421080),(1154,8523413693231168536710),(1155,36574286196931022469922886),(1156,3383611),(1157,2028448957264014187371642338213922),(1158,3481959),(1159,38689869460746878073749542),(1160,166584602001456),(1161,12416573609),(1162,74962256293719262832951494),(1163,972895730972352647),(1164,8523422700980246069390),(1165,68916778559838786648817806),(1166,96216797241383),(1167,24764219486),(1168,11142297321521979711530),(1169,37783101309046963883597838),(1170,1661854653933240358),(1171,1441222257086496815),(1172,28723642462),(1173,16107044925),(1174,101167352135703),(1175,113811266068646),(1176,918844286824349742),(1177,1360145914559586318),(1178,911162559004888571988586995760),(1179,118209782169742),(1180,1396182408629731366),(1181,130873009199294453656182826),(1182,15680308985535077679152),(1183,1135043461982617785),(1184,132506722082992),(1185,596757225119620152176533700742),(1186,574470071142725062103885766746),(1187,101717040849042),(1188,2629947),(1189,1121528814205984944),(1190,1044962122311065775),(1191,963850593868234838),(1192,819733752497750062),(1193,9297816617319285096494),(1194,6715272446999947296814),(1195,995415378779332754),(1196,3449143),(1197,68915929865476964667949194),(1198,4722929496600915443760),(1199,28413151371721600210911258),(1200,3416379),(1201,38690238400127003888533533),(1202,9335169526511208620205),(1203,1134987379708313724),(1204,1040449725382910154),(1205,1139536064882999490),(1206,981863339888590894),(1207,118209245298823),(1208,3481903),(1209,3505133601425021083662),(1210,2535581007247608269365023139553294),(1211,1026937277300465858),(1212,977399329055998120),(1213,69823066965553753801965702),(1214,64080595611984007657504902),(1215,3383607),(1216,544999332492312632),(1217,3505129099475332309014),(1218,3505133605823738855446),(1219,3383639),(1220,13893132383),(1221,2810191),(1222,792729753295634571),(1223,1040432131183337622),(1224,3416445),(1225,986407080079573139),(1226,113811266068650),(1227,14315123807345938333762),(1228,7932924192900087103622),(1229,96217603424395),(1230,14430003350),(1231,113811198787734),(1232,9298249004114326233178),(1233,9150283194377475915866),(1234,3383631),(1235,27506309415048039130251290),(1236,34760011924706101771681818),(1237,9335174030109896622264),(1238,9298280537558256320614),(1239,136353804197974),(1240,1135022013384884302),(1241,1139543211708653646),(1242,1139547611231748312),(1243,1139543210836205744),(1244,2941271),(1245,1544791853705510950),(1246,1035945575462789254),(1247,532377693099126095157727977610),(1248,1044962120432017583),(1249,1040432130981970062),(1250,133603012305043),(1251,8486484121853924925523),(1252,8929260079443331440723),(1253,2064445),(1254,68725785362461),(1255,15435874365),(1256,16241279037),(1257,138550142541870),(1258,15503745190),(1259,13208413754460270542886),(1260,972895731307430035),(1261,74962293209726508034556072),(1262,16711983288),(1263,3481969),(1264,309521584070648513799190675530),(1265,127007553347719),(1266,11585118287070046167066),(1267,3449203),(1268,101716705263788),(1269,209465555517496),(1270,563013731270230072),(1271,4722929496600915410973),(1272,8486484158686758821927),(1273,31133344988682524920258574),(1274,13688060625574446301264),(1275,15200693644016407478328),(1276,113812742193233),(1277,138554371571884),(1278,316950433453554850310979813432),(1279,226507985748024),(1280,176475643199514),(1281,427872754281455642),(1282,34760565169384181473787918),(1283,3122240455364105195389349438561857214248787978),(1284,2028404384168011861222355525255174),(1285,2170465435547780508135207559380998),(1286,113643749955256794804297784),(1287,3416435),(1288,132505110683697),(1289,1360145914492403726),(1290,136346555850807),(1291,616567892894588977933123772566),(1292,4722636725238720970766),(1293,4612167955817473122318),(1294,37783101309053563100954672),(1295,936862532081139847),(1296,14020628948305098670140),(1297,69521315265629591570571398),(1298,9335174030110232281289),(1299,11879669898),(1300,2213834494667856855054),(1301,16643465271),(1302,176475643133978),(1303,563002183982071834),(1304,1116988373153439787),(1305,8892357580805304344770),(1306,10335928343),(1307,13208332681418425950255),(1308,1414193508939915290),(1309,113643491664804369251631160),(1310,4243179009707813871642),(1311,1666395090623021111),(1312,1117027414004408500),(1313,9150634525731381903510),(1314,4243179011906837094422),(1315,3481963),(1316,3984978658961488429082),(1317,103915594293390),(1318,96218677321870),(1319,1630362445917274159),(1320,3416427),(1321,2974007),(1322,1103514963975757970),(1323,1135039611141693582),(1324,8892375604000108069040),(1325,1085497268072218825),(1326,8486335539904828006570),(1327,562165746292053944971454513336003915743298),(1328,4722929496601989185592),(1329,13208918158718316372038),(1330,9298086821201158496334),(1331,132505916866767),(1332,12765570287955625000989),(1333,16107552817),(1334,25577393810342749760629556947743772732714110763015),(1335,16106528815),(1336,1396207697464320022),(1337,14020088508102268911676),(1338,8117553797862142460051),(1339,76473081513329574081519810),(1340,8412683686994054316182),(1341,118211393167510),(1342,8412683685344585539734),(1343,1040449725315760270),(1344,114363102093451),(1345,8412710713540291920066),(1346,120411020501200),(1347,118211594215559),(1348,8412710711340798935190),(1349,114363102478511),(1350,1085485721589465289),(1351,131953543487656),(1352,74962293209726508034818248),(1353,1026940026482163906),(1354,1026938926433427591),(1355,175933739761724),(1356,16926990832651539952484374),(1357,1121521666105114818),(1358,100616455241779),(1359,16644513965),(1360,68916926151810173283926151),(1361,76171514204269013838266580),(1362,1026942225773822146),(1363,995415928669397142),(1364,136904768684149),(1365,136903694131305),(1366,136903694680169),(1367,75264635363109006095352008),(1368,9187559531376926834827),(1369,1914089222441615402),(1370,9187573055923462799573),(1371,100949253964441708053258310),(1372,113813011087535),(1373,132505044336838),(1374,96217066496016),(1375,125908712800351),(1376,2028404385074964498368057458114566),(1377,1117012568180719711),(1378,8043708237934213775455),(1379,1085492868750647490),(1380,9298280542513307254996),(1381,981897980679020598),(1382,37782916841616122325475354),(1383,119860592631832),(1384,119861130412127),(1385,125908444364895),(1386,7896134285344537362527),(1387,117661570195551),(1388,117661569466463),(1389,117661569376272),(1390,963883581632667694),(1391,1080981572138434655),(1392,119861129429019),(1393,9187577545776107536564),(1394,37783101295544413486030865),(1395,100067235536942),(1396,940872212958198064136441004061),(1397,968374534997622918),(1398,977398780709625990),(1399,576493741008093210),(1400,136905573990569),(1401,4722789871818260496410),(1402,563012082808258608),(1403,136903627784342),(1404,175930249510941),(1405,916185041101089603360561643547),(1406,13356005721448725102666),(1407,1121528813870252208),(1408,132505110650929),(1409,931003754997659810073753878577),(1410,113650834045464184061886489),(1411,9298244508218461757648),(1412,264948790558054204299589271594),(1413,1040449725517127830),(1414,8486479672687237652682),(1415,1085494518957400233),(1416,1035925232752582790),(1417,27918336094),(1418,4722929496601989464156),(1419,4612172457768705785904),(1420,9187577559523492823249),(1421,13208386729564038815814),(1422,576512432705716250),(1423,4722789852024635015190),(1424,13577744960948678787176),(1425,118761685926023),(1426,114363102478471),(1427,73148498570860252624249006),(1428,69521204589670402503540930),(1429,75264635363109006095343816),(1430,136903963369680),(1431,8486331036855090659496),(1432,15906570445),(1433,8966158070098450620623),(1434,9187577559523492856024),(1435,13208413754460270772294),(1436,950360688727310483),(1437,1121523315976634537),(1438,1044962122311065769),(1439,1121523315976364201),(1440,70126220951341723301773506),(1441,1040455772629557383),(1442,576512433376804890),(1443,1121530463808970968),(1444,118211594018951),(1445,5111783787408652626005323712725159),(1446,14020628999432590827580),(1447,70375052869680),(1448,7302553858654636807934968194465862),(1449,75264118741673954950840514),(1450,8523391177981945307337),(1451,76171514199764864455123152),(1452,4612231017759879962649),(1453,119861331779735),(1454,1040450275608510671),(1455,1121528814205984976),(1456,1612380482799722594),(1457,616566985868164851538708725954),(1458,128457260727661745998151750),(1459,1121528813870399686),(1460,1441214006856900633),(1461,166580038483994),(1462,5132066196709925222530982016852142),(1463,9335174029561080512725),(1464,2312442300053332916468614301057042),(1465,4464621029226359226415),(1466,8892393607397393498168),(1467,2312459644209835472649726114201618),(1468,118761685827767),(1469,14631002247),(1470,17780452892580513814275791073520713762),(1471,100615380738099),(1472,1094492920239800467),(1473,2170475350252355925755882562535503),(1474,1040449725516931207),(1475,70375052902456),(1476,1121523865061089449),(1477,68916704768357243050016915),(1478,118210855911559),(1479,69521130771167260804972683),(1480,569518312424587249826945130696),(1481,569518312424587249826945106114),(1482,13466573562360965169186),(1483,4612231017210325631005),(1484,7600842269375960531078),(1485,1666466560019808338),(1486,8929151935873978343439),(1487,13318846477486608433158),(1488,9298248997517256466510),(1489,284758853980834210783664201807),(1490,8389378096),(1491,9039931532844889342146),(1492,11843386224801097809980),(1493,563016481660141593),(1494,927840490828922958),(1495,4722875446807511892016),(1496,1080982672120635598),(1497,8929206035155875692742),(1498,132505110683753),(1499,132506990485703),(1500,103375480398456633684475911),(1501,9187564044322335940742),(1502,130305953980554),(1503,9187523509179930837204),(1504,916177787583101432530488442964),(1505,118207567044679),(1506,1630361895557636173),(1507,1012658830855501803807421095942),(1508,133056478109894),(1509,127008761258150),(1510,118761685827719),(1511,226507985715248),(1512,101167351947411),(1513,1441220608356393001),(1514,921139219441970303187357958226),(1515,76473745672681269380055234),(1516,1089990971021205705),(1517,8929264583050610270409),(1518,175930451402808),(1519,1135039612752363721),(1520,1666466566462398514),(1521,13761721467540317995042),(1522,136904767873081),(1523,623997044361353740367232049351),(1524,8560329705972183711912),(1525,1089971726278901906),(1526,133056410607751),(1527,136905574121529),(1528,75264524651118265860980930),(1529,9187505488733838868674),(1530,1121523315976560841),(1531,70126220951343373106135234),(1532,76171514204269013838307544),(1533,623997044361412295409798979800),(1534,9298280542513911234761),(1535,21475860528),(1536,1139547610493149365),(1537,4722888963654916227154),(1538,76171514204266814009647305),(1539,1121523315305275561),(1540,117109666349102),(1541,136903627743435),(1542,5111783787408652626005325860470984),(1543,15089945614031377539106),(1544,16616688715104353167133541411229655046),(1545,8929206035155875651785),(1546,8523364151436311453843),(1547,14020088512500852293692),(1548,1026942225639629000),(1549,8855486620551492485288),(1550,972895731106373779),(1551,1094493471136735379),(1552,1135039612819472587),(1553,1094493471136465043),(1554,1135040712935071945),(1555,41875712501563176193595377290988552386),(1556,1026942225236975816),(1557,544759813907237043329574289551),(1558,4722884429815900200982),(1559,66499000698578623949652118),(1560,1630361895557480459),(1561,1044962121035997319),(1562,1089990971155439762),(1563,1040450275608486035),(1564,74962256293719262833090758),(1565,100067437764751),(1566,12618090910408166268950),(1567,12618090910408166268998),(1568,4612231017210124402744),(1569,8966090515553747280019),(1570,563016481593032760),(1571,563016481593032729),(1572,34760011924705551143452694),(1573,995415928132460742),(1574,13761568335255637671942),(1575,1139543211574493391),(1576,76171514204269013099806889),(1577,1630362445917470765),(1578,9335174027911947329752),(1579,14020102025498287898653),(1580,1117024664621359281),(1581,1089939837421527146),(1582,8080624277619236724887),(1583,972895730904776839),(1584,1116992766971658265),(1585,175930450771997),(1586,563012083009585169),(1587,68722698305562),(1588,175930450812953),(1589,819754099772031030),(1590,1085463729074946190),(1591,932356186829086859),(1592,981904030141407378),(1593,8486322025257252274310),(1594,96218408665226),(1595,792729753228722314),(1596,100063880560694),(1597,1044962122311000233),(1598,114363102445743),(1599,8043712772873949134986),(1600,1049465169229701263),(1601,1040428282691272873),(1602,1085497266528559277),(1603,614091105752709613889171071176),(1604,11585118287072999104541),(1605,96218677100583),(1606,7969961822627082592394),(1607,1396179110161997846),(1608,1135040155125456912),(1609,70428415436174596618125454),(1610,8620303888645783627377463232553007),(1611,31133344984174525769981966),(1612,120410952851598),(1613,3505129099474057240598),(1614,73148055835491134084399250),(1615,873796744135131270),(1616,8486322025256245641350),(1617,981898531509231754),(1618,96218408771726),(1619,114852675792886373519163437),(1620,3505129092876987473942),(1621,8929205985121787617370),(1622,8486470663288824971398),(1623,69521315270132641979064454),(1624,66499000698578074529382538),(1625,1040432681274695830),(1626,4612203984615029022742),(1627,7158124910807975280774),(1628,13893132463),(1629,1085495065357689003),(1630,64987400589598832329089163),(1631,7933036814229268979851),(1632,4722614207239979999254),(1633,981902926401323098),(1634,8486321992267675230262),(1635,1040455773166624934),(1636,69823804979453883109982342),(1637,73148498413213370851410054),(1638,2089335797133173826439968242941962),(1639,13651113095330943262802),(1640,13651113095329869389879),(1641,139100435464246),(1642,1878064824006098994),(1643,4722789847626051567654),(1644,1396179110161997862),(1645,125908511481958),(1646,8412692696942356586638),(1647,138553297944777),(1648,1040455770549117063),(1649,1630414672719790122),(1650,1044962121573064870),(1651,15369633904),(1652,8892393611251523592342),(1653,128107534688406),(1654,770184262132891674),(1655,1121530462130905270),(1656,73148498413213370851410063),(1657,127008760782983),(1658,1878064273109434418),(1659,175930249437201),(1660,9298239972725211521038),(1661,226516307804208),(1662,100615448510550),(1663,117659959222411),(1664,824243403734728790),(1665,873799495061913738),(1666,96768768532615),(1667,1121528813870399654),(1668,1360178899908419626),(1669,9187577558973266985127),(1670,4243179009156313194518),(1671,6789226075725338370219),(1672,111225898316026438285582384),(1673,121510666264714),(1674,13577348635934797389871),(1675,1135039612752527561),(1676,4722848418062922276878),(1677,8892357585203820658882),(1678,9335174027362191507637),(1679,104576031423286146071388186),(1680,1508763056686776390),(1681,4908912642396202648349303235002568),(1682,1117024664621359272),(1683,131957033476281),(1684,1508732266602610702),(1685,76473450448208299493490882),(1686,118761685573767),(1687,1117024664621293736),(1688,1103500670391722134),(1689,133055068405939),(1690,623997044361407792359927382222),(1691,986394982230483078),(1692,1103483076057931942),(1693,6752183951195412414550),(1694,986403780873633931),(1695,70428415467721786926940354),(1696,96768768655499),(1697,1089972277175812262),(1698,9335151511561802580140),(1699,128104850071694),(1700,576949579437753854169768378502),(1701,569518312424582741825109966982),(1702,1135044011469701289),(1703,6457112607209724887118),(1704,8458230325794783869926468705558554),(1705,70375052804125),(1706,8929048386624566739079),(1707,563013731270197277),(1708,96768768688283),(1709,13208386729564038815782),(1710,153825742750172195952898288667683769876514),(1711,18777556488058129388781529378379333666),(1712,128106460790951),(1713,4605268598939598189212183455571010747722170402),(1714,130303940485286),(1715,623996742093045888653330841768),(1716,13208337187767973437478),(1717,8080547694431781896326),(1718,9039994568394855858318),(1719,16175112368),(1720,9298194954321929101383),(1721,69521204589668203077222534),(1722,101167351849095),(1723,15385147569556775731260),(1724,569518312424582728630970433670),(1725,69521130766643865874161798),(1726,7158129430351393734795),(1727,9150666051479267508390),(1728,8412544060559849750675),(1729,9298276032309361516649),(1730,14462490573459618586630),(1731,1121530463808970936),(1732,7158165463547801387146),(1733,7158160955548516860042),(1734,58639691477378641496719494),(1735,9150675058121249792105),(1736,4624869764775942602002249773301894),(1737,1116991675178483832),(1738,932346290217803914),(1739,100615649910926),(1740,878302542450212950),(1741,9298249001915302977622),(1742,8929309626193575076015),(1743,13355924648408021327914),(1744,1094498968359288949),(1745,284758551638698843234070356047),(1746,13651113095330339184727),(1747,20106601897586539520666268628722851846),(1748,1135043461781430389),(1749,124806650757288),(1750,74962256293718160435437736),(1751,564559297457987292910505246854),(1752,1135041812513841332),(1753,1089984367172657233),(1754,9298249016208954138736),(1755,1117012562744901725),(1756,9150675031733708955702),(1757,108203325485551235583762502),(1758,41875732793879927379801613684080050376),(1759,113643749955257346237980728),(1760,3166841946425577600608726120151796729356886022),(1761,15680295474736128458800),(1762,896317493198766215),(1763,2292159898610742275262896285294626),(1764,136903225057464),(1765,1085481873164337325),(1766,75264524628594219201986733),(1767,2028374673607142817089751238328326),(1768,74962256293718160435454127),(1769,75264524642109965081100456),(1770,968375087236792467),(1771,1040432681274720431),(1772,114363102224523),(1773,1040449723772100783),(1774,8486484121854260568154),(1775,16913219699),(1776,118211460325577),(1777,76472970801336635964907714),(1778,76473745672688417816322242),(1779,626472924403071553963424415938),(1780,100059182391339),(1781,792729753228525706),(1782,69519950035413761051132071),(1783,1035926881885814886),(1784,2170472873464402218495466168180754),(1785,9150620988537844391975),(1786,13651108582381641228307),(1787,1094502817254269129),(1788,1094495120404390089),(1789,233104854622302),(1790,4464621029226359152665),(1791,1441222257086529583),(1792,117653516001335),(1793,16711983320),(1794,11142869348493644128270),(1795,1441290426337656880),(1796,11807051246225632722992),(1797,16644964481),(1798,576527279065587760),(1799,7158165463547868733606),(1800,1950125162796302374),(1801,2434178864865948503441732438204450),(1802,828762948831068275),(1803,1010195646232350740450671951938),(1804,10847144907794660253719),(1805,74962256293718159898493070),(1806,896302744545095595916033155121),(1807,1914089222441812010),(1808,932341891634380939),(1809,932341341274325127),(1810,824255500577259655),(1811,1950089428668399654),(1812,986402681496125579),(1813,132506990518448),(1814,5050924177383547087601424062087336),(1815,4612194984015730294826),(1816,8892294512816187367510),(1817,614091105974079553821231145102),(1818,175933739737144),(1819,7505328435577908255056601729613842),(1820,4908939875867808660333392436887608),(1821,113811198754843),(1822,75264598474125008059375810),(1823,69521278340602505079373966),(1824,10067492891),(1825,13577380161131920351249),(1826,1396207697397170198),(1827,8486488679886425268418),(1828,963870387560513622),(1829,517286689427102108695301729244003095109658),(1830,963839045975892054),(1831,8412706208291061620930),(1832,13724936103172250427444),(1833,10884029392041627942946),(1834,96768768688143),(1835,76473450488739594815995990),(1836,75264524628591470892826800),(1837,963870387695116374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400952,get4 s2400952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1272ec60315a1 0x38b41278a5d038e 0x18642c7894b0a6e 0x37942c846198c3a) (w 0x2a6c59a461d8c46 0x186430e86150aca 0x18c431988951122 0x1a0c44b884d1116)) (q (w 0x28e230cce491cb6 0x289252ec69f1212 0x28964b584bd158e 0x18c431988951122) (w 0x225c426888b1c92 0x395a30cc6190d06 0x192451c46839226 0x36fe3178dbe966b))) (q (q (w 0x28826f2c1ff1749 0xce42944a218a9e 0x1e0a294c4fd0a02 0x19cc37d4e2d83fa) (w 0x395e1c683049c93 0x1bf42ac84db0d01 0x89431a863b0c72 0x19ac15182b7044e)) (q (w 0x5540a689090e2a 0xacc37d8e490d3e 0x3804724466b8346 0x55c700866a9c93) (w 0x223c0d18e2d1c92 0x20cc3f788891096 0x19ae44b86191032 0x6840aa814d1581)))) (q (q (q (w 0x68c20c4e498336 0x103435883e88833 0x19ae300866a8d63 0x39462d08e510b49) (w 0x18fc336874509b2 0x3e451a4e5b8c72 0xac43e34e5f80e6 0x398e23184d29cc3)) (q (w 0x223a732c3cf0b25 0x1a7c48482a30346 0x89c40c8e2d059a 0x224c7008e611066) (w 0x186630c88330cd6 0x1b9c4c88e4b054d 0x19ae34f86a11212 0x380614882930fe1))) (q (q (w 0x16442c9856917e1 0x17e4510859497e3 0x9b45ad85b29443 0x399c11782729ccf) (w 0x6ac3f886650b9a 0x68c1514e6783e2 0xa8c05482389cd3 0x341464f40a9854e)) (q (w 0x5ac65982711a82 0x342c1268b4a8473 0x39b626b85a49cd7 0x188a63bcd4118ed) (w 0xd3c2fd4e6f8556 0x39c660085d50a76 0x158a59ec1971679 0xddc2b14b95972a))))) (q (q (q (q (w 0xa2c48480a89ce7 0x68c16981330d3e 0x39d60ff88f28267 0x394273bce2d11e5) (w 0x29442a64e798e8a 0x9c273dc4d71626 0x1e9a73ec249049e 0x3a061688e7f851a)) (q (w 0xacc31688ff0d3e 0x8e2741c895112e 0x2ffc16881f704f2 0x9da742c2b30c5a) (w 0x82c3c14e878b5e 0xf3c6128c269d13 0x2134445860515a2 0x13ec19b85e6984f))) (q (q (w 0x2f142ac8761090a 0x183c20680ad0442 0x23d46678119182e 0x1c0438a87351322) (w 0x135c34f86a10d46 0x224c6cd8e81015b 0x1fbc444884b184e 0x225444b82b30c5a)) (q (w 0x1216447888d1d06 0x7c44ef81f71a21 0x28bc16881990d4a 0x22c3d38ae1051a) (w 0x3a06159862d15a2 0x2f4c3ac82051ac5 0x2b430782bf17fe 0x18144498d9b09ae)))) (q (q (q (w 0x121444885511d02 0x2224425888d111e 0xacc31682590fde 0x3a0c30c8895112e) (w 0xa3467642bf9032 0x22c3d38ae11386 0x2242242c61915a2 0x366c30785511b3a)) (q (w 0x264444784850c0a 0x3a0c15f8e850d42 0x18b430c884d1032 0xafe44a88970566) (w 0x4ca242c60515c1 0x222442585591c5a 0x18b430c82590fde 0x1bfc34041338566))) (q (q (w 0x7ec0fc8a470eb2 0xa9c63386971212 0x12140d182b30c5a 0x33dc3c141338266) (w 0x2ffc3228d1483f7 0x309c44881ff0aa2 0xafc44a8897111a 0x4ca322c88f1d06)) (q (w 0x13d42cb87ef1112 0x225444b888f0c8a 0x2b40fd4133857e 0x18b43f788891096) (w 0x39fc71c40ad8566 0x19cc5ff41fb8566 0x24140a58e2d0c8b 0x68c27081fb17da)))))) (q (q (q (q (q (w 0x366c44780ad111a 0xafc74181331126 0x2b630c8897112a 0x7fc2a88ba917fd) (w 0x366c44780ad1122 0x18b444a82bf0266 0x225a056c8970566 0x183a099ce2d174a)) (q (w 0x154444841fb9556 0x18b4726866a857f 0x1fc733466b8566 0x27147078d8902c6) (w 0x3a140fb82790dee 0x2b843358bff05a2 0xacc316884d0c0e 0x223c30c80ad112e))) (q (q (w 0x1214303466b910e 0x20640d18e2d18ce 0x121644788970cd6 0x19ae44b862d0825) (w 0x28846b2851316c1 0xafc30746ff8b22 0x17e454d85b51282 0x19dc27e85130bfa)) (q (w 0x23fc0a5876b0eb2 0x9e44468e0f09ae 0x2ffc1688e8503ee 0x206430288930cd6) (w 0xacc316884d1116 0x223c30c80ad112e 0x8aa099c133090a 0x44408a8611082e)))) (q (q (q (w 0x242432b8991054a 0x8ae257869f0d42 0x7c46ca816911d1 0x3a140fb827903e6) (w 0x1f1c1158bff05a2 0x2b8404587a70b2e 0x21344438ad10c0e 0x225c159862d04b2)) (q (w 0x186405681330bbe 0x34040708a228457 0x134a15fc08b133e 0x34f220bc5fb169a) (w 0x2a6c23e8485880a 0x105a335c84d1116 0x362433585fd0b16 0x8341078e011b02))) (q (q (w 0x190a20bc84d1116 0x1a7c38a8afd072a 0x2fc21cac6a513be 0x29d2474cdcd150a) (w 0x2632510c94f06d6 0x12dc0218a2100fe 0x2ff44748ac707a2 0x21344458e011b9a)) (q (w 0x10e6a682bf0c0a 0x2b1c27e847d1559 0x10c70786ff0296 0xe5444884170087) (w 0x213444582bf10e6 0x264434f8701112e 0x223c44684d70d42 0xafe30c86051126))))) (q (q (q (q (w 0x42c67e8d55129d 0x10a1cac6190212 0xe5444b884d1116 0x1a844c8869f0e02) (w 0x224c447888d09ae 0x2242021c6190c0a 0xafc0fb80431d12 0xe5444b82b30c5a)) (q (w 0x19ac55840438c0a 0x22c4cf8d0101b6 0x5ac5f68d9d120a 0x1864302839509c2) (w 0x4d411486b0857f 0x80c08c8ccf0c22 0x1c0c3c18a0f1322 0x17ec28985b509fa))) (q (q (w 0x18b43f788890bfa 0x362220bc4d70566 0x2d2a335c84d0cd6 0x19ac1bf8d811b9a) (w 0x58c3d38c69082e 0x9e40bf8e0f0296 0x10c5ff82d103ee 0x224c1ca82bf111a)) (q (w 0x222c11584830c0a 0x225c159862d109a 0x4cc4478619015a 0x38b45708c668087) (w 0x18f403e84c8815b 0x242415182290f06 0x224c34f80470042 0x2ffc6338a190c8a)))) (q (q (q (w 0x2b42418e2d0c0a 0x4cc02188190346 0x225c31682b3111e 0x38ca010c7ef1096) (w 0x354c3e34043879e 0xc4448740ad8c62 0x18d4045814b10e6 0x8a431c81f103de)) (q (w 0xa1c0cc81a7033e 0xb4415382a50516 0x258405681f71cc2 0x1fbc444884b1626) (w 0x37440f940ad8c62 0x2fb44828d9d0116 0x1a7c056888d02d6 0x22543188ae111fe))) (q (q (w 0x1804270888f1126 0x8430186190042 0x4ce31888fe815b 0x38b43188e7f05a9) (w 0x206444a81330d3e 0x22c4e140ad815a 0x398457082a68267 0x1fc42b3858e8457)) (q (w 0x13f42898c011c62 0x5ac0b1888d09ae 0x1fc67e42bf8296 0x66410c81f504ee) (w 0x398457082a7054a 0x18643008893057e 0x8444787011212 0x20640d1822a872b))))))) (q (q (q (q (q (q (w 0x23fc3198891072a 0x180c48480ad111e 0x82c55e422b8042 0x66444880db03e2) (w 0x86415382bf04e6 0x1dac34a86490cee 0x7dc13c8e0f0cc6 0x398457082d305a2)) (q (w 0x843008893109a 0x2b4115869f111e 0x67c5ca43958c32 0xd5c528854d0a8e) (w 0x1c3c15f88730e06 0xdfc3118d891cfa 0x16442c68e310bde 0x11fc1b8856507a2))) (q (q (w 0xa1414489ab1536 0x18243f7888904f2 0x18643d386011126 0x105e445884d1122) (w 0xd5c15f87050739 0x71c439807303de 0x187453383b51496 0x38043418dcd0b22)) (q (w 0x1864426888b0522 0x2a6c2b28e2a857f 0xb340fb82bf1356 0x3984426888b082e) (w 0x22446ce888d09ae 0x2b4115869f111e 0x186401086011126 0xe543198891144a)))) (q (q (q (w 0x2b4010884d1116 0x398473b42bf910e 0x350a1cac2bf1032 0x52c29b82110286) (w 0xf440ef85910b1a 0x26ac34b8a9b12e2 0xb345708279054e 0x68c426888b1c5a)) (q (w 0x18cc448888f1032 0x105e30c80210c02 0x159c54d8e011355 0x1326426888b0aca) (w 0x843198891082e 0xafc1ca8e610c32 0x180c056822b0d3e 0xd5c52740ad8042))) (q (q (w 0xafe0b18d428457 0x2b446ce808b0085 0x1864300888b0c06 0xa9c48e84fc8087) (w 0xb4434f89090e02 0x270c446851509ae 0x1a7c48482a70332 0x1e9c1468e6105a2)) (q (w 0x223c5688ae10116 0x224c44a86250c06 0x10c44886190c02 0xa9a021c021015a) (w 0xb4c34f8ae11212 0x223c1cac1a30c4a 0xf3c2c881f7082f 0x398456880431032))))) (q (q (q (q (w 0x7fc20b461d815a 0x2b4730861d1122 0x8430180431032 0x2a2c3bb8b908087) (w 0x36742b283cf14ce 0x344444644178c36 0x6640f889c303ee 0x1a9448489df054e)) (q (w 0x398430c82d10d3e 0x153c31284171122 0xa3430c86010086 0x2b8444a80210f4e) (w 0x105e0568ad10116 0x280c4c0859b1491 0x1f1c57084630562 0xe5230ecad114ce))) (q (q (w 0xd24158894303ee 0x12f43e3831b0632 0x200c0d1861d12d6 0x222c2b283cf111e) (w 0xa34568854f109a 0x3424285461d8f4e 0x138428986458346 0x23ec4ef857f111e)) (q (w 0x249c446869f0d4a 0x187444881ff0e5e 0x224c14684171032 0x189401086010f4e) (w 0x10c2a78895015a 0x2062021c0210c06 0x7dc1b183951b2a 0x163454d85f5161a)))) (q (q (q (w 0xf3c6958b5f0b22 0x213444584c9079a 0x1864021888f1cc2 0x105e0568ad10042) (w 0x31f454d8b6f12ed 0x35e431b830706c6 0x52c0b484d70a02 0x6644e181f5111a)) (q (w 0x22c4848701054e 0xe5416988190d3e 0x1e0c20b88910416 0x18045708893111e) (w 0x21344458ad11cc2 0x10c05686250042 0x8601086030c32 0x10e0d18b6b1265))) (q (q (w 0x1f62056cdc30d49 0x7821cac7d50b6e 0x7f4349441780fa 0x31ac29b883e8993) (w 0xb6c16f844e8c3b 0x7740f983428cd7 0x7760fb80730296 0x28da341c20705a9)) (q (w 0x72c4a546b1861a 0x2240fa41d183a2 0x1cbe299850e8dff 0x1e0e5158c610f3d) (w 0x1fbe0a4801312b5 0x19e23f8c91f0b05 0xc1c61f467982ae 0x110645b84409033)))))) (q (q (q (q (q (w 0x22360fe807d1431 0x23a63c982810ef5 0x247616982d103fa 0x9c24a1c0611779) (w 0xb0c46b495b8256 0x18d4390498d8fa6 0x213c3bf885e9407 0x52c6b44a2185be)) (q (w 0x21d408187c4946f 0x293e0b38d429493 0x2a1627584e70bcd 0xb540a5827904e9) (w 0x14ac2fe4aab83c6 0xba41718508955b 0x2d36209892695c3 0x256a5b0c5d30bf5))) (q (q (w 0x7f43bd495b825e 0x28c651888ce96d7 0x1dd25d4c0090659 0xcf433f4bbd8562) (w 0x18c40ff8e0c8cff 0x309e3198e7497a7 0x1f42630c2270d29 0xc342804ced86ae)) (q (w 0x5400c86b49a13 0x21f42a8887e9a2b 0x20c414088829a57 0x31ac1408d929aa7) (w 0x3400b86be98d7 0x5c35e4d638026 0x16926e1c013001a 0x242a6e6c22707c2)))) (q (q (q (w 0x374644c87f3109e 0x18ea700c7150a99 0x338a082c105020e 0xf6c35641078346) (w 0x2066231881899c7 0x1fba715c56516bd 0x55c6ad4e2d838a 0x233c34488d89c63)) (q (w 0x233a719c86b1172 0x32244524e398346 0x322646788dd0fae 0x28a2726c1a31195) (w 0x135c3404a298346 0x4c00687f49cc3 0x22cc6e14e67802e 0x39d618688c29b87))) (q (q (w 0x116a733c89b1ccd 0x1f43c2445b8522 0x8040f14e7790ea 0x39fe45087851cee) (w 0x9d423080371959 0x9ac22b85109d03 0x25a41c285909d07 0x30e422f4e858ffe)) (q (w 0x37c07381309d13 0xc8466d8e889d17 0x3a360d188d09d13 0x2d745ed8c5d12d1) (w 0x1dbc61c89151a5e 0x35fc27a832119b6 0x2fac0b78d3a98bb 0x3a2627a8e889d1f))))) (q (q (q (q (w 0x3982527c13f149d 0x13bc2844e618aa2 0x2d7420f8bb29d23 0xc8422f4e938642) (w 0x5240068dae9d2b 0x23fc4fb4daf8026 0x246a74bc51513ef 0xc8453f8e9985ca)) (q (w 0x290469885d89d37 0x3a762da86229a63 0x3a7e01a845515d9 0xeb274cce990765) (w 0x350a48fc201123e 0x1fc25a5c9dd1696 0x5cc59747f18a2a 0x316e2a88c5a82e7))) (q (q (w 0x3a860b381930a15 0x22826b1c7cd1ac5 0x5bc6814ea394e6 0x20448c4ea592b6) (w 0xbc2d882769d4f 0x1b5474b86bc9d53 0x2e45cc4eab8d6a 0x10c45f68e8f186e)) (q (w 0x220a5ccc0e508ba 0x1e42747c79300fa 0x2040904b9d973a 0x30963008c249d5b) (w 0x345a5dfce03177d 0x546cc4d1785fa 0xd0626383409b33 0x390a55bc4c5156d)))) (q (q (q (w 0xbd426f4e438c66 0x249e319892689bf 0x391a688c62f1a21 0x35bc4ed4e4785ea) (w 0x301617e8c0493b7 0x2ec2293c4e70a4d 0x13a42b04bb18836 0x396617d8e588ac3)) (q (w 0x2e52724c1271c91 0x130c1e24b9589d2 0x130e0938ac0878b 0x39aa560c14517e1) (w 0x646cc4bf193ba 0x347e2628d1e9b33 0x2c5a1a5c34b1809 0xbcc72c4b178566))) (q (q (w 0x132631884c8980b 0x1d92706c6311c19 0x2e8447e47658c56 0x4ba72cc87f10f6) (w 0x30fc4254e6b8102 0x3272433c2db10ce 0x228264ecb490062 0x7243f74eaf9a22)) (q (w 0x9cc6998e809d63 0x3a0608187d09a67 0x134a759c4190d2a 0x129c42c4eb58976) (w 0x3934100878c9d6f 0x40c3ec4eb98346 0x30f4186889c9d77 0xed41a04ebd889a)))))))) (q (q (q (q (q (q (q (w 0x3b061df83409d7f 0x315a491c3bf1245 0x11b43d84ec38966 0x3acc44f488f911e) (w 0x40c44e4eb38832 0x11b43d94ec58f9e 0x5ac4ea82389d8f 0x359e6b389da9d93)) (q (w 0x184c30784af0729 0x3b0a655c60f1956 0x63463b4ec38aae 0x3b363258d671d97) (w 0x1aee27e80290d75 0x3b3e6a1818902e5 0x1b62768c0e504e5 0x154469583b51c52))) (q (q (w 0x145468883ad0b06 0x10542de890a9da7 0xaec62b860f178a 0xafe09f82be9217) (w 0x331c744818d18b9 0x804491418d8ede 0x248e25788748403 0x12dc25c8d170609)) (q (w 0x30561ff8c1498bb 0x345e44e8eaf1149 0x912744c1990545 0x1840f840c5818a) (w 0x3b560b18d409d5f 0x264a76bc2311ba9 0x217c2ae499381be 0x371c688455d8ffa)))) (q (q (q (w 0x9dc05d8bea9b8f 0x3b6e65c8cb69db3 0x2662339c67305a5 0x24da67ec10919fa) (w 0x36c4cf4edd80fe 0x16cc30084249dbf 0x3b861868880884b 0x35ca209c4130531)) (q (w 0x35ce20382fb0836 0x49e09381290b49 0x2312771c3e11cd9 0x3b8661e844d1dc2) (w 0x266a6b9cd731959 0xa2c3414ee5819e 0x3b9e0fe89328d07 0x3b523aec75d0609))) (q (q (w 0x3b9c3b94ed5841e 0xe145484ee78f62 0x200c1d582f90602 0xbfc1e4875c9dd3) (w 0x93412486229dd7 0x47c6c54235846a 0x2ce605d8b389ddb 0x265a777c33b1995)) (q (w 0x11420286350816 0x8446b74ef18022 0x42c67e4ef3828a 0x17c02b863699fb) (w 0x33f62188cfc80af 0x367a212c4251ba9 0x28c40f04ef589ae 0x338a77bc82903fa))))) (q (q (q (q (w 0x2dfc1524ce387ca 0x1a9e353869905a2 0x18145f5802d18e9 0x319a77cc00b0012) (w 0x5a477c4efb8346 0x3bf625183b29df3 0x3bf22b5c2c70ad5 0x3bf60058beb006e)) (q (w 0x3252577c62515dd 0x1a84352899103f6 0x1894161855105a6 0xec01041fb83fe) (w 0x242410c8e68992b 0xb4c0a5869f04ee 0x3bfe0d186250ce6 0x3bfa780c3611535))) (q (q (w 0x131c3e28f038562 0x5a456e802103fa 0x2c3028beb15b2 0x232a782cadb01c2) (w 0x233c46087b1012a 0x1f4c04a87969e0f 0x3bfc4e782b10fae 0x4843028efc9e13)) (q (w 0x3bf60708f05010e 0x3c1646e80950f71 0x10ce21984390e6d 0x355221cc1691c45) (w 0x128449b4d558016 0x2c5f58cf1150e 0x286c3c84e2381ce 0x3c2e46688db173a)))) (q (q (q (w 0x22143ca807d072d 0xe5e7858c4511a2 0x209c41589d31881 0x3be43028e229e1b) (w 0x13842884e239dfa 0x2e1419383fb1df3 0x2e1677e8e2302de 0x17ac0f1807d1921)) (q (w 0x1a7c47d8f0d1cb2 0x189416a86a311ea 0x369c2f64e2394d6 0x1a8c38088f509f6) (w 0x23e41e083c30d3e 0x189428a820b175e 0x2dec68043c1851a 0x2456880870076))) (q (q (w 0x2dec49b4da7970a 0x21ea72ccda7170a 0x327277ec89d098a 0x3c3e72c8c9d8016) (w 0x3c4645084c510fd 0x2d22789c4c50f09 0x369c0738e591d52 0x2e8426289a09693)) (q (w 0x2e145a48f0e9343 0x39a25a4cda701ce 0x1b6c2254b859396 0x1894146846d05aa) (w 0x369e0858eac8db7 0xec272cc08b1db5 0xa345d74ea980b6 0x2caa76dc6250a2a)))))) (q (q (q (q (q (w 0x39464a4f0f8b96 0x25ac2694f158c0a 0x25dc1f88a789e2f 0x11cc49f4f19878e) (w 0x307c76b85b308f2 0x1f5a49fc23107fe 0x15e278dc8cf1e06 0x22bc45f8d93051a)) (q (w 0x1eb43e687891c06 0x5040a2889b1166 0x2a0478c84d1028e 0x24fc69d8081126e) (w 0xec5a486010dee 0x181464a8f15133a 0xb4447c8bbc9e3b 0x3c7e268845e977b))) (q (q (w 0x50c54f8979142d 0x244c02e81f1042e 0x1c5c139807f1336 0xffc69d85b10b52) (w 0x3c5478e8abf195a 0x2d24302803b192a 0x645c58a78942f 0x1041a84a7994f6)) (q (w 0x3c561eb8cce9717 0x304a78ec3ef1651 0x25dc78b4f2188ee 0x277c5904f2396de) (w 0x23f41a98751161a 0x1544312846313c2 0xb941d547518a2a 0xb8c22c48fd85c6)))) (q (q (q (w 0x319400d4b2185ce 0x3c9636c89670d7a 0x29aa793c4971a7d 0x333a794c1f703e2) (w 0x27d6312855113ea 0x131c43d80950f49 0x1e92795c20b0042 0x131c4414f2d898e)) (q (w 0x1d42798c8951e5f 0x1b6435a86b90b6e 0x1d464b386bd0daa 0x256a799c1a31431) (w 0x3cd609d81370536 0x241c1da843f13e9 0x145426b84d30866 0x1ad435c87510b6e))) (q (q (w 0x1af44a786d50db2 0x2784413443f92ce 0x118c41088291056 0xe9478384d31e12) (w 0x129467c8a6b06a6 0x48419d80730042 0x180c06d81091dbe 0x2045114751942e)) (q (w 0x2d243a8843f120f 0x1d2a21fca170c06 0x183428a84d70866 0x1ad435c85b70aa2) (w 0x1af44a786d50db2 0x3cca219c62512ce 0x11b41468f0d1396 0x3c1c78488290c4a))))) (q (q (q (q (w 0x36c010831f14d6 0x1cc040808b0866 0x10fc253849b0c6e 0x10ce3018a171692) (w 0x264c21fc4cd1855 0x267c0908d3b0676 0x10c40728cfd1b4e 0x3cc2219cb490866)) (q (w 0x10cc56f8adb1e56 0x3cd476e8cca8c1b 0x33f46cc8cad07fa 0x10cc306843101ca) (w 0x1f72219ca171692 0x2a6c7768d6303f6 0x262409c813b026e 0x2faa0fdcb490dea))) (q (q (w 0x391c0fd8ccb1a9e 0x1b6435a86b909ae 0x285c5a489670d7a 0x241c21983930c06) (w 0x1c5473041fb9692 0x11046f787dd093a 0xb542b5869f101e 0x29ac13c82931c8e)) (q (w 0x8b40398b4b19f2 0x1c5c09081b10426 0x4406d81091dbe 0x285c5a4862503f6) (w 0x34ea0fdc4330c06 0x39423c8da71326 0x10cc5a481fb0862 0x67c28c890a83f7)))) (q (q (q (w 0x26444ef85490afe 0x1a8435283c30e2a 0x34ac5ff8c650d3e 0x220444287c509ae) (w 0x21dc42387eb10f6 0x18940108ad9098e 0x285c56d8adf0416 0xcb22b5c1fb0c06)) (q (w 0x380c22f83ef17ce 0x15ac0728479195a 0x2d24301843303f6 0x10ce64a81fb942e) (w 0x15ae6fe8f030f61 0x15ac4b687e90f39 0x1e5c6fe87bc8ad7 0x3c6c414456b8ad6))) (q (q (w 0x273c77f88208c1b 0x3c0c41246f59182 0x1bd42b588cb0fa6 0x29ac1c981fb0c1a) (w 0x3945a487170432 0x273c620456b8866 0x15aa37ac8c9118a 0x3b7c19d845d08c6)) (q (w 0x15ae21980e5126e 0x58c54f82171bd5 0x2f4438b82770116 0x2d244cc856b016e) (w 0x30322b5c43301ca 0x11747918aaf083e 0x3942b584791c06 0x7ec790803b1b32))))))) (q (q (q (q (q (q (w 0x181a2b5ca170866 0x101c0e7841f0c46 0x148c22e82170396 0x2a2c52684d1099e) (w 0x24dc02f805d1996 0x36642b580110102 0x285c5a4843301ca 0x2ef2219c1fb0076)) (q (w 0x2f0c51d45238c4a 0x1a7c380851509fe 0x17da2b5c6a311ea 0xd24269874b8c2e) (w 0x11e422f832d068a 0x2b44291856b1586 0x33ac60647519dfa 0x148a3f4c4791a6a))) (q (q (w 0x1d443f48ac30ad6 0x2ce413b82790296 0x32b46b983f30176 0x2b4477e8f1101ca) (w 0x285c0fd8433157e 0x11dc3ae41fb9692 0x13bc610443388e6 0x13bc3b8456b8eda)) (q (w 0x11e421947519016 0xe343a84433879e 0x1db677483171522 0x2c342b5834f1841) (w 0x126c5338a9b0ee3 0x13bc04e83ab05ca 0x2d2472386031016 0x1fa664a81fb079e)))) (q (q (q (w 0x267c777843f08b9 0x2d2467e8605126e 0x163221fc7e901ca 0x3c5a405c4ef09e2) (w 0x10ce1e7880b0866 0x204097893f0c0d 0x1bdc54583af0e2e 0x11e45498a91070a)) (q (w 0xf3c405843f1692 0x36640728a7b0866 0x10fe0fd87e90862 0xebc38b833b1cd5) (w 0x299c22e8c291516 0x366453d880b087e 0xf3c3f4843101ca 0x397421fc1fb1692))) (q (q (w 0x241e16189808fd3 0x1e943e285b716b1 0x131c44088851106 0x27d6231893f8042) (w 0xdfc6c0820d1d9d 0x14dc2fa8ad50b22 0x2d246108365070a 0x2b4430289f515a6)) (q (w 0x285e0fd843f0fd2 0x3b642fa81eb0b25 0x484252808d1672 0x2d2456a80db0212) (w 0x131c4248305142e 0x11fc569847d0042 0x1fa4568860513ea 0x121250bc1fb087e))))) (q (q (q (q (w 0xc1450b80110216 0x2b4c01084c71092 0x18144fa847d08fe 0x133421f87e915a2) (w 0x842368f2e890b 0x2e24020493f927e 0x2b524fac53506a2 0x24fa50bc0150032)) (q (w 0xc7c18289f50c0a 0x134c25d84b9096e 0xcc456881fb090a 0x2d2421f8a1715a6) (w 0x8449f8f2c890b 0x21ec7368880927f 0xdac0848a7493eb 0x288e56884b715aa))) (q (q (w 0x33dc0d18e010d3d 0x324c13585fc94eb 0x29d456e8ed503ea 0xd4c02d80610242) (w 0x2b6426b888515b6 0x84263888110f6 0x1fa449f8a230216 0x2b4c56384d10c0a)) (q (w 0x7ec24283d1142e 0x29d621f8ad11692 0x8f41148ccd15b9 0x13f44fa8ccf0e56) (w 0x6cc380873504d6 0x13c009869f0242 0x162c13c829115f2 0x17dc2fd8af10a26)))) (q (q (q (w 0x12941eb841f1632 0x44022810b14ea 0x1f1456c84d71446 0x211c43d8881110a) (w 0xb1c49f84c710ee 0x134430287e90042 0x12141e88ac7096e 0x2d245688ad3142e)) (q (w 0x32ba027c43f03f6 0x34fc583448581be 0x1fc67847e9892e 0x12141fd89371a76) (w 0x394656843119fa 0x27d621f804f1692 0x288e45384c51109 0x21d43e284af18ad))) (q (q (w 0x37440cf8c6694eb 0x16fc53a84c5113e 0x17ac2f6851d0a36 0x1a84351899111ea) (w 0x4c0fb823705aa 0x266c76a8ecd01f2 0xffc2d88ac50e2e 0x39465686250c0e)) (q (w 0xdc42318efd1692 0x153c5618acf051a 0x288c5498a910ad2 0x2cb455f84730eba) (w 0x134c23b84311b32 0x10fc4fa804f03f6 0x25ac30d8ce88a37 0x117c66f832c8a3b)))))) (q (q (q (q (q (w 0x11dc6438a9294f7 0x146c28e8a7b08f2 0x3946cc89f5157e 0x10c421f81fb1692) (w 0x39478f451b809e 0x13c28d83d3065a 0x13e5a481fb087e 0x12920fdc41b0901)) (q (w 0x30ba21fc3671502 0x10fc79a80db0212 0x146e171831903f6 0x146c4face911871) (w 0x2d2e1728f0095ab 0x18f40c28067012d 0x10542de86b70a4e 0x2c5c307857f0786))) (q (q (w 0x274c06b85510c86 0x1f6c3de88131056 0x1e744138779103a 0x19340f1844b1046) (w 0x23ec4c3899113be 0x1a7c35086a50366 0xa440a582d5002e 0x3b641b8809f04f2)) (q (w 0x2a6c1eb84051672 0xc1c1718cf9094a 0x29ac039811f023a 0x2d2c54583af0756) (w 0x118c30184f50c4a 0x2cfc23e85df0042 0x13845a484d315aa 0x207a04bc04f0c0a)))) (q (q (q (w 0x238413589cb1dfe 0x2774457894d0a16 0x2b5404b84ef1166 0x2d2430284d309c2) (w 0x28a204bc04f0c06 0xa344b945bd9396 0x233c3d8878d0ef3 0x3cd405e82190b7a)) (q (w 0x128c039811f0296 0xbdc2138c09087e 0x7ec55d83b10a22 0x2d24312851b0902) (w 0x18142708d9d14ce 0x25c027860317be 0x164c0e7821083f7 0x2c3c0fd8b5f0a56))) (q (q (w 0x25c3028d9d09c2 0xaec4ba4097809e 0x22fc45787cd11c2 0xc6418289311166) (w 0xebc1d5807305c6 0x180c312849b1516 0x12dc25c84a7009e 0x31741718aba83f7)) (q (w 0x25c0fd880b0936 0x25e64a804f0c06 0x2b740d182b10ce5 0x131c0a5816b0f8a) (w 0x13840108ad9120a 0x189456d820b0c0a 0x2b7c5a48ad1009e 0x181449f41fb812e))))) (q (q (q (q (w 0x2fdc5dd893e8633 0x13846ce84d3120a 0x7ec301860518ba 0x25c5688ad3142e) (w 0x331a04bc04f1692 0xc8461b8c8d0262 0x4c47458b8083f7 0x2a7c59c442789c2)) (q (w 0x4ac06d84610422 0x331c587816b1d0a 0x2a4c1b08427122a 0x16c0fd847908ee) (w 0x25a419083b105ca 0x13c27a8b4919b6 0x138448a4427812e 0x11621fdc3fb08a2))) (q (q (w 0x36b221fc31d092e 0x16c0468ddb1226 0x13844fa8451094a 0x33f449b84d30c0a) (w 0x2d240278427012e 0x146c2668aa68a37 0x2fe228dc09701ca 0xc1418e853111be)) (q (w 0x2c8425d84b9096e 0x146c23c8e03165a 0x4d228dc097009e 0x211c43e86b3033a) (w 0x13141df87848b7b 0x28342dd85bc8fb7 0x39fc5ce8125098a 0x2a142f581e303be)))) (q (q (q (w 0x18942f6851f0a42 0x131440d45bd9e22 0x52c2de881b902e 0x144c4a6850b14d6) (w 0x1a8c47d88f50bda 0x138402786250d3e 0x207e7898780903b 0x227a4bacd2b14e9)) (q (w 0x25d426283bf18ca 0x20743008a2312eb 0x207c47c86a11322 0x2a4c5678371051a) (w 0x3c4431284d308c6 0x2b0c2188d99157e 0x109c28d8097165a 0x25ee4bd8276903b))) (q (q (w 0x25d6788862512e9 0x24dc00880bb12f5 0x11742af841d080e 0x3940278b49099a) (w 0x207404b84270a36 0x1d8c35485228abf 0x16c4139897504f2 0x117c18e896b1446)) (q (w 0x3c44266881f08ba 0x10c46cc80e5157e 0x146c2af881d012e 0x1f2228dc04f084e) (w 0x25322afc7c5098a 0x3bfc0e0816b1d0e 0x144c44f859303ee 0x23d453a85ed098a))))))))) (q (q (q (q (q (q (q (q (w 0x1a8435189a11322 0x157c1618af91302 0x2dd42a785651446 0x18945618acf051a) (w 0x118c59680e5084e 0x36642698a9308ee 0x13c40580970862 0x272c357481d8a36)) (q (w 0x1abe31287951056 0x25cc3548af90ee9 0x18942f68f0d0ea6 0x8641618a2892f7) (w 0x9cc3cb87b10f3a 0x3944bd8279051a 0x7f4306497b8d5e 0x144c4bd87931052))) (q (q (w 0x2fac228814b0a12 0x3940088d3d00fe 0x134c5498463165a 0x180c40584311b32) (w 0x146c027860509c2 0x207467e893700e6 0x25e24bdc0971692 0x5ac6ed8277048e)) (q (w 0x24dc587897b011a 0x20743028cfd09c2 0x3942138b4909a6 0x207628d804f012e) (w 0x2b0c4d0828d13d9 0x157c18f8bfb0586 0x109c51184a7099a 0x2074072851d18ba)))) (q (q (q (w 0x10c46cc851b1016 0x9da213c04f012e 0x117422f85b10a0e 0x109c58384cd12f3) (w 0x3946cc881d0a3a 0x13c40580970862 0x12ec62e40978a36 0x63474185fa884f)) (q (w 0x2494321451b96ba 0x2a4c599451d8346 0x3bcc68d481d92ee 0x25ee3548bfe924b) (w 0x1ec43c687791045 0x18344bd87330c86 0x2efc4928cf914d6 0x52c0b385070d5e))) (q (q (w 0xfbc76e860317d6 0x264c22f845d1a76 0x24dc03984d1099e 0x25c1da8b4919fa) (w 0x13c2188d9901ca 0x1836268809682cf 0x25cc03e8f0310f9 0x2d1c0fe8f1b051a)) (q (w 0x101c5d8841f1812 0x52c0b58b990022 0x2b3c2af86251db2 0x13c306845d103e) (w 0x12520b3c0e502ce 0x59c1e38cdb0642 0x13d421880e51b32 0x22120b3c097009e))))) (q (q (q (q (w 0x131c56f87c515ca 0x2b6c01085130a56 0x24fc270834b1682 0x25c1da804f0c06) (w 0x59c5688b49142e 0x235436d87b2880f 0x233c36d87b0892b 0x1b6e59e8a4e8d5f)) (q (w 0x147474689cb0ce5 0x12543578d7f0296 0xf1c498804f076a 0xf3c53583cb0c4a) (w 0x3b0c7784495812e 0x319c22580fb08d6 0x39344c3899100f2 0x1f4c46587b319f2))) (q (q (w 0x218c45888d70f1e 0x2ebc34f86a11002 0x17ec289827905aa 0x24c453584950bee) (w 0xf3c0b383b50c4a 0x1b6c04b83c70796 0xf5c027840709c2 0x5ac5588dac892b)) (q (w 0x12941838a55092a 0x42c1b380cf0766 0x25c1e780811b4e 0x59c30680210c06) (w 0x13c20384e10db6 0xf3c1da8b491e4a 0x12562038603012e 0xfdc277801912ed)))) (q (q (q (w 0xe941d384a50a12 0x125406d81090242 0x13c203809709c2 0x59c64a8097099e) (w 0x25d21d2c60502cf 0x2b1c161827913d6 0xfc42af881f04e6 0x288c072845d0b62)) (q (w 0x189455f8ad10c1a 0xe9401d8d99012e 0x3c621d3c1670c02 0xe9c01080e519b6) (w 0x36640b3809709ea 0x13e02783a50076 0x32c204bc9e50f7d 0x30b2058c0110162))) (q (q (w 0x189453041678c4a 0xb941b08a92874b 0xfde1058bae874f 0x1ffc1c28c3b0b21) (w 0x6344b48cc71d36 0x294c2a3440789c2 0x12560a584d504c6 0x190c39986a911f1)) (q (w 0xd8c0fd451d8416 0x3682306c9690ffe 0x189413085e90432 0x1abe2988f268ce7) (w 0x11dc45d886d0609 0x126c60d477988f2 0xe0c3ff45398a72 0x1db63b6892592d2)))))) (q (q (q (q (q (w 0x27f24b9c31712d5 0x36f455749758c4a 0x264e623879a92f7 0x42c4d186b912ce) (w 0x268e24184a50212 0x14bc1088c990271 0xd946108591011a 0x5c422889a3070a)) (q (w 0x180c2708463009e 0xa345ba49d39526 0x279602788430f3e 0x233c7858e8f1409) (w 0x38c320846093d7 0x13844e9832719e6 0x20f450d877a8c83 0x1cc027884512aa))) (q (q (w 0x274e37a88c692ab 0xe5e7198157072d 0xe5c4fecf0d1051 0x25541cbca2b13a6) (w 0xff422984a10242 0x2b32502c4631346 0x20ec41e881109ae 0x13c42288410f7e)) (q (w 0x204250bc0f9072e 0x211441e877b1436 0x1cc1cb8a1b809e 0x28140718a170242) (w 0x19042b58a910a9e 0xe5e301857308c6 0x128465b8a8718e9 0x19060908c990216)))) (q (q (q (w 0x118c07184531345 0x1b544c986b8940b 0x1fc4d183fd12a6 0x118c5028641010a) (w 0x31c35b464183ae 0xe6c01e83bd01ee 0x67c03983070c72 0x48423086350c7a)) (q (w 0x35406880ff0546 0x28f411b8227019e 0x269432882bb1a1a 0x1edc46787931212) (w 0x22e446e87d71b26 0x220c46c880910d6 0xb545ba869f0d46 0x14bc0fb820d1456))) (q (q (w 0x127c251859113ca 0xd4c2b583851842 0x118c31283970c82 0x31e549860306e2) (w 0x1dec408807d1435 0x2d621cbc04f1062 0x210c3df879f1b72 0x1dd24a9c04f108a)) (q (w 0x27cc6488795120e 0x27cc3c949938dea 0x27f44c9c993118e 0x27ce08d84a493cb) (w 0x27f617382e5133a 0x31e4fe880b018d 0xd9404684a30241 0x24541fd83271346))))) (q (q (q (q (w 0x27f454984e108c6 0x259c4f086b487f7 0x1af436a86d90d72 0x3c321b2c35306ca) (w 0x27aa502ce2302ae 0x274c50288291be6 0xfec02783971456 0xefc63243fb88c6)) (q (w 0x20c441e877b13a7 0x26024f5c83f108a 0xe6a502cdb5131a 0x17ac5d08c91077e) (w 0x1a7c35189a511ea 0x285e3128a050a46 0x233c3c989d311a9 0x28ac50b888311ba))) (q (q (w 0x484183807313d6 0xd4c24f84a308c2 0x118c02783fb0c82 0xd921fdc60313fa) (w 0x115430184a513ea 0x37407184530236 0x2a4c270846307f6 0x1f4100436593fa)) (q (w 0x233c3c9882911aa 0x148a100c88311ba 0xfee5028a3b11ee 0x1f4229c2b10085) (w 0x1efc41e877b1022 0x28f43e946419062 0x28f43e7481191a6 0x180c6d44a17918a)))) (q (q (q (w 0x23e435188f50bd6 0x22cc45d878918d6 0xd940a38141028a 0x118c0278625018e) (w 0x268448340c78c0a 0x6456243659446 0x2dd2514c00f002a 0x28f46d94a4f8aca)) (q (w 0x1b2529c04f1596 0x17c1b7405180a2 0x188c52580510722 0x47452985810a9e) (w 0x82c2af862501f2 0x207c47c86a513be 0x160466c8db280bf 0x33412a86230a9e))) (q (q (w 0x17c4cd8ac5017a 0x97c2de82191036 0x115422883270296 0x13841b889150a16) (w 0x1a7c4bf88fb0416 0x28ec77e86a513be 0x17ac2da85ed0a26 0x3c4447c86a311ea)) (q (w 0x2a4c2af8365149e 0x207c2398abf1452 0x28ac561862508c6 0x17e02780c71596) (w 0x23ec12ace771265 0x157c2578af90d3e 0x3dc01e84c286df 0x95c50380bf01aa))))))) (q (q (q (q (q (q (w 0xa9c10c81a7033e 0xfc35644c395de 0x43c50380f701aa 0xb1c26180fb01fe) (w 0xdbc0e0820f1cce 0x12bc42787f3113e 0x153c2b481f70c26 0x13c5658b750b26)) (q (w 0x16d42758371103e 0x242416189810b7e 0x194435089910d3e 0x1a8c47a85ed0a26) (w 0x18942af8a2315f2 0x1f6c491403f8c02 0x3de31285810c26 0x170407b85510ab9))) (q (q (w 0x207c10582c30b7e 0x60008a6c81ef 0x3dc087c6011445 0x17b42f585210a3e) (w 0x1a944c888f513be 0x3c4447c86a10d46 0x28a4549805f007e 0x157c567881f1456)) (q (w 0x31c5658abf1586 0x118c0278625052e 0xefc105893c807f 0xb445d08c910d4a) (w 0x1bd202fc6251302 0x2eac3cb40c787f6 0x1f3207bc7d9072a 0xdbe45f8da9120e)))) (q (q (q (w 0x15441fdc4c5113d 0x211a261cf111a56 0x21f22aec6251442 0x133401f43fb87f6) (w 0x16f60278782807f 0xb0c4c08c5b00bd 0x16042dd8d5e8fb7 0x148428f85eb141a)) (q (w 0x1a945d788f513be 0x82c47c83bf0d46 0x21bc45e8795110a 0x1f6c46d88d1101a) (w 0x2332483c625140a 0x1b442a884d91782 0x14544cb83a50cda 0x15f226cc4e70bc2))) (q (q (w 0x17a462d85b71b66 0x217c26c466d8c4a 0x23e41df80ac89b3 0x1f143ba87d10416) (w 0x134a056c7d30fb2 0x36a44f646d1807e 0x1f3430289238586 0x12e425b8305117e)) (q (w 0x2c842de86d1094e 0x324249ec603007e 0xe942f08ba11c86 0x150c248405f80be) (w 0x4445248a2f07d6 0x27b4275887510fa 0x184c32b869f0dce 0x189457c86a11322))))) (q (q (q (q (w 0x18d2088c55f0586 0x399c6a880fb01fe 0x5340a881c1041a 0x156409a803d030e) (w 0x44426287f3113e 0x13c56589970d66 0x27b427586a30aba 0x1a844c886130986)) (q (w 0x157c161862515f2 0x144c297847103ee 0x2dd45488591058e 0xc7c14b84310b1a) (w 0x16fc2db89a1103e 0x130c2a789ed0b82 0x264430983fb0aae 0x2b2c1408af90d42))) (q (q (w 0x129c3128ac3009e 0x288c2af82c30da2 0x2afc01f8a291e2e 0x82c04a403f927a) (w 0xfc3028ad0812b 0x446263888481f7 0xfc5688603127d 0x1cc702403f81f6)) (q (w 0x20fa07dc04f075e 0x5463df877b0af2 0xb5434f88fb01f5 0x25a454581c114d6) (w 0x189418083830eda 0x61e0278783007e 0x260c41a81511079 0x327c10c8cbf14d6)))) (q (q (q (w 0x2a8422e85b3019e 0xc0c20e84290eda 0x61c3ff84c10dee 0x133418f87831642) (w 0x31ca0a8c03f009e 0x664746882b0116 0x18344e58103054e 0x229c438804f122e)) (q (w 0x23e434f89090fb2 0x211414084cd0f2a 0x22fc3b688d7009e 0x2be20a8c03f02a2) (w 0x1aa40c3c04f0f06 0xfae1618a730ec6 0x233c3b688d50fae 0xfc0a888bb11ba))) (q (q (w 0x3ea0a8c601094e 0x1a8c47d88f51606 0x1dd207dc6250d3e 0x286c07d81870992) (w 0x2a2c1d781c100e6 0x118c5ba838512d2 0x134c549804f0f06 0x3ee01f898902a2)) (q (w 0x27d408f85ad1615 0x70a248c3211d36 0x15641018069033e 0x232c3c788c30ec2) (w 0x1a6161880110c6 0x28ec44e8ae91181 0x264447a85ed00d2 0x1a8435185bf0b82)))))) (q (q (q (q (q (w 0x189416181871302 0x1f3c105874c80d3 0x1a43e987750fa2 0x1e0c23984630922) (w 0x26245498371009e 0x544269803f01f6 0x20ac18384dc80d3 0x25a45458abb1192)) (q (w 0x2a4c2318b75070a 0x2114437880d1312 0x1e5426987b9009e 0x17b42488d8281f7) (w 0x235c47c86a311ea 0x1894034879501f6 0x1e0c2398463007e 0x1a6027815109a6))) (q (q (w 0x1f343c4857919cd 0x3ee44d88af117e 0xc8463e8c891051 0x2644309854f1522) (w 0x1a7c35088d51212 0x12bc16181870af2 0x237446787d70f26 0x189407d8069114a)) (q (w 0x18040278783007e 0x23342bc88a280d3 0xe542db8c911b6a 0x154428a897482a3) (w 0xb0c4c687d10f9e 0x13f20a8c15113da 0x1a7c1e0870102b6 0x232447c8d8309ae)))) (q (q (q (w 0x2114468879511ae 0x6340a888db117a 0xe4c253876d063e 0x13c3c184e10862) (w 0x1cc4c989528387 0x15ac54583af1e1a 0x13c3c18069007e 0x27843c8439588c6)) (q (w 0x23e41a9878d0f2a 0x1d4c78686a91516 0xe545028a3b16e6 0x118c23984070dea) (w 0x13c3c181c309a6 0x2a420e1c069007e 0x134c2a78473080e 0x23544c8876d0c26))) (q (q (w 0xb0c0c385790d42 0x1f5c6db87931456 0x2294034803f0c4a 0x233c46e804f1086) (w 0x28ac07d41c38386 0x3ee0e1804f1072 0x1f4c45081031021 0x4d20e1c04f107e)) (q (w 0x28342dd86b301de 0x2314410851f0a42 0x1f3c42d87f90f16 0x17ac51d8a850bda) (w 0xb5435086a311ea 0x267a077c62514d6 0x31f419184551942 0x208a1cac04f0116))))) (q (q (q (q (w 0x3bc3d888c11bfa 0x87428c8a0a81df 0x77c12f84fd01a2 0x37cc00084d71982) (w 0x1edc3eb8793118e 0x21ac45c88cf11b2 0x1c0432888431012 0x3bc41488fb12fe)) (q (w 0x29ac16a869f0d46 0x10cc3c181c3072a 0x11cc549840706e2 0x13c3128f1708c6) (w 0x3ec034803f11fa 0x56c06a8cc08003 0x1eb43c4820b0782 0x13c41c84e30c4a))) (q (q (w 0x22cc0e1c4d701df 0x22dc3ff84331156 0x418088bb115e 0x10c41c9806901f6) (w 0x308a000c03f11fa 0x12bc0a8406981ba 0x3ee3e988d71142 0xf0631282c31955)) (q (w 0x32443ca8d570ee9 0x10ce06e8a78880f 0x20e445f8a2b1245 0x129c55286050f9a) (w 0x23f40278eb509a6 0x268a248c001007e 0x118c1d58b2508a2 0xe9c54186030c0a)))) (q (q (q (w 0x1244000803f11fa 0x8442c988b2874f 0x22bc1ca84d701de 0x5140a084310726) (w 0x13b4277876f1156 0xe9c45d8605116e 0x6000803f0922 0x23f401f40ef992a)) (q (w 0x11b4302836e872b 0xe54552888b1176 0x1e0c18f80ef1d6a 0xe56000804f09a6) (w 0x1e521d3c60501dd 0x24c43548299030e 0x161c2f684990ea6 0x18945ba8c210a26))) (q (q (w 0x424082ff08c6 0x13c3c18395007e 0x98c6dc884488a3 0x17b4289850b0296) (w 0x33c4bf88f50bd6 0x148c090869f0d46 0x114448a8a050752 0x1e0c31284a301ee)) (q (w 0x278c4d184e1009e 0xe9c00084810836 0x3bc01f88fd154a 0x31a07bc39508c6) (w 0x423180f70ee2 0xe9c0278783072a 0x364686403f807e 0x23643db87d7018f)))))))) (q (q (q (q (q (q (w 0xe9c01f88951086 0x3bc3018001009e 0xfc1818480807f 0x35fa000c001072a) (w 0x36ca01fc12b026e 0x1a7c76d87011636 0x3c4447c820b0a2a 0xfec77e8307176e)) (q (w 0x180430d8bdb1766 0x207c568847705f6 0x220426288a281df 0x2b3c0778cde81ef) (w 0x11dc56185bd09a6 0xa9a077c00115a2 0xac40d1888d1492 0x46f080ee826f))) (q (q (w 0x10fa077c03b0042 0x82c50e439588ee 0x232446089cf077e 0xe9e43d878b1186) (w 0x235c4c68db50c21 0x3b4c7218884887f 0x26444ef843f0a2a 0x189416a86a10d4a)) (q (w 0x124668688d288a3 0x233c1df82c31439 0x82c228888311ba 0x11460278783015a) (w 0x114424cc4070f25 0x37408f83a70922 0x2a2459180ad019e 0x181424b87e913d6)))) (q (q (q (w 0x3ad417e82f905e6 0xc7c253804f0f06 0x3bc23b84d3072a 0x82c76d43958002) (w 0x4460888896874f 0xc661ca831901dd 0xe563e384c70f89 0xc6607786030631)) (q (w 0x114656f8d770d41 0x131644984c71101 0x13c3df8db91aad 0x46f0831889bb) (w 0x1f1c04a87ce8a87 0xb0c3ba82c3131a 0x235c1058f04812b 0x1814077455d9192))) (q (q (w 0xc645aa80008b7b 0xd2462545c181de 0xc6400082fd160e 0xb022f5c0ef0976) (w 0x366c6da88f51b1e 0xb444f686a30b6e 0x13c3c18625012a 0x2542ae8896812b)) (q (w 0x2560278783080e 0x1f5c46783eb11a9 0x17042f5809511ba 0x3bc25384bb063e) (w 0x1e7204ac5bd0a86 0xd3c28442c19dce 0x254a1f5c34709c2 0x1cc1f5860313ca))))) (q (q (q (q (w 0x118c1a38c7d1236 0xbcc2de809509a6 0x3bc00082fd05f6 0x602787830632) (w 0x260a04ac2c30749 0x2d1c26140ef81b2 0x282218ccad108f2 0x3304112815302b6)) (q (w 0x32dc06780451306 0x239411b84eb14f6 0x144c34f870111c6 0x1b3c77e81f70bee) (w 0x2afc557859113d2 0x2644309854f19be 0x50c31282d10d42 0x17ec57882951452))) (q (q (w 0x2cb425389ed0b6a 0xb0c5658acf04fe 0x2b4423c8a230abe 0x31d2112c04f0002) (w 0x156411280091a5a 0x16444f486cf07f6 0x50c2a780691452 0x2abc2fd8af1052a)) (q (w 0xc6466f8abf08f2 0xb4435089910c26 0x129c4f685b50c4a 0x13c5658acf04fe) (w 0x2b44596855f0586 0x20c2112c0011446 0xc660278833098e 0xd1e3d284c70f4d)))) (q (q (q (w 0x16ca112c6050449 0x172c1f885fb128e 0x6c64b86b4874b 0x704039808112aa) (w 0x13046058a8b075e 0xc7c66f804f074a 0x23f430686f700d2 0x13340008225122e)) (q (w 0xc8e1918bcc844b 0xec02782250c31 0x8945968618844b 0x896000804f0076) (w 0x51c0a0829513b9 0x25e04b883c87d7 0x89630086050449 0x13ec20e83071765))) (q (q (w 0x2fec77e8b5309ae 0x3dc51483fb0986 0x2b445fc85131446 0x1a844c88613157e) (w 0x1c0425382c30c4a 0x157c5118af90d3e 0x337c0278acb04fe 0x1d2a203c31f099a)) (q (w 0x25ac261cbb30692 0x28a45688407097a 0x1e32203c4cd157e 0x1abc55244c79c86) (w 0x12ec1f58bf91642 0x150e02784cd080e 0x9fc5fe845105a1 0xc6456c8aa50586)))))) (w 0x150c56b83950222 0xc7c26684a70c4a 0x13c1f584070976 0x80f))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16644702303),(3,14499438098204019736582),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,80273610948624),(16,1753174),(29,14630510679),(31,614090803558139176332473483398),(33,3947873474142919671822),(39,1499231),(40,11543994509),(42,1035947225669755014),(43,8486466158036507517062),(47,500937519698341836231370195319592206172216),(52,133605160050835),(71,16616688715103144019930474951534026758),(74,4612208495364166582301),(75,11585375002144880844826),(78,1049465171377447046),(84,6368958896100940936211556945182760),(86,9298239990316256395292),(88,66499000698578074529357971),(98,1032477053826637493076628840473),(99,4243179026750244102169),(119,3505273217412321640473),(123,1089990970416447583),(125,5111766455643270731890662113534008),(130,14942272563556993163270),(131,1630414672719790127),(135,1094494570043899999),(136,1135024767666978911),(140,13651113095330943262770),(147,203417369329699),(149,873790146729820294),(150,873792345753075846),(151,873796743799586950),(152,124804368777350),(153,1040445325658415274),(154,14905419600110310195234),(155,777492238729022887874336628753),(156,873793445264703622),(157,873797843311214726),(164,107214464712872),(168,41875590804629673835666323380382695480),(174,10846928735012546469894),(175,10847144907794660253702),(176,411078048925814595148352666896638757109794),(179,4243179011906904449046),(184,8523413684433464967302),(185,73148498417721920294600872),(186,1035927981128999046),(195,1441288228589789213),(198,74962330121229603585056975),(212,2150183021712667094620374800023562),(214,11678351531),(215,11544125578),(216,11678343306),(224,133604085973038),(225,4644971415486526349133484617547854),(232,1121528813870096557),(233,8744666513181148037259),(238,51680335159311),(253,69823436044572409723961478),(256,9298276037812423082104),(265,16107577518),(266,101717040857265),(274,16309157983),(277,13355929156955451023407),(281,100067639189650),(282,9335142502163994271890),(284,8523269561548874842287),(290,126034796609696959604080660),(293,1121529914053157077),(298,91281943089120993205420079),(327,1121528814205796553),(331,16644513974),(332,1441222253261217809),(347,1414199006162493482),(351,1089972277175771305),(352,166037932933134),(355,2064573),(356,4665501444231601647912746288169094),(376,14794739153262386675778),(394,12027664488512367419398),(396,117661569376310),(397,132505044328583),(399,14831837208),(401,118761685901447),(404,1035945575865450695),(405,963883583378350214),(406,1035941177416278150),(407,69521130771167260737863874),(408,1035945575865442438),(413,1035943925054292115),(416,12322888959833724805134),(417,11677712430),(419,117661569376280),(421,1135044011537080521),(426,2028466290842674116885172300431366),(428,127007620407462),(431,12175256455500821782538),(434,5111766448993292843431204477141021),(436,119860593524939),(437,113263389532298),(438,119860459298954),(439,76171477310779209970024504),(447,101167352160403),(458,117661569376284),(459,1135020367472746550),(466,616567590146562182670152286354),(467,36574175471426184683921425),(470,111225898279992691517685777),(480,7707939644315490022876188204851229),(482,100953791849970842697588750),(486,1121528814205788361),(492,2028466291749516060052333485178886),(500,12470404365078758055954),(501,16711983286),(502,138554572284028),(507,4722875446807511891985),(509,119860592722015),(512,1089990970954121427),(513,65894427117316265315844242),(514,1089988771796639890),(515,1121529362954960991),(516,1089990970954113170),(521,576512433108410385),(523,11142189231282564972561),(524,4722848419710847303727),(528,7859263338288086687922),(530,5030639288877022623496438497558675),(531,8892371100401084883138),(537,1026938926433665171),(540,932345739924816007),(541,68725785378858),(543,940910601112829796524198068316),(544,1089970077414260850),(546,8412526042313250930856),(553,3947819430396427452430),(557,1139547609419407541),(562,122408203798455938494070850),(564,1508769654561849426),(573,9187568539678377894089),(578,69521315270132644193656966),(584,599235518695799475515714379798),(586,562075254473510201339326947350),(588,9298276038904283332624),(590,98967590600810),(609,5132066197011603266104679483474121),(610,1089988771393192031),(611,1657386792393703503),(612,1441218404903411729),(620,18581704685975291896815330179570900602095383067525610482401336),(621,194621209362531),(622,74962329603240870652870710),(623,8486488679886492393677),(624,1982691),(646,1121529912375042229),(653,40546362808845060489775204407403012247),(654,37783101309055212368363537),(657,175929444524088),(658,13282160193960348811304),(659,297137347494716228791800496162),(660,891425031574052344718489354278),(668,616566683710514942423925907657),(669,1080992019110232232),(670,1117020816129196200),(671,1117024664621220008),(687,119860592631836),(688,277331515939561726010775109666),(689,13429788193594314162220),(693,76171477306276165937881288),(694,138554573168812),(695,131957301805227),(696,138554371711148),(698,103367400792108542938767439),(700,37783101309053011734274065),(718,7708172398800220013494627191185437),(738,13724918087124272185396),(739,13724936103172250435636),(743,37783396497502685851615326),(748,1117027414004367540),(749,1135041812513849524),(750,1135043461982617780),(774,571994192576976512418930245766),(780,14362787926),(782,75264229273503114548084790),(787,28455207006),(794,14351864145614343323654),(795,8486466158039661658246),(796,14315123789751604543522),(797,14942159955973048975366),(798,15089733908562725388294),(799,15089887040847405711394),(800,7600878309161652584474),(801,13577366650333239574576),(802,91282459710610469839831087),(803,1544765462205054998),(804,3547451),(805,1135039612819210412),(806,3481873),(807,3547409),(808,3449113),(809,3547417),(811,3416349),(812,3547421),(813,14499591230488700059682),(814,76171514199765414411894955),(815,14794739135668052885538),(816,14499591248083033849922),(817,28992077918),(818,9187573042176412975271),(819,3186983),(821,1540282755446235158),(822,62481180327850433147260166987009744952),(823,127008090284167),(824,3187015),(825,511836192363113260597173447264862910996502),(827,3449191),(828,38689426680315922522431502),(829,232756908816962640674497576974),(830,3547439),(831,2434178864865653283477311055216692),(832,1630362445917470767),(833,1441222257623244817),(834,38689869442725882091987023),(835,9150012935513577930774),(836,19940752691209069401735408180477222959),(837,1364621477110136854),(840,3547447),(841,1441222257623359536),(842,576512433376870426),(845,12803125869022425227324),(846,80273610948675),(851,15791237168299147493402),(852,3547457),(853,14647165200672710262850),(854,2028448957264014187361744988487686),(856,108202661326189092844003375),(857,14942313105852063088706),(858,1035908187906162790),(859,15052993570294320398402),(860,1089951383434608754),(861,487301631484064890391735115939970007236679),(862,1080944184179867760),(863,80273610948636),(865,3023183),(868,3481935),(869,3514703),(874,1116972981198831736),(876,80273610948714),(877,1089998118584770729),(879,3449175),(881,3514711),(883,3383643),(884,3416411),(887,3514715),(891,1884387),(892,136355079839911),(893,175930249510960),(895,932341341542989959),(896,3383655),(898,2941263),(899,31435871654542306642878486),(903,64685206127272410331078795),(906,3383659),(907,8486326530506415587462),(909,2974043),(915,1544791853705740358),(917,8892204438074592379026),(918,1026919683100868776),(919,1121523314097201318),(920,114363102478407),(922,3383667),(923,35063091988392191936053318),(924,35063092006408789468790858),(931,100949254004974105169363023),(933,1139547610493460696),(935,284757342233196325944452268046),(936,76171477306276165937889480),(938,2842959),(939,1085489020191482032),(941,136128400889713847613745612530154444308486),(942,5132063720829625326867595944067266),(944,2454431560583041301546289728946210),(946,4612194984015461744688),(947,131955691233486),(948,4612231017210527318076),(949,28186771550),(951,1044962122311327951),(955,119861331747017),(956,977399330868134008),(959,4722848418613416312911),(961,16644489273),(973,80273610948632),(989,2941275),(1005,41875590720418013282773172882103533597),(1006,810743601982406702),(1008,819735405792378934),(1011,101716839293074),(1014,927821796849270862),(1015,1026919682631098536),(1016,38690090848697360352673840),(1018,981864992377716826),(1019,175930450837533),(1021,284757342233196325944452268058),(1025,981899081869263046),(1027,4612194984016132948048),(1029,16175112400),(1031,1135006073687965820),(1034,9187505488733436240066),(1036,12618550336945597931607),(1037,981897980142149678),(1038,601708682971461244880112156866),(1039,119860592631824),(1068,14765719633),(1075,12618662935181008764995),(1095,117655865213017),(1135,1094495120471548102),(1136,11677868081),(1137,196819561537603),(1138,196819561537571),(1139,1026942225639678146),(1140,136351656124432),(1141,136347495833649),(1142,623997044324460250020454170818),(1143,1445712661903589414),(1144,136905573990457),(1145,70375052902448),(1146,3449209),(1147,3088705),(1148,1441214009541328913),(1149,3383599),(1150,13960339651),(1151,27717009502),(1152,4685796227187843842207020426387478),(1153,4464634545523806421080),(1154,8523413693231168536710),(1155,5111766455642384851311664938024989),(1156,3383611),(1157,2329664114369027575345126066646164347344324452781081772061),(1158,3481959),(1159,38689869460746878073749542),(1160,166584602001456),(1161,12416573609),(1162,74962256293719262832951494),(1163,972895730972352647),(1164,8523422700980246069390),(1165,68916778559838786648817806),(1166,11807033199945849471023),(1167,38689795660254835544285201),(1168,11142297321521979711530),(1170,8523391177432659263695),(1171,175929444204591),(1172,28723642462),(1173,16107044925),(1174,101167352135703),(1175,113811266068646),(1177,1360145914559586318),(1178,911162559004888571988586995760),(1179,118209782169742),(1180,1396182408629731366),(1181,130873009199294453656182826),(1184,132506722082992),(1185,130305953980587),(1186,574470071142725062103885766746),(1188,2629947),(1189,1121528814205984944),(1190,1044962122311065775),(1191,963850593868234838),(1192,819733752497750062),(1194,9297816617319284858934),(1195,995415378779332754),(1196,3449143),(1197,7158165463545855164550),(1198,4722929496600915443760),(1199,28413151371721600210911258),(1200,3416379),(1201,38690238400127003888533533),(1202,9335169526511208620205),(1203,1134987379708313724),(1204,1040449725382910154),(1205,1139536064882999490),(1206,981863339888590894),(1207,118209245298823),(1208,3481903),(1209,76472970801336635897733314),(1211,1026937277300465858),(1212,73450840764777346622742678),(1213,5111783787408652626005326196048072),(1214,64080595611984007657504902),(1215,3383607),(1216,544999332492312632),(1218,3505133605823738855446),(1219,3383639),(1220,13893132383),(1221,2810191),(1222,138554572144701),(1223,1040432131183337622),(1224,3416445),(1226,113811266068650),(1227,14315123807345938333762),(1228,7932924192900087103622),(1229,96217603424395),(1230,14430003350),(1231,113811198787734),(1232,76171255841751290015031391),(1234,3383631),(1235,27506309415048039130251290),(1236,34760011924706101771681818),(1237,9335174030109896622264),(1238,9298280537558256320614),(1239,136353804197974),(1240,1135022013384884302),(1241,1139543211708653646),(1242,1139547611231748312),(1243,1139543210836205744),(1244,2941271),(1245,1544791853705510950),(1246,1035945575462789254),(1247,532377693099126095157727977610),(1248,1044962120432017583),(1249,1040432130981970062),(1250,133603012305043),(1251,8486484121853924925523),(1252,8929260079443331440723),(1253,2064445),(1254,68725785362461),(1255,15435874365),(1256,16241279037),(1257,563012083009576977),(1258,15503745190),(1259,13208413754460270542886),(1260,972895731307430035),(1261,9150670557827942449320),(1263,3481969),(1267,3449203),(1268,101716705263788),(1269,1135039061318615094),(1270,563013731270230072),(1271,4722929496600915410973),(1272,8486484158686758821927),(1273,990912328639266967),(1274,9150666051479267909830),(1275,4722911475605470642232),(1276,113812742193233),(1277,138554371571884),(1278,120960977658051),(1279,226507985748024),(1280,176475643199514),(1281,13466420430076284846086),(1285,2170465435547780508135207559380998),(1287,3416435),(1288,132505110683697),(1289,1360145914492403726),(1290,136346555850807),(1291,73148498048378364016123930),(1292,4722636725238720970766),(1293,1135002769984765966),(1295,936862532081139847),(1297,1135026966690234463),(1298,9335174030110702149826),(1299,11879669898),(1300,119860593451103),(1301,16643465271),(1302,176475643133978),(1303,563002183982071834),(1304,136351119769643),(1305,8892357580805304344770),(1306,10335928343),(1307,13208620915095327400015),(1308,1414193508939915290),(1310,4243179009707813871642),(1311,1666395090623021111),(1312,1117027414004408500),(1313,9150634525731381903510),(1314,4243179011906837094422),(1315,3481963),(1316,119860592492571),(1318,96218677321870),(1320,3416427),(1323,1135039611141693582),(1324,8892375604000108069040),(1325,1085497268072218825),(1326,1445718706331508762),(1327,562165746292053944971454513336003915743298),(1329,13208918158718316372038),(1330,9298086821201158496334),(1331,132505916866767),(1332,12765570287955625000989),(1333,16107552817),(1335,16106528815),(1336,1396207697464320022),(1337,14020088508102268911676),(1339,76473081513329574081519810),(1342,8412683685344585539734),(1343,1040449725315760270),(1344,114363102093451),(1345,8412710713540291920066),(1349,114363102478511),(1350,1085485721589465289),(1351,131953543487656),(1352,74962293209726508034818248),(1353,1026940026482163906),(1354,1026938926433427591),(1355,175933739761724),(1356,16926990832651539952484374),(1357,1121521666105114818),(1358,100616455241779),(1359,16644513965),(1361,76171514204269013838266580),(1362,1026942225773822146),(1364,136904768684149),(1365,792372905794208221731897073678),(1366,1121528813870317752),(1367,75264635363109006095352008),(1368,9187559531376926834827),(1369,1914089222441615402),(1370,9187573055923462799573),(1371,12322906976431257542726),(1372,113813011087535),(1373,132505044336838),(1374,96217066496016),(1375,125908712800351),(1376,75264524556531677361733805),(1377,1117012568180719711),(1378,8043708237934213775455),(1379,1085492868750647490),(1380,9298280542513307254996),(1381,981897980679020598),(1383,119860592631832),(1384,119861130412127),(1392,15571148995),(1393,9187577545776107536564),(1394,37783101295544413486030865),(1395,100067235536942),(1397,968374534997622918),(1398,977398780709625990),(1400,136905573990569),(1401,4722789871818260496410),(1402,563012082808258608),(1403,136903627784342),(1404,175930249510941),(1405,916185041101089603360561643547),(1406,13356005721448725102666),(1407,1121528813870252208),(1408,132505110650929),(1410,113650834045464184061886489),(1411,9298244508218461757648),(1412,264948790558054204299589271594),(1414,8486479672687237652682),(1416,1035925232752582790),(1417,27918336094),(1418,4722929496601989464156),(1420,9187577559523492823249),(1422,576512432705716250),(1423,4722789852024635015190),(1424,14497276099),(1425,118761685926023),(1426,114363102478471),(1427,73148498570860252624249006),(1428,69521204589670402503540930),(1429,75264635363109006095343816),(1430,136903963369680),(1431,8486331036855090659496),(1432,15906570445),(1433,8966158070098450620623),(1434,1950121864597004314),(1435,13208413754460270772294),(1436,116010826260627),(1437,1121523315976634537),(1439,1121523315976364201),(1440,70126220951341723301773506),(1441,1040455772629557383),(1442,576512433376804890),(1443,1121530463808970968),(1445,9187505489833484738763),(1446,576522881019084847),(1447,70375052869680),(1448,7302553858654636807934968194465862),(1449,75264118741673954950840514),(1451,76171514199764864455123152),(1453,119861331779735),(1454,1040450275608510671),(1455,1121528814205984976),(1456,1139547609419653304),(1457,616566985868164851538708725954),(1458,128457260727661745998151750),(1459,1121528813870399686),(1460,1441214006856900633),(1461,100059182407727),(1462,5132066196709925222530982016852142),(1463,9335174029561080512725),(1464,2312442300053332916468614301057042),(1466,8892393607397393498168),(1467,2312459644209835472649726114201618),(1468,118761685827767),(1469,14631002247),(1470,17780452892580513814275791073520713762),(1471,100615380738099),(1473,2170475350252355925755882562535503),(1474,1414268828640493615),(1475,70375052902456),(1476,1121523865061089449),(1477,70125667467947571359842438),(1478,118210855911559),(1479,69521130771167260804972683),(1480,569518312424587249826945130696),(1481,569518312424587249826945106114),(1482,307042983687456028022492430370),(1483,4612231017210325631005),(1485,1666466560019808338),(1487,13318846477486608433158),(1488,9298248997517256466510),(1489,284758853980834210783664201807),(1490,8389378096),(1491,9039931532844889342146),(1492,1035941177416278155),(1494,927840490828922958),(1495,4722875446807511892016),(1496,131955691249870),(1497,8929206035155875692742),(1498,132505110683753),(1499,132506990485703),(1500,103375480398456633684475911),(1503,1121523865262686420),(1504,916177787583101432530488442964),(1506,1630361895557636173),(1507,1012658830855501803807421095942),(1508,133056478109894),(1509,127008761258150),(1511,226507985715248),(1513,544997683627483183),(1514,921139219441970303187357958226),(1515,76473745672681269380055234),(1516,1089990971021205705),(1517,8929264583050610270409),(1518,175930451402808),(1520,1666466566462398514),(1521,13761721467540317995042),(1522,136904767873081),(1524,8560329705972183711912),(1525,1089971726278901906),(1526,133056410607751),(1527,136905574121529),(1528,623997044361407791257462661287),(1529,9187505488733838868674),(1530,1121523315976560841),(1531,70126220951343373106135234),(1532,76171514204269013838307544),(1533,623997044361412295409798979800),(1534,9298280542513911234761),(1535,21475860528),(1536,1139547610493149365),(1537,4722888963654916227154),(1538,1121528813668868272),(1539,1121523315305275561),(1540,117109666349102),(1541,136903627743435),(1542,5111783787408652626005325860470984),(1543,15089945614031377539106),(1544,16616688715104353167133541411229655046),(1545,8929206035155875651785),(1546,8966158069548157690003),(1547,14020088512500852293692),(1548,1026942225639629000),(1550,972895731106373779),(1551,1094493471136735379),(1552,1135039612819472587),(1554,133606837706953),(1555,62128715694127),(1556,1026942225236975816),(1560,1630361895557480459),(1561,1044962121035997319),(1562,1089990971155439762),(1565,100067437764751),(1566,12618090910408166268950),(1567,12618090910408166268998),(1569,8966090515553747280019),(1570,563016481593032760),(1572,34760011924705551143452694),(1574,13761568335255637671942),(1575,1139543211574493391),(1576,76171514204269013099806889),(1577,1630362445917470765),(1578,9335174027911947329752),(1580,1117024664621359281),(1583,972895730904776839),(1584,4722884448507866308634),(1585,175930450771997),(1586,563012083009585169),(1587,68722698305562),(1588,175930450812953),(1590,1085463729074946190),(1591,932356186829086859),(1592,981904030141407378),(1593,8486322025257252274310),(1594,96218408665226),(1595,96768768704678),(1596,100063880560694),(1597,1044962122311000233),(1598,114363102445743),(1599,8043712772873949134986),(1600,1049465169229701263),(1601,1040428282691272873),(1602,1085497266528559277),(1604,11585690321749768339503),(1605,96218677100583),(1607,1396179110161997846),(1608,1135040155125456912),(1610,14631485535),(1613,3505129099474057240598),(1614,8929206034601757237383),(1617,981898531509231754),(1618,96218408771726),(1619,114852675792886373519163437),(1620,3505129092876987473942),(1622,8486470663288824971398),(1625,1040432681274695830),(1626,4612203984615029022742),(1627,7158124910807975280774),(1628,13893132463),(1629,1085495065357689003),(1630,64987400589598832329089163),(1631,7933036814229268979851),(1632,4722614207239979999254),(1633,981902926401323098),(1634,8486321992267675230262),(1635,1040455773166624934),(1636,69823804979453883109982342),(1637,73148498413213370851410054),(1638,2089335797133173826439968242941962),(1640,13651113095329869389879),(1641,139100435464246),(1642,1878064824006098994),(1643,4722789847626051567654),(1644,1396179110161997862),(1645,125908511481958),(1646,8412692696942356586638),(1647,138553297944777),(1648,1040455770549117063),(1649,19109680895795185690677187267669344262),(1650,1044962121573064870),(1651,15369633904),(1653,128107534688406),(1654,50033081278492),(1655,1121530462130905270),(1657,127008760782983),(1658,1878064273109434418),(1659,175930249437201),(1661,226516307804208),(1662,986406528176316550),(1663,117659959222411),(1664,824243403734728790),(1665,873799495061913738),(1666,96768768532615),(1667,1121528813870399654),(1668,13208332681419566997542),(1669,9187577558973266985127),(1670,4243179009156313194518),(1671,6789226075725338370219),(1672,13577348635934797389872),(1673,121510666264714),(1674,126456924520550),(1675,911198831170329092483483123760),(1676,4722848418062922276878),(1677,8892357585203820658882),(1678,9335174027362191507637),(1679,12765628834750780792858),(1680,1508763056686776390),(1681,4908912642396202648349303235002568),(1682,1117024664621359272),(1683,131957033476281),(1684,1508732266602610702),(1685,1080977168656080974),(1687,1117024664621293736),(1688,9150688575523980214422),(1689,599232500181779688614419398806),(1691,986394982230483078),(1692,1103483076057931942),(1695,70428415467721786926940354),(1696,96768768655499),(1697,1089972277175812262),(1698,9335151511561802580140),(1699,128104850071694),(1700,576949579437753854169768378502),(1701,569518312424582741825109966982),(1702,1135044011469701289),(1705,1117005969499996217),(1706,1089971726882881671),(1707,563013731270197277),(1708,96768768688283),(1709,13208386729564038815782),(1710,153825742750172195952898288667683769876514),(1712,128106460790951),(1714,130303940485286),(1715,76171477306276163790143656),(1716,13208337187767973437478),(1717,8080547694431781896326),(1718,9039994568394855858318),(1719,16175112368),(1720,9298194954321929101383),(1721,599232500292500697545736077446),(1722,101167351849095),(1724,569518312424582728630970433670),(1725,69521130766643865874161798),(1726,7158129430351393734795),(1727,9150666051479267508390),(1728,8412544060559849750675),(1729,9298276032309361516649),(1730,14462490573459618586630),(1731,1121530463808970936),(1732,7158165463547801387146),(1733,7158160955548516860042),(1734,58639691477378641496719494),(1735,9150675058121249792105),(1736,4624869764775942602002249773301894),(1737,1116991675178483832),(1738,932346290217803914),(1739,100615649910926),(1740,13087727702),(1742,8929309626193575076015),(1743,13355924648408021327914),(1745,284758551638698843234070356047),(1746,13651113095330339184727),(1747,120410416005259),(1748,1135043461781430389),(1749,124806650757288),(1750,74962256293718160435437736),(1751,1026919682631073959),(1752,1135041812513841332),(1753,1089984367172657233),(1754,9298249016208954138736),(1756,9150675031733708955702),(1757,108203325485551235583762502),(1759,13872496542763753201720),(1760,3166841946425577600608726120151796729356886022),(1761,1080962878159519856),(1762,896317493198766215),(1763,4103501831972760588003893858323376422833782818),(1764,136903225057464),(1765,1085481873164337325),(1766,13651108582384393183287),(1767,2028374673607142817089751238328326),(1768,539769061058762446553242501160),(1769,75264524642109965081100456),(1770,968375087236792467),(1771,1040432681274720431),(1772,114363102224523),(1773,1040449723772100783),(1774,8486484121854260568154),(1775,16913219699),(1777,76472970801336635964907714),(1778,68727060807727),(1779,626472924403071553963424415938),(1780,100059182391339),(1782,69519950035413761051132071),(1783,1035926881885814886),(1784,2170472873464402218495466168180754),(1786,13651108582381641228307),(1787,1094502817254269129),(1788,1094495120404390089),(1789,233104854622302),(1791,1441222257086529583),(1793,16711983320),(1794,11142869348493644128270),(1795,1441290426337656880),(1796,11807051246225632722992),(1797,16644964481),(1798,66526762164272),(1799,7158165463547868733606),(1800,1950125162796302374),(1801,2434178864865948503441732438204450),(1802,828762948831068275),(1803,1010195646232350740450671951938),(1804,10847144907794660253719),(1805,74962256293718159898493070),(1806,896302744545095595916033155121),(1807,1914089222441812010),(1808,932341891634380939),(1810,824255500577259655),(1811,1950089428668399654),(1812,986402681496125579),(1813,9335174030110903369933),(1814,1026919682966642856),(1815,4612194984015730294826),(1816,108203104088588605979025455),(1818,175933739737144),(1819,7505328435577908255056601729613842),(1820,136347495292971),(1821,113811198754843),(1822,75264598474125008059375810),(1823,69521278340602505079373966),(1824,10067492891),(1825,1657386792259280913),(1826,1396207697397170198),(1827,1035948325181448397),(1828,30225580708309479234822183),(1829,517286689427102108695301729244003095109658),(1830,131948911910955),(1831,8412706208291061620930),(1832,921139219441970303187357696050),(1833,10884029392041627942946),(1834,96768768688143),(1835,8744783633163631526082),(1836,932341339932147846),(1837,4125806661722910743014263376384913609589063714),(1839,1812127759),(1841,14765654105),(1842,132506722099376),(1843,981883686357368922),(1844,1414189110893363247),(1847,1139544861982818365),(1848,626472924366146514227314466984),(1849,13429788193594314154028),(1850,8855473044873370263623),(1852,1010270902270517682980094640178),(1853,38689869460746878073782314),(1854,103916131229862),(1855,91282754799957857779703846),(1856,7114285083),(1858,72846304009446391815987376),(1860,172634801668146),(1862,138546786983979),(1863,1117005965338992655),(1865,74055635715979087561023695),(1866,1040450275608486038),(1867,38690090848697360352739384),(1868,8412692695292820635790),(1869,69823878775441777262977166),(1870,1139540462862303349),(1871,119310837670039),(1872,1040455771018895529),(1873,940906973449409311594649436220),(1874,8523269561548874596490),(1875,8523422700980246069387),(1876,936862535571259531),(1877,41210936217133817416515543696430268472),(1878,113809789468811),(1879,914327493124669579),(1880,1067478468093370536),(1881,8043356928570741375023),(1883,14496276561),(1884,131944684052523),(1885,138546787344411),(1886,6937153602757642903437406078885910),(1887,12323366350190788861966),(1888,100949475365900790123339790),(1890,126458467762203),(1891,1080930438539321431),(1892,1040432681274704047),(1893,1049435481946030249),(1894,76171477306276163790168236),(1896,118209849516210),(1898,1085468127255666827),(1899,1094492919300546707),(1900,1089987120582672534),(1902,968374536943911051),(1904,6937183316948720518830955654995990),(1905,111829881547431942942285874),(1906,96217603334167),(1907,166029410107406),(1908,74962293182698311858643142),(1909,5132063720829625326864846963671234),(1910,873798944769106058),(1914,109412029908202684592807978),(1915,11142950408893721878542),(1916,133056410730662),(1917,563008780515008538),(1918,1035947774887903327),(1925,9298248997516786524207),(1927,616567590663134074275762970824),(1928,1080983771161690207),(1930,13651540937845836177511),(1931,9335079440773289672898),(1932,73450656225275166661820566),(1934,569518614729860658275137683650),(1936,1089990971021189321),(1937,5132066196407472442726687404785858),(1940,131952805003313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c43bd8e43107d 0x894203800088a3 0x150e2958bf6880f 0xc6402780c70c31) (w 0x2cb41ca8347098a 0xe561128001080e 0x2a2c65f8c0b06d9 0x1642203c001009e)) (q (w 0xa542a7814313d2 0x16d44c885fb0c26 0xb0c57c89ed0d42 0x129c000804f0c4a) (w 0x23bc14c455d899a 0x1ef42dec4d702ae 0x1dd43e887d50f9e 0x16f441545c18c4a))) (q (q (w 0x1e5446d88d11192 0x144c31285c10aba 0xfac5fc853717f6 0x13341128001009e) (w 0x21142ae87be8b7b 0xfac5fc85370b7a 0x13341128001009e 0xb0c0fe895c8abb)) (q (w 0x21143df877b0b6a 0x9e4573827f0bf6 0x129c31284070aba 0x89423d8f17063e) (w 0x41f5839511fa 0x25ea18fc4cd009e 0x11ec78b831f0c1a 0xe5411288fd0646)))) (q (q (q (w 0x13c00083eb099a 0xc7e027803b0c32 0x14e2203c8fd11d9 0x2fe447e8aa50a62) (w 0xfac20384cd044a 0x12ec25c84b7009e 0xc7e0008395063e 0x3252203c80b11d9)) (q (w 0x14e6000831f165a 0x14ac28581891a99 0x364160455d9ba6 0x33ec47d89870896) (w 0x12941eb855d14d6 0xc1c039811d1436 0xcbc1d583af0c32 0x2d2c545860311fa))) (q (q (w 0xe54027862507d6 0x134c23f8463165a 0x8942708001063e 0x89626780018a72) (w 0xc7e00083b5074d 0x1564238803d1ba1 0x152407980f10aae 0x95c26a8103017e)) (q (w 0x4c2858a2f0ba2 0x1cac107858b0332 0x86410d81f303ea 0x47c6548c9b0296) (w 0x11741638ac5019e 0x1a41f88b291646 0xf44549804f1596 0x2b1c205881f15a2))))) (q (q (q (q (w 0x157c0008abf1452 0x18d201eca23159e 0x26c05280d500ee 0x5f40c28939130a) (w 0x83c7338237026a 0x163c4cb86b303ee 0x213c3f98875128a 0x156423884af0a26)) (q (w 0x17a42a784e90aae 0x26841e08365182e 0xed4312803d01ee 0x102c40f804f1596) (w 0x455f8a29158e 0x157c51182c3159e 0xf409b881a807b 0x264447a86510c9a))) (q (q (w 0x1a944bf89090e2a 0x61c34f86a10d46 0x207c56186251446 0x2b2c51582970abe) (w 0xfcc562403d809e 0x117422f899b171a 0x343451e80cf01f2 0x2a4c563804f1596)) (q (w 0x28a455f800107a2 0x242409b40bf95a2 0x2fc40d84c90d3e 0x28ac01e860101ee) (w 0x189440f855f159e 0xf6561804f1596 0xed440f8a2b0a39 0x2fe0278acb0002)))) (q (q (q (w 0x3ce00083b50a39 0xf478880bf1445 0x52c66c413787f6 0x3bf4289897f0a16) (w 0x23e418f8baf0d3e 0xed4312881f0416 0x2b2c1418f110002 0x138407b8ac3009e)) (q (w 0x4dc1fd803d0c02 0x1cd471b403d959e 0x1fcc31e869f0dae 0x40c07f82d1109e) (w 0x28f415880d101aa 0xec31282271a1a 0x3740718ac4826f 0xfc45a9421b95a2))) (q (q (w 0x17f21b2c479156a 0x2cec29585d7052a 0x350410d4395968e 0x52c0ab845f1036) (w 0x162c27d84fd060e 0x135c20f85f70a26 0x3dc1ca8efd16a6 0x1c04563836509c2)) (q (w 0x2be4079869f1e22 0x28a455f83fb0002 0x11e413f881f0abe 0x2b2c568803d159e) (w 0x2c64311421b809e 0x2b1c2e98cef074f 0x2cea1e0c001009e 0xa5430083eb89c2)))))) (q (q (q (q (q (w 0x17f41ea838b1a3a 0x207c1058baf0a26 0x2b3c13f8001076a 0x288c1e08f111596) (w 0x189455f8a290436 0x89401e8ad108f2 0x3c545a9444b809e 0x17dc2da844b1dfa)) (q (w 0x2ebc34f85130e6a 0xf04788820b11f2 0x86c511860101ee 0x11e4567881f04fe) (w 0x41da8625007a 0x28a455f83fb15a2 0xf6112804f1596 0x41e980bf1e21))) (q (q (w 0xfec5688bd9021e 0x288a05fc001007a 0x2f6413c860101e6 0x3c4440f80bf1b92) (w 0x2b441fd803d07a6 0xc7c460403d8002 0x107421485b2817f 0xf3c07d88d481ef)) (q (w 0x233a07dc001007a 0x2ebc6c180f302a2 0x1e0c07d84990416 0xf3c1da804f0c4a) (w 0x2072087c001007a 0x41e384f519b6 0x195c6e041519312 0x40c350815b02a6)))) (q (q (q (w 0x230c0c38687095e 0x1e3c46b898d1142 0x200443188b10fa6 0x233a0a9c04f107e) (w 0x2ebc6c180f3017e 0x41da86250416 0x19ca05fc04f0f06 0x1dec3c9878b0a2a)) (q (w 0x1a8c4bf88f5017e 0xf3c0a985230d3e 0x1e0c37b8001007a 0x3c641f880cf009e) (w 0x5444c4800112ee 0xa0c0794153807a 0x22bc45f88b30f12 0x13c0a988bb1072))) (q (q (w 0x3ce000803d079e 0x1ecc3c1851507ed 0x18943db87af0ee6 0x41e783b5009e) (w 0x3ce01e80f302a2 0x1e143ca84af0ee9 0x1e0c07d810f017e 0x3cc270818d009e)) (q (w 0x2fe000803d079e 0x1dcc3d98a2b0af1 0x1ee43d487b10f3e 0xf41e7804f0f2e) (w 0x4da05fc0bf0002 0x230c3e980f389ae 0x13c469883f1196 0x3ee000803d079e))))) (q (q (q (q (w 0x22743e78103142d 0x233c07987d6821f 0x43c07d8d8f0a2a 0x1e440798774826f) (w 0x4dc5d7820b0f1a 0x41da8625021e 0xc7c3bd40f381f6 0x3ec07988431076)) (q (w 0x40c51e40f3809e 0x1ea43cf87b50f2e 0x13840c6840b01e6 0x1e0c01e83cf0c02) (w 0x2fe000804f017e 0x22cc3c4831f0f59 0x2fc4bb88bb19b6 0xf44c48001079e))) (q (q (w 0x33c24840bf992a 0x2cac0a880f39d4e 0x12bc13f8d570b6a 0x20fc1e587d30f66) (w 0x10cc1e786bd009e 0xc8c00083c71c06 0x3cc79140fb88f2 0x3ec3e989b10c02)) (q (w 0x20fc45086bd0f66 0x10cc1918393009e 0xf2c4c48e03078e 0x11e401e8001079e) (w 0x7dc5d740f3817e 0x17ec65e851304f2 0x13847498cc90a12 0x1894190815103f6)))) (q (q (q (w 0x262419183b5009e 0x2fc23c803d0002 0xb0c3cb40f381e6 0x1aa447c82d304fe) (w 0xed431286430e66 0x181a07dc20b0002 0xf3c1e580f31e1e 0x11e44c48e0312ee)) (q (w 0x2dbc000803d017e 0x2624701897701e6 0x401e83cf08f2 0x13c01d8619017e) (w 0x30240b38f0a8077 0xb0c343814b03ea 0x181402787830c4a 0x272c0b3403d8076))) (q (q (w 0x13c3c1803d0faa 0x3c201ec03b0c0a 0x1ec0c286350182 0xe6c2f48237026a) (w 0x194400986b3132e 0x156423889a511ea 0x12cc34f86a3041a 0x7c452680951302)) (q (w 0x36e426e82c3030e 0x210c3cf87bf072e 0x20b43ef88371062 0xdac0308045007a) (w 0x46c08f84a506a6 0x116422e8307019e 0x2b1c20583ef0c0a 0x13441da862507a2))))))) (q (q (q (q (q (q (w 0xec00084cf13fa 0xea01ec04f0f06 0x3545e340458c0a 0x614343809b01a2) (w 0x1c44292817d040e 0x17a425986b30d6e 0x36d421f847108de 0x264447a864d120e)) (q (w 0x61c35086a30d4a 0x22c43e9898d0f66 0x20fc46a880110c6 0xed4312803d10fe) (w 0x11427a804f0f06 0x33c0b3403d8002 0x182c04dc3ef08ba 0x12643ba8ac7012a))) (q (q (w 0x1e4c3c8878f1922 0x1344022803d0ef6 0xec00084cf13fa 0x2b1a01ec04f0f06) (w 0x27f426883d31e3a 0x297a04ac001099e 0x11bc6ab869f0966 0x36d40c384d708e2)) (q (w 0x1ecc46988c3120e 0x235443188b10fa6 0xec241803d012a 0x11402787830862) (w 0x2b1c161809a807b 0x20f446688cb0fa2 0x133c4fe84d1007a 0x13c3c1803b0002)))) (q (q (q (w 0x28d4343403d808a 0x5f42c78d371876 0x22ac292866f0a16 0x1b4c2f48bc109ae) (w 0xbc439a88f50e22 0x1a7c35184710d66 0x61c1b784b10966 0x1f343d68d570586)) (q (w 0x22bc45988b71b52 0x13c442a88bb1072 0x138401e84e309de 0x13444fe8783008a) (w 0x40278625099e 0xf6218803b0906 0x1f643dc80cf1a19 0x236c54983ef08ba))) (q (q (w 0x235c02283d1158e 0xf443888bf108a 0xf601d8001009e 0x233204ac34508b1) (w 0x136204dc79118ca 0x147c2ad85510962 0x19b43ed805f182e 0x2b4161803b0906)) (q (w 0x3ec3c9405f8ae6 0x27ac04d805f119e 0x1a7c39a8001076a 0x1a8c47a86a11322) (w 0x2b40c386a513be 0x10c42b9804f0f06 0x31202fc045007a 0x1adc31f821d057a))))) (q (q (q (q (w 0x17842c085550aa6 0x1a945d789df0a42 0x11c4105846f0d42 0x1ee43ca890711f2) (w 0x41da86250fb2 0x21bc40688d10ae6 0x211414088db117a 0x2374022803d009e)) (q (w 0xf601d860300be 0x41e589891549 0x11641d189f2808b 0xc1454983ef08ba) (w 0x41e583c71312 0xf401d8045808a 0x1dbc0e188aa80bf 0x22bc45986050882))) (q (q (w 0x5040a284ef1176 0xf3c02f814709da 0xec000803d0726 0x37e41a5403d8862) (w 0x380c00084bb154a 0xc1202fc4791642 0x129460583d5072a 0x13c5a9845d0236)) (q (w 0x380c0228b210002 0x209202fc47900be 0x89c0678b851336 0x42c34f89090922) (w 0x1ecc13f86bd15f2 0x20fc46587d311a6 0x19bc1fe804f11ae 0x380c5908ac7181a)))) (q (q (q (w 0x41a5805f07de 0x11e401d860509c2 0x32d43b940ad807a 0x2b946608796817f) (w 0x27ac0a580bf0416 0x33c22b85110136 0x1141da804f0c4a 0x144c5908ac7181a)) (q (w 0xd2c02f83ef1546 0x11e470184e10002 0x2b401e803b0c0a 0x2af44708af4808b) (w 0x1f42060c001076a 0x25540608ae501f6 0xed402284a10242 0x19bc551851307fa))) (q (q (w 0x380c5908ac7181a 0x41a5805f07de 0x11e401d860509c2 0x2eba022c0ad007a) (w 0x1e543dc820b04fe 0x144c0568045108a 0xd2c02f83ef1546 0x41da804f0c4a)) (q (w 0xec30284e11c06 0xec301803d08f2 0x22cc4328304807b 0x17e07d8772808b) (w 0x44426280d91969 0xf430c8319068e 0x2b601d8605009e 0x263446980d91489)))))) (q (q (q (q (q (w 0x306027883f0f66 0x3ba02fc05f0f61 0x36405f820b044e 0x13c01e861900be) (w 0x20f4632877a80bf 0xed4027809b00be 0x31c3ec405f8002 0x17c42287b911b6)) (q (w 0x13c01e86190182 0x2b41e7803b0c0a 0x180c01d40018002 0x21c09040018002) (w 0x23745188c668077 0x35840fb81f51c1a 0x412c8b070b22 0x382c7948b4e807b))) (q (q (w 0xf60008a2b007a 0x35840fb81f50c81 0x1804583859112f2 0x123473f404f88be) (w 0xb5434f88fb0dce 0x9dc1a182790296 0x27ac79489c304e6 0x129c01e804f1c16)) (q (w 0xc042d883d708be 0x180422e841d0982 0x95444f403d8002 0x1a7c47d86e7091a) (w 0x2634166404f8002 0x29bc027c04f124e 0x25e46b08ab10686 0x2d1c2fd85f704f2)))) (q (q (q (w 0x174598832d007a 0x16a408684c10012 0x117c1eb83ff083a 0x47408d8cdf08ba) (w 0x407c8601094e 0x17e4e582cc807b 0xd5c0d182b312bd 0x1e043c687850f2a)) (q (w 0x7dc0f8834303fa 0x383441e409b8002 0x233c7478042815b 0x217c4568e48817f) (w 0x3acc4ac81a304c6 0x306000876b168a 0x1dec021c07d0085 0x2212062c831107a))) (q (q (w 0x18a446887950086 0x10e05f80c50182 0x2fe317862911ad 0x23444428d1f114d) (w 0xf6267803c8183 0x40c1a1809b1df5 0x1afc65b86d912ce 0x3740718cc3025a)) (q (w 0x1dfa062c001023e 0x1fd436c89670c5a 0xf5c1ff80310fda 0x31422e845f0242) (w 0x31601e84a70c02 0x7dc02f81991459 0xe3c1c1859100c6 0x31e4e584cf1662))))) (q (q (q (q (w 0x8640fb8a0100bd 0x140c37c80f71a82 0x31c260841d08b2 0x2c1c66f8d470a7a) (w 0x18044e584cf1016 0x1840e981ac818f 0x10c0fb809b0b22 0x129c4e580c70686)) (q (w 0x10e00084cf0c02 0x3a2204dcebb114d 0x31e12b80630432 0x1304065838f0706) (w 0x1c406340cb8022 0x32c17f842b06d2 0x1c66a3820d0026 0x18a063c38306d1))) (q (q (w 0x1c410881cd038a 0x184c2a785910326 0x1a7c35089091322 0x18b44f682d10b6a) (w 0x31c25389cb0136 0x1e0c021880b160e 0xa5c30082c7099e 0x382c4e58b868087)) (q (w 0x47c3c180430002 0x10e30080cf01ca 0x242449980ad1911 0x272c166869f11f6) (w 0x164453740718002 0x1c63c1807103ee 0x29bc0f180bf1221 0x2c1c13c814b0402)))) (q (q (q (w 0x1c44bc827304ee 0x70426083011662 0x10742d8832d00e6 0x117422f81211336) (w 0x180466f80090086 0x2e9404d4043899e 0xb3434f8909054e 0x7dc0cc80011396)) (q (w 0x17ec2c8806304f2 0x13042d48b31071e 0x31c5ab83651652 0x380c267860119be) (w 0x1c601e80c50086 0x7c452681cd042d 0x18b416840ad80c6 0x2424377869f0182))) (q (q (w 0x227a05fc2a70d32 0x40c67640cb9d46 0x1b9c4c880cb0916 0xf5c168869f0d42) (w 0x292404d84590c5a 0x17342fb80bf0a0e 0x19940c5829502ea 0x2ac405681990356)) (q (w 0x2b600089cb0012 0x18c3e88065022d 0x272c05f81990346 0x1f4453987d280cb) (w 0x19404d80cb0206 0x382435086571322 0x272c05681c114d6 0x1ecc4e9877280cb)))))))) (q (q (q (q (q (q (q (w 0x9fc3d887b90f4a 0x129c03889eb00ca 0x10c3008cdf018e 0x1e32032c03d018a) (w 0x277c0d18e4d075a 0x382431686a51432 0x13c4e58a490136 0x2d1c13c851314de)) (q (w 0x16a419685fb0bee 0x117422f81c107ae 0x194039811f00fe 0x180466f8009094e) (w 0x13e01e80c50086 0x16a419689790bed 0x13c072845d08be 0x314004803d0086))) (q (q (w 0x164201ec60119be 0xb422f40439aca 0x18ac46a404f8062 0x13c19640658c52) (w 0x13e072893708be 0xf2038c0011251 0xaec4af403d899a 0x2b61ab80010206)) (q (w 0x3aaa05fc2831201 0x1f8414180bf0ea2 0x11e431487a301ca 0x1de423180cf0996) (w 0xbd44388b21133a 0xb8c17b80150032 0xf4174800f05e6 0x2e9201ec0010c02)))) (q (q (q (w 0x3160fb80bf8002 0x31e2fd827917b9 0x2e22065c3890ead 0x16d406340d18a6e) (w 0x2cc3f340c78c22 0x3567018aae8167 0x220a077c07d0035 0x18c445240f18c62)) (q (w 0x4345d4845e81e7 0x27fa027c04f01ca 0x22b41aa40fb8562 0xa1c31c410f8ffa) (w 0x4de0ff82ce8223 0x23ca0a8c78305a9 0x18c446e41538002 0x18b445341678c5a))) (q (q (w 0x5960b2872e830b 0x61e193816d0a21 0x2ca20e1c62d07d9 0x2d320e9c41d0846) (w 0x457942018002 0x8765ad82728437 0xf459481d31a45 0x8965d0888283a7)) (q (w 0x123a12ac001088d 0x424642578002 0xaf6000848a8507 0x113a180c0010899) (w 0x422443198002 0xc8e0008492863f 0xe7a193c0010739 0x41cc432d8002))))) (q (q (q (q (w 0xda600083a0868f 0x2c7a1b7c0011399 0x447f438f8002 0xe6600085ce872f) (w 0x1daa1cdc0010cc5 0x4589439d8002 0xe860008626873f 0x16721d1c0011639)) (q (w 0x44b143c18002 0xd0e000834287db 0x10ea1fbc0011611 0x453443fb8002) (w 0x10ae00088068847 0x300a219c001121d 0x4481443b8002 0x111e000867a887f))) (q (q (w 0x1da2224c0011629 0x434a444b8002 0x113e000895e889b 0x37ea237c0011c19) (w 0x471744718002 0x12360008e4a8917 0x1d9220cc0010831 0x46f2448f8002)) (q (w 0x124e0008e7a8923 0x19e224cc00119ad 0x40ee44a18002 0x13160008b4483bb) (w 0x2f4a264c0010cd5 0x461344cb8002 0x13760008c6089b3 0x247a271c0011d2d)))) (q (q (q (w 0x475e44ed8002 0x141e00089f68a07 0x3b82209c0010825 0x43f8451d8002) (w 0x1dc03d83d88003 0xd5c3a383690772 0xe145c8451f861a 0x14861e78591065e)) (q (w 0x25ac291c62d11b5 0x148a292c8b710d2 0x35840fa45398aca 0x328c04585579b2a) (w 0x188c0e58a270422 0x137c5c7862d11b6 0x14dc2f785f5161a 0x14e42c6859116be))) (q (q (w 0x14945338b2d1536 0x14961e78869116e 0x14d45fe8c5514cd 0xf3c292847f051e) (w 0x14d423f8c548a4b 0x14e623f828f09a6 0x156645b88691e2d 0x13fc13f817b16ed)) (q (w 0x243416682a5054e 0x1b9437086a90c92 0x36413988408ab7 0xf8c2ad851d019e) (w 0x9243ea8103134e 0xaac0e58441046e 0x23141ab8623061a 0x14dc2f785f503ee)))))) (q (q (q (q (q (w 0x2d7c45188cd0a26 0x1ed4301858d0b22 0x15642318a9b0aca 0x14e44b58b2d1126) (w 0x220445a8869116e 0x74a29cc5230a4a 0x7c41a141d3954a 0x156e039807d0ab3)) (q (w 0x34fc0f78a371125 0xc8c0fe83d70686 0x1aa43748677059a 0xc9c36686c50d8e) (w 0x110408181c70ab6 0x228c155824f06ae 0x162c13c86030c46 0x2bc42fd8b190a26))) (q (q (w 0x2d1c46288cd0bee 0x1494440896b0ba6 0x11f43c883d3076a 0x1f5443488b7158e) (w 0x37c2292c5230a72 0xb340f081e3050a 0xf8c36686a90cfa 0xc341ab89a706d2)) (q (w 0x14e6371830087c7 0x9522afc62d112d 0x15e66b888c90e4e 0xf3c586880b1695) (w 0x734028459d88f2 0x2112028c5910722 0x191c18f45a98c5a 0x170631687b88b7b)))) (q (q (q (w 0x9522e7c62d1191 0x8742d945d19376 0x2d9c1718542843b 0x178631688be8a87) (w 0x37122f5c62d10e1 0x4bc6ba83b1006e 0x2482303c21d0462 0x70433e860b8346)) (q (w 0xdc18086ff0dca 0xd0a306c307137a 0x2a2c10846258116 0x150c24a850e8c4f) (w 0xf5c04d89a6892b 0x125437b8d710b66 0x91c14885a901b2 0x16342a78569101e))) (q (q (w 0x118c13c85f5031e 0x234444283570abe 0xda224ac605030a 0x1e5407a87470122) (w 0x1b9437086530d92 0xd5c06c827f0602 0x272c04d83e28123 0x8343ca81c100fa)) (q (w 0x211410e822f101e 0x26b437b8d710122 0x12542fc8d870a6e 0x11fc231857303ee) (w 0x18140c284790abe 0x21bc2f085eb1536 0x22143dc88d1117a 0x3d6117821c8123))))) (q (q (q (q (w 0x1c1c1a18ded0085 0x3d42d480d904fe 0x26b440786f71ae2 0x2b04289852b0bea) (w 0x17ac2b985931a9a 0x31d42b489e881eb 0xdc0048d8716be 0x24457683290062)) (q (w 0x181423c855f01ea 0x18b43dc8a9b158e 0x11fc30085e10bd6 0x63c2b486268063) (w 0x361c5af8a591842 0x17842f58ac70a56 0x3d663e82108123 0x7040ab868b1c09))) (q (q (w 0xec403980f5041a 0x16a406c827f0c1a 0x289c29b85f50c0e 0x14845c78c2103ee) (w 0x24437b85cf161a 0x18b446887b90062 0x17842f58ac71536 0x11e423186050abe)) (q (w 0x2a62018c47f0c02 0x16a40ab80d904fe 0x142c13881a30b9e 0x203c10781890382) (w 0x29642c681f70ad2 0x225c3dc8ac71536 0x11fc23c887111a2 0x18042d585a70c5a)))) (q (q (q (w 0x17cc2f785cd09e6 0x1f43ca40318062 0x17aa048c62d110a 0xc47018ac70c02) (w 0xc34690836881eb 0xf8e31688848383 0xc601880f509a5 0x3d6018847d09a5)) (q (w 0x10bc2d980af0191 0x2fc0ee8340815f 0x24343a384ff11a2 0xd1a24ac30d0d92) (w 0x1c243658747021e 0x11ac13b814b09fe 0x95406780d701a6 0x16c424a86e10632))) (q (q (w 0x143437b80af07ae 0x172c2fb85130816 0x11f42e085cf061a 0xc6424a86e0815f) (w 0x364128842f07ae 0x170405785a9052a 0xed42fd851315e2 0x92c2e7830d0bee)) (q (w 0x3d4300855f07c6 0xbdc53383650b96 0x1494018847d05f6 0xc430281848063) (w 0xd0a018c5250c02 0x172c72b40af83e6 0x165207ac5f70b1a 0x24689410f842a))))))) (q (q (q (q (q (q (w 0x322a10ac2c9065e 0xd0c1b484ff00e6 0x66474686c9121a 0xac4060844f0dda) (w 0x23443ec809b06ae 0x8541f1830d0c5a 0x3d45ab85130b9e 0x17ac01884a70a4a)) (q (w 0x3062af81850bc2 0x2342125c535160d 0x92c06043658c5a 0xc426685e10062) (w 0x92e0fe87948183 0xebc4b8807303c2 0x113c15383530d2e 0x129c74689cb0206))) (q (q (w 0x6140188525007a 0x116224ac62d0182 0xe9227fcabb1852 0x130403480e50dee) (w 0x3d42958c0b14fa 0x149401e847919be 0xc42f585e10182 0x1f6424a83431516)) (q (w 0x304292803d0c5a 0x30601884cf0062 0x63c0e7862d101d 0xf4c2f08c05051e) (w 0x3841988b8a81eb 0x18b43ca428f81ca 0x17f42e680f48663 0x2a9423f85350bee)))) (q (q (q (w 0x14942f585e10182 0x149430080318062 0xbe01781748183 0x17ea07acaa509a5) (w 0x32040f843a589a2 0x32c260449583de 0x149a065cb211a36 0x16ae2c18581037e)) (q (w 0x36c22d8c02d1939 0x181e5a38aad04a6 0xe52306c2530529 0xf44715462789c2) (w 0x10745458b268c7b 0x1906072845d1852 0x9e40fb82390685 0x8e61698dff05a2))) (q (q (w 0x190e1488d390bf5 0x11fc65980350655 0x596603829302ca 0x2762116c22d1ba9) (w 0x39c62f432b81be 0x17ec29a8ba68c8f 0x33ac29d464d8bfa 0x194e0c782be8ca3)) (q (w 0x195e20680ab0d59 0x3212331c17b03bd 0x174c5a346658ace 0x2d7c0e78afe8cd7) (w 0x2c19d8cac8cdb 0x58633181608cdf 0x198e354867d1555 0x4d413d82ad059d))))) (q (q (q (q (w 0x5540cd81a10c76 0x19f40f181e1029a 0x1fc636414d8d52 0xb3e4c8839e8343) (w 0xe8a339c0111af9 0x1ba419146798346 0x31fc1d9467b8d8a 0xd044c585748d0f)) (q (w 0x1a560b585108d17 0x86a34bc3cf0cd9 0xf84191421b87c2 0x1a8e38d85468d33) (w 0x232a352c4d71705 0x1b3e19186af86ae 0x1b4629584e117ed 0x59c2f08b4b0135))) (q (q (w 0x34c11e8a0a8deb 0x167c2d28343029e 0x31f427e854d187a 0x243452386df13ce) (w 0x1bb437583070626 0x135c37a8323134e 0x61428989ad07c2 0xd4c5a588d11842)) (q (w 0x157c23185730062 0x2a6c1e885c108f2 0x21bc2f081670bd6 0x84237ac1c3117a) (w 0x1a5c57f89e918a2 0x1bd41978a8b0a56 0x11fc23c80310b2e 0x59c2f58a9b07a2)))) (q (q (q (w 0x26a237ac1c30bc2 0x6145af8d710136 0xc42538a83071a 0x11e42af847f08c6) (w 0x59c2f58a9b07a2 0xe3637a81c30bc2 0x52c0c283e10ba1 0x14c20281f5094a)) (q (w 0x1b4108801100fe 0xe442898537039a 0x165c2c680510b22 0x157c23e84630062) (w 0x17ac54d83d108f2 0x1460e185e102ce 0x1a040cc8d590685 0x192452880f9054e))) (q (q (w 0xf5c3858703094a 0x144c2c3857909f6 0x2e8c0c282b109ae 0x153c0e1803111a2) (w 0x11e42af8d7100a2 0x118c1c688c902ce 0x14e3ec86f507c6 0x2114036cd890685)) (q (w 0x17c51c868104f2 0x1c0c354864914a2 0x1bfe3ec82b10e16 0x7d401c81910421) (w 0x259c37f85010296 0x47408d8109035e 0x135c2f580f90216 0x157c4688ba3030a)))))) (q (q (q (q (q (w 0x59c0e1803108f2 0x7dc37a83e308c6 0x17c5f2859e8073 0x1b9436e86a9141e) (w 0xe425283d704aa 0x614029894103ee 0x15a44688ba309ae 0x35c419480510a9e)) (q (w 0x11fc23180311192 0x1bd41f184790abe 0x59c2f58a9b071a 0x17ac36881c30bc2) (w 0x11e40e180310b2e 0x158a01cc6f502ce 0x6ec02480519406 0x29445dc85470a9a))) (q (q (w 0x1c2438186cb0dc6 0x15e427d81c107ca 0x234426b858d0a26 0xdc423185730062) (w 0xd4c1f1886f101a 0xe145af8d711192 0x17ac54d83d10072 0x11e42af81c30bc2)) (q (w 0xe631686f502ce 0xe42f08bf914cd 0x59c0e180310b2e 0x14d4552821480a7) (w 0xf3c5338bfb00a6 0xc42cb85e10bd6 0x14e01c81670386 0x45418c80ed0b81)))) (q (q (q (w 0x1bc437586590dbe 0x1f6404d84231352 0x6141f0862d1396 0x129c0b381c30062) (w 0x17845fd85cf061a 0x134c02983e30b2e 0x70c018855f0072 0x2ff4552405f82ce)) (q (w 0x178426985eb00be 0x70c01c80310b2e 0x346c8405f82ce 0x2d9c2e7409b8026) (w 0x59c0e18307061a 0x3b602983e30abe 0x9dc08d81070949 0x16841f08219030a))) (q (q (w 0x17dc2da841f0b3e 0x144c2d4814b099e 0x135c27d86b10a02 0x17ac563855f0072) (w 0x283c52883650bc2 0xcb436386770d8a 0xc42cb84e101da 0x70c04883e302ce)) (q (w 0x41e02f83b500a6 0x2c439580131dd9 0x89c0a585a904ee 0x19dc2d085010432) (w 0xf4436286c7141e 0x2fe41b284d701da 0x17dc20f85d70b6a 0x244c2f08ac70072))))) (q (q (q (q (w 0x2d8c2e781070686 0xf4c018859709c2 0x59c2f5805300be 0x32ec63641918386) (w 0xcb4039809b041a 0xed41f189130322 0x173c083834301da 0xc42cb84e116c6)) (q (w 0x17dc2eb805307a6 0x17c56381670072 0x6462f085eb0386 0x6141f08469156d) (w 0xe42fb85b50322 0x3b41da83e30abe 0x13845b185cf09ae 0x14c02f83d30b2e))) (q (q (w 0x70c01883650bd6 0x9ac6b5419182ce 0x52c66c85a902d2 0xcb40c2807303e6) (w 0x1c2434886cb156e 0x144c2c584fb0e16 0x9e408383430322 0x135c07683b507c6)) (q (w 0x165c2708b630b9e 0x17ac029805f07a6 0x59c0e1803106ca 0x4246c485a8820f) (w 0x1fbc25282270356 0x2442ad83530686 0x61419683470b42 0x1c0c1f086cb141e)))) (q (q (q (w 0x175c27d87370e12 0x14dc2c585b50852 0x17f432685fb0a26 0x2d8c2e784d7020e) (w 0xf8c2af803901da 0xf4c1e883b500a6 0xcc42f085eb158e 0xc42cb84e100be)) (q (w 0x14e1b281670386 0x2b1c1f78ddf0061 0x59c02985e10bd6 0x165c5fe8b530386) (w 0x17ac0e183cf0062 0x17e01c816700a6 0x181c22e80e50c4d 0x14c018859700be))) (q (q (w 0x17ac56381670072 0xd0a02fc1c30bc2 0xa54383813b197e 0x2a9432080dd0b52) (w 0x2fe429b85130b9e 0x74c27f8307122e 0x2ff42f085eb17f6 0x33c0e180310b2e)) (q (w 0x17ec13c841d08ba 0x14c02f84d30852 0x27a2048c03902ce 0x3b614a81430116) (w 0x176c0a1808b0421 0x190407641078bf6 0xc1460583af020e 0x74c55280910196))))))))) (q (q (q (q (q (q (q (q (w 0x2fe429b85eb17f6 0x2ff42f0805f09a6 0xe4018859700a6 0x378a018c1c302ce) (w 0xc41e78a671016 0x3c844b540399642 0x380c53384bb0c02 0x16c31986bc80a7)) (q (w 0x2d448b83b10756 0x380c4bb845908be 0x134c4b98b211c16 0xe47058e0312ee) (w 0x351202fcb210062 0x24614a8cef0286 0xfc457884e10a36 0x3a542e985fb16ba))) (q (q (w 0xe4705803116de 0x17e23c803980be 0x3b60f586011df1 0x50c3328a410c45) (w 0x3b4083c2110c02 0x15942c8858d0a5e 0x25ac18283211d36 0x11dc40588fd0eba)) (q (w 0x17c70583cf08e6 0x3ba201cc0310072 0x23f44b58bb714b6 0x299c25d83cf1016) (w 0x236202fc0311c16 0x186c02f40ed8c62 0x17e705803114ce 0x17da09dc6330089)))) (q (q (q (w 0x37640d741678ba6 0x4ea0c8c1c5030b 0x351c0c785ff0ba6 0x85c1e583c703d2) (w 0x7140c883cf0426 0x1fba0c8c05f0062 0x17ec1278af1038e 0x174c25e856f0c46)) (q (w 0xf2c1e3813b0606 0x20c6bd41c18062 0x20e0d681af0012 0x70e2b381c70c45) (w 0x70602f83cf0381 0x159429a836d065d 0x16442c988fd1bb2 0x18cc46941c595fe))) (q (q (w 0xca62fb805e83d3 0x18cc44883e11141 0xc640128b9e8663 0x2434371850116a2) (w 0xfdc39d873d06ba 0x232c46184d70b3e 0x200443188b11142 0x16d419886331122)) (q (w 0x27c4da81e90652 0xcbc04e812d0666 0x200c1b68307164a 0x6642ef88fd1bb2) (w 0x71426984bf094e 0xe402f81910382 0x29dc40141918062 0x64470181c591fa))))) (q (q (q (q (w 0xc40e084d3097e 0xac4227419180be 0x70631988a10fa6 0x70445081030fa5) (w 0xf3c40541c18c66 0xd960f783428653 0x164c2b285351725 0xe3647e859115fe)) (q (w 0x161c2f882150c45 0xe3447e85350a56 0x25ac30d83cc87c7 0xf3c47e832914ce) (w 0x370a1e6c03100be 0x18040f443e58c66 0x17dc1a488028847 0x12fc319804500be))) (q (q (w 0xf3401884d3097a 0x11601884d30c2e 0x113e0fb899514d5 0xa9c72681330685) (w 0x113c166869f1212 0x17ec13c81030562 0x17c2e9819116de 0xf2c1e3813b0062)) (q (w 0x18cc3e988a1008a 0x2442fd4133879a 0x17c01885d315e2 0x1141e583c70276) (w 0x108a022c133079a 0x11202fc03107c2 0x382a022c0310c06 0x18c4467409188fe)))) (q (q (q (w 0x6463188d928267 0x1ddc1e6c6030061 0x18c436a447f808a 0x22c33e8ef689ff) (w 0x1e4c46c8c3f0dca 0x3cc02284630c62 0x1cc55d8307079a 0xe401083cf075e)) (q (w 0xc1228dc0310c02 0x11f447e832f0c7a 0x1804018455f879e 0x11fc194855e8af3) (w 0x146c0188039008a 0x146e1e3813a8653 0x29ac465810308a5 0x1cc54587d30686))) (q (q (w 0x146c31988a1075e 0x1141948e0b08fa 0x18d2194c3cd08fe 0x1cfc03a807901a6) (w 0x1b7c5ea81e1187a 0x1c7c38c84150cfa 0xf842cf854d07ee 0x34c013805080eb)) (q (w 0xaf41be819d034a 0x151c2a68c3d187e 0x1cf452386e30dde 0xe32028c3e10e76) (w 0xc41e4856516da 0x1e61e680450072 0x1544d380351c75 0x6762318c7d060e)))))) (q (q (q (q (q (w 0x3bac5c841a587c2 0xc470588bb079e 0xb941e6847f0072 0x6921bec6310652) (w 0x114194802106a6 0x155c63e41a58072 0x17d451381a512da 0xe3403c858d03ae)) (q (w 0x2e3c1e683930182 0xc423f8c190072 0xdf40228a9b070a 0x1d203cc32905ca) (w 0xd0c53580511c9a 0x1e3c43188010c12 0xf8426b819d1196 0x230c3d988cb03d2))) (q (q (w 0x180403c88911142 0xf3423180390062 0x18cc318832906a6 0x1463198ce7008a) (w 0x14403ac3cf0a35 0xdf423f804508fa 0x40c31887d680a3 0x841f089a700f3)) (q (w 0x69630080ec833b 0xf3c1d88307033a 0xdb470580f300b6 0xe401882ff08fa) (w 0xd4c1e6804508c6 0x41c2c8419d8652 0x382c2c6852f0062 0x11401c8480820f)))) (q (q (q (w 0x5c21bec19d08fe 0x6bc10b899506fe 0xdfe30084e10286 0xa9444f8e691d01) (w 0x78c33a89611cd2 0xd0c05e8a6f0432 0x3344ca811d023e 0xdfc00b81c70396)) (q (w 0x52c09586230556 0x14442f78d270a66 0x1cc1d48cf30a12 0x674300840109c2) (w 0xd8c1c28039079a 0xb940228a9b0c7a 0xc41be80510652 0x47631987d2819b))) (q (q (w 0xdfe1f08103134d 0x4721fbc6331141 0x246c18383f706fe 0x2a6c31e81e9019a) (w 0xd4c1e6804508c6 0x674028832905ca 0xc4010860106fa 0x202c1f240398072)) (q (w 0xe40a38141028a 0x67423f80748073 0x12fc405813a80a3 0x14401c80311832) (w 0x11423f8329033a 0x11631987b28073 0x2242028c60307ed 0x1bbc68f40758c66))))) (q (q (q (q (w 0x153c5b286e0819b 0x135c1868ba30aea 0x218454d8132833b 0x212454d80f08653) (w 0x1494076437d8072 0x231c42e8a9a81db 0x6427f437f8c62 0xc9a1e6c00f002a)) (q (w 0x1e4c74781fd1a52 0x14ac57043e58c62 0x1edc06c884288a7 0x1e4191447f8c62) (w 0xdf41ab86dd0dd2 0x15e407683e10652 0x180c0798473135e 0x11f401882ff0606))) (q (q (w 0x77c508822a89ff 0x1bc4376867d148e 0xd0c03c81a30646 0xc1c288814b02d6) (w 0x30f461f837f08fe 0x13841f084ff0aea 0x3cc1ab857901da 0xdf44d783290c06)) (q (w 0xc0c17f847308fa 0x8ae26884630062 0x41e26881d7020d 0x39f431182531a71) (w 0x2524166430382d6 0x1f5c42182b11472 0x16440fb87830c62 0x8340c8830309a2)))) (q (q (q (w 0x16340c981070686 0x41e26880310b22 0xc14549834f17ed 0x159403c81068607) (w 0x8ac01c8303097e 0x3cc268880b079a 0x26ba083c0310c06 0xbe423b837f033a)) (q (w 0x138407981070eba 0xc4301880b0266 0x3b411584d108c6 0x41e1e6803901e2) (w 0x51c0a081450321 0x51e31888428283 0x114c428819d1a29 0x2a6c194800f109a))) (q (q (w 0x3b4268846306fa 0xb320c8c10708f2 0x8ae3d7883b04fe 0x1b7c115892d0a39) (w 0xc8c37886eb0d52 0x27241ab82491d8a 0x21ec6f7889d1182 0x20f2115c2ab0072)) (q (w 0x52c3248e7d1472 0x1f442e886e50206 0xaac0ce83e10aea 0x9cc41a4303861a) (w 0xb34180827f019e 0x1c2c38486a90dc6 0x227c3d484d709f6 0x924155830d0606))))))) (q (q (q (q (q (q (w 0x13f44dc851c8607 0x39f4139814b019e 0x89c2de42498492 0x92441880d904fe) (w 0x21f43d283e109ae 0x92601c830310ea 0x2eb424e819d1ccd 0x188c332822b0492)) (q (w 0x144c0c985ef0bea 0x15942c8858d03ee 0x13840c88543097e 0x11e4301880b0042) (w 0xe401880ed020e 0x231a083c4d108c6 0x15e408341918c62 0x120c0d181c0820f))) (q (q (w 0x25320cec10706ae 0x230c41f8cb30bea 0x33c06c81c18c66 0x1bac36f8c3d0aea) (w 0x7a427083e1057a 0x11423c807508c6 0xd0c30081071c16 0x6761ab8031033a)) (q (w 0x8ae08381030239 0xc8a124c6331185 0xc7c36e86e90456 0x15e40f483e108c6) (w 0x382c23c807506ae 0x1cc720422b820e 0x3640e0874f0ff6 0x7a4270822b019e)))) (q (q (q (w 0x11e403a84630af2 0xd5c0838e0b008a 0x4743ad83228383 0x7841de86750dd2) (w 0x4ec5378371088e 0x41c705847d0122 0x22c43c78e4d00fa 0x35c319880110c6)) (q (w 0x6741ab804501a6 0x1d41f081c10686 0x2460838e0b08f2 0x4ee0e081a30685) (w 0x18cc53784170f1d 0xc7c372867d0276 0x1d423183e10122 0xd0c0838e0b08f2))) (q (q (w 0xc408384230382 0x146018810700a2 0x24601c863310fd 0x24402886331195) (w 0xf42614051820e 0x1d1c26b8468820f 0x18542fb413b87c2 0xd1c3aa82bc833b)) (q (w 0x1aba0e0c30d07c2 0x20fa115c3f70c66 0xc8c0b586f1166a 0x138415883e10a22) (w 0x18cc018860103d2 0x1ac03383d88607 0x193c37480990646 0x1f419386cd0d8a))))) (q (q (q (q (w 0x8ac181834314d6 0x134c1da88b11002 0xc24187830707ee 0x18cc3c7830d0492) (w 0x4740818051023a 0x2adc465406787ee 0x17e02f83f680d7 0xaf408084ad0d59)) (q (w 0x11ac23383550646 0xc6412a80d301ae 0x1b1c37486df00be 0x19c08e806b0d8a) (w 0x18cc45888631002 0xfdc02884d3076a 0x40c367405f808a 0x1ac08e86c50dd2))) (q (q (w 0xfdc02884d3076a 0x224422e83d70c66 0x19e028863300be 0x1a4413f8c8f03d1) (w 0x394366883f0c02 0xc403380cf00d6 0xfdc02884d3076a 0x18cc02f8891008a)) (q (w 0xc1c3008bb280cf 0x17c448876700ce 0x134c31980390062 0x17e018860300a2) (w 0x92429889b51791 0x382c0288307061a 0x18cc459886512d6 0x19e03a803100be)))) (q (q (q (w 0x29404cc0d706a9 0x168c15e831908ce 0x16d41988c3f008a 0x1444da85f703d2) (w 0xccc25388b11002 0x18cc459886512d6 0xc402f84bb07ee 0x262052ce0b00ea)) (q (w 0xa0c18c846701fa 0x20041988c3f0382 0x25ac19984a71162 0xfdc31988b310ca) (w 0xc402f811d0976 0x924022842300ea 0x283c36f80a50a62 0x1ac36286c70dd2))) (q (q (w 0xfdc4b58e0b00ce 0x22cc432805f0976 0x232a033c6330062 0x129c31985130d4a) (w 0xc402f84bb07ee 0xcc43a5824903d2 0x1d42bc84bb03d2 0xc402f80511c16)) (q (w 0xda403e834280d7 0x1bb441f86c9129a 0xd5c62482bd01b2 0x1ac29888cb09c2) (w 0x382c2bc81e90662 0x1d425d83f7094e 0x17c4b580450f1e 0x18cc45988650062)))))) (q (q (q (q (q (w 0x6540158040808b 0x14c42fe83510a1e 0x114183830d0492 0x382c0288067076a) (w 0x2194018805f12d6 0x41c03a86331166 0x17c4b584bb097a 0x382c31988651166)) (q (w 0xae02880390062 0x2132020c61f021d 0x34fc2fb40459642 0x185c68d405f968e) (w 0xc4701805f0ba6 0x347a033c0510072 0x1b243778ab71d6e 0x1e0c647868d0d1e))) (q (q (w 0x39403381470266 0x116422e8307019e 0xac02880450042 0x102035c3e107ae) (w 0x26ac5638d1b0be2 0x174c2ea80511c06 0xc44d58ae30062 0x2c84033404180a2)) (q (w 0x1ac03c802100a2 0x19e1eb802b07c2 0x19c06081a50061 0x180c07940678056) (w 0x1c141a0406b8062 0x71c26b855b09f6 0x221c44f830d1cce 0x94431185130b16)))) (q (q (q (w 0x17dc578805f113a 0x19ac21783b51632 0x380c68d84d30ba6 0x14d43a540759356) (w 0x180c3c2807512d6 0xc402880391c06 0xf5c033806b0182 0x180c428406b8056)) (q (w 0x19e033803100d6 0x1ce2035cd230801 0x1d61ab84d71552 0xaf2052c615168d) (w 0x34541ab84d70d46 0x12ec007886110a2 0x161426984a712d6 0x3f62a784f10a6a))) (q (q (w 0xd5c3778ec50645 0x1b242ad83268203 0x162476283230dda 0x294269878b076a) (w 0x1c742a581990c36 0x153c1ab80750202 0x19c06080a501fa 0x1d601880510056)) (q (w 0x19c07e8c551a35 0x13c442880c1014a 0x1d401880510056 0x30405280fd02ce) (w 0xc4028802b00ce 0x1d44308de680eb 0x30405280fd09e2 0xc4028802b00ce))))) (q (q (q (q (w 0x218203ac0310c06 0x11430188510276 0x16d42798d1b10ba 0x30426983b50bee) (w 0x144015861702ce 0x29602885f70062 0x3f65af84f3158d 0x59c0528b4715c2)) (q (w 0x1d401580510062 0x1cdc26b8860814b 0x26ac42e8045061a 0x14ac28985b50be2) (w 0x13ec3dd83228203 0x214408184d706ae 0x1afc186860310c2 0x5400c885d008a))) (q (q (w 0x10242174107801e 0x1e12027c04f0192 0x1b2c3a383410ab6 0x135c18684fb0e12) (w 0xd5c33d83c48193 0x1e2c44e81030ab6 0xc62064c0c90f9e 0x1ba436f83230132)) (q (w 0x1a2c36286c708d6 0x40c186855b0682 0x227c460878d0f62 0x32445687fd0fa2) (w 0x13c04f832b0042 0x93c02082c50386 0xed42c5840b0c06 0x25ac2698d1b0c46)))) (q (q (q (w 0x165c01c85fb020e 0x14ac29a84ef0a26 0x30403a80a50202 0xc4028802b00ce) (w 0x144c35289ae8083 0x2edc2c681911766 0x186c4b584cf14b6 0xf3403384a7097a)) (q (w 0x3cc09980510282 0x180407680410c06 0x98a03ac02b0062 0x2660a3878308fe) (w 0x2646ce83e50685 0xc340c885110296 0x18042708039135e 0x2adc18386f10d22))) (q (q (w 0x1b2403a84d3076a 0x1e41ab83230dda 0x144015860301e6 0x104018813300ce) (w 0x51c3c18c8e8133 0x26422f80cf01ca 0x134c1da8ab7060e 0x1bb434886c900ea)) (q (w 0x1e41ab83230de2 0x180409980f301da 0xc403380410c06 0x2d02015c02b00a2) (w 0x6400d404195c2 0x26d41f5401b802a 0x93c4d540678a6e 0x2d1c33580fc80eb)))))))) (q (q (q (w 0x134c03a83a680f3 0x1a241a140758baa 0x211c43b8831092a 0x2dc090409990f6) (w 0x44005808d0e2e 0x8845f1408d81b6 0xb341528bd5040e 0x1c0c3548649141e)) (q (w 0x7bc0a584fd0e16 0xcac01083e1011a 0x9e45248099009e 0x2eb44d581b30386) (w 0x144c29b858b10ea 0x21dc30481670c06 0x165c31986310fd6 0x1e0420583d300ea))) (q (w 0x135c26983a70556 0x19ac43d85d310fa 0xc443c88491a36 0xe407880c100a2) (w 0xd0a027c02b0122 0x289402740519226 0x3c401888791092 0xae01580910072)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4722911480553876881456),(3,14499438098204019736582),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,13087326224),(16,1753174),(21,129),(23,1035927981128999055),(29,113809789468807),(30,1094496220117393614),(31,614090803558139176332473483398),(32,8560329705974331457736),(33,1085481871218172070),(34,14497112150),(40,12416524334),(41,76473745654660274539061442),(42,1035947225669755014),(43,8486466158036507517062),(47,616567892931419408538531381442),(50,136355549028477),(51,9335174030110903435433),(52,133605160050835),(53,599232500292505204447992463560),(54,7158165463545855164462),(56,3506304),(60,76473745654671270729154754),(65,1035945575932330155),(71,16616688715103144019930474951534026758),(74,972895731106586825),(75,11585375002144880844826),(77,68915929865478614002499726),(78,1049465171377447046),(84,6368958896100940936211556945182760),(86,37782879880570134352707613),(87,96768164479022),(88,66499000698578074529357971),(89,12416606359),(95,1024048),(98,1450109),(99,940931153109909575861313175612),(101,623994625993160641048942903472),(102,15827788350986566361114),(104,1121528812863414441),(106,9187577558973267247304),(119,5387070839944347246607),(122,8412701704691165757634),(123,1094498969097773234),(125,226507985715229),(130,14942272563556993163270),(136,117270269065076169429549090),(140,13651113095330943262770),(147,203417369329699),(149,873790146729820294),(150,873792345753075846),(151,873796743799586950),(152,124804368777350),(154,14905419600110310195234),(155,11806492730052850417711),(156,873793445264703622),(164,107214464712872),(166,71947061667895796197190565478015320078),(168,1441288232415264816),(169,8590426160),(174,10846928735012546469894),(175,10847144907794660253702),(176,411078048925822023393198867443441444667426),(178,75264155630656302175609001),(179,1139547610493419733),(184,8523413684433464967302),(185,73148498417721920294600872),(186,1035927981128999046),(194,114363102232747),(195,1040455773166362759),(198,74962330121229603585056975),(206,1139547610829095128),(208,1085463729074946187),(212,2150183021712667094620374800023562),(214,11678351531),(215,11544125578),(216,11678343306),(226,626467483757195876923728322764),(232,1121528813870096557),(233,569521334997426736627015286978),(238,3288653839),(253,69823436044572409723961478),(256,70376327938095),(265,16107577518),(266,569519219266552935536223912130),(269,4722884447410435317786),(270,604188189753717388217981264050),(274,9298276038911934242894),(278,968375087236817043),(281,100067639189650),(282,9335142502163994271890),(284,96722588838731329404018748),(290,126034796609696959604080660),(293,138546787000367),(298,1540279456911474758),(299,1558296054712582170),(327,4706088545754927845858890942316695),(331,16644513974),(332,1441222253261217809),(347,1414199006162493482),(350,1558296054712647754),(351,1089972277175771305),(352,166037932933134),(355,2064573),(356,4665501444231601647912746288169094),(359,3121280),(376,14794739153262386675778),(384,1540279456911376406),(394,12027664488512367419398),(396,1540278906820018198),(397,132505044328583),(399,1540279456911474710),(401,1558295504352788506),(403,1504246261309063182),(405,972895731307700371),(406,1504246261309030414),(407,69521130771167260737863874),(413,1035943925054292115),(416,12322888959833724805134),(417,1425454),(419,1504246261309063238),(421,1135044011537080521),(428,127007620407462),(431,12175256455500821782538),(434,96768433111086),(436,1504245711217672206),(437,113263389532298),(438,119860459298954),(439,8389001245),(454,626472924402985975673557475504),(455,576491542320398358),(458,75264524642109967363121334),(459,3383424),(460,4612231017761558331496),(461,3539072),(462,3440768),(463,3408000),(464,3473536),(465,70372099964954),(466,136905573933240),(470,111225898279992691517685777),(480,940939013525417482116043333661),(492,2028466291749516060052333485178886),(497,42041886283446800654808606618464780473),(500,12470404365078758055954),(502,4722929492202801938461),(509,8389017642),(513,65894427117316265315844242),(514,1089988771796639890),(515,623997044324388190227392987330),(516,1089990970954113170),(521,70372502659089),(523,11142189231282564972561),(524,576519580202450991),(528,7859263338288086687922),(530,5030639288877022623496438497558675),(531,8892371100401084883138),(533,563012083009781840),(537,4722884455657577693222),(540,932345739924816007),(541,576524531696156754),(543,544999334170386520),(544,1089970077414260850),(546,8412526042313250930856),(548,576529479565672540),(549,563016481593065532),(550,70372771119130),(551,131955288260657),(552,13577884615422711234614),(553,136905372786883),(557,1139547609419407541),(562,122408203798455938494070850),(567,8120623152),(568,28455182449),(573,9187568539678377894089),(578,69521315270132644193656966),(581,563012083009732650),(582,63145347830456800377835441619514777626),(583,563012083009585200),(584,8389533743),(585,4722884455657577725994),(586,8597218666330316988586),(588,576487143736950822),(590,98967590600810),(592,4722830383871055749134),(610,70372771053594),(611,1657386792393703503),(612,188022327369750),(613,66528037232687),(620,7583793199),(621,194621209362531),(622,576523978249003034),(623,8486488679886492393677),(624,1982691),(625,4722911480553876947000),(630,4722875446807444709393),(641,846820508149126327687409426454),(643,576527279736946744),(646,1121529912375042229),(655,454635022720153215127120197213664087130129),(656,596756620213925433949422108848),(657,138554706501746),(659,297137347494716228791800496162),(660,891425031574052344718489354278),(668,1932092624492609558),(669,1080992019110232232),(670,1117020816129196200),(671,1117024664621220008),(673,75264524642109967430238414),(684,96768432914478),(685,792726998207307791),(686,76171514199764864320585902),(688,277331515939561726010775109666),(689,13429788193594314162220),(693,76171477306276165937881288),(694,138554573168812),(695,131957301805227),(696,138554371711148),(718,9187564042676088807631),(725,4103511361042210280158765329497078970909524002),(728,1089990971020664967),(738,13724918087124272185396),(739,13724936103172250435636),(748,1117027414004367540),(750,1135043461982617780),(771,76171514204273961841918163),(773,11142315362309238030383),(774,134702591033512),(780,14362787926),(782,75264229273503114548084790),(786,13892706350),(794,14351864145614343323654),(795,8486466158039661658246),(796,14315123789751604543522),(797,14942159955973048975366),(798,1139547611097522381),(799,15089887040847405711394),(800,329431551109283873988264730013828929618103),(801,1121515066753458342),(802,91282459710610469839831087),(803,972895730905047175),(804,3547451),(805,1135039612819210412),(806,616566985757439349450776002744),(808,8855486620552029077654),(809,1089971727017304233),(811,16617236416925606785221221818539524102),(812,3547421),(813,14499591230488700059682),(814,76171514199765414411894955),(815,14794739135668052885538),(816,14499591248083033849922),(817,130872972157224901929197582),(818,1139543210836074669),(819,3186983),(821,9335174030110903435477),(822,1121528813870252205),(823,69521167655635012883234963),(824,3187015),(825,873795096478441611),(827,3449191),(828,576519579531337754),(830,3547439),(831,2434178864865653283477311055216692),(832,1630362445917470767),(833,1441222257623244817),(834,38689869442725882091987023),(835,981898531508961418),(840,3547447),(841,1441222257623359536),(842,1040455772025577647),(843,1121528813870244013),(844,12765664862997775466522),(845,12803125869022425227324),(846,80273610948675),(851,15791237168299147493402),(852,3547457),(853,14647165200672710262850),(854,2028448957264014187361744988487686),(857,14942313105852063088706),(858,1035908187906162790),(859,15052993570294320398402),(860,1089951383434608754),(861,487301631484064890391735115939970007236679),(862,1080944184179867760),(863,80273610948636),(865,3023183),(868,3481935),(869,3514703),(874,1116972981198831736),(876,80273610948714),(877,1089998118584770729),(881,3514711),(883,3383643),(884,3416411),(887,3514715),(891,1884387),(892,136355079839911),(893,175930249510960),(903,64685206127272410331078795),(907,8486326530506415587462),(918,1026919683100868776),(920,114363102478407),(931,100949254004974105169363023),(933,1139547610493460696),(944,2454431560583041301546289728946210),(951,1044962122311327951),(955,119861331747017),(956,977399330868134008),(959,4722848418613416312911),(961,16644489273),(973,80273610948632),(989,2941275),(1006,810743601982406702),(1008,819735405792378934),(1014,927821796849270862),(1018,981864992377716826),(1019,175930450837533),(1025,981899081869263046),(1029,16175112400),(1034,9187505488733436240066),(1036,12618550336945597931607),(1068,14765719633),(1075,12618662935181008764995),(1095,117655865213017),(1135,1094495120471548102),(1137,196819561537603),(1138,196819561537571),(1139,1026942225639678146),(1140,136351656124432),(1141,136347495833649),(1142,623997044324460250020454170818),(1144,136905573990457),(1146,3449209),(1147,3088705),(1149,3383599),(1150,13960339651),(1154,8523413693231168536710),(1156,3383611),(1157,2329664114369027575345126066646164347344324452781081772061),(1158,3481959),(1161,12416573609),(1162,74962256293719262832951494),(1163,972895730972352647),(1164,8523422700980246069390),(1166,11807033199945849471023),(1170,8523391177432659263695),(1173,16107044925),(1175,113811266068646),(1177,1360145914559586318),(1178,911162559004888571988586995760),(1179,118209782169742),(1180,1396182408629731366),(1181,130873009199294453656182826),(1184,132506722082992),(1185,130305953980587),(1189,1121528814205984944),(1190,1044962122311065775),(1191,963850593868234838),(1192,819733752497750062),(1195,995415378779332754),(1196,3449143),(1197,7158165463545855164550),(1200,3416379),(1202,9335169526511208620205),(1203,1134987379708313724),(1204,1040449725382910154),(1205,1139536064882999490),(1206,981863339888590894),(1207,118209245298823),(1208,3481903),(1211,1026937277300465858),(1214,64080595611984007657504902),(1223,1040432131183337622),(1224,3416445),(1226,113811266068650),(1228,7932924192900087103622),(1229,96217603424395),(1230,14430003350),(1231,113811198787734),(1237,9335174030109896622264),(1241,1139543211708653646),(1243,1139543210836205744),(1246,1035945575462789254),(1247,532377693099126095157727977610),(1248,1044962120432017583),(1249,1040432130981970062),(1250,133603012305043),(1251,8486484121853924925523),(1252,8929260079443331440723),(1253,2064445),(1255,15435874365),(1256,16241279037),(1258,15503745190),(1259,13208413754460270542886),(1261,9150670557827942449320),(1263,3481969),(1267,3449203),(1268,101716705263788),(1271,4722929496600915410973),(1272,8486484158686758821927),(1274,9150666051479267909830),(1276,113812742193233),(1277,138554371571884),(1279,226507985748024),(1287,3416435),(1289,1360145914492403726),(1290,136346555850807),(1295,936862532081139847),(1299,11879669898),(1301,16643465271),(1304,136351119769643),(1305,8892357580805304344770),(1306,10335928343),(1308,1414193508939915290),(1311,1666395090623021111),(1313,9150634525731381903510),(1315,3481963),(1316,119860592492571),(1320,3416427),(1323,1135039611141693582),(1324,8892375604000108069040),(1326,1445718706331508762),(1329,13208918158718316372038),(1330,9298086821201158496334),(1331,132505916866767),(1333,16107552817),(1335,16106528815),(1336,1396207697464320022),(1337,14020088508102268911676),(1343,1040449725315760270),(1344,114363102093451),(1349,114363102478511),(1350,1085485721589465289),(1351,131953543487656),(1352,74962293209726508034818248),(1353,1026940026482163906),(1354,1026938926433427591),(1355,175933739761724),(1357,1121521666105114818),(1358,100616455241779),(1359,16644513965),(1362,1026942225773822146),(1366,1121528813870317752),(1368,9187559531376926834827),(1369,1914089222441615402),(1370,9187573055923462799573),(1371,12322906976431257542726),(1372,113813011087535),(1373,132505044336838),(1376,75264524556531677361733805),(1379,1085492868750647490),(1380,9298280542513307254996),(1392,15571148995),(1397,968374534997622918),(1403,136903627784342),(1404,175930249510941),(1405,916185041101089603360561643547),(1406,13356005721448725102666),(1407,1121528813870252208),(1408,132505110650929),(1410,113650834045464184061886489),(1411,9298244508218461757648),(1416,1035925232752582790),(1424,14497276099),(1425,118761685926023),(1426,114363102478471),(1428,69521204589670402503540930),(1430,136903963369680),(1431,8486331036855090659496),(1432,15906570445),(1433,8966158070098450620623),(1435,13208413754460270772294),(1436,116010826260627),(1437,1121523315976634537),(1439,1121523315976364201),(1440,70126220951341723301773506),(1441,1040455772629557383),(1443,1121530463808970968),(1445,9187505489833484738763),(1448,7302553858654636807934968194465862),(1454,1040450275608510671),(1455,1121528814205984976),(1456,1139547609419653304),(1460,1441214006856900633),(1461,100059182407727),(1463,9335174029561080512725),(1464,2312442300053332916468614301057042),(1466,8892393607397393498168),(1468,118761685827767),(1469,14631002247),(1470,17780452892580513814275791073520713762),(1471,100615380738099),(1479,69521130771167260804972683),(1482,307042983687456028022492430370),(1483,4612231017210325631005),(1485,1666466560019808338),(1494,927840490828922958),(1495,4722875446807511892016),(1496,131955691249870),(1497,8929206035155875692742),(1498,132505110683753),(1503,1121523865262686420),(1506,1630361895557636173),(1509,127008761258150),(1511,226507985715248),(1514,921139219441970303187357958226),(1515,76473745672681269380055234),(1516,1089990971021205705),(1517,8929264583050610270409),(1518,175930451402808),(1520,1666466566462398514),(1524,8560329705972183711912),(1525,1089971726278901906),(1526,133056410607751),(1527,136905574121529),(1528,623997044361407791257462661287),(1529,9187505488733838868674),(1530,1121523315976560841),(1532,76171514204269013838307544),(1533,623997044361412295409798979800),(1534,9298280542513911234761),(1535,21475860528),(1536,1139547610493149365),(1538,1121528813668868272),(1541,136903627743435),(1543,15089945614031377539106),(1544,16616688715104353167133541411229655046),(1545,8929206035155875651785),(1546,8966158069548157690003),(1550,972895731106373779),(1551,1094493471136735379),(1552,1135039612819472587),(1554,133606837706953),(1560,1630361895557480459),(1561,1044962121035997319),(1562,1089990971155439762),(1565,100067437764751),(1566,12618090910408166268950),(1567,12618090910408166268998),(1569,8966090515553747280019),(1570,563016481593032760),(1574,13761568335255637671942),(1575,1139543211574493391),(1577,1630362445917470765),(1580,1117024664621359281),(1585,175930450771997),(1588,175930450812953),(1590,1085463729074946190),(1591,932356186829086859),(1592,981904030141407378),(1593,8486322025257252274310),(1594,96218408665226),(1595,96768768704678),(1596,100063880560694),(1597,1044962122311000233),(1598,114363102445743),(1601,1040428282691272873),(1607,1396179110161997846),(1618,96218408771726),(1619,114852675792886373519163437),(1622,8486470663288824971398),(1625,1040432681274695830),(1627,7158124910807975280774),(1628,13893132463),(1631,7933036814229268979851),(1632,4722614207239979999254),(1634,8486321992267675230262),(1635,1040455773166624934),(1636,69823804979453883109982342),(1637,73148498413213370851410054),(1638,2089335797133173826439968242941962),(1640,13651113095329869389879),(1641,139100435464246),(1642,1878064824006098994),(1644,1396179110161997862),(1645,125908511481958),(1646,8412692696942356586638),(1647,138553297944777),(1648,1040455770549117063),(1649,19109680895795185690677187267669344262),(1650,1044962121573064870),(1657,127008760782983),(1658,1878064273109434418),(1659,175930249437201),(1662,986406528176316550),(1663,117659959222411),(1664,824243403734728790),(1665,873799495061913738),(1666,96768768532615),(1667,1121528813870399654),(1668,13208332681419566997542),(1669,9187577558973266985127),(1671,6789226075725338370219),(1672,13577348635934797389872),(1675,911198831170329092483483123760),(1676,4722848418062922276878),(1677,8892357585203820658882),(1679,12765628834750780792858),(1682,1117024664621359272),(1683,131957033476281),(1685,1080977168656080974),(1687,1117024664621293736),(1688,9150688575523980214422),(1689,599232500181779688614419398806),(1691,986394982230483078),(1695,70428415467721786926940354),(1696,96768768655499),(1697,1089972277175812262),(1700,576949579437753854169768378502),(1701,569518312424582741825109966982),(1702,1135044011469701289),(1705,1117005969499996217),(1706,1089971726882881671),(1709,13208386729564038815782),(1710,153825742750172195952898288667683769876514),(1712,128106460790951),(1714,130303940485286),(1715,76171477306276163790143656),(1716,13208337187767973437478),(1718,9039994568394855858318),(1719,16175112368),(1721,599232500292500697545736077446),(1724,569518312424582728630970433670),(1727,9150666051479267508390),(1728,8412544060559849750675),(1730,14462490573459618586630),(1731,1121530463808970936),(1733,7158160955548516860042),(1734,58639691477378641496719494),(1735,9150675058121249792105),(1739,100615649910926),(1740,13087727702),(1742,8929309626193575076015),(1743,13355924648408021327914),(1745,284758551638698843234070356047),(1746,13651113095330339184727),(1747,120410416005259),(1749,124806650757288),(1750,74962256293718160435437736),(1751,1026919682631073959),(1753,1089984367172657233),(1757,108203325485551235583762502),(1759,13872496542763753201720),(1763,4103501831972760588003893858323376422833782818),(1765,1085481873164337325),(1766,13651108582384393183287),(1767,2028374673607142817089751238328326),(1768,539769061058762446553242501160),(1769,75264524642109965081100456),(1771,1040432681274720431),(1772,114363102224523),(1773,1040449723772100783),(1774,8486484121854260568154),(1775,16913219699),(1780,100059182391339),(1783,1035926881885814886),(1786,13651108582381641228307),(1787,1094502817254269129),(1791,1441222257086529583),(1793,16711983320),(1794,11142869348493644128270),(1795,1441290426337656880),(1799,7158165463547868733606),(1800,1950125162796302374),(1801,2434178864865948503441732438204450),(1802,828762948831068275),(1803,1010195646232350740450671951938),(1804,10847144907794660253719),(1805,74962256293718159898493070),(1806,896302744545095595916033155121),(1807,1914089222441812010),(1808,932341891634380939),(1810,824255500577259655),(1811,1950089428668399654),(1812,986402681496125579),(1814,1026919682966642856),(1816,108203104088588605979025455),(1818,175933739737144),(1820,136347495292971),(1821,113811198754843),(1822,75264598474125008059375810),(1823,69521278340602505079373966),(1825,1657386792259280913),(1826,1396207697397170198),(1827,1035948325181448397),(1830,131948911910955),(1831,8412706208291061620930),(1832,921139219441970303187357696050),(1833,10884029392041627942946),(1834,96768768688143),(1836,932341339932147846),(1837,4125806661722910743014263376384913609589063714),(1839,1812127759),(1841,14765654105),(1842,132506722099376),(1843,981883686357368922),(1844,1414189110893363247),(1847,1139544861982818365),(1848,626472924366146514227314466984),(1849,13429788193594314154028),(1850,8855473044873370263623),(1852,1010270902270517682980094640178),(1854,103916131229862),(1858,72846304009446391815987376),(1866,1040450275608486038),(1868,8412692695292820635790),(1869,69823878775441777262977166),(1870,1139540462862303349),(1871,119310837670039),(1872,1040455771018895529),(1874,8523269561548874596490),(1875,8523422700980246069387),(1876,936862535571259531),(1878,113809789468811),(1879,914327493124669579),(1880,1067478468093370536),(1884,131944684052523),(1887,12323366350190788861966),(1888,100949475365900790123339790),(1890,126458467762203),(1891,1080930438539321431),(1892,1040432681274704047),(1893,1049435481946030249),(1894,76171477306276163790168236),(1896,118209849516210),(1898,1085468127255666827),(1899,1094492919300546707),(1900,1089987120582672534),(1902,968374536943911051),(1905,111829881547431942942285874),(1906,96217603334167),(1907,166029410107406),(1908,74962293182698311858643142),(1909,5132063720829625326864846963671234),(1910,873798944769106058),(1914,109412029908202684592807978),(1916,133056410730662),(1932,73450656225275166661820566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ec270864510f9 0x83440b82990d3e 0x159c4a5878103ee 0x19c295802b175a) (w 0x9e45a385c90baa 0x2fd44be4031955a 0x5c009800d0aca 0x28cc3368b5f1b56)) (q (w 0x19c27985d50062 0x2d1c335852b15c2 0xe61cb8bce8063 0xb52027c19d0b19) (w 0x294427e854903b2 0xe741cf869f0cee 0x9e422287dd072e 0x174c22085fb09ae))) (q (q (w 0x12746f783050c02 0x153c2b385650b0e 0x14d4289880b0056 0xb5203ac04f0a6e) (w 0x279c27e85a104b6 0xe5c1ce869f0cee 0x17ec2da895b0c3a 0x110426b85130056)) (q (w 0x5c00686d90c02 0x15cc40585370026 0x23613c8038801b 0x14dc0158def001a) (w 0x1d42c881f7009e 0x174c14a85fa801b 0x2e3c1b18937060a 0x4e40408a81075e)))) (q (q (q (w 0x13c29b85351016 0x30741f14091801a 0x18043018d430676 0xa5204cc5911622) (w 0x2e4090409f8a6e 0x3745d9845d0752 0xc141c883b1013a 0x27c2fd85d30c2e)) (q (w 0x14d40e6880b0c06 0xe844b88e0500e6 0x83404880990686 0x343328601009e) (w 0xac03a859103ee 0x180c10a8a66801b 0x3448b804f0a6a 0x1d65408eac801b))) (q (q (w 0x93c301805307c5 0x13c00685d50bf6 0x13e1f08318801b 0x32029c0811c51) (w 0xe5a006c8fd0062 0xe5c4ff40918056 0xb4204fc02b0133 0x3845f540a58056)) (q (w 0xf3c00640c18016 0x21cc072845c801b 0x3ea064c3d707c2 0x17ec13c87c5072e) (w 0x135c064843a81db 0x2204301887d10ea 0xac07685b50b92 0x326018800d10f6))))) (q (q (q (q (w 0x16d41eb805f10e5 0x279c2d085a51b9a 0x220411384d7073a 0x180c300887d10ea) (w 0x324418887b1092 0xc60158031001a 0x142202fc28d0f49 0xe82076cb41068a)) (q (w 0x277c49a40f193be 0xc62079c3a10072 0xb3c30740fb8dc6 0x40666a839e81fb) (w 0x17f2083cab30741 0xe82087c5f70c1a 0x18ac07e411d948e 0xbc0f740fd8aa2))) (q (q (w 0x144c721402f83e2 0x12f42968a588267 0x96c294413992d6 0x50636580708277) (w 0xe6a083c357020d 0xd5c19141479c4e 0x65616786128323 0x7920cec3830755)) (q (w 0x1d1a0d2c1e31d72 0x1d2458241c18282 0xedc35b41c38d3e 0xac0a941e98776) (w 0x1c2115c2b1042b 0x2fa124c30d0a72 0xacc0ca424f8416 0x9462db8448832b)))) (q (q (q (w 0xb4410182070221 0xf6412a411185a6 0x17dc30b8cde84b7 0x74a141c2fb177e) (w 0xe2162cb2d08f2 0x4742a642cd83ee 0x29fc2c58eae823b 0x1fc0728cbf0ede)) (q (w 0xc0e0cc83fa859f 0xc3e09e856713b5 0x77a194c2270745 0x180c1b641df83fe) (w 0xb842a3885e8663 0x10542e2433385ba 0x1d6415981950c1e 0x834396433b872e))) (q (q (w 0x21ec771887286a3 0xd5643a888110fa 0x2dba027c30d009d 0xdb21bec977102a) (w 0x7521bfc4bb097e 0x46444f43918ad2 0x1c21d3c8a30747 0xeae29c83a98056)) (q (w 0xe9e2d183e1074d 0xede0158a6b02a5 0x16321e2c47d16c1 0x38f433643cd958e) (w 0xefc19643d9828a 0xa442e68d8687c7 0x173410e850c87cb 0x31d210ec291045e)))))) (q (q (q (q (q (w 0x5ac482800919e6 0xfde229886487d7 0x15a200ca9b0bf9 0x115402a40578012) (w 0x11140b18c768847 0xb8c17283b2885f 0xecc1c083b0888b 0x112608f8272888f)) (q (w 0x32233c5370b25 0x3ac2006c39317e6 0x11cc3bc446989e2 0x11fe17e8c0488d7) (w 0x2f72242c00b0909 0x18cc6ff449d8c5a 0x13fe00a86728987 0xf620d0c1ab0341))) (q (q (w 0x12bc05643d988a6 0x59e23e8166815b 0x1a0a03cc45300f1 0x202c58344538c62) (w 0x143e4058a908a1b 0xcba28dcb211651 0x14765c7832f91fa 0x34fa292ce0317f1)) (q (w 0x2d4058452d9642 0x3b657080ec8163 0x6a204dc1490135 0xb9c3264149824a) (w 0x14ce0458d788353 0x229bc633175d 0x18cc11c40018c5e 0x14e616f86568473)))) (q (q (q (w 0x74a2abc2df19c5 0xac16941d39642 0x108e01a84228abf 0x942271c62f09c5) (w 0x18b40ca42518c52 0x15a61488e70832b 0x19ba2bac2f51dd5 0x304c320457981be)) (q (w 0x16264ca83428b0b 0x2a4a15cc2b9194d 0x1aca2d1c1451b96 0xd0a254c4ad0952) (w 0x1f43c7416382c6 0x16f60a08ec08b53 0x40450783a71391 0x3941f8845c874f))) (q (q (w 0x172613f80988b83 0x173e63d81931905 0x174641f828111a9 0x1ebc3cf8157028d) (w 0x174e140849c828f 0x54a2ebc6a90471 0x70c46b45db8416 0x83c1a845e18f72)) (q (w 0x17ae186825486a3 0x21fa2ffc3cf1bb1 0x3643d7460d9cea 0x185e2f5831f1076) (w 0x522233c20f08cd 0xa94151804d036a 0x187613c8ed08293 0xc5c5198ea91519))))) (q (q (q (q (w 0x66c157893a862f 0x167407a419b83f2 0x163430d850c81eb 0x3b5c2f985b28a1b) (w 0x1bdc2128c1f0462 0x307c11883ff182a 0x1aa44788af887ff 0x162c29d44258736)) (q (w 0x64c10b45f3869a 0x8ac3e946278a56 0xe844ef85830c57 0x18b608785130056) (w 0x17cc2f88ddb07d5 0x2342fe43eb827a 0xac109862d07d6 0xed4270813d03ee))) (q (q (w 0x180431182ff0bb2 0x73c26983c70286 0x2f5c69743eb8396 0xd360a2813d069a) (w 0xe6c354802b02a1 0x18c60fb862d8056 0x188c1f5834d02ce 0x18ce0e581cf09a6)) (q (w 0x190641e8693119d 0x18cc2ec82950801 0x18040a2813d0286 0x188c26983eb069a) (w 0x100214ac1cb039e 0x5140a185d9011a 0xac01c408d8056 0x21ac6ae88ce8c67)))) (q (q (q (w 0x145428c85171012 0x19162c1858109ce 0x231c31f85531c2d 0x60c42d87f91182) (w 0x160c2c0864509ce 0x18cc0a9823f0c56 0x102c0b383a113be 0xac109894d011a)) (q (w 0x7dc1f5834d052a 0x180427086230366 0x72c0e784d3076a 0xa6c0b98150811b) (w 0x4f40a1839b0d52 0x39469842958056 0x59c14a804117d2 0x162c10683d3079e))) (q (q (w 0x50c0fb808d1a36 0x13843118145027a 0x72c0e784d30c02 0x236015843a8083) (w 0x2184570885d09ae 0x11142248c3a82cf 0x162c2f889d507aa 0x8d41f081670be6)) (q (w 0x214443480450bb2 0xbcc17b801905ea 0x180430184d30082 0x4f40a186230b6a) (w 0x8aa020c1cb039e 0x51418287c303ee 0x14c402084bd097e 0x14ec6d1803082cf))))))) (q (q (q (q (q (q (w 0x21a4430804510ba 0x72e28982f310a2 0xac10d88031491 0x10425d84bf094e) (w 0x8d6015839e839f 0xa561ab82bd0dd2 0x25ac1a485f3039e 0x129c25d81670396)) (q (w 0x18040a28041027a 0xac10d41cf87c2 0x129c0e787d10206 0xeb443a41cf8082) (w 0x84c1cb8c7d0e52 0x144c0fb87850056 0x14d445083490be6 0x129c30081cb12d6))) (q (q (w 0x73c0b38145027a 0x95a0e7c0410976 0x1d1a109c6ed0206 0xd5c10986c91b66) (w 0x228c46984a70726 0x84e02087d50976 0x12fc10988031101 0x231446680410976)) (q (w 0x14d42f981cf0c02 0x59c0e5896b0692 0x4f425384bb0c02 0x224a0e7c1450082) (w 0x2ecc01042139766 0x72c4b58349039e 0x129c0a2813d02ce 0x10425d8601097a)))) (q (q (q (w 0x2a7c0b3c0410e96 0x5441478d328397 0x304c1a4839b0d52 0x7dc5d98bd917b6) (w 0x25ac0e584bb027a 0x59c01581451642 0x18040a18041097a 0x5161ab83268083)) (q (w 0x25aa0a8c30d1b75 0x1f120e5c7cd0f86 0x68c43e41cf8562 0xa3e0fe822a8437) (w 0xbc2193c46d0385 0x9fc3d4434d86e2 0x234c721879087ab 0x232c77188c287d7))) (q (q (w 0x112644888d31142 0x227c44381511139 0x16c0fd4531914a 0x16e48b89690762) (w 0x2dc22c0c6bb09f5 0xb4c0dc80a10476 0x1aa408b811505a2 0x181401e40a18cb2)) (q (w 0x40c15884c4822b 0x23641868432822f 0x9bc4e288950296 0x36c01582790c3a) (w 0x8ee14687968373 0x151a137c59717f9 0x13f2168c37306f6 0x20f20bdc18302f6))))) (q (q (q (q (w 0x22c71f4373998a 0x1766015839a86f7 0x1ab22f8c78304c5 0xf746cf804d0622) (w 0xda4168833507ce 0x5143bf84d71a3e 0xe8452386c906ae 0x29ba026c0710dde)) (q (w 0x12ec2034145879e 0xf7625c84b712ee 0xea1f3c03517d5 0x3c42c1440781c2) (w 0x12de14684e281e3 0x226445a8da51111 0xe7a2f9c4eb09ca 0x29ac01c43a7874e))) (q (q (w 0xe241c18b248c3b 0xe262958c328707 0x18ae5a1860509c1 0x241c48d271d49) (w 0x19360078c330016 0xe0e26983831005 0xecc13c80890c39 0xf1c2e5836d0bf6)) (q (w 0x3c326838312ee 0x30cc27783250056 0x3041c4862b0012 0x434203408982de) (w 0x2c92060c00b0012 0x43606084d11696 0x22cc0b7c20b0455 0x167408687890f9a)))) (q (q (q (w 0x29aa044c0c10112 0x272a086c1f71c4a 0x4340a983258c06 0x43606080870056) (w 0x380c08683dd14cd 0x226060800f0112 0x3ba2060c02d143d 0x2421c410d9466)) (q (w 0xe2609f8a8e8707 0x65e28581971afd 0xe6a1eec9cb0131 0x8ec1ee44078cc6) (w 0xf763eb86090c5e 0x1ed41ab81030d31 0x82c3c644398f52 0x36bc6d58d0689df))) (q (q (w 0x1936492803c8c57 0x193451988e71665 0x25428d464f807a 0x241400583e6812b) (w 0xf9e270800b9df2 0x2ed2005c16b0015 0x1b0c1d64657876a 0x71c0e88494875b)) (q (w 0x7460308c6e838f 0x166c19dc7450675 0xadc2a483fb181e 0x19242388a470aa2) (w 0x196615980fd0736 0x127219dcc0f0675 0x19fc2bf466584f6 0x15241fd86590b36)))))) (q (q (q (q (q (w 0x11c452389df056e 0x3f420a839b0c92 0x15440ca83790566 0xadc19e8b7c856f) (w 0x123c2bf827d06f2 0x1aa423889df0df6 0xacc07e84150736 0x8215bc551032a)) (q (w 0xd1c12a8883031a 0x1b8c36585450b32 0x7c18042558b2e 0xd7c1f4863b065a) (w 0x169457e84870156 0xcfc28b88c704aa 0x21ac40486b70672 0x1c437186cb1172))) (q (q (w 0xe7c5078471148e 0x3f420a857300ca 0x69c2a881950566 0x149a00fc6d70d82) (w 0x7c1778bc509ae 0x6542388a470af6 0x1942a8833b181e 0x202410281350ae6)) (q (w 0x220a00fc8b90412 0x7c21581e9132a 0x165c1138a3909c2 0x303c19d83430332) (w 0xadc0fb81ff0cb2 0x192445c886b1012 0x10542b980650736 0x15440ca82b301fa)))) (q (q (q (w 0xe6c3548665119e 0x8200fc57300ca 0x23644df8433061a 0x9e40dc89c50176) (w 0x231c36a80db0132 0x52c0b5816900fe 0x233c01581ef03e2 0x7dc4ca8883053e)) (q (w 0x97a032ca310332 0x7dc0f7814b0f06 0x1941cd86911086 0x28c40cc802b02a6) (w 0x14a2032c29f0542 0x183c0a580a90a82 0x3b242e28e0f118a 0x18fc41387130e8a))) (q (q (w 0x21043c8820303fa 0xa24146828504fe 0x12c41618af904f2 0x21a445a88050faa) (w 0xe6c32486a903ee 0xe7c4c883a1121a 0x2ae3da852311b6 0x16d446c83a50b21)) (q (w 0x184413c828d0a9e 0x2ac04c89910c26 0x1ed40fb8523073e 0x234c46d87d50586) (w 0x1ae2055c7910416 0x176205dc08500fe 0x7a624e81b98d52 0x7f412ac9d102a5))))) (q (q (q (q (w 0xa7e413802b0f22 0x236a150c1e70c95 0x2ac16942b7818a 0x23341cd86a90a46) (w 0x1f5446d82bb0a46 0xb0e30188a28157 0x3b2a177c9d10989 0xac177433b827a)) (q (w 0xcf66c7858285df 0xcfe336852b01d9 0x1a1a1afc247131d 0x19721bcc3b300c2) (w 0xa343da43a58a56 0x236423c8aac88e3 0xac01c827908e2 0x189a01cc1f71126))) (q (q (w 0x1dbc0c6847902ce 0x189c29f447189c2 0x121e301804117b6 0x121e243847918b1) (w 0x123e23c846f11b1 0x123c02083890881 0x173c243894d1082 0x1f5408182ef0332)) (q (w 0xadc27086031146 0x224c14f81f70072 0xade01583a08073 0x110655b83898d92) (w 0x36cc55b448790b2 0x236431783a10d92 0xc744b5848708f2 0x1dbc2848881060e)))) (q (q (q (w 0x228c2708869116e 0x233446988930c06 0x12c623c8d24891f 0xc1c22c8bb11765) (w 0x228c4668881090e 0x21a43018bdb12d6 0xe419d84b1116e 0x121e449848f053e)) (q (w 0xc840fd81d11c41 0x123c19d84b1090e 0x1384670889310d2 0x1f520e8c039053e) (w 0x7ee0cc82ef0206 0x2d40fd80bb03e1 0x180c451845f08b2 0x2ee01c829f1126))) (q (q (w 0xed405d83070881 0x233453384d31102 0xe409c86031146 0x2ee0e888b710d2) (w 0x2ec54984d1136d 0x224c43488b703a2 0x172201cc0ab0072 0x399407640bb8056)) (q (w 0x1ed209cc52b15fe 0x3643da41d184fe 0x52c1cd869104c6 0x7460e8802b0072) (w 0x7cc042808b1209 0xe4218829f03a2 0x24bc00541d189c2 0xa7c0e8884102d6)))))))) (q (q (q (q (q (q (q (w 0x2e27080390862 0xac00581f704a9 0xe64e880988017 0x74601587b504fe) (w 0x231445187470425 0x274454b41f18016 0xf3c1cb869f0b22 0x2a4c02a41fb8056)) (q (w 0x186c401838314ce 0x84e2b283cf0c06 0x70e23181c30f69 0x21a445b821303f5) (w 0x744420829f0016 0x236425b87b483f7 0x21a445b8a9b0427 0xbbe231800b118a))) (q (q (w 0x118c00582131189 0x84e0fd88d309a6 0x22426f870f0a65 0xbbc17c8213165a) (w 0x744420829f09a6 0x84e00581fb11a6 0x11ec401809d0505 0x151412b409d8112)) (q (w 0xc1c59b8103022e 0x1c437788cd1006 0xac462839d0cee 0x236445187d5094e) (w 0x7ec46982ef013a 0x21a44b584bf0976 0x7444208213116e 0x284152409d8016)))) (q (q (q (w 0x22d44e88103022e 0x744015839b0c92 0xdf419e40a18faa 0x2741da87910416) (w 0x7ec46983970e52 0xac0058869116e 0x7ee0158254813b 0x7ee0fd820b0f21)) (q (w 0x224c1838a9316f1 0x180c4518747156e 0x1b2c0fd88d307a2 0x21a445b88cd00e2) (w 0x22040e888410056 0xed400588c5013a 0xe6015803883a3 0x2c462851507d5))) (q (q (w 0x7ee2b9809d1102 0x11e444987470585 0x2c462809d1102 0xd240f8400b919a) (w 0x134c2fe896b0976 0x23641e288cd0016 0x22dc01c827903f6 0xe5c39481d110d2)) (q (w 0x220401580710d96 0x129c0504039813a 0x28630184d31146 0x1c436581d10016) (w 0x1594287400b8056 0x70c050407185f2 0xe4469800b11b2 0x2e015839703a2))))) (q (q (q (q (w 0x36ca01cc1d10141 0x39ba005c00b013a 0x16442c68a970bde 0x21a445b8a9b0aca) (w 0xac1cb869f03a2 0x27600588d30072 0xe5c0e881c311b1 0x2c46980390056)) (q (w 0x2c266809c8017 0xacc04c400b8072 0x2e00580aa8073 0xf8a04eca9f035d) (w 0x8bc1a840a1875a 0x1692055cdd71d92 0x18d4355822307be 0x158c5ca87210e46))) (q (q (w 0x6f40c085770387 0x126419c804b0046 0xe6c33e8d5b03ca 0xe7c50783a1121a) (w 0x8e26b811d06ee 0xffc1a183830f35 0xcd44eb878303b2 0x5fc0da81350d66)) (q (w 0x15fc2a582410b7e 0x154421f84e30856 0x1eac3d087990a2a 0xe5c394837108c6) (w 0x18a41d08a47121a 0xd4c23c87b70f62 0x1e8c54987a506c6 0x143c3d9404b8f5a)))) (q (q (q (w 0x11dc23c83850096 0x1e8c3d289771526 0x1ee43d784730f5a 0x22c160404b8c02) (w 0x1e944bb83af00e6 0x19f423987ad0f46 0x18043dc86290736 0x12e02584790f6e)) (q (w 0xe844868731166d 0x1e8c3d289770c5e 0x11e43db84730f5a 0x8fc0db876083a3) (w 0x291c2f3860f0a92 0xe8420687490eb2 0x3114128843b072e 0x1ee42a785b70c52))) (q (q (w 0x1e843cc85750a1e 0x135c3db83710f5a 0x7641b241b78f5e 0x52c19a864503ee) (w 0x2cdc2a381990376 0x291c2c0811d09fa 0x16e41a98729121a 0x7441cb83a10b76)) (q (w 0x1ecc3178515087e 0x12c00584d7036e 0x118c21887ab0f5e 0xdc423c87b708ee) (w 0x1e8c3d289771526 0x12e3d884730f5a 0x7dc1a1802b080d 0x3a1461d81eb01be)))))) (q (q (q (q (q (w 0x16c40c68cc70f36 0xd8c23c859709c2 0x25a41b08e9b00e6 0x1e9423989770096) (w 0x6363d687a31526 0x3a1430080c50f71 0x25a41b0818d0016 0x1e9423989770096)) (q (w 0x3163d687a31526 0x2bf40dbc6010f71 0x3143d989f509aa 0x1ec423c83a1148e) (w 0x12c4b483530642 0x1e8c3d2847312ee 0x12e0c6800b0f5a 0x12c3db8629036d))) (q (q (w 0x12e23c818d0016 0x144c3d9854f0799 0x1eb42f380fd0c1e 0x181400540c58f46) (w 0x118c06285b7031b 0x1d2423c87b708e6 0xacc3d883970eb2 0x74630187b8818b)) (q (w 0x18a40e840c5818a 0x31623c87b7018a 0xe8418386c9156d 0x15cc31783bf122a) (w 0x179c1558e9c83a3 0x16340fb851305a6 0x79656385650b22 0x7943d981d10ee5)))) (q (q (q (w 0xe6c1cb86a90e92 0x2a4c231860109c2 0x1ea423c87b708e6 0x25ac3d8804b018a) (w 0xac23b87ad0f46 0x68c056879683a3 0x95a056c7b10096 0x12bc1f681030d36)) (q (w 0xd5c3cb81e58566 0x1ec402580c50f52 0x1edc0e887b90c52 0x1e8c2398ac708f2) (w 0xaec22541f18f5a 0x15441f6879683f7 0x1ee431481f10f66 0x3143d4835703a2))) (q (q (w 0x12c3d884790f6e 0x9042df8dc6818b 0x141c21f83bb0e52 0x1e642a8842b072e) (w 0xdc423187ab0f42 0x1ec43d687a31526 0x1edc28a862f0096 0x6dc06287af08f2)) (q (w 0x155462941b78f66 0x2cdc18586b70c7e 0x9040bd85b9148e 0x141c21f83a10cee) (w 0x6dc00584d7073a 0x1e643d9862f0a2a 0xdc423187ab0f42 0x1ec43d687a31526))))) (q (q (q (q (w 0x1edc06287af0096 0x1034308404b88f2 0x168411087610566 0x1d644f385e70572) (w 0xe5c1ce843b0e92 0x1c43dc86290b6e 0x1e843cc800b09ae 0x5ee3db87af06e2)) (q (w 0x168c6b3833b0b25 0x2ffc05681f70686 0xe6c35486050f52 0x5ec3db87b90c52) (w 0x3140258473158e 0x1eb43d18a930f62 0x2a4c038846308f2 0x12c5638479018a))) (q (q (w 0x12e3d687a308e6 0x1272056c1fd0ee5 0xe6c354817b8f06 0x6de3db87b90c52) (w 0x134c68d83f10129 0xc5c3cd41d194ce 0xbec18b41f19886 0x2cc42e084c08427)) (q (w 0x1e6c109850f154a 0x191c3d187ad183e 0x6de1e781b70096 0x1edc0db844b0015) (w 0x6de25387b90566 0xf40fb8df70b29 0x112c2a7800b02a6 0x6dc0e983d3032a)))) (q (q (q (w 0x18a402587ad094e 0xf63dc82b30f6e 0xa1c26b85610c1d 0x81c21d84ab0eb2) (w 0x112c0a980990406 0xf5c3d485b7072e 0x2541f7800b0ee6 0x299c2698d1b03a2)) (q (w 0x1edc31482b3007a 0x12c3d187ad0f32 0xf63d787b90ae6 0xac0d482790071) (w 0x1eb459683d1012a 0xe601e87b90096 0xe40e9811517f9 0xe601e804b0f5a))) (q (q (w 0x1eb417d81f117f9 0x1a43cd40958f46 0xc1460583af0102 0xf3c0258917012a) (w 0xf43d680390f46 0x2cc37b80f680d3 0x10742148af70bf6 0x12c01c8a6700d2)) (q (w 0x10a42124069807a 0x2ce025802b14ce 0x1e7425085850f3d 0x7dc1d780731516) (w 0x2cc18280cb1816 0x25407a879700d2 0x299c1e789170056 0x1eb43d7803d0072))))))) (q (q (q (q (q (q (w 0xe63dc804b0f46 0xf61e7832100b5 0x2eca02dc8df0c9d 0x116420e805b084e) (w 0x153c128405b89a6 0x2560fb8b9680d3 0x1edc04a80690b21 0x1ea4326800b17f6)) (q (w 0x16c18e8aa50f2e 0x1ee43d684d3094e 0x16e3d1804b0072 0x1edc3dc84af03f5) (w 0x2ada034c7970016 0x12bc4f740958282 0x16d401587b90f2e 0x1a45568b4704f2))) (q (q (w 0x18aa034c04b0072 0x94c1358be90342 0x2ab45a38d071676 0x5ea059c45d0a56) (w 0x2cc1cd86a901ca 0xf440588b230f36 0xf4c552845d007a 0x1a43d483ef09c2)) (q (w 0xe43d1805b158e 0x18a43dc87ad0096 0x2c43cd80b30f6e 0xf4401e87b909c2) (w 0x2c8c22e83d3154a 0x2b1c03487a907de 0x12c3d687a300b6 0x2543d440698072)))) (q (q (q (w 0x18a43d287b10c0a 0xfc43db8459060e 0xed45638069156a 0x1ee401c803d00b6) (w 0xe602587a30f5a 0xd24286405b8c02 0x16c563896b1766 0x1eb40258d1b0976)) (q (w 0xe2034c0390f46 0xbec28d40b18c06 0xe403484bd14ce 0x6ec0e140b38096) (w 0x12b402484530a8e 0x279c523830b0622 0x2543bf8d190d52 0x4741cd839d0742))) (q (q (w 0x2f52024c35709ae 0x279c18584a90e86 0xe7404a877f0092 0x1ec426b80b307ae) (w 0x1e5c01580b10f52 0x134c3d283b50ee6 0x1a420584bd14ce 0x1eac3d087990f5e)) (q (w 0x12c01c86090ae6 0x1e7a024c05b0016 0x33c072814b0be2 0xc1c348845f0a22) (w 0xac04a84e10736 0x25ac68d866b0f62 0x1eb401c848317b6 0x12401e87a500b6))))) (q (q (q (q (w 0xed43d487a30096 0x1eb45ed896b09a6 0x12402580390f46 0x1e5a01cc05b0162) (w 0xe43d9877302de 0xf610587728073 0x12601587830131 0x2a025c2b3018d)) (q (w 0x764151405b8c02 0xfea034c22719b2 0x12ec0e24095844e 0x1ea423688a48133) (w 0x2c6180831907c2 0x2122059c3cf075d 0x31e17182e51576 0x14f417d83490219))) (q (q (w 0xbcc23c851a8197 0x88415240f785ce 0x3464452410d856a 0x235208ac02b119e) (w 0x12fc04c414191d6 0x4de01581368133 0x522078c02b01e1 0x5260bf822704f6)) (q (w 0x21fa077c0ef0fd9 0x8bc00541538b52 0x6a62e6800a832b 0x13820dbc5b30015) (w 0x16b400541bb8b2e 0x7162d7800a8387 0xb520e9c5a70015 0xac16b41d98056)))) (q (q (q (w 0x84e01585ec83e3 0x17a2111c02b0bcd 0xfc4005422f8056 0x9061fa800a847f) (w 0x1012128c3f90015 0x165c20442558b2e 0xa0e015857c84af 0x183a14fc02b0afd)) (q (w 0xac30842a58056 0xae62e5800a856b 0x160a118c2310015 0x165c56442c18056) (w 0xb4e015838e8587 0x2a16ac02b0739 0xac1e042d7938a 0xbee2cb8bec85df))) (q (q (w 0x1a12188c5970695 0x165c23d43178056 0xc760158c688633 0x332a19ccc250015) (w 0x165c5f5433d8b2e 0xd2e0158cc08693 0x14921a8c02b18c5 0xac21943618b2e)) (q (w 0xdde2cb8d6c86cb 0x11321c7c5971b39 0xac24643978056 0xe7601584188737) (w 0x124a1cfc59717e1 0xac24c43a18056 0xa660158298875b 0x13721ddc02b0989)))))) (q (q (q (q (q (w 0xac48543c18056 0x5ce2cb8172879b 0x219a1e9c02b09d9 0x165c15f43df8b2e) (w 0xfae0158412857f 0x3b621f6c02b0d4d 0x3c6400543f18b2e 0xfe62cb8d7287eb)) (q (w 0x892202c5970db5 0x165c30342258b2e 0x102601585aa880f 0x198a205c5970ca5) (w 0xac0a6440d8056 0x1ae2cb806a829b 0xca2209c02b0fed 0xac48e43298056))) (q (q (w 0x3ce01580f28833 0x922088c02b0221 0xac08e42498056 0x41e0158106823b) (w 0x2a0e0c02b0381 0x165c1aa43e587ca 0xf661ec800a86ab 0x40220ec5971869)) (q (w 0xac2de41018056 0x87610e800a884b 0x1122214cc150015 0xac08b442b8b2e) (w 0x10ce01585da822f 0x19e20a3c02b028d 0xffc005443b8056 0x10fe015864087ff)))) (q (q (q (w 0x802166c02b0599 0xac30e42018056 0x136015804c8893 0xe9e2cb802b074d) (w 0x3552225c5970be5 0x165c21c444d8b2e 0xf9e2cb83e68873 0x282238c59708e1)) (q (w 0x2ac00540a18056 0x8e01580228157 0x2a0f2c02b03c9 0xac025400b83a2) (w 0x12e11587d68057 0x228444f81a303bd 0x11ce13c863283a3 0x246223bc2b1013d))) (q (q (w 0x256416a447b8116 0x11462898450890f 0xea2246c0910eb1 0x1f82066c4af019a) (w 0xe6c153448f95d6 0xe6e08184af0576 0x3362249c551020d 0x266c0954499890e)) (q (w 0x2652250c96f133a 0x22c53f8e5900c2 0x12b61668d408957 0x266c067848704c5) (w 0x52c31981f709fe 0x12ac1678470890f 0x2427a8cdb1d4e 0x121c25642cf8022))))) (q (q (q (q (w 0x11c413f803888e3 0x3740c3827f0f36 0x61c11382d2830f 0xbbc3df4187819e) (w 0x20c2238c10b106a 0x5ac1f34487820e 0xadc26b8e1e87cf 0x12be43d887d095b)) (q (w 0x291c0838ddd0a91 0x12c60cc854f056e 0xfec159859b0549 0x291c2a484d71192) (w 0x180c04882b70eb2 0x12bc0cc854f0962 0x13a258c54f0332 0x95225bc89f1dca))) (q (q (w 0x15c44fd84a505fe 0x17400881c90c06 0x6b401084b7097b 0x1b8c0e481af00ba) (w 0x3b7441e44b78752 0x180c46883fb044e 0x7240d7805d035a 0x66425788c1096e)) (q (w 0x12fe25889430a9e 0x20f43d8827f191d 0x12fc1fc80cf1dba 0x1742ec8691096e) (w 0x6bc0d680090022 0x153c25784b11182 0x12be4a181c90332 0x266c76e81871079)))) (q (q (q (w 0x190c6d641878376 0xd2422a84690b0e 0x253434a840503e6 0x16400881bb02d6) (w 0x12ba258c1c9035a 0x7240d6805d030e 0xf9c67f899a830f 0x6b402e84af030e)) (q (w 0x19f42ec41878392 0x7240c381ae87cf 0x341c0f383a4830f 0x25604a8842896f) (w 0xacc04887590549 0xa86150850a897f 0x25604a85b7097d 0x23741138e110bb1))) (q (q (w 0x35040a58095108a 0x12c425b82a10b0e 0x153c6ef856d097a 0x12bc0dd89430332) (w 0x142a04ac1c9035a 0x3362258cd650b0e 0x20d434884bd8502 0x41c25fc5d9114a)) (q (w 0x20c46a984988983 0x6642a784998982 0x52c04a8603030e 0x6b40dd84b102d6) (w 0x3b2260c4af0392 0x14ac57f8b4717e6 0x159425881e70982 0x5425781bb09e2))))))))) (q (q (q (q (q (q (q (q (w 0x25430a81c9035a 0x89c772826483cf 0x130424388348983 0x52c0b585d90d22) (w 0x61c25781990a9e 0x180c0e481ad00ba 0x11cc2fd44c1812a 0x24140fb899b08aa)) (q (w 0x6ec2608d650a22 0x6b402e8009095e 0x17604a86150392 0x386c0a5816b0931) (w 0x6642a781e700ba 0x1640c384af0376 0x25430181c9035a 0x17608388a480b3))) (q (q (w 0x1660e48059035d 0x161c4e08e9f09a5 0x2560b5898f1aca 0x15b404a82cd1acd) (w 0x15c412389fb0716 0x6b4489846900b6 0x25614b80590392 0x11a46b381951a1d)) (q (w 0x6bc2788ed50156 0x72402d856d035a 0x6560fb8ecc830f 0x820f3c8a70df6) (w 0x118c067824788be 0x1bf4109826308ca 0x136c289814b1ac2 0x79c27a82a10962)))) (q (q (q (w 0x1a44523854909aa 0x176415b869f0e92 0x226444f88350122 0x6b40cc854f109e) (w 0x7244fd83710ada 0x2540c3818d00b6 0x121c41e41e780b2 0x33c20181b6852f)) (q (w 0xa5c12f82630432 0x84c34885b508c6 0x440c685d9045e 0x35040a58d610a0a) (w 0x6642a785130b0e 0xbfc0d7856d035a 0x61c0e4805b13f6 0x1d240f38059012a))) (q (q (w 0x41c37d8884812b 0x192c0fb81079c0e 0x6642a7869f012a 0x1640e4805b0ada) (w 0x41a04ac09103ce 0x2542ec86a9032a 0x6b40cc854f03ce 0x16402d81c90ada)) (q (w 0x153c1408296812b 0x25413c81870332 0xa0441a419580b2 0x25413c8187032a) (w 0x233a04ac059031a 0x153c04a888300ba 0x17602c818d0332 0x2561f286f70439))))) (q (q (q (q (w 0x7dc13c81b9020d 0x11a40d483a51b0e 0x27ec1c581ad08ce 0x16c0e4856d00ba) (w 0x61e2a7819900b2 0x7dc2c38bef020d 0x5d42ec8d650d52 0x240cc854f030e)) (q (w 0x11a404a81a9035e 0x27ec1c581ad08ce 0x72402d856d00ba 0x7c2083c059031a) (w 0xacc0fb858717de 0x135425b81751aca 0xadc3548a470a92 0x41c44f88a70bb2))) (q (q (w 0x119c23481a9012a 0x15b4004838b00ba 0x16c0d781ad13f6 0x6642a78059031a) (w 0xd943e740598392 0x17fc0d7405d8fa2 0x612083c0590392 0x164083856f0716)) (q (w 0x90c08041078392 0x176432482211cd2 0x89c14082d28203 0x180c02d88a5106a) (w 0x10d422c8020830b 0x3744145821308c6 0xe8c2d285b907ae 0x385413882370432)))) (q (q (q (w 0x180c44f805b09ae 0xcd40a58473060e 0x154c59b8d5b0582 0x345c26b85150aaa) (w 0x7dc2058dad113a 0x277c450889f0376 0x8d450782b7121a 0x16c45282d511ea)) (q (w 0x2740f741878c06 0x363204ec26b1a82 0x14546ad814b1a82 0x341404e8ec9113a) (w 0x228444f8851030e 0x16c45282b7121a 0x27606781850c06 0x11c26b8df51999))) (q (q (w 0x8646bf843b113a 0x385413882ad027e 0x213c0dd819b1276 0x52c11a8a0f1132) (w 0x6140ff81e103a2 0xd0c0d188a1019e 0x176433e889f013a 0x3742023c60300b6)) (q (w 0x154c59b83350b72 0x135c000814f1b7e 0x227468b82af055a 0x11c13c8197026e) (w 0xd0c0e881ff0296 0x228444f81bb013a 0x277c2ec867d0d52 0xb5447a82b7121a)))))) (q (q (q (q (q (w 0x6301805b114a 0x10f42d28a9d0309 0xc1c22f8021086a 0x135c2718b3708c6) (w 0x227c0dd8197113a 0x283c15b890d1142 0x180c02d88a5046a 0x356a023c2790002)) (q (w 0x36b444e809d8a2a 0x336441a81d10686 0x9e4023814b0316 0x19f4450889f0376) (w 0xadc48685d90d22 0x11e301805b114a 0x52c0b581d10685 0x4dc25e8834826f))) (q (q (w 0x227c0a5809d113a 0x1764348867d1142 0x16c45282b7121a 0x9d425f41878c06) (w 0x16c0238001030e 0xc1c123418b8c06 0x2cdc2d28463086e 0x65602d84d709c6)) (q (w 0xabc0ff8c110299 0x16ec21d8e690146 0x64c19d822f0686 0x35fc28581770a26) (w 0x9412e8195113a 0x20d40c282270316 0x4023818704ea 0x19244868a0f11ea)))) (q (q (q (w 0x176415b823505aa 0x213c02d81bb114a 0x228444f88990fe6 0xab432d40018c06) (w 0x6cc0cc86690546 0x5e463b81ef02be 0x89c44c87f303ee 0x13d402d85d90c92)) (q (w 0x11e30183430296 0x4844b680a10f09 0xc1c06780f91cbe 0x171a050c6031142) (w 0x103c12180a7189a 0x15040d385a10b4a 0xa7c05083290782 0x14442898201008e))) (q (q (w 0x9840a580250a16 0x213c0dd860919b2 0x177c450889f0fe6 0x176434882270002) (w 0x8d450782b713be 0xf52023c60300b6 0xcea023c0470c06 0x14ec1a180a18326)) (q (w 0x17ec289834f1c62 0x2434000889f0bf2 0x22741d185b5056e 0x8d45078227008e) (w 0x82051c05b0c06 0x144c32884fb0886 0x1184010414d819e 0x33c1eb83070886))))) (q (q (q (q (w 0x2fcc1a686d282bf 0x1ea20bbc02107d2 0x13ec28b817701b2 0x244c0a685f702be) (w 0x9844f880a70686 0x103c051827919b2 0x135c1d185a50b6a 0x24345078047113a)) (q (w 0x176415b82350d22 0x226c02d8259044e 0x227c4288899109e 0x11e00086031142) (w 0x76418e8c0f1cf1 0x16d42fc82790f52 0x22643f986090746 0x227c02d84d70bbe))) (q (q (w 0x387404f40a38c06 0x53615b8a4703b2 0xdc401083db0d65 0x6cc09a840108f2) (w 0x7441a182bf1cce 0x38542da814b011a 0x53413c85fd0bf2 0x145c60080a30442)) (q (w 0x213c44d85130a32 0x228442888990fe6 0x135c02388350002 0x19f4048869f113e) (w 0x16c11a8a0f0bb2 0x4fc2b440a38c06 0x8040bc8dce829b 0x1ea40d9831d03b2)))) (q (q (q (w 0x385413c82931cce 0x13ec0a58029029a 0x1a7c48680a31ab6 0x13d404884d7056e) (w 0x227c44c87f300b6 0x11c41a80011142 0xac43e440a38c06 0x57e13c8603013e)) (q (w 0x11c41a83e7026d 0x5de30180a3113a 0x118c22a83ab0041 0x385418380cf0c86) (w 0x57c0bb851104ea 0x11c41a80a3113a 0x16c0dd86030002 0x28e37183a8808f))) (q (q (w 0x6ec2888307187e 0x11c010805b08c6 0xd3c050853a82bf 0xe9c11383728143) (w 0x16d42ea8e15011a 0x5de02d83e10c06 0xea437183e10c2d 0x1cc4fc418588c6)) (q (w 0xd540ff8e0501e2 0xdcc113842b030a 0x19f416a89e70c06 0x1b8c61f83070bb2) (w 0x118c02d80470752 0xd7466641858042 0x1a041d08555030f 0x37a411482211ab6))))))) (q (q (q (q (q (q (w 0x169441e883f1076 0x19dc1f081851b9a 0x1b8c1ef82b7148e 0x112c23180470752) (w 0x16c01082d513ce 0xd0c09f8e150c06 0x144c1a780a10a76 0x11c0af81770bf2)) (q (w 0x51a050c05b0042 0xc7c13c822701b2 0x118c02d83a90dc6 0x8a40c3413f8686) (w 0x1a0477183a10aaa 0xdcc6f481011ab6 0x4fc41e883f1076 0xadc523867707c2))) (q (q (w 0x11c1d486e307be 0xb544f3844b08c6 0xd0c301805b0042 0x1a0427b8022828f) (w 0x1f7c41d83731bd2 0x291c304813f107a 0x51c1a1805b056e 0xb544f3844b07be)) (q (w 0xea43718c3f0c06 0x118c02d804707c2 0x13e43d740238042 0x9e46e680d919b2) (w 0x30fc16a89e712b2 0xf841d486e3063e 0x4fe010846300b6 0x180c4a8837906f5)))) (q (q (q (w 0x20ec18b883103ae 0xea43718c3f060e 0x11c011813f00b6 0x762011c02108c6) (w 0x21f209fc78b0416 0x4fc26b8317133e 0x8642d28349016e 0xf8418f80cf04ee)) (q (w 0x8041a1413f80b6 0x9dc10c842b027e 0x1aa418f80cf0046 0xb542ec86e313ce) (w 0xf8423186030752 0x142c13c80470042 0x16c0dd80a11a4e 0x89c21d402388f2))) (q (q (w 0x4fe3c18c448143 0x1efc15884790091 0x3ac04781128093 0x40c209831d0512) (w 0x20b43ef88370562 0x9c04886550d3e 0x1e7c06987bf187e 0x20d41d486e3187a)) (q (w 0x1dec024861908c6 0x114428440278c06 0x20c4124883b16be 0x2a6c2318b4b0702) (w 0x20c2047c839105e 0x7455c85570612 0xa9c3f08343034e 0x3e42388109012e))))) (q (q (q (q (w 0xc1c3ef8837094a 0x1efc15d883d07ae 0x741c2808e803b 0x2a6c1b884b90376) (w 0x1d64394882f1072 0x176432486ef0122 0x1b8c61e8835063e 0x118c1d583070752)) (q (w 0x12430c8027108a 0xdcc0ae8528803b 0x2bfc333870d1076 0x20fc31c865b07a2) (w 0x81c0fe8203050a 0xdbc57c81f70416 0x1efc3ef88370ef6 0xb5433b80910d3e))) (q (q (w 0x2a6c3cf80d70bbe 0x21144178839003a 0x760248619004e 0x9c422813f1085) (w 0x30f200ec01d08c6 0x7a442240278146 0x1a844c882a48093 0x19603282a2811f)) (q (w 0x188a04bc2810149 0x8346e940a38396 0x782069c13d1296 0x11dc3e240d783fa) (w 0x44e12c863081d7 0xc1c19681dd0c59 0xadc364814b0a22 0x9643c181bb19b2)))) (q (q (q (w 0x4fe1da85d90d22 0x164409f83cf01d5 0x16c2b38113061e 0x2972089c2590f06) (w 0x1f4408184130562 0x6ac710413f913e 0x40c15883c0828f 0x16c301889f0fa2)) (q (w 0xac46cf87c882bf 0x291c76282a309ae 0x176415b83290c92 0x26cc3114177844e) (w 0x6640bb80310bde 0x180c09e802f038e 0x16c0dd811301a6 0x163c2c8815f04b2))) (q (q (w 0x19dc71841778ace 0xd0c05082d51d8a 0x180c2c7851302ee 0x16c0dd811301a6) (w 0x5de0af82590ace 0x68c76281570759 0x7dc10683430142 0x44c069860302ee)) (q (w 0x9642b3805b0376 0x4ec72840d382be 0x197c31f87410e26 0x2292089c27b04fa) (w 0x97a09dc7d70206 0x12720afc2611c32 0x279c16a417784f2 0x61e0678300830b)))))) (q (q (q (q (q (w 0x18aa0c5c2af1cb5 0x8345568b4704a6 0x19c0874193841e 0x3ee07d83a880cf) (w 0x43e35487590055 0x12b20cac48d14e5 0x28c45f41978aa2 0xbf415582b30562)) (q (w 0x1e22051c4f109e6 0x8520cdc0a30866 0x22cc6b781a783ee 0x27a051c0a30336) (w 0x39c226419b84f2 0x6a6146809e81cf 0x6ec1ac82410609 0x144417380c1088e))) (q (q (w 0x36b2016c0a3005a 0x29ac2af41ad880a 0x6e61b683b28367 0x377a0e3c37903e9) (w 0x1840dd8c73059e 0x115c1f78cb71572 0xb9c4bb80b501c6 0x31d20e4c0a30116)) (q (w 0x22c0748cff0066 0x1a1a0e4c0b50392 0x9040748cff006a 0x2d404581c9047e) (w 0x72605182e712ee 0xf1c08f8cff0371 0xb9c4bb8241047e 0x2d407480350146)))) (q (q (q (w 0x28c1738977047e 0x72e06a862c8373 0x6ec05a80e91992 0xcc01681ca83a3) (w 0x38c05a8257006a 0x107c1e783cb03a2 0xb9c4bb841b028a 0x28c0dc81c90686)) (q (w 0xce05a80e8805b 0xb422b811f0761 0x38c060803281c7 0x125c4ab402d805a) (w 0xb407280b509a6 0x106c12a818c8067 0x39405a803318e2 0x272c1db4033805a))) (q (q (w 0xeda071c25700b6 0x38e1e780e3064a 0x7cc0a3816b0105 0x852041c1f7089e) (w 0xd9c12b805b1396 0x3a61738cb70c6e 0x85c70d840b0385 0x5ac0d581f31562)) (q (w 0x32dc04180e91386 0xf3c20d811f01c6 0x384072803312ee 0x28c05a82e7005a) (w 0xce6398342805b 0xc12041c6f7036d 0x28c4b540b58146 0x3a6051897681c7))))) (q (q (q (q (w 0x2b1a0a2c0a31229 0x28c74c41b98146 0x7260518a9a8387 0x4a00bc0a3002d) (w 0x28c47640138146 0x7460518bf28397 0x24620f0c0a31529 0x28c66e41e78146)) (q (w 0x83e0518d1a83d3 0x2962109c0a31465 0x28c6c0421d8146 0x8de0518ea6845f) (w 0x15d2120c0a3084d 0x28c1fa42438146 0x94e0518b4a848f 0x26a12ac0a31549))) (q (q (w 0x28c716409b8146 0x97605182c484af 0x36ba12fc0a3085d 0x28c1be42618146) (w 0x36051800c84c7 0x100207ac0a301e9 0x28c31542778146 0xa5e0518e4e8513)) (q (w 0x32a005c0a30015 0x28c05540cb8146 0x26605180988157 0x64a150c0a308f5) (w 0x105470940a38146 0x3f40ca809f042a 0x64e220884681fb 0xb741a181a30239)))) (q (q (q (w 0xb474a419585c2 0x37425542a796ba 0x39541b440dd8542 0xea408e86cb0332) (w 0xb1617082dd05b6 0x153c2378b5f10d5 0xd1c19982cd876a 0xea411a86cb14a2)) (q (w 0xb140fb82dd05b6 0xccc0ed82cc858b 0x1b2c5288369068e 0xb6c1d48235023a) (w 0xb141a182e105ba 0x3643d041db908e 0x5b469b884e858b 0xb7407c8ca50646))) (q (q (w 0x29c20b6c2df05b2 0x33fc3d08c7504fe 0x1a44374816d133e 0xb1426486e50dba) (w 0x76c0ca82590116 0x52c1a5416d8862 0x162c0678ce50f42 0x3741508c7d03ee)) (q (w 0x5b4425832103c2 0x28fa06ec1db032a 0x217a0b6c2df05c2 0x38ec19140dd81ba) (w 0x5b60c2816c83b7 0x61616f82dd03b5 0x1e820edc90d056d 0x195c2a341e184fe)))))))) (q (q (q (q (q (q (w 0x1b2452384fb068e 0xb6c16a82b70cee 0x762150c2e105ba 0x7dc2ec86a903c2) (w 0x19dc27d85130b1e 0x151c2a782db05aa 0x217c17082b7148e 0x37616e80dd10b6)) (q (w 0x291c57e805b10dd 0x11e415341e1856e 0x1bbc0678184858b 0xb7c16d83a901f6) (w 0xb3608187c081f7 0xb3e16f82dd0646 0xb740b681e110bd 0x37606e886305c2))) (q (q (w 0x1b241a383bf0ef9 0x2bf42eb871e82db 0x26604c84d283c3 0x1f020cac19510bd) (w 0x242437389910736 0x7dc0f8869f0d42 0x5ac055804304f2 0x37441682b3032a)) (q (w 0x217c0c6884f10de 0xb6c1e781928087 0xed442f818d109e 0x211a021c05b0086) (w 0x118c25382a114ce 0x1b8c377825b057a 0xbb416e82db0752 0x1400187e310a6)))) (q (q (q (w 0x213c42f82eb05be 0x10c42d884b031a 0x1bc4373810e800b 0x11e400584a7057a) (w 0x213c16f82d905ba 0x21bc0028043031a 0x6a43d0400580b6 0x16c437800b8566)) (q (w 0x652002c00510d6 0x212c0c6884f01f6 0x2044234043908e 0xc8c07c89368103) (w 0x1534040871d0dde 0x217c1ff81a30d3a 0x213c16f82e105ba 0x20b40448043031a))) (q (q (w 0xfb2040c84701ba 0x3e437787c10562 0x213c0728edd030a 0x20b40218847031a) (w 0x20440980fb81ba 0x20b404483ff0d3a 0x206021884701ba 0x1c5a07dc0fb0329)) (q (w 0x21c34e82310852 0x37441680e50116 0x22e07d8043108e 0x216c19187bb166d) (w 0x39449b81e701f2 0xb7c17082dd05b6 0x1443180dd105a 0x10c423818d109e))))) (q (q (q (q (w 0x10e045808110d6 0x2060c682cd109d 0x204191816d0dd9 0x213c16f82dd05b6) (w 0x144318043031a 0xb8467a8234800b 0xda2021c00505be 0xabc04f40818712)) (q (w 0x5742f186690cb6 0x19dc28088e302fa 0x10c04682d5047a 0x1f8c42982e105b6) (w 0x75c06e82df0006 0x21ac42d8005032a 0x1cf437782ce8007 0xa6a045c603109e))) (q (q (w 0x8643118dd71cfa 0x22c2cf85a50b6a 0x10140718dad0962 0x2c43781bb1796) (w 0xb64435800302d6 0x65400282df05c2 0x1df2001c0dd105a 0x385413c85370416)) (q (w 0x8c2698643076a 0x341c28980e310c6 0xb640dd894d1796 0x374416816b000a) (w 0x784431400b832a 0xb7442f81bb1a0e 0x5ac00282e105b2 0xacc06e882d032a)))) (q (q (q (w 0xe001800b10de 0x2e11a86e9059d 0x9c40f782791c69 0x10c0a581990432) (w 0x2441b2811d0d3e 0xb6c301885f10de 0x20b40ca82e105ba 0x14001885b01ba)) (q (w 0x134a001c00b109e 0x174404f40058c3e 0x2e048869f0986 0x48c0948d090ff1) (w 0x10e19089f48047 0x2a2045c92b013d 0x19242af80a502fe 0xf9c499408d8d52))) (q (q (w 0x1cc6cb40dd9196 0xadc4b888cb1426 0x5dc13840fb8212 0xfec10c80fb0296) (w 0x3934241804711ae 0x3ee048869f0686 0x22a087c4d71195 0x11c1cf412984f2)) (q (w 0x3b2446a82731a06 0xd4413c828d03ee 0x4400c87d30116 0x634048869f0906) (w 0x3ee06d80fb0f66 0x20fc13f84130fa5 0x24434f87b301f6 0x104c5bf839681f7)))))) (q (q (q (q (q (w 0x1f4c495816d8206 0x104a0bbc0910d3e 0x36c0bb417d84fe 0x5f20bbc0fb1142) (w 0x1f4c3d980910d3e 0xbc20bbc177107e 0xc330417d8006 0x64e0018634830b)) (q (w 0x3332003c003000d 0xc08241958006 0x6a600183cc820b 0x1320f0c0030951) (w 0x3dc12e40038006 0x7be1e78262809b 0xd0a0f8c2290875 0x133c2524229889a))) (q (q (w 0x369c01680530216 0x272c26c402d86ce 0x42e205821680a7 0x23a209ec13d02e9) (w 0x1aa410a80a50416 0x73403141758bb2 0x7f420b40638356 0x76e0ed8d5a839b)) (q (w 0x1ca40c182ad0811 0x2440788633042a 0x24434f823881e3 0x8f623982748307) (w 0x91212ec35b1861 0xa1c2e180c3043e 0x1c0c2865b055a 0x44a003c15d0cd2)))) (q (q (q (w 0x135c157890d13ce 0x85415b82d50c66 0x22c4465846f017e 0x64c31c40c39002) (w 0x177424983f6830b 0x111411987ed036e 0x1b643fa81ed0286 0x259c0b88511035e)) (q (w 0x4c40cc805b031a 0x4b417b82e305ce 0x256451a82648287 0x66419482d501f2) (w 0x14440f6814b044e 0x5c4098812d05c6 0x4b4171813104b2 0x64e34a81b082e3))) (q (q (w 0xb8c0988171105e 0x64c0a14171825a 0x4b4171813102e2 0x6c465c812c8287) (w 0x31d20b8c12d1092 0x1afa09ec1af027a 0x1fd40cc8193822e 0x52c6848d98836f)) (q (w 0x31d409e890d09ae 0x5c40c682b70db2 0x6c40db80730d6a 0x1afa0d8c12d0286) (w 0x6de07c83bb0576 0x3dc1da8341129d 0x7ec432886d0b22 0x1b6451386bf032e))))) (q (w 0x12940c68107094e 0x259c1d486cb036e 0x5c41c981990c06 0xb9417381b10d6a) (w 0x7bc12d0286 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139104865878106),(1,2332742054721878788405404268511246),(2,1139545411805708496),(3,38091735754146744303186143841199561371474802589702),(5,1117024661197520943),(6,76473745654659724246352066),(9,98967590600843),(11,98967590600851),(13,13087326224),(14,119309226369078),(15,1116961435118608439),(16,1753174),(17,1612415116274950179),(19,517963990832963606),(21,14020966784803711983708),(22,14698537099),(23,8486322025807343861928),(24,1139547611097399374),(25,8486322022506594091054),(28,1761304),(29,113809789468807),(30,7583703064),(31,614090803558139176332473483398),(32,1139529467410391213),(33,74962256293718162717466831),(34,14497112150),(35,16980508762),(36,138550679371830),(37,16643981360),(38,9187514494833112236232),(39,103367400792108542871592982),(40,12416524334),(41,16912359471),(42,1035947225669755014),(43,1035945575932190859),(44,15906488491),(45,2072690),(46,1035891140911743004),(47,113257818472505),(49,61057284826165919385501835),(50,11585672236971910905883),(51,76473745654669071705899190),(52,777520040665260330118545809455),(53,569518312498392242719450267763),(54,7158165463545855164462),(56,9335169526511208890573),(58,114363102052491),(60,9335174030111239102680),(64,43435675926542),(65,1099004767009914994),(68,136903090692231),(69,16107044920),(70,130870426281325365649834026),(71,1445724207648178236),(72,413),(74,9187564036076602826866),(75,175929981108279),(76,1139537713814962383),(77,810744151738220686),(78,108203325485551235583762470),(79,491576),(80,517972784711065626),(81,9187564043225642967215),(82,21475328056),(84,6368958896100940936211556945182760),(85,8892371076209278574706),(86,3288719384),(87,96768164479022),(88,103372308143959300899389462),(89,132505044336782),(90,116561924391106),(93,4026982425),(95,1024048),(96,114363102060679),(97,8854955130917296201776),(98,127008157392920),(99,16174833742),(100,9335174030109896532046),(101,614091105863399083881348481192),(102,4612167953620597448730),(104,1121528812863414441),(105,139104395567159),(106,9187577558973267247304),(107,1360112928807854094),(110,1080925486441685006),(113,139103053611202),(115,968374536943755379),(116,116562259992770),(117,13825065016),(118,8560329705974331482318),(119,7600716159789226647567),(120,36271944012010680888983586),(121,544997683292143664),(122,616566985831239834895430254786),(123,986382336437338246),(125,131956093378672),(126,309521281802300121994276339746),(128,517972786523054127),(130,1824007879146037254),(131,1941675),(133,8855261411430918094963),(134,1414193508469940250),(135,1080927140004552803),(136,117277610963816738579562513),(137,33801217365467661710479232388333880489371964375074),(138,9150566911254771392526),(139,6107250717),(140,13651113095330943262770),(142,58830449360938),(147,203417369329699),(148,16107642992),(149,873790146729820294),(151,873796743799586950),(152,124804368777350),(153,1657452763560927249),(154,14905419600110310195234),(155,91282754858511256247394394),(156,9187564043226314358960),(157,136354072559643),(158,69519950030907960386994310),(159,981847947799363639),(160,136355548954673),(162,9150666051479267770566),(163,932341891634405515),(164,6368961373795883989432396157427758),(166,9335174029561080242357),(168,886401642377635721902182555727),(169,1080977167783157775),(174,10846928735012546469894),(175,767611684168065468537604784168),(176,411078048925822023393198867443441444667426),(177,100616656707630),(178,75264155630656302175609001),(179,1139547609419358381),(182,11806740448375401316381),(183,7583539217),(185,69520023853918002194219123),(186,136351656583228),(187,16107331696),(189,175938504933501),(190,1805998431794724936),(193,1040438178832326716),(194,247603725516224686323537100806),(195,1540314091594899526),(197,4125806661722910743014263376425447106149679138),(198,1794162),(200,12765628834200420999194),(201,657601420891742250),(202,255045873156951779398740230154),(205,1515580),(206,995409880751382726),(208,132502896615563),(210,1360219032015650830),(211,1450044),(212,34714700491650171653799959228928220665309718396957),(214,74962256293718160435437683),(215,11544125578),(217,175937967996988),(220,132505379938498),(221,1859699),(224,3948067152569081397327),(225,977397681265098894),(226,15235178610),(227,8043712770123626758286),(228,136903761952962),(229,76171514199754417685233858),(230,1360130521329647633),(231,13825065021),(232,1121515618656944322),(233,16443531378),(236,21475295280),(237,517972787999858726),(238,3288653839),(239,1360149213027319846),(240,14942313110800872046621),(242,8892267460976081190941),(243,1040449725315334286),(244,977399330801049742),(247,9335174024062113013954),(248,517972784174022675),(253,563016481593065501),(256,7583760431),(263,1085488470972596418),(265,1085484072456282306),(266,491568),(269,113254932537387),(270,1085495067773780144),(273,1693419988130267224),(274,9298276019114752237646),(276,824241204241522734),(277,393245),(278,968375087236817043),(279,828762948294213779),(280,100617327632498),(282,416),(283,1040449725315334283),(284,11806956645352945360956),(285,8120639516),(286,100616455241776),(287,118211795902578),(288,1085494518622150850),(289,76473708761179823164465352),(291,7933041317829701451890),(292,463919145969901590),(293,138546787000367),(295,8389533713),(296,117112149532786),(297,1121516718302814411),(298,121510733349058),(299,98967926169768),(301,465522895143708307142464802077541291606022),(302,1630361895557521419),(303,824257699667894444),(304,98967590600871),(311,9298280541962477576307),(315,1121523864255873208),(321,1657386792527921232),(324,9187564043223227007144),(327,3154354193),(330,481935743771099215),(331,990910679506084034),(332,175925618925585),(335,1657386792527921200),(338,1711436585663037500),(339,127008090284239),(346,1711436585662906428),(347,424),(348,136905641074802),(351,828762948495548531),(352,1657386792259289136),(353,9298280537014675341427),(354,136904701567183),(355,2064573),(356,4665501444231601647912746288169094),(360,1630361895557537869),(362,420),(363,101167351881842),(375,114860719424487788796141597),(381,127005875036275),(385,11476639794),(392,1135044009322422387),(394,12027664488512367419398),(395,4243215057748501389391),(396,9187460451637516640371),(397,132505044328583),(402,1794109),(403,15201202598604196995097),(404,63225609928730),(405,972895731307700371),(407,8486466158589753508040),(408,139101912785034),(412,132505044328562),(414,69519986919880963575038067),(415,75264524642109967228846253),(416,12322888959833724805134),(417,1425454),(420,824250001341431923),(424,21475229725),(426,916145150349553544317935140914),(431,8523229028602338467990),(432,9298280537015010918515),(434,517972787932479526),(437,113263389532298),(438,119860459298954),(441,1035927977571672118),(443,9039733359064497897587),(444,981898531509198990),(445,8486484172436829233322),(447,139103053635722),(449,113811735830663),(454,626472924402985975673557475504),(455,8892371092701952991347),(456,72845344643625127272333452),(458,75264524642109967363121334),(459,4026941466),(460,4612231017761558331496),(461,114860719424487788259270685),(462,58827899027503),(467,8486484122404553154610),(468,428),(469,48384350666774),(470,26391433527334),(475,16107552828),(477,4026875930),(480,63225945579546),(482,139104932765880),(489,508963937799495697),(490,119852807692343),(492,1121528813869965426),(494,136347831377948),(497,12322933991431280402446),(501,3758481425),(504,950360137830416499),(507,136904701403248),(508,569518312461471699435135221875),(509,8389017642),(511,968387731620257906),(514,1040455771018829939),(515,76171514199764863649734771),(518,15975704609030874193934),(521,21475295261),(524,1441288232414707759),(526,981904029939548275),(528,7859263338288086687922),(529,126458401448087),(530,4169428079254035374094),(533,916148173106842457456457416754),(540,856720397885885217467598610456),(543,1441288232415084592),(544,481935193277063238),(546,13893132430),(547,113813212414094),(548,16107552824),(549,1666451723256750181),(553,175929980952593),(557,1139547609419407541),(563,1121528812326477993),(565,119311441690744),(567,8120623152),(571,458781),(575,136905372541104),(578,8486488680436113793171),(581,563012083009732650),(583,968354193495605302),(584,8389533743),(586,8597218666330316988586),(590,21475860536),(592,7932888173449453944978),(598,517973337956999210),(611,1657386792393703503),(613,66528037232687),(620,7583793199),(625,544997684231733304),(631,7584170033),(641,846820508149126327687409426454),(653,8486475169637500305608),(654,8486466158589753491595),(655,454635022720153215127120197213664087130129),(656,596756620213925433949422108848),(662,8597218685024632193230),(664,7261716725888061932480330596040783),(665,69521278372141446366052486),(668,2028471242300489109506482273075206),(669,1080992019110232232),(673,75264524642109967430238414),(684,96768432914478),(685,792726998207307791),(686,76171514199764864320585902),(687,21475328048),(688,277331515939561726010775109666),(693,76171477306276165937881288),(700,8486470661088258408595),(708,113811266027566),(718,9187564042676088807631),(744,1117024661197946937),(745,175930250043447),(748,432),(752,124528657516136854943826008),(757,12618036865563303231567),(767,132505044082827),(773,11142315362309238030383),(774,8855473096552094556231),(780,14362787926),(786,13892706350),(793,458800),(795,8486466158039661658246),(796,14315123789751604543522),(798,1139547611097522381),(799,15089887040847405711394),(804,3547451),(805,1135039612819210412),(808,8855486620552029077654),(813,14499591230488700059682),(815,14794739135668052885538),(819,3186983),(824,3187015),(827,3449191),(830,3547439),(835,981898531508961418),(840,3547447),(842,1040455772025577647),(843,1121528813870244013),(844,12765664862997775466522),(852,3547457),(862,1080944184179867760),(868,3481935),(876,80273610948714),(881,3514711),(887,3514715),(892,136355079839911),(893,175930249510960),(907,8486326530506415587462),(955,119861331747017),(961,16644489273),(1018,981864992377716826),(1025,981899081869263046),(1036,12618550336945597931607),(1095,117655865213017),(1138,196819561537571),(1146,3449209),(1147,3088705),(1158,3481959),(1173,16107044925),(1179,118209782169742),(1180,1396182408629731366),(1184,132506722082992),(1189,1121528814205984944),(1190,1044962122311065775),(1196,3449143),(1200,3416379),(1202,9335169526511208620205),(1208,3481903),(1223,1040432131183337622),(1228,7932924192900087103622),(1229,96217603424395),(1231,113811198787734),(1237,9335174030109896622264),(1246,1035945575462789254),(1249,1040432130981970062),(1251,8486484121853924925523),(1253,2064445),(1255,15435874365),(1263,3481969),(1267,3449203),(1268,101716705263788),(1287,3416435),(1289,1360145914492403726),(1290,136346555850807),(1301,16643465271),(1313,9150634525731381903510),(1315,3481963),(1316,119860592492571),(1320,3416427),(1323,1135039611141693582),(1329,13208918158718316372038),(1330,9298086821201158496334),(1331,132505916866767),(1335,16106528815),(1366,1121528813870317752),(1368,9187559531376926834827),(1372,113813011087535),(1373,132505044336838),(1376,75264524556531677361733805),(1397,968374534997622918),(1403,136903627784342),(1405,916185041101089603360561643547),(1407,1121528813870252208),(1408,132505110650929),(1416,1035925232752582790),(1426,114363102478471),(1430,136903963369680),(1431,8486331036855090659496),(1435,13208413754460270772294),(1436,116010826260627),(1439,1121523315976364201),(1443,1121530463808970968),(1448,7302553858654636807934968194465862),(1460,1441214006856900633),(1461,100059182407727),(1466,8892393607397393498168),(1469,14631002247),(1471,100615380738099),(1485,1666466560019808338),(1520,1666466566462398514),(1530,1121523315976560841),(1535,21475860528),(1536,1139547610493149365),(1541,136903627743435),(1552,1135039612819472587),(1567,12618090910408166268998),(1575,1139543211574493391),(1590,1085463729074946190),(1594,96218408665226),(1595,96768768704678),(1596,100063880560694),(1598,114363102445743),(1607,1396179110161997846),(1618,96218408771726),(1622,8486470663288824971398),(1625,1040432681274695830),(1627,7158124910807975280774),(1628,13893132463),(1640,13651113095329869389879),(1641,139100435464246),(1644,1396179110161997862),(1648,1040455770549117063),(1659,175930249437201),(1662,986406528176316550),(1664,824243403734728790),(1665,873799495061913738),(1667,1121528813870399654),(1669,9187577558973266985127),(1672,13577348635934797389872),(1685,1080977168656080974),(1691,986394982230483078),(1696,96768768655499),(1700,576949579437753854169768378502),(1701,569518312424582741825109966982),(1702,1135044011469701289),(1709,13208386729564038815782),(1715,76171477306276163790143656),(1716,13208337187767973437478),(1727,9150666051479267508390),(1730,14462490573459618586630),(1731,1121530463808970936),(1733,7158160955548516860042),(1739,100615649910926),(1740,13087727702),(1771,1040432681274720431),(1773,1040449723772100783),(1775,16913219699),(1780,100059182391339),(1799,7158165463547868733606),(1802,828762948831068275),(1820,136347495292971),(1825,1657386792259280913),(1826,1396207697397170198),(1827,1035948325181448397),(1830,131948911910955),(1832,921139219441970303187357696050),(1833,10884029392041627942946),(1836,932341339932147846),(1841,14765654105),(1842,132506722099376),(1849,13429788193594314154028),(1872,1040455771018895529),(1887,12323366350190788861966),(1890,126458467762203),(1891,1080930438539321431),(1892,1040432681274704047),(1898,1085468127255666827),(1905,111829881547431942942285874),(1907,166029410107406),(1910,873798944769106058),(1914,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400952 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1fd2040c30d0101 0x3de0cc80f70326 0x3da096c227107d 0xd7c65940f78032) (w 0x5c676483428287 0xbd4218846b0089 0x1f641ee87d2808b 0x117c20e84608327)) (q (w 0x6c663a8342832f 0x7cc0fa818f04ad 0x6de4e583c0831f 0x1af200fc01f11b9) (w 0xae404141f382ee 0x118210fc23f0107 0x23420f4c45f03d2 0x129c2da8621056a))) (q (q (w 0x8341a142338556 0x91615980ba841b 0x21d20b0c2af02c1 0xd0a12bc0270a06) (w 0x119c1a1426398da 0x526165814884e3 0x10aa07dc0fb0d79 0x4b611a8a0f025a)) (q (w 0x1a7c05f81490939 0x52611a89610122 0x63c65942a18922 0x3f615980fc8557) (w 0x2320afce5302bd 0x50c155408d83f2 0xa3420942ab82d6 0xaee4e5809e856b)))) (q (q (q (w 0x2ac02d82bd84f2 0x6760ce88028157 0x299c1c2846316e9 0xf3c0ce8abb1006) (w 0x2ffc47b8222833b 0x16442c681f70a26 0x2c0411142cd8b6e 0x1d7c35488f517fe)) (q (w 0xb342a782a50ec6 0xd0a111c5b70566 0x10c15342ab8556 0x139c274829e8087) (w 0xa9e23b87be853f 0x57a0d6c1ad0685 0xb3615782ad0412 0x1efc41f82b102e9))) (q (q (w 0xb3e34a834282eb 0xb4e4e1806118e9 0xa8a166c2cd012d 0x9e40b842d9833e) (w 0x77c400417183ee 0xacc04642db8246 0x22c446b8e4d017e 0xa0400f408d8bb2)) (q (w 0x71c1a1401f8ba2 0xa0426582cc838f 0x1fe441d822708de 0x24434f88c31152) (w 0x472166c2d512b2 0x394414e85491ce6 0xabc31f87250e8a 0x47616a89e7055a))))) (q (q (q (q (w 0x67e0cf81bd0a91 0x4740c0817903b5 0x60626b809f0c66 0x5742f280250491) (w 0x135c186836509f6 0x2cdc0148d84804b 0x2740cf81ff0cb6 0x1eac3cc87af09ae)) (q (w 0xa0a0aec7b10f66 0x2920dec2d10aa6 0x88a047c54f011e 0x7d41a140a59cc6) (w 0x88e1c1834283eb 0xf3c52b856b0165 0x13ac27482a48507 0x12d40be86f285a3))) (q (q (w 0x2ab405189e882fb 0x3b419f854315fe 0x6ec4a640ed8a56 0x9f410481d885bb) (w 0x8b6148822c83b3 0x3b2083c1070b21 0x144c0ed40ed8376 0xa4e14982be83b7)) (q (w 0x19a15fc52d0bed 0x252a16fc52b003a 0xacc13c85b5011e 0x21145568b470146) (w 0x67c089408f803a 0x2342051c4d70302 0x23220a4c8ad0292 0xf5c5cd419f87f6)))) (q (q (q (w 0x30a170c51b01aa 0x68c3e840a38146 0xbcc17181448187 0xdd429c42e585d2) (w 0x37a4245884485cf 0xbae1b9883d107e 0x88408084890551 0x7c2080c5d90c92)) (q (w 0x40409a8195020a 0x12b42a6855506ba 0x29443ef883706e6 0x20ec0ac814f046a) (w 0x220c53281188203 0xe6c3e9411990f6 0xe6c3c2414f91ae 0x22920acc7950eea))) (q (q (w 0xfa0cac8dd05de 0x5a41a1403f8262 0x21604283428263 0xd0a0b4c1d70421) (w 0x1fc1a1416b82d6 0x7b60f6834280ff 0xd0a0f5c1eb0685 0x75c4f441ab8356)) (q (w 0x84655c834283e3 0xcf2110cab10685 0x75c38b42a983ae 0xbbe65b834285db) (w 0xd0a178ccb90685 0x35041a142f392ca 0xbde4cf834285eb 0xd0a17ecd8b0685)))))) (q (q (q (q (q (w 0x14cc1a1430198fa 0xc3e6a48342860b 0xd0a18ec38f0685 0x383c1a1431f9bb6) (w 0xcb60eb8b2e8647 0xd0a0b9c1d702e5 0x3bb41a143339336 0xcee76a8342866b)) (q (w 0x157219ec1d71621 0x5941a1433f83ae 0xd1e24a834282cb 0xd0a1a5c1d70af1) (w 0x6841a1409b8136 0xd364c783428343 0xd0a017c02f0685 0x375c1a1425f84be))) (q (q (w 0xd660eb83b6869f 0xd0a1adc1d70891 0xdec1a1435f99c2 0xdbe250834286d3) (w 0xd0a0d9c1d70365 0x39641a14147828e 0xdc6652834283af 0xd0a1bacc770685)) (q (w 0x18c1a1410b8216 0x63e0c7834280c7 0xd0a09ec13d0685 0xb741a141438286) (w 0x2ae055834285bb 0xd0a149c2930685 0x39c1a142d385a6 0x23e047834281cf)))) (q (q (q (w 0x3de007801501ed 0x24434f825902f5 0x17ec5f0852c82f7 0x13942d043438bfa) (w 0x2da43dc437b89d6 0x272c05d803886fb 0x3045bd803a8703 0x1ee44e580ba8077)) (q (w 0x5e4091815e8177 0x18cc66c82af055a 0xdec2ec8691013e 0x30611382d513ce) (w 0x1a4432480690df5 0x134a034c2b30d52 0x42417b40e381c6 0x76413d818a82bf))) (q (q (w 0x1e0a0bcc20109b2 0x99409e814b0442 0x33c2118035191e 0xde419480f905ee) (w 0x189430183690332 0x89c2ec869104b2 0x62e16688c6806b 0x29c10282ad0309)) (q (w 0x18cc04f812302b6 0x17643488cd9191e 0xb544f3822706f6 0x29e048869f03b2) (w 0x28c461418584ba 0x8d452886771002 0xb544f3822706f6 0x3e607c81b68147))))) (q (q (q (q (w 0xbdc0d880cf1c89 0x230a0dbc625005a 0x3e40db410f821e 0x180c11385d90d22) (w 0x2324127878a81f3 0x46400f8184836f 0x169411a8a5104b2 0x89c16a89e709ae)) (q (w 0x97413f80a68233 0x8d452888850f72 0xb544f384d70b4a 0xf405f4185844e) (w 0x5240db8185048a 0x1eca07cc60301f2 0x180c07c88d7048a 0xda418180ba81f3))) (q (q (w 0x89c07c8259006a 0x61623c82be806b 0x4fa110ca15027d 0x4fe23c834304f2) (w 0x186402780d90f61 0x230444f8221027e 0xea4371825910fa 0x36616a89e7044e)) (q (w 0x56c19b825d0629 0x27459b84e3014e 0x19c43a08e510502 0x294433b86390cbe) (w 0x1a7c0ec837b046a 0x279c26b85a50122 0xabc156822705aa 0x1fcc77a87ea827f)))) (q (q (q (w 0x1941e0415b824a 0x1924048869f012e 0xd52032c2270bb2 0x4fc2188ee30a62) (w 0x9640c5815b00ca 0x294416a89e70cee 0x29a09fc227046a 0xd54771825d07aa)) (q (w 0xf5c2da81850c32 0x96426b85a50b42 0x8d452882d513ce 0x9fc3d740a7844e) (w 0x36409f80a70182 0x36607c80350c12 0x232c051892b012d 0x24434f860901b2))) (q (q (w 0x96408c818a812f 0x28c05381b68147 0x25c07c80350292 0xd41c0812c806b) (w 0xd612c80f9012e 0x1a7c4658b690f61 0x336204bc0350122 0xe740ab860b0596)) (q (w 0x41402340a3844e 0x7640ef813502aa 0xabc05188c3014f 0x2841ce82db055a) (w 0x89c1bd80970346 0x1a4433e80910d3e 0xd416a89e70bb2 0x68c051819e81b3))))))) (q (q (q (q (q (q (w 0x36404b80f9844e 0x176433e8691006a 0x13d451580c0806b 0x111c40c8098812f) (w 0xbc407480b50c32 0x6ec5fa82c50c4a 0x1e947218772816b 0x16d42fc85130f66)) (q (w 0x2d401c861919a2 0x9fc04b83c5008e 0x1b8c4f380c104f2 0x2441d482d50e52) (w 0x2d601a84f504b2 0x156401e807f03e5 0xfec0fb819906be 0x30413f87b9017e))) (q (q (w 0xd427a81bb044e 0x49416d403d816a 0x232c0ff843e816b 0x1a7c0bc88ca81b3) (w 0x279c113837b0122 0x176433e80b505aa 0x24434f80a681d3 0x2d416a89e706f6)) (q (w 0x2840d185d90cfa 0x89c1ce82af055a 0x364050c2b10fa6 0x24434f82590016) (w 0x3a4050839c8017 0x13d4304800b0bbe 0x2e113803d006a 0xdec46582a111a1)))) (q (q (q (w 0xd616a89e7044e 0x68c1fd837d11ad 0x1a7c113800b006a 0x16c005c03d0122) (w 0x96400f82ba806b 0x1e6407e401f806a 0x91416887b10f66 0x2ec04887590566)) (q (w 0x2c00f85df006a 0x232c24888d08017 0x18941b882f6803f 0x52c0fb8374806b) (w 0x28649c846f007b 0x231c26b81130301 0xabc05088cf1012 0x34c304857300ca))) (q (q (w 0x294433b85d90d22 0xb544f3837b046a 0x16c04b800b044e 0xfac2098774812f) (w 0x25c048869f0502 0x19415887d6812f 0x44a04bc05b012e 0xf431940a185b2)) (q (w 0x176434880d319b2 0x474050403d8016 0x19dc2ec864909ae 0x89c1bd823514a2) (w 0x28613e82d513ce 0x177c30485730f5e 0xf413f800b012e 0x19f405187b0814f))))) (q (q (q (q (w 0x28e13f85d90d22 0xf414c81570f15 0x1a44048869f19b2 0x11e44d5403d8bb2) (w 0x36613f87b081a7 0x1fe41b2844304c9 0x3640538123024e 0x2c12c80d30c32)) (q (w 0xb544f385d90d22 0x25c113803d04f2 0x1f94053886081a7 0x28c3d740a781a6) (w 0x16c01e827f014e 0x18f40e48066807b 0x96401e83f70a56 0xf604b800b0ae6))) (q (q (w 0x19e40680a11191 0x7dc0cc8d4d005d 0x19e03380bf07f6 0x1274060880d0301) (w 0x8d452880910d3e 0xb544f3822706f6 0x28c034406780ce 0x177c03340699182)) (q (w 0x19415980ba80cf 0x89c0a48067007a 0x2c01e857304b2 0x3e403488d080cb) (w 0xf42ec86910cfa 0x834560406580ca 0x9c4083802e80cf 0x1a601e80ba805f)))) (q (q (q (w 0xed41e781c10f49 0x18643d787b10f52 0x1edc01c818d005e 0x174c12280bf03ee) (w 0x194005825900d2 0x182a017c0910d3e 0x19f446888c90496 0x196017803d0bb2)) (q (w 0x1941228cf70ee5 0xbe048869f005e 0xe52032c17b00d1 0xfdc09c821d08f2) (w 0x1ee2034c52b0ae6 0x7dc319827f017e 0x9640dd8069012f 0x2c01e802f00ca))) (q (q (w 0xf6404b864a80d3 0x194295803d00d2 0x71a005c00b005e 0xbe0d8821106ce) (w 0x1a62019c13d0065 0x279c1d486ef15f6 0xf8411a8a5105aa 0x234427780be807b)) (q (w 0xbf40af82ee80cb 0x1a61788625005a 0x1dea04bc14704bd 0x2863df822b0416) (w 0x25a051c00b107e 0x29e0e4833102ce 0x29c17c8c0b1379 0x7bc04d83b1075e)))))) (q (q (q (q (q (w 0x29e2228223029a 0x2ee06f83fd15ed 0x10b4133826b0179 0xc4429d80d504ee) (w 0x127c24d84d3052e 0x18dc72382530946 0xb40d882ef0176 0x88c22280a71bbe)) (q (w 0x7bc07140a78526 0x177c02284790632 0xad40a08214808b 0x52c183805d0562) (w 0x39401c803503d2 0x189405385d90d52 0x3cc49540358146 0x9c1da82150276))) (q (q (w 0xc1c02383010d32 0x162406781f70162 0xd4c02b806105ee 0xd40108637060a) (w 0x1bbc371822300d2 0x28c31280a70752 0xa1c146815c804f 0x27c0ca821502fe)) (q (w 0x294401389cb0326 0x192437787590cee 0xea404882d5046a 0x189403480a70bb2) (w 0x9e05182230016 0x1d201acd4b0d0d 0xffc07281d7048e 0x69c2c4403985e2)))) (q (q (q (w 0xe431b830500c2 0x16c31280691396 0x9e0518223004e 0xe60058783054d) (w 0xd3a02bc1bb0359 0x85c7508051038a 0x6c405781ab0216 0x28c0b5862503ea)) (q (w 0x52c0ed4027804e 0xb413c81b10bfa 0xe40188ddf0092 0x20f40138393003a) (w 0x12600586251076 0xf3c2ff803b0065 0x1894024818d06d2 0x126c6ef4033804e))) (q (q (w 0xf3c0598a670132 0x2c013801d0c4a 0xd4c0f240338066 0x21141e780b30f7e) (w 0x18940c6805b106a 0xce013800b0066 0x98c1878c0104c1 0xd402a8061005e)) (q (w 0x9c30182230c6e 0xd8c1168998805f 0x19c1d784230136 0x3423a83c9088e) (w 0x361118027005e 0x108c2c6861b14cd 0xdb419d80750196 0xf3c059830100e2))))) (q (q (q (q (w 0xcc013822300d2 0x377a017c2f10c4a 0xcc017822300d2 0x377c0068030805f) (w 0xbc044829300d2 0x9c1c9862505e2 0x83404b400d8066 0xbe013833b0026)) (q (w 0x5a01ac2510105 0xd4109806704e2 0x63404a80190462 0x9c02d8282806b) (w 0x254017403b8c4a 0x22401a818d03ae 0xcc013800d0076 0x7d42ff81b0801b))) (q (q (w 0x9c006816b0c4a 0x2dc154400d8066 0x9e072893705da 0x29bc1ad822b0475) (w 0x7fc025402f801a 0xbe006802f11aa 0xce3d9828d0115 0x2c3df82b10831)) (q (w 0xd600680910d3e 0xdfc05880cf00e9 0x8402a8a67189e 0xec402d8307004e) (w 0xbc1e782830166 0x3401a83a90dc6 0xad41f587748077 0x126048869f051a)))) (q (q (q (w 0x17671c80d70f25 0x1cc02e80491dcd 0x342ec867d0076 0x1261e7802e8077) (w 0x90c02483311649 0xec004802f0636 0xec01780870506 0x19f41568160805f)) (q (w 0x7fc2ec84d90402 0x19f403981a48077 0x17640a58d371b2e 0x341728d7f007e) (w 0xbc0dd840505f6 0x68c01d403f805a 0x79c04389988093 0x1a607283ff046e))) (q (q (w 0x11b40d1803b0f65 0xf2c1d84071911e 0x1c461f4083828a 0x6940398083060e) (w 0x4dc22583e1024e 0x52c371867d13ce 0xea42ec82d50042 0x2c01f80431afe)) (q (w 0x6ec20284f5001a 0x178201fc035005e 0x299c05284630122 0xf3c2b986030482) (w 0xfc0178393018e 0x314146819c8087 0x30fc3d440718642 0xea404886e3064e)))))))) (q (q (q (q (q (q (q (w 0x120417f8803060e 0x118c3bb80710042 0xf3c0218ddf0132 0xea01fc02f007e) (w 0x7c24881a3117a 0x176433e808d016a 0x16c27a800d0016 0x2b200fc02f007e)) (q (w 0x272c0488215064e 0x16c010801f079e 0x3401a803f00d2 0x1be4681401f805e) (w 0x229413c8e65005a 0x8ac08b841303ee 0x24434f886d0fae 0xec4039805c806b))) (q (q (w 0x19f446a83cf006a 0x202471c85d90076 0x2c00f88431172 0x7e01784f5001a) (w 0xbe3df82b109b1 0x740dd8031067d 0xfe01680fa806b 0x87c11f826908b9)) (q (w 0x72c0e882b90bf6 0x3d4064826e8087 0x1761e783930b3a 0x7fc1d6810119a5) (w 0x20fc1758de9107a 0xdda034c00d0016 0x68c03986d901b6 0x52c68581df034a)))) (q (q (q (w 0x3ec10082791c2a 0x1a40a68089005a 0x7c00685d90cfa 0xe9c0138020805b) (w 0x6942da829d00e6 0x38540a58d0b03be 0x22410084d904f2 0x176433e8069029a)) (q (w 0x9e016801f001a 0x123c02183c900e9 0x10c407283ff1b32 0x45c3e940438112) (w 0x9c01688a11c9a 0x272c0d94027801a 0x9c00680910d3e 0xb6017883e804f))) (q (q (w 0x3400580530119 0x9e013802f80b6 0x1efc1588b6b0429 0x1a600680538016) (w 0x1cc08f81f70819 0x11f402a81c3071a 0x377c2ec8031008a 0x17404483cf001a)) (q (w 0x7c0348393018e 0x17d46814031804e 0x14846108a67067a 0x10c197851d0592) (w 0x22402d818d0672 0x31c1e7803100d2 0x341c9800b004e 0x2c0164027803e))))) (q (q (q (q (w 0x30c01d402d801a 0xd6449580318562 0x19f405a84f50016 0x279c301844b0bb2) (w 0x9c162800d05aa 0x136401f403b803e 0x22401d89cb1bbe 0xbc00f800d005a)) (q (w 0xd459f8168805b 0x1a5c006800b0376 0x9c1e78aff0726 0x341a017c02d003e) (w 0x5a46c3818903a6 0x1a5c57f802f03e2 0x34013802d079e 0x33f41b7400d803e))) (q (q (w 0x5ac1fc80e5090a 0x3407380e50692 0x9e006821a803f 0xd34042807f025d) (w 0x2c0ba402d8556 0x34242801e805f 0x62418000806b 0x8944428d2b0731)) (q (w 0xadc486851502a2 0x1e4c12788dc8077 0x40db80650076 0xbc01a8021001a) (w 0x104c10587748003 0xfe459c82790c66 0xbc07380e5195a 0x3400085d90d52)))) (q (q (q (w 0xd7418980068077 0x2cdc0de81bf0786 0x344410a82c1007a 0x82c22984d7013a) (w 0x2c3c0887d10ea 0x291c4ef8235001a 0x145447285d90d52 0x131a003c2b7121a)) (q (w 0x277c28a800702a2 0x12a003c2b7121a 0x1e00387930416 0x82c319828d0f5d) (w 0x112c00388c70f16 0xb544f3803b0042 0x21435e40018002 0x1e0bb82f5015e))) (q (q (w 0xee00381f70479 0xec0678ec70491 0x183446583650296 0x21fc01780350042) (w 0x446a88c3001a 0x847638316807b 0x235401e88a1003e 0x40bb887f1186)) (q (w 0xc42000c00d005e 0x11e417084d3008e 0x27a01ec2d513ce 0xfe13a8279064a) (w 0x129c25d802b1089 0x24401e869f0eb2 0x2c23c803506e6 0xf62418001001a)))))) (q (q (q (q (q (w 0x1e0410581cf0429 0x15dc0d44043801a 0x1e1c3ba87950a2e 0x824102820b09f6) (w 0x272c032821509ae 0x10c011830d0c06 0xadc523890d0042 0xf601e80910eb2)) (q (w 0x11610589cf0429 0x28201ec03d0f16 0x8cc0ea40478016 0x141b281ed00de) (w 0x52c49b82f9165a 0x17dc18383450082 0xb0c1f880b900d6 0xcac57b865108be))) (q (q (w 0x394008822d002e 0x2443ac8479003e 0x8a2002c293001a 0xac40b6404181c2) (w 0x17e202ac7850eea 0x1cc289827906ee 0x82c2128e430c66 0x244394869f00aa)) (q (w 0x5bc3c2405d8086 0x174067804f0f92 0x11c00280210086 0xf400083a90dc6) (w 0x3940228054800b 0x1764354800b1076 0x23041848440808b 0x1e2c10583bf01e2)))) (q (q (q (w 0x1fe42ef80450042 0x1444e800d10f6 0x17f2002c001007a 0x33c1d584630252) (w 0x13ec0a585130076 0x1834465810f06ca 0x7c15b8021121a 0x1441f81771186)) (q (w 0x6006800b0002 0x82c0ac4005831a 0x1aa44e580650abe 0x2443ac85d90c92) (w 0x232a01dc3a90dde 0x16c01d88a1029e 0x176432480050002 0xea437780910eb2))) (q (q (w 0xfe401b83488003 0x34072834b032e 0x273c27b83d2800b 0x10c03e83e303c6) (w 0xd6453782b10eea 0x415b89710d92 0x600083591256 0x60a01bc02f00ae)) (q (w 0x401b805b1396 0xcc46a402f805e 0x4cc16e402f805e 0xadc4ef80430eea) (w 0x24434f82390562 0xcc02d89ca8067 0x28c048869f0472 0x18c10b40338002))))) (q (q (q (q (w 0x59403f837105a6 0xb407080e50d7a 0x5ac0198177000e 0x4006802f0146) (w 0x29bc0a980dc800f 0xc426c402d801a 0xadc4ef81ff053e 0x427a800b016a)) (q (w 0xb400382b712e2 0x1244304007800e 0x215c4178865059e 0x1c17482e30fca) (w 0x6005800109ea 0x1e04f81710429 0x14d41b0402d8562 0x6e4107804d0976))) (q (q (w 0x11e4000800d07de 0xc64a08276805f 0x14ac00582dd05bd 0xb7404740338002) (w 0x4295800b0066 0x1e42b382888067 0x300431e81c901a2 0x6846b340378a56)) (q (w 0x2140d781f48077 0x1ec2004c0090262 0x1f4201ec7d1056a 0x1f12021c78d051e) (w 0xa8a022c781051e 0x1dd4158841316fe 0x10c0d18045039a 0x192433e80910d3e)))) (q (q (q (w 0xeea023c00d0bb2 0x340138a49039e 0x12cc0128560804f 0x16dc0fd8667054a) (w 0x1ee401081110406 0x1ebc3cc87a50ee6 0xa3411d80350f56 0x85400382870516)) (q (w 0x243430189cb013e 0x24415b869f0eb2 0xe42b9800d0016 0xa3405640258002) (w 0x180c4e5809f042a 0xef41a04025804a 0x135c1b28b5103ba 0x841868713119e))) (q (q (w 0xa1401a88c70c7e 0x1b2448682070406 0xadc115809f000e 0x220c40488b90ae6) (w 0xac43db8793001a 0x9400080390fae 0x1c0fe804a800f 0x164a003c0250f26)) (q (w 0x1440dc81eb1486 0xfcc1f880b91a02 0x7c65680111672 0x4006843101ca) (w 0x3402f80ea8023 0x1f242368316804b 0x27c20989cf0f2e 0xd601280910d3e))))))) (q (q (q (q (q (q (w 0xd414684390475 0xbcc00480110042 0x1bbc012869f007a 0xe400080910752) (w 0x260038ddf000e 0x39418f81430535 0x2416e831d0a5e 0x782004c0390002)) (q (w 0x233c08a8003077a 0x7dc0bf855b026a 0x8ac2098199036a 0x1a7c324810d022e) (w 0x2442ec813b0fae 0x220c40488b9118e 0x1e4c00388a5001a 0xb43eb40038012))) (q (q (w 0xe01c80090006 0x7343c281170ee9 0x10a004c5d90cfa 0x3402280090346) (w 0xe00380030013 0x95a003c12b0691 0xb9a008c3a90dc6 0x153401580290616)) (q (w 0x211427e859f09f6 0x3fc3018373107a 0x66408b83bb106a 0x17f42da8513068e) (w 0x243452389e70bf6 0x7dc13c869f0eb2 0x27c04882b705aa 0xcc158883b042a)))) (q (q (q (w 0x20dc418801d0f7e 0x96006800b0fbe 0x10469b81090691 0x19a014c003004a) (w 0x8b419580170372 0xa4c000801f08f2 0x21f200bc003004a 0xc40a585131ab6)) (q (w 0x85413c81f70646 0x3443d81cf01d6 0xadc4868001004a 0xe1c1c8401f8006) (w 0x2ce412a84a506d6 0x9e40f6847f045e 0x85404f803f03ee 0xa41998121000e))) (q (q (w 0xb1c0208293001a 0x9400086031396 0x10840dc40078006 0x1640308591094a) (w 0x11fc2ac826d04aa 0xa4410a81f70646 0x46c08f81a10136 0xb1c4e58007066a)) (q (w 0xa4c000800d0c06 0x3b12003c003004a 0x144c10c83971ad2 0xc8c01882730296) (w 0x85404f81f704f2 0x8400080251396 0x5c00182b7121a 0x1f42014c007003e))))) (q (q (q (q (w 0x1a7c209802b8302 0xb615b8a470122 0x14041d385990bd5 0x26ac0a5821908c6) (w 0xb413c827504e6 0x1b8c2ef8573061a 0xadc48680230752 0x644460402d8c12)) (q (w 0xb444e8ec5138e 0x8401280010052 0x112c00f83a90dde 0xc16a89e7000e) (w 0x47c0c74029802e 0x377c22d89ab04d6 0xa4067850308c6 0xea4371801f000e))) (q (q (w 0x840018001004a 0x1e0018033002e 0x9340b9401780a6 0x406885fb065a) (w 0x1f2c01587ce803f 0x291c048869f0826 0x2bda012c279056e 0x5c00180e5005e)) (q (w 0x11c23181868053 0x1e2c3c0801f061a 0x85404f81fd04f2 0xa401086031396) (w 0xc1d486e3002e 0x11a014c00d000e 0x462318011019e 0xa400b80050042)))) (q (q (q (w 0x7a015c007001a 0x9c011802b004a 0x177c00085730c12 0x1401082b7121a) (w 0xc0038029002e 0x9e4008801e8047 0x8401189cb013e 0x340038029000a)) (q (w 0x2ab2002c0170006 0x743df82b10336 0x3b2003c0010016 0x101a008c001001a) (w 0x39401b8af708f2 0x1400380010022 0x1602d80038006 0xea003c0030319))) (q (q (w 0xc8c16b806d02c6 0x85404f81f704f2 0xe4000805b1396 0x4600380090006) (w 0x1efc08180cd18f1 0x4400180aa802f 0x63400480390002 0xc00b40098006)) (q (w 0x1c41a800d1062 0x4a003c00b107a 0x1b2008c1a10676 0x25400882bd05ae) (w 0xc003818d00b6 0x2a2003c0010012 0x7f432481a30f0e 0x1764021817f03f2)))))) (q (q (q (w 0x1c005809f042a 0xe00289cb0006 0x7dc2c9855b1d7d 0x1f0c15b822b0d92) (w 0x212442e800101ee 0x3c5758021001a 0xc41780150032 0x298c43040018016)) (q (w 0x84186818d0002 0x2434005882f15d6 0x217400a8019056e 0x3c00d800d1092) (w 0x10440be40018006 0x96c1a880bf052a 0x24c03b807b0a3e 0x70404083b9077a))) (q (q (w 0x4428886106ae 0xc3442b87e50036 0x2c4178aeb0042 0xadc36480910d3e) (w 0x3c00c83a90dc6 0xc424885d002a 0x3bc5094001801a 0x52c2ec867d10c2)) (q (w 0x20bc00082cf0a22 0x3c17180150032 0x2c006800305d2 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h29 h31 h32 h55 h59 h79 h80 h96 h112 h117 h125
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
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
  have good : Claims4 f s2400952 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4009,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1192,Z2111,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨(R u79 Z341 79),Z4111,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u32 Z1401 32),(R Z2273 u76 76),Z3560⟩,⟨Z627,(R u98 Z1740 98),(R (R Z2620 u55 55) u59 59),Z3784⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),(R Z2883 u55 55),(R Z3906 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4028,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u29 Z1242 29),(R u98 Z2152 98),Z3222⟩,⟨⟨(R u1 Z414 1),Z4129,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u29 Z1464 29),(R u125 Z2321 125),Z3615⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1789,Z2665,Z3810⟩,⟨(R u29 Z1037 29),(R Z1984 u55 55),(R (R Z2934 u59 59) u61 61),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z4047,(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,(R u18 Z1303 18),Z2183,Z3331⟩,⟨⟨Z460,(R Z4153 u117 117),Z460,Z460⟩,(R u32 Z1514 32),(R Z2380 u78 78),Z3670⟩,⟨(R u82 Z909 82),(R u34 Z1815 34),Z2707,Z3847⟩,⟨(R u18 Z1095 18),Z2027,Z2978,(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4094 u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3493⟩,⟨(R u79 Z555 79),(R u34 (R u1 Z1669 1) 34),(R Z2539 u117 117),Z3721⟩,⟨Z941,Z1880,Z2776,Z3877⟩,⟨(R (R Z1153 u31 31) u55 55),Z2076,Z3085,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4013,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z1200 32),Z2116,Z3177⟩,⟨⟨Z345,Z4116,Z345,Z345⟩,(R u32 Z1411 32),Z2294,Z3574⟩,⟨(R u79 Z657 79),Z1751,(R (R Z2641 u119 119) u123 123),Z3791⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),Z2901,(R Z3911 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4032,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1254 29),(R u98 Z2160 98),(R u63 Z3265 63)⟩,⟨⟨(R u1 Z423 1),Z4141,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2336,Z3619⟩,⟨(R u18 (R u1 Z840 1) 18),Z1793,Z2673,Z3826⟩,⟨Z1046,Z1997,(R u125 Z2944 125),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4080,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1319 82),(R Z2193 u59 59),Z3339⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),Z4157,(R (R (R Z506 u66 66) u76 76) u78 78),(R (R (R Z506 u66 66) u76 76) u78 78)⟩,(R (R (R Z1550 u78 78) u93 93) u96 96),(R (R Z2404 u15 15) u48 48),Z3684⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),(R (R Z2722 u55 55) u61 61),Z3858⟩,⟨(R u82 Z1109 82),Z2040,Z2992,(R Z3951 u78 78)⟩⟩,⟨⟨⟨Z261,Z4098,Z261,Z261⟩,Z1370,Z2231,Z3500⟩,⟨(R Z562 u76 76),(R u98 (R u65 Z1695 65) 98),(R u34 (R u18 Z2560 18) 34),Z3735⟩,⟨Z960,(R Z1899 u117 117),Z2795,Z3882⟩,⟨Z1158,Z2086,(R Z3093 u59 59),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4017,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1229 u72 72) u96 96),(R u34 Z2128 34),(R Z3200 u61 61)⟩,⟨⟨Z360,Z4120,Z360,Z360⟩,Z1424,(R Z2301 u61 61),Z3579⟩,⟨Z689,Z1765,(R (R Z2646 u119 119) u123 123),Z3799⟩,⟨(R u82 Z1008 82),Z1955,(R (R Z2909 u119 119) u128 128),(R Z3915 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4038,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1277,Z2170,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u65 Z443 65),Z4145,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 (R u29 Z1503 29) 32),Z2348,Z3635⟩,⟨(R u82 (R u65 Z866 65) 82),Z1798,Z2681,Z3830⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z2009 u111 111) u119 119),(R u125 Z2957 125),(R (R Z3935 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4084,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1328 82),Z2198,Z3434⟩,⟨⟨Z515,(R Z4161 u117 117),Z515,Z515⟩,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u112 (R u80 Z2479 80) 112),Z3697⟩,⟨Z925,Z1850,Z2755,Z3862⟩,⟨(R u82 Z1120 82),(R u112 Z2051 112),Z3001,(R (R Z3956 u78 78) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z4102,(R (R (R Z299 u66 66) u72 72) u78 78),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,(R (R Z1389 u95 95) u123 123),Z2243,Z3528⟩,⟨(R Z586 u16 16),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3741⟩,⟨Z964,Z1905,(R Z2804 u117 117),Z3886⟩,⟨(R (R Z1179 u95 95) u119 119),Z2093,Z3112,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4023,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1235,Z2140,(R u125 Z3210 125)⟩,⟨⟨(R Z377 u16 16),Z4125,(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R Z1445 u76 76) u96 96),Z2309,Z3595⟩,⟨(R Z697 u16 16),Z1778,Z2654,Z3805⟩,⟨Z1023,(R Z1979 u55 55),Z2920,(R Z3920 u76 76)⟩⟩,⟨⟨⟨Z139,Z4043,Z139,Z139⟩,(R u18 Z1290 18),Z2175,Z3319⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u29 Z1509 29),(R u112 Z2357 112),Z3642⟩,⟨(R u82 Z902 82),(R u34 Z1802 34),Z2693,Z3837⟩,⟨(R u18 Z1082 18),Z2015,Z2968,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4090,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1341,(R (R Z2217 u111 111) u123 123),Z3458⟩,⟨⟨Z522,Z4165,Z522,Z522⟩,Z1659,Z2511,Z3708⟩,⟨Z936,Z1867,Z2762,Z3873⟩,⟨Z1130,Z2065,Z3015,(R Z3960 u78 78)⟩⟩,⟨⟨⟨Z306,Z4107,Z306,Z306⟩,Z1394,(R u112 Z2255 112),Z3540⟩,⟨Z618,(R u98 Z1735 98),Z2610,Z3763⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),Z2875,(R Z3900 u72 72)⟩,⟨(R u32 Z1184 32),Z2100,(R (R Z3119 u123 123) u128 128),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4010,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u32 Z1196 32),Z2112,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z342,Z4112,Z342,Z342⟩,Z1404,Z2276,Z3561⟩,⟨(R u29 Z628 29),(R u98 Z1742 98),Z2623,Z3786⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),(R Z2884 u55 55),(R Z3907 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4029 u117 117),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1245,(R u98 Z2154 98),(R Z3229 u128 128)⟩,⟨⟨(R u1 Z417 1),Z4130,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R u29 Z1469 29) u31 31) u61 61),(R u125 Z2322 125),Z3616⟩,⟨(R u18 (R u1 Z833 1) 18),Z1790,Z2666,Z3813⟩,⟨(R u29 Z1038 29),Z1985,(R (R Z2935 u59 59) u61 61),(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z4048,(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,(R u18 Z1306 18),Z2185,Z3333⟩,⟨⟨Z469,Z4154,Z469,Z469⟩,(R u32 Z1516 32),(R u63 Z2394 63),Z3680⟩,⟨(R u82 Z910 82),Z1824,Z2710,Z3848⟩,⟨Z1100,Z2030,Z2981,(R Z3948 u78 78)⟩⟩,⟨⟨⟨Z244,Z4095,Z244,Z244⟩,(R (R Z1366 u31 31) u59 59),Z2223,Z3495⟩,⟨(R u79 Z556 79),(R u98 (R u65 Z1689 65) 98),Z2541,Z3722⟩,⟨Z948,Z1882,Z2779,Z3879⟩,⟨(R (R Z1154 u31 31) u55 55),Z2077,Z3086,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1202 32),Z2117,Z3197⟩,⟨⟨(R u79 Z346 79),Z4117,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u32 Z1412 32),(R Z2297 u61 61),Z3575⟩,⟨(R u79 Z659 79),Z1752,(R (R Z2642 u119 119) u123 123),Z3792⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),Z2904,(R Z3912 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4033,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1259,(R u98 Z2161 98),(R u63 Z3266 63)⟩,⟨⟨(R u1 Z424 1),Z4142,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1500,Z2337,Z3620⟩,⟨(R u82 (R u65 Z859 65) 82),Z1794,Z2678,Z3827⟩,⟨Z1052,(R (R Z2005 u111 111) u119 119),(R u125 Z2945 125),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4081,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1322 82),(R Z2194 u59 59),Z3341⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R Z4158 u117 117),(R (R (R Z507 u66 66) u76 76) u78 78),(R (R (R Z507 u66 66) u76 76) u78 78)⟩,(R u32 Z1617 32),(R u112 Z2472 112),Z3686⟩,⟨Z917,(R u98 Z1836 98),(R (R Z2724 u55 55) u61 61),Z3859⟩,⟨(R u82 Z1113 82),(R u112 Z2042 112),Z2994,(R Z3953 u78 78)⟩⟩,⟨⟨⟨Z262,Z4099,Z262,Z262⟩,Z1375,Z2232,Z3505⟩,⟨Z568,(R u34 Z1714 34),(R u34 (R u18 Z2561 18) 34),Z3737⟩,⟨Z961,(R Z1901 u117 117),(R Z2800 u117 117),Z3883⟩,⟨Z1161,Z2088,(R Z3094 u59 59),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4020,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1232 u72 72) u96 96),(R u34 Z2132 34),(R Z3201 u61 61)⟩,⟨⟨Z363,Z4121,Z363,Z363⟩,Z1429,(R Z2302 u61 61),Z3589⟩,⟨(R Z692 u16 16),Z1766,Z2647,Z3800⟩,⟨(R u82 Z1009 82),Z1958,(R (R Z2910 u119 119) u128 128),(R Z3916 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4039,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1282 u93 93),Z2171,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u65 Z446 65),Z4146,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 (R u29 Z1504 29) 32),Z2349,Z3637⟩,⟨(R u18 Z891 18),Z1799,Z2682,Z3832⟩,⟨Z1076,(R (R Z2010 u111 111) u119 119),(R Z2962 u123 123),(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4087,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1329 82),Z2200,Z3439⟩,⟨⟨Z516,Z4162,Z516,Z516⟩,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3703⟩,⟨Z926,Z1852,Z2756,Z3864⟩,⟨(R u82 Z1121 82),(R u112 Z2054 112),Z3003,(R Z3957 u78 78)⟩⟩,⟨⟨⟨Z300,Z4103,Z300,Z300⟩,(R (R Z1390 u95 95) u123 123),(R u112 Z2250 112),Z3536⟩,⟨(R Z588 u16 16),(R u98 Z1730 98),(R u98 (R u82 Z2587 82) 98),Z3746⟩,⟨Z966,(R u34 Z1906 34),Z2859,(R (R Z3895 u72 72) u76 76)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2094,Z3113,Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4024,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u29 Z1236 29),(R u98 Z2145 98),(R u125 Z3211 125)⟩,⟨⟨(R Z378 u16 16),Z4126,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1446 u76 76) u96 96),(R u125 Z2310 125),Z3596⟩,⟨(R u80 (R u79 Z751 79) 80),Z1779,Z2655,Z3806⟩,⟨(R u29 Z1025 29),(R Z1981 u55 55),Z2921,(R Z3921 u76 76)⟩⟩,⟨⟨⟨Z146,Z4044,Z146,Z146⟩,(R u18 Z1296 18),Z2177,Z3325⟩,⟨⟨(R u65 Z452 65),Z4150,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u29 Z1510 29),(R u112 Z2358 112),Z3644⟩,⟨(R u82 Z903 82),(R u34 Z1810 34),Z2696,Z3839⟩,⟨(R u18 Z1083 18),Z2017,Z2969,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4091,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1343,(R Z2218 u111 111),Z3488⟩,⟨⟨(R u79 Z550 79),Z4166,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u34 (R u1 Z1663 1) 34),Z2512,Z3716⟩,⟨Z937,Z1868,Z2767,Z3874⟩,⟨Z1132,Z2067,Z3016,Z3981⟩⟩,⟨⟨⟨Z307,Z4108,Z307,Z307⟩,(R u32 Z1395 32),Z2257,Z3542⟩,⟨(R u29 Z624 29),(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),Z3765⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),Z2878,(R Z3901 u72 72)⟩,⟨(R u32 Z1187 32),Z2102,(R (R Z3120 u123 123) u128 128),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4011,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u32 Z1197 32),Z2114,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u79 Z343 79),Z4113,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u32 Z1406 32),Z2277,Z3564⟩,⟨(R u29 Z637 29),(R u98 (R Z1745 u66 66) 98),Z2624,Z3787⟩,⟨(R u18 Z986 18),(R u98 Z1937 98),Z2897,(R Z3908 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4030,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u29 Z1247 29),(R u98 Z2157 98),(R u63 Z3235 63)⟩,⟨⟨(R u1 Z420 1),Z4131,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R u29 Z1470 29) u31 31) u61 61),(R Z2324 u111 111),Z3617⟩,⟨(R u18 (R u1 Z836 1) 18),Z1791,Z2670,Z3817⟩,⟨Z1039,Z1988,(R (R Z2938 u59 59) u61 61),(R Z3928 u76 76)⟩⟩,⟨⟨⟨Z194,Z4049,Z194,Z194⟩,Z1311,Z2188,Z3335⟩,⟨⟨Z471,Z4155,Z471,Z471⟩,(R (R (R Z1547 u78 78) u93 93) u96 96),(R u63 Z2396 63),Z3682⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),Z2719,Z3849⟩,⟨(R u82 Z1103 82),(R Z2032 u48 48),Z2989,(R Z3949 u78 78)⟩⟩,⟨⟨⟨Z247,Z4096,Z247,Z247⟩,(R (R Z1367 u31 31) u59 59),Z2226,Z3496⟩,⟨(R u79 Z557 79),(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2551 18) 34),Z3724⟩,⟨Z950,Z1887,Z2793,Z3880⟩,⟨(R (R Z1155 u31 31) u55 55),Z2080,Z3091,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4015,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1212,(R u34 Z2122 34),(R Z3198 u61 61)⟩,⟨⟨(R Z349 u72 72),Z4118,(R Z349 u72 72),(R Z349 u72 72)⟩,(R u32 Z1413 32),(R Z2299 u61 61),Z3577⟩,⟨(R (R Z669 u78 78) u93 93),Z1763,(R Z2644 u123 123),Z3794⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),(R (R Z2906 u119 119) u128 128),(R (R Z3913 u72 72) u117 117)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4036,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1264,(R u98 Z2163 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u1 Z426 1),(R Z4143 u117 117),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 (R u29 Z1501 29) 32),Z2338,Z3632⟩,⟨(R u82 (R u65 Z862 65) 82),Z1795,Z2679,Z3828⟩,⟨(R (R Z1071 u93 93) u117 117),(R Z2006 u111 111),(R u125 Z2955 125),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4082,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1323 82),(R Z2195 u59 59),Z3395⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R Z4159 u117 117),(R (R (R Z511 u66 66) u76 76) u78 78),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u112 (R u80 Z2474 80) 112),Z3688⟩,⟨Z922,(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),Z3860⟩,⟨(R u82 Z1114 82),Z2043,Z2995,(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4100,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,Z1381,Z2233,Z3510⟩,⟨Z569,(R u34 Z1715 34),(R u98 (R u82 Z2577 82) 98),Z3738⟩,⟨Z962,(R Z1903 u117 117),(R Z2801 u117 117),Z3884⟩,⟨Z1167,Z2089,(R Z3096 u59 59),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4021,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1233 u72 72) u96 96),(R u34 Z2134 34),(R u125 Z3208 125)⟩,⟨⟨Z366,Z4122,Z366,Z366⟩,(R (R Z1441 u76 76) u96 96),Z2307,Z3591⟩,⟨(R Z694 u16 16),Z1768,Z2652,Z3801⟩,⟨(R u82 Z1010 82),Z1960,(R Z2911 u128 128),(R Z3917 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1286 u93 93),Z2172,Z3317⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1506 29),(R Z2355 u48 48),Z3639⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),Z2690,Z3833⟩,⟨(R u18 Z1077 18),Z2011,Z2965,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4088,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1331 82),Z2205,Z3451⟩,⟨⟨Z520,Z4163,Z520,Z520⟩,(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2488,Z3704⟩,⟨Z934,Z1854,Z2757,Z3866⟩,⟨Z1126,(R Z2060 u72 72),Z3004,(R Z3958 u78 78)⟩⟩,⟨⟨⟨Z303,Z4104,Z303,Z303⟩,(R (R Z1392 u95 95) u123 123),Z2252,Z3538⟩,⟨(R Z590 u16 16),(R u98 Z1731 98),Z2594,Z3756⟩,⟨Z967,(R u34 Z1910 34),Z2871,(R (R Z3896 u72 72) u78 78)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2096,Z3117,Z3998⟩⟩⟩,⟨⟨⟨⟨Z88,Z4026,Z88,Z88⟩,Z1239,(R u98 Z2148 98),(R u125 Z3212 125)⟩,⟨⟨(R Z379 u16 16),Z4127,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u29 Z1452 29),Z2311,Z3613⟩,⟨(R u80 (R u79 Z752 79) 80),Z1780,Z2656,Z3808⟩,⟨Z1027,(R Z1982 u55 55),Z2922,(R Z3922 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4045 u117 117),Z158,Z158⟩,(R u18 Z1297 18),Z2179,Z3327⟩,⟨⟨Z455,Z4151,Z455,Z455⟩,(R u32 Z1512 32),(R u112 Z2367 112),Z3658⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),Z2697,Z3840⟩,⟨(R u18 Z1089 18),Z2018,Z2972,(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4092,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1349,(R (R Z2219 u111 111) u123 123),Z3489⟩,⟨⟨(R u79 Z551 79),Z4167,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u34 (R u1 Z1666 1) 34),Z2513,Z3718⟩,⟨Z938,Z1872,Z2768,Z3875⟩,⟨Z1135,Z2070,Z3017,Z3982⟩⟩,⟨⟨⟨Z310,(R Z4109 u117 117),Z310,Z310⟩,(R u32 Z1399 32),(R u112 Z2261 112),Z3543⟩,⟨Z625,(R u98 Z1737 98),(R (R Z2616 u55 55) u59 59),Z3773⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R Z2880 u55 55),(R Z3904 u72 72)⟩,⟨(R u32 Z1190 32),Z2103,(R (R Z3122 u123 123) u128 128),(R Z4007 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4012,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u32 Z1199 32),Z2115,(R u125 (R (R Z3175 u93 93) u117 117) 125)⟩,⟨⟨(R u79 Z344 79),Z4114,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u32 Z1407 32),Z2281,Z3572⟩,⟨(R u29 Z638 29),Z1746,Z2630,Z3789⟩,⟨Z995,(R u98 Z1938 98),Z2898,(R Z3910 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4031,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u29 Z1248 29),(R u98 Z2158 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z421 1),Z4132,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2329,Z3618⟩,⟨(R u18 (R u1 Z838 1) 18),Z1792,Z2671,Z3823⟩,⟨(R u29 Z1043 29),Z1991,(R u125 Z2943 125),(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4079,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1316 82),(R Z2191 u59 59),Z3337⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,(R (R (R Z1549 u78 78) u93 93) u96 96),(R u63 Z2399 63),Z3683⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),(R (R Z2721 u55 55) u61 61),Z3854⟩,⟨(R u82 Z1107 82),(R u112 Z2039 112),Z2991,(R Z3950 u78 78)⟩⟩,⟨⟨⟨Z249,Z4097,Z249,Z249⟩,Z1369,Z2227,Z3498⟩,⟨Z558,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2557 18) 34),Z3733⟩,⟨Z952,Z1893,Z2794,Z3881⟩,⟨Z1156,Z2083,(R Z3092 u59 59),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4016,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1215,(R u34 Z2125 34),(R Z3199 u61 61)⟩,⟨⟨Z357,(R Z4119 u117 117),Z357,Z357⟩,Z1414,(R Z2300 u61 61),Z3578⟩,⟨Z678,Z1764,(R (R Z2645 u119 119) u123 123),Z3795⟩,⟨(R u82 Z1007 82),(R u98 Z1949 98),(R (R Z2907 u119 119) u128 128),(R Z3914 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4037,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1265,Z2166,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z440 65),(R Z4144 u117 117),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 (R u29 Z1502 29) 32),Z2339,Z3633⟩,⟨(R u82 (R u65 Z864 65) 82),Z1796,Z2680,Z3829⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z2008 u111 111) u119 119),(R u125 Z2956 125),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4083,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1325 82),(R Z2196 u59 59),Z3399⟩,⟨⟨Z512,(R Z4160 u117 117),Z512,Z512⟩,(R u32 (R Z1628 u31 31) 32),(R u112 (R u80 Z2476 80) 112),Z3690⟩,⟨Z924,(R u98 Z1839 98),Z2753,Z3861⟩,⟨(R u82 Z1115 82),(R u112 Z2045 112),Z2997,(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4101,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,(R Z1388 u95 95),Z2239,Z3521⟩,⟨Z580,(R u34 Z1719 34),(R u98 (R u82 Z2583 82) 98),Z3739⟩,⟨Z963,(R Z1904 u117 117),(R Z2802 u117 117),Z3885⟩,⟨(R (R Z1177 u95 95) u119 119),Z2091,Z3111,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4022,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1234 u72 72) u96 96),(R u34 Z2137 34),(R u125 Z3209 125)⟩,⟨⟨(R Z374 u16 16),Z4123,(R Z374 u16 16),(R Z374 u16 16)⟩,(R (R Z1443 u76 76) u96 96),(R u125 Z2308 125),Z3594⟩,⟨(R Z695 u16 16),Z1777,Z2653,Z3803⟩,⟨(R u82 Z1011 82),Z1969,Z2912,(R (R Z3918 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1288,Z2174,Z3318⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u29 Z1507 29),(R u112 Z2356 112),Z3641⟩,⟨(R u82 Z901 82),(R u34 Z1801 34),Z2691,Z3835⟩,⟨(R u18 Z1081 18),Z2014,Z2966,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4089,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1337,Z2211,Z3452⟩,⟨⟨Z521,Z4164,Z521,Z521⟩,(R u32 (R Z1632 u16 16) 32),Z2499,Z3706⟩,⟨Z935,Z1866,Z2761,Z3868⟩,⟨Z1129,Z2064,Z3007,(R Z3959 u78 78)⟩⟩,⟨⟨⟨Z304,Z4106,Z304,Z304⟩,(R (R Z1393 u95 95) u123 123),(R u112 Z2254 112),Z3539⟩,⟨(R Z591 u16 16),(R u98 Z1732 98),Z2604,Z3757⟩,⟨Z970,(R u34 Z1911 34),Z2872,(R Z3899 u72 72)⟩,⟨Z1182,Z2097,(R (R Z3118 u123 123) u128 128),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4027,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u29 Z1241 29),(R u98 Z2151 98),Z3220⟩,⟨⟨Z406,(R Z4128 u117 117),Z406,Z406⟩,(R u29 Z1455 29),(R u125 Z2319 125),Z3614⟩,⟨(R u80 (R u79 Z755 79) 80),Z1781,Z2664,Z3809⟩,⟨(R u29 Z1032 29),(R Z1983 u55 55),(R (R Z2933 u59 59) u61 61),(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z159,Z4046,Z159,Z159⟩,(R u18 Z1299 18),Z2181,Z3328⟩,⟨⟨Z459,Z4152,Z459,Z459⟩,(R u32 Z1513 32),(R u112 Z2369 112),Z3666⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2699,Z3842⟩,⟨(R u18 Z1094 18),Z2021,Z2977,(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4093 u117 117),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2221 u111 111) u123 123),Z3491⟩,⟨Z554,(R u34 (R u1 Z1668 1) 34),(R Z2537 u117 117),Z3719⟩,⟨Z940,Z1874,Z2769,Z3876⟩,⟨(R (R Z1151 u31 31) u55 55),Z2074,Z3071,Z3983⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4110,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u32 Z1400 32),(R u112 Z2266 112),Z3553⟩,⟨(R u29 Z626 29),(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),Z3774⟩,⟨(R u18 Z981 18),(R u34 Z1924 34),(R Z2881 u55 55),(R Z3905 u72 72)⟩,⟨(R u32 Z1191 32),Z2106,(R Z3123 u128 128),(R Z4008 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
