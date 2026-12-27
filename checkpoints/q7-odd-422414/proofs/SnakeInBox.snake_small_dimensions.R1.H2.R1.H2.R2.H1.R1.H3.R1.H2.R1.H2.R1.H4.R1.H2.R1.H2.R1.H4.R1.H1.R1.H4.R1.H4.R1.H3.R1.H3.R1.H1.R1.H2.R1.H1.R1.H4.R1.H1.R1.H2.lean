import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2400950 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 14027448521) (lf 229400) (lf 9518817198302440800262)) (node (lf 811043) (lf 16980353229) (lf 15369420854) (lf 811043)) (node (lf 131953275027624) (lf 9298240007367613317292) (lf 131957099724906) (lf 131953275027624)) (node (lf 1663171) (lf 136905573990584) (lf 1663171) (lf 1663171))) (node (node (lf 11208417415) (lf 6241820755) (lf 1335324) (lf 11208417415)) (node (lf 1368103) (lf 8929278099347788546210) (lf 16643981370) (lf 1368103)) (node (lf 4353710855362368126998) (lf 132507057856721) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 113812943986823) (lf 139104597410012) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 43433863553039) (lf 119311441748119) (lf 12215148598) (lf 43433863553039)) (node (lf 15637881001) (lf 15503777959) (lf 15436636262) (lf 15637881001)) (node (lf 101717040857256) (lf 68727597867123) (lf 101717040857256) (lf 101717040857256)) (node (lf 14564270217) (lf 8658067577) (lf 14564270217) (lf 14564270217))) (node (node (lf 47832447000599) (lf 16711885001) (lf 11677466670) (lf 47832447000599)) (node (lf 279249568330498062) (lf 15906726115) (lf 128657222615126) (lf 279249568330498062)) (node (lf 16912982188) (lf 7986896999) (lf 16912982188) (lf 16912982188)) (node (lf 15906611405) (lf 229392) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 1597575) (lf 1080978823360118984) (lf 475160) (lf 1597575)) (node (lf 1859747) (lf 14832836817) (lf 133053121708086) (lf 1859747)) (node (lf 133602945179827) (lf 1974447) (lf 133057014022256) (lf 133602945179827)) (node (lf 1679555) (lf 8389615731) (lf 1679555) (lf 1679555))) (node (node (lf 11275411590) (lf 16443416787) (lf 524316) (lf 11275411590)) (node (lf 100617059360903) (lf 1941733) (lf 13825065024) (lf 100617059360903)) (node (lf 101167352135846) (lf 64329148555315) (lf 101167352135846) (lf 101167352135846)) (node (lf 127007486173319) (lf 1139544861982818492) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 13892706439) (lf 972895731106496662) (lf 1597603) (lf 13892706439)) (node (lf 96218878664843) (lf 136905372803303) (lf 16644595832) (lf 96218878664843)) (node (lf 4501284810151336230938) (lf 139104664576213) (lf 4501284810151336230938) (lf 4501284810151336230938)) (node (lf 13893214411) (lf 8658034753) (lf 13893214411) (lf 13893214411))) (node (node (lf 12282159239) (lf 14832722075) (lf 15369355310) (lf 12282159239)) (node (lf 11879702695) (lf 1941613) (lf 138552827412566) (lf 11879702695)) (node (lf 4228341815) (lf 7986798647) (lf 4228341815) (lf 4228341815)) (node (lf 423382350740111374) (lf 475152) (lf 423382350740111374) (lf 423382350740111374)))) (node (node (node (lf 1335443) (lf 133605092925651) (lf 14362001432) (lf 1335443)) (node (lf 1482915) (lf 14765719760) (lf 1597498) (lf 1482915)) (node (lf 12416622771) (lf 1892559) (lf 138554706460786) (lf 12416622771)) (node (lf 1876169) (lf 8255332411) (lf 1876169) (lf 1876169))) (node (node (lf 13624270987) (lf 1761367) (lf 1875996) (lf 13624270987)) (node (lf 8486285992611741450374) (lf 531481937547378758) (lf 15704342592) (lf 8486285992611741450374)) (node (lf 1515577) (lf 134706483716307) (lf 1515577) (lf 1515577)) (node (lf 8486466157489704943750) (lf 1056831) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 5570224147) (lf 1777753) (lf 15436374118) (lf 5570224147)) (node (lf 12684992683) (lf 136904835670185) (lf 128656685744206) (lf 12684992683)) (node (lf 35738222026805) (lf 136905641074869) (lf 35738222026805) (lf 35738222026805)) (node (lf 13893197963) (lf 3350935) (lf 13893197963) (lf 13893197963))) (node (node (lf 963870385950048390) (lf 14765670554) (lf 133052584837166) (lf 963870385950048390)) (node (lf 792729753094504590) (lf 139104127639757) (lf 16242221170) (lf 792729753094504590)) (node (lf 4722659250934311747632) (lf 4722911483303528431672) (lf 4722659250934311747632) (lf 4722659250934311747632)) (node (lf 14027448519) (lf 14362001424) (lf 14027448519) (lf 14027448519)))) (node (node (node (lf 9597689991) (lf 133605092909203) (lf 16107044888) (lf 9597689991)) (node (lf 1482925) (lf 106994141370980030466244642) (lf 15435874362) (lf 1482925)) (node (lf 16443187381) (lf 1974385) (lf 16443187381) (lf 16443187381)) (node (lf 1026937276964864194) (lf 4722929499901061333052) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 7453250302387237781643) (lf 4353827965996922093590) (lf 16241279004) (lf 7453250302387237781643)) (node (lf 15637749927) (lf 128108608643271) (lf 16912449600) (lf 15637749927)) (node (lf 66524816023593) (lf 134156727894194) (lf 66524816023593) (lf 66524816023593)) (node (lf 14564335817) (lf 974943) (lf 14564335817) (lf 14564335817))) (node (node (lf 12013756563) (lf 14564384969) (lf 16644333688) (lf 12013756563)) (node (lf 15906349229) (lf 1925227) (lf 138552290541646) (lf 15906349229)) (node (lf 68723570860061) (lf 8121147507) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832738507) (lf 3162467) (lf 14832738507) (lf 14832738507))) (node (node (lf 1269911) (lf 1810645) (lf 12214337590) (lf 1269911)) (node (lf 62125695688721) (lf 139104127393965) (lf 131956831289446) (lf 62125695688721)) (node (lf 576496490458316848) (lf 136905641107641) (lf 576496490458316848) (lf 576496490458316848)) (node (lf 936862535504150670) (lf 16107044880) (lf 936862535504150670) (lf 936862535504150670))))) (node (node (node (node (lf 1138823) (lf 16174948559) (lf 1335320) (lf 1138823)) (node (lf 1368227) (lf 16980353237) (lf 126456051843126) (lf 1368227)) (node (lf 1466419) (lf 1974507) (lf 133056611369066) (lf 1466419)) (node (lf 1728707) (lf 1121530463204868280) (lf 1728707) (lf 1728707))) (node (node (lf 13355901063) (lf 7852433491) (lf 11677319196) (lf 13355901063)) (node (lf 56628540203047) (lf 827491) (lf 16912449594) (lf 56628540203047)) (node (lf 4353710855362368028694) (lf 132506789224625) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 127008023060679) (lf 139104597409980) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 11745222795) (lf 119311441649815) (lf 1335354) (lf 11745222795)) (node (lf 15637749897) (lf 1044962122311188646) (lf 15705071722) (lf 15637749897)) (node (lf 136351858458792) (lf 139104933028083) (lf 136351858458792) (lf 136351858458792)) (node (lf 15638012041) (lf 8658067569) (lf 15638012041) (lf 15638012041))) (node (node (lf 12282159251) (lf 1117012018962530504) (lf 13087653934) (lf 12282159251)) (node (lf 279249568330465294) (lf 15906726091) (lf 131955757547606) (lf 279249568330465294)) (node (lf 4362592315) (lf 7986896983) (lf 4362592315) (lf 4362592315)) (node (lf 1695823) (lf 1335312) (lf 1695823) (lf 1695823)))) (node (node (node (lf 1204363) (lf 1728595) (lf 524312) (lf 1204363)) (node (lf 10773348927599370633250) (lf 1810649) (lf 136351656640566) (lf 10773348927599370633250)) (node (lf 133602945163411) (lf 1925351) (lf 136355548954736) (lf 133602945163411)) (node (lf 1745091) (lf 8389615723) (lf 1745091) (lf 1745091))) (node (node (lf 13423149193) (lf 14832836821) (lf 1597468) (lf 13423149193)) (node (lf 127005875364007) (lf 2007269) (lf 14362001472) (lf 127005875364007)) (node (lf 101167352135830) (lf 4501537042520553046098) (lf 101167352135830) (lf 101167352135830)) (node (lf 127008023044231) (lf 1056891) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 13892968591) (lf 118761685926038) (lf 13825761358) (lf 13892968591)) (node (lf 783720904639398026) (lf 136904835915977) (lf 16913031292) (lf 783720904639398026)) (node (lf 4501284810151336165402) (lf 139104664576181) (lf 4501284810151336165402) (lf 4501284810151336165402)) (node (lf 15772262603) (lf 8657969217) (lf 15772262603) (lf 15772262603))) (node (node (lf 14429642887) (lf 14161633435) (lf 126455514972206) (lf 14429642887)) (node (lf 11879702671) (lf 68727060930667) (lf 15436914790) (lf 11879702671)) (node (lf 4228341807) (lf 7986667575) (lf 4228341807) (lf 4228341807)) (node (lf 423381800648753166) (lf 524304) (lf 423381800648753166) (lf 423381800648753166)))) (node (node (node (lf 1597587) (lf 16309199059) (lf 1875992) (lf 1597587)) (node (lf 1417385) (lf 1859683) (lf 13825065018) (lf 1417385)) (node (lf 12685058227) (lf 1892527) (lf 138555109113976) (lf 12685058227)) (node (lf 1745101) (lf 8255266875) (lf 1745101) (lf 1745101))) (node (node (lf 11476885643) (lf 52232641470487) (lf 15435874332) (lf 11476885643)) (node (lf 8486322021408760414342) (lf 531481937547149350) (lf 16107044928) (lf 8486322021408760414342)) (node (lf 35737953558553) (lf 134706483585203) (lf 35737953558553) (lf 35737953558553)) (node (lf 14027399367) (lf 1007735) (lf 14027399367) (lf 14027399367))) (node (node (lf 10403111059) (lf 66526426882073) (lf 15704809578) (lf 10403111059)) (node (lf 15906218155) (lf 8855486620552901755048) (lf 131955220676686) (lf 15906218155)) (node (lf 35738222026797) (lf 9150688575524852891828) (lf 35738222026797) (lf 35738222026797)) (node (lf 15772246155) (lf 3293523) (lf 15772246155) (lf 15772246155))) (node (node (lf 1269787) (lf 14765605018) (lf 136351119769646) (lf 1269787)) (node (lf 1450033) (lf 139104127639725) (lf 16644874360) (lf 1450033)) (node (lf 576496490592567352) (lf 4722911483302723125304) (lf 576496490592567352) (lf 576496490592567352)) (node (lf 13893198023) (lf 1875984) (lf 13893198023) (lf 13893198023)))) (node (node (node (lf 10134610055) (lf 16309182611) (lf 16241279000) (lf 10134610055)) (node (lf 1876141) (lf 133606435250403) (lf 15704342586) (lf 1876141)) (node (lf 16443220149) (lf 16175177937) (lf 16443220149) (lf 16443220149)) (node (lf 1630279) (lf 4722929499901061201980) (lf 1630279) (lf 1630279))) (node (node (lf 13691363466) (lf 4353854988144777674774) (lf 16643981340) (lf 13691363466)) (node (lf 12416589993) (lf 15638257863) (lf 13826023502) (lf 12416589993)) (node (lf 66524816023577) (lf 134156727763122) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638077641) (lf 974911) (lf 15638077641) (lf 15638077641))) (node (node (lf 14161240211) (lf 16711885015) (lf 16912769148) (lf 14161240211)) (node (lf 8707709976289488486540) (lf 549498535348551754) (lf 14362124374) (lf 8707709976289488486540)) (node (lf 68723839311901) (lf 8121147495) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906480331) (lf 3309923) (lf 15906480331) (lf 15906480331))) (node (node (lf 1269903) (lf 1810637) (lf 13087719478) (lf 1269903)) (node (lf 62126769446929) (lf 9298240007368016167116) (lf 133056342933606) (lf 62126769446929)) (node (lf 680003) (lf 136904835801273) (lf 680003) (lf 680003)) (node (lf 1712209) (lf 16241278992) (lf 1712209) (lf 1712209))))) (node (node (node (node (lf 1204359) (lf 16174948557) (lf 11677319192) (lf 1204359)) (node (lf 1400995) (lf 16980353229) (lf 128655075131446) (lf 1400995)) (node (lf 63225878470707) (lf 1974503) (lf 136355146301546) (lf 63225878470707)) (node (lf 1859779) (lf 136904768684216) (lf 1859779) (lf 1859779))) (node (node (lf 13356032135) (lf 14564368595) (lf 12214255644) (lf 13356032135)) (node (lf 100617059377319) (lf 1876195) (lf 548928) (lf 100617059377319)) (node (lf 101717107957911) (lf 1085497268139327664) (lf 101717107957911) (lf 101717107957911)) (node (lf 118210990497927) (lf 139104597278908) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 13892706443) (lf 118211661586583) (lf 524323) (lf 13892706443)) (node (lf 1400875) (lf 1908841) (lf 16107724912) (lf 1400875)) (node (lf 67624059232299) (lf 136905641320661) (lf 67624059232299) (lf 67624059232299)) (node (lf 8560262142083443769480) (lf 8658067521) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 14429642899) (lf 14832787659) (lf 113261375242286) (lf 14429642899)) (node (lf 279249018239107086) (lf 15772442827) (lf 133055269191766) (lf 279249018239107086)) (node (lf 4362592311) (lf 7986896951) (lf 4362592311) (lf 4362592311)) (node (lf 423382350740144198) (lf 11677319184) (lf 423382350740144198) (lf 423382350740144198)))) (node (node (node (lf 1335435) (lf 12470512450370236071954) (lf 1597464) (lf 1335435)) (node (lf 1384611) (lf 1810641) (lf 138550679928886) (lf 1384611)) (node (lf 819754100241744018) (lf 1925327) (lf 138554572243056) (lf 819754100241744018)) (node (lf 1679561) (lf 8389615675) (lf 1679561) (lf 1679561))) (node (node (lf 5033287691) (lf 16443449557) (lf 13825064988) (lf 5033287691)) (node (lf 127005875298439) (lf 1892455) (lf 1876032) (lf 127005875298439)) (node (lf 101167352037526) (lf 4501537042520553046066) (lf 101167352037526) (lf 101167352037526)) (node (lf 8486430125394151096454) (lf 1056887) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 927837190347636870) (lf 118761685827734) (lf 14362001443) (lf 927837190347636870)) (node (lf 1053936882281627786) (lf 136905372803273) (lf 15369617486) (lf 1053936882281627786)) (node (lf 4501275802401721630746) (lf 139104933028053) (lf 4501275802401721630746) (lf 4501275802401721630746)) (node (lf 13758980235) (lf 3326211) (lf 13758980235) (lf 13758980235))) (node (node (lf 14429905047) (lf 14765670602) (lf 128654538260526) (lf 14429905047)) (node (lf 11745452199) (lf 139104396091627) (lf 15705350250) (lf 11745452199)) (node (lf 4228309039) (lf 2039929) (lf 4228309039) (lf 4228309039)) (node (lf 114912858300615) (lf 1597456) (lf 114912858300615) (lf 114912858300615)))) (node (node (node (lf 873787397950750854) (lf 16309215443) (lf 15435874328) (lf 873787397950750854)) (node (lf 1482921) (lf 63229100089443) (lf 14362001466) (lf 1482921)) (node (lf 16443154611) (lf 1695919) (lf 16443154611) (lf 16443154611)) (node (lf 1876173) (lf 2072701) (lf 1876173) (lf 1876173))) (node (node (lf 13624369291) (lf 4353854988144777773126) (lf 15704342556) (lf 13624369291)) (node (lf 8486322024707295297670) (lf 531481387455791142) (lf 16241279040) (lf 8486322024707295297670)) (node (lf 66524816023607) (lf 133605898215603) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564270279) (lf 1007711) (lf 14564270279) (lf 14564270279))) (node (node (lf 12013723795) (lf 14564384981) (lf 16107462768) (lf 12013723795)) (node (lf 12685025453) (lf 9150634525732254580904) (lf 133054732320846) (lf 12685025453)) (node (lf 35738222026781) (lf 9298262528114529304756) (lf 35738222026781) (lf 35738222026781)) (node (lf 8634004080183119200394) (lf 3342675) (lf 8634004080183119200394) (lf 8634004080183119200394))) (node (node (lf 1269907) (lf 14094516378) (lf 138550143057966) (lf 1269907)) (node (lf 35737416622097) (lf 139104396091597) (lf 16913309820) (lf 35737416622097)) (node (lf 576496490592567344) (lf 136905641238745) (lf 576496490592567344) (lf 576496490592567344)) (node (lf 113813078204559) (lf 15435874320) (lf 113813078204559) (lf 113813078204559)))) (node (node (node (lf 11208351879) (lf 8929188018558074372242) (lf 16643981336) (lf 11208351879)) (node (lf 1876149) (lf 8634112179769926238370) (lf 16107044922) (lf 1876149)) (node (lf 1499191) (lf 16175177905) (lf 1499191) (lf 1499191)) (node (lf 56630687948871) (lf 4722929499900524331068) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 13691617421) (lf 4353854987594686316566) (lf 16912449564) (lf 13691617421)) (node (lf 15637815465) (lf 15504007367) (lf 14362894422) (lf 15637815465)) (node (lf 136901614297269) (lf 133605831098546) (lf 136901614297269) (lf 136901614297269)) (node (lf 14027399305) (lf 778303) (lf 14027399305) (lf 14027399305))) (node (node (lf 14161436819) (lf 136903762043081) (lf 100067235512366) (lf 14161436819)) (node (lf 1433647) (lf 549498535348551722) (lf 15369683030) (lf 1433647)) (node (lf 12685050028) (lf 8121147479) (lf 12685050028) (lf 12685050028)) (node (lf 14832771277) (lf 3187075) (lf 14832771277) (lf 14832771277))) (node (node (lf 1237135) (lf 2072797) (lf 113261912113206) (lf 1237135)) (node (lf 97318457409704) (lf 8855504637150434525356) (lf 136354877866086) (lf 97318457409704)) (node (lf 811075) (lf 136905574121688) (lf 811075) (lf 811075)) (node (lf 62127843434513) (lf 16643981328) (lf 62127843434513) (lf 62127843434513))))) (node (node (node (node (lf 1335431) (lf 16174948553) (lf 12214255640) (lf 1335431)) (node (lf 1466531) (lf 6376054863) (lf 131953610063926) (lf 1466531)) (node (lf 100617462112403) (lf 1974479) (lf 138554169589866) (lf 100617462112403)) (node (lf 1646787) (lf 1121530463204868280) (lf 1646787) (lf 1646787))) (node (node (lf 7305658333200028598407) (lf 14832804051) (lf 475164) (lf 7305658333200028598407)) (node (lf 100616656707719) (lf 1908965) (lf 1597504) (lf 100616656707719)) (node (lf 101717107859607) (lf 1990771) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211393151111) (lf 139104060407996) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 11745222791) (lf 118761685926086) (lf 1335360) (lf 11745222791)) (node (lf 58827831894059) (lf 66528037642343) (lf 16241942642) (lf 58827831894059)) (node (lf 4501284810151336230954) (lf 136905641320629) (lf 4501284810151336230954) (lf 4501284810151336230954)) (node (lf 1663051) (lf 8658034801) (lf 1663051) (lf 1663051))) (node (node (lf 118209782145171) (lf 14832787611) (lf 117659421818926) (lf 118209782145171)) (node (lf 97318524477583) (lf 1062978719843958954) (lf 136353804124246) (lf 97318524477583)) (node (lf 4362592303) (lf 7986798679) (lf 4362592303) (lf 4362592303)) (node (lf 423382350740144142) (lf 12214255632) (lf 423382350740144142) (lf 423382350740144142)))) (node (node (node (lf 1597579) (lf 14430150867) (lf 13825064984) (lf 1597579)) (node (lf 1417379) (lf 1777873) (lf 524346) (lf 1417379)) (node (lf 1089970077883973778) (lf 1925295) (lf 136355683172466) (lf 1089970077883973778)) (node (lf 1745097) (lf 8255332459) (lf 1745097) (lf 1745097))) (node (node (lf 11476787339) (lf 16443482325) (lf 14362001436) (lf 11476787339)) (node (lf 6715398561535624495238) (lf 65427854647335) (lf 15435874368) (lf 6715398561535624495238)) (node (lf 100617260679318) (lf 4501537042520552914994) (lf 100617260679318) (lf 100617260679318)) (node (lf 8486466154191170060422) (lf 1056863) (lf 8486466154191170060422) (lf 8486466154191170060422))) (node (node (lf 1204243) (lf 118211594469526) (lf 14362632278) (lf 1204243)) (node (lf 1053937981793255562) (lf 136905372803241) (lf 126457662455886) (lf 1053937981793255562)) (node (lf 1548349) (lf 139104933028021) (lf 1548349) (lf 1548349)) (node (lf 15772278987) (lf 3178789) (lf 15772278987) (lf 15772278987))) (node (node (lf 118209782145159) (lf 120960373571738) (lf 131953073193006) (lf 118209782145159)) (node (lf 11745419407) (lf 132507057873101) (lf 16108003440) (lf 11745419407)) (node (lf 292768064666533936) (lf 4722911483303528562776) (lf 292768064666533936) (lf 292768064666533936)) (node (lf 14027448523) (lf 13825064976) (lf 14027448523) (lf 14027448523)))) (node (node (node (lf 1543626759) (lf 14430134419) (lf 15704342552) (lf 1543626759)) (node (lf 1876137) (lf 106994141352965631956762658) (lf 1876026) (lf 1876137)) (node (lf 12685090997) (lf 1080992568866095278) (lf 12685090997) (lf 12685090997)) (node (lf 1876181) (lf 4722929499901061333084) (lf 1876181) (lf 1876181))) (node (node (lf 13624500363) (lf 4353854988144777773078) (lf 16107044892) (lf 13624500363)) (node (lf 12416524455) (lf 15638257891) (lf 16643981376) (lf 12416524455)) (node (lf 66524279136281) (lf 134156727894226) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638012103) (lf 1007679) (lf 15638012103) (lf 15638012103))) (node (node (lf 14161207443) (lf 136903762043093) (lf 16241680498) (lf 14161207443)) (node (lf 15906250925) (lf 9150666052578913616040) (lf 136353267253326) (lf 15906250925)) (node (lf 68723839311931) (lf 9298276040562678857908) (lf 68723839311931) (lf 68723839311931)) (node (lf 14027432139) (lf 3318163) (lf 14027432139) (lf 14027432139))) (node (node (lf 1269899) (lf 1810525) (lf 12214288438) (lf 1269899)) (node (lf 62126769446959) (lf 139104396091565) (lf 128658296356966) (lf 62126769446959)) (node (lf 576496490592534576) (lf 136905641238713) (lf 576496490592534576) (lf 576496490592534576)) (node (lf 13893197967) (lf 15704342544) (lf 13893197967) (lf 13893197967)))) (node (node (node (lf 13355835527) (lf 5973385299) (lf 16912449560) (lf 13355835527)) (node (lf 1026919682631073954) (lf 8929260084949279064226) (lf 16241279034) (lf 1026919682631073954)) (node (lf 4353710855362368127014) (lf 16175145169) (lf 4353710855362368127014) (lf 4353710855362368127014)) (node (lf 118211393167559) (lf 139104664395965) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 1171471) (lf 119311441748167) (lf 11678277678) (lf 1171471)) (node (lf 12416524425) (lf 15504007335) (lf 1876163) (lf 12416524425)) (node (lf 136901614297257) (lf 2007157) (lf 136901614297257) (lf 136901614297257)) (node (lf 15638143177) (lf 576527830432333886) (lf 15638143177) (lf 15638143177))) (node (node (lf 1237015) (lf 16711885013) (lf 11677417518) (lf 1237015)) (node (lf 279249568330498086) (lf 549498535348355114) (lf 126458199326806) (lf 279249568330498086)) (node (lf 16912982196) (lf 8121147447) (lf 16912982196) (lf 16912982196)) (node (lf 15906513101) (lf 196624) (lf 15906513101) (lf 15906513101))) (node (node (lf 10335993998) (lf 16980353237) (lf 117659958689846) (lf 10335993998)) (node (lf 131953275027628) (lf 9298226494919463764140) (lf 138553901154406) (lf 131953275027628)) (node (lf 1630403) (lf 136905574121656) (lf 1630403) (lf 1630403)) (node (lf 14027448525) (lf 16912449552) (lf 14027448525) (lf 14027448525))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118228ac215048d 0xfaa28bc0f901f6 0xf9628b83e501ee 0x5da28bc35b0561) (w 0x3ec0bb451981ea 0xb1c1ad836e8a37 0x147e09d81768a3b 0x47a290c35b077d)) (q (w 0x9b2291c165026a 0x3dc0bb4525839e 0x14a60aa84368a4f 0x14ae0b1816508ed) (w 0x14b61ad835d09bd 0x14b427e836709cd 0x11cc1ae84668a5b 0xd6c1af84828a5f))) (q (q (w 0x122c1b484fc8a63 0x31c07045318a62 0x59c0b1845e8a67 0x14de036807e8a6b) (w 0x9320b8c15702e1 0x2c229cc1b30372 0xaca29dc0250346 0x14fe1ad853d858e)) (q (w 0x9322a0c2c706e5 0x44408645438582 0x151e0ab81728a8b 0xcea2a4c27d0971) (w 0x113c00a454b8686 0x58c0ba454d897a 0x116c26580148a9f 0x129c22380148aa3)))) (q (q (q (w 0x124422180148aa7 0xa1414181988887 0x155e0e884a88aab 0x156614081c904e5) (w 0xaa4155815d0745 0x11822adc09b013a 0x6622aec4a9062a 0x12b4254855f83fe)) (q (w 0x1d403b80148ac3 0x6040c1826c8ac7 0xaa415583a08acb 0x11ec22080148acf) (w 0x15a605c809e8883 0x6622b5c04b00fd 0xe241cd456d84f2 0x1374227809e8adf))) (q (q (w 0x13d422d809e889f 0x12541ae84a088b7 0x15ce1a183808ae3 0xe1415583470ad1) (w 0x92a2b4c0830702 0x1142a94575842e 0x20c043812e8aef 0x15ee021807e8af3)) (q (w 0x93a2bbc5770951 0x12d22bec17f0306 0xce22bfc4b706b2 0xf0425b45818686) (w 0x8141484583878a 0xd3416685550332 0x139a2c2c381070a 0x80c28645878792))))) (q (q (q (q (w 0xd0c1be458989b2 0xf1c1e584b68b17 0x6be0bf81ae8b1b 0x10f22c7c1d104d9) (w 0x10ca2c8c15702aa 0x127a2c9c49902aa 0x11d22cac43902aa 0x522cbc42302b6)) (q (w 0x522ccc43f08c6 0x522bcc57d0af2 0xcda225c4bb0896 0x2c22cdc2a50556) (w 0xd8427240b18106 0xaac1bf459d86ce 0xd041b8459f854e 0x168e0ad81728b43))) (q (q (w 0x5642d2c0c70295 0xef41d785188b4f 0x16ae12983708b53 0xe5a2d6c1050291) (w 0x41419645af85d6 0x19400a45b1876a 0xebc2a045b380d6 0x16d60ac814a8a83)) (q (w 0x16de1de83af02ed 0xef4072c0c701c9 0x16ee1da832c8b73 0xed419782330241) (w 0x28415a4233877a 0x16f60ad8174856b 0x16fe1de80f501c1 0x170603480630029)))) (q (q (q (w 0xe622e1c2eb0739 0x4dc09145c5867e 0x17261d7854e8b8f 0x5ca2e5c1330b6d) (w 0xebc2a345cd829e 0x173e0998547877a 0x174609981350839 0xa7a2e9c03704e9)) (q (w 0x38a14fc089054a 0x4d40bb45d58146 0x176619f83a08baf 0xef41d7815502e5) (w 0x47e082811e8bb7 0xe822eec14f0749 0x158c13a45df85da 0x178e11683528bc3))) (q (q (w 0x176619582e90bb1 0x17961d3811b0741 0x9d22f3c3b50655 0xa422f4c1810306) (w 0x12c2cc45eb8406 0x73c13a45ed8092 0x17c616283728bdf 0x146a2f9c0750885)) (q (w 0x11822fac3bd075e 0x3d41fc45f78096 0x37407b85f988de 0x17e61f285f88bf7) (w 0x170a2a0c3b90a81 0xebc13b854902b2 0x1dc2a945fd876a 0x9b4139805b0bff)))))) (q (q (q (q (q (w 0xa1c18684a88c03 0x31c06f46038956 0x181e1f2848f0c0b 0x1812304c3e501c5) (w 0x4dc25b460587ca 0xba41d384b88c17 0x52c16f814f02b2 0x157430284b28297)) (q (w 0xef42478307062a 0x12ac14384a90142 0x12ca301c6030962 0x7240cc46058c12) (w 0x662304c25504b2 0x93c125819f04aa 0x72400a82170c1b 0x111c25684a703a2))) (q (q (w 0x19c0e885528c1f 0x6b2307c6030c1e 0x2ac127824b036a 0xc400a804d042e) (w 0x129c036856300fe 0x183e3078603088e 0x184612c819f0499 0x93c309c26b00fd)) (q (w 0x183c00e8021004a 0x181c258460f8c06 0xef4183830d0966 0x185605484610142) (w 0x16e425883030c09 0x12a41f5848f0082 0xef405484610c2a 0xc0417346058142)))) (q (q (q (w 0xc0c29d802f0126 0x150c2a9829f01de 0x85c10a8199049a 0x9f4113827b0516) (w 0x1fc256860104ea 0xbe25384470ac6 0x1182180c21504e9 0xfc05083bd01ca)) (q (w 0x1b401784b100fe 0x129c22386050ac6 0x92a017c6030c1e 0x123a29dc26f0516) (w 0x85c2a98043005e 0x1b42b1807f0a76 0x183c3018447094e 0x8042b0402f8c0a))) (q (q (w 0x66229dc4a9094e 0x9ec136456184f6 0x183e0ac84288c0b 0x18560108025049d) (w 0x178230bc22b0331 0x180c22384a70c2a 0x12a402485768bc3 0x178410786028aef)) (q (w 0x2cc049803c8c33 0x10c07683130072 0x12da076c27b0ac6 0x17c1c1840b0b8e) (w 0x2dc05c824d06aa 0x2d405781a3012a 0x9f40cc825901da 0xee4300855304f6))))) (q (q (q (q (w 0x111c25684a7077a 0x186401784790142 0x180c2f08215042e 0x4dc08f848e81db) (w 0xee412d840b096e 0xbc23c80a1077a 0x180c2f08215096a 0x3b40108025049a)) (q (w 0x1d403f40ed8c06 0xd041be84b68bc3 0x14fc25b4619867e 0xc2405b84b3070a) (w 0x2d405981b5036e 0xb040f984af035a 0xbc0508447094e 0x2d6012819b01da))) (q (q (w 0x180c10b8065049d 0x129c2238015016a 0x1042dc848e8583 0x74c25880a108c2) (w 0x16ea29fc0ed0582 0xea408284b90682 0x12dc1a9848f02ba 0x25405b82fd070a)) (q (w 0x12bc05982950126 0x81c1f5853f0626 0x85425a82910376 0x74c258824704ca) (w 0x11e425683b904b2 0xb040c7818d016a 0x111c301802f01da 0xbe16080ed0aae)))) (q (q (q (w 0x6641078255048d 0x180c25684a7039a 0x3b4160802f016a 0x7430980ec805f) (w 0x180c01786150042 0x2d602085b8805f 0x3b61de83b50295 0x52e1de83b50b69)) (q (w 0x662160c2e905bd 0xb020e0c22d0382 0xb0625881c7076a 0x129c0eb81ef03a9) (w 0x9c2b142df806a 0x111c25684a70382 0xb7c14883a1005e 0xa1c25481c904d2))) (q (q (w 0x706135824f0956 0xd425381f303a9 0x7cc0ec80ec83e7 0x71c25882c10382) (w 0x3b6214848f00e6 0x70612a82590331 0xa1c13584ab0496 0x73c25684a70952)) (q (w 0xc540ea41f38396 0x9a60f98035094e 0x3c4160c0d502b9 0x76c1d083a70236) (w 0x31c230826903b2 0x12c401780ed018a 0x11e2076c48f03e6 0x4de0988137025a))))))) (q (q (q (q (q (q (w 0xc2416fc5a508c1 0x12bc09b85410966 0x6ac128840b096e 0x158c148824f04b6) (w 0x12a4143826b0956 0x111c25383bd076a 0x7cc2588073005e 0x7240eb81d902b2)) (q (w 0x3b425c8429091e 0x14fc13482de8a7f 0x10a407684b902b2 0x12c403983bd076a) (w 0x93a076c48f03e6 0x6cc0cc41f3834e 0x9a6148824d03ae 0x171a076c0ed00fd))) (q (q (w 0xb7e03083bd0772 0x3b229fc2610331 0x28c16f41f783ee 0x155e02e827085bf) (w 0xee41d785f10585 0x24c0a145a5805e 0xd041d084b88b6b 0x12bc14a85e7067e)) (q (w 0x12c415081370b4a 0x76c0e5840b096e 0x9440e0825b096a 0x934105821504ca) (w 0x12b425383b9049e 0xa1c255802f088e 0x12e22d2c1f70952 0x76413845b98b42)))) (q (q (q (w 0x85c12581c10b77 0x169400f8563002a 0xc422384ad094e 0x12a414384ab01da) (w 0x1ec01340ed83ee 0xa4413981bd0c02 0x12b425381c10332 0x16e20dec0ed005e)) (q (w 0x2540ae85e3074a 0x9c09b802b0126 0x12b41dc83af0c02 0x94425a80ed005e) (w 0x4de0c684b70816 0x4dc076807b04e5 0x83c0de824d04b6 0x4de076826d042a))) (q (q (w 0x4b425b82df08f1 0x8a405f80c30706 0x80429d840b0056 0x12401381f9051e) (w 0xc442ae8601095e 0x12ac14384a904da 0xae076802f026e 0x129c13d81c10499)) (q (w 0x11e205fc02b095a 0xf9402e812f0baa 0x1d425784b304ea 0x17dc2bb8311060e) (w 0x14ec0fc8315007e 0x12ac14384a904f2 0xbc1de802b017e 0x4641aa402b81da))))) (q (q (q (q (w 0x123a05fc37d070a 0xa1c2bb40c382b2 0x85410d807f0956 0xa1c254413784ce) (w 0x92c2b184ab0342 0x3b422384a704ea 0xe6a0d0c02b036a 0x68409b84b50c32)) (q (w 0x6640da81b70186 0x152413c827b0852 0x129c1da83af04ee 0x52a061c02b095a) (w 0x44c0ae4137818e 0xe841d2833905f2 0xa7409b84b90686 0x123c214830d0962))) (q (q (w 0x12a42ae82630352 0x12ac10e82870c02 0x6d4112823f0332 0xa44136807300b6) (w 0x12b425380c304e6 0x30e01580ed088e 0x15820a5c0ed04d9 0x4dc23041a184f2)) (q (w 0x40404980fe8353 0x30c0f8802a81ff 0xb1430c41018952 0xee41da82b10656) (w 0x34407841bd852a 0xe9c08d815d01aa 0xc5c0de84b90742 0x6f6257802f0962)))) (q (q (q (w 0xf94062804101c1 0x6f418782e708c2 0x77c10283eb0966 0x83c25a829f0332) (w 0x52c1058215047e 0xef42b1801f0356 0x3b422384ad094e 0xac06181b30336)) (q (w 0x40414384ab03c6 0x15b2076c0ed04e6 0x30c0d980ed03ba 0xae01584ad094e) (w 0x30e1dc85b1091d 0xaa076c2950961 0x414197410180fa 0x52e24783b9076a))) (q (q (w 0x12dc1c081310241 0x52c19f83410652 0xac02f83bd0772 0x4140ac81468243) (w 0xf401c848f018a 0xe0416881410132 0xcfc1a08619096e 0x11e421483bd076a)) (q (w 0xee41da81210656 0x85408084b508f2 0x6642a4820b04ca 0x12b413d81c104f2) (w 0x129c2d9807700da 0x30a01cc02b088e 0x186413a81d301da 0xf603b8549096a)))))) (q (q (q (q (q (w 0xcf419b81150219 0xf418081d3053a 0x91c0db81a3095e 0x19423c80770072) (w 0x6640e0806d0b66 0x12b4253827904f6 0x16ca01cc02b088e 0x8541368271006a)) (q (w 0xe40158447094e 0x30e0f68246807b 0xac22384a70b65 0x40601c827081db) (w 0x9b2090c1a90961 0xe40768101006a 0xed430c832a81db 0x176416d41018772))) (q (q (w 0xee41da81010972 0xb0c25884af052a 0xa84148802f0376 0x71c0e681d30332) (w 0x12b4253807704e6 0xf425a8039088e 0xac12082450416 0x129c2d980ed041e)) (q (w 0x502017c02b088e 0x30416940398222 0x9d201ec37d0702 0x28c30340ed83a6) (w 0xc5418384af0966 0x12c41de855d0622 0x7442e08479039e 0x111c01582870952)))) (q (q (q (w 0x40601784ab094e 0x52e1da83af0739 0x15240d4c07904e5 0x123c0908428837b) (w 0x9cc0398315061a 0xa1c08081bd0952 0xae015802f0956 0x12c424785fd0851)) (q (w 0xac183830d0966 0xbc25582870952 0xbe100855e8057 0xc3423181370985) (w 0x124421584cb062a 0x9d4136807304fa 0x4861de85328203 0x4bc09580b70161))) (q (q (w 0x10342018014837b 0xcec19f837083db 0xc4c187829c83e3 0x236046801483ef) (w 0x133216fc2070331 0x1532194c4dd050e 0xe82197c44b050e 0xa1c25d4371845a)) (q (w 0xa1c2704383897a 0xa1c1f7439d89a2 0xa1c233440387e2 0xa1c269444788ca) (w 0xd0c1d0453b89c6 0x100c07a84468abf 0x15de01585f9060e 0xc1c1f780f508c9))))) (q (q (q (q (w 0x60c08045a58bf2 0xa9414e41018302 0x1c602b8070853b 0x92a2d8c2750602) (w 0x72c13945b3842a 0x5542a745b98502 0x175622f84230b83 0xe022ecc27d0749)) (q (w 0x92a2f3c37d0182 0x9d22f8c24f036a 0x41c09545bb8b76 0x17f60ab81488bef) (w 0x752300c25b0495 0x180e138826d006a 0xd4a2d1c3c50b45 0x5ca303c1150666))) (q (q (w 0x78417f46138792 0x18661e583be85ff 0xb6e1c582eb05b5 0xb7a29fc25f0a7d) (w 0x17c11d42df840a 0x18760ce823a8c37 0x145a28ec51d08dd 0x187e235846f058e)) (q (w 0xdf2310c04500fd 0xb8419b46238642 0x1896104829085c3 0xefa313c2930561) (w 0x1474235462986ce 0x118c21f85628a3b 0x91c011824a8ac7 0x18b60ce84648c57)))) (q (q (q (w 0xb8c136822f05c1 0x18be2cb861285c3 0x18c631581ad048d 0xa42319c25b0079) (w 0x14d4230463584b6 0x4ac01080b08c6f 0x76c13646398252 0xb840cc863b83c2)) (q (w 0xf2170c46908c6 0x67411a463d8452 0x117a320c4650c7f 0x77c1484643871a) (w 0x96c0cc864583c2 0x94411a46478422 0x82c0f081df0522 0x1926186844708ce))) (q (q (w 0x18f60cc853f0c79 0xd9c186862d0c91 0x111c31f462d88ce 0x191c316863c8c93) (w 0x11ac234846305c2 0x89c31182908c5b 0xbbc0cc853f0452 0xb8423184690c5a)) (q (w 0x854324846685df 0xc34148846504a2 0x11cc1ad82e10416 0x11ac17781df03c2) (w 0xbbc109819885df 0xb86170846308d2 0xb82177c0570255 0x42419c42e18616)))))))) (q (q (q (q (q (q (q (w 0xb241be462d868e 0x191e114837c8593 0x157a324c30d0c61 0xf0c23a864b8aaa) (w 0x1812326c46308d2 0x2e416946058396 0x662327c3850173 0x194623484630c0a)) (q (w 0xcdc19e811506ad 0x145e0ce85168ca7 0xb1c1ad83c706dd 0x195e31484668cab) (w 0x9b232cc25b0c61 0xc0c172803d0456 0x19441a2833708d2 0x19760ce82b08cb7))) (q (q (w 0xdba324c4630c91 0x11bc20282c704a6 0x1924233835b0606 0xcfc235865b08e6) (w 0x9b21b7c651045a 0x1944115833705ca 0x67430f464986de 0x119c16385168c3f)) (q (w 0xc0c232863108de 0x11cc2358463061a 0xdbc19b82930cb6 0xa0c1d0436f8c92) (w 0xf0423a83490a2f 0x194432d847306de 0x15541d0436f85c2 0xdbe185836e8783)))) (q (q (q (w 0xefa30fc61f08cd 0x85430f46498786 0xa4c186846508d6 0x18fa30fc30306de) (w 0x944233844706ce 0x187c239803d0c66 0xdbc10584690662 0xc0c186846508d6)) (q (w 0x187e09d86128663 0x4ba28ec51d08e5 0x66c0f4463f804a 0x196e09981768ca3) (w 0x11d2314c62908d5 0x32c1c680d1074e 0x9ec21f862908be 0xb9c13986370066))) (q (q (w 0x111c0cc81cb04f6 0x11a410a821308ce 0xc341b782e108c6 0xf1c23943318662) (w 0x11bc198836f8c9a 0xa7a170c2e10606 0x22414e429f830a 0x43e043810e853b)) (q (w 0xd4a057c083015d 0xaac1aa43318556 0xa8604482a086a7 0x32a0d8c17f0361) (w 0x21406640cb810a 0x8760c1821c819b 0x6b2059c0830165 0x21c08641ad82fe))))) (q (q (q (q (w 0xd561558356821b 0xbf2042c085019d 0x6040ea40cf8552 0xb4e15382d283ab) (w 0xbea16bc2a705ad 0xa9c16a42fb8552 0xbf6043854485ab 0x178a022c0450bd9)) (q (w 0x2240fb43578556 0x10fe155860683ef 0xa5a0bdc17b0419 0x20414c420d8102) (w 0x5c60b181708103 0x169a119c3650465 0x15f43064297871a 0x15162cf85848533))) (q (q (w 0x22c2c36b077d 0xf3c0454001879a 0xf361ee83d88117 0x21e7c3d707a5) (w 0x20c00a400187a2 0x24604880148107 0x52044c0890029 0x23c00a4087810e)) (q (w 0xf462288014811f 0x521e9c4570029 0x108400a43d788aa 0xf7622c801487b3) (w 0x52210c4530029 0x1c04f401587c6 0x36006809e800f 0x27a008c011013d)))) (q (q (q (w 0x5f4106409f8892 0x2060be8080841b 0x2020bec2a30419 0x61414e40818546) (w 0xa8615282a0841b 0x10fa0fbc2a503ed 0x61404442a38452 0x27e25f809e8113)) (q (w 0xf4a1e8c4c107a1 0x13141eb43d3898e 0xf6621583d887af 0x10821eec4c907b9) (w 0xfb400a43e38986 0x5c61e28170802b 0xa5a1f6c35f0a45 0xc2c170429782d6))) (q (q (w 0x108609282fc85c3 0x180c11681ef0521 0x84c13c833704da 0x118c14e84690332) (w 0x1c043443f85c2 0x4ec2ed4449801a 0x5cc2ee847488a3 0x8140ff831688a7)) (q (w 0x1402b81bc88ab 0x11660ab854e88af 0x101225fc4550521 0x53c23084c38c3e) (w 0x11a42398653074e 0x117c2fe84608a47 0x148c1a184750716 0x1cc081863703b6)))))) (q (q (q (q (q (w 0x16ec19b833d04da 0x64c2368463053a 0x734139452384f6 0x177613182908b4f) (w 0x9ec0c982e108aa 0x10fc2918215087e 0x9ec25f445585c2 0xd9c0ff8640897f)) (q (w 0x72402281f88bc7 0x8d40cd819d08ca 0x178e2f1804586ce 0x178c23085770ba9) (w 0x86c23384bf04a2 0x11ac291820b042a 0x11ba25fc43f05c2 0xdbe0ef820506de))) (q (q (w 0x11d4291c3c508c1 0x178e19b83430bab 0x178c105821b0089 0xa4431a825108ce) (w 0x12fc1d7845506de 0xb84231829d08d6 0xcf2022c43f04f6 0x11921b7c3390452)) (q (w 0x14bc1df443f8622 0x9e40f1860288ab 0xb8423184690332 0x11b416d846e897f) (w 0x11425f843e85b7 0xe9406c80ce887f 0x10fa28bc517097f 0x118c23481990426)))) (q (q (q (w 0x178e182846e887f 0x16f22f6c3e50a3d 0x181e23085fd87ca 0x3400880070b31) (w 0x117c1c983be8c1b 0x18dc170862988da 0xc1416d46418a5e 0x11a423a86530526)) (q (w 0xe9c0a786128527 0x4ec0e381db0526 0x190410a840504da 0x64c02282e108c2) (w 0x11cc21f863704f6 0x5cc0ab845e8527 0x181c21142db8276 0x190623a860788de))) (q (q (w 0x75c136464d860a 0x9ec31a82150cbf 0x2b409e812c8cc3 0x1dc03c859902ba) (w 0x86c314836b08ba 0xbe41d2826d04e6 0x19342af834303b6 0x18dc149866108ce)) (q (w 0x10fc02282e104f6 0xb8618884468527 0x1ac314c1ab049d 0x9b40e680750b32) (w 0x9ec17082150b76 0xa4e022843f0526 0xa4c170c3cb08c1 0xcaa022c0450bc6))))) (q (q (q (q (w 0x165c1cd4293852a 0x11a42b6432b88c2 0xd642d0443f88c6 0x114e09d84530276) (w 0xefa2b6c31108d5 0x14942f1c46d071e 0x10fc312464d86b2 0x36418680ce8cc7)) (q (w 0x16f423a85d90742 0x8a4211846107ca 0x11a40cc86630c9a 0x114238843f08c6) (w 0x4c40bb464d88de 0x14c01a85988cc7 0x92c315826d04e2 0x19342394665841e))) (q (q (w 0x165c261464d8c6e 0x53c2614667872a 0x199c23a82ed074e 0x17ac231860308c2) (w 0x94c22944c3887e 0x130c1148461080a 0x11c423184690332 0x119a229c43f008a)) (q (w 0x66432684530cca 0x11cc21f846308d2 0xe441df44538c6e 0x17362e685d88987) (w 0x118409d82db08ea 0x18dc229822d080a 0x11cc23184690332 0x114e2f6846085b7)))) (q (q (q (w 0x1014230845108bd 0x4ec2fa44238846 0x11cc21182da88a3 0x108e1a0847485b7) (w 0x8222f6c15b0c3d 0x191a30fc2910606 0x824301864d863e 0x187e12f82910c3e)) (q (w 0xc440f7863d04d9 0x10fc148861f0bd6 0x11a40cc82db04be 0xd841df42db88c6) (w 0xe8230fc46b087f 0x18f61a684bf897e 0x178a334c34d0741 0x17422b466b861a))) (q (q (w 0xe9c08d833088af 0x11a4306466d8742 0x19b411583708c1b 0x19be1a5833886e3) (w 0x79401680170001 0x1440bd83d503d2 0x18a2000c2350476 0x344065401780de)) (q (w 0x1461a085ae805b 0x117a1eac39108bd 0x6ac12645af8726 0x19c60d281988c53) (w 0x19ce139805b0439 0x64c13d81cb0c0a 0x5f61e6817c8ceb 0xa44103820505b5))))))) (q (q (q (q (q (q (w 0x11d43338472879b 0x754139466788c2 0x180c10e800b00b6 0xd641ea83be8cef) (w 0x115233cc47308e2 0x19e402283cd04b2 0x1156181846d0b5e 0x115423784530809)) (q (w 0x114e333827d08e6 0x2fa22ac06b0c51 0xc2c30f45af836e 0xbd41d0461f88e2) (w 0x4b4088810e8ccf 0xfc3284679825e 0x662328c07f049a 0x32a33dc25d04ae))) (q (q (w 0x1bc31440cb8066 0x19fe11780be8cfb 0x1a060c782cd017d 0x9b2341c2cb017d) (w 0x49c05746738ce6 0x9341618021016e 0x2be15d824c8043 0xaee1a7813d06fd)) (q (w 0x2fa342c30b053d 0x1902343c18f0376 0x10fc2384641879a 0x9ec16d868308d6) (w 0x11a4229864104f2 0x158c31483168c83 0x75c139867300f2 0xf3414881e30326)))) (q (q (q (w 0x158e30f864104fa 0x8423583610525 0x19dc1be8385067e 0x63c0dd81b30416) (w 0xa842b182db0c06 0x9f4148861f08da 0x11c40f184630c82 0x8623883d508a6)) (q (w 0x119c1b186750bc5 0x118c010853f04b6 0x86238845308d2 0xe121eac13d0701) (w 0x64c16d4563827e 0x76431a42db831e 0x2541a941d983ae 0x18422e45e385a6))) (q (q (w 0xf5230fc13f080a 0x86c19e43d5868e 0x1a0e06c83a48c83 0x195a0eec1dd0331) (w 0x11ac0db82610a2a 0x114c01080450596 0x11d2344c4750c86 0x9841be833f0656)) (q (w 0x114c0108689008a 0xf32195c4750c86 0x9dc303804504c2 0x114c01084750656) (w 0xf3613e82908657 0x9841a1837d0376 0xcac2298021008a 0xcae11285248043))))) (q (q (q (q (w 0xac2229c1c90ce5 0xd3401e4525852a 0xd842b64607831e 0x662321c02108ca) (w 0x19a40cc463d8c7a 0x190c33546698aaa 0x190e238802108ca 0x19ae0cc82f10cd9)) (q (w 0xcda195c22b0655 0x8641254689868a 0x1a2e089810c8433 0x9ba21fc389087d) (w 0x15b2346c24f03ea 0x11c40108465087e 0xbd4336443f88ea 0xd0c28e456d8326))) (q (q (w 0xe4c0a4451d867e 0x33c2ac807308be 0xce40a780d90206 0x8423283a1074a) (w 0xa74183851d08da 0x117e29683be853b 0x19ca28ec27b08a5 0x156629f825b04f6)) (q (w 0xb1c1b9813b08c1 0x964239852f080a 0xc44235825104c2 0x84232830708de) (w 0x91a202c43f008a 0x195c0cfc215033e 0xe2c21f8045080a 0xc34188846d08d6)))) (q (q (q (w 0x1016010846508ea 0x4a221fc5550cd5 0xc4414e446d8206 0xa4418682510c86) (w 0xb6c017840504fa 0x11a4231802108ca 0xa761a783808043 0xbb40cc82250c05)) (q (w 0xb0419242db85ea 0xdd423083cb08de 0x76c1d383a1069e 0x96c12f80450ce6) (w 0x11a423182610a7e 0x84291847504fa 0x11416d8370880b 0xb6e13e846908c6))) (q (q (w 0x14be23983c908c1 0x19ca202c021080a 0x14fc12d825f03ae 0xb6c1e3846e8c87) (w 0x6e4022864308e6 0x148c23a827d080a 0xb6e010846908c6 0x10161e1830708dd)) (q (w 0x97c13e804508a5 0x11d4130853f04b6 0x842348463080a 0xb6e010852f05b6) (w 0x84148827d0ba9 0x1754010445385b6 0xb86170846e8a47 0x187c11e446f8042)))))) (q (q (q (q (q (w 0x67410581170c1a 0xc842358603070e 0x17642ef846705ee 0xd3433286690592) (w 0x11bc16f8205040e 0x11a4231852304fa 0x119416d8021075a 0xb26010852f08a6)) (q (w 0xa4413e840508e9 0xc8410182e08643 0xc8613e85ea85c3 0x8416d82e10591) (w 0x4b4031810e8043 0xec41cc42c98252 0x69c12642db876e 0x93c0fa827485c3))) (q (q (w 0x4ec24541f5842e 0x5c609d8170870f 0x11da1ccc0fb02e9 0xe2c2e14405871a) (w 0x119607b817488a7 0xcda235c3610985 0x1162237c22d044a 0x44c1d244c381ea)) (q (w 0x14be11585608a47 0x1586139805b04d9 0xe9a000c2870001 0xdf22e1c0d501ae) (w 0x178c01e45d58cfe 0x8ac13845df817e 0x16fe06385be8bc7 0x5ca2f1c5e30331)))) (q (q (q (w 0xef41d7860d8266 0x154043461f82aa 0x9cc11381dc8c87 0x45408641dd84ea) (w 0x6b232bc33d066e 0x93c1258665836a 0xcf233fc2170cd7 0x45419e468f842a)) (q (w 0xcf2348c215066e 0x1a4e10a8691021a 0x178a34ac0fb08b1 0x17440b945e38b76) (w 0x5d234bc3bd075e 0x7b234cc3bd075e 0x66234dc41100ca 0x43c095469d8346))) (q (q (w 0x19e40588095016e 0x1a7e0ad84528163 0xe02350c0f70a9d 0x3dc32d45c58b8a) (w 0x1a9615e820c8d47 0xe042f381170281 0x92c00f86648d4f 0x7433c4665849e)) (q (w 0x68c2f146a98162 0x1aae2be824f0496 0xe82356c0f701c1 0x15c03f46af86ea) (w 0x18c2a646b180ea 0xc4410646b380d2 0x1ade359807e8d6b 0x37c0a380a108d9))))) (q (q (q (q (w 0x4a4034864281bf 0x56c3094147825a 0x171e03085c688db 0x55435cc0f502e9) (w 0x6be0da81ae8d77 0x1af609983bd0b45 0x1afe1de83af0a3d 0x1a2e178868b0745)) (q (w 0x6640df82fd06fd 0xcdc02e868b0306 0x11be23783430672 0x174237809d0219) (w 0x11be1a18339066e 0x17423782fd0701 0xbf61a18339066e 0x1432237c27b04e5))) (q (q (w 0x85419b468b8796 0x3400383d28d83 0x1c22146c389e2 0x2ca362c497001a) (w 0x154a059c0f10626 0x12b4003800d0022 0x1b2602385528d8f 0x1b2e230816b091d)) (q (w 0x1b3623c8169091d 0x12aa364c0430d91 0x752367c4af033a 0x1b4613a85bb0096) (w 0x4ba341c6830741 0x11c03f46d380b2 0x2ec05b80f08dab 0x17ce03b85f28daf)))) (q (q (q (w 0x1b1636284970021 0x1b6603680750af1 0x1b2a36dc1f70671 0x1dc36c46cb8a6a) (w 0x12c10b86648db3 0x14dc03680430af2 0x1b7636583130db2 0x50c0548111025d)) (q (w 0xc3c06646df8d96 0x2dc365804701e2 0x1b8600180930176 0x1b74370806d0dbd) (w 0x92c1bc83368dc7 0x19e40fb82150dcb 0x1437186cb0152 0x1b76036857d0dba))) (q (q (w 0x1b74295c52b0d99 0x1b8e08b85d88d9b 0x752059c6d70165 0x1b52373c2750b76) (w 0x1b42bc46d580d6 0x1bae054812e8dd3 0xfea376c2c3062d 0x832377c3ff0682)) (q (w 0xe8a378c303060a 0x78406746f38686 0x1bd617582da83c3 0x7861d181e10749) (w 0x2e237bc555074d 0x1be61bf8381037e 0xd4c116818f0c9d 0xc1416a464f8df2))))))))) (q (q (q (q (q (q (q (q (w 0xb7c14846fb864a 0x1bfe1a783a08dfb 0xdec06081bf05ad 0xb5e13b839a8183) (w 0x57e0af809902c1 0x5861e182eb0b89 0xdee25082530811 0x5a60b4816308f1)) (q (w 0x11c03480a9004d 0x17160418146804f 0xccc380c05d021d 0x1dc03f4703822a) (w 0x58c25386c90106 0x12a40ce82b28e0b 0x1c1402c807f0096 0x28405580a9095e))) (q (q (w 0x58c1dd812b025a 0xbac0ac82da8e0b 0xd0c25984b10972 0x43c383c309061e) (w 0x1c260b18063067e 0xa4437e81bb0171 0x12e40ac82d70173 0xedc1d88343068a)) (q (w 0xcfc21484a7095a 0x9f41a942d782c6 0xb4a1a9c381045e 0xa42385c1bb0612) (w 0x2ac16b870b06a6 0xb1438287090252 0x12ac2148381070a 0x9dc2b742d782c6)))) (q (q (q (w 0x4a40ac80ab0172 0x4541a884b50972 0xec416b83d5069e 0x58c21484a7095a) (w 0x2e61c28381067e 0x1e438185d301e1 0x4b4094814700fa 0xe1405c80a5017a)) (q (w 0x2e60b184a70702 0x1b6c0ce85250969 0x49418784b10aba 0x2f61bb82c5094e) (w 0x6dc0e180270bfd 0x1fc02c830905a6 0x4fc25580bd025e 0x14942584027895e))) (q (q (w 0x12d4254819d061e 0x12c03e812f0216 0xeec25780270d92 0x2e40b184ab02d6) (w 0x822013c313058a 0xa44025c18f0326 0x19da05ec5d5017e 0x70e146867303ae)) (q (w 0xd340e185490521 0xc5418480bd072a 0xdf425384ad061e 0xdf419f870702c6) (w 0x9e0b18429004e 0x2f603a80770105 0x49c05480ef00fe 0x94c25b80b9004e))))) (q (q (q (q (w 0x129c0b482510956 0x14da013c1630816 0x2a4364857900ee 0x92c095812d00ba) (w 0x944013806d0dba 0xaca013c16902c6 0x45409440b98142 0x70e2bc854c82d3)) (q (w 0xb5e12381b70c61 0x1b2a1a8c1fb0521 0x6dc1c24027804e 0x9642974353848e) (w 0xe560ae83a686ef 0x7da150c1850541 0xaa417f41f7830a 0x149603686b285ff))) (q (q (w 0x112222cc3c508b1 0xf0c22944498022 0x15be03786ea88a7 0x1ada2e9c1910d01) (w 0x9741a945ff8a6e 0x1a062b2860286a7 0x181a329c59b0ca5 0xf2c34a4607832e)) (q (w 0x7762f481dc8d2b 0x1ab2351c1650d45 0x167c37c46ad82ce 0x1ade1e2839a8d67) (w 0x8d236ec16701c1 0x159433b46eb850e 0x156612f85588cef 0x149a2f1c5e90bc5)))) (q (q (q (w 0x15f413445e982ce 0x37e0b580de84d3 0x130a04fc09f0891 0xf2c3514449878a) (w 0x19261c586488987 0x22f4c3cb0bd1 0xd5419c400186ce 0x2a433c46a386de)) (q (w 0x1c160ad86b68df3 0x1c1e00780130aa5 0x1b2a2fbc0630bed 0x1b4403f47098612) (w 0x1c2e02c810e8da3 0x13fa386c19d0dd5 0x1aca387c4d9033a 0x42c09747118156))) (q (q (w 0x454385471380c6 0x2f2385c07f0256 0x3bc054807f0e0e 0x1b4602c86d08e2b) (w 0x34407886c90086 0x4bc09f87030d8e 0x46c1878715025a 0x1c5e0b186cb0a56)) (q (w 0x14aa388c7110259 0x1c660b186cb0e2a 0x1b24021805d0da1 0x1c6409780f10da3) (w 0x4f409f86c701a2 0x14ac38487170e22 0x1c460b186cb061e 0x12e430783b70299)))))) (q (q (q (q (q (w 0x314069810f0de6 0x1fc078807300b2 0x4fc08186c70da2 0x14ac096812f027a) (w 0x1c440b186cb061e 0x58c365852b0e2a 0x1b430e84aa818b 0xc4c25780c500be)) (q (w 0xef41dd86cb0aba 0x14ac0b1802702d6 0x51c37086de818b 0x154c00480a900d2) (w 0x14ac0b1807700ea 0xeec30d40d38d96 0x12bc0ce8027077a 0x5ac2ae86cb0626))) (q (q (w 0x1b44097414d82c6 0x34c0a6807f01de 0x58c365830f0a56 0x3bc069807e8c37) (w 0x12ac366806d025a 0x58c365852b0c36 0x1872062c0c501a7 0x178230dc3bd0776)) (q (w 0xeec29e45e180c6 0x64c11386248a7b 0x5f416e4227831e 0xafc19c408b8116) (w 0x5ac0b1846082fb 0x51c054808285bb 0xfac0fe855c8c3b 0xdfa312c16302d6)))) (q (q (q (w 0x5741d246d18236 0x3400883dc8dbf 0xe5a370c4f3000e 0x411a82230442) (w 0x67425884b905d6 0x157418783270de6 0x154c05480690cf2 0xef41dd83b70762)) (q (w 0x1894295802702d6 0x35c06a84a5088a 0x60b182dd018a 0x9e255814d00fd) (w 0x403b81630d9a 0xb743648313095e 0x2ec295813d0d8e 0x58c36684ab018a))) (q (q (w 0x3a4369807e8003 0x31416e806301d6 0x58c25b80010a56 0x2f4031807e8003) (w 0x1c1c0a3808301ce 0x14004861c81ab 0x14dc01340d581aa 0xb74021852b00ee)) (q (w 0x14ac0b180d502c6 0x600082dd018a 0x242a685250af9 0x41b680d2804f) (w 0x316366812a8003 0xc2400081630965 0x15541d2400185ba 0x356129861a81a7))))) (q (q (q (q (w 0x13cc278834109e9 0xbec01d80da81af 0x3400880888077 0x135206dc2a5000e) (w 0xa42073c3fb03fa 0x177a074c1c90a7e 0x85431540eb845e 0x58e0ad8452829b)) (q (w 0x185a0b5c68505cd 0x92c127857d036a 0x7400d812c836b 0x6ec0dc8384803b) (w 0x88e01882728443 0xcb2117c2530ca9 0x56c1cc42dd8712 0x10642fe840a85f7))) (q (q (w 0xef41d78307062a 0xcb613e841f0802 0xbea1cbc07d03f1 0x102a17dc3bd075e) (w 0x10741a084458e0a 0xbec20544a5876a 0xf7c25285d30832 0x66420082150836)) (q (w 0x70413e841f04f2 0x1044206841304f6 0x9dc196840f050e 0xdf419f8444894b) (w 0x102c0ad8696888b 0x6dc0368407088a 0x107c25282470496 0x104420081990382)))) (q (q (q (w 0xa1c13c827b04fa 0x104c1da832d081e 0x1a6a196c277081a 0x82206c23100d6) (w 0x429944458c6e 0x14ae1c885ac894b 0xa261be82890741 0xa24155834d05bd)) (q (w 0x28c08f4289864a 0x126a08fc16d06d2 0x13ea1c7c391071e 0x31c242453386d2) (w 0x3400a455d88ee 0x4400383d0802b 0x1b0a2d6c4eb001a 0x6d413845fd8022))) (q (q (w 0x145230bc2150b76 0x14520dbc1b7037e 0x522312c1b30372 0x41df41498002) (w 0xaac153837c8c6f 0x17ec1f284b28cab 0xf2c1e4850a8bf7 0xb9c18780ca8d0b)) (q (w 0xb9e04c85b48197 0xd6c1d981390115 0xc9c164408b86b2 0x16d622c84948273) (w 0x147234bc00102e5 0xc24271451d8326 0x430684108d37 0xbc14846c388fe))))))) (q (q (q (q (q (q (w 0x1bce17a853e8da7 0x1b0a295c0010a55 0x12ac24a842f02aa 0x1c1e1a183a48d87) (w 0x1b0c25583cb0d35 0x1b0e08281488d37 0x116234bc1550d2d 0x3d41f8471181ee)) (q (w 0x1c5e09984108e2b 0x1c6607b830309c5 0xfb217ec29b05f9 0x17408643ed8146) (w 0x1c760aa842e8e37 0x119c38a800102dd 0x125425587170e3a 0x113a34dc69b08fe))) (q (q (w 0x11aa38bc13d027e 0x153c24a446b8002 0x1c861c986368e3f 0xd3c16981bf0701) (w 0x44c0f042bb8576 0x19ba0f0c099069e 0xa6e14d87238212 0x12aa392c71d0a9d)) (q (w 0x3ec1f845b58b6a 0x16d62da84e887e3 0x1c9e38c83c90e49 0x1512320c10b0c81) (w 0xbd417b853f0e2e 0xb2238bc4bd09ba 0x1c5422c4729814a 0x12ac274830908ce)))) (q (q (q (w 0xfc42da4715892a 0x16d6255871509c6 0x117a38ac72709cd 0x1c9e270845f8726) (w 0xf240008313061e 0xc0c393472b89ce 0xf2424a8001060a 0x1c54233472789ce)) (q (w 0xf2431b47158e56 0x5da31bc4950726 0xe9c17486370116 0x1a840a7815302a2) (w 0x138c38a84e1018e 0x136c39584670e4e 0x9f424a8001089a 0x12ac27383c90b6a))) (q (q (w 0x1384182845e8117 0x119c07b871909c6 0x139c1e4808b0e56 0x22e25584950002) (w 0xd3437e837901bd 0xe841c980c7029e 0x1c5c23384e1074e 0x12f426e83090606)) (q (w 0x37e13e869b092a 0x125438e83cb0e3d 0x22c06f84e30956 0xdd414840df8b6a) (w 0x1c5c14483a1063e 0xfc42714151897a 0x37c079815102a7 0x12ac34d827d0116))))) (q (q (q (q (w 0x10436e408b8b6a 0x22c1d7872481bf 0x15da0a8c4950956 0x22c0a881530612) (w 0xcfc35b408b8956 0xdac1b3848282a3 0x17441c3840682a7 0x1744305840a8513)) (q (w 0xe1e09a852685d3 0x37a1f8c4f10bf9 0x1041f540df81ea 0x56c286444d8952) (w 0x116426c445f886e 0x119e17a86ae88b3 0x5dc05081310259 0x149c22f44db81c6))) (q (q (w 0x4400a44dd82e6 0xe3424e4015800e 0xd341c045278a1a 0x17460aa83e08b6b) (w 0x134a1c3c3c9070d 0x11fa268c4d105d6 0x54e0a984df06d2 0x34003801107b1)) (q (w 0x137c1b184fa8bfb 0x441eb44df8b3a 0x123a006c00d000e 0xd8424140118722) (w 0x14cc244459d86ca 0xe4c28145338b3a 0x1282281c38f093e 0x141208fc50f023e)))) (q (q (q (w 0x126a305c4a10726 0xe2c2514637871a 0xe4c242438b8726 0x31c28046a188ee) (w 0xe3422d46af893a 0xe3428847158d8a 0xe2424f47178722 0x128238bc7170946)) (q (w 0x23238cc47706be 0x3238ec18103a6 0xfcc00a400d89de 0x13a41b384fe802b) (w 0x138c1ae850a8e3f 0x18de1c586368e4b 0x1272393c09f0b01 0x141a395c5010726))) (q (q (w 0x13da31bc38b0c6e 0x19aa396c4990726 0x1cbe096824f004a 0x1cc624c835b0941) (w 0x22215fc2bf0419 0x13ea399c06700de 0x143a39ac35906b6 0x31c283473786c2)) (q (w 0x9405847398946 0x13f239dc4570cf2 0x142a39ac7350e6e 0xd8427c473786b2) (w 0x1cfe1a186b28e7b 0xcc417c82290d01 0x7a2198c3a5074e 0x3e41df80e3055e)))))) (q (q (q (q (q (w 0x167c32782c88e83 0xe261c4845a8593 0x138222dc4310bf9 0x17122fec4f706ce) (w 0x138a327c18103a2 0x10ba3a1c4f906ce 0x51a3a2c43306ce 0x185a3a3c5c5015a)) (q (w 0x1d2610a80770b36 0x135a3a5c0310099 0x3123a6c3fd0082 0x3742fd40c580da) (w 0x9e00780268bf7 0x14622d5c35d0b55 0xa0c28b451982ce 0x145e0c886868507))) (q (q (w 0x171a113c225044d 0x5b41c345c786be 0xe1e1b3865c82db 0x9a2ebc1650bad) (w 0xd2414140278026 0x6e60dc85168507 0x32a1a4c3c90bad 0x1441e940cb85e2)) (q (w 0xf741f183d70aa2 0x3e607c84a480a3 0xf4e09587010e5d 0x145e24c819d0925) (w 0x175e1fd839107d1 0x197620b83930811 0x1252343c183066d 0x94c20b437b86f6)))) (q (q (q (w 0xd04117425389c2 0x128c24f849d0932 0xb72117c409092a 0x9c216ec341052a) (w 0x7043184341842a 0x1ca224ac2150c0a 0x85413644e1812a 0x1b141c883f08e03)) (q (w 0x14241c8849c8e53 0x182c1c982528e9f 0x104252425386f6 0x1d4e13e826c8ea3) (w 0x17a22bac0670ae9 0x154c1eb81ed0276 0x74403b827283db 0x4bc02e86788bd3))) (q (q (w 0x1d5e02185368eab 0x12923acc0630ad5 0x174177475b81ea 0x45608a852280bb) (w 0x92a177c6cf0951 0xe3428b452380da 0xc240de45178e1e 0x1d7608b815c8d9f)) (q (w 0x1d7e02c805b0679 0x19f23b0c38d09b1 0x176c249476384b6 0xac0458287085a) (w 0xc443a381310ecb 0x2400280030ec6 0x1d8e38583808e8f 0xa4201dc15f0075))))) (q (q (q (q (w 0xec13e863d0402 0x14fc3b1813d000e 0xc18680850012 0x3fc0028679014e) (w 0x1e18a80690092 0xe8c27a8137092d 0x11a421884ed02ba 0x274155809b0552)) (q (w 0x1cc183851d000e 0x1c1a003c30d062a 0x17240a7859104fa 0xef41d785bc8077) (w 0x3fe34186de810b 0x128a09bc34304fa 0x4dc01d8427010a 0xac003862d0b4a))) (q (q (w 0x78c3a3830d041a 0x1aec1f74007862a 0x22c143842d0926 0x111c1de83af0056) (w 0xec24943a3800e 0xac04580fb050e 0x2a433c83090a76 0x1c03483a30806)) (q (w 0x3dc0424007800a 0x177c32286f68077 0x19e2042c6fd0332 0x5341268025000a) (w 0x1e003806f04b6 0x4c422385190805 0x7402380490056 0x1c1d7806900fe)))) (q (q (q (w 0x11e0e4853e803b 0x11ba074c0e904e5 0x83c0d2819903b2 0x96c125824d0caa) (w 0x1c004801d00de 0x7635f840e800f 0xe8e143853b01f6 0xe8c18485770d31)) (q (w 0x135c216849302aa 0x1c015808b050e 0x89c10e43a38806 0xfbe28c8446844f) (w 0x1722223c13b0a31 0x1afc20b446f8b22 0x1afc20044ed8a0a 0x16f634c81550876))) (q (q (w 0x16f425086bf0811 0xac2e4c5770b7b 0xe8e1d18315000e 0x1a661d785c10875) (w 0xe9c0a382e702b9 0x70429783550c76 0x166c30a825504b2 0x8540a686910d82)) (q (w 0xe8c00380090006 0x93410786708007 0x1aee00481c10c56 0x14dc147826b03f1) (w 0x69c0f98049049a 0x1be20d3c3a300de 0x1be603786df800a 0xc1d181a7062e)))))))) (q (q (q (q (q (q (q (w 0x50c1e94317841a 0x105c16e841e8e8f 0x10e216ec3b90836 0x10f221cc49f0bb6) (w 0x16843b1c4a30bb6 0x10e61dc83af0872 0x10e409d82dd0829 0x11cc07a869885bb)) (q (w 0xffa20ac3fd0942 0x128c28384d9016a 0x55c0ad8426816b 0x2d61de80b50c26) (w 0x40c09581310c5e 0x1aec2b6841505ba 0x99c1288747013a 0x18540128537049a))) (q (q (w 0x1aa401580a1014e 0x1c00283bd0cf2 0xc1c106800300de 0xe1d183170612) (w 0xb0c18280c10259 0x19f40d582150542 0x1bc00180ad002e 0x166c35d40038746)) (q (w 0x19e2053c2150c0a 0x133402080e30142 0x141de846907e6 0x1be401585f9034e) (w 0xe8c0378003014e 0x102409d8438815b 0x934128846f0942 0x64c302843f0e76)))) (q (q (q (w 0x17e405686bb031a 0x1c00486f90056 0xe8c0378003014e 0xc18580030606) (w 0x93410886708007 0x1e00481c10c56 0x29e0c682f10781 0xebc056c5f90cc5)) (q (w 0xd52060c02b077a 0x9cc13e828b0ad2 0x18e405e80950126 0xc06081290c9e) (w 0xce41b780630202 0x112425040bd841a 0x1afc23983fd0a26 0x9f4196828b0702))) (q (q (w 0x9d413985f90666 0x21c092807703a2 0x18c0808003017a 0x11ba05ec3150056) (w 0x21c07b856504fa 0x3062cc844307ae 0x6f20d3c0770c41 0x69c01580030182)) (q (w 0x83432080bd062a 0x1494143844a817b 0x170424940c18006 0xebc0458287085a) (w 0x14ec015840301f6 0xc3405ec0bd0587 0xa1c22c849285bb 0x9f404580fb062f))))) (q (q (q (q (w 0x74c03b82730806 0x30601580630182 0xc085830f0379 0x9f418b808a86df) (w 0x1dc2bd827307ca 0x3041b7832f03a6 0x2f416e853b0056 0x9ec2c740bd8006)) (q (w 0x1b42be8299010e 0xcf4320859b0006 0x1b433540c1842a 0x30610a80030182) (w 0x83430281c10a45 0x8542cd80c1030a 0x155414840bd817a 0x17d42e883e88183))) (q (q (w 0xc54058429982e6 0x9cc13c821c85bb 0x904369431784ea 0xdbe2b2826d041e) (w 0x115a061c0c304d9 0xdbc16e43a3862a 0x159c005800303a2 0x36419842dd84fa)) (q (w 0x83c33680cf0132 0x712198c27d0c06 0x96c32a436f8052 0xf960e6826c8783) (w 0x5fe0c1817f048d 0x26406c83570bb1 0x172204cc27d06e2 0x15e21abc02b062a)))) (q (q (q (w 0x1b6416e85ff03ea 0x2f4001823100da 0x19ca16ec35703eb 0x14fc303829103de) (w 0x2f40fa851d05ba 0x7be13e85670aca 0x7d60c981db0ce5 0x158418b8077065d)) (q (w 0x7d417180ce85bb 0x7bc16e83710132 0x26600180bd04fa 0x12c33682e30ced) (w 0xb7404c829103ae 0xc05e827d03de 0x139c14384d68133 0x85c0188578819f))) (q (q (w 0x1b64335807f04e6 0x174373403180da 0xe84197837900ea 0x14fc33a81db039a) (w 0x9f416e85670aca 0x1342f041cd8006 0x74c18782e3865e 0xa4430381d70cee)) (q (w 0xc416e8099039a 0x2f4001827d03de 0x2340a185c48063 0x73600180998122) (w 0x73403a83a304e1 0x1b720e6c5e90aca 0xebc02841ef818e 0x7bc3174051876a)))))) (q (q (q (q (q (w 0x7be1de813b045e 0x7bc23981210941 0xac19685f909da 0x1d43ac807f007e) (w 0x2f4018830d00c6 0x74418b4121839a 0x48402881ef80ee 0x2f4018830d0006)) (q (w 0x1a32028c1cd04ee 0x70c22b85750516 0x1b640d3856b00fe 0xc028823100da) (w 0xa1c00e84d680a3 0xac07d801d8116 0x14420181218a76 0x2643ab80b0839b))) (q (q (w 0x1b64013866b042e 0x1440e6823100da 0x116a028c0bd0006 0x23401585990076) (w 0x159418a808f0122 0xc4001855107ae 0x58c015408d8bd2 0xf5c1ec830d07c6)) (q (w 0x2340f782770aa2 0x23601880bd0006 0x41c01580ad0591 0x18c03a8759037a) (w 0xc1de83af011a 0x2360288031017a 0x96c0d385750385 0xc046823100da)))) (q (q (q (w 0x56c0a5408d80a2 0x2b626c842d09a2 0xa1c21782fb09d1 0xac13b81d3015a) (w 0x1dc29d8271062e 0x52e0dc8208815b 0xcbc20182270159 0x3bc3aa86e6815b)) (q (w 0x1d403f804d061e 0xc056800b00c6 0x2e0468031017a 0x93410785af0359) (w 0x1b412d866b0caa 0xc4028808d0016 0x184a005c0bd0006 0xebc14c40318b26))) (q (q (w 0xc1c005404d877a 0x15dc00e802a80a3 0x76028800b0612 0xb8c046c0770b4d) (w 0xa2c2b2801d0a7e 0xca400580030612 0x17b4216401d80a2 0xa1c26c84d7081e)) (q (w 0x2b61de802b0116 0x136426b81710925 0xcb413e808b050e 0x742bb802b0522) (w 0x2f6028800b0612 0xb340e285630051 0x3c009832e8053 0x66401480bc82e3))))) (q (q (q (q (w 0x74148827b04f2 0x5c419481b10016 0x2b200ec00300a2 0x180c114837d0742) (w 0x814181831f0636 0x7416f8279051e 0x2c00181710652 0x19c33f400b80a2)) (q (w 0x70c02186a8803b 0x1b6400e82150a6e 0xc036866b0462 0xc44005c0510016) (w 0x10e0c080468053 0x2c18280290585 0x1461f28680808f 0x19e189874b04e5))) (q (q (w 0xa402386d90a6e 0x50a014c0030016 0x664096809d012e 0xa2c12681a30a86) (w 0x9c014827b04f2 0x11c118800b00da 0xb2c28a85d48053 0x9ec13c81990346)) (q (w 0x195431a817f04fa 0x11c005802904b6 0x11e182800a8053 0x96c0e081df06e1) (w 0x15d411181c2815b 0x1b6429b828f051a 0x8c403680290006 0x12c1858676817b)))) (q (q (q (w 0xc02382dd03ae 0xa3405e80290016 0x2f600583110052 0xc16186d90681) (w 0xa414680bd008e 0x180a001c00b0622 0x1914198400b8cbe 0x1822014c2df0cda)) (q (w 0x30c00540478302 0x159410a825b0c6a 0x13cc2648198817b 0x11720b8c25b04b2) (w 0x121c24684250076 0x187c251403b8006 0x67c0cc41c3887a 0x67e10a859b0382))) (q (q (w 0xf20e6c26503f1 0x16fc23b40eb81d6 0xc601884fc83df 0xac08f80a30169) (w 0xf9c0f7845c816b 0x1040158003090a 0xc23e83e708ba 0xc405a862e823f)) (q (w 0xef420a811f05d2 0x11b427f40b58056 0xc1405a411f8866 0x2d60e0856d0612) (w 0x6042be807904dd 0xc2407e41ef8306 0x25c04d82a90df6 0x11da05ac1ef016a))))))) (q (q (q (q (q (q (w 0x123407ec3e70d2a 0x117c3094223890e 0x3e2113c02b077a 0x150411340f98082) (w 0x10ec2ed84a0844f 0x90403c85e2845f 0xf9c228840684cb 0xac00184870916)) (q (w 0x10dc2ed849c8533 0xa64174804d0056 0x195a05ac0b50056 0x99403a824f0d4a) (w 0x2d410a859b0bc6 0x89c08f40b58006 0x944185802b077a 0x70410a8604823f))) (q (q (w 0x99612a8567087e 0x9941178303023d 0x2d401582890aca 0xf8205ac28b0006) (w 0x9c208fc4370bea 0x2d4148422f80f2 0x56c06b86b684cb 0x13d421886c101af)) (q (w 0x9e40cc82a50556 0xed4132827704f6 0x99605a817f0056 0x99413e85670181) (w 0x92a05ac0b502fe 0x35c21840c1845e 0xa243b240d789ea 0x2d605a80030056)))) (q (q (q (w 0x1362117c61f0925 0x2443514265850e 0x17d41ff4091810e 0xa66001848d026a) (w 0xc1de82890b45 0xb76289843b0587 0x104c1f984510055 0x866032821885c7)) (q (w 0xf82048c0890121 0xed437783ff0e0a 0x24610c809085f7 0x9e40d0819f01ad) (w 0xa44015827704f6 0x2d408083b5079a 0x8fc03d81f881af 0x11c297826d04e6))) (q (q (w 0x11e06b80b50202 0x13cc171830709dd 0x7b2023c0b5008e 0xc542648463060e) (w 0x2d4004800f0026 0x13d435e843081af 0xf3406b81a10902 0xc148802b065a)) (q (w 0xc4113841481af 0x94400183bd0512 0xc1c18883150056 0x12fa018c0d7016a) (w 0x64c195822d060e 0x2d4018827d04c6 0x1a018c0d7008e 0x2440c8818d00d6))))) (q (q (q (q (w 0x1272003c259030e 0x108c23840478c3e 0x99427440918b52 0x10bc143842c816b) (w 0x83417285b081af 0x6d432981a300ee 0x8540a68515000e 0x6440c7818d0006)) (q (w 0x16a42cb400784b2 0xbec1da80910d6e 0x47a048c02b0612 0xa24048819f8586) (w 0x11d2048c02b0006 0x7b601583090b52 0x2440f6851b0a19 0xa2417d83bd075e))) (q (q (w 0x1c01582770006 0xc412c83cd0522 0xc412c83cd05ba 0xc241f740078056) (w 0x100c090802b075e 0xc0158289000e 0x78c2d285bc800f 0x1e0158007062a)) (q (w 0x1a72018c15b0c19 0xe72048c51502fe 0x35c05a853b0d3e 0xebc182830b0122) (w 0x83432b41218056 0x16c41a381410e3a 0xb5c1a9807906fa 0x8640bf8659036a)))) (q (q (q (w 0x4840018215029a 0xa2c13d82790caa 0x5441be412184ee 0x14ea0a8c02b076a) (w 0x56c0a882cd0732 0x35c20180b50332 0x9e432a81210706 0xebc13b828b04f6)) (q (w 0x11f2090c02b077a 0x546001847f050e 0x6d620782870821 0x6d40f6c1330b45) (w 0x35c01583bd02a2 0x1c0908635016a 0x8662db802a8243 0xe042f380390671))) (q (q (w 0x121c0ad81608073 0x4c40998485084a 0xac00183b50432 0x5842e5848c82c3) (w 0xa2c19683070b4a 0xc340f1802b0006 0x5860908007062a 0x27404b81410b3d)) (q (w 0x109414b84768433 0xa5c2044227890a 0x89c03084170802 0x89e00183b90472) (w 0x89c24685cb083d 0x7e410585a50336 0x1cc03d826d0d36 0x98402280e90086)))))) (q (q (q (w 0x18d4148856504a2 0x78c186831502c2 0x1c10c802b0242 0x53c30640e98006) (w 0x18d43838151036a 0xac1de83af04fa 0x832090c0e9000e 0xa2c01c8311061a)) (q (w 0x3a400383430006 0x44c2c040398242 0x1c1c18686b5026e 0x1c07481210072) (w 0x88c02680468073 0x4cc015811f0006 0x5fc0d085d30446 0x9f410c832d0056))) (q (q (w 0x542023c0030516 0x11c06b80b50062 0xcb401583bd075e 0xc601c800704fa) (w 0xc34d8287045d 0x35c0da804782a2 0x1c018863501d3 0x196c01d40318056)) (q (w 0xebc18383150b4a 0xc40f1802b077a 0x19ca01dc27d065a 0xc400182190086) (w 0xec148825f0c6a 0x3c039000e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,516155),(1,1499231),(3,1704031),(5,8634067133876840022210),(6,1080962878159519856),(8,8255332416),(10,98967590600720),(11,1040449725516931207),(14,8486470661088258187398),(16,95663820357678),(19,13087727702),(20,2821381867936002919268140479493997558134063298),(21,778304),(22,103915527168138),(23,1026937277300465858),(30,75264635363109006095352008),(33,1121521666105139403),(34,133604085973038),(35,7896134257302091046937),(37,131955691233486),(38,62128782843960),(40,1053963273178300555),(46,116010826260627),(51,8523386667231867953286),(56,963886330949066886),(64,194621209395299),(65,873790146729820294),(66,41377130281450925208906836815962980540),(67,873796743799586950),(68,124804368777350),(69,1753174),(70,14765629579),(71,873793445264703622),(72,73450766964290252902662348),(76,9150458859502760444038),(79,1026919683100868776),(83,9335151508814030282946),(86,626470808303195313005045358786),(87,1049465721267609750),(88,73148498413213370851410054),(89,55919534564749182701256838),(90,1135024767666978911),(92,752166015937077318),(94,1121529913583304919),(95,76171514204269013838266580),(96,120960776331474),(97,8117540288163309297871),(98,118209782366271),(101,76473229078266168074403995),(102,128654404575370),(103,1117010369157464159),(105,9335151504963860447420),(106,36573806464478319221088278),(107,117661569376284),(109,124806650757288),(111,355820107844632593),(114,3947882487389488463886),(115,1089984367172657233),(116,117661569376321),(117,5111783787408652626005326196048072),(118,129206710386827),(124,4169446089253156413457),(126,819723859242000438),(127,139104597278900),(128,13893132383),(134,100067639189650),(135,133052988022930),(138,139102986346675),(155,139104933011636),(156,828762948831068275),(163,873799495061913738),(164,549472143847866394),(165,76171514204273410609627340),(166,133605160050823),(168,117661569376310),(169,126458199982199),(175,2064573),(177,4612194984015327404061),(180,1103483076057931942),(181,1090000867967975594),(182,544997681681326127),(184,977399330868134008),(189,1522279351851835410),(190,1099011915244781735),(191,14497276099),(207,9150665993196359131192),(208,125359158264002),(211,13892763787),(212,14765605015),(214,1035941177416278150),(215,1035947225669755014),(216,1035945575865442438),(218,117661569376280),(219,133606300901577),(220,1135044011537080521),(222,8486326530506415587462),(224,1026940026482163906),(225,9297717511734572802073),(230,8154411254464099434638),(234,1053955576194228362),(236,136903627743435),(238,1026935627563204762),(240,9335174029561348661427),(246,4611978786491718672409),(247,14765711555),(248,601702334265841999153923293240),(249,968389382498336903),(250,1090001416717254861),(251,1859759),(262,15705358563),(270,1089988771796639890),(272,136903225057464),(281,35063091947850996377903154),(297,1117021364810637401),(308,68916889258322026401718422),(321,9335147007963584700620),(324,136351656190009),(329,36876591452328371157786706),(331,4612167936026263920666),(332,9297717526031445516353),(333,9335147005214604058805),(334,1139547609419415733),(335,16242229475),(336,16242262243),(337,136355885244595),(346,752166015869927494),(349,626472924366146514227314466984),(351,15705333927),(352,12685050033),(353,1116961433440493597),(356,623997044361407791257462694068),(361,1080992019110232232),(362,1117020816129196200),(363,70428415467721786926940354),(365,563013732343996476),(367,1085492868750647490),(368,972895730904776839),(369,125902202478687),(371,16644513965),(372,16643465271),(375,1035945575864393792),(382,9335174031210683621558),(383,1135037413930541228),(384,133605092835482),(400,139104395919567),(404,125908444364895),(420,66524816007216),(424,14765719633),(426,1135043461982617780),(439,70125667467947571359842438),(443,1026942225639727298),(445,136353803870266),(451,468430992672743503),(452,9297969755651815989363),(453,16912441451),(455,15704481907),(458,1139540462862237868),(459,936862535504150679),(480,16711983319),(486,16980312272),(487,3318099),(488,1035908187906162790),(489,599232500181779688614419398806),(490,1121529912375042229),(491,1080944184179867760),(494,1116972981198831736),(497,1053922586415644778),(502,4464575972337149952047),(504,1089970077414260850),(513,117661569376272),(514,100063947743286),(518,118207634554904),(528,101716839293074),(543,626472622208501129054197973186),(544,819735405792378934),(545,80273610948666),(546,11677712430),(547,4722911454161839267857),(550,113253993013263),(551,963869287847886934),(552,4464621024826768957457),(553,563012083009683516),(554,127008090284167),(562,4722875425365827223599),(563,76473745654669620723523789),(565,576523981135003707),(586,601709891971126385897748627650),(594,481917598943272974),(607,9335151511563212128460),(609,508942495712141337),(621,453131393819343980140637315086),(622,76171181649373509183799343),(623,133056343752823),(624,1089972277175771305),(641,16242262139),(650,133605160050886),(651,9298194954321861992519),(652,576496490189807633),(653,4722875425365827190801),(654,133055269953741),(655,4722911454162846089241),(656,4722915988551550877758),(659,138554572234864),(660,1080925487582650427),(661,517946946456313882),(662,136354878636151),(664,136354878374007),(665,133056343490679),(666,11677474879),(667,118209782169742),(668,118211527385238),(669,1080981572138434655),(670,4464621029225151324198),(671,1121521666105114818),(674,9335174030109896622264),(675,563002184586190904),(676,14832074816),(677,1139547611231568050),(678,963850593868234838),(679,576496490458341424),(680,1134987379708313724),(681,80273610948672),(682,1139536064882999490),(683,120958292803731),(684,9187568545176070209730),(685,2072805),(686,1053942371987087403),(687,1139547611231781084),(688,14765605011),(689,1121523865061089449),(690,1802435),(691,16980418780),(694,9335169527061703000269),(695,968374537145409671),(696,136353804116026),(697,1139547611231617208),(698,118761685704851),(701,96217603424395),(702,14430003350),(703,136355683164224),(704,1139547611231699122),(705,16644055165),(706,4722915973707069898807),(707,1117010363989803073),(708,1135022013384884302),(709,1139547611231748312),(710,16644055153),(711,120960373612683),(712,138542827675707),(713,126450682830909),(714,133048557903933),(717,16309330130),(718,126456051982451),(721,562985691710423069),(725,4722911482202070384665),(726,1035926881885814886),(729,133605160050838),(730,1139547609419653304),(732,139103993176218),(733,14094540954),(736,576496490391142429),(737,139102986313901),(739,4464503913093844484121),(741,427877702419480601),(742,9335151449979218280504),(743,4612113896130075877401),(745,9298280542513911234761),(746,76171514204269013838307544),(747,16241352720),(748,16980541628),(750,9150575970139932065992),(751,5111783787408652626005325860470984),(754,139104060407989),(755,136905573990569),(757,132505916866767),(759,129206710821018),(760,118211594494102),(761,10402971706),(762,508958989057720337),(763,101167352160403),(764,131953072807985),(765,16106528815),(766,1053968771004162154),(768,136903627784342),(769,8634067133876638679234),(770,15772303565),(771,9335174029561080512725),(773,136355146326136),(775,68723772203067),(776,118211393167510),(777,544971293200973880),(779,1094500068206264470),(780,4501537040869876047934),(781,3800425643785434161174),(782,7158165463547801387146),(785,9187577559523492823249),(786,133605092892873),(787,1022381993579307078),(788,1040450275608019079),(789,118761685926023),(790,1121529913046130869),(792,69521204589670402503540930),(793,75264635363109006095343816),(794,136903963369680),(795,16913350779),(797,15906521293),(798,5132066196407620016681475903127746),(799,896316943107276935),(800,133605830877331),(801,873796744135131270),(802,15906570445),(803,1121523865061335251),(804,4612217505313006010430),(805,76473745663678469782438082),(806,9187564034979104710865),(808,65289927052778482837356623),(810,16711983320),(811,1094498968359321746),(812,75264118741673954950840514),(814,15704481816),(816,136905506873549),(818,8486470663288824971407),(819,1139544862318362829),(820,76473745632148872733720770),(821,8486470663288824971398),(823,1139544311555596466),(825,1089992070465749194),(826,133056679297229),(827,73148646153821141134328012),(828,1089971726278901906),(829,9187505488733838868674),(832,1053963273178300620),(833,139104597278893),(834,136355549028417),(835,134156727894211),(836,1121529913046376658),(837,1135039056150757441),(839,133605831139506),(840,133605831139509),(841,1094498968694866066),(842,563012080190840849),(843,576496490391207965),(845,14362787926),(848,128655075270710),(851,1121530462130905270),(853,8523422700980447428758),(854,508942495175229454),(855,1080992560945946667),(856,14161174670),(857,9187577558973266985127),(858,15705333967),(860,4722659250934311673873),(862,4612113896129807228953),(864,134156727894231),(865,4501523500931586908186),(866,98967590600762),(867,98967590600768),(868,96217066496064),(869,1425471),(870,14429921343),(871,8892366572059559641222),(872,1121523863249158325),(874,118209245298823),(875,833262149740863630),(876,118209782177926),(877,1099011912761753775),(879,1089971726882881671),(880,1116991675178483832),(881,139104596992181),(882,75264598406562216347639958),(883,1053957775351300234),(884,968374534997622918),(885,4353827965996922167366),(886,594281949577737164738304262310),(888,1974499),(889,76473745654671820283650242),(890,4612208498113751015484),(891,9335115476166841483452),(894,8892357585203820658882),(895,1139547610761887925),(896,133605428486346),(897,16443400371),(899,1139547611231649980),(900,1974335),(901,9039994568394855858318),(902,4353895520541424107599),(903,9298194954321929101383),(904,563012080190840879),(905,133602945056915),(906,1135006073687965819),(907,16913416315),(908,136351656632378),(909,116010692018355),(910,1058457524204880006),(911,1135033564296872055),(912,576525630670880827),(913,1139544311555612853),(914,1117024663345487984),(915,626472924476817994559859818664),(916,1089970077414260859),(917,131957099815024),(918,128658296496230),(919,69521167673662056447795350),(920,136354877857850),(921,1022435325195247754),(922,136355684073591),(923,1117024656970113136),(924,1135035757279698987),(926,1080990362393010288),(927,76473745663680668939780263),(928,174244844882623542533749724119440925270030),(929,1080990368768385136),(930,126458199466012),(932,133605092409483),(934,1117005965338992655),(935,133057014095984),(936,3947959048583220944913),(937,16980263114),(938,1089987120582672534),(941,3947895998188370403342),(942,12685090988),(943,133605830647955),(944,1135020364050055227),(945,1134975282194161720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2400950,get4 s2400950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2400950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc61a186a70e0d 0xd3435386230751 0xe6003800305be 0x7fc1418567005d) (w 0x100201dc0070406 0x17d40ba813302b6 0x44e07d83bd075e 0x7bc16f820f0015)) (q (w 0x10da08fc007051a 0x10c208fc11f0586 0x30208fc11f0586 0xb7c0d081c1041e) (w 0x13d42868207040a 0x47e003811f0996 0xaa090c1b3048d 0xa240cf411f823e))) (q (q (w 0xac08f83190006 0x58414c851282c3 0xa208fc02b023e 0x2c10a820f015a) (w 0x47c13e85650ace 0x4040d04029800e 0x30a08fc0070402 0x4040cc81c1041e)) (q (w 0x47c003820103fe 0x13ba080c0290187 0x80c08084f305c6 0x6e2014c0070052) (w 0x1c13e81a10c4a 0x40612d817f0caa 0x9bc0ec83050411 0x1c32c824b00f2)))) (q (q (q (w 0x40432a80c302fe 0x7b420c411f84b6 0xef42868487086e 0x173c1f441618006) (w 0x75c0d4419f87be 0x47c107817f0332 0x96c32a80070372 0x2bc0148101017a)) (q (w 0x5fc16f85df017e 0x6e408f820f0caa 0x96c08080bd000e 0x1b5c37640af8052) (w 0x8841a78141016e 0xdc10484bf0376 0x91413981d903aa 0xa84001807900fa))) (q (q (w 0x2bc0058039017a 0x1954061817f000e 0x2f6014810104b6 0x50422a82d30709) (w 0x46c0ae8093011e 0x77c04686f70742 0x85c05e85390c7a 0x40405780390016)) (q (w 0x96c32a817f0186 0x2e00380030052 0xa627784c50331 0xaa01cc28d000d) (w 0x2be005808f81d2 0x106405ec6bd0055 0x80c0018487086e 0x2bc0f180070b12))))) (q (q (q (q (w 0x121c09a802a817f 0x30e00180070406 0xcfc11981050939 0xec25f80c30a12) (w 0x142c2628487017e 0xe4005800309c6 0x1c057820303fe 0xac144804c8077)) (q (w 0x67a01dc0030076 0x13600180fd0226 0x13424681c3083d 0x136101800302c2) (w 0x6d405a85cf0925 0x2c34d828702a2 0x4c32b400b8006 0x1a05fc1850306))) (q (q (w 0x2e015800b009a 0x11e06b80470055 0x7fc10182010c79 0x159401d8567000e) (w 0x2e00580af04fa 0xa242a3403b8616 0x168c213404d8006 0xc14483bd009a)) (q (w 0xac00182890ec6 0x85412d80c0809b 0x35c05e8150815f 0x2bc05a81b5015e) (w 0x212057c04d0072 0x30401d815f041e 0x1594003825b0372 0xdf2023c0470077)))) (q (q (q (w 0x65c153832902e2 0x2d61b682ab032a 0x2d401d80470369 0xe601c804d015e) (w 0xe601c830d0015 0x125201dc07701d9 0x159c2b280070c4a 0x11e01c800b04fa)) (q (w 0xc429d8451019d 0x6d413e80030606 0x11c2018007051e 0xac00580390616) (w 0x10342e58440808f 0x1e4035827303a6 0x2c13e802b0006 0x3440b540038072))) (q (q (w 0x2140ef804d8196 0x9a421f820903ba 0x1c02580ad0a72 0x2c13e85670aca) (w 0x85c001829f0072 0xc3c18580c10bf2 0xac00380ad0606 0x2c13e85670aca)) (q (w 0xc3404780470072 0x1e1df80038016 0x932005c2e908f1 0x9340d6801f0036) (w 0x37a00dc06d0a6e 0xb3c2b1402b818e 0x12dc1ad84ae8073 0x21602a8420808f)))))) (q (q (q (q (q (w 0x12ca01ec6550079 0xcda047c3c3078a 0x13e2056c37d0572 0xd6c21d40af86b6) (w 0x135a05ac59302aa 0x12ca05ec4a90792 0xcf2060c58d0d0a 0x30e125865700aa)) (q (w 0x12ca057c0af0a15 0xf2425c40c78a52 0x1192065c5830a26 0x1a2c25c40cf82ce) (w 0x36c393408f811e 0x35e001823481a3 0x8f206dc0030475 0xc11b40e98006))) (q (q (w 0x3f600181e681db 0x792080c00303d1 0xc0f541058006 0x46e00185848227) (w 0x11aa08fc0030ca1 0xc01041518006 0x57e00186488043 0x11120b0c0030e41)) (q (w 0xc30c419f8006 0x6d600185208353 0x12d2001c0030e81 0x6e613e8511078a) (w 0xe041d2811707e1 0xbdc0cc834d0bce 0x70e26384f105ea 0x96c31a85d30341)))) (q (q (q (w 0x76626384f109ca 0x70e1a681c30741 0x1bfc0eec2c1074d 0x12d41e28511063a) (w 0x1bcc19241df8372 0x70a0f2c2df0dfa 0x14fa0e1c18f04be 0x70c37e81e508ce)) (q (w 0xf1428881b903be 0x6e627884c7096a 0x6640e1c1850d0d 0x159c2af834305ea) (w 0xc14302820c83bf 0x70c2cd83370a7e 0x13a41e284aa83cf 0x7ae181820c83d3))) (q (q (w 0x7b627f83c5095d 0xbba0f7c3ad01ad 0x7a40f7870f078a 0x79c1058305060e) (w 0x9840ef825b04a2 0x13d41e284ac83cf 0x132c1e284a683f3 0x866252848e83ff)) (q (w 0xeb406b820b0c75 0xc9407982188447 0xf1425882ef0446 0x1ce407040f383d2) (w 0xffc070c0f50762 0x3ce12880f30972 0xf1426c804107fd 0xb7c0798219889a))))) (q (q (q (q (w 0x1140ff853f0556 0x96c18283070612 0xdd4155826103be 0x1bf2022c30303ce) (w 0x11602286550aca 0x3ce26c83c50951 0x77e022825f0521 0xd140ef831f06f9)) (q (w 0x1160dc804504be 0xc920efc3c50a0d 0x79e04980bb05fe 0x1a40d8c1b106dd) (w 0x1d6c1ff422380da 0x89e2a484a30a0e 0x6600f80190389 0x10a42588297091d))) (q (q (w 0x1fc0398227078a 0x1d240d840198032 0x86400c86cf010e 0x79c0a086410446) (w 0x1bc418283090042 0xe141a383070606 0x98410382cd06fa 0xec40ff81f90342)) (q (w 0x126200cc0450372 0x6200fc43302b2 0x1a02022c04504fa 0xa440c9831f0c8e) (w 0xc0c18386550dfa 0xeb406d407f8aca 0x9340cd810082b3 0x6e618980208363)))) (q (q (q (w 0x47429983bb0986 0x14ca0e2c41b096a 0x714284811d060a 0x137c13e8634838b) (w 0x81433441e7860a 0xbdc0f38205840e 0x13c42a2813d07e2 0x137c12d8039098e)) (q (w 0xe60e28489060a 0x80c16f820f0cb1 0xe42e984c709e2 0x79e18284df04b6) (w 0x762103c1a10c69 0x13ec1b3803903ce 0x15540754039860a 0xe02075c4c709e2))) (q (q (w 0x19e20b4c13d02d2 0x6c0d6805b004a 0x14e43198229005e 0x93401c84c709e2) (w 0x714244806d0496 0x135200dc4df04b6 0x99c30880e7023e 0x92c00d863501d6)) (q (w 0x142426f825b00da 0x6e0e284890072 0x14241d68595019d 0x6c1dd81b90072) (w 0xc14284401b896a 0x6c25a873501f6 0x147c20d402587f6 0x12d428783bb004a))))))) (q (q (q (q (q (q (w 0x82200dc3ad0036 0xb82012c3a70c8a 0x59c0d4403980de 0xbc402683a681cf) (w 0x9b4139820f0332 0x13627884c70aaa 0x402075c3510209 0xcfc2d541a983fa)) (q (w 0x44e0e38112835b 0x23a0dcc001091d 0xc9c2ac41c5860e 0xffc10c80e083b3) (w 0x12e41d883090042 0xc9c33a81c5011e 0x7fc29f825b0032 0x38604781f90196))) (q (q (w 0x11820f3c6b10439 0x3841e282190612 0x44c0ec4219811e 0x7fc04780f30032) (w 0x96c177821903f2 0xc1407083c50196 0x96c29f851d011e 0x6419381f903fe)) (q (w 0x12c2070c0cb011e 0x175403f411383be 0x64070832703f2 0xe1a0ecc0cb011e) (w 0x44c14a81d9058a 0x3cc182830303da 0x23c00c81e9038a 0x193414840f38196)))) (q (q (q (w 0xc1431881a10dfa 0x6419385d3060e 0x7fc06580e101e6 0xf3200cc08f03f2) (w 0x5fc0608655005e 0x181a047c3070032 0xc1c06080190622 0x302047c25b011e)) (q (w 0x123a047c08f060e 0x302065c4a10792 0x12d2070c0190642 0x1b1a079c5090796) (w 0x17ac006c00d0796 0x179c1c08683022e 0x641a6827f074a 0xa442b2802e8227))) (q (q (w 0x6432a811304fa 0x98406040e181c2 0x14141e484b08227 0x1b841e486c6838b) (w 0x384183811283b3 0x9f42b3853e83bf 0x6040e483070182 0xce20c0c01901c2)) (q (w 0xbe435a815d022a 0x192c1a18707014e 0x15942b386730332 0x23c060827d04be) (w 0x60400c81df01c2 0xf242a9408f860e 0x129c0cc40a787ba 0x38601483cb095a))))) (q (q (q (q (w 0x60624e83cb091d 0x72621b83cb0851 0x77e20c83cb0815 0x7a625583cb09c5) (w 0x1a020f6c5870955 0x7fe11281f98606 0x3f210cc33f0525 0x4c0534223807e)) (q (w 0x3f2053c009001e 0x18423c40fd889a 0x18424542278816 0x89e11383c9083a) (w 0x23c0c9822b03fd 0x2e144800a83ff 0x704115c27d0ced 0x8be053808f0032))) (q (q (w 0x27404b809b03b1 0x8ce142856c83b3 0x7641198303045d 0x62117c1ff0032) (w 0x96c0ff808f0456 0xb040f2422b845e 0x199c0ca818906ea 0xbd414285e5074e)) (q (w 0x7fc117822b0032 0x17940ae41958606 0xb540498019074e 0x6541938045055a) (w 0xf2425741e5837e 0x1140f2830509fa 0x7720f2c195064e 0x79419280190bca)))) (q (q (q (w 0x129406541dd851e 0x7fe047874c83cb 0x11425b80f507f9 0x7fc0f28195064e) (w 0x6541938045038a 0x5620f2c3b10042 0x5661e4808f05de 0x5741d282a30c05)) (q (w 0x29c0478019025e 0x28407280ca83ff 0x71400c872303fe 0x17c11383b10042) (w 0x113418286f102b2 0xec401081e50792 0x7b417b808f04a2 0x640ee82f50382))) (q (q (w 0xc9c02280a703b2 0x9f41818309032a 0xf2c27c40458032 0x12940c040cb895e) (w 0xfe402080450bf6 0x1b0c24340e5808a 0x16ec03980750c3a 0x32c0ce81ef0416)) (q (w 0x3cc1bc814f0626 0x76c2af83a1074e 0x6240f482510756 0x3940108181011a) (w 0x38414283b10796 0x30412d825f0226 0x1b6a0acc0450032 0x19cc1a18137022a)))))) (q (q (q (q (q (w 0xec4072802102b2 0x384142818904b6 0x11408980c104be 0x11e2072c3cb0032) (w 0x1ec38581810a56 0xe841bc80f300f2 0xe9c2dd8073029e 0x384142825b03ea)) (q (w 0x11408980c104be 0x79a03dc0e50032 0x1437582ef00ce 0x1ec105826b043a) (w 0x94404783ad0ce6 0x384142825b03d2 0x6408980c104be 0x832033c04501ca))) (q (q (w 0x45c2c0837f056e 0x1c1c1a18137022a 0x30412f80e1050a 0x19c00c80450226) (w 0xf2c269406785b2 0x19d203dc08f0952 0x1404072c2f10abe 0x384142825b0796)) (q (w 0x6408980c104be 0x566022807b00ce 0x19c0ac80e50961 0x97c070828500f6) (w 0x114060811304b6 0xbbc07540458032 0x9ac0ea82490616 0x6cc0e3807700f2)))) (q (q (q (w 0xa4404781d70412 0x19e00c804504fa 0x7540a080370dad 0xc3c364834f00da) (w 0x85c110837d049a 0x75c00c8045011e 0x79a070c1b30376 0x12c0fd80e10446)) (q (w 0x8240dd858b038e 0x114148808f03ae 0x9f403382710182 0x3f401040678032) (w 0x23c1d881c700ce 0x6413e829103f6 0x7ec0d84067808a 0x19c13980790522))) (q (q (w 0x23c1d88021089a 0x386022801904fa 0xc601883d5026d 0x11400c827d0182) (w 0xf410c84b081cb 0x38429c830f0196 0x39407986730c52 0x82c03b80790aa6)) (q (w 0x19c13682730ac2 0xeac13e82910096 0x1140478019075a 0xc3c010404b8182) (w 0x3861a786e280cf 0x9cc087863f0db1 0x15d4036824d04d2 0x12c1e5804509de))))) (q (q (q (q (w 0x38400686830686 0x3840a080c10032 0x5ba072c0190182 0x6040aa830f0bf2) (w 0x19cc0eb86770392 0x34341834301ca 0x23c1d8813101c2 0x11414880190182)) (q (w 0x11541eb400d8096 0x75c2b08673011a 0xe14110820905a6 0x304047800d0ae6) (w 0xf2c02282910032 0x14e4012400d8096 0x23c139807902ba 0x9600c80450522))) (q (q (w 0xa8401b80b30dd9 0x1c741eb80bb016e 0x1ac0d981bb0442 0xa4036806500fa) (w 0x23c01281d704d2 0x179c1a18093012a 0xa4427780c10032 0x3402583cb008a)) (q (w 0xc3c0518020804b 0xc2c03080cb0246 0x8842b18131090e 0x75c01486770376) (w 0x77c01281e90ce6 0xeb400685e70686 0xf2c060808f0762 0x6402282910096)))) (q (q (q (w 0x1a0c3ae8380801b 0x64006834d0bb2 0x6413e80c1008a 0x960bf84bc801b) (w 0x9b414881d703f1 0x114047801904fa 0x11413e807e8053 0xe8201bc00d0032)) (q (w 0xa4437e82290636 0x764053827d0052 0x64022800d006e 0x12ec1028290801b) (w 0x2f40228019099a 0xc6c006807b011e 0x114006807b0522 0x1c006c01904fa))) (q (q (w 0x41c880068033 0xde08b86d08053 0x1102022c1350c25 0x87c0bd404b80ea) (w 0x1c5a03cc0db01d2 0x59c0dc407b84fa 0x16d203fc00d000e 0xe3427f408f84be)) (q (w 0x14fc1c240938932 0x124c18a86ca814f 0x90c0d740b38002 0x2f605980068177) (w 0x34a060c1db074d 0x1602065c18f069a 0x34e31b8503057e 0x39624783930961)))))))) (q (q (q (q (q (q (q (w 0x1b404581ad02f9 0x19741d580e50276 0x4a4069860b0256 0x6b419c40f38a06) (w 0x182c09d80f3041a 0x1b4045865d01a6 0x140c07281290256 0xafc33740f38756)) (q (w 0x140c31b80b70286 0x7c207ec36d01e6 0x4c41d980ed0416 0x4bc036808b01e6) (w 0x3f61d5850301fa 0x2dc0a1834b0dc5 0x3cc2818637025e 0x1b412980fc816f))) (q (q (w 0x2de1b680b700be 0x22c079c25101d9 0x82c10a805f0b16 0x83419d812f056e) (w 0x182c2c0834301a6 0x18dc28183b3016e 0xfa41c983f6816f 0x109c1c9843481a7)) (q (w 0x43e12a817081fb 0xa0a089c343066d 0x9ec04641238326 0x16002801c811b) (w 0x32a00ec3cb019d 0x163c02840cb832e 0x33e0bf863080a3 0xb5a095c6550ba9)))) (q (q (q (w 0x186c059413782fe 0x35606a80b28283 0x13720acc3c706e5 0x7f4001416f82ce) (w 0x5c60b384da8007 0x2ea0bac00d02e9 0x62c06540bb8046 0x5ee1e381b48197)) (q (w 0xa0bec13d0575 0xcfc19d40038082 0x17320bfc20b0b56 0x140c1db83ab0686) (w 0x1a8432e81330c6e 0x5fc0764181816e 0x18428183b30756 0x2dc350865d0266))) (q (q (w 0x8c40c082530c16 0xc4434040ed81ca 0x1d40d580888267 0x8543a48617049e) (w 0x14c035808882ff 0x1461cf805104e2 0x85438080c10265 0xaf4127805104fa)) (q (w 0x854347833b041a 0x2dc076869b0c6e 0xc240cf40518a06 0xfd401584ce816f) (w 0x216042833a8057 0x1282056c3450159 0x27a060c4090276 0x1604383855f01b2))))) (q (q (q (q (w 0x13e0278656813f 0x1262076c22d06a9 0x157a099c47706d2 0x128a06cc70701b2) (w 0x6062c8842702b6 0x27404b809b0e51 0x72c14086728317 0x72c02641938326)) (q (w 0xc2c33d825d053e 0x64c281404d898e 0x140c263804d0a7e 0x19ea026c18b0e2e) (w 0xcc339816b05e2 0x74c1368273044a 0xe9c016816a8327 0x64c016c1cb05e2))) (q (q (w 0x140c187853f0502 0xe44248818b0e2e 0xc3c016404d809a 0x5ac14085b90066) (w 0x140c0e5871705e2 0x12441c884c6805b 0x134070829c8067 0xbcc0ae40e18e2e)) (q (w 0x6ec0cc86690196 0x1c5c281807b0522 0xcc016804d0316 0xe4425a402d81c2) (w 0x146c2eb4033891e 0x4c43a783b70756 0x13401683850066 0x1232016c5030606)))) (q (q (q (w 0xe3425c4033880a 0xedc0208066809b 0xc0c31b40678c6e 0x156c2aa407b84fa) (w 0xb4c14d82fc8197 0x15ca04ac095006e 0xe3420440e1837e 0x82c027416b883e)) (q (w 0xc9c1d980e900f2 0xecc1e78627005a 0xf6c04082b0809f 0xe2c0168327009e) (w 0x22c01980610766 0xec0a3403384fa 0x61c31b82b30142 0xb141d980e90416))) (q (q (w 0x22c18685170126 0xb431b82cb036e 0x17c05c812c8077 0xecc0b580330076) (w 0xc3428b8093058a 0xb2c0db808b0c6e 0x1452019c27d005a 0xc2c28b808b04ba)) (q (w 0xee31b802d0336 0x29a027c7610925 0x61c0c681910066 0x132c1c684908067) (w 0xe3427a81a100c3 0x1454045407984fa 0x82040c19b0a2e 0xeac18784b902de)))))) (q (q (q (q (q (w 0x1ec13e8637076e 0x1e40198131071a 0x128c2d1848e80f3 0xcc09883b7084e) (w 0x125c13e80610342 0x26c38a403380f2 0x24a03cc09d012e 0x181410583b30e1a)) (q (w 0xc3402782510a7e 0xc2c31b806100f2 0xe341ff407b8c6e 0x72c33d409387d2) (w 0xb403d808b0e02 0x1e403086370066 0x14c044833c80f7 0x74c12582710c86))) (q (q (w 0x2e638082150c56 0x3aa074c2e50c6d 0x13c0e3807b0066 0x66401d8637039e) (w 0x1e407486890077 0x73c0e5802d00c2 0x84c01d40e98c6e 0xb4030807901d2)) (q (w 0xee31b81cf0396 0x24c02780670351 0x84c37e802f0a4e 0x1ec03c829104da) (w 0xec016803300c2 0xc2c18680808077 0xb431b807b0076 0x13e0ae87068077)))) (q (q (q (w 0xcc06c8051022a 0x179a033c02d0076 0xd0c0e185670a7e 0xec2af806705e2) (w 0x25203cc033005a 0x34408b803701c2 0x159c03382ed00f2 0xec06c855f0e0e)) (q (w 0x562016c02d0066 0x72c0e04033858e 0x40c347820d0172 0x1c0413880730292) (w 0xde10a84c109d6 0x21c298867b0299 0x16ec0e980550e66 0x52403983010c2e))) (q (q (w 0xcdc19d820d0206 0xdc13b839b067e 0xe3426084eb042a 0xc8c1694037875a) (w 0x9f42e1403b8376 0x10c4215855480cf 0x1e6165855480e7 0x1ee21681550951)) (q (w 0x13e39180d9009d 0x20624d82950931 0x123a049c0750bdd 0x11c003404d809a) (w 0x13e204ac1b9001a 0xc3427b830708a6 0x1ae41fa40d189fe 0x13fc0ad8167001a))))) (q (q (q (q (w 0x12ba06cc27d0866 0x38625583670622 0x2f600681e30179 0x386070830d01ca) (w 0xe205ec02d0179 0xc542fc40e984b6 0x1d142e0849881d7 0xc1c07580bd06ce)) (q (w 0x22c0708311001a 0xc3428140bd81d2 0x1e016800681c3 0x2f4128803904a5) (w 0xecc32e813b02b2 0x2f430582c701ca 0xc4439683070e56 0x24c0284039861a))) (q (q (w 0xf8a049c10b0436 0x24c2218393061a 0x3fa01cc0e10072 0x14431b81090546) (w 0x744016826d061a 0x24c13e86368127 0xe6186803901c2 0x24e035806507b9)) (q (w 0x185c0bf80750d25 0xaf4087851481c3 0x1dc34982150b76 0x13cc07080650126) (w 0xd9400d853106be 0x24e08e836b0d36 0x3a61fb80fb0961 0x96c10a81eb0185)))) (q (q (q (w 0xdac34d83050a62 0x30e1b2801b023a 0x92c042c0850701 0x33a075c211068a) (w 0x7c01b41178242 0x1804042834309fe 0xdac34d821504b6 0x47429883650036)) (q (w 0x1dc044401f86d2 0x3842dd806b00ca 0x19ec01bc2a5042a 0x7c0498185054a) (w 0xdac34d83650036 0x1c442a94085823a 0x1aaa070c55107ae 0x1a4c03a859b00ca))) (q (q (w 0x6c042801f042a 0x4741b5869b06ca 0x664056824680eb 0x424f40858cf6) (w 0x12d40068518815b 0x1c287412188e2 0x2b400d81210276 0x12d420d83fb001a)) (q (w 0x6c00c4007861e 0x1e00380ad0a06 0x1a00dc08d0c39 0x1e42c540ad8602) (w 0x1a3c00340318062 0x43402c855680f3 0x436028827d022a 0x33a090c27d0ac9))))))) (q (q (q (q (q (q (w 0x60c0c380cf84b6 0x5262a58006828f 0x12720acc5310031 0x56e251849b02be) (w 0x1a014c00d0051 0x424003415d842a 0x59e19c80068213 0x1a0b5c33b000d)) (q (w 0x340bb416f866a 0x5e6006817882ef 0x1a0bfc343000d 0x86c003418b8426) (w 0x65619980068327 0x5ca085c10b000d 0x342a74173801a 0x686193857e832f))) (q (q (w 0x1a08dc00d0235 0x198400341238246 0x6be28a8006835b 0x5420d8c3270ced) (w 0x1a4c0034151801a 0x2c619380b08367 0x19e20dac691000d 0x342e041b7864e)) (q (w 0x4ae193812a8377 0x1a0dfc6e5000d 0x340b041c58b02 0x5360a6800682c3) (w 0x1c2a0e4c6c1000d 0x185c00341cb864e 0x74e3838006839f 0x1a0eac723000d)))) (q (q (q (w 0xc9c26f41d98c5a 0x77619382c883b7 0xf4a0efc3270e69 0x3400141e5864e) (w 0x79e24a80068007 0x1a0f4c73f000d 0xc9c27041eb8e92 0x7be320800683db)) (q (w 0x1d520a5c3270295 0x1d7c00341f1864e 0x7e6380800683eb 0x1a048c091000d) (w 0x340b840bf817e 0x44e089800682e3 0x1a5a0e1c1c3000d 0x1a2400341fb801a))) (q (q (w 0x2e605c800683ff 0x111a04fc09f000d 0x214003400d801a 0x81619386de810b) (w 0x1a075c0eb000d 0x13c00342098b66 0xde01b8006809f 0x1a108c713000d)) (q (w 0x31c24e40078062 0x31e1ac80188063 0x6e2109c3610031 0xd9400c416582ca) (w 0x8663748440842b 0x1b542be857b0105 0x86e1b180188107 0x128210ec30b071d))))) (q (q (q (q (w 0x6210fc50502c2 0x1cc1d44221805a 0x7d402a81ce80e7 0x120402ac1b300f2) (w 0x6ac0f3820c8367 0x11ec12781f3034a 0x1ac0d9815d0902 0x7e413880350096)) (q (w 0x12041bb403582ba 0x110201ac03508f6 0xb94056805300ee 0x6bc10482bd041a) (w 0xd60d98035029a 0x12e2025c04102e1 0x125a029c1810c1e 0x1cc27a406b8002))) (q (q (w 0x6440a7815702aa 0x52039c2a90556 0x26c04b809d01ea 0xf0406384f2802b) (w 0x7242ad838900d6 0x25c04e82a50556 0x1ac0ba40ad8136 0x26c363849700e6)) (q (w 0x62039c097013a 0x8418985ad06ce 0x156c38a8073002a 0x25c36380ad089e) (w 0x56035809b013a 0xa42010c06f0409 0x17e40ba406b839a 0x14c0c0848e80df)))) (q (q (q (w 0x7e00f813280a7 0x60c107802f00d5 0x62c0174073802a 0x56204bc0150306) (w 0x78c0598311007a 0x80c100830d071e 0x60c01782250452 0x1ca01ec015012e)) (q (w 0x1ce120824500fa 0x8c0a980f300d5 0x1a6c03883110092 0xf4105805f00e6) (w 0x641b380d08047 0x14c04581e30166 0xa4413b827d0622 0xf6011806d0072))) (q (q (w 0x540e880430131 0xf418880bb072e 0x8c03480570306 0x2cc10d818a807b) (w 0x22a021c03903c6 0x10c017404980da 0xf402480150306 0x540cc40238046)) (q (w 0xf600a81c0805f 0x14fa021c01505bd 0x5433d4049802a 0x1ae00a86fc80af) (w 0x79a038c015039d 0x540484073802a 0x25e00a82068123 0x29a04cc015013d)))))) (q (q (q (q (q (w 0x54042409b802a 0x1e00a8006810b 0xdda02ac01500a9 0x1b43004015802a) (w 0x181401e409d82ba 0x127204fc15d0172 0xdec0a040a78002 0x2e602f80da815b)) (q (w 0x2ee0ce83bb0569 0x30401940c78166 0x6e41dd80010942 0xac418780808067) (w 0x424c85350776 0x82c3a940d18372 0x41406b8053038e 0x6e405983bb02f2))) (q (q (w 0x7f407d8499033a 0x40dc80a70166 0x6c03181ca81af 0x3fc09c81b101de) (w 0x78c13e817d011e 0x14d418784910166 0x59400084770372 0x6c162809a811f)) (q (w 0x23c0ee85f70562 0x20424c84910776 0x14d40b28477061e 0x35c09880010372) (w 0x67411883e90066 0x1c2405380b30932 0x1dc041408f8002 0x794083812d0432)))) (q (q (q (w 0x1b406286cd040a 0x423b80b303c6 0x3160dc853502ca 0x1b9a06bc00106f5) (w 0xc3c04080c703e2 0x15ec059849903c6 0x31404582050be6 0x59423b81b90a6a)) (q (w 0x2ec04540c78002 0x52c14840bb8166 0x19c162808d0256 0xc2406480f101a2) (w 0x20405d81690d8a 0x1a403e8443061e 0x14d40f180c700c6 0x2cc24c819d0372))) (q (q (w 0x22c04780d704a2 0x5940008477018a 0x110c06480f080cf 0x423b806300fa) (w 0x1f60dc853502ca 0x35c097819d0171 0x1b340a181110116 0x11dc24c80b30776)) (q (w 0x22a040c1650002 0x4b402f806d01aa 0x59423b84990102 0x20600084a10812) (w 0x1b4126819b0a79 0x284019825101ae 0x29c24c84a10102 0x59400084770e12))))) (q (q (q (q (w 0x17cc2bd84428103 0x19c187820d03de 0x11dc0dc85350152 0x1bd2047c1650002) (w 0x1acc2518053067e 0x29c047812703d2 0x204187849b0e12 0x14d40b2847700ce)) (q (w 0xdf2047c0010372 0xa4419f807d0076 0x12413b82db0d8a 0x2340b182eb03b2) (w 0x109c24884a300a6 0x83424d8709014e 0x6e429a8081061e 0x23c10880690886))) (q (q (w 0x594000847700ce 0x1f613e80988077 0xc3c106803b03aa 0x423b80670102) (w 0xee0dc853502ca 0x4f403e805302f1 0x23c01d812d0262 0x3ec040830f041a)) (q (w 0x19c1f48709014e 0x14d40b2800108ee 0xc4c29a403b8372 0xee01d80678372) (w 0x7fc01782d10135 0xc3c10685f30b76 0x4fc0f6812d00d2 0x11dc01d80a50922)))) (q (q (q (w 0x40dc853502ca 0x1b4056808a80d3 0xec052812d00be 0x6e429a816508ee) (w 0x424c805f8002 0x1c2401980a680fb 0x1a403e86cd06f6 0x19e00080670932)) (q (w 0x14d418980330931 0x11dc09f837b0372 0x1b34000803b02ca 0x1c2402f8033814e) (w 0x179c00d804880bf 0x17c094805d0e06 0xec05284910932 0x423b81b90a6a))) (q (q (w 0x19c384803302ca 0x60dc85350626 0xc40b940198032 0x6f200dc0010966) (w 0x54427c403381ba 0x126000811a8077 0x37a01fc03f02e1 0x4022405d8d5e)) (q (w 0x17e00080e2808b 0x5ca033c00102ed 0x40af40698002 0x20600085c680fb) (w 0xa047c00102f5 0x40ad40038002 0x28600082128133 0x852037c00100dd))))))))) (q (q (q (q (q (q (q (w 0x411040a58002 0x7e08e801e8003 0x9d204bc147012d 0x74403b81a70046) (w 0x1de3a180188047 0x54a053c38f0031 0x5a054c59d00aa 0x402056c20d02de)) (q (w 0x67a02fc05f055e 0xe400c40b3861e 0x153406784c88173 0x60c0c3836706b6) (w 0xc4c0cf40bb87a2 0x31e12b80ea818b 0x32608c811102d5 0x92049c0930031))) (q (q (w 0x960c48231021e 0x62017c1a3005d 0x19412540cf803e 0x63c0484065842e) (w 0x24202bc057010a 0x31c1b28075006e 0x1f4243403780aa 0x3c05d4055890a)) (q (w 0x19e07d8066810b 0x62048c1bb0849 0x4400c40c781ca 0x35603383e881a3) (w 0x67a06bc27d013d 0x17c403940db862a 0x167400c407382ba 0x6fc39740e3805a)))) (q (q (q (w 0x3be086863681d7 0x15e0ae81ad00ad 0x92c126820f005d 0x2a610680a8805f) (w 0x29200fc01f00f9 0x1c6c089407d871e 0xb406740a5838a 0x2ae055819e81e3)) (q (w 0x2c2079c1f7033d 0x1b5c0cf40b181ba 0x3ee2b7819e81eb 0x1ba041c083033d) (w 0x840cf406f81ba 0x126024869a8043 0x11206ec1fb0875 0x35424e40458302))) (q (q (w 0x1a6c040840a81ab 0x12bc00880a301ae 0xd22008c11d094e 0x33c05980110bf6) (w 0x11402640118606 0x372008c0cf0022 0x12dc250811d0016 0x4618580f10022)) (q (w 0x1a541fa404580fa 0x7140f080a4809b 0x114008811d00fb 0x31404784988103) (w 0x47400880ef0942 0x1c12d8048811f 0x23c024c081041a 0x1244022811d01de))))) (q (q (q (q (w 0x4404c849d0022 0x15e02b869a811f 0x23c1b581330e32 0x23e2488045023a) (w 0x3bc0b680490941 0x442488045023a 0x126047849d091e 0x44251801f0935)) (q (w 0x641b58056803f 0x18dc0b684a1003e 0x11408e808f0092 0x127424780110922) (w 0x4d403383f6803f 0x394305872b0726 0x12600f80110126 0x7c00c8075000d))) (q (q (w 0x11408e80bf005a 0x440248081041a 0x15c31b80ce80af 0xdc34d40678022) (w 0x474033801906d6 0x15c31b801f008a 0x6200fc0110092 0x7c00880e50186)) (q (w 0x11605b801e806f 0x11401b83ed0e59 0xde00880510206 0x24c01b8305003d) (w 0x7c0618011043e 0x4600f830501e2 0x9f40e281150149 0xde01680a0803f)))) (q (q (q (w 0x14dc01980590161 0x42c019404580da 0x1a8403f403380c6 0xc3406d80110a62) (w 0x12401c80948093 0x12605c80488073 0x1cc407b80b5032d 0xe40248057815e)) (q (w 0xe6188830701b6 0x64c0a440498002 0x21c0b340598216 0x2f401180590112) (w 0xe202cc17f0386 0xfc022406381c6 0x76c25780f700da 0x36c02483610e7a))) (q (q (w 0xfe01c8063017a 0x121c388807d0919 0x36c008847908ee 0xc34106803f0072) (w 0x12602c8038808b 0xe405e80230885 0x8c0704059808a 0xe405e80db00b2)) (q (w 0xcc01f80450092 0x36c01f8045017a 0x6ea011c3070072 0x121c019c42501ee) (w 0xe6008847908ee 0x20a011c3110045 0x2ac03680050db2 0x8c010806d036e)))))) (q (q (q (q (q (w 0x124c03d8196800b 0xec24e40218046 0x50c06680f48077 0x2b407d403f85ce) (w 0x1cbc33581bf0166 0x5c36c404582ba 0x5e036815d00e2 0x352024c1df01a1)) (q (w 0x12401480598182 0xde01b802983be 0xfd402d81fd023d 0x96c002806d0c02) (w 0x120c267800103b6 0xa40118011006e 0x49404d40058076 0x5740d68079026e))) (q (q (w 0xa6079825b008a 0x1da01bc27d009d 0x32401f403b8052 0x1cbc332807303d6) (w 0xd40ae806d004e 0x9e01180110462 0x9c29680b3018d 0xfe0028059006b)) (q (w 0xe4c07e80e90375 0x2cc01a803f0032 0x9e00280270a5a 0x142c00d813b0831) (w 0x123200dc0270966 0x440548055003e 0x12bc0268498803f 0x22c01b83670e3e)))) (q (q (q (w 0x9e07980230052 0x401380090109 0x9e07981ef0046 0x7c01384c50075) (w 0x6c01680b301e6 0xe4002c0050046 0x7e08b86348037 0x3941778549013d)) (q (w 0xc0d48391071a 0x12a425783eb089a 0xe011848f0966 0x1ec034813b081d) (w 0xc02c802309ae 0x1043564027800a 0x740a2815507c2 0x16401380050032))) (q (q (w 0x1ba013c0050006 0x1400180270062 0x15c02340038002 0x72013c003000a) (w 0x7f402f40298b26 0x12a425783eb089a 0xc62fd80230966 0xd841b3809d0115)) (q (w 0xd40148030806b 0x1400d8003004e 0xc013803509f2 0x48426540038036) (w 0x129c24884c50e22 0x314001c0050006 0x5841858484800b 0x6e001801108ee))))) (q (q (q (q (w 0xc00c830b01c9 0xa013c00501ce 0x12c1f440298616 0xc607b80230926) (w 0x9b40c681d70bb9 0x42407f81950d02 0x144091827d002e 0x9c10e80290c6e)) (q (w 0x6e001801b0046 0x6c00c80290e55 0xcc23b401b8002 0x22a013c01108f2) (w 0x68425b835d002e 0xc00d8005004e 0x15c403680308067 0x6ec21a4027804e))) (q (q (w 0x5543a883e08063 0x3dc0108031003a 0x6c01980270052 0x5c3924021800a) (w 0x4401084870e6e 0x14a00bc01b0006 0x14c065814f03a6 0x11e404884768043)) (q (w 0x23401740278022 0x17ec013806d0dd2 0x22c12d845500ca 0xc00b801b06c6) (w 0x3e4258401b800a 0x8c24784a907d6 0x14c013c30b003a 0x6c00b80c5000e)))) (q (q (q (w 0x157406f40078006 0x98401080268053 0x5c00180c5000e 0xa41f340078036) (w 0x8c008847908fa 0xc185805c8037 0xfe401184d30966 0x132a002c005000e)) (q (w 0xd8c00e811302ae 0xb4012808b01ce 0x1314062801706da 0x6140c184a70922) (w 0x62001c003000a 0x4aa002c12100c2 0x1ac04b827d059a 0xc011820f0086))) (q (q (w 0x36400f400784b6 0x12bc12d8023000e 0x2dc001400786c2 0x761818002802f) (w 0xc1400e81df014d 0x7e000801d8006 0x7400f800703b5 0x1e0018305002e)) (q (w 0x10940aa800b00d1 0x2e008847708f2 0x1974072800d0c15 0x2dc181801901a6) (w 0xb9c1ca400d8006 0xf439780ed05ea 0x5740e481b5002a 0xc0c10680230412))))))) (q (q (q (w 0x14b40368003000e 0xc182800b001a 0x2dc181801a8017 0x574075400d8006) (w 0x4005401180da 0x12bc008808b06ce 0xc01183050de2 0x600680070016)) (q (w 0xb424c80350031 0xc005800d060a 0xd401585fc802b 0x4400a80010032) (w 0xc0c01683050de2 0xc005800d002e 0x12000c0070046 0x4c00480230176))) (w 0xc1828001001e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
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
  have u55 := (R u119 Z2806 119)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2400950 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u112 Z2042 112),(R (R Z3918 u76 76) u78 78),(R (R u1 Z18 1) u2 2)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z2363 109),Z4043,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1233 u72 72) u96 96),Z2805,Z4158,(R (R Z1233 u72 72) u96 96)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z3120 u123 123) u128 128),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u65 Z128 65),(R u34 Z2122 34),(R Z3942 u78 78),(R u65 Z128 65)⟩,⟨Z917,Z2539,(R Z4063 u93 93),Z917⟩,⟨(R Z1364 u155 155),Z2897,(R Z1364 u155 155),(R Z1364 u155 155)⟩,⟨Z1779,(R (R Z3224 u125 125) u128 128),Z1779,Z1779⟩⟩,⟨⟨Z310,Z2200,Z3984,Z310⟩,⟨(R u82 Z1011 82),(R u119 Z2639 119),Z4092,(R u82 Z1011 82)⟩,⟨(R (R Z1441 u76 76) u96 96),Z2966,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u98 Z1840 98),(R u63 Z3265 63),(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨Z522,(R u112 Z2266 112),(R Z4019 u96 96),Z522⟩,⟨(R (R Z1153 u55 55) u151 151),(R u119 Z2727 119),Z4119,(R (R Z1153 u55 55) u151 151)⟩,⟨(R (R (R Z1550 u78 78) u93 93) u96 96),(R u63 Z3029 63),(R (R (R Z1550 u78 78) u93 93) u96 96),(R (R (R Z1550 u78 78) u93 93) u96 96)⟩,⟨(R u98 Z1948 98),(R (R Z3896 u72 72) u78 78),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z2060 u72 72),(R (R Z3924 u76 76) u93 93),(R u65 Z27 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u112 Z2472 112),Z4047,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1265,(R u127 (R u119 Z2841 119) 127),Z4162,Z1265⟩,⟨(R u98 Z1731 98),(R u63 Z3125 63),(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R u98 Z2151 98),(R (R Z3946 u78 78) u96 96),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨Z960,(R u98 (R u82 Z2586 82) 98),(R Z4067 u96 96),Z960⟩,⟨(R (R Z1389 u95 95) u123 123),Z2921,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1791,(R Z3229 u128 128),Z1791,Z1791⟩⟩,⟨⟨(R u79 Z344 79),(R Z2218 u111 111),Z3992,(R u79 Z344 79)⟩,⟨Z1052,Z2678,Z4100,Z1052⟩,⟨(R Z1470 u157 157),Z2997,(R Z1470 u157 157),(R Z1470 u157 157)⟩,⟨(R u109 Z1880 109),(R u63 Z3271 63),(R u109 Z1880 109),(R u109 Z1880 109)⟩⟩,⟨⟨(R u79 Z555 79),(R u109 Z2311 109),Z4027,(R u79 Z555 79)⟩,⟨(R u119 Z1162 119),Z2753,Z4123,(R u119 Z1162 119)⟩,⟨(R u63 Z1566 63),(R u63 Z3036 63),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z1983 u55 55) u167 167),(R (R Z3902 u72 72) u93 93),(R (R Z1983 u55 55) u167 167),(R (R Z1983 u55 55) u167 167)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2093,(R Z3929 u76 76),(R u65 Z31 65)⟩,⟨(R u82 Z903 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z4052 u93 93),(R u82 Z903 82)⟩,⟨(R u82 Z1316 82),(R u127 (R u119 Z2849 119) 127),Z4166,(R u82 Z1316 82)⟩,⟨(R u98 Z1737 98),(R u63 Z3137 63),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u65 Z233 65),Z2170,(R Z3954 u78 78),(R u65 Z233 65)⟩,⟨Z966,(R (R Z2615 u55 55) u179 179),(R Z4074 u96 96),Z966⟩,⟨Z1394,Z2946,Z1394,Z1394⟩,⟨Z1798,(R u63 Z3236 63),Z1798,Z1798⟩⟩,⟨⟨(R u1 Z421 1),Z2223,Z4006,(R u1 Z421 1)⟩,⟨(R u82 Z1107 82),Z2693,Z4109,(R u82 Z1107 82)⟩,⟨Z1501,Z3007,Z1501,Z1501⟩,⟨(R u109 Z1893 109),Z3613,(R u109 Z1893 109),(R u109 Z1893 109)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R u109 Z2325 109) u111 111) u125 125),Z4031,(R Z562 u76 76)⟩,⟨(R Z1176 u95 95),Z2787,Z4148,(R Z1176 u95 95)⟩,⟨(R Z1628 u160 160),(R Z3094 u188 188),(R Z1628 u160 160),(R Z1628 u160 160)⟩,⟨(R u119 Z1990 119),(R Z3907 u72 72),(R u119 Z1990 119),(R u119 Z1990 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2106,(R Z3936 u76 76),(R u65 Z115 65)⟩,⟨(R u82 Z910 82),Z2513,(R Z4059 u93 93),(R u82 Z910 82)⟩,⟨(R u82 Z1329 82),Z2859,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 (R Z1745 u66 66) 98),(R Z3199 u190 190),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨Z244,(R Z2194 u171 171),(R Z3958 u78 78),Z244⟩,⟨(R u82 Z1000 82),Z2623,(R Z4078 u96 96),(R u82 Z1000 82)⟩,⟨Z1412,(R (R Z2960 u123 123) u125 125),Z1412,Z1412⟩,⟨(R u98 Z1836 98),(R u63 Z3242 63),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u65 Z449 65),(R u112 Z2254 112),Z4014,(R u65 Z449 65)⟩,⟨(R u82 Z1120 82),Z2700,Z4113,(R u82 Z1120 82)⟩,⟨Z1510,(R u63 Z3019 63),Z1510,Z1510⟩,⟨(R u98 Z1936 98),Z3765,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u80 (R u79 Z751 79) 80),(R u112 (R u109 Z2356 109) 112),(R Z4035 u96 96),(R u80 (R u79 Z751 79) 80)⟩,⟨Z1192,Z2799,Z4154,Z1192⟩,⟨(R (R Z1632 u16 16) u160 160),Z3113,(R (R Z1632 u16 16) u160 160),(R (R Z1632 u16 16) u160 160)⟩,⟨(R Z2006 u111 111),(R Z3914 u72 72),(R Z2006 u111 111),(R Z2006 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u112 Z2045 112),(R Z3921 u76 76),(R u65 Z24 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u112 Z2367 112),Z4044,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1235,(R u127 (R u119 Z2834 119) 127),Z4159,Z1235⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z3121 u123 123),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u65 Z129 65),(R u34 Z2125 34),(R Z3943 u78 78),(R u65 Z129 65)⟩,⟨Z935,(R u34 (R u18 Z2551 18) 34),(R Z4064 u93 93),Z935⟩,⟨(R Z1366 u155 155),Z2904,(R Z1366 u155 155),(R Z1366 u155 155)⟩,⟨Z1780,(R (R Z3225 u125 125) u128 128),Z1780,Z1780⟩⟩,⟨⟨(R u79 Z340 79),Z2205,(R Z3986 u93 93),(R u79 Z340 79)⟩,⟨(R u82 Z1012 82),(R Z2644 u123 123),Z4094,(R u82 Z1012 82)⟩,⟨(R (R Z1446 u76 76) u96 96),Z2992,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨(R u98 Z1841 98),(R u63 Z3266 63),(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R u79 Z550 79),(R Z2273 u76 76),Z4021,(R u79 Z550 79)⟩,⟨(R (R Z1154 u55 55) u151 151),(R u119 Z2729 119),Z4120,(R (R Z1154 u55 55) u151 151)⟩,⟨(R u63 Z1557 63),(R u63 Z3030 63),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z1958,(R Z3899 u72 72),Z1958,Z1958⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2064,(R (R Z3925 u76 76) u96 96),(R u65 Z28 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u112 (R u80 Z2474 80) 112),Z4048,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1277,(R u127 (R u119 Z2843 119) 127),Z4163,Z1277⟩,⟨(R u98 Z1732 98),(R u63 Z3126 63),(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),(R u98 Z2154 98),(R Z3948 u78 78),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨Z961,(R u98 (R u82 Z2587 82) 98),(R Z4068 u96 96),Z961⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2933 u185 185),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1792,(R u63 Z3232 63),Z1792,Z1792⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z2219 u111 111) u123 123),Z3994,(R u79 Z346 79)⟩,⟨(R Z1070 u93 93),Z2681,Z4102,(R Z1070 u93 93)⟩,⟨(R Z1471 u157 157),Z2998,(R Z1471 u157 157),(R Z1471 u157 157)⟩,⟨(R u109 Z1886 109),(R u63 Z3273 63),(R u109 Z1886 109),(R u109 Z1886 109)⟩⟩,⟨⟨(R u79 Z556 79),(R u109 Z2320 109),Z4028,(R u79 Z556 79)⟩,⟨(R u119 Z1165 119),Z2755,Z4142,(R u119 Z1165 119)⟩,⟨(R u63 Z1568 63),(R u63 Z3037 63),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z1984 u55 55) u167 167),(R (R Z3903 u72 72) u96 96),(R (R Z1984 u55 55) u167 167),(R (R Z1984 u55 55) u167 167)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z2096 109),(R Z3933 u76 76),(R u65 Z32 65)⟩,⟨(R u82 Z906 82),Z2488,(R Z4053 u93 93),(R u82 Z906 82)⟩,⟨(R u82 Z1319 82),(R u127 (R u119 Z2850 119) 127),Z4167,(R u82 Z1319 82)⟩,⟨(R u98 Z1739 98),(R u63 Z3139 63),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z237 65),Z2183,(R Z3955 u78 78),(R u65 Z237 65)⟩,⟨Z967,(R (R Z2619 u55 55) u179 179),(R Z4075 u96 96),Z967⟩,⟨Z1400,Z2948,Z1400,Z1400⟩,⟨(R u98 Z1826 98),(R u63 Z3237 63),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2233,Z4008,(R u65 Z443 65)⟩,⟨(R u82 Z1109 82),Z2696,Z4110,(R u82 Z1109 82)⟩,⟨Z1502,Z3015,Z1502,Z1502⟩,⟨(R u109 Z1898 109),Z3704,(R u109 Z1898 109),(R u109 Z1898 109)⟩⟩,⟨⟨Z618,(R (R (R u109 Z2326 109) u111 111) u125 125),Z4032,Z618⟩,⟨Z1182,Z2788,Z4150,Z1182⟩,⟨(R (R Z1629 u16 16) u160 160),(R Z3096 u188 188),(R (R Z1629 u16 16) u160 160),(R (R Z1629 u16 16) u160 160)⟩,⟨(R u119 Z1996 119),(R Z3911 u72 72),(R u119 Z1996 119),(R u119 Z1996 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u109 Z2109 109),(R Z3937 u76 76),(R u65 Z125 65)⟩,⟨(R u82 Z912 82),Z2525,(R Z4060 u93 93),(R u82 Z912 82)⟩,⟨(R u82 Z1332 82),(R u119 Z2888 119),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1746,(R Z3200 u190 190),Z1746,Z1746⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R Z2195 u171 171),(R Z3959 u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R u82 Z1007 82),(R u119 Z2626 119),Z4080,(R u82 Z1007 82)⟩,⟨Z1413,(R (R Z2961 u123 123) u125 125),Z1413,Z1413⟩,⟨(R u98 Z1837 98),(R u63 Z3243 63),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u65 Z450 65),(R u112 Z2255 112),Z4016,(R u65 Z450 65)⟩,⟨Z1126,(R (R Z2721 u55 55) u181 181),Z4116,Z1126⟩,⟨Z1516,(R u63 Z3023 63),Z1516,Z1516⟩,⟨(R u98 Z1937 98),Z3773,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u80 (R u79 Z752 79) 80),(R u112 (R u109 Z2357 109) 112),Z4037,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1202,Z2800,Z4155,Z1202⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3117,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨Z2011,(R Z3915 u72 72),Z2011,Z2011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u112 Z2051 112),(R Z3922 u76 76),(R u65 Z25 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u112 Z2369 112),Z4045,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1248,(R u127 (R u119 Z2837 119) 127),Z4160,Z1248⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z3122 u123 123) u128 128),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z2145 98),(R Z3944 u78 78),(R u65 Z130 65)⟩,⟨Z948,(R u98 (R u82 Z2577 82) 98),(R Z4065 u96 96),Z948⟩,⟨Z1370,(R Z2911 u128 128),Z1370,Z1370⟩,⟨Z1781,(R (R Z3226 u125 125) u128 128),Z1781,Z1781⟩⟩,⟨⟨(R u79 Z341 79),Z2211,(R Z3987 u96 96),(R u79 Z341 79)⟩,⟨Z1023,Z2647,Z4096,Z1023⟩,⟨Z1456,Z2994,Z1456,Z1456⟩,⟨Z1850,(R u63 Z3268 63),Z1850,Z1850⟩⟩,⟨⟨(R u79 Z551 79),(R u109 Z2307 109),Z4022,(R u79 Z551 79)⟩,⟨(R (R Z1155 u55 55) u151 151),(R u119 Z2738 119),Z4121,(R (R Z1155 u55 55) u151 151)⟩,⟨(R u63 Z1560 63),(R u63 Z3031 63),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z1979 u55 55) u167 167),(R Z3900 u72 72),(R (R Z1979 u55 55) u167 167),(R (R Z1979 u55 55) u167 167)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2089 u45 45),(R Z3927 u76 76),(R u65 Z29 65)⟩,⟨(R u82 Z901 82),(R u112 (R u80 Z2476 80) 112),Z4049,(R u82 Z901 82)⟩,⟨(R Z1282 u93 93),(R u127 (R u119 Z2846 119) 127),Z4164,(R Z1282 u93 93)⟩,⟨(R u98 Z1735 98),(R u63 Z3128 63),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z2157 98),(R Z3949 u78 78),(R u1 Z207 1)⟩,⟨Z963,Z2594,(R Z4072 u96 96),Z963⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2934 u185 185),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1795,(R u63 Z3233 63),Z1795,Z1795⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z2221 u111 111) u123 123),Z3995,(R Z349 u72 72)⟩,⟨(R Z1074 u93 93),Z2690,Z4107,(R Z1074 u93 93)⟩,⟨(R Z1472 u157 157),Z3003,(R Z1472 u157 157),(R Z1472 u157 157)⟩,⟨(R u109 Z1887 109),Z3327,(R u109 Z1887 109),(R u109 Z1887 109)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R u109 Z2323 109) u111 111) u125 125),Z4029,(R u79 Z557 79)⟩,⟨(R u119 Z1168 119),Z2781,Z4144,(R u119 Z1168 119)⟩,⟨(R u63 Z1571 63),Z3071,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z1985,(R Z3905 u72 72),Z1985,Z1985⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u109 Z2102 109),(R Z3934 u76 76),(R (R u65 Z34 65) u66 66)⟩,⟨(R u82 Z907 82),Z2499,(R Z4054 u93 93),(R u82 Z907 82)⟩,⟨(R u82 Z1323 82),(R u127 (R u119 Z2852 119) 127),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1740 98),Z3177,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨(R u65 Z238 65),(R Z2191 u171 171),(R Z3956 u78 78),(R u65 Z238 65)⟩,⟨Z969,(R (R Z2620 u55 55) u179 179),(R Z4076 u96 96),Z969⟩,⟨Z1401,Z2958,Z1401,Z1401⟩,⟨(R u98 Z1827 98),(R u63 Z3239 63),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u65 Z446 65),(R u112 Z2250 112),Z4010,(R u65 Z446 65)⟩,⟨(R u82 Z1113 82),Z2697,Z4111,(R u82 Z1113 82)⟩,⟨Z1503,Z3016,Z1503,Z1503⟩,⟨Z1901,Z3706,Z1901,Z1901⟩⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R (R (R u109 Z2328 109) u111 111) u125 125),Z4033,(R u109 (R u79 Z657 79) 109)⟩,⟨Z1190,Z2793,Z4152,Z1190⟩,⟨(R (R Z1630 u16 16) u160 160),Z3111,(R (R Z1630 u16 16) u160 160),(R (R Z1630 u16 16) u160 160)⟩,⟨Z1997,(R Z3912 u72 72),Z1997,Z1997⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2114,(R Z3938 u76 76),(R u65 Z126 65)⟩,⟨(R u82 Z914 82),Z2537,(R Z4061 u93 93),(R u82 Z914 82)⟩,⟨Z1341,(R u119 Z2889 119),Z1341,Z1341⟩,⟨Z1763,(R Z3201 u190 190),Z1763,Z1763⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),(R Z2196 u171 171),(R Z3960 u78 78),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,⟨(R u82 Z1009 82),(R u119 Z2632 119),Z4082,(R u82 Z1009 82)⟩,⟨Z1424,(R (R Z2964 u123 123) u125 125),Z1424,Z1424⟩,⟨(R u98 Z1838 98),(R u63 Z3246 63),(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2257,Z4017,(R u65 Z452 65)⟩,⟨Z1129,(R (R Z2722 u55 55) u181 181),Z4117,Z1129⟩,⟨(R (R (R Z1547 u78 78) u93 93) u96 96),(R u63 Z3024 63),(R (R (R Z1547 u78 78) u93 93) u96 96),(R (R (R Z1547 u78 78) u93 93) u96 96)⟩,⟨(R u98 Z1942 98),Z3866,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R u112 (R u109 Z2358 109) 112),Z4038,(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1229 u72 72) u96 96),Z2802,Z4156,(R (R Z1229 u72 72) u96 96)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R Z3118 u123 123) u128 128),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨Z2021,(R Z3916 u72 72),Z2021,Z2021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u112 Z2054 112),(R Z3923 u76 76),(R u65 Z26 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u63 Z2399 63),Z4046,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1264,(R u127 (R u119 Z2840 119) 127),Z4161,Z1264⟩,⟨(R u98 Z1730 98),(R Z3123 u128 128),(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨Z139,(R u98 Z2148 98),(R (R Z3945 u78 78) u93 93),Z139⟩,⟨Z951,(R u98 (R u82 Z2583 82) 98),(R Z4066 u96 96),Z951⟩,⟨Z1375,Z2912,Z1375,Z1375⟩,⟨Z1790,(R (R Z3227 u125 125) u128 128),Z1790,Z1790⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z2217 u111 111) u123 123),(R Z3988 u96 96),(R u79 Z343 79)⟩,⟨Z1038,Z2652,Z4098,Z1038⟩,⟨(R Z1469 u157 157),Z2995,(R Z1469 u157 157),(R Z1469 u157 157)⟩,⟨Z1852,(R u63 Z3269 63),Z1852,Z1852⟩⟩,⟨⟨Z554,(R u109 Z2309 109),Z4023,Z554⟩,⟨Z1161,(R Z2751 u125 125),Z4122,Z1161⟩,⟨(R u63 Z1562 63),(R u63 Z3035 63),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z1982 u55 55) u167 167),(R Z3901 u72 72),(R (R Z1982 u55 55) u167 167),(R (R Z1982 u55 55) u167 167)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 Z2091 109),(R Z3928 u76 76),(R u65 Z30 65)⟩,⟨(R u82 Z902 82),(R u112 (R u80 Z2479 80) 112),(R (R Z4050 u93 93) u96 96),(R u82 Z902 82)⟩,⟨(R Z1286 u93 93),(R u127 (R u119 Z2847 119) 127),Z4165,(R Z1286 u93 93)⟩,⟨(R u98 Z1736 98),(R u63 Z3135 63),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z2160 98),(R Z3950 u78 78),(R u65 Z232 65)⟩,⟨Z964,Z2614,(R Z4073 u96 96),Z964⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2935 u185 185),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1796,(R u63 Z3235 63),Z1796,Z1796⟩⟩,⟨⟨Z406,(R (R Z2222 u111 111) u123 123),Z3996,Z406⟩,⟨(R Z1075 u93 93),Z2691,Z4108,(R Z1075 u93 93)⟩,⟨Z1500,Z3004,Z1500,Z1500⟩,⟨(R u109 Z1892 109),Z3488,(R u109 Z1892 109),(R u109 Z1892 109)⟩⟩,⟨⟨Z558,(R (R u109 Z2324 109) u111 111),Z4030,Z558⟩,⟨(R u119 Z1174 119),Z2782,Z4146,(R u119 Z1174 119)⟩,⟨(R (R Z1627 u16 16) u160 160),(R Z3092 u188 188),(R (R Z1627 u16 16) u160 160),(R (R Z1627 u16 16) u160 160)⟩,⟨(R u119 Z1987 119),(R Z3906 u72 72),(R u119 Z1987 119),(R u119 Z1987 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u109 Z2103 109),(R Z3935 u76 76),(R u1 Z99 1)⟩,⟨(R u82 Z909 82),Z2512,(R Z4058 u93 93),(R u82 Z909 82)⟩,⟨(R u82 Z1325 82),(R u119 Z2855 119),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1742 98),(R Z3198 u190 190),(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R u65 Z239 65),(R Z2193 u171 171),(R Z3957 u78 78),(R u65 Z239 65)⟩,⟨(R u82 Z998 82),(R u119 Z2621 119),(R Z4077 u96 96),(R u82 Z998 82)⟩,⟨Z1404,(R (R Z2959 u123 123) u125 125),Z1404,Z1404⟩,⟨(R u98 Z1828 98),(R u63 Z3240 63),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u65 Z447 65),Z2252,Z4012,(R u65 Z447 65)⟩,⟨(R u82 Z1115 82),Z2699,Z4112,(R u82 Z1115 82)⟩,⟨Z1504,Z3017,Z1504,Z1504⟩,⟨(R u98 Z1932 98),Z3756,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u109 (R u79 Z659 79) 109),Z2329,(R Z4034 u93 93),(R u109 (R u79 Z659 79) 109)⟩,⟨Z1191,Z2794,Z4153,Z1191⟩,⟨(R (R Z1631 u16 16) u160 160),Z3112,(R (R Z1631 u16 16) u160 160),(R (R Z1631 u16 16) u160 160)⟩,⟨(R u119 Z2000 119),(R Z3913 u72 72),(R u119 Z2000 119),(R u119 Z2000 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u34 Z2119 34),(R Z3939 u76 76),(R u65 Z127 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2538,(R Z4062 u93 93),(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1363 u155 155),(R u119 Z2891 119),(R Z1363 u155 155),(R Z1363 u155 155)⟩,⟨Z1777,Z3222,Z1777,Z1777⟩⟩,⟨⟨Z300,Z2198,Z3982,Z300⟩,⟨(R u82 Z1010 82),(R u119 Z2633 119),Z4090,(R u82 Z1010 82)⟩,⟨Z1429,Z2965,Z1429,Z1429⟩,⟨(R u98 Z1839 98),(R (R u63 (R Z3247 u55 55) 63) u191 191),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z512,(R u112 Z2261 112),(R Z4018 u93 93),Z512⟩,⟨(R (R Z1151 u55 55) u151 151),(R (R Z2724 u55 55) u181 181),Z4118,(R (R Z1151 u55 55) u151 151)⟩,⟨(R (R (R Z1549 u78 78) u93 93) u96 96),(R u63 Z3025 63),(R (R (R Z1549 u78 78) u93 93) u96 96),(R (R (R Z1549 u78 78) u93 93) u96 96)⟩,⟨(R u98 Z1943 98),(R (R Z3895 u72 72) u76 76),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u109 Z2361 109),Z4039,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1232 u72 72) u96 96),Z2804,Z4157,(R (R Z1232 u72 72) u96 96)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z3119 u123 123) u128 128),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u112 Z2039 112),(R Z3917 u72 72),(R u112 Z2039 112),(R u112 Z2039 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
