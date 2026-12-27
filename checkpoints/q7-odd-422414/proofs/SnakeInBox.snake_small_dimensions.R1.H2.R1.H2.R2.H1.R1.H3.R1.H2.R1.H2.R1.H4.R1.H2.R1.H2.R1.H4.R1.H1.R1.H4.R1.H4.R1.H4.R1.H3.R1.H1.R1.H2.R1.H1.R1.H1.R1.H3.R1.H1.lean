import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2083882 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 117659958689846) (lf 155655) (lf 155655)) (lf 4094042157) (lf 7852433491) (lf 68727329235005)) (node (node (lf 44533509398537) (lf 119861129461846) (lf 44533509398537) (lf 44533509398537)) (lf 1396146124410372118) (lf 1558296054712582170) (lf 3359031)) (node (lf 50029859676187) (lf 103916399599773) (lf 15101305041) (lf 3482023)) (node (lf 12953264273) (lf 15638143177) (lf 139104127639757) (lf 10940022812))) (node (node (node (lf 1543626759) (lf 123157785346106) (lf 1543626759) (lf 1543626759)) (lf 11812552870) (lf 1540279456911474758) (lf 3195139)) (node (node (lf 5570453523) (lf 138553095848026) (lf 5570453523) (lf 5570453523)) (lf 35737953443865) (lf 68725718605909) (lf 3522881)) (node (lf 102815008776339) (lf 175926222979120) (lf 2007269) (lf 3219847)) (node (lf 368681) (lf 7315529805) (lf 15839396016) (lf 10603487262))) (node (node (node (lf 1006739467) (lf 128655746220096) (lf 1006739467) (lf 1006739467)) (lf 12953460909) (lf 48934106505241) (lf 3178773)) (node (node (lf 30238650343447) (lf 16913309820) (lf 30238650343447) (lf 30238650343447)) (lf 1116994424628641944) (lf 139103322218709) (lf 3277139)) (node (lf 121508719730837) (lf 1646787) (lf 1908841) (lf 13087408144)) (node (lf 15503515783) (lf 43435743043599) (lf 2007157) (lf 136350046027806))) (node (node (node (lf 1171471) (lf 15705071722) (lf 1171471) (lf 1171471)) (lf 133602945163411) (lf 136904298930389) (lf 3490079)) (node (lf 118209782145171) (lf 1548349) (lf 1794207) (lf 3375457)) (node (lf 10671546511) (lf 127008023044231) (lf 7181459531) (lf 102264782405656)) (node (lf 1400875) (lf 1728595) (lf 1135043461982748884) (lf 15033720928)))) (node (node (node (node (lf 1335431) (lf 15369420854) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 6241820693) (lf 1711436585126035516)) (node (node (lf 11879456911) (lf 126458199326806) (lf 11879456911) (lf 11879456911)) (lf 101167352135846) (lf 14832853147) (lf 3522871)) (node (lf 50031738724379) (lf 139101174472877) (lf 106993846205060452603936802) (lf 3506547)) (node (lf 1008911880251736216) (lf 58829979639883) (lf 15906480301) (lf 10469531676))) (node (node (node (lf 4764917767) (lf 128655343566906) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 14564384979) (lf 3293443)) (node (node (lf 14161207443) (lf 128657893703776) (lf 14161207443) (lf 14161207443)) (lf 106115288719529) (lf 53332555767837) (lf 3227973)) (node (lf 8043492070650799079562) (lf 106115490054320) (lf 7047274535) (lf 3506557)) (node (lf 1876137) (lf 7315496973) (lf 1666395641519816786) (lf 105563719991326))) (node (node (node (lf 2885804043) (lf 639043) (lf 2885804043) (lf 2885804043)) (lf 12953460881) (lf 66526963769417) (lf 3424537)) (node (node (lf 30238650327059) (lf 138553901154406) (lf 30238650327059) (lf 30238650327059)) (lf 1414163272303001642) (lf 139103322218653) (lf 3424599)) (node (lf 1288046537603203086) (lf 1745097) (lf 15638257833) (lf 123154966773776)) (node (lf 3288670247) (lf 1712209) (lf 68727329415221) (lf 12482723875))) (node (node (node (lf 43431850270727) (lf 16912449603) (lf 43431850270727) (lf 43431850270727)) (lf 1089971177395601554) (lf 123709622395033) (lf 3260709)) (node (lf 7895918115861830975622) (lf 68723839311931) (lf 53332555800657) (lf 3514795)) (node (lf 15100797085) (lf 5436416071) (lf 130307900137643) (lf 10201186328)) (node (lf 15772000427) (lf 102157552558725185994768402) (lf 1693419988130267192) (lf 15704342563)))) (node (node (node (node (lf 1597579) (lf 136351656640566) (lf 1597579) (lf 1597579)) (lf 15906250925) (lf 16443416787) (lf 139104127525053)) (node (node (lf 1812111379) (lf 138552827412566) (lf 1812111379) (lf 1812111379)) (lf 1515577) (lf 14698569883) (lf 3506491)) (node (lf 50031738740763) (lf 1135011022429847708) (lf 8929278099347788546210) (lf 3252619)) (node (lf 319523) (lf 129207314768011) (lf 876623) (lf 119857237147676))) (node (node (node (lf 13355835527) (lf 12885450816) (lf 13355835527) (lf 13355835527)) (lf 11879686289) (lf 14430134423) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 15436914790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136901614297257) (lf 105181121517887267174711324) (lf 3211591)) (node (lf 51131384569883) (lf 680003) (lf 128108608643271) (lf 85771570872336)) (node (lf 10847144904496058220550) (lf 14832771277) (lf 134706483716307) (lf 117658348077086))) (node (node (node (lf 5033517067) (lf 14630469699) (lf 5033517067) (lf 5033517067)) (lf 63225878470707) (lf 136903762043093) (lf 3375389)) (node (node (lf 47830836371463) (lf 136355683172466) (lf 47830836371463) (lf 47830836371463)) (lf 103916399648939) (lf 8265136760400524181660) (lf 3359067)) (node (lf 157232243326990) (lf 1876181) (lf 16712016041) (lf 128652524994576)) (node (lf 7046766601) (lf 53331750363153) (lf 139104933028083) (lf 1597603))) (node (node (node (lf 9961593089371192508422) (lf 15033172046) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 7852204085) (lf 8265118743802991411352) (lf 3309863)) (node (lf 48932092846101) (lf 35738221977629) (lf 193520556769360) (lf 3342691)) (node (lf 12953313425) (lf 7047159881) (lf 129758144315562) (lf 15369175064)) (node (lf 15772115115) (lf 133605361361107) (lf 136905641238745) (lf 16644333688)))) (node (node (node (node (lf 1006706695) (lf 13087752250) (lf 1006706695) (lf 1006706695)) (lf 8707709976289488486540) (lf 14832803989) (lf 139104060407996)) (node (node (lf 3422740499) (lf 126458467762266) (lf 3422740499) (lf 3422740499)) (lf 66524816023607) (lf 53332555817045) (lf 3408193)) (node (lf 120407060603027) (lf 1441187618913452080) (lf 958565) (lf 3449251)) (node (lf 1368227) (lf 5436448843) (lf 15638077617) (lf 128653330300956))) (node (node (node (lf 22541129293831) (lf 119859653066816) (lf 22541129293831) (lf 22541129293831)) (lf 1450153) (lf 48934106603545) (lf 3260681)) (node (node (lf 116558702747794) (lf 16242221170) (lf 116558702747794) (lf 116558702747794)) (lf 136902151184537) (lf 121510733455517) (lf 3359055)) (node (lf 12684861595) (lf 1728707) (lf 127558852821190) (lf 100065222246416)) (node (lf 100616656707719) (lf 5436465223) (lf 134156727894194) (lf 15369224222))) (node (node (node (lf 11476885643) (lf 1876163) (lf 11476885643) (lf 11476885643)) (lf 92487031301390908245950482) (lf 123709622509721) (lf 3359007)) (node (lf 100615985504407) (lf 103366643826858) (lf 1843419) (lf 3539291)) (node (lf 1302679) (lf 56630687899719) (lf 1925227) (lf 86871619387416)) (node (lf 15637749927) (lf 15101206729) (lf 9298276040563618513108) (lf 14362632278))) (node (node (node (lf 10671480971) (lf 15704342606) (lf 10671480971) (lf 10671480971)) (lf 11437233557518980268054) (lf 1794139) (lf 3162419)) (node (lf 1269787) (lf 68723839311901) (lf 15101272273) (lf 3244397)) (node (lf 15100780697) (lf 14564270279) (lf 13429720636300764741676) (lf 136349643374616)) (node (lf 1417261) (lf 8043744303020015894674) (lf 136905574121656) (lf 105565330604086))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119858981978166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288702989) (lf 6241853525) (lf 1711436585663037532)) (node (node (lf 10035389073414974177288) (lf 123159664394326) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 101717107957927) (lf 1558295504352788506) (lf 3408183)) (node (lf 32437539397651) (lf 139100906021037) (lf 15101272273) (lf 3359091)) (node (lf 15101075609) (lf 1663051) (lf 139104127639725) (lf 100066027552796))) (node (node (node (lf 2617368583) (lf 12483076154) (lf 2617368583) (lf 2617368583)) (lf 11812552846) (lf 1540279456911474710) (lf 3227907)) (node (node (lf 12013707411) (lf 15033213024) (lf 12013707411) (lf 12013707411)) (lf 66524816023593) (lf 68725718605901) (lf 3547567)) (node (lf 102815008776331) (lf 106115557171377) (lf 1892455) (lf 3375485)) (node (lf 10773348927599370633250) (lf 5436448781) (lf 15570960560) (lf 10940039198))) (node (node (node (lf 2885787659) (lf 133053792796736) (lf 2885787659) (lf 2885787659)) (lf 11879686289) (lf 66526426882073) (lf 3277077)) (node (node (lf 47830836387863) (lf 128658296356966) (lf 47830836387863) (lf 47830836387863)) (lf 1116998273120665752) (lf 123709890928797) (lf 3342675)) (node (lf 8117414155484147122316) (lf 1679555) (lf 13282128667113555558440) (lf 9664315408)) (node (lf 127005875298439) (lf 5302214671) (lf 68727597867123) (lf 138549069316126))) (node (node (node (lf 17043571204107) (lf 16241942642) (lf 17043571204107) (lf 17043571204107)) (lf 133603213598867) (lf 123709622493337) (lf 3522847)) (node (lf 100615985488007) (lf 35738222026805) (lf 1761439) (lf 3408225)) (node (lf 10671595673) (lf 963880284776317062) (lf 7181262891) (lf 105563317338136)) (node (lf 10994736873683535806474) (lf 50033618231379) (lf 2039929) (lf 1876131)))) (node (node (node (node (lf 1597575) (lf 126456051843126) (lf 1597575) (lf 1597575)) (lf 12684992683) (lf 7852433429) (lf 139104664527069)) (node (node (lf 14026940559) (lf 128657222615126) (lf 14026940559) (lf 14026940559)) (lf 101167352135830) (lf 121510733439179) (lf 3359035)) (node (lf 32437673615379) (lf 139101174472861) (lf 133606435250403) (lf 3539315)) (node (lf 1008911880251736208) (lf 50033081278475) (lf 139104127393965) (lf 13087506460))) (node (node (node (lf 4765048839) (lf 133053390143546) (lf 4765048839) (lf 4765048839)) (lf 35737416605713) (lf 119311441748119) (lf 3326211)) (node (node (lf 12013756563) (lf 133055940280416) (lf 12013756563) (lf 12013756563)) (lf 106115288719513) (lf 68725987057741) (lf 3260741)) (node (lf 1286173) (lf 1597507) (lf 57731273252903) (lf 3539325)) (node (lf 1876141) (lf 14027432139) (lf 1666395641519816754) (lf 10603749406))) (node (node (node (lf 5033287691) (lf 1597518) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 53332287234073) (lf 3490073)) (node (node (lf 47830836371475) (lf 133056611369066) (lf 47830836371475) (lf 47830836371475)) (lf 1414163272303001626) (lf 139103053717661) (lf 3490135)) (node (lf 1288046537603203086) (lf 1876169) (lf 136904835915977) (lf 9664503824)) (node (lf 3825606697) (lf 53331750412361) (lf 112434528969722038816768052) (lf 12483584058))) (node (node (node (lf 43432789811215) (lf 16913031292) (lf 43432789811215) (lf 43432789811215)) (lf 1089973376418857106) (lf 136904298930329) (lf 3309861)) (node (lf 7896026205551422750854) (lf 33539064504349) (lf 1585320401323098192) (lf 3539297)) (node (lf 10671562897) (lf 5973352521) (lf 129207851638955) (lf 117657945423896)) (node (lf 102815948431499) (lf 102158438002440724053245970) (lf 1693419988130136120) (lf 15704809578)))) (node (node (node (node (lf 1335443) (lf 138550679928886) (lf 1335443) (lf 1335443)) (lf 12684992653) (lf 14832836821) (lf 139104597410012)) (node (node (lf 3422724115) (lf 123159932829786) (lf 3422724115) (lf 3422724115)) (lf 35737953558581) (lf 14698504347) (lf 3522875)) (node (lf 85232590957988797898440714) (lf 1135012671898615964) (lf 827491) (lf 3375481)) (node (lf 352291) (lf 981896882577490058) (lf 843855) (lf 123155772080156))) (node (node (node (lf 11208417415) (lf 13087801408) (lf 11208417415) (lf 11208417415)) (lf 1450157) (lf 972895731106496662) (lf 3547567)) (node (node (lf 15944596496403) (lf 15704342629) (lf 15944596496403) (lf 15944596496403)) (lf 136901614297241) (lf 105181121531399715324264476) (lf 3342663)) (node (lf 51131384569869) (lf 811075) (lf 128108608643239) (lf 86871082516496)) (node (lf 12282306727) (lf 15906513101) (lf 134706483716275) (lf 119857371365406))) (node (node (node (lf 10403045515) (lf 14631329882) (lf 10403045515) (lf 10403045515)) (lf 63225610002451) (lf 119311441764505) (lf 3391773)) (node (node (lf 47832447049751) (lf 138555109113976) (lf 47832447049751) (lf 47832447049751)) (lf 103916399648923) (lf 9298167940976811344028) (lf 3391835)) (node (lf 1288046537603203086) (lf 1026937276964864194) (lf 15638012073) (lf 136349106503696)) (node (lf 11879653543) (lf 12396576851988690042896) (lf 136905641320661) (lf 639011))) (node (node (node (lf 9731956875) (lf 827470) (lf 9731956875) (lf 9731956875)) (lf 4094074901) (lf 9150593986187843240088) (lf 3244331)) (node (lf 10330573028832560988180) (lf 68723839311925) (lf 1585320401323098192) (lf 3211625)) (node (lf 15101075615) (lf 5973286921) (lf 1062978719843958954) (lf 126454038577176)) (node (lf 15771984011) (lf 133605361377491) (lf 136905641238713) (lf 16912449571)))) (node (node (node (node (lf 1543577607) (lf 12482887738) (lf 1543577607) (lf 1543577607)) (lf 11879669927) (lf 16443416725) (lf 1139544861982818492)) (node (node (lf 5570224147) (lf 128657491050586) (lf 5570224147) (lf 5570224147)) (lf 66524279136281) (lf 53332555817037) (lf 3440961)) (node (lf 102814874558603) (lf 1441187618913452080) (lf 1876195) (lf 3506553)) (node (lf 1400995) (lf 6241755211) (lf 15839592656) (lf 133051376877596))) (node (node (node (lf 9740205152083120300038) (lf 123158187999296) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12953460881) (lf 53332287348809) (lf 3244303)) (node (node (lf 1237015) (lf 16643981413) (lf 1237015) (lf 1237015)) (lf 136901614182553) (lf 139103053766861) (lf 3457359)) (node (lf 14832345243) (lf 1859779) (lf 127558852821158) (lf 102264245534736)) (node (lf 127005875314855) (lf 44535523106831) (lf 134156727763122) (lf 126454441230366))) (node (node (node (lf 13624369291) (lf 15435874371) (lf 13624369291) (lf 13624369291)) (lf 92487031319405306755432466) (lf 136903762043081) (lf 3408159)) (node (lf 100615582834823) (lf 103366643826842) (lf 1843415) (lf 3178845)) (node (lf 1302671) (lf 56630687948871) (lf 7315742819) (lf 10200834072)) (node (lf 12416589993) (lf 14027399313) (lf 1135043461982863588) (lf 14630469667))) (node (node (node (lf 10671480967) (lf 16241279054) (lf 10671480967) (lf 10671480967)) (lf 1396146674501828646) (lf 51133398278171) (lf 3277107)) (node (lf 17044376608787) (lf 106115557187757) (lf 1843417) (lf 3309933)) (node (lf 12953297041) (lf 15638012103) (lf 16980484331) (lf 138548666662936)) (node (lf 3288703019) (lf 1744981) (lf 136905573990584) (lf 12214362166))))) (node (node (node (node (node (lf 1138823) (lf 123157516910646) (lf 1138823) (lf 1138823)) (lf 7315267629) (lf 7852466261) (lf 1711436585663037500)) (node (node (lf 10035389090457605750796) (lf 14362124374) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 101717107957911) (lf 14832853203) (lf 3424567)) (node (lf 50029725442067) (lf 139100906021021) (lf 1859683) (lf 3391859)) (node (lf 15101075601) (lf 50033081294923) (lf 16980484301) (lf 102265050841116))) (node (node (node (lf 4764852231) (lf 15369453626) (lf 4764852231) (lf 4764852231)) (lf 11812520078) (lf 1540279456911376406) (lf 3260675)) (node (node (lf 10403111059) (lf 15369764960) (lf 10403111059) (lf 10403111059)) (lf 66524816023577) (lf 68725718605853) (lf 3178821)) (node (lf 120409073868947) (lf 12953559217) (lf 7047274595) (lf 3391869)) (node (lf 1417379) (lf 7315628109) (lf 1990771) (lf 100066161770526))) (node (node (node (lf 5033271307) (lf 136352327729216) (lf 5033271307) (lf 5033271307)) (lf 12953460905) (lf 66526963769429) (lf 3293461)) (node (node (lf 47830433718279) (lf 133056342933606) (lf 47830433718279) (lf 47830433718279)) (lf 1531963) (lf 139103322218701) (lf 3359063)) (node (lf 1302559) (lf 1745091) (lf 16712016103) (lf 117657408552976)) (node (lf 8486322021408760414342) (lf 5302181903) (lf 66528306159701) (lf 12214255651))) (node (node (node (lf 43431850270731) (lf 16643981379) (lf 43431850270731) (lf 43431850270731)) (lf 837769598262853778) (lf 136903762026649) (lf 3178789)) (node (lf 118209782210711) (lf 35738222026797) (lf 123159933796510) (lf 3440993)) (node (lf 10671595665) (lf 1035937878814244998) (lf 130307900334283) (lf 10201096216)) (node (lf 12550774955) (lf 63228026200147) (lf 66528305946681) (lf 15435874339)))) (node (node (node (node (lf 1204363) (lf 128655075131446) (lf 1204363) (lf 1204363)) (lf 15906218155) (lf 14564368595) (lf 139104664527037)) (node (node (lf 1204243) (lf 133055269191766) (lf 1204243) (lf 1204243)) (lf 101167352037526) (lf 121510733439131) (lf 3391803)) (node (lf 32437673615371) (lf 139100905906333) (lf 8634112179769926238370) (lf 3309941)) (node (lf 1008911880251703440) (lf 99740291179273090748661770) (lf 9298226494919463764140) (lf 10469621788))) (node (node (node (lf 10134610055) (lf 136351925076026) (lf 10134610055) (lf 10134610055)) (lf 35737416572945) (lf 14564384967) (lf 3350935)) (node (node (lf 14161240211) (lf 136354475212896) (lf 14161240211) (lf 14161240211)) (lf 136902151184567) (lf 53332555702301) (lf 3293509)) (node (lf 51129237069845) (lf 581699) (lf 6913024071) (lf 3383707)) (node (lf 125355869667490) (lf 14832738507) (lf 1666395641519685682) (lf 13087522846))) (node (node (node (lf 2885902347) (lf 14362001475) (lf 2885902347) (lf 2885902347)) (lf 63225878454323) (lf 66526963769369) (lf 3522841)) (node (node (lf 47832446984211) (lf 136355146301546) (lf 47832446984211) (lf 47832446984211)) (lf 1414163272302936090) (lf 139103053652125) (lf 3539287)) (node (lf 157232243359766) (lf 1745101) (lf 136904835915945) (lf 15369109520)) (node (lf 3288670217) (lf 53331750412305) (lf 112434676543674628493180980) (lf 12886237248))) (node (node (node (lf 43432789794827) (lf 14362001486) (lf 43432789794827) (lf 43432789794827)) (lf 7852171315) (lf 136903761928345) (lf 3326245)) (node (lf 1253401) (lf 33539064438813) (lf 193520556802136) (lf 3162467)) (node (lf 12953313433) (lf 7047094345) (lf 129758144512202) (lf 119856968712216)) (node (lf 129205167038635) (lf 102158438020455122562727954) (lf 13872496542763149099064) (lf 16241680498)))) (node (node (node (node (lf 1597587) (lf 105565599039546) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 16443449557) (lf 139104597409980)) (node (node (lf 5570207763) (lf 14630559834) (lf 5570207763) (lf 5570207763)) (lf 35737953558569) (lf 990912328639266970) (lf 3350935)) (node (lf 102815008792731) (lf 1581121) (lf 860261) (lf 3408249)) (node (lf 417827) (lf 1053954476615417994) (lf 15906709713) (lf 10469810204))) (node (node (node (lf 13355901063) (lf 12885540928) (lf 13355901063) (lf 13355901063)) (lf 12953460905) (lf 1777753) (lf 3383707)) (node (node (lf 10182981059645284720658) (lf 15705350250) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 106115288604825) (lf 139103322218715) (lf 3162443)) (node (lf 10478164998020038606868) (lf 1630403) (lf 128108608413863) (lf 9663963152)) (node (lf 11342766215) (lf 15906611405) (lf 133605898215603) (lf 123155906297886))) (node (node (node (lf 11476787339) (lf 15033172035) (lf 11476787339) (lf 11476787339)) (lf 63225878437907) (lf 123709622509769) (lf 3490077)) (node (lf 47832446984199) (lf 103916399583387) (lf 9298167940976811278492) (lf 3440987)) (node (lf 10671579279) (lf 1630279) (lf 136904835670185) (lf 138548129792016)) (node (lf 12416524455) (lf 15101206733) (lf 139104664576213) (lf 1335374))) (node (node (node (lf 9731956871) (lf 1876046) (lf 9731956871) (lf 9731956871)) (lf 7852171285) (lf 9150593986187843141784) (lf 3309867)) (node (lf 10330573028832560988168) (lf 35738221912093) (lf 15101305049) (lf 3309929)) (node (lf 10537345169) (lf 7047028745) (lf 129207784521898) (lf 128653061865496)) (node (lf 129205167022219) (lf 133605092909203) (lf 136905641107641) (lf 16912769148)))) (node (node (node (node (lf 2617319431) (lf 117660227125306) (lf 2617319431) (lf 2617319431)) (lf 11879637135) (lf 1761367) (lf 3162371)) (node (node (lf 3422773267) (lf 133055537627226) (lf 3422773267) (lf 3422773267)) (lf 35737953542169) (lf 68725987057755) (lf 3473729)) (node (lf 120407060603019) (lf 175926223011896) (lf 1908965) (lf 3539321)) (node (lf 1466531) (lf 5167996941) (lf 15839592624) (lf 136349911810076))) (node (node (node (lf 9740205152083657170950) (lf 15369502784) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1581233) (lf 66526963769431) (lf 3457297)) (node (node (lf 17044108140563) (lf 16644874360) (lf 17044108140563) (lf 17044108140563)) (lf 864792845495894168) (lf 121510733389981) (lf 3211601)) (node (lf 121506572230797) (lf 630857) (lf 127558852591782) (lf 105562780467216)) (node (lf 12282290311) (lf 5436465167) (lf 1099011914909499570) (lf 128653464518686))) (node (node (node (lf 13624500363) (lf 15436636262) (lf 13624500363) (lf 13624500363)) (lf 102816619585683) (lf 119311441666201) (lf 3440927)) (node (lf 118209782161559) (lf 103366643761306) (lf 1843359) (lf 3244381)) (node (lf 10671579287) (lf 98531217785703672605851654) (lf 7315742795) (lf 10939990040)) (node (lf 15637815465) (lf 15101206673) (lf 1117027414004498644) (lf 14631067738))) (node (node (node (lf 711647915559436422) (lf 16643981390) (lf 711647915559436422) (lf 711647915559436422)) (lf 1396146674501828630) (lf 1558296054712647754) (lf 3309875)) (node (lf 17044376608779) (lf 106115557187741) (lf 1843409) (lf 3342701)) (node (lf 15100780689) (lf 14564335817) (lf 15906726093) (lf 86871887822876)) (node (lf 4094009387) (lf 5973385299) (lf 136904768684216) (lf 13087719478))))) (node (node (node (node (node (lf 1204359) (lf 12214640694) (lf 1204359) (lf 1204359)) (lf 7315234829) (lf 5973385237) (lf 1711436585662906428)) (node (node (lf 10035389090457605750792) (lf 15369683030) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 100617327796375) (lf 14832853195) (lf 3506487)) (node (lf 32437539397643) (lf 106115557073053) (lf 63229100089443) (lf 3424627)) (node (lf 1008893188419813520) (lf 58829979623499) (lf 16980484269) (lf 105563585773596))) (node (node (node (lf 2617434119) (lf 126456320278586) (lf 2617434119) (lf 2617434119)) (lf 11409866894) (lf 1540278906820018198) (lf 3285391)) (node (node (lf 12013723795) (lf 126458870415456) (lf 12013723795) (lf 12013723795)) (lf 66524279021593) (lf 68725987057749) (lf 3195205)) (node (lf 120409073868939) (lf 12953526449) (lf 7047274567) (lf 3416479)) (node (lf 1417385) (lf 6241755149) (lf 64329148424243) (lf 102265185058846))) (node (node (node (lf 1812062219) (lf 138551351017536) (lf 1812062219) (lf 1812062219)) (lf 11879653521) (lf 53332287332377) (lf 3375385)) (node (node (lf 47832447000599) (lf 136354877866086) (lf 47832447000599) (lf 47832447000599)) (lf 33539064487963) (lf 123709890863261) (lf 3408215)) (node (lf 17044242358287) (lf 1679561) (lf 15638257865) (lf 119856431841296)) (node (lf 1384489) (lf 12322785372643846045710) (lf 68727329415253) (lf 12215148598))) (node (node (node (lf 17043571204103) (lf 16644595832) (lf 17043571204103) (lf 17043571204103)) (lf 1089973376620322978) (lf 136904298930377) (lf 3227941)) (node (lf 118209782145159) (lf 35738222026781) (lf 1843297) (lf 3490145)) (node (lf 12953313437) (lf 1646665) (lf 130307900334251) (lf 13087473688)) (node (lf 11611234443) (lf 63228026216531) (lf 1693419988130267224) (lf 15436374118)))) (node (node (node (node (lf 1335435) (lf 133053121708086) (lf 1335435) (lf 1335435)) (lf 12685025453) (lf 14832804051) (lf 139104664395965)) (node (node (lf 1543675923) (lf 136353804124246) (lf 1543675923) (lf 1543675923)) (lf 100617260679318) (lf 14698569931) (lf 3440955)) (node (lf 50029859659787) (lf 864795044787617948) (lf 8929260084949279064226) (lf 3342709)) (node (lf 1008911880117485712) (lf 129207314784459) (lf 876647) (lf 117658213859356))) (node (node (node (lf 11208351879) (lf 138550948364346) (lf 11208351879) (lf 11208351879)) (lf 12953460909) (lf 14430134471) (lf 3449251)) (node (node (lf 14161436819) (lf 138553498501216) (lf 14161436819) (lf 14161436819)) (lf 101717107875993) (lf 68725987057693) (lf 3342661)) (node (lf 51129237069837) (lf 614467) (lf 6912794663) (lf 83572547584016)) (node (lf 1368103) (lf 15906480331) (lf 1666395090623021106) (lf 10603839518))) (node (node (node (lf 5033385995) (lf 14362894422) (lf 5033385995) (lf 5033385995)) (lf 32439284424723) (lf 103972048106303450790821912) (lf 3244315)) (node (node (lf 30238650327047) (lf 138554169589866) (lf 30238650327047) (lf 30238650327047)) (lf 1414162721943142426) (lf 9298167940976811344076) (lf 3293529)) (node (lf 157232243359758) (lf 1876173) (lf 16712016073) (lf 126453501706256)) (node (lf 7046897705) (lf 53331750395921) (lf 112434676557187076642734132) (lf 1335363))) (node (node (node (lf 43432789794823) (lf 14630469710) (lf 43432789794823) (lf 43432789794823)) (lf 3825639445) (lf 9150593986187843240136) (lf 3162407)) (node (lf 48932092846103) (lf 68723570860061) (lf 193520556802128) (lf 3309923)) (node (lf 15100797081) (lf 5436416009) (lf 129758144512170) (lf 123155503644696)) (node (lf 12550758539) (lf 133605092925651) (lf 1693419987324829752) (lf 16643981347)))) (node (node (node (node (lf 873787397950750854) (lf 12482797626) (lf 873787397950750854) (lf 873787397950750854)) (lf 15906218125) (lf 16443482325) (lf 139104597278908)) (node (node (lf 1812127763) (lf 15369715802) (lf 1812127763) (lf 1812127763)) (lf 35737953558553) (lf 1810525) (lf 3375425)) (node (lf 102814874558611) (lf 35738222010417) (lf 893029) (lf 3424633)) (node (lf 811043) (lf 1679437) (lf 15906709681) (lf 126454307012636))) (node (node (node (lf 13356032135) (lf 117660629778496) (lf 13356032135) (lf 13356032135)) (lf 11879653521) (lf 53332287348821) (lf 3211529)) (node (node (lf 10182981059645553156114) (lf 16241279077) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 136902151184553) (lf 139103053766869) (lf 3342667)) (node (lf 10478164998020038606860) (lf 1663171) (lf 127008828350631) (lf 10939924496)) (node (lf 15503532199) (lf 5436465227) (lf 134156727894226) (lf 10604027934))) (node (node (node (lf 13624270987) (lf 15033983072) (lf 13624270987) (lf 13624270987)) (lf 92484965266054652776169490) (lf 136904298930391) (lf 3522845)) (node (lf 100615582834835) (lf 102816351084699) (lf 9298167940976408625308) (lf 3490139)) (node (lf 1302683) (lf 47834058006599) (lf 9150634525732254580904) (lf 85772107743256)) (node (lf 11342766217) (lf 14027432081) (lf 139104933028053) (lf 14362001443))) (node (node (node (lf 10671497359) (lf 15435874382) (lf 10671497359) (lf 10671497359)) (lf 1499191) (lf 9150593986187708924056) (lf 3326251)) (node (lf 7969822186296669536392) (lf 68723839311917) (lf 1843421) (lf 3342697)) (node (lf 12953297049) (lf 14027399367) (lf 1941613) (lf 133051108442136)) (node (lf 8633913990596238000266) (lf 133605361344659) (lf 136905574121688) (lf 102266795671606)))) (node (node (node (node (lf 4764803079) (lf 119859250413626) (lf 4764803079) (lf 4764803079)) (lf 11476983951) (lf 47834326425623) (lf 3187075)) (node (node (lf 5570256915) (lf 136354072559706) (lf 5570256915) (lf 5570256915)) (lf 66524816023605) (lf 53332555816989) (lf 3506497)) (node (lf 120409073885339) (lf 175926223011888) (lf 1941733) (lf 3187075)) (node (lf 1859747) (lf 6241787981) (lf 129757943038128) (lf 138548935098396))) (node (node (node (lf 1138699) (lf 126456722931776) (lf 1138699) (lf 1138699)) (lf 1450129) (lf 53332287348761) (lf 3522833)) (node (node (lf 47830433718291) (lf 16912449637) (lf 47830433718291) (lf 47830433718291)) (lf 1116998273120780456) (lf 139103053766813) (lf 3162451)) (node (lf 14832607389) (lf 11953940565911115726914) (lf 127008761233574) (lf 9664225296)) (node (lf 15503646887) (lf 5302214727) (lf 133605831098546) (lf 133051511095326))) (node (node (node (lf 42333143965709) (lf 15704342595) (lf 42333143965709) (lf 42333143965709)) (lf 133603213631667) (lf 136903762043033) (lf 3473695)) (node (lf 100615985488019) (lf 102816283967642) (lf 1794263) (lf 3318163)) (node (lf 10671579279) (lf 127008023060679) (lf 7315742763) (lf 100065759117336)) (node (lf 15637881001) (lf 1008921229187940496) (lf 1135041812513980628) (lf 15033172003))) (node (node (node (lf 44533509398543) (lf 16912449614) (lf 44533509398543) (lf 44533509398543)) (lf 1396146674501730326) (lf 1558296054712647706) (lf 3326259)) (node (lf 32437673631771) (lf 139101174472891) (lf 15101305049) (lf 3285391)) (node (lf 15101075613) (lf 15638077641) (lf 15906726061) (lf 10469269532)) (node (lf 3020251149) (lf 6241820755) (lf 2072701) (lf 12214452278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x196246ac37d06a5 0x235e34b86598e5a 0x1cb434b48d9829a 0x237646b831e91b7) (w 0x20b446fc1110299 0xb6a470c89f0f82 0x18cc35048e3814a 0x1a7a472c3210d43)) (q (w 0x239e33083210c62 0x1c5a474c0f905b5 0x23b634d88eb8e32 0x14e2477c3210bd2) (w 0x11741a948f18a16 0x23ce38c86e488bb 0x23d627887178e2e 0x196437048f78bd6))) (q (q (w 0x1c4a47dc15111f3 0xa942f548fd8e5a 0x240639686e091ff 0x1a2a481c8f909e1) (w 0x2416370868b8e5a 0x68c35686df0cd5 0x23b41904907867e 0x240c0a649098bd6)) (q (w 0x23f647e86809217 0x243619b833b0ad9 0x1c6a487c2910515 0x18cc33149118c62) (w 0x244e0f882268cc7 0x245606d81bd0519 0xb6248bc5b10ad9 0x34c46f491984be)))) (q (q (q (w 0xc7417387909237 0xa4405d828a923b 0x2486088814e923f 0x248e0ce8263002d) (w 0x199433cc71f0cf1 0x9ea492c1a304b2 0xba418d49278532 0x88c02b85708637)) (q (w 0x7a4119857f1253 0x23a617088e89257 0x1852496c0c102a1 0x1a5a497c20b041a) (w 0xc7416489318d16 0x19740a8493385d2 0x24de2bd859a926b 0x151449cc1bf0a75))) (q (q (w 0x24f62e885ba9277 0x54249fc57b0ad9 0x1aaa4a0c31f11ae 0x1b8a4a1c6430dfe) (w 0x13bc4a2c7250e4e 0x25262a785f6928f 0x5a4a5c30505b5 0x1c8a4a6c84f0fb2)) (q (w 0x1ba437346358c6a 0x13bc4a7c69f0dcf 0x1aee38086ba92a3 0x13ba317c62f0d09) (w 0x1c9c34c495391f2 0x255e18f89558e4a 0x1b844acc72d0da1 0x2576318869092b7))))) (q (q (q (q (w 0x196c346c7270d19 0x25764ae86d692bf 0x1f7642987dd002d 0xc7a4b0c9590e45) (w 0x21ac00b496392a2 0x1f3400b49658fea 0x215c00b47cd9066 0x1f2c00b47e18fc2)) (q (w 0x1bfc33447cb9032 0x259e05a81a30c86 0x250e19f89430169 0x25a626284c106a5) (w 0x11724b5c2b50359 0x6fc110445388a6 0x25b64a7831e88bb 0x1a023f1c7e3002d))) (q (q (w 0x23f413f496f8e5a 0x244648885ea92e3 0x1a5a4b9c8ed0bd5 0x92c165497592de) (w 0x25e6318868692ef 0x184a4bdc66104fe 0x1b224bec51f0a42 0x260632e897f8e32)) (q (w 0x1cb43624983884a 0x19724c2c7130d8b 0x25e414049878c5e 0x1f1c00b49898cc2) (w 0x244436547c78ffa 0x200414c888e9223 0x6fc147498b906e 0x263e25d8352931b)))) (q (q (q (w 0x2014400843d1021 0x264e36286e09323 0x1c924cac4ef084a 0x18c433049978e4e) (w 0x19860ec81ac8c63 0x201441d82991159 0x1f6411a81ac9333 0x25aa4cdc20f110e)) (q (w 0xbec17f88c10fea 0x96c313867a933b 0x1f640d646278cd2 0x1a9419f4669910e) (w 0x66c0ce82d88fb3 0x147c2908614933f 0x25ae4cf896b1343 0x1fd646087f50359))) (q (q (w 0x19b24cfc2b512d6 0x17ea316c1a30c5a 0x82416c466d8ba2 0x19824d1c2fb0652) (w 0x6642fd85fd0a42 0x269629085b88cc3 0x8824d3c2ff05b5 0x7c42b849a983e2)) (q (w 0x26b611e83289357 0x16e24d7c68d0d05 0x92c16d49b18ba2 0x26d6285856e9367) (w 0x1b4a35cc72d0d71 0x26e636389b78e4e 0x23224ddc50b0b7d 0x198c0a449bd8a8a)))))) (q (q (q (q (q (w 0xf9c23f41498d9a 0x212c43a8968937f 0x17442fb49c187b2 0x197e35d865e9387) (w 0x14f235dc5451111 0x24d24e2c1b70a92 0x2e2342c6850e32 0x5420a0c4190282)) (q (w 0x6fc29e49359306 0x27260df8226938f 0x272e3dd85930f5d 0x1ebc4e6c5910f79) (w 0xba4173879e939f 0x1e6c173882a93a3 0x1e6417c88ce93a7 0xcd419d853e93ab))) (q (q (w 0x239e473815093af 0x22224ecc5451395 0x5a4edc86d0b26 0x16da3eac84b0faa) (w 0x88a4eec51b0a42 0xdfc2ab49df83de 0x8924f0c5a10b3a 0x1e5a4f1c1b3046a)) (q (w 0x279641387bb01fe 0x279e28e85210bf1 0x35c4f4c25d0515 0xdf41c085a293d7) (w 0x22bc252889293db 0x8542b849ef8f26 0x69c16049f18416 0x1c1e38c870693e7)))) (q (q (q (w 0x1cb438149f58d1e 0x27de2bb859c8e5b 0xc724fcc1a7057d 0x18d438149fb92aa) (w 0x13ce38b84f28c6b 0x1c52381c51f0b19 0x25bc3914715932e 0x27fe34b831c93fb)) (q (w 0xc74500c9310595 0x281638f861c9407 0x281e0d180030cca 0x17aa504c5410bd1) (w 0x11342f545c58b8a 0x28362e187c09417 0x1682382c7270e09 0x28343e14a0f8452))) (q (q (w 0x187c30e8002941b 0x187e2e185ac8c3b 0x284616489af0501 0x23f613f88fd0bdd) (w 0x135a509c20903ed 0x284c11244d7827e 0x5943a24a13844e 0x6640cd8226942b)) (q (w 0xa643bc4a139426 0x24c41664a17852e 0x1a4a50dc31d1433 0x15dc30446338c66) (w 0x282e14d8a0a8d27 0x143a279c44d09e6 0x1c8a287c19f0a36 0x16c2ba4a1d8d16))))) (q (q (q (q (w 0xdfc1ef4a1f80b2 0x15d2510c59d0b42 0x15ba511c05500ae 0xdc1124a258af6) (w 0x28a60f88222944f 0x28ae2e082e10c2d 0x1ea2516c57b0c25 0xa644334a2f8532)) (q (w 0x12dc4c74a319066 0x8341088222931f 0x82c10782229467 0x28de0e98222946b) (w 0xca251cc2510595 0x151c2cd4a3b8552 0x28fe2bb859a947b 0x1afa520c4170c31))) (q (q (w 0x290e35286bf8e3e 0x21fa35ac71f0d69 0x15042f74a458b86 0x185a524c5a3148f) (w 0x6bc13f4a4b85fe 0x293e14d8844949b 0x17a2528c2ef0f0d 0x104c1a9497192e2)) (q (w 0x16840ee855694a7 0x83c1874a558b36 0x2966233835294af 0xb0a507c577141d) (w 0x103c1a94a5b834e 0x297e2ef85f694bb 0x170c530c4430bd5 0x299612582de94c7)))) (q (q (q (w 0x5a533c1f3044d 0x1a923aec7670eba 0x1a9619f8003140a 0xd4a307c60f0bc1) (w 0x148452f43d987b2 0x97c1474a058bee 0x29ae12f82de94d3 0x1e3a536c4150c25)) (q (w 0x1432537c8810212 0xde41b1450d8a36 0x25b64b684ec94e3 0x134e269834d09a9) (w 0x17da26ac4170b6d 0x17ea539c55508b6 0x68a53ac5f703be 0x260421146278c4e))) (q (q (w 0xea4103890694ef 0x182414f82a30816 0xc7409a81370c0e 0x81e34b86510e46) (w 0x53253cc8f909d9 0x97c2df4a7b8186 0x29fe393865a94fb 0xba4165895f029d)) (q (w 0xe141c586a49503 0xbe408082069507 0xdfc1bb853c840f 0x2a1e28585b6950b) (w 0x29ec544c95f0599 0x1a1413e4a8b81fe 0x2a3617c831c8d0b 0x16324b9c9730639))))))) (q (q (q (q (q (q (w 0xf9c400458d876a 0x2a3e27084e31006 0x168a548c2450b39 0x264c2784a938a8a) (w 0x1b4a54bc425152b 0x120446f86d394fe 0x118c1a94a7f8222 0x15042d1446388d2)) (q (w 0xa9419085ef0452 0x29662308a589533 0x16321ecc3d507b1 0x16362d1859b0422) (w 0x6dc00b81e70359 0x16241a94a9b8382 0x53a54ec9ed0b3a 0x1ac1e689039206))) (q (q (w 0x2a8607f814c953f 0x29ec061843f1305 0x2a9624e84809547 0x13b251bca37044d) (w 0x2a9e23f895b92b6 0xe3431586950d6d 0x97c2dc4aa98006 0x2ab612585ba9557)) (q (w 0x2ab24bcc9790d95 0x92c13e4aad8b82 0x261e4c3827c955f 0x23cc2764ab1829a) (w 0x26040a846c98d92 0x260c0a648f38846 0x29aa559c0d31307 0x152429d4ab583ea)))) (q (q (q (w 0xf2c2784ab78376 0x1c9c37184ec9573 0x127430187258e4a 0x6e4157828c9577) (w 0x1abe357833e8373 0x1a0255ec0370a75 0x255430446819202 0x255603081509203)) (q (w 0x1b8455fc3c909dd 0x2b0e4a286029583 0x31c54b4ac589d6 0x2b262a885f8958f) (w 0x2a32365c6e90d95 0x1a22565c6eb0d42 0x2b2c27646898d46 0x2b3617782ca9597))) (q (q (w 0x2b3e27788f9029d 0x5324a3c9470c11 0x1b7c3864ad181a6 0x2b4e19f85cd0d5a) (w 0x108a56ac1db0519 0xd41474ad792fe 0x7542fe4ad98a7e 0x14ea56dc54d0a76)) (q (w 0x1aa419f4add8376 0x2b7e4ad847c8d53 0x14e429d803706c5 0x2b8e2a285f695c3) (w 0x542572c5d10c25 0x4442404ae78176 0x1ab6356833e95d3 0xc72575c5e10b6d))))) (q (q (q (q (w 0x1c5c2f34aed854a 0x2bc61eb85a095df 0xcfa579c4fb0bf5 0x1ba436b4a439486) (w 0xc7446d86d08daf 0x236e27e85a08da3 0x184a57ac0d304f9 0x24141654af7896e)) (q (w 0x15b402e8392920b 0x23b418e4af98ade 0x1754260861295f7 0x2bfe1c1856c95fb) (w 0xb6a580c2e10651 0x15042ce4b0385fa 0x2c1e4b48612960b 0x13c2584c5410bcd))) (q (q (w 0x15142cd4b0b8792 0x2c3e035814e961b 0x2c4614580330511 0x143a589c2ad0bf5) (w 0x67c286450f8676 0x9ae0ce826a8a1b 0xfe22ecc5210bb1 0x14842ee43f98672)) (q (w 0x177e29085de8bbb 0xd8a288c19f0a21 0x6741344363866a 0x7de0cd81f684d3) (w 0x7121c9c3370725 0xcd41b241c58332 0x176e29085da86cb 0x992133c19d04cd)))) (q (q (q (w 0x14842f04265833a 0xe5619b83948bc3 0x29c22abc51d0aad 0x105c3074a71866a) (w 0x78e0c981e28c1f 0x17322a1c5150a85 0xcbc1c645cd8a32 0x173e28c85ce871b)) (q (w 0x96a2e5c5190b95 0x65412c425b832a 0x95e0ca825684b3 0xfb22bcc5170af1) (w 0xcc41f443ed8662 0xfae19883ea87d3 0xd720d8c1910361 0x65c284435d865a))) (q (q (w 0x142603c8a66832f 0x267a0dcc0db0371 0x654492499d933a 0x267e0cd8a9a924b) (w 0x2a0a533c32f1551 0x10fc5634a83865e 0x18a631480029537 0xa315c62b0005)) (q (w 0x188c00146218c42 0xe31280028c47 0x68a312c6650345 0x19ac0d146658cce) (w 0x199e353833e8347 0x194a19fc6ab067d 0x1c6432446538e4e 0x18f6380863c8c93)))))) (q (q (q (q (q (w 0x1952325c6e90c95 0x1a8c31f46558dd2 0x1936351864c8c7f 0x1bb232bc6a30cad) (w 0x1c7c337466b8e3e 0x188639086208cdf 0x188a333c7210ccd 0x1c4433246238e22)) (q (w 0x1a8e38886a88ccb 0xa31cc6ff0c71 0x1bfc19f40038dfe 0x191636f8644867f) (w 0x18a2353c6df0d9d 0x1b7c35646298dbe 0x19de34a86768d53 0x18aa33fc6950cfd))) (q (q (w 0x66400b462b8d2a 0x67e0cf80168333 0x5a0cdc19b002d 0x69400b419d833a) (w 0x1a563e78016834b 0x5a355c7a3002d 0x1fb400b46ad8fce 0x1b7e3c080168d9f)) (q (w 0x5a374c7f1002d 0x1cdc00b46ed8fd6 0x2600481ac802f 0x6b2007c00f0359) (w 0x1f440d640138026 0x144c1998196835b 0x1bfe42c87e2832f 0x1442286c33b0a19)))) (q (q (q (w 0x148430745118a36 0x67e19d819e8c1f 0x6b234ac32b0d29 0x1eb435541ad90b2) (w 0x1ab642e86ac8d57 0x1b7a367c8630d9d 0x219c37446df8f16 0x1bb643086ec8dd3)) (q (w 0x25aa00bc741002d 0x1a34165470185fe 0x1c660848acc8e23 0x67238fc28504c9) (w 0xc72390c00f0012 0x2bc2dc472785ce 0xed42d0473787f2 0x1e8e1b589068f03))) (q (q (w 0x19f23e7c6d3029d 0x2614211467d8c52 0x1c4432d47d18bd6 0x1f8e47585ee8e23) (w 0x40456847e78cba 0x1fb62c28a548fd7 0x16fa26ac40f09a9 0x1c0a3f8c5b90822)) (q (w 0x218e2cd85a30422 0x18aa4b5c6d30905 0x2aa60a880d10196 0x67a563c5d315c5) (w 0xc7a566c0e301be 0x2a41fc49019202 0x2c5e31586f0962b 0x17ba58cc229063d))))) (q (q (q (q (w 0x8a42a0832111da 0x16ea476c5a10b36 0x2c761258b1b87c2 0x29ea58fc1af0a79) (w 0x37c1454b218202 0x15142c64b2384c2 0x2c9e125890e964b 0x168c2bb82291201)) (q (w 0x2b5a480c5450b36 0x2c0256bc65d0886 0x11845634b018522 0x2cae2bb86029653) (w 0x11fa596c6a10639 0x26e4211496192c2 0xf9c22180c308fe 0x1f4606387d09373))) (q (q (w 0xc724b0c9610c0d 0x255c3034b2f91ae 0x2cc6182861692af 0x108a56bc0c315ad) (w 0xbc0cc4b33818e 0x1f4614d87d0966b 0x2cde22180c311e5 0x17aa59cc0c30845)) (q (w 0x1a84389831d1456 0x1bea59dc6cd0d8a 0x54237dc5790d52 0x2c5c0cb4b3d80d6) (w 0x9f42d385ea962f 0x23ac34b8a98967f 0x25ca5a0c65d0cb2 0x175c3094b4385d2)))) (q (q (q (w 0x2d1e2a28ae0968b 0x11fa5a4c57f0b39 0x1b525a5c101094a 0x15042cd4b4d8e0e) (w 0x2d3e36a88eb0bce 0x11f437784a10d51 0x16a41df8357032e 0x1c4c362872d0842)) (q (w 0x29542a085230bce 0x15642be8b4f0b36 0xd5e1f385c3072e 0x15b25a7c5dd0c25) (w 0x1b9c2784b51875a 0x2d5652183ea96a7 0x10845abc3b909d5 0x1b544db897f0dc6))) (q (q (w 0x13ac4c9842096b3 0x2d6423e83b7077e 0x73e0e7854296b3 0xd4a5acc3e716b1) (w 0x29b25adc4cb099a 0x1be42bc4a6d8826 0x2d762a385388df3 0x150451f4b5f86be)) (q (w 0x120251fc5e70c06 0x11fa3e7c1010f9e 0xd7c29c4b6187c2 0x2d7e2858b5e96c7) (w 0x2d961bd83770b35 0x2d9e2d0837f0b39 0x15b25b4c2490b45 0x9c42e64b6b8a16)))))))) (q (q (q (q (q (q (q (w 0xfbc2db4b6d8bde 0x2db42f34b6f8baa 0x2dc60dd828c96db 0x1084212809b07d9) (w 0x179c0e785ea8137 0x199c37988f5039f 0x1a8c36e84b08de7 0x16a405083e88963)) (q (w 0xe3c2b640a18b56 0x1c9430343e98afa 0xc744a784ec8e4b 0x2cb659686ea96e7) (w 0x1252050ca430141 0x14e2521c1270722 0xdec29d4b758ace 0x3e4485437b8a7e))) (q (q (w 0xb9c4b64b77892a 0x2dee25784ec96f3 0x245e2bd89171459 0x142c5b583ad15f1) (w 0x2dae13482de95f3 0x24da5bec9530299 0xb725bfc37d0702 0x2e0e0fa8b818236)) (q (w 0x218a103c4a5040d 0x28fa431c3470a8e 0x2d2a51fc99711d6 0x2d3a5c2c65b136e) (w 0x97c1444b878b0a 0x2e2e2a389369713 0xc7c304822913ed 0x1bac37186a1132e)))) (q (q (q (w 0x240648083c909de 0x12e625e84b906a5 0x19ce332867303c5 0xca2480c5451201) (w 0xbbc4a349f7855a 0x16143094b8d895e 0x2e46135828e971f 0xd4a5c9c0e30386)) (q (w 0x11441a94b958a9e 0x152c5b1445188b6 0x14e41bc8ae096c7 0x11b42328352972f) (w 0xf8454a84229733 0x105c52f4a9596ee 0x23525bbc54515c6 0x297a46ac4130762))) (q (q (w 0x166a5cdc3490a9e 0x27c430c4b9d8afa 0xba418e4b9f8b06 0x2e8e174831e9743) (w 0xb6416e80ab04d1 0x2e9e0618a96974b 0x297e1a4837f14bd 0x18625d4c5410a71)) (q (w 0x2eb62c18bab861a 0x17f25d7c2b10bf9 0x15ec2a8859d03b6 0x2ece1ec89369763) (w 0x2e725dac03514e1 0xf242d04bb787b2 0x27ee4fd86069773 0x2eee12f81ed05b1))))) (q (q (q (q (w 0x2b925dec3f70b7d 0xba44804bbf931e 0x2f0e10a86169783 0x17ea5e2c0c10299) (w 0x97c16d4bc78566 0x2f2e179831c9793 0x2b9430a830509a1 0x161c30a4bcd8ba2)) (q (w 0x1cde39b85b6979f 0x2d8a5e8c2fb0651 0x15f41a94b638a16 0x2f562c28b9897a7) (w 0x299c359833d06b9 0xa402780970c56 0x108c210847d08fe 0x7260e489068053))) (q (q (w 0x1ace3ec86b50719 0x2cca483c5830c29 0x2d141a94b33887e 0x3f45544b45931e) (w 0x16045a74bd7829e 0xf9c0144bd986a6 0x1b8c51f86e48053 0x11ba5edc4ed147f)) (q (w 0x2f762bd8b7f14da 0x13b25efc5c30c0d 0xd242684be18e2e 0x2f962d3827c97c7) (w 0x294a5f3c0d302a1 0x49c55a4a53875a 0x2fa62e985b6956b 0x15ec5bf8a6d06a5)))) (q (q (q (w 0x2fb60ed85a297d7 0x2fbe1a3834d08dd 0xba4304855f0591 0x2fce2a48a9097e3) (w 0x29725fac26305bd 0x2f842f74a5d875a 0x1b144ac802897ef 0x95a014c4ed0dc2)) (q (w 0x1aa438642578cf6 0x2fe621e84f08cf7 0x2e1a577caef09e1 0xaec2fe4b87869a) (w 0x25dc2dd4bfb8a9a 0x2ffe1f3842297fb 0x25ca600c3e70841 0x248c16d4c038b86))) (q (q (w 0x30c1f388f2980b 0x2426152890891e7 0x2f62603c95d0599 0x23542fb4bd992d2) (w 0x3043424c098c26 0x166c2f886129817 0xadc2fe4c0d8b0a 0x304627e85a2981f)) (q (w 0x1c922efc4150bbd 0x42423f4725895e 0xcc05481989827 0x255e2e18956982b) (w 0x305e40685910ffd 0x101c137809512cd 0x11fc0e5820301e2 0xc7418f8137026a)))))) (q (q (q (q (q (w 0x1b84350865712b2 0x2b2a078c2e70dd6 0xa944084657895e 0x2b2e0f882de92cf) (w 0x2e8a60cc2e7063d 0x15d260dc49d12a2 0xbbc3044c1d8a16 0x30860f08222983f)) (q (w 0x1ffc611c5931015 0x7d60fa82de984b 0x309e22682a516e5 0x18aa614c23f0e71) (w 0x2f2a615c10b021a 0x9c43034bcb853e 0x2e8a138c2f3063a 0x2de250cc2e91432))) (q (q (w 0xa7418e4b79893e 0x3c3e34c2d85c6 0x2f6a617c8090026 0x20145edc5c3093a) (w 0x1ff422884551022 0x203c1a384351012 0xde42c9880b11e2 0x164440689371026)) (q (w 0x16a222ac38106fa 0x20440cb8c318b86 0x20143548a590dde 0x11f424e84a30942) (w 0x20041f38c01077e 0x1b144ac872d08aa 0x201c3fd88090ffa 0x203c1b38347086a)))) (q (q (q (w 0xde42c9880b11e2 0x164440689371026 0x73a22ac38106fa 0x296437a88110b86) (w 0x128c25088050d52 0x1fec40487fd093a 0xd9c1a38435100e 0x164c40588f1101e)) (q (w 0x203449b881306f2 0x1c4c1c0837d0b22 0x170c59544a388aa 0x201452c88110b36) (w 0x115439184a316b2 0xd1c21a88090ffa 0x164c40588f1101e 0x203449b881306f2))) (q (q (w 0x11561c0837d0b22 0x180c15288e50e55 0x8a411e85770ff2 0x1d7c4f6859b0b86) (w 0x1ff452c84691022 0x23c440783471012 0x204c1bc85931016 0xdf42c8880d126e)) (q (w 0xf3439c4b2b8702 0x27b451f823f09d6 0x170c5958805086a 0x203c1be89371026) (w 0x202c2c8880d11e2 0x28fe1c083790b26 0x1fdc3c1811f05b9 0x24045e082e105f2))))) (q (q (q (q (w 0x8f410d88030ff2 0x14f440089ed08aa 0x201451f881108b6 0x164c40583791656) (w 0x164440689371026 0x23ea22ac38106fa 0x28fe27880c300d6 0x1ce427083cd0f4a)) (q (w 0x201440089ed047e 0x2e64233845b0ebe 0xd1c21a88090ffa 0x119e22a84a31006) (w 0x12ac25383cd0de5 0x24243af44a38b26 0x1ce4251880508d2 0x8a411e823f0ff2))) (q (q (w 0xd9c21a88070ff6 0x119c40885c308aa 0x203c1be89371026 0x202c2c8880d11e2) (w 0x168c1c083790b26 0x11563ff837d0702 0x2a9a233c23d0441 0x246174469893e)) (q (w 0x179c2828ba88947 0x1c1438986f38b52 0x30c21186c70d8a 0xd5c40584630ebe) (w 0x1ffc3d283e70b26 0x201426d84dd1002 0x1ff440885c317b6 0x10d440387fb1012)))) (q (q (q (w 0x202a1abcc1708aa 0x2edc2c984638a8a 0x1ff42308a590ffe 0x2e7422849099012) (w 0x2d6440588010a8a 0x10d440487fd0b26 0x2424402849d0ffe 0xd5e4078c1706ae)) (q (w 0x3e4209840d0929 0x15f42b28a9f06a6 0x8fc2cd85390e72 0x20243fe8a930a8a) (w 0x201460b8455086a 0x202c27087a509b2 0x2a7a484c7ff0b26 0x159439c849501f2))) (q (q (w 0x168c2cd8539047e 0x13843d284d9100a 0x15963ff85931016 0x16ac3fb856914c9) (w 0x65c08684950b42 0x19ac55480f9047e 0x1f64357814f0e72 0x12ac1e583bd079a)) (q (w 0x1cb437384ed09e2 0x1c74389871b0cc6 0x10342b285410bce 0x11bc2e183fb0826) (w 0x1e942c989091022 0x13843ff88051002 0xd5c40184d909be 0x10d440387c50ff6))))))) (q (q (q (q (q (q (w 0x203c60b855908aa 0x137c4848bdc86af 0x30a21e5cc1709b2 0x1ffc3d28101153e) (w 0x20145ee878309c6 0x10d45c38bd9099a 0x1ff44048beb08aa 0x28b22b2c57b14da)) (q (w 0x15142f8850f16a2 0x16841e588030aca 0x204c49b857b17d6 0x305c40487fd06ae) (w 0x105420685b686af 0x142c1f483530797 0x19ae0ec82208acb 0x15f42d0821b1369))) (q (q (w 0x142c29f83cb06a6 0x20243fe8357184a 0x8921abcc1708aa 0x44454f490980ea) (w 0x14f410d859c94cb 0x200c53287a494db 0x151423784df09c6 0x26ac3fb857114da)) (q (w 0xeac1ea8739100a 0x10d41a683d70766 0x164c405835708aa 0x29b6045822494cb) (w 0x202c2b6859d0a66 0x2dd2595c23f0b26 0x164c4058b2b0b2a 0x1e0c08c84948b2b)))) (q (q (q (w 0x2b1424e84af1006 0x1d440787c70b86 0x88c2bb850b00e6 0xf242ca85710aea) (w 0x165611f85931016 0x6dc0e0857f185d 0x20442a2853d0b3a 0xf7c409823f0b2a)) (q (w 0x10d427c8a2d100a 0x164c405835711aa 0x29941a9840d082a 0x16563fe880908aa) (w 0xf7a562c49d16b1 0x170c5844b2b847e 0x11942b488110b3a 0x29ec030875f0446))) (q (q (w 0x2a5a2b4c435029e 0x1bca0a3c3c5028e 0x1d7c23288110b86 0x5441e380c3083e) (w 0x1cb44758569028e 0x1b8437286630d72 0x8fc1c184f10dd6 0x13843d284df1002)) (q (w 0x28b4409880507be 0x202c2b2880f082a 0x29941a985950b26 0x1ff440488d508aa) (w 0x140c21a83570792 0x140c595414786ae 0xe4c0f980570446 0x11545328595028e))))) (q (q (q (q (w 0x7c416e414786ae 0x51e0a387fe86af 0x237a20fc50b0795 0x88a2b2c3e714ee) (w 0x28cc2ce45698466 0x51e0a38c168b2b 0x89a35cc40d07f1 0x1bce0f98a37038a)) (q (w 0x309a275c49d09d5 0x12742764a3385d2 0x1824507831e94cb 0x24d60618934941f) (w 0x11862308bb714b1 0x2e8c17086191025 0x13c437586a1063e 0x8f44d587f90fee))) (q (q (w 0xf2446a83ab0452 0x10d42be8b0d0b3a 0x202c2a28461100a 0x1ffc2c8880d0b26) (w 0x89253bc7fd1012 0x2dd61ef8b09847e 0x2dd45868567044d 0xd8c5708031006e)) (q (w 0x15142308a7708a2 0x51c22a88090ffa 0x164c4058591101a 0x2a7c3d240378ffe) (w 0x7c416e80f9022a 0xb8417c87f70f06 0x1bac350831f1746 0x1fe439c83cd09e2)))) (q (q (q (w 0x29de114823d047e 0x10d449b88130b46 0x2dd63ff8591101a 0x114c1b18031144d) (w 0x170c2f582a50ebe 0x51c21a841f101e 0x164c4058591101a 0x11541a980371022)) (q (w 0x1ffc11f87fd1012 0x204c21a84f10e2e 0xd4c2098415145a 0x164440687fd1012) (w 0x11541ef83c90ffe 0x2514302445389ce 0xa4419482e109e2 0x16742bb88f50bd6))) (q (q (w 0x203c2e184530ff2 0x164c4058435083e 0x28b440980371022 0x20241a98413082a) (w 0xf242c8880d0ffa 0x11545ba83df047e 0x14ea229c7ff09ce 0x10b45384717836e)) (q (w 0x29dc29a82250062 0x1054516881308a6 0x20243fe83530826 0x20340a38455086a) (w 0x1ffc2c9880b0b22 0x114c2168bee88a7 0xde01b814709ce 0xde01b84fb1009)))))) (q (q (q (q (q (w 0xe4a0a3c40d1629 0x10362ba856f075e 0x114e239834908e9 0x128a22ac67b16d9) (w 0x98c16d44739012 0x128e183847288eb 0xd4a29ac1d90389 0x142c20f8b970702)) (q (w 0x1f1c4918bbc8cf7 0x6dc11048f58ffa 0x289e17d8472928b 0x29c616e80ab05b1) (w 0x53a53bc20f0b41 0x9442d54b158202 0x15040d788fc96db 0x27825bac5390a7e))) (q (q (w 0xf7a5cec1a70466 0x83c1894ba98756 0x2f66053819c976f 0x17a25edc2650b7d) (w 0xfcc2df4bdd91d6 0x309e0f78b6a97df 0x89a614c1bf0519 0x63a617c19b0332)) (q (w 0xe0429e4c33847a 0x30de25f878e986b 0x185c30a83b509a1 0x30ee12885ac9873) (w 0x22f261ec5770ae1 0x94413d4c3f93ce 0x2f461208bd09883 0x14fa621c1630f19)))) (q (q (q (w 0x2532622c02f0062 0x30f2623c0e301be 0x110c47f4c3d83c2 0xa240718bd891ff) (w 0x1c543024c49851a 0x312e2a2853a8e2b 0x4d25e9c9ed17a5 0x2aaa059c1050166)) (q (w 0x153c2cd41058ba2 0x15cc16882649557 0x16043098615075a 0x122c1688572989b) (w 0x185a245c6130c2a 0x123c2ba82d1090a 0xce4228873704ca 0x16e42db80af189a))) (q (q (w 0xaf22b9c3cb0ba2 0xbfc39b8bcd08b2 0x30fc13286150916 0xf2c2b981a90a3e) (w 0x16dc0578c4d0bc6 0x185222cc5d10b72 0x147439085830606 0x116453a85f704ca)) (q (w 0x16e42db8339015e 0xebc2ba44598ba2 0x34c21143af8ade 0x1ebc07f878c8917) (w 0x76c2fc45739036 0x1c841a9855513da 0x15b42ba81ed0a3e 0x1cdc1f4848f04ca))))) (q (q (q (q (w 0x2bc19c83cb0852 0x15ba5e6c5b90b6e 0x16c1c94c4d8afe 0x8542ba8c4f85ba) (w 0xebc1a983f10ade 0x99453a872103da 0x147419c85b9015e 0x31462db8bcd0bee)) (q (w 0x1cda629c0d30d09 0x313a62ac5b7091e 0x31441a48c5507e6 0xebc2ba856f042a) (w 0x29d4390826503da 0x2bc5e685f70a3a 0xfce2dc85b70672 0x22e400780090d9d))) (q (q (w 0x8d411780088d9f 0x3c00487ca979b 0x6641104c4f904a 0x6b400780090336) (w 0x8840298b3498a3 0x4c6274b358446 0x31565388b34989f 0xb72628c01318a1)) (q (w 0x315e0f28c5598aa 0x1ee4004800f0d55 0x177262cc7b90026 0x316e30c8615082e) (w 0x1f3238ac7150bd1 0x20f4004800f0026 0x317e1198b3498bb 0x31860de80db051d)))) (q (q (q (w 0x318e2dc87f10bc1 0x168c632c3b30e05 0x1ec0cd4c678b3a 0x8cc110822503ce) (w 0x2f865f085ea98d3 0x31ae16f820b05b5 0x14fa636c37b06c5 0x142c29d4c6f8a16)) (q (w 0x76c0ea822098e3 0x31d61aa853e98e7 0x177263bc3031749 0x2f0c3094a419482) (w 0x89c0f48a129787 0x31ee2c38b9c98f3 0x31f60f485830add 0x31fe0f28a3505b9))) (q (q (w 0x1e7a2edca410bb5 0x1db2520c49d093e 0x168a640c89f089a 0x127c3c24c8387b2) (w 0x15ec2ce4c859042 0x1ec0ea81c4990f 0x5a644c2230442 0x322e03d807700f2)) (q (w 0x12bc1e685c309e5 0x323e0de828e991b 0xb72648c26905b5 0x12bc4504c9383d6) (w 0x1d4a64aca410f22 0x21ea64bc87d079a 0x174430a4c99948a 0x1b263648bfe9937))))))))) (q (q (q (q (q (q (q (q (w 0x1032349c9970d25 0x7c42ba4c9d83e2 0x32862e08b1a993f 0x328e1a5851d15c1) (w 0x31ca4f7cc9513dd 0x2b42dd4ca583e2 0x704112447588ea 0x6d44844ca7988a)) (q (w 0xb401982249953 0xa24656cbd91957 0x8cc62c4caf851a 0x263c2684cb18472) (w 0x105c5ad83b112d2 0x32d62bf85709967 0x143c65bc1e91899 0xf7a65cc2610026))) (q (q (w 0x8441104cbb869a 0x1540fb4cbd841a 0x69c6398cbf844a 0x218a660c1db03aa) (w 0x330e1a4834107b2 0x32ce30a8cb30c31 0x2d9a662c5450b39 0x33262c38cc78466)) (q (w 0x3134665c5330441 0x83c666c59d0416 0xf642eb8b9d1966 0x33243d689690c26) (w 0x62c4e787b90b0e 0x33246598309061a 0x333e3d687b90b0e 0x27c2668c43d15dd)))) (q (q (q (w 0x25644e784810706 0x127c08484ef0dc2 0x10f426f87b099a7 0x1f042ce854115de) (w 0x2d1425b86130b82 0x1ed41a98cd30f66 0x1df466783dd07ae 0xc0c186820f0f4e)) (q (w 0x1eb41e48cc91966 0x18523dcc5870f72 0x2fb42fc4ccf8af6 0x33561ed835299a7) (w 0x23c2472c22911c9 0x14ea66bc38106f2 0x152438b4cd98a9a 0x7a42858c5919b7))) (q (q (w 0x142c6268c5899bb 0x33762858cdd19b6 0x1f4266fc1f30ae9 0x151c1a947d18886) (w 0x1ee42d04ce18afa 0x2d6c186861a8f73 0x338e17d82dc8c37 0x339641684430ec1)) (q (w 0x339e40884430ebd 0x33a63ae84430dd1 0x1dba675c2ad0bf9 0x22b2676c43d0886) (w 0x33b66768779087e 0x223c441844d0ed5 0xe244674cef99da 0x1da421f886c99e3))))) (q (q (q (q (w 0x18d631a860499e7 0x33d6454843f0ee9 0x33de11783090651 0x9aa02ac0550441) (w 0x33e61468289014e 0x892494c1f31251 0x33743df405580aa 0x17e420a8bd299f7)) (q (w 0x8925e9c5fd18ce 0x319a67ec1dd03b2 0x37c4f44cff8aa2 0x277e03c89de93d3) (w 0x328e0db8ca318a1 0x146c28681b718a1 0x147423885f69a03 0x340e1a5852106a2))) (q (q (w 0x258a35bc6770d6d 0xd34238496385ce 0x1442683c3471a0b 0xce460a45118676) (w 0x51e2158146982b 0x294a072c0e5188d 0xce452e442b866e 0x29762ea8af694a7)) (q (w 0x31ea390c0130e41 0x7a465a4af78356 0x31ee0738c8e988f 0x33825cdc34b1735) (w 0x27745754c8f8a3e 0x2d561988b5495d7 0x2e9a5c9c0071725 0xcbc3594ba7887e)))) (q (q (q (w 0x186e0d5861a8d67 0x2a7265ac1a719fd 0x1741c94a9d8356 0x1c8202ec56d0ade) (w 0x98c23a4721835a 0x2e760d58b9c88eb 0x3c2613c00d184d 0x18ec03840f18212)) (q (w 0x20946274ce18c46 0x33fe0de8b90989f 0x2442684c2f913f5 0xd8a488cc010b86) (w 0x2af6478850b157a 0x1d52685c9f30651 0x1e32686c87f079a 0x7da687c731079a))) (q (q (w 0x34461108055041a 0x1c0a689c2a918a1 0xeac1c94d15868e 0x341668283de9a2f) (w 0xd3c68cc51f00b9 0x167268ec51b1a37 0x232268fc51d0a3e 0x2782690c87f06b6)) (q (w 0xa32691c1bf0366 0x34542ab4d25805a 0x34560ac828c8aaf 0x349e06f8261051d) (w 0x1c92694c0591669 0x17e2695c2ef0b86 0x6f40cc4d2d8a8a 0x34be0098c499892)))))) (q (q (q (q (q (w 0x3c698c013185d 0x8bc11a81ad179a 0x3c00986e8979b 0x14fa699c8bd0012) (w 0x138c4a64c6d98da 0x2ffc4414d358016 0x120a455c8ab1126 0x170c4484d378712)) (q (w 0x161c3dc4d39911a 0x34ee0f482208f73 0x28ea69ec2fb18a1 0x159c2ce4a3b848a) (w 0x350612f8c629a7f 0x16a26a1c5870c31 0x176c5e745a987ce 0x12944dc4d458b0e))) (q (q (w 0x146c68949b98202 0x22e42e188c09a27 0x170c36748c1917a 0x3c00986e912ca) (w 0x67a460c8c10012 0x146c004800f0026 0x352600981989a8f 0x20426a5c1ad001e)) (q (w 0x16c0944d4d8b86 0x2ffa02dca7105ba 0x339c4004a718186 0x35460f88c549a9f) (w 0x3ee07e80fb0c55 0x89a07ec23f0445 0x29416f4d5380ea 0xa2a6abc28b1aab)))) (q (q (q (w 0x356612f8b890066 0x356e12582e105b1 0x14f26aec44317fd 0x34926afc50d06c2) (w 0xdf42fe4d25805e 0x6f4113437f86fe 0x358e65882209ac3 0x244a6abc25d1aad)) (q (w 0x155c6334d659446 0x359e0df82888aaf 0x328623f8ca10c0d 0x358a6b4c2351289) (w 0x1eec2c787bd03e2 0x251a6b1c1d90a92 0x16742d185770792 0x316417082451ac6))) (q (q (w 0x1f0c3da84af05f6 0x358e17e877d05fe 0x1eba6b5c1251669 0x33743de4d6d86b6) (w 0x35c62ef85fc9adf 0xadc2a68d738bf2 0x35a60f88d689aeb 0xa6c22180c711f9)) (q (w 0x35de128827c91fb 0x351a31ac6350b55 0xac46a34d7998e6 0x3c009875c9af7) (w 0x1d763b880090ee2 0x4c00780090dd9 0x6cc1464771916a 0x240cd4d7d855e))))) (q (q (q (q (w 0x351c6314d7f8026 0x360e26f886e9b03 0x4c00780090fa9 0x32cc2d04d8590ea) (w 0x362607f87909b0f 0x119a6c5c14f1242 0x24233c1990336 0x178c61f8013001e)) (q (w 0x36364d68309035a 0x15442fc860d1521 0x17e2548cd8d135a 0x164443b4d8d8ba2) (w 0x36226c8c58f1b1f 0x6b42334d898222 0x119e00780130012 0x2a4415b851f0b0e))) (q (q (w 0x36561c48a7e9b27 0x18526cbc2ff05b1 0x347c6284d9985fe 0xadc6cec23d1b37) (w 0x7841104d9f9522 0x17cc5e74da1835e 0xc241208a910b3a 0x2002548cd931b3e)) (q (w 0x1daa6c9c76b1816 0x1f726cfc0d30182 0x368e36f87e1093e 0x3c00980090fc1) (w 0x424088877c9b4b 0x36a608087849b4f 0x1d843d380c31039 0x1d7c06188009b57)))) (q (q (q (w 0x3c00b4d9f9b3e 0x36964528da4802f 0x3c00980090d59 0x4c3674dad9162) (w 0x36be069827e8d9f 0x26226d8c0ff1789 0xa5c18e498981a6 0xb2c02681e29b67)) (q (w 0xab41444db58592 0x36e62a68c0e9b6f 0x30ea6ddc5771369 0x11ec3034c3b87ce) (w 0x1c144cb82cb0b5a 0x19fc387447b8d1a 0x96613682590b96 0x19fe290851d0bed))) (q (q (w 0x36f616c82830441 0xcec19c834515d5 0x370615d8d849b7f 0x31226e1c25f0b75) (w 0x3f24f4c9df13d2 0x301c2404c4980ee 0x371e0df8cbc9b8b 0x222c6e4c59110d9)) (q (w 0x373629189da9b97 0x1b9c35483cf09dd 0x181c14f87290346 0xa7e224844513f6) (w 0x3152394c4a70d51 0x8dc3344dcf842a 0x129c3574dd18462 0xe442ba4dd38956))))))) (q (q (q (q (q (q (w 0x2ae62248ab89bab 0xa32394c4ab0e51 0x33e26ebc1c301b6 0x262c18e4dd98b4a) (w 0x37760ba87449bb7 0x9c6da81a10361 0x25bc6bb82511882 0x34e45b641a18d16)) (q (w 0x19bc0d84b6d911a 0x19be0f982228363 0x31146364db59446 0x3786257878e9bbf) (w 0x378e44081110f61 0x22226f2c50b13b5 0x37a64458de78b1e 0x8926f5c58f1115))) (q (q (w 0x2826f6cd25037a 0x112424e84ab0e5a 0x300c4fd8697088a 0x37942dc40a1863a) (w 0x15f42d04de59116 0x10d45cc84f10792 0xc7c4c582290bf6 0x1b9c42788871266)) (q (w 0x1a5c6d9876b0d22 0x20dc17482c90d16 0x8c0a84def9002 0xb3461580cf04fe) (w 0x374c32c896f0d16 0xc744fd84490d2e 0x2134447898b12e6 0xba440087d7110a)))) (q (q (q (w 0x6dc66c4df1906e 0x19a44ed8cd98a16 0x7846f285c11be2 0x1be26f2c88b03d2) (w 0x81425586658cca 0xc7c2e086050c0e 0xa4c34b87231bde 0x24cc3458291052a)) (q (w 0x379444682510592 0xba440087d7110a 0x1be644581e1106e 0x37961ec8c8f0b41) (w 0x276c2858cd918c5 0x222c0f485ff0cd2 0x376e6ed88369bdf 0x1dac6ed846b14e9))) (q (q (w 0xb2434586971b66 0x20dc174888d04a2 0x17626edc6691002 0x2b8402e834d0d76) (w 0xd9c291884f09b2 0x15dc1d286ef0d52 0x181c282819707fe 0x17042d585ad0c0a)) (q (w 0x1c8c4ed85231bb6 0xb24347868b0e0e 0x220c6f7888d04a2 0x2004442884d0df2) (w 0x1ec441b82e90bfe 0x176644581e903c2 0x1be6662820d18cd 0x176640e8dc90bb1))))) (q (q (q (q (w 0x376e11c82330cd1 0x1a842d182290635 0x1814478872b06ee 0x1fc42e08353191e) (w 0x142c2bb857d0b72 0x221c4ed82e9136a 0x37be41b898b109e 0x26d466c857f0cd1)) (q (w 0x37be4458def13b6 0x9c0cb8c2b0de1 0x249c6bb82cb16da 0x21344b7868b0e5a) (w 0x94417485ff0fae 0xe9437d46f1911a 0x1814102840306e2 0xc6c2f585e917be))) (q (q (w 0x1bc434b87130e46 0x2134447898b1a72 0x20dc17485ff110a 0x68218dc801111a) (w 0x13431486710cea 0xb2c01380c90343 0x1a2c13d8d770592 0x21344ff825112de)) (q (w 0x148c44682e90fae 0xe3c2b8437193b6 0x2e6444083a58afa 0x151448085fd093a) (w 0x18a6174884f110e 0x220c23586bb0bf9 0xa4414b876b0c52 0x276c291831b06e2)))) (q (q (q (w 0x1ec4400888b106e 0x20742ec8dc91bde 0x1b0c25083ea8637 0x158c31584810906) (w 0xb3406480cf0092 0x1a2c4ac88df1242 0x29ba1b8c1110cb2 0x12744fd416982d2)) (q (w 0x137444085c11106 0x276c28584e10b72 0x2e5c2fe43eb85d2 0x276c2c9850b0d76) (w 0xfac148898b10da 0x6821f5c837109e 0xb2c1648097004e 0x25bc3458d771882))) (q (q (w 0x9e128831d0d2e 0x2204441849d1201 0x9c4c584e109ba 0xba440087d7109a) (w 0x22344ed8523106e 0x9e6e4888b07d6 0x6862df87f107f1 0x20721f5c1af0501)) (q (w 0x276a013c31b004e 0xba4440849d1202 0x12861b58b548637 0x8f43f88c8f1905) (w 0x1644445850b136a 0xb340f0886d09ca 0x184490865b0d1a 0x276c088884f110e)))))) (q (q (q (q (q (w 0x25822ecc7b11102 0x16fc2dc83e10b82 0xf2429985a28c53 0x1b8411e84ef044a) (w 0x18a4285888b06e2 0x16943eb884d093a 0x379464143718222 0x222c285823d0fe2)) (q (w 0xdc4441886d0b22 0x221c44089db0bb2 0x25321b8c7b1109e 0x329c1fb848f19be) (w 0x222c285823d0b7e 0xdc443689db0b22 0xdc60138801103a 0x15d22ecc17f09c9))) (q (q (w 0xfdc2478c6d133e 0x142c11e85bf194e 0x21b44ed85911116 0xdc4177878f0bb2) (w 0x9c40e884f110e 0x176659483d886e3 0x19c64cb89b71941 0x1e3a378c3070cd1)) (q (w 0x60c6cf46fb82fe 0x25860308c209203 0x8924ffc14f059a 0x3fc37d4b6d80c2) (w 0x1ac0bd87448df7 0x328665f89449843 0x337e331863313fd 0x17241d0808f1285)))) (q (q (q (w 0x4d40a6836b0b8e 0x13bc27686070c12 0x1bac39586550c62 0x12bc1658cdf0d22) (w 0x3b40bb878f01fe 0x1e3a1d0c885109a 0x171e550892d1842 0x18bc1648da10501)) (q (w 0x171c32d865d0d1a 0xe843b58d9f10da 0x5321d0c80104a2 0xb2c34886311202) (w 0xe8444185c78df6 0x20744008251047a 0x1ac43643a1911a 0xa443a28d930b93))) (q (q (w 0x944194817702f6 0x8f440e8801111a 0xe8417082ef0f1e 0x28421d0c7b1103a) (w 0x88c11281e1035e 0x9c1b883a08df7 0x24062c8888a86e3 0x250e166895f02a5)) (q (w 0x18a2508c23d004d 0x1384285888114de 0x21b44ed85911116 0x220c3c784af05de) (w 0xdc440e817302ce 0x163c35d4629804e 0x26b4445859d0582 0x19a410581e9041a))))) (q (q (q (q (w 0x75418889ac9b27 0x88c1128d93034e 0x364e0b6816702b6 0x18bc27680ef1881) (w 0xb24348868f0dce 0x89437d81e1035e 0x12bc177815b0446 0x5b4441878f0ed6)) (q (w 0x3be128817302ce 0x22326f2c37706c5 0x200440e862901de 0x9e5088371004e) (w 0x129c1b98c2b0d5d 0x13c404380cf0956 0x1ac1e6894109de 0x5d4441874510da))) (q (q (w 0x1f5c442884d02f2 0x1b9c34e863d1002 0x20dc174831f0d3e 0x1a2c16580ff0f1e) (w 0xba4114831f0d2e 0x9f2043c24b106e 0x21c3b58d9f052e 0x200418f869712de)) (q (w 0x8a441b82e90496 0x21e3d8881d004e 0x32dc6538ca318d9 0x276c2c8888b0a16) (w 0x99c043884f10da 0x33c30e4087804e 0x7846dd888a81df 0x265c1648bf10c12)))) (q (q (q (w 0xc7434b86990d16 0xba418d89db1316 0x1384440849d106e 0x1a2c0b482ca8637) (w 0x1dac14b831d0d2e 0x200418d888302de 0x138441b82e90496 0x99c0438027103a)) (q (w 0xdac3524087804e 0x104205808f0042 0x13b427786070746 0x4dc09a814f029a) (w 0x195431886e70e46 0x12bc16586910d16 0x1bc2010c2ef01fe 0xca4447888b19b2))) (q (q (w 0x276c148829b0b22 0x1bec030868510da 0x367c3b58801047a 0x1f5c010878f02ee) (w 0x1a120b4c84d110a 0xca443682911842 0x20040b482e1047a 0x843c781771b3e)) (q (w 0x1ec442688850fae 0x21c40e80270496 0x21a0b4c0870742 0xc6e0b4888302fe) (w 0x5a444185c7010d 0xc6c3c782ef0f62 0x9e013824b103a 0x21c2ff823d1b25)))))))) (q (q (q (q (q (q (q (w 0xc343344027804e 0x196434589fe810f 0xc6e2a48c8682d3 0x21b44ed85911116) (w 0x2f5464d4371810e 0xa444c585d10bf6 0x20dc4278887063a 0x14ec2b3888a86e7)) (q (w 0x276c2c88945036e 0x15042c3866910da 0x1744447898b0bd2 0x12fc30b86190b82) (w 0x5a447581111102 0xdc41b986970d36 0x15ec6e543719bb6 0xe864a8832086e7))) (q (q (w 0x171e01383731121 0x18a630c8b6716b5 0x213c443863d8b0e 0x163c0db88888d3b) (w 0x1bc62bd888b1a22 0x19a442788870c52 0x376c34ec69d0c53 0x224440e837105c2)) (q (w 0x17045044371804e 0xdc61b887b08df7 0x1bc42ce854913b5 0x8fc2e4874493ff) (w 0x1a5c32c814f0f62 0x3fc41b82e7063e 0xdc411487b10f1e 0x125c60645c9903a)))) (q (q (q (w 0x220c27884ed0792 0x17ec27d84351732 0xc74148898b0ba2 0x221c0b486970dc2) (w 0x263a0b4c837109e 0xbc29a44fb96ce 0x9c0b488909423 0x1e3c07f883705ce)) (q (w 0x172440e87b106e2 0xdc62e88b1a82d3 0x22442e4c239010d 0x1744505888e97ab) (w 0x12fc5ea86170b82 0x196447588df1102 0x220c19086970d36 0x2f5611482971122))) (q (q (w 0x186410882390cd1 0x2f5426485c98b92 0x2f125eac8011122 0x3fc18c86970cb2) (w 0x8a45ea878f05ce 0x2f5640082970f62 0x9c44889ff010d 0x1a7601388910d3a)) (q (w 0x1dac3d88d9f17aa 0x2074013883702d2 0xa5c5978db093ff 0x1a5c6d94b2f85ce) (w 0x1e3a5eacbc50cb2 0x5a43b589ff165e 0x1ec441b8801103a 0x22246438dea82d3))))) (q (q (q (q (w 0x304a4ffc1b703b2 0x10042e74b2f893e 0x21c31e86688b9f 0xb240f0822113fe) (w 0x224442788870d16 0x2fc6400888d04a2 0x185c30986f1010d 0x18342a8859c9843)) (q (w 0x18f43144ca3810e 0x308442788871946 0x2fc434b831d1316 0x20dc0138891103a) (w 0x222c2bd8cc48c53 0x22442e3861897e3 0x376c31482e1004e 0x2c6441b45c782d2))) (q (q (w 0x82c10686188c53 0x8944ff82230cd2 0x19a24ffc0271122 0x1844ff4c218b0e) (w 0x1a2c34b8629029e 0x94416586910c62 0xb9c07f8801111a 0x171c40e88370f1e)) (q (w 0xb222e3c1690f62 0x5a444646299b42 0x5a6400881d04a2 0x1c4607f87111b61) (w 0x27fe1fe83990d49 0x13bc06480cf0096 0x2484574847f09da 0x18c436b86e711be)))) (q (q (q (w 0x220c08882cb0d22 0x2d6c264888106ce 0x221c442884d097e 0x125c3d8884f0fae) (w 0x280607f8a009947 0x32406780410c39 0x189407f8aa1029e 0x195431881370406)) (q (w 0xa5414982cb0d22 0x2214426831f063a 0x125c41b88010fae 0x153c641404181fe) (w 0x1e3c50080409b27 0x1063d888011946 0x324067804913fd 0x2ba423f84ed09de))) (q (q (w 0x1b9c0a6814f059e 0x1a7c32c868b12b2 0x2ba24ffc1110d2e 0x12402582cf12ba) (w 0x53c06480cf0c3a 0x113a500c111029a 0x1b8423f84ed07ca 0x280432d8659136e)) (q (w 0x68c353866d111a 0xa6414a846d0c4a 0x221442682911316 0xd9c07688010fae) (w 0x3772227c8370222 0x21345008625045a 0xf4a353c7d7110a 0x1af40f1822d0712)))))) (q (q (q (q (q (w 0x1aa433386750346 0x13bc02883fd0732 0xb3c574847f09da 0x196434689b70dc2) (w 0x113c19086a70cb6 0xd9c441811113fe 0x12fc5ad84c91102 0xb9417382e30f1e)) (q (w 0x221c442884d0082 0x20dc400884f0fae 0x722020c4970f62 0x9e427682e507fa) (w 0x30b4190839908fe 0x26dc31786e11b66 0x197432c89ff16fa 0x44446f8a7f0cb6))) (q (q (w 0x132444083671106 0x221442684bf16b6 0x125c42787d7110e 0xb9c38841a3852e) (w 0x1dac6cf81a30f1e 0x20740b485c70082 0x20dc01388911002 0xdcc30c40418f62)) (q (w 0x9c2e4889082d3 0x170451641a38d3a 0xf3424f89628393 0x1d14270886d1102) (w 0x20740b7816b1106 0x68c3c78041106e 0xe145aa416f8452 0x1204223844b04f3)))) (q (q (q (w 0x2de45978a390166 0x22045378883093e 0x194c27084dd10da 0x1a5c34c868b12b2) (w 0x5bc3b582970632 0x10440088850452 0x20740d1878f05ce 0x18a462040b3906e)) (q (w 0x5be128896f0d16 0x9e2171c5d10c2d 0x13b455c824f07fa 0x1b9c1658b2f0902) (w 0x1a7c345895902de 0x223c4c5831d0d2e 0x127c1738801110a 0x16445f8416f906e))) (q (q (w 0x9c448816f13b6 0x29bc43680b30f1e 0x207427088810346 0x2ce02084dd1106) (w 0x68e34b868b1471 0x2854127c3cd0741 0x240213cc8830452 0x2d6c13c8b670af6)) (q (w 0x9e624b884f110e 0x8a411f824f0e89 0x9e43c78a6f02de 0x20dc01388911316) (w 0x220c43680b3092e 0x104270888109ba 0x182c2fb416f903a 0x2d6c2a789ed16ce))))) (q (q (q (q (w 0xdc2127c84f110e 0xb2c597888d0496 0x9e634589591472 0x101c1d182030f45) (w 0x13bc27682950526 0xc7418f8135026e 0x9e434b86510dc2 0x93c3c78a6f05ce)) (q (w 0x2204441816f1bb6 0x2cc24b84e109ba 0x221442688370082 0x2244400881d0fae) (w 0x321c6604041804e 0x2afc2d040b383be 0x337c37886eb02df 0x93e40e80ff093e))) (q (q (w 0x308213cc6f10c25 0x224430c82e58166 0xc660208329004e 0xd9e37586331471) (w 0x2d9c127898f1101 0x2202127c84f110e 0x198c46f8db1186e 0x367c67784ed0dd6)) (q (w 0x220c24b88010ed6 0x161c5b38d8686e3 0x276a1b9c84f110e 0x9e430683a197e6) (w 0xc6444883090cd2 0x9e60138041047a 0xc24308824f0cd1 0x93e0bb878f05c2)))) (q (q (q (w 0xca415a83730cd1 0x9e411e8371049e 0x207401388910082 0xe84334424f9106) (w 0x333a18cc3090c22 0x1644279888b0b82 0x5b43a2876b079a 0x1ec4436831902e2)) (q (w 0x223c4008883049e 0x22440208279092e 0x2a4413c84f7004e 0x9e02080271122) (w 0x13c42bb83c91619 0x17f42e084350c0a 0x10644486bb1a5a 0x13c42e0843515c5))) (q (q (w 0x168c2bb83c90c0a 0x93e44486bb198a 0x2f4c2fe84151539 0x221c35d8cc51a5a) (w 0xd4a13cc889109e 0xc662d089ed076a 0x3ba1b8c8eb1411 0x173c2d740ef8192)) (q (w 0x142c22c43738b56 0x16e437d853a8743 0x2a1451e43d38a16 0x112e0578264888f) (w 0x1682227c5d50c2d 0x367c3d844598af6 0xc66209831889e7 0x19c22e3c2450b45))))))) (q (q (q (q (q (q (w 0xf4a2e4c49d0222 0xf4e01389db037e 0x6fc2858ddf1391 0x92c49981e113b6) (w 0xc7434d88eb07a6 0x372c013881d05d2 0x8a40f08a1887a7 0x22441e9888e8b9f)) (q (w 0x156c292819687a7 0x1ca430285e90dde 0x1a6c224899711d6 0x27ec60180a10d32) (w 0x58c6f040a1863a 0xba4050888c832f 0x2134442881d1106 0x223c44883d31a72))) (q (q (w 0xf4e2e782248143 0x36c292c50b18d9 0x16440df8c291116 0xa44013886d13b6) (w 0x28444782a50ed6 0x1cac1148cde8ab7 0x12740888bdf12ae 0x15dc31a45cf85d2)) (q (w 0x31b40f985050ae2 0x36c1258bd90722 0x6fc6148d671116 0x220443689db0b22) (w 0x220c013884f0b9e 0x223c446881d05d2 0x1c94115829e8b9f 0x65c0b589570e8a)))) (q (q (q (w 0x221442681630f1e 0x207417488830fae 0x223469c85cf0f62 0xa94151876b0ab6) (w 0x224444780a10522 0x4444bb85c88143 0x222c2858938832f 0x276c2c985910d76)) (q (w 0xac4334429f90da 0x82410885708547 0x168c2c48b948ab7 0xf5c66a45898b42) (w 0x1022c4c58907af 0x1a7c4cb86e71b9a 0x8cc18f82a30d32 0x224417488830452))) (q (q (w 0x10601380a1103a 0x265c3738dcd049d 0xba444186990d3e 0xa446e68278849f) (w 0xba4020824f063a 0x106050881d1122 0x16845b38ba90ae1 0x2860f4857f1892)) (q (w 0x93e03081e11391 0x30a414480551959 0x10441b4279837e 0x248412782cc8083) (w 0x24a4657424f8222 0x221c2bd8ddb1a46 0x8e405945c9909e 0x7a469182208167))))) (q (q (q (q (w 0x221c2bd86690466 0x18a602a8cae8b9f 0x9c05985cf1b95 0x9c2e48dca8b9f) (w 0x2f0a2e4c0410b9e 0x1a7c37384ef092e 0x186c3c782e7063a 0x16845b385f30792)) (q (w 0xa8c6ed82e50b3a 0x9c40e884f0522 0x143c1f48b4485cb 0x10d424f866d1102) (w 0xa2c05d890b16fa 0x25343c78cb901fe 0x32bc65981bd010e 0x24a45b383c90aa2))) (q (q (w 0x376c13c8459190e 0x207442788870af6 0x379a043c2e5004e 0x222c427802704f2) (w 0xb9404385cf9bb6 0x2842a88d2e810f 0x15ec6ed859d1252 0x173c013884f110e)) (q (w 0x172417280870f62 0x10602088371106 0x28b2043c0d71299 0x77c56e40a1892e) (w 0x17bc20285cc85cb 0xf6c2d144058bd2 0x11b42fe43db8a8e 0x19a22e4c2b30a96)))) (q (q (q (w 0x173e2858ab7196e 0x1ec4147850901c9 0x207423d824f0496 0x196434c8027037e) (w 0x9e2072c6970d16 0x2e8c18e82290522 0x394440447b85d2 0x173c26c888d1a72)) (q (w 0x372c013888f1122 0x10442789db08f6 0x20dc40e889105d2 0x77c2ce40e5804e) (w 0x137426c8de28a13 0x9c14f80e48b9f 0x1ec40038c68853f 0x17f412782a306c6))) (q (q (w 0x271c32c868b1736 0x151434b888108c2 0x276c0df847b09b2 0xba4020884f110e) (w 0x39441b881d1122 0x3966e5829f004e 0x2ef2127c55306a5 0x3744112429f84c2)) (q (w 0x1d144ed81bf0547 0x19644908b0f00c2 0x2074440886d004e 0x213c13c89da88c3) (w 0xc741148291004e 0x20dc2308697063e 0x20742e784dd0f62 0x5a2230c04109b2)))))) (q (q (q (q (q (w 0x2074173878f0992 0xb840728041106e 0x6cc67c404188c2 0x5a64af892081cb) (w 0x21f2230cbd30b39 0xc7223dc8cd0b22 0x164443d45cf8532 0x164442045f39196)) (q (w 0xa643c14635906a 0x19f633e825a8ceb 0x1a76469849d113d 0x1c4c18e86010bd5) (w 0x1a9e0f28c668c03 0x21f235dc5410fcd 0xf9c2d646bd879a 0x1bbe035887c8b5b))) (q (q (w 0x1bc6356858f0dd9 0x2e0237dcd0d09e1 0x664147471183de 0x6b40098009001e) (w 0x10f435e47298e42 0x233235ec4ed09de 0x193c08947a38b22 0xf846e141138c46)) (q (w 0x85410682dc8c9f 0x21060df8c6c8fcf 0x109a446c8d7029d 0x19f249cc32d0662) (w 0x168a0cac195013a 0x261c568467d8aa2 0xbe43c6495781a6 0x27fe2a8846092c7)))) (q (q (q (w 0x1644464850b119d 0x33744e54a018b26 0xc4c16e4a09939e 0xef42784a1583e2) (w 0x29be0f88d52947b 0x29fe3be84e10f21 0x3312520ca41095e 0xfaa54ec215041e)) (q (w 0x22c07e43eb8c5e 0x197255fc1f10b46 0x1845f343eb87d6 0x2d5621e84ec95bb) (w 0x1af4276843d0ea5 0x1e746878bf88d7b 0x234c6868bf896fb 0x1af635e8b7d095e))) (q (q (w 0x27fa5becd0d09dd 0x164c45849ff848a 0x147442c887515c2 0x21c25c0c51b0696) (w 0x153429e4b958b26 0x4fc09d82da977b 0x104c1c0847097a7 0x88a5efc5fb0bf2)) (q (w 0x1d625f8c1e50462 0x1d7a610c75f18a6 0x1d8a4b3ca1712ce 0x1dd250bca17149e) (w 0x12745fb4a4f8b22 0x367c063875897ef 0x7b46264c37883a 0x328e2a285fc989b))))) (q (q (q (q (w 0x32b611b81b30449 0x32be0d98ad50449 0x32e60d6800f1afd 0x29e266ac5d10e6d) (w 0x4a253cc7eb093e 0x233266ec013001e 0xabc3944cdf8af6 0x26045f34d2f8516)) (q (w 0x22e645c86ce9aa7 0x35fe6a38cb90add 0x350a6c3c3c908b1 0xe442b84d438606) (w 0x37360cc82889b77 0x25f26e8c009001e 0x37761a7835109a2 0xb7a094c0530251))) (q (q (w 0x10ca6f0c7211972 0x337416f4de386ca 0x13ec30c4cdd9972 0x12b425486ae9bcf) (w 0x37be3908d2e9bd7 0x2dce21e829916e5 0x1e326f8c5451131 0x33e26f9c86f0212)) (q (w 0x14542f34df58376 0x74c2ce45158a32 0xcec19a85389bef 0x11641218d7e9bf3) (w 0x67c0d04dfb8af6 0x15ba6fec25f1ab2 0x33726ffc7e703da 0xc046494cdd8e42)))) (q (q (q (w 0x2400980169927 0x37861818de0802f 0x17f2700c2e10431 0x162c30c4e038aa2) (w 0x33e22c5c30d099a 0x33e62fe866d03b2 0x37326e8c7211ba1 0x47408c8dcd833a)) (q (w 0x10cc00283648233 0x15242d1411d8726 0x34be12f8d2e86cb 0x38162c1830d1935) (w 0x15c25b8c2af16e1 0x162c0f685830726 0x75429d4e0789be 0x13844374e0983be))) (q (q (w 0x13844014e0b8f5e 0x35c3554e0d8f4a 0x14340e1819e9c1f 0x380e15d8e029c23) (w 0x17ba578c57d15e1 0x1ab2709c299087a 0x103270ac011002a 0x138465c800f1a8e)) (q (w 0x19d633a879c9c2f 0x38663ff829910f9 0x16ba70dc30d189d 0x319a70ec25107ce) (w 0x226a70fc59d042a 0x16e2710c8cf093a 0x15ba225c5b70896 0x6bc63a4e23842a)))))))))) (q (q (q (q (w 0x3896243861898eb 0x1392713c5851619 0x82465c4e2982da 0x3512716c1dd1c57) (w 0x3fc0a74e2f8612 0x1c8400981a09c63 0x38d61848d469c67 0x38de24f89531629)) (q (w 0x68271cc3091a65 0x138c7194e3b8e42 0x24843e14e3d89c2 0x351c71e4e3f905e) (w 0x36063908d809c7b 0x390666e84df0cd1 0xa32721c4350865 0x4c6e84e4581b2))) (q (q (w 0x1a4c2d04dd1835a 0x103468d8cb88d27 0xf2471b4d1b9a8e 0x391e12083289c6f) (w 0x38ee0098d471c75 0x4c00780090fb9 0x392e2bd8bf29c93 0x39361948249030d)) (q (w 0x393e3b4844d10f9 0x1cba724c8971c91 0x393c1e68753089a 0x5a728c4ed09de) (w 0x76468a40178e9a 0x345624e887e8e9b 0x394e3bd844d11a5 0x320272acd8310d9)))) (w 0x32062738cef09be 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,125355869667463),(7,125355869667467),(9,125355869667475),(11,94569275457552),(16,2535548817783202240660741470543901),(19,117660227911766),(20,156547503123621811077211596800599509188642),(27,14564114486),(32,117660630597718),(42,11812520075),(45,65893947393870761792094364),(46,1062978719844090060),(67,64684283546847403920375894),(77,846853145309220565352855535686),(80,139104597401693),(89,139100704678057),(114,1089973376754573481),(119,117570471175457090184601610),(120,7159938205905548295122350609023005),(125,123615100178952994481725446),(126,11409694862),(130,9335174031210079281335),(137,1825580289944514897476308764278790),(140,66195846789364493908664454),(142,4665494015986939928317479913848982),(148,8043492070650799079567),(160,121508719665298),(163,119861331779735),(164,1544751716363321358),(180,1418683914360446990),(183,1585396823018446940),(202,282270278373146871828672757766),(203,8458542304514273450104985848602655),(204,873790146729820294),(205,873792345753075846),(206,873796743799586950),(207,124804368777350),(208,8966135553199758000274),(209,11843327642267988451354),(210,873793445264703622),(214,13087637672),(216,1751956332824813574),(220,100616656593031),(226,1035927981128999046),(228,139103993299061),(231,113652309244507546731610184),(241,1342130966025822218),(250,1058448728715903115),(251,1053944578930204810),(259,560806112327559904653583697038207839625245),(295,8597209675625615868073),(299,14757656497436332810258),(300,36272091640008663909163026),(301,11289920815357093109778),(306,102266796662930),(307,133053390700723),(308,133053122240658),(309,133053390676114),(312,14020966716625669070901),(316,1040438178900009136),(335,1094498968963309715),(337,963861589454340182),(369,1139547611231649980),(370,1040455771153162409),(396,8412710712440176263344),(397,1139539913844588713),(415,14794739153262386675778),(427,129205234262170),(430,12027736546106405347334),(433,117661167575174),(434,127007553093801),(435,13023919262985399754778),(440,1896143544348737592),(441,921139219441970303187357696050),(445,127008761258150),(447,136903225057464),(454,12175328513094859710474),(457,119860459298954),(458,128656552321162),(464,9335174031210683621558),(466,129207314784426),(471,129207784546474),(485,133605831155925),(489,51687703747137739715731482),(491,1026937277300359313),(492,1026944424327389378),(493,127007083331729),(500,129207784661197),(501,1292624905967648790),(502,12470512453668838203410),(505,9187577560622870315190),(508,981902380739747986),(514,931043344219167655751412285492),(518,1058470171877130378),(527,1094503917571219669),(533,1026942225639629000),(547,129757875871910),(549,1099011914909302966),(551,1139544311153205436),(552,9187505488733838868674),(553,1117015867454570648),(554,511805285337479959051515661745160391819330),(556,139103993200816),(558,127005875372202),(560,623997043992418846796533858476),(561,1121524412534538294),(563,125357278986408),(564,3579078226249758515226),(569,100067102228534),(570,1099011912359174291),(573,16644915320),(581,12617969311018801094687),(592,2312442309725920209139147519655954),(593,7121294492848293650486),(600,2515266406971510306941989988876316),(604,8412710713539151020189),(617,1135030266232520860),(618,133605831188693),(619,9298167940976408625341),(629,12987070831177367224400),(633,7896026205551489368087),(637,76473265980770311982301360),(644,129754788659369),(646,15705358563),(647,16242229475),(648,16242262243),(650,206716307021912),(658,8966176092743229816966),(666,1049465169229701254),(673,1621353597059530792),(683,623996741945458425264772317352),(685,129206173704365),(690,34759975017706603835285526),(692,11611226254),(697,837756402579128347),(700,1639370194860736556),(708,75264044941178063124013201),(709,139101979648157),(710,9298212983021070164176),(714,127555161399438),(724,13651113095330339184727),(726,13651113095329869389874),(738,13872496542212319518776),(739,127557309046953),(740,1121523314298642585),(741,13724918087124272185396),(742,13724936101522781667380),(743,1441218405574606903),(748,75264598429087362316902594),(749,1117027414004564156),(750,136355885498580),(751,138554908754137),(752,138555110105300),(761,16242262130),(768,1020159311048953521966351392824),(775,136355885326525),(781,76473561164692741804105885),(782,14351864145614343323654),(783,13651153631026661179442),(784,14499438098204019736582),(785,14647012050793696149510),(786,14315123789751604543522),(787,2312442300355490579888528234397714),(788,873799495061995686),(789,15089733908562725388294),(790,15089887040847405711394),(791,3449143),(792,3514655),(793,3547451),(794,15705047104),(796,3285257),(798,76472970679724600471167133),(799,3547409),(802,3318037),(804,3449113),(805,3514649),(806,3547417),(807,1099011912292032595),(809,3416349),(810,3514653),(811,4612122915974116999197),(812,3383583),(815,2744607),(816,1121515066820493479),(817,3547423),(818,269902968788123804504984715298),(819,14499591248083033849922),(820,117659288272982),(821,128104917188777),(822,1139547611231617208),(823,129204428587147),(824,1032515441575152628765896966170),(825,262473513392650549699564290058),(826,9150404801458388541468),(827,3350827),(828,3186995),(829,601709892008019875145216262338),(830,136903157743785),(831,16711983320),(832,2892087),(834,2066283061724846407694),(836,3547447),(837,3383611),(838,3416379),(841,15385521402961671716924),(842,80273610948675),(846,9298276025712023183453),(848,3547457),(849,14647165200672710262850),(850,2028448957264014187361744988487686),(851,9298212983018318332075),(852,14942313105852063088706),(853,711649014735487006),(854,1035908187906162790),(855,15052993570294320398402),(857,262473514573395310948597170186),(858,3187019),(859,2711851),(860,981904030141407378),(861,1292661194280861752),(862,106394770402078996147478615),(863,3187027),(866,3383639),(868,34760196396652087829258262),(869,3514711),(871,1089996465693327474),(872,190769629986872),(873,2842911),(875,3514715),(879,702641815480746012),(883,3514721),(884,1116972981198831736),(886,1053922586415644778),(887,1116958680366063631),(888,1053968766440915078),(889,8671005642622873198726),(892,76171514168240217020301483),(893,12987642814170781196376),(895,125903880405126),(896,9334921798841869369497),(897,1135037413930401964),(898,3416435),(899,3449203),(904,103366643654795),(906,37783396497499936803749944),(907,127558852821161),(908,11585118278274758623261),(911,837771247530205330),(912,125356339462312),(914,4612208489316382900253),(915,1441187618846343197),(916,1026921331898515606),(918,3383667),(923,9003105606939157643476),(934,1049439880529387679),(942,94569275523096),(952,128654404550762),(960,121509995192496),(977,136355146301519),(988,1139507474359107614),(995,819735405792378934),(997,837749804301860922),(998,864771402066083904),(999,3394610777812659052558),(1000,4464634531228745654297),(1002,80273610948686),(1004,14315123807345938333762),(1006,981864992377716826),(1008,1008886590141939808),(1009,1896081970556502072),(1011,130304678666394),(1013,10551947485560401289245),(1014,76473708711639127818870984),(1016,133605831123122),(1018,138550009200764),(1056,1040455773099319430),(1073,1135035764461666505),(1094,176473696845838),(1109,846824135148410040490903928854),(1116,133052451061874),(1120,9298276038909652959349),(1130,1026942225639678146),(1131,2629919),(1132,176473696845846),(1133,15839535280),(1134,157784281153584),(1135,1288079525166702614),(1136,86447346669393529881427990),(1137,846779546229465235),(1138,238056146214968),(1139,2398328957551734079502),(1140,102816283074587),(1141,3449209),(1142,8707800018039761018936),(1143,4464634540573453647920),(1144,1094503917638443206),(1145,34759975017706601956188174),(1146,601707171482019217629267410998),(1147,4464634536726706651192),(1148,2892063),(1149,194065882857486),(1150,4464580488031405129753),(1151,13872496542762008059929),(1152,128657222451279),(1153,3579064711049407315982),(1154,1589803657770450970),(1155,1139544861915447469),(1156,96768164503687),(1157,3579064711049407315990),(1158,15839617219),(1159,100617260548153),(1160,309521584070549424160954171448),(1161,129205166981262),(1162,101167351931015),(1163,9335147005213866090698),(1164,1094478076094898346),(1165,10551947485560669921311),(1166,96722109052197495596605496),(1167,100617259786263),(1168,1288079525166702606),(1169,8965991420966902775942),(1170,282280554095039643588122443794),(1171,11437526296992653131814),(1172,129758144102539),(1173,15772000395),(1174,1288059732078305294),(1175,139104596893867),(1176,2629947),(1177,4611978784842518511658),(1178,3247018808625449869326),(1179,139103993397456),(1180,188022327369750),(1181,136904701657271),(1182,1139547611231568050),(1183,139103993348298),(1184,2398346971950243561486),(1185,18136064199188363872485390),(1186,127005405561001),(1187,4612172460519632535612),(1188,136905573990601),(1189,1139513522008596634),(1190,963850593868234838),(1191,2892097),(1192,176478126571600),(1193,157786428899408),(1194,157239759593494),(1195,3209985700644520189978),(1196,3383643),(1197,190771777732696),(1198,2842939),(1199,2580767),(1200,11811512335),(1201,702630266581557309),(1202,1134987379708313724),(1203,1116992773347090489),(1204,9335079445721964413122),(1205,1292583126337929242),(1206,3579082729848245289008),(1207,3383607),(1208,36574286156372784414244886),(1209,4464634531777360658488),(1210,2629943),(1211,1414228693312036890),(1212,2810167),(1213,1292563883072208918),(1214,16980418780),(1215,3449175),(1216,2810143),(1217,3247018808625449877526),(1218,3088727),(1219,1292563883072307222),(1220,10588822941716789379103),(1221,9150548936445525671993),(1222,127005875388566),(1223,9335079443522806939842),(1224,9150593984536427307062),(1225,2892119),(1226,29319845722928921377816598),(1227,3416445),(1228,9150593972441799458873),(1229,963876435814391894),(1230,7121285487298574753916),(1231,8523422689432958197906),(1232,16980418748),(1233,869297544769192109),(1234,133606032556210),(1235,1139516821147631770),(1236,129205167063206),(1237,129758144315579),(1238,12953551032),(1239,2580791),(1240,1139547611231699122),(1241,103366643630131),(1242,1094504467595583658),(1243,3416411),(1244,309521584070549423607439925273),(1245,1094503917571162290),(1246,1135044010932404326),(1247,12765664863547799822362),(1248,1139534415615631438),(1249,1139547611231748312),(1250,15503769769),(1251,127558852591799),(1252,127005875323022),(1253,15436333086),(1254,128653464297502),(1255,15704768542),(1256,1134992872366907451),(1257,8929061886975671803965),(1258,9298212941231439749181),(1259,15503745190),(1260,136904835317790),(1261,15436791894),(1262,16309330130),(1263,102816149659787),(1264,9150648036531136495784),(1265,106115154387086),(1266,8486340030308973068315),(1267,16711983288),(1268,7158178974896976429215),(1269,842274297670213779),(1270,14564270256),(1271,1135030266030686301),(1272,129206173802669),(1273,1116994424628682904),(1274,3039547),(1275,1121502422705299632),(1276,1116998273120780461),(1277,4612208486566060326968),(1278,3121463),(1279,623997043844691771269771002025),(1280,1135040711994867791),(1281,2398346977999235465242),(1282,9298280542513307254996),(1283,2028404384168011861222355525255174),(1284,16308748318),(1285,13872496542762679066649),(1286,9298275992726473170974),(1287,114859759716414393854468156),(1288,1049465169229701263),(1289,1053944578527314058),(1290,76170997470230225832083610),(1291,1116998270905163831),(1292,4611978784841981575194),(1293,2398346977999235399706),(1294,3121467),(1295,129207784136843),(1296,1062972671053398160),(1297,129207784038539),(1298,139103993348266),(1299,7121294495598012334134),(1300,129205167063182),(1301,139102985822269),(1302,139104597401820),(1303,7084261359569871495198),(1304,1116999922856960055),(1305,37783396411922745173434393),(1306,12684992654),(1307,11409891470),(1308,11585073225236054728730),(1309,106115490046121),(1310,1585320401054588943),(1311,240186967199489095400715132945),(1312,9297861643417470869534),(1313,8670960626972128403595),(1314,1134973634403524686),(1315,1693481561116835896),(1316,13872888388917220016184),(1317,1139544860908855483),(1318,1396207697464320022),(1319,128653061644312),(1320,7084252354570109820987),(1321,1026942225236975816),(1322,9150648036531136757960),(1323,864795044787658908),(1324,9187505493132019597506),(1325,1116998273120706712),(1326,1139544312226996437),(1327,76171514204266814009647305),(1328,13872496542762007986201),(1329,113643639274792352479641625),(1330,1585335794821455960),(1331,262466865186225991416331452422),(1332,1094477526070509718),(1333,1094477526070542490),(1334,114910777622673),(1335,1058448727910523015),(1336,103367400738063698075312153),(1337,1121530462063894697),(1338,136905573990569),(1339,129756332269741),(1340,29319808829440772280672285),(1341,1288077324264357913),(1342,1094498968359362743),(1343,85767947010076),(1344,37781330205426611837419534),(1345,2028466290842674116885172300431366),(1346,127007620407462),(1347,1099011915513651410),(1348,1292566082363932698),(1349,26296350451642499535708185),(1350,1441220604597829661),(1351,819742551074037814),(1352,16980582593),(1353,136904701509808),(1354,4462672391594907445082475408384022),(1355,3579064714900986707990),(1356,113650833896797565388070937),(1357,3579060207452397428761),(1358,136904701354157),(1359,3579064710499651502097),(1360,1288061931101593622),(1361,3579060201952221806617),(1362,12765709902292852490266),(1363,3579082731499056414746),(1364,1012721393541574235948121702410),(1365,136905037054153),(1366,133604756594739),(1367,1396214294534086678),(1368,2066283061724846440470),(1369,3247018808627060531226),(1370,8966176086144348250251),(1371,127008761110697),(1372,1585333595798102089),(1373,4612208495364301086808),(1374,8966176093294126874824),(1375,1058473468331688081),(1376,226513421869148),(1377,1589839395724034140),(1378,37783175050993312446734415),(1379,1121529913381945557),(1380,136905573728425),(1381,129205167079578),(1382,1022417731398590602),(1383,3579082725447916797966),(1384,1288077325875011610),(1385,2515308503280075497729613917339700),(1386,824256049930616982),(1387,10588976081698453446681),(1388,8523413676186859257991),(1389,1121523315976634537),(1390,1288108114348269599),(1391,3579082731499056414794),(1392,8560329705974331408578),(1393,136905574113496),(1394,1139547611231781084),(1395,157240296464398),(1396,12765561280205473407007),(1397,9298276039463033012434),(1398,1441218405574606873),(1399,4464634540575601393744),(1400,129206375022737),(1401,136905574064312),(1402,11437373169657520209951),(1403,139104865796269),(1404,73450951463264434129682626),(1405,207262304403512),(1406,1139544312227045589),(1407,129758144512075),(1408,106114683740217),(1409,869297544366366874),(1410,15839133801),(1411,76473561164708137047490754),(1412,11141259406),(1413,193528073035864),(1414,136905037242576),(1415,1288072926217846801),(1416,101167352135815),(1417,1121530462130938039),(1418,1288079523287638030),(1419,262474119589653374185372729350),(1420,175933739245628),(1421,134156727500883),(1422,134156726722611),(1423,127558852591655),(1424,10551947485558790660121),(1425,1094475876803010707),(1426,76171514168239667063529680),(1427,100615380738099),(1428,1121529913382019285),(1429,1008921229187940529),(1430,194068164870200),(1431,12765583798204147130397),(1432,1139544860908806301),(1433,12618009843415447429145),(1434,873795096142897298),(1435,4464503924087350042638),(1436,12617969311018800898073),(1437,103674724075314193145274424),(1438,1288072926217814033),(1439,7626953570371634206016490371997718),(1440,10589367913558135283737),(1441,37783396497488939070218296),(1442,626472924218563573681246240962),(1443,9187519004480456163522),(1444,129208186962093),(1445,12765709898993713274909),(1446,3039579),(1447,9335169527061367455956),(1448,1062978719844114637),(1449,235851754438736),(1450,1585333595798208599),(1451,12986944727638820380743),(1452,34760196396652087829258319),(1453,9335079443521531822237),(1454,127008761258182),(1455,1094503917571203273),(1456,1558361475721682970),(1457,9187573052624927908041),(1458,15839338695),(1459,15839338672),(1460,127557309046929),(1461,8929066404872709161106),(1462,11812519951),(1463,1139544311555875029),(1464,1040432130579177622),(1465,36573585126071831024336951),(1466,571996609764109550677930729494),(1467,76171514204268464082493656),(1468,29319808829428677921341469),(1469,1585335794821431325),(1470,12987642814170781196380),(1471,139103993274569),(1472,1876182),(1473,1058449279075721355),(1474,10588994098295986184221),(1475,1139547061408727245),(1476,1094477526137757862),(1477,1139539913844850889),(1478,4612172460518827057181),(1479,139104597278925),(1480,8929061901822569136274),(1481,8929264565456209174663),(1482,15033229408),(1483,8560329705974532849858),(1484,9187505488733100589209),(1485,1135044011537137865),(1486,136355281420461),(1487,1139539913106604205),(1488,1441220604597854264),(1489,1441220604597854256),(1490,1089974476467519658),(1491,3579060207452397232153),(1492,1008921229120831632),(1493,1139540462862180509),(1494,1139539913106366621),(1495,1121523865061089449),(1496,1139547610694746281),(1497,76473229105300411766177986),(1498,119311374540951),(1499,1135012671898656924),(1500,15839133777),(1501,8966176069101918019757),(1502,1121523314097201318),(1503,626472924476854024459007885506),(1504,75264155229776005848113211),(1505,139104597278893),(1506,1288059732078313497),(1507,1121530462130856089),(1508,1094478076094898330),(1509,1441220608355999797),(1510,125357279027342),(1511,139104597016749),(1512,106115422945453),(1513,121508585685149),(1514,2398346975798534291481),(1515,1012721393541574235948121825294),(1516,873796744135131270),(1517,8966135548799832473746),(1518,1896081971361939512),(1519,75264635291046463315312792),(1520,4464634536726975152184),(1521,8265136760399987286172),(1522,93696068076206599713513494),(1523,1288077325875011598),(1524,1121529913046376658),(1525,9335110972568355045570),(1526,127557308981417),(1527,1094498968963571890),(1528,102815948218510),(1529,129757875806377),(1530,1094477525197996179),(1531,37783396443450693089165368),(1532,1585333595798167632),(1533,1121523315305160857),(1534,94909679945346522674585626),(1535,12618090910408166268950),(1536,12618090910408166268998),(1537,37783396492985339442855992),(1538,73449401725068866288173190),(1539,1562782060006162458),(1540,626472924513747514806054297794),(1541,2066283061724846432270),(1542,9335174018565091754189),(1543,1121523865061171369),(1544,15571099824),(1545,12765561280206010277917),(1546,116009685147786),(1547,15704965174),(1548,1441187618846277661),(1549,37782510941179012280967216),(1550,1094503917571096746),(1551,14020088505352482938909),(1552,450657932477955240280648253454),(1553,126456051654710),(1554,15436529718),(1555,1089973926375932043),(1556,127005942538390),(1557,123615100291544634567647238),(1558,1441187618846318617),(1559,873778601589293190),(1560,13651153631026661310546),(1561,1008903633780277392),(1562,1040450824424702118),(1563,6715326495140123959319),(1564,76473561110659443088392348),(1565,111829918476942290041921591),(1566,129206173147179),(1567,15369437304),(1568,11437499272096421175334),(1569,87421442703388),(1570,127008760782983),(1571,15772237997),(1572,11409809553),(1573,136904701657254),(1574,129207784399021),(1575,102266125484090),(1576,125356138135720),(1577,3209985700644520189966),(1578,873801694353686698),(1579,873801694353686701),(1580,94569275572254),(1581,1139547061408858300),(1582,105564660367424),(1583,873793446875455634),(1584,100617260572807),(1585,1135043461848514738),(1586,1135037413930442924),(1587,1135035764528513196),(1588,873793446607052946),(1589,102816283992218),(1590,1040455773099180166),(1591,1094503917571063974),(1592,1094503917638443174),(1593,12416532649),(1594,127008760193063),(1595,9335142475223409205418),(1596,837764649587949706),(1597,118209782366343),(1598,139103993348269),(1599,102815948292238),(1600,1116976276981891161),(1601,8560316194625559216304),(1602,8264979100320718872634),(1603,139103993397424),(1604,8486335539904827965599),(1605,87420973473808),(1606,2535600816706162203105429503025169),(1607,8744815164959368052930),(1608,8929070911221920907410),(1609,842268248611438731),(1610,1135026963334570077),(1611,1116971880478941265),(1612,1135040155125456974),(1613,1139547611231781052),(1614,1058470171877269642),(1615,129207784521915),(1616,70730683680984159791423654),(1617,136904701575352),(1618,129205167136937),(1619,127008761053319),(1620,96768365830279),(1621,11812397191),(1622,100616656527502),(1623,100616656568462),(1624,11879563294),(1625,76473265980763713637466300),(1626,1135044010999939241),(1627,15772434605),(1628,125355869692072),(1629,1008923428546740368),(1630,15906218150),(1631,8633913992795328438438),(1632,128655344214185),(1633,9298212982471314383049),(1634,136905037242544),(1635,15839338669),(1636,16980189357),(1637,1049465722005487786),(1638,8707921675709618454701),(1639,139104597401788),(1640,4464634540575601385552),(1641,1121530463204802729),(1642,76473745663672971553325268),(1643,1094503917571219657),(1644,1121529913650503849),(1645,15503999145),(1646,68916815340717699916611740),(1647,1139547061072363626),(1648,193138594659002634868287946758),(1649,869297544030929050),(1650,9150422813659485626426),(1651,9150404799260976144438),(1652,74959009283906837427200087),(1653,1121523865061171383),(1654,1117015863091470423),(1655,1117015867252736089),(1656,9298212923638247186507),(1657,963853889651286094),(1658,8634085116382599127127),(1659,139101174431917),(1660,76473745542053789099810985),(1661,1058472916629209118),(1662,15637749902),(1663,8929061901821495361671),(1664,1053967119187017895),(1665,1121522216330772632),(1666,67707852749232456374354064),(1667,1008925627905581208),(1668,4612208486566060294173),(1669,74960522106096258035064984),(1670,1134986279256858705),(1671,702640713217220636),(1672,1067481767030948006),(1673,8375691105909326872748),(1674,1134960438653182030),(1675,119860794843274),(1676,1058471821681836236),(1677,1058465770743595146),(1678,15772459226),(1679,1876144),(1680,1135033558256771143),(1681,9150648035428604969127),(1682,101167351849095),(1683,1094475325906346131),(1684,873795095136190603),(1685,37783396492990288788676637),(1686,136905574113464),(1687,73450656099160081095139478),(1688,68915929829445966679326854),(1689,136350985945208),(1690,878289348310679638),(1691,12765628834200420999194),(1692,9298249001915302977622),(1693,129204428841126),(1694,8412584596256037666984),(1695,1058473471016042667),(1696,9298276039463032807607),(1697,139102986395821),(1698,1139547061408465069),(1699,15235121320),(1700,68915929829445968357048454),(1701,1026915284316119174),(1702,9150404784419448447030),(1703,9150548930945954291766),(1704,1058452577677959344),(1705,1544782504635129870),(1706,842270998262898835),(1707,842274297670353043),(1708,1094477526137757831),(1709,102815746203699),(1710,103367622207080622914215958),(1711,8634121186418619629703),(1712,100616723611783),(1713,8265010643666361106462),(1714,1058470169796722827),(1715,127005942538418),(1716,1058472918978617513),(1717,8080547705428643233947),(1718,711625371812421662),(1719,1094501713648107550),(1720,9298280544163245916344),(1721,1135044011537268920),(1722,9298280542513239957673),(1723,11437499272096421175318),(1724,124806986301610),(1725,1121521114201645228),(1726,100616656593046),(1727,1062978719977930920),(1728,9298276039463166902440),(1729,14429143118),(1730,11544100942),(1731,139103992938577),(1732,981870484633411611),(1733,10552519480646496935950),(1734,1139547611231748280),(1735,15435915366),(1736,1884267),(1737,75264044999734755562373296),(1738,32342160285471893740576790),(1739,1139516821147631786),(1740,1139544861982597307),(1741,11812569256),(1742,12953419944),(1743,963870386016215063),(1744,11811512359),(1745,67707889381477186628796509),(1746,123156846411872),(1747,711654509138894875),(1748,6862891406993494630427),(1749,7896044219949998620695),(1750,126455381295206),(1751,11437373169657520111647),(1752,10551803352778528759833),(1753,1441187618913443865),(1754,129207784308875),(1755,1121502422369714342),(1756,1121523315305357481),(1757,1062978719373934731),(1758,6936818046562217623722),(1759,138555110088899),(1760,1121498023584800846),(1761,1099011913835569335),(1762,27808651491857247890653210),(1763,130307631538349),(1764,14362173526),(1765,15705227350),(1766,7158165463545855164550),(1767,8744630492082187116714),(1768,1026921882392559784),(1769,123315045737123898500644930),(1770,1058470171944239243),(1771,1040432681274515591),(1772,837770698042949747),(1773,14362746966),(1774,1139536614840287388),(1775,1040455773099180175),(1776,9335079425928473149594),(1777,69521204589670402100478086),(1778,117661771554950),(1779,76473265980769210792902832),(1780,128658297241686),(1781,123314123386407213708361757),(1782,101167352119431),(1783,8412539550912639869078),(1784,1121524414950457434),(1785,981870485908709403),(1786,8929264565456276480169),(1787,129757942718631),(1788,15571148995),(1789,9335110972567750770833),(1790,601704753445912548736354107530),(1791,1058470169796780186),(1792,8707655931444491026493),(1793,136903694557337),(1794,9335174031210683146397),(1795,76473229028716674622398602),(1796,127008761127081),(1797,6040436766),(1798,100061598367774),(1799,55314186107630342338822174),(1800,8634098644228005576842),(1801,113643491624268673533354039),(1802,126456924520550),(1803,1058471268301734047),(1804,1116992768381034553),(1805,9334903783892463099962),(1806,111829881506892948957519927),(1807,1135035764528619696),(1808,9298212975316300472413),(1809,1058470169930997930),(1810,1139540462795317436),(1811,1139547610426245325),(1812,1008926177661296793),(1813,125356205236392),(1814,128108406907051),(1815,1139547061408506029),(1816,1288061931101593614),(1817,73450656274819710834802856),(1818,1139535513248047272),(1819,7711175922004307189774),(1820,9335169500120178032760),(1821,8966144560399012692136),(1822,1094500065320698015),(1823,86447494099215536037257230),(1824,68915671575028935819493462),(1825,968389381894357081),(1826,828762947891486873),(1827,106115490054317),(1828,119858311528538),(1829,1139539913844727977),(1830,67706967188409581290356888),(1831,1116976276981882958),(1832,12987624804171660402780),(1833,9298275989428407902297),(1834,6040502350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083882,get4 s2083882 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083882 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x395e3b4857314f5 0x1e7272cc0c31541 0x12bc43f4e5b895e 0x12746864e5d8f1a) (w 0x394a72fc4f109da 0x234a728ce51093a 0x394472f4e5b9cb6 0x397e21f87729ca3)) (q (w 0x1c82367cd810d9d 0x1c844d84e61987e 0xf2c2aa84709363 0x29a22aacd8d0cda) (w 0x38fc4504e63805a 0x20bc08888a09c7f 0x399e1d884ce9ccb 0x39a607080e7033d))) (q (q (w 0x3c0d680091a91 0x241e18489069a93 0x39ae18485830bb6 0x319a642cc85103d) (w 0x69c1228e6d8a92 0x1cbc0bd87569cdf 0x1e14080881e9ce3 0x2a8446f87909ce7)) (q (w 0x39de0ee853a9ceb 0x39e668684af1a1d 0x30da67accf51115 0x46c6494c3784ee) (w 0x386e1828e1a9927 0x34d2661c34b1985 0x17fc5204d358022 0x38be5488e2e9483)))) (q (q (q (w 0x381a471c0a711c5 0x347c4f04e079926 0x297e1a58a5e93c3 0x364a28bc5170cc9) (w 0xac467c46658692 0x16260d5858899f3 0x27fa31ec1ab0c79 0x347c23049ff9522)) (q (w 0x115628a845488c3 0x297a69ac0151a69 0xd043324a5f86fa 0xc6668f83188ccb) (w 0x18f22c4c2430b11 0x6a44ff463d861a 0x32ee1a48cba93ff 0x364e07180df0335))) (q (q (w 0x11a273dc20d1971 0x35b43dd44698212 0x39f619c85b69adb 0x34ca73fcce51039) (w 0x24e44264e8185f6 0x4c0cc8c6c9d07 0x3a160d68009001e 0x110c3ba4e879a8e)) (q (w 0x42444c4e899116 0x6cc4d44e8b8f2e 0x207421e88209d1b 0xe0018256903b) (w 0x95e0df89d704f1 0x307a2abc55713c1 0x2e544534e8f932e 0x3a462c9887e972b))))) (q (q (q (q (w 0x1ac749c5930e9d 0x3a4674888c89d2b 0x1dcc3cb8e590f75 0x224274bc889104e) (w 0x1e6274cc8af087a 0x226a74dc7970b1e 0x226274ec8990b1e 0x2c746094e9f893a)) (q (w 0x3a8634589590596 0xb2a183c3071c8d 0x3a8e1778e4781fe 0x3a96454859110e1) (w 0x3a9e154823504f1 0x6cc65fccbf0441 0x37ac031862a9d53 0x3aae40e882c9bd7))) (q (q (w 0x3ab66d38d890f65 0x1bfc757c1e51971 0x97414180550442 0x3ac60d980548dff) (w 0x1f8a337c0730cdd 0x105c2dd47e38a4e 0x3ad624f86c89d67 0x383a043c0dd010d)) (q (w 0x45436f4e0f81b2 0x7cc6ea4eb78242 0x3ae61f785ba9bab 0x3aee0f8825d05bd) (w 0x3af609081230dd1 0x21ba75fc35b10f5 0x164c43c4ec18b26 0x363c4614ec38b1e)))) (q (q (q (w 0x1cc07e4d8f9d86 0x3b16760889881fb 0xb7c2ba83370339 0x2312763cebb03e2) (w 0x3afe5ff84251d7e 0x206a3f6c7ed06a5 0x3ac2764c8270b26 0x164c3b44eb18472)) (q (w 0x23142c9887a9d97 0x20fc2c988349d9b 0x3b3e4b58920907f 0x3b4611c81b30441) (w 0x13ea769c57f1739 0x8a45d144fb8c22 0x211c25787869dab 0x1e5c2c9878c9daf))) (q (q (w 0x3b6e26a84ce9db3 0x3b76463859310f9 0x3b7e34682e9032d 0x1a4418e8b270595) (w 0x76c7574b278d3e 0xb7a757c225044e 0x175475c4ee183de 0x147428f859a9d73)) (q (w 0x27d64fa8a389dc7 0x15d2279cc3709e5 0xed42b6405b80b6 0x170c4fd4ee5875a) (w 0x545ed4ee785f2 0x172774c33b0672 0x16444144eeb8af6 0x285c3fc4eed9036)))))) (q (q (q (q (q (w 0x3bc668885a09ddf 0x1f72779c06b0e61 0x1aac37687d51b2a 0x11fa6cac0bb01ce) (w 0x1ac3aa4ef58222 0x237c3698ef49def 0x3bee2c888b49df3 0x32ec7334efd90ea)) (q (w 0x3c062c8889a9dff 0x371608482ef1b89 0x2dd2781c06b1259 0x146c68c4f058536) (w 0x25de4bb86709a33 0x133a783c5931191 0x21ba784c3470692 0x283a785c89b0b22))) (q (q (w 0x1bac37186a1132e 0x1d1c17483cd09de 0x283e6c188931072 0x3b7c786c6991741) (w 0x2c3a787c8711c32 0x22a43a88edf0cb6 0x3bc2788c1110b22 0x3b7c0df86991daa)) (q (w 0x2c9478888711e1e 0x283c5048d8f0c6a 0xb1424b8eff1dc6 0x3bc276ac4db09c6) (w 0x16246334f13837e 0x3c3278ac545158e 0x20344668edf0532 0x3c3678785911152)))) (q (q (q (w 0xa4411081e11435 0x363c7868279037e 0x282450dc11105d2 0x3c54785823f0c6a) (w 0x136c76a8d8f047e 0xed476d4ed589c6 0x1b8a76dcaf90a16 0x306c27782290d26)) (q (w 0x1ed43d78733079a 0x18cc5fe469385d2 0x133c395840f082e 0x125c2bb83b50c12) (w 0x1a64345897697fb 0x16841148ba30d2e 0x3bfc349811117fa 0x2c3a349c2e9092e))) (q (q (w 0x39224bbc3cd12a6 0x1e02123c2470486 0x1b8c0b747818762 0x125c1748edf17fa) (w 0x3b14349823f0222 0x3b6c4e58b95107e 0x5be26d84e31daa 0x1a4e0888c071de9)) (q (w 0x3c4434c8edf10e1 0x286c114823f1746 0x399a50dca090c6a 0x1ce25fecb25158e) (w 0xed452a4c0782f6 0x344c4d64c1b8762 0x1e04267813f09aa 0x344e269823d1da6))))) (q (q (q (q (w 0x5dc77f8f1313e5 0x13546a3830702f6 0x347c3c08bfd099e 0x134c6c78e6f047a) (w 0x1c0538de297fb 0x9945898d129bc7 0x103c20b85bb1bc6 0x3b6c11e8781099e)) (q (w 0x136c0b78f0917fa 0x1644467416f858a 0x15445d74bfd90fe 0x2ff476d8f069a27) (w 0x5bc43f84db1ccf 0x3b5677a89ce82df 0x1c7a76fc3f504c9 0x1a340cb471f814e))) (q (q (w 0x16e2783c65b032f 0x3b7e58985b71dbe 0x2ba227fc4ff02dd 0x286c507495b92b6) (w 0x138c24b8319047e 0x10a427a89dd11aa 0x3b6c52a4a0f82de 0x134c23b8177141e)) (q (w 0x3c2421489dd11aa 0x104c27a84cf076a 0x17c42db447782de 0x2774592859b0a1a) (w 0x235420984cf076a 0x13d423b842913ba 0x4443d44a0f82de 0x18cc5d182cf1072)))) (q (q (q (w 0x2e5427686eb0d42 0x8a42f885bb0496 0x10d424b83190b36 0x7844ee88d509ea) (w 0x3b6c23b84e30ae2 0x10a44ee842b141e 0x13d426783b51e12 0xc62215c16f0826)) (q (w 0x277446a842b047a 0x21fa0b7c16f0852 0x5be27f816f1cce 0x13b404784070941) (w 0x1b9c09a8e7509de 0xb3434886550c62 0x3b542408563070e 0x8a44b0408f9b4e))) (q (q (w 0x18cc18f8d8b059a 0x23c36c86a10cc6 0x21cc3c6887905ce 0x9e4406408f9b4e) (w 0x1a5c18e82910532 0x1e041a984171d42 0x1d44173823f07b6 0x16444bb8799119a)) (q (w 0x18d45048ea5011e 0x10746d385a5092e 0x138c26d816f1bba 0x25ec0a6408f9b1e) (w 0x18ec03f807084f3 0x188c190892109de 0xfc35086630dc2 0x3bd43ea86d912b2))))))) (q (q (q (q (q (q (w 0x33c21983e107ea 0x70413c80bb0192 0x1f4c4248e190ffe 0x271c0d787af0222) (w 0x138c1af85470a7a 0x2d6c6c784db10e2 0x5bc24b8875106a 0x8fc1ed403f811e)) (q (w 0x25dc45a875116b6 0x5bc50485910222 0x138c752803f011e 0xfe6c7849709b6) (w 0x3c2a038c23f16cd 0x15ec5b3403f807e 0xed45b784d087b7 0x2e54203caf90a16))) (q (q (w 0x2d7c5ca442b82de 0x136c452842b16b6 0x2f8a215c03f02de 0x92c4824477868e) (w 0x32cc75c84ef05c2 0x306c52a84d10792 0x139c23b84970af6 0x5bc27384071b4e)) (q (w 0x101c6ee84e31d8a 0xd4a27fc4e702de 0x133468c84cb16be 0x5bc01f842b09fe) (w 0x3b4c11c8d468be3 0xd4c2bd83db00ba 0x13fc2668d190996 0x17c40b7803f0856)))) (q (q (q (w 0x1c62bd8070807f 0x24f2215c2b30311 0x882218c4310e3e 0x30e4187820f125e) (w 0x14cc2988433081e 0x17dc21584db0896 0xb1433684310ba2 0x1e02215c4e309b6)) (q (w 0x134461c8721041e 0x10ac2868b6f0b72 0x136c2e88a750cfe 0x132e2a78b5a8857) (w 0x17442fb867f0856 0x472215c16f007e 0x35fc4f883ad14a6 0x11dc203857b1936))) (q (q (w 0x136c2e88a750cfe 0x10c421584cb023b 0x1744336867f0bee 0xfe0b782c5007e) (w 0x14c429b8d110b39 0x3ae413280a70866 0x8f43c084d109aa 0x16fa053c2c509b6)) (q (w 0x29c2868bdb1bc6 0x29e26d8477058a 0x10ae268823d0f01 0x5bc01f80a7081e) (w 0x378c13240a789b6 0x13442078eb90997 0xb1405384071836 0x136c23b816f1bba))))) (q (q (q (q (w 0x18f40598c50814f 0xc2c11e89ad1a3e 0xb140b7803f014e 0x9141208d46814f) (w 0x2d6c2bd83db00ba 0x32cc77845379a32 0x6fc71a8721197a 0x135475c850d1d4e)) (q (w 0x377411e878109a2 0x5bc16284db08ee 0x188e6d382ca8be3 0x321c15481d90c51) (w 0x32ec65982491c6a 0x15ec52a84d100ba 0x37742f884071836 0xfc26d847702de))) (q (q (w 0x18f46284249814e 0xc2c51d823d1a3e 0x5bc01f8249014e 0x9262668536814f) (w 0xd4c20784310865 0x14341da854b0a62 0x351c71a89071936 0x19fc2fb8a751dbe)) (q (w 0xfc05385d10cda 0x306a01fc16f058a 0x23c053c477080e 0x134421489dd02de) (w 0x23e01f84f50826 0x21bc44984ff1e01 0x23e01f84f5011e 0x143429e81d31a8d)))) (q (q (q (w 0x166c30582110b6e 0xe044ee88d50632 0x10a44ee808f16b6 0x2dfc0b7803f085a) (w 0x27740b7808f16b6 0x10aa047c03f0852 0x23c01f841309ea 0x2d6c11e89ec8703)) (q (w 0x5bc047830b1342 0xc62047c03f0702 0x30e4162830f041e 0x13441d8816f0ba2) (w 0xfc04784570826 0x188c58e847e8703 0x256437586331b4e 0x424750442b8dc2))) (q (q (w 0x5bc5488380885b 0x1b4441e4381811e 0xe24170830b08fa 0x22d44d083e10522) (w 0x225c43a89dd13ce 0x5bc24b838116b6 0xc2e01f808f08b6 0xe042668d1916b5)) (q (w 0xfc047845b0616 0x136c268403f82de 0x133a047c343068a 0x5be1a1834509b6) (w 0x3654219843512b5 0x5400883350672 0x215c20e8d350f5a 0x212c42988610712)))))) (q (q (q (q (q (w 0x5bc30584c90ada 0xcdc77485b7011e 0xb1401f833b0672 0x136c269403f892e) (w 0xc2e4b1887e811f 0x330c2808ee306a5 0x1c821c0c4c3098e 0x2f4c16e843183ca)) (q (w 0x3bb409dc13b027e 0x3b8c2c68549027f 0x69c736445b9dfe 0x8fc68f813f0987) (w 0x301209fc38108b6 0xfc09f43818e22 0x103c759413f811e 0xb7421882da88b7))) (q (q (w 0x131e0e089088863 0x46c08b819b1669 0x70c0738a688993 0x16408b819a81cf) (w 0x363a269c9191792 0xfc776413f827e 0x14c608b819e89ff 0x14fa29bc1b71779)) (q (w 0xb622c6c3610382 0xe0449181170336 0x46c29841178e22 0x35ec0dd82888237) (w 0x324c007438184be 0x17c60ee82208a63 0x4fc26d8edb1d91 0xb8462a463b807e)))) (q (q (q (w 0x26aa368c31d0452 0x168a1d6c3b5075a 0x66429a80731dfe 0x8e41108223036a) (w 0x16ec1318ed30e42 0x346420784171b86 0x136c76d83ad099e 0x1ce31d813f03e2)) (q (w 0xd461a78351099d 0x14d620784171b85 0x114420b8a750275 0x23c1a883ad099e) (w 0x1cc26d8edb1d92 0x29a039c03f027e 0x23e01f8073104a 0x103c75c84130995))) (q (q (w 0x11dc203808f09a2 0x23e27f84db00e6 0x13bc1e680710e75 0x8a4190869f0dce) (w 0x23c5ad882107b6 0x1cc24b88150532 0x1fdc27f881b104a 0x1c601f84db105a)) (q (w 0x23e03984071d91 0x92401f84db09fe 0x1c627f807300e2 0x13fc03883a11d91) (w 0x3612038c073007e 0x1e04119813b8472 0x3241c384a0827f 0x11fc24084ef09da))))) (q (q (q (q (w 0x19644ac86e7029a 0x248a124c6970d3e 0x7bc4cf85491abe 0xb8430a8c551cf6) (w 0x924190831d0452 0x105c26a8eb904c6 0x40409f84d107f6 0x1e3443c8e190f5e)) (q (w 0x21c4439886f106a 0x125c77e85a5083a 0x136c038807309c6 0x248c0f780fc827f) (w 0x131c3c084d11d72 0x4044bb8751047e 0x282475285910f32 0x1c403984e3092e))) (q (q (w 0x1d1a124c13f09b6 0x1b9c27783cd048e 0x1e0411483210d3e 0x1544914263892e) (w 0x10cc3a38361048e 0x13bc0d780bb079a 0x25bc373892704fa 0xa6444986970d3e)) (q (w 0x1012123c24b113e 0x1b9422488eb0a86 0xf242e684ef11ee 0x18b42d186f70e1e) (w 0x2f3c72481c70a92 0x8a417082f505e2 0x104c1238321063a 0xfec20784171d72)))) (q (q (q (w 0x224c14c826309a2 0x1f6c3c8889f1072 0x125c09f8249112a 0x1c403985ff0b4a) (w 0x363c60b852309b6 0x1cc26d8406827f 0xe4c11f866e848f 0x15ec52a89ab1976)) (q (w 0x377423b80a709a2 0x1b4419040a780e6 0x91c05380708493 0x357a053c4db027e) (w 0x45c0e0858d0a8e 0x45e5ad8d8f060a 0x29c03883051342 0x15ec4d5413f80e6))) (q (q (w 0x4fc5c18393048f 0x29c0388305099a 0x29b45b440a780e6 0x3ae4390854903aa) (w 0x61c193878109a2 0xbfc72689f31342 0x1c405384e309b6 0x1c0209fcd8f00e6)) (q (w 0xbfc4d6823d18ae 0x8bc11a8e4084c7 0x29c131813e85e3 0x268408b807300e2) (w 0x1cc03880a705fe 0x7c41788c54822f 0x134209fc2ff1342 0x4fa131cb6f1dca)))))))) (q (q (q (q (q (q (q (w 0x1cc03880a7083a 0x1c8209fc11709c6 0x7c46cb8c55046a 0x4fc70382ff1342) (w 0x1cc03880a7022e 0x45e6a389b0814f 0x4fe26d84e30311 0x79464d821118a9)) (q (w 0x117c53a8cdd0606 0x136c2718ddd027e 0x1cc05385d100e2 0x4fe03980a71522) (w 0xc144d084511291 0x26845ad84cd0ba2 0x1c4053813f060a 0x239c3d7407180e6))) (q (q (w 0x16448c40a7906a 0x8cc72040599792 0x1e043f6859b0a92 0xec42718535083a) (w 0x377423b84d1076a 0x13fc29a807309b6 0x31ec269413f80e2 0x13fc12f813f060a)) (q (w 0x23c09fc07100e6 0x3b22047c03f09b6 0x20940478b5b16be 0x23e09f8073007e) (w 0x13420c4c3031775 0x136c0388535075a 0x23c12f813f17a6 0x29cc627408f80e2)))) (q (q (q (w 0x20942e88e0516b6 0x2354734811c827f 0x1c411f84591252 0x15ec26d8263011e) (w 0x23c09f882500e6 0x25dc39d803f00e6 0x138c41087a70202 0x13fc09f878509b6)) (q (w 0xfc24b881f1036 0x351a01fc073011e 0x67c02c83030702 0x370c1fa810501ce) (w 0x51c14540e78ba2 0x14340c48d7b0cda 0x41412f8dc301ce 0x1c4047803f0ba2))) (q (q (w 0x15b4430403f80e6 0x1c619d83370b22 0x212c0b785b70c16 0xfe01f833b0672) (w 0x2b3a039cc9910f9 0x13ba047c3c3076e 0x198c370814f077a 0x23c24086d912b2)) (q (w 0x31ec070819a811f 0x92c50140e7851e 0x6fc614828f0522 0x15142c38d70820b) (w 0xa3208eccc51a5a 0x4fe39481b318e6 0xb7a0a3c02d1ac1 0x88c0af89e90dfe))))) (q (q (q (q (w 0x5be11081bd0366 0x303a0c4cc0d14b1 0xcec73e42638aa2 0x367c27987a485e3) (w 0xcec28d83d885eb 0xe062528dc486a3 0x8442fe81db1c75 0x19fc3328aab0a9e)) (q (w 0x15fc2ad85a0870f 0x101e4c08426880b 0xd444b48a59070d 0x131425a87370a36) (w 0xe1e2e882f10982 0x19fc2fb854f12d1 0x1744178838708ae 0x1ffc62987ae870f))) (q (q (w 0x314c405441390da 0x712219c8890f76 0x257460941c5805e 0x117e15b8c5088af) (w 0x11de1108a110445 0x12860a688df1b51 0x86202dc1f100b5 0x76c641421983ca)) (q (w 0x131654885d7057a 0x14421eac3d51c4d 0x131c1108c6d03d2 0x223460c44c78462) (w 0x85c0a144cb81fe 0x85e0ed80e48287 0x1336002800d01d1 0x27e1ff809f0d49)))) (q (q (q (w 0x102620480910d49 0x2b8a267c58714ed 0x84454944f38bae 0x15fc66244ff961a) (w 0x3cc048814c8a6b 0x48c0fa4091817a 0x7d60068d28817b 0x160c2ad820f1c49)) (q (w 0x175e5ff88388b9b 0x2982305c25d1aa9 0x18ee6ae85c3130a 0x7bc63f8a37001d) (w 0x193e2e0864e8ccb 0x1392337c1bf0a7d 0x16a352c121024a 0x136426e8c9d0e22))) (q (q (w 0x1b460e18ad880b7 0x25fc1408c75084d 0x8e42ce46f78c5e 0x14f445346ff8aa2) (w 0x334a380c35506b6 0x3fc4ab470f8aa2 0x2e64701471184a2 0x17dc26285fc8e3f)) (q (w 0x622262c551175e 0x131427a818989f2 0x93e1278bb2898b 0x30ea27ac3e70905) (w 0x11ac701472993ea 0x2469844c5898a 0x7a42b447ed801e 0x8cc2ca48258fda)))))) (q (q (q (q (q (w 0x223615d8cb88b2b 0x2296080896b0fd5 0x1fe2466c5451bf1 0x3bba482c763018e) (w 0x341c9490792ce 0x256e48688609213 0x2586586852107b1 0x15144b1cdf915c1)) (q (w 0x26162c38baa92f7 0x270c56d8bb10a21 0x44476749b18aa2 0x2b8c279896093bb) (w 0x25861198cc489e7 0x26c46c289e98b0e 0x256e2c7895a93eb 0x256e4ad857b0de1))) (q (q (w 0x20ec41087270f25 0x39d4250881e9407 0x15ec4868cb28943 0x15b41d5805c941f) (w 0x184c2a7898e8757 0xe8c3594a118bee 0x4dc1f280510b1e 0xb34597848110f6)) (q (w 0x21cc23c8df3085a 0x2564345881b0f1a 0x13b41b58cf31b06 0x1a7c32986e709de) (w 0x21c418e86970d32 0xb84181849712d2 0xacc30d8bcf0c26 0x17dc2fd854f0522)))) (q (q (q (w 0x161c43b88751096 0x363a1b5cd131b0a 0x8cc62b43a3996e 0x344c1d18d848b1f) (w 0x20d41b585d10a1e 0x10ac277436b93ea 0x133c644881b0792 0x21c4497820f0606)) (q (w 0xe1c6a3861b10de 0x153c50882e1092e 0x270c2e88c9b15ca 0x212c2878bb10cda) (w 0x363c2bd836b10ea 0x8e4643436b93ea 0xdac1d18d850aa2 0x18a21b5c9f51b1e))) (q (q (w 0x10ae15883878366 0x14e22fdc1f10491 0x1ffa29ccae106ee 0x30c06987691a5e) (w 0x20d230dc8750176 0x110c59c46b39c32 0x28d40db800e93eb 0x103402d80571aca)) (q (w 0x7c426c850b183a 0xe3435b81e280b7 0x120c0fe80510736 0x1b5c16782cb1dea) (w 0x16bc38587090c66 0x9443ff40518222 0x284625286708d6f 0x2bca50dcbcd0449))))) (q (q (q (q (w 0x23a453d4a378ba2 0x23a63508663063a 0x29a529c1f10add 0x18411080c30452) (w 0xacc4e481bf0ed2 0x29e14887af055a 0x152c1bd82830bf9 0x29b60f48e2294ab)) (q (w 0x278c0d9805500f9 0x1d5c0618b3c94e7 0x1d5e0c281830e62 0x17f253bc1011789) (w 0x332a567c28d176a 0x13bc44145998b32 0x14cc5a4866895b3 0x7c46ed8221128a))) (q (q (w 0x2bce180866895c3 0x15ba05cc4190171 0x222c2bf81e515c2 0x106643689db0b22) (w 0x2c2a57cc2fd05b9 0x19a44e1870f086a 0x3152585cd430ba2 0x2c760f282fb045e)) (q (w 0x19a2592c03106c5 0xaf42fe4b3985f6 0x2d7e54e858e9693 0x9fc03081af0545) (w 0xa8e32c896f02a2 0x2da60db8e771289 0x71611181c50441 0x26ae2c0838f1355)))) (q (q (q (w 0x28925b7c07b0f61 0x151c6414b8383e2 0x372a260c9690982 0x2b8a4b4c0271706) (w 0x223c2a2884f172e 0x17d45cd8b46972f 0x328a5a3c88f109e 0x25a45cb8b470bbe)) (q (w 0x356c30245df911e 0x1a644b7899704f6 0x20dc4c583210d2e 0x168c0d78229047a) (w 0x15bc2bb88010a76 0x1c525a3c02703e2 0x31541708b391316 0x213c01385410b2e))) (q (q (w 0x2d1a38ac5770bc6 0x32725a3c84f0a72 0xd5c3c78a1f023e 0x265c30282e105f2) (w 0x20dc4c583210d32 0x15dc2f18229047a 0x2e5e01381f10ade 0x2e5c4a28715168d)) (q (w 0x178c01381f10ade 0x16746e78c668e2b 0x224438a8dca968f 0x177e4b485df1a72) (w 0x276a38ac1f11bd1 0x2b8428745df8bbe 0x177e01385df0a22 0x166c114854111dd))))))) (q (q (q (q (q (q (w 0x47c24a48ef8b42 0xdc61b8869a92d3 0x198c4a6892d16dd 0x13c42e086eb08ea) (w 0x223c4418cef11ee 0x113a23ac0610ed6 0xf2423a8c830a02 0x213c11280550b46)) (q (w 0xad41488a91110e 0x91419481d503be 0x177c400866905fe 0x213c2c742b5804e) (w 0xad615a802705fe 0x113e62a81f11b95 0x11d6013884f1bb6 0x2b8653a88d50e1d))) (q (q (w 0xa444418b2d1615 0x15446c684c515c2 0x131641b8887109e 0x53c0a880cf01f5) (w 0x1d1407782a281f7 0x21b407d806b00da 0x1f6444084e10f62 0x127c25484490d5e)) (q (w 0x221427784f1095a 0x3ee32c884d0fae 0x14341a982d10fe1 0x168c1b2855308ee) (w 0x1ec40808b0e8547 0x137443687451102 0x3ec44183dd09b2 0x200442782a30792)))) (q (q (q (w 0xc143c785df110e 0x196444780271bb6 0xc7434f86e70d2e 0xad441b82e11316) (w 0x177c2628a2d171e 0x3ee15a82e1004e 0x2d9c1e48b0715b1 0x3ec24b86110b42)) (q (w 0x262c18e869f0dce 0x177c443884f098a 0x376c17082b5106e 0xdc418e40fb804e) (w 0x1834447898b0b3a 0x376c07d85c10ba2 0x177c23a82e10cd2 0x163a07dc2b5106e))) (q (q (w 0x213c07d82a38606 0x2b41fc40fb804e 0x11da15ac40f091a 0x266c59c85490e2a) (w 0x15742404305804e 0x2edc0e243718c12 0x222c0f8830501f6 0xf760138af31b92)) (q (w 0xf742858a6d0625 0x9c07d85df15e6 0xc166e4888b060a 0x7c418282390cd5) (w 0xc160138dc91116 0xc14013884f089d 0x1a9c5a343059bb6 0x3ec1828abf07bb))))) (q (q (q (q (w 0x113e0138ddb109e 0x7d459a812100f9 0xc1460844758446 0x135c24a448d9bb6) (w 0x16d42468cbb09ca 0x248c51189df00ae 0x168c1d984751596 0xbc227859d1aa2)) (q (w 0xf740f882210446 0x213c2ef80fb060a 0x2c92013c0271bb6 0x34044e28225150a) (w 0xc0462840fb98a2 0x20341f38d36860b 0x113e40788030ffe 0x122c6bb85e51875))) (q (q (w 0x25fc36c868901a6 0x11d61f386d50e0e 0xb32246c91d1071 0x13161778c1f187a) (w 0x135e21b843b0d5d 0x154e34b87131531 0x10fc278899317fd 0xf4e1e982268bbf)) (q (w 0x641008273140d 0xc8404880f3039a 0x1f62100c15101ea 0xc72139c3cf07a2) (w 0x236418e42018402 0x30542868a7c8bcb 0x7bc0f88b89037e 0x19a61f38ad68c23)))) (q (q (q (w 0x19ae46784a50f31 0x1a9e41682991029 0x1c563df8ab3101d 0x207a3ebc1010f31) (w 0x161c4f0448d891a 0x2e1453b4801834e 0x36c44af8ea2910f 0x8e44a248d984a2)) (q (w 0xee0e6803a923b 0x8bc0f282fb1b79 0x25e46bb498b97a2 0x266e0638979884a) (w 0x2fac1b549df8886 0x35dc4ba8ba0940f 0x2a661f0848294ef 0x109421383fd07d9))) (q (q (w 0x2afe1e2842487fb 0x24de22c81dd126d 0x7c411181d31225 0x21e06d808695af) (w 0x302a094c0ab0251 0x15c68b4ad9852e 0x2bce3628b3295c3 0x2c1e069840717cd)) (q (w 0x1c8218cc8d50631 0x3b441108b0b8466 0x256e4ad86ac964b 0x67c2918c9f0de1) (w 0x275c70a46f1866e 0x9740ce82870de2 0x2cb638385aa8de3 0x37b40a382391c55)))))) (q (q (q (q (q (w 0x1bc614289e70de2 0x135a59cc53f1b1d 0x175c41b4b478c56 0x2c925b7c8430baf) (w 0xa144f38b8583de 0x363a142c2870de2 0x15446b94287944a 0x27c46c746f18562)) (q (w 0x3b8c27c83de971f 0x13e61a5834f0cfe 0x1f9c2d084fd0315 0xa0c5e88c5f0466) (w 0x13e45c2813f0a62 0x97c37881ef01fa 0x3f6008828504ba 0x324c16e8bb702dd))) (q (q (w 0x3f4091801103d6 0x97c378872082df 0x279c1598d028317 0x7ac671816e84bb) (w 0x138c26e825d0316 0x1c8207ec0fd0246 0x262c17f89a11476 0x7ae68f8d3c82df)) (q (w 0x26b4168823d1da2 0x141c52988b485a3 0x17ac389872d0b56 0x147c29d844d1162) (w 0x34cc460875d0a3a 0x1c8445c8d471b4a 0xa4414182ab0552 0x262c12f824b05a2)))) (q (q (q (w 0x30fc0c542d182de 0x5bc16885e3055a 0x6cc6e8416f9316 0x36dc61f818b9346) (w 0xb460b785e3055a 0x62e0b7818b0511 0x355c75d821b0aad 0x7d227cc1a9014a)) (q (w 0x6640f782df047a 0x2c44145828909f2 0x147c6cc89a310b2 0x5bc0c58d670a42) (w 0x8f468f418b85a2 0x32e419182d885a3 0xb44154898b18a2 0x37420b7c16f0316))) (q (q (w 0x137c01f418b99ee 0xa442e08be089f3 0xaac27c8cef0316 0x186424b85db0316) (w 0x62e4d08a3b0c2a 0x13542db84850e6d 0x6cc1548628890b 0x24340fb44d5846a)) (q (w 0xaa402a82210c52 0x3742283c2350366 0xb44191cc510646 0x62c18485070612) (w 0xbc4314418b82de 0x8d40d982a901ca 0x147c184860d0646 0x147c51d84668647))))) (q (q (q (q (w 0x161c0c5816f0646 0x379c268418b8316 0x186420b863d0f02 0x8bc18485870c2a) (w 0x119e0c588bd10ce 0x14c671c83230a0d 0x119c2988a3b1a65 0x2dea0c5c16f0316)) (q (w 0x1de46408e5911f2 0x13843e084df111e 0x25dc3a98181113e 0x13843e084af01fe) (w 0x28fa233c89f10fa 0x1d4c3bc8c81079a 0x119c3ce817b02ee 0x137c3e0887d111e))) (q (q (w 0x21f2233c89f09c2 0x1f04088853192ee 0x12740bd81670ea6 0x234c0b7882d08ce) (w 0x127429845578316 0x119c2ab879d0212 0x5bc416818b11a6 0x10b446845318ea6)) (q (w 0x1c9437083e70b82 0x223c6778e5108d2 0x14c43e084e302da 0x1e741778467093a) (w 0x234c0b7882d0aae 0x23c43e45318316 0x127429881710f82 0x119c2ab879d0212)))) (q (q (q (w 0x5bc416818b11a6 0x4444bb8d8488cf 0x18a2298c01718b2 0x6cc15480e51b7e) (w 0xb4462842a9846a 0x1dc2168c5310476 0x36142c88b811c2e 0x1274168853189c6)) (q (w 0xb461548c4f0fea 0x23a2abc4e310d9 0x62c16845ab8222 0x6fc76942d182de) (w 0x20a4378c1e90442 0xb44117881b0b22 0x834691472582de 0x56c3c0ca1b0446))) (q (q (w 0x1e023f3c22f0356 0x34ea3c0c22f0356 0x272c4e78859837e 0x16846e38d8e9183) (w 0x13bc1c183c9080a 0x19644db86e115d2 0x18446089210cb6 0x10163c087e7045e)) (q (w 0x1b8427883c91491 0x19641488e5311d6 0x38fc18381770cba 0x5bc202849d13de) (w 0x1f9c11784670316 0x1c943c0806108f2 0x7a478542d185a2 0x101611781bf0442))))))))) (q (q (q (q (q (q (q (q (w 0x10162028ed31d39 0xaa4194821513c1 0x1c96117816f0316 0x30c0bd8b3d0e9d) (w 0x164c3b987bb1d2e 0x1e0627686eb0cc6 0x27d23f3ccbd13c1 0x382c3b480731636)) (q (w 0xaac5f087810b82 0x1f9c39282910506 0x10f427686e10d8a 0x137c270822f0552) (w 0x5bc0c58467080a 0xa0e20284df13b6 0x1b944758b050bdd 0xa441558c8109da))) (q (q (w 0x371c0df89d70c52 0xa0e11784670506 0x178424a834d0729 0x98414785bb014a) (w 0x2ee4278439587ee 0x15042f788eb0dca 0x18a41488031138e 0x131a1fbc1bf13ae)) (q (w 0x5ec64a84df072a 0x125c1fb81a500fa 0x7a44eb80551b8e 0x286c117822102b6) (w 0xaac64081ab037e 0x6fc4eb822f0c52 0xaac7698d8e8557 0x119c168818b0506)))) (q (q (q (w 0x22c5d48b8e8507 0x28d410a8b670b42 0x27dc1058221037e 0x1f0a141c283045e) (w 0xaae417879f1c62 0x8bc5ca88591d49 0xe0c1c042838506 0xe062b7856d03c2)) (q (w 0xa0c42b84d51b49 0xfde21e8b7a872b 0xa0c156825d1ba1 0x37b40bd8a7284bb) (w 0x8d428383230622 0xab461f8dd11476 0x3922202c4e30bc6 0x10140c582d10552))) (q (q (w 0xe54141816f09be 0x37441938c5085a3 0x62c1548b81064f 0xb441ca828302de) (w 0x540bb80e88317 0xc446f6828d02c2 0x278c28384d50646 0x97451d82350366)) (q (w 0xa0c168818b055a 0x119415e416182de 0x16242e98ac71a5a 0x176427f416f834e) (w 0x75465c418b8356 0xa0e0dd8d4684bb 0x31b40028c4518f1 0xf6423842a9837e))))) (q (q (q (q (w 0x328c549841513da 0x1092168cd1f1a5a 0xe5621f8311818e 0xa2c5e881b30e41) (w 0x3aa46284405851a 0x119e0308e36882b 0x1182263c78d0b42 0x13f40b045078aa2)) (q (w 0x1766747865a8b13 0x16842bb81831cae 0x1ebc43f84a50b12 0x1364437881b09ba) (w 0x5fc3c684db10da 0x130430c458982c2 0x2a4418488010b0e 0x58443a884b0b12))) (q (q (w 0x1c9626a8d848b13 0x162611e884b0b12 0xa240d981bd1a95 0x279c5e88405050a) (w 0xa141464405855a 0x1c944c58588850b 0x8342d0428d9096 0x1c960178e628b13)) (q (w 0x9743c0cd471349 0x75412f8a6b0416 0x1df450887c28f3f 0x1a6432c814f0f66) (w 0x284432d47e78d2e 0x1e1c41c8847029e 0x1f9e3f3831d0f52 0x66c0cf833914f9)))) (q (q (q (w 0x230648c88e310b3 0xa2c147879f1791 0xb546b5479f84be 0x238e25d8b8685ab) (w 0x168a1bdc1c106f5 0xa1414448f9847e 0x16602c88c0850b 0x32e2460c51f1cf5)) (q (w 0x36c70747818f02 0x26960918eb69347 0xdaa4e3c5d10b6d 0x13e4242436b9522) (w 0x7d600881f4890b 0x62a4adc00b12b5 0x6a438f418b919a 0x13ce46684f28e3f))) (q (q (w 0xc624f1c8cd16bd 0xbfc19143199a3e 0x279e4d08cb28647 0x37ea15bc2b713fd) (w 0x6a412749ff926e 0x93e6fc85388353 0x19ca0d6c1ad0fd9 0x2bc6f141938326)) (q (w 0x14e614d89de815f 0x5ba339ca91140d 0xcc404f416f919a 0x19960918664813f) (w 0xada3f6c01112b5 0x1e433242b7834e 0x256e11a8a728ccb 0x2f9a46ec8dd029d)))))) (q (q (q (q (q (w 0x11824efc113008e 0x5bc6324a078a8a 0x14320b7ccc51526 0x58c1874a3b8a9a) (w 0x292659d8422947f 0xb6c52582b50b75 0x10f45f042b585fe 0x29ce1818d469497)) (q (w 0x326a563c1271dc1 0x29cc1a98617076a 0xed62e8854d0a96 0x2db2517ca2f0f49) (w 0x24c3134b1b8452 0x2d7e08487928c4f 0x31625b6c4d902c1 0x8f42d0857f09aa))) (q (q (w 0x5840b984fd0f5a 0xa340b08173139a 0x5fc3ab878e939b 0x36023abcb1509b6) (w 0x36fc26a84db1702 0x8bc378478f82c2 0x1dcc4dc88c48de3 0x23243cb8899118e)) (q (w 0x135419349b993b6 0x1e3c4dc81bf13ae 0x27340bf818316da 0xa342c984db1702) (w 0x3c4c461432782c2 0xc9c117898b0de2 0xa3427e85910b26 0xc942ed432782c2)))) (q (q (q (w 0xc9c51684590af6 0x13560b084fd09ee 0x116449b82411c75 0x136c5b684d50bb7) (w 0x58427b897d09fa 0x171c6e844d5864e 0x179c148854119ee 0x23ac527844314c2)) (q (w 0x1db22e3c28d0cba 0x60c0a887570186 0x184c19186168de3 0xa3437885c70b82) (w 0x13f44e6818316da 0xc9c0b084f712fa 0x136c146890109aa 0x13543d184d502c2))) (q (q (w 0xf144c14323851a 0x136c3a284430186 0x4040c1872f0ea6 0x1ac3a3817f0e62) (w 0x2db44e6828d0646 0x3162146c161030a 0x3a191c01700d6 0xa22193cd1b1a3a)) (q (w 0x178c61f8e611a92 0x1f0a26ac28d055a 0x8a412b45c79dee 0x1016202828c8de3) (w 0x2c4a3a2ca9d140d 0x168428183d90ba6 0x30fc13584d5042a 0x10144d681610bc6))))) (q (q (q (q (w 0x9ae14682ad047a 0x9ac14584db01d1 0x256c03e8011001a 0x5840c1818502e6) (w 0x15a414682ad1a4a 0xa3411e89f70416 0xab6466874484d7 0x58467585030b45)) (q (w 0x13520b0c28d047a 0x9ac14681610aa2 0x1f5a135c7a502c3 0xa36785808f0b22) (w 0xeba202c101011d 0x33641a9832703d2 0x34744668b630a16 0x2b5a26ac5d309be))) (q (q (w 0x327439085039446 0x2b2c1ab85b30602 0x164c26a87971d92 0x2b222d9c4df1a3a) (w 0xc041f987211af2 0x7c4565835714d6 0x1d162c987971d92 0x142c217866f07e5)) (q (w 0x34742d98745150e 0x323c4da45b389be 0x1634478819d03e6 0xfd421783ef0b72) (w 0xfbe1788a870a16 0x17ea1fac5031939 0x6bc14c892712ea 0x884125880b107e)))) (q (q (q (w 0x7c4565825f15f2 0x3e408887971d92 0x282411c808f080a 0x12746d68593114e) (w 0x28b4769842f9192 0xfbc4638899114e 0x13e426d84df05e2 0x390a281c59309c6)) (q (w 0x16c457780311956 0xf5c2a08cfd00fa 0x321c49483c90756 0x17541938239126e) (w 0x137c68e84e30af6 0x217426d88a70b82 0x229c42e8ed3085e 0x136c26f88c71132))) (q (q (w 0x10be281859309c6 0x140e65b8cdb064d 0x137c217858d8a16 0xfbe26a83ee885f) (w 0x32dc2148a75064d 0x31ca214c4df0b6e 0x15442fc859d0ace 0x345c2b844d58472)) (q (w 0x7a449582330b42 0x135419345b98afe 0x10bc26f85b90852 0x3e408885b28853) (w 0x232424e808f080a 0x226445384290ba2 0x136c26f842f07de 0xfbe2c984e31412))))))) (q (q (q (q (q (q (w 0x444414830118ad 0x2184785808f051a 0x1e62146c2330b22 0xa34710849f0c7a) (w 0x16444308f0b0466 0x3ae41a9428d9d4a 0x344402a85851246 0x1674261835f06c2)) (q (w 0x152411c89c5036e 0xd8624f840486bf 0x2184146835f0ee1 0x16441f78d8f116a) (w 0x138c50484db09be 0x363c1af8d8487df 0xd7e1f7884b10ea 0x18642d084671469))) (q (q (w 0x212c31e85870f1a 0x162411144058466 0x248427780610792 0x10a6119865b0dc6) (w 0x15741678aad0c05 0x3bd457483e10ac6 0x10a434689b7132e 0x131a214c49d0222)) (q (w 0x315c1118301042a 0x10be119884b03ca 0x2ff421784291035 0x13e443c835f080a) (w 0x137c43784e31412 0xd7e26d83ef10e2 0xb840f081690599 0x4442bd86190ae2)))) (q (q (q (w 0xba4783892082d3 0x248424e8952880b 0xf24570816910fe 0x5a6030887110de) (w 0x1c82214c92110dd 0x170419485bb03be 0x3bd430182e107c2 0x196c4db8997032e)) (q (w 0x168c2d085770852 0x12742028835047a 0x16e443a887110de 0x21fc49b8326832f) (w 0x16e40308169032e 0xd241e580ae82d3 0x11840cc85e118c6 0x6dc0ea81b50896))) (q (q (w 0x321c0f985670366 0x33f411182250b3a 0x16e442583270472 0xfbc1af881b02d2) (w 0x138c26d84f91412 0x12744a340af89be 0x321c2bb83c910fe 0x11dc170859d0b46)) (q (w 0x8e4746891d1aa2 0x16e405781f1064e 0x21c426f886f1096 0x2be1af84db07de) (w 0xeac2d08e2d0b35 0x200a0b4c3af0afa 0x204a0cbc76d0182 0x22bc469877b1416))))) (q (q (q (q (w 0x1d84152882c86bf 0x15246fb853a8757 0x21bc088881a87df 0x7a40e244058f5e) (w 0x362c739814e8853 0x74e0e98ad4885f 0x79e50981e7044d 0x119e003800d00f9)) (q (w 0x35f2261ccf11141 0x28bc3e044c781ba 0x13e635387f689ab 0xf7a0b4c1691dd5) (w 0x168c2c283d706ee 0x2b922b8c3350b3a 0x2e822c4c2e3042a 0x8dc65445b38532))) (q (q (w 0x168c2b384768d4f 0x159c28447458b42 0xcec0d98ed10c52 0x7742cd45098472) (w 0x340465046298b42 0x1d5e11a81a70a1a 0x2d823c7c0611259 0xbe441747a381f2)) (q (w 0x21ba3ebc9d10f0a 0x8e458548619a2a 0x15b44608574916b 0x120c4ae82ce9203) (w 0x26324a3c3e704a2 0x141428785af0496 0x34c3dd495b8b4a 0x58401349759016)))) (q (q (q (w 0x29642fe40418082 0x160c4f88c9a9317 0x142c56d89009373 0x19f611c867c939b) (w 0x274605680ab1279 0x182413882050c49 0x81618f831d0396 0xb2402681fb0325)) (q (w 0xa943e0404d8596 0x8e41c341938eb2 0x18961f387d0870f 0x1eea369c6d31641) (w 0x1f3e44c87970f9e 0x2c541f383c310f5 0x1964080847f0902 0x16443cc447f92b2))) (q (q (w 0xb7409482d893ef 0x4046d387848253 0x29d2503cd89103e 0x27dc3c64a2f8ba2) (w 0x2c440468dcc955b 0x7ec266824b124a 0x2a2c593831f0c46 0x219c44f879d05ce)) (q (w 0x18c448383ab1176 0x196434b865b0d1a 0xa44503804114f6 0xa94150829d052e) (w 0x24f445b892495ab 0xa240748c15011a 0x7ec266824b1622 0x2a2c593831f0c46)))))) (q (q (q (q (q (w 0x196c346863105ce 0x10453d86590d2e 0x3a60c4866c811b 0x13dc4be88191056) (w 0x1e2c074879a8313 0x13dc4be8189011a 0xa8414e8297140e 0x137426d84d915aa)) (q (w 0x28dc407408d8522 0x162418782e281d3 0x2b54074808d113a 0x136c27b8291052e) (w 0x20b2046c4dd09b2 0x1704530879d0e4e 0xb844e9861705c6 0x23ac27b808d063a))) (q (q (w 0x29ec32c86970cba 0x136450384db0082 0xdac43e408d89ba 0x120c2138435077e) (w 0x3a61f38bff1aba 0x226418f86f11005 0x164c1738291052e 0x21bc3c8881f091a)) (q (w 0x26dc061808d01d2 0x1a5c32e897f0cb6 0x136c0208a7b0cb2 0x23626e84d9140e) (w 0x196c4db80c301d1 0x10453d865d12fe 0x142c0b4418989b6 0x624421883f0c6a)))) (q (q (q (w 0x13dc4be808d1072 0x23626e84d9140e 0x16e42bd830f0c31 0x1da42c887750513) (w 0x23626c84f7011a 0x14446c78cdb0ee1 0x186414ec5910af6 0x37d43ff448d89ee)) (q (w 0x15ec3948cc11b1e 0x1234437887b1b0a 0x170426d804109b2 0x123627b86190c2e) (w 0x13363c682e71069 0x1364503848d053a 0xa7626e84f70c32 0x206c2c8857b1051))) (q (q (w 0x161c27b8619053a 0x299a14ec4f70c32 0x34406580490ac6 0x10bc16684830736) (w 0x1a2c4ac847f0942 0xf9c3c687d30cb2 0x5a2024c86f10f6 0x10be4be8d8f0a1e)) (q (w 0x95c70c846b1945 0x10bc18f82910452 0x1e3402486970e4e 0x281c26d804109ee) (w 0xc3a024c4dd09b2 0x1bdc347447f8b72 0x12360698a3904a2 0x6fc08280db18d9))))) (q (q (q (q (w 0x17cc1f3848d101a 0x10bc23f85111e16 0x1242c882e10082 0x136450384db09ee) (w 0xa74170808d09ba 0x164423f88288093 0xa7426c80491036 0x12423f86348093)) (q (w 0x88a024c4d9053a 0x3ec2d1408d80c2 0x363c2a487170472 0x18642bd80fb834e) (w 0x13dc4be81a7061e 0x161c71d429d89b6 0x136426d84f712fa 0x3ba223fc29d0092))) (q (q (w 0x27841ec89d71a46 0x2b9457e8a570b42 0x12414e847f0c32 0x273a024c4f712fa) (w 0x13dc26c84dd0512 0x110c2a940498092 0x15ec5f983268513 0x28244e789cb1c5e)) (q (w 0xa7602484dd09b2 0x15ec57e83d90bb5 0x13dc4be84d909b6 0x12361ec862888ff) (w 0x5840c182111a15 0x168a2b1c4f70c32 0xca427e85db83be 0x13642e885631c76)))) (q (q (q (w 0x13dc024897d09b6 0x25f42b18e3b046a 0x136c2e884f709b2 0x123471d45638092) (w 0x17542b183090c1a 0x3ba426c84db12fa 0x158e27b804902c2 0x584225850b0ead)) (q (w 0x188c23f850c8c47 0x38ec0b0844b1dd2 0x136c26c85631786 0x11fe27b804912fa) (w 0x2a44388829b10f9 0x206c43d87ff0ed2 0x58426d80410f1a 0x158e23f829d0092))) (q (q (w 0x1a346bb8b011471 0x188e32e862f0cb6 0x188c4018d5d1021 0x18a632e897f02c2) (w 0x36bc1aa8549163d 0x110c14d87151d7e 0x18a444e880f11a2 0x2a8432e862f12fe)) (q (w 0xf040a9471582c2 0x18a423a85390906 0x1e6c3ce878307ce 0x54e0b087150f22) (w 0x1d7c3bb86230941 0xa74503804102a6 0x58417a84d908fe 0x60c2b184db09ba)))))))) (q (q (q (q (q (q (q (w 0x22920a9c0491522 0xf9c4798ab30782 0x20ac3c28ce50fee 0x2a440a98761103e) (w 0x281c0b084db0082 0x136423f84dd053a 0x8d402481830ac6 0x60c02441538092)) (q (w 0xf042c885628783 0x109c1ad88c288eb 0xf9c32e897f0dee 0x232c44d8bc504a2) (w 0xa7450384750eea 0x58417a804109b2 0x158c26d84dd0092 0x11d623f85110782))) (q (q (w 0x200c3c186d3089d 0x136c02084750ebe 0xa74503804902c2 0xf0423f84dd09b2) (w 0xe0c5cf8326889f 0xf9c32d89b70906 0x203c40187831642 0x28ac61d44758ebe)) (q (w 0x18a6382868d1472 0x22e2369c57b0c31 0x196c31486d30612 0x18642c183268def) (w 0x1bdc44e8a3905c2 0x10427b844f08ea 0x1a340a9847f140e 0x58417a84a10cb6)))) (q (q (q (w 0x12414e83c109b6 0x20a2227c4dd09b2 0xe0c1c48c4f173e 0x1e143fb83e7114a) (w 0x13dc227881f1056 0x136423f829d0082 0x136c024816102a6 0x3c2a024c3c10ac6)) (q (w 0x10426c85f301d2 0x25fc32d89b709b6 0x142445c41538cba 0x392214ec97d02d2) (w 0x3a41c4c1690a12 0x1044be84d9053a 0x25fc32d89b709b6 0x12427b8bad0cba))) (q (q (w 0x200c074880e853b 0x136c02084d9053a 0x19744bf865b136e 0x2eb41c440e982a6) (w 0x3a408888031e16 0x136402484f712fa 0x2cf40be874681d3 0x137426c84050222)) (q (w 0x3a6074814d0092 0x109a0a9c8df0ed9 0x25fc241817d877e 0x54c32d865d136e) (w 0x1db43bb811107ce 0x10426c80e90ed2 0x256c0b440e989b6 0x25f438485910eea))))) (q (q (q (q (w 0xefc60041538ed2 0x187436d84b30806 0x120c77a83850716 0xf9c0a986cb0dae) (w 0x1d6c3b287770222 0x30c06587690eda 0x3a405d82f501a2 0x137427b84e70bfe)) (q (w 0x10426c80490256 0x142419340e989b6 0x25f44e78169130a 0x13dc26c80e90f4a) (w 0x24da074c04909ba 0x28b42ea816906a2 0x3ec27b897d09b2 0x54e27b897d09b6))) (q (q (w 0x54e0a989851c75 0x25f426c84db01d2 0x6a2074c04909ee 0x54a0d4c57b15fa) (w 0x12427b897d09b2 0x18a4341415389b6 0x1db43bb81111aee 0xf1429c889e853b)) (q (w 0x9444ab8c0b0222 0x2f54170861886a3 0x210c2f981110af6 0x13dc26c8351113a) (w 0x10140c4887a86a3 0x13dc14e835110de 0x10461b8153142e 0x137426c80e909b6)))) (q (q (q (w 0x273c0e486248313 0x1ecc3ac87bf0f82 0x3a427b84d90312 0x54c26e84db0082) (w 0xaf20c4c04902fe 0x1b4a14ec2770166 0xa5c41c435189ee 0x25ec6c743858eda)) (q (w 0x54c26d83510a22 0x153c4c543518312 0xa741a88341068e 0x5fc07484f712fa) (w 0x13ca1a8c1890092 0x10bc1ea88cd14b2 0x25f426c83510c1a 0xd460c4815309ee))) (q (q (w 0xd4414e8d2d085d 0x1240c4817f09ee 0x3a626c80e902a6 0xf542bd8beb09e5) (w 0x25f476485911052 0x3a440d881909ee 0x16442c6882882a7 0xd6c413881b09b2)) (q (w 0x2cec5ff84251056 0x54c672882d0756 0x207c02084f7102a 0x3a46d5881b09b2) (w 0x1240bf84dd09b6 0x1dc2024c04902f2 0x54e19380e98b22 0x386c16c41899b0a)))))) (q (q (q (q (q (w 0x25f466e87211972 0x8e418d429d858a 0x1374217829d01f6 0x13dc4be84d909b6) (w 0x23fc3b643518092 0xe264408839113e 0x13640d4833b1dd5 0xd444be84db01f6)) (q (w 0x12426c84f7053a 0x161424641a989ba 0x25f40d4834d0686 0x136427b8049053a) (w 0x1fac40641a989ba 0x6a214ecd6f0f32 0x12627b80491a86 0x6a63e084430eb1))) (q (q (w 0x13c21a8c2b31bad 0x19744bf84250772 0x15ba1e0c6590dc2 0xf562ce85a10b32) (w 0x15d2201cd7d1bdd 0x10be0f8833b066e 0x8f4549444f8bf6 0x25bc5f2842288eb)) (q (w 0xecc549447f8d8a 0x132c410448d998a 0x12863c987b51076 0x45e517867f022d) (w 0x1022265c8cd1b7d 0x248c56544f386de 0x14e655484d689ef 0x3baa08bc589022d)))) (q (q (q (w 0xd4a2b1c57b16a2 0x89220fc41f19ae 0x44424145839a46 0x1ef453d87748b0b) (w 0xbe43cb45999116 0x16a4442460d9192 0x14642898895116e 0x146621e84208a27)) (q (w 0x1f022d4c6a10bf5 0x234444f877914e2 0x235c46f4629911e 0x1c67f46d39742) (w 0x1f0c7328a7a8db7 0x8a470046f78ef6 0x35fa384c321063a 0x2a43cf47158a12))) (q (q (w 0x97c53e81a1015a 0x1b143508600815b 0x36c36d41a18d9a 0x1b6e4a78ba08c03) (w 0x1ca66a48d471895 0x1d5e2a88bed0bf9 0x34f23adce5f114d 0x8f45144325864a)) (q (w 0x7944f181c48eef 0x5dc094478b834e 0x15a43c589f302da 0x319c0f28bd105f6) (w 0x4a42b4478b82c2 0x5dc0b681e505f6 0x13bc454412988f2 0x168424083c90aba))))) (q (q (q (q (w 0x182474d85770202 0x19644db89970dc2 0x11e42ff89ef0cb6 0x1e6c58a8e9a8f37) (w 0x26b403082e11ac6 0x366c73781df19fa 0x1e2c0b681770252 0xb04094c5ff08f2)) (q (w 0xbf44d681df02c2 0xbf62ff84790f16 0x61a3cdc44d17ed 0x10c2094c12905fa) (w 0x17fc737832502ae 0x4a668f81291b1e 0x7144d681e508bd 0x4a465a8545064a))) (q (q (w 0x11e43c58d1f02c2 0x77c6cd41298bfe 0xbf62ff84790f16 0x7944f9854508ed) (w 0x4a40c0816105fa 0x4a62ff84790f16 0x26b41928e6f1b1d 0x4a668f85ff0252)) (q (w 0x261a17ec5451b1d 0x1e2e0608bc50536 0x2b2a3dfc11f1605 0x2c24619480f97b2) (w 0x8f4094482b844a 0xcc01689128253 0x221614d827e9087 0x78c2bc86770df9)))) (q (q (q (w 0x7fc021805f0abe 0x194c4cb81370c12 0x88c114831f0d32 0x110c188404383c2) (w 0x283a0ffc3c500bf 0x279c2d0431187b6 0x76465f455f96ce 0xacc1454579834e)) (q (w 0xf562bf83d48dfb 0x17cc2c981e9118a 0x222e119887b90f6 0x336c48e85491a7d) (w 0x222c11c88b89137 0x22761dc890a9117 0x17cc766889b1171 0x93a2f9c88b10f6))) (q (q (w 0x226a43dc4ff0a8a 0x364614488b8472 0x1be62a286f8914b 0x1162453c41b0285) (w 0x22de17083118622 0x1b9c253827309e1 0x2e8c174869f12da 0x22e61078d7884e7)) (q (w 0x11da1fec6c307f9 0x8cc62e48c58b2e 0x6fc1108161123a 0x359c45c82d89193) (w 0x232245cc1bf0442 0x156c62e48c983e2 0x31cc0df822102c2 0x1f344e480571ace))))))) (w 0x55b82c2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,125355869667463),(7,125355869667467),(9,125355869667475),(11,94569275457552),(16,2535548817783202240660741470543901),(19,14362787926),(20,156547503123621811077211596800599509188642),(27,14564114486),(29,9740205157030922625030),(31,133605495619799),(32,14362820694),(33,2880411676536050743374906812219409),(36,2072801),(38,6368939089060312379133258705018920),(40,2332739577330310856690096788619295),(42,11812520075),(44,8965964399369407094918),(45,8966176092744169824443),(46,1062978719844090060),(47,12618117929805699014681),(56,15839289423),(57,1135043461780512846),(67,824242854582894678),(70,11812552719),(71,3579082731498452017178),(72,86448526675474818955157523),(77,846853145309220565352855535686),(79,2028471242300489109506482273075206),(80,139104597401693),(83,616563961856321681208038318158),(86,8966135553199758074039),(87,1990871),(89,139100704678057),(92,121506505072786),(94,1058448728715944075),(114,1089973376754573481),(115,64986920965243517267132554),(116,128654404550735),(119,117570471175457090184601610),(120,7159938205905548295122350609023005),(125,128658163024041),(126,9298280512273448853643),(130,69822218266651494795665434),(137,1825580289944514897476308764278790),(139,1139547611231650008),(140,66195846789364493908664454),(141,1022419930287661190),(142,9187568546823122845869),(148,8634085138928023609435),(157,11879678030),(159,1026921331898531990),(160,121508719665298),(161,71636972226331059042861204),(163,100616723685511),(164,1544751716363321358),(169,119858311528527),(176,1581239),(180,1139539913643671770),(183,5111783787710662724463904775602321),(190,12617964804670193491990),(196,14631141544),(197,1121529913382019245),(201,9150296712868308394014),(202,282270278373146871828672757766),(203,8043600154838469697559),(204,873790146729820294),(205,873792345753075846),(206,873796743799586950),(207,124804368777350),(208,103670001262959567227592760),(209,11843327642267988451354),(210,873793445264703622),(212,9150296712869919252510),(214,125355869667470),(216,1751956332824813574),(220,100616656593031),(226,1035927981665894568),(228,139103993299061),(231,113652309244507546731610184),(233,100617193595030),(241,1342130966025822218),(243,1053944578997272718),(245,869298644482130088),(250,11812429963),(251,1053944578930204810),(255,103367622080973234130591759),(256,29233222134314316329596799643072931737703702249482),(258,7870515857365382719099762832277538),(259,560806112327559904653583697038207839625245),(267,1089973376687415465),(268,8707709982337003790476),(291,139103993151675),(292,11806790008317569146936),(295,1044962122311319761),(299,127005942538416),(300,36272091640008663909163026),(301,11289920815357093109778),(302,1026922431410167975),(305,136903694753961),(306,102266796662930),(307,133053390700723),(308,133053122240658),(309,106113475723294),(312,14020966716625669070901),(313,64470093344386203849763575853694189585),(316,2066283055127776673814),(321,1040456320774668455),(322,1121499123901980838),(323,139103657803946),(324,15201053931985456078873),(326,8634085152670979055647),(334,47524830054270190379191332415136817239),(335,1094498968963309715),(337,139101241565357),(340,8523413693229826498733),(341,86447494099215538185011214),(342,9298280536463107358896),(346,76473561196225635710099634),(347,136902218358953),(360,75264155630649705172959384),(362,8080547706528893108379),(369,1139547611231649980),(370,1040455771153162409),(376,16376553667),(378,963870386419859479),(382,16712024297),(386,8412566580757278294173),(387,106115221528733),(389,1134992873239355453),(392,1139539913643360432),(396,121510599082160),(397,1139539913844588713),(401,6346436652964566917135),(402,1026926830597660840),(403,129207247405224),(415,14794739153262386675778),(424,1121523313090437255),(427,129205234262170),(430,12027736546106405347334),(431,931007081019835655304376189044),(432,436899196935856157),(433,117661167575174),(434,127007553093801),(435,13023919262985399754778),(437,139104932790350),(440,940939006552453628518105317402),(441,921139219441970303187357696050),(445,127008761258119),(447,136903225057464),(448,71335294344860006166781981),(450,8043645190834743615543),(451,106664977424553),(452,931005870987166365753912754266),(454,12175328513094859710474),(457,119860459298954),(458,12618009843414642122777),(464,9335174031210683621558),(465,15436890285),(466,129207314784426),(469,9150422813657874776121),(470,129207449002171),(471,129207784546474),(474,42041886288398561291628534474988863675),(480,10588867995857488306198),(485,133605831155925),(489,6124958612342497042458),(490,1058472917837652138),(491,1026937277300359313),(492,1026944424327389378),(493,139103993143472),(494,9298212983018788184240),(500,129207784661197),(501,1292624905967648790),(502,12470512453668838203410),(503,129757876076713),(505,9187577560622870315190),(506,1058470171877269673),(507,12987070844371909402653),(508,981902380739747986),(510,1010262439420710375717817466898),(513,1026921331898392726),(514,981886983951990811),(515,1292580927314640918),(516,16617236399593237087901235419493253126),(518,1058470171877130378),(521,64684246675837116960096270),(522,8634103149477974376620),(524,117660294946902),(527,73450914551760238665105602),(532,8671005642625155178664),(533,1121502972125511849),(534,1022612225890252600466699935773),(535,15772180667),(536,1026924081684218010),(537,569517102317950776764696772622),(547,129757875871910),(549,1099011914909302966),(551,1441281085924712504),(552,9187505488733838868674),(553,1117015867454570648),(554,62476231120297846563851675032787419202),(555,11621863147636018077725),(556,139103993200816),(557,133605495578802),(558,127005875372202),(559,9187505475537685840044),(560,76171514159212123890516140),(561,1121524412534538294),(563,86871284777103),(564,3579078226249758760989),(569,100067102228534),(570,136904701509825),(571,1049465169229775018),(573,16644915320),(575,1022573837773095336522956595222),(578,134156727894237),(581,12617969311018801094687),(582,136904701485232),(592,554655172902092315284621099022),(593,7121294492848293650486),(600,2515266406971510306941989988876316),(604,8412710713539151020189),(608,76473081513331774044258480),(609,9298212975317508284491),(610,7708093146764150929878369727389722),(611,118209782292633),(612,7158178970497184915590),(613,138554774446275),(614,864776895597092923),(615,139102181105837),(617,73449401725068868234485894),(618,9150449851754554531870),(619,123314123386405015691821122),(629,12987070831177367224400),(633,136128400686889749762659555718424179056646),(634,12765664862997775466522),(635,73450914385104508235628678),(636,9150449853955188408377),(637,76472970801338834048491696),(639,136904701509805),(641,129208120262874),(643,76171513988069839955394729),(644,129207851475113),(646,15705358563),(647,16242229475),(648,16242262243),(649,1666464917665529957),(650,206716307021912),(651,32947139636544433371283490),(652,12618117935304398225478),(658,8966176092743229816966),(664,11544101023),(666,1121525515335106733),(667,136904701427881),(668,389299645075115024828657456275669343387658),(673,1621353597059530792),(681,15201053931985523187737),(682,5132066197314019215469570044534936),(683,10671013966),(685,581901640682521539217082859584),(687,1139540461117472944),(689,1139539913509413082),(690,34759975017706603835285526),(692,11611226254),(696,76473118406819371103609008),(697,837756402579128347),(700,1053970418393022633),(705,9150648035428604969102),(706,12765556771658043711519),(708,1139547611231649965),(709,139101979648157),(710,133606435250394),(711,106665245892781),(714,15570673806),(716,86446830142529673938944026),(724,15975938820410081550392),(725,3579082731498452246559),(726,13651113095329869389874),(729,11806479223652350386231),(732,15772369069),(738,13872496542212319518776),(739,9297870661063897899023),(740,1121523314298642585),(741,13724918087124272185396),(742,1139539913039290541),(743,1441218405574606903),(747,846816881224440323224990384150),(748,10588994107642506338333),(749,114361625870505),(750,136355885498580),(751,34760196392146288641253398),(752,138555110105300),(754,2398346976348290105366),(760,128104514527398),(761,1982578),(765,11806974659751722885176),(768,1089973376687218823),(773,842273747041968275),(774,9298194926832661831741),(775,136355885326525),(776,8965959894120512446615),(781,73449143398539259633983511),(782,14351864145614343323654),(783,13651153631026661179442),(784,14499438098204019736582),(785,710635919714376543991970873366),(786,36574286205931623916429337),(787,2312442300355490579888528234397717),(788,6937198175856412664564704217071704),(789,15089733908562725388294),(790,15089887040847405711394),(791,3449143),(792,3514655),(793,3547451),(794,15705047104),(796,3285257),(797,309521584070549423609117614102),(798,1139517370165207197),(799,3547409),(802,3318037),(804,3449113),(805,3514649),(806,3547417),(807,1094477526070108243),(809,3416349),(810,3514653),(811,4612122915974116999197),(812,3383583),(815,2744607),(816,1121515066820493479),(817,3547423),(818,125356876226699),(819,14499591248083033849922),(820,86744892187379471762055193),(821,9298212941231439978587),(822,1139547611231617208),(823,127008761233591),(824,1032515441575152628765896966170),(825,76473745627645273106301006),(826,9150404801458388541468),(827,3350827),(828,3186995),(829,601709892008019875145216262338),(830,16711811241),(831,16711983320),(832,2892087),(834,2066283061724846407694),(836,3547447),(837,3383611),(838,3416379),(841,27808651527886044909617183),(842,80273610948675),(846,9298276025712023183453),(848,3547457),(849,14647165200672710262850),(850,1008923976825790611),(851,11342585991),(852,14942313105852063088706),(853,711649014735487006),(854,1035908187906162790),(855,15052993570294320398402),(857,1116998272918601785),(858,3187019),(859,819718359335002163),(860,981904030141407378),(861,1292661194280861752),(862,106394770402078996147478615),(863,3187027),(866,3383639),(868,34760196396652087829258262),(869,3514711),(871,9298276031213071564914),(872,1040455771018903687),(873,37782289463144991978414102),(875,3514715),(877,1589839392301080632),(879,702641815480746012),(883,3514721),(884,1116972981198831736),(886,1053922586415644778),(887,1116958680366063631),(888,127005942538289),(889,8671005642622873198726),(891,708177872841491411419981119575),(892,9298280538115193307307),(893,12987642814170781196376),(894,1121496924475826326),(895,16712040617),(896,70125962426643834552836167),(897,1135037413930401964),(898,3416435),(899,3449203),(900,96722773211589328304087096),(903,136905573925033),(904,34759827313132582266462237),(906,8707921674062901207212),(907,127558852821161),(908,11585118278274758623261),(911,1121508470421790873),(912,125356339462312),(914,1094477526070321287),(915,1441187618846343197),(916,1121523316110491816),(918,3383667),(923,9003105606939157643476),(930,8671005667366314361008),(934,1049439880529387679),(939,136903694876841),(941,8486511163792654278743),(942,94569275523096),(952,128654404550762),(955,129205569806478),(960,1094472577530028200),(965,4464359791307088150553),(967,1288108112200589337),(973,37783396443450693088903193),(975,1094477526070411414),(977,1558361479949549659),(988,1139507474359107614),(991,986394433817034909),(995,819735405792378934),(997,837749804301860922),(998,864771402066083904),(999,569518310358317668658974375950),(1000,4464634531228745654297),(1002,80273610948686),(1003,1135009371148263485),(1004,14315123807345938333762),(1006,981864992377716826),(1008,1008886590141939808),(1009,15532703502249109282872),(1011,343045005578718654364899642449561886343182),(1013,10551947485560401289245),(1014,139103657549970),(1016,133605831123122),(1018,138550009200764),(1024,1139547060603060397),(1031,71031550081317866168205446),(1038,8265105217604838694970),(1042,1058471269778129038),(1045,1008897586466324622),(1055,15436611648),(1056,1040455773099319430),(1057,129205166858375),(1068,73449143448125039587704966),(1072,1135026959375114318),(1073,1135035764461666505),(1085,1121523315976618157),(1090,11437526291493953937430),(1091,37782289539703984942719001),(1093,15772475561),(1094,9187505471138766872729),(1101,129208119853225),(1102,29319698108435135673352214),(1106,1040432681274564761),(1107,606662256222175263997708968090),(1109,846824135148410040490903928854),(1114,15302287537),(1115,1139539913643262013),(1116,8523418181985845526698),(1120,15906201768),(1122,1067481220227973290),(1124,1058472918575931456),(1126,16711999683),(1130,1026942225639678146),(1131,2629919),(1132,37783174879836731571675161),(1133,15839535280),(1134,2398346971950243594254),(1135,1288079525166702614),(1136,86447346669393529881427990),(1137,1139547061408719053),(1138,238056146214968),(1139,2398328957551734079502),(1140,1072112597870639041122626953241),(1141,3449209),(1142,8707800018039761018936),(1143,8707800018041640067128),(1144,1094503917638443206),(1145,34759975017706601956188174),(1146,601707171482019217629267410998),(1147,4464634536726706651192),(1148,15570960529),(1149,194065882857486),(1150,4464580488031405129753),(1152,129207784521896),(1153,3579064711049407315982),(1154,7084369463005371957271),(1155,1116998272919207993),(1156,119860459298963),(1157,3579064711049407315990),(1158,15839617219),(1159,100617260548153),(1160,309521584070549424160954171448),(1161,129205166981262),(1162,101167351931015),(1163,9335147005213866090698),(1164,1094478076094898346),(1165,10551947485560669921311),(1166,15503540393),(1167,100617259786263),(1168,1288079525166702606),(1169,8965991420966902775942),(1171,11437526296992653131814),(1172,129758144102539),(1173,15772000395),(1174,1288059732078305294),(1175,139104596893867),(1176,2629947),(1177,4611978784842518511658),(1178,3247018808625449869326),(1179,139103993200809),(1180,188022327369750),(1181,136904701657271),(1182,1139547611231568050),(1183,139103993348298),(1184,2398346971950243561486),(1185,18136064199188363872485390),(1186,127005405561001),(1187,284753715308100463677694885914),(1188,136905573990601),(1189,1139513522008596634),(1190,963850593868234838),(1192,176478126571600),(1193,157786428899408),(1194,157239759593494),(1195,3209985700644520189978),(1196,3383643),(1197,13651613032275862511698),(1198,2842939),(1199,2580767),(1200,136905037242541),(1201,1044962122311319752),(1202,1134987379708313724),(1203,1116992773347090489),(1204,8117553796212875288733),(1205,1292583126337929242),(1207,3383607),(1208,36574286156372784414244886),(1209,4464634531777360658488),(1210,8486322015906839584791),(1211,3579082724898160984081),(1212,284752808613717738307371589654),(1213,1121523315976618184),(1215,3449175),(1216,2810143),(1217,3247018808625449877526),(1218,139102986281117),(1220,10588822941716789379103),(1222,127005875388566),(1223,9335079443522806939842),(1224,9150593984536427307062),(1225,2892119),(1226,29319845722928921377816598),(1227,3416445),(1228,9150593972441799458873),(1229,284752808613717738307371589657),(1230,7121285487298574753916),(1231,8523422689432958197906),(1232,16980418748),(1233,824242854582894622),(1234,842260551895662620),(1235,1139516821147631770),(1236,129205167063206),(1237,1139539913039519931),(1238,12953551032),(1239,2580791),(1240,1139547610426310825),(1241,103366643630131),(1242,1094504467595583658),(1243,3416411),(1244,9335174031210683383981),(1245,1094503917571162290),(1246,1135044010932404326),(1247,12765664863547799822362),(1248,1139534415615631438),(1249,1139547611231748312),(1250,15503769769),(1251,1139547611231699154),(1252,127005875323022),(1253,15436333086),(1254,9187573052624927916234),(1255,15704768542),(1256,1139547611231117459),(1258,9298212941231439749181),(1259,15503745190),(1260,136904835317790),(1261,15436791894),(1262,3357676757270472679438),(1263,3189129079498663883898924197566310466168438790),(1264,1117022465396441256),(1265,136904701337773),(1266,8486340030308973068315),(1268,139104932913325),(1269,842274297670213779),(1270,14564270256),(1271,1135030266030686301),(1272,129206173802669),(1273,1116994424628682904),(1274,12618117929806504124441),(1275,128653330079772),(1276,1116998273120780461),(1277,4612208486566060326968),(1278,3121463),(1279,1139539913643524241),(1280,1135040711994867791),(1281,96722330575308749361905720),(1282,9298280542513307254996),(1283,8043618172539943247899),(1284,16308748318),(1285,13872496542762679066649),(1286,9298275992726473170974),(1288,1032515441575152628214060523546),(1289,1053944578527314058),(1290,76170997470230225832083610),(1292,4611978784841981575194),(1293,125357278937230),(1294,3121467),(1295,129207784136843),(1296,1062972671053398160),(1297,129207784038539),(1298,139103993348266),(1299,7121294495598012334134),(1300,129205167063182),(1302,139104597401820),(1303,1139547611231617193),(1304,1116999922856960055),(1305,37783396411922745173434393),(1306,12684992654),(1308,11585073225236054728730),(1309,1121524965713928361),(1310,1585320401054588943),(1311,7084401006900166254745),(1312,702630267856855070),(1313,8670960626972128403595),(1314,1134973634403524686),(1315,1693481561116835896),(1316,5131994359914411246737367526473750),(1317,4464634536726975143992),(1318,1396207697464320022),(1319,128653061644312),(1320,7084252354570109820987),(1321,129758144512187),(1322,75264155684704996470218931),(1325,1116998273120706712),(1326,1139544312226996437),(1327,1135044011537080521),(1328,13872496542762007986201),(1329,113643639274792352479641625),(1330,1585335794821455960),(1332,1094477526070509718),(1333,1094477526070542490),(1334,129207784415405),(1335,1058448727910523015),(1337,1139535512979595432),(1338,136905573990569),(1339,37783174906860530037088278),(1340,29319808829440772280672285),(1341,1288077324264357913),(1342,1094498968359362743),(1343,85767947010076),(1344,37781330205426611837419534),(1345,2028466290842674116885172300431366),(1346,127007620407462),(1347,1099011915513651410),(1348,1292566082363932698),(1350,1441220604597829661),(1351,819742551074037814),(1352,16980582593),(1353,136904701509808),(1354,4462672391594907445082475408384022),(1355,3579064714900986707990),(1356,1558361475654434842),(1357,3579060207452397428761),(1358,136904701354157),(1359,3579064710499651502097),(1360,1288061931101593622),(1361,3579060201952221806617),(1362,12765709902292852490266),(1363,3579082731499056414746),(1365,136905037054153),(1366,15704752156),(1367,1396214294534086678),(1368,2066283061724846440470),(1369,3247018808627060531226),(1370,8966176086144348250251),(1371,127008761110697),(1372,1585333595798102089),(1373,4612208495364301086808),(1374,8966176093294126874824),(1375,12617969311018599497743),(1376,226513421869148),(1377,1589839395724034140),(1378,37783175050993312446734415),(1379,120409074057355),(1380,136905573728425),(1381,129205167079578),(1382,1022417731398590602),(1383,75264192524140601371189414),(1384,1288077325875011610),(1385,2515308503280075497729613917339700),(1387,129205167005838),(1388,2398324455051618361358),(1390,1288108114348269599),(1391,3579082731499056414794),(1393,136905574113496),(1395,157240296464398),(1396,12765561280205473407007),(1397,9298276039463033012434),(1398,1441218405574606873),(1399,4464634540575601393744),(1400,129206375022737),(1401,15237447501882203758617),(1402,11437373169657520209951),(1403,139104865796269),(1405,207262304403512),(1407,129758144512075),(1408,106114683740217),(1410,15839133801),(1411,3210102802481504575502),(1412,11141259406),(1414,136905037242576),(1415,1288072926217846801),(1418,1288079523287638030),(1419,262474119589653374185372729350),(1420,175933739245628),(1421,11140472847),(1422,106665581437101),(1425,1094475876803010707),(1426,1026921332368294054),(1427,129361814882671981649944602),(1428,1121529913382019285),(1429,1008921229187940529),(1430,1896079222515712050),(1431,12765583798204147130397),(1432,1139544860908806301),(1433,12618009843415447429145),(1434,873795096142897298),(1435,4464503924087350042638),(1436,128658028675238),(1438,1288072926217814033),(1439,7626953570371634206016490371997718),(1440,10589367913558135283737),(1441,37783396497488939070218296),(1442,626472924218563573681246240962),(1443,16617317561422626556905373725637033990),(1444,75264192533143952200892568),(1445,12765709898993713274909),(1446,3039579),(1447,9335169527061367455956),(1449,235851754438736),(1450,1585333595798208599),(1451,12986944727638820380743),(1452,34760196396652087829258319),(1453,9335079443521531822237),(1454,127008761258182),(1455,8264843959346414444571),(1458,15839338695),(1459,15839338672),(1460,127008761004201),(1461,8929066404872709161106),(1463,846824134927031085112714854422),(1464,1040432130579177622),(1465,36573585126071831024336951),(1466,571996609764109550677930729494),(1467,76171514204268464082493656),(1468,29319808829428677921341469),(1469,1585335794821431325),(1470,12987642814170781196380),(1471,139103993274569),(1472,1876182),(1473,139103993348283),(1475,1139547061408727245),(1476,1094477526137757862),(1477,1139539913844850889),(1478,4612172460518827057181),(1480,8929061901822569136274),(1481,8929264565456209174663),(1482,15436873824),(1484,9187505488733100589209),(1486,136355281420461),(1488,1441220604597854264),(1489,1441220604597854256),(1490,1089974476467519658),(1491,3579060207452397232153),(1492,1008921229120831632),(1494,1139539913106366621),(1495,1121523865061089449),(1499,1135012671898656924),(1501,8966176069101918019757),(1503,626472924476854024459007885506),(1504,75264155229776005848113211),(1505,139104597278893),(1507,1121530462130856089),(1508,1094478076094898330),(1509,1441220608355999797),(1510,125357279027342),(1511,139104597016749),(1512,106115422945453),(1514,2398346975798534291481),(1515,1012721393541574235948121825294),(1517,8966135548799832473746),(1518,1896081971361939512),(1519,75264635291046463315312792),(1520,4464634536726975152184),(1523,1288077325875011598),(1524,1121529913046376658),(1525,9335110972568355045570),(1527,1094498968963571890),(1528,102815948218510),(1530,1094477525197996179),(1532,1585333595798167632),(1533,1121523315305160857),(1534,16913350780),(1535,12618090910408166268950),(1536,12618090910408166268998),(1537,37783396492985339442855992),(1539,869294794177167376),(1540,626472924513747514806054297794),(1541,2066283061724846432270),(1542,9335174018565091754189),(1545,12765561280206010277917),(1547,15704965174),(1548,1441187618846277661),(1550,1094503917571096746),(1551,14020088505352482938909),(1552,450657932477955240280648253454),(1553,126456051654710),(1554,15436529718),(1555,1089973926375932043),(1556,127005942538390),(1557,123615100291544634567647238),(1558,1441187618846318617),(1559,873778601589293190),(1560,13651153631026661310546),(1562,1040450824424702118),(1568,11437499272096421175334),(1569,87421442703388),(1571,15772237997),(1572,11409809553),(1573,136904701657254),(1574,129207784399021),(1575,102266125484090),(1576,125356138135720),(1578,873801694353686698),(1579,873801694353686701),(1580,94569275572254),(1581,1139547061408858300),(1582,105564660367424),(1584,100617260572807),(1585,1135043461848514738),(1587,1135035764528513196),(1588,873793446607052946),(1589,102816283992218),(1590,1040455773099180166),(1591,1094503917571063974),(1592,1094503917638443174),(1593,12416532649),(1595,9335142475223409205418),(1596,837764649587949706),(1597,118209782366343),(1598,139103993348269),(1599,102815948292238),(1600,1116976276981891161),(1601,8560316194625559216304),(1602,8265123232005697019962),(1603,139103993397424),(1605,87420973473808),(1606,2535600816706162203105429503025169),(1607,8744815164959368052930),(1608,8929070911221920907410),(1611,1116971880478941265),(1613,1139547611231781052),(1614,1058470171877269642),(1615,129207784521915),(1617,136904701575352),(1618,129205167136937),(1619,127008761053319),(1622,100616656527502),(1623,100616656568462),(1624,11879563294),(1626,1135044010999939241),(1627,15772434605),(1628,125355869692072),(1629,123159598211216),(1630,15906218150),(1631,1053944579198648486),(1632,128655344214185),(1633,1135035764461805769),(1634,136905037242544),(1635,15839338669),(1636,16980189357),(1638,8707921675709618454701),(1639,139104597401788),(1640,4464634540575601385552),(1642,76473745663672971553325268),(1644,1121529913650503849),(1645,15503999145),(1647,1139547061072363626),(1648,193138594659002634868287946758),(1650,9150422813659485626426),(1651,9150404799260976144438),(1652,74959009283906837427200087),(1654,1117015863091470423),(1655,1117015867252736089),(1657,963853889651286094),(1658,8634085150470546735193),(1660,9335174016363987919017),(1661,1058472916629209118),(1662,15637749902),(1665,1121522216330772632),(1666,67707852749232456374354064),(1667,1008925627905581208),(1668,4612208486566060294173),(1669,74960522106096258035064984),(1670,1134986279256858705),(1671,702640713217220636),(1673,136903694672041),(1675,119860794843274),(1678,15772459226),(1679,1876144),(1680,1135033558256771143),(1682,101167351849095),(1683,1094475325906346131),(1685,37783396492990288788676637),(1689,136350985945208),(1693,129204428841126),(1696,9298276039463032807607),(1697,139102986395821),(1698,1139547061408465069),(1699,15235121320),(1700,125355869667495),(1702,9150404784419448447030),(1703,9150548930945954291766),(1704,1058452577677959344),(1705,1544782504635129870),(1708,1094477526137757831),(1713,8265010643666361106462),(1715,127005942538418),(1716,1058472918978617513),(1717,8080547705428643233947),(1718,1035914781552861214),(1722,9298280542513239957673),(1723,11437499272096421175318),(1724,124806986301610),(1725,1121521114201645228),(1726,100616656593046),(1727,1062978719977930920),(1730,11544100942),(1731,139103992938577),(1732,981870484633411611),(1734,1139547611231748280),(1735,1917158),(1736,1884267),(1737,7158160953350030549130),(1741,11812569256),(1742,12953419944),(1744,11811512359),(1745,67707889381477186628796509),(1746,123156846411872),(1750,126455381295206),(1751,11437373169657520111647),(1753,1441187618913443865),(1754,129207784308875),(1756,1121523315305357481),(1757,1062978719373934731),(1759,138555110088899),(1760,1121498023584800846),(1761,1099011913835569335),(1763,130307631538349),(1765,15705227350),(1768,1026921882392559784),(1769,123315045737123898500644930),(1770,129207784661131),(1772,837770698042949747),(1773,14362746966),(1774,1139536614840287388),(1775,1040455773099180175),(1776,9335079425928473149594),(1778,117661771554950),(1781,1115169304938632429110081844723050369817632774),(1784,1121524414950457434),(1788,15571148995),(1790,601704753445912548736354107530),(1791,1058470169796780186),(1793,136903694557337),(1796,127008761127081),(1797,6040436766),(1798,100061598367774),(1800,8634098644228005576842),(1801,113643491624268673533354039),(1803,1058471268301734047),(1804,1116992768381034553),(1806,111829881506892948957519927),(1807,1135035764528619696),(1808,9298212975316300472413),(1812,1008926177661296793),(1813,125356205236392),(1815,139104462839981),(1816,1288061931101593614),(1817,73450656274819710834802856),(1821,8966144560399012692136),(1822,1094500065320698015),(1826,828762947891486873),(1827,11584825526706189361181),(1828,119858311528538),(1829,1139539913844727977),(1831,1116976276981882958),(1833,9298275989428407902297),(1834,6040502350),(1837,9298275991627162722397),(1838,1134992874514653262),(1842,9298140900131283918875),(1845,9335169527061300125869),(1848,869278292845461520),(1850,10552519480646496935958),(1852,9297861653862831333457),(1855,9150548933144977547322),(1856,9150454359204419666040),(1857,188030850195478),(1858,8523422707028029964456),(1859,1040456872610857128),(1860,8634040080387332194393),(1861,8486484144393913065499),(1864,16913318012),(1865,126453501517840),(1866,1035907084434268175),(1868,9298167937122211668057),(1871,8486484127351483146333),(1874,15705309280),(1877,9150593984536695742522),(1878,981871590654828571),(1879,1026923531794169998),(1880,12282306699),(1882,34760196392146838866862102),(1885,1058448729051447443),(1886,9150427321111833264248),(1888,14630576218),(1889,1917031),(1890,15436824666),(1891,71032730672954526699438214),(1892,15436562490),(1893,10201391128),(1896,12282314921),(1897,136355214311597),(1899,9298023790046486437952),(1900,15436316700),(1902,16644882552),(1907,37783396492987538466078749),(1908,133603750527158),(1909,1139539913509388492),(1910,15704997946),(1913,5756032712776511356943),(1916,3394610782212584628246),(1917,15705350223),(1921,10551893424771076136977),(1922,571996609764109550677863374870),(1925,15705260122)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083882 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e45b781110291 0x226044807c8293 0x8842ad800d01be 0x364c681bf1392) (w 0x136441d88fb16a9 0x15ac4228495092e 0x2ec6b38c6d1af6 0x6fc073883703d2)) (q (w 0x1ea43e680a50152 0x3441981f31b26 0x377a052c161131a 0x6fc22188451af6) (w 0x52206fc161106e 0x205405280df1376 0x7a405d8d671192 0x1ea405481bf01ce))) (q (q (w 0x35c3b188331b26 0x263400681f30f9a 0x32e2052c06102c2 0x7a4052822503b6) (w 0x5840df883d001a 0xf140a8400d9ace 0x1c4c33186c5084a 0x211422185ef0e3a)) (q (w 0x20dc2a08d7b106a 0x14f429f87a90ec6 0xb406d8c7b18f2 0x34002803501c6) (w 0x26346b380bb0522 0x3646481bf02c2 0x584006883d1169 0xb942b38714814b)))) (q (q (q (w 0x95c11081e90e42 0x6fc41e800d014a 0x58431a800d82c2 0x69406b8a5a814b) (w 0x95a054c16103ee 0x1e1a06fcd67116a 0x277c0a640e38212 0x387c6858c668293)) (q (w 0x1dca172c161047a 0xfa433d455b9d96 0x2d24676456b8a16 0x31bc2f9467b886a) (w 0x126424d87d88e2b 0x23265f785f28f9b 0x55403d8923134d 0x15c44e28d8e9197))) (q (q (w 0x175416081df1906 0x117c0b080af056a 0xb5c19489a1163a 0xb0617f8d5118aa) (w 0x271449a835b0865 0x268422f8c0b19ce 0x2bc013824b1842 0x58417f83290522)) (q (w 0x109429e8d6c8867 0x110c13e86870d96 0x308421987c10f4a 0x248c0ef80310826) (w 0xb044d384310496 0x7bc1488061043e 0x2c7422f802718aa 0xbd417f83291342))))) (q (q (q (q (w 0x97210fc0af02c2 0x87a12ec2ff1342 0x7bc12e82251196 0xbfc1948b1d18aa) (w 0x1ce403587fe843f 0x10ce37787528583 0x17fc58e899d043d 0x17b210fc2ff0652)) (q (w 0x9e432e852b11d6 0x17043d6814b1566 0xad4030815510ba 0x97416b82250a7e) (w 0x33a443383350522 0xce44e3800b0022 0x1d9c06380150676 0xbfc19485ff133a))) (q (q (w 0x58410f87fd004e 0x31cc390414b81f2 0xf344ca415585b2 0x212c42b8da306b6) (w 0x5cc0b38c8b09c2 0x21741258c0b0f5a 0x89429f89a700c2 0x31c0aa825d0296)) (q (w 0x17fc4ce876719d2 0xbfc19482911342 0x5400883350016 0x271c0b080270ffa) (w 0x52e10f833b0672 0x3e412589570f59 0x27cc21882d902da 0x1ff414881a703ca)))) (q (q (q (w 0xce44e3814b02c2 0x9c194821f0676 0x8f417f89a102c2 0x119c08f8c908297) (w 0x56c04584e5030e 0x77c0ea85a3044a 0xca44ce804918a2 0x26842ff8161047a)) (q (w 0x31da045c14b05fe 0x5840a5808b03ca 0xd6c1e68a968117 0x1dbc06388aa8297) (w 0x87e290872082ab 0x53212ec5bf0be5 0x169462d42798c46 0xbfe6fc885c856b))) (q (q (w 0xbae175824d0595 0x17ca295c93d0be5 0x14cc2cf444b8896 0x27c44948a531a2e) (w 0x83c10a822108f6 0x3b74699857185ba 0x29cc68b89368b7f 0x16e4123c313048e)) (q (w 0x219c11f8d6b1aa2 0x35a476e45ed83e2 0x17b411d8d511d02 0x24742df423b90ce) (w 0x3b722dfc1f11dba 0x1f22f6c1f1123a 0x28d4110802f09c2 0x16fc16e8d33041e)))))) (q (q (q (q (q (w 0x34ca2dfc5ed03e2 0x2f9a2f6cad718fe 0x1f0426f888f1312 0x6bc0df80771022) (w 0x15c402b82210b7e 0x3b7469989f1041e 0x7c416f824b05ba 0x3b7448e85ed00c2)) (q (w 0x22f4592457183e2 0x3b740f88c6f174a 0x3544374821d0062 0x14c43382d30156) (w 0x237442240ab8ae2 0xb4e03d8ebc843b 0x35ac264823b1939 0x14c4338075047e))) (q (q (w 0x87211dc57103e2 0x119c59a8229047a 0x3e443380610476 0x7c405582d905c2) (w 0x2ae2b882d30f82 0x2fd42f9421d88f6 0xb4e05785f28477 0x20fa2dfc4ff0e51)) (q (w 0x176202dc63500b6 0x1743fc891b0aee 0x16c285800d102a 0x2bc41b883d107e) (w 0x211c26c8839094a 0x17663d486350092 0x1d8c5fd8cb718b9 0x20dc21e843f108a)))) (q (q (q (w 0x2f9a2f6c50b015e 0x1b8433186c5157e 0x1cf2374c0d30dd6 0x3b5c1e483cd13fe) (w 0x20d437484ed09e2 0x17b441f46ef907a 0x20dc3fc86ef086a 0x20fa2f6c0af1076)) (q (w 0x17b631a85ed001a 0x17663c387a90bb2 0xe022f6c5ed0f51 0x20542858abd191e) (w 0x20cc057805b107e 0x211c26c8839107a 0xd342f686350092 0x16e3c385d9068e))) (q (q (w 0x1840df8b090ea1 0x40458a829d161e 0x72c28b429d8f32 0x1824546831f0406) (w 0x265c34b813704e2 0xa7432d86590ca6 0x1e644ea866b0202 0xdc21a3c5910fd2)) (q (w 0x30a21b8c9b7132e 0xa443ff83818176 0x196c54687eb029a 0x129408083710d32) (w 0xd1c185878d10f2 0x363c5fe8f0b1b96 0x136402d80af072e 0xe0470c43978092))))) (q (q (q (q (w 0x196c546814d0522 0x129408083710d32 0x363c185878d10f2 0x1964103437197fa) (w 0x217c3cc829d067a 0x16441a388b30fd2 0xd4c594847b06e2 0x3c2c6e584cb1986)) (q (w 0xe5c5c08d8f17fa 0x12426c805b015e 0xe1c3e242079412 0x15dc1d489e10a2e) (w 0x72c14c82290406 0x2f2c09b86090522 0x19443918a8d063e 0x206a101c2f90d2e))) (q (q (w 0x338430d8043059a 0xcc41e1804b0fa6 0x120403080d10196 0x256458a814d1696) (w 0x3b4c10186590d16 0x40417c85591dba 0x10e05789db094a 0x29aa101c4d91d81)) (q (w 0x80c44c429d83e2 0x81c26c805b0086 0x3b640248dbf1412 0x3a546568e3a8087) (w 0x3b22101c0af00c2 0x265c50884c504be 0x1f3c32d83830d1a 0x164c2dc8203162a)))) (q (q (q (w 0x10aa101c4a51a3a 0x16e468e8327116a 0x2a3448f814c867b 0xcf433886990cb6) (w 0xbe425282031096 0x136402d8ed91d8a 0x80e0218a09040e 0x11ac19ece030e41)) (q (w 0x2f5432d87731422 0x202c2dc81010fd6 0x164c3cb88990c1a 0x3474024805b0086) (w 0x9c50484d9040e 0xd1e0248e91015e 0x284423585b90679 0x1fac5ea865b0ed2))) (q (q (w 0x1e343ff80430202 0xd1c185887f10de 0x12402d80af004e 0x282426c82071a3a) (w 0x3e414e8a068087 0x10c504820709b2 0x1241018e90853b 0x172021c29d0086)) (q (w 0x31c41fc834d0b2e 0x1c65381c117b6 0x1632057c50b015e 0x10e103804309b2) (w 0x1846ef83eb17cd 0x84462b420381a6 0xcec6a38a730c2a 0xcf656e8224853b))))))) (q (q (q (q (q (q (w 0xd1e11b82310359 0x14421a6c4db1d0d 0xdc64bd8cc50afe 0x1ffc40d88d90f19) (w 0xe063d7887f0ed2 0x13d20a9c4d902a5 0x19744db897f02fa 0x193c530417d8cb6)) (q (w 0x23a4366871d13ea 0x20fa1c1c5f304be 0x2b40134397814a 0x22d416c43a98082) (w 0x22c442e82e11aa2 0x25d414043c383e2 0x3aec4ed824b1016 0x66416a84df1596))) (q (q (w 0xbc51181af0726 0x2c646a88a290442 0x21742878c9f075e 0xf0c0f886870d3e) (w 0xfae2c985911186 0x288c1c982d509ed 0xbc6a88c9f075e 0xe4e0f882211452)) (q (w 0xc640a080f70ee5 0x290c0eb8ad901d6 0x16d4628880b09be 0x2fd453584f70496) (w 0x22c40a282d51596 0x28a401780611aa2 0x21741c98d790442 0x16442c988c303e2)))) (q (q (q (w 0x321c2308edc8283 0x92c4058477124e 0x8840d78acb14d6 0x7c442e83931af2) (w 0xebe2c885931186 0xebc26481f5048d 0xbc6a883150282 0xe4c0f882211452)) (q (w 0x16442c988c310ba 0x248c305890e8283 0x24ac0e28709033e 0x5040d382150426) (w 0x28a4110802f0726 0x1a1c34f885d1aa2 0x16442c988c303e2 0xf0c58c814507d6))) (q (q (w 0x1a7c2c885931186 0x944149804c8283 0x16e46d6404d8396 0x164c0d985911186) (w 0xf141de8a968397 0x10fc0fac3c102a2 0x98437e42138186 0x32dc2bf8b9d0a1e)) (q (w 0x84c3b980d71b5a 0x137c26c89db172a 0x6cc2c888c30396 0x164c42e81bd0332) (w 0x91e1198d3a8397 0x36b418ac2af070d 0x164446181cb048e 0x2e54109877310ba))))) (q (q (q (q (w 0x36b20e5c59313b6 0x230c0e5892b1d62 0x2cf20e5c5930b22 0x17ca1c3c3cd12a6) (w 0x21845f04393936a 0x26bc16743af80e6 0x1cc72e8be08787 0xfae2db85f280e7)) (q (w 0x17ca1fcc5bb0be5 0x142c2f9446b8b7a 0x12962d285dc88ef 0x1442262c9230be5) (w 0x16d42f944c98b4a 0x142e2d885f28997 0x17ca134c5a504d1 0x17542f945118ba2))) (q (q (w 0xfc61f885f28a2f 0x99a12fc25f0be5 0x174c2f942678b4a 0x98613085f28b63) (w 0x2812287c5a50a1d 0x29f42f945b58b4a 0x16ee57585f28b6f 0x2d3a2deca690be5)) (q (w 0x23c42f945d18b4a 0x175659185f28ba7 0x17ca2ecc7f10be5 0x16945bb45dd94ba) (w 0x18362d28b928bdb 0x297a30dc9170be5 0x1cdc2f9464f8b4a 0x194e2d28b868ca3)))) (q (q (q (w 0x2e421e5c3cb0be5 0xfcc2f9466b8b4a 0x1a662d28c2687e7 0x17ca377c8f50be5) (w 0x318c2f947099a82 0x1cde55e85f28e47 0x17ca3a8c5a51a89 0x24642f947cf9ab2)) (q (w 0x1fae5c485f28fd3 0x17ca3f8cc9b0be5 0x16946ba48379b7e 0x21e66e185f2907b) (w 0x17ca455cd8d0be5 0x2eec2f948b1977e 0xb8e17185f29167 0x17ca336c66d0be5))) (q (q (w 0xe842f946718ce2 0x22f660e85f28743 0x17ca465ccd90be5 0x37f42f948d19412) (w 0x237650085f291b3 0x17ca474c5a51749 0x169473548f19c7a 0x23ee54385f291eb)) (q (w 0x17ca47fc5a51c5d 0x169407245558aaa 0xa7e14f85f281cb 0x17ca471c5a511c5) (w 0x134c2f9403f807e 0x10b621685f289a7 0x472487cee90be5 0x29ac2f9411d8b4a)))))) (q (q (q (q (q (w 0x85e2d28216922f 0x17ca48cce3b0be5 0x38cc2f9491b99aa 0xbc617885f2923f) (w 0x17ca491c9c30be5 0x2f242f946118c22 0x5be0b785f2924b 0x17ca242c4850be5)) (q (w 0xed42f9418b8316 0x1e063c085f2876b 0x17ca42cc8590be5 0x1642f9479f8f3e) (w 0x24a62d28b6a80b3 0x17ca3f3c7e70be5 0x169463b47258e4a 0x253e5f485f2927b))) (q (q (w 0x17ca2c4c5890be5 0x26e42f9495393a2 0x25b64e685f292af 0x17ca2c6c58d0be5) (w 0x107c2f9497b945e 0x144e2d28512883f 0x1802314c5a50c51 0x45c2f946018b4a)) (q (w 0x13de27b85f2822f 0x17ca4becab50be5 0x349c2f940ad815a 0x149629285f2930f) (w 0x17ca22dc45b0be5 0x16940aa456b8ad6 0x16e02d85f282ab 0x17ca103c2070be5)))) (q (q (q (w 0x10c2f940af815e 0xdc62d283708087 0xeba1d4c3a90be5 0x169403943af8b4a) (w 0x351c28e853a80e7 0x6fc123453b8e42 0x8f415689ac8b4b 0x4a45fe42ad9522)) (q (w 0x394c45745f39e16 0x1bb42c887d49313 0x262e14c8ee68fab 0x1bca22bc4570e31) (w 0x88a03cc00500f2 0x23ac53146f3933e 0x11a407884ee8e33 0x22b4422879d093e))) (q (q (w 0x3c641688bb0fde 0x2d544c9c9931801 0x29ea4cac49f087a 0x79449e46698cd2) (w 0x26760458812927b 0x6dc11b80770449 0xfae1f083ea933f 0x222c4d3c5b90311)) (q (w 0x20344dac4d9135f 0x26e661287ff0b22 0x18d4372829917b9 0x2ab24ddc4ef08f6) (w 0x26ec4e1cf0b093e 0x28941ec85411d4a 0x82c48783c90b3a 0x350c18484cf041e))))) (q (q (q (q (w 0x14842e08619130a 0x157a4ddc5110a2e 0x144430789c78466 0x27340248856939b) (w 0x86409e8430939b 0xd0c48784d1116a 0x273427389c70e42 0x1c844dd860f0a2e)) (q (w 0x974288852107de 0x1fc410784fa827b 0x8662c381ab0b12 0xfbe0d58cc9131d) (w 0x2f3c235830304c9 0x11ae00a83390676 0x243c0458a311495 0xb4c013846b0b82))) (q (q (w 0x12d41f7886710ae 0x20021f7c277092e 0xfbc30c846b841e 0x334423d44b58b0e) (w 0x150426f80271d4a 0x133c2ce83c907b2 0x170448784b50726 0x350c5e1820f0416)) (q (w 0x6ac13b83ef0c32 0x167a1ecc5870bba 0x83c5a2854f1812 0x14443f884bb05e2) (w 0x161c0d583d90b12 0x5446687ec87b3 0xfbc663898e87df 0xa1a25ac5870356)))) (q (q (q (w 0x186454e820b0a1e 0xa1e1ec8587096a 0xf64143846b0ea1 0x28d4101802688d7) (w 0x9dc27087b909be 0xa1c3a8846b041e 0x3bb41ec82510992 0xf6414387510606)) (q (w 0x11ac2c38ccc8407 0xa1c3a8820f0406 0xc343a8420387b2 0x11ae18182b4850f) (w 0x1fc428785631b1d 0x80c4b0830d0b0e 0x235225ac9850b0e 0x2d945ae43ef87de))) (q (q (w 0xa1e25a82868977 0x4f225ac4b515ed 0x80c13b833b0672 0x161c18682870c2a) (w 0x4f4119863c827b 0x1404268413d896a 0x105c2af83430b42 0x9042c386190c2a)) (q (w 0x29e43d342878612 0x1e1440f8821103a 0xa1a184c277004e 0x11ea143c13d0406) (w 0xe8a186c71d0bde 0x266450144b58a1e 0x38e071883889f7 0x125c26084ef1041)))))))) (q (q (q (q (q (q (q (w 0x1b9c2f485c10c26 0xc7434d869f11d6 0x20b427c8819102a 0x224a280c59d0a82) (w 0x28e4277851796be 0x1a5c34f868b0dce 0x13bc08483668a43 0xc7450188390f0e)) (q (w 0x42444f43678a42 0x28e407186750532 0x266427786eb0c66 0x27021b3c27706ce) (w 0x125c1b384c100e2 0x83c26783c90a02 0x27a4235875105c2 0xa1c25a8203027a))) (q (q (w 0x1c613b81ab0b0e 0x20d41b3cafb0bd1 0x2cb2260c6b310fa 0x28e4775868f0a0a) (w 0x31243dc8ead051a 0x1404128820b1976 0xb8410784cf0792 0x6ac143846b0ea2)) (q (w 0x27a432985870ba2 0x9dc101813d096a 0x1240388bc30b82 0x1c45e185c10982) (w 0xb84107859d0a82 0x9dc25a89e90ea2 0xd9a038c2870b0e 0x164c1b543678532)))) (q (q (q (w 0x11ae2c4890f0632 0xa1c23d83670c69 0x82c1c9859d0a82 0xb1413b890f0abe) (w 0x82e03885871002 0x13062c384cf0fe1 0x116c4ab890904c9 0xec422584d10a1a)) (q (w 0x33142c485110982 0x80c2c382770416 0x8cc1628071027a 0x83c58283668417) (w 0x161c6a18619105a 0xd9c1198b0484cb 0xd0c2c7445b905a 0xc0c30a841709a2))) (q (q (w 0x4f4101858708b6 0x2052132c20b04ca 0xa1c13288330546 0x11ac41342658416) (w 0xa8e54e8303041e 0x9dc10582650fe2 0x2542105c0710b0e 0x13e42d0831d0792)) (q (w 0x161c40a88210546 0x38a132c20f0606 0x18cc47582cb1c26 0x13bc37586e508f6) (w 0xf24143849704ca 0x150420783f90496 0x9c49783930b3a 0xec42688801007e))))) (q (q (q (q (w 0x2f3c107813d0b42 0x170410185870c26 0x3a9413b80710416 0x83c49788010726) (w 0x82c2e08bcf0b0e 0xa44336403f80e2 0x130434b83ef1406 0x6ac4498793085a)) (q (w 0x161c309849704ca 0x2b02071cbcf0606 0x1e5c44c84cf085a 0xfc54e80e308d6) (w 0x125c181820f04ca 0x82c2e08613179e 0x4f4101858704ee 0xfe0248071050e))) (q (q (w 0x185430c80711399 0x139c2c3803f05c2 0xec411985a081c7 0x185420b80e309a2) (w 0x4f401f82e10c32 0xdca01fc5870406 0x1ad4386838d0ac2 0xa5c05a86410c8a)) (q (w 0x9bc04a83e50532 0x1204393839d008a 0x1a5c09b81351826 0x1a2c32a86d70e0e) (w 0xb9c16586910d1e 0x248a022c2510212 0xde461a40b58a96 0x4d623b8c2281c7)))) (q (q (q (w 0x21ec65181d508e5 0x26040a741379896 0x18ac35f806d0136 0x34435787d91856) (w 0x2e2c409409b8196 0x26c1fd84a706a6 0x2ae4278839f0792 0x1fec3e2880716aa)) (q (w 0x9c23c88090ffa 0x26e23b83e905a6 0x15ec2ee84bb06a5 0x1cda09ec47707d2) (w 0x179c2dd85410692 0xf8447d85c1027a 0x1b9436288eb0842 0x20444c8809b0dc2))) (q (q (w 0x1ff423b856b026e 0x139c16980271012 0x252204dc7f71846 0x15ec458851116fe) (w 0x26c4dc8804826f 0x23ec65b821e8137 0x151c1a983f10bb2 0x1c542e981d907d2)) (q (w 0xd541ad880b08ee 0x9c40487fd0136 0x33f40d6409b85a6 0xd2c28e89628357) (w 0x286c5e686f28417 0xd14208841b0162 0x5640ab815b094a 0x2a440b384e11bba)))))) (q (q (q (q (q (w 0x138c045826709ba 0x24bc0d640b182c2 0x286c5e68223036e 0x13846ee815b0162) (w 0x1d82058c4dd02ce 0x206c410873b191a 0x566416882f0f0a 0x1b2c37386bd02a9)) (q (w 0x310458082c884cb 0x94413286870d22 0x5660b0802702b2 0x2a3c40284690f05) (w 0x5643fb82659c1a 0x20ac11181af03c2 0x13742708145047a 0x5c40b384e302c2))) (q (q (w 0x17ca0acc15b02da 0x13840ac823d1452 0x566058815b09ba 0x6b4111820d1989) (w 0x340c41e8171979a 0x5b426e84e302b2 0x5c2058c0b102b6 0x10d4677867f1b72)) (q (w 0x56c0b684e30162 0x170c3e840b189ba 0x1ce039887c82b3 0x35da0b8cb7d115d) (w 0x8364028821018e 0x20a42dc888b189d 0x99e270881b0b22 0x25fc3708b571801)))) (q (q (q (w 0x13aa137c6d512b2 0x11f41db83bf1326 0x2a0a137c3e704de 0x35dc23e80cd01aa) (w 0x1a5c1f3896f12b2 0x26443f78ba11176 0x9bc21e843b086e 0x9ba143c4dd09c6)) (q (w 0x2c41438845087a 0x16e44458da4850f 0x13221a1c8a90547 0x2634636853b0b4a) (w 0x183415780d9037e 0xa1c1a1437389c6 0xa1e2c884dd09c2 0x1dc21a1c4e1134d))) (q (q (w 0x16441a184c910f6 0xdcc14382bb09c6 0xa1e27180410522 0x233c2dc888b0fe9) (w 0xa8c75243438b22 0xa1c0b189ee8547 0xd0a143c4dd09c2 0x385a143c28709c2)) (q (w 0x225c78585b91116 0x310a143c4e1050e 0x21841f3825108ae 0x21bc43887ff10fe) (w 0x13742708373050e 0x33ba143c4e30082 0x1db424e826f1782 0x1d8c3bd876f0ed2))))) (q (q (q (q (w 0x2c427084dd050e 0xa1e13384e30082 0x1dd42dc80b3064d 0x132412740b38b22) (w 0xd0e2a283111526 0x8846ef81e90991 0x2a743944373844a 0x82a1a1cd1f0686)) (q (w 0xd0c11987291a8e 0x138405982bb0687 0x6221bcc28709c6 0xe360ed84e10466) (w 0xe760df837318a1 0x159c15a43b1855e 0xafc70489451982 0x28fa15ac9a10762))) (q (q (w 0xdcc29d43b793f2 0xabc06c81bf131a 0x2c427182b5076e 0xde4059838d056b) (w 0x16ba059c28709c2 0x1a84396831d058e 0x2b7c37586e10ac2 0xf9c5aa8aa70052)) (q (w 0x2de46214029887a 0x21f421e82b50452 0x138443784e30082 0x1374058883510e2) (w 0x1e3424f8044856b 0xad415987ff02c6 0x21bc43888350ed2 0x99c14385ff0166)))) (q (q (q (w 0x11605884e109ba 0x2d541e484ff10f9 0x92434f86e709de 0x1322059c84b03ca) (w 0x76c704894503e2 0xc0c43080b284cf 0x2722059c83510e2 0x2cc47482dd02be)) (q (w 0x2c426e8d8503ca 0x99c059c55709c2 0x2722143c0450522 0x3a215ac98d05ae) (w 0x23a216bc1e503e2 0xb5e16b8223176e 0xb5c6ee893d0359 0x4540ae815f056a))) (q (q (w 0x137413380b109c2 0xb5e6ee8de0856b 0x138416b89e30625 0x2c413382bf05ba) (w 0x4a15fc2b509ba 0xafc1808d470416 0xb7c13384e304d2 0x14ea009c2b505ba)) (q (w 0x4c0df845d041e 0xad413382df05ba 0x351c1058cb88027 0x138c133801303ca) (w 0x23e2009c045050e 0x1161e48d0d137a 0x222c134c4c919b5 0x2c435980b3050f))))))) (q (q (q (q (q (q (w 0x240e08c688167 0x15a215ac0070016 0xb5e0f282bf82b6 0x82c15a8c6d1a92) (w 0xad627182870992 0xad2181c1c11225 0xad62708287134e 0x387406a80cd162d)) (q (w 0xefc3658707084e 0x251c348868f0716 0x33612883e7059e 0x138406ac9af1e15) (w 0x145c2c880cc8627 0x21544388821100a 0xb9c3fc43798fbe 0x18cc16782cd04a2))) (q (q (w 0x4260848b2f0db2 0x1e342c889af0f31 0x7a41438c4e859b 0xf9c16681091dda) (w 0x7841bc81e10082 0x137445284e10a46 0x10418980b10026 0x58c27180ed056a)) (q (w 0x2b7c1df881a8213 0xf9c4ca843d08d2 0x325c0784379893e 0x11a45ac881a81e3) (w 0xde40788ca3086a 0x1384166849f07ce 0xad402080b10026 0x58c18984e301da)))) (q (q (q (w 0x68c60c40f189ba 0x20143c9851705ce 0x8a4078883b1042 0x56c0b181090446) (w 0x229415a80b109c2 0x3c6076801309ba 0x11ea084c51b0415 0x3c20d1cea5087a)) (q (w 0x32145ac40f182d6 0xd4a0b5c81b1042 0x82e23788cd091a 0x19ec65d89b10b69) (w 0x9c67785451526 0xa5c2d486cc856b 0x215c40281551d4a 0x63a166c0271076))) (q (q (w 0x63e26e80f10162 0xe72189ccf310e1 0xe2e27183798212 0x13246ef438d850e) (w 0xe76110822503e2 0x2d24182835705f9 0x42408a839d036e 0xe34271818f01e2)) (q (w 0x15145a4418f8162 0x159c66243b7836e 0x88411281f71bbe 0x7de1db837300aa) (w 0x7da1b9c68109e1 0xe3427180f1031e 0x1c43ae418f8162 0x1d7c56282870ef6))))) (q (q (q (q (w 0xc72038c0270eda 0x204c482880d116e 0xf9c56285df1666 0x1b1437586a10b22) (w 0x7de1e684f10dc2 0x200c1c480c708fd 0x23ac3708907004e 0xf3427881f70dca)) (q (w 0x29220fbc027120e 0x1d543648389892e 0x1cf41f38ac5018e 0x7dc3a387530e72) (w 0x241c013810900e2 0xa41c483ae80e3 0x21f440d83e7018e 0x20d43b487ff0166))) (q (q (w 0x1c443787d31092 0x148c15a818f120e 0x9c26e80f109c2 0xa6058838d09c6) (w 0x1b3416686890419 0x201441d829702aa 0xad4038c76f004e 0x2c407884e10052)) (q (w 0xa6271838d09ba 0x207a059c3c91525 0xe147858d770bf6 0x31c2ef85d710a6) (w 0x1b1437586890d42 0xb420c7c4f10dc2 0x1c40c780130ece 0x2c42708027006e)))) (q (q (q (w 0xa422980b3086a 0x4e26e80f109c6 0x27b45498cbb0415 0x95c158838a80e3) (w 0x138c01484530026 0x1ca2009c4dd01e2 0x14c2014c2390466 0x4e00982330472)) (q (w 0x13b40aa40b3847e 0x207a0c7c6cb0dce 0x361c4e1416b82d6 0x63c0aa84f113de) (w 0x310434386cb0dce 0x9c677890702d6 0x88c4608cc4831f 0x63c132816a83ef))) (q (q (w 0x9c270814519de 0x137403b8225035e 0x3c400980b302ca 0x32e2058c0b109c6) (w 0x88c0fb80b117e2 0x1dc27181090166 0x22b2058c013133e 0x90c16840b38d3a)) (q (w 0x35ec74240f1919a 0x2c22084c1090562 0x2c400981bf00ee 0x1de0748d848027) (w 0x10bc6a840e98472 0x27542c8830a82cb 0x1de66d807682d7 0x63e1a4854b0b69)))))) (q (q (q (q (q (w 0x7de3eb8a51108d 0x3bea106c47508f5 0xd3c28d887500ba 0x347a02ec4d90a3e) (w 0xd3c1a5859b1656 0x17602e851f0a3a 0x90e46f811112d5 0x2052132ce9911a5)) (q (w 0x120a0fbc1f70fae 0xad60888a3912ba 0x263a166c05d06a5 0x17400742d180ba) (w 0x2602e8008801f 0x11421a4c05d0bd9 0x1745f5434b80ba 0xd4e02e84b8869f))) (q (q (w 0x2d6a1c4c05d1731 0x174390438b80ba 0xede02e88b0871b 0x32e21f8c05d1afd) (w 0x17436743fb80ba 0x104602e8e16881f 0x23c220bc05d1ba1 0x174757441b80ba)) (q (w 0x10b602e8430884f 0x2232218c05d1049 0x1741eb445180ba 0x4fe02e813e87af) (w 0x24620d6c05d0359 0x17422f445380ba 0x116e02e891e88af 0xc1222fc05d0cc9)))) (q (q (q (w 0x174715430580ba 0x11ae02e867288d3 0x352220ac05d0829 0x174592446f80ba) (w 0xed602e83b488eb 0x22d2201c05d0805 0x17407d447d80ba 0x5a602e816881f7)) (q (w 0x1ca220fc05d083d 0x174192448180ba 0x120e02e8582864b 0xd1a1a6c05d0699) (w 0x174188434780ba 0x37e02e80de8623 0xfba25cc05d0b7d 0x17409e43ef80ba))) (q (q (w 0x4de02e8136827b 0xec20d5c05d0355 0x17410543b180ba 0x1c602e80708417) (w 0x17ba014c05d0051 0x1b94475847b0346 0x12ee063888480bb 0x1a5c11c86590679)) (q (w 0x79417085cf0f02 0x92c0d782df05b6 0x143216fcaf51b5e 0x13cc07a433d876a) (w 0x30c21dac39f01e6 0x2122260c3310666 0x27cc18344d18b22 0x3c0c32f83c6860f))))) (q (q (q (q (w 0xcbc196806b079a 0xf1c0bd873e878f 0x5ee42481770eca 0x3a0a275c30502c9) (w 0x1a5c42886c509be 0x3045ea8db30222 0xba4188886889e7 0x13ac40b84f305c2)) (q (w 0xf1c39f823f1136 0x20c442484d110be 0x8e41f8417b82f6 0xf1e01f83110af6) (w 0x2c1c42884df1099 0xcc4197832d13ba 0x1ac0ba873e89e7 0x5ec3b2884909e6))) (q (q (w 0x25dc24e885082f7 0x8fc07c811f0e7e 0x5ec40b816506ae 0x134442f83c710d2) (w 0x2474193417b9092 0x205a1e3c5b903e2 0x139416983c7056a 0x217c198832f08f2)) (q (w 0x5ec170814509a2 0x184218417b90aa 0x21344458b07056b 0xcb40bd885109be) (w 0x134442f83310656 0x2a84514881682f7 0x1b3439f8663047e 0x2c1c49c806100d6)))) (q (q (q (w 0x13ce198832d01a6 0x213426f836110a1 0x217c0bd878909e6 0x26d442a884909a2) (w 0x205a0bdc4d110be 0xcae19585fb1742 0x8f4156853508ad 0x8a41708310855b)) (q (w 0xd8614c83210b9e 0xb841c581c906cd 0x167418883db0a82 0xcbc2c241c98af6) (w 0x1384281432f8662 0x134442f836788ee 0x1eaa279c17b0f56 0x5ee279817b0026))) (q (q (w 0x13ce42d85931091 0xc84418417b82f6 0x15042d18229047a 0x1c4c27885ef0792) (w 0x1b3436286a10dc2 0xcc4196843d0842 0x1406362828889f3 0x1462281c59310b5)) (q (w 0x24ea282c331065a 0x1fec424850308ee 0x134442f450382f6 0x37c27945038a06) (w 0xb4c42684f90522 0x5ec3fd84d910aa 0x13e4281886489f3 0x140e11c822489f3))))))))) (q (q (q (q (q (q (q (q (w 0x13e42c8858d10bd 0x35e438444f99092 0x14341e586508a2f 0x14664918511069e) (w 0x216a27cc4f909e5 0x212427c85930026 0x14761598c288a37 0x2ec21f88650eca)) (q (w 0x213474184210a0a 0x5ec3fd8331065a 0x10861738e46865b 0x217c12385490719) (w 0x1fec27981bf09a2 0x2cf439f450582f6 0x30a412b80bb047e 0x5ec3fd851b0f56))) (q (q (w 0x321c434451f89e6 0x147c148832b08fa 0x1fec0b088310a0a 0x2124268885f02f6) (w 0x16bc38586a10cc6 0x13e419883330496 0xc8458d81508657 0x239a198c6a10cc6)) (q (w 0x2724199c22900c2 0x38434a81f300aa 0xcc4366832d18f6 0x26346b380bb0522) (w 0x20c428d87ab0656 0x1fec0df885502c2 0x134442f84f302f6 0x16441e3885e81c3)))) (q (q (q (w 0x13cc07084d91092 0xcbc5a684c082f7 0x1243d5885110d2 0x13e4070801309b2) (w 0x2194279817b102e 0xcae0148a9282f7 0x13cc0bd80e109fa 0x3b1c092819881c3)) (q (w 0x5ee0de8dd5085e 0xcb6457808b1075 0x64404e862b07f9 0x15cc1e2806d00de) (w 0x2f9c6d78af501a6 0x1be07088d115a2 0x2a8404c843704b1 0x845bd84af1a12))) (q (q (w 0x204c3fb88050f06 0x234403788070f8a 0x25bc36286e701c2 0xc7434b869f0cb2) (w 0x16e02081f700b6 0xe440e0818100f9 0x71445e82210446 0x69c4f9822f03d2)) (q (w 0x53a037c16109c2 0x23204cc06d021e 0x140a046c061068e 0xf5c2d0409d836e) (w 0x96616984e48323 0x6b2197c1390fd1 0x7121a3cad718fe 0xbbc4a181e1056e))))) (q (q (q (q (w 0x8f4156816101fe 0xadc19243918182 0xe4476483c782ca 0x21743b9879700d6) (w 0x3a444e5880b0e9e 0xab454881610b26 0x8f41e34391847a 0xadc2bf845a878f)) (q (w 0x136c26c84fd0e8a 0x212c1e3838111b6 0x2a44156823d0722 0x60c0c2817302c2) (w 0x69c214417382fe 0xe06544814c830b 0xba417982f70c4d 0xc74079827d1142))) (q (q (w 0x1a8432686890a32 0x13c41aa86eb0a6e 0xe1421f8a9b018e 0xecc449871f0eda) (w 0x167440183c909fa 0x20e411c842b0cfa 0x1f6c0e382b70aa2 0xb4c440889510a6)) (q (w 0xe160af84f685ef 0x1ec0af823b0331 0x10bc51489a903e2 0x57c487850682bf) (w 0x232c15d81a700f2 0x6cc722423b8472 0x22ac0ad8cfc8723 0x8ee15d83910476)))) (q (q (q (w 0x19440ee833d0af1 0x1444455846505e2 0x32d415d82d312f6 0x69c11d80e90476) (w 0x5e402141dd84b2 0x7760ee84dd0306 0xac40dd8acf0a79 0x13f433e41bb8a9a)) (q (w 0xadc1a284708477 0x916122826313da 0x22aa131c5670441 0xf7a15bc5551476) (w 0x38c38784e5133e 0x754288897b1a0e 0xb4c0ee823b056e 0xb4c1e5891a81c7))) (q (q (w 0xadc071850c856f 0x8ec683834f12f6 0x144417882d303ba 0x98c2ce40e392f6) (w 0x76c0ea81df07e6 0x77e16980fb0bea 0x11c42bb837d1555 0xb4c2e085b10c06)) (q (w 0x299437189971592 0x8ec0ef8435093a 0x1182131c2f703ba 0xade0d385510472) (w 0x38c0ef826310ae 0x21ac15b42638476 0x77e07181df04c6 0x97c46c80bd0a19)))))) (q (q (q (q (q (w 0x8ec12c4263815a 0x17541698262856f 0x11c41be867c84c7 0x8ec16981dd0b62) (w 0x1d340ef82b10bf2 0x77e0ef82b1056e 0xecc37f42b79a26 0x2aec5ca433d8eae)) (q (w 0xc4c2c9875a869f 0x2a147488027069e 0x1bfc16681d50aee 0x15443ab833d0bfa) (w 0x16c42e082d3121e 0x3294381434f94ea 0x154419e85fd0dfe 0x17c42fe433d834e))) (q (q (w 0x69c65281f10cc2 0xadc19e834e86fb 0x77411d80e303be 0x126456940e385ee) (w 0xe120eec0e10936 0xfd422941df80f6 0x77215bc2d3189a 0x17bc079836d04ea)) (q (w 0x26241af84ed09e2 0x178c07688bf115e 0xb6c63f838c85ef 0x17f42a883fa867b) (w 0x1e420681e908a2 0x143c3b988c3118e 0x10d42c984e10026 0x9c2c8843f087a)))) (q (q (q (w 0xd9c23d434f89c6 0x138c013843d118e 0x20a21afc593069e 0x2ff471083dd1782) (w 0x16446fc89230052 0x18d421a84e105fa 0xd9e6c7834f06be 0xd9c1c2c5b90835)) (q (w 0x13841a7835f01c6 0x13841518b94869f 0x2e521a7c34f09ba 0x4c25a435f8026) (w 0x206c08a842c86cf 0x21fc170830b05d2 0x248c43f886113f6 0xa4415d8dc106ce))) (q (q (w 0x13842fb85fd0b82 0xc2e26e8871106a 0x15146c784e10b71 0xc2c27080e31b0a) (w 0x56c0d5439190fa 0xc2c1c883670357 0xc4c438843d10fa 0x9c26e8435069e)) (q (w 0x35444c430b89c6 0xd9e4378593069f 0x246cd800f0111 0x16a007c37d035a) (w 0xa44051856f0286 0x13140d281e914da 0x152c1bd821f0bfa 0x124c2d882cd04ba))))) (q (q (q (q (w 0xcdc1c78487091e 0x11dc4b683f31baa 0x114a02dc2d30742 0x22616984d30602) (w 0xbe43cc81150b31 0x3e455286710aba 0x198c371849d05a6 0x28e37089590dd6)) (q (w 0x3bb449287a310f1 0x180c17082e90b82 0x265c37089590c12 0xa446b341438dc6) (w 0x28c49282e1063a 0x50c37586a104be 0x1bc2051c49d014a 0x3bb45d08ba30522))) (q (q (w 0x1bac35080a50146 0xf2407184b88147 0x28c27684ef19de 0x1274273847905a6) (w 0x50e3ad88888147 0x98416685b107f1 0x6644f08b670a1e 0xe3c24781bf037a)) (q (w 0x32dc12382330b72 0x24340d3892b188e 0x1c42fe421f8afe 0x128450182290522) (w 0x2e5475282ad0a8a 0x196434b806b09be 0x1e4c41080ff161e 0x21c43a484e10f6a)))) (q (q (q (w 0x29b46d242f989b2 0x34c4d6862308ee 0x10412b880509f6 0x1ed43c9882101fe) (w 0x222c32c869709c2 0x136475284df172a 0x3694388806e86f7 0x1c9c501800d100a)) (q (w 0x13843da80410522 0x2e5444587931042 0x3626c8ea509be 0xdec114823d0941) (w 0x196434b806b001a 0x1e4c41080ff161e 0x136443884e10f6a 0x3626c874905f2))) (q (q (w 0x231c4f2843d1205 0x85c1d8406f8b26 0x133a10bc4df01ca 0x18641f884a51976) (w 0x337c516813d1116 0x219c26c85910346 0x125c72d806f05f3 0x3fc1e68977153e)) (q (w 0x1f043ce87530866 0x138426f8041105a 0x30643d4437b801a 0x2bba1bec229047a) (w 0x28842a088e3141a 0xe4626c84e10b3a 0x15dc2bd8b8d0f85 0x1ef4468837d0722))))))) (q (q (q (q (q (q (w 0x1bac35087a70efa 0x10421e84e109e2 0x26321c8c00d09be 0x6fc10f8b710a76) (w 0xec63c187990743 0x38c477683a10fed 0x2cf403780bb0762 0x137c02084e100d6)) (q (w 0xb9c082406f8b22 0x3fc082c0a50176 0x1cc43a787391542 0xe44374806f0e76) (w 0x1bac33185910b26 0xdec006843d09e2 0x1ce2037c4df0082 0x1d3c5598983020a))) (q (q (w 0x1ccc07f85930772 0x41668783cd0e76 0x1041bd843d00de 0x1be00684e109be) (w 0x1b9c7188deb16a9 0x20d42668b270c62 0x34406587ff02c2 0x137c02080bb01a6)) (q (w 0x11e470587d310e6 0x13842b9878d1036 0x24dc6c2437b81c2 0xb2a1c8caf71b1e) (w 0xfb430b85a705c2 0xd740e780010b82 0x1b0435883910a46 0x1aa419f86670dea)))) (q (q (q (w 0x1af45aa84970952 0x23ac4bf86e10846 0x196c32e86590d1a 0xf441bd814d1306) (w 0x382c43983c9079e 0x15cc3c6881b08f2 0x21f421e874309c2 0x137c020800d00de)) (q (w 0x1334593400181c2 0x34c3ff8161106a 0x13c448586e70176 0x15cc43e843d0002) (w 0x11e40378e0b1036 0x3427084df0082 0x92c21088348003 0x2ec3ff86fd02c2))) (q (q (w 0x198c3198aa115a2 0x10d41b58e5c80df 0x172a0e7c4f109de 0x17041368bc70d6e) (w 0x1c3417786070042 0x13a41b586a902e2 0x21cc2f18435086e 0x1d0c1e883cf0fa6)) (q (w 0x30341c442ef81c2 0x13b443f849706d6 0x73c1e482ef16f6 0x1bac395884b0f1a) (w 0x206c3c6857300de 0x137c02084791c16 0x400684d909c2 0x12bc7798a4080df))))) (q (q (q (q (w 0x14d46cd41cf8b8e 0x2ff474882ef8052 0xbbc3cc435d9c06 0x380c1ae84af0f2e) (w 0x164c2788591086a 0x137c1a1436b9cf2 0x143c65b88c28687 0x380c08b83431b5a)) (q (w 0x10d408284f08687 0x1042c885930686 0x400684e109be 0x1bc24b836b00de) (w 0x1682082c00d0002 0x380c00b82330b0e 0x15dc5868e92802f 0x1cec00b8171183e))) (q (q (w 0x10d41e48d0f079a 0x1cac08284ed09de 0x1bc000800d09b2 0x2ec37e82c0820b) (w 0x2a84718824b15a2 0x1cd43a5802101fe 0xf34686873b0e66 0x13c2010c0e11a1e)) (q (w 0x1dfc0a7810d0a72 0x290425587950f0a 0x13bc0e782ab095e 0x138426f80410042) (w 0x198c0378001001a 0xf2010c0e1020a 0x20c31081cd0c6e 0x25c08680d1010a)))) (q (q (q (w 0x1ac5878b3d074e 0x1e143bf87310962 0x3b423c8a7f0f2a 0x41431f866300de) (w 0x10ec27780210bfe 0x10400684f1086e 0x2d1a01ec0e109be 0x32c03687350e96)) (q (w 0x2a847188b0f01a2 0x2f5a036c0e101fe 0x1cec3e484d700d6 0x1b6070806d1046) (w 0x18b40b0822b0f51 0x1e84128824d0f4a 0xde46c840978f6e 0x1e940fd81e319f2))) (q (q (w 0x7404b82810592 0x20c114801b0072 0x4bc098862b010a 0x125c08b8103020e) (w 0x13843d087a709be 0xb3a00dc0e10cee 0x25c31682cb03fa 0x1ea201cc7b70f42)) (q (w 0x71c1168c5911fe 0x28e413540398072 0x21460c81330f52 0x45c00d82eb0072) (w 0x6e27087a7092e 0xb3c176859103c5 0x18ac08182550596 0x19dc00d806500d2)))))) (q (q (q (q (q (w 0x1e843db873309ae 0xf4256806d0f4e 0x13bc21a8497022e 0x138426f804109e2) (w 0x1a840378001001a 0x18cc344863f0cc6 0x6e0708021020a 0x11b41c482d11819)) (q (w 0xf241e680170e82 0x400680210036 0x92c210400d80de 0xb040b086fd0e7a) (w 0x2a847188ad10176 0x1cec399873101fe 0x1fdc28e89e4802f 0x2f9c71885930176))) (q (q (w 0x6e0358b0f167a 0x1c45498cbb0b69 0x2764468837d190e 0x136426f84e1139e) (w 0x1bc00d87a71396 0x198c31980170d42 0x104000800d0dd6 0x1e0a00dc4e109be)) (q (w 0x164c4f280bb0a3a 0x1ac5878b3d17ce 0x18cc00b801b14fe 0x1bc00686eb0cc6) (w 0x137c02084790002 0x13640c3800189c2 0x10fc278400d89c2 0x6e2c98772802f)))) (q (q (q (w 0x8664e8a1f0d31 0xac45d781d90509 0x143c0108d8e8073 0x50c0bb830a807b) (w 0x7840668e8b04de 0x138c03c8889081a 0x1644273880b0fca 0x3a4424e803d104e)) (q (w 0x22642878d8f02d2 0x16ac3dd406581c2 0x5a4748849d00ca 0x143c6c7803d104e) (w 0xa7c4a640659132 0x1a626286ef1192 0x2b4403080f9068d 0x604000406d97ce))) (q (q (w 0x29da041c17700df 0x1082042c2970182 0x109204bcaa112be 0x32e1dc83bd1aa6) (w 0x802066c1bf130d 0x18c35086630c9a 0x3845ff88f30d9a 0x346264853e80c7)) (q (w 0x2994136836d03b9 0x1b842f585ef09da 0x2ac432e865911d6 0x18aa076c14d1216) (w 0x384351410381c2 0x41e070833e820b 0x1f62097c0e10d51 0x384357413181c2))))) (q (q (q (q (w 0x5c6070861c8267 0x374a0c3c0e108a9 0x38407741c781c2 0x44e070811281df) (w 0x10220cac0e10329 0x38410041cd81c2 0x7660708ce0839f 0x9ca001c0e10005)) (q (w 0x3840a441e381c2 0x7ee07087cc8293 0x245a070c0e10769 0x1a2455741fd865e) (w 0x8062e086eb07f2 0x289a115c1610945 0x1064020422d82c2 0x10e26e8042849b))) (q (q (w 0x220a12ac161180d 0x1dc6c7415582aa 0x9ae0e1866a80ef 0x9be069840715a1) (w 0x54436283bb0849 0x30c4698b410512 0x11a412b42738792 0x137c15989c90376)) (q (w 0x22443748812853f 0x30a40308ae68557 0xaac74882b3053e 0x21fc27886eb0cc6) (w 0x22bc27087c309be 0x3f456342c989b2 0x245414289eb0332 0x10d416440fd8566)))) (q (q (q (w 0x114109877b06ba 0x13843e184df1122 0x148c26c88af10fe 0x380c0e240459d22) (w 0xcc2142c1f1047e 0x5c69086eb037e 0x30c0b08847174e 0x22443bd82a504e6)) (q (w 0x58442388d310fe 0x1d5411f805484e7 0x35c06d8b3d12ca 0x8fc37d42c98176) (w 0x259432c80550dc2 0x21fc06b80db0592 0x1fd41238bfc8593 0x3a440df82c91afa))) (q (q (w 0x22bc27087c304e6 0x136426f804504ca 0xf041de8be6848f 0x224406982ab09e2) (w 0x994457887f1026 0x1f0c12384d9008a 0x382022c4df09c2 0x5c409842478536)) (q (w 0x9f42e2825304cb 0x53c0308a2884a7 0x83c18e86970cb2 0x211c3fa88b305c2) (w 0x16f40ea829102c2 0x756417879f01f2 0x2f409081bd12c9 0x16f412f81d50f86)))))))) (q (q (q (q (q (q (w 0x1f9a0eac82f0f3e 0xb5407c8a3500c2 0x7f428b82e1041e 0x5140f882d91596) (w 0x20bc12f816110d6 0x7520fecbfd0522 0x7f43e180bd159a 0x20bc12f870917fa)) (q (w 0x8541c98e9083ab 0xa2a0f6c1ed1166 0x16612f87cf00b2 0x14342618a9904b9) (w 0x1a5c18f82291452 0x196c32c88a1136e 0x25940a68ac700a6 0xb8448b860b01f2))) (q (q (w 0x1646b380bb0c22 0x211c12f87cf0516 0xb4c448405382c2 0xb8407c85e50186) (w 0x1dec0f282d9122e 0x75415982b10fea 0x97c16280530522 0x14e43f8161108e)) (q (w 0x98c0ae8c6b0505 0x2b412f87eb0516 0x16f202cc04505a6 0x48c090815d1c22) (w 0x7546bd8c6b03da 0xb4c02280ad00b2 0x14c3e1825f058a 0x16614c8b3e80a7)))) (q (q (q (w 0xb0a091c58d17f9 0x19ac0218d2502f2 0x584003802d005e 0x143429e82fd034e) (w 0xc459c802f0062 0x176a018c21f005e 0x19ac018845303b6 0x1c017802d1a4a)) (q (w 0xb626d84d909fa 0x2cda018c1790085 0x36c584877b0b8e 0x234c091826b07ce) (w 0x124003887f0f86 0x136c02084dd09b2 0x292021c1c3005a 0xb408881c307a6))) (q (q (w 0x6a40c9897281b7 0xba42e1826b1346 0x36c3d487c111a2 0x1c00281610086) (w 0x10e26d804109ba 0xeac67280630ec1 0x2c2430080bb0e76 0x1c776858d04d6)) (q (w 0xb426d804109b2 0x20543e488230386 0x137402187a702c2 0x9ac05d89408087) (w 0x1d1c2c6822900d6 0xba45848a13044a 0x207c41c87b310de 0x5840e180431142))))) (q (q (q (q (w 0x13640248007000a 0x3a42003c02d09ba 0x784114883f1432 0x4440de8227044a) (w 0x12426c81611d8a 0x13744e58007005a 0x1e0038ec9000e 0x6f463c8caf0359)) (q (w 0x22021c02d000a 0xb40028c790476 0x1e0218033000e 0x93442181f1027d) (w 0x210c068402d9b96 0xa3a019c1c3006a 0x136c1ce803308fa 0x109a019c1c3000e))) (q (q (w 0x1c0e187eb0e4a 0x1d458440338066 0x10e0198d8e806b 0x3274489850f0e49) (w 0x1c01981bd0086 0xfaa002c00509b2 0x7c0a440078b82 0x1b2c07a8091084a)) (q (w 0x2bd4343864b0c62 0x6408940338182 0x10e02380f50122 0xdbc00c849b0399) (w 0x3d407984ed09e2 0x11c343864b0dce 0x304605827d1562 0x6408780e0808f)))) (q (q (q (w 0x53449684ed09e2 0x192c31886e701ea 0x169c55340198182 0x41c12d810f0936) (w 0x1904321867902e2 0x74049840b016e 0x9b407a80f306ea 0xdb4129819480c7)) (q (w 0x13c408780230936 0x1bac0a6892d09da 0x18c323864d0cb2 0x282c2f7827f04da) (w 0x11c00c871b0d0e 0xea00cc44d0182 0x2402011c36f0102 0x243c0cd403b9a8e))) (q (q (w 0x66c2c8884a80c7 0xcd429f406b8dda 0x219c2e1860280eb 0x125c25f834912ca) (w 0x1b7c26c84950416 0x3e408880ff10a6 0x1a0c3468997059e 0x15b406985770502)) (q (w 0x86c058806b0d56 0x67c0f08075035e 0xcdc1a283390682 0x1f1c03182510336) (w 0x1d613b841d0f96 0x4443018a1d059d 0x1f843558577093a 0x136c271856d0fba)))))) (q (q (q (q (w 0x219c4b285c309be 0x10403588cd127e 0x67c0f0825100ea 0x1ae0cd87cb066e) (w 0x67c035866f0ff9 0x18a035c19b066a 0xcd40cf806b0cde 0x7c43ea40638336)) (q (w 0x212c0cd406380c6 0x18e03186ad0b26 0x18a035c1f31b75 0x1d60738c7b002a) (w 0x273a040c4e31961 0x15ec4e740918b72 0x12341a58ae28127 0x24444d8c588163))) (q (q (w 0x137c04089cb139e 0x474230408189c6 0x964060c8cd0a8a 0x17fc26d84e309be) (w 0x11842a8818881a3 0x3b24088808f1096 0x143c2dc8db5193a 0x137c12c80d11b1e)) (q (w 0x17fc04084db09c6 0x164c060889881a3 0x9642ff80d110de 0x30626d84e309be) (w 0x2334246834b1945 0x143c0b48e9081a3 0x96406080d11b1e 0x30626d84e309be)))) (q (w 0x24cc2d386931d89 0x78476482e913f6 0x115c2068c9d107e 0x5a474885b91b6a) (w 0x3461488d8f0a1e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,986390583445758096),(1,143617366974359995321851920390),(2,15100993671),(3,124252666609747),(4,11544100999),(6,120409006768272),(7,9187537013379595337886),(9,15503450227),(11,1585320400987488281),(12,164713282907300581937537245383196120678425),(13,126454038388760),(16,8670987648018593267827),(17,1188994835135143942),(19,14362787926),(20,16711999665),(22,963873136876511318),(24,123707944280178),(25,122516275364204734410660073199990443573273),(26,11141259399),(27,14564114486),(28,1121515067021910185),(29,129206173663400),(30,1035947773613490291),(31,16979959863),(32,14362820694),(33,26127463994133958726140578879988668452342176333839),(34,16913227900),(35,16617317566374688207582504735411003417),(36,2072801),(38,52174531574135881825911143057186021425),(40,2332739577330310856690096788619295),(41,1135009922716500082),(42,11812520075),(44,7626953570371634206016490975977494),(45,22747239882981133873975644872485454700356066754650),(46,106696854220017049692463160),(47,12618117929805699014681),(49,94018043199622),(50,69521278227975675856035919),(52,4584366846802286467535990459908150),(53,129758144454795),(54,10552596058884471709727),(55,986394433749745817),(56,75264155675698347843649680),(57,623996738956549883844738269240),(58,7932924208294927843466),(59,15705325740),(60,1058472368484376715),(64,1761310),(65,120409476776089),(66,37783174906860529969782809),(67,824242854582894678),(68,539800496930583644039686439026),(69,139102583791803),(70,11409694735),(71,3579082731498452017178),(72,119858378555422),(73,139104127008798),(75,2398342469450127876118),(76,1288079526508879883),(77,4766908530817115286564888622915607),(78,15503532174),(79,2028471242300489109506482273075206),(80,139104597401693),(81,579425760603833660335813566555),(82,15503646784),(83,616563961856321681208038318158),(84,41210814433556603670356409465697288326),(85,1117021912754675832),(86,8338910223695779127410),(87,71032915280008503389905010),(88,9187577554024458109104),(89,9298276029017134923869),(90,9335174024612338540658),(92,121506505072786),(94,1058448728715944075),(96,9187446923794123071580),(101,26599578129825671523065878),(102,1040432129908039794),(104,616563660842360896910479032351),(106,15503933530),(111,15503655095),(112,3122240456195116118808366857724225041658363910),(113,136903828775026),(114,837770698042974323),(116,15704924332),(118,164715609117155299606559870837244756705302),(119,14351814606019314769930),(120,75264155630644206876426385),(125,15705227433),(126,76171514100665328936083609),(129,1841990940500246534),(130,1787984033285242952),(132,9187518997881440100524),(139,1139547609688113266),(140,66195846789364493908664454),(141,1022419930287661190),(148,8634085138928023609435),(151,1824012830304206920),(152,1747451636638908488),(153,1837523629186318408),(154,8670992131822111547446),(155,9335174026811563065458),(157,11879678030),(158,9335110974217756622962),(160,15791448857819310727199),(161,8486511197880870289497),(163,100616723685511),(165,31133418919791602167889937),(169,123706602225743),(170,6937138747480824195424324179132471),(172,37783396492984790827851801),(175,8670811984541502226546),(176,1581239),(178,129205234262192),(180,139103993348314),(181,1135035759427330109),(183,5111783784990468774220663446708338),(184,1751918947952836614),(185,136904970084545),(189,8670987648568349089959),(190,710612342524821478048868286486),(194,1058472368484516013),(195,7626493056676983223126425174900808),(196,14631141544),(197,1121523315909173362),(199,9298280536464919437427),(200,1062966073312542865),(201,9150296712868308394014),(203,8043600154838469697559),(204,873790146729820294),(206,873796743799586950),(207,124804368777350),(208,103670001262959567227592760),(209,1117021365481447511),(210,873793445264703622),(212,9150296712869919252510),(213,15637774495),(214,11544101006),(216,1751956332824813574),(220,100616656593031),(221,1121523315171057833),(226,1035927981665894568),(227,15053106169082507141192),(228,626468691428434199016477564983),(229,8486511197882950475807),(231,3568508561317665567577431767834423411974782986),(233,100617193595030),(236,23575307942155871548686342),(238,2515308503280075556285756197109812),(239,71031550081320614410403954),(241,7869884441453394024628792597020689),(243,1053944578997272718),(245,869298644482130088),(250,3579064714900919279638),(251,1135012671697158205),(253,14315123814493904920648),(255,103367622080973234130591759),(256,106695451740485815003176982),(257,139102919172151),(258,7870515857365382719099762832277538),(259,8634089641975949262962),(262,1053969320357929080),(265,436896997912600601),(267,69823546594419266970394739),(268,9335174018013792149618),(270,136351992373368),(271,15772082349),(277,869298643206905910),(278,869298644482064438),(285,16711950505),(289,3357676757270472679446),(290,9187487472684585263256),(291,25577627984503713000143540547558546620623458746374),(292,11806790008317569146936),(294,14362714198),(295,1044962122311319761),(298,106113408614416),(299,127005942538416),(300,123159933337714),(302,124258908258418),(303,102816619585650),(304,100617327632498),(306,247613398103517339262421909510),(307,1040434330676306035),(308,128658363981939),(311,3210102802481504575514),(312,14020966716625669070901),(316,477898052143236709364611104790),(322,616565172442496890606235885713),(323,15503532147),(324,15201053931985456078873),(326,8634085152670979055647),(334,1139544861378568360),(335,9187519000630084706446),(337,127008627179616),(340,8523413693229826498733),(342,136904970133697),(346,129205636759567),(347,1058470171877269618),(351,11611226271),(352,819734300642762767),(358,116561924391106),(363,12550774943),(367,51511378028583479249581766634564411423),(369,1139547609687883890),(370,9298276034515633184920),(375,136904970133672),(376,16376160370),(378,963870386419859479),(379,34349213789589286144488206657663754283497449267222),(380,42041865976274467245095017415485087823),(382,16712024297),(383,15570853990),(385,1058472918575595655),(386,851283145722757277),(387,9150454355355189354648),(388,4543799557759496850596632258363447),(389,105565331382361),(390,15939103901042480971832),(392,139103993036976),(393,1008923974476439630),(394,106664910200985),(396,121510599082160),(397,1139539913844588713),(401,6346436652964566917135),(402,106115557187752),(403,129207247405224),(405,16711999696),(406,8265105218154795892800),(408,15975628001108501454870),(409,6530791452577781506070),(414,846779545558401166),(419,129205166882958),(422,127008693911720),(423,14630568026),(424,1121523313090437255),(425,995415927595483293),(427,129205234262170),(431,123155973562464),(432,11807055747080574738487),(433,117661167575174),(434,127007553093801),(435,1785946),(440,75264155630653003170947187),(441,170980568399952),(444,8523359632991196610675),(447,136903225057464),(448,2213875024314985824278),(449,3793263718511453111298992850067481),(450,1058465770475085938),(451,3579082724898160951313),(452,1121515617918664857),(453,1139532215182966941),(454,12013895848),(458,12618009843414642122777),(459,12886401088),(462,8523359635190219849843),(465,15436890285),(466,129207314784426),(468,1017933376915390550),(470,129207449002171),(471,5111781304270628294481474390442040),(475,76473745632143924662911090),(480,10588867995857488306198),(481,1400651923061030938),(490,1058472917837652138),(491,116562259886225),(492,1139531113858744375),(493,139103993143472),(500,129207784661197),(502,12470512453668838203410),(503,1139547609755230417),(506,1058470171877269673),(507,12987070844371909402653),(508,134154512908402),(509,11544125608),(513,100616857919638),(514,981886983951990811),(519,1135043457083310194),(520,129204160364703),(521,64684246675837116960096270),(522,1053944579668443308),(523,101167352086696),(525,94569275580530),(527,8671010165468115255410),(533,1121502972125511849),(534,103366643744922),(535,15772180667),(536,129205636759694),(537,1116971880478400527),(547,129757875871910),(549,1099002566376079474),(551,1441281085924712504),(553,981902378055041138),(555,1121502422503915692),(556,139103993200816),(558,127005875372202),(559,12550660235),(560,76171514159212123890516140),(561,1121524412534538294),(563,86871284777103),(564,11879669928),(565,9335174026810556432462),(567,11544101031),(569,100067102228534),(570,100617327820966),(571,129208120270962),(573,16644915320),(574,1466545),(575,1022573837773095336522956595222),(576,136904701214888),(577,1117022462242324622),(578,134155587002482),(581,12617969311018801094687),(602,15436456051),(604,136904701509800),(605,11437526309087280939033),(610,7158178972145177116786),(611,118209782292633),(612,15705333875),(613,124808731189362),(614,864776895597092923),(618,9150449851754554531870),(629,1058448728581800093),(634,12765664862997775466522),(639,136904701509805),(640,12655403249813537955865),(644,129207851475113),(645,134705409843314),(646,15705358563),(647,15436898419),(648,139104933027954),(649,1666451723256750181),(650,206716307021912),(658,8671010163816297185394),(661,1139547609016713330),(666,1121525515335106733),(673,1621353597059530792),(681,15201053931985523187737),(685,15436283928),(690,34759975017706603835285526),(696,1117021912754765944),(708,1139547609687761010),(709,139101979648157),(710,129208120197234),(714,15570673806),(724,15975938820410081550392),(726,13651113095329869389874),(729,11806479223652350386231),(731,1017928977057505394),(732,15772369069),(734,842273746773524594),(740,1121523314298642585),(742,1139539913039290541),(743,1441218405574606903),(745,1058473471284658290),(750,1139540462795399282),(752,138555110105300),(754,2398346976348290105366),(765,11806974659751722885176),(768,837770146273615987),(781,9335110968169905864818),(783,13651153631026661179442),(786,36574286205931623916429337),(788,6937198168602709920719459677266008),(790,15089887040847405711394),(791,3449143),(792,3514655),(794,15705047104),(796,3285257),(797,309521584070549423609117614102),(798,1139517370165207197),(804,3449113),(805,3514649),(806,3547417),(807,1135044009322422387),(811,4612122915974116999197),(812,3383583),(817,3547423),(820,36574249204354882658844697),(822,1139547609419415666),(823,127008761233591),(830,16711811241),(832,2892087),(834,2066283061724846407694),(836,3547447),(838,3416379),(848,3547457),(850,1008923976825790611),(851,11342585991),(857,1116998272918601785),(860,981904030141407378),(861,1292661194280861752),(866,3383639),(868,34760196396652087829258262),(872,1040455771018903687),(873,37782289463144991978414102),(875,3514715),(877,1589839392301080632),(883,3514721),(884,13023797680640209903647),(891,708177872841491411419981119575),(892,9298280538115193307307),(896,70125962426643834552836167),(898,3416435),(907,127558852821161),(908,127244054745456930695086105),(911,1121508470421790873),(913,1135043460707270770),(915,1441187618846343197),(918,3383667),(936,1139547057784463475),(939,136903694876841),(942,94569275523096),(955,129205569806478),(965,4464359791307088150553),(967,1288108112200589337),(973,37783396443450693088903193),(975,842273745968218226),(991,986394433817034909),(1009,15532703502249109282872),(1012,846779546565165170),(1031,71031550081317866168205446),(1051,138555109695602),(1055,15436611648),(1056,1040455773099319430),(1068,56524034345510701504708722),(1072,1135026959375114318),(1073,1135035764461666505),(1085,1121523315976618157),(1091,37782289539703984942719001),(1093,15772475561),(1101,129208119853225),(1102,29319698108435135673352214),(1107,606662256222175263997708968090),(1116,8523418181985845526698),(1120,15906201768),(1122,1067481220227973290),(1125,1121525515335049330),(1126,16711999683),(1128,10604134430),(1131,2629919),(1134,1135031908989550671),(1135,1288079525166702614),(1136,86447346669393529881427990),(1138,238056146214968),(1140,846779546498056307),(1141,3449209),(1142,8707800018039761018936),(1143,8707800018041640067128),(1145,34759975017706601956188174),(1146,9335169523210190692467),(1147,4464634536726706651192),(1150,4464580488031405129753),(1151,139101174341747),(1152,129207784521896),(1153,3579064711049407315982),(1155,1116998272919207993),(1157,3579064711049407315990),(1159,107214867447922),(1160,309521584070549424160954171448),(1161,129205166981262),(1163,842273747041992818),(1168,1288079525166702606),(1169,1139547610493419634),(1171,11437526296992653131814),(1172,6899902032168378056819),(1175,139104596893867),(1176,2629947),(1178,3247018808625449869326),(1179,139103993200809),(1184,2398346971950243561486),(1186,127005405561001),(1189,1139513522008596634),(1191,1121520566325100658),(1193,1139547605325471858),(1194,157239759593494),(1196,3383643),(1197,13651613032275862511698),(1201,1044962122311319752),(1203,1116992773347090489),(1204,8117553796212875288733),(1207,3383607),(1208,36574286156372784414244886),(1210,8486322015906839584791),(1212,284752808613717738307371589654),(1214,8670956105778502656114),(1215,3449175),(1217,3247018808625449877526),(1218,139102986281117),(1221,37783396492987538466070557),(1222,127005875388566),(1227,3416445),(1228,9150593972441799458873),(1229,284752808613717738307371589657),(1230,7896075761092322623542),(1234,842260551895662620),(1235,15772369064),(1236,129205167063206),(1237,1139539913039519931),(1238,12953551032),(1239,15772475610),(1241,103366643630131),(1242,15772475617),(1243,3416411),(1244,15100985398),(1247,12765664863547799822362),(1249,1053962170041901149),(1250,15503769769),(1253,15436333086),(1255,15704768542),(1259,15503745190),(1260,136904835317790),(1261,15436791894),(1264,1117022465396441256),(1265,136904701337773),(1271,1135030266030686301),(1274,12618117929806504124441),(1275,128653330079772),(1277,4612208486566060326968),(1278,3121463),(1286,9298275992726473170974),(1290,76170997470230225832083610),(1295,129207784136843),(1296,1062972671053398160),(1300,129205167063182),(1305,37783396411922745173434393),(1306,12684992654),(1308,11585073225236054728730),(1310,1585320401054588943),(1313,8670960626972128403595),(1314,1134973634403524686),(1315,1693481561116835896),(1317,4464634536726975143992),(1318,1396207697464320022),(1319,128653061644312),(1321,129758144512187),(1322,75264155684704996470218931),(1325,1116998273120706712),(1328,13872496542762007986201),(1329,113643639274792352479641625),(1330,1585335794821455960),(1334,129207784415405),(1335,1058448727910523015),(1337,1139535512979595432),(1339,37783174906860530037088278),(1340,29319808829440772280672285),(1341,1288077324264357913),(1344,37781330205426611837419534),(1352,16980582593),(1353,136904701509808),(1354,4462672391594907445082475408384022),(1355,3579064714900986707990),(1358,136904701354157),(1361,3579060201952221806617),(1362,12765709902292852490266),(1368,2066283061724846440470),(1369,3247018808627060531226),(1371,127008761110697),(1372,1585333595798102089),(1375,12617969311018599497743),(1377,1589839395724034140),(1378,37783175050993312446734415),(1379,120409074057355),(1381,129205167079578),(1382,1022417731398590602),(1384,1288077325875011610),(1387,129205167005838),(1391,3579082731499056414794),(1393,136905574113496),(1396,12765561280205473407007),(1398,1441218405574606873),(1400,129206375022737),(1401,15237447501882203758617),(1407,129758144512075),(1412,11141259406),(1422,106665581437101),(1427,129361814882671981649944602),(1431,12765583798204147130397),(1432,1139544860908806301),(1433,12618009843415447429145),(1434,873795096142897298),(1438,1288072926217814033),(1440,10589367913558135283737),(1441,37783396497488939070218296),(1449,235851754438736),(1450,1585333595798208599),(1460,127008761004201),(1465,36573585126071831024336951),(1466,571996609764109550677930729494),(1469,1585335794821431325),(1473,139103993348283),(1482,15436873824),(1488,1441220604597854264),(1489,1441220604597854256),(1491,3579060207452397232153),(1492,1008921229120831632),(1494,1139539913106366621),(1495,1121523865061089449),(1512,106115422945453),(1519,75264635291046463315312792),(1520,4464634536726975152184),(1523,1288077325875011598),(1532,1585333595798167632),(1534,16913350780),(1535,12618090910408166268950),(1536,12618090910408166268998),(1537,37783396492985339442855992),(1541,2066283061724846432270),(1547,15704965174),(1553,126456051654710),(1554,15436529718),(1556,127005942538390),(1558,1441187618846318617),(1559,873778601589293190),(1568,11437499272096421175334),(1573,136904701657254),(1574,129207784399021),(1575,102266125484090),(1579,873801694353686701),(1580,94569275572254),(1584,100617260572807),(1588,873793446607052946),(1589,102816283992218),(1590,1040455773099180166),(1593,12416532649),(1598,139103993348269),(1600,1116976276981891161),(1603,139103993397424),(1614,1058470171877269642),(1615,129207784521915),(1617,136904701575352),(1624,11879563294),(1627,15772434605),(1630,15906218150),(1631,1053944579198648486),(1633,1135035764461805769),(1634,136905037242544),(1639,139104597401788),(1645,15503999145),(1655,1117015867252736089),(1658,8634085150470546735193),(1661,1058472916629209118),(1666,67707852749232456374354064),(1685,37783396492990288788676637),(1699,15235121320),(1702,9150404784419448447030),(1703,9150548930945954291766),(1704,1058452577677959344),(1713,8265010643666361106462),(1715,127005942538418),(1717,8080547705428643233947),(1723,11437499272096421175318),(1726,100616656593046),(1730,11544100942),(1732,981870484633411611),(1735,1917158),(1741,11812569256),(1742,12953419944),(1744,11811512359),(1746,123156846411872),(1750,126455381295206),(1753,1441187618913443865),(1754,129207784308875),(1763,130307631538349),(1765,15705227350),(1770,129207784661131),(1772,837770698042949747),(1773,14362746966),(1775,1040455773099180175),(1778,117661771554950),(1784,1121524414950457434),(1788,15571148995),(1791,1058470169796780186),(1793,136903694557337),(1796,127008761127081),(1797,6040436766),(1812,1008926177661296793),(1828,119858311528538),(1829,1139539913844727977),(1831,1116976276981882958),(1834,6040502350),(1838,1134992874514653262),(1842,9298140900131283918875),(1848,869278292845461520),(1850,10552519480646496935958),(1855,9150548933144977547322),(1860,8634040080387332194393),(1864,16913318012),(1871,8486484127351483146333),(1874,15705309280),(1877,9150593984536695742522),(1880,12282306699),(1882,34760196392146838866862102),(1889,1917031),(1890,15436824666),(1892,15436562490),(1896,12282314921),(1897,136355214311597),(1902,16644882552),(1910,15704997946),(1916,3394610782212584628246),(1922,571996609764109550677863374870),(1925,15705260122)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2083882 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36e29a889b0901 0x312c704858708dd 0x180c06d84c917fa 0x170427786e3132e) (w 0x331405883c90aee 0x30406888cd1526 0x136c27182590102 0x143c1fa40b189be)) (q (w 0x1c5c6c740c19136 0x164c74f40d18992 0x321c06dc8611d22 0x6242a880d11136) (w 0x136c27184df04b2 0x18f443040d18162 0x3b0c4e1828d05fe 0x2c406885b905fa))) (q (q (w 0x2c604084db09be 0x8cc068c2390311 0x2c605880e789be 0x41e104820f05b9) (w 0x16e4014889b1b49 0x137c0588ea5172a 0x226c0c440b189b6 0x3a942dc8b950227)) (q (w 0x16e406884db09be 0x34626d84df1d4a 0x2d0208ec2510f15 0x48e48189210792) (w 0x120c0df857b1b1d 0xebc0918061044a 0x21f43b48e4f054a 0x88a091c161106a)))) (q (q (q (w 0x62209fc4831182 0xba4266887f0c7a 0x1844908631164e 0x48c06e84c7027e) (w 0x9644258e55106a 0x20405880d101ce 0x107427184df09b6 0x6fc65f40dd82c2)) (q (w 0x269a091cd8f051a 0x39c06e8123098e 0x137c26d8081058a 0x5a406d808e827f) (w 0x5262c9850f1132 0x296c0aec89b07f5 0x4fc0a4825708ba 0xb1412c80dd0246))) (q (q (w 0x20405880d101ce 0x58427184df09b6 0x22640ae845c81bb 0x101478585930b72) (w 0x39c16280dd0222 0x37627184df0102 0x302c13e83bd06e5 0x65c3b68c810536)) (q (w 0x4c2091c803113e 0x3bc22484450956 0xba453b8c0313f6 0xa640e48e650b86) (w 0x94409181771072 0x22543ed889f1006 0x101408688531e16 0x48e16281111b12))))) (q (q (q (q (w 0x4c651c89310b9d 0x3c2c2dc889b1c91 0x44a09fc59300ca 0x5dc3ba41138b72) (w 0x52608986350f32 0xa3465f81b70311 0x7ea0aec4db09be 0x1b9c04c8ab901de)) (q (w 0x12743f988bf0c62 0x249c6d082ce8133 0x262077c6870d22 0xb840ae80ef0622) (w 0x52414c81311562 0x16441628251023a 0x23c24f859300ca 0x39c06e8123027e))) (q (q (w 0x138c12c80810162 0x26606884df09b6 0x20342dc889b08e5 0x264089847a827f) (w 0x16442c98065027e 0x2c406880e701ba 0x138c26f84db04b2 0x7841e18c408133)) (q (w 0x1841128223035e 0x20d40778631029e 0x1ffc128887d0d66 0xf94224826481df) (w 0x13b427783990096 0x1b9c0a78ae9165e 0x12e24f86310dae 0x88414881af04f5)))) (q (q (q (w 0xb3c17081e10652 0x94434386911472 0x12c0bb878c827f 0x9e406780c9027e) (w 0x1ffc08e876901de 0x395443987d310fa 0x39c06e81230132 0x138c26f8259083a)) (q (w 0x344058808109b6 0x6dc0f281888097 0x28a411282231b1e 0x137c318814f00c2) (w 0x266025881b0102 0x3264a281f104d1 0x2c7435982491069 0x363a067c84b03ca))) (q (q (w 0x622060c0c90182 0x2c404c869f019e 0x964025881b0182 0x9dc26f84db09c6) (w 0xc1462b81888133 0x395442581010f1a 0x138c12c80c1083a 0x1d2064c4df09b6)) (q (w 0x6fc0f281ef071a 0x36d464e407588ba 0x1d4067cd8f0a1e 0x30406480990ffe) (w 0x136c27184df04b2 0x266025881b0102 0x23c07c85b91429 0x23e0b281eb09d6)))))) (q (q (q (q (q (w 0x1e4441c898b1141 0x29cc4f7808f1006 0x2ac275802103d6 0x23e06081651452) (w 0x1d4047828d0311 0x30406880b10102 0x136c27182590132 0x137c12c80cf09be)) (q (w 0x3bb203ac4db09c6 0x137c03a8ec90226 0x4ea025c0e70096 0x44440a40758422) (w 0x76c23440819072 0x5a047c225044e 0x2c61e480998dce 0x2c740f584570651))) (q (q (w 0x13b41008a4a8183 0xee41de89348193 0x12ea067c6e9002e 0x270c0d784ed0d02) (w 0x22c01f8167197e 0x14a40d840d1847a 0xdbc00e81d103f6 0x3d425d8b550bde)) (q (w 0x193434486e10e26 0x17c54b86cd0d8a 0x9f206ec29b018e 0x27f430240e78d12) (w 0x34c2628a450502 0x1ffc0d7802f1dba 0x23144d4846110fe 0x2da411c8b831da2)))) (q (q (q (w 0x15dc170838d18e6 0x2b2c52983570496 0x37fc42581f1068e 0xcc08f89b2805f) (w 0x29dc32b881b0f1a 0x21c423c87d3052e 0x12c43680c309b2 0x166c03a85a281df)) (q (w 0x330c4b1407589fa 0x12402584c91b1e 0x48e46087e88203 0x45c288829d0909) (w 0x2e8439384b2822f 0x30b431686dd0542 0xe6c34b8133020a 0x90c46f8ef90cb2))) (q (q (w 0x222c17741058186 0x16440a18cf50267 0x12c67783130b26 0x90c1df826e8277) (w 0x227c43e83e70222 0x2ac181811a827f 0x221c3ce80210ae2 0x234c23d8edd07ce)) (q (w 0x12c0138443113e 0x276c14381888157 0x46e26c804b049a 0x50e10f888b02a5) (w 0x52623d887d1dba 0x16443b981431d11 0x52422187690b26 0x50e09d811b0096))))) (q (q (q (q (w 0x110c055813f1cfd 0x46c0d4804909b2 0x12c0a182f51a9e 0xd32055c13b09ba) (w 0x1dcc744888b0b72 0x1de43b485930b22 0x4ec26c804b0156 0x4fe08d813a8157)) (q (w 0x3b243ab84ff064d 0x29ea0a1c1111dda 0xf9c061814302fa 0x1d5c0fc81888287) (w 0x1f4c40d8835020a 0x139c1f3814310e6 0x2262082c4d909fa 0x1d5c2c9832709fe))) (q (q (w 0x1364082886f1e16 0x54a082c16109fa 0x276404887af175e 0x4020a4c4dd09b2) (w 0x54e10f814f85fa 0x52408280390312 0x2ac09d84d9086a 0xe609f84390882)) (q (w 0x41608885451d91 0x196c1df89b709e9 0xf9c0828a7b04de 0x4162c984631be2) (w 0x21dc137852d00a1 0x1ffc2a283e704a2 0x414202886f1036 0x136426e82fd0ab2)))) (q (q (q (w 0x164c0a1834e80a3 0x13f426c805100ea 0x272c3ab848080a3 0x8bc06040758122) (w 0x258c13382bd1a8e 0x23340c785450bfa 0x1d4028804b007a 0xe426c84fd09ba)) (q (w 0x4ec02480ab027e 0xcac3b94039886a 0x2ac01c87690b26 0x3b7201cc13b09fa) (w 0x14623d803d8b1a 0x1d66e5858d13b5 0x12e46c785b908a5 0x13f422180510476))) (q (q (w 0x2ae02584d900ea 0x16443b9858d0ee9 0x136405587690b26 0x15c201cc0390276) (w 0x1392055ca7b01f2 0x22e463640c18096 0x6fc01681f108ea 0x12c0208dcb13b6)) (q (w 0x4160098edc805b 0x2cc412585c10b59 0x125c059879d1296 0x1b2475a88e101f2) (w 0x30c3318a7b0e0a 0x18a43e086cd0d8e 0x12c456889f020a 0x73a09dc039005a))))))) (q (q (q (q (q (q (w 0x4fe35086630c9a 0x5c48586eb021a 0x36c5198e908287 0x3b2441f81690293) (w 0x304009850f1b1e 0x2f20aec13b02c2 0x31341fa8c9d071a 0x304009850f1b1e)) (q (w 0x4fc366415d82ba 0x19a41528423021e 0x1ed441d83e70186 0x1f7c451889306be) (w 0xb40b0813b02ba 0x84c3e0413b8072 0xd54337413f90fa 0x15ec21284c91b1e))) (q (q (w 0xa9414488ed0d8a 0x12fc1eb800c82bb 0x149c30b82ff096e 0x2bb42f782e10a82) (w 0x1b942e086a111d6 0x5c54b88f70dd6 0x59e152815d0792 0xba43d382131035)) (q (w 0x13840b380451806 0xe3416d4167854a 0x185c667848901f6 0x1a8457682e10ea2) (w 0x5c47b86eb0b82 0x59c152815d0792 0x57602584e1027e 0x7c01186390c85)))) (q (q (q (w 0x108c2128095016e 0x129c19080f301ea 0xbcc350864d0d8a 0x1c743898be111ee) (w 0x298c2e18c030cae 0x4fc152815d008a 0xa1c62c401f89c2 0x273c4e58023843e)) (q (w 0x4ec270801f0186 0xe5a00fc039005a 0x1504380409582c2 0x1b3438e84250bde) (w 0x30c15281bf0662 0x1ed44568871172a 0x4ec2708095003e 0x11a00fc039005a))) (q (q (w 0x252c045824b120e 0x2b4446f80f9105a 0x1b24331879d0166 0x1f0406386cd14f2) (w 0x1fbc40881050c52 0x9c01c889f1176 0xa22016c04b003e 0x35dc0a1896f0792)) (q (w 0x20e40408668808f 0x1962c980648103 0x30940b4829b075e 0x304009850f1b1e) (w 0xb600f8039005a 0x191c33181cf0659 0x11fc36688210d2e 0x5540ac8111021e))))) (q (q (q (q (w 0x19a431282f50536 0x1ed4456880507ce 0x1f7c451889306be 0x7c0138039005a) (w 0x33c43e402d8096 0x2a8a059c8110f82 0x1e0c3fb80ff113a 0xa1c4d6822b045a)) (q (w 0x1ffc3d285931016 0xbd4148829b120e 0x9c01684e10166 0x2de01c804b003e) (w 0x1f4c3ff80471035 0x9c01c821310e6 0x206a023c04b05ea 0x11ca07fc7f7019e))) (q (q (w 0xf3412a410591fe 0x353469588f70f06 0x202c1438105008a 0x4163ff87f90b26) (w 0x9400b80e109d9 0x1a14086864b0dce 0x47443987d30d0e 0x33c4cd8d7704a2)) (q (w 0xbd402380ff020a 0x9c01684e10166 0x2dc01c804b003e 0x23b4058869e808f) (w 0xe52058c57b06c2 0x3861aa83770a02 0x80c05880fb1b09 0xb8407741058096)))) (q (q (q (w 0x1ffc08280451806 0xb427080b30426 0xe4025801f004e 0xc946a840ef816e) (w 0x202c4068287047a 0x1ff43fc85930b22 0x92c01941058ffe 0x22c039812b0f7e)) (q (w 0x41406787d3106a 0xe402382c501de 0x11e4025801f004e 0x1a1a019c0b7005a) (w 0x266c6bb83b90132 0x11438c869a808f 0x3542039c0b10bf6 0x1cc3d48d63047a))) (q (q (w 0x1ebc4e780470f4e 0x2dc01987a50f5a 0xbd401380390166 0x7c025802d09c2) (w 0x9441e286848067 0x113c19640479336 0x1964475869714c6 0x11c410806d0cba)) (q (w 0x201475288710536 0xbd401987b5115a 0x7c013802d09c2 0x299200fc04b0072) (w 0x7c12c402d8db6 0x11e15283828067 0x142437588e513c1 0x11dc47683c9002e)))))) (q (q (q (q (q (w 0x1ce15281690af6 0x3ec6c782c301bd 0x58401c804b00e6 0x21fc4308a3280e7) (w 0x52476440999036 0x3be0518bfc816f 0x1cc05b858d1e16 0x1d2082c04b0082)) (q (w 0x6f44d2411d8096 0x2f456685bd0f3e 0x28c78540bd84be 0x14c32b80bd1b1e) (w 0x414056811d00e6 0x1440198095054a 0x14e00f80390096 0x11dc55b821f081d))) (q (q (w 0x11dc368806880e7 0x25f412f884f04ee 0x223a034c04b0082 0x1a44ed40bd827e) (w 0x292a034c04b1b96 0x1b0c1f683ff0802 0x27d421280250206 0x544362810d0216)) (q (w 0xf245a0828914f6 0x21cc3e9881b0286 0x1a40618213008e 0x25446880bd054a) (w 0x12c029847909c2 0x174a029c01f0072 0x19741aa88eb148e 0x30c08888df1306)))) (q (q (q (w 0x2e542c68ea480d3 0x1ca04ac053003e 0x2547528b95027a 0x14e00f805310ae) (w 0x2dd204ac0e70d99 0x11dc0b440bd88ee 0xb4469847b1dba 0x7c01c889f105a)) (q (w 0x62073c05312ce 0x208c18487a70256 0x37200cc7f70f92 0x11dc081cf0506aa) (w 0x1fdc4118ec9018e 0x5a2082c04b004e 0x9c05887ff026a 0x40a058c0390096))) (q (q (w 0x2dc46e88bf018e 0xb405888130132 0x12c0138039020a 0x3c1407083628133) (w 0x31c44c80af08ee 0x26443788030b26 0x12c013801f0072 0x266073805312ce)) (q (w 0x32437083e115e5 0xfc22940b789da 0x3bb40168bfd182e 0x259c04c8f0b01f6) (w 0x12c029801f0072 0x1bd42938542805b 0xf8c24d812f030e 0xda421184ed14ca))))) (q (q (q (q (w 0x242c475897f0dc2 0x44432e86591546 0x200c3fb87a511be 0xfe14d82a7100e) (w 0x197455187e31015 0x1e9446f811100d2 0x1a601f88030fee 0x197407688eb0a29)) (q (w 0x23f204cc8df0222 0x374064c5270a5e 0x2643db8cfb0f76 0x9c034803f0032) (w 0x13b400e82468033 0x1a2437080f504fe 0x1b34362810d0c9a 0x761ca8ab3174e))) (q (q (w 0xd5405e80c91131 0x22543d9881f003a 0xfc03480190fb6 0x12c013803905ea) (w 0x16e444584728033 0xfe3ff85931016 0x772034c0530536 0x1454530827506de)) (q (w 0x3cc07a84ed14ca 0x1b1432686e10e26 0x31c1ca8a970d9a 0x16e40d58c868133) (w 0xb1c55240dd847a 0x15dc1df827d0c12 0x21dc3448959132e 0x1bac37086e30b3a)))) (q (q (q (w 0x1e6c53285410a4e 0x8f406e8e9101b6 0x2641aa80bd107e 0x12c01380c7020a) (w 0x64034803f06ce 0x14c00f8039007a 0x12745fe4019805a 0x31c14d80b701a2)) (q (w 0x3c2c23d8c170c6a 0xe401680190066 0x12c0298027003e 0x1b9c53282f68033) (w 0x1a6c34f88eb0c92 0xf623b82b6805b 0xf440540699dba 0x17ea068c7ff0b26))) (q (q (w 0xe40588837005a 0x344063806912ce 0x14c013801f0032 0xf444c402d8096) (w 0x7c016886f0b26 0x29cc216402d8032 0x12745ba811517fa 0x31c05b83551386)) (q (w 0x363c07d8c170132 0xb40198f0b08f6 0x9c00f803912ce 0xb600c804b00a6) (w 0xe52019c99d0ff1 0x1c8c1aa824b012a 0xa6c0638477017a 0xfe029803e812b)))))))) (q (q (q (q (q (q (q (w 0x20fc11e807902bd 0x2641aa80bd04b2 0x1a401f80c70536 0x14c013801f0072) (w 0xfe01680190096 0xce3fc81290065 0x2114045812911a5 0x18d40458bfc80d3)) (q (w 0x1a414d80b7093a 0xe401f8033018e 0x12c0298027003e 0x3b12019c02d0032) (w 0x9c00f8039012a 0x22c0298803113e 0xcc41c8f0b0096 0x149200cc019005a))) (q (q (w 0x1a2425d80af035e 0x2f41aa805f0d9a 0x12c01380c7172a 0xb675288050536) (w 0xce2fd88d700d9 0xb4752803d1729 0x7c01c8019115a 0x18bc25d401980a6)) (q (w 0x1b4110865d035e 0x1ffa016c1f1047a 0x234402580270426 0x32443b403d89c2) (w 0xfe14d8355017a 0x3cc021812d09d9 0x1b14331864d0dc2 0x2acc49a801d0d9a)))) (q (q (q (w 0x2cca00ec29b072a 0x1b140868025013e 0x2d042a98ad117ce 0x50c1e48369073e) (w 0xf646cd40438536 0xc1c65f405f847a 0x17c1728e5d0a66 0x3fc0218635047a)) (q (w 0xd546c78b7501f6 0x1f4c00e803f016e 0x2344067847910e6 0xbd401e80b30536) (w 0x14c013801909c2 0x10e01c801f0096 0x10b202fc3d91b09 0x397408f8d470602))) (q (q (w 0x2dc5ba804300be 0xd5401f8d8f01f6 0xa6c43987d3003a 0x2344059803d019e) (w 0x11e4013801f0072 0x12c00c84e105ea 0x32dc6d2401980a6 0x3a945ca847719b6)) (q (w 0x1d200cc01f0032 0x7626c804b0236 0x198c46f80ab1059 0x18a43e086cd0186) (w 0x2043d4401f913e 0xa941cb8906807b 0x2ffc53188a0807f 0x207a021c6cd0e3a))))) (q (q (q (q (w 0x1bdc17480538c76 0xe5a01ec03d063a 0x198c01e842f0bf6 0x12401f80430d42) (w 0x136426e801d003e 0x58402580390032 0x1a842fd87a680bf 0x298c601871d05d2)) (q (w 0x1f0c3d687a90326 0x26e40b0805f0186 0x12426c804b003e 0xe400c801d09ba) (w 0x1b1455f840480bf 0x154c0238a7b02a2 0x58441f88d11682 0x137427e8039184a))) (q (q (w 0x2342023c4d90b1a 0x163476e80470186 0x7426e84d900be 0x1b43d440478032) (w 0xa6c063803d089e 0x14e02986f6807b 0xf4029823d1351 0x1a246bb84bb035e)) (q (w 0xa6c02186a10cc6 0x12426c804b003e 0x7402380c709ba 0x101200fc0390032) (w 0x544362806d03fe 0x23445a0855314f6 0x31c26e84fd0072 0x1aec73a403d89b2)))) (q (q (q (w 0x8f4764817f0b46 0xf441f88d1005a 0x7c2c68edd0536 0xe400e8047018e) (w 0x6426e84fd09b2 0x7e01f863a803b 0xd54396895b0cdd 0x12c6e5402d8e26)) (q (w 0x3c2c00f8bfc807b 0x30c4e7401f88f6 0x18ea00fc01f0087 0x26e47858bfd0536) (w 0x11ec00f816105ea 0x137402484d90096 0x7e00c801d007a 0x7c00c84d900a1))) (q (q (w 0x2243698eec808f 0x12c07d8bfd0c6a 0x1240028f0b139e 0x14626e820709b2) (w 0x25bc77680f905bd 0x2d0414486d314f6 0x3c2c5fe88d10c6a 0x13f401f80511372)) (q (w 0x11c024883709b2 0x137400f8039007a 0xf4021801d0032 0x7e00c84dd003a) (w 0x6bc33189550449 0xb942a088fd061a 0x12460b829b047a 0xe400e803d008e)))))) (q (q (q (q (q (w 0x12c00f816105ea 0x744e7801909ba 0x259a00cc01909ba 0x17ac12582911ace) (w 0x1b1438287130c3e 0xf9c5ff85c30d8e 0x1de42c987730b1a 0xb42f5401d8eda)) (q (w 0x1dcc61482911222 0xe41f385930b86 0x1dec025876b0ef2 0x163400d401f8032) (w 0x2ec17a801f005b 0x1243bd8769003a 0x1dac01c876d0182 0x7600c87630096))) (q (q (w 0x6fc0308b090e5d 0x72c1e08151167a 0x1dbc025876b0072 0x28f40a8401f8032) (w 0x108a01ec3c10dd2 0x23ac317897f00b2 0xf400f875e807f 0x1d64025876b0072)) (q (w 0x7e26c876f0ed2 0x1cbc1e4823f08b1 0x10e1ad814b152e 0x7e00c801f0039) (w 0x2ec3ac8c290395 0x1da402584d905ea 0x74c18d40478032 0x1d6402382c30396)))) (q (q (q (w 0x6400e84d90ed2 0x12c00f82f50176 0x72c1488c28808f 0x16a43b040518096) (w 0x300c2f582e90e3a 0x1d9c01c85c300a2 0x72a028c0190ef2 0x114028804b00e6)) (q (w 0x7c05d82f5008e 0x1d6400e84d90ed2 0x7600c87630096 0x1da42c980130ee5) (w 0x13840168768803f 0x7600c801d003e 0x23b434f83c916a5 0x374272401f86c2))) (q (q (w 0xb6024804b003a 0x4f447a8e4b0eb9 0x138417a80430ee6 0x1dac3b38039005a) (w 0x74024876f02c2 0x643b480190096 0x1dcc11e8112805b 0x10e00c801d0b26)) (q (w 0x13c41fb83cd1ce1 0x5843af87790dd2 0x13843b7877b0eb2 0x1dac01c804309b2) (w 0x64016801d0096 0x6452780190ed2 0x1ae200cc0190ed2 0x12c08b852b12a6))))) (q (q (q (q (w 0x12c0848416803b 0x10e52a82cc805b 0x6402580f10319 0xdfc682404789b2) (w 0x12c27f80f11946 0x51406040518032 0x16615880e480a7 0x6202fc0190312)) (q (w 0x14c27e84b509fe 0x16e46c7405f80be 0x38c22980530316 0x64025805f00d3) (w 0x29ec08781ce80bf 0x1a84331864d052e 0x1fdc40a87c91046 0x30c5ff85650d9a))) (q (q (w 0x18c434b81ce80e7 0x1a1c4b7810d0c96 0xa5c1288d771562 0x225441c8803103e) (w 0x1ce06180730fb6 0x1a203aca4d0661 0x12c020805f00e6 0x62202fc0190072)) (q (w 0x54c27e80190cfa 0x6b2039c01900a6 0x23cc0308ad7146a 0xe40f880d511d2) (w 0x12c039802700be 0x1e600c8053029e 0x53c03c850f0041 0x17c00c807300a6)))) (q (q (q (w 0x17e00c804b00d2 0xde41488333011d 0x2940df81bb1bb2 0xaf402340698096) (w 0x6403482870902 0x104061805f028a 0x278c24040478096 0x11c00c828700d3)) (q (w 0x1ffc02c8d84808f 0x1141d18ec9010a 0x6428783e908d6 0x2e54109884b1b1e) (w 0x20fc02589db09b2 0x327a02cc05f008e 0x375402c802f0926 0x2e542878d8f0426))) (q (q (w 0x1364025804713b6 0x10c02d402f80be 0x123c20f894f04ba 0x11dc4808337071e) (w 0x136423c85e31196 0xaf437c80a68087 0x120410c80510466 0x3a9407d8df90426)) (q (w 0x64025804305fa 0x10c6e584d9028a 0x17c0a280190096 0x8e42154047805e) (w 0x212c6c7821f1b0a 0x19f415a815080b3 0x50c34b83c90cb2 0x1643ff82971b66))))))) (q (q (q (q (q (q (w 0x21cc061803905d2 0x212c09b80450fa6 0x276c26c8b950426 0x16e6c780190096) (w 0x1643ff82970065 0x84c425805b1036 0x276c5ca8d8f107e 0x17c26c802f008e)) (q (w 0x3162017c0190096 0x273c1438cb10a6a 0xce01780130032 0x11e2c98ac51131) (w 0x5c400182c70409 0x314296804f0b5e 0x2b7c4df8b33017e 0x21dc1f38bff1802))) (q (q (w 0x144c02387d31c16 0x2564396899704e2 0x1b8437186a10d8a 0x36c74884ed0dd6) (w 0x1374270835f02d2 0x272c4ed8d8f107e 0xcc287802f0072 0x7444840038096)) (q (w 0x97c23b8c6b0146 0x22041d48883005a 0x38c02580270082 0x8a422e401d8032) (w 0xa4437586a10642 0x24bc24b8bdf09da 0xe402585110b12 0xe644980338032)))) (q (q (q (w 0x8a440f81231989 0x1bac35083211742 0x2a741e48291002e 0x6407184ff00a2) (w 0xe44508893003a 0xcc052401d89ba 0x12c05682a88067 0xb8a01cc0e3005a)) (q (w 0x3a94077892307de 0x11dc2a284ff153a 0x294016801d0072 0x234427080e309ba) (w 0xaf4028401d8032 0x1384071801d0312 0xbc00c88d109ba 0x38c1c2401d8006))) (q (q (w 0x744e58d8f09c2 0xe001802f0032 0xafa00ec2330309 0x21ec12084770df2) (w 0x624009804b1522 0x64060801301c6 0x91400c402d8006 0x193c1b8402f8096)) (q (w 0x12c54884ff0482 0xc00c802f0902 0x12c46580fa805f 0x1654331878e8073) (w 0x3a9460b80170dd6 0x13fc43d83c908ee 0x120402580270a8a 0x138401788d10072))))) (q (q (q (q (w 0xc0b08019005a 0x8f40c28d9a802f 0x12c00b8d8f048a 0x5e00181610032) (w 0xc00c8173029d 0x1634106402d802e 0xbc0b98d8e805f 0x5c26c84fd005a)) (q (w 0xe00180190bc6 0xa1c3ae82330a69 0x1da400c85910eea 0x5e001855b0006) (w 0xcc3bd402d84b2 0x14423b82bd0146 0x12c016841b10f6 0x38c001876d0ede))) (q (q (w 0xc2ad8019002e 0x16440218774805b 0xb43b484e10032 0x6a00bc003002e) (w 0x5c00d402d8006 0x1dd200bc0030ed2 0x643b48591055a 0x1da40168003002e)) (q (w 0xcac00c40178006 0x1da42c9877309fa 0x662001c003002e 0x244c09281270382) (w 0x5e217821d0ae2 0x544036808d0581 0x93c549401983e2 0x6e02585450052)))) (q (q (q (w 0x313a014c3170099 0x13947768217043e 0xb600180130096 0x5a017c04b1bb5) (w 0xbc00bc1a3087a 0xa1c11983228067 0x11e00983c102a2 0x8cc6c2888b01d1)) (q (w 0xe740178033008e 0x12c272802d037e 0x8fc1ce402f8026 0x2632019c1bf0096) (w 0xcc01780bb08fa 0x6fc025802d073a 0x8c4035807c805b 0xde46a3808f1b8e))) (q (q (w 0x180463684c91bb2 0xc02582c5042e 0x22e2017c1bf0026 0x244c0f88ddf08ea) (w 0xbc0168ea51042 0x4c02584e5037e 0x8cc0f483d4805b 0xb460b828708e6)) (q (w 0x3aac01e881a805f 0x18419e403381a6 0x54414382e101f2 0x1a6c32e831d029a) (w 0xf443e86b3007e 0x11e025802701a6 0x2fe44bf83b90849 0x18d400c86e90cba)))))) (q (q (q (q (q (w 0x5c0238845106a 0xbc069801309ca 0x11e025802d004e 0xbe40148ba30089) (w 0x196424b868d0d2e 0x2f9c34283870cb6 0x94406984330ea6 0x5d421e887d1176)) (q (w 0x156442280970f3a 0x139400181a3087a 0xcc12880d30026 0x12c0168027008e) (w 0x1fc0ec4029805e 0x42c086832117f2 0x2ac434d86e5004a 0x1acc209803f12f2))) (q (q (w 0x34c01e87d310fa 0x2fe2012c251004e 0x211441a86e90196 0x11c0198029004a) (w 0x9c01780d30026 0x113a014c04b005a 0x9c00c803391ae 0x1a5c1b040198096)) (q (w 0x29dc6bb804512de 0x266475280191042 0x34c01488ad1076 0x13940168027005e) (w 0x6a00cc0130096 0x25a200dc1330992 0x2dec211878d07c2 0x1964022897f0dc2)))) (q (q (q (w 0x26ac1d6838f0cba 0x6c00c402980da 0x6e10f8c588033 0x2d542e080a11419) (w 0x1a7c47586e70bd6 0x6c26a844f0d36 0x1ec43e0843d0f52 0x8a00dc0130096)) (q (w 0xd8402240238026 0xb601f8a770d36 0x10f44e78093003d 0x11200fc04b0f62) (w 0x1e9400f8a0d1686 0x6c3d3802309aa 0x273c3d487c1087a 0x12c00982870f62))) (q (q (w 0x644e787b50266 0x4e009804b09ca 0x6600180870805 0xc6ec82af189d) (w 0x7e019806c8037 0x660258019004d 0x6e62781b30035 0x100c0a3807d1225)) (q (w 0xc00d81f102f6 0x119c494401b9baa 0x7c464f8493068e 0x5142878ec90047) (w 0xbe28781450036 0x30bc21880d71af9 0x18c2ba40338006 0xcc00ac015066e))))) (q (q (q (q (w 0x3754001860100fa 0x10f40128c248067 0xb14019883f1dba 0x37547698019005e) (w 0x143c025814509ca 0x6c01140258026 0x4c0128b948037 0x35ac0ba8a14804b)) (q (w 0xc0f8842f1706 0x366a017ced3047e 0x180400a8003062a 0x7d201fcdd50006) (w 0x3b742c9843d12ea 0xb2023c1450026 0x1ffc359843d01a6 0x64023883510fa))) (q (q (w 0xbc01f8ec91baa 0x1394012823f1da6 0x4c287804b028a 0x203a00cc013172a) (w 0x5ec201849314de 0xc2178c4d193e 0x8fc65b803f1baa 0x3f41428022804b)) (q (w 0xc2178b830712 0xca016c50f07d2 0x1c7c6d64025804a 0xce001859310ba) (w 0xc425871f1b09 0xc38f8d9a807f 0x2e0058014808f 0x32dc1f48033007d)))) (q (q (q (w 0x12c0a284e50032 0xc9a00ac0130a1e 0x32dc27280d91afa 0xc02580130a1e) (w 0x6427080248033 0xeba00cc0130a1e 0x5a4032887d0d66 0x6402584e50616)) (q (w 0x4c5ca80130a1e 0x9627089ca8033 0x6600a80130032 0x32dc15980e5064d) (w 0x2b7a019c50f0006 0x21841f3857d15fe 0x5a4032886f007e 0x2e5402580410a1e))) (q (q (w 0x32dc27280330616 0x6402580130a1e 0x560098015004a 0x139401080d90805) (w 0x6a00cc0030096 0xba00dc4e1058a 0x64270801b005a 0x4c2878cb7002a)) (q (w 0xc15780e4802b 0x540098d8e8033 0xe3450f8aca8027 0x5626c8c9d07ea) (w 0xd3200dc11b0025 0x26d400940259116 0x12c0028840805b 0x165c0d7839c800b))))))))) (q (q (q (q (q (q (q (w 0x29dc47789711dda 0x1460b80d30532 0x11ec08085c30a82 0x13240a78bfd0c6a) (w 0x12427e804b005a 0xc9a002c01b0026 0x16e428780150032 0x4c00284d91b1e)) (q (w 0xba409889b8802b 0x3b7433e83268033 0x8476481110032 0x3a4441f85b9002a) (w 0x1364002850f1b1e 0x16009804909fa 0x1400984d906cd 0x24401289ce800b))) (q (q (w 0x137400289cb09b2 0x60400140058026 0x5603780028027 0x11bc6364019800a) (w 0x5dc00140098012 0x860c180028037 0x58417d81e511d1 0x6c00a4025800a)) (q (w 0x946cd402d800a 0x1411e8287005a 0x260258008804b 0xc0c1802500a5) (w 0x5dc00c4025800a 0x66001800500a6 0x58400980231b1d 0x9400c80530a1e)))) (q (q (q (w 0xc0c18005028a 0x38a40014019800a 0x20c011c04b000a 0x273a012c003000a) (w 0x13846b1823d02ca 0x6400280250046 0x1600180050306 0x3ac476880d700c5)) (q (w 0x660018d7d0372 0x27a011c68900e9 0x9fc27883690056 0x25bc37384250916) (w 0x1a7c0d084ab021a 0x16cc5b985e50d2e 0x2d2012c29905d2 0x16242c5838b0712))) (q (q (w 0x114a015c0050006 0x6406689d718d2 0xb6002804b037e 0x2dcc26682e713ed) (w 0x305c776847b1386 0xb402580410c6a 0x58c15180c1135e 0x3092016c0c10006)) (q (w 0x7dc41f8edd16e6 0x6411c831113de 0x1042dc8411061e 0x363c025802d0182) (w 0x58c0168b95005a 0xc0b680c10006 0x56c2ca402d8182 0x38c060841b0a8a))))) (q (q (q (q (w 0x642017c005005a 0xbc6c74033847e 0x304071841b0b72 0x2dca016c02d000a) (w 0x18d423d8c1702d6 0x12c16b8452805f 0x379201fc02d000a 0x8e44e2836500f6)) (q (w 0x304025803f013a 0x245c090819e807f 0x12c056825f18c2 0x41a024c0050006) (w 0x79402481c502ae 0x117c002804b08a6 0x14340ef8ad68093 0x1da026c0050676))) (q (q (w 0x1422f804d056e 0xfc0608049034e 0xae441b402d805a 0x140018bd1163a) (w 0x2201fc04b0116 0x1260028477196e 0x69405482611319 0xd420a805508ba)) (q (w 0x275c00280df047e 0x17740194035837e 0xb400285870067 0x34c01e8e5c809b) (w 0x23440d18c17005e 0x10401684e1000a 0x1346cd402f8096 0x351c004404f847e)))) (q (q (q (w 0x243c027802e80a3 0xc0008049006a 0x95a017c02d000a 0x1340b7404f8566) (w 0xc118804f000a 0xbc021804f121e 0xc00080510462 0xbe01684e1000a)) (q (w 0x8dc3538525197d 0x1402581a7036e 0xbc0248ea4809b 0xb40018001009a) (w 0x121c45385e08003 0x29b463e856f0926 0x24040f482a90896 0x144002804b08ee))) (q (q (w 0x2a043e0402f805a 0x1745fc4049905a 0x132c24a80f90092 0x11403e8c610496) (w 0x12f42a083c91752 0x111c148863d00aa 0x8cc510859d0b42 0x104270800501be)) (q (w 0xb402582a9014a 0x79c03089d71b8e 0x14401a8003037e 0x261201ac001005e) (w 0x218a024c02d097e 0x125c1a984ef0792 0x21cc3e98024809b 0x305c77680d3007a)))))) (q (q (q (q (q (w 0x23440d1863508f6 0x12c020800509c2 0xd4024802d008a 0x3a94000802f00a2) (w 0x1252017c001005e 0x674265811900ae 0x359c4eb835304c2 0x6fc2e482a9053e)) (q (w 0x1402582b306a2 0x13201ac02d0006 0x15c24a84971586 0x7042e0850b00fa) (w 0x15dc65e8ae3166a 0x167403886f908ce 0x21ec2a282330b2a 0xb402284e10096))) (q (q (w 0x1384021802b000a 0x40028035121e 0x5d4017802d00a2 0x10c75280010006) (w 0xb42708005005e 0x12c44580fa8003 0x123c12e40018002 0x146a3838d0076)) (q (w 0x138400288d08057 0x4769802a805f 0x125200cc019005a 0xc445d4861b0272) (w 0xac11c893707b6 0x1400684bf175a 0x26c3ff4035805a 0x15ec019403b81a6)))) (q (q (q (w 0x612019c02d000a 0xd2021c02d0b9a 0x1400c890f0066 0x21f421e80248067) (w 0x9643987d31036 0x10476e843d03e9 0x12c02080250096 0x309441f802d008a)) (q (w 0x12c02080050076 0xb401980190002 0xb4270800511a2 0xeda00cc001172a) (w 0xbc423683890b02 0x1400185110cda 0x16402581ca804b 0x2a019c0190002))) (q (q (w 0xba005c33b0022 0xaa008c02d0066 0xc02180250576 0x19c0b84025805a) (w 0x434114894103c6 0xf241c085a10216 0x21cc3e9874303c2 0x15f41d28a9505d2)) (q (w 0x20fc7648037007a 0x11b41c48353071e 0x1140058003086a 0xec0008019004a) (w 0x1402580410022 0xaa006c02d001a 0xc0168e03003a 0x64008800d003b))))) (q (q (q (q (w 0x2bc4023400d8002 0x34005823f030a 0x234400880010032 0x2e5401684e1000a) (w 0x60008d8f0002 0x21642db8491122d 0x1e7a005c005033e 0x318400580d70d4a)) (q (w 0x14025825f158e 0xaa005c02d0006 0x18d423b888b189a 0x36000802d000a) (w 0x11dc4458c4d0011 0x11f41fc4009800a 0xf841e485c10b46 0x108c27885eb0a82))) (q (q (w 0x1b34375871d061a 0x11ec06982990046 0x1400b800d182e 0x2c0258027005a) (w 0xb401780010012 0x3600080091d4a 0x34002803900d1 0x2c611400d8002)) (q (w 0x20fa008c00d0002 0x3403686310282 0x400580270022 0x460068d8f0096) (w 0x1c7421180070bd5 0x7c011850d0d9a 0x1ffc359843d01a6 0x14008883510fa)))) (q (q (q (w 0x2c025800d004e 0x2e54016802f0002 0x10d400e4007801a 0x1c00680010016) (w 0x18b40fc800e802f 0xa41ac81c70712 0x1b8400b842509da 0x196414a829312fe)) (q (w 0x1b400f80450cba 0x1c2708003004a 0x1f4c43988351096 0x1ffc069800d10ee) (w 0x2c013802d0022 0x346c7804b0002 0xb4270800511a2 0xb2000c00d172a))) (q (q (w 0x2003c001002a 0x3ec6ce400b8026 0x6c003803f0012 0x2003c0010096) (w 0xb4001806f0036 0xc6407b40098002 0x37542658a430172 0x75c565807d01d6)) (q (w 0x119c4d48d6b036a 0x1ddc6398177046a 0x138400281f10056 0xfc0258161005a) (w 0x2400580030002 0x1c6c78009085e 0x1401880028003 0x8400040038002))))))) (w 0x6 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h80 h87 h90 h95 h103 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2083882 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4039,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1087 18),(R u34 Z2125 34),Z3196⟩,⟨⟨Z372,Z4114,Z372,Z372⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3572⟩,⟨Z622,Z1534,(R u80 Z2476 80),Z3830⟩,⟨(R u80 Z820 80),(R u98 Z1839 98),Z2787,Z3942⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4056,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3319⟩,⟨⟨(R u1 Z426 1),Z4132,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1411,Z2335,Z3619⟩,⟨Z656,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨(R u18 Z890 18),(R u34 Z1917 34),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z3961⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4074,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u120 Z1223 120),Z2232,Z3412⟩,⟨⟨Z518,Z4152,Z518,Z518⟩,(R Z1444 u90 90),Z2367,Z3703⟩,⟨Z716,(R u98 Z1730 98),Z2647,Z3905⟩,⟨(R u87 Z962 87),Z1971,Z2965,Z3979⟩⟩,⟨⟨⟨Z300,Z4094,Z300,Z300⟩,Z1277,Z2261,Z3465⟩,⟨Z554,Z1500,(R u127 (R u111 Z2424 111) 127),Z3758⟩,⟨(R u111 Z768 111),Z1792,(R u55 Z2712 55),Z3924⟩,⟨Z1023,Z2064,(R Z3017 u90 90),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1103 82),(R u34 Z2135 34),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u80 Z387 80),Z4118,(R u80 Z387 80),(R u80 Z387 80)⟩,(R (R Z1389 u95 95) u123 123),(R u111 Z2306 111),Z3579⟩,⟨Z628,Z1541,Z2511,Z3840⟩,⟨(R u80 Z826 80),Z1866,(R u120 Z2795 120),Z3947⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,(R u111 Z2197 111),Z3325⟩,⟨⟨(R u65 Z447 65),Z4136,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1425,Z2342,Z3635⟩,⟨Z666,(R (R Z1654 u95 95) u128 128),(R u55 Z2601 55),Z3878⟩,⟨(R u82 Z909 82),(R u34 Z1924 34),(R (R Z2933 u59 59) u61 61),Z3966⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4079 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u120 Z1228 120),Z2240,Z3434⟩,⟨⟨Z524,Z4157,Z524,Z524⟩,(R (R Z1469 u31 31) u61 61),Z2371,Z3719⟩,⟨(R (R Z745 u16 16) u31 31),(R u98 Z1736 98),(R u120 Z2680 120),Z3909⟩,⟨(R u18 Z971 18),Z2011,Z2972,Z3985⟩⟩,⟨⟨⟨Z307,Z4101,Z307,Z307⟩,(R Z1285 u90 90),Z2267,Z3493⟩,⟨Z560,Z1504,Z2446,Z3763⟩,⟨(R u80 Z807 80),(R u34 Z1800 34),Z2736,(R Z3928 u103 103)⟩,⟨(R u87 Z1053 87),Z2086,(R (R Z3093 u59 59) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4048,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1115 82),(R u98 Z2151 98),Z3223⟩,⟨⟨(R u1 Z411 1),Z4123,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1394,(R u111 Z2315 111),Z3595⟩,⟨Z634,(R Z1551 u90 90),Z2539,Z3854⟩,⟨(R u18 (R u1 Z833 1) 18),Z1898,(R u63 (R u55 Z2820 55) 63),Z3951⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4065,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u87 Z1211 87),(R u111 Z2209 111),Z3337⟩,⟨⟨Z455,Z4142,Z455,Z455⟩,Z1429,Z2354,Z3644⟩,⟨Z681,(R u34 (R u1 Z1668 1) 34),Z2623,Z3896⟩,⟨(R Z940 u23 23),(R u98 Z1942 98),Z2946,Z3970⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4083,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1248,Z2252,Z3451⟩,⟨⟨Z530,Z4165,Z530,Z530⟩,Z1478,Z2377,Z3733⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1742 98),(R u120 Z2691 120),Z3913⟩,⟨(R u18 Z986 18),Z2029,Z2992,Z3992⟩⟩,⟨⟨⟨(R Z323 u23 23),(R Z4105 u103 103),(R Z323 u23 23),(R Z323 u23 23)⟩,(R u18 Z1303 18),Z2271,Z3505⟩,⟨Z581,Z1512,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3774⟩,⟨(R u80 Z811 80),(R u34 Z1813 34),(R (R Z2750 u119 119) u125 125),Z3933⟩,⟨(R u87 Z1064 87),Z2096,Z3111,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4052,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1126,(R u98 Z2161 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4127,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1401,Z2330,Z3615⟩,⟨Z651,(R (R Z1627 u16 16) u31 31),(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1906 34),(R u120 Z2904 120),Z3956⟩⟩,⟨⟨⟨Z147,Z4069,Z147,Z147⟩,(R u120 (R u87 Z1215 87) 120),Z2227,Z3355⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4148,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,Z1439,Z2362,Z3680⟩,⟨(R u80 Z700 80),(R u98 (R u65 Z1694 65) 98),(R (R Z2641 u119 119) u123 123),Z3901⟩,⟨Z951,(R u55 Z1964 55),(R (R Z2960 u123 123) u125 125),Z3974⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4090,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1259,Z2256,Z3460⟩,⟨Z544,(R (R Z1495 u95 95) u125 125),(R u127 (R u111 Z2411 111) 127),Z3741⟩,⟨(R u111 (R u80 Z757 80) 111),Z1754,Z2700,Z3919⟩,⟨(R u82 Z1000 82),(R u120 Z2054 120),Z3012,Z3996⟩⟩,⟨⟨⟨(R u87 Z340 87),(R Z4109 u103 103),(R u87 Z340 87),(R u87 Z340 87)⟩,(R Z1362 u31 31),Z2276,Z3553⟩,⟨Z618,Z1516,(R u111 Z2466 111),Z3813⟩,⟨(R u80 Z816 80),(R u98 Z1827 98),(R Z2776 u56 56),Z3938⟩,⟨Z1076,Z2112,(R (R Z3119 u123 123) u128 128),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4040,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1088 18),(R u34 Z2128 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z375 u16 16),Z4115,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1369,(R (R Z2302 u47 47) u61 61),Z3574⟩,⟨Z624,Z1535,(R u80 Z2479 80),Z3833⟩,⟨(R u80 Z822 80),Z1852,Z2788,Z3944⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4057,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3321⟩,⟨⟨(R u65 Z440 65),Z4133,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1412,Z2337,Z3620⟩,⟨Z658,Z1643,Z2594,Z3873⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1918 34),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z3962⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4076,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u120 Z1224 120),Z2233,Z3417⟩,⟨⟨Z519,Z4153,Z519,Z519⟩,(R Z1446 u90 90),Z2368,Z3706⟩,⟨Z722,(R u98 Z1731 98),(R Z2670 u56 56),(R Z3906 u103 103)⟩,⟨Z963,(R u55 Z1974 55),Z2966,Z3980⟩⟩,⟨⟨⟨Z302,Z4098,Z302,Z302⟩,Z1280,Z2262,Z3467⟩,⟨Z555,Z1501,(R u127 (R u111 Z2427 111) 127),Z3759⟩,⟨(R u80 Z804 80),(R Z1794 u103 103),(R u55 Z2716 55),Z3925⟩,⟨(R Z1046 u23 23),Z2065,Z3071,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4044,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1107 82),(R u34 Z2137 34),Z3220⟩,⟨⟨(R u80 Z388 80),Z4119,(R u80 Z388 80),(R u80 Z388 80)⟩,(R (R Z1390 u95 95) u123 123),Z2307,Z3589⟩,⟨Z630,Z1542,Z2525,Z3841⟩,⟨(R u80 Z827 80),Z1867,Z2799,Z3948⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4062,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1196,Z2200,Z3327⟩,⟨⟨(R u65 Z449 65),Z4138,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1426,Z2343,Z3637⟩,⟨Z671,Z1659,Z2604,Z3879⟩,⟨(R u82 Z912 82),(R u98 Z1932 98),(R (R Z2934 u59 59) u61 61),Z3967⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4080 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,Z2241,Z3437⟩,⟨⟨Z525,Z4159,Z525,Z525⟩,(R (R Z1470 u31 31) u61 61),Z2374,Z3722⟩,⟨(R (R Z746 u16 16) u47 47),(R u98 Z1737 98),Z2681,Z3910⟩,⟨(R u18 Z981 18),Z2016,Z2989,Z3986⟩⟩,⟨⟨⟨Z309,Z4102,Z309,Z309⟩,(R Z1286 u90 90),Z2268,Z3495⟩,⟨Z564,Z1506,(R (R Z2456 u47 47) u64 64),Z3764⟩,⟨(R u80 Z808 80),(R u34 Z1810 34),Z2745,Z3929⟩,⟨Z1057,Z2088,(R (R Z3094 u59 59) u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4049,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1119 82),(R u98 Z2154 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4124,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1395,(R u111 Z2317 111),Z3596⟩,⟨Z643,(R Z1552 u90 90),(R u34 (R u18 Z2551 18) 34),Z3858⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1900 u103 103),(R u63 (R u55 Z2823 55) 63),Z3952⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4066,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 (R u87 Z1212 87) 120),(R Z2220 u123 123),Z3339⟩,⟨⟨Z460,Z4143,Z460,Z460⟩,Z1430,Z2355,Z3651⟩,⟨Z691,(R u34 (R u1 Z1669 1) 34),Z2624,Z3897⟩,⟨(R u87 Z948 87),(R u98 Z1943 98),Z2947,Z3971⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4084,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1251,Z2253,Z3452⟩,⟨⟨Z531,Z4167,Z531,Z531⟩,Z1479,Z2378,Z3735⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 (R Z1745 u66 66) 98),(R u120 Z2692 120),Z3916⟩,⟨(R u82 Z997 82),(R Z2034 u56 56),Z2994,(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u87 Z329 87),(R Z4106 u103 103),(R u87 Z329 87),(R u87 Z329 87)⟩,(R u18 Z1305 18),Z2272,Z3521⟩,⟨(R Z588 u16 16),Z1513,(R (R Z2461 u16 16) u64 64),Z3794⟩,⟨(R u80 Z813 80),(R u34 Z1814 34),(R Z2751 u125 125),Z3934⟩,⟨(R u87 Z1065 87),Z2102,Z3112,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4053 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u87 Z1156 87),(R u98 Z2163 98),(R Z3229 u128 128)⟩,⟨⟨(R u1 Z421 1),Z4128,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1404,Z2331,Z3616⟩,⟨Z652,(R (R Z1628 u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3863⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1910 34),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3958⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4070,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u87 Z1216 87),Z2228,Z3385⟩,⟨⟨Z512,Z4149,Z512,Z512⟩,Z1440,Z2363,Z3684⟩,⟨(R u80 Z701 80),(R u98 (R u65 Z1695 65) 98),(R (R Z2642 u119 119) u123 123),Z3902⟩,⟨Z952,Z1965,(R (R Z2961 u123 123) u125 125),Z3975⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4091,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1260,Z2257,Z3462⟩,⟨Z546,(R (R Z1496 u95 95) u125 125),(R u127 (R u111 Z2414 111) 127),Z3742⟩,⟨(R u111 (R u80 Z759 80) 111),Z1763,(R u55 Z2701 55),Z3920⟩,⟨(R u82 Z1007 82),(R u120 Z2056 120),(R Z3013 u90 90),Z3997⟩⟩,⟨⟨⟨(R u87 Z343 87),(R Z4111 u103 103),(R u87 Z343 87),(R u87 Z343 87)⟩,(R (R Z1363 u31 31) u59 59),Z2283,Z3559⟩,⟨Z619,Z1528,(R u111 (R u80 Z2468 80) 111),Z3816⟩,⟨(R u80 Z817 80),(R u98 Z1828 98),(R u120 Z2781 120),Z3939⟩,⟨(R u18 Z1077 18),Z2117,(R (R Z3120 u123 123) u128 128),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4041,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1089 18),(R u34 Z2131 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z377 u16 16),Z4116,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1370,(R u111 Z2303 111),Z3575⟩,⟨Z625,Z1536,Z2488,Z3835⟩,⟨(R u80 Z823 80),Z1854,(R u120 Z2793 120),Z3945⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4058,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3323⟩,⟨⟨(R u65 Z443 65),Z4134,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1413,Z2339,Z3632⟩,⟨Z663,(R u80 Z1646 80),(R u55 Z2595 55),Z3874⟩,⟨(R u82 Z902 82),(R u34 Z1922 34),Z2912,Z3964⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4077,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u120 Z1226 120),Z2235,Z3418⟩,⟨⟨Z521,Z4155,Z521,Z521⟩,Z1447,Z2369,Z3716⟩,⟨Z724,(R u98 Z1732 98),(R u120 Z2678 120),Z3907⟩,⟨Z967,(R u55 Z1977 55),Z2968,Z3983⟩⟩,⟨⟨⟨Z304,Z4099,Z304,Z304⟩,(R Z1282 u90 90),Z2265,Z3488⟩,⟨Z557,Z1502,(R u111 (R Z2430 u103 103) 111),Z3760⟩,⟨(R u80 Z805 80),(R Z1795 u103 103),Z2732,Z3926⟩,⟨(R u87 Z1051 87),Z2070,Z3087,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4045,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1109 82),(R u98 Z2145 98),Z3221⟩,⟨⟨Z406,Z4121,Z406,Z406⟩,(R (R Z1392 u95 95) u123 123),Z2309,Z3591⟩,⟨Z632,Z1546,Z2537,Z3848⟩,⟨(R u80 Z828 80),Z1875,Z2804,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4063,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1199,(R u111 Z2201 111),Z3328⟩,⟨⟨(R u65 Z450 65),Z4139,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1427,Z2344,Z3639⟩,⟨Z678,(R u34 (R u1 Z1663 1) 34),(R u55 Z2606 55),Z3881⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61),Z3968⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4081,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1242,Z2242,Z3439⟩,⟨⟨Z528,Z4160,Z528,Z528⟩,(R (R Z1471 u31 31) u61 61),Z2375,Z3724⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1739 98),Z2682,Z3911⟩,⟨(R u18 Z982 18),Z2020,Z2990,Z3988⟩⟩,⟨⟨⟨Z315,(R Z4103 u103 103),Z315,Z315⟩,(R u18 Z1297 18),Z2269,Z3496⟩,⟨Z565,Z1508,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3765⟩,⟨(R u80 Z809 80),(R u34 Z1811 34),(R (R Z2747 u119 119) u125 125),Z3930⟩,⟨Z1058,Z2089,(R Z3095 u59 59),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4050,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1120 82),(R u98 Z2157 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z415 1),Z4125,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1399,(R Z2327 u125 125),Z3613⟩,⟨Z647,Z1606,(R u34 (R u18 Z2557 18) 34),Z3859⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1901 u103 103),(R u120 Z2897 120),Z3953⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4067 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u87 Z1213 87),Z2223,Z3341⟩,⟨⟨(R Z483 u2 2),Z4144,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1437,Z2358,Z3661⟩,⟨(R Z694 u16 16),(R u98 (R u65 Z1689 65) 98),Z2630,Z3898⟩,⟨(R u87 Z949 87),(R u98 Z1948 98),Z2958,Z3972⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4085,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1254,Z2254,Z3456⟩,⟨Z532,Z1481,Z2379,Z3737⟩,⟨(R u80 Z752 80),Z1746,Z2693,Z3917⟩,⟨(R u82 Z998 82),(R u120 Z2051 120),Z2997,(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u87 Z332 87),(R Z4107 u103 103),(R u87 Z332 87),(R u87 Z332 87)⟩,(R u18 Z1308 18),Z2274,Z3524⟩,⟨(R Z590 u16 16),Z1514,(R u111 Z2462 111),Z3799⟩,⟨(R u80 Z814 80),(R u34 Z1815 34),(R (R Z2752 u119 119) u125 125),Z3935⟩,⟨Z1069,Z2106,Z3113,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4054,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u87 Z1161 87),Z2170,Z3317⟩,⟨⟨(R u1 Z423 1),Z4130,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1406,Z2332,Z3617⟩,⟨Z653,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3864⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1912 34),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3959⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4072,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u120 (R u87 Z1217 87) 120),Z2229,Z3395⟩,⟨⟨Z513,Z4150,Z513,Z513⟩,(R Z1441 u90 90),Z2364,Z3690⟩,⟨Z706,(R u34 Z1719 34),(R (R Z2645 u119 119) u123 123),Z3903⟩,⟨(R u87 Z960 87),(R u55 Z1968 55),(R Z2963 u125 125),Z3976⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4092,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1273,Z2258,Z3463⟩,⟨Z548,(R (R Z1497 u95 95) u125 125),(R u127 (R u111 Z2418 111) 127),Z3745⟩,⟨(R u111 Z763 111),Z1769,(R u55 Z2703 55),Z3921⟩,⟨(R u82 Z1009 82),(R u120 Z2057 120),(R Z3015 u90 90),Z3998⟩⟩,⟨⟨⟨(R Z348 u103 103),(R Z4112 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2297 u47 47) u61 61),Z3560⟩,⟨Z620,Z1529,(R u111 (R u80 Z2470 80) 111),Z3817⟩,⟨(R u80 Z818 80),(R u98 Z1836 98),(R u120 Z2782 120),Z3940⟩,⟨(R u18 Z1081 18),(R u34 Z2119 34),(R (R Z3122 u123 123) u128 128),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1095 18),(R u34 Z2132 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z378 u16 16),Z4117,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1381,(R u111 Z2304 111),Z3578⟩,⟨Z626,Z1540,Z2499,Z3837⟩,⟨(R u80 Z825 80),Z1860,(R u120 Z2794 120),Z3946⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4059,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3324⟩,⟨⟨(R u65 Z446 65),Z4135,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1414,Z2341,Z3633⟩,⟨Z664,(R u80 Z1649 80),(R u55 Z2600 55),Z3875⟩,⟨(R u82 Z906 82),(R u34 Z1923 34),Z2922,Z3965⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4078,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u120 Z1227 120),Z2236,Z3432⟩,⟨⟨Z522,Z4156,Z522,Z522⟩,Z1453,Z2370,Z3718⟩,⟨Z735,(R u98 Z1735 98),(R u120 Z2679 120),Z3908⟩,⟨Z970,(R Z1980 u47 47),Z2971,Z3984⟩⟩,⟨⟨⟨Z305,Z4100,Z305,Z305⟩,(R Z1283 u90 90),Z2266,Z3491⟩,⟨Z558,Z1503,Z2435,Z3762⟩,⟨(R u80 Z806 80),Z1799,Z2733,Z3927⟩,⟨(R u87 Z1052 87),Z2076,(R (R Z3092 u59 59) u64 64),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4047,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1113 82),(R u98 Z2148 98),Z3222⟩,⟨⟨(R u1 Z408 1),Z4122,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1393 u95 95) u123 123),(R u111 Z2313 111),Z3593⟩,⟨Z633,(R Z1547 u90 90),Z2538,Z3849⟩,⟨(R u80 Z829 80),Z1886,(R u63 (R u55 Z2817 55) 63),Z3950⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4064,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u87 Z1210 87),(R u111 Z2207 111),Z3333⟩,⟨⟨(R u65 Z452 65),Z4140,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1428,Z2345,Z3641⟩,⟨Z680,(R u34 (R u1 Z1666 1) 34),(R u55 Z2613 55),Z3895⟩,⟨Z917,(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61),(R Z3969 u103 103)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4082,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1247,Z2247,Z3445⟩,⟨⟨Z529,Z4161,Z529,Z529⟩,(R (R Z1473 u31 31) u61 61),Z2376,Z3730⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1740 98),(R u120 Z2690 120),Z3912⟩,⟨(R u18 Z985 18),Z2026,Z2991,Z3991⟩⟩,⟨⟨⟨Z318,(R Z4104 u103 103),Z318,Z318⟩,(R u18 Z1302 18),Z2270,Z3498⟩,⟨Z575,Z1510,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3773⟩,⟨(R u80 Z810 80),(R u34 Z1812 34),(R (R Z2748 u119 119) u125 125),Z3931⟩,⟨(R u87 Z1063 87),Z2093,(R (R Z3096 u59 59) u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4051,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1121 82),(R u98 Z2160 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4126,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1400,Z2329,Z3614⟩,⟨Z650,Z1617,(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,(R u120 Z2898 120),Z3955⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4068,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u87 Z1214 87),Z2224,Z3352⟩,⟨⟨(R Z484 u2 2),Z4147,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1438,Z2361,Z3670⟩,⟨(R Z695 u16 16),(R u98 (R u65 Z1692 65) 98),Z2636,Z3899⟩,⟨(R u87 Z950 87),(R u55 Z1961 55),(R (R Z2959 u123 123) u125 125),Z3973⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4086,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1256,Z2255,Z3458⟩,⟨Z541,Z1490,Z2381,Z3739⟩,⟨(R u111 (R u80 Z754 80) 111),Z1751,Z2697,Z3918⟩,⟨(R u82 Z999 82),(R u120 Z2053 120),Z3003,Z3995⟩⟩,⟨⟨⟨(R u87 Z334 87),(R Z4108 u103 103),(R u87 Z334 87),(R u87 Z334 87)⟩,Z1341,Z2275,Z3525⟩,⟨Z615,Z1515,(R u111 (R u80 Z2465 80) 111),Z3800⟩,⟨(R u80 Z815 80),(R u98 Z1826 98),Z2753,Z3937⟩,⟨Z1074,Z2109,(R (R Z3118 u123 123) u128 128),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4055,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u87 Z1167 87),Z2185,Z3318⟩,⟨⟨(R u1 Z424 1),Z4131,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1407,Z2333,Z3618⟩,⟨Z654,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),(R u120 (R Z2908 u119 119) 120),Z3960⟩⟩,⟨⟨⟨Z194,Z4073,Z194,Z194⟩,(R u120 (R u87 Z1218 87) 120),Z2230,Z3399⟩,⟨⟨Z516,Z4151,Z516,Z516⟩,(R Z1442 u90 90),Z2365,Z3697⟩,⟨(R u80 Z713 80),(R u34 (R Z1729 u2 2) 34),(R (R Z2646 u119 119) u123 123),Z3904⟩,⟨(R u87 Z961 87),(R u55 Z1970 55),(R (R Z2964 u123 123) u125 125),Z3978⟩⟩,⟨⟨⟨Z262,Z4093,Z262,Z262⟩,Z1274,Z2259,Z3464⟩,⟨Z550,(R (R Z1499 u95 95) u125 125),(R u127 (R u111 Z2420 111) 127),Z3756⟩,⟨(R u111 Z765 111),Z1780,(R u55 Z2704 55),Z3923⟩,⟨(R u82 Z1011 82),(R Z2059 u103 103),(R Z3016 u90 90),Z3999⟩⟩,⟨⟨⟨Z363,(R Z4113 u103 103),Z363,Z363⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2299 u47 47) u61 61),Z3561⟩,⟨Z621,Z1530,(R u80 Z2474 80),Z3823⟩,⟨(R u80 Z819 80),(R u98 Z1837 98),(R u120 Z2783 120),Z3941⟩,⟨(R u18 Z1082 18),(R u34 Z2122 34),Z3177,(R Z4038 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
