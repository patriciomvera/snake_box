import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2512264 : Store4 := (node (node (node (node (node (lf 548871) (lf 7852204085) (lf 136903762026649) (lf 3342675)) (node (lf 30238650343447) (lf 1126003273486450842) (lf 15101264080) (lf 85772107743256)) (node (lf 990895282651873420) (lf 5436416009) (lf 132507057856721) (lf 131953073193006)) (node (lf 11342766217) (lf 6107619411) (lf 1139544861982818492) (lf 126458870415456))) (node (node (lf 1171597) (lf 1396146124410372118) (lf 138003542139083) (lf 3490145)) (node (lf 117658348617879) (lf 139101174472891) (lf 128108608413863) (lf 95667980976156)) (node (lf 53328528793629) (lf 1679563) (lf 139104933028021) (lf 105565599039546)) (node (lf 7315234859) (lf 14564368595) (lf 3178773) (lf 138553901154406))) (node (node (lf 1171471) (lf 66524816023577) (lf 68725987057693) (lf 3342709)) (node (lf 828746454143238280) (lf 1581121) (lf 136905372803273) (lf 102265185058846)) (node (lf 53330676293649) (lf 14027415751) (lf 1693419988130267192) (lf 15369502784)) (node (lf 12953444525) (lf 1540279456911376406) (lf 3244331) (lf 12953444525))) (node (node (lf 14026940553) (lf 136901614182553) (lf 139103053652125) (lf 83572547584016)) (node (lf 12550643867) (lf 1876169) (lf 68726792478765) (lf 14630469667)) (node (lf 88859811084653856798556166) (lf 16174948553) (lf 2072701) (lf 123159664394326)) (node (lf 864786797510852752) (lf 66526426882121) (lf 3522875) (lf 864786797510852752)))) (node (node (node (lf 1543626759) (lf 16443154611) (lf 136903761928345) (lf 3490135)) (node (lf 30238650327059) (lf 35738222026805) (lf 827491) (lf 102264782405656)) (node (lf 1288047087694594070) (lf 14564270279) (lf 132506990739664) (lf 105565330604086)) (node (lf 1908905) (lf 120410953392339) (lf 3187075) (lf 138553498501216))) (node (node (lf 1269903) (lf 135801968320663) (lf 990912328639266970) (lf 3260771)) (node (lf 48932092911641) (lf 139100906021037) (lf 1044962122311188646) (lf 10469531676)) (node (lf 35736342749201) (lf 6241755211) (lf 1135043461982748852) (lf 123157785346106)) (node (lf 1548461) (lf 14832836821) (lf 3359007) (lf 136355548954736))) (node (node (lf 10671497359) (lf 136901614297269) (lf 123709890977949) (lf 3424633)) (node (lf 972878684850667656) (lf 175926222979104) (lf 9150634525732254580904) (lf 119857371365406)) (node (lf 811043) (lf 13960298638) (lf 136905641238745) (lf 136352327729216)) (node (lf 11745435793) (lf 119311441649815) (lf 3162419) (lf 11745435793))) (node (node (lf 1812127763) (lf 9150449853405299277976) (lf 9298167940976811278492) (lf 100065222246416)) (node (lf 14698373275) (lf 125358554317000) (lf 139104127393965) (lf 16643981347)) (node (lf 127005875364007) (lf 16174948497) (lf 1711436585662906428) (lf 14362165334)) (node (lf 1466419) (lf 103972048106303450790821912) (lf 3440961) (lf 1466419)))) (node (node (node (lf 4764917767) (lf 12685058197) (lf 9150593986187843141784) (lf 3391835)) (node (lf 47830836371463) (lf 68723570860085) (lf 1908965) (lf 119856968712216)) (node (lf 87421510402190) (lf 15638077641) (lf 203417436438578) (lf 123157516910646)) (node (lf 58827831894059) (lf 14631485651) (lf 3326211) (lf 1876074))) (node (node (lf 1663131) (lf 1107986125593821334) (lf 1810525) (lf 3309929)) (node (lf 84122774184073) (lf 106115557073053) (lf 66527500754985) (lf 15369207836)) (node (lf 35736342732825) (lf 14832738507) (lf 16712130775) (lf 131953878499386)) (node (lf 1433647) (lf 14832803989) (lf 3522847) (lf 1433647))) (node (node (lf 11745239183) (lf 136901614297257) (lf 121510733389981) (lf 3187075)) (node (lf 50029859676187) (lf 614467) (lf 7315742763) (lf 10604068894)) (node (lf 1482921) (lf 53331750395921) (lf 1121531563521933496) (lf 15033172035)) (node (lf 16174669969) (lf 972895731106496662) (lf 3424567) (lf 16174669969))) (node (node (lf 10182981059645553156114) (lf 1414163272303001642) (lf 1585320401323098192) (lf 119856431841296)) (node (lf 51131384569877) (lf 15503794375) (lf 925799) (lf 11677491246)) (node (lf 126456052433063) (lf 132506252353737) (lf 139105067180253) (lf 123159932829786)) (node (lf 92484965266054652776169490) (lf 123709622509769) (lf 3178821) (lf 92484965266054652776169490)))) (node (node (node (lf 92919001391241) (lf 31339772796951) (lf 1558296054712582170) (lf 3318163)) (node (lf 118208171548823) (lf 68723839311901) (lf 7047274535) (lf 10201415704)) (node (lf 87421510402190) (lf 1663051) (lf 8121131093) (lf 12214681654)) (node (lf 12550774955) (lf 7852433491) (lf 3514795) (lf 16913309820))) (node (node (lf 13758505101) (lf 66524816023607) (lf 53332555816989) (lf 3424627)) (node (lf 119307280507017) (lf 139100905906333) (lf 132506789404873) (lf 136349911810076)) (node (lf 53330676293661) (lf 15906513101) (lf 16577650871) (lf 117660629778496)) (node (lf 11745452175) (lf 48934106587159) (lf 3309861) (lf 11745452175))) (node (node (lf 11745353871) (lf 136901614280857) (lf 139103322218701) (lf 3416479)) (node (lf 50031738707987) (lf 630857) (lf 7181262891) (lf 11677319203)) (node (lf 1876149) (lf 15101206733) (lf 16980599003) (lf 16107044931)) (node (lf 12953395345) (lf 1777753) (lf 3359035) (lf 12953395345))) (node (node (lf 117110136348821) (lf 138001394393267) (lf 123709890961617) (lf 9664544784)) (node (lf 121508719730837) (lf 1646665) (lf 843823) (lf 11677769774)) (node (lf 7046897705) (lf 8855446076609772716176) (lf 1139548161054703836) (lf 131956025983066)) (node (lf 12483739827) (lf 119311441666201) (lf 3162439) (lf 12483739827))))) (node (node (node (node (lf 1161964990027153414) (lf 12416622771) (lf 136904298930377) (lf 3359063)) (node (lf 47830836387863) (lf 1126003273486385306) (lf 1859683) (lf 86871619387416)) (node (lf 8117414155484147122316) (lf 7047159881) (lf 16175177961) (lf 136351119769646)) (node (lf 15637749927) (lf 5839151123) (lf 2056439) (lf 15033253984))) (node (node (lf 1269901) (lf 101717107957911) (lf 138003542139035) (lf 3514795)) (node (lf 117659959230615) (lf 103916399665309) (lf 135805189808295) (lf 100066027552796)) (node (lf 18144022437905) (lf 1794251) (lf 136905641074869) (lf 12482797626)) (node (lf 7315365933) (lf 14832804051) (lf 3375385) (lf 16107044970))) (node (node (lf 17043571204103) (lf 94298575369917379513745432) (lf 123709890978005) (lf 3252619)) (node (lf 972861642219094152) (lf 175926223011896) (lf 136905372803241) (lf 105563719991326)) (node (lf 319523) (lf 14027415695) (lf 1693419988130136120) (lf 126456722931776)) (node (lf 11745468561) (lf 1540278906820018198) (lf 3309867) (lf 11745468561))) (node (node (lf 936828446616682632) (lf 7084382990303170461848) (lf 9298167940976811344076) (lf 85771570872336)) (node (lf 14698127515) (lf 1745101) (lf 139104396091597) (lf 1876003)) (node (lf 100617059377319) (lf 14027399313) (lf 68727329235005) (lf 14362124374)) (node (lf 1080969475363537064) (lf 66526426882073) (lf 3350935) (lf 1080969475363537064)))) (node (node (node (lf 2617368583) (lf 12685090997) (lf 9150593986187843240136) (lf 3539287)) (node (lf 47830836371475) (lf 35738222026797) (lf 860261) (lf 105563317338136)) (node (lf 1288047087694594062) (lf 15638012103) (lf 7852417075) (lf 12214362166)) (node (lf 15637881001) (lf 119861130461395) (lf 3227907) (lf 15435874405))) (node (node (lf 1400975) (lf 1107986675685277862) (lf 1126020867820241050) (lf 3342691)) (node (lf 84628054144109948558278664) (lf 139100906021021) (lf 1108013067185733798) (lf 117658213859356)) (node (lf 53328528793617) (lf 6241787981) (lf 1117027413064843444) (lf 15369453626)) (node (lf 1417357) (lf 16443449557) (lf 3408159) (lf 138554572243056))) (node (node (lf 1187983) (lf 106115288719529) (lf 139103053766869) (lf 3449251)) (node (lf 972878684850651272) (lf 12953559225) (lf 9150666052578913616040) (lf 123155906297886)) (node (lf 368681) (lf 13960265870) (lf 136905641107641) (lf 138551351017536)) (node (lf 16174669993) (lf 118211661586583) (lf 3277107) (lf 16174669993))) (node (node (lf 3422773267) (lf 1531963) (lf 9298154428528259072156) (lf 102264245534736)) (node (lf 981886983952629915) (lf 1630279) (lf 1080994217999302828) (lf 100067235512366)) (node (lf 100067236446375) (lf 132506252353741) (lf 1711436585126035516) (lf 131955757547606)) (node (lf 3959857203) (lf 123709622509781) (lf 3506497) (lf 3959857203)))) (node (node (node (lf 4765048839) (lf 16443220149) (lf 9150593986187708924056) (lf 3440987)) (node (lf 47832447049751) (lf 68723570860077) (lf 1941733) (lf 123155503644696)) (node (lf 10671571094) (lf 15638143177) (lf 203416228479026) (lf 12214640694)) (node (lf 10994736874783114616866) (lf 1744981) (lf 3350935) (lf 16108003440))) (node (node (lf 1663147) (lf 1515577) (lf 53332555817045) (lf 3285391)) (node (lf 101715094462613) (lf 139101174472877) (lf 66527500509225) (lf 126454307012636)) (node (lf 53328528777241) (lf 15906480331) (lf 16712130743) (lf 136351925076026)) (node (lf 3154436111) (lf 16443416725) (lf 3178789) (lf 3154436111))) (node (node (lf 11745353871) (lf 136901614297241) (lf 139103053766813) (lf 3219847)) (node (lf 50031738724379) (lf 680003) (lf 59930564976683) (lf 131951999451166)) (node (lf 1876137) (lf 62128917192777) (lf 1121531563521802424) (lf 1876035)) (node (lf 12953428113) (lf 1108004270019068054) (lf 3506487) (lf 12953428113))) (node (node (lf 99516339658901) (lf 1414163272303001626) (lf 1585320401323098144) (lf 123154966773776)) (node (lf 103914386186389) (lf 127008023060679) (lf 925743) (lf 117659421818926)) (node (lf 1384489) (lf 123709085524113) (lf 139105067180221) (lf 15369715802)) (node (lf 102816619602099) (lf 136904298930391) (lf 3195205) (lf 102816619602099)))) (node (node (node (lf 110512261243017) (lf 1396146674501828646) (lf 1558295504352788506) (lf 3375457)) (node (lf 118209782161559) (lf 106115557187765) (lf 6913024071) (lf 131951596797976)) (node (lf 18144022470681) (lf 58829979623499) (lf 8389566549) (lf 131953610063926)) (node (lf 12550791339) (lf 7852499029) (lf 3547567) (lf 15435907174))) (node (node (lf 11611119757) (lf 66524279136281) (lf 68725718605853) (lf 3506547)) (node (lf 119309428007063) (lf 7084401006900703232156) (lf 132506789404841) (lf 138548935098396)) (node (lf 35736342700049) (lf 14027432077) (lf 2039929) (lf 119859653066816)) (node (lf 11745419407) (lf 1540279456911474758) (lf 3326245) (lf 11745419407))) (node (node (lf 1187857) (lf 106115288604825) (lf 123709890863261) (lf 3441021)) (node (lf 10671595675) (lf 11953940565911115726914) (lf 1941613) (lf 12214255651)) (node (lf 125356406571176) (lf 16174948557) (lf 16980598971) (lf 16643981379)) (node (lf 16174817449) (lf 53332287348809) (lf 3391803) (lf 16174817449))) (node (node (lf 116560313385109) (lf 138001394393243) (lf 123709823844560) (lf 131951059927056)) (node (lf 846763051944411276) (lf 5436416071) (lf 1974385) (lf 15369355310)) (node (lf 7046766601) (lf 1728595) (lf 1139548161054703804) (lf 136354072559706)) (node (lf 4094074931) (lf 136903762043033) (lf 3342663) (lf 4094074931))))) (node (node (node (node (lf 1006706695) (lf 12685058227) (lf 123709622395033) (lf 3408215)) (node (lf 47830433718279) (lf 1126002723126591642) (lf 106993846205060452603936802) (lf 95667712540696)) (node (lf 990895282651824268) (lf 99135754527527676485877768) (lf 16175177937) (lf 138550143057966)) (node (lf 1515689) (lf 6107586579) (lf 2048246) (lf 131956428636256))) (node (node (lf 1400973) (lf 101717107859607) (lf 138003407855819) (lf 3539297)) (node (lf 117659959279767) (lf 139100906021045) (lf 1108013067185963206) (lf 102265050841116)) (node (lf 35736342749209) (lf 1679437) (lf 139104664330421) (lf 117660227125306)) (node (lf 1417387) (lf 16443416787) (lf 3490073) (lf 16643981418))) (node (node (lf 25840603766799) (lf 106115288719541) (lf 123709890977997) (lf 3375481)) (node (lf 972878684850667668) (lf 1441187618913452064) (lf 9150666052579048063144) (lf 10603749406)) (node (lf 352291) (lf 13624729743) (lf 1693419987324829752) (lf 12885770304)) (node (lf 16174669997) (lf 119311441748167) (lf 3326251) (lf 16174669997))) (node (node (lf 1812111379) (lf 9150449853405433594024) (lf 8265136760400524181660) (lf 86871082516496)) (node (lf 12550660251) (lf 1876173) (lf 139104396091565) (lf 15435874339)) (node (lf 127005338443943) (lf 16175079633) (lf 1711436585663037532) (lf 15369683030)) (node (lf 1080959579624636560) (lf 66526963769417) (lf 3375425) (lf 1080959579624636560)))) (node (node (node (lf 4764852231) (lf 12416622741) (lf 8265118743802991411352) (lf 3293529)) (node (lf 47832446984211) (lf 35738222026781) (lf 958565) (lf 10201096216)) (node (lf 1288047087694561294) (lf 13490512009) (lf 203417436569682) (lf 117659958689846)) (node (lf 15637749897) (lf 14363033811) (lf 3260675) (lf 15436914790))) (node (node (lf 1663119) (lf 1107986675685277846) (lf 1126020867820175514) (lf 3178857)) (node (lf 84628054252200188107210772) (lf 106115557138589) (lf 1108012517094375590) (lf 119857237147676)) (node (lf 53330676293663) (lf 7315628109) (lf 1135041811574325428) (lf 126456320278586)) (node (lf 1941677) (lf 14564368533) (lf 3440927) (lf 138555109113976))) (node (node (lf 96217938927759) (lf 106115288719513) (lf 121510733455517) (lf 3506553)) (node (lf 1269787) (lf 12953551032) (lf 7315742819) (lf 15369224222)) (node (lf 10773348927599370633250) (lf 13557612686) (lf 136904835801273) (lf 14362001475)) (node (lf 12953444497) (lf 135804116164759) (lf 3359031) (lf 12953444497))) (node (node (lf 5570256915) (lf 33539064487963) (lf 1843297) (lf 105562780467216)) (node (lf 1286173) (lf 12027736542807803314182) (lf 1135037413527748780) (lf 102266258800686)) (node (lf 126455515512999) (lf 123709085556881) (lf 14020088509751603462204) (lf 136353804124246)) (node (lf 3959873587) (lf 136903762043093) (lf 3522881) (lf 3959873587)))) (node (node (node (lf 13745036271623) (lf 9002857885867424759956) (lf 1558296054712647754) (lf 3490139)) (node (lf 47832446984199) (lf 68723570860061) (lf 2007269) (lf 15369175064)) (node (lf 10671571086) (lf 14564270217) (lf 2007157) (lf 15369420854)) (node (lf 102816082665643) (lf 5973385299) (lf 3416479) (lf 16643981413))) (node (node (lf 909820593553129612) (lf 35737953558569) (lf 53332555817037) (lf 3359091)) (node (lf 119307280507029) (lf 139101174472861) (lf 108807456308923179341512744) (lf 10469851164)) (node (lf 35736342732817) (lf 13758980237) (lf 16577781975) (lf 138550948364346)) (node (lf 1360112928808026126) (lf 9003002018649834406036) (lf 3195173) (lf 1360112928808026126))) (node (node (lf 1302671) (lf 106115288703129) (lf 139103322218709) (lf 3375485)) (node (lf 32437673615379) (lf 811075) (lf 7181459531) (lf 136350046027806)) (node (lf 1482925) (lf 53331750363153) (lf 1121531562716496056) (lf 15435874371)) (node (lf 16174817453) (lf 1108004270018969750) (lf 3522871) (lf 16174817453))) (node (node (lf 117108525703317) (lf 1414163272302936090) (lf 1585320401323032608) (lf 15369109520)) (node (lf 121506572230805) (lf 15503909063) (lf 876647) (lf 119858445107246)) (node (lf 3825541159) (lf 132505178546321) (lf 139104664527069) (lf 126458467762266)) (node (lf 12215287987) (lf 123709622509721) (lf 3293509) (lf 12215287987)))) (node (node (node (lf 109962438246537) (lf 1396146674501828630) (lf 138003542139091) (lf 3408225)) (node (lf 118209782210711) (lf 106115557187757) (lf 6913024039) (lf 136349643374616)) (node (lf 18144022470673) (lf 1486246156249423938) (lf 112434676557187076642734132) (lf 136351656640566)) (node (lf 102266259734699) (lf 6241820693) (lf 3383707) (lf 131956831289446))) (node (node (lf 13758603405) (lf 66524816023605) (lf 68725987057749) (lf 3539315)) (node (lf 101715094446217) (lf 9298010295745849426076) (lf 136904835915977) (lf 95668115193886)) (node (lf 53328528744465) (lf 15906611405) (lf 66528305946681) (lf 123158187999296)) (node (lf 96218744414351) (lf 12617969311018801217558) (lf 3162407) (lf 96218744414351))) (node (node (lf 9731956873) (lf 136902151184553) (lf 139103322218653) (lf 3539325)) (node (lf 102815008792731) (lf 1679561) (lf 68727060930667) (lf 12885426211)) (node (lf 1368103) (lf 14027432081) (lf 16846119099) (lf 16912449603)) (node (lf 16174620817) (lf 66526963769431) (lf 3440955) (lf 16174620817))) (node (node (lf 116560313417877) (lf 846779546229620890) (lf 15101296856) (lf 136349106503696)) (node (lf 990878240020267148) (lf 7047028807) (lf 7584194665) (lf 126455514972206)) (node (lf 1384615) (lf 5839167571) (lf 1139548161054572732) (lf 138553095848026)) (node (lf 7852171315) (lf 136904298930389) (lf 3424585) (lf 7852171315))))) (node (node (node (node (lf 2617319431) (lf 12148170901) (lf 136904298930329) (lf 3424599)) (node (lf 47832447000599) (lf 1548349) (lf 1868003) (lf 100065759117336)) (node (lf 1302559) (lf 14027399367) (lf 16175145169) (lf 102266795671606)) (node (lf 1384585) (lf 102157552558725185994768402) (lf 3162371) (lf 136354475212896))) (node (node (lf 1663117) (lf 100617327796375) (lf 1126020867820241098) (lf 3162467)) (node (lf 1253401) (lf 103916399599773) (lf 1108013067185963174) (lf 105563585773596)) (node (lf 53328528793625) (lf 5436448843) (lf 1135043461982748884) (lf 119859250413626)) (node (lf 12684992683) (lf 14295916693) (lf 3522841) (lf 16912449642))) (node (node (lf 1215997189231337478) (lf 101717107974297) (lf 139103322218715) (lf 3408249)) (node (lf 7969822186296669536392) (lf 175926223011872) (lf 8855486620552901755048) (lf 117658348077086)) (node (lf 417827) (lf 13960298694) (lf 136905775554745) (lf 131954281152576)) (node (lf 12953444521) (lf 119311441748119) (lf 3359023) (lf 12953444521))) (node (node (lf 3422724115) (lf 9150418326558640242840) (lf 9298167940976811344028) (lf 95667175669776)) (node (lf 14698143899) (lf 1876181) (lf 132507057627309) (lf 868387)) (node (lf 127005875314855) (lf 15101206673) (lf 1711436585663037500) (lf 126458199326806)) (node (lf 1080969475229286544) (lf 66526963769369) (lf 3408193) (lf 1080969475229286544)))) (node (node (node (lf 2617434119) (lf 16443187381) (lf 9150562459341049888920) (lf 3359067)) (node (lf 30238650327047) (lf 68723839311931) (lf 1876195) (lf 117657945423896)) (node (lf 1288046537603203086) (lf 14564335817) (lf 203417436569650) (lf 119858981978166)) (node (lf 1400875) (lf 14631469267) (lf 3293443) (lf 868453))) (node (node (lf 1400987) (lf 1107986675685179542) (lf 1126020317460381850) (lf 3211625)) (node (lf 84628054252200188107210760) (lf 139101174472885) (lf 1908841) (lf 123155772080156)) (node (lf 18143888220177) (lf 14027432139) (lf 16712130791) (lf 12483117114)) (node (lf 15906349229) (lf 16443482325) (lf 3490079) (lf 15906349229))) (node (node (lf 10671497359) (lf 136902151184567) (lf 139103053766861) (lf 3539321)) (node (lf 32437673631771) (lf 581699) (lf 7315742795) (lf 126454441230366)) (node (lf 1417385) (lf 1712209) (lf 1121531563521933528) (lf 14630469699)) (node (lf 16174817455) (lf 1108004270019068102) (lf 3408183) (lf 16174817455))) (node (node (lf 1220629) (lf 32439015923739) (lf 53332555800609) (lf 117657408552976)) (node (lf 51129237069845) (lf 14430052551) (lf 925803) (lf 105564793733166)) (node (lf 126456052383911) (lf 132505178579089) (lf 139105067245789) (lf 138552827412566)) (node (lf 3691405331) (lf 119311441764505) (lf 3547567) (lf 3691405331)))) (node (node (node (lf 40134926016521) (lf 1499191) (lf 1558296054712647706) (lf 3539291)) (node (lf 100615985504407) (lf 68723839311925) (lf 1892455) (lf 126454038577176)) (node (lf 10671538318) (lf 15638012041) (lf 8389599349) (lf 126456051843126)) (node (lf 11745468587) (lf 6241820755) (lf 3449251) (lf 16644874360))) (node (node (lf 10537279629) (lf 35737953558553) (lf 68725987057755) (lf 3391859)) (node (lf 101715094462601) (lf 139100905971869) (lf 136905372803303) (lf 131951865233436)) (node (lf 53328528777233) (lf 14832771277) (lf 16577781943) (lf 12885450816)) (node (lf 11745452199) (lf 1761367) (lf 3227941) (lf 11745452199))) (node (node (lf 1433743) (lf 136902151184565) (lf 123709890928797) (lf 3391869)) (node (lf 50031738740763) (lf 598083) (lf 7181459499) (lf 138549069316126)) (node (lf 1876141) (lf 62128917192721) (lf 1121530463204868280) (lf 868419)) (node (lf 16174653585) (lf 1108003719927611542) (lf 3211577) (lf 16174653585))) (node (node (lf 117110136316053) (lf 1414162721943142426) (lf 1585320401054597152) (lf 126453501706256)) (node (lf 121508719730843) (lf 126458200129735) (lf 876591) (lf 123156980039726)) (node (lf 7046766631) (lf 132506252353681) (lf 139104664395965) (lf 14630600794)) (node (lf 12483723443) (lf 136903762043081) (lf 3342661) (lf 12483723443)))) (node (node (node (lf 109962438312073) (lf 1396146674501730326) (lf 121510733439131) (lf 3440993)) (node (lf 100066162573463) (lf 106115557187741) (lf 135805324288199) (lf 86871887822876)) (node (lf 35736342749213) (lf 14698520779) (lf 139104933028053) (lf 138550679928886)) (node (lf 4094009387) (lf 7852433429) (lf 3244303) (lf 136354877866086))) (node (node (lf 918828892453732493) (lf 66524816023593) (lf 68725987057741) (lf 3178869)) (node (lf 119309428007061) (lf 9298023808193998979228) (lf 136904835915945) (lf 100066161770526)) (node (lf 53330676293657) (lf 15906480269) (lf 1693419988130267224) (lf 12885729344)) (node (lf 96218677297294) (lf 1540279456911474710) (lf 3309863) (lf 96218677297294))) (node (node (lf 14026940557) (lf 136902151184537) (lf 139103053717661) (lf 3383707)) (node (lf 120407194837147) (lf 1745097) (lf 68726792478797) (lf 14362001443)) (node (lf 56628540153895) (lf 15101206729) (lf 138555311210682) (lf 119861129461846)) (node (lf 16174817425) (lf 53332287348761) (lf 3506491) (lf 16174817425))) (node (node (lf 1237015) (lf 1126003273486450858) (lf 15101296848) (lf 138548129792016)) (node (lf 990895282651873428) (lf 7047094345) (lf 7584161873) (lf 11677810734)) (node (lf 12416524455) (lf 6107603027) (lf 1139548160517701820) (lf 15369764960)) (node (lf 4094107701) (lf 123709622493337) (lf 3342667) (lf 4094107701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd223d7c30f05d1 0x1bf23d8c34d060e 0x1c023d9c79d09e6 0x1ece3d984f109f2) (w 0x17942d4c65f0b51 0x1a5a3dbc1090f6b 0x197c2f247b987ce 0x1ef63da82c68f77)) (q (w 0xd223dfc0d70211 0x17b23e0c05106ba 0x1f0e16485ed8b36 0x1ee63cf87b90f01) (w 0x16bc16485990bd5 0x1f1e32586488f8b 0xb242a087c98bd2 0x1f3606b87288f97))) (q (q (w 0x171a3e7c3f905d1 0x192c30f45c78cbe 0x11dc3e9c6490fa3 0x186a3ebc5430fab) (w 0x197c32247d98b52 0x176632f85d88fb7 0x8b23edc7db0b99 0x60c26547dd8466)) (q (w 0x1f8619787ae8fbf 0xd8c17447e38696 0xc8417447e586ba 0x16c62cd85b08fcf) (w 0x4b43f4c0930f7d 0x1fb614686b68fd7 0x11da3f7c07f0459 0x1e723f8c357027a)))) (q (q (q (w 0x42a3cec4ef09ea 0x1fd609687f381ae 0x19ca3f1c7e30699 0x19da3fbc12d0252) (w 0xd2a3fcc66f05ea 0x19442e447fb86ce 0x1ff604e81188b93 0x13223ffc2390435)) (q (w 0xb0a400c30b0942 0xc3c1ea4803851e 0x2040864805860e 0x17642f24807824e) (w 0x1f861d087e09013 0x12dc405c169094d 0x1bbc38487430a66 0x1612406c7490e8e))) (q (q (w 0x1ed4086480f8a72 0x9540ad4811858e 0x205620284809027 0x205e32b86590c39) (w 0x161240cc3650901 0x264089481b8a6a 0x207e04c8116903b 0x1baa410c0590229)) (q (w 0x188c310482380b2 0x11d4412c5eb0c43 0x97c2038556904f 0x20a624884950f2e) (w 0x1742415c3710901 0x1f6423a45d18b2e 0x195c32c85e6905b 0x183a418c2c7105f))))) (q (q (q (q (w 0x20ce30d860f8cbe 0x176a41ac5990bbd 0x20de2d585db8cb2 0x1c9a41ac8350c29) (w 0x195241cc0e101c6 0x209c163483b8c1e 0x20f61af82e8904f 0x11f4240845908aa)) (q (w 0x210617a8346907f 0x11fa41ec4451079 0x210e174845906b2 0x211641f840507fe) (w 0x211e22c845505d1 0x212615981ad0afd 0x10b2409c25b1025 0x212e2ac844f063e))) (q (q (w 0xb1a3e7c3ef0f9d 0xd64174484d904a 0x214632f85cc909f 0xb1a429c7c90a85) (w 0x21442f248558bda 0x8b242cc21f10af 0x16642e9485b8a72 0x124c24a857890bb)) (q (w 0x2186325860690bf 0x21961e088638b5a 0x1914433c65f0c05 0x21ae2e885ac90d3) (w 0x21b62d7885d0441 0x21be12680970181 0x1ce438682390ed9 0x21ce0b4823090e3)))) (q (q (q (w 0x88243ac44f05d1 0xf7438e487783da 0x186a43cc7110e1a 0x196432b487b90ce) (w 0x16662cc85ae90fb 0x180a2d7c3fb0aa5 0x1eee16386038f76 0x1c4439e82390f0d)) (q (w 0x220602a811490ff 0x211438f488381ca 0x7040ad48858e2a 0x22263b2815a910f) (w 0x15ea445c5f105b5 0x204c446c493092a 0x1e640ad488f8ab6 0x13cc27c84b49123))) (q (q (w 0x5342c985ba9127 0x16ee02b81be8b27 0x221a44ac55b0b09 0x138c2844887838e) (w 0x22660298118912f 0x176c2e7489b81ca 0x9ca44ec22104e6 0x15642c2489f83da)) (q (w 0x228e32c86109143 0x229e20b88a58c0a 0x1eaa454c381082d 0x73c3d548ab86ca) (w 0x12dc3b348ad8e0a 0x221c37b48af8ed6 0x6240ad48b18efe 0x154c2aa82131167)))))) (q (q (q (q (q (w 0xcc423f48b58352 0x22de02c83590692 0x101c29988291169 0x22d612682cd0a76) (w 0x8441d880f900f9 0xd2c016834681f3 0xd1c19882e89173 0x219408648bb88fe)) (q (w 0x22fe35e86f3117b 0x11f2460c3591175 0x1f2461c0cb01f2 0x44c1d6821101e6) (w 0xb3404b886f1186 0xc8c21340f3849a 0x1b4c27786d090df 0x23160b481be9187))) (q (q (w 0xd2c1a482f70066 0xa3435d48c780ae 0xa3435948c9851e 0xe0439d48cb8e5a) (w 0x13dc39748cd8aba 0x432468c6ed119f 0x3d403e47c58f8a 0x81c03e40f58762)) (q (w 0x1abc068877091a7 0x13d427887a291ab 0x124424a855091af 0x1e8c27b870091b3) (w 0x13cc27786fe91b7 0x1c0a46dc8db11bb 0x1e0a46fc6f307ba 0x238e37b88e189ee)))) (q (q (q (w 0x1abc3c4843b0ee1 0xb7c171837891cb 0x23a628b854291cf 0x9d22cbc5970c92) (w 0x23a2324c2950322 0x192c31c48e98c8a 0x18d22eec5dd0c73 0x55413246358cbe)) (q (w 0x145c2b4465f829e 0x16562ca865711d7 0x15a4476c82f0589 0x23c6417856891df) (w 0x18dc479c6590b9d 0x23de322854491eb 0x13b247cc34f0695 0x82c14048fb8926))) (q (q (w 0x202413948fd8406 0x24060f682c511ff 0x16cc481c6510b0d 0x1502482c14d0006) (w 0x14642a14907895e 0x242e1f385429213 0x18da486c5170da9 0xc5400e46378cb2)) (q (w 0x1e7c29a876c921f 0x14bc29887669223 0x8e43a249119222 0x243436b49138f4a) (w 0x16242c38002921b 0x162618382f68b0f 0x87248ac0df0229 0x144248bc59d0b9a))))) (q (q (q (q (w 0x246e0f689198a2e 0x151248ec1ed04e1 0x16241a447db8fb6 0x7b410e4589869a) (w 0x16762ce85cd123f 0xa3c16285cd8bca 0x8dc11c869c9243 0x1ccc0c887029247)) (q (w 0x1bac11c86ee8323 0x249e1b082e8924b 0x242a2cdc59b0bc1 0x176432a45e18476) (w 0x24a611c82c89217 0x24ae0ae818f037d 0x1e1a496c2390d85 0x21d2497c7110a66))) (q (q (w 0x21d6213844b8896 0x872498c3ab0a55 0x14542be493390ae 0x24de01781be926b) (w 0x13aa49cc3a50719 0x12e4284493b8a0a 0x24fe26d8508927b 0x20f24a0c3af0afd)) (q (w 0xd9423d483d8886 0x45c01481129287 0x251e11d8748928b 0xba24a4c2f50699) (w 0xa54353494b888a 0x253e1d482e8929b 0xd1a4a8c0590691 0x5540f3495385de)))) (q (q (q (w 0x1f863f083d492ab 0x255e28481890991 0xba24acc3ab05d1 0xaea4adc3eb07e2) (w 0x100c174495d8352 0x258618482e892bf 0x14b2479c8f30c21 0x258e2a78555041e)) (q (w 0x16124b2c4431295 0x196430249678aba 0x25ae1f1854292d3 0x131a4b6c3a3071d) (w 0x25be2a785530316 0x213a4b8c1890aa9 0x1641a6484f86be 0x25d61b2834692e7))) (q (q (w 0xb6c00189030be1 0xb340c282668be3 0xdc61b882e884cf 0x11f2481c0490229) (w 0xb324bbc481066e 0xc3c23e49798352 0xeac2bc497b88fe 0x25fe1d0838c92fb)) (q (w 0x26063af80d30d55 0x11a2426c84d08e5 0x11da233c46705c6 0x111c2be446986ae) (w 0x153c0c585529307 0x261e3ec8472930b 0x16aa4c4c0830211 0x23cc10e46598cb2))))))) (q (q (q (q (q (q (w 0x23ce1c081ed082e 0x262e18883070955 0x263610e886b0219 0xb124c7c2990589) (w 0xcf4276485390a6 0x264643d847689db 0x196430849938782 0x196629785508c23)) (q (w 0x265620283ff05d1 0x257a4cbc2410591 0xdac1b8495f87fa 0x14240d684ec86e3) (w 0x824109827e89db 0x42c3ec84769333 0x266e06781088fb3 0x2676330811d0d01))) (q (q (w 0x6fa4cfc2f507ad 0xa41a449a182fa 0x20cc23949a38062 0x188c31d49a5882e) (w 0x17fa4d3c6150a1a 0xc18e85910bc6 0x217642e86089353 0x21ac10e49ab843a)) (q (w 0x11ca4d6c10910d7 0x432303c6070fa2 0x4223e8c3bf10c6 0x26be049886590ca) (w 0xb324d8c2b50599 0x17dc16d49b3853e 0x195c4b483c08bef 0x20be417856a8caf)))) (q (q (q (w 0x1752304c6230c11 0xd3c1a345d58bde 0xa3c377496985d6 0x26de14a8272936b) (w 0x1af24dcc5d50441 0xd1a4ddc667009e 0xfcc23d49bd85ee 0x27060b6822a937f)) (q (w 0x4224e1c83308e9 0x61411749c58126 0x1bbc0ef8666938f 0x272e096812b1393) (w 0x15524e6c861077d 0x273e25f84a702fe 0x12fc4e8c167094d 0x12943ef84ac93a7))) (q (q (w 0x275625b854e8fbf 0x10624ebc183098d 0x21ec23849d981ae 0x17d416d49db8782) (w 0x277649282c48beb 0x26ee09681411375 0x18524efc2c70ddd 0x3a421746158c46)) (q (w 0x278e049821c93c3 0xb124eec9dd0ddd 0x15e438249e58f92 0x11fc1d4848093cf) (w 0x27ae257853e93d3 0xf3a4f6c34f08ed 0x12dc28449ef85ea 0x27ce127855293e3))))) (q (q (q (q (w 0x14aa293c4950a4d 0x1254296452b892a 0x200624888008a5b 0x13aa294c4950a51) (w 0x124426244eb8926 0x131e24884c6898b 0x1322265c4910995 0x125449844c98922)) (q (w 0x275629789d49263 0x64a4cfc535133d 0x122c25a4193828a 0xc76168831c896b) (w 0x7c228ec48d0a39 0xb4c1c34147828e 0x5860a1816083e3 0x1212176c2cf05d9))) (q (q (w 0x122c44943878292 0x224e249893a890b 0x274a49dc5591305 0x14bc4e749838a66) (w 0x26a616889a8939f 0xa460c2dd1181 0x1644001458f8b1e 0x162e2c580028b23)) (q (w 0x532001c58d0005 0x16d40a6458d8b66 0x16d62db814c8b67 0xb6a0a6c5b90299) (w 0x17f418242db8be6 0x188c2d243058c96 0x169e2f785a68b4b 0x17e22dbc6510c4d)))) (q (q (q (w 0x19442de45b98ca2 0x16ce32985b28b7b 0x162a16dc65305b5 0x190c2da458b8c86) (w 0x17be31986288b6b 0x1832001c6330005 0x18642c745f38c32 0x17d630c85f48b1f)) (q (w 0x16422e2c5e30b89 0xb541c345918bc6 0x123c24343878912 0x178e0c18800890f) (w 0x223a19cc3391125 0xb9446045f98542 0x183617583468bfb 0x23ea30cc5db04e5))) (q (q (w 0x34c4db4623835a 0x18a614682c48c4f 0x9d420c84d30ad9 0x134e2ed88a310fa) (w 0xefa2b6c6110215 0x26f2319c54310d2 0x18642d54643863e 0x192e06889c48c33)) (q (w 0x1af2328c4e312ad 0x188c28446538216 0x15f40d784ea9003 0x2440458590835f) (w 0x8407e4869821a 0xb1a447c0db022a 0xdb423f482f905e 0x1f242a2489388b6)))))) (q (q (q (q (q (w 0x7540ad48c18592 0xb3412d825511f7 0x215430b49b78df6 0x142426d882e90ab) (w 0xf8c4e6482f896e 0x262434249cd8b5a 0xc7c1a449d38d7a 0x27de41d841693eb)) (q (w 0x27e620b88a5077d 0x27ee1c083e30106 0x1612319c0870c65 0x13d437f49fd8a5e) (w 0x95c12e815a93ff 0x184420b4a018df6 0x34c4fb85689407 0x27fc37e49f7852a))) (q (q (w 0xba41d4881893ff 0xb22502c8db0df6 0x7b44d646038c06 0xa644188568940f) (w 0x4d4418c5170876 0x273604189cc9413 0x1fba505c087077d 0x8ec31947ef83d2)) (q (w 0x283629b85848c67 0x23c64c7843b11e1 0x21ba507c49b0a19 0x142c2a14a118712) (w 0x17944cb4a13843a 0x11fa50bc5a9142b 0x281446d8a1986ca 0x27de21d89f6940b)))) (q (q (q (w 0x286e16681a903c9 0x147c0d7c1af0af1 0x8cc28a8552943b 0x10ec20b4a1f8ad2) (w 0x145c4f34a2181a2 0x84c29549e78a2a 0x289631c86129447 0xb324d3c9a70829)) (q (w 0x28a614f8a27849a 0x288e2bc8a230afd 0x2132515c6fb02b5 0x5e425a4a2d8272) (w 0x117c23082e8945f 0x25f61d4897c9463 0xf3a519c13f0d09 0x26dc3774a35871e))) (q (q (w 0x28e625c84a4946f 0x24fa51dc2f30a6a 0x28f629f8565095e 0x15b6068856d0831) (w 0x272251fc09b02d5 0x1292520c13f027a 0x9545154a43890e 0xc1c2844a4584b6)) (q (w 0xb343774a478616 0x4e409b89c89493 0x14fc51785429393 0xb344da8146945f) (w 0x7ec14382330432 0xb6c3178a2e83f7 0x454016842c85b7 0xabc0ec8a2a8c5f))))) (q (q (q (q (w 0x199c42482cd136b 0x292e09c81370dde 0x86437585370459 0x8cc03f851103d2) (w 0x293e156815a949b 0x292c3778a450d09 0xefa525c1390266 0x205c2394a4d949a)) (q (w 0x20942394a518ad2 0x234c0634825858a 0x29562df816094a7 0x295e256830b094d) (w 0x1422516c28d1459 0x8140fa4a59869e 0x42252dc2850506 0x3841414a5d905a))) (q (q (w 0x29861b8847e94bf 0x1bf2531c3131001 0x3e40654a65894a 0xfac23e40f9859a) (w 0xbcc51a4a6794c2 0x2002534c2df0a6a 0x144225cc2dd0972 0x1f1c51e4a6b86f6)) (q (w 0x1f40654a3d90fa 0x114422682e880fb 0x8cc28a865894db 0x17b443e82c50ad2) (w 0xd3c23a86250c3a 0x17040c9482f905e 0x12dc41745b58b6a 0x18be06f862e8b83)))) (q (q (q (w 0xa5423a88170ad5 0x5ac25348178882 0x8bc10181f6905f 0x21243774a6f8462) (w 0xba2525ca4b0272 0x1292538c3f707da 0x10041744a73897a 0x8242964a758812)) (q (w 0x1bac1298659045a 0x1fc04180930d0a 0xebc4b14a778a5e 0x29e625b852f13aa) (w 0x1ebe1d483370f5d 0x258e16f84c112c5 0x155253dc38d084d 0xa3c1624a7d84be))) (q (q (w 0xb1a540c6ef14ff 0x9242a84a83851e 0xa942be4a858a42 0x9fa544c521150f) (w 0x20c4c94a8b83ea 0x84c2964a8d824e 0x28ce51986ee951f 0x2a4616f82e31409)) (q (w 0x2a4e15b82b91455 0x28aa54ac28f1099 0x2a4c2c04a978492 0x2a6e4e7882e9533) (w 0x12e22e0c28f0b81 0x2040844a9d861e 0x2a8619b82e8953f 0x24fa551c2530aa5)))))))) (q (q (q (q (q (q (q (w 0x19542388565069e 0x28ca49fc4370c36 0x28ce5158a0104b2 0x1832552c4e50af5) (w 0x240c35e460d8632 0x1052553c0cd01ae 0x219c30783bb0c1a 0x236c25b86fc8c1b)) (q (w 0x1292554c6ff09ea 0x37c4814aab85ea 0x4f435e86a10cce 0xb32556c1270266) (w 0x1bbc12f8551151e 0xba418f83491376 0x2ab434284090802 0x139c5194aaf8df6))) (q (q (w 0x1544284880102fe 0x11cc2388515069e 0x2184433861f127e 0x28ce38283810776) (w 0xb8c0738a770d79 0x13b440083330852 0x274a558c6fb0a12 0xba406680e70802)) (q (w 0x1ebc1ad83410852 0xeec1e0837b1562 0x189430d85b110ce 0x2a741ec86fb08e6) (w 0x1bd455789d385d6 0xf6425382eb1466 0x121c2528aab0de6 0x236c37f84f50dfa)))) (q (q (q (w 0x100409e86849563 0xd6c1b482e90cce 0x28cc37a89d31562 0x129c55582eb0de6) (w 0x236c37e8a9d094a 0x2aa437f848709ea 0x274e1ec86f70df6 0x26f61a383091379)) (q (w 0x274c519c52f13fd 0x225e44b88da93a7 0x2aa444b835b11b5 0x225e4e986fb14e2) (w 0x142434284e314e9 0x186c23988db1482 0x2aa41ec86fb0c1a 0x121c27a8a649563))) (q (q (w 0x219c1dd82eb0dfe 0x2ac41a784710c36 0x225c37983811552 0x225e4e983d90dee) (w 0x299602080550ca5 0x1bd2558c31f14f5 0x28cc4e988971142 0x17ec16c82ec912f)) (q (w 0x4403485911352 0xefc1dd8415082e 0x334073865285b3 0x1041dd837b085e) (w 0x17ee1a3834905d6 0x1bf2329c5230aa5 0x121c55484f51556 0xe9417449d38dfe))))) (q (q (q (q (w 0xd2c4dd86ee9567 0x1bbc2838a7c956b 0x29f609e81410d0a 0xf7c09f86070775) (w 0x94c12786850dde 0x1bf42528a9b05d6 0x121c55484f50aaa 0x274c37983810dfe)) (q (w 0x282a55bc8970dee 0x6b454b4a0b87be 0x2aa428485551536 0x2a6a54bc9cf11b6) (w 0xba255cc55504a6 0xb8c5584a1d943a 0x1bbc2e086ec9577 0x16141278a7d0aba))) (q (q (w 0xda42aa8a9b0cce 0x1c1446d8aa9152e 0x225c37b84871142 0x17064ff8ab70dea) (w 0x210444bc02d0695 0x3345324a7d85ea 0x170651985c094cb 0xefc1dd801105d9)) (q (w 0x14fc27e85649467 0xe0416c44fd8a2e 0x24fe4f5893e85b3 0x27ae30e8a3d0c3d) (w 0x28f616f82ef1469 0x24fa54bc02b0691 0x1f742a2493f8c8a 0xbd428387de8fbb)))) (q (q (q (w 0x2aac53e83110b82 0x1a1254dc6fb090e 0xf641f383d5147e 0x2ade1918840947f) (w 0x1a8255ec55912f9 0x1bb44db80d3056a 0x1c14520855b0d0a 0x105c26a850d0a2e)) (q (w 0x18144518637082a 0xbac4dd83bb0dde 0x2afe1c083470692 0x21841dd82eb112d) (w 0xe0418c84150c26 0x2b0455f85849583 0x1bfc306861b08e6 0x2afe37a88db0702))) (q (q (w 0x12bc0f487dd02d5 0x12b425285130306 0x1054175807f09aa 0x18d43e383bb077e) (w 0x186c30f88670c1e 0xe0455f834f08e2 0xb6a3eec6ff0dea 0x12bc17f8801064a)) (q (w 0x1f1c1dd853f06fa 0x15a432a865b10ce 0x1a1437789b7050e 0x11cc2388aad1376) (w 0x1564382851713d6 0x13ec24b86f10df2 0xd2417588db0b0a 0x121c37987dd068e)))))) (q (q (q (q (q (w 0xa1c1478a36864b 0x2ab443e86850ad2 0x27ac29f84730c8e 0x1c144008517095e) (w 0x16142ae85590dda 0x1f74192831f11b6 0x276a192c4870de6 0xbac2e4838303f6)) (q (w 0x12942c6850d0a1e 0x5e427084cd0522 0x15942b48543095e 0x1bb438285170a7e) (w 0x1b6437c855d0ab2 0x279c225870483f7 0x12bc280853f0a2e 0x7ec2c242918df6))) (q (q (w 0x187c31a887d0f8e 0xd3c238861b0c3a 0x1bcc46f87dd064a 0x170438186f71536) (w 0x11ca0fdc6ff090e 0x13d437e43258fa6 0x7ee0fd89fe8707 0x26d2270c2af1455)) (q (w 0x13822e4c2cd03a6 0xb7c23244e18566 0x7ec29a89fe8c8f 0x1f76285821c8fa7) (w 0x1754043823b1416 0x26d630d88670c4a 0x18324f3c0930219 0x29142e44a378702)))) (q (q (q (w 0x86417e89da8b93 0x14dc28782db0dd6 0x1bf426684df0726 0x159429f854305d2) (w 0xd3c1ad836109ea 0x27ac31a887d0f8e 0x1bec30d861d0c3e 0x145c27d86f10df2)) (q (w 0x26dc24f8ab489bf 0x15a426d82870a12 0x13b455d49eb8aca 0x1f1c29f84af1002) (w 0x2ab434289eb0cb6 0x1c1428b85830df6 0xe04306893e93d7 0x13d437e89eb0dea))) (q (q (w 0x137c2398471069e 0x236c37f87050a2e 0x13844db44df8de6 0x249434284e183b6) (w 0x187c3e385430bc2 0x13d437e85370dd6 0xbf42a2460d8dfe 0x144c2c382191116)) (q (w 0x4404684d50636 0xe041dd83bf082a 0x14dc27089248023 0xb2427086ee811b) (w 0xc6e26b85128433 0x13d437e808d0431 0x37c440408d8dfe 0x272435e86a10433))))) (q (q (q (q (w 0x4404686f51396 0x183428c89b50d0a 0x13d437e85370dd6 0x219c30786350f8e) (w 0x189430d861f0bda 0x1bfc36c86f10df2 0xc408a401191b6 0x1af428cc349011b)) (q (w 0x1384377812d1376 0x11c4520834f0d0a 0x236c26f801108e6 0x237c37981fb0e06) (w 0x4637b85c10fa6 0xb320fdc24f0599 0xcc44a7447184be 0x1386199850889bf))) (q (q (w 0x17061ad84b71082 0x249a3e9c7f30d79 0x1304400492786b6 0x254a49fc2e906c2) (w 0x1f0c312495386c2 0xb74171840a936b 0x2726046834c8817 0x272e119824d1501)) (q (w 0x188a4f5c2ef1171 0x138440043338666 0xcce199895689c3 0x188e14382a113b9) (w 0x1bbc35082b5136d 0x29043428141026e 0x219c30782d893bb 0x51a16cc4730c36)))) (q (q (q (w 0x12f42a74a418b96 0x2a060f48512948b 0x2aaa54dc3dd08ed 0x160c4e94ab5896e) (w 0x14fc1a787d493a7 0x2aac2578a7d0fab 0x1c0c28b84f50dfa 0x1c1424386ff13a6)) (q (w 0x28fa55fc5830dee 0xbd455584ad0976 0x274c3818383147f 0x1bfc2c186f3157e) (w 0x274e37b848711b6 0xd3c02089f51001 0x22fe1db8993117e 0x29dc34284011571))) (q (q (w 0x129417588bf0106 0x41c27a8aa90dfa 0x23e24fac4870dfe 0x11dc02088f985d6) (w 0x219c310810d0782 0x193c322864d0b62 0x12bc17e88be94ef 0x1be453b82db0a7e)) (q (w 0x22fe27d81070de2 0x22e42f189cb045d 0x17b43108477069e 0x12bc29f864f0c9a) (w 0x1bd42ae86ed0b06 0x1bdc0088705086e 0xa3c52445e38e06 0x143c2668567050e))))))) (q (q (q (q (q (q (w 0x150c119822d03d2 0x187c31a887d0f8e 0x1fc28b861b0c3a 0x31c02e801c9397) (w 0xd24515824700e6 0x1424205831f09ce 0x272c23b834f1002 0x129425382f102ce)) (q (w 0x20c37586850bc6 0x1bf445f807f0126 0x27d4381851709ea 0x1104350843f087a) (w 0x1bfc2ae86ed0b06 0x10dc37a848711b6 0xedc38286f70022 0x2ae437e44e793a6))) (q (q (w 0xf7c34284f51552 0xedc27383d911be 0x160c37f848713a6 0x145c3ea44e78dee) (w 0x2ad4257870314fa 0x1bdc1c185351556 0x178e37986ff0e0a 0x14d455a8a3f0e05)) (q (w 0x1bdc37985e30706 0xbfc16d45e38dfe 0x186c32284770a7e 0x29341bd886e85b7) (w 0xc8c2fd46fd8a86 0x19343108477069e 0x10dc37a84310dfa 0xb6c31a88670b52)))) (q (q (q (w 0x10fc27d84970a2e 0x1bc437b8011087a 0x178c4fe87030df2 0x139c46d8705090e) (w 0x20ba2fdc6ff0706 0x273c29784b7141a 0x17ec1ec88df0706 0x1bfc24385e3076e)) (q (w 0x139e37b84e711b6 0x139c2f1c2190d79 0x10dc37a84410d42 0x139e37b87050022) (w 0x17ee02780410fa5 0x1bf64cf83a1071d 0x16041d283ab13dd 0x29f41ad850105d2))) (q (q (w 0x129451d81831526 0x1bec46d8487095a 0x10e435084e70862 0x14d437b80110dea) (w 0x1f4e4ff86f305ea 0x1f5625283130fbd 0x22fe44585b91465 0x272e14382b513bd)) (q (w 0x5aa4e9c6090c75 0x5f40d68a2b150a 0x187c23b834f0a12 0x129c17583bb10c2) (w 0x277e29784b7094a 0xeec4fac2eb1171 0xd22519c61b10ce 0x2a9c20d83190bf6))))) (q (q (q (q (w 0x160425d8a928bf7 0x15435e44bb8a12 0x292602087f3147f 0x1a1404280150155) (w 0x3642c8806f00ea 0xc4013841b0206 0xba452483490632 0x17dc25d84e30ae6)) (q (w 0x14542fd866706aa 0x16c42d388a305b6 0xeec305860510ce 0x11dc45c82eb05e2) (w 0x1bec2ad86ed1466 0x10c436c86f10df2 0x1c0c27d84390d42 0x10cc24b88db13be))) (q (q (w 0xe042438011086a 0x1bdc27387d30dea 0xb8c2718a22802b 0x14544e5857c80df) (w 0x182c43385ed05b6 0x5445c82eb0776 0x1a8421886f10df2 0x277c38184fb0872)) (q (w 0x10d4219849711b6 0x1bd41c084870022 0x5637b84e70fa6 0x12940b385011531) (w 0x26c44928537095a 0x151429f82330a2a 0xeec45f82eb05fa 0x186c30f88670f8e)))) (q (q (q (w 0x1bc437c834f08ee 0x544ef8703092e 0x10d4273843111b6 0x4421c86a10866) (w 0x1bd43e983810dee 0x5637f8383090e 0x14bc25f82610aa9 0x2ae425b88da810b)) (q (w 0x1a144ff852f090e 0x541ec88df07be 0x5637b87d3076e 0xc7c42580290699) (w 0x29f41888a1105d2 0x14d417a84871556 0x156400884310df6 0x29ca055c4e7002a))) (q (q (w 0x228427340d985e2 0x9cc3764261802a 0x142c2be82870c46 0x13bc19582db0a2a) (w 0x176c2f2861b08ee 0x1bc437c85ab0b52 0xdf437f84970dee 0x10ac06680ab0de6)) (q (w 0x1564008843106f6 0x1c0c29b84e7002a 0x1af217ec2610a5e 0x1bac17e89c501ce) (w 0x2ac37982610a6e 0x10c41bd842b019a 0x139c00a85590022 0x24c08986bc85fb)))))) (q (q (q (q (q (w 0x219c53283bf00fe 0x5f40b544bb8b52 0x1044f38a3e8bf7 0x9c236cc6eb0696) (w 0x188c37681ed0636 0x28ba18dc6eb050e 0x15f42dc85150c5a 0xc6c04a82fb05da)) (q (w 0x18dc43083bf0776 0x1b642d585ad0bb6 0x179430d864508ee 0x1bac46d84fb0976) (w 0x98429785370e06 0x4421886f70696 0x125c27380150ab2 0xbf437f80ab0de6))) (q (q (w 0x15f4506831a84c3 0xba41c982db0a2a 0xcac4ef870300de 0x187c23b88db09de) (w 0x219c2f6859b0c6e 0xeec305860510c2 0x1bec13082eb05e2 0x10c437b86f10df2)) (q (w 0x139c00a85590022 0x121c05586f3092e 0x24d2037c2fd0dfe 0x129429b860d0636) (w 0x277c1b087030522 0x1f1c1dd88db05d6 0x17b42cd88670c6a 0x11dc312861b0c3e)))) (q (q (q (w 0x10c437b806f069e 0x139c00a85590022 0x1bfc24380ab0de6 0x14bc450406f85fa) (w 0x1bdc055806f11be 0x564ff801509ce 0x2ae2037c2e309d5 0x160c5568685155e)) (q (w 0x10a2055c4b7090e 0x13342b342618646 0x18dc43e82870a1a 0xeec3778605136e) (w 0xd1c1a482eb1376 0x268c130837b084a 0x1c0c28b8ab70de6 0x1bfc23784310156))) (q (q (w 0x1bd400a8aad0d0a 0x1bdc0088705086e 0x4ac2f140ab91b6 0x2ac1b482618cce) (w 0x1104350801511b6 0x4438284370dea 0x2ae37f83830dee 0xab40ed82b11455)) (q (w 0x18bc35e4291936e 0x236c14886ef025a 0x1a1422086a10862 0x10dc37a8015155a) (w 0x2ac37b80110e0a 0xa461c083be8157 0x2a4a16dc8490b91 0xdc0808063030e))))) (q (q (q (q (w 0xe041dd42ed9346 0xda402582ec85fb 0x1bd421c86a111b6 0x1bdc00884310156) (w 0x5446d89dd0cce 0x1bba176c0ab0dee 0x18bc35e812d05b6 0x1a8455686850ab2)) (q (w 0x2ac17685591496 0x1bdc0088431002a 0x156452586a104c2 0x4421886f705da) (w 0x1052008c0ab002a 0x4342d588a30702 0x5637986bd0106 0x28dc322865509f9))) (q (q (w 0x1bec0088a91109e 0x49437781df0e02 0x13c18c86bd002a 0x1bd41a583470082) (w 0xc2438186850de6 0x26544ad84310892 0x11fc1ec8a0512be 0x2a4442784811126)) (q (w 0x2ae00887050df6 0x1f42130c51710a5 0x11fa16dc0830702 0x4454882ed909e) (w 0x15400a431b8df6 0x265434286f50862 0xd2c020844912b6 0x120418483470632)))) (q (q (q (w 0x213c18d845b140a 0x5637d80111522 0xd2c00a8123147d 0x12044ca83090d0a) (w 0x199c37d8a91109e 0xc6c22d8a050156 0x22941e140158022 0x255c3d940ab882a)) (q (w 0x2a4442783f305ea 0x28fa18dc6fb0022 0xbf430288a31442 0xd2418d86f30702) (w 0x17f4198833d05d6 0x11fc1ec846b05ba 0x44548884f0902 0x1a8438286f50df6))) (q (q (w 0x21043d94015802a 0x213c5318a048637 0x10a21c9c6fb1522 0x111423f4425871a) (w 0x2a4442788db0726 0xe4e00a86fb0022 0x236c37f84b90705 0xe4c23d8445140a)) (q (w 0x44548884f002a 0xc2445c40158df6 0x1bec54888428727 0x213c1c98011002a) (w 0x11be37d80111522 0x1bfc45c82f10705 0x213c237847b108e 0x4400a86fb1522))))))))) (q (q (q (q (q (q (q (q (w 0x5629085528023 0x120423f8403108d 0x11be040898c8707 0x12ee174833d0a11) (w 0x2272273c08711e5 0x12dc25244fd83da 0x17261ac895e8b73 0x14222f1c25d0aa9)) (q (w 0xebc547460d8a92 0x1872311c553059a 0x14b22cac4730b2a 0x1612317c5510756) (w 0x4dc52846678a66 0x2fc08246d98882 0x1bd602781168ddb 0x165e23985970c3d))) (q (q (w 0x155237cc0d3082d 0x45435f46fb8a66 0x10dc54a46ff823e 0xa64220884c8e03) (w 0x1c161c089a48e07 0x1c723e9c2410e39 0x90441248438a2e 0x3542c8484987ce)) (q (w 0xb141008568917f 0x115c1744201852e 0x237e23d829788b6 0xa12479c4391459) (w 0x1c5a492c283040a 0x14d449ac71909ea 0xa0c1c08838936f 0x7a435187070a22)))) (q (q (q (w 0x85414c8a830a2e 0x31c4be83ab0e3e 0x20e6143858300ee 0x1c3a4ddc71502b5) (w 0x1fc1df83810646 0x1a1c174801d1072 0x9041a6835b06c2 0x18d416482c70466)) (q (w 0x189430d85ed10ce 0x1c541a7850508ee 0x19a40a089b70e1a 0x1c440e7870903a2) (w 0x6fc0be81c51376 0x26de28b850c9073 0x1f8c24381bb0951 0x13dc27a86eb0e2e))) (q (q (w 0xc4c16f87150e32 0x13bc38c49cb8612 0x6ec2fd49dd8e36 0x277e14a86d88bf7) (w 0x19524ffc4391349 0x1041a54a05946e 0x28be2fd834a9423 0x106a519c28f11d5)) (q (w 0x1baa51fc3811352 0x82c0604a4989e6 0x59403f801d1376 0x121c1c084a9077e) (w 0x14bc29a84110e1a 0x15f428084e51486 0x13dc37587af12fa 0xeac1d684f50e2e))))) (q (q (q (q (w 0x1c544e5835b05d2 0x4ac23b861b10ce 0x1c441ec83690cd2 0x1c6c45c834f06ca) (w 0x1292208c71909de 0x10442c184870a0e 0x13bc38d84f50e2e 0x14fa208c8b90e32)) (q (w 0x12bc25b871d0a2e 0x13bc38d8487094a 0x25f638c84f50e2e 0x1c7a525c4d904ed) (w 0x187c3e3841112fa 0x19a4095834f08ee 0x1c6c1b2871106d2 0xf6438c88b909de))) (q (q (w 0x1594266850c949b 0x1c7438685170702 0x10dc526852f0a6a 0x18d443e84110e3e) (w 0x4ac23b861b0c3a 0x13d438b834f07b2 0xda433483650e22 0x1c6445c84ef0e36)) (q (w 0x208c04689728823 0x13dc37584110d7e 0x14bc52144118e32 0xc8c4b944cd896e) (w 0x104438784f70dd6 0x140455e45658e32 0x121c4be84a50e3e 0x4ac23b861f0f8e)))) (q (q (q (w 0xda433485650d7e 0xd3c1b2871107b2 0xd6c17484110e1e 0x1c6c27a87171396) (w 0x1c5445c871909de 0x12a40db88388acb 0x109c24383430a0e 0x1bac1ec85650b06)) (q (w 0x133438e836509ee 0xba41d084110e1e 0x13d438b89cb06b6 0x1ebc38c84ef0e36) (w 0xd321a1c7151172 0x28b4384441180ae 0x1c1c38f81cf0882 0x38c07485590d46))) (q (q (w 0xba41d0842910de 0xf641b2835b0e22 0x15c1a487af1396 0xe2a254c9dd0e2a) (w 0x219c17e44cd8742 0x50423b85658c36 0xd3c17581cf0e12 0xd0c1ec82f50e1a)) (q (w 0x19a41b287110e1e 0x5bc0df482386d2 0x208c49a48399342 0x12a402b834913ba) (w 0x208e30482fc8953 0xd0c0df84a30b09 0x1c6427a87170066 0x1bfc14687ba90df)))))) (q (q (q (q (q (w 0x40c38386a305fa 0x142440085730ab6 0x6fc0e784a10e12 0x1c5c17a870d10de) (w 0xeb427784f50e36 0x1c3c17487190752 0xc840188033004e 0x15c25483410646)) (q (w 0xbac4e583d90e2a 0x13dc38c43438686 0xd0c2b9c6eb0953 0xbf41c088a68687) (w 0x1bfe12085428dd7 0x1c6a268c4d10acd 0x1eee38c84ef1432 0x22f2437c3a91295))) (q (q (w 0x59425348a78106 0x9861478260917b 0xd2a4a5c0dd0229 0x20cc20a497d80b2) (w 0x22941dd483388e6 0xc408c49cb8836 0xd9c23f4a4380a6 0x294612a82cc949b)) (q (w 0x292438d4a65855a 0xd0c2404a49839a 0xd2c198896094e7 0x224c4ca43318692) (w 0x29de15682cc92c3 0x29f615882ad1375 0x5ba547c4a302dd 0x219c148416f8306)))) (q (q (q (w 0x96c4dd4a918c36 0x3440854a9384aa 0x2a6609b869e952b 0x10aa43ac55910e9) (w 0x10a2553c5590896 0xd1c1a687af0052 0x8240fa4aad8646 0x27862ae89e0955f)) (q (w 0xafe0d48205057d 0x2a8242cc8590591 0x2a86217842d0746 0xd2a55cc02f1071) (w 0x66c52d47e18fc2 0x2afe0b4822e957b 0xd2417a80331071 0x8dc42c4ac18696))) (q (q (w 0x272602a89c890b3 0x1294256818302d5 0x12c625889049587 0x1a4210dc1ed0435) (w 0x4d41634ac5827e 0xbd42564ac7851a 0xd241838aa09593 0x39c08a4307869a)) (q (w 0xbce17982e89543 0x8b2565c2f51585 0x5b40a8817f03ee 0x7b42884acd94de) (w 0x2b4646c8796959f 0x1e32569c33706f1 0x2b5624784911556 0xbd44a487e1133d))))) (q (q (q (q (w 0xe841e287e28fc3 0xb542448904878b 0x7861b481e0920b 0xe324f5c80513d5) (w 0x2b662168ad78746 0xf8c37f4adb93c2 0x2b6656c842e8dff 0xd84400830b0695)) (q (w 0x2b7e25b84a695bb 0x1204570c457109d 0x2b9626f847e95c7 0xbda573c2f1108d) (w 0x8140fb4ae98616 0x2bb618482f695d7 0x1422577c0db0229 0x24c1df4af18982))) (q (q (w 0x1b0c095866c95e7 0x26ac5054af58e7a 0x2bde395815a9417 0x9f257cc3dd1349) (w 0x107c4b64afb83ea 0x25b6366815a883f 0x15fc2bd83af0a55 0x2bfe3a0815a95fb)) (q (w 0x150a4fbc51713ed 0x82c13f4325864a 0x2be61c08af89603 0x14aa545c2a91515) (w 0x6a414149419282 0x80c5804b03832a 0x14a64a085289603 0x250621b84390d75)))) (q (q (q (w 0x1a8635081330d09 0x129a209c3a10825 0x10e43524b05890e 0xcec0824b078e52) (w 0x153a584c45b08fe 0x11043be4b0b8942 0xa0a4a0c9410d5a 0x2c3607281150056)) (q (w 0x2c3e23e897708d5 0x18b2303c6070521 0xa6c166462d8b7a 0x2c4e19e84ea9623) (w 0x30258ac57d0af6 0xb7c2354b17830e 0x2504472446b85ba 0x2506235897a91cb))) (q (q (w 0x15f2474c86711d1 0x160c5824b139626 0xdb41b982e8960b 0x72c0e2896c86db) (w 0x211c22584649633 0x2c6e1d78a31066e 0x13d400881690d9d 0xc4c4eb4b1d89ee)) (q (w 0x155258fc5510aa6 0x14b41d582df13ae 0xdc425c49d7963e 0x2c6c2bf44b985be) (w 0xa942bd4b1b8af6 0x1b3a590c55b0a42 0x2c962978b2389ea 0x1b0c09f89b508e5))))))) (q (q (q (q (q (q (w 0x29d411982570d06 0x2c942a7855107b2 0x2c9621885210d9a 0x2c9e42384031055) (w 0x1b442818b250d96 0x1b345448b21067a 0x6142aa4b298ab6 0x15d42844b2b8986)) (q (w 0x2cac3d781850aa2 0x1b422bac4c30d9a 0x14bc595c6cf09ea 0x1af22bac575165b) (w 0x2cbe3688b1909ee 0x129c5914b299652 0x1554368848702fe 0x24020bfcb2d0986))) (q (q (w 0x2caa480c28d01a6 0x15e2596c52113aa 0x2cb44b645018a02 0x12dc595417f82fe) (w 0x257c59286ca965b 0x142436686d109c6 0x25b2592c6cd0f5e 0x2cb40bf8b250aea)) (q (w 0x2c9627b86d08aeb 0x19645914b318d7a 0x160c10585509647 0x2cce29085790b02) (w 0xe0404381ed1415 0x154436486bf0466 0x1b042c18559150a 0x82c5914a0b8a42)))) (q (q (q (w 0x1a0c3658a0b0afa 0x29c453a895f0d8e 0x14843688b3309c6 0x5fc5968575165e) (w 0xba20bfc6cd1652 0xebc587437586ea 0xc4c26543af88fa 0x129a2a6c54d0316)) (q (w 0xf8c3194575897e 0x282e02883488c67 0xbdc45c4b0f86ce 0x28c415c85809647) (w 0x2cb618884ca9653 0x1a4a597c24f0df5 0x1e1a59ac3dd07c6 0x2cd659a869d07be))) (q (q (w 0x2cde3b083e70d1d 0x2ce61888507098d 0x1db259dc3810835 0x8aa59bcb35166e) (w 0xf7c34c4b3d8412 0xe941c74b3f8f06 0x2d0e0fb822a9683 0x2d1615882ad12d9)) (q (w 0x20aa560c0571581 0x25b25a3c2dd132a 0x16025a4c1db03aa 0x274c2894b4b8352) (w 0xd2a4e9c3810522 0x2b72574cae91672 0x46c54f4add85ba 0x17162e285fe969b))))) (q (q (q (q (w 0x1b2a2ffc25f1365 0x1fde3fb86650282 0x2d3e0ed81d51375 0x2d460e981d91375) (w 0x2d4e23f83eb109d 0x209a5aac95b0901 0xce25abc28d0272 0x14d45554339835a)) (q (w 0x2a162998a849557 0x362544c55b1511 0x93454940d98a5e 0x1fde3fb8af49527) (w 0x2bc255ac52f1569 0x14cc4f94af186c2 0x258e170896293e7 0x241257ac30f0725))) (q (q (w 0xb8c2fe41498292 0x24161ef8a8c8bfb 0x2c7a198c3a90661 0x4e43814a8d91b2) (w 0x2c7e0ab8b288e07 0x27ba321c2dd0c85 0x14d456449ef8a6a 0x2b2e29a8aca9593)) (q (w 0x2ba2424c13f1091 0x167c0234ae99342 0xa6447740478b16 0x167e47482fc8b17) (w 0x1c1621c80d30e09 0x27ca0b7c4a102dd 0x91451548e992be 0x145c36c49f38496)))) (q (q (q (w 0x14cc0b48a8c8db3 0x2ca60198588951b 0x272a575caeb0455 0x2d661a482eb0632) (w 0x132a5adc1330d4d 0x90a265c4a714ae 0x2bba121c5b30bae 0xa5436c45b380a6)) (q (w 0x1b6604b81128baf 0x15ea5aec1671685 0x239437542cb8596 0x2d86109855096bf) (w 0x8b25b1c04d022d 0x2d9629985510412 0x23aa55fc537157d 0x1e5c0ad4b67852a))) (q (q (w 0x1dc4148876096d3 0x2db628b876e96d7 0x20ee510883b0ad1 0x216a5b7c62f165d) (w 0x156c57e485b8136 0x13942948aa495fb 0x1e5c28b8798954b 0x123c0ad479982b6)) (q (w 0x2dce0b484ca96e3 0x14b25bac1f302b5 0x145c3d54b77874a 0x1ae421d877a96f3) (w 0x149e1d5852696f7 0x2df615181f304f9 0x14a45bfc55b0af5 0xf5c184894e8a53)))))) (q (q (q (q (q (w 0xf8c14843d787a6 0x156c5898b7e9703 0x14a4037852a9627 0x14b2037cb130ab6) (w 0x3845be452983e6 0x2df60c484ca8a5b 0x2e0e29b81690455 0x3e25c2c4c316dd)) (q (w 0x16e25c3c47d030e 0xa9414045b98b06 0x15642be4b898ab6 0x2e363c8815a9717) (w 0x2e3e27c84f70f35 0x33c3564b918022 0x1cbc27a872c9727 0x2e5e27b8b8c972b))) (q (q (w 0x28aa5ccc4b7105d 0x2e3427b8a2b839e 0x2e6e16682af0566 0x16b25cec4f51719) (w 0x29d42ab4b9f8c72 0x2e4e06b8b929743 0x28025cdc1db1735 0x13945c681cf09ee)) (q (w 0xb2c5cd825d04ae 0xb2e5cd85830a8e 0x28060ad84f90f19 0x2e645cd825704ba) (w 0x2dc4165824f0362 0x28ac5cd825704ba 0xb2e5cd825d04ae 0xb2a515c4f50ed1)))) (q (q (q (w 0x20434742cb83aa 0x13e434b4ba38126 0x2e9e27c879e974b 0x1dda5d4c245172d) (w 0x4cc3304bab89ee 0x35c54f4bad826e 0x34c06b869e953f 0x2ec606886a4975f)) (q (w 0x2e8c34380830e19 0x9145cb89f29767 0x48c093867293e7 0x2ede3bf815a976b) (w 0x7540e781db13e5 0x2ee63c6815a93e7 0x73c4f9882f1721 0x27ce243858303b6))) (q (q (w 0x13dc5c682af0599 0x2e6a5ddc1d503b6 0x13dc3d249f393e6 0x2ef6049821e9737) (w 0xb125dfc0cf1699 0x9c25e0c237024a 0x92404f4bc38326 0x13bc3c24bc584b2)) (q (w 0x2b3a5e4c783178f 0x12442a74acf8702 0x15bc1d74bcb892a 0x6140f143af88fa) (w 0x1aac22d899483c7 0x1b3a5e6c3f50eca 0x20ea5e7c697024a 0x281a41dc2990876))))) (q (q (q (q (w 0x1daa5e8c70d1766 0x2f563b48bd389de 0x42a5ebc4310201 0x10f42fb4bd9808a) (w 0x52c0b0443f887e 0x7b410d800f1786 0x52e2ec8851123e 0x3ea2fbcb7d094d)) (q (w 0x13408a4b7d806e 0x16f62de81609787 0x240a5edc00f0b1a 0xc8c1a44bdd81b6) (w 0x19625f0c04b17bf 0x101c2a94be3896e 0x15d60b2857497cb 0x22225f3c0cf0d55))) (q (q (w 0x129a5f4c1cb038a 0x170c0a54beb836e 0x12020a5c58f0b7e 0x2b9458745c386ce) (w 0x19bc25c83650b86 0x1d9409681290ec2 0x25864b085c297db 0x120423e845706d9)) (q (w 0x19bc4b086aa97df 0x2fce27a876697e3 0x144c300851b03e1 0x135c06b88bf0a1e) (w 0x9c41398089011e 0x21442ec8635123e 0x7b414782c50bca 0x146e4fe887083e3)))) (q (q (q (w 0x13bc3b58bed03e2 0x1ce42b086df0e9a 0x1c943b48bf30e1a 0x2fc43b046018d8e) (w 0x1d940968129023e 0x1da245fc1250d1e 0x1c3436f874d03e2 0x7c639c86c7117e)) (q (w 0xd6c18f81bb0691 0x22bc2aa84a714ea 0x2fcc27784f50ed6 0x1d943b4855f090e) (w 0x21c411985830ac2 0x1c940f882370d1e 0x7c6300870d0e72 0x2262300c0cd0229))) (q (q (w 0x247c139807f019a 0x2fb60f688510bb2 0x52a5f8c0cd1041 0x86c1398069001e) (w 0x179442885d9123e 0x12d2007c1ed058a 0x1aaa034c1610c5a 0x14c08a813501b6)) (q (w 0xb145f685e48297 0x2fb602c8aa08c5b 0x33444e815d126d 0x14c08b811500fe) (w 0x1ce414781f103da 0x22220f8c7250e1a 0x13bc3b44bf38562 0x2fde0e78bd497eb)))))))) (q (q (q (q (q (q (q (w 0x2ac617184451561 0x7c25f9c2ad17e5 0x20dc08741f197ee 0x57403f889c97f3) (w 0x8dc4998bc0913b 0x24ce386868f1766 0x161a5fdc15d0ffd 0xd644ca4bfd811e)) (q (w 0xadc15c888886b3 0x30060d580fa97ff 0x243e062890f0181 0x1d9a601c20b0422) (w 0x10e437c4a2b9456 0x3c28d8766980b 0x1b7c3a684ef09e2 0x143a007c70d0e72))) (q (q (w 0x15f428a876909ae 0x3c3b581cb17fe 0x9c406b875f0ab2 0x17942ec863504e6) (w 0x7b439c81b1058e 0x1472007c6c70e1a 0x18fc3ff83998732 0x161c0ae850f0a26)) (q (w 0x23c28184a709ae 0x1dac3b382770112 0x13bc27a80d70f7e 0x15643b484870ebe) (w 0x1d342be85810b06 0xa1c0f6876f0dbe 0x176442885a90512 0x5dc5ed451b8c6a)))) (q (q (q (w 0x15043ff891f0932 0x1b7c3b1876d10e2 0xa24145870d03da 0x2fd4457451d8e72) (w 0x12743b38911094e 0x18fe29d848302ba 0x526044808f0291 0x18fc10d8221046a)) (q (w 0x146c28a850f0a3a 0x17a442886350f8e 0xa2c38681ed0bca 0x2f4a28dc7390512) (w 0x160c2a887690a06 0x88228ec57d0b02 0x18d4287863f0292 0x11a20a4c1ed10a2))) (q (q (w 0x1dac2aa866f07b2 0x1d840e581890392 0x22be0e28bd48c7f 0x18fc3b584f11221) (w 0x186c45788890396 0x147428a85210292 0x8cc4388239046a 0x6c4386851b0592)) (q (w 0xa2414582870ede 0x1d9442281498e72 0x1dbc00786c70ede 0x1ce2007c1f10e4a) (w 0x17642f2851b858e 0x33c38681ed04e6 0x1c9439c86ab051a 0x1c92007c6c7001e))))) (q (q (q (q (w 0x1b1a28ec70d03da 0x1454535463f9266 0x1d7c2ac893b0856 0x173c06680d70c6e) (w 0x1dbc0a4891f17a2 0x1a3c11b86c71766 0x1ce431f82870e1a 0x14740f88725001e)) (q (w 0xe5419385f0801f 0x11cc23a8089011e 0x18843df89d9082e 0x177c2cc86150293) (w 0xbe43b080d704e6 0x114c518845d0ebe 0x1b7c3b287630e9a 0x23fa193c4310d8e))) (q (q (w 0xc9c355851b019e 0x522193c6c70e1a 0x17942f585a90c1e 0x2245fe414981ae) (w 0xe5606b81090113 0x105c239837f07d1 0x16ac2d488a30c36 0x16340a685f3072a)) (q (w 0x1d8c3a68239046a 0xbe4053870d0dbe 0x524164873901ae 0x11743af82f90ec2) (w 0xa2435584531462 0x1d34193828b051a 0x1c3436f87650ec6 0xc9e21886c70e72)))) (q (q (q (w 0xbe43b081490591 0x114c518845d0ebe 0x1b7c3b287630e9a 0x2efa0a4c2370862) (w 0x1aac14680cf0c32 0x3c193868f0292 0x1dbc38687250a3a 0x22fc363873903e2)) (q (w 0x9ca007c7390d8e 0xb1c2f285d917e2 0x3a0a4c00f0a3a 0xff423e42f98c5a) (w 0x16cc007432794c2 0x17c1d6810486ff 0xe5623e847f06da 0x5221f4c0cd113d))) (q (q (w 0x1c941bf86ab051a 0xffc1b641498e72 0x1d841fec47d08fe 0x5240a581390cde) (w 0x1aac00787390eca 0xa3417c414986fe 0x4c438682370e4a 0x1aac39c81490d1e)) (q (w 0x2054051414986fe 0x1d944238b6306e6 0x3c0a481f10ede 0x1d7c4c084188297) (w 0x247217cc7251142 0xbe454781bf031e 0x1644be83490632 0x7c43b7870d0396)))))) (q (q (q (q (q (w 0x10c45ab834f001e 0x179430785d90292 0xa343b08139058e 0x1ce4392837f0d56) (w 0x19bc026851885f3 0xd3c17c876b06ae 0x10c4007876116ae 0x1c941bf86ab0292)) (q (w 0x176444f400f8e72 0x19bc563804d8bca 0x3c223814b1302 0x5240f8876f0e1a) (w 0x1c941bf86ab051a 0x134163400f8e72 0x1ec45698348809b 0x52e19c85808293))) (q (q (w 0x2fdc00741f188fe 0x12bc3ed821a801f 0x176c44f42f982ba 0x146e27b876886ff) (w 0x3e007851d8de6 0x161a2f9c5b10fe5 0x257c240461981aa 0x18b622b845b109e)) (q (w 0x11fc240845b12bd 0x1b7e2db83868c7f 0x144a3b1c51f124d 0x19041c3850f0732) (w 0xe662c685930b6e 0x1bca2c9c98b1279 0xddc23f45b789e6 0x1f6e5d986c68c83)))) (q (q (q (w 0x11f2457c3d908f5 0x156453d48ff908e 0x24ce28388c6923b 0x22221b7c36f06e9) (w 0x9ca0eec1dd03ae 0x16a42ec87bf0fde 0xdd606b82c70bca 0x121c52b89331015)) (q (w 0x1da427a876702d2 0x14dc5154767801e 0x2fd43b5800f0ece 0x62c4e846f38de6) (w 0xecc29547678a6e 0x146c37947ef820a 0x24ce0b18b428de7 0x24ee102820b0455))) (q (q (w 0x161249ec99508f5 0x257c23e49818abe 0x115c1b8863e93a3 0x29ae04b86f486e3) (w 0x300a53dc3731029 0x73c4e04a8f82a2 0x2b4e299824f096e 0x1e763ce88d70f35)) (q (w 0x24625b1c2390589 0x10dc3bd4bbf8702 0x158c2a14bd18f5a 0x1e7a5e9c645058a) (w 0xe042884bd589ea 0x297e0cd8a5e8a23 0x2f6e35a84ef0d6d 0x1e9a5f8c5e50591))))) (q (q (q (q (w 0x13d43d24bf789ee 0x21445f8479f8f3e 0x2ffe049821d17fb 0xb24601c7b50215) (w 0x30261ec884c980f 0x302e16782d30785 0x42606c2350591 0x21ac4e24c0f89ee)) (q (w 0x24c48b486b8126 0x15c4d049178bca 0x304e02288109823 0x230a60acb030021) (w 0xe045104c1783a2 0x306627787789443 0x11ca60dc1cf0021 0xc5c00e4c1d87ba))) (q (q (w 0x307e27986d2862f 0x1d12610c18504c9 0x30960088c2389ee 0x1a6a613c4370c0d) (w 0x1f4c3434c2989e6 0x251c34547d39246 0x21c34149239246 0x424a3c3b71766)) (q (w 0xe043bd4c2b918a 0x124c5bf4c2d877e 0x9642a94c2f892a 0x192c21c89869863) (w 0x2eae5d58010930f 0x1d5c373843905b1 0x19a2619c3dd0d6a 0x19c261ac67d0472)))) (q (q (q (w 0x1de261bc67f086e 0x2b3a61cc6b701a2 0x20922eec89f0bba 0x42a412c3dd0472) (w 0x122c29f47bd8f7a 0x11433c448b891a 0x30f60088c3b89ee 0x1c3a61fc4b70aa9)) (q (w 0x2ef2620c75f0126 0x26e4305485790ae 0x310e42b82c89373 0x2dd44e04c45825a) (w 0x1e946198776988f 0x56c5ba8b889867 0x113403a80fc9713 0x6460c887a4889b))) (q (q (w 0x154a52cc4af14b1 0x50433145298a52 0xf742a24c498272 0xa8c4444c4b8472) (w 0x26ec11c8b68989b 0x7b41c08512989f 0x1e9c21b877698a3 0x315627c874298a7)) (q (w 0x27c262bc1210d4d 0x6940ad4c5989c6 0x316e1598aa4834b 0x2a52085c0cf0215) (w 0x198a416c439105a 0x294262ec1210256 0x294c42d4c5f855e 0x2a643324a538136))))))) (q (q (q (q (q (q (w 0x4844cd4a9998ba 0x318608e86ae9337 0x2e5a5f3cbe70e49 0x4844c34b978562) (w 0x318e2798784930f 0xb32632c1db11b5 0x319e5328b97972e 0x1a2a634c18916dd)) (q (w 0x1a0a635c12d024e 0x1a02636c12d027e 0x1a7a637c1270242 0x31be63786830266) (w 0x56a638c1b111b5 0x1dcc0ad4c738f26 0x1a3c09e866e98eb 0x31e633a815a98ef))) (q (q (w 0x2eb4340813d0cc5 0x31ee022810c975b 0x31f60e981df18e5 0x2f663378bd90d8d) (w 0x31a6125815118d1 0x31fe095813d0d05 0x31fc33281270cc1 0x32062778b8c98ff)) (q (w 0x320e34d81330d6d 0x3ec08083b100f5 0x1144fa88a680f7 0x2c940ef84f70cf2) (w 0x229e0d888db069e 0x13dc46d83690cf1 0xbac02080450696 0x6c40418905021a)))) (q (q (q (w 0x2c9423b86250b62 0x49c59248a7914e 0x316a453c3df114e 0x218c3df490582aa) (w 0x314c30349f58522 0x32160ea888898b7 0xb32600c2b11801 0x293a643c1d3149e)) (q (w 0x141c45c4a4f8562 0x229c28d82f51556 0x13bc3d248a7890e 0x322e07184289913) (w 0x32361278b6516dd 0xc8c42085071555 0x121c0d8851b02da 0xf541d0892682db))) (q (q (w 0x267c17a8ad51172 0x121c5644c8f892e 0x2cb455b8a689923 0x2b5455587d50fbe) (w 0x2d7255bc49705ea 0x32125aec1510a6e 0x321611681f3191e 0x93c46c81d5188d)) (q (w 0x229e4538b8e988f 0x31c2649c4910949 0x5445c248a7914e 0xbd41ea4b858496) (w 0x325e27987a8992b 0x2e6a64cca310b01 0x2c1c3934c9b8596 0x327629b8894960f))))) (q (q (q (q (w 0x56a5c2cb85188d 0x4ac62e867514ca 0x2f665f38bd8988f 0x7ea64fc4f70d31) (w 0x2f8c5b78ca18426 0x1ad2651c537096e 0x1cbc3d286790bae 0x319c2ebc4f717ee)) (q (w 0x229c64f81df1946 0x32960d888db16ba 0x2cba0bcc1790485 0x229c64f4243896e) (w 0x741c48a52965f 0x14dc04d8a3b07a6 0x16ac2ed86489477 0x1aac3b78be70e4a))) (q (q (w 0x2e6c1ee8bd90ed2 0x77c6338a991476 0x2d74243855f165e 0x32941ec8a0d0486) (w 0x3141d388d28c93 0x216e04d885b07a6 0x2d0a324c64918e1 0x234e29988d913ae)) (q (w 0x2e3a4ebc1f71381 0x2cba324cb250c92 0x327a324c649049a 0x289c5974a3b849a) (w 0x56a513c649056a 0x2f661578a5383b2 0x2f9e3248c9b18e1 0x30cc3b4809b191d)))) (q (q (q (w 0x289c506855909ee 0x125c5f3853b165e 0x6c446d86490a6e 0xacc5ec4be7971e) (w 0x48462e82cd0d62 0x934513864917ce 0x2e6a324cb25165e 0x2cbc46d824d1946)) (q (w 0x2e143d94a278362 0x2e9c32481b10a66 0x26c6424a27944e 0x236c619876903b6) (w 0x26cc506855d09ee 0x289c29d86490362 0x14dc24b8b2f049a 0x59c0c484a6944f))) (q (q (w 0x1ac40ad4ba78a6e 0x289e5138b8e97b3 0x289c12689b31531 0x294a5f3c649165e) (w 0x1ac4166829b053a 0x289c5f381211452 0x289e3248b2f049a 0x289c32482a10599)) (q (w 0x192659288a71476 0x1032453ca77172d 0x2a7464683ab0792 0x90c25b8be30b72) (w 0x175a121c4870a6e 0x76c453840d966e 0x90e2368a0d0486 0x8bc1db81db02d9)))))) (q (q (q (q (q (w 0x14dc2af8243013a 0x5b65c78a0d0c92 0x90e34d83df0ed5 0x22022ebcb3f0ed1) (w 0x5b446d48a781b6 0x277c33d416d8362 0x1eac39886b716f2 0x2a824efcc9709e6)) (q (w 0x1240464a278092 0x1614513855e811b 0x1eca514c64902da 0x5b4514853703be) (w 0xa408b416d8362 0x5b404b89449453 0x11b4206416d8c92 0x12b41128944881b))) (q (q (w 0x222463a859f05d6 0x14dc1198b370432 0x167e5b8889116d2 0x27451dc0db0225) (w 0x93412281d50b3e 0x10322cfc24b049e 0x10360b6824d049e 0x10324a2c09d1289)) (q (w 0x25140b6846d0b3e 0x229c4ef440d8c92 0x11b44a28b37081a 0x5b4127824d0c92) (w 0x9140ea8a00881b 0x1ecc0b6840d0496 0x31f2206c1b1081a 0x914125840d09e6)))) (q (q (q (w 0x15408c416d82da 0x92e10b8946848b 0x1f820ecc1d918f9 0xb8425c440d8a6a) (w 0x167e16589048973 0x2e1a3f0c24916c9 0x130c569490584b6 0x251e0aa8aa4928b)) (q (w 0x304a4efc52f1731 0x93c5b74a018252 0x216e29c885a94a7 0x2d1a405c5371015) (w 0x4844164a7785c2 0x2a762998c68905b 0x2e12552c535156d 0x2ade299824f1946))) (q (q (w 0x31d4444807f0c0d 0xa6c0898bad11ca 0x1574236827b053e 0x7540ed8ba895a7) (w 0xb340ef8ad2965f 0x283455b8b37165e 0x6c4236864903b6 0x44a55bc16d03aa)) (q (w 0xb32569c09d01ca 0x25c126811304f6 0x5b45068ad3156e 0x6c446d8b8f0c92) (w 0xb3c17e874c82db 0x192606989fe84f7 0x1a223f7c7ef0b01 0x2eea4ffc66b027a))))) (q (q (q (q (w 0x5b455bcc71165e 0x2b4e20f83d682db 0x2cbe30b859b04e5 0x318a59fc4f10f01) (w 0x5b44704b4782da 0x2dbe278878496cb 0x103e24089e9081d 0x10a20ecc4f303b1)) (q (w 0x2dc623e89e98742 0x1b2433881230d21 0x2e16091866296f3 0x1ada4cec99d0d05) (w 0x2da25c3c6d30236 0x12025cbc29d0536 0x46c5c24b99932a 0xffc5304b85933a))) (q (q (w 0x103a5d4c47d14c3 0x20641b283938726 0x2eee638816d11c2 0x6a40ed829b1719) (w 0x15a25f3c24d059a 0x22ec21882eb0cae 0x2fdc28b836508fe 0xf6403f8159050e)) (q (w 0x2a3c00e80cb07fe 0x2f9c15e821114ee 0x6c40b681a911c6 0x76c27b82cd0a36) (w 0x31c45dd824d03be 0x15a45028c7487ff 0xf6423f84310892 0x22443cc881906ca)))) (q (q (q (w 0x146e1438a6517e6 0x238c28d83ff0f49 0x2eec12682cd0352 0x6c463881db09ee) (w 0x2a740ad416d82da 0x93c29988d90536 0x321c15e424d8352 0x23642fe88e8857b)) (q (w 0x1544250824f0a66 0x814109893b1382 0x6c45a38a1b057a 0x9340d4853311b2) (w 0x5b41278a9d03f6 0x84c4a28550857b 0xffe1278533040a 0xffc52984b713ad))) (q (q (w 0x7ec1268a9d057a 0x6c40b68533049e 0xe4c240416d956e 0xe4e605874c857b) (w 0x146e3b483e30d31 0x15460b681c70021 0x1ea232bc5370f39 0x2cfc3c248bb9912)) (q (w 0x251629b8b7291d3 0x442a884870f3a 0xf74394455182da 0xc52047258e4a) (w 0x27064a280108007 0x5b60b68c1b0aa1 0x15463d384f50f41 0x1b2a3d0cb1d0da1)))))))))) (q (q (q (w 0x275e54c867318c2 0x28163c483dd0edd 0x286e35984f50d69 0x29063ba84f50eed) (w 0x1aba529cb870d35 0x5444994a8f8236 0x2b240c18aa49267 0x2e9c4a241839556)) (q (w 0x2a763ce848711b6 0xa54552c0cf04e5 0x2c7615681d8956f 0xbce1ea897705e5) (w 0x22e21eacb650021 0x2d1e17a8b3f86ca 0xf525b2c43b16cd 0x2a740b68b91168e))) (q (q (w 0x111425c82e882db 0x73c0b643d58886 0x73c3ce416d953a 0x1a7c0978664953b) (w 0x2eda4cecb85133a 0x2d9e4448b6907ba 0x1ea43b583dd0f09 0x1c963928732970b)) (q (w 0x1b225c3c4390ef5 0x2e425ddcbaf1726 0x304e3ce8be7839e 0x1b0a234c12b08d1) (w 0x19b2619cc6b18da 0x13c43a34c5d827a 0x4fc3444c618e86 0xc678e42)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425616602537183590800834566),(7,117660227911766),(8,1425454),(10,9335174032858675609781),(35,19948973277228446670512134),(38,2398346977999168208922),(52,277330306866150141094611181574),(55,76473708756653132450529452),(61,6936786505969716887692),(62,65289816507438526236926088),(66,1121523315305160857),(68,14351864157160289329175),(70,13624402065),(85,27808651550416138681237526),(108,136904701657289),(121,8301904128513366237320),(122,121508115734677),(124,8154433764214355206280),(133,10551803340134145040398),(163,11289668611578937106450),(164,8855446083206707806350),(165,1139544860908986556),(166,14905419600110310195234),(176,10847144907794660253702),(182,16644579511),(183,128106460790951),(188,2129900615736198756450881027457048),(191,9335174030106943537182),(193,1117024664487215319),(200,1116994973847191595),(201,1342130966160048171),(210,125356406562984),(215,9335178535360402260172),(236,106114952863791),(238,1085485170021245014),(240,8892272001414918930600),(241,1080969476101750956),(248,1139544861244620988),(253,136902151209143),(256,114859759342597481028821024),(268,14698143901),(269,1396148323836420134),(289,8855401009271242760281),(290,10671571094),(293,711652309847171095),(294,9298280515572386455735),(304,37783396371375504717447200),(307,9150454358654328406168),(317,1540348726412509251),(328,1540281106246066198),(331,1026944424931295389),(350,1117016417009008792),(351,1135012671898673308),(357,139104932995265),(364,17614339990117884059277381985326350368),(365,27506309415020548453507086),(374,125359426863316),(377,609136323207218566374608240790),(380,70426090750056705800208439),(382,1540281106246066246),(386,127243279833567804797796360),(387,9224398977979896774798),(395,128104380104841),(397,1080982122029203630),(398,181426532745291),(402,36574286124867380446691360),(403,1121528813669064924),(408,1026942225639669902),(409,623996742093014362358575358152),(412,1941713),(417,14564114486),(428,1026944424662933657),(438,1026944424327389329),(439,1085492868750647441),(440,9187564041576979865757),(442,4989928379744481791789851662876703),(447,1878034033922203674),(449,1139547610225058000),(451,194620672491619),(457,188030850195478),(458,8412728728486610706577),(460,503638508511075218679651362702857299361826),(471,9261369030620590309532),(482,1026940026482221198),(490,76171219006822039359824091),(491,74357350617011035043365014),(500,1414215499172503607),(510,1026944424863801489),(511,9187564022333110149301),(517,1117015867454570701),(518,1040456872677785742),(519,9150598488137800417432),(520,13557612719),(521,9150593986187641815192),(527,14832787611),(530,8117553798412569755802),(543,123315045737123898500644930),(549,1139536064883155144),(550,8080633257327412322444),(563,1135030266232520860),(564,12987016787981636984849),(565,1135028616763613340),(567,16926990841650492131713038),(568,136902151209113),(578,1621353595046060072),(579,227),(581,206716307021912),(596,12214255663),(600,20106703344301109676547727708534226950),(602,13282160193960348811304),(604,1135039612752502985),(605,72846340947973834312122568),(610,1117024664621465768),(611,1080992019110232232),(612,1117020816129196200),(613,74962477695182193261084838),(614,119861331804371),(616,14020088509751536091179),(617,8458074324795364698291946002014234),(623,1026942225639629000),(624,1135039612819472587),(627,227808473500905415388657041433),(629,131957301805228),(630,9298244508218461757648),(638,2213875031462281166870),(640,76473782561672965943689425),(648,1666395639909113906),(652,13959946382),(653,963853891262038105),(654,14362722390),(659,138555110105305),(660,5111783788616692920817081547940019),(661,136355885252788),(662,842273747780321437),(678,131957033476281),(680,16913318012),(690,1589820702147141702),(694,27808651491841852848709646),(697,12215238710),(698,9187586561224450891945),(707,1751936541212688390),(708,126458200146062),(709,37783211921949165929889821),(710,14315123789751604543522),(711,1823994135250616326),(712,1842008533760098310),(713,9076883581533171556518),(714,37783396411922746716946464),(715,37783396411922746716913696),(716,3514655),(717,3547451),(718,1860019085455581206),(719,1139548160853024941),(722,3514649),(723,3547417),(724,3383583),(727,9187586568370538348697),(728,3547423),(729,11745353885),(730,262473513392659557448776220706),(731,117659422040150),(732,9261387053816065310918),(733,11745444006),(734,14352026281799475060742),(736,1121528813870309581),(737,15101264017),(738,2711851),(739,3383599),(740,1121521666642092241),(742,1445687919737495574),(744,3449143),(746,3547447),(747,1008923974476578905),(748,3383611),(749,3416379),(750,35062206468091818094813210),(752,13872496542762679066649),(753,9187586561773535764649),(758,3547457),(759,3285347),(760,247613398103517356855681761286),(761,15975290227836303171598),(762,14942313105852063088706),(763,9150693078025170075814),(764,9334921798841869369497),(765,12215181455),(766,15101173958),(767,1121502422637977753),(768,10671472667),(769,188570606698528),(771,29319845736440270485192726),(772,3514711),(774,9187582063123053093072),(775,3383643),(776,2842911),(778,3514715),(780,117570471193471488694116358),(784,3514721),(785,76171514222277364228300984),(787,11585118278274758623261),(788,11806208973589243494429),(790,1121521666642124957),(791,76171514222283411609288884),(793,4464634531228745654297),(794,3383667),(795,3416435),(796,3449203),(799,1121521666642018461),(800,132506252443793),(801,1035948325181456589),(803,8265136760399987286172),(804,29319808829438023770046493),(805,86441553801710807428620317),(808,626472622171585122908373622984),(809,9187586552977241342133),(811,16577855671),(812,1121530463204991160),(815,1116998273120780461),(819,16779255991),(848,6420169582762187407393),(876,100615985512601),(879,213862125977699),(885,3394610785512998879258),(886,66498926812511039862808716),(889,14362820694),(890,10671538321),(892,12765561280206010277917),(893,1121523865061097655),(894,1040451375254397078),(895,13872496542762008059929),(896,37782510941183410327478304),(897,563003285641371677),(898,29319808829440772549115933),(914,9150593984536695742522),(945,9335174032310597877969),(947,1040455771153162409),(972,9298276004824792498293),(974,1966310),(975,16644882552),(976,100616522416158),(983,125359158403281),(984,13557637262),(985,16108011694),(986,2629919),(987,1445673074652561430),(988,9150621011629736509529),(989,123709823565878),(990,2398346963154150572046),(991,10551947470165694996502),(992,112713499271313),(993,238048629948448),(994,2398328948755641057294),(995,3449209),(996,3088705),(997,4464634540573453647904),(998,8264979067335235330075),(999,1026940026482163865),(1000,26599578134303431016497166),(1001,1116992773347090489),(1002,614092617278932528298211352774),(1003,36574286124865180886564896),(1004,29319698112917294823981070),(1005,7896026205551489368087),(1006,11437508292489815449622),(1007,614092617278932528298211213510),(1008,1121523862846480534),(1009,1026940026280788110),(1010,125358554357905),(1011,125358554308808),(1012,86441553801713007995387935),(1013,708131022280062442320593084447),(1014,8855139778499468304443),(1015,626472621987072624182892404876),(1016,12987016787981636935697),(1017,10551947470165694996494),(1018,86441775180659589822799886),(1019,1008911880251637793),(1020,896295497529737232),(1021,123708346867854),(1022,968374535870169230),(1023,11437526296992653131814),(1024,1135039612819472588),(1025,1441220604597854264),(1026,1108003719860527254),(1027,10551974489564368805902),(1028,2629947),(1029,1044962122311065775),(1030,559606930624056423382736355374),(1031,16778977463),(1032,2398346963154150539278),(1033,1026926830329102489),(1034,123709018415257),(1035,37782916796570231252451357),(1036,16175079640),(1037,16779108567),(1038,118208171557017),(1039,118208171548814),(1040,11745353882),(1041,1932094273827299398),(1042,299610809352780439751368302624),(1043,3579082725450198777888),(1044,1031448022679232632),(1045,132506252411081),(1046,3579078221848289452046),(1047,74357498236005666428141736),(1048,4612231004014441136157),(1049,29319845736440270149992480),(1050,2842939),(1051,2580767),(1052,1035927981598785678),(1053,37783211917454912755327005),(1054,1026944424931451089),(1055,139103523578072),(1056,127008023118026),(1057,1116992771535577142),(1058,139103523578009),(1059,1139536065151606984),(1060,4464548965583463874585),(1061,139102919434394),(1062,3579082729848245288992),(1063,125359426797777),(1064,3383607),(1065,36574286084320138514333728),(1066,190769629986848),(1067,11843201539279130247199),(1068,2398324448454615703574),(1069,7969961814929762910361),(1070,2810167),(1071,139105000005852),(1072,3449175),(1073,2810143),(1074,26599578080260235488083990),(1075,3383639),(1076,1012721393541574235948188950542),(1077,26296202859679909463449626),(1078,1292563332980850710),(1079,8412728729038447386824),(1080,9150548936445525671993),(1081,9076838516396282732694),(1082,9335079442422691348680),(1083,1396148323769171990),(1084,9150593984536427307062),(1085,2892119),(1086,3416445),(1087,9150593972441799458873),(1088,1302682),(1089,1532063),(1090,1013409981985161270),(1091,125357279051951),(1092,963869287847886934),(1093,14315123807345938333762),(1094,139105000005820),(1095,120956950651028),(1096,1135006073687965820),(1097,123708816728209),(1098,16980558011),(1099,13960306886),(1100,96217939001494),(1101,102816082550934),(1102,50478224155869445255217178),(1103,1414163272303042586),(1104,16980558043),(1105,3416411),(1106,2842967),(1107,1302685),(1108,1558296054712688666),(1109,1135030815182258288),(1110,1135013217291862062),(1111,123709823778905),(1112,1008912431483453486),(1113,128108406931628),(1114,1121520015226888345),(1115,123708816875679),(1116,1704134),(1117,16644964472),(1118,9076843046387410395305),(1119,963817603619627039),(1120,4464580488581832179744),(1121,16107421726),(1122,1040432130981970062),(1123,963884682889846959),(1124,1134992872366907451),(1125,8486340029205837258813),(1126,9261130318940826394688),(1127,12482723887),(1128,12483674170),(1129,623997044287575754777094971572),(1130,8265123215508995563547),(1131,1966183),(1132,136905708314808),(1133,1966254),(1134,1425521),(1135,8412728726288929980573),(1136,15033172015),(1137,15033811040),(1138,1135030266030686301),(1139,1080987070167130256),(1140,131956832206944),(1141,1711436585998450748),(1142,1715907196183052320),(1143,37783211921949166198521888),(1144,309520072027714081350872203293),(1145,3579078226248617910301),(1146,3039543),(1147,1855549573910167608),(1148,9530122311),(1149,1085492867475341480),(1150,1126002723596443802),(1151,1139536065151566024),(1152,27505460738705563997962269),(1153,10671571089),(1154,1013428676367556761),(1155,1693481561117065272),(1156,1693419986251063352),(1157,3121467),(1158,1135043456143368222),(1159,6789158507985220305040),(1160,135797739929686),(1161,1116998267818156087),(1162,120407194837134),(1163,11843201539279130345503),(1164,1666400589724663858),(1165,13651153631024446398519),(1166,9335043413625940902090),(1167,1396148323836420118),(1168,37781330205429911982964758),(1169,1116998270905163831),(1170,1126002723327918234),(1171,132506453704913),(1172,1441218405574565920),(1173,96216797241383),(1174,7084261359569871495198),(1175,1112512261316673590),(1176,136355885293748),(1177,9076635854963142418601),(1178,15436529718),(1179,96218408771726),(1180,16443424979),(1181,1107989424464371878),(1182,8412728728487953268889),(1183,9298280541963282972876),(1184,1135030815786868892),(1185,132506252443864),(1186,74962256293718160435437736),(1187,9335178537559492362413),(1188,127008023068814),(1189,102815008792718),(1190,7084252354570109820987),(1191,1026942225639637192),(1192,114362766712991),(1193,132505581207753),(1194,1080969475833266320),(1195,74962293209726508034818248),(1196,1103507267595632840),(1197,1026944424662982860),(1198,864795044787683484),(1199,1121521666642092236),(1200,1026944420635943057),(1201,9298280544712934490313),(1202,1026944424931451080),(1203,16510574779),(1204,13556654151),(1205,13872496542762007986201),(1206,810742502202261534),(1207,616568497505117774933978185928),(1208,1121531561642492073),(1209,111063963394207),(1210,132506252296390),(1211,15101264077),(1212,12953518253),(1213,15101296841),(1214,114362498277535),(1215,14564376787),(1216,138554975666362),(1217,1121523315976364201),(1218,1121531563521802409),(1219,29319808829440772280672285),(1220,10551929440923711389721),(1221,1108012515953549478),(1222,16926990841650492131688462),(1223,11806479192865420607517),(1224,1544788004408262688),(1225,29319698144468883111936022),(1226,1026944424662892697),(1227,1441218405574377497),(1228,1126034609567867050),(1229,10551974491763392094230),(1230,711654513233231905),(1231,127008023134358),(1232,96218677321870),(1233,1704091),(1234,29319845736440270149648410),(1235,4280086028447740739658),(1236,3911052058432072990726),(1237,1544765462205054998),(1238,16926990841650492131721238),(1239,26599578080272879938953242),(1240,139101174431901),(1241,106115422945437),(1242,194068164837408),(1243,1666400589724794962),(1244,1544764912113598486),(1245,819754099772031030),(1246,1035947225669828810),(1247,1121520017039089872),(1248,74962256293718160435380270),(1249,1562802403186180128),(1250,10551929453568162258970),(1251,1107986124989841558),(1252,1622175),(1253,27506309415048039130251290),(1254,10588976081698453446681),(1255,1121523315976634537),(1256,1121521666642116812),(1257,3615971714397513334806),(1258,1121530463808970968),(1259,1008893188419747873),(1260,12765561280205473407007),(1261,29319845722928921377816598),(1262,16107618358),(1263,75264524642109965081100456),(1264,120410617757883),(1265,11437373169657520209951),(1266,1697892797673570336),(1267,10551929453568162258958),(1268,8117553800061904306330),(1269,135254360268950),(1270,1585381974309797920),(1271,127008090284242),(1272,1121528814205984976),(1273,1139548710609158337),(1274,27506309415035391927640086),(1275,4612231004015582208029),(1276,27808651554922487624187926),(1277,36573400654127492019470361),(1278,16779256039),(1279,6862873421734660751393),(1280,2398346971400487747601),(1281,1292583676697788442),(1282,9298167937122211668057),(1283,17833722122367609568706582),(1284,4612231004014441111569),(1285,114362766712977),(1286,16779108535),(1287,1666395640714379335),(1288,13960265743),(1289,931024605758134528723592339478),(1290,1855549571292463129),(1291,1292599617871151129),(1292,16175079644),(1293,15436316700),(1294,626473226929687871399392805064),(1295,940909694565930950099722534969),(1296,12765709898994048819229),(1297,9335178537559157080276),(1298,3039579),(1299,14698143889),(1300,10671579286),(1301,15436791894),(1302,3579082729848245280797),(1303,114362498334887),(1304,1139536064882999453),(1305,14020088512499308568635),(1306,9076779987745552105670),(1307,15237947404190225203287),(1308,9076883578784056942790),(1309,10671595670),(1310,1108005369597845705),(1311,7017976193658078939297931868651526),(1312,15436824666),(1313,111612175573142),(1314,9187586568371612352713),(1315,132506990485703),(1316,1080970025656000566),(1317,11585037204685372932122),(1318,15101296785),(1319,1026926830597505181),(1320,106115490029721),(1321,8855148809893817745441),(1322,14905428604010761609222),(1323,1108012517094400166),(1324,132506989699153),(1325,1126002723395027098),(1326,29319845686869884500394006),(1327,1126003273486426269),(1328,8892357587952868204697),(1329,9298244499970782232777),(1330,106115020071065),(1331,1085492869623152855),(1332,1040451375187288265),(1333,100615985504401),(1334,1026942225773822109),(1335,1107987775196807318),(1336,1121521666105204940),(1337,123709018259510),(1338,1121521666105114777),(1339,132506252288153),(1340,76171514199764864455123160),(1341,123708548259985),(1342,7121294492848293650486),(1343,11806479192865622130720),(1344,203421664428114),(1345,1441220604597854240),(1346,1139547610493149365),(1347,9335178535359059812533),(1348,1139547609687875765),(1349,76473782304935348033396906),(1350,75264635363083714307678375),(1351,8264843959342521901081),(1352,1589820702147141654),(1353,869296444452053046),(1354,10551947455322220896270),(1355,13960298667),(1356,711654512695975969),(1357,12987052816778589241376),(1358,15436619951),(1359,86441553675610017862246425),(1360,14698143886),(1361,9187586568370605449369),(1362,11584825526706189361181),(1363,9335079442422691332250),(1364,136904835448878),(1365,127558852821207),(1366,1026941126128058566),(1367,16443162803),(1368,1126023616599343309),(1369,1103507267192979656),(1370,1121528813870399703),(1371,11585118260681968443421),(1372,1035927981598662798),(1373,1126020867820273869),(1374,1126002723395068058),(1375,1040432681274695830),(1376,118211460120751),(1377,9076838540037124964526),(1378,8043465016613079097377),(1379,1441187618846122001),(1380,127008761372838),(1381,1040455773166420142),(1382,9076834014446258339990),(1383,13651113082135461191735),(1384,135255299653752),(1385,74357350617011034640310422),(1386,135255299907686),(1387,14832812243),(1388,1126020317728817306),(1389,9224358442834471641242),(1390,138554639982734),(1391,9187586566722344992934),(1392,1026944424931369117),(1393,1026944424931426461),(1394,8412728726838685819080),(1395,9335092958170382573767),(1396,8597218683922435883150),(1397,9076649366861603332262),(1398,126458401571015),(1399,10671595662),(1400,136905372827849),(1401,12617969311018801094687),(1402,1777865),(1403,837768498281513018),(1404,36573585126074031523758106),(1405,6936818044912748806298),(1406,9335169523759611076788),(1407,864790096045736000),(1408,1126002723596443818),(1409,1126002722925289626),(1410,138004280434854),(1411,8265123232005697019962),(1412,1013422628717961364),(1413,75264709168100248393408679),(1414,137451571470495),(1415,123708615549073),(1416,106115422945461),(1417,9335151511560124850348),(1418,9335178535360401997996),(1419,828755250437603476),(1420,1085466477988134942),(1421,76473782525637020488368316),(1422,869298642468610095),(1423,9335151509361906786461),(1424,1139547610761617589),(1425,126458200195272),(1426,10603585566),(1427,9335174030110702182621),(1428,126458199892110),(1429,15436333086),(1430,1117024664621293736),(1431,1562782060006227994),(1432,11678236702),(1433,9335174027362191507637),(1434,1117015863091470423),(1435,1117015867252736089),(1436,128108541386920),(1437,1558295504688332826),(1438,9076901567341157327014),(1439,16175079622),(1440,16443457747),(1441,9076635854963142459558),(1442,7121294485151041167390),(1443,132506655138007),(1444,1085473625149259806),(1445,1139544861982818477),(1446,10551785325185745502233),(1447,1085473625283657782),(1448,869294795721416758),(1449,1026944424864325847),(1450,1026944424528707788),(1451,3579082725450198769693),(1452,515043205641529215043431448602),(1453,7084252339176946802713),(1454,1040433780853498025),(1455,5111721883150033760222099974701082),(1456,9187586561771723751605),(1457,11806461178467179749408),(1458,14020088512499241410589),(1459,74961665921321318558793817),(1460,1116991675178483832),(1461,103371422700298189270614038),(1462,1135024761962668118),(1463,131956428562528),(1464,8302025745498138820762),(1465,614092617278932527195813699752),(1466,8412557571359201657000),(1467,138554908500148),(1468,8043492068451037167649),(1469,9150566931049000927325),(1470,846763051944411281),(1471,1139544861982556347),(1472,12618117932005862875158),(1473,1040432681274720431),(1474,9150666047630171045977),(1475,9150566911255912357917),(1476,76472970648196654032027802),(1477,1139544860909068476),(1478,98967590600810),(1479,1884207),(1480,1884334),(1481,981870484633411611),(1482,15436562490),(1483,9150454359204419666040),(1484,1026944424058912921),(1485,16643981359),(1486,98967590600807),(1487,3039519),(1488,75264635327079107953885337),(1489,963853886832238615),(1490,126454038126616),(1491,127008761110697),(1492,1085492869623152793),(1493,14631157850),(1494,702645114417979425),(1495,711654509138894875),(1496,6862891406993494630427),(1497,963870386016215063),(1498,1008885483583037465),(1499,1008905284121591904),(1500,1035926881885814886),(1501,981871590654828571),(1502,11437373169657520111647),(1503,13651153631025050607666),(1504,11806208974138932191257),(1505,96217939001489),(1506,1121498024188821655),(1507,131956428595296),(1508,16107962464),(1509,136905708314840),(1510,8302030247994227081244),(1511,8486213926217247629345),(1512,9298276025712023183453),(1513,8357145076113027251948350610014240),(1514,136354877866091),(1515,846763051944345693),(1516,810742502202245148),(1517,16107405340),(1518,10671595665),(1519,14698545294),(1520,14698545297),(1521,1121530463808970936),(1522,9187586568371209437337),(1523,16175120577),(1524,1085485170021490774),(1525,9076843046387410395307),(1526,14698274975),(1527,1026944424595398801),(1528,226503757856800),(1529,7896075762190894997590),(1530,14362222678),(1531,16912449583),(1532,1418650926796947470),(1533,11437733493362508881970),(1534,170978420654112),(1535,26296534905579585849786399),(1536,869289846375661716),(1537,1445673074652561422),(1538,12765583798204147130397),(1539,2398328948755641090062),(1540,8006323827735697784864),(1541,188022327369750),(1542,1441187618577784864),(1543,1425515),(1544,11745444009),(1545,1884353),(1546,1126002722790916142),(1547,96217871818782),(1548,131956025942106),(1549,16174817326),(1550,12987052816778924843040),(1551,131951998918686),(1552,1116998273120780468),(1553,12885426223),(1554,12886327360),(1555,37782510941183411803652118),(1556,131951596265496),(1557,1040432130646196270),(1558,103372308143962049745707030),(1559,139103590383803),(1560,9187586568370605432985),(1561,864778000075071521),(1562,9150404794861318774800),(1563,9298140877039728304144),(1564,8855419025868774957083),(1565,79167991570447),(1566,95667175546895),(1567,9187586566722344911032),(1568,8043744286519219970071),(1569,26296534905579585044480031),(1570,29319661151888348744564767),(1571,477896845173195353846318374943),(1572,702640713217089569),(1573,113643491624268673533354039),(1574,64684505060910222651138134),(1575,74960116241692341310070841),(1576,13651032017342168522807),(1577,1135026959979126877),(1578,126456722620463),(1579,7084252339176946802719),(1580,9335174030110903369933),(1581,5111706994017462670648486566035478),(1582,7084198295981418356761),(1583,139101174407321),(1584,131956831944768),(1585,131956428505135),(1586,12953436329),(1587,7084387477404552478753),(1589,864774697848676383),(1590,711652310518341665),(1591,711654513232846881),(1592,1966127),(1593,1080962878159519856),(1595,7895891089862395871265),(1596,810742502202146832),(1597,10551749296938616537105),(1599,711652313672720417),(1600,98967590600817),(1601,8855139800492855271457),(1604,16643981425),(1605,990912328639266973),(1608,15503909030),(1609,1108012517295931590),(1610,1108012516423426198),(1612,76473561164708135369670813),(1614,139103724593335),(1615,10200932376),(1616,1121531010343166133)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2512264,get4 s2512264 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2512264 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156c14182a91711 0x31a40cc8b8898d3 0xbbc42582e88333 0x2e26465884c9097) (w 0x240c634cc5d0d15 0x4cc3454c758db2 0x36c08b86a7012e 0x315c3614c7d8052)) (q (w 0x1bcc29c83d298af 0x1a02642c3d907ba 0x27b2643c0db012e 0xbac307834b0c36) (w 0xc644f6c9cb0836 0x13fc4604c8d8b12 0x1a7a27fc9b508ee 0x230662b8139025a))) (q (q (w 0x1b3a4dac4530855 0x45a62bc743025a 0x242584c8f80b2 0x1f1c3fa87bf0a8a) (w 0x187c14582890b62 0x90423988490c4a 0x11dc18c89688013 0x218430d841b0776)) (q (w 0x16ac2d685a91146 0x14c3fe44b18fe6 0x1d0c27a87448feb 0x22064408b2a9093) (w 0x10e40688af91455 0xc6420849699436 0x183c17e841505d6 0xe04239861b10ce)))) (q (q (q (w 0x156c1558a5e95f3 0xf7457c84370aa2 0x22044b48b911456 0xd6c01f49699482) (w 0xd40e881c5007f 0x106402b83190692 0x66c239861b0c1e 0x1e9a64bc0d10872)) (q (w 0x1e4460881991062 0x30a64dc19b09ea 0xe3c0e8801d074e 0x26c1e98c11147a) (w 0xf644248c9b0f72 0x2e440cd8a1b192e 0x22043ce846d02da 0x2a5a440c9690a72))) (q (q (w 0x7140ad49698066 0x13d43c88c11147b 0x7145dc4a978336 0x66c2968a971822) (w 0x2904440879d1722 0x1b4436c86988a5b 0x1b3c36c86969103 0x1efc4cb888109ea)) (q (w 0xa4430585ed0b62 0x26a44f6488187ba 0x24404580d700ae 0x265e27a86e70da2) (w 0x1b3c06b80571919 0x220403f8899132e 0x212457c8381086a 0x220637983dd172a))))) (q (q (q (q (w 0x1efa11fc23f0591 0x1b4434c8997942e 0x1b3c4cb869693db 0x1fc04d89ed09ea) (w 0x117c08149979092 0x286c2a882b700f2 0xba4479870102b6 0xd240138321038a)) (q (w 0x314c519470180ae 0x1f3c34c49ed8f4e 0xdec1c283d30012 0x1e3c37380d7134a) (w 0x52a004c7570f22 0x10c421c8a1b056e 0x56c29280090297 0x187443e89ed038a))) (q (q (w 0xd3c1ad892708ee 0x27ac27a87910e02 0x10dc28b84d28013 0x3fc4654385851e) (w 0xf5c13a83ad050e 0x27641bd84d907a6 0x52c3c680d7134a 0x15440e2815b0a4a)) (q (w 0x18742cd860f070a 0x249c23b86250c36 0x1e6c380834f06b6 0x1e8406b80090f1a) (w 0x265c53789eb02c6 0x1e7444087f50a72 0x21242968b951722 0x91c0ad400982da)))) (q (q (q (w 0x74400e81c5018e 0xe3c1d381630297 0x26c4f58c8514de 0x13d43c88699048f) (w 0xe161f383d90a72 0xe143c682470f71 0x220429c800907b2 0x2e44296846d02da)) (q (w 0x194417440098f3a 0xf5e27a8698848f 0xd6c12344d38f72 0x614499452d85c6) (w 0x1c065ce8bb88ca3 0x7dc10482050b01 0x260048a408f43 0x21223dcc4f90021))) (q (q (w 0x13d45dc47f582da 0x1c0658187009103 0x1c02465c5950aa1 0x72c0cd828503e6) (w 0x242ae879d1722 0x27b6191842c8e03 0x16241a48389124d 0x13d43c88a3380ae)) (q (w 0x2a5c3c68a32952f 0x10c41918a338852 0x21245ca828f1196 0x1e7400487011722) (w 0x28ca465c55102da 0x32141918585083a 0x1bcc29c84d30136 0x2e4446583dd07ce)))))) (q (q (q (q (q (w 0x1c04004879d08da 0x232e2ac89ec883b 0x107247bc63511ed 0x286a465c0091196) (w 0x114c4248b95145a 0x1bcc1ee88cb0862 0x1c0420e88a10a72 0xd1a004c00902da)) (q (w 0x20c450d441d924e 0x3844248a410aa2 0x2be2380c00902da 0x1bcc5208551086e) (w 0x157c4078b910e02 0x203c37948cb8e02 0x1c042af88cb07ba 0x21243818a1a8e03))) (q (q (w 0x216a465c0e30aa2 0xa3c22088ef0466 0x212450d84d30a2e 0x11b40718551172a) (w 0x5b41ee86f307ce 0x1c0407488cb07b2 0x1652380c00902da 0x2be45154595852a)) (q (w 0x161400884390a72 0x3845208b8f1436 0x216e38080090ab6 0x1c042ad880f1455) (w 0x24074885b07ba 0x2e544798a1a90b7 0x216c0b688491482 0x2b4a465c00901b6)))) (q (q (q (w 0x8b40fb87a102b2 0x18942f682c90466 0xce429c899708ee 0x268c2c4834f06b6) (w 0xa45208b951092 0x240b688cb0062 0x7de42d879d0e02 0xf74379809d1451)) (q (w 0x2ee4039814a845b 0x7140e583850f1a 0x134c00887b10136 0x3ac0188029171e) (w 0xf741f386f3045a 0x1e7423681f707b2 0x1622075c85b0012 0x240a5c0310052))) (q (q (w 0x2429c88a08013 0x1982004c0eb0e02 0x240c075c141027e 0x7de0898c75012e) (w 0x7dc116c4f918ad 0xe16004816d0022 0x45c09c813f190d 0x24269c02918fa)) (q (w 0x421c2c38502da 0x240b68385045a 0xe162ac89b4845b 0x7dc3fa812d1655) (w 0x19b20fbc16d0012 0x1c0662486a7026e 0x7dc26981d10fed 0x8b4004846d02da))))) (q (q (q (q (w 0x4b43a040098f3a 0xda41a541f78d9a 0x134e004879e845b 0x257a3fac36917c1) (w 0x39c122485b863e 0x265e0748ada9197 0x91e1f583f1048d 0xcce199849109c1)) (q (w 0x91e1b283f3048d 0xfae24884930a11 0x2d723eacc930fa9 0x23b42b347678ece) (w 0x265e191899691db 0x1982125c24b0fb5 0x4ec33147db826a 0x1f6c34049b58262))) (q (q (w 0x24fe1f5893e8fb7 0x277c25b817d094d 0x28a64ad883e93db 0x45a516c19b1071) (w 0x1e4c1744a338146 0x2b4e0728902952f 0x1c223edc9b50fb5 0x47c33149b59246)) (q (w 0x35c20b4adb8252 0x2c0e3df861115f3 0x31fc3498bb50d95 0x2ed66238bb6973b) (w 0x2f863c1812d0e89 0x19e2624c12d0e75 0x31243644c758282 0x2f865f086d09893)))) (q (q (q (w 0x1ab263ec5ed1505 0x1b0a63fc6c9023e 0x3216353868b0236 0x1cea643c1250d01) (w 0x2043db4ac5958a 0xb7c23147b79782 0x31d43c1446385ba 0x1a4c09d867298eb)) (q (w 0x31243b840eb81d6 0x25be5e5896e9893 0x27624b8c25d12e1 0x321a4e1c12d1386) (w 0xdcc24049d9823e 0x54c248882e990f 0x47c365482f891e 0x2306460873d0d5e))) (q (q (w 0x1cf2323c2dd0c8d 0x2e72634c0eb18d2 0xfc44234c8d839a 0x1fb63f687469927) (w 0x276434181310d3d 0x3445a64c85990a 0x325e1fa8480969b 0x326e34f81350cc9)) (q (w 0x328e35b81390f09 0x32963c3812d0da9 0x329e388812d0d7d 0x189a56dcadb1935) (w 0x178a313cb651216 0x130c12e862f0986 0x1afa12ec2cb02a2 0x216a125cbb30496))))))) (q (q (q (q (q (q (w 0xfcc1b289bd07d6 0x216e43183c28bc7 0x2ec2431c96508f5 0x2102485c1090f7e) (w 0x156c545431f863e 0xbce1d182f29517 0x275461f820f16ed 0x2dde01b80fc96cb)) (q (w 0x2c12131c20f04c5 0x31625d8c4b702fa 0x2cf42a9436b86d6 0x300c5634b3d8492) (w 0xbcc1e94ac7819e 0xbce04d83f508fa 0x15542a984c11565 0x2ace02f81e687a7))) (q (q (w 0x1b61cb806d0be1 0x1961ce80650be1 0x27c21cbc51f13a9 0x1ebc06541ad835a) (w 0x17c082439d81fa 0x117415b83948be3 0xdc06d80fc872b 0x22d645a816c93e3)) (q (w 0x1a2a5d9c2910e75 0x14dc2564c038246 0xd2401f803498b3 0x31660b48c58807f) (w 0x43a64dc3650359 0x7b4435410f90b6 0x32ae42e83c09953 0x4227ec09309f9)))) (q (q (q (w 0x184420d4cad8396 0x2a8e2998aa28c23 0x82c4c281a702b5 0x15c59441a78aa6) (w 0x2b9c45c419d833a 0x130425b8b22930b 0x29162978a4495cf 0x192e06886110c95)) (q (w 0x2ca626181850aad 0x22e2657c1bf0021 0x21c3844cb18616 0x68413a4cb38d16) (w 0x1f4c4da41a18346 0x9d622e847c8347 0x424dac3810785 0x321c47f4cb59016))) (q (q (w 0x20ae41588fe996f 0x1fca47fc487139d 0x14024e7c0d70c22 0x56a280c5570b06) (w 0x12542908927035a 0xe5e4ea839711fe 0x13940c2852102b5 0xfac28485550a9e)) (q (w 0x130c1f5815a9973 0x7145c844c39972 0x2e2a261c4c31977 0x2b045544b8b8896) (w 0x154c1248ae7171e 0x130e65c84c30a42 0x26d2554c8391721 0x15c00849b590c2))))) (q (q (q (q (w 0x2aa4573cb8f1583 0xe5c26189690a66 0x130e02a8bde872f 0x2f7e3c084f50f05) (w 0x155e10585070aad 0x1eda3b1c4950ec5 0x1cf4388869311aa 0x140628085528f6f)) (q (w 0x10c41438141104d 0x217c3bf888d0cea 0x155c0ad48278e82 0xd3c1b48365104e) (w 0x155e0d485771652 0x209c1b085051635 0x155c1a7836906ca 0x151c28285788aaf))) (q (q (w 0x155c3b185010b0a 0x1d8c283854e8a03 0xe5e1cb85010b06 0x1406040812510b1) (w 0xca418e85c50325 0x9cc57c841b033e 0x18ec2cd861504ee 0x64e06b85130c7a)) (q (w 0x11041ec89430ec1 0xc762c588530862 0x4bc39c8a510d1d 0x2b4c3634329826a) (w 0x151e39c86f3023e 0x298c207455783be 0x120431f8893072a 0x7743b2837712c2)))) (q (q (q (w 0x4b45ee86c683bb 0x77c39c81dd0ec2 0x7742ab86aa83bb 0xe560e6801083bb) (w 0x7743b581cd0b6d 0x1b1a2a3c54703bb 0x1ce44818557917e 0x3742ab458b83ba)) (q (w 0x151c355858b0e72 0x1b1a0eec1dd0de6 0x4dc355812b15de 0x151e0ee87610cde) (w 0x1b64007829f15f5 0x29942a380290056 0x4dc355812b0d8e 0x31dc33781410e72))) (q (q (w 0x26ca2a3c1dd0ec2 0x5b4007829f0dda 0x26545e6847f0676 0x3b42a38765080e) (w 0x1204570847c8677 0x162e0fd816c8aaf 0x1a3c09788a70d55 0x151c0ee866f01e6)) (q (w 0xcec48240f3830e 0x47409186ab0d1e 0x77433780f30d8e 0x22d434740f38a8e) (w 0x3cc5f986ab025e 0x162c2a381dd0cde 0x3c0728afa81e7 0x1aac0708afa8677)))))) (q (q (q (q (q (w 0x69419d86c7023a 0x3c0ee866f0eca 0xcee166818501e6 0x38436380a30225) (w 0xca434786ab0246 0x19bc166833b04aa 0xca6079800f03ba 0x1aac08e88830d8d)) (q (w 0x3cc0078329053e 0x2ea2079c1dd0cde 0x252a14fca77052e 0x4a435586c700aa) (w 0x3cc3798739026a 0x11ca079c1dd0cde 0xa9c62641dd886e 0xcee1058b608653))) (q (q (w 0x98e2a782630aa9 0x151e1fe8a7b108d 0x9fa2c5c4390831 0x5743ff81e90336) (w 0x16dc0cd85ba8b6f 0x21442ad8be9054a 0x3cc11c82c90bca 0xa944cc8b7e8b6f)) (q (w 0x16dc3b545c58ab6 0x16de386800f17ea 0x1dac2db81cf0e71 0x27f451545b797ea) (w 0x3c2ad85b70eda 0x9f407286c68b6f 0x80c39c81b70a02 0x1a3c0ae833b04ae)))) (q (q (q (w 0x129c32c8be904b2 0x1db425b84971222 0x1b661078be88d1f 0x17ee27085fb0691) (w 0x1b6461f83ab124e 0x1d94386800f0d1e 0x125c48884a70b6e 0x2fd43b5876d096e)) (q (w 0x1a3e1948a5e8757 0x1a3c35582990639 0x73c39c8871063b 0x2fd43b580f30396) (w 0x1a3e3b7853b001e 0x9f458281e917f5 0x1f1c2a080e1095e 0x17942f4832910a2))) (q (q (w 0x21c450482c90d56 0x72c0e7866f0e72 0x1a3c2ae875f03a2 0x2fd43b5870d01e6) (w 0xca63b7853b001e 0x15042578b050639 0x21c416485e90f8e 0x72c0e781b70e72)) (q (w 0x2fd43b580f3001e 0xeac5b683290a76 0x121c51585b70ede 0x142425787ca801f) (w 0x3e007851c863b 0x2c8419e85031741 0xd2a194ca890a42 0xbc13f433d809e))))) (q (q (q (q (w 0x17bc2e543ab8502 0x15ac26784188a3b 0x247c29e8ace8b6f 0x185c2ea809315e6) (w 0xe04309863910c2 0xb340c281a48b97 0x16407281148bdf 0xf7c54884768cdf)) (q (w 0x20e425181be8d1f 0xbc41046ab80b2 0x1aae4e486ab0db3 0x222a2c5c0d30b15) (w 0x10621a8c35106aa 0x10c422387791872 0x21ca1aac5ab1146 0x5a43ce46ed8a6e))) (q (q (w 0x1d86462879c8e1b 0x1bea32bc6570b09 0xe044e6462f8c5e 0x1dae63f873a8df7) (w 0xd9c02883310b85 0x1b223b7c36708fe 0x1f2e17e83c11882 0x209e39982390e41)) (q (w 0x170c1b3840515c9 0xff453d886e90a7 0x47c41843fd8b86 0x1e9c36887a50d6a) (w 0x211427b87770e8a 0x170c203896107fa 0xd243b7804f0022 0x1de2418c85306ce)))) (q (q (q (w 0x13cc3698c390dd6 0xd24027834705d6 0x101c0b6800f0022 0x170c21883d907ea) (w 0x25844188a4d03be 0xd9c3b7885307fa 0x1de406b87308dd7 0x20c6635873c8edf)) (q (w 0x5b2437c52f187d 0x134413848718a66 0x7ea268c5db10fa 0x217448f424d849a) (w 0x22d604383c110e7 0x33c5fc48bf87c6 0x2ce44d148d5956e 0x2ba40cd819c9223))) (q (q (w 0x54402c89110ffa 0x141c4b4419d82aa 0x2ce40b7897c8ffb 0x12dc0ce87fd037e) (w 0x5320cec15100b2 0x14d464a414d8512 0x26c447e85ee9223 0x37606e82ab0506)) (q (w 0x17be11b812508dd 0x3040628315129d 0x253e0948c7a9297 0x26ce049885b13cd) (w 0x282317c5330c5d 0x14a24e6c3f317ca 0x18bc26382df0626 0x28f2263c1f30a66)))))))) (q (q (q (q (q (q (q (w 0x28260f985298396 0x1b2c418c1251061 0x198251ecc330d26 0x224c4e84a5f87be) (w 0x2ecc39c49d1852e 0x23645048b908e73 0x121c56f82230a66 0x282113c2270a66)) (q (w 0x1e12531ca7114ea 0x89c46d42438486 0x23140c484c69523 0x88c0f9862f00ae) (w 0x154a0f9c19b044e 0x7dc3bf4223939a 0x131e2ad8666844f 0x7ce26381f31521))) (q (q (w 0x236a263c6a10ded 0x13c43c646a18382 0x2a4604383c0939b 0xa841264ad387be) (w 0x23140a5424d83f6 0xf245764af3805e 0xd2419c8b1a95db 0x82414080310f62)) (q (w 0xa840e08b15110e 0x328446942818ab6 0x5b41278169151a 0x2c6e57581fa91a7) (w 0x21c40b6824f11a6 0x5b41278b1a91a7 0x14844434b1b90e2 0x23644698b1b151a)))) (q (q (q (w 0x234e0b6824f10e2 0xcbe1a6832f0695 0xd22469c8d311b5 0x236447d4a8d89c2) (w 0xffc0fd424f849e 0x21c4469816d049e 0x21c412e816c83f7 0x211a0fdc8d303f6)) (q (w 0xfac41f847f15ea 0x9340b6424f86ca 0x7cc117416d83f6 0x7ee1b283ea83e7) (w 0x2a2a117c44f1575 0x7cc115424d82aa 0xe2455341f38a66 0x14bc2ba422b85be))) (q (q (w 0xffe29885ae84bb 0x1e92227ca71072d 0x474336457587ba 0x16be56d86a70d86) (w 0x20c21cbc2cb072d 0x156c06e4831814e 0xc461888cb081bb 0x2d92117c559045d)) (q (w 0x14cc59e48718a5e 0x8ae173822a91a7 0x255a276c3eb09d9 0x111c1ea48fb87d6) (w 0xbce29a82f287ab 0x2b1a0a2c1450b69 0x8ec45f45b5823e 0x255e0148af2917f))))) (q (q (q (q (w 0x1b24f6c52f13d9 0xedc3e5406d85a6 0xd9c02783488f97 0x2629d80089517) (w 0x69a4cbc55d132d 0x96419441a79796 0x1ef602287bc8653 0x1afa553c3dd0649)) (q (w 0x34c357492d925a 0xa84617815a9577 0x1ee010807a958f 0x2bce3648bbf0da9) (w 0x2f5a58dc11d0d59 0x2ca620d8415019a 0x1ca226ec4dd102d 0x2a3c349481798ce))) (q (q (w 0x62445e4a8f98de 0x2cf60e180109673 0x1d224e3c17d138d 0x24b436a4b61994a) (w 0x209e4138706925b 0x1c6c3a382390f51 0x2db611c8a7e96cb 0x232435282990e69)) (q (w 0x2e8653289d696ff 0x2b942e14bb3973a 0x25064a083671516 0xf0a572c36512d1) (w 0xa7a5e6c22110ba 0x6c03e43eb87d6 0xea43d784ba80fb 0x1cf409a86728977)))) (q (q (q (w 0x1fda380c7010d5e 0x225c4a94bd7838e 0x274244bc2ef124e 0x2c3a4e8c63f06e6) (w 0x1bac460485390a6 0x9d44bd895897d3 0xd9c5aa495988ba 0x178c431497b9126)) (q (w 0x14242b884ec90c7 0x1a7c642898e97e7 0x12ec53c498f8d86 0x211c4618a79896e) (w 0x9044c74bf58d9a 0xbca4c7c6c30d06 0x14740a342f38d9a 0x143403584d5070e))) (q (q (w 0x2bcc4fb8417082a 0x1ae36a86c90702 0x8f403582f30d8d 0x18d43078217092e) (w 0xa6436a88eb0caa 0x263c161816d0d86 0x2434475865d0bda 0x1a7c0b686c30532)) (q (w 0x10c45fa86d50dae 0x1b3414b884712ca 0x51e41a889e80d7 0x206211ec1ed0c4d) (w 0x1f1c486854307b2 0x1b5421888eb0cb6 0x211c36b88c314f2 0xa6c5a442c38d9a)))))) (q (q (q (q (q (w 0xbce119892d059a 0x18ca28ec1cf1661 0x147436146278702 0x1b0417982c30532) (w 0x230c53c86d5047a 0x2594364806b0d7e 0xa5c34f88470dae 0x2a5a035cb2b0d9a)) (q (w 0x116422a8847139a 0x1441988c868533 0xa641af82e10f66 0xbce1eb86968587) (w 0xa641708309107d 0x6a44a343d7849e 0x1acc2b686ce8a3b 0xf5c59f456d8eea))) (q (q (w 0x1b4c1aa8a948c67 0x15b427886b70ef2 0x25f4223845d0862 0x1041a383190f66) (w 0xf5c14c835f0696 0x21144ce43558c66 0xb841af897d06aa 0x18cc3d982990586)) (q (w 0x211a14cc45d07ae 0x54c12d899500fa 0x116422a845d02a2 0x1cc4277872e80fb) (w 0x1c6449487a48587 0x83406142e18e8a 0x2ebc35243558192 0x1d0442343d781a2)))) (q (q (q (w 0x117435888468adb 0x2e4c1eb87268c67 0x19e408e86b487af 0x1b1e50181088cb7) (w 0x99a1bbc3771279 0x1cea3d9c16d056a 0x19c241ac691046e 0x1a4249ec73b0252)) (q (w 0x1d7c39d877b0dfe 0x32141bb85ae8dff 0x1b4c08f86b686ef 0x15fc27286568ebf) (w 0xa6232bc2a90ab6 0x195e32b855b141a 0x1be24c7c95b14d1 0x22961c08291114a))) (q (q (w 0x27363c381410cf9 0xefa501c2571621 0x1f7643388510fba 0x1a0434981390d15) (w 0x29a609886ae8d03 0x29e6388886b0d95 0x19254ac0591071 0xa5c23f4a978602)) (q (w 0x9164d182449623 0x2cfe38089150fed 0x11c60b684710d0d 0x110c4278447127d) (w 0x63418b4443888a 0x19ec09486d2831b 0xa7c60143178e8e 0xa7a49fc7410cda))))) (q (q (q (q (w 0x49409486610cea 0x172c57c493f927e 0x145c5674af98702 0x1d1c27787449727) (w 0x2fd60e88010975f 0x1e425fcc0d70835 0x300e3c68bfb89ea 0x131426483131031)) (q (w 0x30ce1ee83ba898b 0x19c433e8bbf0cfd 0x24f649e86c88cff 0x18fc31685c908f9) (w 0x1a7409286d48c7f 0xdd61ba8774977f 0x2e9637983df1749 0x28b261cc9271171))) (q (q (w 0x47c3584a2d80ae 0x32145f487410d9a 0x30fe0b68be98b5e 0xc8401c89690069) (w 0x237201cc04b1346 0x276456d86b110a6 0x276634f82c11182 0x132a0a8c15112a9)) (q (w 0x2f4a0c5c4a70316 0x255630588670bda 0x11f2255c2f50955 0x4421acc47f06b2) (w 0x28ba5e9c0db0092 0xbd45558ac90a0e 0x310619782e8945f 0x3102626c3f30901)))) (q (q (q (w 0x1ad2620c2f515aa 0x1fc08c4c67980a 0x31ae0ae8ac88233 0x1b52637c4ef0f51) (w 0x64606681911042 0x2ea263bc20d01f5 0xc9a5d4ca7712ca 0x8ec10f44438886)) (q (w 0x2adc41b810a98f7 0x2a461f18a908217 0x3112198c3310901 0x80c3764ab78472) (w 0x3256019834c98ff 0x186c1e088f908ed 0x23e62d685a910c2 0x188421e835108ed))) (q (q (w 0x2a0c14785eb109a 0xb7427188fa86a3 0x14ec277880c887b 0x5b40dc86ee901b) (w 0x125c10b880c909b 0x20360b684870e8a 0x132c47dc5070691 0x1d9c4268033101a)) (q (w 0x121c40581690a6e 0x2dd2426c16d0dde 0x1d044268195174e 0x21360b686ef090e) (w 0x2e0c40587fd0315 0x1bbc0b48487109a 0x62e406816d0a6e 0x1bbc0c580571189))))))) (q (q (q (q (q (q (w 0x1ec08a418b82da 0x1bbe0dd801080f7 0x10ec06988550831 0xb7c44b4419851e) (w 0x21365a382f2901b 0x215634d84ef0d31 0x287c53f484d909a 0x263c14c4897851e)) (q (w 0x1a1250fc459131f 0x32862d98685993e 0x10ce21984351115 0x31b41608ca10d01) (w 0x156c58646818d26 0xbbc19e4b0d8556 0x2152636c7e505d2 0x3286340868b03be))) (q (q (w 0x32960e782a11625 0x6e41508c2f0501 0x71c5638ca51332 0x932140c55b039e) (w 0x6560b68281032a 0x6542ad859f11b5 0xb2c1508b14832b 0x2abc1d542818ab6)) (q (w 0xa842ad816d0502 0x14bc2534281832a 0x1a6c043871a8757 0x266661d82da8b3f) (w 0x23f237bc4f30ded 0xb341338b01005e 0xa842ad816d0502 0x99c2fc82cc84cf)))) (q (q (q (w 0x299a0cac2a1032a 0x2982133c82b1926 0xa0653b882b108e 0xa860b6848713d9) (w 0x10aa2fcc0811099 0xd941a448fd888e 0xc2c1b088b894c3 0xe045e643618992)) (q (w 0x29de0ef8b9c8993 0x192a2fcc5f91745 0xc4208464b8702 0x214c33e4b0185ea) (w 0x48408e869d0f0e 0x1a7635c87970236 0x24c4e289b50b59 0x1dec1a6871d05d6))) (q (q (w 0xc44ab876d0d3a 0x1b5407480e100ae 0x26d606680e51602 0x39436a4b018f3e) (w 0x105258ac0cd0212 0x15a42b5850b099e 0x179c5bd860f10fa 0x313c16382a30bca)) (q (w 0x2e5c3a482870352 0xa143d2855d0ef6 0x2144110821f162a 0x8142f287ad0b52) (w 0x5745b482c7054a 0x1d2414381bf0352 0x1b52102c71d172e 0x133e02080591022))))) (q (q (q (q (w 0x2e5c3a48287040a 0x2046462879e840b 0x2e5c3a48205099e 0x15c4084205850e) (w 0x158c26a8414899f 0xb1c1c085110a26 0x73c51787490eda 0x18dc2f284ef0f52)) (q (w 0x174c2e788510c2a 0x16ec516815d0442 0x121c3d284cf0e3a 0x156c3d6827d03d2) (w 0x814141855d0ef6 0x6ec4da8838840b 0x8162dd8205099e 0x249414181a916d1))) (q (q (w 0x2cb2267cb011822 0x2046252834b0a0e 0x1fc049889b0da9 0x1d243c38141040a) (w 0x17c0e783650cfa 0xd0427780350f52 0xbd43b681690e3a 0x30442c184871022)) (q (w 0x15c0df8b0117aa 0x31ba02fc4cf0f4a 0x5bc02f834909c2 0x6fc5ea81691022) (w 0x156c3d2848700ae 0x17e60884cf0b06 0x149c10a416f8372 0x228c43e85b68373)))) (q (q (q (w 0x21c3408cb2840b 0x133e340868a842b 0x1d0a270cc4712d9 0x1b02293c6770252) (w 0x16de36186d71006 0x198633281250cc1 0x198409d81290d05 0x19961c0883a8cc3)) (q (w 0x9ce06b828f04e5 0x19de1918a6d1915 0x1cc233ecc350cd9 0x4fc62e46818fda) (w 0x1fb602c840c8edb 0x2262401cb870f0d 0xc44a4481181b6 0x1dea44dc0531042))) (q (q (w 0x2b7a4dac77107ba 0x2faa580c583036e 0x140c2534b158b06 0x1e40814b2d8b06) (w 0xf742b28c1c96d3 0xce44b445658872 0x2e1e60c877696f7 0x1ebc2c04b978ab2)) (q (w 0x2bac46d88c70672 0x156c243858314ae 0x105c4a88bba8673 0x10c451887af09be) (w 0x6fc02c88c295d7 0x9c444f818f01ae 0xb0c0f688db172e 0x2dec2dd418f8ab6)))))) (q (q (q (q (q (w 0x2bac0c782870b02 0x156c46d82c30686 0x228c19c8b970ab2 0xbf430586050b36) (w 0x12b452b854905d6 0xe041ec84870756 0x2b445cb855b0de6 0x63e3ce853b0b06)) (q (w 0x63c2a684a70f39 0x2c7a0c7c4870b06 0xce64dd86a309d2 0x121c0c78ac90f39) (w 0x7340ef88da831f 0x4dc274c669095b 0x1a822a6c6a30a93 0x2994568ca93169e))) (q (q (w 0x2dee09e84e895d7 0xad41668aeb0d0e 0x2f74351454d8a9a 0x50409c8ca70cd2) (w 0x1536236854d0e12 0x102a37dc6fb1311 0x289c334440b88b2 0x151c3344ba38d7e)) (q (w 0x183630685809777 0xb345eac1d31525 0x4cc3884beb856a 0x1c5451888470d46) (w 0x29260ef8a489823 0x4fc09e84e90e11 0x19a41a18c8689d3 0x1c4422e86a3025e)))) (q (q (q (w 0x13a63438c1109d2 0x2a4c16682af16a1 0x22143884a9383a6 0x15845498669026e) (w 0x2eec3884c1189d2 0x2eee38a8139026a 0x13a45dd8c110e11 0x1c2457589b09823)) (q (w 0x117438884e90282 0x18a575cc110d46 0x2fac3844c19806e 0x19a45ee8beb994e) (w 0x3044351845d15d6 0x151c5f544e989d2 0x1c22575cbdd0e2a 0x2bac3518bbb1526))) (q (q (w 0x1c441a18cb69527 0x1a1c38a86a30266 0xcfc2754aeb9526 0x83c1068581020a) (w 0x74c4d881df16a2 0xd0c13a433f856a 0x1c2409f84eb8e22 0x2a4c34384e9067e)) (q (w 0x25640f8433f95d6 0x2fc3d94959856a 0x7c4584854b041e 0xce20f8c2b508fa) (w 0x1a1c2388a650a56 0xb740c282b501da 0x7c438840ed85c6 0x19a427480ed027a))))) (q (q (q (q (w 0x1c42076c9b1067e 0x1c5407689590a9a 0x50427540ed89d2 0xcfc33480ed0e12) (w 0x7c63dd871081db 0x19a407686a3026e 0x25da076c4e9067e 0x9545a842dd8686)) (q (w 0xb742a487108673 0x265423e42dd8d46 0x4bc09b86870e22 0x1a8c38a8a490cd2) (w 0x4845d142dd85ba 0x3b43888467026e 0x2b4219fc6a305ba 0x241400e80f904aa))) (q (q (w 0x39c23587150f5e 0x2924334812f0d0e 0xb74076833f022a 0x15419f8a730d46) (w 0x4742e1866881f3 0x3e435f86a3067e 0xff44a040f98686 0x47c35f81310d0e)) (q (w 0x1c4409a866901da 0x1a8c07c87090272 0xb7660c80f98e2a 0x329a19fc2ad16a1) (w 0x17c419f870913e2 0x3e438a80cb0f5e 0x1c245778ca6867f 0xcfc0398b5108e3)))) (q (q (q (w 0x3e438a82dd12c2 0xdbc0f142dd8096 0x82c4dd41e380c6 0xdc07c420b830a) (w 0x197c1058104867f 0x3e438a89d108ae 0x82c5ee8ca68417 0x2cc19f80f90582)) (q (w 0x6a40f1420b85ba 0x329c06d85b301f6 0x82c025806306da 0x1c5405983390e12) (w 0x2ce19f82dd01f2 0x18c1b68117194d 0x30c03a833f0e2a 0x30e07c83430166))) (q (q (w 0x12465389d11841 0xb7438a82c10186 0x3e41a180b306aa 0x1c245ea82dc8093) (w 0x17602e80498092 0x2ce38a896101f1 0x6407c8a7d08e1 0x66059805d0092)) (q (w 0x36c08880b116f9 0x6402e804901f2 0x1c2405b82cc80bb 0x64059805d194e) (w 0x2f5406240198092 0x17465387090686 0x2d4200cc0190166 0x1c2400c80f900e6))))))))) (q (q (q (q (q (q (q (q (w 0x66059805d194e 0x223c35f812b03e1 0x12600c866901f2 0x1c4414b835f1029) (w 0x3e438a87090282 0x17602480190cd2 0x2c607c8a65169d 0x4ac23182190d7d)) (q (w 0x3e4076871106f2 0x2b8433480b1066e 0x12400c80f90e2a 0x116c5cc405d80ba) (w 0x4ac45386be8163 0x17405880b38e22 0x6433487150092 0x1c54176404981f2))) (q (q (w 0x2c407c804900ea 0x12403a8715109e 0x6433480b301f2 0x1c542ab401981f2) (w 0x2fba024c34301f2 0x4fc33487110686 0x1a1c07c87150276 0x2dec388405d8032)) (q (w 0x1a1c02e87090092 0x2d4c23e40198032 0x116c1af8b548093 0x2b8a024c049052e) (w 0x1763dd83430e2a 0x2774058c36514e5 0x14243d783968167 0x13940ab844b0982)))) (q (q (q (w 0x2dc0d4857e816f 0x156428e855909ca 0x32c0eb801c816f 0x53c10b815504ca) (w 0x191414886fe8187 0x247c2e988510c12 0x30c40b8b37042a 0x107207cc217001e)) (q (w 0x6ac38080fb0062 0x55c52381d70352 0x4ee16f81d509ca 0x3e20f1c2b90c8d) (w 0x20ac0ea80b70276 0x78c51140f982ae 0x4ee16f84e5128e 0x440b58593171d))) (q (q (w 0x85c09d8583038a 0x4ee05b84e5029e 0x2c7c0f1c1d70e01 0x13940aa852b03e3) (w 0xecc5a5420b83aa 0x3e409d820b0762 0x3e60ab882b09ca 0x20ac0ea84e503e1)) (q (w 0x3e607c851502ae 0x3e416f8a471871 0x160207cc4e502ae 0xc4c187894717e6) (w 0x24c42728b1f0572 0x2fcc28e413b82aa 0xea420582e90626 0x24c45a581570f5e))))) (q (q (q (q (w 0x3e6272815501f2 0x7c60aa82a915f9 0x1d2207cc4e501f2 0x1164174420b939a) (w 0x3e40ab82668433 0x28c45238a3484cb 0x1c0409d87ef08be 0x55c0aa81d70356)) (q (w 0x160c4a3426789ca 0x9940ea82670553 0x3e605b80f90352 0x404518859318a9) (w 0x1c040a080db0076 0x440b581d70cfa 0x13940ab814f038a 0x85c0ea80f910fe))) (q (q (w 0x7540eb87f68077 0x994154803a84cb 0x55c0ea89230502 0x1ca201dc1a901f2) (w 0x3e639086a50272 0x78a132cb27064d 0x4020f1c03b0596 0x28c2080c1ab01b6)) (q (w 0x78c0ab826795e2 0x1fdc080803b09ca 0xb2c0d481e303ae 0x55c01d82650076) (w 0x55c493860c8203 0x75e27285810a3e 0x53e0a781c513bd 0x99c15c81d7072d)))) (q (q (q (w 0x4ec0ebc4e502ae 0x78e5238a388277 0x121c0f181571461 0x75c15c89470b06) (w 0x1c943eb426589ca 0xc7414f834f0e52 0x99e39088270d12 0xf7423b8a590a7d)) (q (w 0x18d4322863b0c42 0x250c06186928503 0x189c1338acf0502 0x7c40808157042e) (w 0x121c0f1813b03aa 0xecc28a89470b06 0x16040eb81550a56 0xedc27282b904ca))) (q (q (w 0x1dc41ee87d68187 0x8e418e834f1286 0x2dc08080c30e76 0x160428a813b03aa) (w 0x30e27282b904ca 0x85c06189ef001d 0x55429583a50276 0xae4132858103ae)) (q (w 0x71460740c389ca 0x75c06187a50277 0x71400840c39976 0x1d14480872e83af) (w 0x244c0f1c7770d6a 0x30c08080b70276 0x32ea05bc55b03aa 0x85c24380b7029e)))))) (q (q (q (q (q (w 0x30e146804c816f 0x1dc2080c487029d 0x34c3bd413b9576 0x7c64f28540829f) (w 0x85c65d81010a39 0x8e40f840b7816e 0x53e0a786b88203 0x4e462b85b30d65)) (q (w 0xb043a1824f0f02 0x16455c811883e3 0x247c10b80810d9e 0x466396879b181e) (w 0x9962ac828706e9 0x6742bc85810d9e 0x14cc54282490a06 0x2a2439681190e2e))) (q (q (w 0x214431084730862 0xf6416485e50bd6 0x2ee429081f1072e 0xb2c3a181c50396) (w 0x160208cc79b181e 0x1e02132c57904ca 0x10c414c8a311712 0x2c84367872d04ca)) (q (w 0x2a1428184c1033a 0x8cc11b87170a66 0x7c41cb83d90f1a 0x7140e58bb90a42) (w 0x303c3ce82cb0e86 0x93c3c041f18f36 0x4663ce81f10232 0x23cc35982b71931)))) (q (q (q (w 0x138c321872d0eea 0xfec19489270f02 0x1004203840914ea 0x2ee429081190d2e) (w 0x1d0c1ec81cb038a 0x1e743c682cb072e 0x1fda08cc79b181e 0x77c4eb41f19766)) (q (w 0x204c16642659182 0xb2c01d8265056a 0xee53b816d01da 0x1fdc09681d11849) (w 0xa060e888e284cf 0xee01d87f704ce 0xec3fb81d11661 0x29dc5328b4884cf))) (q (q (w 0xee132803b04ce 0x7dc4f982b51119 0x99401d84910efe 0x4427b87908077) (w 0x4ac33a81cd03ef 0x19e2132c77f0d9a 0x71c4b64267981e 0x7340f881c10553)) (q (w 0xec36984f30d7a 0x614106815a856f 0x323446e42b9859a 0xec51e878505bb) (w 0x1ae2176c10708ba 0xca635686a515f2 0x46c34488a50d21 0x321c1c183d90652))))) (q (q (q (q (w 0x3b42fc899d06e6 0x6540798a8f02da 0x10c44238107190a 0xca60838a8f088e) (w 0x46e34a811b0d61 0x46c194836d16a9 0x2674547845508b2 0x49c176411b820e)) (q (w 0x4401d8c290236 0x46c22e8a3d191a 0x73c342411b820e 0x19e2176c4cf10aa) (w 0x73c60788e3027a 0x4f622e82ed03be 0x7b414882331355 0x1cc43bc82431362))) (q (q (w 0x1fc43384329832a 0x18243108b6b0522 0xce64ff8728866f 0xf7c59b8257176d) (w 0xce448f85d3066e 0x73416681850466 0xca427980110382 0x3b40438195056a)) (q (w 0xbb409e80f302da 0xeaa09ec45d08a6 0x120c24e8743097a 0x5743a089d305d2) (w 0x8dc41a81a30152 0x7b410b891f0442 0x1ce409f8b6a84af 0x126c06c87808653)))) (q (q (q (w 0xe0462883c30906 0x2cdc3bf877105d2 0x182431b832907be 0x85412b85d30b9e) (w 0x240a10ac0f3042e 0xcf212bc417019a 0x199a19bc77f0fca 0xcdc185854f0ade)) (q (w 0x1cf449782e901d6 0xf7c1f18b370efe 0xbb410a801907b2 0x117c229846101e6) (w 0x85622e813d147a 0x1cf41c0825701d5 0x18144518a3d0ee2 0x2b141c082568617))) (q (q (w 0x1814451830b0eda 0x3cc17682150652 0x4f451e843108a6 0x2f4c3b6421588ba) (w 0x1bd40754257947a 0x85403f82570e7a 0x4f451e82ed102e 0x4f451e8b0d08ba)) (q (w 0x2f743b6413d88ba 0x117451e84cf0e7a 0x8463b807a842b 0xad44d880db15de) (w 0x1ee22e811b056e 0x3ac09f877f18d9 0x1ec51e84cf042a 0x117422f8461027a))))))) (q (q (q (q (q (q (w 0x4f609f8a6880f7 0x133c09e8b5b0e79 0xdb4184833c827b 0x4bc3368c87042b) (w 0x1d04353868b0ada 0x1ec09e8455190a 0x28c011811084af 0x1ac2088c04f00c6)) (q (w 0x32da098c6950262 0x4f46428131042a 0x95c09888470fb6 0x4c603d813d08aa) (w 0xdb418a895b0221 0x5b4088c847196e 0x85622c84550262 0x21c27380a91149))) (q (q (w 0x73441740a981a6 0x3cc0b682990a6a 0x1ac45638af70152 0x10c40ac81530d2a) (w 0x74c0b680ed00f6 0x44210ac2150262 0x4c40b682150ee6 0x44622c844708aa)) (q (w 0x19c4356812f0d21 0x654054866a842b 0x4bc0b680ed01e6 0x4bc33a8847131e) (w 0x85422c81310862 0x287a12bc07b088e 0x18cc03d86b1088e 0x12f432c42b784ae)))) (q (q (q (w 0x8ec16686b90aee 0x145452242ed8466 0xa4428886b907b2 0x173c30486371702) (w 0xa64176891f0ba6 0x65404386a503da 0x95c31982b701e6 0x854098816d01da)) (q (w 0x44603d84470222 0x446088824f10a9 0x3cc0ca80a90d81 0x267434f837316aa) (w 0x1ac36686830d92 0x10c422384590222 0x5b4076807b0236 0x13cc26340a98262))) (q (q (w 0x77c0e68c830223 0x46e098807b0152 0x77c0e681110f09 0x1ec054811b0262) (w 0x1a4c09786ae8223 0x2a40888bad0ce6 0xb408a407b80f6 0x4ec2ac80a995b2)) (q (w 0x4460ca8729019a 0x2a62ac80e70151 0x9dc62884d70f05 0x185c309859b0c72) (w 0x2a43b883810df2 0x65439481ed0222 0x5b4076843101e6 0x238445840a98d5e))))) (q (q (q (q (w 0x3d458b411184aa 0xb3415982af176e 0x2a404c81130222 0x4dc5ec40a980f6) (w 0x71c63240f598f2 0xb3415982af01ea 0x44638089d70152 0x3d4089c1d50d41)) (q (w 0x2a4088825b04aa 0x2a603d870113ae 0x6c4127807d03c9 0x44603d80a90226) (w 0x73c08dcc8118e5 0x44c0888011038e 0x2f62088c07b18be 0x44e57f8c79026a))) (q (q (w 0x54c10c8405107d 0x2a422a807b0226 0x56442241118222 0x44603d80a90222) (w 0x1ec08881571089 0xfd42e140a98152 0x2bdc57c80f30223 0x55c4148773158e)) (q (w 0x10c403e854702b2 0x15b40b680ed088e 0x1ec53d8633023e 0x2a403d8a7b00d6) (w 0x1f61c089f880f7 0x4843c281cd0ded 0x44e279839481db 0x1b4a076c0ed0d6e)))) (q (q (q (w 0xec46080ed0226 0x144a01dc0a900f6 0x17b431a82c504da 0x20cc312861b09aa) (w 0xe0460e89a505b2 0x39455e40ed87ba 0x1cc432486b68227 0xa440f689b88263)) (q (w 0x19ca0f2c3d90686 0x83c0ad421594be 0x72c0e2886f13aa 0x86647f8262841f) (w 0x2d7212bcbd10f0d 0x44a0b3c16703e6 0x98e0088c9d0ab6 0x44e2c185370225))) (q (q (w 0xf042eb84ef0485 0x9b616385e510ce 0x42159c517120d 0x25343a542b78cde) (w 0x10ec45442ed96fe 0xc5627787908617 0x7ee18a81fb0f25 0x5641328a2701e9)) (q (w 0x11943bf815702a6 0x124c24a857b056a 0xb9c2c1885f03f6 0x13e460d40f585ca) (w 0x54c0ab8bb90f3a 0x2084607426582b2 0x33406786cd0f22 0x3074312859b113e)))))) (q (q (q (q (q (w 0x14bc29a87971112 0x1c5435880f504ca 0x54c0ac816d056a 0xa1c0fd877f02ae) (w 0x10c424984950af6 0x33e395858310be 0x1e5c62780ed1111 0x1e3429785370a6a)) (q (w 0x55c0a9815909ea 0x7ec3bf87530dc6 0x3b4410822681db 0x54c57f81fb181e) (w 0x1dcc3c8815702b2 0x33c15d80f708a6 0x15ec0ab81590e56 0x217c2188493092a))) (q (q (w 0x14bc44040cf8b06 0x3b60ab815902a6 0x1d9427a85350f19 0x10c41438715104a) (w 0xaac358813910be 0x160c24984950af6 0x2b1c57f81fb0efe 0x55c0ac8153019e)) (q (w 0x2202067c0ed0f2e 0x5640a980cf0a6e 0x2ee2067c79102ae 0x14bc60140ed97f6) (w 0x3de18a879281eb 0x1d04155c1cf03ed 0x14dc3cc87d7189e 0x54c0ab815916ce)))) (q (q (q (w 0x124407b8509069e 0x7ec3bf87970926 0x33c07a8c030a6a 0x1ac45ee8c7881eb) (w 0x2bfc11387030282 0x1dfc07b8b670556 0x54c067889103f6 0x33e07a815902ae)) (q (w 0x14240a0836918f1 0x564132879d15fe 0x124c248815702a6 0x3d607a81fb0efe) (w 0x3d42978535019d 0x3d6405878c819f 0x89e11988d9189d 0x3b2132c3d90a7d))) (q (q (w 0x5745de40ed9016 0x2144253888912da 0x17943c68aab0cde 0x19d40a082c917f6) (w 0x2bfc067849103a2 0x1dfc0ab815902a6 0x85c113848f03f6 0x5640a98aff019e)) (q (w 0x3b438a422782ae 0x54c248848f044e 0x3b60fb815902ae 0x2f2c5b38bfb15a9) (w 0x17ac310847707b2 0x74433a81411506 0x124c2488509069e 0x7ec3bf8aff019e))))) (q (q (q (q (w 0x5640ab81531122 0x14220fdc0ed0e56 0x12440ab815303c2 0x7da0f0c1fb0926) (w 0x12442478bfb01ea 0x24c08b86cc81eb 0x1dcc1c08bcd00fe 0x5740dd82eb1142)) (q (w 0x2b5425384a51112 0x7b43c884f50f1a 0x33c247872b03ee 0x12440ab815902a6) (w 0x3b407a871503c2 0x8e41ee84fe819f 0x73c06780f681db 0x2672067c1f701ee))) (q (q (w 0x1fda07ac0cf1732 0xc8c1c840f78096 0x55e4cb839082a7 0x129c27785070da5) (w 0x14dc4b486d1090e 0x2cac02b8169118a 0x89464841599662 0x10720ddc96f0aa6)) (q (w 0x786067880d0fce 0x236a0fbc04b0699 0x7ee067841d00ae 0x1ddc35a882d11c5) (w 0xd3c07e8227981e 0x90411187a88557 0x25d43a387c50466 0x13cc1a382ab109a)))) (q (q (q (w 0x4404d816d00fe 0xe240208159079a 0x7ec1d183a5074e 0x26e01080290822) (w 0x8404d80fd0b5d 0xe9c0fb816d0052 0x26e1a681fb0746 0x308a0fbc0d70c21)) (q (w 0x2ca411341fb82da 0x236c1b28c0f0eee 0x28042d582871146 0x6c41a7894f008a) (w 0xc8c01381fb04ce 0xd2c18c837b0362 0x7ee03f81590136 0x2f7a0fbc1f70f7d))) (q (q (w 0xd941e9822389a6 0x6fc46282250f3a 0xcbc0fd80110066 0xf1c1e6809b0696) (w 0xb604d802d019e 0xf1c3ce81bb0305 0xd8c24383a5079a 0x12c1a587e506d2)) (q (w 0xd62016c0cf005a 0xd3204dc0cf0892 0xc8c61f809b01ee 0xc407e409b82da) (w 0x26c1c840fd804e 0x1dc40fb87288137 0x7ee01683908377 0x10447183dd0fa1)))))))) (q (q (q (q (q (q (q (w 0x236c1a687a51286 0xe841d18aa3181e 0xdec03f838d1272 0x10440ac80a10136) (w 0x7ec0ab86f30646 0x141c4a2402d805a 0x2a8c3b38c3d1016 0x4340208349090e)) (q (w 0x1fda04dc32300fe 0x26e0b6809b08fa 0x236c551876716e5 0x16c404d87f5090e) (w 0xf0c17b860b0a6e 0x24e416f83a10746 0x1fc0ab86f3071a 0x284175815906f6))) (q (q (w 0x1d1a04dc02d0796 0x26c1c84159825a 0xe42016c02d0796 0xb4052409b8796) (w 0x89650287ac83f7 0x89e1768b7f0e41 0x11d2155c991077d 0x297215ac673186e)) (q (w 0x236a0ddc1bb07ae 0xe241e5841d0822 0xaee19180cf03f6 0x2cac2438a2f1185) (w 0x28ba172c1fb005a 0x325441c42e7890e 0xbb6173817100ae 0x6ec58381f7170d)))) (q (q (q (w 0x5c656581708377 0x60c0ad8bc507fd 0x5c451681650386 0x7344604165819e) (w 0x2ddc0b881650376 0x12c1a683190062 0x22e41a782ed11ce 0xb41bd807f013e)) (q (w 0xe9c2438b4105ca 0xf1c1e58a350746 0x59615d81fb079a 0x2e4402b8c95037d) (w 0x7ec0b28ac90796 0xe8c4274165890e 0x27c06783590902 0x7ec1e38165005a))) (q (q (w 0xe8c1d0847c805b 0x5c60678165909e 0x120423f89650999 0x6ee06780a3102a) (w 0x5c40dd83c70901 0x27456b847a82e3 0x2744bf802d02e2 0x1bca0b8c02d02e2)) (q (w 0x6ee016809d02ae 0x5c20fdc65103cd 0x4520b2c0cf02ca 0xb404e805912ae) (w 0x1c8426e874a82e3 0x1a9c39e87450e8e 0x5c60b888da8577 0xb9623b887b0779))))) (q (q (q (q (w 0x2e92176c4c30721 0xe841d28b3713aa 0x5041a7892708ee 0x15428c4315819e) (w 0x13dc2eb83be8653 0xca418a861b10ce 0xaaa0abc15706f6 0xd3c1b48c69042a)) (q (w 0x59403f82ed06f6 0x6ec04e809702da 0xd3210ac02d02e2 0x275459b42ab82a6) (w 0xaac17582f705ca 0xe841d288c7069e 0x55c008838d05be 0x5941bd807f0282))) (q (q (w 0x1540b881bb012e 0x55e10a802d013a 0xd341a782eb05c9 0x1a2c1ef81530692) (w 0x85402d815718d2 0x5941bd807f00aa 0xb404e809702da 0x904301405b8376)) (q (w 0x2cd43c383bd02a7 0x249c1d083a513aa 0xdec03f83490b12 0x1cf402a81710376) (w 0x16c04b869302da 0x33c016809d02ca 0xb7c46388e282af 0x2741a083230716)))) (q (q (q (w 0x16e0b2802d00b6 0xd240ab836918d1 0x25c0b682eb00b6 0x594016805502e2) (w 0xb404e80550556 0x25e0ae8cae80b7 0x2b2a0abc8210021 0x16c05141659042)) (q (w 0xb402d816482e3 0x15401880331552 0x5c4016805b090e 0x59404c839082cb) (w 0xc1c0b2c323005a 0x5c60168055019e 0x1e9a0ddc05b1585 0x1c643d2872f1236))) (q (q (w 0x236c607863710e2 0x6ec17583c30c0a 0x3c243837b00fe 0x20841c683a100b6) (w 0x15742ac8583005a 0x25cc565417182e2 0x16c01681710796 0xbda02dc48702ca)) (q (w 0x1641a687b10796 0x59402d8b91005a 0x16e04d802d01ce 0x59402d80550699) (w 0x27bc3ce402d805a 0xfbc3f1405b805a 0x16a04dc0cf0792 0x16e02b809b039e)))))) (q (q (q (q (q (w 0xb44f7809f1722 0xc6a0b2c16d014a 0x33c01e8321073a 0xf4014809a807b) (w 0x2e43e783ef03c2 0x5941e480b50176 0x5b404f80a500b6 0x33c46f403d819e)) (q (w 0x2d60678a4e80b7 0xb6205cc0cf12f5 0x1ddc3ab86e718a6 0x59606782e88177) (w 0x211a0b8c0cf1089 0x33c3e741bb819e 0x906067844a842b 0x256a155c0cf109d))) (q (q (w 0x33c3ef42e5819e 0xbb606787e285d3 0x265217bc0cf12bd 0x33c0ad4315819e) (w 0xc6e0678a7082b7 0x299a194c0cf1439 0x33c3d74337819e 0xcf60678a6c8673)) (q (w 0x172219fc0cf14e9 0x33c5184341819e 0xd8e0678aac86bf 0xc1a1b6c0cf0819) (w 0x33c43a4307819e 0xdce06783c486df 0x249a1bac0cf1079 0x33c26f4379819e)))) (q (q (q (w 0xe2e06788868707 0x18b21cec0cf16e9 0x33c4b043a3819e 0xece06783d48763) (w 0x14b2123c0cf048d 0x33c0cc43bd819e 0xf16067884a8333 0x28a21e3c0cf12c9)) (q (w 0x33c14b43c9819e 0xf2e0678b8a852f 0xa7a06ec0cf01b9 0x33c5aa429f819e) (w 0xf4e06786ea879b 0x252a0d2c0cf0349 0x33c3f243d5819e 0xf8e0678a0887af))) (q (q (w 0x113a1ffc0cf14c5 0x33c4314409819e 0x103606784ba8817 0x14a21bbc0cf06ed) (w 0x33c429441d819e 0xcc60678330888f 0xd62225c0cf1621 0x33c5d44359819e)) (q (w 0x110e0678442889f 0xff2193c0cf064d 0x33c1b843fd819e 0x1156067867686e3) (w 0x203222bc0cf1309 0x33c3f64459819e 0x126067804888b7 0x18fa22ec0cf0aad))))) (q (q (q (q (w 0x33c409445f819e 0xae606782b888c3 0x83a231c0cf1165 0x73c47140cf819e) (w 0x11960438c7a841f 0x83e3c1820f178d 0x2ba238c1cf1791 0x120e19580ad152e)) (q (w 0xaa60e08a650551 0xe4a247cc1715b5 0xb544db44918126 0x73c150449385a6) (w 0x27bc0168910892b 0x12760e78c0e8937 0x12ee2e0831b0935 0x18ec36286090921))) (q (q (w 0x1d6c3a684930226 0x5dc03441138a5e 0x115a000c2d70002 0xf643a8894306ca) (w 0x2ef400085451896 0x182c43385d50c8a 0x98c36280931816 0x1d6c11c81130eba)) (q (w 0x161440d852f0e9a 0x127439b849709f6 0x2f0434640018362 0x1d44286829f0ac6) (w 0x10dc2f686370d52 0x2ac30586050876 0xb4416780931816 0x1b12034c2d305aa)))) (q (q (q (w 0x127439b8069056e 0x1d3c2ad875d0362 0x124a034c0010aba 0x12bc3ad823911ee) (w 0x126c5558ab507b2 0x156c3ae80690e9a 0x121c24e87370002 0x323c3624001981e)) (q (w 0x1824605807f0126 0xb540f685130c76 0x4607872305a6 0x1044e7874e80d3) (w 0xd6c197812d063e 0xb441fa82150ea2 0x44e24d82f505a6 0x1a3402081ed0bdd))) (q (q (w 0x1c8c034874d0226 0x98e24e87370002 0xbd4131837306c5 0x2040fb874f0936) (w 0x1a3409282d305a2 0x1c8c034874d0226 0x624e87370002 0x12ac346815d10b1)) (q (w 0x1fc04c836501d6 0x116c4be81d10a0e 0x14d417a80010d8a 0x1cdc60780690e9a) (w 0x2fe2000c757093a 0x9ea034c2d305a2 0xb2439b40eb87b2 0xeec30585ed039e))))))) (q (q (q (q (w 0x44e16982cf07ba 0x1d54131c4f50ead 0x1bc2000c00104f7 0x126a16bc75909e6) (w 0xb3c619431f87e6 0x13bc3ab432f85a6 0x1b12000c0010eb2 0xb44034841b0c02)) (q (w 0x115c23d406985a6 0x106e607875686e7 0x106c02c86d91189 0x98c3aa80010e16) (w 0x2afc43782d684c7 0xf7c3ad868d04a6 0xeec197807f07b2 0xb4c167874d0726))) (q (q (w 0x2a92167c0010e16 0x6c420d42d7851a 0x18dc5408b82865f 0xb3c08986050466) (w 0x12dc564875b0e9a 0x121c40584ef0eb2 0x1b1409682d305aa 0x1d440b6873704c6)) (q (w 0x9ec19786f102d2 0x44e3ab80010e16 0x182417a80eb1285 0x269c31d87590862) (w 0x316428b849309de 0x1d5c243874f0eba 0xb541688967112a 0x14dc3ad811305a6)))) (q (q (q (w 0x9ec20d80010e16 0x12bc132894281d7 0x121c277880b0eb2 0x19542b484310eae) (w 0x124c14786350c8a 0x44c0b687370a2e 0x98e000870b0836 0x18ec30a805700d1)) (q (w 0x1a620d85590e9e 0x24ec134829f12b9 0x14540f485811706 0x2cb4034850d0a26) (w 0x295c3b381bb128a 0x1614131875d090e 0x14dc0b480eb0e46 0xb4c16a875b04f6))) (q (q (w 0x1c2c20d811302da 0x13bc3ac40698002 0x14cc3ab848715be 0x4385841b02d2) (w 0x1b0a000c27b00d2 0x1984345866d0246 0x14cc128893280d3 0x44e220859481d7)) (w 0x60a0ddc2f50fa9 0x42131c49b07f6 0x2658dda 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,163425616602537183590800834566),(4,126456119107681),(7,14362787926),(8,1425454),(10,9335174032858675609781),(12,12214255649),(22,1728663),(28,13960323217),(29,1139532212364083233),(30,106113476567191),(31,596748156035889490339682189454),(35,19948973277228446670512134),(36,15101255837),(38,2398346977999168208922),(45,1013428677374443677),(46,123707273224246),(47,1116995523670524024),(50,2028471240184721324206693776793606),(52,864778000075456545),(53,1013431425616298014),(54,247616118444883924500303011846),(55,76473708756653132450529452),(61,9335065932719830827041),(62,3394610785512998518806),(66,1121523315305160857),(68,14351864157160289329175),(70,13624402065),(75,93468018196519),(77,977399326908276878),(84,1139532212229767201),(85,27808651550416138681237526),(88,132506252132406),(89,15100985398),(90,106115557032093),(91,139104395567159),(92,123709487816849),(93,623987670168169819959817068576),(97,2398342472198974054426),(103,1121528813870317743),(108,136904701657289),(110,1139516821147476125),(117,1121498574078992553),(118,36574175444400187866800160),(121,14362001441),(122,68009752117678750123032609),(123,1008911880251629601),(124,8265006138415385100321),(126,120959903441044),(128,36574286156377732552253472),(133,37781108803955435071840270),(135,26297162157915291007500302),(136,123709487784081),(137,37783396411920545747304477),(140,139104932905062),(141,131953476337832),(152,4868238865723254535751849076211744),(157,8265123215508995792923),(158,1008911880117485601),(162,32040223802814887383883816),(163,1562782060006268954),(164,8855446083206707806350),(165,15436791963),(166,1000285777286429109445917474850),(167,9150566931048664883227),(168,131954281717904),(169,1544801197003898905),(171,10671570990),(172,8855301908088200896543),(173,12081004712),(176,10847144907794660253702),(178,14228750536),(179,1121523313157791913),(182,1581239),(183,1116995523670302840),(184,16980385945),(188,2129900615736198756450881027457048),(191,9335174030106943537182),(193,1117024664487215319),(197,127005874454574),(198,15637545097),(199,9335183041708808675494),(200,9150422796064212107291),(201,262472910368757925716926251039),(202,16980123835),(204,1139513522344231066),(206,9187564044322805768351),(208,1414190210337841178),(209,1116998272919207993),(210,12080996520),(211,9187586568370605498539),(214,1121528813870252205),(215,9335178535360402260172),(220,623996741207381471445099364500),(221,74962477695182193261486295),(235,16174653486),(236,106114952863791),(238,12987070831177367224352),(240,132505581289670),(241,539799892430658717296101875744),(242,65590940738811861810855958),(248,1008905832937685025),(249,1121499123901980838),(251,27506087995559712257204246),(253,609139041961971467453069623440),(256,114859759342597481028821024),(258,126035128862779262621941786),(261,9150593972439249518625),(263,15033966688),(266,119311441690777),(268,616568497062355377069305020568),(269,1396148323836420134),(273,136354878718135),(274,9298276029016866521177),(275,1135012671697158205),(277,1139531116678127770),(278,132504439890062),(279,139102919508173),(286,4612231004014038671389),(287,1441218405574451232),(288,139103053766856),(289,8855446079355061403737),(290,13959946390),(291,9335137995266167873751),(293,963870386419859479),(294,1139513522277163178),(295,16980517089),(299,9298276029017134923869),(302,1121523315976298665),(304,37783396371375504717447200),(305,1080990919330291865),(306,1040432131183132718),(307,11678122000),(310,39881383663182973366626046095695020054),(313,94905288935630121780789279),(314,139103322177693),(320,132506184720480),(328,1540281106246066198),(331,123709890822301),(332,139103657795805),(335,132506251927705),(336,1121528813870129326),(340,7121231429258632699934),(341,15101231313),(345,1693481561385541688),(346,871585958248666644077842006032),(347,12550660142),(348,106115489955989),(349,5111761499046008215265495122182176),(350,1117016417009008792),(351,1135012671898673308),(353,16107651130),(357,139104932995265),(363,11584848044704326213661),(364,17614339990117884059277381985326350368),(365,27506309415020548453507086),(366,8265010626621581697057),(368,11807033205447031865376),(370,123709622509772),(371,132506655056054),(372,74962477695182193261347014),(374,119311240315022),(377,15436283928),(379,136904298930380),(380,70426090750056705800208439),(382,1540281106246066246),(386,127243279833567804797796360),(387,1126020316923117710),(389,12765709898994048802842),(392,1908937),(394,123709622419609),(395,8855301933380123099169),(397,136903762043084),(398,596758433233301089616807788576),(399,136904701649111),(402,36574286124867380446691360),(403,136905372737756),(404,76473782584190413452181704),(408,123709890887822),(409,76171477306276165937881288),(411,132506252443863),(412,14832836817),(413,1121531562716274869),(414,121510733349021),(415,136903761952921),(416,136904298930385),(417,14564114486),(424,64470093344386203849763575853694058513),(426,972877035583225992),(428,15101296793),(431,139103053611165),(432,1117025214377279656),(433,120411087585478),(437,9335174030110903509197),(438,127008022642830),(439,1139531116342493384),(440,1121528813467705501),(441,1139537714419007696),(442,123709890978001),(443,596755109130392847712362135585),(444,16174973137),(447,1878034033922203674),(449,121510599155912),(450,1139531116342124698),(451,194620672491619),(453,12953485487),(458,12953198638),(459,139104932995288),(460,503638508511075218679651362702857299361826),(462,842273747646120104),(465,136904298963101),(469,1121523866068074662),(471,9261369030620590309532),(472,123705595469969),(473,1085494518890602715),(478,9335169526511208865992),(482,9335038907827155951770),(483,123709890977992),(484,139103322169548),(485,1139544860841803964),(486,123709488234700),(489,15100747921),(490,8154379716068944035988),(491,14228791441),(497,1085470326815875247),(500,1414215499172503607),(501,1085491219214344345),(510,123709756219537),(511,1121515617918369943),(516,9335174030109829595328),(517,75264524637605818181222600),(518,1085495068377948360),(519,9150598488137800417432),(520,13557612719),(521,9150593986187641815192),(524,37782289503680687360966685),(526,16174710959),(527,14832787611),(530,8117553798412569755802),(537,117269494288334069109948482),(542,9335169526511208890573),(543,123315045737123898500644930),(545,136905372737755),(547,123706803429521),(549,123709018407069),(550,8080633257327412322444),(551,132506252435609),(554,120410617741469),(556,16174997705),(558,15101264029),(559,16711950493),(560,106115288629401),(561,15637840044),(562,11437526309087280939033),(563,1135030266232520860),(564,12987016787981636984849),(565,1135028616763613340),(567,16926990841650492131713038),(568,123158255755360),(577,25577393817150391245302906748612852972202871668742),(578,1621353595046060072),(579,227),(581,206716307021912),(583,6457072080305736917022),(586,136905372786881),(589,15503917271),(590,16174817387),(596,12214255663),(597,1108013067185873062),(598,1581201),(600,16118735366069781337302544433209884686),(602,13282160193960348811304),(604,1135039612752502985),(605,136905372786903),(609,14698545311),(610,1117020816129401000),(612,27506272444983853027999766),(613,74962477695182193261084838),(616,126035128903319903525101618),(624,3914950763908924189811467533164577),(630,1135039612819579088),(638,26296350451649646831067162),(639,36574175444400737622622240),(640,292764214899236889),(653,963853891262038105),(659,8486367044206531452959),(680,16913318012),(690,36573585121568231732281373),(697,12215238710),(698,1116950988214444119),(707,1751936541212688390),(708,126458200146062),(709,12765583798203610259485),(710,14315123789751604543522),(711,1823994135250616326),(712,1842008533760098310),(715,37783396411922746716913696),(716,3514655),(717,3547451),(718,1860019085455581206),(719,8855256894083166822423),(722,3514649),(723,3547417),(724,3383583),(727,864778000343892001),(728,3547423),(729,11745353885),(730,2398342459004633096206),(731,96723363592976877230686238),(732,9261387053816065310918),(733,11745444006),(734,14352026281799475060742),(738,1139540460647653546),(739,3383599),(741,104878779373510317423648799),(742,1445687919737495574),(744,3449143),(746,3547447),(747,1008923974476578905),(748,3383611),(749,3416379),(750,35062206468091818094813210),(752,13872496542762679066649),(753,9187564042676491477209),(758,3547457),(759,2398324455051618361358),(761,15975290227836303171598),(762,14942313105852063088706),(763,9150693078025170075814),(764,1013393482733314071),(765,9298244508217119260839),(766,15101173958),(767,1121502422637977753),(771,29319845736440270485192726),(775,3383643),(780,117570471193471488694116358),(784,3514721),(785,76171514222277364228300984),(787,4464634533428104454169),(788,11806208973589243494429),(791,9298280537012527620276),(794,3383667),(795,3416435),(800,132506252443793),(804,29319808829438023770046493),(805,27506272462998250329464861),(808,1107987775196881065),(809,9187586552977241342133),(811,1139534413333717165),(812,1121530463204991160),(813,702640713820807199),(816,711652313672458273),(818,37783211917457661534396445),(819,16779255991),(823,12550791327),(830,9150449851753615007760),(831,916151800548384049512738865168),(832,8855301948774091194429),(839,29319808824933322819051542),(846,9150373276264687738911),(853,135801901277343),(867,27808651527870649867649046),(879,213862125977699),(887,11208351790),(889,14362820694),(893,36573363742594709521121305),(894,1040451375254397078),(896,1008911880117420065),(897,563003285641371677),(898,29319808829440772549115933),(902,131953677688999),(914,9150593984536695742522),(924,103371201321342811081539606),(943,8855148809891133005857),(944,1080964527628304526),(945,1139547611366039761),(947,1040455771220271273),(949,8043645194137707954209),(951,8855419042361449373723),(974,1966310),(975,16644882552),(976,1139540462862287027),(984,13557637262),(986,2629919),(987,37222805922695227471906260298668179487),(988,1425511),(990,19647258389713345988214801),(991,10551947470165694996502),(992,112713499271313),(993,238048629948448),(994,2398328948755641057294),(995,3449209),(996,3088705),(997,103371201177208931308200006),(998,8264979067335235330075),(1000,26599578134303431016497166),(1001,1116992773347090489),(1003,36574286124865180886564896),(1004,29319698112917294823981070),(1005,702645114417717281),(1006,124825907809688310046449686),(1008,1121523862846480534),(1012,86441553801713007995387935),(1013,708131022280062442320593084447),(1017,10551947470165694996494),(1018,16175030417),(1019,1008911880251637793),(1020,896295497529737232),(1021,123708346867854),(1022,16175145131),(1023,11437526296992653131814),(1024,1135039612819472588),(1025,9150593986731289845789),(1026,1108003719860527254),(1027,10551974489564368805902),(1028,2629947),(1029,1044962122311065775),(1031,16778977463),(1032,96217939026070),(1036,16175079640),(1038,118208171557017),(1039,118208171548814),(1040,11745353882),(1041,1932094273827299398),(1042,299610809352780439751368302624),(1043,9150449853955188408377),(1048,1008911871862104089),(1049,29319845736440270149992480),(1051,2580767),(1053,37783211917454912755327005),(1056,127008023118026),(1057,1116992771535577142),(1060,15436611648),(1062,123709487775768),(1064,3383607),(1066,16107372568),(1067,11843201539279130247199),(1069,1292580927314640918),(1070,2810167),(1072,3449175),(1074,26599578080260235488083990),(1075,3383639),(1076,1012721393541574235948188950542),(1077,26296202859679909463449626),(1078,1292563332980850710),(1079,1121528813870317752),(1080,9298280541963484332243),(1081,1544767111539646486),(1083,1396148323769171990),(1084,9150593984536427307062),(1086,3416445),(1087,9150593972441799458873),(1089,1532063),(1090,1013409981985161270),(1093,14315123807345938333762),(1097,123708816728209),(1098,16980558011),(1099,63144820787425168969048615455581233184),(1100,96217939001494),(1101,127008022847647),(1102,50478224155869445255217178),(1103,1414163272303042586),(1104,16980558043),(1105,3416411),(1107,1302685),(1108,1558296054712688666),(1109,1135030815182258288),(1110,1135013217291862062),(1111,123709823778905),(1114,26599578080275080573018137),(1115,123708816875679),(1116,1704134),(1117,16644964472),(1118,9076843046387410395305),(1119,4464503917492159569945),(1120,1008911880251736097),(1121,16107421726),(1122,1040432130981970062),(1123,963884682889846959),(1124,1134992872366907451),(1125,14698143894),(1126,9261130318940826394688),(1127,12482723887),(1128,12483674170),(1129,1121515066753458342),(1130,37781108803954885181751310),(1131,1966183),(1133,1966254),(1134,1425521),(1136,15033172015),(1137,15033811040),(1138,1135030266030686301),(1139,1080987070167130256),(1140,131956832206944),(1141,1711436585998450748),(1142,37783211994006760236449824),(1143,37783211921949166198521888),(1144,309520072027714081350872203293),(1146,3039543),(1148,86745666869564125003120662),(1149,132506789167246),(1150,9335178524913632428186),(1156,1693419986251063352),(1157,86445058993852977741291542),(1158,1135043456143368222),(1159,6789158507985220305040),(1160,127008090284182),(1161,1116998267818156087),(1162,120407194837134),(1163,11843201539279130345503),(1164,1666400589724663858),(1166,9335043413625940902090),(1167,1396148323836420118),(1168,37781330205429911982964758),(1170,1126002723327918234),(1172,1441218405574565920),(1173,96216797241383),(1174,9150449851754554531870),(1178,15436529718),(1179,96218408771726),(1182,8043645194136902647841),(1183,72846082531392026856136735),(1185,132506252443864),(1186,74962256293718160435437736),(1188,127008023068814),(1192,114362766712991),(1193,132505581207753),(1194,849264650346164774728439889952),(1195,117660026527899),(1201,9298280544712934490313),(1203,16510574779),(1204,1704107),(1205,13872496542762007986201),(1208,1121531561642565801),(1209,111063963394207),(1212,12953518253),(1214,114362498277535),(1215,14564376787),(1216,138554975666362),(1217,1121523315976364201),(1219,29319808829440772280672285),(1220,10551929440923711389721),(1221,1108012515953549478),(1222,16926990841650492131688462),(1225,29319698144468883111936022),(1227,14698594491),(1228,356554237623604547965805649945),(1229,10551974491763392094230),(1230,711654513233231905),(1231,127008023134358),(1232,96218677321870),(1233,1704091),(1234,29319845736440270149648410),(1236,3911052058432072990726),(1238,16926990841650492131721238),(1239,26599578080272879938953242),(1240,139101174431901),(1241,26297162157928485549760526),(1242,9150593986729276547159),(1245,819754099772031030),(1246,1035947225669828810),(1247,1121520017039089872),(1248,74962256293718160435380270),(1249,240188176272882659873069162527),(1250,10551929453568162258970),(1251,135252212523158),(1252,1622175),(1253,27506309415048039130251290),(1257,3615971714397513334806),(1258,1121530463808970968),(1259,1008893188419747873),(1260,5829873750960857423900),(1261,29319845722928921377816598),(1262,16107618358),(1264,120410617757883),(1265,11437373169657520209951),(1267,10551929453568162258958),(1268,8117553800061904306330),(1269,135254360268950),(1270,9187564043226314096814),(1274,27506309415035391927640086),(1275,4612231004015582208029),(1277,36573400654127492019470361),(1278,16779256039),(1280,2398346971400487747601),(1281,136902151200949),(1283,17833722122367609568706582),(1285,114362766712977),(1286,16779108535),(1287,1666395640714379335),(1288,13960265743),(1289,931024605758134528723592339478),(1290,1855549571292463129),(1291,1292599617871151129),(1292,16175079644),(1293,15436316700),(1296,12765709898994048819229),(1298,3039579),(1301,15436791894),(1302,126456388042927),(1303,1085494518957662390),(1305,963870386486968462),(1307,15237947404190225203287),(1309,10671595670),(1310,1008911880251703329),(1311,7017976193658078939297931868651526),(1312,15436824666),(1313,111612175573142),(1317,11585037204685372932122),(1318,15101296785),(1320,106115490029721),(1321,8855148809893817745441),(1322,14905428604010761609222),(1323,1108012517094400166),(1325,1126002723395027098),(1328,132506252296334),(1330,106115020071065),(1333,100615985504401),(1335,1107987775196807318),(1339,8892339555958011396129),(1340,4543710409148386094868209466605594),(1343,11806479192865622130720),(1345,1441220604597854240),(1346,1139547610493149365),(1347,9335178535359059812533),(1349,123708615418001),(1350,1135039612819472526),(1351,8264852999535111446559),(1352,12618117929805699014681),(1354,1035927981598785695),(1356,711654512695975969),(1357,12987052816778589241376),(1358,15436619951),(1359,86441553675610017862246425),(1360,14698143886),(1363,36574286124867380379582496),(1365,127558852821207),(1367,16443162803),(1368,1126023616599343309),(1369,8855378513267365576845),(1371,36573585103541737588310047),(1372,1035927981598662798),(1375,1040432681274695830),(1376,1171502),(1377,9076838540037124964526),(1380,127008761372838),(1381,1040455773166420142),(1382,9076834014446258339990),(1383,13651113082135461191735),(1385,12618009843414642122777),(1388,1126020317728817306),(1390,138554639982734),(1391,9187586566722344992934),(1394,16175079595),(1395,1884303),(1396,8597218683922435883150),(1398,126458401448087),(1401,916150590515489564037988368414),(1402,1777865),(1404,36573400654127493898756127),(1405,6936818044912748806298),(1407,864790096045736000),(1408,75869282744861207026852011),(1409,27808651527885493341773846),(1410,138004280434854),(1411,8265123232005697019962),(1413,75264709168100248393408679),(1415,123708615549073),(1417,9335151511560124850348),(1418,9261310487124505911467),(1420,1085466477988134942),(1421,8043483027159472398353),(1422,869298642468610095),(1425,126458200195272),(1426,10603585566),(1429,15436333086),(1430,9261351022820023091366),(1431,1562782060006227994),(1432,11678236702),(1433,9335174027362191507637),(1434,1117015863091470423),(1436,1108012517094187177),(1437,1558295504688332826),(1438,11611021358),(1439,8265127738903054368801),(1441,9076635854963142459558),(1442,7121294485151041167390),(1443,132506655138007),(1446,10551947467966604615705),(1451,3579082725450198769693),(1452,515043205641529215043431448602),(1455,5111721883150033760222099974701082),(1456,9150593972440189042721),(1457,11806461178467179749408),(1458,9150666030035837517881),(1460,66498779238556251163148428),(1462,96718677800160054364004384),(1463,131956428562528),(1464,8302025745498138820762),(1468,8043492068451037167649),(1473,1040432681274720431),(1474,9150666047630171045977),(1475,16107913306),(1478,98967590600810),(1479,1884207),(1480,1884334),(1481,111830250545357214578073655),(1482,15436562490),(1483,139105067204698),(1485,16643981359),(1486,1008893188151312417),(1487,3039519),(1488,67706967156870089911959585),(1491,127008761110697),(1493,14631157850),(1494,702645114417979425),(1495,16107700288),(1496,1130540411842781353),(1498,4543737650481146651058823999266847),(1499,1008905284121591904),(1502,11437373169657520111647),(1503,9150296712871999447073),(1505,96217939001489),(1508,16107962464),(1511,8486213926217247629345),(1515,8264929567876005888033),(1517,16107405340),(1518,10671595665),(1519,15436873824),(1520,1008911880251326497),(1521,1121530463808970936),(1522,9187586568371209437337),(1523,16175120577),(1524,105563720744993),(1526,14698274975),(1528,226503757856800),(1529,1130536013192208592),(1530,16174424110),(1531,16912449583),(1534,170978420654112),(1535,26296534905579585849786399),(1536,869289846375661716),(1538,12765583798204147130397),(1539,2398328948755641090062),(1540,8006323827735697784864),(1542,1441187618577784864),(1543,1425515),(1545,1884353),(1546,1126002722790916142),(1547,96217871818782),(1549,16174817326),(1550,12987052816778924843040),(1551,131951998918686),(1553,12885426223),(1555,37782510941183411803652118),(1557,1040432130646196270),(1558,103372308143962049745707030),(1560,9187586568370605432985),(1565,79167991570447),(1566,95667175546895),(1567,100615918420001),(1568,74357461270452229597413478),(1569,26296534905579585044480031),(1570,29319661151888348744564767),(1572,8265123235304366096417),(1574,136904298914000),(1577,1135026959979126877),(1579,8486367051903113371681),(1580,1040455772025577647),(1581,5111706994017462670648486566035478),(1583,139101174407321),(1584,131956831944768),(1585,131956428505135),(1587,104577839258251313914986555),(1588,1008911879848984609),(1589,127008761372711),(1592,1966127),(1593,1080962878159519856),(1594,1008885488482263073),(1596,810742502202146832),(1598,1950127362490720288),(1599,8523229028602338467990),(1602,864778000343957537),(1604,16643981425),(1606,8265010635967833505825),(1611,123709488234649),(1613,1121528813870391469),(1614,139103724593335),(1615,10200932376),(1616,1008889889145757720),(1617,8855446047466539458593),(1620,26296313544650700127199258),(1621,1400667868462891030),(1622,16174620718),(1623,93469629595694),(1625,7084369463005371957271),(1626,1044962122311065646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2512264 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4743c283fd0cf5 0x1adc3698a530242 0x9ee10182cc84d3 0xb3e4cd883705ad) (w 0xa5a168c5cd0c51 0x8dc3e142d3880a 0xb5e11b82d085ab 0xcbe5b187b513cd)) (q (w 0xb4e22e82d306b1 0x281a1c9c637159d 0x163a1efc7310ede 0x42c843fd8002) (w 0x106e0008868880b 0x222a22bc0010be9 0x42c3445b8002 0xb6600082d88923))) (q (q (w 0x22221fc001087d 0x430c40898002 0x19600080648927 0xa023c001008d) (w 0x41a840038002 0x10ce000843286a3 0x1bca000c0010905 0x41c547448384d6)) (q (w 0x13362978ade898f 0x12aa267c55911f9 0x41c61f44ab8a6a 0x1026165840889a7) (w 0xc9a26ec16d1465 0x131c3db437186e2 0xdde1bb88c0898f 0x98a26fc6fd0935)))) (q (q (q (w 0xb421744e7890e 0x13a619180e71196 0x1d12275c2f11171 0x13ee36886790f7a) (w 0x143602b88fb1015 0x1446191848711a2 0x1466191850d181d 0x175c3d2825310dd)) (q (w 0x188423b83d907ba 0xd3c3798a830bd6 0xd244a48c750f06 0x14760b6874514c2) (w 0xd4413783b90a25 0xe1c0ae8783036a 0x1a643158a6f053e 0x244041841b0926))) (q (q (w 0x1ef43c786e70de6 0x280403f85b50d6a 0x18d42e385a9051e 0x1d140948a830bca) (w 0xe240f041b582da 0x1fc0da82f5133e 0x10402a86d11402 0x1e9c3a2828f0a3a)) (q (w 0x125c3fa816d0a32 0x121c28680110a6e 0x1fd413385110646 0x6d619184870a1a) (w 0x126c0f083a106c5 0x265c0da41e185ea 0x2b9c2c441b583c2 0x16ba0f0c323076e))))) (q (q (q (q (w 0x2b9a133c7f7127e 0x11045ab426f836a 0x21242a88a1b17be 0xde41c48455172a) (w 0x5b45308349069e 0x6d40f086f312a6 0xa120dac26f0646 0xcf40158283057e)) (q (w 0x3a42168953060e 0xc8c0da855d132e 0xbc3b0802b82da 0xac46d41b58052) (w 0x19ea0dac1b503c3 0x1d1c39886b70b6a 0x15c0088c1f09e6 0xac020804b00aa))) (q (q (w 0x65c0f3426f82da 0x23140b485f71306 0x5b40fd42bf82da 0x160c15f879c83f7) (w 0x236c2438323060e 0xafe0da826f0056 0x2b3219ec3230b11 0x20841ff4351805a)) (q (w 0x65c0ad8a6f11a6 0x1e744628169128a 0x1f040e483070b06 0x9bc24382bf03c2) (w 0x6d60158323036a 0x160c016870d14dd 0x15c3d8830708aa 0x6d4071802b0646)))) (q (q (q (w 0x7264028346836b 0xae01581b511b5 0x3a40f08057060d 0xae191802b0aba) (w 0x66429c802d138d 0xc8c4cb80e913c2 0xf140e441998056 0x14e4115802d0482)) (q (w 0xc8c56c842f085a 0xf3a0dac02b0ab2 0x904177834b061e 0xd4421341c9883e) (w 0xc8c29c89490392 0xa40cc802b0ab2 0x303c27d4199836a 0xa1c0d787f506ee))) (q (q (w 0x44274816d0afa 0xe9411780e3019a 0xac2ac8427123a 0x6660da83230332) (w 0xa40cc87b10481 0x6660158323036a 0x15c183880f12ad 0xc8c01585590332)) (q (w 0x16bc2238c848057 0xac55c41999182 0x6be02b83231292 0x212450d8b5717bd) (w 0x11542148431172a 0x1ec41bc81cf0712 0x6bc5168349069e 0x15c19189490056)))))) (q (q (q (q (q (w 0x15c19189490f3a 0xaac1c48428836b 0x15c1a487b1078e 0x6be0d781b50646) (w 0x160c2518937060d 0x15c0d785890822 0x7262c281b58646 0x786049885b1389)) (q (w 0x1b2a115c22f0651 0x1104477424190ca 0x1b5c34f890d0d96 0x902137c92d0d86) (w 0x13f44ee42419326 0xd5459a42bf8586 0xd0c1aa42ef87b2 0xbbc43289af0496))) (q (q (w 0x1fd40e2801d02b6 0xbac3d8826f057e 0x268405283230822 0xbc02b81bf02ba) (w 0x6bc0078559044e 0x39c0e48199019a 0x9be01580e901c6 0x90215fc2bf1185)) (q (w 0x33c1ec833f0496 0xd3c20882eb04de 0x66415f835b0b12 0x5742ac80e3044e) (w 0x39c0e4802f037e 0x6bc00780cd01d2 0xc8c02b83490056 0xc8c11382bf14c2)))) (q (q (q (w 0x39c07480e3019a 0xac0d7800f0ab2 0x15c0e481bf02ba 0x21b40844241805e) (w 0xb0c46189dd03da 0x230c04989dc84df 0x9be007826f057f 0x9bc0f883591339)) (q (w 0x9040e781cd0716 0x72421181bf02ba 0xbc07180e901ce 0x6bc02b802b019a) (w 0xf1c5b882aa805f 0xc8c01783490f62 0x52421241c980ae 0x15c0a4c34911ce))) (q (q (w 0x73401781af0646 0x1c220e4c1cf0392 0x175416485b7177a 0x246436a42418bda) (w 0x1c94112809303da 0x18f41dd83c310f2 0x68a112c00f0c16 0x8941208233018e)) (q (w 0xb41d0889910e2 0x57422a807906f6 0x141c58a84a7007e 0x3c20882eb02b6) (w 0x15742ac81b50056 0x741a48379090e 0x1ec40d785890396 0x1fd40e48a61167e))))) (q (q (q (q (w 0x15c191802f060e 0x6ac01a402d838a 0x2684559403f832e 0xd602b803f006a) (w 0xaea03cc33913d1 0x3ec642822704da 0x154c1aa820d0496 0x4540528079034e)) (q (w 0x2c3c1eb80610a46 0x17dc25f846303ce 0xd401281b7094e 0xd3c20882eb007e) (w 0x15640da85890692 0xac0d7800f0aba 0xbc1918307090e 0x9601681c900ae))) (q (q (w 0x941918a6111b5 0xbe1918148805b 0xc1a01ac949171d 0xd4008403f8646) (w 0x279a01ac323004a 0x1b4433c812b187a 0x16c460788e30e32 0xcf403c8871044a)) (q (w 0xd4007802f071a 0x15742ac802506f6 0xc8c1a682eb0692 0xbe016802b007e) (w 0x1ad40f68c3d0215 0x1e9c38c872f0da2 0x11544eb8035981e 0x1564012802d005e)))) (q (q (q (w 0xfc19187b10aba 0x236a016c1150056 0xb6012802d0fea 0xb32017c0251721) (w 0x6c05a80fb017a 0xfe1c684548037 0x1e61e3837509d5 0x1e4214897f08f9)) (q (w 0x160c56c40798646 0x32412d816b1316 0xbc41a3801b061e 0x2e744eb844d007e) (w 0x294017807901ee 0x12c012802b0646 0x6e01680550042 0x9401584871595))) (q (q (w 0x860128011171e 0x111407a401b8036 0x26ca01fc44906ea 0x1c64368845506f6) (w 0xbc41758c0f006a 0x1574243802f1586 0x10401285830ab2 0x6c01680550096)) (q (w 0x2b640158021001e 0x275a00dc3230042 0x38c19187f514c2 0x8600d80e70052) (w 0x4401084f304d1 0x6c07380e3004a 0x39c0128b308043 0x7842b9402d8036))))))) (q (q (q (q (q (q (w 0x334012836f06f6 0x841a682eb0f62 0xbc4a4800f005a 0x6c01580290646) (w 0x236c3fa8034805b 0x3a40718025005a 0xac00d802101ce 0x7bc248845a8037)) (q (w 0x1202010c21d1212 0x284a015c47d06ea 0x1fc3e8402d8472 0x1e244728b56805f) (w 0x22b41a788ab0e96 0x39c0d884ef1346 0x36c35d80e50e6a 0xec434d404b8f4e))) (q (q (w 0xc5c09681250f0a 0x1e63a386d30ebe 0x29611b808107bd 0x16ac0fb85db1495) (w 0x24c4e28381017b 0x1e8c2438263001e 0x1bca063c1ed042e 0x1e72064c07f06da)) (q (w 0x29434d848704c6 0x7b43b7886b0de6 0x6842b540a58e62 0x10d403240e58526) (w 0x11cc23b8301000a 0x169431080af015a 0x11bc10e89ad0ba6 0x2032c081024e)))) (q (q (q (w 0x201c2398477000a 0x166431080af0212 0x604081270b4a 0xe7c03884910b41) (w 0x2bc056800700ce 0x82002c1fd024e 0x11dc005843505fe 0x16a4312880708e6)) (q (w 0x87c00285a30b4e 0x19342e985e10a8a 0x49c04080650002 0x229c5d6400187ce) (w 0x7343534005814e 0x14453813f0266 0x146468a3c800b 0x1ad2002c0a708da))) (q (q (w 0x303c0998021914e 0x1609380051662 0x75453281db09c1 0x1b4a032c46d173a) (w 0x31e2033c67b0256 0x4ac53281c1038e 0x13cc008846d173a 0xaa4453806500ce)) (q (w 0x19403384f30022 0x19e23688a7173a 0x19e2038c2eb13b5 0x73c60786b5026e) (w 0x13bc33c40a780ce 0x2f6a07ac0a70cf6 0x19c05380f5026e 0x1c0445387f680cf))))) (q (q (q (q (w 0x1b4a053c46d00ce 0x4b436040f582b2 0x4b43a541098e42 0x12bc555410b8dae) (w 0x121c42886450a8a 0x8ec04089ac824f 0x4ce63f8abe8257 0x4de3ff892b04ed)) (q (w 0x231409fc041180d 0x19445a181a50466 0x7b4095414982d2 0x227c4048b6282b3) (w 0x1cec06b872082d7 0x70c0e087f68343 0x29dc16e869a834f 0x2eb20d5c00508da))) (q (q (w 0x19a0d7c46d1942 0x6ac00281af17ba 0x6ae4268692800b 0x11c400881df18c5) (w 0x229c357812f0ce6 0x2a2a0d7c0050356 0xf32046c1af011a 0x19ec3fc83650bfa)) (q (w 0x13e402486b5025e 0x6c41db84f3181e 0x76c42084c4836b 0xfc41f9840d0706) (w 0x6de1b28819066e 0x6bc00281b50355 0x2ae4410408d811a 0x5b424d81ab80b2)))) (q (q (q (w 0xb920dac08d0022 0x440d781b5116e 0x1244ce408d811a 0x14238808d039a) (w 0x13e42558780835f 0xdc15c80fa836b 0x2e463141c3855a 0x6bc008800503be)) (q (w 0x6be0d788dc800b 0x140d781df14a5 0x1245ce4005811a 0x160468005133a) (w 0x23633d84ef0cb5 0x11ac0358bdb023a 0x1241fa847d00f6 0xfd423e803f000a))) (q (q (w 0x1408881b7000a 0x7340ec8010807f 0x1ec07081c280f7 0x7e40dc407b83a6) (w 0x4141fd83f906be 0x1cc01e8037018a 0x1ec0ec816d04aa 0x2c740e68011000a)) (q (w 0x1ada03dc1cd0022 0x13cc3c286d30242 0x4401f807b03be 0xfc5d0807b839a) (w 0x26c24d41af800a 0x2f5c487409b86da 0x1ec01e89d68373 0x2ed45a2403d807e)))))) (q (q (q (q (q (w 0x70e4eb82b104b6 0xfc03d81b90009 0x8c08241b9807a 0x6e40e1802381fe) (w 0xfc03d89d7000a 0x8c4eb4105835e 0x6d2011c03f00f6 0x2d40c081b5814e)) (q (w 0x8c0828011031a 0x2d601f807b13ae 0xf405a81c30181 0xfc03d80050046) (w 0x38c4eb4023835e 0xf546008460816b 0x14228803d016a 0x8c01f807b13ae))) (q (q (w 0xc341c783d08047 0x7205ac2df07f2 0x1ec00280b5030e 0x2eda00ec03d0046) (w 0x8e4eb81d500ca 0x2edc3c281a711b9 0x74060825b0046 0x1ec0d78005007a)) (q (w 0x7603d8067007e 0x6bc011c1db0045 0x56a01ec03f00f6 0x6d2032c1af12f2) (w 0x71c008818902fa 0x196032803f00f6 0x1e02033c07b00cd 0x19c3c284f10936)))) (q (q (q (w 0xfc0028065017e 0x207a00ec03d003a 0x7401ec81d0052 0x289448c4005800a) (w 0x4bc353401d882e 0x1e0201fc7db0cda 0x424394406598ae 0x321405c806880cf)) (q (w 0x2e4642407b947a 0x6140d240b5947a 0x13bc5f040b9837e 0x3062778078817f) (w 0x1c02071c10b0f11 0x26408b8005009e 0x126a082c005027a 0x2f74082410987b2))) (q (q (w 0x18c0c3801e8217 0x31a404c8a3a803f 0x18e082810b000a 0xf4002803f1099) (w 0x7a01fc063114e 0x12041f882e5066a 0xd9c088804f1516 0x3d200fc03f00c6)) (q (w 0x1424d806509e2 0x85424d806516de 0x28f43fb835d06d2 0x16ba01fc01f000a) (w 0xfc1b3806905a6 0x1fda01fc01f000a 0x13e0028069192e 0x42031c03f0901))))) (q (q (q (q (w 0x2fd403c409980a2 0xfc02784f109f2 0x1400f806300ca 0x143dc806480c7) (w 0x1e600f806307ea 0x1e45f081d10181 0x18c1fa803f009e 0x2f82031c01f000a)) (q (w 0x18c05a407989ea 0xfc00f8005009e 0x13e5df8748807f 0xfa031c07900c9) (w 0xfd407b40798936 0x3104002801f00f2 0x125c03c83ef07f2 0x7c03d803f0a6a))) (q (q (w 0xa8c07d4005800a 0x4a4496401f80e6 0x2f7435a403f8cfa 0x1d145f08c750272) (w 0x29c256807388da 0xabc629807080f3 0xc4208807f059a 0x1da42308b8d1542)) (q (w 0x15c04d81c1022e 0x1e8c1ab879d1042 0x1c60e384ad0cf2 0x1c6462f80b71719) (w 0x1da203dc1db02da 0x207c175807f0782 0x219c02a89c9022e 0x6c3bb81dd0c36)))) (q (q (q (w 0x236a02ac7a700f2 0x1ec02a407180e2 0x84c5c6405580e2 0x1c6166855312e2) (w 0x1ee5c781ab0021 0x14d429785750ed1 0xb340d48070816b 0x1da41ee87a504be)) (q (w 0x1ec1ec80b5007a 0x2b2a01ec16d00aa 0x121c0b684e7039e 0x17fc35a40559826) (w 0x1b1c1ee80d10f4a 0x1e40ca8c530c0e 0x1b440b687190126 0x1da43bb8381007a))) (q (q (w 0x26c435a407180aa 0x21ac62984390466 0x1cbc0f680d71606 0x1e43bb838100e2) (w 0x1c6402a87690126 0x6c01e86d102da 0x175c24d8a9c807b 0x1c640386d080ab)) (q (w 0x1ddc03c82cb18b5 0xf434c8087004a 0x1ee3d2816d0e32 0x2d64b980a31485) (w 0x9403c85610175 0x2ee3b4807b11ae 0xd4c4e986df0865 0x1cbc34781ed0c0e)))))))) (q (q (q (q (q (q (q (w 0x235c05d87a7032a 0x1e43c7807b0f46 0x1da404380250eee 0x5b438c803d0d32) (w 0x10cc24c85bc80f7 0x1514180800702f6 0x19140578465183a 0x219c2d385d50c36)) (q (w 0x21c54889930c16 0x261c00040078476 0x1c17580b50da2 0x1e3c373807b0476) (w 0x943bb81b100f2 0x1c6401e86990ed2 0x73c3d1400782da 0x1ee0e6867906ae))) (q (q (w 0x1c64020805900e1 0x1c601e869902da 0xbb41d483ad01f9 0x1e7424d82f51292) (w 0x18942d88071039e 0x1c03c807b08ee 0xc644a48a9c80f7 0x1b44337872f0b16)) (q (w 0x16c43078b4d00e2 0x10e423986250c36 0x1c6403c807b0d6a 0x1ddc01e869902da) (w 0x152003c007004a 0xf4236800707b2 0x236c1508b8e800f 0x1212012c0070022)))) (q (q (q (w 0xe6c0bd84570c62 0x17842a283010656 0x1914057847708e6 0xf9c11d85a30c36) (w 0x4403c878f0b3a 0x943d2823b000e 0x5b438c803d0d32 0x1e9c629859680ab)) (q (w 0x1ddc00086d101ba 0x8ec03c878f0dce 0x1e941f3816d0e32 0x1ad401e8699004a) (w 0x602a801b0e5e 0x1fc0408a3b0da1 0x5b438c86b50002 0x104a000c03d0d32))) (q (q (w 0x14d4488899f13d6 0x1c008846d171e 0x21c3b4807f004a 0x5b438c803d0d32) (w 0x87c635876880ab 0x189430d85d50fba 0x442398325171e 0x1541f3823b000e)) (q (w 0xf434c80250f4a 0x121c03c816d0e32 0x3bc078889e800f 0x173c2d285db015a) (w 0x1cba038c91f0ba6 0x11043d38071032a 0xf9c0008055000e 0x1a6401287a50476))))) (q (q (q (q (w 0x1e40b68719007a 0x72c24280108003 0x156c543400782e6 0x5dc24c84b4807b) (w 0x2e3401e872f0436 0x115c05b8631000e 0x145c17f832b0f4e 0x151448484770a2a)) (q (w 0x21443e386210a86 0x1e3c2f285e90bd6 0x1e427f87a30862 0xb82003c0010e8a) (w 0x1e4003853b042e 0x1c0c3b840078002 0xf6356873b0efa 0x1563f48b9f1725))) (q (q (w 0x1c639d81a10df5 0x1b0a03dc8730521 0x5b4059407180e2 0x283c17e407180e2) (w 0x10dc1c0851705b2 0x77430d863510ce 0x218401683be815b 0x1cd2016c7c70ba2)) (q (w 0x1c82057c727184e 0x27d4305870705aa 0x247a05ac0830522 0x1c3c393823717fa) (w 0x2d604180b50e76 0x1ca205dc15d043d 0x943c140af815e 0x5841fe85be804b)))) (q (q (q (w 0x3763e687708183 0x1b1a057c725015d 0xb461640ef81a2 0x3c6430873910c2) (w 0x121c07bc7671289 0x1e5421986c681f7 0xf6c049838101ae 0x120c43c89b507ba)) (q (w 0x416076877881fb 0x27d2085c09310ed 0x5ac05941118126 0x145c2ee412f851e) (w 0x7c40e0815a8273 0x2afa0b0c1cd038e 0x13bc3d341738172 0x122c3ca41778f56))) (q (q (w 0x5a4099817282f7 0x5f6146816a82e7 0x1c743d6828f113d 0xa7c34841818e92) (w 0x1cec083876b024a 0x61e147816a830b 0x31220c4c7a11705 0x1bca0c2c107030a)) (q (w 0x8cc2a241098212 0x219c1af86450312 0x1c942b282fd0d4a 0xbac59684af0de6) (w 0x28344058ac914ae 0x1ca4607816918b2 0x121c29b87330e5e 0x6361a788b88313)))))) (q (q (q (q (q (w 0xf6417a80d70fb2 0x8b461e41a78936 0x238c0d381af8082 0x23120d3c2f518b2) (w 0x4cc0a441b58ffa 0x6d4020810f00fe 0x3164405818b05d6 0x4ce24385370362)) (q (w 0x5261c080d70961 0x6bc4d482eb1395 0x22c04884350292 0x1b9c1ee89f5134a) (w 0x4cc4718c0f0f4a 0x35c0d386f30702 0x4ce12784870312 0xb220c4c29f1215))) (q (q (w 0x1ccc392802d0bd2 0x1a220d3c6f30126 0xb405a85ad0312 0x69c1b2837307b2) (w 0x209c51786f30126 0x4cc39087330e0e 0x24c05e40b5890e 0x1c743d287eb03da)) (q (w 0xe0406b87870e92 0x7b411c8a78817b 0xd2a0c4c87907ba 0xa2c0a641a796b2) (w 0x17b41fe82c7047e 0x69c1a78a9b0c4a 0x22c04881490082 0x27d438887130db6)))) (q (q (q (w 0x35c08381890222 0xf74088414d8702 0x534384873d0373 0x4441a140bd817a) (w 0x2f41b2837307b2 0x4cc05a82e70de6 0x2f629b8981016b 0x1a24352829f015d)) (q (w 0xe0431380931076 0x145c2438a2f0de6 0x1c8439987070e6a 0x322057c0bd016a) (w 0x1efc3f480c98082 0x6042ef85990fe6 0x21aa099c0d70e3a 0x4bc38f81ed0472))) (q (q (w 0x1d2a097c0d7029a 0x1bcc097870900aa 0x8e409387fe80ab 0x1042f9864e824f) (w 0x1a2c28b809b0a7e 0x57425781270e96 0x7b40ac8ac91556 0x126c1ec8343090e)) (q (w 0x2bc06b813300aa 0x6d202ac0b5017a 0x2eac243880b00ae 0x1f2429f405780aa) (w 0x145c28484af1506 0x2d663e865c815f 0xa3c05784db0ace 0xf6417c40af8a2e))))) (q (q (q (q (w 0x2f624d8ac91556 0x121c05e8bff0de5 0x7b439d877b0472 0x15439380570e1e) (w 0x15e14f82bc80ab 0xda4002812d0502 0x154269810704ce 0x1cf427b8072824f)) (q (w 0x1ce0e88011049e 0x150c29f80e502f1 0x191432a81eb0b36 0x22a451b801d0c2e) (w 0x20c439e843707ba 0x1b7400280f30702 0x27ea00ec5170e7e 0xa7c23f868b0862))) (q (q (w 0x1d24039874b003a 0x3cc09381a10e42 0x99c1b48185000a 0x1542698217020e) (w 0x238c18c8a0a803b 0x2d8406e85cb1676 0xda40c2824f00ce 0x7400c810704ce)) (q (w 0x154096800501e6 0x374147813880e7 0x41c0338b6101c6 0x376096800501e6) (w 0x13c344843115f1 0x1cc06e83d308fe 0x61400280f3024a 0x64083826706d2)))) (q (q (q (w 0x43a027c055003a 0xd241a3804105d6 0x1d242e58b3b0632 0xe0402781a10e42) (w 0x41c1338369030a 0x3cc00e80190126 0x1c9200ec055000a 0xb0a027c3d90936)) (q (w 0x3ec46d4055803a 0xf7424d86f280e7 0x3ec00840dd87b2 0x7403940e589e6) (w 0x1c6c5b280a480e7 0x1ca2052c073003a 0x13c399882709fe 0x16c404487be81f7))) (q (q (w 0x7b42c683990c7a 0x26b40648c06821f 0xa24087823510d6 0x35c24b804d0516) (w 0x1b7c07e40c983da 0x1bcc1c081110326 0x3f638e81ed0f0e 0x28fa087cc890149)) (q (w 0x10c04584350c1e 0x5244fa82d90c36 0x126c37988791536 0x19f436d834306ae) (w 0x35c24b823910fe 0x42427f404381f6 0x19a433980ed0213 0x24c2348710824f))))))) (q (q (q (q (q (q (w 0x1fc1b686f30312 0x1042d486210f7e 0xb2460385e50bd6 0x35c0838043024e) (w 0x1d4062404381f6 0x192403f83d70d46 0x21e41c089f5034e 0x21fc1a1809b0de6)) (q (w 0x35c11982390fa6 0xd0c03f8a06818b 0x1c42093c49b06da 0x1bcc0c4811109fe) (w 0x10c02880c5024e 0x4407d80d7021e 0x41c05284f309de 0x8e4084404380e6))) (q (q (w 0x1de43b8870f01da 0x1cc00e80430ef6 0x1e5427780c88087 0x31638e87330dd2) (w 0x31207dc5f91359 0x31639981330ac2 0x316062823913b9 0xd0c1fa81ed01f5)) (q (w 0x32a405940fb8936 0x35c06280fb0de6 0x1cc00e80a500aa 0x10e00e8b870086) (w 0x1dac49e83b10d21 0x1e1408380be80ab 0x1ce021801d025a 0x29618b83d30d35)))) (q (q (q (w 0x49400e810701ca 0x1a2205fc04300e6 0x19fa062c66b0762 0xfc0b8891f11ea) (w 0x7b400280f300d2 0xbc402d403f8032 0x1440d3834b07b2 0x13cc008803f06ce)) (q (w 0x2944ec80c501ae 0xe0405f80190126 0x4a4079801d020e 0x10c0028125023e) (w 0x494039805500e6 0xe4a01fc1070086 0x1fa443585ab0a7a 0x2eba021c6f30222))) (q (q (w 0x126a00ec01d007e 0x101421f403f8376 0x16e07b801080ab 0x10aa039c0930059) (w 0x1b9c02a40a5819a 0x8e405e40558f1e 0x7205fc49b0686 0x744607401d8036)) (q (w 0x2862062cbe10fee 0x3222072c4b9078e 0x1a207bcb650472 0x1e0a07dc2d3149a) (w 0x2e52084c77718ce 0x743cf410f803a 0x24d400e8009024f 0x4fa094c01d17be))))) (q (q (q (q (w 0x4ce06b812f8472 0x1c1f280890865 0x4cc1a4834f1386 0x1e3c0f68239135a) (w 0x512099c0d70dce 0x17643ff827702be 0x1d4081413990a2 0xd7c0b280270062)) (q (w 0x4cc03ac459077a 0x5ac14381590d32 0xc142f4410381ae 0xf9400b823f0966) (w 0x1fe404484330b1a 0xd3c1b482eb1386 0x1d40208349069a 0x1a5c3c586e5180e))) (q (q (w 0x5640dc810309ea 0xa1c0f68239135a 0xa3450d828b0512 0x5e52080d702d6) (w 0x1794044823f0b19 0x1e3c373879b0272 0x5ac145828903da 0x179411f407581ae)) (q (w 0x9dc04485d90b1a 0x13d426c878b0dca 0xa24145801700ea 0x6e40b589ad0de6) (w 0x8e45208b8f01ae 0x4a40f6801d024e 0x6c00e8bdf021e 0x21442ec8136802f)))) (q (q (q (w 0x7400b879c80eb 0x15200bc01d0aa2 0x354181808f09a2 0x98449088ef0bce) (w 0x8e45b681870202 0x145c004893503da 0x2e5400b828f024e 0x5e00e8bdf003a)) (q (w 0xefc520837b099d 0x20c43380cd01ae 0xf6450a8a171312 0x1bcc17982991286) (w 0x250c21e8247062a 0x745ca829906ca 0x742a88127002e 0x2ba02ac01d0f3a))) (q (q (w 0x2261b28083915e 0x20c21880b511d5 0x49c5ca828f06ca 0x1e7402a8017003a) (w 0x744244017803a 0xccc5304017802e 0x23a202ac36515ba 0x1943fb84f917ea)) (q (w 0x5c096801d020e 0x149c1e98bce80cb 0x74434d408f820e 0xf4c13340af80d2) (w 0x2bc3ce80b5820e 0x23c27884f90022 0x49400e810700ca 0x2fd41334065802e)))))) (q (q (q (q (q (w 0x1943a18c6109f2 0x5e083801d002e 0x258a032c51f02c9 0xd0c067408f87ee) (w 0x5d40a180c0815f 0x40623880108183 0x247c06a80c10441 0xfb462040c183da)) (q (w 0x40e29784970936 0x4c195845714a9 0x11dc239837d05f6 0x5d43e8817b0782) (w 0x1744430861b0216 0x26342d685a90f8e 0x4e0f6809313ce 0x11c2e9862108d1))) (q (q (w 0x882023c0d50182 0x2e005800d1956 0x16b428587c712d5 0x24c4f387d1131a) (w 0x5b44ee400d8476 0x1de40dc87a88183 0x23e402389c481ab 0x444020800b0dc2)) (q (w 0x2e0f680930026 0x2c4da83dd01f9 0x30406a84ef09e6 0x2e236816d0de6) (w 0x125c00584870305 0x2005c2c30036 0x2e00581cf181e 0x5b41a188190e21)))) (q (q (q (w 0xfac1e980348027 0x35c0958c9f02e2 0x1e943bb836503da 0x440b688e30e5e) (w 0x236c0098107181e 0x15a009c00b0036 0x27dc442403586ca 0x1c435183810d0e)) (q (w 0x1c3c24d805d0de6 0xd0c383871d0e22 0x10a023c16d0582 0x22ec06b818303da) (w 0x11c5c384870586 0x73c083801b0016 0x5740c7400b8026 0x17446398221002a))) (q (q (w 0xf7c2d682330382 0x31c34d8081153e 0x35c12e84ef03da 0x9416189dd0abe) (w 0x27f42978b87090e 0x2c0b6801b11b6 0x70400a815a8027 0x44443583d90466)) (q (w 0x7b412e80d70a5e 0x2e1c24389dd0abe 0x236c4fe801b02da 0x2c009831f0de6) (w 0x2e00584950586 0xac1e3834108fd 0x2c08381608027 0xd9c198401591b6))))) (q (q (q (q (w 0x10e0288025949a 0x19c4169811d17b5 0x512023c10716f2 0x5d40ff819f09ae) (w 0x166c48f889f04ee 0x274c30584890baa 0x24c1ec81e50522 0x640f6800501e6)) (q (w 0x2be434e405181ae 0x14423e845d0862 0x5b400c800501e6 0xb4c35240578362) (w 0x19ac091811d0d12 0x6c02b804680bb 0x5446d804300ba 0x117c58d40478016))) (q (q (w 0x97c31140578ce2 0x11f422e80a9133a 0x11c297805700a2 0x6c00a804300ba) (w 0x5b408388db0362 0x1e447140158016 0x73c0058047981e 0x93c0724051802a)) (q (w 0x1c606b807c80af 0x2de446a82d30d59 0xcc402080710efa 0x11fc1ec81df0862) (w 0x41c1b28819049e 0x7b400280f30126 0x2c02b816d0032 0x17202bc051002a)))) (q (q (q (w 0x54028805703be 0x1e43c1400b8016 0x60008782802b 0x13b2028c00b0f39) (w 0x93c23f840f0626 0x113c0db802b0886 0x12401a405786ca 0xd144de404986e2)) (q (w 0x206423f88b90662 0x2f9a02ec365036e 0x230a005c0510016 0x1460058001093a) (w 0x28a038c3dd0159 0x45c1c5894918be 0x208402980310356 0x1440b68001181e))) (q (q (w 0x187414a82048063 0x11d45c382c317b6 0x239406681cf069e 0x229c410804b1346) (w 0xc41078001181e 0x230a018c0510036 0x2544008400b8016 0xac201801280a3)) (q (w 0x11ec26084ec8027 0xae1b285e30816 0x42029c1630021 0x5a400840798336) (w 0x2a60de801080fb 0x4202cc0590021 0x231c00840ad832e 0x35649b80108183))))))))) (q (q (q (q (q (q (q (q (w 0x2b2a072c9a10021 0x2c6400840fd8362 0x42e44c8010820f 0x42087c97d0021) (w 0x1044008412395d2 0x49e0d889ec824b 0x42094c25d0021 0x674008412b8d56)) (q (w 0x4de45e80108267 0x4209cc9570021 0xf8c008413f9706 0x52660b8010828b) (w 0x420a6cbed0021 0x107400841598b76 0x58e59c801082bf 0x420b4ca950021))) (q (q (w 0x16cc0084175945a 0x5be0b7801082f3 0x4202fc05f0021 0x226c00840cf819e) (w 0x606580801082f7 0x420c2c8110021 0x2f0c0084187891e 0x63e0fd80108313)) (q (w 0x42025c04b0021 0x2e400841938332 0x65e45b80108173 0x42023c1b1008d) (w 0x5cc00840eb81d6 0x6660d881ae82e7 0x42057c0af0021 0x10c008416182c2)))) (q (q (q (w 0x4603a80108087 0x29a03ac00501e5 0x3ce0188101072a 0x19625e80650aa5) (w 0xc6018804701e5 0x1372025c04b02ad 0x65c02c83c902e2 0x3ce018800b18e2)) (q (w 0x5745c382eb0991 0x2724007819780fe 0x60c08b80d501ce 0x31c4243805902ae) (w 0x1e74161816d03da 0x4c2af400b8016 0x3cc005852f0b0a 0x1ad2005c0310f3a))) (q (q (w 0x1cbc3d287a7047a 0x15c27b80490eee 0xc40058c1b049e 0x4c24a805c8027) (w 0x2774005c0310016 0x5b4058401382da 0x2e018800b0026 0x4e03f80cd0215)) (q (w 0x5aa008c91f0022 0x1aec46482d10026 0xec23e40138472 0xcc423f403184ea) (w 0x15e1b280590077 0x17624684890a1d 0xbdc03488931909 0x42a018c031080e))))) (q (q (q (q (w 0x179403f85d907d2 0x2c61478a7f1242 0x50433580db0311 0x2c394872101f2) (w 0x39e1d180fa81b7 0x3ce17583190699 0x4341e184150082 0x186c2d888670c1e)) (q (w 0x20dc13940f98c4a 0x229c353410d8fd2 0x5ae48b82c48283 0x1dea0a6c14d0d85) (w 0x28c0c24105820a 0x41608287708147 0x37435c814f0185 0x192407686b88187))) (q (q (w 0x4141c080c30262 0x5f2061c217001e 0x30c3c386af0276 0x4165fa86608187) (w 0xe62098c85d043d 0x1942aa413b981a 0x19a032c52f067e 0xcfc618406781b6)) (q (w 0x21412c815a81b7 0x19a042c33f10de 0x39c5f440678016 0x39e073819282fb) (w 0x1e0a0c2c00b175d 0x30a076c4ef01da 0x230c161801b114e 0x121c0c1800b003a)))) (q (q (q (w 0x24545c340c38f3a 0x21c16b807b17b6 0x3c11c86990a36 0x28c5ed4189842e) (w 0x13bc34d859f05ae 0x16406181710312 0x22ec0c188c3001e 0x121c10b800b003a)) (q (w 0x7616181850f3a 0x16446185ef10a9 0x36413181030082 0x179409d40a3890e) (w 0x2144144828b0c6e 0x7b44f1816b0b9e 0x8bc0648b868187 0x28c461853b0ac2))) (q (q (w 0x61416181ed003a 0x13bc373878f0f3a 0x8dc03286988193 0x1b9c06182330192) (w 0x158424b84ef0f1e 0x74051800f0a76 0x1e740c282c303da 0x8aa032c8c3042e)) (q (w 0x31c12140c38ab2 0x30c5c3876f0222 0x1e141678bdb06be 0x36446182bf00ca) (w 0x74051800f090e 0x1e740c282c303da 0x34c0a34065842e 0x2f6c084828d0187)))))) (q (q (q (q (q (w 0x85c0078381114e 0x1a040618c04818f 0x229c161800b17b6 0xe0406384ef0f0a) (w 0x1942c28b970ab2 0x74051800f0a5e 0x1e740c282c303da 0x34c0264065842e)) (q (w 0x117c5cb8bdb051a 0x7429780650b0a 0x760c2879d0586 0x5c09680311791) (w 0x2722018c00b1186 0x45c06a801b032e 0x7b4018805902ae 0x61400e80750586))) (q (q (w 0x43400d8b86803b 0x230c00b80a3001e 0x740bb879d042e 0x2c5d782c303da) (w 0x19600d855e8063 0x2c407b80a393fa 0x5dc1618baf0062 0x743ce82170016)) (q (w 0x328c45380f48063 0x2ebc00a84ef0f0a 0x230c07380168187 0x352063c00b0186) (w 0x55c08b80cd113a 0xa3c0f680c700b2 0xc40bb82c3175e 0xe3200ec00b003a)))) (q (q (q (w 0x114c1c280ff074e 0x76638801c8063 0x45403f80bb01a9 0x1ad205dc059022e) (w 0x42a063c679026a 0x3a064c05901aa 0x5e404d86a70e0a 0x32cc03d40d380b2)) (q (w 0x34c0d180bd001e 0x212406e814d0e76 0x1b0c3a48721042e 0x1ee243800b002e) (w 0x2a84110885d0e71 0xf7403f80d502ba 0x1d402c8117022a 0x1c840f6807b000a))) (q (q (w 0x1cf400b86c30e92 0xbac45f40758016 0x2f41b2810f001e 0x5c40d1868b1092) (w 0x1c8400e8217090e 0x2c00b86c30e92 0x2c3a284f700ea 0x1ee178816480eb)) (q (w 0xe042b280f31065 0x3c00d8727160e 0x85c453809b0d4a 0x26e02c80670e52) (w 0x11cc453801b160d 0x3c043802d0c3e 0x13c04d868902f6 0x85c3948067172a))))) (q (q (q (q (w 0x5c360873300ea 0xb600e824f0016 0x1f2c23b82eb0319 0x17942f588670c42) (w 0x2fd43fb801b0592 0x2cac05f80dd001e 0x85c365892d0daa 0x7403a800b002e)) (q (w 0x4205ec02d090e 0x16411c81ed10a2 0x1e7c008c23917e2 0x34e05e802d00ea) (w 0x2f4016801100e9 0xa3459788a88023 0x1ae4401877b029e 0x3c079c8a70036))) (q (q (w 0x85c069801102f6 0x2f401681ed00ea 0x5e45fa87008023 0x7400580bd0022) (w 0x44127801c8023 0x2c00b8b248023 0x37c018402d8022 0x209416c82870eee)) (q (w 0x121c00380bf001e 0x1e9448986e7042e 0x188400384728063 0xc435a86290bd6) (w 0x1cbc48987a501ba 0x2e3c27b84f911c2 0xb400880750016 0x741278011008e)))) (q (q (q (w 0x86c1198be2800f 0xeac0ad815d0a42 0x12dc05b84870252 0x3c1fd86988023) (w 0x85c48f89e30102 0x2c4248bfd03da 0x46427a8397172a 0x322016c01d000e)) (q (w 0x86c48f815d00fe 0x2dc016817f17fa 0x2e545c7800b1092 0x5fa016c01d000e) (w 0x1ddc5c681110266 0xd6c1178cad0a12 0xfec19f800f09c6 0xf6401682370d32))) (q (q (w 0x4645ca84f5072e 0x85c0058849171e 0xb6003801d016e 0x1a24043813115a5) (w 0x208c34840318e52 0xc400888b50ba6 0x2ccc271831b001e 0x8cc12c83cb081a)) (q (w 0x27545f183d90612 0xbac0ad85210676 0x49c252813702ba 0x2dc10b84870756) (w 0x7400384b70a5e 0x862018c02d0023 0x12dc1b582f7010a 0x2c018802d0a5e))))))) (q (q (q (q (q (q (w 0x1c00e80b7042e 0x5427a8118805b 0xc9a00ac02d000e 0x1c00e80150532) (w 0x1c1278010800f 0x8e40584007803a 0x154400b879f1656 0x2e3c0058849000e)) (q (w 0x6c5204011972a 0x56147804d01ae 0xc6420c84c31481 0x11045ab834f00a2) (w 0x5459588a71436 0x15440058849172a 0x565ef8b8f000e 0x2f7c016cbf5014d))) (q (q (w 0x5600e8015008e 0xfcc4df8431112d 0x3c2f286550a62 0x85c139810d0bb2) (w 0x14401981688063 0xac52080311656 0x1c2a882170022 0x7b45c7800b1092)) (q (w 0x7400a8365172a 0x15c1338b2a8023 0x545c78bf50022 0x82a008c01d0016) (w 0x5605d823917ea 0x16ba015c2eb021d 0x2c00a4031853e 0x44c0a04015803a)))) (q (q (q (w 0x1d24361873d01ba 0x4400387210e96 0x2a42026c00b002e 0x1a244aa834f0056) (w 0x145c19287d7001e 0x13dc027817b0136 0x1ccc41387290d82 0x1c10b872f0e6a)) (q (w 0x13400580170022 0x1b5c45380128057 0xacc25340138f5a 0x227c138815d0322) (w 0x21442ec87c70436 0x4453f85e50bd2 0x7b4243800b002e 0x5ec496404f851e))) (q (q (w 0x4410b8535009e 0x1b2027c00b002e 0x2464476832d07c2 0x64428b88eb04c2) (w 0x227c138805d0286 0x176431a887d0436 0x17942f3809510a2 0x2c00b8a7f1242)) (q (w 0x3ca028c28f03da 0x3c028892d0472 0x1c10b8013009e 0x7b4026800b002e) (w 0x374130404f8056 0x23843d387a51226 0x134015804f09ee 0xae00880070016))))) (q (q (q (q (w 0x38a016c02d0e79 0x11c003800b0096 0x1365fa87f68097 0x4542e780cd06fd) (w 0xa3c062801500b2 0x11c033802d0096 0x56005801d0056 0x5c00e80570d81)) (q (w 0x1d2a015c0150016 0x2c00b80070026 0x1ac04440138056 0x4c02b86d50d86) (w 0x12e400580170056 0x740038011002a 0x7402b80148027 0x78c1e380828057))) (q (q (w 0x1d1400e80110972 0x1c3d3872f0016 0x1e9448983650896 0x12e4005801309ee) (w 0x740038011002a 0x41414f81928027 0x74015802d8d86 0x4c00a800b002e)) (q (w 0x103c1e980c68057 0x13dc3a283650896 0x12e400980050056 0x44003800b002a) (w 0x12dc2fd4013803a 0x4c0518010802b 0x121c2664007800e 0x1b5400486ca8023)))) (q (q (q (w 0x2c00b80070d7e 0x121c02d89dc8013 0x2772009c79d000e 0x1004065401d800e) (w 0xf5c129807700c2 0x25a405081a5031e 0x3ac0b98c2b015a 0x1f42438ac90a5e)) (q (w 0x4c3ce801d1582 0x1f406a81568027 0x1e740098059003a 0x140a581568027) (w 0xae0038934803b 0xe0432488a70d45 0x1c4443c801b0e1e 0x1afc1a1849b0de6))) (q (q (w 0x4c38380af002e 0x12e01580070016 0x250c1b984210abd 0x1614025836514c2) (w 0x5c35f80590256 0x2c0098343015e 0x592015c02b000e 0x12e047831b0ca6)) (q (w 0x13e00580171655 0x75c0918a8502b5 0xce00985890066 0x1461ad83210691) (w 0xce00980330812 0x13c01580eb1582 0xac027866700ca 0x16142b88942809f)))))) (q (q (q (q (q (w 0xd841148aed0a12 0x2b946568245195e 0x4c1118365021e 0x15e02780590056) (w 0x4c02b80550445 0x15e02780590056 0x3ac00d80330abd 0x13c02c80570cce)) (q (w 0x141c06040338056 0x32d4564804f94ae 0x1f429b8013090e 0xea015c02b0066) (w 0xb4004403386ca 0x5c0158013003a 0x13c65a40098016 0x2429b807d090e))) (q (q (w 0xac00c80050026 0x39c0314009800e 0xac004800b003a 0x7403e8010803b) (w 0xac00c80130012 0x465c78009800e 0x2c00b8b250011 0x1c6427b80088027)) (q (w 0x31c40044017800e 0x240058c22803b 0xb604e84de8057 0x1bcc16c84390041) (w 0x3740098497005a 0x1ddc3738011002e 0x2e6c00484f70036 0x8600488e10012)))) (q (q (q (w 0x2fda016c8cf0011 0x2445083b30106 0xac008853706ca 0x8400b801d005a) (w 0x1a640a982fc805b 0x22e417584f70eee 0xdcc1ec8b470de6 0xac016855f02e2)) (q (w 0x2400e83650b0a 0x4400b85370042 0x4f2004c0091736 0x86453870114d6) (w 0x161423f83c70abd 0x741b2824f0972 0x2400c85370042 0x1c00580110026))) (q (q (w 0xd2c01c807a800f 0x1d8c2c0400987ae 0x56c27281ad0352 0x12dc4c18a85081a) (w 0xe5c57a84870022 0x2e0038017003a 0x1c00b80650ccd 0x2e13580078016)) (q (w 0x4654c81210291 0x1a009c29b000d 0xa8c0034017854a 0x7607480068033) (w 0x1a010c0e1000d 0xa0c003402b84fe 0xe62ad8006805b 0x1a01dc285000d))))) (q (q (q (q (w 0x1574003404f84fa 0x16603c800680af 0x1a02dc29d000d 0xa9c003405d84f2) (w 0x18e466800680c3 0x1a032c895000d 0x3054003406795f6 0x1b61ce800680d7)) (q (w 0x1a037c06f000d 0x327400340759626 0x1e64b3800680ef 0x1a03dc5c5000d) (w 0x514003408183e6 0x21652d80068107 0x1a043c24d000d 0x5d400340898cae))) (q (q (w 0xe0058002811f 0x1a005c195000d 0x249400340959406 0x2760b780068137) (w 0x1a02fc05f000d 0x220c00340a1856e 0x1e00f80068147 0x1ac00fc0e502b5)) (q (w 0x14c040406b8136 0x26c0af405384a2 0x26ea057c057014f 0x7c0838aff025e) (w 0x1fda058ccad1836 0x88c04740b782c2 0x2f629980648177 0x4e402781230675)))) (q (q (q (w 0x2cf40ad806d00b2 0x1fdc02985330132 0x12a05fc16d000a 0x75c0ad824900a2) (w 0x2b0405e80530a66 0x148c06d85d68097 0x75c1bc883302b6 0x2b7459183190642)) (q (w 0x1e7402985330b12 0xe0405e8c53017e 0x23c05d87770ed2 0x92404040518036) (w 0x14c05680a902b6 0x12c560805080a7 0x14604780bb0f3a 0x144a025c04b0f39))) (q (q (w 0x80420a800309aa 0x18d443e808b0122 0x187407c85ed0c1e 0xe1c086250c36) (w 0xf641a789630181 0x1b9400181dd08ea 0x212427a8a2b086e 0x12c5958a410aa2)) (q (w 0x14cc0b6821700a2 0x2ec05f879d017a 0x2845ef801b011e 0x1460098a508097) (w 0x117416984790579 0x1a2045c00501f6 0x3132018cbf50062 0x13b2034c04b06ca)))))))) (q (q (q (q (q (q (w 0xd941938b230622 0x1bbc57682308123 0xe45f980551286 0x75c036803b0b06) (w 0x22e402c8cad06c2 0x1b60258365011e 0x23c02580bd0121 0x1e74036806980d2)) (q (w 0xac00b815a80db 0x152015c0390112 0x32b4036802b0052 0x23c025879d00b2) (w 0x1a4047879d0106 0x22c0c940298f3a 0x4c02d815a8057 0x21445de88c28027))) (q (q (w 0x2d8c11c800f0bca 0x132c0ae805f007e 0x640ad403f82c6 0x47c0c3401980c2) (w 0x2ebc01f801917b6 0xa1c0b189dd0026 0xec0278583090e 0x7d2009c02900b2)) (q (w 0x214009805d04f6 0x3c42d6403f80b2 0x27741978bae8097 0xa1c02ac0411186) (w 0xb602f802d00d6 0x277415f84c9170d 0x2416f82e905d6 0x7a40fa8ac102a2)))) (q (q (q (w 0x121c0148183001e 0x15c0b184cb02ba 0x60c007802d0b06 0xfc02c80130052) (w 0x26c0ad4013890e 0x30a016c039010e 0x4e009803f0056 0x215c162402b9836)) (q (w 0x306c018804c807f 0x16e1738028809b 0x1cec031843b01dd 0x17602b874b0d4e) (w 0xcbc01f8041012d 0xfe049805d0472 0x1c3c35188430cc9 0x15c01f87090e3e))) (q (q (w 0x2434478869e807f 0x1b0c49686c90dae 0x18401f805e80c3 0x306c02d800f0032) (w 0xec0278057050e 0x1640098cad005a 0xfe0eb815a8077 0xa02dc05b0025)) (q (w 0x21e438881dd086e 0x1d2c03189188007 0x214431b85e51252 0x18604982210b9e) (w 0xe36d8003001d 0x1c6438f870f0166 0x5640ae80610e12 0x18602f800f03d2))))) (q (q (q (q (w 0x1b5c57987c30c79 0x7a403086c3125a 0x24c02e4061801e 0x16c030405d8e12) (w 0xec01580af014e 0x1640098cad005a 0x2e12009c013009a 0x16b45d7807301da)) (q (w 0xae00789dd138a 0xd0c049804b1389 0x1494155837307b2 0x60c007802b00ea) (w 0xc2a015c8c3090e 0x16ac0bb8b871146 0x230c4ee802d938a 0x22a44da403b97b6))) (q (q (w 0x16ac2d680f11146 0x1c22025c9c50126 0x1c6438f870f0006 0xe00788e50096) (w 0x7a025c01d0025 0x2c043801700aa 0x121c0c1800f00be 0x60c007803b050e)) (q (w 0xac0374017890e 0x5c02f800b010e 0x33402c804b0042 0x8401d80290026) (w 0x3340148183001e 0x5e02584870026 0x2c403d85051345 0x2a9a015c0cd010e)))) (q (q (q (w 0x2394365890d125a 0x268a001c00f0006 0x28bc010800306ca 0x17c00e802b1836) (w 0x16400b8013019a 0x232001c4870052 0x230c080811d0086 0xc0108bdb0022)) (q (w 0x845f440118026 0x4600180130022 0x42009c0310fed 0x2702001c003009a) (w 0xa40018487174e 0x141c281831c8023 0x121c3e284a7121a 0x4fc009807f0466))) (q (q (w 0x10404e8bf504ca 0x5b402c8c2b0106 0x44032807d0316 0xe01480030a6e) (w 0x465ed80d10059 0x27f2009c03913f9 0xa4001801780ae 0x137c131809e803b)) (q (w 0x19c0d4811a8057 0x121c001852f02c6 0x2da2016c02900b2 0x49417680270706) (w 0x80c32c85530942 0x58c00c804f155e 0x32bc24380d90a5e 0x30241da40199582)))))) (q (q (q (q (w 0x9e1438211098e 0xf641a180110079 0x9c0278207076a 0x119c47288c300ba) (w 0x2c2a008c523001e 0x36c00887fb05ee 0x79c00482e30a46 0x2b046578019012a)) (q (w 0xac1c8802d02aa 0x14bc042848702c6 0x16401480030026 0x5c0144009803a) (w 0x5e01080088023 0x5c015803b001d 0xc00984870022 0x2600480cd0052))) (q (q (w 0x5e59e8099003d 0x97c1ac84070c45 0x2dc073845f133a 0xc009852f002e) (w 0x58446040178052 0x16400b80088033 0x1fdc01b8006802f 0x2540738193147a)) (q (w 0x1e00480170006 0x101c2c283af17c9 0x8400c8c8504b2 0x5c04a80070022) (w 0xa4001852f0012 0x16145d8803e800f 0x2f8a004c0290a5e 0xf2008c2090406)))) (q (w 0x541b2800f16be 0x13c06680210976 0x306c06783d90022 0x60417580090676) (w 0x121c02b85b9160a 0x14bc00384b70b0a 0x1e01480030026 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033966698),(1,16644292654),(2,1761313),(3,12215107630),(5,2072769),(6,299608089085074732766665580558),(7,14362787926),(13,219),(17,72846045642420124388556833),(18,15100682382),(20,1884206),(23,45640196709267473931952142),(25,16175079566),(26,1117025213840277661),(35,15032770593),(36,16175079581),(40,12953493657),(41,1121496924005982254),(43,2056411),(50,2072822),(56,309521583738535054081213612064),(59,16980435127),(60,2015451),(62,127005875298350),(64,136901547188390),(69,9150598476039816716321),(80,1302574),(81,159),(82,1126020867820240923),(85,27808651550416138681237526),(90,8892344059007546433567),(92,833264898251276334),(94,16980582583),(124,874013476387028890214644047894),(126,1040455773166420015),(147,9187564043226314096687),(172,11409866798),(173,12081004712),(178,14228750536),(179,1121523313157791913),(182,1581239),(190,1121520015159574561),(204,1085476365001809935),(238,12987070831177367224352),(248,1008905832937685025),(299,9298276029017134923869),(331,123709890822301),(335,132506251927705),(346,871585958248666644077842006032),(365,27506309415020548453507086),(483,123709890977992),(489,15100747921),(551,132506252435609),(579,227),(586,136905372786881),(589,15503917271),(596,12214255663),(604,1135039612752502985),(605,136905372786903),(640,292764214899236889),(653,963853891262038105),(747,1008923974476578905),(784,3514721),(791,9298280537012527620276),(800,132506252443793),(805,27506272462998250329464861),(994,2398328948755641057294),(1008,1121523862846480534),(1024,1135039612819472588),(1053,37783211917454912755327005),(1079,1121528813870317752),(1105,3416411),(1136,15033172015),(1161,1116998267818156087),(1185,132506252443864),(1228,356554237623604547965805649945),(1230,711654513233231905),(1239,26599578080272879938953242),(1267,10551929453568162258958),(1288,13960265743),(1296,12765709898994048819229),(1328,132506252296334),(1350,1135039612819472526),(1365,127558852821207),(1368,1126023616599343309),(1371,36573585103541737588310047),(1426,10603585566),(1443,132506655138007),(1479,1884207),(1565,79167991570447),(1569,26296534905579585044480031),(1570,29319661151888348744564767),(1592,1966127),(1602,864778000343957537),(1613,1121528813870391469),(1615,10200932376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2512264 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x92405c805302b1 0xa4001807d0102 0xad2001c0a1000e 0x1e1a7836506d2) (w 0x1e0a004cb8f0005 0x244c00783d3188a 0x140409382f50d32 0x31c40cc8c3b0e8a)) (q (w 0x2400184f70366 0xa008c00b090e 0x3f4007401398e2 0x1d1448987c50126) (w 0x4c093800b09ee 0x121c00480030022 0xc2548003164a 0x1e2455b87ac8017))) (q (q (w 0x1c43a440118e96 0x5636e873b0e7a 0x5e3b88ab70ef5 0xd2c18c82eb0155) (w 0x10407c80070692 0x8e46214007808a 0x5c1c0800704ae 0x1e0498011002a)) (q (w 0x13dc3a289130f89 0x1d144898c448023 0x4427b81b311c2 0x49c07e800f0126) (w 0x26ba00ac003090e 0x250c1ec83a1014a 0xd2c1e3816505d6 0x541b284b91562)))) (q (q (q (w 0x24c008804100ae 0x121c09380fd001e 0x6cc00340158006 0x54019800f09ee) (w 0x4c09380110082 0x3f400780930016 0x1e0018009090e 0x1e92000c4f70001)) (q (w 0xf6427b8c9f001a 0xf1c24f89431422 0x12e4558844f1002 0x15c2c2800106ca) (w 0x3f4007800b024e 0x1c0018009090e 0x288435a400d8026 0x13dc45187a70eee))) (q (q (w 0x19c2008c9e70b56 0x9433183190c96 0x44020804514c2 0x1c00680010092) (w 0x4c24380fd001e 0x2c94004800b0006 0x600184a90006 0x2a32003c25102cd)) (q (w 0x175c16d400b86d2 0x94c0ad86991936 0x12ec3b480070492 0xf6401787e0800f) (w 0x12dc003886f0c5e 0x1e25d87690702 0x1c020800b1875 0x4c25b80790eee))))) (q (q (q (w 0x2f400184f70a66 0x1e0018b8f0002 0x18840ee8b4711c1 0x12bc1ec853f0c9a) (w 0x2aac24d85170eee 0x2e3c3d287a70036 0x429c8065090e 0x4c00184f7000e)) (q (w 0x146c32089988017 0x12e414f82970d32 0x1c441d88e10d6a 0x145c00d87770702) (w 0x1d143b480770f4e 0x2c5c787a50dce 0xc00384f70026 0xc592800102da))) (q (q (w 0x77c0f880228003 0x40238002800f 0x5f40458c848017 0x4c000800b016a) (w 0x2674028815a8017 0x1424a8034801b 0x77c0ed800d0012 0x4c00581d5000e)) (w 0x28c0018b250002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h57 h59 h61 h69 h80 h88 h95 h97 h103 h111 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2512264 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u18 Z1303 18),Z2265,Z3706⟩,⟨Z518,(R Z1496 u95 95),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3918⟩,⟨(R Z721 u80 80),(R u34 Z1812 34),Z2897,Z4030⟩,⟨(R u82 Z999 82),(R u57 Z2076 57),(R Z3229 u128 128),Z4135⟩⟩,⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z1367 u31 31) u59 59),Z2310,Z3762⟩,⟨(R (R Z560 u67 67) u73 73),Z1530,Z2630,Z3943⟩,⟨Z781,(R u103 (R u69 Z1882 69) 103),Z3004,Z4050⟩,⟨(R u18 Z1083 18),(R u98 Z2145 98),Z3412,Z4157⟩⟩,⟨⟨Z300,Z1413,Z2345,Z3849⟩,⟨(R Z612 u80 80),Z1606,Z2690,Z3965⟩,⟨Z797,(R u103 Z1985 103),(R (R Z3093 u59 59) u64 64),Z4072⟩,⟨(R u88 Z1210 88),(R (R Z2195 u47 47) u59 59),Z3521,(R u88 Z1210 88)⟩⟩,⟨⟨(R u88 Z398 88),Z1440,Z2375,Z3895⟩,⟨(R u69 Z652 69),(R u98 Z1737 98),Z2762,Z3997⟩,⟨Z940,(R u103 Z2043 103),Z3177,Z4115⟩,⟨(R u88 Z1229 88),Z2231,Z3596,(R u88 Z1229 88)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1323 82),Z2269,Z3722⟩,⟨Z524,Z1501,(R u34 (R u18 Z2551 18) 34),Z3924⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1827 98),(R (R Z2906 u119 119) u128 128),Z4035⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2091,Z3318,Z4140⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1387,(R Z2324 u111 111),Z3771⟩,⟨Z584,Z1535,(R Z2643 u119 119),Z3947⟩,⟨Z785,(R u34 Z1910 34),(R Z3013 u121 121),Z4056⟩,⟨(R u88 (R u82 Z1113 82) 88),(R u98 Z2154 98),Z3460,Z4163⟩⟩,⟨⟨(R u69 Z328 69),Z1424,Z2359,Z3860⟩,⟨(R Z616 u80 80),(R (R (R Z1631 u24 24) u31 31) u64 64),Z2697,Z3971⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3111,Z4077⟩,⟨(R u88 Z1214 88),Z2205,Z3553,(R u88 Z1214 88)⟩⟩,⟨⟨(R u1 Z417 1),Z1446,Z2379,Z3901⟩,⟨(R u69 Z664 69),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2799,Z4013⟩,⟨Z961,(R u103 Z2047 103),(R (R Z3200 u61 61) u64 64),(R Z4119 u117 117)⟩,⟨Z1235,Z2247,Z3616,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1331 82),Z2274,Z3735⟩,⟨Z530,Z1507,(R u98 (R u82 Z2583 82) 98),Z3930⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1837 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4041⟩,⟨Z1038,(R (R (R Z2116 u73 73) u97 97) u121 121),Z3327,(R Z4144 u117 117)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R Z1393 u95 95),Z2329,Z3799⟩,⟨Z593,Z1540,Z2656,Z3954⟩,⟨Z789,(R u98 Z1936 98),(R u127 Z3050 127),Z4061⟩,⟨Z1129,(R u98 Z2161 98),Z3467,Z1129⟩⟩,⟨⟨(R u103 Z336 103),Z1429,Z2364,Z3866⟩,⟨Z622,(R u34 (R u1 Z1666 1) 34),(R u55 Z2704 55),(R Z3976 u117 117)⟩,⟨(R u82 Z907 82),Z2026,(R Z3119 u128 128),Z4085⟩,⟨(R u88 Z1218 88),(R Z2218 u111 111),Z3575,(R u88 Z1218 88)⟩⟩,⟨⟨(R Z484 u2 2),(R (R Z1469 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3908⟩,⟨Z690,(R u103 Z1778 103),(R u63 (R u55 Z2811 55) 63),Z4020⟩,⟨(R (R Z969 u67 67) u81 81),Z2054,Z3211,Z4124⟩,⟨Z1256,Z2254,Z3632,Z1256⟩⟩⟩,⟨⟨⟨Z184,Z1344,(R (R Z2300 u47 47) u61 61),Z3756⟩,⟨Z545,Z1516,(R u55 Z2601 55),(R Z3935 u117 117)⟩,⟨(R (R Z776 u95 95) u111 111),Z1852,(R u57 Z2968 57),(R Z4045 u117 117)⟩,⟨(R u69 Z1057 69),(R u34 Z2125 34),Z3337,Z4152⟩⟩,⟨⟨(R u69 Z277 69),Z1401,Z2333,Z3837⟩,⟨Z600,Z1546,Z2679,Z3959⟩,⟨Z793,(R u98 Z1943 98),(R u127 Z3063 127),Z4068⟩,⟨(R u88 Z1158 88),Z2174,Z3495,(R u88 Z1158 88)⟩⟩,⟨⟨(R u103 Z346 103),Z1436,Z2369,Z3875⟩,⟨Z637,(R u34 Z1719 34),(R u55 Z2716 55),Z3981⟩,⟨(R u82 Z914 82),(R u103 Z2039 103),(R u127 Z3153 127),Z4095⟩,⟨(R u88 Z1225 88),Z2223,Z3589,(R u88 Z1225 88)⟩⟩,⟨⟨Z504,Z1480,Z2472,(R Z3913 u117 117)⟩,⟨Z716,Z1799,(R u63 (R u55 Z2824 55) 63),Z4026⟩,⟨(R u18 Z985 18),Z2063,(R Z3224 u128 128),Z4129⟩,⟨(R (R (R Z1287 u73 73) u81 81) u121 121),Z2258,Z3642,(R (R (R Z1287 u73 73) u81 81) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u82 Z1316 82),Z2266,Z3716⟩,⟨Z519,(R Z1497 u95 95),Z2488,Z3919⟩,⟨Z722,(R u34 Z1813 34),(R u88 Z2898 88),Z4032⟩,⟨(R u82 Z1000 82),(R u57 Z2080 57),(R u127 Z3253 127),(R Z4136 u117 117)⟩⟩,⟨⟨(R u69 (R u65 Z225 65) 69),Z1370,Z2312,Z3763⟩,⟨(R (R Z562 u67 67) u73 73),Z1532,Z2640,Z3944⟩,⟨Z782,(R u103 (R u69 Z1893 69) 103),Z3007,Z4051⟩,⟨(R u18 Z1094 18),(R u98 Z2148 98),Z3432,(R Z4158 u117 117)⟩⟩,⟨⟨Z305,Z1415,Z2356,Z3854⟩,⟨(R Z613 u80 80),(R (R (R Z1628 u24 24) u31 31) u64 64),Z2691,Z3966⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z1988 103),(R (R Z3094 u59 59) u64 64),Z4073⟩,⟨(R u88 Z1211 88),(R (R Z2196 u47 47) u59 59),Z3524,(R u88 Z1211 88)⟩⟩,⟨⟨(R Z401 u80 80),Z1441,Z2376,Z3896⟩,⟨(R u69 Z653 69),(R u98 Z1739 98),Z2793,Z4002⟩,⟨Z948,(R u103 Z2044 103),Z3196,Z4116⟩,⟨(R u88 Z1230 88),Z2233,Z3613,(R u88 Z1230 88)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1325 82),Z2270,Z3724⟩,⟨Z525,Z1502,(R u34 (R u18 Z2557 18) 34),Z3925⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1828 98),(R u57 Z2922 57),Z4036⟩,⟨(R u82 Z1011 82),(R (R Z2112 u73 73) u97 97),Z3321,Z4141⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R Z1389 u95 95),(R Z2325 u111 111),Z3774⟩,⟨Z587,Z1536,(R Z2645 u119 119),Z3950⟩,⟨Z786,(R u34 Z1916 34),(R Z3015 u121 121),Z4058⟩,⟨(R u88 (R u82 Z1114 82) 88),(R u98 Z2157 98),Z3462,Z4164⟩⟩,⟨⟨(R u103 (R u69 Z330 69) 103),Z1425,Z2361,Z3861⟩,⟨(R Z617 u80 80),(R u88 Z1643 88),Z2699,Z3972⟩,⟨(R u18 Z890 18),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3113,Z4078⟩,⟨(R u88 Z1215 88),Z2211,Z3559,(R u88 Z1215 88)⟩⟩,⟨⟨(R u1 Z423 1),Z1447,Z2380,Z3902⟩,⟨(R Z667 u73 73),Z1746,(R Z2802 u117 117),Z4017⟩,⟨(R (R Z964 u67 67) u81 81),Z2051,(R (R Z3201 u61 61) u64 64),Z4120⟩,⟨(R u57 Z1242 57),Z2250,Z3618,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1332 82),Z2275,Z3737⟩,⟨Z531,Z1509,(R u98 (R u82 Z2586 82) 98),Z3931⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1839 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4042⟩,⟨(R Z1046 u5 5),Z2117,Z3328,Z4146⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1394,Z2330,Z3823⟩,⟨Z594,Z1541,Z2667,Z3955⟩,⟨Z790,(R u98 Z1937 98),(R u127 Z3051 127),Z4063⟩,⟨(R u55 Z1148 55),(R u98 Z2163 98),Z3488,(R u55 Z1148 55)⟩⟩,⟨⟨(R u69 Z340 69),Z1430,Z2365,Z3868⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),Z2710,Z3977⟩,⟨(R u82 Z909 82),Z2028,(R Z3120 u128 128),Z4088⟩,⟨(R u88 Z1222 88),(R Z2219 u111 111),Z3578,(R u88 Z1222 88)⟩⟩,⟨⟨Z497,(R (R Z1470 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3909⟩,⟨Z703,Z1780,(R u63 (R u55 Z2815 55) 63),Z4023⟩,⟨Z970,Z2055,Z3212,Z4126⟩,⟨Z1262,Z2255,Z3633,Z1262⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1363 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3758⟩,⟨Z548,Z1527,(R u55 Z2606 55),Z3936⟩,⟨Z778,Z1860,(R u57 Z2971 57),Z4046⟩,⟨(R u69 Z1063 69),(R u34 Z2134 34),Z3339,(R Z4153 u117 117)⟩⟩,⟨⟨(R u69 Z281 69),Z1404,Z2339,Z3840⟩,⟨Z601,Z1547,Z2680,Z3960⟩,⟨Z794,(R u98 Z1944 98),Z3071,Z4069⟩,⟨(R u88 Z1161 88),(R (R Z2191 u47 47) u59 59),Z3496,(R u88 Z1161 88)⟩⟩,⟨⟨Z353,Z1437,Z2370,Z3876⟩,⟨(R u69 Z646 69),(R u34 (R Z1729 u2 2) 34),Z2753,Z3983⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u103 Z2040 103),(R u127 Z3154 127),Z4099⟩,⟨(R u88 Z1226 88),Z2228,Z3591,(R u88 Z1226 88)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1483,(R (R Z2482 u111 111) u128 128),Z3914⟩,⟨(R Z718 u80 80),(R u34 Z1800 34),Z2859,Z4027⟩,⟨(R u18 Z986 18),Z2064,(R Z3225 u128 128),Z4131⟩,⟨(R u18 Z1293 18),Z2259,Z3651,(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u82 Z1319 82),Z2267,Z3718⟩,⟨Z521,(R Z1499 u95 95),Z2511,Z3922⟩,⟨(R Z723 u80 80),Z1824,(R u88 Z2901 88),Z4033⟩,⟨(R u88 (R u82 Z1007 82) 88),(R u57 Z2083 57),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),Z4137⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),Z1375,Z2319,Z3764⟩,⟨(R (R Z564 u67 67) u73 73),Z1533,(R Z2641 u119 119),Z3945⟩,⟨Z783,Z1905,Z3010,Z4054⟩,⟨(R u88 (R u82 Z1103 82) 88),(R u98 Z2151 98),Z3437,(R Z4160 u117 117)⟩⟩,⟨⟨Z308,Z1421,Z2357,Z3858⟩,⟨(R Z614 u80 80),(R (R Z1629 u31 31) u64 64),Z2695,Z3967⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1997 103),(R (R Z3096 u59 59) u64 64),(R Z4074 u117 117)⟩,⟨(R u88 Z1212 88),Z2198,Z3525,(R u88 Z1212 88)⟩⟩,⟨⟨(R u1 Z411 1),Z1442,Z2377,Z3897⟩,⟨(R u69 Z658 69),(R u98 Z1740 98),Z2794,Z4005⟩,⟨Z950,(R u103 Z2045 103),(R (R Z3198 u61 61) u64 64),Z4117⟩,⟨(R u88 Z1231 88),Z2240,Z3614,(R u88 Z1231 88)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1328 82),Z2271,Z3730⟩,⟨Z528,Z1503,(R u34 (R u18 Z2561 18) 34),Z3926⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1829 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4039⟩,⟨(R u82 Z1012 82),(R (R (R Z2114 u73 73) u97 97) u121 121),Z3323,Z4142⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R Z1390 u95 95),(R Z2326 u111 111),Z3793⟩,⟨Z588,Z1538,(R Z2646 u119 119),Z3951⟩,⟨Z787,(R u34 Z1922 34),(R Z3016 u121 121),Z4059⟩,⟨(R u88 (R u82 Z1115 82) 88),(R u98 Z2158 98),Z3463,Z4167⟩⟩,⟨⟨Z334,Z1426,Z2362,Z3863⟩,⟨Z618,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u55 Z2701 55),Z3974⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3117,Z4081⟩,⟨(R u88 Z1216 88),Z2212,Z3572,(R u88 Z1216 88)⟩⟩,⟨⟨(R u1 Z424 1),Z1453,Z2435,Z3903⟩,⟨Z671,(R Z1769 u39 39),(R Z2804 u117 117),Z4018⟩,⟨(R (R Z966 u67 67) u81 81),Z2052,(R Z3202 u61 61),Z4122⟩,⟨(R u57 Z1248 57),Z2252,Z3619,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨Z146,Z1337,(R (R Z2297 u47 47) u61 61),Z3739⟩,⟨Z532,Z1510,(R u98 (R u82 Z2587 82) 98),Z3933⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1840 98),Z2965,Z4043⟩,⟨Z1051,(R u34 Z2119 34),Z3331,Z4149⟩⟩,⟨⟨(R u69 Z244 69),Z1399,Z2331,Z3833⟩,⟨Z595,Z1542,Z2670,(R Z3956 u117 117)⟩,⟨Z791,(R u98 Z1938 98),(R u127 Z3061 127),Z4064⟩,⟨(R (R Z1150 u24 24) u31 31),Z2166,Z3489,(R (R Z1150 u24 24) u31 31)⟩⟩,⟨⟨(R u103 (R u69 Z341 69) 103),Z1432,Z2367,Z3873⟩,⟨Z630,(R u34 (R u1 Z1669 1) 34),(R u55 Z2712 55),Z3979⟩,⟨(R u82 Z910 82),Z2029,(R Z3122 u128 128),Z4091⟩,⟨(R u88 Z1223 88),(R Z2221 u111 111),Z3579,(R u88 Z1223 88)⟩⟩,⟨⟨Z498,(R (R Z1471 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3911⟩,⟨Z704,(R u103 Z1789 103),(R u63 (R u55 Z2817 55) 63),Z4024⟩,⟨(R u18 Z972 18),Z2056,Z3220,Z4127⟩,⟨(R (R (R Z1285 u73 73) u81 81) u121 121),Z2256,Z3639,(R (R (R Z1285 u73 73) u81 81) u121 121)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1364 u31 31) u59 59),Z2308,Z3759⟩,⟨Z557,Z1528,(R u55 Z2607 55),Z3938⟩,⟨Z779,(R (R Z1875 u5 5) u39 39),Z2991,Z4048⟩,⟨(R (R Z1071 u81 81) u117 117),(R u34 Z2135 34),Z3341,Z4154⟩⟩,⟨⟨(R u69 Z282 69),Z1407,Z2341,Z3841⟩,⟨Z605,Z1551,Z2681,Z3963⟩,⟨Z795,(R u98 Z1948 98),Z3087,Z4070⟩,⟨Z1167,(R Z2192 u47 47),Z3498,Z1167⟩⟩,⟨⟨(R u88 Z385 88),Z1438,Z2371,Z3879⟩,⟨Z647,(R u98 Z1735 98),Z2755,Z3987⟩,⟨Z917,(R u103 Z2041 103),(R u127 Z3166 127),Z4101⟩,⟨(R u88 Z1227 88),Z2229,Z3593,(R u88 Z1227 88)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z1494 u95 95),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3916⟩,⟨(R Z719 u80 80),(R u34 Z1802 34),(R u55 Z2860 55),Z4028⟩,⟨(R u88 (R u82 Z997 82) 88),(R u57 Z2067 57),(R Z3226 u128 128),Z4132⟩,⟨(R u18 Z1297 18),Z2261,Z3654,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u82 Z1322 82),Z2268,Z3719⟩,⟨Z522,Z1500,(R (R (R (R Z2539 u81 81) u97 97) u117 117) u121 121),Z3923⟩,⟨Z724,(R u98 Z1826 98),(R u88 Z2904 88),Z4034⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2086,Z3317,Z4139⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1381,(R Z2323 u111 111),Z3765⟩,⟨Z565,Z1534,(R Z2642 u119 119),Z3946⟩,⟨Z784,(R u34 Z1906 34),(R Z3012 u121 121),Z4055⟩,⟨(R u82 Z1107 82),(R u98 Z2152 98),Z3439,(R Z4161 u117 117)⟩⟩,⟨⟨(R (R Z323 u5 5) u39 39),Z1423,Z2358,Z3859⟩,⟨Z615,(R (R (R Z1630 u24 24) u31 31) u64 64),Z2696,Z3970⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3101,Z4075⟩,⟨(R u88 Z1213 88),Z2200,Z3536,(R u88 Z1213 88)⟩⟩,⟨⟨(R u1 Z414 1),Z1444,Z2378,Z3900⟩,⟨(R u69 Z659 69),(R u98 Z1742 98),Z2795,(R Z4007 u117 117)⟩,⟨Z952,(R u103 Z2046 103),(R (R Z3199 u61 61) u64 64),Z4118⟩,⟨(R u88 Z1234 88),Z2242,Z3615,(R u88 Z1234 88)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1329 82),Z2273,Z3733⟩,⟨Z529,Z1504,(R u98 (R u82 Z2577 82) 98),Z3929⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1836 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4040⟩,⟨Z1023,(R (R (R Z2115 u73 73) u97 97) u121 121),Z3325,(R Z4143 u117 117)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R Z1392 u95 95),(R Z2328 u111 111),Z3794⟩,⟨Z590,Z1539,Z2647,Z3952⟩,⟨Z788,(R u98 Z1932 98),(R u127 Z3049 127),(R Z4060 u117 117)⟩,⟨(R u82 Z1120 82),(R u98 Z2160 98),Z3465,(R u82 Z1120 82)⟩⟩,⟨⟨(R u103 Z335 103),Z1427,Z2363,Z3864⟩,⟨Z621,(R u34 (R u1 Z1663 1) 34),(R u55 Z2703 55),Z3975⟩,⟨(R u82 Z906 82),Z2011,(R Z3118 u128 128),Z4083⟩,⟨(R u88 Z1217 88),(R Z2217 u111 111),Z3574,(R u88 Z1217 88)⟩⟩,⟨⟨Z459,Z1464,Z2448,Z3907⟩,⟨Z678,(R u103 Z1777 103),(R u63 (R u55 Z2808 55) 63),Z4019⟩,⟨(R (R Z967 u67 67) u81 81),Z2053,Z3209,Z4123⟩,⟨(R u57 Z1251 57),Z2253,Z3620,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨Z160,Z1341,(R (R Z2299 u47 47) u61 61),Z3741⟩,⟨Z544,Z1513,Z2594,Z3934⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1841 98),(R u57 Z2966 57),Z4044⟩,⟨(R u69 Z1052 69),(R u34 Z2122 34),Z3333,Z4150⟩⟩,⟨⟨(R u69 Z275 69),Z1400,Z2332,Z3835⟩,⟨Z599,Z1545,Z2678,Z3957⟩,⟨Z792,(R u98 Z1942 98),(R u127 Z3062 127),Z4065⟩,⟨(R u88 Z1156 88),Z2170,Z3491,(R u88 Z1156 88)⟩⟩,⟨⟨(R u103 (R u69 Z342 69) 103),Z1433,Z2368,Z3874⟩,⟨Z634,(R u34 Z1714 34),(R u55 Z2713 55),Z3980⟩,⟨(R u82 Z912 82),Z2031,(R Z3123 u128 128),(R Z4093 u117 117)⟩,⟨(R u88 Z1224 88),(R Z2222 u111 111),Z3582,(R u88 Z1224 88)⟩⟩,⟨⟨Z501,(R (R Z1473 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3912⟩,⟨Z707,(R (R Z1796 u67 67) u97 97),(R u63 (R u55 Z2821 55) 63),Z4025⟩,⟨(R u18 Z974 18),Z2057,Z3222,(R Z4128 u117 117)⟩,⟨(R (R (R Z1286 u73 73) u81 81) u121 121),Z2257,Z3641,(R (R (R Z1286 u73 73) u81 81) u121 121)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1366 u31 31) u59 59),Z2309,Z3760⟩,⟨(R (R Z559 u67 67) u73 73),Z1529,Z2628,Z3940⟩,⟨Z780,(R u103 Z1880 103),Z3003,Z4049⟩,⟨(R u18 Z1081 18),(R u34 Z2137 34),Z3385,Z4156⟩⟩,⟨⟨(R Z299 u66 66),Z1412,Z2343,Z3842⟩,⟨Z607,Z1552,Z2682,Z3964⟩,⟨Z796,(R u98 Z1950 98),(R (R Z3092 u59 59) u64 64),Z4071⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3505,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u88 Z395 88),Z1439,Z2374,Z3881⟩,⟨Z648,(R u98 Z1736 98),Z2761,Z3995⟩,⟨Z926,(R u103 Z2042 103),(R (R Z3175 u117 117) u121 121),Z4114⟩,⟨(R u88 Z1228 88),Z2230,Z3595,(R u88 Z1228 88)⟩⟩,⟨⟨Z512,(R Z1495 u95 95),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3917⟩,⟨(R Z720 u80 80),(R u34 Z1811 34),(R u55 Z2865 55),(R Z4029 u117 117)⟩,⟨(R u82 Z998 82),(R u57 Z2070 57),(R Z3227 u128 128),Z4134⟩,⟨(R u18 Z1299 18),Z2262,Z3670,(R u18 Z1299 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
