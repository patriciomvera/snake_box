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
private def s2469397 : Store4 := (node (node (node (node (node (lf 155655) (lf 828762948696850582) (lf 7315742763) (lf 138553095848026)) (node (lf 7748434236364146507923) (lf 1876173) (lf 138555311210682) (lf 7748434236364146507923)) (node (lf 102815008776331) (lf 102157552558725185994768402) (lf 3211591) (lf 102815008776331)) (node (lf 7046897705) (lf 121510733439179) (lf 131951865233436) (lf 7046897705))) (node (node (lf 10134610055) (lf 136901614297241) (lf 876647) (lf 16912449638)) (node (lf 47830836371463) (lf 14564270279) (lf 2048246) (lf 47830836371463)) (node (lf 157232243359758) (lf 16443449557) (lf 3490139) (lf 157232243359758)) (node (lf 837764100167843978) (lf 68725718605853) (lf 14631067738) (lf 837764100167843978))) (node (node (lf 13624270987) (lf 1126003273486450858) (lf 8121131093) (lf 13624270987)) (node (lf 118209782210711) (lf 7315529805) (lf 3490077) (lf 118209782210711)) (node (lf 1008911880251703440) (lf 1108004270018969750) (lf 3375481) (lf 1008911880251703440)) (node (lf 16174669969) (lf 139103322218653) (lf 105565330604086) (lf 16174669969))) (node (node (lf 11745222795) (lf 139100905971869) (lf 1693419988130136120) (lf 11745222795)) (node (lf 50029725442059) (lf 53331750395921) (lf 3391803) (lf 50029725442059)) (node (lf 1876141) (lf 136904298930391) (lf 105563317338136) (lf 1876141)) (node (lf 16443154611) (lf 1941733) (lf 131954281152576) (lf 16443154611)))) (node (node (node (lf 1335431) (lf 1107986125593821334) (lf 7181459499) (lf 131956428636256)) (node (lf 117108257235091) (lf 12027736542807803314182) (lf 1711436585126035516) (lf 117108257235091)) (node (lf 120409073868939) (lf 120410953375891) (lf 3342667) (lf 120409073868939)) (node (lf 1515689) (lf 138003407855819) (lf 10940039198) (lf 1515689))) (node (node (lf 13356032135) (lf 9150449853405299277976) (lf 7584161873) (lf 136355548954736)) (node (lf 100615582834835) (lf 15638077641) (lf 3293443) (lf 100615582834835)) (node (lf 87421510402190) (lf 1761367) (lf 3408225) (lf 87421510402190)) (node (lf 1548461) (lf 123709890978005) (lf 868387) (lf 1548461))) (node (node (lf 918828891648401546) (lf 1548349) (lf 139104933028021) (lf 918828891648401546)) (node (lf 7896026202252887867526) (lf 13758980237) (lf 3490079) (lf 7896026202252887867526)) (node (lf 417827) (lf 53332287348809) (lf 3219847) (lf 417827)) (node (lf 3959873587) (lf 1843297) (lf 15369420854) (lf 3959873587))) (node (node (lf 11745353871) (lf 175926223011896) (lf 136905775554745) (lf 11745353871)) (node (lf 50029859659787) (lf 16174948557) (lf 3375425) (lf 50029859659787)) (node (lf 56628540153895) (lf 136903762043033) (lf 10201382936) (lf 56628540153895)) (node (lf 12685058197) (lf 7047274535) (lf 868419) (lf 12685058197)))) (node (node (node (lf 89070240874630) (lf 35737953558553) (lf 110016382146554406048989228) (lf 868453)) (node (lf 117110136348821) (lf 117661167575174) (lf 139104664395965) (lf 117110136348821)) (node (lf 8043618171440365453450) (lf 119861130453138) (lf 3408215) (lf 8043618171440365453450)) (node (lf 1400875) (lf 1126020867820241050) (lf 10604036126) (lf 1400875))) (node (node (lf 900812294115631238) (lf 1414163272302936090) (lf 16175145169) (lf 900812294115631238)) (node (lf 118208171548823) (lf 1663051) (lf 3449251) (lf 118208171548823)) (node (lf 15100797085) (lf 1540278906820018198) (lf 3539297) (lf 15100797085)) (node (lf 11745452199) (lf 121510733455517) (lf 16912769148) (lf 11745452199))) (node (node (lf 17043571204103) (lf 68723839311931) (lf 1135041811574325428) (lf 17043571204103)) (node (lf 48932092846103) (lf 14027415695) (lf 3326245) (lf 48932092846103)) (node (lf 10773348927599370633250) (lf 66526963769429) (lf 3539325) (lf 10773348927599370633250)) (node (lf 102816485367955) (lf 15101305049) (lf 138550679928886) (lf 102816485367955))) (node (node (lf 10403094675) (lf 614467) (lf 1121531563521933528) (lf 10403094675)) (node (lf 102815008792731) (lf 14027399313) (lf 3522881) (lf 102815008792731)) (node (lf 100616656707719) (lf 136904298930377) (lf 138548666662936) (lf 100616656707719)) (node (lf 1396146674501828646) (lf 66527500754985) (lf 14362165334) (lf 1396146674501828646)))) (node (node (node (lf 4765048839) (lf 66524816023577) (lf 1135037413527748780) (lf 16913309820)) (node (lf 47832447000599) (lf 7047094345) (lf 1139548161054572732) (lf 47832447000599)) (node (lf 14832607389) (lf 14832804051) (lf 3211609) (lf 14832607389)) (node (lf 102815948431499) (lf 53332555817045) (lf 12215148598) (lf 102815948431499))) (node (node (lf 5033385995) (lf 102816351084699) (lf 203417436569650) (lf 5033385995)) (node (lf 118208171532435) (lf 13758980235) (lf 3211529) (lf 118208171532435)) (node (lf 15100780697) (lf 118211661586583) (lf 3359091) (lf 15100780697)) (node (lf 96218677297294) (lf 139103322218709) (lf 11677777966) (lf 96218677297294))) (node (node (lf 10671497359) (lf 139100906021045) (lf 136356019486902) (lf 10671497359)) (node (lf 1269787) (lf 13960298638) (lf 3277107) (lf 1269787)) (node (lf 1417385) (lf 123709622509781) (lf 85772107743256) (lf 1417385)) (node (lf 7852204085) (lf 860261) (lf 138550948364346) (lf 7852204085))) (node (node (lf 14161207443) (lf 1679561) (lf 1121530463204868280) (lf 14161207443)) (node (lf 120407060603019) (lf 8855446076609772716176) (lf 3227973) (lf 120407060603019)) (node (lf 819750800901554310) (lf 1558296054712647754) (lf 119857237147676) (lf 819750800901554310)) (node (lf 101717107957911) (lf 136905372803241) (lf 14630568026) (lf 101717107957911))))) (node (node (node (node (lf 9518817198302440800262) (lf 1107986675685277862) (lf 59930565173323) (lf 15369764960)) (node (lf 1220629) (lf 1876181) (lf 1711436585663037532) (lf 1220629)) (node (lf 120407194820747) (lf 120410953392339) (lf 3293511) (lf 120407194820747)) (node (lf 1384615) (lf 138003542139091) (lf 136349911810076) (lf 1384615))) (node (node (lf 13355835527) (lf 136901614280857) (lf 876591) (lf 16107044970)) (node (lf 47832447049751) (lf 15638012103) (lf 3162371) (lf 47832447049751)) (node (lf 157232243326990) (lf 14564368533) (lf 3539291) (lf 157232243326990)) (node (lf 7315365933) (lf 68725987057749) (lf 15033720928) (lf 7315365933))) (node (node (lf 11476885643) (lf 1126003273486450842) (lf 8121131061) (lf 11476885643)) (node (lf 118209782145159) (lf 14027432139) (lf 3359007) (lf 118209782145159)) (node (lf 1008911880117485712) (lf 1108003719927611542) (lf 3424633) (lf 1008911880117485712)) (node (lf 864786797510852752) (lf 139103053717661) (lf 117659958689846) (lf 864786797510852752))) (node (node (lf 96217938911367) (lf 139100905906333) (lf 1693419987324829752) (lf 96217938911367)) (node (lf 50031738724379) (lf 53331750363153) (lf 3440955) (lf 50031738724379)) (node (lf 1876149) (lf 123709622509721) (lf 117657945423896) (lf 1876149)) (node (lf 12685090997) (lf 2007269) (lf 136352327729216) (lf 12685090997)))) (node (node (node (lf 1204363) (lf 1515577) (lf 7181262891) (lf 136354475212896)) (node (lf 99516339626131) (lf 14430052551) (lf 14020088509751603462204) (lf 99516339626131)) (node (lf 8043492070650799079562) (lf 981902380739747986) (lf 3244369) (lf 8043492070650799079562)) (node (lf 1908905) (lf 120410684874907) (lf 100066161770526) (lf 1908905))) (node (node (lf 7305658333200028598407) (lf 1531963) (lf 132507057856721) (lf 138555109113976)) (node (lf 118207768879251) (lf 15638143177) (lf 3326211) (lf 118207768879251)) (node (lf 10671595673) (lf 1540279456911474758) (lf 3440993) (lf 10671595673)) (node (lf 1941677) (lf 123709890977997) (lf 1335402) (lf 1941677))) (node (node (lf 918828892453707914) (lf 35738222026805) (lf 136905641074869) (lf 918828892453707914)) (node (lf 7896026205551489900678) (lf 14832771277) (lf 3522847) (lf 7896026205551489900678)) (node (lf 1368227) (lf 66526963769431) (lf 3375485) (lf 1368227)) (node (lf 92484965266054652776169490) (lf 193520556802136) (lf 12214648886) (lf 92484965266054652776169490))) (node (node (lf 14026940553) (lf 21475369020) (lf 136905775456473) (lf 14026940553)) (node (lf 50031738740763) (lf 14027432081) (lf 3408193) (lf 50031738740763)) (node (lf 56628540203047) (lf 136904298930389) (lf 10201415704) (lf 56628540203047)) (node (lf 16443220149) (lf 6913024071) (lf 123159664394326) (lf 16443220149)))) (node (node (node (lf 1543626759) (lf 66524816023607) (lf 139104396091597) (lf 1876074)) (node (lf 1237015) (lf 1646665) (lf 139104127525053) (lf 1237015)) (node (lf 8043618172539877081226) (lf 7852433491) (lf 3424599) (lf 8043618172539877081226)) (node (lf 58827831877675) (lf 1126020867820175514) (lf 10604068894) (lf 58827831877675))) (node (node (lf 1138699) (lf 1414162721943142426) (lf 132506990739664) (lf 1138699)) (node (lf 100615582834823) (lf 58829979607051) (lf 3514795) (lf 100615582834823)) (node (lf 15100797081) (lf 119311441748167) (lf 3309929) (lf 15100797081)) (node (lf 11745452175) (lf 139103053766861) (lf 117659421818926) (lf 11745452175))) (node (node (lf 25840603766799) (lf 68723839311925) (lf 16712130775) (lf 25840603766799)) (node (lf 10330573028832560971784) (lf 13624729743) (lf 3162407) (lf 10330573028832560971784)) (node (lf 1384611) (lf 66526963769417) (lf 3383707) (lf 1384611)) (node (lf 102816619585683) (lf 15101272273) (lf 119859250413626) (lf 102816619585683))) (node (node (lf 14161191059) (lf 680003) (lf 1121531563521933496) (lf 14161191059)) (node (lf 102814874558611) (lf 16175079633) (lf 3547567) (lf 102814874558611)) (node (lf 100617059360903) (lf 123709622395033) (lf 10940022812) (lf 100617059360903)) (node (lf 1396146674501828630) (lf 66527500509225) (lf 131955757547606) (lf 1396146674501828630)))) (node (node (node (lf 9597689991) (lf 101717107974297) (lf 925803) (lf 868454)) (node (lf 30238650327059) (lf 7047159881) (lf 1139548160517701820) (lf 30238650327059)) (node (lf 8117414155484147122316) (lf 16443416787) (lf 3359067) (lf 8117414155484147122316)) (node (lf 102816082649227) (lf 53332555817037) (lf 12483584058) (lf 102816082649227))) (node (node (lf 13624254603) (lf 138001260109995) (lf 203416228479026) (lf 13624254603)) (node (lf 118209782145171) (lf 14698504331) (lf 3277077) (lf 118209782145171)) (node (lf 15101075609) (lf 135804116164759) (lf 3391859) (lf 15101075609)) (node (lf 16174669997) (lf 123709890928797) (lf 11677810734) (lf 16174669997))) (node (node (lf 11745239183) (lf 103916399599773) (lf 2039929) (lf 11745239183)) (node (lf 32437673631771) (lf 13960265870) (lf 3359031) (lf 32437673631771)) (node (lf 1482921) (lf 136903762043093) (lf 86871619387416) (lf 1482921)) (node (lf 12416622771) (lf 893029) (lf 15369502784) (lf 12416622771))) (node (node (lf 12013756563) (lf 1745097) (lf 16980599003) (lf 12013756563)) (node (lf 120409073885339) (lf 1728595) (lf 3260741) (lf 120409073885339)) (node (lf 1384489) (lf 1558296054712647706) (lf 123155772080156) (lf 1384489)) (node (lf 101717107859607) (lf 1080992018976014504) (lf 14630600794) (lf 101717107859607))))) (node (node (node (node (lf 1138823) (lf 1107986675685277846) (lf 59930564976683) (lf 15033221216)) (node (lf 10182981059645553156114) (lf 125358554317000) (lf 1711436585663037500) (lf 10182981059645553156114)) (node (lf 120409073901723) (lf 118211795902611) (lf 3342663) (lf 120409073901723)) (node (lf 12416524455) (lf 121510733439131) (lf 138548935098396) (lf 12416524455))) (node (node (lf 11208417415) (lf 136901614182553) (lf 843823) (lf 16643981418)) (node (lf 84022336846697872777953286) (lf 13490512009) (lf 3187075) (lf 84022336846697872777953286)) (node (lf 10671579287) (lf 16443482325) (lf 3318163) (lf 10671579287)) (node (lf 1417387) (lf 68725987057741) (lf 835619) (lf 1417387))) (node (node (lf 13624369291) (lf 1126003273486385306) (lf 8389566549) (lf 13624369291)) (node (lf 7895918115861830975622) (lf 14832738507) (lf 3408159) (lf 7895918115861830975622)) (node (lf 319523) (lf 1777753) (lf 3449251) (lf 319523)) (node (lf 1080969475229286544) (lf 139103053652125) (lf 119858981978166) (lf 1080969475229286544))) (node (node (lf 10671480967) (lf 9298023808193998979228) (lf 136905775554793) (lf 10671480967)) (node (lf 32437673615379) (lf 12396716465226405969936) (lf 3506491) (lf 32437673615379)) (node (lf 1026919682631073954) (lf 136903762043081) (lf 119856968712216) (lf 1026919682631073954)) (node (lf 12416622741) (lf 7047274595) (lf 14362001475) (lf 12416622741)))) (node (node (node (lf 1335435) (lf 35737953558581) (lf 1941613) (lf 835685)) (node (lf 99516339658901) (lf 13490512007) (lf 139105067180253) (lf 99516339658901)) (node (lf 8043618172539944263826) (lf 117661972979858) (lf 3162451) (lf 8043618172539944263826)) (node (lf 15637881001) (lf 1126020867820241098) (lf 117658348077086) (lf 15637881001))) (node (node (lf 40134926016521) (lf 1414163272303001642) (lf 16175177961) (lf 40134926016521)) (node (lf 87421443301511) (lf 15638012041) (lf 3350935) (lf 87421443301511)) (node (lf 10671595665) (lf 1540279456911474710) (lf 3490145) (lf 10671595665)) (node (lf 15906349229) (lf 139103322218715) (lf 16107462768) (lf 15906349229))) (node (node (lf 1171471) (lf 35738222026797) (lf 139104664330421) (lf 1171471)) (node (lf 7896026205551422750854) (lf 15906513101) (lf 3178789) (lf 7896026205551422750854)) (node (lf 1400995) (lf 53332287348761) (lf 3391869) (lf 1400995)) (node (lf 102816619602099) (lf 193520556802128) (lf 12214681654) (lf 102816619602099))) (node (node (lf 1204243) (lf 21475369016) (lf 136905641238713) (lf 1204243)) (node (lf 87421711769747) (lf 15101206729) (lf 3440961) (lf 87421711769747)) (node (lf 88859811084653856798556166) (lf 123709622493337) (lf 131951596797976) (lf 88859811084653856798556166)) (node (lf 1499191) (lf 1908841) (lf 15369683030) (lf 1499191)))) (node (node (node (lf 2617368583) (lf 66524279136281) (lf 139104396091565) (lf 16108003440)) (node (lf 30238650343447) (lf 5436416071) (lf 1139548161054703836) (lf 30238650343447)) (node (lf 1286173) (lf 7852499029) (lf 3490135) (lf 1286173)) (node (lf 90068884478223274941366282) (lf 1126020317460381850) (lf 131951999451166) (lf 90068884478223274941366282))) (node (node (lf 2885804043) (lf 103916399648939) (lf 7852417075) (lf 2885804043)) (node (lf 118209782161559) (lf 12175328511995280900106) (lf 3547567) (lf 118209782161559)) (node (lf 12953313425) (lf 119311441748119) (lf 3309933) (lf 12953313425)) (node (lf 11745419407) (lf 121510733389981) (lf 119858445107246) (lf 11745419407))) (node (node (lf 9731956875) (lf 68723839311901) (lf 16712130743) (lf 9731956875)) (node (lf 14564139161) (lf 13960298694) (lf 3309863) (lf 14564139161)) (node (lf 1417379) (lf 66526963769369) (lf 9664512016) (lf 1417379)) (node (lf 819754100241744018) (lf 123709823844560) (lf 12483084346) (lf 819754100241744018))) (node (node (lf 10403111059) (lf 630857) (lf 1121531563521802424) (lf 10403111059)) (node (lf 120407060603027) (lf 15101206673) (lf 3178821) (lf 120407060603027)) (node (lf 783718705347707014) (lf 136904298930329) (lf 95667980976156) (lf 783718705347707014)) (node (lf 1396146674501730326) (lf 108807456308923179341512744) (lf 136353804124246) (lf 1396146674501730326)))) (node (node (node (lf 11208302727) (lf 136901614297269) (lf 925799) (lf 16107044966)) (node (lf 47830836371475) (lf 99135754527527676485877768) (lf 1139544861982818492) (lf 47830836371475)) (node (lf 1302559) (lf 14295916693) (lf 3391835) (lf 1302559)) (node (lf 837765199746654370) (lf 68725987057755) (lf 12886237248) (lf 837765199746654370))) (node (node (lf 10403045515) (lf 138001260044443) (lf 2007157) (lf 10403045515)) (node (lf 100615985488007) (lf 119860459298954) (lf 3277079) (lf 100615985488007)) (node (lf 864778000343957648) (lf 1108004270019068102) (lf 3506547) (lf 864778000343957648)) (node (lf 16174669993) (lf 139103322218701) (lf 131953073193006) (lf 16174669993))) (node (node (lf 96217938911371) (lf 139100906021037) (lf 1693419988130267224) (lf 96217938911371)) (node (lf 50029859676187) (lf 13557612686) (lf 3424567) (lf 50029859676187)) (node (lf 1876137) (lf 119311441764505) (lf 10939990040) (lf 1876137)) (node (lf 12685058227) (lf 958565) (lf 12885737536) (lf 12685058227))) (node (node (lf 14161240211) (lf 1876169) (lf 16980598971) (lf 14161240211)) (node (lf 102815008776339) (lf 6107619411) (lf 3293509) (lf 102815008776339)) (node (lf 3825541159) (lf 1558296054712582170) (lf 10469818396) (lf 3825541159)) (node (lf 100617327796375) (lf 1117020815994978472) (lf 131956025983066) (lf 100617327796375))))) (node (node (node (node (lf 1204359) (lf 1107986675685179542) (lf 7181459531) (lf 15033253984)) (node (lf 99516071190675) (lf 1630279) (lf 1711436585662906428) (lf 99516071190675)) (node (lf 120409073868947) (lf 120410819158163) (lf 3424585) (lf 120409073868947)) (node (lf 15637749927) (lf 121510733373595) (lf 10603487262) (lf 15637749927))) (node (node (lf 13355901063) (lf 7084382990303170461848) (lf 1974385) (lf 16912449642)) (node (lf 87421443301523) (lf 14564335817) (lf 3260675) (lf 87421443301523)) (node (lf 10671546511) (lf 9003002018649834406036) (lf 3375457) (lf 10671546511)) (node (lf 12684992683) (lf 68725987057693) (lf 1335398) (lf 12684992683))) (node (node (lf 13624500363) (lf 1126002723126591642) (lf 139104933028053) (lf 13624500363)) (node (lf 7896026205551489900690) (lf 15906480331) (lf 3440927) (lf 7896026205551489900690)) (node (lf 352291) (lf 53332287348821) (lf 3187075) (lf 352291)) (node (lf 1466419) (lf 8265136760400524181660) (lf 123157516910646) (lf 1466419))) (node (node (lf 11745222791) (lf 175926223011896) (lf 136905775554777) (lf 11745222791)) (node (lf 32437673615371) (lf 15101206733) (lf 3350935) (lf 32437673615371)) (node (lf 1368103) (lf 119311441666201) (lf 123155503644696) (lf 1368103)) (node (lf 16443187381) (lf 7047274567) (lf 835651) (lf 16443187381)))) (node (node (node (lf 1335443) (lf 35737953558569) (lf 68726792478765) (lf 1876070)) (node (lf 117108525703317) (lf 14430036103) (lf 139104664527069) (lf 117108525703317)) (node (lf 8043618172539944263818) (lf 119860996235410) (lf 3359063) (lf 8043618172539944263818)) (node (lf 15637749897) (lf 990912328639266970) (lf 15369224222) (lf 15637749897))) (node (node (lf 9740205152083120300038) (lf 1414163272303001626) (lf 16175177937) (lf 9740205152083120300038)) (node (lf 100615985504407) (lf 8560262142083443769480) (lf 3416479) (lf 100615985504407)) (node (lf 12953313437) (lf 1540279456911376406) (lf 3514795) (lf 12953313437)) (node (lf 1433647) (lf 139103053766869) (lf 16644333688) (lf 1433647))) (node (node (lf 17043571204107) (lf 35738222026781) (lf 1117027413064843444) (lf 17043571204107)) (node (lf 1253401) (lf 15906611405) (lf 3227941) (lf 1253401)) (node (lf 1466531) (lf 66526426882073) (lf 3416479) (lf 1466531)) (node (lf 100617462112403) (lf 193520556769360) (lf 136351656640566) (lf 100617462112403))) (node (node (lf 1812127763) (lf 581699) (lf 136904835801273) (lf 1812127763)) (node (lf 87421711769739) (lf 16174948553) (lf 3506497) (lf 87421711769739)) (node (lf 100617059377319) (lf 136903762026649) (lf 136349643374616) (lf 100617059377319)) (node (lf 31339772698647) (lf 66527500755017) (lf 14362132566) (lf 31339772698647)))) (node (node (node (lf 4764917767) (lf 66524816023593) (lf 1080994217999302828) (lf 16644874360)) (node (lf 47830836387863) (lf 5973352521) (lf 1139548161054703804) (lf 47830836387863)) (node (lf 10478164998020038606868) (lf 14564368595) (lf 3539287) (lf 10478164998020038606868)) (node (lf 102816082665643) (lf 1810525) (lf 11678277678) (lf 102816082665643))) (node (node (lf 5033287691) (lf 103916399583387) (lf 203417436569682) (lf 5033287691)) (node (lf 100615985488019) (lf 14698520779) (lf 3383707) (lf 100615985488019)) (node (lf 15101075615) (lf 119311441649815) (lf 3285391) (lf 15101075615)) (node (lf 96218744414351) (lf 139103053766813) (lf 123156980039726) (lf 96218744414351))) (node (node (lf 9731956871) (lf 103916399665309) (lf 16577650871) (lf 9731956871)) (node (lf 7969822186296669536392) (lf 114362766901390) (lf 3244331) (lf 7969822186296669536392)) (node (lf 1482915) (lf 103972048106303450790821912) (lf 9664544784) (lf 1482915)) (node (lf 837768498751226002) (lf 7181492323) (lf 12483117114) (lf 837768498751226002))) (node (node (lf 12013723795) (lf 11953940565911115726914) (lf 1121531562716496056) (lf 12013723795)) (node (lf 102814874558603) (lf 16174948497) (lf 3195205) (lf 102814874558603)) (node (lf 819747502366670982) (lf 136903761928345) (lf 102265050841116) (lf 819747502366670982)) (node (lf 1396146124410372118) (lf 136905372803273) (lf 15369715802) (lf 1396146124410372118)))) (node (node (node (lf 13355786375) (lf 136901614297257) (lf 925743) (lf 16643981414)) (node (lf 30238650327047) (lf 14027399367) (lf 2056439) (lf 30238650327047)) (node (lf 157232243359766) (lf 14832836821) (lf 3440987) (lf 157232243359766)) (node (lf 783720904639398026) (lf 53332555816989) (lf 14362632278) (lf 783720904639398026))) (node (node (lf 11476787339) (lf 846779546229620890) (lf 8389599349) (lf 11476787339)) (node (lf 118208171532423) (lf 6241787981) (lf 3522841) (lf 118208171532423)) (node (lf 1008911880251736208) (lf 1108004270019068054) (lf 3252619) (lf 1008911880251736208)) (node (lf 16174817455) (lf 123709890863261) (lf 138550143057966) (lf 16174817455))) (node (node (lf 10671480971) (lf 139100906021021) (lf 1693419988130267192) (lf 10671480971)) (node (lf 50029725442067) (lf 1712209) (lf 3359035) (lf 50029725442067)) (node (lf 1482925) (lf 123709622509769) (lf 100065759117336) (lf 1482925)) (node (lf 12148170901) (lf 1908965) (lf 12885770304) (lf 12148170901))) (node (node (lf 14161436819) (lf 1745101) (lf 16846119099) (lf 14161436819)) (node (lf 120407194820755) (lf 6107586579) (lf 3342661) (lf 120407194820755)) (node (lf 7046766631) (lf 1558295504352788506) (lf 10469851164) (lf 7046766631)) (node (lf 135801968320663) (lf 7315742819) (lf 136354072559706) (lf 135801968320663))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb62316c2a70509 0x16e2317c2dd053e 0x16f2318c61d083e 0x16f6318841d084a) (w 0x13a4261c5530985 0x18ce1aa85688c63 0x47a31ac63104d5 0x12d4278463781d6)) (q (w 0x181231cc26d09e3 0x13ba319c61f0c66 0x18ee264826d0966 0x13b431ec5450a85) (w 0x1906136845f0c7f 0x14aa1b3c3670509 0xf3c2a186438a8a 0x130c293464588c2))) (q (q (w 0x137e2a984de8c8f 0x18b2324c02105b5 0x193616d864b8586 0xbae17582f10509) (w 0x18da25ac4b50995 0x24c10244cb8146 0x106c210861c8c9f 0x187607581208837)) (q (w 0x4a2326c64d05b9 0x84c0f846518182 0x99e12882668ca7 0x195614f82a70681) (w 0x13a232bc0950245 0x196e116865989be 0x192a32ec25104d2 0x115c250464b862e)))) (q (q (q (w 0x15342a785288cbf 0x198e2cf80108cc3 0x13bc296c52f0a59 0x1372333c3cd0ccb) (w 0x191c1e644dd8962 0x15342a784ea8c8f 0x146a335c26b0cd3 0x19b6293851b8aa6)) (q (w 0x1314270c54f09c1 0x16862d080108cdf 0x42333c66704d5 0x167400846718b62) (w 0x168e2d180108b3b 0xa122cdc59b0021 0xa12339c3ab05da 0xe4a33ac3bd0772))) (q (q (w 0x19de23d83b3056e 0x9aa1b3c35d06cd 0x2c08646798cca 0xb9c142410d821e) (w 0x19ee2a984da821f 0x9aa33ec63f08c1 0x115c102467f89e2 0xf841f184948d03)) (q (w 0x1a162a285128d07 0x1a261978687898e 0x131a287c5530a1d 0x1664008468b89ba) (w 0x1a361d982848b33 0x173a347c1c903ed 0x171e2e385c30696 0x1532348c50f0a4d))))) (q (q (q (q (w 0x12cc26446938a9e 0x13261b484748967 0x167e2f6859f02c9 0x125a27ac4f504ed) (w 0x5922f6c3e107c6 0xfd22d8c6190b62 0x134230cc41f084a 0x1282256c151095a)) (q (w 0x1e41c844d188fa 0x1a5e08281288d2b 0x82234cc309067d 0x4a234dc14b029e) (w 0x1a7e080869d80ba 0x8ba350c0690251 0x11ec25046a38392 0x1a9e2a7851c8d4b))) (q (q (w 0xbf41bd45118a22 0x1aae14882da8d53 0xbf42fc46ad80c2 0x94412785848d5f) (w 0x1754127857c8d63 0x1ad60cd81b88d67 0x48a35bc4230bad 0x165c008463b8c76)) (q (w 0x115c34d80108b2f 0x1ae6182833e8d37 0x52c0ba435d86ba 0x108420e862282eb) (w 0x1af60f081d68d77 0x17542c880db0af9 0xf7c1f184728d7f 0x2a40e982048d83)))) (q (q (q (w 0xa9c16182f88d87 0x181a362c2db05ba 0xbe22dbc5b70846 0x1182363c27b04fe) (w 0x12c62588543087e 0x14e22a1c2c30579 0x10fc24345398aa6 0x12be257854d0aa7)) (q (w 0x1536243866904d1 0x1062334c54108c5 0x78c12146c987c2 0x1b3624f86cb83b6) (w 0xc26685470945 0x110423046cf82a2 0x14ee2a7853a8883 0x1b4630f84530bdd))) (q (q (w 0xa369c4e904d5 0xa42251c4a50946 0x9c16d44a5853e 0x3fc34a81288dab) (w 0x129416c4695893e 0x6940d044a585ba 0x7240f946d78372 0x13a425b84db0db3)) (q (w 0x6e225bc25104d2 0x136e36b814b029a 0x1b5e10882130add 0xa1236dc1050721) (w 0x84c13646dd85de 0x59c0c881b88dbf 0x10f412484988dc3 0xebe1d7868c8dc7)))))) (q (q (q (q (q (w 0x6e2346c1070721 0xc32372c4db0086 0xbbc16d46e78636 0x1bae21784168dd3) (w 0x19ca286c5470a19 0xbcc1ea46738752 0x178e10a85e28ddb 0xa12377c38b0251)) (q (w 0xc7c14246f18756 0xb2c32a833f0de7 0x1bde03482d88deb 0x71237cc28b05a9) (w 0x192c1a046fb82be 0x10cc0c583fc8c97 0xd641af82848dfb 0x1c0614783428dff))) (q (q (w 0xa121b8c3710509 0x79c22847038632 0x1bc2382c47108ee 0x11fc25046f18752) (w 0x1c2618c830e8e0f 0x11c423a818d07f5 0x43e176810e8e17 0xb52386c06905b9)) (q (w 0x6140ba470f85e6 0x15762ae80108e23 0xc320a9c1530021 0x19e41e54713862e) (w 0x11c40c684748cf3 0x1c5604b811e831b 0x131238bc1cf0409 0x19bc090454f8a9e)))) (q (q (q (w 0xcfa38cc251045e 0x19f4134471b86c2 0x106616784188cfb 0x1472348c691079d) (w 0xdb4142451d8a9e 0x864136436d86e6 0xdae1b5837086e7 0xdc621981ab0831)) (q (w 0x10660f081eb0481 0x1a222a7c0db023d 0x1c7638a8097069a 0x6e238fc39d06f9) (w 0xf416c47218306 0x19b41e54723808a 0x139c284472586f6 0xad600182b50956))) (q (q (w 0x47c284c68b03e5 0x144c32183ca8e4f 0xcb434381228a27 0x28c344811e8c87) (w 0x16fc12f85748d13 0x9da2bac39d073e 0x10ac23844ff89fe 0x145629785148b7f)) (q (w 0x1ca616c802305a9 0x1ca4148472b85e6 0xd841ea472d85aa 0x1cc633683cc8e5f) (w 0x81a399c0a3023d 0x1e410247358312 0x13e627c82768e6f 0xdf239cc2b10e59))))) (q (q (q (q (w 0x13f413b473b81d6 0x1486297852089fb 0x7ca39ec1090729 0x18fc13441f38146) (w 0x1d0616f83ce8e7f 0x5e20ebc14f03ad 0xf8c22741798296 0x11461f18450889f)) (q (w 0x6720eac14f03a9 0x5340d0419d829a 0x67e0a6819e8343 0x105a0bbc14b02ed) (w 0xf7c1fd441787c2 0xff61ef83fc87f7 0x65235ec14f0d79 0xf641fa4195828e))) (q (q (w 0x5260a481ca87eb 0xc020e5c3db0821 0x5140b6427384e6 0xa26137828882db) (w 0xd72180c3d90c31 0xf84375435d8156 0x9c613882b487b3 0xa15ac4a90005)) (q (w 0x129c00144118956 0x129e26681508007 0x9da0a8c4cf02a1 0x13ec13b44a989ee) (w 0x1514283829c84ef 0x12ae29784c0853b 0x134a25fc4f3097d 0x152425444c18a8e)))) (q (q (q (w 0x54629f81508953 0xa266c53f09f1 0x14dc13b40038a6e 0x133e292850284ef) (w 0x13f215ac5250569 0x139c20844d38a4a 0x52e0a580108823 0x420abc1570021)) (q (w 0x53c008414d829a 0x5560aa8010829f 0x42273c5890021 0x16b400844f38b4e) (w 0x13e62b9801089ef 0x4227dc5af0021 0x240b240118b56 0x3600681648013))) (q (q (w 0xf62007c00f02c9 0x143564165859a 0xf6614382d4859b 0x53a27ec1ab0d91) (w 0x822281c00d0012 0x101424545078e22 0x1a9c349823106fa 0x1474090423189c2)) (q (w 0x122e15b872c880b 0x1cca292c63d08c5 0x104c37e452f81ba 0xb5402082bc8a6f) (w 0x13f4219453f85b6 0x12640d684168a8b 0x9b431f8462835b 0x151e21983ed082f))))))) (q (q (q (q (q (q (w 0x148a2a4c0070221 0xadc16c45738cfe 0x169e17985bc8b13 0x16ae17e873906f1) (w 0xdea2d6c4210b75 0x16b42dc451d8a3a 0x10dc20184828b5b 0x1aaa201c69306f2)) (q (w 0x121a2d7c041000a 0x10fc1d082550cd6 0x19ae12f84988c33 0x1182327c1c70c9d) (w 0x13c42a082690dc6 0x14d22a0c5170a1e 0x68e0d181cb09a6 0x130c0e5c4e906e5))) (q (q (w 0x6b60d684948a6b 0x11d2355c4470929 0x1ab6243820b087a 0x125424d81eb089d) (w 0x6060c083f4889f 0xf161e183c50509 0xc3a364c21904d1 0x1b8e1a0833d00f2)) (q (w 0x1bae06e840506f9 0x1c46151829f0865 0x60622e818108c1 0x121c330c6610795) (w 0x9a433283ca8e73 0x1d0e12786788ccb 0xc32323c647023d 0x8123a2c39300fa)))) (q (q (q (w 0xec4142474780f6 0x135c0ca43b1876a 0x104c24a415182a2 0x81c0ed81d6832b) (w 0xd6c14243b58412 0xdbc142435b86ca 0xb2c31644d786ee 0xfdc382462d863e)) (q (w 0x1d141c6470584f6 0x1d26128826a8e8b 0x1d2e224821d08e5 0x11243a6c2590931) (w 0x91403d81d48e9f 0x7ac22847518482 0x1d5612886788ea7 0xa123abc095023d))) (q (q (w 0x88423a47598596 0xde415883d88eb7 0xf66287851b0656 0x1d7616a82a10e59) (w 0xa223afc2b70e89 0x1044138850504ea 0xdec00b803900de 0xe6196832b06f2)) (q (w 0xd02037c44b08e9 0x1c2a13ac28f0c92 0xa12324c27b088e 0x1542cb47618636) (w 0x9fc3af405780ae 0xebc35582848b2f 0x5c14446ab88f6 0xe2144c32d0656))))) (q (q (q (q (w 0xa2c371403985fa 0xfc16c475f84f6 0x10e40e386808ec7 0x1d9e05181228ecb) (w 0x10ca1ecc2fd07b1 0xba436e4769858e 0xbbc1fb85448dbb 0xbbc37c476b850a)) (q (w 0x1db631c85308df3 0x13f23b7c28b0a7d 0x1da42a244fd858e 0x13f627e86fc8ed3) (w 0xe2381c2c50e05 0xf2c293850f0a36 0x1016202837a8073 0xf3a0a4c4d90291))) (q (q (w 0xb4c1c744d98696 0xc1c1c847718686 0x1dd618b830e8ee7 0x113a28ac5150a79) (w 0xcb2227c27f0826 0xbf4195453d85fa 0x19f621f867c8eef 0xbf41bc85110661)) (q (w 0x122e13c848a8ef3 0x1dee13c82a10a7d 0x10ca3bec4530ebd 0xdaa3bfc285059e) (w 0xeb437642e785ce 0x12be25785288f03 0xc8422847838796 0x1154250432188e6)))) (q (q (q (w 0x1ce61d387388f0b 0x12c61e584b10a55 0x11da024c2c90091 0x1e40a5478788aa) (w 0xa3c1a04789804a 0x1d561ce87548f17 0xf3a3c6c39d0071 0x1e4610c878f8eda)) (q (w 0x19e23c9c19b0489 0x1c923cac255074e 0x8642e7479785fa 0xd54058855e8f33) (w 0x171e1e485cf0b8e 0xa3c1a083170c99 0x86433245cf8e02 0x39c208466586aa))) (q (q (w 0x764243479b81ca 0xa120ecc25304d2 0xf54129c3bf0776 0xefe1cf87428777) (w 0x1e7612281dd048d 0x172a369c24f0da5 0x17323cfc5cd0842 0x342cc47a18842)) (q (w 0x1e8e00485c9001e 0x4a23d2c2510aa5 0xb723d3c0ff014e 0x5dc0dc47a980c2) (w 0x100424247ab8e42 0x1eb60e0813e8803 0x126a346c47f0d19 0x94433e47af88fa)))))) (q (q (q (q (q (w 0xc7c18b83908f63 0x1a416d47b3893e 0x1ede01382908f6b 0x19b61e5866d06f1) (w 0x14461bf85110655 0x5da2e4c5c90f45 0x1ec1204187830e 0x37409047a3848a)) (q (w 0x11ec1d783908f73 0xcf43c483408f77 0x1cf623f873c8f13 0x1ef60d481dd04c9) (w 0x1d623dfc077029d 0x1d661ca83930632 0x1eac0bb81590341 0x1f063d5804309b6))) (q (q (w 0x1c342a1c54305b5 0x1c3432582da8f87 0x6e2325c28f0e02 0x192a3e2c14d0296) (w 0x50a325c069017e 0x11c3d547c7837e 0x1b3a3e5c2d90f93 0x7240f846cf87e2)) (q (w 0x141e283868083e3 0xb7416c829f0eb1 0x6140eb8204853f 0x5d61da817502b6) (w 0x61618b83330c99 0x1dba199c4910ea5 0xc32326c2790caa 0x1d661c987538632)))) (q (q (q (w 0x2c064476f8e7a 0x1d641ca47cd800a 0x80c05e87be8eb3 0xa3437447cf840e) (w 0x151415182da8dd3 0xbbc14847d185de 0x1f5616282bc8fa7 0xa423ebc2a30521)) (q (w 0xfdc21947d98542 0x41423f82468fb7 0x1f7e0cd814c8fbb 0x139a1c2c3850e11) (w 0x3c2c78009001a 0x3c2ce44e78b1e 0x163e2ed8009001a 0x912185c3190615))) (q (q (w 0x1612384c1970352 0x15622c2c39d073e 0x15922acc58306aa 0xed22c1c5ff06aa) (w 0x18c09445ff82e6 0x8223f1c0bf0fc3 0x18023f2c45702e6 0x16162c28579074e)) (q (w 0x6e2289c5130a79 0x902300c4a1047a 0x6ec27347e784b2 0xebc1e344e7837a) (w 0xc941e282cb0cea 0x1fa62108590878f 0xf1e24b83c70935 0x11f42248259092d))))) (q (q (q (q (w 0x1fa63f48592892f 0x12523f5c21f0f0d 0x11408947ed8856 0xa44162853e8fdf) (w 0xd3c2b347f18e5a 0xd34305434f8696 0x158a1a7c34f0ade 0xfea2b3c5eb06aa)) (q (w 0xdfa2b7c2a90862 0x159c2fa45eb85fa 0x1a6c3314567869e 0x181c1a6856a8beb) (w 0x80c03b81d68c17 0x1843e547f3840e 0x14f428a843a8f97 0x15bc16d451585fa))) (q (q (w 0x9e43e847f58fae 0x9e415e862e8fa3 0x4a40db82468fef 0x2dc0e98205093e) (w 0x9140cd87be8ff3 0xec02547bf8486 0x1fee22682848097 0x5923fec24f0ccd)) (q (w 0xc9419941658356 0xc9603e83848357 0x15a024c03b0091 0x11543a5405780b6) (w 0xe1623e874e8667 0x140a3a5c02902ed 0xbbc3ed4503801e 0x1f6e06187e48e9f)))) (q (q (q (w 0x1dea13ec27d0e09 0xa0c3244705854e 0x141e22b85068c93 0x32a3bdc0050f95) (w 0x1df2063c0c7000e 0x1a43e140cb86ca 0x1f0e39087f48efb 0xe1e02283870579)) (q (w 0x1e5a3e5c2550a99 0x15223cbc39f01c6 0xa40c34549800a 0x1bdc3e9870c8fcb) (w 0x1fd63fb82908fa7 0x11c25247ff8efa 0x200e03286e89003 0x1f3e3e781730295))) (q (q (w 0x201605b80bd0f89 0x1b520f5c1eb08e5 0x3c3e2447380ce 0x3400784fa900f) (w 0x1d1a27dc6170012 0x1f3c40286a1016e 0x1d4085461780d2 0x1d1e05a86808217)) (q (w 0x52a3e7c1cd0a05 0xf4c3ae4809801e 0x95c0e6823e87a7 0x2036079823e9017) (w 0x940b887cf0409 0xd0c15086f2901f 0x7342284343867e 0x204607b880a8de7)))))))) (q (q (q (q (q (q (q (w 0x11e2340c0bb0d01 0x90a0d5c1ab07a2 0x12621e8c47d04b2 0x24008481388f6) (w 0x2056309800f001a 0x205e00780090299 0x80a40cc4230021 0x108c30d481b839e)) (q (w 0x207e2d6881d884a 0x48430e80db0af1 0x175c21085d49043 0x20960df881e9047) (w 0x11e2413c4211029 0x2542b1482989ae 0xe7c2d0482b8146 0x3c00484f90b46))) (q (q (w 0x242d144f9801a 0x15da2d1c00d001e 0x25c2e1457781ba 0x168a2e1c82b0abe) (w 0x2427945a38c06 0x20ae307800d001e 0x20b61f183df08e1 0x214069482f893e)) (q (w 0xe941d184fe810b 0x206e40d87f281a7 0x482418c06709b5 0xaec16c479b8f36) (w 0x128a41ac0551067 0xdd423a483781ce 0x17c421085ee9073 0x20f60b386529077)))) (q (q (q (w 0xb6a251c09f0945 0x43c1ea483f8e96 0x210e20484389083 0x1a8a422c0d90d45) (w 0x211e13584e909be 0x20da424c1650939 0x26c251483781ca 0x128e1ce84868137)) (q (w 0x1632425c4470db9 0xd141ea458d8b86 0x1d1623d8744909b 0xd5e254851906ad) (w 0x137c31b864f045d 0x3ac13584e90986 0x193e05486628a33 0x186a3f9c16f0fe5))) (q (q (w 0x9a220dc41b0d76 0x108400846bb8426 0x19c0dc484f89e6 0x91c0d3826490a3) (w 0x13a413641a78486 0x187c210862490a7 0x215e33d885290ab 0x18c613686310241)) (q (w 0x1c8242cc4230b59 0x1c242d6485b80c2 0x217e0df85ac90bb 0xc2430c34b0795) (w 0x1e642af4863855a 0x178c2b047998dae 0x2642ad45e38dae 0x205a2adc3290b86))))) (q (q (q (q (w 0x88c23a46d7801a 0x52e0a58202902f 0x21962c080dd0bf9 0x68a090c6350241) (w 0x68e24184870582 0xf4600687cf07a1 0x11d20a5c14f0295 0xe742fd44878de6)) (q (w 0xacc1bf46f38c4e 0x69436b40e981d2 0x182620f860890cf 0x3c00680090b41) (w 0xd5431545f78bee 0xd342b445718ae2 0x14f434386368c57 0x16942f3878c8d0f))) (q (q (w 0xe3a3c6c5f90c42 0x24404486981f2 0xf1424e4809801a 0x1c5e054871690d7) (w 0x15e62a786370af1 0x17c2436c2bb0295 0x17c094486f8c16 0xe1e162838690e3)) (q (w 0x1fe22adc1ed0ab5 0x2dc0a647f981fa 0x1ddc2f24873817a 0x113c3fd45e584de) (w 0x58c23d83af0932 0xd0e192834290eb 0x100e353853b0805 0x8fa2a7c0970a9d)))) (q (q (q (w 0x38c2fc4877838e 0x74c0a748798afa 0x526001814890f7 0x188631384210c41) (w 0x15a42be854f0b21 0x15fa2a7c5ef0baa 0x17ea2bfc57d0842 0x15ea43ec5f90842)) (q (w 0x6cc16c457b8ab2 0x1fce0ad87f290ff 0x106a440c0db045d 0xd2c2d14883904a) (w 0x1a0227dc59f09f6 0x65c36b45a383a6 0x131c1f38524910b 0x1a6605d86988a4b))) (q (q (w 0x74c05b87f90401 0x74c05d85068ff3 0x17d605a85f4910f 0x19861ce86610945) (w 0x2226104807f0769 0x11f4122825d07a1 0x222c0cc83d09117 0xa2c33b82848333)) (q (w 0x90c0e9814c87a3 0x2d43274677848a 0x222e35986788c9f 0x20ec446c457067d) (w 0x1572447c3450696 0x1572327c0750c9e 0x149c3a045f58bea 0xdfc143851b05b6)))))) (q (q (q (q (q (w 0x1294158837f8a22 0xf3c21484168a23 0x33c11444298eda 0x17d40a5815302ae) (w 0xe42114c32908ae 0x97c33b4741876e 0x2dc350489188fa 0x1c54292871c816f)) (q (w 0x4c01b86ce8a4b 0x187431b837d08c6 0x92c25a851b0c7a 0x14c4293852b049a) (w 0x86407583cb0cca 0x110c25f80848ccb 0xb941e786450a62 0x12ec208804f005e))) (q (q (w 0x9dc27f850b0972 0xfc41f784cd0952 0x187431b8013082e 0x19941cc839b0432) (w 0xd9c3af82848027 0x1942017c45706ba 0x10842ef408580ba 0xdcc2b142778bba)) (q (w 0x13c42878287065e 0xbdc298852705b6 0x2bc2b381430796 0x220c02f81290126) (w 0xe7c2bf40af8792 0x2be057887d05cb 0x144c28a857510ed 0x16e42dd85b307ae)))) (q (q (q (w 0x4ac0498567103a 0x17c2528129008e 0x11f42d8435d8792 0x7f42898247073a) (w 0x24c0dc88110b3e 0x4a4023885b0376 0x159c02f84a506ba 0x220c13b80af0256)) (q (w 0x17da0fec3c90836 0x17439088110376 0x10942da435d8336 0x2bc0fe85f906ba) (w 0x1fa420d888304ee 0x1fa402f8650815f 0xac43d440af815e 0x146c3bb8379050e))) (q (q (w 0xbf41e585270a1e 0xd763d6881e83fb 0x47420d83c91106 0x11c3b140af815e) (w 0x216c0dd800c87af 0xfbe0cd84210c26 0xfbc42d81bb1055 0x106c40f819b1022)) (q (w 0x221c11440af815e 0x22441cf857c87df 0x17bc1a5878d0072 0x109421185a50bce) (w 0x2bc44185ad07de 0x10dc1f5861a8073 0x143c29c84030eee 0xbf41e585270a52))))) (q (q (q (q (w 0x20ec310839d087e 0xfc61a5883a87df 0x161c00143ef87de 0x29410584bd0ff2) (w 0x19dc12486c904d2 0x37406f8017109e 0x1c942f2877701c2 0x144c17e84f10a1e)) (q (w 0x20ec2bf85310a4e 0x11f417281ed0796 0xe405783ef04ee 0x2bc1f788911106) (w 0xe74258400387e2 0x17a40d140398c42 0x10fc20183cd0c22 0x1a4c2968621073a))) (q (q (w 0x9dc13684eb09de 0xd441a9833f05f6 0x115c2138039068a 0x13442d1820b0176) (w 0x220c00184570452 0xe43e80af0836 0x2962c9812b0ad5 0x10842c8812b0ad1)) (q (w 0x12d431b8373014a 0xd2c29e851709e2 0x184138837e814b 0x164c050809d01d6) (w 0xce01984210b52 0x164407580610a21 0x294049869d0066 0xbf41cf839b0afe)))) (q (q (q (w 0xd2c411827703fa 0x85c13640339076 0x2be29a8636814b 0x15a206fc5930ad6) (w 0x37c2108591015e 0x2be13b8093016a 0x98404883c30235 0x1d54006857f0c42)) (q (w 0xae40dd8285077e 0x24603082d90076 0x37e31386f30f49 0xcfc33283670ad5) (w 0x3ac39282fb05fe 0x17a430986110b52 0x15fc130884881c3 0x3840d1c397073e))) (q (q (w 0x37c0dd800d089a 0x1b741e785290d26 0x184c04882df05d2 0x8c206fc64d0842) (w 0x85e128839d087e 0xbec19f83670281 0x183c07583c90e4a 0x6ec006844d0346)) (q (w 0xf3c29482170c42 0xb7c17b82e90dba 0x37c307861b0122 0x19340b787e901d6) (w 0x115c00580af076a 0x207c20d8033010a 0x220c13b80031046 0x37e10d800c8123))))))) (q (q (q (q (q (q (w 0x70401881bb01ae 0xc3c18e816f0347 0x2d4326888f076a 0x1084309856b042f) (w 0xd541a284570016 0x183c10b86328463 0x115c04883450462 0x2c1e488830066)) (q (w 0xce20d881f0006 0x15aa048c5370509 0x9c631982178842 0xb9621f82510cc1) (w 0x1bf217fc2770c42 0xb5413c8281058e 0x1ddc14382818a7e 0x1a1429383cf05be))) (q (q (w 0x13430e84c70986 0x164c1a8c0eb0a22 0x106c40f8421016e 0xcc42788230696) (w 0xd9e001883b05fa 0xd9c05b83510b21 0xcc411884f05fa 0x20ec1a5841b103e)) (q (w 0xb9433843518006 0x1d92172c59d0b36 0x117423083e50416 0x149c29585390c7a) (w 0x17641ce843f0796 0x2ec44182ff0baa 0x9fc174809085ff 0x15ac29a801286cf)))) (q (q (q (w 0xd9c070802f073e 0x17a405b864d0b26 0x10842d486110c26 0x9dc05d806d084e) (w 0x1fca009c88308ae 0x2040e7882b0312 0xa14182833f0646 0x4c307864d06ce)) (q (w 0xc17f81bb1046 0x8a405d84570836 0xd44441881f0066 0x1b6413882a8027) (w 0x5bc0dd82710436 0x223c03f88890d02 0x8a405d801306aa 0xf24441835108ae))) (q (q (w 0x106c40f80330006 0x4e10c85248007 0x75c0f081dd0939 0xe001887c8067) (w 0x19da070c4250b59 0x220c13b41dd8f26 0x2c15d876e83c3 0x6c410042ff88fe)) (q (w 0x1e433e82470416 0x7841c8884f03a6 0xc23f81dd0492 0xc8c1cb87828647) (w 0xc23f81dd0492 0xc40f82ff0c42 0xd46384806c8647 0xd421b9c7830c41))))) (q (q (q (q (w 0x6f40cd8247039a 0xe44184822906a3 0x7741248373072e 0x11fc20d8883103e) (w 0xd42191c3230006 0x115c34c435188fe 0xdfc1a8822886ff 0x106c441881f1076)) (q (w 0xc8c1a583450006 0xd460de858e8647 0xf0e12483970cf1 0x1a0c42781bd001d) (w 0x115c1a882ff0786 0x6ec0ee82590d4a 0x220c23f8323103e 0x115c1f8841b0006))) (q (q (w 0xbfe00183230d4a 0x151415682ab01ad 0xc1c03982850dba 0xaec00882ad80f2) (w 0x1084309856b056e 0xaec156884e8647 0xc8c3078569056e 0x82c10c83910726)) (q (w 0x9441b9867d072e 0xab613b86211046 0x129416c83030db9 0xd4603f87368647) (w 0x184c191c0610645 0x183c19143c38842 0xe3c1a8814b0786 0x6ec40a4323893e)))) (q (q (q (w 0x10842b5886d0e2e 0x6ec0074351893e 0x183c2b4886d0e2e 0x8643f9832306a2) (w 0xdcc33e83970416 0x127c13b882304a2 0xc17f881f055a 0xab631088830836)) (q (w 0xe0c19181bb01bd 0xaec1e1860f0942 0x6f413880b5111e 0x20ec22b837f0452) (w 0xab41a2834b06aa 0x106c1e48883103e 0x1e6c28240df8006 0xab616d8289009a))) (q (q (w 0x9bc2d285d50b22 0xcb41958017050e 0x16c09f432385f6 0x1b7440a82db04c2) (w 0x213c24c8307037a 0xfac21b82bb087a 0xbec23d86830842 0xa4c156413f850e)) (q (w 0x213c18382850dba 0x4fc2d285910576 0x9bc14380170d42 0x14e4196832b0126) (w 0x14c429384b50a1e 0xe4c35284571076 0x11ec1c882fb0d06 0x4fc19540179046)))))) (q (q (q (q (q (w 0xbec35284571076 0xa8415280d6827f 0xa860da82da84df 0x8042b582a584de) (w 0x19a2156c20b0432 0xcac09f83e70a72 0x2dc14282ad0a82 0x1fc03c830700e6)) (q (w 0x20ec21082bb109e 0x1a0c1c986a508ae 0x9dc23d839105f6 0x18f418a8180827f) (w 0x133c26384a90a66 0xbec14483230a02 0x15a20c0c60d0bce 0x82c10c8201054a))) (q (q (w 0xa1414981810a82 0x1e41838073016e 0x4fc15d884f00fe 0xf2c1e782df057e) (w 0x109c1e48277002e 0x1a9422b883b0696 0x11ec34183930722 0x11ec17f8883089e)) (q (w 0x106c40f80df0376 0x1d0c2bf40178006 0xe5c1db82771046 0x115c41d834b002e) (w 0x220c17f80df0d4a 0x1b7416a40038006 0x37e12a857e802f 0x16141b9862104ee)))) (q (q (q (w 0x37e06f8620827f 0xc44180f7027d 0x6061f7887c827f 0x168c105803910f9) (w 0x220c09f81810452 0x15ec30c8560827f 0xcfc05a85650ae2 0x220c07b83f108ae)) (q (w 0xd541a280030792 0x193c4464289827e 0xd1400182890302 0x60609f83550696) (w 0x1884144c6190afd 0x17d407b827710fa 0xd540c0807d0622 0xc441813f0696))) (q (q (w 0x18841ce81fc827f 0x197c40f883b10fa 0x20ea0c0c13f0902 0x6041a582938cbe) (w 0x16820c0c13f0902 0x82c34042a585ca 0x1ec43e803907de 0x4fc0018883054a)) (q (w 0x1f444740398302 0xd5441d85f50c9e 0xc0c080390696 0x41c084884e8073) (w 0x9dc3ca857e827f 0x1ce20c0c0f90c42 0x9dc2bf843f0d62 0x213c07a86211046))))) (q (q (q (q (w 0xd720c0c13f0302 0x220c1e4810301f2 0xd2c41d837f109e 0x220c01c8181068a) (w 0x1ee201cc0030836 0x7f441d40f9809a 0x12842d6839f08ae 0x3dc43e881d0afe)) (q (w 0xe4001884f08fa 0x1c9417e883a81ef 0x15fc250839f08ae 0x3dc079847d10fa) (w 0x3de01c800301b2 0xa4a0c0c2290cc5 0x3dc1a5803908fa 0x7f6105820081ef))) (q (q (w 0x3de001813f01ed 0x21f441183bf0afd 0x4fe07b888304ee 0xc09f80ef109d) (w 0xcc0b18342827f 0x9b4105820503ae 0x2bc1e7853109e2 0xb7c174816508ae)) (q (w 0x208c13b8723094a 0x1fbc089803d10fa 0xe40018883027e 0x50a019c0f70836) (w 0x704141831d0346 0x3bc187816f0c5e 0xed40ba8045007a 0xf240608181111e)))) (q (q (q (w 0xd2c41d8457068a 0x20ac04681a2815f 0x6ec0de82310c1e 0x9c42d6862f016a) (w 0x1fbc089803d103a 0xd5441d80af021a 0x220c01983450696 0x3dc001841b0792)) (q (w 0x3540e081428067 0x115c3408507067e 0x3b403e807500f6 0x208c3cb857e811b) (w 0x3b4046883b10fa 0x1f4447841b0792 0x3dc001803300ea 0x7f4136408d9106))) (q (q (w 0xcac28b81b509e2 0x1fa2057c281050e 0xf3c29884b50c3a 0x144402680af05be) (w 0x208c13b85ad05fa 0x36441d887d103a 0x3dc046807d111e 0xcc03d80751106)) (q (w 0x502057c41b0006 0xf8420981c1005e 0xb7c3c7402f8a8e 0x16b4340820b005e) (w 0x234057881d04ee 0x1ec03a807d111e 0x106c1e488830066 0x1292017c0390006))))))))) (q (q (q (q (q (q (q (q (w 0xa42019c045007a 0x86c10082a104de 0x1084009856a80fb 0x15a429a854e8027) (w 0x1ec41d807d0026 0x1a0c007807100ea 0x3d42bf8743072e 0x364411888304ee)) (q (w 0xe40dd81bd08f6 0x106c07b881d0b5a 0xcc42780ff0fd2 0x1252009c02f0006) (w 0x4c36e844d02ca 0x1d0c1cb8683001e 0x213c07a81bd0afe 0x9dc2d681bb0066))) (q (q (w 0xc441881d1046 0xbc23d80f70836 0x115c35240038072 0xbc01c80030027) (w 0xd2c009883a8007 0xe01c802f0006 0x2152009c47b0e81 0xbdc41a402f8006)) (q (w 0x1c609881108073 0x20c203ac2b706d5 0x624442407b82e6 0x40c438407d8372) (w 0x2be03487c4811b 0x1dba06ac04105b5 0x1dca076c00b0212 0xd7c04840ef81fe)))) (q (q (q (w 0xf7c3b4409186b2 0xd8404840f589fa 0xf84219409185e6 0x1c8c1c940f787be) (w 0xc24346410d8576 0x44e15b86fe8223 0x1632076c2bb01d9 0xe0416b413f8ab6)) (q (w 0x60600282bc8287 0x1daa0d1c7cd0251 0x66c3d541d781ee 0x8a624f875083fb) (w 0x4a2118c6150509 0x178c2e0426f80ca 0xa4e075837a84e3 0x1faa150c4f10e91))) (q (q (w 0x8843a342a587f2 0xb5e416870a855b 0x532172c7310e75 0x115c10487db0176) (w 0x170c09f858a85ff 0x1d7407b8074827f 0x1f5203ac36105e6 0xc563f8872d000a)) (q (w 0x6e011801b055d 0x15da157c6f107a9 0x89a191c11f0c6e 0x73c34041e783ce) (w 0xcae05d86b8839f 0x1d821a1c0c30f15 0xd4623b847507ee 0x3120e9c1d31019))))) (q (q (q (q (w 0x53a1aac0050016 0xb721acc85100c2 0x96c0e9435d8a86 0x69e0ea81a683a7) (w 0x16b212dc6010251 0x11543ad435f837a 0x34004880686e7 0xaf443f819e86f7)) (q (w 0x20020cfc1a507ae 0x6740d0800500c2 0x127c21583c6833b 0x12720d2c47508f2) (w 0xfdc216846d062a 0xe0e0c4847886ff 0x88c23c43b587f2 0x6e00d86e88787))) (q (q (w 0x14fa1e4c1b90b59 0x6043ae43df8546 0x60629f835b0fb2 0x113a138c79904e1) (w 0x20bc34143e1877a 0x126424f85be87cb 0x127c3f643e7893a 0x2442743eb88f2)) (q (w 0x11241f7c00f001a 0x11dc23884150312 0xfba1f8c0f70866 0x100e1f883f901ee) (w 0x100c20bc1bb103d 0xfc421684968807 0x10b41f844238806 0x10ae1d78812884f)))) (q (q (q (w 0x20843bd804d09b5 0x16b413684e90986 0x1fa440e882304ee 0x1dec03484da886f) (w 0x12741e28437103e 0xdfc13a8177084e 0x10ac10e820b07f2 0x100c224847503c6)) (q (w 0x108c07b83f107ee 0x12542d787d486ff 0xfdc232842d0e5a 0xfc61bf8453093e) (w 0xb4e16981b9103d 0xb62201c63b04ed 0x4fc201804d05a6 0x14fc0ad874b0fd2))) (q (q (w 0x67c22a82230416 0x11e422984330826 0xb4e224837f07e2 0xb641c381a30579) (w 0x1a402c81c28347 0x88c24c82d30346 0x56c224847903c6 0xdfc2298455093e)) (q (w 0xfc42198413082a 0x68e034881e80b3 0x140e1c7ab103d 0x213a169c2d9057a) (w 0x6f40308423801e 0x3dc011881d0b5a 0xb4c209853f082a 0x164209819f08aa)))))) (q (q (q (q (q (w 0x8e1bf83f10866 0x3c34a848f0769 0x111c1da405981ee 0x3dc3748009050a) (w 0xb6415d8059109e 0x68c1bf84530916 0xebc07740598046 0x68c0e140ef850a)) (q (w 0xfdc23c86cb0342 0x3dc0ab80ff01de 0x8c2458455093e 0x164224837f08a6) (w 0x68e02f883281df 0x7a401386ef064d 0xa141d7842b05b6 0x3bc401872900ca))) (q (q (w 0x122c07b80590892 0xdfc01181a308a6 0x3be3a786aa80b3 0x240f1842d08f1) (w 0x111c1da881301ee 0xc1c19342d3882a 0xb4c21181e902ae 0xaec2238813076a)) (q (w 0x10543968285075e 0xdfc229848b01de 0x6f440f42d381ee 0x3dc086884f001e) (w 0x108a086c415093e 0x43424783b5001a 0x202086c41501ee 0x100a183c381070e)))) (q (q (q (w 0xc1e18382d9009a 0xc3439182bb0729 0x4fc063830702ae 0x7940f182230932) (w 0x112423c820b03b6 0x9ec1fb801b021a 0x105402c87e905a6 0x114c011848b01de)) (q (w 0x3dc1bf849f08aa 0x181421086068037 0x13bc29683cd0047 0x436134827680b3) (w 0x163a0edc26300d9 0x13c40d4824904d6 0x8c16f83cd0a62 0x15fa0f2c01b05e6))) (q (q (w 0x208c0868277049e 0x11f40d280590416 0x105436e83c7088e 0xbcc17782df02c2) (w 0x111c1f3405980da 0x98e17786dd078a 0x164131882f0bd9 0xe0a02cc01b03ca)) (q (w 0x5741fc86dd088e 0x174a02cc01b00b2 0x10c423c41e58646 0x1124183c1e305a7) (w 0x7962bc81e48647 0x79424b86cd0b7d 0x12d4224864701b2 0xc9e16f83cd0a62))))) (q (q (q (q (w 0x24c09f84530de9 0xdfc193802286ff 0x69418c8223043a 0xc8c131842b07ce) (w 0x58c22487e90dba 0x6c17982ef00b2 0x6961f1884a80b3 0x89a131c3eb08e9)) (q (w 0x4320c4c1e30312 0x9740f284c309d2 0x62411281db09f2 0x4360f1820b0492) (w 0x6260ed81a909f1 0x6341128453027d 0x1fa40f1810d0312 0x43421780ee821b))) (q (q (w 0xf9c13182f305d2 0x1b2077c397034a 0x78c07782a50352 0xe5c0d283e704c6) (w 0x6c02c839707ca 0xe5c124866680b3 0x176c34186030bda 0x3bc18383ee81df)) (q (w 0x12441da82df05e6 0x10bc1e3410d8352 0xb7c17980ef05de 0x10bc24a40ef821a) (w 0x69413184a108d2 0x141ae40ef81de 0x6942188470821b 0x6e00d80ef093e)))) (q (q (q (w 0x7aa077c39d0795 0x79c23b418983c6 0xfb432041a588e2 0x10b441441a98866) (w 0xe142248497059e 0x79613c83de83b7 0x79e1a3834909fd 0x13d20f5c6ff0dd9)) (q (w 0xdf2112c2e105c6 0xe5c1d685fd10ca 0x1e1a131c4c50d4e 0x30c27b42a58642) (w 0x100411642cf8176 0x1c8a170c4e10d26 0x66c0ce42e38ade 0x1417186510f86))) (q (q (w 0x56c034821d0c2e 0x10c41eb42e382be 0x68405c825a860f 0x53421887b50fae) (w 0x61e1838069030e 0x11cc3f2825b0341 0x61c21880690f6a 0x1f943da4187860e)) (q (w 0xb8c0c381b90ade 0x61e0af815b00d2 0x31212dc4550549 0x121a152c3611072) (w 0x96c1fd827b0556 0x140a155c1cd08aa 0x734171c1bd0376 0x128411d81b8860f))))))) (q (q (q (q (q (q (w 0xc8e0de841a8643 0x1922025c2c90095 0x207a164c10f05ce 0x7e422a86c1060e) (w 0xc9e02f86b485cf 0x73412d818b0555 0x11d20c5c2e703f2 0x11f43c241f9854a)) (q (w 0x1074307418b8316 0xaae19b87d8854b 0xb0e16e82c305b5 0x8bc14984350945) (w 0x131427086a70d26 0xa4e1ce861d01d6 0x165a103c18b040d 0x81c10142e78766))) (q (q (w 0xc0c3dd420388aa 0x114c264420784f6 0x18c05e8128866f 0x87c1014347820a) (w 0xd6c00d417182e2 0xd0e22b83428693 0x6a1bfc47f0db5 0x86c38b401b904a)) (q (w 0xcae22b832a8707 0xb9a0f2c2a903c9 0x115411442a988f6 0x81e14182068453) (w 0x1bf2141c0f706e1 0x16bc39642e781ee 0xece2f683c686e3 0xcfa0a3c14702a1)))) (q (q (q (w 0x1a43ff407f80fe 0xaae01382aa82a3 0x3b2001c45b0005 0x1dc03f40ed88fe) (w 0xce002803280ef 0x48203fc22303b5 0x2b43f0405380a6 0x76e2a0832c8243)) (q (w 0x552111c0970ac9 0x1cd205dc0c30176 0x84c13341558306 0x20605580808307) (w 0xf5a1acc3590371 0x28c2c843b585e6 0x5ac1e443c78b96 0x18b43bf416b82ce))) (q (q (w 0x35437c431f863e 0x4f206ac28b0dba 0x1d415742ad855a 0x10cc2468282855f) (w 0x1ddc068833087af 0xa9411840d185fa 0x8c61de83b90cea 0x220c13b80d104d9)) (q (w 0x1a1429184f1050e 0x3461d6887d0a3e 0x208a152c2170ad1 0x4f407186a10f7e) (w 0x3440e081bf06fa 0x21f42bf83870b5a 0x1c44249848d103a 0xbcc07b8675051a))))) (q (q (q (q (w 0xac41d683c1072e 0x208a067c41b019e 0x13c4135824f048a 0x9dc06e837d0a46) (w 0x67c43e857f070e 0x1c44249848d0fd2 0x3dc09d81330cea 0x33c152841b05e6)) (q (w 0xeb41de83c1072e 0xa2c41d40cf8562 0x33c17980f70cea 0xbf420240cf8836) (w 0x17f42f9859510ca 0xa2c1d683c1072e 0x33c3178069009a 0x1012068c2310b7a))) (q (q (w 0x17bc2c880dd0d5e 0x34420e85f90afa 0x18bc145804d00d2 0xf041cb85bd0462) (w 0x208a068c0cf075a 0x1ee43d184c30da6 0x6fc3f4884f04ee 0x15fc2d686f700c2)) (q (w 0x12340cf881d10fa 0x13433a87110926 0xbcc39582d901ee 0x33c1d683bd0782) (w 0x1bac2c840cf81a2 0x14fa068c5f90afa 0x33c1d683bd05e6 0x165413187b88277)))) (q (q (q (w 0x34420e85810bfa 0x1ed41d683c1072e 0x13416a82b10b7a 0x33c11882ed05b6) (w 0x1b7c31240cf8276 0x712068c5df0b9a 0x4ee0ae816101ee 0x106a0aec51d023d)) (q (w 0x97423e849b082a 0xa40864161819e 0x43603481b90f56 0x16b2118c72310e1) (w 0xeb40eb425d80ce 0x75e1d583a9021e 0x16b20c7c18f10c5 0x2f413742638382))) (q (q (w 0x130c38a82a4851b 0x36413687e909d2 0x82c03e86cb0436 0x1e44302421b88fe) (w 0x181a176c5690c3e 0x1084312856b0f22 0xb7c179834f05da 0x71410080b308e6)) (q (w 0x65c441815b039a 0x7360b9820310a2 0x65c0e6832306f5 0x86c0b9806710a2) (w 0x8060338173068e 0x86e30784210c25 0x207c10d82011075 0xbdc20d420183c2)))))) (q (q (q (q (q (w 0x17bc38a856885db 0x70440f43238b22 0x806100834f8836 0x4e62be81390ad1) (w 0x17bc30f84d90c09 0xea607a8728870f 0x1ddc10581cd09f5 0x149c278850f04da)) (q (w 0xbcc43e82870a62 0x106c03381bd06ba 0x7840b98851032e 0x736100881f000a) (w 0x189430386f310c1 0xbcc0e683870842 0x19c37483a905be 0x20ec100881f0836))) (q (q (w 0xecc12c806c839b 0x67a036c47d02ca 0x734036813b06ce 0x21440cb86e91106) (w 0x19c1008173037a 0x822036c41b103e 0x9c03684550642 0x207c033817306ba)) (q (w 0x1b61a78201000a 0x4ee00281731062 0x67e16582c50e51 0x115411080b30409) (w 0x1c11088390d7a 0x19c2de41cd88aa 0xac4143872b05ba 0x20ec17e85eb0662)))) (q (q (q (w 0x131c34284c50d4e 0x15b4158872a8403 0x25c2b4841d0bd6 0x20ec26286a70402) (w 0x38400385fe8403 0x804191811f0126 0x1ea070c45501d6 0x3842fc407b800a)) (q (w 0x16b421281cd0b22 0x1ec2d686b700f6 0x7361b0834281c3 0x1407080710519) (w 0x106a038c1cd000e 0x734036807100ea 0x106c0eb86ec81c3 0x1c422a80e1105a))) (q (q (w 0x1b52036c1cd00da 0x4ec40f40718042 0x73628c85f881c3 0x1ca41ad82b70ee9) (w 0x3841a180c30e02 0x3de22a800701ee 0x1b041e7820b0ed9 0xd141ad85db0c06)) (q (w 0x1b422a88830686 0x38407b82e905be 0xac03582da81ef 0xd0c061828f0d8a) (w 0x1b403381730276 0xae07b85bd01ee 0x1ae002806103f9 0xd4418d82b9002d))))) (q (q (q (q (w 0x1b622986c1067a 0x181207bc15b0df5 0x24c094413b8c56 0x47c028883682b7) (w 0x85428440518246 0x1f1a08fc0950eae 0x11c1ae41738382 0x8941e741c185ba)) (q (w 0x13bc33c852d0746 0x12820ebc74904a2 0x104c17341fd88b2 0x6d42d6420184f2) (w 0x38c2b9837c836b 0x352071c2510742 0x1ab413340d584f6 0xe6c27a420584a2))) (q (q (w 0x104c24e42158732 0x2541524225877a 0xb2e1d68390851b 0xa02173c2f305b1) (w 0xbbe1fe82a305de 0xd141b0853d1075 0x3ac128822e8643 0xaec1d88868845f)) (q (w 0x14147877c8647 0x1a821a7c7e3020a 0x40405740b98172 0x2ba07ec0fd069e) (w 0x2e607e80b9069e 0x66c02e80850f55 0x1761a780fd0172 0x126c24c84130ff5)))) (q (q (q (w 0x22c08d408582c6 0x2e60dd85ac8117 0x3f6109873f08bd 0x192c03487c102b5) (w 0x25441d86d10b22 0x1b640f6860f0132 0x175422d861b10b2 0x11ec12481cc8133)) (q (w 0x125424e859102b7 0xccc10e842d030e 0x175404c85cb08aa 0x14b41e58397070a) (w 0x9b427484ef0cf6 0x20ac224801b068a 0x20942ee81bb037a 0x127204cc61b10b2))) (q (q (w 0x18120adc49502b6 0xe5c06783c51116 0x125c2c885d502b6 0xccc21683f7030e) (w 0x82c10885cb08aa 0x112400d83450c1e 0x17740dd81bd1056 0x186c42c841b104a)) (q (w 0x98443c85ea82b7 0x17e42f782b10baa 0xd841e98385044a 0x146c067836b00ea) (w 0x9b404c84e90c0a 0x112400d860f02b6 0x17740dd81bd1056 0x186c42c841b104a)))))))) (q (q (q (q (q (q (q (w 0x15f4130886a8133 0x122c2ea85f9077e 0x1fc36e86050826 0xdd41bb84d706d2) (w 0x112404c856906de 0xd140de81bb1056 0x183c412801b0bba 0x1fe30d88590836)) (q (w 0xa04cc3a10d51 0xaec188415b80f6 0x15440c805682c7 0xcd41a1807905ba) (w 0x54c05d81c4839b 0xd0c441807900c2 0x73400b85bd066a 0x220c0a040bb8436))) (q (q (w 0x8640fc862882a7 0x1c3c2f0863b0416 0x24c20f8153054a 0x1e42d680b51106) (w 0x73419d83350686 0x2ec18d804d0fd2 0x82c31d40bb8f52 0x2ec0a9c59d0296)) (q (w 0x220c03c8093009a 0x1fa419d83350686 0xbcc0a040bb85ba 0xb6c44181af0b7a) (w 0xbc01140b5816a 0x106c1798351035f 0x1f1402381b903f6 0xb6c16180b50b5a)))) (q (q (q (w 0xcd41a1833b0176 0x54a05ac21b00f2 0x24c05a804d0082 0xd0c3f4888300f2) (w 0x10605d833b066a 0xb3a02bc81d00ad 0x1f1417b85ad083e 0x1e419a834305b6)) (q (w 0x15e020807900ae 0xc6c16b802f0c11 0xbac17b82f10b5a 0xd0c16d81b905ea) (w 0x1540fd833b066a 0x11c10d80570082 0xb6a017c0bb00ae 0x52c020805505da))) (q (q (w 0xcd41a1833b005e 0x1ec40f402f80f2 0x1e407080c48083 0x2cc4274055805e) (w 0xf5202ac07900aa 0xbc18840578286 0xd2c32140b380f2 0x1894376804d0b6e)) (q (w 0xdcc42c85bd05ba 0xc3437383170632 0x1fa41aa82fb0126 0x2cc41d82bb0f52) (w 0xbe017807900aa 0x9c186827b0521 0xbe017833900f2 0x33420d82f300e1))))) (q (q (q (q (w 0x136a02ac02f00f2 0x86c23c83c300fa 0xbe440e85ad0862 0x1c402a8025000a) (w 0x8416180c709ae 0x1b9c01780cd004e 0x86c03c830d04f6 0x1e4066807105da)) (q (w 0xe240fe4055805e 0x334010802705ba 0xc4402a802f00f2 0x5c20d405580f2) (w 0x86c02a83390606 0x1b74038884e802f 0xaec18180790836 0x5e10d8055002e))) (q (q (w 0x5e403081c10f55 0xce401780250f12 0x5c02a833b066a 0x1f60e081b8805f) (w 0x5c19c881f00c2 0xb72017c055005e 0x9fc15e884f0042 0xcec19a83390dc6)) (q (w 0x5c03c802f00aa 0x86c36e8070802f 0xc0c08780568043 0x1f24386402f8436) (w 0x1e405f83390f8a 0x69a02ac01700d2 0x59407b847f092a 0x3243e6802509b6)))) (q (q (q (w 0x4cc09b8131024a 0xc6418d82f305ea 0xc4400b8069021e 0x169c10d807900aa) (w 0x1e409980c880ab 0xc64017830e80af 0xcd419c83d5024e 0x154038805700f2)) (q (w 0x1d4c1ea4055802e 0x5c02a80c100f2 0x15406080790e26 0x58c2524057802e) (w 0x49c2d387c50167 0x15405e80c100ae 0x12202ac01700f2 0x207a025c04b025a))) (q (q (w 0x5c05e8057815e 0x2f405940b580f2 0x5c06080b500be 0xe0418540b380f2) (w 0x2ee02a8022816b 0x1c419682df0d21 0x20ec06485670183 0x15403c82fb0126)) (q (w 0x46c2ac40c58166 0xf341248583073e 0x13a42938269079e 0x20740b383c8818f) (w 0x11c063867b03ea 0xc0c15e80450076 0xba4168831d0632 0x31e10d82df0dba)))))) (q (q (q (q (q (w 0x31c066c7b5103d 0x5c06283390126 0x89c0c3881e818b 0xc6c1a88471031a) (w 0xce406686dd05d2 0x2cc00b83350676 0x31610d80bb018a 0x12c0b982570235)) (q (w 0x6e40dd81bd0dae 0xe2c40e85ad1062 0x84161831d057a 0x2d40128065004e) (w 0x1e406280c90f9a 0x86c0598055002e 0x171c00d85d0804b 0x14b41bc83cf073a))) (q (q (w 0x13bc136404b8a42 0xb6c2e282df0096 0xce42cc805f0576 0x1e417d80bf066a) (w 0x12e15880b3002e 0x20ec064834d0181 0x24c012855f0096 0x2ec059807905f6)) (q (w 0xc5c18d82d2804b 0x1e4064802100e2 0x8442ae40218166 0xce423a806d0b32) (w 0x8405f83350676 0x1e4012820b04e2 0x106c13b80b3002e 0x1540b9881e8043)))) (q (q (q (w 0x9436382da804b 0x9c00b806500aa 0xc3403c80b30192 0x8403c812f026a) (w 0xaec4274021802e 0x9600b80bf00f2 0xce419d83350dc5 0x70a025c021004a)) (q (w 0x9fc15e805f008e 0x2fc05980250096 0xc42010c021002e 0x1e400b80210162) (w 0x9415d8056804b 0x5c03c8021015a 0x18bc19c87b68043 0x207c00b806905ba))) (q (q (w 0x86c1dd40178042 0x9610d82848043 0xeba025c21b0ce9 0x86c08740558436) (w 0x17e10d836a80af 0x3a032c21b06d9 0x86c006400f8436 0x2610d8008801b)) (q (w 0xd6a036c21b0ed5 0x86c1d840798436 0x2d610d84d68167 0x173a05dc21b0789) (w 0x86c14f40bf8436 0x31610d81848183 0x1b72063c21b0ce5 0x86c38140c98436))))) (q (q (q (q (w 0x3de10d87ce819b 0x1b5a087c21b101d 0x86c04841258436 0x49e10d83668123) (w 0xf42096c21b0331 0x86c089412f8436 0x4ce10d86f08227 0xdea09ac21b04a5)) (q (w 0x86c0c041438436 0x58e10d886682a7 0xc1a0bcc21b1011 0x86c16441818436) (w 0x63610d8348830b 0xc7a0ccc21b055d 0x86c17141a78436 0x70610d88408373))) (q (q (w 0x3520e1c21b0645 0x86c0f540d58436 0x73622984a0838b 0x115410e810f0405) (w 0x10842f4410f82be 0x93c440415f8bce 0x43c0b8812483d7 0x115410f87f2821f)) (q (w 0x7d609d85ee82e3 0x7e600480f70fcd 0x86628b82110c71 0x104210dc15f0569) (w 0x57c269422582be 0x34e0af80d2844f 0x20da04dc15f0135 0x57c1ab425382be)))) (q (q (q (w 0x79e0af81e684c3 0x1420a4c15f0291 0x57c0eb405182be 0x57e0af821483af) (w 0xb2a10ac4530e35 0x11f4335426988f6 0x636412818c84f7 0x6120fcc47d03f1)) (q (w 0x5c1ca418585e6 0x23615d8103011a 0x164c2ab80530bbd 0x40e030881e80a7) (w 0xaec0028329094a 0x8c1d387fc850b 0x208c13b86210afe 0xb7c06483030386))) (q (q (w 0x1be444182e705b2 0x40c15d82851076 0x9143de82468207 0x1be406080b3007e) (w 0x11fc07681090726 0x106c44182bb0206 0x40e00b8174807f 0x5520bac65505a9)) (q (w 0x1cf40968457002e 0xfc15d80ed0212 0x154097817481db 0xe4c22b8207002e) (w 0xaec0058759072a 0xcf2096c03f08f6 0x15414582db054e 0x40c1c64155864a))))))) (q (q (q (q (q (q (w 0x2c002845702aa 0x3b401f847b0576 0x14a005c12d007a 0x9240d6803910b2) (w 0x16b404688830932 0x1d1418d82a901b2 0x2c01f847b071a 0x152005c12d0576)) (q (w 0x4b401e800b0c5e 0xca005c03f0576 0x2c03080c10cbe 0x2e15d803f08f6) (w 0x1eaa019c15902ed 0x184002800b0086 0x15fc3fe80228073 0xe3c1cb882304ee))) (q (q (w 0x3240df83030386 0x1ac16c82df0c5e 0x18415d800b0072 0xc0c1c7400b8836) (w 0xb64317813300ae 0xe400582bb00c2 0xaec0028061094a 0x19c05f4005903e)) (q (w 0xe632d87488017 0x51a01fc0c3017d 0xcc26d4035806a 0x1b8411940338342) (w 0x13431840438ca6 0x1560e4811e80a7 0x23635186590d75 0x16b205fc4db0b59)))) (q (q (q (w 0x217c20d405b80b6 0xcbc14a83ce8187 0x3b61d280d303ce 0xd04184828f0021) (w 0x342081c005067e 0x7b436c867b09d2 0x16b208fc88308b6 0x4b60bd81bd0602)) (q (w 0xfd20a3c47d0e99 0x175c0f8817f07d2 0x14cc0968815028e 0xafc3138227082e) (w 0xf3c21e843f0532 0x14b423084630882 0x13b4277867b0c7a 0x188c1cb861109d2))) (q (q (w 0x4b644185df0852 0x4b422d81ed01a1 0x65c2d640d19106 0x5b410d84d4825b) (w 0x556051868e828f 0x1e820acc0a30d0d 0x5d63f483c70146 0x23209ac3f70269)) (q (w 0xd2c0ac417784a2 0x1d2431f845c82f7 0x5fe21f843307da 0x12140cbc2a10aa1) (w 0x10fc128817f081a 0x6b625681e682ff 0x34a0dec09b00a1 0x34e30885a9044a))))) (q (q (q (q (w 0x6b20dfc81b0295 0xf3424482c1081e 0x47a0d6c5510a62 0xa08fc5cd0146) (w 0x1e7c42a80038082 0x84c02940418046 0x18c20f3c0eb0387 0xd4c0af809b009e)) (q (w 0xbdc172855701a2 0x1c9c0f382d905be 0x16a430881c90426 0x5a401a40d181d6) (w 0x19ec26f86530466 0x114047811a806b 0x2ec15e80250076 0x3543fb403b824e))) (q (q (w 0x3440f3803b8076 0x23412480550ad6 0xa74276404581d6 0xd4c01680a507e6) (w 0x13c04d815f094e 0xbdc14382e50aaa 0x13416c82dd05be 0x1694318804d0076)) (q (w 0x11421085690c1a 0x724109872700aa 0x15fc126824b0492 0x21f4075808d049e) (w 0xee0758630805b 0x13a404d80a5094d 0x186c01d8035006e 0x84c0e486110b52)))) (q (q (q (w 0x3ac046824d0496 0x129c27480a4806b 0x1694119809b09be 0x108420582b30c1a) (w 0x92c126802d006a 0x5ec04687271076 0x84c43e881d01d6 0x208c02081c910aa)) (q (w 0x115c01f402d8046 0xc24033884e806b 0x324097801305b6 0x36406d82070afe) (w 0x20fa01bc81f000a 0x14c26d8721085e 0x93c2bf83b70936 0x20ec01b808d0492))) (q (q (w 0x207c23d8005023e 0x8ca01dc79f0426 0xfe270853b1086 0x10f401f84eb04d9) (w 0x92435983b70932 0x84c0e4847b011a 0xd2c0ed403f8842 0x20ec1db82fb0146)) (q (w 0x36401b86bf0026 0x84c01d8421007e 0x6ec0d0815b0f3e 0x1423d811d103e) (w 0x8c411802d10aa 0x19ec26f80428027 0xde03e85ac805b 0x4e31080130835)))))) (q (q (q (q (q (w 0xa6c04f82e101a5 0x153427580e701ca 0x5dc07e87b1096e 0x1e7c0e482130306) (w 0x94442a843f0006 0xe01188230026 0x9a2009c2170271 0x3ac196887d05f6)) (q (w 0x1c5404b850f01b2 0x1bb41a281cb0a6a 0x19441d82a5019e 0xbcc37682010122) (w 0x21540018823019e 0x5fa01dc41b0c42 0x65c2a9403f909a 0x944179803f072e))) (q (q (w 0xec00188551046 0x16b2001c2770836 0x1ec2d6400b8016 0x1f4407a82e68077) (w 0xf6c242403f85e6 0x8740e7404187ba 0x1161b2827c8087 0x51a029c43d066d)) (q (w 0x3940fb817d028a 0x9ca02ac1c90db2 0x19621d84390626 0x16b2033c6f70b59) (w 0xfdc141407b82e6 0xbcc03a819907aa 0x2360b785ac80fb 0x16b2031c0630b59)))) (q (q (q (w 0x6dc2d6408f8336 0x18603085ac8123 0x16b2034c0690b59 0x6c42d640978366) (w 0x2ee16685ac814b 0x16b2068c6e50b59 0x1eac2d640d38e42 0x36e3be85ac81ab)) (q (w 0x16b2072c7c50b59 0x18042d640f58f82 0x47627385ac81fb 0x16b208fc7bf0b59) (w 0x20142d6412f8d42 0x5163da85ac8273 0x16b20a3c4730b59 0x5442d6415b8fa6))) (q (q (w 0x57e3e185ac82a3 0x16b205bc0b70b59 0x1a7c2d6416983ba 0x5ce17f85ac82df) (w 0x16b20a1c1430b59 0xd1c2d64177830e 0x5f619385ac82f7 0x16b20bfc1810b59)) (q (w 0xd642d641218242 0x60e0dc85ac8303 0x16b2086c10d0b59 0x1f7c2d6406b80d6) (w 0x2be05785ac830f 0x16b202ec05d0b59 0x5c42d640338066 0xb601685ac82e3))))) (q (q (q (w 0xb404980d9025d 0x2114097402d8db2 0x12dc274809309be 0xb720cbc25104ce) (w 0xde402682870562 0x143c28d81230662 0x66e2988527096a 0x686265866f045d)) (q (w 0xd1405a813f0a25 0x1524137413f9076 0x4d40d2407180e2 0xb7c16c4135827a) (w 0x12e02583d4834b 0x205a07fc0ff025d 0xc2442741b1816a 0x39c00a80548367))) (q (q (w 0x55405187670e66 0x1a4068812e80ab 0x220c00187e881a3 0x72433d802c8007) (w 0x84c42980690426 0xc41181e110aa 0xda42b5402d903a 0x1b640f980951076)) (q (w 0x220c13b88570392 0x1fc210801b1046 0x34204ac41b005a 0x7c436c81670126) (w 0x9dc04a87e910ae 0x256411881d1106 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16644522142),(2,1794187),(4,98967590600839),(5,1108003715900563502),(6,98967590600843),(7,98967590600851),(8,80273610948714),(9,123705258901528),(11,1728663),(13,139104932995288),(16,1013428677374443677),(17,1835104),(18,14228750536),(21,16711606407),(22,16644522039),(23,68010158000122907034435726),(25,56221765997116697768673326),(26,118209782071431),(27,981893581559152686),(28,4611978785392475652138),(29,102266863411246),(31,1135043461714288782),(32,208915598712892),(33,1121514516997644435),(34,9298280544712934482121),(36,111611974123661),(37,1139534415280079048),(40,117578587760863920896786449),(41,1121514517064523893),(42,767609266316565853067062657055),(43,15101231313),(44,9335174030109896605854),(45,9731956782),(46,118210050646062),(47,136904298930380),(48,9597706286),(49,87420772081710),(50,111838108754749273594544146),(51,114362766581806),(52,10671480878),(53,102816552149038),(54,1135044011469996236),(55,9187586552977241342133),(56,8043717267125110538375),(58,1121528813467689177),(59,1108004270018814099),(60,136903762043084),(61,1085490665968828462),(62,1135044011470102747),(63,16980582502),(64,64987511238522682488291475),(66,76473782548150619974631605),(69,66497856869814173953056908),(70,100616656707630),(71,102815813951534),(72,94019452526638),(74,139100703621175),(75,11476787246),(76,12765709898994048802842),(77,14351814606019314769930),(82,11476983854),(87,716152614362857518),(89,121510733349021),(90,136903761952921),(91,824246153319178286),(92,16174653486),(93,963884682889486382),(95,837760799686606894),(96,1126020316923117710),(97,1581102),(98,119311441748110),(99,123709890978001),(100,16174973137),(101,136903829151945),(102,121510196502728),(103,16980386013),(104,837760800827555886),(105,93469830922286),(106,819748600200347694),(109,981893581089357870),(111,138548934615101),(112,14362796167),(113,4612095886679771406365),(114,657603620183785518),(116,12765628834200420605963),(118,8276094731445308154166524626264086),(119,1585335794821455960),(122,6863008535773816340526),(123,842273747646120104),(124,1288108114616508445),(126,9076640348665285820462),(127,986375739636080686),(129,9076784491345178968170),(133,8043492070650799120522),(134,981884785734705198),(135,9187320822454533054599),(136,990912328974688403),(137,1013430327245988043),(142,1085466476846366750),(143,75564800543943841058701358),(144,716157013416009774),(146,98967590625448),(147,1139547061341495496),(150,102815948431406),(151,87421510402094),(153,123709890977992),(154,2776777655113670246985443625397752976976838800),(156,6752224486341106286638),(157,1008889886260535383),(159,5050857321971374231308906244309083),(161,810742502202130478),(162,114362498146350),(163,114359343833134),(164,143617366974359995321851920390),(165,9076626847211648532614),(166,94018043199622),(167,98416089710726),(168,8043744273878058319918),(169,1121516168547008716),(170,11437373171306787553311),(171,99515601338502),(172,3357703786015062679583),(173,8892294524909606977582),(174,3394610782210705539094),(175,8597146602136927256622),(176,139103321940141),(177,12080996520),(178,1941713),(180,75564800543959784178630702),(181,765690008891220007),(182,10847144907794660253702),(183,842260551560159278),(184,1121498574078943278),(185,64986515114352048893673518),(186,100066162040855),(187,75264709154590546673786926),(188,98967590600871),(189,8080516178031087247406),(190,842264400454836270),(191,1085470326815875118),(192,806237802928947246),(193,132503232208942),(194,1139547611433017553),(195,842267148361449518),(196,1121531562716274869),(197,1121499123834839191),(198,1139547611097391308),(199,128102769434758),(202,9335178535360469369037),(203,48059413308466352213123118),(204,9187564039927309664456),(205,106691098191775987575021590),(206,117660227829931),(207,14832738439),(208,309512516093767536779031101471),(209,120410483187851),(210,13557153873),(211,1085495068377948360),(212,72846488431799449416114232),(213,9187523507530797392056),(214,4817131121846527992575238000453777203944292386),(215,136354475729030),(216,9187586568369800126617),(217,986406530055225478),(218,11208351790),(222,963203790937091817228520792074),(223,74355800923858062088945798),(224,123709823844564),(225,5276313776373662736410),(226,1085491220020125900),(230,16779256023),(233,6899906537418346700947),(234,100067639189650),(235,960679253107103762772069408785),(236,14020966716625669070901),(242,15638151369),(245,11584848044704326213661),(248,1396148323836420134),(249,11437373169657520209951),(250,1008923974476546137),(252,76471457997162163891142791),(254,137455598223542),(256,1139547061341520077),(257,1121499123901980838),(258,7708108006277486446417067316355131),(259,1139531116678127770),(266,1121520016703504534),(268,188570606690329),(273,8043465012764586795031),(276,9187591041181961060522),(279,94905288935630121780789279),(280,114359880827019),(297,14351832620417824284678),(301,9298280537012527620276),(302,9597673518),(304,297135835857889432578000748568),(305,16174424110),(307,1441220604597854264),(308,1139534415481421978),(312,1116998272919207993),(314,1108004270019051655),(315,1572928),(317,1139544860908806301),(318,9298280544712934490313),(320,1117025213370466502),(321,1135039612819579088),(324,702630269467451457),(326,83566574952471),(329,37782510941168016761806862),(340,139102919508173),(341,14564253847),(342,616559126411297644121320292496),(353,13758939278),(371,132506252296334),(375,1117025214377181352),(394,995415378779308232),(400,12618694466434170052630),(402,14832787611),(405,972895731307700371),(409,1139547610493149365),(430,119860056146058),(431,16174620718),(440,117661704454283),(441,1121530462130856089),(447,990912328639144095),(449,1107986125795041427),(473,9335178530960275210428),(474,132506252042379),(484,93469629595694),(489,123709622501578),(491,1130536013192208592),(492,15237947404190225203287),(496,9335178537559492665549),(514,3394610782210705539086),(523,1974445),(524,1126034609567867050),(525,240),(552,138554908508340),(581,120410886242509),(593,14020088509750865256508),(594,117661301325958),(595,14315123789751604543522),(597,3514653),(598,15089887040847405711394),(599,1589839396059447356),(601,3514655),(602,3547423),(603,4611978784842518552598),(608,3186983),(609,3383583),(616,16980558011),(622,3449143),(623,3383611),(632,3547457),(633,80273610948710),(646,3187027),(653,3383643),(662,3514721),(663,10551947485560401289245),(668,3383667),(669,3416435),(678,4612208486566060326968),(703,1277980),(708,120410483564686),(711,864790096045736000),(725,104579979539987651130777687),(740,819754099772031030),(773,1008889886528970839),(782,1288079525166702606),(784,2064508),(794,19260776508),(797,292764764185214990),(811,1288059732078305294),(814,4611978784842518511658),(822,3579082731499056414794),(828,436899747295928380),(829,3383607),(830,4612231002365173923896),(831,29058670652),(834,3449175),(836,3247018808627060531226),(837,2547999),(841,3416445),(843,986391133402873998),(845,7932924192900087103622),(849,1414163272303042586),(850,16980558043),(865,9076640358562769608851),(869,1126002723596443802),(879,175929981149239),(884,132504641192071),(886,132506252443864),(889,1135026959979126877),(898,14631510217),(899,16510574779),(908,37781330205426611837419534),(911,12765709902292852490266),(913,13959913611),(918,117661704470728),(919,1121520017039089872),(921,1288077325875011610),(932,175930249584699),(935,136905372827849),(942,119311374614730),(948,1135039612819472587),(952,609132998329128193518703132815),(956,3394610784962370650134),(960,1139543211977171160),(962,16779255991),(970,563003285641371677),(974,1126002723327918234),(975,1490998),(977,1126003273486385299),(979,986375739837407374),(983,1139540462862303419),(985,1112509519048122522),(997,4612208486566060294173),(1000,138554639982734),(1003,128107467563142),(1004,119311374540934),(1006,986391134678106271),(1010,128106460790951),(1012,1294366),(1016,8154442782960093036678),(1018,8043744295868559343750),(1019,119860257472650),(1022,3579082725450198769693),(1029,6899906541816393212058),(1034,98967590600810),(1038,47),(1041,1523770),(1042,1974465),(1045,98967590600806),(1053,1753174),(1054,11437733493362508881970),(1059,292766965087789082),(1063,9799024774),(1066,2031736),(1070,1126002722790916142),(1071,16174817326),(1079,1008923974476578905),(1081,824252750724522122),(1082,76473708761173775380611253),(1085,842273747645841542),(1086,1785946),(1089,193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2469397,get4 s2469397 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2469397 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x11ac0ac81770fd1 0xd7c21985fb102a 0x20ec20982e90552 0x8442b58369016a) (w 0x108400d8345012a 0x9dc40e807f1046 0xb420d84171106 0x9e40d3819480ff)) (q (w 0x2cc3b883c8812b 0x59c06c80050366 0x64422980450016 0x7c4351857f10fa) (w 0x7ac117865d1076 0x1fa40ba867b09be 0x12dc0cb84e90126 0x207420d81ed04ce))) (q (q (w 0x9dc03f862104a2 0xb441181c91106 0xd1422981028017 0x7dc0eb883b0126) (w 0x19ec0de887d02aa 0x13a407380eb0986 0x7241288749108e 0x5aa049c5a90c22)) (q (w 0x48c116804d0322 0x13a40f784c309be 0x186c2ab87490126 0x20ea049c1c904a2) (w 0x152c02a848500a6 0x138c26f84b309ba 0xffc204822d09ca 0xcba029c4210392)))) (q (q (q (w 0xa4c03280ed035a 0x6429d86850a4e 0x130c25a8001002a 0x1440b684c5098e) (w 0x129c25684c10a1a 0x9440c980388003 0x7240f78000802b 0x94c02787188003)) (q (w 0x14200cc09f0136 0x400c81f70d16 0x15540298015094e 0x10842d2860d0ad2) (w 0x724128881d0126 0x83c108820d0416 0x2fc0d1887c8003 0xac43b487e501c6))) (q (q (w 0x1ff416f8067028a 0x15ac095857f074e 0x43f480690422 0x106c0f682630016) (w 0x220c13b8823005a 0x5640e807f0c42 0xf2405880b90339 0x66034841b01a2)) (q (w 0x35c2558083022d 0x1a8c00e834509ca 0x4bc06c80f50cf2 0x6600c806903da) (w 0x56c06a804709e5 0x6405880ad014e 0x15a4095857f074e 0x1fa403480150842))))) (q (q (q (q (w 0x2c10582110002 0x208c128802d04c6 0x18840118277103a 0x1fc20d81ed1106) (w 0x1cbc1cb82048003 0x13a42a5845306c2 0x8bc0d084df1076 0x1c402380328017)) (q (w 0x4c40348067021a 0x1f443e800b0fd2 0x1fc31081ed005a 0x72440e888304ee) (w 0x106c00082f31046 0x324245806c8003 0x4e407f80e48017 0xda00ac069000a))) (q (q (w 0x12a00cc0bf000a 0x761b080cb030a 0x88a016c7f506b9 0x1e7a019c1230c3a) (w 0x1bc01240018002 0x9201bc04500f2 0x115402280790656 0x63c04480d68073)) (q (w 0xe0c054825b08a2 0x115411080b506e6 0x57c1998178808b 0x1f6402380190172) (w 0x1a9401d84a5005a 0x1a6a00cc41b08aa 0xaac0a182b90086 0xba416180b905b2)))) (q (q (q (w 0xec20d8019031a 0x149c1e780228033 0xcc3f440478986 0x2d441d82df008e) (w 0x1154352818d02a6 0x640268823068a 0x5c420d888300b2 0x6fa019c0010006)) (q (w 0x12e21981b508de 0x184019841305d2 0x5c422a803b0032 0x106c44180590002) (w 0x104c02540338006 0x740a9801906e2 0x1a94382803305e6 0x106c01d888300b2))) (q (q (w 0x4001817108aa 0xce0228140803b 0xe414882db05ee 0x1407287d11106) (w 0xc3c2801d0902 0xe6000803b0836 0x120401c82e90b11 0x106c0018785003a)) (q (w 0xec42740398002 0x1e1400e8481000a 0xca022c0010006 0x10c00740339106) (w 0xcc13f800b0172 0xec01c805b008a 0x1e1400e848102e2 0x1f4000841b0006)))))) (q (q (q (q (q (w 0xc3c2801d0902 0x6ba001c0010836 0x1234376401d8076 0x7fc15584330942) (w 0xd7c11883c905de 0x51410082bd076a 0x5400e82f305ce 0x1a4000841b0076)) (q (w 0xfc00e40338006 0x1a4000841b0066 0x6400d401d8006 0x1e140b880150902) (w 0xc034801d0056 0x640e80010836 0x1d40cc801b04f9 0xb62001c2f308aa))) (q (q (w 0x8ac00040158572 0x760e880008033 0x2019c2590001 0x424000403984ae) (w 0x11608380008077 0x2025c0fb0001 0x404000404f820a 0x14e11c800080a3)) (q (w 0x202ac0f10001 0x3cc000405b847a 0x1b6120800080cb 0x2037c2430001) (w 0x97c000407188fa 0x20e123800080ff 0x2044c23f0001 0x4b4000409388fe)))) (q (q (q (w 0x23e04780008137 0x204fc23b0001 0x8dc00040a7846a 0x2b636180008153) (w 0x2058c4190001 0x1e8c00040b589a2 0x34607e8000817f 0x2071c85d0001)) (q (w 0x47c00040e58d96 0x3ae07b800081cf 0x2076c80b0001 0x5bc00040f182d2) (w 0x3d61bf800081e7 0x207bc7070001 0x1ebc00040fb83a6 0x3fe114800081fb))) (q (q (w 0x2080c1110001 0x5f4000410382f6 0x41e1018000820b 0x2084c18b0001) (w 0x584000411182fe 0x47e13d8000822f 0x522035c06b0001 0x1e7400040198032)) (q (w 0x4ae3ee80008247 0x2096c1870001 0x21ec000405d80ba 0x43e08780008293) (w 0x20aac6970001 0x34c0a1400183f2 0x38412e803481a7 0x87c0468106806b))))) (q (q (q (q (w 0xcc1af800e811b 0x40441d40e18172 0x19f42a6834b072e 0x21543108213087e) (w 0x217c070879f04ee 0x1bc124841b025a 0x81c22c41438126 0x12bc3104159816a)) (q (w 0xb7c1cb83cd10aa 0xa3c18182db0722 0x5640fe81618126 0x1ba406082b7004a) (w 0x92420d814304ba 0x50e011809300de 0x10fc1d382130f95 0x2154310857f04ee))) (q (q (w 0x56620d885f0f3e 0x1ba400488750046 0x106c05c825d06be 0x12c022814d0013) (w 0x50e04781430152 0x324374848b0049 0x740c1414d84ba 0x760a1841b025a)) (q (w 0x5841c880b301bd 0x30415b80250606 0x217c13b81fd0126 0x75405386e910ea) (w 0x24c00e825d000e 0x8c20d814300a6 0x48c0c18082800f 0x70c2e4401d8126)))) (q (q (q (w 0x217c069811d0b1e 0xcc0ac402586be 0x36405c8855004a 0x106c003801d0096) (w 0x240a740538046 0xec022805300da 0x106c049801d0096 0x1f6416d4007800e)) (q (w 0x1ecc0a680c9012e 0x12840e6882500b2 0x108409d40098126 0x15fc31087950c16) (w 0x7a406b802304ee 0x35c0a040538072 0x7c029806f03be 0x10c416d87d7004e))) (q (q (w 0x58c072844b08f2 0x1ecc42f835f012e 0x20ec00e80090016 0x98c04984a1039a) (w 0x18d2004c41b000e 0x15fc310873304aa 0x2e3f4879f04ee 0xb7c427825d05b5)) (q (w 0x1a243998287008e 0x1fa402c83450f3e 0x12c022885f0016 0x73441d800901b2) (w 0x1400380930836 0x2601a81ae800f 0x1e00380930f0a 0x2e4019835f0249))))))) (q (q (q (q (q (q (w 0xaf40d283cc8017 0x1fdc0428127072e 0x2c1af8097024a 0x9dc36f84ef0a5a) (w 0x215403880b900d6 0x15fc07c80d28017 0x60200fc07f0066 0x1b405f81c7107a)) (q (w 0x13a4261867b003e 0x215413b821304da 0x1c405c887d0016 0x30c00387e90f3e) (w 0x14bc2bf400b8836 0x54c16f804710fa 0x69c04a883b023e 0x1e7c382846708d6))) (q (q (w 0x1fa400d8453068a 0x2c011401f80e2 0x106c00380b5003e 0x7e147884e8017) (w 0xf3420682df0351 0x13bc349852d0906 0x9dc109826d09d6 0x188442f843f073a)) (q (w 0x2c20d885510fa 0x222023c79f000e 0x22c00f404b80ca 0xbf42bf883b0072) (w 0xde416280d901ba 0xac415e80490e3e 0x49404b835d05b2 0x35200fc87d073a)))) (q (q (q (w 0x114c32b8275009a 0x1e7c22d883b04c2 0xca42d54039868a 0x1034160874f0072) (w 0x128c2448041088a 0xe614b82df073a 0x9d442780770095 0x71c044404188a6)) (q (w 0x20ec39981f301b2 0x92412a857f0082 0xf3416f801f0072 0x19ec28d86930a5a) (w 0x13a427584ef0986 0x98c035835f04da 0x2e442f82770f3e 0xd1443e8621073a))) (q (q (w 0x10c422584788097 0xd7c092801f0192 0x127c05880fe80a7 0x66a02cc47708f2) (w 0x10441d80a305fa 0x15fc02980590862 0x146c135824904aa 0x1ac298852709e2)) (q (w 0xe743cf80b904c6 0x22c427405390fa 0x1be229828f01a2 0x1bc41d80a30ef1) (w 0x9ac12482550afe 0xaf402484f1058a 0xb6429182870562 0x25c052801f06ba))))) (q (q (q (q (w 0xe743cf806b024a 0x1a4c01c401f90fa 0x13a427584c30a36 0x77c0c1403984d6) (w 0xb1406c80890236 0xbf415e804902ba 0x10441d872d0146 0x95402c857f07ee)) (q (w 0xb7c00f80390492 0x82c1af8053079a 0x98c03583450096 0x2e442f82770f3e) (w 0x7e43e8621073a 0x50201cc079027d 0xba41ec883b06d2 0x9b410580530072))) (q (q (w 0x3bc298852709e2 0x188413b839d003e 0x11c42f87e910fa 0x1c005841b04c6) (w 0x7e004800b8046 0x205201cc4550169 0x10604680430172 0x87401b82e90029)) (q (w 0x11541e480b902f2 0x560308039011a 0x10401bc84f025a 0x6c443740418056) (w 0x32433681790896 0xac415c83c90172 0x12943e8808f06e2 0xac0468455005a)))) (q (q (q (w 0xbf401c86f30836 0x2c00f85fb0be2 0x8740834047800e 0x23404d8091024a) (w 0x3ec07688148093 0x36406e857f0092 0x13403084050022 0x1042f882fd008e)) (q (w 0x2342c985fb0de6 0x7c20d80390056 0xda008c0070016 0x2e441540378056) (w 0x23421080370086 0x101c21d40378836 0x76407483790032 0x14e4349809d0142))) (q (q (w 0x14a40cd84f10a36 0x6617e85310a4e 0x88405d80ad0295 0xd140fa82df04fa) (w 0x169400c80ef079a 0x9dc210883b073a 0xdc3f4887d0c42 0x115444181ed0022)) (q (w 0x7c20d80390056 0x1e01180070016 0x2e04d810f0259 0x4602e845901ed) (w 0x3440974019800e 0x36c0168029004e 0x6400fc06900d6 0x66003805d08b2)))))) (q (q (q (q (q (w 0xc5415e82c701f9 0x1a43fb805d00ce 0x8c0b283b28047 0x4a2011c0690fee) (w 0x62014c0bd00c6 0x1ec20d40098012 0x39c05781190f4e 0x5c1c88069000a)) (q (w 0x1c0278093025e 0x1d3c059807a8033 0x4840a381650836 0x4bc00b83910032) (w 0x1c02780930012 0x36c013802c8033 0x174034806b025e 0xde00c8007004f))) (q (q (w 0x10600380510045 0x9dc29182550cfd 0x18842bf885f0132 0x17441d841b10fa) (w 0x434054805b0082 0xdc02a80d90032 0x21cc0aa4019800e 0x52201bc08f0092)) (q (w 0xdc095810901e6 0x62412d40378206 0x4140af808903f6 0xe409c800b0212) (w 0x1a401580b7025e 0x17400c800908aa 0x21cc094400b800e 0x542020c08f0092)))) (q (q (q (w 0x2c028805d0056 0x1c0048019006e 0xa2c04b82da800f 0x1c08080c70266) (w 0x26049812d03fa 0x26004801d0835 0xb6c01780c70721 0x24c0608113051e)) (q (w 0x1c004825d03fa 0x33c0e240098126 0xb62005c07107c2 0x31402b81c1019a) (w 0x25c01f4019860a 0x2d40058458803b 0xa3431d402b800e 0xd8c13887e904ee))) (q (q (w 0x1da4376879f0eba 0xfc1778283009a 0x217c015835f05e6 0x24015c0070836) (w 0x97414782da8013 0x1164005801c805f 0x16c003841b0942 0x71422c40378012)) (q (w 0xeb420d84a107c2 0x55a023c093000e 0x2e401f802504ba 0x36400388550836) (w 0x2401b80450076 0x1e02004c02b008e 0x2420d807d00ea 0x119c04a4025800e))))) (q (q (q (q (w 0x6c038805f08d6 0x106c0038009016a 0x21c00c80808037 0x25c092812d013e) (w 0x2240f180d68033 0xc3c03b800f00e6 0x213a015c33f0632 0x1c00c802b0156)) (q (w 0x42c10a401980d6 0x840188019064a 0x1cbc01784a1026a 0x30c1b084530196) (w 0x98c03580b9004a 0x2400382f306be 0x79414140198836 0x11ac3b4402b862a))) (q (q (w 0xbcc01586ed07a6 0x1cb40cf82bc8057 0xbcc13e86ed0fe2 0x864190402f8056) (w 0x28c43e82770026 0x4543f483751076 0xbc3cf8375027a 0x1ac00d80250186)) (q (w 0x106c003800904c6 0x4600880098032 0x44009c05d003d 0x46004805d08b2) (w 0x39c13280e50355 0x4cc0a281470546 0x38c07a8269018e 0x4bc09b8093002e)))) (q (q (q (w 0x240038131004e 0xac20d40178022 0x43424f80a90046 0x144003805d0026) (w 0x5c0088009009e 0x4b4070801c8013 0x1407881490106 0x1c00480350126)) (q (w 0x2c048803e800b 0x23c0a4800702e6 0xb2005c009006a 0xd4047800b012e) (w 0xaac104400b8012 0xf5c01f86ed036a 0x3ac041849f00e2 0x2c1af82ef0172))) (q (q (w 0xbcc00480050502 0x10c0164005800e 0x23c0968049024a 0x2404680350136) (w 0x840a482ac8023 0x220c1b080cb002a 0x4413182f3006a 0x4600480070006)) (q (w 0x1da40da846f020d 0xd4016802f0eba 0x1c001803905e6 0x1f4405d40038012) (w 0xe4008800300c2 0x1c20d82f3000a 0x3ac04140138012 0x4b200ac071022e)))))))) (q (q (q (w 0x240098045006a 0x213a005c41b0016 0x1b4019800f001a 0x603881170002) (w 0x114032828910f9 0xd401f803d109e 0x442a82770c42 0x2c1af88830026)) (q (w 0x44400480070836 0xa000c0090836 0x1c17980110e46 0x620d80010026) (w 0x13c02e803502a1 0x1420d400380a2 0x1600080090006 0x56c179815f0ed1))) (q (w 0x5420d805d00d2 0x40148041011a 0xc00380050012 0x40e80090002) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h80 h88 h95 h97 h103 h111 h115 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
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
  have good : Claims4 f s2469397 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1388 u95 95),(R u55 Z2704 55),Z4132⟩,⟨Z455,(R u98 Z1740 98),(R (R Z3175 u117 117) u121 121),Z455⟩,⟨Z658,Z2086,Z3644,Z658⟩,⟨(R u18 Z985 18),Z2307,Z3957,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1430,(R u63 (R u55 Z2817 55) 63),(R Z4157 u115 115)⟩,⟨Z530,(R u98 Z1827 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),Z530⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z2157 98),Z3739,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R Z1074 u117 117),Z2339,Z3998,(R Z1074 u117 117)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1495 u95 95),(R u57 Z2968 57),(R u65 Z233 65)⟩,⟨Z557,(R u34 Z1917 34),Z3456,Z557⟩,⟨(R u80 Z828 80),(R Z2221 u111 111),Z3858,(R u80 Z828 80)⟩,⟨(R u88 Z1218 88),Z2371,Z4035,(R u88 Z1218 88)⟩⟩,⟨⟨(R u103 Z342 103),Z1545,(R (R Z3094 u59 59) u64 64),(R u103 Z342 103)⟩,⟨Z627,Z2026,Z3591,Z627⟩,⟨(R u82 Z912 82),Z2255,Z3925,(R u82 Z912 82)⟩,⟨(R u82 Z1323 82),(R u98 (R u82 Z2586 82) 98),Z4075,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1393 u95 95),(R u55 Z2713 55),Z4137⟩,⟨Z489,(R Z1769 u39 39),(R (R Z3201 u61 61) u64 64),Z489⟩,⟨Z664,Z2103,Z3670,Z664⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2319,Z3962,(R u88 (R u82 Z1007 82) 88)⟩⟩,⟨⟨(R u65 Z130 65),Z1446,(R u55 Z2865 55),Z4163⟩,⟨Z541,(R u98 Z1837 98),Z3325,Z541⟩,⟨(R (R Z776 u95 95) u111 111),Z2170,Z3759,(R (R Z776 u95 95) u111 111)⟩,⟨(R u88 (R u82 Z1113 82) 88),Z2356,(R Z4007 u117 117),(R u88 (R u82 Z1113 82) 88)⟩⟩,⟨⟨(R Z296 u66 66),Z1500,Z3004,(R Z296 u66 66)⟩,⟨Z562,(R u98 Z1938 98),Z3465,Z562⟩,⟨(R u18 (R u1 Z838 1) 18),Z2228,Z3868,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u57 Z1248 57),Z2435,Z4043,(R u57 Z1248 57)⟩⟩,⟨⟨(R u103 Z346 103),(R (R (R Z1629 u16 16) u31 31) u64 64),Z3101,(R u103 Z346 103)⟩,⟨Z633,(R u103 Z2040 103),Z3614,Z633⟩,⟨Z926,Z2259,(R Z3934 u115 115),Z926⟩,⟨(R u82 Z1331 82),(R u55 Z2601 55),(R Z4093 u117 117),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1400,Z2776,(R Z4143 u117 117)⟩,⟨Z504,(R (R Z1796 u97 97) u115 115),Z3222,Z504⟩,⟨Z669,(R (R Z2116 u97 97) u121 121),Z3718,Z669⟩,⟨Z1023,(R Z2325 u111 111),(R Z3975 u115 115),Z1023⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1471 u31 31) u61 61),(R u88 Z2904 88),(R Z190 u66 66)⟩,⟨Z545,Z1852,Z3333,Z545⟩,⟨(R u80 Z807 80),(R (R Z2196 u47 47) u59 59),Z3764,(R u80 Z807 80)⟩,⟨(R u88 Z1156 88),Z2362,Z4016,(R u88 Z1156 88)⟩⟩,⟨⟨Z305,Z1504,(R Z3016 u121 121),Z305⟩,⟨Z575,(R u103 Z1988 103),Z3496,Z575⟩,⟨(R u18 (R Z900 u2 2) 18),Z2235,Z3879,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1267,(R u80 Z2474 80),Z4049,Z1267⟩⟩,⟨⟨(R u65 Z437 65),(R u34 (R u1 Z1666 1) 34),(R Z3118 u128 128),(R u65 Z437 65)⟩,⟨Z647,(R u103 Z2044 103),Z3619,Z647⟩,⟨Z951,Z2266,Z3939,Z951⟩,⟨(R (R Z1363 u31 31) u59 59),Z2656,(R Z4119 u117 117),(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1413,(R Z2804 u117 117),Z4152⟩,⟨Z522,(R u34 Z1811 34),(R Z3226 u128 128),Z522⟩,⟨(R u80 Z713 80),(R u98 Z2148 98),Z3726,(R u80 Z713 80)⟩,⟨Z1057,Z2330,Z3984,Z1057⟩⟩,⟨⟨(R u1 Z212 1),Z1490,(R (R (R u57 Z2934 57) u59 59) u61 61),(R u1 Z212 1)⟩,⟨Z551,(R u103 Z1882 103),Z3352,Z551⟩,⟨(R u80 Z816 80),Z2211,Z3833,(R u80 Z816 80)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2367,(R Z4028 u115 115),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u103 Z335 103),Z1533,(R (R Z3068 u115 115) u121 121),(R u103 Z335 103)⟩,⟨Z618,(R (R (R u103 Z2008 103) u111 111) u119 119),Z3559,Z618⟩,⟨(R u82 Z906 82),Z2250,Z3918,(R u82 Z906 82)⟩,⟨(R u18 Z1303 18),(R u34 (R u18 Z2557 18) 34),Z4064,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1735 98),(R Z3123 u128 128),(R u65 Z447 65)⟩,⟨Z653,Z2063,Z3635,Z653⟩,⟨(R Z969 u115 115),(R (R Z2297 u47 47) u61 61),Z3951,(R Z969 u115 115)⟩,⟨Z1370,Z2691,(R Z4127 u115 115),Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1389 u95 95),Z2706,Z4134⟩,⟨Z459,(R u98 Z1742 98),(R (R Z3198 u61 61) u64 64),Z459⟩,⟨Z659,Z2091,Z3649,Z659⟩,⟨(R u88 (R u82 Z997 82) 88),Z2308,Z3959,(R u88 (R u82 Z997 82) 88)⟩⟩,⟨⟨(R u65 Z127 65),Z1436,(R u63 (R u55 Z2821 55) 63),(R Z4158 u117 117)⟩,⟨Z531,(R u98 Z1828 98),Z3317,Z531⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z2158 98),Z3741,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1094 18),Z2341,Z4000,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1496 u95 95),(R u57 Z2969 57),(R u65 Z237 65)⟩,⟨Z558,(R u98 Z1932 98),Z3460,Z558⟩,⟨(R u80 Z829 80),(R Z2222 u111 111),Z3860,(R u80 Z829 80)⟩,⟨(R u88 Z1229 88),Z2374,Z4039,(R u88 Z1229 88)⟩⟩,⟨⟨Z343,Z1546,(R (R Z3096 u59 59) u64 64),Z343⟩,⟨Z628,Z2029,Z3593,Z628⟩,⟨(R u82 Z914 82),Z2256,Z3929,(R u82 Z914 82)⟩,⟨(R u82 Z1325 82),(R u98 (R u82 Z2587 82) 98),Z4077,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1394,(R u55 Z2716 55),Z4139⟩,⟨Z491,(R u103 Z1777 103),(R Z3202 u61 61),Z491⟩,⟨Z666,(R Z2112 u97 97),Z3691,Z666⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2320,Z3964,(R u88 (R u82 Z1009 82) 88)⟩⟩,⟨⟨Z139,Z1447,Z2897,Z4167⟩,⟨Z542,(R u98 Z1839 98),Z3327,Z542⟩,⟨(R u80 Z804 80),(R (R Z2191 u47 47) u59 59),Z3760,(R u80 Z804 80)⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2357,(R Z4008 u117 117),(R u88 (R u82 Z1115 82) 88)⟩⟩,⟨⟨(R Z298 u66 66),Z1501,Z3007,(R Z298 u66 66)⟩,⟨Z563,(R u98 Z1942 98),Z3467,Z563⟩,⟨(R u82 (R u65 Z859 65) 82),Z2229,Z3873,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1256,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z4044 u115 115),Z1256⟩⟩,⟨⟨(R u88 Z398 88),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z3105,(R u88 Z398 88)⟩,⟨Z634,(R u103 Z2041 103),Z3615,Z634⟩,⟨Z935,Z2261,(R Z3935 u117 117),Z935⟩,⟨(R u82 Z1332 82),(R u55 Z2606 55),Z4115,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1401,Z2793,(R Z4144 u117 117)⟩,⟨Z512,Z1799,Z3223,Z512⟩,⟨Z670,(R u34 Z2125 34),Z3719,Z670⟩,⟨Z1032,(R Z2326 u111 111),(R Z3976 u117 117),Z1032⟩⟩,⟨⟨Z194,(R (R Z1473 u31 31) u61 61),(R (R Z2906 u119 119) u128 128),Z194⟩,⟨Z546,Z1872,Z3337,Z546⟩,⟨(R u80 Z810 80),Z2198,Z3799,(R u80 Z810 80)⟩,⟨(R u88 Z1158 88),Z2363,Z4023,(R u88 Z1158 88)⟩⟩,⟨⟨Z308,Z1513,(R u127 Z3050 127),Z308⟩,⟨(R Z591 u16 16),(R u103 Z1997 103),Z3498,(R Z591 u16 16)⟩,⟨(R u82 Z901 82),Z2240,Z3881,(R u82 Z901 82)⟩,⟨Z1273,(R u80 Z2479 80),Z4055,Z1273⟩⟩,⟨⟨(R u65 Z441 65),(R u34 (R u1 Z1668 1) 34),(R Z3119 u128 128),(R u65 Z441 65)⟩,⟨Z650,(R u103 Z2045 103),Z3620,Z650⟩,⟨Z960,Z2267,Z3942,Z960⟩,⟨(R (R Z1364 u31 31) u59 59),Z2667,Z4120,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1423,(R u63 (R u55 Z2808 55) 63),(R (R Z4153 u115 115) u117 117)⟩,⟨Z524,(R u34 Z1813 34),(R Z3227 u128 128),Z524⟩,⟨Z722,(R u98 Z2151 98),Z3733,Z722⟩,⟨Z1063,Z2331,Z3986,Z1063⟩⟩,⟨⟨(R u65 Z227 65),Z1491,(R (R (R u57 Z2938 57) u59 59) u61 61),(R u65 Z227 65)⟩,⟨Z554,(R u103 Z1893 103),Z3417,Z554⟩,⟨(R u80 Z822 80),Z2212,Z3835,(R u80 Z822 80)⟩,⟨(R u88 Z1212 88),Z2368,(R Z4029 u117 117),(R u88 Z1212 88)⟩⟩,⟨⟨(R u103 Z336 103),Z1534,Z3071,(R u103 Z336 103)⟩,⟨Z621,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3572,Z621⟩,⟨(R u82 Z907 82),Z2252,Z3919,(R u82 Z907 82)⟩,⟨(R u82 Z1316 82),(R u34 (R u18 Z2560 18) 34),Z4072,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1736 98),(R u127 Z3153 127),(R u65 Z449 65)⟩,⟨Z654,Z2064,Z3637,Z654⟩,⟨Z970,(R (R Z2299 u47 47) u61 61),Z3952,Z970⟩,⟨Z1375,(R Z2696 u115 115),(R Z4128 u117 117),Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1390 u95 95),Z2710,(R Z4135 u115 115)⟩,⟨(R Z484 u2 2),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3199 u61 61) u64 64),(R Z484 u2 2)⟩,⟨Z660,Z2094,Z3651,Z660⟩,⟨(R u82 Z998 82),Z2309,Z3960,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1440,(R u63 (R u55 Z2824 55) 63),(R Z4160 u117 117)⟩,⟨Z533,(R u98 Z1829 98),Z3318,Z533⟩,⟨(R u80 Z751 80),(R u98 Z2160 98),Z3756,(R u80 Z751 80)⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2343,(R Z4005 u115 115),(R u88 (R u82 Z1103 82) 88)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1497 u95 95),(R u57 Z2971 57),(R u65 Z238 65)⟩,⟨Z560,(R u98 Z1936 98),Z3462,Z560⟩,⟨(R u18 (R u1 Z833 1) 18),Z2223,Z3861,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u88 Z1234 88),Z2375,Z4040,(R u88 Z1234 88)⟩⟩,⟨⟨(R u103 Z344 103),Z1552,Z3099,(R u103 Z344 103)⟩,⟨Z630,(R Z2034 u39 39),Z3595,Z630⟩,⟨(R u82 (R Z916 u66 66) 82),Z2257,Z3930,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1328 82),(R u55 Z2595 55),Z4081,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1395,Z2753,(R Z4141 u115 115)⟩,⟨Z497,(R u103 Z1779 103),Z3211,Z497⟩,⟨Z667,(R (R Z2114 u97 97) u121 121),Z3697,Z667⟩,⟨(R u82 Z1011 82),(R Z2323 u111 111),Z3970,(R u82 Z1011 82)⟩⟩,⟨⟨Z160,(R (R Z1469 u31 31) u61 61),(R u88 Z2898 88),Z160⟩,⟨Z543,(R u98 Z1841 98),Z3328,Z543⟩,⟨(R u80 Z805 80),(R (R Z2193 u47 47) u59 59),Z3762,(R u80 Z805 80)⟩,⟨(R u82 Z1120 82),Z2358,Z4010,(R u82 Z1120 82)⟩⟩,⟨⟨Z300,Z1502,Z3010,Z300⟩,⟨Z564,(R u98 Z1943 98),Z3488,Z564⟩,⟨(R u82 (R u65 Z862 65) 82),Z2230,Z3874,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1262,(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z4045 u117 117),Z1262⟩⟩,⟨⟨Z406,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z3112,Z406⟩,⟨Z645,(R u103 Z2042 103),Z3616,Z645⟩,⟨Z940,Z2262,Z3936,Z940⟩,⟨Z1341,Z2647,Z4117,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1404,Z2794,Z4146⟩,⟨Z518,(R u34 Z1800 34),(R Z3224 u128 128),Z518⟩,⟨Z671,(R u34 Z2134 34),Z3722,Z671⟩,⟨Z1046,(R Z2328 u111 111),Z3977,Z1046⟩⟩,⟨⟨(R u1 Z206 1),Z1478,(R u57 Z2922 57),(R u1 Z206 1)⟩,⟨Z548,(R Z1875 u39 39),Z3339,Z548⟩,⟨(R u80 Z811 80),Z2200,Z3816,(R u80 Z811 80)⟩,⟨(R u88 Z1161 88),Z2364,Z4024,(R u88 Z1161 88)⟩⟩,⟨⟨(R u103 Z330 103),Z1516,(R u127 Z3051 127),(R u103 Z330 103)⟩,⟨(R u80 Z610 80),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3505,(R u80 Z610 80)⟩,⟨(R u82 Z902 82),Z2242,(R Z3912 u115 115),(R u82 Z902 82)⟩,⟨(R Z1285 u121 121),(R (R Z2482 u111 111) u128 128),(R Z4059 u115 115),(R Z1285 u121 121)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1719 34),(R Z3120 u128 128),(R u65 Z443 65)⟩,⟨Z651,(R u103 Z2046 103),Z3632,Z651⟩,⟨(R Z966 u115 115),Z2268,Z3943,(R Z966 u115 115)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2670,Z4122,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1424,(R u63 (R u55 Z2811 55) 63),(R Z4154 u115 115)⟩,⟨Z525,Z1824,(R Z3229 u128 128),Z525⟩,⟨Z724,(R u98 Z2152 98),Z3735,Z724⟩,⟨(R Z1071 u117 117),Z2332,Z3988,(R Z1071 u117 117)⟩⟩,⟨⟨(R u65 Z231 65),Z1493,Z2965,(R u65 Z231 65)⟩,⟨Z555,(R (R Z1903 u97 97) u117 117),Z3427,Z555⟩,⟨(R u80 Z824 80),(R Z2217 u111 111),Z3840,(R u80 Z824 80)⟩,⟨(R u88 Z1215 88),Z2369,Z4030,(R u88 Z1215 88)⟩⟩,⟨⟨Z340,Z1535,(R (R Z3092 u59 59) u64 64),Z340⟩,⟨Z622,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3575,Z622⟩,⟨(R u82 Z909 82),Z2253,Z3921,(R u82 Z909 82)⟩,⟨(R u82 Z1319 82),(R u34 (R u18 Z2561 18) 34),(R Z4073 u115 115),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1737 98),(R u127 Z3154 127),(R u65 Z450 65)⟩,⟨Z656,(R u57 Z2076 57),Z3639,Z656⟩,⟨(R u18 Z972 18),(R (R Z2300 u47 47) u61 61),(R Z3955 u115 115),(R u18 Z972 18)⟩,⟨Z1381,(R Z2697 u115 115),Z4129,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1392 u95 95),(R u55 Z2712 55),(R Z4136 u117 117)⟩,⟨Z488,Z1746,(R (R Z3200 u61 61) u64 64),Z488⟩,⟨Z663,Z2097,Z3654,Z663⟩,⟨(R u82 Z1000 82),Z2311,Z3961,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1441,Z2859,(R Z4161 u117 117)⟩,⟨Z539,(R u98 Z1836 98),Z3323,Z539⟩,⟨(R u80 Z755 80),Z2166,Z3758,(R u80 Z755 80)⟩,⟨(R u82 Z1107 82),Z2345,(R Z4006 u115 115),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1499 u95 95),Z3003,(R u65 Z239 65)⟩,⟨Z561,(R u98 Z1937 98),Z3463,Z561⟩,⟨(R u18 (R u1 Z836 1) 18),Z2224,Z3866,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1235,Z2377,Z4041,Z1235⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z1628 u24 24) u31 31) u64 64),Z3100,(R u103 Z345 103)⟩,⟨Z632,(R u103 Z2039 103),Z3613,Z632⟩,⟨Z917,Z2258,Z3931,Z917⟩,⟨(R u82 Z1329 82),(R u55 Z2600 55),(R Z4091 u115 115),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1399,Z2762,(R Z4142 u115 115)⟩,⟨Z498,(R u103 Z1790 103),Z3220,Z498⟩,⟨Z668,(R (R Z2115 u97 97) u121 121),Z3716,Z668⟩,⟨(R u82 Z1012 82),(R Z2324 u111 111),Z3974,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1470 u31 31) u61 61),(R u88 Z2901 88),(R Z164 u2 2)⟩,⟨Z544,Z1850,Z3331,Z544⟩,⟨(R u80 Z806 80),(R (R Z2195 u47 47) u59 59),Z3763,(R u80 Z806 80)⟩,⟨Z1129,Z2361,Z4014,Z1129⟩⟩,⟨⟨Z302,Z1503,(R Z3015 u121 121),Z302⟩,⟨Z565,(R u98 Z1948 98),Z3491,Z565⟩,⟨(R u82 (R u65 Z864 65) 82),Z2233,Z3875,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1264,(R (R (R Z2460 u16 16) u47 47) u64 64),Z4048,Z1264⟩⟩,⟨⟨(R u1 Z417 1),(R u34 (R u1 Z1663 1) 34),Z3117,(R u1 Z417 1)⟩,⟨Z646,(R u103 Z2043 103),Z3618,Z646⟩,⟨Z948,Z2265,Z3938,Z948⟩,⟨Z1349,Z2655,(R Z4118 u115 115),Z1349⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1412,(R Z2802 u117 117),Z4150⟩,⟨Z519,(R u34 Z1810 34),(R Z3225 u128 128),Z519⟩,⟨(R Z694 u16 16),(R u98 Z2145 98),Z3724,(R Z694 u16 16)⟩,⟨Z1051,Z2329,Z3982,Z1051⟩⟩,⟨⟨(R u1 Z207 1),Z1481,(R (R (R u57 Z2933 57) u59 59) u61 61),(R u1 Z207 1)⟩,⟨Z550,(R u103 Z1880 103),Z3341,Z550⟩,⟨(R u80 Z813 80),Z2205,Z3823,(R u80 Z813 80)⟩,⟨Z1167,Z2365,Z4025,Z1167⟩⟩,⟨⟨(R u103 Z333 103),Z1532,(R u127 Z3063 127),(R u103 Z333 103)⟩,⟨Z615,(R (R u103 Z2007 103) u119 119),Z3521,Z615⟩,⟨(R u82 Z903 82),Z2247,(R Z3913 u117 117),(R u82 Z903 82)⟩,⟨(R Z1286 u121 121),(R u57 Z2499 57),(R Z4060 u117 117),(R Z1286 u121 121)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 (R Z1729 u2 2) 34),(R Z3122 u128 128),(R u65 Z446 65)⟩,⟨Z652,(R u103 Z2047 103),Z3633,Z652⟩,⟨(R Z967 u115 115),Z2269,Z3945,(R Z967 u115 115)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2690,Z4126,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1429,(R u63 (R u55 Z2815 55) 63),(R Z4156 u115 115)⟩,⟨Z529,(R u98 Z1826 98),(R u127 Z3253 127),Z529⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z2154 98),Z3737,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R Z1072 u117 117),Z2333,Z3996,(R Z1072 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1494 u95 95),(R u57 Z2966 57),(R u65 Z232 65)⟩,⟨Z556,(R u34 Z1916 34),Z3439,Z556⟩,⟨(R u80 Z827 80),(R Z2219 u111 111),Z3854,(R u80 Z827 80)⟩,⟨(R u88 Z1217 88),Z2370,Z4033,(R u88 Z1217 88)⟩⟩,⟨⟨(R u103 Z341 103),Z1536,(R (R Z3093 u59 59) u64 64),(R u103 Z341 103)⟩,⟨Z625,Z2011,Z3589,Z625⟩,⟨(R u82 Z910 82),Z2254,Z3923,(R u82 Z910 82)⟩,⟨(R u82 Z1322 82),(R u98 (R u82 Z2583 82) 98),(R Z4074 u117 117),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1739 98),(R u127 Z3166 127),(R u65 Z452 65)⟩,⟨Z657,(R u57 Z2083 57),Z3641,Z657⟩,⟨(R u18 Z974 18),(R (R Z2302 u47 47) u61 61),(R Z3956 u117 117),(R u18 Z974 18)⟩,⟨Z1387,(R u55 Z2701 55),Z4131,Z1387⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
